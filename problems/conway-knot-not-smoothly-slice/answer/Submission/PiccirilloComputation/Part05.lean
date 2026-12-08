import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Part02
import Submission.PiccirilloComputation.Part03
import Submission.PiccirilloComputation.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem chd_ps_bitmask_fold_eval : ∀ (nF xCnt nL0 nL1 nOut : ℕ) (vRoot roots edges outRoots : List ℕ)
      (g : Fin roots.length → ℕ)
      (compOf : (Fin nF ⊕ (Fin nL0 ⊕ (Fin nL1 ⊕ Fin nOut))) → Fin roots.length),
      let nVerts := nF + xCnt + nL0 + nL1
      let S : PolarSurface (Fin nF ⊕ (Fin nL0 ⊕ (Fin nL1 ⊕ Fin nOut))) :=
        { nComps := roots.length
          g := g
          d := fun _ => 0
          compOf := compOf
          pol := Sum.elim (fun _ => false)
            (Sum.elim (fun _ => true) (Sum.elim (fun _ => false) (fun _ => true))) }
      roots.Nodup →
      outRoots.length = nOut →
      (∀ (i : Fin nF) (c : Fin roots.length),
        compOf (Sum.inl i) = c ↔ Nat.beq (vRoot.getD i.val 0) (roots[c.val]'c.isLt) = true) →
      (∀ (i : Fin nL0) (c : Fin roots.length),
        compOf (Sum.inr (Sum.inl i)) = c ↔
          Nat.beq (vRoot.getD (nF + xCnt + i.val) 0) (roots[c.val]'c.isLt) = true) →
      (∀ (j : Fin nL1) (c : Fin roots.length),
        compOf (Sum.inr (Sum.inr (Sum.inl j))) = c ↔
          Nat.beq (vRoot.getD (nF + xCnt + nL0 + j.val) 0) (roots[c.val]'c.isLt) = true) →
      (∀ (k : Fin nOut) (c : Fin roots.length),
        compOf (Sum.inr (Sum.inr (Sum.inr k))) = c ↔
          Nat.beq (vRoot.getD (outRoots.getD k.val 0) 0) (roots[c.val]'c.isLt) = true) →
      (∀ c : Fin roots.length,
        let r := roots[c.val]'c.isLt
        let vCnt := ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length
        let eCnt := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
        let kOut := ((List.range outRoots.length).filter (fun idx =>
          Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)).length
        kOut + vCnt + 2 * g c = 2 + eCnt) →
      (∀ (maskF : ℕ) (qd : ℕ × ℕ × ℕ × ℕ),
        qd ∈ chdPsHorizFold nF xCnt nL0 nL1 vRoot roots edges outRoots maskF →
        qd.1 < (1 <<< nL0) ∧ qd.2.1 < (1 <<< nL1) ∧ qd.2.2.1 < (1 <<< nOut) ∧ 1 ≤ qd.2.2.2) ∧
      (∀ (maskF b0 b1 outM : ℕ),
        b0 < (1 <<< nL0) →
        b1 < (1 <<< nL1) →
        outM < (1 <<< nOut) →
        (((chdPsHorizFold nF xCnt nL0 nL1 vRoot roots edges outRoots maskF).filter (fun qd =>
          Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
          (fun qd => (qd.2.2.2 : ℚ))).sum =
          evalPolarSurface S
            (Sum.elim (maskBits maskF) (Sum.elim (maskBits b0) (Sum.elim (maskBits b1) (maskBits outM))))) :=
by
  intro nF xCnt nL0 nL1 nOut vRoot roots edges outRoots g compOf
  dsimp only
  intro hRootsNd hOutLen
  subst hOutLen
  intro hCompF hCompL0 hCompL1 hCompOut hGen
  let nVerts : ℕ := nF + xCnt + nL0 + nL1
  let S : PolarSurface (Fin nF ⊕ (Fin nL0 ⊕ (Fin nL1 ⊕ Fin outRoots.length))) :=
    { nComps := roots.length
      g := g
      d := fun _ => 0
      compOf := compOf
      pol := Sum.elim (fun _ => false)
        (Sum.elim (fun _ => true) (Sum.elim (fun _ => false) (fun _ => true))) }

  
  have h_shl : ∀ m : ℕ, 1 <<< m = 2 ^ m := by
    intro m; rw [Nat.shiftLeft_eq, one_mul]
  have h_beq_iff : ∀ a b : ℕ, Nat.beq a b = true ↔ a = b := fun _ _ => of_eq Nat.beq_eq
  have h_beq_false : ∀ a b : ℕ, Nat.beq a b = false ↔ a ≠ b := by
    intro a b; rw [Bool.eq_false_iff, Ne, h_beq_iff]
  have h_blt_iff : ∀ a b : ℕ, Nat.blt a b = true ↔ a < b := fun _ _ => of_eq Nat.blt_eq
  have h_blt_false : ∀ a b : ℕ, Nat.blt a b = false ↔ ¬(a < b) := by
    intro a b; rw [Bool.eq_false_iff, Ne, h_blt_iff]
  have h_ble_iff : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => of_eq Nat.ble_eq
  have h_ble_false : ∀ a b : ℕ, Nat.ble a b = false ↔ ¬(a ≤ b) := by
    intro a b; rw [Bool.eq_false_iff, Ne, h_ble_iff]
  have h_khSum : ∀ xs : List ℕ, khSumNatList xs = xs.sum := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => simp [khSumNatList, ih]
  have h_filterMap_ones : ∀ (xs : List ℕ) (p : ℕ → Bool),
      (xs.filterMap (fun i => if p i then some 1 else none)).sum = (xs.filter p).length := by
    intro xs p; induction xs with
    | nil => rfl
    | cons x xs ih =>
        cases hx : p x
        · simp [hx, ih]
        · simp [hx, ih]; omega
  have h_list_sum_toFinset_nat : ∀ (xs : List ℕ) (f : ℕ → ℕ),
      xs.Nodup → (xs.map f).sum = ∑ x ∈ xs.toFinset, f x := by
    intro xs f; induction xs with
    | nil => intro _; simp
    | cons a xs ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨ha, hxs⟩
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
        rw [Finset.sum_insert (mt List.mem_toFinset.mp ha), ih hxs]
  have h_list_sum_toFinset_rat : ∀ (xs : List ℕ) (f : ℕ → ℚ),
      xs.Nodup → (xs.map f).sum = ∑ x ∈ xs.toFinset, f x := by
    intro xs f; induction xs with
    | nil => intro _; simp
    | cons a xs ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨ha, hxs⟩
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
        rw [Finset.sum_insert (mt List.mem_toFinset.mp ha), ih hxs]
  have h_list_prod_toFinset_rat : ∀ (xs : List ℕ) (f : ℕ → ℚ),
      xs.Nodup → (xs.map f).prod = ∏ x ∈ xs.toFinset, f x := by
    intro xs f; induction xs with
    | nil => intro _; simp
    | cons a xs ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨ha, hxs⟩
        simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
        rw [Finset.prod_insert (mt List.mem_toFinset.mp ha), ih hxs]

  
  let bmMask (s : Finset ℕ) : ℕ := ∑ i ∈ s, 2 ^ i

  have h_geom_sum : ∀ K : ℕ, (∑ i ∈ Finset.range K, 2 ^ i) + 1 = 2 ^ K := by
    intro K; induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, pow_succ]; omega

  have hMaskLtPow : ∀ (s : Finset ℕ) (K : ℕ), (∀ i ∈ s, i < K) → bmMask s < 2 ^ K := by
    intro s K hs
    have hsub : s ⊆ Finset.range K := fun i hi => Finset.mem_range.mpr (hs i hi)
    have hle : bmMask s ≤ ∑ i ∈ Finset.range K, 2 ^ i := Finset.sum_le_sum_of_subset hsub
    have hg := h_geom_sum K
    omega

  have hMaskLt : ∀ (s : Finset ℕ) (K : ℕ), (∀ i ∈ s, i < K) → bmMask s < 1 <<< K := by
    intro s K hs; rw [h_shl]; exact hMaskLtPow s K hs

  have h_pos_pow_even : ∀ (t : Finset ℕ) (k : ℕ),
      (∀ i ∈ t, k < i) → (∑ i ∈ t, 2 ^ (i - k)) % 2 = 0 := by
    intro t k ht
    have heq : ∑ i ∈ t, 2 ^ (i - k) = ∑ i ∈ t, 2 ^ (i - k - 1) * 2 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hik : k < i := ht i hi
      have hexp : i - k = (i - k - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_add, pow_one]
    rw [heq, ← Finset.sum_mul]
    omega

  have hMaskTestBit : ∀ (s : Finset ℕ) (k : ℕ), khTestBit (bmMask s) k = decide (k ∈ s) := by
    intro s k
    let sLt := s.filter (fun i => i < k)
    let sGe := s.filter (fun i => ¬(i < k))
    have hDisj : Disjoint sLt sGe := Finset.disjoint_filter_filter_not s s (fun i => i < k)
    have hUni : sLt ∪ sGe = s := Finset.filter_union_filter_not_eq (fun i => i < k) s
    have hSplit : bmMask s = bmMask sLt + bmMask sGe := by
      dsimp [bmMask]
      rw [← hUni, Finset.sum_union hDisj]
    have hLt : bmMask sLt < 2 ^ k :=
      hMaskLtPow sLt k (fun i hi => (Finset.mem_filter.mp hi).2)
    have hGe : bmMask sGe = (∑ i ∈ sGe, 2 ^ (i - k)) * 2 ^ k := by
      dsimp [bmMask]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hki : k ≤ i := Nat.not_lt.mp (Finset.mem_filter.mp hi).2
      rw [← pow_add, Nat.sub_add_cancel hki]
    have hShr : (bmMask s) >>> k = ∑ i ∈ sGe, 2 ^ (i - k) := by
      rw [Nat.shiftRight_eq_div_pow, hSplit, hGe,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hLt, zero_add]
    unfold khTestBit
    rw [hShr, Nat.and_one_is_mod]
    by_cases hks : k ∈ s
    · have hkGe : k ∈ sGe := Finset.mem_filter.mpr ⟨hks, Nat.lt_irrefl k⟩
      rw [← Finset.add_sum_erase sGe (fun i => 2 ^ (i - k)) hkGe]
      have hRemEven : (∑ i ∈ sGe.erase k, 2 ^ (i - k)) % 2 = 0 := by
        apply h_pos_pow_even
        intro i hi
        obtain ⟨hine, hiGe⟩ := Finset.mem_erase.mp hi
        have hki : k ≤ i := Nat.not_lt.mp (Finset.mem_filter.mp hiGe).2
        omega
      have hMod1 : (2 ^ (k - k) + ∑ i ∈ sGe.erase k, 2 ^ (i - k)) % 2 = 1 := by
        have hk0 : 2 ^ (k - k) = 1 := by simp
        omega
      rw [hMod1, decide_eq_true hks]
      rfl
    · have hAllEven : (∑ i ∈ sGe, 2 ^ (i - k)) % 2 = 0 := by
        apply h_pos_pow_even
        intro i hi
        obtain ⟨his, hnlt⟩ := Finset.mem_filter.mp hi
        have hine : i ≠ k := fun heq => hks (heq ▸ his)
        omega
      rw [hAllEven, decide_eq_false hks]
      rfl

  have hMaskInj : Function.Injective bmMask := by
    intro s₁ s₂ heq
    ext k
    have hk := congrArg (fun m => khTestBit m k) heq
    rw [hMaskTestBit, hMaskTestBit] at hk
    constructor <;> intro hm
    · rw [decide_eq_true hm] at hk
      exact of_decide_eq_true hk.symm
    · rw [decide_eq_true hm] at hk
      exact of_decide_eq_true hk

  have hMaskRecon : ∀ (K b : ℕ), b < 1 <<< K →
      bmMask ((Finset.range K).filter (fun i => khTestBit b i = true)) = b := by
    intro K b hb
    rw [h_shl] at hb
    let P := (Finset.range K).powerset
    have hImgSub : P.image bmMask ⊆ Finset.range (2 ^ K) := by
      intro m hm
      obtain ⟨s, hsP, rfl⟩ := Finset.mem_image.mp hm
      have hsSub : s ⊆ Finset.range K := Finset.mem_powerset.mp hsP
      exact Finset.mem_range.mpr
        (hMaskLtPow s K (fun i hi => Finset.mem_range.mp (hsSub hi)))
    have hImgCard : (Finset.range (2 ^ K)).card ≤ (P.image bmMask).card := by
      rw [Finset.card_image_of_injective P hMaskInj,
          Finset.card_powerset, Finset.card_range, Finset.card_range]
    have hImgEq : P.image bmMask = Finset.range (2 ^ K) :=
      Finset.eq_of_subset_of_card_le hImgSub hImgCard
    have hbMem : b ∈ P.image bmMask := by
      rw [hImgEq]; exact Finset.mem_range.mpr hb
    obtain ⟨s, hsP, rfl⟩ := Finset.mem_image.mp hbMem
    have hsSub : s ⊆ Finset.range K := Finset.mem_powerset.mp hsP
    have hFiltEq : (Finset.range K).filter (fun i => khTestBit (bmMask s) i = true) = s := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, hMaskTestBit, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun his => ⟨Finset.mem_range.mp (hsSub his), his⟩⟩
    rw [hFiltEq]

  have hMaskEmpty : bmMask ∅ = 0 := Finset.sum_empty
  have hMaskSing : ∀ j : ℕ, bmMask {j} = 1 <<< j := by
    intro j; dsimp [bmMask]; rw [Finset.sum_singleton, h_shl]
  have hMaskErase : ∀ (s : Finset ℕ) (x : ℕ), x ∈ s →
      bmMask s - (1 <<< x) = bmMask (s.erase x) := by
    intro s x hx
    have h := Finset.add_sum_erase s (fun i => 2 ^ i) hx
    dsimp [bmMask]
    rw [h_shl]
    omega

  have h_erase_eq_iff : ∀ {U t : Finset ℕ}, t ⊆ U → ∀ {x : ℕ}, x ∈ U →
      (U.erase x = t ↔ U \ t = {x}) := by
    intro U t ht x hx
    constructor
    · rintro rfl
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · intro ⟨hyU, hnot⟩
        by_contra hne
        exact hnot ⟨hne, hyU⟩
      · rintro rfl
        exact ⟨hx, fun h => h.1 rfl⟩
    · intro hdiff
      ext y
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨hne, hyU⟩
        by_contra hyt
        have hy_sdiff : y ∈ U \ t := Finset.mem_sdiff.mpr ⟨hyU, hyt⟩
        rw [hdiff, Finset.mem_singleton] at hy_sdiff
        exact hne hy_sdiff
      · intro hyt
        refine ⟨?_, ht hyt⟩
        rintro rfl
        have hx_sdiff : y ∈ U \ t := by rw [hdiff]; exact Finset.mem_singleton_self y
        exact (Finset.mem_sdiff.mp hx_sdiff).2 hyt

  have h_subset_eq_iff_sdiff_zero : ∀ {U t : Finset ℕ}, t ⊆ U →
      (U = t ↔ (U \ t).card = 0) := by
    intro U t ht
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => h ▸ Finset.Subset.refl _, fun h => Finset.Subset.antisymm h ht⟩

  
  let evalQuad (L : List (ℕ × ℕ × ℕ × ℕ)) (b0 b1 outM : ℕ) : ℚ :=
    ((L.filter (fun qd =>
      Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
      (fun qd => (qd.2.2.2 : ℚ))).sum

  let quadMul (acc choices : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ) :=
    acc.flatMap (fun (b0A, b1A, mA, wA) =>
      choices.map (fun (b0C, b1C, mC, wC) =>
        (b0A + b0C, b1A + b1C, mA + mC, wA * wC)))

  have h_eval_append : ∀ (L₁ L₂ : List (ℕ × ℕ × ℕ × ℕ)) (b0 b1 outM : ℕ),
      evalQuad (L₁ ++ L₂) b0 b1 outM = evalQuad L₁ b0 b1 outM + evalQuad L₂ b0 b1 outM := by
    intro L₁ L₂ b0 b1 outM
    dsimp [evalQuad]
    rw [List.filter_append, List.map_append, List.sum_append]

  have h_eval_sing : ∀ (qd : ℕ × ℕ × ℕ × ℕ) (b0 b1 outM : ℕ),
      evalQuad [qd] b0 b1 outM =
        if qd.1 = b0 ∧ qd.2.1 = b1 ∧ qd.2.2.1 = outM then (qd.2.2.2 : ℚ) else 0 := by
    intro qd b0 b1 outM
    dsimp [evalQuad]
    by_cases h : qd.1 = b0 ∧ qd.2.1 = b1 ∧ qd.2.2.1 = outM
    · obtain ⟨h1, h2, h3⟩ := h
      have hp : (Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM) = true := by
        rw [(h_beq_iff _ _).mpr h1, (h_beq_iff _ _).mpr h2, (h_beq_iff _ _).mpr h3]; rfl
      simp [h1, h2, h3]
    · have hp : (Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM) = false := by
        rw [Bool.eq_false_iff]; intro ht
        simp only [Bool.and_eq_true, h_beq_iff] at ht
        exact h ⟨ht.1.1, ht.1.2, ht.2⟩
      simp [hp, h]

  have h_eval_flatMap : ∀ {α : Type} (xs : List α) (F : α → List (ℕ × ℕ × ℕ × ℕ)) (b0 b1 outM : ℕ),
      evalQuad (xs.flatMap F) b0 b1 outM = (xs.map (fun x => evalQuad (F x) b0 b1 outM)).sum := by
    intro α xs F b0 b1 outM
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        rw [List.flatMap_cons, h_eval_append, ih, List.map_cons, List.sum_cons]

  have h_eval_map : ∀ {α : Type} (xs : List α) (G : α → ℕ × ℕ × ℕ × ℕ) (b0 b1 outM : ℕ),
      evalQuad (xs.map G) b0 b1 outM = (xs.map (fun x => evalQuad [G x] b0 b1 outM)).sum := by
    intro α xs G b0 b1 outM
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        change evalQuad ([G x] ++ xs.map G) b0 b1 outM = _
        rw [h_eval_append, ih, List.map_cons, List.sum_cons]

  have h_eval_as_sum : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (b0 b1 outM : ℕ),
      evalQuad L b0 b1 outM = (L.map (fun qd => evalQuad [qd] b0 b1 outM)).sum := by
    intro L b0 b1 outM
    conv_lhs => rw [← List.map_id L]
    exact h_eval_map L id b0 b1 outM

  have h_sum_mul_left : ∀ {α : Type} (xs : List α) (k : ℚ) (f : α → ℚ),
      (xs.map (fun x => k * f x)).sum = k * (xs.map f).sum := by
    intro α xs k f; induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

  have h_sum_mul_right : ∀ {α : Type} (xs : List α) (f : α → ℚ) (k : ℚ),
      (xs.map (fun x => f x * k)).sum = (xs.map f).sum * k := by
    intro α xs f k; induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

  have h_split_mask : ∀ {U C a s Tp Tc : Finset ℕ},
      Disjoint U C → a ⊆ U → s ⊆ C → Tp ⊆ U → Tc ⊆ C →
      (bmMask a + bmMask s = bmMask (Tp ∪ Tc) ↔ bmMask a = bmMask Tp ∧ bmMask s = bmMask Tc) := by
    intro U C a s Tp Tc hDisj ha hs hTp hTc
    have has : Disjoint a s := Disjoint.mono ha hs hDisj
    have hSum : bmMask a + bmMask s = bmMask (a ∪ s) := (Finset.sum_union has).symm
    rw [hSum, hMaskInj.eq_iff, hMaskInj.eq_iff, hMaskInj.eq_iff]
    constructor
    · intro hu
      constructor
      · ext x; constructor <;> intro hx
        · have hxU : x ∈ U := ha hx
          have hxUni : x ∈ Tp ∪ Tc := hu ▸ Finset.mem_union_left s hx
          rcases Finset.mem_union.mp hxUni with hxTp | hxTc
          · exact hxTp
          · exact False.elim (Finset.disjoint_left.mp hDisj hxU (hTc hxTc))
        · have hxU : x ∈ U := hTp hx
          have hxUni : x ∈ a ∪ s := hu.symm ▸ Finset.mem_union_left Tc hx
          rcases Finset.mem_union.mp hxUni with hxa | hxs
          · exact hxa
          · exact False.elim (Finset.disjoint_left.mp hDisj hxU (hs hxs))
      · ext x; constructor <;> intro hx
        · have hxC : x ∈ C := hs hx
          have hxUni : x ∈ Tp ∪ Tc := hu ▸ Finset.mem_union_right a hx
          rcases Finset.mem_union.mp hxUni with hxTp | hxTc
          · exact False.elim (Finset.disjoint_right.mp hDisj hxC (hTp hxTp))
          · exact hxTc
        · have hxC : x ∈ C := hTc hx
          have hxUni : x ∈ a ∪ s := hu.symm ▸ Finset.mem_union_right Tp hx
          rcases Finset.mem_union.mp hxUni with hxa | hxs
          · exact False.elim (Finset.disjoint_right.mp hDisj hxC (ha hxa))
          · exact hxs
    · rintro ⟨rfl, rfl⟩; rfl

  have h_quadMul_eval : ∀ (acc choices : List (ℕ × ℕ × ℕ × ℕ))
      (U0 U1 U2 C0 C1 C2 T0p T0c T1p T1c T2p T2c : Finset ℕ),
      Disjoint U0 C0 → Disjoint U1 C1 → Disjoint U2 C2 →
      T0p ⊆ U0 → T0c ⊆ C0 → T1p ⊆ U1 → T1c ⊆ C1 → T2p ⊆ U2 → T2c ⊆ C2 →
      (∀ a ∈ acc, (∃ s0 ⊆ U0, a.1 = bmMask s0) ∧ (∃ s1 ⊆ U1, a.2.1 = bmMask s1) ∧
        (∃ s2 ⊆ U2, a.2.2.1 = bmMask s2) ∧ 1 ≤ a.2.2.2) →
      (∀ ch ∈ choices, (∃ s0 ⊆ C0, ch.1 = bmMask s0) ∧ (∃ s1 ⊆ C1, ch.2.1 = bmMask s1) ∧
        (∃ s2 ⊆ C2, ch.2.2.1 = bmMask s2) ∧ 1 ≤ ch.2.2.2) →
      evalQuad (quadMul acc choices)
        (bmMask (T0p ∪ T0c)) (bmMask (T1p ∪ T1c)) (bmMask (T2p ∪ T2c)) =
      evalQuad acc (bmMask T0p) (bmMask T1p) (bmMask T2p) *
        evalQuad choices (bmMask T0c) (bmMask T1c) (bmMask T2c) := by
    intro acc choices U0 U1 U2 C0 C1 C2 T0p T0c T1p T1c T2p T2c
      hD0 hD1 hD2 hT0p hT0c hT1p hT1c hT2p hT2c hAcc hCh
    dsimp [quadMul]
    rw [h_eval_flatMap]
    have h_outer : acc.map (fun (b0A, b1A, mA, wA) =>
        evalQuad (choices.map (fun (b0C, b1C, mC, wC) =>
          (b0A + b0C, b1A + b1C, mA + mC, wA * wC)))
          (bmMask (T0p ∪ T0c)) (bmMask (T1p ∪ T1c)) (bmMask (T2p ∪ T2c))) =
      acc.map (fun a =>
        evalQuad [a] (bmMask T0p) (bmMask T1p) (bmMask T2p) *
          evalQuad choices (bmMask T0c) (bmMask T1c) (bmMask T2c)) := by
      apply List.map_congr_left
      rintro ⟨b0A, b1A, mA, wA⟩ ha_mem
      obtain ⟨⟨a0, ha0, ha0_eq⟩, ⟨a1, ha1, ha1_eq⟩, ⟨a2, ha2, ha2_eq⟩, _⟩ := hAcc _ ha_mem
      dsimp only at ha0_eq ha1_eq ha2_eq ⊢
      rw [h_eval_map]
      have h_inner : choices.map (fun x =>
          evalQuad [(fun (b0C, b1C, mC, wC) => (b0A + b0C, b1A + b1C, mA + mC, wA * wC)) x]
            (bmMask (T0p ∪ T0c)) (bmMask (T1p ∪ T1c)) (bmMask (T2p ∪ T2c))) =
        choices.map (fun ch =>
          evalQuad [(b0A, b1A, mA, wA)] (bmMask T0p) (bmMask T1p) (bmMask T2p) *
            evalQuad [ch] (bmMask T0c) (bmMask T1c) (bmMask T2c)) := by
        apply List.map_congr_left
        rintro ⟨b0C, b1C, mC, wC⟩ hch_mem
        obtain ⟨⟨s0, hs0, hs0_eq⟩, ⟨s1, hs1, hs1_eq⟩, ⟨s2, hs2, hs2_eq⟩, _⟩ := hCh _ hch_mem
        dsimp only at hs0_eq hs1_eq hs2_eq ⊢
        rw [h_eval_sing, h_eval_sing, h_eval_sing]
        dsimp only
        have heq0 : (b0A + b0C = bmMask (T0p ∪ T0c)) ↔
            (b0A = bmMask T0p ∧ b0C = bmMask T0c) := by
          rw [ha0_eq, hs0_eq]
          exact h_split_mask hD0 ha0 hs0 hT0p hT0c
        have heq1 : (b1A + b1C = bmMask (T1p ∪ T1c)) ↔
            (b1A = bmMask T1p ∧ b1C = bmMask T1c) := by
          rw [ha1_eq, hs1_eq]
          exact h_split_mask hD1 ha1 hs1 hT1p hT1c
        have heq2 : (mA + mC = bmMask (T2p ∪ T2c)) ↔
            (mA = bmMask T2p ∧ mC = bmMask T2c) := by
          rw [ha2_eq, hs2_eq]
          exact h_split_mask hD2 ha2 hs2 hT2p hT2c
        have h_iff : ((b0A = bmMask T0p ∧ b0C = bmMask T0c) ∧
            (b1A = bmMask T1p ∧ b1C = bmMask T1c) ∧
            (mA = bmMask T2p ∧ mC = bmMask T2c)) ↔
            ((b0A = bmMask T0p ∧ b1A = bmMask T1p ∧ mA = bmMask T2p) ∧
             (b0C = bmMask T0c ∧ b1C = bmMask T1c ∧ mC = bmMask T2c)) := by
          tauto
        simp only [heq0, heq1, heq2, h_iff]
        by_cases hA : b0A = bmMask T0p ∧ b1A = bmMask T1p ∧ mA = bmMask T2p <;>
          by_cases hC : b0C = bmMask T0c ∧ b1C = bmMask T1c ∧ mC = bmMask T2c <;>
          simp [hA, hC]
      rw [h_inner, h_sum_mul_left, ← h_eval_as_sum]
    rw [h_outer, h_sum_mul_right, ← h_eval_as_sum]

  
  let compChoicesOf (maskF r : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
    let vVerts := (List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)
    let vCnt := vVerts.length
    let baseDots := khSumNatList ((List.range nF).filterMap (fun i =>
      if Nat.beq (vRoot.getD i 0) r && khTestBit maskF i then some 1 else none))
    let eCnt := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
    let outIdxs := (List.range outRoots.length).filter (fun idx =>
      Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)
    let kOut := outIdxs.length
    if Nat.blt (2 + eCnt) (kOut + vCnt) then []
    else
      let twoG := (2 + eCnt) - (kOut + vCnt)
      if !Nat.beq (twoG &&& 1) 0 then []
      else
        let g := twoG >>> 1
        let d0 := baseDots + g
        let wt := 1 <<< g
        let caps := (List.range nL0).filter (fun i => Nat.beq (vRoot.getD (nF + xCnt + i) 0) r)
        let cups := (List.range nL1).filter (fun i => Nat.beq (vRoot.getD (nF + xCnt + nL0 + i) 0) r)
        let allCaps1 := khSumNatList (caps.map (fun i => 1 <<< i))
        let extraOpts : List (ℕ × ℕ × ℕ) :=
          [(0, allCaps1, 0)] ++
          caps.map (fun i => (1, allCaps1 - (1 <<< i), 0)) ++
          cups.map (fun j => (1, allCaps1, 1 <<< j))
        extraOpts.flatMap (fun (exD, b0M, b1M) =>
          let totD := d0 + exD
          if Nat.beq kOut 0 then
            if Nat.beq totD 1 then [(b0M, b1M, 0, wt)] else []
          else if Nat.ble 2 totD then []
          else
            let allOut1 := khSumNatList (outIdxs.map (fun idx => 1 <<< idx))
            if Nat.beq totD 1 then [(b0M, b1M, allOut1, wt)]
            else outIdxs.map (fun idx => (b0M, b1M, allOut1 - (1 <<< idx), wt)))

  have h_quadMul_nil_right : ∀ acc : List (ℕ × ℕ × ℕ × ℕ), quadMul acc [] = [] := by
    intro acc; induction acc with
    | nil => rfl
    | cons _ _ ih => exact ih

  have h_empty_guard : ∀ (acc xs : List (ℕ × ℕ × ℕ × ℕ)),
      (if xs.isEmpty then [] else quadMul acc xs) = quadMul acc xs := by
    intro acc xs
    cases h : xs.isEmpty
    · rfl
    · rw [List.isEmpty_iff.mp h, h_quadMul_nil_right]
      rfl

  have h_horizFold_eq : ∀ maskF : ℕ,
      chdPsHorizFold nF xCnt nL0 nL1 vRoot roots edges outRoots maskF =
        roots.foldl (fun acc r => quadMul acc (compChoicesOf maskF r)) [(0, 0, 0, 1)] := by
    intro maskF
    unfold chdPsHorizFold
    dsimp only
    congr 1
    funext acc r
    cases hAcc : acc.isEmpty
    · dsimp only [compChoicesOf, nVerts]
      cases Nat.blt (2 + (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length)
        (((List.range outRoots.length).filter (fun idx =>
          Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)).length +
          ((List.range (nF + xCnt + nL0 + nL1)).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (!Nat.beq (((2 + (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length) -
          (((List.range outRoots.length).filter (fun idx =>
            Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)).length +
            ((List.range (nF + xCnt + nL0 + nL1)).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length)) &&& 1) 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact h_empty_guard acc _
        · simp only [↓reduceIte]
          exact (h_quadMul_nil_right acc).symm
      · simp only [↓reduceIte]
        exact (h_quadMul_nil_right acc).symm
    · rw [List.isEmpty_iff.mp hAcc]
      rfl

  
  let F0 (r : ℕ) : Finset ℕ :=
    ((List.range nL0).filter (fun i => Nat.beq (vRoot.getD (nF + xCnt + i) 0) r)).toFinset
  let F1 (r : ℕ) : Finset ℕ :=
    ((List.range nL1).filter (fun j => Nat.beq (vRoot.getD (nF + xCnt + nL0 + j) 0) r)).toFinset
  let F2 (r : ℕ) : Finset ℕ :=
    ((List.range outRoots.length).filter (fun idx =>
      Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)).toFinset

  let T0 (b0 : ℕ) : Finset ℕ := (Finset.range nL0).filter (fun i => khTestBit b0 i = true)
  let T1 (b1 : ℕ) : Finset ℕ := (Finset.range nL1).filter (fun j => khTestBit b1 j = true)
  let T2 (outM : ℕ) : Finset ℕ :=
    (Finset.range outRoots.length).filter (fun k => khTestBit outM k = true)

  let assignOf (maskF b0 b1 outM : ℕ) :
      (Fin nF ⊕ (Fin nL0 ⊕ (Fin nL1 ⊕ Fin outRoots.length))) → Bool :=
    Sum.elim (maskBits maskF)
      (Sum.elim (maskBits b0) (Sum.elim (maskBits b1) (maskBits outM)))

  
  have h_card_sum_split : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (P : α ⊕ β → Prop) [DecidablePred P],
      (Finset.univ.filter P).card =
        (Finset.univ.filter (fun a : α => P (Sum.inl a))).card +
        (Finset.univ.filter (fun b : β => P (Sum.inr b))).card := by
    intro α β _ _ _ _ P _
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
    · intro i₁ _ i₂ _ heq; exact Fin.ext heq
    · intro k hk
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range] at hk
      refine ⟨⟨k, hk.1⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hQp ⟨k, hk.1⟩).mpr hk.2

  have h_fin_filter_eq_card : ∀ (m : ℕ) (Q : Fin m → Prop) [DecidablePred Q] (U : Finset ℕ),
      (∀ i : Fin m, Q i ↔ i.val ∈ U) →
      (∀ x ∈ U, x < m) →
      (Finset.univ.filter Q).card = U.card := by
    intro m Q _ U hQU hUm
    apply Finset.card_nbij (fun i : Fin m => i.val)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact (hQU i).mp hi
    · intro i₁ _ i₂ _ heq; exact Fin.ext heq
    · intro x hx
      simp only [Finset.mem_coe] at hx
      refine ⟨⟨x, hUm x hx⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hQU ⟨x, hUm x hx⟩).mpr hx

  have h_three_cases : ∀ (d0 c0 c1 c2 : ℕ) (W : ℚ),
      (if c0 = 0 ∧ c1 = 0 ∧ d0 + c2 = 1 then W else 0) +
      (if c0 = 1 ∧ c1 = 0 ∧ d0 + 1 + c2 = 1 then W else 0) +
      (if c0 = 0 ∧ c1 = 1 ∧ d0 + 1 + c2 = 1 then W else 0) =
      (if d0 + c0 + c1 + c2 = 1 then W else 0) := by
    intro d0 c0 c1 c2 W
    by_cases h0 : d0 + c0 + c1 + c2 = 1
    · have hdisj : (c0 = 0 ∧ c1 = 0 ∧ d0 + c2 = 1) ∨
          (c0 = 1 ∧ c1 = 0 ∧ d0 + 1 + c2 = 1) ∨
          (c0 = 0 ∧ c1 = 1 ∧ d0 + 1 + c2 = 1) := by omega
      rcases hdisj with ⟨hc0, hc1, hd⟩ | ⟨hc0, hc1, hd⟩ | ⟨hc0, hc1, hd⟩
      · subst hc0 hc1; simp [hd]
      · subst hc0 hc1; simp [hd]
      · subst hc0 hc1; simp [hd]
    · have h1 : ¬(c0 = 0 ∧ c1 = 0 ∧ d0 + c2 = 1) := by omega
      have h2 : ¬(c0 = 1 ∧ c1 = 0 ∧ d0 + 1 + c2 = 1) := by omega
      have h3 : ¬(c0 = 0 ∧ c1 = 1 ∧ d0 + 1 + c2 = 1) := by omega
      simp [h0, h1, h2, h3]

  
  have h_single : ∀ (c : Fin roots.length) (maskF : ℕ),
      let r := roots[c.val]'c.isLt
      (∀ ch ∈ compChoicesOf maskF r,
        (∃ s0 ⊆ F0 r, ch.1 = bmMask s0) ∧
        (∃ s1 ⊆ F1 r, ch.2.1 = bmMask s1) ∧
        (∃ s2 ⊆ F2 r, ch.2.2.1 = bmMask s2) ∧
        1 ≤ ch.2.2.2) ∧
      (∀ (b0 b1 outM : ℕ),
        evalQuad (compChoicesOf maskF r)
          (bmMask (T0 b0 ∩ F0 r)) (bmMask (T1 b1 ∩ F1 r)) (bmMask (T2 outM ∩ F2 r)) =
        polarCompWeight S c (assignOf maskF b0 b1 outM)) := by
    intro c maskF
    let r := roots[c.val]'c.isLt
    let vVerts := (List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)
    let vCnt := vVerts.length
    let baseDots := khSumNatList ((List.range nF).filterMap (fun i =>
      if Nat.beq (vRoot.getD i 0) r && khTestBit maskF i then some 1 else none))
    let eCnt := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
    let outIdxs := (List.range outRoots.length).filter (fun idx =>
      Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)
    let kOut := outIdxs.length
    have hGen_c : kOut + vCnt + 2 * g c = 2 + eCnt := hGen c
    have h_blt0 : Nat.blt (2 + eCnt) (kOut + vCnt) = false :=
      (h_blt_false _ _).mpr (by omega)
    let twoG := (2 + eCnt) - (kOut + vCnt)
    have h_twoG_eq : twoG = 2 * g c := by omega
    have h_parity0 : (!Nat.beq (twoG &&& 1) 0) = false := by
      have hmod : twoG &&& 1 = 0 := by rw [Nat.and_one_is_mod, h_twoG_eq]; omega
      rw [hmod]; rfl
    have h_shr_g : twoG >>> 1 = g c := by
      rw [Nat.shiftRight_eq_div_pow, h_twoG_eq, pow_one]; omega
    let d0 := baseDots + g c
    let wt := 1 <<< (g c)
    have h_wt_ge1 : 1 ≤ wt := by dsimp [wt]; rw [h_shl]; exact Nat.two_pow_pos (g c)
    have h_wt_rat : (wt : ℚ) = (2 : ℚ) ^ (g c) := by
      dsimp [wt]; rw [h_shl]; push_cast; rfl
    have h_baseDots_eq : baseDots =
        ((List.range nF).filter (fun i => Nat.beq (vRoot.getD i 0) r && khTestBit maskF i)).length := by
      dsimp [baseDots]; rw [h_khSum, h_filterMap_ones]

    let caps := (List.range nL0).filter (fun i => Nat.beq (vRoot.getD (nF + xCnt + i) 0) r)
    let cups := (List.range nL1).filter (fun j => Nat.beq (vRoot.getD (nF + xCnt + nL0 + j) 0) r)
    have h_caps_nd : caps.Nodup := List.nodup_range.filter _
    have h_cups_nd : cups.Nodup := List.nodup_range.filter _
    have h_outIdxs_nd : outIdxs.Nodup := List.nodup_range.filter _
    have h_caps_fin : caps.toFinset = F0 r := rfl
    have h_cups_fin : cups.toFinset = F1 r := rfl
    have h_out_fin : outIdxs.toFinset = F2 r := rfl

    let allCaps1 := khSumNatList (caps.map (fun i => 1 <<< i))
    let allOut1 := khSumNatList (outIdxs.map (fun idx => 1 <<< idx))
    have h_allCaps1_eq : allCaps1 = bmMask (F0 r) := by
      dsimp [allCaps1]
      rw [h_khSum, h_list_sum_toFinset_nat caps (fun i => 1 <<< i) h_caps_nd, h_caps_fin]
      dsimp [bmMask]
      exact Finset.sum_congr rfl (fun i _ => h_shl i)
    have h_allOut1_eq : allOut1 = bmMask (F2 r) := by
      dsimp [allOut1]
      rw [h_khSum, h_list_sum_toFinset_nat outIdxs (fun idx => 1 <<< idx) h_outIdxs_nd, h_out_fin]
      dsimp [bmMask]
      exact Finset.sum_congr rfl (fun idx _ => h_shl idx)

    let outBranch (opt : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
      let (exD, b0M, b1M) := opt
      let totD := d0 + exD
      if Nat.beq kOut 0 then
        if Nat.beq totD 1 then [(b0M, b1M, 0, wt)] else []
      else if Nat.ble 2 totD then []
      else if Nat.beq totD 1 then [(b0M, b1M, allOut1, wt)]
      else outIdxs.map (fun idx => (b0M, b1M, allOut1 - (1 <<< idx), wt))

    let extraOpts : List (ℕ × ℕ × ℕ) :=
      [(0, allCaps1, 0)] ++
      caps.map (fun i => (1, allCaps1 - (1 <<< i), 0)) ++
      cups.map (fun j => (1, allCaps1, 1 <<< j))

    have h_choices_unfold : compChoicesOf maskF r = extraOpts.flatMap outBranch := by
      change (if Nat.blt (2 + eCnt) (kOut + vCnt) then []
        else if !Nat.beq (twoG &&& 1) 0 then []
        else ([(0, allCaps1, 0)] ++
          caps.map (fun i => (1, allCaps1 - (1 <<< i), 0)) ++
          cups.map (fun j => (1, allCaps1, 1 <<< j))).flatMap (fun (exD, b0M, b1M) =>
            let totD := (baseDots + (twoG >>> 1)) + exD
            if Nat.beq kOut 0 then
              if Nat.beq totD 1 then [(b0M, b1M, 0, 1 <<< (twoG >>> 1))] else []
            else if Nat.ble 2 totD then []
            else if Nat.beq totD 1 then [(b0M, b1M, allOut1, 1 <<< (twoG >>> 1))]
            else outIdxs.map (fun idx => (b0M, b1M, allOut1 - (1 <<< idx), 1 <<< (twoG >>> 1))))) = _
      simp only [h_blt0, h_parity0, Bool.false_eq_true, ↓reduceIte, h_shr_g]
      rfl

    constructor
    · 
      intro ch hch
      rw [h_choices_unfold, List.mem_flatMap] at hch
      obtain ⟨⟨exD, b0M, b1M⟩, hopt, hch_out⟩ := hch
      have h_opt_supp : (∃ s0 ⊆ F0 r, b0M = bmMask s0) ∧ (∃ s1 ⊆ F1 r, b1M = bmMask s1) := by
        dsimp only [extraOpts] at hopt
        rw [List.mem_append, List.mem_append] at hopt
        rcases hopt with (hA | hB) | hC
        · rw [List.mem_singleton] at hA
          rcases Prod.mk.inj hA with ⟨_, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          exact ⟨⟨F0 r, Finset.Subset.refl _, h_allCaps1_eq⟩,
                 ⟨∅, Finset.empty_subset _, hMaskEmpty.symm⟩⟩
        · obtain ⟨i, hi, hi_eq⟩ := List.mem_map.mp hB
          rcases Prod.mk.inj hi_eq with ⟨_, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          have hiF0 : i ∈ F0 r := h_caps_fin ▸ List.mem_toFinset.mpr hi
          exact ⟨⟨(F0 r).erase i, Finset.erase_subset i (F0 r),
                   by rw [h_allCaps1_eq, hMaskErase (F0 r) i hiF0]⟩,
                 ⟨∅, Finset.empty_subset _, hMaskEmpty.symm⟩⟩
        · obtain ⟨j, hj, hj_eq⟩ := List.mem_map.mp hC
          rcases Prod.mk.inj hj_eq with ⟨_, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          have hjF1 : j ∈ F1 r := h_cups_fin ▸ List.mem_toFinset.mpr hj
          exact ⟨⟨F0 r, Finset.Subset.refl _, h_allCaps1_eq⟩,
                 ⟨{j}, Finset.singleton_subset_iff.mpr hjF1, (hMaskSing j).symm⟩⟩
      dsimp only [outBranch] at hch_out
      by_cases hk0 : Nat.beq kOut 0 = true
      · simp only [hk0, ↓reduceIte] at hch_out
        by_cases ht1 : Nat.beq (d0 + exD) 1 = true
        · simp only [ht1, ↓reduceIte, List.mem_singleton] at hch_out
          subst hch_out
          exact ⟨h_opt_supp.1, h_opt_supp.2, ⟨∅, Finset.empty_subset _, hMaskEmpty.symm⟩, h_wt_ge1⟩
        · simp only [Bool.eq_false_iff.mpr ht1, Bool.false_eq_true, ↓reduceIte] at hch_out
          cases hch_out
      · simp only [Bool.eq_false_iff.mpr hk0, Bool.false_eq_true, ↓reduceIte] at hch_out
        by_cases hle2 : Nat.ble 2 (d0 + exD) = true
        · simp only [hle2, ↓reduceIte] at hch_out; cases hch_out
        · simp only [Bool.eq_false_iff.mpr hle2, Bool.false_eq_true, ↓reduceIte] at hch_out
          by_cases ht1 : Nat.beq (d0 + exD) 1 = true
          · simp only [ht1, ↓reduceIte, List.mem_singleton] at hch_out
            subst hch_out
            exact ⟨h_opt_supp.1, h_opt_supp.2, ⟨F2 r, Finset.Subset.refl _, h_allOut1_eq⟩, h_wt_ge1⟩
          · simp only [Bool.eq_false_iff.mpr ht1, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hch_out
            obtain ⟨idx, hidx, hidx_eq⟩ := hch_out
            subst hidx_eq
            have hidxF2 : idx ∈ F2 r := h_out_fin ▸ List.mem_toFinset.mpr hidx
            refine ⟨h_opt_supp.1, h_opt_supp.2,
              ⟨(F2 r).erase idx, Finset.erase_subset idx (F2 r), ?_⟩, h_wt_ge1⟩
            dsimp only
            rw [h_allOut1_eq, hMaskErase (F2 r) idx hidxF2]

    · 
      intro b0 b1 outM
      set t0 := T0 b0 ∩ F0 r
      set t1 := T1 b1 ∩ F1 r
      set t2 := T2 outM ∩ F2 r
      have ht0_sub : t0 ⊆ F0 r := Finset.inter_subset_right
      have ht1_sub : t1 ⊆ F1 r := Finset.inter_subset_right
      have ht2_sub : t2 ⊆ F2 r := Finset.inter_subset_right

      
      have h_outBranch_eval : ∀ (exD : ℕ) (s0 s1 : Finset ℕ),
          evalQuad (outBranch (exD, bmMask s0, bmMask s1)) (bmMask t0) (bmMask t1) (bmMask t2) =
            if s0 = t0 ∧ s1 = t1 ∧ d0 + exD + (F2 r \ t2).card = 1 then (2 : ℚ) ^ (g c) else 0 := by
        intro exD s0 s1
        dsimp only [outBranch]
        by_cases hk0 : kOut = 0
        · simp only [(h_beq_iff _ _).mpr hk0, ↓reduceIte]
          have hout_nil : outIdxs = [] := List.length_eq_zero_iff.mp hk0
          have hF2_empty : F2 r = ∅ := by rw [← h_out_fin, hout_nil]; rfl
          have ht2_empty : t2 = ∅ := Finset.subset_empty.mp (hF2_empty ▸ ht2_sub)
          have hc2_zero : (F2 r \ t2).card = 0 := by rw [hF2_empty]; simp
          rw [hc2_zero, add_zero, ht2_empty, hMaskEmpty]
          by_cases hd1 : d0 + exD = 1
          · simp only [(h_beq_iff _ _).mpr hd1, ↓reduceIte]
            rw [h_eval_sing]
            dsimp only
            simp only [hMaskInj.eq_iff, and_true, hd1, h_wt_rat]
          · simp only [(h_beq_false _ _).mpr hd1, Bool.false_eq_true, ↓reduceIte]
            have hneg : ¬(s0 = t0 ∧ s1 = t1 ∧ d0 + exD = 1) := fun h => hd1 h.2.2
            split_ifs; rfl
        · simp only [(h_beq_false _ _).mpr hk0, Bool.false_eq_true, ↓reduceIte]
          by_cases hle2 : 2 ≤ d0 + exD
          · simp only [(h_ble_iff _ _).mpr hle2, ↓reduceIte]
            have hneg : ¬(s0 = t0 ∧ s1 = t1 ∧ d0 + exD + (F2 r \ t2).card = 1) := by
              rintro ⟨_, _, hsum⟩; omega
            split_ifs; rfl
          · simp only [(h_ble_false _ _).mpr hle2, Bool.false_eq_true, ↓reduceIte]
            by_cases hd1 : d0 + exD = 1
            · simp only [(h_beq_iff _ _).mpr hd1, ↓reduceIte]
              rw [h_eval_sing, h_allOut1_eq]
              dsimp only
              simp only [hMaskInj.eq_iff, h_subset_eq_iff_sdiff_zero ht2_sub, hd1, h_wt_rat]
              have h1eq : ((F2 r \ t2).card = 0) ↔ (1 + (F2 r \ t2).card = 1) := by omega
              simp only [h1eq]
            · simp only [(h_beq_false _ _).mpr hd1, Bool.false_eq_true, ↓reduceIte]
              have hd0_zero : d0 + exD = 0 := by omega
              rw [hd0_zero, zero_add, h_eval_map,
                h_list_sum_toFinset_rat outIdxs _ h_outIdxs_nd, h_out_fin]
              have h_congr : ∑ idx ∈ F2 r,
                  evalQuad [(bmMask s0, bmMask s1, allOut1 - (1 <<< idx), wt)]
                    (bmMask t0) (bmMask t1) (bmMask t2) =
                ∑ idx ∈ F2 r,
                  (if s0 = t0 ∧ s1 = t1 ∧ F2 r \ t2 = {idx} then (2 : ℚ) ^ (g c) else 0) := by
                refine Finset.sum_congr rfl (fun idx hidx => ?_)
                rw [h_allOut1_eq, hMaskErase (F2 r) idx hidx, h_eval_sing]
                dsimp only
                simp only [hMaskInj.eq_iff, h_erase_eq_iff ht2_sub hidx, h_wt_rat]
              rw [h_congr]
              by_cases hCond : s0 = t0 ∧ s1 = t1 ∧ (F2 r \ t2).card = 1
              · have h_rhs :
                    (if s0 = t0 ∧ s1 = t1 ∧ (F2 r \ t2).card = 1 then (2 : ℚ) ^ (g c) else 0) =
                      (2 : ℚ) ^ (g c) := by
                  split_ifs; rfl
                rw [h_rhs]
                obtain ⟨hs0, hs1, hc2⟩ := hCond
                obtain ⟨idx₀, hidx₀_eq⟩ := Finset.card_eq_one.mp hc2
                have hidx₀_in : idx₀ ∈ F2 r := by
                  have hmem : idx₀ ∈ F2 r \ t2 := by
                    rw [hidx₀_eq]; exact Finset.mem_singleton_self idx₀
                  exact (Finset.mem_sdiff.mp hmem).1
                rw [Finset.sum_eq_single idx₀]
                · have hp : s0 = t0 ∧ s1 = t1 ∧ F2 r \ t2 = {idx₀} := ⟨hs0, hs1, hidx₀_eq⟩
                  split_ifs; rfl
                · intro idx _ hne
                  have hneg : ¬(s0 = t0 ∧ s1 = t1 ∧ F2 r \ t2 = {idx}) := by
                    rintro ⟨_, _, heq⟩
                    rw [hidx₀_eq, Finset.singleton_inj] at heq
                    exact hne heq.symm
                  split_ifs; rfl
                · intro hnot; exact absurd hidx₀_in hnot
              · have h_rhs :
                    (if s0 = t0 ∧ s1 = t1 ∧ (F2 r \ t2).card = 1 then (2 : ℚ) ^ (g c) else 0) = 0 := by
                  split_ifs; rfl
                rw [h_rhs]
                apply Finset.sum_eq_zero
                intro idx _
                have hneg : ¬(s0 = t0 ∧ s1 = t1 ∧ F2 r \ t2 = {idx}) := by
                  rintro ⟨hs0, hs1, heq⟩
                  apply hCond
                  refine ⟨hs0, hs1, ?_⟩
                  rw [heq, Finset.card_singleton]
                split_ifs; rfl

      
      rw [h_choices_unfold, h_eval_flatMap]
      dsimp only [extraOpts]
      rw [List.map_append, List.map_append, List.sum_append, List.sum_append]

      
      have h_sumA : ([((0 : ℕ), allCaps1, (0 : ℕ))].map
          (fun x => evalQuad (outBranch x) (bmMask t0) (bmMask t1) (bmMask t2))).sum =
        if (F0 r \ t0).card = 0 ∧ t1.card = 0 ∧ d0 + (F2 r \ t2).card = 1 then
          (2 : ℚ) ^ (g c) else 0 := by
        simp only [List.map_singleton, List.sum_singleton]
        have h_optA : ((0 : ℕ), allCaps1, (0 : ℕ)) = (0, bmMask (F0 r), bmMask ∅) := by
          rw [h_allCaps1_eq, hMaskEmpty]
        rw [h_optA, h_outBranch_eval 0 (F0 r) ∅]
        have he0 : (F0 r = t0) ↔ ((F0 r \ t0).card = 0) := h_subset_eq_iff_sdiff_zero ht0_sub
        have he1 : ((∅ : Finset ℕ) = t1) ↔ (t1.card = 0) := by
          rw [Finset.card_eq_zero, eq_comm]
        have he2 : d0 + 0 + (F2 r \ t2).card = d0 + (F2 r \ t2).card := by omega
        simp only [he0, he1, he2]

      
      have h_sumB : ((caps.map (fun i => (1, allCaps1 - (1 <<< i), 0))).map
          (fun x => evalQuad (outBranch x) (bmMask t0) (bmMask t1) (bmMask t2))).sum =
        if (F0 r \ t0).card = 1 ∧ t1.card = 0 ∧ d0 + 1 + (F2 r \ t2).card = 1 then
          (2 : ℚ) ^ (g c) else 0 := by
        rw [List.map_map, h_list_sum_toFinset_rat caps _ h_caps_nd, h_caps_fin]
        dsimp only [Function.comp_apply]
        have h_congrB : ∑ i ∈ F0 r,
            evalQuad (outBranch (1, allCaps1 - (1 <<< i), 0)) (bmMask t0) (bmMask t1) (bmMask t2) =
          ∑ i ∈ F0 r,
            (if F0 r \ t0 = {i} ∧ t1.card = 0 ∧ d0 + 1 + (F2 r \ t2).card = 1 then
              (2 : ℚ) ^ (g c) else 0) := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have h_optB : ((1 : ℕ), allCaps1 - (1 <<< i), (0 : ℕ)) =
              (1, bmMask ((F0 r).erase i), bmMask ∅) := by
            rw [h_allCaps1_eq, hMaskErase (F0 r) i hi, hMaskEmpty]
          rw [h_optB, h_outBranch_eval 1 ((F0 r).erase i) ∅]
          have he0 : ((F0 r).erase i = t0) ↔ (F0 r \ t0 = {i}) := h_erase_eq_iff ht0_sub hi
          have he1 : ((∅ : Finset ℕ) = t1) ↔ (t1.card = 0) := by
            rw [Finset.card_eq_zero, eq_comm]
          simp only [he0, he1]
        rw [h_congrB]
        by_cases hCondB : (F0 r \ t0).card = 1 ∧ t1.card = 0 ∧ d0 + 1 + (F2 r \ t2).card = 1
        · have h_rhsB :
              (if (F0 r \ t0).card = 1 ∧ t1.card = 0 ∧ d0 + 1 + (F2 r \ t2).card = 1 then
                (2 : ℚ) ^ (g c) else 0) = (2 : ℚ) ^ (g c) := by
            split_ifs; rfl
          rw [h_rhsB]
          obtain ⟨hc0, hc1, hd⟩ := hCondB
          obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hc0
          have hi₀_in : i₀ ∈ F0 r := by
            have hmem : i₀ ∈ F0 r \ t0 := by
              rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
            exact (Finset.mem_sdiff.mp hmem).1
          rw [Finset.sum_eq_single i₀]
          · have hp : F0 r \ t0 = {i₀} ∧ t1.card = 0 ∧ d0 + 1 + (F2 r \ t2).card = 1 :=
              ⟨hi₀_eq, hc1, hd⟩
            split_ifs; rfl
          · intro i _ hne
            have hneg : ¬(F0 r \ t0 = {i} ∧ t1.card = 0 ∧ d0 + 1 + (F2 r \ t2).card = 1) := by
              rintro ⟨heq, _, _⟩
              rw [hi₀_eq, Finset.singleton_inj] at heq
              exact hne heq.symm
            split_ifs; rfl
          · intro hnot; exact absurd hi₀_in hnot
        · have h_rhsB :
              (if (F0 r \ t0).card = 1 ∧ t1.card = 0 ∧ d0 + 1 + (F2 r \ t2).card = 1 then
                (2 : ℚ) ^ (g c) else 0) = 0 := by
            split_ifs; rfl
          rw [h_rhsB]
          apply Finset.sum_eq_zero
          intro i _
          have hneg : ¬(F0 r \ t0 = {i} ∧ t1.card = 0 ∧ d0 + 1 + (F2 r \ t2).card = 1) := by
            rintro ⟨heq, hc1, hd⟩
            apply hCondB
            refine ⟨?_, hc1, hd⟩
            rw [heq, Finset.card_singleton]
          split_ifs; rfl

      
      have h_sumC : ((cups.map (fun j => (1, allCaps1, 1 <<< j))).map
          (fun x => evalQuad (outBranch x) (bmMask t0) (bmMask t1) (bmMask t2))).sum =
        if (F0 r \ t0).card = 0 ∧ t1.card = 1 ∧ d0 + 1 + (F2 r \ t2).card = 1 then
          (2 : ℚ) ^ (g c) else 0 := by
        rw [List.map_map, h_list_sum_toFinset_rat cups _ h_cups_nd, h_cups_fin]
        dsimp only [Function.comp_apply]
        have h_congrC : ∑ j ∈ F1 r,
            evalQuad (outBranch (1, allCaps1, 1 <<< j)) (bmMask t0) (bmMask t1) (bmMask t2) =
          ∑ j ∈ F1 r,
            (if (F0 r \ t0).card = 0 ∧ t1 = {j} ∧ d0 + 1 + (F2 r \ t2).card = 1 then
              (2 : ℚ) ^ (g c) else 0) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [h_allCaps1_eq, ← hMaskSing j, h_outBranch_eval 1 (F0 r) {j}]
          have he0 : (F0 r = t0) ↔ ((F0 r \ t0).card = 0) := h_subset_eq_iff_sdiff_zero ht0_sub
          have he1 : (({j} : Finset ℕ) = t1) ↔ (t1 = {j}) := eq_comm
          simp only [he0, he1]
        rw [h_congrC]
        by_cases hCondC : (F0 r \ t0).card = 0 ∧ t1.card = 1 ∧ d0 + 1 + (F2 r \ t2).card = 1
        · have h_rhsC :
              (if (F0 r \ t0).card = 0 ∧ t1.card = 1 ∧ d0 + 1 + (F2 r \ t2).card = 1 then
                (2 : ℚ) ^ (g c) else 0) = (2 : ℚ) ^ (g c) := by
            split_ifs; rfl
          rw [h_rhsC]
          obtain ⟨hc0, hc1, hd⟩ := hCondC
          obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hc1
          have hj₀_in : j₀ ∈ F1 r := by
            apply ht1_sub
            rw [hj₀_eq]; exact Finset.mem_singleton_self j₀
          rw [Finset.sum_eq_single j₀]
          · have hp : (F0 r \ t0).card = 0 ∧ t1 = {j₀} ∧ d0 + 1 + (F2 r \ t2).card = 1 :=
              ⟨hc0, hj₀_eq, hd⟩
            split_ifs; rfl
          · intro j _ hne
            have hneg : ¬((F0 r \ t0).card = 0 ∧ t1 = {j} ∧ d0 + 1 + (F2 r \ t2).card = 1) := by
              rintro ⟨_, heq, _⟩
              rw [hj₀_eq, Finset.singleton_inj] at heq
              exact hne heq.symm
            split_ifs; rfl
          · intro hnot; exact absurd hj₀_in hnot
        · have h_rhsC :
              (if (F0 r \ t0).card = 0 ∧ t1.card = 1 ∧ d0 + 1 + (F2 r \ t2).card = 1 then
                (2 : ℚ) ^ (g c) else 0) = 0 := by
            split_ifs; rfl
          rw [h_rhsC]
          apply Finset.sum_eq_zero
          intro j _
          have hneg : ¬((F0 r \ t0).card = 0 ∧ t1 = {j} ∧ d0 + 1 + (F2 r \ t2).card = 1) := by
            rintro ⟨hc0, heq, hd⟩
            apply hCondC
            refine ⟨hc0, ?_, hd⟩
            rw [heq, Finset.card_singleton]
          split_ifs; rfl

      rw [h_sumA, h_sumB, h_sumC, h_three_cases]

      
      have hzF : (Finset.univ.filter (fun i : Fin nF =>
          S.compOf (Sum.inl i) = c ∧
          assignOf maskF b0 b1 outM (Sum.inl i) ≠ S.pol (Sum.inl i))).card = baseDots := by
        rw [h_baseDots_eq]
        apply h_fin_filter_card
        intro i
        change (compOf (Sum.inl i) = c ∧ khTestBit maskF i.val ≠ false) ↔
          (Nat.beq (vRoot.getD i.val 0) r && khTestBit maskF i.val) = true
        rw [hCompF i c]
        dsimp only [r]
        cases khTestBit maskF i.val <;> simp

      have hzL0 : (Finset.univ.filter (fun i : Fin nL0 =>
          S.compOf (Sum.inr (Sum.inl i)) = c ∧
          assignOf maskF b0 b1 outM (Sum.inr (Sum.inl i)) ≠
            S.pol (Sum.inr (Sum.inl i)))).card = (F0 r \ t0).card := by
        apply h_fin_filter_eq_card
        · intro i
          change (compOf (Sum.inr (Sum.inl i)) = c ∧ khTestBit b0 i.val ≠ true) ↔
            i.val ∈ F0 r \ t0
          rw [hCompL0 i c]
          dsimp only [t0, T0, F0, r]
          simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter,
            Finset.mem_range, List.mem_toFinset, List.mem_filter, List.mem_range, i.isLt, true_and]
          tauto
        · intro x hx
          have hxF0 : x ∈ F0 r := (Finset.mem_sdiff.mp hx).1
          exact List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hxF0)).1

      have hzL1 : (Finset.univ.filter (fun j : Fin nL1 =>
          S.compOf (Sum.inr (Sum.inr (Sum.inl j))) = c ∧
          assignOf maskF b0 b1 outM (Sum.inr (Sum.inr (Sum.inl j))) ≠
            S.pol (Sum.inr (Sum.inr (Sum.inl j))))).card = t1.card := by
        apply h_fin_filter_eq_card
        · intro j
          change (compOf (Sum.inr (Sum.inr (Sum.inl j))) = c ∧ khTestBit b1 j.val ≠ false) ↔
            j.val ∈ t1
          rw [hCompL1 j c]
          dsimp only [t1, T1, F1, r]
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range,
            List.mem_toFinset, List.mem_filter, List.mem_range, j.isLt, true_and]
          cases khTestBit b1 j.val <;> tauto
        · intro x hx
          have hxF1 : x ∈ F1 r := (Finset.mem_inter.mp hx).2
          exact List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hxF1)).1

      have hzOut : (Finset.univ.filter (fun k : Fin outRoots.length =>
          S.compOf (Sum.inr (Sum.inr (Sum.inr k))) = c ∧
          assignOf maskF b0 b1 outM (Sum.inr (Sum.inr (Sum.inr k))) ≠
            S.pol (Sum.inr (Sum.inr (Sum.inr k))))).card = (F2 r \ t2).card := by
        apply h_fin_filter_eq_card
        · intro k
          change (compOf (Sum.inr (Sum.inr (Sum.inr k))) = c ∧ khTestBit outM k.val ≠ true) ↔
            k.val ∈ F2 r \ t2
          rw [hCompOut k c]
          dsimp only [t2, T2, F2, r]
          simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter,
            Finset.mem_range, List.mem_toFinset, List.mem_filter, List.mem_range, k.isLt, true_and]
          tauto
        · intro x hx
          have hxF2 : x ∈ F2 r := (Finset.mem_sdiff.mp hx).1
          exact List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hxF2)).1

      unfold polarCompWeight polarCompZeros
      rw [h_card_sum_split, h_card_sum_split, h_card_sum_split, hzF, hzL0, hzL1, hzOut]
      dsimp only [S]
      have h_tot_eq :
          (0 + g c + (baseDots + ((F0 r \ t0).card + (t1.card + (F2 r \ t2).card))) = 1) ↔
          (d0 + (F0 r \ t0).card + t1.card + (F2 r \ t2).card = 1) := by
        dsimp [d0]; omega
      simp only [h_tot_eq]

  
  have hDisj : ∀ r₁ r₂ : ℕ, r₁ ≠ r₂ →
      Disjoint (F0 r₁) (F0 r₂) ∧ Disjoint (F1 r₁) (F1 r₂) ∧ Disjoint (F2 r₁) (F2 r₂) := by
    intro r₁ r₂ hne
    refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
    · intro x hx1 hx2
      have h1 := (h_beq_iff _ _).mp (List.mem_filter.mp (List.mem_toFinset.mp hx1)).2
      have h2 := (h_beq_iff _ _).mp (List.mem_filter.mp (List.mem_toFinset.mp hx2)).2
      exact hne (h1.symm.trans h2)
    · intro x hx1 hx2
      have h1 := (h_beq_iff _ _).mp (List.mem_filter.mp (List.mem_toFinset.mp hx1)).2
      have h2 := (h_beq_iff _ _).mp (List.mem_filter.mp (List.mem_toFinset.mp hx2)).2
      exact hne (h1.symm.trans h2)
    · intro x hx1 hx2
      have h1 := (h_beq_iff _ _).mp (List.mem_filter.mp (List.mem_toFinset.mp hx1)).2
      have h2 := (h_beq_iff _ _).mp (List.mem_filter.mp (List.mem_toFinset.mp hx2)).2
      exact hne (h1.symm.trans h2)

  let cOf (r : ℕ) (hr : r ∈ roots) : Fin roots.length :=
    ⟨roots.idxOf r, List.idxOf_lt_length_of_mem hr⟩

  have h_cOf_get : ∀ (r : ℕ) (hr : r ∈ roots), roots[(cOf r hr).val]'(cOf r hr).isLt = r := by
    intro r hr
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hr)

  have h_idxOf_getElem : ∀ (xs : List ℕ) (hnd : xs.Nodup) (k : ℕ) (hk : k < xs.length),
      xs.idxOf (xs[k]'hk) = k := by
    intro xs
    induction xs with
    | nil => intro _ k hk; cases hk
    | cons a xs ih =>
        intro hnd k hk
        rcases List.nodup_cons.mp hnd with ⟨ha, hxs⟩
        rcases k with _ | k
        · exact List.idxOf_cons_self
        · have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
          have hne : a ≠ xs[k]'hk' := fun heq => ha (heq ▸ List.getElem_mem hk')
          change List.idxOf (xs[k]'hk') (a :: xs) = k + 1
          rw [List.idxOf_cons_ne xs hne, ih hxs k hk']

  have h_cOf_self : ∀ (c : Fin roots.length) (hr : roots[c.val]'c.isLt ∈ roots),
      cOf (roots[c.val]'c.isLt) hr = c := by
    intro c _
    ext
    exact h_idxOf_getElem roots hRootsNd c.val c.isLt

  let W (maskF b0 b1 outM r : ℕ) : ℚ :=
    if hr : r ∈ roots then polarCompWeight S (cOf r hr) (assignOf maskF b0 b1 outM) else 1

  let U0Of (rs : List ℕ) : Finset ℕ := rs.toFinset.biUnion F0
  let U1Of (rs : List ℕ) : Finset ℕ := rs.toFinset.biUnion F1
  let U2Of (rs : List ℕ) : Finset ℕ := rs.toFinset.biUnion F2
  let foldOf (rs : List ℕ) (maskF : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
    rs.foldl (fun acc r => quadMul acc (compChoicesOf maskF r)) [(0, 0, 0, 1)]

  have h_fold : ∀ (rs : List ℕ),
      rs.Nodup →
      (∀ r ∈ rs, r ∈ roots) →
      ∀ maskF : ℕ,
      (∀ qd ∈ foldOf rs maskF,
        (∃ s0 ⊆ U0Of rs, qd.1 = bmMask s0) ∧
        (∃ s1 ⊆ U1Of rs, qd.2.1 = bmMask s1) ∧
        (∃ s2 ⊆ U2Of rs, qd.2.2.1 = bmMask s2) ∧
        1 ≤ qd.2.2.2) ∧
      (∀ (b0 b1 outM : ℕ),
        evalQuad (foldOf rs maskF)
          (bmMask (T0 b0 ∩ U0Of rs)) (bmMask (T1 b1 ∩ U1Of rs)) (bmMask (T2 outM ∩ U2Of rs)) =
          (rs.map (W maskF b0 b1 outM)).prod) := by
    intro rs
    refine List.reverseRecOn rs ?_ ?_
    · 
      intro _ _ maskF
      dsimp only [foldOf, List.foldl_nil]
      have hU0 : U0Of [] = ∅ := rfl
      have hU1 : U1Of [] = ∅ := rfl
      have hU2 : U2Of [] = ∅ := rfl
      rw [hU0, hU1, hU2]
      constructor
      · intro qd hqd
        rw [List.mem_singleton] at hqd
        subst hqd
        exact ⟨⟨∅, Finset.Subset.refl _, hMaskEmpty.symm⟩,
               ⟨∅, Finset.Subset.refl _, hMaskEmpty.symm⟩,
               ⟨∅, Finset.Subset.refl _, hMaskEmpty.symm⟩,
               le_refl 1⟩
      · intro b0 b1 outM
        simp only [Finset.inter_empty, hMaskEmpty, List.map_nil, List.prod_nil]
        rw [h_eval_sing]
        simp
    · 
      intro rs r ih hrs_nd hrs_sub maskF
      obtain ⟨hrs_nd', _, hr_ne⟩ := List.nodup_append.mp hrs_nd
      have hr_not_in : r ∉ rs := fun hr_in => hr_ne r hr_in r (List.mem_singleton_self r) rfl
      have hrs_sub' : ∀ r' ∈ rs, r' ∈ roots :=
        fun r' hr' => hrs_sub r' (List.mem_append_left [r] hr')
      have hr_roots : r ∈ roots :=
        hrs_sub r (List.mem_append_right rs (List.mem_singleton_self r))

      obtain ⟨ih_supp, ih_eval⟩ := ih hrs_nd' hrs_sub' maskF
      have h_sing_r := h_single (cOf r hr_roots) maskF
      dsimp only at h_sing_r
      rw [h_cOf_get r hr_roots] at h_sing_r
      obtain ⟨hr_supp, hr_eval⟩ := h_sing_r

      have h_biU : ∀ F : ℕ → Finset ℕ,
          (rs ++ [r]).toFinset.biUnion F = rs.toFinset.biUnion F ∪ F r := by
        intro F; ext x
        simp only [Finset.mem_biUnion, Finset.mem_union, List.mem_toFinset,
          List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨a, ha | rfl, hx⟩
          · exact Or.inl ⟨a, ha, hx⟩
          · exact Or.inr hx
        · rintro (⟨a, ha, hx⟩ | hx)
          · exact ⟨a, Or.inl ha, hx⟩
          · exact ⟨r, Or.inr rfl, hx⟩
      have hDisj0 : Disjoint (U0Of rs) (F0 r) := by
        rw [Finset.disjoint_left]
        intro x hxU hxF
        rw [Finset.mem_biUnion] at hxU
        obtain ⟨r', hr', hxF'⟩ := hxU
        have hne : r' ≠ r := fun heq => hr_not_in (heq ▸ List.mem_toFinset.mp hr')
        exact Finset.disjoint_left.mp (hDisj r' r hne).1 hxF' hxF
      have hDisj1 : Disjoint (U1Of rs) (F1 r) := by
        rw [Finset.disjoint_left]
        intro x hxU hxF
        rw [Finset.mem_biUnion] at hxU
        obtain ⟨r', hr', hxF'⟩ := hxU
        have hne : r' ≠ r := fun heq => hr_not_in (heq ▸ List.mem_toFinset.mp hr')
        exact Finset.disjoint_left.mp (hDisj r' r hne).2.1 hxF' hxF
      have hDisj2 : Disjoint (U2Of rs) (F2 r) := by
        rw [Finset.disjoint_left]
        intro x hxU hxF
        rw [Finset.mem_biUnion] at hxU
        obtain ⟨r', hr', hxF'⟩ := hxU
        have hne : r' ≠ r := fun heq => hr_not_in (heq ▸ List.mem_toFinset.mp hr')
        exact Finset.disjoint_left.mp (hDisj r' r hne).2.2 hxF' hxF

      have h_fold_step : foldOf (rs ++ [r]) maskF = quadMul (foldOf rs maskF) (compChoicesOf maskF r) := by
        dsimp only [foldOf]
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hU0_step : U0Of (rs ++ [r]) = U0Of rs ∪ F0 r := h_biU F0
      have hU1_step : U1Of (rs ++ [r]) = U1Of rs ∪ F1 r := h_biU F1
      have hU2_step : U2Of (rs ++ [r]) = U2Of rs ∪ F2 r := h_biU F2
      rw [h_fold_step, hU0_step, hU1_step, hU2_step]
      constructor
      · 
        intro qd hqd
        dsimp only [quadMul] at hqd
        rw [List.mem_flatMap] at hqd
        obtain ⟨⟨b0A, b1A, mA, wA⟩, ha_in, hqd_map⟩ := hqd
        rw [List.mem_map] at hqd_map
        obtain ⟨⟨b0C, b1C, mC, wC⟩, hc_in, hqd_eq⟩ := hqd_map
        subst hqd_eq
        obtain ⟨⟨a0, ha0, ha0_eq⟩, ⟨a1, ha1, ha1_eq⟩, ⟨a2, ha2, ha2_eq⟩, hwA⟩ := ih_supp _ ha_in
        obtain ⟨⟨s0, hs0, hs0_eq⟩, ⟨s1, hs1, hs1_eq⟩, ⟨s2, hs2, hs2_eq⟩, hwC⟩ := hr_supp _ hc_in
        dsimp only at ha0_eq ha1_eq ha2_eq hs0_eq hs1_eq hs2_eq ⊢
        refine ⟨⟨a0 ∪ s0, Finset.union_subset_union ha0 hs0, ?_⟩,
                ⟨a1 ∪ s1, Finset.union_subset_union ha1 hs1, ?_⟩,
                ⟨a2 ∪ s2, Finset.union_subset_union ha2 hs2, ?_⟩,
                Nat.mul_pos hwA hwC⟩
        · rw [ha0_eq, hs0_eq]; exact (Finset.sum_union (Disjoint.mono ha0 hs0 hDisj0)).symm
        · rw [ha1_eq, hs1_eq]; exact (Finset.sum_union (Disjoint.mono ha1 hs1 hDisj1)).symm
        · rw [ha2_eq, hs2_eq]; exact (Finset.sum_union (Disjoint.mono ha2 hs2 hDisj2)).symm
      · 
        intro b0 b1 outM
        rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
            Finset.inter_union_distrib_left]
        rw [h_quadMul_eval (foldOf rs maskF) (compChoicesOf maskF r)
          (U0Of rs) (U1Of rs) (U2Of rs) (F0 r) (F1 r) (F2 r)
          (T0 b0 ∩ U0Of rs) (T0 b0 ∩ F0 r) (T1 b1 ∩ U1Of rs) (T1 b1 ∩ F1 r)
          (T2 outM ∩ U2Of rs) (T2 outM ∩ F2 r)
          hDisj0 hDisj1 hDisj2
          Finset.inter_subset_right Finset.inter_subset_right
          Finset.inter_subset_right Finset.inter_subset_right
          Finset.inter_subset_right Finset.inter_subset_right
          ih_supp hr_supp]
        have hW_r : W maskF b0 b1 outM r =
            polarCompWeight S (cOf r hr_roots) (assignOf maskF b0 b1 outM) := by
          dsimp only [W]
          split_ifs; rfl
        rw [ih_eval b0 b1 outM, hr_eval b0 b1 outM, ← hW_r,
            List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

  
  have hU0_all : U0Of roots = Finset.range nL0 := by
    ext i
    dsimp only [U0Of, F0]
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_range,
      List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨_, _, hi, _⟩; exact hi
    · intro hi
      let c := compOf (Sum.inr (Sum.inl ⟨i, hi⟩))
      refine ⟨roots[c.val]'c.isLt, List.getElem_mem c.isLt, hi, (hCompL0 ⟨i, hi⟩ c).mp rfl⟩

  have hU1_all : U1Of roots = Finset.range nL1 := by
    ext j
    dsimp only [U1Of, F1]
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_range,
      List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨_, _, hj, _⟩; exact hj
    · intro hj
      let c := compOf (Sum.inr (Sum.inr (Sum.inl ⟨j, hj⟩)))
      refine ⟨roots[c.val]'c.isLt, List.getElem_mem c.isLt, hj, (hCompL1 ⟨j, hj⟩ c).mp rfl⟩

  have hU2_all : U2Of roots = Finset.range outRoots.length := by
    ext k
    dsimp only [U2Of, F2]
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_range,
      List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨_, _, hk, _⟩; exact hk
    · intro hk
      let c := compOf (Sum.inr (Sum.inr (Sum.inr ⟨k, hk⟩)))
      refine ⟨roots[c.val]'c.isLt, List.getElem_mem c.isLt, hk, (hCompOut ⟨k, hk⟩ c).mp rfl⟩

  have h_fold_roots := h_fold roots hRootsNd (fun _ hr => hr)

  constructor
  · 
    intro maskF qd hqd
    rw [h_horizFold_eq maskF] at hqd
    obtain ⟨⟨s0, hs0, hs0_eq⟩, ⟨s1, hs1, hs1_eq⟩, ⟨s2, hs2, hs2_eq⟩, hwt⟩ :=
      (h_fold_roots maskF).1 qd hqd
    rw [hU0_all] at hs0
    rw [hU1_all] at hs1
    rw [hU2_all] at hs2
    exact ⟨hs0_eq ▸ hMaskLt s0 nL0 (fun i hi => Finset.mem_range.mp (hs0 hi)),
           hs1_eq ▸ hMaskLt s1 nL1 (fun j hj => Finset.mem_range.mp (hs1 hj)),
           hs2_eq ▸ hMaskLt s2 outRoots.length (fun k hk => Finset.mem_range.mp (hs2 hk)),
           hwt⟩
  · 
    intro maskF b0 b1 outM hb0 hb1 hout
    change evalQuad (chdPsHorizFold nF xCnt nL0 nL1 vRoot roots edges outRoots maskF) b0 b1 outM =
      evalPolarSurface S (assignOf maskF b0 b1 outM)
    rw [h_horizFold_eq maskF]
    have h_ev := (h_fold_roots maskF).2 b0 b1 outM
    rw [hU0_all, hU1_all, hU2_all,
        Finset.inter_eq_left.mpr (Finset.filter_subset _ _),
        Finset.inter_eq_left.mpr (Finset.filter_subset _ _),
        Finset.inter_eq_left.mpr (Finset.filter_subset _ _),
        hMaskRecon nL0 b0 hb0,
        hMaskRecon nL1 b1 hb1,
        hMaskRecon outRoots.length outM hout] at h_ev
    dsimp only [foldOf] at h_ev
    rw [h_ev, h_list_prod_toFinset_rat roots (W maskF b0 b1 outM) hRootsNd]
    unfold evalPolarSurface
    symm
    apply Finset.prod_nbij (fun c : Fin roots.length => roots[c.val]'c.isLt)
    · intro c _
      exact List.mem_toFinset.mpr (List.getElem_mem c.isLt)
    · intro c₁ _ c₂ _ heq
      dsimp only at heq
      have h1 := h_cOf_self c₁ (List.getElem_mem c₁.isLt)
      have h2 := h_cOf_self c₂ (List.getElem_mem c₂.isLt)
      rw [← h1, ← h2]
      ext
      dsimp only [cOf]
      rw [heq]
    · intro r hr
      have hr_mem : r ∈ roots := List.mem_toFinset.mp hr
      exact ⟨cOf r hr_mem, Finset.mem_univ _, h_cOf_get r hr_mem⟩
    · intro c _
      have hc_mem : roots[c.val]'c.isLt ∈ roots := List.getElem_mem c.isLt
      dsimp only [W]
      split_ifs
      rw [h_cOf_self c hc_mem]


theorem chd_horiz_deloop_polar_surface : UfForestSpec → MatchingGenusSpec →
    ∀ (B : List ℕ) (col : ℕ → Bool) (c : Crossing) (s : Bool)
      (bNew : List ℕ) (col' : ℕ → Bool),
      IsBipartiteFrontier B col →
      IsBipartiteFrontier bNew col' →
      ChdSmoothSpec B col c s bNew col' →
      ChdHorizPolarSpec B col c s :=
by
  intro hUF hMG B col c s bNew col' hBip0 hBip1 hSm
  have h_unfold_bits : ∀ (c01 cOut : List (List ℕ)) (sm0 sm1 : KhSmoothData)
      (maskF : ℕ) (res0 res1 : Bool),
      (res0 && !res1) = false →
      khHorizDeloopAllBits B c01 cOut sm0 sm1 maskF res0 res1 =
        chdPsHorizFold c01.length (if Bool.beq res0 res1 then 2 else 1)
          sm0.loops.length sm1.loops.length
          (chdPsUfVRoot B c01 sm0 sm1 res0 res1)
          ((List.range (c01.length + (if Bool.beq res0 res1 then 2 else 1) +
            sm0.loops.length + sm1.loops.length)).filter (fun r =>
              Nat.beq ((chdPsUfVRoot B c01 sm0 sm1 res0 res1).getD r r) r))
          (sm0.glues.map (fun (n1, _) => chdPsNodeDisk B c01 res0 res1 n1))
          (cOut.map (fun cyc => chdPsNodeDisk B c01 res0 res1
            (((sm0.openPairs.find? (fun p => Nat.beq p.1 (cyc.headD 0))).map Prod.snd).getD 0)))
          maskF := by
    intro c01 cOut sm0 sm1 maskF res0 res1 h_rf
    unfold khHorizDeloopAllBits chdPsHorizFold chdPsUfVRoot chdPsNodeDisk
    simp only [h_rf, Bool.false_eq_true, ↓reduceIte]

  have h_card_sum_split : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (P : α ⊕ β → Prop) [DecidablePred P],
      (Finset.univ.filter P).card =
        (Finset.univ.filter (fun a : α => P (Sum.inl a))).card +
        (Finset.univ.filter (fun b : β => P (Sum.inr b))).card := by
    intro α β _ _ _ _ P _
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

  have h_mask0 : ∀ {m : ℕ} (j : Fin m), maskBits 0 j = false := by
    intro m j
    unfold maskBits khTestBit
    simp only [Nat.zero_shiftRight, Nat.zero_and]
    rfl

  unfold ChdHorizPolarSpec
  dsimp only
  constructor
  · intro M0 M1 res hM0 hM1
    set sm0 := khSmoothCrossing B M0 c res
    set sm1 := khSmoothCrossing B M1 c res
    set c01 := khCyclesOfMatchings M0 M1
    set cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
    set nF := c01.length
    set xCnt := if Bool.beq res res then 2 else 1
    set nL0 := sm0.loops.length
    set nL1 := sm1.loops.length
    set nVerts := nF + xCnt + nL0 + nL1
    set nodeDisk := chdPsNodeDisk B c01 res res
    set vRoot := chdPsUfVRoot B c01 sm0 sm1 res res
    set roots := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
    set edges := sm0.glues.map (fun (n1, _) => nodeDisk n1)
    set outRoots := cOut.map (fun cyc =>
      nodeDisk (((sm0.openPairs.find? (fun p => Nat.beq p.1 (cyc.headD 0))).map Prod.snd).getD 0))
    have h_rf : (res && !res) = false := by cases res <;> rfl
    obtain ⟨ptComp, vComp, hWit⟩ :=
      chd_ps_uf_disk_and_ambient_model hUF hMG B col c s bNew col' M0 M1 res res
        hBip0 hBip1 hSm hM0 hM1 h_rf
    obtain ⟨g, hGen, hChiAtt, _⟩ :=
      chd_ps_jacques_orbit_genus_law hMG B col c s bNew col' M0 M1 res res ptComp vComp
        hBip0 hBip1 hSm hM0 hM1 h_rf hWit
    obtain ⟨hRootsNd, _, _, _, _, hOutLt, hSurj, hVCompIff, _, hKer,
      hBdry01, hBdryL0, hBdryL1, hBdryOut⟩ := hWit
    let compOf : (Fin nF ⊕ (Fin nL0 ⊕ (Fin nL1 ⊕ Fin cOut.length))) → Fin roots.length :=
      Sum.elim (fun i => vComp i.val)
        (Sum.elim (fun i => vComp (nF + xCnt + i.val))
          (Sum.elim (fun j => vComp (nF + xCnt + nL0 + j.val))
            (fun k => vComp (outRoots.getD k.val 0))))
    let S_att : PolarSurface (Fin nF ⊕ (Fin nL0 ⊕ (Fin nL1 ⊕ Fin cOut.length))) :=
      { nComps := roots.length
        g := g
        d := fun _ => 0
        compOf := compOf
        pol := Sum.elim (fun _ => false)
          (Sum.elim (fun _ => true) (Sum.elim (fun _ => false) (fun _ => true))) }
    have hOutLen : outRoots.length = cOut.length := List.length_map _
    have hComp01Iff : ∀ (i : Fin nF) (rIdx : Fin roots.length),
        compOf (Sum.inl i) = rIdx ↔ Nat.beq (vRoot.getD i.val 0) (roots[rIdx.val]'rIdx.isLt) = true := by
      intro i rIdx
      exact hVCompIff i.val
        (Nat.lt_of_lt_of_le i.isLt
          (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)))
        rIdx
    have hCompL0Iff : ∀ (i : Fin nL0) (rIdx : Fin roots.length),
        compOf (Sum.inr (Sum.inl i)) = rIdx ↔
          Nat.beq (vRoot.getD (nF + xCnt + i.val) 0) (roots[rIdx.val]'rIdx.isLt) = true := by
      intro i rIdx
      exact hVCompIff (nF + xCnt + i.val)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt (nF + xCnt)) (Nat.le_add_right _ _))
        rIdx
    have hCompL1Iff : ∀ (j : Fin nL1) (rIdx : Fin roots.length),
        compOf (Sum.inr (Sum.inr (Sum.inl j))) = rIdx ↔
          Nat.beq (vRoot.getD (nF + xCnt + nL0 + j.val) 0) (roots[rIdx.val]'rIdx.isLt) = true := by
      intro j rIdx
      exact hVCompIff (nF + xCnt + nL0 + j.val) (Nat.add_lt_add_left j.isLt (nF + xCnt + nL0)) rIdx
    have hCompOutIff : ∀ (k : Fin cOut.length) (rIdx : Fin roots.length),
        compOf (Sum.inr (Sum.inr (Sum.inr k))) = rIdx ↔
          Nat.beq (vRoot.getD (outRoots.getD k.val 0) 0) (roots[rIdx.val]'rIdx.isLt) = true := by
      intro k rIdx
      exact hVCompIff (outRoots.getD k.val 0)
        (Nat.lt_of_lt_of_le (hOutLt k.val k.isLt)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        rIdx
    obtain ⟨hFoldBounds, hFoldEval⟩ :=
      chd_ps_bitmask_fold_eval nF xCnt nL0 nL1 cOut.length vRoot roots edges outRoots g compOf
        hRootsNd hOutLen hComp01Iff hCompL0Iff hCompL1Iff hCompOutIff hGen
    refine ⟨?_, S_att, ptComp, hSurj, rfl, fun _ => rfl, hKer, hBdry01, hBdryL0, hBdryL1, hBdryOut, ?_, ?_⟩
    · intro mF qd hqd
      rw [h_unfold_bits c01 cOut sm0 sm1 mF res res h_rf] at hqd
      exact hFoldBounds mF qd hqd
    · intro rIdx
      unfold polarChiPunc
      change 2 - 2 * (g rIdx : ℤ) -
          ((Finset.univ.filter (fun x => compOf x = rIdx)).card : ℤ) = _
      rw [h_card_sum_split, h_card_sum_split, h_card_sum_split]
      have hc1 : (Finset.univ.filter (fun i : Fin nF => compOf (Sum.inl i) = rIdx)).card =
          ((List.range nF).filter (fun i =>
            Nat.beq (vRoot.getD i 0) (roots[rIdx.val]'rIdx.isLt))).length :=
        h_fin_filter_card nF _ _ (fun i => hComp01Iff i rIdx)
      have hc2 : (Finset.univ.filter (fun i : Fin nL0 => compOf (Sum.inr (Sum.inl i)) = rIdx)).card =
          ((List.range nL0).filter (fun i =>
            Nat.beq (vRoot.getD (nF + xCnt + i) 0) (roots[rIdx.val]'rIdx.isLt))).length :=
        h_fin_filter_card nL0 _ _ (fun i => hCompL0Iff i rIdx)
      have hc3 : (Finset.univ.filter (fun j : Fin nL1 =>
          compOf (Sum.inr (Sum.inr (Sum.inl j))) = rIdx)).card =
          ((List.range nL1).filter (fun j =>
            Nat.beq (vRoot.getD (nF + xCnt + nL0 + j) 0) (roots[rIdx.val]'rIdx.isLt))).length :=
        h_fin_filter_card nL1 _ _ (fun j => hCompL1Iff j rIdx)
      have hc4 : (Finset.univ.filter (fun k : Fin cOut.length =>
          compOf (Sum.inr (Sum.inr (Sum.inr k))) = rIdx)).card =
          ((List.range outRoots.length).filter (fun idx =>
            Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) (roots[rIdx.val]'rIdx.isLt))).length := by
        rw [hOutLen]
        exact h_fin_filter_card cOut.length _ _ (fun k => hCompOutIff k rIdx)
      have h_assoc4 : ∀ a b c d : ℕ, a + (b + (c + d)) = a + b + c + d := fun _ _ _ _ => by omega
      rw [hc1, hc2, hc3, hc4, h_assoc4]
      exact hChiAtt rfl rIdx
    · intro mF b0 b1 outM hb0 hb1 hout
      rw [h_unfold_bits c01 cOut sm0 sm1 mF res res h_rf]
      exact hFoldEval mF b0 b1 outM hb0 hb1 hout
  · intro M hM
    set sm0 := khSmoothCrossing B M c false
    set sm1 := khSmoothCrossing B M c true
    set c01 := khCyclesOfMatchings M M
    set cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
    set nF := c01.length
    set xCnt := if Bool.beq false true then 2 else 1
    set nL0 := sm0.loops.length
    set nL1 := sm1.loops.length
    set nVerts := nF + xCnt + nL0 + nL1
    set nodeDisk := chdPsNodeDisk B c01 false true
    set vRoot := chdPsUfVRoot B c01 sm0 sm1 false true
    set roots := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
    set edges := sm0.glues.map (fun (n1, _) => nodeDisk n1)
    set outRoots := cOut.map (fun cyc =>
      nodeDisk (((sm0.openPairs.find? (fun p => Nat.beq p.1 (cyc.headD 0))).map Prod.snd).getD 0))
    have h_rf : (false && !true) = false := rfl
    obtain ⟨ptComp, vComp, hWit⟩ :=
      chd_ps_uf_disk_and_ambient_model hUF hMG B col c s bNew col' M M false true
        hBip0 hBip1 hSm hM hM h_rf
    obtain ⟨g, hGen, _, hChiSad⟩ :=
      chd_ps_jacques_orbit_genus_law hMG B col c s bNew col' M M false true ptComp vComp
        hBip0 hBip1 hSm hM hM h_rf hWit
    obtain ⟨hRootsNd, _, _, _, _, hOutLt, hSurj, hVCompIff, _, hKer,
      _, hBdryL0, hBdryL1, hBdryOut⟩ := hWit
    let compOf_sad : (Fin nL0 ⊕ (Fin nL1 ⊕ Fin cOut.length)) → Fin roots.length :=
      Sum.elim (fun i => vComp (nF + xCnt + i.val))
        (Sum.elim (fun j => vComp (nF + xCnt + nL0 + j.val))
          (fun k => vComp (outRoots.getD k.val 0)))
    let compOf_full : (Fin nF ⊕ (Fin nL0 ⊕ (Fin nL1 ⊕ Fin cOut.length))) → Fin roots.length :=
      Sum.elim (fun i => vComp i.val) compOf_sad
    let S_full : PolarSurface (Fin nF ⊕ (Fin nL0 ⊕ (Fin nL1 ⊕ Fin cOut.length))) :=
      { nComps := roots.length
        g := g
        d := fun _ => 0
        compOf := compOf_full
        pol := Sum.elim (fun _ => false)
          (Sum.elim (fun _ => true) (Sum.elim (fun _ => false) (fun _ => true))) }
    let S_sad : PolarSurface (Fin nL0 ⊕ (Fin nL1 ⊕ Fin cOut.length)) :=
      { nComps := roots.length
        g := g
        d := fun _ => 0
        compOf := compOf_sad
        pol := Sum.elim (fun _ => true) (Sum.elim (fun _ => false) (fun _ => true)) }
    have hOutLen : outRoots.length = cOut.length := List.length_map _
    have hComp01Iff : ∀ (i : Fin nF) (rIdx : Fin roots.length),
        compOf_full (Sum.inl i) = rIdx ↔
          Nat.beq (vRoot.getD i.val 0) (roots[rIdx.val]'rIdx.isLt) = true := by
      intro i rIdx
      exact hVCompIff i.val
        (Nat.lt_of_lt_of_le i.isLt
          (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)))
        rIdx
    have hCompL0Iff : ∀ (i : Fin nL0) (rIdx : Fin roots.length),
        compOf_full (Sum.inr (Sum.inl i)) = rIdx ↔
          Nat.beq (vRoot.getD (nF + xCnt + i.val) 0) (roots[rIdx.val]'rIdx.isLt) = true := by
      intro i rIdx
      exact hVCompIff (nF + xCnt + i.val)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt (nF + xCnt)) (Nat.le_add_right _ _))
        rIdx
    have hCompL1Iff : ∀ (j : Fin nL1) (rIdx : Fin roots.length),
        compOf_full (Sum.inr (Sum.inr (Sum.inl j))) = rIdx ↔
          Nat.beq (vRoot.getD (nF + xCnt + nL0 + j.val) 0) (roots[rIdx.val]'rIdx.isLt) = true := by
      intro j rIdx
      exact hVCompIff (nF + xCnt + nL0 + j.val) (Nat.add_lt_add_left j.isLt (nF + xCnt + nL0)) rIdx
    have hCompOutIff : ∀ (k : Fin cOut.length) (rIdx : Fin roots.length),
        compOf_full (Sum.inr (Sum.inr (Sum.inr k))) = rIdx ↔
          Nat.beq (vRoot.getD (outRoots.getD k.val 0) 0) (roots[rIdx.val]'rIdx.isLt) = true := by
      intro k rIdx
      exact hVCompIff (outRoots.getD k.val 0)
        (Nat.lt_of_lt_of_le (hOutLt k.val k.isLt)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        rIdx
    obtain ⟨hFoldBounds, hFoldEval⟩ :=
      chd_ps_bitmask_fold_eval nF xCnt nL0 nL1 cOut.length vRoot roots edges outRoots g compOf_full
        hRootsNd hOutLen hComp01Iff hCompL0Iff hCompL1Iff hCompOutIff hGen
    refine ⟨?_, S_sad, ptComp, hSurj, rfl, fun _ => rfl, hKer, hBdryL0, hBdryL1, hBdryOut, ?_, ?_⟩
    · intro qd hqd
      rw [h_unfold_bits c01 cOut sm0 sm1 0 false true h_rf] at hqd
      exact hFoldBounds 0 qd hqd
    · intro rIdx
      unfold polarChiPunc
      change 2 - 2 * (g rIdx : ℤ) -
          ((Finset.univ.filter (fun x => compOf_sad x = rIdx)).card : ℤ) = _
      rw [h_card_sum_split, h_card_sum_split]
      have hc2 : (Finset.univ.filter (fun i : Fin nL0 => compOf_sad (Sum.inl i) = rIdx)).card =
          ((List.range nL0).filter (fun i =>
            Nat.beq (vRoot.getD (nF + xCnt + i) 0) (roots[rIdx.val]'rIdx.isLt))).length :=
        h_fin_filter_card nL0 _ _ (fun i => hCompL0Iff i rIdx)
      have hc3 : (Finset.univ.filter (fun j : Fin nL1 =>
          compOf_sad (Sum.inr (Sum.inl j)) = rIdx)).card =
          ((List.range nL1).filter (fun j =>
            Nat.beq (vRoot.getD (nF + xCnt + nL0 + j) 0) (roots[rIdx.val]'rIdx.isLt))).length :=
        h_fin_filter_card nL1 _ _ (fun j => hCompL1Iff j rIdx)
      have hc4 : (Finset.univ.filter (fun k : Fin cOut.length =>
          compOf_sad (Sum.inr (Sum.inr k)) = rIdx)).card =
          ((List.range outRoots.length).filter (fun idx =>
            Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) (roots[rIdx.val]'rIdx.isLt))).length := by
        rw [hOutLen]
        exact h_fin_filter_card cOut.length _ _ (fun k => hCompOutIff k rIdx)
      have h_assoc3 : ∀ a b c : ℕ, a + (b + c) = a + b + c := fun _ _ _ => by omega
      rw [hc2, hc3, hc4, h_assoc3]
      exact hChiSad rfl rfl rfl rIdx
    · intro b0 b1 outM hb0 hb1 hout
      rw [h_unfold_bits c01 cOut sm0 sm1 0 false true h_rf]
      rw [hFoldEval 0 b0 b1 outM hb0 hb1 hout]
      set assign_rest : (Fin nL0 ⊕ (Fin nL1 ⊕ Fin cOut.length)) → Bool :=
        Sum.elim (maskBits b0) (Sum.elim (maskBits b1) (maskBits outM))
      change evalPolarSurface S_full (Sum.elim (maskBits 0) assign_rest) =
        evalPolarSurface S_sad assign_rest
      unfold evalPolarSurface
      refine Finset.prod_congr rfl (fun rIdx _ => ?_)
      unfold polarCompWeight polarCompZeros
      have h_zeros_eq :
          (Finset.univ.filter (fun x : Fin nF ⊕ (Fin nL0 ⊕ (Fin nL1 ⊕ Fin cOut.length)) =>
            S_full.compOf x = rIdx ∧
            Sum.elim (maskBits 0) assign_rest x ≠ S_full.pol x)).card =
          (Finset.univ.filter (fun y : Fin nL0 ⊕ (Fin nL1 ⊕ Fin cOut.length) =>
            S_sad.compOf y = rIdx ∧ assign_rest y ≠ S_sad.pol y)).card := by
        rw [h_card_sum_split]
        have hz0 : (Finset.univ.filter (fun i : Fin nF =>
            S_full.compOf (Sum.inl i) = rIdx ∧
            Sum.elim (maskBits 0) assign_rest (Sum.inl i) ≠ S_full.pol (Sum.inl i))).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _
          simp [S_full, h_mask0]
        rw [hz0, zero_add]
        rfl
      change (if 0 + g rIdx +
          (Finset.univ.filter (fun x =>
            S_full.compOf x = rIdx ∧
            Sum.elim (maskBits 0) assign_rest x ≠ S_full.pol x)).card = 1
          then (2 : ℚ) ^ (g rIdx) else 0) =
        (if 0 + g rIdx +
          (Finset.univ.filter (fun y =>
            S_sad.compOf y = rIdx ∧ assign_rest y ≠ S_sad.pol y)).card = 1
          then (2 : ℚ) ^ (g rIdx) else 0)
      rw [h_zeros_eq]


theorem chd_horiz_attach_comp_functoriality : MatchingGenusSpec → PolarSurfaceSpec → ComposePolarSpec →
    ∀ (B : List ℕ) (col : ℕ → Bool) (c : Crossing) (s : Bool)
      (bNew : List ℕ) (col' : ℕ → Bool),
      IsBipartiteFrontier B col →
      IsBipartiteFrontier bNew col' →
      ChdSmoothSpec B col c s bNew col' →
      ChdHorizPolarSpec B col c s →
      ∀ (M0 M1 M2 : KhMatching) (res : Bool) (f g : ℕ → ℚ) (b0 b2 outM : ℕ),
        IsBipartiteMatching B col M0 →
        IsBipartiteMatching B col M1 →
        IsBipartiteMatching B col M2 →
        horizAttachMap B c res M0 M2 (cobCompQ M0 M1 M2 f g) b0 b2 outM =
          ((List.range (1 <<< (khSmoothCrossing B M1 c res).loops.length)).map (fun b1 =>
            cobCompQ (khSmoothCrossing B M0 c res).mNew (khSmoothCrossing B M1 c res).mNew
              (khSmoothCrossing B M2 c res).mNew
              (horizAttachMap B c res M0 M1 f b0 b1)
              (horizAttachMap B c res M1 M2 g b1 b2) outM)).sum :=
by
  intro hMG hPS hCP B col c s bNew col' hBip0 hBip1 hSm hPolar M0 M1 M2 res f g b0 b2 outM hM0 hM1 hM2
  dsimp only [horizAttachMap, cobCompQ]
  unfold ChdSmoothSpec at hSm
  dsimp only at hSm
  unfold ChdHorizPolarSpec at hPolar
  have hPolar1 := hPolar.1
  clear hPolar
  dsimp only at hPolar1
  unfold ComposePolarSpec at hCP
  dsimp only at hCP

  obtain ⟨_, _, _, _, _, _, hNdLbl, hNdLblInj, hOpenSurj, hSmWalk⟩ := hSm
  have hW0 := hSmWalk M0 res hM0
  have hW1 := hSmWalk M1 res hM1
  have hW2 := hSmWalk M2 res hM2
  clear hSmWalk

  obtain ⟨_, _, _, hMNew0, _, hμ0_B, hμ0_cr, _, hLoops0, _, _, _, hOpenEqv0, _, _⟩ := hW0
  obtain ⟨_, _, _, hMNew1, _, hμ1_B, hμ1_cr, _, hLoops1, _, _, hLoopOrOpen1, hOpenEqv1, _, _⟩ := hW1
  obtain ⟨_, _, _, hMNew2, _, hμ2_B, _, _, hLoops2, _, _, _, hOpenEqv2, _, _⟩ := hW2

  have hPol02_all := hPolar1 M0 M2 res hM0 hM2
  have hPol01_all := hPolar1 M0 M1 res hM0 hM1
  have hPol12_all := hPolar1 M1 M2 res hM1 hM2
  clear hPolar1

  have hCP_B_all := hCP B col hBip0 M0 M1 M2 hM0 hM1 hM2
  have hCP_new_all := hCP bNew col' hBip1
    (khSmoothCrossing B M0 c res).mNew
    (khSmoothCrossing B M1 c res).mNew
    (khSmoothCrossing B M2 c res).mNew
    hMNew0 hMNew1 hMNew2
  clear hCP

  obtain ⟨hB_pw, _, _, _, hM_spec_B, _, hCycs_B⟩ := hMG.2 B col hBip0
  have hB_nd : B.Nodup := hB_pw.nodup
  obtain ⟨_, _, _, _, hPart_M0⟩ := hM_spec_B M0 hM0
  obtain ⟨_, _, _, _, hPart_M1⟩ := hM_spec_B M1 hM1
  obtain ⟨_, _, _, _, hPart_M2⟩ := hM_spec_B M2 hM2
  clear hM_spec_B
  obtain ⟨_, _, hC01_in, _, _⟩ := hCycs_B M0 M1 hM0 hM1
  obtain ⟨_, _, hC12_in, _, _⟩ := hCycs_B M1 M2 hM1 hM2
  obtain ⟨_, _, hC02_in, hC02_idx, _⟩ := hCycs_B M0 M2 hM0 hM2
  clear hCycs_B

  obtain ⟨_, _, _, _, hM_spec_new, _, hCycs_new⟩ := hMG.2 bNew col' hBip1
  obtain ⟨_, _, _, _, hPart_mNew0⟩ := hM_spec_new (khSmoothCrossing B M0 c res).mNew hMNew0
  obtain ⟨_, _, _, _, hPart_mNew1⟩ := hM_spec_new (khSmoothCrossing B M1 c res).mNew hMNew1
  obtain ⟨_, _, _, _, hPart_mNew2⟩ := hM_spec_new (khSmoothCrossing B M2 c res).mNew hMNew2
  clear hM_spec_new
  obtain ⟨_, _, hCOut01_in, hCOut01_idx, _⟩ :=
    hCycs_new (khSmoothCrossing B M0 c res).mNew (khSmoothCrossing B M1 c res).mNew hMNew0 hMNew1
  obtain ⟨_, _, hCOut12_in, hCOut12_idx, _⟩ :=
    hCycs_new (khSmoothCrossing B M1 c res).mNew (khSmoothCrossing B M2 c res).mNew hMNew1 hMNew2
  obtain ⟨_, _, hCOut02_in, _, _⟩ :=
    hCycs_new (khSmoothCrossing B M0 c res).mNew (khSmoothCrossing B M2 c res).mNew hMNew0 hMNew2
  clear hCycs_new

  
  generalize (chdCrossingPorts B c).1 = glues at *
  generalize (chdCrossingPorts B c).2 = openPairs at *
  generalize khSmoothCrossing B M0 c res = sm0 at *
  generalize khSmoothCrossing B M1 c res = sm1 at *
  generalize khSmoothCrossing B M2 c res = sm2 at *
  generalize khCyclesOfMatchings M0 M1 = c01 at *
  generalize khCyclesOfMatchings M1 M2 = c12 at *
  generalize khCyclesOfMatchings M0 M2 = c02 at *
  generalize khCyclesOfMatchings sm0.mNew sm1.mNew = cOut01 at *
  generalize khCyclesOfMatchings sm1.mNew sm2.mNew = cOut12 at *
  generalize khCyclesOfMatchings sm0.mNew sm2.mNew = cOut02 at *
  generalize chdMatchAdj B M0 res = μ₀ at *
  generalize chdMatchAdj B M1 res = μ₁ at *
  generalize chdMatchAdj B M2 res = μ₂ at *
  generalize khHorizDeloopAllBits B c02 cOut02 sm0 sm2 = hd02 at *
  generalize khHorizDeloopAllBits B c01 cOut01 sm0 sm1 = hd01 at *
  generalize khHorizDeloopAllBits B c12 cOut12 sm1 sm2 = hd12 at *
  generalize khComposeBasis M0 = cbB at *
  generalize khComposeBasis sm0.mNew = cbNew at *

  set kB := B.length
  set nNodes := kB + 4
  set openNds := openPairs.map Prod.snd
  set ndOfLbl : ℕ → ℕ := fun lbl => ((openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0

  have h_sum_zero : ∀ {α : Type} (l : List α) (F : α → ℚ), (∀ x ∈ l, F x = 0) → (l.map F).sum = 0 := by
    intro α l F h0
    rw [List.map_congr_left h0, List.map_const', List.sum_replicate, nsmul_zero]

  
  by_cases h_in :
      b0 < (1 <<< sm0.loops.length) ∧
      b2 < (1 <<< sm2.loops.length) ∧
      outM < (1 <<< cOut02.length)
  swap
  · 
    have hLHS0 : ((List.range (1 <<< c02.length)).map (fun m02 =>
        (((List.range (1 <<< c01.length)).map (fun m01 =>
          ((List.range (1 <<< c12.length)).map (fun m12 =>
            f m01 * g m12 *
              (((cbB m01 M1 m12 M2).filter (fun p => Nat.beq p.1 m02)).map
                (fun p => (p.2 : ℚ))).sum)).sum)).sum) *
          (((hd02 m02 res res).filter (fun qd =>
            Nat.beq qd.1 b0 && Nat.beq qd.2.1 b2 && Nat.beq qd.2.2.1 outM)).map
            (fun qd => (qd.2.2.2 : ℚ))).sum)).sum = 0 := by
      apply h_sum_zero
      intro m02 _
      have h_nil : (hd02 m02 res res).filter (fun qd =>
          Nat.beq qd.1 b0 && Nat.beq qd.2.1 b2 && Nat.beq qd.2.2.1 outM) = [] := by
        rw [List.filter_eq_nil_iff]
        intro qd hqd
        obtain ⟨hq1, hq2, hq3, _⟩ := hPol02_all.1 m02 qd hqd
        simp only [Bool.and_eq_true, Nat.beq_eq]
        rintro ⟨⟨rfl, rfl⟩, rfl⟩
        exact h_in ⟨hq1, hq2, hq3⟩
      rw [h_nil]
      simp
    have hRHS0 : ((List.range (1 <<< sm1.loops.length)).map (fun b1 =>
        ((List.range (1 <<< cOut01.length)).map (fun u01 =>
          ((List.range (1 <<< cOut12.length)).map (fun u12 =>
            (((List.range (1 <<< c01.length)).map (fun m01 =>
              f m01 *
                (((hd01 m01 res res).filter (fun qd =>
                  Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 u01)).map
                  (fun qd => (qd.2.2.2 : ℚ))).sum)).sum) *
            (((List.range (1 <<< c12.length)).map (fun m12 =>
              g m12 *
                (((hd12 m12 res res).filter (fun qd =>
                  Nat.beq qd.1 b1 && Nat.beq qd.2.1 b2 && Nat.beq qd.2.2.1 u12)).map
                  (fun qd => (qd.2.2.2 : ℚ))).sum)).sum) *
            (((cbNew u01 sm1.mNew u12 sm2.mNew).filter (fun p =>
              Nat.beq p.1 outM)).map (fun p => (p.2 : ℚ))).sum)).sum)).sum)).sum = 0 := by
      apply h_sum_zero
      intro b1 _
      apply h_sum_zero
      intro u01 _
      apply h_sum_zero
      intro u12 _
      by_cases hb0 : b0 < (1 <<< sm0.loops.length)
      · by_cases hb2 : b2 < (1 <<< sm2.loops.length)
        · have hout : ¬ (outM < (1 <<< cOut02.length)) := fun h3 => h_in ⟨hb0, hb2, h3⟩
          have h_nil : (cbNew u01 sm1.mNew u12 sm2.mNew).filter
              (fun p => Nat.beq p.1 outM) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp
            have hp1 := hCP_new_all.1 u01 u12 p hp
            simp only [Nat.beq_eq]
            rintro rfl
            exact hout hp1
          rw [h_nil]
          simp
        · have h_att12 : ((List.range (1 <<< c12.length)).map (fun m12 =>
              g m12 *
                (((hd12 m12 res res).filter (fun qd =>
                  Nat.beq qd.1 b1 && Nat.beq qd.2.1 b2 && Nat.beq qd.2.2.1 u12)).map
                  (fun qd => (qd.2.2.2 : ℚ))).sum)).sum = 0 := by
            apply h_sum_zero
            intro m12 _
            have h_nil : (hd12 m12 res res).filter (fun qd =>
                Nat.beq qd.1 b1 && Nat.beq qd.2.1 b2 && Nat.beq qd.2.2.1 u12) = [] := by
              rw [List.filter_eq_nil_iff]
              intro qd hqd
              obtain ⟨_, hq2, _, _⟩ := hPol12_all.1 m12 qd hqd
              simp only [Bool.and_eq_true, Nat.beq_eq]
              rintro ⟨⟨_, rfl⟩, _⟩
              exact hb2 hq2
            rw [h_nil]
            simp
          rw [h_att12, mul_zero, zero_mul]
      · have h_att01 : ((List.range (1 <<< c01.length)).map (fun m01 =>
            f m01 *
              (((hd01 m01 res res).filter (fun qd =>
                Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 u01)).map
                (fun qd => (qd.2.2.2 : ℚ))).sum)).sum = 0 := by
          apply h_sum_zero
          intro m01 _
          have h_nil : (hd01 m01 res res).filter (fun qd =>
              Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 u01) = [] := by
            rw [List.filter_eq_nil_iff]
            intro qd hqd
            obtain ⟨hq1, _, _, _⟩ := hPol01_all.1 m01 qd hqd
            simp only [Bool.and_eq_true, Nat.beq_eq]
            rintro ⟨⟨rfl, _⟩, _⟩
            exact hb0 hq1
          rw [h_nil]
          simp
        rw [h_att01, zero_mul, zero_mul]
    rw [hLHS0]
    exact hRHS0.symm

  
  obtain ⟨hb0, hb2, hout⟩ := h_in
  obtain ⟨hPS_reindex, hPS_iso, hPS_union, hPS_glued, _, _, _⟩ := hPS

  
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

  have h_partner_not_mem : ∀ (B' : List ℕ) (col_b : ℕ → Bool) (M' : KhMatching),
      IsBipartiteFrontier B' col_b → IsBipartiteMatching B' col_b M' →
      ∀ z : ℕ, z ∉ B' → khPartner M' z = z := by
    intro B' col_b M' hBip' hM' z hz
    obtain ⟨_, _, _, _, hM'_spec, _, _⟩ := hMG.2 B' col_b hBip'
    obtain ⟨_, _, _, hPairs', _⟩ := hM'_spec M' hM'
    unfold khPartner
    cases hfind : M'.find? (fun p => Nat.beq p.1 z || Nat.beq p.2 z) with
    | none => rfl
    | some uv =>
      exfalso
      obtain ⟨huv_mem, hpred⟩ := h_find_mem_pred M' _ uv hfind
      obtain ⟨huB, hvB, _⟩ := hPairs' uv huv_mem
      simp only [Bool.or_eq_true, Nat.beq_eq] at hpred
      rcases hpred with rfl | rfl <;> exact hz ‹_›

  have h_eqv_mono : ∀ {α : Type} {r₁ r₂ : α → α → Prop},
      (∀ a b, r₁ a b → r₂ a b) → ∀ {a b : α}, Relation.EqvGen r₁ a b → Relation.EqvGen r₂ a b := by
    intro α r₁ r₂ hsub a b heqv
    induction heqv with
    | rel x y hxy => exact Relation.EqvGen.rel x y (hsub x y hxy)
    | refl x => exact Relation.EqvGen.refl x
    | symm x y _ ih => exact Relation.EqvGen.symm x y ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans x y z ih₁ ih₂

  have h_sum_range : ∀ (n : ℕ) (F : ℕ → ℚ),
      ((List.range n).map F).sum = ∑ x ∈ Finset.range n, F x := by
    intro n F
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, ih, Finset.sum_range_succ]

  have h_sum_ite_card_fiber : ∀ {α C : Type} [Fintype α] [DecidableEq C]
      (P : α → Prop) [DecidablePred P] {m : ℕ} (f_m : α → Fin m) (Q : Fin m → C) (c_t : C),
      (∑ r : Fin m, if Q r = c_t then ((Finset.univ.filter (fun x : α => P x ∧ f_m x = r)).card : ℤ) else 0) =
      ((Finset.univ.filter (fun x : α => P x ∧ Q (f_m x) = c_t)).card : ℤ) := by
    intro α C _ _ P _ m f_m Q c_t
    have hL : ∀ r : Fin m,
        (if Q r = c_t then ((Finset.univ.filter (fun x : α => P x ∧ f_m x = r)).card : ℤ) else 0) =
        ∑ x : α, (if f_m x = r then (if P x ∧ Q r = c_t then (1 : ℤ) else 0) else 0) := by
      intro r
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
      by_cases hQr : Q r = c_t
      · simp only [hQr, ↓reduceIte]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hP : P x <;> by_cases hf : f_m x = r <;> simp [hP, hf]
      · simp only [hQr, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hf : f_m x = r <;> simp [hf]
    simp_rw [hL]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]

  have h_sum_comp_fiber : ∀ {n₀ n₁ n₂ : ℕ} (π_A : Fin n₀ → Fin n₁) (π_B : Fin n₁ → Fin n₂)
      (f₀ : Fin n₀ → ℤ) (f₁ : Fin n₁ → ℤ) (f₂ : Fin n₂ → ℤ),
      (∀ b : Fin n₁, f₁ b = ∑ a ∈ Finset.univ.filter (fun a => π_A a = b), f₀ a) →
      (∀ d : Fin n₂, f₂ d = ∑ b ∈ Finset.univ.filter (fun b => π_B b = d), f₁ b) →
      ∀ d : Fin n₂, f₂ d = ∑ a ∈ Finset.univ.filter (fun a => π_B (π_A a) = d), f₀ a := by
    intro n₀ n₁ n₂ π_A π_B f₀ f₁ f₂ hf₁ hf₂ d
    rw [hf₂ d]
    simp_rw [hf₁, Finset.sum_filter]
    have h_in_s : ∀ b : Fin n₁,
        (if π_B b = d then ∑ a : Fin n₀, (if π_A a = b then f₀ a else 0) else 0) =
        ∑ a : Fin n₀, (if π_A a = b then (if π_B b = d then f₀ a else 0) else 0) := by
      intro b
      by_cases hb : π_B b = d <;> simp [hb]
    simp_rw [h_in_s]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

  have h_quot_comp : ∀ {W X Y : Type} (π_A : W → X) (π_B : X → Y)
      (R_A R_B0 : W → W → Prop) (R_B : X → X → Prop),
      Function.Surjective π_A →
      (∀ w₁ w₂ : W, π_A w₁ = π_A w₂ ↔ Relation.EqvGen R_A w₁ w₂) →
      (∀ x₁ x₂ : X, π_B x₁ = π_B x₂ ↔ Relation.EqvGen R_B x₁ x₂) →
      (∀ x₁ x₂ : X, R_B x₁ x₂ ↔ ∃ u₁ u₂ : W, R_B0 u₁ u₂ ∧ π_A u₁ = x₁ ∧ π_A u₂ = x₂) →
      ∀ w₁ w₂ : W, π_B (π_A w₁) = π_B (π_A w₂) ↔
        Relation.EqvGen (fun u v => R_A u v ∨ R_B0 u v) w₁ w₂ := by
    intro W X Y π_A π_B R_A R_B0 R_B hSurjA hKA hKB hRB w₁ w₂
    constructor
    · intro heq
      have hEB : Relation.EqvGen R_B (π_A w₁) (π_A w₂) := (hKB _ _).mp heq
      have h_lift : ∀ {x₁ x₂ : X}, Relation.EqvGen R_B x₁ x₂ →
          ∀ a₁ a₂ : W, π_A a₁ = x₁ → π_A a₂ = x₂ →
            Relation.EqvGen (fun u v => R_A u v ∨ R_B0 u v) a₁ a₂ := by
        intro x₁ x₂ hE
        induction hE with
        | rel x y hxy =>
          intro a₁ a₂ ha₁ ha₂
          obtain ⟨u₁, u₂, h0, hu₁, hu₂⟩ := (hRB x y).mp hxy
          have h1 : Relation.EqvGen (fun u v => R_A u v ∨ R_B0 u v) a₁ u₁ :=
            h_eqv_mono (fun _ _ h => Or.inl h) ((hKA a₁ u₁).mp (ha₁.trans hu₁.symm))
          have h2 : Relation.EqvGen (fun u v => R_A u v ∨ R_B0 u v) u₁ u₂ :=
            Relation.EqvGen.rel u₁ u₂ (Or.inr h0)
          have h3 : Relation.EqvGen (fun u v => R_A u v ∨ R_B0 u v) u₂ a₂ :=
            h_eqv_mono (fun _ _ h => Or.inl h) ((hKA u₂ a₂).mp (hu₂.trans ha₂.symm))
          exact Relation.EqvGen.trans a₁ u₂ a₂ (Relation.EqvGen.trans a₁ u₁ u₂ h1 h2) h3
        | refl x =>
          intro a₁ a₂ ha₁ ha₂
          exact h_eqv_mono (fun _ _ h => Or.inl h) ((hKA a₁ a₂).mp (ha₁.trans ha₂.symm))
        | symm x y _ ih =>
          intro a₁ a₂ ha₁ ha₂
          exact Relation.EqvGen.symm a₂ a₁ (ih a₂ a₁ ha₂ ha₁)
        | trans x y z _ _ ih₁ ih₂ =>
          intro a₁ a₂ ha₁ ha₂
          obtain ⟨ay, hay⟩ := hSurjA y
          exact Relation.EqvGen.trans a₁ ay a₂ (ih₁ a₁ ay ha₁ hay) (ih₂ ay a₂ hay ha₂)
      exact h_lift hEB w₁ w₂ rfl rfl
    · intro hE
      induction hE with
      | rel u v huv =>
        rcases huv with hA | hB0
        · rw [(hKA u v).mpr (Relation.EqvGen.rel u v hA)]
        · exact (hKB _ _).mpr (Relation.EqvGen.rel _ _ ((hRB _ _).mpr ⟨u, v, hB0, rfl, rfl⟩))
      | refl u => rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂

  
  let R_comp (x y : Fin nNodes) : Prop :=
    μ₀ x.val = y.val ∨ μ₁ x.val = y.val ∨ μ₂ x.val = y.val ∨
    (x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues
  let E_comp (u v : Fin nNodes) : Prop := Relation.EqvGen R_comp u v
  let I_ext : Type :=
    Fin c01.length ⊕ (Fin c12.length ⊕ (Fin sm0.loops.length ⊕ (Fin sm2.loops.length ⊕ Fin cOut02.length)))

  
  
  
  obtain ⟨_, S_B, pt_B, hSurj_B, hPol_B, hD0_B, hKer_B, hComp01_B, hComp12_B, hComp02_B, hChi_B, hEval_B⟩ :=
    hCP_B_all
  obtain ⟨_, S_02, pt_02, hSurj_02, hPol_02, hD0_02, hKer_02, hComp02_02, hCompL0_02, hCompL2_02, hCompOut_02, hChi_02, hEval_02⟩ :=
    hPol02_all

  let I_B : Type := Fin c01.length ⊕ (Fin c12.length ⊕ Fin c02.length)
  let I_02 : Type := Fin c02.length ⊕ (Fin sm0.loops.length ⊕ (Fin sm2.loops.length ⊕ Fin cOut02.length))
  let U_LHS : PolarSurface (I_B ⊕ I_02) := polarDisjointUnion S_B S_02

  let e_LHS : (I_ext ⊕ (Fin c02.length ⊕ Fin c02.length)) ≃ (I_B ⊕ I_02) :=
    { toFun := fun x => match x with
        | Sum.inl (Sum.inl i01) => Sum.inl (Sum.inl i01)
        | Sum.inl (Sum.inr (Sum.inl i12)) => Sum.inl (Sum.inr (Sum.inl i12))
        | Sum.inl (Sum.inr (Sum.inr (Sum.inl l0))) => Sum.inr (Sum.inr (Sum.inl l0))
        | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl l2)))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl l2)))
        | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr kOut)))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr kOut)))
        | Sum.inr (Sum.inl k02) => Sum.inl (Sum.inr (Sum.inr k02))
        | Sum.inr (Sum.inr k02) => Sum.inr (Sum.inl k02)
      invFun := fun y => match y with
        | Sum.inl (Sum.inl i01) => Sum.inl (Sum.inl i01)
        | Sum.inl (Sum.inr (Sum.inl i12)) => Sum.inl (Sum.inr (Sum.inl i12))
        | Sum.inl (Sum.inr (Sum.inr k02)) => Sum.inr (Sum.inl k02)
        | Sum.inr (Sum.inl k02) => Sum.inr (Sum.inr k02)
        | Sum.inr (Sum.inr (Sum.inl l0)) => Sum.inl (Sum.inr (Sum.inr (Sum.inl l0)))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl l2))) => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl l2))))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr kOut))) => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr kOut))))
      left_inv := by
        rintro ((i01 | (i12 | (l0 | (l2 | kOut)))) | (k02 | k02)) <;> rfl
      right_inv := by
        rintro ((i01 | (i12 | k02)) | (k02 | (l0 | (l2 | kOut)))) <;> rfl }

  let U_LHS_flat : PolarSurface (I_ext ⊕ (Fin c02.length ⊕ Fin c02.length)) :=
    { nComps := S_B.nComps + S_02.nComps
      g := (polarReindex e_LHS U_LHS).g
      d := (polarReindex e_LHS U_LHS).d
      compOf := (polarReindex e_LHS U_LHS).compOf
      pol := (polarReindex e_LHS U_LHS).pol }
  have hU_LHS_eq : U_LHS_flat = polarReindex e_LHS U_LHS := rfl

  have hNeckPol_LHS : ∀ k : Fin c02.length,
      U_LHS_flat.pol (Sum.inr (Sum.inl k)) = true ∧ U_LHS_flat.pol (Sum.inr (Sum.inr k)) = false := by
    intro k
    dsimp only [U_LHS_flat, U_LHS, polarReindex, polarDisjointUnion, e_LHS]
    simp [hPol_B, hPol_02]

  obtain ⟨S_LHS, π_LHS, hSurj_πL, hPol_LHS_raw, hComp_LHS_raw, hKer_πL, hD_LHS_raw, hChi_LHS_raw, hEval_LHS_raw⟩ :=
    hPS_glued I_ext c02.length U_LHS_flat hNeckPol_LHS

  let p_LHS : Fin nNodes → Fin S_LHS.nComps := fun u => π_LHS (Fin.natAdd S_B.nComps (pt_02 u))

  have h_bridge_B : ∀ (nd : Fin nNodes) (x : B.toFinset),
      nd.val < kB → B.getD nd.val 0 = x.val →
      π_LHS (Fin.castAdd S_02.nComps (pt_B x)) = p_LHS nd := by
    intro nd x hlt hx_eq
    have hxB : x.val ∈ B := List.mem_toFinset.mp x.2
    let k02 : Fin c02.length := ⟨khCycleIdxOfPt c02 x.val, (hC02_idx x.val hxB).1⟩
    have hx_cyc : x.val ∈ c02.getD k02.val [] := (hC02_idx x.val hxB).2.1
    have h1 : S_B.compOf (Sum.inr (Sum.inr k02)) = pt_B x := hComp02_B k02 x hx_cyc
    have h2 : S_02.compOf (Sum.inl k02) = pt_02 nd :=
      hComp02_02 k02 nd hlt (by rw [hx_eq]; exact hx_cyc)
    apply (hKer_πL _ _).mpr
    refine Relation.EqvGen.rel _ _ ⟨k02, ?_, ?_⟩
    · simp only [U_LHS_flat, U_LHS, polarReindex, polarDisjointUnion, e_LHS, Equiv.coe_fn_mk,
                 Sum.elim_inl, h1]
    · simp only [U_LHS_flat, U_LHS, polarReindex, polarDisjointUnion, e_LHS, Equiv.coe_fn_mk,
                 Sum.elim_inr, h2]

  have hpL_surj : Function.Surjective p_LHS := by
    intro c_L
    obtain ⟨r, hr⟩ := hSurj_πL c_L
    refine Fin.addCases (m := S_B.nComps) (n := S_02.nComps)
      (motive := fun r' => π_LHS r' = c_L → ∃ u, p_LHS u = c_L) ?_ ?_ r hr
    · intro r_B hr_B
      obtain ⟨x, hx⟩ := hSurj_B r_B
      have hxB : x.val ∈ B := List.mem_toFinset.mp x.2
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hxB
      let nd : Fin nNodes := ⟨idx, by omega⟩
      refine ⟨nd, ?_⟩
      rw [← h_bridge_B nd x hidx (by dsimp [nd]; rw [h_getD_eq B idx hidx, hget]), hx, hr_B]
    · intro r_02 hr_02
      obtain ⟨u, hu⟩ := hSurj_02 r_02
      exact ⟨u, by dsimp [p_LHS]; rw [hu, hr_02]⟩

  have hPol_LHS : S_LHS.pol = Sum.elim (fun _ => false)
      (Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (Sum.elim (fun _ => false) (fun _ => true)))) := by
    rw [hPol_LHS_raw]
    funext idx
    rcases idx with i01 | (i12 | (l0 | (l2 | kOut))) <;>
      simp [U_LHS_flat, U_LHS, polarReindex, polarDisjointUnion, e_LHS, hPol_B, hPol_02]

  have hD0_LHS : ∀ r : Fin S_LHS.nComps, S_LHS.d r = 0 := by
    intro r
    rw [hD_LHS_raw r]
    apply Finset.sum_eq_zero
    intro w _
    dsimp only [U_LHS_flat, U_LHS, polarReindex, polarDisjointUnion]
    exact Fin.addCases (fun r_B => by simp [hD0_B r_B]) (fun r_02 => by simp [hD0_02 r_02]) w

  have h_lift_B : ∀ a b : ℕ,
      Relation.EqvGen (fun u v => khPartner M0 u = v ∨ khPartner M1 u = v ∨ khPartner M2 u = v) a b →
      (a ∈ B ↔ b ∈ B) ∧
      (∀ nda ndb : Fin nNodes, nda.val < kB → ndb.val < kB →
        B.getD nda.val 0 = a → B.getD ndb.val 0 = b → E_comp nda ndb) := by
    intro a b heqv
    induction heqv with
    | rel u v huv =>
      have h_step : ∀ (M_k : KhMatching) (μ_k : ℕ → ℕ),
          IsBipartiteMatching B col M_k →
          (∀ x ∈ B, khPartner M_k x ∈ B) →
          (∀ nd < kB, μ_k nd < kB ∧ B.getD (μ_k nd) 0 = khPartner M_k (B.getD nd 0)) →
          (∀ x y : Fin nNodes, μ_k x.val = y.val → R_comp x y) →
          khPartner M_k u = v →
          (u ∈ B ↔ v ∈ B) ∧
          (∀ nda ndb : Fin nNodes, nda.val < kB → ndb.val < kB →
            B.getD nda.val 0 = u → B.getD ndb.val 0 = v → E_comp nda ndb) := by
        intro M_k μ_k hMk hPk hμk hRk hp_eq
        refine ⟨⟨fun hu => hp_eq ▸ hPk u hu, fun hv => ?_⟩, ?_⟩
        · by_contra hu
          have hfix := h_partner_not_mem B col M_k hBip0 hMk u hu
          rw [hfix] at hp_eq
          exact hu (hp_eq ▸ hv)
        · intro nda ndb hnda hndb hga hgb
          obtain ⟨hμ_lt, hμ_get⟩ := hμk nda.val hnda
          rw [hga, hp_eq, ← hgb, h_getD_eq B (μ_k nda.val) hμ_lt, h_getD_eq B ndb.val hndb] at hμ_get
          have hidx_eq : μ_k nda.val = ndb.val := (hB_nd.getElem_inj_iff).mp hμ_get
          exact Relation.EqvGen.rel nda ndb (hRk nda ndb hidx_eq)
      rcases huv with h0 | h1 | h2
      · exact h_step M0 μ₀ hM0 (fun x hx => (hPart_M0 x hx).1) hμ0_B (fun _ _ h => Or.inl h) h0
      · exact h_step M1 μ₁ hM1 (fun x hx => (hPart_M1 x hx).1) hμ1_B (fun _ _ h => Or.inr (Or.inl h)) h1
      · exact h_step M2 μ₂ hM2 (fun x hx => (hPart_M2 x hx).1) hμ2_B (fun _ _ h => Or.inr (Or.inr (Or.inl h))) h2
    | refl u =>
      refine ⟨Iff.rfl, fun nda ndb hnda hndb hga hgb => ?_⟩
      have heq : B[nda.val] = B[ndb.val] := by
        rw [← h_getD_eq B nda.val hnda, ← h_getD_eq B ndb.val hndb, hga, hgb]
      have hfin : nda = ndb := Fin.ext ((hB_nd.getElem_inj_iff).mp heq)
      subst hfin
      exact Relation.EqvGen.refl nda
    | symm u v _ ih =>
      exact ⟨ih.1.symm, fun nda ndb hnda hndb hga hgb =>
        Relation.EqvGen.symm ndb nda (ih.2 ndb nda hndb hnda hgb hga)⟩
    | trans u w v _ _ ih₁ ih₂ =>
      refine ⟨ih₁.1.trans ih₂.1, fun nda ndb hnda hndb hga hgb => ?_⟩
      have huB : u ∈ B := by rw [← hga, h_getD_eq B nda.val hnda]; exact List.getElem_mem hnda
      have hwB : w ∈ B := ih₁.1.mp huB
      obtain ⟨idxw, hidxw, hgw⟩ := List.mem_iff_getElem.mp hwB
      let ndw : Fin nNodes := ⟨idxw, by omega⟩
      have hgetw : B.getD ndw.val 0 = w := by dsimp [ndw]; rw [h_getD_eq B idxw hidxw, hgw]
      exact Relation.EqvGen.trans nda ndw ndb
        (ih₁.2 nda ndw hnda hidxw hga hgetw)
        (ih₂.2 ndw ndb hidxw hndb hgetw hgb)

  have h_sub_02 : ∀ x y : Fin nNodes,
      (μ₀ x.val = y.val ∨ μ₂ x.val = y.val ∨ (x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues) →
      R_comp x y := by
    rintro x y (h1 | h2 | h3 | h4)
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))

  have hKer_LHS : ∀ u v : Fin nNodes, p_LHS u = p_LHS v ↔ E_comp u v := by
    intro u v
    constructor
    · intro hp_eq
      have h_neck := (hKer_πL _ _).mp hp_eq
      let P_L : Fin (S_B.nComps + S_02.nComps) → Prop :=
        Fin.addCases
          (fun r_B => ∀ (x : B.toFinset) (nd : Fin nNodes),
            pt_B x = r_B → nd.val < kB → B.getD nd.val 0 = x.val → E_comp u nd)
          (fun r_02 => ∀ nd : Fin nNodes, pt_02 nd = r_02 → E_comp u nd)
      have h_PL_inv : ∀ {r₁ r₂ : Fin (S_B.nComps + S_02.nComps)},
          Relation.EqvGen (fun r₁ r₂ => ∃ k : Fin c02.length,
            U_LHS_flat.compOf (Sum.inr (Sum.inl k)) = r₁ ∧
            U_LHS_flat.compOf (Sum.inr (Sum.inr k)) = r₂) r₁ r₂ →
          (P_L r₁ ↔ P_L r₂) := by
        intro r₁ r₂ hE
        induction hE with
        | rel a b hab =>
          obtain ⟨k02, rfl, rfl⟩ := hab
          simp only [U_LHS_flat, U_LHS, polarReindex, polarDisjointUnion, e_LHS, Equiv.coe_fn_mk,
                     Sum.elim_inl, Sum.elim_inr]
          obtain ⟨hne, _, hmem_c⟩ := hC02_in k02.val k02.isLt
          obtain ⟨a₀, ha₀_in⟩ := List.exists_mem_of_ne_nil _ hne
          have ha₀B : a₀ ∈ B := (hmem_c a₀ ha₀_in).1
          let x₀ : B.toFinset := ⟨a₀, List.mem_toFinset.mpr ha₀B⟩
          obtain ⟨idx₀, hidx₀, hget₀⟩ := List.mem_iff_getElem.mp ha₀B
          let nd₀ : Fin nNodes := ⟨idx₀, by omega⟩
          have hnd₀_get : B.getD nd₀.val 0 = a₀ := by dsimp [nd₀]; rw [h_getD_eq B idx₀ hidx₀, hget₀]
          rw [hComp02_B k02 x₀ ha₀_in, hComp02_02 k02 nd₀ hidx₀ (by rw [hnd₀_get]; exact ha₀_in)]
          dsimp only [P_L]
          rw [Fin.addCases_left, Fin.addCases_right]
          constructor
          · intro hL nd hnd_pt
            have hu_nd0 : E_comp u nd₀ := hL x₀ nd₀ rfl hidx₀ hnd₀_get
            have heqv02 := (hKer_02 nd₀ nd).mp hnd_pt.symm
            exact Relation.EqvGen.trans u nd₀ nd hu_nd0 (h_eqv_mono h_sub_02 heqv02)
          · intro hR x nd hx_pt hnd_lt hnd_get
            have hu_nd0 : E_comp u nd₀ := hR nd₀ rfl
            have heqvB := (hKer_B x₀ x).mp hx_pt.symm
            have h_nd0_nd : E_comp nd₀ nd :=
              (h_lift_B a₀ x.val heqvB).2 nd₀ nd hidx₀ hnd_lt hnd₀_get hnd_get
            exact Relation.EqvGen.trans u nd₀ nd hu_nd0 h_nd0_nd
        | refl a => exact Iff.rfl
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      have h_init : P_L (Fin.natAdd S_B.nComps (pt_02 u)) := by
        dsimp only [P_L]
        rw [Fin.addCases_right]
        intro nd hnd
        exact h_eqv_mono h_sub_02 ((hKer_02 u nd).mp hnd.symm)
      have h_fin := (h_PL_inv h_neck).mp h_init
      dsimp only [P_L] at h_fin
      rw [Fin.addCases_right] at h_fin
      exact h_fin v rfl
    · intro hE
      induction hE with
      | rel x y hxy =>
        rcases hxy with h0 | h1 | h2 | hg1 | hg2
        · dsimp [p_LHS]; rw [(hKer_02 x y).mpr (Relation.EqvGen.rel x y (Or.inl h0))]
        · by_cases hx : x.val < kB
          · obtain ⟨hy_lt, hy_get⟩ := hμ1_B x.val hx
            rw [h1] at hy_lt hy_get
            have hxB : B.getD x.val 0 ∈ B := by rw [h_getD_eq B x.val hx]; exact List.getElem_mem hx
            have hyB : B.getD y.val 0 ∈ B := by rw [h_getD_eq B y.val hy_lt]; exact List.getElem_mem hy_lt
            let xB : B.toFinset := ⟨B.getD x.val 0, List.mem_toFinset.mpr hxB⟩
            let yB : B.toFinset := ⟨B.getD y.val 0, List.mem_toFinset.mpr hyB⟩
            have hptB : pt_B xB = pt_B yB :=
              (hKer_B xB yB).mpr (Relation.EqvGen.rel _ _ (Or.inr (Or.inl hy_get.symm)))
            rw [← h_bridge_B x xB hx rfl, ← h_bridge_B y yB hy_lt rfl, hptB]
          · have hj : x.val - kB < 4 := by have := x.isLt; omega
            have hx_split : kB + (x.val - kB) = x.val := by omega
            have h0_eq : μ₀ x.val = y.val := by
              rw [← hx_split, hμ0_cr (x.val - kB) hj, ← hμ1_cr (x.val - kB) hj, hx_split, h1]
            dsimp [p_LHS]; rw [(hKer_02 x y).mpr (Relation.EqvGen.rel x y (Or.inl h0_eq))]
        · dsimp [p_LHS]; rw [(hKer_02 x y).mpr (Relation.EqvGen.rel x y (Or.inr (Or.inl h2)))]
        · dsimp [p_LHS]; rw [(hKer_02 x y).mpr (Relation.EqvGen.rel x y (Or.inr (Or.inr (Or.inl hg1))))]
        · dsimp [p_LHS]; rw [(hKer_02 x y).mpr (Relation.EqvGen.rel x y (Or.inr (Or.inr (Or.inr hg2))))]
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

  have hChi_LHS : ∀ c_L : Fin S_LHS.nComps,
      polarChiPunc S_LHS c_L =
        ((Finset.univ.filter (fun nd : Fin nNodes =>
          nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true ∧ p_LHS nd = c_L)).card : ℤ) -
        2 * ((Finset.univ.filter (fun nd : Fin nNodes =>
          nd.val < kB ∧ chdNodeCol B col s nd.val = true ∧ p_LHS nd = c_L)).card : ℤ) := by
    intro c_L
    rw [hChi_LHS_raw c_L, Finset.sum_filter]
    have h_re : ∀ r : Fin (S_B.nComps + S_02.nComps),
        polarChiPunc U_LHS_flat r = polarChiPunc U_LHS r :=
      fun r => (hPS_reindex _ _ e_LHS U_LHS).2 r
    simp_rw [h_re]
    rw [Fin.sum_univ_add]
    have h_u1 : ∀ r_B : Fin S_B.nComps,
        polarChiPunc U_LHS (Fin.castAdd S_02.nComps r_B) = polarChiPunc S_B r_B :=
      (hPS_union _ _ S_B S_02).2.1
    have h_u2 : ∀ r_02 : Fin S_02.nComps,
        polarChiPunc U_LHS (Fin.natAdd S_B.nComps r_02) = polarChiPunc S_02 r_02 :=
      (hPS_union _ _ S_B S_02).2.2
    simp_rw [h_u1, h_u2]
    have h_s1 : (∑ r_B : Fin S_B.nComps,
        if π_LHS (Fin.castAdd S_02.nComps r_B) = c_L then polarChiPunc S_B r_B else 0) =
        - ((Finset.univ.filter (fun nd : Fin nNodes =>
          nd.val < kB ∧ chdNodeCol B col s nd.val = true ∧ p_LHS nd = c_L)).card : ℤ) := by
      have h_neg_B : ∀ r_B : Fin S_B.nComps,
          (if π_LHS (Fin.castAdd S_02.nComps r_B) = c_L then polarChiPunc S_B r_B else 0) =
          - (if π_LHS (Fin.castAdd S_02.nComps r_B) = c_L then
              ((Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ pt_B x = r_B)).card : ℤ) else 0) := by
        intro r_B; rw [hChi_B r_B]; split_ifs <;> simp
      simp_rw [h_neg_B, Finset.sum_neg_distrib]
      rw [h_sum_ite_card_fiber (fun x : B.toFinset => col x.val = true) pt_B
        (fun r_B => π_LHS (Fin.castAdd S_02.nComps r_B)) c_L]
      apply congrArg Neg.neg
      apply congrArg Nat.cast
      symm
      apply Finset.card_bij (fun (nd : Fin nNodes) hnd =>
        have hlt : nd.val < kB := (Finset.mem_filter.mp hnd).2.1
        have hm : B.getD nd.val 0 ∈ B := by rw [h_getD_eq B nd.val hlt]; exact List.getElem_mem hlt
        (⟨B.getD nd.val 0, List.mem_toFinset.mpr hm⟩ : B.toFinset))
      · intro nd hnd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnd ⊢
        have hc : col (B.getD nd.val 0) = true := by
          have := hnd.2.1; unfold chdNodeCol at this; simp only [kB, hnd.1, ↓reduceIte] at this; exact this
        refine ⟨hc, ?_⟩
        have hm : B.getD nd.val 0 ∈ B := by rw [h_getD_eq B nd.val hnd.1]; exact List.getElem_mem hnd.1
        rw [h_bridge_B nd ⟨B.getD nd.val 0, List.mem_toFinset.mpr hm⟩ hnd.1 rfl]
        exact hnd.2.2
      · intro nd₁ hnd₁ nd₂ hnd₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnd₁ hnd₂
        have hv : B.getD nd₁.val 0 = B.getD nd₂.val 0 := congrArg Subtype.val heq
        rw [h_getD_eq B nd₁.val hnd₁.1, h_getD_eq B nd₂.val hnd₂.1] at hv
        exact Fin.ext ((hB_nd.getElem_inj_iff).mp hv)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp x.2)
        let nd : Fin nNodes := ⟨idx, by omega⟩
        have hnd_get : B.getD nd.val 0 = x.val := by dsimp [nd]; rw [h_getD_eq B idx hidx, hget]
        refine ⟨nd, ?_, Subtype.ext hnd_get⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hidx, ?_, ?_⟩
        · unfold chdNodeCol; simp only [nd, hidx, ↓reduceIte, h_getD_eq B idx hidx, hget, hx.1]
        · rw [← h_bridge_B nd x hidx hnd_get]; exact hx.2
    have h_s2 : (∑ r_02 : Fin S_02.nComps,
        if π_LHS (Fin.natAdd S_B.nComps r_02) = c_L then polarChiPunc S_02 r_02 else 0) =
        ((Finset.univ.filter (fun nd : Fin nNodes =>
          nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true ∧ p_LHS nd = c_L)).card : ℤ) -
        ((Finset.univ.filter (fun nd : Fin nNodes =>
          nd.val < kB ∧ chdNodeCol B col s nd.val = true ∧ p_LHS nd = c_L)).card : ℤ) := by
      have h_sp : ∀ r_02 : Fin S_02.nComps,
          (if π_LHS (Fin.natAdd S_B.nComps r_02) = c_L then polarChiPunc S_02 r_02 else 0) =
          (if π_LHS (Fin.natAdd S_B.nComps r_02) = c_L then
            ((Finset.univ.filter (fun nd : Fin nNodes =>
              (nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true) ∧ pt_02 nd = r_02)).card : ℤ) else 0) -
          (if π_LHS (Fin.natAdd S_B.nComps r_02) = c_L then
            ((Finset.univ.filter (fun nd : Fin nNodes =>
              (nd.val < kB ∧ chdNodeCol B col s nd.val = true) ∧ pt_02 nd = r_02)).card : ℤ) else 0) := by
        intro r_02
        rw [hChi_02 r_02]
        simp only [and_assoc]
        by_cases h : π_LHS (Fin.natAdd S_B.nComps r_02) = c_L <;> simp [h, kB]
      simp_rw [h_sp, Finset.sum_sub_distrib]
      rw [h_sum_ite_card_fiber (fun nd : Fin nNodes => nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true)
            pt_02 (fun r_02 => π_LHS (Fin.natAdd S_B.nComps r_02)) c_L,
          h_sum_ite_card_fiber (fun nd : Fin nNodes => nd.val < kB ∧ chdNodeCol B col s nd.val = true)
            pt_02 (fun r_02 => π_LHS (Fin.natAdd S_B.nComps r_02)) c_L]
      simp only [and_assoc, p_LHS]
    rw [h_s1, h_s2]
    ring

  have hEval_LHS : ∀ m01 m12 : ℕ,
      ((List.range (1 <<< c02.length)).map (fun m02 =>
        (((cbB m01 M1 m12 M2).filter (fun p => Nat.beq p.1 m02)).map (fun p => (p.2 : ℚ))).sum *
        (((hd02 m02 res res).filter (fun qd =>
          Nat.beq qd.1 b0 && Nat.beq qd.2.1 b2 && Nat.beq qd.2.2.1 outM)).map
          (fun qd => (qd.2.2.2 : ℚ))).sum)).sum =
      evalPolarSurface S_LHS
        (Sum.elim (maskBits m01)
          (Sum.elim (maskBits m12)
            (Sum.elim (maskBits b0) (Sum.elim (maskBits b2) (maskBits outM))))) := by
    intro m01 m12
    let assign_ext : I_ext → Bool :=
      Sum.elim (maskBits m01)
        (Sum.elim (maskBits m12)
          (Sum.elim (maskBits b0) (Sum.elim (maskBits b2) (maskBits outM))))
    rw [← hEval_LHS_raw assign_ext]
    apply congrArg List.sum
    apply List.map_congr_left
    intro m02 hm02_mem
    have hm02 : m02 < (1 <<< c02.length) := List.mem_range.mp hm02_mem
    rw [hEval_B m01 m12 m02 hm02, hEval_02 m02 b0 b2 outM hb0 hb2 hout,
        ← (hPS_union _ _ S_B S_02).1,
        ← (hPS_reindex _ _ e_LHS U_LHS).1,
        ← hU_LHS_eq]
    apply congrArg (evalPolarSurface U_LHS_flat)
    funext j
    rcases j with (i01 | (i12 | (l0 | (l2 | kOut)))) | (k02 | k02) <;> rfl

  
  
  
  obtain ⟨_, S_01, pt_01, hSurj_01, hPol_01, hD0_01, hKer_01, hComp01_01, hCompL0_01, hCompL1_01, hCompOut_01, hChi_01, hEval_01⟩ :=
    hPol01_all
  obtain ⟨_, S_12, pt_12, hSurj_12, hPol_12, hD0_12, hKer_12, hComp12_12, hCompL1_12, hCompL2_12, hCompOut_12, hChi_12, hEval_12⟩ :=
    hPol12_all
  obtain ⟨_, S_new, pt_new, hSurj_new, hPol_new, hD0_new, hKer_new, hCompOut01_new, hCompOut12_new, hCompOut02_new, hChi_new, hEval_new⟩ :=
    hCP_new_all

  let I_01 : Type := Fin c01.length ⊕ (Fin sm0.loops.length ⊕ (Fin sm1.loops.length ⊕ Fin cOut01.length))
  let I_12 : Type := Fin c12.length ⊕ (Fin sm1.loops.length ⊕ (Fin sm2.loops.length ⊕ Fin cOut12.length))
  let I_new : Type := Fin cOut01.length ⊕ (Fin cOut12.length ⊕ Fin cOut02.length)

  let U_01_12 : PolarSurface (I_01 ⊕ I_12) := polarDisjointUnion S_01 S_12
  let U_RHS : PolarSurface ((I_01 ⊕ I_12) ⊕ I_new) := polarDisjointUnion U_01_12 S_new

  let in01 : Fin S_01.nComps → Fin ((S_01.nComps + S_12.nComps) + S_new.nComps) :=
    fun r => Fin.castAdd S_new.nComps (Fin.castAdd S_12.nComps r)
  let in12 : Fin S_12.nComps → Fin ((S_01.nComps + S_12.nComps) + S_new.nComps) :=
    fun r => Fin.castAdd S_new.nComps (Fin.natAdd S_01.nComps r)
  let inNew : Fin S_new.nComps → Fin ((S_01.nComps + S_12.nComps) + S_new.nComps) :=
    fun r => Fin.natAdd (S_01.nComps + S_12.nComps) r

  let J₁ : Type := I_ext ⊕ (Fin sm1.loops.length ⊕ Fin sm1.loops.length)
  let J₂ : Type := J₁ ⊕ (Fin cOut01.length ⊕ Fin cOut01.length)
  let J₃ : Type := J₂ ⊕ (Fin cOut12.length ⊕ Fin cOut12.length)

  let e_RHS : J₃ ≃ ((I_01 ⊕ I_12) ⊕ I_new) :=
    { toFun := fun x => match x with
        | Sum.inl (Sum.inl (Sum.inl (Sum.inl i01))) => Sum.inl (Sum.inl (Sum.inl i01))
        | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl i12)))) => Sum.inl (Sum.inr (Sum.inl i12))
        | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl l0))))) =>
            Sum.inl (Sum.inl (Sum.inr (Sum.inl l0)))
        | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl l2)))))) =>
            Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl l2))))
        | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr kOut02)))))) =>
            Sum.inr (Sum.inr (Sum.inr kOut02))
        | Sum.inl (Sum.inl (Sum.inr (Sum.inl l1))) =>
            Sum.inl (Sum.inr (Sum.inr (Sum.inl l1)))
        | Sum.inl (Sum.inl (Sum.inr (Sum.inr l1))) =>
            Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl l1))))
        | Sum.inl (Sum.inr (Sum.inl k01)) =>
            Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr k01))))
        | Sum.inl (Sum.inr (Sum.inr k01)) =>
            Sum.inr (Sum.inl k01)
        | Sum.inr (Sum.inl k12) =>
            Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr k12))))
        | Sum.inr (Sum.inr k12) =>
            Sum.inr (Sum.inr (Sum.inl k12))
      invFun := fun y => match y with
        | Sum.inl (Sum.inl (Sum.inl i01)) => Sum.inl (Sum.inl (Sum.inl (Sum.inl i01)))
        | Sum.inl (Sum.inl (Sum.inr (Sum.inl l0))) =>
            Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl l0)))))
        | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl l1)))) =>
            Sum.inl (Sum.inl (Sum.inr (Sum.inr l1)))
        | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr k01)))) =>
            Sum.inl (Sum.inr (Sum.inl k01))
        | Sum.inl (Sum.inr (Sum.inl i12)) =>
            Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl i12))))
        | Sum.inl (Sum.inr (Sum.inr (Sum.inl l1))) =>
            Sum.inl (Sum.inl (Sum.inr (Sum.inl l1)))
        | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl l2)))) =>
            Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl l2))))))
        | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr k12)))) =>
            Sum.inr (Sum.inl k12)
        | Sum.inr (Sum.inl k01) => Sum.inl (Sum.inr (Sum.inr k01))
        | Sum.inr (Sum.inr (Sum.inl k12)) => Sum.inr (Sum.inr k12)
        | Sum.inr (Sum.inr (Sum.inr kOut02)) =>
            Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr kOut02))))))
      left_inv := by
        rintro ((((i01 | (i12 | (l0 | (l2 | kOut02)))) | (l1 | l1)) | (k01 | k01)) | (k12 | k12)) <;> rfl
      right_inv := by
        rintro (((i01 | (l0 | (l1 | k01))) | (i12 | (l1 | (l2 | k12)))) | (k01 | (k12 | kOut02))) <;> rfl }

  let S_RHS_0_flat : PolarSurface J₃ :=
    { nComps := (S_01.nComps + S_12.nComps) + S_new.nComps
      g := (polarReindex e_RHS U_RHS).g
      d := (polarReindex e_RHS U_RHS).d
      compOf := (polarReindex e_RHS U_RHS).compOf
      pol := (polarReindex e_RHS U_RHS).pol }
  have hS_RHS_0_eq : S_RHS_0_flat = polarReindex e_RHS U_RHS := rfl

  have hNeckPol_1 : ∀ k : Fin cOut12.length,
      S_RHS_0_flat.pol (Sum.inr (Sum.inl k)) = true ∧
      S_RHS_0_flat.pol (Sum.inr (Sum.inr k)) = false := by
    intro k
    dsimp only [S_RHS_0_flat, U_RHS, U_01_12, polarReindex, polarDisjointUnion, e_RHS]
    simp [hPol_12, hPol_new]

  obtain ⟨S_RHS_1, π₁, hSurj_π1, hPol_1, hComp_1, hKer_π1, hD_1, hChi_1, hEval_1⟩ :=
    hPS_glued J₂ cOut12.length S_RHS_0_flat hNeckPol_1

  have hNeckPol_2 : ∀ k : Fin cOut01.length,
      S_RHS_1.pol (Sum.inr (Sum.inl k)) = true ∧
      S_RHS_1.pol (Sum.inr (Sum.inr k)) = false := by
    intro k
    rw [hPol_1]
    dsimp only [S_RHS_0_flat, U_RHS, U_01_12, polarReindex, polarDisjointUnion, e_RHS]
    simp [hPol_01, hPol_new]

  obtain ⟨S_RHS_2, π₂, hSurj_π2, hPol_2, hComp_2, hKer_π2, hD_2, hChi_2, hEval_2⟩ :=
    hPS_glued J₁ cOut01.length S_RHS_1 hNeckPol_2

  have hNeckPol_3 : ∀ l : Fin sm1.loops.length,
      S_RHS_2.pol (Sum.inr (Sum.inl l)) = true ∧
      S_RHS_2.pol (Sum.inr (Sum.inr l)) = false := by
    intro l
    rw [hPol_2, hPol_1]
    dsimp only [S_RHS_0_flat, U_RHS, U_01_12, polarReindex, polarDisjointUnion, e_RHS]
    simp [hPol_12, hPol_01]

  obtain ⟨S_RHS, π₃, hSurj_π3, hPol_3, hComp_3, hKer_π3, hD_3, hChi_3, hEval_3⟩ :=
    hPS_glued I_ext sm1.loops.length S_RHS_2 hNeckPol_3

  let π_RHS : Fin ((S_01.nComps + S_12.nComps) + S_new.nComps) → Fin S_RHS.nComps :=
    fun w => π₃ (π₂ (π₁ w))
  have hSurj_πR : Function.Surjective π_RHS :=
    hSurj_π3.comp (hSurj_π2.comp hSurj_π1)

  let R_out12 (w₁ w₂ : Fin ((S_01.nComps + S_12.nComps) + S_new.nComps)) : Prop :=
    ∃ k : Fin cOut12.length,
      S_RHS_0_flat.compOf (Sum.inr (Sum.inl k)) = w₁ ∧
      S_RHS_0_flat.compOf (Sum.inr (Sum.inr k)) = w₂
  let R_out01 (w₁ w₂ : Fin ((S_01.nComps + S_12.nComps) + S_new.nComps)) : Prop :=
    ∃ k : Fin cOut01.length,
      S_RHS_0_flat.compOf (Sum.inl (Sum.inr (Sum.inl k))) = w₁ ∧
      S_RHS_0_flat.compOf (Sum.inl (Sum.inr (Sum.inr k))) = w₂
  let R_b1 (w₁ w₂ : Fin ((S_01.nComps + S_12.nComps) + S_new.nComps)) : Prop :=
    ∃ l : Fin sm1.loops.length,
      S_RHS_0_flat.compOf (Sum.inl (Sum.inl (Sum.inr (Sum.inl l)))) = w₁ ∧
      S_RHS_0_flat.compOf (Sum.inl (Sum.inl (Sum.inr (Sum.inr l)))) = w₂

  have hKer_π12 : ∀ w₁ w₂, π₂ (π₁ w₁) = π₂ (π₁ w₂) ↔
      Relation.EqvGen (fun u v => R_out12 u v ∨ R_out01 u v) w₁ w₂ := by
    apply h_quot_comp π₁ π₂ R_out12 R_out01 _ hSurj_π1 hKer_π1 hKer_π2
    intro x₁ x₂
    constructor
    · rintro ⟨k, hk1, hk2⟩
      rw [hComp_1] at hk1 hk2
      exact ⟨_, _, ⟨k, rfl, rfl⟩, hk1, hk2⟩
    · rintro ⟨u₁, u₂, ⟨k, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨k, hComp_1 _, hComp_1 _⟩

  have hKer_πR : ∀ w₁ w₂, π_RHS w₁ = π_RHS w₂ ↔
      Relation.EqvGen (fun u v => (R_out12 u v ∨ R_out01 u v) ∨ R_b1 u v) w₁ w₂ := by
    apply h_quot_comp (fun w => π₂ (π₁ w)) π₃ (fun u v => R_out12 u v ∨ R_out01 u v) R_b1 _
      (hSurj_π2.comp hSurj_π1) hKer_π12 hKer_π3
    intro x₁ x₂
    constructor
    · rintro ⟨l, hl1, hl2⟩
      rw [hComp_2, hComp_1] at hl1 hl2
      exact ⟨_, _, ⟨l, rfl, rfl⟩, hl1, hl2⟩
    · rintro ⟨u₁, u₂, ⟨l, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨l, by rw [hComp_2, hComp_1], by rw [hComp_2, hComp_1]⟩

  let p_RHS : Fin nNodes → Fin S_RHS.nComps := fun u => π_RHS (in01 (pt_01 u))

  have h_bridge_new : ∀ y : bNew.toFinset,
      let hlbl : y.val ∈ bNew := List.mem_toFinset.mp y.2
      let nd_y : Fin nNodes := ⟨ndOfLbl y.val, (hNdLbl y.val hlbl).2.1⟩
      π_RHS (inNew (pt_new y)) = p_RHS nd_y ∧
      π_RHS (in12 (pt_12 nd_y)) = p_RHS nd_y := by
    intro y
    have hlbl : y.val ∈ bNew := List.mem_toFinset.mp y.2
    let nd_y : Fin nNodes := ⟨ndOfLbl y.val, (hNdLbl y.val hlbl).2.1⟩
    have hop_y : (y.val, nd_y.val) ∈ openPairs := (hNdLbl y.val hlbl).1
    have h1 : π_RHS (inNew (pt_new y)) = p_RHS nd_y := by
      let k01 : Fin cOut01.length := ⟨khCycleIdxOfPt cOut01 y.val, (hCOut01_idx y.val hlbl).1⟩
      have hy_c01 : y.val ∈ cOut01.getD k01.val [] := (hCOut01_idx y.val hlbl).2.1
      symm
      apply (hKer_πR _ _).mpr
      refine Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨k01, ?_, ?_⟩))
      · simp only [S_RHS_0_flat, U_RHS, U_01_12, polarReindex, polarDisjointUnion, e_RHS,
                   Equiv.coe_fn_mk, in01, Sum.elim_inl,
                   hCompOut_01 k01 y.val nd_y hy_c01 hop_y]
      · simp only [S_RHS_0_flat, U_RHS, U_01_12, polarReindex, polarDisjointUnion, e_RHS,
                   Equiv.coe_fn_mk, inNew, Sum.elim_inr, hCompOut01_new k01 y hy_c01]
    have h2 : π_RHS (in12 (pt_12 nd_y)) = π_RHS (inNew (pt_new y)) := by
      let k12 : Fin cOut12.length := ⟨khCycleIdxOfPt cOut12 y.val, (hCOut12_idx y.val hlbl).1⟩
      have hy_c12 : y.val ∈ cOut12.getD k12.val [] := (hCOut12_idx y.val hlbl).2.1
      apply (hKer_πR _ _).mpr
      refine Relation.EqvGen.rel _ _ (Or.inl (Or.inl ⟨k12, ?_, ?_⟩))
      · simp only [S_RHS_0_flat, U_RHS, U_01_12, polarReindex, polarDisjointUnion, e_RHS,
                   Equiv.coe_fn_mk, in12, Sum.elim_inl, Sum.elim_inr,
                   hCompOut_12 k12 y.val nd_y hy_c12 hop_y]
      · simp only [S_RHS_0_flat, U_RHS, U_01_12, polarReindex, polarDisjointUnion, e_RHS,
                   Equiv.coe_fn_mk, inNew, Sum.elim_inr, hCompOut12_new k12 y hy_c12]
    exact ⟨h1, h2.trans h1⟩

  have h_align_12 : ∀ z : Fin nNodes, π_RHS (in12 (pt_12 z)) = p_RHS z := by
    intro z
    by_cases hloop : ∃ j < sm1.loops.length, z.val ∈ sm1.loops.getD j []
    · obtain ⟨j, hj, hz_in⟩ := hloop
      let l1 : Fin sm1.loops.length := ⟨j, hj⟩
      apply (hKer_πR _ _).mpr
      refine Relation.EqvGen.rel _ _ (Or.inr ⟨l1, ?_, ?_⟩)
      · simp only [S_RHS_0_flat, U_RHS, U_01_12, polarReindex, polarDisjointUnion, e_RHS,
                   Equiv.coe_fn_mk, in12, Sum.elim_inl, Sum.elim_inr, hCompL1_12 l1 z hz_in]
      · simp only [S_RHS_0_flat, U_RHS, U_01_12, polarReindex, polarDisjointUnion, e_RHS,
                   Equiv.coe_fn_mk, in01, Sum.elim_inl, hCompL1_01 l1 z hz_in]
    · have hex : ∃ lbl ∈ bNew, ∃ h : ndOfLbl lbl < nNodes,
          Relation.EqvGen (fun u v : Fin nNodes =>
            μ₁ u.val = v.val ∨ (u.val, v.val) ∈ glues ∨ (v.val, u.val) ∈ glues) z ⟨ndOfLbl lbl, h⟩ := by
        by_contra hno
        exact hloop ((hLoopOrOpen1 z).mpr hno)
      obtain ⟨lbl, hlbl, hlt, heqv1⟩ := hex
      let y : bNew.toFinset := ⟨lbl, List.mem_toFinset.mpr hlbl⟩
      let nd_y : Fin nNodes := ⟨ndOfLbl lbl, (hNdLbl lbl hlbl).2.1⟩
      have hnd_eq : (⟨ndOfLbl lbl, hlt⟩ : Fin nNodes) = nd_y := Fin.ext rfl
      rw [hnd_eq] at heqv1
      have hpt01 : pt_01 z = pt_01 nd_y :=
        (hKer_01 z nd_y).mpr (h_eqv_mono (fun _ _ h => by
          rcases h with h1 | h2 | h3
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3))) heqv1)
      have hpt12 : pt_12 z = pt_12 nd_y :=
        (hKer_12 z nd_y).mpr (h_eqv_mono (fun _ _ h => by
          rcases h with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3))) heqv1)
      dsimp only [p_RHS]
      rw [hpt12, hpt01]
      exact (h_bridge_new y).2

  have hpR_surj : Function.Surjective p_RHS := by
    intro c_R
    obtain ⟨w, hw⟩ := hSurj_πR c_R
    refine Fin.addCases (m := S_01.nComps + S_12.nComps) (n := S_new.nComps)
      (motive := fun w' => π_RHS w' = c_R → ∃ u, p_RHS u = c_R) ?_ ?_ w hw
    · intro w01_12 hw01_12
      refine Fin.addCases (m := S_01.nComps) (n := S_12.nComps)
        (motive := fun v => π_RHS (Fin.castAdd S_new.nComps v) = c_R → ∃ u, p_RHS u = c_R) ?_ ?_ w01_12 hw01_12
      · intro r01 hr01
        obtain ⟨u, hu⟩ := hSurj_01 r01
        exact ⟨u, by dsimp [p_RHS, in01]; rw [hu]; exact hr01⟩
      · intro r12 hr12
        obtain ⟨u, hu⟩ := hSurj_12 r12
        exact ⟨u, by rw [← h_align_12 u]; dsimp [in12]; rw [hu]; exact hr12⟩
    · intro rNew hrNew
      obtain ⟨y, hy⟩ := hSurj_new rNew
      have hlbl : y.val ∈ bNew := List.mem_toFinset.mp y.2
      exact ⟨⟨ndOfLbl y.val, (hNdLbl y.val hlbl).2.1⟩,
        by rw [← (h_bridge_new y).1]; dsimp [inNew]; rw [hy]; exact hrNew⟩

  have hPol_RHS : S_RHS.pol = Sum.elim (fun _ => false)
      (Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (Sum.elim (fun _ => false) (fun _ => true)))) := by
    rw [hPol_3]
    funext idx
    rw [hPol_2, hPol_1]
    rcases idx with i01 | (i12 | (l0 | (l2 | kOut02))) <;>
      simp [S_RHS_0_flat, U_RHS, U_01_12, polarReindex, polarDisjointUnion, e_RHS,
            hPol_01, hPol_12, hPol_new]

  have hD0_RHS : ∀ r : Fin S_RHS.nComps, S_RHS.d r = 0 := by
    have hD0_0 : ∀ w : Fin ((S_01.nComps + S_12.nComps) + S_new.nComps), S_RHS_0_flat.d w = 0 := by
      intro w
      dsimp only [S_RHS_0_flat, U_RHS, U_01_12, polarReindex, polarDisjointUnion]
      refine Fin.addCases (fun w12 => ?_) (fun r => by simp [hD0_new r]) w
      simp only [Fin.addCases_left]
      exact Fin.addCases (fun r => by simp [hD0_01 r]) (fun r => by simp [hD0_12 r]) w12
    have hD0_1 : ∀ w : Fin S_RHS_1.nComps, S_RHS_1.d w = 0 := fun w => by
      rw [hD_1 w]; exact Finset.sum_eq_zero fun x _ => hD0_0 x
    have hD0_2 : ∀ w : Fin S_RHS_2.nComps, S_RHS_2.d w = 0 := fun w => by
      rw [hD_2 w]; exact Finset.sum_eq_zero fun x _ => hD0_1 x
    intro r
    rw [hD_3 r]
    exact Finset.sum_eq_zero fun x _ => hD0_2 x

  have h_sub_01 : ∀ x y : Fin nNodes,
      (μ₀ x.val = y.val ∨ μ₁ x.val = y.val ∨ (x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues) →
      R_comp x y := by
    rintro x y (h1 | h2 | h3 | h4)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))

  have h_sub_12 : ∀ x y : Fin nNodes,
      (μ₁ x.val = y.val ∨ μ₂ x.val = y.val ∨ (x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues) →
      R_comp x y := by
    rintro x y (h1 | h2 | h3 | h4)
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))

  have h_lift_bNew : ∀ a b : ℕ,
      Relation.EqvGen (fun u v =>
        khPartner sm0.mNew u = v ∨ khPartner sm1.mNew u = v ∨ khPartner sm2.mNew u = v) a b →
      (a ∈ bNew ↔ b ∈ bNew) ∧
      (∀ (haB : a ∈ bNew) (hbB : b ∈ bNew),
        E_comp ⟨ndOfLbl a, (hNdLbl a haB).2.1⟩ ⟨ndOfLbl b, (hNdLbl b hbB).2.1⟩) := by
    intro a b heqv
    induction heqv with
    | rel u v huv =>
      have h_step_new : ∀ (sm_k : KhSmoothData) (μ_k : ℕ → ℕ),
          IsBipartiteMatching bNew col' sm_k.mNew →
          (∀ x ∈ bNew, khPartner sm_k.mNew x ∈ bNew) →
          (∀ lbl ∈ bNew, ∀ lbl' ∈ bNew, ∀ (h₁ : ndOfLbl lbl < nNodes) (h₂ : ndOfLbl lbl' < nNodes),
            Relation.EqvGen (fun x y : Fin nNodes =>
              μ_k x.val = y.val ∨ (x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues)
              ⟨ndOfLbl lbl, h₁⟩ ⟨ndOfLbl lbl', h₂⟩ ↔
              lbl' = lbl ∨ lbl' = khPartner sm_k.mNew lbl) →
          (∀ x y : Fin nNodes,
            (μ_k x.val = y.val ∨ (x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues) → R_comp x y) →
          khPartner sm_k.mNew u = v →
          (u ∈ bNew ↔ v ∈ bNew) ∧
          (∀ (huB : u ∈ bNew) (hvB : v ∈ bNew),
            E_comp ⟨ndOfLbl u, (hNdLbl u huB).2.1⟩ ⟨ndOfLbl v, (hNdLbl v hvB).2.1⟩) := by
        intro sm_k μ_k hMk hPk hOpen_k hSub_k hp_eq
        refine ⟨⟨fun hu => hp_eq ▸ hPk u hu, fun hv => ?_⟩, ?_⟩
        · by_contra hu
          have hfix := h_partner_not_mem bNew col' sm_k.mNew hBip1 hMk u hu
          rw [hfix] at hp_eq
          exact hu (hp_eq ▸ hv)
        · intro huB hvB
          have heqv_sm := (hOpen_k u huB v hvB (hNdLbl u huB).2.1 (hNdLbl v hvB).2.1).mpr (Or.inr hp_eq.symm)
          exact h_eqv_mono hSub_k heqv_sm
      rcases huv with h0 | h1 | h2
      · exact h_step_new sm0 μ₀ hMNew0 (fun x hx => (hPart_mNew0 x hx).1) hOpenEqv0
          (fun x y h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr h)))) h0
      · exact h_step_new sm1 μ₁ hMNew1 (fun x hx => (hPart_mNew1 x hx).1) hOpenEqv1
          (fun x y h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr h)))) h1
      · exact h_step_new sm2 μ₂ hMNew2 (fun x hx => (hPart_mNew2 x hx).1) hOpenEqv2
          (fun x y h => by rcases h with h | h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr h)))) h2
    | refl u =>
      exact ⟨Iff.rfl, fun huB _ => Relation.EqvGen.refl _⟩
    | symm u v _ ih =>
      exact ⟨ih.1.symm, fun hvB huB => Relation.EqvGen.symm _ _ (ih.2 huB hvB)⟩
    | trans u w v _ _ ih₁ ih₂ =>
      refine ⟨ih₁.1.trans ih₂.1, fun huB hvB => ?_⟩
      have hwB : w ∈ bNew := ih₁.1.mp huB
      exact Relation.EqvGen.trans _ _ _ (ih₁.2 huB hwB) (ih₂.2 hwB hvB)

  have hKer_RHS : ∀ u v : Fin nNodes, p_RHS u = p_RHS v ↔ E_comp u v := by
    intro u v
    constructor
    · intro hp_eq
      have h_neck := (hKer_πR _ _).mp hp_eq
      let P_R : Fin ((S_01.nComps + S_12.nComps) + S_new.nComps) → Prop :=
        Fin.addCases
          (Fin.addCases
            (fun r01 => ∀ nd : Fin nNodes, pt_01 nd = r01 → E_comp u nd)
            (fun r12 => ∀ nd : Fin nNodes, pt_12 nd = r12 → E_comp u nd))
          (fun rNew => ∀ y : bNew.toFinset, pt_new y = rNew →
            E_comp u ⟨ndOfLbl y.val, (hNdLbl y.val (List.mem_toFinset.mp y.2)).2.1⟩)
      have h_PR_01 : ∀ r01, P_R (in01 r01) = (∀ nd : Fin nNodes, pt_01 nd = r01 → E_comp u nd) := by
        intro r01; dsimp only [P_R, in01]; rw [Fin.addCases_left, Fin.addCases_left]
      have h_PR_12 : ∀ r12, P_R (in12 r12) = (∀ nd : Fin nNodes, pt_12 nd = r12 → E_comp u nd) := by
        intro r12; dsimp only [P_R, in12]; rw [Fin.addCases_left, Fin.addCases_right]
      have h_PR_new : ∀ rNew, P_R (inNew rNew) = (∀ y : bNew.toFinset, pt_new y = rNew →
          E_comp u ⟨ndOfLbl y.val, (hNdLbl y.val (List.mem_toFinset.mp y.2)).2.1⟩) := by
        intro rNew; dsimp only [P_R, inNew]; rw [Fin.addCases_right]
      have h_PR_inv : ∀ {w₁ w₂},
          Relation.EqvGen (fun a b => (R_out12 a b ∨ R_out01 a b) ∨ R_b1 a b) w₁ w₂ →
          (P_R w₁ ↔ P_R w₂) := by
        intro w₁ w₂ hE
        induction hE with
        | rel a b hab =>
          rcases hab with (⟨k12, rfl, rfl⟩ | ⟨k01, rfl, rfl⟩) | ⟨l1, rfl, rfl⟩
          · simp only [S_RHS_0_flat, U_RHS, U_01_12, polarReindex, polarDisjointUnion, e_RHS,
                       Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
            obtain ⟨hne, _, hmem_c⟩ := hCOut12_in k12.val k12.isLt
            obtain ⟨lbl₀, hlbl₀_in⟩ := List.exists_mem_of_ne_nil _ hne
            have hlbl₀B : lbl₀ ∈ bNew := (hmem_c lbl₀ hlbl₀_in).1
            let y₀ : bNew.toFinset := ⟨lbl₀, List.mem_toFinset.mpr hlbl₀B⟩
            let nd₀ : Fin nNodes := ⟨ndOfLbl lbl₀, (hNdLbl lbl₀ hlbl₀B).2.1⟩
            rw [hCompOut_12 k12 lbl₀ nd₀ hlbl₀_in (hNdLbl lbl₀ hlbl₀B).1,
                hCompOut12_new k12 y₀ hlbl₀_in]
            change P_R (in12 (pt_12 nd₀)) ↔ P_R (inNew (pt_new y₀))
            rw [h_PR_12, h_PR_new]
            constructor
            · intro hL y hy_pt
              have hu_nd0 : E_comp u nd₀ := hL nd₀ rfl
              have heqv_new := (hKer_new y₀ y).mp hy_pt.symm
              exact Relation.EqvGen.trans u nd₀ _ hu_nd0
                ((h_lift_bNew lbl₀ y.val heqv_new).2 hlbl₀B (List.mem_toFinset.mp y.2))
            · intro hR nd hnd_pt
              have hu_nd0 : E_comp u nd₀ := hR y₀ rfl
              exact Relation.EqvGen.trans u nd₀ nd hu_nd0
                (h_eqv_mono h_sub_12 ((hKer_12 nd₀ nd).mp hnd_pt.symm))
          · simp only [S_RHS_0_flat, U_RHS, U_01_12, polarReindex, polarDisjointUnion, e_RHS,
                       Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
            obtain ⟨hne, _, hmem_c⟩ := hCOut01_in k01.val k01.isLt
            obtain ⟨lbl₀, hlbl₀_in⟩ := List.exists_mem_of_ne_nil _ hne
            have hlbl₀B : lbl₀ ∈ bNew := (hmem_c lbl₀ hlbl₀_in).1
            let y₀ : bNew.toFinset := ⟨lbl₀, List.mem_toFinset.mpr hlbl₀B⟩
            let nd₀ : Fin nNodes := ⟨ndOfLbl lbl₀, (hNdLbl lbl₀ hlbl₀B).2.1⟩
            rw [hCompOut_01 k01 lbl₀ nd₀ hlbl₀_in (hNdLbl lbl₀ hlbl₀B).1,
                hCompOut01_new k01 y₀ hlbl₀_in]
            change P_R (in01 (pt_01 nd₀)) ↔ P_R (inNew (pt_new y₀))
            rw [h_PR_01, h_PR_new]
            constructor
            · intro hL y hy_pt
              have hu_nd0 : E_comp u nd₀ := hL nd₀ rfl
              have heqv_new := (hKer_new y₀ y).mp hy_pt.symm
              exact Relation.EqvGen.trans u nd₀ _ hu_nd0
                ((h_lift_bNew lbl₀ y.val heqv_new).2 hlbl₀B (List.mem_toFinset.mp y.2))
            · intro hR nd hnd_pt
              have hu_nd0 : E_comp u nd₀ := hR y₀ rfl
              exact Relation.EqvGen.trans u nd₀ nd hu_nd0
                (h_eqv_mono h_sub_01 ((hKer_01 nd₀ nd).mp hnd_pt.symm))
          · simp only [S_RHS_0_flat, U_RHS, U_01_12, polarReindex, polarDisjointUnion, e_RHS,
                       Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
            obtain ⟨hne, _, hmem_l, _⟩ := hLoops1 l1.val l1.isLt
            obtain ⟨x₀, hx₀_in⟩ := List.exists_mem_of_ne_nil _ hne
            let nd₀ : Fin nNodes := ⟨x₀, (hmem_l x₀ hx₀_in).1⟩
            rw [hCompL1_12 l1 nd₀ hx₀_in, hCompL1_01 l1 nd₀ hx₀_in]
            change P_R (in12 (pt_12 nd₀)) ↔ P_R (in01 (pt_01 nd₀))
            rw [h_PR_12, h_PR_01]
            constructor
            · intro hL nd hnd_pt
              exact Relation.EqvGen.trans u nd₀ nd (hL nd₀ rfl)
                (h_eqv_mono h_sub_01 ((hKer_01 nd₀ nd).mp hnd_pt.symm))
            · intro hR nd hnd_pt
              exact Relation.EqvGen.trans u nd₀ nd (hR nd₀ rfl)
                (h_eqv_mono h_sub_12 ((hKer_12 nd₀ nd).mp hnd_pt.symm))
        | refl a => exact Iff.rfl
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      have h_init : P_R (in01 (pt_01 u)) := by
        rw [h_PR_01]
        intro nd hnd
        exact h_eqv_mono h_sub_01 ((hKer_01 u nd).mp hnd.symm)
      have h_fin := (h_PR_inv h_neck).mp h_init
      rw [h_PR_01] at h_fin
      exact h_fin v rfl
    · intro hE
      induction hE with
      | rel x y hxy =>
        rcases hxy with h0 | h1 | h2 | hg1 | hg2
        · dsimp [p_RHS]; rw [(hKer_01 x y).mpr (Relation.EqvGen.rel x y (Or.inl h0))]
        · dsimp [p_RHS]; rw [(hKer_01 x y).mpr (Relation.EqvGen.rel x y (Or.inr (Or.inl h1)))]
        · rw [← h_align_12 x, ← h_align_12 y,
              (hKer_12 x y).mpr (Relation.EqvGen.rel x y (Or.inr (Or.inl h2)))]
        · dsimp [p_RHS]; rw [(hKer_01 x y).mpr (Relation.EqvGen.rel x y (Or.inr (Or.inr (Or.inl hg1))))]
        · dsimp [p_RHS]; rw [(hKer_01 x y).mpr (Relation.EqvGen.rel x y (Or.inr (Or.inr (Or.inr hg2))))]
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

  have hChi_RHS : ∀ c_R : Fin S_RHS.nComps,
      polarChiPunc S_RHS c_R =
        ((Finset.univ.filter (fun nd : Fin nNodes =>
          nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true ∧ p_RHS nd = c_R)).card : ℤ) -
        2 * ((Finset.univ.filter (fun nd : Fin nNodes =>
          nd.val < kB ∧ chdNodeCol B col s nd.val = true ∧ p_RHS nd = c_R)).card : ℤ) := by
    have hChi_12_comp := h_sum_comp_fiber π₁ π₂
      (polarChiPunc S_RHS_0_flat) (polarChiPunc S_RHS_1) (polarChiPunc S_RHS_2) hChi_1 hChi_2
    have hChi_R_comp := h_sum_comp_fiber (fun w => π₂ (π₁ w)) π₃
      (polarChiPunc S_RHS_0_flat) (polarChiPunc S_RHS_2) (polarChiPunc S_RHS) hChi_12_comp hChi_3
    intro c_R
    rw [hChi_R_comp c_R, Finset.sum_filter]
    have h_re : ∀ w : Fin ((S_01.nComps + S_12.nComps) + S_new.nComps),
        polarChiPunc S_RHS_0_flat w = polarChiPunc U_RHS w :=
      fun w => (hPS_reindex _ _ e_RHS U_RHS).2 w
    simp_rw [h_re]
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    have h_u01 : ∀ r01 : Fin S_01.nComps, polarChiPunc U_RHS (in01 r01) = polarChiPunc S_01 r01 :=
      fun r01 => ((hPS_union _ _ U_01_12 S_new).2.1 _).trans ((hPS_union _ _ S_01 S_12).2.1 r01)
    have h_u12 : ∀ r12 : Fin S_12.nComps, polarChiPunc U_RHS (in12 r12) = polarChiPunc S_12 r12 :=
      fun r12 => ((hPS_union _ _ U_01_12 S_new).2.1 _).trans ((hPS_union _ _ S_01 S_12).2.2 r12)
    have h_uNew : ∀ rNew : Fin S_new.nComps, polarChiPunc U_RHS (inNew rNew) = polarChiPunc S_new rNew :=
      (hPS_union _ _ U_01_12 S_new).2.2
    change (∑ r01 : Fin S_01.nComps, if π_RHS (in01 r01) = c_R then polarChiPunc U_RHS (in01 r01) else 0) +
           (∑ r12 : Fin S_12.nComps, if π_RHS (in12 r12) = c_R then polarChiPunc U_RHS (in12 r12) else 0) +
           (∑ rNew : Fin S_new.nComps, if π_RHS (inNew rNew) = c_R then polarChiPunc U_RHS (inNew rNew) else 0) = _
    simp_rw [h_u01, h_u12, h_uNew]
    have h_s01 : (∑ r01 : Fin S_01.nComps, if π_RHS (in01 r01) = c_R then polarChiPunc S_01 r01 else 0) =
        ((Finset.univ.filter (fun nd : Fin nNodes =>
          nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true ∧ p_RHS nd = c_R)).card : ℤ) -
        ((Finset.univ.filter (fun nd : Fin nNodes =>
          nd.val < kB ∧ chdNodeCol B col s nd.val = true ∧ p_RHS nd = c_R)).card : ℤ) := by
      have h_sp : ∀ r01 : Fin S_01.nComps,
          (if π_RHS (in01 r01) = c_R then polarChiPunc S_01 r01 else 0) =
          (if π_RHS (in01 r01) = c_R then
            ((Finset.univ.filter (fun nd : Fin nNodes =>
              (nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true) ∧ pt_01 nd = r01)).card : ℤ) else 0) -
          (if π_RHS (in01 r01) = c_R then
            ((Finset.univ.filter (fun nd : Fin nNodes =>
              (nd.val < kB ∧ chdNodeCol B col s nd.val = true) ∧ pt_01 nd = r01)).card : ℤ) else 0) := by
        intro r01; rw [hChi_01 r01]; simp only [and_assoc]; by_cases h : π_RHS (in01 r01) = c_R <;> simp [h, kB]
      simp_rw [h_sp, Finset.sum_sub_distrib]
      rw [h_sum_ite_card_fiber (fun nd : Fin nNodes => nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true)
            pt_01 (fun r01 => π_RHS (in01 r01)) c_R,
          h_sum_ite_card_fiber (fun nd : Fin nNodes => nd.val < kB ∧ chdNodeCol B col s nd.val = true)
            pt_01 (fun r01 => π_RHS (in01 r01)) c_R]
      simp only [and_assoc, p_RHS]
    have h_s12 : (∑ r12 : Fin S_12.nComps, if π_RHS (in12 r12) = c_R then polarChiPunc S_12 r12 else 0) =
        ((Finset.univ.filter (fun nd : Fin nNodes =>
          nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true ∧ p_RHS nd = c_R)).card : ℤ) -
        ((Finset.univ.filter (fun nd : Fin nNodes =>
          nd.val < kB ∧ chdNodeCol B col s nd.val = true ∧ p_RHS nd = c_R)).card : ℤ) := by
      have h_sp : ∀ r12 : Fin S_12.nComps,
          (if π_RHS (in12 r12) = c_R then polarChiPunc S_12 r12 else 0) =
          (if π_RHS (in12 r12) = c_R then
            ((Finset.univ.filter (fun nd : Fin nNodes =>
              (nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true) ∧ pt_12 nd = r12)).card : ℤ) else 0) -
          (if π_RHS (in12 r12) = c_R then
            ((Finset.univ.filter (fun nd : Fin nNodes =>
              (nd.val < kB ∧ chdNodeCol B col s nd.val = true) ∧ pt_12 nd = r12)).card : ℤ) else 0) := by
        intro r12; rw [hChi_12 r12]; simp only [and_assoc]; by_cases h : π_RHS (in12 r12) = c_R <;> simp [h, kB]
      simp_rw [h_sp, Finset.sum_sub_distrib]
      rw [h_sum_ite_card_fiber (fun nd : Fin nNodes => nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true)
            pt_12 (fun r12 => π_RHS (in12 r12)) c_R,
          h_sum_ite_card_fiber (fun nd : Fin nNodes => nd.val < kB ∧ chdNodeCol B col s nd.val = true)
            pt_12 (fun r12 => π_RHS (in12 r12)) c_R]
      simp only [and_assoc, h_align_12]
    have h_sNew : (∑ rNew : Fin S_new.nComps, if π_RHS (inNew rNew) = c_R then polarChiPunc S_new rNew else 0) =
        - ((Finset.univ.filter (fun nd : Fin nNodes =>
          nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true ∧ p_RHS nd = c_R)).card : ℤ) := by
      have h_neg_New : ∀ rNew : Fin S_new.nComps,
          (if π_RHS (inNew rNew) = c_R then polarChiPunc S_new rNew else 0) =
          - (if π_RHS (inNew rNew) = c_R then
              ((Finset.univ.filter (fun y : bNew.toFinset => col' y.val = true ∧ pt_new y = rNew)).card : ℤ) else 0) := by
        intro rNew; rw [hChi_new rNew]; split_ifs <;> simp
      simp_rw [h_neg_New, Finset.sum_neg_distrib]
      rw [h_sum_ite_card_fiber (fun y : bNew.toFinset => col' y.val = true) pt_new
            (fun rNew => π_RHS (inNew rNew)) c_R]
      apply congrArg Neg.neg
      apply congrArg Nat.cast
      apply Finset.card_bij (fun (y : bNew.toFinset) _ =>
        (⟨ndOfLbl y.val, (hNdLbl y.val (List.mem_toFinset.mp y.2)).2.1⟩ : Fin nNodes))
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hyB : y.val ∈ bNew := List.mem_toFinset.mp y.2
        obtain ⟨_, _, hin_op, hcol_y⟩ := hNdLbl y.val hyB
        exact ⟨hin_op, hcol_y.symm.trans hy.1, (h_bridge_new y).1.symm.trans hy.2⟩
      · intro y₁ _ y₂ _ heq
        have hnd_eq : ndOfLbl y₁.val = ndOfLbl y₂.val := congrArg Fin.val heq
        exact Subtype.ext (hNdLblInj y₁.val (List.mem_toFinset.mp y₁.2)
          y₂.val (List.mem_toFinset.mp y₂.2) hnd_eq)
      · intro nd hnd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnd
        obtain ⟨lbl, hlblB, hnd_lbl⟩ := hOpenSurj nd.val hnd.1
        let y : bNew.toFinset := ⟨lbl, List.mem_toFinset.mpr hlblB⟩
        have hfin : (⟨ndOfLbl y.val, (hNdLbl y.val hlblB).2.1⟩ : Fin nNodes) = nd := Fin.ext hnd_lbl
        refine ⟨y, ?_, hfin⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hcol_y : col' y.val = true := by
          rw [(hNdLbl lbl hlblB).2.2.2, hnd_lbl]; exact hnd.2.1
        refine ⟨hcol_y, ?_⟩
        rw [(h_bridge_new y).1, hfin]
        exact hnd.2.2
    rw [h_s01, h_s12, h_sNew]
    ring

  have hEval_RHS : ∀ m01 m12 : ℕ,
      ((List.range (1 <<< sm1.loops.length)).map (fun b1 =>
        ((List.range (1 <<< cOut01.length)).map (fun u01 =>
          ((List.range (1 <<< cOut12.length)).map (fun u12 =>
            (((hd01 m01 res res).filter (fun qd =>
              Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 u01)).map
              (fun qd => (qd.2.2.2 : ℚ))).sum *
            (((hd12 m12 res res).filter (fun qd =>
              Nat.beq qd.1 b1 && Nat.beq qd.2.1 b2 && Nat.beq qd.2.2.1 u12)).map
              (fun qd => (qd.2.2.2 : ℚ))).sum *
            (((cbNew u01 sm1.mNew u12 sm2.mNew).filter (fun p =>
              Nat.beq p.1 outM)).map (fun p => (p.2 : ℚ))).sum)).sum)).sum)).sum =
      evalPolarSurface S_RHS
        (Sum.elim (maskBits m01)
          (Sum.elim (maskBits m12)
            (Sum.elim (maskBits b0) (Sum.elim (maskBits b2) (maskBits outM))))) := by
    intro m01 m12
    let assign_ext : I_ext → Bool :=
      Sum.elim (maskBits m01)
        (Sum.elim (maskBits m12)
          (Sum.elim (maskBits b0) (Sum.elim (maskBits b2) (maskBits outM))))
    rw [← hEval_3 assign_ext]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b1 hb1_mem
    have hb1 : b1 < (1 <<< sm1.loops.length) := List.mem_range.mp hb1_mem
    rw [← hEval_2 (Sum.elim assign_ext (Sum.elim (maskBits b1) (maskBits b1)))]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u01 hu01_mem
    have hu01 : u01 < (1 <<< cOut01.length) := List.mem_range.mp hu01_mem
    rw [← hEval_1 (Sum.elim (Sum.elim assign_ext (Sum.elim (maskBits b1) (maskBits b1)))
          (Sum.elim (maskBits u01) (maskBits u01)))]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u12 hu12_mem
    have hu12 : u12 < (1 <<< cOut12.length) := List.mem_range.mp hu12_mem
    rw [hEval_01 m01 b0 b1 u01 hb0 hb1 hu01,
        hEval_12 m12 b1 b2 u12 hb1 hb2 hu12,
        hEval_new u01 u12 outM hout,
        ← (hPS_union _ _ S_01 S_12).1,
        ← (hPS_union _ _ U_01_12 S_new).1,
        ← (hPS_reindex _ _ e_RHS U_RHS).1,
        ← hS_RHS_0_eq]
    apply congrArg (evalPolarSurface S_RHS_0_flat)
    funext j
    rcases j with ((((i01 | (i12 | (l0 | (l2 | kOut02)))) | (l1 | l1)) | (k01 | k01)) | (k12 | k12)) <;> rfl

  
  
  
  have hKer_LR : ∀ u v : Fin nNodes, p_LHS u = p_LHS v ↔ p_RHS u = p_RHS v :=
    fun u v => (hKer_LHS u v).trans (hKer_RHS u v).symm

  have hφ_to : ∀ nd : Fin nNodes, p_RHS (Classical.choose (hpL_surj (p_LHS nd))) = p_RHS nd :=
    fun nd => (hKer_LR _ _).mp (Classical.choose_spec (hpL_surj (p_LHS nd)))

  have hφ_inv : ∀ nd : Fin nNodes, p_LHS (Classical.choose (hpR_surj (p_RHS nd))) = p_LHS nd :=
    fun nd => (hKer_LR _ _).mpr (Classical.choose_spec (hpR_surj (p_RHS nd)))

  let φ : Fin S_LHS.nComps ≃ Fin S_RHS.nComps :=
    { toFun := fun c_L => p_RHS (Classical.choose (hpL_surj c_L))
      invFun := fun c_R => p_LHS (Classical.choose (hpR_surj c_R))
      left_inv := fun c_L => by
        have h := Classical.choose_spec (hpL_surj c_L)
        exact (hφ_inv (Classical.choose (hpL_surj c_L))).trans h
      right_inv := fun c_R => by
        have h := Classical.choose_spec (hpR_surj c_R)
        exact (hφ_to (Classical.choose (hpR_surj c_R))).trans h }

  have hφ_nd : ∀ nd : Fin nNodes, φ (p_LHS nd) = p_RHS nd := hφ_to

  have hIso : PolarIso S_LHS S_RHS := by
    refine ⟨hPol_LHS.trans hPol_RHS.symm, φ, ?_, ?_, ?_⟩
    · intro idx
      rw [hComp_LHS_raw idx, hComp_3 idx, hComp_2 (Sum.inl idx), hComp_1 (Sum.inl (Sum.inl idx))]
      change φ (π_LHS (U_LHS_flat.compOf (Sum.inl idx))) =
        π_RHS (S_RHS_0_flat.compOf (Sum.inl (Sum.inl (Sum.inl idx))))
      rcases idx with i01 | (i12 | (l0 | (l2 | kOut02)))
      · obtain ⟨hne, _, hmem_c⟩ := hC01_in i01.val i01.isLt
        obtain ⟨a, ha_in⟩ := List.exists_mem_of_ne_nil _ hne
        have haB : a ∈ B := (hmem_c a ha_in).1
        let x : B.toFinset := ⟨a, List.mem_toFinset.mpr haB⟩
        obtain ⟨idx_a, hidx_a, hget_a⟩ := List.mem_iff_getElem.mp haB
        let nd : Fin nNodes := ⟨idx_a, by omega⟩
        have hnd_get : B.getD nd.val 0 = a := by dsimp [nd]; rw [h_getD_eq B idx_a hidx_a, hget_a]
        simp only [U_LHS_flat, U_LHS, S_RHS_0_flat, U_RHS, U_01_12,
                   polarReindex, polarDisjointUnion, e_LHS, e_RHS, Equiv.coe_fn_mk,
                   Sum.elim_inl]
        rw [hComp01_B i01 x ha_in, h_bridge_B nd x hidx_a hnd_get,
            hComp01_01 i01 nd hidx_a (by rw [hnd_get]; exact ha_in)]
        exact hφ_nd nd
      · obtain ⟨hne, _, hmem_c⟩ := hC12_in i12.val i12.isLt
        obtain ⟨a, ha_in⟩ := List.exists_mem_of_ne_nil _ hne
        have haB : a ∈ B := (hmem_c a ha_in).1
        let x : B.toFinset := ⟨a, List.mem_toFinset.mpr haB⟩
        obtain ⟨idx_a, hidx_a, hget_a⟩ := List.mem_iff_getElem.mp haB
        let nd : Fin nNodes := ⟨idx_a, by omega⟩
        have hnd_get : B.getD nd.val 0 = a := by dsimp [nd]; rw [h_getD_eq B idx_a hidx_a, hget_a]
        simp only [U_LHS_flat, U_LHS, S_RHS_0_flat, U_RHS, U_01_12,
                   polarReindex, polarDisjointUnion, e_LHS, e_RHS, Equiv.coe_fn_mk,
                   Sum.elim_inl, Sum.elim_inr]
        rw [hComp12_B i12 x ha_in, h_bridge_B nd x hidx_a hnd_get,
            hComp12_12 i12 nd hidx_a (by rw [hnd_get]; exact ha_in)]
        change φ (p_LHS nd) = π_RHS (in12 (pt_12 nd))
        rw [h_align_12 nd]
        exact hφ_nd nd
      · obtain ⟨hne, _, hmem_l, _⟩ := hLoops0 l0.val l0.isLt
        obtain ⟨x, hx_in⟩ := List.exists_mem_of_ne_nil _ hne
        let nd : Fin nNodes := ⟨x, (hmem_l x hx_in).1⟩
        simp only [U_LHS_flat, U_LHS, S_RHS_0_flat, U_RHS, U_01_12,
                   polarReindex, polarDisjointUnion, e_LHS, e_RHS, Equiv.coe_fn_mk,
                   Sum.elim_inl, Sum.elim_inr]
        rw [hCompL0_02 l0 nd hx_in, hCompL0_01 l0 nd hx_in]
        exact hφ_nd nd
      · obtain ⟨hne, _, hmem_l, _⟩ := hLoops2 l2.val l2.isLt
        obtain ⟨x, hx_in⟩ := List.exists_mem_of_ne_nil _ hne
        let nd : Fin nNodes := ⟨x, (hmem_l x hx_in).1⟩
        simp only [U_LHS_flat, U_LHS, S_RHS_0_flat, U_RHS, U_01_12,
                   polarReindex, polarDisjointUnion, e_LHS, e_RHS, Equiv.coe_fn_mk,
                   Sum.elim_inl, Sum.elim_inr]
        rw [hCompL2_02 l2 nd hx_in, hCompL2_12 l2 nd hx_in]
        change φ (p_LHS nd) = π_RHS (in12 (pt_12 nd))
        rw [h_align_12 nd]
        exact hφ_nd nd
      · obtain ⟨hne, _, hmem_c⟩ := hCOut02_in kOut02.val kOut02.isLt
        obtain ⟨lbl, hlbl_in⟩ := List.exists_mem_of_ne_nil _ hne
        have hlblB : lbl ∈ bNew := (hmem_c lbl hlbl_in).1
        let y : bNew.toFinset := ⟨lbl, List.mem_toFinset.mpr hlblB⟩
        let nd : Fin nNodes := ⟨ndOfLbl lbl, (hNdLbl lbl hlblB).2.1⟩
        simp only [U_LHS_flat, U_LHS, S_RHS_0_flat, U_RHS, U_01_12,
                   polarReindex, polarDisjointUnion, e_LHS, e_RHS, Equiv.coe_fn_mk,
                   Sum.elim_inr]
        rw [hCompOut_02 kOut02 lbl nd hlbl_in (hNdLbl lbl hlblB).1,
            hCompOut02_new kOut02 y hlbl_in]
        change φ (p_LHS nd) = π_RHS (inNew (pt_new y))
        rw [(h_bridge_new y).1]
        exact hφ_nd nd
    · intro r
      exact (hD0_RHS (φ r)).trans (hD0_LHS r).symm
    · intro r
      rw [hChi_RHS (φ r), hChi_LHS r]
      have h_iff : ∀ nd : Fin nNodes, (p_RHS nd = φ r) ↔ (p_LHS nd = r) := by
        intro nd
        rw [← hφ_nd nd]
        exact φ.injective.eq_iff
      simp_rw [h_iff]

  have hEval_eq : evalPolarSurface S_LHS = evalPolarSurface S_RHS :=
    hPS_iso I_ext S_LHS S_RHS hIso

  
  have h_sum3_2_comm : ∀ (s1 s2 s3 t1 t2 : Finset ℕ) (H : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ),
      (∑ a ∈ s1, ∑ b ∈ s2, ∑ d ∈ s3, ∑ x ∈ t1, ∑ y ∈ t2, H a b d x y) =
      (∑ x ∈ t1, ∑ y ∈ t2, ∑ a ∈ s1, ∑ b ∈ s2, ∑ d ∈ s3, H a b d x y) := by
    intro s1 s2 s3 t1 t2 H
    have h1 : ∀ a b, (∑ d ∈ s3, ∑ x ∈ t1, ∑ y ∈ t2, H a b d x y) =
        ∑ x ∈ t1, ∑ y ∈ t2, ∑ d ∈ s3, H a b d x y := by
      intro a b; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp_rw [h1]
    have h2 : ∀ a, (∑ b ∈ s2, ∑ x ∈ t1, ∑ y ∈ t2, ∑ d ∈ s3, H a b d x y) =
        ∑ x ∈ t1, ∑ y ∈ t2, ∑ b ∈ s2, ∑ d ∈ s3, H a b d x y := by
      intro a; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp_rw [h2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

  let W_compB (m01 m12 m02 : ℕ) : ℚ :=
    (((cbB m01 M1 m12 M2).filter (fun p => Nat.beq p.1 m02)).map (fun p => (p.2 : ℚ))).sum
  let W_hd02 (m02 : ℕ) : ℚ :=
    (((hd02 m02 res res).filter (fun qd =>
      Nat.beq qd.1 b0 && Nat.beq qd.2.1 b2 && Nat.beq qd.2.2.1 outM)).map (fun qd => (qd.2.2.2 : ℚ))).sum
  let W_hd01 (m01 b1 u01 : ℕ) : ℚ :=
    (((hd01 m01 res res).filter (fun qd =>
      Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 u01)).map (fun qd => (qd.2.2.2 : ℚ))).sum
  let W_hd12 (m12 b1 u12 : ℕ) : ℚ :=
    (((hd12 m12 res res).filter (fun qd =>
      Nat.beq qd.1 b1 && Nat.beq qd.2.1 b2 && Nat.beq qd.2.2.1 u12)).map (fun qd => (qd.2.2.2 : ℚ))).sum
  let W_compNew (u01 u12 : ℕ) : ℚ :=
    (((cbNew u01 sm1.mNew u12 sm2.mNew).filter (fun p =>
      Nat.beq p.1 outM)).map (fun p => (p.2 : ℚ))).sum

  have hLHS_sum : ((List.range (1 <<< c02.length)).map (fun m02 =>
      (((List.range (1 <<< c01.length)).map (fun m01 =>
        ((List.range (1 <<< c12.length)).map (fun m12 =>
          f m01 * g m12 * W_compB m01 m12 m02)).sum)).sum) * W_hd02 m02)).sum =
      ∑ m01 ∈ Finset.range (1 <<< c01.length),
        ∑ m12 ∈ Finset.range (1 <<< c12.length),
          f m01 * g m12 *
            ((List.range (1 <<< c02.length)).map (fun m02 => W_compB m01 m12 m02 * W_hd02 m02)).sum := by
    simp_rw [h_sum_range, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m01 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m12 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m02 _ => by ring

  have hRHS_sum : ((List.range (1 <<< sm1.loops.length)).map (fun b1 =>
      ((List.range (1 <<< cOut01.length)).map (fun u01 =>
        ((List.range (1 <<< cOut12.length)).map (fun u12 =>
          (((List.range (1 <<< c01.length)).map (fun m01 => f m01 * W_hd01 m01 b1 u01)).sum) *
          (((List.range (1 <<< c12.length)).map (fun m12 => g m12 * W_hd12 m12 b1 u12)).sum) *
          W_compNew u01 u12)).sum)).sum)).sum =
      ∑ m01 ∈ Finset.range (1 <<< c01.length),
        ∑ m12 ∈ Finset.range (1 <<< c12.length),
          f m01 * g m12 *
            ((List.range (1 <<< sm1.loops.length)).map (fun b1 =>
              ((List.range (1 <<< cOut01.length)).map (fun u01 =>
                ((List.range (1 <<< cOut12.length)).map (fun u12 =>
                  W_hd01 m01 b1 u01 * W_hd12 m12 b1 u12 * W_compNew u01 u12)).sum)).sum)).sum := by
    simp_rw [h_sum_range]
    have h_prod : ∀ b1 u01 u12 : ℕ,
        (∑ m01 ∈ Finset.range (1 <<< c01.length), f m01 * W_hd01 m01 b1 u01) *
        (∑ m12 ∈ Finset.range (1 <<< c12.length), g m12 * W_hd12 m12 b1 u12) *
        W_compNew u01 u12 =
        ∑ m01 ∈ Finset.range (1 <<< c01.length),
          ∑ m12 ∈ Finset.range (1 <<< c12.length),
            f m01 * g m12 * (W_hd01 m01 b1 u01 * W_hd12 m12 b1 u12 * W_compNew u01 u12) := by
      intro b1 u01 u12
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m01 _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m12 _ => by ring
    simp_rw [h_prod]
    rw [h_sum3_2_comm]
    refine Finset.sum_congr rfl fun m01 _ => ?_
    refine Finset.sum_congr rfl fun m12 _ => ?_
    simp_rw [Finset.mul_sum]

  change ((List.range (1 <<< c02.length)).map (fun m02 =>
      (((List.range (1 <<< c01.length)).map (fun m01 =>
        ((List.range (1 <<< c12.length)).map (fun m12 =>
          f m01 * g m12 * W_compB m01 m12 m02)).sum)).sum) * W_hd02 m02)).sum =
    ((List.range (1 <<< sm1.loops.length)).map (fun b1 =>
      ((List.range (1 <<< cOut01.length)).map (fun u01 =>
        ((List.range (1 <<< cOut12.length)).map (fun u12 =>
          (((List.range (1 <<< c01.length)).map (fun m01 => f m01 * W_hd01 m01 b1 u01)).sum) *
          (((List.range (1 <<< c12.length)).map (fun m12 => g m12 * W_hd12 m12 b1 u12)).sum) *
          W_compNew u01 u12)).sum)).sum)).sum
  rw [hLHS_sum, hRHS_sum]
  refine Finset.sum_congr rfl fun m01 _ => ?_
  refine Finset.sum_congr rfl fun m12 _ => ?_
  apply congrArg (f m01 * g m12 * ·)
  exact (hEval_LHS m01 m12).trans ((congr_fun hEval_eq _).trans (hEval_RHS m01 m12).symm)


theorem chd_horiz_saddle_naturality : MatchingGenusSpec → PolarSurfaceSpec → ComposePolarSpec →
    ∀ (B : List ℕ) (col : ℕ → Bool) (c : Crossing) (s : Bool)
      (bNew : List ℕ) (col' : ℕ → Bool),
      IsBipartiteFrontier B col →
      IsBipartiteFrontier bNew col' →
      ChdSmoothSpec B col c s bNew col' →
      ChdHorizPolarSpec B col c s →
      ∀ (M0 M1 : KhMatching) (f : ℕ → ℚ) (b0 b1 outM : ℕ),
        IsBipartiteMatching B col M0 →
        IsBipartiteMatching B col M1 →
        ((List.range (1 <<< (khSmoothCrossing B M1 c false).loops.length)).map (fun bMid =>
          cobCompQ (khSmoothCrossing B M0 c false).mNew (khSmoothCrossing B M1 c false).mNew
            (khSmoothCrossing B M1 c true).mNew
            (horizAttachMap B c false M0 M1 f b0 bMid)
            (horizSaddleMap B c M1 bMid b1) outM)).sum =
        ((List.range (1 <<< (khSmoothCrossing B M0 c true).loops.length)).map (fun bMid =>
          cobCompQ (khSmoothCrossing B M0 c false).mNew (khSmoothCrossing B M0 c true).mNew
            (khSmoothCrossing B M1 c true).mNew
            (horizSaddleMap B c M0 b0 bMid)
            (horizAttachMap B c true M0 M1 f bMid b1) outM)).sum :=
by
  intro hMG hPS hCP B col c s bNew col' hBip0 hBip1 hSm hPolar M0 M1 f b0 b1 outM hM0 hM1
  unfold ChdSmoothSpec at hSm
  unfold ChdHorizPolarSpec at hPolar
  dsimp only at hSm hPolar

  set kB := B.length
  set nNodes := kB + 4
  set glues := (chdCrossingPorts B c).1
  set openPairs := (chdCrossingPorts B c).2
  set openNds := openPairs.map Prod.snd
  set ndOfLbl : ℕ → ℕ := fun lbl =>
    ((openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0

  set sm00 := khSmoothCrossing B M0 c false
  set sm10 := khSmoothCrossing B M1 c false
  set sm01 := khSmoothCrossing B M0 c true
  set sm11 := khSmoothCrossing B M1 c true
  set c01 := khCyclesOfMatchings M0 M1
  set cAC := khCyclesOfMatchings sm00.mNew sm11.mNew

  obtain ⟨_, _, _, _, _, _, hNdLbl, hNdLblInj, hOpenSurj, hSmWalk⟩ := hSm
  have hSm00 : IsBipartiteMatching bNew col' sm00.mNew := (hSmWalk M0 false hM0).2.2.2.1
  have hSm10 : IsBipartiteMatching bNew col' sm10.mNew := (hSmWalk M1 false hM1).2.2.2.1
  have hSm01 : IsBipartiteMatching bNew col' sm01.mNew := (hSmWalk M0 true hM0).2.2.2.1
  have hSm11 : IsBipartiteMatching bNew col' sm11.mNew := (hSmWalk M1 true hM1).2.2.2.1

  have hPS_reidx := hPS.1
  have hPS_iso := hPS.2.1
  have hPS_union := hPS.2.2.1
  have hPS_glue := hPS.2.2.2.1

  
  have list_sum_range_eq : ∀ (N : ℕ) (F : ℕ → ℚ),
      ((List.range N).map F).sum = ∑ k ∈ Finset.range N, F k := by
    intro N F
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Finset.sum_range_succ]

  have h_getD_eq : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length), l.getD i 0 = l[i] := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons a as ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

  have filter_sum_zero_of_forall_false : ∀ {α : Type} (L : List α) (p : α → Bool) (w : α → ℚ),
      (∀ x ∈ L, p x = false) → ((L.filter p).map w).sum = 0 := by
    intro α L p w hall
    have hnil : L.filter p = [] := List.filter_eq_nil_iff.mpr (by intro x hx; simp [hall x hx])
    simp [hnil]

  by_cases h_in :
      b0 < 1 <<< sm00.loops.length ∧
      b1 < 1 <<< sm11.loops.length ∧
      outM < 1 <<< cAC.length
  swap
  · rw [list_sum_range_eq, list_sum_range_eq]
    by_cases hb0 : b0 < 1 <<< sm00.loops.length
    · by_cases hb1 : b1 < 1 <<< sm11.loops.length
      · have hout : ¬ (outM < 1 <<< cAC.length) := fun h => h_in ⟨hb0, hb1, h⟩
        have hL0 : ∑ bMid ∈ Finset.range (1 <<< sm10.loops.length),
            cobCompQ sm00.mNew sm10.mNew sm11.mNew
              (horizAttachMap B c false M0 M1 f b0 bMid)
              (horizSaddleMap B c M1 bMid b1) outM = 0 := by
          apply Finset.sum_eq_zero; intro bMid _
          unfold cobCompQ; rw [list_sum_range_eq]
          apply Finset.sum_eq_zero; intro mAB _; rw [list_sum_range_eq]
          apply Finset.sum_eq_zero; intro mBC _
          have hz : (((khComposeBasis sm00.mNew mAB sm10.mNew mBC sm11.mNew).filter
              (fun p => Nat.beq p.1 outM)).map (fun p => (p.2 : ℚ))).sum = 0 := by
            apply filter_sum_zero_of_forall_false
            intro p hp
            have hlt := (hCP bNew col' hBip1 sm00.mNew sm10.mNew sm11.mNew hSm00 hSm10 hSm11).1
              mAB mBC p hp
            have hne : p.1 ≠ outM := fun heq => hout (heq ▸ hlt)
            cases hbeq : Nat.beq p.1 outM
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hbeq) hne
          rw [hz, mul_zero]
        have hR0 : ∑ bMid ∈ Finset.range (1 <<< sm01.loops.length),
            cobCompQ sm00.mNew sm01.mNew sm11.mNew
              (horizSaddleMap B c M0 b0 bMid)
              (horizAttachMap B c true M0 M1 f bMid b1) outM = 0 := by
          apply Finset.sum_eq_zero; intro bMid _
          unfold cobCompQ; rw [list_sum_range_eq]
          apply Finset.sum_eq_zero; intro mAB _; rw [list_sum_range_eq]
          apply Finset.sum_eq_zero; intro mBC _
          have hz : (((khComposeBasis sm00.mNew mAB sm01.mNew mBC sm11.mNew).filter
              (fun p => Nat.beq p.1 outM)).map (fun p => (p.2 : ℚ))).sum = 0 := by
            apply filter_sum_zero_of_forall_false
            intro p hp
            have hlt := (hCP bNew col' hBip1 sm00.mNew sm01.mNew sm11.mNew hSm00 hSm01 hSm11).1
              mAB mBC p hp
            have hne : p.1 ≠ outM := fun heq => hout (heq ▸ hlt)
            cases hbeq : Nat.beq p.1 outM
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hbeq) hne
          rw [hz, mul_zero]
        rw [hL0, hR0]
      · have hL0 : ∑ bMid ∈ Finset.range (1 <<< sm10.loops.length),
            cobCompQ sm00.mNew sm10.mNew sm11.mNew
              (horizAttachMap B c false M0 M1 f b0 bMid)
              (horizSaddleMap B c M1 bMid b1) outM = 0 := by
          apply Finset.sum_eq_zero; intro bMid _
          unfold cobCompQ; rw [list_sum_range_eq]
          apply Finset.sum_eq_zero; intro mAB _; rw [list_sum_range_eq]
          apply Finset.sum_eq_zero; intro mBC _
          have hsad0 : horizSaddleMap B c M1 bMid b1 mBC = 0 := by
            unfold horizSaddleMap; dsimp only
            apply filter_sum_zero_of_forall_false
            intro qd hqd
            have hlt := ((hPolar.2 M1 hM1).1 qd hqd).2.1
            have hne : qd.2.1 ≠ b1 := fun heq => hb1 (heq ▸ hlt)
            simp [hne]
          rw [hsad0, mul_zero, zero_mul]
        have hR0 : ∑ bMid ∈ Finset.range (1 <<< sm01.loops.length),
            cobCompQ sm00.mNew sm01.mNew sm11.mNew
              (horizSaddleMap B c M0 b0 bMid)
              (horizAttachMap B c true M0 M1 f bMid b1) outM = 0 := by
          apply Finset.sum_eq_zero; intro bMid _
          unfold cobCompQ; rw [list_sum_range_eq]
          apply Finset.sum_eq_zero; intro mAB _; rw [list_sum_range_eq]
          apply Finset.sum_eq_zero; intro mBC _
          have hatt0 : horizAttachMap B c true M0 M1 f bMid b1 mBC = 0 := by
            unfold horizAttachMap; dsimp only; rw [list_sum_range_eq]
            apply Finset.sum_eq_zero; intro mF _
            have hz : (((khHorizDeloopAllBits B (khCyclesOfMatchings M0 M1)
                (khCyclesOfMatchings (khSmoothCrossing B M0 c true).mNew
                  (khSmoothCrossing B M1 c true).mNew)
                (khSmoothCrossing B M0 c true) (khSmoothCrossing B M1 c true) mF true true).filter
                (fun qd => Nat.beq qd.1 bMid && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 mBC)).map
                (fun qd => (qd.2.2.2 : ℚ))).sum = 0 := by
              apply filter_sum_zero_of_forall_false
              intro qd hqd
              have hlt := ((hPolar.1 M0 M1 true hM0 hM1).1 mF qd hqd).2.1
              have hne : qd.2.1 ≠ b1 := fun heq => hb1 (heq ▸ hlt)
              simp [hne]
            rw [hz, mul_zero]
          rw [hatt0, mul_zero, zero_mul]
        rw [hL0, hR0]
    · have hL0 : ∑ bMid ∈ Finset.range (1 <<< sm10.loops.length),
          cobCompQ sm00.mNew sm10.mNew sm11.mNew
            (horizAttachMap B c false M0 M1 f b0 bMid)
            (horizSaddleMap B c M1 bMid b1) outM = 0 := by
        apply Finset.sum_eq_zero; intro bMid _
        unfold cobCompQ; rw [list_sum_range_eq]
        apply Finset.sum_eq_zero; intro mAB _; rw [list_sum_range_eq]
        apply Finset.sum_eq_zero; intro mBC _
        have hatt0 : horizAttachMap B c false M0 M1 f b0 bMid mAB = 0 := by
          unfold horizAttachMap; dsimp only; rw [list_sum_range_eq]
          apply Finset.sum_eq_zero; intro mF _
          have hz : (((khHorizDeloopAllBits B (khCyclesOfMatchings M0 M1)
              (khCyclesOfMatchings (khSmoothCrossing B M0 c false).mNew
                (khSmoothCrossing B M1 c false).mNew)
              (khSmoothCrossing B M0 c false) (khSmoothCrossing B M1 c false) mF false false).filter
              (fun qd => Nat.beq qd.1 b0 && Nat.beq qd.2.1 bMid && Nat.beq qd.2.2.1 mAB)).map
              (fun qd => (qd.2.2.2 : ℚ))).sum = 0 := by
            apply filter_sum_zero_of_forall_false
            intro qd hqd
            have hlt := ((hPolar.1 M0 M1 false hM0 hM1).1 mF qd hqd).1
            have hne : qd.1 ≠ b0 := fun heq => hb0 (heq ▸ hlt)
            simp [hne]
          rw [hz, mul_zero]
        rw [hatt0, zero_mul, zero_mul]
      have hR0 : ∑ bMid ∈ Finset.range (1 <<< sm01.loops.length),
          cobCompQ sm00.mNew sm01.mNew sm11.mNew
            (horizSaddleMap B c M0 b0 bMid)
            (horizAttachMap B c true M0 M1 f bMid b1) outM = 0 := by
        apply Finset.sum_eq_zero; intro bMid _
        unfold cobCompQ; rw [list_sum_range_eq]
        apply Finset.sum_eq_zero; intro mAB _; rw [list_sum_range_eq]
        apply Finset.sum_eq_zero; intro mBC _
        have hsad0 : horizSaddleMap B c M0 b0 bMid mAB = 0 := by
          unfold horizSaddleMap; dsimp only
          apply filter_sum_zero_of_forall_false
          intro qd hqd
          have hlt := ((hPolar.2 M0 hM0).1 qd hqd).1
          have hne : qd.1 ≠ b0 := fun heq => hb0 (heq ▸ hlt)
          simp [hne]
        rw [hsad0, zero_mul, zero_mul]
      rw [hL0, hR0]

  obtain ⟨hb0, hb1, hout⟩ := h_in

  
  have fiber_sum_comp : ∀ {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
      (π₁ : α → β) (π₂ : β → γ) (cid : γ) (F : α → ℤ),
      (∑ b ∈ Finset.univ.filter (fun b => π₂ b = cid),
        ∑ a ∈ Finset.univ.filter (fun a => π₁ a = b), F a) =
      ∑ a ∈ Finset.univ.filter (fun a => π₂ (π₁ a) = cid), F a := by
    intro α β γ _ _ _ _ π₁ π₂ cid F
    have h1 := Finset.sum_fiberwise
      (s := Finset.univ.filter (fun a : α => π₂ (π₁ a) = cid)) (g := π₁) (f := F)
    rw [← h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : π₂ b = cid
    · simp only [hb, ↓reduceIte]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ha => ⟨by rw [ha, hb], ha⟩, fun ha => ha.2⟩
    · simp only [hb, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact absurd (ha.2 ▸ ha.1) hb

  have card_fiber_collapse : ∀ {α : Type} [Fintype α] {n M : ℕ}
      (Φ : α → Prop) [DecidablePred Φ] (pt : α → Fin n) (ι : Fin n → Fin M) (cid : Fin M),
      (∑ r ∈ Finset.univ.filter (fun r => ι r = cid),
        ((Finset.univ.filter (fun a : α => Φ a ∧ pt a = r)).card : ℤ)) =
      ((Finset.univ.filter (fun a : α => Φ a ∧ ι (pt a) = cid)).card : ℤ) := by
    intro α _ n M Φ _ pt ι cid
    let s₀ := Finset.univ.filter (fun a : α => Φ a ∧ ι (pt a) = cid)
    let t₀ := Finset.univ.filter (fun r : Fin n => ι r = cid)
    have hnat : s₀.card = ∑ r ∈ t₀, (s₀.filter (fun a => pt a = r)).card :=
      Finset.card_eq_sum_card_fiberwise (f := pt) (t := t₀) (fun a ha =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.2⟩)
    have hcongr : ∑ r ∈ t₀, (s₀.filter (fun a => pt a = r)).card =
        ∑ r ∈ t₀, (Finset.univ.filter (fun a : α => Φ a ∧ pt a = r)).card := by
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [t₀, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      congr 1
      ext a
      simp only [s₀, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hΦ, _⟩, hpt⟩ => ⟨hΦ, hpt⟩, fun ⟨hΦ, hpt⟩ => ⟨⟨hΦ, by rw [hpt, hr]⟩, hpt⟩⟩
    rw [hcongr] at hnat
    exact_mod_cast hnat.symm

  have union_chi_split : ∀ {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
      (S₁ : PolarSurface I₁) (S₂ : PolarSurface I₂) {M : ℕ}
      (ι : Fin (S₁.nComps + S₂.nComps) → Fin M) (cid : Fin M),
      (∑ r ∈ Finset.univ.filter (fun r => ι r = cid),
        polarChiPunc (polarDisjointUnion S₁ S₂) r) =
      (∑ r₁ ∈ Finset.univ.filter (fun r₁ => ι (Fin.castAdd S₂.nComps r₁) = cid),
        polarChiPunc S₁ r₁) +
      (∑ r₂ ∈ Finset.univ.filter (fun r₂ => ι (Fin.natAdd S₁.nComps r₂) = cid),
        polarChiPunc S₂ r₂) := by
    intro I₁ I₂ _ _ _ _ S₁ S₂ M ι cid
    let fU : Fin (S₁.nComps + S₂.nComps) → ℤ := polarChiPunc (polarDisjointUnion S₁ S₂)
    change (∑ r ∈ Finset.univ.filter (fun r : Fin (S₁.nComps + S₂.nComps) => ι r = cid), fU r) = _
    simp only [Finset.sum_filter]
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun r₁ _ => ?_
      dsimp only [fU]
      rw [(hPS_union I₁ I₂ S₁ S₂).2.1 r₁]
    · refine Finset.sum_congr rfl fun r₂ _ => ?_
      dsimp only [fU]
      rw [(hPS_union I₁ I₂ S₁ S₂).2.2 r₂]

  have open_card_eq : ∀ {M : ℕ} (pt : Fin nNodes → Fin M) (cid : Fin M),
      ((Finset.univ.filter (fun x : bNew.toFinset =>
        col' x.val = true ∧
        pt ⟨ndOfLbl x.val, (hNdLbl x.val (List.mem_toFinset.mp x.property)).2.1⟩ = cid)).card : ℤ) =
      ((Finset.univ.filter (fun nd : Fin nNodes =>
        nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true ∧ pt nd = cid)).card : ℤ) := by
    intro M pt cid
    congr 1
    apply Finset.card_nbij (fun x : bNew.toFinset =>
      (⟨ndOfLbl x.val, (hNdLbl x.val (List.mem_toFinset.mp x.property)).2.1⟩ : Fin nNodes))
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hspec := hNdLbl x.val (List.mem_toFinset.mp x.property)
      exact ⟨hspec.2.2.1, hspec.2.2.2.symm.trans hx.1, hx.2⟩
    · intro x₁ _ x₂ _ heq
      exact Subtype.ext (hNdLblInj
        x₁.val (List.mem_toFinset.mp x₁.property)
        x₂.val (List.mem_toFinset.mp x₂.property)
        (congrArg Fin.val heq))
    · intro nd hnd
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hnd
      obtain ⟨lbl, hlbl_B, hlbl_eq⟩ := hOpenSurj nd.val hnd.1
      have hspec := hNdLbl lbl hlbl_B
      let x : bNew.toFinset := ⟨lbl, List.mem_toFinset.mpr hlbl_B⟩
      have hfin : (⟨ndOfLbl x.val, hspec.2.1⟩ : Fin nNodes) = nd := Fin.ext hlbl_eq
      refine ⟨x, ?_, hfin⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hspec.2.2.2.trans (hlbl_eq.symm ▸ hnd.2.1), hfin.symm ▸ hnd.2.2⟩

  let P_open : Fin nNodes → Prop := fun nd =>
    nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true
  let P_att : Fin nNodes → Prop := fun nd =>
    nd.val < kB ∧ chdNodeCol B col s nd.val = true
  let P_sad : Fin nNodes → Prop := fun nd =>
    nd.val = kB
  let nd_x : Fin nNodes := ⟨kB, Nat.lt_add_of_pos_right (by decide)⟩

  have sad_indicator_eq : ∀ {N : ℕ} (pt : Fin nNodes → Fin N) (r : Fin N),
      (if pt nd_x = r then (1 : ℤ) else 0) =
      ((Finset.univ.filter (fun nd : Fin nNodes => P_sad nd ∧ pt nd = r)).card : ℤ) := by
    intro N pt r
    have hset : Finset.univ.filter (fun nd : Fin nNodes => P_sad nd ∧ pt nd = r) =
        ({nd_x} : Finset (Fin nNodes)).filter (fun nd => pt nd = r) := by
      ext nd
      simp only [P_sad, nd_x, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hv, hp⟩ => ⟨Fin.ext hv, hp⟩, fun ⟨heq, hp⟩ => ⟨congrArg Fin.val heq, hp⟩⟩
    rw [hset, Finset.filter_singleton]
    split_ifs <;> simp

  
  have eqvGen_quot_prop : ∀ {A Q : Type} (R : A → A → Prop) (π : A → Q)
      (_hKer : ∀ a₁ a₂ : A, π a₁ = π a₂ ↔ Relation.EqvGen R a₁ a₂)
      (P : A → Prop) (_hInv : ∀ a₁ a₂ : A, R a₁ a₂ → (P a₁ ↔ P a₂)),
      ∃ P' : Q → Prop, ∀ a : A, P' (π a) ↔ P a := by
    intro A Q R π hKer P hInv
    have hEqvInv : ∀ a₁ a₂ : A, Relation.EqvGen R a₁ a₂ → (P a₁ ↔ P a₂) := by
      intro a₁ a₂ heqv
      induction heqv with
      | rel u v huv => exact hInv u v huv
      | refl u => exact Iff.rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
    refine ⟨fun q => ∃ a : A, π a = q ∧ P a, fun a => ⟨?_, fun hPa => ⟨a, rfl, hPa⟩⟩⟩
    rintro ⟨a₀, hπ, hPa₀⟩
    exact (hEqvInv a₀ a ((hKer a₀ a).mp hπ)).mp hPa₀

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

  obtain ⟨_, _, _, _, hM_spec_new, _, hCycs_new⟩ := hMG.2 bNew col' hBip1

  have h_partner_mem_bNew : ∀ (M' : KhMatching),
      IsBipartiteMatching bNew col' M' → ∀ z : ℕ, z ∈ bNew ↔ khPartner M' z ∈ bNew := by
    intro M' hM' z
    obtain ⟨_, _, _, hPairs', hPart'⟩ := hM_spec_new M' hM'
    by_cases hz : z ∈ bNew
    · exact ⟨fun _ => (hPart' z hz).1, fun _ => hz⟩
    · have h_fix : khPartner M' z = z := by
        unfold khPartner
        cases hfind : M'.find? (fun p => Nat.beq p.1 z || Nat.beq p.2 z) with
        | none => rfl
        | some uv =>
          exfalso
          obtain ⟨huv_mem, hpred⟩ := h_find_mem_pred M' _ uv hfind
          obtain ⟨huB, hvB, _⟩ := hPairs' uv huv_mem
          simp only [Bool.or_eq_true, Nat.beq_eq] at hpred
          rcases hpred with rfl | rfl <;> exact hz ‹_›
      rw [h_fix]

  let R_of : (ℕ → ℕ) → Fin nNodes → Fin nNodes → Prop := fun μ u v =>
    μ u.val = v.val ∨ (u.val, v.val) ∈ glues ∨ (v.val, u.val) ∈ glues

  have open_partner_eqv : ∀ (M_A : KhMatching) (res_A : Bool)
      (M_B : KhMatching) (res_B : Bool)
      (M_C : KhMatching) (res_C : Bool),
      IsBipartiteMatching B col M_A →
      IsBipartiteMatching B col M_B →
      IsBipartiteMatching B col M_C →
      ∀ (R₁ R₂ : Fin nNodes → Fin nNodes → Prop),
      (∀ u v, R_of (chdMatchAdj B M_A res_A) u v → R₁ u v) →
      (∀ u v, R_of (chdMatchAdj B M_B res_B) u v → R₁ u v) →
      (∀ u v, R_of (chdMatchAdj B M_C res_C) u v → R₂ u v) →
      let smA := khSmoothCrossing B M_A c res_A
      let smB := khSmoothCrossing B M_B c res_B
      let smC := khSmoothCrossing B M_C c res_C
      ∀ a b : ℕ,
        Relation.EqvGen
          (fun u v => khPartner smA.mNew u = v ∨ khPartner smB.mNew u = v ∨ khPartner smC.mNew u = v)
          a b →
        (a ∈ bNew ↔ b ∈ bNew) ∧
        (∀ (ha : a ∈ bNew) (hb : b ∈ bNew),
          Relation.EqvGen (fun x y => R₁ x y ∨ R₂ x y)
            ⟨ndOfLbl a, (hNdLbl a ha).2.1⟩ ⟨ndOfLbl b, (hNdLbl b hb).2.1⟩) := by
    intro M_A res_A M_B res_B M_C res_C hMA hMB hMC R₁ R₂ hRA hRB hRC smA smB smC a b heqv
    have hWA := hSmWalk M_A res_A hMA
    have hWB := hSmWalk M_B res_B hMB
    have hWC := hSmWalk M_C res_C hMC
    obtain ⟨_, _, _, hSmA_m, _, _, _, _, _, _, _, _, hOpenEqvA, _, _⟩ := hWA
    obtain ⟨_, _, _, hSmB_m, _, _, _, _, _, _, _, _, hOpenEqvB, _, _⟩ := hWB
    obtain ⟨_, _, _, hSmC_m, _, _, _, _, _, _, _, _, hOpenEqvC, _, _⟩ := hWC
    induction heqv with
    | rel u v huv =>
      rcases huv with hA | hB | hC
      · subst hA
        refine ⟨h_partner_mem_bNew smA.mNew hSmA_m u, fun hu hv => ?_⟩
        have hstep := (hOpenEqvA u hu _ hv (hNdLbl u hu).2.1 (hNdLbl _ hv).2.1).mpr (Or.inr rfl)
        exact Relation.EqvGen.mono (fun x y hxy => Or.inl (hRA x y hxy)) _ _ hstep
      · subst hB
        refine ⟨h_partner_mem_bNew smB.mNew hSmB_m u, fun hu hv => ?_⟩
        have hstep := (hOpenEqvB u hu _ hv (hNdLbl u hu).2.1 (hNdLbl _ hv).2.1).mpr (Or.inr rfl)
        exact Relation.EqvGen.mono (fun x y hxy => Or.inl (hRB x y hxy)) _ _ hstep
      · subst hC
        refine ⟨h_partner_mem_bNew smC.mNew hSmC_m u, fun hu hv => ?_⟩
        have hstep := (hOpenEqvC u hu _ hv (hNdLbl u hu).2.1 (hNdLbl _ hv).2.1).mpr (Or.inr rfl)
        exact Relation.EqvGen.mono (fun x y hxy => Or.inr (hRC x y hxy)) _ _ hstep
    | refl u =>
      exact ⟨Iff.rfl, fun hu _ => Relation.EqvGen.refl _⟩
    | symm u v _ ih =>
      exact ⟨ih.1.symm, fun hv hu => Relation.EqvGen.symm _ _ (ih.2 hu hv)⟩
    | trans u v w _ _ ih1 ih2 =>
      refine ⟨ih1.1.trans ih2.1, fun hu hw => ?_⟩
      have hv : v ∈ bNew := ih1.1.mp hu
      exact Relation.EqvGen.trans _ _ _ (ih1.2 hu hv) (ih2.2 hv hw)

  
  have master_3glue :
      ∀ (M_A : KhMatching) (res_A : Bool)
        (M_B : KhMatching) (res_B : Bool)
        (M_C : KhMatching) (res_C : Bool),
        IsBipartiteMatching B col M_A →
        IsBipartiteMatching B col M_B →
        IsBipartiteMatching B col M_C →
        let smA := khSmoothCrossing B M_A c res_A
        let smB := khSmoothCrossing B M_B c res_B
        let smC := khSmoothCrossing B M_C c res_C
        let cAB := khCyclesOfMatchings smA.mNew smB.mNew
        let cBC := khCyclesOfMatchings smB.mNew smC.mNew
        let cAC_loc := khCyclesOfMatchings smA.mNew smC.mNew
        let nMid := smB.loops.length
        let nAB := cAB.length
        let nBC := cBC.length
        let nAC := cAC_loc.length
        ∀ {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
          (p₁ : I₁ → Bool) (p₂ : I₂ → Bool)
          (Q₁ Q₂ : Fin nNodes → Prop) [DecidablePred Q₁] [DecidablePred Q₂]
          (R₁ R₂ : Fin nNodes → Fin nNodes → Prop)
          (S₁ : PolarSurface (I₁ ⊕ (Fin nMid ⊕ Fin nAB)))
          (pt₁ : Fin nNodes → Fin S₁.nComps)
          (S₂ : PolarSurface (I₂ ⊕ (Fin nMid ⊕ Fin nBC)))
          (pt₂ : Fin nNodes → Fin S₂.nComps),
          (∀ u v, R_of (chdMatchAdj B M_A res_A) u v → R₁ u v) →
          (∀ u v, R_of (chdMatchAdj B M_B res_B) u v → R₁ u v) →
          (∀ u v, R_of (chdMatchAdj B M_B res_B) u v → R₂ u v) →
          (∀ u v, R_of (chdMatchAdj B M_C res_C) u v → R₂ u v) →
          Function.Surjective pt₁ →
          S₁.pol = Sum.elim p₁ (Sum.elim (fun _ => false) (fun _ => true)) →
          (∀ r : Fin S₁.nComps, S₁.d r = 0) →
          (∀ u v : Fin nNodes, pt₁ u = pt₁ v ↔ Relation.EqvGen R₁ u v) →
          (∀ (j : Fin nMid) (nd : Fin nNodes),
            nd.val ∈ smB.loops.getD j.val [] → S₁.compOf (Sum.inr (Sum.inl j)) = pt₁ nd) →
          (∀ (k : Fin nAB) (lbl : ℕ) (nd : Fin nNodes),
            lbl ∈ cAB.getD k.val [] → (lbl, nd.val) ∈ openPairs →
            S₁.compOf (Sum.inr (Sum.inr k)) = pt₁ nd) →
          (∀ r₁ : Fin S₁.nComps, polarChiPunc S₁ r₁ =
            ((Finset.univ.filter (fun nd : Fin nNodes => P_open nd ∧ pt₁ nd = r₁)).card : ℤ) -
            ((Finset.univ.filter (fun nd : Fin nNodes => Q₁ nd ∧ pt₁ nd = r₁)).card : ℤ)) →
          Function.Surjective pt₂ →
          S₂.pol = Sum.elim p₂ (Sum.elim (fun _ => true) (fun _ => true)) →
          (∀ r : Fin S₂.nComps, S₂.d r = 0) →
          (∀ u v : Fin nNodes, pt₂ u = pt₂ v ↔ Relation.EqvGen R₂ u v) →
          (∀ (j : Fin nMid) (nd : Fin nNodes),
            nd.val ∈ smB.loops.getD j.val [] → S₂.compOf (Sum.inr (Sum.inl j)) = pt₂ nd) →
          (∀ (k : Fin nBC) (lbl : ℕ) (nd : Fin nNodes),
            lbl ∈ cBC.getD k.val [] → (lbl, nd.val) ∈ openPairs →
            S₂.compOf (Sum.inr (Sum.inr k)) = pt₂ nd) →
          (∀ r₂ : Fin S₂.nComps, polarChiPunc S₂ r₂ =
            ((Finset.univ.filter (fun nd : Fin nNodes => P_open nd ∧ pt₂ nd = r₂)).card : ℤ) -
            ((Finset.univ.filter (fun nd : Fin nNodes => Q₂ nd ∧ pt₂ nd = r₂)).card : ℤ)) →
          ∃ (S_glued : PolarSurface ((I₁ ⊕ I₂) ⊕ Fin nAC))
            (pt_glued : Fin nNodes → Fin S_glued.nComps)
            (S₃ : PolarSurface (Fin nAB ⊕ (Fin nBC ⊕ Fin nAC))),
            (∀ mAB mBC mAC : ℕ, mAC < 1 <<< nAC →
              (((khComposeBasis smA.mNew mAB smB.mNew mBC smC.mNew).filter
                (fun p => Nat.beq p.1 mAC)).map (fun p => (p.2 : ℚ))).sum =
                evalPolarSurface S₃
                  (Sum.elim (maskBits mAB) (Sum.elim (maskBits mBC) (maskBits mAC)))) ∧
            Function.Surjective pt_glued ∧
            S_glued.pol = Sum.elim (Sum.elim p₁ p₂) (fun _ => true) ∧
            (∀ r : Fin S_glued.nComps, S_glued.d r = 0) ∧
            (∀ u v : Fin nNodes,
              pt_glued u = pt_glued v ↔ Relation.EqvGen (fun x y => R₁ x y ∨ R₂ x y) u v) ∧
            (∀ (x₁ : I₁) (nd : Fin nNodes),
              S₁.compOf (Sum.inl x₁) = pt₁ nd →
              S_glued.compOf (Sum.inl (Sum.inl x₁)) = pt_glued nd) ∧
            (∀ (x₂ : I₂) (nd : Fin nNodes),
              S₂.compOf (Sum.inl x₂) = pt₂ nd →
              S_glued.compOf (Sum.inl (Sum.inr x₂)) = pt_glued nd) ∧
            (∀ (k : Fin nAC) (lbl : ℕ) (hlbl : lbl ∈ bNew),
              lbl ∈ cAC_loc.getD k.val [] →
              S_glued.compOf (Sum.inr k) = pt_glued ⟨ndOfLbl lbl, (hNdLbl lbl hlbl).2.1⟩) ∧
            (∀ cid : Fin S_glued.nComps, polarChiPunc S_glued cid =
              ((Finset.univ.filter (fun nd : Fin nNodes => P_open nd ∧ pt_glued nd = cid)).card : ℤ) -
              ((Finset.univ.filter (fun nd : Fin nNodes => Q₁ nd ∧ pt_glued nd = cid)).card : ℤ) -
              ((Finset.univ.filter (fun nd : Fin nNodes => Q₂ nd ∧ pt_glued nd = cid)).card : ℤ)) ∧
            (∀ (a₁ : I₁ → Bool) (a₂ : I₂ → Bool) (aOut : Fin nAC → Bool),
              (∑ bMid ∈ Finset.range (1 <<< nMid),
                ∑ mAB ∈ Finset.range (1 <<< nAB),
                  ∑ mBC ∈ Finset.range (1 <<< nBC),
                    evalPolarSurface S₁
                      (Sum.elim a₁ (Sum.elim (maskBits bMid) (maskBits mAB))) *
                    evalPolarSurface S₂
                      (Sum.elim a₂ (Sum.elim (maskBits bMid) (maskBits mBC))) *
                    evalPolarSurface S₃
                      (Sum.elim (maskBits mAB) (Sum.elim (maskBits mBC) aOut))) =
              evalPolarSurface S_glued (Sum.elim (Sum.elim a₁ a₂) aOut)) := by
    intro M_A res_A M_B res_B M_C res_C hMA hMB hMC
    dsimp only
    set smA := khSmoothCrossing B M_A c res_A
    set smB := khSmoothCrossing B M_B c res_B
    set smC := khSmoothCrossing B M_C c res_C
    set cAB := khCyclesOfMatchings smA.mNew smB.mNew
    set cBC := khCyclesOfMatchings smB.mNew smC.mNew
    set cAC_loc := khCyclesOfMatchings smA.mNew smC.mNew
    set nMid := smB.loops.length
    set nAB := cAB.length
    set nBC := cBC.length
    set nAC := cAC_loc.length
    intro I₁ I₂ _ _ _ _ p₁ p₂ Q₁ Q₂ _ _ R₁ R₂ S₁ pt₁ S₂ pt₂
      hRA hRB1 hRB2 hRC
      hSurj₁ hPol₁ hD0₁ hKer₁ hCompMid₁ hCompAB₁ hChi₁
      hSurj₂ hPol₂ hD0₂ hKer₂ hCompMid₂ hCompBC₂ hChi₂

    have hSmA : IsBipartiteMatching bNew col' smA.mNew := (hSmWalk M_A res_A hMA).2.2.2.1
    have hSmB : IsBipartiteMatching bNew col' smB.mNew := (hSmWalk M_B res_B hMB).2.2.2.1
    have hSmC : IsBipartiteMatching bNew col' smC.mNew := (hSmWalk M_C res_C hMC).2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, hLoopsSpecB, _, _, hLoopOrOpenB, _, _, _⟩ :=
      hSmWalk M_B res_B hMB

    obtain ⟨_, S₃, pt₃, hSurj₃, hPol₃, hD0₃, hKer₃, hCompAB₃, hCompBC₃, hCompAC₃, hChi₃, hEval₃⟩ :=
      hCP bNew col' hBip1 smA.mNew smB.mNew smC.mNew hSmA hSmB hSmC

    
    let U₁ := polarDisjointUnion S₁ S₃
    let J₁ := (I₁ ⊕ Fin nMid) ⊕ (Fin nBC ⊕ Fin nAC)
    let e₁ : J₁ ⊕ (Fin nAB ⊕ Fin nAB) ≃
        (I₁ ⊕ (Fin nMid ⊕ Fin nAB)) ⊕ (Fin nAB ⊕ (Fin nBC ⊕ Fin nAC)) :=
      { toFun := fun x => match x with
          | Sum.inl (Sum.inl (Sum.inl x₁)) => Sum.inl (Sum.inl x₁)
          | Sum.inl (Sum.inl (Sum.inr j)) => Sum.inl (Sum.inr (Sum.inl j))
          | Sum.inl (Sum.inr (Sum.inl kBC)) => Sum.inr (Sum.inr (Sum.inl kBC))
          | Sum.inl (Sum.inr (Sum.inr kAC)) => Sum.inr (Sum.inr (Sum.inr kAC))
          | Sum.inr (Sum.inl kAB) => Sum.inl (Sum.inr (Sum.inr kAB))
          | Sum.inr (Sum.inr kAB) => Sum.inr (Sum.inl kAB)
        invFun := fun y => match y with
          | Sum.inl (Sum.inl x₁) => Sum.inl (Sum.inl (Sum.inl x₁))
          | Sum.inl (Sum.inr (Sum.inl j)) => Sum.inl (Sum.inl (Sum.inr j))
          | Sum.inl (Sum.inr (Sum.inr kAB)) => Sum.inr (Sum.inl kAB)
          | Sum.inr (Sum.inl kAB) => Sum.inr (Sum.inr kAB)
          | Sum.inr (Sum.inr (Sum.inl kBC)) => Sum.inl (Sum.inr (Sum.inl kBC))
          | Sum.inr (Sum.inr (Sum.inr kAC)) => Sum.inl (Sum.inr (Sum.inr kAC))
        left_inv := by
          rintro ((((x₁ | j) | (kBC | kAC)) | (kAB | kAB))) <;> rfl
        right_inv := by
          rintro (((x₁ | (j | kAB)) | (kAB | (kBC | kAC)))) <;> rfl }

    have hNeck₁ : ∀ k : Fin nAB,
        (polarReindex e₁ U₁).pol (Sum.inr (Sum.inl k)) = true ∧
        (polarReindex e₁ U₁).pol (Sum.inr (Sum.inr k)) = false := by
      intro k
      simp [polarReindex, e₁, U₁, polarDisjointUnion, hPol₁, hPol₃]

    obtain ⟨S₁₃, π₁, hSurj_π₁, hPol_S₁₃, hComp_S₁₃, hKer_π₁, hD_S₁₃, hChi_S₁₃, hEval_S₁₃⟩ :=
      hPS_glue J₁ nAB (polarReindex e₁ U₁) hNeck₁

    
    let U₂ := polarDisjointUnion S₂ S₁₃
    let I_out := (I₁ ⊕ I₂) ⊕ Fin nAC
    let J₂ := I_out ⊕ (Fin nMid ⊕ Fin nMid)
    let e₂ : J₂ ⊕ (Fin nBC ⊕ Fin nBC) ≃
        (I₂ ⊕ (Fin nMid ⊕ Fin nBC)) ⊕ J₁ :=
      { toFun := fun x => match x with
          | Sum.inl (Sum.inl (Sum.inl (Sum.inl x₁))) => Sum.inr (Sum.inl (Sum.inl x₁))
          | Sum.inl (Sum.inl (Sum.inl (Sum.inr x₂))) => Sum.inl (Sum.inl x₂)
          | Sum.inl (Sum.inl (Sum.inr kAC)) => Sum.inr (Sum.inr (Sum.inr kAC))
          | Sum.inl (Sum.inr (Sum.inl j)) => Sum.inl (Sum.inr (Sum.inl j))
          | Sum.inl (Sum.inr (Sum.inr j)) => Sum.inr (Sum.inl (Sum.inr j))
          | Sum.inr (Sum.inl kBC) => Sum.inl (Sum.inr (Sum.inr kBC))
          | Sum.inr (Sum.inr kBC) => Sum.inr (Sum.inr (Sum.inl kBC))
        invFun := fun y => match y with
          | Sum.inl (Sum.inl x₂) => Sum.inl (Sum.inl (Sum.inl (Sum.inr x₂)))
          | Sum.inl (Sum.inr (Sum.inl j)) => Sum.inl (Sum.inr (Sum.inl j))
          | Sum.inl (Sum.inr (Sum.inr kBC)) => Sum.inr (Sum.inl kBC)
          | Sum.inr (Sum.inl (Sum.inl x₁)) => Sum.inl (Sum.inl (Sum.inl (Sum.inl x₁)))
          | Sum.inr (Sum.inl (Sum.inr j)) => Sum.inl (Sum.inr (Sum.inr j))
          | Sum.inr (Sum.inr (Sum.inl kBC)) => Sum.inr (Sum.inr kBC)
          | Sum.inr (Sum.inr (Sum.inr kAC)) => Sum.inl (Sum.inl (Sum.inr kAC))
        left_inv := by
          rintro (((((x₁ | x₂) | kAC) | (j | j)) | (kBC | kBC))) <;> rfl
        right_inv := by
          rintro (((x₂ | (j | kBC)) | ((x₁ | j) | (kBC | kAC)))) <;> rfl }

    have hNeck₂ : ∀ k : Fin nBC,
        (polarReindex e₂ U₂).pol (Sum.inr (Sum.inl k)) = true ∧
        (polarReindex e₂ U₂).pol (Sum.inr (Sum.inr k)) = false := by
      intro k
      simp [polarReindex, e₂, U₂, polarDisjointUnion, hPol₂, hPol_S₁₃, e₁, U₁, hPol₃]

    obtain ⟨S₁₂₃, π₂, hSurj_π₂, hPol_S₁₂₃, hComp_S₁₂₃, hKer_π₂, hD_S₁₂₃, hChi_S₁₂₃, hEval_S₁₂₃⟩ :=
      hPS_glue J₂ nBC (polarReindex e₂ U₂) hNeck₂

    
    have hNeck₃ : ∀ j : Fin nMid,
        S₁₂₃.pol (Sum.inr (Sum.inl j)) = true ∧
        S₁₂₃.pol (Sum.inr (Sum.inr j)) = false := by
      intro j
      simp [hPol_S₁₂₃, polarReindex, e₂, U₂, polarDisjointUnion, hPol₂, hPol_S₁₃, e₁, U₁, hPol₁]

    obtain ⟨S_glued, π₃, hSurj_π₃, hPol_glued, hComp_glued, hKer_π₃, hD_glued, hChi_glued, hEval_glued⟩ :=
      hPS_glue I_out nMid S₁₂₃ hNeck₃

    
    let π₁_sum : Fin (S₁.nComps + S₃.nComps) → Fin S₁₃.nComps := π₁
    let π₂_sum : Fin (S₂.nComps + S₁₃.nComps) → Fin S₁₂₃.nComps := π₂
    let ι₁ : Fin S₁.nComps → Fin S_glued.nComps :=
      fun r₁ => π₃ (π₂_sum (Fin.natAdd S₂.nComps (π₁_sum (Fin.castAdd S₃.nComps r₁))))
    let ι₂ : Fin S₂.nComps → Fin S_glued.nComps :=
      fun r₂ => π₃ (π₂_sum (Fin.castAdd S₁₃.nComps r₂))
    let ι₃ : Fin S₃.nComps → Fin S_glued.nComps :=
      fun r₃ => π₃ (π₂_sum (Fin.natAdd S₂.nComps (π₁_sum (Fin.natAdd S₁.nComps r₃))))
    let pt_glued : Fin nNodes → Fin S_glued.nComps :=
      fun u => ι₁ (pt₁ u)

    
    have hCycsAB := hCycs_new smA.mNew smB.mNew hSmA hSmB
    dsimp only at hCycsAB
    change cAB = _ ∧ _ at hCycsAB
    obtain ⟨_, _, hCAB_in, hCAB_idx, _⟩ := hCycsAB

    have hCycsBC := hCycs_new smB.mNew smC.mNew hSmB hSmC
    dsimp only at hCycsBC
    change cBC = _ ∧ _ at hCycsBC
    obtain ⟨_, _, hCBC_in, hCBC_idx, _⟩ := hCycsBC

    have hCycsAC := hCycs_new smA.mNew smC.mNew hSmA hSmC
    dsimp only at hCycsAC
    change cAC_loc = _ ∧ _ at hCycsAC
    obtain ⟨_, _, hCAC_in, hCAC_idx, _⟩ := hCycsAC

    
    have h_open_ι₁₃ : ∀ (lbl : ℕ) (hlbl : lbl ∈ bNew),
        π₁_sum (Fin.castAdd S₃.nComps (pt₁ ⟨ndOfLbl lbl, (hNdLbl lbl hlbl).2.1⟩)) =
        π₁_sum (Fin.natAdd S₁.nComps (pt₃ ⟨lbl, List.mem_toFinset.mpr hlbl⟩)) := by
      intro lbl hlbl
      let kAB : Fin nAB := ⟨khCycleIdxOfPt cAB lbl, (hCAB_idx lbl hlbl).1⟩
      have hlbl_in : lbl ∈ cAB.getD kAB.val [] := (hCAB_idx lbl hlbl).2.1
      have hnd_op := (hNdLbl lbl hlbl).1
      have hnd_lt := (hNdLbl lbl hlbl).2.1
      have hc1 := hCompAB₁ kAB lbl ⟨ndOfLbl lbl, hnd_lt⟩ hlbl_in hnd_op
      have hc3 := hCompAB₃ kAB ⟨lbl, List.mem_toFinset.mpr hlbl⟩ hlbl_in
      refine (hKer_π₁ _ _).mpr (Relation.EqvGen.rel _ _ ⟨kAB, ?_, ?_⟩)
      · simp [polarReindex, e₁, U₁, polarDisjointUnion, hc1]
      · simp [polarReindex, e₁, U₁, polarDisjointUnion, hc3]

    have h_open_ι₂₃ : ∀ (lbl : ℕ) (hlbl : lbl ∈ bNew),
        π₂_sum (Fin.castAdd S₁₃.nComps (pt₂ ⟨ndOfLbl lbl, (hNdLbl lbl hlbl).2.1⟩)) =
        π₂_sum (Fin.natAdd S₂.nComps (π₁_sum (Fin.natAdd S₁.nComps (pt₃ ⟨lbl, List.mem_toFinset.mpr hlbl⟩)))) := by
      intro lbl hlbl
      let kBC : Fin nBC := ⟨khCycleIdxOfPt cBC lbl, (hCBC_idx lbl hlbl).1⟩
      have hlbl_in : lbl ∈ cBC.getD kBC.val [] := (hCBC_idx lbl hlbl).2.1
      have hnd_op := (hNdLbl lbl hlbl).1
      have hnd_lt := (hNdLbl lbl hlbl).2.1
      have hc2 := hCompBC₂ kBC lbl ⟨ndOfLbl lbl, hnd_lt⟩ hlbl_in hnd_op
      have hc3 := hCompBC₃ kBC ⟨lbl, List.mem_toFinset.mpr hlbl⟩ hlbl_in
      refine (hKer_π₂ _ _).mpr (Relation.EqvGen.rel _ _ ⟨kBC, ?_, ?_⟩)
      · simp [polarReindex, e₂, U₂, polarDisjointUnion, hc2]
      · simp [polarReindex, e₂, U₂, polarDisjointUnion, hComp_S₁₃, e₁, U₁, hc3, π₁_sum]

    
    have h_ι₂_eq_pt : ∀ u : Fin nNodes, ι₂ (pt₂ u) = pt_glued u := by
      intro u
      by_cases hloop : ∃ j < nMid, u.val ∈ smB.loops.getD j []
      · obtain ⟨j, hj, hu_in⟩ := hloop
        let jFin : Fin nMid := ⟨j, hj⟩
        have hc1 := hCompMid₁ jFin u hu_in
        have hc2 := hCompMid₂ jFin u hu_in
        refine (hKer_π₃ _ _).mpr (Relation.EqvGen.rel _ _ ⟨jFin, ?_, ?_⟩)
        · simp [hComp_S₁₂₃, polarReindex, e₂, U₂, polarDisjointUnion, hc2, π₂_sum]
        · simp [hComp_S₁₂₃, polarReindex, e₂, U₂, polarDisjointUnion, hComp_S₁₃, e₁, U₁, hc1,
            π₂_sum, π₁_sum]
      · have hopen : ∃ lbl ∈ bNew, ∃ h : ndOfLbl lbl < nNodes,
            Relation.EqvGen (R_of (chdMatchAdj B M_B res_B)) u ⟨ndOfLbl lbl, h⟩ := by
          by_contra hno
          exact hloop ((hLoopOrOpenB u).mpr hno)
        obtain ⟨lbl, hlbl, hlt, heqvB⟩ := hopen
        have hfin_eq : (⟨ndOfLbl lbl, hlt⟩ : Fin nNodes) = ⟨ndOfLbl lbl, (hNdLbl lbl hlbl).2.1⟩ :=
          rfl
        rw [hfin_eq] at heqvB
        have hpt1_eq : pt₁ u = pt₁ ⟨ndOfLbl lbl, (hNdLbl lbl hlbl).2.1⟩ :=
          (hKer₁ _ _).mpr (Relation.EqvGen.mono hRB1 _ _ heqvB)
        have hpt2_eq : pt₂ u = pt₂ ⟨ndOfLbl lbl, (hNdLbl lbl hlbl).2.1⟩ :=
          (hKer₂ _ _).mpr (Relation.EqvGen.mono hRB2 _ _ heqvB)
        dsimp only [ι₂, pt_glued, ι₁]
        rw [hpt1_eq, hpt2_eq, h_open_ι₂₃ lbl hlbl, h_open_ι₁₃ lbl hlbl]

    
    have hSurj_glued : Function.Surjective pt_glued := by
      intro cid
      obtain ⟨r₁₂₃, rfl⟩ := hSurj_π₃ cid
      obtain ⟨r_u2, rfl⟩ := hSurj_π₂ r₁₂₃
      refine Fin.addCases (m := S₂.nComps) (n := S₁₃.nComps)
        (motive := fun r => ∃ u, pt_glued u = π₃ (π₂_sum r))
        (fun r₂ => ?_) (fun r₁₃ => ?_) r_u2
      · obtain ⟨u, rfl⟩ := hSurj₂ r₂
        exact ⟨u, (h_ι₂_eq_pt u).symm⟩
      · obtain ⟨r_u1, rfl⟩ := hSurj_π₁ r₁₃
        refine Fin.addCases (m := S₁.nComps) (n := S₃.nComps)
          (motive := fun r => ∃ u, pt_glued u = π₃ (π₂_sum (Fin.natAdd S₂.nComps (π₁_sum r))))
          (fun r₁ => ?_) (fun r₃ => ?_) r_u1
        · obtain ⟨u, rfl⟩ := hSurj₁ r₁
          exact ⟨u, rfl⟩
        · obtain ⟨x, rfl⟩ := hSurj₃ r₃
          have hlbl : x.val ∈ bNew := List.mem_toFinset.mp x.property
          have hx_eq : (⟨x.val, List.mem_toFinset.mpr hlbl⟩ : bNew.toFinset) = x := Subtype.ext rfl
          refine ⟨⟨ndOfLbl x.val, (hNdLbl x.val hlbl).2.1⟩, ?_⟩
          dsimp only [pt_glued, ι₁]
          rw [h_open_ι₁₃ x.val hlbl, hx_eq]

    
    let E : Fin nNodes → Fin nNodes → Prop :=
      fun u v => Relation.EqvGen (fun x y => R₁ x y ∨ R₂ x y) u v

    have hKer_glued : ∀ u v : Fin nNodes, pt_glued u = pt_glued v ↔ E u v := by
      intro u v
      constructor
      · intro hpt_eq
        let P₁₃ : Fin (S₁.nComps + S₃.nComps) → Prop :=
          Fin.addCases
            (fun r₁ => ∃ w : Fin nNodes, pt₁ w = r₁ ∧ E u w)
            (fun r₃ => ∃ x : bNew.toFinset, pt₃ x = r₃ ∧
              E u ⟨ndOfLbl x.val, (hNdLbl x.val (List.mem_toFinset.mp x.property)).2.1⟩)
        have hP₁₃_left : ∀ w : Fin nNodes, P₁₃ (Fin.castAdd S₃.nComps (pt₁ w)) ↔ E u w := by
          intro w
          simp only [P₁₃, Fin.addCases_left]
          refine ⟨?_, fun h => ⟨w, rfl, h⟩⟩
          rintro ⟨w', hw', hEw'⟩
          have heqv₁ : Relation.EqvGen R₁ w' w := (hKer₁ w' w).mp hw'
          exact Relation.EqvGen.trans _ _ _ hEw'
            (Relation.EqvGen.mono (fun _ _ h => Or.inl h) _ _ heqv₁)
        have hP₁₃_right : ∀ x : bNew.toFinset,
            P₁₃ (Fin.natAdd S₁.nComps (pt₃ x)) ↔
              E u ⟨ndOfLbl x.val, (hNdLbl x.val (List.mem_toFinset.mp x.property)).2.1⟩ := by
          intro x
          simp only [P₁₃, Fin.addCases_right]
          refine ⟨?_, fun h => ⟨x, rfl, h⟩⟩
          rintro ⟨x', hx', hEx'⟩
          have heqv₃ := (hKer₃ x' x).mp hx'
          have htr := (open_partner_eqv M_A res_A M_B res_B M_C res_C hMA hMB hMC
            R₁ R₂ hRA hRB1 hRC x'.val x.val heqv₃).2
            (List.mem_toFinset.mp x'.property) (List.mem_toFinset.mp x.property)
          exact Relation.EqvGen.trans _ _ _ hEx' htr
        have hP₁₃_inv : ∀ a b : Fin (S₁.nComps + S₃.nComps),
            (∃ k : Fin nAB,
              (polarReindex e₁ U₁).compOf (Sum.inr (Sum.inl k)) = a ∧
              (polarReindex e₁ U₁).compOf (Sum.inr (Sum.inr k)) = b) →
            (P₁₃ a ↔ P₁₃ b) := by
          rintro a b ⟨kAB, rfl, rfl⟩
          obtain ⟨hne, _, hmem_cyc⟩ := hCAB_in kAB.val kAB.isLt
          obtain ⟨lbl, hlbl_in⟩ := List.exists_mem_of_ne_nil _ hne
          have hlbl : lbl ∈ bNew := (hmem_cyc lbl hlbl_in).1
          let nd_lbl : Fin nNodes := ⟨ndOfLbl lbl, (hNdLbl lbl hlbl).2.1⟩
          let x_lbl : bNew.toFinset := ⟨lbl, List.mem_toFinset.mpr hlbl⟩
          have hc1 := hCompAB₁ kAB lbl nd_lbl hlbl_in (hNdLbl lbl hlbl).1
          have hc3 := hCompAB₃ kAB x_lbl hlbl_in
          have ha_eq : (polarReindex e₁ U₁).compOf (Sum.inr (Sum.inl kAB)) =
              Fin.castAdd S₃.nComps (pt₁ nd_lbl) := by
            simp [polarReindex, e₁, U₁, polarDisjointUnion, hc1]
          have hb_eq : (polarReindex e₁ U₁).compOf (Sum.inr (Sum.inr kAB)) =
              Fin.natAdd S₁.nComps (pt₃ x_lbl) := by
            simp [polarReindex, e₁, U₁, polarDisjointUnion, hc3]
          rw [ha_eq, hb_eq, hP₁₃_left nd_lbl, hP₁₃_right x_lbl]
        obtain ⟨P₁₃', hP₁₃'⟩ := eqvGen_quot_prop _ π₁_sum hKer_π₁ P₁₃ hP₁₃_inv

        let P₂ : Fin (S₂.nComps + S₁₃.nComps) → Prop :=
          Fin.addCases (fun r₂ => ∃ w : Fin nNodes, pt₂ w = r₂ ∧ E u w) P₁₃'
        have hP₂_left : ∀ w : Fin nNodes, P₂ (Fin.castAdd S₁₃.nComps (pt₂ w)) ↔ E u w := by
          intro w
          simp only [P₂, Fin.addCases_left]
          refine ⟨?_, fun h => ⟨w, rfl, h⟩⟩
          rintro ⟨w', hw', hEw'⟩
          have heqv₂ : Relation.EqvGen R₂ w' w := (hKer₂ w' w).mp hw'
          exact Relation.EqvGen.trans _ _ _ hEw'
            (Relation.EqvGen.mono (fun _ _ h => Or.inr h) _ _ heqv₂)
        have hP₂_inv : ∀ a b : Fin (S₂.nComps + S₁₃.nComps),
            (∃ k : Fin nBC,
              (polarReindex e₂ U₂).compOf (Sum.inr (Sum.inl k)) = a ∧
              (polarReindex e₂ U₂).compOf (Sum.inr (Sum.inr k)) = b) →
            (P₂ a ↔ P₂ b) := by
          rintro a b ⟨kBC, rfl, rfl⟩
          obtain ⟨hne, _, hmem_cyc⟩ := hCBC_in kBC.val kBC.isLt
          obtain ⟨lbl, hlbl_in⟩ := List.exists_mem_of_ne_nil _ hne
          have hlbl : lbl ∈ bNew := (hmem_cyc lbl hlbl_in).1
          let nd_lbl : Fin nNodes := ⟨ndOfLbl lbl, (hNdLbl lbl hlbl).2.1⟩
          let x_lbl : bNew.toFinset := ⟨lbl, List.mem_toFinset.mpr hlbl⟩
          have hc2 := hCompBC₂ kBC lbl nd_lbl hlbl_in (hNdLbl lbl hlbl).1
          have hc3 := hCompBC₃ kBC x_lbl hlbl_in
          have ha_eq : (polarReindex e₂ U₂).compOf (Sum.inr (Sum.inl kBC)) =
              Fin.castAdd S₁₃.nComps (pt₂ nd_lbl) := by
            simp [polarReindex, e₂, U₂, polarDisjointUnion, hc2]
          have hb_eq : (polarReindex e₂ U₂).compOf (Sum.inr (Sum.inr kBC)) =
              Fin.natAdd S₂.nComps (π₁_sum (Fin.natAdd S₁.nComps (pt₃ x_lbl))) := by
            simp [polarReindex, e₂, U₂, polarDisjointUnion, hComp_S₁₃, e₁, U₁, hc3, π₁_sum]
          rw [ha_eq, hb_eq, hP₂_left nd_lbl]
          simp only [P₂, Fin.addCases_right]
          rw [hP₁₃', hP₁₃_right x_lbl]
        obtain ⟨P₂', hP₂'⟩ := eqvGen_quot_prop _ π₂_sum hKer_π₂ P₂ hP₂_inv

        have hP₂'_inv : ∀ a b : Fin S₁₂₃.nComps,
            (∃ j : Fin nMid,
              S₁₂₃.compOf (Sum.inr (Sum.inl j)) = a ∧
              S₁₂₃.compOf (Sum.inr (Sum.inr j)) = b) →
            (P₂' a ↔ P₂' b) := by
          rintro a b ⟨jMid, rfl, rfl⟩
          obtain ⟨hne, _, hmem_loop, _⟩ := hLoopsSpecB jMid.val jMid.isLt
          obtain ⟨x, hx_in⟩ := List.exists_mem_of_ne_nil _ hne
          have hx_lt : x < nNodes := (hmem_loop x hx_in).1
          let nd_loop : Fin nNodes := ⟨x, hx_lt⟩
          have hc1 := hCompMid₁ jMid nd_loop hx_in
          have hc2 := hCompMid₂ jMid nd_loop hx_in
          have ha_eq : S₁₂₃.compOf (Sum.inr (Sum.inl jMid)) =
              π₂_sum (Fin.castAdd S₁₃.nComps (pt₂ nd_loop)) := by
            simp [hComp_S₁₂₃, polarReindex, e₂, U₂, polarDisjointUnion, hc2, π₂_sum]
          have hb_eq : S₁₂₃.compOf (Sum.inr (Sum.inr jMid)) =
              π₂_sum (Fin.natAdd S₂.nComps (π₁_sum (Fin.castAdd S₃.nComps (pt₁ nd_loop)))) := by
            simp [hComp_S₁₂₃, polarReindex, e₂, U₂, polarDisjointUnion, hComp_S₁₃, e₁, U₁, hc1,
              π₂_sum, π₁_sum]
          rw [ha_eq, hb_eq, hP₂', hP₂', hP₂_left nd_loop]
          simp only [P₂, Fin.addCases_right]
          rw [hP₁₃', hP₁₃_left nd_loop]
        obtain ⟨P₃', hP₃'⟩ := eqvGen_quot_prop _ π₃ hKer_π₃ P₂' hP₂'_inv

        have hP₃_pt : ∀ w : Fin nNodes, P₃' (pt_glued w) ↔ E u w := by
          intro w
          dsimp only [pt_glued, ι₁]
          rw [hP₃', hP₂']
          simp only [P₂, Fin.addCases_right]
          rw [hP₁₃', hP₁₃_left w]
        exact (hP₃_pt v).mp (hpt_eq ▸ (hP₃_pt u).mpr (Relation.EqvGen.refl u))
      · intro heqv
        induction heqv with
        | rel x y hxy =>
          rcases hxy with h1 | h2
          · dsimp only [pt_glued]
            rw [(hKer₁ x y).mpr (Relation.EqvGen.rel x y h1)]
          · rw [← h_ι₂_eq_pt x, ← h_ι₂_eq_pt y,
              (hKer₂ x y).mpr (Relation.EqvGen.rel x y h2)]
        | refl x => rfl
        | symm x y _ ih => exact ih.symm
        | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

    
    have hPol_out : S_glued.pol = Sum.elim (Sum.elim p₁ p₂) (fun _ => true) := by
      ext x
      rcases x with ((x₁ | x₂) | kAC) <;>
        simp [hPol_glued, hPol_S₁₂₃, polarReindex, e₂, U₂, polarDisjointUnion,
          hPol₂, hPol_S₁₃, e₁, U₁, hPol₁, hPol₃]

    have hD0_out : ∀ cid : Fin S_glued.nComps, S_glued.d cid = 0 := by
      intro cid
      rw [hD_glued cid]
      apply Finset.sum_eq_zero
      intro r₁₂₃ _
      rw [hD_S₁₂₃ r₁₂₃]
      apply Finset.sum_eq_zero
      intro r_u2 _
      change U₂.d r_u2 = 0
      refine Fin.addCases (m := S₂.nComps) (n := S₁₃.nComps)
        (motive := fun r => U₂.d r = 0)
        (fun r₂ => by simp [U₂, polarDisjointUnion, hD0₂ r₂])
        (fun r₁₃ => ?_) r_u2
      simp only [U₂, polarDisjointUnion, Fin.addCases_right]
      rw [hD_S₁₃ r₁₃]
      apply Finset.sum_eq_zero
      intro r_u1 _
      change U₁.d r_u1 = 0
      refine Fin.addCases (m := S₁.nComps) (n := S₃.nComps)
        (motive := fun r => U₁.d r = 0)
        (fun r₁ => by simp [U₁, polarDisjointUnion, hD0₁ r₁])
        (fun r₃ => by simp [U₁, polarDisjointUnion, hD0₃ r₃]) r_u1

    have hComp_out₁ : ∀ (x₁ : I₁) (nd : Fin nNodes),
        S₁.compOf (Sum.inl x₁) = pt₁ nd →
        S_glued.compOf (Sum.inl (Sum.inl x₁)) = pt_glued nd := by
      intro x₁ nd hc
      simp [hComp_glued, hComp_S₁₂₃, polarReindex, e₂, U₂, polarDisjointUnion,
        hComp_S₁₃, e₁, U₁, hc, pt_glued, ι₁, π₂_sum, π₁_sum]

    have hComp_out₂ : ∀ (x₂ : I₂) (nd : Fin nNodes),
        S₂.compOf (Sum.inl x₂) = pt₂ nd →
        S_glued.compOf (Sum.inl (Sum.inr x₂)) = pt_glued nd := by
      intro x₂ nd hc
      rw [← h_ι₂_eq_pt nd]
      simp [hComp_glued, hComp_S₁₂₃, polarReindex, e₂, U₂, polarDisjointUnion, hc, ι₂, π₂_sum]

    have hComp_outAC : ∀ (k : Fin nAC) (lbl : ℕ) (hlbl : lbl ∈ bNew),
        lbl ∈ cAC_loc.getD k.val [] →
        S_glued.compOf (Sum.inr k) = pt_glued ⟨ndOfLbl lbl, (hNdLbl lbl hlbl).2.1⟩ := by
      intro k lbl hlbl hlbl_in
      have hc3 := hCompAC₃ k ⟨lbl, List.mem_toFinset.mpr hlbl⟩ hlbl_in
      have h_eq : S_glued.compOf (Sum.inr k) =
          ι₃ (pt₃ ⟨lbl, List.mem_toFinset.mpr hlbl⟩) := by
        simp [hComp_glued, hComp_S₁₂₃, polarReindex, e₂, U₂, polarDisjointUnion,
          hComp_S₁₃, e₁, U₁, hc3, ι₃, π₂_sum, π₁_sum]
      rw [h_eq]
      dsimp only [ι₃, pt_glued, ι₁]
      rw [h_open_ι₁₃ lbl hlbl]

    
    have hChi_out : ∀ cid : Fin S_glued.nComps, polarChiPunc S_glued cid =
        ((Finset.univ.filter (fun nd : Fin nNodes => P_open nd ∧ pt_glued nd = cid)).card : ℤ) -
        ((Finset.univ.filter (fun nd : Fin nNodes => Q₁ nd ∧ pt_glued nd = cid)).card : ℤ) -
        ((Finset.univ.filter (fun nd : Fin nNodes => Q₂ nd ∧ pt_glued nd = cid)).card : ℤ) := by
      intro cid
      have h_step32 : polarChiPunc S_glued cid =
          (∑ r₂ ∈ Finset.univ.filter (fun r₂ => ι₂ r₂ = cid), polarChiPunc S₂ r₂) +
          (∑ r₁₃ ∈ Finset.univ.filter
              (fun r₁₃ => π₃ (π₂_sum (Fin.natAdd S₂.nComps r₁₃)) = cid),
            polarChiPunc S₁₃ r₁₃) := by
        rw [hChi_glued cid]
        have h2 : (∑ r₁₂₃ ∈ Finset.univ.filter (fun r => π₃ r = cid), polarChiPunc S₁₂₃ r₁₂₃) =
            ∑ r₁₂₃ ∈ Finset.univ.filter (fun r => π₃ r = cid),
              ∑ r_u2 ∈ Finset.univ.filter (fun r : Fin (S₂.nComps + S₁₃.nComps) => π₂_sum r = r₁₂₃),
                polarChiPunc (polarDisjointUnion S₂ S₁₃) r_u2 := by
          refine Finset.sum_congr rfl fun r₁₂₃ _ => ?_
          rw [hChi_S₁₂₃ r₁₂₃]
          change (∑ r ∈ Finset.univ.filter (fun r : Fin (S₂.nComps + S₁₃.nComps) => π₂_sum r = r₁₂₃),
            polarChiPunc (polarReindex e₂ (polarDisjointUnion S₂ S₁₃)) r) = _
          refine Finset.sum_congr rfl fun r_u2 _ =>
            (hPS_reidx _ _ e₂ (polarDisjointUnion S₂ S₁₃)).2 r_u2
        rw [h2, fiber_sum_comp π₂_sum π₃ cid (polarChiPunc (polarDisjointUnion S₂ S₁₃)),
            union_chi_split S₂ S₁₃ (fun r => π₃ (π₂_sum r)) cid]
      have h_step1 :
          (∑ r₁₃ ∈ Finset.univ.filter
              (fun r₁₃ => π₃ (π₂_sum (Fin.natAdd S₂.nComps r₁₃)) = cid),
            polarChiPunc S₁₃ r₁₃) =
          (∑ r₁ ∈ Finset.univ.filter (fun r₁ => ι₁ r₁ = cid), polarChiPunc S₁ r₁) +
          (∑ r₃ ∈ Finset.univ.filter (fun r₃ => ι₃ r₃ = cid), polarChiPunc S₃ r₃) := by
        have h1 : (∑ r₁₃ ∈ Finset.univ.filter
              (fun r₁₃ => π₃ (π₂_sum (Fin.natAdd S₂.nComps r₁₃)) = cid),
            polarChiPunc S₁₃ r₁₃) =
            ∑ r₁₃ ∈ Finset.univ.filter
              (fun r₁₃ => π₃ (π₂_sum (Fin.natAdd S₂.nComps r₁₃)) = cid),
              ∑ r_u1 ∈ Finset.univ.filter (fun r : Fin (S₁.nComps + S₃.nComps) => π₁_sum r = r₁₃),
                polarChiPunc (polarDisjointUnion S₁ S₃) r_u1 := by
          refine Finset.sum_congr rfl fun r₁₃ _ => ?_
          rw [hChi_S₁₃ r₁₃]
          change (∑ r ∈ Finset.univ.filter (fun r : Fin (S₁.nComps + S₃.nComps) => π₁_sum r = r₁₃),
            polarChiPunc (polarReindex e₁ (polarDisjointUnion S₁ S₃)) r) = _
          refine Finset.sum_congr rfl fun r_u1 _ =>
            (hPS_reidx _ _ e₁ (polarDisjointUnion S₁ S₃)).2 r_u1
        rw [h1, fiber_sum_comp π₁_sum (fun r₁₃ => π₃ (π₂_sum (Fin.natAdd S₂.nComps r₁₃))) cid
              (polarChiPunc (polarDisjointUnion S₁ S₃)),
            union_chi_split S₁ S₃ (fun r => π₃ (π₂_sum (Fin.natAdd S₂.nComps (π₁_sum r)))) cid]
      have h_sum₁ : (∑ r₁ ∈ Finset.univ.filter (fun r₁ => ι₁ r₁ = cid), polarChiPunc S₁ r₁) =
          ((Finset.univ.filter (fun nd : Fin nNodes => P_open nd ∧ pt_glued nd = cid)).card : ℤ) -
          ((Finset.univ.filter (fun nd : Fin nNodes => Q₁ nd ∧ pt_glued nd = cid)).card : ℤ) := by
        simp_rw [hChi₁, Finset.sum_sub_distrib]
        rw [card_fiber_collapse P_open pt₁ ι₁ cid, card_fiber_collapse Q₁ pt₁ ι₁ cid]
      have h_sum₂ : (∑ r₂ ∈ Finset.univ.filter (fun r₂ => ι₂ r₂ = cid), polarChiPunc S₂ r₂) =
          ((Finset.univ.filter (fun nd : Fin nNodes => P_open nd ∧ pt_glued nd = cid)).card : ℤ) -
          ((Finset.univ.filter (fun nd : Fin nNodes => Q₂ nd ∧ pt_glued nd = cid)).card : ℤ) := by
        simp_rw [hChi₂, Finset.sum_sub_distrib]
        rw [card_fiber_collapse P_open pt₂ ι₂ cid, card_fiber_collapse Q₂ pt₂ ι₂ cid]
        simp_rw [h_ι₂_eq_pt]
      have h_sum₃ : (∑ r₃ ∈ Finset.univ.filter (fun r₃ => ι₃ r₃ = cid), polarChiPunc S₃ r₃) =
          - ((Finset.univ.filter (fun nd : Fin nNodes => P_open nd ∧ pt_glued nd = cid)).card : ℤ) := by
        simp_rw [hChi₃, Finset.sum_neg_distrib]
        rw [card_fiber_collapse (fun x : bNew.toFinset => col' x.val = true) pt₃ ι₃ cid]
        have h_ι₃_pt : ∀ x : bNew.toFinset,
            ι₃ (pt₃ x) = pt_glued ⟨ndOfLbl x.val, (hNdLbl x.val (List.mem_toFinset.mp x.property)).2.1⟩ := by
          intro x
          have hlbl := List.mem_toFinset.mp x.property
          have hx_eq : (⟨x.val, List.mem_toFinset.mpr hlbl⟩ : bNew.toFinset) = x := Subtype.ext rfl
          dsimp only [ι₃, pt_glued, ι₁]
          rw [h_open_ι₁₃ x.val hlbl, hx_eq]
        simp_rw [h_ι₃_pt]
        rw [open_card_eq pt_glued cid]
        apply congrArg (fun t : Finset (Fin nNodes) => - (t.card : ℤ))
        ext nd
        simp [P_open, and_assoc]
      rw [h_step32, h_step1, h_sum₁, h_sum₂, h_sum₃]
      omega

    
    have hEval_out : ∀ (a₁ : I₁ → Bool) (a₂ : I₂ → Bool) (aOut : Fin nAC → Bool),
        (∑ bMid ∈ Finset.range (1 <<< nMid),
          ∑ mAB ∈ Finset.range (1 <<< nAB),
            ∑ mBC ∈ Finset.range (1 <<< nBC),
              evalPolarSurface S₁
                (Sum.elim a₁ (Sum.elim (maskBits bMid) (maskBits mAB))) *
              evalPolarSurface S₂
                (Sum.elim a₂ (Sum.elim (maskBits bMid) (maskBits mBC))) *
              evalPolarSurface S₃
                (Sum.elim (maskBits mAB) (Sum.elim (maskBits mBC) aOut))) =
        evalPolarSurface S_glued (Sum.elim (Sum.elim a₁ a₂) aOut) := by
      intro a₁ a₂ aOut
      let assign_out : I_out → Bool := Sum.elim (Sum.elim a₁ a₂) aOut
      rw [← hEval_glued assign_out, list_sum_range_eq]
      symm
      refine Finset.sum_congr rfl fun bMid _ => ?_
      let assign_J₂ : J₂ → Bool :=
        Sum.elim assign_out (Sum.elim (maskBits bMid) (maskBits bMid))
      rw [← hEval_S₁₂₃ assign_J₂, list_sum_range_eq]
      have h_step2_sum :
          (∑ mBC ∈ Finset.range (1 <<< nBC),
            evalPolarSurface (polarReindex e₂ U₂)
              (Sum.elim assign_J₂ (Sum.elim (maskBits mBC) (maskBits mBC)))) =
          ∑ mBC ∈ Finset.range (1 <<< nBC),
            evalPolarSurface S₂
              (Sum.elim a₂ (Sum.elim (maskBits bMid) (maskBits mBC))) *
            (∑ mAB ∈ Finset.range (1 <<< nAB),
              evalPolarSurface S₁
                (Sum.elim a₁ (Sum.elim (maskBits bMid) (maskBits mAB))) *
              evalPolarSurface S₃
                (Sum.elim (maskBits mAB) (Sum.elim (maskBits mBC) aOut))) := by
        refine Finset.sum_congr rfl fun mBC _ => ?_
        let assign_J₁ : J₁ → Bool :=
          Sum.elim (Sum.elim a₁ (maskBits bMid)) (Sum.elim (maskBits mBC) aOut)
        let assign_U₂ : (I₂ ⊕ (Fin nMid ⊕ Fin nBC)) ⊕ J₁ → Bool :=
          Sum.elim (Sum.elim a₂ (Sum.elim (maskBits bMid) (maskBits mBC))) assign_J₁
        have he₂_assign :
            Sum.elim assign_J₂ (Sum.elim (maskBits mBC) (maskBits mBC)) =
            (fun j => assign_U₂ (e₂ j)) := by
          ext x
          rcases x with ((((x₁ | x₂) | kAC) | (j | j)) | (kBC | kBC)) <;> rfl
        rw [he₂_assign, (hPS_reidx _ _ e₂ U₂).1 assign_U₂,
            (hPS_union _ _ S₂ S₁₃).1 _ assign_J₁,
            ← hEval_S₁₃ assign_J₁, list_sum_range_eq]
        congr 1
        refine Finset.sum_congr rfl fun mAB _ => ?_
        let assign_U₁ :
            (I₁ ⊕ (Fin nMid ⊕ Fin nAB)) ⊕ (Fin nAB ⊕ (Fin nBC ⊕ Fin nAC)) → Bool :=
          Sum.elim (Sum.elim a₁ (Sum.elim (maskBits bMid) (maskBits mAB)))
                   (Sum.elim (maskBits mAB) (Sum.elim (maskBits mBC) aOut))
        have he₁_assign :
            Sum.elim assign_J₁ (Sum.elim (maskBits mAB) (maskBits mAB)) =
            (fun j => assign_U₁ (e₁ j)) := by
          ext x
          rcases x with (((x₁ | j) | (kBC | kAC)) | (kAB | kAB)) <;> rfl
        rw [he₁_assign, (hPS_reidx _ _ e₁ U₁).1 assign_U₁,
            (hPS_union _ _ S₁ S₃).1]
      rw [h_step2_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun mAB _ => ?_
      refine Finset.sum_congr rfl fun mBC _ => ?_
      ring

    exact ⟨S_glued, pt_glued, S₃, hEval₃, hSurj_glued, hPol_out, hD0_out, hKer_glued,
      hComp_out₁, hComp_out₂, hComp_outAC, hChi_out, hEval_out⟩

  
  let μ₀₀ := chdMatchAdj B M0 false
  let μ₁₀ := chdMatchAdj B M1 false
  let μ₀₁ := chdMatchAdj B M0 true
  let μ₁₁ := chdMatchAdj B M1 true

  
  obtain ⟨_, S_att_f, pt_att_f, hSurj_att_f, hPol_att_f, hD0_att_f, hKer_att_f,
    hComp01_f, hCompL0_f, hCompL1_f, hCompOut_f, hChi_att_f, hEval_att_f⟩ :=
    hPolar.1 M0 M1 false hM0 hM1
  obtain ⟨_, S_sad_1, pt_sad_1, hSurj_sad_1, hPol_sad_1, hD0_sad_1, hKer_sad_1,
    hCompL0_s1, hCompL1_s1, hCompOut_s1, hChi_sad_1, hEval_sad_1⟩ :=
    hPolar.2 M1 hM1

  let cAB_L := khCyclesOfMatchings sm00.mNew sm10.mNew
  let cBC_L := khCyclesOfMatchings sm10.mNew sm11.mNew

  let e_att_L :
      (Fin c01.length ⊕ Fin sm00.loops.length) ⊕ (Fin sm10.loops.length ⊕ Fin cAB_L.length) ≃
      Fin c01.length ⊕ (Fin sm00.loops.length ⊕ (Fin sm10.loops.length ⊕ Fin cAB_L.length)) :=
    Equiv.sumAssoc (Fin c01.length) (Fin sm00.loops.length)
      (Fin sm10.loops.length ⊕ Fin cAB_L.length)

  let e_sad_L :
      Fin sm11.loops.length ⊕ (Fin sm10.loops.length ⊕ Fin cBC_L.length) ≃
      Fin sm10.loops.length ⊕ (Fin sm11.loops.length ⊕ Fin cBC_L.length) :=
    { toFun := fun x => match x with
        | Sum.inl l => Sum.inr (Sum.inl l)
        | Sum.inr (Sum.inl j) => Sum.inl j
        | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr k)
      invFun := fun y => match y with
        | Sum.inl j => Sum.inr (Sum.inl j)
        | Sum.inr (Sum.inl l) => Sum.inl l
        | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr k)
      left_inv := by rintro (l | (j | k)) <;> rfl
      right_inv := by rintro (j | (l | k)) <;> rfl }

  let R₁_L : Fin nNodes → Fin nNodes → Prop := fun x y =>
    μ₀₀ x.val = y.val ∨ μ₁₀ x.val = y.val ∨ (x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues
  let R₂_L : Fin nNodes → Fin nNodes → Prop := fun x y =>
    μ₁₀ x.val = y.val ∨ μ₁₁ x.val = y.val ∨ (x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues

  obtain ⟨S_LHS, pt_LHS, S₃_L, hEval₃_L, hSurj_LHS, hPol_LHS, hD0_LHS, hKer_LHS,
    hComp_LHS₁, hComp_LHS₂, hComp_LHS_AC, hChi_LHS, hEval_LHS⟩ :=
    master_3glue M0 false M1 false M1 true hM0 hM1 hM1
      (Sum.elim (fun _ => false) (fun _ => true)) (fun _ => false)
      P_att P_sad R₁_L R₂_L
      (polarReindex e_att_L S_att_f) pt_att_f
      (polarReindex e_sad_L S_sad_1) pt_sad_1
      (by intro u v h; rcases h with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3)))
      (by intro u v h; rcases h with h1 | h2 | h3
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3)))
      (by intro u v h; rcases h with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3)))
      (by intro u v h; rcases h with h1 | h2 | h3
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3)))
      hSurj_att_f
      (by ext x; rcases x with ((i | i0) | (j | k)) <;> simp [polarReindex, e_att_L, hPol_att_f])
      hD0_att_f
      hKer_att_f
      (fun j nd hnd => hCompL1_f j nd hnd)
      (fun k lbl nd hlbl hop => hCompOut_f k lbl nd hlbl hop)
      (fun r₁ => by
        let r₁' : Fin S_att_f.nComps := r₁
        change polarChiPunc (polarReindex e_att_L S_att_f) r₁' = _
        rw [(hPS_reidx _ _ e_att_L S_att_f).2 r₁', hChi_att_f r₁']
        congr 1 <;> apply congrArg (fun t : Finset (Fin nNodes) => (t.card : ℤ)) <;> ext nd
        · simp only [P_open, r₁', Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
          exact Iff.rfl
        · simp only [P_att, kB, r₁', Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
          exact Iff.rfl)
      hSurj_sad_1
      (by ext x; rcases x with (l | (j | k)) <;> simp [polarReindex, e_sad_L, hPol_sad_1])
      hD0_sad_1
      hKer_sad_1
      (fun j nd hnd => hCompL0_s1 j nd hnd)
      (fun k lbl nd hlbl hop => hCompOut_s1 k lbl nd hlbl hop)
      (fun r₂ => by
        let r₂' : Fin S_sad_1.nComps := r₂
        change polarChiPunc (polarReindex e_sad_L S_sad_1) r₂' = _
        rw [(hPS_reidx _ _ e_sad_L S_sad_1).2 r₂', hChi_sad_1 r₂', sad_indicator_eq pt_sad_1 r₂']
        congr 1
        apply congrArg (fun t : Finset (Fin nNodes) => (t.card : ℤ))
        ext nd
        simp only [P_open, r₂', Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
        exact Iff.rfl)

  
  obtain ⟨_, S_sad_0, pt_sad_0, hSurj_sad_0, hPol_sad_0, hD0_sad_0, hKer_sad_0,
    hCompL0_s0, hCompL1_s0, hCompOut_s0, hChi_sad_0, hEval_sad_0⟩ :=
    hPolar.2 M0 hM0
  obtain ⟨_, S_att_t, pt_att_t, hSurj_att_t, hPol_att_t, hD0_att_t, hKer_att_t,
    hComp01_t, hCompL0_t, hCompL1_t, hCompOut_t, hChi_att_t, hEval_att_t⟩ :=
    hPolar.1 M0 M1 true hM0 hM1

  let cAB_R := khCyclesOfMatchings sm00.mNew sm01.mNew
  let cBC_R := khCyclesOfMatchings sm01.mNew sm11.mNew

  let e_att_R :
      (Fin c01.length ⊕ Fin sm11.loops.length) ⊕ (Fin sm01.loops.length ⊕ Fin cBC_R.length) ≃
      Fin c01.length ⊕ (Fin sm01.loops.length ⊕ (Fin sm11.loops.length ⊕ Fin cBC_R.length)) :=
    { toFun := fun x => match x with
        | Sum.inl (Sum.inl i) => Sum.inl i
        | Sum.inl (Sum.inr l) => Sum.inr (Sum.inr (Sum.inl l))
        | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl j)
        | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr (Sum.inr k))
      invFun := fun y => match y with
        | Sum.inl i => Sum.inl (Sum.inl i)
        | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl j)
        | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inl (Sum.inr l)
        | Sum.inr (Sum.inr (Sum.inr k)) => Sum.inr (Sum.inr k)
      left_inv := by rintro ((i | l) | (j | k)) <;> rfl
      right_inv := by rintro (i | (j | (l | k))) <;> rfl }

  let R₁_R : Fin nNodes → Fin nNodes → Prop := fun x y =>
    μ₀₀ x.val = y.val ∨ μ₀₁ x.val = y.val ∨ (x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues
  let R₂_R : Fin nNodes → Fin nNodes → Prop := fun x y =>
    μ₀₁ x.val = y.val ∨ μ₁₁ x.val = y.val ∨ (x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues

  obtain ⟨S_RHS_raw, pt_RHS, S₃_R, hEval₃_R, hSurj_RHS, hPol_RHS, hD0_RHS, hKer_RHS,
    hComp_RHS₁, hComp_RHS₂, hComp_RHS_AC, hChi_RHS, hEval_RHS⟩ :=
    master_3glue M0 false M0 true M1 true hM0 hM0 hM1
      (fun _ => true) (Sum.elim (fun _ => false) (fun _ => false))
      P_sad P_att R₁_R R₂_R
      S_sad_0 pt_sad_0
      (polarReindex e_att_R S_att_t) pt_att_t
      (by intro u v h; rcases h with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3)))
      (by intro u v h; rcases h with h1 | h2 | h3
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3)))
      (by intro u v h; rcases h with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3)))
      (by intro u v h; rcases h with h1 | h2 | h3
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3)))
      hSurj_sad_0
      hPol_sad_0
      hD0_sad_0
      hKer_sad_0
      (fun j nd hnd => hCompL1_s0 j nd hnd)
      (fun k lbl nd hlbl hop => hCompOut_s0 k lbl nd hlbl hop)
      (fun r₁ => by
        rw [hChi_sad_0 r₁, sad_indicator_eq pt_sad_0 r₁]
        congr 1
        apply congrArg (fun t : Finset (Fin nNodes) => (t.card : ℤ))
        ext nd
        simp [P_open, and_assoc])
      hSurj_att_t
      (by ext x; rcases x with ((i | l) | (j | k)) <;> simp [polarReindex, e_att_R, hPol_att_t])
      hD0_att_t
      hKer_att_t
      (fun j nd hnd => hCompL0_t j nd hnd)
      (fun k lbl nd hlbl hop => hCompOut_t k lbl nd hlbl hop)
      (fun r₂ => by
        let r₂' : Fin S_att_t.nComps := r₂
        change polarChiPunc (polarReindex e_att_R S_att_t) r₂' = _
        rw [(hPS_reidx _ _ e_att_R S_att_t).2 r₂', hChi_att_t r₂']
        congr 1 <;> apply congrArg (fun t : Finset (Fin nNodes) => (t.card : ℤ)) <;> ext nd
        · simp only [P_open, r₂', Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
          exact Iff.rfl
        · simp only [P_att, kB, r₂', Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
          exact Iff.rfl)

  
  have prop_iff_1 : ∀ (PA PB PC PD PG : Prop), (PB ↔ PA) → (PC ↔ PD) →
      (((PA ∨ PB ∨ PG) ∨ (PB ∨ PD ∨ PG)) ↔ ((PA ∨ PC ∨ PG) ∨ (PC ∨ PD ∨ PG))) := by
    intro PA PB PC PD PG h1 h2
    rw [h1, h2]
    constructor
    · rintro ((hA | hA | hG) | (hA | hD | hG))
      · exact Or.inl (Or.inl hA)
      · exact Or.inl (Or.inl hA)
      · exact Or.inl (Or.inr (Or.inr hG))
      · exact Or.inl (Or.inl hA)
      · exact Or.inl (Or.inr (Or.inl hD))
      · exact Or.inl (Or.inr (Or.inr hG))
    · rintro ((hA | hD | hG) | (hD | hD | hG))
      · exact Or.inl (Or.inl hA)
      · exact Or.inr (Or.inr (Or.inl hD))
      · exact Or.inl (Or.inr (Or.inr hG))
      · exact Or.inr (Or.inr (Or.inl hD))
      · exact Or.inr (Or.inr (Or.inl hD))
      · exact Or.inl (Or.inr (Or.inr hG))
  have prop_iff_2 : ∀ (PA PB PC PD PG : Prop), (PB ↔ PD) → (PC ↔ PA) →
      (((PA ∨ PB ∨ PG) ∨ (PB ∨ PD ∨ PG)) ↔ ((PA ∨ PC ∨ PG) ∨ (PC ∨ PD ∨ PG))) := by
    intro PA PB PC PD PG h1 h2
    rw [h1, h2]
    constructor
    · rintro ((hA | hD | hG) | (hD | hD | hG))
      · exact Or.inl (Or.inl hA)
      · exact Or.inr (Or.inr (Or.inl hD))
      · exact Or.inl (Or.inr (Or.inr hG))
      · exact Or.inr (Or.inr (Or.inl hD))
      · exact Or.inr (Or.inr (Or.inl hD))
      · exact Or.inl (Or.inr (Or.inr hG))
    · rintro ((hA | hA | hG) | (hA | hD | hG))
      · exact Or.inl (Or.inl hA)
      · exact Or.inl (Or.inl hA)
      · exact Or.inl (Or.inr (Or.inr hG))
      · exact Or.inl (Or.inl hA)
      · exact Or.inl (Or.inr (Or.inl hD))
      · exact Or.inl (Or.inr (Or.inr hG))

  have hGen_iff : ∀ x y : Fin nNodes, (R₁_L x y ∨ R₂_L x y) ↔ (R₁_R x y ∨ R₂_R x y) := by
    intro x y
    cases hx : Nat.blt x.val kB
    · have h10 : μ₁₀ x.val = μ₀₀ x.val := by
        simp only [μ₁₀, μ₀₀, chdMatchAdj, kB, hx, Bool.false_eq_true, ↓reduceIte]
      have h01 : μ₀₁ x.val = μ₁₁ x.val := by
        simp only [μ₀₁, μ₁₁, chdMatchAdj, kB, hx, Bool.false_eq_true, ↓reduceIte]
      exact prop_iff_1
        (μ₀₀ x.val = y.val) (μ₁₀ x.val = y.val) (μ₀₁ x.val = y.val) (μ₁₁ x.val = y.val)
        ((x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues)
        (by rw [h10]) (by rw [h01])
    · have h10 : μ₁₀ x.val = μ₁₁ x.val := by
        simp only [μ₁₀, μ₁₁, chdMatchAdj, kB, hx, ↓reduceIte]
      have h01 : μ₀₁ x.val = μ₀₀ x.val := by
        simp only [μ₀₁, μ₀₀, chdMatchAdj, kB, hx, ↓reduceIte]
      exact prop_iff_2
        (μ₀₀ x.val = y.val) (μ₁₀ x.val = y.val) (μ₀₁ x.val = y.val) (μ₁₁ x.val = y.val)
        ((x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues)
        (by rw [h10]) (by rw [h01])

  have hKer_eq : ∀ u v : Fin nNodes, pt_LHS u = pt_LHS v ↔ pt_RHS u = pt_RHS v := by
    intro u v
    rw [hKer_LHS u v, hKer_RHS u v]
    exact ⟨Relation.EqvGen.mono (fun x y h => (hGen_iff x y).mp h) u v,
           Relation.EqvGen.mono (fun x y h => (hGen_iff x y).mpr h) u v⟩

  
  obtain ⟨sec, hsec⟩ := Function.surjective_iff_hasRightInverse.mp hSurj_LHS
  let φ_fn : Fin S_LHS.nComps → Fin S_RHS_raw.nComps := fun r => pt_RHS (sec r)
  have hφ_pt : ∀ u : Fin nNodes, φ_fn (pt_LHS u) = pt_RHS u := by
    intro u
    exact (hKer_eq (sec (pt_LHS u)) u).mp (hsec (pt_LHS u))
  have hφ_bij : Function.Bijective φ_fn := by
    refine ⟨?_, ?_⟩
    · intro r₁ r₂ heq
      have hpt : pt_LHS (sec r₁) = pt_LHS (sec r₂) := (hKer_eq (sec r₁) (sec r₂)).mpr heq
      rw [hsec r₁, hsec r₂] at hpt
      exact hpt
    · intro r'
      obtain ⟨u, rfl⟩ := hSurj_RHS r'
      exact ⟨pt_LHS u, hφ_pt u⟩
  let φ : Fin S_LHS.nComps ≃ Fin S_RHS_raw.nComps := Equiv.ofBijective φ_fn hφ_bij
  have hφ_apply : ∀ u : Fin nNodes, φ (pt_LHS u) = pt_RHS u := hφ_pt

  
  let e_ext :
      (((Fin c01.length ⊕ Fin sm00.loops.length) ⊕ Fin sm11.loops.length) ⊕ Fin cAC.length) ≃
      ((Fin sm00.loops.length ⊕ (Fin c01.length ⊕ Fin sm11.loops.length)) ⊕ Fin cAC.length) :=
    { toFun := fun x => match x with
        | Sum.inl (Sum.inl (Sum.inl i)) => Sum.inl (Sum.inr (Sum.inl i))
        | Sum.inl (Sum.inl (Sum.inr i0)) => Sum.inl (Sum.inl i0)
        | Sum.inl (Sum.inr i1) => Sum.inl (Sum.inr (Sum.inr i1))
        | Sum.inr k => Sum.inr k
      invFun := fun y => match y with
        | Sum.inl (Sum.inl i0) => Sum.inl (Sum.inl (Sum.inr i0))
        | Sum.inl (Sum.inr (Sum.inl i)) => Sum.inl (Sum.inl (Sum.inl i))
        | Sum.inl (Sum.inr (Sum.inr i1)) => Sum.inl (Sum.inr i1)
        | Sum.inr k => Sum.inr k
      left_inv := by rintro (((i | i0) | i1) | k) <;> rfl
      right_inv := by rintro ((i0 | (i | i1)) | k) <;> rfl }

  let S_RHS := polarReindex e_ext S_RHS_raw

  obtain ⟨_, _, _, _, _, _, hCycs_B⟩ := hMG.2 B col hBip0
  have hCycs01 := hCycs_B M0 M1 hM0 hM1
  dsimp only at hCycs01
  change c01 = _ ∧ _ at hCycs01
  obtain ⟨_, _, hC01_in, _, _⟩ := hCycs01

  have hCycsAC_main := hCycs_new sm00.mNew sm11.mNew hSm00 hSm11
  dsimp only at hCycsAC_main
  change cAC = _ ∧ _ at hCycsAC_main
  obtain ⟨_, _, hCAC_main_in, _, _⟩ := hCycsAC_main

  obtain ⟨_, _, _, _, _, _, _, _, hLoops00, _, _, _, _, _, _⟩ := hSmWalk M0 false hM0
  obtain ⟨_, _, _, _, _, _, _, _, hLoops11, _, _, _, _, _, _⟩ := hSmWalk M1 true hM1

  have hIso : PolarIso S_LHS S_RHS := by
    refine ⟨?_, φ, ?_, ?_, ?_⟩
    · ext x
      rcases x with (((i | i0) | i1) | k) <;>
        simp [S_RHS, polarReindex, e_ext, hPol_LHS, hPol_RHS]
    · intro x
      rcases x with (((i | i0) | i1) | k)
      · obtain ⟨hne, _, hmem_c01⟩ := hC01_in i.val i.isLt
        obtain ⟨w, hw_in⟩ := List.exists_mem_of_ne_nil _ hne
        have hwB : w ∈ B := (hmem_c01 w hw_in).1
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hwB
        let nd : Fin nNodes := ⟨idx, by omega⟩
        have hnd_getD : B.getD nd.val 0 = w := by
          dsimp [nd]; rw [h_getD_eq B idx hidx_lt, hidx_eq]
        have hL := hComp_LHS₁ (Sum.inl i) nd (hComp01_f i nd hidx_lt (by rw [hnd_getD]; exact hw_in))
        have hR := hComp_RHS₂ (Sum.inl i) nd (hComp01_t i nd hidx_lt (by rw [hnd_getD]; exact hw_in))
        change φ (S_LHS.compOf (Sum.inl (Sum.inl (Sum.inl i)))) =
          S_RHS_raw.compOf (Sum.inl (Sum.inr (Sum.inl i)))
        rw [hL, hR, hφ_apply nd]
      · obtain ⟨hne, _, hmem_l00, _⟩ := hLoops00 i0.val i0.isLt
        obtain ⟨x0, hx0_in⟩ := List.exists_mem_of_ne_nil _ hne
        let nd : Fin nNodes := ⟨x0, (hmem_l00 x0 hx0_in).1⟩
        have hL := hComp_LHS₁ (Sum.inr i0) nd (hCompL0_f i0 nd hx0_in)
        have hR := hComp_RHS₁ i0 nd (hCompL0_s0 i0 nd hx0_in)
        change φ (S_LHS.compOf (Sum.inl (Sum.inl (Sum.inr i0)))) =
          S_RHS_raw.compOf (Sum.inl (Sum.inl i0))
        rw [hL, hR, hφ_apply nd]
      · obtain ⟨hne, _, hmem_l11, _⟩ := hLoops11 i1.val i1.isLt
        obtain ⟨x1, hx1_in⟩ := List.exists_mem_of_ne_nil _ hne
        let nd : Fin nNodes := ⟨x1, (hmem_l11 x1 hx1_in).1⟩
        have hL := hComp_LHS₂ i1 nd (hCompL1_s1 i1 nd hx1_in)
        have hR := hComp_RHS₂ (Sum.inr i1) nd (hCompL1_t i1 nd hx1_in)
        change φ (S_LHS.compOf (Sum.inl (Sum.inr i1))) =
          S_RHS_raw.compOf (Sum.inl (Sum.inr (Sum.inr i1)))
        rw [hL, hR, hφ_apply nd]
      · obtain ⟨hne, _, hmem_cAC⟩ := hCAC_main_in k.val k.isLt
        obtain ⟨lbl, hlbl_in⟩ := List.exists_mem_of_ne_nil _ hne
        have hlbl : lbl ∈ bNew := (hmem_cAC lbl hlbl_in).1
        have hL := hComp_LHS_AC k lbl hlbl hlbl_in
        have hR := hComp_RHS_AC k lbl hlbl hlbl_in
        change φ (S_LHS.compOf (Sum.inr k)) = S_RHS_raw.compOf (Sum.inr k)
        rw [hL, hR, hφ_apply]
    · intro r
      change S_RHS_raw.d (φ r) = S_LHS.d r
      rw [hD0_RHS (φ r), hD0_LHS r]
    · intro r
      dsimp only [S_RHS]
      let r' : Fin S_RHS_raw.nComps := φ r
      change polarChiPunc (polarReindex e_ext S_RHS_raw) r' = polarChiPunc S_LHS r
      rw [(hPS_reidx _ _ e_ext S_RHS_raw).2 r', hChi_RHS r', hChi_LHS r]
      have hcard_eq : ∀ (P : Fin nNodes → Prop) [DecidablePred P],
          (Finset.univ.filter (fun nd : Fin nNodes => P nd ∧ pt_RHS nd = r')).card =
          (Finset.univ.filter (fun nd : Fin nNodes => P nd ∧ pt_LHS nd = r)).card := by
        intro P _
        congr 1
        ext nd
        simp only [r', Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hφ_apply nd, φ.injective.eq_iff]
      rw [hcard_eq P_open, hcard_eq P_sad, hcard_eq P_att]
      omega

  have hEval_eq_fn := hPS_iso _ S_LHS S_RHS hIso

  
  have hLHS_rewrite :
      ((List.range (1 <<< sm10.loops.length)).map (fun bMid =>
        cobCompQ sm00.mNew sm10.mNew sm11.mNew
          (horizAttachMap B c false M0 M1 f b0 bMid)
          (horizSaddleMap B c M1 bMid b1) outM)).sum =
      ∑ mF ∈ Finset.range (1 <<< c01.length),
        f mF * evalPolarSurface S_LHS
          (Sum.elim (Sum.elim (Sum.elim (maskBits mF) (maskBits b0)) (maskBits b1))
            (maskBits outM)) := by
    rw [list_sum_range_eq]
    have h_inner : ∀ bMid ∈ Finset.range (1 <<< sm10.loops.length),
        cobCompQ sm00.mNew sm10.mNew sm11.mNew
          (horizAttachMap B c false M0 M1 f b0 bMid)
          (horizSaddleMap B c M1 bMid b1) outM =
        ∑ mF ∈ Finset.range (1 <<< c01.length),
          f mF *
            (∑ mAB ∈ Finset.range (1 <<< cAB_L.length),
              ∑ mBC ∈ Finset.range (1 <<< cBC_L.length),
                evalPolarSurface (polarReindex e_att_L S_att_f)
                  (Sum.elim (Sum.elim (maskBits mF) (maskBits b0))
                    (Sum.elim (maskBits bMid) (maskBits mAB))) *
                evalPolarSurface (polarReindex e_sad_L S_sad_1)
                  (Sum.elim (maskBits b1) (Sum.elim (maskBits bMid) (maskBits mBC))) *
                evalPolarSurface S₃_L
                  (Sum.elim (maskBits mAB) (Sum.elim (maskBits mBC) (maskBits outM)))) := by
      intro bMid hbMid
      have hbMid_lt : bMid < 1 <<< sm10.loops.length := Finset.mem_range.mp hbMid
      unfold cobCompQ horizAttachMap horizSaddleMap
      dsimp only
      simp_rw [list_sum_range_eq]
      trans (∑ mAB ∈ Finset.range (1 <<< cAB_L.length),
          ∑ mBC ∈ Finset.range (1 <<< cBC_L.length),
            ∑ mF ∈ Finset.range (1 <<< c01.length),
              f mF *
                (evalPolarSurface (polarReindex e_att_L S_att_f)
                  (Sum.elim (Sum.elim (maskBits mF) (maskBits b0))
                    (Sum.elim (maskBits bMid) (maskBits mAB))) *
                evalPolarSurface (polarReindex e_sad_L S_sad_1)
                  (Sum.elim (maskBits b1) (Sum.elim (maskBits bMid) (maskBits mBC))) *
                evalPolarSurface S₃_L
                  (Sum.elim (maskBits mAB) (Sum.elim (maskBits mBC) (maskBits outM)))))
      · refine Finset.sum_congr rfl fun mAB hmAB => ?_
        have hmAB_lt : mAB < 1 <<< cAB_L.length := Finset.mem_range.mp hmAB
        refine Finset.sum_congr rfl fun mBC hmBC => ?_
        have hmBC_lt : mBC < 1 <<< cBC_L.length := Finset.mem_range.mp hmBC
        rw [hEval_sad_1 bMid b1 mBC hbMid_lt hb1 hmBC_lt,
            hEval₃_L mAB mBC outM hout,
            Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun mF _ => ?_
        rw [hEval_att_f mF b0 bMid mAB hb0 hbMid_lt hmAB_lt]
        have he_att :
            evalPolarSurface (polarReindex e_att_L S_att_f)
              (Sum.elim (Sum.elim (maskBits mF) (maskBits b0))
                (Sum.elim (maskBits bMid) (maskBits mAB))) =
            evalPolarSurface S_att_f
              (Sum.elim (maskBits mF)
                (Sum.elim (maskBits b0) (Sum.elim (maskBits bMid) (maskBits mAB)))) := by
          have ha : Sum.elim (Sum.elim (maskBits mF) (maskBits b0))
              (Sum.elim (maskBits bMid) (maskBits mAB)) =
              (fun j => (Sum.elim (maskBits mF)
                (Sum.elim (maskBits b0) (Sum.elim (maskBits bMid) (maskBits mAB)))) (e_att_L j)) := by
            ext x; rcases x with ((i | i0) | (j | k)) <;> rfl
          rw [ha, (hPS_reidx _ _ e_att_L S_att_f).1]
        have he_sad :
            evalPolarSurface (polarReindex e_sad_L S_sad_1)
              (Sum.elim (maskBits b1) (Sum.elim (maskBits bMid) (maskBits mBC))) =
            evalPolarSurface S_sad_1
              (Sum.elim (maskBits bMid) (Sum.elim (maskBits b1) (maskBits mBC))) := by
          have ha : Sum.elim (maskBits b1) (Sum.elim (maskBits bMid) (maskBits mBC)) =
              (fun j => (Sum.elim (maskBits bMid)
                (Sum.elim (maskBits b1) (maskBits mBC))) (e_sad_L j)) := by
            ext x; rcases x with (l | (j | k)) <;> rfl
          rw [ha, (hPS_reidx _ _ e_sad_L S_sad_1).1]
        rw [he_att, he_sad]
        ring
      · rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext mBC
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun mF _ => ?_
        rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun mAB _ => ?_
        rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl h_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun mF _ => ?_
    rw [← Finset.mul_sum, hEval_LHS]

  have hRHS_rewrite :
      ((List.range (1 <<< sm01.loops.length)).map (fun bMid =>
        cobCompQ sm00.mNew sm01.mNew sm11.mNew
          (horizSaddleMap B c M0 b0 bMid)
          (horizAttachMap B c true M0 M1 f bMid b1) outM)).sum =
      ∑ mF ∈ Finset.range (1 <<< c01.length),
        f mF * evalPolarSurface S_RHS_raw
          (Sum.elim (Sum.elim (maskBits b0) (Sum.elim (maskBits mF) (maskBits b1)))
            (maskBits outM)) := by
    rw [list_sum_range_eq]
    have h_inner : ∀ bMid ∈ Finset.range (1 <<< sm01.loops.length),
        cobCompQ sm00.mNew sm01.mNew sm11.mNew
          (horizSaddleMap B c M0 b0 bMid)
          (horizAttachMap B c true M0 M1 f bMid b1) outM =
        ∑ mF ∈ Finset.range (1 <<< c01.length),
          f mF *
            (∑ mAB ∈ Finset.range (1 <<< cAB_R.length),
              ∑ mBC ∈ Finset.range (1 <<< cBC_R.length),
                evalPolarSurface S_sad_0
                  (Sum.elim (maskBits b0) (Sum.elim (maskBits bMid) (maskBits mAB))) *
                evalPolarSurface (polarReindex e_att_R S_att_t)
                  (Sum.elim (Sum.elim (maskBits mF) (maskBits b1))
                    (Sum.elim (maskBits bMid) (maskBits mBC))) *
                evalPolarSurface S₃_R
                  (Sum.elim (maskBits mAB) (Sum.elim (maskBits mBC) (maskBits outM)))) := by
      intro bMid hbMid
      have hbMid_lt : bMid < 1 <<< sm01.loops.length := Finset.mem_range.mp hbMid
      unfold cobCompQ horizAttachMap horizSaddleMap
      dsimp only
      simp_rw [list_sum_range_eq]
      trans (∑ mAB ∈ Finset.range (1 <<< cAB_R.length),
          ∑ mBC ∈ Finset.range (1 <<< cBC_R.length),
            ∑ mF ∈ Finset.range (1 <<< c01.length),
              f mF *
                (evalPolarSurface S_sad_0
                  (Sum.elim (maskBits b0) (Sum.elim (maskBits bMid) (maskBits mAB))) *
                evalPolarSurface (polarReindex e_att_R S_att_t)
                  (Sum.elim (Sum.elim (maskBits mF) (maskBits b1))
                    (Sum.elim (maskBits bMid) (maskBits mBC))) *
                evalPolarSurface S₃_R
                  (Sum.elim (maskBits mAB) (Sum.elim (maskBits mBC) (maskBits outM)))))
      · refine Finset.sum_congr rfl fun mAB hmAB => ?_
        have hmAB_lt : mAB < 1 <<< cAB_R.length := Finset.mem_range.mp hmAB
        refine Finset.sum_congr rfl fun mBC hmBC => ?_
        have hmBC_lt : mBC < 1 <<< cBC_R.length := Finset.mem_range.mp hmBC
        rw [hEval_sad_0 b0 bMid mAB hb0 hbMid_lt hmAB_lt,
            hEval₃_R mAB mBC outM hout,
            Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun mF _ => ?_
        rw [hEval_att_t mF bMid b1 mBC hbMid_lt hb1 hmBC_lt]
        have he_att :
            evalPolarSurface (polarReindex e_att_R S_att_t)
              (Sum.elim (Sum.elim (maskBits mF) (maskBits b1))
                (Sum.elim (maskBits bMid) (maskBits mBC))) =
            evalPolarSurface S_att_t
              (Sum.elim (maskBits mF)
                (Sum.elim (maskBits bMid) (Sum.elim (maskBits b1) (maskBits mBC)))) := by
          have ha : Sum.elim (Sum.elim (maskBits mF) (maskBits b1))
              (Sum.elim (maskBits bMid) (maskBits mBC)) =
              (fun j => (Sum.elim (maskBits mF)
                (Sum.elim (maskBits bMid) (Sum.elim (maskBits b1) (maskBits mBC)))) (e_att_R j)) := by
            ext x; rcases x with ((i | l) | (j | k)) <;> rfl
          rw [ha, (hPS_reidx _ _ e_att_R S_att_t).1]
        rw [he_att]
        ring
      · rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext mBC
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun mF _ => ?_
        rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun mAB _ => ?_
        rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl h_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun mF _ => ?_
    rw [← Finset.mul_sum, hEval_RHS]

  rw [hLHS_rewrite, hRHS_rewrite]
  refine Finset.sum_congr rfl fun mF _ => ?_
  apply congrArg (fun z => f mF * z)
  let assign_L :
      (((Fin c01.length ⊕ Fin sm00.loops.length) ⊕ Fin sm11.loops.length) ⊕ Fin cAC.length) → Bool :=
    Sum.elim (Sum.elim (Sum.elim (maskBits mF) (maskBits b0)) (maskBits b1)) (maskBits outM)
  let assign_R :
      ((Fin sm00.loops.length ⊕ (Fin c01.length ⊕ Fin sm11.loops.length)) ⊕ Fin cAC.length) → Bool :=
    Sum.elim (Sum.elim (maskBits b0) (Sum.elim (maskBits mF) (maskBits b1))) (maskBits outM)
  have h_assign_ext : assign_L = (fun x => assign_R (e_ext x)) := by
    ext x
    rcases x with (((i | i0) | i1) | k) <;> rfl
  have h_iso_eval : evalPolarSurface S_LHS assign_L = evalPolarSurface S_RHS assign_L :=
    congr_fun hEval_eq_fn assign_L
  change evalPolarSurface S_LHS assign_L = evalPolarSurface S_RHS_raw assign_R
  rw [h_iso_eval]
  dsimp only [S_RHS]
  rw [h_assign_ext]
  exact (hPS_reidx _ _ e_ext S_RHS_raw).1 assign_R


theorem crossing_smooth_and_horiz_deloop_laws : TrieAndFracSpec → UfForestSpec → MatchingGenusSpec → PolarSurfaceSpec → ComposePolarSpec →
      CrossingHorizDeloopSpec :=
by
  intro _hTF hUF hMG hPS hCP crs cs c s hSub1
  dsimp only
  intro hSub0 hBip0 hBip1 hAllArcs
  have hSm :=
    chd_crossing_port_walk_and_smoothing hMG crs cs c s hSub1 hSub0 hBip0 hBip1 hAllArcs
  generalize subFrontier crs = B at hBip0 hSm ⊢
  generalize subFrontierCol crs cs = col at hBip0 hSm ⊢
  generalize subFrontier (crs ++ [c]) = bNew at hBip1 hSm ⊢
  generalize subFrontierCol (crs ++ [c]) (cs ++ [s]) = col' at hBip1 hSm ⊢
  have hPolar :=
    chd_horiz_deloop_polar_surface hUF hMG B col c s bNew col' hBip0 hBip1 hSm
  have hFunc :=
    chd_horiz_attach_comp_functoriality hMG hPS hCP B col c s bNew col' hBip0 hBip1 hSm hPolar
  have hSad :=
    chd_horiz_saddle_naturality hMG hPS hCP B col c s bNew col' hBip0 hBip1 hSm hPolar

  unfold ChdSmoothSpec at hSm
  unfold ChdHorizPolarSpec at hPolar
  dsimp only at hSm hPolar
  set glues := (chdCrossingPorts B c).1
  set openPairs := (chdCrossingPorts B c).2
  set openNds := openPairs.map Prod.snd
  set ndOfLbl : ℕ → ℕ := fun lbl => ((openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0
  obtain ⟨_, _, _, _, _, _, hNdLbl, hNdLblInj, hOpenSurj, hSmWalk⟩ := hSm

  have h_getD_eq : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length), l.getD i 0 = l[i] := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons a as ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

  have h_sum_nonneg : ∀ (xs : List ℚ), (∀ y ∈ xs, (0 : ℚ) ≤ y) → (0 : ℚ) ≤ xs.sum := by
    intro xs hnn
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.sum_cons]
      have hx := hnn x List.mem_cons_self
      have hxs := ih (fun y hy => hnn y (List.mem_cons_of_mem x hy))
      linarith

  have h_sum_ge_mem : ∀ (xs : List ℚ) (z : ℚ), (∀ y ∈ xs, (0 : ℚ) ≤ y) → z ∈ xs → z ≤ xs.sum := by
    intro xs z hnn hz
    induction xs with
    | nil => cases hz
    | cons x xs ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp hz with rfl | hmem
      · have hxs := h_sum_nonneg xs (fun y hy => hnn y (List.mem_cons_of_mem z hy))
        linarith
      · have hx := hnn x List.mem_cons_self
        have hrec := ih (fun y hy => hnn y (List.mem_cons_of_mem x hy)) hmem
        linarith

  have h_filt_sum_ne_zero : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (qd : ℕ × ℕ × ℕ × ℕ),
      qd ∈ L → 1 ≤ qd.2.2.2 →
      (((L.filter (fun x => Nat.beq x.1 qd.1 && Nat.beq x.2.1 qd.2.1 && Nat.beq x.2.2.1 qd.2.2.1)).map
        (fun x => (x.2.2.2 : ℚ))).sum) ≠ 0 := by
    intro L qd hmem hge1
    let Lf := L.filter (fun x => Nat.beq x.1 qd.1 && Nat.beq x.2.1 qd.2.1 && Nat.beq x.2.2.1 qd.2.2.1)
    have hqd_in : qd ∈ Lf := by
      rw [List.mem_filter]
      exact ⟨hmem, by simp⟩
    have hmap_in : (qd.2.2.2 : ℚ) ∈ Lf.map (fun x => (x.2.2.2 : ℚ)) :=
      List.mem_map_of_mem hqd_in
    have hnn : ∀ y ∈ Lf.map (fun x => (x.2.2.2 : ℚ)), (0 : ℚ) ≤ y := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
      exact Nat.cast_nonneg _
    have hle := h_sum_ge_mem _ _ hnn hmap_in
    have h1 : (1 : ℚ) ≤ (qd.2.2.2 : ℚ) := by exact_mod_cast hge1
    linarith

  have h_fiber_sum : ∀ (nComps : ℕ) (ptComp : Fin (B.length + 4) → Fin nComps)
      (P : Fin (B.length + 4) → Prop) [DecidablePred P],
      (∑ r : Fin nComps,
        ((Finset.univ.filter (fun nd : Fin (B.length + 4) => P nd ∧ ptComp nd = r)).card : ℤ)) =
      ((Finset.univ.filter P).card : ℤ) := by
    intro nComps ptComp P _
    have hnat : (Finset.univ.filter P).card =
        ∑ r : Fin nComps, ((Finset.univ.filter P).filter (fun nd => ptComp nd = r)).card :=
      Finset.card_eq_sum_card_fiberwise (f := ptComp) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
    have heq : ∀ r : Fin nComps,
        Finset.univ.filter (fun nd : Fin (B.length + 4) => P nd ∧ ptComp nd = r) =
        (Finset.univ.filter P).filter (fun nd => ptComp nd = r) := by
      intro r; ext nd; simp
    simp_rw [heq]
    exact_mod_cast hnat.symm

  have h_open_pos_card :
      (Finset.univ.filter (fun nd : Fin (B.length + 4) =>
        nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true)).card = bNew.length / 2 := by
    obtain ⟨hbNew_pw, _, hbNew_col, _, _, _, _⟩ := hMG.2 bNew col' hBip1
    have hbNew_nd : bNew.Nodup := hbNew_pw.nodup
    have h_fnd : (bNew.filter col').Nodup := hbNew_nd.filter _
    have h_card_t : (bNew.toFinset.filter (fun a => col' a = true)).card = bNew.length / 2 := by
      rw [← List.toFinset_filter, List.toFinset_card_of_nodup h_fnd, hbNew_col]
    have h_b1 :
        (Finset.univ.filter (fun nd : Fin (B.length + 4) =>
          nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true)).card =
        ((Finset.range (B.length + 4)).filter (fun m =>
          m ∈ openNds ∧ chdNodeCol B col s m = true)).card := by
      apply Finset.card_nbij (fun nd : Fin (B.length + 4) => nd.val)
      · intro nd hnd
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range] at hnd ⊢
        exact ⟨nd.isLt, hnd⟩
      · intro nd₁ _ nd₂ _ heq
        exact Fin.ext heq
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
        refine ⟨⟨m, hm.1⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hm.2
    have h_b2 :
        (bNew.toFinset.filter (fun a => col' a = true)).card =
        ((Finset.range (B.length + 4)).filter (fun m =>
          m ∈ openNds ∧ chdNodeCol B col s m = true)).card := by
      apply Finset.card_nbij ndOfLbl
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, Finset.mem_range] at ha ⊢
        obtain ⟨_, hlt, hin, hcol⟩ := hNdLbl a ha.1
        exact ⟨hlt, hin, hcol.symm.trans ha.2⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at ha₁ ha₂
        exact hNdLblInj a₁ ha₁.1 a₂ ha₂.1 heq
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
        obtain ⟨a, haB, rfl⟩ := hOpenSurj m hm.2.1
        obtain ⟨_, _, _, hcol⟩ := hNdLbl a haB
        refine ⟨a, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset]
        exact ⟨haB, hcol.trans hm.2.2⟩
    rw [h_b1, ← h_b2, h_card_t]

  have h_B_pos_card :
      (Finset.univ.filter (fun nd : Fin (B.length + 4) =>
        nd.val < B.length ∧ chdNodeCol B col s nd.val = true)).card = B.length / 2 := by
    obtain ⟨hB_pw, _, hB_col, _, _, _, _⟩ := hMG.2 B col hBip0
    have hB_nd : B.Nodup := hB_pw.nodup
    have h_fnd : (B.filter col).Nodup := hB_nd.filter _
    have h_card_u : (B.toFinset.filter (fun a => col a = true)).card = B.length / 2 := by
      rw [← List.toFinset_filter, List.toFinset_card_of_nodup h_fnd, hB_col]
    have h_bij :
        (Finset.univ.filter (fun nd : Fin (B.length + 4) =>
          nd.val < B.length ∧ chdNodeCol B col s nd.val = true)).card =
        (B.toFinset.filter (fun a => col a = true)).card := by
      apply Finset.card_nbij (fun nd : Fin (B.length + 4) => B.getD nd.val 0)
      · intro nd hnd
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_toFinset] at hnd ⊢
        have hlt : nd.val < B.length := hnd.1
        have hcol : col (B.getD nd.val 0) = true := by
          unfold chdNodeCol at hnd
          simp only [hlt, ↓reduceIte] at hnd
          exact hnd.2
        rw [h_getD_eq B nd.val hlt] at hcol ⊢
        exact ⟨List.getElem_mem hlt, hcol⟩
      · intro nd₁ hnd₁ nd₂ hnd₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hnd₁ hnd₂
        dsimp only at heq
        rw [h_getD_eq B nd₁.val hnd₁.1, h_getD_eq B nd₂.val hnd₂.1] at heq
        exact Fin.ext ((hB_nd.getElem_inj_iff).mp heq)
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at ha
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha.1
        have hi_nd : i < B.length + 4 := by omega
        refine ⟨⟨i, hi_nd⟩, ?_, h_getD_eq B i hi⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hi, ?_⟩
        unfold chdNodeCol
        simp only [hi, ↓reduceIte, h_getD_eq B i hi]
        exact ha.2
    rw [h_bij, h_card_u]

  have h_sum_pol_split : ∀ {α β : Type} [Fintype α] [Fintype β]
      (pA : α → Bool) (pB : β → Bool) (aA : α → Bool) (aB : β → Bool) (b : Bool),
      (∑ x : α ⊕ β, if Sum.elim pA pB x = b then (if Sum.elim aA aB x then (1 : ℤ) else -1) else 0) =
        (∑ x : α, if pA x = b then (if aA x then (1 : ℤ) else -1) else 0) +
        (∑ y : β, if pB y = b then (if aB y then (1 : ℤ) else -1) else 0) := by
    intro α β _ _ pA pB aA aB b
    rw [Fintype.sum_sum_type]
    congr 1

  have hPS_mask := hPS.2.2.2.2.1
  have hPS_pop := hPS.2.2.2.2.2.1
  have hPS_deg := hPS.2.2.2.2.2.2

  refine ⟨?_, ?_, ?_, ?_, hFunc, hSad⟩
  · intro M res hM
    have hW := hSmWalk M res hM
    exact ⟨hW.1, hW.2.2.2.1⟩
  · intro M0 M1 res mF qd hM0 hM1 hmF hqd
    obtain ⟨hBounds, S, ptComp, _, hPol, hD0, _, _, _, _, _, hChi, hEval⟩ :=
      hPolar.1 M0 M1 res hM0 hM1
    obtain ⟨hb0, hb1, hout, hwt⟩ := hBounds mF qd hqd
    refine ⟨hb0, hb1, hout, ?_⟩
    have h_nz : evalPolarSurface S
        (Sum.elim (maskBits mF)
          (Sum.elim (maskBits qd.1) (Sum.elim (maskBits qd.2.1) (maskBits qd.2.2.1)))) ≠ 0 := by
      rw [← hEval mF qd.1 qd.2.1 qd.2.2.1 hb0 hb1 hout]
      exact h_filt_sum_ne_zero _ qd hqd hwt
    have h_deg := hPS_deg _ S
      (Sum.elim (maskBits mF)
        (Sum.elim (maskBits qd.1) (Sum.elim (maskBits qd.2.1) (maskBits qd.2.2.1)))) hD0 h_nz
    rw [hPol, Finset.sum_filter, Finset.sum_filter] at h_deg
    simp only [h_sum_pol_split, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Finset.sum_const_zero, zero_add, add_zero] at h_deg
    rw [← hPS_pop _ mF hmF, ← hPS_pop _ qd.1 hb0, ← hPS_pop _ qd.2.1 hb1,
        ← hPS_pop _ qd.2.2.1 hout] at h_deg
    have h_chi_sum : (∑ r : Fin S.nComps, polarChiPunc S r) =
        ((bNew.length / 2 : ℕ) : ℤ) - ((B.length / 2 : ℕ) : ℤ) := by
      simp_rw [hChi, Finset.sum_sub_distrib, ← and_assoc]
      rw [h_fiber_sum S.nComps ptComp, h_fiber_sum S.nComps ptComp,
          h_open_pos_card, h_B_pos_card]
    rw [h_chi_sum] at h_deg
    omega
  · intro M qd hM hqd
    obtain ⟨hBounds, S, ptComp, _, hPol, hD0, _, _, _, _, hChi, hEval⟩ :=
      hPolar.2 M hM
    obtain ⟨hb0, hb1, hout, hwt⟩ := hBounds qd hqd
    refine ⟨hb0, hb1, hout, ?_⟩
    have h_nz : evalPolarSurface S
        (Sum.elim (maskBits qd.1) (Sum.elim (maskBits qd.2.1) (maskBits qd.2.2.1))) ≠ 0 := by
      rw [← hEval qd.1 qd.2.1 qd.2.2.1 hb0 hb1 hout]
      exact h_filt_sum_ne_zero _ qd hqd hwt
    have h_deg := hPS_deg _ S
      (Sum.elim (maskBits qd.1) (Sum.elim (maskBits qd.2.1) (maskBits qd.2.2.1))) hD0 h_nz
    rw [hPol, Finset.sum_filter, Finset.sum_filter] at h_deg
    simp only [h_sum_pol_split, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Finset.sum_const_zero, zero_add, add_zero] at h_deg
    rw [← hPS_pop _ qd.1 hb0, ← hPS_pop _ qd.2.1 hb1, ← hPS_pop _ qd.2.2.1 hout] at h_deg
    have h_chi_sum : (∑ r : Fin S.nComps, polarChiPunc S r) =
        ((bNew.length / 2 : ℕ) : ℤ) - 1 := by
      simp_rw [hChi, Finset.sum_sub_distrib, ← and_assoc]
      rw [h_fiber_sum S.nComps ptComp, h_open_pos_card, Finset.sum_ite_eq]
      simp
    rw [h_chi_sum] at h_deg
    omega
  · intro M res b0 b1 hM hb0 hb1
    ext outM
    have h_if_apply : (if b0 = b1 then cobIdQ else fun _ => (0 : ℚ)) outM =
        if b0 = b1 then cobIdQ outM else 0 := by
      split_ifs <;> rfl
    rw [h_if_apply]
    have hPolMM := hPolar.1 M M res hM hM
    have hWalkM := hSmWalk M res hM
    unfold horizAttachMap
    dsimp only
    set sm := khSmoothCrossing B M c res
    set c01 := khCyclesOfMatchings M M
    set cOut := khCyclesOfMatchings sm.mNew sm.mNew
    set W0 : ℚ := (((khHorizDeloopAllBits B c01 cOut sm sm 0 res res).filter (fun qd =>
      Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
      (fun qd => (qd.2.2.2 : ℚ))).sum
    have h_att_eq : ((List.range (1 <<< c01.length)).map (fun mF =>
        cobIdQ mF *
          (((khHorizDeloopAllBits B c01 cOut sm sm mF res res).filter (fun qd =>
            Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
            (fun qd => (qd.2.2.2 : ℚ))).sum)).sum = W0 := by
      have h_pos : 0 < 1 <<< c01.length := by
        rw [Nat.shiftLeft_eq, one_mul]; exact Nat.two_pow_pos _
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h_pos)
      rw [hk, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, List.sum_cons, cobIdQ, ↓reduceIte, one_mul]
      have h_tail : (List.map ((fun mF =>
          (if mF = 0 then (1 : ℚ) else 0) *
            (((khHorizDeloopAllBits B c01 cOut sm sm mF res res).filter (fun qd =>
              Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
              (fun qd => (qd.2.2.2 : ℚ))).sum) ∘ Nat.succ) (List.range k)).sum = 0 := by
        have h0 : ∀ x ∈ List.range k,
            ((fun mF =>
              (if mF = 0 then (1 : ℚ) else 0) *
                (((khHorizDeloopAllBits B c01 cOut sm sm mF res res).filter (fun qd =>
                  Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
                  (fun qd => (qd.2.2.2 : ℚ))).sum) ∘ Nat.succ) x = 0 := by
          intro x _; simp
        rw [List.map_congr_left h0, List.map_const', List.sum_replicate, nsmul_zero]
      rw [h_tail, add_zero]
    rw [h_att_eq]
    obtain ⟨hBounds, S, ptComp, hSurj, hPol, hD0, hKer, hComp01, hCompL0, hCompL1, hCompOut, hChi, hEval⟩ :=
      hPolMM
    have hOut_pos : 0 < 1 <<< cOut.length := by
      rw [Nat.shiftLeft_eq, one_mul]; exact Nat.two_pow_pos _
    by_cases h_out : outM < 1 <<< cOut.length
    swap
    · have h_empty : (khHorizDeloopAllBits B c01 cOut sm sm 0 res res).filter (fun qd =>
          Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM) = [] := by
        rw [List.filter_eq_nil_iff]
        intro qd hqd
        have hout_lt := (hBounds 0 qd hqd).2.2.1
        have hne : qd.2.2.1 ≠ outM := by omega
        simp [hne]
      have hout_ne0 : outM ≠ 0 := by omega
      simp [W0, h_empty, cobIdQ, hout_ne0]

    dsimp only [W0]
    rw [hEval 0 b0 b1 outM hb0 hb1 h_out]
    set assign :
        (Fin c01.length ⊕ (Fin sm.loops.length ⊕ (Fin sm.loops.length ⊕ Fin cOut.length))) → Bool :=
      Sum.elim (maskBits 0)
        (Sum.elim (maskBits b0) (Sum.elim (maskBits b1) (maskBits outM)))

    have h_mask0 : ∀ {m : ℕ} (j : Fin m), maskBits 0 j = false := by
      intro m j
      unfold maskBits khTestBit
      simp only [Nat.zero_shiftRight, Nat.zero_and]
      rfl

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

    have h_self_eqv : ∀ (B' : List ℕ) (col_b : ℕ → Bool) (M' : KhMatching),
        IsBipartiteFrontier B' col_b → IsBipartiteMatching B' col_b M' →
        ∀ x y : ℕ,
          Relation.EqvGen (fun u v => khPartner M' u = v ∨ khPartner M' u = v) x y →
          y = x ∨ y = khPartner M' x := by
      intro B' col_b M' hBip' hM' x y heqv
      obtain ⟨_, _, _, _, hM'_spec, _, _⟩ := hMG.2 B' col_b hBip'
      obtain ⟨_, _, _, hPairs', hPart'⟩ := hM'_spec M' hM'
      have h_inv_all : ∀ z : ℕ, khPartner M' (khPartner M' z) = z := by
        intro z
        by_cases hz : z ∈ B'
        · exact (hPart' z hz).2.2.1
        · have h_fix : khPartner M' z = z := by
            unfold khPartner
            cases hfind : M'.find? (fun p => Nat.beq p.1 z || Nat.beq p.2 z) with
            | none => rfl
            | some uv =>
              exfalso
              obtain ⟨huv_mem, hpred⟩ := h_find_mem_pred M' _ uv hfind
              obtain ⟨huB, hvB, _⟩ := hPairs' uv huv_mem
              simp only [Bool.or_eq_true, Nat.beq_eq] at hpred
              rcases hpred with rfl | rfl <;> exact hz ‹_›
          rw [h_fix, h_fix]
      induction heqv with
      | rel u v huv => rcases huv with rfl | rfl <;> exact Or.inr rfl
      | refl u => exact Or.inl rfl
      | symm u v _ ih =>
        rcases ih with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (h_inv_all u).symm
      | trans u v w _ _ ih1 ih2 =>
        rcases ih1 with rfl | rfl
        · exact ih2
        · rcases ih2 with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (h_inv_all u)

    have h_card_sum_split : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
        (P : α ⊕ β → Prop) [DecidablePred P],
        (Finset.univ.filter P).card =
          (Finset.univ.filter (fun a : α => P (Sum.inl a))).card +
          (Finset.univ.filter (fun b : β => P (Sum.inr b))).card := by
      intro α β _ _ _ _ P _
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sum_type]

    obtain ⟨_, _, _, hSmMNew, _, _, _, _, hLoopsSpec, hLoopsDisj, hLoopsEqv, hLoopOrOpen,
      hOpenEqv, _, _⟩ := hWalkM
    set μ := chdMatchAdj B M res
    set R_sm : Fin (B.length + 4) → Fin (B.length + 4) → Prop := fun u v =>
      μ u.val = v.val ∨ (u.val, v.val) ∈ glues ∨ (v.val, u.val) ∈ glues

    have hKer_sm : ∀ u v : Fin (B.length + 4), ptComp u = ptComp v ↔ Relation.EqvGen R_sm u v := by
      intro u v
      rw [hKer u v]
      constructor
      · intro h; induction h with
        | rel x y hxy =>
          refine Relation.EqvGen.rel x y ?_
          rcases hxy with h1 | h2 | h3 | h4
          · exact Or.inl h1
          · exact Or.inl h2
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr h4)
        | refl x => exact Relation.EqvGen.refl x
        | symm x y _ ih => exact Relation.EqvGen.symm x y ih
        | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans x y z ih1 ih2
      · intro h; induction h with
        | rel x y hxy =>
          refine Relation.EqvGen.rel x y ?_
          rcases hxy with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3))
        | refl x => exact Relation.EqvGen.refl x
        | symm x y _ ih => exact Relation.EqvGen.symm x y ih
        | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans x y z ih1 ih2

    obtain ⟨hB_pw, _, _, _, hM_spec_B, _, hCycs_B⟩ := hMG.2 B col hBip0
    have hB_nd : B.Nodup := hB_pw.nodup
    obtain ⟨_, _, _, _, hPart_M⟩ := hM_spec_B M hM
    have hCycsMM := hCycs_B M M hM hM
    dsimp only at hCycsMM
    change c01 = c01 ∧ _ at hCycsMM
    obtain ⟨_, _, hC01_in, hC01_idx, hC01_eqv⟩ := hCycsMM

    obtain ⟨_, _, _, _, hM_spec_new, _, hCycs_new⟩ := hMG.2 bNew col' hBip1
    obtain ⟨_, _, _, _, hPart_new⟩ := hM_spec_new sm.mNew hSmMNew
    have hCycsOut := hCycs_new sm.mNew sm.mNew hSmMNew hSmMNew
    dsimp only at hCycsOut
    change cOut = cOut ∧ _ at hCycsOut
    obtain ⟨_, _, hCOut_in, hCOut_idx, hCOut_eqv⟩ := hCycsOut

    have h_c01_card : ∀ r : Fin S.nComps,
        (Finset.univ.filter (fun j : Fin c01.length => S.compOf (Sum.inl j) = r)).card =
        (Finset.univ.filter (fun nd : Fin (B.length + 4) =>
          nd.val < B.length ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = r)).card := by
      intro r
      symm
      apply Finset.card_bij (fun (nd : Fin (B.length + 4)) hnd =>
        have hlt : nd.val < B.length := (Finset.mem_filter.mp hnd).2.1
        have hmemB : B.getD nd.val 0 ∈ B := by
          rw [h_getD_eq B nd.val hlt]; exact List.getElem_mem hlt
        (⟨khCycleIdxOfPt c01 (B.getD nd.val 0), (hC01_idx _ hmemB).1⟩ : Fin c01.length))
      · intro nd hnd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnd ⊢
        have hmemB : B.getD nd.val 0 ∈ B := by
          rw [h_getD_eq B nd.val hnd.1]; exact List.getElem_mem hnd.1
        exact (hComp01 ⟨khCycleIdxOfPt c01 (B.getD nd.val 0), (hC01_idx _ hmemB).1⟩
          nd hnd.1 (hC01_idx _ hmemB).2.1).trans hnd.2.2
      · intro nd₁ hnd₁ nd₂ hnd₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnd₁ hnd₂
        have hidx_eq : khCycleIdxOfPt c01 (B.getD nd₁.val 0) =
            khCycleIdxOfPt c01 (B.getD nd₂.val 0) := congrArg Fin.val heq
        have hm1 : B.getD nd₁.val 0 ∈ B := by
          rw [h_getD_eq B nd₁.val hnd₁.1]; exact List.getElem_mem hnd₁.1
        have hm2 : B.getD nd₂.val 0 ∈ B := by
          rw [h_getD_eq B nd₂.val hnd₂.1]; exact List.getElem_mem hnd₂.1
        have heqv := (hC01_eqv _ hm1 _ hm2).mp hidx_eq
        have hor := h_self_eqv B col M hBip0 hM _ _ heqv
        have hc1 : col (B.getD nd₁.val 0) = true := by
          have hc := hnd₁.2.1; unfold chdNodeCol at hc; simp only [hnd₁.1, ↓reduceIte] at hc; exact hc
        have hc2 : col (B.getD nd₂.val 0) = true := by
          have hc := hnd₂.2.1; unfold chdNodeCol at hc; simp only [hnd₂.1, ↓reduceIte] at hc; exact hc
        have hu_eq : B.getD nd₂.val 0 = B.getD nd₁.val 0 := by
          rcases hor with h_same | h_part
          · exact h_same
          · exfalso
            have hcp := (hPart_M _ hm1).2.2.2.1
            rw [← h_part, hc1, hc2] at hcp
            cases hcp
        rw [h_getD_eq B nd₂.val hnd₂.1, h_getD_eq B nd₁.val hnd₁.1] at hu_eq
        exact Fin.ext ((hB_nd.getElem_inj_iff).mp hu_eq).symm
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨hne, _, hmem_cyc⟩ := hC01_in j.val j.isLt
        obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨hwB, hwP, _⟩ := hmem_cyc w hw
        let u := if col w then w else khPartner M w
        have hu_cyc : u ∈ c01.getD j.val [] := by
          dsimp [u]; split_ifs; exact hw; exact hwP
        have huB : u ∈ B := (hmem_cyc u hu_cyc).1
        have hu_col : col u = true := by
          dsimp [u]
          cases hcw : col w
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [(hPart_M w hwB).2.2.2.1, hcw]; rfl
          · simp [hcw]
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp huB
        let nd : Fin (B.length + 4) := ⟨idx, by omega⟩
        have hnd_getD : B.getD nd.val 0 = u := by
          dsimp [nd]; rw [h_getD_eq B idx hidx_lt, hidx_eq]
        have hnd_in : nd ∈ Finset.univ.filter (fun nd : Fin (B.length + 4) =>
            nd.val < B.length ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = r) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hidx_lt, ?_, ?_⟩
          · unfold chdNodeCol; simp only [nd, hidx_lt, ↓reduceIte, h_getD_eq B idx hidx_lt, hidx_eq, hu_col]
          · have hcomp := hComp01 j nd hidx_lt (by rw [hnd_getD]; exact hu_cyc)
            exact hcomp.symm.trans hj
        refine ⟨nd, hnd_in, ?_⟩
        ext
        dsimp only
        rw [hnd_getD]
        exact ((hC01_idx u huB).2.2 j.val j.isLt |>.mp hu_cyc).symm

    have h_c01_zeros : ∀ r : Fin S.nComps,
        (Finset.univ.filter (fun j : Fin c01.length =>
          S.compOf (Sum.inl j) = r ∧ assign (Sum.inl j) ≠ S.pol (Sum.inl j))).card = 0 := by
      intro r
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      simp [assign, hPol, h_mask0]

    have h_comp_eval : ∀ r : Fin S.nComps,
        (∃ i₀ : Fin sm.loops.length,
          (∃ x ∈ sm.loops.getD i₀.val [], ∃ hx : x < B.length + 4, ptComp ⟨x, hx⟩ = r) ∧
          polarCompWeight S r assign = (if maskBits b0 i₀ = maskBits b1 i₀ then 1 else 0)) ∨
        (∃ k₀ : Fin cOut.length,
          (∃ a, ∃ ha : a ∈ bNew, a ∈ cOut.getD k₀.val [] ∧
            ptComp ⟨ndOfLbl a, (hNdLbl a ha).2.1⟩ = r) ∧
          polarCompWeight S r assign = (if maskBits outM k₀ = false then 1 else 0)) := by
      intro r
      obtain ⟨u₀, rfl⟩ := hSurj r
      by_cases h_is_loop : ∃ i < sm.loops.length, u₀.val ∈ sm.loops.getD i []
      · left
        obtain ⟨i, hi_lt, hu₀_in⟩ := h_is_loop
        let i₀ : Fin sm.loops.length := ⟨i, hi_lt⟩
        have h_not_open : ¬ ∃ lbl ∈ bNew, ∃ h : ndOfLbl lbl < B.length + 4,
            Relation.EqvGen R_sm u₀ ⟨ndOfLbl lbl, h⟩ :=
          (hLoopOrOpen u₀).mp ⟨i, hi_lt, hu₀_in⟩
        have h_L0_eq : Finset.univ.filter (fun i' : Fin sm.loops.length =>
            S.compOf (Sum.inr (Sum.inl i')) = ptComp u₀) = {i₀} := by
          ext i'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hcomp
            obtain ⟨hne', _, hmem', _⟩ := hLoopsSpec i'.val i'.isLt
            obtain ⟨x, hx_in⟩ := List.exists_mem_of_ne_nil _ hne'
            have hx_lt := (hmem' x hx_in).1
            have hc' := hCompL0 i' ⟨x, hx_lt⟩ hx_in
            have heqv : Relation.EqvGen R_sm u₀ ⟨x, hx_lt⟩ :=
              (hKer_sm u₀ ⟨x, hx_lt⟩).mp (hc'.symm.trans hcomp).symm
            have hx_in0 : x ∈ sm.loops.getD i [] :=
              (hLoopsEqv i hi_lt u₀ hu₀_in ⟨x, hx_lt⟩).mpr heqv
            exact Fin.ext (hLoopsDisj i' i'.isLt i hi_lt x hx_in hx_in0)
          · rintro rfl
            exact hCompL0 i₀ u₀ hu₀_in
        have h_L1_eq : Finset.univ.filter (fun j' : Fin sm.loops.length =>
            S.compOf (Sum.inr (Sum.inr (Sum.inl j'))) = ptComp u₀) = {i₀} := by
          ext j'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hcomp
            obtain ⟨hne', _, hmem', _⟩ := hLoopsSpec j'.val j'.isLt
            obtain ⟨x, hx_in⟩ := List.exists_mem_of_ne_nil _ hne'
            have hx_lt := (hmem' x hx_in).1
            have hc' := hCompL1 j' ⟨x, hx_lt⟩ hx_in
            have heqv : Relation.EqvGen R_sm u₀ ⟨x, hx_lt⟩ :=
              (hKer_sm u₀ ⟨x, hx_lt⟩).mp (hc'.symm.trans hcomp).symm
            have hx_in0 : x ∈ sm.loops.getD i [] :=
              (hLoopsEqv i hi_lt u₀ hu₀_in ⟨x, hx_lt⟩).mpr heqv
            exact Fin.ext (hLoopsDisj j' j'.isLt i hi_lt x hx_in hx_in0)
          · rintro rfl
            exact hCompL1 i₀ u₀ hu₀_in
        have h_Out_empty : Finset.univ.filter (fun k : Fin cOut.length =>
            S.compOf (Sum.inr (Sum.inr (Sum.inr k))) = ptComp u₀) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro k _ hcomp
          obtain ⟨hne_k, _, hmem_k⟩ := hCOut_in k.val k.isLt
          obtain ⟨lbl, hlbl_in⟩ := List.exists_mem_of_ne_nil _ hne_k
          have hlbl_B : lbl ∈ bNew := (hmem_k lbl hlbl_in).1
          obtain ⟨hlbl_op, hlbl_lt, _, _⟩ := hNdLbl lbl hlbl_B
          have hc_out := hCompOut k lbl ⟨ndOfLbl lbl, hlbl_lt⟩ hlbl_in hlbl_op
          have heqv := (hKer_sm u₀ ⟨ndOfLbl lbl, hlbl_lt⟩).mp (hc_out.symm.trans hcomp).symm
          exact h_not_open ⟨lbl, hlbl_B, hlbl_lt, heqv⟩
        have h_Opos_zero : (Finset.univ.filter (fun nd : Fin (B.length + 4) =>
            nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = ptComp u₀)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro nd _ ⟨hnd_op, _, hnd_eq⟩
          obtain ⟨lbl, hlbl_B, hlbl_nd⟩ := hOpenSurj nd.val hnd_op
          have hlbl_lt : ndOfLbl lbl < B.length + 4 := (hNdLbl lbl hlbl_B).2.1
          have h_fin_eq : (⟨ndOfLbl lbl, hlbl_lt⟩ : Fin (B.length + 4)) = nd := Fin.ext hlbl_nd
          have heqv := (hKer_sm u₀ ⟨ndOfLbl lbl, hlbl_lt⟩).mp (by rw [h_fin_eq]; exact hnd_eq.symm)
          exact h_not_open ⟨lbl, hlbl_B, hlbl_lt, heqv⟩
        have h_tot_bdry : (Finset.univ.filter (fun x => S.compOf x = ptComp u₀)).card =
            (Finset.univ.filter (fun nd : Fin (B.length + 4) =>
              nd.val < B.length ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = ptComp u₀)).card + 2 := by
          rw [h_card_sum_split, h_card_sum_split, h_card_sum_split,
              h_c01_card (ptComp u₀), h_L0_eq, h_L1_eq, h_Out_empty]
          simp
        have h_g0 : S.g (ptComp u₀) = 0 := by
          have hchi := hChi (ptComp u₀)
          unfold polarChiPunc at hchi
          rw [h_tot_bdry, h_Opos_zero] at hchi
          omega
        refine ⟨i₀, ⟨u₀.val, hu₀_in, u₀.isLt, rfl⟩, ?_⟩
        unfold polarCompWeight polarCompZeros
        rw [hD0 (ptComp u₀), h_g0, pow_zero]
        rw [h_card_sum_split, h_card_sum_split, h_card_sum_split, h_c01_zeros (ptComp u₀)]
        have hz_out : (Finset.univ.filter (fun k : Fin cOut.length =>
            S.compOf (Sum.inr (Sum.inr (Sum.inr k))) = ptComp u₀ ∧
            assign (Sum.inr (Sum.inr (Sum.inr k))) ≠ S.pol (Sum.inr (Sum.inr (Sum.inr k))))).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro k _ ⟨hk_c, _⟩
          have : k ∈ (∅ : Finset (Fin cOut.length)) := by
            rw [← h_Out_empty]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_c⟩
          exact Finset.notMem_empty k this
        have hz_L0 : (Finset.univ.filter (fun i' : Fin sm.loops.length =>
            S.compOf (Sum.inr (Sum.inl i')) = ptComp u₀ ∧
            assign (Sum.inr (Sum.inl i')) ≠ S.pol (Sum.inr (Sum.inl i')))).card =
            if maskBits b0 i₀ = false then 1 else 0 := by
          have hsub : Finset.univ.filter (fun i' : Fin sm.loops.length =>
              S.compOf (Sum.inr (Sum.inl i')) = ptComp u₀ ∧
              assign (Sum.inr (Sum.inl i')) ≠ S.pol (Sum.inr (Sum.inl i'))) =
              ({i₀} : Finset (Fin sm.loops.length)).filter (fun i' => maskBits b0 i' ≠ true) := by
            rw [← h_L0_eq]; ext i'; simp [assign, hPol]
          rw [hsub, Finset.filter_singleton]
          cases maskBits b0 i₀ <;> simp
        have hz_L1 : (Finset.univ.filter (fun j' : Fin sm.loops.length =>
            S.compOf (Sum.inr (Sum.inr (Sum.inl j'))) = ptComp u₀ ∧
            assign (Sum.inr (Sum.inr (Sum.inl j'))) ≠ S.pol (Sum.inr (Sum.inr (Sum.inl j'))))).card =
            if maskBits b1 i₀ = true then 1 else 0 := by
          have hsub : Finset.univ.filter (fun j' : Fin sm.loops.length =>
              S.compOf (Sum.inr (Sum.inr (Sum.inl j'))) = ptComp u₀ ∧
              assign (Sum.inr (Sum.inr (Sum.inl j'))) ≠ S.pol (Sum.inr (Sum.inr (Sum.inl j')))) =
              ({i₀} : Finset (Fin sm.loops.length)).filter (fun j' => maskBits b1 j' ≠ false) := by
            rw [← h_L1_eq]; ext j'; simp [assign, hPol]
          rw [hsub, Finset.filter_singleton]
          cases maskBits b1 i₀ <;> simp
        rw [hz_L0, hz_L1, hz_out]
        cases maskBits b0 i₀ <;> cases maskBits b1 i₀ <;> simp
      · right
        have h_ex_open : ∃ lbl ∈ bNew, ∃ h : ndOfLbl lbl < B.length + 4,
            Relation.EqvGen R_sm u₀ ⟨ndOfLbl lbl, h⟩ := by
          by_contra hno
          exact h_is_loop ((hLoopOrOpen u₀).mpr hno)
        obtain ⟨lbl₀, hlbl₀_B, hlbl₀_lt, heqv₀⟩ := h_ex_open
        let a_pos := if col' lbl₀ then lbl₀ else khPartner sm.mNew lbl₀
        have ha_pos_B : a_pos ∈ bNew := by
          dsimp [a_pos]; split_ifs; exact hlbl₀_B; exact (hPart_new lbl₀ hlbl₀_B).1
        have ha_pos_col : col' a_pos = true := by
          dsimp [a_pos]
          cases hc0 : col' lbl₀
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [(hPart_new lbl₀ hlbl₀_B).2.2.2.1, hc0]; rfl
          · simp [hc0]
        obtain ⟨ha_pos_op, ha_pos_lt, ha_pos_in, ha_pos_ndcol⟩ := hNdLbl a_pos ha_pos_B
        have heqv_apos : Relation.EqvGen R_sm u₀ ⟨ndOfLbl a_pos, ha_pos_lt⟩ := by
          apply Relation.EqvGen.trans u₀ ⟨ndOfLbl lbl₀, hlbl₀_lt⟩ ⟨ndOfLbl a_pos, ha_pos_lt⟩ heqv₀
          rw [hOpenEqv lbl₀ hlbl₀_B a_pos ha_pos_B hlbl₀_lt ha_pos_lt]
          dsimp [a_pos]; split_ifs with hc0
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hpt_apos : ptComp ⟨ndOfLbl a_pos, ha_pos_lt⟩ = ptComp u₀ :=
          ((hKer_sm u₀ ⟨ndOfLbl a_pos, ha_pos_lt⟩).mpr heqv_apos).symm
        let k₀ : Fin cOut.length := ⟨khCycleIdxOfPt cOut a_pos, (hCOut_idx a_pos ha_pos_B).1⟩
        have ha_pos_cyc : a_pos ∈ cOut.getD k₀.val [] := (hCOut_idx a_pos ha_pos_B).2.1

        have h_L0_empty : Finset.univ.filter (fun i' : Fin sm.loops.length =>
            S.compOf (Sum.inr (Sum.inl i')) = ptComp u₀) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i' _ hcomp
          obtain ⟨hne', _, hmem', _⟩ := hLoopsSpec i'.val i'.isLt
          obtain ⟨x, hx_in⟩ := List.exists_mem_of_ne_nil _ hne'
          have hx_lt := (hmem' x hx_in).1
          have hc' := hCompL0 i' ⟨x, hx_lt⟩ hx_in
          have heqv_x : Relation.EqvGen R_sm ⟨x, hx_lt⟩ u₀ :=
            (hKer_sm ⟨x, hx_lt⟩ u₀).mp (hc'.symm.trans hcomp)
          have hu₀_in : u₀.val ∈ sm.loops.getD i'.val [] :=
            (hLoopsEqv i'.val i'.isLt ⟨x, hx_lt⟩ hx_in u₀).mpr heqv_x
          exact h_is_loop ⟨i'.val, i'.isLt, hu₀_in⟩
        have h_L1_empty : Finset.univ.filter (fun j' : Fin sm.loops.length =>
            S.compOf (Sum.inr (Sum.inr (Sum.inl j'))) = ptComp u₀) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j' _ hcomp
          obtain ⟨hne', _, hmem', _⟩ := hLoopsSpec j'.val j'.isLt
          obtain ⟨x, hx_in⟩ := List.exists_mem_of_ne_nil _ hne'
          have hx_lt := (hmem' x hx_in).1
          have hc' := hCompL1 j' ⟨x, hx_lt⟩ hx_in
          have heqv_x : Relation.EqvGen R_sm ⟨x, hx_lt⟩ u₀ :=
            (hKer_sm ⟨x, hx_lt⟩ u₀).mp (hc'.symm.trans hcomp)
          have hu₀_in : u₀.val ∈ sm.loops.getD j'.val [] :=
            (hLoopsEqv j'.val j'.isLt ⟨x, hx_lt⟩ hx_in u₀).mpr heqv_x
          exact h_is_loop ⟨j'.val, j'.isLt, hu₀_in⟩
        have h_Out_eq : Finset.univ.filter (fun k : Fin cOut.length =>
            S.compOf (Sum.inr (Sum.inr (Sum.inr k))) = ptComp u₀) = {k₀} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hcomp
            obtain ⟨hne_k, _, hmem_k⟩ := hCOut_in k.val k.isLt
            obtain ⟨w, hw_in⟩ := List.exists_mem_of_ne_nil _ hne_k
            have hw_B : w ∈ bNew := (hmem_k w hw_in).1
            obtain ⟨hw_op, hw_lt, _, _⟩ := hNdLbl w hw_B
            have hc_w := hCompOut k w ⟨ndOfLbl w, hw_lt⟩ hw_in hw_op
            have heqv_w : Relation.EqvGen R_sm ⟨ndOfLbl a_pos, ha_pos_lt⟩ ⟨ndOfLbl w, hw_lt⟩ :=
              (hKer_sm _ _).mp (hpt_apos.trans (hc_w.symm.trans hcomp).symm)
            have hw_or := (hOpenEqv a_pos ha_pos_B w hw_B ha_pos_lt hw_lt).mp heqv_w
            have heqv_mNew : Relation.EqvGen
                (fun u v => khPartner sm.mNew u = v ∨ khPartner sm.mNew u = v) a_pos w := by
              rcases hw_or with rfl | rfl
              · exact Relation.EqvGen.refl a_pos
              · exact Relation.EqvGen.rel a_pos _ (Or.inl rfl)
            have hidx_eq : khCycleIdxOfPt cOut a_pos = khCycleIdxOfPt cOut w :=
              (hCOut_eqv a_pos ha_pos_B w hw_B).mpr heqv_mNew
            have hk_eq : k.val = khCycleIdxOfPt cOut w :=
              (hCOut_idx w hw_B).2.2 k.val k.isLt |>.mp hw_in
            exact Fin.ext (hk_eq.trans hidx_eq.symm)
          · rintro rfl
            exact (hCompOut k₀ a_pos ⟨ndOfLbl a_pos, ha_pos_lt⟩ ha_pos_cyc ha_pos_op).trans hpt_apos
        have h_Opos_one : (Finset.univ.filter (fun nd : Fin (B.length + 4) =>
            nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = ptComp u₀)).card = 1 := by
          have h_sing : Finset.univ.filter (fun nd : Fin (B.length + 4) =>
              nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = ptComp u₀) =
              {⟨ndOfLbl a_pos, ha_pos_lt⟩} := by
            ext nd
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨hnd_op, hnd_col, hnd_pt⟩
              obtain ⟨w, hw_B, hw_nd⟩ := hOpenSurj nd.val hnd_op
              obtain ⟨_, hw_lt, _, hw_col⟩ := hNdLbl w hw_B
              have hfin : (⟨ndOfLbl w, hw_lt⟩ : Fin (B.length + 4)) = nd := Fin.ext hw_nd
              have heqv_w : Relation.EqvGen R_sm ⟨ndOfLbl a_pos, ha_pos_lt⟩ ⟨ndOfLbl w, hw_lt⟩ :=
                (hKer_sm _ _).mp (hpt_apos.trans (by rw [hfin]; exact hnd_pt.symm))
              have hw_or := (hOpenEqv a_pos ha_pos_B w hw_B ha_pos_lt hw_lt).mp heqv_w
              have hw_c : col' w = true := hw_col.trans (by rw [hw_nd]; exact hnd_col)
              have hw_eq : w = a_pos := by
                rcases hw_or with rfl | rfl
                · rfl
                · exfalso
                  have hcp := (hPart_new a_pos ha_pos_B).2.2.2.1
                  rw [ha_pos_col, hw_c] at hcp; cases hcp
              subst hw_eq
              exact hfin.symm
            · rintro rfl
              exact ⟨ha_pos_in, ha_pos_ndcol.symm.trans ha_pos_col, hpt_apos⟩
          rw [h_sing, Finset.card_singleton]
        have h_tot_bdry : (Finset.univ.filter (fun x => S.compOf x = ptComp u₀)).card =
            (Finset.univ.filter (fun nd : Fin (B.length + 4) =>
              nd.val < B.length ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = ptComp u₀)).card + 1 := by
          rw [h_card_sum_split, h_card_sum_split, h_card_sum_split,
              h_c01_card (ptComp u₀), h_L0_empty, h_L1_empty, h_Out_eq]
          simp
        have h_g0 : S.g (ptComp u₀) = 0 := by
          have hchi := hChi (ptComp u₀)
          unfold polarChiPunc at hchi
          rw [h_tot_bdry, h_Opos_one] at hchi
          omega
        refine ⟨k₀, ⟨a_pos, ha_pos_B, ha_pos_cyc, hpt_apos⟩, ?_⟩
        unfold polarCompWeight polarCompZeros
        rw [hD0 (ptComp u₀), h_g0, pow_zero]
        rw [h_card_sum_split, h_card_sum_split, h_card_sum_split, h_c01_zeros (ptComp u₀)]
        have hz_L0 : (Finset.univ.filter (fun i' : Fin sm.loops.length =>
            S.compOf (Sum.inr (Sum.inl i')) = ptComp u₀ ∧
            assign (Sum.inr (Sum.inl i')) ≠ S.pol (Sum.inr (Sum.inl i')))).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i' _ ⟨hc, _⟩
          have : i' ∈ (∅ : Finset (Fin sm.loops.length)) := by
            rw [← h_L0_empty]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i', hc⟩
          exact Finset.notMem_empty i' this
        have hz_L1 : (Finset.univ.filter (fun j' : Fin sm.loops.length =>
            S.compOf (Sum.inr (Sum.inr (Sum.inl j'))) = ptComp u₀ ∧
            assign (Sum.inr (Sum.inr (Sum.inl j'))) ≠ S.pol (Sum.inr (Sum.inr (Sum.inl j'))))).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j' _ ⟨hc, _⟩
          have : j' ∈ (∅ : Finset (Fin sm.loops.length)) := by
            rw [← h_L1_empty]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j', hc⟩
          exact Finset.notMem_empty j' this
        have hz_out : (Finset.univ.filter (fun k : Fin cOut.length =>
            S.compOf (Sum.inr (Sum.inr (Sum.inr k))) = ptComp u₀ ∧
            assign (Sum.inr (Sum.inr (Sum.inr k))) ≠ S.pol (Sum.inr (Sum.inr (Sum.inr k))))).card =
            if maskBits outM k₀ = false then 1 else 0 := by
          have hsub : Finset.univ.filter (fun k : Fin cOut.length =>
              S.compOf (Sum.inr (Sum.inr (Sum.inr k))) = ptComp u₀ ∧
              assign (Sum.inr (Sum.inr (Sum.inr k))) ≠ S.pol (Sum.inr (Sum.inr (Sum.inr k)))) =
              ({k₀} : Finset (Fin cOut.length)).filter (fun k => maskBits outM k ≠ true) := by
            rw [← h_Out_eq]; ext k; simp [assign, hPol]
          rw [hsub, Finset.filter_singleton]
          cases maskBits outM k₀ <;> simp
        rw [hz_L0, hz_L1, hz_out]
        cases maskBits outM k₀ <;> simp

    unfold evalPolarSurface
    by_cases hb_eq : b0 = b1
    · subst hb_eq
      by_cases hout0 : outM = 0
      · subst hout0
        simp only [↓reduceIte, cobIdQ]
        apply Finset.prod_eq_one
        intro r _
        rcases h_comp_eval r with ⟨i₀, _, hw⟩ | ⟨k₀, _, hw⟩
        · rw [hw]; simp
        · rw [hw, h_mask0]; simp
      · simp only [↓reduceIte, cobIdQ, hout0]
        obtain ⟨eOut, heOut⟩ := hPS_mask cOut.length
        have h_fn_ne : maskBits (k := cOut.length) outM ≠ maskBits (k := cOut.length) 0 := by
          intro hfn
          have hsub_eq : (⟨outM, h_out⟩ : { bits : ℕ // bits < 1 <<< cOut.length }) = ⟨0, hOut_pos⟩ := by
            apply eOut.injective
            rw [heOut, heOut]
            exact hfn
          exact hout0 (congrArg Subtype.val hsub_eq)
        have h_ex_k : ∃ k₀ : Fin cOut.length, maskBits outM k₀ = true := by
          by_contra hall
          apply h_fn_ne
          ext k
          rw [h_mask0]
          cases hmk : maskBits outM k
          · rfl
          · exfalso; exact hall ⟨k, hmk⟩
        obtain ⟨k₀, hk₀_true⟩ := h_ex_k
        obtain ⟨hne_k, _, hmem_k⟩ := hCOut_in k₀.val k₀.isLt
        obtain ⟨lbl, hlbl_in⟩ := List.exists_mem_of_ne_nil _ hne_k
        have hlbl_B : lbl ∈ bNew := (hmem_k lbl hlbl_in).1
        obtain ⟨hlbl_op, hlbl_lt, _, _⟩ := hNdLbl lbl hlbl_B
        let r₀ := ptComp ⟨ndOfLbl lbl, hlbl_lt⟩
        apply Finset.prod_eq_zero (Finset.mem_univ r₀)
        rcases h_comp_eval r₀ with ⟨i₀, ⟨x, hx_in, hx_lt, hx_pt⟩, _⟩ |
            ⟨k', ⟨a, ha_B, ha_cyc, ha_pt⟩, hw⟩
        · exfalso
          have heqv_xl : Relation.EqvGen R_sm ⟨x, hx_lt⟩ ⟨ndOfLbl lbl, hlbl_lt⟩ :=
            (hKer_sm _ _).mp hx_pt
          exact ((hLoopOrOpen ⟨x, hx_lt⟩).mp ⟨i₀.val, i₀.isLt, hx_in⟩)
            ⟨lbl, hlbl_B, hlbl_lt, heqv_xl⟩
        · rw [hw]
          have heqv_al : Relation.EqvGen R_sm ⟨ndOfLbl a, (hNdLbl a ha_B).2.1⟩ ⟨ndOfLbl lbl, hlbl_lt⟩ :=
            (hKer_sm _ _).mp ha_pt
          have hor_al := (hOpenEqv a ha_B lbl hlbl_B _ hlbl_lt).mp heqv_al
          have heqv_m : Relation.EqvGen
              (fun u v => khPartner sm.mNew u = v ∨ khPartner sm.mNew u = v) a lbl := by
            rcases hor_al with rfl | rfl
            · exact Relation.EqvGen.refl _
            · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
          have hidx_eq : khCycleIdxOfPt cOut a = khCycleIdxOfPt cOut lbl :=
            (hCOut_eqv a ha_B lbl hlbl_B).mpr heqv_m
          have hk'_eq : k'.val = khCycleIdxOfPt cOut a :=
            (hCOut_idx a ha_B).2.2 k'.val k'.isLt |>.mp ha_cyc
          have hk₀_eq : k₀.val = khCycleIdxOfPt cOut lbl :=
            (hCOut_idx lbl hlbl_B).2.2 k₀.val k₀.isLt |>.mp hlbl_in
          have hk_same : k' = k₀ := Fin.ext (hk'_eq.trans (hidx_eq.trans hk₀_eq.symm))
          rw [hk_same, hk₀_true]
          simp
    · simp only [hb_eq, ↓reduceIte]
      obtain ⟨eL, heL⟩ := hPS_mask sm.loops.length
      have h_fn_ne : maskBits (k := sm.loops.length) b0 ≠ maskBits (k := sm.loops.length) b1 := by
        intro hfn
        have hsub_eq : (⟨b0, hb0⟩ : { bits : ℕ // bits < 1 <<< sm.loops.length }) = ⟨b1, hb1⟩ := by
          apply eL.injective
          rw [heL, heL]
          exact hfn
        exact hb_eq (congrArg Subtype.val hsub_eq)
      have h_ex_i : ∃ i₀ : Fin sm.loops.length, maskBits b0 i₀ ≠ maskBits b1 i₀ := by
        by_contra hall
        exact h_fn_ne (funext fun i => Classical.not_not.mp fun hne => hall ⟨i, hne⟩)
      obtain ⟨i₀, hi₀_ne⟩ := h_ex_i
      obtain ⟨hne_i, _, hmem_i, _⟩ := hLoopsSpec i₀.val i₀.isLt
      obtain ⟨x, hx_in⟩ := List.exists_mem_of_ne_nil _ hne_i
      have hx_lt := (hmem_i x hx_in).1
      let r₀ := ptComp ⟨x, hx_lt⟩
      apply Finset.prod_eq_zero (Finset.mem_univ r₀)
      rcases h_comp_eval r₀ with ⟨i', ⟨y, hy_in, hy_lt, hy_pt⟩, hw⟩ |
          ⟨k', ⟨a, ha_B, _, ha_pt⟩, _⟩
      · rw [hw]
        have heqv_yx : Relation.EqvGen R_sm ⟨y, hy_lt⟩ ⟨x, hx_lt⟩ :=
          (hKer_sm _ _).mp hy_pt
        have hx_in' : x ∈ sm.loops.getD i'.val [] :=
          (hLoopsEqv i'.val i'.isLt ⟨y, hy_lt⟩ hy_in ⟨x, hx_lt⟩).mpr heqv_yx
        have hi_same : i' = i₀ := Fin.ext (hLoopsDisj i'.val i'.isLt i₀.val i₀.isLt x hx_in' hx_in)
        rw [hi_same]
        simp [hi₀_ne]
      · exfalso
        have heqv_xa : Relation.EqvGen R_sm ⟨x, hx_lt⟩ ⟨ndOfLbl a, (hNdLbl a ha_B).2.1⟩ :=
          (hKer_sm _ _).mp ha_pt.symm
        exact ((hLoopOrOpen ⟨x, hx_lt⟩).mp ⟨i₀.val, i₀.isLt, hx_in⟩)
          ⟨a, ha_B, (hNdLbl a ha_B).2.1, heqv_xa⟩


theorem bipartite_dotted_cobordism_algebra : TrieAndFracSpec → UfForestSpec → BipartiteCobordismSpec :=
by
  intro hTF hUF
  have hMG : MatchingGenusSpec := jacques_perm_genus_and_matching_cycles
  have hPS : PolarSurfaceSpec := polar_surface_neck_gluing_and_degree hTF
  obtain ⟨hCP, hClosed⟩ := compose_and_closed_pair_cobordism_laws hTF hUF hMG hPS
  have hHoriz : CrossingHorizDeloopSpec :=
    crossing_smooth_and_horiz_deloop_laws hTF hUF hMG hPS hCP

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
                intro h
                subst h
                simp at hbeq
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

  have h_strict_eq : ∀ (l₁ l₂ : List ℕ),
      List.Pairwise (· < ·) l₁ → List.Pairwise (· < ·) l₂ →
      (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ _ _ hmem
        cases l₂ with
        | nil => rfl
        | cons b bs =>
            cases (hmem b).mpr List.mem_cons_self
    | cons a as ih =>
        intro l₂ hpw1 hpw2 hmem
        cases l₂ with
        | nil =>
            cases (hmem a).mp List.mem_cons_self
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

  have h_subFrontier_spec : ∀ crs : PlanarDiagram,
      List.Pairwise (· < ·) (subFrontier crs) ∧
      ∀ a : ℕ, (a ∈ subFrontier crs ↔ (diagramAllArcsFlat crs).count a = 1) := by
    intro crs
    unfold subFrontier
    have h_dd := h_dedup_spec (sortNatList (diagramAllArcsFlat crs))
      (h_sort_sorted (diagramAllArcsFlat crs))
    refine ⟨h_dd.1.filter _, fun a => ?_⟩
    rw [List.mem_filter, h_dd.2, (h_sort_perm (diagramAllArcsFlat crs)).mem_iff]
    constructor
    · rintro ⟨_, hbeq⟩
      exact Nat.eq_of_beq_eq_true hbeq
    · intro hcnt
      refine ⟨List.count_pos_iff.mp (by omega), ?_⟩
      rw [hcnt]
      rfl

  have h_count_arcs : ∀ (crs : PlanarDiagram) (cs : List Bool),
      cs.length = crs.length →
      ∀ a : ℕ, (diagramAllArcsFlat crs).count a =
        (khColoredPortArcs crs cs true).count a + (khColoredPortArcs crs cs false).count a := by
    intro crs
    induction crs with
    | nil =>
        intro cs _ a
        simp [diagramAllArcsFlat, khColoredPortArcs]
    | cons c ds ih =>
        intro cs hlen a
        cases cs with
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

  have h_len_ports : ∀ (crs : PlanarDiagram) (cs : List Bool),
      cs.length = crs.length →
      (khColoredPortArcs crs cs true).length = (khColoredPortArcs crs cs false).length := by
    intro crs
    induction crs with
    | nil =>
        intro cs _
        simp [khColoredPortArcs]
    | cons c ds ih =>
        intro cs hlen
        cases cs with
        | nil => simp at hlen
        | cons s ss =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have ih_l := ih ss hlen
            cases s
            · change ([c.2.1, c.2.2.2.1] ++ khColoredPortArcs ds ss true).length =
                ([c.1, c.2.2.1] ++ khColoredPortArcs ds ss false).length
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega
            · change ([c.1, c.2.2.1] ++ khColoredPortArcs ds ss true).length =
                ([c.2.1, c.2.2.2.1] ++ khColoredPortArcs ds ss false).length
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega

  have h_match_eq : ∀ M0 M1 : KhMatching, khMatchingEq M0 M1 = true ↔ M0 = M1 := by
    intro M0
    induction M0 with
    | nil =>
        intro M1
        cases M1 with
        | nil => simp [khMatchingEq]
        | cons b bs => simp [khMatchingEq]
    | cons a as ih =>
        intro M1
        cases M1 with
        | nil =>
            rcases a with ⟨a1, a2⟩
            simp [khMatchingEq]
        | cons b bs =>
            rcases a with ⟨a1, a2⟩
            rcases b with ⟨b1, b2⟩
            simp only [khMatchingEq, Bool.and_eq_true, Nat.beq_eq, ih bs,
              List.cons.injEq, Prod.mk.injEq, and_assoc]

  have h_sub_bip : ∀ (crs : PlanarDiagram) (cs : List Bool),
      IsSubCheckerboard crs cs → IsBipartiteFrontier (subFrontier crs) (subFrontierCol crs cs) := by
    intro crs cs ⟨hlen, hnd_t, hnd_f⟩
    let B := subFrontier crs
    let col := subFrontierCol crs cs
    let Lt := khColoredPortArcs crs cs true
    let Lf := khColoredPortArcs crs cs false
    have hB_pw : List.Pairwise (· < ·) B := (h_subFrontier_spec crs).1
    have hB_nd : B.Nodup := hB_pw.nodup
    refine ⟨hB_pw, ?_⟩
    have hnd_bt : (B.filter col).Nodup := hB_nd.filter _
    have hnd_bf : (B.filter (fun x => !col x)).Nodup := hB_nd.filter _
    rw [← List.toFinset_card_of_nodup hnd_bt, ← List.toFinset_card_of_nodup hnd_bf]
    have h_card_eq : Lt.toFinset.card = Lf.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd_t, List.toFinset_card_of_nodup hnd_f]
      exact h_len_ports crs cs hlen
    have h_set_t : (B.filter col).toFinset = Lt.toFinset \ Lf.toFinset := by
      ext a
      dsimp only [B, col, Lt, Lf]
      rw [List.mem_toFinset, List.mem_filter, Finset.mem_sdiff, List.mem_toFinset,
          List.mem_toFinset, (h_subFrontier_spec crs).2, h_count_arcs crs cs hlen a]
      unfold subFrontierCol
      rw [List.contains_iff_mem, hnd_t.count, hnd_f.count]
      by_cases hat : a ∈ khColoredPortArcs crs cs true <;>
        by_cases haf : a ∈ khColoredPortArcs crs cs false <;>
        simp [hat, haf]
    have h_set_f : (B.filter (fun x => !col x)).toFinset = Lf.toFinset \ Lt.toFinset := by
      ext a
      dsimp only [B, col, Lt, Lf]
      rw [List.mem_toFinset, List.mem_filter, Finset.mem_sdiff, List.mem_toFinset,
          List.mem_toFinset, (h_subFrontier_spec crs).2, h_count_arcs crs cs hlen a]
      unfold subFrontierCol
      rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, List.contains_iff_mem, hnd_t.count, hnd_f.count]
      by_cases hat : a ∈ khColoredPortArcs crs cs true <;>
        by_cases haf : a ∈ khColoredPortArcs crs cs false <;>
        simp [hat, haf]
    rw [h_set_t, h_set_f]
    have h1 := Finset.card_sdiff_add_card_inter Lt.toFinset Lf.toFinset
    have h2 := Finset.card_sdiff_add_card_inter Lf.toFinset Lt.toFinset
    rw [Finset.inter_comm Lf.toFinset Lt.toFinset] at h2
    omega

  have h_filter_beq_count : ∀ (xs : List ℕ) (a : ℕ),
      (xs.filter (Nat.beq a)).length = xs.count a := by
    intro xs a
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.filter_cons, List.count_cons]
        cases h1 : Nat.beq a x <;> cases h2 : (x == a)
        · simp [ih]
        · exfalso
          have heq : x = a := beq_iff_eq.mp h2
          subst heq
          simp at h1
        · exfalso
          have heq : a = x := Nat.eq_of_beq_eq_true h1
          subst heq
          simp at h2
        · simp [ih]

  refine ⟨h_match_eq, h_sub_bip, ?_, ?_⟩
  · intro B col hBip
    obtain ⟨_, _, _, _, _, h_cyc_self, h_cycs⟩ := hMG.2 B col hBip
    refine ⟨?_, h_cyc_self, ?_, hClosed B col hBip⟩
    · intro M0 M1 hM0 hM1
      obtain ⟨h_sym, h_le, _⟩ := h_cycs M0 M1 hM0 hM1
      exact ⟨h_sym, h_le⟩
    · intro M q hM m hm
      unfold cobIdQ at hm
      split_ifs at hm with hm0
      · subst hm0
        have h_cyc := h_cyc_self M hM
        have h_pos : 0 < 1 <<< (khCyclesOfMatchings M M).length := by
          rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.two_pow_pos _
        refine ⟨h_pos, ?_⟩
        change 2 * (0 : ℤ) = _
        rw [h_cyc]
        omega
      · exact absurd rfl hm
  · intro crs cs c s hSub1
    obtain ⟨hlen1, hnd_t1, hnd_f1⟩ := hSub1
    have hnd_t1_orig := hnd_t1
    have hnd_f1_orig := hnd_f1
    have hlen0 : cs.length = crs.length := by
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen1
      exact hlen1
    have h_split_ports : ∀ colB : Bool,
        khColoredPortArcs (crs ++ [c]) (cs ++ [s]) colB =
          khColoredPortArcs crs cs colB ++ khColoredPortArcs [c] [s] colB := by
      intro colB
      unfold khColoredPortArcs
      rw [List.zip_append hlen0.symm, List.flatMap_append]
    rw [h_split_ports true] at hnd_t1
    rw [h_split_ports false] at hnd_f1
    have hSub0 : IsSubCheckerboard crs cs :=
      ⟨hlen0, (List.nodup_append.mp hnd_t1).1, (List.nodup_append.mp hnd_f1).1⟩
    have hBip0 : IsBipartiteFrontier (subFrontier crs) (subFrontierCol crs cs) :=
      h_sub_bip crs cs hSub0
    have hBip1 : IsBipartiteFrontier (subFrontier (crs ++ [c])) (subFrontierCol (crs ++ [c]) (cs ++ [s])) :=
      h_sub_bip (crs ++ [c]) (cs ++ [s]) ⟨hlen1, hnd_t1_orig, hnd_f1_orig⟩
    let B := subFrontier crs
    let cArcs := [c.1, c.2.1, c.2.2.1, c.2.2.2.1]
    let allArcs := sortNatList (B ++ cArcs)
    have h_allArcs_eq :
        (khDedupSortedNat allArcs).filter (fun a =>
          Nat.beq ((allArcs.filter (Nat.beq a)).length) 1) = subFrontier (crs ++ [c]) := by
      have h_dd_all := h_dedup_spec allArcs (h_sort_sorted (B ++ cArcs))
      apply h_strict_eq _ _ (h_dd_all.1.filter _) (h_subFrontier_spec (crs ++ [c])).1
      intro a
      rw [List.mem_filter, h_dd_all.2, (h_sort_perm (B ++ cArcs)).mem_iff,
          (h_subFrontier_spec (crs ++ [c])).2]
      have h_cnt_all : (allArcs.filter (Nat.beq a)).length = B.count a + cArcs.count a := by
        rw [h_filter_beq_count, (h_sort_perm (B ++ cArcs)).count_eq, List.count_append]
      have hB_nd : B.Nodup := (h_subFrontier_spec crs).1.nodup
      have hB_cnt : B.count a = if (diagramAllArcsFlat crs).count a = 1 then 1 else 0 := by
        rw [hB_nd.count]
        by_cases h1 : (diagramAllArcsFlat crs).count a = 1
        · have haB : a ∈ B := (h_subFrontier_spec crs).2 a |>.mpr h1
          simp [h1, haB]
        · have haB : a ∉ B := fun h => h1 ((h_subFrontier_spec crs).2 a |>.mp h)
          simp [h1, haB]
      have h_flat_app : diagramAllArcsFlat (crs ++ [c]) = diagramAllArcsFlat crs ++ cArcs := by
        simp [diagramAllArcsFlat, cArcs]
      have h_le2 : (diagramAllArcsFlat (crs ++ [c])).count a ≤ 2 := by
        rw [h_count_arcs (crs ++ [c]) (cs ++ [s]) hlen1 a]
        have h1 : (khColoredPortArcs (crs ++ [c]) (cs ++ [s]) true).count a ≤ 1 := by
          rw [hnd_t1_orig.count]
          split_ifs <;> omega
        have h2 : (khColoredPortArcs (crs ++ [c]) (cs ++ [s]) false).count a ≤ 1 := by
          rw [hnd_f1_orig.count]
          split_ifs <;> omega
        omega
      rw [h_flat_app, List.count_append] at h_le2 ⊢
      constructor
      · rintro ⟨_, hbeq⟩
        have h_eq1 : (allArcs.filter (Nat.beq a)).length = 1 := Nat.eq_of_beq_eq_true hbeq
        rw [h_cnt_all, hB_cnt] at h_eq1
        split_ifs at h_eq1 <;> omega
      · intro h_sum1
        have h_eq1 : (allArcs.filter (Nat.beq a)).length = 1 := by
          rw [h_cnt_all, hB_cnt]
          split_ifs <;> omega
        refine ⟨List.count_pos_iff.mp ?_, ?_⟩
        · rw [List.count_append, hB_cnt]
          split_ifs <;> omega
        · rw [h_eq1]
          rfl
    exact ⟨hSub0, h_allArcs_eq,
      hHoriz crs cs c s ⟨hlen1, hnd_t1_orig, hnd_f1_orig⟩ hSub0 hBip0 hBip1 h_allArcs_eq⟩

