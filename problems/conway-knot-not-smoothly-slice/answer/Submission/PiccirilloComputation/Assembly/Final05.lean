import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem exact_of_submat_mod3Lazy (L : KhLazyThreeTerm) (E : KhClosedThreeTerm)
    (pivInWords pivOutWords : List ℕ)
    (hMatch : KhLazyMatches L E)
    (hOk : khCheckExactSubmatLazy L pivInWords pivOutWords = true) :
    KhThreeTermExact E :=
by
  
  
  
  have h_nib : ∀ b : ℕ, b < 16 → khEvalNibbleFast b = b := by
    intro b hb
    interval_cases b <;> rfl
  have h_ble16_false : ∀ n : ℕ, Nat.ble 16 n = false → n < 16 := by
    intro n h
    have hne : ¬ (Nat.ble 16 n = true) := by rw [h]; decide
    rw [Nat.ble_eq] at hne
    omega
  have h_land15 : ∀ n : ℕ, Nat.land n 15 < 16 := by
    intro n
    change n &&& (2 ^ 4 - 1) < 16
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt n (by decide)
  have h_nibble_recon : ∀ n : ℕ,
      Nat.lor (Nat.shiftLeft (Nat.shiftRight n 4) 4) (Nat.land n 15) = n := by
    intro n
    apply Nat.eq_of_testBit_eq
    intro k
    change (((n >>> 4) <<< 4) ||| (n &&& 15)).testBit k = n.testBit k
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and]
    by_cases hk : 4 ≤ k
    · have hk_ge : decide (k ≥ 4) = true := decide_eq_true hk
      have h15 : (15 : ℕ).testBit k = false := by
        apply Nat.testBit_lt_two_pow
        calc 15 < 2 ^ 4 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      have h4k : 4 + (k - 4) = k := by omega
      rw [hk_ge, Bool.true_and, Nat.testBit_shiftRight, h4k, h15, Bool.and_false, Bool.or_false]
    · have hk_nge : decide (k ≥ 4) = false := decide_eq_false hk
      have h15 : (15 : ℕ).testBit k = true := by
        have hk_lt : k < 4 := by omega
        interval_cases k <;> decide
      rw [hk_nge, Bool.false_and, Bool.false_or, h15, Bool.and_true]
  have h_hex : ∀ (fuel n : ℕ), khEvalNatHexFast fuel n = some n := by
    intro fuel
    induction fuel with
    | zero => intro n; rfl
    | succ fuel ih =>
        intro n
        unfold khEvalNatHexFast
        cases h16 : Nat.ble 16 n
        · dsimp only
          rw [h_nib n (h_ble16_false n h16)]
        · dsimp only
          rw [ih (Nat.shiftRight n 4), h_nib (Nat.land n 15) (h_land15 n)]
          dsimp only
          rw [h_nibble_recon n]
  have h_rNat_eq : ∀ n : ℕ, khReifyNat n = some n := by
    intro n
    unfold khReifyNat
    cases h16 : Nat.ble 16 n
    · dsimp only; rw [h_nib n (h_ble16_false n h16)]
    · exact h_hex 8 n
  have h_pingNat : ∀ n : ℕ, khPingBigNat n = some n := by
    intro n
    unfold khPingBigNat
    have h0 : Nat.ble 0 n = true := Nat.ble_eq.mpr (Nat.zero_le n)
    rw [h0]
  have h_reifyPairPing : ∀ p : ℕ × ℕ,
      khReifyPair khPingBigNat khPingBigNat p = some p := by
    rintro ⟨a, b⟩
    simp [khReifyPair, h_pingNat]
  have h_foldGo_id : ∀ {α β : Type} (rf : α → Option α),
      (∀ x : α, rf x = some x) →
      ∀ (f : α → β → α) (xs : List β) (acc : α),
        khFoldlOptGo rf f acc xs = xs.foldl f acc := by
    intro α β rf hrf f xs
    induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
        intro acc
        unfold khFoldlOptGo
        rw [hrf (f acc x)]
        exact ih (f acc x)
  have h_foldlOpt_id : ∀ {α β : Type} (rf : α → Option α),
      (∀ x : α, rf x = some x) →
      ∀ (f : α → β → α) (init : α) (xs : List β),
        khFoldlOpt rf f init xs = xs.foldl f init := by
    intro α β rf hrf f init xs
    cases xs with
    | nil =>
        unfold khFoldlOpt
        rw [hrf init]
        rfl
    | cons x xs =>
        unfold khFoldlOpt
        rw [hrf init]
        exact h_foldGo_id rf hrf f (x :: xs) init
  have h_forceOpt_id : ∀ {α : Type} (rf : α → Option α),
      (∀ x : α, rf x = some x) →
      ∀ x : α, khForceOpt rf x = some x := by
    intro α rf hrf x
    unfold khForceOpt
    rw [hrf x]

  have h_rangeAux : ∀ (k lo : ℕ) (acc : List ℕ),
      khRangeOffsetAux k (lo + k) acc = (List.range k).map (lo + ·) ++ acc := by
    intro k
    induction k with
    | zero => intro lo acc; simp [khRangeOffsetAux]
    | succ k ih =>
        intro lo acc
        have hsub : Nat.sub (lo + (k + 1)) 1 = lo + k := by
          change (lo + (k + 1)) - 1 = lo + k; omega
        dsimp only [khRangeOffsetAux]
        rw [hsub, h_rNat_eq (lo + k)]
        dsimp only
        rw [ih lo ((lo + k) :: acc), List.range_succ, List.map_append, List.map_singleton,
            List.append_assoc, List.singleton_append]
  have h_rangeOffset : ∀ lo len : ℕ,
      khRangeOffset lo len = (List.range len).map (lo + ·) := by
    intro lo len
    unfold khRangeOffset
    change khRangeOffsetAux len (lo + len) [] = _
    rw [h_rangeAux len lo [], List.append_nil]
  have h_rangeOffset_zero : ∀ len : ℕ, khRangeOffset 0 len = List.range len := by
    intro len
    rw [h_rangeOffset 0 len]
    simp

  have h_spine : ∀ xs : List ℕ, khForceListNatSpine xs = some xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a as ih => simp [khForceListNatSpine, ih]
  have h_insFast_perm : ∀ (x : ℕ) (ys : List ℕ),
      (khInsertSortedNatFast x ys).Perm (x :: ys) := by
    intro x ys
    induction ys with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
        unfold khInsertSortedNatFast
        cases Nat.ble x y
        · exact (ih.cons y).trans (List.Perm.swap x y ys)
        · exact List.Perm.refl _
  have h_sortFastGo_perm : ∀ (xs acc : List ℕ),
      (sortNatListFastGo xs acc).Perm (xs ++ acc) := by
    intro xs
    induction xs with
    | nil => intro acc; exact List.Perm.refl _
    | cons y ys ih =>
        intro acc
        dsimp only [sortNatListFastGo]
        rw [h_spine]
        dsimp only
        have p1 := ih (khInsertSortedNatFast y acc)
        have p2 := (h_insFast_perm y acc).append_left ys
        exact (p1.trans p2).trans List.perm_middle
  have h_sortFast_perm : ∀ xs : List ℕ, (sortNatListFast xs).Perm xs := by
    intro xs
    unfold sortNatListFast
    simpa using h_sortFastGo_perm xs []
  have h_strictInc_aux : ∀ (bnd : ℕ) (zs : List ℕ),
      khIsStrictIncBelow bnd zs = true →
      (∀ z ∈ zs, z < bnd) ∧ List.Pairwise (· < ·) zs := by
    intro bnd zs
    induction zs with
    | nil =>
        intro _
        exact ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩
    | cons i tail ih =>
        cases tail with
        | nil =>
            intro h
            unfold khIsStrictIncBelow at h
            have hi : i + 1 ≤ bnd := Nat.ble_eq.mp h
            refine ⟨?_, List.Pairwise.cons (fun _ hmem => nomatch hmem) List.Pairwise.nil⟩
            intro z hz
            simp only [List.mem_singleton] at hz
            omega
        | cons j rest =>
            intro h
            unfold khIsStrictIncBelow at h
            have ⟨hij_b, hrest⟩ := (Bool.and_eq_true _ _).mp h
            have hij : i < j := by
              have hle : i + 1 ≤ j := Nat.ble_eq.mp hij_b
              omega
            obtain ⟨hbnd_rest, hpw_rest⟩ := ih hrest
            have hj_lt : j < bnd := hbnd_rest j List.mem_cons_self
            refine ⟨?_, List.Pairwise.cons ?_ hpw_rest⟩
            · intro z hz
              rcases List.mem_cons.mp hz with rfl | hmem
              · omega
              · exact hbnd_rest z hmem
            · intro z hz
              rcases List.mem_cons.mp hz with rfl | hmem
              · exact hij
              · exact lt_trans hij ((List.pairwise_cons.mp hpw_rest).1 z hmem)
  have h_strictInc_sort : ∀ (bnd : ℕ) (xs : List ℕ),
      khIsStrictIncBelow bnd (sortNatListFast xs) = true →
      (∀ x ∈ xs, x < bnd) ∧ xs.Nodup := by
    intro bnd xs h
    obtain ⟨hbnd, hpw⟩ := h_strictInc_aux bnd (sortNatListFast xs) h
    have hp := h_sortFast_perm xs
    have hnodup_s : (sortNatListFast xs).Nodup :=
      List.nodup_iff_pairwise_ne.mpr (hpw.imp ne_of_lt)
    exact ⟨fun x hx => hbnd x (hp.mem_iff.mpr hx), hp.nodup_iff.mp hnodup_s⟩

  
  have h_reifyVec16 : ∀ {α : Type} (v : KhVec16 α), khReifyVec16 v = some v := by
    intro α v; cases v; rfl
  have h_vec16Const : ∀ {α : Type} (d : α) (j : ℕ), khVec16Get (khVec16Const d) j = d := by
    intro α d j
    dsimp only [khVec16Get, khVec16Const]
    repeat' split
    all_goals rfl
  have h_vec256Const : ∀ {α : Type} (d : α) (j : ℕ), khVec256Get (khVec256Const d) j = d := by
    intro α d j
    unfold khVec256Get khVec256Const
    rw [h_reifyVec16]
    dsimp only
    rw [h_vec16Const, h_vec16Const]
  have h_vec4096Const : ∀ {α : Type} (d : α) (j : ℕ), khVec4096Get (khVec4096Const d) j = d := by
    intro α d j
    unfold khVec4096Get khVec4096Const
    rw [h_reifyVec16]
    dsimp only
    rw [h_vec16Const, h_vec256Const]
  have h_vec65536Const : ∀ {α : Type} (d : α) (j : ℕ), khVec65536Get (khVec65536Const d) j = d := by
    intro α d j
    unfold khVec65536Get khVec65536Const
    rw [h_reifyVec16]
    dsimp only
    rw [h_vec16Const, h_vec4096Const]

  have h_vec16Mod : ∀ {α : Type} (f : α → Option α) (v v' : KhVec16 α) (i : ℕ),
      i < 16 → khVec16ModifyOpt f v i = some v' →
      ∃ y : α, f (khVec16Get v i) = some y ∧
        ∀ j : ℕ, j < 16 → khVec16Get v' j = if j = i then y else khVec16Get v j := by
    intro α f v v' i hi hmod
    rcases v with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
    interval_cases i <;>
    ( dsimp only [khVec16ModifyOpt, khVec16Get] at hmod ⊢
      revert hmod
      cases hf : f _ with
      | none => intro h; cases h
      | some y =>
          intro h
          injection h with hv'
          subst hv'
          refine ⟨y, rfl, fun j hj => ?_⟩
          interval_cases j <;> rfl )
  have h_vec16Set : ∀ {α : Type} (rf : α → Option α),
      (∀ a : α, rf a = some a) →
      ∀ (v v' : KhVec16 α) (i : ℕ) (x : α),
        i < 16 → khVec16SetOpt rf v i x = some v' →
        ∀ j : ℕ, j < 16 → khVec16Get v' j = if j = i then x else khVec16Get v j := by
    intro α rf hrf v v' i x hi hset j hj
    obtain ⟨y, hy, hget⟩ := h_vec16Mod (fun _ => khForceOpt rf x) v v' i hi hset
    rw [h_forceOpt_id rf hrf x] at hy
    injection hy with hyx
    subst hyx
    exact hget j hj
  have h_vec256Set : ∀ {α : Type} (rf : α → Option α),
      (∀ a : α, rf a = some a) →
      ∀ (v v' : KhVec256 α) (i : ℕ) (x : α),
        i < 256 → khVec256SetOpt rf v i x = some v' →
        ∀ j : ℕ, j < 256 → khVec256Get v' j = if j = i then x else khVec256Get v j := by
    intro α rf hrf v v' i x hi hset j hj
    have hi_hi : Nat.shiftRight i 4 < 16 := by
      change i >>> 4 < 16; rw [Nat.shiftRight_eq_div_pow]; omega
    have hi_lo : Nat.land i 15 < 16 := h_land15 i
    have hj_hi : Nat.shiftRight j 4 < 16 := by
      change j >>> 4 < 16; rw [Nat.shiftRight_eq_div_pow]; omega
    have hj_lo : Nat.land j 15 < 16 := h_land15 j
    obtain ⟨sub', hsub, houter⟩ :=
      h_vec16Mod (fun sub => khVec16SetOpt rf sub (Nat.land i 15) x) v v' (Nat.shiftRight i 4) hi_hi hset
    have hinner := h_vec16Set rf hrf _ sub' (Nat.land i 15) x hi_lo hsub (Nat.land j 15) hj_lo
    unfold khVec256Get
    rw [houter (Nat.shiftRight j 4) hj_hi]
    have h_decomp : ∀ u : ℕ, Nat.shiftRight u 4 = u / 16 ∧ Nat.land u 15 = u % 16 := by
      intro u
      refine ⟨by change u >>> 4 = u / 16; rw [Nat.shiftRight_eq_div_pow], ?_⟩
      change u &&& (2 ^ 4 - 1) = u % 16
      rw [Nat.and_two_pow_sub_one_eq_mod]
    obtain ⟨dih, dil⟩ := h_decomp i
    obtain ⟨djh, djl⟩ := h_decomp j
    by_cases hq : Nat.shiftRight j 4 = Nat.shiftRight i 4
    · simp only [hq, ↓reduceIte]
      rw [hinner]
      split_ifs <;> first | rfl | omega
    · have hji : j ≠ i := by omega
      simp only [hq, hji, ↓reduceIte]
  have h_vec4096Set : ∀ {α : Type} (rf : α → Option α),
      (∀ a : α, rf a = some a) →
      ∀ (v v' : KhVec4096 α) (i : ℕ) (x : α),
        i < 4096 → khVec4096SetOpt rf v i x = some v' →
        ∀ j : ℕ, j < 4096 → khVec4096Get v' j = if j = i then x else khVec4096Get v j := by
    intro α rf hrf v v' i x hi hset j hj
    have h_decomp : ∀ u : ℕ, Nat.shiftRight u 8 = u / 256 ∧ Nat.land u 255 = u % 256 := by
      intro u
      refine ⟨by change u >>> 8 = u / 256; rw [Nat.shiftRight_eq_div_pow], ?_⟩
      change u &&& (2 ^ 8 - 1) = u % 256
      rw [Nat.and_two_pow_sub_one_eq_mod]
    obtain ⟨dih, dil⟩ := h_decomp i
    obtain ⟨djh, djl⟩ := h_decomp j
    have hi_hi : Nat.shiftRight i 8 < 16 := by omega
    have hi_lo : Nat.land i 255 < 256 := by omega
    have hj_hi : Nat.shiftRight j 8 < 16 := by omega
    have hj_lo : Nat.land j 255 < 256 := by omega
    obtain ⟨sub', hsub, houter⟩ :=
      h_vec16Mod (fun sub => khVec256SetOpt rf sub (Nat.land i 255) x) v v' (Nat.shiftRight i 8) hi_hi hset
    have hinner := h_vec256Set rf hrf _ sub' (Nat.land i 255) x hi_lo hsub (Nat.land j 255) hj_lo
    unfold khVec4096Get
    rw [houter (Nat.shiftRight j 8) hj_hi]
    by_cases hq : Nat.shiftRight j 8 = Nat.shiftRight i 8
    · simp only [hq, ↓reduceIte]
      rw [hinner]
      split_ifs <;> first | rfl | omega
    · have hji : j ≠ i := by omega
      simp only [hq, hji, ↓reduceIte]
  have h_vec65536Set : ∀ {α : Type} (rf : α → Option α),
      (∀ a : α, rf a = some a) →
      ∀ (v v' : KhVec65536 α) (i : ℕ) (x : α),
        i < 65536 → khVec65536SetOpt rf v i x = some v' →
        ∀ j : ℕ, j < 65536 → khVec65536Get v' j = if j = i then x else khVec65536Get v j := by
    intro α rf hrf v v' i x hi hset j hj
    have h_decomp : ∀ u : ℕ, Nat.shiftRight u 12 = u / 4096 ∧ Nat.land u 4095 = u % 4096 := by
      intro u
      refine ⟨by change u >>> 12 = u / 4096; rw [Nat.shiftRight_eq_div_pow], ?_⟩
      change u &&& (2 ^ 12 - 1) = u % 4096
      rw [Nat.and_two_pow_sub_one_eq_mod]
    obtain ⟨dih, dil⟩ := h_decomp i
    obtain ⟨djh, djl⟩ := h_decomp j
    have hi_hi : Nat.shiftRight i 12 < 16 := by omega
    have hi_lo : Nat.land i 4095 < 4096 := by omega
    have hj_hi : Nat.shiftRight j 12 < 16 := by omega
    have hj_lo : Nat.land j 4095 < 4096 := by omega
    obtain ⟨sub', hsub, houter⟩ :=
      h_vec16Mod (fun sub => khVec4096SetOpt rf sub (Nat.land i 4095) x) v v' (Nat.shiftRight i 12) hi_hi hset
    have hinner := h_vec4096Set rf hrf _ sub' (Nat.land i 4095) x hi_lo hsub (Nat.land j 4095) hj_lo
    unfold khVec65536Get
    rw [houter (Nat.shiftRight j 12) hj_hi]
    by_cases hq : Nat.shiftRight j 12 = Nat.shiftRight i 12
    · simp only [hq, ↓reduceIte]
      rw [hinner]
      split_ifs <;> first | rfl | omega
    · have hji : j ≠ i := by omega
      simp only [hq, hji, ↓reduceIte]

  
  have h_int_neg : ∀ z : ℤ, Int.neg z = -z := fun _ => rfl
  have h_scaleFrac_rat : ∀ kf : KhFrac,
      (kf.2.2 = 1 ∨ kf.2.2 = 2) →
      khFracToRat kf = (1 / 2 : ℚ) * Int.cast (khScaleFracInt kf) := by
    rintro ⟨pos, cn, cd⟩ hcd
    rcases hcd with rfl | rfl <;> cases pos <;>
    ( dsimp only [khFracToRat, khScaleFracInt]
      simp only [Nat.mul_eq, h_int_neg, Int.ofNat_eq_natCast]
      push_cast
      ring )

  let rowScaledEntry (row : List (ℕ × KhFrac)) (i : ℕ) : ℤ :=
    match row.find? (fun p => Nat.beq p.1 i) with
    | some (_, kf) => khScaleFracInt kf
    | none => 0

  have h_rowScaled_not_mem : ∀ (row : List (ℕ × KhFrac)) (i : ℕ),
      i ∉ row.map Prod.fst → rowScaledEntry row i = 0 := by
    intro row i hnot
    dsimp only [rowScaledEntry]
    cases hf : row.find? (fun p => Nat.beq p.1 i) with
    | none => rfl
    | some pk =>
        have hmem := List.mem_of_find?_eq_some hf
        have hbeq := List.find?_some hf
        have heq : pk.1 = i := Nat.beq_eq.mp hbeq
        exact absurd (heq ▸ List.mem_map_of_mem hmem) hnot

  have h_rowScaled_cons : ∀ (i0 : ℕ) (kf0 : KhFrac) (es : List (ℕ × KhFrac)) (i : ℕ),
      rowScaledEntry ((i0, kf0) :: es) i =
        if i = i0 then khScaleFracInt kf0 else rowScaledEntry es i := by
    intro i0 kf0 es i
    dsimp only [rowScaledEntry, List.find?_cons]
    by_cases hi : i = i0
    · subst hi
      simp only [Nat.beq_refl, ↓reduceIte]
    · cases hbeq : Nat.beq i0 i with
      | false => simp only [hi, ↓reduceIte]
      | true => exact absurd (Nat.beq_eq.mp hbeq).symm hi

  have h_rowEval_eq : ∀ (nSrc : ℕ) (row : List (ℕ × KhFrac)) (x : Fin nSrc → ℚ),
      (row.map Prod.fst).Nodup →
      (∀ p ∈ row, p.1 < nSrc) →
      (∀ p ∈ row, p.2.2.2 = 1 ∨ p.2.2.2 = 2) →
      (row.map (fun (i, c) => if h : i < nSrc then khFracToRat c * x ⟨i, h⟩ else 0)).sum =
        (1 / 2 : ℚ) * ∑ i : Fin nSrc, Int.cast (rowScaledEntry row i.val) * x i := by
    intro nSrc row x
    induction row with
    | nil =>
        intro _ _ _
        simp [rowScaledEntry]
    | cons hd es ih =>
        rcases hd with ⟨i0, kf0⟩
        intro hnodup hlt hden
        rw [List.map_cons, List.nodup_cons] at hnodup
        obtain ⟨hi0_not, hnodup_es⟩ := hnodup
        have hi0_lt : i0 < nSrc := hlt (i0, kf0) List.mem_cons_self
        have hkf0_den : kf0.2.2 = 1 ∨ kf0.2.2 = 2 := hden (i0, kf0) List.mem_cons_self
        have hes_lt : ∀ p ∈ es, p.1 < nSrc := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
        have hes_den : ∀ p ∈ es, p.2.2.2 = 1 ∨ p.2.2.2 = 2 :=
          fun p hp => hden p (List.mem_cons_of_mem _ hp)
        simp only [List.map_cons, List.sum_cons, hi0_lt, ↓reduceDIte]
        rw [ih hnodup_es hes_lt hes_den, h_scaleFrac_rat kf0 hkf0_den]
        have hi0_zero : rowScaledEntry es i0 = 0 := h_rowScaled_not_mem es i0 hi0_not
        have h_sum_split :
            (∑ i : Fin nSrc, Int.cast (rowScaledEntry ((i0, kf0) :: es) i.val) * x i) =
              Int.cast (khScaleFracInt kf0) * x ⟨i0, hi0_lt⟩ +
                ∑ i : Fin nSrc, Int.cast (rowScaledEntry es i.val) * x i := by
          have h_term : ∀ i : Fin nSrc,
              Int.cast (rowScaledEntry ((i0, kf0) :: es) i.val) * x i =
                (if i = ⟨i0, hi0_lt⟩ then Int.cast (khScaleFracInt kf0) * x ⟨i0, hi0_lt⟩ else 0) +
                  Int.cast (rowScaledEntry es i.val) * x i := by
            intro i
            rw [h_rowScaled_cons]
            by_cases hval : i.val = i0
            · have hieq : i = ⟨i0, hi0_lt⟩ := Fin.ext hval
              subst hieq
              simp [hi0_zero]
            · have hine : i ≠ ⟨i0, hi0_lt⟩ := fun he => hval (congrArg Fin.val he)
              simp [hval, hine]
          simp_rw [h_term]
          let idx0 : Fin nSrc := ⟨i0, hi0_lt⟩
          change (∑ i : Fin nSrc, ((if i = idx0 then Int.cast (khScaleFracInt kf0) * x idx0 else 0) +
              Int.cast (rowScaledEntry es i.val) * x i)) = _
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ idx0]
          simp [idx0]
        rw [h_sum_split]
        ring

  
  
  
  have h_mod3_to_rat_finrank : ∀ (nSrc nDst r : ℕ)
      (T : (Fin nSrc → ℚ) →ₗ[ℚ] (Fin nDst → ℚ))
      (rIdx : Fin r → Fin nDst) (cIdx : Fin r → Fin nSrc)
      (M : Fin r → Fin r → ℤ),
      (∀ (i : Fin r) (u : Fin r → ℚ),
        T (fun k => ∑ j : Fin r, if k = cIdx j then u j else 0) (rIdx i) =
          (1 / 2 : ℚ) * ∑ j : Fin r, (M i j : ℚ) * u j) →
      LinearIndependent (ZMod 3) (fun i j : Fin r => (M i j : ZMod 3)) →
      r ≤ Module.finrank ℚ (LinearMap.range T) := by
    intro nSrc nDst r T rIdx cIdx M hFactor hIndepMod3
    have h_int_indep : ∀ (n : ℕ) (a : Fin r → ℤ),
        (∑ i : Fin r, (a i).natAbs) = n →
        (∀ j : Fin r, ∑ i : Fin r, a i * M i j = 0) →
        ∀ i : Fin r, a i = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
          intro a hn hsum
          have hmod3 : ∑ i : Fin r, (a i : ZMod 3) • (fun j : Fin r => (M i j : ZMod 3)) = 0 := by
            ext j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            have hcast : ((∑ i : Fin r, a i * M i j : ℤ) : ZMod 3) = 0 := by
              rw [hsum j]; rfl
            push_cast at hcast
            exact hcast
          have ha_mod3 : ∀ i : Fin r, (a i : ZMod 3) = 0 :=
            Fintype.linearIndependent_iff.mp hIndepMod3 (fun i => (a i : ZMod 3)) hmod3
          have hdvd : ∀ i : Fin r, ∃ b : ℤ, a i = 3 * b := by
            intro i
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a i) 3).mp (ha_mod3 i)
          let b : Fin r → ℤ := fun i => Classical.choose (hdvd i)
          have hb : ∀ i : Fin r, a i = 3 * b i := fun i => Classical.choose_spec (hdvd i)
          by_cases hn0 : n = 0
          · intro i
            have hsum0 : ∑ k : Fin r, (a k).natAbs = 0 := hn.trans hn0
            have hi0 : (a i).natAbs = 0 :=
              Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
            exact Int.natAbs_eq_zero.mp hi0
          · have hn_eq : n = 3 * ∑ i : Fin r, (b i).natAbs := by
              rw [← hn, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [hb i, Int.natAbs_mul]
              rfl
            have hnb_lt : (∑ i : Fin r, (b i).natAbs) < n := by omega
            have hb_sum : ∀ j : Fin r, ∑ i : Fin r, b i * M i j = 0 := by
              intro j
              have h3 : 3 * (∑ i : Fin r, b i * M i j) = 0 := by
                rw [Finset.mul_sum]
                have heq : (∑ i : Fin r, 3 * (b i * M i j)) = ∑ i : Fin r, a i * M i j := by
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  rw [hb i]; ring
                rw [heq, hsum j]
              omega
            have hb0 := ih (∑ i : Fin r, (b i).natAbs) hnb_lt b rfl hb_sum
            intro i
            rw [hb i, hb0 i, mul_zero]

    let M_rat : Matrix (Fin r) (Fin r) ℚ := fun i j => (1 / 2 : ℚ) * (M i j : ℚ)
    have h_rat_indep : LinearIndependent ℚ M_rat.row := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg_col : ∀ j : Fin r, ∑ i : Fin r, g i * (M i j : ℚ) = 0 := by
        intro j
        have hj := congr_fun hg j
        dsimp only [Matrix.row, M_rat] at hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        have h2 : (2 : ℚ) * ∑ i : Fin r, g i * (1 / 2 * (M i j : ℚ)) = 0 := by
          rw [hj, mul_zero]
        rw [Finset.mul_sum] at h2
        convert h2 using 1
        refine Finset.sum_congr rfl (fun i _ => by ring)
      let D : ℕ := ∏ k : Fin r, (g k).den
      have hD_pos : 0 < D := Finset.prod_pos (fun k _ => Rat.den_pos (g k))
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
      let a : Fin r → ℤ := fun i => (g i).num * ↑(∏ k ∈ Finset.univ.erase i, (g k).den)
      have ha_eq : ∀ i : Fin r, (a i : ℚ) = g i * (D : ℚ) := by
        intro i
        have hD_split : D = (g i).den * ∏ k ∈ Finset.univ.erase i, (g k).den :=
          (Finset.mul_prod_erase Finset.univ (fun k => (g k).den) (Finset.mem_univ i)).symm
        dsimp only [a]
        push_cast
        rw [hD_split]
        push_cast
        rw [← mul_assoc, Rat.mul_den_eq_num]
      have ha_sum : ∀ j : Fin r, ∑ i : Fin r, a i * M i j = 0 := by
        intro j
        apply Int.cast_injective (α := ℚ)
        push_cast
        have hrew : (∑ i : Fin r, (a i : ℚ) * (M i j : ℚ)) =
            (D : ℚ) * ∑ i : Fin r, g i * (M i j : ℚ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [ha_eq i]; ring
        rw [hrew, hg_col j, mul_zero]
      have ha0 := h_int_indep (∑ i : Fin r, (a i).natAbs) a rfl ha_sum
      intro i
      have hgiD : g i * (D : ℚ) = 0 := by
        rw [← ha_eq i, ha0 i]; rfl
      exact (mul_eq_zero.mp hgiD).resolve_right hD_ne

    have h_rank_M : Module.finrank ℚ (LinearMap.range (Matrix.toLin' M_rat)) = r := by
      have hr1 : M_rat.rank = Fintype.card (Fin r) := h_rat_indep.rank_matrix
      rw [Fintype.card_fin] at hr1
      rw [Matrix.range_toLin', ← Matrix.rank_eq_finrank_span_cols, hr1]

    let iota_col : (Fin r → ℚ) →ₗ[ℚ] (Fin nSrc → ℚ) :=
      { toFun := fun u k => ∑ j : Fin r, if k = cIdx j then u j else 0
        map_add' := fun u v => by
          ext k
          simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          split_ifs <;> ring
        map_smul' := fun q u => by
          ext k
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          split_ifs <;> ring }
    let pi_row : (Fin nDst → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
      { toFun := fun w i => w (rIdx i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }

    have h_comp_eq : pi_row.comp (T.comp iota_col) = Matrix.toLin' M_rat := by
      apply LinearMap.ext
      intro u
      ext i
      change T (fun k => ∑ j : Fin r, if k = cIdx j then u j else 0) (rIdx i) = (Matrix.toLin' M_rat u) i
      rw [hFactor i u, Matrix.toLin'_apply]
      dsimp only [Matrix.mulVec, dotProduct, M_rat]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)

    have h_range_sub :
        LinearMap.range (Matrix.toLin' M_rat) ≤ Submodule.map pi_row (LinearMap.range T) := by
      rintro w ⟨u, rfl⟩
      rw [← h_comp_eq]
      exact ⟨T (iota_col u), ⟨iota_col u, rfl⟩, rfl⟩

    calc
      r = Module.finrank ℚ (LinearMap.range (Matrix.toLin' M_rat)) := h_rank_M.symm
      _ ≤ Module.finrank ℚ (Submodule.map pi_row (LinearMap.range T)) :=
            Submodule.finrank_mono h_range_sub
      _ ≤ Module.finrank ℚ (LinearMap.range T) :=
            Submodule.finrank_map_le pi_row (LinearMap.range T)

  
  
  
  have h_lor_shift_add : ∀ (a b m : ℕ), a < 2 ^ m →
      Nat.lor a (Nat.shiftLeft b m) = a + b * 2 ^ m := by
    intro a b m ha
    apply Nat.eq_of_testBit_eq
    intro r
    change (a ||| (b <<< m)).testBit r = (a + b * 2 ^ m).testBit r
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hr : r < m
    · have hnge : decide (r ≥ m) = false := decide_eq_false (by omega)
      rw [hnge, Bool.false_and, Bool.or_false]
      have hmod_tb := Nat.testBit_mod_two_pow (a + b * 2 ^ m) m r
      rw [decide_eq_true hr, Bool.true_and, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt ha] at hmod_tb
      exact hmod_tb
    · have hge : m ≤ r := by omega
      have hdge : decide (r ≥ m) = true := decide_eq_true hge
      have ha_tb : a.testBit r = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge))
      rw [ha_tb, Bool.false_or, hdge, Bool.true_and]
      have hdiv : (a + b * 2 ^ m) >>> m = b := by
        rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos m),
            Nat.div_eq_of_lt ha, zero_add]
      have hshr := @Nat.testBit_shiftRight m (r - m) (a + b * 2 ^ m)
      have hmr : m + (r - m) = r := by omega
      rw [hdiv, hmr] at hshr
      exact hshr

  have h_d2_zero : ∀ (z32 : ℕ) (inVec : KhVec65536 ℕ),
      L.n0 = E.n0 → L.n1 = E.n1 → L.n2 = E.n2 →
      (∀ js : List ℕ, (∀ j ∈ js, j < E.n1) →
        L.evalInRows js = js.map (fun j => (khTrieGet E.dInByTgt j).getD [])) →
      (∀ ks : List ℕ, (∀ k ∈ ks, k < E.n2) →
        L.evalOutRows ks = ks.map (fun k => (khTrieGet E.dOutByTgt k).getD [])) →
      khPackInRowsSimd32 L.n0 L.n1 (L.evalInRows (khRangeOffset 0 L.n1)) = some (z32, inVec) →
      (List.range (Nat.div (Nat.add L.n2 4999) 5000)).all (fun s =>
        let lo := Nat.mul s 5000
        let len := min 5000 (Nat.sub L.n2 lo)
        khCheckD2SimdSlice L.n1 z32 inVec (L.evalOutRows (khRangeOffset lo len))) = true →
      ∀ y : Fin E.n0 → ℚ,
        khEvalTrieMat E.n1 E.n2 E.dOutByTgt (khEvalTrieMat E.n0 E.n1 E.dInByTgt y) = 0 := by
    intro z32 inVec hn0 hn1 hn2 hEvalIn hEvalOut hPack hSlices y
    let B : ℤ := 4294967296
    let Z0 : ℤ := 1073741824
    let Phi (k : ℕ) (S : ℕ → ℤ) : ℤ :=
      ∑ i ∈ Finset.range k, (Z0 + S i) * B ^ i

    have hB_pos : ∀ i : ℕ, (0 : ℤ) < B ^ i := fun i => pow_pos (by decide : (0 : ℤ) < B) i
    have hB_nonneg : ∀ i : ℕ, (0 : ℤ) ≤ B ^ i := fun i => le_of_lt (hB_pos i)
    have h_pow32 : ∀ i : ℕ, ((2 ^ (32 * i) : ℕ) : ℤ) = B ^ i := by
      intro i
      push_cast
      rw [pow_mul]
      rfl

    have h_Phi_nonneg : ∀ (k : ℕ) (S : ℕ → ℤ),
        (∀ i < k, 0 ≤ Z0 + S i) → 0 ≤ Phi k S := by
      intro k S hpos
      exact Finset.sum_nonneg (fun i hi =>
        mul_nonneg (hpos i (Finset.mem_range.mp hi)) (hB_nonneg i))

    have h_Phi_ge_term : ∀ (k i0 : ℕ) (S : ℕ → ℤ),
        i0 < k → (∀ i < k, 0 ≤ Z0 + S i) →
        (Z0 + S i0) * B ^ i0 ≤ Phi k S := by
      intro k i0 S hi0 hpos
      dsimp only [Phi]
      rw [← Finset.add_sum_erase (Finset.range k) _ (Finset.mem_range.mpr hi0)]
      have hrest : 0 ≤ ∑ x ∈ (Finset.range k).erase i0, (Z0 + S x) * B ^ x := by
        refine Finset.sum_nonneg (fun x hx => ?_)
        have hxk : x < k := Finset.mem_range.mp (Finset.mem_of_mem_erase hx)
        exact mul_nonneg (hpos x hxk) (hB_nonneg x)
      linarith

    have h_zeroRow32 : ∀ k : ℕ,
        let zk := (List.range k).foldl (fun acc i =>
          Nat.lor acc (Nat.shiftLeft 1073741824 (Nat.shiftLeft i 5))) 0
        zk < 2 ^ (32 * k) ∧ (zk : ℤ) = Phi k (fun _ => 0) := by
      intro k
      induction k with
      | zero => simp [Phi]
      | succ k ih =>
          obtain ⟨hzk_lt, hzk_eq⟩ := ih
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hsh : Nat.shiftLeft k 5 = 32 * k := by
            change k <<< 5 = 32 * k; rw [Nat.shiftLeft_eq]; omega
          rw [hsh, h_lor_shift_add _ 1073741824 (32 * k) hzk_lt]
          refine ⟨?_, ?_⟩
          · have hpow_succ : 2 ^ (32 * (k + 1)) = 4294967296 * 2 ^ (32 * k) := by
              have he : 32 * (k + 1) = 32 + 32 * k := by omega
              rw [he, pow_add]; rfl
            omega
          · push_cast
            have hp32 : (2 : ℤ) ^ (32 * k) = B ^ k := by rw [pow_mul]; rfl
            rw [hzk_eq, hp32]
            dsimp only [Phi, Z0]
            rw [Finset.sum_range_succ]
            ring

    have h_z32_val : ∀ k : ℕ, (khZeroRow32 k : ℤ) = Phi k (fun _ => 0) := by
      intro k
      unfold khZeroRow32
      rw [h_foldlOpt_id khPingBigNat h_pingNat]
      exact (h_zeroRow32 k).2

    
    unfold khPackInRowsSimd32 at hPack
    revert hPack
    cases h_pack_bds : (Nat.ble L.n0 16384 && Nat.ble L.n1 65536 &&
        Nat.beq (L.evalInRows (khRangeOffset 0 L.n1)).length L.n1) with
    | false => intro h; cases h
    | true =>
        dsimp only
        simp only [Bool.and_eq_true] at h_pack_bds
        rcases h_pack_bds with ⟨⟨hb_n0, hb_n1⟩, hb_inlen⟩
        have h_n0_le : E.n0 ≤ 16384 := hn0 ▸ Nat.ble_eq.mp hb_n0
        have h_n1_le : E.n1 ≤ 65536 := hn1 ▸ Nat.ble_eq.mp hb_n1
        intro hPack
        generalize khVec65536Const (khZeroRow32 L.n0) = vInitSimd at hPack
        cases h_pl : khPackInRowsSimd32.packLoop L.n0 (khZeroRow32 L.n0) 0
            (L.evalInRows (khRangeOffset 0 L.n1)) vInitSimd with
        | none => rw [h_pl] at hPack; cases hPack
        | some inVec' =>
            rw [h_pl] at hPack
            dsimp only at hPack
            injection hPack with hp_eq
            have hz32 : z32 = khZeroRow32 L.n0 := (congrArg Prod.fst hp_eq).symm
            have hinVec : inVec' = inVec := congrArg Prod.snd hp_eq
            subst z32 inVec'

            
            let extendRow (v : ℕ → ℤ) (es : List (ℕ × KhFrac)) (i : ℕ) : ℤ :=
              match es.find? (fun p => Nat.beq p.1 i) with
              | some (_, kf) => khScaleFracInt kf
              | none => v i

            have h_entryLoop : ∀ (es : List (ℕ × KhFrac)) (w wOut : ℕ) (v : ℕ → ℤ),
                (es.map Prod.fst).Nodup →
                (∀ p ∈ es, p.1 < L.n0) →
                (∀ i < L.n0, |v i| ≤ 255) →
                (∀ p ∈ es, v p.1 = 0) →
                (w : ℤ) = Phi L.n0 v →
                khPackInRowsSimd32.packLoop.entryLoop es w = some wOut →
                (∀ p ∈ es, (p.2.2.2 = 1 ∨ p.2.2.2 = 2) ∧ |khScaleFracInt p.2| ≤ 255) ∧
                (wOut : ℤ) = Phi L.n0 (extendRow v es) := by
              intro es
              induction es with
              | nil =>
                  intro w wOut v _ _ _ _ hw hloop
                  dsimp only [khPackInRowsSimd32.packLoop.entryLoop] at hloop
                  rw [h_pingNat w] at hloop
                  injection hloop with hwo
                  subst hwo
                  exact ⟨(fun _ hp => nomatch hp), hw⟩
              | cons hd rest ih =>
                  rcases hd with ⟨i0, pos, cn, cd⟩
                  intro w wOut v hnod hlt hv_bd hv_zero hw hloop
                  rw [List.map_cons, List.nodup_cons] at hnod
                  obtain ⟨hi0_not, hnod_rest⟩ := hnod
                  have hi0_lt : i0 < L.n0 := hlt (i0, pos, cn, cd) List.mem_cons_self
                  have hvi0 : v i0 = 0 := hv_zero (i0, pos, cn, cd) List.mem_cons_self
                  dsimp only [khPackInRowsSimd32.packLoop.entryLoop] at hloop
                  cases hok_f : (!Nat.beq cn 0 && (Nat.beq cd 1 || Nat.beq cd 2)) with
                  | false => rw [hok_f] at hloop; cases hloop
                  | true =>
                      rw [hok_f] at hloop
                      dsimp only at hloop
                      have hcd_cases : cd = 1 ∨ cd = 2 := by
                        have hcd_or := ((Bool.and_eq_true _ _).mp hok_f).2
                        rcases (Bool.or_eq_true _ _).mp hcd_or with h1 | h2
                        · exact Or.inl (Nat.beq_eq.mp h1)
                        · exact Or.inr (Nat.beq_eq.mp h2)
                      let mag : ℕ := if Nat.beq cd 1 then Nat.mul 2 cn else cn
                      let w' : ℕ :=
                        if pos then Nat.add w (Nat.shiftLeft mag (Nat.shiftLeft i0 5))
                        else Nat.sub w (Nat.shiftLeft mag (Nat.shiftLeft i0 5))
                      have hmag_step : Nat.ble mag 255 = true ∧
                          khPackInRowsSimd32.packLoop.entryLoop rest w' = some wOut := by
                        have h11 : Nat.beq 1 1 = true := rfl
                        have h21 : Nat.beq 2 1 = false := rfl
                        rcases hcd_cases with rfl | rfl <;> cases pos
                        all_goals
                          simp only [mag, w', h11, h21, ↓reduceIte, Bool.false_eq_true] at hloop ⊢
                          cases hb : Nat.ble _ 255
                          · rw [hb] at hloop; cases hloop
                          · rw [hb, h_pingNat] at hloop; exact ⟨rfl, hloop⟩
                      obtain ⟨hmag_b, hloop'⟩ := hmag_step
                      have hmag_le : mag ≤ 255 := Nat.ble_eq.mp hmag_b
                      let c0 : ℤ := khScaleFracInt (pos, cn, cd)
                      have hc0_eq : c0 = if pos then (mag : ℤ) else -(mag : ℤ) := by
                        rcases hcd_cases with rfl | rfl <;> cases pos <;> rfl
                      have hc0_abs : |c0| ≤ 255 := by
                        rw [hc0_eq]
                        have hnn : (0 : ℤ) ≤ (mag : ℤ) := Nat.cast_nonneg mag
                        cases pos
                        · simp only [Bool.false_eq_true, ↓reduceIte, abs_neg]
                          rw [abs_of_nonneg hnn]
                          exact_mod_cast hmag_le
                        · simp only [↓reduceIte]
                          rw [abs_of_nonneg hnn]
                          exact_mod_cast hmag_le
                      let v1 : ℕ → ℤ := fun i => if i = i0 then c0 else v i
                      have hv1_bd : ∀ i < L.n0, |v1 i| ≤ 255 := by
                        intro i hi
                        dsimp only [v1]
                        split_ifs
                        · exact hc0_abs
                        · exact hv_bd i hi
                      have hv1_zero : ∀ p ∈ rest, v1 p.1 = 0 := by
                        intro p hp
                        dsimp only at hi0_not
                        have hp_ne : p.1 ≠ i0 := fun he => hi0_not (he ▸ List.mem_map_of_mem hp)
                        simp [v1, hp_ne, hv_zero p (List.mem_cons_of_mem _ hp)]
                      have hsh_val : ((Nat.shiftLeft mag (Nat.shiftLeft i0 5) : ℕ) : ℤ) =
                          (mag : ℤ) * B ^ i0 := by
                        have hs1 : Nat.shiftLeft i0 5 = 32 * i0 := by
                          change i0 <<< 5 = 32 * i0; rw [Nat.shiftLeft_eq]; omega
                        change ((mag <<< (Nat.shiftLeft i0 5) : ℕ) : ℤ) = _
                        rw [hs1, Nat.shiftLeft_eq]
                        push_cast
                        rw [← h_pow32 i0]
                        push_cast; rfl
                      have h_phi_diff : Phi L.n0 v1 = Phi L.n0 v + c0 * B ^ i0 := by
                        dsimp only [Phi]
                        rw [← Finset.add_sum_erase (Finset.range L.n0) _ (Finset.mem_range.mpr hi0_lt)]
                        symm
                        rw [← Finset.add_sum_erase (Finset.range L.n0) _ (Finset.mem_range.mpr hi0_lt)]
                        have h_er : (∑ x ∈ (Finset.range L.n0).erase i0, (Z0 + v x) * B ^ x) =
                            ∑ x ∈ (Finset.range L.n0).erase i0, (Z0 + v1 x) * B ^ x := by
                          refine Finset.sum_congr rfl (fun x hx => ?_)
                          have hne : x ≠ i0 := (Finset.mem_erase.mp hx).1
                          simp [v1, hne]
                        rw [h_er, hvi0]
                        simp only [v1, ↓reduceIte]
                        ring
                      have hw'_eq : (w' : ℤ) = Phi L.n0 v1 := by
                        rw [h_phi_diff, ← hw, hc0_eq]
                        cases pos with
                        | true =>
                            dsimp only [w', ↓reduceIte]
                            change ((w + Nat.shiftLeft mag (Nat.shiftLeft i0 5) : ℕ) : ℤ) =
                              (w : ℤ) + (mag : ℤ) * B ^ i0
                            rw [Nat.cast_add, hsh_val]
                        | false =>
                            dsimp only [w']
                            simp only [Bool.false_eq_true, ↓reduceIte]
                            have hw_ge : Nat.shiftLeft mag (Nat.shiftLeft i0 5) ≤ w := by
                              apply Int.ofNat_le.mp
                              rw [hsh_val, hw]
                              have hpos_v : ∀ i < L.n0, 0 ≤ Z0 + v i := by
                                intro i hi
                                have hbi := abs_le.mp (hv_bd i hi)
                                dsimp only [Z0]; omega
                              have hge0 := h_Phi_ge_term L.n0 i0 v hi0_lt hpos_v
                              rw [hvi0, add_zero] at hge0
                              have hm_le_z0 : (mag : ℤ) ≤ Z0 := by dsimp only [Z0]; omega
                              exact le_trans (mul_le_mul_of_nonneg_right hm_le_z0 (hB_nonneg i0)) hge0
                            change ((w - Nat.shiftLeft mag (Nat.shiftLeft i0 5) : ℕ) : ℤ) =
                              (w : ℤ) + (-(mag : ℤ)) * B ^ i0
                            rw [Nat.cast_sub hw_ge, hsh_val]
                            ring
                      obtain ⟨hrest_den, hrest_phi⟩ :=
                        ih w' wOut v1 hnod_rest (fun p hp => hlt p (List.mem_cons_of_mem _ hp))
                          hv1_bd hv1_zero hw'_eq hloop'
                      have hext_eq : extendRow v1 rest = extendRow v ((i0, pos, cn, cd) :: rest) := by
                        funext i
                        dsimp only [extendRow, List.find?_cons]
                        by_cases hi : i = i0
                        · subst hi
                          rw [Nat.beq_refl]
                          cases hf : rest.find? (fun p => Nat.beq p.1 i) with
                          | none => simp [v1, c0]
                          | some pk =>
                              have hmem := List.mem_of_find?_eq_some hf
                              have hbeq := List.find?_some hf
                              have heq : pk.1 = i := Nat.beq_eq.mp hbeq
                              dsimp only at hi0_not
                              exact absurd (heq ▸ List.mem_map_of_mem hmem) hi0_not
                        · cases hbeq : Nat.beq i0 i with
                          | false =>
                              cases rest.find? (fun p => Nat.beq p.1 i) <;> simp [v1, hi]
                          | true => exact absurd (Nat.beq_eq.mp hbeq).symm hi
                      rw [hext_eq] at hrest_phi
                      refine ⟨?_, hrest_phi⟩
                      intro p hp
                      rcases List.mem_cons.mp hp with rfl | hmem
                      · exact ⟨hcd_cases, hc0_abs⟩
                      · exact hrest_den p hmem

            
            have h_packLoop : ∀ (rs : List (List (ℕ × KhFrac))) (j0 : ℕ) (vec vecOut : KhVec65536 ℕ),
                j0 + rs.length ≤ 65536 →
                khPackInRowsSimd32.packLoop L.n0 (khZeroRow32 L.n0) j0 rs vec = some vecOut →
                (∀ idx < j0, khVec65536Get vecOut idx = khVec65536Get vec idx) ∧
                (∀ (ofs : ℕ) (hofs : ofs < rs.length),
                  let row := rs[ofs]
                  (row.map Prod.fst).Nodup ∧
                  (∀ p ∈ row, p.1 < L.n0 ∧ (p.2.2.2 = 1 ∨ p.2.2.2 = 2)) ∧
                  (∀ i < L.n0, |rowScaledEntry row i| ≤ 255) ∧
                  Nat.cast (khVec65536Get vecOut (j0 + ofs)) = Phi L.n0 (rowScaledEntry row)) := by
              intro rs
              induction rs with
              | nil =>
                  intro j0 vec vecOut _ hpl
                  dsimp only [khPackInRowsSimd32.packLoop] at hpl
                  injection hpl with hv
                  subst hv
                  exact ⟨(fun _ _ => rfl), (fun _ hofs => nomatch hofs)⟩
              | cons row rest ih =>
                  intro j0 vec vecOut hjb hpl
                  simp only [List.length_cons] at hjb
                  dsimp only [khPackInRowsSimd32.packLoop] at hpl
                  cases hinc : khIsStrictIncBelow L.n0 (sortNatListFast (row.map Prod.fst)) with
                  | false => rw [hinc] at hpl; cases hpl
                  | true =>
                      rw [hinc] at hpl
                      dsimp only at hpl
                      obtain ⟨hrow_lt_map, hrow_nodup⟩ := h_strictInc_sort L.n0 (row.map Prod.fst) hinc
                      have hrow_lt : ∀ p ∈ row, p.1 < L.n0 :=
                        fun p hp => hrow_lt_map p.1 (List.mem_map_of_mem hp)
                      cases hel : khPackInRowsSimd32.packLoop.entryLoop row (khZeroRow32 L.n0) with
                      | none => rw [hel] at hpl; cases hpl
                      | some wRow =>
                          rw [hel, h_rNat_eq (Nat.add j0 1)] at hpl
                          dsimp only at hpl
                          cases hvset : khVec65536SetOpt khPingBigNat vec j0 wRow with
                          | none => rw [hvset] at hpl; cases hpl
                          | some vec1 =>
                              rw [hvset] at hpl
                              dsimp only at hpl
                              obtain ⟨hrow_den, hwRow_phi⟩ :=
                                h_entryLoop row (khZeroRow32 L.n0) wRow (fun _ => 0)
                                  hrow_nodup hrow_lt (fun _ _ => by simp) (fun _ _ => rfl)
                                  (h_z32_val L.n0) hel
                              have hext0 : extendRow (fun _ => 0) row = rowScaledEntry row := rfl
                              rw [hext0] at hwRow_phi
                              have hrow_abs : ∀ i < L.n0, |rowScaledEntry row i| ≤ 255 := by
                                intro i _
                                dsimp only [rowScaledEntry]
                                cases hf : row.find? (fun p => Nat.beq p.1 i) with
                                | none => decide
                                | some pk => exact (hrow_den pk (List.mem_of_find?_eq_some hf)).2
                              have hj0_65 : j0 < 65536 := by omega
                              have hvec1_get := h_vec65536Set khPingBigNat h_pingNat vec vec1 j0 wRow hj0_65 hvset
                              obtain ⟨hrest_keep, hrest_rows⟩ := ih (j0 + 1) vec1 vecOut (by omega) hpl
                              refine ⟨?_, ?_⟩
                              · intro idx hidx
                                rw [hrest_keep idx (by omega), hvec1_get idx (by omega)]
                                have hne_idx : idx ≠ j0 := by omega
                                simp only [hne_idx, ↓reduceIte]
                              · intro ofs hofs
                                cases ofs with
                                | zero =>
                                    simp only [List.getElem_cons_zero, Nat.add_zero]
                                    rw [hrest_keep j0 (by omega), hvec1_get j0 hj0_65]
                                    simp only [↓reduceIte]
                                    exact ⟨hrow_nodup,
                                      fun p hp => ⟨hrow_lt p hp, (hrow_den p hp).1⟩,
                                      hrow_abs, hwRow_phi⟩
                                | succ ofs' =>
                                    simp only [List.length_cons] at hofs
                                    have hofs' : ofs' < rest.length := by omega
                                    have hspec := hrest_rows ofs' hofs'
                                    have hidx_eq : j0 + 1 + ofs' = j0 + (ofs' + 1) := by omega
                                    rw [hidx_eq] at hspec
                                    simpa using hspec

            let inRow (j : ℕ) : List (ℕ × KhFrac) := (khTrieGet E.dInByTgt j).getD []
            let outRow (k : ℕ) : List (ℕ × KhFrac) := (khTrieGet E.dOutByTgt k).getD []
            have hinRows_eq : L.evalInRows (khRangeOffset 0 L.n1) = (List.range E.n1).map inRow := by
              rw [h_rangeOffset_zero, hn1]
              exact hEvalIn (List.range E.n1) (fun _ hj => List.mem_range.mp hj)

            have h_inRows_len : (L.evalInRows (khRangeOffset 0 L.n1)).length = E.n1 := by
              rw [hinRows_eq, List.length_map, List.length_range]

            obtain ⟨_, h_in_all⟩ := h_packLoop (L.evalInRows (khRangeOffset 0 L.n1)) 0
              vInitSimd inVec (by omega) h_pl

            have h_in_spec : ∀ j : ℕ, j < E.n1 →
                ((inRow j).map Prod.fst).Nodup ∧
                (∀ p ∈ inRow j, p.1 < E.n0 ∧ (p.2.2.2 = 1 ∨ p.2.2.2 = 2)) ∧
                (∀ i < E.n0, |rowScaledEntry (inRow j) i| ≤ 255) ∧
                Nat.cast (khVec65536Get inVec j) = Phi E.n0 (rowScaledEntry (inRow j)) := by
              intro j hj
              have hj_len : j < (L.evalInRows (khRangeOffset 0 L.n1)).length := by omega
              have hsp := h_in_all j hj_len
              have hget : (L.evalInRows (khRangeOffset 0 L.n1))[j]'hj_len = inRow j := by
                simp [hinRows_eq]
              simp only [Nat.zero_add, hget, hn0] at hsp
              exact hsp

            
            have h_geom_sum : ∀ m : ℕ, ∑ i ∈ Finset.range m, (B - 1) * B ^ i = B ^ m - 1 := by
              intro m
              induction m with
              | zero => simp
              | succ m ih =>
                  rw [Finset.sum_range_succ, ih, pow_succ]
                  ring

            have h_poly_zero : ∀ (m : ℕ) (D : ℕ → ℤ),
                (∀ i < m, |D i| ≤ B - 1) →
                (∑ i ∈ Finset.range m, D i * B ^ i) = 0 →
                ∀ i < m, D i = 0 := by
              intro m
              induction m with
              | zero => intro _ _ _ _ hi; omega
              | succ m ih =>
                  intro D hbd hsum
                  rw [Finset.sum_range_succ] at hsum
                  have hpre_le : |∑ i ∈ Finset.range m, D i * B ^ i| ≤ B ^ m - 1 := by
                    calc
                      |∑ i ∈ Finset.range m, D i * B ^ i|
                        ≤ ∑ i ∈ Finset.range m, |D i * B ^ i| := Finset.abs_sum_le_sum_abs _ _
                      _ ≤ ∑ i ∈ Finset.range m, (B - 1) * B ^ i := by
                            refine Finset.sum_le_sum (fun i hi => ?_)
                            rw [abs_mul, abs_of_nonneg (hB_nonneg i)]
                            exact mul_le_mul_of_nonneg_right
                              (hbd i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))) (hB_nonneg i)
                      _ = B ^ m - 1 := h_geom_sum m
                  have hDm_zero : D m = 0 := by
                    by_contra hne
                    have habs1 : 1 ≤ |D m| := Int.one_le_abs hne
                    have h1 : B ^ m ≤ |D m| * B ^ m := by
                      simpa using mul_le_mul_of_nonneg_right habs1 (hB_nonneg m)
                    have h2 : |D m| * B ^ m = |∑ i ∈ Finset.range m, D i * B ^ i| := by
                      have heq : D m * B ^ m = -(∑ i ∈ Finset.range m, D i * B ^ i) := by linarith
                      calc |D m| * B ^ m
                        = |D m * B ^ m| := by rw [abs_mul, abs_of_nonneg (hB_nonneg m)]
                        _ = |-(∑ i ∈ Finset.range m, D i * B ^ i)| := by rw [heq]
                        _ = |∑ i ∈ Finset.range m, D i * B ^ i| := abs_neg _
                    linarith
                  rw [hDm_zero, zero_mul, add_zero] at hsum
                  have hpre0 := ih D (fun i hi => hbd i (by omega)) hsum
                  intro i hi
                  by_cases him : i = m
                  · subst him; exact hDm_zero
                  · exact hpre0 i (by omega)

            
            have h_foldOut : ∀ (es : List (ℕ × KhFrac)) (rowSum absSum : ℕ) (S : ℕ → ℤ),
                (∀ p ∈ es, p.1 < E.n1) →
                (rowSum : ℤ) = Phi E.n0 S →
                absSum ≤ 2000000 →
                (∀ i < E.n0, |S i| ≤ 255 * (absSum : ℤ)) →
                khCheckD2SimdSlice.foldOut (khZeroRow32 L.n0) inVec es rowSum absSum = true →
                (∀ p ∈ es, p.2.2.2 = 1 ∨ p.2.2.2 = 2) ∧
                (let S_end : ℕ → ℤ := fun i =>
                   S i + (es.map (fun p => khScaleFracInt p.2 * rowScaledEntry (inRow p.1) i)).sum
                 Phi E.n0 S_end = Phi E.n0 (fun _ => 0) ∧
                 ∀ i < E.n0, |S_end i| ≤ 510000000) := by
              intro es
              induction es with
              | nil =>
                  intro rowSum absSum S _ hrs habs hS_bd hfo
                  unfold khCheckD2SimdSlice.foldOut at hfo
                  have hrs_eq : rowSum = khZeroRow32 L.n0 := Nat.beq_eq.mp hfo
                  simp only [List.map_nil, List.sum_nil, add_zero]
                  refine ⟨(fun _ hp => nomatch hp), ?_, ?_⟩
                  · rw [← hrs, hrs_eq, hn0, h_z32_val E.n0]
                  · intro i hi
                    have hbi := hS_bd i hi
                    omega
              | cons hd rest ih =>
                  rcases hd with ⟨j, pos, cn, cd⟩
                  intro rowSum absSum S hlt hrs habs hS_bd hfo
                  have hj_lt : j < E.n1 := hlt (j, pos, cn, cd) List.mem_cons_self
                  obtain ⟨_, _, hin_abs, hin_phi⟩ := h_in_spec j hj_lt
                  unfold khCheckD2SimdSlice.foldOut at hfo
                  cases hok_f : (!Nat.beq cn 0 && (Nat.beq cd 1 || Nat.beq cd 2)) with
                  | false => rw [hok_f] at hfo; cases hfo
                  | true =>
                      rw [hok_f] at hfo
                      dsimp only at hfo
                      have hcd_cases : cd = 1 ∨ cd = 2 := by
                        rcases (Bool.or_eq_true _ _).mp (((Bool.and_eq_true _ _).mp hok_f).2) with h1 | h2
                        · exact Or.inl (Nat.beq_eq.mp h1)
                        · exact Or.inr (Nat.beq_eq.mp h2)
                      let mag : ℕ := if Nat.beq cd 1 then Nat.mul 2 cn else cn
                      let absSum' : ℕ := Nat.add absSum mag
                      let rowSum' : ℕ :=
                        if pos then Nat.sub (Nat.add rowSum (Nat.mul mag (khVec65536Get inVec j)))
                                      (Nat.mul mag (khZeroRow32 L.n0))
                        else Nat.sub (Nat.add rowSum (Nat.mul mag (khZeroRow32 L.n0)))
                               (Nat.mul mag (khVec65536Get inVec j))
                      have hfo_step : Nat.ble absSum' 2000000 = true ∧
                          khCheckD2SimdSlice.foldOut (khZeroRow32 L.n0) inVec rest rowSum' absSum' = true := by
                        have h11 : Nat.beq 1 1 = true := rfl
                        have h21 : Nat.beq 2 1 = false := rfl
                        rcases hcd_cases with rfl | rfl <;> cases pos
                        all_goals
                          simp only [mag, absSum', rowSum', h11, h21, ↓reduceIte, Bool.false_eq_true] at hfo ⊢
                          cases hb : Nat.ble _ 2000000
                          · rw [hb] at hfo; cases hfo
                          · rw [hb, h_pingNat, h_rNat_eq] at hfo; exact ⟨rfl, hfo⟩
                      obtain ⟨habs_b, hfo'⟩ := hfo_step
                      have habs'_le : absSum' ≤ 2000000 := Nat.ble_eq.mp habs_b
                      let cj : ℤ := khScaleFracInt (pos, cn, cd)
                      have hcj_eq : cj = if pos then (mag : ℤ) else -(mag : ℤ) := by
                        rcases hcd_cases with rfl | rfl <;> cases pos <;> rfl
                      let S' : ℕ → ℤ := fun i => S i + cj * rowScaledEntry (inRow j) i
                      have hcj_abs : |cj| = (mag : ℤ) := by
                        rw [hcj_eq]
                        have hnn : (0 : ℤ) ≤ (mag : ℤ) := Nat.cast_nonneg mag
                        cases pos
                        · simp only [Bool.false_eq_true, ↓reduceIte, abs_neg]
                          exact abs_of_nonneg hnn
                        · simp only [↓reduceIte]
                          exact abs_of_nonneg hnn
                      have hS'_bd : ∀ i < E.n0, |S' i| ≤ 255 * (absSum' : ℤ) := by
                        intro i hi
                        calc
                          |S i + cj * rowScaledEntry (inRow j) i|
                            ≤ |S i| + |cj * rowScaledEntry (inRow j) i| := abs_add_le _ _
                          _ = |S i| + (mag : ℤ) * |rowScaledEntry (inRow j) i| := by
                                rw [abs_mul, hcj_abs]
                          _ ≤ 255 * (absSum : ℤ) + (mag : ℤ) * 255 := by
                                have h1 := hS_bd i hi
                                have h2 := mul_le_mul_of_nonneg_left (hin_abs i hi) (Nat.cast_nonneg mag)
                                linarith
                          _ = 255 * (absSum' : ℤ) := by
                                have : (absSum' : ℤ) = (absSum : ℤ) + (mag : ℤ) := by
                                  change ((absSum + mag : ℕ) : ℤ) = _; push_cast; rfl
                                rw [this]; ring
                      have hS'_pos : ∀ i < E.n0, 0 ≤ Z0 + S' i := by
                        intro i hi
                        have h1 := abs_le.mp (hS'_bd i hi)
                        dsimp only [Z0]; omega
                      have hPhi_S'_nonneg : 0 ≤ Phi E.n0 S' := h_Phi_nonneg E.n0 S' hS'_pos
                      have hPhi_step :
                          Phi E.n0 S + cj * (Phi E.n0 (rowScaledEntry (inRow j)) - Phi E.n0 (fun _ => 0)) =
                            Phi E.n0 S' := by
                        dsimp only [Phi, S']
                        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
                        refine Finset.sum_congr rfl (fun i _ => by ring)
                      have hz32_E : (khZeroRow32 L.n0 : ℤ) = Phi E.n0 (fun _ => 0) := by
                        rw [hn0, h_z32_val E.n0]
                      have hrs'_eq : (rowSum' : ℤ) = Phi E.n0 S' := by
                        cases pos with
                        | true =>
                            have hcj_pos : cj = (mag : ℤ) := by rw [hcj_eq]; rfl
                            have h_int : (rowSum : ℤ) + (mag : ℤ) * Nat.cast (khVec65536Get inVec j) -
                                (mag : ℤ) * (khZeroRow32 L.n0 : ℤ) = Phi E.n0 S' := by
                              rw [hrs, hin_phi, hz32_E, ← hPhi_step, hcj_pos]; ring
                            have h_ge : mag * khZeroRow32 L.n0 ≤
                                rowSum + mag * khVec65536Get inVec j := by
                              apply Int.ofNat_le.mp
                              push_cast
                              linarith
                            change (((rowSum + mag * khVec65536Get inVec j) -
                              (mag * khZeroRow32 L.n0) : ℕ) : ℤ) = Phi E.n0 S'
                            rw [Nat.cast_sub h_ge]
                            push_cast
                            exact h_int
                        | false =>
                            have hcj_neg : cj = -(mag : ℤ) := by rw [hcj_eq]; rfl
                            have h_int : (rowSum : ℤ) + (mag : ℤ) * (khZeroRow32 L.n0 : ℤ) -
                                (mag : ℤ) * Nat.cast (khVec65536Get inVec j) = Phi E.n0 S' := by
                              rw [hrs, hin_phi, hz32_E, ← hPhi_step, hcj_neg]; ring
                            have h_ge : mag * khVec65536Get inVec j ≤
                                rowSum + mag * khZeroRow32 L.n0 := by
                              apply Int.ofNat_le.mp
                              push_cast
                              linarith
                            change (((rowSum + mag * khZeroRow32 L.n0) -
                              (mag * khVec65536Get inVec j) : ℕ) : ℤ) = Phi E.n0 S'
                            rw [Nat.cast_sub h_ge]
                            push_cast
                            exact h_int
                      obtain ⟨hrest_den, hrest_phi, hrest_bd⟩ :=
                        ih rowSum' absSum' S'
                          (fun p hp => hlt p (List.mem_cons_of_mem _ hp))
                          hrs'_eq habs'_le hS'_bd hfo'
                      have hS_assoc : (fun i => S' i + (rest.map (fun p =>
                          khScaleFracInt p.2 * rowScaledEntry (inRow p.1) i)).sum) =
                          (fun i => S i + (((j, pos, cn, cd) :: rest).map (fun p =>
                            khScaleFracInt p.2 * rowScaledEntry (inRow p.1) i)).sum) := by
                        funext i
                        simp only [S', cj, List.map_cons, List.sum_cons]
                        ring
                      rw [hS_assoc] at hrest_phi hrest_bd
                      refine ⟨?_, hrest_phi, hrest_bd⟩
                      intro p hp
                      rcases List.mem_cons.mp hp with rfl | hmem
                      · exact hcd_cases
                      · exact hrest_den p hmem

            
            ext k
            simp only [Pi.zero_apply]
            have hk_lt : k.val < L.n2 := hn2.symm ▸ k.isLt
            let s := k.val / 5000
            let d := k.val % 5000
            have hs_lt : s < Nat.div (Nat.add L.n2 4999) 5000 := by
              change k.val / 5000 < (L.n2 + 4999) / 5000
              omega
            let lo := Nat.mul s 5000
            let len := min 5000 (Nat.sub L.n2 lo)
            have hd_lt : d < len := by
              dsimp only [d, len, lo, s]
              simp only [Nat.sub_eq, Nat.mul_eq]
              omega
            have h_slice_ok : khCheckD2SimdSlice L.n1 (khZeroRow32 L.n0) inVec
                (L.evalOutRows (khRangeOffset lo len)) = true :=
              List.all_eq_true.mp hSlices s (List.mem_range.mpr hs_lt)
            have h_range_lt : ∀ m ∈ khRangeOffset lo len, m < E.n2 := by
              intro m hm
              rw [h_rangeOffset, List.mem_map] at hm
              obtain ⟨ idx, hidx, rfl ⟩ := hm
              have hidx_lt : idx < len := List.mem_range.mp hidx
              dsimp only [len, lo, s] at hidx_lt ⊢
              simp only [Nat.sub_eq, Nat.mul_eq] at hidx_lt ⊢
              omega
            have hk_in_range : k.val ∈ khRangeOffset lo len := by
              rw [h_rangeOffset, List.mem_map]
              refine ⟨d, List.mem_range.mpr hd_lt, ?_⟩
              dsimp only [lo, s, d]
              change k.val / 5000 * 5000 + k.val % 5000 = k.val
              omega
            have houtRow_mem : outRow k.val ∈ L.evalOutRows (khRangeOffset lo len) := by
              rw [hEvalOut (khRangeOffset lo len) h_range_lt]
              exact List.mem_map_of_mem hk_in_range
            unfold khCheckD2SimdSlice at h_slice_ok
            have hk_ok := List.all_eq_true.mp h_slice_ok (outRow k.val) houtRow_mem
            have ⟨hout_inc, hout_fo⟩ := (Bool.and_eq_true _ _).mp hk_ok
            obtain ⟨hout_lt_map, _⟩ := h_strictInc_sort L.n1 ((outRow k.val).map Prod.fst) hout_inc
            have hout_lt : ∀ p ∈ outRow k.val, p.1 < E.n1 :=
              fun p hp => hn1 ▸ hout_lt_map p.1 (List.mem_map_of_mem hp)
            have hz32_0 : (khZeroRow32 L.n0 : ℤ) = Phi E.n0 (fun _ => 0) := by
              rw [hn0, h_z32_val E.n0]
            obtain ⟨hout_den, hDk_phi, hDk_bd⟩ :=
              h_foldOut (outRow k.val) (khZeroRow32 L.n0) 0 (fun _ => 0)
                hout_lt hz32_0 (by decide) (fun _ _ => by simp) hout_fo
            let Dk (i : ℕ) : ℤ :=
              ((outRow k.val).map (fun p => khScaleFracInt p.2 * rowScaledEntry (inRow p.1) i)).sum
            have hDk_sum0 : ∑ i ∈ Finset.range E.n0, Dk i * B ^ i = 0 := by
              have h1 : Phi E.n0 Dk - Phi E.n0 (fun _ => 0) = 0 := by
                have h2 : (fun i => (0 : ℤ) + Dk i) = Dk := by funext i; exact zero_add _
                rw [h2] at hDk_phi
                exact sub_eq_zero.mpr hDk_phi
              dsimp only [Phi] at h1
              rw [← Finset.sum_sub_distrib] at h1
              convert h1 using 1
              refine Finset.sum_congr rfl (fun i _ => by ring)
            have hDk_all0 : ∀ i < E.n0, Dk i = 0 := by
              apply h_poly_zero E.n0 Dk _ hDk_sum0
              intro i hi
              have hb1 := hDk_bd i hi
              simp only [zero_add] at hb1
              dsimp only [Dk, B]
              omega

            
            let w := khEvalTrieMat E.n0 E.n1 E.dInByTgt y
            change ((outRow k.val).map (fun (j, c) =>
              if h : j < E.n1 then khFracToRat c * w ⟨j, h⟩ else 0)).sum = 0
            have h_list_sum_swap : ∀ (es : List (ℕ × KhFrac)),
                (∀ p ∈ es, p.1 < E.n1 ∧ (p.2.2.2 = 1 ∨ p.2.2.2 = 2)) →
                (es.map (fun (j, c) => if h : j < E.n1 then khFracToRat c * w ⟨j, h⟩ else 0)).sum =
                  (1 / 4 : ℚ) * ∑ i : Fin E.n0,
                    Int.cast ((es.map (fun p => khScaleFracInt p.2 * rowScaledEntry (inRow p.1) i.val)).sum) * y i := by
              intro es
              induction es with
              | nil => intro _; simp
              | cons hd rest ihr =>
                  rcases hd with ⟨j, c⟩
                  intro hes
                  obtain ⟨hj_e, hc_den⟩ := hes (j, c) List.mem_cons_self
                  obtain ⟨hin_nod, hin_p, _, _⟩ := h_in_spec j hj_e
                  have hwj : w ⟨j, hj_e⟩ = (1 / 2 : ℚ) * ∑ i : Fin E.n0, Int.cast (rowScaledEntry (inRow j) i.val) * y i :=
                    h_rowEval_eq E.n0 (inRow j) y hin_nod
                      (fun p hp => (hin_p p hp).1) (fun p hp => (hin_p p hp).2)
                  simp only [List.map_cons, List.sum_cons, hj_e, ↓reduceDIte]
                  rw [ihr (fun p hp => hes p (List.mem_cons_of_mem _ hp)),
                      h_scaleFrac_rat c hc_den, hwj]
                  have h_comb :
                      (1 / 2 : ℚ) * Int.cast (khScaleFracInt c) *
                          ((1 / 2 : ℚ) * ∑ i : Fin E.n0, Int.cast (rowScaledEntry (inRow j) i.val) * y i) +
                        (1 / 4 : ℚ) * ∑ i : Fin E.n0,
                          Int.cast ((rest.map (fun p => khScaleFracInt p.2 * rowScaledEntry (inRow p.1) i.val)).sum) * y i =
                      (1 / 4 : ℚ) * ∑ i : Fin E.n0,
                        Int.cast (khScaleFracInt c * rowScaledEntry (inRow j) i.val +
                          (rest.map (fun p => khScaleFracInt p.2 * rowScaledEntry (inRow p.1) i.val)).sum) * y i := by
                    have hmul1 :
                        (1 / 2 : ℚ) * Int.cast (khScaleFracInt c) *
                          ((1 / 2 : ℚ) * ∑ i : Fin E.n0, Int.cast (rowScaledEntry (inRow j) i.val) * y i) =
                        (1 / 4 : ℚ) * ∑ i : Fin E.n0, Int.cast (khScaleFracInt c) * Int.cast (rowScaledEntry (inRow j) i.val) * y i := by
                      have : (1 / 2 : ℚ) * Int.cast (khScaleFracInt c) *
                          ((1 / 2 : ℚ) * ∑ i : Fin E.n0, Int.cast (rowScaledEntry (inRow j) i.val) * y i) =
                          (1 / 4 : ℚ) * (Int.cast (khScaleFracInt c) * ∑ i : Fin E.n0, Int.cast (rowScaledEntry (inRow j) i.val) * y i) := by ring
                      rw [this, Finset.mul_sum]
                      congr 1
                      refine Finset.sum_congr rfl (fun i _ => by ring)
                    rw [hmul1, ← mul_add, ← Finset.sum_add_distrib]
                    congr 1
                    refine Finset.sum_congr rfl (fun i _ => ?_)
                    rw [Int.cast_add, Int.cast_mul]
                    ring
                  exact h_comb
            rw [h_list_sum_swap (outRow k.val) (fun p hp => ⟨hout_lt p hp, hout_den p hp⟩)]
            have hsum_zero : ∑ i : Fin E.n0, Int.cast (Dk i.val) * y i = 0 := by
              apply Finset.sum_eq_zero
              intro i _
              change Int.cast (Dk i.val) * y i = 0
              rw [hDk_all0 i.val i.isLt]
              simp
            exact mul_eq_zero_of_right (1 / 4 : ℚ) hsum_zero

  
  
  
  have h_testBitFast : ∀ m k : ℕ, khTestBitFast m k = m.testBit k := by
    intro m k
    unfold khTestBitFast
    change Nat.beq ((m >>> k) &&& 1) 1 = m.testBit k
    rw [Nat.and_one_is_mod]
    have hshr : (m >>> k).testBit 0 = m.testBit k := by
      rw [Nat.testBit_shiftRight, Nat.add_zero]
    rw [← hshr]
    have hmod := Nat.testBit_mod_two_pow (m >>> k) 1 0
    have hd01 : decide (0 < 1) = true := rfl
    rw [pow_one, hd01, Bool.true_and] at hmod
    rw [← hmod]
    have hlt : (m >>> k) % 2 < 2 := Nat.mod_lt _ (by decide)
    generalize (m >>> k) % 2 = r at hlt ⊢
    interval_cases r <;> decide

  have h_ctzBin : ∀ (k n base : ℕ),
      (∃ m < 2 ^ k, n.testBit m = true) →
      ∃ j0 < 2 ^ k,
        khCtzBin k n base = base + j0 ∧
        n.testBit j0 = true ∧
        ∀ m < j0, n.testBit m = false := by
    intro k
    induction k with
    | zero =>
        intro n base ⟨m, hm, htb⟩
        have hm0 : m = 0 := by omega
        subst hm0
        exact ⟨0, by decide, by simp [khCtzBin], htb, fun _ h => by omega⟩
    | succ k ih =>
        intro n base hex
        dsimp only [khCtzBin]
        have hsh : Nat.shiftLeft 1 k = 2 ^ k := by
          change 1 <<< k = 2 ^ k; rw [Nat.shiftLeft_eq, one_mul]
        have hbase_eq : Nat.add base (2 ^ k) = base + 2 ^ k := rfl
        rw [hsh, hbase_eq]
        set hi := Nat.shiftRight n (2 ^ k)
        cases hbeq : Nat.beq (Nat.shiftLeft hi (2 ^ k)) n with
        | true =>
            dsimp only
            have hround : Nat.shiftLeft hi (2 ^ k) = n := Nat.beq_eq.mp hbeq
            have hlo_false : ∀ m < 2 ^ k, n.testBit m = false := by
              intro m hm
              rw [← hround]
              change (hi <<< (2 ^ k)).testBit m = false
              rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]
            obtain ⟨mw, hmw_lt, hmw_tb⟩ := hex
            have hmw_ge : 2 ^ k ≤ mw := by
              by_contra hlt
              have hf := hlo_false mw (by omega)
              rw [hmw_tb] at hf; cases hf
            have hmw_sub_lt : mw - 2 ^ k < 2 ^ k := by
              have hp2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
              omega
            have hhi_tb : hi.testBit (mw - 2 ^ k) = true := by
              change (n >>> (2 ^ k)).testBit (mw - 2 ^ k) = true
              rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hmw_ge]
              exact hmw_tb
            obtain ⟨j1, hj1_lt, hj1_eq, hj1_tb, hj1_min⟩ :=
              ih hi (base + 2 ^ k) ⟨mw - 2 ^ k, hmw_sub_lt, hhi_tb⟩
            refine ⟨2 ^ k + j1, ?_, ?_, ?_, ?_⟩
            · have hp2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
              omega
            · omega
            · have hshr : hi.testBit j1 = n.testBit (2 ^ k + j1) :=
                @Nat.testBit_shiftRight (2 ^ k) j1 n
              rw [← hshr]; exact hj1_tb
            · intro m hm
              by_cases hmk : m < 2 ^ k
              · exact hlo_false m hmk
              · have hge : 2 ^ k ≤ m := by omega
                have hsub_lt : m - 2 ^ k < j1 := by omega
                have hshr : hi.testBit (m - 2 ^ k) = n.testBit (2 ^ k + (m - 2 ^ k)) :=
                  @Nat.testBit_shiftRight (2 ^ k) (m - 2 ^ k) n
                rw [Nat.add_sub_of_le hge] at hshr
                rw [← hshr]
                exact hj1_min (m - 2 ^ k) hsub_lt
        | false =>
            dsimp only
            have hex_lo : ∃ m < 2 ^ k, n.testBit m = true := by
              by_contra hnone
              have hall_false : ∀ m < 2 ^ k, n.testBit m = false := by
                intro m hm
                cases htb : n.testBit m with
                | false => rfl
                | true => exact absurd ⟨m, hm, htb⟩ hnone
              have hround : Nat.shiftLeft hi (2 ^ k) = n := by
                apply Nat.eq_of_testBit_eq
                intro t
                change (hi <<< (2 ^ k)).testBit t = n.testBit t
                rw [Nat.testBit_shiftLeft]
                by_cases htk : t < 2 ^ k
                · rw [decide_eq_false (by omega), Bool.false_and, hall_false t htk]
                · have hge : 2 ^ k ≤ t := by omega
                  rw [decide_eq_true hge, Bool.true_and]
                  change (n >>> (2 ^ k)).testBit (t - 2 ^ k) = n.testBit t
                  rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hge]
              rw [hround, Nat.beq_refl] at hbeq
              cases hbeq
            obtain ⟨j0, hj0_lt, hj0_eq, hj0_tb, hj0_min⟩ := ih n base hex_lo
            refine ⟨j0, lt_trans hj0_lt (Nat.pow_lt_pow_right (by decide) (by omega)),
              hj0_eq, hj0_tb, hj0_min⟩

  have h_gf3Entry : ∀ kf : KhFrac,
      (kf.2.2 = 1 ∨ kf.2.2 = 2) →
      khGf3EntryVal kf < 3 ∧
      (Nat.cast (khGf3EntryVal kf) : ZMod 3) = 2 * (Int.cast (khScaleFracInt kf) : ZMod 3) := by
    rintro ⟨pos, n, den⟩ hden
    have hn_mod : (n : ZMod 3) = Nat.cast (n % 3) := by
      conv_lhs => rw [← Nat.div_add_mod n 3]
      push_cast
      have h3 : (3 : ZMod 3) = 0 := by decide
      rw [h3, zero_mul, zero_add]
    have hr3_lt : n % 3 < 3 := Nat.mod_lt n (by decide)
    have hnm : Nat.mod n 3 = n % 3 := rfl
    rcases hden with rfl | rfl <;> cases pos <;>
    ( dsimp only [khGf3EntryVal, khScaleFracInt]
      rw [hnm]
      simp only [Nat.mul_eq, h_int_neg, Int.ofNat_eq_natCast]
      push_cast
      rw [hn_mod]
      generalize n % 3 = r3 at hr3_lt ⊢
      interval_cases r3 <;> decide )

  have h_gf3AddBits_spec : ∀ (a1 a2 b1 b2 m : ℕ),
      let c := khGf3AddBits a1 a2 b1 b2
      ((a1.testBit m = false ∧ a2.testBit m = false ∧
        b1.testBit m = false ∧ b2.testBit m = false) →
        c.1.testBit m = false ∧ c.2.testBit m = false) ∧
      (¬(a1.testBit m = true ∧ a2.testBit m = true) →
       ¬(b1.testBit m = true ∧ b2.testBit m = true) →
        ¬(c.1.testBit m = true ∧ c.2.testBit m = true) ∧
        ((if c.1.testBit m then (1 : ZMod 3) else 0) + (if c.2.testBit m then 2 else 0)) =
          ((if a1.testBit m then (1 : ZMod 3) else 0) + (if a2.testBit m then 2 else 0)) +
          ((if b1.testBit m then (1 : ZMod 3) else 0) + (if b2.testBit m then 2 else 0))) := by
    intro a1 a2 b1 b2 m
    dsimp only [khGf3AddBits]
    change
      ((a1.testBit m = false ∧ a2.testBit m = false ∧
        b1.testBit m = false ∧ b2.testBit m = false) →
        (((a1 ^^^ (a1 &&& (b1 ||| b2))) ||| (b1 ^^^ (b1 &&& (a1 ||| a2)))) ||| (a2 &&& b2)).testBit m = false ∧
        (((a2 ^^^ (a2 &&& (b1 ||| b2))) ||| (b2 ^^^ (b2 &&& (a1 ||| a2)))) ||| (a1 &&& b1)).testBit m = false) ∧
      (¬(a1.testBit m = true ∧ a2.testBit m = true) →
       ¬(b1.testBit m = true ∧ b2.testBit m = true) →
        ¬((((a1 ^^^ (a1 &&& (b1 ||| b2))) ||| (b1 ^^^ (b1 &&& (a1 ||| a2)))) ||| (a2 &&& b2)).testBit m = true ∧
          (((a2 ^^^ (a2 &&& (b1 ||| b2))) ||| (b2 ^^^ (b2 &&& (a1 ||| a2)))) ||| (a1 &&& b1)).testBit m = true) ∧
        ((if (((a1 ^^^ (a1 &&& (b1 ||| b2))) ||| (b1 ^^^ (b1 &&& (a1 ||| a2)))) ||| (a2 &&& b2)).testBit m then (1 : ZMod 3) else 0) +
         (if (((a2 ^^^ (a2 &&& (b1 ||| b2))) ||| (b2 ^^^ (b2 &&& (a1 ||| a2)))) ||| (a1 &&& b1)).testBit m then 2 else 0)) =
          ((if a1.testBit m then (1 : ZMod 3) else 0) + (if a2.testBit m then 2 else 0)) +
          ((if b1.testBit m then (1 : ZMod 3) else 0) + (if b2.testBit m then 2 else 0)))
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    generalize a1.testBit m = x1
    generalize a2.testBit m = x2
    generalize b1.testBit m = y1
    generalize b2.testBit m = y2
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> decide

  have h_gf3_submat : ∀ (nSrc nDst r : ℕ)
      (byTgt : KhNatTrie (List (ℕ × KhFrac)))
      (evalRows : List ℕ → List (List (ℕ × KhFrac)))
      (pivWords : List ℕ),
      (∀ idxs : List ℕ, (∀ idx ∈ idxs, idx < nDst) →
        evalRows idxs = idxs.map (fun idx => (khTrieGet byTgt idx).getD [])) →
      khCheckGf3SubmatFullRank nSrc nDst evalRows pivWords = some r →
      ∃ (rIdx : Fin r → Fin nDst) (cIdx : Fin r → Fin nSrc) (M : Fin r → Fin r → ℤ),
        (∀ (i : Fin r) (u : Fin r → ℚ),
          khEvalTrieMat nSrc nDst byTgt (fun k => ∑ j : Fin r, if k = cIdx j then u j else 0) (rIdx i) =
            (1 / 2 : ℚ) * ∑ j : Fin r, (M i j : ℚ) * u j) ∧
        LinearIndependent (ZMod 3) (fun i j : Fin r => (M i j : ZMod 3)) := by
    intro nSrc nDst r byTgt evalRows pivWords hEval hRank
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, ?_, ?_⟩
      · intro i _; exact Fin.elim0 i
      · rw [Fintype.linearIndependent_iff]
        intro _ _ i; exact Fin.elim0 i
    · cases hdec : khDecodeVarintsWords pivWords with
      | nil =>
          simp [khCheckGf3SubmatFullRank, hdec] at hRank
          omega
      | cons r' rest =>
          cases r' with
          | zero =>
              cases rest with
              | nil =>
                  simp [khCheckGf3SubmatFullRank, hdec] at hRank
                  omega
              | cons a as =>
                  simp only [khCheckGf3SubmatFullRank, hdec] at hRank
                  generalize khVec65536Const (0 : ℕ) = v0 at hRank
                  generalize khVec65536Const ((0 : ℕ), (0 : ℕ)) = vp0 at hRank
                  repeat' split at hRank
                  all_goals (cases hRank; try exact absurd rfl hr0)
          | succ r_pred =>
              simp only [khCheckGf3SubmatFullRank, hdec] at hRank
              generalize hv0_def : khVec65536Const (0 : ℕ) = vZeroNat at hRank
              generalize khVec65536Const ((0 : ℕ), (0 : ℕ)) = vZeroPair at hRank
              have hv0_get : ∀ idx : ℕ, khVec65536Get vZeroNat idx = 0 := by
                intro idx; rw [← hv0_def]; exact h_vec65536Const 0 idx
              clear hv0_def
              let rVal := r_pred + 1
              cases hb_bds : (Nat.ble rVal 32768 && Nat.ble nSrc 65536) with
              | false => rw [hb_bds] at hRank; cases hRank
              | true =>
                  rw [hb_bds] at hRank
                  dsimp only at hRank
                  have ⟨hb_r, hb_src⟩ := (Bool.and_eq_true _ _).mp hb_bds
                  have hrVal_le : rVal ≤ 32768 := Nat.ble_eq.mp hb_r
                  have hnSrc_le : nSrc ≤ 65536 := Nat.ble_eq.mp hb_src
                  let pivRows := rest.take rVal
                  let pivCols := (rest.drop rVal).take rVal
                  cases hb_lens : (Nat.beq pivRows.length rVal && Nat.beq pivCols.length rVal) with
                  | false => rw [hb_lens] at hRank; cases hRank
                  | true =>
                      rw [hb_lens] at hRank
                      dsimp only at hRank
                      have ⟨hb_pr, hb_pc⟩ := (Bool.and_eq_true _ _).mp hb_lens
                      have hpr_len : pivRows.length = rVal := Nat.beq_eq.mp hb_pr
                      have hpc_len : pivCols.length = rVal := Nat.beq_eq.mp hb_pc
                      cases h_cnr : khCheckGf3SubmatFullRank.checkNodupRows nDst pivRows 0 with
                      | false => rw [h_cnr] at hRank; cases hRank
                      | true =>
                          rw [h_cnr] at hRank
                          dsimp only at hRank
                          cases h_bcm : khCheckGf3SubmatFullRank.buildColMap nSrc 0 pivCols vZeroNat with
                          | none => rw [h_bcm] at hRank; cases hRank
                          | some colMap =>
                              rw [h_bcm] at hRank
                              dsimp only at hRank
                              let subRows := evalRows pivRows
                              cases hb_sub : Nat.beq subRows.length rVal with
                              | false => rw [hb_sub] at hRank; cases hRank
                              | true =>
                                  rw [hb_sub] at hRank
                                  dsimp only at hRank
                                  cases h_el : khCheckGf3SubmatFullRank.elimLoop nSrc colMap 0
                                      subRows vZeroPair with
                                  | false => rw [h_el] at hRank; cases hRank
                                  | true =>
                                      rw [h_el] at hRank
                                      dsimp only at hRank
                                      injection hRank with hr_eq
                                      subst r

                                      
                                      have h_nodupRows_lt : ∀ (xs : List ℕ) (seen : ℕ),
                                          khCheckGf3SubmatFullRank.checkNodupRows nDst xs seen = true →
                                          ∀ x ∈ xs, x < nDst := by
                                        intro xs
                                        induction xs with
                                        | nil => intro _ _ _ hx; nomatch hx
                                        | cons x xs ih =>
                                            intro seen hok
                                            dsimp only [khCheckGf3SubmatFullRank.checkNodupRows] at hok
                                            cases hg : (Nat.ble (Nat.add x 1) nDst && !khTestBitFast seen x) with
                                            | false => rw [hg] at hok; cases hok
                                            | true =>
                                                rw [hg, h_pingNat] at hok
                                                dsimp only at hok
                                                have hx_le : x + 1 ≤ nDst :=
                                                  Nat.ble_eq.mp ((Bool.and_eq_true _ _).mp hg).1
                                                intro z hz
                                                rcases List.mem_cons.mp hz with rfl | hmem
                                                · omega
                                                · exact ih _ hok z hmem

                                      have h_pr_lt : ∀ x ∈ pivRows, x < nDst :=
                                        h_nodupRows_lt pivRows 0 h_cnr

                                      
                                      have h_bcm_absent : ∀ (cs : List ℕ) (j : ℕ) (cmap cmOut : KhVec65536 ℕ),
                                          khCheckGf3SubmatFullRank.buildColMap nSrc j cs cmap = some cmOut →
                                          ∀ x < nSrc, khVec65536Get cmap x ≠ 0 → x ∉ cs := by
                                        intro cs
                                        induction cs with
                                        | nil => intro _ _ _ _ _ _ _ hx; nomatch hx
                                        | cons c rest ih =>
                                            intro j cmap cmOut hb x hx_lt hx_nz
                                            dsimp only [khCheckGf3SubmatFullRank.buildColMap] at hb
                                            cases hg : (Nat.ble (Nat.add c 1) nSrc &&
                                                Nat.beq (khVec65536Get cmap c) 0) with
                                            | false => rw [hg] at hb; cases hb
                                            | true =>
                                                rw [hg, h_rNat_eq (Nat.add j 1)] at hb
                                                dsimp only at hb
                                                have ⟨hc_b, hc0_b⟩ := (Bool.and_eq_true _ _).mp hg
                                                have hc_lt : c < nSrc := by
                                                  have hle : c + 1 ≤ nSrc := Nat.ble_eq.mp hc_b
                                                  omega
                                                have hc0 : khVec65536Get cmap c = 0 := Nat.beq_eq.mp hc0_b
                                                have hxc : x ≠ c := fun he => hx_nz (he ▸ hc0)
                                                cases hv : khVec65536SetOpt khReifyNat cmap c (Nat.add j 1) with
                                                | none => rw [hv] at hb; cases hb
                                                | some cmap' =>
                                                    rw [hv] at hb
                                                    dsimp only at hb
                                                    have hget' := h_vec65536Set khReifyNat h_rNat_eq cmap cmap'
                                                      c (Nat.add j 1) (by omega) hv x (by omega)
                                                    simp only [hxc, ↓reduceIte] at hget'
                                                    have hx_not_rest := ih (Nat.add j 1) cmap' cmOut hb x hx_lt
                                                      (hget'.symm ▸ hx_nz)
                                                    intro hmem
                                                    rcases List.mem_cons.mp hmem with rfl | hr
                                                    · exact hxc rfl
                                                    · exact hx_not_rest hr

                                      have h_bcm_spec : ∀ (cs : List ℕ) (j : ℕ) (cmap cmOut : KhVec65536 ℕ),
                                          khCheckGf3SubmatFullRank.buildColMap nSrc j cs cmap = some cmOut →
                                          (∀ c ∈ cs, c < nSrc) ∧
                                          (∀ idx < nSrc, idx ∉ cs →
                                            khVec65536Get cmOut idx = khVec65536Get cmap idx) ∧
                                          (∀ (ofs : ℕ) (hofs : ofs < cs.length),
                                            khVec65536Get cmOut (cs[ofs]'hofs) = j + ofs + 1) := by
                                        intro cs
                                        induction cs with
                                        | nil =>
                                            intro j cmap cmOut hb
                                            dsimp only [khCheckGf3SubmatFullRank.buildColMap] at hb
                                            injection hb with heq
                                            subst heq
                                            exact ⟨(fun _ hc => nomatch hc),
                                              (fun _ _ _ => rfl),
                                              (fun _ hofs => nomatch hofs)⟩
                                        | cons c rest ih =>
                                            intro j cmap cmOut hb
                                            dsimp only [khCheckGf3SubmatFullRank.buildColMap] at hb
                                            cases hg : (Nat.ble (Nat.add c 1) nSrc &&
                                                Nat.beq (khVec65536Get cmap c) 0) with
                                            | false => rw [hg] at hb; cases hb
                                            | true =>
                                                rw [hg, h_rNat_eq (Nat.add j 1)] at hb
                                                dsimp only at hb
                                                have ⟨hc_b, _⟩ := (Bool.and_eq_true _ _).mp hg
                                                have hc_lt : c < nSrc := by
                                                  have hle : c + 1 ≤ nSrc := Nat.ble_eq.mp hc_b
                                                  omega
                                                cases hv : khVec65536SetOpt khReifyNat cmap c (Nat.add j 1) with
                                                | none => rw [hv] at hb; cases hb
                                                | some cmap' =>
                                                    rw [hv] at hb
                                                    dsimp only at hb
                                                    have hget' := h_vec65536Set khReifyNat h_rNat_eq cmap cmap'
                                                      c (Nat.add j 1) (by omega) hv
                                                    have hc_val' : khVec65536Get cmap' c = j + 1 := by
                                                      rw [hget' c (by omega)]
                                                      simp only [↓reduceIte, Nat.add_eq]
                                                    have hc_not_rest : c ∉ rest :=
                                                      h_bcm_absent rest (Nat.add j 1) cmap' cmOut hb c hc_lt
                                                        (by omega)
                                                    obtain ⟨hrest_lt, hrest_keep, hrest_ofs⟩ :=
                                                      ih (Nat.add j 1) cmap' cmOut hb
                                                    refine ⟨?_, ?_, ?_⟩
                                                    · intro z hz
                                                      rcases List.mem_cons.mp hz with rfl | hr
                                                      · exact hc_lt
                                                      · exact hrest_lt z hr
                                                    · intro idx hidx hnot
                                                      have hne_c : idx ≠ c := fun he => hnot (he ▸ List.mem_cons_self)
                                                      have hnot_r : idx ∉ rest :=
                                                        fun hr => hnot (List.mem_cons_of_mem _ hr)
                                                      rw [hrest_keep idx hidx hnot_r, hget' idx (by omega)]
                                                      simp only [hne_c, ↓reduceIte]
                                                    · intro ofs hofs
                                                      cases ofs with
                                                      | zero =>
                                                          simp only [List.getElem_cons_zero, Nat.add_zero]
                                                          rw [hrest_keep c hc_lt hc_not_rest, hc_val']
                                                      | succ ofs' =>
                                                          simp only [List.length_cons] at hofs
                                                          have hofs' : ofs' < rest.length := by omega
                                                          have hsp := hrest_ofs ofs' hofs'
                                                          simp only [List.getElem_cons_succ]
                                                          change khVec65536Get cmOut rest[ofs'] = j + (ofs' + 1) + 1
                                                          change khVec65536Get cmOut rest[ofs'] = (j + 1) + ofs' + 1 at hsp
                                                          omega

                                      obtain ⟨hpc_lt, hcm_outside, hcm_inside⟩ :=
                                        h_bcm_spec pivCols 0 vZeroNat colMap h_bcm

                                      let rIdx (i : Fin rVal) : Fin nDst :=
                                        ⟨pivRows[i.val]'(hpr_len.symm ▸ i.isLt),
                                         h_pr_lt _ (List.getElem_mem _)⟩
                                      let cIdx (j : Fin rVal) : Fin nSrc :=
                                        ⟨pivCols[j.val]'(hpc_len.symm ▸ j.isLt),
                                         hpc_lt _ (List.getElem_mem _)⟩

                                      have h_colMap_at_cIdx : ∀ j : Fin rVal,
                                          khVec65536Get colMap (cIdx j).val = j.val + 1 := by
                                        intro j
                                        have h := hcm_inside j.val (hpc_len.symm ▸ j.isLt)
                                        simpa [cIdx] using h

                                      have h_cIdx_inj : Function.Injective cIdx := by
                                        intro j1 j2 heq
                                        have h1 := h_colMap_at_cIdx j1
                                        have h2 := h_colMap_at_cIdx j2
                                        rw [heq] at h1
                                        apply Fin.ext
                                        omega

                                      have h_colMap_lookup : ∀ origC < nSrc,
                                          (khVec65536Get colMap origC = 0 ∧ ∀ j : Fin rVal, origC ≠ (cIdx j).val) ∨
                                          (∃ j : Fin rVal, origC = (cIdx j).val ∧
                                            khVec65536Get colMap origC = j.val + 1) := by
                                        intro origC horig
                                        by_cases hmem : origC ∈ pivCols
                                        · obtain ⟨k, hk, hget_eq⟩ := List.mem_iff_getElem.mp hmem
                                          let j : Fin rVal := ⟨k, hpc_len ▸ hk⟩
                                          right
                                          refine ⟨j, hget_eq.symm, ?_⟩
                                          rw [← hget_eq]
                                          exact h_colMap_at_cIdx j
                                        · left
                                          refine ⟨?_, ?_⟩
                                          · rw [hcm_outside origC horig hmem, hv0_get]
                                          · intro j heq
                                            apply hmem
                                            rw [heq]
                                            exact List.getElem_mem _

                                      have h_subRows_eq : subRows =
                                          pivRows.map (fun idx => (khTrieGet byTgt idx).getD []) :=
                                        hEval pivRows h_pr_lt

                                      have h_subRows_len : subRows.length = rVal := Nat.beq_eq.mp hb_sub

                                      have h_subRow_at : ∀ i : Fin rVal,
                                          subRows[i.val]'(h_subRows_len.symm ▸ i.isLt) =
                                            (khTrieGet byTgt (rIdx i).val).getD [] := by
                                        intro i
                                        simp [h_subRows_eq, rIdx]

                                      let M (i j : Fin rVal) : ℤ :=
                                        rowScaledEntry (subRows[i.val]'(h_subRows_len.symm ▸ i.isLt)) (cIdx j).val

                                      
                                      let validGf3 (b1 b2 : ℕ) : Prop :=
                                        (∀ m : ℕ, ¬(b1.testBit m = true ∧ b2.testBit m = true)) ∧
                                        (∀ m : ℕ, rVal ≤ m → b1.testBit m = false ∧ b2.testBit m = false)

                                      let decodeGf3 (b1 b2 : ℕ) : Fin rVal → ZMod 3 :=
                                        fun j =>
                                          (if b1.testBit j.val then (1 : ZMod 3) else 0) +
                                          (if b2.testBit j.val then (2 : ZMod 3) else 0)

                                      have h_valid_zero : validGf3 0 0 := by
                                        refine ⟨fun m ⟨h, _⟩ => by simp at h, fun m _ => ⟨by simp, by simp⟩⟩

                                      have h_decode_zero : decodeGf3 0 0 = 0 := by
                                        ext j; simp [decodeGf3]

                                      have h_addBits_vec : ∀ (a1 a2 b1 b2 : ℕ),
                                          validGf3 a1 a2 → validGf3 b1 b2 →
                                          let c := khGf3AddBits a1 a2 b1 b2
                                          validGf3 c.1 c.2 ∧
                                          decodeGf3 c.1 c.2 = decodeGf3 a1 a2 + decodeGf3 b1 b2 := by
                                        intro a1 a2 b1 b2 ha hb
                                        refine ⟨⟨?_, ?_⟩, ?_⟩
                                        · intro m
                                          exact ((h_gf3AddBits_spec a1 a2 b1 b2 m).2 (ha.1 m) (hb.1 m)).1
                                        · intro m hm
                                          obtain ⟨ha1, ha2⟩ := ha.2 m hm
                                          obtain ⟨hb1, hb2⟩ := hb.2 m hm
                                          exact (h_gf3AddBits_spec a1 a2 b1 b2 m).1 ⟨ha1, ha2, hb1, hb2⟩
                                        · ext j
                                          simp only [decodeGf3, Pi.add_apply]
                                          exact ((h_gf3AddBits_spec a1 a2 b1 b2 j.val).2 (ha.1 j.val) (hb.1 j.val)).2

                                      have h_swap_vec : ∀ (b1 b2 : ℕ),
                                          validGf3 b1 b2 →
                                          validGf3 b2 b1 ∧ decodeGf3 b2 b1 = (2 : ZMod 3) • decodeGf3 b1 b2 := by
                                        intro b1 b2 hb
                                        refine ⟨⟨fun m ⟨h2, h1⟩ => hb.1 m ⟨h1, h2⟩,
                                                  fun m hm => ⟨(hb.2 m hm).2, (hb.2 m hm).1⟩⟩, ?_⟩
                                        ext j
                                        simp only [decodeGf3, Pi.smul_apply, smul_eq_mul]
                                        generalize b1.testBit j.val = x1
                                        generalize b2.testBit j.val = x2
                                        cases x1 <;> cases x2 <;> decide

                                      
                                      let packStep (bp : ℕ × ℕ) (entry : ℕ × KhFrac) : ℕ × ℕ :=
                                        match bp, entry with
                                        | (b1, b2), (origC, kf) =>
                                            let j1 := khVec65536Get colMap origC
                                            match Nat.beq j1 0 with
                                            | true => (b1, b2)
                                            | false =>
                                                let j := Nat.sub j1 1
                                                let v := khGf3EntryVal kf
                                                match Nat.beq v 1 with
                                                | true => (Nat.lor b1 (Nat.shiftLeft 1 j), b2)
                                                | false =>
                                                    match Nat.beq v 2 with
                                                    | true => (b1, Nat.lor b2 (Nat.shiftLeft 1 j))
                                                    | false => (b1, b2)

                                      have h_testBit_one_sh : ∀ (k m : ℕ),
                                          (Nat.shiftLeft 1 k).testBit m = decide (k = m) := by
                                        intro k m
                                        have h2 : Nat.shiftLeft 1 k = 2 ^ k := by
                                          change 1 <<< k = 2 ^ k; rw [Nat.shiftLeft_eq, one_mul]
                                        rw [h2, Nat.testBit_two_pow]

                                      have h_packFold : ∀ (es : List (ℕ × KhFrac)) (b1 b2 : ℕ),
                                          (es.map Prod.fst).Nodup →
                                          (∀ p ∈ es, p.1 < nSrc ∧ (p.2.2.2 = 1 ∨ p.2.2.2 = 2)) →
                                          validGf3 b1 b2 →
                                          (∀ j : Fin rVal, (cIdx j).val ∈ es.map Prod.fst →
                                            b1.testBit j.val = false ∧ b2.testBit j.val = false) →
                                          let bp' := es.foldl packStep (b1, b2)
                                          validGf3 bp'.1 bp'.2 ∧
                                          ∀ j : Fin rVal,
                                            decodeGf3 bp'.1 bp'.2 j =
                                              if (cIdx j).val ∈ es.map Prod.fst then
                                                2 * (Int.cast (rowScaledEntry es (cIdx j).val) : ZMod 3)
                                              else
                                                decodeGf3 b1 b2 j := by
                                        intro es
                                        induction es with
                                        | nil =>
                                            intro b1 b2 _ _ hv _
                                            exact ⟨hv, fun j => by simp⟩
                                        | cons hd rest ih =>
                                            rcases hd with ⟨origC, kf⟩
                                            intro b1 b2 hnod hp_ok hv hfresh
                                            rw [List.map_cons, List.nodup_cons] at hnod
                                            obtain ⟨horig_not, hnod_rest⟩ := hnod
                                            dsimp only at horig_not
                                            obtain ⟨horig_lt, hkf_den⟩ := hp_ok (origC, kf) List.mem_cons_self
                                            have hrest_ok : ∀ p ∈ rest, p.1 < nSrc ∧ (p.2.2.2 = 1 ∨ p.2.2.2 = 2) :=
                                              fun p hp => hp_ok p (List.mem_cons_of_mem _ hp)
                                            simp only [List.foldl_cons]
                                            rcases h_colMap_lookup origC horig_lt with ⟨hcm0, hall_ne⟩ | ⟨j0, horig_eq, hcm_j0⟩
                                            · have hstep : packStep (b1, b2) (origC, kf) = (b1, b2) := by
                                                dsimp only [packStep]
                                                rw [hcm0]
                                              rw [hstep]
                                              have hfresh_rest : ∀ j : Fin rVal, (cIdx j).val ∈ rest.map Prod.fst →
                                                  b1.testBit j.val = false ∧ b2.testBit j.val = false :=
                                                fun j hj => hfresh j (List.mem_cons_of_mem _ hj)
                                              obtain ⟨hv', hdec'⟩ := ih b1 b2 hnod_rest hrest_ok hv hfresh_rest
                                              refine ⟨hv', fun j => ?_⟩
                                              rw [hdec' j]
                                              have hj_ne : (cIdx j).val ≠ origC := (hall_ne j).symm
                                              have hmem_iff : (cIdx j).val ∈ (origC :: rest.map Prod.fst) ↔
                                                  (cIdx j).val ∈ rest.map Prod.fst := by
                                                simp [hj_ne]
                                              simp only [List.map_cons, hmem_iff, h_rowScaled_cons, hj_ne, ↓reduceIte]
                                            · obtain ⟨hv_lt3, hv_mod3⟩ := h_gf3Entry kf hkf_den
                                              obtain ⟨hb1_j0, hb2_j0⟩ :=
                                                hfresh j0 (horig_eq ▸ List.mem_cons_self)
                                              set bp1 := packStep (b1, b2) (origC, kf)
                                              have hbp1_spec :
                                                  validGf3 bp1.1 bp1.2 ∧
                                                  decodeGf3 bp1.1 bp1.2 j0 =
                                                    2 * (Int.cast (khScaleFracInt kf) : ZMod 3) ∧
                                                  (∀ m : ℕ, m ≠ j0.val →
                                                    bp1.1.testBit m = b1.testBit m ∧
                                                    bp1.2.testBit m = b2.testBit m) := by
                                                have hj1_nz : Nat.beq (j0.val + 1) 0 = false := rfl
                                                have hj_sub : Nat.sub (j0.val + 1) 1 = j0.val := by
                                                  change (j0.val + 1) - 1 = j0.val; omega
                                                have hbp1_eq : bp1 =
                                                    let v := khGf3EntryVal kf
                                                    match Nat.beq v 1 with
                                                    | true => (Nat.lor b1 (Nat.shiftLeft 1 j0.val), b2)
                                                    | false =>
                                                        match Nat.beq v 2 with
                                                        | true => (b1, Nat.lor b2 (Nat.shiftLeft 1 j0.val))
                                                        | false => (b1, b2) := by
                                                  dsimp only [bp1, packStep]
                                                  rw [hcm_j0, hj1_nz, hj_sub]
                                                rw [hbp1_eq, ← hv_mod3]
                                                set v := khGf3EntryVal kf
                                                interval_cases v
                                                · dsimp only
                                                  refine ⟨hv, ?_, fun _ _ => ⟨rfl, rfl⟩⟩
                                                  simp [decodeGf3, hb1_j0, hb2_j0]
                                                · dsimp only
                                                  have htb1 : ∀ m : ℕ, (Nat.lor b1 (Nat.shiftLeft 1 j0.val)).testBit m =
                                                      (b1.testBit m || decide (j0.val = m)) := by
                                                    intro m
                                                    change (b1 ||| Nat.shiftLeft 1 j0.val).testBit m = _
                                                    rw [Nat.testBit_or, h_testBit_one_sh]
                                                  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
                                                  · intro m
                                                    rw [htb1 m]
                                                    by_cases hm : j0.val = m
                                                    · subst hm; simp [hb2_j0]
                                                    · simp [hm, hv.1 m]
                                                  · intro m hm
                                                    rw [htb1 m, decide_eq_false (by omega), Bool.or_false]
                                                    exact hv.2 m hm
                                                  · dsimp only [decodeGf3]
                                                    rw [htb1 j0.val]
                                                    simp [hb2_j0]
                                                  · intro m hm
                                                    rw [htb1 m, decide_eq_false (Ne.symm hm), Bool.or_false]
                                                    exact ⟨rfl, rfl⟩
                                                · dsimp only
                                                  have htb2 : ∀ m : ℕ, (Nat.lor b2 (Nat.shiftLeft 1 j0.val)).testBit m =
                                                      (b2.testBit m || decide (j0.val = m)) := by
                                                    intro m
                                                    change (b2 ||| Nat.shiftLeft 1 j0.val).testBit m = _
                                                    rw [Nat.testBit_or, h_testBit_one_sh]
                                                  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
                                                  · intro m
                                                    rw [htb2 m]
                                                    by_cases hm : j0.val = m
                                                    · subst hm; simp [hb1_j0]
                                                    · simp [hm, hv.1 m]
                                                  · intro m hm
                                                    rw [htb2 m, decide_eq_false (by omega), Bool.or_false]
                                                    exact hv.2 m hm
                                                  · dsimp only [decodeGf3]
                                                    rw [htb2 j0.val]
                                                    simp [hb1_j0]
                                                  · intro m hm
                                                    rw [htb2 m, decide_eq_false (Ne.symm hm), Bool.or_false]
                                                    exact ⟨rfl, rfl⟩
                                              obtain ⟨hbp1_v, hbp1_j0, hbp1_other⟩ := hbp1_spec
                                              have hfresh_rest : ∀ j : Fin rVal, (cIdx j).val ∈ rest.map Prod.fst →
                                                  bp1.1.testBit j.val = false ∧ bp1.2.testBit j.val = false := by
                                                intro j hj_in
                                                have hj_ne_j0 : j ≠ j0 := by
                                                  intro he
                                                  subst he
                                                  exact horig_not (horig_eq.symm ▸ hj_in)
                                                have hjval_ne : j.val ≠ j0.val :=
                                                  fun hv_eq => hj_ne_j0 (Fin.ext hv_eq)
                                                obtain ⟨ho1, ho2⟩ := hbp1_other j.val hjval_ne
                                                rw [ho1, ho2]
                                                exact hfresh j (List.mem_cons_of_mem _ hj_in)
                                              obtain ⟨hv_end, hdec_end⟩ :=
                                                ih bp1.1 bp1.2 hnod_rest hrest_ok hbp1_v hfresh_rest
                                              refine ⟨hv_end, fun j => ?_⟩
                                              rw [hdec_end j]
                                              by_cases hjj0 : j = j0
                                              · subst hjj0
                                                rw [← horig_eq, hbp1_j0]
                                                simp only [List.map_cons, horig_not, List.mem_cons_self,
                                                  ↓reduceIte, h_rowScaled_cons]
                                              · have hc_ne : (cIdx j).val ≠ origC := by
                                                  rw [horig_eq]
                                                  exact fun he => hjj0 (h_cIdx_inj (Fin.ext he))
                                                have hmem_iff : (cIdx j).val ∈ (origC :: rest.map Prod.fst) ↔
                                                    (cIdx j).val ∈ rest.map Prod.fst := by
                                                  simp [hc_ne]
                                                have hjval_ne : j.val ≠ j0.val :=
                                                  fun hv_eq => hjj0 (Fin.ext hv_eq)
                                                obtain ⟨ho1, ho2⟩ := hbp1_other j.val hjval_ne
                                                have hdec_eq : decodeGf3 bp1.1 bp1.2 j = decodeGf3 b1 b2 j := by
                                                  simp [decodeGf3, ho1, ho2]
                                                simp only [List.map_cons, hmem_iff, h_rowScaled_cons,
                                                  hc_ne, ↓reduceIte, hdec_eq]

                                      
                                      let wRowGf3 (k : Fin rVal) : Fin rVal → ZMod 3 :=
                                        fun j => 2 * (Int.cast (M k j) : ZMod 3)
                                      let S_span : Submodule (ZMod 3) (Fin rVal → ZMod 3) :=
                                        Submodule.span (ZMod 3) (Set.range wRowGf3)

                                      
                                      have h_reduceRow : ∀ (i : ℕ) (hi : i < rVal)
                                          (basis : KhVec65536 (ℕ × ℕ)),
                                          (∀ k < i,
                                            let bp := khVec65536Get basis k
                                            validGf3 bp.1 bp.2 ∧ decodeGf3 bp.1 bp.2 ∈ S_span) →
                                          ∀ (fuel b1 b2 out1 out2 : ℕ),
                                            validGf3 b1 b2 →
                                            decodeGf3 b1 b2 ∈ S_span →
                                            khGf3ReduceSubmatRow i basis fuel b1 b2 = some (out1, out2) →
                                            validGf3 out1 out2 ∧
                                            decodeGf3 out1 out2 ∈ S_span ∧
                                            decodeGf3 out1 out2 ⟨i, hi⟩ = 1 ∧
                                            (∀ j : Fin rVal, j.val < i → decodeGf3 out1 out2 j = 0) := by
                                        intro i hi basis hbasis fuel
                                        induction fuel with
                                        | zero =>
                                            intro b1 b2 out1 out2 _ _ hred
                                            dsimp only [khGf3ReduceSubmatRow] at hred
                                            cases hred
                                        | succ fuel ih =>
                                            intro b1 b2 out1 out2 hvb hmemS hred
                                            dsimp only [khGf3ReduceSubmatRow] at hred
                                            cases hnz0 : Nat.beq (Nat.lor b1 b2) 0 with
                                            | true => rw [hnz0] at hred; cases hred
                                            | false =>
                                                rw [hnz0] at hred
                                                dsimp only at hred
                                                have hnz_ne : Nat.lor b1 b2 ≠ 0 := by
                                                  intro he0
                                                  rw [he0] at hnz0; cases hnz0
                                                have hex15 : ∃ m < 2 ^ 15, (Nat.lor b1 b2).testBit m = true := by
                                                  by_contra hno
                                                  apply hnz_ne
                                                  apply Nat.eq_of_testBit_eq
                                                  intro m
                                                  simp only [Nat.zero_testBit]
                                                  by_cases hm15 : m < 2 ^ 15
                                                  · cases htb : (Nat.lor b1 b2).testBit m with
                                                    | false => rfl
                                                    | true => exact absurd ⟨m, hm15, htb⟩ hno
                                                  · have hmr : rVal ≤ m := by omega
                                                    obtain ⟨hb1f, hb2f⟩ := hvb.2 m hmr
                                                    change (b1 ||| b2).testBit m = false
                                                    rw [Nat.testBit_or, hb1f, hb2f]
                                                    rfl
                                                set lsb := khCtzBin 15 (Nat.lor b1 b2) 0
                                                obtain ⟨j0, _, hlsb_eq, hnz_lsb, hnz_min⟩ :=
                                                  h_ctzBin 15 (Nat.lor b1 b2) 0 hex15
                                                rw [Nat.zero_add] at hlsb_eq
                                                cases hbi : Nat.beq lsb i with
                                                | true =>
                                                    rw [hbi] at hred
                                                    dsimp only at hred
                                                    have hj0_i : j0 = i := hlsb_eq.symm.trans (Nat.beq_eq.mp hbi)
                                                    rw [hj0_i] at hnz_lsb hnz_min
                                                    have h_zero_lt : ∀ j : Fin rVal, j.val < i →
                                                        b1.testBit j.val = false ∧ b2.testBit j.val = false := by
                                                      intro j hji
                                                      have h := hnz_min j.val hji
                                                      change (b1 ||| b2).testBit j.val = false at h
                                                      rw [Nat.testBit_or, Bool.or_eq_false_iff] at h
                                                      exact h
                                                    rw [h_testBitFast b2 i] at hred
                                                    cases hb2i : b2.testBit i with
                                                    | true =>
                                                        rw [hb2i, h_reifyPairPing] at hred
                                                        injection hred with hp_eq
                                                        have ho1 : b2 = out1 := congrArg Prod.fst hp_eq
                                                        have ho2 : b1 = out2 := congrArg Prod.snd hp_eq
                                                        subst ho1 ho2
                                                        have hb1i : b1.testBit i = false := by
                                                          cases h1 : b1.testBit i with
                                                          | false => rfl
                                                          | true => exact absurd ⟨h1, hb2i⟩ (hvb.1 i)
                                                        obtain ⟨hvs, hdecs⟩ := h_swap_vec b1 b2 hvb
                                                        refine ⟨hvs, hdecs ▸ S_span.smul_mem 2 hmemS, ?_, ?_⟩
                                                        · simp [decodeGf3, hb2i, hb1i]
                                                        · intro j hji
                                                          obtain ⟨h1j, h2j⟩ := h_zero_lt j hji
                                                          simp [decodeGf3, h1j, h2j]
                                                    | false =>
                                                        rw [hb2i, h_reifyPairPing] at hred
                                                        injection hred with hp_eq
                                                        have ho1 : b1 = out1 := congrArg Prod.fst hp_eq
                                                        have ho2 : b2 = out2 := congrArg Prod.snd hp_eq
                                                        subst ho1 ho2
                                                        have hb1i : b1.testBit i = true := by
                                                          change (b1 ||| b2).testBit i = true at hnz_lsb
                                                          rw [Nat.testBit_or, hb2i, Bool.or_false] at hnz_lsb
                                                          exact hnz_lsb
                                                        refine ⟨hvb, hmemS, ?_, ?_⟩
                                                        · simp [decodeGf3, hb1i, hb2i]
                                                        · intro j hji
                                                          obtain ⟨h1j, h2j⟩ := h_zero_lt j hji
                                                          simp [decodeGf3, h1j, h2j]
                                                | false =>
                                                    rw [hbi] at hred
                                                    dsimp only at hred
                                                    cases hble : Nat.ble (Nat.add lsb 1) i with
                                                    | false => rw [hble] at hred; cases hred
                                                    | true =>
                                                        rw [hble] at hred
                                                        dsimp only at hred
                                                        have hlsb_lt : lsb < i := by
                                                          have hle : lsb + 1 ≤ i := Nat.ble_eq.mp hble
                                                          omega
                                                        obtain ⟨hvp, hmemp⟩ := hbasis lsb hlsb_lt
                                                        rcases hpb : khVec65536Get basis lsb with ⟨pb1, pb2⟩
                                                        rw [hpb] at hvp hmemp hred
                                                        dsimp only at hvp hmemp hred
                                                        cases htb_b1 : khTestBitFast b1 lsb with
                                                        | true =>
                                                            rw [htb_b1] at hred
                                                            dsimp only at hred
                                                            obtain ⟨hv_sw, hdec_sw⟩ := h_swap_vec pb1 pb2 hvp
                                                            obtain ⟨hv_add, hdec_add⟩ :=
                                                              h_addBits_vec b1 b2 pb2 pb1 hvb hv_sw
                                                            rcases hadd : khGf3AddBits b1 b2 pb2 pb1 with ⟨nb1, nb2⟩
                                                            rw [hadd] at hv_add hdec_add hred
                                                            dsimp only at hv_add hdec_add hred
                                                            rw [h_pingNat nb1, h_pingNat nb2] at hred
                                                            dsimp only at hred
                                                            have hmem_add : decodeGf3 nb1 nb2 ∈ S_span := by
                                                              rw [hdec_add, hdec_sw]
                                                              exact S_span.add_mem hmemS (S_span.smul_mem 2 hmemp)
                                                            exact ih nb1 nb2 out1 out2 hv_add hmem_add hred
                                                        | false =>
                                                            rw [htb_b1] at hred
                                                            dsimp only at hred
                                                            obtain ⟨hv_add, hdec_add⟩ :=
                                                              h_addBits_vec b1 b2 pb1 pb2 hvb hvp
                                                            rcases hadd : khGf3AddBits b1 b2 pb1 pb2 with ⟨nb1, nb2⟩
                                                            rw [hadd] at hv_add hdec_add hred
                                                            dsimp only at hv_add hdec_add hred
                                                            rw [h_pingNat nb1, h_pingNat nb2] at hred
                                                            dsimp only at hred
                                                            have hmem_add : decodeGf3 nb1 nb2 ∈ S_span := by
                                                              rw [hdec_add]
                                                              exact S_span.add_mem hmemS hmemp
                                                            exact ih nb1 nb2 out1 out2 hv_add hmem_add hred

                                      
                                      have h_elimLoop : ∀ (rs : List (List (ℕ × KhFrac)))
                                          (idx : ℕ) (basis : KhVec65536 (ℕ × ℕ)),
                                          (hlen : idx + rs.length = rVal) →
                                          (∀ (ofs : ℕ) (hofs : ofs < rs.length),
                                            rs[ofs]'hofs = subRows[idx + ofs]'(by rw [h_subRows_len]; omega)) →
                                          (∀ (k : ℕ) (hk : k < idx),
                                            let bp := khVec65536Get basis k
                                            validGf3 bp.1 bp.2 ∧
                                            decodeGf3 bp.1 bp.2 ∈ S_span ∧
                                            decodeGf3 bp.1 bp.2 ⟨k, by omega⟩ = 1 ∧
                                            (∀ j : Fin rVal, j.val < k → decodeGf3 bp.1 bp.2 j = 0)) →
                                          khCheckGf3SubmatFullRank.elimLoop nSrc colMap idx rs basis = true →
                                          (∀ (ofs : ℕ) (hofs : ofs < rs.length),
                                            ((rs[ofs]'hofs).map Prod.fst).Nodup ∧
                                            (∀ p ∈ rs[ofs]'hofs, p.1 < nSrc ∧ (p.2.2.2 = 1 ∨ p.2.2.2 = 2))) ∧
                                          ∃ basisFinal : KhVec65536 (ℕ × ℕ),
                                            ∀ k : Fin rVal,
                                              let bp := khVec65536Get basisFinal k.val
                                              decodeGf3 bp.1 bp.2 ∈ S_span ∧
                                              decodeGf3 bp.1 bp.2 k = 1 ∧
                                              (∀ j : Fin rVal, j < k → decodeGf3 bp.1 bp.2 j = 0) := by
                                        intro rs
                                        induction rs with
                                        | nil =>
                                            intro idx basis hlen _ hbasis _
                                            simp only [List.length_nil, Nat.add_zero] at hlen
                                            refine ⟨(fun _ hofs => nomatch hofs), ⟨basis, fun k => ?_⟩⟩
                                            have hk_idx : k.val < idx := hlen.symm ▸ k.isLt
                                            obtain ⟨_, hmem, hdiag, hlow⟩ := hbasis k.val hk_idx
                                            exact ⟨hmem, hdiag, fun j hjk => hlow j hjk⟩
                                        | cons row rest ih =>
                                            intro idx basis hlen hrs_eq hbasis hel
                                            simp only [List.length_cons] at hlen
                                            have hidx_lt : idx < rVal := by omega
                                            dsimp only [khCheckGf3SubmatFullRank.elimLoop] at hel
                                            cases hokRow : (khIsStrictIncBelow nSrc (sortNatListFast (row.map Prod.fst)) &&
                                                row.all (fun p => match p with
                                                  | (_, (_, cn, cd)) => !Nat.beq cn 0 && (Nat.beq cd 1 || Nat.beq cd 2))) with
                                            | false => rw [hokRow] at hel; cases hel
                                            | true =>
                                                rw [hokRow] at hel
                                                dsimp only at hel
                                                have ⟨hinc_r, hall_r⟩ := (Bool.and_eq_true _ _).mp hokRow
                                                obtain ⟨hrow_lt_map, hrow_nod⟩ :=
                                                  h_strictInc_sort nSrc (row.map Prod.fst) hinc_r
                                                have hrow_p : ∀ p ∈ row, p.1 < nSrc ∧ (p.2.2.2 = 1 ∨ p.2.2.2 = 2) := by
                                                  intro p hp
                                                  refine ⟨hrow_lt_map p.1 (List.mem_map_of_mem hp), ?_⟩
                                                  have hp_ok := List.all_eq_true.mp hall_r p hp
                                                  rcases p with ⟨_, _, cn, cd⟩
                                                  dsimp only at hp_ok ⊢
                                                  rcases (Bool.or_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hp_ok).2 with h1 | h2
                                                  · exact Or.inl (Nat.beq_eq.mp h1)
                                                  · exact Or.inr (Nat.beq_eq.mp h2)
                                                rw [h_foldlOpt_id (khReifyPair khPingBigNat khPingBigNat) h_reifyPairPing] at hel
                                                have h_foldl_ext : ∀ (f g : (ℕ × ℕ) → (ℕ × KhFrac) → (ℕ × ℕ)),
                                                    (∀ p e, f p e = g p e) →
                                                    ∀ (xs : List (ℕ × KhFrac)) (init : ℕ × ℕ),
                                                      xs.foldl f init = xs.foldl g init := by
                                                  intro f g hfg xs
                                                  induction xs with
                                                  | nil => intro _; rfl
                                                  | cons e es ihe =>
                                                      intro init
                                                      simp only [List.foldl_cons, hfg init e, ihe]
                                                rw [h_foldl_ext _ packStep (by
                                                  rintro ⟨b1, b2⟩ ⟨origC, kf⟩
                                                  dsimp only [packStep]
                                                  cases Nat.beq (khVec65536Get colMap origC) 0
                                                  · cases Nat.beq (khGf3EntryVal kf) 1
                                                    · cases Nat.beq (khGf3EntryVal kf) 2 <;> rfl
                                                    · rfl
                                                  · rfl) row (0, 0)] at hel
                                                obtain ⟨hpack_v, hpack_dec⟩ :=
                                                  h_packFold row 0 0 hrow_nod hrow_p h_valid_zero
                                                    (fun _ _ => ⟨by simp, by simp⟩)
                                                rcases hbp0 : row.foldl packStep (0, 0) with ⟨b1, b2⟩
                                                rw [hbp0] at hpack_v hpack_dec hel
                                                dsimp only at hpack_v hpack_dec hel
                                                have hrow_sub : row = subRows[idx]'(by rw [h_subRows_len]; omega) := by
                                                  have h0 := hrs_eq 0 (by simp)
                                                  simp only [List.getElem_cons_zero, Nat.add_zero] at h0
                                                  exact h0
                                                have hdec_eq_w : decodeGf3 b1 b2 = wRowGf3 ⟨idx, hidx_lt⟩ := by
                                                  ext j
                                                  rw [hpack_dec j]
                                                  by_cases hj_in : (cIdx j).val ∈ row.map Prod.fst
                                                  · simp only [hj_in, ↓reduceIte, wRowGf3, M, ← hrow_sub]
                                                  · have hr0_val : rowScaledEntry row (cIdx j).val = 0 :=
                                                      h_rowScaled_not_mem row (cIdx j).val hj_in
                                                    simp only [hj_in, ↓reduceIte, h_decode_zero, Pi.zero_apply,
                                                      wRowGf3, M, ← hrow_sub, hr0_val, Int.cast_zero, mul_zero]
                                                have hmem_b : decodeGf3 b1 b2 ∈ S_span := by
                                                  rw [hdec_eq_w]
                                                  exact Submodule.subset_span ⟨⟨idx, hidx_lt⟩, rfl⟩
                                                cases hred : khGf3ReduceSubmatRow idx basis (Nat.add idx 1) b1 b2 with
                                                | none => rw [hred] at hel; cases hel
                                                | some normP =>
                                                    rw [hred, h_rNat_eq (Nat.add idx 1)] at hel
                                                    dsimp only at hel
                                                    rcases normP with ⟨nb1, nb2⟩
                                                    cases hset_b : khVec65536SetOpt
                                                        (khReifyPair khPingBigNat khPingBigNat) basis idx (nb1, nb2) with
                                                    | none => rw [hset_b] at hel; cases hel
                                                    | some basis' =>
                                                        rw [hset_b] at hel
                                                        dsimp only at hel
                                                        obtain ⟨hv_nb, hmem_nb, hdiag_nb, hlow_nb⟩ :=
                                                          h_reduceRow idx hidx_lt basis
                                                            (fun k hk => ⟨(hbasis k hk).1, (hbasis k hk).2.1⟩)
                                                            (Nat.add idx 1) b1 b2 nb1 nb2 hpack_v hmem_b hred
                                                        have hget_b' := h_vec65536Set
                                                          (khReifyPair khPingBigNat khPingBigNat) h_reifyPairPing
                                                          basis basis' idx (nb1, nb2) (by omega) hset_b
                                                        have hbasis' : ∀ (k : ℕ) (hk : k < Nat.add idx 1),
                                                            let bp := khVec65536Get basis' k
                                                            validGf3 bp.1 bp.2 ∧
                                                            decodeGf3 bp.1 bp.2 ∈ S_span ∧
                                                            decodeGf3 bp.1 bp.2 ⟨k, by change k < idx + 1 at hk; omega⟩ = 1 ∧
                                                            (∀ j : Fin rVal, j.val < k → decodeGf3 bp.1 bp.2 j = 0) := by
                                                          intro k hk
                                                          change k < idx + 1 at hk
                                                          dsimp only
                                                          rw [hget_b' k (by omega)]
                                                          by_cases hki : k = idx
                                                          · subst hki
                                                            simp only [↓reduceIte]
                                                            exact ⟨hv_nb, hmem_nb, hdiag_nb, hlow_nb⟩
                                                          · simp only [hki, ↓reduceIte]
                                                            exact hbasis k (by omega)
                                                        have hrest_len : Nat.add idx 1 + rest.length = rVal := by
                                                          change (idx + 1) + rest.length = rVal; omega
                                                        have hrest_eq : ∀ (ofs : ℕ) (hofs : ofs < rest.length),
                                                            rest[ofs]'hofs = subRows[Nat.add idx 1 + ofs]'(by
                                                              change (idx + 1) + ofs < subRows.length; omega) := by
                                                          intro ofs hofs
                                                          have h1 := hrs_eq (ofs + 1) (by simp; omega)
                                                          have hidx_add : idx + (ofs + 1) = Nat.add idx 1 + ofs := by
                                                            change idx + (ofs + 1) = (idx + 1) + ofs; omega
                                                          simpa [hidx_add] using h1
                                                        obtain ⟨hrest_rows, basisFinal, hbf⟩ :=
                                                          ih (Nat.add idx 1) basis' hrest_len hrest_eq hbasis' hel
                                                        refine ⟨?_, ⟨basisFinal, hbf⟩⟩
                                                        intro ofs hofs
                                                        cases ofs with
                                                        | zero =>
                                                            simp only [List.getElem_cons_zero]
                                                            exact ⟨hrow_nod, hrow_p⟩
                                                        | succ ofs' =>
                                                            simp only [List.length_cons] at hofs
                                                            exact hrest_rows ofs' (by omega)

                                      obtain ⟨h_subRows_ok, basisFinal, hbf⟩ :=
                                        h_elimLoop subRows 0 vZeroPair
                                          (by simp [h_subRows_len])
                                          (fun ofs hofs => by simp)
                                          (fun _ hk => by omega)
                                          h_el

                                      
                                      refine ⟨rIdx, cIdx, M, ?_, ?_⟩
                                      · intro i u
                                        let uEmb : Fin nSrc → ℚ :=
                                          fun k => ∑ j : Fin rVal, if k = cIdx j then u j else 0
                                        change khEvalTrieMat nSrc nDst byTgt uEmb (rIdx i) =
                                          (1 / 2 : ℚ) * ∑ j : Fin rVal, Int.cast (M i j) * u j
                                        unfold khEvalTrieMat
                                        rw [← h_subRow_at i]
                                        obtain ⟨hi_nod, hi_p⟩ := h_subRows_ok i.val (h_subRows_len.symm ▸ i.isLt)
                                        rw [h_rowEval_eq nSrc (subRows[i.val]'(h_subRows_len.symm ▸ i.isLt)) uEmb hi_nod
                                          (fun p hp => (hi_p p hp).1) (fun p hp => (hi_p p hp).2)]
                                        congr 1
                                        dsimp only [uEmb]

                                        have h_expand : ∀ k : Fin nSrc,
                                            Int.cast (rowScaledEntry (subRows[i.val]'(h_subRows_len.symm ▸ i.isLt)) k.val) *
                                              (∑ j : Fin rVal, if k = cIdx j then u j else 0) =
                                            ∑ j : Fin rVal,
                                              if k = cIdx j then Int.cast (M i j) * u j else 0 := by
                                          intro k
                                          rw [Finset.mul_sum]
                                          refine Finset.sum_congr rfl (fun j _ => ?_)
                                          by_cases hkc : k = cIdx j
                                          · subst hkc
                                            simp only [↓reduceIte, M]
                                          · simp only [hkc, ↓reduceIte, mul_zero]
                                        simp_rw [h_expand]
                                        rw [Finset.sum_comm]
                                        refine Finset.sum_congr rfl (fun j _ => ?_)
                                        rw [Finset.sum_ite_eq' Finset.univ (cIdx j)]
                                        simp

                                      
                                      · let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
                                        let uVec (i : Fin rVal) : Fin rVal → ZMod 3 :=
                                          let bp := khVec65536Get basisFinal i.val
                                          decodeGf3 bp.1 bp.2
                                        have hu_indep : LinearIndependent (ZMod 3) uVec := by
                                          rw [Fintype.linearIndependent_iff]
                                          intro c hc
                                          by_contra hnot_all
                                          have hex_nz : ∃ i0 : Fin rVal, c i0 ≠ 0 := by
                                            by_contra hall_z
                                            exact hnot_all (fun i => Classical.not_not.mp (fun hci => hall_z ⟨i, hci⟩))
                                          obtain ⟨i0, hi0_nz⟩ := hex_nz
                                          let supp : Finset (Fin rVal) :=
                                            Finset.univ.filter (fun i : Fin rVal => c i ≠ 0)
                                          have hsupp_ne : supp.Nonempty :=
                                            ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0_nz⟩⟩
                                          let m : Fin rVal := supp.min' hsupp_ne
                                          have hm_mem : m ∈ supp := Finset.min'_mem supp hsupp_ne
                                          have hcm_nz : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
                                          have hval_m : (∑ i : Fin rVal, c i • uVec i) m = 0 := by
                                            rw [hc]; rfl
                                          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval_m
                                          rw [Finset.sum_eq_single m] at hval_m
                                          · dsimp only [uVec] at hval_m
                                            rw [(hbf m).2.1, mul_one] at hval_m
                                            exact hcm_nz hval_m
                                          · intro k _ hkm
                                            rcases lt_or_gt_of_ne hkm with hlt | hgt
                                            · have hk_zero : c k = 0 := by
                                                by_contra hck
                                                have hk_in : k ∈ supp :=
                                                  Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩
                                                exact not_le_of_gt hlt (Finset.min'_le supp k hk_in)
                                              rw [hk_zero, zero_mul]
                                            · dsimp only [uVec]
                                              rw [(hbf k).2.2 m hgt, mul_zero]
                                          · intro hnot; exact absurd (Finset.mem_univ m) hnot
                                        have hspan_le : Submodule.span (ZMod 3) (Set.range uVec) ≤ S_span := by
                                          rw [Submodule.span_le]
                                          rintro _ ⟨i, rfl⟩
                                          exact (hbf i).1
                                        have hcard_u : Fintype.card (Fin rVal) ≤
                                            Set.finrank (ZMod 3) (Set.range uVec) :=
                                          linearIndependent_iff_card_le_finrank_span.mp hu_indep
                                        have hcard_w : Fintype.card (Fin rVal) ≤
                                            Set.finrank (ZMod 3) (Set.range wRowGf3) :=
                                          le_trans hcard_u (Submodule.finrank_mono hspan_le)
                                        have hw_indep : LinearIndependent (ZMod 3) wRowGf3 :=
                                          linearIndependent_iff_card_le_finrank_span.mpr hcard_w
                                        rw [Fintype.linearIndependent_iff]
                                        intro c hc
                                        have hc_w : ∑ k : Fin rVal, c k • wRowGf3 k = 0 := by
                                          ext j
                                          have hj := congr_fun hc j
                                          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                                            Pi.zero_apply, wRowGf3] at hj ⊢
                                          have h2 : (2 : ZMod 3) * ∑ k : Fin rVal, c k * (Int.cast (M k j) : ZMod 3) = 0 := by
                                            rw [hj, mul_zero]
                                          rw [Finset.mul_sum] at h2
                                          convert h2 using 1
                                          refine Finset.sum_congr rfl (fun k _ => by ring)
                                        exact Fintype.linearIndependent_iff.mp hw_indep c hc_w

  
  
  
  rcases hMatch with ⟨h_n0, h_n1, h_n2, h_evalIn, h_evalOut⟩
  dsimp only [khCheckExactSubmatLazy] at hOk
  cases h_n1_zero : Nat.beq L.n1 0 with
  | true =>
      have hn1_0 : E.n1 = 0 := h_n1 ▸ Nat.beq_eq.mp h_n1_zero
      intro x _
      refine ⟨0, ?_⟩
      funext j
      exact absurd j.isLt (by omega)
  | false =>
      rw [h_n1_zero] at hOk
      dsimp only at hOk
      have ⟨h_okD2, h_ranks⟩ := (Bool.and_eq_true _ _).mp hOk
      cases hRankIn : khCheckGf3SubmatFullRank L.n0 L.n1 L.evalInRows pivInWords with
      | none => rw [hRankIn] at h_ranks; cases h_ranks
      | some rIn =>
          rw [hRankIn] at h_ranks
          cases hRankOut : khCheckGf3SubmatFullRank L.n1 L.n2 L.evalOutRows pivOutWords with
          | none => rw [hRankOut] at h_ranks; cases h_ranks
          | some rOut =>
              rw [hRankOut] at h_ranks
              dsimp only at h_ranks
              have hRankSum : rIn + rOut = E.n1 := by
                have h := Nat.beq_eq.mp h_ranks
                change rIn + rOut = L.n1 at h
                omega

              let mkTrieLin (nSrc nDst : ℕ) (byTgt : KhNatTrie (List (ℕ × KhFrac))) :
                  (Fin nSrc → ℚ) →ₗ[ℚ] (Fin nDst → ℚ) :=
                { toFun := khEvalTrieMat nSrc nDst byTgt
                  map_add' := fun u v => by
                    ext j
                    simp only [khEvalTrieMat, Pi.add_apply]
                    rw [← List.sum_map_add]
                    congr 1
                    refine List.map_congr_left (fun ⟨i, c⟩ _ => ?_)
                    split_ifs <;> ring
                  map_smul' := fun q u => by
                    ext j
                    simp only [khEvalTrieMat, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
                    rw [← List.sum_map_mul_left]
                    congr 1
                    refine List.map_congr_left (fun ⟨i, c⟩ _ => ?_)
                    split_ifs <;> ring }

              let T_in := mkTrieLin E.n0 E.n1 E.dInByTgt
              let T_out := mkTrieLin E.n1 E.n2 E.dOutByTgt

              have h_range_le_ker : LinearMap.range T_in ≤ LinearMap.ker T_out := by
                rintro _ ⟨y, rfl⟩
                rw [LinearMap.mem_ker]
                cases h_n02_zero : (Nat.beq L.n0 0 || Nat.beq L.n2 0) with
                | true =>
                    rcases (Bool.or_eq_true _ _).mp h_n02_zero with hb0 | hb2
                    · have hn0_0 : E.n0 = 0 := h_n0 ▸ Nat.beq_eq.mp hb0
                      have hTin0 : T_in y = 0 := by
                        ext j
                        simp only [T_in, mkTrieLin, LinearMap.coe_mk, AddHom.coe_mk,
                          khEvalTrieMat, Pi.zero_apply]
                        have hmap0 : (((khTrieGet E.dInByTgt j.val).getD []).map (fun (i, c) =>
                            if h : i < E.n0 then khFracToRat c * y ⟨i, h⟩ else 0)) =
                            ((khTrieGet E.dInByTgt j.val).getD []).map (fun _ => (0 : ℚ)) := by
                          refine List.map_congr_left (fun ⟨i, c⟩ _ => ?_)
                          have hnot : ¬ (i < E.n0) := by omega
                          simp [hnot]
                        rw [hmap0, List.map_const', List.sum_replicate, nsmul_zero]
                      rw [hTin0, map_zero]
                    · have hn2_0 : E.n2 = 0 := h_n2 ▸ Nat.beq_eq.mp hb2
                      funext k
                      exact absurd k.isLt (by omega)
                | false =>
                    rw [h_n02_zero] at h_okD2
                    dsimp only at h_okD2
                    cases hPack : khPackInRowsSimd32 L.n0 L.n1
                        (L.evalInRows (khRangeOffset 0 L.n1)) with
                    | none => rw [hPack] at h_okD2; cases h_okD2
                    | some zp =>
                        rw [hPack] at h_okD2
                        rcases zp with ⟨z32, inVec⟩
                        dsimp only at h_okD2
                        exact h_d2_zero z32 inVec h_n0 h_n1 h_n2 h_evalIn h_evalOut hPack h_okD2 y

              rw [h_n0, h_n1] at hRankIn
              obtain ⟨rIdxIn, cIdxIn, MIn, hFacIn, hIndIn⟩ :=
                h_gf3_submat E.n0 E.n1 rIn E.dInByTgt L.evalInRows pivInWords h_evalIn hRankIn
              have h_rIn_le : rIn ≤ Module.finrank ℚ (LinearMap.range T_in) :=
                h_mod3_to_rat_finrank E.n0 E.n1 rIn T_in rIdxIn cIdxIn MIn hFacIn hIndIn

              rw [h_n1, h_n2] at hRankOut
              obtain ⟨rIdxOut, cIdxOut, MOut, hFacOut, hIndOut⟩ :=
                h_gf3_submat E.n1 E.n2 rOut E.dOutByTgt L.evalOutRows pivOutWords h_evalOut hRankOut
              have h_rOut_le : rOut ≤ Module.finrank ℚ (LinearMap.range T_out) :=
                h_mod3_to_rat_finrank E.n1 E.n2 rOut T_out rIdxOut cIdxOut MOut hFacOut hIndOut

              have h_le_dim :
                  Module.finrank ℚ (LinearMap.range T_in) ≤ Module.finrank ℚ (LinearMap.ker T_out) :=
                Submodule.finrank_mono h_range_le_ker

              have h_rn :
                  Module.finrank ℚ (LinearMap.range T_out) + Module.finrank ℚ (LinearMap.ker T_out) = E.n1 := by
                rw [LinearMap.finrank_range_add_finrank_ker T_out, Module.finrank_fin_fun ℚ]

              have h_dim_eq :
                  Module.finrank ℚ (LinearMap.range T_in) = Module.finrank ℚ (LinearMap.ker T_out) := by
                omega

              have h_sub_eq : LinearMap.range T_in = LinearMap.ker T_out :=
                Submodule.eq_of_le_of_finrank_eq h_range_le_ker h_dim_eq

              intro x hx
              have hx_ker : x ∈ LinearMap.ker T_out := hx
              rw [← h_sub_eq] at hx_ker
              exact hx_ker


theorem exact_of_pair_quantum_bounds (TL TR : KhTangleComplex) (hL_lo hL_hi : ℤ)
    (hOk : khCheckPairQBoundsBool TL TR hL_lo hL_hi = true) :
    (∀ q : ℤ, 12 ≤ q → KhThreeTermExact (khClosedPairThreeTerm TL hL_lo hL_hi TR q 1)) ∧
    (∀ q : ℤ, q ≤ -6 → KhThreeTermExact (khClosedPairThreeTerm TL hL_lo hL_hi TR q (-1))) :=
by
  
  have h_intNonneg : ∀ z : ℤ, khIntNonneg z = true ↔ 0 ≤ z := by
    intro z
    cases z with
    | ofNat n =>
        dsimp only [khIntNonneg]
        simp only [true_iff]
        exact Int.natCast_nonneg n
    | negSucc n =>
        dsimp only [khIntNonneg]
        simp only [Bool.false_eq_true, false_iff]
        exact not_le_of_gt (Int.negSucc_lt_zero n)
  have h_intLe : ∀ a b : ℤ, khIntLe a b = true ↔ a ≤ b := by
    intro a b
    unfold khIntLe
    rw [h_intNonneg]
    omega
  have h_intEq : ∀ a b : ℤ, khIntEq a b = true ↔ a = b := by
    intro a b
    unfold khIntEq
    cases h : a - b with
    | ofNat n =>
        cases n with
        | zero =>
            have hab : a - b = 0 := h
            simp only [true_iff]; omega
        | succ m =>
            have hab : a - b = ((m + 1 : ℕ) : ℤ) := h
            simp only [Bool.false_eq_true, false_iff]; omega
    | negSucc n =>
        have hab : a - b = -((n : ℤ) + 1) := h
        simp only [Bool.false_eq_true, false_iff]; omega
  have h_enc_inj : Function.Injective khEncodeInt := by
    intro a b h
    cases a with
    | ofNat m =>
        cases b with
        | ofNat n =>
            simp only [khEncodeInt, Nat.shiftLeft_eq, pow_one] at h
            congr; omega
        | negSucc n =>
            simp only [khEncodeInt, Nat.shiftLeft_eq, pow_one] at h
            omega
    | negSucc m =>
        cases b with
        | ofNat n =>
            simp only [khEncodeInt, Nat.shiftLeft_eq, pow_one] at h
            omega
        | negSucc n =>
            simp only [khEncodeInt, Nat.shiftLeft_eq, pow_one] at h
            congr; omega
  have h_matchEq_mp : ∀ m₁ m₂ : KhMatching, khMatchingEq m₁ m₂ = true → m₁ = m₂ := by
    intro m₁
    induction m₁ with
    | nil =>
        intro m₂ h
        cases m₂ with
        | nil => rfl
        | cons _ _ => cases h
    | cons p₁ as ih =>
        intro m₂ h
        cases m₂ with
        | nil => cases h
        | cons p₂ bs =>
            rcases p₁ with ⟨a1, a2⟩
            rcases p₂ with ⟨b1, b2⟩
            unfold khMatchingEq at h
            simp only [Bool.and_eq_true] at h
            rcases h with ⟨⟨h1, h2⟩, h3⟩
            rw [Nat.beq_eq.mp h1, Nat.beq_eq.mp h2, ih bs h3]
  have h_matchEq_refl : ∀ m : KhMatching, khMatchingEq m m = true := by
    intro m
    induction m with
    | nil => rfl
    | cons p as ih =>
        rcases p with ⟨a1, a2⟩
        simp [khMatchingEq, ih]
  have h_matchEq : ∀ m₁ m₂ : KhMatching, khMatchingEq m₁ m₂ = true ↔ m₁ = m₂ :=
    fun m₁ m₂ => ⟨h_matchEq_mp m₁ m₂, fun h => h ▸ h_matchEq_refl m₁⟩

  have h_beq_t : ∀ a b : ℕ, Nat.beq a b = true ↔ a = b := fun _ _ => of_eq Nat.beq_eq
  have h_beq_f : ∀ a b : ℕ, Nat.beq a b = false ↔ a ≠ b := by
    intro a b; rw [Bool.eq_false_iff, Ne, h_beq_t]
  have h_and1 : ∀ n : ℕ, (n &&& 1) = n % 2 := Nat.and_one_is_mod
  have h_shr1 : ∀ n : ℕ, (n >>> 1) = n / 2 := fun n => by rw [Nat.shiftRight_eq_div_pow, pow_one]
  have h_shl1 : ∀ n : ℕ, (n <<< 1) = n * 2 := fun n => by rw [Nat.shiftLeft_eq, pow_one]

  have h_mkNode_get : ∀ {α : Type} (v : Option α) (l r : KhNatTrie α) (k : ℕ),
      khTrieGet (khTrieMkNode v l r) k = khTrieGet (.node v l r) k := by
    intro α v l r k
    cases v <;> cases l <;> cases r <;> simp [khTrieMkNode, khTrieGet]

  have h_setAux_get : ∀ (fuel : ℕ) {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α),
      k < fuel → ∀ k' : ℕ,
      khTrieGet (khTrieSetAux fuel t k val) k' = if k' = k then val else khTrieGet t k' := by
    intro fuel
    induction fuel with
    | zero => intro α t k val hk; omega
    | succ fuel ih =>
        intro α t k val hk k'
        cases t with
        | empty =>
            cases k with
            | zero =>
                cases val with
                | none => simp [khTrieSetAux, khTrieGet]
                | some v =>
                    simp only [khTrieSetAux, khTrieGet]
                    cases hk' : Nat.beq k' 0
                    · have hne : k' ≠ 0 := (h_beq_f _ _).mp hk'
                      simp [hne]
                    · have heq : k' = 0 := (h_beq_t _ _).mp hk'
                      simp [heq]
            | succ m =>
                cases val with
                | none =>
                    change khTrieGet .empty k' = if k' = m + 1 then none else khTrieGet .empty k'
                    simp [khTrieGet]
                | some v =>
                    have h_div : (m + 1) >>> 1 < fuel := by rw [h_shr1]; omega
                    simp only [khTrieSetAux]
                    cases hb : Nat.beq ((m + 1) &&& 1) 0
                    · simp only [Bool.false_eq_true, ↓reduceIte, h_mkNode_get, khTrieGet]
                      cases hk0 : Nat.beq k' 0
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        cases hkp : Nat.beq (k' &&& 1) 0
                        · simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [ih .empty ((m + 1) >>> 1) (some v) h_div (k' >>> 1)]
                          have hp1 : (m + 1) % 2 ≠ 0 := by rw [← h_and1]; exact (h_beq_f _ _).mp hb
                          have hp2 : k' % 2 ≠ 0 := by rw [← h_and1]; exact (h_beq_f _ _).mp hkp
                          have hiff : (k' >>> 1 = (m + 1) >>> 1) ↔ (k' = m + 1) := by
                            rw [h_shr1, h_shr1]; omega
                          simp [hiff, khTrieGet]
                        · simp only [↓reduceIte]
                          have hp1 : (m + 1) % 2 ≠ 0 := by rw [← h_and1]; exact (h_beq_f _ _).mp hb
                          have hp2 : k' % 2 = 0 := by rw [← h_and1]; exact (h_beq_t _ _).mp hkp
                          have hne : k' ≠ m + 1 := by omega
                          simp [hne]
                      · have heq : k' = 0 := (h_beq_t _ _).mp hk0
                        subst heq; simp
                    · simp only [↓reduceIte, h_mkNode_get, khTrieGet]
                      cases hk0 : Nat.beq k' 0
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        cases hkp : Nat.beq (k' &&& 1) 0
                        · simp only [Bool.false_eq_true, ↓reduceIte]
                          have hp1 : (m + 1) % 2 = 0 := by rw [← h_and1]; exact (h_beq_t _ _).mp hb
                          have hp2 : k' % 2 ≠ 0 := by rw [← h_and1]; exact (h_beq_f _ _).mp hkp
                          have hne : k' ≠ m + 1 := by omega
                          simp [hne]
                        · simp only [↓reduceIte]
                          rw [ih .empty ((m + 1) >>> 1) (some v) h_div (k' >>> 1)]
                          have hp1 : (m + 1) % 2 = 0 := by rw [← h_and1]; exact (h_beq_t _ _).mp hb
                          have hp2 : k' % 2 = 0 := by rw [← h_and1]; exact (h_beq_t _ _).mp hkp
                          have hiff : (k' >>> 1 = (m + 1) >>> 1) ↔ (k' = m + 1) := by
                            rw [h_shr1, h_shr1]; omega
                          simp [hiff, khTrieGet]
                      · have heq : k' = 0 := (h_beq_t _ _).mp hk0
                        subst heq; simp
        | node v l r =>
            cases k with
            | zero =>
                simp only [khTrieSetAux, h_mkNode_get, khTrieGet]
                cases hk0 : Nat.beq k' 0
                · have hne : k' ≠ 0 := (h_beq_f _ _).mp hk0
                  simp [hne]
                · have heq : k' = 0 := (h_beq_t _ _).mp hk0
                  simp [heq]
            | succ m =>
                have h_div : (m + 1) >>> 1 < fuel := by rw [h_shr1]; omega
                simp only [khTrieSetAux]
                cases hb : Nat.beq ((m + 1) &&& 1) 0
                · simp only [Bool.false_eq_true, ↓reduceIte, h_mkNode_get, khTrieGet]
                  cases hk0 : Nat.beq k' 0
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    cases hkp : Nat.beq (k' &&& 1) 0
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [ih r ((m + 1) >>> 1) val h_div (k' >>> 1)]
                      have hp1 : (m + 1) % 2 ≠ 0 := by rw [← h_and1]; exact (h_beq_f _ _).mp hb
                      have hp2 : k' % 2 ≠ 0 := by rw [← h_and1]; exact (h_beq_f _ _).mp hkp
                      have hiff : (k' >>> 1 = (m + 1) >>> 1) ↔ (k' = m + 1) := by
                        rw [h_shr1, h_shr1]; omega
                      simp [hiff]
                    · simp only [↓reduceIte]
                      have hp1 : (m + 1) % 2 ≠ 0 := by rw [← h_and1]; exact (h_beq_f _ _).mp hb
                      have hp2 : k' % 2 = 0 := by rw [← h_and1]; exact (h_beq_t _ _).mp hkp
                      have hne : k' ≠ m + 1 := by omega
                      simp [hne]
                  · have heq : k' = 0 := (h_beq_t _ _).mp hk0
                    subst heq; simp
                · simp only [↓reduceIte, h_mkNode_get, khTrieGet]
                  cases hk0 : Nat.beq k' 0
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    cases hkp : Nat.beq (k' &&& 1) 0
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      have hp1 : (m + 1) % 2 = 0 := by rw [← h_and1]; exact (h_beq_t _ _).mp hb
                      have hp2 : k' % 2 ≠ 0 := by rw [← h_and1]; exact (h_beq_f _ _).mp hkp
                      have hne : k' ≠ m + 1 := by omega
                      simp [hne]
                    · simp only [↓reduceIte]
                      rw [ih l ((m + 1) >>> 1) val h_div (k' >>> 1)]
                      have hp1 : (m + 1) % 2 = 0 := by rw [← h_and1]; exact (h_beq_t _ _).mp hb
                      have hp2 : k' % 2 = 0 := by rw [← h_and1]; exact (h_beq_t _ _).mp hkp
                      have hiff : (k' >>> 1 = (m + 1) >>> 1) ↔ (k' = m + 1) := by
                        rw [h_shr1, h_shr1]; omega
                      simp [hiff]
                  · have heq : k' = 0 := (h_beq_t _ _).mp hk0
                    subst heq; simp

  have h_trie_get_set : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α) (k' : ℕ),
      khTrieGet (khTrieSet t k val) k' = if k' = k then val else khTrieGet t k' :=
    fun t k val k' => h_setAux_get (k + 1) t k val (Nat.lt_succ_self k) k'

  have h_empty_get_none : ∀ {α : Type} (t : KhNatTrie α),
      khTrieIsEmpty t = true → ∀ k : ℕ, khTrieGet t k = none := by
    intro α t
    induction t with
    | empty => intro _ _; rfl
    | node v l r ihl ihr =>
        intro hemp k
        cases v with
        | some _ => simp [khTrieIsEmpty] at hemp
        | none =>
            simp only [khTrieIsEmpty, Bool.and_eq_true] at hemp
            simp only [khTrieGet]
            split_ifs with h0 hp
            · rfl
            · exact ihl hemp.1 _
            · exact ihr hemp.2 _

  have h_trie_get2_set2 : ∀ {α : Type} (t : KhNatTrie (KhNatTrie α))
      (k1 k2 : ℕ) (val : Option α) (k1' k2' : ℕ),
      khTrieGet2 (khTrieSet2 t k1 k2 val) k1' k2' =
        if k1' = k1 ∧ k2' = k2 then val else khTrieGet2 t k1' k2' := by
    intro α t k1 k2 val k1' k2'
    unfold khTrieGet2 khTrieSet2
    dsimp only
    let sub := (khTrieGet t k1).getD .empty
    let t2 := khTrieSet sub k2 val
    rw [h_trie_get_set]
    by_cases hk1 : k1' = k1
    · subst hk1
      simp only [↓reduceIte, true_and]
      have h_sub_get : ∀ u, khTrieGet sub u =
          match khTrieGet t k1' with | none => none | some s => khTrieGet s u := by
        intro u; dsimp [sub]; cases khTrieGet t k1' <;> rfl
      cases hemp : khTrieIsEmpty t2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h_trie_get_set, h_sub_get]
        cases khTrieGet t k1' <;> rfl
      · simp only [↓reduceIte]
        have h_t2_none := h_empty_get_none t2 hemp k2'
        dsimp [t2] at h_t2_none
        rw [h_trie_get_set, h_sub_get] at h_t2_none
        exact h_t2_none.symm
    · simp [hk1]

  have h_toListAux_acc : ∀ {α : Type} (t : KhNatTrie α) (base mult : ℕ)
      (acc : List (ℕ × α)) (p : ℕ × α),
      p ∈ acc → p ∈ khTrieToListAux t base mult acc := by
    intro α t
    induction t with
    | empty => intro _ _ _ _ hp; exact hp
    | node v l r ihl ihr =>
        intro base mult acc p hp
        unfold khTrieToListAux
        have hpL := ihl base (mult <<< 1) _ p (ihr (base + mult) (mult <<< 1) acc p hp)
        cases v with
        | none => exact hpL
        | some x => exact List.mem_cons_of_mem _ hpL

  have h_toListAux_mem : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (x : α),
      khTrieGet t k = some x →
      ∀ (base mult : ℕ) (acc : List (ℕ × α)),
        (base + mult * k, x) ∈ khTrieToListAux t base mult acc := by
    intro α t
    induction t with
    | empty => intro k x h; simp [khTrieGet] at h
    | node v l r ihl ihr =>
        intro k x h base mult acc
        unfold khTrieGet at h
        unfold khTrieToListAux
        cases hk0 : Nat.beq k 0
        · rw [hk0] at h
          cases hkp : Nat.beq (k &&& 1) 0
          · rw [hkp] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            have hp_odd : k % 2 ≠ 0 := by rw [← h_and1]; exact (h_beq_f _ _).mp hkp
            have h_inR := ihr (k >>> 1) x h (base + mult) (mult <<< 1) acc
            have h_arith : (base + mult) + (mult <<< 1) * (k >>> 1) = base + mult * k := by
              rw [h_shl1, h_shr1]
              have hdiv : k = 2 * (k / 2) + 1 := by omega
              conv_rhs => rw [hdiv]
              ring
            rw [h_arith] at h_inR
            have h_inL := h_toListAux_acc l base (mult <<< 1) _ _ h_inR
            cases v with
            | none => exact h_inL
            | some y => exact List.mem_cons_of_mem _ h_inL
          · rw [hkp] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            have hp_even : k % 2 = 0 := by rw [← h_and1]; exact (h_beq_t _ _).mp hkp
            have h_inL := ihl (k >>> 1) x h base (mult <<< 1)
              (khTrieToListAux r (base + mult) (mult <<< 1) acc)
            have h_arith : base + (mult <<< 1) * (k >>> 1) = base + mult * k := by
              rw [h_shl1, h_shr1]
              have hdiv : k = 2 * (k / 2) := by omega
              conv_rhs => rw [hdiv]
              ring
            rw [h_arith] at h_inL
            cases v with
            | none => exact h_inL
            | some y => exact List.mem_cons_of_mem _ h_inL
        · rw [hk0] at h
          simp only [↓reduceIte] at h
          have hk_eq : k = 0 := (h_beq_t _ _).mp hk0
          subst hk_eq
          subst h
          simp

  have h_toList_mem : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (x : α),
      khTrieGet t k = some x → (k, x) ∈ khTrieToList t := by
    intro α t k x h
    have hm := h_toListAux_mem t k x h 0 1 []
    simpa [khTrieToList] using hm

  
  have h_strictInc_pw : ∀ zs : List ℤ, khIsStrictIncInt zs = true → zs.Pairwise (· < ·) := by
    intro zs
    induction zs with
    | nil => intro _; exact List.Pairwise.nil
    | cons a tail ih =>
        cases tail with
        | nil => intro _; exact List.pairwise_singleton _ _
        | cons b rest =>
            intro h
            unfold khIsStrictIncInt at h
            obtain ⟨hab_b, hrest⟩ := (Bool.and_eq_true _ _).mp h
            have hab1 : Int.add a 1 ≤ b := (h_intLe _ _).mp hab_b
            have hab : a < b := by change a + 1 ≤ b at hab1; omega
            have hp_tail := ih hrest
            have h_gt_b := (List.pairwise_cons.mp hp_tail).1
            refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hp_tail⟩
            rcases List.mem_cons.mp hz with rfl | hzr
            · exact hab
            · exact lt_trans hab (h_gt_b z hzr)

  have h_getFast_eq : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ), khTrieGetFast t k = khTrieGet t k := by
    intro α t
    induction t with
    | empty => intro _; rfl
    | node v l r ihl ihr =>
        intro k
        unfold khTrieGetFast khTrieGet
        cases Nat.beq k 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change (match Nat.beq (k &&& 1) 0 with
                  | true => khTrieGetFast l (k >>> 1)
                  | false => khTrieGetFast r (k >>> 1)) = _
          cases Nat.beq (k &&& 1) 0
          · simp [ihr]
          · simp [ihl]
        · simp

  have h_ping : ∀ (n m : ℕ), khPingBigNat n = some m → m = n := by
    intro n m h
    unfold khPingBigNat at h
    cases hb : Nat.ble 0 n
    · rw [hb] at h; cases h
    · rw [hb] at h; exact (Option.some.inj h).symm

  have h_nib : ∀ b : ℕ, b < 16 → khEvalNibbleFast b = b := by
    intro b hb
    interval_cases b <;> rfl
  have h_ble16_false : ∀ n : ℕ, Nat.ble 16 n = false → n < 16 := by
    intro n h
    have hne : ¬ (Nat.ble 16 n = true) := by rw [h]; decide
    rw [Nat.ble_eq] at hne
    omega
  have h_land15 : ∀ n : ℕ, Nat.land n 15 < 16 := by
    intro n
    change n &&& (2 ^ 4 - 1) < 16
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt n (by decide)
  have h_nibble_recon : ∀ n : ℕ,
      Nat.lor (Nat.shiftLeft (Nat.shiftRight n 4) 4) (Nat.land n 15) = n := by
    intro n
    apply Nat.eq_of_testBit_eq
    intro k
    change (((n >>> 4) <<< 4) ||| (n &&& 15)).testBit k = n.testBit k
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and]
    by_cases hk : 4 ≤ k
    · have hk_ge : decide (k ≥ 4) = true := decide_eq_true hk
      have h15 : (15 : ℕ).testBit k = false := by
        apply Nat.testBit_lt_two_pow
        calc 15 < 2 ^ 4 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      have h4k : 4 + (k - 4) = k := by omega
      rw [hk_ge, Bool.true_and, Nat.testBit_shiftRight, h4k, h15, Bool.and_false, Bool.or_false]
    · have hk_nge : decide (k ≥ 4) = false := decide_eq_false hk
      have h15 : (15 : ℕ).testBit k = true := by
        have hk_lt : k < 4 := by omega
        interval_cases k <;> decide
      rw [hk_nge, Bool.false_and, Bool.false_or, h15, Bool.and_true]
  have h_hex : ∀ (fuel n m : ℕ), khEvalNatHexFast fuel n = some m → m = n := by
    intro fuel
    induction fuel with
    | zero =>
        intro n m h
        exact (Option.some.inj h).symm
    | succ fuel ih =>
        intro n m h
        unfold khEvalNatHexFast at h
        cases h16 : Nat.ble 16 n
        · rw [h16] at h
          rw [← Option.some.inj h]
          exact h_nib n (h_ble16_false n h16)
        · rw [h16] at h
          dsimp only at h
          cases hh : khEvalNatHexFast fuel (Nat.shiftRight n 4) with
          | none => rw [hh] at h; cases h
          | some hi =>
              rw [hh] at h
              rw [← Option.some.inj h, ih (Nat.shiftRight n 4) hi hh,
                  h_nib (Nat.land n 15) (h_land15 n)]
              exact h_nibble_recon n
  have h_rNat : ∀ (n m : ℕ), khReifyNat n = some m → m = n := by
    intro n m h
    unfold khReifyNat at h
    cases h16 : Nat.ble 16 n
    · rw [h16] at h
      rw [← Option.some.inj h]
      exact h_nib n (h_ble16_false n h16)
    · rw [h16] at h
      exact h_hex 8 n m h
  have h_rInt : ∀ (z z' : ℤ), khReifyInt z = some z' → z' = z := by
    intro z z' h
    cases z with
    | ofNat n =>
        dsimp only [khReifyInt] at h
        cases hn : khReifyNat n with
        | none => rw [hn] at h; cases h
        | some n' =>
            rw [hn] at h
            rw [← Option.some.inj h, h_rNat n n' hn]
    | negSucc n =>
        dsimp only [khReifyInt] at h
        cases hn : khReifyNat n with
        | none => rw [hn] at h; cases h
        | some n' =>
            rw [hn] at h
            rw [← Option.some.inj h, h_rNat n n' hn]
  have h_rPair : ∀ {α β : Type} {ra : α → Option α} {rb : β → Option β},
      (∀ x y, ra x = some y → y = x) →
      (∀ x y, rb x = some y → y = x) →
      ∀ (p q : α × β), khReifyPair ra rb p = some q → q = p := by
    intro α β ra rb hra hrb ⟨a, b⟩ q h
    unfold khReifyPair at h
    dsimp only at h
    cases ha : ra a with
    | none => rw [ha] at h; cases h
    | some a' =>
        cases hb : rb b with
        | none => rw [ha, hb] at h; cases h
        | some b' =>
            rw [ha, hb] at h
            rw [← Option.some.inj h, hra a a' ha, hrb b b' hb]
  have h_rRev : ∀ {α : Type} (ra : α → Option α),
      (∀ x y, ra x = some y → y = x) →
      ∀ (xs acc ys : List α), khReifyRevAux ra xs acc = some ys → ys = xs.reverse ++ acc := by
    intro α ra hra xs
    induction xs with
    | nil =>
        intro acc ys h
        unfold khReifyRevAux at h
        rw [← Option.some.inj h, List.reverse_nil, List.nil_append]
    | cons x xs ih =>
        intro acc ys h
        unfold khReifyRevAux at h
        cases hx : ra x with
        | none => rw [hx] at h; cases h
        | some x' =>
            rw [hx] at h
            rw [ih (x' :: acc) ys h, hra x x' hx, List.reverse_cons, List.append_assoc,
                List.singleton_append]
  have h_someId : ∀ {α : Type} (x y : α), (some x : Option α) = some y → y = x :=
    fun _ _ h => (Option.some.inj h).symm
  have h_rList : ∀ {α : Type} (ra : α → Option α),
      (∀ x y, ra x = some y → y = x) →
      ∀ (xs ys : List α), khReifyList ra xs = some ys → ys = xs := by
    intro α ra hra xs ys h
    unfold khReifyList at h
    cases hrev : khReifyRevAux ra xs [] with
    | none => rw [hrev] at h; cases h
    | some rev =>
        rw [hrev] at h
        have h1 : rev = xs.reverse := by
          rw [h_rRev ra hra xs [] rev hrev, List.append_nil]
        have h2 : ys = rev.reverse := by
          rw [h_rRev some h_someId rev [] ys h, List.append_nil]
        rw [h2, h1, List.reverse_reverse]
  have h_rMatch : ∀ (m m' : KhMatching), khReifyMatching m = some m' → m' = m :=
    h_rList _ (h_rPair h_rNat h_rNat)
  have h_rMQ : ∀ (p q : KhMatching × ℤ),
      khReifyPair khReifyMatching khReifyInt p = some q → q = p :=
    h_rPair h_rMatch h_rInt
  have h_rMMN : ∀ (p q : KhMatching × KhMatching × ℕ),
      khReifyPair khReifyMatching (khReifyPair khReifyMatching khReifyNat) p = some q → q = p :=
    h_rPair h_rMatch (h_rPair h_rMatch h_rNat)
  have h_rTrie : ∀ {α : Type} (t t' : KhNatTrie α), khReifyTrie t = some t' → t' = t := by
    intro α t t' h
    cases t <;> exact (Option.some.inj h).symm

  have h_forceMkNode : ∀ {α : Type} (v : Option α) (l r : KhNatTrie α),
      khForceMkNode v l r = some (khTrieMkNode v l r) := by
    intro α v l r
    cases l <;> cases r <;> cases v <;> rfl

  have h_setAux_fuel : ∀ (u : ℕ) {α : Type} (f₁ f₂ : ℕ) (t : KhNatTrie α) (val : Option α),
      u < f₁ → u < f₂ → khTrieSetAux f₁ t u val = khTrieSetAux f₂ t u val := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
        intro α f₁ f₂ t val hf₁ hf₂
        cases f₁ with
        | zero => omega
        | succ a =>
            cases f₂ with
            | zero => omega
            | succ b =>
                cases t with
                | empty =>
                    cases u with
                    | zero => cases val <;> rfl
                    | succ m =>
                        cases val with
                        | none => rfl
                        | some v =>
                            have hlt : (m + 1) >>> 1 < m + 1 := by rw [h_shr1]; omega
                            have ha : (m + 1) >>> 1 < a := by omega
                            have hb : (m + 1) >>> 1 < b := by omega
                            simp only [khTrieSetAux]
                            rw [ih ((m + 1) >>> 1) hlt a b .empty (some v) ha hb]
                | node v l r =>
                    cases u with
                    | zero => rfl
                    | succ m =>
                        have hlt : (m + 1) >>> 1 < m + 1 := by rw [h_shr1]; omega
                        have ha : (m + 1) >>> 1 < a := by omega
                        have hb : (m + 1) >>> 1 < b := by omega
                        simp only [khTrieSetAux]
                        rw [ih ((m + 1) >>> 1) hlt a b l val ha hb,
                            ih ((m + 1) >>> 1) hlt a b r val ha hb]

  have h_strictSetAux_eq : ∀ {α : Type} {rf : α → Option α},
      (∀ x y, rf x = some y → y = x) →
      ∀ (fuel : ℕ) (t : KhNatTrie α) (k : ℕ) (val : Option α) (t' : KhNatTrie α),
        khStrictSetAux rf fuel t k val = some t' → t' = khTrieSet t k val := by
    intro α rf hrf fuel
    induction fuel with
    | zero => intro t k val t' h; cases h
    | succ fuel ih =>
        intro t k val t' h
        unfold khStrictSetAux at h
        cases t with
        | empty =>
            cases val with
            | none =>
                rw [← Option.some.inj h]
                unfold khTrieSet
                cases k <;> rfl
            | some v =>
                cases k with
                | zero =>
                    dsimp only at h
                    cases hv : rf v with
                    | none => rw [hv] at h; cases h
                    | some v' =>
                        rw [hv] at h
                        rw [← Option.some.inj h, hrf v v' hv]
                        rfl
                | succ m =>
                    have h_nb : Nat.beq (m + 1) 0 = false := (h_beq_f _ _).mpr (by omega)
                    rw [h_nb] at h
                    dsimp only at h
                    change (match Nat.beq ((m + 1) &&& 1) 0 with
                            | true =>
                                match khStrictSetAux rf fuel .empty ((m + 1) >>> 1) (some v) with
                                | some l' => khForceMkNode none l' .empty
                                | none => none
                            | false =>
                                match khStrictSetAux rf fuel .empty ((m + 1) >>> 1) (some v) with
                                | some r' => khForceMkNode none .empty r'
                                | none => none) = some t' at h
                    have hlt1 : (m + 1) >>> 1 < ((m + 1) >>> 1) + 1 := Nat.lt_succ_self _
                    have hlt2 : (m + 1) >>> 1 < m + 1 := by rw [h_shr1]; omega
                    simp only [khTrieSet, khTrieSetAux]
                    cases hb : Nat.beq ((m + 1) &&& 1) 0
                    · rw [hb] at h
                      dsimp only at h
                      cases hsub : khStrictSetAux rf fuel .empty ((m + 1) >>> 1) (some v) with
                      | none => rw [hsub] at h; cases h
                      | some r' =>
                          rw [hsub] at h
                          dsimp only at h
                          rw [h_forceMkNode] at h
                          rw [← Option.some.inj h, ih .empty _ _ r' hsub]
                          unfold khTrieSet
                          rw [h_setAux_fuel _ _ (m + 1) .empty (some v) hlt1 hlt2]
                          simp
                    · rw [hb] at h
                      dsimp only at h
                      cases hsub : khStrictSetAux rf fuel .empty ((m + 1) >>> 1) (some v) with
                      | none => rw [hsub] at h; cases h
                      | some l' =>
                          rw [hsub] at h
                          dsimp only at h
                          rw [h_forceMkNode] at h
                          rw [← Option.some.inj h, ih .empty _ _ l' hsub]
                          unfold khTrieSet
                          rw [h_setAux_fuel _ _ (m + 1) .empty (some v) hlt1 hlt2]
                          simp
        | node v l r =>
            cases k with
            | zero =>
                dsimp only at h
                cases val with
                | none =>
                    rw [h_forceMkNode] at h
                    exact (Option.some.inj h).symm
                | some x =>
                    dsimp only at h
                    cases hx : rf x with
                    | none => rw [hx] at h; cases h
                    | some x' =>
                        rw [hx] at h
                        dsimp only at h
                        rw [h_forceMkNode] at h
                        rw [← Option.some.inj h, hrf x x' hx]
                        rfl
            | succ m =>
                have h_nb : Nat.beq (m + 1) 0 = false := (h_beq_f _ _).mpr (by omega)
                rw [h_nb] at h
                dsimp only at h
                change (match Nat.beq ((m + 1) &&& 1) 0 with
                        | true =>
                            match khStrictSetAux rf fuel l ((m + 1) >>> 1) val with
                            | some l' => khForceMkNode v l' r
                            | none => none
                        | false =>
                            match khStrictSetAux rf fuel r ((m + 1) >>> 1) val with
                            | some r' => khForceMkNode v l r'
                            | none => none) = some t' at h
                have hlt1 : (m + 1) >>> 1 < ((m + 1) >>> 1) + 1 := Nat.lt_succ_self _
                have hlt2 : (m + 1) >>> 1 < m + 1 := by rw [h_shr1]; omega
                simp only [khTrieSet, khTrieSetAux]
                cases hb : Nat.beq ((m + 1) &&& 1) 0
                · rw [hb] at h
                  dsimp only at h
                  cases hsub : khStrictSetAux rf fuel r ((m + 1) >>> 1) val with
                  | none => rw [hsub] at h; cases h
                  | some r' =>
                      rw [hsub] at h
                      dsimp only at h
                      rw [h_forceMkNode] at h
                      rw [← Option.some.inj h, ih r _ _ r' hsub]
                      unfold khTrieSet
                      rw [h_setAux_fuel _ _ (m + 1) r val hlt1 hlt2]
                      simp
                · rw [hb] at h
                  dsimp only at h
                  cases hsub : khStrictSetAux rf fuel l ((m + 1) >>> 1) val with
                  | none => rw [hsub] at h; cases h
                  | some l' =>
                      rw [hsub] at h
                      dsimp only at h
                      rw [h_forceMkNode] at h
                      rw [← Option.some.inj h, ih l _ _ l' hsub]
                      unfold khTrieSet
                      rw [h_setAux_fuel _ _ (m + 1) l val hlt1 hlt2]
                      simp

  have h_strictSetForce_eq : ∀ {α : Type} {rf : α → Option α},
      (∀ x y, rf x = some y → y = x) →
      ∀ (t : KhNatTrie α) (k : ℕ) (val : Option α) (t' : KhNatTrie α),
        khStrictSetForceOpt rf t k val = some t' → t' = khTrieSet t k val := by
    intro α rf hrf t k val t' h
    unfold khStrictSetForceOpt at h
    cases hs : khStrictSetOpt rf t k val with
    | none =>
        rw [hs] at h
        exact h_rTrie _ _ h
    | some x =>
        rw [hs] at h
        rw [← Option.some.inj h]
        unfold khStrictSetOpt at hs
        cases hble : Nat.ble k 1073741823
        · rw [hble] at hs; cases hs
        · rw [hble] at hs
          exact h_strictSetAux_eq hrf 31 t k val x hs

  
  let leExtrema (isMax : Bool) (q₁ q₂ : ℤ) : Prop :=
    if isMax then q₁ ≤ q₂ else q₂ ≤ q₁
  have h_ext_refl : ∀ isMax q, leExtrema isMax q q := by
    intro isMax q; cases isMax <;> simp [leExtrema]
  have h_ext_trans : ∀ isMax q₁ q₂ q₃,
      leExtrema isMax q₁ q₂ → leExtrema isMax q₂ q₃ → leExtrema isMax q₁ q₃ := by
    intro isMax q₁ q₂ q₃ h12 h23
    cases isMax <;> simp only [leExtrema, ↓reduceIte, Bool.false_eq_true] at h12 h23 ⊢ <;> omega

  have h_extLoop : ∀ (isMax : Bool) (objs : List (KhMatching × ℤ))
      (tr tr_out : KhNatTrie (KhMatching × ℤ)),
      khGroupExtremaLoop isMax objs tr = some tr_out →
      (∀ k M₁ q₁, khTrieGet tr k = some (M₁, q₁) →
        ∃ q₂, khTrieGet tr_out k = some (M₁, q₂) ∧ leExtrema isMax q₁ q₂) ∧
      (∀ M q, (M, q) ∈ objs →
        ∃ q₂, khTrieGet tr_out (khHashMatchingExact M) = some (M, q₂) ∧ leExtrema isMax q q₂) := by
    intro isMax objs
    induction objs with
    | nil =>
        intro tr tr_out h
        unfold khGroupExtremaLoop at h
        rw [← Option.some.inj h]
        refine ⟨fun k M₁ q₁ hk => ⟨q₁, hk, h_ext_refl isMax q₁⟩, fun _ _ hm => nomatch hm⟩
    | cons hd rest ih =>
        rcases hd with ⟨M, q⟩
        intro tr tr_out h
        unfold khGroupExtremaLoop at h
        cases hp : khPingBigNat (khHashMatchingExact M) with
        | none => rw [hp] at h; cases h
        | some kF =>
            rw [hp] at h
            dsimp only at h
            have hkF : kF = khHashMatchingExact M := h_ping _ _ hp
            rw [h_getFast_eq] at h
            cases hg : khTrieGet tr kF with
            | none =>
                rw [hg] at h
                dsimp only at h
                cases hs : khStrictSetForceOpt (khReifyPair khReifyMatching khReifyInt) tr kF (some (M, q)) with
                | none => rw [hs] at h; cases h
                | some tr' =>
                    rw [hs] at h
                    have htr' := h_strictSetForce_eq h_rMQ tr kF (some (M, q)) tr' hs
                    obtain ⟨ih_old, ih_rest⟩ := ih tr' tr_out h
                    refine ⟨?_, ?_⟩
                    · intro k M₁ q₁ hk
                      have hne : k ≠ kF := by intro heq; rw [heq, hg] at hk; cases hk
                      have hk' : khTrieGet tr' k = some (M₁, q₁) := by
                        rw [htr', h_trie_get_set]; simp [hne, hk]
                      exact ih_old k M₁ q₁ hk'
                    · intro M₁ q₁ hm
                      rcases List.mem_cons.mp hm with heq | hmem
                      · cases heq
                        rw [← hkF]
                        have hk' : khTrieGet tr' kF = some (M, q) := by
                          rw [htr', h_trie_get_set]; simp
                        exact ih_old kF M q hk'
                      · exact ih_rest M₁ q₁ hmem
            | some mq0 =>
                rcases mq0 with ⟨M0, q0⟩
                rw [hg] at h
                dsimp only at h
                cases hmeq : khMatchingEq M0 M
                · rw [hmeq] at h; cases h
                · rw [hmeq] at h
                  dsimp only at h
                  have hM0 : M0 = M := (h_matchEq M0 M).mp hmeq
                  subst hM0
                  have h_go : ∀ qNew : ℤ,
                      leExtrema isMax q qNew →
                      leExtrema isMax q0 qNew →
                      (match khStrictSetForceOpt (khReifyPair khReifyMatching khReifyInt) tr kF (some (M0, qNew)) with
                       | some tr' => khGroupExtremaLoop isMax rest tr'
                       | none => none) = some tr_out →
                      (∀ k M₁ q₁, khTrieGet tr k = some (M₁, q₁) →
                        ∃ q₂, khTrieGet tr_out k = some (M₁, q₂) ∧ leExtrema isMax q₁ q₂) ∧
                      (∀ M₁ q₁, (M₁, q₁) ∈ (M0, q) :: rest →
                        ∃ q₂, khTrieGet tr_out (khHashMatchingExact M₁) = some (M₁, q₂) ∧ leExtrema isMax q₁ q₂) := by
                    intro qNew hq_le hq0_le hstep
                    cases hs : khStrictSetForceOpt (khReifyPair khReifyMatching khReifyInt) tr kF (some (M0, qNew)) with
                    | none => rw [hs] at hstep; cases hstep
                    | some tr' =>
                        rw [hs] at hstep
                        have htr' := h_strictSetForce_eq h_rMQ tr kF (some (M0, qNew)) tr' hs
                        obtain ⟨ih_old, ih_rest⟩ := ih tr' tr_out hstep
                        refine ⟨?_, ?_⟩
                        · intro k M₁ q₁ hk
                          by_cases heq : k = kF
                          · subst heq
                            rw [hg] at hk
                            cases hk
                            have hk' : khTrieGet tr' k = some (M0, qNew) := by
                              rw [htr', h_trie_get_set]; simp
                            obtain ⟨q₂, hq₂_get, hq₂_le⟩ := ih_old k M0 qNew hk'
                            exact ⟨q₂, hq₂_get, h_ext_trans isMax q0 qNew q₂ hq0_le hq₂_le⟩
                          · have hk' : khTrieGet tr' k = some (M₁, q₁) := by
                              rw [htr', h_trie_get_set]; simp [heq, hk]
                            exact ih_old k M₁ q₁ hk'
                        · intro M₁ q₁ hm
                          rcases List.mem_cons.mp hm with heq | hmem
                          · cases heq
                            rw [← hkF]
                            have hk' : khTrieGet tr' kF = some (M0, qNew) := by
                              rw [htr', h_trie_get_set]; simp
                            obtain ⟨q₂, hq₂_get, hq₂_le⟩ := ih_old kF M0 qNew hk'
                            exact ⟨q₂, hq₂_get, h_ext_trans isMax q qNew q₂ hq_le hq₂_le⟩
                          · exact ih_rest M₁ q₁ hmem
                  cases isMax
                  · dsimp only at h
                    cases hle : khIntLe q0 q
                    · rw [hle] at h; dsimp only at h
                      have hnot : ¬ (q0 ≤ q) := by rw [← h_intLe, hle]; decide
                      exact h_go q (le_refl q) (by dsimp [leExtrema]; omega) h
                    · rw [hle] at h; dsimp only at h
                      have hle' : q0 ≤ q := (h_intLe _ _).mp hle
                      exact h_go q0 hle' (le_refl q0) h
                  · dsimp only at h
                    cases hle : khIntLe q q0
                    · rw [hle] at h; dsimp only at h
                      have hnot : ¬ (q ≤ q0) := by rw [← h_intLe, hle]; decide
                      exact h_go q (le_refl q) (by dsimp [leExtrema]; omega) h
                    · rw [hle] at h; dsimp only at h
                      have hle' : q ≤ q0 := (h_intLe _ _).mp hle
                      exact h_go q0 hle' (le_refl q0) h

  have h_groupExtrema : ∀ (isMax : Bool) (objs grp : List (KhMatching × ℤ)),
      khGroupExtremaObjs isMax objs = some grp →
      ∀ p ∈ objs, ∃ q_ext : ℤ, (p.1, q_ext) ∈ grp ∧ leExtrema isMax p.2 q_ext := by
    intro isMax objs grp h p hp
    unfold khGroupExtremaObjs at h
    cases hl : khGroupExtremaLoop isMax objs .empty with
    | none => rw [hl] at h; cases h
    | some tr_out =>
        rw [hl] at h
        rw [← Option.some.inj h]
        obtain ⟨_, h_mem⟩ := h_extLoop isMax objs .empty tr_out hl
        obtain ⟨q_ext, hget, hle⟩ := h_mem p.1 p.2 hp
        have hin_tl := h_toList_mem tr_out (khHashMatchingExact p.1) (p.1, q_ext) hget
        exact ⟨q_ext, List.mem_map_of_mem hin_tl, hle⟩

  
  let ValidCycCache (cycC : KhNatTrie (KhMatching × KhMatching × ℕ)) : Prop :=
    ∀ k m0 m1 c, khTrieGet cycC k = some (m0, m1, c) → c = (khCyclesOfMatchings m0 m1).length
  let PairQBound (isUpper : Bool) (mL : KhMatching) (qL : ℤ) (mR : KhMatching) (qR : ℤ) : Prop :=
    let c : ℤ := ((khCyclesOfMatchings mL mR).length : ℤ)
    if isUpper then qL + qR + c ≤ 11 else -5 ≤ qL + qR - c

  have h_pairsR : ∀ (isUpper : Bool) (mL : KhMatching) (qL : ℤ) (kL : ℕ)
      (grpR : List (KhMatching × ℤ))
      (cycC cycC_out : KhNatTrie (KhMatching × KhMatching × ℕ)),
      ValidCycCache cycC →
      khCheckQBoundPairsR isUpper mL qL kL grpR cycC = some cycC_out →
      ValidCycCache cycC_out ∧ ∀ pR ∈ grpR, PairQBound isUpper mL qL pR.1 pR.2 := by
    intro isUpper mL qL kL grpR
    induction grpR with
    | nil =>
        intro cycC cycC_out hvc h
        unfold khCheckQBoundPairsR at h
        rw [← Option.some.inj h]
        exact ⟨hvc, fun _ hm => nomatch hm⟩
    | cons hdR restR ih =>
        rcases hdR with ⟨mR, qR⟩
        intro cycC cycC_out hvc h
        unfold khCheckQBoundPairsR at h
        cases hp : khPingBigNat (Nat.lor (Nat.shiftLeft kL 96) (khHashMatchingExact mR)) with
        | none => rw [hp] at h; cases h
        | some kpF =>
            rw [hp] at h
            dsimp only at h
            rw [h_getFast_eq] at h
            have h_step : ∀ (c : ℕ) (cycC1 : KhNatTrie (KhMatching × KhMatching × ℕ)),
                c = (khCyclesOfMatchings mL mR).length →
                ValidCycCache cycC1 →
                (let ok := match isUpper with
                  | true => khIntLe (Int.add (Int.add qL qR) (Int.ofNat c)) 11
                  | false => khIntLe (-5) (Int.sub (Int.add qL qR) (Int.ofNat c))
                 match ok with
                 | true => khCheckQBoundPairsR isUpper mL qL kL restR cycC1
                 | false => none) = some cycC_out →
                ValidCycCache cycC_out ∧ ∀ pR ∈ (mR, qR) :: restR, PairQBound isUpper mL qL pR.1 pR.2 := by
              intro c cycC1 hc hvc1 hrem
              dsimp only at hrem
              cases isUpper
              · dsimp only at hrem
                cases hok : khIntLe (-5) (Int.sub (Int.add qL qR) (Int.ofNat c))
                · rw [hok] at hrem; cases hrem
                · rw [hok] at hrem
                  obtain ⟨hvc_out, h_rest⟩ := ih cycC1 cycC_out hvc1 hrem
                  have hle : (-5 : ℤ) ≤ (qL + qR) - (c : ℤ) := (h_intLe _ _).mp hok
                  refine ⟨hvc_out, fun pR hpR => ?_⟩
                  rcases List.mem_cons.mp hpR with rfl | hmem
                  · simp only [PairQBound, Bool.false_eq_true, ↓reduceIte, ← hc]; exact hle
                  · exact h_rest pR hmem
              · dsimp only at hrem
                cases hok : khIntLe (Int.add (Int.add qL qR) (Int.ofNat c)) 11
                · rw [hok] at hrem; cases hrem
                · rw [hok] at hrem
                  obtain ⟨hvc_out, h_rest⟩ := ih cycC1 cycC_out hvc1 hrem
                  have hle : (qL + qR) + (c : ℤ) ≤ 11 := (h_intLe _ _).mp hok
                  refine ⟨hvc_out, fun pR hpR => ?_⟩
                  rcases List.mem_cons.mp hpR with rfl | hmem
                  · simp only [PairQBound, ↓reduceIte, ← hc]; exact hle
                  · exact h_rest pR hmem
            cases hg : khTrieGet cycC kpF with
            | none =>
                rw [hg] at h
                dsimp only at h
                cases hcF : khReifyNat (khCyclesOfMatchings mL mR).length with
                | none => rw [hcF] at h; cases h
                | some cF =>
                    rw [hcF] at h
                    dsimp only at h
                    cases hs : khStrictSetForceOpt
                        (khReifyPair khReifyMatching (khReifyPair khReifyMatching khReifyNat))
                        cycC kpF (some (mL, mR, cF)) with
                    | none => rw [hs] at h; cases h
                    | some cycC' =>
                        rw [hs] at h
                        dsimp only at h
                        have hcF_eq := h_rNat _ _ hcF
                        have htr' := h_strictSetForce_eq h_rMMN cycC kpF (some (mL, mR, cF)) cycC' hs
                        have hvc1 : ValidCycCache cycC' := by
                          intro k m0 m1 c hk
                          rw [htr', h_trie_get_set] at hk
                          by_cases heq : k = kpF
                          · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk
                            rcases hk with ⟨rfl, rfl, rfl⟩
                            exact hcF_eq
                          · simp only [heq, ↓reduceIte] at hk
                            exact hvc k m0 m1 c hk
                        exact h_step cF cycC' hcF_eq hvc1 h
            | some entry =>
                rcases entry with ⟨m0, m1, cCached⟩
                rw [hg] at h
                dsimp only at h
                cases hmeq : (khMatchingEq m0 mL && khMatchingEq m1 mR)
                · rw [hmeq] at h; cases h
                · rw [hmeq] at h
                  dsimp only at h
                  obtain ⟨hm0, hm1⟩ := (Bool.and_eq_true _ _).mp hmeq
                  have hm0_eq := (h_matchEq _ _).mp hm0
                  have hm1_eq := (h_matchEq _ _).mp hm1
                  subst hm0_eq; subst hm1_eq
                  exact h_step cCached cycC (hvc kpF m0 m1 cCached hg) hvc h

  have h_pairsL : ∀ (isUpper : Bool) (grpR grpL : List (KhMatching × ℤ))
      (cycC cycC_out : KhNatTrie (KhMatching × KhMatching × ℕ)),
      ValidCycCache cycC →
      khCheckQBoundPairsL isUpper grpR grpL cycC = some cycC_out →
      ValidCycCache cycC_out ∧
      ∀ pL ∈ grpL, ∀ pR ∈ grpR, PairQBound isUpper pL.1 pL.2 pR.1 pR.2 := by
    intro isUpper grpR grpL
    induction grpL with
    | nil =>
        intro cycC cycC_out hvc h
        unfold khCheckQBoundPairsL at h
        rw [← Option.some.inj h]
        exact ⟨hvc, fun _ hm => nomatch hm⟩
    | cons hdL restL ih =>
        rcases hdL with ⟨mL, qL⟩
        intro cycC cycC_out hvc h
        unfold khCheckQBoundPairsL at h
        cases hp : khPingBigNat (khHashMatchingExact mL) with
        | none => rw [hp] at h; cases h
        | some kLF =>
            rw [hp] at h
            dsimp only at h
            cases hr : khCheckQBoundPairsR isUpper mL qL kLF grpR cycC with
            | none => rw [hr] at h; cases h
            | some cycC' =>
                rw [hr] at h
                obtain ⟨hvc', h_head⟩ := h_pairsR isUpper mL qL kLF grpR cycC cycC' hvc hr
                obtain ⟨hvc_out, h_tail⟩ := ih cycC' cycC_out hvc' h
                refine ⟨hvc_out, fun pL hpL pR hpR => ?_⟩
                rcases List.mem_cons.mp hpL with rfl | hmem
                · exact h_head pR hpR
                · exact h_tail pL hmem pR hpR

  have h_rLoop : ∀ (dL : KhTangleDeg) (degsR : List KhTangleDeg)
      (cycC cycC_out : KhNatTrie (KhMatching × KhMatching × ℕ)),
      ValidCycCache cycC →
      khCheckPairQBoundsRLoop dL degsR cycC = some cycC_out →
      ValidCycCache cycC_out ∧
      (∀ dR ∈ degsR, dL.h + dR.h = 1 →
        ∀ pL ∈ dL.objs, ∀ pR ∈ dR.objs,
          pL.2 + pR.2 + ((khCyclesOfMatchings pL.1 pR.1).length : ℤ) ≤ 11) ∧
      (∀ dR ∈ degsR, dL.h + dR.h = -1 →
        ∀ pL ∈ dL.objs, ∀ pR ∈ dR.objs,
          -5 ≤ pL.2 + pR.2 - ((khCyclesOfMatchings pL.1 pR.1).length : ℤ)) := by
    intro dL degsR
    induction degsR with
    | nil =>
        intro cycC cycC_out hvc h
        unfold khCheckPairQBoundsRLoop at h
        rw [← Option.some.inj h]
        exact ⟨hvc, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
    | cons dR restR ih =>
        intro cycC cycC_out hvc h
        unfold khCheckPairQBoundsRLoop at h
        dsimp only at h
        cases heq1 : khIntEq (Int.add dL.h dR.h) 1
        · rw [heq1] at h
          dsimp only at h
          have h_ne1 : dL.h + dR.h ≠ 1 := by
            intro hh1
            have ht : khIntEq (Int.add dL.h dR.h) 1 = true := (h_intEq _ _).mpr hh1
            rw [heq1] at ht; cases ht
          cases heqm1 : khIntEq (Int.add dL.h dR.h) (-1)
          · rw [heqm1] at h
            have h_nem1 : dL.h + dR.h ≠ -1 := by
              intro hhm1
              have ht : khIntEq (Int.add dL.h dR.h) (-1) = true := (h_intEq _ _).mpr hhm1
              rw [heqm1] at ht; cases ht
            obtain ⟨hvc_out, ih_up, ih_lo⟩ := ih cycC cycC_out hvc h
            refine ⟨hvc_out, ?_, ?_⟩
            · intro dR' hdR' hh1
              rcases List.mem_cons.mp hdR' with rfl | hmem
              · exact absurd hh1 h_ne1
              · exact ih_up dR' hmem hh1
            · intro dR' hdR' hhm1
              rcases List.mem_cons.mp hdR' with rfl | hmem
              · exact absurd hhm1 h_nem1
              · exact ih_lo dR' hmem hhm1
          · rw [heqm1] at h
            dsimp only at h
            cases hgL : khGroupExtremaObjs false dL.objs with
            | none => rw [hgL] at h; cases h
            | some grpL =>
                cases hgR : khGroupExtremaObjs false dR.objs with
                | none => rw [hgL, hgR] at h; cases h
                | some grpR =>
                    rw [hgL, hgR] at h
                    dsimp only at h
                    cases hpL : khCheckQBoundPairsL false grpR grpL cycC with
                    | none => rw [hpL] at h; cases h
                    | some cycC' =>
                        rw [hpL] at h
                        obtain ⟨hvc', h_bds⟩ := h_pairsL false grpR grpL cycC cycC' hvc hpL
                        obtain ⟨hvc_out, ih_up, ih_lo⟩ := ih cycC' cycC_out hvc' h
                        refine ⟨hvc_out, ?_, ?_⟩
                        · intro dR' hdR' hh1
                          rcases List.mem_cons.mp hdR' with rfl | hmem
                          · exact absurd hh1 h_ne1
                          · exact ih_up dR' hmem hh1
                        · intro dR' hdR' hhm1 pL hpL_in pR hpR_in
                          rcases List.mem_cons.mp hdR' with rfl | hmem
                          · obtain ⟨qL_ext, hqL_in, hqL_le⟩ := h_groupExtrema false dL.objs grpL hgL pL hpL_in
                            obtain ⟨qR_ext, hqR_in, hqR_le⟩ := h_groupExtrema false dR'.objs grpR hgR pR hpR_in
                            have h_pb := h_bds (pL.1, qL_ext) hqL_in (pR.1, qR_ext) hqR_in
                            simp only [leExtrema, Bool.false_eq_true, ↓reduceIte] at hqL_le hqR_le
                            simp only [PairQBound, Bool.false_eq_true, ↓reduceIte] at h_pb
                            omega
                          · exact ih_lo dR' hmem hhm1 pL hpL_in pR hpR_in
        · rw [heq1] at h
          dsimp only at h
          have h_eq1 : dL.h + dR.h = 1 := (h_intEq _ _).mp heq1
          cases hgL : khGroupExtremaObjs true dL.objs with
          | none => rw [hgL] at h; cases h
          | some grpL =>
              cases hgR : khGroupExtremaObjs true dR.objs with
              | none => rw [hgL, hgR] at h; cases h
              | some grpR =>
                  rw [hgL, hgR] at h
                  dsimp only at h
                  cases hpL : khCheckQBoundPairsL true grpR grpL cycC with
                  | none => rw [hpL] at h; cases h
                  | some cycC' =>
                      rw [hpL] at h
                      obtain ⟨hvc', h_bds⟩ := h_pairsL true grpR grpL cycC cycC' hvc hpL
                      obtain ⟨hvc_out, ih_up, ih_lo⟩ := ih cycC' cycC_out hvc' h
                      refine ⟨hvc_out, ?_, ?_⟩
                      · intro dR' hdR' hh1 pL hpL_in pR hpR_in
                        rcases List.mem_cons.mp hdR' with rfl | hmem
                        · obtain ⟨qL_ext, hqL_in, hqL_le⟩ := h_groupExtrema true dL.objs grpL hgL pL hpL_in
                          obtain ⟨qR_ext, hqR_in, hqR_le⟩ := h_groupExtrema true dR'.objs grpR hgR pR hpR_in
                          have h_pb := h_bds (pL.1, qL_ext) hqL_in (pR.1, qR_ext) hqR_in
                          simp only [leExtrema, ↓reduceIte] at hqL_le hqR_le
                          simp only [PairQBound, ↓reduceIte] at h_pb
                          omega
                        · exact ih_up dR' hmem hh1 pL hpL_in pR hpR_in
                      · intro dR' hdR' hhm1
                        rcases List.mem_cons.mp hdR' with rfl | hmem
                        · omega
                        · exact ih_lo dR' hmem hhm1

  have h_lLoop : ∀ (degsR degsL : List KhTangleDeg)
      (cycC cycC_out : KhNatTrie (KhMatching × KhMatching × ℕ)),
      ValidCycCache cycC →
      khCheckPairQBoundsLLoop degsR degsL cycC = some cycC_out →
      (∀ dL ∈ degsL, ∀ dR ∈ degsR, dL.h + dR.h = 1 →
        ∀ pL ∈ dL.objs, ∀ pR ∈ dR.objs,
          pL.2 + pR.2 + ((khCyclesOfMatchings pL.1 pR.1).length : ℤ) ≤ 11) ∧
      (∀ dL ∈ degsL, ∀ dR ∈ degsR, dL.h + dR.h = -1 →
        ∀ pL ∈ dL.objs, ∀ pR ∈ dR.objs,
          -5 ≤ pL.2 + pR.2 - ((khCyclesOfMatchings pL.1 pR.1).length : ℤ)) := by
    intro degsR degsL
    induction degsL with
    | nil =>
        intro _ _ _ _
        exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
    | cons dL restL ih =>
        intro cycC cycC_out hvc h
        unfold khCheckPairQBoundsLLoop at h
        cases hr : khCheckPairQBoundsRLoop dL degsR cycC with
        | none => rw [hr] at h; cases h
        | some cycC' =>
            rw [hr] at h
            obtain ⟨hvc', h_up_dL, h_lo_dL⟩ := h_rLoop dL degsR cycC cycC' hvc hr
            obtain ⟨ih_up, ih_lo⟩ := ih cycC' cycC_out hvc' h
            refine ⟨?_, ?_⟩
            · intro dL' hdL'
              rcases List.mem_cons.mp hdL' with rfl | hmem
              · exact h_up_dL
              · exact ih_up dL' hmem
            · intro dL' hdL'
              rcases List.mem_cons.mp hdL' with rfl | hmem
              · exact h_lo_dL
              · exact ih_lo dL' hmem

  
  let degsL := TL.degs.filter (fun d => khIntLe hL_lo d.h && khIntLe d.h hL_hi)
  unfold khCheckPairQBoundsBool at hOk
  change ((khIsStrictIncInt (degsL.map KhTangleDeg.h) &&
           khIsStrictIncInt (TR.degs.map KhTangleDeg.h)) &&
          (khCheckPairQBoundsLLoop TR.degs degsL .empty).isSome) = true at hOk
  obtain ⟨hIncLR, hSome⟩ := (Bool.and_eq_true _ _).mp hOk
  obtain ⟨hIncL, hIncR⟩ := (Bool.and_eq_true _ _).mp hIncLR
  have hNdL : (degsL.map KhTangleDeg.h).Nodup :=
    (h_strictInc_pw _ hIncL).imp ne_of_lt
  have hNdR : (TR.degs.map KhTangleDeg.h).Nodup :=
    (h_strictInc_pw _ hIncR).imp ne_of_lt
  obtain ⟨cycC_fin, hLLoop⟩ := Option.isSome_iff_exists.mp hSome
  have hvc_empty : ValidCycCache .empty := fun _ _ _ _ h => nomatch h
  obtain ⟨hUpBounds, hLoBounds⟩ := h_lLoop TR.degs degsL .empty cycC_fin hvc_empty hLLoop

  
  have h_foldl_inv : ∀ {α β : Type} (Inv : α → Prop) (f : α → β → α) (xs : List β) (s₀ : α),
      Inv s₀ → (∀ s x, x ∈ xs → Inv s → Inv (f s x)) → Inv (xs.foldl f s₀) := by
    intro α β Inv f xs
    induction xs with
    | nil => intro s₀ hs₀ _; exact hs₀
    | cons x xs ih =>
        intro s₀ hs₀ hstep
        exact ih (f s₀ x) (hstep s₀ x List.mem_cons_self hs₀)
          (fun s y hy hs => hstep s y (List.mem_cons_of_mem x hy) hs)

  have h_exact_of_disj : ∀ (qTarget hMid : ℤ),
      (∀ dL ∈ degsL, ∀ dR ∈ TR.degs, dL.h + dR.h = hMid →
        ∀ pL ∈ dL.objs, ∀ pR ∈ dR.objs,
          let c : ℤ := ((khCyclesOfMatchings pL.1 pR.1).length : ℤ)
          qTarget - pL.2 - pR.2 + c < 0 ∨ 2 * c < qTarget - pL.2 - pR.2 + c) →
      KhThreeTermExact (khClosedPairThreeTerm TL hL_lo hL_hi TR qTarget hMid) := by
    intro qTarget hMid hDisj
    let degsR := TR.degs
    let stepObj : List KhMatching → KhMatching × ℤ → List KhMatching :=
      fun ms' (M, _) => if ms'.any (khMatchingEq M) then ms' else ms' ++ [M]
    let allMs : List KhMatching :=
      (degsL ++ degsR).foldl (fun ms d => d.objs.foldl stepObj ms) []
    let nMs := allMs.length
    let mIdxOf (M : KhMatching) : ℕ :=
      ((List.range nMs).find? (fun i => khMatchingEq (allMs.getD i []) M)).getD 0
    let mTrie : KhNatTrie KhMatching :=
      (List.range nMs).foldl (fun tr i => khTrieSet tr i (allMs[i]?)) .empty
    let getM (mid : ℕ) : KhMatching := (khTrieGet mTrie mid).getD []
    let cycLenTrie : KhNatTrie (KhNatTrie ℕ) :=
      (List.range nMs).foldl (fun tr1 i =>
        let m1 := getM i
        (List.range nMs).foldl (fun tr2 j =>
          let m2 := getM j
          khTrieSet2 tr2 i j (some (khCyclesOfMatchings m1 m2).length)) tr1) .empty
    let midLTrie : KhNatTrie (KhNatTrie ℕ) := degsL.foldl (fun tr d =>
      let aEnc := khEncodeInt d.h
      (List.range d.objs.length).foldl (fun tr' iL =>
        khTrieSet2 tr' aEnc iL (some (mIdxOf (d.objs.getD iL ([], 0)).1))) tr) .empty
    let midRTrie : KhNatTrie (KhNatTrie ℕ) := degsR.foldl (fun tr d =>
      let bEnc := khEncodeInt d.h
      (List.range d.objs.length).foldl (fun tr' iR =>
        khTrieSet2 tr' bEnc iR (some (mIdxOf (d.objs.getD iR ([], 0)).1))) tr) .empty

    
    have h_stepObj_mem : ∀ (objs : List (KhMatching × ℤ)) (ms : List KhMatching),
        (∀ M₀ ∈ ms, M₀ ∈ objs.foldl stepObj ms) ∧
        (∀ p ∈ objs, p.1 ∈ objs.foldl stepObj ms) := by
      intro objs
      induction objs with
      | nil => intro ms; exact ⟨fun _ h => h, fun _ h => nomatch h⟩
      | cons hd rest ih =>
          rcases hd with ⟨M, q⟩
          intro ms
          simp only [List.foldl_cons]
          obtain ⟨ih_mono, ih_in⟩ := ih (stepObj ms (M, q))
          have h_ms_sub : ∀ M₀ ∈ ms, M₀ ∈ stepObj ms (M, q) := by
            intro M₀ hM₀
            dsimp [stepObj]
            split_ifs
            · exact hM₀
            · exact List.mem_append_left _ hM₀
          have h_M_in : M ∈ stepObj ms (M, q) := by
            dsimp [stepObj]
            split_ifs with hany
            · obtain ⟨M', hM'_mem, hM'_eq⟩ := List.any_eq_true.mp hany
              rw [(h_matchEq M M').mp hM'_eq]
              exact hM'_mem
            · simp
          refine ⟨fun M₀ hM₀ => ih_mono M₀ (h_ms_sub M₀ hM₀), fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact ih_mono M h_M_in
          · exact ih_in p hmem

    have h_degs_mem : ∀ (ds : List KhTangleDeg) (ms : List KhMatching),
        (∀ M₀ ∈ ms, M₀ ∈ ds.foldl (fun acc d => d.objs.foldl stepObj acc) ms) ∧
        (∀ d ∈ ds, ∀ p ∈ d.objs, p.1 ∈ ds.foldl (fun acc d => d.objs.foldl stepObj acc) ms) := by
      intro ds
      induction ds with
      | nil => intro ms; exact ⟨fun _ h => h, fun _ h => nomatch h⟩
      | cons d rest ih =>
          intro ms
          simp only [List.foldl_cons]
          obtain ⟨h_o_mono, h_o_in⟩ := h_stepObj_mem d.objs ms
          obtain ⟨ih_mono, ih_in⟩ := ih (d.objs.foldl stepObj ms)
          refine ⟨fun M₀ hM₀ => ih_mono M₀ (h_o_mono M₀ hM₀), fun d' hd' p hp => ?_⟩
          rcases List.mem_cons.mp hd' with rfl | hmem
          · exact ih_mono p.1 (h_o_in p hp)
          · exact ih_in d' hmem p hp

    have h_allMs_mem : ∀ d ∈ degsL ++ degsR, ∀ p ∈ d.objs, p.1 ∈ allMs :=
      (h_degs_mem (degsL ++ degsR) []).2

    
    have h_mIdxOf : ∀ M ∈ allMs, mIdxOf M < nMs ∧ allMs.getD (mIdxOf M) [] = M := by
      intro M hM
      obtain ⟨i₀, hi₀, hget₀⟩ := List.mem_iff_getElem.mp hM
      have h_pred₀ : khMatchingEq (allMs.getD i₀ []) M = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀, Option.getD_some, hget₀]
        exact h_matchEq_refl M
      have h_some : ((List.range nMs).find? (fun i => khMatchingEq (allMs.getD i []) M)).isSome = true :=
        List.find?_isSome.mpr ⟨i₀, List.mem_range.mpr hi₀, h_pred₀⟩
      obtain ⟨idx, hfind⟩ := Option.isSome_iff_exists.mp h_some
      have hidx_lt : idx < nMs := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hp_idx : khMatchingEq (allMs.getD idx []) M = true :=
        List.find?_some (p := fun i => khMatchingEq (allMs.getD i []) M) hfind
      have hidx_eq : allMs.getD idx [] = M := (h_matchEq _ _).mp hp_idx
      have hmIdx_eq : mIdxOf M = idx := by dsimp [mIdxOf]; rw [hfind]; rfl
      rw [hmIdx_eq]
      exact ⟨hidx_lt, hidx_eq⟩

    have h_mTrie_aux : ∀ k : ℕ, ∀ i < k,
        khTrieGet ((List.range k).foldl (fun tr j => khTrieSet tr j (allMs[j]?)) .empty) i = allMs[i]? := by
      intro k
      induction k with
      | zero => intro i hi; omega
      | succ k ih =>
          intro i hi
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h_trie_get_set]
          by_cases hik : i = k
          · simp [hik]
          · simp [hik, ih i (by omega)]

    have h_getM : ∀ mid < nMs, getM mid = allMs.getD mid [] := by
      intro mid hmid
      dsimp [getM, mTrie]
      rw [h_mTrie_aux nMs mid hmid, ← List.getD_eq_getElem?_getD]

    have h_cyc_row : ∀ (i k₂ : ℕ) (tr1 : KhNatTrie (KhNatTrie ℕ)),
        (∀ i' ≠ i, ∀ j,
          khTrieGet2 ((List.range k₂).foldl (fun tr2 j =>
            khTrieSet2 tr2 i j (some (khCyclesOfMatchings (getM i) (getM j)).length)) tr1) i' j =
          khTrieGet2 tr1 i' j) ∧
        (∀ j < k₂,
          khTrieGet2 ((List.range k₂).foldl (fun tr2 j =>
            khTrieSet2 tr2 i j (some (khCyclesOfMatchings (getM i) (getM j)).length)) tr1) i j =
          some (khCyclesOfMatchings (getM i) (getM j)).length) := by
      intro i k₂
      induction k₂ with
      | zero =>
          intro tr1
          exact ⟨fun _ _ _ => rfl, fun _ hj => by omega⟩
      | succ k₂ ih =>
          intro tr1
          obtain ⟨ih_other, ih_same⟩ := ih tr1
          refine ⟨?_, ?_⟩
          · intro i' hi' j
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h_trie_get2_set2]
            simp [hi', ih_other i' hi' j]
          · intro j hj
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h_trie_get2_set2]
            by_cases hjk : j = k₂
            · simp [hjk]
            · simp [hjk, ih_same j (by omega)]

    have h_cyc_outer : ∀ k₁ : ℕ, ∀ i < k₁, ∀ j < nMs,
        khTrieGet2 ((List.range k₁).foldl (fun tr1 r =>
          (List.range nMs).foldl (fun tr2 c =>
            khTrieSet2 tr2 r c (some (khCyclesOfMatchings (getM r) (getM c)).length)) tr1) .empty) i j =
        some (khCyclesOfMatchings (getM i) (getM j)).length := by
      intro k₁
      induction k₁ with
      | zero => intro i hi; omega
      | succ k₁ ih =>
          intro i hi j hj
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          by_cases hik : i = k₁
          · subst hik
            exact (h_cyc_row i nMs _).2 j hj
          · rw [(h_cyc_row k₁ nMs _).1 i hik j]
            exact ih i (by omega) j hj

    have h_cycLen : ∀ i < nMs, ∀ j < nMs,
        khTrieGet2 cycLenTrie i j = some (khCyclesOfMatchings (getM i) (getM j)).length :=
      h_cyc_outer nMs

    
    let stepDeg (tr : KhNatTrie (KhNatTrie ℕ)) (d : KhTangleDeg) : KhNatTrie (KhNatTrie ℕ) :=
      let aEnc := khEncodeInt d.h
      (List.range d.objs.length).foldl (fun tr' idx =>
        khTrieSet2 tr' aEnc idx (some (mIdxOf (d.objs.getD idx ([], 0)).1))) tr

    have h_stepDeg_aux : ∀ (d : KhTangleDeg) (k : ℕ) (tr : KhNatTrie (KhNatTrie ℕ)),
        (∀ k' ≠ khEncodeInt d.h, ∀ idx,
          khTrieGet2 ((List.range k).foldl (fun tr' j =>
            khTrieSet2 tr' (khEncodeInt d.h) j (some (mIdxOf (d.objs.getD j ([], 0)).1))) tr) k' idx =
          khTrieGet2 tr k' idx) ∧
        (∀ idx < k,
          khTrieGet2 ((List.range k).foldl (fun tr' j =>
            khTrieSet2 tr' (khEncodeInt d.h) j (some (mIdxOf (d.objs.getD j ([], 0)).1))) tr)
            (khEncodeInt d.h) idx =
          some (mIdxOf (d.objs.getD idx ([], 0)).1)) := by
      intro d k
      induction k with
      | zero => intro tr; exact ⟨fun _ _ _ => rfl, fun _ h => by omega⟩
      | succ k ih =>
          intro tr
          obtain ⟨ih_other, ih_same⟩ := ih tr
          refine ⟨?_, ?_⟩
          · intro k' hk' idx
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h_trie_get2_set2]
            simp only [hk', false_and, ↓reduceIte]
            exact ih_other k' hk' idx
          · intro idx hidx
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h_trie_get2_set2]
            by_cases hik : idx = k
            · subst hik; simp only [true_and, ↓reduceIte]
            · simp only [true_and, hik, ↓reduceIte]
              exact ih_same idx (by omega)

    have h_stepDeg_preserve : ∀ (rest : List KhTangleDeg) (tr : KhNatTrie (KhNatTrie ℕ)) (k₀ idx : ℕ),
        k₀ ∉ rest.map (fun d => khEncodeInt d.h) →
        khTrieGet2 (rest.foldl stepDeg tr) k₀ idx = khTrieGet2 tr k₀ idx := by
      intro rest
      induction rest with
      | nil => intro _ _ _ _; rfl
      | cons d rs ih =>
          intro tr k₀ idx hnot
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          simp only [List.foldl_cons]
          rw [ih (stepDeg tr d) k₀ idx hnot.2]
          exact (h_stepDeg_aux d d.objs.length tr).1 k₀ hnot.1 idx

    have h_midTrie_spec : ∀ (ds : List KhTangleDeg) (tr : KhNatTrie (KhNatTrie ℕ)),
        (ds.map (fun d => khEncodeInt d.h)).Nodup →
        ∀ d ∈ ds, ∀ idx < d.objs.length,
          khTrieGet2 (ds.foldl stepDeg tr) (khEncodeInt d.h) idx =
            some (mIdxOf (d.objs.getD idx ([], 0)).1) := by
      intro ds
      induction ds with
      | nil => intro _ _ _ hm; nomatch hm
      | cons d₀ rs ih =>
          intro tr hnd d hd idx hidx
          simp only [List.map_cons, List.nodup_cons] at hnd
          simp only [List.foldl_cons]
          rcases List.mem_cons.mp hd with rfl | hmem
          · rw [h_stepDeg_preserve rs (stepDeg tr d) (khEncodeInt d.h) idx hnd.1]
            exact (h_stepDeg_aux d d.objs.length tr).2 idx hidx
          · exact ih (stepDeg tr d₀) hnd.2 d hmem idx hidx

    have hNdL_enc : (degsL.map (fun d => khEncodeInt d.h)).Nodup := by
      have hm := hNdL.map h_enc_inj
      rw [List.map_map] at hm
      exact hm
    have hNdR_enc : (degsR.map (fun d => khEncodeInt d.h)).Nodup := by
      have hm := hNdR.map h_enc_inj
      rw [List.map_map] at hm
      exact hm

    have h_midL : ∀ dL ∈ degsL, ∀ iL < dL.objs.length,
        khTrieGet2 midLTrie (khEncodeInt dL.h) iL = some (mIdxOf (dL.objs.getD iL ([], 0)).1) :=
      h_midTrie_spec degsL .empty hNdL_enc
    have h_midR : ∀ dR ∈ degsR, ∀ iR < dR.objs.length,
        khTrieGet2 midRTrie (khEncodeInt dR.h) iR = some (mIdxOf (dR.objs.getD iR ([], 0)).1) :=
      h_midTrie_spec degsR .empty hNdR_enc

    
    let BasisSt :=
      (ℕ × ℕ × ℕ) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) ×
      List (ℤ × ℕ × ℤ × ℕ)
    let hLo := hMid - 1
    let hHi := hMid + 1
    let initBasis : BasisSt := ((0, 0, 0), .empty, [])
    have h_ite_c1 : ∀ {cond : Bool} {x y : BasisSt},
        x.1.2.1 = 0 → y.1.2.1 = 0 → (if cond then x else y).1.2.1 = 0 := by
      intro cond x y hx hy; cases cond <;> assumption
    have h_ite_true_c1 : ∀ {cond : Bool} {x y : BasisSt},
        cond = true → x.1.2.1 = 0 → (if cond then x else y).1.2.1 = 0 := by
      intro cond x y hcond hx; rw [hcond]; exact hx
    have h_ite_false_c1 : ∀ {cond : Bool} {x y : BasisSt},
        cond = false → y.1.2.1 = 0 → (if cond then x else y).1.2.1 = 0 := by
      intro cond x y hcond hy; rw [hcond]; exact hy

    have h_basis_loop_zero : ∀ (dsL dsR : List KhTangleDeg)
        (mLT mRT cLT : KhNatTrie (KhNatTrie ℕ)),
        (∀ dL ∈ dsL, ∀ dR ∈ dsR, dL.h + dR.h = hMid →
          ∀ iL < dL.objs.length, ∀ iR < dR.objs.length,
          let qL := (dL.objs.getD iL ([], 0)).2
          let qR := (dR.objs.getD iR ([], 0)).2
          let c : ℤ := (((khTrieGet2 cLT
            ((khTrieGet2 mLT (khEncodeInt dL.h) iL).getD 0)
            ((khTrieGet2 mRT (khEncodeInt dR.h) iR).getD 0)).getD 0 : ℕ) : ℤ)
          qTarget - qL - qR + c < 0 ∨ 2 * c < qTarget - qL - qR + c) →
        (dsL.foldl (fun stL dL =>
          let a := dL.h
          let aEnc := khEncodeInt a
          dsR.foldl (fun stR dR =>
            let b := dR.h
            let bEnc := khEncodeInt b
            let h := a + b
            if !khIntLe hLo h || !khIntLe h hHi then stR
            else
              let degSlot : ℕ := if khIntEq h hLo then 0 else if khIntEq h hMid then 1 else 2
              (List.range dL.objs.length).foldl (fun stIL iL =>
                let (_, qL) := dL.objs.getD iL ([], 0)
                let midL := (khTrieGet2 mLT aEnc iL).getD 0
                (List.range dR.objs.length).foldl (fun ((c0, c1, c2), pTr, actRev) iR =>
                  let (_, qR) := dR.objs.getD iR ([], 0)
                  let midR := (khTrieGet2 mRT bEnc iR).getD 0
                  let c := (khTrieGet2 cLT midL midR).getD 0
                  let twoPop : ℤ := qTarget - qL - qR + (c : ℤ)
                  if !khIntNonneg twoPop || !khIntLe twoPop (2 * (c : ℤ)) || !khIntEven twoPop then
                    ((c0, c1, c2), pTr, actRev)
                  else
                    let reqPop : ℕ := twoPop.toNat >>> 1
                    let baseGid : ℕ := if Nat.beq degSlot 0 then c0 else if Nat.beq degSlot 1 then c1 else c2
                    let (added, bMap) := (List.range (1 <<< c)).foldl (fun (cnt, bm) bits =>
                      if Nat.beq (khPopcount bits) reqPop then
                        (cnt + 1, khTrieSet bm bits (some (baseGid + cnt)))
                      else (cnt, bm)) (0, .empty)
                    if Nat.beq added 0 then ((c0, c1, c2), pTr, actRev)
                    else
                      let newCounts :=
                        if Nat.beq degSlot 0 then (c0 + added, c1, c2)
                        else if Nat.beq degSlot 1 then (c0, c1 + added, c2)
                        else (c0, c1, c2 + added)
                      (newCounts,
                       khTrieSet4 pTr aEnc iL bEnc iR (some (degSlot, bMap)),
                       if Nat.blt degSlot 2 then (a, iL, b, iR) :: actRev else actRev))
                  stIL) stR) stL) initBasis).1.2.1 = 0 := by
      intro dsL dsR mLT mRT cLT hIdxDisj
      apply h_foldl_inv (fun st : BasisSt => st.1.2.1 = 0) _ dsL initBasis rfl
      intro stL dL hdL hstL
      apply h_foldl_inv (fun st : BasisSt => st.1.2.1 = 0) _ dsR stL hstL
      intro stR dR hdR hstR
      dsimp only
      by_cases h_outWin : (!khIntLe hLo (dL.h + dR.h) || !khIntLe (dL.h + dR.h) hHi) = true
      · exact h_ite_true_c1 h_outWin hstR
      · have h_inWin : (!khIntLe hLo (dL.h + dR.h) || !khIntLe (dL.h + dR.h) hHi) = false :=
          Bool.eq_false_iff.mpr h_outWin
        refine h_ite_false_c1 h_inWin ?_
        let h := dL.h + dR.h
        let degSlot : ℕ := if khIntEq h hLo then 0 else if khIntEq h hMid then 1 else 2
        apply h_foldl_inv (fun st : BasisSt => st.1.2.1 = 0) _ (List.range dL.objs.length) stR hstR
        intro stIL iL hiL_mem hstIL
        have hiL : iL < dL.objs.length := List.mem_range.mp hiL_mem
        apply h_foldl_inv (fun st : BasisSt => st.1.2.1 = 0) _ (List.range dR.objs.length) stIL hstIL
        rintro ⟨⟨c0, c1, c2⟩, pTr, actRev⟩ iR hiR_mem hc1
        dsimp only at hc1 ⊢
        have hiR : iR < dR.objs.length := List.mem_range.mp hiR_mem
        cases hslot1 : Nat.beq degSlot 1
        · refine h_ite_c1 hc1 (h_ite_c1 hc1 ?_)
          cases Nat.beq degSlot 0 <;> exact hc1
        · refine h_ite_true_c1 ?_ hc1
          have hdeg1 : degSlot = 1 := (h_beq_t _ _).mp hslot1
          have hh_eq : dL.h + dR.h = hMid := by
            dsimp [degSlot, h] at hdeg1
            cases hlo_eq : khIntEq (dL.h + dR.h) hLo
            · rw [hlo_eq] at hdeg1
              cases hmid_eq : khIntEq (dL.h + dR.h) hMid
              · rw [hmid_eq] at hdeg1; simp at hdeg1
              · exact (h_intEq _ _).mp hmid_eq
            · rw [hlo_eq] at hdeg1; simp at hdeg1
          let cVal : ℕ := (khTrieGet2 cLT
            ((khTrieGet2 mLT (khEncodeInt dL.h) iL).getD 0)
            ((khTrieGet2 mRT (khEncodeInt dR.h) iR).getD 0)).getD 0
          let twoPop : ℤ := qTarget - (dL.objs.getD iL ([], 0)).2 - (dR.objs.getD iR ([], 0)).2 + (cVal : ℤ)
          change ((!khIntNonneg twoPop || !khIntLe twoPop (2 * (cVal : ℤ))) || !khIntEven twoPop) = true
          rcases hIdxDisj dL hdL dR hdR hh_eq iL hiL iR hiR with hneg | hgt
          · have hnn : khIntNonneg twoPop = false :=
              Bool.eq_false_iff.mpr (fun ht => by
                have h0 : 0 ≤ twoPop := (h_intNonneg twoPop).mp ht
                dsimp [twoPop, cVal] at h0 hneg
                omega)
            simp [hnn]
          · have hle : khIntLe twoPop (2 * (cVal : ℤ)) = false :=
              Bool.eq_false_iff.mpr (fun ht => by
                have h0 : twoPop ≤ 2 * (cVal : ℤ) := (h_intLe _ _).mp ht
                dsimp [twoPop, cVal] at h0 hgt
                omega)
            simp [hle]

    have h_basis_c1 := h_basis_loop_zero degsL degsR midLTrie midRTrie cycLenTrie (by
      intro dL hdL dR hdR hh_eq iL hiL iR hiR
      dsimp only
      let pL := dL.objs[iL]'hiL
      let pR := dR.objs[iR]'hiR
      have hpL_mem : pL ∈ dL.objs := List.getElem_mem hiL
      have hpR_mem : pR ∈ dR.objs := List.getElem_mem hiR
      have hpL_getD : dL.objs.getD iL ([], 0) = pL := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some]
      have hpR_getD : dR.objs.getD iR ([], 0) = pR := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiR, Option.getD_some]
      have hpL_all : pL.1 ∈ allMs :=
        h_allMs_mem dL (List.mem_append_left _ hdL) pL hpL_mem
      have hpR_all : pR.1 ∈ allMs :=
        h_allMs_mem dR (List.mem_append_right _ hdR) pR hpR_mem
      obtain ⟨hmidL_lt, hmidL_get⟩ := h_mIdxOf pL.1 hpL_all
      obtain ⟨hmidR_lt, hmidR_get⟩ := h_mIdxOf pR.1 hpR_all
      have h_midL_val : (khTrieGet2 midLTrie (khEncodeInt dL.h) iL).getD 0 = mIdxOf pL.1 := by
        rw [h_midL dL hdL iL hiL, hpL_getD]; rfl
      have h_midR_val : (khTrieGet2 midRTrie (khEncodeInt dR.h) iR).getD 0 = mIdxOf pR.1 := by
        rw [h_midR dR hdR iR hiR, hpR_getD]; rfl
      have h_c_val :
          (khTrieGet2 cycLenTrie
            ((khTrieGet2 midLTrie (khEncodeInt dL.h) iL).getD 0)
            ((khTrieGet2 midRTrie (khEncodeInt dR.h) iR).getD 0)).getD 0 =
          (khCyclesOfMatchings pL.1 pR.1).length := by
        rw [h_midL_val, h_midR_val, h_cycLen _ hmidL_lt _ hmidR_lt,
            h_getM _ hmidL_lt, h_getM _ hmidR_lt, hmidL_get, hmidR_get]
        rfl
      rw [hpL_getD, hpR_getD, h_c_val]
      exact hDisj dL hdL dR hdR hh_eq pL hpL_mem pR hpR_mem)

    
    let E := khClosedPairThreeTerm TL hL_lo hL_hi TR qTarget hMid
    have h_En1 : E.n1 = 0 := h_basis_c1
    intro x _
    refine ⟨fun _ => 0, funext (fun j => Fin.elim0 (h_En1 ▸ j))⟩

  
  refine ⟨?_, ?_⟩
  · intro q hq
    apply h_exact_of_disj q 1
    intro dL hdL dR hdR hh pL hpL pR hpR
    have h11 := hUpBounds dL hdL dR hdR hh pL hpL pR hpR
    exact Or.inr (by omega)
  · intro q hq
    apply h_exact_of_disj q (-1)
    intro dL hdL dR hdR hh pL hpL pR hpR
    have hm5 := hLoBounds dL hdL dR hdR hh pL hpL pR hpR
    exact Or.inl (by omega)

