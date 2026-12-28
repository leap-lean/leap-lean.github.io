import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Assembly.Prep01
import Submission.PiccirilloComputation.Part01
import Submission.PiccirilloComputation.Part18

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem kh_closed_pair_eval_batch_eq : TrieAndFracSpec →
    (∀ (B : List ℕ) (mA0 : KhMatching) (maskA : ℕ) (mA1 mFixed : KhMatching),
      khClosedPairBlockFast B mA0 maskA mA1 mFixed = khClosedPairBlock B mA0 maskA mA1 mFixed) →
    KhLazyPairFoundations →
    ∀ (TL : KhTangleComplex) (hL_lo hL_hi : ℤ) (TR : KhTangleComplex) (qTarget hMid : ℤ)
      (nMs : ℕ) (mVec : KhVec256 KhMatching) (midLMap midRMap : KhNatTrie (ℕ × ℕ))
      (n0 n1 n2 nQ1 nQ2 : ℕ) (pairBW : KhNatTrie (KhNatTrie ℕ))
      (quadVec1 : KhVec65536 KhTargetQuadInfo) (gidToQ1 : KhVec65536 ℕ)
      (quadVec2 : KhVec65536 KhTargetQuadInfo) (gidToQ2 : KhVec65536 ℕ),
      khValidDiffSrcBool TL = true →
      khValidDiffSrcBool TR = true →
      KhLazyPrecompSpec TL hL_lo hL_hi TR qTarget hMid nMs mVec midLMap midRMap
        n0 n1 n2 nQ1 nQ2 pairBW quadVec1 gidToQ1 quadVec2 gidToQ2 →
      let E := khClosedPairThreeTerm TL hL_lo hL_hi TR qTarget hMid
      (∀ js : List ℕ, (∀ j ∈ js, j < E.n1) →
        khPairEvalBatch TL hL_lo hL_hi TR qTarget hMid mVec midLMap midRMap pairBW
          false n1 nQ1 quadVec1 gidToQ1 js =
          js.map (fun j => (khTrieGet E.dInByTgt j).getD [])) ∧
      (∀ ks : List ℕ, (∀ k ∈ ks, k < E.n2) →
        khPairEvalBatch TL hL_lo hL_hi TR qTarget hMid mVec midLMap midRMap pairBW
          true n2 nQ2 quadVec2 gidToQ2 ks =
          ks.map (fun k => (khTrieGet E.dOutByTgt k).getD [])) :=
by
  intro hTF hBlkEq hFound TL hL_lo hL_hi TR qTarget hMid
    nMs mVec midLMap midRMap n0 n1 n2 nQ1 nQ2 pairBW
    quadVec1 gidToQ1 quadVec2 gidToQ2 hValidL hValidR hPre

  rcases hTF with ⟨tf_can_emp, tf_can_set, tf_can2_emp, tf_can2_set,
    tf_get_set, tf_get2_set2, tf_get4_set4, _tf_get5_set5,
    _tf_isEmpty_get, tf_isEmpty_iff, tf_toList, tf_enc_inj,
    tf_intLe, tf_intEq, _tf_intNonneg, _tf_intEven,
    _tf_pop0, _tf_pop_range,
    tf_wf_zero, tf_wf_one, tf_wf_negOne, tf_wf_wt, tf_wf_norm,
    tf_isZero_iff, tf_rat_zero, tf_rat_one, tf_rat_negOne, tf_rat_wt,
    tf_add, tf_mul, _tf_rest⟩

  rcases hFound with ⟨f_rNat, f_pingNat, f_rInt, f_rFrac, _f_rMatch,
    f_foldl, f_v256_const, _f_v256_setOpt, f_v256_set,
    f_v4096_const, f_v4096_setOpt, f_v65536_const, f_v65536_setOpt,
    f_getFast, f_get2Fast, f_strictSetForceOpt, f_strictSet, f_strictSet2,
    _f_incNodup, _f_matchEq, _f_popFast, _f_key10, _f_key12, f_key24,
    _f_lane4, _f_lane16, f_ctz, f_halfInt⟩

  unfold KhLazyPrecompSpec at hPre
  dsimp only at hPre
  obtain ⟨P, hP_def⟩ : ∃ P, khBuildPairPrecomp TL hL_lo hL_hi TR qTarget hMid = P := ⟨_, rfl⟩
  rw [hP_def] at hPre

  rcases hPre with ⟨_hp_n0, hp_n1, hp_n2,
    hp_n1_le, hp_n2_le, hp_nQ1_le, hp_nQ2_le,
    hp_nQ1_zero, hp_nQ2_zero, hp_front,
    _hp_nodupL, _hp_nodupR, hp_nMs_le, hp_mVec,
    hp_midL, hp_midR, hp_outL, hp_outR, hp_encBds,
    hp_actNodup, hp_actIff, hp_pairTrie, hp_pairBW,
    hp_slot1, hp_slot2⟩
  rw [← hP_def] at hp_n1 hp_n2 hp_nQ1_zero hp_nQ2_zero

  let degsL := TL.degs.filter (fun d => khIntLe hL_lo d.h && khIntLe d.h hL_hi)
  let degsR := TR.degs
  let getM (mid : ℕ) : KhMatching := (khTrieGet P.mTrie mid).getD []
  have h_eta3 : ∀ {α β γ : Type} (u : α × β × γ), (u.1, u.2.1, u.2.2) = u :=
    fun ⟨_, _, _⟩ => rfl

  
  have h_ble_iff : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => of_eq Nat.ble_eq
  have h_beq_iff : ∀ a b : ℕ, Nat.beq a b = true ↔ a = b := fun _ _ => of_eq Nat.beq_eq
  have h_beq_false : ∀ a b : ℕ, Nat.beq a b = false ↔ a ≠ b := by
    intro a b; rw [Bool.eq_false_iff, Ne, h_beq_iff]
  have h_intEq_false : ∀ a b : ℤ, khIntEq a b = false ↔ a ≠ b := by
    intro a b; rw [Bool.eq_false_iff, Ne, tf_intEq]
  have h_get2_as_get : ∀ {α : Type} (t : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ),
      khTrieGet ((khTrieGet t k1).getD .empty) k2 = khTrieGet2 t k1 k2 := by
    intro α t k1 k2; unfold khTrieGet2; cases khTrieGet t k1 <;> rfl

  
  have h_some_id : ∀ {α : Type} (a a' : α), (some a : Option α) = some a' → a' = a :=
    fun _ _ h => (Option.some.inj h).symm
  have h_rfVec16 : ∀ {α : Type} (v v' : KhVec16 α), khReifyVec16 v = some v' → v' = v := by
    intro α v v' h; cases v; exact (Option.some.inj h).symm
  have h_rfTrie : ∀ {α : Type} (t t' : KhNatTrie α), khReifyTrie t = some t' → t' = t := by
    intro α t t' h; cases t <;> exact (Option.some.inj h).symm
  have h_rfOpt : ∀ {α : Type} (ra : α → Option α),
      (∀ a a', ra a = some a' → a' = a) →
      ∀ o o', khReifyOpt ra o = some o' → o' = o := by
    intro α ra hra o o' h
    cases o with
    | none => exact (Option.some.inj h).symm
    | some x =>
        dsimp only [khReifyOpt] at h
        cases hx : ra x with
        | none => rw [hx] at h; cases h
        | some x' => rw [hx] at h; rw [← Option.some.inj h, hra x x' hx]
  have h_rfPair : ∀ {α β : Type} (ra : α → Option α) (rb : β → Option β),
      (∀ a a', ra a = some a' → a' = a) →
      (∀ b b', rb b = some b' → b' = b) →
      ∀ p p', khReifyPair ra rb p = some p' → p' = p := by
    rintro α β ra rb hra hrb ⟨a, b⟩ p' h
    dsimp only [khReifyPair] at h
    cases ha : ra a with
    | none => rw [ha] at h; cases h
    | some a' =>
        cases hb : rb b with
        | none => rw [ha, hb] at h; cases h
        | some b' => rw [ha, hb] at h; rw [← Option.some.inj h, hra a a' ha, hrb b b' hb]
  have h_rfHead : ∀ {α : Type} (ra : α → Option α),
      (∀ a a', ra a = some a' → a' = a) →
      ∀ xs ys, khReifyHead ra xs = some ys → ys = xs := by
    intro α ra hra xs ys h
    cases xs with
    | nil => exact (Option.some.inj h).symm
    | cons x rest =>
        dsimp only [khReifyHead] at h
        cases hx : ra x with
        | none => rw [hx] at h; cases h
        | some x' =>
            rw [hx, hra x x' hx] at h
            cases rest <;> exact (Option.some.inj h).symm
  have h_rfRev : ∀ {α : Type} (ra : α → Option α),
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
            rw [ih (x' :: acc) ys h, hra x x' hx, List.reverse_cons, List.append_assoc, List.singleton_append]
  have h_rfList : ∀ {α : Type} (ra : α → Option α),
      (∀ x y, ra x = some y → y = x) →
      ∀ (xs ys : List α), khReifyList ra xs = some ys → ys = xs := by
    intro α ra hra xs ys h
    unfold khReifyList at h
    cases hrev : khReifyRevAux ra xs [] with
    | none => rw [hrev] at h; cases h
    | some rev =>
        rw [hrev] at h
        have h1 : rev = xs.reverse := by rw [h_rfRev ra hra xs [] rev hrev, List.append_nil]
        have h2 : ys = rev.reverse := by rw [h_rfRev some h_some_id rev [] ys h, List.append_nil]
        rw [h2, h1, List.reverse_reverse]

  have h_rfInEdge : ∀ (a a' : List (ℕ × KhCobLinComb)),
      khReifyHead (khReifyPair khReifyNat (khReifyHead some)) a = some a' → a' = a :=
    h_rfHead _ (h_rfPair khReifyNat _ f_rNat (h_rfHead some h_some_id))
  have h_rfOptVec : ∀ (a a' : Option (KhVec4096 (List (ℕ × KhCobLinComb)))),
      khReifyOpt khReifyVec16 a = some a' → a' = a :=
    h_rfOpt khReifyVec16 h_rfVec16
  have h_rfPairB : ∀ (a a' : KhVec256 (KhNatTrie ℤ) × KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))),
      khReifyPair khReifyVec16 khReifyTrie a = some a' → a' = a :=
    h_rfPair khReifyVec16 khReifyTrie h_rfVec16 h_rfTrie
  have h_rfTs : ∀ (a a' : List (ℕ × ℕ × ℕ)),
      khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat)) a = some a' → a' = a :=
    h_rfList _ (h_rfPair khReifyNat _ f_rNat (h_rfPair khReifyNat khReifyNat f_rNat f_rNat))
  have h_rfRow : ∀ (a a' : List (ℕ × KhFrac)),
      khReifyList (khReifyPair khReifyNat khReifyFrac) a = some a' → a' = a :=
    h_rfList _ (h_rfPair khReifyNat khReifyFrac f_rNat f_rFrac)

  
  have h_tb_lor : ∀ a b j : ℕ, (Nat.lor a b).testBit j = (a.testBit j || b.testBit j) :=
    fun a b j => Nat.testBit_or a b j
  have h_tb_shl1 : ∀ i j : ℕ, (Nat.shiftLeft 1 i).testBit j = decide (j = i) := by
    intro i j
    change ((1 : ℕ) <<< i).testBit j = decide (j = i)
    rw [Nat.testBit_shiftLeft]
    by_cases hji : j = i
    · subst hji; simp
    · by_cases hlt : j < i
      · have hd1 : decide (j ≥ i) = false := decide_eq_false (by omega)
        have hd2 : decide (j = i) = false := decide_eq_false hji
        rw [hd1, hd2, Bool.false_and]
      · have hpos : 1 ≤ j - i := by omega
        have hpow : 1 < 2 ^ (j - i) :=
          lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hpos)
        have htb0 : (1 : ℕ).testBit (j - i) = false := Nat.testBit_lt_two_pow hpow
        have hd2 : decide (j = i) = false := decide_eq_false hji
        rw [htb0, hd2, Bool.and_false]
  have h_bit_extract : ∀ m k : ℕ, Nat.beq (Nat.land (Nat.shiftRight m k) 1) 1 = m.testBit k := by
    intro m k
    let u := Nat.land (Nat.shiftRight m k) 1
    have hu_lt : u < 2 := by
      change (m >>> k) &&& (2 ^ 1 - 1) < 2
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have hu_tb : u.testBit 0 = m.testBit k := by
      change ((m >>> k) &&& 1).testBit 0 = m.testBit k
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
      have h1 : (1 : ℕ).testBit 0 = true := by decide
      have hk0 : k + 0 = k := by omega
      rw [h1, Bool.and_true, hk0]
    change Nat.beq u 1 = m.testBit k
    rw [← hu_tb]
    rcases (by omega : u = 0 ∨ u = 1) with hu | hu <;> rw [hu] <;> decide
  have h_prod_match : ∀ {α β γ : Type} (p : α × β) (k : α → β → γ),
      (match p with | (a, b) => k a b) = k p.1 p.2 := fun ⟨_, _⟩ _ => rfl
  have h_lt_two_pow : ∀ k m : ℕ, (∀ j ≥ k, m.testBit j = false) → m < 2 ^ k := by
    intro k m h
    have h_shr : m >>> k = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_shiftRight, Nat.zero_testBit]
      exact h (k + i) (by omega)
    rw [Nat.shiftRight_eq_div_pow] at h_shr
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)).mp h_shr

  have h_filter_mono : ∀ (xs : List ℕ) (p1 p2 : ℕ → Bool),
      (∀ x, p2 x = true → p1 x = true) → (xs.filter p2).length ≤ (xs.filter p1).length := by
    intro xs p1 p2 hsub
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.filter_cons]
        cases hx2 : p2 x
        · cases p1 x <;> simp <;> omega
        · rw [hsub x hx2]; simp; omega
  have h_filter_strict_dec : ∀ (xs : List ℕ) (p1 p2 : ℕ → Bool),
      (∀ x, p2 x = true → p1 x = true) →
      (∃ x0 ∈ xs, p1 x0 = true ∧ p2 x0 = false) →
      (xs.filter p2).length + 1 ≤ (xs.filter p1).length := by
    intro xs p1 p2 hsub
    induction xs with
    | nil => rintro ⟨_, hx, _⟩; cases hx
    | cons x xs ih =>
        rintro ⟨x0, hx0, hp1, hp2⟩
        simp only [List.filter_cons]
        cases hx2 : p2 x
        · cases hx1 : p1 x
          · rcases List.mem_cons.mp hx0 with rfl | hmem
            · rw [hx1] at hp1; cases hp1
            · exact ih ⟨x0, hmem, hp1, hp2⟩
          · have hle := h_filter_mono xs p1 p2 hsub
            simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
            omega
        · rw [hsub x hx2]
          rcases List.mem_cons.mp hx0 with rfl | hmem
          · rw [hx2] at hp2; cases hp2
          · have hlt := ih ⟨x0, hmem, hp1, hp2⟩
            simp only [↓reduceIte, List.length_cons]
            omega

  have h_nodup_snd_uniq : ∀ {α β : Type} (ps : List (α × β)) (a1 a2 : α) (b : β),
      (ps.map Prod.snd).Nodup → (a1, b) ∈ ps → (a2, b) ∈ ps → a1 = a2 := by
    intro α β ps a1 a2 b
    induction ps with
    | nil => intro _ h1 _; cases h1
    | cons p rest ih =>
        intro hnd h1 h2
        simp only [List.map_cons, List.nodup_cons] at hnd
        rcases hnd with ⟨hnot, hnd_rest⟩
        rcases List.mem_cons.mp h1 with rfl | hm1 <;> rcases List.mem_cons.mp h2 with heq | hm2
        · exact (Prod.mk.inj heq).1.symm
        · exfalso; exact hnot (List.mem_map.mpr ⟨(a2, b), hm2, rfl⟩)
        · subst heq; exfalso; exact hnot (List.mem_map.mpr ⟨(a1, b), hm1, rfl⟩)
        · exact ih hnd_rest hm1 hm2

  have h_nodup_delta_sum : ∀ {α : Type} [DecidableEq α] (qs : List α) (q0 : α) (v : ℚ),
      qs.Nodup → q0 ∈ qs → (qs.map (fun q => if q = q0 then v else 0)).sum = v := by
    intro α _ qs q0 v
    induction qs with
    | nil => intro _ hm; cases hm
    | cons q rest ih =>
        intro hnd hm
        rw [List.nodup_cons] at hnd
        rcases hnd with ⟨hq_not, hnd_rest⟩
        simp only [List.map_cons, List.sum_cons]
        by_cases hqq : q = q0
        · subst hqq
          have hz : (rest.map (fun x => if x = q then v else 0)).sum = 0 := by
            apply List.sum_eq_zero
            intro y hy
            rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
            have hne : x ≠ q := fun he => hq_not (he ▸ hx)
            simp [hne]
          simp [hz]
        · rcases List.mem_cons.mp hm with rfl | hm_rest
          · exact absurd rfl hqq
          · simp [hqq, ih hnd_rest hm_rest]

  have h_nodup_group : ∀ {α ε : Type} [DecidableEq α] (qs : List α) (xs : List ε)
      (key : ε → α) (w : ε → ℚ),
      qs.Nodup →
      (∀ e ∈ xs, w e ≠ 0 → key e ∈ qs) →
      (qs.map (fun q => ((xs.filter (fun e => decide (key e = q))).map w).sum)).sum =
        (xs.map w).sum := by
    intro α ε _ qs xs key w hnd
    induction xs with
    | nil => intro _; simp
    | cons e rest ih =>
        intro hsupp
        have h_split : qs.map (fun q => (((e :: rest).filter (fun x => decide (key x = q))).map w).sum) =
            qs.map (fun q => (if q = key e then w e else 0) +
              ((rest.filter (fun x => decide (key x = q))).map w).sum) := by
          apply List.map_congr_left
          intro q _
          simp only [List.filter_cons]
          by_cases hqe : key e = q
          · rw [decide_eq_true hqe]; simp [hqe.symm]
          · rw [decide_eq_false hqe]
            have hne : q ≠ key e := fun h => hqe h.symm
            simp [hne]
        rw [h_split, List.sum_map_add, ih (fun x hx => hsupp x (List.mem_cons_of_mem e hx))]
        simp only [List.map_cons, List.sum_cons]
        apply congr_arg (fun x => x + _)
        by_cases hwe : w e = 0
        · rw [hwe]
          apply List.sum_eq_zero
          intro y hy
          rcases List.mem_map.mp hy with ⟨q, _, rfl⟩
          simp
        · exact h_nodup_delta_sum qs (key e) (w e) hnd (hsupp e List.mem_cons_self hwe)

  
  
  
  let OkCoeff (f : KhFrac) : Prop := f.2.2 = 1 ∨ f.2.2 = 2
  have h_inDeg_loop : ∀ (nTgt : ℕ) (rest : List ((ℕ × ℕ) × KhCobLinComb))
      (vec v : KhVec4096 (List (ℕ × KhCobLinComb))),
      nTgt ≤ 4096 →
      khBuildInDegVec.loop nTgt rest vec = some v →
      (∀ e ∈ rest, ∀ p ∈ e.2, IsWfFrac p.2 ∧ OkCoeff p.2) ∧
      (∀ j < nTgt,
        khVec4096Get v j =
          (((rest.filter (fun e => Nat.beq e.1.2 j)).map (fun e => (e.1.1, e.2)))).reverse ++
            khVec4096Get vec j) := by
    intro nTgt rest
    induction rest with
    | nil =>
        intro vec v _ h
        unfold khBuildInDegVec.loop at h
        rw [← Option.some.inj h]
        exact ⟨(fun _ hm => nomatch hm), fun _ _ => rfl⟩
    | cons e rest ih =>
        rcases e with ⟨⟨srcIdx, tgtIdx⟩, lc⟩
        intro vec v hnTgt h
        unfold khBuildInDegVec.loop at h
        cases ht : Nat.ble (Nat.add tgtIdx 1) nTgt
        · rw [ht] at h; cases h
        · have ht_le : tgtIdx + 1 ≤ nTgt := (h_ble_iff _ _).mp ht
          cases hok : lc.all (fun p =>
            match p with
            | (m, (_, cn, cd)) =>
                Nat.ble (Nat.add m 1) 256 && !Nat.beq cn 0 &&
                (Nat.beq cd 1 || (Nat.beq cd 2 && Nat.beq (Nat.land cn 1) 1)))
          · rw [ht, hok] at h; cases h
          · rw [ht, hok] at h
            dsimp only at h
            rcases hset : khVec4096SetOpt (khReifyHead (khReifyPair khReifyNat (khReifyHead some)))
              vec tgtIdx ((srcIdx, lc) :: khVec4096Get vec tgtIdx) with _ | vec'
            · rw [hset] at h; cases h
            · rw [hset] at h
              obtain ⟨hRestOk, hRestGet⟩ := ih vec' v hnTgt h
              refine ⟨?_, ?_⟩
              · intro e' he' p hp
                rcases List.mem_cons.mp he' with rfl | hm_rest
                · rcases p with ⟨m, pos, cn, cd⟩
                  have hp_ok := List.all_eq_true.mp hok (m, (pos, cn, cd)) hp
                  dsimp only at hp_ok
                  have hcd := ((Bool.and_eq_true _ _).mp hp_ok).2
                  rcases (Bool.or_eq_true _ _).mp hcd with h1 | h2
                  · have hc1 : cd = 1 := (h_beq_iff cd 1).mp h1
                    exact ⟨by dsimp [IsWfFrac]; omega, Or.inl hc1⟩
                  · have hc2 : cd = 2 := (h_beq_iff cd 2).mp ((Bool.and_eq_true _ _).mp h2).1
                    exact ⟨by dsimp [IsWfFrac]; omega, Or.inr hc2⟩
                · exact hRestOk e' hm_rest p hp
              · intro j hj
                have hget' := f_v4096_setOpt _ vec vec' tgtIdx _ h_rfInEdge (by omega) hset j (by omega)
                rw [hRestGet j hj, hget']
                cases hbeq : Nat.beq tgtIdx j
                · have hne : j ≠ tgtIdx := fun he => by
                    rw [he, (h_beq_iff tgtIdx tgtIdx).mpr rfl] at hbeq; cases hbeq
                  rw [if_neg hne]
                  simp only [List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
                · have heq : j = tgtIdx := ((h_beq_iff tgtIdx j).mp hbeq).symm
                  subst heq
                  rw [if_pos rfl]
                  simp only [List.filter_cons, hbeq, ↓reduceIte, List.map_cons,
                    List.reverse_cons, List.append_assoc, List.singleton_append]

  have h_inDeg_spec : ∀ (nTgt : ℕ) (diff : List ((ℕ × ℕ) × KhCobLinComb))
      (v : KhVec4096 (List (ℕ × KhCobLinComb))),
      nTgt ≤ 4096 →
      khBuildInDegVec nTgt diff = some v →
      (∀ e ∈ diff, ∀ p ∈ e.2, IsWfFrac p.2 ∧ OkCoeff p.2) ∧
      (∀ j < nTgt,
        khVec4096Get v j = (((diff.filter (fun e => Nat.beq e.1.2 j)).map (fun e => (e.1.1, e.2)))).reverse) := by
    intro nTgt diff v hnTgt h
    unfold khBuildInDegVec at h
    obtain ⟨h1, h2⟩ := h_inDeg_loop nTgt diff (khVec4096Const []) v hnTgt h
    refine ⟨h1, fun j hj => ?_⟩
    rw [h2 j hj, f_v4096_const, List.append_nil]

  let InCacheInv (T : KhTangleComplex) (midMap : KhNatTrie (ℕ × ℕ))
      (cache : KhNatTrie (Option (KhVec4096 (List (ℕ × KhCobLinComb))))) : Prop :=
    ∀ (k : ℕ) (optV : Option (KhVec4096 (List (ℕ × KhCobLinComb)))),
      khTrieGet cache k = some optV →
      ∃ (h1 : ℤ) (v : KhVec4096 (List (ℕ × KhCobLinComb))),
        k = khEncodeInt h1 ∧ optV = some v ∧
        khBuildInDegVec (((khTrieGet midMap (khEncodeInt h1)).getD (0, 0)).1)
          (khGetDiff T (Int.sub h1 1)) = some v

  have h_inCache_emp : ∀ T midMap, InCacheInv T midMap .empty :=
    fun _ _ _ _ h => by cases h

  have h_inCache_step : ∀ (act : Bool) (T : KhTangleComplex) (midMap : KhNatTrie (ℕ × ℕ))
      (h1 : ℤ) (j : ℕ)
      (cache cache' : KhNatTrie (Option (KhVec4096 (List (ℕ × KhCobLinComb)))))
      (edges : List (ℕ × KhCobLinComb)),
      InCacheInv T midMap cache →
      ((khTrieGet midMap (khEncodeInt h1)).getD (0, 0)).1 ≤ 4096 →
      j < ((khTrieGet midMap (khEncodeInt h1)).getD (0, 0)).1 →
      (match act with
       | false => some ([], cache)
       | true =>
           match khTrieGetFast cache (khEncodeInt h1) with
           | some (some v) => some (khVec4096Get v j, cache)
           | some none => none
           | none =>
               let nTgt := ((khTrieGetFast midMap (khEncodeInt h1)).getD (0, 0)).1
               match khBuildInDegVec nTgt (khGetDiff T (Int.sub h1 1)) with
               | none => none
               | some v =>
                   match khStrictSetForceOpt (khReifyOpt khReifyVec16) cache (khEncodeInt h1) (some (some v)) with
                   | some c' => some (khVec4096Get v j, c')
                   | none => none) = some (edges, cache') →
      InCacheInv T midMap cache' ∧
      edges = (if act = true then
        (((khGetDiff T (Int.sub h1 1)).filter (fun e => Nat.beq e.1.2 j)).map (fun e => (e.1.1, e.2))).reverse
        else []) ∧
      (act = true → ∀ e ∈ khGetDiff T (Int.sub h1 1), ∀ p ∈ e.2, IsWfFrac p.2 ∧ OkCoeff p.2) := by
    intro act T midMap h1 j cache cache' edges hInv hnTgt hj hStep
    cases act with
    | false =>
        have hinj := Prod.mk.inj (Option.some.inj hStep)
        rw [← hinj.1, ← hinj.2]
        exact ⟨hInv, rfl, fun h => by cases h⟩
    | true =>
        dsimp only at hStep
        rw [f_getFast, f_getFast] at hStep
        rcases hget : khTrieGet cache (khEncodeInt h1) with _ | (_ | v)
        · rw [hget] at hStep
          dsimp only at hStep
          rcases hbld : khBuildInDegVec (((khTrieGet midMap (khEncodeInt h1)).getD (0, 0)).1)
            (khGetDiff T (Int.sub h1 1)) with _ | v
          · rw [hbld] at hStep; cases hStep
          · rw [hbld] at hStep
            dsimp only at hStep
            rcases hset : khStrictSetForceOpt (khReifyOpt khReifyVec16) cache (khEncodeInt h1) (some (some v)) with _ | c'
            · rw [hset] at hStep; cases hStep
            · rw [hset] at hStep
              have hinj := Prod.mk.inj (Option.some.inj hStep)
              have hc' := f_strictSetForceOpt _ cache c' (khEncodeInt h1) (some (some v)) h_rfOptVec hset
              obtain ⟨hOk, hVec⟩ := h_inDeg_spec _ _ v hnTgt hbld
              refine ⟨?_, ?_, fun _ => hOk⟩
              · intro k optV hk
                rw [← hinj.2, hc', tf_get_set] at hk
                by_cases hkeq : k = khEncodeInt h1
                · rw [if_pos hkeq] at hk
                  exact ⟨h1, v, hkeq, (Option.some.inj hk).symm, hbld⟩
                · rw [if_neg hkeq] at hk
                  exact hInv k optV hk
              · rw [← hinj.1, if_pos rfl, hVec j hj]
        · rw [hget] at hStep; cases hStep
        · rw [hget] at hStep
          have hinj := Prod.mk.inj (Option.some.inj hStep)
          obtain ⟨h1', v', henc, hopt, hbld⟩ := hInv (khEncodeInt h1) (some v) hget
          rw [← tf_enc_inj henc, ← Option.some.inj hopt] at hbld
          obtain ⟨hOk, hVec⟩ := h_inDeg_spec _ _ v hnTgt hbld
          rw [← hinj.1, ← hinj.2, if_pos rfl, hVec j hj]
          exact ⟨hInv, rfl, fun _ => hOk⟩

  
  
  
  let leftEntryQ (a1 : ℤ) (jL : ℕ) (b1 : ℤ) (jR b1_m sG : ℕ) : ℚ :=
    let a0 := a1 - 1
    if hL_lo ≤ a0 ∧ a0 + 1 ≤ hL_hi then
      let midL1 := (khTrieGet2 P.midLTrie (khEncodeInt a1) jL).getD 0
      let midR1 := (khTrieGet2 P.midRTrie (khEncodeInt b1) jR).getD 0
      (((khGetDiff TL a0).map (fun e =>
        let iL := e.1.1
        let jL' := e.1.2
        let lc := e.2
        if jL' = jL then
          match khTrieGet4 P.pairTrie (khEncodeInt a0) iL (khEncodeInt b1) jR with
          | none => (0 : ℚ)
          | some (_, srcBMap) =>
              let midL0 := (khTrieGet2 P.midLTrie (khEncodeInt a0) iL).getD 0
              (lc.map (fun mc =>
                let ts := khClosedPairBlock P.frontier (getM midL0) mc.1 (getM midL1) (getM midR1)
                (ts.map (fun tr =>
                  if khTrieGet srcBMap tr.1 = some sG ∧ tr.2.1 = b1_m then
                    khFracToRat mc.2 * (tr.2.2 : ℚ)
                  else 0)).sum)).sum
        else 0)).sum)
    else 0

  let rightEntryQ (a1 : ℤ) (jL : ℕ) (b1 : ℤ) (jR b1_m sG : ℕ) : ℚ :=
    let b0 := b1 - 1
    let sgnQ : ℚ := if khIntEven a1 then 1 else -1
    let midL1 := (khTrieGet2 P.midLTrie (khEncodeInt a1) jL).getD 0
    let midR1 := (khTrieGet2 P.midRTrie (khEncodeInt b1) jR).getD 0
    (((khGetDiff TR b0).map (fun e =>
      let iR := e.1.1
      let jR' := e.1.2
      let lc := e.2
      if jR' = jR then
        match khTrieGet4 P.pairTrie (khEncodeInt a1) jL (khEncodeInt b0) iR with
        | none => (0 : ℚ)
        | some (_, srcBMap) =>
            let midR0 := (khTrieGet2 P.midRTrie (khEncodeInt b0) iR).getD 0
            (lc.map (fun mc =>
              let ts := khClosedPairBlock P.frontier (getM midR0) mc.1 (getM midR1) (getM midL1)
              (ts.map (fun tr =>
                if khTrieGet srcBMap tr.1 = some sG ∧ tr.2.1 = b1_m then
                  sgnQ * khFracToRat mc.2 * (tr.2.2 : ℚ)
                else 0)).sum)).sum
      else 0)).sum)

  let quadEntryQ (a1 : ℤ) (jL : ℕ) (b1 : ℤ) (jR b1_m sG : ℕ) : ℚ :=
    leftEntryQ a1 jL b1 jR b1_m sG + rightEntryQ a1 jL b1 jR b1_m sG

  let RowInv (sTr : KhNatTrie KhFrac) : Prop :=
    IsCanonicalTrie sTr ∧ ∀ sG f, khTrieGet sTr sG = some f → IsWfFrac f ∧ IsNormFrac f

  have h_row_set2 : ∀ (mTrie : KhNatTrie (KhNatTrie KhFrac)) (tGid sGid : ℕ)
      (optVal : Option KhFrac) (tG : ℕ),
      IsCanonicalTrie2 mTrie →
      IsCanonicalTrie2 (khTrieSet2 mTrie tGid sGid optVal) ∧
      (khTrieGet (khTrieSet2 mTrie tGid sGid optVal) tG).getD .empty =
        if tG = tGid then khTrieSet ((khTrieGet mTrie tG).getD .empty) sGid optVal
        else (khTrieGet mTrie tG).getD .empty := by
    intro mTrie tGid sGid optVal tG hCan2
    refine ⟨tf_can2_set mTrie tGid sGid optVal hCan2, ?_⟩
    have hCanSub : IsCanonicalTrie ((khTrieGet mTrie tGid).getD .empty) := by
      rcases hg : khTrieGet mTrie tGid with _ | u
      · exact tf_can_emp
      · exact (hCan2.2 tGid u hg).1
    let t2 := khTrieSet ((khTrieGet mTrie tGid).getD .empty) sGid optVal
    have hCanT2 : IsCanonicalTrie t2 := tf_can_set _ sGid optVal hCanSub
    change (khTrieGet (khTrieSet mTrie tGid (if khTrieIsEmpty t2 then none else some t2)) tG).getD .empty = _
    rw [tf_get_set]
    by_cases hEq : tG = tGid
    · subst hEq
      rw [if_pos rfl, if_pos rfl]
      cases hEmp : khTrieIsEmpty t2
      · rfl
      · exact ((tf_isEmpty_iff t2 hCanT2).mp hEmp).symm
    · rw [if_neg hEq, if_neg hEq]

  let addMatEntry (mTrie : KhNatTrie (KhNatTrie KhFrac)) (sGid tGid : ℕ) (val : KhFrac) :
      KhNatTrie (KhNatTrie KhFrac) :=
    if khFracIsZero val then mTrie
    else
      let cur := (khTrieGet2 mTrie tGid sGid).getD khFracZero
      let nv := khFracAdd cur val
      khTrieSet2 mTrie tGid sGid (if khFracIsZero nv then none else some nv)

  have h_addMat_miss : ∀ mTrie sGid tGid val tG,
      IsCanonicalTrie2 mTrie → tG ≠ tGid →
      IsCanonicalTrie2 (addMatEntry mTrie sGid tGid val) ∧
      (khTrieGet (addMatEntry mTrie sGid tGid val) tG).getD .empty = (khTrieGet mTrie tG).getD .empty := by
    intro mTrie sGid tGid val tG hCan2 hNe
    dsimp only [addMatEntry]
    by_cases hVz : khFracIsZero val = true
    · rw [if_pos hVz]
      exact ⟨hCan2, rfl⟩
    · rw [if_neg hVz]
      obtain ⟨hC, hR⟩ := h_row_set2 mTrie tGid sGid _ tG hCan2
      rw [if_neg hNe] at hR
      exact ⟨hC, hR⟩

  have h_addMat_hit : ∀ mTrie sGid tG c0 wt,
      IsCanonicalTrie2 mTrie →
      RowInv ((khTrieGet mTrie tG).getD .empty) →
      IsWfFrac c0 →
      let val := khFracMul c0 (true, wt, 1)
      let mTrie' := addMatEntry mTrie sGid tG val
      IsCanonicalTrie2 mTrie' ∧
      RowInv ((khTrieGet mTrie' tG).getD .empty) ∧
      ∀ sG : ℕ,
        khFracToRat ((khTrieGet ((khTrieGet mTrie' tG).getD .empty) sG).getD khFracZero) =
          khFracToRat ((khTrieGet ((khTrieGet mTrie tG).getD .empty) sG).getD khFracZero) +
            (if sG = sGid then khFracToRat c0 * (wt : ℚ) else 0) := by
    intro mTrie sGid tG c0 wt hCan2 hRow hc0
    let val := khFracMul c0 (true, wt, 1)
    have ⟨hWfVal, hRatVal⟩ := tf_mul c0 (true, wt, 1) hc0 (tf_wf_wt true wt)
    rw [tf_rat_wt wt] at hRatVal
    change IsCanonicalTrie2 (addMatEntry mTrie sGid tG val) ∧ _
    dsimp only [addMatEntry]
    cases hVz : khFracIsZero val
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hNormVal : IsNormFrac val := by
        have hVz' : khFracIsZero (khFracMul c0 (true, wt, 1)) = false := hVz
        dsimp only [val]
        unfold khFracMul at hVz' ⊢
        cases h0 : Nat.beq c0.2.1 0 || Nat.beq wt 0
        · dsimp only [Bool.false_eq_true, ↓reduceIte]
          have hc0n : c0.2.1 ≠ 0 := by
            intro hc; rw [hc] at h0; cases h0
          have hwtn : wt ≠ 0 := by
            intro hw; rw [hw] at h0; simp at h0
          have hc0d : c0.2.2 ≠ 0 := by dsimp [IsWfFrac] at hc0; omega
          exact ⟨Bool.beq c0.1 true, c0.2.1 * wt, c0.2.2 * 1,
            Nat.mul_ne_zero hc0n hwtn, by omega, rfl⟩
        · rw [h0] at hVz'; cases hVz'
      let sTr := (khTrieGet mTrie tG).getD .empty
      let cur := (khTrieGet2 mTrie tG sGid).getD khFracZero
      have hCurEq : cur = (khTrieGet sTr sGid).getD khFracZero := by
        dsimp only [cur, sTr]; rw [h_get2_as_get]
      have hWfCur : IsWfFrac cur := by
        rw [hCurEq]
        rcases hg : khTrieGet sTr sGid with _ | f
        · exact tf_wf_zero
        · exact (hRow.2 sGid f hg).1
      let nv := khFracAdd cur val
      have ⟨hWfNv, hRatNv⟩ := tf_add cur val hWfCur hWfVal
      obtain ⟨hCan2', hSetEq⟩ := h_row_set2 mTrie tG sGid
        (if khFracIsZero nv then none else some nv) tG hCan2
      rw [if_pos rfl] at hSetEq
      refine ⟨hCan2', ?_, ?_⟩
      · rw [hSetEq]
        cases hNvz : khFracIsZero nv
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hNormNv : IsNormFrac nv := by
            have hAddNorm : ∀ (a b : KhFrac),
                IsWfFrac a → IsWfFrac b → IsNormFrac b →
                Nat.beq b.2.1 0 = false →
                khFracIsZero (khFracAdd a b) = false →
                IsNormFrac (khFracAdd a b) := by
              rintro ⟨pa, na, da⟩ ⟨pb, nb, db⟩ hWfA hWfB hNormB hbNz hAddNz
              unfold khFracAdd at hAddNz ⊢
              dsimp only at hbNz hAddNz ⊢
              cases ha0 : Nat.beq na 0
              · simp only [ha0, hbNz, Bool.false_eq_true, ↓reduceIte] at hAddNz ⊢
                have hna : na ≠ 0 := (h_beq_false na 0).mp ha0
                have hnb : nb ≠ 0 := (h_beq_false nb 0).mp hbNz
                have hda : da ≠ 0 := by dsimp [IsWfFrac] at hWfA; omega
                have hdb : db ≠ 0 := by dsimp [IsWfFrac] at hWfB; omega
                let m1 := if Nat.beq da db then na else na * db
                let m2 := if Nat.beq da db then nb else nb * da
                let d := if Nat.beq da db then da else da * db
                have hm12d : m1 ≠ 0 ∧ m2 ≠ 0 ∧ d ≠ 0 := by
                  dsimp only [m1, m2, d]
                  cases Nat.beq da db
                  · exact ⟨Nat.mul_ne_zero hna hdb, Nat.mul_ne_zero hnb hda, Nat.mul_ne_zero hda hdb⟩
                  · exact ⟨hna, hnb, hda⟩
                have hFoldTrip : (if Nat.beq da db = true then (na, nb, da) else (na * db, nb * da, da * db)) = (m1, m2, d) := by
                  dsimp only [m1, m2, d]; cases Nat.beq da db <;> rfl
                rw [hFoldTrip] at hAddNz ⊢
                dsimp only at hAddNz ⊢
                cases hpEq : Bool.beq pa pb
                · rw [hpEq] at hAddNz
                  simp only [Bool.false_eq_true, ↓reduceIte] at hAddNz ⊢
                  cases hmEq : Nat.beq m1 m2
                  · rw [hmEq] at hAddNz
                    simp only [Bool.false_eq_true, ↓reduceIte] at hAddNz ⊢
                    have hne_m : m1 ≠ m2 := (h_beq_false m1 m2).mp hmEq
                    cases hmLe : Nat.ble m2 m1
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      have hlt : m1 < m2 := by
                        rw [Bool.eq_false_iff, Ne, h_ble_iff] at hmLe; omega
                      exact ⟨pb, m2 - m1, d, by omega, hm12d.2.2, rfl⟩
                    · simp only [↓reduceIte]
                      have hle : m2 ≤ m1 := (h_ble_iff m2 m1).mp hmLe
                      exact ⟨pa, m1 - m2, d, by omega, hm12d.2.2, rfl⟩
                  · rw [hmEq] at hAddNz; cases hAddNz
                · simp only [↓reduceIte]
                  exact ⟨pa, m1 + m2, d, by omega, hm12d.2.2, rfl⟩
              · simp only [↓reduceIte]
                exact hNormB
            exact hAddNorm cur val hWfCur hWfVal hNormVal hVz hNvz
          refine ⟨tf_can_set sTr sGid (some nv) hRow.1, fun k f hk => ?_⟩
          rw [tf_get_set] at hk
          by_cases hks : k = sGid
          · rw [if_pos hks] at hk
            have hf : f = nv := (Option.some.inj hk).symm
            subst hf
            exact ⟨hWfNv, hNormNv⟩
          · rw [if_neg hks] at hk
            exact hRow.2 k f hk
        · simp only [↓reduceIte]
          refine ⟨tf_can_set sTr sGid none hRow.1, fun k f hk => ?_⟩
          rw [tf_get_set] at hk
          by_cases hks : k = sGid
          · rw [if_pos hks] at hk; cases hk
          · rw [if_neg hks] at hk; exact hRow.2 k f hk
      · intro sG
        rw [hSetEq, tf_get_set]
        by_cases hks : sG = sGid
        · subst hks
          rw [if_pos rfl, if_pos rfl]
          cases hNvz : khFracIsZero nv
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some]
            rw [hRatNv, hCurEq, hRatVal]
          · simp only [↓reduceIte, Option.getD_none]
            have h0nv : khFracToRat nv = 0 := (tf_isZero_iff nv hWfNv).mp hNvz
            rw [tf_rat_zero, ← h0nv, hRatNv, hCurEq, hRatVal]
        · rw [if_neg hks, if_neg hks, add_zero]
    · simp only [↓reduceIte]
      have h0val : khFracToRat val = 0 := (tf_isZero_iff val hWfVal).mp hVz
      rw [h0val] at hRatVal
      refine ⟨hCan2, hRow, fun sG => ?_⟩
      rw [← hRatVal]
      simp

  have h_flatten_get : ∀ (matTrie : KhNatTrie (KhNatTrie KhFrac)) (tG : ℕ),
      IsCanonicalTrie2 matTrie →
      let flat := (khTrieToList matTrie).foldl (fun acc (t, sTr) =>
        khTrieSet acc t (some (khTrieToList sTr))) .empty
      (khTrieGet flat tG).getD [] = khTrieToList ((khTrieGet matTrie tG).getD .empty) := by
    intro matTrie tG hCan2
    obtain ⟨hNd, hMem⟩ := tf_toList matTrie hCan2.1
    have h_fold : ∀ (xs : List (ℕ × KhNatTrie KhFrac)) (acc0 : KhNatTrie (List (ℕ × KhFrac))),
        (xs.map Prod.fst).Nodup →
        (∀ sTr0, (tG, sTr0) ∈ xs →
          khTrieGet (xs.foldl (fun acc (t, s) => khTrieSet acc t (some (khTrieToList s))) acc0) tG =
            some (khTrieToList sTr0)) ∧
        (tG ∉ xs.map Prod.fst →
          khTrieGet (xs.foldl (fun acc (t, s) => khTrieSet acc t (some (khTrieToList s))) acc0) tG =
            khTrieGet acc0 tG) := by
      intro xs
      induction xs with
      | nil =>
          intro acc0 _
          exact ⟨(fun _ hm => nomatch hm), fun _ => rfl⟩
      | cons p rest ih =>
          rcases p with ⟨t, s0⟩
          intro acc0 hnd
          simp only [List.map_cons, List.nodup_cons] at hnd
          rcases hnd with ⟨ht_not, hnd_rest⟩
          let acc1 := khTrieSet acc0 t (some (khTrieToList s0))
          obtain ⟨ih_in, ih_out⟩ := ih acc1 hnd_rest
          refine ⟨?_, ?_⟩
          · intro sTr0 hm
            rcases List.mem_cons.mp hm with heq | hm_rest
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              change khTrieGet (rest.foldl _ acc1) tG = _
              rw [ih_out ht_not]
              dsimp only [acc1]
              rw [tf_get_set, if_pos rfl]
            · exact ih_in sTr0 hm_rest
          · intro hnot
            have hne : tG ≠ t := fun he => hnot (List.mem_cons.mpr (Or.inl he))
            have hnot_rest : tG ∉ rest.map Prod.fst :=
              fun hr => hnot (List.mem_cons.mpr (Or.inr hr))
            change khTrieGet (rest.foldl _ acc1) tG = _
            rw [ih_out hnot_rest]
            dsimp only [acc1]
            rw [tf_get_set, if_neg hne]
    obtain ⟨h_in, h_out⟩ := h_fold (khTrieToList matTrie) .empty hNd
    rcases hg : khTrieGet matTrie tG with _ | sTr0
    · have hnot : tG ∉ (khTrieToList matTrie).map Prod.fst := by
        rintro hm
        rcases List.mem_map.mp hm with ⟨⟨k, u⟩, hku, hk⟩
        dsimp only at hk
        subst hk
        have hgu := (hMem k u).mp hku
        rw [hg] at hgu; cases hgu
      dsimp only [Option.getD_none]
      rw [h_out hnot]
      rfl
    · dsimp only [Option.getD_some]
      rw [h_in sTr0 ((hMem tG sTr0).mpr hg)]
      rfl

  let BCache4Inv (bC : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) : Prop :=
    ∀ k1 k2 k3 k4 ts, khTrieGet4 bC k1 k2 k3 k4 = some ts →
      ts = khClosedPairBlock P.frontier (getM k1) k2 (getM k3) (getM k4)

  let GlobalThreeTermInv (st : KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) : Prop :=
    IsCanonicalTrie2 st.1 ∧ IsCanonicalTrie2 st.2.1 ∧ BCache4Inv st.2.2

  let selMat (isOut : Bool)
      (st : KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))) :
      KhNatTrie (KhNatTrie KhFrac) :=
    match isOut with | false => st.1 | true => st.2.1

  have h_triples_miss : ∀ (srcBMap tgtBMap : KhNatTrie ℕ) (c0 : KhFrac) (tG : ℕ)
      (triples : List (ℕ × ℕ × ℕ)) (mInit : KhNatTrie (KhNatTrie KhFrac)),
      IsCanonicalTrie2 mInit →
      (∀ b1, khTrieGet tgtBMap b1 ≠ some tG) →
      let res := triples.foldl (fun mAcc (b0, b1, wt) =>
        match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
        | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul c0 (true, wt, 1))
        | _, _ => mAcc) mInit
      IsCanonicalTrie2 res ∧
      (khTrieGet res tG).getD .empty = (khTrieGet mInit tG).getD .empty := by
    intro srcBMap tgtBMap c0 tG triples
    induction triples with
    | nil => intro mInit hCan _; exact ⟨hCan, rfl⟩
    | cons tr rest ih =>
        rcases tr with ⟨b0, b1, wt⟩
        intro mInit hCan hMiss
        simp only [List.foldl_cons]
        rcases khTrieGet srcBMap b0 with _ | sG0
        · exact ih mInit hCan hMiss
        · rcases ht : khTrieGet tgtBMap b1 with _ | tG'
          · exact ih mInit hCan hMiss
          · have hNe : tG ≠ tG' := fun he => hMiss b1 (he ▸ ht)
            obtain ⟨hCan1, hEq1⟩ := h_addMat_miss mInit sG0 tG' (khFracMul c0 (true, wt, 1)) tG hCan hNe
            obtain ⟨hCan2, hEq2⟩ := ih _ hCan1 hMiss
            exact ⟨hCan2, hEq2.trans hEq1⟩

  have h_triples_hit : ∀ (srcBMap tgtBMap : KhNatTrie ℕ) (c0 : KhFrac) (b1_m tG : ℕ)
      (triples : List (ℕ × ℕ × ℕ)) (mInit : KhNatTrie (KhNatTrie KhFrac)),
      IsCanonicalTrie2 mInit →
      RowInv ((khTrieGet mInit tG).getD .empty) →
      IsWfFrac c0 →
      (∀ b1, khTrieGet tgtBMap b1 = some tG ↔ b1 = b1_m) →
      let res := triples.foldl (fun mAcc (b0, b1, wt) =>
        match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
        | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul c0 (true, wt, 1))
        | _, _ => mAcc) mInit
      IsCanonicalTrie2 res ∧
      RowInv ((khTrieGet res tG).getD .empty) ∧
      ∀ sG : ℕ,
        khFracToRat ((khTrieGet ((khTrieGet res tG).getD .empty) sG).getD khFracZero) =
          khFracToRat ((khTrieGet ((khTrieGet mInit tG).getD .empty) sG).getD khFracZero) +
            (triples.map (fun tr =>
              if khTrieGet srcBMap tr.1 = some sG ∧ tr.2.1 = b1_m then
                khFracToRat c0 * (tr.2.2 : ℚ)
              else 0)).sum := by
    intro srcBMap tgtBMap c0 b1_m tG triples
    induction triples with
    | nil =>
        intro mInit hCan hRow _ _
        exact ⟨hCan, hRow, fun _ => by simp⟩
    | cons tr rest ih =>
        rcases tr with ⟨b0, b1, wt⟩
        intro mInit hCan hRow hc0 hHitIff
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rcases hs : khTrieGet srcBMap b0 with _ | sG0
        · obtain ⟨hc, hr, hq⟩ := ih mInit hCan hRow hc0 hHitIff
          refine ⟨hc, hr, fun sG => ?_⟩
          rw [hq sG]; simp
        · rcases ht : khTrieGet tgtBMap b1 with _ | tG'
          · have hbne : b1 ≠ b1_m := fun he => by
              have := (hHitIff b1).mpr he; rw [ht] at this; cases this
            obtain ⟨hc, hr, hq⟩ := ih mInit hCan hRow hc0 hHitIff
            refine ⟨hc, hr, fun sG => ?_⟩
            rw [hq sG]; simp [hbne]
          · by_cases hteq : tG' = tG
            · rw [hteq] at ht ⊢
              have hbeq : b1 = b1_m := (hHitIff b1).mp ht
              obtain ⟨hCan1, hRow1, hQ1⟩ := h_addMat_hit mInit sG0 tG c0 wt hCan hRow hc0
              obtain ⟨hCan2, hRow2, hQ2⟩ := ih _ hCan1 hRow1 hc0 hHitIff
              refine ⟨hCan2, hRow2, fun sG => ?_⟩
              rw [hQ2 sG, hQ1 sG]
              have hcond : (sG = sG0) ↔ (some sG0 = some sG ∧ b1 = b1_m) :=
                ⟨fun h => ⟨h ▸ rfl, hbeq⟩, fun ⟨h, _⟩ => (Option.some.inj h).symm⟩
              by_cases hc : sG = sG0
              · rw [if_pos hc, if_pos (hcond.mp hc)]; ring
              · rw [if_neg hc, if_neg (fun hh => hc (hcond.mpr hh))]; ring
            · have hbne : b1 ≠ b1_m := fun he => by
                have := (hHitIff b1).mpr he; rw [ht] at this; exact hteq (Option.some.inj this)
              obtain ⟨hCan1, hEq1⟩ := h_addMat_miss mInit sG0 tG' (khFracMul c0 (true, wt, 1)) tG hCan (Ne.symm hteq)
              rw [← hEq1] at hRow
              obtain ⟨hCan2, hRow2, hQ2⟩ := ih _ hCan1 hRow hc0 hHitIff
              refine ⟨hCan2, hRow2, fun sG => ?_⟩
              rw [hQ2 sG, hEq1]; simp [hbne]

  have h_lc_miss : ∀ (isOut : Bool) (degSlot k1 k3 k4 : ℕ) (scaleFn : KhFrac → KhFrac)
      (srcBMap tgtBMap : KhNatTrie ℕ) (tG : ℕ) (lc : KhCobLinComb)
      (st : KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))),
      GlobalThreeTermInv st →
      (Nat.beq degSlot 0 = !isOut → ∀ b1, khTrieGet tgtBMap b1 ≠ some tG) →
      let st' := lc.foldl (fun (iT2, oT2, bC2) (m, coeff) =>
        let c0 := scaleFn coeff
        let (triples, bC3) := match khTrieGet4 bC2 k1 m k3 k4 with
          | some ts => (ts, bC2)
          | none =>
              let ts := khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
              (ts, khTrieSet4 bC2 k1 m k3 k4 (some ts))
        let updTrie := triples.foldl (fun mAcc (b0, b1, wt) =>
          match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
          | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul c0 (true, wt, 1))
          | _, _ => mAcc) (if Nat.beq degSlot 0 then iT2 else oT2)
        if Nat.beq degSlot 0 then (updTrie, oT2, bC3) else (iT2, updTrie, bC3)) st
      GlobalThreeTermInv st' ∧
      (khTrieGet (selMat isOut st') tG).getD .empty = (khTrieGet (selMat isOut st) tG).getD .empty := by
    intro isOut degSlot k1 k3 k4 scaleFn srcBMap tgtBMap tG lc
    induction lc with
    | nil => intro st hG _; exact ⟨hG, rfl⟩
    | cons mc rest ih =>
        rcases mc with ⟨m, coeff⟩
        rintro ⟨iT, oT, bC⟩ ⟨hCanI, hCanO, hBC⟩ hMiss
        simp only [List.foldl_cons]
        have hBCStep : ∃ bC3,
            (match khTrieGet4 bC k1 m k3 k4 with
             | some ts => (ts, bC)
             | none =>
                 let ts := khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
                 (ts, khTrieSet4 bC k1 m k3 k4 (some ts))) =
            (khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4), bC3) ∧ BCache4Inv bC3 := by
          rcases hg : khTrieGet4 bC k1 m k3 k4 with _ | ts
          · refine ⟨khTrieSet4 bC k1 m k3 k4 (some _), rfl, ?_⟩
            intro x1 x2 x3 x4 ts' hx
            rw [tf_get4_set4] at hx
            split_ifs at hx with heq
            · rcases heq with ⟨rfl, rfl, rfl, rfl⟩
              exact (Option.some.inj hx).symm
            · exact hBC x1 x2 x3 x4 ts' hx
          · exact ⟨bC, by rw [hBC k1 m k3 k4 ts hg], hBC⟩
        obtain ⟨bC3, hbCEq, hBC3⟩ := hBCStep
        rw [hbCEq]
        dsimp only
        have hCanAny : ∀ (mInit : KhNatTrie (KhNatTrie KhFrac)) (trs : List (ℕ × ℕ × ℕ)),
            IsCanonicalTrie2 mInit →
            IsCanonicalTrie2 (trs.foldl (fun mAcc (b0, b1, wt) =>
              match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
              | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul (scaleFn coeff) (true, wt, 1))
              | _, _ => mAcc) mInit) := by
          intro mInit trs
          induction trs generalizing mInit with
          | nil => exact id
          | cons tr trs' iht =>
              rcases tr with ⟨b0, b1, wt⟩
              intro hC
              simp only [List.foldl_cons]
              rcases khTrieGet srcBMap b0 with _ | sG0
              · exact iht mInit hC
              · rcases khTrieGet tgtBMap b1 with _ | tG'
                · exact iht mInit hC
                · by_cases hz : khFracIsZero (khFracMul (scaleFn coeff) (true, wt, 1)) = true
                  · dsimp only [addMatEntry]; rw [if_pos hz]; exact iht mInit hC
                  · dsimp only [addMatEntry]; rw [if_neg hz]; exact iht _ (tf_can2_set _ _ _ _ hC)
        let ts0 := khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
        by_cases hds : Nat.beq degSlot 0 = true <;> cases isOut
        · 
          let updI := ts0.foldl (fun mAcc (b0, b1, wt) =>
            match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
            | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul (scaleFn coeff) (true, wt, 1))
            | _, _ => mAcc) iT
          have hHeadEq : (let updTrie := ts0.foldl (fun mAcc (b0, b1, wt) =>
              match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
              | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul (scaleFn coeff) (true, wt, 1))
              | _, _ => mAcc) (if Nat.beq degSlot 0 = true then iT else oT)
            if Nat.beq degSlot 0 = true then (updTrie, oT, bC3) else (iT, updTrie, bC3)) =
              (updI, oT, bC3) := by dsimp only; rw [if_pos hds, if_pos hds]
          rw [hHeadEq]
          obtain ⟨hCanI', hEq1⟩ := h_triples_miss srcBMap tgtBMap (scaleFn coeff) tG ts0 iT hCanI (hMiss hds)
          obtain ⟨hG2, hEq2⟩ := ih (updI, oT, bC3) ⟨hCanI', hCanO, hBC3⟩ hMiss
          exact ⟨hG2, hEq2.trans hEq1⟩
        · 
          let updI := ts0.foldl (fun mAcc (b0, b1, wt) =>
            match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
            | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul (scaleFn coeff) (true, wt, 1))
            | _, _ => mAcc) iT
          have hHeadEq : (let updTrie := ts0.foldl (fun mAcc (b0, b1, wt) =>
              match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
              | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul (scaleFn coeff) (true, wt, 1))
              | _, _ => mAcc) (if Nat.beq degSlot 0 = true then iT else oT)
            if Nat.beq degSlot 0 = true then (updTrie, oT, bC3) else (iT, updTrie, bC3)) =
              (updI, oT, bC3) := by dsimp only; rw [if_pos hds, if_pos hds]
          rw [hHeadEq]
          have hCanI' := hCanAny iT ts0 hCanI
          exact ih (updI, oT, bC3) ⟨hCanI', hCanO, hBC3⟩ hMiss
        · 
          let updO := ts0.foldl (fun mAcc (b0, b1, wt) =>
            match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
            | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul (scaleFn coeff) (true, wt, 1))
            | _, _ => mAcc) oT
          have hHeadEq : (let updTrie := ts0.foldl (fun mAcc (b0, b1, wt) =>
              match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
              | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul (scaleFn coeff) (true, wt, 1))
              | _, _ => mAcc) (if Nat.beq degSlot 0 = true then iT else oT)
            if Nat.beq degSlot 0 = true then (updTrie, oT, bC3) else (iT, updTrie, bC3)) =
              (iT, updO, bC3) := by dsimp only; rw [if_neg hds, if_neg hds]
          rw [hHeadEq]
          have hCanO' := hCanAny oT ts0 hCanO
          exact ih (iT, updO, bC3) ⟨hCanI, hCanO', hBC3⟩ hMiss
        · 
          have hdsF : Nat.beq degSlot 0 = false := Bool.eq_false_iff.mpr hds
          let updO := ts0.foldl (fun mAcc (b0, b1, wt) =>
            match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
            | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul (scaleFn coeff) (true, wt, 1))
            | _, _ => mAcc) oT
          have hHeadEq : (let updTrie := ts0.foldl (fun mAcc (b0, b1, wt) =>
              match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
              | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul (scaleFn coeff) (true, wt, 1))
              | _, _ => mAcc) (if Nat.beq degSlot 0 = true then iT else oT)
            if Nat.beq degSlot 0 = true then (updTrie, oT, bC3) else (iT, updTrie, bC3)) =
              (iT, updO, bC3) := by dsimp only; rw [if_neg hds, if_neg hds]
          rw [hHeadEq]
          obtain ⟨hCanO', hEq1⟩ := h_triples_miss srcBMap tgtBMap (scaleFn coeff) tG ts0 oT hCanO (hMiss hdsF)
          obtain ⟨hG2, hEq2⟩ := ih (iT, updO, bC3) ⟨hCanI, hCanO', hBC3⟩ hMiss
          exact ⟨hG2, hEq2.trans hEq1⟩

  have h_lc_hit : ∀ (isOut : Bool) (degSlot k1 k3 k4 : ℕ) (scaleFn : KhFrac → KhFrac)
      (srcBMap tgtBMap : KhNatTrie ℕ) (b1_m tG : ℕ) (lc : KhCobLinComb)
      (st : KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))),
      GlobalThreeTermInv st →
      RowInv ((khTrieGet (selMat isOut st) tG).getD .empty) →
      Nat.beq degSlot 0 = !isOut →
      (∀ p ∈ lc, IsWfFrac (scaleFn p.2)) →
      (∀ b1, khTrieGet tgtBMap b1 = some tG ↔ b1 = b1_m) →
      let st' := lc.foldl (fun (iT2, oT2, bC2) (m, coeff) =>
        let c0 := scaleFn coeff
        let (triples, bC3) := match khTrieGet4 bC2 k1 m k3 k4 with
          | some ts => (ts, bC2)
          | none =>
              let ts := khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
              (ts, khTrieSet4 bC2 k1 m k3 k4 (some ts))
        let updTrie := triples.foldl (fun mAcc (b0, b1, wt) =>
          match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
          | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul c0 (true, wt, 1))
          | _, _ => mAcc) (if Nat.beq degSlot 0 then iT2 else oT2)
        if Nat.beq degSlot 0 then (updTrie, oT2, bC3) else (iT2, updTrie, bC3)) st
      GlobalThreeTermInv st' ∧
      RowInv ((khTrieGet (selMat isOut st') tG).getD .empty) ∧
      ∀ sG : ℕ,
        khFracToRat ((khTrieGet ((khTrieGet (selMat isOut st') tG).getD .empty) sG).getD khFracZero) =
          khFracToRat ((khTrieGet ((khTrieGet (selMat isOut st) tG).getD .empty) sG).getD khFracZero) +
            (lc.map (fun mc =>
              let ts := khClosedPairBlock P.frontier (getM k1) mc.1 (getM k3) (getM k4)
              (ts.map (fun tr =>
                if khTrieGet srcBMap tr.1 = some sG ∧ tr.2.1 = b1_m then
                  khFracToRat (scaleFn mc.2) * (tr.2.2 : ℚ)
                else 0)).sum)).sum := by
    intro isOut degSlot k1 k3 k4 scaleFn srcBMap tgtBMap b1_m tG lc
    induction lc with
    | nil =>
        intro st hG hR _ _ _
        exact ⟨hG, hR, fun _ => by simp⟩
    | cons mc rest ih =>
        rcases mc with ⟨m, coeff⟩
        rintro ⟨iT, oT, bC⟩ ⟨hCanI, hCanO, hBC⟩ hR hds hWfLc hHitIff
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hBCStep : ∃ bC3,
            (match khTrieGet4 bC k1 m k3 k4 with
             | some ts => (ts, bC)
             | none =>
                 let ts := khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
                 (ts, khTrieSet4 bC k1 m k3 k4 (some ts))) =
            (khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4), bC3) ∧ BCache4Inv bC3 := by
          rcases hg : khTrieGet4 bC k1 m k3 k4 with _ | ts
          · refine ⟨khTrieSet4 bC k1 m k3 k4 (some _), rfl, ?_⟩
            intro x1 x2 x3 x4 ts' hx
            rw [tf_get4_set4] at hx
            split_ifs at hx with heq
            · rcases heq with ⟨rfl, rfl, rfl, rfl⟩
              exact (Option.some.inj hx).symm
            · exact hBC x1 x2 x3 x4 ts' hx
          · exact ⟨bC, by rw [hBC k1 m k3 k4 ts hg], hBC⟩
        obtain ⟨bC3, hbCEq, hBC3⟩ := hBCStep
        rw [hbCEq]
        dsimp only
        have hc0 : IsWfFrac (scaleFn coeff) := hWfLc (m, coeff) List.mem_cons_self
        have hWfRest : ∀ p ∈ rest, IsWfFrac (scaleFn p.2) :=
          fun p hp => hWfLc p (List.mem_cons_of_mem _ hp)
        let ts0 := khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
        cases isOut
        · 
          have hds0 : Nat.beq degSlot 0 = true := hds
          let updI := ts0.foldl (fun mAcc (b0, b1, wt) =>
            match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
            | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul (scaleFn coeff) (true, wt, 1))
            | _, _ => mAcc) iT
          have hHeadEq : (let updTrie := ts0.foldl (fun mAcc (b0, b1, wt) =>
              match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
              | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul (scaleFn coeff) (true, wt, 1))
              | _, _ => mAcc) (if Nat.beq degSlot 0 = true then iT else oT)
            if Nat.beq degSlot 0 = true then (updTrie, oT, bC3) else (iT, updTrie, bC3)) =
              (updI, oT, bC3) := by dsimp only; rw [if_pos hds0, if_pos hds0]
          rw [hHeadEq]
          dsimp only [selMat] at hR
          obtain ⟨hCanI', hRow1, hQ1⟩ := h_triples_hit srcBMap tgtBMap (scaleFn coeff) b1_m tG ts0 iT hCanI hR hc0 hHitIff
          obtain ⟨hG2, hRow2, hQ2⟩ := ih (updI, oT, bC3) ⟨hCanI', hCanO, hBC3⟩ hRow1 hds hWfRest hHitIff
          refine ⟨hG2, hRow2, fun sG => ?_⟩
          dsimp only [selMat] at hQ2 ⊢
          rw [hQ2 sG, hQ1 sG, add_assoc]
        · 
          have hds0 : ¬(Nat.beq degSlot 0 = true) := by rw [hds]; decide
          let updO := ts0.foldl (fun mAcc (b0, b1, wt) =>
            match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
            | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul (scaleFn coeff) (true, wt, 1))
            | _, _ => mAcc) oT
          have hHeadEq : (let updTrie := ts0.foldl (fun mAcc (b0, b1, wt) =>
              match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
              | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul (scaleFn coeff) (true, wt, 1))
              | _, _ => mAcc) (if Nat.beq degSlot 0 = true then iT else oT)
            if Nat.beq degSlot 0 = true then (updTrie, oT, bC3) else (iT, updTrie, bC3)) =
              (iT, updO, bC3) := by dsimp only; rw [if_neg hds0, if_neg hds0]
          rw [hHeadEq]
          dsimp only [selMat] at hR
          obtain ⟨hCanO', hRow1, hQ1⟩ := h_triples_hit srcBMap tgtBMap (scaleFn coeff) b1_m tG ts0 oT hCanO hR hc0 hHitIff
          obtain ⟨hG2, hRow2, hQ2⟩ := ih (iT, updO, bC3) ⟨hCanI, hCanO', hBC3⟩ hRow1 hds hWfRest hHitIff
          refine ⟨hG2, hRow2, fun sG => ?_⟩
          dsimp only [selMat] at hQ2 ⊢
          rw [hQ2 sG, hQ1 sG, add_assoc]

  
  have h_valid_src : ∀ (T : KhTangleComplex) (h0 : ℤ) (e : (ℕ × ℕ) × KhCobLinComb),
      khValidDiffSrcBool T = true →
      e ∈ khGetDiff T h0 →
      ∃ d ∈ T.degs, d.h = h0 ∧ e ∈ d.diff ∧ e.1.1 < d.objs.length := by
    intro T h0 e hVal he
    unfold khGetDiff at he
    rcases hf : T.degs.find? (fun d => khIntEq d.h h0) with _ | d
    · rw [hf] at he; cases he
    · rw [hf] at he
      have hd_mem : d ∈ T.degs := List.mem_of_find?_eq_some hf
      have hd_eq := List.find?_some hf
      have hd_h : d.h = h0 := (tf_intEq d.h h0).mp hd_eq
      refine ⟨d, hd_mem, hd_h, he, ?_⟩
      rcases e with ⟨⟨sIdx, tIdx⟩, lc⟩
      have he_ok := List.all_eq_true.mp (List.all_eq_true.mp hVal d hd_mem) ((sIdx, tIdx), lc) he
      dsimp only at he_ok ⊢
      have hle : sIdx + 1 ≤ d.objs.length := (h_ble_iff (sIdx + 1) d.objs.length).mp he_ok
      omega

  have h_edges_miss : ∀ (isOut : Bool) (degSlot : ℕ)
      (getTgt : ℕ → Option (ℕ × KhNatTrie ℕ))
      (k1 : ℕ) (k3Of : ℕ → ℕ) (k4 : ℕ) (scaleFn : KhFrac → KhFrac)
      (srcBMap : KhNatTrie ℕ) (tG : ℕ) (edges : List (ℕ × KhCobLinComb))
      (st : KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))),
      GlobalThreeTermInv st →
      (∀ jIdx lc slot' tgtBMap, (jIdx, lc) ∈ edges →
        Nat.beq degSlot 0 = !isOut →
        getTgt jIdx = some (slot', tgtBMap) →
        ∀ b1, khTrieGet tgtBMap b1 ≠ some tG) →
      let st' := edges.foldl (fun (iT, oT, bC) (jIdx, lc) =>
        match getTgt jIdx with
        | none => (iT, oT, bC)
        | some (_, tgtBMap) =>
            let k3 := k3Of jIdx
            lc.foldl (fun (iT2, oT2, bC2) (m, coeff) =>
              let c0 := scaleFn coeff
              let (triples, bC3) := match khTrieGet4 bC2 k1 m k3 k4 with
                | some ts => (ts, bC2)
                | none =>
                    let ts := khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
                    (ts, khTrieSet4 bC2 k1 m k3 k4 (some ts))
              let updTrie := triples.foldl (fun mAcc (b0, b1, wt) =>
                match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
                | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul c0 (true, wt, 1))
                | _, _ => mAcc) (if Nat.beq degSlot 0 then iT2 else oT2)
              if Nat.beq degSlot 0 then (updTrie, oT2, bC3) else (iT2, updTrie, bC3))
              (iT, oT, bC)) st
      GlobalThreeTermInv st' ∧
      (khTrieGet (selMat isOut st') tG).getD .empty = (khTrieGet (selMat isOut st) tG).getD .empty := by
    intro isOut degSlot getTgt k1 k3Of k4 scaleFn srcBMap tG edges
    induction edges with
    | nil => intro st hG _; exact ⟨hG, rfl⟩
    | cons ej rest ih =>
        rcases ej with ⟨jIdx, lc⟩
        rintro ⟨iT, oT, bC⟩ hG hMiss
        simp only [List.foldl_cons]
        have hMissRest : ∀ j' lc' s' bm', (j', lc') ∈ rest →
            Nat.beq degSlot 0 = !isOut → getTgt j' = some (s', bm') → ∀ b1, khTrieGet bm' b1 ≠ some tG :=
          fun j' lc' s' bm' hm => hMiss j' lc' s' bm' (List.mem_cons_of_mem _ hm)
        rcases hg : getTgt jIdx with _ | ⟨slot', tgtBMap⟩
        · exact ih (iT, oT, bC) hG hMissRest
        · dsimp only
          obtain ⟨hG1, hEq1⟩ := h_lc_miss isOut degSlot k1 (k3Of jIdx) k4 scaleFn srcBMap tgtBMap tG lc
            (iT, oT, bC) hG (fun hds => hMiss jIdx lc slot' tgtBMap List.mem_cons_self hds hg)
          obtain ⟨hG2, hEq2⟩ := ih _ hG1 hMissRest
          exact ⟨hG2, hEq2.trans hEq1⟩

  have h_edges_eval : ∀ (isOut : Bool) (degSlot tgtSlot : ℕ)
      (getTgt : ℕ → Option (ℕ × KhNatTrie ℕ))
      (k1 : ℕ) (k3Of : ℕ → ℕ) (k4 : ℕ) (scaleFn : KhFrac → KhFrac)
      (srcBMap tgtBMap0 : KhNatTrie ℕ) (jTarget b1_m tG : ℕ)
      (edges : List (ℕ × KhCobLinComb))
      (st : KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))))),
      GlobalThreeTermInv st →
      RowInv ((khTrieGet (selMat isOut st) tG).getD .empty) →
      Nat.beq degSlot 0 = !isOut →
      getTgt jTarget = some (tgtSlot, tgtBMap0) →
      (∀ b1, khTrieGet tgtBMap0 b1 = some tG ↔ b1 = b1_m) →
      (∀ jIdx lc slot' tgtBMap, (jIdx, lc) ∈ edges → jIdx ≠ jTarget →
        getTgt jIdx = some (slot', tgtBMap) → ∀ b1, khTrieGet tgtBMap b1 ≠ some tG) →
      (∀ lc, (jTarget, lc) ∈ edges → ∀ p ∈ lc, IsWfFrac (scaleFn p.2)) →
      let st' := edges.foldl (fun (iT, oT, bC) (jIdx, lc) =>
        match getTgt jIdx with
        | none => (iT, oT, bC)
        | some (_, tgtBMap) =>
            let k3 := k3Of jIdx
            lc.foldl (fun (iT2, oT2, bC2) (m, coeff) =>
              let c0 := scaleFn coeff
              let (triples, bC3) := match khTrieGet4 bC2 k1 m k3 k4 with
                | some ts => (ts, bC2)
                | none =>
                    let ts := khClosedPairBlock P.frontier (getM k1) m (getM k3) (getM k4)
                    (ts, khTrieSet4 bC2 k1 m k3 k4 (some ts))
              let updTrie := triples.foldl (fun mAcc (b0, b1, wt) =>
                match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
                | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul c0 (true, wt, 1))
                | _, _ => mAcc) (if Nat.beq degSlot 0 then iT2 else oT2)
              if Nat.beq degSlot 0 then (updTrie, oT2, bC3) else (iT2, updTrie, bC3))
              (iT, oT, bC)) st
      GlobalThreeTermInv st' ∧
      RowInv ((khTrieGet (selMat isOut st') tG).getD .empty) ∧
      ∀ sG : ℕ,
        khFracToRat ((khTrieGet ((khTrieGet (selMat isOut st') tG).getD .empty) sG).getD khFracZero) =
          khFracToRat ((khTrieGet ((khTrieGet (selMat isOut st) tG).getD .empty) sG).getD khFracZero) +
            (edges.map (fun e =>
              if e.1 = jTarget then
                (e.2.map (fun mc =>
                  let ts := khClosedPairBlock P.frontier (getM k1) mc.1 (getM (k3Of jTarget)) (getM k4)
                  (ts.map (fun tr =>
                    if khTrieGet srcBMap tr.1 = some sG ∧ tr.2.1 = b1_m then
                      khFracToRat (scaleFn mc.2) * (tr.2.2 : ℚ)
                    else 0)).sum)).sum
              else 0)).sum := by
    intro isOut degSlot tgtSlot getTgt k1 k3Of k4 scaleFn srcBMap tgtBMap0 jTarget b1_m tG edges
    induction edges with
    | nil =>
        intro st hG hR _ _ _ _ _
        exact ⟨hG, hR, fun _ => by simp⟩
    | cons ej rest ih =>
        rcases ej with ⟨jIdx, lc⟩
        rintro ⟨iT, oT, bC⟩ hG hR hds hTgt0 hHitIff hMiss hWf
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hMissRest : ∀ j' lc' s' bm', (j', lc') ∈ rest → j' ≠ jTarget →
            getTgt j' = some (s', bm') → ∀ b1, khTrieGet bm' b1 ≠ some tG :=
          fun j' lc' s' bm' hm => hMiss j' lc' s' bm' (List.mem_cons_of_mem _ hm)
        have hWfRest : ∀ lc', (jTarget, lc') ∈ rest → ∀ p ∈ lc', IsWfFrac (scaleFn p.2) :=
          fun lc' hm => hWf lc' (List.mem_cons_of_mem _ hm)
        by_cases hjEq : jIdx = jTarget
        · rw [hjEq, hTgt0]
          dsimp only
          obtain ⟨hG1, hR1, hQ1⟩ := h_lc_hit isOut degSlot k1 (k3Of jTarget) k4 scaleFn
            srcBMap tgtBMap0 b1_m tG lc (iT, oT, bC) hG hR hds (hWf lc (hjEq ▸ List.mem_cons_self)) hHitIff
          obtain ⟨hG2, hR2, hQ2⟩ := ih _ hG1 hR1 hds hTgt0 hHitIff hMissRest hWfRest
          refine ⟨hG2, hR2, fun sG => ?_⟩
          rw [hQ2 sG, hQ1 sG, if_pos rfl, add_assoc]
        · rcases hg : getTgt jIdx with _ | ⟨slot', tgtBMap⟩
          · obtain ⟨hG2, hR2, hQ2⟩ := ih (iT, oT, bC) hG hR hds hTgt0 hHitIff hMissRest hWfRest
            refine ⟨hG2, hR2, fun sG => ?_⟩
            rw [hQ2 sG]; simp [hjEq]
          · dsimp only
            obtain ⟨hG1, hEq1⟩ := h_lc_miss isOut degSlot k1 (k3Of jIdx) k4 scaleFn srcBMap tgtBMap tG lc
              (iT, oT, bC) hG (fun _ => hMiss jIdx lc slot' tgtBMap List.mem_cons_self hjEq hg)
            rw [← hEq1] at hR
            obtain ⟨hG2, hR2, hQ2⟩ := ih _ hG1 hR hds hTgt0 hHitIff hMissRest hWfRest
            refine ⟨hG2, hR2, fun sG => ?_⟩
            rw [hQ2 sG, hEq1]; simp [hjEq]

  have h_threeTerm_spec : ∀ (isOut : Bool),
      let E := khClosedPairThreeTerm TL hL_lo hL_hi TR qTarget hMid
      let tr := match isOut with | false => E.dInByTgt | true => E.dOutByTgt
      let nDst := if isOut then n2 else n1
      let nQuads := if isOut then nQ2 else nQ1
      let quadVec := if isOut then quadVec2 else quadVec1
      (∀ r < nDst, (∀ qId < nQuads, ∀ b1_m, (b1_m, r) ∉ (khVec65536Get quadVec qId).2.2.2.2) →
        (khTrieGet tr r).getD [] = []) ∧
      (∀ qId < nQuads,
        let qInfo := khVec65536Get quadVec qId
        let a1 := qInfo.1
        let jL := qInfo.2.1
        let b1 := qInfo.2.2.1
        let jR := qInfo.2.2.2.1
        let tgtBList := qInfo.2.2.2.2
        ((hL_lo ≤ a1 - 1 ∧ a1 ≤ hL_hi) → ∀ e ∈ khGetDiff TL (a1 - 1), ∀ p ∈ e.2, IsWfFrac p.2) →
        ((∃ dR0 ∈ TR.degs, dR0.h = b1 - 1) → ∀ e ∈ khGetDiff TR (b1 - 1), ∀ p ∈ e.2, IsWfFrac p.2) →
        ∀ p ∈ tgtBList,
          ∃ sTr : KhNatTrie KhFrac,
            IsCanonicalTrie sTr ∧
            (∀ sG f, khTrieGet sTr sG = some f → IsNormFrac f) ∧
            (khTrieGet tr p.2).getD [] = khTrieToList sTr ∧
            ∀ sG : ℕ, khFracToRat ((khTrieGet sTr sG).getD khFracZero) =
              quadEntryQ a1 jL b1 jR p.1 sG) := by
    intro isOut
    dsimp only
    let tgtSlot : ℕ := if isOut then 2 else 1
    let hSrc : ℤ := if isOut then hMid else hMid - 1
    let hTarget : ℤ := if isOut then hMid + 1 else hMid
    let nDst : ℕ := if isOut then n2 else n1
    let nQuads : ℕ := if isOut then nQ2 else nQ1
    let quadVec := if isOut then quadVec2 else quadVec1
    let gidToQ := if isOut then gidToQ2 else gidToQ1
    have hSlot : KhTargetSlotSpec P degsL degsR tgtSlot hTarget nDst nQuads quadVec gidToQ := by
      cases isOut; exact hp_slot1; exact hp_slot2
    have hGInit : GlobalThreeTermInv (.empty, .empty, .empty) :=
      ⟨tf_can2_emp, tf_can2_emp, fun _ _ _ _ _ h => by cases h⟩
    have hSlotSrc : ∀ (a : ℤ) (iL : ℕ) (b : ℤ) (iR degSlot : ℕ) (srcBMap : KhNatTrie ℕ),
        (a, iL, b, iR) ∈ P.activePairs →
        khTrieGet4 P.pairTrie (khEncodeInt a) iL (khEncodeInt b) iR = some (degSlot, srcBMap) →
        (Nat.beq degSlot 0 = !isOut ↔ a + b = hSrc) := by
      intro a iL b iR degSlot srcBMap hAct hGet
      obtain ⟨degSlot', _, hGet', hLt2⟩ := (hp_actIff a iL b iR).mp hAct
      rw [hGet] at hGet'
      have hds_eq : degSlot = degSlot' := (Prod.mk.inj (Option.some.inj hGet')).1
      have hlt : degSlot < 2 := hds_eq ▸ hLt2
      have ⟨_, _, hLo, hHi, hForm⟩ := hp_pairTrie a iL b iR degSlot srcBMap hGet
      rw [hForm] at hlt
      by_cases h1 : a + b = hMid - 1
      · have hds0 : degSlot = 0 := by rw [hForm, if_pos h1]
        rw [hds0]
        cases isOut
        · exact ⟨fun _ => h1, fun _ => rfl⟩
        · constructor
          · intro h; cases h
          · intro h2; change a + b = hMid at h2; omega
      · rw [if_neg h1] at hlt
        by_cases h2 : a + b = hMid
        · have hds1 : degSlot = 1 := by rw [hForm, if_neg h1, if_pos h2]
          rw [hds1]
          cases isOut
          · constructor
            · intro h; cases h
            · intro h1'; exact absurd h1' h1
          · exact ⟨fun _ => h2, fun _ => rfl⟩
        · rw [if_neg h2] at hlt
          omega
    have hTgtSlotEq : ∀ (a1' : ℤ) (jL' : ℕ) (b1' : ℤ) (jR' slot' : ℕ) (bm : KhNatTrie ℕ),
        a1' + b1' = hTarget →
        khTrieGet4 P.pairTrie (khEncodeInt a1') jL' (khEncodeInt b1') jR' = some (slot', bm) →
        slot' = tgtSlot := by
      intro a1' jL' b1' jR' slot' bm hSum hGet
      have ⟨_, _, _, _, hForm⟩ := hp_pairTrie a1' jL' b1' jR' slot' bm hGet
      rw [hForm, hSum]
      cases isOut <;> simp only [hTarget, tgtSlot, ↓reduceIte, Bool.false_eq_true] <;>
        split_ifs <;> omega

    let finalSt := P.activePairs.foldl (khPairStepActive P) (.empty, .empty, .empty)
    have hFinalTrEq : ∀ r : ℕ,
        (khTrieGet (match isOut with
          | false => (khClosedPairThreeTerm TL hL_lo hL_hi TR qTarget hMid).dInByTgt
          | true => (khClosedPairThreeTerm TL hL_lo hL_hi TR qTarget hMid).dOutByTgt) r).getD [] =
        (khTrieGet ((khTrieToList (selMat isOut finalSt)).foldl (fun acc (t, sTr) =>
          khTrieSet acc t (some (khTrieToList sTr))) .empty) r).getD [] := by
      intro r; unfold khClosedPairThreeTerm; dsimp only; rw [hP_def]; cases isOut <;> rfl

    refine ⟨?_, ?_⟩
    · 
      intro r hr hUnowned
      have hNoHit : ∀ a1' jL' b1' jR' slot' bm,
          a1' + b1' = hTarget →
          khTrieGet4 P.pairTrie (khEncodeInt a1') jL' (khEncodeInt b1') jR' = some (slot', bm) →
          ∀ b1, khTrieGet bm b1 ≠ some r := by
        intro a1' jL' b1' jR' slot' bm hSum hGet b1 hHit
        have hs' := hTgtSlotEq a1' jL' b1' jR' slot' bm hSum hGet
        subst hs'
        obtain ⟨_, hqLt, hq1, hq2, hq3, hq4⟩ := hSlot.2.2 a1' jL' b1' jR' bm b1 r hGet hHit
        let qId := khVec65536Get gidToQ r - 1
        obtain ⟨_, _, _, _, _, _, _, _, tgtBMap0, hGet0, hMemIff⟩ := hSlot.2.1 qId hqLt
        rw [hq1, hq2, hq3, hq4] at hGet0
        rw [hGet] at hGet0
        have hbm : bm = tgtBMap0 := (Prod.mk.inj (Option.some.inj hGet0)).2
        subst hbm
        exact hUnowned qId hqLt b1 ((hMemIff b1 r).mpr hHit)
      have hFoldUnowned : ∀ (qs : List (ℤ × ℕ × ℤ × ℕ)) st,
          (∀ q ∈ qs, q ∈ P.activePairs) →
          GlobalThreeTermInv st →
          (khTrieGet (selMat isOut st) r).getD .empty = .empty →
          let stOut := qs.foldl (khPairStepActive P) st
          GlobalThreeTermInv stOut ∧ (khTrieGet (selMat isOut stOut) r).getD .empty = .empty := by
        intro qs
        induction qs with
        | nil => intro st _ hG hE; exact ⟨hG, hE⟩
        | cons q rest ih =>
            rcases q with ⟨a, iL, b, iR⟩
            rintro ⟨iT0, oT0, bC0⟩ hSub hG hE
            simp only [List.foldl_cons]
            have hqAct : (a, iL, b, iR) ∈ P.activePairs := hSub _ List.mem_cons_self
            have hSubRest : ∀ q' ∈ rest, q' ∈ P.activePairs :=
              fun q' hq' => hSub q' (List.mem_cons_of_mem _ hq')
            unfold khPairStepActive
            dsimp only
            rcases hGetSrc : khTrieGet4 P.pairTrie (khEncodeInt a) iL (khEncodeInt b) iR with _ | ⟨degSlot, srcBMap⟩
            · exact ih (iT0, oT0, bC0) hSubRest hG hE
            · dsimp only
              rw [h_eta3]
              obtain ⟨hG1, hE1⟩ := h_edges_miss isOut degSlot
                (fun jL' => khTrieGet4 P.pairTrie (khEncodeInt (a + 1)) jL' (khEncodeInt b) iR)
                ((khTrieGet2 P.midLTrie (khEncodeInt a) iL).getD 0)
                (fun jL' => (khTrieGet2 P.midLTrie (khEncodeInt (a + 1)) jL').getD 0)
                ((khTrieGet2 P.midRTrie (khEncodeInt b) iR).getD 0)
                (fun c => c) srcBMap r
                ((khTrieGet2 P.outLTrie (khEncodeInt a) iL).getD []) (iT0, oT0, bC0) hG
                (fun jL' _ slot' bm _ hds hg => by
                  have hab : a + b = hSrc := (hSlotSrc a iL b iR degSlot srcBMap hqAct hGetSrc).mp hds
                  have hsum : (a + 1) + b = hTarget := by
                    cases isOut <;> simp only [hSrc, hTarget, ↓reduceIte, Bool.false_eq_true] at hab ⊢ <;> omega
                  exact hNoHit (a + 1) jL' b iR slot' bm hsum hg)
              obtain ⟨hG2, hE2⟩ := h_edges_miss isOut degSlot
                (fun jR' => khTrieGet4 P.pairTrie (khEncodeInt a) iL (khEncodeInt (b + 1)) jR')
                ((khTrieGet2 P.midRTrie (khEncodeInt b) iR).getD 0)
                (fun jR' => (khTrieGet2 P.midRTrie (khEncodeInt (b + 1)) jR').getD 0)
                ((khTrieGet2 P.midLTrie (khEncodeInt a) iL).getD 0)
                (fun c => khFracMul (if khIntEven a then khFracOne else khFracNegOne) c) srcBMap r
                ((khTrieGet2 P.outRTrie (khEncodeInt b) iR).getD []) _ hG1
                (fun jR' _ slot' bm _ hds hg => by
                  have hab : a + b = hSrc := (hSlotSrc a iL b iR degSlot srcBMap hqAct hGetSrc).mp hds
                  have hsum : a + (b + 1) = hTarget := by
                    cases isOut <;> simp only [hSrc, hTarget, ↓reduceIte, Bool.false_eq_true] at hab ⊢ <;> omega
                  exact hNoHit a iL (b + 1) jR' slot' bm hsum hg)
              exact ih _ hSubRest hG2 (hE2.trans (hE1.trans hE))
      obtain ⟨hGFin, hEFin⟩ := hFoldUnowned P.activePairs (.empty, .empty, .empty)
        (fun _ h => h) hGInit (by cases isOut <;> rfl)
      have hCanFin : IsCanonicalTrie2 (selMat isOut finalSt) := by
        cases isOut; exact hGFin.1; exact hGFin.2.1
      rw [hFinalTrEq r, h_flatten_get (selMat isOut finalSt) r hCanFin, hEFin]
      rfl

    · 
      intro qId hqId
      let qInfo := khVec65536Get quadVec qId
      let a1 := qInfo.1
      let jL := qInfo.2.1
      let b1 := qInfo.2.2.1
      let jR := qInfo.2.2.2.1
      let tgtBList := qInfo.2.2.2.2
      intro hWfL hWfR p hp
      rcases p with ⟨b1_m, tG⟩
      obtain ⟨hSumTgt, _, _, _, _, _, hNdSnd, hMemProps, tgtBMap0, hGetTgt0, hTgtMemIff⟩ :=
        hSlot.2.1 qId hqId
      have hSumAB : a1 + b1 = hTarget := hSumTgt
      have hWfL' : (hL_lo ≤ a1 - 1 ∧ a1 ≤ hL_hi) → ∀ e ∈ khGetDiff TL (a1 - 1), ∀ p ∈ e.2, IsWfFrac p.2 := hWfL
      have hWfR' : (∃ dR0 ∈ TR.degs, dR0.h = b1 - 1) → ∀ e ∈ khGetDiff TR (b1 - 1), ∀ p ∈ e.2, IsWfFrac p.2 := hWfR
      have hGidEq : khVec65536Get gidToQ tG = qId + 1 := (hMemProps (b1_m, tG) hp).2.2
      have hHitIff0 : ∀ b1', khTrieGet tgtBMap0 b1' = some tG ↔ b1' = b1_m := by
        intro b1'
        constructor
        · intro hh
          exact h_nodup_snd_uniq tgtBList b1' b1_m tG hNdSnd ((hTgtMemIff b1' tG).mpr hh) hp
        · intro hb'
          rw [hb']
          exact (hTgtMemIff b1_m tG).mp hp
      have hMissOther : ∀ a1' jL' b1' jR' slot' bm,
          a1' + b1' = hTarget →
          (a1', jL', b1', jR') ≠ (a1, jL, b1, jR) →
          khTrieGet4 P.pairTrie (khEncodeInt a1') jL' (khEncodeInt b1') jR' = some (slot', bm) →
          ∀ b1_x, khTrieGet bm b1_x ≠ some tG := by
        intro a1' jL' b1' jR' slot' bm hSum hNeQ hGet b1_x hHit
        have hs' := hTgtSlotEq a1' jL' b1' jR' slot' bm hSum hGet
        subst hs'
        obtain ⟨_, _, hq1, hq2, hq3, hq4⟩ := hSlot.2.2 a1' jL' b1' jR' bm b1_x tG hGet hHit
        have hqEq : khVec65536Get gidToQ tG - 1 = qId := by omega
        rw [hqEq] at hq1 hq2 hq3 hq4
        exact hNeQ (by rw [← hq1, ← hq2, ← hq3, ← hq4])

      let a0 := a1 - 1
      let b0 := b1 - 1
      let midL1 := (khTrieGet2 P.midLTrie (khEncodeInt a1) jL).getD 0
      let midR1 := (khTrieGet2 P.midRTrie (khEncodeInt b1) jR).getD 0
      let sgnQ : ℚ := if khIntEven a1 then 1 else -1

      let wL (sG : ℕ) (e : (ℕ × ℕ) × KhCobLinComb) : ℚ :=
        if hL_lo ≤ a0 ∧ a0 + 1 ≤ hL_hi then
          if e.1.2 = jL then
            match khTrieGet4 P.pairTrie (khEncodeInt a0) e.1.1 (khEncodeInt b1) jR with
            | none => 0
            | some (_, srcBMap) =>
                let midL0 := (khTrieGet2 P.midLTrie (khEncodeInt a0) e.1.1).getD 0
                (e.2.map (fun mc =>
                  let ts := khClosedPairBlock P.frontier (getM midL0) mc.1 (getM midL1) (getM midR1)
                  (ts.map (fun tr =>
                    if khTrieGet srcBMap tr.1 = some sG ∧ tr.2.1 = b1_m then
                      khFracToRat mc.2 * (tr.2.2 : ℚ)
                    else 0)).sum)).sum
          else 0
        else 0

      let wR (sG : ℕ) (e : (ℕ × ℕ) × KhCobLinComb) : ℚ :=
        if e.1.2 = jR then
          match khTrieGet4 P.pairTrie (khEncodeInt a1) jL (khEncodeInt b0) e.1.1 with
          | none => 0
          | some (_, srcBMap) =>
              let midR0 := (khTrieGet2 P.midRTrie (khEncodeInt b0) e.1.1).getD 0
              (e.2.map (fun mc =>
                let ts := khClosedPairBlock P.frontier (getM midR0) mc.1 (getM midR1) (getM midL1)
                (ts.map (fun tr =>
                  if khTrieGet srcBMap tr.1 = some sG ∧ tr.2.1 = b1_m then
                    sgnQ * khFracToRat mc.2 * (tr.2.2 : ℚ)
                  else 0)).sum)).sum
        else 0

      let deltaL (sG : ℕ) (q : ℤ × ℕ × ℤ × ℕ) : ℚ :=
        (((khGetDiff TL a0).filter (fun e => decide ((a0, e.1.1, b1, jR) = q))).map (wL sG)).sum
      let deltaR (sG : ℕ) (q : ℤ × ℕ × ℤ × ℕ) : ℚ :=
        (((khGetDiff TR b0).filter (fun e => decide ((a1, jL, b0, e.1.1) = q))).map (wR sG)).sum

      have hStepOwned : ∀ (q : ℤ × ℕ × ℤ × ℕ) st,
          q ∈ P.activePairs →
          GlobalThreeTermInv st →
          RowInv ((khTrieGet (selMat isOut st) tG).getD .empty) →
          let st' := khPairStepActive P st q
          GlobalThreeTermInv st' ∧
          RowInv ((khTrieGet (selMat isOut st') tG).getD .empty) ∧
          ∀ sG : ℕ,
            khFracToRat ((khTrieGet ((khTrieGet (selMat isOut st') tG).getD .empty) sG).getD khFracZero) =
              khFracToRat ((khTrieGet ((khTrieGet (selMat isOut st) tG).getD .empty) sG).getD khFracZero) +
                deltaL sG q + deltaR sG q := by
        rintro ⟨a, iL, b, iR⟩ st hqAct hG hR
        obtain ⟨degSlot0, srcBMap0, hGetSrc, hLt2⟩ := (hp_actIff a iL b iR).mp hqAct
        have hStepUnfold : khPairStepActive P st (a, iL, b, iR) =
            (let aEnc := khEncodeInt a
             let bEnc := khEncodeInt b
             let midL0 := (khTrieGet2 P.midLTrie aEnc iL).getD 0
             let midR0 := (khTrieGet2 P.midRTrie bEnc iR).getD 0
             let a1Enc := khEncodeInt (a + 1)
             let edgesL := (khTrieGet2 P.outLTrie aEnc iL).getD []
             let st1 := edgesL.foldl (fun (iT, oT, bC) (jL', lc) =>
               match khTrieGet4 P.pairTrie a1Enc jL' bEnc iR with
               | none => (iT, oT, bC)
               | some (_, tgtBMap) =>
                   let midL1' := (khTrieGet2 P.midLTrie a1Enc jL').getD 0
                   lc.foldl (fun (iT2, oT2, bC2) (mL, coeff) =>
                     let (triples, bC3) := match khTrieGet4 bC2 midL0 mL midL1' midR0 with
                       | some ts => (ts, bC2)
                       | none =>
                           let ts := khClosedPairBlock P.frontier (getM midL0) mL (getM midL1') (getM midR0)
                           (ts, khTrieSet4 bC2 midL0 mL midL1' midR0 (some ts))
                     let updTrie := triples.foldl (fun mAcc (b0_m, b1_x, wt) =>
                       match khTrieGet srcBMap0 b0_m, khTrieGet tgtBMap b1_x with
                       | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul coeff (true, wt, 1))
                       | _, _ => mAcc) (if Nat.beq degSlot0 0 then iT2 else oT2)
                     if Nat.beq degSlot0 0 then (updTrie, oT2, bC3) else (iT2, updTrie, bC3))
                     (iT, oT, bC)) st
             let sgn : KhFrac := if khIntEven a then khFracOne else khFracNegOne
             let b1Enc := khEncodeInt (b + 1)
             let edgesR := (khTrieGet2 P.outRTrie bEnc iR).getD []
             edgesR.foldl (fun (iT, oT, bC) (jR', lc) =>
               match khTrieGet4 P.pairTrie aEnc iL b1Enc jR' with
               | none => (iT, oT, bC)
               | some (_, tgtBMap) =>
                   let midR1' := (khTrieGet2 P.midRTrie b1Enc jR').getD 0
                   lc.foldl (fun (iT2, oT2, bC2) (mR, coeff) =>
                     let sCoeff := khFracMul sgn coeff
                     let (triples, bC3) := match khTrieGet4 bC2 midR0 mR midR1' midL0 with
                       | some ts => (ts, bC2)
                       | none =>
                           let ts := khClosedPairBlock P.frontier (getM midR0) mR (getM midR1') (getM midL0)
                           (ts, khTrieSet4 bC2 midR0 mR midR1' midL0 (some ts))
                     let updTrie := triples.foldl (fun mAcc (b0_m, b1_x, wt) =>
                       match khTrieGet srcBMap0 b0_m, khTrieGet tgtBMap b1_x with
                       | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul sCoeff (true, wt, 1))
                       | _, _ => mAcc) (if Nat.beq degSlot0 0 then iT2 else oT2)
                     if Nat.beq degSlot0 0 then (updTrie, oT2, bC3) else (iT2, updTrie, bC3))
                     (iT, oT, bC)) st1) := by
          rcases st with ⟨iT0, oT0, bC0⟩
          unfold khPairStepActive
          dsimp only [getM, addMatEntry]
          rcases hGetSrc' : khTrieGet4 P.pairTrie (khEncodeInt a) iL (khEncodeInt b) iR with _ | ⟨degSlot', srcBMap'⟩
          · rw [hGetSrc'] at hGetSrc; cases hGetSrc
          · dsimp only
            rcases Prod.mk.inj (Option.some.inj (hGetSrc'.symm.trans hGetSrc)) with ⟨rfl, rfl⟩
            exact congr_arg (fun u => List.foldl _ u _) (h_eta3 _)
        rw [hStepUnfold]
        dsimp only
        
        have hLeftHalf :
            let aEnc := khEncodeInt a
            let bEnc := khEncodeInt b
            let midL0 := (khTrieGet2 P.midLTrie aEnc iL).getD 0
            let midR0 := (khTrieGet2 P.midRTrie bEnc iR).getD 0
            let a1Enc := khEncodeInt (a + 1)
            let edgesL := (khTrieGet2 P.outLTrie aEnc iL).getD []
            let st1 := edgesL.foldl (fun (iT, oT, bC) (jL', lc) =>
              match khTrieGet4 P.pairTrie a1Enc jL' bEnc iR with
              | none => (iT, oT, bC)
              | some (_, tgtBMap) =>
                  let midL1' := (khTrieGet2 P.midLTrie a1Enc jL').getD 0
                  lc.foldl (fun (iT2, oT2, bC2) (mL, coeff) =>
                    let (triples, bC3) := match khTrieGet4 bC2 midL0 mL midL1' midR0 with
                      | some ts => (ts, bC2)
                      | none =>
                          let ts := khClosedPairBlock P.frontier (getM midL0) mL (getM midL1') (getM midR0)
                          (ts, khTrieSet4 bC2 midL0 mL midL1' midR0 (some ts))
                    let updTrie := triples.foldl (fun mAcc (b0_m, b1_x, wt) =>
                      match khTrieGet srcBMap0 b0_m, khTrieGet tgtBMap b1_x with
                      | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul coeff (true, wt, 1))
                      | _, _ => mAcc) (if Nat.beq degSlot0 0 then iT2 else oT2)
                    if Nat.beq degSlot0 0 then (updTrie, oT2, bC3) else (iT2, updTrie, bC3))
                    (iT, oT, bC)) st
            GlobalThreeTermInv st1 ∧
            RowInv ((khTrieGet (selMat isOut st1) tG).getD .empty) ∧
            ∀ sG : ℕ,
              khFracToRat ((khTrieGet ((khTrieGet (selMat isOut st1) tG).getD .empty) sG).getD khFracZero) =
                khFracToRat ((khTrieGet ((khTrieGet (selMat isOut st) tG).getD .empty) sG).getD khFracZero) +
                  deltaL sG (a, iL, b, iR) := by
          by_cases hMatchL : a = a0 ∧ b = b1 ∧ iR = jR
          · rcases hMatchL with ⟨rfl, rfl, rfl⟩
            have ha1 : a0 + 1 = a1 := by dsimp only [a0]; omega
            have habSrc : a0 + b1 = hSrc := by
              dsimp only [a0]
              cases isOut <;> simp only [hSrc, hTarget, ↓reduceIte, Bool.false_eq_true] at hSumAB ⊢ <;> omega
            have hds : Nat.beq degSlot0 0 = !isOut :=
              (hSlotSrc a0 iL b1 jR degSlot0 srcBMap0 hqAct hGetSrc).mpr habSrc
            have hGetTgtL : khTrieGet4 P.pairTrie (khEncodeInt (a0 + 1)) jL (khEncodeInt b1) jR =
                some (tgtSlot, tgtBMap0) := by rw [ha1]; exact hGetTgt0
            obtain ⟨hG1, hR1, hQ1⟩ := h_edges_eval isOut degSlot0 tgtSlot
              (fun jL' => khTrieGet4 P.pairTrie (khEncodeInt (a0 + 1)) jL' (khEncodeInt b1) jR)
              ((khTrieGet2 P.midLTrie (khEncodeInt a0) iL).getD 0)
              (fun jL' => (khTrieGet2 P.midLTrie (khEncodeInt (a0 + 1)) jL').getD 0)
              ((khTrieGet2 P.midRTrie (khEncodeInt b1) jR).getD 0)
              (fun c => c) srcBMap0 tgtBMap0 jL b1_m tG
              ((khTrieGet2 P.outLTrie (khEncodeInt a0) iL).getD []) st
              hG hR hds hGetTgtL hHitIff0
              (fun jL' _ slot' bm _ hjNe hg =>
                hMissOther (a0 + 1) jL' b1 jR slot' bm (by rw [ha1]; exact hSumTgt)
                  (fun heq => hjNe (Prod.mk.inj (Prod.mk.inj heq).2).1) hg)
              (fun lc hmem p0 hp0 => by
                rw [hp_outL a0 iL] at hmem
                by_cases hWin : hL_lo ≤ a0 ∧ a0 + 1 ≤ hL_hi
                · rw [if_pos hWin] at hmem
                  have hm2 := List.mem_reverse.mp hmem
                  rcases List.mem_map.mp hm2 with ⟨e, he_flt, he_eq⟩
                  have he_in := (List.mem_filter.mp he_flt).1
                  have hlc : e.2 = lc := (Prod.mk.inj he_eq).2
                  rw [← hlc] at hp0
                  exact hWfL' ⟨hWin.1, by dsimp only [a0] at hWin; omega⟩ e he_in p0 hp0
                · rw [if_neg hWin] at hmem; cases hmem)
            refine ⟨hG1, hR1, fun sG => ?_⟩
            rw [hQ1 sG]
            apply congr_arg (HAdd.hAdd _)
            rw [hp_outL a0 iL]
            have hFltEq : (khGetDiff TL a0).filter (fun e => decide ((a0, e.1.1, b1, jR) = (a0, iL, b1, jR))) =
                (khGetDiff TL a0).filter (fun e => Nat.beq e.1.1 iL) := by
              apply congr_arg (fun p => List.filter p (khGetDiff TL a0))
              funext e
              cases hbe : Nat.beq e.1.1 iL
              · have hne : e.1.1 ≠ iL := (h_beq_false _ _).mp hbe
                exact decide_eq_false (fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).1)
              · have heq : e.1.1 = iL := (h_beq_iff _ _).mp hbe
                exact decide_eq_true (by rw [heq])
            dsimp only [deltaL]
            rw [hFltEq]
            by_cases hWin : hL_lo ≤ a0 ∧ a0 + 1 ≤ hL_hi
            · rw [if_pos hWin, List.map_reverse, List.sum_reverse, List.map_map]
              apply congr_arg List.sum
              apply List.map_congr_left
              intro e he
              have hiL : e.1.1 = iL := (h_beq_iff _ _).mp (List.mem_filter.mp he).2
              dsimp only [Function.comp, wL]
              rw [if_pos hWin, ha1, hiL, hGetSrc]
            · rw [if_neg hWin]
              simp only [List.map_nil, List.sum_nil]
              symm
              apply List.sum_eq_zero
              intro x hx
              rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
              dsimp only [wL]
              rw [if_neg hWin]
          · obtain ⟨hG1, hEq1⟩ := h_edges_miss isOut degSlot0
              (fun jL' => khTrieGet4 P.pairTrie (khEncodeInt (a + 1)) jL' (khEncodeInt b) iR)
              ((khTrieGet2 P.midLTrie (khEncodeInt a) iL).getD 0)
              (fun jL' => (khTrieGet2 P.midLTrie (khEncodeInt (a + 1)) jL').getD 0)
              ((khTrieGet2 P.midRTrie (khEncodeInt b) iR).getD 0)
              (fun c => c) srcBMap0 tG
              ((khTrieGet2 P.outLTrie (khEncodeInt a) iL).getD []) st hG
              (fun jL' _ slot' bm _ hds hg => by
                have hab : a + b = hSrc := (hSlotSrc a iL b iR degSlot0 srcBMap0 hqAct hGetSrc).mp hds
                have hsum : (a + 1) + b = hTarget := by
                  cases isOut <;> simp only [hSrc, hTarget, ↓reduceIte, Bool.false_eq_true] at hab ⊢ <;> omega
                refine hMissOther (a + 1) jL' b iR slot' bm hsum (fun heq => hMatchL ?_) hg
                have h1 : a + 1 = a1 := (Prod.mk.inj heq).1
                have h3 : b = b1 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1
                have h4 : iR = jR := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2
                exact ⟨by dsimp only [a0]; omega, h3, h4⟩)
            rw [← hEq1] at hR
            refine ⟨hG1, hR, fun sG => ?_⟩
            have hd0 : deltaL sG (a, iL, b, iR) = 0 := by
              dsimp only [deltaL]
              apply List.sum_eq_zero
              intro x hx
              rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
              have hdec := (List.mem_filter.mp he).2
              have heq := of_decide_eq_true hdec
              exfalso
              exact hMatchL ⟨(Prod.mk.inj heq).1.symm,
                (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1.symm,
                (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2.symm⟩
            rw [hEq1, hd0, add_zero]

        obtain ⟨hG1, hR1, hQL⟩ := hLeftHalf
        let st1 := ((khTrieGet2 P.outLTrie (khEncodeInt a) iL).getD []).foldl (fun (iT, oT, bC) (jL', lc) =>
          match khTrieGet4 P.pairTrie (khEncodeInt (a + 1)) jL' (khEncodeInt b) iR with
          | none => (iT, oT, bC)
          | some (_, tgtBMap) =>
              let midL1' := (khTrieGet2 P.midLTrie (khEncodeInt (a + 1)) jL').getD 0
              lc.foldl (fun (iT2, oT2, bC2) (mL, coeff) =>
                let (triples, bC3) := match khTrieGet4 bC2 ((khTrieGet2 P.midLTrie (khEncodeInt a) iL).getD 0) mL midL1' ((khTrieGet2 P.midRTrie (khEncodeInt b) iR).getD 0) with
                  | some ts => (ts, bC2)
                  | none =>
                      let ts := khClosedPairBlock P.frontier (getM ((khTrieGet2 P.midLTrie (khEncodeInt a) iL).getD 0)) mL (getM midL1') (getM ((khTrieGet2 P.midRTrie (khEncodeInt b) iR).getD 0))
                      (ts, khTrieSet4 bC2 ((khTrieGet2 P.midLTrie (khEncodeInt a) iL).getD 0) mL midL1' ((khTrieGet2 P.midRTrie (khEncodeInt b) iR).getD 0) (some ts))
                let updTrie := triples.foldl (fun mAcc (b0_m, b1_x, wt) =>
                  match khTrieGet srcBMap0 b0_m, khTrieGet tgtBMap b1_x with
                  | some sG, some tG' => addMatEntry mAcc sG tG' (khFracMul coeff (true, wt, 1))
                  | _, _ => mAcc) (if Nat.beq degSlot0 0 then iT2 else oT2)
                if Nat.beq degSlot0 0 then (updTrie, oT2, bC3) else (iT2, updTrie, bC3))
                (iT, oT, bC)) st

        
        let sgn : KhFrac := if khIntEven a then khFracOne else khFracNegOne
        have hWfSgn : IsWfFrac sgn := by
          dsimp only [sgn]; split_ifs; exact tf_wf_one; exact tf_wf_negOne
        by_cases hMatchR : a = a1 ∧ iL = jL ∧ b = b0
        · rcases hMatchR with ⟨rfl, rfl, rfl⟩
          have hb1 : b0 + 1 = b1 := by dsimp only [b0]; omega
          have habSrc : a1 + b0 = hSrc := by
            dsimp only [b0]
            cases isOut <;> simp only [hSrc, hTarget, ↓reduceIte, Bool.false_eq_true] at hSumAB ⊢ <;> omega
          have hds : Nat.beq degSlot0 0 = !isOut :=
            (hSlotSrc a1 jL b0 iR degSlot0 srcBMap0 hqAct hGetSrc).mpr habSrc
          have hGetTgtR : khTrieGet4 P.pairTrie (khEncodeInt a1) jL (khEncodeInt (b0 + 1)) jR =
              some (tgtSlot, tgtBMap0) := by rw [hb1]; exact hGetTgt0
          have hdR0_ex : ∃ dR0 ∈ TR.degs, dR0.h = b1 - 1 := by
            obtain ⟨_, ⟨dR0, hdR0, hdRh, _⟩, _⟩ := hp_pairTrie a1 jL b0 iR degSlot0 srcBMap0 hGetSrc
            exact ⟨dR0, hdR0, hdRh⟩
          have hRatSgn : khFracToRat sgn = sgnQ := by
            dsimp only [sgn, sgnQ]
            cases khIntEven a1
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact tf_rat_negOne
            · simp only [↓reduceIte]; exact tf_rat_one
          obtain ⟨hG2, hR2, hQ2⟩ := h_edges_eval isOut degSlot0 tgtSlot
            (fun jR' => khTrieGet4 P.pairTrie (khEncodeInt a1) jL (khEncodeInt (b0 + 1)) jR')
            ((khTrieGet2 P.midRTrie (khEncodeInt b0) iR).getD 0)
            (fun jR' => (khTrieGet2 P.midRTrie (khEncodeInt (b0 + 1)) jR').getD 0)
            ((khTrieGet2 P.midLTrie (khEncodeInt a1) jL).getD 0)
            (fun c => khFracMul sgn c) srcBMap0 tgtBMap0 jR b1_m tG
            ((khTrieGet2 P.outRTrie (khEncodeInt b0) iR).getD []) st1
            hG1 hR1 hds hGetTgtR hHitIff0
            (fun jR' _ slot' bm _ hjNe hg =>
              hMissOther a1 jL (b0 + 1) jR' slot' bm (by rw [hb1]; exact hSumTgt)
                (fun heq => hjNe (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2) hg)
            (fun lc hmem p0 hp0 => by
              rw [hp_outR b0 iR] at hmem
              have hm2 := List.mem_reverse.mp hmem
              rcases List.mem_map.mp hm2 with ⟨e, he_flt, he_eq⟩
              have he_in := (List.mem_filter.mp he_flt).1
              have hlc : e.2 = lc := (Prod.mk.inj he_eq).2
              rw [← hlc] at hp0
              exact (tf_mul sgn p0.2 hWfSgn (hWfR hdR0_ex e he_in p0 hp0)).1)
          refine ⟨hG2, hR2, fun sG => ?_⟩
          rw [hQ2 sG, hQL sG]
          apply congr_arg (HAdd.hAdd _)
          rw [hp_outR b0 iR]
          have hFltEq : (khGetDiff TR b0).filter (fun e => decide ((a1, jL, b0, e.1.1) = (a1, jL, b0, iR))) =
              (khGetDiff TR b0).filter (fun e => Nat.beq e.1.1 iR) := by
            apply congr_arg (fun p => List.filter p (khGetDiff TR b0))
            funext e
            cases hbe : Nat.beq e.1.1 iR
            · have hne : e.1.1 ≠ iR := (h_beq_false _ _).mp hbe
              exact decide_eq_false (fun h => hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2)
            · have heq : e.1.1 = iR := (h_beq_iff _ _).mp hbe
              exact decide_eq_true (by rw [heq])
          dsimp only [deltaR]
          rw [hFltEq, List.map_reverse, List.sum_reverse, List.map_map]
          apply congr_arg List.sum
          apply List.map_congr_left
          intro e he
          have hiR : e.1.1 = iR := (h_beq_iff _ _).mp (List.mem_filter.mp he).2
          have he_in : e ∈ khGetDiff TR b0 := (List.mem_filter.mp he).1
          dsimp only [Function.comp, wR]
          rw [hb1, hiR, hGetSrc]
          by_cases hjEq : e.1.2 = jR
          · rw [if_pos hjEq, if_pos hjEq]
            apply congr_arg List.sum
            apply List.map_congr_left
            intro mc hmc
            have hWfMc : IsWfFrac mc.2 := hWfR hdR0_ex e he_in mc hmc
            have hRatMul := (tf_mul sgn mc.2 hWfSgn hWfMc).2
            rw [hRatSgn] at hRatMul
            apply congr_arg List.sum
            apply List.map_congr_left
            intro tr0 _
            rw [hRatMul]
          · rw [if_neg hjEq, if_neg hjEq]
        · obtain ⟨hG2, hEq2⟩ := h_edges_miss isOut degSlot0
            (fun jR' => khTrieGet4 P.pairTrie (khEncodeInt a) iL (khEncodeInt (b + 1)) jR')
            ((khTrieGet2 P.midRTrie (khEncodeInt b) iR).getD 0)
            (fun jR' => (khTrieGet2 P.midRTrie (khEncodeInt (b + 1)) jR').getD 0)
            ((khTrieGet2 P.midLTrie (khEncodeInt a) iL).getD 0)
            (fun c => khFracMul sgn c) srcBMap0 tG
            ((khTrieGet2 P.outRTrie (khEncodeInt b) iR).getD []) st1 hG1
            (fun jR' _ slot' bm _ hds hg => by
              have hab : a + b = hSrc := (hSlotSrc a iL b iR degSlot0 srcBMap0 hqAct hGetSrc).mp hds
              have hsum : a + (b + 1) = hTarget := by
                cases isOut <;> simp only [hSrc, hTarget, ↓reduceIte, Bool.false_eq_true] at hab ⊢ <;> omega
              refine hMissOther a iL (b + 1) jR' slot' bm hsum (fun heq => hMatchR ?_) hg
              have h1 : a = a1 := (Prod.mk.inj heq).1
              have h2 : iL = jL := (Prod.mk.inj (Prod.mk.inj heq).2).1
              have h3 : b + 1 = b1 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1
              exact ⟨h1, h2, by dsimp only [b0]; omega⟩)
          rw [← hEq2] at hR1
          refine ⟨hG2, hR1, fun sG => ?_⟩
          have hd0 : deltaR sG (a, iL, b, iR) = 0 := by
            dsimp only [deltaR]
            apply List.sum_eq_zero
            intro x hx
            rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
            have hdec := (List.mem_filter.mp he).2
            have heq := of_decide_eq_true hdec
            exfalso
            exact hMatchR ⟨(Prod.mk.inj heq).1.symm,
              (Prod.mk.inj (Prod.mk.inj heq).2).1.symm,
              (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1.symm⟩
          rw [hEq2, hQL sG, hd0, add_zero]

      have hFoldOwned : ∀ (qs : List (ℤ × ℕ × ℤ × ℕ)) st,
          (∀ q ∈ qs, q ∈ P.activePairs) →
          GlobalThreeTermInv st →
          RowInv ((khTrieGet (selMat isOut st) tG).getD .empty) →
          let stOut := qs.foldl (khPairStepActive P) st
          GlobalThreeTermInv stOut ∧
          RowInv ((khTrieGet (selMat isOut stOut) tG).getD .empty) ∧
          ∀ sG : ℕ,
            khFracToRat ((khTrieGet ((khTrieGet (selMat isOut stOut) tG).getD .empty) sG).getD khFracZero) =
              khFracToRat ((khTrieGet ((khTrieGet (selMat isOut st) tG).getD .empty) sG).getD khFracZero) +
                (qs.map (deltaL sG)).sum + (qs.map (deltaR sG)).sum := by
        intro qs
        induction qs with
        | nil =>
            intro st _ hG hR
            exact ⟨hG, hR, fun _ => by simp⟩
        | cons q rest ih =>
            intro st hSub hG hR
            simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            obtain ⟨hG1, hR1, hQ1⟩ := hStepOwned q st (hSub q List.mem_cons_self) hG hR
            obtain ⟨hG2, hR2, hQ2⟩ := ih _ (fun q' hq' => hSub q' (List.mem_cons_of_mem q hq')) hG1 hR1
            refine ⟨hG2, hR2, fun sG => ?_⟩
            rw [hQ2 sG, hQ1 sG]
            ring

      have hRInit : RowInv ((khTrieGet (selMat isOut (.empty, .empty, .empty)) tG).getD .empty) := by
        cases isOut <;> exact ⟨tf_can_emp, fun _ _ h => by cases h⟩
      obtain ⟨hGFin, hRFin, hQFin⟩ := hFoldOwned P.activePairs (.empty, .empty, .empty)
        (fun _ h => h) hGInit hRInit
      have hCanFin : IsCanonicalTrie2 (selMat isOut finalSt) := by
        cases isOut; exact hGFin.1; exact hGFin.2.1
      let sTr := (khTrieGet (selMat isOut finalSt) tG).getD .empty
      refine ⟨sTr, hRFin.1, fun k f hk => (hRFin.2 k f hk).2, ?_, ?_⟩
      · rw [hFinalTrEq tG, h_flatten_get (selMat isOut finalSt) tG hCanFin]
      · intro sG
        have hInit0 : khFracToRat ((khTrieGet ((khTrieGet (selMat isOut (.empty, .empty, .empty)) tG).getD .empty) sG).getD khFracZero) = 0 := by
          cases isOut <;> exact tf_rat_zero
        have hSumL : (P.activePairs.map (deltaL sG)).sum = leftEntryQ a1 jL b1 jR b1_m sG := by
          rw [h_nodup_group P.activePairs (khGetDiff TL a0) (fun e => (a0, e.1.1, b1, jR)) (wL sG) hp_actNodup]
          · dsimp only [leftEntryQ, wL]
            by_cases hWin : hL_lo ≤ a0 ∧ a0 + 1 ≤ hL_hi
            · rw [if_pos hWin]
              apply congr_arg List.sum
              apply List.map_congr_left
              intro e _
              rw [if_pos hWin]
            · rw [if_neg hWin]
              apply List.sum_eq_zero
              intro x hx
              rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
              rw [if_neg hWin]
          · intro e _ hnz
            dsimp only [wL] at hnz
            by_cases hWin : hL_lo ≤ a0 ∧ a0 + 1 ≤ hL_hi
            · rw [if_pos hWin] at hnz
              by_cases hjEq : e.1.2 = jL
              · rw [if_pos hjEq] at hnz
                rcases hg : khTrieGet4 P.pairTrie (khEncodeInt a0) e.1.1 (khEncodeInt b1) jR with _ | ⟨ds, bm⟩
                · rw [hg] at hnz; exact absurd rfl hnz
                · have ⟨_, _, _, _, hForm⟩ := hp_pairTrie a0 e.1.1 b1 jR ds bm hg
                  have hab : a0 + b1 = hSrc := by
                    dsimp only [a0]
                    cases isOut <;> simp only [hSrc, hTarget, ↓reduceIte, Bool.false_eq_true] at hSumAB ⊢ <;> omega
                  have hds_lt : ds < 2 := by
                    rw [hForm, hab]
                    cases isOut
                    · change (if hMid - 1 = hMid - 1 then 0 else if hMid - 1 = hMid then 1 else 2) < 2
                      rw [if_pos rfl]; decide
                    · change (if hMid = hMid - 1 then 0 else if hMid = hMid then 1 else 2) < 2
                      rw [if_neg (by omega), if_pos rfl]; decide
                  exact (hp_actIff a0 e.1.1 b1 jR).mpr ⟨ds, bm, hg, hds_lt⟩
              · rw [if_neg hjEq] at hnz; exact absurd rfl hnz
            · rw [if_neg hWin] at hnz; exact absurd rfl hnz
        have hSumR : (P.activePairs.map (deltaR sG)).sum = rightEntryQ a1 jL b1 jR b1_m sG := by
          rw [h_nodup_group P.activePairs (khGetDiff TR b0) (fun e => (a1, jL, b0, e.1.1)) (wR sG) hp_actNodup]
          intro e _ hnz
          dsimp only [wR] at hnz
          by_cases hjEq : e.1.2 = jR
          · rw [if_pos hjEq] at hnz
            rcases hg : khTrieGet4 P.pairTrie (khEncodeInt a1) jL (khEncodeInt b0) e.1.1 with _ | ⟨ds, bm⟩
            · rw [hg] at hnz; exact absurd rfl hnz
            · have ⟨_, _, _, _, hForm⟩ := hp_pairTrie a1 jL b0 e.1.1 ds bm hg
              have hab : a1 + b0 = hSrc := by
                dsimp only [b0]
                cases isOut <;> simp only [hSrc, hTarget, ↓reduceIte, Bool.false_eq_true] at hSumAB ⊢ <;> omega
              have hds_lt : ds < 2 := by
                rw [hForm, hab]
                cases isOut
                · change (if hMid - 1 = hMid - 1 then 0 else if hMid - 1 = hMid then 1 else 2) < 2
                  rw [if_pos rfl]; decide
                · change (if hMid = hMid - 1 then 0 else if hMid = hMid then 1 else 2) < 2
                  rw [if_neg (by omega), if_pos rfl]; decide
              exact (hp_actIff a1 jL b0 e.1.1).mpr ⟨ds, bm, hg, hds_lt⟩
          · rw [if_neg hjEq] at hnz; exact absurd rfl hnz
        have hEq := hQFin sG
        rw [hInit0, zero_add, hSumL, hSumR] at hEq
        exact hEq

  
  
  
  let BCache2Inv (bC : KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))) : Prop :=
    IsCanonicalTrie2 bC ∧
    ∀ bk m ts, khTrieGet2 bC bk m = some ts →
      ∃ x < nMs, ∃ y < nMs, ∃ z < nMs,
        bk = Nat.lor (Nat.shiftLeft x 16) (Nat.lor (Nat.shiftLeft y 8) z) ∧
        ts = khClosedPairBlock P.frontier (getM x) m (getM y) (getM z)

  have h_bCache2_emp : BCache2Inv .empty :=
    ⟨tf_can2_emp, fun _ _ _ h => by cases h⟩

  have h_bCache2_step : ∀ (bC2 : KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ))))
      (x y z m : ℕ),
      BCache2Inv bC2 → x < nMs → y < nMs → z < nMs →
      let bk1 := Nat.lor (Nat.shiftLeft x 16) (Nat.lor (Nat.shiftLeft y 8) z)
      let res := match khTrieGet2Fast bC2 bk1 m with
        | some ts => (ts, bC2)
        | none =>
            let ts := khClosedPairBlockFast TL.frontier (khVec256Get mVec x) m
              (khVec256Get mVec y) (khVec256Get mVec z)
            let rfTs := khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat))
            (ts, khStrictSet2 rfTs bC2 bk1 m (some ts))
      res.1 = khClosedPairBlock P.frontier (getM x) m (getM y) (getM z) ∧
      BCache2Inv res.2 := by
    intro bC2 x y z m hBC hx hy hz
    let bk1 := Nat.lor (Nat.shiftLeft x 16) (Nat.lor (Nat.shiftLeft y 8) z)
    change (match khTrieGet2Fast bC2 bk1 m with | some ts => (ts, bC2) | none => _).1 = _ ∧
           BCache2Inv (match khTrieGet2Fast bC2 bk1 m with | some ts => (ts, bC2) | none => _).2
    rw [f_get2Fast]
    rcases hg : khTrieGet2 bC2 bk1 m with _ | ts
    · dsimp only
      have hTsEq : khClosedPairBlockFast TL.frontier (khVec256Get mVec x) m
          (khVec256Get mVec y) (khVec256Get mVec z) =
          khClosedPairBlock P.frontier (getM x) m (getM y) (getM z) := by
        rw [hBlkEq, ← hp_front, hp_mVec x hx, hp_mVec y hy, hp_mVec z hz]
      rw [f_strictSet2 _ bC2 bk1 m _ h_rfTs hBC.1]
      refine ⟨hTsEq, tf_can2_set bC2 bk1 m _ hBC.1, ?_⟩
      intro bk' m' ts' hget'
      rw [tf_get2_set2] at hget'
      split_ifs at hget' with heq
      · rcases heq with ⟨rfl, rfl⟩
        have hts' : ts' = _ := (Option.some.inj hget').symm
        rw [hts', hTsEq]
        exact ⟨x, hx, y, hy, z, hz, rfl, rfl⟩
      · exact hBC.2 bk' m' ts' hget'
    · dsimp only
      obtain ⟨x', hx', y', hy', z', hz', hbk, hts⟩ := hBC.2 bk1 m ts hg
      have hinj := (f_key24 x y z x' y' z' (by omega) (by omega) (by omega) (by omega)).mp hbk
      rcases hinj with ⟨rfl, rfl, rfl⟩
      exact ⟨hts, hBC⟩

  have h_tgtBMask : ∀ (bList : List (ℕ × ℕ)) (b : ℕ),
      (khFoldlOpt khPingBigNat (fun m p => Nat.lor m (Nat.shiftLeft 1 p.1)) 0 bList).testBit b =
        decide (∃ p ∈ bList, p.1 = b) := by
    intro bList b
    rw [f_foldl khPingBigNat f_pingNat]
    have h_aux : ∀ (ps : List (ℕ × ℕ)) (init : ℕ),
        (ps.foldl (fun m p => Nat.lor m (Nat.shiftLeft 1 p.1)) init).testBit b =
          (init.testBit b || decide (∃ p ∈ ps, p.1 = b)) := by
      intro ps
      induction ps with
      | nil => intro init; simp
      | cons p rest ih =>
          intro init
          simp only [List.foldl_cons, ih, h_tb_lor, h_tb_shl1]
          by_cases hpb : b = p.1
          · have hex : ∃ q ∈ p :: rest, q.1 = b := ⟨p, List.mem_cons_self, hpb.symm⟩
            rw [decide_eq_true hpb, decide_eq_true hex]
            cases init.testBit b <;> rfl
          · rw [decide_eq_false hpb, Bool.or_false]
            have hiff : (∃ q ∈ p :: rest, q.1 = b) ↔ (∃ q ∈ rest, q.1 = b) := by
              constructor
              · rintro ⟨q, hq, hqb⟩
                rcases List.mem_cons.mp hq with rfl | hqr
                · exact absurd hqb.symm hpb
                · exact ⟨q, hqr, hqb⟩
              · rintro ⟨q, hqr, hqb⟩
                exact ⟨q, List.mem_cons_of_mem p hqr, hqb⟩
            by_cases hex : ∃ q ∈ rest, q.1 = b
            · rw [decide_eq_true hex, decide_eq_true (hiff.mpr hex)]
            · rw [decide_eq_false hex, decide_eq_false (fun h => hex (hiff.mp h))]
    rw [h_aux, Nat.zero_testBit, Bool.false_or]

  let InvRVec (rAV : KhVec256 (KhNatTrie ℤ)) : Prop :=
    ∀ b < 256, IsCanonicalTrie (khVec256Get rAV b) ∧
      ∀ sG z, khTrieGet (khVec256Get rAV b) sG = some z → z ≠ 0

  have h_invRVec_emp : InvRVec (khVec256Const .empty) := by
    intro b _
    rw [f_v256_const]
    exact ⟨tf_can_emp, fun _ _ h => by cases h⟩

  have h_fast_ts : ∀ (tgtBList : List (ℕ × ℕ)) (srcBW : ℕ) (s2 : ℤ)
      (ts : List (ℕ × ℕ × ℕ)) (rAV0 : KhVec256 (KhNatTrie ℤ)),
      (∀ p ∈ tgtBList, p.1 < 256) →
      InvRVec rAV0 →
      let tgtBMask := khFoldlOpt khPingBigNat (fun m p => Nat.lor m (Nat.shiftLeft 1 p.1)) 0 tgtBList
      let rAVOut := khFoldlOpt khReifyVec16 (fun rAV tr =>
        match tr with
        | (b0, b1_m, wt) =>
            let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft b0 4)) 65535
            match !Nat.beq sG1 0 && Nat.beq (Nat.land (Nat.shiftRight tgtBMask b1_m) 1) 1 with
            | false => rAV
            | true =>
                let sG := Nat.sub sG1 1
                let dTr := khVec256Get rAV b1_m
                let nv := Int.add ((khTrieGetFast dTr sG).getD 0) (Int.mul s2 (Int.ofNat wt))
                let dTr' :=
                  match khIntEq nv 0 with
                  | true => khStrictSet khReifyInt dTr sG none
                  | false => khStrictSet khReifyInt dTr sG (some nv)
                khVec256Set khReifyTrie rAV b1_m dTr') rAV0 ts
      InvRVec rAVOut ∧
      ∀ p ∈ tgtBList, ∀ sG0 : ℕ,
        (((khTrieGet (khVec256Get rAVOut p.1) sG0).getD 0 : ℚ) / 2) =
          (((khTrieGet (khVec256Get rAV0 p.1) sG0).getD 0 : ℚ) / 2) +
            (ts.map (fun tr =>
              let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft tr.1 4)) 65535
              if sG1 ≠ 0 ∧ sG1 - 1 = sG0 ∧ tr.2.1 = p.1 then
                ((s2 : ℚ) / 2) * (tr.2.2 : ℚ)
              else 0)).sum := by
    intro tgtBList srcBW s2 ts rAV0 hB256 hInv0
    let tgtBMask := khFoldlOpt khPingBigNat (fun m p => Nat.lor m (Nat.shiftLeft 1 p.1)) 0 tgtBList
    change InvRVec (khFoldlOpt khReifyVec16 _ rAV0 ts) ∧ _
    rw [f_foldl khReifyVec16 h_rfVec16]
    induction ts generalizing rAV0 with
    | nil =>
        refine ⟨hInv0, fun p _ sG0 => by simp⟩
    | cons tr rest ih =>
        rcases tr with ⟨b0, b1_m, wt⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft b0 4)) 65535
        cases hcond : !Nat.beq sG1 0 && Nat.beq (Nat.land (Nat.shiftRight tgtBMask b1_m) 1) 1
        · dsimp only
          obtain ⟨hInv1, hQ1⟩ := ih rAV0 hInv0
          refine ⟨hInv1, fun p hp sG0 => ?_⟩
          rw [hQ1 p hp sG0]
          have hFalse : ¬(sG1 ≠ 0 ∧ sG1 - 1 = sG0 ∧ b1_m = p.1) := by
            rintro ⟨hsG1, _, rfl⟩
            have hb : Nat.beq sG1 0 = false := (h_beq_false sG1 0).mpr hsG1
            have h1 : (!Nat.beq sG1 0) = true := by rw [hb]; rfl
            have h2 : Nat.beq (Nat.land (Nat.shiftRight tgtBMask p.1) 1) 1 = true := by
              rw [h_bit_extract, h_tgtBMask]
              exact decide_eq_true ⟨p, hp, rfl⟩
            rw [h1, h2] at hcond; cases hcond
          rw [if_neg hFalse, zero_add]
        · dsimp only
          obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hcond
          have hsG1_nz : sG1 ≠ 0 := by
            intro hz; rw [(h_beq_iff sG1 0).mpr hz] at h1; cases h1
          rw [h_bit_extract, h_tgtBMask] at h2
          obtain ⟨p_wit, hp_wit, hp_b⟩ := of_decide_eq_true h2
          have hb_lt : b1_m < 256 := hp_b ▸ hB256 p_wit hp_wit
          let sG := Nat.sub sG1 1
          let dTr := khVec256Get rAV0 b1_m
          have ⟨hCanD, hNzD⟩ := hInv0 b1_m hb_lt
          let nv := Int.add ((khTrieGetFast dTr sG).getD 0) (Int.mul s2 (Int.ofNat wt))
          let dTr' :=
            match khIntEq nv 0 with
            | true => khStrictSet khReifyInt dTr sG none
            | false => khStrictSet khReifyInt dTr sG (some nv)
          have hdTr'_props : (IsCanonicalTrie dTr' ∧ ∀ k z, khTrieGet dTr' k = some z → z ≠ 0) ∧
              ∀ k : ℕ, (khTrieGet dTr' k).getD 0 =
                (khTrieGet dTr k).getD 0 + (if k = sG then s2 * (wt : ℤ) else 0) := by
            have hnv_eq : nv = (khTrieGet dTr sG).getD 0 + s2 * (wt : ℤ) := by
              dsimp only [nv]; rw [f_getFast]; rfl
            dsimp only [dTr']
            cases hnv0 : khIntEq nv 0
            · dsimp only
              rw [f_strictSet khReifyInt dTr sG (some nv) f_rInt]
              have hnv_nz : nv ≠ 0 := (h_intEq_false nv 0).mp hnv0
              refine ⟨⟨tf_can_set dTr sG (some nv) hCanD, fun k z hk => ?_⟩, fun k => ?_⟩
              · rw [tf_get_set] at hk
                split_ifs at hk with hks
                · exact (Option.some.inj hk) ▸ hnv_nz
                · exact hNzD k z hk
              · rw [tf_get_set]
                by_cases hks : k = sG
                · subst hks; simp [hnv_eq]
                · simp [hks]
            · dsimp only
              rw [f_strictSet khReifyInt dTr sG none f_rInt]
              have hnv_z : nv = 0 := (tf_intEq nv 0).mp hnv0
              refine ⟨⟨tf_can_set dTr sG none hCanD, fun k z hk => ?_⟩, fun k => ?_⟩
              · rw [tf_get_set] at hk
                by_cases hks : k = sG
                · rw [if_pos hks] at hk; cases hk
                · rw [if_neg hks] at hk; exact hNzD k z hk
              · rw [tf_get_set]
                by_cases hks : k = sG
                · subst hks; simp [← hnv_eq, hnv_z]
                · simp [hks]
          let rAV1 := khVec256Set khReifyTrie rAV0 b1_m dTr'
          have hInv1 : InvRVec rAV1 := by
            intro b hb
            rw [f_v256_set khReifyTrie rAV0 b1_m dTr' h_rfTrie hb_lt b hb]
            split_ifs with hbb
            · exact hdTr'_props.1
            · exact hInv0 b hb
          obtain ⟨hInvOut, hQOut⟩ := ih rAV1 hInv1
          refine ⟨hInvOut, fun p hp sG0 => ?_⟩
          rw [hQOut p hp sG0]
          have hp_lt : p.1 < 256 := hB256 p hp
          rw [f_v256_set khReifyTrie rAV0 b1_m dTr' h_rfTrie hb_lt p.1 hp_lt]
          by_cases hpb : p.1 = b1_m
          · rw [if_pos hpb, hdTr'_props.2 sG0]
            by_cases hsg : sG0 = sG
            · have hTrue : sG1 ≠ 0 ∧ sG1 - 1 = sG0 ∧ b1_m = p.1 :=
                ⟨hsG1_nz, hsg.symm, hpb.symm⟩
              rw [if_pos hsg, if_pos hTrue]
              dsimp only [dTr]
              rw [hpb]
              push_cast
              ring
            · have hFalse : ¬(sG1 ≠ 0 ∧ sG1 - 1 = sG0 ∧ b1_m = p.1) :=
                fun ⟨_, h2', _⟩ => hsg h2'.symm
              rw [if_neg hsg, if_neg hFalse]
              dsimp only [dTr]
              rw [hpb]
              push_cast
              ring
          · have hFalse : ¬(sG1 ≠ 0 ∧ sG1 - 1 = sG0 ∧ b1_m = p.1) :=
              fun ⟨_, _, h3'⟩ => hpb h3'.symm
            rw [if_neg hpb, if_neg hFalse, zero_add]

  have h_scale2_rat : ∀ (effPos : Bool) (cn cd : ℕ),
      OkCoeff (effPos, cn, cd) →
      let mag2 := match Nat.beq cd 1 with | true => Nat.mul 2 cn | false => cn
      let s2 : ℤ := match effPos with | true => Int.ofNat mag2 | false => Int.neg (Int.ofNat mag2)
      ((s2 : ℚ) / 2) = khFracToRat (effPos, cn, cd) := by
    intro effPos cn cd hOk
    dsimp only [OkCoeff] at hOk
    rcases hOk with hcd | hcd <;> rw [hcd] <;> cases effPos
    · change ((-((2 * cn : ℕ) : ℤ) : ℤ) : ℚ) / 2 = -((cn : ℚ) / ((1 : ℕ) : ℚ))
      push_cast; ring
    · change (((2 * cn : ℕ) : ℤ) : ℚ) / 2 = (cn : ℚ) / ((1 : ℕ) : ℚ)
      push_cast; ring
    · change ((-((cn : ℕ) : ℤ) : ℤ) : ℚ) / 2 = -((cn : ℚ) / ((2 : ℕ) : ℚ))
      push_cast; ring
    · change (((cn : ℕ) : ℤ) : ℚ) / 2 = (cn : ℚ) / ((2 : ℕ) : ℚ)
      push_cast; ring

  have h_fast_edges : ∀ (tgtBList : List (ℕ × ℕ)) (abTrie : KhNatTrie ℕ)
      (ijKeyOf : ℕ → ℕ) (mw0 y z : ℕ) (posFn : Bool → Bool)
      (edges : List (ℕ × KhCobLinComb))
      (rAVInit : KhVec256 (KhNatTrie ℤ))
      (bCInit : KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))),
      (∀ p ∈ tgtBList, p.1 < 256) →
      y < nMs → z < nMs →
      InvRVec rAVInit →
      BCache2Inv bCInit →
      (∀ iIdx lc, (iIdx, lc) ∈ edges →
        Nat.land (Nat.shiftRight mw0 (Nat.shiftLeft iIdx 4)) 65535 < nMs ∧
        ∀ p ∈ lc, OkCoeff p.2) →
      let tgtBMask := khFoldlOpt khPingBigNat (fun m p => Nat.lor m (Nat.shiftLeft 1 p.1)) 0 tgtBList
      let rfPairB := khReifyPair khReifyVec16 khReifyTrie
      let res := khFoldlOpt rfPairB
        (fun st e =>
          match st, e with
          | (rAccV, bC), (iIdx, lc) =>
              let srcBW := (khTrieGetFast abTrie (ijKeyOf iIdx)).getD 0
              match Nat.beq srcBW 0 with
              | true => st
              | false =>
                  let mid0 := Nat.land (Nat.shiftRight mw0 (Nat.shiftLeft iIdx 4)) 65535
                  khFoldlOpt rfPairB
                    (fun st2 mc =>
                      match st2, mc with
                      | (rAV2, bC2), (m, (pos, cn, cd)) =>
                          let effPos := posFn pos
                          let mag2 := match Nat.beq cd 1 with | true => Nat.mul 2 cn | false => cn
                          let s2 : ℤ := match effPos with | true => Int.ofNat mag2 | false => Int.neg (Int.ofNat mag2)
                          let bk1 := Nat.lor (Nat.shiftLeft mid0 16) (Nat.lor (Nat.shiftLeft y 8) z)
                          match (match khTrieGet2Fast bC2 bk1 m with
                                 | some ts => (ts, bC2)
                                 | none =>
                                     let ts := khClosedPairBlockFast TL.frontier (khVec256Get mVec mid0) m (khVec256Get mVec y) (khVec256Get mVec z)
                                     let rfTs := khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat))
                                     (ts, khStrictSet2 rfTs bC2 bk1 m (some ts))) with
                          | (ts, bC3) =>
                              let rAV3 := khFoldlOpt khReifyVec16 (fun rAV tr =>
                                match tr with
                                | (b0, b1_m, wt) =>
                                    let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft b0 4)) 65535
                                    match !Nat.beq sG1 0 && Nat.beq (Nat.land (Nat.shiftRight tgtBMask b1_m) 1) 1 with
                                    | false => rAV
                                    | true =>
                                        let sG := Nat.sub sG1 1
                                        let dTr := khVec256Get rAV b1_m
                                        let nv := Int.add ((khTrieGetFast dTr sG).getD 0) (Int.mul s2 (Int.ofNat wt))
                                        let dTr' :=
                                          match khIntEq nv 0 with
                                          | true => khStrictSet khReifyInt dTr sG none
                                          | false => khStrictSet khReifyInt dTr sG (some nv)
                                        khVec256Set khReifyTrie rAV b1_m dTr') rAV2 ts
                              (rAV3, bC3))
                    (rAccV, bC) lc)
        (rAVInit, bCInit) edges
      InvRVec res.1 ∧ BCache2Inv res.2 ∧
      ∀ p ∈ tgtBList, ∀ sG0 : ℕ,
        (((khTrieGet (khVec256Get res.1 p.1) sG0).getD 0 : ℚ) / 2) =
          (((khTrieGet (khVec256Get rAVInit p.1) sG0).getD 0 : ℚ) / 2) +
            (edges.map (fun e =>
              let srcBW := (khTrieGet abTrie (ijKeyOf e.1)).getD 0
              if srcBW = 0 then 0
              else
                let mid0 := Nat.land (Nat.shiftRight mw0 (Nat.shiftLeft e.1 4)) 65535
                (e.2.map (fun mc =>
                  let ts := khClosedPairBlock P.frontier (getM mid0) mc.1 (getM y) (getM z)
                  (ts.map (fun tr =>
                    let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft tr.1 4)) 65535
                    if sG1 ≠ 0 ∧ sG1 - 1 = sG0 ∧ tr.2.1 = p.1 then
                      khFracToRat (posFn mc.2.1, mc.2.2.1, mc.2.2.2) * (tr.2.2 : ℚ)
                    else 0)).sum)).sum)).sum := by
    intro tgtBList abTrie ijKeyOf mw0 y z posFn edges rAVInit bCInit hB256 hy hz hInvInit hBCInit hEdgesOk
    let tgtBMask := khFoldlOpt khPingBigNat (fun m p => Nat.lor m (Nat.shiftLeft 1 p.1)) 0 tgtBList
    let rfPairB := khReifyPair (@khReifyVec16 (KhVec16 (KhNatTrie ℤ))) (@khReifyTrie (KhNatTrie (List (ℕ × ℕ × ℕ))))
    change InvRVec (khFoldlOpt rfPairB _ (rAVInit, bCInit) edges).1 ∧ _
    rw [f_foldl rfPairB h_rfPairB]
    have h_lc_inner : ∀ (srcBW mid0 : ℕ) (lc : KhCobLinComb)
        (rAV0 : KhVec256 (KhNatTrie ℤ)) (bC0 : KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))),
        mid0 < nMs →
        InvRVec rAV0 → BCache2Inv bC0 →
        (∀ mc ∈ lc, OkCoeff mc.2) →
        let resLc := khFoldlOpt rfPairB
          (fun st2 mc =>
            match st2, mc with
            | (rAV2, bC2), (m, (pos, cn, cd)) =>
                let effPos := posFn pos
                let mag2 := match Nat.beq cd 1 with | true => Nat.mul 2 cn | false => cn
                let s2 : ℤ := match effPos with | true => Int.ofNat mag2 | false => Int.neg (Int.ofNat mag2)
                let bk1 := Nat.lor (Nat.shiftLeft mid0 16) (Nat.lor (Nat.shiftLeft y 8) z)
                match (match khTrieGet2Fast bC2 bk1 m with
                       | some ts => (ts, bC2)
                       | none =>
                           let ts := khClosedPairBlockFast TL.frontier (khVec256Get mVec mid0) m (khVec256Get mVec y) (khVec256Get mVec z)
                           let rfTs := khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat))
                           (ts, khStrictSet2 rfTs bC2 bk1 m (some ts))) with
                | (ts, bC3) =>
                    let rAV3 := khFoldlOpt khReifyVec16 (fun rAV tr =>
                      match tr with
                      | (b0, b1_m, wt) =>
                          let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft b0 4)) 65535
                          match !Nat.beq sG1 0 && Nat.beq (Nat.land (Nat.shiftRight tgtBMask b1_m) 1) 1 with
                          | false => rAV
                          | true =>
                              let sG := Nat.sub sG1 1
                              let dTr := khVec256Get rAV b1_m
                              let nv := Int.add ((khTrieGetFast dTr sG).getD 0) (Int.mul s2 (Int.ofNat wt))
                              let dTr' :=
                                match khIntEq nv 0 with
                                | true => khStrictSet khReifyInt dTr sG none
                                | false => khStrictSet khReifyInt dTr sG (some nv)
                              khVec256Set khReifyTrie rAV b1_m dTr') rAV2 ts
                    (rAV3, bC3))
          (rAV0, bC0) lc
        InvRVec resLc.1 ∧ BCache2Inv resLc.2 ∧
        ∀ p ∈ tgtBList, ∀ sG0 : ℕ,
          (((khTrieGet (khVec256Get resLc.1 p.1) sG0).getD 0 : ℚ) / 2) =
            (((khTrieGet (khVec256Get rAV0 p.1) sG0).getD 0 : ℚ) / 2) +
              (lc.map (fun mc =>
                let ts := khClosedPairBlock P.frontier (getM mid0) mc.1 (getM y) (getM z)
                (ts.map (fun tr =>
                  let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft tr.1 4)) 65535
                  if sG1 ≠ 0 ∧ sG1 - 1 = sG0 ∧ tr.2.1 = p.1 then
                    khFracToRat (posFn mc.2.1, mc.2.2.1, mc.2.2.2) * (tr.2.2 : ℚ)
                  else 0)).sum)).sum := by
      intro srcBW mid0 lc
      induction lc with
      | nil =>
          intro rAV0 bC0 _ hI hB _
          change InvRVec (khFoldlOpt rfPairB _ (rAV0, bC0) []).1 ∧ _
          rw [f_foldl rfPairB h_rfPairB]
          exact ⟨hI, hB, fun _ _ _ => by simp⟩
      | cons mc rest ih =>
          rcases mc with ⟨m, pos, cn, cd⟩
          intro rAV0 bC0 hmid hI hB hOkLc
          change InvRVec (khFoldlOpt rfPairB _ (rAV0, bC0) ((m, (pos, cn, cd)) :: rest)).1 ∧ _
          rw [f_foldl rfPairB h_rfPairB]
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          obtain ⟨hTsEq, hBC3⟩ := h_bCache2_step bC0 mid0 y z m hB hmid hy hz
          let bC3 := (match khTrieGet2Fast bC0 (Nat.lor (Nat.shiftLeft mid0 16) (Nat.lor (Nat.shiftLeft y 8) z)) m with
            | some ts => (ts, bC0)
            | none =>
                let ts := khClosedPairBlockFast TL.frontier (khVec256Get mVec mid0) m (khVec256Get mVec y) (khVec256Get mVec z)
                let rfTs := khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat))
                (ts, khStrictSet2 rfTs bC0 (Nat.lor (Nat.shiftLeft mid0 16) (Nat.lor (Nat.shiftLeft y 8) z)) m (some ts))).2
          have hStepEta : (match khTrieGet2Fast bC0 (Nat.lor (Nat.shiftLeft mid0 16) (Nat.lor (Nat.shiftLeft y 8) z)) m with
            | some ts => (ts, bC0)
            | none =>
                let ts := khClosedPairBlockFast TL.frontier (khVec256Get mVec mid0) m (khVec256Get mVec y) (khVec256Get mVec z)
                let rfTs := khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat))
                (ts, khStrictSet2 rfTs bC0 (Nat.lor (Nat.shiftLeft mid0 16) (Nat.lor (Nat.shiftLeft y 8) z)) m (some ts))) =
              (khClosedPairBlock P.frontier (getM mid0) m (getM y) (getM z), bC3) :=
            Prod.ext hTsEq rfl
          rw [hStepEta]
          dsimp only
          have hOkHead : OkCoeff (posFn pos, cn, cd) := hOkLc (m, (pos, cn, cd)) List.mem_cons_self
          have hRatS2 := h_scale2_rat (posFn pos) cn cd hOkHead
          obtain ⟨hI1, hQ1⟩ := h_fast_ts tgtBList srcBW _
            (khClosedPairBlock P.frontier (getM mid0) m (getM y) (getM z)) rAV0 hB256 hI
          have ih_res := ih _ bC3 hmid hI1 hBC3 (fun u hu => hOkLc u (List.mem_cons_of_mem _ hu))
          change InvRVec (khFoldlOpt rfPairB _ _ rest).1 ∧ _ at ih_res
          rw [f_foldl rfPairB h_rfPairB] at ih_res
          obtain ⟨hI2, hB2, hQ2⟩ := ih_res
          refine ⟨hI2, hB2, fun p hp sG0 => ?_⟩
          rw [hQ2 p hp sG0, hQ1 p hp sG0, add_assoc]
          apply congr_arg (HAdd.hAdd _)
          apply congr_arg (fun x => x + _)
          apply congr_arg List.sum
          apply List.map_congr_left
          intro tr0 _
          dsimp only at hRatS2
          rw [hRatS2]

    induction edges generalizing rAVInit bCInit with
    | nil =>
        exact ⟨hInvInit, hBCInit, fun _ _ _ => by simp⟩
    | cons edge rest ih =>
        rcases edge with ⟨iIdx, lc⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have ⟨hMidLt, hLcOk⟩ := hEdgesOk iIdx lc List.mem_cons_self
        have hRestOk : ∀ i' lc', (i', lc') ∈ rest →
            Nat.land (Nat.shiftRight mw0 (Nat.shiftLeft i' 4)) 65535 < nMs ∧ ∀ p ∈ lc', OkCoeff p.2 :=
          fun i' lc' hm => hEdgesOk i' lc' (List.mem_cons_of_mem _ hm)
        rw [f_getFast]
        let srcBW := (khTrieGet abTrie (ijKeyOf iIdx)).getD 0
        cases hbw0 : Nat.beq srcBW 0
        · dsimp only
          have hbw_nz : srcBW ≠ 0 := (h_beq_false srcBW 0).mp hbw0
          obtain ⟨hI1, hB1, hQ1⟩ := h_lc_inner srcBW _ lc rAVInit bCInit hMidLt hInvInit hBCInit hLcOk
          obtain ⟨hI2, hB2, hQ2⟩ := ih _ _ hI1 hB1 hRestOk
          refine ⟨hI2, hB2, fun p hp sG0 => ?_⟩
          rw [hQ2 p hp sG0, hQ1 p hp sG0, if_neg hbw_nz, add_assoc]
        · dsimp only
          have hbw_z : srcBW = 0 := (h_beq_iff srcBW 0).mp hbw0
          obtain ⟨hI2, hB2, hQ2⟩ := ih rAVInit bCInit hInvInit hBCInit hRestOk
          refine ⟨hI2, hB2, fun p hp sG0 => ?_⟩
          rw [hQ2 p hp sG0, if_pos hbw_z, zero_add]

  
  
  
  have h_store_rows : ∀ (rAccV2 : KhVec256 (KhNatTrie ℤ)) (bList : List (ℕ × ℕ))
      (oVec oVec' : KhVec65536 (List (ℕ × KhFrac))),
      (bList.map Prod.snd).Nodup →
      (∀ p ∈ bList, p.2 < 65536) →
      khPairStoreTgtRows rAccV2 bList oVec = some oVec' →
      (∀ b1_m r, (b1_m, r) ∈ bList →
        khVec65536Get oVec' r =
          if khTrieIsNil (khVec256Get rAccV2 b1_m) then khVec65536Get oVec r
          else (khTrieToList (khVec256Get rAccV2 b1_m)).map (fun kv => (kv.1, khHalfIntToFrac kv.2))) ∧
      (∀ r < 65536, r ∉ bList.map Prod.snd → khVec65536Get oVec' r = khVec65536Get oVec r) := by
    intro rAccV2 bList
    induction bList with
    | nil =>
        intro oVec oVec' _ _ h
        unfold khPairStoreTgtRows at h
        rw [← Option.some.inj h]
        exact ⟨(fun _ _ hm => nomatch hm), fun _ _ _ => rfl⟩
    | cons bp bRest ih =>
        rcases bp with ⟨b1_0, tG0⟩
        intro oVec oVec' hNd hLt h
        simp only [List.map_cons, List.nodup_cons] at hNd
        rcases hNd with ⟨htG0_not, hNdRest⟩
        have htG0_lt : tG0 < 65536 := hLt (b1_0, tG0) List.mem_cons_self
        have hLtRest : ∀ p ∈ bRest, p.2 < 65536 :=
          fun p hp => hLt p (List.mem_cons_of_mem _ hp)
        unfold khPairStoreTgtRows at h
        dsimp only at h
        cases hNil : khTrieIsNil (khVec256Get rAccV2 b1_0)
        · rw [hNil] at h
          have hMapEq : (khTrieToList (khVec256Get rAccV2 b1_0)).map (fun (kv : ℕ × ℤ) =>
              match kv with
              | (sG, z2) =>
                  let pos := khIntNonneg z2
                  let mag := z2.natAbs
                  let kf : KhFrac :=
                    match Nat.beq (Nat.land mag 1) 0 with
                    | true => (pos, Nat.shiftRight mag 1, 1)
                    | false => (pos, mag, 2)
                  (sG, kf)) =
              (khTrieToList (khVec256Get rAccV2 b1_0)).map (fun kv => (kv.1, khHalfIntToFrac kv.2)) :=
            List.map_congr_left (fun ⟨_, _⟩ _ => rfl)
          have h' : (match khVec65536SetOpt (khReifyList (khReifyPair khReifyNat khReifyFrac))
              oVec tG0 ((khTrieToList (khVec256Get rAccV2 b1_0)).map (fun kv => (kv.1, khHalfIntToFrac kv.2))) with
            | some oVec' => khPairStoreTgtRows rAccV2 bRest oVec'
            | none => none) = some oVec' := by
            rw [← hMapEq]
            exact h
          rcases hset : khVec65536SetOpt (khReifyList (khReifyPair khReifyNat khReifyFrac))
            oVec tG0 ((khTrieToList (khVec256Get rAccV2 b1_0)).map (fun kv => (kv.1, khHalfIntToFrac kv.2))) with _ | oVecMid
          · rw [hset] at h'; cases h'
          · rw [hset] at h'
            obtain ⟨ih_in, ih_out⟩ := ih oVecMid oVec' hNdRest hLtRest h'
            have hMidGet := f_v65536_setOpt _ oVec oVecMid tG0 _ h_rfRow htG0_lt hset
            refine ⟨?_, ?_⟩
            · intro b1_m r hmr
              rcases List.mem_cons.mp hmr with heq | hm_rest
              · obtain ⟨hbEq, hrEq⟩ := Prod.mk.inj heq
                have hNilF : ¬(khTrieIsNil (khVec256Get rAccV2 b1_0) = true) := by rw [hNil]; decide
                rw [hbEq, hrEq, if_neg hNilF,
                    ih_out tG0 htG0_lt htG0_not, hMidGet tG0 htG0_lt, if_pos rfl]
              · have hr_lt : r < 65536 := hLtRest (b1_m, r) hm_rest
                have hr_ne : r ≠ tG0 := fun he => htG0_not (he ▸ List.mem_map.mpr ⟨(b1_m, r), hm_rest, rfl⟩)
                rw [ih_in b1_m r hm_rest]
                split_ifs
                · rw [hMidGet r hr_lt, if_neg hr_ne]
                · rfl
            · intro r hr hnot
              have hr_ne : r ≠ tG0 := fun he => hnot (List.mem_cons.mpr (Or.inl he))
              have hnot_rest : r ∉ bRest.map Prod.snd := fun hm => hnot (List.mem_cons.mpr (Or.inr hm))
              rw [ih_out r hr hnot_rest, hMidGet r hr, if_neg hr_ne]
        · rw [hNil] at h
          obtain ⟨ih_in, ih_out⟩ := ih oVec oVec' hNdRest hLtRest h
          refine ⟨?_, ?_⟩
          · intro b1_m r hmr
            rcases List.mem_cons.mp hmr with heq | hm_rest
            · obtain ⟨hbEq, hrEq⟩ := Prod.mk.inj heq
              rw [hbEq, hrEq, if_pos hNil, ih_out tG0 htG0_lt htG0_not]
            · exact ih_in b1_m r hm_rest
          · intro r hr hnot
            exact ih_out r hr (fun hm => hnot (List.mem_cons.mpr (Or.inr hm)))

  have h_eval_for_isOut : ∀ (isOut : Bool),
      let E := khClosedPairThreeTerm TL hL_lo hL_hi TR qTarget hMid
      let tr := match isOut with | false => E.dInByTgt | true => E.dOutByTgt
      let nDst := if isOut then n2 else n1
      let nQuads := if isOut then nQ2 else nQ1
      let quadVec := if isOut then quadVec2 else quadVec1
      let gidToQ := if isOut then gidToQ2 else gidToQ1
      ∀ (reqRows : List ℕ), (∀ r ∈ reqRows, r < nDst) →
        khPairEvalBatch TL hL_lo hL_hi TR qTarget hMid mVec midLMap midRMap pairBW
          isOut nDst nQuads quadVec gidToQ reqRows =
          reqRows.map (fun r => (khTrieGet tr r).getD []) := by
    intro isOut
    dsimp only
    let E := khClosedPairThreeTerm TL hL_lo hL_hi TR qTarget hMid
    let tr := match isOut with | false => E.dInByTgt | true => E.dOutByTgt
    let tgtSlot : ℕ := if isOut then 2 else 1
    let hSrc : ℤ := if isOut then hMid else hMid - 1
    let hTarget : ℤ := if isOut then hMid + 1 else hMid
    let nDst : ℕ := if isOut then n2 else n1
    let nQuads : ℕ := if isOut then nQ2 else nQ1
    let quadVec := if isOut then quadVec2 else quadVec1
    let gidToQ := if isOut then gidToQ2 else gidToQ1
    have hNDstLe : nDst ≤ 65534 := by cases isOut; exact hp_n1_le; exact hp_n2_le
    have hNQuadsLe : nQuads ≤ 65535 := by cases isOut; exact hp_nQ1_le; exact hp_nQ2_le
    have hZeroIff : nQuads = 0 ↔ nDst = 0 := by
      cases isOut
      · dsimp only [nQuads, nDst, Bool.false_eq_true, ↓reduceIte]
        rw [hp_n1]; exact hp_nQ1_zero
      · dsimp only [nQuads, nDst, ↓reduceIte]
        rw [hp_n2]; exact hp_nQ2_zero
    have hSlot : KhTargetSlotSpec P degsL degsR tgtSlot hTarget nDst nQuads quadVec gidToQ := by
      cases isOut; exact hp_slot1; exact hp_slot2
    obtain ⟨hUnownedSpec, hOwnedSpec⟩ := h_threeTerm_spec isOut

    intro reqRows hReqLt
    unfold khPairEvalBatch
    cases hEmp : reqRows.isEmpty || Nat.beq nQuads 0
    · dsimp only
      let qMask := khFoldlOpt khPingBigNat (fun m r =>
        match Nat.ble (Nat.add r 1) nDst with
        | false => m
        | true =>
            let q1 := khVec65536Get gidToQ r
            match Nat.beq q1 0 with
            | true => m
            | false => Nat.lor m (Nat.shiftLeft 1 (Nat.sub q1 1))) 0 reqRows
      have h_qMask : ∀ j : ℕ,
          qMask.testBit j = decide (∃ r ∈ reqRows, khVec65536Get gidToQ r - 1 = j) := by
        intro j
        dsimp only [qMask]
        rw [f_foldl khPingBigNat f_pingNat]
        have h_aux : ∀ (rs : List ℕ) (init : ℕ),
            (∀ r ∈ rs, r < nDst) →
            (rs.foldl (fun m r =>
              match Nat.ble (Nat.add r 1) nDst with
              | false => m
              | true =>
                  let q1 := khVec65536Get gidToQ r
                  match Nat.beq q1 0 with
                  | true => m
                  | false => Nat.lor m (Nat.shiftLeft 1 (Nat.sub q1 1))) init).testBit j =
            (init.testBit j || decide (∃ r ∈ rs, khVec65536Get gidToQ r - 1 = j)) := by
          intro rs
          induction rs with
          | nil => intro init _; simp
          | cons r rest ih =>
              intro init hrs
              have hr_lt : r < nDst := hrs r List.mem_cons_self
              have hr_ble : Nat.ble (Nat.add r 1) nDst = true := (h_ble_iff (r + 1) nDst).mpr (by omega)
              have ⟨hq_ge1, _⟩ := hSlot.1 r hr_lt
              have hq_nz : Nat.beq (khVec65536Get gidToQ r) 0 = false :=
                (h_beq_false _ 0).mpr (by omega)
              simp only [List.foldl_cons, hr_ble, hq_nz]
              rw [ih _ (fun r' hr' => hrs r' (List.mem_cons_of_mem r hr')), h_tb_lor, h_tb_shl1]
              change (init.testBit j || decide (j = khVec65536Get gidToQ r - 1) || _) = _
              by_cases hjr : j = khVec65536Get gidToQ r - 1
              · have hex : ∃ x ∈ r :: rest, khVec65536Get gidToQ x - 1 = j :=
                  ⟨r, List.mem_cons_self, hjr.symm⟩
                rw [decide_eq_true hjr, decide_eq_true hex]
                cases init.testBit j <;> rfl
              · rw [decide_eq_false hjr, Bool.or_false]
                have hiff : (∃ x ∈ r :: rest, khVec65536Get gidToQ x - 1 = j) ↔
                    (∃ x ∈ rest, khVec65536Get gidToQ x - 1 = j) := by
                  constructor
                  · rintro ⟨x, hx, hxj⟩
                    rcases List.mem_cons.mp hx with rfl | hxr
                    · exact absurd hxj.symm hjr
                    · exact ⟨x, hxr, hxj⟩
                  · rintro ⟨x, hxr, hxj⟩
                    exact ⟨x, List.mem_cons_of_mem r hxr, hxj⟩
                by_cases hex : ∃ x ∈ rest, khVec65536Get gidToQ x - 1 = j
                · rw [decide_eq_true hex, decide_eq_true (hiff.mpr hex)]
                · rw [decide_eq_false hex, decide_eq_false (fun h => hex (hiff.mp h))]
        rw [h_aux reqRows 0 hReqLt, Nat.zero_testBit, Bool.false_or]

      have h_qMask_hi : ∀ j ≥ nQuads, qMask.testBit j = false := by
        intro j hj
        rw [h_qMask j]
        apply decide_eq_false
        rintro ⟨r, hr, rfl⟩
        have ⟨hq1, hq2⟩ := hSlot.1 r (hReqLt r hr)
        omega

      
      have h_single_quad : ∀ (qId : ℕ) (hqId : qId < nQuads)
          (inLC inRC : KhNatTrie (Option (KhVec4096 (List (ℕ × KhCobLinComb)))))
          (bC : KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ))))
          (edgesL : List (ℕ × KhCobLinComb))
          (inLC1 : KhNatTrie (Option (KhVec4096 (List (ℕ × KhCobLinComb)))))
          (edgesR : List (ℕ × KhCobLinComb))
          (inRC1 : KhNatTrie (Option (KhVec4096 (List (ℕ × KhCobLinComb))))),
          let qInfo := khVec65536Get quadVec qId
          let a1 := qInfo.1
          let jL := qInfo.2.1
          let b1 := qInfo.2.2.1
          let jR := qInfo.2.2.2.1
          let tgtBList := qInfo.2.2.2.2
          let a1Enc := khEncodeInt a1
          let b1Enc := khEncodeInt b1
          let midL1 := Nat.land (Nat.shiftRight (((khTrieGetFast midLMap a1Enc).getD (0, 0)).2) (Nat.shiftLeft jL 4)) 65535
          let midR1 := Nat.land (Nat.shiftRight (((khTrieGetFast midRMap b1Enc).getD (0, 0)).2) (Nat.shiftLeft jR 4)) 65535
          let a0 := Int.sub a1 1
          let a0Enc := khEncodeInt a0
          let ab0Key := Nat.lor (Nat.shiftLeft a0Enc 10) b1Enc
          let ab0Trie := (khTrieGetFast pairBW ab0Key).getD .empty
          let mwL0 := ((khTrieGetFast midLMap a0Enc).getD (0, 0)).2
          let tgtBMask := khFoldlOpt khPingBigNat (fun m p => Nat.lor m (Nat.shiftLeft 1 p.1)) 0 tgtBList
          let b0Deg := Int.sub b1 1
          let b0Enc := khEncodeInt b0Deg
          let abRKey := Nat.lor (Nat.shiftLeft a1Enc 10) b0Enc
          let abRTrie := (khTrieGetFast pairBW abRKey).getD .empty
          let mwR0 := ((khTrieGetFast midRMap b0Enc).getD (0, 0)).2
          let rfPairB := khReifyPair khReifyVec16 khReifyTrie
          InCacheInv TL midLMap inLC →
          InCacheInv TR midRMap inRC →
          BCache2Inv bC →
          (match khIntLe hL_lo a0 && khIntLe (Int.add a0 1) hL_hi with
           | false => some ([], inLC)
           | true =>
               match khTrieGetFast inLC a1Enc with
               | some (some v) => some (khVec4096Get v jL, inLC)
               | some none => none
               | none =>
                   let nTgtL := ((khTrieGetFast midLMap a1Enc).getD (0, 0)).1
                   match khBuildInDegVec nTgtL (khGetDiff TL a0) with
                   | none => none
                   | some v =>
                       match khStrictSetForceOpt (khReifyOpt khReifyVec16) inLC a1Enc (some (some v)) with
                       | some inLC' => some (khVec4096Get v jL, inLC')
                       | none => none) = some (edgesL, inLC1) →
          (match (khTrieGetFast midRMap b0Enc).isSome with
           | false => some ([], inRC)
           | true =>
               match khTrieGetFast inRC b1Enc with
               | some (some v) => some (khVec4096Get v jR, inRC)
               | some none => none
               | none =>
                   let nTgtR := ((khTrieGetFast midRMap b1Enc).getD (0, 0)).1
                   match khBuildInDegVec nTgtR (khGetDiff TR b0Deg) with
                   | none => none
                   | some v =>
                       match khStrictSetForceOpt (khReifyOpt khReifyVec16) inRC b1Enc (some (some v)) with
                       | some inRC' => some (khVec4096Get v jR, inRC')
                       | none => none) = some (edgesR, inRC1) →
          let resL := khFoldlOpt rfPairB
            (fun st eL =>
              match st, eL with
              | (rAccV, bC0), (iL, lc) =>
                  let srcBW := (khTrieGetFast ab0Trie (Nat.lor (Nat.shiftLeft iL 12) jR)).getD 0
                  match Nat.beq srcBW 0 with
                  | true => st
                  | false =>
                      let midL0 := Nat.land (Nat.shiftRight mwL0 (Nat.shiftLeft iL 4)) 65535
                      khFoldlOpt rfPairB
                        (fun st2 mc =>
                          match st2, mc with
                          | (rAV2, bC2), (mL, (pos, cn, cd)) =>
                              let mag2 := match Nat.beq cd 1 with | true => Nat.mul 2 cn | false => cn
                              let s2 : ℤ := match pos with | true => Int.ofNat mag2 | false => Int.neg (Int.ofNat mag2)
                              let bk1 := Nat.lor (Nat.shiftLeft midL0 16) (Nat.lor (Nat.shiftLeft midL1 8) midR1)
                              match (match khTrieGet2Fast bC2 bk1 mL with
                                     | some ts => (ts, bC2)
                                     | none =>
                                         let ts := khClosedPairBlockFast TL.frontier (khVec256Get mVec midL0) mL (khVec256Get mVec midL1) (khVec256Get mVec midR1)
                                         let rfTs := khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat))
                                         (ts, khStrictSet2 rfTs bC2 bk1 mL (some ts))) with
                              | (ts, bC3) =>
                                  let rAV3 := khFoldlOpt khReifyVec16 (fun rAV tr0 =>
                                    match tr0 with
                                    | (b0, b1_m, wt) =>
                                        let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft b0 4)) 65535
                                        match !Nat.beq sG1 0 && Nat.beq (Nat.land (Nat.shiftRight tgtBMask b1_m) 1) 1 with
                                        | false => rAV
                                        | true =>
                                            let sG := Nat.sub sG1 1
                                            let dTr := khVec256Get rAV b1_m
                                            let nv := Int.add ((khTrieGetFast dTr sG).getD 0) (Int.mul s2 (Int.ofNat wt))
                                            let dTr' :=
                                              match khIntEq nv 0 with
                                              | true => khStrictSet khReifyInt dTr sG none
                                              | false => khStrictSet khReifyInt dTr sG (some nv)
                                            khVec256Set khReifyTrie rAV b1_m dTr') rAV2 ts
                                  (rAV3, bC3))
                        (rAccV, bC0) lc)
            (khVec256Const .empty, bC) edgesL
          let resR := khFoldlOpt rfPairB
            (fun st eR =>
              match st, eR with
              | (rAccV, bC0), (iR, lc) =>
                  let srcBW := (khTrieGetFast abRTrie (Nat.lor (Nat.shiftLeft jL 12) iR)).getD 0
                  match Nat.beq srcBW 0 with
                  | true => st
                  | false =>
                      let midR0 := Nat.land (Nat.shiftRight mwR0 (Nat.shiftLeft iR 4)) 65535
                      khFoldlOpt rfPairB
                        (fun st2 mc =>
                          match st2, mc with
                          | (rAV2, bC2), (mR, (pos, cn, cd)) =>
                              let effPos := khBoolEq (khIntEven a1) pos
                              let mag2 := match Nat.beq cd 1 with | true => Nat.mul 2 cn | false => cn
                              let s2 : ℤ := match effPos with | true => Int.ofNat mag2 | false => Int.neg (Int.ofNat mag2)
                              let bk1 := Nat.lor (Nat.shiftLeft midR0 16) (Nat.lor (Nat.shiftLeft midR1 8) midL1)
                              match (match khTrieGet2Fast bC2 bk1 mR with
                                     | some ts => (ts, bC2)
                                     | none =>
                                         let ts := khClosedPairBlockFast TL.frontier (khVec256Get mVec midR0) mR (khVec256Get mVec midR1) (khVec256Get mVec midL1)
                                         let rfTs := khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat))
                                         (ts, khStrictSet2 rfTs bC2 bk1 mR (some ts))) with
                              | (ts, bC3) =>
                                  let rAV3 := khFoldlOpt khReifyVec16 (fun rAV tr0 =>
                                    match tr0 with
                                    | (b0, b1_m, wt) =>
                                        let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft b0 4)) 65535
                                        match !Nat.beq sG1 0 && Nat.beq (Nat.land (Nat.shiftRight tgtBMask b1_m) 1) 1 with
                                        | false => rAV
                                        | true =>
                                            let sG := Nat.sub sG1 1
                                            let dTr := khVec256Get rAV b1_m
                                            let nv := Int.add ((khTrieGetFast dTr sG).getD 0) (Int.mul s2 (Int.ofNat wt))
                                            let dTr' :=
                                              match khIntEq nv 0 with
                                              | true => khStrictSet khReifyInt dTr sG none
                                              | false => khStrictSet khReifyInt dTr sG (some nv)
                                            khVec256Set khReifyTrie rAV b1_m dTr') rAV2 ts
                                  (rAV3, bC3))
                        (rAccV, bC0) lc)
            (resL.1, resL.2) edgesR
          ∃ (rAccV2 : KhVec256 (KhNatTrie ℤ)) (bC2 : KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ)))),
            resR = (rAccV2, bC2) ∧
            InCacheInv TL midLMap inLC1 ∧
            InCacheInv TR midRMap inRC1 ∧
            BCache2Inv bC2 ∧
            ∀ p ∈ tgtBList,
              let dTr := khVec256Get rAccV2 p.1
              (khTrieIsNil dTr = true → (khTrieGet tr p.2).getD [] = []) ∧
              (khTrieIsNil dTr = false →
                (khTrieToList dTr).map (fun kv => (kv.1, khHalfIntToFrac kv.2)) = (khTrieGet tr p.2).getD []) := by
        intro qId hqId inLC inRC bC edgesL inLC1 edgesR inRC1
        dsimp only
        intro hInLC hInRC hBC hStepL hStepR
        let qInfo := khVec65536Get quadVec qId
        let a1 := qInfo.1
        let jL := qInfo.2.1
        let b1 := qInfo.2.2.1
        let jR := qInfo.2.2.2.1
        let tgtBList := qInfo.2.2.2.2
        obtain ⟨hSumTgt, ha1EncLe, hb1EncLe, ⟨dL1, hdL1_in, hdL1_h, hjL_lt⟩,
          ⟨dR1, hdR1_in, hdR1_h, hjR_lt⟩, _, _, hBProps, _⟩ := hSlot.2.1 qId hqId
        have hSumAB : a1 + b1 = hTarget := hSumTgt
        have hdL1_h' : dL1.h = a1 := hdL1_h
        have hdR1_h' : dR1.h = b1 := hdR1_h
        obtain ⟨mwL1, hGetMidL1, hdL1_le, hjL_mid⟩ := (hp_midL a1).2 dL1 hdL1_in hdL1_h
        obtain ⟨mwR1, hGetMidR1, hdR1_le, hjR_mid⟩ := (hp_midR b1).2 dR1 hdR1_in hdR1_h
        have hjL_4096 : jL < 4096 := lt_of_lt_of_le hjL_lt hdL1_le
        have hjR_4096 : jR < 4096 := lt_of_lt_of_le hjR_lt hdR1_le
        have hnTgtL_le : ((khTrieGet midLMap (khEncodeInt a1)).getD (0, 0)).1 ≤ 4096 := by
          rw [hGetMidL1]; exact hdL1_le
        have hjL_tgt : jL < ((khTrieGet midLMap (khEncodeInt a1)).getD (0, 0)).1 := by
          rw [hGetMidL1]; exact hjL_lt
        have hnTgtR_le : ((khTrieGet midRMap (khEncodeInt b1)).getD (0, 0)).1 ≤ 4096 := by
          rw [hGetMidR1]; exact hdR1_le
        have hjR_tgt : jR < ((khTrieGet midRMap (khEncodeInt b1)).getD (0, 0)).1 := by
          rw [hGetMidR1]; exact hjR_lt
        have hmidL1_eq : Nat.land (Nat.shiftRight (((khTrieGetFast midLMap (khEncodeInt a1)).getD (0, 0)).2) (Nat.shiftLeft jL 4)) 65535 =
            (khTrieGet2 P.midLTrie (khEncodeInt a1) jL).getD 0 := by
          rw [f_getFast, hGetMidL1]; exact (hjL_mid jL hjL_lt).1
        have hmidL1_lt : Nat.land (Nat.shiftRight (((khTrieGetFast midLMap (khEncodeInt a1)).getD (0, 0)).2) (Nat.shiftLeft jL 4)) 65535 < nMs := by
          rw [hmidL1_eq]; exact (hjL_mid jL hjL_lt).2
        have hmidR1_eq : Nat.land (Nat.shiftRight (((khTrieGetFast midRMap (khEncodeInt b1)).getD (0, 0)).2) (Nat.shiftLeft jR 4)) 65535 =
            (khTrieGet2 P.midRTrie (khEncodeInt b1) jR).getD 0 := by
          rw [f_getFast, hGetMidR1]; exact (hjR_mid jR hjR_lt).1
        have hmidR1_lt : Nat.land (Nat.shiftRight (((khTrieGetFast midRMap (khEncodeInt b1)).getD (0, 0)).2) (Nat.shiftLeft jR 4)) 65535 < nMs := by
          rw [hmidR1_eq]; exact (hjR_mid jR hjR_lt).2

        obtain ⟨hInLC1, hEdgesLEq, hOkL⟩ := h_inCache_step
          (khIntLe hL_lo (Int.sub a1 1) && khIntLe (Int.add (Int.sub a1 1) 1) hL_hi)
          TL midLMap a1 jL inLC inLC1 edgesL hInLC hnTgtL_le hjL_tgt hStepL
        obtain ⟨hInRC1, hEdgesREq, hOkR⟩ := h_inCache_step
          ((khTrieGetFast midRMap (khEncodeInt (Int.sub b1 1))).isSome)
          TR midRMap b1 jR inRC inRC1 edgesR hInRC hnTgtR_le hjR_tgt hStepR

        have hActLIff : (khIntLe hL_lo (Int.sub a1 1) && khIntLe (Int.add (Int.sub a1 1) 1) hL_hi) = true ↔
            (hL_lo ≤ a1 - 1 ∧ (a1 - 1) + 1 ≤ hL_hi) := by
          rw [Bool.and_eq_true, tf_intLe, tf_intLe]; rfl
        have hWfL_hyp : (hL_lo ≤ a1 - 1 ∧ a1 ≤ hL_hi) → ∀ e ∈ khGetDiff TL (a1 - 1), ∀ u ∈ e.2, IsWfFrac u.2 := by
          intro hWin e he u hu
          have hActT : (khIntLe hL_lo (Int.sub a1 1) && khIntLe (Int.add (Int.sub a1 1) 1) hL_hi) = true :=
            hActLIff.mpr ⟨hWin.1, by omega⟩
          exact (hOkL hActT e he u hu).1
        have hWfR_hyp : (∃ dR0 ∈ TR.degs, dR0.h = b1 - 1) → ∀ e ∈ khGetDiff TR (b1 - 1), ∀ u ∈ e.2, IsWfFrac u.2 := by
          intro hdR0 e he u hu
          have hActT : (khTrieGetFast midRMap (khEncodeInt (Int.sub b1 1))).isSome = true := by
            rw [f_getFast]; exact (hp_midR (b1 - 1)).1.mpr hdR0
          exact (hOkR hActT e he u hu).1

        have hB256 : ∀ p ∈ tgtBList, p.1 < 256 := fun p hp => (hBProps p hp).1
        let a0 : ℤ := a1 - 1
        let a0Enc := khEncodeInt a0
        let b1Enc := khEncodeInt b1
        let ab0Key := Nat.lor (Nat.shiftLeft a0Enc 10) b1Enc
        let ab0Trie := (khTrieGetFast pairBW ab0Key).getD .empty
        let mwL0 := ((khTrieGetFast midLMap a0Enc).getD (0, 0)).2

        
        have hEdgesLSrc : ∀ iL lc, (iL, lc) ∈ edgesL →
            (Nat.land (Nat.shiftRight mwL0 (Nat.shiftLeft iL 4)) 65535 < nMs ∧ ∀ u ∈ lc, OkCoeff u.2) := by
          intro iL lc hmem
          rw [hEdgesLEq] at hmem
          split_ifs at hmem with hActL
          · have hWin := hActLIff.mp hActL
            have hm2 := List.mem_reverse.mp hmem
            rcases List.mem_map.mp hm2 with ⟨e, he_flt, he_eq⟩
            have he_in := (List.mem_filter.mp he_flt).1
            have hiL_eq : e.1.1 = iL := (Prod.mk.inj he_eq).1
            have hlc_eq : e.2 = lc := (Prod.mk.inj he_eq).2
            obtain ⟨dL0, hdL0_mem, hdL0_h, _, hiL_lt_raw⟩ := h_valid_src TL a0 e hValidL he_in
            have hdL0_degsL : dL0 ∈ degsL := by
              refine List.mem_filter.mpr ⟨hdL0_mem, ?_⟩
              rw [Bool.and_eq_true, tf_intLe, tf_intLe, hdL0_h]
              exact ⟨hWin.1, by dsimp only [a0]; omega⟩
            obtain ⟨mwL0', hGetMidL0, _, hiL_mid⟩ := (hp_midL a0).2 dL0 hdL0_degsL hdL0_h
            have hmwEq : mwL0 = mwL0' := by
              dsimp only [mwL0, a0Enc]; rw [f_getFast, hGetMidL0]; rfl
            rw [hmwEq, ← hiL_eq, ← hlc_eq]
            refine ⟨by rw [(hiL_mid e.1.1 hiL_lt_raw).1]; exact (hiL_mid e.1.1 hiL_lt_raw).2,
              fun u hu => (hOkL hActL e he_in u hu).2⟩
          · cases hmem

        obtain ⟨hInvL, hBCL, hQL⟩ := h_fast_edges tgtBList ab0Trie
          (fun iL => Nat.lor (Nat.shiftLeft iL 12) jR) mwL0
          (Nat.land (Nat.shiftRight (((khTrieGetFast midLMap (khEncodeInt a1)).getD (0, 0)).2) (Nat.shiftLeft jL 4)) 65535)
          (Nat.land (Nat.shiftRight (((khTrieGetFast midRMap b1Enc).getD (0, 0)).2) (Nat.shiftLeft jR 4)) 65535)
          (fun pos => pos) edgesL (khVec256Const .empty) bC
          hB256 hmidL1_lt hmidR1_lt h_invRVec_emp hBC
          (fun iL lc hm => hEdgesLSrc iL lc hm)

        let tgtBMask := khFoldlOpt khPingBigNat (fun m p => Nat.lor m (Nat.shiftLeft 1 p.1)) 0 tgtBList
        let rfPairB := khReifyPair (@khReifyVec16 (KhVec16 (KhNatTrie ℤ))) (@khReifyTrie (KhNatTrie (List (ℕ × ℕ × ℕ))))
        let midL1 := Nat.land (Nat.shiftRight (((khTrieGetFast midLMap (khEncodeInt a1)).getD (0, 0)).2) (Nat.shiftLeft jL 4)) 65535
        let midR1 := Nat.land (Nat.shiftRight (((khTrieGetFast midRMap b1Enc).getD (0, 0)).2) (Nat.shiftLeft jR 4)) 65535
        let resL := khFoldlOpt rfPairB
          (fun st eL =>
            match st, eL with
            | (rAccV, bC0), (iL, lc) =>
                let srcBW := (khTrieGetFast ab0Trie (Nat.lor (Nat.shiftLeft iL 12) jR)).getD 0
                match Nat.beq srcBW 0 with
                | true => st
                | false =>
                    let midL0 := Nat.land (Nat.shiftRight mwL0 (Nat.shiftLeft iL 4)) 65535
                    khFoldlOpt rfPairB
                      (fun st2 mc =>
                        match st2, mc with
                        | (rAV2, bC2), (mL, (pos, cn, cd)) =>
                            let mag2 := match Nat.beq cd 1 with | true => Nat.mul 2 cn | false => cn
                            let s2 : ℤ := match pos with | true => Int.ofNat mag2 | false => Int.neg (Int.ofNat mag2)
                            let bk1 := Nat.lor (Nat.shiftLeft midL0 16) (Nat.lor (Nat.shiftLeft midL1 8) midR1)
                            match (match khTrieGet2Fast bC2 bk1 mL with
                                   | some ts => (ts, bC2)
                                   | none =>
                                       let ts := khClosedPairBlockFast TL.frontier (khVec256Get mVec midL0) mL (khVec256Get mVec midL1) (khVec256Get mVec midR1)
                                       let rfTs := khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat))
                                       (ts, khStrictSet2 rfTs bC2 bk1 mL (some ts))) with
                            | (ts, bC3) =>
                                let rAV3 := khFoldlOpt khReifyVec16 (fun rAV tr0 =>
                                  match tr0 with
                                  | (b0, b1_m, wt) =>
                                      let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft b0 4)) 65535
                                      match !Nat.beq sG1 0 && Nat.beq (Nat.land (Nat.shiftRight tgtBMask b1_m) 1) 1 with
                                      | false => rAV
                                      | true =>
                                          let sG := Nat.sub sG1 1
                                          let dTr := khVec256Get rAV b1_m
                                          let nv := Int.add ((khTrieGetFast dTr sG).getD 0) (Int.mul s2 (Int.ofNat wt))
                                          let dTr' :=
                                            match khIntEq nv 0 with
                                            | true => khStrictSet khReifyInt dTr sG none
                                            | false => khStrictSet khReifyInt dTr sG (some nv)
                                          khVec256Set khReifyTrie rAV b1_m dTr') rAV2 ts
                                (rAV3, bC3))
                      (rAccV, bC0) lc)
          (khVec256Const .empty, bC) edgesL

        let b0Deg : ℤ := b1 - 1
        let b0Enc := khEncodeInt b0Deg
        let abRKey := Nat.lor (Nat.shiftLeft (khEncodeInt a1) 10) b0Enc
        let abRTrie := (khTrieGetFast pairBW abRKey).getD .empty
        let mwR0 := ((khTrieGetFast midRMap b0Enc).getD (0, 0)).2

        
        have hEdgesRSrc : ∀ iR lc, (iR, lc) ∈ edgesR →
            (Nat.land (Nat.shiftRight mwR0 (Nat.shiftLeft iR 4)) 65535 < nMs ∧ ∀ u ∈ lc, OkCoeff u.2) := by
          intro iR lc hmem
          rw [hEdgesREq] at hmem
          split_ifs at hmem with hActR
          · have hm2 := List.mem_reverse.mp hmem
            rcases List.mem_map.mp hm2 with ⟨e, he_flt, he_eq⟩
            have he_in := (List.mem_filter.mp he_flt).1
            have hiR_eq : e.1.1 = iR := (Prod.mk.inj he_eq).1
            have hlc_eq : e.2 = lc := (Prod.mk.inj he_eq).2
            obtain ⟨dR0, hdR0_mem, hdR0_h, _, hiR_lt_raw⟩ := h_valid_src TR b0Deg e hValidR he_in
            obtain ⟨mwR0', hGetMidR0, _, hiR_mid⟩ := (hp_midR b0Deg).2 dR0 hdR0_mem hdR0_h
            have hmwEq : mwR0 = mwR0' := by
              dsimp only [mwR0, b0Enc]; rw [f_getFast, hGetMidR0]; rfl
            rw [hmwEq, ← hiR_eq, ← hlc_eq]
            refine ⟨by rw [(hiR_mid e.1.1 hiR_lt_raw).1]; exact (hiR_mid e.1.1 hiR_lt_raw).2,
              fun u hu => (hOkR hActR e he_in u hu).2⟩
          · cases hmem

        obtain ⟨hInvR, hBCR, hQR⟩ := h_fast_edges tgtBList abRTrie
          (fun iR => Nat.lor (Nat.shiftLeft jL 12) iR) mwR0
          midR1 midL1
          (fun pos => khBoolEq (khIntEven a1) pos) edgesR resL.1 resL.2
          hB256 hmidR1_lt hmidL1_lt hInvL hBCL
          (fun iR lc hm => hEdgesRSrc iR lc hm)

        let resR := khFoldlOpt rfPairB
          (fun st eR =>
            match st, eR with
            | (rAccV, bC0), (iR, lc) =>
                let srcBW := (khTrieGetFast abRTrie (Nat.lor (Nat.shiftLeft jL 12) iR)).getD 0
                match Nat.beq srcBW 0 with
                | true => st
                | false =>
                    let midR0 := Nat.land (Nat.shiftRight mwR0 (Nat.shiftLeft iR 4)) 65535
                    khFoldlOpt rfPairB
                      (fun st2 mc =>
                        match st2, mc with
                        | (rAV2, bC2), (mR, (pos, cn, cd)) =>
                            let effPos := khBoolEq (khIntEven a1) pos
                            let mag2 := match Nat.beq cd 1 with | true => Nat.mul 2 cn | false => cn
                            let s2 : ℤ := match effPos with | true => Int.ofNat mag2 | false => Int.neg (Int.ofNat mag2)
                            let bk1 := Nat.lor (Nat.shiftLeft midR0 16) (Nat.lor (Nat.shiftLeft midR1 8) midL1)
                            match (match khTrieGet2Fast bC2 bk1 mR with
                                   | some ts => (ts, bC2)
                                   | none =>
                                       let ts := khClosedPairBlockFast TL.frontier (khVec256Get mVec midR0) mR (khVec256Get mVec midR1) (khVec256Get mVec midL1)
                                       let rfTs := khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat))
                                       (ts, khStrictSet2 rfTs bC2 bk1 mR (some ts))) with
                            | (ts, bC3) =>
                                let rAV3 := khFoldlOpt khReifyVec16 (fun rAV tr0 =>
                                  match tr0 with
                                  | (b0, b1_m, wt) =>
                                      let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft b0 4)) 65535
                                      match !Nat.beq sG1 0 && Nat.beq (Nat.land (Nat.shiftRight tgtBMask b1_m) 1) 1 with
                                      | false => rAV
                                      | true =>
                                          let sG := Nat.sub sG1 1
                                          let dTr := khVec256Get rAV b1_m
                                          let nv := Int.add ((khTrieGetFast dTr sG).getD 0) (Int.mul s2 (Int.ofNat wt))
                                          let dTr' :=
                                            match khIntEq nv 0 with
                                            | true => khStrictSet khReifyInt dTr sG none
                                            | false => khStrictSet khReifyInt dTr sG (some nv)
                                          khVec256Set khReifyTrie rAV b1_m dTr') rAV2 ts
                                (rAV3, bC3))
                      (rAccV, bC0) lc)
          (resL.1, resL.2) edgesR

        refine ⟨resR.1, resR.2, Prod.ext rfl rfl, hInLC1, hInRC1, hBCR, fun p hp => ?_⟩
        obtain ⟨sTr, hCanS, hNormS, hTrRowEq, hSRat⟩ := hOwnedSpec qId hqId hWfL_hyp hWfR_hyp p hp
        let dTr := khVec256Get resR.1 p.1
        have ⟨hCanD, hNzD⟩ := hInvR p.1 (hB256 p hp)

        have hValMatch : ∀ sG0 : ℕ,
            khFracToRat ((khTrieGet sTr sG0).getD khFracZero) =
              (((khTrieGet dTr sG0).getD 0 : ℚ) / 2) := by
          intro sG0
          rw [hSRat sG0]
          change quadEntryQ a1 jL b1 jR p.1 sG0 = _
          dsimp only [dTr]
          rw [hQR p hp sG0, hQL p hp sG0, f_v256_const]
          have h0div : (((khTrieGet (.empty : KhNatTrie ℤ) sG0).getD 0 : ℚ) / 2) = 0 := by
            change ((0 : ℤ) : ℚ) / 2 = 0; norm_num
          rw [h0div, zero_add]
          dsimp only [quadEntryQ]
          apply congr_arg₂ HAdd.hAdd
          · 
            rw [hEdgesLEq]
            dsimp only [leftEntryQ]
            by_cases hWin : hL_lo ≤ a1 - 1 ∧ (a1 - 1) + 1 ≤ hL_hi
            · have hActL : (khIntLe hL_lo (Int.sub a1 1) && khIntLe (Int.add (Int.sub a1 1) 1) hL_hi) = true :=
                hActLIff.mpr hWin
              rw [if_pos hWin, if_pos hActL, List.map_reverse, List.sum_reverse, List.map_map]
              have hFltSum : ∀ (xs : List ((ℕ × ℕ) × KhCobLinComb)) (g : ((ℕ × ℕ) × KhCobLinComb) → ℚ),
                  ((xs.filter (fun e => Nat.beq e.1.2 jL)).map g).sum =
                    (xs.map (fun e => if e.1.2 = jL then g e else 0)).sum := by
                intro xs g
                induction xs with
                | nil => rfl
                | cons x rest ihx =>
                    simp only [List.filter_cons, List.map_cons, List.sum_cons]
                    cases hbx : Nat.beq x.1.2 jL
                    · rw [if_neg ((h_beq_false _ _).mp hbx), zero_add]; exact ihx
                    · rw [if_pos ((h_beq_iff _ _).mp hbx)]; simp [ihx]
              rw [hFltSum]
              symm
              apply congr_arg List.sum
              apply List.map_congr_left
              intro e he
              by_cases hjEq : e.1.2 = jL
              · rw [if_pos hjEq, if_pos hjEq]
                obtain ⟨dL0, hdL0_mem, hdL0_h, _, hiL_lt⟩ := h_valid_src TL (a1 - 1) e hValidL he
                have hdL0_degsL : dL0 ∈ degsL := by
                  refine List.mem_filter.mpr ⟨hdL0_mem, ?_⟩
                  rw [Bool.and_eq_true, tf_intLe, tf_intLe, hdL0_h]
                  exact ⟨hWin.1, by omega⟩
                obtain ⟨mwL0', hGetMidL0, hdL0_le, hiL_mid⟩ := (hp_midL (a1 - 1)).2 dL0 hdL0_degsL hdL0_h
                have hDegOr : (a1 - 1) + b1 = hMid - 1 ∨ (a1 - 1) + b1 = hMid := by
                  cases isOut <;> simp only [hTarget, ↓reduceIte, Bool.false_eq_true] at hSumAB <;> omega
                have ha0EncLe : khEncodeInt (a1 - 1) ≤ 1023 := by
                  have hbds := hp_encBds dL0 hdL0_degsL dR1 hdR1_in
                    (by rw [hdL0_h, hdR1_h']; omega)
                    (by rw [hdL0_h, hdR1_h']; omega)
                  rw [← hdL0_h]; exact hbds.1
                obtain ⟨hBW0, hBWNz⟩ := hp_pairBW (a1 - 1) b1 e.1.1 jR ha0EncLe hb1EncLe
                  (lt_of_lt_of_le hiL_lt hdL0_le) hjR_4096 hDegOr
                have hab0Get : khTrieGet ab0Trie (Nat.lor (Nat.shiftLeft e.1.1 12) jR) =
                    khTrieGet2 pairBW (Nat.lor (Nat.shiftLeft (khEncodeInt (a1 - 1)) 10) (khEncodeInt b1))
                      (Nat.lor (Nat.shiftLeft e.1.1 12) jR) := by
                  dsimp only [ab0Trie, ab0Key, a0Enc, a0, b1Enc]; rw [f_getFast, h_get2_as_get]
                dsimp only [Function.comp, b1Enc]
                rw [hab0Get, hmidL1_eq, hmidR1_eq]
                let srcBW := (khTrieGet2 pairBW (Nat.lor (Nat.shiftLeft (khEncodeInt (a1 - 1)) 10) (khEncodeInt b1))
                  (Nat.lor (Nat.shiftLeft e.1.1 12) jR)).getD 0
                by_cases hbw_z : srcBW = 0
                · rw [if_pos hbw_z, hBW0.mp hbw_z]
                · obtain ⟨srcBMap, hPairEq, hLaneSpec⟩ := hBWNz hbw_z
                  rw [if_neg hbw_z, hPairEq]
                  dsimp only
                  have hmid0Eq : Nat.land (Nat.shiftRight mwL0 (Nat.shiftLeft e.1.1 4)) 65535 =
                      (khTrieGet2 P.midLTrie (khEncodeInt (a1 - 1)) e.1.1).getD 0 := by
                    dsimp only [mwL0, a0Enc, a0]; rw [f_getFast, hGetMidL0]; exact (hiL_mid e.1.1 hiL_lt).1
                  rw [hmid0Eq]
                  apply congr_arg List.sum
                  apply List.map_congr_left
                  intro mc _
                  apply congr_arg List.sum
                  apply List.map_congr_left
                  intro tr0 _
                  have hLane := hLaneSpec tr0.1
                  let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft tr0.1 4)) 65535
                  change (if sG1 ≠ 0 ∧ sG1 - 1 = sG0 ∧ tr0.2.1 = p.1 then _ else 0) =
                    (if khTrieGet srcBMap tr0.1 = some sG0 ∧ tr0.2.1 = p.1 then _ else 0)
                  have hIff : (khTrieGet srcBMap tr0.1 = some sG0 ∧ tr0.2.1 = p.1) ↔
                      (sG1 ≠ 0 ∧ sG1 - 1 = sG0 ∧ tr0.2.1 = p.1) := by
                    by_cases hs0 : sG1 = 0
                    · have hnone : khTrieGet srcBMap tr0.1 = none := by
                        dsimp only [sG1] at hs0; rw [if_pos hs0] at hLane; exact hLane
                      rw [hnone]
                      exact ⟨(fun ⟨h, _⟩ => by cases h), fun ⟨h, _⟩ => absurd hs0 h⟩
                    · have hsome : khTrieGet srcBMap tr0.1 = some (sG1 - 1) := by
                        dsimp only [sG1] at hs0; rw [if_neg hs0] at hLane; exact hLane
                      rw [hsome]
                      exact ⟨fun ⟨h, hb⟩ => ⟨hs0, Option.some.inj h, hb⟩,
                        fun ⟨_, h, hb⟩ => ⟨h ▸ rfl, hb⟩⟩
                  by_cases hc : sG1 ≠ 0 ∧ sG1 - 1 = sG0 ∧ tr0.2.1 = p.1
                  · rw [if_pos hc, if_pos (hIff.mpr hc)]
                  · rw [if_neg hc, if_neg (fun h => hc (hIff.mp h))]
              · rw [if_neg hjEq, if_neg hjEq]
            · have hActF : (khIntLe hL_lo (Int.sub a1 1) && khIntLe (Int.add (Int.sub a1 1) 1) hL_hi) = false :=
                Bool.eq_false_iff.mpr (fun h => hWin (hActLIff.mp h))
              rw [if_neg hWin, hActF]
              simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]
          · 
            rw [hEdgesREq]
            dsimp only [rightEntryQ]
            cases hActR : (khTrieGetFast midRMap (khEncodeInt (Int.sub b1 1))).isSome
            · 
              simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]
              apply List.sum_eq_zero
              intro x hx
              rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
              by_cases hjEq : e.1.2 = jR
              · rw [if_pos hjEq]
                rcases hg : khTrieGet4 P.pairTrie (khEncodeInt a1) jL (khEncodeInt (b1 - 1)) e.1.1 with _ | ⟨ds, bm⟩
                · rfl
                · exfalso
                  obtain ⟨_, ⟨dR0, hdR0, hdRh, _⟩, _⟩ := hp_pairTrie a1 jL (b1 - 1) e.1.1 ds bm hg
                  have hSome : (khTrieGet midRMap (khEncodeInt (b1 - 1))).isSome = true :=
                    (hp_midR (b1 - 1)).1.mpr ⟨dR0, hdR0, hdRh⟩
                  rw [f_getFast] at hActR
                  change (khTrieGet midRMap (khEncodeInt (b1 - 1))).isSome = false at hActR
                  rw [hActR] at hSome; cases hSome
              · rw [if_neg hjEq]
            · 
              simp only [↓reduceIte, List.map_reverse, List.sum_reverse, List.map_map]
              have hFltSum : ∀ (xs : List ((ℕ × ℕ) × KhCobLinComb)) (g : ((ℕ × ℕ) × KhCobLinComb) → ℚ),
                  ((xs.filter (fun e => Nat.beq e.1.2 jR)).map g).sum =
                    (xs.map (fun e => if e.1.2 = jR then g e else 0)).sum := by
                intro xs g
                induction xs with
                | nil => rfl
                | cons x rest ihx =>
                    simp only [List.filter_cons, List.map_cons, List.sum_cons]
                    cases hbx : Nat.beq x.1.2 jR
                    · rw [if_neg ((h_beq_false _ _).mp hbx), zero_add]; exact ihx
                    · rw [if_pos ((h_beq_iff _ _).mp hbx)]; simp [ihx]
              rw [hFltSum]
              symm
              apply congr_arg List.sum
              apply List.map_congr_left
              intro e he
              by_cases hjEq : e.1.2 = jR
              · rw [if_pos hjEq, if_pos hjEq]
                obtain ⟨dR0, hdR0_mem, hdR0_h, _, hiR_lt⟩ := h_valid_src TR (b1 - 1) e hValidR he
                obtain ⟨mwR0', hGetMidR0, hdR0_le, hiR_mid⟩ := (hp_midR (b1 - 1)).2 dR0 hdR0_mem hdR0_h
                have hDegOr : a1 + (b1 - 1) = hMid - 1 ∨ a1 + (b1 - 1) = hMid := by
                  cases isOut <;> simp only [hTarget, ↓reduceIte, Bool.false_eq_true] at hSumAB <;> omega
                have hb0EncLe : khEncodeInt (b1 - 1) ≤ 1023 := by
                  have hbds := hp_encBds dL1 hdL1_in dR0 hdR0_mem
                    (by rw [hdL1_h', hdR0_h]; omega)
                    (by rw [hdL1_h', hdR0_h]; omega)
                  rw [← hdR0_h]; exact hbds.2
                obtain ⟨hBW0, hBWNz⟩ := hp_pairBW a1 (b1 - 1) jL e.1.1 ha1EncLe hb0EncLe
                  hjL_4096 (lt_of_lt_of_le hiR_lt hdR0_le) hDegOr
                have habRGet : khTrieGet abRTrie (Nat.lor (Nat.shiftLeft jL 12) e.1.1) =
                    khTrieGet2 pairBW (Nat.lor (Nat.shiftLeft (khEncodeInt a1) 10) (khEncodeInt (b1 - 1)))
                      (Nat.lor (Nat.shiftLeft jL 12) e.1.1) := by
                  dsimp only [abRTrie, abRKey, b0Enc, b0Deg]; rw [f_getFast, h_get2_as_get]
                dsimp only [Function.comp, midL1, midR1, b1Enc]
                rw [habRGet, hmidL1_eq, hmidR1_eq]
                let srcBW := (khTrieGet2 pairBW (Nat.lor (Nat.shiftLeft (khEncodeInt a1) 10) (khEncodeInt (b1 - 1)))
                  (Nat.lor (Nat.shiftLeft jL 12) e.1.1)).getD 0
                by_cases hbw_z : srcBW = 0
                · rw [if_pos hbw_z, hBW0.mp hbw_z]
                · obtain ⟨srcBMap, hPairEq, hLaneSpec⟩ := hBWNz hbw_z
                  rw [if_neg hbw_z, hPairEq]
                  dsimp only
                  have hmid0Eq : Nat.land (Nat.shiftRight mwR0 (Nat.shiftLeft e.1.1 4)) 65535 =
                      (khTrieGet2 P.midRTrie (khEncodeInt (b1 - 1)) e.1.1).getD 0 := by
                    dsimp only [mwR0, b0Enc, b0Deg]; rw [f_getFast, hGetMidR0]; exact (hiR_mid e.1.1 hiR_lt).1
                  rw [hmid0Eq]
                  apply congr_arg List.sum
                  apply List.map_congr_left
                  intro mc _
                  have hSignRat : khFracToRat (khBoolEq (khIntEven a1) mc.2.1, mc.2.2.1, mc.2.2.2) =
                      (if khIntEven a1 then (1 : ℚ) else -1) * khFracToRat mc.2 := by
                    rcases mc with ⟨mR, pos, cn, cd⟩
                    cases khIntEven a1 <;> cases pos <;>
                      simp only [khBoolEq, khFracToRat, Bool.false_eq_true, ↓reduceIte] <;> ring
                  apply congr_arg List.sum
                  apply List.map_congr_left
                  intro tr0 _
                  have hLane := hLaneSpec tr0.1
                  let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft tr0.1 4)) 65535
                  change (if sG1 ≠ 0 ∧ sG1 - 1 = sG0 ∧ tr0.2.1 = p.1 then _ else 0) =
                    (if khTrieGet srcBMap tr0.1 = some sG0 ∧ tr0.2.1 = p.1 then _ else 0)
                  have hIff : (khTrieGet srcBMap tr0.1 = some sG0 ∧ tr0.2.1 = p.1) ↔
                      (sG1 ≠ 0 ∧ sG1 - 1 = sG0 ∧ tr0.2.1 = p.1) := by
                    by_cases hs0 : sG1 = 0
                    · have hnone : khTrieGet srcBMap tr0.1 = none := by
                        dsimp only [sG1] at hs0; rw [if_pos hs0] at hLane; exact hLane
                      rw [hnone]
                      exact ⟨(fun ⟨h, _⟩ => by cases h), fun ⟨h, _⟩ => absurd hs0 h⟩
                    · have hsome : khTrieGet srcBMap tr0.1 = some (sG1 - 1) := by
                        dsimp only [sG1] at hs0; rw [if_neg hs0] at hLane; exact hLane
                      rw [hsome]
                      exact ⟨fun ⟨h, hb⟩ => ⟨hs0, Option.some.inj h, hb⟩,
                        fun ⟨_, h, hb⟩ => ⟨h ▸ rfl, hb⟩⟩
                  by_cases hc : sG1 ≠ 0 ∧ sG1 - 1 = sG0 ∧ tr0.2.1 = p.1
                  · rw [if_pos hc, if_pos (hIff.mpr hc), hSignRat]
                  · rw [if_neg hc, if_neg (fun h => hc (hIff.mp h))]
              · rw [if_neg hjEq, if_neg hjEq]

        obtain ⟨hNilIff, hListEq⟩ := f_halfInt dTr sTr hCanD hCanS hNzD hNormS hValMatch
        refine ⟨fun hNil => ?_, fun _ => hListEq.trans hTrRowEq.symm⟩
        rw [hTrRowEq, hNilIff.mp hNil]
        rfl

      
      have h_loop : ∀ (qRem qm : ℕ)
          (inLC inRC : KhNatTrie (Option (KhVec4096 (List (ℕ × KhCobLinComb)))))
          (bC : KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ))))
          (oVec outRowsVec : KhVec65536 (List (ℕ × KhFrac))),
          (∀ j ≥ nQuads, qm.testBit j = false) →
          (∀ j, qm.testBit j = true → qMask.testBit j = true) →
          ((List.range nQuads).filter (fun j => qm.testBit j)).length ≤ qRem →
          InCacheInv TL midLMap inLC →
          InCacheInv TR midRMap inRC →
          BCache2Inv bC →
          (∀ qId < nQuads, ∀ p ∈ (khVec65536Get quadVec qId).2.2.2.2,
            khVec65536Get oVec p.2 =
              if qMask.testBit qId && !qm.testBit qId then (khTrieGet tr p.2).getD [] else []) →
          (∀ r < nDst, (∀ qId < nQuads, ∀ b1_m, (b1_m, r) ∉ (khVec65536Get quadVec qId).2.2.2.2) →
            khVec65536Get oVec r = []) →
          khPairQuadEvalLoop TL hL_lo hL_hi TR mVec midLMap midRMap pairBW quadVec
            qRem qm inLC inRC bC oVec = some outRowsVec →
          ∀ r ∈ reqRows, khVec65536Get outRowsVec r = (khTrieGet tr r).getD [] := by
        have h_done : ∀ (qm : ℕ) (oVec : KhVec65536 (List (ℕ × KhFrac))),
            (∀ j < nQuads, qm.testBit j = false) →
            (∀ qId < nQuads, ∀ p ∈ (khVec65536Get quadVec qId).2.2.2.2,
              khVec65536Get oVec p.2 =
                if qMask.testBit qId && !qm.testBit qId then (khTrieGet tr p.2).getD [] else []) →
            (∀ r < nDst, (∀ qId < nQuads, ∀ b1_m, (b1_m, r) ∉ (khVec65536Get quadVec qId).2.2.2.2) →
              khVec65536Get oVec r = []) →
            ∀ r ∈ reqRows, khVec65536Get oVec r = (khTrieGet tr r).getD [] := by
          intro qm oVec hQmFalse hOwnedInv hUnownedInv r hr
          have hr_lt : r < nDst := hReqLt r hr
          have ⟨hq1, hq2⟩ := hSlot.1 r hr_lt
          let qId_r := khVec65536Get gidToQ r - 1
          have hqId_lt : qId_r < nQuads := by dsimp only [qId_r]; omega
          have hMaskT : qMask.testBit qId_r = true := by
            rw [h_qMask qId_r]; exact decide_eq_true ⟨r, hr, rfl⟩
          have hQmF : qm.testBit qId_r = false := hQmFalse qId_r hqId_lt
          by_cases hOwn : ∃ b1_m, (b1_m, r) ∈ (khVec65536Get quadVec qId_r).2.2.2.2
          · obtain ⟨b1_m, hmem⟩ := hOwn
            have hEq := hOwnedInv qId_r hqId_lt (b1_m, r) hmem
            rw [hMaskT, hQmF] at hEq
            simp only [Bool.not_false, Bool.and_true, ↓reduceIte] at hEq
            exact hEq
          · have hAllUnowned : ∀ qId' < nQuads, ∀ b1_m, (b1_m, r) ∉ (khVec65536Get quadVec qId').2.2.2.2 := by
              intro qId' hqId' b1_m hmem
              obtain ⟨_, _, _, _, _, _, _, hProps', _⟩ := hSlot.2.1 qId' hqId'
              have hgEq : khVec65536Get gidToQ r = qId' + 1 := (hProps' (b1_m, r) hmem).2.2
              have hqEq : qId' = qId_r := by dsimp only [qId_r]; omega
              subst hqEq
              exact hOwn ⟨b1_m, hmem⟩
            rw [hUnownedInv r hr_lt hAllUnowned, hUnownedSpec r hr_lt hAllUnowned]
        intro qRem
        induction qRem with
        | zero =>
            intro qm inLC inRC bC oVec outRowsVec _ _ hLen _ _ _ hOwnedInv hUnownedInv hLoop
            unfold khPairQuadEvalLoop at hLoop
            rw [← Option.some.inj hLoop]
            apply h_done qm oVec _ hOwnedInv hUnownedInv
            intro j hj
            cases hbj : qm.testBit j
            · rfl
            · exfalso
              have hmem : j ∈ (List.range nQuads).filter (fun x => qm.testBit x) :=
                List.mem_filter.mpr ⟨List.mem_range.mpr hj, hbj⟩
              have hpos := List.length_pos_of_mem hmem
              omega
        | succ qRem ih =>
            intro qm inLC inRC bC oVec outRowsVec hQmHi hQmSub hLen hInLC hInRC hBC hOwnedInv hUnownedInv hLoop
            unfold khPairQuadEvalLoop at hLoop
            dsimp only at hLoop
            cases hqm0 : Nat.beq qm 0
            · rw [hqm0] at hLoop
              dsimp only at hLoop
              have hqm_nz : qm ≠ 0 := (h_beq_false qm 0).mp hqm0
              have hqm_lt : qm < 2 ^ 65536 :=
                h_lt_two_pow 65536 qm (fun j hj => hQmHi j (by omega))
              obtain ⟨_, hCtzBit, _, hNextBits⟩ := f_ctz qm hqm_nz hqm_lt
              let qId := khCtzBin 16 qm 0
              have hqId_lt : qId < nQuads := by
                by_contra hge
                have hf := hQmHi qId (by omega)
                rw [hf] at hCtzBit; cases hCtzBit
              rcases hping : khPingBigNat (Nat.sub qm (Nat.shiftLeft 1 qId)) with _ | qm'
              · rw [hping] at hLoop; cases hLoop
              · rw [hping] at hLoop
                have hqm'_eq : qm' = Nat.sub qm (Nat.shiftLeft 1 qId) :=
                  f_pingNat _ qm' hping
                dsimp only at hLoop
                rcases hqInfo : khVec65536Get quadVec qId with ⟨a1, jL, b1, jR, tgtBList⟩
                rw [hqInfo] at hLoop
                let a1Enc := khEncodeInt a1
                let b1Enc := khEncodeInt b1
                let midL1 := Nat.land (Nat.shiftRight (((khTrieGetFast midLMap a1Enc).getD (0, 0)).2) (Nat.shiftLeft jL 4)) 65535
                let midR1 := Nat.land (Nat.shiftRight (((khTrieGetFast midRMap b1Enc).getD (0, 0)).2) (Nat.shiftLeft jR 4)) 65535
                let a0 := Int.sub a1 1
                let a0Enc := khEncodeInt a0
                let ab0Key := Nat.lor (Nat.shiftLeft a0Enc 10) b1Enc
                let ab0Trie := (khTrieGetFast pairBW ab0Key).getD .empty
                let mwL0 := ((khTrieGetFast midLMap a0Enc).getD (0, 0)).2
                let tgtBMask := khFoldlOpt khPingBigNat (fun m p => Nat.lor m (Nat.shiftLeft 1 p.1)) 0 tgtBList
                let b0Deg := Int.sub b1 1
                let b0Enc := khEncodeInt b0Deg
                let abRKey := Nat.lor (Nat.shiftLeft a1Enc 10) b0Enc
                let abRTrie := (khTrieGetFast pairBW abRKey).getD .empty
                let mwR0 := ((khTrieGetFast midRMap b0Enc).getD (0, 0)).2
                let rfPairB := khReifyPair (@khReifyVec16 (KhVec16 (KhNatTrie ℤ))) (@khReifyTrie (KhNatTrie (List (ℕ × ℕ × ℕ))))
                let stepL : Option (List (ℕ × KhCobLinComb) × KhNatTrie (Option (KhVec4096 (List (ℕ × KhCobLinComb))))) :=
                  match khIntLe hL_lo a0 && khIntLe (Int.add a0 1) hL_hi with
                  | false => some ([], inLC)
                  | true =>
                      match khTrieGetFast inLC a1Enc with
                      | some (some v) => some (khVec4096Get v jL, inLC)
                      | some none => none
                      | none =>
                          let nTgtL := ((khTrieGetFast midLMap a1Enc).getD (0, 0)).1
                          match khBuildInDegVec nTgtL (khGetDiff TL a0) with
                          | none => none
                          | some v =>
                              match khStrictSetForceOpt (khReifyOpt khReifyVec16) inLC a1Enc (some (some v)) with
                              | some inLC' => some (khVec4096Get v jL, inLC')
                              | none => none
                let foldL (edgesL : List (ℕ × KhCobLinComb)) :
                    KhVec256 (KhNatTrie ℤ) × KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ))) :=
                  khFoldlOpt rfPairB
                    (fun st eL =>
                      match st, eL with
                      | (rAccV, bC0), (iL, lc) =>
                          let srcBW := (khTrieGetFast ab0Trie (Nat.lor (Nat.shiftLeft iL 12) jR)).getD 0
                          match Nat.beq srcBW 0 with
                          | true => st
                          | false =>
                              let midL0 := Nat.land (Nat.shiftRight mwL0 (Nat.shiftLeft iL 4)) 65535
                              khFoldlOpt rfPairB
                                (fun st2 mc =>
                                  match st2, mc with
                                  | (rAV2, bC2), (mL, (pos, cn, cd)) =>
                                      let mag2 := match Nat.beq cd 1 with | true => Nat.mul 2 cn | false => cn
                                      let s2 : ℤ := match pos with | true => Int.ofNat mag2 | false => Int.neg (Int.ofNat mag2)
                                      let bk1 := Nat.lor (Nat.shiftLeft midL0 16) (Nat.lor (Nat.shiftLeft midL1 8) midR1)
                                      match (match khTrieGet2Fast bC2 bk1 mL with
                                             | some ts => (ts, bC2)
                                             | none =>
                                                 let ts := khClosedPairBlockFast TL.frontier (khVec256Get mVec midL0) mL (khVec256Get mVec midL1) (khVec256Get mVec midR1)
                                                 let rfTs := khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat))
                                                 (ts, khStrictSet2 rfTs bC2 bk1 mL (some ts))) with
                                      | (ts, bC3) =>
                                          let rAV3 := khFoldlOpt khReifyVec16 (fun rAV tr0 =>
                                            match tr0 with
                                            | (b0, b1_m, wt) =>
                                                let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft b0 4)) 65535
                                                match !Nat.beq sG1 0 && Nat.beq (Nat.land (Nat.shiftRight tgtBMask b1_m) 1) 1 with
                                                | false => rAV
                                                | true =>
                                                    let sG := Nat.sub sG1 1
                                                    let dTr := khVec256Get rAV b1_m
                                                    let nv := Int.add ((khTrieGetFast dTr sG).getD 0) (Int.mul s2 (Int.ofNat wt))
                                                    let dTr' :=
                                                      match khIntEq nv 0 with
                                                      | true => khStrictSet khReifyInt dTr sG none
                                                      | false => khStrictSet khReifyInt dTr sG (some nv)
                                                    khVec256Set khReifyTrie rAV b1_m dTr') rAV2 ts
                                          (rAV3, bC3))
                                (rAccV, bC0) lc)
                    (khVec256Const .empty, bC) edgesL
                let stepR : Option (List (ℕ × KhCobLinComb) × KhNatTrie (Option (KhVec4096 (List (ℕ × KhCobLinComb))))) :=
                  match (khTrieGetFast midRMap b0Enc).isSome with
                  | false => some ([], inRC)
                  | true =>
                      match khTrieGetFast inRC b1Enc with
                      | some (some v) => some (khVec4096Get v jR, inRC)
                      | some none => none
                      | none =>
                          let nTgtR := ((khTrieGetFast midRMap b1Enc).getD (0, 0)).1
                          match khBuildInDegVec nTgtR (khGetDiff TR b0Deg) with
                          | none => none
                          | some v =>
                              match khStrictSetForceOpt (khReifyOpt khReifyVec16) inRC b1Enc (some (some v)) with
                              | some inRC' => some (khVec4096Get v jR, inRC')
                              | none => none
                let foldR (stInit : KhVec256 (KhNatTrie ℤ) × KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ))))
                    (edgesR : List (ℕ × KhCobLinComb)) :
                    KhVec256 (KhNatTrie ℤ) × KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ))) :=
                  khFoldlOpt rfPairB
                    (fun st eR =>
                      match st, eR with
                      | (rAccV, bC0), (iR, lc) =>
                          let srcBW := (khTrieGetFast abRTrie (Nat.lor (Nat.shiftLeft jL 12) iR)).getD 0
                          match Nat.beq srcBW 0 with
                          | true => st
                          | false =>
                              let midR0 := Nat.land (Nat.shiftRight mwR0 (Nat.shiftLeft iR 4)) 65535
                              khFoldlOpt rfPairB
                                (fun st2 mc =>
                                  match st2, mc with
                                  | (rAV2, bC2), (mR, (pos, cn, cd)) =>
                                      let effPos := khBoolEq (khIntEven a1) pos
                                      let mag2 := match Nat.beq cd 1 with | true => Nat.mul 2 cn | false => cn
                                      let s2 : ℤ := match effPos with | true => Int.ofNat mag2 | false => Int.neg (Int.ofNat mag2)
                                      let bk1 := Nat.lor (Nat.shiftLeft midR0 16) (Nat.lor (Nat.shiftLeft midR1 8) midL1)
                                      match (match khTrieGet2Fast bC2 bk1 mR with
                                             | some ts => (ts, bC2)
                                             | none =>
                                                 let ts := khClosedPairBlockFast TL.frontier (khVec256Get mVec midR0) mR (khVec256Get mVec midR1) (khVec256Get mVec midL1)
                                                 let rfTs := khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat))
                                                 (ts, khStrictSet2 rfTs bC2 bk1 mR (some ts))) with
                                      | (ts, bC3) =>
                                          let rAV3 := khFoldlOpt khReifyVec16 (fun rAV tr0 =>
                                            match tr0 with
                                            | (b0, b1_m, wt) =>
                                                let sG1 := Nat.land (Nat.shiftRight srcBW (Nat.shiftLeft b0 4)) 65535
                                                match !Nat.beq sG1 0 && Nat.beq (Nat.land (Nat.shiftRight tgtBMask b1_m) 1) 1 with
                                                | false => rAV
                                                | true =>
                                                    let sG := Nat.sub sG1 1
                                                    let dTr := khVec256Get rAV b1_m
                                                    let nv := Int.add ((khTrieGetFast dTr sG).getD 0) (Int.mul s2 (Int.ofNat wt))
                                                    let dTr' :=
                                                      match khIntEq nv 0 with
                                                      | true => khStrictSet khReifyInt dTr sG none
                                                      | false => khStrictSet khReifyInt dTr sG (some nv)
                                                    khVec256Set khReifyTrie rAV b1_m dTr') rAV2 ts
                                          (rAV3, bC3))
                                (rAccV, bC0) lc)
                    stInit edgesR
                let loopBody
                    (sL : Option (List (ℕ × KhCobLinComb) × KhNatTrie (Option (KhVec4096 (List (ℕ × KhCobLinComb))))))
                    (sR : Option (List (ℕ × KhCobLinComb) × KhNatTrie (Option (KhVec4096 (List (ℕ × KhCobLinComb)))))) :
                    Option (KhVec65536 (List (ℕ × KhFrac))) :=
                  match sL with
                  | none => none
                  | some (edgesL, inLC1) =>
                      match foldL edgesL with
                      | (rAccV1, bCache1) =>
                          match sR with
                          | none => none
                          | some (edgesR, inRC1) =>
                              match foldR (rAccV1, bCache1) edgesR with
                              | (rAccV2, bCache2) =>
                                  match khPairStoreTgtRows rAccV2 tgtBList oVec with
                                  | some oVec' =>
                                      khPairQuadEvalLoop TL hL_lo hL_hi TR mVec midLMap midRMap pairBW quadVec
                                        qRem qm' inLC1 inRC1 bCache2 oVec'
                                  | none => none
                have hLoop0 : loopBody stepL stepR = some outRowsVec := hLoop
                cases hStepL : stepL with
                | none =>
                    have hNone : loopBody none stepR = none := rfl
                    rw [hStepL, hNone] at hLoop0
                    cases hLoop0
                | some pL =>
                  rcases pL with ⟨edgesL, inLC1⟩
                  cases hStepR : stepR with
                  | none =>
                      have hNone : loopBody (some (edgesL, inLC1)) none = none := by
                        cases hFL : foldL edgesL with
                        | mk _ _ =>
                          exact congr_arg
                            (fun p => match p with | (_, _) => (none : Option (KhVec65536 (List (ℕ × KhFrac)))))
                            hFL
                      rw [hStepL, hStepR, hNone] at hLoop0
                      cases hLoop0
                  | some pR =>
                    rcases pR with ⟨edgesR, inRC1⟩
                    have hSQ := h_single_quad qId hqId_lt inLC inRC bC edgesL inLC1 edgesR inRC1
                    dsimp only at hSQ
                    rw [hqInfo] at hSQ
                    dsimp only at hSQ
                    obtain ⟨rAccV2, bC2, hResREq, hInLC1, hInRC1, hBC2, hRowSpec⟩ :=
                      hSQ hInLC hInRC hBC hStepL hStepR
                    have hBodyEq : loopBody (some (edgesL, inLC1)) (some (edgesR, inRC1)) =
                        (match khPairStoreTgtRows rAccV2 tgtBList oVec with
                         | some oVec' =>
                             khPairQuadEvalLoop TL hL_lo hL_hi TR mVec midLMap midRMap pairBW quadVec
                               qRem qm' inLC1 inRC1 bC2 oVec'
                         | none => none) := by
                      dsimp only [loopBody]
                      cases hFL : foldL edgesL with
                      | mk rAccV1 bCache1 =>
                        have hFoldREq : foldR (rAccV1, bCache1) edgesR = (rAccV2, bC2) := by
                          have hEta : ((foldL edgesL).1, (foldL edgesL).2) = (rAccV1, bCache1) := by rw [hFL]
                          rw [← hEta]
                          exact hResREq
                        cases hFR : foldR (rAccV1, bCache1) edgesR with
                        | mk rAccV2' bC2' =>
                          rcases Prod.mk.inj (hFR.symm.trans hFoldREq) with ⟨rfl, rfl⟩
                          rfl
                    rw [hStepL, hStepR, hBodyEq] at hLoop0
                    cases hStore : khPairStoreTgtRows rAccV2 tgtBList oVec with
                    | none => rw [hStore] at hLoop0; cases hLoop0
                    | some oVec' =>
                      have hLoopFin : khPairQuadEvalLoop TL hL_lo hL_hi TR mVec midLMap midRMap pairBW quadVec
                          qRem qm' inLC1 inRC1 bC2 oVec' = some outRowsVec := by
                        rw [hStore] at hLoop0; exact hLoop0
                      obtain ⟨_, _, _, _, _, _, hNdSnd, hMemProps, _⟩ := hSlot.2.1 qId hqId_lt
                      rw [hqInfo] at hNdSnd hMemProps
                      dsimp only at hNdSnd hMemProps
                      obtain ⟨hStoreIn, hStoreOut⟩ := h_store_rows rAccV2 tgtBList oVec oVec' hNdSnd
                        (fun p hp => by have := (hMemProps p hp).2.1; omega) hStore
                      have hQm'Bits : ∀ j, qm'.testBit j = (qm.testBit j && !decide (j = qId)) := by
                        intro j; rw [hqm'_eq]; exact hNextBits j
                      have hQm'Hi : ∀ j ≥ nQuads, qm'.testBit j = false := by
                        intro j hj; rw [hQm'Bits j, hQmHi j hj, Bool.false_and]
                      have hQm'Sub : ∀ j, qm'.testBit j = true → qMask.testBit j = true := by
                        intro j hj; rw [hQm'Bits j, Bool.and_eq_true] at hj; exact hQmSub j hj.1
                      have hLen' : ((List.range nQuads).filter (fun j => qm'.testBit j)).length ≤ qRem := by
                        have hdec := h_filter_strict_dec (List.range nQuads) (fun j => qm.testBit j) (fun j => qm'.testBit j)
                          (fun x hx => by rw [hQm'Bits x, Bool.and_eq_true] at hx; exact hx.1)
                          ⟨qId, List.mem_range.mpr hqId_lt, hCtzBit, by rw [hQm'Bits qId]; simp⟩
                        omega
                      apply ih qm' inLC1 inRC1 bC2 oVec' outRowsVec hQm'Hi hQm'Sub hLen' hInLC1 hInRC1 hBC2 _ _ hLoopFin
                      · 
                        intro qId' hqId' p hp
                        by_cases hqq : qId' = qId
                        · rw [hqq] at hp ⊢
                          rcases p with ⟨b1_m, tG⟩
                          dsimp only
                          have hp_raw : (b1_m, tG) ∈ (khVec65536Get quadVec qId).2.2.2.2 := hp
                          rw [hqInfo] at hp
                          dsimp only at hp
                          have hCtzQId : qm.testBit qId = true := hCtzBit
                          have hMaskT : qMask.testBit qId = true := hQmSub qId hCtzQId
                          have hQm'F : qm'.testBit qId = false := by rw [hQm'Bits qId]; simp
                          have hPrevEmpty : khVec65536Get oVec tG = [] := by
                            have hPrev := hOwnedInv qId hqId_lt (b1_m, tG) hp_raw
                            dsimp only at hPrev
                            rw [hCtzQId] at hPrev
                            simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hPrev
                            exact hPrev
                          rw [hStoreIn b1_m tG hp, hMaskT, hQm'F]
                          simp only [Bool.not_false, Bool.and_true, ↓reduceIte]
                          obtain ⟨hNilCase, hNonNilCase⟩ := hRowSpec (b1_m, tG) hp
                          cases hNil : khTrieIsNil (khVec256Get rAccV2 b1_m)
                          · simp only [Bool.false_eq_true, ↓reduceIte]
                            exact hNonNilCase hNil
                          · simp only [↓reduceIte]
                            have hNilEq : (khTrieGet tr tG).getD [] = [] := hNilCase hNil
                            rw [hPrevEmpty, hNilEq]
                        · obtain ⟨_, _, _, _, _, _, _, hProps', _⟩ := hSlot.2.1 qId' hqId'
                          have ⟨_, hp_lt, hp_gid⟩ := hProps' p hp
                          have hNotIn : p.2 ∉ tgtBList.map Prod.snd := by
                            intro hm
                            rcases List.mem_map.mp hm with ⟨q0, hq0, hq0_eq⟩
                            have hg0 := (hMemProps q0 hq0).2.2
                            rw [hq0_eq, hp_gid] at hg0
                            exact hqq (by omega)
                          rw [hStoreOut p.2 (by omega) hNotIn, hOwnedInv qId' hqId' p hp,
                              hQm'Bits qId', decide_eq_false hqq, Bool.not_false, Bool.and_true]
                      · 
                        intro r hr hUn
                        have hNotIn : r ∉ tgtBList.map Prod.snd := by
                          intro hm
                          rcases List.mem_map.mp hm with ⟨⟨b0_m, r'⟩, hq0, hq0_eq⟩
                          dsimp only at hq0_eq; subst hq0_eq
                          exact hUn qId hqId_lt b0_m (by rw [hqInfo]; exact hq0)
                        rw [hStoreOut r (by omega) hNotIn, hUnownedInv r hr hUn]
            · rw [hqm0] at hLoop
              rw [← Option.some.inj hLoop]
              have hqm_z : qm = 0 := (h_beq_iff qm 0).mp hqm0
              subst hqm_z
              apply h_done 0 oVec (fun j _ => Nat.zero_testBit j) hOwnedInv hUnownedInv

      rcases hLoopOut : khPairQuadEvalLoop TL hL_lo hL_hi TR mVec midLMap midRMap pairBW quadVec
        nQuads qMask .empty .empty .empty (khVec65536Const []) with _ | outRowsVec
      · rfl
      · dsimp only
        have hLenInit : ((List.range nQuads).filter (fun j => qMask.testBit j)).length ≤ nQuads :=
          le_trans (List.length_filter_le _ _) (by rw [List.length_range])
        have hRowsEq := h_loop nQuads qMask .empty .empty .empty (khVec65536Const []) outRowsVec
          h_qMask_hi (fun _ h => h) hLenInit
          (h_inCache_emp TL midLMap) (h_inCache_emp TR midRMap) h_bCache2_emp
          (fun qId _ _ _ => by rw [f_v65536_const]; cases qMask.testBit qId <;> rfl)
          (fun r _ _ => f_v65536_const [] r)
          hLoopOut
        apply List.map_congr_left
        intro r hr
        have hr_lt : r < nDst := hReqLt r hr
        have hble : Nat.ble (Nat.add r 1) nDst = true := (h_ble_iff (r + 1) nDst).mpr (by omega)
        rw [hble]
        exact hRowsEq r hr
    · dsimp only
      rcases (Bool.or_eq_true _ _).mp hEmp with hReqEmp | hQ0
      · rw [List.isEmpty_iff.mp hReqEmp]; rfl
      · have hnDst0 : nDst = 0 := hZeroIff.mp ((h_beq_iff nQuads 0).mp hQ0)
        cases reqRows with
        | nil => rfl
        | cons r _ =>
            have hr0 : r < nDst := hReqLt r List.mem_cons_self
            rw [hnDst0] at hr0
            cases hr0

  refine ⟨fun js hjs => h_eval_for_isOut false js (fun j hj => ?_),
          fun ks hks => h_eval_for_isOut true ks (fun k hk => ?_)⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hp_n1]; exact hjs j hj
  · simp only [↓reduceIte]; rw [hp_n2]; exact hks k hk


theorem kh_closed_pair_lazy_matches_valid (TL : KhTangleComplex) (hL_lo hL_hi : ℤ)
    (TR : KhTangleComplex) (q hMid : ℤ)
    (hValidL : khValidDiffSrcBool TL = true)
    (hValidR : khValidDiffSrcBool TR = true) :
    KhLazyMatches (khClosedPairLazy TL hL_lo hL_hi TR q hMid)
      (khClosedPairThreeTerm TL hL_lo hL_hi TR q hMid) :=
by
  obtain ⟨hTF, hUF⟩ := kh_trie_frac_and_uf_foundations
  obtain ⟨hCycEq, hBlkEq⟩ := kh_cycles_and_closed_pair_block_fast_eq hUF
  have hFound : KhLazyPairFoundations := kh_lazy_pair_foundations_spec hTF
  let E := khClosedPairThreeTerm TL hL_lo hL_hi TR q hMid
  let fb : KhLazyThreeTerm :=
    { n0 := E.n0, n1 := E.n1, n2 := E.n2,
      evalInRows := fun js => js.map (fun j => (khTrieGet E.dInByTgt j).getD []),
      evalOutRows := fun ks => ks.map (fun k => (khTrieGet E.dOutByTgt k).getD []) }
  have h_fb : KhLazyMatches fb E := ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

  have h_oLoop : ∀ (nMs : ℕ) (mVec : KhVec256 KhMatching) (os : List (KhMatching × ℤ)) (idx mw : ℕ),
      khClosedPairLazy.dLoop.oLoop (khPairLookupMid (khPairHashTbl nMs mVec)) idx os mw =
        khPairOLoop (khPairHashTbl nMs mVec) idx os mw := by
    intro nMs mVec os
    induction os with
    | nil =>
        intro idx mw
        unfold khClosedPairLazy.dLoop.oLoop khPairOLoop
        rfl
    | cons o os ih =>
        rcases o with ⟨M, qObj⟩
        intro idx mw
        unfold khClosedPairLazy.dLoop.oLoop khPairOLoop
        dsimp only
        cases khReifyNat (Nat.add idx 1) <;>
          cases khPingBigNat (Nat.lor mw (Nat.shiftLeft (khPairLookupMid (khPairHashTbl nMs mVec) M) (Nat.shiftLeft idx 4))) <;>
          first | rfl | exact ih _ _

  have h_dLoop : ∀ (nMs : ℕ) (mVec : KhVec256 KhMatching) (ds : List KhTangleDeg) (tr : KhNatTrie (ℕ × ℕ)),
      khClosedPairLazy.dLoop (khPairLookupMid (khPairHashTbl nMs mVec)) ds tr =
        khPairDLoop (khPairHashTbl nMs mVec) ds tr := by
    intro nMs mVec ds
    induction ds with
    | nil =>
        intro tr
        unfold khClosedPairLazy.dLoop khPairDLoop
        rfl
    | cons d rest ih =>
        intro tr
        unfold khClosedPairLazy.dLoop khPairDLoop
        dsimp only
        rw [h_oLoop nMs mVec d.objs 0 0]
        cases Nat.ble d.objs.length 4096
        · rfl
        · dsimp only
          cases khPairOLoop (khPairHashTbl nMs mVec) 0 d.objs 0
          · rfl
          · rename_i mw
            dsimp only
            cases khStrictSetForceOpt (khReifyPair khReifyNat khPingBigNat) tr (khEncodeInt d.h) (some (d.objs.length, mw))
            · rfl
            · exact ih _

  have h_jLoop : ∀ (mVec : KhVec256 KhMatching) (m1 : KhMatching) (remJ j w : ℕ),
      khClosedPairLazy.buildCycVec.jLoop mVec m1 remJ j w =
        khPairJLoop mVec m1 remJ j w := by
    intro mVec m1 remJ
    induction remJ with
    | zero =>
        intro j w
        unfold khClosedPairLazy.buildCycVec.jLoop khPairJLoop
        rfl
    | succ remJ ih =>
        intro j w
        unfold khClosedPairLazy.buildCycVec.jLoop khPairJLoop
        dsimp only
        cases Nat.ble (khCyclesOfMatchingsFast m1 (khVec256Get mVec j)).length 8
        · rfl
        · dsimp only
          cases khReifyNat (Nat.add j 1) <;>
            cases khPingBigNat (Nat.lor w (Nat.shiftLeft (khCyclesOfMatchingsFast m1 (khVec256Get mVec j)).length (Nat.shiftLeft j 2))) <;>
            first | rfl | exact ih _ _

  have h_cycVec : ∀ (nMs : ℕ) (mVec : KhVec256 KhMatching) (remI i : ℕ) (cVec : KhVec256 ℕ),
      khClosedPairLazy.buildCycVec nMs mVec remI i cVec =
        khPairBuildCycVec nMs mVec remI i cVec := by
    intro nMs mVec remI
    induction remI with
    | zero =>
        intro i cVec
        unfold khClosedPairLazy.buildCycVec khPairBuildCycVec
        rfl
    | succ remI ih =>
        intro i cVec
        unfold khClosedPairLazy.buildCycVec khPairBuildCycVec
        dsimp only
        rw [h_jLoop mVec (khVec256Get mVec i) nMs 0 0]
        cases khPairJLoop mVec (khVec256Get mVec i) nMs 0 0
        · rfl
        · rename_i wRow
          dsimp only
          cases khVec256SetOpt khPingBigNat cVec i wRow <;>
            cases khReifyNat (Nat.add i 1) <;>
            first | rfl | exact ih _ _

  have h_bitsBuild : ∀ (reqPop baseGid bRem bits cnt bw : ℕ) (bRev : List (ℕ × ℕ)),
      khClosedPairLazy.basisLLoop.basisRLoop.iLLoop.iRLoop.bitsBuild reqPop baseGid bRem bits cnt bw bRev =
        khPairBitsBuild reqPop baseGid bRem bits cnt bw bRev := by
    intro reqPop baseGid bRem
    induction bRem with
    | zero =>
        intro bits cnt bw bRev
        unfold khClosedPairLazy.basisLLoop.basisRLoop.iLLoop.iRLoop.bitsBuild khPairBitsBuild
        rfl
    | succ bRem ih =>
        intro bits cnt bw bRev
        unfold khClosedPairLazy.basisLLoop.basisRLoop.iLLoop.iRLoop.bitsBuild khPairBitsBuild
        dsimp only
        cases Nat.beq (khPopcountFast bits) reqPop
        · dsimp only
          cases khReifyNat (Nat.add bits 1)
          · rfl
          · exact ih _ _ _ _
        · dsimp only
          cases khReifyNat (Nat.add bits 1) <;>
            cases khReifyNat (Nat.add cnt 1) <;>
            cases khPingBigNat (Nat.lor bw (Nat.shiftLeft (Nat.add (Nat.add baseGid cnt) 1) (Nat.shiftLeft bits 4))) <;>
            cases khReifyNat (Nat.add baseGid cnt) <;>
            first | rfl | exact ih _ _ _ _

  have h_iRLoop : ∀ (qTarget a b : ℤ) (mwR degSlot iL : ℕ) (qL : ℤ) (cycRow : ℕ)
      (oRs : List (KhMatching × ℤ)) (iR c0c c1c c2c q1c q2c : ℕ) (abT : KhNatTrie ℕ)
      (qV1c : KhVec65536 KhTargetQuadInfo) (g2q1c : KhVec65536 ℕ)
      (qV2c : KhVec65536 KhTargetQuadInfo) (g2q2c : KhVec65536 ℕ),
      khClosedPairLazy.basisLLoop.basisRLoop.iLLoop.iRLoop qTarget khPairRfQ a b mwR degSlot iL qL cycRow
        iR oRs c0c c1c c2c q1c q2c abT qV1c g2q1c qV2c g2q2c =
      khPairIRLoop qTarget a iL b degSlot mwR cycRow qL
        iR oRs c0c c1c c2c q1c q2c abT qV1c g2q1c qV2c g2q2c := by
    intro qTarget a b mwR degSlot iL qL cycRow oRs
    induction oRs with
    | nil =>
        intro iR c0c c1c c2c q1c q2c abT qV1c g2q1c qV2c g2q2c
        unfold khClosedPairLazy.basisLLoop.basisRLoop.iLLoop.iRLoop khPairIRLoop
        rfl
    | cons oR oRs ih =>
        rcases oR with ⟨MR, qR⟩
        intro iR c0c c1c c2c q1c q2c abT qV1c g2q1c qV2c g2q2c
        unfold khClosedPairLazy.basisLLoop.basisRLoop.iLLoop.iRLoop khPairIRLoop
        dsimp only
        let midR := Nat.land (Nat.shiftRight mwR (Nat.shiftLeft iR 4)) 65535
        let c := Nat.land (Nat.shiftRight cycRow (Nat.shiftLeft midR 2)) 15
        let twoPop : ℤ := Int.add (Int.sub (Int.sub qTarget qL) qR) (Int.ofNat c)
        cases khIntNonneg twoPop && khIntLe twoPop (Int.mul 2 (Int.ofNat c)) && khIntEven twoPop
        · exact ih _ _ _ _ _ _ _ _ _ _ _
        · dsimp only
          rw [h_bitsBuild]
          let reqPop := Nat.shiftRight twoPop.toNat 1
          let baseGid :=
            match Nat.beq degSlot 0 with
            | true => c0c
            | false => match Nat.beq degSlot 1 with | true => c1c | false => c2c
          rcases khPairBitsBuild reqPop baseGid (Nat.shiftLeft 1 c) 0 0 0 [] with _ | ⟨added, bw, bList⟩
          · rfl
          · dsimp only
            cases Nat.beq added 0
            · dsimp only
              cases Nat.ble (Nat.add baseGid added) 65534
              · rfl
              · dsimp only
                have h_after_abT : ∀ abTOpt : Option (KhNatTrie ℕ),
                    (match abTOpt with
                     | none => none
                     | some abT' =>
                         match Nat.beq degSlot 0 with
                         | true =>
                             match khReifyNat (Nat.add c0c added) with
                             | some c0' =>
                                 khClosedPairLazy.basisLLoop.basisRLoop.iLLoop.iRLoop qTarget khPairRfQ a b mwR degSlot iL qL cycRow
                                   ((khReifyNat (Nat.add iR 1)).getD (Nat.add iR 1)) oRs c0' c1c c2c q1c q2c abT' qV1c g2q1c qV2c g2q2c
                             | none => none
                         | false =>
                             match Nat.beq degSlot 1 with
                             | true =>
                                 match Nat.ble (Nat.add q1c 1) 65535 with
                                 | false => none
                                 | true =>
                                     match khVec65536SetOpt khPairRfQ qV1c q1c (a, iL, b, iR, bList),
                                           khSetManyVec65536Nat bList (Nat.add q1c 1) g2q1c,
                                           khReifyNat (Nat.add c1c added),
                                           khReifyNat (Nat.add q1c 1) with
                                     | some qV1d, some g2q1d, some c1', some q1' =>
                                         khClosedPairLazy.basisLLoop.basisRLoop.iLLoop.iRLoop qTarget khPairRfQ a b mwR degSlot iL qL cycRow
                                           ((khReifyNat (Nat.add iR 1)).getD (Nat.add iR 1)) oRs c0c c1' c2c q1' q2c abT' qV1d g2q1d qV2c g2q2c
                                     | _, _, _, _ => none
                             | false =>
                                 match Nat.ble (Nat.add q2c 1) 65535 with
                                 | false => none
                                 | true =>
                                     match khVec65536SetOpt khPairRfQ qV2c q2c (a, iL, b, iR, bList),
                                           khSetManyVec65536Nat bList (Nat.add q2c 1) g2q2c,
                                           khReifyNat (Nat.add c2c added),
                                           khReifyNat (Nat.add q2c 1) with
                                     | some qV2d, some g2q2d, some c2', some q2' =>
                                         khClosedPairLazy.basisLLoop.basisRLoop.iLLoop.iRLoop qTarget khPairRfQ a b mwR degSlot iL qL cycRow
                                           ((khReifyNat (Nat.add iR 1)).getD (Nat.add iR 1)) oRs c0c c1c c2' q1c q2' abT' qV1c g2q1c qV2d g2q2d
                                     | _, _, _, _ => none) =
                    (match abTOpt with
                     | none => none
                     | some abT' =>
                         match Nat.beq degSlot 0 with
                         | true =>
                             match khReifyNat (Nat.add c0c added) with
                             | some c0' =>
                                 khPairIRLoop qTarget a iL b degSlot mwR cycRow qL
                                   ((khReifyNat (Nat.add iR 1)).getD (Nat.add iR 1)) oRs c0' c1c c2c q1c q2c abT' qV1c g2q1c qV2c g2q2c
                             | none => none
                         | false =>
                             match Nat.beq degSlot 1 with
                             | true =>
                                 match Nat.ble (Nat.add q1c 1) 65535 with
                                 | false => none
                                 | true =>
                                     match khVec65536SetOpt khPairRfQ qV1c q1c (a, iL, b, iR, bList),
                                           khSetManyVec65536Nat bList (Nat.add q1c 1) g2q1c,
                                           khReifyNat (Nat.add c1c added),
                                           khReifyNat (Nat.add q1c 1) with
                                     | some qV1d, some g2q1d, some c1', some q1' =>
                                         khPairIRLoop qTarget a iL b degSlot mwR cycRow qL
                                           ((khReifyNat (Nat.add iR 1)).getD (Nat.add iR 1)) oRs c0c c1' c2c q1' q2c abT' qV1d g2q1d qV2c g2q2c
                                     | _, _, _, _ => none
                             | false =>
                                 match Nat.ble (Nat.add q2c 1) 65535 with
                                 | false => none
                                 | true =>
                                     match khVec65536SetOpt khPairRfQ qV2c q2c (a, iL, b, iR, bList),
                                           khSetManyVec65536Nat bList (Nat.add q2c 1) g2q2c,
                                           khReifyNat (Nat.add c2c added),
                                           khReifyNat (Nat.add q2c 1) with
                                     | some qV2d, some g2q2d, some c2', some q2' =>
                                         khPairIRLoop qTarget a iL b degSlot mwR cycRow qL
                                           ((khReifyNat (Nat.add iR 1)).getD (Nat.add iR 1)) oRs c0c c1c c2' q1c q2' abT' qV1c g2q1c qV2d g2q2d
                                     | _, _, _, _ => none) := by
                  rintro (_ | abT')
                  · rfl
                  · dsimp only
                    cases Nat.beq degSlot 0
                    · dsimp only
                      cases Nat.beq degSlot 1
                      · dsimp only
                        cases Nat.ble (Nat.add q2c 1) 65535
                        · rfl
                        · dsimp only
                          rcases khVec65536SetOpt khPairRfQ qV2c q2c (a, iL, b, iR, bList) with _ | qV2d
                          · rfl
                          · rcases khSetManyVec65536Nat bList (Nat.add q2c 1) g2q2c with _ | g2q2d
                            · rfl
                            · rcases khReifyNat (Nat.add c2c added) with _ | c2'
                              · rfl
                              · rcases khReifyNat (Nat.add q2c 1) with _ | q2'
                                · rfl
                                · exact ih _ _ _ _ _ _ _ _ _ _ _
                      · dsimp only
                        cases Nat.ble (Nat.add q1c 1) 65535
                        · rfl
                        · dsimp only
                          rcases khVec65536SetOpt khPairRfQ qV1c q1c (a, iL, b, iR, bList) with _ | qV1d
                          · rfl
                          · rcases khSetManyVec65536Nat bList (Nat.add q1c 1) g2q1c with _ | g2q1d
                            · rfl
                            · rcases khReifyNat (Nat.add c1c added) with _ | c1'
                              · rfl
                              · rcases khReifyNat (Nat.add q1c 1) with _ | q1'
                                · rfl
                                · exact ih _ _ _ _ _ _ _ _ _ _ _
                    · dsimp only
                      rcases khReifyNat (Nat.add c0c added) with _ | c0'
                      · rfl
                      · exact ih _ _ _ _ _ _ _ _ _ _ _
                exact h_after_abT _
            · exact ih _ _ _ _ _ _ _ _ _ _ _

  have h_iLLoop : ∀ (qTarget : ℤ) (cycVec : KhVec256 ℕ) (a : ℤ) (mwL : ℕ)
      (dR : KhTangleDeg) (mwR degSlot : ℕ) (oLs : List (KhMatching × ℤ))
      (iL c0b c1b c2b q1b q2b : ℕ) (abTr : KhNatTrie ℕ)
      (qV1b : KhVec65536 KhTargetQuadInfo) (g2q1b : KhVec65536 ℕ)
      (qV2b : KhVec65536 KhTargetQuadInfo) (g2q2b : KhVec65536 ℕ),
      khClosedPairLazy.basisLLoop.basisRLoop.iLLoop qTarget cycVec khPairRfQ a mwL dR dR.h mwR degSlot
        iL oLs c0b c1b c2b q1b q2b abTr qV1b g2q1b qV2b g2q2b =
      khPairILLoop qTarget a dR.h degSlot mwL mwR cycVec dR.objs
        iL oLs c0b c1b c2b q1b q2b abTr qV1b g2q1b qV2b g2q2b := by
    intro qTarget cycVec a mwL dR mwR degSlot oLs
    induction oLs with
    | nil =>
        intro iL c0b c1b c2b q1b q2b abTr qV1b g2q1b qV2b g2q2b
        unfold khClosedPairLazy.basisLLoop.basisRLoop.iLLoop khPairILLoop
        rfl
    | cons oL oLs ih =>
        rcases oL with ⟨ML, qL⟩
        intro iL c0b c1b c2b q1b q2b abTr qV1b g2q1b qV2b g2q2b
        unfold khClosedPairLazy.basisLLoop.basisRLoop.iLLoop khPairILLoop
        dsimp only
        rw [h_iRLoop]
        let midL := Nat.land (Nat.shiftRight mwL (Nat.shiftLeft iL 4)) 65535
        let cycRow := khVec256Get cycVec midL
        rcases khPairIRLoop qTarget a iL dR.h degSlot mwR cycRow qL 0 dR.objs c0b c1b c2b q1b q2b abTr qV1b g2q1b qV2b g2q2b with
          _ | ⟨c0d, c1d, c2d, q1d, q2d, abTr', qV1d, g2q1d, qV2d, g2q2d⟩
        · rfl
        · cases khReifyNat (Nat.add iL 1)
          · rfl
          · exact ih _ _ _ _ _ _ _ _ _ _ _

  have h_basisRLoop : ∀ (qTarget hMid : ℤ) (midRMap : KhNatTrie (ℕ × ℕ)) (cycVec : KhVec256 ℕ)
      (dL : KhTangleDeg) (mwL : ℕ) (dRs : List KhTangleDeg)
      (c0a c1a c2a q1a q2a : ℕ) (pBWa : KhNatTrie (KhNatTrie ℕ))
      (qV1a : KhVec65536 KhTargetQuadInfo) (g2q1a : KhVec65536 ℕ)
      (qV2a : KhVec65536 KhTargetQuadInfo) (g2q2a : KhVec65536 ℕ),
      khClosedPairLazy.basisLLoop.basisRLoop qTarget hMid midRMap cycVec
        (Int.sub hMid 1) (Int.add hMid 1) khPairRfQ dL dL.h (khEncodeInt dL.h) mwL
        dRs c0a c1a c2a q1a q2a pBWa qV1a g2q1a qV2a g2q2a =
      khPairBasisRLoop qTarget hMid midRMap cycVec dL mwL
        dRs c0a c1a c2a q1a q2a pBWa qV1a g2q1a qV2a g2q2a := by
    intro qTarget hMid midRMap cycVec dL mwL dRs
    induction dRs with
    | nil =>
        intro c0a c1a c2a q1a q2a pBWa qV1a g2q1a qV2a g2q2a
        unfold khClosedPairLazy.basisLLoop.basisRLoop khPairBasisRLoop
        rfl
    | cons dR dRs ih =>
        intro c0a c1a c2a q1a q2a pBWa qV1a g2q1a qV2a g2q2a
        unfold khClosedPairLazy.basisLLoop.basisRLoop khPairBasisRLoop
        dsimp only
        cases khIntLe (Int.sub hMid 1) (Int.add dL.h dR.h) && khIntLe (Int.add dL.h dR.h) (Int.add hMid 1)
        · exact ih _ _ _ _ _ _ _ _ _ _
        · dsimp only
          cases Nat.ble (khEncodeInt dL.h) 1023 && Nat.ble (khEncodeInt dR.h) 1023
          · rfl
          · dsimp only
            rw [h_iLLoop]
            let abKey := Nat.lor (Nat.shiftLeft (khEncodeInt dL.h) 10) (khEncodeInt dR.h)
            let mwR := ((khTrieGetFast midRMap (khEncodeInt dR.h)).getD (0, 0)).2
            let degSlot : ℕ :=
              match khIntEq (Int.add dL.h dR.h) (Int.sub hMid 1) with
              | true => 0
              | false => match khIntEq (Int.add dL.h dR.h) hMid with | true => 1 | false => 2
            let abTrInit := (khTrieGetFast pBWa abKey).getD .empty
            rcases khPairILLoop qTarget dL.h dR.h degSlot mwL mwR cycVec dR.objs 0 dL.objs c0a c1a c2a q1a q2a abTrInit qV1a g2q1a qV2a g2q2a with
              _ | ⟨c0e, c1e, c2e, q1e, q2e, abTrOut, qV1e, g2q1e, qV2e, g2q2e⟩
            · rfl
            · dsimp only
              cases khTrieIsNil abTrOut
              · dsimp only
                rcases khStrictSetForceOpt khReifyTrie pBWa
                  (Nat.lor (Nat.shiftLeft (khEncodeInt dL.h) 10) (khEncodeInt dR.h)) (some abTrOut) with _ | pBW'
                · rfl
                · exact ih _ _ _ _ _ _ _ _ _ _
              · exact ih _ _ _ _ _ _ _ _ _ _

  have h_basisLLoop : ∀ (qTarget hMid : ℤ) (midLMap midRMap : KhNatTrie (ℕ × ℕ))
      (cycVec : KhVec256 ℕ) (degsR dLs : List KhTangleDeg)
      (c0 c1 c2 nQ1 nQ2 : ℕ) (pBW : KhNatTrie (KhNatTrie ℕ))
      (qV1 : KhVec65536 KhTargetQuadInfo) (g2q1 : KhVec65536 ℕ)
      (qV2 : KhVec65536 KhTargetQuadInfo) (g2q2 : KhVec65536 ℕ),
      khClosedPairLazy.basisLLoop qTarget hMid degsR midLMap midRMap cycVec
        (Int.sub hMid 1) (Int.add hMid 1) khPairRfQ
        dLs c0 c1 c2 nQ1 nQ2 pBW qV1 g2q1 qV2 g2q2 =
      khPairBasisLLoop qTarget hMid midLMap midRMap cycVec degsR
        dLs c0 c1 c2 nQ1 nQ2 pBW qV1 g2q1 qV2 g2q2 := by
    intro qTarget hMid midLMap midRMap cycVec degsR dLs
    induction dLs with
    | nil =>
        intro c0 c1 c2 nQ1 nQ2 pBW qV1 g2q1 qV2 g2q2
        unfold khClosedPairLazy.basisLLoop khPairBasisLLoop
        rfl
    | cons dL dLs ih =>
        intro c0 c1 c2 nQ1 nQ2 pBW qV1 g2q1 qV2 g2q2
        unfold khClosedPairLazy.basisLLoop khPairBasisLLoop
        dsimp only
        rw [h_basisRLoop]
        let mwL := ((khTrieGetFast midLMap (khEncodeInt dL.h)).getD (0, 0)).2
        rcases khPairBasisRLoop qTarget hMid midRMap cycVec dL mwL degsR c0 c1 c2 nQ1 nQ2 pBW qV1 g2q1 qV2 g2q2 with
          _ | ⟨c0', c1', c2', q1', q2', pBW', qV1', g2q1', qV2', g2q2'⟩
        · rfl
        · exact ih _ _ _ _ _ _ _ _ _ _

  have h_storeRows : ∀ (rAccV2 : KhVec256 (KhNatTrie ℤ)) (bList : List (ℕ × ℕ))
      (oVec : KhVec65536 (List (ℕ × KhFrac))),
      khClosedPairLazy.quadEvalLoop.storeTgtRows
        (khReifyList (khReifyPair khReifyNat khReifyFrac)) rAccV2 bList oVec =
      khPairStoreTgtRows rAccV2 bList oVec := by
    intro rAccV2 bList
    induction bList with
    | nil =>
        intro oVec
        unfold khClosedPairLazy.quadEvalLoop.storeTgtRows khPairStoreTgtRows
        rfl
    | cons p bRest ih =>
        rcases p with ⟨b1_m, tG⟩
        intro oVec
        unfold khClosedPairLazy.quadEvalLoop.storeTgtRows khPairStoreTgtRows
        dsimp only
        cases khTrieIsNil (khVec256Get rAccV2 b1_m)
        · dsimp only
          cases khVec65536SetOpt (khReifyList (khReifyPair khReifyNat khReifyFrac)) oVec tG _
          · rfl
          · exact ih _
        · exact ih _

  have h_quadEval : ∀ (mVec : KhVec256 KhMatching) (midLMap midRMap : KhNatTrie (ℕ × ℕ))
      (pairBW : KhNatTrie (KhNatTrie ℕ)) (quadVec : KhVec65536 KhTargetQuadInfo)
      (qRem qm : ℕ)
      (inLCache inRCache : KhNatTrie (Option (KhVec4096 (List (ℕ × KhCobLinComb)))))
      (bCache : KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ))))
      (outRowsVec : KhVec65536 (List (ℕ × KhFrac))),
      khClosedPairLazy.quadEvalLoop TL hL_lo hL_hi TR mVec midLMap midRMap pairBW quadVec
        (khReifyPair khReifyVec16 khReifyTrie) (khReifyList (khReifyPair khReifyNat khReifyFrac))
        qRem qm inLCache inRCache bCache outRowsVec =
      khPairQuadEvalLoop TL hL_lo hL_hi TR mVec midLMap midRMap pairBW quadVec
        qRem qm inLCache inRCache bCache outRowsVec := by
    intro mVec midLMap midRMap pairBW quadVec qRem
    induction qRem with
    | zero =>
        intro qm inLCache inRCache bCache outRowsVec
        unfold khClosedPairLazy.quadEvalLoop khPairQuadEvalLoop
        rfl
    | succ qRem ih =>
        intro qm inLCache inRCache bCache outRowsVec
        unfold khClosedPairLazy.quadEvalLoop khPairQuadEvalLoop
        dsimp only
        cases Nat.beq qm 0
        · dsimp only
          rcases khPingBigNat (Nat.sub qm (Nat.shiftLeft 1 (khCtzBin 16 qm 0))) with _ | qm'
          · rfl
          · dsimp only
            rcases khVec65536Get quadVec (khCtzBin 16 qm 0) with ⟨a1, jL, b1, jR, tgtBList⟩
            dsimp only
            have h_finish : ∀ (rAccV2 : KhVec256 (KhNatTrie ℤ))
                (bCache2 : KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ))))
                (inLCache1 inRCache1 : KhNatTrie (Option (KhVec4096 (List (ℕ × KhCobLinComb))))),
                (match khClosedPairLazy.quadEvalLoop.storeTgtRows
                         (khReifyList (khReifyPair khReifyNat khReifyFrac)) rAccV2 tgtBList outRowsVec with
                 | some outRowsVec' =>
                     khClosedPairLazy.quadEvalLoop TL hL_lo hL_hi TR mVec midLMap midRMap pairBW quadVec
                       (khReifyPair khReifyVec16 khReifyTrie) (khReifyList (khReifyPair khReifyNat khReifyFrac))
                       qRem qm' inLCache1 inRCache1 bCache2 outRowsVec'
                 | none => none) =
                (match khPairStoreTgtRows rAccV2 tgtBList outRowsVec with
                 | some outRowsVec' =>
                     khPairQuadEvalLoop TL hL_lo hL_hi TR mVec midLMap midRMap pairBW quadVec
                       qRem qm' inLCache1 inRCache1 bCache2 outRowsVec'
                 | none => none) := by
              intro rAccV2 bCache2 inLCache1 inRCache1
              rw [h_storeRows]
              rcases khPairStoreTgtRows rAccV2 tgtBList outRowsVec with _ | outRowsVec'
              · rfl
              · exact ih _ _ _ _ _
            cases khIntLe hL_lo (Int.sub a1 1) && khIntLe (Int.add (Int.sub a1 1) 1) hL_hi
            · dsimp only
              cases (khTrieGetFast midRMap (khEncodeInt (Int.sub b1 1))).isSome
              · dsimp only; exact h_finish _ _ _ _
              · dsimp only
                rcases khTrieGetFast inRCache (khEncodeInt b1) with _ | (_ | vR)
                · dsimp only
                  rcases khBuildInDegVec (((khTrieGetFast midRMap (khEncodeInt b1)).getD (0, 0)).1)
                    (khGetDiff TR (Int.sub b1 1)) with _ | vR
                  · rfl
                  · dsimp only
                    rcases khStrictSetForceOpt (khReifyOpt khReifyVec16) inRCache (khEncodeInt b1) (some (some vR)) with _ | inRC'
                    · rfl
                    · dsimp only; exact h_finish _ _ _ _
                · rfl
                · dsimp only; exact h_finish _ _ _ _
            · dsimp only
              rcases khTrieGetFast inLCache (khEncodeInt a1) with _ | (_ | vL)
              · dsimp only
                rcases khBuildInDegVec (((khTrieGetFast midLMap (khEncodeInt a1)).getD (0, 0)).1)
                  (khGetDiff TL (Int.sub a1 1)) with _ | vL
                · rfl
                · dsimp only
                  rcases khStrictSetForceOpt (khReifyOpt khReifyVec16) inLCache (khEncodeInt a1) (some (some vL)) with _ | inLC'
                  · rfl
                  · dsimp only
                    cases (khTrieGetFast midRMap (khEncodeInt (Int.sub b1 1))).isSome
                    · dsimp only; exact h_finish _ _ _ _
                    · dsimp only
                      rcases khTrieGetFast inRCache (khEncodeInt b1) with _ | (_ | vR)
                      · dsimp only
                        rcases khBuildInDegVec (((khTrieGetFast midRMap (khEncodeInt b1)).getD (0, 0)).1)
                          (khGetDiff TR (Int.sub b1 1)) with _ | vR
                        · rfl
                        · dsimp only
                          rcases khStrictSetForceOpt (khReifyOpt khReifyVec16) inRCache (khEncodeInt b1) (some (some vR)) with _ | inRC'
                          · rfl
                          · dsimp only; exact h_finish _ _ _ _
                      · rfl
                      · dsimp only; exact h_finish _ _ _ _
              · rfl
              · dsimp only
                cases (khTrieGetFast midRMap (khEncodeInt (Int.sub b1 1))).isSome
                · dsimp only; exact h_finish _ _ _ _
                · dsimp only
                  rcases khTrieGetFast inRCache (khEncodeInt b1) with _ | (_ | vR)
                  · dsimp only
                    rcases khBuildInDegVec (((khTrieGetFast midRMap (khEncodeInt b1)).getD (0, 0)).1)
                      (khGetDiff TR (Int.sub b1 1)) with _ | vR
                    · rfl
                    · dsimp only
                      rcases khStrictSetForceOpt (khReifyOpt khReifyVec16) inRCache (khEncodeInt b1) (some (some vR)) with _ | inRC'
                      · rfl
                      · dsimp only; exact h_finish _ _ _ _
                  · rfl
                  · dsimp only; exact h_finish _ _ _ _
        · rfl

  unfold khClosedPairLazy
  dsimp only
  let degsL := TL.degs.filter (fun d => khIntLe hL_lo d.h && khIntLe d.h hL_hi)
  let degsR := TR.degs
  cases hInc : khIsStrictIncInt (degsL.map KhTangleDeg.h) && khIsStrictIncInt (degsR.map KhTangleDeg.h)
  · exact h_fb
  · obtain ⟨hIncL, hIncR⟩ := (Bool.and_eq_true _ _).mp hInc
    dsimp only
    rcases hIntern : khInternAttachLoop (degsL ++ degsR) 0 (khVec256Const []) .empty .empty with
      _ | ⟨nMs, mVec, mwDummy⟩
    · exact h_fb
    · dsimp only
      change KhLazyMatches
        (match khClosedPairLazy.dLoop (khPairLookupMid (khPairHashTbl nMs mVec)) degsL .empty,
               khClosedPairLazy.dLoop (khPairLookupMid (khPairHashTbl nMs mVec)) degsR .empty with
         | some midLMap, some midRMap => _
         | _, _ => fb) E
      rw [h_dLoop nMs mVec degsL .empty, h_dLoop nMs mVec degsR .empty]
      change KhLazyMatches
        (match khPairBuildMidFast nMs mVec degsL, khPairBuildMidFast nMs mVec degsR with
         | some midLMap, some midRMap => _
         | _, _ => fb) E
      rcases hMidL : khPairBuildMidFast nMs mVec degsL with _ | midLMap
      · exact h_fb
      · rcases hMidR : khPairBuildMidFast nMs mVec degsR with _ | midRMap
        · exact h_fb
        · dsimp only
          rw [h_cycVec nMs mVec nMs 0 (khVec256Const 0)]
          rcases hCyc : khPairBuildCycVec nMs mVec nMs 0 (khVec256Const 0) with _ | cycVec
          · exact h_fb
          · dsimp only
            have h_rfQ :
                khReifyPair khReifyInt
                  (khReifyPair khReifyNat
                    (khReifyPair khReifyInt
                      (khReifyPair khReifyNat
                        (khReifyList (khReifyPair khReifyNat khReifyNat))))) = khPairRfQ := rfl
            rw [h_rfQ, h_basisLLoop]
            rcases hBasis : khPairBasisLLoop q hMid midLMap midRMap cycVec degsR degsL 0 0 0 0 0 .empty
              (khVec65536Const (0, 0, 0, 0, [])) (khVec65536Const 0)
              (khVec65536Const (0, 0, 0, 0, [])) (khVec65536Const 0) with
              _ | ⟨n0, n1, n2, nQ1, nQ2, pairBW, quadVec1, gidToQ1, quadVec2, gidToQ2⟩
            · exact h_fb
            · dsimp only
              have hPre : KhLazyPrecompSpec TL hL_lo hL_hi TR q hMid nMs mVec midLMap midRMap
                  n0 n1 n2 nQ1 nQ2 pairBW quadVec1 gidToQ1 quadVec2 gidToQ2 :=
                kh_closed_pair_precomp_invariants hTF hCycEq hFound TL hL_lo hL_hi TR q hMid
                  nMs mVec mwDummy midLMap midRMap cycVec n0 n1 n2 nQ1 nQ2 pairBW
                  quadVec1 gidToQ1 quadVec2 gidToQ2
                  hIncL hIncR hIntern hMidL hMidR hCyc hBasis
              have hBatch := kh_closed_pair_eval_batch_eq hTF hBlkEq hFound TL hL_lo hL_hi TR q hMid
                nMs mVec midLMap midRMap n0 n1 n2 nQ1 nQ2 pairBW quadVec1 gidToQ1 quadVec2 gidToQ2
                hValidL hValidR hPre
              refine ⟨hPre.1, hPre.2.1, hPre.2.2.1, ?_, ?_⟩
              · intro js hjs
                have hIn := hBatch.1 js hjs
                unfold khPairEvalBatch at hIn
                dsimp only at hIn ⊢
                rw [h_quadEval]
                exact hIn
              · intro ks hks
                have hOut := hBatch.2 ks hks
                unfold khPairEvalBatch at hOut
                dsimp only at hOut ⊢
                rw [h_quadEval]
                exact hOut

