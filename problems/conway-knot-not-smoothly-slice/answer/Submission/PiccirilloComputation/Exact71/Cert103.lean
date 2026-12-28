import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert39
import Submission.PiccirilloComputation.Exact71.Cert102

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_exact71_d2_simd_hi : piccirilloCheck71D2Range 15000 5000 = true ∧
    piccirilloCheck71D2Range 20000 2500 = true ∧
    piccirilloCheck71D2Range 22500 2500 = true ∧
    piccirilloCheck71D2Range 25000 2377 = true :=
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
  have h_rangeOff_aux : ∀ (k lo : ℕ) (acc : List ℕ),
      khRangeOffsetAux k (Nat.add lo k) acc = (List.range k).map (lo + ·) ++ acc := by
    intro k
    induction k with
    | zero =>
        intro lo acc
        rfl
    | succ k ih =>
        intro lo acc
        unfold khRangeOffsetAux
        have hsub : Nat.sub (Nat.add lo (k + 1)) 1 = Nat.add lo k := by
          change (lo + (k + 1)) - 1 = lo + k
          omega
        dsimp only
        rw [hsub]
        cases hp : khReifyNat (Nat.add lo k) with
        | none =>
            change khRangeOffsetAux k (Nat.add lo k) ((lo + k) :: acc) = _
            rw [ih lo ((lo + k) :: acc), List.range_succ, List.map_append, List.map_singleton,
                List.append_assoc, List.singleton_append]
        | some p' =>
            have hp_eq : p' = Nat.add lo k := h_rNat (Nat.add lo k) p' hp
            rw [hp_eq]
            change khRangeOffsetAux k (Nat.add lo k) ((lo + k) :: acc) = _
            rw [ih lo ((lo + k) :: acc), List.range_succ, List.map_append, List.map_singleton,
                List.append_assoc, List.singleton_append]
  have h_rangeOff : ∀ lo len : ℕ, khRangeOffset lo len = (List.range len).map (lo + ·) := by
    intro lo len
    unfold khRangeOffset
    rw [h_rangeOff_aux len lo [], List.append_nil]
  have h_rangeOff_mem : ∀ {lo len x : ℕ}, x ∈ khRangeOffset lo len → x < lo + len := by
    intro lo len x hx
    rw [h_rangeOff, List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hi_lt : i < len := List.mem_range.mp hi
    omega
  have h_valid_filter :
      ∀ (TL : KhTangleComplex) (a0_sel : ℤ) (jL_lo jL_hi : ℕ),
        khValidDiffSrcBool TL = true →
        khValidDiffSrcBool (piccirilloD2Hi_FilterTargetBand TL a0_sel jL_lo jL_hi) = true := by
    intro TL a0_sel jL_lo jL_hi hV
    unfold khValidDiffSrcBool at hV ⊢
    unfold piccirilloD2Hi_FilterTargetBand
    dsimp only
    rw [List.all_eq_true] at hV ⊢
    intro d' hd'
    rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
    dsimp only
    cases hEq : khIntEq d.h a0_sel
    · rfl
    · rw [List.all_eq_true]
      intro e he
      exact List.all_eq_true.mp (hV d hd) e (List.mem_filter.mp he).1
  have h_intEq_iff : ∀ a b : ℤ, khIntEq a b = true ↔ a = b := by
    intro a b
    unfold khIntEq
    cases h : a - b with
    | ofNat n =>
        cases n with
        | zero =>
            have hab : a - b = 0 := h
            simp only [true_iff]
            omega
        | succ m =>
            have hab : a - b = ((m + 1 : ℕ) : ℤ) := h
            simp only [Bool.false_eq_true, false_iff]
            omega
    | negSucc n =>
        have hab : a - b = -((n : ℤ) + 1) := h
        simp only [Bool.false_eq_true, false_iff]
        omega
  have h_threeTerm_n2 :
      ∀ (TL : KhTangleComplex) (hL_lo hL_hi : ℤ) (TR : KhTangleComplex) (qTarget hMid : ℤ),
        (khClosedPairThreeTerm TL hL_lo hL_hi TR qTarget hMid).n2 =
          (khBuildPairPrecomp TL hL_lo hL_hi TR qTarget hMid).n2 :=
    fun _ _ _ _ _ _ => rfl
  have h_unpack_meta :
      ∀ (TL TR : KhTangleComplex),
        piccirilloD2Hi_MetaCertBool TL TR = true →
        let degsL := TL.degs.filter (fun d => khIntLe (-12) d.h && khIntLe d.h 4)
        let degsR := TR.degs
        ∃ (nMs : ℕ) (mVec : KhVec256 KhMatching) (mwDummy : KhNatTrie (ℕ × ℕ))
          (midLMap midRMap : KhNatTrie (ℕ × ℕ)) (cycVec : KhVec256 ℕ)
          (n0 n1 n2 nQ1 nQ2 : ℕ) (pairBW : KhNatTrie (KhNatTrie ℕ))
          (quadVec1 : KhVec65536 KhTargetQuadInfo) (gidToQ1 : KhVec65536 ℕ)
          (quadVec2 : KhVec65536 KhTargetQuadInfo) (gidToQ2 : KhVec65536 ℕ),
          khIsStrictIncInt (degsL.map KhTangleDeg.h) = true ∧
          khIsStrictIncInt (degsR.map KhTangleDeg.h) = true ∧
          khInternAttachLoop (degsL ++ degsR) 0 (khVec256Const []) .empty .empty =
            some (nMs, mVec, mwDummy) ∧
          khPairBuildMidFast nMs mVec degsL = some midLMap ∧
          khPairBuildMidFast nMs mVec degsR = some midRMap ∧
          khPairBuildCycVec nMs mVec nMs 0 (khVec256Const 0) = some cycVec ∧
          khPairBasisLLoop 7 1 midLMap midRMap cycVec degsR degsL 0 0 0 0 0 .empty
            (khVec65536Const (0, 0, 0, 0, [])) (khVec65536Const 0)
            (khVec65536Const (0, 0, 0, 0, [])) (khVec65536Const 0) =
            some (n0, n1, n2, nQ1, nQ2, pairBW, quadVec1, gidToQ1, quadVec2, gidToQ2) ∧
          n2 = 27377 ∧
          ∀ sp ∈ piccirilloD2Hi_Band2Specs ++ piccirilloD2Hi_Band3Specs,
            ∀ k ∈ khRangeOffset sp.1 sp.2.1,
              let q1 := khVec65536Get gidToQ2 k
              q1 ≠ 0 ∧
              let qInfo := khVec65536Get quadVec2 (Nat.sub q1 1)
              qInfo.1 = 4 ∧ sp.2.2.1 ≤ qInfo.2.1 ∧ qInfo.2.1 < sp.2.2.2 := by
    intro TL TR hM
    dsimp only
    unfold piccirilloD2Hi_MetaCertBool at hM
    dsimp only at hM
    cases hInc :
        khIsStrictIncInt ((TL.degs.filter (fun d => khIntLe (-12) d.h && khIntLe d.h 4)).map KhTangleDeg.h) &&
        khIsStrictIncInt (TR.degs.map KhTangleDeg.h)
    · rw [hInc] at hM; cases hM
    · rw [hInc] at hM; dsimp only at hM
      have ⟨hIncL, hIncR⟩ := (Bool.and_eq_true _ _).mp hInc
      cases hInt :
          khInternAttachLoop ((TL.degs.filter (fun d => khIntLe (-12) d.h && khIntLe d.h 4)) ++ TR.degs)
            0 (khVec256Const []) .empty .empty with
      | none => rw [hInt] at hM; cases hM
      | some pInt =>
          rcases pInt with ⟨nMs, mVec, mwDummy⟩
          rw [hInt] at hM; dsimp only at hM
          cases hMidL :
              khPairBuildMidFast nMs mVec (TL.degs.filter (fun d => khIntLe (-12) d.h && khIntLe d.h 4)) with
          | none => rw [hMidL] at hM; cases hM
          | some midLMap =>
              cases hMidR : khPairBuildMidFast nMs mVec TR.degs with
              | none => rw [hMidL, hMidR] at hM; cases hM
              | some midRMap =>
                  rw [hMidL, hMidR] at hM; dsimp only at hM
                  cases hCyc : khPairBuildCycVec nMs mVec nMs 0 (khVec256Const 0) with
                  | none => rw [hCyc] at hM; cases hM
                  | some cycVec =>
                      rw [hCyc] at hM; dsimp only at hM
                      cases hBas : khPairBasisLLoop 7 1 midLMap midRMap cycVec TR.degs
                        (TL.degs.filter (fun d => khIntLe (-12) d.h && khIntLe d.h 4)) 0 0 0 0 0 .empty
                        (khVec65536Const (0, 0, 0, 0, [])) (khVec65536Const 0)
                        (khVec65536Const (0, 0, 0, 0, [])) (khVec65536Const 0) with
                      | none => rw [hBas] at hM; cases hM
                      | some pBas =>
                          rcases pBas with ⟨n0, n1, n2, nQ1, nQ2, pairBW, quadVec1, gidToQ1, quadVec2, gidToQ2⟩
                          rw [hBas] at hM; dsimp only at hM
                          have ⟨hn2_b, hSpecs_b⟩ := (Bool.and_eq_true _ _).mp hM
                          have hn2 : n2 = 27377 := Nat.beq_eq.mp hn2_b
                          refine ⟨nMs, mVec, mwDummy, midLMap, midRMap, cycVec,
                            n0, n1, n2, nQ1, nQ2, pairBW, quadVec1, gidToQ1, quadVec2, gidToQ2,
                            hIncL, hIncR,
                            by first | rfl | exact hInt,
                            by first | rfl | exact hMidL,
                            by first | rfl | exact hMidR,
                            by first | rfl | exact hCyc,
                            by first | rfl | exact hBas,
                            hn2, ?_⟩
                          unfold piccirilloD2Hi_CheckSpecsInQuads at hSpecs_b
                          intro sp hsp k hk
                          rcases sp with ⟨lo, len, jL_lo, jL_hi⟩
                          have hsp_ok := List.all_eq_true.mp hSpecs_b (lo, len, jL_lo, jL_hi) hsp
                          dsimp only at hsp_ok ⊢
                          have hk_ok := List.all_eq_true.mp hsp_ok k hk
                          have ⟨hq1_b, hqInfo_b⟩ := (Bool.and_eq_true _ _).mp hk_ok
                          have hq1_ne : khVec65536Get gidToQ2 k ≠ 0 := by
                            intro h0
                            have hb0 : Nat.beq (khVec65536Get gidToQ2 k) 0 = true := Nat.beq_eq.mpr h0
                            rw [hb0] at hq1_b
                            cases hq1_b
                          refine ⟨hq1_ne, ?_⟩
                          rcases hQI : khVec65536Get quadVec2 (Nat.sub (khVec65536Get gidToQ2 k) 1) with
                            ⟨a1, jL, b1, jR, bl⟩
                          rw [hQI] at hqInfo_b
                          dsimp only at hqInfo_b ⊢
                          have ⟨h12, hjhi_b⟩ := (Bool.and_eq_true _ _).mp hqInfo_b
                          have ⟨ha1_b, hjlo_b⟩ := (Bool.and_eq_true _ _).mp h12
                          have ha1 : a1 = 4 := (h_intEq_iff a1 4).mp ha1_b
                          have hjlo : jL_lo ≤ jL := Nat.ble_eq.mp hjlo_b
                          have hjhi_le : Nat.add jL 1 ≤ jL_hi := Nat.ble_eq.mp hjhi_b
                          have hjhi : jL < jL_hi := Nat.lt_of_succ_le hjhi_le
                          exact ⟨ha1, hjlo, hjhi⟩
  have h_b2_bound : ∀ (lo len jL_lo jL_hi : ℕ),
      (lo, len, jL_lo, jL_hi) ∈ piccirilloD2Hi_Band2Specs → lo + len ≤ 27377 := by
    intro lo len jL_lo jL_hi hmem
    unfold piccirilloD2Hi_Band2Specs at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ |
      ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ |
      ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> decide
  have h_b3_bound : ∀ (lo len jL_lo jL_hi : ℕ),
      (lo, len, jL_lo, jL_hi) ∈ piccirilloD2Hi_Band3Specs → lo + len ≤ 27377 := by
    intro lo len jL_lo jL_hi hmem
    unfold piccirilloD2Hi_Band3Specs at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ |
      ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ |
      ⟨rfl, rfl, _, _⟩ <;> decide
  have h_glue :
      ∀ (TL5 TR5 : KhTangleComplex) (L71 : KhLazyThreeTerm),
        khClosedPairLazy TL5 (-12) 4 TR5 7 1 = L71 →
        piccirilloD2Hi_MetaCertBool TL5 TR5 = true →
        khValidDiffSrcBool TL5 = true →
        khValidDiffSrcBool TR5 = true →
        ∃ fOut : ℕ → List (ℕ × KhFrac),
          (∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → L71.evalOutRows ks = ks.map fOut) ∧
          (∀ (lo len jL_lo jL_hi : ℕ),
            (lo, len, jL_lo, jL_hi) ∈ piccirilloD2Hi_Band2Specs →
            (khClosedPairLazy (piccirilloD2Hi_FilterTargetBand TL5 3 jL_lo jL_hi)
              (-12) 4 TR5 7 1).evalOutRows (khRangeOffset lo len) =
              L71.evalOutRows (khRangeOffset lo len)) ∧
          (∀ (lo len jL_lo jL_hi : ℕ),
            (lo, len, jL_lo, jL_hi) ∈ piccirilloD2Hi_Band3Specs →
            (khClosedPairLazy (piccirilloD2Hi_FilterTargetBand TL5 3 jL_lo jL_hi)
              (-12) 4 TR5 7 1).evalOutRows (khRangeOffset lo len) =
              L71.evalOutRows (khRangeOffset lo len)) := by
    intro TL5 TR5 L71 hL71 hMeta hValidL hValidR
    obtain ⟨hTF, hUF⟩ := kh_trie_frac_and_uf_foundations
    obtain ⟨hCycEq, _⟩ := kh_cycles_and_closed_pair_block_fast_eq hUF
    have hFound : KhLazyPairFoundations := kh_lazy_pair_foundations_spec hTF
    obtain ⟨nMs, mVec, mwDummy, midLMap, midRMap, cycVec,
      n0, n1, n2, nQ1, nQ2, pairBW, quadVec1, gidToQ1, quadVec2, gidToQ2,
      hIncL, hIncR, hInt, hMidL, hMidR, hCyc, hBas, hn2, hSpecsOk⟩ :=
      h_unpack_meta TL5 TR5 hMeta
    have hPre : KhLazyPrecompSpec TL5 (-12) 4 TR5 7 1 nMs mVec midLMap midRMap
        n0 n1 n2 nQ1 nQ2 pairBW quadVec1 gidToQ1 quadVec2 gidToQ2 :=
      kh_closed_pair_precomp_invariants hTF hCycEq hFound TL5 (-12) 4 TR5 7 1
        nMs mVec mwDummy midLMap midRMap cycVec n0 n1 n2 nQ1 nQ2 pairBW
        quadVec1 gidToQ1 quadVec2 gidToQ2 hIncL hIncR hInt hMidL hMidR hCyc hBas
    let E71 := khClosedPairThreeTerm TL5 (-12) 4 TR5 7 1
    have hE71_n2 : E71.n2 = 27377 := by
      have h1 : E71.n2 = (khBuildPairPrecomp TL5 (-12) 4 TR5 7 1).n2 :=
        h_threeTerm_n2 TL5 (-12) 4 TR5 7 1
      have h2 : n2 = (khBuildPairPrecomp TL5 (-12) 4 TR5 7 1).n2 := hPre.2.2.1
      exact h1.trans (h2.symm.trans hn2)
    have hMatch71 : KhLazyMatches L71 E71 := by
      rw [← hL71]
      exact kh_closed_pair_lazy_matches_valid TL5 (-12) 4 TR5 7 1 hValidL hValidR
    have hOutMap71 :
        ∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) →
          L71.evalOutRows ks = ks.map (fun k => (khTrieGet E71.dOutByTgt k).getD []) := by
      intro ks hks
      exact hMatch71.2.2.2.2 ks (fun k hk => hE71_n2.symm ▸ hks k hk)
    have hBandEvalAll :
        ∀ (lo len jL_lo jL_hi : ℕ),
          (lo, len, jL_lo, jL_hi) ∈ piccirilloD2Hi_Band2Specs ++ piccirilloD2Hi_Band3Specs →
          lo + len ≤ 27377 →
          (khClosedPairLazy (piccirilloD2Hi_FilterTargetBand TL5 3 jL_lo jL_hi)
            (-12) 4 TR5 7 1).evalOutRows (khRangeOffset lo len) =
            L71.evalOutRows (khRangeOffset lo len) := by
      intro lo len jL_lo jL_hi hMem hBound
      let TL' := piccirilloD2Hi_FilterTargetBand TL5 3 jL_lo jL_hi
      let E' := khClosedPairThreeTerm TL' (-12) 4 TR5 7 1
      obtain ⟨hE'_n2_eq, hRowEq⟩ :=
        piccirillo_d2_hi_target_band_three_term_eq hTF TL5 (-12) 4 TR5 7 1 3 jL_lo jL_hi
          nMs mVec midLMap midRMap n0 n1 n2 nQ1 nQ2 pairBW
          quadVec1 gidToQ1 quadVec2 gidToQ2 hPre
      have hE'_n2 : E'.n2 = 27377 := hE'_n2_eq.trans hE71_n2
      have hValidL' : khValidDiffSrcBool TL' = true :=
        h_valid_filter TL5 3 jL_lo jL_hi hValidL
      have hMatch' : KhLazyMatches (khClosedPairLazy TL' (-12) 4 TR5 7 1) E' :=
        kh_closed_pair_lazy_matches_valid TL' (-12) 4 TR5 7 1 hValidL' hValidR
      have h_lt27377 : ∀ k ∈ khRangeOffset lo len, k < 27377 := by
        intro k hk
        exact Nat.lt_of_lt_of_le (h_rangeOff_mem hk) hBound
      rw [hMatch'.2.2.2.2 (khRangeOffset lo len) (fun k hk => hE'_n2.symm ▸ h_lt27377 k hk),
          hOutMap71 (khRangeOffset lo len) h_lt27377]
      apply List.map_congr_left
      intro k hk
      have hk_n2 : k < n2 := hn2.symm ▸ h_lt27377 k hk
      obtain ⟨hq1_ne, hq_a1, hq_lo, hq_hi⟩ := hSpecsOk (lo, len, jL_lo, jL_hi) hMem k hk
      have h31 : (3 : ℤ) + 1 = 4 := rfl
      exact hRowEq k hk_n2 hq1_ne (hq_a1.trans h31.symm) hq_lo hq_hi
    refine ⟨fun k => (khTrieGet E71.dOutByTgt k).getD [], hOutMap71, ?_, ?_⟩
    · intro lo len jL_lo jL_hi hmem
      exact hBandEvalAll lo len jL_lo jL_hi (List.mem_append_left _ hmem)
        (h_b2_bound lo len jL_lo jL_hi hmem)
    · intro lo len jL_lo jL_hi hmem
      exact hBandEvalAll lo len jL_lo jL_hi (List.mem_append_right _ hmem)
        (h_b3_bound lo len jL_lo jL_hi hmem)
  have h_range_eq :
      ∀ lo len : ℕ,
        piccirilloCheck71D2Range lo len = piccirilloD2Hi_CheckFastRange lo len :=
    fun lo len =>
      congrArg
        (fun p => piccirilloCheck71D2Opt p (piccirilloL71.evalOutRows (khRangeOffset lo len)))
        piccirillo_d2_lo_fast_pack_eq.symm
  have h_meta : piccirilloD2Hi_MetaCertBool piccirilloDecodedTL5 piccirilloDecodedTR5 = true :=
    piccirillo_d2_hi_meta_cert
  obtain ⟨hValidL71, hValidR71⟩ := piccirillo_d2_hi_valid_src
  obtain ⟨fOut71, hOutMap71, hBand2Eval, hBand3Eval⟩ :=
    h_glue piccirilloDecodedTL5 piccirilloDecodedTR5 piccirilloL71
      rfl h_meta hValidL71 hValidR71
  exact ⟨(h_range_eq 15000 5000).trans (piccirillo_d2_hi_band0 fOut71 hOutMap71),
         (h_range_eq 20000 2500).trans (piccirillo_d2_hi_band1 fOut71 hOutMap71),
         (h_range_eq 22500 2500).trans (piccirillo_d2_hi_band2 fOut71 hOutMap71 hBand2Eval),
         (h_range_eq 25000 2377).trans (piccirillo_d2_hi_band3 fOut71 hOutMap71 hBand3Eval)⟩

