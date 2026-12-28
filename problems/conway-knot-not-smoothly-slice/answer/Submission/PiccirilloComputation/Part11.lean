import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cpuc_ust_shf_label_bijection_and_dot_law : TrieAndFracSpec → BipartiteCobordismSpec → MatchingGenusSpec →
    ∀ (crs : PlanarDiagram) (cs : List Bool) (c : Crossing) (s : Bool),
      IsSubCheckerboard (crs ++ [c]) (cs ++ [s]) →
      CpucUstOrbitSpec crs cs →
      CpucUstOrbitSpec (crs ++ [c]) (cs ++ [s]) →
      CpucUstSmoothBridgeSpec crs c →
      CpucUstExtEvalSpec crs c ∧
      (∀ (D_sub : PlanarDiagram) (cs_sub : List Bool),
        IsSubCheckerboard D_sub cs_sub →
        CpucUstOrbitSpec D_sub cs_sub →
        CpucUstSurgerySpec D_sub →
        CpucUstDotLawSpec D_sub) :=
by
  intro hTF hCob hMG crs cs c s _ hOrbPrev hOrbNew hBridge
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPopEq, _⟩ := hTF

  
  
  
  have hNatBeq_true : ∀ a b : ℕ, Nat.beq a b = true ↔ a = b := fun _ _ => of_eq Nat.beq_eq
  have hNatBeq_false : ∀ a b : ℕ, Nat.beq a b = false ↔ a ≠ b := by
    intro a b
    rw [Bool.eq_false_iff, Ne, hNatBeq_true]
  have hBoolEqOfIff : ∀ x y : Bool, (x = true ↔ y = true) → x = y := by
    intro x y h
    cases x <;> cases y
    · rfl
    · exact h.mpr rfl
    · exact (h.mp rfl).symm
    · rfl

  have hMapRange_getD : ∀ (N : ℕ) (g : ℕ → Bool) (p : ℕ), p < N →
      ((List.range N).map g).getD p false = g p := by
    intro N g p hp
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp]
    rfl

  have hListBool_eq : ∀ {l₁ l₂ : List Bool},
      l₁.length = l₂.length →
      (∀ q < l₁.length, l₁.getD q false = l₂.getD q false) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ hlen _
        cases l₂ with
        | nil => rfl
        | cons _ _ => simp at hlen
    | cons a as ih =>
        intro l₂ hlen hpt
        cases l₂ with
        | nil => simp at hlen
        | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have h0 : a = b := hpt 0 (by simp)
            subst h0
            congr 1
            exact ih hlen (fun q hq => hpt (q + 1) (by simp; omega))

  have hGetD_take : ∀ (xs : List Bool) (k q : ℕ), q < k →
      (xs.take k).getD q false = xs.getD q false := by
    intro xs
    induction xs with
    | nil => intro _ _ _; simp
    | cons x xs ih =>
        intro k q hqk
        cases k with
        | zero => omega
        | succ k =>
            cases q with
            | zero => rfl
            | succ q => exact ih k q (by omega)

  have hCircle_mem_props : ∀ {D : PlanarDiagram} {cs_D : List Bool},
      CpucUstOrbitSpec D cs_D →
      ∀ {v : List Bool} {p q : ℕ}, v.length = D.length → p < 4 * D.length →
        q ∈ circleOfFlat D v p →
        q < 4 * D.length ∧
        p ∈ circleOfFlat D v q ∧
        (∀ x : ℕ, x ∈ circleOfFlat D v q ↔ x ∈ circleOfFlat D v p) := by
    intro D cs_D hO v p q hv hp hqp
    have hOv := hO.2.2.2.2.2.2.2 v hv
    have hq_lt : q < 4 * D.length := ((hOv.1 p hp).2.2.2.2.2.1 q hqp).1
    have h_sc_pq : sameCircleFlat D v p q = true := List.contains_iff_mem.mpr hqp
    have h_sc_qp : sameCircleFlat D v q p = true := by
      rw [hOv.2.1 q p hq_lt hp]
      exact h_sc_pq
    refine ⟨hq_lt, List.contains_iff_mem.mp h_sc_qp, fun x => ⟨fun hxq => ?_, fun hxp => ?_⟩⟩
    · exact List.contains_iff_mem.mp
        (hOv.2.2.1 p q x hp h_sc_pq (List.contains_iff_mem.mpr hxq))
    · exact List.contains_iff_mem.mp
        (hOv.2.2.1 q p x hq_lt h_sc_qp (List.contains_iff_mem.mpr hxp))

  have hOpen_false_iff : ∀ (D : PlanarDiagram) (v : List Bool) (p : ℕ),
      cpucIsOpenOrbit D v p = false ↔
        ∀ x ∈ circleOfFlat D v p, sigmaArcFlat D x ≠ x := by
    intro D v p
    unfold cpucIsOpenOrbit
    cases hb : (circleOfFlat D v p).all (fun x => !Nat.beq (sigmaArcFlat D x) x)
    · simp only [Bool.not_false, Bool.true_eq_false, false_iff]
      obtain ⟨x, hx, hnx⟩ := List.all_eq_false.mp hb
      intro hall
      cases h2 : Nat.beq (sigmaArcFlat D x) x
      · exact hnx (by simp [h2])
      · exact hall x hx ((hNatBeq_true _ _).mp h2)
    · simp only [Bool.not_true, true_iff]
      intro x hx
      have h1 := List.all_eq_true.mp hb x hx
      cases h2 : Nat.beq (sigmaArcFlat D x) x
      · exact (hNatBeq_false _ _).mp h2
      · rw [h2] at h1; cases h1

  have hOpen_true_iff : ∀ (D : PlanarDiagram) (v : List Bool) (p : ℕ),
      cpucIsOpenOrbit D v p = true ↔
        ∃ x ∈ circleOfFlat D v p, sigmaArcFlat D x = x := by
    intro D v p
    cases ho : cpucIsOpenOrbit D v p
    · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      exact (hOpen_false_iff D v p).mp ho
    · simp only [true_iff]
      by_contra hno
      push Not at hno
      have hf := (hOpen_false_iff D v p).mpr hno
      rw [ho] at hf
      cases hf

  have hOpen_congr : ∀ (D₁ D₂ : PlanarDiagram) (v₁ v₂ : List Bool) (p₁ p₂ : ℕ),
      (∀ x : ℕ, x ∈ circleOfFlat D₁ v₁ p₁ ↔ x ∈ circleOfFlat D₂ v₂ p₂) →
      (∀ x ∈ circleOfFlat D₁ v₁ p₁, sigmaArcFlat D₁ x = x ↔ sigmaArcFlat D₂ x = x) →
      cpucIsOpenOrbit D₁ v₁ p₁ = cpucIsOpenOrbit D₂ v₂ p₂ := by
    intro D₁ D₂ v₁ v₂ p₁ p₂ hmem hfix
    cases h1 : cpucIsOpenOrbit D₁ v₁ p₁ <;> cases h2 : cpucIsOpenOrbit D₂ v₂ p₂
    · rfl
    · exfalso
      obtain ⟨x, hx2, hfx2⟩ := (hOpen_true_iff D₂ v₂ p₂).mp h2
      have hx1 := (hmem x).mpr hx2
      exact (hOpen_false_iff D₁ v₁ p₁).mp h1 x hx1 ((hfix x hx1).mpr hfx2)
    · exfalso
      obtain ⟨x, hx1, hfx1⟩ := (hOpen_true_iff D₁ v₁ p₁).mp h1
      exact (hOpen_false_iff D₂ v₂ p₂).mp h2 x ((hmem x).mp hx1) ((hfix x hx1).mp hfx1)
    · rfl

  have hLbl_circle_const : ∀ {D : PlanarDiagram} {cs_D : List Bool},
      CpucUstOrbitSpec D cs_D →
      ∀ {v g : List Bool}, IsCpucSubLabeling D v g →
        ∀ {p x : ℕ}, p < 4 * D.length → x ∈ circleOfFlat D v p →
          g.getD x false = g.getD p false := by
    intro D cs_D hO v g hLbl p x hp hx
    let S : _root_.Set ℕ := {z : ℕ | g.getD z false = g.getD p false}
    have hMin := ((hO.2.2.2.2.2.2.2 v hLbl.1).1 p hp).2.2.2.2.2.2 S rfl
      (fun z hz hz_lt => by
        dsimp [S] at hz ⊢
        exact ⟨(hLbl.2.2.1 z hz_lt).1.trans hz, (hLbl.2.2.1 z hz_lt).2.trans hz⟩)
    exact hMin x hx

  have hLbl_open_false : ∀ {D : PlanarDiagram} {cs_D : List Bool},
      CpucUstOrbitSpec D cs_D →
      ∀ {v g : List Bool}, IsCpucSubLabeling D v g →
        ∀ {p : ℕ}, p < 4 * D.length → cpucIsOpenOrbit D v p = true →
          g.getD p false = false := by
    intro D cs_D hO v g hLbl p hp hop
    obtain ⟨x, hx, hfix⟩ := (hOpen_true_iff D v p).mp hop
    have hx_lt : x < 4 * D.length := (hCircle_mem_props hO hLbl.1 hp hx).1
    have hgx : g.getD x false = false := hLbl.2.2.2 x hx_lt hfix
    exact (hLbl_circle_const hO hLbl hp hx).symm.trans hgx

  
  
  
  let packBits (k : ℕ) (P : ℕ → Bool) : ℕ :=
    khSumNatList (((List.range k).filter P).map (fun i => 1 <<< i))

  have hKhSum_append : ∀ xs ys : List ℕ,
      khSumNatList (xs ++ ys) = khSumNatList xs + khSumNatList ys := by
    intro xs ys
    induction xs with
    | nil => simp [khSumNatList]
    | cons x xs ih =>
        simp only [List.cons_append, khSumNatList, ih, Nat.add_assoc]

  have hPackBits_succ : ∀ (k : ℕ) (P : ℕ → Bool),
      packBits (k + 1) P = packBits k P + (if P k then 2 ^ k else 0) := by
    intro k P
    dsimp [packBits]
    rw [List.range_succ, List.filter_append, List.map_append, hKhSum_append]
    cases hPk : P k <;> simp [List.filter, hPk, khSumNatList, Nat.one_shiftLeft]

  have hPackBits_lt : ∀ (k : ℕ) (P : ℕ → Bool), packBits k P < 2 ^ k := by
    intro k P
    induction k with
    | zero => simp [packBits, khSumNatList]
    | succ k ih =>
        rw [hPackBits_succ k P, pow_succ]
        cases P k <;> simp at * <;> omega

  have hKhTestBit_eq : ∀ m i : ℕ, khTestBit m i = Nat.beq ((m / 2 ^ i) % 2) 1 := by
    intro m i
    unfold khTestBit
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

  have hTestBit_add_pow : ∀ (a k c i : ℕ), i < k →
      khTestBit (a + 2 ^ k * c) i = khTestBit a i := by
    intro a k c i hik
    rw [hKhTestBit_eq, hKhTestBit_eq]
    have hk_eq : k = i + ((k - 1 - i) + 1) := by omega
    have hpow : 2 ^ k * c = 2 ^ i * ((2 ^ (k - 1 - i) * c) * 2) := by
      conv_lhs => rw [hk_eq, pow_add, pow_succ]
      ring
    have hpos : 0 < 2 ^ i := by positivity
    rw [hpow, Nat.add_mul_div_left a _ hpos]
    have hmod : (a / 2 ^ i + (2 ^ (k - 1 - i) * c) * 2) % 2 = (a / 2 ^ i) % 2 := by omega
    rw [hmod]

  have hTestBit_packBits : ∀ (k : ℕ) (P : ℕ → Bool) (i : ℕ), i < k →
      khTestBit (packBits k P) i = P i := by
    intro k P
    induction k with
    | zero => intro _ hi; omega
    | succ k ih =>
        intro i hi
        rw [hPackBits_succ k P]
        by_cases hik : i < k
        · cases hPk : P k
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            exact ih i hik
          · simp only [↓reduceIte]
            have h1 : packBits k P + 2 ^ k = packBits k P + 2 ^ k * 1 := by ring
            rw [h1, hTestBit_add_pow (packBits k P) k 1 i hik]
            exact ih i hik
        · have heq : i = k := by omega
          subst heq
          have ha_lt : packBits i P < 2 ^ i := hPackBits_lt i P
          have hdiv0 : packBits i P / 2 ^ i = 0 := Nat.div_eq_of_lt ha_lt
          have hpos : 0 < 2 ^ i := by positivity
          cases hPi : P i
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hKhTestBit_eq, hdiv0]
            rfl
          · simp only [↓reduceIte, hKhTestBit_eq, Nat.add_div_right _ hpos, hdiv0, zero_add]
            rfl

  have hPackBits_testBit : ∀ (k bits : ℕ), bits < 2 ^ k →
      packBits k (khTestBit bits) = bits := by
    intro k
    induction k with
    | zero =>
        intro bits hbits
        have hb0 : bits = 0 := by simpa using hbits
        subst hb0
        rfl
    | succ k ih =>
        intro bits hbits
        rw [pow_succ] at hbits
        set lo := bits % 2 ^ k
        set hi := bits / 2 ^ k
        have hpos : 0 < 2 ^ k := by positivity
        have hlo_lt : lo < 2 ^ k := Nat.mod_lt bits hpos
        have hbits_eq : lo + 2 ^ k * hi = bits := Nat.mod_add_div bits (2 ^ k)
        have hhi_lt : hi < 2 := by
          by_contra hge2
          have hge : 2 ^ k * 2 ≤ 2 ^ k * hi := Nat.mul_le_mul_left (2 ^ k) (by omega)
          omega
        have h_filt : (List.range k).filter (khTestBit bits) =
            (List.range k).filter (khTestBit lo) := by
          apply List.filter_congr
          intro i hi_mem
          exact (hbits_eq ▸ hTestBit_add_pow lo k hi i (List.mem_range.mp hi_mem))
        have h_pack_lo : packBits k (khTestBit bits) = lo := by
          dsimp [packBits]
          rw [h_filt]
          exact ih lo hlo_lt
        rw [hPackBits_succ k (khTestBit bits), h_pack_lo, hKhTestBit_eq]
        change lo + (if Nat.beq (hi % 2) 1 = true then 2 ^ k else 0) = bits
        cases h_hi : hi with
        | zero => rw [← hbits_eq, h_hi]; simp
        | succ hi1 =>
            cases h_hi1 : hi1 with
            | zero => rw [← hbits_eq, h_hi, h_hi1]; simp
            | succ hi2 =>
                exfalso
                rw [h_hi, h_hi1] at hhi_lt
                omega

  have hRangeSignSum : ∀ (k : ℕ) (P : ℕ → Bool),
      (∑ i ∈ Finset.range k, (if P i = true then (1 : ℤ) else -1)) =
        2 * (((List.range k).filter P).length : ℤ) - (k : ℤ) := by
    intro k P
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih, List.range_succ, List.filter_append]
        cases hPk : P k <;> simp [List.filter, hPk] <;> omega

  
  
  
  constructor
  · 
    
    
    let m := crs.length
    let crs' := crs ++ [c]
    let bPrev := subFrontier crs
    let kB := bPrev.length
    let nNodes := kB + 4
    let ι := cpucUstNodePort crs
    have hCrs'Len : crs'.length = m + 1 := by simp [crs', m]
    obtain ⟨_, _, hBr_ndLt, _, hBr_im, hBr_arcOld, _, _, _, _, _, _, _, _, _, hBr_main⟩ := hBridge

    have hSigmaRes_old : ∀ (v : List Bool) (res : Bool) (p : ℕ),
        v.length = m → p < 4 * m →
        sigmaResFlat (v ++ [res]) p = sigmaResFlat v p := by
      intro v res p hv hp
      unfold sigmaResFlat
      dsimp only
      have hdiv : p / 4 < v.length := by omega
      rw [List.getD_append v [res] false (p / 4) hdiv]

    
    have hExtPartition : ∀ (v f_prev : List Bool) (res : Bool) (bits : ℕ),
        v.length = m →
        let v' := v ++ [res]
        let sm := khSmoothCrossing bPrev (cpucSubMatching crs v) c res
        let lCnt := sm.loops.length
        let hdPort := fun i => ι ((sm.loops.getD i []).headD 0)
        let f' := cpucUstExtLabel crs c v f_prev res bits
        f'.length = 4 * (m + 1) ∧
        (∀ i < lCnt, hdPort i < 4 * (m + 1) ∧
          hdPort i ∈ circleOfFlat crs' v' (hdPort i) ∧
          cpucIsOpenOrbit crs' v' (hdPort i) = false) ∧
        (∀ i < lCnt, ∀ j < lCnt, ∀ p : ℕ,
          p ∈ circleOfFlat crs' v' (hdPort i) →
          p ∈ circleOfFlat crs' v' (hdPort j) → i = j) ∧
        (∀ p < 4 * m, cpucIsOpenOrbit crs v p = false → f'.getD p false = f_prev.getD p false) ∧
        (∀ i < lCnt, ∀ p ∈ circleOfFlat crs' v' (hdPort i), f'.getD p false = khTestBit bits i) ∧
        (∀ p < 4 * (m + 1), cpucIsOpenOrbit crs' v' p = true → f'.getD p false = false) ∧
        (∀ p < 4 * (m + 1),
          (p < 4 * m ∧ cpucIsOpenOrbit crs v p = false) ∨
          (∃ i < lCnt, p ∈ circleOfFlat crs' v' (hdPort i)) ∨
          cpucIsOpenOrbit crs' v' p = true) := by
      intro v f_prev res bits hv v' sm lCnt hdPort f'
      have hv' : v'.length = crs'.length := by simp [v', crs', hv, m]
      obtain ⟨_, _, _, hSm_closedOld, hSm_subBdry, hSm_eqvPort, _, hSm_loops, hSm_loopsDisj,
              hSm_ndOpen, _, _, _, _, _⟩ := hBr_main v res hv
      have hExtLen : f'.length = 4 * (m + 1) := by simp [f', cpucUstExtLabel, m]
      have hHdProps : ∀ i < lCnt,
          hdPort i < 4 * (m + 1) ∧
          hdPort i ∈ circleOfFlat crs' v' (hdPort i) ∧
          cpucIsOpenOrbit crs' v' (hdPort i) = false ∧
          (∃ nd_ge, 4 * m ≤ nd_ge ∧ nd_ge ∈ circleOfFlat crs' v' (hdPort i)) := by
        intro i hi
        obtain ⟨hNeNil, _, hNdIn, ⟨nd_i, hnd_mem, hnd_ge⟩, hEqvIff, hClosedI⟩ := hSm_loops i hi
        have hHdMem : (sm.loops.getD i []).headD 0 ∈ sm.loops.getD i [] := by
          cases hL : sm.loops.getD i [] with
          | nil => exact absurd hL hNeNil
          | cons a as => simp
        have hHdLtN : (sm.loops.getD i []).headD 0 < nNodes := (hNdIn _ hHdMem).1
        have hHdPortLt : hdPort i < 4 * (m + 1) := (hBr_ndLt _ hHdLtN).1
        have hHdPortLt' : hdPort i < 4 * crs'.length := by rw [hCrs'Len]; exact hHdPortLt
        have hHdSelf : hdPort i ∈ circleOfFlat crs' v' (hdPort i) :=
          ((hOrbNew.2.2.2.2.2.2.2 v' hv').1 (hdPort i) hHdPortLt').2.2.2.2.1
        have hndLtN : nd_i < nNodes := (hNdIn nd_i hnd_mem).1
        have hEqv : _ := (hEqvIff nd_i hndLtN).mp hnd_mem
        have hIotaMem : ι nd_i ∈ circleOfFlat crs' v' (hdPort i) :=
          (hSm_eqvPort _ hHdLtN nd_i hndLtN).mpr hEqv
        have hIotaGe : 4 * m ≤ ι nd_i := by
          dsimp [ι, cpucUstNodePort]
          have hnlt : ¬(nd_i < (subFrontier crs).length) := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnlt)]
          dsimp [m]
          omega
        exact ⟨hHdPortLt, hHdSelf, hClosedI, ⟨ι nd_i, hIotaGe, hIotaMem⟩⟩
      have hDisjAB : ∀ p < 4 * m, cpucIsOpenOrbit crs v p = false →
          ∀ i < lCnt, p ∉ circleOfFlat crs' v' (hdPort i) := by
        intro p hp ho i hi hp_in
        obtain ⟨hHdLt, _, _, ⟨q_ge, hq_ge, hq_in⟩⟩ := hHdProps i hi
        have hHdLt' : hdPort i < 4 * crs'.length := by rw [hCrs'Len]; exact hHdLt
        have hmem_eq := (hCircle_mem_props hOrbNew hv' hHdLt' hp_in).2.2
        have hq_in_p : q_ge ∈ circleOfFlat crs' v' p := (hmem_eq q_ge).mpr hq_in
        have hq_in_old : q_ge ∈ circleOfFlat crs v p :=
          ((hSm_closedOld p hp ho).1 q_ge).mp hq_in_p
        have hq_lt : q_ge < 4 * m :=
          (((hOrbPrev.2.2.2.2.2.2.2 v hv).1 p hp).2.2.2.2.2.1 q_ge hq_in_old).1
        omega
      have hUniqB : ∀ i < lCnt, ∀ j < lCnt, ∀ p : ℕ,
          p ∈ circleOfFlat crs' v' (hdPort i) →
          p ∈ circleOfFlat crs' v' (hdPort j) → i = j := by
        intro i hi j hj p hpi hpj
        by_contra hij
        have hHi : hdPort i < 4 * crs'.length := by rw [hCrs'Len]; exact (hHdProps i hi).1
        have hHj : hdPort j < 4 * crs'.length := by rw [hCrs'Len]; exact (hHdProps j hj).1
        have hp_eq := (hCircle_mem_props hOrbNew hv' hHj hpj).2
        have hj_in_p : hdPort j ∈ circleOfFlat crs' v' p := hp_eq.1
        have hj_in_i : hdPort j ∈ circleOfFlat crs' v' (hdPort i) :=
          ((hCircle_mem_props hOrbNew hv' hHi hpi).2.2 (hdPort j)).mp hj_in_p
        have hsc_true : sameCircleFlat crs' v' (hdPort i) (hdPort j) = true :=
          List.contains_iff_mem.mpr hj_in_i
        have hsc_false := hSm_loopsDisj i hi j hj hij
        rw [hsc_true] at hsc_false
        cases hsc_false
      have hDisjBC : ∀ i < lCnt, ∀ p ∈ circleOfFlat crs' v' (hdPort i),
          cpucIsOpenOrbit crs' v' p = false := by
        intro i hi p hpi
        have hHi : hdPort i < 4 * crs'.length := by rw [hCrs'Len]; exact (hHdProps i hi).1
        have hmem_eq := (hCircle_mem_props hOrbNew hv' hHi hpi).2.2
        rw [hOpen_congr crs' crs' v' v' p (hdPort i) hmem_eq (fun _ _ => Iff.rfl)]
        exact (hHdProps i hi).2.2.1
      have hEvalA : ∀ p < 4 * m, cpucIsOpenOrbit crs v p = false →
          f'.getD p false = f_prev.getD p false := by
        intro p hp ho
        have hp' : p < 4 * (m + 1) := by omega
        dsimp [f', cpucUstExtLabel]
        rw [hMapRange_getD (4 * (m + 1)) _ p hp']
        have hcond : (decide (p < 4 * m) && !cpucIsOpenOrbit crs v p) = true := by
          simp [decide_eq_true hp, ho]
        rw [hcond]
        rfl
      have hEvalB : ∀ i < lCnt, ∀ p ∈ circleOfFlat crs' v' (hdPort i),
          f'.getD p false = khTestBit bits i := by
        intro i hi p hpi
        have hHi : hdPort i < 4 * crs'.length := by rw [hCrs'Len]; exact (hHdProps i hi).1
        have hp_lt' : p < 4 * crs'.length := (hCircle_mem_props hOrbNew hv' hHi hpi).1
        have hp_lt : p < 4 * (m + 1) := by rw [← hCrs'Len]; exact hp_lt'
        dsimp [f', cpucUstExtLabel]
        rw [hMapRange_getD (4 * (m + 1)) _ p hp_lt]
        have hcond : (decide (p < 4 * m) && !cpucIsOpenOrbit crs v p) = false := by
          by_cases hp4 : p < 4 * m
          · cases ho : cpucIsOpenOrbit crs v p
            · exact absurd hpi (hDisjAB p hp4 ho i hi)
            · simp
          · simp [hp4]
        rw [hcond]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hFind : (List.range lCnt).find? (fun j => sameCircleFlat crs' v' (hdPort j) p) with
        | none =>
            exfalso
            have hn := List.find?_eq_none.mp hFind i (List.mem_range.mpr hi)
            exact hn (List.contains_iff_mem.mpr hpi)
        | some j =>
            have hj_lt : j < lCnt := List.mem_range.mp (List.mem_of_find?_eq_some hFind)
            have hpred := List.find?_some hFind
            have hpj : p ∈ circleOfFlat crs' v' (hdPort j) := List.contains_iff_mem.mp hpred
            have hji : j = i := hUniqB j hj_lt i hi p hpj hpi
            rw [hji]
      have hEvalC : ∀ p < 4 * (m + 1), cpucIsOpenOrbit crs' v' p = true →
          f'.getD p false = false := by
        intro p hp ho'
        dsimp [f', cpucUstExtLabel]
        rw [hMapRange_getD (4 * (m + 1)) _ p hp]
        have hcond : (decide (p < 4 * m) && !cpucIsOpenOrbit crs v p) = false := by
          by_cases hp4 : p < 4 * m
          · cases ho : cpucIsOpenOrbit crs v p
            · have hf := (hSm_closedOld p hp4 ho).2
              rw [ho'] at hf; cases hf
            · simp
          · simp [hp4]
        rw [hcond]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hFind : (List.range lCnt).find? (fun j => sameCircleFlat crs' v' (hdPort j) p) with
        | none => rfl
        | some j =>
            exfalso
            have hj_lt : j < lCnt := List.mem_range.mp (List.mem_of_find?_eq_some hFind)
            have hpred := List.find?_some hFind
            have hpj : p ∈ circleOfFlat crs' v' (hdPort j) := List.contains_iff_mem.mp hpred
            have hf := hDisjBC j hj_lt p hpj
            rw [ho'] at hf; cases hf
      have hTri : ∀ p < 4 * (m + 1),
          (p < 4 * m ∧ cpucIsOpenOrbit crs v p = false) ∨
          (∃ i < lCnt, p ∈ circleOfFlat crs' v' (hdPort i)) ∨
          cpucIsOpenOrbit crs' v' p = true := by
        intro p hp
        by_cases hA : p < 4 * m ∧ cpucIsOpenOrbit crs v p = false
        · exact Or.inl hA
        · right
          have hHasNd : ∃ nd < nNodes, p ∈ circleOfFlat crs' v' (ι nd) := by
            by_cases hp4 : p < 4 * m
            · have ho_true : cpucIsOpenOrbit crs v p = true := by
                cases ho : cpucIsOpenOrbit crs v p
                · exact absurd ⟨hp4, ho⟩ hA
                · rfl
              obtain ⟨x, hx_in, hx_fix⟩ := (hOpen_true_iff crs v p).mp ho_true
              have hx_props := hCircle_mem_props hOrbPrev hv hp4 hx_in
              have hx_lt4 : x < 4 * (m + 1) := by have := hx_props.1; omega
              obtain ⟨nd, hnd_ltN, hnd_eq⟩ := (hBr_im x hx_lt4).mpr (Or.inr hx_fix)
              have hnd_ltKB : nd < kB := by
                by_contra hnlt
                have hge : 4 * m ≤ cpucUstNodePort crs nd := by
                  unfold cpucUstNodePort
                  have hnb : ¬(nd < (subFrontier crs).length) := by dsimp [kB, bPrev] at hnlt; omega
                  rw [ite_eq_right_iff.mpr (fun h => absurd h hnb)]
                  dsimp [m]; omega
                rw [hnd_eq] at hge
                have := hx_props.1
                omega
              have hp_in_x : p ∈ circleOfFlat crs v (ι nd) := by
                dsimp [ι]; rw [hnd_eq]; exact hx_props.2.1
              exact ⟨nd, hnd_ltN, hSm_subBdry nd hnd_ltKB p hp_in_x⟩
            · obtain ⟨nd, hnd_ltN, hnd_eq⟩ := (hBr_im p hp).mpr (Or.inl (by omega))
              have hp_lt' : p < 4 * crs'.length := by rw [hCrs'Len]; exact hp
              have hp_self : p ∈ circleOfFlat crs' v' p :=
                ((hOrbNew.2.2.2.2.2.2.2 v' hv').1 p hp_lt').2.2.2.2.1
              exact ⟨nd, hnd_ltN, hnd_eq.symm ▸ hp_self⟩
          obtain ⟨nd, hnd_ltN, hp_in_nd⟩ := hHasNd
          have hIotaLt' : ι nd < 4 * crs'.length := by
            rw [hCrs'Len]; exact (hBr_ndLt nd hnd_ltN).1
          cases hnd_op : cpucIsOpenOrbit crs' v' (ι nd)
          · left
            obtain ⟨i, hi_lt, hnd_in_loop⟩ := ((hSm_ndOpen nd hnd_ltN).1).mp hnd_op
            obtain ⟨hNeNil, _, hNdIn, _, hEqvIff, _⟩ := hSm_loops i hi_lt
            have hHdMem : (sm.loops.getD i []).headD 0 ∈ sm.loops.getD i [] := by
              cases hL : sm.loops.getD i [] with
              | nil => exact absurd hL hNeNil
              | cons a as => simp
            have hHdLtN : (sm.loops.getD i []).headD 0 < nNodes := (hNdIn _ hHdMem).1
            have hEqv := (hEqvIff nd hnd_ltN).mp hnd_in_loop
            have hnd_in_hd : ι nd ∈ circleOfFlat crs' v' (hdPort i) :=
              (hSm_eqvPort _ hHdLtN nd hnd_ltN).mpr hEqv
            have hHi : hdPort i < 4 * crs'.length := by rw [hCrs'Len]; exact (hHdProps i hi_lt).1
            have hp_in_hd : p ∈ circleOfFlat crs' v' (hdPort i) :=
              ((hCircle_mem_props hOrbNew hv' hHi hnd_in_hd).2.2 p).mp hp_in_nd
            exact ⟨i, hi_lt, hp_in_hd⟩
          · right
            have hmem_eq := (hCircle_mem_props hOrbNew hv' hIotaLt' hp_in_nd).2.2
            rw [hOpen_congr crs' crs' v' v' p (ι nd) hmem_eq (fun _ _ => Iff.rfl)]
            exact hnd_op
      exact ⟨hExtLen, fun i hi => ⟨(hHdProps i hi).1, (hHdProps i hi).2.1, (hHdProps i hi).2.2.1⟩,
             hUniqB, hEvalA, hEvalB, hEvalC, hTri⟩

    constructor
    · 
      intro v f_prev res bits hLblPrev sm hBitsLt
      let lCnt := sm.loops.length
      let hdPort := fun i => ι ((sm.loops.getD i []).headD 0)
      let v' := v ++ [res]
      let f' := cpucUstExtLabel crs c v f_prev res bits
      have hv : v.length = m := hLblPrev.1
      have hv' : v'.length = crs'.length := by simp [v', crs', hv, m]
      obtain ⟨hExtLen, hHdProps, _, hEvalA, hEvalB, hEvalC, hTri⟩ :=
        hExtPartition v f_prev res bits hv
      obtain ⟨hSm_mNew, _, _, _, _, _, _, _, _, _, hSm_ndOld, hSm_ndNew, hSm_repOld, hSm_repNew,
              hSm_loopRep⟩ := hBr_main v res hv

      
      have hLblNew : IsCpucSubLabeling crs' v' f' := by
        refine ⟨hv', by rw [hCrs'Len]; exact hExtLen, ?_, ?_⟩
        · intro p hp'
          have hp : p < 4 * (m + 1) := by rw [← hCrs'Len]; exact hp'
          rcases hTri p hp with ⟨hp4, ho⟩ | ⟨i, hi, hpi⟩ | ho'
          · have h_nfix : sigmaArcFlat crs p ≠ p := by
              have hp_in : p ∈ circleOfFlat crs v p :=
                ((hOrbPrev.2.2.2.2.2.2.2 v hv).1 p hp4).2.2.2.2.1
              exact (hOpen_false_iff crs v p).mp ho p hp_in
            have harc_eq : sigmaArcFlat crs' p = sigmaArcFlat crs p := hBr_arcOld p hp4 h_nfix
            have hres_eq : sigmaResFlat v' p = sigmaResFlat v p := hSigmaRes_old v res p hv hp4
            have hp_orb := ((hOrbPrev.2.2.2.2.2.2.2 v hv).1 p hp4).2.2.2.2.2.1
            have harc_in : sigmaArcFlat crs p ∈ circleOfFlat crs v p :=
              (hp_orb p ((hOrbPrev.2.2.2.2.2.2.2 v hv).1 p hp4).2.2.2.2.1).2.1
            have hres_in : sigmaResFlat v p ∈ circleOfFlat crs v p :=
              (hp_orb p ((hOrbPrev.2.2.2.2.2.2.2 v hv).1 p hp4).2.2.2.2.1).2.2
            have harc_props := hCircle_mem_props hOrbPrev hv hp4 harc_in
            have hres_props := hCircle_mem_props hOrbPrev hv hp4 hres_in
            have ho_arc : cpucIsOpenOrbit crs v (sigmaArcFlat crs p) = false := by
              rw [hOpen_congr crs crs v v _ p harc_props.2.2 (fun _ _ => Iff.rfl)]; exact ho
            have ho_res : cpucIsOpenOrbit crs v (sigmaResFlat v p) = false := by
              rw [hOpen_congr crs crs v v _ p hres_props.2.2 (fun _ _ => Iff.rfl)]; exact ho
            rw [harc_eq, hres_eq, hEvalA _ harc_props.1 ho_arc, hEvalA _ hres_props.1 ho_res,
                hEvalA p hp4 ho]
            exact hLblPrev.2.2.1 p hp4
          · have hHi : hdPort i < 4 * crs'.length := by rw [hCrs'Len]; exact (hHdProps i hi).1
            have h_orb := ((hOrbNew.2.2.2.2.2.2.2 v' hv').1 (hdPort i) hHi).2.2.2.2.2.1 p hpi
            rw [hEvalB i hi _ h_orb.2.1, hEvalB i hi _ h_orb.2.2, hEvalB i hi p hpi]
            exact ⟨rfl, rfl⟩
          · have hp_orb := ((hOrbNew.2.2.2.2.2.2.2 v' hv').1 p hp').2.2.2.2.2.1 p
              ((hOrbNew.2.2.2.2.2.2.2 v' hv').1 p hp').2.2.2.2.1
            have harc_props := hCircle_mem_props hOrbNew hv' hp' hp_orb.2.1
            have hres_props := hCircle_mem_props hOrbNew hv' hp' hp_orb.2.2
            have ho_arc : cpucIsOpenOrbit crs' v' (sigmaArcFlat crs' p) = true := by
              rw [hOpen_congr crs' crs' v' v' _ p harc_props.2.2 (fun _ _ => Iff.rfl)]; exact ho'
            have ho_res : cpucIsOpenOrbit crs' v' (sigmaResFlat v' p) = true := by
              rw [hOpen_congr crs' crs' v' v' _ p hres_props.2.2 (fun _ _ => Iff.rfl)]; exact ho'
            have harc_lt : sigmaArcFlat crs' p < 4 * (m + 1) := by rw [← hCrs'Len]; exact harc_props.1
            have hres_lt : sigmaResFlat v' p < 4 * (m + 1) := by rw [← hCrs'Len]; exact hres_props.1
            rw [hEvalC _ harc_lt ho_arc, hEvalC _ hres_lt ho_res, hEvalC p hp ho']
            exact ⟨rfl, rfl⟩
        · intro p hp' hfix
          have hp : p < 4 * (m + 1) := by rw [← hCrs'Len]; exact hp'
          have hp_self : p ∈ circleOfFlat crs' v' p :=
            ((hOrbNew.2.2.2.2.2.2.2 v' hv').1 p hp').2.2.2.2.1
          have ho' : cpucIsOpenOrbit crs' v' p = true :=
            (hOpen_true_iff crs' v' p).mpr ⟨p, hp_self, hfix⟩
          exact hEvalC p hp ho'

      
      have hHomEq : leeHomGrading crs' v' =
          leeHomGrading crs v + (if res then (if c.2.2.2.2 then 1 else 0) else (if c.2.2.2.2 then 0 else -1)) := by
        unfold leeHomGrading numNegCrossings crossingIsPos
        simp only [crs', v', List.filter_append]
        cases hres : res <;> cases hpos : c.2.2.2.2 <;>
          simp only [List.filter, List.length_append, List.length_cons, List.length_nil,
            hpos, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> ring

      
      have hProjSub : cpucUstProjSubLabel crs v f' = f_prev := by
        apply hListBool_eq
        · simp [cpucUstProjSubLabel, hLblPrev.2.1]
        · intro q hq
          have hq4 : q < 4 * m := by simpa [cpucUstProjSubLabel] using hq
          dsimp [cpucUstProjSubLabel]
          rw [hMapRange_getD (4 * m) _ q hq4]
          cases ho : cpucIsOpenOrbit crs v q
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact hEvalA q hq4 ho
          · simp only [↓reduceIte]
            exact (hLbl_open_false hOrbPrev hLblPrev hq4 ho).symm

      
      have hBitsPow : bits < 2 ^ lCnt := by simpa [Nat.one_shiftLeft] using hBitsLt
      have hProjBits : cpucUstProjBits crs c v' f' = bits := by
        have hTake : v'.take m = v := by
          dsimp [v']
          rw [List.take_append_of_le_length (le_of_eq hv.symm), ← hv, List.take_length]
        have hGetDm : v'.getD m false = res := by
          dsimp [v']
          rw [List.getD_append_right v [res] false m (le_of_eq hv), hv, Nat.sub_self]
          rfl
        unfold cpucUstProjBits
        dsimp only
        rw [hTake, hGetDm]
        have hFilt : (List.range lCnt).filter (fun i => f'.getD (hdPort i) false) =
            (List.range lCnt).filter (khTestBit bits) := by
          apply List.filter_congr
          intro i hi_mem
          have hi : i < lCnt := List.mem_range.mp hi_mem
          exact hEvalB i hi (hdPort i) (hHdProps i hi).2.1
        change khSumNatList (((List.range lCnt).filter (fun i => f'.getD (hdPort i) false)).map
          (fun i => 1 <<< i)) = bits
        rw [hFilt]
        exact hPackBits_testBit lCnt bits hBitsPow

      
      have hSubQEq : cpucSubQ crs' v' f' =
          cpucSubQ crs v f_prev +
          (if res then (if c.2.2.2.2 then 2 else -1) else (if c.2.2.2.2 then 1 else -2)) +
          2 * (khPopcount bits : ℤ) - (lCnt : ℤ) := by
        let R_old := cpucIntCircleReps crs v
        let R_new := cpucIntCircleReps crs' v'
        let gOld : ℕ → ℤ := fun p => if f_prev.getD p false then 1 else -1
        let gNew : ℕ → ℤ := fun p => if f'.getD p false then 1 else -1
        have hSubFin : R_old.toFinset ⊆ R_new.toFinset := by
          intro x hx
          exact List.mem_toFinset.mpr (hSm_repOld x (List.mem_toFinset.mp hx)).1
        have hSumOldEq : ∑ x ∈ R_old.toFinset, gNew x = ∑ x ∈ R_old.toFinset, gOld x := by
          apply Finset.sum_congr rfl
          intro x hx
          have hx_mem : x ∈ R_old := List.mem_toFinset.mp hx
          obtain ⟨hx_rep, hx_all⟩ := List.mem_filter.mp hx_mem
          have hx_lt : x < 4 * m := (hOrbPrev.2.2.2.2.2.2.2 v hv).2.2.2.2.1 x hx_rep
          have hx_cl : cpucIsOpenOrbit crs v x = false := by
            unfold cpucIsOpenOrbit
            rw [hx_all]; rfl
          dsimp [gNew, gOld]
          rw [hEvalA x hx_lt hx_cl]
        have hSumDiffEq : ∑ x ∈ R_new.toFinset \ R_old.toFinset, gNew x =
            ∑ i ∈ Finset.range lCnt, (if khTestBit bits i = true then (1 : ℤ) else -1) := by
          symm
          apply Finset.sum_bij (fun i hi => Classical.choose (hSm_loopRep i (Finset.mem_range.mp hi)))
          · intro i hi
            have hspec := Classical.choose_spec (hSm_loopRep i (Finset.mem_range.mp hi))
            exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hspec.1,
              fun h_in => hspec.2.1 (List.mem_toFinset.mp h_in)⟩
          · intro i₁ hi₁ i₂ hi₂ heq
            have hs₁ := (Classical.choose_spec (hSm_loopRep i₁ (Finset.mem_range.mp hi₁))).2.2
            have hs₂ := (Classical.choose_spec (hSm_loopRep i₂ (Finset.mem_range.mp hi₂))).2.2
            rw [heq] at hs₁
            exact (hExtPartition v f_prev res bits hv).2.2.1
              i₁ (Finset.mem_range.mp hi₁) i₂ (Finset.mem_range.mp hi₂) _
              (List.contains_iff_mem.mp hs₁) (List.contains_iff_mem.mp hs₂)
          · intro b hb
            obtain ⟨hb_new_f, hb_not_old_f⟩ := Finset.mem_sdiff.mp hb
            have hb_new : b ∈ R_new := List.mem_toFinset.mp hb_new_f
            have hb_not_old : b ∉ R_old := fun h => hb_not_old_f (List.mem_toFinset.mpr h)
            obtain ⟨i, hi_lt, hsc_b⟩ := hSm_repNew b hb_new hb_not_old
            refine ⟨i, Finset.mem_range.mpr hi_lt, ?_⟩
            have hspec := Classical.choose_spec (hSm_loopRep i hi_lt)
            let ri := Classical.choose (hSm_loopRep i hi_lt)
            have hHi : hdPort i < 4 * crs'.length := by rw [hCrs'Len]; exact (hHdProps i hi_lt).1
            have hri_in : ri ∈ circleOfFlat crs' v' (hdPort i) := List.contains_iff_mem.mp hspec.2.2
            have hb_in : b ∈ circleOfFlat crs' v' (hdPort i) := List.contains_iff_mem.mp hsc_b
            have hb_in_ri : b ∈ circleOfFlat crs' v' ri :=
              ((hCircle_mem_props hOrbNew hv' hHi hri_in).2.2 b).mpr hb_in
            have hri_rep : ri ∈ circleRepsFlat crs' v' := (List.mem_filter.mp hspec.1).1
            have hb_rep : b ∈ circleRepsFlat crs' v' := (List.mem_filter.mp hb_new).1
            by_contra hne
            have hf := (hOrbNew.2.2.2.2.2.2.2 v' hv').2.2.2.2.2.1 ri hri_rep b hb_rep hne
            have hsc_rib : sameCircleFlat (crs ++ [c]) v' ri b = true :=
              List.contains_iff_mem.mpr hb_in_ri
            rw [hsc_rib] at hf
            cases hf
          · intro i hi
            have hi_lt : i < lCnt := Finset.mem_range.mp hi
            have hspec := Classical.choose_spec (hSm_loopRep i hi_lt)
            dsimp [gNew]
            rw [hEvalB i hi_lt _ (List.contains_iff_mem.mp hspec.2.2)]
        have hCircleSumEq : (R_new.map gNew).sum =
            (R_old.map gOld).sum + 2 * (khPopcount bits : ℤ) - (lCnt : ℤ) := by
          rw [← List.sum_toFinset gNew hSm_ndNew, ← List.sum_toFinset gOld hSm_ndOld,
              ← Finset.sum_sdiff hSubFin, hSumOldEq, hSumDiffEq,
              hRangeSignSum lCnt (khTestBit bits), ← hPopEq lCnt bits hBitsLt]
          ring
        unfold cpucSubQ numPosCrossings numNegCrossings crossingIsPos
        change (R_new.map gNew).sum + (((v ++ [res]).filter (fun b => b)).length : ℤ) +
            (((crs ++ [c]).filter (fun x => x.2.2.2.2)).length : ℤ) -
            2 * (((crs ++ [c]).filter (fun x => !x.2.2.2.2)).length : ℤ) =
          (R_old.map gOld).sum + ((v.filter (fun b => b)).length : ℤ) +
            ((crs.filter (fun x => x.2.2.2.2)).length : ℤ) -
            2 * ((crs.filter (fun x => !x.2.2.2.2)).length : ℤ) +
            (if res then (if c.2.2.2.2 then 2 else -1) else (if c.2.2.2.2 then 1 else -2)) +
            2 * (khPopcount bits : ℤ) - (lCnt : ℤ)
        rw [hCircleSumEq]
        cases hres : res <;> cases hpos : c.2.2.2.2 <;>
          simp only [List.filter_append, List.filter, List.length_append, List.length_cons,
            List.length_nil, hpos, Bool.not_true, Bool.not_false, Bool.false_eq_true,
            ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> ring

      exact ⟨hLblNew, hHomEq, hSm_mNew, hSubQEq, hProjSub, hProjBits, hEvalA, hEvalB⟩

    · 
      intro v' f' hLbl'
      let v := v'.take m
      let res := v'.getD m false
      let f_prev := cpucUstProjSubLabel crs v f'
      let bits := cpucUstProjBits crs c v' f'
      let sm := khSmoothCrossing bPrev (cpucSubMatching crs v) c res
      let lCnt := sm.loops.length
      let hdPort := fun i => ι ((sm.loops.getD i []).headD 0)
      have hv'Len : v'.length = m + 1 := by rw [← hCrs'Len]; exact hLbl'.1
      have hv : v.length = m := List.length_take_of_le (by omega)
      have hv'Eq : v' = v ++ [res] := by
        apply hListBool_eq
        · simp [hv'Len, hv]
        · intro q hq
          rw [hv'Len] at hq
          by_cases hqm : q < m
          · rw [List.getD_append v [res] false q (by omega)]
            exact (hGetD_take v' m q hqm).symm
          · have hq_eq : q = m := by omega
            subst hq_eq
            rw [List.getD_append_right v [res] false m (le_of_eq hv), hv, Nat.sub_self]
            rfl

      
      have hLblPrev : IsCpucSubLabeling crs v f_prev := by
        refine ⟨hv, by simp [f_prev, cpucUstProjSubLabel], ?_, ?_⟩
        · intro p hp
          have hp' : p < 4 * crs'.length := by rw [hCrs'Len]; omega
          have hp_orb := ((hOrbPrev.2.2.2.2.2.2.2 v hv).1 p hp).2.2.2.2.2.1 p
            ((hOrbPrev.2.2.2.2.2.2.2 v hv).1 p hp).2.2.2.2.1
          have harc_props := hCircle_mem_props hOrbPrev hv hp hp_orb.2.1
          have hres_props := hCircle_mem_props hOrbPrev hv hp hp_orb.2.2
          have ho_arc : cpucIsOpenOrbit crs v (sigmaArcFlat crs p) = cpucIsOpenOrbit crs v p :=
            hOpen_congr crs crs v v _ p harc_props.2.2 (fun _ _ => Iff.rfl)
          have ho_res : cpucIsOpenOrbit crs v (sigmaResFlat v p) = cpucIsOpenOrbit crs v p :=
            hOpen_congr crs crs v v _ p hres_props.2.2 (fun _ _ => Iff.rfl)
          dsimp [f_prev, cpucUstProjSubLabel]
          rw [hMapRange_getD (4 * m) _ _ harc_props.1,
              hMapRange_getD (4 * m) _ _ hres_props.1,
              hMapRange_getD (4 * m) _ p hp, ho_arc, ho_res]
          cases ho : cpucIsOpenOrbit crs v p
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have h_nfix : sigmaArcFlat crs p ≠ p :=
              (hOpen_false_iff crs v p).mp ho p ((hOrbPrev.2.2.2.2.2.2.2 v hv).1 p hp).2.2.2.2.1
            have harc_eq : sigmaArcFlat crs' p = sigmaArcFlat crs p := hBr_arcOld p hp h_nfix
            have hres_eq : sigmaResFlat v' p = sigmaResFlat v p := by
              rw [hv'Eq]; exact hSigmaRes_old v res p hv hp
            rw [← harc_eq, ← hres_eq]
            exact hLbl'.2.2.1 p hp'
          · simp only [↓reduceIte, and_self]
        · intro p hp hfix
          have ho : cpucIsOpenOrbit crs v p = true :=
            (hOpen_true_iff crs v p).mpr
              ⟨p, ((hOrbPrev.2.2.2.2.2.2.2 v hv).1 p hp).2.2.2.2.1, hfix⟩
          dsimp [f_prev, cpucUstProjSubLabel]
          rw [hMapRange_getD (4 * m) _ p hp, ho]
          rfl

      
      have hBitsLt : bits < (1 <<< lCnt) := by
        rw [Nat.one_shiftLeft]
        exact hPackBits_lt lCnt (fun i => f'.getD (hdPort i) false)

      
      have hExtInv : cpucUstExtLabel crs c v f_prev res bits = f' := by
        obtain ⟨hExtLen, hHdProps, _, hEvalA, hEvalB, hEvalC, hTri⟩ :=
          hExtPartition v f_prev res bits hv
        have hf'Len : f'.length = 4 * (m + 1) := by rw [← hCrs'Len]; exact hLbl'.2.1
        apply hListBool_eq (hExtLen.trans hf'Len.symm)
        intro p hp_len
        rw [hExtLen] at hp_len
        rcases hTri p hp_len with ⟨hp4, ho⟩ | ⟨i, hi, hpi⟩ | ho'
        · rw [hEvalA p hp4 ho]
          dsimp [f_prev, cpucUstProjSubLabel]
          rw [hMapRange_getD (4 * m) _ p hp4, ho]
          rfl
        · rw [hEvalB i hi p hpi]
          have hBitI : khTestBit bits i = f'.getD (hdPort i) false :=
            hTestBit_packBits lCnt (fun j => f'.getD (hdPort j) false) i hi
          rw [hBitI]
          have hHi : hdPort i < 4 * crs'.length := by rw [hCrs'Len]; exact (hHdProps i hi).1
          have hpi' : p ∈ circleOfFlat crs' v' (hdPort i) := by rw [hv'Eq]; exact hpi
          exact (hLbl_circle_const hOrbNew hLbl' hHi hpi').symm
        · rw [hEvalC p hp_len ho']
          have hp' : p < 4 * crs'.length := by rw [hCrs'Len]; exact hp_len
          have ho'' : cpucIsOpenOrbit crs' v' p = true := by rw [hv'Eq]; exact ho'
          exact (hLbl_open_false hOrbNew hLbl' hp' ho'').symm

      exact ⟨hv'Eq, hLblPrev, hBitsLt, hExtInv⟩

  · 
    
    
    intro D_sub cs_sub hSubD hOrbD hSurgD
    let n := D_sub.length
    let B := subFrontier D_sub
    let col := subFrontierCol D_sub cs_sub
    intro w g0 w' g1 r mMask hLbl0 hLbl1 hr hwr hw'
    let p0 := 4 * r
    let p1 := 4 * r + 1
    let p2 := 4 * r + 2
    let negBefore := ((D_sub.take r).filter (fun x => !crossingIsPos x)).length
    let onesBefore := ((w.take r).filter (fun b => b)).length
    let sgn : ℤ := if (onesBefore + negBefore) % 2 == 0 then 1 else -1
    let M0 := cpucSubMatching D_sub w
    let M1 := cpucSubMatching D_sub w'
    let c01 := khCyclesOfMatchings M0 M1
    let D_act := cpucUstActDots D_sub w g0 w' g1 r

    have hwLen : w.length = n := hLbl0.1
    have hw'Len : w'.length = n := hLbl1.1
    have hp0_lt : p0 < 4 * n := by dsimp [p0]; omega
    have hp1_lt : p1 < 4 * n := by dsimp [p1]; omega
    have hp2_lt : p2 < 4 * n := by dsimp [p2]; omega

    have hp0_self_w : p0 ∈ circleOfFlat D_sub w p0 :=
      ((hOrbD.2.2.2.2.2.2.2 w hwLen).1 p0 hp0_lt).2.2.2.2.1
    have hp2_self_w : p2 ∈ circleOfFlat D_sub w p2 :=
      ((hOrbD.2.2.2.2.2.2.2 w hwLen).1 p2 hp2_lt).2.2.2.2.1
    have hp0_self_w' : p0 ∈ circleOfFlat D_sub w' p0 :=
      ((hOrbD.2.2.2.2.2.2.2 w' hw'Len).1 p0 hp0_lt).2.2.2.2.1
    have hp1_self_w' : p1 ∈ circleOfFlat D_sub w' p1 :=
      ((hOrbD.2.2.2.2.2.2.2 w' hw'Len).1 p1 hp1_lt).2.2.2.2.1

    have hp1_in_p0 : p1 ∈ circleOfFlat D_sub w p0 := by
      have hres_p0 : sigmaResFlat w p0 = p1 := by
        unfold sigmaResFlat
        have hdiv : (4 * r) / 4 = r := by omega
        have hmod : (4 * r) % 4 = 0 := by omega
        simp only [p0, p1, hdiv, hmod, hwr, Bool.false_eq_true, ↓reduceIte]
      have h_in := (((hOrbD.2.2.2.2.2.2.2 w hwLen).1 p0 hp0_lt).2.2.2.2.2.1 p0 hp0_self_w).2.2
      rw [hres_p0] at h_in
      exact h_in

    obtain ⟨hSurg_pass, hSurg_diff, hSurg_same⟩ := hSurgD w r hwLen hr hwr
    rw [← hw'] at hSurg_pass hSurg_diff hSurg_same

    
    have hPass_props : ∀ q < 4 * n,
        q ∉ circleOfFlat D_sub w p0 → q ∉ circleOfFlat D_sub w p2 →
        (∀ x : ℕ, x ∈ circleOfFlat D_sub w' q ↔ x ∈ circleOfFlat D_sub w q) ∧
        cpucIsOpenOrbit D_sub w' q = cpucIsOpenOrbit D_sub w q ∧
        q ∉ circleOfFlat D_sub w' p0 ∧
        q ∉ circleOfFlat D_sub w' p1 := by
      intro q hq hq0 hq2
      have hmem := hSurg_pass q hq hq0 hq2
      have hop : cpucIsOpenOrbit D_sub w' q = cpucIsOpenOrbit D_sub w q :=
        hOpen_congr D_sub D_sub w' w q q hmem (fun _ _ => Iff.rfl)
      have hnq0' : q ∉ circleOfFlat D_sub w' p0 := by
        intro hq_in
        have hp0_in_q' : p0 ∈ circleOfFlat D_sub w' q :=
          (hCircle_mem_props hOrbD hw'Len hp0_lt hq_in).2.1
        have hp0_in_q : p0 ∈ circleOfFlat D_sub w q := (hmem p0).mp hp0_in_q'
        exact hq0 (hCircle_mem_props hOrbD hwLen hq hp0_in_q).2.1
      have hnq1' : q ∉ circleOfFlat D_sub w' p1 := by
        intro hq_in
        have hp1_in_q' : p1 ∈ circleOfFlat D_sub w' q :=
          (hCircle_mem_props hOrbD hw'Len hp1_lt hq_in).2.1
        have hp1_in_q : p1 ∈ circleOfFlat D_sub w q := (hmem p1).mp hp1_in_q'
        have hq_in_p1 : q ∈ circleOfFlat D_sub w p1 :=
          (hCircle_mem_props hOrbD hwLen hq hp1_in_q).2.1
        have hq_in_p0 : q ∈ circleOfFlat D_sub w p0 :=
          ((hCircle_mem_props hOrbD hwLen hp0_lt hp1_in_p0).2.2 q).mp hq_in_p1
        exact hq0 hq_in_p0
      exact ⟨hmem, hop, hnq0', hnq1'⟩

    have hSetLbl_len : ∀ (C : List ℕ) (b : Bool) (f : List Bool),
        (setCircleLabelFlat n C b f).length = 4 * n := by
      intro C b f; simp [setCircleLabelFlat]

    have hSetLbl_getD : ∀ (C : List ℕ) (b : Bool) (f : List Bool) (q : ℕ), q < 4 * n →
        (setCircleLabelFlat n C b f).getD q false =
          if C.contains q then b else f.getD q false := by
      intro C b f q hq
      unfold setCircleLabelFlat
      exact hMapRange_getD (4 * n) _ q hq

    have hGuardFalse : (!(r < n) || w.getD r false || !(w' == w.set r true)) = false := by
      have h1 : decide (r < n) = true := decide_eq_true hr
      have h2 : (w' == w.set r true) = true := beq_iff_eq.mpr hw'
      rw [hwr, h2]
      simp [h1]

    
    have hFullPass : CpucUstPassiveAgree D_sub w g0 g1 r →
        ∀ q < 4 * n, q ∉ circleOfFlat D_sub w p0 → q ∉ circleOfFlat D_sub w p2 →
          g1.getD q false = g0.getD q false := by
      intro hPass q hq hq0 hq2
      cases ho : cpucIsOpenOrbit D_sub w q
      · exact hPass q hq ho hq0 hq2
      · have ho' : cpucIsOpenOrbit D_sub w' q = true := by
          rw [(hPass_props q hq hq0 hq2).2.1]; exact ho
        rw [hLbl_open_false hOrbD hLbl1 hq ho', hLbl_open_false hOrbD hLbl0 hq ho]

    refine ⟨?_, ?_, ?_⟩
    · 
      
      
      intro hNotPass
      unfold CpucUstPassiveAgree at hNotPass
      push Not at hNotPass
      obtain ⟨q, hq_lt, hq_cl, hq0, hq2, hq_neq⟩ := hNotPass
      obtain ⟨_, _, hnq0', hnq1'⟩ := hPass_props q hq_lt hq0 hq2
      have hContain_false : ∀ C : List ℕ,
          (C = circleOfFlat D_sub w' p0 ∨ C = circleOfFlat D_sub w' p1) →
          C.contains q = false := by
        intro C hC
        rw [Bool.eq_false_iff, Ne, List.contains_iff_mem]
        rcases hC with rfl | rfl
        · exact hnq0'
        · exact hnq1'
      have hNe_g0 : (g1 == g0) = false :=
        beq_eq_false_iff_ne.mpr (fun heq => hq_neq (congrArg (fun l => l.getD q false) heq))
      have hNe_set1 : ∀ (C : List ℕ) (b : Bool),
          (C = circleOfFlat D_sub w' p0 ∨ C = circleOfFlat D_sub w' p1) →
          (g1 == setCircleLabelFlat n C b g0) = false := by
        intro C b hC
        apply beq_eq_false_iff_ne.mpr
        intro heq
        have hval := congrArg (fun l => l.getD q false) heq
        rw [hSetLbl_getD C b g0 q hq_lt, hContain_false C hC] at hval
        exact hq_neq hval
      have hNe_set2 : ∀ (C₁ C₂ : List ℕ) (b₁ b₂ : Bool),
          (C₁ = circleOfFlat D_sub w' p0 ∨ C₁ = circleOfFlat D_sub w' p1) →
          (C₂ = circleOfFlat D_sub w' p0 ∨ C₂ = circleOfFlat D_sub w' p1) →
          (g1 == setCircleLabelFlat n C₁ b₁ (setCircleLabelFlat n C₂ b₂ g0)) = false := by
        intro C₁ C₂ b₁ b₂ hC₁ hC₂
        apply beq_eq_false_iff_ne.mpr
        intro heq
        have hval := congrArg (fun l => l.getD q false) heq
        rw [hSetLbl_getD C₁ b₁ _ q hq_lt, hContain_false C₁ hC₁] at hval
        simp only [Bool.false_eq_true, ↓reduceIte] at hval
        rw [hSetLbl_getD C₂ b₂ g0 q hq_lt, hContain_false C₂ hC₂] at hval
        simp only [Bool.false_eq_true, ↓reduceIte] at hval
        exact hq_neq hval
      unfold cpucSubEdgeCoeff
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h => by rw [hGuardFalse] at h; cases h)]
      dsimp only [n, p0, p1] at hNe_set1 hNe_set2
      cases hsame : sameCircleFlat D_sub w p0 p2
      · simp only [Bool.not_false, ↓reduceIte]
        rw [hNe_set1 _ (g0.getD (4 * r) false && g0.getD (4 * r + 2) false) (Or.inl rfl),
            hNe_set1 _ false (Or.inl rfl), hNe_g0]
        cases cpucIsOpenOrbit D_sub w (4 * r) <;> cases cpucIsOpenOrbit D_sub w (4 * r + 2) <;>
          simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and,
                     Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases cpucIsOpenOrbit D_sub w (4 * r)
        · simp only [Bool.not_false, ↓reduceIte]
          cases Nat.beq mMask 0
          · rfl
          · cases g0.getD (4 * r) false <;>
              simp only [Bool.false_eq_true, ↓reduceIte,
                hNe_set2 _ _ _ _ (Or.inl rfl) (Or.inr rfl)] <;> rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases cpucIsOpenOrbit D_sub w' (4 * r)
          · simp only [Bool.not_false, ↓reduceIte,
              hNe_set2 _ _ _ _ (Or.inr rfl) (Or.inl rfl), Bool.false_and, Bool.false_eq_true]
            rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              hNe_set2 _ _ _ _ (Or.inl rfl) (Or.inr rfl), Bool.false_and]
            rfl

    · 
      
      
      intro hPass ho0 ho2
      have hFP := hFullPass hPass
      unfold cpucSubEdgeCoeff
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h => by rw [hGuardFalse] at h; cases h)]
      cases hsame : sameCircleFlat D_sub w p0 p2
      · 
        have hcm_iff : ∀ x : ℕ, x ∈ circleOfFlat D_sub w' p0 ↔
            x ∈ circleOfFlat D_sub w p0 ∨ x ∈ circleOfFlat D_sub w p2 :=
          ((hSurg_diff hsame).1 (by simp [ho0, ho2])).2
        have ho0' : cpucIsOpenOrbit D_sub w' p0 = false := by
          rw [hOpen_false_iff]
          intro x hx
          rcases (hcm_iff x).mp hx with hx0 | hx2
          · exact (hOpen_false_iff D_sub w p0).mp ho0 x hx0
          · exact (hOpen_false_iff D_sub w p2).mp ho2 x hx2
        let b0 := g0.getD p0 false
        let b2 := g0.getD p2 false
        let cm := circleOfFlat D_sub w' p0
        have hOutEq_iff : (g1 == setCircleLabelFlat n cm (b0 && b2) g0) = true ↔
            g1.getD p0 false = (b0 && b2) := by
          rw [beq_iff_eq]
          constructor
          · intro heq
            have hv := congrArg (fun l => l.getD p0 false) heq
            rw [hSetLbl_getD cm (b0 && b2) g0 p0 hp0_lt,
                List.contains_iff_mem.mpr hp0_self_w'] at hv
            simpa using hv
          · intro hp0_val
            apply hListBool_eq (hLbl1.2.1.trans (hSetLbl_len cm (b0 && b2) g0).symm)
            intro q hq
            have hq_lt : q < 4 * n := by rw [← hLbl1.2.1]; exact hq
            rw [hSetLbl_getD cm (b0 && b2) g0 q hq_lt]
            cases hc : cm.contains q
            · have hq_not_cm : q ∉ cm := fun hm => by
                rw [List.contains_iff_mem.mpr hm] at hc; cases hc
              have hq_not : ¬(q ∈ circleOfFlat D_sub w p0 ∨ q ∈ circleOfFlat D_sub w p2) :=
                fun hor => hq_not_cm ((hcm_iff q).mpr hor)
              exact hFP q hq_lt (fun h0 => hq_not (Or.inl h0)) (fun h2 => hq_not (Or.inr h2))
            · have hq_in_cm : q ∈ cm := List.contains_iff_mem.mp hc
              exact (hLbl_circle_const hOrbD hLbl1 hp0_lt hq_in_cm).trans hp0_val
        simp only [Bool.not_false, ↓reduceIte]
        rw [ho0, ho2]
        simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
        have hDact_eq : cpucUstActDots D_sub w g0 w' g1 r =
            (if !b0 then 1 else 0) + (if !b2 then 1 else 0) +
            (if g1.getD p0 false then 1 else 0) := by
          unfold cpucUstActDots
          dsimp only
          change (if !cpucIsOpenOrbit D_sub w (4 * r) && !b0 then 1 else 0) +
              (if !sameCircleFlat D_sub w p0 p2 && !cpucIsOpenOrbit D_sub w (4 * r + 2) && !b2 then 1 else 0) +
              (if !cpucIsOpenOrbit D_sub w' p0 && g1.getD p0 false then 1 else 0) +
              (if sameCircleFlat D_sub w p0 p2 && !cpucIsOpenOrbit D_sub w' p1 && g1.getD p1 false then 1 else 0) = _
          rw [ho0, ho2, hsame, ho0']
          simp
        rw [hDact_eq]
        dsimp only [b0, b2, n, cm, p0, p2] at hOutEq_iff ⊢
        have hOut_bool :
            (g1 == setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r))
              (g0.getD (4 * r) false && g0.getD (4 * r + 2) false) g0) =
            (g1.getD (4 * r) false == (g0.getD (4 * r) false && g0.getD (4 * r + 2) false)) :=
          hBoolEqOfIff _ _ (hOutEq_iff.trans beq_iff_eq.symm)
        by_cases hm0 : mMask = 0
        · subst hm0
          simp only [Nat.beq_refl, Bool.and_true, and_true]
          rw [hOut_bool]
          have hM1_bool : ∀ (x0 x2 y0 : Bool) (val : ℤ),
              (if ((x0 || x2) && (y0 == (x0 && x2))) = true then val else 0) =
                if (if !x0 then 1 else 0) + (if !x2 then 1 else 0) + (if y0 then 1 else 0) = 1
                then val else 0 := by
            intro x0 x2 y0 val
            cases x0 <;> cases x2 <;> cases y0 <;> simp
          exact hM1_bool (g0.getD (4 * r) false) (g0.getD (4 * r + 2) false) (g1.getD (4 * r) false) _
        · have hmb : Nat.beq mMask 0 = false := (hNatBeq_false _ _).mpr hm0
          rw [hmb]; simp [hm0]

      · 
        obtain ⟨_, hDisj12, hSplit, hClosedBoth, _⟩ := hSurg_same hsame
        obtain ⟨ho0', ho1'⟩ := hClosedBoth ho0
        let c1 := circleOfFlat D_sub w' p0
        let c2 := circleOfFlat D_sub w' p1
        have hp2_eq_p0 : ∀ x : ℕ, x ∈ circleOfFlat D_sub w p2 ↔ x ∈ circleOfFlat D_sub w p0 :=
          (hCircle_mem_props hOrbD hwLen hp0_lt (List.contains_iff_mem.mp hsame)).2.2
        have hc12_disj : ∀ x : ℕ, x ∈ c1 → x ∉ c2 := by
          intro x hx1 hx2
          have hp1_in_x := (hCircle_mem_props hOrbD hw'Len hp1_lt hx2).2.1
          have hp1_in_p0' := ((hCircle_mem_props hOrbD hw'Len hp0_lt hx1).2.2 p1).mp hp1_in_x
          have hsc : sameCircleFlat D_sub w' (4 * r) (4 * r + 1) = true :=
            List.contains_iff_mem.mpr hp1_in_p0'
          rw [hsc] at hDisj12
          cases hDisj12
        have hOut2_iff : ∀ u0 u1 : Bool,
            (g1 == setCircleLabelFlat n c1 u0 (setCircleLabelFlat n c2 u1 g0)) = true ↔
              (g1.getD p0 false = u0 ∧ g1.getD p1 false = u1) := by
          intro u0 u1
          rw [beq_iff_eq]
          constructor
          · intro heq
            have hv0 := congrArg (fun l => l.getD p0 false) heq
            rw [hSetLbl_getD c1 u0 _ p0 hp0_lt,
                List.contains_iff_mem.mpr hp0_self_w'] at hv0
            simp only [↓reduceIte] at hv0
            have hv1 := congrArg (fun l => l.getD p1 false) heq
            have hnp1_c1 : c1.contains p1 = false := by
              rw [Bool.eq_false_iff, Ne, List.contains_iff_mem]
              exact fun hm => hc12_disj p1 hm hp1_self_w'
            rw [hSetLbl_getD c1 u0 _ p1 hp1_lt, hnp1_c1] at hv1
            simp only [Bool.false_eq_true, ↓reduceIte] at hv1
            rw [hSetLbl_getD c2 u1 g0 p1 hp1_lt,
                List.contains_iff_mem.mpr hp1_self_w'] at hv1
            simp only [↓reduceIte] at hv1
            exact ⟨hv0, hv1⟩
          · rintro ⟨hu0, hu1⟩
            apply hListBool_eq (hLbl1.2.1.trans (hSetLbl_len c1 u0 _).symm)
            intro q hq
            have hq_lt : q < 4 * n := by rw [← hLbl1.2.1]; exact hq
            rw [hSetLbl_getD c1 u0 _ q hq_lt]
            cases hc1 : c1.contains q
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hSetLbl_getD c2 u1 g0 q hq_lt]
              cases hc2 : c2.contains q
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hq_not1 : q ∉ c1 := fun hm => by
                  rw [List.contains_iff_mem.mpr hm] at hc1; cases hc1
                have hq_not2 : q ∉ c2 := fun hm => by
                  rw [List.contains_iff_mem.mpr hm] at hc2; cases hc2
                have hq_not_p0 : q ∉ circleOfFlat D_sub w p0 :=
                  fun hm => (hSplit q).mp hm |>.elim hq_not1 hq_not2
                have hq_not_p2 : q ∉ circleOfFlat D_sub w p2 :=
                  fun hm => hq_not_p0 ((hp2_eq_p0 q).mp hm)
                exact hFP q hq_lt hq_not_p0 hq_not_p2
              · simp only [↓reduceIte]
                exact (hLbl_circle_const hOrbD hLbl1 hp1_lt (List.contains_iff_mem.mp hc2)).trans hu1
            · simp only [↓reduceIte]
              exact (hLbl_circle_const hOrbD hLbl1 hp0_lt (List.contains_iff_mem.mp hc1)).trans hu0
        have hOut2_bool : ∀ u0 u1 : Bool,
            (g1 == setCircleLabelFlat n c1 u0 (setCircleLabelFlat n c2 u1 g0)) =
              ((g1.getD p0 false == u0) && (g1.getD p1 false == u1)) := by
          intro u0 u1
          apply hBoolEqOfIff
          rw [hOut2_iff u0 u1, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [ho0]
        simp only [Bool.not_false, ↓reduceIte]
        have hDact_eq : cpucUstActDots D_sub w g0 w' g1 r =
            (if !g0.getD (4 * r) false then 1 else 0) +
            (if g1.getD (4 * r) false then 1 else 0) +
            (if g1.getD (4 * r + 1) false then 1 else 0) := by
          unfold cpucUstActDots
          dsimp only
          change (if !cpucIsOpenOrbit D_sub w (4 * r) && !g0.getD (4 * r) false then 1 else 0) +
              (if !sameCircleFlat D_sub w p0 p2 && !cpucIsOpenOrbit D_sub w (4 * r + 2) && !g0.getD (4 * r + 2) false then 1 else 0) +
              (if !cpucIsOpenOrbit D_sub w' (4 * r) && g1.getD (4 * r) false then 1 else 0) +
              (if sameCircleFlat D_sub w p0 p2 && !cpucIsOpenOrbit D_sub w' (4 * r + 1) && g1.getD (4 * r + 1) false then 1 else 0) = _
          rw [ho0, hsame, ho0', ho1']
          simp
        rw [hDact_eq]
        dsimp only [n, c1, c2, p0, p1] at hOut2_bool
        by_cases hm0 : mMask = 0
        · subst hm0
          simp only [Nat.beq_refl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, and_true]
          rw [hOut2_bool true false, hOut2_bool false true, hOut2_bool false false]
          have hS1_bool : ∀ (x0 y0 y1 : Bool) (val : ℤ),
              (if x0 = true then
                (if ((y0 == true) && (y1 == false)) = true then val else 0) +
                (if ((y0 == false) && (y1 == true)) = true then val else 0)
              else
                if ((y0 == false) && (y1 == false)) = true then val else 0) =
              if (if !x0 then 1 else 0) + (if y0 then 1 else 0) + (if y1 then 1 else 0) = 1
              then val else 0 := by
            intro x0 y0 y1 val
            cases x0 <;> cases y0 <;> cases y1 <;> simp
          exact hS1_bool (g0.getD (4 * r) false) (g1.getD (4 * r) false) (g1.getD (4 * r + 1) false) _
        · have hmb : Nat.beq mMask 0 = false := (hNatBeq_false _ _).mpr hm0
          rw [hmb]; simp [hm0]

    · 
      
      
      intro hPass hOpen a_act k_act
      have hFP := hFullPass hPass
      have hBip : IsBipartiteFrontier B col := hCob.2.1 D_sub cs_sub hSubD
      obtain ⟨_, _, _, _, _, _, _, hBM0, hOrbBdry_w, hOrbOpen_w⟩ := hOrbD.2.2.2.2.2.2.2 w hwLen
      obtain ⟨_, _, _, _, _, _, _, hBM1, _, _⟩ := hOrbD.2.2.2.2.2.2.2 w' hw'Len
      obtain ⟨_, _, _, _, hMatchProps, _, hCycProps⟩ := hMG.2 B col hBip
      obtain ⟨_, _, _, hPairsM0, hPartM0⟩ := hMatchProps M0 hBM0
      obtain ⟨_, _, _, hPairsM1, hPartM1⟩ := hMatchProps M1 hBM1
      obtain ⟨_, _, _, hCycPt, hCycEqv⟩ := hCycProps M0 M1 hBM0 hBM1
      let R_part (u v : ℕ) : Prop := khPartner M0 u = v ∨ khPartner M1 u = v

      
      have hPartInvGlobal : ∀ (M : KhMatching),
          (∀ p ∈ M, p.1 ∈ B ∧ p.2 ∈ B) →
          (∀ x ∈ B, khPartner M (khPartner M x) = x) →
          ∀ x : ℕ, khPartner M (khPartner M x) = x := by
        intro M hPairs hInvB x
        by_cases hxB : x ∈ B
        · exact hInvB x hxB
        · have hOut : khPartner M x = x := by
            unfold khPartner
            cases hFind : M.find? (fun p => Nat.beq p.1 x || Nat.beq p.2 x) with
            | none => rfl
            | some pq =>
                exfalso
                have hpq_mem := List.mem_of_find?_eq_some hFind
                have hpq_pred := List.find?_some hFind
                obtain ⟨hp1B, hp2B⟩ := hPairs pq hpq_mem
                cases h1 : Nat.beq pq.1 x
                · rw [h1, Bool.false_or] at hpq_pred
                  exact hxB ((hNatBeq_true _ _).mp hpq_pred ▸ hp2B)
                · exact hxB ((hNatBeq_true _ _).mp h1 ▸ hp1B)
          rw [hOut, hOut]
      have hInvM0 : ∀ x : ℕ, khPartner M0 (khPartner M0 x) = x :=
        hPartInvGlobal M0 (fun p hp => ⟨(hPairsM0 p hp).1, (hPairsM0 p hp).2.1⟩)
          (fun x hx => (hPartM0 x hx).2.2.1)
      have hInvM1 : ∀ x : ℕ, khPartner M1 (khPartner M1 x) = x :=
        hPartInvGlobal M1 (fun p hp => ⟨(hPairsM1 p hp).1, (hPairsM1 p hp).2.1⟩)
          (fun x hx => (hPartM1 x hx).2.2.1)

      
      have hBdryPartner : ∀ {v_any : List Bool} (hv_any : v_any.length = n)
          {a d : ℕ}, a ∈ B → d ∈ B →
          cpucSubPortOfArc D_sub a ∈ circleOfFlat D_sub v_any (cpucSubPortOfArc D_sub d) →
          a = d ∨ a = khPartner (cpucSubMatching D_sub v_any) d := by
        intro v_any hv_any a d ha hd hpa_in
        obtain ⟨hpa_lt, hpa_lbl, _⟩ := hOrbD.2.2.2.2.1 a ha
        obtain ⟨_, hpd_lbl, _⟩ := hOrbD.2.2.2.2.1 d hd
        have hpa_fix : sigmaArcFlat D_sub (cpucSubPortOfArc D_sub a) = cpucSubPortOfArc D_sub a :=
          ((hOrbD.2.2.2.1 _ hpa_lt).2.2.2.1).mpr (hpa_lbl.symm ▸ ha)
        obtain ⟨_, _, _, _, _, _, _, _, hOrbBdry_any, _⟩ := hOrbD.2.2.2.2.2.2.2 v_any hv_any
        have hOrbBdry := hOrbBdry_any d hd
        have hb_mem : khPartner (cpucSubMatching D_sub v_any) d ∈ B := hOrbBdry.1
        have hpb_lbl : (diagramAllArcsFlat D_sub).getD
            (cpucSubPortOfArc D_sub (khPartner (cpucSubMatching D_sub v_any) d)) 0 =
            khPartner (cpucSubMatching D_sub v_any) d :=
          (hOrbD.2.2.2.2.1 _ hb_mem).2.1
        rcases (hOrbBdry.2.2.2.2 _ hpa_in).mp hpa_fix with heq1 | heq2
        · left
          have := congrArg (fun p => (diagramAllArcsFlat D_sub).getD p 0) heq1
          rw [hpa_lbl, hpd_lbl] at this
          exact this
        · right
          have := congrArg (fun p => (diagramAllArcsFlat D_sub).getD p 0) heq2
          rw [hpa_lbl, hpb_lbl] at this
          exact this

      have hEqv_w : ∀ {a d : ℕ}, a ∈ B → d ∈ B →
          cpucSubPortOfArc D_sub a ∈ circleOfFlat D_sub w (cpucSubPortOfArc D_sub d) →
          Relation.EqvGen R_part d a := by
        intro a d ha hd h_in
        rcases hBdryPartner hwLen ha hd h_in with rfl | rfl
        · exact Relation.EqvGen.refl a
        · exact Relation.EqvGen.rel d (khPartner M0 d) (Or.inl rfl)

      have hEqv_w' : ∀ {a d : ℕ}, a ∈ B → d ∈ B →
          cpucSubPortOfArc D_sub a ∈ circleOfFlat D_sub w' (cpucSubPortOfArc D_sub d) →
          Relation.EqvGen R_part d a := by
        intro a d ha hd h_in
        rcases hBdryPartner hw'Len ha hd h_in with rfl | rfl
        · exact Relation.EqvGen.refl a
        · exact Relation.EqvGen.rel d (khPartner M1 d) (Or.inr rfl)

      
      have ha_act_props : a_act ∈ B ∧
          (cpucSubPortOfArc D_sub a_act ∈ circleOfFlat D_sub w p0 ∨
           cpucSubPortOfArc D_sub a_act ∈ circleOfFlat D_sub w p2) := by
        dsimp [a_act]
        cases ho0 : cpucIsOpenOrbit D_sub w (4 * r)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have ho2 : cpucIsOpenOrbit D_sub w p2 = true := by
            rcases hOpen with h0 | h2
            · rw [ho0] at h0; cases h0
            · exact h2
          have h2 := hOrbOpen_w p2 hp2_lt ho2
          exact ⟨h2.1, Or.inr h2.2⟩
        · simp only [↓reduceIte]
          have h0 := hOrbOpen_w p0 hp0_lt ho0
          exact ⟨h0.1, Or.inl h0.2⟩
      obtain ⟨ha_act_B, ha_act_in⟩ := ha_act_props
      have hk_act_lt : k_act < c01.length := (hCycPt a_act ha_act_B).1

      
      have hPassBdry : ∀ a ∈ B,
          cpucSubPortOfArc D_sub a ∉ circleOfFlat D_sub w p0 →
          cpucSubPortOfArc D_sub a ∉ circleOfFlat D_sub w p2 →
          khPartner M1 a = khPartner M0 a ∧ khCycleIdxOfPt c01 a ≠ k_act := by
        intro a ha hpa0 hpa2
        let b := khPartner M0 a
        let pa := cpucSubPortOfArc D_sub a
        let pb := cpucSubPortOfArc D_sub b
        have hpa_lt : pa < 4 * n := (hOrbD.2.2.2.2.1 a ha).1
        have hOrb_a := hOrbBdry_w a ha
        have hb_B : b ∈ B := hOrb_a.1
        have hba_ne : b ≠ a := hOrb_a.2.1
        have hpb_in_pa : pb ∈ circleOfFlat D_sub w pa := hOrb_a.2.2.2.1
        have hpb_props := hCircle_mem_props hOrbD hwLen hpa_lt hpb_in_pa
        have hpb0 : pb ∉ circleOfFlat D_sub w p0 := by
          intro hpb_in
          have hpa_in_pb : pa ∈ circleOfFlat D_sub w pb := hpb_props.2.1
          exact hpa0 (((hCircle_mem_props hOrbD hwLen hp0_lt hpb_in).2.2 pa).mp hpa_in_pb)
        have hpb2 : pb ∉ circleOfFlat D_sub w p2 := by
          intro hpb_in
          have hpa_in_pb : pa ∈ circleOfFlat D_sub w pb := hpb_props.2.1
          exact hpa2 (((hCircle_mem_props hOrbD hwLen hp2_lt hpb_in).2.2 pa).mp hpa_in_pb)
        have hpb_in_pa' : pb ∈ circleOfFlat D_sub w' pa :=
          ((hPass_props pa hpa_lt hpa0 hpa2).1 pb).mpr hpb_in_pa
        have hM1_a : khPartner M1 a = b := by
          rcases hBdryPartner hw'Len hb_B ha hpb_in_pa' with heq | heq
          · exact absurd heq hba_ne
          · exact heq.symm
        have hpa_in_pb' : pa ∈ circleOfFlat D_sub w' pb :=
          ((hPass_props pb hpb_props.1 hpb0 hpb2).1 pa).mpr hpb_props.2.1
        have hM1_b : khPartner M1 b = a := by
          rcases hBdryPartner hw'Len ha hb_B hpa_in_pb' with heq | heq
          · exact absurd heq.symm hba_ne
          · exact heq.symm
        have hM0_b : khPartner M0 b = a := hInvM0 a
        refine ⟨hM1_a, ?_⟩
        intro hCycEq
        have hEqv : Relation.EqvGen R_part a a_act :=
          (hCycEqv a ha a_act ha_act_B).mp hCycEq
        have hPairClosed : ∀ u v : ℕ, Relation.EqvGen R_part u v →
            ((u = a ∨ u = b) ↔ (v = a ∨ v = b)) := by
          intro u v huv
          induction huv with
          | rel x y hxy =>
              rcases hxy with rfl | rfl
              · constructor
                · rintro (rfl | rfl)
                  · exact Or.inr rfl
                  · exact Or.inl hM0_b
                · rintro (h1 | h2)
                  · have hx := congrArg (khPartner M0) h1
                    rw [hInvM0] at hx
                    exact Or.inr hx
                  · have hx := congrArg (khPartner M0) h2
                    rw [hInvM0, hM0_b] at hx
                    exact Or.inl hx
              · constructor
                · rintro (rfl | rfl)
                  · exact Or.inr hM1_a
                  · exact Or.inl hM1_b
                · rintro (h1 | h2)
                  · have hx := congrArg (khPartner M1) h1
                    rw [hInvM1, hM1_a] at hx
                    exact Or.inr hx
                  · have hx := congrArg (khPartner M1) h2
                    rw [hInvM1, hM1_b] at hx
                    exact Or.inl hx
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        have ha_act_ab : a_act = a ∨ a_act = b :=
          (hPairClosed a a_act hEqv).mp (Or.inl rfl)
        have hpa_self : pa ∈ circleOfFlat D_sub w pa :=
          ((hOrbD.2.2.2.2.2.2.2 w hwLen).1 pa hpa_lt).2.2.2.2.1
        have hport_in_pa : cpucSubPortOfArc D_sub a_act ∈ circleOfFlat D_sub w pa := by
          rcases ha_act_ab with h_eq | h_eq <;> rw [h_eq]
          · exact hpa_self
          · exact hpb_in_pa
        have hpa_in_act := (hCircle_mem_props hOrbD hwLen hpa_lt hport_in_pa).2.1
        rcases ha_act_in with hin0 | hin2
        · exact hpa0 (((hCircle_mem_props hOrbD hwLen hp0_lt hin0).2.2 pa).mp hpa_in_act)
        · exact hpa2 (((hCircle_mem_props hOrbD hwLen hp2_lt hin2).2.2 pa).mp hpa_in_act)

      have hRhs0 : ∀ (m : ℕ) (val : ℤ),
          (if (0 : ℕ) ≤ 1 ∧ m = (if (0 : ℕ) = 1 then 1 <<< k_act else 0) then val else 0) =
            if m = 0 then val else 0 := by
        intro m val
        by_cases hm : m = 0 <;> simp [hm]
      have hRhs1 : ∀ (m : ℕ) (val : ℤ),
          (if (1 : ℕ) ≤ 1 ∧ m = 1 <<< k_act then val else 0) =
            if m = 1 <<< k_act then val else 0 := by
        intro m val
        by_cases hm : m = 1 <<< k_act <;> simp [hm]
      have hBeqIte : ∀ (m req : ℕ) (val : ℤ),
          (if Nat.beq m req = true then val else 0) = if m = req then val else 0 := by
        intro m req val
        by_cases hm : m = req
        · subst hm; simp only [Nat.beq_refl, ↓reduceIte]
        · rw [(hNatBeq_false m req).mpr hm, ite_eq_right_iff.mpr (fun h => absurd h hm)]
          simp only [Bool.false_eq_true, ↓reduceIte]

      
      have hActAndDot :
          (∀ a ∈ B,
            cpucSubPortOfArc D_sub a ∈ circleOfFlat D_sub w p0 ∨
            cpucSubPortOfArc D_sub a ∈ circleOfFlat D_sub w p2 →
            khCycleIdxOfPt c01 a = k_act) ∧
          cpucSubEdgeCoeff D_sub w g0 w' g1 r mMask =
            if D_act ≤ 1 ∧ mMask = (if D_act = 1 then 1 <<< k_act else 0) then sgn else 0 := by
        unfold cpucSubEdgeCoeff
        dsimp only [sgn, onesBefore, negBefore]
        rw [ite_eq_right_iff.mpr (fun h => by rw [hGuardFalse] at h; cases h)]
        cases hsame : sameCircleFlat D_sub w (4 * r) (4 * r + 2)
        · 
          simp only [Bool.not_false, ↓reduceIte]
          cases ho0 : cpucIsOpenOrbit D_sub w (4 * r) <;> cases ho2 : cpucIsOpenOrbit D_sub w (4 * r + 2)
          · exfalso
            rcases hOpen with h0 | h2
            · rw [ho0] at h0; cases h0
            · rw [ho2] at h2; cases h2
          · 
            have ha_act_eq : a_act = cpucOrbitBdryArc D_sub w (4 * r + 2) := by
              dsimp [a_act]; rw [ho0]; rfl
            have hk_eq : khCycleIdxOfPt c01 (cpucOrbitBdryArc D_sub w (4 * r + 2)) = k_act := by
              dsimp [k_act]; rw [ha_act_eq]
            have hact_in_p2 : cpucSubPortOfArc D_sub a_act ∈ circleOfFlat D_sub w p2 := by
              rw [ha_act_eq]
              exact (hOrbOpen_w p2 hp2_lt ho2).2
            have hActCyc : ∀ a ∈ B,
                cpucSubPortOfArc D_sub a ∈ circleOfFlat D_sub w p0 ∨
                cpucSubPortOfArc D_sub a ∈ circleOfFlat D_sub w p2 →
                khCycleIdxOfPt c01 a = k_act := by
              intro a ha hor
              rcases hor with hin0 | hin2
              · exfalso
                obtain ⟨hpa_lt, hpa_lbl, _⟩ := hOrbD.2.2.2.2.1 a ha
                have hpa_fix : sigmaArcFlat D_sub (cpucSubPortOfArc D_sub a) =
                    cpucSubPortOfArc D_sub a :=
                  ((hOrbD.2.2.2.1 _ hpa_lt).2.2.2.1).mpr (hpa_lbl.symm ▸ ha)
                exact (hOpen_false_iff D_sub w p0).mp ho0 _ hin0 hpa_fix
              · have hpa_in_act : cpucSubPortOfArc D_sub a ∈
                    circleOfFlat D_sub w (cpucSubPortOfArc D_sub a_act) :=
                  ((hCircle_mem_props hOrbD hwLen hp2_lt hact_in_p2).2.2 _).mpr hin2
                exact (hCycEqv a ha a_act ha_act_B).mpr
                  (Relation.EqvGen.symm _ _ (hEqv_w ha ha_act_B hpa_in_act))
            have hcm_iff : ∀ x : ℕ, x ∈ circleOfFlat D_sub w' p0 ↔
                x ∈ circleOfFlat D_sub w p0 ∨ x ∈ circleOfFlat D_sub w p2 :=
              ((hSurg_diff hsame).1 (by rw [ho0, ho2]; rfl)).2
            have ho0' : cpucIsOpenOrbit D_sub w' (4 * r) = true := by
              obtain ⟨hx, hx_in, hx_fix⟩ := (hOpen_true_iff D_sub w p2).mp ho2
              exact (hOpen_true_iff D_sub w' p0).mpr ⟨hx, (hcm_iff hx).mpr (Or.inr hx_in), hx_fix⟩
            let cm := circleOfFlat D_sub w' p0
            have hg1_eq_out : (g1 == setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r)) false g0) = true := by
              rw [beq_iff_eq]
              apply hListBool_eq (hLbl1.2.1.trans (hSetLbl_len cm false g0).symm)
              intro q hq
              have hq_lt : q < 4 * n := by rw [← hLbl1.2.1]; exact hq
              rw [hSetLbl_getD cm false g0 q hq_lt]
              cases hc : cm.contains q
              · have hq_not_cm : q ∉ cm := fun hm => by
                  rw [List.contains_iff_mem.mpr hm] at hc; cases hc
                have hq_not : ¬(q ∈ circleOfFlat D_sub w p0 ∨ q ∈ circleOfFlat D_sub w p2) :=
                  fun hor => hq_not_cm ((hcm_iff q).mpr hor)
                exact hFP q hq_lt (fun h0 => hq_not (Or.inl h0)) (fun h2 => hq_not (Or.inr h2))
              · have hq_in : q ∈ cm := List.contains_iff_mem.mp hc
                exact (hLbl_circle_const hOrbD hLbl1 hp0_lt hq_in).trans
                  (hLbl_open_false hOrbD hLbl1 hp0_lt ho0')
            refine ⟨hActCyc, ?_⟩
            simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
                       Bool.false_eq_true, ↓reduceIte]
            dsimp only [c01, M0, M1] at hk_eq
            rw [hk_eq, hg1_eq_out, Bool.true_and]
            have hDact_eq : D_act = if !g0.getD (4 * r) false then 1 else 0 := by
              dsimp [D_act, cpucUstActDots]
              rw [ho0, ho2, hsame, ho0']
              simp
            rw [hDact_eq]
            cases hb0 : g0.getD (4 * r) false
            · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
              rw [hBeqIte, hRhs1]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hBeqIte, hRhs0]

          · 
            have ha_act_eq : a_act = cpucOrbitBdryArc D_sub w (4 * r) := by
              dsimp [a_act]; rw [ho0]; rfl
            have hk_eq : khCycleIdxOfPt c01 (cpucOrbitBdryArc D_sub w (4 * r)) = k_act := by
              dsimp [k_act]; rw [ha_act_eq]
            have hact_in_p0 : cpucSubPortOfArc D_sub a_act ∈ circleOfFlat D_sub w p0 := by
              rw [ha_act_eq]
              exact (hOrbOpen_w p0 hp0_lt ho0).2
            have hActCyc : ∀ a ∈ B,
                cpucSubPortOfArc D_sub a ∈ circleOfFlat D_sub w p0 ∨
                cpucSubPortOfArc D_sub a ∈ circleOfFlat D_sub w p2 →
                khCycleIdxOfPt c01 a = k_act := by
              intro a ha hor
              rcases hor with hin0 | hin2
              · have hpa_in_act : cpucSubPortOfArc D_sub a ∈
                    circleOfFlat D_sub w (cpucSubPortOfArc D_sub a_act) :=
                  ((hCircle_mem_props hOrbD hwLen hp0_lt hact_in_p0).2.2 _).mpr hin0
                exact (hCycEqv a ha a_act ha_act_B).mpr
                  (Relation.EqvGen.symm _ _ (hEqv_w ha ha_act_B hpa_in_act))
              · exfalso
                obtain ⟨hpa_lt, hpa_lbl, _⟩ := hOrbD.2.2.2.2.1 a ha
                have hpa_fix : sigmaArcFlat D_sub (cpucSubPortOfArc D_sub a) =
                    cpucSubPortOfArc D_sub a :=
                  ((hOrbD.2.2.2.1 _ hpa_lt).2.2.2.1).mpr (hpa_lbl.symm ▸ ha)
                exact (hOpen_false_iff D_sub w p2).mp ho2 _ hin2 hpa_fix
            have hcm_iff : ∀ x : ℕ, x ∈ circleOfFlat D_sub w' p0 ↔
                x ∈ circleOfFlat D_sub w p0 ∨ x ∈ circleOfFlat D_sub w p2 :=
              ((hSurg_diff hsame).1 (by rw [ho0, ho2]; rfl)).2
            have ho0' : cpucIsOpenOrbit D_sub w' (4 * r) = true := by
              obtain ⟨hx, hx_in, hx_fix⟩ := (hOpen_true_iff D_sub w p0).mp ho0
              exact (hOpen_true_iff D_sub w' p0).mpr ⟨hx, (hcm_iff hx).mpr (Or.inl hx_in), hx_fix⟩
            let cm := circleOfFlat D_sub w' p0
            have hg1_eq_out : (g1 == setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r)) false g0) = true := by
              rw [beq_iff_eq]
              apply hListBool_eq (hLbl1.2.1.trans (hSetLbl_len cm false g0).symm)
              intro q hq
              have hq_lt : q < 4 * n := by rw [← hLbl1.2.1]; exact hq
              rw [hSetLbl_getD cm false g0 q hq_lt]
              cases hc : cm.contains q
              · have hq_not_cm : q ∉ cm := fun hm => by
                  rw [List.contains_iff_mem.mpr hm] at hc; cases hc
                have hq_not : ¬(q ∈ circleOfFlat D_sub w p0 ∨ q ∈ circleOfFlat D_sub w p2) :=
                  fun hor => hq_not_cm ((hcm_iff q).mpr hor)
                exact hFP q hq_lt (fun h0 => hq_not (Or.inl h0)) (fun h2 => hq_not (Or.inr h2))
              · have hq_in : q ∈ cm := List.contains_iff_mem.mp hc
                exact (hLbl_circle_const hOrbD hLbl1 hp0_lt hq_in).trans
                  (hLbl_open_false hOrbD hLbl1 hp0_lt ho0')
            refine ⟨hActCyc, ?_⟩
            simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
                       Bool.false_eq_true, ↓reduceIte]
            dsimp only [c01, M0, M1] at hk_eq
            rw [hk_eq, hg1_eq_out, Bool.true_and]
            have hDact_eq : D_act = if !g0.getD (4 * r + 2) false then 1 else 0 := by
              dsimp [D_act, cpucUstActDots]
              rw [ho0, ho2, hsame, ho0']
              simp
            rw [hDact_eq]
            cases hb2 : g0.getD (4 * r + 2) false
            · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
              rw [hBeqIte, hRhs1]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hBeqIte, hRhs0]

          · 
            obtain ⟨_, ho0', ho1', hUnionM4, ⟨a0, a2, ha0B, ha2B, ha0_p0, ha2_p2, ha0_p0', ha2_p0', _, _⟩⟩ :=
              (hSurg_diff hsame).2 (by rw [ho0, ho2]; rfl)
            have ha_act_eq : a_act = cpucOrbitBdryArc D_sub w (4 * r) := by
              dsimp [a_act]; rw [ho0]; rfl
            have hact_in_p0 : cpucSubPortOfArc D_sub a_act ∈ circleOfFlat D_sub w p0 := by
              rw [ha_act_eq]
              exact (hOrbOpen_w p0 hp0_lt ho0).2
            have hEqv_a0_a2 : Relation.EqvGen R_part a0 a2 := by
              have h_in : cpucSubPortOfArc D_sub a2 ∈
                  circleOfFlat D_sub w' (cpucSubPortOfArc D_sub a0) :=
                ((hCircle_mem_props hOrbD hw'Len hp0_lt ha0_p0').2.2 _).mpr ha2_p0'
              exact hEqv_w' ha2B ha0B h_in
            have hEqv_a0_act : Relation.EqvGen R_part a0 a_act := by
              have h_in : cpucSubPortOfArc D_sub a_act ∈
                  circleOfFlat D_sub w (cpucSubPortOfArc D_sub a0) :=
                ((hCircle_mem_props hOrbD hwLen hp0_lt ha0_p0).2.2 _).mpr hact_in_p0
              exact hEqv_w ha_act_B ha0B h_in
            have hActCyc : ∀ a ∈ B,
                cpucSubPortOfArc D_sub a ∈ circleOfFlat D_sub w p0 ∨
                cpucSubPortOfArc D_sub a ∈ circleOfFlat D_sub w p2 →
                khCycleIdxOfPt c01 a = k_act := by
              intro a ha hor
              apply (hCycEqv a ha a_act ha_act_B).mpr
              rcases hor with hin0 | hin2
              · have h_in : cpucSubPortOfArc D_sub a ∈
                    circleOfFlat D_sub w (cpucSubPortOfArc D_sub a0) :=
                  ((hCircle_mem_props hOrbD hwLen hp0_lt ha0_p0).2.2 _).mpr hin0
                exact Relation.EqvGen.trans _ _ _
                  (Relation.EqvGen.symm _ _ (hEqv_w ha ha0B h_in)) hEqv_a0_act
              · have h_in : cpucSubPortOfArc D_sub a ∈
                    circleOfFlat D_sub w (cpucSubPortOfArc D_sub a2) :=
                  ((hCircle_mem_props hOrbD hwLen hp2_lt ha2_p2).2.2 _).mpr hin2
                have h_a0_a := Relation.EqvGen.trans _ _ _ hEqv_a0_a2 (hEqv_w ha ha2B h_in)
                exact Relation.EqvGen.trans _ _ _
                  (Relation.EqvGen.symm _ _ h_a0_a) hEqv_a0_act
            have hg1_eq_g0 : (g1 == g0) = true := by
              rw [beq_iff_eq]
              apply hListBool_eq (hLbl1.2.1.trans hLbl0.2.1.symm)
              intro q hq
              have hq_lt : q < 4 * n := by rw [← hLbl1.2.1]; exact hq
              by_cases hact : q ∈ circleOfFlat D_sub w p0 ∨ q ∈ circleOfFlat D_sub w p2
              · have hg0_0 : g0.getD q false = false := by
                  rcases hact with h0 | h2
                  · exact (hLbl_circle_const hOrbD hLbl0 hp0_lt h0).trans
                      (hLbl_open_false hOrbD hLbl0 hp0_lt ho0)
                  · exact (hLbl_circle_const hOrbD hLbl0 hp2_lt h2).trans
                      (hLbl_open_false hOrbD hLbl0 hp2_lt ho2)
                have hg1_0 : g1.getD q false = false := by
                  rcases (hUnionM4 q).mpr hact with h0' | h1'
                  · exact (hLbl_circle_const hOrbD hLbl1 hp0_lt h0').trans
                      (hLbl_open_false hOrbD hLbl1 hp0_lt ho0')
                  · exact (hLbl_circle_const hOrbD hLbl1 hp1_lt h1').trans
                      (hLbl_open_false hOrbD hLbl1 hp1_lt ho1')
                rw [hg1_0, hg0_0]
              · exact hFP q hq_lt (fun h0 => hact (Or.inl h0)) (fun h2 => hact (Or.inr h2))
            refine ⟨hActCyc, ?_⟩
            simp only [Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [hg1_eq_g0, Bool.true_and]
            have hDact_0 : D_act = 0 := by
              dsimp [D_act, cpucUstActDots]
              rw [ho0, ho2, hsame, ho0']
              simp
            rw [hDact_0, hBeqIte, hRhs0]

        · 
          have hp2_eq_p0 : ∀ x : ℕ, x ∈ circleOfFlat D_sub w p2 ↔ x ∈ circleOfFlat D_sub w p0 :=
            (hCircle_mem_props hOrbD hwLen hp0_lt (List.contains_iff_mem.mp hsame)).2.2
          have ho2_eq_o0 : cpucIsOpenOrbit D_sub w p2 = cpucIsOpenOrbit D_sub w p0 :=
            hOpen_congr D_sub D_sub w w p2 p0 hp2_eq_p0 (fun _ _ => Iff.rfl)
          have ho0 : cpucIsOpenOrbit D_sub w (4 * r) = true := by
            rcases hOpen with h0 | h2
            · exact h0
            · dsimp only [p0, p2] at ho2_eq_o0
              rw [ho2_eq_o0] at h2; exact h2
          obtain ⟨_, hDisj12, hSplit, _, hNeOpen⟩ := hSurg_same hsame
          have hDiffOpen := hNeOpen ho0
          let c1 := circleOfFlat D_sub w' p0
          let c2 := circleOfFlat D_sub w' p1
          have hc12_disj : ∀ x : ℕ, x ∈ c1 → x ∉ c2 := by
            intro x hx1 hx2
            have hp1_in_x := (hCircle_mem_props hOrbD hw'Len hp1_lt hx2).2.1
            have hp1_in_p0' := ((hCircle_mem_props hOrbD hw'Len hp0_lt hx1).2.2 p1).mp hp1_in_x
            have hsc : sameCircleFlat D_sub w' (4 * r) (4 * r + 1) = true :=
              List.contains_iff_mem.mpr hp1_in_p0'
            rw [hsc] at hDisj12
            cases hDisj12
          have ha_act_eq : a_act = cpucOrbitBdryArc D_sub w (4 * r) := by
            dsimp [a_act]; rw [ho0]; rfl
          have hk_eq : khCycleIdxOfPt c01 (cpucOrbitBdryArc D_sub w (4 * r)) = k_act := by
            dsimp [k_act]; rw [ha_act_eq]
          have hact_in_p0 : cpucSubPortOfArc D_sub a_act ∈ circleOfFlat D_sub w p0 := by
            rw [ha_act_eq]
            exact (hOrbOpen_w p0 hp0_lt ho0).2
          have hActCyc : ∀ a ∈ B,
              cpucSubPortOfArc D_sub a ∈ circleOfFlat D_sub w p0 ∨
              cpucSubPortOfArc D_sub a ∈ circleOfFlat D_sub w p2 →
              khCycleIdxOfPt c01 a = k_act := by
            intro a ha hor
            have hin0 : cpucSubPortOfArc D_sub a ∈ circleOfFlat D_sub w p0 := by
              rcases hor with h0 | h2
              · exact h0
              · exact (hp2_eq_p0 _).mp h2
            have h_in : cpucSubPortOfArc D_sub a ∈
                circleOfFlat D_sub w (cpucSubPortOfArc D_sub a_act) :=
              ((hCircle_mem_props hOrbD hwLen hp0_lt hact_in_p0).2.2 _).mpr hin0
            exact (hCycEqv a ha a_act ha_act_B).mpr
              (Relation.EqvGen.symm _ _ (hEqv_w ha ha_act_B h_in))
          refine ⟨hActCyc, ?_⟩
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [ho0]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          dsimp only [c01, M0, M1] at hk_eq
          cases ho0' : cpucIsOpenOrbit D_sub w' (4 * r)
          · 
            have ho1' : cpucIsOpenOrbit D_sub w' (4 * r + 1) = true := by
              cases h1 : cpucIsOpenOrbit D_sub w' (4 * r + 1)
              · exact absurd (ho0'.trans h1.symm) hDiffOpen
              · rfl
            have hOut_S2a : ∀ u : Bool,
                (g1 == setCircleLabelFlat n c2 false (setCircleLabelFlat n c1 u g0)) = true ↔
                  g1.getD p0 false = u := by
              intro u
              rw [beq_iff_eq]
              constructor
              · intro heq
                have hv0 := congrArg (fun l => l.getD p0 false) heq
                have hnp0_c2 : c2.contains p0 = false := by
                  rw [Bool.eq_false_iff, Ne, List.contains_iff_mem]
                  exact hc12_disj p0 hp0_self_w'
                rw [hSetLbl_getD c2 false _ p0 hp0_lt, hnp0_c2] at hv0
                simp only [Bool.false_eq_true, ↓reduceIte] at hv0
                rw [hSetLbl_getD c1 u g0 p0 hp0_lt,
                    List.contains_iff_mem.mpr hp0_self_w'] at hv0
                simp only [↓reduceIte] at hv0
                exact hv0
              · intro hu
                apply hListBool_eq (hLbl1.2.1.trans (hSetLbl_len c2 false _).symm)
                intro q hq
                have hq_lt : q < 4 * n := by rw [← hLbl1.2.1]; exact hq
                rw [hSetLbl_getD c2 false _ q hq_lt]
                cases hc2 : c2.contains q
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hSetLbl_getD c1 u g0 q hq_lt]
                  cases hc1 : c1.contains q
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    have hq_not1 : q ∉ c1 := fun hm => by
                      rw [List.contains_iff_mem.mpr hm] at hc1; cases hc1
                    have hq_not2 : q ∉ c2 := fun hm => by
                      rw [List.contains_iff_mem.mpr hm] at hc2; cases hc2
                    have hq_not_p0 : q ∉ circleOfFlat D_sub w p0 :=
                      fun hm => (hSplit q).mp hm |>.elim hq_not1 hq_not2
                    have hq_not_p2 : q ∉ circleOfFlat D_sub w p2 :=
                      fun hm => hq_not_p0 ((hp2_eq_p0 q).mp hm)
                    exact hFP q hq_lt hq_not_p0 hq_not_p2
                  · simp only [↓reduceIte]
                    exact (hLbl_circle_const hOrbD hLbl1 hp0_lt (List.contains_iff_mem.mp hc1)).trans hu
                · simp only [↓reduceIte]
                  exact (hLbl_circle_const hOrbD hLbl1 hp1_lt (List.contains_iff_mem.mp hc2)).trans
                    (hLbl_open_false hOrbD hLbl1 hp1_lt ho1')
            have hDact_eq : D_act = if g1.getD (4 * r) false then 1 else 0 := by
              dsimp [D_act, cpucUstActDots]
              rw [ho0, hsame, ho0', ho1']
              simp
            dsimp only [n, c1, c2, p0, p1] at hOut_S2a
            simp only [Bool.not_false, ↓reduceIte]
            rw [hk_eq, hDact_eq]
            cases hu0 : g1.getD (4 * r) false
            · have ht : (g1 == setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r + 1)) false
                  (setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r)) false g0)) = true :=
                (hOut_S2a false).mpr hu0
              have hf : (g1 == setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r + 1)) false
                  (setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r)) true g0)) = false := by
                rw [Bool.eq_false_iff, Ne]
                intro h; have := (hOut_S2a true).mp h; rw [hu0] at this; cases this
              rw [ht, hf]
              simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
              rw [hBeqIte, hRhs0]
            · have hf : (g1 == setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r + 1)) false
                  (setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r)) false g0)) = false := by
                rw [Bool.eq_false_iff, Ne]
                intro h; have := (hOut_S2a false).mp h; rw [hu0] at this; cases this
              have ht : (g1 == setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r + 1)) false
                  (setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r)) true g0)) = true :=
                (hOut_S2a true).mpr hu0
              rw [hf, ht]
              simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, zero_add]
              rw [hBeqIte, hRhs1]

          · 
            have ho1' : cpucIsOpenOrbit D_sub w' (4 * r + 1) = false := by
              cases h1 : cpucIsOpenOrbit D_sub w' (4 * r + 1)
              · rfl
              · exact absurd (ho0'.trans h1.symm) hDiffOpen
            have hOut_S2b : ∀ u : Bool,
                (g1 == setCircleLabelFlat n c1 false (setCircleLabelFlat n c2 u g0)) = true ↔
                  g1.getD p1 false = u := by
              intro u
              rw [beq_iff_eq]
              constructor
              · intro heq
                have hv1 := congrArg (fun l => l.getD p1 false) heq
                have hnp1_c1 : c1.contains p1 = false := by
                  rw [Bool.eq_false_iff, Ne, List.contains_iff_mem]
                  exact fun hm => hc12_disj p1 hm hp1_self_w'
                rw [hSetLbl_getD c1 false _ p1 hp1_lt, hnp1_c1] at hv1
                simp only [Bool.false_eq_true, ↓reduceIte] at hv1
                rw [hSetLbl_getD c2 u g0 p1 hp1_lt,
                    List.contains_iff_mem.mpr hp1_self_w'] at hv1
                simp only [↓reduceIte] at hv1
                exact hv1
              · intro hu
                apply hListBool_eq (hLbl1.2.1.trans (hSetLbl_len c1 false _).symm)
                intro q hq
                have hq_lt : q < 4 * n := by rw [← hLbl1.2.1]; exact hq
                rw [hSetLbl_getD c1 false _ q hq_lt]
                cases hc1 : c1.contains q
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hSetLbl_getD c2 u g0 q hq_lt]
                  cases hc2 : c2.contains q
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    have hq_not1 : q ∉ c1 := fun hm => by
                      rw [List.contains_iff_mem.mpr hm] at hc1; cases hc1
                    have hq_not2 : q ∉ c2 := fun hm => by
                      rw [List.contains_iff_mem.mpr hm] at hc2; cases hc2
                    have hq_not_p0 : q ∉ circleOfFlat D_sub w p0 :=
                      fun hm => (hSplit q).mp hm |>.elim hq_not1 hq_not2
                    have hq_not_p2 : q ∉ circleOfFlat D_sub w p2 :=
                      fun hm => hq_not_p0 ((hp2_eq_p0 q).mp hm)
                    exact hFP q hq_lt hq_not_p0 hq_not_p2
                  · simp only [↓reduceIte]
                    exact (hLbl_circle_const hOrbD hLbl1 hp1_lt (List.contains_iff_mem.mp hc2)).trans hu
                · simp only [↓reduceIte]
                  exact (hLbl_circle_const hOrbD hLbl1 hp0_lt (List.contains_iff_mem.mp hc1)).trans
                    (hLbl_open_false hOrbD hLbl1 hp0_lt ho0')
            have hDact_eq : D_act = if g1.getD (4 * r + 1) false then 1 else 0 := by
              dsimp [D_act, cpucUstActDots]
              rw [ho0, hsame, ho0', ho1']
              simp
            dsimp only [n, c1, c2, p0, p1] at hOut_S2b
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [hk_eq, hDact_eq]
            cases hu1 : g1.getD (4 * r + 1) false
            · have ht : (g1 == setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r)) false
                  (setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r + 1)) false g0)) = true :=
                (hOut_S2b false).mpr hu1
              have hf : (g1 == setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r)) false
                  (setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r + 1)) true g0)) = false := by
                rw [Bool.eq_false_iff, Ne]
                intro h; have := (hOut_S2b true).mp h; rw [hu1] at this; cases this
              rw [ht, hf]
              simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
              rw [hBeqIte, hRhs0]
            · have hf : (g1 == setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r)) false
                  (setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r + 1)) false g0)) = false := by
                rw [Bool.eq_false_iff, Ne]
                intro h; have := (hOut_S2b false).mp h; rw [hu1] at this; cases this
              have ht : (g1 == setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r)) false
                  (setCircleLabelFlat D_sub.length (circleOfFlat D_sub w' (4 * r + 1)) true g0)) = true :=
                (hOut_S2b true).mpr hu1
              rw [hf, ht]
              simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, zero_add]
              rw [hBeqIte, hRhs1]

      exact ⟨hk_act_lt, hActAndDot.1, hPassBdry, hActAndDot.2⟩


theorem cpuc_ust_shf_new_saddle_step : TrieAndFracSpec → UfForestSpec → BipartiteCobordismSpec → MatchingGenusSpec →
    ∀ (crs : PlanarDiagram) (cs : List Bool) (c : Crossing) (s : Bool),
      IsSubCheckerboard (crs ++ [c]) (cs ++ [s]) →
      CpucUstOrbitSpec crs cs →
      CpucUstOrbitSpec (crs ++ [c]) (cs ++ [s]) →
      CpucUstSurgerySpec (crs ++ [c]) →
      CpucUstSmoothBridgeSpec crs c →
      CpucUstExtEvalSpec crs c →
      CpucUstDotLawSpec (crs ++ [c]) →
      ∀ (v0 f0_prev v1 f1_prev : List Bool) (b0 b1 outM : ℕ),
        IsCpucSubLabeling crs v0 f0_prev →
        IsCpucSubLabeling crs v1 f1_prev →
        leeHomGrading crs v1 = leeHomGrading crs v0 →
        let bPrev := subFrontier crs
        let crs' := crs ++ [c]
        let m := crs.length
        let M0 := cpucSubMatching crs v0
        let M1 := cpucSubMatching crs v1
        let sm0 := khSmoothCrossing bPrev M0 c false
        let sm1 := khSmoothCrossing bPrev M1 c true
        b0 < (1 <<< sm0.loops.length) →
        b1 < (1 <<< sm1.loops.length) →
        outM < (1 <<< (khCyclesOfMatchings (cpucSubMatching crs' (v0 ++ [false]))
          (cpucSubMatching crs' (v1 ++ [true]))).length) →
        let f0' := cpucUstExtLabel crs c v0 f0_prev false b0
        let f1' := cpucUstExtLabel crs c v1 f1_prev true b1
        (∀ r < m, cpucSubEdgeCoeff crs' (v0 ++ [false]) f0' (v1 ++ [true]) f1' r outM = 0) ∧
        ((if v0 = v1 ∧ f0_prev = f1_prev then
            (if khIntEven (leeHomGrading crs v0) then (1 : ℚ) else -1) *
              horizSaddleMap bPrev c M0 b0 b1 outM
          else 0) =
          (cpucSubEdgeCoeff crs' (v0 ++ [false]) f0' (v1 ++ [true]) f1' m outM : ℚ)) :=
by
  intro hTF hUF hCob hMG crs cs c s hSub hOrbPrev hOrbNew hSurgNew hBridge hExt hDotNew
    v0 f0_prev v1 f1_prev b0 b1 outM hLbl0 hLbl1 hHomEq
  intro bPrev crs' m M0 M1 sm0 sm1 hb0 hb1 houtM f0' f1'
  have hv0 : v0.length = m := hLbl0.1
  have hv1 : v1.length = m := hLbl1.1
  have hcrs'_len : crs'.length = m + 1 := by simp [crs', m]
  have hm_sub : crs.length = m := rfl

  
  have h_blt_t : ∀ a b : ℕ, Nat.blt a b = true ↔ a < b := fun _ _ => of_eq Nat.blt_eq
  have h_blt_f : ∀ a b : ℕ, Nat.blt a b = false ↔ b ≤ a := by
    intro a b; rw [Bool.eq_false_iff, Ne, h_blt_t]; omega
  have h_beq_t : ∀ a b : ℕ, Nat.beq a b = true ↔ a = b := fun _ _ => of_eq Nat.beq_eq
  have h_beq_f : ∀ a b : ℕ, Nat.beq a b = false ↔ a ≠ b := by
    intro a b; rw [Bool.eq_false_iff, Ne, h_beq_t]
  have h_ble_t : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => of_eq Nat.ble_eq
  have h_ble_f : ∀ a b : ℕ, Nat.ble a b = false ↔ b < a := by
    intro a b; rw [Bool.eq_false_iff, Ne, h_ble_t]; omega
  have h_getD_lt : ∀ {α : Type} (l : List α) (d : α) (i : ℕ) (hi : i < l.length),
      l.getD i d = l[i]'hi := by
    intro α l d i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  have h_nodup_filter_eq : ∀ (l : List ℕ) (x : ℕ), l.Nodup → x ∈ l →
      l.filter (fun v => Nat.beq v x) = [x] := by
    intro l x hnd hx
    induction l with
    | nil => cases hx
    | cons a as ih =>
        rw [List.nodup_cons] at hnd
        rcases List.mem_cons.mp hx with hxa | hmem
        · subst hxa
          have hxx : Nat.beq x x = true := (h_beq_t x x).mpr rfl
          simp only [List.filter_cons, hxx, ↓reduceIte]
          suffices hnil : as.filter (fun v => Nat.beq v x) = [] by rw [hnil]
          rw [List.filter_eq_nil_iff]
          intro v hv hbeq
          have hvx : v = x := (h_beq_t v x).mp hbeq
          subst hvx
          exact hnd.1 hv
        · have hne : Nat.beq a x = false :=
            (h_beq_f a x).mpr (fun heq => by subst heq; exact hnd.1 hmem)
          simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
          exact ih hnd.2 hmem

  
  have hConj1 : ∀ r < m, cpucSubEdgeCoeff crs' (v0 ++ [false]) f0' (v1 ++ [true]) f1' r outM = 0 := by
    intro r hr
    unfold cpucSubEdgeCoeff
    dsimp only
    by_cases hcond :
        (!(r < crs'.length) || (v0 ++ [false]).getD r false ||
          !(v1 ++ [true] == (v0 ++ [false]).set r true)) = true
    · rw [if_pos hcond]
    · exfalso
      have hcondF :
          (!(r < crs'.length) || (v0 ++ [false]).getD r false ||
            !(v1 ++ [true] == (v0 ++ [false]).set r true)) = false :=
        Bool.eq_false_iff.mpr hcond
      obtain ⟨_, hnotBeq⟩ := Bool.or_eq_false_iff.mp hcondF
      have hBeq : (v1 ++ [true] == (v0 ++ [false]).set r true) = true := by simpa using hnotBeq
      have hEq : v1 ++ [true] = (v0 ++ [false]).set r true := beq_iff_eq.mp hBeq
      have hGet := congrArg (fun l : List Bool => l.getD m false) hEq
      have hLHS : (v1 ++ [true]).getD m false = true := by
        rw [List.getD_append_right v1 [true] false m (by omega), hv1, Nat.sub_self]
        rfl
      have hRHS : ((v0 ++ [false]).set r true).getD m false = false := by
        rw [List.set_append_left r true (by omega)]
        have hlenS : (v0.set r true).length = m := by simp [hv0]
        rw [List.getD_append_right (v0.set r true) [false] false m (by omega), hlenS, Nat.sub_self]
        rfl
      rw [hLHS, hRHS] at hGet
      exact Bool.false_ne_true hGet.symm

  refine ⟨hConj1, ?_⟩

  
  have hv0_set : (v0 ++ [false]).set m true = v0 ++ [true] := by
    rw [List.set_append_right m true (by omega), hv0, Nat.sub_self]
    rfl
  by_cases hv01 : v0 = v1
  swap
  · have h_not : ¬(v0 = v1 ∧ f0_prev = f1_prev) := fun h => hv01 h.1
    rw [if_neg h_not]
    suffices h0 : cpucSubEdgeCoeff crs' (v0 ++ [false]) f0' (v1 ++ [true]) f1' m outM = 0 by
      rw [h0, Int.cast_zero]
    unfold cpucSubEdgeCoeff
    dsimp only
    by_cases hcond :
        (!(m < crs'.length) || (v0 ++ [false]).getD m false ||
          !(v1 ++ [true] == (v0 ++ [false]).set m true)) = true
    · rw [if_pos hcond]
    · exfalso
      have hcondF :
          (!(m < crs'.length) || (v0 ++ [false]).getD m false ||
            !(v1 ++ [true] == (v0 ++ [false]).set m true)) = false :=
        Bool.eq_false_iff.mpr hcond
      obtain ⟨_, hnotBeq⟩ := Bool.or_eq_false_iff.mp hcondF
      have hBeq : (v1 ++ [true] == (v0 ++ [false]).set m true) = true := by simpa using hnotBeq
      have hEq : v1 ++ [true] = (v0 ++ [false]).set m true := beq_iff_eq.mp hBeq
      rw [hv0_set] at hEq
      exact hv01 (List.append_cancel_right hEq).symm

  
  subst hv01
  let v0' := v0 ++ [false]
  let v1' := v0 ++ [true]
  let ι := cpucUstNodePort crs
  have hv0'_len : v0'.length = crs'.length := by simp [v0', crs', m, hv0]
  have hv1'_len : v1'.length = crs'.length := by simp [v1', crs', m, hv0]
  have hv0'_m : v0'.getD m false = false := by
    dsimp [v0']
    rw [List.getD_append_right v0 [false] false m (by omega), hv0, Nat.sub_self]
    rfl
  have hv1'_m : v1'.getD m false = true := by
    dsimp [v1']
    rw [List.getD_append_right v0 [true] false m (by omega), hv0, Nat.sub_self]
    rfl
  have hv1'_set : v1' = v0'.set m true := hv0_set.symm

  
  obtain ⟨hLbl0', _, hM0', _, hProj0, _, hOld0, hLoop0⟩ :=
    hExt.1 v0 f0_prev false b0 hLbl0 hb0
  obtain ⟨hLbl1', _, hM1', _, hProj1, _, hOld1, hLoop1⟩ :=
    hExt.1 v0 f1_prev true b1 hLbl1 hb1

  
  have hOV_prev := hOrbPrev.2.2.2.2.2.2.2 v0 hv0
  have hOV0 := hOrbNew.2.2.2.2.2.2.2 v0' hv0'_len
  have hOV1 := hOrbNew.2.2.2.2.2.2.2 v1' hv1'_len

  have h_mem_symm : ∀ (D_s : PlanarDiagram) (cs_s w_s : List Bool),
      CpucUstOrbitSpec D_s cs_s → w_s.length = D_s.length →
      ∀ p q : ℕ, p < 4 * D_s.length → q < 4 * D_s.length →
        (q ∈ circleOfFlat D_s w_s p ↔ p ∈ circleOfFlat D_s w_s q) := by
    intro D_s cs_s w_s hO hw p q hp hq
    have hsym := (hO.2.2.2.2.2.2.2 w_s hw).2.1 p q hp hq
    unfold sameCircleFlat at hsym
    rw [← List.contains_iff_mem, ← List.contains_iff_mem, hsym]

  have h_mem_trans : ∀ (D_s : PlanarDiagram) (cs_s w_s : List Bool),
      CpucUstOrbitSpec D_s cs_s → w_s.length = D_s.length →
      ∀ p q z : ℕ, p < 4 * D_s.length →
        q ∈ circleOfFlat D_s w_s p → z ∈ circleOfFlat D_s w_s q →
        z ∈ circleOfFlat D_s w_s p := by
    intro D_s cs_s w_s hO hw p q z hp hqp hzq
    have htr := (hO.2.2.2.2.2.2.2 w_s hw).2.2.1 p q z hp
    unfold sameCircleFlat at htr
    rw [← List.contains_iff_mem] at hqp hzq ⊢
    exact htr hqp hzq

  have h_open_eq_of_mem : ∀ (D_s : PlanarDiagram) (cs_s w_s : List Bool),
      CpucUstOrbitSpec D_s cs_s → w_s.length = D_s.length →
      ∀ p q : ℕ, p < 4 * D_s.length → q ∈ circleOfFlat D_s w_s p →
        cpucIsOpenOrbit D_s w_s q = cpucIsOpenOrbit D_s w_s p := by
    intro D_s cs_s w_s hO hw p q hp hqp
    have hq : q < 4 * D_s.length := ((hO.2.2.2.2.2.2.2 w_s hw).1 p hp).2.2.2.2.2.1 q hqp |>.1
    have hpq : p ∈ circleOfFlat D_s w_s q := (h_mem_symm D_s cs_s w_s hO hw p q hp hq).mp hqp
    have h_ext : ∀ x, x ∈ circleOfFlat D_s w_s q ↔ x ∈ circleOfFlat D_s w_s p := fun x =>
      ⟨fun hxq => h_mem_trans D_s cs_s w_s hO hw p q x hp hqp hxq,
       fun hxp => h_mem_trans D_s cs_s w_s hO hw q p x hq hpq hxp⟩
    unfold cpucIsOpenOrbit
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, List.all_eq_true]
    exact ⟨fun h x hxp => h x ((h_ext x).mpr hxp), fun h x hxq => h x ((h_ext x).mp hxq)⟩

  
  have hPort4m_v0' : 4 * m + 1 ∈ circleOfFlat crs' v0' (4 * m) ∧
      4 * m + 3 ∈ circleOfFlat crs' v0' (4 * m + 2) := by
    have hp0_lt : 4 * m < 4 * crs'.length := by rw [hcrs'_len]; omega
    have hp2_lt : 4 * m + 2 < 4 * crs'.length := by rw [hcrs'_len]; omega
    have hres0 : sigmaResFlat v0' (4 * m) = 4 * m + 1 := by
      unfold sigmaResFlat
      have hd : (4 * m) / 4 = m := by omega
      have hm0 : (4 * m) % 4 = 0 := by omega
      rw [hd, hm0]
      dsimp only
      rw [hv0'_m]
      rfl
    have hres2 : sigmaResFlat v0' (4 * m + 2) = 4 * m + 3 := by
      unfold sigmaResFlat
      have hd : (4 * m + 2) / 4 = m := by omega
      have hm2 : (4 * m + 2) % 4 = 2 := by omega
      rw [hd, hm2]
      dsimp only
      rw [hv0'_m]
      rfl
    have h0_in := (hOV0.1 (4 * m) hp0_lt).2.2.2.2.1
    have h0_step := ((hOV0.1 (4 * m) hp0_lt).2.2.2.2.2.1 (4 * m) h0_in).2.2
    rw [hres0] at h0_step
    have h2_in := (hOV0.1 (4 * m + 2) hp2_lt).2.2.2.2.1
    have h2_step := ((hOV0.1 (4 * m + 2) hp2_lt).2.2.2.2.2.1 (4 * m + 2) h2_in).2.2
    rw [hres2] at h2_step
    exact ⟨h0_step, h2_step⟩

  have hIncl_v0' : ∀ x : ℕ, 4 * m ≤ x → x < 4 * (m + 1) →
      x ∈ circleOfFlat crs' v0' (4 * m) ∨ x ∈ circleOfFlat crs' v0' (4 * m + 2) := by
    intro x hx1 hx2
    have hp0_lt : 4 * m < 4 * crs'.length := by rw [hcrs'_len]; omega
    have hp2_lt : 4 * m + 2 < 4 * crs'.length := by rw [hcrs'_len]; omega
    have h4 : x = 4 * m ∨ x = 4 * m + 1 ∨ x = 4 * m + 2 ∨ x = 4 * m + 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl
    · exact Or.inl (hOV0.1 (4 * m) hp0_lt).2.2.2.2.1
    · exact Or.inl hPort4m_v0'.1
    · exact Or.inr (hOV0.1 (4 * m + 2) hp2_lt).2.2.2.2.1
    · exact Or.inr hPort4m_v0'.2

  have hIncl_v1' : ∀ x : ℕ, 4 * m ≤ x → x < 4 * (m + 1) →
      x ∈ circleOfFlat crs' v1' (4 * m) ∨ x ∈ circleOfFlat crs' v1' (4 * m + 1) := by
    intro x hx1 hx2
    have hp0_lt : 4 * m < 4 * crs'.length := by rw [hcrs'_len]; omega
    have hp1_lt : 4 * m + 1 < 4 * crs'.length := by rw [hcrs'_len]; omega
    have hres0 : sigmaResFlat v1' (4 * m) = 4 * m + 3 := by
      unfold sigmaResFlat
      have hd : (4 * m) / 4 = m := by omega
      have hm0 : (4 * m) % 4 = 0 := by omega
      rw [hd, hm0]
      dsimp only
      rw [hv1'_m]
      rfl
    have hres1 : sigmaResFlat v1' (4 * m + 1) = 4 * m + 2 := by
      unfold sigmaResFlat
      have hd : (4 * m + 1) / 4 = m := by omega
      have hm1 : (4 * m + 1) % 4 = 1 := by omega
      rw [hd, hm1]
      dsimp only
      rw [hv1'_m]
      rfl
    have h0_in := (hOV1.1 (4 * m) hp0_lt).2.2.2.2.1
    have h0_step := ((hOV1.1 (4 * m) hp0_lt).2.2.2.2.2.1 (4 * m) h0_in).2.2
    rw [hres0] at h0_step
    have h1_in := (hOV1.1 (4 * m + 1) hp1_lt).2.2.2.2.1
    have h1_step := ((hOV1.1 (4 * m + 1) hp1_lt).2.2.2.2.2.1 (4 * m + 1) h1_in).2.2
    rw [hres1] at h1_step
    have h4 : x = 4 * m ∨ x = 4 * m + 1 ∨ x = 4 * m + 2 ∨ x = 4 * m + 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl
    · exact Or.inl h0_in
    · exact Or.inr h1_in
    · exact Or.inr h1_step
    · exact Or.inl h0_step

  
  have hBrPrevPw := hBridge.1
  have hBrNewPw := hBridge.2.1
  have hBrIota := hBridge.2.2.1
  have hBrIotaInj := hBridge.2.2.2.1
  have hBrSmEq := hBridge.2.2.2.2.2.2.1
  have hBrOpFst := hBridge.2.2.2.2.2.2.2.1
  have hBrGluesNd := hBridge.2.2.2.2.2.2.2.2.1
  have hBrOpenNd := hBridge.2.2.2.2.2.2.2.2.2.1
  have hBrPermNodes := hBridge.2.2.2.2.2.2.2.2.2.2.1
  have hBrGlues := hBridge.2.2.2.2.2.2.2.2.2.2.2.1
  have hBrBNew := hBridge.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBrOpMem := hBridge.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBrDyn := hBridge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hDyn0 := hBrDyn v0 false hv0
  have hDyn1 := hBrDyn v0 true hv0

  
  have hm_lt_crs' : m < crs'.length := by rw [hcrs'_len]; omega
  have hDotM := hDotNew v0' f0' v1' f1' m outM hLbl0' hLbl1' hm_lt_crs' hv0'_m hv1'_set

  
  by_cases hf01 : f0_prev = f1_prev
  swap
  · have h_not : ¬(v0 = v0 ∧ f0_prev = f1_prev) := fun h => hf01 h.2
    rw [if_neg h_not]
    have hNotPA : ¬CpucUstPassiveAgree crs' v0' f0' f1' m := by
      intro hPA
      have hProjEq : cpucUstProjSubLabel crs v0 f1' = cpucUstProjSubLabel crs v0 f0' := by
        unfold cpucUstProjSubLabel
        apply List.map_congr_left
        intro q hq_mem
        have hq : q < 4 * m := List.mem_range.mp hq_mem
        cases ho : cpucIsOpenOrbit crs v0 q
        · simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hC_eq, hq_cl'⟩ := hDyn0.2.2.2.1 q hq ho
          have hq_lt' : q < 4 * crs'.length := by rw [hcrs'_len]; omega
          have hp0_lt' : 4 * m < 4 * crs'.length := by rw [hcrs'_len]; omega
          have hp2_lt' : 4 * m + 2 < 4 * crs'.length := by rw [hcrs'_len]; omega
          have hq0 : q ∉ circleOfFlat crs' v0' (4 * m) := by
            intro hmem
            have hrev := (h_mem_symm crs' (cs ++ [s]) v0' hOrbNew hv0'_len (4 * m) q hp0_lt' hq_lt').mp hmem
            have hlt := ((hOV_prev.1 q hq).2.2.2.2.2.1 (4 * m) ((hC_eq (4 * m)).mp hrev)).1
            omega
          have hq2 : q ∉ circleOfFlat crs' v0' (4 * m + 2) := by
            intro hmem
            have hrev := (h_mem_symm crs' (cs ++ [s]) v0' hOrbNew hv0'_len (4 * m + 2) q hp2_lt' hq_lt').mp hmem
            have hlt := ((hOV_prev.1 q hq).2.2.2.2.2.1 (4 * m + 2) ((hC_eq (4 * m + 2)).mp hrev)).1
            omega
          exact hPA q hq_lt' hq_cl' hq0 hq2
        · simp only [↓reduceIte]
      rw [hProj1, hProj0] at hProjEq
      exact hf01 hProjEq.symm
    have hCoeff0 := hDotM.1 hNotPA
    change (0 : ℚ) = (cpucSubEdgeCoeff crs' v0' f0' v1' f1' m outM : ℚ)
    rw [hCoeff0, Int.cast_zero]

  
  subst hf01
  rw [if_pos ⟨rfl, rfl⟩]

  
  let negBefore := ((crs'.take m).filter (fun x => !crossingIsPos x)).length
  let onesBefore := ((v0'.take m).filter (fun b => b)).length
  let sgn : ℤ := if (onesBefore + negBefore) % 2 == 0 then 1 else -1
  have hIntEven : ∀ a : ℤ, khIntEven a = true ↔ Even a :=
    hTF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTakeCrs : crs'.take m = crs := by
    dsimp [crs']
    rw [List.take_append_of_le_length (le_of_eq rfl), List.take_length]
  have hTakeV0 : v0'.take m = v0 := by
    dsimp [v0']
    rw [List.take_append_of_le_length (le_of_eq hv0.symm), ← hv0, List.take_length]
  have hHomExpr : leeHomGrading crs v0 = (onesBefore : ℤ) - (negBefore : ℤ) := by
    unfold leeHomGrading numNegCrossings
    dsimp [onesBefore, negBefore]
    rw [hTakeCrs, hTakeV0]
  have hEvenEq : khIntEven (leeHomGrading crs v0) = ((onesBefore + negBefore) % 2 == 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [hIntEven, hHomExpr, Int.even_sub, ← Int.even_add, ← Nat.cast_add,
        Int.even_coe_nat, Nat.even_iff, beq_iff_eq]
  have hSgnEq : (if khIntEven (leeHomGrading crs v0) then (1 : ℚ) else -1) = (sgn : ℚ) := by
    dsimp [sgn]
    rw [hEvenEq]
    cases ((onesBefore + negBefore) % 2 == 0) <;> simp

  
  have hPA : CpucUstPassiveAgree crs' v0' f0' f1' m := by
    intro q hq_lt' hq_cl' hq0 hq2
    have hq_lt : q < 4 * m := by
      by_contra hge
      have hge' : 4 * m ≤ q := by omega
      have hlt4 : q < 4 * (m + 1) := by rw [hcrs'_len] at hq_lt'; exact hq_lt'
      rcases hIncl_v0' q hge' hlt4 with h0 | h2
      · exact hq0 h0
      · exact hq2 h2
    have hq_cl_prev : cpucIsOpenOrbit crs v0 q = false := by
      cases ho : cpucIsOpenOrbit crs v0 q
      · rfl
      · exfalso
        obtain ⟨ha_in, hpa_in⟩ := hOV_prev.2.2.2.2.2.2.2.2.2 q hq_lt ho
        obtain ⟨nd, hnd_lt, hnd_eq⟩ := List.mem_iff_getElem.mp ha_in
        have hnd_getD : bPrev.getD nd 0 = cpucOrbitBdryArc crs v0 q := by
          rw [h_getD_lt bPrev 0 nd hnd_lt]
          exact hnd_eq
        have h_iota_nd : ι nd = cpucSubPortOfArc crs (cpucOrbitBdryArc crs v0 q) := by
          dsimp [ι, cpucUstNodePort]
          rw [if_pos hnd_lt, hnd_getD]
        have hpa_lt : ι nd < 4 * m := by
          rw [h_iota_nd]
          exact (hOrbPrev.2.2.2.2.1 _ ha_in).1
        have hq_in_prev : q ∈ circleOfFlat crs v0 (ι nd) := by
          rw [← h_iota_nd] at hpa_in
          exact (h_mem_symm crs cs v0 hOrbPrev hv0 q (ι nd) hq_lt hpa_lt).mp hpa_in
        have hq_in_new : q ∈ circleOfFlat crs' v0' (ι nd) :=
          hDyn0.2.2.2.2.1 nd hnd_lt q hq_in_prev
        have hbPrev_sub : (subFrontier crs).length = bPrev.length := rfl
        have hnd_nodes : nd < bPrev.length + 4 := by omega
        have hiota_lt' : ι nd < 4 * crs'.length := by
          rw [hcrs'_len]; exact (hBrIota nd hnd_nodes).1
        have hnd_cl' : cpucIsOpenOrbit crs' v0' (ι nd) = false := by
          have := h_open_eq_of_mem crs' (cs ++ [s]) v0' hOrbNew hv0'_len (ι nd) q hiota_lt' hq_in_new
          rw [hq_cl'] at this
          exact this.symm
        obtain ⟨i, hi_lt, hnd_loop⟩ := (hDyn0.2.2.2.2.2.2.2.2.2.1 nd hnd_nodes).1.mp hnd_cl'
        have hLoopI := hDyn0.2.2.2.2.2.2.2.1 i hi_lt
        obtain ⟨nd2, hnd2_loop, hnd2_ge⟩ := hLoopI.2.2.2.1
        have hnd2_nodes : nd2 < bPrev.length + 4 := (hLoopI.2.2.1 nd2 hnd2_loop).1
        have hhd_nodes : (sm0.loops.getD i []).headD 0 < bPrev.length + 4 := by
          have hne := hLoopI.1
          cases hl : sm0.loops.getD i [] with
          | nil => exact absurd hl hne
          | cons hd tl =>
              have hmem : hd ∈ sm0.loops.getD i [] := by rw [hl]; exact List.mem_cons_self
              simpa [hl] using (hLoopI.2.2.1 hd hmem).1
        have hEqv1 := (hLoopI.2.2.2.2.1 nd hnd_nodes).mp hnd_loop
        have hEqv2 := (hLoopI.2.2.2.2.1 nd2 hnd2_nodes).mp hnd2_loop
        have hEqv12 := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hEqv1) hEqv2
        have hnd2_in : ι nd2 ∈ circleOfFlat crs' v0' (ι nd) :=
          (hDyn0.2.2.2.2.2.1 nd hnd_nodes nd2 hnd2_nodes).mpr hEqv12
        have hiota2_lt' : ι nd2 < 4 * crs'.length := by
          rw [hcrs'_len]; exact (hBrIota nd2 hnd2_nodes).1
        have hnd_in2 : ι nd ∈ circleOfFlat crs' v0' (ι nd2) :=
          (h_mem_symm crs' (cs ++ [s]) v0' hOrbNew hv0'_len (ι nd) (ι nd2) hiota_lt' hiota2_lt').mp hnd2_in
        have hq_in2 : q ∈ circleOfFlat crs' v0' (ι nd2) :=
          h_mem_trans crs' (cs ++ [s]) v0' hOrbNew hv0'_len (ι nd2) (ι nd) q hiota2_lt' hnd_in2 hq_in_new
        have hiota2_ge : 4 * m ≤ ι nd2 := by
          dsimp [ι, cpucUstNodePort]
          rw [if_neg (by omega)]
          omega
        have hiota2_lt4 : ι nd2 < 4 * (m + 1) := (hBrIota nd2 hnd2_nodes).1
        have hp0_lt' : 4 * m < 4 * crs'.length := by rw [hcrs'_len]; omega
        have hp2_lt' : 4 * m + 2 < 4 * crs'.length := by rw [hcrs'_len]; omega
        rcases hIncl_v0' (ι nd2) hiota2_ge hiota2_lt4 with h2_0 | h2_2
        · exact hq0 (h_mem_trans crs' (cs ++ [s]) v0' hOrbNew hv0'_len (4 * m) (ι nd2) q hp0_lt' h2_0 hq_in2)
        · exact hq2 (h_mem_trans crs' (cs ++ [s]) v0' hOrbNew hv0'_len (4 * m + 2) (ι nd2) q hp2_lt' h2_2 hq_in2)
    rw [hOld1 q hq_lt hq_cl_prev, hOld0 q hq_lt hq_cl_prev]

  
  let kB := bPrev.length
  let nNodes := kB + 4
  let col := subFrontierCol crs cs
  let bNew := subFrontier crs'
  let col' := subFrontierCol crs' (cs ++ [s])
  let c01 := khCyclesOfMatchings M0 M0
  let nF := c01.length
  let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
  let nL0 := sm0.loops.length
  let nL1 := sm1.loops.length
  let nVerts := nF + 1 + nL0 + nL1
  let smBase := khSmoothCrossing bPrev [] c false
  let glues := smBase.glues
  let openPairs := smBase.openPairs
  let openNds := openPairs.map Prod.snd

  have hSubPrev : IsSubCheckerboard crs cs := (hCob.2.2.2 crs cs c s hSub).1
  have hBipPrev : IsBipartiteFrontier bPrev col := hCob.2.1 crs cs hSubPrev
  have hBipNew : IsBipartiteFrontier bNew col' := hCob.2.1 crs' (cs ++ [s]) hSub
  have hMatch0 : IsBipartiteMatching bPrev col M0 := hOV_prev.2.2.2.2.2.2.2.1
  have hMatchSm0 : IsBipartiteMatching bNew col' sm0.mNew := by
    rw [hM0']; exact hOV0.2.2.2.2.2.2.2.1
  have hMatchSm1 : IsBipartiteMatching bNew col' sm1.mNew := by
    rw [hM1']; exact hOV1.2.2.2.2.2.2.2.1

  have hMG_prev := hMG.2 bPrev col hBipPrev
  have hMG_M0 := hMG_prev.2.2.2.2.1 M0 hMatch0
  have hMG_c01 := hMG_prev.2.2.2.2.2.2 M0 M0 hMatch0 hMatch0
  have hMG_new := hMG.2 bNew col' hBipNew
  have hMG_cOut := hMG_new.2.2.2.2.2.2 sm0.mNew sm1.mNew hMatchSm0 hMatchSm1

  have hbPrev_nodup : bPrev.Nodup := hBrPrevPw.nodup
  have hbNew_nodup : bNew.Nodup := hBrNewPw.nodup
  have hkB_sub : (subFrontier crs).length = kB := rfl
  have hSm0Glues : sm0.glues = glues := (hBrSmEq M0 false).1
  have hSm0Open : sm0.openPairs = openPairs := (hBrSmEq M0 false).2.1

  
  have h_partner_inv_all : ∀ (B_s : List ℕ) (col_s : ℕ → Bool) (M_s : KhMatching),
      IsBipartiteFrontier B_s col_s → IsBipartiteMatching B_s col_s M_s →
      ∀ u : ℕ, khPartner M_s (khPartner M_s u) = u := by
    intro B_s col_s M_s hBf hBm u
    have hM := (hMG.2 B_s col_s hBf).2.2.2.2.1 M_s hBm
    by_cases hu : u ∈ B_s
    · exact (hM.2.2.2.2 u hu).2.2.1
    · have h_fix : khPartner M_s u = u := by
        unfold khPartner
        cases hf : M_s.find? (fun p => Nat.beq p.1 u || Nat.beq p.2 u) with
        | none => rfl
        | some pq =>
            exfalso
            have hpq_mem : pq ∈ M_s := List.mem_of_find?_eq_some hf
            have hpq_pred := List.find?_some hf
            rcases Bool.or_eq_true_iff.mp hpq_pred with h1 | h2
            · have heq : pq.1 = u := (h_beq_t pq.1 u).mp h1
              exact hu (heq ▸ (hM.2.2.2.1 pq hpq_mem).1)
            · have heq : pq.2 = u := (h_beq_t pq.2 u).mp h2
              exact hu (heq ▸ (hM.2.2.2.1 pq hpq_mem).2.1)
      rw [h_fix, h_fix]

  
  have hc01_same : ∀ x ∈ bPrev, ∀ y ∈ bPrev,
      (khCycleIdxOfPt c01 x = khCycleIdxOfPt c01 y ↔ (y = x ∨ y = khPartner M0 x)) := by
    intro x hx y hy
    rw [hMG_c01.2.2.2.2 x hx y hy]
    have hInv := h_partner_inv_all bPrev col M0 hBipPrev hMatch0
    constructor
    · intro hEqv
      have hClosed : ∀ u v : ℕ,
          Relation.EqvGen (fun a b => khPartner M0 a = b ∨ khPartner M0 a = b) u v →
          ((u = x ∨ u = khPartner M0 x) ↔ (v = x ∨ v = khPartner M0 x)) := by
        intro u v h
        induction h with
        | rel a b hab =>
            have hab' : khPartner M0 a = b := hab.elim id id
            subst hab'
            constructor
            · rintro (rfl | rfl)
              · exact Or.inr rfl
              · exact Or.inl (hInv _)
            · rintro (h1 | h2)
              · right; rw [← h1, hInv a]
              · left; have := congrArg (khPartner M0) h2; rw [hInv a, hInv x] at this; exact this
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      exact (hClosed x y hEqv).mp (Or.inl rfl)
    · rintro (rfl | rfl)
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel x (khPartner M0 x) (Or.inl rfl)

  have hc01_cyc_len : ∀ d < nF, (c01.getD d []).length = 2 := by
    intro d hd
    have hCycD := hMG_c01.2.2.1 d hd
    let a := (c01.getD d []).headD 0
    have ha_in_cyc : a ∈ c01.getD d [] := by
      dsimp only [a]
      cases hl : c01.getD d [] with
      | nil => exact absurd hl hCycD.1
      | cons hd0 tl0 => exact List.mem_cons_self
    have ha_in_B : a ∈ bPrev := (hCycD.2.2 a ha_in_cyc).1
    have hd_eq : d = khCycleIdxOfPt c01 a := ((hMG_c01.2.2.2.1 a ha_in_B).2.2 d hd).mp ha_in_cyc
    let b := khPartner M0 a
    have hb_info := hMG_M0.2.2.2.2 a ha_in_B
    have hab_nd : [a, b].Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      exact ⟨by simp [b, hb_info.2.1.symm], ⟨by simp, List.nodup_nil⟩⟩
    have hcyc_nd : (c01.getD d []).Nodup := hCycD.2.1.nodup
    have hPerm : (c01.getD d []).Perm [a, b] := by
      rw [List.perm_ext_iff_of_nodup hcyc_nd hab_nd]
      intro z
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro hz
        have hz_B : z ∈ bPrev := (hCycD.2.2 z hz).1
        have hz_idx : d = khCycleIdxOfPt c01 z := ((hMG_c01.2.2.2.1 z hz_B).2.2 d hd).mp hz
        exact (hc01_same a ha_in_B z hz_B).mp (hd_eq.symm.trans hz_idx)
      · rintro (rfl | rfl)
        · exact ha_in_cyc
        · exact (hCycD.2.2 a ha_in_cyc).2.1
    exact hPerm.length_eq

  
  let nodeDisk (nd : ℕ) : ℕ :=
    if Nat.blt nd kB then khCycleIdxOfPt c01 (bPrev.getD nd 0) else nF
  have hNodeDisk_lt_kB : ∀ nd < kB, nodeDisk nd = khCycleIdxOfPt c01 (bPrev.getD nd 0) ∧ nodeDisk nd < nF := by
    intro nd hnd
    have hblt : Nat.blt nd kB = true := (h_blt_t nd kB).mpr hnd
    have hmem : bPrev.getD nd 0 ∈ bPrev := by
      rw [h_getD_lt bPrev 0 nd hnd]
      exact List.getElem_mem hnd
    dsimp only [nodeDisk]
    rw [hblt, if_pos rfl]
    exact ⟨rfl, (hMG_c01.2.2.2.1 _ hmem).1⟩
  have hNodeDisk_ge_kB : ∀ nd : ℕ, kB ≤ nd → nodeDisk nd = nF := by
    intro nd hge
    have hblt : Nat.blt nd kB = false := (h_blt_f nd kB).mpr hge
    dsimp only [nodeDisk]
    rw [hblt]
    rfl
  have hNodeDisk_lt_verts : ∀ nd : ℕ, nodeDisk nd < nVerts := by
    intro nd
    by_cases hlt : nd < kB
    · have := (hNodeDisk_lt_kB nd hlt).2; omega
    · rw [hNodeDisk_ge_kB nd (by omega)]; omega

  let pairs1 : List (ℕ × ℕ) := sm0.glues.map (fun g => (nodeDisk g.1, nodeDisk g.2))
  let pairs2 : List (ℕ × ℕ) := (List.range nL0).flatMap (fun i =>
    (sm0.loops.getD i []).map (fun nd => (nF + 1 + i, nodeDisk nd)))
  let pairs3 : List (ℕ × ℕ) := (List.range nL1).flatMap (fun j =>
    (sm1.loops.getD j []).map (fun nd => (nF + 1 + nL0 + j, nodeDisk nd)))
  let pairs : List (ℕ × ℕ) := pairs1 ++ pairs2 ++ pairs3

  have hPairs_lt : ∀ e ∈ pairs, e.1 < nVerts ∧ e.2 < nVerts := by
    intro e he
    simp only [pairs, List.mem_append] at he
    rcases he with (he1 | he2) | he3
    · obtain ⟨g, _, rfl⟩ := List.mem_map.mp he1
      exact ⟨hNodeDisk_lt_verts g.1, hNodeDisk_lt_verts g.2⟩
    · obtain ⟨i, hi, hnd⟩ := List.mem_flatMap.mp he2
      obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hnd
      have hi_lt : i < nL0 := List.mem_range.mp hi
      exact ⟨by omega, hNodeDisk_lt_verts nd⟩
    · obtain ⟨j, hj, hnd⟩ := List.mem_flatMap.mp he3
      obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hnd
      have hj_lt : j < nL1 := List.mem_range.mp hj
      exact ⟨by omega, hNodeDisk_lt_verts nd⟩

  let par3 := pairs.foldl (fun p e => khUfUnion p e.1 e.2) (List.range nVerts)
  let rep (v : ℕ) : ℕ := khUfFindAux par3 nVerts v
  let vRoot : List ℕ := (List.range nVerts).map rep
  let roots : List ℕ := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
  let r_act : ℕ := rep nF

  have hUF_par3 := hUF nVerts pairs hPairs_lt
  have hvRoot_getD : ∀ (v d0 : ℕ), v < nVerts → vRoot.getD v d0 = rep v := by
    intro v d0 hv
    have hlen : vRoot.length = nVerts := by simp [vRoot]
    rw [h_getD_lt vRoot d0 v (by omega)]
    simp [vRoot]

  have hnF_lt : nF < nVerts := by omega
  have hr_act_lt : r_act < nVerts := (hUF_par3 nF hnF_lt).1
  have hr_act_idem : rep r_act = r_act := (hUF_par3 nF hnF_lt).2.1
  have hRoots_nodup : roots.Nodup := List.Nodup.filter _ List.nodup_range
  have hr_act_mem_roots : r_act ∈ roots := by
    simp only [roots, List.mem_filter, List.mem_range]
    refine ⟨hr_act_lt, ?_⟩
    rw [hvRoot_getD r_act r_act hr_act_lt, hr_act_idem]
    exact (h_beq_t r_act r_act).mpr rfl

  
  have hPermNd : (glues.flatMap (fun g => [g.1, g.2]) ++ openNds).Nodup :=
    hBrPermNodes.nodup_iff.mpr List.nodup_range
  have hGluesOpenDisj : ∀ x ∈ glues.flatMap (fun g => [g.1, g.2]), ∀ y ∈ openNds, x ≠ y :=
    (List.nodup_append.mp hPermNd).2.2

  
  let IsActVert (v : ℕ) : Prop := (∃ g ∈ glues, nodeDisk g.1 = v) ∨ (nF ≤ v ∧ v < nVerts)
  have hAct_lt : ∀ v : ℕ, IsActVert v → v < nVerts := by
    rintro v (⟨g, _, rfl⟩ | ⟨_, hv⟩)
    · exact hNodeDisk_lt_verts g.1
    · exact hv

  have hAct_rep : ∀ v : ℕ, IsActVert v → rep v = r_act := by
    intro v hvAct
    have hv_lt : v < nVerts := hAct_lt v hvAct
    dsimp [r_act, rep, par3]
    rw [(hUF_par3 v hv_lt).2.2 nF hnF_lt]
    rcases hvAct with ⟨g, hg, rfl⟩ | ⟨hge, hlt⟩
    · have hg_sm0 : g ∈ sm0.glues := by rw [hSm0Glues]; exact hg
      have hg2_ge : kB ≤ g.2 := (hBrGlues g hg).2.1
      have he_mem : (nodeDisk g.1, nF) ∈ pairs := by
        have h1 : (nodeDisk g.1, nodeDisk g.2) ∈ pairs1 := List.mem_map_of_mem hg_sm0
        rw [hNodeDisk_ge_kB g.2 hg2_ge] at h1
        exact List.mem_append_left _ (List.mem_append_left _ h1)
      exact Relation.EqvGen.rel _ _ he_mem
    · by_cases hv_eq : v = nF
      · subst hv_eq; exact Relation.EqvGen.refl nF
      · by_cases hv_cap : v < nF + 1 + nL0
        · let i := v - (nF + 1)
          have hi_lt : i < nL0 := by omega
          have hv_i : nF + 1 + i = v := by omega
          obtain ⟨nd0, hnd0_mem, hnd0_ge⟩ := (hDyn0.2.2.2.2.2.2.2.1 i hi_lt).2.2.2.1
          have he_mem : (v, nF) ∈ pairs := by
            have h2 : (nF + 1 + i, nodeDisk nd0) ∈ pairs2 := by
              rw [List.mem_flatMap]
              exact ⟨i, List.mem_range.mpr hi_lt, List.mem_map_of_mem hnd0_mem⟩
            rw [hv_i, hNodeDisk_ge_kB nd0 hnd0_ge] at h2
            exact List.mem_append_left _ (List.mem_append_right _ h2)
          exact Relation.EqvGen.rel _ _ he_mem
        · let j := v - (nF + 1 + nL0)
          have hj_lt : j < nL1 := by omega
          have hv_j : nF + 1 + nL0 + j = v := by omega
          obtain ⟨nd1, hnd1_mem, hnd1_ge⟩ := (hDyn1.2.2.2.2.2.2.2.1 j hj_lt).2.2.2.1
          have he_mem : (v, nF) ∈ pairs := by
            have h3 : (nF + 1 + nL0 + j, nodeDisk nd1) ∈ pairs3 := by
              rw [List.mem_flatMap]
              exact ⟨j, List.mem_range.mpr hj_lt, List.mem_map_of_mem hnd1_mem⟩
            rw [hv_j, hNodeDisk_ge_kB nd1 hnd1_ge] at h3
            exact List.mem_append_right _ h3
          exact Relation.EqvGen.rel _ _ he_mem

  have hLoopNd_act : ∀ nd : ℕ, nd < nNodes → nd ∉ openNds → IsActVert (nodeDisk nd) := by
    intro nd hnd_lt hnd_not_open
    by_cases hlt : nd < kB
    · have hmem_range : nd ∈ List.range nNodes := List.mem_range.mpr hnd_lt
      have hmem_union : nd ∈ glues.flatMap (fun g => [g.1, g.2]) ++ openNds :=
        hBrPermNodes.mem_iff.mpr hmem_range
      rcases List.mem_append.mp hmem_union with hgl | hop
      · obtain ⟨g, hg, hnd_g⟩ := List.mem_flatMap.mp hgl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd_g
        rcases hnd_g with rfl | rfl
        · exact Or.inl ⟨g, hg, rfl⟩
        · exfalso; have := (hBrGlues g hg).2.1; omega
      · exact absurd hop hnd_not_open
    · rw [hNodeDisk_ge_kB nd (by omega)]
      exact Or.inr ⟨le_refl nF, hnF_lt⟩

  have hPairs_act : ∀ e ∈ pairs, IsActVert e.1 ∧ IsActVert e.2 := by
    intro e he
    simp only [pairs, List.mem_append] at he
    rcases he with (he1 | he2) | he3
    · obtain ⟨g, hg_sm0, rfl⟩ := List.mem_map.mp he1
      have hg : g ∈ glues := by rw [← hSm0Glues]; exact hg_sm0
      have hg2_ge : kB ≤ g.2 := (hBrGlues g hg).2.1
      refine ⟨Or.inl ⟨g, hg, rfl⟩, ?_⟩
      rw [hNodeDisk_ge_kB g.2 hg2_ge]
      exact Or.inr ⟨le_refl nF, hnF_lt⟩
    · obtain ⟨i, hi, hnd⟩ := List.mem_flatMap.mp he2
      obtain ⟨nd, hnd_mem, rfl⟩ := List.mem_map.mp hnd
      have hi_lt : i < nL0 := List.mem_range.mp hi
      have hnd_info := (hDyn0.2.2.2.2.2.2.2.1 i hi_lt).2.2.1 nd hnd_mem
      exact ⟨Or.inr ⟨by omega, by omega⟩, hLoopNd_act nd hnd_info.1 hnd_info.2⟩
    · obtain ⟨j, hj, hnd⟩ := List.mem_flatMap.mp he3
      obtain ⟨nd, hnd_mem, rfl⟩ := List.mem_map.mp hnd
      have hj_lt : j < nL1 := List.mem_range.mp hj
      have hnd_info := (hDyn1.2.2.2.2.2.2.2.1 j hj_lt).2.2.1 nd hnd_mem
      exact ⟨Or.inr ⟨by omega, by omega⟩, hLoopNd_act nd hnd_info.1 hnd_info.2⟩

  have hNotAct_isolated : ∀ v < nVerts, ¬IsActVert v →
      ∀ y < nVerts, (rep y = rep v ↔ y = v) := by
    intro v hv_lt hvNot y hy_lt
    dsimp [rep, par3]
    rw [(hUF_par3 y hy_lt).2.2 v hv_lt]
    constructor
    · intro hEqv
      have hIso : ∀ a b : ℕ, Relation.EqvGen (fun x z => (x, z) ∈ pairs) a b →
          (a = v ↔ b = v) := by
        intro a b h
        induction h with
        | rel a b hab =>
            obtain ⟨haA, hbA⟩ := hPairs_act (a, b) hab
            have ha_ne : a ≠ v := fun heq => hvNot (heq ▸ haA)
            have hb_ne : b ≠ v := fun heq => hvNot (heq ▸ hbA)
            exact ⟨fun h1 => absurd h1 ha_ne, fun h2 => absurd h2 hb_ne⟩
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      exact (hIso y v hEqv).mpr rfl
    · rintro rfl; exact Relation.EqvGen.refl _

  have hRep_act_iff : ∀ v < nVerts, rep v = r_act ↔ IsActVert v := by
    intro v hv_lt
    constructor
    · intro hrep
      by_contra hvNot
      have hne : nF ≠ v := fun heq => hvNot (heq ▸ Or.inr ⟨le_refl nF, hnF_lt⟩)
      exact hne ((hNotAct_isolated v hv_lt hvNot nF hnF_lt).mp hrep.symm)
    · exact hAct_rep v

  have hPass_root : ∀ r ∈ roots, r ≠ r_act →
      r < nF ∧ (¬∃ g ∈ glues, nodeDisk g.1 = r) ∧ (∀ y < nVerts, vRoot.getD y 0 = r ↔ y = r) := by
    intro r hr_mem hr_ne
    simp only [roots, List.mem_filter, List.mem_range] at hr_mem
    obtain ⟨hr_lt, hr_beq⟩ := hr_mem
    have hr_rep : rep r = r := by
      have := (h_beq_t _ _).mp hr_beq
      rw [hvRoot_getD r r hr_lt] at this
      exact this
    have hr_notAct : ¬IsActVert r := fun hA => hr_ne (hr_rep.symm.trans (hAct_rep r hA))
    have hr_lt_nF : r < nF := by
      by_contra hge
      exact hr_notAct (Or.inr ⟨by omega, hr_lt⟩)
    have hr_no_glue : ¬∃ g ∈ glues, nodeDisk g.1 = r := fun hg => hr_notAct (Or.inl hg)
    refine ⟨hr_lt_nF, hr_no_glue, ?_⟩
    intro y hy_lt
    rw [hvRoot_getD y 0 hy_lt]
    have h_iso := hNotAct_isolated r hr_lt hr_notAct y hy_lt
    rw [hr_rep] at h_iso
    exact h_iso

  
  let edges := glues.map (fun (n1, _) => nodeDisk n1)
  let ndOfLbl (lbl : ℕ) : ℕ :=
    ((openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0
  let outRoots := cOut.map (fun cyc => nodeDisk (ndOfLbl (cyc.headD 0)))
  let stepCalc (acc : List (ℕ × ℕ × ℕ × ℕ)) (vCnt baseDots eCnt : ℕ)
      (outIdxs caps cups : List ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
    if acc.isEmpty then []
    else
      let kOut := outIdxs.length
      if Nat.blt (2 + eCnt) (kOut + vCnt) then []
      else
        let twoG := (2 + eCnt) - (kOut + vCnt)
        if !Nat.beq (twoG &&& 1) 0 then []
        else
          let g := twoG >>> 1
          let d0 := baseDots + g
          let wt := 1 <<< g
          let allCaps1 := khSumNatList (caps.map (fun i => 1 <<< i))
          let extraOpts : List (ℕ × ℕ × ℕ) :=
            [(0, allCaps1, 0)] ++
            caps.map (fun i => (1, allCaps1 - (1 <<< i), 0)) ++
            cups.map (fun j => (1, allCaps1, 1 <<< j))
          let compChoices : List (ℕ × ℕ × ℕ × ℕ) :=
            extraOpts.flatMap (fun (exD, b0M, b1M) =>
              let totD := d0 + exD
              if Nat.beq kOut 0 then
                if Nat.beq totD 1 then [(b0M, b1M, 0, wt)] else []
              else if Nat.ble 2 totD then []
              else
                let allOut1 := khSumNatList (outIdxs.map (fun idx => 1 <<< idx))
                if Nat.beq totD 1 then [(b0M, b1M, allOut1, wt)]
                else outIdxs.map (fun idx => (b0M, b1M, allOut1 - (1 <<< idx), wt)))
          if compChoices.isEmpty then []
          else
            acc.flatMap (fun (b0A, b1A, mA, wA) =>
              compChoices.map (fun (b0C, b1C, mC, wC) =>
                (b0A + b0C, b1A + b1C, mA + mC, wA * wC)))
  let stepF (acc : List (ℕ × ℕ × ℕ × ℕ)) (r : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
    stepCalc acc
      ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length
      (khSumNatList ((List.range nF).filterMap (fun i =>
        if Nat.beq (vRoot.getD i 0) r && khTestBit 0 i then some 1 else none)))
      (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
      ((List.range outRoots.length).filter (fun idx =>
        Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r))
      ((List.range nL0).filter (fun i => Nat.beq (vRoot.getD (nF + 1 + i) 0) r))
      ((List.range nL1).filter (fun i => Nat.beq (vRoot.getD (nF + 1 + nL0 + i) 0) r))

  have hStepCalcPass : ∀ (idx : ℕ) (acc : List (ℕ × ℕ × ℕ × ℕ)),
      stepCalc acc 1 0 0 [idx] [] [] = acc := by
    intro idx acc
    cases acc with
    | nil => rfl
    | cons q0 qs =>
        dsimp only [stepCalc, List.isEmpty, List.length, List.map, List.append, khSumNatList]
        have h1 : Nat.blt (2 + 0) (0 + 1 + 1) = false := by decide
        have h2 : (!Nat.beq (((2 + 0) - (0 + 1 + 1)) &&& 1) 0) = false := by decide
        have hb1 : Nat.beq (0 + 1) 0 = false := by decide
        have hb2 : Nat.ble 2 (0 + (0 >>> 1)) = false := by decide
        have hb3 : Nat.beq (0 + (0 >>> 1)) 1 = false := by decide
        have hb4 : 1 <<< (0 >>> 1) = 1 := by decide
        rw [ite_eq_right_iff.mpr (fun h => nomatch h),
            ite_eq_right_iff.mpr (fun h => by rw [h1] at h; nomatch h),
            ite_eq_right_iff.mpr (fun h => by rw [h2] at h; nomatch h)]
        simp only [List.append_nil, List.flatMap_singleton, Nat.add_zero, Nat.sub_self, Nat.mul_one,
          hb1, hb2, hb3, hb4, Bool.false_eq_true, ↓reduceIte, List.map_singleton]
        induction (q0 :: qs) with
        | nil => rfl
        | cons x xs ih =>
            rcases x with ⟨x1, x2, x3, x4⟩
            rw [List.flatMap_cons]
            dsimp only
            rw [List.singleton_append, ih]

  have hDeloopFold :
      khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 0 false true =
        roots.foldl stepF [(0, 0, 0, 1)] := by
    let par0 := List.range nVerts
    let par1_raw := sm0.glues.foldl (fun p (n1, n2) => khUfUnion p (nodeDisk n1) (nodeDisk n2)) par0
    let par2_raw := (List.range nL0).foldl (fun p i =>
      (sm0.loops.getD i []).foldl (fun p' nd => khUfUnion p' (nF + 1 + i) (nodeDisk nd)) p) par1_raw
    let par3_raw := (List.range nL1).foldl (fun p i =>
      (sm1.loops.getD i []).foldl (fun p' nd => khUfUnion p' (nF + 1 + nL0 + i) (nodeDisk nd)) p) par2_raw
    have hPar1 : pairs1.foldl (fun p e => khUfUnion p e.1 e.2) par0 = par1_raw := by
      dsimp only [pairs1, par1_raw]
      rw [List.foldl_map]
    have hPar2 : pairs2.foldl (fun p e => khUfUnion p e.1 e.2) par1_raw = par2_raw := by
      dsimp only [pairs2, par2_raw]
      rw [List.foldl_flatMap]
      have hfn : (fun p i => ((sm0.loops.getD i []).map (fun nd => (nF + 1 + i, nodeDisk nd))).foldl
          (fun p' e => khUfUnion p' e.1 e.2) p) =
          (fun p i => (sm0.loops.getD i []).foldl (fun p' nd => khUfUnion p' (nF + 1 + i) (nodeDisk nd)) p) := by
        funext p i
        exact List.foldl_map
      rw [hfn]
    have hPar3 : pairs3.foldl (fun p e => khUfUnion p e.1 e.2) par2_raw = par3_raw := by
      dsimp only [pairs3, par3_raw]
      rw [List.foldl_flatMap]
      have hfn : (fun p j => ((sm1.loops.getD j []).map (fun nd => (nF + 1 + nL0 + j, nodeDisk nd))).foldl
          (fun p' e => khUfUnion p' e.1 e.2) p) =
          (fun p j => (sm1.loops.getD j []).foldl (fun p' nd => khUfUnion p' (nF + 1 + nL0 + j) (nodeDisk nd)) p) := by
        funext p j
        exact List.foldl_map
      rw [hfn]
    have hParEq : par3_raw = par3 := by
      dsimp only [par3, pairs]
      rw [List.foldl_append, List.foldl_append, hPar1, hPar2, hPar3]
    unfold khHorizDeloopAllBits
    change (let vRoot_r : List ℕ := (List.range nVerts).map (fun v => khUfFindAux par3_raw nVerts v)
      let roots_r := (List.range nVerts).filter (fun r => Nat.beq (vRoot_r.getD r r) r)
      let edges_r := sm0.glues.map (fun (n1, _) => nodeDisk n1)
      let ndOfLbl_r (lbl : ℕ) : ℕ :=
        ((sm0.openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0
      let outRoots_r := cOut.map (fun cyc => nodeDisk (ndOfLbl_r (cyc.headD 0)))
      roots_r.foldl (fun acc r =>
        if acc.isEmpty then []
        else
          let vVerts := (List.range nVerts).filter (fun v => Nat.beq (vRoot_r.getD v 0) r)
          let vCnt := vVerts.length
          let baseDots := khSumNatList ((List.range nF).filterMap (fun i =>
            if Nat.beq (vRoot_r.getD i 0) r && khTestBit 0 i then some 1 else none))
          let eCnt := (edges_r.filter (fun e => Nat.beq (vRoot_r.getD e 0) r)).length
          let outIdxs := (List.range outRoots_r.length).filter (fun idx =>
            Nat.beq (vRoot_r.getD (outRoots_r.getD idx 0) 0) r)
          let kOut := outIdxs.length
          if Nat.blt (2 + eCnt) (kOut + vCnt) then []
          else
            let twoG := (2 + eCnt) - (kOut + vCnt)
            if !Nat.beq (twoG &&& 1) 0 then []
            else
              let g := twoG >>> 1
              let d0 := baseDots + g
              let wt := 1 <<< g
              let caps := (List.range nL0).filter (fun i => Nat.beq (vRoot_r.getD (nF + 1 + i) 0) r)
              let cups := (List.range nL1).filter (fun i => Nat.beq (vRoot_r.getD (nF + 1 + nL0 + i) 0) r)
              let allCaps1 := khSumNatList (caps.map (fun i => 1 <<< i))
              let extraOpts : List (ℕ × ℕ × ℕ) :=
                [(0, allCaps1, 0)] ++
                caps.map (fun i => (1, allCaps1 - (1 <<< i), 0)) ++
                cups.map (fun j => (1, allCaps1, 1 <<< j))
              let compChoices : List (ℕ × ℕ × ℕ × ℕ) :=
                extraOpts.flatMap (fun (exD, b0M, b1M) =>
                  let totD := d0 + exD
                  if Nat.beq kOut 0 then
                    if Nat.beq totD 1 then [(b0M, b1M, 0, wt)] else []
                  else if Nat.ble 2 totD then []
                  else
                    let allOut1 := khSumNatList (outIdxs.map (fun idx => 1 <<< idx))
                    if Nat.beq totD 1 then [(b0M, b1M, allOut1, wt)]
                    else outIdxs.map (fun idx => (b0M, b1M, allOut1 - (1 <<< idx), wt)))
              if compChoices.isEmpty then []
              else
                acc.flatMap (fun (b0A, b1A, mA, wA) =>
                  compChoices.map (fun (b0C, b1C, mC, wC) =>
                    (b0A + b0C, b1A + b1C, mA + mC, wA * wC)))) [(0, 0, 0, 1)]) =
      roots.foldl stepF [(0, 0, 0, 1)]
    rw [hParEq, hSm0Glues, hSm0Open]

  
  have hTestBitZero : ∀ i : ℕ, khTestBit 0 i = false := by
    intro i
    unfold khTestBit
    rw [Nat.zero_shiftRight, Nat.zero_and]
    rfl
  have hBaseDotsZero : ∀ r : ℕ,
      khSumNatList ((List.range nF).filterMap (fun i =>
        if Nat.beq (vRoot.getD i 0) r && khTestBit 0 i then some 1 else none)) = 0 := by
    intro r
    suffices hnil : (List.range nF).filterMap (fun i =>
        if Nat.beq (vRoot.getD i 0) r && khTestBit 0 i then some 1 else none) = [] by
      rw [hnil]; rfl
    rw [List.filterMap_eq_nil_iff]
    intro i _
    rw [hTestBitZero i, Bool.and_false]
    rfl

  
  let μ0 := cpucUstMatchAdj bPrev M0 false
  have hMatchAdj_lt_kB : ∀ (res : Bool) (nd : ℕ), nd < kB →
      cpucUstMatchAdj bPrev M0 res nd = μ0 nd := by
    intro res nd hnd
    have hblt : Nat.blt nd kB = true := (h_blt_t nd kB).mpr hnd
    unfold cpucUstMatchAdj μ0 cpucUstMatchAdj
    dsimp only
    rw [hblt, if_pos rfl, if_pos rfl]

  have hNdLbl_bPrev : ∀ lbl ∈ bNew, ndOfLbl lbl < kB →
      bPrev.getD (ndOfLbl lbl) 0 = lbl ∧ lbl ∈ bPrev := by
    intro lbl hlbl hnd_lt
    have hBNew_lbl := hBrBNew lbl hlbl
    have hnd_nodes : ndOfLbl lbl < (subFrontier crs).length + 4 := hBNew_lbl.2.1
    have hArc1 := (hBrIota (ndOfLbl lbl) hnd_nodes).2
    have hIotaEq : cpucUstNodePort crs (ndOfLbl lbl) = cpucSubPortOfArc crs' lbl := hBNew_lbl.2.2.2.1
    rw [hIotaEq, (hOrbNew.2.2.2.2.1 lbl hlbl).2.1] at hArc1
    have hApp : (subFrontier crs ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1]).getD (ndOfLbl lbl) 0 =
        bPrev.getD (ndOfLbl lbl) 0 :=
      List.getD_append bPrev [c.1, c.2.1, c.2.2.1, c.2.2.2.1] 0 (ndOfLbl lbl) hnd_lt
    rw [hApp] at hArc1
    refine ⟨hArc1.symm, ?_⟩
    rw [← hArc1.symm, h_getD_lt bPrev 0 (ndOfLbl lbl) hnd_lt]
    exact List.getElem_mem hnd_lt

  
  have hUngluedPair : ∀ nd1 < kB,
      nd1 ∉ glues.flatMap (fun g => [g.1, g.2]) →
      μ0 nd1 ∉ glues.flatMap (fun g => [g.1, g.2]) →
      let nd2 := μ0 nd1
      let a1 := bPrev.getD nd1 0
      let a2 := bPrev.getD nd2 0
      a1 ∈ bNew ∧ a2 ∈ bNew ∧ a2 ≠ a1 ∧
      ndOfLbl a1 = nd1 ∧ ndOfLbl a2 = nd2 ∧
      (∀ x ∈ circleOfFlat crs' v0' (ι nd1), x < 4 * m) ∧
      khPartner sm0.mNew a1 = a2 ∧ khPartner sm0.mNew a2 = a1 ∧
      khPartner sm1.mNew a1 = a2 ∧ khPartner sm1.mNew a2 = a1 := by
    intro nd1 hnd1_kB hnd1_ng hnd2_ng nd2 a1 a2
    have hμ0_info := hDyn0.2.2.1 nd1 hnd1_kB
    have hnd2_kB : nd2 < kB := hμ0_info.1
    have hnd1_nodes : nd1 < nNodes := by omega
    have hnd2_nodes : nd2 < nNodes := by omega
    have hμ0_inv := hDyn0.2.1 nd1 (by omega)
    have hμ0_nd2 : μ0 nd2 = nd1 := hμ0_inv.2.1
    have hnd_ne : nd2 ≠ nd1 := hμ0_inv.2.2
    have hnd1_open : nd1 ∈ openNds := by
      have hm1 := hBrPermNodes.mem_iff.mpr (List.mem_range.mpr hnd1_nodes)
      rcases List.mem_append.mp hm1 with hgl | hop
      · exact absurd hgl hnd1_ng
      · exact hop
    have hnd2_open : nd2 ∈ openNds := by
      have hm2 := hBrPermNodes.mem_iff.mpr (List.mem_range.mpr hnd2_nodes)
      rcases List.mem_append.mp hm2 with hgl | hop
      · exact absurd hgl hnd2_ng
      · exact hop
    obtain ⟨p1, hp1_mem, hp1_snd⟩ := List.mem_map.mp hnd1_open
    obtain ⟨p2, hp2_mem, hp2_snd⟩ := List.mem_map.mp hnd2_open
    obtain ⟨hp1_B, hp1_nd⟩ := hBrOpMem p1 hp1_mem
    obtain ⟨hp2_B, hp2_nd⟩ := hBrOpMem p2 hp2_mem
    have hndOf1 : ndOfLbl p1.1 = nd1 := hp1_nd.symm.trans hp1_snd
    have hndOf2 : ndOfLbl p2.1 = nd2 := hp2_nd.symm.trans hp2_snd
    have ha1_eq : a1 = p1.1 := by
      have := (hNdLbl_bPrev p1.1 hp1_B (by rw [hndOf1]; exact hnd1_kB)).1
      rw [hndOf1] at this; exact this
    have ha2_eq : a2 = p2.1 := by
      have := (hNdLbl_bPrev p2.1 hp2_B (by rw [hndOf2]; exact hnd2_kB)).1
      rw [hndOf2] at this; exact this
    have ha1_bNew : a1 ∈ bNew := ha1_eq ▸ hp1_B
    have ha2_bNew : a2 ∈ bNew := ha2_eq ▸ hp2_B
    have hndOf_a1 : ndOfLbl a1 = nd1 := by rw [ha1_eq]; exact hndOf1
    have hndOf_a2 : ndOfLbl a2 = nd2 := by rw [ha2_eq]; exact hndOf2
    have ha2_ne_a1 : a2 ≠ a1 := fun heq => hnd_ne (by rw [← hndOf_a2, ← hndOf_a1, heq])

    have hResPair : ∀ res : Bool,
        (∀ x ∈ circleOfFlat crs' (v0 ++ [res]) (ι nd1), x < 4 * m) ∧
        khPartner (khSmoothCrossing bPrev M0 c res).mNew a1 = a2 ∧
        khPartner (khSmoothCrossing bPrev M0 c res).mNew a2 = a1 := by
      intro res
      have hDynR := hBrDyn v0 res hv0
      let μR := cpucUstMatchAdj bPrev M0 res
      let R_sm (u w : ℕ) : Prop :=
        u < (subFrontier crs).length + 4 ∧ w < (subFrontier crs).length + 4 ∧
        (μR u = w ∨ (u, w) ∈ glues ∨ (w, u) ∈ glues)
      have hEqvPair : ∀ w : ℕ, Relation.EqvGen R_sm nd1 w ↔ (w = nd1 ∨ w = nd2) := by
        intro w
        constructor
        · intro hEqv
          have hInvSet : ∀ u z : ℕ, Relation.EqvGen R_sm u z →
              ((u = nd1 ∨ u = nd2) ↔ (z = nd1 ∨ z = nd2)) := by
            intro u z h
            induction h with
            | rel u z huz =>
                have ⟨hu_lt, hz_lt, hstep⟩ := huz
                have hsym_step : R_sm z u := by
                  refine ⟨hz_lt, hu_lt, ?_⟩
                  rcases hstep with hmu | hg1 | hg2
                  · left
                    have hinv_u : μR (μR u) = u := (hDynR.2.1 u hu_lt).2.1
                    rw [← hmu, hinv_u]
                  · exact Or.inr (Or.inr hg1)
                  · exact Or.inr (Or.inl hg2)
                have h_fwd : ∀ x y : ℕ, R_sm x y → (x = nd1 ∨ x = nd2) → (y = nd1 ∨ y = nd2) := by
                  intro x y hxy hx_in
                  rcases hx_in with hx1 | hx2
                  · rcases hxy.2.2 with hmu | hg1 | hg2
                    · rw [← hmu, hx1]; dsimp only [μR]; rw [hMatchAdj_lt_kB res nd1 hnd1_kB]; exact Or.inr rfl
                    · exfalso; rw [hx1] at hg1
                      exact hnd1_ng (List.mem_flatMap.mpr ⟨(nd1, y), hg1, List.mem_cons_self⟩)
                    · exfalso; rw [hx1] at hg2
                      exact hnd1_ng (List.mem_flatMap.mpr ⟨(y, nd1), hg2, List.mem_cons_of_mem _ List.mem_cons_self⟩)
                  · rcases hxy.2.2 with hmu | hg1 | hg2
                    · rw [← hmu, hx2]; dsimp only [μR]; rw [hMatchAdj_lt_kB res nd2 hnd2_kB, hμ0_nd2]; exact Or.inl rfl
                    · exfalso; rw [hx2] at hg1
                      exact hnd2_ng (List.mem_flatMap.mpr ⟨(nd2, y), hg1, List.mem_cons_self⟩)
                    · exfalso; rw [hx2] at hg2
                      exact hnd2_ng (List.mem_flatMap.mpr ⟨(y, nd2), hg2, List.mem_cons_of_mem _ List.mem_cons_self⟩)
                exact ⟨h_fwd u z huz, h_fwd z u hsym_step⟩
            | refl _ => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          exact (hInvSet nd1 w hEqv).mp (Or.inl rfl)
        · rintro (rfl | rfl)
          · exact Relation.EqvGen.refl _
          · apply Relation.EqvGen.rel
            refine ⟨by omega, by omega, Or.inl ?_⟩
            exact hMatchAdj_lt_kB res nd1 hnd1_kB

      have hLt4m : ∀ x ∈ circleOfFlat crs' (v0 ++ [res]) (ι nd1), x < 4 * m := by
        intro x hx
        have hi1_lt : ι nd1 < 4 * crs'.length := by
          rw [hcrs'_len]; exact (hBrIota nd1 (by omega)).1
        have hvr_len : (v0 ++ [res]).length = crs'.length := by simp [crs', m, hv0]
        have hx_lt' : x < 4 * crs'.length :=
          ((hOrbNew.2.2.2.2.2.2.2 (v0 ++ [res]) hvr_len).1 (ι nd1) hi1_lt).2.2.2.2.2.1 x hx |>.1
        have hx_lt4 : x < 4 * (crs.length + 1) := by rw [hcrs'_len] at hx_lt'; exact hx_lt'
        have hW := (hDynR.2.2.2.2.2.2.1 nd1 (by omega) x hx_lt4).mp hx
        rcases hW with ⟨nd, hnd_lt, _, hx_in⟩ | ⟨nd, hnd_ge, _, hEqv, _⟩
        · have hi_nd_lt : ι nd < 4 * m := by
            dsimp [ι, cpucUstNodePort]
            rw [if_pos hnd_lt]
            have hmem_b : bPrev.getD nd 0 ∈ bPrev := by
              rw [h_getD_lt bPrev 0 nd hnd_lt]; exact List.getElem_mem hnd_lt
            exact (hOrbPrev.2.2.2.2.1 _ hmem_b).1
          exact ((hOV_prev.1 (ι nd) hi_nd_lt).2.2.2.2.2.1 x hx_in).1
        · exfalso
          rcases (hEqvPair nd).mp hEqv with rfl | rfl <;> omega

      have hPartnerEq1 : khPartner (khSmoothCrossing bPrev M0 c res).mNew a1 = a2 := by
        have hSmM := hDynR.1
        rw [hSmM]
        have hvr_len : (v0 ++ [res]).length = crs'.length := by simp [crs', m, hv0]
        have hOVR := hOrbNew.2.2.2.2.2.2.2 (v0 ++ [res]) hvr_len
        have hnd2_in_nd1 : ι nd2 ∈ circleOfFlat crs' (v0 ++ [res]) (ι nd1) :=
          (hDynR.2.2.2.2.2.1 nd1 (by omega) nd2 (by omega)).mpr ((hEqvPair nd2).mpr (Or.inr rfl))
        have hi1_eq : ι nd1 = cpucSubPortOfArc crs' a1 := by
          rw [← hndOf_a1]; exact (hBrBNew a1 ha1_bNew).2.2.2.1
        have hi2_eq : ι nd2 = cpucSubPortOfArc crs' a2 := by
          rw [← hndOf_a2]; exact (hBrBNew a2 ha2_bNew).2.2.2.1
        have hi2_fix : sigmaArcFlat crs' (cpucSubPortOfArc crs' a2) = cpucSubPortOfArc crs' a2 := by
          rw [← hi2_eq, ← hndOf_a2]; exact (hBrBNew a2 ha2_bNew).2.2.2.2
        rw [hi1_eq, hi2_eq] at hnd2_in_nd1
        have hBdryInfo := hOVR.2.2.2.2.2.2.2.2.1 a1 ha1_bNew
        have hOr := (hBdryInfo.2.2.2.2 (cpucSubPortOfArc crs' a2) hnd2_in_nd1).mp hi2_fix
        rcases hOr with hEqPort | hEqPartnerPort
        · exfalso
          have := congrArg (fun p => (diagramAllArcsFlat crs').getD p 0) hEqPort
          rw [(hOrbNew.2.2.2.2.1 a2 ha2_bNew).2.1, (hOrbNew.2.2.2.2.1 a1 ha1_bNew).2.1] at this
          exact ha2_ne_a1 this
        · have := congrArg (fun p => (diagramAllArcsFlat crs').getD p 0) hEqPartnerPort
          rw [(hOrbNew.2.2.2.2.1 a2 ha2_bNew).2.1,
              (hOrbNew.2.2.2.2.1 _ hBdryInfo.1).2.1] at this
          exact this.symm
      have hMatchR : IsBipartiteMatching bNew col' (khSmoothCrossing bPrev M0 c res).mNew := by
        rw [hDynR.1]
        have hvr_len : (v0 ++ [res]).length = crs'.length := by simp [crs', m, hv0]
        exact (hOrbNew.2.2.2.2.2.2.2 (v0 ++ [res]) hvr_len).2.2.2.2.2.2.2.1
      have hPartnerEq2 : khPartner (khSmoothCrossing bPrev M0 c res).mNew a2 = a1 := by
        rw [← hPartnerEq1]
        exact h_partner_inv_all bNew col' _ hBipNew hMatchR a1
      exact ⟨hLt4m, hPartnerEq1, hPartnerEq2⟩

    obtain ⟨hLt0, hp0_1, hp0_2⟩ := hResPair false
    obtain ⟨_, hp1_1, hp1_2⟩ := hResPair true
    exact ⟨ha1_bNew, ha2_bNew, ha2_ne_a1, hndOf_a1, hndOf_a2, hLt0, hp0_1, hp0_2, hp1_1, hp1_2⟩

  
  have hActBdryIff : ∀ a ∈ bNew,
      (rep (nodeDisk (ndOfLbl a)) = r_act ↔
        cpucSubPortOfArc crs' a ∈ circleOfFlat crs' v0' (4 * m) ∨
        cpucSubPortOfArc crs' a ∈ circleOfFlat crs' v0' (4 * m + 2)) := by
    intro a ha
    let nd_a := ndOfLbl a
    have hBNew_a := hBrBNew a ha
    have hnda_nodes : nd_a < nNodes := hBNew_a.2.1
    have hnda_open : nd_a ∈ openNds := hBNew_a.2.2.1
    have hiota_a : ι nd_a = cpucSubPortOfArc crs' a := hBNew_a.2.2.2.1
    by_cases hlt : nd_a < kB
    · obtain ⟨ha_getD, ha_bPrev⟩ := hNdLbl_bPrev a ha hlt
      have hd_eq : nodeDisk nd_a = khCycleIdxOfPt c01 a := by
        rw [(hNodeDisk_lt_kB nd_a hlt).1, ha_getD]
      let d := khCycleIdxOfPt c01 a
      have hd_lt_nF : d < nF := (hMG_c01.2.2.2.1 a ha_bPrev).1
      have hd_lt_verts : d < nVerts := by omega
      let nd_b := μ0 nd_a
      have hμ_a := hDyn0.2.2.1 nd_a hlt
      have hndb_lt : nd_b < kB := hμ_a.1
      have hndb_getD : bPrev.getD nd_b 0 = khPartner M0 a := by
        dsimp [nd_b]; rw [hμ_a.2.1, ha_getD]
      have hnda_ng : nd_a ∉ glues.flatMap (fun g => [g.1, g.2]) :=
        fun hgl => hGluesOpenDisj nd_a hgl nd_a hnda_open rfl
      have hGlueD_iff : (∃ g ∈ glues, nodeDisk g.1 = d) ↔ (∃ g ∈ glues, g.1 = nd_b) := by
        constructor
        · rintro ⟨g, hg, hgd⟩
          have hg1_lt_kB : g.1 < kB := by
            by_contra hge
            rw [hNodeDisk_ge_kB g.1 (by omega)] at hgd
            omega
          rw [(hNodeDisk_lt_kB g.1 hg1_lt_kB).1] at hgd
          have hg1_mem : bPrev.getD g.1 0 ∈ bPrev := by
            rw [h_getD_lt bPrev 0 g.1 hg1_lt_kB]; exact List.getElem_mem hg1_lt_kB
          rcases (hc01_same a ha_bPrev (bPrev.getD g.1 0) hg1_mem).mp hgd.symm with heq_a | heq_b
          · exfalso
            rw [← ha_getD, h_getD_lt bPrev 0 g.1 hg1_lt_kB, h_getD_lt bPrev 0 nd_a hlt] at heq_a
            have hg1_eq : g.1 = nd_a := (hbPrev_nodup.getElem_inj_iff).mp heq_a
            exact hnda_ng (List.mem_flatMap.mpr ⟨g, hg, by simp [hg1_eq]⟩)
          · refine ⟨g, hg, ?_⟩
            rw [← hndb_getD, h_getD_lt bPrev 0 g.1 hg1_lt_kB, h_getD_lt bPrev 0 nd_b hndb_lt] at heq_b
            exact (hbPrev_nodup.getElem_inj_iff).mp heq_b
        · rintro ⟨g, hg, hg1_eq⟩
          refine ⟨g, hg, ?_⟩
          rw [hg1_eq, (hNodeDisk_lt_kB nd_b hndb_lt).1, hndb_getD]
          exact ((hc01_same a ha_bPrev (khPartner M0 a) (hMG_M0.2.2.2.2 a ha_bPrev).1).mpr (Or.inr rfl)).symm
      have hRepD_iff : rep (nodeDisk nd_a) = r_act ↔ (∃ g ∈ glues, g.1 = nd_b) := by
        change rep (nodeDisk nd_a) = r_act ↔ _
        rw [hd_eq, hRep_act_iff d hd_lt_verts]
        dsimp [IsActVert]
        constructor
        · rintro (hg | ⟨hge, _⟩)
          · exact hGlueD_iff.mp hg
          · omega
        · intro hg
          exact Or.inl (hGlueD_iff.mpr hg)
      rw [hRepD_iff, ← hiota_a]
      by_cases hExG : ∃ g ∈ glues, g.1 = nd_b
      · refine ⟨fun _ => ?_, fun _ => hExG⟩
        obtain ⟨g, hg, hg1_eq⟩ := hExG
        have hg_info := hBrGlues g hg
        have hμ_b := hDyn0.2.2.1 nd_b hndb_lt
        have hμ_inv := (hDyn0.2.1 nd_a (by omega)).2.1
        have hnda_in_prev : ι nd_a ∈ circleOfFlat crs v0 (ι nd_b) := by
          have := hμ_b.2.2; dsimp [nd_b] at this; rw [hμ_inv] at this; exact this
        have hnda_in_new : ι nd_a ∈ circleOfFlat crs' v0' (ι nd_b) :=
          hDyn0.2.2.2.2.1 nd_b hndb_lt (ι nd_a) hnda_in_prev
        have hi_ndb_lt : ι nd_b < 4 * crs'.length := by
          rw [hcrs'_len]; exact (hBrIota nd_b (by omega)).1
        have hi_g2_lt : ι g.2 < 4 * crs'.length := by
          rw [hcrs'_len]; exact (hBrIota g.2 hg_info.2.2.1).1
        have hg2_in_ndb : ι g.2 ∈ circleOfFlat crs' v0' (ι nd_b) := by
          have hself := (hOV0.1 (ι nd_b) hi_ndb_lt).2.2.2.2.1
          have harc := ((hOV0.1 (ι nd_b) hi_ndb_lt).2.2.2.2.2.1 (ι nd_b) hself).2.1
          have hsig : sigmaArcFlat (crs ++ [c]) (ι nd_b) = ι g.2 := by
            rw [← hg1_eq]; exact hg_info.2.2.2.1
          rw [hsig] at harc
          exact harc
        have hndb_in_g2 : ι nd_b ∈ circleOfFlat crs' v0' (ι g.2) :=
          (h_mem_symm crs' (cs ++ [s]) v0' hOrbNew hv0'_len (ι nd_b) (ι g.2) hi_ndb_lt hi_g2_lt).mp hg2_in_ndb
        have hnda_in_g2 : ι nd_a ∈ circleOfFlat crs' v0' (ι g.2) :=
          h_mem_trans crs' (cs ++ [s]) v0' hOrbNew hv0'_len (ι g.2) (ι nd_b) (ι nd_a) hi_g2_lt hndb_in_g2 hnda_in_new
        have hg2_ge4m : 4 * m ≤ ι g.2 := by
          dsimp [ι, cpucUstNodePort]
          rw [if_neg (by omega)]
          omega
        have hg2_lt4 : ι g.2 < 4 * (m + 1) := (hBrIota g.2 hg_info.2.2.1).1
        have hp0_lt' : 4 * m < 4 * crs'.length := by rw [hcrs'_len]; omega
        have hp2_lt' : 4 * m + 2 < 4 * crs'.length := by rw [hcrs'_len]; omega
        rcases hIncl_v0' (ι g.2) hg2_ge4m hg2_lt4 with hg2_0 | hg2_2
        · exact Or.inl (h_mem_trans crs' (cs ++ [s]) v0' hOrbNew hv0'_len (4 * m) (ι g.2) (ι nd_a) hp0_lt' hg2_0 hnda_in_g2)
        · exact Or.inr (h_mem_trans crs' (cs ++ [s]) v0' hOrbNew hv0'_len (4 * m + 2) (ι g.2) (ι nd_a) hp2_lt' hg2_2 hnda_in_g2)
      · have hndb_ng : nd_b ∉ glues.flatMap (fun g => [g.1, g.2]) := by
          intro hgl
          obtain ⟨g, hg, hndb_g⟩ := List.mem_flatMap.mp hgl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hndb_g
          rcases hndb_g with h1 | h2
          · exact hExG ⟨g, hg, h1.symm⟩
          · have := (hBrGlues g hg).2.1; omega
        have hLt4m := (hUngluedPair nd_a hlt hnda_ng hndb_ng).2.2.2.2.2.1
        have hi_nda_lt : ι nd_a < 4 * crs'.length := by
          rw [hcrs'_len]; exact (hBrIota nd_a hnda_nodes).1
        have hp0_lt' : 4 * m < 4 * crs'.length := by rw [hcrs'_len]; omega
        have hp2_lt' : 4 * m + 2 < 4 * crs'.length := by rw [hcrs'_len]; omega
        refine ⟨fun h => absurd h hExG, ?_⟩
        rintro (h0 | h2)
        · have hrev := (h_mem_symm crs' (cs ++ [s]) v0' hOrbNew hv0'_len (4 * m) (ι nd_a) hp0_lt' hi_nda_lt).mp h0
          have := hLt4m (4 * m) hrev; omega
        · have hrev := (h_mem_symm crs' (cs ++ [s]) v0' hOrbNew hv0'_len (4 * m + 2) (ι nd_a) hp2_lt' hi_nda_lt).mp h2
          have := hLt4m (4 * m + 2) hrev; omega
    · have hnd_ge : kB ≤ nd_a := by omega
      have hRepEq : rep (nodeDisk nd_a) = r_act := by
        change rep (nodeDisk nd_a) = r_act
        rw [hNodeDisk_ge_kB nd_a hnd_ge]
      have hiota_ge : 4 * m ≤ ι nd_a := by
        dsimp [ι, cpucUstNodePort]
        rw [if_neg (by omega)]
        omega
      have hiota_lt4 : ι nd_a < 4 * (m + 1) := (hBrIota nd_a hnda_nodes).1
      rw [← hiota_a]
      exact ⟨fun _ => hIncl_v0' (ι nd_a) hiota_ge hiota_lt4, fun _ => hRepEq⟩

  
  have hStepPassive : ∀ r ∈ roots, r ≠ r_act → ∀ acc, stepF acc r = acc := by
    intro r hr_mem hr_ne acc
    obtain ⟨hr_lt_nF, hr_no_glue, hr_iso⟩ := hPass_root r hr_mem hr_ne
    cases acc with
    | nil => rfl
    | cons q0 qs =>
        have hr_lt_verts : r < nVerts := by omega
        have hvVerts : (List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r) = [r] := by
          have hfc : (List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r) =
              (List.range nVerts).filter (fun v => Nat.beq v r) := by
            apply List.filter_congr
            intro v hv
            apply Bool.eq_iff_iff.mpr
            rw [h_beq_t, h_beq_t]
            exact hr_iso v (List.mem_range.mp hv)
          rw [hfc]
          exact h_nodup_filter_eq (List.range nVerts) r List.nodup_range (List.mem_range.mpr hr_lt_verts)
        have heEdges : edges.filter (fun e => Nat.beq (vRoot.getD e 0) r) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
          have he_lt : nodeDisk g.1 < nVerts := hNodeDisk_lt_verts g.1
          rw [h_beq_t, hvRoot_getD (nodeDisk g.1) 0 he_lt, hAct_rep (nodeDisk g.1) (Or.inl ⟨g, hg, rfl⟩)]
          exact hr_ne.symm
        have hCaps : (List.range nL0).filter (fun i => Nat.beq (vRoot.getD (nF + 1 + i) 0) r) = [] := by
          rw [List.filter_eq_nil_iff]
          intro i hi
          have hi_lt : i < nL0 := List.mem_range.mp hi
          have hv_lt : nF + 1 + i < nVerts := by omega
          rw [h_beq_t, hvRoot_getD _ 0 hv_lt, hAct_rep _ (Or.inr ⟨by omega, hv_lt⟩)]
          exact hr_ne.symm
        have hCups : (List.range nL1).filter (fun j => Nat.beq (vRoot.getD (nF + 1 + nL0 + j) 0) r) = [] := by
          rw [List.filter_eq_nil_iff]
          intro j hj
          have hj_lt : j < nL1 := List.mem_range.mp hj
          have hv_lt : nF + 1 + nL0 + j < nVerts := by omega
          rw [h_beq_t, hvRoot_getD _ 0 hv_lt, hAct_rep _ (Or.inr ⟨by omega, hv_lt⟩)]
          exact hr_ne.symm

        
        have hCycR := hMG_c01.2.2.1 r hr_lt_nF
        let a := (c01.getD r []).headD 0
        have ha_in_cyc : a ∈ c01.getD r [] := by
          dsimp only [a]
          cases hl : c01.getD r [] with
          | nil => exact absurd hl hCycR.1
          | cons hd0 tl0 => exact List.mem_cons_self
        have ha_bPrev : a ∈ bPrev := (hCycR.2.2 a ha_in_cyc).1
        have ha_idx : khCycleIdxOfPt c01 a = r :=
          (((hMG_c01.2.2.2.1 a ha_bPrev).2.2 r hr_lt_nF).mp ha_in_cyc).symm
        obtain ⟨nd1, hnd1_lt, hnd1_eq⟩ := List.mem_iff_getElem.mp ha_bPrev
        have hnd1_getD : bPrev.getD nd1 0 = a := by
          rw [h_getD_lt bPrev 0 nd1 hnd1_lt]; exact hnd1_eq
        let nd2 := μ0 nd1
        have hnd2_lt : nd2 < kB := (hDyn0.2.2.1 nd1 hnd1_lt).1
        have hnd2_getD : bPrev.getD nd2 0 = khPartner M0 a := by
          dsimp [nd2]; rw [(hDyn0.2.2.1 nd1 hnd1_lt).2.1, hnd1_getD]
        have hnd1_ng : nd1 ∉ glues.flatMap (fun g => [g.1, g.2]) := by
          intro hgl
          obtain ⟨g, hg, hnd_g⟩ := List.mem_flatMap.mp hgl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd_g
          rcases hnd_g with rfl | rfl
          · exact hr_no_glue ⟨g, hg, by rw [(hNodeDisk_lt_kB g.1 hnd1_lt).1, hnd1_getD, ha_idx]⟩
          · have := (hBrGlues g hg).2.1; omega
        have hnd2_ng : nd2 ∉ glues.flatMap (fun g => [g.1, g.2]) := by
          intro hgl
          obtain ⟨g, hg, hnd_g⟩ := List.mem_flatMap.mp hgl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd_g
          rcases hnd_g with h1 | h2
          · apply hr_no_glue
            refine ⟨g, hg, ?_⟩
            rw [h1.symm, (hNodeDisk_lt_kB nd2 hnd2_lt).1, hnd2_getD, ← ha_idx]
            exact ((hc01_same a ha_bPrev (khPartner M0 a) (hMG_M0.2.2.2.2 a ha_bPrev).1).mpr (Or.inr rfl)).symm
          · have := (hBrGlues g hg).2.1; omega

        have hUG := hUngluedPair nd1 hnd1_lt hnd1_ng hnd2_ng
        dsimp only at hUG
        rw [hnd1_getD, hnd2_getD] at hUG
        obtain ⟨ha_bNew, hb_bNew, _, hndOf_a, hndOf_b, _, hp0_a, hp0_b, hp1_a, hp1_b⟩ := hUG
        let b := khPartner M0 a
        let idx_r := khCycleIdxOfPt cOut a
        have hidx_r_lt : idx_r < cOut.length := (hMG_cOut.2.2.2.1 a ha_bNew).1
        have hOutSame_r : ∀ y ∈ bNew, khCycleIdxOfPt cOut y = idx_r ↔ (y = a ∨ y = b) := by
          intro y hy
          dsimp [idx_r]
          rw [eq_comm, hMG_cOut.2.2.2.2 a ha_bNew y hy]
          have hInv0 := h_partner_inv_all bNew col' sm0.mNew hBipNew hMatchSm0
          have hInv1 := h_partner_inv_all bNew col' sm1.mNew hBipNew hMatchSm1
          constructor
          · intro hEqv
            have hCl : ∀ u z : ℕ,
                Relation.EqvGen (fun x w => khPartner sm0.mNew x = w ∨ khPartner sm1.mNew x = w) u z →
                ((u = a ∨ u = b) ↔ (z = a ∨ z = b)) := by
              intro u z h
              induction h with
              | rel u z huz =>
                  have hsym : khPartner sm0.mNew z = u ∨ khPartner sm1.mNew z = u := by
                    rcases huz with h0 | h1
                    · left; rw [← h0, hInv0 u]
                    · right; rw [← h1, hInv1 u]
                  have hfwd : ∀ x w : ℕ, (khPartner sm0.mNew x = w ∨ khPartner sm1.mNew x = w) →
                      (x = a ∨ x = b) → (w = a ∨ w = b) := by
                    intro x w hxw hx_in
                    rcases hx_in with rfl | rfl
                    · rcases hxw with h0 | h1
                      · rw [← h0, hp0_a]; exact Or.inr rfl
                      · rw [← h1, hp1_a]; exact Or.inr rfl
                    · rcases hxw with h0 | h1
                      · rw [← h0]; exact Or.inl hp0_b
                      · rw [← h1]; exact Or.inl hp1_b
                  exact ⟨hfwd u z huz, hfwd z u hsym⟩
              | refl _ => rfl
              | symm _ _ _ ih => exact ih.symm
              | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
            exact (hCl a y hEqv).mp (Or.inl rfl)
          · rintro (rfl | rfl)
            · exact Relation.EqvGen.refl _
            · exact Relation.EqvGen.rel a b (Or.inl hp0_a)

        have houtLen : outRoots.length = cOut.length := by simp [outRoots]
        have hOutIdxs : (List.range outRoots.length).filter (fun idx =>
            Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r) = [idx_r] := by
          have hfc : (List.range outRoots.length).filter (fun idx =>
              Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r) =
              (List.range outRoots.length).filter (fun idx => Nat.beq idx idx_r) := by
            apply List.filter_congr
            intro idx hidx
            have hidx_lt : idx < cOut.length := by rw [← houtLen]; exact List.mem_range.mp hidx
            let lbl := (cOut.getD idx []).headD 0
            have hCycI := hMG_cOut.2.2.1 idx hidx_lt
            have hlbl_in : lbl ∈ cOut.getD idx [] := by
              dsimp only [lbl]
              cases hl : cOut.getD idx [] with
              | nil => exact absurd hl hCycI.1
              | cons hd0 tl0 => exact List.mem_cons_self
            have hlbl_bNew : lbl ∈ bNew := (hCycI.2.2 lbl hlbl_in).1
            have hlbl_idx : khCycleIdxOfPt cOut lbl = idx :=
              (((hMG_cOut.2.2.2.1 lbl hlbl_bNew).2.2 idx hidx_lt).mp hlbl_in).symm
            have houtGet : outRoots.getD idx 0 = nodeDisk (ndOfLbl lbl) := by
              rw [h_getD_lt outRoots 0 idx (by omega)]
              dsimp only [outRoots, lbl]
              rw [List.getElem_map, ← h_getD_lt cOut [] idx hidx_lt]
            rw [houtGet]
            apply Bool.eq_iff_iff.mpr
            rw [h_beq_t, h_beq_t, hr_iso _ (hNodeDisk_lt_verts (ndOfLbl lbl))]
            constructor
            · intro hndEq
              have hnd_lt_kB : ndOfLbl lbl < kB := by
                by_contra hge
                rw [hNodeDisk_ge_kB _ (by omega)] at hndEq
                omega
              obtain ⟨hlbl_getD, hlbl_bPrev⟩ := hNdLbl_bPrev lbl hlbl_bNew hnd_lt_kB
              rw [(hNodeDisk_lt_kB _ hnd_lt_kB).1, hlbl_getD, ← ha_idx] at hndEq
              have h_ab : lbl = a ∨ lbl = b := (hc01_same a ha_bPrev lbl hlbl_bPrev).mp hndEq.symm
              exact hlbl_idx.symm.trans ((hOutSame_r lbl hlbl_bNew).mpr h_ab)
            · intro hidx_eq
              rcases (hOutSame_r lbl hlbl_bNew).mp (hlbl_idx.trans hidx_eq) with hl_a | hl_b
              · rw [hl_a, hndOf_a, (hNodeDisk_lt_kB nd1 hnd1_lt).1, hnd1_getD, ha_idx]
              · rw [hl_b, hndOf_b, (hNodeDisk_lt_kB nd2 hnd2_lt).1, hnd2_getD, ← ha_idx]
                exact ((hc01_same a ha_bPrev b (hMG_M0.2.2.2.2 a ha_bPrev).1).mpr (Or.inr rfl)).symm
          rw [hfc]
          exact h_nodup_filter_eq (List.range outRoots.length) idx_r List.nodup_range
            (List.mem_range.mpr (by omega))

        
        dsimp only [stepF]
        rw [hvVerts, List.length_singleton, hBaseDotsZero r, heEdges, List.length_nil,
            hOutIdxs, hCaps, hCups]
        exact hStepCalcPass idx_r (q0 :: qs)

  have hFoldPass : ∀ (L : List ℕ) (init : List (ℕ × ℕ × ℕ × ℕ)),
      (∀ r ∈ L, r ∈ roots ∧ r ≠ r_act) → L.foldl stepF init = init := by
    intro L
    induction L with
    | nil => intro init _; rfl
    | cons r rs ih =>
        intro init hL
        have hr := hL r List.mem_cons_self
        simp only [List.foldl_cons, hStepPassive r hr.1 hr.2 init]
        exact ih init (fun x hx => hL x (List.mem_cons_of_mem r hx))

  have hFoldCollapse : roots.foldl stepF [(0, 0, 0, 1)] = stepF [(0, 0, 0, 1)] r_act := by
    obtain ⟨L1, L2, hSplit⟩ := List.mem_iff_append.mp hr_act_mem_roots
    have hNdSplit : (L1 ++ r_act :: L2).Nodup := hSplit ▸ hRoots_nodup
    obtain ⟨_, hNdCons, hDisj12⟩ := List.nodup_append.mp hNdSplit
    obtain ⟨hr_not_L2, _⟩ := List.nodup_cons.mp hNdCons
    have hL1_pass : ∀ r ∈ L1, r ∈ roots ∧ r ≠ r_act := by
      intro r hr1
      refine ⟨hSplit ▸ List.mem_append_left _ hr1, ?_⟩
      exact hDisj12 r hr1 r_act List.mem_cons_self
    have hL2_pass : ∀ r ∈ L2, r ∈ roots ∧ r ≠ r_act := by
      intro r hr2
      refine ⟨hSplit ▸ List.mem_append_right _ (List.mem_cons_of_mem r_act hr2), ?_⟩
      intro heq; subst heq; exact hr_not_L2 hr2
    rw [hSplit, List.foldl_append, List.foldl_cons,
        hFoldPass L1 [(0, 0, 0, 1)] hL1_pass,
        hFoldPass L2 (stepF [(0, 0, 0, 1)] r_act) hL2_pass]

  
  let D_pairs := (List.range nF).filter (fun d => Nat.beq (vRoot.getD d 0) r_act)
  have heEdgesAct : (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r_act)).length = glues.length := by
    have hEqSelf : edges.filter (fun e => Nat.beq (vRoot.getD e 0) r_act) = edges := by
      rw [List.filter_eq_self]
      intro e he
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
      rw [h_beq_t, hvRoot_getD _ 0 (hNodeDisk_lt_verts g.1)]
      exact hAct_rep _ (Or.inl ⟨g, hg, rfl⟩)
    rw [hEqSelf]
    simp [edges]
  have hCapsAct : (List.range nL0).filter (fun i => Nat.beq (vRoot.getD (nF + 1 + i) 0) r_act) =
      List.range nL0 := by
    rw [List.filter_eq_self]
    intro i hi
    have hi_lt : i < nL0 := List.mem_range.mp hi
    have hv_lt : nF + 1 + i < nVerts := by omega
    rw [h_beq_t, hvRoot_getD _ 0 hv_lt]
    exact hAct_rep _ (Or.inr ⟨by omega, hv_lt⟩)
  have hCupsAct : (List.range nL1).filter (fun j => Nat.beq (vRoot.getD (nF + 1 + nL0 + j) 0) r_act) =
      List.range nL1 := by
    rw [List.filter_eq_self]
    intro j hj
    have hj_lt : j < nL1 := List.mem_range.mp hj
    have hv_lt : nF + 1 + nL0 + j < nVerts := by omega
    rw [h_beq_t, hvRoot_getD _ 0 hv_lt]
    exact hAct_rep _ (Or.inr ⟨by omega, hv_lt⟩)
  have hvCntAct : ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r_act)).length =
      D_pairs.length + 1 + nL0 + nL1 := by
    have hnV : nVerts = nF + (1 + nL0 + nL1) := by omega
    rw [hnV, List.range_add, List.filter_append, List.length_append]
    have hTail : (((List.range (1 + nL0 + nL1)).map (fun x => nF + x)).filter
        (fun v => Nat.beq (vRoot.getD v 0) r_act)) =
        (List.range (1 + nL0 + nL1)).map (fun x => nF + x) := by
      rw [List.filter_eq_self]
      intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      have hx_lt : x < 1 + nL0 + nL1 := List.mem_range.mp hx
      have hv_lt : nF + x < nVerts := by omega
      rw [h_beq_t, hvRoot_getD _ 0 hv_lt]
      exact hAct_rep _ (Or.inr ⟨by omega, hv_lt⟩)
    rw [hTail]
    dsimp [D_pairs]
    simp only [List.length_map, List.length_range]
    omega

  
  let p0 := 4 * m
  let p1 := 4 * m + 1
  let p2 := 4 * m + 2
  have hBdryPort_open : ∀ a ∈ bNew, ∀ p < 4 * crs'.length,
      cpucSubPortOfArc crs' a ∈ circleOfFlat crs' v0' p → cpucIsOpenOrbit crs' v0' p = true := by
    intro a ha p hp hmem
    have hpa_fix : sigmaArcFlat crs' (cpucSubPortOfArc crs' a) = cpucSubPortOfArc crs' a := by
      have := (hBrBNew a ha).2.2.2
      rw [this.1] at this; exact this.2
    unfold cpucIsOpenOrbit
    cases hall : (circleOfFlat crs' v0' p).all (fun x => !Nat.beq (sigmaArcFlat crs' x) x)
    · rfl
    · exfalso
      have hx := (List.all_eq_true.mp hall) (cpucSubPortOfArc crs' a) hmem
      rw [hpa_fix, (h_beq_t _ _).mpr rfl] at hx
      exact Bool.false_ne_true hx

  have hOutIdxsAct_closed :
      cpucIsOpenOrbit crs' v0' p0 = false →
      cpucIsOpenOrbit crs' v0' p2 = false →
      (List.range outRoots.length).filter (fun idx =>
        Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r_act) = [] := by
    intro ho0 ho2
    rw [List.filter_eq_nil_iff]
    intro idx hidx
    have houtLen : outRoots.length = cOut.length := by simp [outRoots]
    have hidx_lt : idx < cOut.length := by rw [← houtLen]; exact List.mem_range.mp hidx
    let lbl := (cOut.getD idx []).headD 0
    have hCycI := hMG_cOut.2.2.1 idx hidx_lt
    have hlbl_in : lbl ∈ cOut.getD idx [] := by
      dsimp only [lbl]
      cases hl : cOut.getD idx [] with
      | nil => exact absurd hl hCycI.1
      | cons hd0 tl0 => exact List.mem_cons_self
    have hlbl_bNew : lbl ∈ bNew := (hCycI.2.2 lbl hlbl_in).1
    have houtGet : outRoots.getD idx 0 = nodeDisk (ndOfLbl lbl) := by
      rw [h_getD_lt outRoots 0 idx (List.mem_range.mp hidx)]
      dsimp only [outRoots, lbl]
      rw [List.getElem_map, ← h_getD_lt cOut [] idx hidx_lt]
    rw [h_beq_t, houtGet, hvRoot_getD _ 0 (hNodeDisk_lt_verts (ndOfLbl lbl))]
    intro hrep
    have hp0_lt' : p0 < 4 * crs'.length := by rw [hcrs'_len]; omega
    have hp2_lt' : p2 < 4 * crs'.length := by rw [hcrs'_len]; omega
    rcases (hActBdryIff lbl hlbl_bNew).mp hrep with h0 | h2
    · have := hBdryPort_open lbl hlbl_bNew p0 hp0_lt' h0; rw [ho0] at this; exact Bool.false_ne_true this
    · have := hBdryPort_open lbl hlbl_bNew p2 hp2_lt' h2; rw [ho2] at this; exact Bool.false_ne_true this

  have hOutIdxsAct_open :
      (cpucIsOpenOrbit crs' v0' p0 = true ∨ cpucIsOpenOrbit crs' v0' p2 = true) →
      let a_act := if cpucIsOpenOrbit crs' v0' p0 then cpucOrbitBdryArc crs' v0' p0
        else cpucOrbitBdryArc crs' v0' p2
      let k_act := khCycleIdxOfPt cOut a_act
      k_act < cOut.length ∧
      (List.range outRoots.length).filter (fun idx =>
        Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r_act) = [k_act] := by
    intro ho_or a_act k_act
    have hDotOpen := hDotM.2.2 hPA ho_or
    have hcOut_eq : khCyclesOfMatchings (cpucSubMatching crs' v0') (cpucSubMatching crs' v1') = cOut := by
      dsimp [cOut]; rw [hM0', hM1']
    obtain ⟨hk_lt_raw, hActK, hPassK, _⟩ := hDotOpen
    have hk_lt : k_act < cOut.length := by
      dsimp [k_act, a_act]
      rw [← hcOut_eq]; exact hk_lt_raw
    refine ⟨hk_lt, ?_⟩
    have houtLen : outRoots.length = cOut.length := by simp [outRoots]
    have hfc : (List.range outRoots.length).filter (fun idx =>
        Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r_act) =
        (List.range outRoots.length).filter (fun idx => Nat.beq idx k_act) := by
      apply List.filter_congr
      intro idx hidx
      have hidx_lt : idx < cOut.length := by rw [← houtLen]; exact List.mem_range.mp hidx
      let lbl := (cOut.getD idx []).headD 0
      have hCycI := hMG_cOut.2.2.1 idx hidx_lt
      have hlbl_in : lbl ∈ cOut.getD idx [] := by
        dsimp only [lbl]
        cases hl : cOut.getD idx [] with
        | nil => exact absurd hl hCycI.1
        | cons hd0 tl0 => exact List.mem_cons_self
      have hlbl_bNew : lbl ∈ bNew := (hCycI.2.2 lbl hlbl_in).1
      have hlbl_idx : khCycleIdxOfPt cOut lbl = idx :=
        (((hMG_cOut.2.2.2.1 lbl hlbl_bNew).2.2 idx hidx_lt).mp hlbl_in).symm
      have houtGet : outRoots.getD idx 0 = nodeDisk (ndOfLbl lbl) := by
        rw [h_getD_lt outRoots 0 idx (List.mem_range.mp hidx)]
        dsimp only [outRoots, lbl]
        rw [List.getElem_map, ← h_getD_lt cOut [] idx hidx_lt]
      rw [houtGet]
      apply Bool.eq_iff_iff.mpr
      rw [h_beq_t, h_beq_t, hvRoot_getD _ 0 (hNodeDisk_lt_verts (ndOfLbl lbl)),
          hActBdryIff lbl hlbl_bNew]
      constructor
      · intro hOr
        have hEqK := hActK lbl hlbl_bNew hOr
        change khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crs' v0') (cpucSubMatching crs' v1')) lbl =
          khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crs' v0') (cpucSubMatching crs' v1')) a_act at hEqK
        rw [hcOut_eq] at hEqK
        exact hlbl_idx.symm.trans hEqK
      · intro hidx_eq
        by_contra hNotOr
        push_neg at hNotOr
        have hNeK := (hPassK lbl hlbl_bNew hNotOr.1 hNotOr.2).2
        change khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crs' v0') (cpucSubMatching crs' v1')) lbl ≠
          khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crs' v0') (cpucSubMatching crs' v1')) a_act at hNeK
        rw [hcOut_eq] at hNeK
        exact hNeK (hlbl_idx.trans hidx_eq)
    rw [hfc]
    exact h_nodup_filter_eq (List.range outRoots.length) k_act List.nodup_range
      (List.mem_range.mpr (by omega))

  
  let predAct (nd : ℕ) : Bool := Nat.beq (vRoot.getD (nodeDisk nd) 0) r_act
  let B_act := bNew.filter (fun a => predAct (ndOfLbl a))
  have hEulerNodes : 2 * glues.length + B_act.length = 2 * D_pairs.length + 4 := by
    let N_act := (List.range nNodes).filter predAct
    have hOpenEqMap : openNds = bNew.map ndOfLbl := by
      dsimp [openNds]
      change List.map Prod.snd openPairs = List.map ndOfLbl (subFrontier (crs ++ [c]))
      rw [← hBrOpFst, List.map_map]
      apply List.map_congr_left
      intro p hp
      exact (hBrOpMem p hp).2
    have hLHS : N_act.length = 2 * glues.length + B_act.length := by
      have hPermF := (hBrPermNodes.filter predAct).length_eq
      change ((glues.flatMap (fun g => [g.1, g.2]) ++ openNds).filter predAct).length = N_act.length at hPermF
      rw [← hPermF, List.filter_append, List.length_append]
      have hGluesAct : (glues.flatMap (fun g => [g.1, g.2])).filter predAct =
          glues.flatMap (fun g => [g.1, g.2]) := by
        rw [List.filter_eq_self]
        intro x hx
        obtain ⟨g, hg, hx_g⟩ := List.mem_flatMap.mp hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_g
        dsimp [predAct]
        rw [h_beq_t, hvRoot_getD _ 0 (hNodeDisk_lt_verts x)]
        rcases hx_g with rfl | rfl
        · exact hAct_rep _ (Or.inl ⟨g, hg, rfl⟩)
        · rw [hNodeDisk_ge_kB g.2 (hBrGlues g hg).2.1]
      have hGluesLen : ∀ gs : List (ℕ × ℕ), (gs.flatMap (fun g => [g.1, g.2])).length = 2 * gs.length := by
        intro gs
        induction gs with
        | nil => rfl
        | cons g gs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
      have hOpenActLen : (openNds.filter predAct).length = B_act.length := by
        rw [hOpenEqMap, List.filter_map, List.length_map]
        rfl
      rw [hGluesAct, hGluesLen glues, hOpenActLen]

    have hRHS : N_act.length = 2 * D_pairs.length + 4 := by
      dsimp [N_act, nNodes]
      rw [List.range_add, List.filter_append, List.length_append]
      have hCross4 : (((List.range 4).map (fun x => kB + x)).filter predAct) =
          (List.range 4).map (fun x => kB + x) := by
        rw [List.filter_eq_self]
        intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        dsimp [predAct]
        rw [h_beq_t, hvRoot_getD _ 0 (hNodeDisk_lt_verts (kB + j)), hNodeDisk_ge_kB (kB + j) (by omega)]
      let predArc (a : ℕ) : Bool := Nat.beq (vRoot.getD (khCycleIdxOfPt c01 a) 0) r_act
      have hMapPrev : (List.range kB).map (fun nd => bPrev.getD nd 0) = bPrev := by
        apply List.ext_getElem
        · simp [kB]
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_range]
          exact h_getD_lt bPrev 0 i h2
      have hRangeKB : ((List.range kB).filter predAct).length = (bPrev.filter predArc).length := by
        have hfc : (List.range kB).filter predAct =
            (List.range kB).filter (fun nd => predArc (bPrev.getD nd 0)) := by
          apply List.filter_congr
          intro nd hnd
          have hnd_lt : nd < kB := List.mem_range.mp hnd
          dsimp [predAct, predArc]
          rw [(hNodeDisk_lt_kB nd hnd_lt).1]
        have hMapFilter : ((List.range kB).map (fun nd => bPrev.getD nd 0)).filter predArc =
            bPrev.filter predArc := by rw [hMapPrev]
        rw [hfc, ← hMapFilter, List.filter_map, List.length_map]
        rfl
      let L_act_arcs := D_pairs.flatMap (fun d => c01.getD d [])
      have hDP_nd : D_pairs.Nodup := List.Nodup.filter _ List.nodup_range
      have hLArc_nd : L_act_arcs.Nodup := by
        have hGenNd : ∀ ds : List ℕ, ds.Nodup → (∀ d ∈ ds, d < nF) →
            (ds.flatMap (fun d => c01.getD d [])).Nodup := by
          intro ds
          induction ds with
          | nil => intros; exact List.nodup_nil
          | cons d ds ih =>
              intro hnd hlt
              rw [List.nodup_cons] at hnd
              simp only [List.flatMap_cons]
              rw [List.nodup_append]
              have hd_lt : d < nF := hlt d List.mem_cons_self
              refine ⟨(hMG_c01.2.2.1 d hd_lt).2.1.nodup,
                ih hnd.2 (fun d' hd' => hlt d' (List.mem_cons_of_mem d hd')), ?_⟩
              intro x hx y hy hxy
              subst hxy
              obtain ⟨d', hd'_mem, hx_d'⟩ := List.mem_flatMap.mp hy
              have hd'_lt : d' < nF := hlt d' (List.mem_cons_of_mem d hd'_mem)
              have hx_B : x ∈ bPrev := ((hMG_c01.2.2.1 d hd_lt).2.2 x hx).1
              have heq1 := ((hMG_c01.2.2.2.1 x hx_B).2.2 d hd_lt).mp hx
              have heq2 := ((hMG_c01.2.2.2.1 x hx_B).2.2 d' hd'_lt).mp hx_d'
              have hdd' : d = d' := heq1.trans heq2.symm
              subst hdd'
              exact hnd.1 hd'_mem
        exact hGenNd D_pairs hDP_nd (fun d hd => List.mem_range.mp (List.mem_of_mem_filter hd))
      have hPermArc : L_act_arcs.Perm (bPrev.filter predArc) := by
        rw [List.perm_ext_iff_of_nodup hLArc_nd (List.Nodup.filter _ hbPrev_nodup)]
        intro x
        simp only [L_act_arcs, D_pairs, List.mem_flatMap, List.mem_filter, List.mem_range]
        constructor
        · rintro ⟨d, ⟨hd_lt, hd_act⟩, hx_d⟩
          have hx_B : x ∈ bPrev := ((hMG_c01.2.2.1 d hd_lt).2.2 x hx_d).1
          have hd_eq : d = khCycleIdxOfPt c01 x := ((hMG_c01.2.2.2.1 x hx_B).2.2 d hd_lt).mp hx_d
          rw [hd_eq] at hd_act
          exact ⟨hx_B, hd_act⟩
        · rintro ⟨hx_B, hx_act⟩
          refine ⟨khCycleIdxOfPt c01 x, ⟨(hMG_c01.2.2.2.1 x hx_B).1, hx_act⟩,
            (hMG_c01.2.2.2.1 x hx_B).2.1⟩
      have hLArc_len : L_act_arcs.length = 2 * D_pairs.length := by
        have hGenLen : ∀ ds : List ℕ, (∀ d ∈ ds, d < nF) →
            (ds.flatMap (fun d => c01.getD d [])).length = 2 * ds.length := by
          intro ds
          induction ds with
          | nil => intros; rfl
          | cons d ds ih =>
              intro hlt
              simp only [List.flatMap_cons, List.length_append, List.length_cons,
                hc01_cyc_len d (hlt d List.mem_cons_self),
                ih (fun d' hd' => hlt d' (List.mem_cons_of_mem d hd'))]
              omega
        exact hGenLen D_pairs (fun d hd => List.mem_range.mp (List.mem_of_mem_filter hd))
      rw [hCross4, hRangeKB, ← hPermArc.length_eq, hLArc_len]
      simp only [List.length_map, List.length_range]
    omega

  
  have hOpenOrbitPair : ∀ p < 4 * crs'.length, cpucIsOpenOrbit crs' v0' p = true →
      let a_p := cpucOrbitBdryArc crs' v0' p
      let b_p := khPartner (cpucSubMatching crs' v0') a_p
      a_p ∈ bNew ∧ b_p ∈ bNew ∧ b_p ≠ a_p ∧
      ∀ a ∈ bNew, (cpucSubPortOfArc crs' a ∈ circleOfFlat crs' v0' p ↔ (a = a_p ∨ a = b_p)) := by
    intro p hp ho a_p b_p
    obtain ⟨hap_B, hpap_in⟩ := hOV0.2.2.2.2.2.2.2.2.2 p hp ho
    have hb_info := hOV0.2.2.2.2.2.2.2.2.1 a_p hap_B
    have hpap_lt : cpucSubPortOfArc crs' a_p < 4 * crs'.length := (hOrbNew.2.2.2.2.1 a_p hap_B).1
    have h_p_in_pap : p ∈ circleOfFlat crs' v0' (cpucSubPortOfArc crs' a_p) :=
      (h_mem_symm crs' (cs ++ [s]) v0' hOrbNew hv0'_len p _ hp hpap_lt).mp hpap_in
    refine ⟨hap_B, hb_info.1, hb_info.2.1, ?_⟩
    intro a ha
    constructor
    · intro ha_in
      have ha_in_pap : cpucSubPortOfArc crs' a ∈ circleOfFlat crs' v0' (cpucSubPortOfArc crs' a_p) :=
        h_mem_trans crs' (cs ++ [s]) v0' hOrbNew hv0'_len _ p _ hpap_lt h_p_in_pap ha_in
      have ha_fix : sigmaArcFlat crs' (cpucSubPortOfArc crs' a) = cpucSubPortOfArc crs' a := by
        have := (hBrBNew a ha).2.2.2
        rw [this.1] at this; exact this.2
      rcases (hb_info.2.2.2.2 _ ha_in_pap).mp ha_fix with heq1 | heq2
      · left
        have := congrArg (fun q => (diagramAllArcsFlat crs').getD q 0) heq1
        rw [(hOrbNew.2.2.2.2.1 a ha).2.1, (hOrbNew.2.2.2.2.1 a_p hap_B).2.1] at this
        exact this
      · right
        have := congrArg (fun q => (diagramAllArcsFlat crs').getD q 0) heq2
        rw [(hOrbNew.2.2.2.2.1 a ha).2.1, (hOrbNew.2.2.2.2.1 b_p hb_info.1).2.1] at this
        exact this
    · rintro (rfl | rfl)
      · exact hpap_in
      · exact h_mem_trans crs' (cs ++ [s]) v0' hOrbNew hv0'_len p _ _ hp hpap_in hb_info.2.2.2.1

  have hB_act_mem : ∀ a : ℕ, a ∈ B_act ↔
      (a ∈ bNew ∧ (cpucSubPortOfArc crs' a ∈ circleOfFlat crs' v0' p0 ∨
        cpucSubPortOfArc crs' a ∈ circleOfFlat crs' v0' p2)) := by
    intro a
    simp only [B_act, List.mem_filter]
    constructor
    · rintro ⟨ha, hpr⟩
      dsimp [predAct] at hpr
      rw [h_beq_t, hvRoot_getD _ 0 (hNodeDisk_lt_verts (ndOfLbl a)), hActBdryIff a ha] at hpr
      exact ⟨ha, hpr⟩
    · rintro ⟨ha, hOr⟩
      refine ⟨ha, ?_⟩
      dsimp [predAct]
      rw [h_beq_t, hvRoot_getD _ 0 (hNodeDisk_lt_verts (ndOfLbl a)), hActBdryIff a ha]
      exact hOr

  
  have hLoopConfig : ∀ res : Bool,
      let v' := v0 ++ [res]
      let sm := khSmoothCrossing bPrev M0 c res
      let ndA := kB
      let ndB := match res with | true => kB + 1 | false => kB + 2
      let pA := ι ndA
      let pB := ι ndB
      let lpPort (i : ℕ) : ℕ := ι ((sm.loops.getD i []).headD 0)
      (cpucIsOpenOrbit crs' v' pA = true → cpucIsOpenOrbit crs' v' pB = true → sm.loops.length = 0) ∧
      (sameCircleFlat crs' v' pA pB = true → cpucIsOpenOrbit crs' v' pA = false →
        sm.loops.length = 1 ∧ pA ∈ circleOfFlat crs' v' (lpPort 0)) ∧
      (sameCircleFlat crs' v' pA pB = false →
        cpucIsOpenOrbit crs' v' pA = false → cpucIsOpenOrbit crs' v' pB = true →
        sm.loops.length = 1 ∧ pA ∈ circleOfFlat crs' v' (lpPort 0)) ∧
      (sameCircleFlat crs' v' pA pB = false →
        cpucIsOpenOrbit crs' v' pA = true → cpucIsOpenOrbit crs' v' pB = false →
        sm.loops.length = 1 ∧ pB ∈ circleOfFlat crs' v' (lpPort 0)) ∧
      (sameCircleFlat crs' v' pA pB = false →
        cpucIsOpenOrbit crs' v' pA = false → cpucIsOpenOrbit crs' v' pB = false →
        sm.loops.length = 2 ∧
        ∃ iA iB : ℕ, ((iA = 0 ∧ iB = 1) ∨ (iA = 1 ∧ iB = 0)) ∧
          pA ∈ circleOfFlat crs' v' (lpPort iA) ∧ pB ∈ circleOfFlat crs' v' (lpPort iB)) := by
    intro res v' sm ndA ndB pA pB lpPort
    have hDynR := hBrDyn v0 res hv0
    have hvr_len : v'.length = crs'.length := by simp [v', crs', m, hv0]
    have hOVR := hOrbNew.2.2.2.2.2.2.2 v' hvr_len
    have hpA_eq : pA = 4 * m := by
      dsimp [pA, ndA, ι, cpucUstNodePort]
      rw [if_neg (by omega), Nat.sub_self, Nat.add_zero]
    have hpB_eq : pB = if res then 4 * m + 1 else 4 * m + 2 := by
      cases res
      · dsimp [pB, ndB, ι, cpucUstNodePort]
        rw [if_neg (by omega)]
        omega
      · dsimp [pB, ndB, ι, cpucUstNodePort]
        rw [if_neg (by omega)]
        omega
    have hndA_nodes : ndA < (subFrontier crs).length + 4 := by dsimp [ndA]; omega
    have hndB_nodes : ndB < (subFrontier crs).length + 4 := by cases res <;> (dsimp [ndB]; omega)
    have hpA_lt : pA < 4 * crs'.length := by rw [hcrs'_len, hpA_eq]; omega
    have hpB_lt : pB < 4 * crs'.length := by cases res <;> (rw [hcrs'_len, hpB_eq]; simp; omega)
    have hInclR : ∀ x : ℕ, 4 * m ≤ x → x < 4 * (m + 1) →
        x ∈ circleOfFlat crs' v' pA ∨ x ∈ circleOfFlat crs' v' pB := by
      intro x hx1 hx2
      rw [hpA_eq, hpB_eq]
      cases res
      · exact hIncl_v0' x hx1 hx2
      · exact hIncl_v1' x hx1 hx2

    have hLpHit : ∀ i < sm.loops.length,
        lpPort i < 4 * crs'.length ∧
        cpucIsOpenOrbit crs' v' (lpPort i) = false ∧
        (pA ∈ circleOfFlat crs' v' (lpPort i) ∨ pB ∈ circleOfFlat crs' v' (lpPort i)) := by
      intro i hi
      have hLi := hDynR.2.2.2.2.2.2.2.1 i hi
      have hhd_mem : (sm.loops.getD i []).headD 0 ∈ sm.loops.getD i [] := by
        cases hl : sm.loops.getD i [] with
        | nil => exact absurd hl hLi.1
        | cons hd0 tl0 => exact List.mem_cons_self
      have hhd_nodes : (sm.loops.getD i []).headD 0 < (subFrontier crs).length + 4 :=
        (hLi.2.2.1 _ hhd_mem).1
      have hlp_lt : lpPort i < 4 * crs'.length := by
        rw [hcrs'_len]; exact (hBrIota _ hhd_nodes).1
      obtain ⟨nd, hnd_mem, hnd_ge⟩ := hLi.2.2.2.1
      have hnd_nodes : nd < (subFrontier crs).length + 4 := (hLi.2.2.1 nd hnd_mem).1
      have hEqv := (hLi.2.2.2.2.1 nd hnd_nodes).mp hnd_mem
      have hnd_in : ι nd ∈ circleOfFlat crs' v' (lpPort i) :=
        (hDynR.2.2.2.2.2.1 _ hhd_nodes nd hnd_nodes).mpr hEqv
      have hi_nd_ge : 4 * m ≤ ι nd := by
        dsimp [ι, cpucUstNodePort]; rw [if_neg (by omega)]; omega
      have hi_nd_lt4 : ι nd < 4 * (m + 1) := (hBrIota nd hnd_nodes).1
      have hi_nd_lt' : ι nd < 4 * crs'.length := by rw [hcrs'_len]; exact hi_nd_lt4
      refine ⟨hlp_lt, hLi.2.2.2.2.2, ?_⟩
      rcases hInclR (ι nd) hi_nd_ge hi_nd_lt4 with hA | hB
      · left
        have h1 := (h_mem_symm crs' (cs ++ [s]) v' hOrbNew hvr_len pA (ι nd) hpA_lt hi_nd_lt').mp hA
        exact h_mem_trans crs' (cs ++ [s]) v' hOrbNew hvr_len (lpPort i) (ι nd) pA hlp_lt hnd_in h1
      · right
        have h1 := (h_mem_symm crs' (cs ++ [s]) v' hOrbNew hvr_len pB (ι nd) hpB_lt hi_nd_lt').mp hB
        exact h_mem_trans crs' (cs ++ [s]) v' hOrbNew hvr_len (lpPort i) (ι nd) pB hlp_lt hnd_in h1

    have hLpUnique : ∀ i < sm.loops.length, ∀ j < sm.loops.length, ∀ x : ℕ,
        x ∈ circleOfFlat crs' v' (lpPort i) → x ∈ circleOfFlat crs' v' (lpPort j) → i = j := by
      intro i hi j hj x hxi hxj
      by_contra hij
      have hli_lt := (hLpHit i hi).1
      have hlj_lt := (hLpHit j hj).1
      have hx_lt : x < 4 * crs'.length := ((hOVR.1 _ hlj_lt).2.2.2.2.2.1 x hxj).1
      have hlj_in_x := (h_mem_symm crs' (cs ++ [s]) v' hOrbNew hvr_len (lpPort j) x hlj_lt hx_lt).mp hxj
      have hlj_in_li := h_mem_trans crs' (cs ++ [s]) v' hOrbNew hvr_len (lpPort i) x (lpPort j) hli_lt hxi hlj_in_x
      have hSameF := hDynR.2.2.2.2.2.2.2.2.1 i hi j hj hij
      unfold sameCircleFlat at hSameF
      rw [List.contains_iff_mem.mpr hlj_in_li] at hSameF
      exact Bool.false_ne_true hSameF.symm

    have hClosedExA : cpucIsOpenOrbit crs' v' pA = false →
        ∃ i < sm.loops.length, pA ∈ circleOfFlat crs' v' (lpPort i) := by
      intro hoA
      obtain ⟨i, hi, hnd_in⟩ := (hDynR.2.2.2.2.2.2.2.2.2.1 ndA hndA_nodes).1.mp hoA
      have hLi := hDynR.2.2.2.2.2.2.2.1 i hi
      have hhd_mem : (sm.loops.getD i []).headD 0 ∈ sm.loops.getD i [] := by
        cases hl : sm.loops.getD i [] with
        | nil => exact absurd hl hLi.1
        | cons hd0 tl0 => exact List.mem_cons_self
      have hhd_nodes : (sm.loops.getD i []).headD 0 < (subFrontier crs).length + 4 :=
        (hLi.2.2.1 _ hhd_mem).1
      have hEqv := (hLi.2.2.2.2.1 ndA hndA_nodes).mp hnd_in
      exact ⟨i, hi, (hDynR.2.2.2.2.2.1 _ hhd_nodes ndA hndA_nodes).mpr hEqv⟩

    have hClosedExB : cpucIsOpenOrbit crs' v' pB = false →
        ∃ i < sm.loops.length, pB ∈ circleOfFlat crs' v' (lpPort i) := by
      intro hoB
      obtain ⟨i, hi, hnd_in⟩ := (hDynR.2.2.2.2.2.2.2.2.2.1 ndB hndB_nodes).1.mp hoB
      have hLi := hDynR.2.2.2.2.2.2.2.1 i hi
      have hhd_mem : (sm.loops.getD i []).headD 0 ∈ sm.loops.getD i [] := by
        cases hl : sm.loops.getD i [] with
        | nil => exact absurd hl hLi.1
        | cons hd0 tl0 => exact List.mem_cons_self
      have hhd_nodes : (sm.loops.getD i []).headD 0 < (subFrontier crs).length + 4 :=
        (hLi.2.2.1 _ hhd_mem).1
      have hEqv := (hLi.2.2.2.2.1 ndB hndB_nodes).mp hnd_in
      exact ⟨i, hi, (hDynR.2.2.2.2.2.1 _ hhd_nodes ndB hndB_nodes).mpr hEqv⟩

    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · 
      intro hoA hoB
      by_contra hpos
      have h0 : 0 < sm.loops.length := by omega
      obtain ⟨hlp0_lt, hlp0_cl, hAB⟩ := hLpHit 0 h0
      rcases hAB with hA | hB
      · have := h_open_eq_of_mem crs' (cs ++ [s]) v' hOrbNew hvr_len (lpPort 0) pA hlp0_lt hA
        rw [hoA, hlp0_cl] at this; exact Bool.false_ne_true this.symm
      · have := h_open_eq_of_mem crs' (cs ++ [s]) v' hOrbNew hvr_len (lpPort 0) pB hlp0_lt hB
        rw [hoB, hlp0_cl] at this; exact Bool.false_ne_true this.symm
    · 
      intro hSame hoA
      obtain ⟨i0, hi0, hpA_i0⟩ := hClosedExA hoA
      have hpB_pA : pB ∈ circleOfFlat crs' v' pA := List.contains_iff_mem.mp hSame
      have hpA_pB : pA ∈ circleOfFlat crs' v' pB :=
        (h_mem_symm crs' (cs ++ [s]) v' hOrbNew hvr_len pA pB hpA_lt hpB_lt).mp hpB_pA
      have hAllI0 : ∀ i < sm.loops.length, i = i0 := by
        intro i hi
        obtain ⟨hlp_lt, _, hAB⟩ := hLpHit i hi
        rcases hAB with hA | hB
        · exact hLpUnique i hi i0 hi0 pA hA hpA_i0
        · have hA' := h_mem_trans crs' (cs ++ [s]) v' hOrbNew hvr_len (lpPort i) pB pA hlp_lt hB hpA_pB
          exact hLpUnique i hi i0 hi0 pA hA' hpA_i0
      have hlen1 : sm.loops.length = 1 := by
        by_contra hne1
        have hge2 : 2 ≤ sm.loops.length := by omega
        have h0eq := hAllI0 0 (by omega)
        have h1eq := hAllI0 1 (by omega)
        omega
      have hi0_0 : i0 = 0 := by omega
      subst hi0_0
      exact ⟨hlen1, hpA_i0⟩
    · 
      intro _ hoA hoB
      obtain ⟨i0, hi0, hpA_i0⟩ := hClosedExA hoA
      have hAllI0 : ∀ i < sm.loops.length, i = i0 := by
        intro i hi
        obtain ⟨hlp_lt, hlp_cl, hAB⟩ := hLpHit i hi
        rcases hAB with hA | hB
        · exact hLpUnique i hi i0 hi0 pA hA hpA_i0
        · exfalso
          have := h_open_eq_of_mem crs' (cs ++ [s]) v' hOrbNew hvr_len (lpPort i) pB hlp_lt hB
          rw [hoB, hlp_cl] at this; exact Bool.false_ne_true this.symm
      have hlen1 : sm.loops.length = 1 := by
        by_contra hne1
        have hge2 : 2 ≤ sm.loops.length := by omega
        have h0eq := hAllI0 0 (by omega)
        have h1eq := hAllI0 1 (by omega)
        omega
      have hi0_0 : i0 = 0 := by omega
      subst hi0_0
      exact ⟨hlen1, hpA_i0⟩
    · 
      intro _ hoA hoB
      obtain ⟨i0, hi0, hpB_i0⟩ := hClosedExB hoB
      have hAllI0 : ∀ i < sm.loops.length, i = i0 := by
        intro i hi
        obtain ⟨hlp_lt, hlp_cl, hAB⟩ := hLpHit i hi
        rcases hAB with hA | hB
        · exfalso
          have := h_open_eq_of_mem crs' (cs ++ [s]) v' hOrbNew hvr_len (lpPort i) pA hlp_lt hA
          rw [hoA, hlp_cl] at this; exact Bool.false_ne_true this.symm
        · exact hLpUnique i hi i0 hi0 pB hB hpB_i0
      have hlen1 : sm.loops.length = 1 := by
        by_contra hne1
        have hge2 : 2 ≤ sm.loops.length := by omega
        have h0eq := hAllI0 0 (by omega)
        have h1eq := hAllI0 1 (by omega)
        omega
      have hi0_0 : i0 = 0 := by omega
      subst hi0_0
      exact ⟨hlen1, hpB_i0⟩
    · 
      intro hSameF hoA hoB
      obtain ⟨iA, hiA, hpA_iA⟩ := hClosedExA hoA
      obtain ⟨iB, hiB, hpB_iB⟩ := hClosedExB hoB
      have hiAB_ne : iA ≠ iB := by
        intro heq
        subst heq
        have hlp_lt := (hLpHit iA hiA).1
        have hlp_pA := (h_mem_symm crs' (cs ++ [s]) v' hOrbNew hvr_len (lpPort iA) pA hlp_lt hpA_lt).mp hpA_iA
        have hpB_pA := h_mem_trans crs' (cs ++ [s]) v' hOrbNew hvr_len pA (lpPort iA) pB hpA_lt hlp_pA hpB_iB
        unfold sameCircleFlat at hSameF
        rw [List.contains_iff_mem.mpr hpB_pA] at hSameF
        exact Bool.false_ne_true hSameF.symm
      have hAllAB : ∀ i < sm.loops.length, i = iA ∨ i = iB := by
        intro i hi
        rcases (hLpHit i hi).2.2 with hA | hB
        · exact Or.inl (hLpUnique i hi iA hiA pA hA hpA_iA)
        · exact Or.inr (hLpUnique i hi iB hiB pB hB hpB_iB)
      have hlen2 : sm.loops.length = 2 := by
        by_contra hne2
        have hge3 : 3 ≤ sm.loops.length := by omega
        have h0 := hAllAB 0 (by omega)
        have h1 := hAllAB 1 (by omega)
        have h2 := hAllAB 2 (by omega)
        omega
      have hPair01 : (iA = 0 ∧ iB = 1) ∨ (iA = 1 ∧ iB = 0) := by omega
      exact ⟨hlen2, iA, iB, hPair01, hpA_iA, hpB_iB⟩

  
  let mkChoices (a0 a1 : ℕ) (outL : List ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
    let caps := List.range a0
    let cups := List.range a1
    let allCaps1 := khSumNatList (caps.map (fun i => 1 <<< i))
    let extraOpts : List (ℕ × ℕ × ℕ) :=
      [(0, allCaps1, 0)] ++
      caps.map (fun i => (1, allCaps1 - (1 <<< i), 0)) ++
      cups.map (fun j => (1, allCaps1, 1 <<< j))
    extraOpts.flatMap (fun (exD, b0M, b1M) =>
      let totD := 0 + exD
      if Nat.beq outL.length 0 then
        if Nat.beq totD 1 then [(b0M, b1M, 0, 1)] else []
      else if Nat.ble 2 totD then []
      else
        let allOut1 := khSumNatList (outL.map (fun idx => 1 <<< idx))
        if Nat.beq totD 1 then [(b0M, b1M, allOut1, 1)]
        else outL.map (fun idx => (b0M, b1M, allOut1 - (1 <<< idx), 1)))

  have hUnitFlatMap : ∀ L : List (ℕ × ℕ × ℕ × ℕ),
      (if L.isEmpty then []
       else [(0, 0, 0, 1)].flatMap (fun (b0A, b1A, mA, wA) =>
         L.map (fun (b0C, b1C, mC, wC) => (b0A + b0C, b1A + b1C, mA + mC, wA * wC)))) = L := by
    intro L
    cases L with
    | nil => rfl
    | cons hd tl =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        induction (hd :: tl) with
        | nil => rfl
        | cons q qs ih =>
            rcases q with ⟨x1, x2, x3, x4⟩
            rw [List.map_cons, ih]
            simp only [Nat.zero_add, Nat.one_mul]

  have hStepCalcAct : ∀ (vCnt eCnt a0 a1 : ℕ) (outL : List ℕ),
      2 + eCnt = outL.length + vCnt →
      stepCalc [(0, 0, 0, 1)] vCnt 0 eCnt outL (List.range a0) (List.range a1) =
        mkChoices a0 a1 outL := by
    intro vCnt eCnt a0 a1 outL hEq
    dsimp only [stepCalc]
    have hbltF : Nat.blt (2 + eCnt) (outL.length + vCnt) = false :=
      (h_blt_f _ _).mpr (le_of_eq hEq.symm)
    have hsub0 : (2 + eCnt) - (outL.length + vCnt) = 0 := by omega
    have hbeq00 : !Nat.beq (0 &&& 1) 0 = false := by decide
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hbltF, hsub0, hbeq00]
    exact hUnitFlatMap (mkChoices a0 a1 outL)

  have hSadEval : ∀ (a0 a1 : ℕ) (outL : List ℕ),
      nL0 = a0 → nL1 = a1 →
      (List.range outRoots.length).filter (fun idx =>
        Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r_act) = outL →
      2 + glues.length = outL.length + (D_pairs.length + 1 + a0 + a1) →
      horizSaddleMap bPrev c M0 b0 b1 outM =
        ((((mkChoices a0 a1 outL).filter (fun qd =>
          Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
          (fun qd => (qd.2.2.2 : ℚ))).sum) := by
    intro a0 a1 outL ha0 ha1 houtEq hEulerAct
    have hStepEq : stepF [(0, 0, 0, 1)] r_act = mkChoices a0 a1 outL := by
      dsimp only [stepF]
      rw [hvCntAct, hBaseDotsZero r_act, heEdgesAct, houtEq, hCapsAct, hCupsAct, ha0, ha1]
      exact hStepCalcAct (D_pairs.length + 1 + a0 + a1) glues.length a0 a1 outL hEulerAct
    unfold horizSaddleMap
    dsimp only
    change (((khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 0 false true).filter (fun qd =>
        Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
        (fun qd => (qd.2.2.2 : ℚ))).sum = _
    rw [hDeloopFold, hFoldCollapse, hStepEq]

  have hMk21 : mkChoices 2 1 [] = [(2, 0, 0, 1), (1, 0, 0, 1), (3, 1, 0, 1)] := rfl
  have hMk12 : mkChoices 1 2 [] = [(0, 0, 0, 1), (1, 1, 0, 1), (1, 2, 0, 1)] := rfl
  have hMk10 : ∀ k : ℕ, mkChoices 1 0 [k] = [(1, 0, 0, 1), (0, 0, 1 <<< k, 1)] := by
    intro k
    dsimp only [mkChoices, List.range, List.range.loop, List.map, List.append,
      List.flatMap, List.length, khSumNatList]
    simp only [Nat.add_zero, Nat.sub_self]
    rfl
  have hMk01 : ∀ k : ℕ, mkChoices 0 1 [k] = [(0, 0, 0, 1), (0, 1, 1 <<< k, 1)] := by
    intro k
    dsimp only [mkChoices, List.range, List.range.loop, List.map, List.append,
      List.flatMap, List.length, khSumNatList]
    simp only [Nat.add_zero, Nat.sub_self]
    rfl
  have hMk00 : ∀ k : ℕ, mkChoices 0 0 [k] = [(0, 0, 0, 1)] := by
    intro k
    dsimp only [mkChoices, List.range, List.range.loop, List.map, List.append,
      List.flatMap, List.length, khSumNatList]
    simp only [Nat.add_zero, Nat.sub_self]
    rfl

  have hShiftNeZero : ∀ k : ℕ, 1 <<< k ≠ 0 := by
    intro k
    rw [Nat.one_shiftLeft]
    exact Nat.ne_of_gt (Nat.two_pow_pos k)

  have hMulIte : ∀ (P : Prop) [Decidable P] (z : ℤ),
      (z : ℚ) * (if P then 1 else 0) = ((if P then z else 0 : ℤ) : ℚ) := by
    intro P _ z
    split_ifs <;> simp

  have hEval10 : ∀ (k x0 outM : ℕ), x0 < 2 →
      let D := if !khTestBit x0 0 then 1 else 0
      (((([(1, 0, 0, 1), (0, 0, 1 <<< k, 1)] : List (ℕ × ℕ × ℕ × ℕ)).filter (fun qd =>
        Nat.beq qd.1 x0 && Nat.beq qd.2.1 0 && Nat.beq qd.2.2.1 outM)).map
        (fun qd => (qd.2.2.2 : ℚ))).sum) =
      if D ≤ 1 ∧ outM = (if D = 1 then 1 <<< k else 0) then 1 else 0 := by
    intro k x0 outM hx0
    have hx0_cases : x0 = 0 ∨ x0 = 1 := by omega
    rcases hx0_cases with rfl | rfl
    · have htb : khTestBit 0 0 = false := by decide
      have hb10 : Nat.beq 1 0 = false := by decide
      have hb00 : Nat.beq 0 0 = true := by decide
      dsimp only
      rw [htb]
      by_cases hm : outM = 1 <<< k
      · subst hm
        have hbk : Nat.beq (1 <<< k) (1 <<< k) = true := (h_beq_t _ _).mpr rfl
        simp only [List.filter_cons, List.filter_nil, hb10, hb00, hbk, Bool.not_false,
          Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_one, le_refl, true_and]
      · have hbk : Nat.beq (1 <<< k) outM = false := (h_beq_f _ _).mpr (Ne.symm hm)
        simp only [List.filter_cons, List.filter_nil, hb10, hb00, hbk, Bool.not_false,
          Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.map_nil,
          List.sum_nil, le_refl, true_and, hm]
    · have htb : khTestBit 1 0 = true := by decide
      have hb11 : Nat.beq 1 1 = true := by decide
      have hb01 : Nat.beq 0 1 = false := by decide
      have hb00 : Nat.beq 0 0 = true := by decide
      have h01 : ¬((0 : ℕ) = 1) := by decide
      have h0le1 : (0 : ℕ) ≤ 1 := by decide
      dsimp only
      rw [htb]
      by_cases hm : outM = 0
      · subst hm
        simp only [List.filter_cons, List.filter_nil, hb11, hb01, hb00, Bool.not_true,
          Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_one, h01, h0le1, true_and]
      · have hb0m : Nat.beq 0 outM = false := (h_beq_f _ _).mpr (Ne.symm hm)
        simp only [List.filter_cons, List.filter_nil, hb11, hb01, hb00, hb0m, Bool.not_true,
          Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.map_nil,
          List.sum_nil, h01, h0le1, true_and, hm]

  have hEval01 : ∀ (k x1 outM : ℕ), x1 < 2 →
      let D := if khTestBit x1 0 then 1 else 0
      (((([(0, 0, 0, 1), (0, 1, 1 <<< k, 1)] : List (ℕ × ℕ × ℕ × ℕ)).filter (fun qd =>
        Nat.beq qd.1 0 && Nat.beq qd.2.1 x1 && Nat.beq qd.2.2.1 outM)).map
        (fun qd => (qd.2.2.2 : ℚ))).sum) =
      if D ≤ 1 ∧ outM = (if D = 1 then 1 <<< k else 0) then 1 else 0 := by
    intro k x1 outM hx1
    have hx1_cases : x1 = 0 ∨ x1 = 1 := by omega
    rcases hx1_cases with rfl | rfl
    · have htb : khTestBit 0 0 = false := by decide
      have hb00 : Nat.beq 0 0 = true := by decide
      have hb10 : Nat.beq 1 0 = false := by decide
      have h01 : ¬((0 : ℕ) = 1) := by decide
      have h0le1 : (0 : ℕ) ≤ 1 := by decide
      dsimp only
      rw [htb]
      by_cases hm : outM = 0
      · subst hm
        simp only [List.filter_cons, List.filter_nil, hb00, hb10, Bool.false_and,
          Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, Nat.cast_one, h01, h0le1, true_and]
      · have hb0m : Nat.beq 0 outM = false := (h_beq_f _ _).mpr (Ne.symm hm)
        simp only [List.filter_cons, List.filter_nil, hb00, hb10, hb0m, Bool.false_and,
          Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil,
          h01, h0le1, true_and, hm]
    · have htb : khTestBit 1 0 = true := by decide
      have hb00 : Nat.beq 0 0 = true := by decide
      have hb01 : Nat.beq 0 1 = false := by decide
      have hb11 : Nat.beq 1 1 = true := by decide
      dsimp only
      rw [htb]
      by_cases hm : outM = 1 <<< k
      · subst hm
        have hbk : Nat.beq (1 <<< k) (1 <<< k) = true := (h_beq_t _ _).mpr rfl
        simp only [List.filter_cons, List.filter_nil, hb00, hb01, hb11, hbk, Bool.false_and,
          Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, Nat.cast_one, le_refl, true_and]
      · have hbk : Nat.beq (1 <<< k) outM = false := (h_beq_f _ _).mpr (Ne.symm hm)
        simp only [List.filter_cons, List.filter_nil, hb00, hb01, hb11, hbk, Bool.false_and,
          Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil,
          le_refl, true_and, hm]

  have hEval00 : ∀ (k outM : ℕ),
      (((([(0, 0, 0, 1)] : List (ℕ × ℕ × ℕ × ℕ)).filter (fun qd =>
        Nat.beq qd.1 0 && Nat.beq qd.2.1 0 && Nat.beq qd.2.2.1 outM)).map
        (fun qd => (qd.2.2.2 : ℚ))).sum) =
      if (0 : ℕ) ≤ 1 ∧ outM = (if (0 : ℕ) = 1 then 1 <<< k else 0) then 1 else 0 := by
    intro k outM
    have hb00 : Nat.beq 0 0 = true := by decide
    have h01 : ¬((0 : ℕ) = 1) := by decide
    have h0le1 : (0 : ℕ) ≤ 1 := by decide
    by_cases hm : outM = 0
    · subst hm
      simp only [List.filter_cons, List.filter_nil, hb00, Bool.true_and, ↓reduceIte,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_one,
        h01, Bool.false_eq_true, h0le1, true_and]
    · have hb0m : Nat.beq 0 outM = false := (h_beq_f _ _).mpr (Ne.symm hm)
      simp only [List.filter_cons, List.filter_nil, hb00, hb0m, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil, h01, h0le1, true_and, hm]

  
  have hSurgM := hSurgNew v0' m hv0'_len hm_lt_crs' hv0'_m
  have hLC0 := hLoopConfig false
  have hLC1 := hLoopConfig true
  have hp0_lt' : p0 < 4 * crs'.length := by rw [hcrs'_len]; omega
  have hp1_lt' : p1 < 4 * crs'.length := by rw [hcrs'_len]; omega
  have hp2_lt' : p2 < 4 * crs'.length := by rw [hcrs'_len]; omega
  have hIotaKB0 : ι kB = p0 := by
    dsimp [ι, cpucUstNodePort, p0]; rw [if_neg (by omega), Nat.sub_self, Nat.add_zero]
  have hIotaKB1 : ι (kB + 1) = p1 := by
    dsimp [ι, cpucUstNodePort, p1]; rw [if_neg (by omega)]; omega
  have hIotaKB2 : ι (kB + 2) = p2 := by
    dsimp [ι, cpucUstNodePort, p2]; rw [if_neg (by omega)]; omega

  let D_act := cpucUstActDots crs' v0' f0' v1' f1' m
  rw [hSgnEq]
  change (sgn : ℚ) * horizSaddleMap bPrev c M0 b0 b1 outM =
    (cpucSubEdgeCoeff crs' v0' f0' v1' f1' m outM : ℚ)

  
  cases hSame : sameCircleFlat crs' v0' p0 p2
  · 
    have hSurgMerge := hSurgM.2.1 hSame
    cases ho0 : cpucIsOpenOrbit crs' v0' p0 <;> cases ho2 : cpucIsOpenOrbit crs' v0' p2
    · 
      have hDotClosed := hDotM.2.1 hPA ho0 ho2
      change cpucSubEdgeCoeff crs' v0' f0' v1' f1' m outM =
        if D_act = 1 ∧ outM = 0 then sgn else 0 at hDotClosed
      rw [hDotClosed]
      have ho02_f : (cpucIsOpenOrbit crs' v0' p0 && cpucIsOpenOrbit crs' v0' p2) = false := by
        rw [ho0, ho2]; rfl
      have hUnion := (hSurgMerge.1 ho02_f).2
      change ∀ x : ℕ, x ∈ circleOfFlat crs' (v0'.set m true) p0 ↔
        x ∈ circleOfFlat crs' v0' p0 ∨ x ∈ circleOfFlat crs' v0' p2 at hUnion
      rw [← hv1'_set] at hUnion
      have hSame1 : sameCircleFlat crs' v1' p0 p1 = true := by
        unfold sameCircleFlat
        rw [List.contains_iff_mem, hUnion p1]
        exact Or.inl hPort4m_v0'.1
      have ho0' : cpucIsOpenOrbit crs' v1' p0 = false := by
        unfold cpucIsOpenOrbit
        rw [Bool.not_eq_false', List.all_eq_true]
        intro x hx
        rcases (hUnion x).mp hx with hx0 | hx2
        · have hall0 : (circleOfFlat crs' v0' p0).all (fun z => !Nat.beq (sigmaArcFlat crs' z) z) = true := by
            unfold cpucIsOpenOrbit at ho0; simpa using ho0
          exact (List.all_eq_true.mp hall0) x hx0
        · have hall2 : (circleOfFlat crs' v0' p2).all (fun z => !Nat.beq (sigmaArcFlat crs' z) z) = true := by
            unfold cpucIsOpenOrbit at ho2; simpa using ho2
          exact (List.all_eq_true.mp hall2) x hx2

      have hB_act_0 : B_act.length = 0 := by
        suffices B_act = [] by rw [this]; rfl
        rw [List.eq_nil_iff_forall_not_mem]
        intro a ha
        obtain ⟨ha_B, hOr⟩ := (hB_act_mem a).mp ha
        rcases hOr with h0 | h2
        · have := hBdryPort_open a ha_B p0 hp0_lt' h0; rw [ho0] at this; exact Bool.false_ne_true this
        · have := hBdryPort_open a ha_B p2 hp2_lt' h2; rw [ho2] at this; exact Bool.false_ne_true this

      have hL0_M1 := hLC0.2.2.2.2
      dsimp only at hL0_M1
      rw [hIotaKB0, hIotaKB2] at hL0_M1
      obtain ⟨hnL0_2, i0, i2, hPair02, hp0_i0, hp2_i2⟩ := hL0_M1 hSame ho0 ho2
      have hL1_M1 := hLC1.2.1
      dsimp only at hL1_M1
      rw [hIotaKB0, hIotaKB1] at hL1_M1
      obtain ⟨hnL1_1, hp0_j0⟩ := hL1_M1 hSame1 ho0'
      have hf0_p0 : f0'.getD p0 false = khTestBit b0 i0 :=
        hLoop0 i0 (by rw [hnL0_2]; rcases hPair02 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) p0 hp0_i0
      have hf0_p2 : f0'.getD p2 false = khTestBit b0 i2 :=
        hLoop0 i2 (by rw [hnL0_2]; rcases hPair02 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega) p2 hp2_i2
      have hf1_p0 : f1'.getD p0 false = khTestBit b1 0 :=
        hLoop1 0 (by rw [hnL1_1]; omega) p0 hp0_j0

      have hSadM1 : horizSaddleMap bPrev c M0 b0 b1 outM =
          if D_act = 1 ∧ outM = 0 then 1 else 0 := by
        rw [hSadEval 2 1 [] hnL0_2 hnL1_1 (hOutIdxsAct_closed ho0 ho2) (by simp only [List.length_nil]; omega), hMk21]
        have hb0_4 : b0 < 4 := by
          have hb0' : b0 < 1 <<< 2 := hnL0_2 ▸ hb0
          have h4 : (1 <<< 2 : ℕ) = 4 := by decide
          omega
        have hb1_2 : b1 < 2 := by
          have hb1' : b1 < 1 <<< 1 := hnL1_1 ▸ hb1
          have h2 : (1 <<< 1 : ℕ) = 2 := by decide
          omega
        have hD_act_eq : D_act = (if !khTestBit b0 0 then 1 else 0) +
            (if !khTestBit b0 1 then 1 else 0) + (if khTestBit b1 0 then 1 else 0) := by
          dsimp [D_act, cpucUstActDots]
          change (if !cpucIsOpenOrbit crs' v0' p0 && !f0'.getD p0 false then 1 else 0) +
            (if !sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v0' p2 && !f0'.getD p2 false then 1 else 0) +
            (if !cpucIsOpenOrbit crs' v1' p0 && f1'.getD p0 false then 1 else 0) +
            (if sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v1' p1 && f1'.getD p1 false then 1 else 0) = _
          rw [ho0, ho2, hSame, ho0', hf0_p0, hf0_p2, hf1_p0]
          rcases hPair02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega
        rw [hD_act_eq]
        have hb0_cases : b0 = 0 ∨ b0 = 1 ∨ b0 = 2 ∨ b0 = 3 := by omega
        have hb1_cases : b1 = 0 ∨ b1 = 1 := by omega
        by_cases hout0 : outM = 0
        · subst hout0
          rcases hb0_cases with rfl | rfl | rfl | rfl <;>
            rcases hb1_cases with rfl | rfl <;> simp [khTestBit] <;> decide
        · have houtF : Nat.beq 0 outM = false := (h_beq_f 0 outM).mpr (Ne.symm hout0)
          rcases hb0_cases with rfl | rfl | rfl | rfl <;>
            rcases hb1_cases with rfl | rfl <;> simp [hout0, houtF]
      rw [hSadM1]
      exact hMulIte _ sgn

    · 
      have ho_or : cpucIsOpenOrbit crs' v0' p0 = true ∨ cpucIsOpenOrbit crs' v0' p2 = true := Or.inr ho2
      obtain ⟨hk_lt, hOutAct⟩ := hOutIdxsAct_open ho_or
      have hDotOpen := (hDotM.2.2 hPA ho_or).2.2.2
      have hcOut_eq : khCyclesOfMatchings (cpucSubMatching crs' v0') (cpucSubMatching crs' v1') = cOut := by
        dsimp [cOut]; rw [hM0', hM1']
      let a_act := if cpucIsOpenOrbit crs' v0' p0 then cpucOrbitBdryArc crs' v0' p0
        else cpucOrbitBdryArc crs' v0' p2
      let k_act := khCycleIdxOfPt cOut a_act
      change cpucSubEdgeCoeff crs' v0' f0' v1' f1' m outM =
        if D_act ≤ 1 ∧ outM = (if D_act = 1 then
          1 <<< khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crs' v0') (cpucSubMatching crs' v1')) a_act
          else 0) then sgn else 0 at hDotOpen
      rw [hcOut_eq] at hDotOpen
      rw [hDotOpen]

      have ho02_f : (cpucIsOpenOrbit crs' v0' p0 && cpucIsOpenOrbit crs' v0' p2) = false := by
        rw [ho0, ho2]; rfl
      have hUnion := (hSurgMerge.1 ho02_f).2
      change ∀ x : ℕ, x ∈ circleOfFlat crs' (v0'.set m true) p0 ↔
        x ∈ circleOfFlat crs' v0' p0 ∨ x ∈ circleOfFlat crs' v0' p2 at hUnion
      rw [← hv1'_set] at hUnion
      let a2 := cpucOrbitBdryArc crs' v0' p2
      let b2 := khPartner (cpucSubMatching crs' v0') a2
      obtain ⟨ha2_B, hb2_B, hb2_ne, ha2_iff⟩ := hOpenOrbitPair p2 hp2_lt' ho2
      have ha2_in_v1' : cpucSubPortOfArc crs' a2 ∈ circleOfFlat crs' v1' p0 := by
        rw [hUnion]; exact Or.inr ((ha2_iff a2 ha2_B).mpr (Or.inl rfl))
      have ho0' : cpucIsOpenOrbit crs' v1' p0 = true := by
        have hpa_fix : sigmaArcFlat crs' (cpucSubPortOfArc crs' a2) = cpucSubPortOfArc crs' a2 := by
          have := (hBrBNew a2 ha2_B).2.2.2; rw [this.1] at this; exact this.2
        unfold cpucIsOpenOrbit
        rw [Bool.not_eq_true']
        by_contra hallT
        have hall1 : (circleOfFlat crs' v1' p0).all (fun z => !Nat.beq (sigmaArcFlat crs' z) z) = true :=
          Bool.eq_true_of_not_eq_false hallT
        have hx := (List.all_eq_true.mp hall1) _ ha2_in_v1'
        rw [hpa_fix, (h_beq_t _ _).mpr rfl] at hx
        exact Bool.false_ne_true hx
      have hp1_in_v1' : p1 ∈ circleOfFlat crs' v1' p0 := (hUnion p1).mpr (Or.inl hPort4m_v0'.1)
      have ho1' : cpucIsOpenOrbit crs' v1' p1 = true := by
        rw [h_open_eq_of_mem crs' (cs ++ [s]) v1' hOrbNew hv1'_len p0 p1 hp0_lt' hp1_in_v1', ho0']

      have hB_act_2 : B_act.length = 2 := by
        have hab_nd : [a2, b2].Nodup := by
          rw [List.nodup_cons, List.nodup_cons]
          exact ⟨by simp only [List.mem_singleton]; exact hb2_ne.symm, ⟨by simp, List.nodup_nil⟩⟩
        have hPerm : B_act.Perm [a2, b2] := by
          rw [List.perm_ext_iff_of_nodup (List.Nodup.filter _ hbNew_nodup) hab_nd]
          intro a
          rw [hB_act_mem]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨ha_B, h0 | h2⟩
            · exfalso; have := hBdryPort_open a ha_B p0 hp0_lt' h0; rw [ho0] at this; exact Bool.false_ne_true this
            · exact (ha2_iff a ha_B).mp h2
          · rintro (rfl | rfl)
            · exact ⟨ha2_B, Or.inr ((ha2_iff a2 ha2_B).mpr (Or.inl rfl))⟩
            · exact ⟨hb2_B, Or.inr ((ha2_iff b2 hb2_B).mpr (Or.inr rfl))⟩
        exact hPerm.length_eq

      have hL0_M2 := hLC0.2.2.1
      dsimp only at hL0_M2
      rw [hIotaKB0, hIotaKB2] at hL0_M2
      obtain ⟨hnL0_1, hp0_i0⟩ := hL0_M2 hSame ho0 ho2
      have hL1_M2 := hLC1.1
      dsimp only at hL1_M2
      rw [hIotaKB0, hIotaKB1] at hL1_M2
      have hnL1_0 : nL1 = 0 := hL1_M2 ho0' ho1'
      have hf0_p0 : f0'.getD p0 false = khTestBit b0 0 :=
        hLoop0 0 (by rw [hnL0_1]; omega) p0 hp0_i0

      have hSadM2 : horizSaddleMap bPrev c M0 b0 b1 outM =
          if D_act ≤ 1 ∧ outM = (if D_act = 1 then 1 <<< k_act else 0) then 1 else 0 := by
        rw [hSadEval 1 0 [k_act] hnL0_1 hnL1_0 hOutAct (by simp only [List.length_singleton]; omega),
            hMk10 k_act]
        have hb0_2 : b0 < 2 := by
          have hb0' : b0 < 1 <<< 1 := hnL0_1 ▸ hb0
          have h2 : (1 <<< 1 : ℕ) = 2 := by decide
          omega
        have hb1_0 : b1 = 0 := by
          have hb1' : b1 < 1 <<< 0 := hnL1_0 ▸ hb1
          have h1 : (1 <<< 0 : ℕ) = 1 := by decide
          omega
        subst hb1_0
        have hD_act_eq : D_act = if !khTestBit b0 0 then 1 else 0 := by
          dsimp [D_act, cpucUstActDots]
          change (if !cpucIsOpenOrbit crs' v0' p0 && !f0'.getD p0 false then 1 else 0) +
            (if !sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v0' p2 && !f0'.getD p2 false then 1 else 0) +
            (if !cpucIsOpenOrbit crs' v1' p0 && f1'.getD p0 false then 1 else 0) +
            (if sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v1' p1 && f1'.getD p1 false then 1 else 0) = _
          rw [ho0, ho2, hSame, ho0', hf0_p0]
          simp
        rw [hD_act_eq]
        exact hEval10 k_act b0 outM hb0_2
      rw [hSadM2]
      exact hMulIte _ sgn

    · 
      have ho_or : cpucIsOpenOrbit crs' v0' p0 = true ∨ cpucIsOpenOrbit crs' v0' p2 = true := Or.inl ho0
      obtain ⟨hk_lt, hOutAct⟩ := hOutIdxsAct_open ho_or
      have hDotOpen := (hDotM.2.2 hPA ho_or).2.2.2
      have hcOut_eq : khCyclesOfMatchings (cpucSubMatching crs' v0') (cpucSubMatching crs' v1') = cOut := by
        dsimp [cOut]; rw [hM0', hM1']
      let a_act := if cpucIsOpenOrbit crs' v0' p0 then cpucOrbitBdryArc crs' v0' p0
        else cpucOrbitBdryArc crs' v0' p2
      let k_act := khCycleIdxOfPt cOut a_act
      change cpucSubEdgeCoeff crs' v0' f0' v1' f1' m outM =
        if D_act ≤ 1 ∧ outM = (if D_act = 1 then
          1 <<< khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crs' v0') (cpucSubMatching crs' v1')) a_act
          else 0) then sgn else 0 at hDotOpen
      rw [hcOut_eq] at hDotOpen
      rw [hDotOpen]

      have ho02_f : (cpucIsOpenOrbit crs' v0' p0 && cpucIsOpenOrbit crs' v0' p2) = false := by
        rw [ho0, ho2]; rfl
      have hUnion := (hSurgMerge.1 ho02_f).2
      change ∀ x : ℕ, x ∈ circleOfFlat crs' (v0'.set m true) p0 ↔
        x ∈ circleOfFlat crs' v0' p0 ∨ x ∈ circleOfFlat crs' v0' p2 at hUnion
      rw [← hv1'_set] at hUnion
      let a0_arc := cpucOrbitBdryArc crs' v0' p0
      let b0_arc := khPartner (cpucSubMatching crs' v0') a0_arc
      obtain ⟨ha0_B, hb0_B, hb0_ne, ha0_iff⟩ := hOpenOrbitPair p0 hp0_lt' ho0
      have ha0_in_v1' : cpucSubPortOfArc crs' a0_arc ∈ circleOfFlat crs' v1' p0 := by
        rw [hUnion]; exact Or.inl ((ha0_iff a0_arc ha0_B).mpr (Or.inl rfl))
      have ho0' : cpucIsOpenOrbit crs' v1' p0 = true := by
        have hpa_fix : sigmaArcFlat crs' (cpucSubPortOfArc crs' a0_arc) = cpucSubPortOfArc crs' a0_arc := by
          have := (hBrBNew a0_arc ha0_B).2.2.2; rw [this.1] at this; exact this.2
        unfold cpucIsOpenOrbit
        rw [Bool.not_eq_true']
        by_contra hallT
        have hall1 : (circleOfFlat crs' v1' p0).all (fun z => !Nat.beq (sigmaArcFlat crs' z) z) = true :=
          Bool.eq_true_of_not_eq_false hallT
        have hx := (List.all_eq_true.mp hall1) _ ha0_in_v1'
        rw [hpa_fix, (h_beq_t _ _).mpr rfl] at hx
        exact Bool.false_ne_true hx
      have hp1_in_v1' : p1 ∈ circleOfFlat crs' v1' p0 := (hUnion p1).mpr (Or.inl hPort4m_v0'.1)
      have ho1' : cpucIsOpenOrbit crs' v1' p1 = true := by
        rw [h_open_eq_of_mem crs' (cs ++ [s]) v1' hOrbNew hv1'_len p0 p1 hp0_lt' hp1_in_v1', ho0']

      have hB_act_2 : B_act.length = 2 := by
        have hab_nd : [a0_arc, b0_arc].Nodup := by
          rw [List.nodup_cons, List.nodup_cons]
          exact ⟨by simp only [List.mem_singleton]; exact hb0_ne.symm, ⟨by simp, List.nodup_nil⟩⟩
        have hPerm : B_act.Perm [a0_arc, b0_arc] := by
          rw [List.perm_ext_iff_of_nodup (List.Nodup.filter _ hbNew_nodup) hab_nd]
          intro a
          rw [hB_act_mem]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨ha_B, h0 | h2⟩
            · exact (ha0_iff a ha_B).mp h0
            · exfalso; have := hBdryPort_open a ha_B p2 hp2_lt' h2; rw [ho2] at this; exact Bool.false_ne_true this
          · rintro (rfl | rfl)
            · exact ⟨ha0_B, Or.inl ((ha0_iff a0_arc ha0_B).mpr (Or.inl rfl))⟩
            · exact ⟨hb0_B, Or.inl ((ha0_iff b0_arc hb0_B).mpr (Or.inr rfl))⟩
        exact hPerm.length_eq

      have hL0_M3 := hLC0.2.2.2.1
      dsimp only at hL0_M3
      rw [hIotaKB0, hIotaKB2] at hL0_M3
      obtain ⟨hnL0_1, hp2_i0⟩ := hL0_M3 hSame ho0 ho2
      have hL1_M3 := hLC1.1
      dsimp only at hL1_M3
      rw [hIotaKB0, hIotaKB1] at hL1_M3
      have hnL1_0 : nL1 = 0 := hL1_M3 ho0' ho1'
      have hf0_p2 : f0'.getD p2 false = khTestBit b0 0 :=
        hLoop0 0 (by rw [hnL0_1]; omega) p2 hp2_i0

      have hSadM3 : horizSaddleMap bPrev c M0 b0 b1 outM =
          if D_act ≤ 1 ∧ outM = (if D_act = 1 then 1 <<< k_act else 0) then 1 else 0 := by
        rw [hSadEval 1 0 [k_act] hnL0_1 hnL1_0 hOutAct (by simp only [List.length_singleton]; omega),
            hMk10 k_act]
        have hb0_2 : b0 < 2 := by
          have hb0' : b0 < 1 <<< 1 := hnL0_1 ▸ hb0
          have h2 : (1 <<< 1 : ℕ) = 2 := by decide
          omega
        have hb1_0 : b1 = 0 := by
          have hb1' : b1 < 1 <<< 0 := hnL1_0 ▸ hb1
          have h1 : (1 <<< 0 : ℕ) = 1 := by decide
          omega
        subst hb1_0
        have hD_act_eq : D_act = if !khTestBit b0 0 then 1 else 0 := by
          dsimp [D_act, cpucUstActDots]
          change (if !cpucIsOpenOrbit crs' v0' p0 && !f0'.getD p0 false then 1 else 0) +
            (if !sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v0' p2 && !f0'.getD p2 false then 1 else 0) +
            (if !cpucIsOpenOrbit crs' v1' p0 && f1'.getD p0 false then 1 else 0) +
            (if sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v1' p1 && f1'.getD p1 false then 1 else 0) = _
          rw [ho0, ho2, hSame, ho0', hf0_p2]
          simp
        rw [hD_act_eq]
        exact hEval10 k_act b0 outM hb0_2
      rw [hSadM3]
      exact hMulIte _ sgn

    · 
      have ho_or : cpucIsOpenOrbit crs' v0' p0 = true ∨ cpucIsOpenOrbit crs' v0' p2 = true := Or.inl ho0
      obtain ⟨hk_lt, hOutAct⟩ := hOutIdxsAct_open ho_or
      have hDotOpen := (hDotM.2.2 hPA ho_or).2.2.2
      have hcOut_eq : khCyclesOfMatchings (cpucSubMatching crs' v0') (cpucSubMatching crs' v1') = cOut := by
        dsimp [cOut]; rw [hM0', hM1']
      let a_act := if cpucIsOpenOrbit crs' v0' p0 then cpucOrbitBdryArc crs' v0' p0
        else cpucOrbitBdryArc crs' v0' p2
      let k_act := khCycleIdxOfPt cOut a_act
      change cpucSubEdgeCoeff crs' v0' f0' v1' f1' m outM =
        if D_act ≤ 1 ∧ outM = (if D_act = 1 then
          1 <<< khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crs' v0') (cpucSubMatching crs' v1')) a_act
          else 0) then sgn else 0 at hDotOpen
      rw [hcOut_eq] at hDotOpen
      rw [hDotOpen]

      have ho02_t : (cpucIsOpenOrbit crs' v0' p0 && cpucIsOpenOrbit crs' v0' p2) = true := by
        rw [ho0, ho2]; rfl
      have hM4_surg := hSurgMerge.2 ho02_t
      have ho0' : cpucIsOpenOrbit crs' v1' p0 = true := by
        have := hM4_surg.2.1; simpa [v1', hv1'_set] using this
      have ho1' : cpucIsOpenOrbit crs' v1' p1 = true := by
        have := hM4_surg.2.2.1; simpa [v1', hv1'_set] using this

      let a0_arc := cpucOrbitBdryArc crs' v0' p0
      let b0_arc := khPartner (cpucSubMatching crs' v0') a0_arc
      obtain ⟨ha0_B, hb0_B, hb0_ne, ha0_iff⟩ := hOpenOrbitPair p0 hp0_lt' ho0
      let a2_arc := cpucOrbitBdryArc crs' v0' p2
      let b2_arc := khPartner (cpucSubMatching crs' v0') a2_arc
      obtain ⟨ha2_B, hb2_B, hb2_ne, ha2_iff⟩ := hOpenOrbitPair p2 hp2_lt' ho2
      have hDisj02 : ∀ u ∈ [a0_arc, b0_arc], ∀ w ∈ [a2_arc, b2_arc], u ≠ w := by
        intro u hu w hw heq
        subst heq
        have hu0 : cpucSubPortOfArc crs' u ∈ circleOfFlat crs' v0' p0 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          exact (ha0_iff u (hu.elim (fun h => h ▸ ha0_B) (fun h => h ▸ hb0_B))).mpr hu
        have hu2 : cpucSubPortOfArc crs' u ∈ circleOfFlat crs' v0' p2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          exact (ha2_iff u (hw.elim (fun h => h ▸ ha2_B) (fun h => h ▸ hb2_B))).mpr hw
        have hpu_lt : cpucSubPortOfArc crs' u < 4 * crs'.length :=
          ((hOV0.1 p0 hp0_lt').2.2.2.2.2.1 _ hu0).1
        have hp2_pu := (h_mem_symm crs' (cs ++ [s]) v0' hOrbNew hv0'_len p2 _ hp2_lt' hpu_lt).mp hu2
        have hp2_p0 := h_mem_trans crs' (cs ++ [s]) v0' hOrbNew hv0'_len p0 _ p2 hp0_lt' hu0 hp2_pu
        unfold sameCircleFlat at hSame
        rw [List.contains_iff_mem.mpr hp2_p0] at hSame
        exact Bool.false_ne_true hSame.symm

      have hB_act_4 : B_act.length = 4 := by
        have h4_nd : ([a0_arc, b0_arc] ++ [a2_arc, b2_arc]).Nodup := by
          rw [List.nodup_append]
          refine ⟨?_, ?_, hDisj02⟩
          · rw [List.nodup_cons, List.nodup_cons]
            exact ⟨by simp only [List.mem_singleton]; exact hb0_ne.symm, ⟨by simp, List.nodup_nil⟩⟩
          · rw [List.nodup_cons, List.nodup_cons]
            exact ⟨by simp only [List.mem_singleton]; exact hb2_ne.symm, ⟨by simp, List.nodup_nil⟩⟩
        have hPerm : B_act.Perm ([a0_arc, b0_arc] ++ [a2_arc, b2_arc]) := by
          rw [List.perm_ext_iff_of_nodup (List.Nodup.filter _ hbNew_nodup) h4_nd]
          intro a
          rw [hB_act_mem, List.mem_append]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨ha_B, h0 | h2⟩
            · exact Or.inl ((ha0_iff a ha_B).mp h0)
            · exact Or.inr ((ha2_iff a ha_B).mp h2)
          · rintro ((rfl | rfl) | (rfl | rfl))
            · exact ⟨ha0_B, Or.inl ((ha0_iff a0_arc ha0_B).mpr (Or.inl rfl))⟩
            · exact ⟨hb0_B, Or.inl ((ha0_iff b0_arc hb0_B).mpr (Or.inr rfl))⟩
            · exact ⟨ha2_B, Or.inr ((ha2_iff a2_arc ha2_B).mpr (Or.inl rfl))⟩
            · exact ⟨hb2_B, Or.inr ((ha2_iff b2_arc hb2_B).mpr (Or.inr rfl))⟩
        exact hPerm.length_eq

      have hL0_M4 := hLC0.1
      dsimp only at hL0_M4
      rw [hIotaKB0, hIotaKB2] at hL0_M4
      have hnL0_0 : nL0 = 0 := hL0_M4 ho0 ho2
      have hL1_M4 := hLC1.1
      dsimp only at hL1_M4
      rw [hIotaKB0, hIotaKB1] at hL1_M4
      have hnL1_0 : nL1 = 0 := hL1_M4 ho0' ho1'

      have hSadM4 : horizSaddleMap bPrev c M0 b0 b1 outM =
          if D_act ≤ 1 ∧ outM = (if D_act = 1 then 1 <<< k_act else 0) then 1 else 0 := by
        rw [hSadEval 0 0 [k_act] hnL0_0 hnL1_0 hOutAct (by simp only [List.length_singleton]; omega),
            hMk00 k_act]
        have hb0_0 : b0 = 0 := by
          have hb0' : b0 < 1 <<< 0 := hnL0_0 ▸ hb0
          have h1 : (1 <<< 0 : ℕ) = 1 := by decide
          omega
        have hb1_0 : b1 = 0 := by
          have hb1' : b1 < 1 <<< 0 := hnL1_0 ▸ hb1
          have h1 : (1 <<< 0 : ℕ) = 1 := by decide
          omega
        subst hb0_0; subst hb1_0
        have hD_act_eq : D_act = 0 := by
          dsimp [D_act, cpucUstActDots]
          change (if !cpucIsOpenOrbit crs' v0' p0 && !f0'.getD p0 false then 1 else 0) +
            (if !sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v0' p2 && !f0'.getD p2 false then 1 else 0) +
            (if !cpucIsOpenOrbit crs' v1' p0 && f1'.getD p0 false then 1 else 0) +
            (if sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v1' p1 && f1'.getD p1 false then 1 else 0) = 0
          rw [ho0, ho2, hSame, ho0', ho1']
          rfl
        rw [hD_act_eq]
        exact hEval00 k_act outM
      rw [hSadM4]
      exact hMulIte _ sgn

  · 
    have hSurgSplit := hSurgM.2.2 hSame
    have hSame1F : sameCircleFlat crs' v1' p0 p1 = false := by
      simpa [v1', hv1'_set] using hSurgSplit.2.1
    have hp2_in_p0 : p2 ∈ circleOfFlat crs' v0' p0 := List.contains_iff_mem.mp hSame
    have ho2_eq_o0 : cpucIsOpenOrbit crs' v0' p2 = cpucIsOpenOrbit crs' v0' p0 :=
      h_open_eq_of_mem crs' (cs ++ [s]) v0' hOrbNew hv0'_len p0 p2 hp0_lt' hp2_in_p0
    cases ho0 : cpucIsOpenOrbit crs' v0' p0
    · 
      have ho2 : cpucIsOpenOrbit crs' v0' p2 = false := ho2_eq_o0.trans ho0
      have hDotClosed := hDotM.2.1 hPA ho0 ho2
      change cpucSubEdgeCoeff crs' v0' f0' v1' f1' m outM =
        if D_act = 1 ∧ outM = 0 then sgn else 0 at hDotClosed
      rw [hDotClosed]
      have ho01' := hSurgSplit.2.2.2.1 ho0
      have ho0' : cpucIsOpenOrbit crs' v1' p0 = false := by simpa [v1', hv1'_set] using ho01'.1
      have ho1' : cpucIsOpenOrbit crs' v1' p1 = false := by simpa [v1', hv1'_set] using ho01'.2

      have hB_act_0 : B_act.length = 0 := by
        suffices B_act = [] by rw [this]; rfl
        rw [List.eq_nil_iff_forall_not_mem]
        intro a ha
        obtain ⟨ha_B, hOr⟩ := (hB_act_mem a).mp ha
        rcases hOr with h0 | h2
        · have := hBdryPort_open a ha_B p0 hp0_lt' h0; rw [ho0] at this; exact Bool.false_ne_true this
        · have := hBdryPort_open a ha_B p2 hp2_lt' h2; rw [ho2] at this; exact Bool.false_ne_true this

      have hL0_S1 := hLC0.2.1
      dsimp only at hL0_S1
      rw [hIotaKB0, hIotaKB2] at hL0_S1
      obtain ⟨hnL0_1, hp0_i0⟩ := hL0_S1 hSame ho0
      have hL1_S1 := hLC1.2.2.2.2
      dsimp only at hL1_S1
      rw [hIotaKB0, hIotaKB1] at hL1_S1
      obtain ⟨hnL1_2, j0, j1, hPair01, hp0_j0, hp1_j1⟩ := hL1_S1 hSame1F ho0' ho1'
      have hf0_p0 : f0'.getD p0 false = khTestBit b0 0 :=
        hLoop0 0 (by rw [hnL0_1]; omega) p0 hp0_i0
      have hf1_p0 : f1'.getD p0 false = khTestBit b1 j0 :=
        hLoop1 j0 (by rw [hnL1_2]; rcases hPair01 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) p0 hp0_j0
      have hf1_p1 : f1'.getD p1 false = khTestBit b1 j1 :=
        hLoop1 j1 (by rw [hnL1_2]; rcases hPair01 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega) p1 hp1_j1

      have hSadS1 : horizSaddleMap bPrev c M0 b0 b1 outM =
          if D_act = 1 ∧ outM = 0 then 1 else 0 := by
        rw [hSadEval 1 2 [] hnL0_1 hnL1_2 (hOutIdxsAct_closed ho0 ho2) (by simp only [List.length_nil]; omega), hMk12]
        have hb0_2 : b0 < 2 := by
          have hb0' : b0 < 1 <<< 1 := hnL0_1 ▸ hb0
          have h2 : (1 <<< 1 : ℕ) = 2 := by decide
          omega
        have hb1_4 : b1 < 4 := by
          have hb1' : b1 < 1 <<< 2 := hnL1_2 ▸ hb1
          have h4 : (1 <<< 2 : ℕ) = 4 := by decide
          omega
        have hD_act_eq : D_act = (if !khTestBit b0 0 then 1 else 0) +
            (if khTestBit b1 0 then 1 else 0) + (if khTestBit b1 1 then 1 else 0) := by
          dsimp [D_act, cpucUstActDots]
          change (if !cpucIsOpenOrbit crs' v0' p0 && !f0'.getD p0 false then 1 else 0) +
            (if !sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v0' p2 && !f0'.getD p2 false then 1 else 0) +
            (if !cpucIsOpenOrbit crs' v1' p0 && f1'.getD p0 false then 1 else 0) +
            (if sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v1' p1 && f1'.getD p1 false then 1 else 0) = _
          rw [ho0, ho2, hSame, ho0', ho1', hf0_p0, hf1_p0, hf1_p1]
          rcases hPair01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega
        rw [hD_act_eq]
        have hb0_cases : b0 = 0 ∨ b0 = 1 := by omega
        have hb1_cases : b1 = 0 ∨ b1 = 1 ∨ b1 = 2 ∨ b1 = 3 := by omega
        by_cases hout0 : outM = 0
        · subst hout0
          rcases hb0_cases with rfl | rfl <;>
            rcases hb1_cases with rfl | rfl | rfl | rfl <;> simp [khTestBit] <;> decide
        · have houtF : Nat.beq 0 outM = false := (h_beq_f 0 outM).mpr (Ne.symm hout0)
          rcases hb0_cases with rfl | rfl <;>
            rcases hb1_cases with rfl | rfl | rfl | rfl <;> simp [hout0, houtF]
      rw [hSadS1]
      exact hMulIte _ sgn

    · 
      have ho2 : cpucIsOpenOrbit crs' v0' p2 = true := ho2_eq_o0.trans ho0
      have ho_or : cpucIsOpenOrbit crs' v0' p0 = true ∨ cpucIsOpenOrbit crs' v0' p2 = true := Or.inl ho0
      obtain ⟨hk_lt, hOutAct⟩ := hOutIdxsAct_open ho_or
      have hDotOpen := (hDotM.2.2 hPA ho_or).2.2.2
      have hcOut_eq : khCyclesOfMatchings (cpucSubMatching crs' v0') (cpucSubMatching crs' v1') = cOut := by
        dsimp [cOut]; rw [hM0', hM1']
      let a_act := if cpucIsOpenOrbit crs' v0' p0 then cpucOrbitBdryArc crs' v0' p0
        else cpucOrbitBdryArc crs' v0' p2
      let k_act := khCycleIdxOfPt cOut a_act
      change cpucSubEdgeCoeff crs' v0' f0' v1' f1' m outM =
        if D_act ≤ 1 ∧ outM = (if D_act = 1 then
          1 <<< khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crs' v0') (cpucSubMatching crs' v1')) a_act
          else 0) then sgn else 0 at hDotOpen
      rw [hcOut_eq] at hDotOpen
      rw [hDotOpen]

      have ho01_ne : cpucIsOpenOrbit crs' v1' p0 ≠ cpucIsOpenOrbit crs' v1' p1 := by
        simpa [v1', hv1'_set] using hSurgSplit.2.2.2.2 ho0

      let a0_arc := cpucOrbitBdryArc crs' v0' p0
      let b0_arc := khPartner (cpucSubMatching crs' v0') a0_arc
      obtain ⟨ha0_B, hb0_B, hb0_ne, ha0_iff⟩ := hOpenOrbitPair p0 hp0_lt' ho0
      have hp0_in_p2 : p0 ∈ circleOfFlat crs' v0' p2 :=
        (h_mem_symm crs' (cs ++ [s]) v0' hOrbNew hv0'_len p0 p2 hp0_lt' hp2_lt').mp hp2_in_p0
      have hB_act_2 : B_act.length = 2 := by
        have hab_nd : [a0_arc, b0_arc].Nodup := by
          rw [List.nodup_cons, List.nodup_cons]
          exact ⟨by simp only [List.mem_singleton]; exact hb0_ne.symm, ⟨by simp, List.nodup_nil⟩⟩
        have hPerm : B_act.Perm [a0_arc, b0_arc] := by
          rw [List.perm_ext_iff_of_nodup (List.Nodup.filter _ hbNew_nodup) hab_nd]
          intro a
          rw [hB_act_mem]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨ha_B, h0 | h2⟩
            · exact (ha0_iff a ha_B).mp h0
            · have h0' := h_mem_trans crs' (cs ++ [s]) v0' hOrbNew hv0'_len p0 p2 _ hp0_lt' hp2_in_p0 h2
              exact (ha0_iff a ha_B).mp h0'
          · rintro (rfl | rfl)
            · exact ⟨ha0_B, Or.inl ((ha0_iff a0_arc ha0_B).mpr (Or.inl rfl))⟩
            · exact ⟨hb0_B, Or.inl ((ha0_iff b0_arc hb0_B).mpr (Or.inr rfl))⟩
        exact hPerm.length_eq

      have hL0_S2 := hLC0.1
      dsimp only at hL0_S2
      rw [hIotaKB0, hIotaKB2] at hL0_S2
      have hnL0_0 : nL0 = 0 := hL0_S2 ho0 ho2

      have hnL1_1_and_D : nL1 = 1 ∧ D_act = (if khTestBit b1 0 then 1 else 0) := by
        cases ho0' : cpucIsOpenOrbit crs' v1' p0 <;> cases ho1' : cpucIsOpenOrbit crs' v1' p1
        · exact absurd (ho0'.trans ho1'.symm) ho01_ne
        · have hL1_A := hLC1.2.2.1
          dsimp only at hL1_A
          rw [hIotaKB0, hIotaKB1] at hL1_A
          obtain ⟨hn1, hp0_j0⟩ := hL1_A hSame1F ho0' ho1'
          have hf1_p0 : f1'.getD p0 false = khTestBit b1 0 :=
            hLoop1 0 (by rw [hn1]; omega) p0 hp0_j0
          refine ⟨hn1, ?_⟩
          dsimp [D_act, cpucUstActDots]
          change (if !cpucIsOpenOrbit crs' v0' p0 && !f0'.getD p0 false then 1 else 0) +
            (if !sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v0' p2 && !f0'.getD p2 false then 1 else 0) +
            (if !cpucIsOpenOrbit crs' v1' p0 && f1'.getD p0 false then 1 else 0) +
            (if sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v1' p1 && f1'.getD p1 false then 1 else 0) = _
          rw [ho0, ho2, hSame, ho0', ho1', hf1_p0]
          simp
        · have hL1_B := hLC1.2.2.2.1
          dsimp only at hL1_B
          rw [hIotaKB0, hIotaKB1] at hL1_B
          obtain ⟨hn1, hp1_j0⟩ := hL1_B hSame1F ho0' ho1'
          have hf1_p1 : f1'.getD p1 false = khTestBit b1 0 :=
            hLoop1 0 (by rw [hn1]; omega) p1 hp1_j0
          refine ⟨hn1, ?_⟩
          dsimp [D_act, cpucUstActDots]
          change (if !cpucIsOpenOrbit crs' v0' p0 && !f0'.getD p0 false then 1 else 0) +
            (if !sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v0' p2 && !f0'.getD p2 false then 1 else 0) +
            (if !cpucIsOpenOrbit crs' v1' p0 && f1'.getD p0 false then 1 else 0) +
            (if sameCircleFlat crs' v0' p0 p2 && !cpucIsOpenOrbit crs' v1' p1 && f1'.getD p1 false then 1 else 0) = _
          rw [ho0, ho2, hSame, ho0', ho1', hf1_p1]
          simp
        · exact absurd (ho0'.trans ho1'.symm) ho01_ne

      obtain ⟨hnL1_1, hD_act_eq⟩ := hnL1_1_and_D
      have hSadS2 : horizSaddleMap bPrev c M0 b0 b1 outM =
          if D_act ≤ 1 ∧ outM = (if D_act = 1 then 1 <<< k_act else 0) then 1 else 0 := by
        rw [hSadEval 0 1 [k_act] hnL0_0 hnL1_1 hOutAct (by simp only [List.length_singleton]; omega),
            hMk01 k_act]
        have hb0_0 : b0 = 0 := by
          have hb0' : b0 < 1 <<< 0 := hnL0_0 ▸ hb0
          have h1 : (1 <<< 0 : ℕ) = 1 := by decide
          omega
        have hb1_2 : b1 < 2 := by
          have hb1' : b1 < 1 <<< 1 := hnL1_1 ▸ hb1
          have h2 : (1 <<< 1 : ℕ) = 2 := by decide
          omega
        subst hb0_0
        rw [hD_act_eq]
        exact hEval01 k_act b1 outM hb1_2
      rw [hSadS2]
      exact hMulIte _ sgn

