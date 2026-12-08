import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem wedge_subdiv_bdry_chains_and_eval : ∀ (K₀ Γ₀ intDom intTgt : List (ℝ × ℝ)) (ε₁ s : ℝ) (M_s : ℕ)
      (ownerK : Fin M_s → Fin K₀.length)
      (firstIdx lastIdx : Fin K₀.length → Fin M_s)
      (vDom vTgt : Fin M_s → ℝ × ℝ) (ν_par : Fin K₀.length → ℝ)
      (intDom_pk intTgt_pk : Fin K₀.length → List (ℝ × ℝ)),
      (hLen : K₀.length = Γ₀.length) →
      intDom.length = intTgt.length →
      WedgeHalfSlabSpec K₀ Γ₀ ε₁ M_s ownerK firstIdx lastIdx vDom vTgt ν_par →
      (∀ k : Fin K₀.length, (1 / 2 : ℝ) < 1 + s * ν_par k) →
      (let R := intDom.length
       let M₀ := K₀.length
       let firstTgt : Fin Γ₀.length → Fin M_s :=
         fun k => firstIdx ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen.symm⟩
       let lastTgt : Fin Γ₀.length → Fin M_s :=
         fun k => lastIdx ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen.symm⟩
       let evalDom := hsEvalTop M₀ intDom K₀ M_s ownerK firstIdx lastIdx vDom intDom_pk s
       let evalTgt := hsEvalTop M₀ intTgt Γ₀ M_s ownerK firstTgt lastTgt vTgt intTgt_pk s
       (∀ m : Fin M_s,
         let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
         let k := ownerK m
         (ownerK m = ownerK mp1 → m.val < (lastIdx k).val ∧ mp1.val = m.val + 1) ∧
         (ownerK m ≠ ownerK mp1 →
           m = lastIdx k ∧
           mp1 = firstIdx ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩)) ∧
       (∀ k : Fin K₀.length,
         let kp1 : Fin K₀.length := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
         let qm_s := K₀[k.val]'k.isLt + s • vDom (lastIdx k)
         let qmp1_s := K₀[kp1.val]'kp1.isLt + s • vDom (firstIdx kp1)
         let gm_s := Γ₀.getD k.val (0, 0) + s • vTgt (lastIdx k)
         let gmp1_s := Γ₀.getD kp1.val (0, 0) + s • vTgt (firstIdx kp1)
         evalDom (HSTopKey.edgeD (R + k.val) (R + kp1.val)) =
           (2 / 3 : ℝ) • qm_s + (1 / 3 : ℝ) • qmp1_s ∧
         evalTgt (HSTopKey.edgeD (R + k.val) (R + kp1.val)) =
           (2 / 3 : ℝ) • gm_s + (1 / 3 : ℝ) • gmp1_s ∧
         evalDom (HSTopKey.edgeD (R + kp1.val) (R + k.val)) =
           (1 / 3 : ℝ) • qm_s + (2 / 3 : ℝ) • qmp1_s ∧
         evalTgt (HSTopKey.edgeD (R + kp1.val) (R + k.val)) =
           (1 / 3 : ℝ) • gm_s + (2 / 3 : ℝ) • gmp1_s) ∧
       (∃ subPts1 : ℕ → List ℝ,
         (∀ m : ℕ, m < M_s → List.IsChain (· < ·) ((0 : ℝ) :: (subPts1 m ++ [1]))) ∧
         subdivPoly2D (List.ofFn (fun m : Fin M_s =>
           K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m)) subPts1 =
           (hsBdryKeys1 R M₀ M_s ownerK).map evalDom ∧
         subdivPoly2D (List.ofFn (fun m : Fin M_s =>
           Γ₀.getD (ownerK m).val (0, 0) + s • vTgt m)) subPts1 =
           (hsBdryKeys1 R M₀ M_s ownerK).map evalTgt) ∧
       (∀ t ∈ Set.Ioo (0 : ℝ) 1,
         ∃ subPts_t : ℕ → List ℝ,
           (∀ m : ℕ, m < M_s → List.IsChain (· < ·) ((0 : ℝ) :: (subPts_t m ++ [1]))) ∧
           subdivPoly2D (List.ofFn (fun m : Fin M_s =>
             K₀[(ownerK m).val]'(ownerK m).isLt + (s * t) • vDom m)) subPts_t =
             (hsRawBdryPairs R M₀ M_s ownerK).map
               (fun p => (1 - t) • evalIdxVert2D intDom K₀ p.1 + t • evalDom p.2) ∧
           subdivPoly2D (List.ofFn (fun m : Fin M_s =>
             Γ₀.getD (ownerK m).val (0, 0) + (s * t) • vTgt m)) subPts_t =
             (hsRawBdryPairs R M₀ M_s ownerK).map
               (fun p => (1 - t) • evalIdxVert2D intTgt Γ₀ p.1 + t • evalTgt p.2))) :=
by
  intro K₀ Γ₀ intDom intTgt ε₁ s M_s ownerK firstIdx lastIdx vDom vTgt ν_par
    intDom_pk intTgt_pk hLen hIntLen hWedge hScalePos
  let R := intDom.length
  let M₀ := K₀.length
  let firstTgt : Fin Γ₀.length → Fin M_s :=
    fun k => firstIdx ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen.symm⟩
  let lastTgt : Fin Γ₀.length → Fin M_s :=
    fun k => lastIdx ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen.symm⟩
  let evalDom := hsEvalTop M₀ intDom K₀ M_s ownerK firstIdx lastIdx vDom intDom_pk s
  let evalTgt := hsEvalTop M₀ intTgt Γ₀ M_s ownerK firstTgt lastTgt vTgt intTgt_pk s
  obtain ⟨_, hM0_ge3, hM0_le_Ms, _, _, hBlk, hFirst0, hStep, hLast, hPar, _⟩ := hWedge
  have hM0_pos : 0 < M₀ := by dsimp [M₀]; omega
  have hOwnFirst : ∀ j : Fin M₀, ownerK (firstIdx j) = j :=
    fun j => ((hBlk j).2 (firstIdx j)).mpr ⟨le_rfl, (hBlk j).1⟩
  have hK0_getD : ∀ (j : ℕ) (hj : j < K₀.length), K₀.getD j (0, 0) = K₀[j]'hj :=
    fun j hj => List.getD_eq_getElem K₀ (0, 0) hj

  have hBlockTrans : ∀ m : Fin M_s,
      let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
      let k := ownerK m
      (ownerK m = ownerK mp1 → m.val < (lastIdx k).val ∧ mp1.val = m.val + 1) ∧
      (ownerK m ≠ ownerK mp1 →
        m = lastIdx k ∧
        mp1 = firstIdx ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩) := by
    intro m
    let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    let k : Fin M₀ := ownerK m
    let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    obtain ⟨h_lo, h_hi⟩ := ((hBlk k).2 m).mp rfl
    rcases lt_or_eq_of_le h_hi with hlt | heq
    · have hlt_Ms : m.val + 1 < M_s := Nat.lt_of_le_of_lt hlt (lastIdx k).isLt
      have hmp1_val : mp1.val = m.val + 1 := by
        dsimp [mp1]
        exact Nat.mod_eq_of_lt hlt_Ms
      have hOwnEq : ownerK mp1 = k :=
        ((hBlk k).2 mp1).mpr ⟨by omega, by omega⟩
      exact ⟨fun _ => ⟨hlt, hmp1_val⟩, fun hne => False.elim (hne hOwnEq.symm)⟩
    · have hm_eq : m = lastIdx k := Fin.ext heq
      by_cases hk1 : k.val + 1 < M₀
      · have hkp1_val : kp1.val = k.val + 1 := by
          dsimp [kp1]
          exact Nat.mod_eq_of_lt hk1
        have hkp1_eq : kp1 = ⟨k.val + 1, hk1⟩ := Fin.ext hkp1_val
        have hstep_k : (lastIdx k).val + 1 = (firstIdx kp1).val := by
          rw [hkp1_eq]
          exact hStep k hk1
        have hmp1_val : mp1.val = (firstIdx kp1).val := by
          dsimp [mp1]
          rw [heq, hstep_k]
          exact Nat.mod_eq_of_lt (firstIdx kp1).isLt
        have hmp1_eq : mp1 = firstIdx kp1 := Fin.ext hmp1_val
        have hOwnNe : ownerK m ≠ ownerK mp1 := by
          intro hEq
          have h1 : k = kp1 := by
            calc k = ownerK m := rfl
              _ = ownerK mp1 := hEq
              _ = ownerK (firstIdx kp1) := by rw [hmp1_eq]
              _ = kp1 := hOwnFirst kp1
          have h2 : k.val = kp1.val := congrArg Fin.val h1
          omega
        exact ⟨fun hEq => False.elim (hOwnNe hEq), fun _ => ⟨hm_eq, hmp1_eq⟩⟩
      · have hk_last : k.val = M₀ - 1 := by
          have := k.isLt
          omega
        have hk_eq : k = ⟨M₀ - 1, Nat.sub_lt hM0_pos Nat.zero_lt_one⟩ := Fin.ext hk_last
        have hlast_val : (lastIdx k).val + 1 = M_s := by
          rw [hk_eq]
          exact hLast hM0_pos
        have hk1_M0 : k.val + 1 = M₀ := by omega
        have hkp1_val : kp1.val = 0 := by
          dsimp [kp1]
          rw [hk1_M0, Nat.mod_self]
        have hkp1_eq : kp1 = ⟨0, hM0_pos⟩ := Fin.ext hkp1_val
        have hfirst_val : (firstIdx kp1).val = 0 := by
          rw [hkp1_eq]
          exact hFirst0 hM0_pos
        have hmp1_val : mp1.val = (firstIdx kp1).val := by
          dsimp [mp1]
          rw [heq, hlast_val, Nat.mod_self, hfirst_val]
        have hmp1_eq : mp1 = firstIdx kp1 := Fin.ext hmp1_val
        have hOwnNe : ownerK m ≠ ownerK mp1 := by
          intro hEq
          have h1 : k = kp1 := by
            calc k = ownerK m := rfl
              _ = ownerK mp1 := hEq
              _ = ownerK (firstIdx kp1) := by rw [hmp1_eq]
              _ = kp1 := hOwnFirst kp1
          have h2 : k.val = kp1.val := congrArg Fin.val h1
          omega
        exact ⟨fun hEq => False.elim (hOwnNe hEq), fun _ => ⟨hm_eq, hmp1_eq⟩⟩

  have hNoRev : ∀ k : Fin M₀, (((k.val + 1) % M₀) + 1) % M₀ ≠ k.val := by
    intro k
    have hk_lt : k.val < M₀ := k.isLt
    by_cases h2 : k.val + 2 < M₀
    · have h1 : (k.val + 1) % M₀ = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show k.val + 1 + 1 = k.val + 2 from rfl, Nat.mod_eq_of_lt h2]
      omega
    · by_cases h1 : k.val + 1 < M₀
      · have heq2 : k.val + 2 = M₀ := by omega
        rw [Nat.mod_eq_of_lt h1, show k.val + 1 + 1 = M₀ from heq2, Nat.mod_self]
        omega
      · have heq1 : k.val + 1 = M₀ := by omega
        rw [heq1, Nat.mod_self, show 0 + 1 = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        omega

  have hEvalBase : ∀ (intV bdryV : List (ℝ × ℝ)) (_hInt : intV.length = R) (j : ℕ),
      evalIdxVert2D intV bdryV (R + j) = bdryV.getD j (0, 0) := by
    intro intV bdryV hInt j
    unfold evalIdxVert2D
    rw [if_neg (by omega), show R + j - intV.length = j by omega]

  have hEvalEdgeD : ∀ (intV bdryV : List (ℝ × ℝ))
      (firstB lastB : Fin bdryV.length → Fin M_s)
      (vMove : Fin M_s → ℝ × ℝ)
      (intV_pk : Fin M₀ → List (ℝ × ℝ))
      (_hIntV : intV.length = R)
      (hBdryV : bdryV.length = M₀)
      (hFB : ∀ j : Fin bdryV.length,
        firstB j = firstIdx ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hBdryV⟩)
      (hLB : ∀ j : Fin bdryV.length,
        lastB j = lastIdx ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hBdryV⟩)
      (k : Fin M₀),
      let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      let evalV := hsEvalTop M₀ intV bdryV M_s ownerK firstB lastB vMove intV_pk s
      let qm := bdryV.getD k.val (0, 0) + s • vMove (lastIdx k)
      let qmp1 := bdryV.getD kp1.val (0, 0) + s • vMove (firstIdx kp1)
      evalV (HSTopKey.edgeD (R + k.val) (R + kp1.val)) =
        (2 / 3 : ℝ) • qm + (1 / 3 : ℝ) • qmp1 ∧
      evalV (HSTopKey.edgeD (R + kp1.val) (R + k.val)) =
        (1 / 3 : ℝ) • qm + (2 / 3 : ℝ) • qmp1 := by
    intro intV bdryV firstB lastB vMove intV_pk hIntV hBdryV hFB hLB k
    let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    have hM_bdry : 0 < bdryV.length := Nat.lt_of_lt_of_eq hM0_pos hBdryV.symm
    have hu_k : intV.length ≤ R + k.val ∧ R + k.val < intV.length + bdryV.length := by
      have := k.isLt; omega
    have hu_kp1 : intV.length ≤ R + kp1.val ∧ R + kp1.val < intV.length + bdryV.length := by
      have := kp1.isLt; omega
    have hsub_k : R + k.val - intV.length = k.val := by omega
    have hsub_kp1 : R + kp1.val - intV.length = kp1.val := by omega
    let ku_k : Fin bdryV.length := ⟨R + k.val - intV.length, by omega⟩
    let ku_kp1 : Fin bdryV.length := ⟨R + kp1.val - intV.length, by omega⟩
    have hLB_k : lastB ku_k = lastIdx k := by
      rw [hLB ku_k]
      exact congrArg lastIdx (Fin.ext hsub_k)
    have hFB_kp1 : firstB ku_kp1 = firstIdx kp1 := by
      rw [hFB ku_kp1]
      exact congrArg firstIdx (Fin.ext hsub_kp1)
    constructor
    · change starEdgeThird2D intV bdryV M_s firstB lastB vMove s (R + k.val) (R + kp1.val) = _
      unfold starEdgeThird2D
      dsimp only
      rw [dif_pos hM_bdry, dif_pos hu_k, dif_pos hu_kp1]
      have hcond : (R + k.val - intV.length + 1) % bdryV.length = R + kp1.val - intV.length := by
        rw [hsub_k, hsub_kp1, hBdryV]
      rw [if_pos hcond]
      change (2 / 3 : ℝ) • (bdryV.getD (R + k.val - intV.length) (0, 0) + s • vMove (lastB ku_k)) +
          (1 / 3 : ℝ) • (bdryV.getD (R + kp1.val - intV.length) (0, 0) + s • vMove (firstB ku_kp1)) = _
      rw [hsub_k, hsub_kp1, hLB_k, hFB_kp1]
    · change starEdgeThird2D intV bdryV M_s firstB lastB vMove s (R + kp1.val) (R + k.val) = _
      unfold starEdgeThird2D
      dsimp only
      rw [dif_pos hM_bdry, dif_pos hu_kp1, dif_pos hu_k]
      have hcond1 : ¬ ((R + kp1.val - intV.length + 1) % bdryV.length = R + k.val - intV.length) := by
        rw [hsub_kp1, hsub_k, hBdryV]
        exact hNoRev k
      have hcond2 : (R + k.val - intV.length + 1) % bdryV.length = R + kp1.val - intV.length := by
        rw [hsub_k, hsub_kp1, hBdryV]
      rw [if_neg hcond1, if_pos hcond2]
      change (2 / 3 : ℝ) • (bdryV.getD (R + kp1.val - intV.length) (0, 0) + s • vMove (firstB ku_kp1)) +
          (1 / 3 : ℝ) • (bdryV.getD (R + k.val - intV.length) (0, 0) + s • vMove (lastB ku_k)) = _
      rw [hsub_kp1, hsub_k, hFB_kp1, hLB_k, add_comm]

  have hFinRangeVal : ∀ n : ℕ, (List.finRange n).map Fin.val = List.range n := by
    intro n
    apply List.ext_getElem <;> simp

  have hSubdivOfFn : ∀ (g : Fin M_s → ℝ × ℝ) (subPts : ℕ → List ℝ),
      subdivPoly2D (List.ofFn g) subPts =
        (List.finRange M_s).flatMap (fun m =>
          let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
          ((0 : ℝ) :: subPts m.val).map (fun α => (1 - α) • g m + α • g mp1)) := by
    intro g subPts
    let chunk : ℕ → List (ℝ × ℝ) := fun i =>
      if hi : i < M_s then
        let m : Fin M_s := ⟨i, hi⟩
        let mp1 : Fin M_s := ⟨(i + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt hi)⟩
        ((0 : ℝ) :: subPts i).map (fun α => (1 - α) • g m + α • g mp1)
      else []
    unfold subdivPoly2D
    have hL :
        (List.finRange (List.ofFn g).length).flatMap (fun m =>
          let q₀ := (List.ofFn g)[m.val]'m.isLt
          let q₁ := (List.ofFn g)[(m.val + 1) % (List.ofFn g).length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt m.isLt))
          ((0 : ℝ) :: subPts m.val).map (fun α => (1 - α) • q₀ + α • q₁)) =
        (List.finRange (List.ofFn g).length).flatMap (fun m => chunk m.val) := by
      apply List.flatMap_congr
      intro m _
      have hm : m.val < M_s := Nat.lt_of_lt_of_eq m.isLt (List.length_ofFn (f := g))
      dsimp only [chunk]
      rw [dif_pos hm]
      have hq0 : (List.ofFn g)[m.val]'m.isLt = g ⟨m.val, hm⟩ := by
        simp
      have hq1 : (List.ofFn g)[(m.val + 1) % (List.ofFn g).length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt m.isLt)) =
          g ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt hm)⟩ := by
        simp [List.length_ofFn]
      rw [hq0, hq1]
    have hR :
        (List.finRange M_s).flatMap (fun m => chunk m.val) =
        (List.finRange M_s).flatMap (fun m =>
          let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
          ((0 : ℝ) :: subPts m.val).map (fun α => (1 - α) • g m + α • g mp1)) := by
      apply List.flatMap_congr
      intro m _
      dsimp only [chunk]
      rw [dif_pos m.isLt]
    calc subdivPoly2D (List.ofFn g) subPts
        = (List.finRange (List.ofFn g).length).flatMap (fun m => chunk m.val) := hL
      _ = ((List.finRange (List.ofFn g).length).map Fin.val).flatMap chunk := by
            rw [List.flatMap_map]
      _ = (List.range (List.ofFn g).length).flatMap chunk := by rw [hFinRangeVal]
      _ = (List.range M_s).flatMap chunk := by rw [List.length_ofFn]
      _ = ((List.finRange M_s).map Fin.val).flatMap chunk := by rw [hFinRangeVal]
      _ = (List.finRange M_s).flatMap (fun m => chunk m.val) := by rw [List.flatMap_map]
      _ = _ := hR

  refine ⟨hBlockTrans, ?_, ?_, ?_⟩

  · intro k
    obtain ⟨hDomFwd, hDomBwd⟩ :=
      hEvalEdgeD intDom K₀ firstIdx lastIdx vDom intDom_pk rfl rfl
        (fun _ => rfl) (fun _ => rfl) k
    obtain ⟨hTgtFwd, hTgtBwd⟩ :=
      hEvalEdgeD intTgt Γ₀ firstTgt lastTgt vTgt intTgt_pk hIntLen.symm hLen.symm
        (fun _ => rfl) (fun _ => rfl) k
    let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    rw [hK0_getD k.val k.isLt, hK0_getD kp1.val kp1.isLt] at hDomFwd hDomBwd
    exact ⟨hDomFwd, hTgtFwd, hDomBwd, hTgtBwd⟩

  · let subPts1 : ℕ → List ℝ := fun m =>
      if hm : m < M_s then
        let mFin : Fin M_s := ⟨m, hm⟩
        let mp1 : Fin M_s := ⟨(m + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt hm)⟩
        if ownerK mFin = ownerK mp1 then [] else [(1 / 3 : ℝ), (2 / 3 : ℝ)]
      else []
    have hChain1 : ∀ m : ℕ, m < M_s → List.IsChain (· < ·) ((0 : ℝ) :: (subPts1 m ++ [1])) := by
      intro m hm
      dsimp only [subPts1]
      rw [dif_pos hm]
      split_ifs
      · simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton]
        norm_num
      · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton]
        norm_num
    have hSub1Side : ∀ (intV bdryV : List (ℝ × ℝ))
        (firstB lastB : Fin bdryV.length → Fin M_s)
        (vMove : Fin M_s → ℝ × ℝ)
        (intV_pk : Fin M₀ → List (ℝ × ℝ))
        (_hIntV : intV.length = R)
        (hBdryV : bdryV.length = M₀)
        (hFB : ∀ j : Fin bdryV.length,
          firstB j = firstIdx ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hBdryV⟩)
        (hLB : ∀ j : Fin bdryV.length,
          lastB j = lastIdx ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hBdryV⟩),
        let evalV := hsEvalTop M₀ intV bdryV M_s ownerK firstB lastB vMove intV_pk s
        subdivPoly2D (List.ofFn (fun m : Fin M_s =>
          bdryV.getD (ownerK m).val (0, 0) + s • vMove m)) subPts1 =
          (hsBdryKeys1 R M₀ M_s ownerK).map evalV := by
      intro intV bdryV firstB lastB vMove intV_pk hIntV hBdryV hFB hLB evalV
      let g1 : Fin M_s → ℝ × ℝ := fun m => bdryV.getD (ownerK m).val (0, 0) + s • vMove m
      rw [hSubdivOfFn g1 subPts1]
      unfold hsBdryKeys1
      rw [List.map_flatMap]
      apply List.flatMap_congr
      intro m _
      let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
      dsimp only [subPts1]
      rw [dif_pos m.isLt]
      change ((0 : ℝ) :: (if ownerK m = ownerK mp1 then [] else [(1 / 3 : ℝ), (2 / 3 : ℝ)])).map
          (fun α => (1 - α) • g1 m + α • g1 mp1) = _
      split_ifs with hEq
      · simp [g1, evalV, hsEvalTop]
      · let k : Fin M₀ := ownerK m
        let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        obtain ⟨hm_eq, hmp1_eq⟩ := (hBlockTrans m).2 hEq
        have hm_eq' : m = lastIdx k := hm_eq
        have hmp1_eq' : mp1 = firstIdx kp1 := hmp1_eq
        have hOwnMp1 : ownerK mp1 = kp1 := by
          rw [hmp1_eq']
          exact hOwnFirst kp1
        obtain ⟨hEdFwd, hEdBwd⟩ :=
          hEvalEdgeD intV bdryV firstB lastB vMove intV_pk hIntV hBdryV hFB hLB k
        have hEdFwd' : evalV (HSTopKey.edgeD (R + (ownerK m).val) (R + ((ownerK m).val + 1) % M₀)) =
            (2 / 3 : ℝ) • (bdryV.getD k.val (0, 0) + s • vMove (lastIdx k)) +
            (1 / 3 : ℝ) • (bdryV.getD kp1.val (0, 0) + s • vMove (firstIdx kp1)) := hEdFwd
        have hEdBwd' : evalV (HSTopKey.edgeD (R + ((ownerK m).val + 1) % M₀) (R + (ownerK m).val)) =
            (1 / 3 : ℝ) • (bdryV.getD k.val (0, 0) + s • vMove (lastIdx k)) +
            (2 / 3 : ℝ) • (bdryV.getD kp1.val (0, 0) + s • vMove (firstIdx kp1)) := hEdBwd
        have hg1_m : g1 m = bdryV.getD k.val (0, 0) + s • vMove (lastIdx k) :=
          congrArg (fun x => bdryV.getD k.val (0, 0) + s • vMove x) hm_eq'
        have hg1_mp1 : g1 mp1 = bdryV.getD kp1.val (0, 0) + s • vMove (firstIdx kp1) := by
          dsimp [g1]
          rw [hOwnMp1, hmp1_eq']
        have hwedge : evalV (HSTopKey.wedge m) = bdryV.getD k.val (0, 0) + s • vMove (lastIdx k) :=
          hg1_m
        simp only [List.map_cons, List.map_nil]
        rw [show (1 - (0 : ℝ)) = 1 by norm_num, one_smul, zero_smul, add_zero,
            show (1 - (1 / 3 : ℝ)) = (2 / 3 : ℝ) by norm_num,
            show (1 - (2 / 3 : ℝ)) = (1 / 3 : ℝ) by norm_num]
        rw [hwedge, hEdFwd', hEdBwd', hg1_m, hg1_mp1]
    have hDomFnEq :
        (fun m : Fin M_s => K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m) =
        (fun m : Fin M_s => K₀.getD (ownerK m).val (0, 0) + s • vDom m) := by
      funext m
      rw [hK0_getD (ownerK m).val (ownerK m).isLt]
    refine ⟨subPts1, hChain1, ?_, ?_⟩
    · rw [hDomFnEq]
      exact hSub1Side intDom K₀ firstIdx lastIdx vDom intDom_pk rfl rfl (fun _ => rfl) (fun _ => rfl)
    · exact hSub1Side intTgt Γ₀ firstTgt lastTgt vTgt intTgt_pk hIntLen.symm hLen.symm
        (fun _ => rfl) (fun _ => rfl)

  · intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    have h1mt : 0 < 1 - t := by linarith
    let μ_s : Fin M₀ → ℝ := fun k => 1 + s * ν_par k
    let μ_st : Fin M₀ → ℝ := fun k => (1 - t) + t * μ_s k
    let α₁ : Fin M₀ → ℝ := fun k => (t * μ_s k) / (3 * μ_st k)
    have hμs_pos : ∀ k : Fin M₀, 0 < μ_s k := fun k => by
      have := hScalePos k; dsimp [μ_s]; linarith
    have hμst_pos : ∀ k : Fin M₀, 0 < μ_st k := fun k => by
      have := mul_pos ht0 (hμs_pos k); dsimp [μ_st]; linarith
    have hα1_bounds : ∀ k : Fin M₀, 0 < α₁ k ∧ α₁ k < 1 / 3 := by
      intro k
      have hnum : 0 < t * μ_s k := mul_pos ht0 (hμs_pos k)
      have hden : 0 < 3 * μ_st k := by have := hμst_pos k; linarith
      refine ⟨div_pos hnum hden, ?_⟩
      dsimp only [α₁]
      rw [div_lt_iff₀ hden]
      dsimp only [μ_st]
      linarith
    have hα_mul : ∀ k : Fin M₀, α₁ k * μ_st k = (1 / 3 : ℝ) * (t * μ_s k) := by
      intro k
      have hne : μ_st k ≠ 0 := ne_of_gt (hμst_pos k)
      dsimp only [α₁]
      field_simp [hne]
    let subPts_t : ℕ → List ℝ := fun m =>
      if hm : m < M_s then
        let mFin : Fin M_s := ⟨m, hm⟩
        let mp1 : Fin M_s := ⟨(m + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt hm)⟩
        if ownerK mFin = ownerK mp1 then []
        else
          let a := α₁ (ownerK mFin)
          [a, 1 - 2 * a, 1 - a]
      else []
    have hChaint : ∀ m : ℕ, m < M_s → List.IsChain (· < ·) ((0 : ℝ) :: (subPts_t m ++ [1])) := by
      intro m hm
      dsimp only [subPts_t]
      rw [dif_pos hm]
      split_ifs
      · simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton]
        norm_num
      · obtain ⟨ha0, ha13⟩ := hα1_bounds (ownerK ⟨m, hm⟩)
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton]
        exact ⟨ha0, by linarith, by linarith, by linarith, trivial⟩
    have hSubtSide : ∀ (intV bdryV : List (ℝ × ℝ))
        (firstB lastB : Fin bdryV.length → Fin M_s)
        (vMove : Fin M_s → ℝ × ℝ)
        (intV_pk : Fin M₀ → List (ℝ × ℝ))
        (_hIntV : intV.length = R)
        (hBdryV : bdryV.length = M₀)
        (hFB : ∀ j : Fin bdryV.length,
          firstB j = firstIdx ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hBdryV⟩)
        (hLB : ∀ j : Fin bdryV.length,
          lastB j = lastIdx ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hBdryV⟩)
        (hParV : ∀ k : Fin M₀,
          let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
          vMove (firstIdx kp1) - vMove (lastIdx k) =
            (ν_par k) • (bdryV.getD kp1.val (0, 0) - bdryV.getD k.val (0, 0))),
        let evalV := hsEvalTop M₀ intV bdryV M_s ownerK firstB lastB vMove intV_pk s
        subdivPoly2D (List.ofFn (fun m : Fin M_s =>
          bdryV.getD (ownerK m).val (0, 0) + (s * t) • vMove m)) subPts_t =
          (hsRawBdryPairs R M₀ M_s ownerK).map
            (fun p => (1 - t) • evalIdxVert2D intV bdryV p.1 + t • evalV p.2) := by
      intro intV bdryV firstB lastB vMove intV_pk hIntV hBdryV hFB hLB hParV evalV
      let gt : Fin M_s → ℝ × ℝ := fun m => bdryV.getD (ownerK m).val (0, 0) + (s * t) • vMove m
      rw [hSubdivOfFn gt subPts_t]
      unfold hsRawBdryPairs
      rw [List.map_flatMap]
      apply List.flatMap_congr
      intro m _
      let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
      let k : Fin M₀ := ownerK m
      dsimp only [subPts_t]
      rw [dif_pos m.isLt]
      change ((0 : ℝ) :: (if ownerK m = ownerK mp1 then []
          else [α₁ k, 1 - 2 * α₁ k, 1 - α₁ k])).map
          (fun α => (1 - α) • gt m + α • gt mp1) = _
      split_ifs with hEq
      · simp only [List.map_cons, List.map_nil, evalV, hsEvalTop, hEvalBase intV bdryV hIntV]
        congr 1
        ext <;> simp [gt] <;> ring
      · let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        obtain ⟨hm_eq, hmp1_eq⟩ := (hBlockTrans m).2 hEq
        have hm_eq' : m = lastIdx k := hm_eq
        have hmp1_eq' : mp1 = firstIdx kp1 := hmp1_eq
        have hOwnMp1 : ownerK mp1 = kp1 := by
          rw [hmp1_eq']
          exact hOwnFirst kp1
        obtain ⟨hEdFwd, hEdBwd⟩ :=
          hEvalEdgeD intV bdryV firstB lastB vMove intV_pk hIntV hBdryV hFB hLB k
        let A₀ := bdryV.getD k.val (0, 0)
        let B₀ := bdryV.getD kp1.val (0, 0)
        let v₀ := vMove (lastIdx k)
        let qm := A₀ + s • v₀
        let qmp1 := B₀ + s • vMove (firstIdx kp1)
        have hEdFwd' : evalV (HSTopKey.edgeD (R + (ownerK m).val) (R + ((ownerK m).val + 1) % M₀)) =
            (2 / 3 : ℝ) • qm + (1 / 3 : ℝ) • qmp1 := hEdFwd
        have hEdBwd' : evalV (HSTopKey.edgeD (R + ((ownerK m).val + 1) % M₀) (R + (ownerK m).val)) =
            (1 / 3 : ℝ) • qm + (2 / 3 : ℝ) • qmp1 := hEdBwd
        have hv₁ : vMove (firstIdx kp1) = v₀ + (ν_par k) • (B₀ - A₀) :=
          eq_add_of_sub_eq' (hParV k)
        have hgt_m : gt m = A₀ + (s * t) • v₀ :=
          congrArg (fun x => A₀ + (s * t) • vMove x) hm_eq'
        have hgt_mp1 : gt mp1 = B₀ + (s * t) • (v₀ + (ν_par k) • (B₀ - A₀)) := by
          dsimp [gt, B₀]
          rw [hOwnMp1, hmp1_eq', hv₁]
        have hInterp : ∀ α : ℝ,
            (1 - α) • gt m + α • gt mp1 = A₀ + (s * t) • v₀ + (α * μ_st k) • (B₀ - A₀) := by
          intro α
          rw [hgt_m, hgt_mp1]
          ext <;> simp [μ_st, μ_s] <;> ring
        have hα2_mul : (1 - 2 * α₁ k) * μ_st k = μ_st k - 2 * ((1 / 3 : ℝ) * (t * μ_s k)) := by
          calc (1 - 2 * α₁ k) * μ_st k = μ_st k - 2 * (α₁ k * μ_st k) := by ring
            _ = μ_st k - 2 * ((1 / 3 : ℝ) * (t * μ_s k)) := by rw [hα_mul k]
        have hα3_mul : (1 - α₁ k) * μ_st k = μ_st k - (1 / 3 : ℝ) * (t * μ_s k) := by
          calc (1 - α₁ k) * μ_st k = μ_st k - α₁ k * μ_st k := by ring
            _ = μ_st k - (1 / 3 : ℝ) * (t * μ_s k) := by rw [hα_mul k]
        simp only [List.map_cons, List.map_nil, hInterp]
        rw [hEvalBase intV bdryV hIntV (ownerK m).val,
            hEvalBase intV bdryV hIntV (((ownerK m).val + 1) % M₀)]
        have hwedge : evalV (HSTopKey.wedge m) = qm :=
          congrArg (fun x => A₀ + s • vMove x) hm_eq'
        rw [hwedge, hEdFwd', hEdBwd', zero_mul, zero_smul, add_zero, hα_mul k, hα2_mul, hα3_mul]
        have hB0_eq : bdryV.getD (((ownerK m).val + 1) % M₀) (0, 0) = B₀ := rfl
        have hA0_eq : bdryV.getD (ownerK m).val (0, 0) = A₀ := rfl
        rw [hA0_eq, hB0_eq]
        have h1 : A₀ + (s * t) • v₀ = (1 - t) • A₀ + t • qm := by
          ext <;> simp [qm] <;> ring
        have h2 : A₀ + (s * t) • v₀ + ((1 / 3 : ℝ) * (t * μ_s k)) • (B₀ - A₀) =
            (1 - t) • A₀ + t • ((2 / 3 : ℝ) • qm + (1 / 3 : ℝ) • qmp1) := by
          ext <;> simp [qm, qmp1, hv₁, μ_s] <;> ring
        have h3 : A₀ + (s * t) • v₀ + (μ_st k - 2 * ((1 / 3 : ℝ) * (t * μ_s k))) • (B₀ - A₀) =
            (1 - t) • B₀ + t • ((2 / 3 : ℝ) • qm + (1 / 3 : ℝ) • qmp1) := by
          ext <;> simp [qm, qmp1, hv₁, μ_st, μ_s] <;> ring
        have h4 : A₀ + (s * t) • v₀ + (μ_st k - (1 / 3 : ℝ) * (t * μ_s k)) • (B₀ - A₀) =
            (1 - t) • B₀ + t • ((1 / 3 : ℝ) • qm + (2 / 3 : ℝ) • qmp1) := by
          ext <;> simp [qm, qmp1, hv₁, μ_st, μ_s] <;> ring
        rw [h2, h3, h4, h1]
    have hDomFnEq :
        (fun m : Fin M_s => K₀[(ownerK m).val]'(ownerK m).isLt + (s * t) • vDom m) =
        (fun m : Fin M_s => K₀.getD (ownerK m).val (0, 0) + (s * t) • vDom m) := by
      funext m
      rw [hK0_getD (ownerK m).val (ownerK m).isLt]
    have hParDom : ∀ k : Fin M₀,
        let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        vDom (firstIdx kp1) - vDom (lastIdx k) =
          (ν_par k) • (K₀.getD kp1.val (0, 0) - K₀.getD k.val (0, 0)) := by
      intro k kp1
      rw [hK0_getD kp1.val kp1.isLt, hK0_getD k.val k.isLt]
      exact (hPar k).1
    refine ⟨subPts_t, hChaint, ?_, ?_⟩
    · rw [hDomFnEq]
      exact hSubtSide intDom K₀ firstIdx lastIdx vDom intDom_pk rfl rfl
        (fun _ => rfl) (fun _ => rfl) hParDom
    · exact hSubtSide intTgt Γ₀ firstTgt lastTgt vTgt intTgt_pk hIntLen.symm hLen.symm
        (fun _ => rfl) (fun _ => rfl) (fun k => (hPar k).2)


theorem typed_tet_top_and_slice_perm_engine : (∀ (N L : ℕ) (tris : List (Fin N × Fin N × Fin N)) (bdryIdx : ℕ → Fin N),
      let dirEdges := tris.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
      let bdryEdges := (List.range L).map (fun r => (bdryIdx r, bdryIdx ((r + 1) % L)))
      dirEdges.Nodup →
      bdryEdges.Nodup →
      (∀ e ∈ dirEdges, e.1 ≠ e.2) →
      (∀ e ∈ bdryEdges, e ∈ dirEdges) →
      (∀ e ∈ dirEdges, (e ∈ bdryEdges ↔ Prod.swap e ∉ dirEdges)) →
      ∃ intEdges : List (Fin N × Fin N),
        dirEdges.Perm (bdryEdges ++ intEdges ++ intEdges.map Prod.swap)) ∧
    (∀ (N₀ N₁ : ℕ)
      (tetsI : List (Fin N₀ × Fin N₀ × Fin N₀ × Fin N₁))
      (tetsII : List (Fin N₀ × Fin N₀ × Fin N₁ × Fin N₁))
      (tetsIII : List (Fin N₀ × Fin N₁ × Fin N₁ × Fin N₁))
      (rawBdryPairs : List (Fin N₀ × Fin N₁)),
      let rawSliceTris : List ((Fin N₀ × Fin N₁) × (Fin N₀ × Fin N₁) × (Fin N₀ × Fin N₁)) :=
        (tetsI.map (fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.2.1, q.2.2.2)))) ++
        (tetsII.flatMap (fun q =>
          [((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.1, q.2.2.1)),
           ((q.1, q.2.2.2), (q.2.1, q.2.2.1), (q.1, q.2.2.1))])) ++
        (tetsIII.map (fun q => ((q.1, q.2.1), (q.1, q.2.2.1), (q.1, q.2.2.2))))
      let f001 := hsFaces001 tetsI tetsII
      let f011 := hsFaces011 tetsII tetsIII
      tetsI ≠ [] →
      tetsII.Nodup →
      rawBdryPairs.Nodup →
      3 ≤ rawBdryPairs.length →
      f001.Nodup →
      f011.Nodup →
      (∀ f ∈ f001, f.1 ≠ f.2.1) →
      (∀ g ∈ f011, g.2.1 ≠ g.2.2) →
      (∀ q ∈ tetsII, q.2.2.1 ≠ q.2.2.2) →
      (∀ q₁ ∈ tetsII, ∀ q₂ ∈ tetsII, q₁.1 ≠ q₂.2.1) →
      (let rawBdryEdges := (List.finRange rawBdryPairs.length).map (fun r =>
         (rawBdryPairs[r.val]'r.isLt,
          rawBdryPairs[(r.val + 1) % rawBdryPairs.length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt r.isLt))))
       (∀ e ∈ rawBdryEdges,
         (∃ f ∈ f001, e = ((f.1, f.2.2), (f.2.1, f.2.2))) ∨
         (∃ g ∈ f011, e = ((g.1, g.2.1), (g.1, g.2.2)))) →
       (∀ f ∈ f001,
         (((f.1, f.2.2), (f.2.1, f.2.2)) ∈ rawBdryEdges ↔ (f.2.1, f.1, f.2.2) ∉ f001)) →
       (∀ g ∈ f011,
         (((g.1, g.2.1), (g.1, g.2.2)) ∈ rawBdryEdges ↔ (g.1, g.2.2, g.2.1) ∉ f011)) →
       ∃ (K_sl : ℕ) (pairOf : Fin K_sl → Fin N₀ × Fin N₁)
         (bdryIdx_sl : ℕ → Fin K_sl)
         (sliceTris : List (Fin K_sl × Fin K_sl × Fin K_sl))
         (intEdges_sl : List (Fin K_sl × Fin K_sl)),
         Function.Injective pairOf ∧
         sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) = rawSliceTris ∧
         (∀ α : Fin K_sl, ∃ τ ∈ sliceTris, α = τ.1 ∨ α = τ.2.1 ∨ α = τ.2.2) ∧
         (∀ r : Fin rawBdryPairs.length,
           pairOf (bdryIdx_sl r.val) = rawBdryPairs[r.val]'r.isLt) ∧
         (let dirEdges_sl := sliceTris.flatMap (fun τ =>
            [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
          let bdryEdges_sl := (List.range rawBdryPairs.length).map (fun r =>
            (bdryIdx_sl r, bdryIdx_sl ((r + 1) % rawBdryPairs.length)))
          dirEdges_sl.Nodup ∧
          dirEdges_sl.Perm (bdryEdges_sl ++ intEdges_sl ++ intEdges_sl.map Prod.swap)))) :=
by
  have hEngine1 : ∀ (N L : ℕ) (tris : List (Fin N × Fin N × Fin N)) (bdryIdx : ℕ → Fin N),
      let dirEdges := tris.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
      let bdryEdges := (List.range L).map (fun r => (bdryIdx r, bdryIdx ((r + 1) % L)))
      dirEdges.Nodup →
      bdryEdges.Nodup →
      (∀ e ∈ dirEdges, e.1 ≠ e.2) →
      (∀ e ∈ bdryEdges, e ∈ dirEdges) →
      (∀ e ∈ dirEdges, (e ∈ bdryEdges ↔ Prod.swap e ∉ dirEdges)) →
      ∃ intEdges : List (Fin N × Fin N),
        dirEdges.Perm (bdryEdges ++ intEdges ++ intEdges.map Prod.swap) := by
    intro N L tris bdryIdx dirEdges bdryEdges hDirNodup hBdryNodup hNoLoop hBdrySub hTwin
    let intEdges : List (Fin N × Fin N) :=
      dirEdges.filter (fun e => decide (e ∉ bdryEdges ∧ e.1.val < e.2.val))
    have hMemInt : ∀ e : Fin N × Fin N,
        e ∈ intEdges ↔ e ∈ dirEdges ∧ e ∉ bdryEdges ∧ e.1.val < e.2.val := by
      intro e
      simp only [intEdges, List.mem_filter, decide_eq_true_eq]
    have hIntNodup : intEdges.Nodup := hDirNodup.filter _
    have hSwapNodup : (intEdges.map Prod.swap).Nodup := hIntNodup.map Prod.swap_injective
    have hBI_nodup : (bdryEdges ++ intEdges).Nodup :=
      hBdryNodup.append hIntNodup (fun a ha_b ha_i => ((hMemInt a).mp ha_i).2.1 ha_b)
    have hRhsNodup : (bdryEdges ++ intEdges ++ intEdges.map Prod.swap).Nodup := by
      refine hBI_nodup.append hSwapNodup (fun a ha_bi ha_sw => ?_)
      rcases List.mem_map.mp ha_sw with ⟨c, hc_i, rfl⟩
      obtain ⟨hc_dir, hc_nb, hc_lt⟩ := (hMemInt c).mp hc_i
      rcases List.mem_append.mp ha_bi with hc_sw_b | hc_sw_i
      · have hc_sw_dir : c.swap ∈ dirEdges := hBdrySub c.swap hc_sw_b
        have hc_ndir : Prod.swap c.swap ∉ dirEdges := (hTwin c.swap hc_sw_dir).mp hc_sw_b
        rw [Prod.swap_swap] at hc_ndir
        exact hc_ndir hc_dir
      · obtain ⟨_, _, hc_gt⟩ := (hMemInt c.swap).mp hc_sw_i
        exact Nat.lt_asymm hc_lt hc_gt
    refine ⟨intEdges, (List.perm_ext_iff_of_nodup hDirNodup hRhsNodup).mpr (fun e => ?_)⟩
    constructor
    · intro he_dir
      by_cases hB : e ∈ bdryEdges
      · exact List.mem_append_left _ (List.mem_append_left _ hB)
      · have hSwDir : e.swap ∈ dirEdges := by
           by_contra hNot
           exact hB ((hTwin e he_dir).mpr hNot)
        have hSwNb : e.swap ∉ bdryEdges := by
          intro hSwB
          have hNot : Prod.swap e.swap ∉ dirEdges := (hTwin e.swap hSwDir).mp hSwB
          rw [Prod.swap_swap] at hNot
          exact hNot he_dir
        have hValNe : e.1.val ≠ e.2.val := fun hv => hNoLoop e he_dir (Fin.ext hv)
        rcases Nat.lt_or_gt_of_ne hValNe with hlt | hgt
        · exact List.mem_append_left _ (List.mem_append_right _ ((hMemInt e).mpr ⟨he_dir, hB, hlt⟩))
        · have hSwInt : e.swap ∈ intEdges := (hMemInt e.swap).mpr ⟨hSwDir, hSwNb, hgt⟩
          apply List.mem_append_right
          rw [← Prod.swap_swap e]
          exact List.mem_map_of_mem hSwInt
    · intro he_rhs
      rcases List.mem_append.mp he_rhs with he_bi | he_sw
      · rcases List.mem_append.mp he_bi with he_b | he_i
        · exact hBdrySub e he_b
        · exact ((hMemInt e).mp he_i).1
      · rcases List.mem_map.mp he_sw with ⟨c, hc_i, rfl⟩
        obtain ⟨hc_dir, hc_nb, _⟩ := (hMemInt c).mp hc_i
        by_contra hNot
        exact hc_nb ((hTwin c hc_dir).mpr hNot)
  refine ⟨hEngine1, ?_⟩
  intro N₀ N₁ tetsI tetsII tetsIII rawBdryPairs rawSliceTris f001 f011
    htI_ne htII_nodup hBdryPairs_nodup _hBdryPairs_ge3 hf001_nodup hf011_nodup
    hf001_ne hf011_ne htII_top_ne htII_tier_ne rawBdryEdges
    hBdryInFaces hf001_twin hf011_twin
  let triEdges : ((Fin N₀ × Fin N₁) × (Fin N₀ × Fin N₁) × (Fin N₀ × Fin N₁)) →
      List ((Fin N₀ × Fin N₁) × (Fin N₀ × Fin N₁)) :=
    fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]
  let rawDirEdges : List ((Fin N₀ × Fin N₁) × (Fin N₀ × Fin N₁)) :=
    rawSliceTris.flatMap triEdges
  let Φ₀₀₁ : Fin N₀ × Fin N₀ × Fin N₁ → (Fin N₀ × Fin N₁) × (Fin N₀ × Fin N₁) :=
    fun f => ((f.1, f.2.2), (f.2.1, f.2.2))
  let Φ₀₁₁ : Fin N₀ × Fin N₁ × Fin N₁ → (Fin N₀ × Fin N₁) × (Fin N₀ × Fin N₁) :=
    fun g => ((g.1, g.2.1), (g.1, g.2.2))
  let diagFn : Fin N₀ × Fin N₀ × Fin N₁ × Fin N₁ → (Fin N₀ × Fin N₁) × (Fin N₀ × Fin N₁) :=
    fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.1))
  let L₁ := f001.map Φ₀₀₁
  let L₂ := f011.map Φ₀₁₁
  let L₃ := tetsII.map diagFn
  let L₄ := L₃.map Prod.swap

  have hPerm4 : rawDirEdges.Perm (((L₁ ++ L₂) ++ L₃) ++ L₄) := by
    have hFlatSingle : ∀ {α β : Type} (l : List α) (h : α → β),
        l.flatMap (fun x => [h x]) = l.map h := by
      intro α β l h
      induction l with
      | nil => rfl
      | cons hd tl ih => exact congrArg (h hd :: ·) ih
    have hPerm6 : ∀ {α : Type} (x1 x2 x3 x4 x5 x6 : α),
        [x1, x2, x3, x4, x5, x6].Perm ([x1, x5] ++ [x2, x6] ++ [x4] ++ [x3]) := by
      intro α x1 x2 x3 x4 x5 x6
      change [x1, x2, x3, x4, x5, x6].Perm [x1, x5, x2, x6, x4, x3]
      refine List.Perm.cons x1 ?_
      have p1 : [x2, x3, x4, x5, x6].Perm [x2, x3, x5, x4, x6] :=
        List.Perm.cons x2 (List.Perm.cons x3 (List.Perm.swap x5 x4 [x6]))
      have p2 : [x2, x3, x5, x4, x6].Perm [x2, x5, x3, x4, x6] :=
        List.Perm.cons x2 (List.Perm.swap x5 x3 [x4, x6])
      have p3 : [x2, x5, x3, x4, x6].Perm [x5, x2, x3, x4, x6] :=
        List.Perm.swap x5 x2 [x3, x4, x6]
      refine (p1.trans (p2.trans p3)).trans (List.Perm.cons x5 (List.Perm.cons x2 ?_))
      have p4 : [x3, x4, x6].Perm [x3, x6, x4] :=
        List.Perm.cons x3 (List.Perm.swap x6 x4 [])
      have p5 : [x3, x6, x4].Perm [x6, x3, x4] :=
        List.Perm.swap x6 x3 [x4]
      have p6 : [x6, x3, x4].Perm [x6, x4, x3] :=
        List.Perm.cons x6 (List.Perm.swap x4 x3 [])
      exact p4.trans (p5.trans p6)
    let f001_I := tetsI.flatMap (fun q =>
      [(q.1, q.2.1, q.2.2.2), (q.2.1, q.2.2.1, q.2.2.2), (q.2.2.1, q.1, q.2.2.2)])
    let f001_II := tetsII.flatMap (fun q =>
      [(q.1, q.2.1, q.2.2.2), (q.2.1, q.1, q.2.2.1)])
    let f011_II := tetsII.flatMap (fun q =>
      [(q.2.1, q.2.2.2, q.2.2.1), (q.1, q.2.2.1, q.2.2.2)])
    let f011_III := tetsIII.flatMap (fun q =>
      [(q.1, q.2.1, q.2.2.1), (q.1, q.2.2.1, q.2.2.2), (q.1, q.2.2.2, q.2.1)])
    let trisI := tetsI.map (fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.2.1, q.2.2.2)))
    let trisII := tetsII.flatMap (fun q =>
      [((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.1, q.2.2.1)),
       ((q.1, q.2.2.2), (q.2.1, q.2.2.1), (q.1, q.2.2.1))])
    let trisIII := tetsIII.map (fun q => ((q.1, q.2.1), (q.1, q.2.2.1), (q.1, q.2.2.2)))
    have hDirSplit : rawDirEdges =
        (trisI.flatMap triEdges ++ trisII.flatMap triEdges) ++ trisIII.flatMap triEdges := by
      dsimp only [rawDirEdges, rawSliceTris, trisI, trisII, trisIII]
      rw [List.flatMap_append, List.flatMap_append]
    have hI_eq : trisI.flatMap triEdges = f001_I.map Φ₀₀₁ := by
      dsimp only [trisI, f001_I, triEdges, Φ₀₀₁]
      simp only [List.flatMap_map, List.map_flatMap]
      rfl
    have hIII_eq : trisIII.flatMap triEdges = f011_III.map Φ₀₁₁ := by
      dsimp only [trisIII, f011_III, triEdges, Φ₀₁₁]
      simp only [List.flatMap_map, List.map_flatMap]
      rfl
    have hII_perm : (trisII.flatMap triEdges).Perm
        (((f001_II.map Φ₀₀₁ ++ f011_II.map Φ₀₁₁) ++ L₃) ++ L₄) := by
      have hLhsII : trisII.flatMap triEdges = tetsII.flatMap (fun q =>
          [((q.1, q.2.2.2), (q.2.1, q.2.2.2)),
           ((q.2.1, q.2.2.2), (q.2.1, q.2.2.1)),
           ((q.2.1, q.2.2.1), (q.1, q.2.2.2)),
           ((q.1, q.2.2.2), (q.2.1, q.2.2.1)),
           ((q.2.1, q.2.2.1), (q.1, q.2.2.1)),
           ((q.1, q.2.2.1), (q.1, q.2.2.2))]) := by
        dsimp only [trisII, triEdges]
        rw [List.flatMap_assoc]
        rfl
      have hA1 : f001_II.map Φ₀₀₁ = tetsII.flatMap (fun q =>
          [((q.1, q.2.2.2), (q.2.1, q.2.2.2)), ((q.2.1, q.2.2.1), (q.1, q.2.2.1))]) := by
        dsimp only [f001_II, Φ₀₀₁]
        rw [List.map_flatMap]
        rfl
      have hB1 : f011_II.map Φ₀₁₁ = tetsII.flatMap (fun q =>
          [((q.2.1, q.2.2.2), (q.2.1, q.2.2.1)), ((q.1, q.2.2.1), (q.1, q.2.2.2))]) := by
        dsimp only [f011_II, Φ₀₁₁]
        rw [List.map_flatMap]
        rfl
      have hC1 : L₃ = tetsII.flatMap (fun q => [((q.1, q.2.2.2), (q.2.1, q.2.2.1))]) := by
        dsimp only [L₃, diagFn]
        exact (hFlatSingle tetsII (fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.1)))).symm
      have hD1 : L₄ = tetsII.flatMap (fun q => [((q.2.1, q.2.2.1), (q.1, q.2.2.2))]) := by
        dsimp only [L₄, L₃, diagFn]
        rw [List.map_map]
        exact (hFlatSingle tetsII (fun q => ((q.2.1, q.2.2.1), (q.1, q.2.2.2)))).symm
      rw [hLhsII, hA1, hB1, hC1, hD1]
      have hStep1 := List.Perm.flatMap_left tetsII (fun q _ =>
        hPerm6 ((q.1, q.2.2.2), (q.2.1, q.2.2.2))
               ((q.2.1, q.2.2.2), (q.2.1, q.2.2.1))
               ((q.2.1, q.2.2.1), (q.1, q.2.2.2))
               ((q.1, q.2.2.2), (q.2.1, q.2.2.1))
               ((q.2.1, q.2.2.1), (q.1, q.2.2.1))
               ((q.1, q.2.2.1), (q.1, q.2.2.2)))
      refine hStep1.trans ?_
      refine (List.flatMap_append_perm tetsII
        (fun q => [((q.1, q.2.2.2), (q.2.1, q.2.2.2)), ((q.2.1, q.2.2.1), (q.1, q.2.2.1))] ++
                  [((q.2.1, q.2.2.2), (q.2.1, q.2.2.1)), ((q.1, q.2.2.1), (q.1, q.2.2.2))] ++
                  [((q.1, q.2.2.2), (q.2.1, q.2.2.1))])
        (fun q => [((q.2.1, q.2.2.1), (q.1, q.2.2.2))])).symm.trans ?_
      refine List.Perm.append_right _ ?_
      refine (List.flatMap_append_perm tetsII
        (fun q => [((q.1, q.2.2.2), (q.2.1, q.2.2.2)), ((q.2.1, q.2.2.1), (q.1, q.2.2.1))] ++
                  [((q.2.1, q.2.2.2), (q.2.1, q.2.2.1)), ((q.1, q.2.2.1), (q.1, q.2.2.2))])
        (fun q => [((q.1, q.2.2.2), (q.2.1, q.2.2.1))])).symm.trans ?_
      refine List.Perm.append_right _ ?_
      exact (List.flatMap_append_perm tetsII
        (fun q => [((q.1, q.2.2.2), (q.2.1, q.2.2.2)), ((q.2.1, q.2.2.1), (q.1, q.2.2.1))])
        (fun q => [((q.2.1, q.2.2.2), (q.2.1, q.2.2.1)), ((q.1, q.2.2.1), (q.1, q.2.2.2))])).symm
    have hL1_split : L₁ = f001_I.map Φ₀₀₁ ++ f001_II.map Φ₀₀₁ := by
      dsimp only [L₁, f001, hsFaces001, f001_I, f001_II]
      exact List.map_append
    have hL2_split : L₂ = f011_II.map Φ₀₁₁ ++ f011_III.map Φ₀₁₁ := by
      dsimp only [L₂, f011, hsFaces011, f011_II, f011_III]
      exact List.map_append
    rw [hDirSplit, hI_eq, hIII_eq, hL1_split, hL2_split]
    have hMid := ((List.Perm.refl (f001_I.map Φ₀₀₁)).append hII_perm).append
      (List.Perm.refl (f011_III.map Φ₀₁₁))
    refine hMid.trans ?_
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.append_left _
      (by rw [← List.append_assoc]; exact List.perm_append_comm)))

  have hΦ001_inj : Function.Injective Φ₀₀₁ := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    dsimp only [Φ₀₀₁] at h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h2 with ⟨rfl, _⟩
    rfl

  have hΦ011_inj : Function.Injective Φ₀₁₁ := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    dsimp only [Φ₀₁₁] at h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h2 with ⟨_, rfl⟩
    rfl

  have hDiag_inj : Function.Injective diagFn := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
    dsimp only [diagFn] at h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    rfl

  have hL1_nodup : L₁.Nodup := hf001_nodup.map hΦ001_inj
  have hL2_nodup : L₂.Nodup := hf011_nodup.map hΦ011_inj
  have hL3_nodup : L₃.Nodup := htII_nodup.map hDiag_inj
  have hL4_nodup : L₄.Nodup := hL3_nodup.map Prod.swap_injective

  have hSig1 : ∀ e ∈ L₁, e.1.1 ≠ e.2.1 ∧ e.1.2 = e.2.2 := by
    intro e he
    rcases List.mem_map.mp he with ⟨f, hf, rfl⟩
    exact ⟨hf001_ne f hf, rfl⟩

  have hSig2 : ∀ e ∈ L₂, e.1.1 = e.2.1 ∧ e.1.2 ≠ e.2.2 := by
    intro e he
    rcases List.mem_map.mp he with ⟨g, hg, rfl⟩
    exact ⟨rfl, hf011_ne g hg⟩

  have hSig3 : ∀ e ∈ L₃, e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧ ∃ q ∈ tetsII, e.1.1 = q.1 := by
    intro e he
    rcases List.mem_map.mp he with ⟨q, hq, rfl⟩
    exact ⟨htII_tier_ne q hq q hq, (htII_top_ne q hq).symm, q, hq, rfl⟩

  have hSig4 : ∀ e ∈ L₄, e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧ ∃ q ∈ tetsII, e.1.1 = q.2.1 := by
    intro e he
    rcases List.mem_map.mp he with ⟨e₃, he₃, rfl⟩
    rcases List.mem_map.mp he₃ with ⟨q, hq, rfl⟩
    exact ⟨(htII_tier_ne q hq q hq).symm, htII_top_ne q hq, q, hq, rfl⟩

  have hL12_nodup : (L₁ ++ L₂).Nodup :=
    hL1_nodup.append hL2_nodup (fun e he1 he2 => (hSig2 e he2).2 (hSig1 e he1).2)
  have hL123_nodup : ((L₁ ++ L₂) ++ L₃).Nodup :=
    hL12_nodup.append hL3_nodup (fun e he12 he3 => by
      rcases List.mem_append.mp he12 with he1 | he2
      · exact (hSig3 e he3).2.1 (hSig1 e he1).2
      · exact (hSig3 e he3).1 (hSig2 e he2).1)
  have hL1234_nodup : (((L₁ ++ L₂) ++ L₃) ++ L₄).Nodup :=
    hL123_nodup.append hL4_nodup (fun e he123 he4 => by
      rcases List.mem_append.mp he123 with he12 | he3
      · rcases List.mem_append.mp he12 with he1 | he2
        · exact (hSig4 e he4).2.1 (hSig1 e he1).2
        · exact (hSig4 e he4).1 (hSig2 e he2).1
      · obtain ⟨_, _, q₁, hq₁, heq₁⟩ := hSig3 e he3
        obtain ⟨_, _, q₂, hq₂, heq₂⟩ := hSig4 e he4
        exact htII_tier_ne q₁ hq₁ q₂ hq₂ (heq₁.symm.trans heq₂))
  have hRawDirNodup : rawDirEdges.Nodup := hPerm4.nodup_iff.mpr hL1234_nodup

  have hRawNoLoop : ∀ e ∈ rawDirEdges, e.1 ≠ e.2 := by
    intro e he hEq
    rcases List.mem_append.mp (hPerm4.mem_iff.mp he) with he123 | he4
    · rcases List.mem_append.mp he123 with he12 | he3
      · rcases List.mem_append.mp he12 with he1 | he2
        · exact (hSig1 e he1).1 (congrArg Prod.fst hEq)
        · exact (hSig2 e he2).2 (congrArg Prod.snd hEq)
      · exact (hSig3 e he3).2.1 (congrArg Prod.snd hEq)
    · exact (hSig4 e he4).2.1 (congrArg Prod.snd hEq)

  have hRawBdryNodup : rawBdryEdges.Nodup := by
    dsimp only [rawBdryEdges]
    refine (List.nodup_finRange rawBdryPairs.length).map (fun r₁ r₂ hEq => ?_)
    have h1 : rawBdryPairs[r₁.val]'r₁.isLt = rawBdryPairs[r₂.val]'r₂.isLt :=
      congrArg Prod.fst hEq
    exact Fin.ext (hBdryPairs_nodup.getElem_inj_iff.mp h1)

  have hRawBdrySubDir : ∀ e ∈ rawBdryEdges, e ∈ rawDirEdges := by
    intro e he
    rw [hPerm4.mem_iff]
    rcases hBdryInFaces e he with ⟨f, hf, rfl⟩ | ⟨g, hg, rfl⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem hf)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem hg)))

  have hRawTwin : ∀ e ∈ rawDirEdges, (e ∈ rawBdryEdges ↔ Prod.swap e ∉ rawDirEdges) := by
    intro e he
    rcases List.mem_append.mp (hPerm4.mem_iff.mp he) with he123 | he4
    · rcases List.mem_append.mp he123 with he12 | he3
      · rcases List.mem_append.mp he12 with he1 | he2
        · rcases List.mem_map.mp he1 with ⟨f, hf, rfl⟩
          have hSwEq : Prod.swap (Φ₀₀₁ f) = Φ₀₀₁ (f.2.1, f.1, f.2.2) := rfl
          have hSwMem : Prod.swap (Φ₀₀₁ f) ∈ rawDirEdges ↔ (f.2.1, f.1, f.2.2) ∈ f001 := by
            rw [hPerm4.mem_iff, hSwEq]
            constructor
            · intro hm
              rcases List.mem_append.mp hm with hm123 | hm4
              · rcases List.mem_append.mp hm123 with hm12 | hm3
                · rcases List.mem_append.mp hm12 with hm1 | hm2
                  · exact (List.mem_map_of_injective hΦ001_inj).mp hm1
                  · exact False.elim ((hSig2 _ hm2).2 rfl)
                · exact False.elim ((hSig3 _ hm3).2.1 rfl)
              · exact False.elim ((hSig4 _ hm4).2.1 rfl)
            · intro hmf
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_map_of_mem hmf)))
          exact (hf001_twin f hf).trans (not_iff_not.mpr hSwMem).symm
        · rcases List.mem_map.mp he2 with ⟨g, hg, rfl⟩
          have hSwEq : Prod.swap (Φ₀₁₁ g) = Φ₀₁₁ (g.1, g.2.2, g.2.1) := rfl
          have hSwMem : Prod.swap (Φ₀₁₁ g) ∈ rawDirEdges ↔ (g.1, g.2.2, g.2.1) ∈ f011 := by
            rw [hPerm4.mem_iff, hSwEq]
            constructor
            · intro hm
              rcases List.mem_append.mp hm with hm123 | hm4
              · rcases List.mem_append.mp hm123 with hm12 | hm3
                · rcases List.mem_append.mp hm12 with hm1 | hm2
                  · exact False.elim ((hSig1 _ hm1).1 rfl)
                  · exact (List.mem_map_of_injective hΦ011_inj).mp hm2
                · exact False.elim ((hSig3 _ hm3).1 rfl)
              · exact False.elim ((hSig4 _ hm4).1 rfl)
            · intro hmg
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                (List.mem_map_of_mem hmg)))
          exact (hf011_twin g hg).trans (not_iff_not.mpr hSwMem).symm
      · obtain ⟨hne1, hne2, _⟩ := hSig3 e he3
        have hNotBdry : e ∉ rawBdryEdges := by
          intro hb
          rcases hBdryInFaces e hb with ⟨f, _, rfl⟩ | ⟨g, _, rfl⟩
          · exact hne2 rfl
          · exact hne1 rfl
        have hSwIn : Prod.swap e ∈ rawDirEdges :=
          hPerm4.mem_iff.mpr (List.mem_append_right _ (List.mem_map_of_mem he3))
        exact ⟨fun hb => False.elim (hNotBdry hb), fun hns => False.elim (hns hSwIn)⟩
    · obtain ⟨hne1, hne2, _⟩ := hSig4 e he4
      have hNotBdry : e ∉ rawBdryEdges := by
        intro hb
        rcases hBdryInFaces e hb with ⟨f, _, rfl⟩ | ⟨g, _, rfl⟩
        · exact hne2 rfl
        · exact hne1 rfl
      rcases List.mem_map.mp he4 with ⟨a, ha3, rfl⟩
      have hSwIn : Prod.swap a.swap ∈ rawDirEdges := by
        rw [Prod.swap_swap]
        exact hPerm4.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ ha3))
      exact ⟨fun hb => False.elim (hNotBdry hb), fun hns => False.elim (hns hSwIn)⟩

  let activePairs : List (Fin N₀ × Fin N₁) :=
    (rawSliceTris.flatMap (fun τ => [τ.1, τ.2.1, τ.2.2])).dedup
  let K_sl : ℕ := activePairs.length

  have hKsl_pos : 0 < K_sl := by
    obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil tetsI htI_ne
    let τ₀ : (Fin N₀ × Fin N₁) × (Fin N₀ × Fin N₁) × (Fin N₀ × Fin N₁) :=
      ((q₀.1, q₀.2.2.2), (q₀.2.1, q₀.2.2.2), (q₀.2.2.1, q₀.2.2.2))
    have hτ₀ : τ₀ ∈ rawSliceTris :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hq₀))
    have hp₀ : τ₀.1 ∈ activePairs :=
      List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨τ₀, hτ₀, by simp⟩)
    exact List.length_pos_of_mem hp₀

  let pairOf : Fin K_sl → Fin N₀ × Fin N₁ := fun α => activePairs[α.val]'α.isLt
  let idxSl : Fin N₀ × Fin N₁ → Fin K_sl :=
    fun p => if h : activePairs.idxOf p < K_sl then ⟨activePairs.idxOf p, h⟩ else ⟨0, hKsl_pos⟩

  have hPairInj : Function.Injective pairOf := by
    intro α₁ α₂ hEq
    exact Fin.ext ((List.nodup_dedup _).getElem_inj_iff.mp hEq)

  have hPair_idxSl : ∀ {p : Fin N₀ × Fin N₁}, p ∈ activePairs → pairOf (idxSl p) = p := by
    intro p hp
    have hlt : activePairs.idxOf p < K_sl := List.idxOf_lt_length_of_mem hp
    dsimp only [idxSl, pairOf]
    simp only [hlt, ↓reduceDIte]
    exact List.getElem_idxOf hlt

  have hIdxSl_pair : ∀ α : Fin K_sl, idxSl (pairOf α) = α :=
    fun α => hPairInj (hPair_idxSl (List.getElem_mem α.isLt))

  let sliceTris : List (Fin K_sl × Fin K_sl × Fin K_sl) :=
    rawSliceTris.map (fun τ => (idxSl τ.1, idxSl τ.2.1, idxSl τ.2.2))

  have hSliceMapEq :
      sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) = rawSliceTris := by
    dsimp only [sliceTris]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id rawSliceTris]
    refine List.map_congr_left (fun τ hτ => ?_)
    have h1 : τ.1 ∈ activePairs :=
      List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
    have h2 : τ.2.1 ∈ activePairs :=
      List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
    have h3 : τ.2.2 ∈ activePairs :=
      List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
    dsimp only [Function.comp_apply, id_eq]
    rw [hPair_idxSl h1, hPair_idxSl h2, hPair_idxSl h3]

  have hSlInc : ∀ α : Fin K_sl, ∃ τ ∈ sliceTris, α = τ.1 ∨ α = τ.2.1 ∨ α = τ.2.2 := by
    intro α
    have hmem : pairOf α ∈ activePairs := List.getElem_mem α.isLt
    rcases List.mem_flatMap.mp (List.mem_dedup.mp hmem) with ⟨τ₀, hτ₀, h_in⟩
    refine ⟨(idxSl τ₀.1, idxSl τ₀.2.1, idxSl τ₀.2.2), List.mem_map_of_mem hτ₀, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h_in
    rcases h_in with h1 | h2 | h3
    · left; rw [← hIdxSl_pair α, h1]
    · right; left; rw [← hIdxSl_pair α, h2]
    · right; right; rw [← hIdxSl_pair α, h3]

  let bdryIdx_sl : ℕ → Fin K_sl :=
    fun r => if hr : r < rawBdryPairs.length then idxSl (rawBdryPairs[r]'hr) else ⟨0, hKsl_pos⟩

  have hBdrySlPair : ∀ r : Fin rawBdryPairs.length,
      pairOf (bdryIdx_sl r.val) = rawBdryPairs[r.val]'r.isLt := by
    intro r
    let e_r : (Fin N₀ × Fin N₁) × (Fin N₀ × Fin N₁) :=
      (rawBdryPairs[r.val]'r.isLt,
       rawBdryPairs[(r.val + 1) % rawBdryPairs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))
    have he_bdry : e_r ∈ rawBdryEdges :=
      List.mem_map_of_mem (List.mem_finRange r)
    have he_dir : e_r ∈ rawDirEdges := hRawBdrySubDir e_r he_bdry
    rcases List.mem_flatMap.mp he_dir with ⟨τ, hτ, he_in⟩
    have hp_act : e_r.1 ∈ activePairs := by
      apply List.mem_dedup.mpr
      refine List.mem_flatMap.mpr ⟨τ, hτ, ?_⟩
      simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at he_in ⊢
      rcases he_in with h1 | h2 | h3
      · left; exact congrArg Prod.fst h1
      · right; left; exact congrArg Prod.fst h2
      · right; right; exact congrArg Prod.fst h3
    dsimp only [bdryIdx_sl]
    simp only [r.isLt, ↓reduceDIte]
    exact hPair_idxSl hp_act

  let pairMap : Fin K_sl × Fin K_sl → (Fin N₀ × Fin N₁) × (Fin N₀ × Fin N₁) :=
    fun e => (pairOf e.1, pairOf e.2)
  have hPairMapInj : Function.Injective pairMap :=
    fun e₁ e₂ h => Prod.ext (hPairInj (congrArg Prod.fst h)) (hPairInj (congrArg Prod.snd h))

  let dirEdges_sl := sliceTris.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
  let bdryEdges_sl := (List.range rawBdryPairs.length).map (fun r =>
    (bdryIdx_sl r, bdryIdx_sl ((r + 1) % rawBdryPairs.length)))

  have hDirMap : dirEdges_sl.map pairMap = rawDirEdges := by
    dsimp only [rawDirEdges]
    rw [← hSliceMapEq]
    dsimp only [dirEdges_sl, triEdges, pairMap]
    simp only [List.map_flatMap, List.flatMap_map]
    rfl

  have hBdryMap : bdryEdges_sl.map pairMap = rawBdryEdges := by
    apply List.ext_getElem
    · simp [bdryEdges_sl, rawBdryEdges]
    · intro i hi1 hi2
      have hi : i < rawBdryPairs.length := by simpa [bdryEdges_sl] using hi1
      have hmod : (i + 1) % rawBdryPairs.length < rawBdryPairs.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
      simp only [bdryEdges_sl, rawBdryEdges, pairMap, List.getElem_map, List.getElem_range,
        List.getElem_finRange]
      exact Prod.ext (hBdrySlPair ⟨i, hi⟩) (hBdrySlPair ⟨(i + 1) % rawBdryPairs.length, hmod⟩)

  have hDirSlNodup : dirEdges_sl.Nodup :=
    (List.nodup_map_iff hPairMapInj).mp (hDirMap.symm ▸ hRawDirNodup)
  have hBdrySlNodup : bdryEdges_sl.Nodup :=
    (List.nodup_map_iff hPairMapInj).mp (hBdryMap.symm ▸ hRawBdryNodup)
  have hNoLoopSl : ∀ e ∈ dirEdges_sl, e.1 ≠ e.2 := by
    intro e he hEq
    have hm : pairMap e ∈ rawDirEdges := hDirMap ▸ List.mem_map_of_mem he
    exact hRawNoLoop (pairMap e) hm (congrArg pairOf hEq)
  have hBdrySubSl : ∀ e ∈ bdryEdges_sl, e ∈ dirEdges_sl := by
    intro e he
    rw [← List.mem_map_of_injective hPairMapInj, hDirMap]
    apply hRawBdrySubDir
    rw [← hBdryMap]
    exact List.mem_map_of_mem he
  have hTwinSl : ∀ e ∈ dirEdges_sl, (e ∈ bdryEdges_sl ↔ Prod.swap e ∉ dirEdges_sl) := by
    intro e he
    have hm : pairMap e ∈ rawDirEdges := hDirMap ▸ List.mem_map_of_mem he
    have hL : e ∈ bdryEdges_sl ↔ pairMap e ∈ rawBdryEdges := by
      rw [← hBdryMap, List.mem_map_of_injective hPairMapInj]
    have hR : Prod.swap e ∈ dirEdges_sl ↔ Prod.swap (pairMap e) ∈ rawDirEdges := by
      rw [← hDirMap, show Prod.swap (pairMap e) = pairMap (Prod.swap e) from rfl,
          List.mem_map_of_injective hPairMapInj]
    rw [hL, not_iff_not.mpr hR]
    exact hRawTwin (pairMap e) hm

  obtain ⟨intEdges_sl, hPermSl⟩ :=
    hEngine1 K_sl rawBdryPairs.length sliceTris bdryIdx_sl
      hDirSlNodup hBdrySlNodup hNoLoopSl hBdrySubSl hTwinSl
  exact ⟨K_sl, pairOf, bdryIdx_sl, sliceTris, intEdges_sl,
    hPairInj, hSliceMapEq, hSlInc, hBdrySlPair, hDirSlNodup, hPermSl⟩


theorem half_slab_top_key_geom_dets_and_panels : ∀ (K₀ Γ₀ : List (ℝ × ℝ)) (ε₁ s : ℝ) (σ₂ : ℤ) (centStart : ℕ)
      (intDom intTgt : List (ℝ × ℝ)) (idxTris : List (ℕ × ℕ × ℕ))
      (φ₀ φ₀_inv : ℝ × ℝ → ℝ × ℝ) (M_s : ℕ) (ownerK : Fin M_s → Fin K₀.length)
      (firstIdx lastIdx : Fin K₀.length → Fin M_s)
      (vDom vTgt : Fin M_s → ℝ × ℝ) (ν_par : Fin K₀.length → ℝ)
      (fanIntV fanIntC : Fin centStart → List ℕ)
      (fanBdryV fanBdryC : Fin K₀.length → List ℕ)
      (centStart_pk : Fin K₀.length → ℕ)
      (intDom_pk intTgt_pk : Fin K₀.length → List (ℝ × ℝ))
      (idxTris_pk : Fin K₀.length → List (ℕ × ℕ × ℕ))
      (φ_pk φ_inv_pk : Fin K₀.length → ℝ × ℝ → ℝ × ℝ),
      IsSimplePoly2D K₀ →
      IsSimplePoly2D Γ₀ →
      (hLen : K₀.length = Γ₀.length) →
      s ∈ Set.Ioc (0 : ℝ) ε₁ →
      IsPairedPolyWitness K₀ Γ₀ σ₂ centStart intDom intTgt idxTris φ₀ φ₀_inv →
      WedgeHalfSlabSpec K₀ Γ₀ ε₁ M_s ownerK firstIdx lastIdx vDom vTgt ν_par →
      (∀ w : Fin centStart,
        let fanV := fanIntV w
        let fanC := fanIntC w
        ∃ hlen : fanV.length = fanC.length,
          3 ≤ fanC.length ∧ fanV.Nodup ∧ fanC.Nodup ∧
          ∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = w.val ∨ b = w.val)) ↔
            ∃ j : Fin fanC.length,
              let x := fanV[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm)
              let y := fanV[(j.val + 1) % fanC.length]'(Nat.lt_of_lt_of_eq
                (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hlen.symm)
              let cj := fanC[j.val]'j.isLt
              (c = cj ∧ a = w.val ∧ b = x) ∨ (c = cj ∧ a = y ∧ b = w.val)) →
      (∀ k : Fin K₀.length,
        let R := intDom.length
        let M := K₀.length
        let fanV := fanBdryV k
        let fanC := fanBdryC k
        ∃ hlen : fanV.length = fanC.length + 1,
          1 ≤ fanC.length ∧ fanV.Nodup ∧ fanC.Nodup ∧
          fanV[0]'(Nat.lt_of_lt_of_eq (Nat.zero_lt_succ _) hlen.symm) =
            R + (k.val + 1) % M ∧
          fanV[fanC.length]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hlen.symm) =
            R + (k.val + M - 1) % M ∧
          ∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = R + k.val ∨ b = R + k.val)) ↔
            ∃ j : Fin fanC.length,
              let x := fanV[j.val]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j.isLt) hlen.symm)
              let y := fanV[j.val + 1]'(Nat.lt_of_lt_of_eq (Nat.succ_lt_succ j.isLt) hlen.symm)
              let cj := fanC[j.val]'j.isLt
              (c = cj ∧ a = R + k.val ∧ b = x) ∨ (c = cj ∧ a = y ∧ b = R + k.val)) →
      (let firstTgt : Fin Γ₀.length → Fin M_s :=
         fun k => firstIdx ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen.symm⟩
       let lastTgt : Fin Γ₀.length → Fin M_s :=
         fun k => lastIdx ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen.symm⟩
       (∀ t ∈ idxTris,
         let c := t.1; let u := t.2.1; let v := t.2.2
         let cd := evalIdxVert2D intDom K₀ c
         let ud := evalIdxVert2D intDom K₀ u
         let vd := evalIdxVert2D intDom K₀ v
         let mud := starMidPt2D intDom K₀ c u
         let mvd := starMidPt2D intDom K₀ c v
         let duvd := starEdgeThird2D intDom K₀ M_s firstIdx lastIdx vDom s u v
         let dvud := starEdgeThird2D intDom K₀ M_s firstIdx lastIdx vDom s v u
         let ct := evalIdxVert2D intTgt Γ₀ c
         let ut := evalIdxVert2D intTgt Γ₀ u
         let vt := evalIdxVert2D intTgt Γ₀ v
         let mut_ := starMidPt2D intTgt Γ₀ c u
         let mvt := starMidPt2D intTgt Γ₀ c v
         let duvt := starEdgeThird2D intTgt Γ₀ M_s firstTgt lastTgt vTgt s u v
         let dvut := starEdgeThird2D intTgt Γ₀ M_s firstTgt lastTgt vTgt s v u
         0 < det2D (mud - cd) (duvd - cd) ∧
         0 < det2D (ud - cd) (duvd - mud) ∧
         0 < det2D (dvud - cd) (mvd - cd) ∧
         0 < det2D (vd - cd) (mvd - dvud) ∧
         0 < det2D (duvd - cd) (dvud - cd) ∧
         0 < det2D (ud - cd) (dvud - duvd) ∧
         0 < det2D (vd - cd) (dvud - duvd) ∧
         0 < (σ₂ : ℝ) * det2D (mut_ - ct) (duvt - ct) ∧
         0 < (σ₂ : ℝ) * det2D (ut - ct) (duvt - mut_) ∧
         0 < (σ₂ : ℝ) * det2D (dvut - ct) (mvt - ct) ∧
         0 < (σ₂ : ℝ) * det2D (vt - ct) (mvt - dvut) ∧
         0 < (σ₂ : ℝ) * det2D (duvt - ct) (dvut - ct) ∧
         0 < (σ₂ : ℝ) * det2D (ut - ct) (dvut - duvt) ∧
         0 < (σ₂ : ℝ) * det2D (vt - ct) (dvut - duvt)) →
       (∀ k : Fin K₀.length,
         let k_tgt : Fin Γ₀.length := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen⟩
         let Pk := wedgeStarPocket2D intDom K₀ M_s firstIdx lastIdx vDom
           (fanBdryV k) (fanBdryC k) k s
         let Pk' := wedgeStarPocket2D intTgt Γ₀ M_s firstTgt lastTgt vTgt
           (fanBdryV k) (fanBdryC k) k_tgt s
         IsPairedPolyWitness Pk Pk' σ₂ (centStart_pk k) (intDom_pk k) (intTgt_pk k)
           (idxTris_pk k) (φ_pk k) (φ_inv_pk k)) →
       let R := intDom.length
       let M₀ := K₀.length
       let R_pk : Fin M₀ → ℕ := fun k => (intDom_pk k).length
       let evalDom := hsEvalTop M₀ intDom K₀ M_s ownerK firstIdx lastIdx vDom intDom_pk s
       let evalTgt := hsEvalTop M₀ intTgt Γ₀ M_s ownerK firstTgt lastTgt vTgt intTgt_pk s
       let rI := hsRawTetsI R M₀ M_s idxTris
       let rII := hsRawTetsII R M₀ M_s idxTris
       let rIII := hsRawTetsIII R M₀ M_s centStart idxTris firstIdx lastIdx
         fanIntV fanIntC fanBdryV fanBdryC R_pk idxTris_pk
       (∀ k : Fin M₀,
         (hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k).map evalDom =
           wedgeStarPocket2D intDom K₀ M_s firstIdx lastIdx vDom
             (fanBdryV k) (fanBdryC k) k s ∧
         (hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k).map evalTgt =
           wedgeStarPocket2D intTgt Γ₀ M_s firstTgt lastTgt vTgt
             (fanBdryV k) (fanBdryC k) ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen⟩ s) ∧
       rI ≠ [] ∧
       (∀ q ∈ rI,
         0 < det2D (evalIdxVert2D intDom K₀ q.2.1 - evalIdxVert2D intDom K₀ q.1)
                   (evalIdxVert2D intDom K₀ q.2.2.1 - evalIdxVert2D intDom K₀ q.1) ∧
         0 < (σ₂ : ℝ) * det2D (evalIdxVert2D intTgt Γ₀ q.2.1 - evalIdxVert2D intTgt Γ₀ q.1)
                               (evalIdxVert2D intTgt Γ₀ q.2.2.1 - evalIdxVert2D intTgt Γ₀ q.1)) ∧
       (∀ q ∈ rII,
         0 < det2D (evalIdxVert2D intDom K₀ q.2.1 - evalIdxVert2D intDom K₀ q.1)
                   (evalDom q.2.2.1 - evalDom q.2.2.2) ∧
         0 < (σ₂ : ℝ) * det2D (evalIdxVert2D intTgt Γ₀ q.2.1 - evalIdxVert2D intTgt Γ₀ q.1)
                               (evalTgt q.2.2.1 - evalTgt q.2.2.2)) ∧
       (∀ q ∈ rIII,
         0 < det2D (evalDom q.2.2.1 - evalDom q.2.1) (evalDom q.2.2.2 - evalDom q.2.1) ∧
         0 < (σ₂ : ℝ) * det2D (evalTgt q.2.2.1 - evalTgt q.2.1)
                               (evalTgt q.2.2.2 - evalTgt q.2.1)) ∧
       (∀ t ∈ idxTris, ∃ q ∈ rI, q.1 = t.1 ∧ q.2.1 = t.2.1 ∧ q.2.2.1 = t.2.2) ∧
       (∀ q ∈ rI, (q.1, q.2.1, q.2.2.1) ∈ idxTris) ∧
       (∀ q ∈ rII, ∃ t ∈ idxTris, q.1 = t.1 ∧ (q.2.1 = t.2.1 ∨ q.2.1 = t.2.2)) ∧
       (∀ q ∈ rII, ∃ q' ∈ rIII, q.2.2.1 = q'.2.2.2 ∧ q.2.2.2 = q'.2.2.1) ∧
       (∀ m : Fin M_s,
         let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
         if ownerK m = ownerK mp1 then
           ∃ q ∈ rIII, q.1 = R + (ownerK m).val ∧
             q.2.2.1 = HSTopKey.wedge m ∧ q.2.2.2 = HSTopKey.wedge mp1
         else
           let k := ownerK m
           let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
           (∃ q ∈ rIII, q.1 = R + k.val ∧ q.2.2.1 = HSTopKey.wedge m ∧
             q.2.2.2 = HSTopKey.edgeD (R + k.val) (R + kp1.val)) ∧
           (∃ q ∈ rIII, q.1 = R + kp1.val ∧
             q.2.2.1 = HSTopKey.edgeD (R + kp1.val) (R + k.val) ∧
             q.2.2.2 = HSTopKey.wedge mp1) ∧
           (∃ q ∈ rI, q.2.1 = R + k.val ∧ q.2.2.1 = R + kp1.val ∧
             q.2.2.2 = HSTopKey.edgeD (R + k.val) (R + kp1.val)) ∧
           (∃ q ∈ rII, q.2.1 = R + kp1.val ∧
             q.2.2.1 = HSTopKey.edgeD (R + kp1.val) (R + k.val) ∧
             q.2.2.2 = HSTopKey.edgeD (R + k.val) (R + kp1.val)))) :=
by
  intro K₀ Γ₀ ε₁ s σ₂ centStart intDom intTgt idxTris φ₀ φ₀_inv
    M_s ownerK firstIdx lastIdx vDom vTgt ν_par
    fanIntV fanIntC fanBdryV fanBdryC
    centStart_pk intDom_pk intTgt_pk idxTris_pk φ_pk φ_inv_pk
    hSimpK hSimpΓ hLen hs hWit0 hWedge hFanInt hFanBdry
    firstTgt lastTgt hDet14 hPocketWit
    R M₀ R_pk evalDom evalTgt rI rII rIII

  have hM0_ge3 : 3 ≤ K₀.length := hSimpK.1
  have hΓ0_ge3 : 3 ≤ Γ₀.length := hSimpΓ.1
  obtain ⟨_, hCentLtR, hIntTgtLen, hIdxNe, _, _, hConfDom0, hDetTgt0,
    _, _, _, _, _, _, hBdryBase0, _⟩ := id hWit0
  have hDetDom0 := hConfDom0.2.1
  obtain ⟨_, _, hM0_le_Ms, _, _, hBlockChar, hFirst0, hStep, hLastM, _⟩ := id hWedge

  have hGetD : ∀ {α : Type _} (l : List α) (i : ℕ) (d : α) (h : i < l.length),
      l.getD i d = l[i]'h := by
    intro α l i d h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

  have hMapGetD : ∀ {α β : Type _} (f : α → β) (l : List α) (P : List β)
      (hEq : l.map f = P) (r : ℕ) (hr : r < l.length) (d₁ : α) (d₂ : β),
      f (l.getD r d₁) = P.getD r d₂ := by
    intro α β f l P hEq r hr d₁ d₂
    subst hEq
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]

  have hFilterEq : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < M_s),
      (List.finRange M_s).filter (fun m : Fin M_s => decide (a ≤ m.val ∧ m.val ≤ b)) =
        List.ofFn (fun i : Fin (b - a + 1) => (⟨a + i.val, by omega⟩ : Fin M_s)) := by
    intro a b hab hb
    let W := b - a + 1
    let l₁ := (List.finRange M_s).filter (fun m : Fin M_s => decide (a ≤ m.val ∧ m.val ≤ b))
    let l₂ := List.ofFn (fun i : Fin W => (⟨a + i.val, by omega⟩ : Fin M_s))
    have hl₁_nd : l₁.Nodup := (List.nodup_finRange M_s).filter _
    have hl₂_nd : l₂.Nodup := by
      rw [List.nodup_ofFn]
      intro i₁ i₂ hEq
      have hv : a + i₁.val = a + i₂.val := congrArg Fin.val hEq
      exact Fin.ext (by omega)
    have hl₁_pw : List.Pairwise (· < ·) l₁ := (List.sortedLT_finRange M_s).pairwise.filter _
    have hl₂_pw : List.Pairwise (· < ·) l₂ := by
      rw [List.pairwise_ofFn]
      intro i₁ i₂ hlt
      rw [Fin.lt_def] at hlt ⊢
      dsimp only
      omega
    have hperm : l₁.Perm l₂ := by
      rw [List.perm_ext_iff_of_nodup hl₁_nd hl₂_nd]
      intro m
      simp only [l₁, l₂, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        List.mem_ofFn, Fin.ext_iff]
      constructor
      · rintro ⟨ha_le, hb_le⟩
        exact ⟨⟨m.val - a, by omega⟩, by dsimp only; omega⟩
      · rintro ⟨i, hi_eq⟩
        have hi_lt := i.isLt
        omega
    exact List.Perm.eq_of_pairwise (fun x y _ _ hxy hyx => absurd hxy (lt_asymm hyx))
      hl₁_pw hl₂_pw hperm

  have hPkMapEq : ∀ k : Fin M₀,
      (hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k).map evalDom =
        wedgeStarPocket2D intDom K₀ M_s firstIdx lastIdx vDom
          (fanBdryV k) (fanBdryC k) k s ∧
      (hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k).map evalTgt =
        wedgeStarPocket2D intTgt Γ₀ M_s firstTgt lastTgt vTgt
          (fanBdryV k) (fanBdryC k) ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen⟩ s := by
    intro k
    let k_tgt : Fin Γ₀.length := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen⟩
    have hFirstEq : firstTgt k_tgt = firstIdx k := rfl
    have hLastEq : lastTgt k_tgt = lastIdx k := rfl
    constructor
    · dsimp only [hsPkBdryKeys, wedgeStarPocket2D, R, M₀, evalDom]
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.map_flatMap]
      have hWDom : List.map (hsEvalTop K₀.length intDom K₀ M_s ownerK firstIdx lastIdx vDom
            intDom_pk s ∘ HSTopKey.wedge)
          (List.filter (fun m => decide ((firstIdx k).val ≤ m.val ∧ m.val ≤ (lastIdx k).val))
            (List.finRange M_s)) =
          List.map (fun m => K₀.getD k.val (0, 0) + s • vDom m)
          (List.filter (fun m => decide ((firstIdx k).val ≤ m.val ∧ m.val ≤ (lastIdx k).val))
            (List.finRange M_s)) := by
        apply List.map_congr_left
        intro m hm
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
        have hown : ownerK m = k := ((hBlockChar k).2 m).mpr hm
        dsimp only [Function.comp_apply, hsEvalTop]
        rw [hown]
      rw [hWDom]
      rfl
    · change (hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k).map evalTgt =
        wedgeStarPocket2D intTgt Γ₀ M_s firstTgt lastTgt vTgt (fanBdryV k) (fanBdryC k) k_tgt s
      dsimp only [hsPkBdryKeys, wedgeStarPocket2D, R, M₀, evalTgt]
      rw [hIntTgtLen, hFirstEq, hLastEq]
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.map_flatMap]
      have hWTgt : List.map (hsEvalTop K₀.length intTgt Γ₀ M_s ownerK firstTgt lastTgt vTgt
            intTgt_pk s ∘ HSTopKey.wedge)
          (List.filter (fun m => decide ((firstIdx k).val ≤ m.val ∧ m.val ≤ (lastIdx k).val))
            (List.finRange M_s)) =
          List.map (fun m => Γ₀.getD k_tgt.val (0, 0) + s • vTgt m)
          (List.filter (fun m => decide ((firstIdx k).val ≤ m.val ∧ m.val ≤ (lastIdx k).val))
            (List.finRange M_s)) := by
        apply List.map_congr_left
        intro m hm
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
        have hown : ownerK m = k := ((hBlockChar k).2 m).mpr hm
        dsimp only [Function.comp_apply, hsEvalTop, k_tgt]
        rw [hown]
      rw [hWTgt]
      rfl

  have hEvalMapPk : ∀ (k : Fin M₀) (idx : ℕ),
      let bk := hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k
      let k_tgt : Fin Γ₀.length := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen⟩
      let Pk := wedgeStarPocket2D intDom K₀ M_s firstIdx lastIdx vDom
        (fanBdryV k) (fanBdryC k) k s
      let Pk' := wedgeStarPocket2D intTgt Γ₀ M_s firstTgt lastTgt vTgt
        (fanBdryV k) (fanBdryC k) k_tgt s
      let mp := hsMapPkKey R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC R_pk k
      idx < R_pk k + bk.length →
      evalDom (mp idx) = evalIdxVert2D (intDom_pk k) Pk idx ∧
      evalTgt (mp idx) = evalIdxVert2D (intTgt_pk k) Pk' idx := by
    intro k idx bk k_tgt Pk Pk' mp hIdxLt
    obtain ⟨_, _, hIntTgtPkLen, _⟩ := id (hPocketWit k)
    have hIntTgtPkLen' : (intTgt_pk k).length = R_pk k := hIntTgtPkLen
    have hPkEq : bk.map evalDom = Pk := (hPkMapEq k).1
    have hPk'Eq : bk.map evalTgt = Pk' := (hPkMapEq k).2
    by_cases hlt : idx < R_pk k
    · have hlt_dom : idx < (intDom_pk k).length := hlt
      have hlt_tgt : idx < (intTgt_pk k).length := hIntTgtPkLen'.symm ▸ hlt
      dsimp only [mp, hsMapPkKey, evalIdxVert2D]
      simp only [hlt, hlt_dom, hlt_tgt, ↓reduceIte]
      exact ⟨rfl, rfl⟩
    · have hlt_dom : ¬ (idx < (intDom_pk k).length) := hlt
      have hlt_tgt : ¬ (idx < (intTgt_pk k).length) := by rw [hIntTgtPkLen']; exact hlt
      have hr : idx - R_pk k < bk.length := by omega
      dsimp only [mp, hsMapPkKey, evalIdxVert2D]
      simp only [hlt, hlt_dom, hlt_tgt, ↓reduceIte]
      refine ⟨hMapGetD evalDom bk Pk hPkEq (idx - R_pk k) hr (HSTopKey.cent 0) (0, 0), ?_⟩
      rw [hIntTgtPkLen']
      exact hMapGetD evalTgt bk Pk' hPk'Eq (idx - R_pk k) hr (HSTopKey.cent 0) (0, 0)

  have hScaleDet1 : ∀ (W X C : ℝ × ℝ),
      det2D (((2 / 3 : ℝ) • W + (1 / 3 : ℝ) • X) - W)
            (((2 / 3 : ℝ) • W + (1 / 3 : ℝ) • C) - W) =
        (1 / 9 : ℝ) * det2D (W - C) (X - C) := by
    intro W X C
    dsimp only [det2D]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have hScaleDet2 : ∀ (W Y C : ℝ × ℝ),
      det2D (((2 / 3 : ℝ) • W + (1 / 3 : ℝ) • C) - W)
            (((2 / 3 : ℝ) • W + (1 / 3 : ℝ) • Y) - W) =
        (1 / 9 : ℝ) * det2D (Y - C) (W - C) := by
    intro W Y C
    dsimp only [det2D]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  refine ⟨hPkMapEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩

  
  · intro hnil
    exact hIdxNe (List.map_eq_nil_iff.mp hnil)

  
  · intro q hq
    dsimp only [rI, hsRawTetsI] at hq
    rcases List.mem_map.mp hq with ⟨t, ht, hqt⟩
    have hq_coords : q.1 = t.1 ∧ q.2.1 = t.2.1 ∧ q.2.2.1 = t.2.2 := by
      split_ifs at hqt <;> subst hqt <;> exact ⟨rfl, rfl, rfl⟩
    rw [hq_coords.1, hq_coords.2.1, hq_coords.2.2]
    exact ⟨hDetDom0 (evalIdxTri2D intDom K₀ t) (List.mem_map_of_mem ht),
           hDetTgt0 (evalIdxTri2D intTgt Γ₀ t) (List.mem_map_of_mem ht)⟩

  
  · intro q hq
    dsimp only [rII, hsRawTetsII] at hq
    rcases List.mem_flatMap.mp hq with ⟨t, ht, hqt⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hDet14 t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqt
    rcases hqt with rfl | rfl | hcent
    · exact ⟨h2, h9⟩
    · exact ⟨h4, h11⟩
    · split_ifs at hcent <;> subst hcent
      · exact ⟨h6, h13⟩
      · exact ⟨h7, h14⟩

  
  · intro q hq
    dsimp only [rIII, hsRawTetsIII] at hq
    rcases List.mem_append.mp hq with hq12 | hq3
    · rcases List.mem_append.mp hq12 with hq1 | hq2
      · 
        rcases List.mem_flatMap.mp hq1 with ⟨t, ht, hqt⟩
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hDet14 t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqt
        rcases hqt with rfl | rfl | rfl
        · exact ⟨h1, h8⟩
        · exact ⟨h3, h10⟩
        · exact ⟨h5, h12⟩
      · 
        rcases List.mem_flatMap.mp hq2 with ⟨w, _, hqw⟩
        rcases List.mem_flatMap.mp hqw with ⟨j, _, hqj⟩
        obtain ⟨hlen_w, _, _, _, hFanIff⟩ := hFanInt w
        let L := (fanIntC w).length
        have hjV : j.val < (fanIntV w).length := Nat.lt_of_lt_of_eq j.isLt hlen_w.symm
        have hj1V : (j.val + 1) % L < (fanIntV w).length :=
          Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hlen_w.symm
        let x := (fanIntV w).getD j.val 0
        let y := (fanIntV w).getD ((j.val + 1) % L) 0
        let cj := (fanIntC w)[j.val]'j.isLt
        have hx_eq : x = (fanIntV w)[j.val]'hjV := hGetD (fanIntV w) j.val 0 hjV
        have hy_eq : y = (fanIntV w)[(j.val + 1) % L]'hj1V :=
          hGetD (fanIntV w) ((j.val + 1) % L) 0 hj1V
        have hTriX : (cj, w.val, x) ∈ idxTris :=
          ((hFanIff cj w.val x).mpr ⟨j, Or.inl ⟨rfl, rfl, hx_eq⟩⟩).1
        have hTriY : (cj, y, w.val) ∈ idxTris :=
          ((hFanIff cj y w.val).mpr ⟨j, Or.inr ⟨rfl, hy_eq, rfl⟩⟩).1
        have hM0_pos : 0 < K₀.length := by omega
        have hΓ0_pos : 0 < Γ₀.length := by omega
        have hw_not_bdry_dom : ¬ (intDom.length ≤ w.val ∧ w.val < intDom.length + K₀.length) := by
          have hw_lt := w.isLt; omega
        have hw_not_bdry_tgt : ¬ (intTgt.length ≤ w.val ∧ w.val < intTgt.length + Γ₀.length) := by
          have hw_lt := w.isLt; omega
        have hEdgeDom : ∀ z : ℕ, evalDom (HSTopKey.edgeD w.val z) =
            (2 / 3 : ℝ) • evalIdxVert2D intDom K₀ w.val +
            (1 / 3 : ℝ) • evalIdxVert2D intDom K₀ z := by
          intro z
          dsimp only [evalDom, hsEvalTop, starEdgeThird2D]
          simp only [hM0_pos, hw_not_bdry_dom, ↓reduceDIte]
        have hEdgeTgt : ∀ z : ℕ, evalTgt (HSTopKey.edgeD w.val z) =
            (2 / 3 : ℝ) • evalIdxVert2D intTgt Γ₀ w.val +
            (1 / 3 : ℝ) • evalIdxVert2D intTgt Γ₀ z := by
          intro z
          dsimp only [evalTgt, hsEvalTop, starEdgeThird2D]
          simp only [hΓ0_pos, hw_not_bdry_tgt, ↓reduceDIte]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqj
        rcases hqj with rfl | rfl
        · have hDomBase := hDetDom0 (evalIdxTri2D intDom K₀ (cj, w.val, x))
            (List.mem_map_of_mem hTriX)
          have hTgtBase := hDetTgt0 (evalIdxTri2D intTgt Γ₀ (cj, w.val, x))
            (List.mem_map_of_mem hTriX)
          dsimp only [evalIdxTri2D] at hDomBase hTgtBase
          constructor
          · rw [hEdgeDom x]
            dsimp only [evalDom, hsEvalTop, starMidPt2D]
            rw [hScaleDet1]
            linarith
          · rw [hEdgeTgt x]
            dsimp only [evalTgt, hsEvalTop, starMidPt2D]
            rw [hScaleDet1]
            linarith
        · have hDomBase := hDetDom0 (evalIdxTri2D intDom K₀ (cj, y, w.val))
            (List.mem_map_of_mem hTriY)
          have hTgtBase := hDetTgt0 (evalIdxTri2D intTgt Γ₀ (cj, y, w.val))
            (List.mem_map_of_mem hTriY)
          dsimp only [evalIdxTri2D] at hDomBase hTgtBase
          constructor
          · rw [hEdgeDom y]
            dsimp only [evalDom, hsEvalTop, starMidPt2D]
            rw [hScaleDet2]
            linarith
          · rw [hEdgeTgt y]
            dsimp only [evalTgt, hsEvalTop, starMidPt2D]
            rw [hScaleDet2]
            linarith
    · 
      rcases List.mem_flatMap.mp hq3 with ⟨k, _, hqk⟩
      rcases List.mem_map.mp hqk with ⟨tk, htk, rfl⟩
      let bk := hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k
      let k_tgt : Fin Γ₀.length := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen⟩
      let Pk := wedgeStarPocket2D intDom K₀ M_s firstIdx lastIdx vDom
        (fanBdryV k) (fanBdryC k) k s
      let Pk' := wedgeStarPocket2D intTgt Γ₀ M_s firstTgt lastTgt vTgt
        (fanBdryV k) (fanBdryC k) k_tgt s
      have hPkLen : Pk.length = bk.length := by
        dsimp only [Pk, bk]; rw [← (hPkMapEq k).1, List.length_map]
      obtain ⟨_, hCentPkLt, _, _, _, hBoundsPk, hConfPk, hDetTgtPk, _⟩ := id (hPocketWit k)
      have hCentPkLt' : centStart_pk k < R_pk k := hCentPkLt
      obtain ⟨_, htk1, htk2, htk3, _⟩ := hBoundsPk tk htk
      have hb1 : tk.1 < R_pk k + bk.length :=
        Nat.lt_of_lt_of_le htk1 (Nat.le_add_right _ _)
      have hb2 : tk.2.1 < R_pk k + bk.length := by
        rcases htk2 with h2a | h2b
        · exact Nat.lt_of_lt_of_le (Nat.lt_trans h2a hCentPkLt') (Nat.le_add_right _ _)
        · have h2b' : tk.2.1 < R_pk k + Pk.length := h2b.2
          rwa [hPkLen] at h2b'
      have hb3 : tk.2.2 < R_pk k + bk.length := by
        rcases htk3 with h3a | h3b
        · exact Nat.lt_of_lt_of_le (Nat.lt_trans h3a hCentPkLt') (Nat.le_add_right _ _)
        · have h3b' : tk.2.2 < R_pk k + Pk.length := h3b.2
          rwa [hPkLen] at h3b'
      obtain ⟨he1d, he1t⟩ := hEvalMapPk k tk.1 hb1
      obtain ⟨he2d, he2t⟩ := hEvalMapPk k tk.2.1 hb2
      obtain ⟨he3d, he3t⟩ := hEvalMapPk k tk.2.2 hb3
      dsimp only at he1d he1t he2d he2t he3d he3t ⊢
      rw [he1d, he2d, he3d, he1t, he2t, he3t]
      exact ⟨hConfPk.2.1 (evalIdxTri2D (intDom_pk k) Pk tk) (List.mem_map_of_mem htk),
             hDetTgtPk (evalIdxTri2D (intTgt_pk k) Pk' tk) (List.mem_map_of_mem htk)⟩

  
  · intro t ht
    refine ⟨(if hsUseDvuCenter R M₀ t.2.1 t.2.2 then (t.1, t.2.1, t.2.2, HSTopKey.edgeD t.2.2 t.2.1)
             else (t.1, t.2.1, t.2.2, HSTopKey.edgeD t.2.1 t.2.2)),
            List.mem_map_of_mem ht, ?_⟩
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩

  
  · intro q hq
    dsimp only [rI, hsRawTetsI] at hq
    rcases List.mem_map.mp hq with ⟨t, ht, hqt⟩
    split_ifs at hqt <;> subst hqt <;> exact ht

  
  · intro q hq
    dsimp only [rII, hsRawTetsII] at hq
    rcases List.mem_flatMap.mp hq with ⟨t, ht, hqt⟩
    refine ⟨t, ht, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqt
    rcases hqt with rfl | rfl | hcent
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr rfl⟩
    · split_ifs at hcent <;> subst hcent
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr rfl⟩

  
  · intro q hq
    dsimp only [rII, hsRawTetsII] at hq
    rcases List.mem_flatMap.mp hq with ⟨t, ht, hqt⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqt
    rcases hqt with rfl | rfl | hcent
    · refine ⟨(t.1, HSTopKey.cent t.1, HSTopKey.mid t.1 t.2.1, HSTopKey.edgeD t.2.1 t.2.2), ?_,
        rfl, rfl⟩
      dsimp only [rIII, hsRawTetsIII]
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨t, ht, by simp⟩))
    · refine ⟨(t.1, HSTopKey.cent t.1, HSTopKey.edgeD t.2.2 t.2.1, HSTopKey.mid t.1 t.2.2), ?_,
        rfl, rfl⟩
      dsimp only [rIII, hsRawTetsIII]
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨t, ht, by simp⟩))
    · refine ⟨(t.1, HSTopKey.cent t.1, HSTopKey.edgeD t.2.1 t.2.2, HSTopKey.edgeD t.2.2 t.2.1), ?_,
        ?_⟩
      · dsimp only [rIII, hsRawTetsIII]
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨t, ht, by simp⟩))
      · split_ifs at hcent <;> subst hcent <;> exact ⟨rfl, rfl⟩

  
  · have hLastFlat : ∀ (fc : List ℕ) (h1 : 1 ≤ fc.length)
        (g : Fin fc.length → HSTopKey M₀ M_s) (d : ℕ → HSTopKey M₀ M_s),
        ∃ pre : List (HSTopKey M₀ M_s),
          (List.finRange fc.length).flatMap (fun j => [g j, d (j.val + 1)]) =
            pre ++ [d fc.length] := by
      intro fc h1 g d
      cases fc with
      | nil => simp at h1
      | cons c₀ cs =>
        dsimp only [List.length]
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton]
        exact ⟨((List.finRange cs.length).map Fin.castSucc).flatMap (fun j => [g j, d (j.val + 1)]) ++
          [g (Fin.last cs.length)], by simp [List.append_assoc]⟩

    have hPkConsecInRIII : ∀ (k' : Fin M₀) (r : ℕ)
        (hr : r < (hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k').length),
        let bk := hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k'
        let M_pk := bk.length
        ∃ q ∈ rIII,
          q.1 = R + k'.val ∧
          q.2.2.1 = bk[r]'hr ∧
          q.2.2.2 = bk[(r + 1) % M_pk]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) := by
      intro k' r hr bk M_pk
      let Pk := wedgeStarPocket2D intDom K₀ M_s firstIdx lastIdx vDom
        (fanBdryV k') (fanBdryC k') k' s
      have hPkLen : Pk.length = M_pk := by
        dsimp only [Pk, M_pk, bk]; rw [← (hPkMapEq k').1, List.length_map]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hBdryPk, _⟩ := id (hPocketWit k')
      let r_fin : Fin Pk.length := ⟨r, hPkLen.symm ▸ hr⟩
      obtain ⟨c_pk, hc_pk, _⟩ := (hBdryPk r_fin).1
      have hPkLen' : (wedgeStarPocket2D intDom K₀ M_s firstIdx lastIdx vDom
          (fanBdryV k') (fanBdryC k') k' s).length = M_pk := hPkLen
      have hc_pk' : (c_pk, R_pk k' + r, R_pk k' + (r + 1) % M_pk) ∈ idxTris_pk k' := by
        dsimp only [R_pk]
        simpa only [r_fin, hPkLen'] using hc_pk
      let mp := hsMapPkKey R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC R_pk k'
      refine ⟨(R + k'.val, mp c_pk, mp (R_pk k' + r), mp (R_pk k' + (r + 1) % M_pk)), ?_,
        rfl, ?_, ?_⟩
      · dsimp only [rIII, hsRawTetsIII]
        exact List.mem_append_right _
          (List.mem_flatMap.mpr ⟨k', List.mem_finRange k', List.mem_map_of_mem hc_pk'⟩)
      · have hnot : ¬ (R_pk k' + r < R_pk k') := by omega
        have hsub : R_pk k' + r - R_pk k' = r := by omega
        dsimp only [mp, hsMapPkKey]
        simp only [hnot, ↓reduceIte, hsub]
        exact hGetD bk r (HSTopKey.cent 0) hr
      · have hr1 : (r + 1) % M_pk < M_pk := Nat.mod_lt _ (Nat.zero_lt_of_lt hr)
        have hnot : ¬ (R_pk k' + (r + 1) % M_pk < R_pk k') := by omega
        have hsub : R_pk k' + (r + 1) % M_pk - R_pk k' = (r + 1) % M_pk := by omega
        dsimp only [mp, hsMapPkKey]
        simp only [hnot, ↓reduceIte, hsub]
        exact hGetD bk ((r + 1) % M_pk) (HSTopKey.cent 0) hr1

    have hBkSlots : ∀ (k' : Fin M₀),
        let bk := hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k'
        let a := (firstIdx k').val
        let b := (lastIdx k').val
        let W := b - a + 1
        let M_pk := bk.length
        W < M_pk ∧
        (∀ (i : ℕ) (hi : i < W) (hiM : i < M_pk),
          bk[i]'hiM = HSTopKey.wedge ⟨a + i, by have := (lastIdx k').isLt; omega⟩) ∧
        (∀ hW : W < M_pk,
          bk[W]'hW = HSTopKey.edgeD (R + k'.val) (R + (k'.val + 1) % M₀)) ∧
        (∀ hLast : M_pk - 1 < M_pk,
          bk[M_pk - 1]'hLast = HSTopKey.edgeD (R + k'.val) (R + (k'.val + M₀ - 1) % M₀)) := by
      intro k' bk a b W M_pk
      have hab : a ≤ b := (hBlockChar k').1
      have hb : b < M_s := (lastIdx k').isLt
      obtain ⟨hlen_f, hL1, _, _, hf0, hfL, _⟩ := hFanBdry k'
      obtain ⟨pre, hTailEq⟩ := hLastFlat (fanBdryC k') hL1
        (fun j => HSTopKey.mid ((fanBdryC k')[j.val]'j.isLt) (R + k'.val))
        (fun n => HSTopKey.edgeD (R + k'.val) ((fanBdryV k').getD n 0))
      let wk : List (HSTopKey M₀ M_s) :=
        (List.ofFn (fun i : Fin W => (⟨a + i.val, by omega⟩ : Fin M_s))).map HSTopKey.wedge
      let lh : List (HSTopKey M₀ M_s) :=
        [HSTopKey.edgeD (R + k'.val) ((fanBdryV k').getD 0 0)]
      let lastKey : HSTopKey M₀ M_s :=
        HSTopKey.edgeD (R + k'.val) ((fanBdryV k').getD (fanBdryC k').length 0)
      have hbk_eq : bk = wk ++ lh ++ (pre ++ [lastKey]) := by
        dsimp only [bk, hsPkBdryKeys, wk, lh, lastKey]
        rw [hFilterEq a b hab hb, hTailEq]
      have hwk_len : wk.length = W := by
        dsimp only [wk]; rw [List.length_map, List.length_ofFn]
      have hMpk_eq : M_pk = W + 1 + (pre.length + 1) := by
        dsimp only [M_pk]
        rw [hbk_eq, List.length_append, List.length_append, hwk_len]
        simp [lh]
      have hWM : W < M_pk := by omega
      refine ⟨hWM, ?_, ?_, ?_⟩
      · intro i hi hiM
        have hbk_assoc : bk = wk ++ (lh ++ (pre ++ [lastKey])) := by
          rw [hbk_eq, List.append_assoc]
        have hi_wk : i < wk.length := by rw [hwk_len]; exact hi
        have hget : bk[i]'hiM = wk[i]'hi_wk := by
          simp only [hbk_assoc, List.getElem_append_left hi_wk]
        rw [hget]
        dsimp only [wk]
        rw [List.getElem_map, List.getElem_ofFn]
      · intro hW
        have hbk_assoc : bk = wk ++ (lh ++ (pre ++ [lastKey])) := by
          rw [hbk_eq, List.append_assoc]
        have hle_wk : wk.length ≤ W := by rw [hwk_len]
        have hget : bk[W]'hW = (lh ++ (pre ++ [lastKey]))[W - wk.length]'(by
            rw [List.length_append, List.length_append, hwk_len]; simp [lh]) := by
          simp only [hbk_assoc, List.getElem_append_right hle_wk]
        rw [hget]
        have hsub0 : W - wk.length = 0 := by rw [hwk_len]; omega
        simp only [hsub0, lh, List.cons_append, List.getElem_cons_zero]
        have h0_lt : 0 < (fanBdryV k').length := by omega
        rw [hGetD (fanBdryV k') 0 0 h0_lt, hf0]
      · intro hLast
        let allPre := wk ++ lh ++ pre
        have hbk_all : bk = allPre ++ [lastKey] := by
          dsimp only [allPre]
          rw [hbk_eq, ← List.append_assoc]
        have hall_len : allPre.length = M_pk - 1 := by
          dsimp only [allPre]
          rw [List.length_append, List.length_append, hwk_len]
          simp [lh]; omega
        have hle_all : allPre.length ≤ M_pk - 1 := by omega
        have hget : bk[M_pk - 1]'hLast = ([lastKey])[M_pk - 1 - allPre.length]'(by
            rw [hall_len]; simp) := by
          simp only [hbk_all, List.getElem_append_right hle_all]
        rw [hget]
        have hsub0 : M_pk - 1 - allPre.length = 0 := by omega
        simp only [hsub0, List.getElem_cons_zero, lastKey]
        have hL_lt : (fanBdryC k').length < (fanBdryV k').length := by omega
        rw [hGetD (fanBdryV k') (fanBdryC k').length 0 hL_lt, hfL]

    intro m
    let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    let k : Fin M₀ := ownerK m
    let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    obtain ⟨hm_lo, hm_hi⟩ := ((hBlockChar k).2 m).mp rfl

    have hAtLast : m.val = (lastIdx k).val →
        m = lastIdx k ∧ mp1 = firstIdx kp1 ∧ ownerK m ≠ ownerK mp1 := by
      intro hm_eq
      have hm_fin : m = lastIdx k := Fin.ext hm_eq
      by_cases hk1 : k.val + 1 < M₀
      · have hkp1_val : kp1.val = k.val + 1 := Nat.mod_eq_of_lt hk1
        have hkp1_eq : kp1 = ⟨k.val + 1, hk1⟩ := Fin.ext hkp1_val
        have hstep_k := hStep k hk1
        rw [← hkp1_eq, ← hm_eq] at hstep_k
        have hmp1_lt : m.val + 1 < M_s := by rw [hstep_k]; exact (firstIdx kp1).isLt
        have hmp1_val : mp1.val = (firstIdx kp1).val := by
          dsimp only [mp1]; rw [Nat.mod_eq_of_lt hmp1_lt, hstep_k]
        have hmp1_fin : mp1 = firstIdx kp1 := Fin.ext hmp1_val
        have hown_mp1 : ownerK mp1 = kp1 := by
          rw [hmp1_fin]
          exact ((hBlockChar kp1).2 (firstIdx kp1)).mpr ⟨le_rfl, (hBlockChar kp1).1⟩
        refine ⟨hm_fin, hmp1_fin, ?_⟩
        change k ≠ ownerK mp1
        rw [hown_mp1]
        intro hkk
        have hv := congrArg Fin.val hkk
        omega
      · have hk_val : k.val = M₀ - 1 := by have := k.isLt; omega
        have hM0_pos : 0 < M₀ := by omega
        have hk_eq : k = ⟨M₀ - 1, Nat.sub_lt hM0_pos Nat.zero_lt_one⟩ := Fin.ext hk_val
        have hlast_m := hLastM hM0_pos
        rw [← hk_eq, ← hm_eq] at hlast_m
        have hmp1_val : mp1.val = 0 := by
          dsimp only [mp1]; rw [hlast_m, Nat.mod_self]
        have hkp1_val : kp1.val = 0 := by
          dsimp only [kp1]
          have hk1_eq : k.val + 1 = M₀ := by omega
          rw [hk1_eq, Nat.mod_self]
        have hkp1_eq : kp1 = ⟨0, hM0_pos⟩ := Fin.ext hkp1_val
        have hfirst0 := hFirst0 hM0_pos
        rw [← hkp1_eq] at hfirst0
        have hmp1_fin : mp1 = firstIdx kp1 := Fin.ext (hmp1_val.trans hfirst0.symm)
        have hown_mp1 : ownerK mp1 = kp1 := by
          rw [hmp1_fin]
          exact ((hBlockChar kp1).2 (firstIdx kp1)).mpr ⟨le_rfl, (hBlockChar kp1).1⟩
        refine ⟨hm_fin, hmp1_fin, ?_⟩
        change k ≠ ownerK mp1
        rw [hown_mp1]
        intro hkk
        have hv := congrArg Fin.val hkk
        omega

    dsimp only
    split_ifs with hOwn
    · 
      have hm_lt : m.val < (lastIdx k).val := by
        rcases lt_or_eq_of_le hm_hi with hlt | heq
        · exact hlt
        · exact absurd hOwn (hAtLast heq).2.2
      have hmp1_lt_Ms : m.val + 1 < M_s := by have := (lastIdx k).isLt; omega
      have hmod_Ms : (m.val + 1) % M_s = m.val + 1 := Nat.mod_eq_of_lt hmp1_lt_Ms
      let bk := hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k
      let a := (firstIdx k).val
      let b := (lastIdx k).val
      let W := b - a + 1
      let M_pk := bk.length
      obtain ⟨hWM, hSlotWedge, _, _⟩ := hBkSlots k
      let r := m.val - a
      have hr_lt_W : r < W := by omega
      have hr1_lt_W : r + 1 < W := by omega
      have hr_lt_M : r < M_pk := Nat.lt_trans hr_lt_W hWM
      have hr1_lt_M : r + 1 < M_pk := Nat.lt_trans hr1_lt_W hWM
      obtain ⟨q, hq_in, hq1, hq3, hq4⟩ := hPkConsecInRIII k r hr_lt_M
      refine ⟨q, hq_in, hq1, ?_, ?_⟩
      · rw [hq3, hSlotWedge r hr_lt_W hr_lt_M]
        congr 1
        exact Fin.ext (by dsimp only [a, r]; omega)
      · have hmod : (r + 1) % M_pk = r + 1 := Nat.mod_eq_of_lt hr1_lt_M
        have hget1 : bk[(r + 1) % M_pk]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr_lt_M)) =
            bk[r + 1]'hr1_lt_M := by simp only [hmod]
        rw [hq4, hget1, hSlotWedge (r + 1) hr1_lt_W hr1_lt_M]
        congr 1
        apply Fin.ext
        dsimp only [a, r]
        rw [hmod_Ms]
        omega
    · 
      have hm_eq : m.val = (lastIdx k).val := by
        rcases lt_or_eq_of_le hm_hi with hlt | heq
        · have hmp1_lt_Ms : m.val + 1 < M_s := by have := (lastIdx k).isLt; omega
          have hmp1_val : mp1.val = m.val + 1 := Nat.mod_eq_of_lt hmp1_lt_Ms
          have hown_mp1 : ownerK mp1 = k :=
            ((hBlockChar k).2 mp1).mpr ⟨by omega, by omega⟩
          exact absurd hown_mp1.symm hOwn
        · exact heq
      obtain ⟨hm_fin, hmp1_fin, _⟩ := hAtLast hm_eq
      refine ⟨?_, ?_, ?_, ?_⟩
      · 
        let bk := hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k
        let a := (firstIdx k).val
        let b := (lastIdx k).val
        let W := b - a + 1
        let M_pk := bk.length
        have hab : a ≤ b := (hBlockChar k).1
        obtain ⟨hWM, hSlotWedge, hSlotHead, _⟩ := hBkSlots k
        have hWm1_lt_W : W - 1 < W := by omega
        have hWm1_lt_M : W - 1 < M_pk := Nat.lt_trans hWm1_lt_W hWM
        obtain ⟨q, hq_in, hq1, hq3, hq4⟩ := hPkConsecInRIII k (W - 1) hWm1_lt_M
        refine ⟨q, hq_in, hq1, ?_, ?_⟩
        · rw [hq3, hSlotWedge (W - 1) hWm1_lt_W hWm1_lt_M, hm_fin]
          congr 1
          exact Fin.ext (by dsimp only [a, b, W]; omega)
        · have hadd : W - 1 + 1 = W := by omega
          have hmod : (W - 1 + 1) % M_pk = W := by rw [hadd]; exact Nat.mod_eq_of_lt hWM
          have hgetW : bk[(W - 1 + 1) % M_pk]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hWm1_lt_M)) =
              bk[W]'hWM := by simp only [hmod]
          rw [hq4, hgetW, hSlotHead hWM]
      · 
        let bk1 := hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC kp1
        let a1 := (firstIdx kp1).val
        let b1 := (lastIdx kp1).val
        let W1 := b1 - a1 + 1
        let M_pk1 := bk1.length
        have hab1 : a1 ≤ b1 := (hBlockChar kp1).1
        obtain ⟨hW1M, hSlotWedge1, _, hSlotLast1⟩ := hBkSlots kp1
        have h0_lt_W1 : 0 < W1 := by omega
        have h0_lt_M1 : 0 < M_pk1 := Nat.lt_trans h0_lt_W1 hW1M
        have hLast_lt_M1 : M_pk1 - 1 < M_pk1 := by omega
        obtain ⟨q, hq_in, hq1, hq3, hq4⟩ := hPkConsecInRIII kp1 (M_pk1 - 1) hLast_lt_M1
        have hPrevMod : (kp1.val + M₀ - 1) % M₀ = k.val := by
          by_cases hk1 : k.val + 1 < M₀
          · have hkp1_v : kp1.val = k.val + 1 := Nat.mod_eq_of_lt hk1
            have hsum : kp1.val + M₀ - 1 = k.val + M₀ := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          · have hk1_eq : k.val + 1 = M₀ := by have := k.isLt; omega
            have hkp1_v : kp1.val = 0 := by dsimp only [kp1]; rw [hk1_eq, Nat.mod_self]
            have hsum : kp1.val + M₀ - 1 = M₀ - 1 := by omega
            rw [hsum, Nat.mod_eq_of_lt (by omega)]
            omega
        refine ⟨q, hq_in, hq1, ?_, ?_⟩
        · rw [hq3, hSlotLast1 hLast_lt_M1, hPrevMod]
        · have hadd : M_pk1 - 1 + 1 = M_pk1 := by omega
          have hmod : (M_pk1 - 1 + 1) % M_pk1 = 0 := by rw [hadd, Nat.mod_self]
          have hget0 : bk1[(M_pk1 - 1 + 1) % M_pk1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hLast_lt_M1)) =
              bk1[0]'h0_lt_M1 := by simp only [hmod]
          rw [hq4, hget0, hSlotWedge1 0 h0_lt_W1 h0_lt_M1]
          have hmp1_v : (m.val + 1) % M_s = (firstIdx kp1).val := congrArg Fin.val hmp1_fin
          congr 1
          apply Fin.ext
          dsimp only
          omega
      · 
        obtain ⟨c, hc, _⟩ := (hBdryBase0 k).1
        have ht : (c, R + k.val, R + kp1.val) ∈ idxTris := hc
        have hFwd : hsIsFwdBdryPair R M₀ (R + k.val) (R + kp1.val) = true := by
          dsimp only [hsIsFwdBdryPair, kp1]
          rw [decide_eq_true_iff]
          have hk_lt := k.isLt
          have hkp1_lt : (k.val + 1) % M₀ < M₀ := Nat.mod_lt _ (by omega)
          have hsub1 : R + k.val - R = k.val := by omega
          have hsub2 : R + (k.val + 1) % M₀ - R = (k.val + 1) % M₀ := by omega
          exact ⟨by omega, by omega, by omega, by omega, by rw [hsub1, hsub2]⟩
        have hUseFalse : hsUseDvuCenter R M₀ (R + k.val) (R + kp1.val) = false := by
          simp [hsUseDvuCenter, hFwd]
        refine ⟨(c, R + k.val, R + kp1.val, HSTopKey.edgeD (R + k.val) (R + kp1.val)), ?_,
          rfl, rfl, rfl⟩
        dsimp only [rI, hsRawTetsI]
        refine List.mem_map.mpr ⟨(c, R + k.val, R + kp1.val), ht, ?_⟩
        simp [hUseFalse]
      · 
        obtain ⟨c, hc, _⟩ := (hBdryBase0 k).1
        have ht : (c, R + k.val, R + kp1.val) ∈ idxTris := hc
        have hFwd : hsIsFwdBdryPair R M₀ (R + k.val) (R + kp1.val) = true := by
          dsimp only [hsIsFwdBdryPair, kp1]
          rw [decide_eq_true_iff]
          have hk_lt := k.isLt
          have hkp1_lt : (k.val + 1) % M₀ < M₀ := Nat.mod_lt _ (by omega)
          have hsub1 : R + k.val - R = k.val := by omega
          have hsub2 : R + (k.val + 1) % M₀ - R = (k.val + 1) % M₀ := by omega
          exact ⟨by omega, by omega, by omega, by omega, by rw [hsub1, hsub2]⟩
        have hUseFalse : hsUseDvuCenter R M₀ (R + k.val) (R + kp1.val) = false := by
          simp [hsUseDvuCenter, hFwd]
        refine ⟨(c, R + kp1.val, HSTopKey.edgeD (R + kp1.val) (R + k.val),
                  HSTopKey.edgeD (R + k.val) (R + kp1.val)), ?_, rfl, rfl, rfl⟩
        dsimp only [rII, hsRawTetsII]
        refine List.mem_flatMap.mpr ⟨(c, R + k.val, R + kp1.val), ht, ?_⟩
        simp [hUseFalse]


theorem hs_bdry_and_pocket_key_chains : ∀ (R M₀ M_s : ℕ) (idxTris : List (ℕ × ℕ × ℕ))
      (ownerK : Fin M_s → Fin M₀) (firstIdx lastIdx : Fin M₀ → Fin M_s)
      (fanBdryV fanBdryC : Fin M₀ → List ℕ) (R_pk : Fin M₀ → ℕ),
      3 ≤ M₀ →
      M₀ ≤ M_s →
      (∀ t ∈ idxTris, t.2.1 ≠ t.2.2) →
      (∀ k : Fin M₀,
        let fanV := fanBdryV k
        let fanC := fanBdryC k
        ∃ hlen : fanV.length = fanC.length + 1,
          1 ≤ fanC.length ∧ fanV.Nodup ∧ fanC.Nodup ∧
          fanV[0]'(Nat.lt_of_lt_of_eq (Nat.zero_lt_succ _) hlen.symm) =
            R + (k.val + 1) % M₀ ∧
          fanV[fanC.length]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hlen.symm) =
            R + (k.val + M₀ - 1) % M₀ ∧
          ∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = R + k.val ∨ b = R + k.val)) ↔
            ∃ j : Fin fanC.length,
              let x := fanV[j.val]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j.isLt) hlen.symm)
              let y := fanV[j.val + 1]'(Nat.lt_of_lt_of_eq (Nat.succ_lt_succ j.isLt) hlen.symm)
              let cj := fanC[j.val]'j.isLt
              (c = cj ∧ a = R + k.val ∧ b = x) ∨ (c = cj ∧ a = y ∧ b = R + k.val)) →
      (∀ k : Fin M₀,
        (firstIdx k).val ≤ (lastIdx k).val ∧
        (∀ m : Fin M_s, ownerK m = k ↔ (firstIdx k).val ≤ m.val ∧ m.val ≤ (lastIdx k).val)) →
      (∀ m : Fin M_s,
        let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
        let k := ownerK m
        (ownerK m = ownerK mp1 → m.val < (lastIdx k).val ∧ mp1.val = m.val + 1) ∧
        (ownerK m ≠ ownerK mp1 →
          m = lastIdx k ∧
          mp1 = firstIdx ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩)) →
      (let bdry1 := hsBdryKeys1 R M₀ M_s ownerK
       let bdryPairs := hsRawBdryPairs R M₀ M_s ownerK
       let rawBdryEdges1 := (List.finRange bdry1.length).map (fun r =>
         (bdry1[r.val]'r.isLt,
          bdry1[(r.val + 1) % bdry1.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))))
       let rawBdryPairEdges := (List.finRange bdryPairs.length).map (fun r =>
         (bdryPairs[r.val]'r.isLt,
          bdryPairs[(r.val + 1) % bdryPairs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))))
       bdry1.Nodup ∧
       3 ≤ bdry1.length ∧
       bdryPairs.Nodup ∧
       3 ≤ bdryPairs.length ∧
       (∀ p ∈ bdryPairs, (∃ k : Fin M₀, p.1 = R + k.val) ∧ p.2 ∈ bdry1) ∧
       (∀ e : HSTopKey M₀ M_s × HSTopKey M₀ M_s,
         e ∈ rawBdryEdges1 ↔ hsIsLidBdryEdge R M₀ M_s ownerK firstIdx lastIdx e) ∧
       (∀ e : (ℕ × HSTopKey M₀ M_s) × (ℕ × HSTopKey M₀ M_s),
         e ∈ rawBdryPairEdges ↔
           (∃ k : Fin M₀,
             let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
             e = ((R + k.val, HSTopKey.edgeD (R + k.val) (R + kp1.val)),
                  (R + kp1.val, HSTopKey.edgeD (R + k.val) (R + kp1.val)))) ∨
           (∃ g : ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s,
             hsIsSliceBdry011 R M₀ M_s ownerK firstIdx lastIdx g ∧
             e = ((g.1, g.2.1), (g.1, g.2.2)))) ∧
       hsPkKeySpec R M₀ M_s idxTris ownerK firstIdx lastIdx fanBdryV fanBdryC R_pk) :=
by
  intro R M₀ M_s idxTris ownerK firstIdx lastIdx fanBdryV fanBdryC R_pk
    hM0 hMs hBaseNe hFanBdry hBlockChar hBlockTrans
    bdry1 bdryPairs rawBdryEdges1 rawBdryPairEdges

  
  have hAdjLen : ∀ {α : Type} (L : List α) (nxt : α), (hsAdjPairs L nxt).length = L.length := by
    intro α L
    induction L with
    | nil => intro _; rfl
    | cons x tl ih =>
      intro nxt
      cases tl with
      | nil => rfl
      | cons y tl' =>
        simp only [hsAdjPairs, List.length_cons]
        rw [ih nxt]
        rfl

  have hAdjGet : ∀ {α : Type} (L : List α) (nxt : α) (i : ℕ) (hi : i < L.length),
      (hsAdjPairs L nxt)[i]'(by rw [hAdjLen]; exact hi) =
        if hnext : i + 1 < L.length then (L[i]'hi, L[i + 1]'hnext)
        else (L[i]'hi, nxt) := by
    intro α L
    induction L with
    | nil =>
      intro _ i hi
      exact False.elim (Nat.not_lt_zero i hi)
    | cons x tl ih =>
      intro nxt i hi
      cases tl with
      | nil =>
        cases i with
        | zero => simp [hsAdjPairs]
        | succ i' => simp only [List.length_singleton] at hi; omega
      | cons y tl' =>
        cases i with
        | zero => simp [hsAdjPairs]
        | succ i' =>
          have hi' : i' < (y :: tl').length := Nat.lt_of_succ_lt_succ hi
          change (hsAdjPairs (y :: tl') nxt)[i']'(by rw [hAdjLen]; exact hi') = _
          rw [ih nxt i' hi']
          by_cases h' : i' + 1 < (y :: tl').length
          · have h'' : i' + 1 + 1 < (x :: y :: tl').length := Nat.succ_lt_succ h'
            rw [dif_pos h', dif_pos h'']
            rfl
          · have h'' : ¬ (i' + 1 + 1 < (x :: y :: tl').length) :=
              fun hc => h' (Nat.lt_of_succ_lt_succ hc)
            rw [dif_neg h', dif_neg h'']
            rfl

  have hAdjCycFinRange : ∀ {α : Type} (L : List α) (h₀ : α) (tl : List α),
      L = h₀ :: tl →
      (List.finRange L.length).map (fun r =>
        (L[r.val]'r.isLt,
         L[(r.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) =
        hsAdjPairs L h₀ := by
    intro α L h₀ tl hL
    refine List.ext_getElem (by simp [hAdjLen]) ?_
    intro i hi₁ hi₂
    have hi : i < L.length := by simpa using hi₁
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
    change (L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) =
      (hsAdjPairs L h₀)[i]'(by rw [hAdjLen]; exact hi)
    rw [hAdjGet L h₀ i hi]
    by_cases hnext : i + 1 < L.length
    · rw [dif_pos hnext]
      congr 1
      have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hnext
      simp [hmod]
    · rw [dif_neg hnext]
      congr 1
      have heq : i + 1 = L.length := by omega
      have hmod : (i + 1) % L.length = 0 := by rw [heq, Nat.mod_self]
      simp only [hmod]
      subst hL
      rfl

  have hAdjAppendCons : ∀ {α : Type} (l₁ : List α) (h₂ : α) (t₂ : List α) (nxt : α),
      l₁ ≠ [] →
      hsAdjPairs (l₁ ++ h₂ :: t₂) nxt = hsAdjPairs l₁ h₂ ++ hsAdjPairs (h₂ :: t₂) nxt := by
    intro α l₁
    induction l₁ with
    | nil =>
      intro _ _ _ hne
      exact False.elim (hne rfl)
    | cons x tl ih =>
      intro h₂ t₂ nxt _
      cases tl with
      | nil => rfl
      | cons y tl' =>
        change (x, y) :: hsAdjPairs ((y :: tl') ++ h₂ :: t₂) nxt =
          (x, y) :: (hsAdjPairs (y :: tl') h₂ ++ hsAdjPairs (h₂ :: t₂) nxt)
        rw [ih h₂ t₂ nxt (List.cons_ne_nil y tl')]

  have hRangeFlatMapCons : ∀ {α : Type} (n : ℕ) (hd : ℕ → α) (tl : ℕ → List α),
      ∃ rest, (List.range (n + 1)).flatMap (fun i => hd i :: tl i) = hd 0 :: rest := by
    intro α n hd tl
    induction n with
    | zero => exact ⟨tl 0, by simp⟩
    | succ n ih =>
      obtain ⟨rest, hrest⟩ := ih
      refine ⟨rest ++ (hd (n + 1) :: tl (n + 1)), ?_⟩
      rw [List.range_succ, List.flatMap_append, hrest, List.flatMap_singleton, List.cons_append]

  have hAdjRangeFlatMap : ∀ {α : Type} (n : ℕ) (hd : ℕ → α) (tl : ℕ → List α) (nxt : α),
      hsAdjPairs ((List.range (n + 1)).flatMap (fun i => hd i :: tl i)) nxt =
        (List.range (n + 1)).flatMap (fun i =>
          hsAdjPairs (hd i :: tl i) (if i < n then hd (i + 1) else nxt)) := by
    intro α n hd tl
    induction n with
    | zero =>
      intro nxt
      simp [hsAdjPairs]
    | succ n ih =>
      intro nxt
      obtain ⟨rest, hrest⟩ := hRangeFlatMapCons n hd tl
      have hne : (List.range (n + 1)).flatMap (fun i => hd i :: tl i) ≠ [] := by
        rw [hrest]
        exact List.cons_ne_nil _ _
      rw [show n + 1 + 1 = (n + 1) + 1 from rfl, List.range_succ, List.flatMap_append,
        List.flatMap_singleton, hAdjAppendCons _ (hd (n + 1)) (tl (n + 1)) nxt hne,
        ih (hd (n + 1)), List.flatMap_append, List.flatMap_singleton]
      congr 1
      · refine List.flatMap_congr (fun i hi => ?_)
        have hi_lt : i < n + 1 := List.mem_range.mp hi
        rw [if_pos hi_lt]
        by_cases hi_n : i < n
        · rw [if_pos hi_n]
        · have hi_eq : i = n := by omega
          rw [if_neg hi_n, hi_eq]
      · rw [if_neg (Nat.lt_irrefl _)]

  have hFinRangeEqMap : ∀ (N : ℕ) (hN : 0 < N),
      List.finRange N = (List.range N).map (fun i => if hi : i < N then ⟨i, hi⟩ else ⟨0, hN⟩) := by
    intro N hN
    refine List.ext_getElem (by simp) ?_
    intro i hi₁ hi₂
    have hi : i < N := by simpa using hi₁
    apply Fin.ext
    simp [hi]

  have hAdjFinRangeFlatMap : ∀ {α : Type} (N : ℕ) (hN : 0 < N)
      (hd : Fin N → α) (tl : Fin N → List α),
      (∃ rest, (List.finRange N).flatMap (fun m => hd m :: tl m) = hd ⟨0, hN⟩ :: rest) ∧
      hsAdjPairs ((List.finRange N).flatMap (fun m => hd m :: tl m)) (hd ⟨0, hN⟩) =
        (List.finRange N).flatMap (fun m =>
          hsAdjPairs (hd m :: tl m)
            (hd ⟨(m.val + 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩)) := by
    intro α N hN hd tl
    let ofNatFin : ℕ → Fin N := fun i => if hi : i < N then ⟨i, hi⟩ else ⟨0, hN⟩
    have hfr : List.finRange N = (List.range N).map ofNatFin := hFinRangeEqMap N hN
    have h0 : ofNatFin 0 = ⟨0, hN⟩ := by apply Fin.ext; simp [ofNatFin, hN]
    have hRangeEq : List.range N = List.range ((N - 1) + 1) := congrArg List.range (by omega)
    constructor
    · obtain ⟨rest, hrest⟩ :=
        hRangeFlatMapCons (N - 1) (fun i => hd (ofNatFin i)) (fun i => tl (ofNatFin i))
      refine ⟨rest, ?_⟩
      rw [hfr, List.flatMap_map, hRangeEq, hrest, h0]
    · rw [hfr, List.flatMap_map, List.flatMap_map, hRangeEq, ← h0,
        hAdjRangeFlatMap (N - 1) (fun i => hd (ofNatFin i)) (fun i => tl (ofNatFin i))]
      refine List.flatMap_congr (fun i hi => ?_)
      have hi_lt : i < N := by
        have := List.mem_range.mp hi
        omega
      have hofi : (ofNatFin i).val = i := by simp [ofNatFin, hi_lt]
      congr 1
      by_cases hi_n : i < N - 1
      · rw [if_pos hi_n]
        congr 1
        apply Fin.ext
        have hi1 : i + 1 < N := by omega
        simp [ofNatFin, hi1, hofi, Nat.mod_eq_of_lt hi1]
      · rw [if_neg hi_n]
        congr 1
        apply Fin.ext
        have hi_eq : i + 1 = N := by omega
        simp [ofNatFin, hN, hofi, hi_eq, Nat.mod_self]

  have hFlatMapLenGe : ∀ {α β : Type} (l : List α) (f : α → List β),
      (∀ x ∈ l, 1 ≤ (f x).length) → l.length ≤ (l.flatMap f).length := by
    intro α β l f
    induction l with
    | nil => intro _; exact le_rfl
    | cons a tl ih =>
      intro hge
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have ha : 1 ≤ (f a).length := hge a (by simp)
      have htl : tl.length ≤ (tl.flatMap f).length :=
        ih (fun x hx => hge x (List.mem_cons_of_mem a hx))
      omega

  
  have hM0_pos : 0 < M₀ := by omega
  have hMs_pos : 0 < M_s := by omega
  let kp1Of : Fin M₀ → Fin M₀ := fun k => ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  let mp1Of : Fin M_s → Fin M_s := fun m => ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩

  have hKp1Ne : ∀ k : Fin M₀, (kp1Of k).val ≠ k.val := by
    intro k
    dsimp only [kp1Of]
    by_cases h1 : k.val + 1 < M₀
    · rw [Nat.mod_eq_of_lt h1]
      omega
    · have hk_lt : k.val < M₀ := k.isLt
      have heq : k.val + 1 = M₀ := by omega
      rw [heq, Nat.mod_self]
      omega

  have hNo2Cycle : ∀ k₁ k₂ : Fin M₀,
      (kp1Of k₁).val = k₂.val → (kp1Of k₂).val = k₁.val → False := by
    intro k₁ k₂ h12 h21
    dsimp only [kp1Of] at h12 h21
    have hk1_lt : k₁.val < M₀ := k₁.isLt
    have hk2_lt : k₂.val < M₀ := k₂.isLt
    by_cases h1 : k₁.val + 1 < M₀
    · rw [Nat.mod_eq_of_lt h1] at h12
      by_cases h2 : k₂.val + 1 < M₀
      · rw [Nat.mod_eq_of_lt h2] at h21
        omega
      · have heq2 : k₂.val + 1 = M₀ := by omega
        rw [heq2, Nat.mod_self] at h21
        omega
    · have heq1 : k₁.val + 1 = M₀ := by omega
      rw [heq1, Nat.mod_self] at h12
      have h2 : k₂.val + 1 < M₀ := by omega
      rw [Nat.mod_eq_of_lt h2] at h21
      omega

  have hEdgeDPairDisj : ∀ (k₁ k₂ : Fin M₀), k₁ ≠ k₂ →
      ∀ x : HSTopKey M₀ M_s,
        x ∈ [HSTopKey.edgeD (R + k₁.val) (R + (kp1Of k₁).val),
             HSTopKey.edgeD (R + (kp1Of k₁).val) (R + k₁.val)] →
        x ∉ [HSTopKey.edgeD (R + k₂.val) (R + (kp1Of k₂).val),
             HSTopKey.edgeD (R + (kp1Of k₂).val) (R + k₂.val)] := by
    intro k₁ k₂ hkne x hx₁ hx₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
      simp only [HSTopKey.edgeD.injEq] at h
    · exact hkne (Fin.ext (by omega))
    · exact hNo2Cycle k₁ k₂ (by omega) (by omega)
    · exact hNo2Cycle k₁ k₂ (by omega) (by omega)
    · exact hkne (Fin.ext (by omega))

  have hOwnFirst : ∀ k : Fin M₀, ownerK (firstIdx k) = k :=
    fun k => ((hBlockChar k).2 (firstIdx k)).mpr ⟨le_rfl, (hBlockChar k).1⟩

  have hOwnLast : ∀ k : Fin M₀, ownerK (lastIdx k) = k :=
    fun k => ((hBlockChar k).2 (lastIdx k)).mpr ⟨(hBlockChar k).1, le_rfl⟩

  have hLastTrans : ∀ k : Fin M₀, ownerK (lastIdx k) ≠ ownerK (mp1Of (lastIdx k)) := by
    intro k hEq
    have hlt := ((hBlockTrans (lastIdx k)).1 hEq).1
    have hlast_eq : lastIdx (ownerK (lastIdx k)) = lastIdx k := congrArg lastIdx (hOwnLast k)
    rw [hlast_eq] at hlt
    exact Nat.lt_irrefl _ hlt

  have hLastMp1 : ∀ k : Fin M₀, mp1Of (lastIdx k) = firstIdx (kp1Of k) := by
    intro k
    have hmp := ((hBlockTrans (lastIdx k)).2 (hLastTrans k)).2
    have hkp1_eq : kp1Of (ownerK (lastIdx k)) = kp1Of k := by
      apply Fin.ext
      simp [kp1Of, congrArg Fin.val (hOwnLast k)]
    exact hmp.trans (congrArg firstIdx hkp1_eq)

  
  let tl₁ : Fin M_s → List (HSTopKey M₀ M_s) := fun m =>
    if ownerK m = ownerK (mp1Of m) then []
    else
      let k := ownerK m
      let kp1 := kp1Of k
      [HSTopKey.edgeD (R + k.val) (R + kp1.val),
       HSTopKey.edgeD (R + kp1.val) (R + k.val)]
  let B₁ : Fin M_s → List (HSTopKey M₀ M_s) := fun m => HSTopKey.wedge m :: tl₁ m

  have hBdry1Eq : bdry1 = (List.finRange M_s).flatMap B₁ := by
    dsimp only [bdry1, hsBdryKeys1, B₁, tl₁, mp1Of, kp1Of]
    refine List.flatMap_congr (fun m _ => ?_)
    split_ifs <;> rfl

  let hd₂ : Fin M_s → ℕ × HSTopKey M₀ M_s := fun m => (R + (ownerK m).val, HSTopKey.wedge m)
  let tl₂ : Fin M_s → List (ℕ × HSTopKey M₀ M_s) := fun m =>
    if ownerK m = ownerK (mp1Of m) then []
    else
      let k := ownerK m
      let kp1 := kp1Of k
      [(R + k.val, HSTopKey.edgeD (R + k.val) (R + kp1.val)),
       (R + kp1.val, HSTopKey.edgeD (R + k.val) (R + kp1.val)),
       (R + kp1.val, HSTopKey.edgeD (R + kp1.val) (R + k.val))]
  let B₂ : Fin M_s → List (ℕ × HSTopKey M₀ M_s) := fun m => hd₂ m :: tl₂ m

  have hBdryPairsEq : bdryPairs = (List.finRange M_s).flatMap B₂ := by
    dsimp only [bdryPairs, hsRawBdryPairs, B₂, hd₂, tl₂, mp1Of, kp1Of]
    refine List.flatMap_congr (fun m _ => ?_)
    split_ifs <;> rfl

  have hB2Proj : ∀ (m : Fin M_s) (p : ℕ × HSTopKey M₀ M_s),
      p ∈ B₂ m → (∃ k : Fin M₀, p.1 = R + k.val) ∧ p.2 ∈ B₁ m := by
    intro m p hp
    dsimp only [B₂, hd₂, tl₂, B₁, tl₁] at hp ⊢
    by_cases hEq : ownerK m = ownerK (mp1Of m)
    · rw [if_pos hEq] at hp ⊢
      simp only [List.mem_singleton] at hp ⊢
      subst hp
      exact ⟨⟨ownerK m, rfl⟩, rfl⟩
    · rw [if_neg hEq] at hp ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨⟨ownerK m, rfl⟩, Or.inl rfl⟩
      · exact ⟨⟨ownerK m, rfl⟩, Or.inr (Or.inl rfl)⟩
      · exact ⟨⟨kp1Of (ownerK m), rfl⟩, Or.inr (Or.inl rfl)⟩
      · exact ⟨⟨kp1Of (ownerK m), rfl⟩, Or.inr (Or.inr rfl)⟩

  have hBdryPairsMem : ∀ p ∈ bdryPairs, (∃ k : Fin M₀, p.1 = R + k.val) ∧ p.2 ∈ bdry1 := by
    intro p hp
    rw [hBdryPairsEq] at hp
    rcases List.mem_flatMap.mp hp with ⟨m, _, hpm⟩
    obtain ⟨hk, hp2⟩ := hB2Proj m p hpm
    refine ⟨hk, ?_⟩
    rw [hBdry1Eq]
    exact List.mem_flatMap.mpr ⟨m, List.mem_finRange m, hp2⟩

  have hBdry1Ge3 : 3 ≤ bdry1.length := by
    rw [hBdry1Eq]
    have hge : (List.finRange M_s).length ≤ ((List.finRange M_s).flatMap B₁).length :=
      hFlatMapLenGe _ _ (fun m _ => by simp [B₁])
    rw [List.length_finRange] at hge
    omega

  have hBdryPairsGe3 : 3 ≤ bdryPairs.length := by
    rw [hBdryPairsEq]
    have hge : (List.finRange M_s).length ≤ ((List.finRange M_s).flatMap B₂).length :=
      hFlatMapLenGe _ _ (fun m _ => by simp [B₂])
    rw [List.length_finRange] at hge
    omega

  have hB1Disj : ∀ ⦃m₁ m₂ : Fin M_s⦄, m₁ ≠ m₂ → List.Disjoint (B₁ m₁) (B₁ m₂) := by
    intro m₁ m₂ hm_ne
    refine List.disjoint_left.mpr (fun x hx₁ hx₂ => ?_)
    have htl_not_wedge : ∀ (m : Fin M_s) (w : Fin M_s), HSTopKey.wedge w ∉ tl₁ m := by
      intro m w hw
      dsimp only [tl₁] at hw
      split_ifs at hw
      · exact List.not_mem_nil hw
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with h | h <;> nomatch h
    dsimp only [B₁] at hx₁ hx₂
    simp only [List.mem_cons] at hx₁ hx₂
    rcases hx₁ with rfl | htl₁
    · rcases hx₂ with h | htl₂
      · exact hm_ne (HSTopKey.wedge.inj h)
      · exact htl_not_wedge m₂ m₁ htl₂
    · rcases hx₂ with rfl | htl₂
      · exact htl_not_wedge m₁ m₂ htl₁
      · dsimp only [tl₁] at htl₁ htl₂
        by_cases hEq₁ : ownerK m₁ = ownerK (mp1Of m₁)
        · rw [if_pos hEq₁] at htl₁; exact List.not_mem_nil htl₁
        · rw [if_neg hEq₁] at htl₁
          by_cases hEq₂ : ownerK m₂ = ownerK (mp1Of m₂)
          · rw [if_pos hEq₂] at htl₂; exact List.not_mem_nil htl₂
          · rw [if_neg hEq₂] at htl₂
            have hm1_last : m₁ = lastIdx (ownerK m₁) := ((hBlockTrans m₁).2 hEq₁).1
            have hm2_last : m₂ = lastIdx (ownerK m₂) := ((hBlockTrans m₂).2 hEq₂).1
            have hk_ne : ownerK m₁ ≠ ownerK m₂ := by
              intro hkeq
              apply hm_ne
              rw [hm1_last, hm2_last, hkeq]
            exact hEdgeDPairDisj (ownerK m₁) (ownerK m₂) hk_ne x htl₁ htl₂

  have hBdry1Nodup : bdry1.Nodup := by
    rw [hBdry1Eq, List.nodup_flatMap]
    refine ⟨?_, (List.nodup_finRange M_s).imp (fun hm_ne => hB1Disj hm_ne)⟩
    intro m _
    dsimp only [B₁, tl₁]
    by_cases hEq : ownerK m = ownerK (mp1Of m)
    · rw [if_pos hEq]; exact List.nodup_singleton _
    · rw [if_neg hEq]
      have hne_k : (ownerK m).val ≠ (kp1Of (ownerK m)).val := (hKp1Ne (ownerK m)).symm
      simp [List.nodup_cons, hne_k]

  have hBdryPairsNodup : bdryPairs.Nodup := by
    rw [hBdryPairsEq, List.nodup_flatMap]
    refine ⟨?_, (List.nodup_finRange M_s).imp (fun {m₁ m₂} hm_ne =>
      List.disjoint_left.mpr (fun p hp₁ hp₂ =>
        List.disjoint_left.mp (hB1Disj hm_ne) (hB2Proj m₁ p hp₁).2 (hB2Proj m₂ p hp₂).2))⟩
    intro m _
    dsimp only [B₂, hd₂, tl₂]
    by_cases hEq : ownerK m = ownerK (mp1Of m)
    · rw [if_pos hEq]; exact List.nodup_singleton _
    · rw [if_neg hEq]
      have hne_k : (ownerK m).val ≠ (kp1Of (ownerK m)).val := (hKp1Ne (ownerK m)).symm
      simp [List.nodup_cons, hne_k]

  
  have hBdryEdges1Unroll :
      rawBdryEdges1 = (List.finRange M_s).flatMap (fun m =>
        hsAdjPairs (B₁ m) (HSTopKey.wedge (mp1Of m))) := by
    obtain ⟨⟨rest₁, hcons₁⟩, hunroll₁⟩ :=
      hAdjFinRangeFlatMap M_s hMs_pos HSTopKey.wedge tl₁
    have hcons₁' : bdry1 = HSTopKey.wedge ⟨0, hMs_pos⟩ :: rest₁ := hBdry1Eq.trans hcons₁
    dsimp only [rawBdryEdges1]
    rw [hAdjCycFinRange bdry1 (HSTopKey.wedge ⟨0, hMs_pos⟩) rest₁ hcons₁', hBdry1Eq]
    exact hunroll₁

  have hBdryEdges1Iff : ∀ e : HSTopKey M₀ M_s × HSTopKey M₀ M_s,
      e ∈ rawBdryEdges1 ↔ hsIsLidBdryEdge R M₀ M_s ownerK firstIdx lastIdx e := by
    intro e
    rw [hBdryEdges1Unroll]
    constructor
    · intro he
      rcases List.mem_flatMap.mp he with ⟨m, _, hem⟩
      dsimp only [B₁, tl₁] at hem
      by_cases hEq : ownerK m = ownerK (mp1Of m)
      · rw [if_pos hEq] at hem
        simp only [hsAdjPairs, List.mem_singleton] at hem
        exact Or.inl ⟨m, hEq, hem⟩
      · rw [if_neg hEq] at hem
        simp only [hsAdjPairs, List.mem_cons, List.not_mem_nil, or_false] at hem
        obtain ⟨hm_last, hmp1_first⟩ := (hBlockTrans m).2 hEq
        right
        refine ⟨ownerK m, ?_⟩
        rcases hem with rfl | rfl | rfl
        · left; rw [← hm_last]
        · right; left; rfl
        · right; right; rw [← hmp1_first]
    · rintro (⟨m, hEq, rfl⟩ | ⟨k, hk⟩)
      · refine List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩
        dsimp only [B₁, tl₁]
        rw [if_pos hEq]
        simp [hsAdjPairs, mp1Of]
      · let m := lastIdx k
        refine List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩
        dsimp only [B₁, tl₁]
        rw [if_neg (hLastTrans k)]
        simp only [hsAdjPairs, List.mem_cons, List.not_mem_nil, or_false]
        have hok_val : (ownerK m).val = k.val := congrArg Fin.val (hOwnLast k)
        have hkp_val : (kp1Of (ownerK m)).val = (kp1Of k).val := by
          simp [kp1Of, hok_val]
        have hmp_eq : mp1Of m = firstIdx (kp1Of k) := hLastMp1 k
        rcases hk with rfl | rfl | rfl
        · left; simp [m, kp1Of, hok_val, hkp_val]
        · right; left; simp [kp1Of, hok_val, hkp_val]
        · right; right; rw [hmp_eq]; simp [kp1Of, hok_val, hkp_val]

  have hBdryPairEdgesUnroll :
      rawBdryPairEdges = (List.finRange M_s).flatMap (fun m =>
        hsAdjPairs (B₂ m) (hd₂ (mp1Of m))) := by
    obtain ⟨⟨rest₂, hcons₂⟩, hunroll₂⟩ :=
      hAdjFinRangeFlatMap M_s hMs_pos hd₂ tl₂
    have hcons₂' : bdryPairs = hd₂ ⟨0, hMs_pos⟩ :: rest₂ := hBdryPairsEq.trans hcons₂
    dsimp only [rawBdryPairEdges]
    rw [hAdjCycFinRange bdryPairs (hd₂ ⟨0, hMs_pos⟩) rest₂ hcons₂', hBdryPairsEq]
    exact hunroll₂

  have hBdryPairEdgesIff : ∀ e : (ℕ × HSTopKey M₀ M_s) × (ℕ × HSTopKey M₀ M_s),
      e ∈ rawBdryPairEdges ↔
        (∃ k : Fin M₀,
          let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
          e = ((R + k.val, HSTopKey.edgeD (R + k.val) (R + kp1.val)),
               (R + kp1.val, HSTopKey.edgeD (R + k.val) (R + kp1.val)))) ∨
        (∃ g : ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s,
          hsIsSliceBdry011 R M₀ M_s ownerK firstIdx lastIdx g ∧
          e = ((g.1, g.2.1), (g.1, g.2.2))) := by
    intro e
    rw [hBdryPairEdgesUnroll]
    constructor
    · intro he
      rcases List.mem_flatMap.mp he with ⟨m, _, hem⟩
      dsimp only [B₂, hd₂, tl₂] at hem
      by_cases hEq : ownerK m = ownerK (mp1Of m)
      · rw [if_pos hEq] at hem
        simp only [hsAdjPairs, List.mem_singleton] at hem
        have hok_eq : (ownerK (mp1Of m)).val = (ownerK m).val := congrArg Fin.val hEq.symm
        rw [hok_eq] at hem
        exact Or.inr ⟨(R + (ownerK m).val, HSTopKey.wedge m, HSTopKey.wedge (mp1Of m)),
          Or.inl ⟨m, hEq, rfl⟩, hem⟩
      · rw [if_neg hEq] at hem
        simp only [hsAdjPairs, List.mem_cons, List.not_mem_nil, or_false] at hem
        obtain ⟨hm_last, hmp1_first⟩ := (hBlockTrans m).2 hEq
        change mp1Of m = firstIdx (kp1Of (ownerK m)) at hmp1_first
        have hok_mp1 : (ownerK (mp1Of m)).val = (kp1Of (ownerK m)).val := by
          have h1 : ownerK (mp1Of m) = kp1Of (ownerK m) := by
            rw [hmp1_first]
            exact hOwnFirst (kp1Of (ownerK m))
          exact congrArg Fin.val h1
        rcases hem with rfl | rfl | rfl | rfl
        · right
          refine ⟨(R + (ownerK m).val, HSTopKey.wedge (lastIdx (ownerK m)),
            HSTopKey.edgeD (R + (ownerK m).val) (R + (kp1Of (ownerK m)).val)),
            Or.inr ⟨ownerK m, Or.inl rfl⟩, ?_⟩
          simp [← hm_last]
        · exact Or.inl ⟨ownerK m, rfl⟩
        · exact Or.inr ⟨(R + (kp1Of (ownerK m)).val,
            HSTopKey.edgeD (R + (ownerK m).val) (R + (kp1Of (ownerK m)).val),
            HSTopKey.edgeD (R + (kp1Of (ownerK m)).val) (R + (ownerK m).val)),
            Or.inr ⟨ownerK m, Or.inr (Or.inl rfl)⟩, rfl⟩
        · right
          refine ⟨(R + (kp1Of (ownerK m)).val,
            HSTopKey.edgeD (R + (kp1Of (ownerK m)).val) (R + (ownerK m).val),
            HSTopKey.wedge (firstIdx (kp1Of (ownerK m)))),
            Or.inr ⟨ownerK m, Or.inr (Or.inr rfl)⟩, ?_⟩
          rw [hok_mp1, hmp1_first]
    · rintro (⟨k, rfl⟩ | ⟨g, hg, rfl⟩)
      · let m := lastIdx k
        refine List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩
        dsimp only [B₂, hd₂, tl₂]
        rw [if_neg (hLastTrans k)]
        simp only [hsAdjPairs, List.mem_cons, List.not_mem_nil, or_false]
        have hok_val : (ownerK m).val = k.val := congrArg Fin.val (hOwnLast k)
        have hkp_val : (kp1Of (ownerK m)).val = (kp1Of k).val := by simp [kp1Of, hok_val]
        right; left
        simp [kp1Of, hok_val, hkp_val]
      · rcases hg with ⟨m, hEq, rfl⟩ | ⟨k, hgk⟩
        · refine List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩
          dsimp only [B₂, hd₂, tl₂]
          rw [if_pos hEq]
          have hok_eq : (ownerK (mp1Of m)).val = (ownerK m).val := congrArg Fin.val hEq.symm
          simp [hsAdjPairs, mp1Of, hok_eq]
        · let m := lastIdx k
          refine List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩
          dsimp only [B₂, hd₂, tl₂]
          rw [if_neg (hLastTrans k)]
          simp only [hsAdjPairs, List.mem_cons, List.not_mem_nil, or_false]
          have hok_val : (ownerK m).val = k.val := congrArg Fin.val (hOwnLast k)
          have hkp_val : (kp1Of (ownerK m)).val = (kp1Of k).val := by simp [kp1Of, hok_val]
          have hmp_eq : mp1Of m = firstIdx (kp1Of k) := hLastMp1 k
          have hok_mp1 : (ownerK (mp1Of m)).val = (kp1Of k).val := by
            rw [hmp_eq]
            exact congrArg Fin.val (hOwnFirst (kp1Of k))
          rcases hgk with rfl | rfl | rfl
          · left; simp [m, kp1Of, hok_val, hkp_val]
          · right; right; left; simp [kp1Of, hok_val, hkp_val]
          · right; right; right
            rw [hok_mp1, hmp_eq]
            simp [kp1Of, hok_val, hkp_val]

  
  have hPkSpec : hsPkKeySpec R M₀ M_s idxTris ownerK firstIdx lastIdx fanBdryV fanBdryC R_pk := by
    intro k
    let pkBdry := hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k
    let M_pk := pkBdry.length
    let mp := hsMapPkKey R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC R_pk k
    let bdry_pk := (List.range M_pk).map (fun r => (R_pk k + r, R_pk k + (r + 1) % M_pk))
    let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    let km1 : Fin M₀ := ⟨(k.val + M₀ - 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    let fanV := fanBdryV k
    let fanC := fanBdryC k
    let L_k := fanC.length
    obtain ⟨hlen, hLk_ge1, hNodupV, hNodupC, hV0, hVL, hFanIff⟩ := hFanBdry k

    
    let a := (firstIdx k).val
    let b := (lastIdx k).val
    have hab : a ≤ b := (hBlockChar k).1
    have hb_lt : b < M_s := (lastIdx k).isLt
    let n_W := b - a
    let wFin : ℕ → Fin M_s := fun i => if hi : a + i < M_s then ⟨a + i, hi⟩ else firstIdx k
    let L_filt := (List.finRange M_s).filter (fun m => decide (a ≤ m.val ∧ m.val ≤ b))
    let L_seq := (List.range (n_W + 1)).map wFin

    have hFiltSorted : L_filt.SortedLT :=
      List.sortedLT_iff_pairwise.mpr ((List.pairwise_lt_finRange M_s).filter _)

    have hSeqSorted : L_seq.SortedLT := by
      refine List.sortedLT_of_getElem_lt_getElem_of_lt (fun i j hi hj hij => ?_)
      have hi_lt : i < n_W + 1 := by simpa [L_seq] using hi
      have hj_lt : j < n_W + 1 := by simpa [L_seq] using hj
      have hai : a + i < M_s := by omega
      have haj : a + j < M_s := by omega
      simp only [L_seq, List.getElem_map, List.getElem_range, Fin.lt_def, wFin,
        dif_pos hai, dif_pos haj]
      omega

    have hFiltEqSeq : L_filt = L_seq := by
      refine List.SortedLT.eq_of_mem_iff hFiltSorted hSeqSorted (fun m => ?_)
      simp only [L_filt, L_seq, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨ham, hmb⟩
        refine ⟨m.val - a, by omega, ?_⟩
        apply Fin.ext
        have hai : a + (m.val - a) < M_s := by omega
        simp only [wFin, dif_pos hai]
        omega
      · rintro ⟨i, hi, rfl⟩
        have hai : a + i < M_s := by omega
        simp only [wFin, dif_pos hai]
        omega

    let wedgeKeys : List (HSTopKey M₀ M_s) := L_filt.map HSTopKey.wedge
    have hWedgeEq : wedgeKeys = (List.range (n_W + 1)).flatMap (fun i => [HSTopKey.wedge (wFin i)]) := by
      dsimp only [wedgeKeys]
      rw [hFiltEqSeq]
      dsimp only [L_seq]
      clear hFiltEqSeq
      induction (List.range (n_W + 1)) with
      | nil => rfl
      | cons i tl ih => simp [ih]

    have hwFin0 : wFin 0 = firstIdx k := by
      apply Fin.ext
      have ha_lt : a + 0 < M_s := by omega
      simp [wFin, ha_lt, a]

    have hwFinLast : wFin n_W = lastIdx k := by
      apply Fin.ext
      have hb_eq : a + n_W = b := by omega
      simp [wFin, hb_eq, hb_lt, b]

    
    let E : ℕ → HSTopKey M₀ M_s := fun i => HSTopKey.edgeD (R + k.val) (fanV.getD i 0)
    let M : ℕ → HSTopKey M₀ M_s := fun j => HSTopKey.mid (fanC.getD j 0) (R + k.val)

    have hE_get : ∀ (i : ℕ) (hi : i < L_k + 1),
        E i = HSTopKey.edgeD (R + k.val) (fanV[i]'(Nat.lt_of_lt_of_eq hi hlen.symm)) := by
      intro i hi
      dsimp only [E]
      rw [List.getD_eq_getElem fanV 0 (Nat.lt_of_lt_of_eq hi hlen.symm)]

    have hM_get : ∀ (j : ℕ) (hj : j < L_k),
        M j = HSTopKey.mid (fanC[j]'hj) (R + k.val) := by
      intro j hj
      dsimp only [M]
      rw [List.getD_eq_getElem fanC 0 hj]

    have hE0 : E 0 = HSTopKey.edgeD (R + k.val) (R + kp1.val) := by
      rw [hE_get 0 (Nat.zero_lt_succ L_k), hV0]

    have hEL : E L_k = HSTopKey.edgeD (R + k.val) (R + km1.val) := by
      rw [hE_get L_k (Nat.lt_succ_self L_k), hVL]

    have hLinkReassocGen : ∀ m : ℕ,
        [E 0] ++ (List.range m).flatMap (fun j => [M j, E (j + 1)]) =
          (List.range m).flatMap (fun j => [E j, M j]) ++ [E m] := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          ← List.append_assoc, ih]
        simp [List.append_assoc]

    let linkInit := (List.range L_k).flatMap (fun j => [E j, M j])
    let linkAll := linkInit ++ [E L_k]

    have hLinkInitFinRange :
        linkInit = (List.finRange L_k).flatMap (fun j => [E j.val, M j.val]) := by
      dsimp only [linkInit]
      rw [hFinRangeEqMap L_k hLk_ge1, List.flatMap_map]
      refine List.flatMap_congr (fun j hj => ?_)
      have hj_lt : j < L_k := List.mem_range.mp hj
      simp [hj_lt]

    have hPkBdryDecomp : pkBdry = wedgeKeys ++ linkAll := by
      dsimp only [pkBdry, hsPkBdryKeys, wedgeKeys, L_filt, a, b, linkAll, linkInit]
      rw [List.append_assoc]
      congr 1
      have hTailEq :
          (List.finRange L_k).flatMap (fun j =>
            [HSTopKey.mid (fanC[j.val]'j.isLt) (R + k.val),
             HSTopKey.edgeD (R + k.val) (fanV.getD (j.val + 1) 0)]) =
          (List.range L_k).flatMap (fun j => [M j, E (j + 1)]) := by
        rw [hFinRangeEqMap L_k hLk_ge1, List.flatMap_map]
        refine List.flatMap_congr (fun j hj => ?_)
        have hj_lt : j < L_k := List.mem_range.mp hj
        simp only [dif_pos hj_lt]
        rw [hM_get j hj_lt]
      change [E 0] ++ (List.finRange L_k).flatMap _ = _
      rw [hTailEq]
      exact hLinkReassocGen L_k

    
    have hWedgeNodup : wedgeKeys.Nodup :=
      ((List.nodup_finRange M_s).filter _).map (fun _ _ h => HSTopKey.wedge.inj h)

    have hLinkInitNodup : linkInit.Nodup := by
      rw [hLinkInitFinRange, List.nodup_flatMap]
      refine ⟨fun j _ => by simp [E, M], (List.nodup_finRange L_k).imp (fun {j₁ j₂} hj_ne => ?_)⟩
      refine List.disjoint_left.mpr (fun x hx₁ hx₂ => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
      · rw [hE_get j₁.val (Nat.lt_succ_of_lt j₁.isLt),
          hE_get j₂.val (Nat.lt_succ_of_lt j₂.isLt)] at h
        have hv : fanV[j₁.val]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j₁.isLt) hlen.symm) =
            fanV[j₂.val]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j₂.isLt) hlen.symm) :=
          (HSTopKey.edgeD.inj h).2
        exact hj_ne (Fin.ext ((hNodupV.getElem_inj_iff).mp hv))
      · dsimp only [E, M] at h; nomatch h
      · dsimp only [E, M] at h; nomatch h
      · rw [hM_get j₁.val j₁.isLt, hM_get j₂.val j₂.isLt] at h
        have hc : fanC[j₁.val]'j₁.isLt = fanC[j₂.val]'j₂.isLt :=
          (HSTopKey.mid.inj h).1
        exact hj_ne (Fin.ext ((hNodupC.getElem_inj_iff).mp hc))

    have hLinkAllNodup : linkAll.Nodup := by
      dsimp only [linkAll]
      rw [List.nodup_append]
      refine ⟨hLinkInitNodup, List.nodup_singleton _, fun x hx y hEL_mem hxy => ?_⟩
      subst hxy
      simp only [List.mem_singleton] at hEL_mem
      subst hEL_mem
      rcases List.mem_flatMap.mp hx with ⟨j, hj_mem, hjx⟩
      have hj_lt : j < L_k := List.mem_range.mp hj_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hjx
      rcases hjx with h | h
      · rw [hE_get L_k (Nat.lt_succ_self L_k), hE_get j (Nat.lt_succ_of_lt hj_lt)] at h
        have hv : fanV[L_k]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self L_k) hlen.symm) =
            fanV[j]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt hj_lt) hlen.symm) :=
          (HSTopKey.edgeD.inj h).2
        have hjeq : L_k = j := (hNodupV.getElem_inj_iff).mp hv
        omega
      · dsimp only [E, M] at h; nomatch h

    have hPkBdryClass : ∀ x ∈ pkBdry,
        (∃ m : Fin M_s, ownerK m = k ∧ x = HSTopKey.wedge m) ∨
        (∃ v : ℕ, x = HSTopKey.edgeD (R + k.val) v) ∨
        (∃ c : ℕ, x = HSTopKey.mid c (R + k.val)) := by
      intro x hx
      rw [hPkBdryDecomp] at hx
      rcases List.mem_append.mp hx with hw | hl
      · dsimp only [wedgeKeys, L_filt] at hw
        rcases List.mem_map.mp hw with ⟨m, hm_filt, rfl⟩
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm_filt
        exact Or.inl ⟨m, ((hBlockChar k).2 m).mpr hm_filt, rfl⟩
      · dsimp only [linkAll, linkInit] at hl
        rcases List.mem_append.mp hl with hi | hs
        · rcases List.mem_flatMap.mp hi with ⟨j, _, hjx⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hjx
          rcases hjx with rfl | rfl
          · exact Or.inr (Or.inl ⟨fanV.getD j 0, rfl⟩)
          · exact Or.inr (Or.inr ⟨fanC.getD j 0, rfl⟩)
        · simp only [List.mem_singleton] at hs
          subst hs
          exact Or.inr (Or.inl ⟨fanV.getD L_k 0, rfl⟩)

    have hPkBdryNodup : pkBdry.Nodup := by
      rw [hPkBdryDecomp, List.nodup_append]
      refine ⟨hWedgeNodup, hLinkAllNodup, fun x hwx y hlx hxy => ?_⟩
      subst hxy
      dsimp only [wedgeKeys] at hwx
      rcases List.mem_map.mp hwx with ⟨m, _, rfl⟩
      dsimp only [linkAll, linkInit] at hlx
      rcases List.mem_append.mp hlx with hi | hs
      · rcases List.mem_flatMap.mp hi with ⟨j, _, hjx⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hjx
        rcases hjx with h | h <;> dsimp only [E, M] at h <;> nomatch h
      · simp only [List.mem_singleton] at hs
        dsimp only [E] at hs
        nomatch hs

    have hPkBdryNotPkInt : ∀ x ∈ pkBdry, ∀ (k' : Fin M₀) (r' : ℕ), x ≠ HSTopKey.pkInt k' r' := by
      intro x hx k' r' hEq
      rcases hPkBdryClass x hx with ⟨m, _, hx'⟩ | ⟨v, hx'⟩ | ⟨c, hx'⟩ <;>
        (rw [hEq] at hx'; nomatch hx')

    have hPkOwn : ∀ i : ℕ, i < R_pk k + M_pk →
        (∃ r < R_pk k, mp i = HSTopKey.pkInt k r) ∨
        (∃ m : Fin M_s, ownerK m = k ∧ mp i = HSTopKey.wedge m) ∨
        (∃ x : ℕ, mp i = HSTopKey.edgeD (R + k.val) x) ∨
        (∃ c : ℕ, mp i = HSTopKey.mid c (R + k.val)) := by
      intro i hi
      dsimp only [mp, hsMapPkKey]
      by_cases hir : i < R_pk k
      · rw [if_pos hir]
        exact Or.inl ⟨i, hir, rfl⟩
      · rw [if_neg hir]
        have hr_lt : i - R_pk k < M_pk := by omega
        change _ ∨ (∃ m : Fin M_s, ownerK m = k ∧ pkBdry.getD (i - R_pk k) _ = _) ∨ _ ∨ _
        rw [List.getD_eq_getElem pkBdry (HSTopKey.cent 0) hr_lt]
        exact Or.inr (hPkBdryClass (pkBdry[i - R_pk k]'hr_lt) (List.getElem_mem _))

    have hPkInj : ∀ i₁ i₂ : ℕ, i₁ < R_pk k + M_pk → i₂ < R_pk k + M_pk → mp i₁ = mp i₂ → i₁ = i₂ := by
      intro i₁ i₂ hi₁ hi₂ hEq
      dsimp only [mp, hsMapPkKey] at hEq
      by_cases h₁ : i₁ < R_pk k
      · rw [if_pos h₁] at hEq
        by_cases h₂ : i₂ < R_pk k
        · rw [if_pos h₂] at hEq
          exact (HSTopKey.pkInt.inj hEq).2
        · rw [if_neg h₂] at hEq
          have hr₂ : i₂ - R_pk k < M_pk := by omega
          change HSTopKey.pkInt k i₁ = pkBdry.getD (i₂ - R_pk k) (HSTopKey.cent 0) at hEq
          rw [List.getD_eq_getElem pkBdry (HSTopKey.cent 0) hr₂] at hEq
          exact False.elim (hPkBdryNotPkInt _ (List.getElem_mem _) k i₁ hEq.symm)
      · rw [if_neg h₁] at hEq
        have hr₁ : i₁ - R_pk k < M_pk := by omega
        change pkBdry.getD (i₁ - R_pk k) (HSTopKey.cent 0) = _ at hEq
        rw [List.getD_eq_getElem pkBdry (HSTopKey.cent 0) hr₁] at hEq
        by_cases h₂ : i₂ < R_pk k
        · rw [if_pos h₂] at hEq
          exact False.elim (hPkBdryNotPkInt _ (List.getElem_mem _) k i₂ hEq)
        · rw [if_neg h₂] at hEq
          have hr₂ : i₂ - R_pk k < M_pk := by omega
          change _ = pkBdry.getD (i₂ - R_pk k) (HSTopKey.cent 0) at hEq
          rw [List.getD_eq_getElem pkBdry (HSTopKey.cent 0) hr₂] at hEq
          have hsub : i₁ - R_pk k = i₂ - R_pk k := (hPkBdryNodup.getElem_inj_iff).mp hEq
          omega

    
    obtain ⟨rest_W, hWedgeCons⟩ :=
      hRangeFlatMapCons n_W (fun i => HSTopKey.wedge (wFin i)) (fun _ => [])
    have hWedgeCons' : wedgeKeys = HSTopKey.wedge (firstIdx k) :: rest_W := by
      rw [hWedgeEq, hWedgeCons, hwFin0]
    have hWedgeNe : wedgeKeys ≠ [] := by rw [hWedgeCons']; exact List.cons_ne_nil _ _

    have hPkBdryCons : pkBdry = HSTopKey.wedge (firstIdx k) :: (rest_W ++ linkAll) := by
      rw [hPkBdryDecomp, hWedgeCons', List.cons_append]

    have hMpk_pos : 0 < M_pk := by
      dsimp only [M_pk]
      rw [hPkBdryCons]
      simp

    have hMpBdry : ∀ (s : ℕ) (hs : s < M_pk), mp (R_pk k + s) = pkBdry[s]'hs := by
      intro s hs
      dsimp only [mp, hsMapPkKey]
      have hnot : ¬ (R_pk k + s < R_pk k) := by omega
      have hsub : R_pk k + s - R_pk k = s := by omega
      rw [if_neg hnot, hsub]
      exact List.getD_eq_getElem pkBdry (HSTopKey.cent 0) hs

    have hBdryPkMapEq :
        bdry_pk.map (fun p => (mp p.1, mp p.2)) = hsAdjPairs pkBdry (HSTopKey.wedge (firstIdx k)) := by
      refine List.ext_getElem (by simp [bdry_pk, hAdjLen, M_pk]) ?_
      intro r hr₁ hr₂
      have hr : r < M_pk := by simpa [bdry_pk] using hr₁
      have hrmod : (r + 1) % M_pk < M_pk := Nat.mod_lt _ hMpk_pos
      simp only [bdry_pk, List.getElem_map, List.getElem_range]
      rw [hMpBdry r hr, hMpBdry ((r + 1) % M_pk) hrmod]
      change (pkBdry[r]'hr, pkBdry[(r + 1) % M_pk]'hrmod) =
        (hsAdjPairs pkBdry (HSTopKey.wedge (firstIdx k)))[r]'(by rw [hAdjLen]; exact hr)
      rw [hAdjGet pkBdry (HSTopKey.wedge (firstIdx k)) r hr]
      by_cases hnext : r + 1 < M_pk
      · rw [dif_pos hnext]
        congr 1
        have hmod : (r + 1) % M_pk = r + 1 := Nat.mod_eq_of_lt hnext
        simp [hmod]
      · rw [dif_neg hnext]
        congr 1
        have heq : r + 1 = M_pk := by omega
        have hmod : (r + 1) % M_pk = 0 := by rw [heq, Nat.mod_self]
        simp [hmod, hPkBdryCons]

    let n_L := L_k - 1
    have hLk_eq : L_k = n_L + 1 := by dsimp only [n_L, L_k, fanC]; omega
    obtain ⟨rest_L, hLinkInitCons⟩ :=
      hRangeFlatMapCons n_L E (fun j => [M j])
    have hLinkInitCons' : linkInit = E 0 :: rest_L := by
      dsimp only [linkInit]
      rw [hLk_eq]
      exact hLinkInitCons
    have hLinkInitNe : linkInit ≠ [] := by rw [hLinkInitCons']; exact List.cons_ne_nil _ _

    have hAdjWedge :
        hsAdjPairs wedgeKeys (E 0) =
          ((List.range n_W).map (fun i =>
            (HSTopKey.wedge (wFin i), HSTopKey.wedge (wFin (i + 1))))) ++
          [(HSTopKey.wedge (lastIdx k), HSTopKey.edgeD (R + k.val) (R + kp1.val))] := by
      rw [hWedgeEq, hAdjRangeFlatMap n_W (fun i => HSTopKey.wedge (wFin i)) (fun _ => []) (E 0),
        List.range_succ, List.flatMap_append, List.flatMap_singleton]
      congr 1
      · have hmap_eq : ∀ l : List ℕ,
            l.flatMap (fun i =>
              hsAdjPairs [HSTopKey.wedge (wFin i)]
                (if i < n_W then HSTopKey.wedge (wFin (i + 1)) else E 0)) =
            l.flatMap (fun i =>
              [(HSTopKey.wedge (wFin i),
                if i < n_W then HSTopKey.wedge (wFin (i + 1)) else E 0)]) :=
          fun l => List.flatMap_congr (fun _ _ => rfl)
        rw [hmap_eq]
        have hcongr :
            (List.range n_W).flatMap (fun i =>
              [(@HSTopKey.wedge M₀ M_s (wFin i),
                if i < n_W then HSTopKey.wedge (wFin (i + 1)) else E 0)]) =
            (List.range n_W).flatMap (fun i =>
              [(@HSTopKey.wedge M₀ M_s (wFin i), @HSTopKey.wedge M₀ M_s (wFin (i + 1)))]) := by
          refine List.flatMap_congr (fun i hi => ?_)
          rw [if_pos (List.mem_range.mp hi)]
        rw [hcongr]
        induction (List.range n_W) with
        | nil => rfl
        | cons i tl ih => simp [ih]
      · simp [hsAdjPairs, hwFinLast, hE0]

    have hAdjLinkAll :
        hsAdjPairs linkAll (HSTopKey.wedge (firstIdx k)) =
          ((List.range L_k).flatMap (fun j => [(E j, M j), (M j, E (j + 1))])) ++
          [(HSTopKey.edgeD (R + k.val) (R + km1.val), HSTopKey.wedge (firstIdx k))] := by
      dsimp only [linkAll]
      rw [hAdjAppendCons linkInit (E L_k) [] (HSTopKey.wedge (firstIdx k)) hLinkInitNe]
      congr 1
      · dsimp only [linkInit]
        rw [hLk_eq, hAdjRangeFlatMap n_L E (fun j => [M j]) (E (n_L + 1))]
        refine List.flatMap_congr (fun j hj => ?_)
        have hj_lt : j < n_L + 1 := List.mem_range.mp hj
        have hif : (if j < n_L then E (j + 1) else E (n_L + 1)) = E (j + 1) := by
          by_cases hjn : j < n_L
          · rw [if_pos hjn]
          · have hjeq : j = n_L := by omega
            rw [if_neg hjn, hjeq]
        rw [hif]
        rfl
      · simp [hsAdjPairs, hEL]

    have hAdjPkTotal :
        hsAdjPairs pkBdry (HSTopKey.wedge (firstIdx k)) =
          (((List.range n_W).map (fun i =>
              (HSTopKey.wedge (wFin i), HSTopKey.wedge (wFin (i + 1))))) ++
            [(HSTopKey.wedge (lastIdx k), HSTopKey.edgeD (R + k.val) (R + kp1.val))]) ++
          (((List.range L_k).flatMap (fun j => [(E j, M j), (M j, E (j + 1))])) ++
            [(HSTopKey.edgeD (R + k.val) (R + km1.val), HSTopKey.wedge (firstIdx k))]) := by
      have hLinkAllCons : linkAll = E 0 :: (rest_L ++ [E L_k]) := by
        dsimp only [linkAll]
        rw [hLinkInitCons', List.cons_append]
      rw [hPkBdryDecomp, hLinkAllCons,
        hAdjAppendCons wedgeKeys (E 0) (rest_L ++ [E L_k]) (HSTopKey.wedge (firstIdx k)) hWedgeNe,
        ← hLinkAllCons, hAdjWedge, hAdjLinkAll]

    refine ⟨hPkInj, hPkOwn, fun e₁ e₂ => ?_⟩
    rw [show (∃ p ∈ bdry_pk, (mp p.1, mp p.2) = (e₁, e₂)) ↔
        (e₁, e₂) ∈ bdry_pk.map (fun p => (mp p.1, mp p.2)) from List.mem_map.symm,
      hBdryPkMapEq, hAdjPkTotal]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ((hD1 | hD2) | (hD45 | hD3))
      · left
        rcases List.mem_map.mp hD1 with ⟨i, hi_mem, heq⟩
        have hi_lt : i < n_W := List.mem_range.mp hi_mem
        have hai : a + i < M_s := by omega
        have hai1 : a + (i + 1) < M_s := by omega
        let m : Fin M_s := wFin i
        have hm_val : m.val = a + i := by simp [m, wFin, hai]
        have hown_m : ownerK m = k := ((hBlockChar k).2 m).mpr ⟨by omega, by omega⟩
        have hmp1_eq : mp1Of m = wFin (i + 1) := by
          apply Fin.ext
          have hm1_lt : m.val + 1 < M_s := by omega
          change (m.val + 1) % M_s = (wFin (i + 1)).val
          rw [Nat.mod_eq_of_lt hm1_lt, hm_val]
          simp only [wFin, dif_pos hai1]
          omega
        have hown_mp1 : ownerK (mp1Of m) = k := by
          rw [hmp1_eq]
          refine ((hBlockChar k).2 (wFin (i + 1))).mpr ?_
          simp only [wFin, dif_pos hai1]
          omega
        refine ⟨m, hown_m, hown_m.trans hown_mp1.symm, ?_⟩
        change (e₁, e₂) = (HSTopKey.wedge m, HSTopKey.wedge (mp1Of m))
        rw [← heq, hmp1_eq]
      · exact Or.inr (Or.inl hD2)
      · rcases List.mem_flatMap.mp hD45 with ⟨j_nat, hj_mem, hj_pair⟩
        have hj_lt : j_nat < L_k := List.mem_range.mp hj_mem
        let j : Fin L_k := ⟨j_nat, hj_lt⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj_pair
        rcases hj_pair with heq | heq
        · right; right; right; left
          let v := fanV[j.val]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j.isLt) hlen.symm)
          let cj := fanC[j.val]'j.isLt
          have htri : (cj, R + k.val, v) ∈ idxTris :=
            ((hFanIff cj (R + k.val) v).mpr ⟨j, Or.inl ⟨rfl, rfl, rfl⟩⟩).1
          refine ⟨cj, v, htri, ?_⟩
          rw [heq, hE_get j.val (Nat.lt_succ_of_lt j.isLt), hM_get j.val j.isLt]
        · right; right; right; right
          let u := fanV[j.val + 1]'(Nat.lt_of_lt_of_eq (Nat.succ_lt_succ j.isLt) hlen.symm)
          let cj := fanC[j.val]'j.isLt
          have htri : (cj, u, R + k.val) ∈ idxTris :=
            ((hFanIff cj u (R + k.val)).mpr ⟨j, Or.inr ⟨rfl, rfl, rfl⟩⟩).1
          refine ⟨cj, u, htri, ?_⟩
          rw [heq, hM_get j.val j.isLt, hE_get (j.val + 1) (Nat.succ_lt_succ j.isLt)]
      · exact Or.inr (Or.inr (Or.inl hD3))
    · rintro (⟨m, hown_m, hown_eq, heq⟩ | hD2 | hD3 | ⟨c, v, htri, heq⟩ | ⟨c, u, htri, heq⟩)
      · left; left
        obtain ⟨ham, _⟩ := ((hBlockChar k).2 m).mp hown_m
        obtain ⟨hm_lt_last, hmp1_val⟩ := (hBlockTrans m).1 hown_eq
        have hlast_eq : (lastIdx (ownerK m)).val = b :=
          congrArg (fun x => (lastIdx x).val) hown_m
        rw [hlast_eq] at hm_lt_last
        let i := m.val - a
        have hi_lt : i < n_W := by omega
        have hai : a + i < M_s := by omega
        have hai1 : a + (i + 1) < M_s := by omega
        have hw1 : wFin i = m := by
          apply Fin.ext
          simp only [wFin, dif_pos hai]
          omega
        have hw2 : wFin (i + 1) = mp1Of m := by
          apply Fin.ext
          change (wFin (i + 1)).val = (mp1Of m).val
          rw [hmp1_val]
          simp only [wFin, dif_pos hai1]
          omega
        refine List.mem_map.mpr ⟨i, List.mem_range.mpr hi_lt, ?_⟩
        rw [hw1, hw2, heq]
      · exact Or.inl (Or.inr hD2)
      · exact Or.inr (Or.inr hD3)
      · right; left
        have hne : R + k.val ≠ v := hBaseNe (c, R + k.val, v) htri
        obtain ⟨j, hj_cases⟩ := (hFanIff c (R + k.val) v).mp ⟨htri, Or.inl rfl⟩
        rcases hj_cases with ⟨hc_eq, _, hv_eq⟩ | ⟨_, _, hv_eq⟩
        · refine List.mem_flatMap.mpr ⟨j.val, List.mem_range.mpr j.isLt, ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          left
          rw [heq, hc_eq, hv_eq, hE_get j.val (Nat.lt_succ_of_lt j.isLt), hM_get j.val j.isLt]
        · exact False.elim (hne hv_eq.symm)
      · right; left
        have hne : u ≠ R + k.val := hBaseNe (c, u, R + k.val) htri
        obtain ⟨j, hj_cases⟩ := (hFanIff c u (R + k.val)).mp ⟨htri, Or.inr rfl⟩
        rcases hj_cases with ⟨_, hu_eq, _⟩ | ⟨hc_eq, hu_eq, _⟩
        · exact False.elim (hne hu_eq)
        · refine List.mem_flatMap.mpr ⟨j.val, List.mem_range.mpr j.isLt, ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          right
          rw [heq, hc_eq, hu_eq, hM_get j.val j.isLt, hE_get (j.val + 1) (Nat.succ_lt_succ j.isLt)]

  exact ⟨hBdry1Nodup, hBdry1Ge3, hBdryPairsNodup, hBdryPairsGe3,
    hBdryPairsMem, hBdryEdges1Iff, hBdryPairEdgesIff, hPkSpec⟩


theorem hs_rII_and_f001_nodup_and_twins : ∀ (R M₀ M_s centStart : ℕ) (idxTris : List (ℕ × ℕ × ℕ)),
      3 ≤ M₀ →
      centStart < R →
      idxTris.Nodup →
      (∀ t ∈ idxTris,
        centStart ≤ t.1 ∧ t.1 < R ∧
        (t.2.1 < centStart ∨ (R ≤ t.2.1 ∧ t.2.1 < R + M₀)) ∧
        (t.2.2 < centStart ∨ (R ≤ t.2.2 ∧ t.2.2 < R + M₀)) ∧
        t.2.1 ≠ t.2.2) →
      (∀ k : Fin M₀,
        (∃! c : ℕ, (c, R + k.val, R + (k.val + 1) % M₀) ∈ idxTris) ∧
        ∀ c : ℕ, (c, R + (k.val + 1) % M₀, R + k.val) ∉ idxTris) →
      (∀ c u v : ℕ, (c, u, v) ∈ idxTris →
        (¬ ∃ k : Fin M₀, u = R + k.val ∧ v = R + (k.val + 1) % M₀) →
        ∃! c' : ℕ, (c', v, u) ∈ idxTris) →
      (∀ c u v₁ v₂ : ℕ, (c, u, v₁) ∈ idxTris → (c, u, v₂) ∈ idxTris → v₁ = v₂) →
      (∀ c u₁ u₂ v : ℕ, (c, u₁, v) ∈ idxTris → (c, u₂, v) ∈ idxTris → u₁ = u₂) →
      (∀ c u v : ℕ, (c, u, v) ∈ idxTris → ∃ y : ℕ, (c, y, u) ∈ idxTris) →
      (∀ c y u : ℕ, (c, y, u) ∈ idxTris → ∃ v : ℕ, (c, u, v) ∈ idxTris) →
      (∀ c u v : ℕ, (c, u, v) ∈ idxTris → (c, v, u) ∉ idxTris) →
      (∀ c₁ c₂ u v : ℕ, (c₁, u, v) ∈ idxTris → (c₂, u, v) ∈ idxTris → c₁ = c₂) →
      (let rI := hsRawTetsI R M₀ M_s idxTris
       let rII := hsRawTetsII R M₀ M_s idxTris
       let f001 := hsFaces001 rI rII
       rII.Nodup ∧
       (∀ q ∈ rII, q.2.2.1 ≠ q.2.2.2) ∧
       (∀ q₁ ∈ rII, ∀ q₂ ∈ rII, q₁.1 ≠ q₂.2.1) ∧
       f001.Nodup ∧
       (∀ f ∈ f001, f.1 ≠ f.2.1) ∧
       (∀ k : Fin M₀,
         let kp1 := (k.val + 1) % M₀
         (R + k.val, R + kp1, HSTopKey.edgeD (R + k.val) (R + kp1)) ∈ f001) ∧
       (∀ f ∈ f001,
         ((f.2.1, f.1, f.2.2) ∉ f001 ↔
           ∃ k : Fin M₀,
             let kp1 := (k.val + 1) % M₀
             f = (R + k.val, R + kp1, HSTopKey.edgeD (R + k.val) (R + kp1))))) :=
by
  intro R M₀ M_s centStart idxTris
    hM0 _hCentLtR hNodup hBounds hBdryTwin0 hIntTwin0
    hSpkOut hSpkIn hSpkExPrev hSpkExNext hNoAnti hCentUniq
    rI rII f001

  have hNoTwoCycle : ∀ {a b : ℕ}, a < M₀ → b < M₀ →
      (a + 1) % M₀ = b → (b + 1) % M₀ = a → False := by
    intro a b ha hb hab hba
    by_cases ha1 : a + 1 < M₀
    · rw [Nat.mod_eq_of_lt ha1] at hab
      by_cases hb1 : b + 1 < M₀
      · rw [Nat.mod_eq_of_lt hb1] at hba
        omega
      · have hb_eq : b + 1 = M₀ := by omega
        rw [hb_eq, Nat.mod_self] at hba
        omega
    · have ha_eq : a + 1 = M₀ := by omega
      rw [ha_eq, Nat.mod_self] at hab
      subst hab
      have hb1 : 0 + 1 < M₀ := by omega
      rw [Nat.mod_eq_of_lt hb1] at hba
      omega

  have hFwdIff : ∀ (u v : ℕ),
      hsIsFwdBdryPair R M₀ u v = true ↔
        ∃ k : Fin M₀, u = R + k.val ∧ v = R + (k.val + 1) % M₀ := by
    intro u v
    unfold hsIsFwdBdryPair
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨hu1, hu2, hv1, _, hmod⟩
      let k : Fin M₀ := ⟨u - R, by omega⟩
      refine ⟨k, ?_, ?_⟩
      · dsimp only [k]
        omega
      · dsimp only [k]
        rw [hmod]
        omega
    · rintro ⟨k, rfl, rfl⟩
      have hk1 : (k.val + 1) % M₀ < M₀ := Nat.mod_lt _ (by omega)
      have hsub1 : R + k.val - R = k.val := by omega
      have hsub2 : R + (k.val + 1) % M₀ - R = (k.val + 1) % M₀ := by omega
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      rw [hsub1, hsub2]

  let dcKey : ℕ → ℕ → HSTopKey M₀ M_s :=
    fun u v => if hsUseDvuCenter R M₀ u v then HSTopKey.edgeD v u else HSTopKey.edgeD u v

  have hFwdFalse : ∀ k : Fin M₀,
      hsUseDvuCenter R M₀ (R + k.val) (R + (k.val + 1) % M₀) = false := by
    intro k
    have hT : hsIsFwdBdryPair R M₀ (R + k.val) (R + (k.val + 1) % M₀) = true :=
      (hFwdIff _ _).mpr ⟨k, rfl, rfl⟩
    unfold hsUseDvuCenter
    rw [hT]
    rfl

  have hDcFwd : ∀ k : Fin M₀,
      dcKey (R + k.val) (R + (k.val + 1) % M₀) =
        HSTopKey.edgeD (R + k.val) (R + (k.val + 1) % M₀) := by
    intro k
    dsimp only [dcKey]
    rw [hFwdFalse k]
    rfl

  have hUseAnti : ∀ {u v : ℕ}, u ≠ v →
      hsUseDvuCenter R M₀ v u = !hsUseDvuCenter R M₀ u v := by
    intro u v huv
    unfold hsUseDvuCenter
    cases h1 : hsIsFwdBdryPair R M₀ u v
    · cases h2 : hsIsFwdBdryPair R M₀ v u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : u < v
        · have hnlt : ¬ (v < u) := by omega
          simp [hlt, hnlt]
        · have hvlt : v < u := by omega
          simp [hlt, hvlt]
      · rfl
    · have h2 : hsIsFwdBdryPair R M₀ v u = false := by
        cases h2' : hsIsFwdBdryPair R M₀ v u
        · rfl
        · obtain ⟨k₁, hu1, hv1⟩ := (hFwdIff u v).mp h1
          obtain ⟨k₂, hv2, hu2⟩ := (hFwdIff v u).mp h2'
          have hmod1 : (k₁.val + 1) % M₀ = k₂.val := by omega
          have hmod2 : (k₂.val + 1) % M₀ = k₁.val := by omega
          exact False.elim (hNoTwoCycle k₁.isLt k₂.isLt hmod1 hmod2)
      rw [h2]
      rfl

  have hDcSymm : ∀ {u v : ℕ}, u ≠ v → dcKey v u = dcKey u v := by
    intro u v huv
    dsimp only [dcKey]
    rw [hUseAnti huv]
    cases hsUseDvuCenter R M₀ u v <;> rfl

  let isCent : ℕ → Prop := fun x => centStart ≤ x ∧ x < R

  have hTriTiers : ∀ {c u v : ℕ}, (c, u, v) ∈ idxTris →
      isCent c ∧ ¬ isCent u ∧ ¬ isCent v ∧ u ≠ v ∧ c ≠ u ∧ c ≠ v := by
    intro c u v ht
    obtain ⟨hc1, hc2, hu, hv, huv⟩ := hBounds (c, u, v) ht
    dsimp only at hc1 hc2 hu hv huv
    have hc : isCent c := ⟨hc1, hc2⟩
    have hnu : ¬ isCent u := by dsimp only [isCent]; omega
    have hnv : ¬ isCent v := by dsimp only [isCent]; omega
    exact ⟨hc, hnu, hnv, huv, fun h => hnu (h ▸ hc), fun h => hnv (h ▸ hc)⟩

  let gII : ℕ × ℕ × ℕ → List (ℕ × ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
    fun t =>
      let c := t.1; let u := t.2.1; let v := t.2.2
      let center :=
        if hsUseDvuCenter R M₀ u v then
          (c, u, HSTopKey.edgeD v u, HSTopKey.edgeD u v)
        else
          (c, v, HSTopKey.edgeD v u, HSTopKey.edgeD u v)
      [(c, u, HSTopKey.edgeD u v, HSTopKey.mid c u),
       (c, v, HSTopKey.mid c v, HSTopKey.edgeD v u),
       center]

  let recoverTriII : (ℕ × ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s) → (ℕ × ℕ × ℕ) × ℕ :=
    fun q => match q.2.2.1, q.2.2.2 with
      | HSTopKey.edgeD u v, HSTopKey.mid _ _ => ((q.1, u, v), 0)
      | HSTopKey.mid _ _, HSTopKey.edgeD v u => ((q.1, u, v), 1)
      | HSTopKey.edgeD _ _, HSTopKey.edgeD u v => ((q.1, u, v), 2)
      | _, _ => ((0, 0, 0), 3)

  have hRecMap : ∀ t : ℕ × ℕ × ℕ,
      (gII t).map recoverTriII = [(t, 0), (t, 1), (t, 2)] := by
    rintro ⟨c, u, v⟩
    dsimp only [gII, recoverTriII]
    cases hsUseDvuCenter R M₀ u v <;> rfl

  have hRecFst : ∀ {t : ℕ × ℕ × ℕ} {q : ℕ × ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s},
      q ∈ gII t → (recoverTriII q).1 = t := by
    intro t q hq
    have hmem : recoverTriII q ∈ [(t, 0), (t, 1), (t, 2)] := by
      rw [← hRecMap t]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> exact congrArg Prod.fst h

  have hrIINodup : rII.Nodup := by
    change (idxTris.flatMap gII).Nodup
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro t _
      apply List.Nodup.of_map recoverTriII
      rw [hRecMap t]
      simp
    · refine (List.nodup_iff_pairwise_ne.mp hNodup).imp ?_
      intro t₁ t₂ hne
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro q hq1 hq2
      exact hne ((hRecFst hq1).symm.trans (hRecFst hq2))

  have hrIITopNe : ∀ q ∈ rII, q.2.2.1 ≠ q.2.2.2 := by
    intro q hq
    rcases List.mem_flatMap.mp hq with ⟨⟨c, u, v⟩, ht, hqt⟩
    obtain ⟨_, _, _, huv, _, _⟩ := hTriTiers ht
    dsimp only [gII] at hqt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqt
    rcases hqt with rfl | rfl | hcent
    · nofun
    · nofun
    · split_ifs at hcent <;> subst hcent <;> intro hEq <;>
        exact huv (HSTopKey.edgeD.inj hEq).2

  have hrIITierNe : ∀ q₁ ∈ rII, ∀ q₂ ∈ rII, q₁.1 ≠ q₂.2.1 := by
    intro q₁ hq₁ q₂ hq₂ hEq
    rcases List.mem_flatMap.mp hq₁ with ⟨⟨c₁, u₁, v₁⟩, ht₁, hqt₁⟩
    rcases List.mem_flatMap.mp hq₂ with ⟨⟨c₂, u₂, v₂⟩, ht₂, hqt₂⟩
    obtain ⟨hc₁, _, _, _, _, _⟩ := hTriTiers ht₁
    obtain ⟨_, hnu₂, hnv₂, _, _, _⟩ := hTriTiers ht₂
    have hq1c : isCent q₁.1 := by
      dsimp only [gII] at hqt₁
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqt₁
      rcases hqt₁ with rfl | rfl | hcent
      · exact hc₁
      · exact hc₁
      · split_ifs at hcent <;> subst hcent <;> exact hc₁
    have hq2nc : ¬ isCent q₂.2.1 := by
      dsimp only [gII] at hqt₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqt₂
      rcases hqt₂ with rfl | rfl | hcent
      · exact hnu₂
      · exact hnv₂
      · split_ifs at hcent
        · subst hcent; exact hnu₂
        · subst hcent; exact hnv₂
    exact hq2nc (hEq ▸ hq1c)

  let F_I : ℕ × ℕ × ℕ → List (ℕ × ℕ × HSTopKey M₀ M_s) :=
    fun t =>
      [(t.1, t.2.1, dcKey t.2.1 t.2.2),
       (t.2.1, t.2.2, dcKey t.2.1 t.2.2),
       (t.2.2, t.1, dcKey t.2.1 t.2.2)]

  let F_II : ℕ × ℕ × ℕ → List (ℕ × ℕ × HSTopKey M₀ M_s) :=
    fun t => (gII t).flatMap (fun q => [(q.1, q.2.1, q.2.2.2), (q.2.1, q.1, q.2.2.1)])

  let F_all : ℕ × ℕ × ℕ → List (ℕ × ℕ × HSTopKey M₀ M_s) :=
    fun t => F_I t ++ F_II t

  have hF001Eq : f001 = idxTris.flatMap F_I ++ idxTris.flatMap F_II := by
    dsimp only [f001, hsFaces001, rI, hsRawTetsI, rII, hsRawTetsII]
    rw [List.flatMap_map, List.flatMap_assoc]
    congr 1
    · congr 1
      funext ⟨c, u, v⟩
      dsimp only [F_I, dcKey]
      cases hsUseDvuCenter R M₀ u v <;> rfl

  have hPermF001 : f001.Perm (idxTris.flatMap F_all) := by
    rw [hF001Eq]
    exact List.flatMap_append_perm idxTris F_I F_II

  have hMemF001 : ∀ f, f ∈ f001 ↔ ∃ t ∈ idxTris, f ∈ F_all t :=
    fun f => hPermF001.mem_iff.trans List.mem_flatMap

  have hf001Ne : ∀ f ∈ f001, f.1 ≠ f.2.1 := by
    intro f hf
    obtain ⟨⟨c, u, v⟩, ht, hft⟩ := (hMemF001 f).mp hf
    obtain ⟨_, _, _, huv, hcu, hcv⟩ := hTriTiers ht
    dsimp only [F_all, F_I, F_II, gII] at hft
    cases hB : hsUseDvuCenter R M₀ u v <;>
      simp only [hB, ↓reduceIte, Bool.false_eq_true, List.flatMap_cons, List.flatMap_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hft <;>
      (rcases hft with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hcu | exact hcu.symm | exact hcv | exact hcv.symm | exact huv)

  have hLocalNodup : ∀ t ∈ idxTris, (F_all t).Nodup := by
    rintro ⟨c, u, v⟩ ht
    obtain ⟨_, _, _, huv, hcu, hcv⟩ := hTriTiers ht
    have huc : u ≠ c := hcu.symm
    have hvc : v ≠ c := hcv.symm
    have hvu : v ≠ u := huv.symm
    dsimp only [F_all, F_I, F_II, gII, dcKey]
    cases hsUseDvuCenter R M₀ u v <;>
      simp [huv, hvu, hcu, huc, hcv, hvc]

  let isMid : HSTopKey M₀ M_s → Bool :=
    fun k => match k with
      | HSTopKey.mid _ _ => true
      | _ => false

  have hExtract : ∀ {c u v : ℕ}, (c, u, v) ∈ idxTris →
      ∀ {f : ℕ × ℕ × HSTopKey M₀ M_s}, f ∈ F_all (c, u, v) →
      (isMid f.2.2 = true → isCent f.1 → c = f.1 ∧ u = f.2.1) ∧
      (isMid f.2.2 = true → ¬ isCent f.1 → v = f.1 ∧ c = f.2.1) ∧
      (¬ isCent f.1 → ¬ isCent f.2.1 → f = (u, v, dcKey u v)) ∧
      (isMid f.2.2 = false → isCent f.1 →
        c = f.1 ∧ (f.2.2 = HSTopKey.edgeD u v ∨ f.2.2 = HSTopKey.edgeD v u)) ∧
      (isMid f.2.2 = false → isCent f.2.1 →
        c = f.2.1 ∧ (f.2.2 = HSTopKey.edgeD u v ∨ f.2.2 = HSTopKey.edgeD v u)) := by
    intro c u v ht f hft
    obtain ⟨hc, hnu, hnv, _, _, _⟩ := hTriTiers ht
    dsimp only [F_all, F_I, F_II, gII, dcKey] at hft ⊢
    cases hB : hsUseDvuCenter R M₀ u v <;>
      simp only [hB, ↓reduceIte, Bool.false_eq_true, List.flatMap_cons, List.flatMap_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hft ⊢ <;>
      (rcases hft with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [isMid, hc, hnu, hnv])

  have hEdgePairEq : ∀ {c u₁ v₁ u₂ v₂ : ℕ},
      (c, u₁, v₁) ∈ idxTris → (c, u₂, v₂) ∈ idxTris →
      ∀ {k : HSTopKey M₀ M_s},
      (k = HSTopKey.edgeD u₁ v₁ ∨ k = HSTopKey.edgeD v₁ u₁) →
      (k = HSTopKey.edgeD u₂ v₂ ∨ k = HSTopKey.edgeD v₂ u₂) →
      u₁ = u₂ ∧ v₁ = v₂ := by
    intro c u₁ v₁ u₂ v₂ ht₁ ht₂ k hk₁ hk₂
    rcases hk₁ with rfl | rfl <;> rcases hk₂ with hEq | hEq
    · exact HSTopKey.edgeD.inj hEq
    · obtain ⟨hu, hv⟩ := HSTopKey.edgeD.inj hEq
      subst hu hv
      exact False.elim (hNoAnti _ _ _ ht₁ ht₂)
    · obtain ⟨hv, hu⟩ := HSTopKey.edgeD.inj hEq
      subst hu hv
      exact False.elim (hNoAnti _ _ _ ht₁ ht₂)
    · obtain ⟨hv, hu⟩ := HSTopKey.edgeD.inj hEq
      exact ⟨hu, hv⟩

  have hTriUniq : ∀ {t₁ t₂ : ℕ × ℕ × ℕ},
      t₁ ∈ idxTris → t₂ ∈ idxTris →
      ∀ {f : ℕ × ℕ × HSTopKey M₀ M_s}, f ∈ F_all t₁ → f ∈ F_all t₂ → t₁ = t₂ := by
    rintro ⟨c₁, u₁, v₁⟩ ⟨c₂, u₂, v₂⟩ ht₁ ht₂ f hf₁ hf₂
    obtain ⟨p1a, p2a, p3a, p4a, p5a⟩ := hExtract ht₁ hf₁
    obtain ⟨p1b, p2b, p3b, p4b, p5b⟩ := hExtract ht₂ hf₂
    cases hm : isMid f.2.2
    · by_cases hc1 : isCent f.1
      · obtain ⟨hc1_eq, hk1⟩ := p4a hm hc1
        obtain ⟨hc2_eq, hk2⟩ := p4b hm hc1
        have hc_eq : c₁ = c₂ := hc1_eq.trans hc2_eq.symm
        subst hc_eq
        obtain ⟨rfl, rfl⟩ := hEdgePairEq ht₁ ht₂ hk1 hk2
        rfl
      · by_cases hc2 : isCent f.2.1
        · obtain ⟨hc1_eq, hk1⟩ := p5a hm hc2
          obtain ⟨hc2_eq, hk2⟩ := p5b hm hc2
          have hc_eq : c₁ = c₂ := hc1_eq.trans hc2_eq.symm
          subst hc_eq
          obtain ⟨rfl, rfl⟩ := hEdgePairEq ht₁ ht₂ hk1 hk2
          rfl
        · have heq1 := p3a hc1 hc2
          have heq2 := p3b hc1 hc2
          have heq12 : (u₁, v₁, dcKey u₁ v₁) = (u₂, v₂, dcKey u₂ v₂) := heq1.symm.trans heq2
          have hu_eq : u₁ = u₂ := congrArg Prod.fst heq12
          have hv_eq : v₁ = v₂ := congrArg (fun x => x.2.1) heq12
          subst hu_eq hv_eq
          rw [hCentUniq c₁ c₂ u₁ v₁ ht₁ ht₂]
    · by_cases hc1 : isCent f.1
      · obtain ⟨hc1_eq, hu1_eq⟩ := p1a hm hc1
        obtain ⟨hc2_eq, hu2_eq⟩ := p1b hm hc1
        have hc_eq : c₁ = c₂ := hc1_eq.trans hc2_eq.symm
        have hu_eq : u₁ = u₂ := hu1_eq.trans hu2_eq.symm
        subst hc_eq hu_eq
        rw [hSpkOut c₁ u₁ v₁ v₂ ht₁ ht₂]
      · obtain ⟨hv1_eq, hc1_eq⟩ := p2a hm hc1
        obtain ⟨hv2_eq, hc2_eq⟩ := p2b hm hc1
        have hc_eq : c₁ = c₂ := hc1_eq.trans hc2_eq.symm
        have hv_eq : v₁ = v₂ := hv1_eq.trans hv2_eq.symm
        subst hc_eq hv_eq
        rw [hSpkIn c₁ u₁ u₂ v₁ ht₁ ht₂]

  have hf001Nodup : f001.Nodup := by
    rw [hPermF001.nodup_iff, List.nodup_flatMap]
    refine ⟨hLocalNodup, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hNodup)
    intro t₁ t₂ ht₁ ht₂ hne
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro f hf₁ hf₂
    exact hne (hTriUniq ht₁ ht₂ hf₁ hf₂)

  have hf001FwdIn : ∀ k : Fin M₀,
      let kp1 := (k.val + 1) % M₀
      (R + k.val, R + kp1, HSTopKey.edgeD (R + k.val) (R + kp1)) ∈ f001 := by
    intro k kp1
    obtain ⟨c, hc, _⟩ := (hBdryTwin0 k).1
    rw [hMemF001]
    refine ⟨(c, R + k.val, R + kp1), hc, ?_⟩
    apply List.mem_append_left
    dsimp only [F_I, kp1]
    rw [hDcFwd k]
    simp

  have hf001TwinIff : ∀ f ∈ f001,
      ((f.2.1, f.1, f.2.2) ∉ f001 ↔
        ∃ k : Fin M₀,
          let kp1 := (k.val + 1) % M₀
          f = (R + k.val, R + kp1, HSTopKey.edgeD (R + k.val) (R + kp1))) := by
    intro f hf
    constructor
    · intro hNotSwap
      by_contra hNotFwd
      apply hNotSwap
      obtain ⟨⟨c, u, v⟩, ht, hft⟩ := (hMemF001 f).mp hf
      obtain ⟨_, _, _, huv, _, _⟩ := hTriTiers ht
      rcases List.mem_append.mp hft with hfI | hfII
      · dsimp only [F_I] at hfI
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfI
        rcases hfI with rfl | rfl | rfl
        · rw [hMemF001]
          refine ⟨(c, u, v), ht, List.mem_append_right _ ?_⟩
          dsimp only [F_II, gII, dcKey]
          cases hsUseDvuCenter R M₀ u v <;> simp
        · by_cases hFB : ∃ k : Fin M₀, u = R + k.val ∧ v = R + (k.val + 1) % M₀
          · obtain ⟨k, rfl, rfl⟩ := hFB
            rw [hDcFwd k] at hNotFwd
            exact False.elim (hNotFwd ⟨k, rfl⟩)
          · obtain ⟨c', hc', _⟩ := hIntTwin0 c u v ht hFB
            rw [hMemF001]
            refine ⟨(c', v, u), hc', List.mem_append_left _ ?_⟩
            dsimp only [F_I]
            rw [hDcSymm huv]
            simp
        · rw [hMemF001]
          refine ⟨(c, u, v), ht, List.mem_append_right _ ?_⟩
          dsimp only [F_II, gII, dcKey]
          cases hsUseDvuCenter R M₀ u v <;> simp
      · dsimp only [F_II, gII] at hfII
        cases hB : hsUseDvuCenter R M₀ u v <;>
          simp only [hB, ↓reduceIte, Bool.false_eq_true, List.flatMap_cons, List.flatMap_nil,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hfII
        · rcases hfII with rfl | rfl | rfl | rfl | rfl | rfl
          · obtain ⟨y, hy⟩ := hSpkExPrev c u v ht
            rw [hMemF001]
            refine ⟨(c, y, u), hy, List.mem_append_right _ ?_⟩
            dsimp only [F_II, gII]
            simp
          · rw [hMemF001]
            refine ⟨(c, u, v), ht, List.mem_append_left _ ?_⟩
            dsimp only [F_I, dcKey]
            rw [hB]; simp
          · rw [hMemF001]
            refine ⟨(c, u, v), ht, List.mem_append_right _ ?_⟩
            dsimp only [F_II, gII]
            rw [hB]; simp
          · obtain ⟨w, hw⟩ := hSpkExNext c u v ht
            rw [hMemF001]
            refine ⟨(c, v, w), hw, List.mem_append_right _ ?_⟩
            dsimp only [F_II, gII]
            simp
          · rw [hMemF001]
            refine ⟨(c, u, v), ht, List.mem_append_left _ ?_⟩
            dsimp only [F_I, dcKey]
            rw [hB]; simp
          · rw [hMemF001]
            refine ⟨(c, u, v), ht, List.mem_append_right _ ?_⟩
            dsimp only [F_II, gII]
            rw [hB]; simp
        · rcases hfII with rfl | rfl | rfl | rfl | rfl | rfl
          · obtain ⟨y, hy⟩ := hSpkExPrev c u v ht
            rw [hMemF001]
            refine ⟨(c, y, u), hy, List.mem_append_right _ ?_⟩
            dsimp only [F_II, gII]
            simp
          · rw [hMemF001]
            refine ⟨(c, u, v), ht, List.mem_append_right _ ?_⟩
            dsimp only [F_II, gII]
            rw [hB]; simp
          · rw [hMemF001]
            refine ⟨(c, u, v), ht, List.mem_append_left _ ?_⟩
            dsimp only [F_I, dcKey]
            rw [hB]; simp
          · obtain ⟨w, hw⟩ := hSpkExNext c u v ht
            rw [hMemF001]
            refine ⟨(c, v, w), hw, List.mem_append_right _ ?_⟩
            dsimp only [F_II, gII]
            simp
          · rw [hMemF001]
            refine ⟨(c, u, v), ht, List.mem_append_right _ ?_⟩
            dsimp only [F_II, gII]
            rw [hB]; simp
          · rw [hMemF001]
            refine ⟨(c, u, v), ht, List.mem_append_left _ ?_⟩
            dsimp only [F_I, dcKey]
            rw [hB]; simp
    · rintro ⟨k, rfl⟩ hSwapMem
      obtain ⟨⟨c', u', v'⟩, ht', hft'⟩ := (hMemF001 _).mp hSwapMem
      have hnc1 : ¬ isCent (R + (k.val + 1) % M₀) := by dsimp only [isCent]; omega
      have hnc2 : ¬ isCent (R + k.val) := by dsimp only [isCent]; omega
      have heq := (hExtract ht' hft').2.2.1 hnc1 hnc2
      have hu' : u' = R + (k.val + 1) % M₀ := (congrArg Prod.fst heq).symm
      have hv' : v' = R + k.val := (congrArg (fun x => x.2.1) heq).symm
      subst hu' hv'
      exact (hBdryTwin0 k).2 c' ht'

  exact ⟨hrIINodup, hrIITopNe, hrIITierNe, hf001Nodup, hf001Ne, hf001FwdIn, hf001TwinIff⟩


theorem hs_lid_top_edges_nodup_and_twins : ∀ (R M₀ M_s centStart : ℕ) (idxTris : List (ℕ × ℕ × ℕ))
      (ownerK : Fin M_s → Fin M₀) (firstIdx lastIdx : Fin M₀ → Fin M_s)
      (fanIntV fanIntC : Fin centStart → List ℕ)
      (fanBdryV fanBdryC : Fin M₀ → List ℕ)
      (R_pk : Fin M₀ → ℕ) (idxTris_pk : Fin M₀ → List (ℕ × ℕ × ℕ)),
      3 ≤ M₀ →
      centStart < R →
      idxTris.Nodup →
      (∀ t ∈ idxTris,
        centStart ≤ t.1 ∧ t.1 < R ∧
        (t.2.1 < centStart ∨ (R ≤ t.2.1 ∧ t.2.1 < R + M₀)) ∧
        (t.2.2 < centStart ∨ (R ≤ t.2.2 ∧ t.2.2 < R + M₀)) ∧
        t.2.1 ≠ t.2.2) →
      (∀ k : Fin M₀,
        (∃! c : ℕ, (c, R + k.val, R + (k.val + 1) % M₀) ∈ idxTris) ∧
        ∀ c : ℕ, (c, R + (k.val + 1) % M₀, R + k.val) ∉ idxTris) →
      (∀ c u v : ℕ, (c, u, v) ∈ idxTris →
        (¬ ∃ k : Fin M₀, u = R + k.val ∧ v = R + (k.val + 1) % M₀) →
        ∃! c' : ℕ, (c', v, u) ∈ idxTris) →
      (∀ c u v₁ v₂ : ℕ, (c, u, v₁) ∈ idxTris → (c, u, v₂) ∈ idxTris → v₁ = v₂) →
      (∀ c u₁ u₂ v : ℕ, (c, u₁, v) ∈ idxTris → (c, u₂, v) ∈ idxTris → u₁ = u₂) →
      (∀ c u v : ℕ, (c, u, v) ∈ idxTris → ∃ y : ℕ, (c, y, u) ∈ idxTris) →
      (∀ c y u : ℕ, (c, y, u) ∈ idxTris → ∃ v : ℕ, (c, u, v) ∈ idxTris) →
      (∀ c u v : ℕ, (c, u, v) ∈ idxTris → (c, v, u) ∉ idxTris) →
      (∀ c₁ c₂ u v : ℕ, (c₁, u, v) ∈ idxTris → (c₂, u, v) ∈ idxTris → c₁ = c₂) →
      (∀ w : Fin centStart,
        let fanV := fanIntV w
        let fanC := fanIntC w
        ∃ hlen : fanV.length = fanC.length,
          3 ≤ fanC.length ∧ fanV.Nodup ∧ fanC.Nodup ∧
          ∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = w.val ∨ b = w.val)) ↔
            ∃ j : Fin fanC.length,
              let x := fanV[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm)
              let y := fanV[(j.val + 1) % fanC.length]'(Nat.lt_of_lt_of_eq
                (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hlen.symm)
              let cj := fanC[j.val]'j.isLt
              (c = cj ∧ a = w.val ∧ b = x) ∨ (c = cj ∧ a = y ∧ b = w.val)) →
      (∀ k : Fin M₀,
        let M_pk := (hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k).length
        let dir_pk := (idxTris_pk k).flatMap (fun tk =>
          [(tk.1, tk.2.1), (tk.2.1, tk.2.2), (tk.2.2, tk.1)])
        let bdry_pk := (List.range M_pk).map (fun r => (R_pk k + r, R_pk k + (r + 1) % M_pk))
        idxTris_pk k ≠ [] ∧
        (∀ tk ∈ idxTris_pk k,
          tk.1 < R_pk k ∧ tk.2.1 < R_pk k + M_pk ∧ tk.2.2 < R_pk k + M_pk ∧ tk.2.1 ≠ tk.2.2) ∧
        dir_pk.Nodup ∧
        (∀ e ∈ dir_pk, e.1 ≠ e.2) ∧
        (∀ e ∈ bdry_pk, e ∈ dir_pk ∧ Prod.swap e ∉ dir_pk) ∧
        (∀ e ∈ dir_pk, e ∉ bdry_pk → Prod.swap e ∈ dir_pk)) →
      hsPkKeySpec R M₀ M_s idxTris ownerK firstIdx lastIdx fanBdryV fanBdryC R_pk →
      (let rIII := hsRawTetsIII R M₀ M_s centStart idxTris firstIdx lastIdx
         fanIntV fanIntC fanBdryV fanBdryC R_pk idxTris_pk
       let rawTopEdges := rIII.flatMap (fun q =>
         [(q.2.1, q.2.2.1), (q.2.2.1, q.2.2.2), (q.2.2.2, q.2.1)])
       rawTopEdges.Nodup ∧
       (∀ e ∈ rawTopEdges, e.1 ≠ e.2) ∧
       (∀ e : HSTopKey M₀ M_s × HSTopKey M₀ M_s,
         hsIsLidBdryEdge R M₀ M_s ownerK firstIdx lastIdx e → e ∈ rawTopEdges) ∧
       (∀ e ∈ rawTopEdges,
         (hsIsLidBdryEdge R M₀ M_s ownerK firstIdx lastIdx e ↔ Prod.swap e ∉ rawTopEdges))) :=
by
  intro R M₀ M_s centStart idxTris ownerK firstIdx lastIdx
    fanIntV fanIntC fanBdryV fanBdryC R_pk idxTris_pk
    hM0_ge3 hCentLtR hIdxNodup hIdxBounds
    hBdryTwin0 hIntTwin0 hSpkOut hSpkIn hSpkExPrev hSpkExNext
    hNoAnti hCentUniq hFanInt hPocketComb hPkSpec
    rIII rawTopEdges

  
  let kp1 : Fin M₀ → Fin M₀ := fun k =>
    ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  let km1 : Fin M₀ → Fin M₀ := fun k =>
    ⟨(k.val + M₀ - 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  have h_km1_kp1 : ∀ k : Fin M₀, km1 (kp1 k) = k := by
    intro k
    apply Fin.ext
    dsimp only [kp1, km1]
    by_cases hlt : k.val + 1 < M₀
    · rw [Nat.mod_eq_of_lt hlt, show k.val + 1 + M₀ - 1 = k.val + M₀ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    · have hk : k.val + 1 = M₀ := by omega
      rw [hk, Nat.mod_self, show 0 + M₀ - 1 = M₀ - 1 by omega,
        Nat.mod_eq_of_lt (a := M₀ - 1) (b := M₀) (by omega)]
      omega
  have h_kp1_km1 : ∀ {n : ℕ}, 3 ≤ n → ∀ i < n, ((i + n - 1) % n + 1) % n = i := by
    intro n hn i hi
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : (0 + n - 1) % n = n - 1 := by
        rw [show 0 + n - 1 = n - 1 by omega]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show n - 1 + 1 = n by omega, Nat.mod_self]
    · have h1 : (i + n - 1) % n = i - 1 := by
        rw [show i + n - 1 = (i - 1) + n by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
  have h_kp1_ne : ∀ k : Fin M₀, kp1 k ≠ k := by
    intro k hEq
    have hval : (k.val + 1) % M₀ = k.val := congrArg Fin.val hEq
    by_cases hlt : k.val + 1 < M₀
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hk : k.val + 1 = M₀ := by omega
      rw [hk, Nat.mod_self] at hval; omega
  have h_succ_mod_inj : ∀ {L a b : ℕ}, a < L → b < L → (a + 1) % L = (b + 1) % L → a = b := by
    intro L a b ha hb hmod
    by_cases ha1 : a + 1 < L <;> by_cases hb1 : b + 1 < L
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hmod; omega
    · have hbL : b + 1 = L := by omega
      rw [Nat.mod_eq_of_lt ha1, hbL, Nat.mod_self] at hmod; omega
    · have haL : a + 1 = L := by omega
      rw [haL, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hmod; omega
    · omega
  have hGetD : ∀ {α : Type _} (l : List α) (i : ℕ) (d : α) (h : i < l.length),
      l.getD i d = l[i]'h := by
    intro α l i d h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

  let topEdgesOf : (ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s × HSTopKey M₀ M_s) →
      List (HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
    fun q => [(q.2.1, q.2.2.1), (q.2.2.1, q.2.2.2), (q.2.2.2, q.2.1)]
  let baseEdges : (ℕ × ℕ × ℕ) → List (HSTopKey M₀ M_s × HSTopKey M₀ M_s) := fun t =>
    let c := t.1; let u := t.2.1; let v := t.2.2
    [(.cent c, .mid c u), (.mid c u, .edgeD u v), (.edgeD u v, .cent c),
     (.cent c, .edgeD v u), (.edgeD v u, .mid c v), (.mid c v, .cent c),
     (.cent c, .edgeD u v), (.edgeD u v, .edgeD v u), (.edgeD v u, .cent c)]
  let topE_base : List (HSTopKey M₀ M_s × HSTopKey M₀ M_s) := idxTris.flatMap baseEdges
  let intStepEdges (w : Fin centStart) (j : Fin (fanIntC w).length) :
      List (HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
    let L := (fanIntC w).length
    let x := (fanIntV w).getD j.val 0
    let y := (fanIntV w).getD ((j.val + 1) % L) 0
    let cj := (fanIntC w)[j.val]'j.isLt
    [(.intBase w.val, .edgeD w.val x), (.edgeD w.val x, .mid cj w.val),
     (.mid cj w.val, .intBase w.val),
     (.intBase w.val, .mid cj w.val), (.mid cj w.val, .edgeD w.val y),
     (.edgeD w.val y, .intBase w.val)]
  let intConeEdges (w : Fin centStart) : List (HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
    (List.finRange (fanIntC w).length).flatMap (intStepEdges w)
  let topE_int : List (HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
    (List.finRange centStart).flatMap intConeEdges
  let M_pk (k : Fin M₀) : ℕ :=
    (hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k).length
  let mp (k : Fin M₀) : ℕ → HSTopKey M₀ M_s :=
    hsMapPkKey R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC R_pk k
  let dir_pk (k : Fin M₀) : List (ℕ × ℕ) :=
    (idxTris_pk k).flatMap (fun tk => [(tk.1, tk.2.1), (tk.2.1, tk.2.2), (tk.2.2, tk.1)])
  let bdry_pk (k : Fin M₀) : List (ℕ × ℕ) :=
    (List.range (M_pk k)).map (fun r => (R_pk k + r, R_pk k + (r + 1) % M_pk k))
  let pkEdges (k : Fin M₀) : List (HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
    (dir_pk k).map (fun p => (mp k p.1, mp k p.2))
  let topE_pk : List (HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
    (List.finRange M₀).flatMap pkEdges

  have h_split : rawTopEdges = (topE_base ++ topE_int) ++ topE_pk := by
    change (hsRawTetsIII R M₀ M_s centStart idxTris firstIdx lastIdx
      fanIntV fanIntC fanBdryV fanBdryC R_pk idxTris_pk).flatMap topEdgesOf =
      (topE_base ++ topE_int) ++ topE_pk
    unfold hsRawTetsIII
    simp only [List.flatMap_append, List.flatMap_assoc, List.flatMap_map]
    refine congrArg₂ List.append (congrArg₂ List.append rfl rfl) ?_
    refine congrArg (fun f => (List.finRange M₀).flatMap f) (funext fun k => ?_)
    dsimp only [pkEdges, dir_pk, mp, topEdgesOf, Function.comp_apply]
    rw [List.map_flatMap]
    rfl

  have hIntStepEq : ∀ (w : Fin centStart) (hlen : (fanIntV w).length = (fanIntC w).length)
      (j : Fin (fanIntC w).length),
      intStepEdges w j =
        let x := (fanIntV w)[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm)
        let y := (fanIntV w)[(j.val + 1) % (fanIntC w).length]'(Nat.lt_of_lt_of_eq
          (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hlen.symm)
        let cj := (fanIntC w)[j.val]'j.isLt
        [(.intBase w.val, .edgeD w.val x), (.edgeD w.val x, .mid cj w.val),
         (.mid cj w.val, .intBase w.val),
         (.intBase w.val, .mid cj w.val), (.mid cj w.val, .edgeD w.val y),
         (.edgeD w.val y, .intBase w.val)] := by
    intro w hlen j
    dsimp only [intStepEdges]
    rw [hGetD (fanIntV w) j.val 0 (Nat.lt_of_lt_of_eq j.isLt hlen.symm),
        hGetD (fanIntV w) ((j.val + 1) % (fanIntC w).length) 0
          (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hlen.symm)]

  have hDirPkBounds : ∀ (k : Fin M₀) {p : ℕ × ℕ}, p ∈ dir_pk k →
      p.1 < R_pk k + M_pk k ∧ p.2 < R_pk k + M_pk k := by
    intro k p hp
    rcases List.mem_flatMap.mp hp with ⟨tk, htk, hptk⟩
    obtain ⟨hb1, hb2, hb3, _⟩ := (hPocketComb k).2.1 tk htk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hptk
    rcases hptk with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩

  let pkKeyOwner? : HSTopKey M₀ M_s → Option (Fin M₀) := fun key =>
    match key with
    | .pkInt k _ => some k
    | .wedge m => some (ownerK m)
    | .edgeD u _ => if h : R ≤ u ∧ u - R < M₀ then some ⟨u - R, h.2⟩ else none
    | .mid _ u => if h : R ≤ u ∧ u - R < M₀ then some ⟨u - R, h.2⟩ else none
    | _ => none

  have hOwnerEdgeDEq : ∀ (k : Fin M₀) (v : ℕ), pkKeyOwner? (.edgeD (R + k.val) v) = some k := by
    intro k v
    have hk : R ≤ R + k.val ∧ R + k.val - R < M₀ := ⟨by omega, by omega⟩
    simp only [pkKeyOwner?, hk, ↓reduceDIte]
    exact congrArg some (Fin.ext (by dsimp only; omega))

  have hOwnerMidEq : ∀ (k : Fin M₀) (c : ℕ), pkKeyOwner? (.mid c (R + k.val)) = some k := by
    intro k c
    have hk : R ≤ R + k.val ∧ R + k.val - R < M₀ := ⟨by omega, by omega⟩
    simp only [pkKeyOwner?, hk, ↓reduceDIte]
    exact congrArg some (Fin.ext (by dsimp only; omega))

  have hOwnerEdgeD : ∀ {u v : ℕ} {k : Fin M₀},
      pkKeyOwner? (.edgeD u v) = some k → u = R + k.val := by
    intro u v k hOwn
    dsimp only [pkKeyOwner?] at hOwn
    split_ifs at hOwn with h
    have hk : u - R = k.val := congrArg Fin.val (Option.some.inj hOwn)
    omega

  have hOwnerMid : ∀ {c u : ℕ} {k : Fin M₀},
      pkKeyOwner? (.mid c u) = some k → u = R + k.val := by
    intro c u k hOwn
    dsimp only [pkKeyOwner?] at hOwn
    split_ifs at hOwn with h
    have hk : u - R = k.val := congrArg Fin.val (Option.some.inj hOwn)
    omega

  have hOwnerMp : ∀ (k : Fin M₀) {i : ℕ}, i < R_pk k + M_pk k →
      pkKeyOwner? (mp k i) = some k := by
    intro k i hi
    dsimp only [mp]
    rcases (hPkSpec k).2.1 i hi with ⟨r, _, hEq⟩ | ⟨m, hm, hEq⟩ | ⟨x, hEq⟩ | ⟨c, hEq⟩
    · rw [hEq]
    · rw [hEq]; exact congrArg some hm
    · rw [hEq]; exact hOwnerEdgeDEq k x
    · rw [hEq]; exact hOwnerMidEq k c

  have hOwnerInt : ∀ (w : Fin centStart) {e : HSTopKey M₀ M_s × HSTopKey M₀ M_s},
      e ∈ intConeEdges w → pkKeyOwner? e.1 = none ∧ pkKeyOwner? e.2 = none := by
    intro w e he
    have hwR : ¬ (R ≤ w.val ∧ w.val - R < M₀) := by
      have := w.isLt; omega
    rcases List.mem_flatMap.mp he with ⟨j, _, hej⟩
    dsimp only [intStepEdges] at hej
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hej
    rcases hej with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [pkKeyOwner?, hwR, ↓reduceDIte, and_self]

  
  have hNoLoop : ∀ e ∈ rawTopEdges, e.1 ≠ e.2 := by
    intro e he
    rw [h_split] at he
    rcases List.mem_append.mp he with he12 | he3
    · rcases List.mem_append.mp he12 with he1 | he2
      · rcases List.mem_flatMap.mp he1 with ⟨⟨c, u, v⟩, ht, het⟩
        have hne : u ≠ v := (hIdxBounds (c, u, v) ht).2.2.2.2
        dsimp only [baseEdges] at het
        simp only [List.mem_cons, List.not_mem_nil, or_false] at het
        rcases het with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · nofun
        · nofun
        · nofun
        · nofun
        · nofun
        · nofun
        · nofun
        · intro hEq; exact hne (HSTopKey.edgeD.inj hEq).1
        · nofun
      · rcases List.mem_flatMap.mp he2 with ⟨w, _, hew⟩
        rcases List.mem_flatMap.mp hew with ⟨j, _, hej⟩
        dsimp only [intStepEdges] at hej
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hej
        rcases hej with rfl | rfl | rfl | rfl | rfl | rfl <;> nofun
    · rcases List.mem_flatMap.mp he3 with ⟨k, _, hek⟩
      rcases List.mem_map.mp hek with ⟨p, hp, rfl⟩
      obtain ⟨hp1, hp2⟩ := hDirPkBounds k hp
      intro hEq
      exact (hPocketComb k).2.2.2.1 p hp ((hPkSpec k).1 p.1 p.2 hp1 hp2 hEq)

  have hNodupBase : topE_base.Nodup := by
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro ⟨c, u, v⟩ ht
      have hne : u ≠ v := (hIdxBounds (c, u, v) ht).2.2.2.2
      dsimp only [baseEdges]
      simp [hne, hne.symm]
    · refine hIdxNodup.imp_of_mem ?_
      intro ⟨c₁, u₁, v₁⟩ ⟨c₂, u₂, v₂⟩ ht₁ ht₂ ht_ne
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro e he₁ he₂
      dsimp only [baseEdges] at he₁
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁
      rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [baseEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
          HSTopKey.cent.injEq, HSTopKey.mid.injEq, reduceCtorEq,
          false_and, and_false, or_false] at he₂
        rcases he₂ with ⟨rfl, _, rfl⟩
        exact ht_ne (congrArg (fun v => (c₁, u₁, v)) (hSpkOut c₁ u₁ v₁ v₂ ht₁ ht₂))
      · simp only [baseEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
          HSTopKey.mid.injEq, HSTopKey.edgeD.injEq, reduceCtorEq,
          false_and, and_false, or_false, false_or] at he₂
        rcases he₂ with ⟨⟨rfl, rfl⟩, _, rfl⟩
        exact ht_ne rfl
      · simp only [baseEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
          HSTopKey.edgeD.injEq, HSTopKey.cent.injEq, reduceCtorEq,
          false_and, and_false, or_false, false_or] at he₂
        rcases he₂ with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
        · exact ht_ne rfl
        · exact hNoAnti c₁ u₁ v₁ ht₁ ht₂
      · simp only [baseEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
          HSTopKey.cent.injEq, HSTopKey.edgeD.injEq, reduceCtorEq,
          false_and, and_false, or_false, false_or] at he₂
        rcases he₂ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ht_ne rfl
        · exact hNoAnti c₁ u₁ v₁ ht₁ ht₂
      · simp only [baseEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
          HSTopKey.edgeD.injEq, HSTopKey.mid.injEq, reduceCtorEq,
          false_and, and_false, or_false, false_or] at he₂
        rcases he₂ with ⟨⟨rfl, rfl⟩, rfl, _⟩
        exact ht_ne rfl
      · simp only [baseEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
          HSTopKey.mid.injEq, HSTopKey.cent.injEq, reduceCtorEq,
          false_and, and_false, or_false, false_or] at he₂
        rcases he₂ with ⟨⟨rfl, rfl⟩, _⟩
        exact ht_ne (congrArg (fun u => (c₁, u, v₁)) (hSpkIn c₁ u₁ u₂ v₁ ht₁ ht₂))
      · simp only [baseEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
          HSTopKey.cent.injEq, HSTopKey.edgeD.injEq, reduceCtorEq,
          false_and, and_false, or_false, false_or] at he₂
        rcases he₂ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact hNoAnti c₁ u₁ v₁ ht₁ ht₂
        · exact ht_ne rfl
      · simp only [baseEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
          HSTopKey.edgeD.injEq, reduceCtorEq,
          false_and, and_false, or_false, false_or] at he₂
        rcases he₂ with ⟨⟨rfl, rfl⟩, _, _⟩
        exact ht_ne (congrArg (fun c => (c, u₁, v₁)) (hCentUniq c₁ c₂ u₁ v₁ ht₁ ht₂))
      · simp only [baseEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
          HSTopKey.edgeD.injEq, HSTopKey.cent.injEq, reduceCtorEq,
          false_and, and_false, or_false, false_or] at he₂
        rcases he₂ with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
        · exact hNoAnti c₁ u₁ v₁ ht₁ ht₂
        · exact ht_ne rfl

  have hNodupInt : topE_int.Nodup := by
    let edgeTag : HSTopKey M₀ M_s × HSTopKey M₀ M_s → Fin 6 × Fin 6 :=
      fun e => ((hsTopKeyCode e.1).1, (hsTopKeyCode e.2).1)
    let intVertOf : HSTopKey M₀ M_s → ℕ := fun key =>
      match key with
      | .intBase a => a
      | .edgeD a _ => a
      | .mid _ a => a
      | _ => 0
    have hIntVertMem : ∀ (w : Fin centStart) {e : HSTopKey M₀ M_s × HSTopKey M₀ M_s},
        e ∈ intConeEdges w → intVertOf e.1 = w.val := by
      intro w e he
      rcases List.mem_flatMap.mp he with ⟨j, _, hej⟩
      dsimp only [intStepEdges] at hej
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hej
      rcases hej with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro w _
      obtain ⟨hlen, _, hNodupV, hNodupC, _⟩ := hFanInt w
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro j _
        apply List.Nodup.of_map edgeTag
        change ([(1, 3), (3, 2), (2, 1), (1, 2), (2, 3), (3, 1)] : List (Fin 6 × Fin 6)).Nodup
        decide
      · refine (List.nodup_finRange _).imp_of_mem ?_
        intro j₁ j₂ _ _ hj_ne
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro e he₁ he₂
        rw [hIntStepEq w hlen j₁] at he₁
        rw [hIntStepEq w hlen j₂] at he₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁
        rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
            HSTopKey.edgeD.injEq, reduceCtorEq,
            false_and, and_false, or_false, true_and] at he₂
          exact hj_ne (Fin.ext ((hNodupV.getElem_inj_iff).mp he₂))
        · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
            HSTopKey.edgeD.injEq, HSTopKey.mid.injEq, reduceCtorEq,
            false_and, and_false, or_false, false_or, true_and, and_true] at he₂
          exact hj_ne (Fin.ext ((hNodupC.getElem_inj_iff).mp he₂.2))
        · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
            HSTopKey.mid.injEq, reduceCtorEq,
            and_false, or_false, false_or, and_true] at he₂
          exact hj_ne (Fin.ext ((hNodupC.getElem_inj_iff).mp he₂))
        · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
            HSTopKey.mid.injEq, reduceCtorEq,
            false_and, and_false, or_false, false_or, true_and, and_true] at he₂
          exact hj_ne (Fin.ext ((hNodupC.getElem_inj_iff).mp he₂))
        · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
            HSTopKey.mid.injEq, HSTopKey.edgeD.injEq, reduceCtorEq,
            false_and, and_false, or_false, false_or, true_and, and_true] at he₂
          exact hj_ne (Fin.ext ((hNodupC.getElem_inj_iff).mp he₂.1))
        · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
            HSTopKey.edgeD.injEq, reduceCtorEq,
            and_false, or_false, false_or, true_and, and_true] at he₂
          have hmod := (hNodupV.getElem_inj_iff).mp he₂
          exact hj_ne (Fin.ext (h_succ_mod_inj j₁.isLt j₂.isLt hmod))
    · refine (List.nodup_finRange centStart).imp_of_mem ?_
      intro w₁ w₂ _ _ hw_ne
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro e he₁ he₂
      exact hw_ne (Fin.ext ((hIntVertMem w₁ he₁).symm.trans (hIntVertMem w₂ he₂)))

  have hNodupPk : topE_pk.Nodup := by
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro k _
      refine List.Nodup.map_on ?_ (hPocketComb k).2.2.1
      intro p₁ hp₁ p₂ hp₂ hEq
      obtain ⟨hb11, hb12⟩ := hDirPkBounds k hp₁
      obtain ⟨hb21, hb22⟩ := hDirPkBounds k hp₂
      exact Prod.ext
        ((hPkSpec k).1 p₁.1 p₂.1 hb11 hb21 (congrArg Prod.fst hEq))
        ((hPkSpec k).1 p₁.2 p₂.2 hb12 hb22 (congrArg Prod.snd hEq))
    · refine (List.nodup_finRange M₀).imp_of_mem ?_
      intro k₁ k₂ _ _ hk_ne
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro e he₁ he₂
      rcases List.mem_map.mp he₁ with ⟨p₁, hp₁, hEq₁⟩
      rcases List.mem_map.mp he₂ with ⟨p₂, hp₂, hEq₂⟩
      have hOwn₁ : pkKeyOwner? e.1 = some k₁ := by
        rw [← congrArg Prod.fst hEq₁]
        exact hOwnerMp k₁ (hDirPkBounds k₁ hp₁).1
      have hOwn₂ : pkKeyOwner? e.1 = some k₂ := by
        rw [← congrArg Prod.fst hEq₂]
        exact hOwnerMp k₂ (hDirPkBounds k₂ hp₂).1
      exact hk_ne (Option.some.inj (hOwn₁.symm.trans hOwn₂))

  
  have hDisjBaseInt : List.Disjoint topE_base topE_int := by
    rw [List.disjoint_left]
    intro e he_base he_int
    rcases List.mem_flatMap.mp he_base with ⟨⟨c, u, v⟩, ht, het⟩
    rcases List.mem_flatMap.mp he_int with ⟨w, _, hew⟩
    obtain ⟨hlen, _, _, _, hiff⟩ := hFanInt w
    rcases List.mem_flatMap.mp hew with ⟨j, _, hej⟩
    rw [hIntStepEq w hlen j] at hej
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hej
    rcases hej with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [baseEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
        reduceCtorEq, false_and, and_false, or_false] at het
    · simp only [baseEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
        HSTopKey.edgeD.injEq, HSTopKey.mid.injEq, reduceCtorEq,
        false_and, and_false, or_false, false_or] at het
      rcases het with ⟨⟨hwv, hxu⟩, hcc, _⟩
      have hfwd := ((hiff c v u).mpr ⟨j, Or.inl ⟨hcc.symm, hwv.symm, hxu.symm⟩⟩).1
      exact hNoAnti c v u hfwd ht
    · simp only [baseEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
        reduceCtorEq, and_false, or_false] at het
    · simp only [baseEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
        reduceCtorEq, false_and, and_false, or_false] at het
    · simp only [baseEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
        HSTopKey.mid.injEq, HSTopKey.edgeD.injEq, reduceCtorEq,
        false_and, and_false, or_false, false_or] at het
      rcases het with ⟨⟨hcc, hwu⟩, _, hyv⟩
      have hfwd := ((hiff c v u).mpr ⟨j, Or.inr ⟨hcc.symm, hyv.symm, hwu.symm⟩⟩).1
      exact hNoAnti c v u hfwd ht
    · simp only [baseEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
        reduceCtorEq, and_false, or_false] at het

  have hDisjIntPk : List.Disjoint topE_int topE_pk := by
    rw [List.disjoint_left]
    intro e he_int he_pk
    rcases List.mem_flatMap.mp he_int with ⟨w, _, hew⟩
    rcases List.mem_flatMap.mp he_pk with ⟨k, _, hek⟩
    rcases List.mem_map.mp hek with ⟨p, hp, hEq⟩
    have hNone : pkKeyOwner? e.1 = none := (hOwnerInt w hew).1
    have hSome : pkKeyOwner? e.1 = some k := by
      rw [← congrArg Prod.fst hEq]
      exact hOwnerMp k (hDirPkBounds k hp).1
    cases hNone.symm.trans hSome

  have hDisjBasePk : List.Disjoint topE_base topE_pk := by
    rw [List.disjoint_left]
    intro e he_base he_pk
    rcases List.mem_flatMap.mp he_base with ⟨⟨c, u, v⟩, ht, het⟩
    have hne : u ≠ v := (hIdxBounds (c, u, v) ht).2.2.2.2
    rcases List.mem_flatMap.mp he_pk with ⟨k, _, hek⟩
    rcases List.mem_map.mp hek with ⟨p, hp, hEq⟩
    obtain ⟨hp1, hp2⟩ := hDirPkBounds k hp
    have hOwn1 : pkKeyOwner? e.1 = some k := by
      rw [← congrArg Prod.fst hEq]; exact hOwnerMp k hp1
    have hOwn2 : pkKeyOwner? e.2 = some k := by
      rw [← congrArg Prod.snd hEq]; exact hOwnerMp k hp2
    dsimp only [baseEdges] at het
    simp only [List.mem_cons, List.not_mem_nil, or_false] at het
    rcases het with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases hOwn1
    · have hu : u = R + k.val := hOwnerMid (c := c) hOwn1
      subst hu
      obtain ⟨q, hq_bdry, hq_eq⟩ :=
        ((hPkSpec k).2.2 (.edgeD (R + k.val) v) (.mid c (R + k.val))).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, v, ht, rfl⟩))))
      obtain ⟨hq_dir, hq_noswap⟩ := (hPocketComb k).2.2.2.2.1 q hq_bdry
      obtain ⟨hq1, hq2⟩ := hDirPkBounds k hq_dir
      have hq1_eq : q.1 = p.2 :=
        (hPkSpec k).1 q.1 p.2 hq1 hp2 ((congrArg Prod.fst hq_eq).trans (congrArg Prod.snd hEq).symm)
      have hq2_eq : q.2 = p.1 :=
        (hPkSpec k).1 q.2 p.1 hq2 hp1 ((congrArg Prod.snd hq_eq).trans (congrArg Prod.fst hEq).symm)
      have hswap_eq : Prod.swap q = p := Prod.ext hq2_eq hq1_eq
      exact hq_noswap (hswap_eq ▸ hp)
    · cases hOwn2
    · cases hOwn1
    · have hv : v = R + k.val := hOwnerMid (c := c) hOwn2
      subst hv
      obtain ⟨q, hq_bdry, hq_eq⟩ :=
        ((hPkSpec k).2.2 (.mid c (R + k.val)) (.edgeD (R + k.val) u)).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, u, ht, rfl⟩))))
      obtain ⟨hq_dir, hq_noswap⟩ := (hPocketComb k).2.2.2.2.1 q hq_bdry
      obtain ⟨hq1, hq2⟩ := hDirPkBounds k hq_dir
      have hq1_eq : q.1 = p.2 :=
        (hPkSpec k).1 q.1 p.2 hq1 hp2 ((congrArg Prod.fst hq_eq).trans (congrArg Prod.snd hEq).symm)
      have hq2_eq : q.2 = p.1 :=
        (hPkSpec k).1 q.2 p.1 hq2 hp1 ((congrArg Prod.snd hq_eq).trans (congrArg Prod.fst hEq).symm)
      have hswap_eq : Prod.swap q = p := Prod.ext hq2_eq hq1_eq
      exact hq_noswap (hswap_eq ▸ hp)
    · cases hOwn2
    · cases hOwn1
    · exact hne ((hOwnerEdgeD (v := v) hOwn1).trans (hOwnerEdgeD (v := u) hOwn2).symm)
    · cases hOwn2

  have hNodupAll : rawTopEdges.Nodup := by
    rw [h_split]
    have h12 : (topE_base ++ topE_int).Nodup :=
      List.nodup_append.mpr ⟨hNodupBase, hNodupInt,
        fun a ha b hb hEq => List.disjoint_left.mp hDisjBaseInt ha (hEq ▸ hb)⟩
    refine List.nodup_append.mpr ⟨h12, hNodupPk, ?_⟩
    intro a ha12 b hb3 hEq
    rcases List.mem_append.mp ha12 with ha1 | ha2
    · exact List.disjoint_left.mp hDisjBasePk ha1 (hEq ▸ hb3)
    · exact List.disjoint_left.mp hDisjIntPk ha2 (hEq ▸ hb3)

  
  have hPkBdryNoSwapInPk : ∀ (k : Fin M₀) (e : HSTopKey M₀ M_s × HSTopKey M₀ M_s),
      (∃ p ∈ bdry_pk k, (mp k p.1, mp k p.2) = e) →
      e ∈ rawTopEdges ∧ Prod.swap e ∉ topE_pk := by
    rintro k e ⟨p, hp_bdry, hp_eq⟩
    obtain ⟨hp_dir, hp_noswap⟩ := (hPocketComb k).2.2.2.2.1 p hp_bdry
    obtain ⟨hp1, hp2⟩ := hDirPkBounds k hp_dir
    refine ⟨?_, ?_⟩
    · rw [h_split]
      exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_map.mpr ⟨p, hp_dir, hp_eq⟩⟩)
    · intro hSwapPk
      rcases List.mem_flatMap.mp hSwapPk with ⟨k', _, hqk⟩
      rcases List.mem_map.mp hqk with ⟨q, hq_dir, hq_eq⟩
      obtain ⟨hq1, hq2⟩ := hDirPkBounds k' hq_dir
      have hOwn_k : pkKeyOwner? e.2 = some k := by
        rw [← congrArg Prod.snd hp_eq]; exact hOwnerMp k hp2
      have hOwn_k' : pkKeyOwner? e.2 = some k' := by
        have hq1_e2 : mp k' q.1 = e.2 := congrArg Prod.fst hq_eq
        rw [← hq1_e2]; exact hOwnerMp k' hq1
      have hk_eq : k' = k := Option.some.inj (hOwn_k'.symm.trans hOwn_k)
      subst k'
      have hq1_p2 : q.1 = p.2 :=
        (hPkSpec k).1 q.1 p.2 hq1 hp2 ((congrArg Prod.fst hq_eq).trans (congrArg Prod.snd hp_eq).symm)
      have hq2_p1 : q.2 = p.1 :=
        (hPkSpec k).1 q.2 p.1 hq2 hp1 ((congrArg Prod.snd hq_eq).trans (congrArg Prod.fst hp_eq).symm)
      have hswap_eq : Prod.swap p = q := Prod.ext hq1_p2.symm hq2_p1.symm
      exact hp_noswap (hswap_eq ▸ hq_dir)

  have hNoWedgeBaseInt : ∀ {e : HSTopKey M₀ M_s × HSTopKey M₀ M_s},
      e ∈ topE_base ++ topE_int →
      (∀ m : Fin M_s, e.1 ≠ .wedge m) ∧ (∀ m : Fin M_s, e.2 ≠ .wedge m) := by
    intro e he
    rcases List.mem_append.mp he with he1 | he2
    · rcases List.mem_flatMap.mp he1 with ⟨⟨c, u, v⟩, _, het⟩
      dsimp only [baseEdges] at het
      simp only [List.mem_cons, List.not_mem_nil, or_false] at het
      rcases het with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun _ => nofun, fun _ => nofun⟩
    · rcases List.mem_flatMap.mp he2 with ⟨w, _, hew⟩
      rcases List.mem_flatMap.mp hew with ⟨j, _, hej⟩
      dsimp only [intStepEdges] at hej
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hej
      rcases hej with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun _ => nofun, fun _ => nofun⟩

  have hBdryFwd : ∀ e : HSTopKey M₀ M_s × HSTopKey M₀ M_s,
      hsIsLidBdryEdge R M₀ M_s ownerK firstIdx lastIdx e →
      e ∈ rawTopEdges ∧ Prod.swap e ∉ rawTopEdges := by
    intro e hBdry
    rcases hBdry with ⟨m, hOwnEq, rfl⟩ | ⟨k, rfl | rfl | rfl⟩
    · let k := ownerK m
      have hEx : ∃ p ∈ bdry_pk k, (mp k p.1, mp k p.2) =
          (.wedge m, .wedge ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩) :=
        ((hPkSpec k).2.2 _ _).mpr (Or.inl ⟨m, rfl, hOwnEq, rfl⟩)
      obtain ⟨hIn, hNotPk⟩ := hPkBdryNoSwapInPk k _ hEx
      refine ⟨hIn, fun hSwap => ?_⟩
      rw [h_split] at hSwap
      rcases List.mem_append.mp hSwap with h12 | h3
      · exact (hNoWedgeBaseInt h12).2 m rfl
      · exact hNotPk h3
    · have hEx : ∃ p ∈ bdry_pk k, (mp k p.1, mp k p.2) =
          (.wedge (lastIdx k), .edgeD (R + k.val) (R + (kp1 k).val)) :=
        ((hPkSpec k).2.2 _ _).mpr (Or.inr (Or.inl rfl))
      obtain ⟨hIn, hNotPk⟩ := hPkBdryNoSwapInPk k _ hEx
      refine ⟨hIn, fun hSwap => ?_⟩
      rw [h_split] at hSwap
      rcases List.mem_append.mp hSwap with h12 | h3
      · exact (hNoWedgeBaseInt h12).2 (lastIdx k) rfl
      · exact hNotPk h3
    · obtain ⟨c, hc, _⟩ := (hBdryTwin0 k).1
      refine ⟨?_, fun hSwap => ?_⟩
      · rw [h_split]
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨(c, R + k.val, R + (k.val + 1) % M₀), hc, by
            dsimp only [baseEdges]; simp⟩))
      · rw [h_split] at hSwap
        rcases List.mem_append.mp hSwap with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · rcases List.mem_flatMap.mp h1 with ⟨⟨c', u', v'⟩, ht', het'⟩
            simp only [Prod.swap, baseEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
              HSTopKey.edgeD.injEq, reduceCtorEq, false_and, and_false, or_false, false_or] at het'
            rcases het' with ⟨⟨rfl, rfl⟩, _, _⟩
            exact (hBdryTwin0 k).2 c' ht'
          · rcases List.mem_flatMap.mp h2 with ⟨w, _, hew⟩
            rcases List.mem_flatMap.mp hew with ⟨j, _, hej⟩
            simp only [Prod.swap, intStepEdges, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
              reduceCtorEq, false_and, and_false, or_false] at hej
        · rcases List.mem_flatMap.mp h3 with ⟨k', _, hqk⟩
          rcases List.mem_map.mp hqk with ⟨q, hq_dir, hq_eq⟩
          obtain ⟨hq1, hq2⟩ := hDirPkBounds k' hq_dir
          have hOwn1 : pkKeyOwner? (.edgeD (R + (kp1 k).val) (R + k.val)) = some k' := by
            have h1 : mp k' q.1 = .edgeD (R + (kp1 k).val) (R + k.val) := congrArg Prod.fst hq_eq
            rw [← h1]; exact hOwnerMp k' hq1
          have hOwn2 : pkKeyOwner? (.edgeD (R + k.val) (R + (kp1 k).val)) = some k' := by
            have h2 : mp k' q.2 = .edgeD (R + k.val) (R + (kp1 k).val) := congrArg Prod.snd hq_eq
            rw [← h2]; exact hOwnerMp k' hq2
          have hk1 : kp1 k = k' :=
            Option.some.inj ((hOwnerEdgeDEq (kp1 k) (R + k.val)).symm.trans hOwn1)
          have hk2 : k = k' :=
            Option.some.inj ((hOwnerEdgeDEq k (R + (kp1 k).val)).symm.trans hOwn2)
          exact h_kp1_ne k (hk1.trans hk2.symm)
    · let k' := kp1 k
      have hkm1 : (km1 k').val = k.val := congrArg Fin.val (h_km1_kp1 k)
      have hEx : ∃ p ∈ bdry_pk k', (mp k' p.1, mp k' p.2) =
          (.edgeD (R + k'.val) (R + k.val), .wedge (firstIdx k')) := by
        rw [← hkm1]
        exact ((hPkSpec k').2.2 _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      obtain ⟨hIn, hNotPk⟩ := hPkBdryNoSwapInPk k' _ hEx
      refine ⟨hIn, fun hSwap => ?_⟩
      rw [h_split] at hSwap
      rcases List.mem_append.mp hSwap with h12 | h3
      · exact (hNoWedgeBaseInt h12).1 (firstIdx k') rfl
      · exact hNotPk h3

  
  have hIntTwin : ∀ e ∈ rawTopEdges,
      ¬ hsIsLidBdryEdge R M₀ M_s ownerK firstIdx lastIdx e →
      Prod.swap e ∈ rawTopEdges := by
    intro e he hNotBdry
    rw [h_split] at he ⊢
    rcases List.mem_append.mp he with he12 | he3
    · rcases List.mem_append.mp he12 with he1 | he2
      · 
        rcases List.mem_flatMap.mp he1 with ⟨⟨c, u, v⟩, ht, het⟩
        obtain ⟨_, _, hu_dom, hv_dom, hne⟩ := hIdxBounds (c, u, v) ht
        dsimp only at hu_dom hv_dom hne
        dsimp only [baseEdges] at het
        simp only [List.mem_cons, List.not_mem_nil, or_false] at het
        rcases het with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · 
          obtain ⟨y, hy⟩ := hSpkExPrev c u v ht
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨(c, y, u), hy, by dsimp only [baseEdges, Prod.swap]; simp⟩))
        · 
          rcases hu_dom with hu_lt | ⟨hu_lo, hu_hi⟩
          · let w : Fin centStart := ⟨u, hu_lt⟩
            obtain ⟨hlen, _, _, _, hiff⟩ := hFanInt w
            obtain ⟨j, hj_or⟩ := (hiff c u v).mp ⟨ht, Or.inl rfl⟩
            rcases hj_or with ⟨hcj, _, hvx⟩ | ⟨_, _, hvw⟩
            · refine List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨w, List.mem_finRange w,
                  List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩))
              rw [hIntStepEq w hlen j]
              simp only [Prod.swap, List.mem_cons, List.not_mem_nil, or_false]
              right; left
              exact Prod.ext (congrArg (HSTopKey.edgeD u) hvx)
                (congrArg (fun x => HSTopKey.mid x u) hcj)
            · exact False.elim (hne hvw.symm)
          · let k : Fin M₀ := ⟨u - R, by omega⟩
            have hu_eq : R + k.val = u := by dsimp only [k]; omega
            have ht' : (c, R + k.val, v) ∈ idxTris := hu_eq.symm ▸ ht
            obtain ⟨p, hp_bdry, hp_eq⟩ :=
              ((hPkSpec k).2.2 (.edgeD (R + k.val) v) (.mid c (R + k.val))).mpr
                (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, v, ht', rfl⟩))))
            have hp_dir : p ∈ dir_pk k := ((hPocketComb k).2.2.2.2.1 p hp_bdry).1
            refine List.mem_append_right _
              (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_map.mpr ⟨p, hp_dir, ?_⟩⟩)
            rw [hp_eq, hu_eq]
            rfl
        · 
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨(c, u, v), ht, by dsimp only [baseEdges, Prod.swap]; simp⟩))
        · 
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨(c, u, v), ht, by dsimp only [baseEdges, Prod.swap]; simp⟩))
        · 
          rcases hv_dom with hv_lt | ⟨hv_lo, hv_hi⟩
          · let w : Fin centStart := ⟨v, hv_lt⟩
            obtain ⟨hlen, _, _, _, hiff⟩ := hFanInt w
            obtain ⟨j, hj_or⟩ := (hiff c u v).mp ⟨ht, Or.inr rfl⟩
            rcases hj_or with ⟨_, huw, _⟩ | ⟨hcj, huy, _⟩
            · exact False.elim (hne huw)
            · refine List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨w, List.mem_finRange w,
                  List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩))
              rw [hIntStepEq w hlen j]
              simp only [Prod.swap, List.mem_cons, List.not_mem_nil, or_false]
              right; right; right; right; left
              exact Prod.ext (congrArg (fun x => HSTopKey.mid x v) hcj)
                (congrArg (HSTopKey.edgeD v) huy)
          · let k : Fin M₀ := ⟨v - R, by omega⟩
            have hv_eq : R + k.val = v := by dsimp only [k]; omega
            have ht' : (c, u, R + k.val) ∈ idxTris := hv_eq.symm ▸ ht
            obtain ⟨p, hp_bdry, hp_eq⟩ :=
              ((hPkSpec k).2.2 (.mid c (R + k.val)) (.edgeD (R + k.val) u)).mpr
                (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, u, ht', rfl⟩))))
            have hp_dir : p ∈ dir_pk k := ((hPocketComb k).2.2.2.2.1 p hp_bdry).1
            refine List.mem_append_right _
              (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_map.mpr ⟨p, hp_dir, ?_⟩⟩)
            rw [hp_eq, hv_eq]
            rfl
        · 
          obtain ⟨z, hz⟩ := hSpkExNext c u v ht
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨(c, v, z), hz, by dsimp only [baseEdges, Prod.swap]; simp⟩))
        · 
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨(c, u, v), ht, by dsimp only [baseEdges, Prod.swap]; simp⟩))
        · 
          have hNotFwd0 : ¬ ∃ k : Fin M₀, u = R + k.val ∧ v = R + (k.val + 1) % M₀ := by
            rintro ⟨k, rfl, rfl⟩
            exact hNotBdry (Or.inr ⟨k, Or.inr (Or.inl rfl)⟩)
          obtain ⟨c', hc', _⟩ := hIntTwin0 c u v ht hNotFwd0
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨(c', v, u), hc', by dsimp only [baseEdges, Prod.swap]; simp⟩))
        · 
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨(c, u, v), ht, by dsimp only [baseEdges, Prod.swap]; simp⟩))
      · 
        rcases List.mem_flatMap.mp he2 with ⟨w, _, hew⟩
        obtain ⟨hlen, hL3, _, _, hiff⟩ := hFanInt w
        rcases List.mem_flatMap.mp hew with ⟨j, _, hej⟩
        rw [hIntStepEq w hlen j] at hej
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hej
        rcases hej with rfl | rfl | rfl | rfl | rfl | rfl
        · 
          let L := (fanIntC w).length
          let jm1 : Fin L := ⟨(j.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
          have h_succ : (jm1.val + 1) % L = j.val := h_kp1_km1 hL3 j.val j.isLt
          have hget_eq : ∀ (a b : ℕ) (ha : a < (fanIntV w).length) (hb : b < (fanIntV w).length),
              a = b → (fanIntV w)[a]'ha = (fanIntV w)[b]'hb := by
            rintro a _ ha hb rfl; rfl
          refine List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨w, List.mem_finRange w,
              List.mem_flatMap.mpr ⟨jm1, List.mem_finRange jm1, ?_⟩⟩))
          rw [hIntStepEq w hlen jm1]
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.swap]
          right; right; right; right; right
          exact Prod.ext (congrArg (HSTopKey.edgeD w.val)
            (hget_eq _ _ _ _ h_succ.symm)) rfl
        · 
          have hmem : ((fanIntC w)[j.val]'j.isLt, w.val,
              (fanIntV w)[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm)) ∈ idxTris :=
            ((hiff _ w.val _).mpr ⟨j, Or.inl ⟨rfl, rfl, rfl⟩⟩).1
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨(_, w.val, _), hmem, by dsimp only [baseEdges, Prod.swap]; simp⟩))
        · 
          refine List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨w, List.mem_finRange w,
              List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩))
          rw [hIntStepEq w hlen j]
          simp [Prod.swap]
        · 
          refine List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨w, List.mem_finRange w,
              List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩))
          rw [hIntStepEq w hlen j]
          simp [Prod.swap]
        · 
          have hmem : ((fanIntC w)[j.val]'j.isLt,
              (fanIntV w)[(j.val + 1) % (fanIntC w).length]'(Nat.lt_of_lt_of_eq
                (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hlen.symm),
              w.val) ∈ idxTris :=
            ((hiff ((fanIntC w)[j.val]'j.isLt)
              ((fanIntV w)[(j.val + 1) % (fanIntC w).length]'(Nat.lt_of_lt_of_eq
                (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hlen.symm))
              w.val).mpr ⟨j, Or.inr ⟨rfl, rfl, rfl⟩⟩).1
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨(_, _, w.val), hmem, by dsimp only [baseEdges, Prod.swap]; simp⟩))
        · 
          let L := (fanIntC w).length
          let jp1 : Fin L := ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩
          refine List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨w, List.mem_finRange w,
              List.mem_flatMap.mpr ⟨jp1, List.mem_finRange jp1, ?_⟩⟩))
          rw [hIntStepEq w hlen jp1]
          simp [Prod.swap, jp1, L]
    · 
      rcases List.mem_flatMap.mp he3 with ⟨k, _, hek⟩
      rcases List.mem_map.mp hek with ⟨p, hp_dir, hp_eq⟩
      by_cases hp_bdry : p ∈ bdry_pk k
      · rcases ((hPkSpec k).2.2 e.1 e.2).mp ⟨p, hp_bdry, hp_eq⟩ with
          ⟨m, _, hOwnEq, hEq⟩ | hEq | hEq | ⟨c, v, ht, hEq⟩ | ⟨c, u, ht, hEq⟩
        · exact False.elim (hNotBdry (Or.inl ⟨m, hOwnEq, Prod.ext
            (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)⟩))
        · exact False.elim (hNotBdry (Or.inr ⟨k, Or.inl (Prod.ext
            (congrArg Prod.fst hEq) (congrArg Prod.snd hEq))⟩))
        · let k₀ := km1 k
          have hkp1_k0 : kp1 k₀ = k := Fin.ext (h_kp1_km1 hM0_ge3 k.val k.isLt)
          refine False.elim (hNotBdry (Or.inr ⟨k₀, Or.inr (Or.inr ?_)⟩))
          have h1 : e.1 = .edgeD (R + (kp1 k₀).val) (R + k₀.val) := by
            rw [hkp1_k0]; exact congrArg Prod.fst hEq
          have h2 : e.2 = .wedge (firstIdx (kp1 k₀)) := by
            rw [hkp1_k0]; exact congrArg Prod.snd hEq
          exact Prod.ext h1 h2
        · have he_eq : e = (.edgeD (R + k.val) v, .mid c (R + k.val)) :=
            Prod.ext (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)
          rw [he_eq]
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨(c, R + k.val, v), ht, by
              dsimp only [baseEdges, Prod.swap]; simp⟩))
        · have he_eq : e = (.mid c (R + k.val), .edgeD (R + k.val) u) :=
            Prod.ext (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)
          rw [he_eq]
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨(c, u, R + k.val), ht, by
              dsimp only [baseEdges, Prod.swap]; simp⟩))
      · have hSwapDir : Prod.swap p ∈ dir_pk k :=
          (hPocketComb k).2.2.2.2.2 p hp_dir hp_bdry
        refine List.mem_append_right _
          (List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
            List.mem_map.mpr ⟨Prod.swap p, hSwapDir, ?_⟩⟩)
        rw [← hp_eq]
        rfl

  refine ⟨hNodupAll, hNoLoop, fun e h => (hBdryFwd e h).1, fun e he => ⟨fun h => (hBdryFwd e h).2, ?_⟩⟩
  intro hNotSwap
  by_contra hNotBdry
  exact hNotSwap (hIntTwin e he hNotBdry)


theorem hs_faces011_nodup_and_twins : ∀ (R M₀ M_s centStart : ℕ) (idxTris : List (ℕ × ℕ × ℕ))
      (ownerK : Fin M_s → Fin M₀) (firstIdx lastIdx : Fin M₀ → Fin M_s)
      (fanIntV fanIntC : Fin centStart → List ℕ)
      (fanBdryV fanBdryC : Fin M₀ → List ℕ)
      (R_pk : Fin M₀ → ℕ) (idxTris_pk : Fin M₀ → List (ℕ × ℕ × ℕ)),
      3 ≤ M₀ →
      centStart < R →
      idxTris.Nodup →
      (∀ t ∈ idxTris,
        centStart ≤ t.1 ∧ t.1 < R ∧
        (t.2.1 < centStart ∨ (R ≤ t.2.1 ∧ t.2.1 < R + M₀)) ∧
        (t.2.2 < centStart ∨ (R ≤ t.2.2 ∧ t.2.2 < R + M₀)) ∧
        t.2.1 ≠ t.2.2) →
      (∀ k : Fin M₀,
        (∃! c : ℕ, (c, R + k.val, R + (k.val + 1) % M₀) ∈ idxTris) ∧
        ∀ c : ℕ, (c, R + (k.val + 1) % M₀, R + k.val) ∉ idxTris) →
      (∀ c u v : ℕ, (c, u, v) ∈ idxTris →
        (¬ ∃ k : Fin M₀, u = R + k.val ∧ v = R + (k.val + 1) % M₀) →
        ∃! c' : ℕ, (c', v, u) ∈ idxTris) →
      (∀ c u v₁ v₂ : ℕ, (c, u, v₁) ∈ idxTris → (c, u, v₂) ∈ idxTris → v₁ = v₂) →
      (∀ c u₁ u₂ v : ℕ, (c, u₁, v) ∈ idxTris → (c, u₂, v) ∈ idxTris → u₁ = u₂) →
      (∀ c u v : ℕ, (c, u, v) ∈ idxTris → ∃ y : ℕ, (c, y, u) ∈ idxTris) →
      (∀ c y u : ℕ, (c, y, u) ∈ idxTris → ∃ v : ℕ, (c, u, v) ∈ idxTris) →
      (∀ c u v : ℕ, (c, u, v) ∈ idxTris → (c, v, u) ∉ idxTris) →
      (∀ c₁ c₂ u v : ℕ, (c₁, u, v) ∈ idxTris → (c₂, u, v) ∈ idxTris → c₁ = c₂) →
      (∀ w : Fin centStart,
        let fanV := fanIntV w
        let fanC := fanIntC w
        ∃ hlen : fanV.length = fanC.length,
          3 ≤ fanC.length ∧ fanV.Nodup ∧ fanC.Nodup ∧
          ∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = w.val ∨ b = w.val)) ↔
            ∃ j : Fin fanC.length,
              let x := fanV[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm)
              let y := fanV[(j.val + 1) % fanC.length]'(Nat.lt_of_lt_of_eq
                (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hlen.symm)
              let cj := fanC[j.val]'j.isLt
              (c = cj ∧ a = w.val ∧ b = x) ∨ (c = cj ∧ a = y ∧ b = w.val)) →
      (∀ k : Fin M₀,
        let M_pk := (hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k).length
        let dir_pk := (idxTris_pk k).flatMap (fun tk =>
          [(tk.1, tk.2.1), (tk.2.1, tk.2.2), (tk.2.2, tk.1)])
        let bdry_pk := (List.range M_pk).map (fun r => (R_pk k + r, R_pk k + (r + 1) % M_pk))
        idxTris_pk k ≠ [] ∧
        (∀ tk ∈ idxTris_pk k,
          tk.1 < R_pk k ∧ tk.2.1 < R_pk k + M_pk ∧ tk.2.2 < R_pk k + M_pk ∧ tk.2.1 ≠ tk.2.2) ∧
        dir_pk.Nodup ∧
        (∀ e ∈ dir_pk, e.1 ≠ e.2) ∧
        (∀ e ∈ bdry_pk, e ∈ dir_pk ∧ Prod.swap e ∉ dir_pk) ∧
        (∀ e ∈ dir_pk, e ∉ bdry_pk → Prod.swap e ∈ dir_pk)) →
      hsPkKeySpec R M₀ M_s idxTris ownerK firstIdx lastIdx fanBdryV fanBdryC R_pk →
      (let rII := hsRawTetsII R M₀ M_s idxTris
       let rIII := hsRawTetsIII R M₀ M_s centStart idxTris firstIdx lastIdx
         fanIntV fanIntC fanBdryV fanBdryC R_pk idxTris_pk
       let f011 := hsFaces011 rII rIII
       f011.Nodup ∧
       (∀ g ∈ f011, g.2.1 ≠ g.2.2) ∧
       (∀ g : ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s,
         hsIsSliceBdry011 R M₀ M_s ownerK firstIdx lastIdx g → g ∈ f011) ∧
       (∀ g ∈ f011,
         (hsIsSliceBdry011 R M₀ M_s ownerK firstIdx lastIdx g ↔
           (g.1, g.2.2, g.2.1) ∉ f011))) :=
by
  intro R M₀ M_s centStart idxTris ownerK firstIdx lastIdx
    fanIntV fanIntC fanBdryV fanBdryC R_pk idxTris_pk
    hM0 hCentLtR hIdxNodup hIdxBounds hBdryTwin0 hIntTwin0
    hSpkOut hSpkIn hSpkExPrev hSpkExNext hNoAnti hCentUniq
    hFanInt hPocketComb hPkSpec
    rII rIII f011

  have hFlatMapNodup : ∀ {α β : Type} {l : List α} {f : α → List β},
      l.Nodup →
      (∀ x ∈ l, (f x).Nodup) →
      (∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ f x, z ∈ f y → x = y) →
      (l.flatMap f).Nodup := by
    intro α β l f hl hloc hinj
    rw [List.nodup_flatMap]
    refine ⟨hloc, hl.imp_of_mem ?_⟩
    intro x y hx hy hne
    rw [Function.onFun, List.disjoint_left]
    intro z hzx hzy
    exact hne (hinj x hx y hy z hzx hzy)

  
  have hNoMutualMod : ∀ a b : ℕ, a < M₀ → b < M₀ →
      (a + 1) % M₀ = b → (b + 1) % M₀ = a → False := by
    intro a b ha hb hab hba
    by_cases ha1 : a + 1 < M₀
    · rw [Nat.mod_eq_of_lt ha1] at hab
      by_cases hb1 : b + 1 < M₀
      · rw [Nat.mod_eq_of_lt hb1] at hba
        omega
      · have hb_eq : b + 1 = M₀ := by omega
        rw [hb_eq, Nat.mod_self] at hba
        omega
    · have ha_eq : a + 1 = M₀ := by omega
      rw [ha_eq, Nat.mod_self] at hab
      have hb1 : b + 1 < M₀ := by omega
      rw [Nat.mod_eq_of_lt hb1] at hba
      omega

  have hModPrevNext : ∀ k : Fin M₀,
      ((k.val + 1) % M₀ + M₀ - 1) % M₀ = k.val := by
    intro k
    have hk := k.isLt
    by_cases hk1 : k.val + 1 < M₀
    · rw [Nat.mod_eq_of_lt hk1]
      have heq : k.val + 1 + M₀ - 1 = k.val + M₀ := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have hk_eq : k.val + 1 = M₀ := by omega
      rw [hk_eq, Nat.mod_self]
      have heq : 0 + M₀ - 1 = k.val := by omega
      rw [heq, Nat.mod_eq_of_lt hk]

  have hModNextPrev : ∀ {M : ℕ}, 3 ≤ M → ∀ j : Fin M,
      ((j.val + M - 1) % M + 1) % M = j.val := by
    intro M hM j
    have hj := j.isLt
    by_cases hj0 : j.val = 0
    · rw [hj0]
      have heq1 : 0 + M - 1 = M - 1 := by omega
      have hm1 : M - 1 < M := by omega
      have heq2 : M - 1 + 1 = M := by omega
      rw [heq1, Nat.mod_eq_of_lt hm1, heq2, Nat.mod_self]
    · have heq1 : j.val + M - 1 = (j.val - 1) + M := by omega
      have hm1 : j.val - 1 < M := by omega
      have heq2 : j.val - 1 + 1 = j.val := by omega
      rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hm1, heq2, Nat.mod_eq_of_lt hj]

  have hModSuccInj : ∀ {L j₁ j₂ : ℕ}, j₁ < L → j₂ < L →
      (j₁ + 1) % L = (j₂ + 1) % L → j₁ = j₂ := by
    intro L j₁ j₂ hj1 hj2 hmod
    by_cases h1 : j₁ + 1 < L
    · rw [Nat.mod_eq_of_lt h1] at hmod
      by_cases h2 : j₂ + 1 < L
      · rw [Nat.mod_eq_of_lt h2] at hmod; omega
      · have h2e : j₂ + 1 = L := by omega
        rw [h2e, Nat.mod_self] at hmod; omega
    · have h1e : j₁ + 1 = L := by omega
      rw [h1e, Nat.mod_self] at hmod
      by_cases h2 : j₂ + 1 < L
      · rw [Nat.mod_eq_of_lt h2] at hmod; omega
      · omega

  
  have hFwdIff : ∀ u v : ℕ, hsIsFwdBdryPair R M₀ u v = true ↔
      ∃ k : Fin M₀, u = R + k.val ∧ v = R + (k.val + 1) % M₀ := by
    intro u v
    dsimp only [hsIsFwdBdryPair]
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨hu1, hu2, hv1, _, hmod⟩
      let k : Fin M₀ := ⟨u - R, by omega⟩
      refine ⟨k, ?_, ?_⟩
      · dsimp only [k]; omega
      · dsimp only [k]; rw [hmod]; omega
    · rintro ⟨k, rfl, rfl⟩
      have hmod_lt : (k.val + 1) % M₀ < M₀ := Nat.mod_lt _ (by omega)
      have hk := k.isLt
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      have h1 : R + k.val - R = k.val := by omega
      have h2 : R + (k.val + 1) % M₀ - R = (k.val + 1) % M₀ := by omega
      rw [h1, h2]

  have hUseFwdFalse : ∀ k : Fin M₀,
      hsUseDvuCenter R M₀ (R + k.val) (R + (k.val + 1) % M₀) = false := by
    intro k
    have hfwd : hsIsFwdBdryPair R M₀ (R + k.val) (R + (k.val + 1) % M₀) = true :=
      (hFwdIff _ _).mpr ⟨k, rfl, rfl⟩
    dsimp only [hsUseDvuCenter]
    rw [hfwd]
    rfl

  have hUseAnti : ∀ u v : ℕ, u ≠ v →
      hsUseDvuCenter R M₀ v u = !hsUseDvuCenter R M₀ u v := by
    intro u v huv
    dsimp only [hsUseDvuCenter]
    cases hab : hsIsFwdBdryPair R M₀ u v <;> cases hba : hsIsFwdBdryPair R M₀ v u
    · by_cases hlt : u < v
      · have hnot : ¬ (v < u) := by omega
        simp [hlt, hnot]
      · have hgt : v < u := by omega
        simp [hlt, hgt]
    · rfl
    · rfl
    · obtain ⟨k₁, hu1, hv1⟩ := (hFwdIff u v).mp hab
      obtain ⟨k₂, hv2, hu2⟩ := (hFwdIff v u).mp hba
      have hm1 : (k₁.val + 1) % M₀ = k₂.val := by omega
      have hm2 : (k₂.val + 1) % M₀ = k₁.val := by omega
      exact False.elim (hNoMutualMod k₁.val k₂.val k₁.isLt k₂.isLt hm1 hm2)

  
  let f2 : (ℕ × ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s) →
      List (ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
    fun q => [(q.2.1, q.2.2.2, q.2.2.1), (q.1, q.2.2.1, q.2.2.2)]
  let f3 : (ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s × HSTopKey M₀ M_s) →
      List (ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
    fun q => [(q.1, q.2.1, q.2.2.1), (q.1, q.2.2.1, q.2.2.2), (q.1, q.2.2.2, q.2.1)]

  let rIII_base : List (ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
    idxTris.flatMap (fun t =>
      let c := t.1; let u := t.2.1; let v := t.2.2
      [(c, HSTopKey.cent c, HSTopKey.mid c u, HSTopKey.edgeD u v),
       (c, HSTopKey.cent c, HSTopKey.edgeD v u, HSTopKey.mid c v),
       (c, HSTopKey.cent c, HSTopKey.edgeD u v, HSTopKey.edgeD v u)])
  let rIII_int : List (ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
    (List.finRange centStart).flatMap (fun w =>
      let L := (fanIntC w).length
      (List.finRange L).flatMap (fun j =>
        let x := (fanIntV w).getD j.val 0
        let y := (fanIntV w).getD ((j.val + 1) % L) 0
        let cj := (fanIntC w)[j.val]'j.isLt
        [(w.val, HSTopKey.intBase w.val, HSTopKey.edgeD w.val x, HSTopKey.mid cj w.val),
         (w.val, HSTopKey.intBase w.val, HSTopKey.mid cj w.val, HSTopKey.edgeD w.val y)]))
  let rIII_pk : List (ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
    (List.finRange M₀).flatMap (fun k =>
      (idxTris_pk k).map (fun tk =>
        let mp := hsMapPkKey R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC R_pk k
        (R + k.val, mp tk.1, mp tk.2.1, mp tk.2.2)))

  let fII := rII.flatMap f2
  let fBase := rIII_base.flatMap f3
  let fInt := rIII_int.flatMap f3
  let fPk := rIII_pk.flatMap f3

  have hf011_eq : f011 = fII ++ ((fBase ++ fInt) ++ fPk) := by
    change (rII.flatMap f2) ++ (((rIII_base ++ rIII_int) ++ rIII_pk).flatMap f3) = _
    simp only [List.flatMap_append]
    rfl

  let blockII : (ℕ × ℕ × ℕ) → List (ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
    fun t =>
      let c := t.1; let u := t.2.1; let v := t.2.2
      let w3 := if hsUseDvuCenter R M₀ u v then u else v
      [(u, HSTopKey.mid c u, HSTopKey.edgeD u v),
       (c, HSTopKey.edgeD u v, HSTopKey.mid c u),
       (v, HSTopKey.edgeD v u, HSTopKey.mid c v),
       (c, HSTopKey.mid c v, HSTopKey.edgeD v u),
       (w3, HSTopKey.edgeD u v, HSTopKey.edgeD v u),
       (c, HSTopKey.edgeD v u, HSTopKey.edgeD u v)]

  have hfII_eq : fII = idxTris.flatMap blockII := by
    dsimp only [fII, rII, hsRawTetsII]
    rw [List.flatMap_assoc]
    refine List.flatMap_congr (fun t _ => ?_)
    dsimp only [f2, blockII]
    split_ifs <;> rfl

  let blockBase : (ℕ × ℕ × ℕ) → List (ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
    fun t =>
      let c := t.1; let u := t.2.1; let v := t.2.2
      [(c, HSTopKey.cent c, HSTopKey.mid c u),
       (c, HSTopKey.mid c u, HSTopKey.edgeD u v),
       (c, HSTopKey.edgeD u v, HSTopKey.cent c),
       (c, HSTopKey.cent c, HSTopKey.edgeD v u),
       (c, HSTopKey.edgeD v u, HSTopKey.mid c v),
       (c, HSTopKey.mid c v, HSTopKey.cent c),
       (c, HSTopKey.cent c, HSTopKey.edgeD u v),
       (c, HSTopKey.edgeD u v, HSTopKey.edgeD v u),
       (c, HSTopKey.edgeD v u, HSTopKey.cent c)]

  have hfBase_eq : fBase = idxTris.flatMap blockBase := by
    dsimp only [fBase, rIII_base]
    rw [List.flatMap_assoc]
    rfl

  let blockInt : (w : Fin centStart) → Fin (fanIntC w).length →
      List (ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
    fun w j =>
      let L := (fanIntC w).length
      let x := (fanIntV w).getD j.val 0
      let y := (fanIntV w).getD ((j.val + 1) % L) 0
      let cj := (fanIntC w)[j.val]'j.isLt
      [(w.val, HSTopKey.intBase w.val, HSTopKey.edgeD w.val x),
       (w.val, HSTopKey.edgeD w.val x, HSTopKey.mid cj w.val),
       (w.val, HSTopKey.mid cj w.val, HSTopKey.intBase w.val),
       (w.val, HSTopKey.intBase w.val, HSTopKey.mid cj w.val),
       (w.val, HSTopKey.mid cj w.val, HSTopKey.edgeD w.val y),
       (w.val, HSTopKey.edgeD w.val y, HSTopKey.intBase w.val)]

  have hfInt_eq : fInt = (List.finRange centStart).flatMap
      (fun w => (List.finRange (fanIntC w).length).flatMap (blockInt w)) := by
    dsimp only [fInt, rIII_int]
    rw [List.flatMap_assoc]
    refine List.flatMap_congr (fun w _ => ?_)
    rw [List.flatMap_assoc]
    rfl

  let dirPk : Fin M₀ → List (ℕ × ℕ) :=
    fun k => (idxTris_pk k).flatMap (fun tk => [(tk.1, tk.2.1), (tk.2.1, tk.2.2), (tk.2.2, tk.1)])
  let mpPk : Fin M₀ → ℕ → HSTopKey M₀ M_s :=
    fun k => hsMapPkKey R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC R_pk k
  let blockPk : Fin M₀ → List (ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
    fun k => (dirPk k).map (fun e => (R + k.val, mpPk k e.1, mpPk k e.2))

  have hfPk_eq : fPk = (List.finRange M₀).flatMap blockPk := by
    dsimp only [fPk, rIII_pk, blockPk, dirPk, mpPk]
    rw [List.flatMap_assoc]
    refine List.flatMap_congr (fun k _ => ?_)
    rw [List.flatMap_map, List.map_flatMap]
    rfl

  
  have hfII_ne : ∀ g ∈ fII, g.2.1 ≠ g.2.2 := by
    rw [hfII_eq]
    intro g hg
    rcases List.mem_flatMap.mp hg with ⟨⟨c, u, v⟩, ht, hgt⟩
    have huv := (hIdxBounds (c, u, v) ht).2.2.2.2
    simp only [blockII, List.mem_cons, List.not_mem_nil, or_false] at hgt
    rcases hgt with rfl | rfl | rfl | rfl | rfl | rfl
    · rintro ⟨⟩
    · rintro ⟨⟩
    · rintro ⟨⟩
    · rintro ⟨⟩
    · intro h; injection h with h1 _; exact huv h1
    · intro h; injection h with h1 _; exact huv h1.symm

  have hfII_noWedge : ∀ g ∈ fII, ∀ m : Fin M_s,
      g.2.1 ≠ HSTopKey.wedge m ∧ g.2.2 ≠ HSTopKey.wedge m := by
    rw [hfII_eq]
    intro g hg m
    rcases List.mem_flatMap.mp hg with ⟨⟨c, u, v⟩, _, hgt⟩
    simp only [blockII, List.mem_cons, List.not_mem_nil, or_false] at hgt
    rcases hgt with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩

  have hfII_nodup : fII.Nodup := by
    rw [hfII_eq]
    refine hFlatMapNodup hIdxNodup ?_ ?_
    · rintro ⟨c, u, v⟩ ht
      have huv := (hIdxBounds (c, u, v) ht).2.2.2.2
      dsimp only at huv
      simp only [blockII, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
        not_false_eq_true, or_false, not_or, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · intro h; have h2 := congrArg (fun z => z.2.2) h; injection h2 with h2'; exact huv h2'
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · intro h; have h2 := congrArg (fun z => z.2.1) h; injection h2 with h2'; exact huv h2'
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.2) h
      · exact fun h => nomatch congrArg (fun z => z.2.2) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.2) h
      · exact fun h => nomatch congrArg (fun z => z.2.2) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · intro h; have h2 := congrArg (fun z => z.2.1) h; injection h2 with h2'; exact huv h2'
    · rintro ⟨c₁, u₁, v₁⟩ ht₁ ⟨c₂, u₂, v₂⟩ ht₂ g hg₁ hg₂
      obtain ⟨hc1a, hc1b, hu1, hv1, _⟩ := hIdxBounds (c₁, u₁, v₁) ht₁
      obtain ⟨hc2a, hc2b, hu2, hv2, _⟩ := hIdxBounds (c₂, u₂, v₂) ht₂
      dsimp only at hc1a hc1b hu1 hv1 hc2a hc2b hu2 hv2
      have hw1_not_cent : ¬ (centStart ≤ (if hsUseDvuCenter R M₀ u₁ v₁ then u₁ else v₁) ∧
          (if hsUseDvuCenter R M₀ u₁ v₁ then u₁ else v₁) < R) := by
        split_ifs <;> omega
      have hw2_not_cent : ¬ (centStart ≤ (if hsUseDvuCenter R M₀ u₂ v₂ then u₂ else v₂) ∧
          (if hsUseDvuCenter R M₀ u₂ v₂ then u₂ else v₂) < R) := by
        split_ifs <;> omega
      simp only [blockII, List.mem_cons, List.not_mem_nil, or_false] at hg₁ hg₂
      rcases hg₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hg₂ with h | h | h | h | h | h
      
      · obtain ⟨rfl, h21, h22⟩ := Prod.mk.injEq _ _ _ _ ▸ Prod.mk.injEq _ _ _ _ ▸ h
        injection h21 with hc _; injection h22 with _ hv; subst hc hv; rfl
      · exfalso; have h1 := congrArg (fun z => z.2.1) h; nomatch h1
      · exfalso; have h1 := congrArg (fun z => z.2.1) h; nomatch h1
      · exfalso; have h1 := congrArg Prod.fst h; dsimp only at h1; omega
      · exfalso; have h1 := congrArg (fun z => z.2.1) h; nomatch h1
      · exfalso; have h1 := congrArg (fun z => z.2.1) h; nomatch h1
      
      · exfalso; have h1 := congrArg (fun z => z.2.1) h; nomatch h1
      · have h21 := congrArg (fun z => z.2.1) h; have h22 := congrArg (fun z => z.2.2) h
        dsimp only at h21 h22; injection h21 with hu hv; injection h22 with hc _
        subst hc hu hv; rfl
      · exfalso; have h1 := congrArg Prod.fst h; dsimp only at h1; omega
      · exfalso; have h1 := congrArg (fun z => z.2.1) h; nomatch h1
      · exfalso; have h1 := congrArg (fun z => z.2.2) h; nomatch h1
      · exfalso; have h1 := congrArg (fun z => z.2.2) h; nomatch h1
      
      · exfalso; have h1 := congrArg (fun z => z.2.1) h; nomatch h1
      · exfalso; have h1 := congrArg Prod.fst h; dsimp only at h1; omega
      · have h21 := congrArg (fun z => z.2.1) h; have h22 := congrArg (fun z => z.2.2) h
        dsimp only at h21 h22; injection h21 with hv hu; injection h22 with hc _
        subst hc hu hv; rfl
      · exfalso; have h1 := congrArg (fun z => z.2.1) h; nomatch h1
      · exfalso; have h1 := congrArg (fun z => z.2.2) h; nomatch h1
      · exfalso; have h1 := congrArg (fun z => z.2.2) h; nomatch h1
      
      · exfalso; have h1 := congrArg Prod.fst h; dsimp only at h1; omega
      · exfalso; have h1 := congrArg (fun z => z.2.1) h; nomatch h1
      · exfalso; have h1 := congrArg (fun z => z.2.1) h; nomatch h1
      · have h21 := congrArg (fun z => z.2.1) h; have h22 := congrArg (fun z => z.2.2) h
        dsimp only at h21 h22; injection h21 with hc _; injection h22 with hv hu
        subst hc hu hv; rfl
      · exfalso; have h1 := congrArg (fun z => z.2.1) h; nomatch h1
      · exfalso; have h1 := congrArg (fun z => z.2.1) h; nomatch h1
      
      · exfalso; have h1 := congrArg (fun z => z.2.1) h; nomatch h1
      · exfalso; have h1 := congrArg (fun z => z.2.2) h; nomatch h1
      · exfalso; have h1 := congrArg (fun z => z.2.2) h; nomatch h1
      · exfalso; have h1 := congrArg (fun z => z.2.1) h; nomatch h1
      · have h21 := congrArg (fun z => z.2.1) h; dsimp only at h21
        injection h21 with hu hv; subst hu hv
        rw [hCentUniq c₁ c₂ u₁ v₁ ht₁ ht₂]
      · exfalso; have h1 := congrArg Prod.fst h; dsimp only at h1; omega
      
      · exfalso; have h1 := congrArg (fun z => z.2.1) h; nomatch h1
      · exfalso; have h1 := congrArg (fun z => z.2.2) h; nomatch h1
      · exfalso; have h1 := congrArg (fun z => z.2.2) h; nomatch h1
      · exfalso; have h1 := congrArg (fun z => z.2.1) h; nomatch h1
      · exfalso; have h1 := congrArg Prod.fst h; dsimp only at h1; omega
      · have h1 := congrArg Prod.fst h; have h21 := congrArg (fun z => z.2.1) h
        dsimp only at h1 h21; injection h21 with hv hu; subst h1 hu hv; rfl

  
  have hfBase_props : ∀ g ∈ fBase, centStart ≤ g.1 ∧ g.1 < R ∧ g.2.1 ≠ g.2.2 := by
    rw [hfBase_eq]
    intro g hg
    rcases List.mem_flatMap.mp hg with ⟨⟨c, u, v⟩, ht, hgt⟩
    obtain ⟨hc1, hc2, _, _, huv⟩ := hIdxBounds (c, u, v) ht
    simp only [blockBase, List.mem_cons, List.not_mem_nil, or_false] at hgt
    rcases hgt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hc1, hc2, by rintro ⟨⟩⟩
    · exact ⟨hc1, hc2, by rintro ⟨⟩⟩
    · exact ⟨hc1, hc2, by rintro ⟨⟩⟩
    · exact ⟨hc1, hc2, by rintro ⟨⟩⟩
    · exact ⟨hc1, hc2, by rintro ⟨⟩⟩
    · exact ⟨hc1, hc2, by rintro ⟨⟩⟩
    · exact ⟨hc1, hc2, by rintro ⟨⟩⟩
    · refine ⟨hc1, hc2, ?_⟩; intro h; injection h with h1 _; exact huv h1
    · exact ⟨hc1, hc2, by rintro ⟨⟩⟩

  have hfBase_nodup : fBase.Nodup := by
    rw [hfBase_eq]
    refine hFlatMapNodup hIdxNodup ?_ ?_
    · rintro ⟨c, u, v⟩ ht
      have huv := (hIdxBounds (c, u, v) ht).2.2.2.2
      dsimp only at huv
      simp only [blockBase, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
        not_false_eq_true, or_false, not_or, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
              ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
              ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
              ⟨?_, ?_, ?_, ?_, ?_⟩,
              ⟨?_, ?_, ?_, ?_⟩,
              ⟨?_, ?_, ?_⟩,
              ⟨?_, ?_⟩,
              ?_⟩
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.2) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.2) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.2) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.2) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.2) h
      · intro h; have h2 := congrArg (fun z => z.2.1) h; injection h2 with h2'; exact huv h2'
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · intro h; have h2 := congrArg (fun z => z.2.2) h; injection h2 with h2'; exact huv h2'.symm
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.2) h
      · exact fun h => nomatch congrArg (fun z => z.2.2) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · exact fun h => nomatch congrArg (fun z => z.2.2) h
    · rintro ⟨c₁, u₁, v₁⟩ ht₁ ⟨c₂, u₂, v₂⟩ ht₂ g hg₁ hg₂
      simp only [blockBase, List.mem_cons, List.not_mem_nil, or_false] at hg₁ hg₂
      have hc_eq : c₁ = c₂ := by
        have h1 : g.1 = c₁ := by rcases hg₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        have h2 : g.1 = c₂ := by rcases hg₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        exact h1.symm.trans h2
      subst hc_eq
      rcases hg₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hg₂ with h | h | h | h | h | h | h | h | h
      
      · have h2 := congrArg (fun z => z.2.2) h; dsimp only at h2; injection h2 with _ hu
        subst hu; rw [hSpkOut c₁ u₁ v₁ v₂ ht₁ ht₂]
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.2) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.2) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · have h2 := congrArg (fun z => z.2.2) h; dsimp only at h2; injection h2 with hu hv
        subst hu hv; rfl
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.2) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · have h2 := congrArg (fun z => z.2.1) h; dsimp only at h2; injection h2 with hu hv
        subst hu hv; rfl
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.2) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.2) h
      · exfalso; have h2 := congrArg (fun z => z.2.1) h; dsimp only at h2
        injection h2 with hu hv; subst hu hv; exact hNoAnti c₁ u₁ v₁ ht₁ ht₂
      
      · exfalso; nomatch congrArg (fun z => z.2.2) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · have h2 := congrArg (fun z => z.2.2) h; dsimp only at h2; injection h2 with hv hu
        subst hu hv; rfl
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; have h2 := congrArg (fun z => z.2.2) h; dsimp only at h2
        injection h2 with hv hu; subst hu hv; exact hNoAnti c₁ u₁ v₁ ht₁ ht₂
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.2) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · have h2 := congrArg (fun z => z.2.1) h; dsimp only at h2; injection h2 with hv hu
        subst hu hv; rfl
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.2) h
      · exfalso; nomatch congrArg (fun z => z.2.2) h
      
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.2) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · have h2 := congrArg (fun z => z.2.1) h; dsimp only at h2; injection h2 with _ hv
        subst hv; rw [hSpkIn c₁ u₁ u₂ v₁ ht₁ ht₂]
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      
      · exfalso; nomatch congrArg (fun z => z.2.2) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; have h2 := congrArg (fun z => z.2.2) h; dsimp only at h2
        injection h2 with hu hv; subst hu hv; exact hNoAnti c₁ u₁ v₁ ht₁ ht₂
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · have h2 := congrArg (fun z => z.2.2) h; dsimp only at h2; injection h2 with hu hv
        subst hu hv; rfl
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.2) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.2) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · have h2 := congrArg (fun z => z.2.1) h; dsimp only at h2; injection h2 with hu hv
        subst hu hv; rfl
      · exfalso; nomatch congrArg (fun z => z.2.2) h
      
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; have h2 := congrArg (fun z => z.2.1) h; dsimp only at h2
        injection h2 with hv hu; subst hu hv; exact hNoAnti c₁ u₁ v₁ ht₁ ht₂
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.2) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.1) h
      · exfalso; nomatch congrArg (fun z => z.2.2) h
      · have h2 := congrArg (fun z => z.2.1) h; dsimp only at h2; injection h2 with hv hu
        subst hu hv; rfl

  have hDisj_fII_fBase : List.Disjoint fII fBase := by
    rw [List.disjoint_left]
    intro g hgII hgBase
    obtain ⟨hg1a, hg1b, _⟩ := hfBase_props g hgBase
    rw [hfII_eq] at hgII
    rw [hfBase_eq] at hgBase
    rcases List.mem_flatMap.mp hgII with ⟨⟨c₁, u₁, v₁⟩, ht₁, hg₁⟩
    rcases List.mem_flatMap.mp hgBase with ⟨⟨c₂, u₂, v₂⟩, ht₂, hg₂⟩
    obtain ⟨_, _, hu1, hv1, _⟩ := hIdxBounds (c₁, u₁, v₁) ht₁
    dsimp only at hu1 hv1
    have hw1_not_cent : ¬ (centStart ≤ (if hsUseDvuCenter R M₀ u₁ v₁ then u₁ else v₁) ∧
        (if hsUseDvuCenter R M₀ u₁ v₁ then u₁ else v₁) < R) := by
      split_ifs <;> omega
    have hg1_c2 : g.1 = c₂ := by
      simp only [blockBase, List.mem_cons, List.not_mem_nil, or_false] at hg₂
      rcases hg₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp only [blockII, List.mem_cons, List.not_mem_nil, or_false] at hg₁
    rcases hg₁ with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only at hg1a hg1b; omega
    · dsimp only at hg1_c2; subst hg1_c2
      simp only [blockBase, List.mem_cons, List.not_mem_nil, or_false] at hg₂
      rcases hg₂ with h | h | h | h | h | h | h | h | h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.2) h
      · nomatch congrArg (fun z => z.2.1) h
      · have h2 := congrArg (fun z => z.2.1) h; dsimp only at h2
        injection h2 with hu hv; subst hu hv; exact hNoAnti c₁ u₁ v₁ ht₁ ht₂
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.2) h
      · nomatch congrArg (fun z => z.2.2) h
    · dsimp only at hg1a hg1b; omega
    · dsimp only at hg1_c2; subst hg1_c2
      simp only [blockBase, List.mem_cons, List.not_mem_nil, or_false] at hg₂
      rcases hg₂ with h | h | h | h | h | h | h | h | h
      · nomatch congrArg (fun z => z.2.1) h
      · have h2 := congrArg (fun z => z.2.2) h; dsimp only at h2
        injection h2 with hv hu; subst hu hv; exact hNoAnti c₁ u₁ v₁ ht₁ ht₂
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.2) h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.1) h
    · dsimp only at hg1a hg1b; exact hw1_not_cent ⟨hg1a, hg1b⟩
    · dsimp only at hg1_c2; subst hg1_c2
      simp only [blockBase, List.mem_cons, List.not_mem_nil, or_false] at hg₂
      rcases hg₂ with h | h | h | h | h | h | h | h | h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.2) h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.2) h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.1) h
      · have h2 := congrArg (fun z => z.2.1) h; dsimp only at h2
        injection h2 with hv hu; subst hu hv; exact hNoAnti c₁ u₁ v₁ ht₁ ht₂
      · nomatch congrArg (fun z => z.2.2) h

  
  have hGetDFanV : ∀ (w : Fin centStart) (i : ℕ) (hi : i < (fanIntV w).length),
      (fanIntV w).getD i 0 = (fanIntV w)[i]'hi := by
    intro w i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

  have hfInt_props : ∀ g ∈ fInt, g.1 < centStart ∧ g.2.1 ≠ g.2.2 := by
    rw [hfInt_eq]
    intro g hg
    rcases List.mem_flatMap.mp hg with ⟨w, _, hgw⟩
    rcases List.mem_flatMap.mp hgw with ⟨j, _, hgj⟩
    simp only [blockInt, List.mem_cons, List.not_mem_nil, or_false] at hgj
    rcases hgj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨w.isLt, by rintro ⟨⟩⟩

  have hfInt_nodup : fInt.Nodup := by
    rw [hfInt_eq]
    refine hFlatMapNodup (List.nodup_finRange centStart) ?_ ?_
    · intro w _
      obtain ⟨hlen, _, hNodupV, hNodupC, _⟩ := hFanInt w
      refine hFlatMapNodup (List.nodup_finRange (fanIntC w).length) ?_ ?_
      · intro j _
        simp only [blockInt, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
          not_false_eq_true, or_false, not_or, List.nodup_nil, and_true]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
        · exact fun h => nomatch congrArg (fun z => z.2.1) h
        · exact fun h => nomatch congrArg (fun z => z.2.1) h
        · exact fun h => nomatch congrArg (fun z => z.2.2) h
        · exact fun h => nomatch congrArg (fun z => z.2.1) h
        · exact fun h => nomatch congrArg (fun z => z.2.1) h
        · exact fun h => nomatch congrArg (fun z => z.2.1) h
        · exact fun h => nomatch congrArg (fun z => z.2.1) h
        · exact fun h => nomatch congrArg (fun z => z.2.1) h
        · exact fun h => nomatch congrArg (fun z => z.2.2) h
        · exact fun h => nomatch congrArg (fun z => z.2.1) h
        · exact fun h => nomatch congrArg (fun z => z.2.2) h
        · exact fun h => nomatch congrArg (fun z => z.2.1) h
        · exact fun h => nomatch congrArg (fun z => z.2.1) h
        · exact fun h => nomatch congrArg (fun z => z.2.1) h
        · exact fun h => nomatch congrArg (fun z => z.2.1) h
      · intro j₁ _ j₂ _ g hg₁ hg₂
        let L := (fanIntC w).length
        have hj1V : j₁.val < (fanIntV w).length := Nat.lt_of_lt_of_eq j₁.isLt hlen.symm
        have hj2V : j₂.val < (fanIntV w).length := Nat.lt_of_lt_of_eq j₂.isLt hlen.symm
        have hjn1V : (j₁.val + 1) % L < (fanIntV w).length :=
          Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt)) hlen.symm
        have hjn2V : (j₂.val + 1) % L < (fanIntV w).length :=
          Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt j₂.isLt)) hlen.symm
        simp only [blockInt, List.mem_cons, List.not_mem_nil, or_false] at hg₁ hg₂
        rcases hg₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hg₂ with h | h | h | h | h | h
        
        · have h2 := congrArg (fun z => z.2.2) h; dsimp only at h2; injection h2 with _ hx
          rw [hGetDFanV w j₁.val hj1V, hGetDFanV w j₂.val hj2V] at hx
          exact Fin.ext ((hNodupV.getElem_inj_iff).mp hx)
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · exfalso; nomatch congrArg (fun z => z.2.2) h
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · have h2 := congrArg (fun z => z.2.2) h; dsimp only at h2; injection h2 with hc _
          exact Fin.ext ((hNodupC.getElem_inj_iff).mp hc)
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · exfalso; nomatch congrArg (fun z => z.2.2) h
        
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · have h2 := congrArg (fun z => z.2.1) h; dsimp only at h2; injection h2 with hc _
          exact Fin.ext ((hNodupC.getElem_inj_iff).mp hc)
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · exfalso; nomatch congrArg (fun z => z.2.2) h
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        
        · exfalso; nomatch congrArg (fun z => z.2.2) h
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · have h2 := congrArg (fun z => z.2.2) h; dsimp only at h2; injection h2 with hc _
          exact Fin.ext ((hNodupC.getElem_inj_iff).mp hc)
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · exfalso; nomatch congrArg (fun z => z.2.2) h
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · have h2 := congrArg (fun z => z.2.1) h; dsimp only at h2; injection h2 with hc _
          exact Fin.ext ((hNodupC.getElem_inj_iff).mp hc)
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · exfalso; nomatch congrArg (fun z => z.2.2) h
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · exfalso; nomatch congrArg (fun z => z.2.1) h
        · have h2 := congrArg (fun z => z.2.1) h; dsimp only at h2; injection h2 with _ hy
          rw [hGetDFanV w ((j₁.val + 1) % L) hjn1V, hGetDFanV w ((j₂.val + 1) % L) hjn2V] at hy
          exact Fin.ext (hModSuccInj j₁.isLt j₂.isLt ((hNodupV.getElem_inj_iff).mp hy))
    · intro w₁ _ w₂ _ g hg₁ hg₂
      have h1 : g.1 = w₁.val := by
        rcases List.mem_flatMap.mp hg₁ with ⟨j, _, hgj⟩
        simp only [blockInt, List.mem_cons, List.not_mem_nil, or_false] at hgj
        rcases hgj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have h2 : g.1 = w₂.val := by
        rcases List.mem_flatMap.mp hg₂ with ⟨j, _, hgj⟩
        simp only [blockInt, List.mem_cons, List.not_mem_nil, or_false] at hgj
        rcases hgj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      exact Fin.ext (h1.symm.trans h2)

  have hDisj_fII_fInt : List.Disjoint fII fInt := by
    rw [List.disjoint_left]
    intro g hgII hgInt
    have hg_lt := (hfInt_props g hgInt).1
    rw [hfII_eq] at hgII
    rw [hfInt_eq] at hgInt
    rcases List.mem_flatMap.mp hgII with ⟨⟨c, u, v⟩, ht, hg₁⟩
    rcases List.mem_flatMap.mp hgInt with ⟨w, _, hgw⟩
    rcases List.mem_flatMap.mp hgw with ⟨j, _, hg₂⟩
    obtain ⟨hc1, _, _, _, _⟩ := hIdxBounds (c, u, v) ht
    obtain ⟨hlen, _, _, _, hiff⟩ := hFanInt w
    let L := (fanIntC w).length
    have hjV : j.val < (fanIntV w).length := Nat.lt_of_lt_of_eq j.isLt hlen.symm
    have hjnV : (j.val + 1) % L < (fanIntV w).length :=
      Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hlen.symm
    simp only [blockII, List.mem_cons, List.not_mem_nil, or_false] at hg₁
    simp only [blockInt, List.mem_cons, List.not_mem_nil, or_false] at hg₂
    rcases hg₁ with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hg₂ with h | h | h | h | h | h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.2) h
      · nomatch congrArg (fun z => z.2.1) h
      · have h1 := congrArg Prod.fst h
        have h21 := congrArg (fun z => z.2.1) h
        have h22 := congrArg (fun z => z.2.2) h
        dsimp only at h1 h21 h22
        injection h21 with hc _; injection h22 with _ hv
        rw [hGetDFanV w ((j.val + 1) % L) hjnV] at hv
        have hrev : (c, v, u) ∈ idxTris :=
          ((hiff c v w.val).mpr ⟨j, Or.inr ⟨hc, hv, rfl⟩⟩).1 |> fun hm => h1.symm ▸ hm
        exact hNoAnti c u v ht hrev
      · nomatch congrArg (fun z => z.2.1) h
    · dsimp only at hg_lt; omega
    · rcases hg₂ with h | h | h | h | h | h
      · nomatch congrArg (fun z => z.2.1) h
      · have h1 := congrArg Prod.fst h
        have h21 := congrArg (fun z => z.2.1) h
        have h22 := congrArg (fun z => z.2.2) h
        dsimp only at h1 h21 h22
        injection h21 with _ hu; injection h22 with hc _
        rw [hGetDFanV w j.val hjV] at hu
        have hrev : (c, v, u) ∈ idxTris :=
          ((hiff c w.val u).mpr ⟨j, Or.inl ⟨hc, rfl, hu⟩⟩).1 |> fun hm => h1.symm ▸ hm
        exact hNoAnti c u v ht hrev
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.2) h
    · dsimp only at hg_lt; omega
    · rcases hg₂ with h | h | h | h | h | h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.2) h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.1) h
      · nomatch congrArg (fun z => z.2.2) h
    · dsimp only at hg_lt; omega

  have hfInt_mem_out : ∀ (c v : ℕ) (w : Fin centStart), (c, w.val, v) ∈ idxTris →
      (w.val, HSTopKey.edgeD w.val v, HSTopKey.mid c w.val) ∈ fInt := by
    intro c v w ht
    have hne := (hIdxBounds (c, w.val, v) ht).2.2.2.2
    dsimp only at hne
    obtain ⟨hlen, _, _, _, hiff⟩ := hFanInt w
    obtain ⟨j, hj_cases⟩ := (hiff c w.val v).mp ⟨ht, Or.inl rfl⟩
    rcases hj_cases with ⟨rfl, _, rfl⟩ | ⟨_, _, hvw⟩
    · rw [hfInt_eq]
      refine List.mem_flatMap.mpr ⟨w, List.mem_finRange w, List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
      simp only [blockInt, List.mem_cons]
      right; left
      rw [hGetDFanV w j.val (Nat.lt_of_lt_of_eq j.isLt hlen.symm)]
    · exact False.elim (hne hvw.symm)

  have hfInt_mem_in : ∀ (c u : ℕ) (w : Fin centStart), (c, u, w.val) ∈ idxTris →
      (w.val, HSTopKey.mid c w.val, HSTopKey.edgeD w.val u) ∈ fInt := by
    intro c u w ht
    have hne := (hIdxBounds (c, u, w.val) ht).2.2.2.2
    dsimp only at hne
    obtain ⟨hlen, _, _, _, hiff⟩ := hFanInt w
    obtain ⟨j, hj_cases⟩ := (hiff c u w.val).mp ⟨ht, Or.inr rfl⟩
    rcases hj_cases with ⟨_, huw, _⟩ | ⟨hc_eq, hu_eq, _⟩
    · exact False.elim (hne huw)
    · rw [hc_eq, hu_eq, hfInt_eq]
      refine List.mem_flatMap.mpr ⟨w, List.mem_finRange w, List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
      simp only [blockInt, List.mem_cons]
      right; right; right; right; left
      rw [hGetDFanV w ((j.val + 1) % (fanIntC w).length)
        (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hlen.symm)]

  
  let M_pk : Fin M₀ → ℕ :=
    fun k => (hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k).length
  let bdryPk : Fin M₀ → List (ℕ × ℕ) :=
    fun k => (List.range (M_pk k)).map (fun r => (R_pk k + r, R_pk k + (r + 1) % M_pk k))

  have hDirPkBounds : ∀ (k : Fin M₀) (e : ℕ × ℕ), e ∈ dirPk k →
      e.1 < R_pk k + M_pk k ∧ e.2 < R_pk k + M_pk k ∧ e.1 ≠ e.2 := by
    intro k e he
    obtain ⟨_, hTkBnd, _, hDirNe, _, _⟩ := hPocketComb k
    have hne : e.1 ≠ e.2 := hDirNe e he
    rcases List.mem_flatMap.mp he with ⟨tk, htk, hetk⟩
    obtain ⟨hb1, hb2, hb3, _⟩ := hTkBnd tk htk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hetk
    rcases hetk with rfl | rfl | rfl <;> exact ⟨by omega, by omega, hne⟩

  have hfPk_props : ∀ g ∈ fPk, R ≤ g.1 ∧ g.1 < R + M₀ ∧ g.2.1 ≠ g.2.2 := by
    rw [hfPk_eq]
    intro g hg
    rcases List.mem_flatMap.mp hg with ⟨k, _, hgk⟩
    rcases List.mem_map.mp hgk with ⟨e, he, rfl⟩
    obtain ⟨he1, he2, hne⟩ := hDirPkBounds k e he
    have hk := k.isLt
    refine ⟨by omega, by omega, ?_⟩
    intro hmp
    exact hne ((hPkSpec k).1 e.1 e.2 he1 he2 hmp)

  have hfPk_nodup : fPk.Nodup := by
    rw [hfPk_eq]
    refine hFlatMapNodup (List.nodup_finRange M₀) ?_ ?_
    · intro k _
      have hDirNodup := (hPocketComb k).2.2.1
      refine List.Nodup.map_on ?_ hDirNodup
      intro e₁ he₁ e₂ he₂ heq
      obtain ⟨h1a, h1b, _⟩ := hDirPkBounds k e₁ he₁
      obtain ⟨h2a, h2b, _⟩ := hDirPkBounds k e₂ he₂
      have hmp1 := (hPkSpec k).1 e₁.1 e₂.1 h1a h2a (congrArg (fun z => z.2.1) heq)
      have hmp2 := (hPkSpec k).1 e₁.2 e₂.2 h1b h2b (congrArg (fun z => z.2.2) heq)
      exact Prod.ext hmp1 hmp2
    · intro k₁ _ k₂ _ g hg₁ hg₂
      rcases List.mem_map.mp hg₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hg₂ with ⟨_, _, h⟩
      have h1 := congrArg Prod.fst h
      dsimp only at h1
      exact Fin.ext (by omega)

  have hNoSymEdgePk : ∀ u₀ x y : ℕ,
      (u₀, HSTopKey.edgeD x y, HSTopKey.edgeD y x) ∉ fPk := by
    intro u₀ x y hmem
    have hne := (hfPk_props _ hmem).2.2
    dsimp only at hne
    rw [hfPk_eq] at hmem
    rcases List.mem_flatMap.mp hmem with ⟨k, _, hgk⟩
    rcases List.mem_map.mp hgk with ⟨e, he, heq⟩
    obtain ⟨he1, he2, _⟩ := hDirPkBounds k e he
    have hmp1 : mpPk k e.1 = HSTopKey.edgeD x y := congrArg (fun z => z.2.1) heq
    have hmp2 : mpPk k e.2 = HSTopKey.edgeD y x := congrArg (fun z => z.2.2) heq
    dsimp only [mpPk] at hmp1 hmp2
    have hx : x = R + k.val := by
      rcases (hPkSpec k).2.1 e.1 he1 with ⟨r, _, hr⟩ | ⟨m, _, hm⟩ | ⟨x', hx'⟩ | ⟨c, hc⟩
      · rw [hmp1] at hr; nomatch hr
      · rw [hmp1] at hm; nomatch hm
      · rw [hmp1] at hx'; injection hx' with hx1 _
      · rw [hmp1] at hc; nomatch hc
    have hy : y = R + k.val := by
      rcases (hPkSpec k).2.1 e.2 he2 with ⟨r, _, hr⟩ | ⟨m, _, hm⟩ | ⟨y', hy'⟩ | ⟨c, hc⟩
      · rw [hmp2] at hr; nomatch hr
      · rw [hmp2] at hm; nomatch hm
      · rw [hmp2] at hy'; injection hy' with hy1 _
      · rw [hmp2] at hc; nomatch hc
    exact hne (by rw [hx, hy])

  have hBdryPkInNoRev : ∀ (k : Fin M₀) (e₁ e₂ : HSTopKey M₀ M_s),
      (∃ p ∈ bdryPk k, (mpPk k p.1, mpPk k p.2) = (e₁, e₂)) →
      (R + k.val, e₁, e₂) ∈ fPk ∧ (R + k.val, e₂, e₁) ∉ fPk := by
    intro k e₁ e₂ ⟨p, hp_bdry, hp_eq⟩
    have hp_e1 : mpPk k p.1 = e₁ := congrArg Prod.fst hp_eq
    have hp_e2 : mpPk k p.2 = e₂ := congrArg Prod.snd hp_eq
    obtain ⟨hp_dir, hp_noswap⟩ := (hPocketComb k).2.2.2.2.1 p hp_bdry
    obtain ⟨hp1_lt, hp2_lt, _⟩ := hDirPkBounds k p hp_dir
    refine ⟨?_, ?_⟩
    · rw [hfPk_eq]
      refine List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_map.mpr ⟨p, hp_dir, ?_⟩⟩
      rw [hp_e1, hp_e2]
    · intro hrev
      rw [hfPk_eq] at hrev
      rcases List.mem_flatMap.mp hrev with ⟨k', _, hgk'⟩
      rcases List.mem_map.mp hgk' with ⟨q, hq_dir, hq_eq⟩
      have hk_eq : k' = k := by
        have h1 := congrArg Prod.fst hq_eq; dsimp only at h1
        exact Fin.ext (by omega)
      subst hk_eq
      obtain ⟨hq1_lt, hq2_lt, _⟩ := hDirPkBounds k' q hq_dir
      have hq1 : q.1 = p.2 :=
        (hPkSpec k').1 q.1 p.2 hq1_lt hp2_lt ((congrArg (fun z => z.2.1) hq_eq).trans hp_e2.symm)
      have hq2 : q.2 = p.1 :=
        (hPkSpec k').1 q.2 p.1 hq2_lt hp1_lt ((congrArg (fun z => z.2.2) hq_eq).trans hp_e1.symm)
      have hswap : Prod.swap p = q := Prod.ext hq1.symm hq2.symm
      exact hp_noswap (hswap ▸ hq_dir)

  have hPkStarOut : ∀ (c v : ℕ) (k : Fin M₀), (c, R + k.val, v) ∈ idxTris →
      (R + k.val, HSTopKey.edgeD (R + k.val) v, HSTopKey.mid c (R + k.val)) ∈ fPk ∧
      (R + k.val, HSTopKey.mid c (R + k.val), HSTopKey.edgeD (R + k.val) v) ∉ fPk := by
    intro c v k ht
    exact hBdryPkInNoRev k _ _ (((hPkSpec k).2.2 _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, v, ht, rfl⟩)))))

  have hPkStarIn : ∀ (c u : ℕ) (k : Fin M₀), (c, u, R + k.val) ∈ idxTris →
      (R + k.val, HSTopKey.mid c (R + k.val), HSTopKey.edgeD (R + k.val) u) ∈ fPk ∧
      (R + k.val, HSTopKey.edgeD (R + k.val) u, HSTopKey.mid c (R + k.val)) ∉ fPk := by
    intro c u k ht
    exact hBdryPkInNoRev k _ _ (((hPkSpec k).2.2 _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, u, ht, rfl⟩)))))

  have hDisj_fII_fPk : List.Disjoint fII fPk := by
    rw [List.disjoint_left]
    intro g hgII hgPk
    obtain ⟨hgR1, hgR2, _⟩ := hfPk_props g hgPk
    rw [hfII_eq] at hgII
    rcases List.mem_flatMap.mp hgII with ⟨⟨c, u, v⟩, ht, hgt⟩
    obtain ⟨_, hcR, _, _, _⟩ := hIdxBounds (c, u, v) ht
    simp only [blockII, List.mem_cons, List.not_mem_nil, or_false] at hgt
    rcases hgt with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only at hgR1 hgR2
      let k : Fin M₀ := ⟨u - R, by omega⟩
      have hu_eq : R + k.val = u := by dsimp only [k]; omega
      exact (hPkStarOut c v k (hu_eq.symm ▸ ht)).2 (hu_eq.symm ▸ hgPk)
    · dsimp only at hgR1; omega
    · dsimp only at hgR1 hgR2
      let k : Fin M₀ := ⟨v - R, by omega⟩
      have hv_eq : R + k.val = v := by dsimp only [k]; omega
      exact (hPkStarIn c u k (hv_eq.symm ▸ ht)).2 (hv_eq.symm ▸ hgPk)
    · dsimp only at hgR1; omega
    · exact hNoSymEdgePk _ u v hgPk
    · dsimp only at hgR1; omega

  
  have hDisj_Base_Int : List.Disjoint fBase fInt := by
    rw [List.disjoint_left]; intro g h1 h2
    have := (hfBase_props g h1).1; have := (hfInt_props g h2).1; omega
  have hDisj_Base_Pk : List.Disjoint fBase fPk := by
    rw [List.disjoint_left]; intro g h1 h2
    have := (hfBase_props g h1).2.1; have := (hfPk_props g h2).1; omega
  have hDisj_Int_Pk : List.Disjoint fInt fPk := by
    rw [List.disjoint_left]; intro g h1 h2
    have := (hfInt_props g h1).1; have := (hfPk_props g h2).1; omega

  have hf011_nodup : f011.Nodup := by
    rw [hf011_eq]
    have hBI_nodup : (fBase ++ fInt).Nodup :=
      List.Nodup.append hfBase_nodup hfInt_nodup hDisj_Base_Int
    have hBIP_nodup : ((fBase ++ fInt) ++ fPk).Nodup :=
      List.Nodup.append hBI_nodup hfPk_nodup
        (List.disjoint_append_left.mpr ⟨hDisj_Base_Pk, hDisj_Int_Pk⟩)
    exact List.Nodup.append hfII_nodup hBIP_nodup
      (List.disjoint_append_right.mpr
        ⟨List.disjoint_append_right.mpr ⟨hDisj_fII_fBase, hDisj_fII_fInt⟩, hDisj_fII_fPk⟩)

  have hf011_ne : ∀ g ∈ f011, g.2.1 ≠ g.2.2 := by
    intro g hg
    rw [hf011_eq] at hg
    rcases List.mem_append.mp hg with hII | hRest
    · exact hfII_ne g hII
    · rcases List.mem_append.mp hRest with hBI | hPk
      · rcases List.mem_append.mp hBI with hB | hI
        · exact (hfBase_props g hB).2.2
        · exact (hfInt_props g hI).2
      · exact (hfPk_props g hPk).2.2

  
  have hMemII : ∀ g, g ∈ fII → g ∈ f011 := by
    intro g h; rw [hf011_eq]; exact List.mem_append_left _ h
  have hMemBase : ∀ g, g ∈ fBase → g ∈ f011 := by
    intro g h; rw [hf011_eq]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h))
  have hMemInt : ∀ g, g ∈ fInt → g ∈ f011 := by
    intro g h; rw [hf011_eq]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ h))
  have hMemPk : ∀ g, g ∈ fPk → g ∈ f011 := by
    intro g h; rw [hf011_eq]; exact List.mem_append_right _ (List.mem_append_right _ h)

  have hBdryInAndNoRev : ∀ g : ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s,
      hsIsSliceBdry011 R M₀ M_s ownerK firstIdx lastIdx g →
      g ∈ f011 ∧ (g.1, g.2.2, g.2.1) ∉ f011 := by
    intro g hBdry
    rcases hBdry with ⟨m, h_own, rfl⟩ | ⟨k, h_cases⟩
    · 
      let k := ownerK m
      let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
      obtain ⟨hInPk, hNoRevPk⟩ := hBdryPkInNoRev k (HSTopKey.wedge m) (HSTopKey.wedge mp1)
        (((hPkSpec k).2.2 _ _).mpr (Or.inl ⟨m, rfl, h_own, rfl⟩))
      refine ⟨hMemPk _ hInPk, ?_⟩
      intro hRev
      rw [hf011_eq] at hRev
      rcases List.mem_append.mp hRev with hII | hRest
      · exact (hfII_noWedge _ hII mp1).1 rfl
      · rcases List.mem_append.mp hRest with hBI | hP
        · rcases List.mem_append.mp hBI with hB | hI
          · have hlt := (hfBase_props _ hB).2.1; dsimp only at hlt; omega
          · have hlt := (hfInt_props _ hI).1; dsimp only at hlt; omega
        · exact hNoRevPk hP
    · let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      rcases h_cases with rfl | rfl | rfl
      · 
        obtain ⟨hInPk, hNoRevPk⟩ := hBdryPkInNoRev k
          (HSTopKey.wedge (lastIdx k)) (HSTopKey.edgeD (R + k.val) (R + kp1.val))
          (((hPkSpec k).2.2 _ _).mpr (Or.inr (Or.inl rfl)))
        refine ⟨hMemPk _ hInPk, ?_⟩
        intro hRev
        rw [hf011_eq] at hRev
        rcases List.mem_append.mp hRev with hII | hRest
        · exact (hfII_noWedge _ hII (lastIdx k)).2 rfl
        · rcases List.mem_append.mp hRest with hBI | hP
          · rcases List.mem_append.mp hBI with hB | hI
            · have hlt := (hfBase_props _ hB).2.1; dsimp only at hlt; omega
            · have hlt := (hfInt_props _ hI).1; dsimp only at hlt; omega
          · exact hNoRevPk hP
      · 
        obtain ⟨c, hc_mem, _⟩ := (hBdryTwin0 k).1
        have hInII : (R + kp1.val, HSTopKey.edgeD (R + k.val) (R + kp1.val),
            HSTopKey.edgeD (R + kp1.val) (R + k.val)) ∈ fII := by
          rw [hfII_eq]
          refine List.mem_flatMap.mpr ⟨(c, R + k.val, R + kp1.val), hc_mem, ?_⟩
          simp only [blockII, List.mem_cons]
          right; right; right; right; left
          have huf : hsUseDvuCenter R M₀ (R + k.val) (R + kp1.val) = false := hUseFwdFalse k
          rw [huf]
          rfl
        refine ⟨hMemII _ hInII, ?_⟩
        intro hRev
        rw [hf011_eq] at hRev
        rcases List.mem_append.mp hRev with hII | hRest
        · rw [hfII_eq] at hII
          rcases List.mem_flatMap.mp hII with ⟨⟨c', u', v'⟩, ht', hgt'⟩
          have hc'R := (hIdxBounds (c', u', v') ht').2.1
          simp only [blockII, List.mem_cons, List.not_mem_nil, or_false] at hgt'
          rcases hgt' with h | h | h | h | h | h
          · nomatch congrArg (fun z => z.2.1) h
          · nomatch congrArg (fun z => z.2.2) h
          · nomatch congrArg (fun z => z.2.2) h
          · nomatch congrArg (fun z => z.2.1) h
          · have h21 := congrArg (fun z => z.2.1) h; dsimp only at h21
            injection h21 with hu' hv'
            subst hu' hv'
            exact (hBdryTwin0 k).2 c' ht'
          · have h1 := congrArg Prod.fst h; dsimp only at h1 hc'R; omega
        · rcases List.mem_append.mp hRest with hBI | hP
          · rcases List.mem_append.mp hBI with hB | hI
            · have hlt := (hfBase_props _ hB).2.1; dsimp only at hlt; omega
            · have hlt := (hfInt_props _ hI).1; dsimp only at hlt; omega
          · exact hNoSymEdgePk _ _ _ hP
      · 
        let km1_kp1 : Fin M₀ := ⟨(kp1.val + M₀ - 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt kp1.isLt)⟩
        have hkm1_eq : km1_kp1.val = k.val := hModPrevNext k
        obtain ⟨hInPk, hNoRevPk⟩ := hBdryPkInNoRev kp1
          (HSTopKey.edgeD (R + kp1.val) (R + k.val)) (HSTopKey.wedge (firstIdx kp1))
          (((hPkSpec kp1).2.2 _ _).mpr (Or.inr (Or.inr (Or.inl (by
            change _ = (HSTopKey.edgeD (R + kp1.val) (R + km1_kp1.val), HSTopKey.wedge (firstIdx kp1))
            rw [hkm1_eq])))))
        refine ⟨hMemPk _ hInPk, ?_⟩
        intro hRev
        rw [hf011_eq] at hRev
        rcases List.mem_append.mp hRev with hII | hRest
        · exact (hfII_noWedge _ hII (firstIdx kp1)).1 rfl
        · rcases List.mem_append.mp hRest with hBI | hP
          · rcases List.mem_append.mp hBI with hB | hI
            · have hlt := (hfBase_props _ hB).2.1; dsimp only at hlt; omega
            · have hlt := (hfInt_props _ hI).1; dsimp only at hlt; omega
          · exact hNoRevPk hP

  
  have hII_e1_mem : ∀ c u v : ℕ, (c, u, v) ∈ idxTris →
      (u, HSTopKey.mid c u, HSTopKey.edgeD u v) ∈ fII := by
    intro c u v ht
    rw [hfII_eq]
    exact List.mem_flatMap.mpr ⟨(c, u, v), ht, by simp [blockII]⟩

  have hII_e3_mem : ∀ c u v : ℕ, (c, u, v) ∈ idxTris →
      (v, HSTopKey.edgeD v u, HSTopKey.mid c v) ∈ fII := by
    intro c u v ht
    rw [hfII_eq]
    exact List.mem_flatMap.mpr ⟨(c, u, v), ht, by simp [blockII]⟩

  have hTwinOfNotBdry : ∀ g ∈ f011,
      ¬ hsIsSliceBdry011 R M₀ M_s ownerK firstIdx lastIdx g →
      (g.1, g.2.2, g.2.1) ∈ f011 := by
    intro g hg hNotBdry
    rw [hf011_eq] at hg
    rcases List.mem_append.mp hg with hII | hRest
    · 
      rw [hfII_eq] at hII
      rcases List.mem_flatMap.mp hII with ⟨⟨c, u, v⟩, ht, hgt⟩
      obtain ⟨_, _, huBnd, hvBnd, huv⟩ := hIdxBounds (c, u, v) ht
      dsimp only at huBnd hvBnd huv
      simp only [blockII, List.mem_cons, List.not_mem_nil, or_false] at hgt
      rcases hgt with rfl | rfl | rfl | rfl | rfl | rfl
      · 
        rcases huBnd with huInt | ⟨huR1, huR2⟩
        · exact hMemInt _ (hfInt_mem_out c v ⟨u, huInt⟩ ht)
        · let k : Fin M₀ := ⟨u - R, by omega⟩
          have hu_eq : R + k.val = u := by dsimp only [k]; omega
          exact hMemPk _ (hu_eq ▸ (hPkStarOut c v k (hu_eq.symm ▸ ht)).1)
      · 
        apply hMemBase; rw [hfBase_eq]
        exact List.mem_flatMap.mpr ⟨(c, u, v), ht, by simp [blockBase]⟩
      · 
        rcases hvBnd with hvInt | ⟨hvR1, hvR2⟩
        · exact hMemInt _ (hfInt_mem_in c u ⟨v, hvInt⟩ ht)
        · let k : Fin M₀ := ⟨v - R, by omega⟩
          have hv_eq : R + k.val = v := by dsimp only [k]; omega
          exact hMemPk _ (hv_eq ▸ (hPkStarIn c u k (hv_eq.symm ▸ ht)).1)
      · 
        apply hMemBase; rw [hfBase_eq]
        exact List.mem_flatMap.mpr ⟨(c, u, v), ht, by simp [blockBase]⟩
      · 
        by_cases hFwd : ∃ k : Fin M₀, u = R + k.val ∧ v = R + (k.val + 1) % M₀
        · rcases hFwd with ⟨k, rfl, rfl⟩
          exfalso
          apply hNotBdry
          right
          refine ⟨k, Or.inr (Or.inl ?_)⟩
          have huf : hsUseDvuCenter R M₀ (R + k.val) (R + (k.val + 1) % M₀) = false :=
            hUseFwdFalse k
          dsimp only
          rw [huf]
          rfl
        · obtain ⟨c', ht', _⟩ := hIntTwin0 c u v ht hFwd
          apply hMemII
          rw [hfII_eq]
          refine List.mem_flatMap.mpr ⟨(c', v, u), ht', ?_⟩
          simp only [blockII, List.mem_cons]
          right; right; right; right; left
          rw [hUseAnti u v huv]
          cases hsUseDvuCenter R M₀ u v <;> rfl
      · 
        apply hMemBase; rw [hfBase_eq]
        exact List.mem_flatMap.mpr ⟨(c, u, v), ht, by simp [blockBase]⟩
    · rcases List.mem_append.mp hRest with hBI | hPk
      · rcases List.mem_append.mp hBI with hB | hI
        · 
          rw [hfBase_eq] at hB
          rcases List.mem_flatMap.mp hB with ⟨⟨c, u, v⟩, ht, hgt⟩
          simp only [blockBase, List.mem_cons, List.not_mem_nil, or_false] at hgt
          rcases hgt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · obtain ⟨y, hy⟩ := hSpkExPrev c u v ht
            apply hMemBase; rw [hfBase_eq]
            exact List.mem_flatMap.mpr ⟨(c, y, u), hy, by simp [blockBase]⟩
          · apply hMemII; rw [hfII_eq]
            exact List.mem_flatMap.mpr ⟨(c, u, v), ht, by simp [blockII]⟩
          · apply hMemBase; rw [hfBase_eq]
            exact List.mem_flatMap.mpr ⟨(c, u, v), ht, by simp [blockBase]⟩
          · apply hMemBase; rw [hfBase_eq]
            exact List.mem_flatMap.mpr ⟨(c, u, v), ht, by simp [blockBase]⟩
          · apply hMemII; rw [hfII_eq]
            exact List.mem_flatMap.mpr ⟨(c, u, v), ht, by simp [blockII]⟩
          · obtain ⟨z, hz⟩ := hSpkExNext c u v ht
            apply hMemBase; rw [hfBase_eq]
            exact List.mem_flatMap.mpr ⟨(c, v, z), hz, by simp [blockBase]⟩
          · apply hMemBase; rw [hfBase_eq]
            exact List.mem_flatMap.mpr ⟨(c, u, v), ht, by simp [blockBase]⟩
          · apply hMemII; rw [hfII_eq]
            exact List.mem_flatMap.mpr ⟨(c, u, v), ht, by simp [blockII]⟩
          · apply hMemBase; rw [hfBase_eq]
            exact List.mem_flatMap.mpr ⟨(c, u, v), ht, by simp [blockBase]⟩
        · 
          rw [hfInt_eq] at hI
          rcases List.mem_flatMap.mp hI with ⟨w, _, hgw⟩
          rcases List.mem_flatMap.mp hgw with ⟨j, _, hgj⟩
          obtain ⟨hlen, hL3, _, _, hiff⟩ := hFanInt w
          let L := (fanIntC w).length
          have hjV : j.val < (fanIntV w).length := Nat.lt_of_lt_of_eq j.isLt hlen.symm
          have hjnV : (j.val + 1) % L < (fanIntV w).length :=
            Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hlen.symm
          simp only [blockInt, List.mem_cons, List.not_mem_nil, or_false] at hgj
          rcases hgj with rfl | rfl | rfl | rfl | rfl | rfl
          · 
            let jm1 : Fin L := ⟨(j.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
            have hjm1_succ : (jm1.val + 1) % L = j.val := hModNextPrev hL3 j
            apply hMemInt; rw [hfInt_eq]
            refine List.mem_flatMap.mpr ⟨w, List.mem_finRange w,
              List.mem_flatMap.mpr ⟨jm1, List.mem_finRange jm1, ?_⟩⟩
            simp only [blockInt, List.mem_cons]
            right; right; right; right; right; left
            rw [hjm1_succ]
          · 
            have hcwx : ((fanIntC w)[j.val]'j.isLt, w.val, (fanIntV w)[j.val]'hjV) ∈ idxTris :=
              ((hiff _ _ _).mpr ⟨j, Or.inl ⟨rfl, rfl, rfl⟩⟩).1
            apply hMemII
            dsimp only
            rw [hGetDFanV w j.val hjV]
            exact hII_e1_mem _ _ _ hcwx
          · 
            apply hMemInt; rw [hfInt_eq]
            exact List.mem_flatMap.mpr ⟨w, List.mem_finRange w,
              List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp [blockInt]⟩⟩
          · 
            apply hMemInt; rw [hfInt_eq]
            exact List.mem_flatMap.mpr ⟨w, List.mem_finRange w,
              List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp [blockInt]⟩⟩
          · 
            have hcyw : ((fanIntC w)[j.val]'j.isLt, (fanIntV w)[(j.val + 1) % L]'hjnV, w.val) ∈ idxTris :=
              ((hiff _ _ _).mpr ⟨j, Or.inr ⟨rfl, rfl, rfl⟩⟩).1
            apply hMemII
            dsimp only
            rw [hGetDFanV w ((j.val + 1) % L) hjnV]
            exact hII_e3_mem _ _ _ hcyw
          · 
            let jp1 : Fin L := ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩
            apply hMemInt; rw [hfInt_eq]
            refine List.mem_flatMap.mpr ⟨w, List.mem_finRange w,
              List.mem_flatMap.mpr ⟨jp1, List.mem_finRange jp1, ?_⟩⟩
            simp only [blockInt, List.mem_cons]
            left
            rfl
      · 
        rw [hfPk_eq] at hPk
        rcases List.mem_flatMap.mp hPk with ⟨k, _, hgk⟩
        rcases List.mem_map.mp hgk with ⟨e, he_dir, rfl⟩
        by_cases he_bdry : e ∈ bdryPk k
        · rcases ((hPkSpec k).2.2 (mpPk k e.1) (mpPk k e.2)).mp ⟨e, he_bdry, rfl⟩ with
            ⟨m, h_mk, h_own, h_eq⟩ | h_eq | h_eq | ⟨c, v, ht, h_eq⟩ | ⟨c, u, ht, h_eq⟩
          · exfalso
            apply hNotBdry
            left
            refine ⟨m, h_own, ?_⟩
            have h1 := congrArg Prod.fst h_eq; have h2 := congrArg Prod.snd h_eq
            dsimp only at h1 h2 ⊢
            rw [h_mk, h1, h2]
          · exfalso
            apply hNotBdry
            right
            refine ⟨k, Or.inl ?_⟩
            have h1 := congrArg Prod.fst h_eq; have h2 := congrArg Prod.snd h_eq
            dsimp only at h1 h2 ⊢
            rw [h1, h2]
          · exfalso
            apply hNotBdry
            right
            let km1 : Fin M₀ := ⟨(k.val + M₀ - 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
            have hkp1_val : (km1.val + 1) % M₀ = k.val := hModNextPrev hM0 k
            have hkp1_km1 : ⟨(km1.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt km1.isLt)⟩ = k :=
              Fin.ext hkp1_val
            refine ⟨km1, Or.inr (Or.inr ?_)⟩
            have h1 := congrArg Prod.fst h_eq; have h2 := congrArg Prod.snd h_eq
            dsimp only at h1 h2 ⊢
            rw [hkp1_km1, hkp1_val, h1, h2]
          · have h1 := congrArg Prod.fst h_eq; have h2 := congrArg Prod.snd h_eq
            dsimp only at h1 h2 ⊢
            rw [h1, h2]
            exact hMemII _ (hII_e1_mem c (R + k.val) v ht)
          · have h1 := congrArg Prod.fst h_eq; have h2 := congrArg Prod.snd h_eq
            dsimp only at h1 h2 ⊢
            rw [h1, h2]
            exact hMemII _ (hII_e3_mem c u (R + k.val) ht)
        · have hswap_dir : Prod.swap e ∈ dirPk k :=
            (hPocketComb k).2.2.2.2.2 e he_dir he_bdry
          apply hMemPk
          rw [hfPk_eq]
          exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
            List.mem_map.mpr ⟨Prod.swap e, hswap_dir, rfl⟩⟩

  refine ⟨hf011_nodup, hf011_ne, fun g hg => (hBdryInAndNoRev g hg).1, fun g hg => ⟨?_, ?_⟩⟩
  · intro hBdry
    exact (hBdryInAndNoRev g hBdry).2
  · intro hNotMem
    by_contra hNotBdry
    exact hNotMem (hTwinOfNotBdry g hg hNotBdry)


theorem half_slab_top_key_lid_and_face_twins : ∀ (R M₀ M_s centStart : ℕ) (idxTris : List (ℕ × ℕ × ℕ))
      (ownerK : Fin M_s → Fin M₀) (firstIdx lastIdx : Fin M₀ → Fin M_s)
      (fanIntV fanIntC : Fin centStart → List ℕ)
      (fanBdryV fanBdryC : Fin M₀ → List ℕ)
      (R_pk : Fin M₀ → ℕ) (idxTris_pk : Fin M₀ → List (ℕ × ℕ × ℕ)),
      3 ≤ M₀ →
      M₀ ≤ M_s →
      centStart < R →
      idxTris ≠ [] →
      idxTris.Nodup →
      (∀ t ∈ idxTris,
        centStart ≤ t.1 ∧ t.1 < R ∧
        (t.2.1 < centStart ∨ (R ≤ t.2.1 ∧ t.2.1 < R + M₀)) ∧
        (t.2.2 < centStart ∨ (R ≤ t.2.2 ∧ t.2.2 < R + M₀)) ∧
        t.2.1 ≠ t.2.2) →
      (∀ k : Fin M₀,
        (∃! c : ℕ, (c, R + k.val, R + (k.val + 1) % M₀) ∈ idxTris) ∧
        ∀ c : ℕ, (c, R + (k.val + 1) % M₀, R + k.val) ∉ idxTris) →
      (∀ c u v : ℕ, (c, u, v) ∈ idxTris →
        (¬ ∃ k : Fin M₀, u = R + k.val ∧ v = R + (k.val + 1) % M₀) →
        ∃! c' : ℕ, (c', v, u) ∈ idxTris) →
      (∀ c u v₁ v₂ : ℕ, (c, u, v₁) ∈ idxTris → (c, u, v₂) ∈ idxTris → v₁ = v₂) →
      (∀ c u₁ u₂ v : ℕ, (c, u₁, v) ∈ idxTris → (c, u₂, v) ∈ idxTris → u₁ = u₂) →
      (∀ c u v : ℕ, (c, u, v) ∈ idxTris → ∃ y : ℕ, (c, y, u) ∈ idxTris) →
      (∀ c y u : ℕ, (c, y, u) ∈ idxTris → ∃ v : ℕ, (c, u, v) ∈ idxTris) →
      (∀ c u v : ℕ, (c, u, v) ∈ idxTris → (c, v, u) ∉ idxTris) →
      (∀ c₁ c₂ u v : ℕ, (c₁, u, v) ∈ idxTris → (c₂, u, v) ∈ idxTris → c₁ = c₂) →
      (∀ w : Fin centStart,
        let fanV := fanIntV w
        let fanC := fanIntC w
        ∃ hlen : fanV.length = fanC.length,
          3 ≤ fanC.length ∧ fanV.Nodup ∧ fanC.Nodup ∧
          ∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = w.val ∨ b = w.val)) ↔
            ∃ j : Fin fanC.length,
              let x := fanV[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm)
              let y := fanV[(j.val + 1) % fanC.length]'(Nat.lt_of_lt_of_eq
                (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hlen.symm)
              let cj := fanC[j.val]'j.isLt
              (c = cj ∧ a = w.val ∧ b = x) ∨ (c = cj ∧ a = y ∧ b = w.val)) →
      (∀ k : Fin M₀,
        let fanV := fanBdryV k
        let fanC := fanBdryC k
        ∃ hlen : fanV.length = fanC.length + 1,
          1 ≤ fanC.length ∧ fanV.Nodup ∧ fanC.Nodup ∧
          fanV[0]'(Nat.lt_of_lt_of_eq (Nat.zero_lt_succ _) hlen.symm) =
            R + (k.val + 1) % M₀ ∧
          fanV[fanC.length]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hlen.symm) =
            R + (k.val + M₀ - 1) % M₀ ∧
          ∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = R + k.val ∨ b = R + k.val)) ↔
            ∃ j : Fin fanC.length,
              let x := fanV[j.val]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j.isLt) hlen.symm)
              let y := fanV[j.val + 1]'(Nat.lt_of_lt_of_eq (Nat.succ_lt_succ j.isLt) hlen.symm)
              let cj := fanC[j.val]'j.isLt
              (c = cj ∧ a = R + k.val ∧ b = x) ∨ (c = cj ∧ a = y ∧ b = R + k.val)) →
      (∀ k : Fin M₀,
        (firstIdx k).val ≤ (lastIdx k).val ∧
        (∀ m : Fin M_s, ownerK m = k ↔ (firstIdx k).val ≤ m.val ∧ m.val ≤ (lastIdx k).val)) →
      (∀ m : Fin M_s,
        let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
        let k := ownerK m
        (ownerK m = ownerK mp1 → m.val < (lastIdx k).val ∧ mp1.val = m.val + 1) ∧
        (ownerK m ≠ ownerK mp1 →
          m = lastIdx k ∧
          mp1 = firstIdx ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩)) →
      (∀ k : Fin M₀,
        let M_pk := (hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k).length
        let dir_pk := (idxTris_pk k).flatMap (fun tk =>
          [(tk.1, tk.2.1), (tk.2.1, tk.2.2), (tk.2.2, tk.1)])
        let bdry_pk := (List.range M_pk).map (fun r => (R_pk k + r, R_pk k + (r + 1) % M_pk))
        idxTris_pk k ≠ [] ∧
        (∀ tk ∈ idxTris_pk k,
          tk.1 < R_pk k ∧ tk.2.1 < R_pk k + M_pk ∧ tk.2.2 < R_pk k + M_pk ∧ tk.2.1 ≠ tk.2.2) ∧
        dir_pk.Nodup ∧
        (∀ e ∈ dir_pk, e.1 ≠ e.2) ∧
        (∀ e ∈ bdry_pk, e ∈ dir_pk ∧ Prod.swap e ∉ dir_pk) ∧
        (∀ e ∈ dir_pk, e ∉ bdry_pk → Prod.swap e ∈ dir_pk)) →
      (let activeV0 := (idxTris.flatMap (fun t => [t.1, t.2.1, t.2.2])).dedup
       let rI := hsRawTetsI R M₀ M_s idxTris
       let rII := hsRawTetsII R M₀ M_s idxTris
       let rIII := hsRawTetsIII R M₀ M_s centStart idxTris firstIdx lastIdx
         fanIntV fanIntC fanBdryV fanBdryC R_pk idxTris_pk
       let activeV1 := (rIII.flatMap (fun q => [q.2.1, q.2.2.1, q.2.2.2])).dedup
       let bdry1 := hsBdryKeys1 R M₀ M_s ownerK
       let bdryPairs := hsRawBdryPairs R M₀ M_s ownerK
       let rawTopEdges := rIII.flatMap (fun q =>
         [(q.2.1, q.2.2.1), (q.2.2.1, q.2.2.2), (q.2.2.2, q.2.1)])
       let f001 := hsFaces001 rI rII
       let f011 := hsFaces011 rII rIII
       (∀ q ∈ rI,
         q.1 ∈ activeV0 ∧ q.2.1 ∈ activeV0 ∧ q.2.2.1 ∈ activeV0 ∧ q.2.2.2 ∈ activeV1) ∧
       (∀ q ∈ rII,
         q.1 ∈ activeV0 ∧ q.2.1 ∈ activeV0 ∧ q.2.2.1 ∈ activeV1 ∧ q.2.2.2 ∈ activeV1) ∧
       (∀ q ∈ rIII,
         q.1 ∈ activeV0 ∧ q.2.1 ∈ activeV1 ∧ q.2.2.1 ∈ activeV1 ∧ q.2.2.2 ∈ activeV1) ∧
       (∀ k1 ∈ bdry1, k1 ∈ activeV1) ∧
       (∀ p ∈ bdryPairs, p.1 ∈ activeV0 ∧ p.2 ∈ activeV1) ∧
       bdry1.Nodup ∧
       3 ≤ bdry1.length ∧
       rawTopEdges.Nodup ∧
       (∀ e ∈ rawTopEdges, e.1 ≠ e.2) ∧
       (let rawBdryEdges1 := (List.finRange bdry1.length).map (fun r =>
          (bdry1[r.val]'r.isLt,
           bdry1[(r.val + 1) % bdry1.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))))
        (∀ e ∈ rawBdryEdges1, e ∈ rawTopEdges) ∧
        (∀ e ∈ rawTopEdges, (e ∈ rawBdryEdges1 ↔ Prod.swap e ∉ rawTopEdges))) ∧
       rII.Nodup ∧
       bdryPairs.Nodup ∧
       3 ≤ bdryPairs.length ∧
       f001.Nodup ∧
       f011.Nodup ∧
       (∀ f ∈ f001, f.1 ≠ f.2.1) ∧
       (∀ g ∈ f011, g.2.1 ≠ g.2.2) ∧
       (∀ q ∈ rII, q.2.2.1 ≠ q.2.2.2) ∧
       (∀ q₁ ∈ rII, ∀ q₂ ∈ rII, q₁.1 ≠ q₂.2.1) ∧
       (let rawBdryPairEdges := (List.finRange bdryPairs.length).map (fun r =>
          (bdryPairs[r.val]'r.isLt,
           bdryPairs[(r.val + 1) % bdryPairs.length]'(Nat.mod_lt _
             (Nat.zero_lt_of_lt r.isLt))))
        (∀ e ∈ rawBdryPairEdges,
          (∃ f ∈ f001, e = ((f.1, f.2.2), (f.2.1, f.2.2))) ∨
          (∃ g ∈ f011, e = ((g.1, g.2.1), (g.1, g.2.2)))) ∧
        (∀ f ∈ f001,
          (((f.1, f.2.2), (f.2.1, f.2.2)) ∈ rawBdryPairEdges ↔ (f.2.1, f.1, f.2.2) ∉ f001)) ∧
        (∀ g ∈ f011,
          (((g.1, g.2.1), (g.1, g.2.2)) ∈ rawBdryPairEdges ↔ (g.1, g.2.2, g.2.1) ∉ f011)))) :=
by
  intro R M₀ M_s centStart idxTris ownerK firstIdx lastIdx
    fanIntV fanIntC fanBdryV fanBdryC R_pk idxTris_pk
    hM0_ge3 hM0_le_Ms hCentLtR _hIdxNe hIdxNodup hIdxBounds
    hBdryTwin0 hIntTwin0 hSpkOut hSpkIn hSpkExPrev hSpkExNext
    hNoAnti hCentUniq hFanInt hFanBdry hBlockChar hBlockTrans hPocketComb
    activeV0 rI rII rIII activeV1 bdry1 bdryPairs rawTopEdges f001 f011

  have hBaseNe : ∀ t ∈ idxTris, t.2.1 ≠ t.2.2 :=
    fun t ht => (hIdxBounds t ht).2.2.2.2

  obtain ⟨hBdry1Nodup, hBdry1Ge3, hBdryPairsNodup, hBdryPairsGe3,
    hBdryPairsMem, hBdryEdges1Iff, hBdryPairEdgesIff, hPkSpec⟩ :=
    hs_bdry_and_pocket_key_chains R M₀ M_s idxTris ownerK firstIdx lastIdx
      fanBdryV fanBdryC R_pk hM0_ge3 hM0_le_Ms hBaseNe hFanBdry hBlockChar hBlockTrans

  obtain ⟨hrIINodup, hrIITopNe, hrIITierNe, hf001Nodup, hf001Ne,
    hf001FwdIn, hf001TwinIff⟩ :=
    hs_rII_and_f001_nodup_and_twins R M₀ M_s centStart idxTris
      hM0_ge3 hCentLtR hIdxNodup hIdxBounds hBdryTwin0 hIntTwin0
      hSpkOut hSpkIn hSpkExPrev hSpkExNext hNoAnti hCentUniq

  obtain ⟨hTopNodup, hTopNe, hTopBdryIn, hTopTwinIff⟩ :=
    hs_lid_top_edges_nodup_and_twins R M₀ M_s centStart idxTris ownerK firstIdx lastIdx
      fanIntV fanIntC fanBdryV fanBdryC R_pk idxTris_pk
      hM0_ge3 hCentLtR hIdxNodup hIdxBounds hBdryTwin0 hIntTwin0
      hSpkOut hSpkIn hSpkExPrev hSpkExNext hNoAnti hCentUniq
      hFanInt hPocketComb hPkSpec

  obtain ⟨hf011Nodup, hf011Ne, hf011BdryIn, hf011TwinIff⟩ :=
    hs_faces011_nodup_and_twins R M₀ M_s centStart idxTris ownerK firstIdx lastIdx
      fanIntV fanIntC fanBdryV fanBdryC R_pk idxTris_pk
      hM0_ge3 hCentLtR hIdxNodup hIdxBounds hBdryTwin0 hIntTwin0
      hSpkOut hSpkIn hSpkExPrev hSpkExNext hNoAnti hCentUniq
      hFanInt hPocketComb hPkSpec

  have hTriV0 : ∀ {t : ℕ × ℕ × ℕ}, t ∈ idxTris →
      t.1 ∈ activeV0 ∧ t.2.1 ∈ activeV0 ∧ t.2.2 ∈ activeV0 := by
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)
    · exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)
    · exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)

  have hBdryV0 : ∀ k : Fin M₀, R + k.val ∈ activeV0 := by
    intro k
    obtain ⟨c, hc, _⟩ := (hBdryTwin0 k).1
    exact (hTriV0 hc).2.1

  have hIntV0 : ∀ w : Fin centStart, w.val ∈ activeV0 := by
    intro w
    obtain ⟨hlen, hlen3, _, _, hiff⟩ := hFanInt w
    let j₀ : Fin (fanIntC w).length := ⟨0, by omega⟩
    let x₀ : ℕ := (fanIntV w)[0]'(Nat.lt_of_lt_of_eq j₀.isLt hlen.symm)
    let c₀ : ℕ := (fanIntC w)[0]'j₀.isLt
    have hmem : (c₀, w.val, x₀) ∈ idxTris :=
      ((hiff c₀ w.val x₀).mpr ⟨j₀, Or.inl ⟨rfl, rfl, rfl⟩⟩).1
    exact (hTriV0 hmem).2.1

  have hRIIITop : ∀ {q : ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s × HSTopKey M₀ M_s},
      q ∈ rIII → q.2.1 ∈ activeV1 ∧ q.2.2.1 ∈ activeV1 ∧ q.2.2.2 ∈ activeV1 := by
    intro q hq
    refine ⟨?_, ?_, ?_⟩
    · exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)
    · exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)
    · exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)

  have hBaseTopV1 : ∀ {t : ℕ × ℕ × ℕ}, t ∈ idxTris →
      HSTopKey.mid t.1 t.2.1 ∈ activeV1 ∧
      HSTopKey.mid t.1 t.2.2 ∈ activeV1 ∧
      HSTopKey.edgeD t.2.1 t.2.2 ∈ activeV1 ∧
      HSTopKey.edgeD t.2.2 t.2.1 ∈ activeV1 := by
    intro t ht
    have hq1 : (t.1, HSTopKey.cent t.1, HSTopKey.mid t.1 t.2.1, HSTopKey.edgeD t.2.1 t.2.2) ∈ rIII := by
      dsimp only [rIII, hsRawTetsIII]
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨t, ht, by simp⟩))
    have hq2 : (t.1, HSTopKey.cent t.1, HSTopKey.edgeD t.2.2 t.2.1, HSTopKey.mid t.1 t.2.2) ∈ rIII := by
      dsimp only [rIII, hsRawTetsIII]
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨t, ht, by simp⟩))
    exact ⟨(hRIIITop hq1).2.1, (hRIIITop hq2).2.2, (hRIIITop hq1).2.2, (hRIIITop hq2).2.1⟩

  have hActI : ∀ q ∈ rI,
      q.1 ∈ activeV0 ∧ q.2.1 ∈ activeV0 ∧ q.2.2.1 ∈ activeV0 ∧ q.2.2.2 ∈ activeV1 := by
    intro q hq
    dsimp only [rI, hsRawTetsI] at hq
    rcases List.mem_map.mp hq with ⟨t, ht, hqt⟩
    obtain ⟨hv1, hv2, hv3⟩ := hTriV0 ht
    obtain ⟨_, _, he12, he21⟩ := hBaseTopV1 ht
    split_ifs at hqt
    · subst hqt; exact ⟨hv1, hv2, hv3, he21⟩
    · subst hqt; exact ⟨hv1, hv2, hv3, he12⟩

  have hActII : ∀ q ∈ rII,
      q.1 ∈ activeV0 ∧ q.2.1 ∈ activeV0 ∧ q.2.2.1 ∈ activeV1 ∧ q.2.2.2 ∈ activeV1 := by
    intro q hq
    dsimp only [rII, hsRawTetsII] at hq
    rcases List.mem_flatMap.mp hq with ⟨t, ht, hqt⟩
    obtain ⟨hv1, hv2, hv3⟩ := hTriV0 ht
    obtain ⟨hm1, hm2, he12, he21⟩ := hBaseTopV1 ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqt
    rcases hqt with rfl | rfl | hcent
    · exact ⟨hv1, hv2, he12, hm1⟩
    · exact ⟨hv1, hv3, hm2, he21⟩
    · split_ifs at hcent
      · subst hcent; exact ⟨hv1, hv2, he21, he12⟩
      · subst hcent; exact ⟨hv1, hv3, he21, he12⟩

  have hActIII : ∀ q ∈ rIII,
      q.1 ∈ activeV0 ∧ q.2.1 ∈ activeV1 ∧ q.2.2.1 ∈ activeV1 ∧ q.2.2.2 ∈ activeV1 := by
    intro q hq
    obtain ⟨ha2, ha3, ha4⟩ := hRIIITop hq
    refine ⟨?_, ha2, ha3, ha4⟩
    dsimp only [rIII, hsRawTetsIII] at hq
    rcases List.mem_append.mp hq with hq12 | hq3
    · rcases List.mem_append.mp hq12 with hq1 | hq2
      · rcases List.mem_flatMap.mp hq1 with ⟨t, ht, hqt⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqt
        rcases hqt with rfl | rfl | rfl <;> exact (hTriV0 ht).1
      · rcases List.mem_flatMap.mp hq2 with ⟨w, _, hqw⟩
        rcases List.mem_flatMap.mp hqw with ⟨j, _, hqj⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqj
        rcases hqj with rfl | rfl <;> exact hIntV0 w
    · rcases List.mem_flatMap.mp hq3 with ⟨k, _, hqk⟩
      rcases List.mem_map.mp hqk with ⟨tk, _, rfl⟩
      exact hBdryV0 k

  let rawBdryEdges1 := (List.finRange bdry1.length).map (fun r =>
    (bdry1[r.val]'r.isLt,
     bdry1[(r.val + 1) % bdry1.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))))
  have hBdry1SubTop : ∀ e ∈ rawBdryEdges1, e ∈ rawTopEdges :=
    fun e he => hTopBdryIn e ((hBdryEdges1Iff e).mp he)
  have hTopTwinChar : ∀ e ∈ rawTopEdges, (e ∈ rawBdryEdges1 ↔ Prod.swap e ∉ rawTopEdges) := by
    intro e he
    rw [hBdryEdges1Iff e]
    exact hTopTwinIff e he

  have hActBdry1 : ∀ k1 ∈ bdry1, k1 ∈ activeV1 := by
    intro k1 hk1
    rcases List.mem_iff_getElem.mp hk1 with ⟨i, hi, rfl⟩
    let r : Fin bdry1.length := ⟨i, hi⟩
    let e := (bdry1[r.val]'r.isLt,
      bdry1[(r.val + 1) % bdry1.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))
    have he_bdry : e ∈ rawBdryEdges1 :=
      List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
    have he_top : e ∈ rawTopEdges := hBdry1SubTop e he_bdry
    dsimp only [rawTopEdges] at he_top
    rcases List.mem_flatMap.mp he_top with ⟨q, hq, hqe⟩
    obtain ⟨ha2, ha3, ha4⟩ := hRIIITop hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
    rcases hqe with h1 | h2 | h3
    · have hfst := congrArg Prod.fst h1; dsimp only [e, r] at hfst; rw [hfst]; exact ha2
    · have hfst := congrArg Prod.fst h2; dsimp only [e, r] at hfst; rw [hfst]; exact ha3
    · have hfst := congrArg Prod.fst h3; dsimp only [e, r] at hfst; rw [hfst]; exact ha4

  have hActBdryPairs : ∀ p ∈ bdryPairs, p.1 ∈ activeV0 ∧ p.2 ∈ activeV1 := by
    intro p hp
    obtain ⟨⟨k, hk⟩, hp2⟩ := hBdryPairsMem p hp
    exact ⟨hk ▸ hBdryV0 k, hActBdry1 p.2 hp2⟩

  let rawBdryPairEdges := (List.finRange bdryPairs.length).map (fun r =>
    (bdryPairs[r.val]'r.isLt,
     bdryPairs[(r.val + 1) % bdryPairs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))))
  have hBdrySlInFaces : ∀ e ∈ rawBdryPairEdges,
      (∃ f ∈ f001, e = ((f.1, f.2.2), (f.2.1, f.2.2))) ∨
      (∃ g ∈ f011, e = ((g.1, g.2.1), (g.1, g.2.2))) := by
    intro e he
    rcases (hBdryPairEdgesIff e).mp he with ⟨k, rfl⟩ | ⟨g, hg, rfl⟩
    · left
      exact ⟨(R + k.val, R + (k.val + 1) % M₀,
        HSTopKey.edgeD (R + k.val) (R + (k.val + 1) % M₀)), hf001FwdIn k, rfl⟩
    · right
      exact ⟨g, hf011BdryIn g hg, rfl⟩

  have hf001Twin : ∀ f ∈ f001,
      (((f.1, f.2.2), (f.2.1, f.2.2)) ∈ rawBdryPairEdges ↔ (f.2.1, f.1, f.2.2) ∉ f001) := by
    intro f hf
    rw [hBdryPairEdgesIff, hf001TwinIff f hf]
    constructor
    · rintro (⟨k, hk⟩ | ⟨g, _, hg⟩)
      · refine ⟨k, ?_⟩
        exact Prod.ext (congrArg (fun x => x.1.1) hk)
          (Prod.ext (congrArg (fun x => x.2.1) hk) (congrArg (fun x => x.1.2) hk))
      · have h1 : f.1 = g.1 := congrArg (fun x => x.1.1) hg
        have h2 : f.2.1 = g.1 := congrArg (fun x => x.2.1) hg
        exact False.elim (hf001Ne f hf (h1.trans h2.symm))
    · rintro ⟨k, rfl⟩
      left
      exact ⟨k, rfl⟩

  have hf011Twin : ∀ g ∈ f011,
      (((g.1, g.2.1), (g.1, g.2.2)) ∈ rawBdryPairEdges ↔ (g.1, g.2.2, g.2.1) ∉ f011) := by
    intro g hg
    rw [hBdryPairEdgesIff, ← hf011TwinIff g hg]
    constructor
    · rintro (⟨k, hk⟩ | ⟨g', hg', heq⟩)
      · have h1 : g.2.1 = HSTopKey.edgeD (R + k.val) (R + (k.val + 1) % M₀) :=
          congrArg (fun x => x.1.2) hk
        have h2 : g.2.2 = HSTopKey.edgeD (R + k.val) (R + (k.val + 1) % M₀) :=
          congrArg (fun x => x.2.2) hk
        exact False.elim (hf011Ne g hg (h1.trans h2.symm))
      · have hg_eq : g = g' := Prod.ext (congrArg (fun x => x.1.1) heq)
          (Prod.ext (congrArg (fun x => x.1.2) heq) (congrArg (fun x => x.2.2) heq))
        exact hg_eq ▸ hg'
    · intro hBdry
      right
      exact ⟨g, hBdry, rfl⟩

  exact ⟨hActI, hActII, hActIII, hActBdry1, hActBdryPairs,
    hBdry1Nodup, hBdry1Ge3, hTopNodup, hTopNe, ⟨hBdry1SubTop, hTopTwinChar⟩,
    hrIINodup, hBdryPairsNodup, hBdryPairsGe3,
    hf001Nodup, hf011Nodup, hf001Ne, hf011Ne, hrIITopNe, hrIITierNe,
    ⟨hBdrySlInFaces, hf001Twin, hf011Twin⟩⟩

