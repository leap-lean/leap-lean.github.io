import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2cw_lid_rim_segs_and_bdry_arc_eval (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ δ : ℝ)
    (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (cyc₂_m cyc₂_p : List (Fin N₂))
    (pFund : Fin N₂ → ℝ × ℝ) (vMap : Fin N₂ → Fin K'.n)
    (usOf : Fin N₂ → List (Fin N₂)) (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ)
    (mBotZ : Fin N₂ → Fin N₂ → Bool → ℝ) (pVertZ : Fin N₂ → Fin K'.n → ℝ)
    (tChainInt : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainInt : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n))
    (tChainBdry : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainBdry : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n))
    (bChainOf : Fin N₂ → Bool → List (Fin K'.n))
    (u : Fin N₂) (b : Bool)
    (cyc_lid : List (Fin (cut2cSdCard K')))
    (Φ_star : ℝ × ℝ → (Fin (cut2cSdCard K') → ℝ)) :
    let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
    let us := usOf u
    let p₀ := pFund u
    let Q_u := List.ofFn (fun i : Fin us.length =>
      cut2eAddZ1 (pFund (us[i.val]'i.isLt)) (shOf u i))
    let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
    let P_rim := cut2cwRimVerts2D p₀ us Q_u
      (fun v => mBotZ u v b) (fun w => pVertZ u w)
      (fun v => wChainInt u v b) (fun v => wChainBdry u v b) (bChainOf u b) isInt
    let Ψ_lid : ℝ × ℝ → (Fin K'.n → ℝ) := fun q => cut2cSdWeightedIncl K' h' c₁ δ C'₂ (Φ_star q)
    IsFC1CombMan3 K' →
    Function.Injective vMap →
    (∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) →
    (∀ τ ∈ tris₂,
      let f := ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))
      (∃ t_neg ∈ K'.tets, f ⊆ zhTetFinset t_neg ∧ ∀ w ∈ zhTetFinset t_neg \ f, h' w < c₁) ∧
      (∃ t_pos ∈ K'.tets, f ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ f, c₁ < h' w)) →
    3 ≤ us.length →
    us.Nodup →
    u ∉ us →
    (∀ h0 : 0 < us.length, ∀ hL : us.length - 1 < us.length,
      (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      (pFund (us[0]'h0)).1 = p₀.1 ∧ (pFund (us[us.length - 1]'hL)).1 = p₀.1) →
    (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      ∃ τ ∈ tris₂,
        (u, us[i.val]'i.isLt, us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
          [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)]) →
    ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
      ∀ v ∈ us,
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
          (tChainInt u v b) (wChainInt u v b)) ∧
     ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u (us[i.val]'i.isLt) b
          (tChainInt u (us[i.val]'i.isLt) b) (wChainInt u (us[i.val]'i.isLt) b)) ∧
      (∀ h0 : 0 < us.length,
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us[0]'h0) b
          (tChainBdry u (us[0]'h0) b) (wChainBdry u (us[0]'h0) b)) ∧
      (∀ hL : us.length - 1 < us.length,
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us[us.length - 1]'hL) b
          (tChainBdry u (us[us.length - 1]'hL) b) (wChainBdry u (us[us.length - 1]'hL) b)) ∧
      (∀ h0 : 0 < us.length, ∀ hL : us.length - 1 < us.length,
        IsCut2CBdryArcChain K' h' c₁ vMap u (us[0]'h0) (us[us.length - 1]'hL) b (bChainOf u b)))) →
    (u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
      (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
        (List.finRange us.length).flatMap (fun i =>
          let v := us[i.val]'i.isLt
          (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).dropLast)) →
    (∀ h0 : 0 < us.length, ∀ hL : us.length - 1 < us.length,
      (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
        (cut2cBdryEdgeRimSimps (vMap u) (vMap (us[0]'h0))
          (tChainBdry u (us[0]'h0) b) (wChainBdry u (us[0]'h0) b)).dropLast ++
        ((List.finRange (us.length - 2)).flatMap (fun i =>
          let v := us[i.val + 1]'(by omega)
          (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).dropLast)) ++
        (cut2cBdryEdgeRimSimps (vMap u) (vMap (us[us.length - 1]'hL))
          (tChainBdry u (us[us.length - 1]'hL) b) (wChainBdry u (us[us.length - 1]'hL) b)).reverse ++
        cut2cBdryArcRimSimps (vMap u) (bChainOf u b)) →
    ∀ (hLenP : P_rim.length = cyc_lid.length),
    (∀ r : Fin P_rim.length, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      Φ_star ((1 - β) • (P_rim[r.val]'r.isLt) +
              β • (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) =
        (1 - β) • (Pi.single (cyc_lid[r.val]'(Nat.lt_of_lt_of_eq r.isLt hLenP)) (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) +
        β • (Pi.single (cyc_lid[(r.val + 1) % cyc_lid.length]'
          (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq r.isLt hLenP)))) (1 : ℝ) : Fin (cut2cSdCard K') → ℝ)) →
    (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      let next := (i.val + 1) % us.length
      let v₁ := us[i.val]'i.isLt
      let v₂ := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let rim_L := if isInt = false ∧ i.val = 0 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v₁) (tChainBdry u v₁ b) (wChainBdry u v₁ b)
        else
          (cut2cIntEdgeRimSimps (vMap u) (vMap v₁) (tChainInt u v₁ b) (wChainInt u v₁ b)).drop
            (wChainInt u v₁ b).length
      let rim_R_nxt := if isInt = false ∧ next = us.length - 1 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v₂) (tChainBdry u v₂ b) (wChainBdry u v₂ b)
        else
          ((cut2cIntEdgeRimSimps (vMap u) (vMap v₂) (tChainInt u v₂ b) (wChainInt u v₂ b)).take
            ((wChainInt u v₂ b).length + 1)).reverse
      rim_L.getLastD {vMap u, vMap v₁, vMap v₂} = rim_R_nxt.getLastD {vMap u, vMap v₂, vMap v₁}) ∧
    (∀ i : Fin us.length,
      let prev := (i.val + us.length - 1) % us.length
      let next := (i.val + 1) % us.length
      let v := us[i.val]'i.isLt
      let A := Q_u.getD prev p₀
      let B := Q_u.getD i.val p₀
      let C := Q_u.getD next p₀
      let m₁_2d : ℝ × ℝ := (((p₀.1 + B.1) / 2), mBotZ u v b)
      let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let rim_R := if isInt = false ∧ i.val = us.length - 1 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry u v b) (wChainBdry u v b)
        else
          ((cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).take
            ((wChainInt u v b).length + 1)).reverse
      let rim_L := if isInt = false ∧ i.val = 0 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry u v b) (wChainBdry u v b)
        else
          (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).drop
            (wChainInt u v b).length
      ((isInt = true ∨ 0 < i.val) →
        2 ≤ rim_R.length ∧
        (∀ s ∈ rim_R, vMap u ∈ s ∧ (s \ C'₂).Nonempty ∧ ∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧
        ∀ (r : Fin (rim_R.length - 1)) (γ : ℝ), γ ∈ Set.Icc (0 : ℝ) 1 →
          let S := rim_R.length - 1
          let s₀ : ℝ := (r.val : ℝ) / (S : ℝ)
          let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S : ℝ)
          Ψ_lid ((1 - γ) • ((1 - s₀) • m₁_2d + s₀ • c_R) + γ • ((1 - s₁) • m₁_2d + s₁ • c_R)) =
            (1 - γ) • cut2cFlagPt K'.n h' c₁ δ C'₂ (rim_R[r.val]'(by have := r.isLt; omega)) +
            γ • cut2cFlagPt K'.n h' c₁ δ C'₂ (rim_R[r.val + 1]'(by have := r.isLt; omega))) ∧
      ((isInt = true ∨ i.val + 1 < us.length) →
        2 ≤ rim_L.length ∧
        (∀ s ∈ rim_L, vMap u ∈ s ∧ (s \ C'₂).Nonempty ∧ ∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧
        ∀ (r : Fin (rim_L.length - 1)) (γ : ℝ), γ ∈ Set.Icc (0 : ℝ) 1 →
          let S := rim_L.length - 1
          let s₀ : ℝ := (r.val : ℝ) / (S : ℝ)
          let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S : ℝ)
          Ψ_lid ((1 - γ) • ((1 - s₀) • m₁_2d + s₀ • c_L) + γ • ((1 - s₁) • m₁_2d + s₁ • c_L)) =
            (1 - γ) • cut2cFlagPt K'.n h' c₁ δ C'₂ (rim_L[r.val]'(by have := r.isLt; omega)) +
            γ • cut2cFlagPt K'.n h' c₁ δ C'₂ (rim_L[r.val + 1]'(by have := r.isLt; omega))) ∧
      ((isInt = true ∨ 0 < i.val) → (isInt = true ∨ i.val + 1 < us.length) →
        ∀ hR : 0 < rim_R.length, ∀ hL : 0 < rim_L.length, rim_R[0]'hR = rim_L[0]'hL)) ∧
    ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      ∀ h0 : 0 < us.length, ∀ hL : us.length - 1 < us.length,
      let bChain := bChainOf u b
      1 ≤ bChain.length ∧
      (∀ hw0 : 0 < (wChainBdry u (us[0]'h0) b).length, ∀ hb0 : 0 < bChain.length,
        (wChainBdry u (us[0]'h0) b)[0]'hw0 = bChain[0]'hb0) ∧
      (∀ hwL : 0 < (wChainBdry u (us[us.length - 1]'hL) b).length, ∀ hbL : bChain.length - 1 < bChain.length,
        (wChainBdry u (us[us.length - 1]'hL) b)[0]'hwL = bChain[bChain.length - 1]'hbL) ∧
      (∀ hb0 : 0 < bChain.length, ∀ β ∈ Set.Icc (0 : ℝ) 1,
        Ψ_lid ((1 - β) • (p₀.1, pVertZ u (bChain[0]'hb0)) + β • (p₀.1, mBotZ u (us[0]'h0) b)) =
          (1 - β) • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[0]'hb0) +
          β • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap (us[0]'h0), bChain[0]'hb0}) ∧
      (∀ hbL : bChain.length - 1 < bChain.length, ∀ β ∈ Set.Icc (0 : ℝ) 1,
        Ψ_lid ((1 - β) • (p₀.1, mBotZ u (us[us.length - 1]'hL) b) + β • (p₀.1, pVertZ u (bChain[bChain.length - 1]'hbL))) =
          (1 - β) • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap (us[us.length - 1]'hL), bChain[bChain.length - 1]'hbL} +
          β • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[bChain.length - 1]'hbL)) ∧
      (∀ (r : ℕ) (hr : r + 1 < bChain.length) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        Ψ_lid ((1 - α) • (p₀.1, pVertZ u (bChain[r]'(Nat.lt_of_succ_lt hr))) + α • (p₀.1, pVertZ u (bChain[r + 1]'hr))) =
          (1 - α) • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[r]'(Nat.lt_of_succ_lt hr)) +
          α • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[r + 1]'hr))) :=
by
  intro C'₂ us p₀ Q_u isInt P_rim Ψ_lid
    hMan hvInj hTriDistinct hTwoSided hus3 hus_nd hu_not_mem
    hBdryEndsX0 hSecTriMem hChains hCyc_int hCyc_bdry hLenP hPhiRim
  have hGetEq : ∀ {α : Type} {L₁ L₂ : List α} {a b : ℕ}
      (hL : L₁ = L₂) (hab : a = b) (ha : a < L₁.length) (hb : b < L₂.length),
      L₁[a]'ha = L₂[b]'hb := by
    intro α L₁ L₂ a b hL hab ha _; subst hL; subst hab; rfl
  have hGetLastD : ∀ {α : Type} (L : List α) (d : α) (hpos : 0 < L.length),
      L.getLastD d = L[L.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) := by
    intro α L d hpos
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (Nat.sub_lt hpos Nat.zero_lt_one)]
    rfl
  have hIsIntTrue : isInt = true ↔ (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) := decide_eq_true_iff
  have hIsIntFalse : isInt = false ↔ (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) := by
    constructor
    · intro hf
      have hn : ¬ (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) := decide_eq_false_iff_not.mp hf
      by_cases hm : u ∈ cyc₂_m
      · exact Or.inl hm
      · exact Or.inr (Classical.not_not.mp (fun hp => hn ⟨hm, hp⟩))
    · intro hub
      exact decide_eq_false (fun ⟨hm, hp⟩ => hub.elim hm hp)
  have hMemC2 : ∀ x : Fin N₂, vMap x ∈ C'₂ := fun x =>
    Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  have hFlatOff : ∀ {α : Type} (n : ℕ) (F : Fin n → List α) (off : ℕ → ℕ),
      (∀ j, off j = (((List.finRange n).take j).map (fun x => (F x).length)).sum) →
      off 0 = 0 ∧
      off n = ((List.finRange n).flatMap F).length ∧
      (∀ i : Fin n, off (i.val + 1) = off i.val + (F i).length) ∧
      (∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → off j₁ ≤ off j₂) ∧
      (∀ i : Fin n, ∀ a : ℕ, ∀ ha : a < (F i).length,
        ∀ hlt : off i.val + a < ((List.finRange n).flatMap F).length,
        ((List.finRange n).flatMap F)[off i.val + a]'hlt = (F i)[a]'ha) := by
    intro α n F off hoff
    have hstep : ∀ i : Fin n, off (i.val + 1) = off i.val + (F i).length := by
      intro i; rw [hoff, hoff]
      have hi : i.val < (List.finRange n).length := by simp [i.isLt]
      rw [List.take_succ_eq_append_getElem hi]; simp
    have hmono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → off j₁ ≤ off j₂ := by
      intro j₁ j₂ hle; rw [hoff, hoff]
      have hsplit : (List.finRange n).take j₂ =
          (List.finRange n).take j₁ ++ ((List.finRange n).drop j₁).take (j₂ - j₁) := by
        rw [← List.take_add, Nat.add_sub_of_le hle]
      rw [hsplit, List.map_append, List.sum_append]; omega
    refine ⟨by rw [hoff]; simp, ?_, hstep, hmono, ?_⟩
    · rw [hoff, List.length_flatMap, List.take_of_length_le (by simp)]
    · intro i a ha hlt
      have hi : i.val < (List.finRange n).length := by simp [i.isLt]
      have hsplit : List.finRange n =
          (List.finRange n).take i.val ++ (i :: (List.finRange n).drop (i.val + 1)) := by
        have h1 := (List.take_append_drop i.val (List.finRange n)).symm
        rw [List.drop_eq_getElem_cons hi, List.getElem_finRange] at h1
        exact h1
      have hflat : (List.finRange n).flatMap F =
          ((List.finRange n).take i.val).flatMap F ++
            (F i ++ ((List.finRange n).drop (i.val + 1)).flatMap F) := by
        conv_lhs => rw [hsplit]
        simp [List.flatMap_append]
      have hlen_pre : (((List.finRange n).take i.val).flatMap F).length = off i.val := by
        rw [hoff, List.length_flatMap]
      rw [hGetEq hflat rfl hlt (by rw [← hflat]; exact hlt),
        List.getElem_append_right (by rw [hlen_pre]; omega),
        List.getElem_append_left (by rw [hlen_pre]; omega)]
      congr 1; rw [hlen_pre]; omega
  have hAlt2 : ∀ {α : Type} (m : ℕ) (f g : Fin m → α) (L : List α),
      L = (List.finRange m).flatMap (fun r => [f r, g r]) →
      L.length = 2 * m ∧
      (∀ r : Fin m, ∀ h0 : 2 * r.val < L.length, L[2 * r.val]'h0 = f r) ∧
      (∀ r : Fin m, ∀ h1 : 2 * r.val + 1 < L.length, L[2 * r.val + 1]'h1 = g r) := by
    intro α m f g L hL_eq
    subst hL_eq
    let off : ℕ → ℕ := fun j =>
      (((List.finRange m).take j).map (fun r : Fin m => ([f r, g r] : List α).length)).sum
    have hOff := hFlatOff m (fun r => [f r, g r]) off (fun _ => rfl)
    have hoff_eq : ∀ j ≤ m, off j = 2 * j := by
      intro j hj
      induction j with
      | zero => exact hOff.1
      | succ j ih =>
        have hstep := hOff.2.2.1 ⟨j, by omega⟩
        dsimp only at hstep
        rw [hstep, ih (by omega)]; simp; omega
    have hlen : ((List.finRange m).flatMap (fun r => [f r, g r])).length = 2 * m := by
      rw [← hOff.2.1, hoff_eq m (le_refl m)]
    refine ⟨hlen, ?_, ?_⟩
    · intro r h0
      have hr_off : off r.val + 0 = 2 * r.val := by rw [hoff_eq r.val (le_of_lt r.isLt)]; omega
      simpa [hr_off] using hOff.2.2.2.2 r 0 (by simp) (by rw [hr_off]; exact h0)
    · intro r h1
      have hr_off : off r.val + 1 = 2 * r.val + 1 := by rw [hoff_eq r.val (le_of_lt r.isLt)]
      simpa [hr_off] using hOff.2.2.2.2 r 1 (by simp) (by rw [hr_off]; exact h1)
  have hIntRim : ∀ (v_v : Fin K'.n)
      (tC : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)) (wC : List (Fin K'.n))
      (hw1 : 1 ≤ wC.length) (htw : wC.length + 1 = tC.length),
      (cut2cIntEdgeRimSimps (vMap u) v_v tC wC).length = 2 * wC.length + 1 ∧
      (∀ a : ℕ, ∀ ha : a ≤ wC.length, ∀ hlt : 2 * a < (cut2cIntEdgeRimSimps (vMap u) v_v tC wC).length,
        (cut2cIntEdgeRimSimps (vMap u) v_v tC wC)[2 * a]'hlt = zhTetFinset (tC[a]'(by omega))) ∧
      (∀ a : ℕ, ∀ ha : a < wC.length, ∀ hlt : 2 * a + 1 < (cut2cIntEdgeRimSimps (vMap u) v_v tC wC).length,
        (cut2cIntEdgeRimSimps (vMap u) v_v tC wC)[2 * a + 1]'hlt = ({vMap u, v_v, wC[a]'ha} : Finset (Fin K'.n))) := by
    intro v_v tC wC hw1 htw
    let m := wC.length
    have hm_def : m = wC.length := rfl
    let R := cut2cIntEdgeRimSimps (vMap u) v_v tC wC
    let init := (List.finRange m).flatMap (fun r : Fin m =>
      let t_r := tC.getD r.val (vMap u, vMap u, vMap u, vMap u)
      [zhTetFinset t_r, ({vMap u, v_v, wC[r.val]'r.isLt} : Finset (Fin K'.n))])
    have hA := hAlt2 m
      (fun r : Fin m => zhTetFinset (tC.getD r.val (vMap u, vMap u, vMap u, vMap u)))
      (fun r : Fin m => ({vMap u, v_v, wC[r.val]'r.isLt} : Finset (Fin K'.n)))
      init rfl
    have hinit_len : init.length = 2 * m := hA.1
    have htLast : tC.getLast? = some (tC[m]'(by omega)) := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr 1; congr 1; omega
    have hR_eq : R = init ++ [zhTetFinset (tC[m]'(by omega))] := by
      dsimp only [R, cut2cIntEdgeRimSimps, init, m]
      rw [htLast]
    have hR_len : R.length = 2 * wC.length + 1 := by rw [hR_eq, List.length_append, hinit_len]; simp [hm_def]
    refine ⟨hR_len, ?_, ?_⟩
    · intro a ha hlt
      by_cases ham : a < m
      · have hlt_i : 2 * a < init.length := by rw [hinit_len]; omega
        rw [hGetEq hR_eq rfl hlt (by rw [← hR_eq]; exact hlt), List.getElem_append_left hlt_i]
        have hev := hA.2.1 ⟨a, ham⟩ hlt_i
        dsimp only at hev
        rw [hev, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      · have ha_eq : a = m := by omega
        subst ha_eq
        rw [hGetEq hR_eq rfl hlt (by rw [← hR_eq]; exact hlt),
          List.getElem_append_right (by rw [hinit_len])]
        have hidx : 2 * m - init.length = 0 := by rw [hinit_len]; omega
        simp [hidx]
    · intro a ha hlt
      have hlt_i : 2 * a + 1 < init.length := by rw [hinit_len]; omega
      rw [hGetEq hR_eq rfl hlt (by rw [← hR_eq]; exact hlt), List.getElem_append_left hlt_i]
      exact hA.2.2 ⟨a, by omega⟩ hlt_i
  have hBdryRim : ∀ (v_v : Fin K'.n)
      (tC : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)) (wC : List (Fin K'.n))
      (hw1 : 1 ≤ wC.length) (htw : wC.length = tC.length),
      (cut2cBdryEdgeRimSimps (vMap u) v_v tC wC).length = 2 * wC.length ∧
      (∀ a : ℕ, ∀ ha : a < wC.length, ∀ hlt : 2 * a < (cut2cBdryEdgeRimSimps (vMap u) v_v tC wC).length,
        (cut2cBdryEdgeRimSimps (vMap u) v_v tC wC)[2 * a]'hlt = ({vMap u, v_v, wC[a]'ha} : Finset (Fin K'.n))) ∧
      (∀ a : ℕ, ∀ ha : a < wC.length, ∀ hlt : 2 * a + 1 < (cut2cBdryEdgeRimSimps (vMap u) v_v tC wC).length,
        (cut2cBdryEdgeRimSimps (vMap u) v_v tC wC)[2 * a + 1]'hlt = zhTetFinset (tC[a]'(by omega))) := by
    intro v_v tC wC hw1 htw
    have hA := hAlt2 wC.length
      (fun r : Fin wC.length => ({vMap u, v_v, wC[r.val]'r.isLt} : Finset (Fin K'.n)))
      (fun r : Fin wC.length => zhTetFinset (tC.getD r.val (vMap u, vMap u, vMap u, vMap u)))
      (cut2cBdryEdgeRimSimps (vMap u) v_v tC wC) rfl
    refine ⟨hA.1, ?_, ?_⟩
    · intro a ha hlt; exact hA.2.1 ⟨a, ha⟩ hlt
    · intro a ha hlt
      have hod := hA.2.2 ⟨a, ha⟩ hlt
      dsimp only at hod
      rw [hod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hSub34 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b, c} : Finset α) ⊆ {a, b, c, d} := by
    intro α _ a b c d x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp
  have hSub24 : ∀ {α : Type} [DecidableEq α] {u' v' x₁ x₂ x₃ w₁ w₂ : α},
      ({u', v'} : Finset α) ⊆ {x₁, x₂, x₃} → w₁ = w₂ →
      ({u', v', w₁} : Finset α) ⊆ {x₁, x₂, x₃, w₂} := by
    intro α _ u' v' x₁ x₂ x₃ w₁ w₂ huv hw x hx
    subst hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · have h : x ∈ ({x₁, x₂, x₃} : Finset α) := huv (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> simp
    · have h : x ∈ ({x₁, x₂, x₃} : Finset α) := huv (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> simp
    · simp
  have hUniqueSideTet : ∀ τ ∈ tris₂,
      let f := ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))
      ∀ t₁ ∈ K'.tets, f ⊆ zhTetFinset t₁ →
        (∃ w₁ ∈ zhTetFinset t₁ \ C'₂, cut2cSidePred h' c₁ b w₁) →
      ∀ t₂ ∈ K'.tets, f ⊆ zhTetFinset t₂ →
        (∃ w₂ ∈ zhTetFinset t₂ \ C'₂, cut2cSidePred h' c₁ b w₂) →
      t₁ = t₂ := by
    intro τ hτ f t₁ ht₁ hf₁ ⟨w₁, hw₁, hs₁⟩ t₂ ht₂ hf₂ ⟨w₂, hw₂, hs₂⟩
    have hTetMapNd := hMan.2.1
    have hTetCard4 := hMan.2.2.1
    have hFaceMult := hMan.2.2.2.2.1
    clear hMan
    obtain ⟨h12, h23, h31⟩ := hTriDistinct τ hτ
    have hv12 : vMap τ.1 ≠ vMap τ.2.1 := fun h => h12 (hvInj h)
    have hv23 : vMap τ.2.1 ≠ vMap τ.2.2 := fun h => h23 (hvInj h)
    have hv13 : vMap τ.1 ≠ vMap τ.2.2 := fun h => h31 (hvInj h.symm)
    have hf_card : f.card = 3 := by
      dsimp only [f]
      rw [Finset.card_insert_of_notMem (by simp [hv12, hv13]), Finset.card_pair hv23]
    have hf_sub_C2 : f ⊆ C'₂ := by
      intro x hx
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact hMemC2 _
    obtain ⟨⟨t_neg, ht_neg, hf_neg, hlt_neg⟩, ⟨t_pos, ht_pos, hf_pos, hgt_pos⟩⟩ := hTwoSided τ hτ
    have ht_ne : t_neg ≠ t_pos := by
      intro heq
      have hne_sdiff : (zhTetFinset t_neg \ f).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have hle := Finset.card_le_card hempty
        rw [hTetCard4 t_neg ht_neg, hf_card] at hle
        omega
      obtain ⟨w₀, hw₀⟩ := hne_sdiff
      exact lt_asymm (hlt_neg w₀ hw₀) (hgt_pos w₀ (heq ▸ hw₀))
    let L_f := K'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))
    have hLf_nd : L_f.Nodup := (List.Nodup.of_map zhTetFinset hTetMapNd).filter _
    have hLf_len : L_f.length ≤ 2 := by
      have hm := hFaceMult f hf_card ⟨t_neg, ht_neg, hf_neg⟩
      dsimp only [L_f]; rcases hm with h1 | h2 <;> omega
    have hLf_card : L_f.toFinset.card ≤ 2 := by
      rw [List.toFinset_card_of_nodup hLf_nd]; exact hLf_len
    have hpair_sub : ({t_neg, t_pos} : Finset _) ⊆ L_f.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_neg, decide_eq_true hf_neg⟩)
      · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_pos, decide_eq_true hf_pos⟩)
    have hLf_eq : ({t_neg, t_pos} : Finset _) = L_f.toFinset :=
      Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair ht_ne]; exact hLf_card)
    have hForce : ∀ t ∈ K'.tets, f ⊆ zhTetFinset t →
        (∃ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b w) →
        t = (if b then t_pos else t_neg) := by
      intro t ht hf_t ⟨w, hw, hs⟩
      have ht_mem : t ∈ ({t_neg, t_pos} : Finset _) := by
        rw [hLf_eq]
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht, decide_eq_true hf_t⟩)
      have hw_sdiff : w ∈ zhTetFinset t \ f := by
        rw [Finset.mem_sdiff] at hw ⊢
        exact ⟨hw.1, fun hwf => hw.2 (hf_sub_C2 hwf)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht_mem
      cases b
      · dsimp only [cut2cSidePred] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
        rcases ht_mem with rfl | rfl
        · rfl
        · exact False.elim (lt_asymm hs (hgt_pos w hw_sdiff))
      · dsimp only [cut2cSidePred] at hs; simp only [↓reduceIte] at hs ⊢
        rcases ht_mem with rfl | rfl
        · exact False.elim (lt_asymm hs (hlt_neg w hw_sdiff))
        · rfl
    rw [hForce t₁ ht₁ hf₁ ⟨w₁, hw₁, hs₁⟩, hForce t₂ ht₂ hf₂ ⟨w₂, hw₂, hs₂⟩]
  have hGetIntChain : ∀ i : Fin us.length,
      (isInt = true ∨ (i.val ≠ 0 ∧ i.val ≠ us.length - 1)) →
      IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u (us[i.val]'i.isLt) b
        (tChainInt u (us[i.val]'i.isLt) b) (wChainInt u (us[i.val]'i.isLt) b) := by
    intro i hcond
    by_cases hInt : isInt = true
    · exact hChains.1 (hIsIntTrue.mp hInt) _ (List.getElem_mem _)
    · have hf : isInt = false := Bool.eq_false_iff.mpr hInt
      rcases hcond with h | ⟨hi0, hiL⟩
      · exact absurd h hInt
      · exact (hChains.2 (hIsIntFalse.mp hf)).1 i hi0 hiL
  have hCycEdges : ∀ {a x y : Fin N₂} {τ : CombTri N₂},
      (a, x, y) ∈ [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] →
      (a, x) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
      (y, a) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
      ({vMap a, vMap x} : Finset (Fin K'.n)) ⊆ {vMap τ.1, vMap τ.2.1, vMap τ.2.2} ∧
      ({vMap a, vMap y} : Finset (Fin K'.n)) ⊆ {vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
    intro a x y τ hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      refine ⟨by simp, by simp, ?_, ?_⟩ <;>
      (intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢;
       rcases hz with rfl | rfl <;> simp)
  have hCornerEq : ∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      let next := (i.val + 1) % us.length
      let v₁ := us[i.val]'i.isLt
      let v₂ := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let rim_L := if isInt = false ∧ i.val = 0 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v₁) (tChainBdry u v₁ b) (wChainBdry u v₁ b)
        else
          (cut2cIntEdgeRimSimps (vMap u) (vMap v₁) (tChainInt u v₁ b) (wChainInt u v₁ b)).drop
            (wChainInt u v₁ b).length
      let rim_R_nxt := if isInt = false ∧ next = us.length - 1 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v₂) (tChainBdry u v₂ b) (wChainBdry u v₂ b)
        else
          ((cut2cIntEdgeRimSimps (vMap u) (vMap v₂) (tChainInt u v₂ b) (wChainInt u v₂ b)).take
            ((wChainInt u v₂ b).length + 1)).reverse
      rim_L.getLastD {vMap u, vMap v₁, vMap v₂} = rim_R_nxt.getLastD {vMap u, vMap v₂, vMap v₁} := by
    clear hMan P_rim Q_u Ψ_lid hPhiRim hCyc_int hCyc_bdry hLenP
    intro i hValid next v₁ v₂ rim_L rim_R_nxt
    have hnext_def : next = (i.val + 1) % us.length := rfl
    obtain ⟨τ, hτ, hcyc⟩ := hSecTriMem i hValid
    obtain ⟨heL, heR, _, _⟩ := hCycEdges hcyc
    let f : Finset (Fin K'.n) := {vMap τ.1, vMap τ.2.1, vMap τ.2.2}
    have hexL : ∃ t_L ∈ K'.tets, f ⊆ zhTetFinset t_L ∧
        (∃ w ∈ zhTetFinset t_L \ C'₂, cut2cSidePred h' c₁ b w) ∧
        rim_L.getLastD {vMap u, vMap v₁, vMap v₂} = zhTetFinset t_L := by
      dsimp only [rim_L]
      split_ifs with hL0
      · have hv1_eq : v₁ = us[0]'(by omega) := hGetEq rfl hL0.2 i.isLt (by omega)
        have hcB := (hChains.2 (hIsIntFalse.mp hL0.1)).2.1 (by omega)
        rw [← hv1_eq] at hcB
        rcases hcB with ⟨ht1, htw, _, _, hw_all, ht_iff, _, _, htet_end⟩
        have hw1 : 1 ≤ (wChainBdry u v₁ b).length := by omega
        have hB := hBdryRim (vMap v₁) (tChainBdry u v₁ b) (wChainBdry u v₁ b) hw1 htw
        let B₁ := cut2cBdryEdgeRimSimps (vMap u) (vMap v₁) (tChainBdry u v₁ b) (wChainBdry u v₁ b)
        have hB1_len : B₁.length = 2 * (wChainBdry u v₁ b).length := hB.1
        have hB1_pos : 0 < B₁.length := by omega
        let t_L := (tChainBdry u v₁ b)[(wChainBdry u v₁ b).length - 1]'(by omega)
        have ht_mem : t_L ∈ K'.tets := ((ht_iff t_L).mpr (List.getElem_mem _)).1
        have htet_eq := htet_end τ hτ (Or.inl heL) (by omega) (by omega)
        have hlast_eq : B₁.getLastD {vMap u, vMap v₁, vMap v₂} = zhTetFinset t_L := by
          rw [hGetLastD B₁ _ hB1_pos,
              hGetEq rfl (by omega : B₁.length - 1 = 2 * ((wChainBdry u v₁ b).length - 1) + 1) _ (by omega)]
          exact hB.2.2 ((wChainBdry u v₁ b).length - 1) (by omega) (by rw [hB.1]; omega)
        have hw_mem := hw_all ((wChainBdry u v₁ b)[(wChainBdry u v₁ b).length - 1]'(by omega)) (List.getElem_mem _)
        have htet' : zhTetFinset t_L =
            {vMap τ.1, vMap τ.2.1, vMap τ.2.2, (wChainBdry u v₁ b)[(wChainBdry u v₁ b).length - 1]'(by omega)} := by
          dsimp only [t_L]
          rw [hGetEq rfl (by omega : (wChainBdry u v₁ b).length - 1 = (tChainBdry u v₁ b).length - 1) (by omega) (by omega)]
          exact htet_eq
        refine ⟨t_L, ht_mem, ?_, ⟨(wChainBdry u v₁ b)[(wChainBdry u v₁ b).length - 1]'(by omega), ?_, hw_mem.2⟩, hlast_eq⟩
        · rw [htet']; exact hSub34 _ _ _ _
        · rw [Finset.mem_sdiff, htet']; exact ⟨by simp, hw_mem.1⟩
      · have hcond : isInt = true ∨ (i.val ≠ 0 ∧ i.val ≠ us.length - 1) := by
          by_cases hInt : isInt = true
          · exact Or.inl hInt
          · have hf : isInt = false := Bool.eq_false_iff.mpr hInt
            rcases hValid with h | hlt
            · exact Or.inl h
            · exact Or.inr ⟨fun hi0 => hL0 ⟨hf, hi0⟩, by omega⟩
        have hcI := hGetIntChain i hcond
        change IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v₁ b
          (tChainInt u v₁ b) (wChainInt u v₁ b) at hcI
        rcases hcI with ⟨_, _, _, ht2, htw, _, _, hw_all, ht_iff, _, _, htet_L⟩
        have hw1 : 1 ≤ (wChainInt u v₁ b).length := by omega
        have hI := hIntRim (vMap v₁) (tChainInt u v₁ b) (wChainInt u v₁ b) hw1 htw
        let R := cut2cIntEdgeRimSimps (vMap u) (vMap v₁) (tChainInt u v₁ b) (wChainInt u v₁ b)
        have hR_len : R.length = 2 * (wChainInt u v₁ b).length + 1 := hI.1
        let t_L := (tChainInt u v₁ b)[(wChainInt u v₁ b).length]'(by omega)
        have ht_mem : t_L ∈ K'.tets := ((ht_iff t_L).mpr (List.getElem_mem _)).1
        have htet_eq := htet_L τ hτ heL (by omega) (by omega)
        have hlen_drop : (R.drop (wChainInt u v₁ b).length).length = (wChainInt u v₁ b).length + 1 := by
          rw [List.length_drop, hR_len]; omega
        have hdrop_pos : 0 < (R.drop (wChainInt u v₁ b).length).length := by omega
        have hlast_eq : (R.drop (wChainInt u v₁ b).length).getLastD {vMap u, vMap v₁, vMap v₂} = zhTetFinset t_L := by
          rw [hGetLastD (R.drop (wChainInt u v₁ b).length) _ hdrop_pos, List.getElem_drop,
              hGetEq rfl (by omega : (wChainInt u v₁ b).length + ((R.drop (wChainInt u v₁ b).length).length - 1) =
                2 * (wChainInt u v₁ b).length) _ (by omega)]
          exact hI.2.1 (wChainInt u v₁ b).length (le_refl _) (by rw [hI.1]; omega)
        have hw_mem := hw_all ((wChainInt u v₁ b)[(wChainInt u v₁ b).length - 1]'(by omega)) (List.getElem_mem _)
        have htet' : zhTetFinset t_L =
            {vMap τ.1, vMap τ.2.1, vMap τ.2.2, (wChainInt u v₁ b)[(wChainInt u v₁ b).length - 1]'(by omega)} := by
          dsimp only [t_L]
          rw [hGetEq rfl (by omega : (wChainInt u v₁ b).length = (tChainInt u v₁ b).length - 1) (by omega) (by omega)]
          exact htet_eq
        refine ⟨t_L, ht_mem, ?_, ⟨(wChainInt u v₁ b)[(wChainInt u v₁ b).length - 1]'(by omega), ?_, hw_mem.2⟩, hlast_eq⟩
        · rw [htet']; exact hSub34 _ _ _ _
        · rw [Finset.mem_sdiff, htet']; exact ⟨by simp, hw_mem.1⟩
    have hexR : ∃ t_R ∈ K'.tets, f ⊆ zhTetFinset t_R ∧
        (∃ w ∈ zhTetFinset t_R \ C'₂, cut2cSidePred h' c₁ b w) ∧
        rim_R_nxt.getLastD {vMap u, vMap v₂, vMap v₁} = zhTetFinset t_R := by
      dsimp only [rim_R_nxt]
      split_ifs with hRL
      · have hv2_eq : v₂ = us[us.length - 1]'(by omega) := hGetEq rfl hRL.2 _ (by omega)
        have hcB := (hChains.2 (hIsIntFalse.mp hRL.1)).2.2.1 (by omega)
        rw [← hv2_eq] at hcB
        rcases hcB with ⟨ht1, htw, _, _, hw_all, ht_iff, _, _, htet_end⟩
        have hw1 : 1 ≤ (wChainBdry u v₂ b).length := by omega
        have hB := hBdryRim (vMap v₂) (tChainBdry u v₂ b) (wChainBdry u v₂ b) hw1 htw
        let B₂ := cut2cBdryEdgeRimSimps (vMap u) (vMap v₂) (tChainBdry u v₂ b) (wChainBdry u v₂ b)
        have hB2_len : B₂.length = 2 * (wChainBdry u v₂ b).length := hB.1
        have hB2_pos : 0 < B₂.length := by omega
        let t_R := (tChainBdry u v₂ b)[(wChainBdry u v₂ b).length - 1]'(by omega)
        have ht_mem : t_R ∈ K'.tets := ((ht_iff t_R).mpr (List.getElem_mem _)).1
        have htet_eq := htet_end τ hτ (Or.inr heR) (by omega) (by omega)
        have hlast_eq : B₂.getLastD {vMap u, vMap v₂, vMap v₁} = zhTetFinset t_R := by
          rw [hGetLastD B₂ _ hB2_pos,
              hGetEq rfl (by omega : B₂.length - 1 = 2 * ((wChainBdry u v₂ b).length - 1) + 1) _ (by omega)]
          exact hB.2.2 ((wChainBdry u v₂ b).length - 1) (by omega) (by rw [hB.1]; omega)
        have hw_mem := hw_all ((wChainBdry u v₂ b)[(wChainBdry u v₂ b).length - 1]'(by omega)) (List.getElem_mem _)
        have htet' : zhTetFinset t_R =
            {vMap τ.1, vMap τ.2.1, vMap τ.2.2, (wChainBdry u v₂ b)[(wChainBdry u v₂ b).length - 1]'(by omega)} := by
          dsimp only [t_R]
          rw [hGetEq rfl (by omega : (wChainBdry u v₂ b).length - 1 = (tChainBdry u v₂ b).length - 1) (by omega) (by omega)]
          exact htet_eq
        refine ⟨t_R, ht_mem, ?_, ⟨(wChainBdry u v₂ b)[(wChainBdry u v₂ b).length - 1]'(by omega), ?_, hw_mem.2⟩, hlast_eq⟩
        · rw [htet']; exact hSub34 _ _ _ _
        · rw [Finset.mem_sdiff, htet']; exact ⟨by simp, hw_mem.1⟩
      · have hn_lt : next < us.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        have hcond : isInt = true ∨ (next ≠ 0 ∧ next ≠ us.length - 1) := by
          by_cases hInt : isInt = true
          · exact Or.inl hInt
          · have hf : isInt = false := Bool.eq_false_iff.mpr hInt
            rcases hValid with h | hlt
            · exact Or.inl h
            · have hnxt_eq : next = i.val + 1 := by rw [hnext_def]; exact Nat.mod_eq_of_lt hlt
              exact Or.inr ⟨by omega, fun h => hRL ⟨hf, h⟩⟩
        have hcI := hGetIntChain ⟨next, hn_lt⟩ hcond
        change IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v₂ b
          (tChainInt u v₂ b) (wChainInt u v₂ b) at hcI
        rcases hcI with ⟨_, _, _, ht2, htw, _, _, hw_all, ht_iff, htet_R, _, _⟩
        have hw1 : 1 ≤ (wChainInt u v₂ b).length := by omega
        have hI := hIntRim (vMap v₂) (tChainInt u v₂ b) (wChainInt u v₂ b) hw1 htw
        let R := cut2cIntEdgeRimSimps (vMap u) (vMap v₂) (tChainInt u v₂ b) (wChainInt u v₂ b)
        have hR_len : R.length = 2 * (wChainInt u v₂ b).length + 1 := hI.1
        let t_R := (tChainInt u v₂ b)[0]'(by omega)
        have ht_mem : t_R ∈ K'.tets := ((ht_iff t_R).mpr (List.getElem_mem _)).1
        have htet_eq := htet_R τ hτ heR (by omega) (by omega)
        let revR := (R.take ((wChainInt u v₂ b).length + 1)).reverse
        have hlen_rev : revR.length = (wChainInt u v₂ b).length + 1 := by
          dsimp only [revR]; rw [List.length_reverse, List.length_take, hR_len]; omega
        have hrev_pos : 0 < revR.length := by omega
        have htk_len : (R.take ((wChainInt u v₂ b).length + 1)).length = (wChainInt u v₂ b).length + 1 := by
          rw [List.length_take, hR_len]; omega
        have hlast_eq : revR.getLastD {vMap u, vMap v₂, vMap v₁} = zhTetFinset t_R := by
          rw [hGetLastD revR _ hrev_pos]
          dsimp only [revR]
          rw [List.getElem_reverse, List.getElem_take,
              hGetEq rfl (by rw [htk_len]; dsimp only [revR] at hlen_rev; omega :
                (R.take ((wChainInt u v₂ b).length + 1)).length - 1 -
                  (((R.take ((wChainInt u v₂ b).length + 1)).reverse).length - 1) = 2 * 0) _ (by omega)]
          exact hI.2.1 0 (by omega) (by rw [hI.1]; omega)
        have hw_mem := hw_all ((wChainInt u v₂ b)[0]'(by omega)) (List.getElem_mem _)
        refine ⟨t_R, ht_mem, ?_, ⟨(wChainInt u v₂ b)[0]'(by omega), ?_, hw_mem.2⟩, hlast_eq⟩
        · rw [htet_eq]; exact hSub34 _ _ _ _
        · rw [Finset.mem_sdiff, htet_eq]; exact ⟨by simp, hw_mem.1⟩
    obtain ⟨t_L, ht_L, hf_L, hw_L, heq_L⟩ := hexL
    obtain ⟨t_R, ht_R, hf_R, hw_R, heq_R⟩ := hexR
    rw [heq_L, heq_R, hUniqueSideTet τ hτ t_L ht_L hf_L hw_L t_R ht_R hf_R hw_R]
  have hBdrySimpMem : ∀ (v : Fin N₂)
      (hcB : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b
        (tChainBdry u v b) (wChainBdry u v b))
      (hTri : ∃ τ ∈ tris₂,
        ((u, v) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∨
         (v, u) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) ∧
        ({vMap u, vMap v} : Finset (Fin K'.n)) ⊆ {vMap τ.1, vMap τ.2.1, vMap τ.2.2}),
      let B := cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry u v b) (wChainBdry u v b)
      2 ≤ B.length ∧
      ∀ s ∈ B, vMap u ∈ s ∧ (s \ C'₂).Nonempty ∧ ∃ t ∈ K'.tets, s ⊆ zhTetFinset t := by
    clear hMan hUniqueSideTet hCornerEq P_rim Q_u Ψ_lid hPhiRim hCyc_int hCyc_bdry hLenP
    intro v hcB ⟨τ, hτ, he_or, huv_sub⟩ B
    rcases hcB with ⟨ht1, htw, _, _, hw_all, ht_iff, _, htet_mid, htet_end⟩
    have hw1 : 1 ≤ (wChainBdry u v b).length := by omega
    have hB := hBdryRim (vMap v) (tChainBdry u v b) (wChainBdry u v b) hw1 htw
    refine ⟨by rw [hB.1]; omega, ?_⟩
    intro s hs
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hs
    let a := idx / 2
    have ha_def : a = idx / 2 := rfl
    have ha : a < (wChainBdry u v b).length := by rw [hB.1] at hidx; omega
    by_cases hev : idx % 2 = 0
    · have hidx_eq : idx = 2 * a := by omega
      rw [hGetEq rfl hidx_eq hidx (by omega), hB.2.1 a ha (by omega)]
      have hw := hw_all ((wChainBdry u v b)[a]'ha) (List.getElem_mem _)
      refine ⟨by simp, ⟨(wChainBdry u v b)[a]'ha, Finset.mem_sdiff.mpr ⟨by simp, hw.1⟩⟩, ?_⟩
      by_cases ha1 : a + 1 < (wChainBdry u v b).length
      · let t_a := (tChainBdry u v b)[a]'(by omega)
        have ht_mem : t_a ∈ K'.tets := ((ht_iff t_a).mpr (List.getElem_mem _)).1
        have htet := htet_mid a ha1 (by omega)
        refine ⟨t_a, ht_mem, ?_⟩
        rw [htet]; exact hSub34 _ _ _ _
      · have ha_last : a = (wChainBdry u v b).length - 1 := by omega
        let t_L := (tChainBdry u v b)[(tChainBdry u v b).length - 1]'(by omega)
        have ht_mem : t_L ∈ K'.tets := ((ht_iff t_L).mpr (List.getElem_mem _)).1
        have htet := htet_end τ hτ he_or (by omega) (by omega)
        refine ⟨t_L, ht_mem, ?_⟩
        rw [htet]; exact hSub24 huv_sub (hGetEq rfl ha_last ha (by omega))
    · have hidx_eq : idx = 2 * a + 1 := by omega
      rw [hGetEq rfl hidx_eq hidx (by omega), hB.2.2 a ha (by omega)]
      let t_a := (tChainBdry u v b)[a]'(by omega)
      obtain ⟨ht_mem, huv_t, ⟨z, hz, _⟩⟩ := (ht_iff t_a).mpr (List.getElem_mem _)
      exact ⟨huv_t (by simp), ⟨z, hz⟩, t_a, ht_mem, Finset.Subset.rfl⟩
  have hIntSimpMem : ∀ (v : Fin N₂)
      (hcI : IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
        (tChainInt u v b) (wChainInt u v b))
      (hTri : ∃ τ ∈ tris₂,
        (((u, v) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∨
          (v, u) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) ∧
         ({vMap u, vMap v} : Finset (Fin K'.n)) ⊆ {vMap τ.1, vMap τ.2.1, vMap τ.2.2})),
      let R := cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)
      ∀ s ∈ R, vMap u ∈ s ∧ (s \ C'₂).Nonempty ∧ ∃ t ∈ K'.tets, s ⊆ zhTetFinset t := by
    clear hMan hUniqueSideTet hCornerEq hBdrySimpMem P_rim Q_u Ψ_lid hPhiRim hCyc_int hCyc_bdry hLenP
    intro v hcI ⟨τ, hτ, he_or, huv_sub⟩ R s hs
    rcases hcI with ⟨_, _, _, ht2, htw, _, _, hw_all, ht_iff, htet_R, htet_mid, htet_L⟩
    have hw1 : 1 ≤ (wChainInt u v b).length := by omega
    have hI := hIntRim (vMap v) (tChainInt u v b) (wChainInt u v b) hw1 htw
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hs
    let a := idx / 2
    have ha_def : a = idx / 2 := rfl
    by_cases hev : idx % 2 = 0
    · have ha : a ≤ (wChainInt u v b).length := by rw [hI.1] at hidx; omega
      have hidx_eq : idx = 2 * a := by omega
      rw [hGetEq rfl hidx_eq hidx (by omega), hI.2.1 a ha (by omega)]
      let t_a := (tChainInt u v b)[a]'(by omega)
      obtain ⟨ht_mem, huv_t, ⟨z, hz, _⟩⟩ := (ht_iff t_a).mpr (List.getElem_mem _)
      exact ⟨huv_t (by simp), ⟨z, hz⟩, t_a, ht_mem, Finset.Subset.rfl⟩
    · have ha : a < (wChainInt u v b).length := by rw [hI.1] at hidx; omega
      have hidx_eq : idx = 2 * a + 1 := by omega
      rw [hGetEq rfl hidx_eq hidx (by omega), hI.2.2 a ha (by omega)]
      have hw := hw_all ((wChainInt u v b)[a]'ha) (List.getElem_mem _)
      refine ⟨by simp, ⟨(wChainInt u v b)[a]'ha, Finset.mem_sdiff.mpr ⟨by simp, hw.1⟩⟩, ?_⟩
      rcases he_or with heL | heR
      · by_cases ha1 : a + 1 < (wChainInt u v b).length
        · let t_a1 := (tChainInt u v b)[a + 1]'(by omega)
          have ht_mem : t_a1 ∈ K'.tets := ((ht_iff t_a1).mpr (List.getElem_mem _)).1
          have htet := htet_mid a ha1 (by omega)
          refine ⟨t_a1, ht_mem, ?_⟩
          rw [htet]; exact hSub34 _ _ _ _
        · have ha_last : a = (wChainInt u v b).length - 1 := by omega
          let t_L := (tChainInt u v b)[(tChainInt u v b).length - 1]'(by omega)
          have ht_mem : t_L ∈ K'.tets := ((ht_iff t_L).mpr (List.getElem_mem _)).1
          have htet := htet_L τ hτ heL (by omega) (by omega)
          refine ⟨t_L, ht_mem, ?_⟩
          rw [htet]; exact hSub24 huv_sub (hGetEq rfl ha_last ha (by omega))
      · by_cases ha0 : a = 0
        · let t_0 := (tChainInt u v b)[0]'(by omega)
          have ht_mem : t_0 ∈ K'.tets := ((ht_iff t_0).mpr (List.getElem_mem _)).1
          have htet := htet_R τ hτ heR (by omega) (by omega)
          refine ⟨t_0, ht_mem, ?_⟩
          rw [htet]; exact hSub24 huv_sub (hGetEq rfl ha0 ha (by omega))
        · let t_a := (tChainInt u v b)[a]'(by omega)
          have ht_mem : t_a ∈ K'.tets := ((ht_iff t_a).mpr (List.getElem_mem _)).1
          have htet := htet_mid (a - 1) (by omega) (by omega)
          have ha_eq : a - 1 + 1 = a := by omega
          refine ⟨t_a, ht_mem, ?_⟩
          intro x hx
          have htet' : zhTetFinset t_a =
              {vMap u, vMap v, (wChainInt u v b)[a - 1]'(by omega), (wChainInt u v b)[a]'ha} := by
            rw [hGetEq rfl ha_eq (by omega) (by omega)] at htet
            simpa [ha_eq] using htet
          rw [htet']; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl <;> simp
  have hRimMeta : ∀ i : Fin us.length,
      let v := us[i.val]'i.isLt
      let rim_R := if isInt = false ∧ i.val = us.length - 1 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry u v b) (wChainBdry u v b)
        else
          ((cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).take
            ((wChainInt u v b).length + 1)).reverse
      let rim_L := if isInt = false ∧ i.val = 0 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry u v b) (wChainBdry u v b)
        else
          (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).drop
            (wChainInt u v b).length
      ((isInt = true ∨ 0 < i.val) →
        2 ≤ rim_R.length ∧
        ∀ s ∈ rim_R, vMap u ∈ s ∧ (s \ C'₂).Nonempty ∧ ∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧
      ((isInt = true ∨ i.val + 1 < us.length) →
        2 ≤ rim_L.length ∧
        ∀ s ∈ rim_L, vMap u ∈ s ∧ (s \ C'₂).Nonempty ∧ ∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧
      ((isInt = true ∨ 0 < i.val) → (isInt = true ∨ i.val + 1 < us.length) →
        ∀ hR : 0 < rim_R.length, ∀ hL : 0 < rim_L.length, rim_R[0]'hR = rim_L[0]'hL) := by
    clear hMan hUniqueSideTet hCornerEq P_rim Q_u Ψ_lid hPhiRim hCyc_int hCyc_bdry hLenP
    intro i v rim_R rim_L
    refine ⟨?_, ?_, ?_⟩
    · intro hR_guard
      let prev := (i.val + us.length - 1) % us.length
      have hprev_def : prev = (i.val + us.length - 1) % us.length := rfl
      have hprev_lt : prev < us.length := Nat.mod_lt _ (by omega)
      have hprev_valid : isInt = true ∨ prev + 1 < us.length := by
        rcases hR_guard with hInt | hpos
        · exact Or.inl hInt
        · right
          have h1 : i.val + us.length - 1 = us.length + (i.val - 1) := by omega
          have h2 : prev = i.val - 1 := by
            rw [hprev_def, h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
      have hprev_nxt : (prev + 1) % us.length = i.val := by
        by_cases hi0 : i.val = 0
        · have hp : prev = us.length - 1 := by
            rw [hprev_def, hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hp, show us.length - 1 + 1 = us.length from by omega, Nat.mod_self, hi0]
        · have h1 : i.val + us.length - 1 = us.length + (i.val - 1) := by omega
          have hp : prev = i.val - 1 := by
            rw [hprev_def, h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hp, show i.val - 1 + 1 = i.val from by omega, Nat.mod_eq_of_lt i.isLt]
      obtain ⟨τ_R, hτ_R, hcyc_R⟩ := hSecTriMem ⟨prev, hprev_lt⟩ hprev_valid
      have hv_eq_nxt : us[(prev + 1) % us.length]'(Nat.mod_lt _ (by omega)) = v :=
        hGetEq rfl hprev_nxt _ i.isLt
      rw [hv_eq_nxt] at hcyc_R
      obtain ⟨_, heR, _, huv_R⟩ := hCycEdges hcyc_R
      dsimp only [rim_R]
      split_ifs with hBL
      · have hv_eq : v = us[us.length - 1]'(by omega) := hGetEq rfl hBL.2 i.isLt (by omega)
        have hcB := (hChains.2 (hIsIntFalse.mp hBL.1)).2.2.1 (by omega)
        rw [← hv_eq] at hcB
        exact hBdrySimpMem v hcB ⟨τ_R, hτ_R, Or.inr heR, huv_R⟩
      · have hcond : isInt = true ∨ (i.val ≠ 0 ∧ i.val ≠ us.length - 1) := by
          by_cases hInt : isInt = true
          · exact Or.inl hInt
          · have hf : isInt = false := Bool.eq_false_iff.mpr hInt
            rcases hR_guard with h | hpos
            · exact Or.inl h
            · exact Or.inr ⟨by omega, fun hL => hBL ⟨hf, hL⟩⟩
        have hcI := hGetIntChain i hcond
        have hcI' := hcI
        rcases hcI' with ⟨_, _, _, ht2, htw, _, _, _, _, _, _, _⟩
        have hw1 : 1 ≤ (wChainInt u v b).length := by dsimp only [v]; omega
        have hI := hIntRim (vMap v) (tChainInt u v b) (wChainInt u v b) hw1 htw
        refine ⟨by rw [List.length_reverse, List.length_take, hI.1]; omega, ?_⟩
        intro s hs
        have hs_R : s ∈ cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b) :=
          List.mem_of_mem_take (List.mem_reverse.mp hs)
        exact hIntSimpMem v hcI ⟨τ_R, hτ_R, Or.inr heR, huv_R⟩ s hs_R
    · intro hL_guard
      obtain ⟨τ_L, hτ_L, hcyc_L⟩ := hSecTriMem i hL_guard
      obtain ⟨heL, _, huv_L, _⟩ := hCycEdges hcyc_L
      dsimp only [rim_L]
      split_ifs with hB0
      · have hv_eq : v = us[0]'(by omega) := hGetEq rfl hB0.2 i.isLt (by omega)
        have hcB := (hChains.2 (hIsIntFalse.mp hB0.1)).2.1 (by omega)
        rw [← hv_eq] at hcB
        exact hBdrySimpMem v hcB ⟨τ_L, hτ_L, Or.inl heL, huv_L⟩
      · have hcond : isInt = true ∨ (i.val ≠ 0 ∧ i.val ≠ us.length - 1) := by
          by_cases hInt : isInt = true
          · exact Or.inl hInt
          · have hf : isInt = false := Bool.eq_false_iff.mpr hInt
            rcases hL_guard with h | hlt
            · exact Or.inl h
            · exact Or.inr ⟨fun h0 => hB0 ⟨hf, h0⟩, by omega⟩
        have hcI := hGetIntChain i hcond
        have hcI' := hcI
        rcases hcI' with ⟨_, _, _, ht2, htw, _, _, _, _, _, _, _⟩
        have hw1 : 1 ≤ (wChainInt u v b).length := by dsimp only [v]; omega
        have hI := hIntRim (vMap v) (tChainInt u v b) (wChainInt u v b) hw1 htw
        refine ⟨by rw [List.length_drop, hI.1]; omega, ?_⟩
        intro s hs
        have hs_R : s ∈ cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b) :=
          List.mem_of_mem_drop hs
        exact hIntSimpMem v hcI ⟨τ_L, hτ_L, Or.inl heL, huv_L⟩ s hs_R
    · intro hR_guard hL_guard hR hL
      have hnot_BL : ¬ (isInt = false ∧ i.val = us.length - 1) := by
        rintro ⟨hf, hiL⟩
        rcases hL_guard with ht | hlt
        · rw [hf] at ht; cases ht
        · omega
      have hnot_B0 : ¬ (isInt = false ∧ i.val = 0) := by
        rintro ⟨hf, hi0⟩
        rcases hR_guard with ht | hpos
        · rw [hf] at ht; cases ht
        · omega
      have hcond : isInt = true ∨ (i.val ≠ 0 ∧ i.val ≠ us.length - 1) := by
        by_cases hInt : isInt = true
        · exact Or.inl hInt
        · have hf : isInt = false := Bool.eq_false_iff.mpr hInt
          exact Or.inr ⟨fun h0 => hnot_B0 ⟨hf, h0⟩, fun h1 => hnot_BL ⟨hf, h1⟩⟩
      have hcI := hGetIntChain i hcond
      rcases hcI with ⟨_, _, _, ht2, htw, _, _, _, _, _, _, _⟩
      have hw1 : 1 ≤ (wChainInt u v b).length := by dsimp only [v]; omega
      have hI := hIntRim (vMap v) (tChainInt u v b) (wChainInt u v b) hw1 htw
      let m := (wChainInt u v b).length
      have hm_def : m = (wChainInt u v b).length := rfl
      let R := cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)
      have hR_eq : rim_R = (R.take (m + 1)).reverse := by
        dsimp only [rim_R, m, R]; rw [if_neg hnot_BL]
      have hL_eq : rim_L = R.drop m := by
        dsimp only [rim_L, m, R]; rw [if_neg hnot_B0]
      rw [hGetEq hR_eq rfl hR (by rw [← hR_eq]; exact hR),
          hGetEq hL_eq rfl hL (by rw [← hL_eq]; exact hL),
          List.getElem_reverse, List.getElem_take, List.getElem_drop]
      have hidx : (R.take (m + 1)).length - 1 - 0 = m + 0 := by
        rw [List.length_take, hI.1]; omega
      exact hGetEq rfl hidx _ _
  let cycSimps : List (Finset (Fin K'.n)) := cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)
  let M : ℕ := P_rim.length
  have hM_def : M = P_rim.length := rfl
  have hLenCyc : cycSimps.length = M := by simp [cycSimps, M, hLenP]
  have hInclSingle : ∀ j : Fin (cut2cSdCard K'),
      cut2cSdWeightedIncl K' h' c₁ δ C'₂ (Pi.single j (1 : ℝ)) =
        cut2cFlagPt K'.n h' c₁ δ C'₂ ((cut2cSdEquiv K').symm j).1 := by
    intro j
    dsimp only [cut2cSdWeightedIncl, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fintype.sum_eq_single j (fun x hx => by simp [Pi.single_eq_of_ne hx]),
      Pi.single_eq_same, one_smul]
  have hPsiChord : ∀ (idx : ℕ) (hidx : idx < M) (β : ℝ), β ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (q₀ q₁ : ℝ × ℝ) (s₀ s₁ : Finset (Fin K'.n)),
        P_rim[idx]'hidx = q₀ →
        P_rim[(idx + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) = q₁ →
        cycSimps[idx]'(by rw [hLenCyc]; exact hidx) = s₀ →
        cycSimps[(idx + 1) % M]'(by rw [hLenCyc]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) = s₁ →
        Ψ_lid ((1 - β) • q₀ + β • q₁) =
          (1 - β) • cut2cFlagPt K'.n h' c₁ δ C'₂ s₀ +
          β • cut2cFlagPt K'.n h' c₁ δ C'₂ s₁ := by
    intro idx hidx β hβ q₀ q₁ s₀ s₁ hq₀ hq₁ hs₀ hs₁
    have hphi := hPhiRim ⟨idx, hidx⟩ β hβ
    dsimp only at hphi
    rw [hq₀, hq₁] at hphi
    dsimp only [Ψ_lid]
    rw [hphi, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul, hInclSingle, hInclSingle]
    have hc₀ : ((cut2cSdEquiv K').symm (cyc_lid[idx]'(Nat.lt_of_lt_of_eq hidx hLenP))).1 = s₀ := by
      rw [← hs₀]; simp [cycSimps]
    have hc₁ : ((cut2cSdEquiv K').symm (cyc_lid[(idx + 1) % cyc_lid.length]'
        (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq hidx hLenP))))).1 = s₁ := by
      rw [← hs₁]
      simp only [cycSimps, List.getElem_map]
      congr 2
      exact hGetEq rfl (by rw [← hLenP, ← hM_def]) _ _
    rw [hc₀, hc₁]
  have hPsiChordRev : ∀ (idx : ℕ) (hidx : idx < M) (γ : ℝ), γ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (q₀ q₁ : ℝ × ℝ) (s₀ s₁ : Finset (Fin K'.n)),
        P_rim[(idx + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) = q₀ →
        P_rim[idx]'hidx = q₁ →
        cycSimps[(idx + 1) % M]'(by rw [hLenCyc]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) = s₀ →
        cycSimps[idx]'(by rw [hLenCyc]; exact hidx) = s₁ →
        Ψ_lid ((1 - γ) • q₀ + γ • q₁) =
          (1 - γ) • cut2cFlagPt K'.n h' c₁ δ C'₂ s₀ +
          γ • cut2cFlagPt K'.n h' c₁ δ C'₂ s₁ := by
    intro idx hidx γ hγ q₀ q₁ s₀ s₁ hq₀ hq₁ hs₀ hs₁
    have hβ : 1 - γ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
    have h1 : (1 - γ) • q₀ + γ • q₁ = (1 - (1 - γ)) • q₁ + (1 - γ) • q₀ := by
      rw [sub_sub_cancel, add_comm]
    rw [h1, hPsiChord idx hidx (1 - γ) hβ q₁ q₀ s₁ s₀ hq₁ hq₀ hs₁ hs₀, sub_sub_cancel, add_comm]
  have hApp4 : ∀ {α : Type} (L₁ L₂ L₃ L₄ L : List α),
      L = L₁ ++ L₂ ++ L₃ ++ L₄ →
      L.length = L₁.length + L₂.length + L₃.length + L₄.length ∧
      (∀ a : ℕ, ∀ ha : a < L₁.length, ∀ hlt : a < L.length, L[a]'hlt = L₁[a]'ha) ∧
      (∀ a : ℕ, ∀ ha : a < L₂.length, ∀ hlt : L₁.length + a < L.length,
        L[L₁.length + a]'hlt = L₂[a]'ha) ∧
      (∀ a : ℕ, ∀ ha : a < L₃.length, ∀ hlt : (L₁.length + L₂.length) + a < L.length,
        L[(L₁.length + L₂.length) + a]'hlt = L₃[a]'ha) ∧
      (∀ a : ℕ, ∀ ha : a < L₄.length, ∀ hlt : (L₁.length + L₂.length + L₃.length) + a < L.length,
        L[(L₁.length + L₂.length + L₃.length) + a]'hlt = L₄[a]'ha) := by
    intro α L₁ L₂ L₃ L₄ L hL_eq
    subst hL_eq
    have hlen12 : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
    have hlen123 : (L₁ ++ L₂ ++ L₃).length = L₁.length + L₂.length + L₃.length := by
      rw [List.length_append, hlen12]
    refine ⟨by rw [List.length_append, hlen123], ?_, ?_, ?_, ?_⟩
    · intro a ha hlt
      rw [List.getElem_append_left (by rw [hlen123]; omega),
          List.getElem_append_left (by rw [hlen12]; omega),
          List.getElem_append_left ha]
    · intro a ha hlt
      rw [List.getElem_append_left (by rw [hlen123]; omega),
          List.getElem_append_left (by rw [hlen12]; omega),
          List.getElem_append_right (by omega)]
      congr 1; omega
    · intro a ha hlt
      rw [List.getElem_append_left (by rw [hlen123]; omega),
          List.getElem_append_right (by rw [hlen12]; omega)]
      congr 1; rw [hlen12]; omega
    · intro a ha hlt
      rw [List.getElem_append_right (by rw [hlen123]; omega)]
      congr 1; rw [hlen123]; omega
  have hPiece4Shape : ∀ {α : Type} (n : ℕ), 1 ≤ n →
      ∀ (X : Fin n → α) (Y : (r : Fin n) → r.val + 1 < n → α) (L : List α),
      L = (List.finRange n).flatMap (fun r =>
        if hr : r.val + 1 < n then [X r, Y r hr] else [X r]) →
      L.length = 2 * n - 1 ∧
      (∀ r : Fin n, ∀ h0 : 2 * r.val < L.length, L[2 * r.val]'h0 = X r) ∧
      (∀ r : Fin n, ∀ hr : r.val + 1 < n, ∀ h1 : 2 * r.val + 1 < L.length,
        L[2 * r.val + 1]'h1 = Y r hr) := by
    intro α n hn X Y L hL_eq
    subst hL_eq
    let F : Fin n → List α := fun r =>
      if hr : r.val + 1 < n then [X r, Y r hr] else [X r]
    let off : ℕ → ℕ := fun j => (((List.finRange n).take j).map (fun r => (F r).length)).sum
    have hOff := hFlatOff n F off (fun _ => rfl)
    have hoff_lt : ∀ j < n, off j = 2 * j := by
      intro j hj
      induction j with
      | zero => exact hOff.1
      | succ j ih =>
        have hstep := hOff.2.2.1 ⟨j, by omega⟩
        have hF : (F ⟨j, by omega⟩).length = 2 := by
          have hj1 : j + 1 < n := by omega
          dsimp only [F]; simp [hj1]
        rw [hstep, ih (by omega), hF]; omega
    have hlen : ((List.finRange n).flatMap F).length = 2 * n - 1 := by
      have hlast := hOff.2.2.1 ⟨n - 1, by omega⟩
      have hn1 : n - 1 + 1 = n := by omega
      rw [hn1] at hlast
      have hFlast : (F ⟨n - 1, by omega⟩).length = 1 := by
        have hnot : ¬ (n - 1 + 1 < n) := by omega
        dsimp only [F]; simp [hnot]
      rw [← hOff.2.1, hlast, hoff_lt (n - 1) (by omega), hFlast]; omega
    refine ⟨hlen, ?_, ?_⟩
    · intro r h0
      have hr_off : off r.val + 0 = 2 * r.val := by rw [hoff_lt r.val r.isLt]; omega
      have ha : 0 < (F r).length := by dsimp only [F]; split_ifs <;> simp
      have hget := hOff.2.2.2.2 r 0 ha (by rw [hr_off]; exact h0)
      have hX : (F r)[0]'ha = X r := by dsimp only [F]; split_ifs <;> rfl
      rw [← hX]; simpa [hr_off] using hget
    · intro r hr h1
      have hr_off : off r.val + 1 = 2 * r.val + 1 := by rw [hoff_lt r.val r.isLt]
      have ha : 1 < (F r).length := by dsimp only [F]; simp [hr]
      have hget := hOff.2.2.2.2 r 1 ha (by rw [hr_off]; exact h1)
      have hY : (F r)[1]'ha = Y r hr := by dsimp only [F]; simp [hr]
      rw [← hY]; simpa [hr_off] using hget
  have hSubSegFwd : ∀ (X Y : ℝ × ℝ) (S a : ℕ) (ha : a < (cut2cwSubSegPts X Y S).length),
      (cut2cwSubSegPts X Y S)[a]'ha =
        (1 - (a : ℝ) / (S : ℝ)) • X + ((a : ℝ) / (S : ℝ)) • Y := by
    intro X Y S a ha
    simp only [cut2cwSubSegPts, List.getElem_map, List.getElem_finRange]
    rfl
  have hSubSegRev : ∀ (c_R m₁_2d : ℝ × ℝ) (S : ℕ), 0 < S →
      ∀ (tail : List (ℝ × ℝ)) (htail : 0 < tail.length),
      tail[0]'htail = m₁_2d →
      ∀ (L : List (ℝ × ℝ)), L = cut2cwSubSegPts c_R m₁_2d S ++ tail →
      ∀ r : ℕ, r < S →
        ∀ (ha0 : S - 1 - r < L.length) (ha1 : S - 1 - r + 1 < L.length),
          L[S - 1 - r]'ha0 =
            (1 - (((r + 1 : ℕ) : ℝ) / (S : ℝ))) • m₁_2d + (((r + 1 : ℕ) : ℝ) / (S : ℝ)) • c_R ∧
          L[S - 1 - r + 1]'ha1 =
            (1 - ((r : ℝ) / (S : ℝ))) • m₁_2d + ((r : ℝ) / (S : ℝ)) • c_R := by
    intro c_R m₁_2d S hS tail htail htail0 L hL_eq r hr ha0 ha1
    subst hL_eq
    have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hseg_len : (cut2cwSubSegPts c_R m₁_2d S).length = S := by simp [cut2cwSubSegPts]
    constructor
    · have ha_lt : S - 1 - r < (cut2cwSubSegPts c_R m₁_2d S).length := by rw [hseg_len]; omega
      rw [List.getElem_append_left ha_lt, hSubSegFwd]
      have ha_real : ((S - 1 - r : ℕ) : ℝ) = (S : ℝ) - ((r + 1 : ℕ) : ℝ) := by
        rw [show S - 1 - r = S - (r + 1) from by omega, Nat.cast_sub (by omega)]
      have hdiv : ((S - 1 - r : ℕ) : ℝ) / (S : ℝ) = 1 - ((r + 1 : ℕ) : ℝ) / (S : ℝ) := by
        rw [ha_real, sub_div, div_self hS_ne]
      rw [hdiv]; ext <;> simp <;> ring
    · by_cases hr0 : r = 0
      · subst hr0
        have ha1_eq : S - 1 - 0 + 1 = S := by omega
        rw [List.getElem_append_right (by rw [hseg_len, ha1_eq])]
        have hidx0 : S - 1 - 0 + 1 - (cut2cwSubSegPts c_R m₁_2d S).length = 0 := by
          rw [ha1_eq, hseg_len]; omega
        rw [hGetEq rfl hidx0 _ htail, htail0]
        ext <;> simp
      · have ha1_lt : S - 1 - r + 1 < (cut2cwSubSegPts c_R m₁_2d S).length := by rw [hseg_len]; omega
        rw [List.getElem_append_left ha1_lt, hSubSegFwd]
        have ha1_real : ((S - 1 - r + 1 : ℕ) : ℝ) = (S : ℝ) - (r : ℝ) := by
          rw [show S - 1 - r + 1 = S - r from by omega, Nat.cast_sub (by omega)]
        have hdiv : ((S - 1 - r + 1 : ℕ) : ℝ) / (S : ℝ) = 1 - (r : ℝ) / (S : ℝ) := by
          rw [ha1_real, sub_div, div_self hS_ne]
        rw [hdiv]; ext <;> simp <;> ring
  have hRimSegEval : ∀ i : Fin us.length,
      let prev := (i.val + us.length - 1) % us.length
      let next := (i.val + 1) % us.length
      let v := us[i.val]'i.isLt
      let A := Q_u.getD prev p₀
      let B := Q_u.getD i.val p₀
      let C := Q_u.getD next p₀
      let m₁_2d : ℝ × ℝ := (((p₀.1 + B.1) / 2), mBotZ u v b)
      let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let rim_R := if isInt = false ∧ i.val = us.length - 1 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry u v b) (wChainBdry u v b)
        else
          ((cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).take
            ((wChainInt u v b).length + 1)).reverse
      let rim_L := if isInt = false ∧ i.val = 0 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry u v b) (wChainBdry u v b)
        else
          (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).drop
            (wChainInt u v b).length
      ((isInt = true ∨ 0 < i.val) →
        ∀ (r : Fin (rim_R.length - 1)) (γ : ℝ), γ ∈ Set.Icc (0 : ℝ) 1 →
          let S := rim_R.length - 1
          let s₀ : ℝ := (r.val : ℝ) / (S : ℝ)
          let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S : ℝ)
          Ψ_lid ((1 - γ) • ((1 - s₀) • m₁_2d + s₀ • c_R) + γ • ((1 - s₁) • m₁_2d + s₁ • c_R)) =
            (1 - γ) • cut2cFlagPt K'.n h' c₁ δ C'₂ (rim_R[r.val]'(by have := r.isLt; omega)) +
            γ • cut2cFlagPt K'.n h' c₁ δ C'₂ (rim_R[r.val + 1]'(by have := r.isLt; omega))) ∧
      ((isInt = true ∨ i.val + 1 < us.length) →
        ∀ (r : Fin (rim_L.length - 1)) (γ : ℝ), γ ∈ Set.Icc (0 : ℝ) 1 →
          let S := rim_L.length - 1
          let s₀ : ℝ := (r.val : ℝ) / (S : ℝ)
          let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S : ℝ)
          Ψ_lid ((1 - γ) • ((1 - s₀) • m₁_2d + s₀ • c_L) + γ • ((1 - s₁) • m₁_2d + s₁ • c_L)) =
            (1 - γ) • cut2cFlagPt K'.n h' c₁ δ C'₂ (rim_L[r.val]'(by have := r.isLt; omega)) +
            γ • cut2cFlagPt K'.n h' c₁ δ C'₂ (rim_L[r.val + 1]'(by have := r.isLt; omega))) := by
    clear hMan hUniqueSideTet hBdrySimpMem hIntSimpMem hRimMeta hPhiRim hTwoSided hSecTriMem
    by_cases hInt : isInt = true
    · let blockP : Fin us.length → List (ℝ × ℝ) := fun x =>
        let prev := (x.val + us.length - 1) % us.length
        let next := (x.val + 1) % us.length
        let v := us[x.val]'x.isLt
        let A := Q_u.getD prev p₀
        let B := Q_u.getD x.val p₀
        let C := Q_u.getD next p₀
        let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
        let m_B : ℝ × ℝ := (((p₀.1 + B.1) / 2), mBotZ u v b)
        let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let m := (wChainInt u v b).length
        cut2cwSubSegPts c_R m_B m ++ cut2cwSubSegPts m_B c_L m
      let blockC : Fin us.length → List (Finset (Fin K'.n)) := fun x =>
        let v := us[x.val]'x.isLt
        (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).dropLast
      have hPrim_eq : P_rim = (List.finRange us.length).flatMap blockP := by
        dsimp only [P_rim, cut2cwRimVerts2D, blockP]
        rw [if_pos hInt]
      have hCyc_eq : cycSimps = (List.finRange us.length).flatMap blockC :=
        hCyc_int (hIsIntTrue.mp hInt)
      have hm_spec : ∀ x : Fin us.length,
          let v := us[x.val]'x.isLt
          1 ≤ (wChainInt u v b).length ∧
          (wChainInt u v b).length + 1 = (tChainInt u v b).length ∧
          (blockP x).length = 2 * (wChainInt u v b).length ∧
          (blockC x).length = 2 * (wChainInt u v b).length := by
        intro x
        have hc := hGetIntChain x (Or.inl hInt)
        rcases hc with ⟨_, _, _, ht2, htw, _, _, _, _, _, _, _⟩
        have hw1 : 1 ≤ (wChainInt u (us[x.val]'x.isLt) b).length := by omega
        have hI := hIntRim (vMap (us[x.val]'x.isLt)) (tChainInt u (us[x.val]'x.isLt) b)
          (wChainInt u (us[x.val]'x.isLt) b) hw1 htw
        refine ⟨hw1, htw, ?_, ?_⟩
        · dsimp only [blockP]; simp only [List.length_append, cut2cwSubSegPts, List.length_map, List.length_finRange]; omega
        · dsimp only [blockC]; rw [List.length_dropLast, hI.1]; omega
      let off : ℕ → ℕ := fun j => (((List.finRange us.length).take j).map (fun x => (blockP x).length)).sum
      have hOffP := hFlatOff us.length blockP off (fun _ => rfl)
      have hOffC := hFlatOff us.length blockC off (fun j => by
        dsimp only [off]; congr 2; funext x; exact (hm_spec x).2.2.1.trans (hm_spec x).2.2.2.symm)
      have hoff_M : off us.length = M := by
        rw [hOffP.2.1, ← hPrim_eq]
      have hoff_lt_M : ∀ x : Fin us.length, off x.val + 2 * (wChainInt u (us[x.val]'x.isLt) b).length ≤ M := by
        intro x
        have hstep := hOffP.2.2.1 x
        rw [(hm_spec x).2.2.1] at hstep
        have hle := hOffP.2.2.2.1 (x.val + 1) us.length (by omega)
        omega
      intro i prev next v A B C m₁_2d c_R c_L rim_R rim_L
      have hprev_def : prev = (i.val + us.length - 1) % us.length := rfl
      have hnext_def : next = (i.val + 1) % us.length := rfl
      obtain ⟨hw1, htw, hblP, hblC⟩ := hm_spec i
      have hI := hIntRim (vMap v) (tChainInt u v b) (wChainInt u v b) hw1 htw
      let m := (wChainInt u v b).length
      have hm_def : m = (wChainInt u v b).length := rfl
      have hm_def_i : m = (wChainInt u (us[i.val]'i.isLt) b).length := rfl
      let R := cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)
      have hnot_BL : ¬ (isInt = false ∧ i.val = us.length - 1) := by rw [hInt]; simp
      have hnot_B0 : ¬ (isInt = false ∧ i.val = 0) := by rw [hInt]; simp
      have hR_eq : rim_R = (R.take (m + 1)).reverse := by dsimp only [rim_R, m, R]; rw [if_neg hnot_BL]
      have hL_eq : rim_L = R.drop m := by dsimp only [rim_L, m, R]; rw [if_neg hnot_B0]
      have hR_len : rim_R.length = m + 1 := by rw [hR_eq, List.length_reverse, List.length_take, hI.1]; omega
      have hL_len : rim_L.length = m + 1 := by rw [hL_eq, List.length_drop, hI.1]; omega
      have hoff_i_le : off i.val + 2 * m ≤ M := hoff_lt_M i
      refine ⟨?_, ?_⟩
      · intro _ r γ hγ S s₀ s₁
        have hS_def : S = rim_R.length - 1 := rfl
        have hS_eq : S = m := by omega
        have hr_lt : r.val < m := by have := r.isLt; omega
        let a := m - 1 - r.val
        have ha_def : a = m - 1 - r.val := rfl
        let idx := off i.val + a
        have hidx_def : idx = off i.val + a := rfl
        have hidx : idx < M := by omega
        have hmod : (idx + 1) % M = off i.val + (a + 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        let tailL := cut2cwSubSegPts m₁_2d c_L m
        have htail_len : 0 < tailL.length := by dsimp [tailL, cut2cwSubSegPts]; simp; omega
        have htail0 : tailL[0]'htail_len = m₁_2d := by
          dsimp [tailL]; rw [hSubSegFwd]; ext <;> simp
        have hRevPts := hSubSegRev c_R m₁_2d m hw1 tailL htail_len htail0 (blockP i) rfl r.val hr_lt
          (by rw [hblP]; omega) (by rw [hblP]; omega)
        have hP0 : P_rim[(idx + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
            (1 - s₀) • m₁_2d + s₀ • c_R := by
          rw [hGetEq hPrim_eq hmod _ (by rw [← hPrim_eq, ← hM_def]; omega),
            hOffP.2.2.2.2 i (a + 1) (by rw [hblP]; omega)]
          simpa [a, s₀, hS_eq] using hRevPts.2
        have hP1 : P_rim[idx]'hidx = (1 - s₁) • m₁_2d + s₁ • c_R := by
          rw [hGetEq hPrim_eq rfl hidx (by rw [← hPrim_eq]; exact hidx),
            hOffP.2.2.2.2 i a (by rw [hblP]; omega)]
          simpa [a, s₁, hS_eq] using hRevPts.1
        have hC0 : cycSimps[(idx + 1) % M]'(by rw [hLenCyc]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
            rim_R[r.val]'(by have := r.isLt; omega) := by
          rw [hGetEq hCyc_eq hmod _ (by rw [← hCyc_eq, hLenCyc]; omega),
            hOffC.2.2.2.2 i (a + 1) (by rw [hblC]; omega)]
          dsimp only [blockC]
          rw [List.getElem_dropLast,
            hGetEq hR_eq rfl (by have := r.isLt; omega) (by rw [← hR_eq]; have := r.isLt; omega),
            List.getElem_reverse, List.getElem_take]
          exact hGetEq rfl (by rw [List.length_take, hI.1]; omega) _ _
        have hC1 : cycSimps[idx]'(by rw [hLenCyc]; exact hidx) =
            rim_R[r.val + 1]'(by have := r.isLt; omega) := by
          rw [hGetEq hCyc_eq rfl _ (by rw [← hCyc_eq, hLenCyc]; exact hidx),
            hOffC.2.2.2.2 i a (by rw [hblC]; omega)]
          dsimp only [blockC]
          rw [List.getElem_dropLast,
            hGetEq hR_eq rfl (by have := r.isLt; omega) (by rw [← hR_eq]; have := r.isLt; omega),
            List.getElem_reverse, List.getElem_take]
          exact hGetEq rfl (by rw [List.length_take, hI.1]; omega) _ _
        exact hPsiChordRev idx hidx γ hγ _ _ _ _ hP0 hP1 hC0 hC1
      · intro _ r γ hγ S s₀ s₁
        have hS_def : S = rim_L.length - 1 := rfl
        have hS_eq : S = m := by omega
        have hr_lt : r.val < m := by have := r.isLt; omega
        let idx := off i.val + (m + r.val)
        have hidx_def : idx = off i.val + (m + r.val) := rfl
        have hidx : idx < M := by omega
        have hP0 : P_rim[idx]'hidx = (1 - s₀) • m₁_2d + s₀ • c_L := by
          rw [hGetEq hPrim_eq rfl hidx (by rw [← hPrim_eq]; exact hidx),
            hOffP.2.2.2.2 i (m + r.val) (by rw [hblP]; omega)]
          dsimp only [blockP]
          rw [List.getElem_append_right (by simp [cut2cwSubSegPts, v, m])]
          have hsub : m + r.val - (cut2cwSubSegPts c_R m₁_2d m).length = r.val := by
            simp [cut2cwSubSegPts]
          rw [hGetEq rfl hsub _ (by simp [cut2cwSubSegPts]; exact hr_lt), hSubSegFwd]
          simp [s₀, hS_eq, prev, next, v, A, B, C, m₁_2d, c_R, c_L, m]
        have hC0 : cycSimps[idx]'(by rw [hLenCyc]; exact hidx) =
            rim_L[r.val]'(by have := r.isLt; omega) := by
          rw [hGetEq hCyc_eq rfl _ (by rw [← hCyc_eq, hLenCyc]; exact hidx),
            hOffC.2.2.2.2 i (m + r.val) (by rw [hblC]; omega)]
          dsimp only [blockC]
          rw [List.getElem_dropLast,
            hGetEq hL_eq rfl (by have := r.isLt; omega) (by rw [← hL_eq]; have := r.isLt; omega),
            List.getElem_drop]
        by_cases hr1 : r.val + 1 < m
        · have hmod : (idx + 1) % M = off i.val + (m + (r.val + 1)) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hP1 : P_rim[(idx + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
              (1 - s₁) • m₁_2d + s₁ • c_L := by
            rw [hGetEq hPrim_eq hmod _ (by rw [← hPrim_eq, ← hM_def]; omega),
              hOffP.2.2.2.2 i (m + (r.val + 1)) (by rw [hblP]; omega)]
            dsimp only [blockP]
            rw [List.getElem_append_right (by simp [cut2cwSubSegPts, v, m])]
            have hsub : m + (r.val + 1) - (cut2cwSubSegPts c_R m₁_2d m).length = r.val + 1 := by
              simp [cut2cwSubSegPts]
            rw [hGetEq rfl hsub _ (by simp [cut2cwSubSegPts]; exact hr1), hSubSegFwd]
            simp [s₁, hS_eq, prev, next, v, A, B, C, m₁_2d, c_R, c_L, m]
          have hC1 : cycSimps[(idx + 1) % M]'(by rw [hLenCyc]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
              rim_L[r.val + 1]'(by have := r.isLt; omega) := by
            rw [hGetEq hCyc_eq hmod _ (by rw [← hCyc_eq, hLenCyc]; omega),
              hOffC.2.2.2.2 i (m + (r.val + 1)) (by rw [hblC]; omega)]
            dsimp only [blockC]
            rw [List.getElem_dropLast,
              hGetEq hL_eq rfl (by have := r.isLt; omega) (by rw [← hL_eq]; have := r.isLt; omega),
              List.getElem_drop]
          exact hPsiChord idx hidx γ hγ _ _ _ _ hP0 hP1 hC0 hC1
        · have hr1_eq : r.val + 1 = m := by omega
          have hs1_one : s₁ = 1 := by
            dsimp [s₁]; rw [hr1_eq, hS_eq, div_self (Nat.cast_ne_zero.mpr (by omega))]
          have hn_lt : next < us.length := Nat.mod_lt _ (by omega)
          let nxtFin : Fin us.length := ⟨next, hn_lt⟩
          have hnf_val : nxtFin.val = next := rfl
          have hoff_nxt_le : off next + 2 * (wChainInt u (us[nxtFin.val]'nxtFin.isLt) b).length ≤ M :=
            hoff_lt_M nxtFin
          have hw_nxt_pos : 1 ≤ (wChainInt u (us[nxtFin.val]'nxtFin.isLt) b).length := (hm_spec nxtFin).1
          have hoff_nxt_lt : off next < M := by omega
          have hidx1_eq : idx + 1 = off (i.val + 1) := by
            have hstep := hOffP.2.2.1 i
            rw [hblP] at hstep
            omega
          have hmod : (idx + 1) % M = off nxtFin.val + 0 := by
            rw [hidx1_eq, hnf_val]
            by_cases hlt_k : i.val + 1 < us.length
            · have hnxt : next = i.val + 1 := by rw [hnext_def]; exact Nat.mod_eq_of_lt hlt_k
              rw [← hnxt, Nat.mod_eq_of_lt hoff_nxt_lt]; omega
            · have hik : i.val + 1 = us.length := by omega
              have hnxt0 : next = 0 := by rw [hnext_def, hik, Nat.mod_self]
              rw [hik, hoff_M, Nat.mod_self, hnxt0, hOffP.1]
          have hprev_nxt : (next + us.length - 1) % us.length = i.val := by
            by_cases hlt_k : i.val + 1 < us.length
            · have hnxt : next = i.val + 1 := by rw [hnext_def]; exact Nat.mod_eq_of_lt hlt_k
              rw [hnxt, show i.val + 1 + us.length - 1 = us.length + i.val from by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
            · have hik : i.val + 1 = us.length := by omega
              have hnxt0 : next = 0 := by rw [hnext_def, hik, Nat.mod_self]
              rw [hnxt0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          have hP1 : P_rim[(idx + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
              (1 - s₁) • m₁_2d + s₁ • c_L := by
            rw [hs1_one,
              hGetEq hPrim_eq hmod _ (by rw [← hPrim_eq, ← hM_def, hnf_val]; omega),
              hOffP.2.2.2.2 nxtFin 0 (by rw [(hm_spec nxtFin).2.2.1]; omega)]
            dsimp only [blockP, nxtFin]
            rw [List.getElem_append_left (by simp [cut2cwSubSegPts]; exact hw_nxt_pos),
              hSubSegFwd, hprev_nxt]
            ext <;> simp [c_L, B, C]
          have hC1 : cycSimps[(idx + 1) % M]'(by rw [hLenCyc]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
              rim_L[r.val + 1]'(by have := r.isLt; omega) := by
            rw [hGetEq hCyc_eq hmod _ (by rw [← hCyc_eq, hLenCyc, hnf_val]; omega),
              hOffC.2.2.2.2 nxtFin 0 (by rw [(hm_spec nxtFin).2.2.2]; omega)]
            dsimp only [blockC, nxtFin]
            rw [List.getElem_dropLast]
            have hcor := hCornerEq i (Or.inl hInt)
            dsimp only at hcor
            have hnot_RN : ¬ (isInt = false ∧ next = us.length - 1) := by rw [hInt]; simp
            rw [if_neg hnot_B0, if_neg hnot_RN] at hcor
            let v₂ := us[next]'hn_lt
            let m₂ := (wChainInt u v₂ b).length
            have hm2_def : m₂ = (wChainInt u v₂ b).length := rfl
            let R₂ := cut2cIntEdgeRimSimps (vMap u) (vMap v₂) (tChainInt u v₂ b) (wChainInt u v₂ b)
            have hI₂ := hIntRim (vMap v₂) (tChainInt u v₂ b) (wChainInt u v₂ b)
              (hm_spec nxtFin).1 (hm_spec nxtFin).2.1
            have hlast_R₂ : ((R₂.take (m₂ + 1)).reverse).getLastD {vMap u, vMap v₂, vMap v} =
                R₂[0]'(by rw [hI₂.1]; dsimp [v₂] at hm2_def; omega) := by
              have hlen₂ : ((R₂.take (m₂ + 1)).reverse).length = m₂ + 1 := by
                rw [List.length_reverse, List.length_take, hI₂.1]; dsimp [v₂] at hm2_def; omega
              have hpos₂ : 0 < ((R₂.take (m₂ + 1)).reverse).length := by omega
              rw [hGetLastD ((R₂.take (m₂ + 1)).reverse) _ hpos₂, List.getElem_reverse, List.getElem_take]
              exact hGetEq rfl (by rw [List.length_take, hlen₂, hI₂.1]; dsimp [v₂] at hm2_def; omega) _ _
            have hlast_L : (R.drop m).getLastD {vMap u, vMap v, vMap v₂} =
                rim_L[r.val + 1]'(by have := r.isLt; omega) := by
              have hposL : 0 < (R.drop m).length := by rw [List.length_drop, hI.1]; omega
              rw [hGetLastD (R.drop m) _ hposL,
                hGetEq hL_eq.symm (by rw [List.length_drop, hI.1]; omega : (R.drop m).length - 1 = r.val + 1) _
                  (by have := r.isLt; omega)]
            rw [hlast_L, hlast_R₂] at hcor
            exact hcor.symm
          exact hPsiChord idx hidx γ hγ _ _ _ _ hP0 hP1 hC0 hC1
    · have hf : isInt = false := Bool.eq_false_iff.mpr hInt
      have hub : u ∈ cyc₂_m ∨ u ∈ cyc₂_p := hIsIntFalse.mp hf
      have h0 : 0 < us.length := by omega
      have hL : us.length - 1 < us.length := by omega
      obtain ⟨hIntMid, hBdry0, hBdryL, hArc0⟩ := hChains.2 hub
      let u₀ := us[0]'h0
      let u_last := us[us.length - 1]'hL
      have hcB0 := hBdry0 h0
      have hcBL := hBdryL hL
      have hArc := hArc0 h0 hL
      rcases hcB0 with ⟨ht1_0, htw_0, _, _, _, _, _, _, _⟩
      rcases hcBL with ⟨ht1_L, htw_L, _, _, _, _, _, _, _⟩
      rcases hArc with ⟨hb_len1, _, _, _, _, _, _⟩
      let m₀ := (wChainBdry u u₀ b).length
      have hm0_def : m₀ = (wChainBdry u u₀ b).length := rfl
      let m_last := (wChainBdry u u_last b).length
      have hmL_def : m_last = (wChainBdry u u_last b).length := rfl
      have hw0_pos : 1 ≤ m₀ := by dsimp [u₀] at hm0_def; omega
      have hwL_pos : 1 ≤ m_last := by dsimp [u_last] at hmL_def; omega
      have hB0_rim := hBdryRim (vMap u₀) (tChainBdry u u₀ b) (wChainBdry u u₀ b) hw0_pos htw_0
      have hBL_rim := hBdryRim (vMap u_last) (tChainBdry u u_last b) (wChainBdry u u_last b) hwL_pos htw_L
      let B₀_pt := Q_u.getD 0 p₀
      let C₀_pt := Q_u.getD 1 p₀
      let m_lid₀ : ℝ × ℝ := (((p₀.1 + B₀_pt.1) / 2), mBotZ u u₀ b)
      let c₀ := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B₀_pt + (1 / 3 : ℝ) • C₀_pt
      let S₀ := 2 * m₀ - 1
      have hS0_def : S₀ = 2 * m₀ - 1 := rfl
      let piece1 := cut2cwSubSegPts m_lid₀ c₀ S₀
      let midBlockP : Fin (us.length - 2) → List (ℝ × ℝ) := fun j =>
        let idx := j.val + 1
        let v := us[idx]'(by omega)
        let A := Q_u.getD (idx - 1) p₀
        let B := Q_u.getD idx p₀
        let C := Q_u.getD (idx + 1) p₀
        let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
        let m_B : ℝ × ℝ := (((p₀.1 + B.1) / 2), mBotZ u v b)
        let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let m := (wChainInt u v b).length
        cut2cwSubSegPts c_R m_B m ++ cut2cwSubSegPts m_B c_L m
      let piece2 := (List.finRange (us.length - 2)).flatMap midBlockP
      let A_last := Q_u.getD (us.length - 2) p₀
      let B_last := Q_u.getD (us.length - 1) p₀
      let c_last := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A_last + (1 / 3 : ℝ) • B_last
      let m_lid_last : ℝ × ℝ := (((p₀.1 + B_last.1) / 2), mBotZ u u_last b)
      let S_last := 2 * m_last - 1
      have hSL_def : S_last = 2 * m_last - 1 := rfl
      let piece3 := cut2cwSubSegPts c_last m_lid_last S_last ++ [m_lid_last]
      let rev := (bChainOf u b).reverse
      let piece4 := (List.finRange rev.length).flatMap (fun r =>
        let w_r := rev[r.val]'r.isLt
        let P_r : ℝ × ℝ := (p₀.1, pVertZ u w_r)
        if hr : r.val + 1 < rev.length then
          let P_nxt : ℝ × ℝ := (p₀.1, pVertZ u (rev[r.val + 1]'hr))
          [P_r, (1 / 2 : ℝ) • P_r + (1 / 2 : ℝ) • P_nxt]
        else [P_r])
      let bdry1 := (cut2cBdryEdgeRimSimps (vMap u) (vMap u₀)
        (tChainBdry u u₀ b) (wChainBdry u u₀ b)).dropLast
      let midBlockC : Fin (us.length - 2) → List (Finset (Fin K'.n)) := fun j =>
        let v := us[j.val + 1]'(by omega)
        (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).dropLast
      let mid := (List.finRange (us.length - 2)).flatMap midBlockC
      let bdry3 := (cut2cBdryEdgeRimSimps (vMap u) (vMap u_last)
        (tChainBdry u u_last b) (wChainBdry u u_last b)).reverse
      let arc4 := cut2cBdryArcRimSimps (vMap u) (bChainOf u b)
      have hPrim_eq : P_rim = piece1 ++ piece2 ++ piece3 ++ piece4 := by
        dsimp only [P_rim, cut2cwRimVerts2D]
        simp only [hf, Bool.false_eq_true, hus3, ↓reduceIte, ↓reduceDIte]
        rfl
      have hCyc_eq : cycSimps = bdry1 ++ mid ++ bdry3 ++ arc4 := hCyc_bdry h0 hL hub
      have hmid_spec : ∀ j : Fin (us.length - 2),
          let v := us[j.val + 1]'(by omega)
          1 ≤ (wChainInt u v b).length ∧
          (wChainInt u v b).length + 1 = (tChainInt u v b).length ∧
          (midBlockP j).length = 2 * (wChainInt u v b).length ∧
          (midBlockC j).length = 2 * (wChainInt u v b).length := by
        intro j
        have hj_lt := j.isLt
        have hc := hIntMid ⟨j.val + 1, by omega⟩ (by simp) (by dsimp only; omega)
        dsimp only at hc
        rcases hc with ⟨_, _, _, ht2, htw, _, _, _, _, _, _, _⟩
        have hw1 : 1 ≤ (wChainInt u (us[j.val + 1]'(by omega)) b).length := by omega
        have hI := hIntRim (vMap (us[j.val + 1]'(by omega)))
          (tChainInt u (us[j.val + 1]'(by omega)) b) (wChainInt u (us[j.val + 1]'(by omega)) b) hw1 htw
        refine ⟨hw1, htw, ?_, ?_⟩
        · dsimp only [midBlockP]; simp only [List.length_append, cut2cwSubSegPts, List.length_map, List.length_finRange]; omega
        · dsimp only [midBlockC]; rw [List.length_dropLast, hI.1]; omega
      let offM : ℕ → ℕ := fun q => (((List.finRange (us.length - 2)).take q).map (fun j => (midBlockP j).length)).sum
      have hOffMP := hFlatOff (us.length - 2) midBlockP offM (fun _ => rfl)
      have hOffMC := hFlatOff (us.length - 2) midBlockC offM (fun q => by
        dsimp only [offM]; congr 2; funext j; exact (hmid_spec j).2.2.1.trans (hmid_spec j).2.2.2.symm)
      have hp1_len : piece1.length = S₀ := by simp [piece1, cut2cwSubSegPts]
      have hb1_len : bdry1.length = S₀ := by
        dsimp [bdry1, S₀, m₀, u₀]; rw [List.length_dropLast, hB0_rim.1]
      have hp2_len : piece2.length = offM (us.length - 2) := hOffMP.2.1.symm
      have hm_len : mid.length = piece2.length := by rw [← hOffMC.2.1, hp2_len]
      have hp2_ge2 : 2 ≤ piece2.length := by
        let z0 : Fin (us.length - 2) := ⟨0, by omega⟩
        have hstep0 : offM 1 = offM 0 + (midBlockP z0).length := hOffMP.2.2.1 z0
        have hle0 : offM 1 ≤ offM (us.length - 2) := hOffMP.2.2.2.1 1 (us.length - 2) (by omega)
        have hw_mid0 := (hmid_spec z0).1
        have hbl_mid0 := (hmid_spec z0).2.2.1
        calc 2 = 2 * 1 := rfl
          _ ≤ 2 * (wChainInt u (us[z0.val + 1]'(by omega)) b).length := Nat.mul_le_mul_left 2 hw_mid0
          _ = (midBlockP z0).length := hbl_mid0.symm
          _ = 0 + (midBlockP z0).length := (Nat.zero_add _).symm
          _ = offM 0 + (midBlockP z0).length := congrArg (· + (midBlockP z0).length) hOffMP.1.symm
          _ = offM 1 := hstep0.symm
          _ ≤ offM (us.length - 2) := hle0
          _ = piece2.length := hp2_len.symm
      have hp3_len : piece3.length = 2 * m_last := by
        dsimp [piece3]; simp [cut2cwSubSegPts]; omega
      have hb3_len : bdry3.length = 2 * m_last := by
        dsimp [bdry3]; rw [List.length_reverse, hBL_rim.1]
      have hrev_pos : 1 ≤ rev.length := by dsimp [rev]; rw [List.length_reverse]; exact hb_len1
      have hp4_spec := hPiece4Shape rev.length hrev_pos
        (fun r => ((p₀.1, pVertZ u (rev[r.val]'r.isLt)) : ℝ × ℝ))
        (fun r hr => (1 / 2 : ℝ) • ((p₀.1, pVertZ u (rev[r.val]'r.isLt)) : ℝ × ℝ) +
                     (1 / 2 : ℝ) • ((p₀.1, pVertZ u (rev[r.val + 1]'hr)) : ℝ × ℝ))
        piece4 rfl
      have hp4_len : piece4.length = 2 * rev.length - 1 := hp4_spec.1
      obtain ⟨hAppP_len, hAppP_1, hAppP_2, hAppP_3, hAppP_4⟩ :=
        hApp4 piece1 piece2 piece3 piece4 P_rim hPrim_eq
      obtain ⟨hAppC_len, hAppC_1, hAppC_2, hAppC_3, hAppC_4⟩ :=
        hApp4 bdry1 mid bdry3 arc4 cycSimps hCyc_eq
      let o₁ := piece1.length
      have ho1_def : o₁ = piece1.length := rfl
      let o₂ := o₁ + piece2.length
      have ho2_def : o₂ = o₁ + piece2.length := rfl
      let o₃ := o₂ + piece3.length
      have ho3_def : o₃ = o₂ + piece3.length := rfl
      have ho1_eq : bdry1.length = o₁ := by omega
      have ho2_eq : bdry1.length + mid.length = o₂ := by omega
      have ho3_eq : bdry1.length + mid.length + bdry3.length = o₃ := by omega
      have hM_eq : M = o₃ + piece4.length := by omega
      have ho3_lt_M : o₃ < M := by omega
      intro i prev next v A B C m₁_2d c_R c_L rim_R rim_L
      have hprev_def : prev = (i.val + us.length - 1) % us.length := rfl
      have hnext_def : next = (i.val + 1) % us.length := rfl
      refine ⟨?_, ?_⟩
      · intro hR_guard r γ hγ S s₀ s₁
        have hS_def : S = rim_R.length - 1 := rfl
        have hi_pos : 0 < i.val := by
          rcases hR_guard with ht | hp
          · rw [hf] at ht; cases ht
          · exact hp
        have hprev_eq : prev = i.val - 1 := by
          rw [hprev_def, show i.val + us.length - 1 = us.length + (i.val - 1) from by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        by_cases hiL : i.val = us.length - 1
        · have hv_eq : v = u_last := hGetEq rfl hiL i.isLt hL
          have hR_eq : rim_R = cut2cBdryEdgeRimSimps (vMap u) (vMap u_last)
              (tChainBdry u u_last b) (wChainBdry u u_last b) := by
            dsimp only [rim_R]; rw [if_pos ⟨hf, hiL⟩, hv_eq]
          have hR_len : rim_R.length = 2 * m_last := by rw [hR_eq, hBL_rim.1]
          have hS_eq : S = S_last := by omega
          have hr_lt : r.val < S_last := by have := r.isLt; omega
          let a := S_last - 1 - r.val
          have ha_def : a = S_last - 1 - r.val := rfl
          let idx := o₂ + a
          have hidx_def : idx = o₂ + a := rfl
          have ha_lt_p3 : a + 1 < piece3.length := by omega
          have hidx : idx < M := by omega
          have hmod : (idx + 1) % M = (piece1.length + piece2.length) + (a + 1) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hA_eq : A = A_last := by
            have hsub2 : us.length - 1 - 1 = us.length - 2 := by omega
            dsimp [A, A_last]; rw [hprev_eq, hiL, hsub2]
          have hB_eq : B = B_last := by dsimp [B, B_last]; rw [hiL]
          have hm1_eq : m₁_2d = m_lid_last := by dsimp [m₁_2d, m_lid_last]; rw [hB_eq, hv_eq]
          have hcR_eq : c_R = c_last := by dsimp [c_R, c_last]; rw [hA_eq, hB_eq]
          have hRevPts := hSubSegRev c_last m_lid_last S_last (by omega)
            [m_lid_last] (by simp) rfl piece3 rfl r.val hr_lt (by omega) ha_lt_p3
          have hP0 : P_rim[(idx + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
              (1 - s₀) • m₁_2d + s₀ • c_R := by
            rw [hGetEq rfl hmod _ (by omega), hAppP_3 (a + 1) ha_lt_p3, hm1_eq, hcR_eq]
            simpa [a, s₀, hS_eq] using hRevPts.2
          have hP1 : P_rim[idx]'hidx = (1 - s₁) • m₁_2d + s₁ • c_R := by
            rw [hAppP_3 a (by omega), hm1_eq, hcR_eq]
            simpa [a, s₁, hS_eq] using hRevPts.1
          have hC0 : cycSimps[(idx + 1) % M]'(by rw [hLenCyc]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
              rim_R[r.val]'(by have := r.isLt; omega) := by
            have hmodC : (idx + 1) % M = (bdry1.length + mid.length) + (a + 1) := by omega
            rw [hGetEq rfl hmodC _ (by rw [hLenCyc]; omega),
              hAppC_3 (a + 1) (by omega)]
            dsimp only [bdry3]
            rw [List.getElem_reverse,
              hGetEq hR_eq rfl (by have := r.isLt; omega) (by rw [← hR_eq]; have := r.isLt; omega)]
            exact hGetEq rfl (by rw [hBL_rim.1]; omega) _ _
          have hC1 : cycSimps[idx]'(by rw [hLenCyc]; exact hidx) =
              rim_R[r.val + 1]'(by have := r.isLt; omega) := by
            have hidxC : idx = (bdry1.length + mid.length) + a := by omega
            rw [hGetEq rfl hidxC _ (by rw [hLenCyc]; omega),
              hAppC_3 a (by omega)]
            dsimp only [bdry3]
            rw [List.getElem_reverse,
              hGetEq hR_eq rfl (by have := r.isLt; omega) (by rw [← hR_eq]; have := r.isLt; omega)]
            exact hGetEq rfl (by rw [hBL_rim.1]; omega) _ _
          exact hPsiChordRev idx hidx γ hγ _ _ _ _ hP0 hP1 hC0 hC1
        · let j : Fin (us.length - 2) := ⟨i.val - 1, by omega⟩
          have hj_def : j.val = i.val - 1 := rfl
          have hj_idx : j.val + 1 = i.val := by omega
          obtain ⟨hw1, htw, hblP, hblC⟩ := hmid_spec j
          have hv_j : us[j.val + 1]'(by omega) = v := hGetEq rfl hj_idx _ i.isLt
          rw [hv_j] at hw1 htw hblP hblC
          have hI := hIntRim (vMap v) (tChainInt u v b) (wChainInt u v b) hw1 htw
          let m := (wChainInt u v b).length
          have hm_def : m = (wChainInt u v b).length := rfl
          let R := cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)
          have hR_eq : rim_R = (R.take (m + 1)).reverse := by
            dsimp only [rim_R, m, R]; rw [if_neg (fun h => hiL h.2)]
          have hR_len : rim_R.length = m + 1 := by rw [hR_eq, List.length_reverse, List.length_take, hI.1]; omega
          have hS_eq : S = m := by omega
          have hr_lt : r.val < m := by have := r.isLt; omega
          let a := m - 1 - r.val
          have ha_def : a = m - 1 - r.val := rfl
          have hoff_j_le : offM j.val + 2 * m ≤ piece2.length := by
            have hstep := hOffMP.2.2.1 j
            rw [hblP] at hstep
            have hle := hOffMP.2.2.2.1 (j.val + 1) (us.length - 2) (by omega)
            omega
          let idx := o₁ + (offM j.val + a)
          have hidx_def : idx = o₁ + (offM j.val + a) := rfl
          have hidx : idx < M := by omega
          have hmod : (idx + 1) % M = piece1.length + (offM j.val + (a + 1)) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hnxt_eq : next = i.val + 1 := by rw [hnext_def]; exact Nat.mod_eq_of_lt (by omega)
          let tailL := cut2cwSubSegPts m₁_2d c_L m
          have htail_len : 0 < tailL.length := by dsimp [tailL, cut2cwSubSegPts]; simp; omega
          have htail0 : tailL[0]'htail_len = m₁_2d := by dsimp [tailL]; rw [hSubSegFwd]; ext <;> simp
          have hblk_eq : midBlockP j = cut2cwSubSegPts c_R m₁_2d m ++ tailL := by
            dsimp only [midBlockP, tailL, c_R, m₁_2d, c_L, A, B, C, m, v]
            simp only [hj_idx, hprev_eq, hnxt_eq]
          have hRevPts := hSubSegRev c_R m₁_2d m hw1 tailL htail_len htail0 (midBlockP j) hblk_eq
            r.val hr_lt (by rw [hblP]; omega) (by rw [hblP]; omega)
          have hP0 : P_rim[(idx + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
              (1 - s₀) • m₁_2d + s₀ • c_R := by
            rw [hGetEq rfl hmod _ (by omega),
              hAppP_2 (offM j.val + (a + 1)) (by omega),
              hOffMP.2.2.2.2 j (a + 1) (by rw [hblP]; omega)]
            simpa [s₀, hS_eq, a] using hRevPts.2
          have hP1 : P_rim[idx]'hidx = (1 - s₁) • m₁_2d + s₁ • c_R := by
            rw [hAppP_2 (offM j.val + a) (by omega),
              hOffMP.2.2.2.2 j a (by rw [hblP]; omega)]
            simpa [s₁, hS_eq, a] using hRevPts.1
          have hC0 : cycSimps[(idx + 1) % M]'(by rw [hLenCyc]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
              rim_R[r.val]'(by have := r.isLt; omega) := by
            have hmodC : (idx + 1) % M = bdry1.length + (offM j.val + (a + 1)) := by omega
            rw [hGetEq rfl hmodC _ (by rw [hLenCyc]; omega),
              hAppC_2 (offM j.val + (a + 1)) (by omega),
              hOffMC.2.2.2.2 j (a + 1) (by rw [hblC]; omega)]
            dsimp only [midBlockC]
            simp only [hv_j]
            rw [List.getElem_dropLast,
              hGetEq hR_eq rfl (by have := r.isLt; omega) (by rw [← hR_eq]; have := r.isLt; omega),
              List.getElem_reverse, List.getElem_take]
            exact hGetEq rfl (by rw [List.length_take, hI.1]; omega) _ _
          have hC1 : cycSimps[idx]'(by rw [hLenCyc]; exact hidx) =
              rim_R[r.val + 1]'(by have := r.isLt; omega) := by
            have hidxC : idx = bdry1.length + (offM j.val + a) := by omega
            rw [hGetEq rfl hidxC _ (by rw [hLenCyc]; omega),
              hAppC_2 (offM j.val + a) (by omega),
              hOffMC.2.2.2.2 j a (by rw [hblC]; omega)]
            dsimp only [midBlockC]
            simp only [hv_j]
            rw [List.getElem_dropLast,
              hGetEq hR_eq rfl (by have := r.isLt; omega) (by rw [← hR_eq]; have := r.isLt; omega),
              List.getElem_reverse, List.getElem_take]
            exact hGetEq rfl (by rw [List.length_take, hI.1]; omega) _ _
          exact hPsiChordRev idx hidx γ hγ _ _ _ _ hP0 hP1 hC0 hC1
      · intro hL_guard r γ hγ S s₀ s₁
        have hS_def : S = rim_L.length - 1 := rfl
        have hi_lt : i.val + 1 < us.length := by
          rcases hL_guard with ht | hlt
          · rw [hf] at ht; cases ht
          · exact hlt
        have hnxt_eq : next = i.val + 1 := by rw [hnext_def]; exact Nat.mod_eq_of_lt hi_lt
        by_cases hi0 : i.val = 0
        · have hv_eq : v = u₀ := hGetEq rfl hi0 i.isLt h0
          have hL_eq : rim_L = cut2cBdryEdgeRimSimps (vMap u) (vMap u₀)
              (tChainBdry u u₀ b) (wChainBdry u u₀ b) := by
            dsimp only [rim_L]; rw [if_pos ⟨hf, hi0⟩, hv_eq]
          have hL_len : rim_L.length = 2 * m₀ := by rw [hL_eq, hB0_rim.1]
          have hS_eq : S = S₀ := by omega
          have hr_lt : r.val < S₀ := by have := r.isLt; omega
          let idx := r.val
          have hidx_def : idx = r.val := rfl
          have hidx : idx < M := by omega
          have hB_eq : B = B₀_pt := by dsimp [B, B₀_pt]; rw [hi0]
          have hC_eq : C = C₀_pt := by dsimp [C, C₀_pt]; rw [hnxt_eq, hi0]
          have hm1_eq : m₁_2d = m_lid₀ := by dsimp [m₁_2d, m_lid₀]; rw [hB_eq, hv_eq]
          have hcL_eq : c_L = c₀ := by dsimp [c_L, c₀]; rw [hB_eq, hC_eq]
          have hP0 : P_rim[idx]'hidx = (1 - s₀) • m₁_2d + s₀ • c_L := by
            rw [hAppP_1 idx (by omega), hm1_eq, hcL_eq]
            dsimp only [piece1]; rw [hSubSegFwd]; simp [s₀, hS_eq, idx]
          have hC0 : cycSimps[idx]'(by rw [hLenCyc]; exact hidx) =
              rim_L[r.val]'(by have := r.isLt; omega) := by
            rw [hAppC_1 idx (by omega)]
            dsimp only [bdry1, idx]
            rw [List.getElem_dropLast,
              hGetEq hL_eq rfl (by have := r.isLt; omega) (by rw [← hL_eq]; have := r.isLt; omega)]
          by_cases hr1 : r.val + 1 < S₀
          · have hmod : (idx + 1) % M = r.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hP1 : P_rim[(idx + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
                (1 - s₁) • m₁_2d + s₁ • c_L := by
              rw [hGetEq rfl hmod _ (by omega),
                hAppP_1 (r.val + 1) (by omega), hm1_eq, hcL_eq]
              dsimp only [piece1]; rw [hSubSegFwd]; simp [s₁, hS_eq]
            have hC1 : cycSimps[(idx + 1) % M]'(by rw [hLenCyc]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
                rim_L[r.val + 1]'(by have := r.isLt; omega) := by
              rw [hGetEq rfl hmod _ (by rw [hLenCyc]; omega),
                hAppC_1 (r.val + 1) (by omega)]
              dsimp only [bdry1]
              rw [List.getElem_dropLast,
                hGetEq hL_eq rfl (by have := r.isLt; omega) (by rw [← hL_eq]; have := r.isLt; omega)]
            exact hPsiChord idx hidx γ hγ _ _ _ _ hP0 hP1 hC0 hC1
          · have hr1_eq : r.val + 1 = S₀ := by omega
            have hs1_one : s₁ = 1 := by
              dsimp [s₁]; rw [hr1_eq, hS_eq, div_self (Nat.cast_ne_zero.mpr (by omega))]
            have hmod : (idx + 1) % M = piece1.length + 0 := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            let j0 : Fin (us.length - 2) := ⟨0, by omega⟩
            have hj0_def : j0.val = 0 := rfl
            have hP1 : P_rim[(idx + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
                (1 - s₁) • m₁_2d + s₁ • c_L := by
              rw [hs1_one, hGetEq rfl hmod _ (by omega),
                hAppP_2 0 (by omega)]
              have h0_off : 0 = offM j0.val + 0 := by rw [hj0_def, hOffMP.1]
              rw [hGetEq rfl h0_off _ (by omega),
                hOffMP.2.2.2.2 j0 0 (by rw [(hmid_spec j0).2.2.1]; have := (hmid_spec j0).1; omega)]
              dsimp only [midBlockP, j0]
              rw [List.getElem_append_left (by simp [cut2cwSubSegPts]; exact (hmid_spec j0).1),
                hSubSegFwd, hcL_eq]
              ext <;> simp [c₀, B₀_pt, C₀_pt]
            have hC1 : cycSimps[(idx + 1) % M]'(by rw [hLenCyc]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
                rim_L[r.val + 1]'(by have := r.isLt; omega) := by
              have hmodC : (idx + 1) % M = bdry1.length + (offM j0.val + 0) := by
                rw [hj0_def, hOffMP.1]; omega
              rw [hGetEq rfl hmodC _ (by rw [hLenCyc]; omega),
                hAppC_2 (offM j0.val + 0) (by rw [hj0_def, hOffMP.1]; omega),
                hOffMC.2.2.2.2 j0 0 (by rw [(hmid_spec j0).2.2.2]; have := (hmid_spec j0).1; omega)]
              dsimp only [midBlockC, j0]
              rw [List.getElem_dropLast]
              have hcor := hCornerEq i (Or.inr hi_lt)
              dsimp only at hcor
              have hnxt_1 : next = 1 := by omega
              have hnot_RN : ¬ (isInt = false ∧ next = us.length - 1) := by intro h; have := h.2; omega
              rw [if_pos ⟨hf, hi0⟩, if_neg hnot_RN] at hcor
              let v₁_nxt := us[next]'(Nat.mod_lt _ (by omega))
              have hv1_eq : us[0 + 1]'(by omega) = v₁_nxt := hGetEq rfl hnxt_1.symm _ _
              let m₁ := (wChainInt u v₁_nxt b).length
              have hm1_def : m₁ = (wChainInt u v₁_nxt b).length := rfl
              let R₁ := cut2cIntEdgeRimSimps (vMap u) (vMap v₁_nxt) (tChainInt u v₁_nxt b) (wChainInt u v₁_nxt b)
              have hm1_spec := hmid_spec j0
              dsimp only [j0] at hm1_spec
              rw [hv1_eq] at hm1_spec
              have hI₁ := hIntRim (vMap v₁_nxt) (tChainInt u v₁_nxt b) (wChainInt u v₁_nxt b)
                hm1_spec.1 hm1_spec.2.1
              have hR1_eq : cut2cIntEdgeRimSimps (vMap u) (vMap (us[0 + 1]'(by omega)))
                  (tChainInt u (us[0 + 1]'(by omega)) b) (wChainInt u (us[0 + 1]'(by omega)) b) = R₁ := by
                dsimp only [R₁]; rw [hv1_eq]
              rw [hGetEq hR1_eq rfl _ (by dsimp only [R₁]; rw [hI₁.1]; have := hm1_spec.1; omega)]
              have hlast_R₁ : ((R₁.take (m₁ + 1)).reverse).getLastD {vMap u, vMap v₁_nxt, vMap v} =
                  R₁[0]'(by rw [hI₁.1]; have := hm1_spec.1; omega) := by
                have hlen₁ : ((R₁.take (m₁ + 1)).reverse).length = m₁ + 1 := by
                  rw [List.length_reverse, List.length_take, hI₁.1]; have := hm1_spec.1; omega
                have hpos₁ : 0 < ((R₁.take (m₁ + 1)).reverse).length := by omega
                rw [hGetLastD ((R₁.take (m₁ + 1)).reverse) _ hpos₁, List.getElem_reverse, List.getElem_take]
                exact hGetEq rfl (by rw [List.length_take, hlen₁, hI₁.1]; have := hm1_spec.1; omega) _ _
              have hlast_L : (cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry u v b) (wChainBdry u v b)).getLastD
                  {vMap u, vMap v, vMap v₁_nxt} = rim_L[r.val + 1]'(by have := r.isLt; omega) := by
                simp only [hv_eq]
                let B₀_list := cut2cBdryEdgeRimSimps (vMap u) (vMap u₀) (tChainBdry u u₀ b) (wChainBdry u u₀ b)
                have hposB : 0 < B₀_list.length := by dsimp [B₀_list]; rw [hB0_rim.1]; omega
                rw [hGetLastD B₀_list _ hposB,
                  hGetEq hL_eq.symm (by dsimp [B₀_list]; rw [hB0_rim.1]; omega : B₀_list.length - 1 = r.val + 1) _
                    (by have := r.isLt; omega)]
              rw [hlast_L, hlast_R₁] at hcor
              exact hcor.symm
            exact hPsiChord idx hidx γ hγ _ _ _ _ hP0 hP1 hC0 hC1
        · let j : Fin (us.length - 2) := ⟨i.val - 1, by omega⟩
          have hj_def : j.val = i.val - 1 := rfl
          have hj_idx : j.val + 1 = i.val := by omega
          obtain ⟨hw1, htw, hblP, hblC⟩ := hmid_spec j
          have hv_j : us[j.val + 1]'(by omega) = v := hGetEq rfl hj_idx _ i.isLt
          rw [hv_j] at hw1 htw hblP hblC
          have hI := hIntRim (vMap v) (tChainInt u v b) (wChainInt u v b) hw1 htw
          let m := (wChainInt u v b).length
          have hm_def : m = (wChainInt u v b).length := rfl
          let R := cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)
          have hL_eq : rim_L = R.drop m := by
            dsimp only [rim_L, m, R]; rw [if_neg (fun h => hi0 h.2)]
          have hL_len : rim_L.length = m + 1 := by rw [hL_eq, List.length_drop, hI.1]; omega
          have hS_eq : S = m := by omega
          have hr_lt : r.val < m := by have := r.isLt; omega
          have hprev_eq : prev = i.val - 1 := by
            rw [hprev_def, show i.val + us.length - 1 = us.length + (i.val - 1) from by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hoff_j_le : offM j.val + 2 * m ≤ piece2.length := by
            have hstep := hOffMP.2.2.1 j
            rw [hblP] at hstep
            have hle := hOffMP.2.2.2.1 (j.val + 1) (us.length - 2) (by omega)
            omega
          let idx := o₁ + (offM j.val + (m + r.val))
          have hidx_def : idx = o₁ + (offM j.val + (m + r.val)) := rfl
          have hidx : idx < M := by omega
          have hblk_eq : midBlockP j = cut2cwSubSegPts c_R m₁_2d m ++ cut2cwSubSegPts m₁_2d c_L m := by
            dsimp only [midBlockP, c_R, m₁_2d, c_L, A, B, C, m, v]
            simp only [hj_idx, hprev_eq, hnxt_eq]
          have hP0 : P_rim[idx]'hidx = (1 - s₀) • m₁_2d + s₀ • c_L := by
            rw [hAppP_2 (offM j.val + (m + r.val)) (by omega),
              hOffMP.2.2.2.2 j (m + r.val) (by rw [hblP]; omega),
              hGetEq hblk_eq rfl _ (by rw [← hblk_eq, hblP]; omega),
              List.getElem_append_right (by simp [cut2cwSubSegPts])]
            have hsub : m + r.val - (cut2cwSubSegPts c_R m₁_2d m).length = r.val := by
              simp [cut2cwSubSegPts]
            rw [hGetEq rfl hsub _ (by simp [cut2cwSubSegPts]; exact hr_lt), hSubSegFwd]
            simp [s₀, hS_eq]
          have hC0 : cycSimps[idx]'(by rw [hLenCyc]; exact hidx) =
              rim_L[r.val]'(by have := r.isLt; omega) := by
            have hidxC : idx = bdry1.length + (offM j.val + (m + r.val)) := by omega
            rw [hGetEq rfl hidxC _ (by rw [hLenCyc]; omega),
              hAppC_2 (offM j.val + (m + r.val)) (by omega),
              hOffMC.2.2.2.2 j (m + r.val) (by rw [hblC]; omega)]
            dsimp only [midBlockC]
            simp only [hv_j]
            rw [List.getElem_dropLast,
              hGetEq hL_eq rfl (by have := r.isLt; omega) (by rw [← hL_eq]; have := r.isLt; omega),
              List.getElem_drop]
          by_cases hr1 : r.val + 1 < m
          · have hmod : (idx + 1) % M = piece1.length + (offM j.val + (m + (r.val + 1))) := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hP1 : P_rim[(idx + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
                (1 - s₁) • m₁_2d + s₁ • c_L := by
              rw [hGetEq rfl hmod _ (by omega),
                hAppP_2 (offM j.val + (m + (r.val + 1))) (by omega),
                hOffMP.2.2.2.2 j (m + (r.val + 1)) (by rw [hblP]; omega),
                hGetEq hblk_eq rfl _ (by rw [← hblk_eq, hblP]; omega),
                List.getElem_append_right (by simp [cut2cwSubSegPts])]
              have hsub : m + (r.val + 1) - (cut2cwSubSegPts c_R m₁_2d m).length = r.val + 1 := by
                simp [cut2cwSubSegPts]
              rw [hGetEq rfl hsub _ (by simp [cut2cwSubSegPts]; exact hr1), hSubSegFwd]
              simp [s₁, hS_eq]
            have hC1 : cycSimps[(idx + 1) % M]'(by rw [hLenCyc]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
                rim_L[r.val + 1]'(by have := r.isLt; omega) := by
              have hmodC : (idx + 1) % M = bdry1.length + (offM j.val + (m + (r.val + 1))) := by omega
              rw [hGetEq rfl hmodC _ (by rw [hLenCyc]; omega),
                hAppC_2 (offM j.val + (m + (r.val + 1))) (by omega),
                hOffMC.2.2.2.2 j (m + (r.val + 1)) (by rw [hblC]; omega)]
              dsimp only [midBlockC]
              simp only [hv_j]
              rw [List.getElem_dropLast,
                hGetEq hL_eq rfl (by have := r.isLt; omega) (by rw [← hL_eq]; have := r.isLt; omega),
                List.getElem_drop]
            exact hPsiChord idx hidx γ hγ _ _ _ _ hP0 hP1 hC0 hC1
          · have hr1_eq : r.val + 1 = m := by omega
            have hs1_one : s₁ = 1 := by
              dsimp [s₁]; rw [hr1_eq, hS_eq, div_self (Nat.cast_ne_zero.mpr (by omega))]
            have hidx1_eq : idx + 1 = o₁ + offM (j.val + 1) := by
              have hstep := hOffMP.2.2.1 j
              rw [hblP] at hstep
              omega
            by_cases hj1 : j.val + 1 < us.length - 2
            · let j_nxt : Fin (us.length - 2) := ⟨j.val + 1, hj1⟩
              have hjn_def : j_nxt.val = j.val + 1 := rfl
              have hoff_jn_lt : offM j_nxt.val < piece2.length := by
                have hstep := hOffMP.2.2.1 j_nxt
                have hle := hOffMP.2.2.2.1 (j_nxt.val + 1) (us.length - 2) (by omega)
                have hw_n := (hmid_spec j_nxt).1
                have hbl_n := (hmid_spec j_nxt).2.2.1
                omega
              have hmod : (idx + 1) % M = piece1.length + (offM j_nxt.val + 0) := by
                rw [hidx1_eq, ← hjn_def, Nat.mod_eq_of_lt (by omega)]; omega
              have hP1 : P_rim[(idx + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
                  (1 - s₁) • m₁_2d + s₁ • c_L := by
                rw [hs1_one, hGetEq rfl hmod _ (by omega),
                  hAppP_2 (offM j_nxt.val + 0) (by omega),
                  hOffMP.2.2.2.2 j_nxt 0 (by rw [(hmid_spec j_nxt).2.2.1]; have := (hmid_spec j_nxt).1; omega)]
                dsimp only [midBlockP, j_nxt]
                rw [List.getElem_append_left (by simp [cut2cwSubSegPts]; exact (hmid_spec j_nxt).1), hSubSegFwd]
                simp only [Nat.cast_zero, zero_div, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
                have hi1 : j.val + 1 + 1 - 1 = i.val := by omega
                have hi2 : j.val + 1 + 1 = next := by omega
                rw [hi1, hi2]
              have hC1 : cycSimps[(idx + 1) % M]'(by rw [hLenCyc]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
                  rim_L[r.val + 1]'(by have := r.isLt; omega) := by
                have hmodC : (idx + 1) % M = bdry1.length + (offM j_nxt.val + 0) := by omega
                rw [hGetEq rfl hmodC _ (by rw [hLenCyc]; omega),
                  hAppC_2 (offM j_nxt.val + 0) (by omega),
                  hOffMC.2.2.2.2 j_nxt 0 (by rw [(hmid_spec j_nxt).2.2.2]; have := (hmid_spec j_nxt).1; omega)]
                dsimp only [midBlockC, j_nxt]
                rw [List.getElem_dropLast]
                have hcor := hCornerEq i (Or.inr hi_lt)
                dsimp only at hcor
                have hnot_RN : ¬ (isInt = false ∧ next = us.length - 1) := by
                  intro h; have := h.2; omega
                rw [if_neg (fun h => hi0 h.2), if_neg hnot_RN] at hcor
                let v₂ := us[next]'(Nat.mod_lt _ (by omega))
                have hv2_eq : us[j.val + 1 + 1]'(by omega) = v₂ := hGetEq rfl (by omega) _ _
                let m₂ := (wChainInt u v₂ b).length
                have hm2_def : m₂ = (wChainInt u v₂ b).length := rfl
                let R₂ := cut2cIntEdgeRimSimps (vMap u) (vMap v₂) (tChainInt u v₂ b) (wChainInt u v₂ b)
                have hm2_spec := hmid_spec j_nxt
                dsimp only [j_nxt] at hm2_spec
                rw [hv2_eq] at hm2_spec
                have hI₂ := hIntRim (vMap v₂) (tChainInt u v₂ b) (wChainInt u v₂ b)
                  hm2_spec.1 hm2_spec.2.1
                have hR2_eq : cut2cIntEdgeRimSimps (vMap u) (vMap (us[j.val + 1 + 1]'(by omega)))
                    (tChainInt u (us[j.val + 1 + 1]'(by omega)) b) (wChainInt u (us[j.val + 1 + 1]'(by omega)) b) = R₂ := by
                  dsimp only [R₂]; rw [hv2_eq]
                rw [hGetEq hR2_eq rfl _ (by dsimp only [R₂]; rw [hI₂.1]; have := hm2_spec.1; omega)]
                have hlast_R₂ : ((R₂.take (m₂ + 1)).reverse).getLastD {vMap u, vMap v₂, vMap v} =
                    R₂[0]'(by rw [hI₂.1]; have := hm2_spec.1; omega) := by
                  have hlen₂ : ((R₂.take (m₂ + 1)).reverse).length = m₂ + 1 := by
                    rw [List.length_reverse, List.length_take, hI₂.1]; have := hm2_spec.1; omega
                  have hpos₂ : 0 < ((R₂.take (m₂ + 1)).reverse).length := by omega
                  rw [hGetLastD ((R₂.take (m₂ + 1)).reverse) _ hpos₂, List.getElem_reverse, List.getElem_take]
                  exact hGetEq rfl (by rw [List.length_take, hlen₂, hI₂.1]; have := hm2_spec.1; omega) _ _
                have hlast_L : (R.drop m).getLastD {vMap u, vMap v, vMap v₂} =
                    rim_L[r.val + 1]'(by have := r.isLt; omega) := by
                  have hposL : 0 < (R.drop m).length := by rw [List.length_drop, hI.1]; omega
                  rw [hGetLastD (R.drop m) _ hposL,
                    hGetEq hL_eq.symm (by rw [List.length_drop, hI.1]; omega : (R.drop m).length - 1 = r.val + 1) _
                      (by have := r.isLt; omega)]
                rw [hlast_L, hlast_R₂] at hcor
                exact hcor.symm
              exact hPsiChord idx hidx γ hγ _ _ _ _ hP0 hP1 hC0 hC1
            · have hj_last : j.val + 1 = us.length - 2 := by omega
              have hi_k2 : i.val = us.length - 2 := by omega
              have hnxt_L : next = us.length - 1 := by omega
              have hmod : (idx + 1) % M = (piece1.length + piece2.length) + 0 := by
                have hoff_end : offM (j.val + 1) = piece2.length := by rw [hj_last, ← hp2_len]
                rw [hidx1_eq, Nat.mod_eq_of_lt (by omega)]; omega
              have hP1 : P_rim[(idx + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
                  (1 - s₁) • m₁_2d + s₁ • c_L := by
                rw [hs1_one, hGetEq rfl hmod _ (by omega),
                  hAppP_3 0 (by omega)]
                dsimp only [piece3]
                rw [List.getElem_append_left (by simp [cut2cwSubSegPts]; omega), hSubSegFwd]
                have hB_eq : B = A_last := by dsimp [B, A_last]; rw [hi_k2]
                have hC_eq : C = B_last := by dsimp [C, B_last]; rw [hnxt_L]
                ext <;> simp [c_L, c_last, hB_eq, hC_eq]
              have hC1 : cycSimps[(idx + 1) % M]'(by rw [hLenCyc]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
                  rim_L[r.val + 1]'(by have := r.isLt; omega) := by
                have hmodC : (idx + 1) % M = (bdry1.length + mid.length) + 0 := by omega
                rw [hGetEq rfl hmodC _ (by rw [hLenCyc]; omega),
                  hAppC_3 0 (by omega)]
                dsimp only [bdry3]
                rw [List.getElem_reverse]
                have hcor := hCornerEq i (Or.inr hi_lt)
                dsimp only at hcor
                rw [if_neg (fun h => hi0 h.2), if_pos ⟨hf, hnxt_L⟩] at hcor
                have hv2_eq : us[(i.val + 1) % us.length]'(Nat.mod_lt _ (by omega)) = u_last :=
                  hGetEq rfl (by rw [← hnext_def]; exact hnxt_L) _ hL
                rw [hv2_eq] at hcor
                let BL_list := cut2cBdryEdgeRimSimps (vMap u) (vMap u_last)
                  (tChainBdry u u_last b) (wChainBdry u u_last b)
                have hlast_R : BL_list.getLastD {vMap u, vMap u_last, vMap v} =
                    BL_list[BL_list.length - 1 - 0]'(by dsimp [BL_list]; rw [hBL_rim.1]; omega) := by
                  have hposR : 0 < BL_list.length := by dsimp [BL_list]; rw [hBL_rim.1]; omega
                  rw [hGetLastD BL_list _ hposR]
                  rfl
                have hlast_L : (R.drop m).getLastD {vMap u, vMap v, vMap u_last} =
                    rim_L[r.val + 1]'(by have := r.isLt; omega) := by
                  have hposL : 0 < (R.drop m).length := by rw [List.length_drop, hI.1]; omega
                  rw [hGetLastD (R.drop m) _ hposL,
                    hGetEq hL_eq.symm (by rw [List.length_drop, hI.1]; omega : (R.drop m).length - 1 = r.val + 1) _
                      (by have := r.isLt; omega)]
                rw [hlast_L, hlast_R] at hcor
                exact hcor.symm
              exact hPsiChord idx hidx γ hγ _ _ _ _ hP0 hP1 hC0 hC1
  have hFlagPt2 : ∀ (w : Fin K'.n), w ∉ C'₂ →
      cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, w} = cut2cCrossPt K'.n h' c₁ δ (vMap u) w := by
    intro w hw
    have hsA : ({vMap u, w} : Finset (Fin K'.n)) ∩ C'₂ = {vMap u} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hc⟩ => hx.resolve_right (fun hxw => hw (hxw ▸ hc)),
             fun h => ⟨Or.inl h, h ▸ hMemC2 u⟩⟩
    have hsB : ({vMap u, w} : Finset (Fin K'.n)) \ C'₂ = {w} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hnc⟩ => hx.resolve_left (fun hxu => hnc (hxu ▸ hMemC2 u)),
             fun h => ⟨Or.inr h, h ▸ hw⟩⟩
    dsimp only [cut2cFlagPt]
    rw [hsA, hsB]
    simp
  have hFlagPt3 : ∀ (w₁ w₂ : Fin K'.n), w₁ ∉ C'₂ → w₂ ∉ C'₂ → w₁ ≠ w₂ →
      cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, w₁, w₂} =
        (1 / 2 : ℝ) • cut2cCrossPt K'.n h' c₁ δ (vMap u) w₁ +
        (1 / 2 : ℝ) • cut2cCrossPt K'.n h' c₁ δ (vMap u) w₂ := by
    intro w₁ w₂ hw₁ hw₂ hw12
    have hsA : ({vMap u, w₁, w₂} : Finset (Fin K'.n)) ∩ C'₂ = {vMap u} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun h => ⟨Or.inl h, h ▸ hMemC2 u⟩⟩
      rintro ⟨rfl | rfl | rfl, hc⟩
      · rfl
      · exact False.elim (hw₁ hc)
      · exact False.elim (hw₂ hc)
    have hsB : ({vMap u, w₁, w₂} : Finset (Fin K'.n)) \ C'₂ = {w₁, w₂} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl | rfl | rfl, hnc⟩
        · exact False.elim (hnc (hMemC2 u))
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hw₁⟩
        · exact ⟨Or.inr (Or.inr rfl), hw₂⟩
    dsimp only [cut2cFlagPt]
    rw [hsA, hsB, Finset.card_singleton, Finset.card_pair hw12]
    have h2ne : (2 : ℕ) ≠ 0 := by decide
    rw [if_neg h2ne, Finset.sum_singleton, Finset.sum_pair hw12]
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; norm_num; ring
  have hPiece4Eval : (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      ∀ h0 : 0 < us.length, ∀ hL : us.length - 1 < us.length,
      let bChain := bChainOf u b
      1 ≤ bChain.length ∧
      (∀ hw0 : 0 < (wChainBdry u (us[0]'h0) b).length, ∀ hb0 : 0 < bChain.length,
        (wChainBdry u (us[0]'h0) b)[0]'hw0 = bChain[0]'hb0) ∧
      (∀ hwL : 0 < (wChainBdry u (us[us.length - 1]'hL) b).length, ∀ hbL : bChain.length - 1 < bChain.length,
        (wChainBdry u (us[us.length - 1]'hL) b)[0]'hwL = bChain[bChain.length - 1]'hbL) ∧
      (∀ hb0 : 0 < bChain.length, ∀ β ∈ Set.Icc (0 : ℝ) 1,
        Ψ_lid ((1 - β) • (p₀.1, pVertZ u (bChain[0]'hb0)) + β • (p₀.1, mBotZ u (us[0]'h0) b)) =
          (1 - β) • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[0]'hb0) +
          β • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap (us[0]'h0), bChain[0]'hb0}) ∧
      (∀ hbL : bChain.length - 1 < bChain.length, ∀ β ∈ Set.Icc (0 : ℝ) 1,
        Ψ_lid ((1 - β) • (p₀.1, mBotZ u (us[us.length - 1]'hL) b) + β • (p₀.1, pVertZ u (bChain[bChain.length - 1]'hbL))) =
          (1 - β) • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap (us[us.length - 1]'hL), bChain[bChain.length - 1]'hbL} +
          β • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[bChain.length - 1]'hbL)) ∧
      (∀ (r : ℕ) (hr : r + 1 < bChain.length) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        Ψ_lid ((1 - α) • (p₀.1, pVertZ u (bChain[r]'(Nat.lt_of_succ_lt hr))) + α • (p₀.1, pVertZ u (bChain[r + 1]'hr))) =
          (1 - α) • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[r]'(Nat.lt_of_succ_lt hr)) +
          α • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[r + 1]'hr)) := by
    clear hMan hUniqueSideTet hCornerEq hBdrySimpMem hIntSimpMem hRimMeta hRimSegEval hPhiRim hTwoSided hSecTriMem
    intro hub h0 hL bChain
    have hf : isInt = false := hIsIntFalse.mpr hub
    have hnot_int : ¬ isInt = true := by rw [hf]; simp
    obtain ⟨hIntMid, hBdry0, hBdryL, hArc0⟩ := hChains.2 hub
    let u₀ := us[0]'h0
    let u_last := us[us.length - 1]'hL
    have hcB0 := hBdry0 h0
    have hcBL := hBdryL hL
    have hArc := hArc0 h0 hL
    rcases hcB0 with ⟨ht1_0, htw_0, _, _, hw0_all, _, hbdry_0, _, _⟩
    rcases hcBL with ⟨ht1_L, htw_L, _, _, hwL_all, _, hbdry_L, _, _⟩
    rcases hArc with ⟨hb_len1, hb_nd, hb_mem, _, _, _, hb_3way⟩
    have hvu0_ne_u : vMap u₀ ≠ vMap u := fun h => hu_not_mem (hvInj h ▸ List.getElem_mem _)
    have hvuL_ne_u : vMap u_last ≠ vMap u := fun h => hu_not_mem (hvInj h ▸ List.getElem_mem _)
    have hvu0_ne_L : vMap u₀ ≠ vMap u_last := by
      intro h
      have hu_eq : us[0]'h0 = us[us.length - 1]'hL := hvInj h
      have hidx_eq := (List.Nodup.getElem_inj_iff hus_nd).mp hu_eq
      omega
    have hw0_eq : ∀ (hw0 : 0 < (wChainBdry u u₀ b).length) (hb0 : 0 < bChain.length),
        (wChainBdry u u₀ b)[0]'hw0 = bChain[0]'hb0 := by
      intro hw0 hb0
      let w₀ := (wChainBdry u u₀ b)[0]'hw0
      have hw0_prop := hw0_all w₀ (List.getElem_mem _)
      have hbdry := hbdry_0 hw0
      have h3way := (hb_3way {vMap u, vMap u₀, w₀}).mp
        ⟨hbdry, by simp, w₀, Finset.mem_sdiff.mpr ⟨by simp, hw0_prop.1⟩, hw0_prop.2⟩
      rcases h3way with ⟨_, hfeq⟩ | ⟨hbL', hfeq⟩ | ⟨r, hr, hfeq⟩
      · have hw_in : w₀ ∈ ({vMap u, vMap u₀, bChain[0]'hb0} : Finset _) := by rw [← hfeq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with h1 | h2 | h3
        · exact False.elim (hw0_prop.1 (h1 ▸ hMemC2 u))
        · exact False.elim (hw0_prop.1 (h2 ▸ hMemC2 u₀))
        · exact h3
      · have hu0_in : vMap u₀ ∈ ({vMap u, vMap u_last, bChain[bChain.length - 1]'hbL'} : Finset _) := by
          rw [← hfeq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu0_in
        rcases hu0_in with h1 | h2 | h3
        · exact False.elim (hvu0_ne_u h1)
        · exact False.elim (hvu0_ne_L h2)
        · exact False.elim ((hb_mem _ (List.getElem_mem _)).1 (h3 ▸ hMemC2 u₀))
      · have hu0_in : vMap u₀ ∈ ({vMap u, bChain[r]'(Nat.lt_of_succ_lt hr), bChain[r + 1]'hr} : Finset _) := by
          rw [← hfeq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu0_in
        rcases hu0_in with h1 | h2 | h3
        · exact False.elim (hvu0_ne_u h1)
        · exact False.elim ((hb_mem _ (List.getElem_mem _)).1 (h2 ▸ hMemC2 u₀))
        · exact False.elim ((hb_mem _ (List.getElem_mem _)).1 (h3 ▸ hMemC2 u₀))
    have hwL_eq : ∀ (hwL : 0 < (wChainBdry u u_last b).length) (hbL : bChain.length - 1 < bChain.length),
        (wChainBdry u u_last b)[0]'hwL = bChain[bChain.length - 1]'hbL := by
      intro hwL hbL
      let w_L := (wChainBdry u u_last b)[0]'hwL
      have hwL_prop := hwL_all w_L (List.getElem_mem _)
      have hbdry := hbdry_L hwL
      have h3way := (hb_3way {vMap u, vMap u_last, w_L}).mp
        ⟨hbdry, by simp, w_L, Finset.mem_sdiff.mpr ⟨by simp, hwL_prop.1⟩, hwL_prop.2⟩
      rcases h3way with ⟨hb0', hfeq⟩ | ⟨_, hfeq⟩ | ⟨r, hr, hfeq⟩
      · have huL_in : vMap u_last ∈ ({vMap u, vMap u₀, bChain[0]'hb0'} : Finset _) := by
          rw [← hfeq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at huL_in
        rcases huL_in with h1 | h2 | h3
        · exact False.elim (hvuL_ne_u h1)
        · exact False.elim (hvu0_ne_L h2.symm)
        · exact False.elim ((hb_mem _ (List.getElem_mem _)).1 (h3 ▸ hMemC2 u_last))
      · have hw_in : w_L ∈ ({vMap u, vMap u_last, bChain[bChain.length - 1]'hbL} : Finset _) := by
          rw [← hfeq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with h1 | h2 | h3
        · exact False.elim (hwL_prop.1 (h1 ▸ hMemC2 u))
        · exact False.elim (hwL_prop.1 (h2 ▸ hMemC2 u_last))
        · exact h3
      · have huL_in : vMap u_last ∈ ({vMap u, bChain[r]'(Nat.lt_of_succ_lt hr), bChain[r + 1]'hr} : Finset _) := by
          rw [← hfeq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at huL_in
        rcases huL_in with h1 | h2 | h3
        · exact False.elim (hvuL_ne_u h1)
        · exact False.elim ((hb_mem _ (List.getElem_mem _)).1 (h2 ▸ hMemC2 u_last))
        · exact False.elim ((hb_mem _ (List.getElem_mem _)).1 (h3 ▸ hMemC2 u_last))
    let m₀ := (wChainBdry u u₀ b).length
    have hm0_def : m₀ = (wChainBdry u u₀ b).length := rfl
    let m_last := (wChainBdry u u_last b).length
    have hmL_def : m_last = (wChainBdry u u_last b).length := rfl
    have hw0_pos : 1 ≤ m₀ := by dsimp [u₀] at hm0_def; omega
    have hwL_pos : 1 ≤ m_last := by dsimp [u_last] at hmL_def; omega
    have hB0_rim := hBdryRim (vMap u₀) (tChainBdry u u₀ b) (wChainBdry u u₀ b) hw0_pos htw_0
    have hBL_rim := hBdryRim (vMap u_last) (tChainBdry u u_last b) (wChainBdry u u_last b) hwL_pos htw_L
    let B₀_pt := Q_u.getD 0 p₀
    let C₀_pt := Q_u.getD 1 p₀
    let m_lid₀ : ℝ × ℝ := (((p₀.1 + B₀_pt.1) / 2), mBotZ u u₀ b)
    let c₀ := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B₀_pt + (1 / 3 : ℝ) • C₀_pt
    let S₀ := 2 * m₀ - 1
    have hS0_def : S₀ = 2 * m₀ - 1 := rfl
    let piece1 := cut2cwSubSegPts m_lid₀ c₀ S₀
    let midBlockP : Fin (us.length - 2) → List (ℝ × ℝ) := fun j =>
      let idx := j.val + 1
      let v := us[idx]'(by omega)
      let A := Q_u.getD (idx - 1) p₀
      let B := Q_u.getD idx p₀
      let C := Q_u.getD (idx + 1) p₀
      let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let m_B : ℝ × ℝ := (((p₀.1 + B.1) / 2), mBotZ u v b)
      let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let m := (wChainInt u v b).length
      cut2cwSubSegPts c_R m_B m ++ cut2cwSubSegPts m_B c_L m
    let piece2 := (List.finRange (us.length - 2)).flatMap midBlockP
    let A_last := Q_u.getD (us.length - 2) p₀
    let B_last := Q_u.getD (us.length - 1) p₀
    let c_last := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A_last + (1 / 3 : ℝ) • B_last
    let m_lid_last : ℝ × ℝ := (((p₀.1 + B_last.1) / 2), mBotZ u u_last b)
    let S_last := 2 * m_last - 1
    have hSL_def : S_last = 2 * m_last - 1 := rfl
    let piece3 := cut2cwSubSegPts c_last m_lid_last S_last ++ [m_lid_last]
    let rev := bChain.reverse
    let piece4 := (List.finRange rev.length).flatMap (fun r =>
      let w_r := rev[r.val]'r.isLt
      let P_r : ℝ × ℝ := (p₀.1, pVertZ u w_r)
      if hr : r.val + 1 < rev.length then
        let P_nxt : ℝ × ℝ := (p₀.1, pVertZ u (rev[r.val + 1]'hr))
        [P_r, (1 / 2 : ℝ) • P_r + (1 / 2 : ℝ) • P_nxt]
      else [P_r])
    let bdry1 := (cut2cBdryEdgeRimSimps (vMap u) (vMap u₀)
      (tChainBdry u u₀ b) (wChainBdry u u₀ b)).dropLast
    let midBlockC : Fin (us.length - 2) → List (Finset (Fin K'.n)) := fun j =>
      let v := us[j.val + 1]'(by omega)
      (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).dropLast
    let mid := (List.finRange (us.length - 2)).flatMap midBlockC
    let bdry3 := (cut2cBdryEdgeRimSimps (vMap u) (vMap u_last)
      (tChainBdry u u_last b) (wChainBdry u u_last b)).reverse
    let arc4 := cut2cBdryArcRimSimps (vMap u) bChain
    have hPrim_eq : P_rim = piece1 ++ piece2 ++ piece3 ++ piece4 := by
      dsimp only [P_rim, cut2cwRimVerts2D, bChain]
      simp only [hf, Bool.false_eq_true, hus3, ↓reduceIte, ↓reduceDIte]
      rfl
    have hCyc_eq : cycSimps = bdry1 ++ mid ++ bdry3 ++ arc4 := hCyc_bdry h0 hL hub
    have hmlid0_eq : m_lid₀ = (p₀.1, mBotZ u u₀ b) := by
      have hx0 := (hBdryEndsX0 h0 hL hub).1
      have hB0_1 : B₀_pt.1 = p₀.1 := by
        dsimp only [B₀_pt, Q_u]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact h0), List.getElem_ofFn]
        simpa [cut2eAddZ1] using hx0
      dsimp only [m_lid₀]; rw [hB0_1]; ext <;> simp <;> ring
    have hmlidL_eq : m_lid_last = (p₀.1, mBotZ u u_last b) := by
      have hxL := (hBdryEndsX0 h0 hL hub).2
      have hBL_1 : B_last.1 = p₀.1 := by
        dsimp only [B_last, Q_u]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn]
        simpa [cut2eAddZ1] using hxL
      dsimp only [m_lid_last]; rw [hBL_1]; ext <;> simp <;> ring
    have hp1_len : piece1.length = S₀ := by simp [piece1, cut2cwSubSegPts]
    have hb1_len : bdry1.length = S₀ := by
      dsimp [bdry1, S₀, m₀, u₀]; rw [List.length_dropLast, hB0_rim.1]
    have hm_len : mid.length = piece2.length := by
      let offM : ℕ → ℕ := fun q => (((List.finRange (us.length - 2)).take q).map (fun j => (midBlockP j).length)).sum
      have h1 := (hFlatOff (us.length - 2) midBlockP offM (fun _ => rfl)).2.1
      have h2 := (hFlatOff (us.length - 2) midBlockC offM (fun q => by
        dsimp only [offM]; congr 2; funext j
        have hj_lt := j.isLt
        have hc := hIntMid ⟨j.val + 1, by omega⟩ (by simp) (by dsimp only; omega)
        dsimp only at hc
        rcases hc with ⟨_, _, _, ht2, htw, _, _, _, _, _, _, _⟩
        have hI := hIntRim (vMap (us[j.val + 1]'(by omega)))
          (tChainInt u (us[j.val + 1]'(by omega)) b) (wChainInt u (us[j.val + 1]'(by omega)) b) (by omega) htw
        dsimp only [midBlockP, midBlockC]
        rw [List.length_dropLast, hI.1]
        simp only [List.length_append, cut2cwSubSegPts, List.length_map, List.length_finRange]; omega)).2.1
      dsimp only [piece2, mid]; rw [← h1, ← h2]
    have hp3_len : piece3.length = 2 * m_last := by
      dsimp [piece3]; simp [cut2cwSubSegPts]; omega
    have hb3_len : bdry3.length = 2 * m_last := by
      dsimp [bdry3]; rw [List.length_reverse, hBL_rim.1]
    have hrev_len : rev.length = bChain.length := List.length_reverse
    have hrev_pos : 1 ≤ rev.length := by rw [hrev_len]; exact hb_len1
    have hp4_spec := hPiece4Shape rev.length hrev_pos
      (fun r => ((p₀.1, pVertZ u (rev[r.val]'r.isLt)) : ℝ × ℝ))
      (fun r hr => (1 / 2 : ℝ) • ((p₀.1, pVertZ u (rev[r.val]'r.isLt)) : ℝ × ℝ) +
                   (1 / 2 : ℝ) • ((p₀.1, pVertZ u (rev[r.val + 1]'hr)) : ℝ × ℝ))
      piece4 rfl
    have ha4_spec := hPiece4Shape rev.length hrev_pos
      (fun r => ({vMap u, rev[r.val]'r.isLt} : Finset (Fin K'.n)))
      (fun r hr => ({vMap u, rev[r.val]'r.isLt, rev[r.val + 1]'hr} : Finset (Fin K'.n)))
      arc4 rfl
    have hp4_len : piece4.length = 2 * bChain.length - 1 := by rw [hp4_spec.1, hrev_len]
    have ha4_len : arc4.length = 2 * bChain.length - 1 := by rw [ha4_spec.1, hrev_len]
    obtain ⟨hAppP_len, hAppP_1, hAppP_2, hAppP_3, hAppP_4⟩ :=
      hApp4 piece1 piece2 piece3 piece4 P_rim hPrim_eq
    obtain ⟨hAppC_len, hAppC_1, hAppC_2, hAppC_3, hAppC_4⟩ :=
      hApp4 bdry1 mid bdry3 arc4 cycSimps hCyc_eq
    let o₁ := piece1.length
    have ho1_def : o₁ = piece1.length := rfl
    let o₂ := o₁ + piece2.length
    have ho2_def : o₂ = o₁ + piece2.length := rfl
    let o₃ := o₂ + piece3.length
    have ho3_def : o₃ = o₂ + piece3.length := rfl
    have ho1_eq : bdry1.length = o₁ := by omega
    have ho2_eq : bdry1.length + mid.length = o₂ := by omega
    have ho3_eq : bdry1.length + mid.length + bdry3.length = o₃ := by omega
    have hM_eq : M = o₃ + (2 * bChain.length - 1) := by omega
    have ho3_ge3 : 3 ≤ o₃ := by omega
    refine ⟨hb_len1, hw0_eq, hwL_eq, ?_, ?_, ?_⟩
    · intro hb0 β hβ
      let idx := o₃ + 2 * (bChain.length - 1)
      have hidx_def : idx = o₃ + 2 * (bChain.length - 1) := rfl
      have hidx_M : idx + 1 = M := by omega
      have hidx : idx < M := by omega
      have hmod : (idx + 1) % M = 0 := by rw [hidx_M, Nat.mod_self]
      let q_last : Fin rev.length := ⟨bChain.length - 1, by rw [hrev_len]; omega⟩
      have hql_def : q_last.val = bChain.length - 1 := rfl
      have hrev_last : rev[q_last.val]'q_last.isLt = bChain[0]'hb0 := by
        dsimp [rev]; rw [List.getElem_reverse]
        exact hGetEq rfl (by omega) _ hb0
      have hP0 : P_rim[idx]'hidx = (p₀.1, pVertZ u (bChain[0]'hb0)) := by
        have hidxP : idx = (piece1.length + piece2.length + piece3.length) + 2 * q_last.val := by omega
        rw [hGetEq rfl hidxP hidx (by omega),
          hAppP_4 (2 * q_last.val) (by omega),
          hp4_spec.2.1 q_last (by omega), hrev_last]
      have hP1 : P_rim[(idx + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
          (p₀.1, mBotZ u u₀ b) := by
        rw [hGetEq rfl hmod _ (by omega),
          hAppP_1 0 (by omega)]
        dsimp only [piece1]; rw [hSubSegFwd, hmlid0_eq]; ext <;> simp
      have hC0 : cycSimps[idx]'(by rw [hLenCyc]; exact hidx) = {vMap u, bChain[0]'hb0} := by
        have hidxC : idx = (bdry1.length + mid.length + bdry3.length) + 2 * q_last.val := by omega
        rw [hGetEq rfl hidxC _ (by rw [hLenCyc]; omega),
          hAppC_4 (2 * q_last.val) (by omega),
          ha4_spec.2.1 q_last (by omega), hrev_last]
      have hC1 : cycSimps[(idx + 1) % M]'(by rw [hLenCyc]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
          {vMap u, vMap u₀, bChain[0]'hb0} := by
        rw [hGetEq rfl hmod _ (by rw [hLenCyc]; omega),
          hAppC_1 0 (by omega)]
        dsimp only [bdry1]
        rw [List.getElem_dropLast]
        have hb0_ev := hB0_rim.2.1 0 (by dsimp [u₀] at hm0_def; omega)
          (by rw [hB0_rim.1]; dsimp [u₀] at hm0_def; omega)
        rw [hGetEq rfl (by simp : 0 = 2 * 0) _ (by rw [hB0_rim.1]; dsimp [u₀] at hm0_def; omega),
          hb0_ev, hw0_eq (by dsimp [u₀] at hm0_def; omega) hb0]
      have hch := hPsiChord idx hidx β hβ _ _ _ _ hP0 hP1 hC0 hC1
      rw [hch, hFlagPt2 (bChain[0]'hb0) (hb_mem _ (List.getElem_mem _)).1]
    · intro hbL β hβ
      let idx := o₂ + S_last
      have hidx_def : idx = o₂ + S_last := rfl
      have hidx1_eq : idx + 1 = o₃ := by omega
      have hidx : idx < M := by omega
      let q0 : Fin rev.length := ⟨0, by omega⟩
      have hq0_def : q0.val = 0 := rfl
      have hmod : (idx + 1) % M = (piece1.length + piece2.length + piece3.length) + 2 * q0.val := by
        rw [hidx1_eq, Nat.mod_eq_of_lt (by omega)]; omega
      have hrev0 : rev[q0.val]'q0.isLt = bChain[bChain.length - 1]'hbL := by
        dsimp [rev]; rw [List.getElem_reverse]
        exact hGetEq rfl (by omega) _ hbL
      have hP0 : P_rim[idx]'hidx = (p₀.1, mBotZ u u_last b) := by
        rw [hAppP_3 S_last (by omega)]
        dsimp only [piece3]
        rw [List.getElem_append_right (by simp [cut2cwSubSegPts])]
        have hsub : S_last - (cut2cwSubSegPts c_last m_lid_last S_last).length = 0 := by
          simp [cut2cwSubSegPts]
        rw [hGetEq rfl hsub _ (by simp), List.getElem_singleton, hmlidL_eq]
      have hP1 : P_rim[(idx + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
          (p₀.1, pVertZ u (bChain[bChain.length - 1]'hbL)) := by
        rw [hGetEq rfl hmod _ (by omega),
          hAppP_4 (2 * q0.val) (by omega),
          hp4_spec.2.1 q0 (by omega), hrev0]
      have hC0 : cycSimps[idx]'(by rw [hLenCyc]; exact hidx) =
          {vMap u, vMap u_last, bChain[bChain.length - 1]'hbL} := by
        have hidxC : idx = (bdry1.length + mid.length) + S_last := by omega
        rw [hGetEq rfl hidxC _ (by rw [hLenCyc]; omega),
          hAppC_3 S_last (by omega)]
        dsimp only [bdry3]
        rw [List.getElem_reverse]
        have hbL_ev := hBL_rim.2.1 0 (by dsimp [u_last] at hmL_def; omega)
          (by rw [hBL_rim.1]; dsimp [u_last] at hmL_def; omega)
        rw [hGetEq rfl (by rw [hBL_rim.1]; omega :
              (cut2cBdryEdgeRimSimps (vMap u) (vMap u_last) (tChainBdry u u_last b) (wChainBdry u u_last b)).length -
                1 - S_last = 2 * 0) _
            (by rw [hBL_rim.1]; dsimp [u_last] at hmL_def; omega),
          hbL_ev, hwL_eq (by dsimp [u_last] at hmL_def; omega) hbL]
      have hC1 : cycSimps[(idx + 1) % M]'(by rw [hLenCyc]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
          {vMap u, bChain[bChain.length - 1]'hbL} := by
        have hmodC : (idx + 1) % M = (bdry1.length + mid.length + bdry3.length) + 2 * q0.val := by omega
        rw [hGetEq rfl hmodC _ (by rw [hLenCyc]; omega),
          hAppC_4 (2 * q0.val) (by omega),
          ha4_spec.2.1 q0 (by omega), hrev0]
      have hch := hPsiChord idx hidx β hβ _ _ _ _ hP0 hP1 hC0 hC1
      rw [hch, hFlagPt2 (bChain[bChain.length - 1]'hbL) (hb_mem _ (List.getElem_mem _)).1]
    · intro r hr α hα
      let q : Fin rev.length := ⟨bChain.length - 2 - r, by rw [hrev_len]; omega⟩
      have hq_def : q.val = bChain.length - 2 - r := rfl
      have hq1_lt : q.val + 1 < rev.length := by omega
      let q_nxt : Fin rev.length := ⟨q.val + 1, hq1_lt⟩
      have hqn_def : q_nxt.val = q.val + 1 := rfl
      let w_r := bChain[r]'(Nat.lt_of_succ_lt hr)
      let w_r1 := bChain[r + 1]'hr
      have hrev_q : rev[q.val]'q.isLt = w_r1 := by
        dsimp [rev, w_r1]; rw [List.getElem_reverse]
        exact hGetEq rfl (by omega) _ hr
      have hrev_qn : rev[q.val + 1]'hq1_lt = w_r := by
        dsimp [rev, w_r]; rw [List.getElem_reverse]
        exact hGetEq rfl (by omega) _ (Nat.lt_of_succ_lt hr)
      have hw_r_nc : w_r ∉ C'₂ := (hb_mem w_r (List.getElem_mem _)).1
      have hw_r1_nc : w_r1 ∉ C'₂ := (hb_mem w_r1 (List.getElem_mem _)).1
      have hw_ne : w_r1 ≠ w_r := by
        intro h
        have hidx_eq := (List.Nodup.getElem_inj_iff hb_nd).mp h
        omega
      let P_r : ℝ × ℝ := (p₀.1, pVertZ u w_r)
      let P_r1 : ℝ × ℝ := (p₀.1, pVertZ u w_r1)
      let M_q : ℝ × ℝ := (1 / 2 : ℝ) • P_r1 + (1 / 2 : ℝ) • P_r
      let cp_r := cut2cCrossPt K'.n h' c₁ δ (vMap u) w_r
      let cp_r1 := cut2cCrossPt K'.n h' c₁ δ (vMap u) w_r1
      have h2q2_lt : 2 * q.val + 2 < piece4.length := by omega
      have hP_2q : P_rim[o₃ + 2 * q.val]'(by omega) = P_r1 := by
        rw [hAppP_4 (2 * q.val) (by omega),
          hp4_spec.2.1 q (by omega)]
        dsimp only [P_r1]; rw [hrev_q]
      have hP_2q1 : P_rim[o₃ + (2 * q.val + 1)]'(by omega) = M_q := by
        rw [hAppP_4 (2 * q.val + 1) (by omega),
          hp4_spec.2.2 q hq1_lt (by omega)]
        dsimp only [M_q, P_r1, P_r]; rw [hrev_q, hrev_qn]
      have hP_2q2 : P_rim[o₃ + 2 * q_nxt.val]'(by omega) = P_r := by
        rw [hAppP_4 (2 * q_nxt.val) (by omega),
          hp4_spec.2.1 q_nxt (by omega)]
        dsimp only [P_r, q_nxt]; rw [hrev_qn]
      have hC_2q : cycSimps[o₃ + 2 * q.val]'(by rw [hLenCyc]; omega) = {vMap u, w_r1} := by
        have hidxC : o₃ + 2 * q.val = (bdry1.length + mid.length + bdry3.length) + 2 * q.val := by omega
        rw [hGetEq rfl hidxC _ (by rw [hLenCyc]; omega),
          hAppC_4 (2 * q.val) (by omega),
          ha4_spec.2.1 q (by omega), hrev_q]
      have hC_2q1 : cycSimps[o₃ + (2 * q.val + 1)]'(by rw [hLenCyc]; omega) = {vMap u, w_r1, w_r} := by
        have hidxC : o₃ + (2 * q.val + 1) = (bdry1.length + mid.length + bdry3.length) + (2 * q.val + 1) := by omega
        rw [hGetEq rfl hidxC _ (by rw [hLenCyc]; omega),
          hAppC_4 (2 * q.val + 1) (by omega),
          ha4_spec.2.2 q hq1_lt (by omega), hrev_q, hrev_qn]
      have hC_2q2 : cycSimps[o₃ + 2 * q_nxt.val]'(by rw [hLenCyc]; omega) = {vMap u, w_r} := by
        have hidxC : o₃ + 2 * q_nxt.val = (bdry1.length + mid.length + bdry3.length) + 2 * q_nxt.val := by omega
        rw [hGetEq rfl hidxC _ (by rw [hLenCyc]; omega),
          hAppC_4 (2 * q_nxt.val) (by omega),
          ha4_spec.2.1 q_nxt (by omega)]
        dsimp only [q_nxt]; rw [hrev_qn]
      by_cases hα_half : α ≤ 1 / 2
      · let β : ℝ := 1 - 2 * α
        have hβ : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [β]; linarith [hα.1], by dsimp [β]; linarith [hα.1]⟩
        let idx := o₃ + (2 * q.val + 1)
        have hidx_def : idx = o₃ + (2 * q.val + 1) := rfl
        have hidx : idx < M := by omega
        have hmod : (idx + 1) % M = o₃ + 2 * q_nxt.val := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hP1 : P_rim[(idx + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) = P_r := by
          rw [hGetEq rfl hmod _ (by omega)]; exact hP_2q2
        have hC1 : cycSimps[(idx + 1) % M]'(by rw [hLenCyc]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
            {vMap u, w_r} := by
          rw [hGetEq rfl hmod _ (by rw [hLenCyc]; omega)]; exact hC_2q2
        have hpt_eq : (1 - α) • P_r + α • P_r1 = (1 - β) • M_q + β • P_r := by
          dsimp [β, M_q]; ext <;> simp <;> ring
        have hch := hPsiChord idx hidx β hβ M_q P_r {vMap u, w_r1, w_r} {vMap u, w_r}
          hP_2q1 hP1 hC_2q1 hC1
        rw [show ((p₀.1, pVertZ u (bChain[r]'(Nat.lt_of_succ_lt hr))) : ℝ × ℝ) = P_r from rfl,
            show ((p₀.1, pVertZ u (bChain[r + 1]'hr)) : ℝ × ℝ) = P_r1 from rfl,
            hpt_eq, hch, hFlagPt3 w_r1 w_r hw_r1_nc hw_r_nc hw_ne, hFlagPt2 w_r hw_r_nc]
        ext j; simp only [β, cp_r, cp_r1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · let β : ℝ := 2 - 2 * α
        have hβ : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [β]; linarith [hα.2], by dsimp [β]; linarith⟩
        let idx := o₃ + 2 * q.val
        have hidx_def : idx = o₃ + 2 * q.val := rfl
        have hidx : idx < M := by omega
        have hmod : (idx + 1) % M = o₃ + (2 * q.val + 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hP1 : P_rim[(idx + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) = M_q := by
          rw [hGetEq rfl hmod _ (by omega)]; exact hP_2q1
        have hC1 : cycSimps[(idx + 1) % M]'(by rw [hLenCyc]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
            {vMap u, w_r1, w_r} := by
          rw [hGetEq rfl hmod _ (by rw [hLenCyc]; omega)]; exact hC_2q1
        have hpt_eq : (1 - α) • P_r + α • P_r1 = (1 - β) • P_r1 + β • M_q := by
          dsimp [β, M_q]; ext <;> simp <;> ring
        have hch := hPsiChord idx hidx β hβ P_r1 M_q {vMap u, w_r1} {vMap u, w_r1, w_r}
          hP_2q hP1 hC_2q hC1
        rw [show ((p₀.1, pVertZ u (bChain[r]'(Nat.lt_of_succ_lt hr))) : ℝ × ℝ) = P_r from rfl,
            show ((p₀.1, pVertZ u (bChain[r + 1]'hr)) : ℝ × ℝ) = P_r1 from rfl,
            hpt_eq, hch, hFlagPt2 w_r1 hw_r1_nc, hFlagPt3 w_r1 w_r hw_r1_nc hw_r_nc hw_ne]
        ext j; simp only [β, cp_r, cp_r1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨hCornerEq, ?_, hPiece4Eval⟩
  intro i
  exact ⟨fun hg => ⟨(hRimMeta i).1 hg |>.1, (hRimMeta i).1 hg |>.2, (hRimSegEval i).1 hg⟩,
         fun hg => ⟨(hRimMeta i).2.1 hg |>.1, (hRimMeta i).2.1 hg |>.2, (hRimSegEval i).2 hg⟩,
         (hRimMeta i).2.2⟩


theorem cut2cw_wall_records_pairwise_agree {n N₂ : ℕ} (h' : Fin n → ℝ) (c₁ δ : ℝ)
    (C'₂ : Finset (Fin n)) (v_u : Fin n) (p₀ : ℝ × ℝ) (vMap : Fin N₂ → Fin n)
    (us : List (Fin N₂)) (Q_u : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ)
    (tChainInt : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
    (wChainInt : Fin N₂ → List (Fin n))
    (tChainBdry : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
    (wChainBdry : Fin N₂ → List (Fin n))
    (isInt : Bool) :
    let wallRecs := cut2cwWallRecords h' c₁ δ C'₂ v_u p₀ vMap us Q_u mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry isInt
    3 ≤ us.length →
    ∀ (hlen : Q_u.length = us.length),
    (∀ q ∈ Q_u, q ≠ p₀) →
    Q_u.Nodup →
    (∀ i : Fin us.length,
      let v := us[i.val]'i.isLt
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      ∃ δ_B : ℝ, |δ_B| < 1 / 64 ∧
        (((p₀.1 + B.1) / 2, mBotZOf v) : ℝ × ℝ) = (1 / 2 - δ_B) • p₀ + (1 / 2 + δ_B) • B) →
    (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      let C := Q_u[(i.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
      0 < det2D (B - p₀) (C - p₀)) →
    (∀ i₁ i₂ : Fin us.length,
      (isInt = true ∨ i₁.val + 1 < us.length) →
      (isInt = true ∨ i₂.val + 1 < us.length) →
      let B₁ := Q_u[i₁.val]'(Nat.lt_of_lt_of_eq i₁.isLt hlen.symm)
      let C₁ := Q_u[(i₁.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) hlen.symm)
      let B₂ := Q_u[i₂.val]'(Nat.lt_of_lt_of_eq i₂.isLt hlen.symm)
      let C₂ := Q_u[(i₂.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) hlen.symm)
      triHull2D (p₀, B₁, C₁) ∩ triHull2D (p₀, B₂, C₂) =
        convexHull ℝ (({p₀, B₁, C₁} : Set (ℝ × ℝ)) ∩ {p₀, B₂, C₂})) →
    (∀ rec ∈ wallRecs,
      0 < tetDet rec.1 ∧
      ∀ x : R3,
        (x ∈ polyCellSet (tetCell rec.1) ↔ ∀ j : Fin 4, 0 ≤ cut2cwTetBary rec.1 x j) ∧
        x = cut2cwTetBary rec.1 x 0 • rec.1.1 + cut2cwTetBary rec.1 x 1 • rec.1.2.1 +
            cut2cwTetBary rec.1 x 2 • rec.1.2.2.1 + cut2cwTetBary rec.1 x 3 • rec.1.2.2.2) →
    (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      let next := (i.val + 1) % us.length
      let v₁ := us[i.val]'i.isLt
      let v₂ := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let rim_L := if isInt = false ∧ i.val = 0 then
          cut2cBdryEdgeRimSimps v_u (vMap v₁) (tChainBdry v₁) (wChainBdry v₁)
        else
          (cut2cIntEdgeRimSimps v_u (vMap v₁) (tChainInt v₁) (wChainInt v₁)).drop
            (wChainInt v₁).length
      let rim_R_nxt := if isInt = false ∧ next = us.length - 1 then
          cut2cBdryEdgeRimSimps v_u (vMap v₂) (tChainBdry v₂) (wChainBdry v₂)
        else
          ((cut2cIntEdgeRimSimps v_u (vMap v₂) (tChainInt v₂) (wChainInt v₂)).take
            ((wChainInt v₂).length + 1)).reverse
      rim_L.getLastD {v_u, vMap v₁, vMap v₂} = rim_R_nxt.getLastD {v_u, vMap v₂, vMap v₁}) →
    (∀ i : Fin us.length,
      let v := us[i.val]'i.isLt
      let rim_R := if isInt = false ∧ i.val = us.length - 1 then
          cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
        else
          ((cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).take
            ((wChainInt v).length + 1)).reverse
      let rim_L := if isInt = false ∧ i.val = 0 then
          cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
        else
          (cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).drop
            (wChainInt v).length
      ((isInt = true ∨ 0 < i.val) → 2 ≤ rim_R.length) ∧
      ((isInt = true ∨ i.val + 1 < us.length) → 2 ≤ rim_L.length) ∧
      ((isInt = true ∨ 0 < i.val) → (isInt = true ∨ i.val + 1 < us.length) →
        ∀ hR : 0 < rim_R.length, ∀ hL : 0 < rim_L.length, rim_R[0]'hR = rim_L[0]'hL)) →
    (∀ rec₁ ∈ wallRecs, ∀ rec₂ ∈ wallRecs,
      ∀ x ∈ polyCellSet (tetCell rec₁.1) ∩ polyCellSet (tetCell rec₂.1),
      cut2cwTetAffEval rec₁.1 rec₁.2 x = cut2cwTetAffEval rec₂.1 rec₂.2 x) ∧
    (∀ rec ∈ wallRecs, ∀ x ∈ polyCellSet (tetCell rec.1),
      cut2cwWallEvalAux v_u x wallRecs = cut2cwTetAffEval rec.1 rec.2 x) :=
by
  intro wallRecs hus3 hlen hQ_ne_p0 hQ_nodup hSlant hSecDet hPrimInter hWallTetCramer
    hCornerEq hRimProps
  have hWallRecs_def : wallRecs = cut2cwWallRecords h' c₁ δ C'₂ v_u p₀ vMap us Q_u mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry isInt := rfl
  clear_value wallRecs

  
  
  
  have hListGetEq : ∀ {α : Type} (L : List α) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro α L a _ ha hb rfl; rfl

  have hCol1 : ∀ (τ : ℝ) (q : ℝ × ℝ), (cut2cMkColPt τ q) 1 = τ := by
    intro τ q; simp [cut2cMkColPt, BraidClosure.mkR3]

  have hColProj : ∀ (τ : ℝ) (q : ℝ × ℝ), cut2cProj02 (cut2cMkColPt τ q) = q := by
    intro τ q; ext <;> simp [cut2cProj02, cut2cMkColPt, BraidClosure.mkR3]

  have hProjAdd : ∀ x y : R3, cut2cProj02 (x + y) = cut2cProj02 x + cut2cProj02 y := by
    intro x y; ext <;> simp [cut2cProj02]

  have hProjSmul : ∀ (c : ℝ) (x : R3), cut2cProj02 (c • x) = c • cut2cProj02 x := by
    intro c x; ext <;> simp [cut2cProj02]

  have hBarySum : ∀ (T : Tet3), 0 < tetDet T → ∀ x : R3,
      cut2cwTetBary T x 0 + cut2cwTetBary T x 1 + cut2cwTetBary T x 2 + cut2cwTetBary T x 3 = 1 := by
    intro T hDet x
    have hD_ne : tetDet T ≠ 0 := ne_of_gt hDet
    have hnum : tetDet (x, T.2.1, T.2.2.1, T.2.2.2) + tetDet (T.1, x, T.2.2.1, T.2.2.2) +
        tetDet (T.1, T.2.1, x, T.2.2.2) + tetDet (T.1, T.2.1, T.2.2.1, x) = tetDet T := by
      unfold tetDet det3Vec; simp only [PiLp.sub_apply]; ring
    simp only [cut2cwTetBary, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hD_ne]
    exact hnum

  have hAffEvalExpand : ∀ (T : Tet3) (W : Fin 4 → (Fin n → ℝ)) (x : R3),
      cut2cwTetAffEval T W x =
        cut2cwTetBary T x 0 • W 0 + cut2cwTetBary T x 1 • W 1 +
        cut2cwTetBary T x 2 • W 2 + cut2cwTetBary T x 3 • W 3 := by
    intro T W x
    unfold cut2cwTetAffEval
    rw [Fin.sum_univ_four]

  have hCramer2D : ∀ {P E C : ℝ × ℝ}, det2D (E - P) (C - P) ≠ 0 →
      ∀ {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ},
      a₀ • P + a₁ • E + a₂ • C = b₀ • P + b₁ • E + b₂ • C →
      a₀ + a₁ + a₂ = 1 → b₀ + b₁ + b₂ = 1 →
      a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
    intro P E C hdet a₀ a₁ a₂ b₀ b₁ b₂ heq ha hb
    have ha0 : a₀ = 1 - a₁ - a₂ := by linarith
    have hb0 : b₀ = 1 - b₁ - b₂ := by linarith
    have heq1 := congrArg Prod.fst heq
    have heq2 := congrArg Prod.snd heq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ha0, hb0]
      at heq1 heq2
    have hd1 : (a₁ - b₁) * det2D (E - P) (C - P) = 0 := by
      unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]
      linear_combination (C.2 - P.2) * heq1 - (C.1 - P.1) * heq2
    have hd2 : (a₂ - b₂) * det2D (E - P) (C - P) = 0 := by
      unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]
      linear_combination -(E.2 - P.2) * heq1 + (E.1 - P.1) * heq2
    have h1 : a₁ = b₁ := sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_right hdet)
    have h2 : a₂ = b₂ := sub_eq_zero.mp ((mul_eq_zero.mp hd2).resolve_right hdet)
    exact ⟨by linarith, h1, h2⟩

  have hFinsetSwap : ∀ (a b c : Fin n), ({a, b, c} : Finset (Fin n)) = {a, c, b} :=
    fun a b c => congrArg (insert a) (Finset.pair_comm b c)

  have hGetLastD : ∀ {α : Type} (L : List α) (d : α) (hpos : 0 < L.length),
      L.getLastD d = L[L.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) := by
    intro α L d hpos
    have hne : L ≠ [] := List.ne_nil_of_length_pos hpos
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
      List.getLast_eq_getElem]

  have hInterpZero : ∀ (pts : List (Fin n → ℝ)) (h2 : 2 ≤ pts.length),
      cut2cInterpChain pts 0 = pts[0]'(Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) h2) := by
    intro pts h2
    have hnot1 : ¬ pts.length ≤ 1 := by omega
    unfold cut2cInterpChain
    simp only [hnot1, ↓reduceDIte]
    have hmin : min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * 0) = 0 := by
      rw [mul_zero]
      exact min_eq_right (Nat.cast_nonneg _)
    have hs : max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * 0)) = 0 := by
      rw [hmin, max_self]
    have hk : min (pts.length - 1 - 1) (Int.floor (max (0 : ℝ)
        (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * 0)))).toNat = 0 := by
      rw [hs, Int.floor_zero]
      simp
    have hget0 : pts[min (pts.length - 1 - 1) (Int.floor (max (0 : ℝ)
        (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * 0)))).toNat]'
        (by omega) = pts[0]'(Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) h2) :=
      hListGetEq pts _ 0 _ _ hk
    have hα0 : max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * 0)) -
        ((min (pts.length - 1 - 1) (Int.floor (max (0 : ℝ)
          (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * 0)))).toNat : ℕ) : ℝ) = 0 := by
      rw [hk, hs]; norm_num
    rw [hget0, hα0, sub_zero, one_smul, zero_smul, add_zero]

  have hPrevNext : ∀ {k : ℕ}, 3 ≤ k → ∀ (a : Fin k), ((a.val + k - 1) % k + 1) % k = a.val := by
    intro k hk3 a
    have ha := a.isLt
    by_cases ha0 : a.val = 0
    · rw [ha0]
      have hsub : 0 + k - 1 = k - 1 := by omega
      have hlt : k - 1 < k := by omega
      have h1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt hlt
      have h2 : k - 1 + 1 = k := by omega
      rw [hsub, h1, h2, Nat.mod_self]
    · have h1 : a.val + k - 1 = (a.val - 1) + k := by omega
      have hlt : a.val - 1 < k := by omega
      have h2 : ((a.val - 1) + k) % k = a.val - 1 := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have h3 : a.val - 1 + 1 = a.val := by omega
      rw [h1, h2, h3, Nat.mod_eq_of_lt ha]

  have hNextPrev : ∀ {k : ℕ}, 3 ≤ k → ∀ (a : Fin k), ((a.val + 1) % k + k - 1) % k = a.val := by
    intro k _ a
    have ha := a.isLt
    by_cases ha1 : a.val + 1 < k
    · rw [Nat.mod_eq_of_lt ha1]
      have h1 : a.val + 1 + k - 1 = a.val + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · have hak : a.val + 1 = k := by omega
      rw [hak, Nat.mod_self]
      have h1 : 0 + k - 1 = a.val := by omega
      rw [h1, Nat.mod_eq_of_lt ha]

  have hNo2Cycle : ∀ {k : ℕ}, 3 ≤ k → ∀ (a b : Fin k),
      (a.val + 1) % k = b.val → (b.val + 1) % k = a.val → False := by
    intro k hk3 a b hab hba
    have ha := a.isLt
    have hb := b.isLt
    by_cases ha1 : a.val + 1 < k <;> by_cases hb1 : b.val + 1 < k
    · rw [Nat.mod_eq_of_lt ha1] at hab
      rw [Nat.mod_eq_of_lt hb1] at hba
      omega
    · rw [Nat.mod_eq_of_lt ha1] at hab
      have hbk : b.val + 1 = k := by omega
      rw [hbk, Nat.mod_self] at hba
      omega
    · have hak : a.val + 1 = k := by omega
      rw [hak, Nat.mod_self] at hab
      rw [Nat.mod_eq_of_lt hb1] at hba
      omega
    · have hak : a.val + 1 = k := by omega
      rw [hak, Nat.mod_self] at hab
      omega

  
  
  
  have hMasterEval : ∀ (E c m₁_2d : ℝ × ℝ) (δ_E : ℝ) (b_u b_e b_f : Fin n → ℝ)
      (rimW : List (Fin n → ℝ)) (rec : Cut2CWTetRec n) (x : R3) (hRim2 : 2 ≤ rimW.length),
      |δ_E| < 1 / 64 →
      m₁_2d = (1 / 2 - δ_E) • p₀ + (1 / 2 + δ_E) • E →
      0 < tetDet rec.1 →
      ((x ∈ polyCellSet (tetCell rec.1) ↔ ∀ j : Fin 4, 0 ≤ cut2cwTetBary rec.1 x j) ∧
        x = cut2cwTetBary rec.1 x 0 • rec.1.1 + cut2cwTetBary rec.1 x 1 • rec.1.2.1 +
            cut2cwTetBary rec.1 x 2 • rec.1.2.2.1 + cut2cwTetBary rec.1 x 3 • rec.1.2.2.2) →
      x ∈ polyCellSet (tetCell rec.1) →
      let O₀ := cut2cMkColPt 0 p₀
      let M₀ := cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • E)
      let S : ℕ := rimW.length - 1
      let b_last : Fin n → ℝ :=
        rimW[S]'(Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hRim2) Nat.zero_lt_one)
      (rec = ((O₀, M₀, cut2cMkColPt 0 c, cut2cMkColPt 1 c), ![b_u, b_e, b_f, b_last]) ∨
       rec = ((O₀, M₀, cut2cMkColPt 1 c, cut2cMkColPt 0 c), ![b_u, b_e, b_last, b_f]) ∨
       (∃ r : Fin S,
         let s₀ : ℝ := (r.val : ℝ) / (S : ℝ)
         let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S : ℝ)
         let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c)
         let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c)
         let w₀ := rimW[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _))
         let w₁ := rimW[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt)
         rec = ((O₀, M₀, Q₁, Q₀), ![b_u, b_e, w₁, w₀]) ∨
         rec = ((O₀, M₀, Q₀, Q₁), ![b_u, b_e, w₀, w₁]))) →
      ∃ lam0 lamE lamC : ℝ,
        0 ≤ lam0 ∧ 0 ≤ lamE ∧ 0 ≤ lamC ∧ lam0 + lamE + lamC = 1 ∧
        cut2cProj02 x = lam0 • p₀ + lamE • E + lamC • c ∧
        0 ≤ x 1 ∧
        (lamE = 0 → x 1 ≤ lamC) ∧
        (x 1 ≤ lamC →
          cut2cwTetAffEval rec.1 rec.2 x =
            (1 - 2 * lamE - lamC) • b_u + (2 * lamE) • b_e + (lamC - x 1) • b_f +
              (x 1) • b_last) ∧
        (lamC < x 1 →
          cut2cwTetAffEval rec.1 rec.2 x =
            (1 - 2 * lamE + 2 * δ_E * (x 1 - lamC) - lamC) • b_u +
            (2 * lamE - (1 + 2 * δ_E) * (x 1 - lamC)) • b_e +
            (x 1) • cut2cInterpChain rimW (lamC / x 1)) := by
    clear hus3 hlen hQ_ne_p0 hQ_nodup hSlant hSecDet hPrimInter hWallTetCramer
      hCornerEq hRimProps hWallRecs_def wallRecs
    intro E c m₁_2d δ_E b_u b_e b_f rimW rec x hRim2 hδ_abs hm₁_eq hDet hCramer hx
      O₀ M₀ S b_last hShape
    have hb_nonneg : ∀ j : Fin 4, 0 ≤ cut2cwTetBary rec.1 x j := hCramer.1.mp hx
    let b₀ := cut2cwTetBary rec.1 x 0
    let b₁ := cut2cwTetBary rec.1 x 1
    let b₂ := cut2cwTetBary rec.1 x 2
    let b₃ := cut2cwTetBary rec.1 x 3
    have hb₀ : 0 ≤ b₀ := hb_nonneg 0
    have hb₁ : 0 ≤ b₁ := hb_nonneg 1
    have hb₂ : 0 ≤ b₂ := hb_nonneg 2
    have hb₃ : 0 ≤ b₃ := hb_nonneg 3
    have hb_sum : b₀ + b₁ + b₂ + b₃ = 1 := hBarySum rec.1 hDet x
    have hx_comb : x = b₀ • rec.1.1 + b₁ • rec.1.2.1 + b₂ • rec.1.2.2.1 + b₃ • rec.1.2.2.2 :=
      hCramer.2
    have hEval_comb : cut2cwTetAffEval rec.1 rec.2 x =
        b₀ • rec.2 0 + b₁ • rec.2 1 + b₂ • rec.2 2 + b₃ • rec.2 3 :=
      hAffEvalExpand rec.1 rec.2 x
    rcases abs_lt.mp hδ_abs with ⟨hδ_lo, hδ_hi⟩
    have hδ_minus_pos : 0 < 1 / 2 - δ_E := by linarith
    have hδ_plus_pos : 0 < 1 / 2 + δ_E := by linarith
    rcases hShape with hBaseR | hBaseL | ⟨r, hRimRL⟩
    · 
      let lam0 : ℝ := b₀ + (1 / 2) * b₁
      let lamE : ℝ := (1 / 2) * b₁
      let lamC : ℝ := b₂ + b₃
      have hx_eq : x = b₀ • O₀ + b₁ • M₀ + b₂ • cut2cMkColPt 0 c + b₃ • cut2cMkColPt 1 c := by
        simpa [hBaseR] using hx_comb
      have hx1_eq : x 1 = b₃ := by
        have h1 := congrArg (fun v : R3 => v 1) hx_eq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, O₀, M₀, hCol1] at h1
        linarith
      have hproj_eq : cut2cProj02 x = lam0 • p₀ + lamE • E + lamC • c := by
        have hp := congrArg cut2cProj02 hx_eq
        simp only [hProjAdd, hProjSmul, O₀, M₀, hColProj] at hp
        rw [hp]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          lam0, lamE, lamC] <;> ring
      refine ⟨lam0, lamE, lamC,
        by dsimp only [lam0]; linarith,
        by dsimp only [lamE]; linarith,
        by dsimp only [lamC]; linarith,
        by dsimp only [lam0, lamE, lamC]; linarith,
        hproj_eq, by linarith,
        fun _ => by dsimp only [lamC]; linarith,
        ?_,
        fun hlt => by dsimp only [lamC] at hlt; linarith⟩
      intro _
      have hev : cut2cwTetAffEval rec.1 rec.2 x =
          b₀ • b_u + b₁ • b_e + b₂ • b_f + b₃ • b_last := by
        rw [hEval_comb, hBaseR]; rfl
      rw [hev]
      have hc0 : b₀ = 1 - 2 * lamE - lamC := by dsimp [lamE, lamC]; linarith
      have hc1 : b₁ = 2 * lamE := by dsimp [lamE]; ring
      have hc2 : b₂ = lamC - x 1 := by dsimp [lamC]; linarith
      rw [hc0, hc1, hc2, hx1_eq]
    · 
      let lam0 : ℝ := b₀ + (1 / 2) * b₁
      let lamE : ℝ := (1 / 2) * b₁
      let lamC : ℝ := b₃ + b₂
      have hx_eq : x = b₀ • O₀ + b₁ • M₀ + b₂ • cut2cMkColPt 1 c + b₃ • cut2cMkColPt 0 c := by
        simpa [hBaseL] using hx_comb
      have hx1_eq : x 1 = b₂ := by
        have h1 := congrArg (fun v : R3 => v 1) hx_eq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, O₀, M₀, hCol1] at h1
        linarith
      have hproj_eq : cut2cProj02 x = lam0 • p₀ + lamE • E + lamC • c := by
        have hp := congrArg cut2cProj02 hx_eq
        simp only [hProjAdd, hProjSmul, O₀, M₀, hColProj] at hp
        rw [hp]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          lam0, lamE, lamC] <;> ring
      refine ⟨lam0, lamE, lamC,
        by dsimp only [lam0]; linarith,
        by dsimp only [lamE]; linarith,
        by dsimp only [lamC]; linarith,
        by dsimp only [lam0, lamE, lamC]; linarith,
        hproj_eq, by linarith,
        fun _ => by dsimp only [lamC]; linarith,
        ?_,
        fun hlt => by dsimp only [lamC] at hlt; linarith⟩
      intro _
      have hev : cut2cwTetAffEval rec.1 rec.2 x =
          b₀ • b_u + b₁ • b_e + b₂ • b_last + b₃ • b_f := by
        rw [hEval_comb, hBaseL]; rfl
      rw [hev]
      have hc0 : b₀ = 1 - 2 * lamE - lamC := by dsimp [lamE, lamC]; linarith
      have hc1 : b₁ = 2 * lamE := by dsimp [lamE]; ring
      have hc3 : b₃ = lamC - x 1 := by dsimp [lamC]; linarith
      rw [hc0, hc1, hc3, hx1_eq]
      abel
    · 
      dsimp only at hRimRL
      let s₀ : ℝ := (r.val : ℝ) / (S : ℝ)
      let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S : ℝ)
      let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c)
      let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c)
      let w₀ := rimW[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _))
      let w₁ := rimW[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt)
      have hUnifiedRim : ∃ b_Q0 b_Q1 : ℝ,
          0 ≤ b_Q0 ∧ 0 ≤ b_Q1 ∧ b₀ + b₁ + b_Q0 + b_Q1 = 1 ∧
          x = b₀ • O₀ + b₁ • M₀ + b_Q0 • Q₀ + b_Q1 • Q₁ ∧
          cut2cwTetAffEval rec.1 rec.2 x = b₀ • b_u + b₁ • b_e + b_Q0 • w₀ + b_Q1 • w₁ := by
        rcases hRimRL with hRimR | hRimL
        · refine ⟨b₃, b₂, hb₃, hb₂, by linarith, ?_, ?_⟩
          · have hx' : x = b₀ • O₀ + b₁ • M₀ + b₂ • Q₁ + b₃ • Q₀ := by
              simpa [hRimR, Q₀, Q₁, s₀, s₁] using hx_comb
            rw [hx']; abel
          · have hev : cut2cwTetAffEval rec.1 rec.2 x =
                b₀ • b_u + b₁ • b_e + b₂ • w₁ + b₃ • w₀ := by
              rw [hEval_comb, hRimR]; rfl
            rw [hev]; abel
        · refine ⟨b₂, b₃, hb₂, hb₃, hb_sum, ?_, ?_⟩
          · simpa [hRimL, Q₀, Q₁, s₀, s₁] using hx_comb
          · rw [hEval_comb, hRimL]; rfl
      obtain ⟨b_Q0, b_Q1, hb_Q0, hb_Q1, hb_sumQ, hx_eq, hev_eq⟩ := hUnifiedRim
      have hS_pos_nat : 0 < S := by omega
      have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos_nat
      have hS_ne : (S : ℝ) ≠ 0 := ne_of_gt hS_pos
      have hr_lt_S : (r.val : ℝ) < (S : ℝ) := Nat.cast_lt.mpr r.isLt
      have hr1_le_S : ((r.val + 1 : ℕ) : ℝ) ≤ (S : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt r.isLt)
      have hs₀_nonneg : 0 ≤ s₀ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hS_pos)
      have hs₀_lt1 : s₀ < 1 := (div_lt_one hS_pos).mpr hr_lt_S
      have h1s₀_pos : 0 < 1 - s₀ := by linarith
      have hs₁_pos : 0 < s₁ := div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hS_pos
      have hs₁_le1 : s₁ ≤ 1 := (div_le_one hS_pos).mpr hr1_le_S
      have h1s₁_nonneg : 0 ≤ 1 - s₁ := by linarith
      let μ_m : ℝ := b_Q0 * (1 - s₀) + b_Q1 * (1 - s₁)
      let μ_c : ℝ := b_Q0 * s₀ + b_Q1 * s₁
      have hμ_m_nonneg : 0 ≤ μ_m :=
        add_nonneg (mul_nonneg hb_Q0 (le_of_lt h1s₀_pos)) (mul_nonneg hb_Q1 h1s₁_nonneg)
      have hμ_c_nonneg : 0 ≤ μ_c :=
        add_nonneg (mul_nonneg hb_Q0 hs₀_nonneg) (mul_nonneg hb_Q1 (le_of_lt hs₁_pos))
      have hμ_sum : μ_m + μ_c = b_Q0 + b_Q1 := by dsimp [μ_m, μ_c]; ring
      have hx1_eq : x 1 = b_Q0 + b_Q1 := by
        have h1 := congrArg (fun v : R3 => v 1) hx_eq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, O₀, M₀, Q₀, Q₁, hCol1] at h1
        linarith
      let lam0 : ℝ := b₀ + (1 / 2) * b₁ + (1 / 2 - δ_E) * μ_m
      let lamE : ℝ := (1 / 2) * b₁ + (1 / 2 + δ_E) * μ_m
      let lamC : ℝ := μ_c
      have hlam0_nonneg : 0 ≤ lam0 :=
        add_nonneg (by linarith) (mul_nonneg (le_of_lt hδ_minus_pos) hμ_m_nonneg)
      have hlamE_nonneg : 0 ≤ lamE :=
        add_nonneg (by linarith) (mul_nonneg (le_of_lt hδ_plus_pos) hμ_m_nonneg)
      have hlam_sum : lam0 + lamE + lamC = 1 := by
        dsimp [lam0, lamE, lamC]; linarith
      have hproj_eq : cut2cProj02 x = lam0 • p₀ + lamE • E + lamC • c := by
        have hp := congrArg cut2cProj02 hx_eq
        simp only [hProjAdd, hProjSmul, O₀, M₀, Q₀, Q₁, hColProj, hm₁_eq] at hp
        rw [hp]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          lam0, lamE, lamC, μ_m, μ_c] <;> ring
      have hlamE_zero_imp : lamE = 0 → x 1 ≤ lamC := by
        intro hE0
        have hμ0 : μ_m = 0 := by
          dsimp [lamE] at hE0
          nlinarith
        dsimp [lamC]
        linarith
      refine ⟨lam0, lamE, lamC, hlam0_nonneg, hlamE_nonneg, hμ_c_nonneg, hlam_sum,
        hproj_eq, by linarith, hlamE_zero_imp, ?_, ?_⟩
      · 
        intro hx1_le
        have hμ0 : μ_m = 0 := by dsimp [lamC] at hx1_le; linarith
        have hb_Q0_zero : b_Q0 = 0 := by
          dsimp [μ_m] at hμ0
          have hterm2 : 0 ≤ b_Q1 * (1 - s₁) := mul_nonneg hb_Q1 h1s₁_nonneg
          nlinarith
        have hb_Q1_s1 : b_Q1 * (1 - s₁) = 0 := by
          dsimp [μ_m] at hμ0
          rw [hb_Q0_zero, zero_mul, zero_add] at hμ0
          exact hμ0
        have hlamC_eq_x1 : lamC = x 1 := by dsimp [lamC]; linarith
        have hb_Q1_eq_x1 : b_Q1 = x 1 := by linarith
        have hb₁_eq : b₁ = 2 * lamE := by dsimp only [lamE]; rw [hμ0]; ring
        have hb₀_eq : b₀ = 1 - 2 * lamE - lamC := by linarith
        rw [hev_eq, hb₀_eq, hb₁_eq, hb_Q0_zero, zero_smul, add_zero, hb_Q1_eq_x1,
          hlamC_eq_x1, sub_self, zero_smul, add_zero]
        by_cases hx1_zero : x 1 = 0
        · rw [hx1_zero, zero_smul, zero_smul]
        · rw [hb_Q1_eq_x1] at hb_Q1_s1
          have h1s₁_zero : 1 - s₁ = 0 := (mul_eq_zero.mp hb_Q1_s1).resolve_left hx1_zero
          have hs₁_one : ((r.val + 1 : ℕ) : ℝ) / (S : ℝ) = 1 := by
            dsimp [s₁] at h1s₁_zero; linarith
          have hr1_cast : ((r.val + 1 : ℕ) : ℝ) = (S : ℝ) :=
            (div_eq_one_iff_eq hS_ne).mp hs₁_one
          have hr1_eq_S : r.val + 1 = S := Nat.cast_inj.mp hr1_cast
          have hw1_eq_last : w₁ = b_last :=
            hListGetEq rimW (r.val + 1) S _ _ hr1_eq_S
          rw [hw1_eq_last]
      · 
        intro hlt
        have hx1_pos : 0 < x 1 := lt_of_le_of_lt hμ_c_nonneg hlt
        have hx1_ne : x 1 ≠ 0 := ne_of_gt hx1_pos
        have hμm_eq : μ_m = x 1 - lamC := by dsimp [lamC]; linarith
        have hb₁_eq : b₁ = 2 * lamE - (1 + 2 * δ_E) * (x 1 - lamC) := by
          dsimp only [lamE]; rw [hμm_eq]; ring
        have hb₀_eq : b₀ = 1 - 2 * lamE + 2 * δ_E * (x 1 - lamC) - lamC := by
          linarith
        have hnot1 : ¬ rimW.length ≤ 1 := by omega
        have hu_nonneg : 0 ≤ lamC / x 1 := div_nonneg hμ_c_nonneg (le_of_lt hx1_pos)
        have hu_lt1 : lamC / x 1 < 1 := (div_lt_one hx1_pos).mpr hlt
        have hSu_nonneg : 0 ≤ (S : ℝ) * (lamC / x 1) :=
          mul_nonneg (le_of_lt hS_pos) hu_nonneg
        have hSu_lt_S : (S : ℝ) * (lamC / x 1) < (S : ℝ) := by
          nlinarith
        have hSu_eq : (S : ℝ) * (lamC / x 1) = (r.val : ℝ) + b_Q1 / x 1 := by
          have hcast_r1 : ((r.val + 1 : ℕ) : ℝ) = (r.val : ℝ) + 1 := by push_cast; ring
          dsimp [lamC, μ_c, s₀, s₁]
          rw [hcast_r1, hx1_eq]
          have hsum_ne : b_Q0 + b_Q1 ≠ 0 := by rwa [← hx1_eq]
          field_simp [hS_ne, hsum_ne]
          ring
        have hmin_eq : min ((rimW.length - 1 : ℕ) : ℝ)
            (((rimW.length - 1 : ℕ) : ℝ) * (lamC / x 1)) = (S : ℝ) * (lamC / x 1) := by
          change min (S : ℝ) ((S : ℝ) * (lamC / x 1)) = (S : ℝ) * (lamC / x 1)
          exact min_eq_right (le_of_lt hSu_lt_S)
        have hs_val : max (0 : ℝ) (min ((rimW.length - 1 : ℕ) : ℝ)
            (((rimW.length - 1 : ℕ) : ℝ) * (lamC / x 1))) = (r.val : ℝ) + b_Q1 / x 1 := by
          rw [hmin_eq, max_eq_right hSu_nonneg, hSu_eq]
        have hInterp_eval : (x 1) • cut2cInterpChain rimW (lamC / x 1) =
            b_Q0 • w₀ + b_Q1 • w₁ := by
          unfold cut2cInterpChain
          simp only [hnot1, ↓reduceDIte]
          by_cases hbQ0_pos : 0 < b_Q0
          · have hbQ1_lt : b_Q1 < x 1 := by linarith
            have hdiv_nonneg : 0 ≤ b_Q1 / x 1 := div_nonneg hb_Q1 (le_of_lt hx1_pos)
            have hdiv_lt1 : b_Q1 / x 1 < 1 := (div_lt_one hx1_pos).mpr hbQ1_lt
            have hfloor_eq : Int.floor ((r.val : ℝ) + b_Q1 / x 1) = (r.val : ℤ) := by
              rw [Int.floor_eq_iff, Int.cast_natCast]
              exact ⟨by linarith, by linarith⟩
            have hk_eq : min (rimW.length - 1 - 1)
                (Int.floor (max (0 : ℝ) (min ((rimW.length - 1 : ℕ) : ℝ)
                  (((rimW.length - 1 : ℕ) : ℝ) * (lamC / x 1))))).toNat = r.val := by
              rw [hs_val, hfloor_eq, Int.toNat_natCast]
              have hr_le : r.val ≤ rimW.length - 1 - 1 := by
                have := r.isLt; dsimp [S] at this; omega
              exact Nat.min_eq_right hr_le
            have hget0 : rimW[min (rimW.length - 1 - 1)
                (Int.floor (max (0 : ℝ) (min ((rimW.length - 1 : ℕ) : ℝ)
                  (((rimW.length - 1 : ℕ) : ℝ) * (lamC / x 1))))).toNat]'
                (by omega) = w₀ :=
              hListGetEq rimW _ r.val _ _ hk_eq
            have hget1 : rimW[min (rimW.length - 1 - 1)
                (Int.floor (max (0 : ℝ) (min ((rimW.length - 1 : ℕ) : ℝ)
                  (((rimW.length - 1 : ℕ) : ℝ) * (lamC / x 1))))).toNat + 1]'
                (by omega) = w₁ :=
              hListGetEq rimW _ (r.val + 1) _ _ (congrArg (· + 1) hk_eq)
            have hα_sub : max (0 : ℝ) (min ((rimW.length - 1 : ℕ) : ℝ)
                (((rimW.length - 1 : ℕ) : ℝ) * (lamC / x 1))) -
                ((min (rimW.length - 1 - 1)
                  (Int.floor (max (0 : ℝ) (min ((rimW.length - 1 : ℕ) : ℝ)
                    (((rimW.length - 1 : ℕ) : ℝ) * (lamC / x 1))))).toNat : ℕ) : ℝ) =
                b_Q1 / x 1 := by
              rw [hk_eq, hs_val]; ring
            have h1α_eq : 1 - b_Q1 / x 1 = b_Q0 / x 1 := by
              field_simp [hx1_ne]; linarith
            rw [hget0, hget1, hα_sub, h1α_eq, smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ hx1_ne, mul_div_cancel₀ _ hx1_ne]
          · have hbQ0_zero : b_Q0 = 0 := le_antisymm (le_of_not_gt hbQ0_pos) hb_Q0
            have hbQ1_eq : b_Q1 = x 1 := by linarith
            have hs_nat : (r.val : ℝ) + b_Q1 / x 1 = ((r.val + 1 : ℕ) : ℝ) := by
              rw [hbQ1_eq, div_self hx1_ne]; push_cast; ring
            have hr1_lt_S_real : ((r.val + 1 : ℕ) : ℝ) < (S : ℝ) := by
              rw [← hs_nat, ← hSu_eq]; exact hSu_lt_S
            have hr1_lt_S : r.val + 1 < S := Nat.cast_lt.mp hr1_lt_S_real
            have hfloor_eq : Int.floor (((r.val + 1 : ℕ) : ℝ)) = ((r.val + 1 : ℕ) : ℤ) :=
              Int.floor_natCast (r.val + 1)
            have hk_eq : min (rimW.length - 1 - 1)
                (Int.floor (max (0 : ℝ) (min ((rimW.length - 1 : ℕ) : ℝ)
                  (((rimW.length - 1 : ℕ) : ℝ) * (lamC / x 1))))).toNat = r.val + 1 := by
              rw [hs_val, hs_nat, hfloor_eq, Int.toNat_natCast]
              have hr1_le : r.val + 1 ≤ rimW.length - 1 - 1 := by
                dsimp [S] at hr1_lt_S; omega
              exact Nat.min_eq_right hr1_le
            have hget0 : rimW[min (rimW.length - 1 - 1)
                (Int.floor (max (0 : ℝ) (min ((rimW.length - 1 : ℕ) : ℝ)
                  (((rimW.length - 1 : ℕ) : ℝ) * (lamC / x 1))))).toNat]'
                (by omega) = w₁ :=
              hListGetEq rimW _ (r.val + 1) _ _ hk_eq
            have hα0 : max (0 : ℝ) (min ((rimW.length - 1 : ℕ) : ℝ)
                (((rimW.length - 1 : ℕ) : ℝ) * (lamC / x 1))) -
                ((min (rimW.length - 1 - 1)
                  (Int.floor (max (0 : ℝ) (min ((rimW.length - 1 : ℕ) : ℝ)
                    (((rimW.length - 1 : ℕ) : ℝ) * (lamC / x 1))))).toNat : ℕ) : ℝ) = 0 := by
              rw [hk_eq, hs_val, hs_nat]; ring
            rw [hget0, hα0, sub_zero, one_smul, zero_smul, add_zero,
              hbQ0_zero, zero_smul, zero_add, hbQ1_eq]
        rw [hev_eq, hb₀_eq, hb₁_eq, hInterp_eval, add_assoc]

  
  
  
  let k := us.length
  have hMemCases : ∀ rec ∈ wallRecs,
      ∃ (i : Fin k) (isLeft : Bool),
        let prevIdx : Fin k := ⟨(i.val + k - 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        let nextIdx : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        let sec : Fin k := if isLeft then i else prevIdx
        let y_idx : Fin k := if isLeft then nextIdx else prevIdx
        let v := us[i.val]'i.isLt
        let y := us[y_idx.val]'y_idx.isLt
        let E := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
        let c := (1 / 3 : ℝ) • p₀ +
          (1 / 3 : ℝ) • (Q_u[sec.val]'(Nat.lt_of_lt_of_eq sec.isLt hlen.symm)) +
          (1 / 3 : ℝ) • (Q_u[(sec.val + 1) % k]'(Nat.lt_of_lt_of_eq
            (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm))
        let m₁_2d : ℝ × ℝ := ((p₀.1 + E.1) / 2, mBotZOf v)
        let rim := if isLeft then
            (if isInt = false ∧ i.val = 0 then
              cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
            else
              (cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).drop
                (wChainInt v).length)
          else
            (if isInt = false ∧ i.val = k - 1 then
              cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
            else
              ((cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).take
                ((wChainInt v).length + 1)).reverse)
        let rimW := rim.map (cut2cFlagPt n h' c₁ δ C'₂)
        let O₀ := cut2cMkColPt 0 p₀
        let M₀ := cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • E)
        let b_u := simpBarycenter n {v_u}
        let b_e := simpBarycenter n {v_u, vMap v}
        let b_f := simpBarycenter n {v_u, vMap v, vMap y}
        (if isLeft then (isInt = true ∨ i.val + 1 < k) else (isInt = true ∨ 0 < i.val)) ∧
        ∃ (hRim2 : 2 ≤ rimW.length),
          let S : ℕ := rimW.length - 1
          let b_last : Fin n → ℝ :=
            rimW[S]'(Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hRim2) Nat.zero_lt_one)
          b_last = cut2cFlagPt n h' c₁ δ C'₂ (rim.getLastD {v_u, vMap v, vMap y}) ∧
          (rec = ((O₀, M₀, cut2cMkColPt 0 c, cut2cMkColPt 1 c), ![b_u, b_e, b_f, b_last]) ∨
           rec = ((O₀, M₀, cut2cMkColPt 1 c, cut2cMkColPt 0 c), ![b_u, b_e, b_last, b_f]) ∨
           (∃ r : Fin S,
             let s₀ : ℝ := (r.val : ℝ) / (S : ℝ)
             let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S : ℝ)
             let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c)
             let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c)
             let w₀ := rimW[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _))
             let w₁ := rimW[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt)
             rec = ((O₀, M₀, Q₁, Q₀), ![b_u, b_e, w₁, w₀]) ∨
             rec = ((O₀, M₀, Q₀, Q₁), ![b_u, b_e, w₀, w₁]))) := by
    intro rec hrec
    dsimp only [k] at *
    rw [hWallRecs_def] at hrec
    unfold cut2cwWallRecords at hrec
    rcases List.mem_flatMap.mp hrec with ⟨i, _, hrec_i⟩
    dsimp only at hrec_i
    have hB_getD : Q_u.getD i.val p₀ = Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm) :=
      List.getD_eq_getElem Q_u p₀ (Nat.lt_of_lt_of_eq i.isLt hlen.symm)
    have hprev_lt : (i.val + us.length - 1) % us.length < Q_u.length :=
      Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm
    have hnext_lt : (i.val + 1) % us.length < Q_u.length :=
      Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm
    have hA_getD : Q_u.getD ((i.val + us.length - 1) % us.length) p₀ =
        Q_u[(i.val + us.length - 1) % us.length]'hprev_lt :=
      List.getD_eq_getElem Q_u p₀ hprev_lt
    have hC_getD : Q_u.getD ((i.val + 1) % us.length) p₀ =
        Q_u[(i.val + 1) % us.length]'hnext_lt :=
      List.getD_eq_getElem Q_u p₀ hnext_lt
    have hm1_fst : (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) •
        (Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))).1, mBotZOf (us[i.val]'i.isLt)) =
        ((p₀.1 + (Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)).1) / 2,
          mBotZOf (us[i.val]'i.isLt)) :=
      Prod.ext (by simp; ring) rfl
    rcases List.mem_append.mp hrec_i with hrec_R | hrec_L
    · 
      by_cases hActR : isInt = true ∨ 0 < i.val
      · simp only [hActR, ↓reduceIte] at hrec_R
        refine ⟨i, false, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        let rimR_i := if isInt = false ∧ i.val = us.length - 1 then
            cut2cBdryEdgeRimSimps v_u (vMap (us[i.val]'i.isLt))
              (tChainBdry (us[i.val]'i.isLt)) (wChainBdry (us[i.val]'i.isLt))
          else
            ((cut2cIntEdgeRimSimps v_u (vMap (us[i.val]'i.isLt))
              (tChainInt (us[i.val]'i.isLt)) (wChainInt (us[i.val]'i.isLt))).take
                ((wChainInt (us[i.val]'i.isLt)).length + 1)).reverse
        have hRimR2_raw : 2 ≤ rimR_i.length := (hRimProps i).1 hActR
        have hRimR_pos : 0 < rimR_i.length :=
          Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hRimR2_raw
        have hRimW2 : 2 ≤ (rimR_i.map (cut2cFlagPt n h' c₁ δ C'₂)).length := by
          dsimp only [rimR_i]; rwa [List.length_map]
        have hb_lastR_eq : (rimR_i.map (cut2cFlagPt n h' c₁ δ C'₂))[(rimR_i.map
            (cut2cFlagPt n h' c₁ δ C'₂)).length - 1]'(Nat.sub_lt
              (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hRimW2) Nat.zero_lt_one) =
            cut2cFlagPt n h' c₁ δ C'₂ (rimR_i.getLastD
              {v_u, vMap (us[i.val]'i.isLt),
               vMap (us[(i.val + us.length - 1) % us.length]'
                 (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}) := by
          rw [List.getElem_map]
          congr 1
          rw [hGetLastD rimR_i _ hRimR_pos]
          exact hListGetEq rimR_i _ _ _ _ (by simp [List.length_map])
        refine ⟨hActR, hRimW2, hb_lastR_eq, ?_⟩
        have hc_eq : (1 / 3 : ℝ) • p₀ +
            (1 / 3 : ℝ) • Q_u.getD ((i.val + us.length - 1) % us.length) p₀ +
            (1 / 3 : ℝ) • Q_u.getD i.val p₀ =
            (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q_u[(i.val + us.length - 1) % us.length]'hprev_lt) +
            (1 / 3 : ℝ) • (Q_u[((i.val + us.length - 1) % us.length + 1) % us.length]'
              (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)) := by
          rw [hA_getD, hB_getD,
            hListGetEq Q_u (((i.val + us.length - 1) % us.length + 1) % us.length)
              i.val _ _ (hPrevNext hus3 i)]
        rcases List.mem_cons.mp hrec_R with hBase | hRim
        · left
          change _ = _ at hb_lastR_eq
          dsimp only [rimR_i] at hb_lastR_eq
          rw [hBase, hc_eq, hB_getD, ← hb_lastR_eq]
        · right; right
          rcases List.mem_map.mp hRim with ⟨r, _, hr_eq⟩
          let r' : Fin ((rimR_i.map (cut2cFlagPt n h' c₁ δ C'₂)).length - 1) :=
            ⟨r.val, by have hr := r.isLt; dsimp only [rimR_i]; simp only [List.length_map]; exact hr⟩
          refine ⟨r', Or.inl ?_⟩
          rw [← hr_eq, hc_eq, hB_getD, hm1_fst]
          congr 1
          · dsimp only [r', rimR_i]
            simp only [List.length_map]
          · dsimp only [r', rimR_i]
            simp only [List.getElem_map]
      · simp only [hActR, ↓reduceIte] at hrec_R
        cases hrec_R
    · 
      by_cases hActL : isInt = true ∨ i.val + 1 < us.length
      · simp only [hActL, ↓reduceIte] at hrec_L
        refine ⟨i, true, ?_⟩
        simp only [↓reduceIte]
        let rimL_i := if isInt = false ∧ i.val = 0 then
            cut2cBdryEdgeRimSimps v_u (vMap (us[i.val]'i.isLt))
              (tChainBdry (us[i.val]'i.isLt)) (wChainBdry (us[i.val]'i.isLt))
          else
            (cut2cIntEdgeRimSimps v_u (vMap (us[i.val]'i.isLt))
              (tChainInt (us[i.val]'i.isLt)) (wChainInt (us[i.val]'i.isLt))).drop
                (wChainInt (us[i.val]'i.isLt)).length
        have hRimL2_raw : 2 ≤ rimL_i.length := (hRimProps i).2.1 hActL
        have hRimL_pos : 0 < rimL_i.length :=
          Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hRimL2_raw
        have hRimW2 : 2 ≤ (rimL_i.map (cut2cFlagPt n h' c₁ δ C'₂)).length := by
          dsimp only [rimL_i]; rwa [List.length_map]
        have hb_lastL_eq : (rimL_i.map (cut2cFlagPt n h' c₁ δ C'₂))[(rimL_i.map
            (cut2cFlagPt n h' c₁ δ C'₂)).length - 1]'(Nat.sub_lt
              (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hRimW2) Nat.zero_lt_one) =
            cut2cFlagPt n h' c₁ δ C'₂ (rimL_i.getLastD
              {v_u, vMap (us[i.val]'i.isLt),
               vMap (us[(i.val + 1) % us.length]'
                 (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}) := by
          rw [List.getElem_map]
          congr 1
          rw [hGetLastD rimL_i _ hRimL_pos]
          exact hListGetEq rimL_i _ _ _ _ (by simp [List.length_map])
        refine ⟨hActL, hRimW2, hb_lastL_eq, ?_⟩
        have hc_eq : (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_u.getD i.val p₀ +
            (1 / 3 : ℝ) • Q_u.getD ((i.val + 1) % us.length) p₀ =
            (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)) +
            (1 / 3 : ℝ) • (Q_u[(i.val + 1) % us.length]'hnext_lt) := by
          rw [hB_getD, hC_getD]
        rcases List.mem_cons.mp hrec_L with hBase | hRim
        · right; left
          dsimp only [rimL_i] at hb_lastL_eq
          rw [hBase, hc_eq, hB_getD, ← hb_lastL_eq]
        · right; right
          rcases List.mem_map.mp hRim with ⟨r, _, hr_eq⟩
          let r' : Fin ((rimL_i.map (cut2cFlagPt n h' c₁ δ C'₂)).length - 1) :=
            ⟨r.val, by have hr := r.isLt; dsimp only [rimL_i]; simp only [List.length_map]; exact hr⟩
          refine ⟨r', Or.inr ?_⟩
          rw [← hr_eq, hc_eq, hB_getD, hm1_fst]
          congr 1
          · dsimp only [r', rimL_i]
            simp only [List.length_map]
          · dsimp only [r', rimL_i]
            simp only [List.getElem_map]
      · simp only [hActL, ↓reduceIte] at hrec_L
        cases hrec_L

  
  
  
  have hSeamTrichotomy : ∀ (i₁ i₂ : Fin k) (isLeft₁ isLeft₂ : Bool)
      (lam0_1 lamE_1 lamC_1 lam0_2 lamE_2 lamC_2 : ℝ),
      let prev₁ : Fin k := ⟨(i₁.val + k - 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)⟩
      let prev₂ : Fin k := ⟨(i₂.val + k - 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)⟩
      let sec₁ : Fin k := if isLeft₁ then i₁ else prev₁
      let sec₂ : Fin k := if isLeft₂ then i₂ else prev₂
      let E₁ := Q_u[i₁.val]'(Nat.lt_of_lt_of_eq i₁.isLt hlen.symm)
      let E₂ := Q_u[i₂.val]'(Nat.lt_of_lt_of_eq i₂.isLt hlen.symm)
      let c₁_pt := (1 / 3 : ℝ) • p₀ +
        (1 / 3 : ℝ) • (Q_u[sec₁.val]'(Nat.lt_of_lt_of_eq sec₁.isLt hlen.symm)) +
        (1 / 3 : ℝ) • (Q_u[(sec₁.val + 1) % k]'(Nat.lt_of_lt_of_eq
          (Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) hlen.symm))
      let c₂_pt := (1 / 3 : ℝ) • p₀ +
        (1 / 3 : ℝ) • (Q_u[sec₂.val]'(Nat.lt_of_lt_of_eq sec₂.isLt hlen.symm)) +
        (1 / 3 : ℝ) • (Q_u[(sec₂.val + 1) % k]'(Nat.lt_of_lt_of_eq
          (Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) hlen.symm))
      (if isLeft₁ then (isInt = true ∨ i₁.val + 1 < k) else (isInt = true ∨ 0 < i₁.val)) →
      (if isLeft₂ then (isInt = true ∨ i₂.val + 1 < k) else (isInt = true ∨ 0 < i₂.val)) →
      0 ≤ lam0_1 → 0 ≤ lamE_1 → 0 ≤ lamC_1 → lam0_1 + lamE_1 + lamC_1 = 1 →
      0 ≤ lam0_2 → 0 ≤ lamE_2 → 0 ≤ lamC_2 → lam0_2 + lamE_2 + lamC_2 = 1 →
      lam0_1 • p₀ + lamE_1 • E₁ + lamC_1 • c₁_pt =
        lam0_2 • p₀ + lamE_2 • E₂ + lamC_2 • c₂_pt →
      (i₁ = i₂ ∧ isLeft₁ = isLeft₂ ∧ lam0_1 = lam0_2 ∧ lamE_1 = lamE_2 ∧ lamC_1 = lamC_2) ∨
      (lamE_1 = 0 ∧ lamC_1 = 0 ∧ lamE_2 = 0 ∧ lamC_2 = 0) ∨
      (((isLeft₁ = true ∧ isLeft₂ = false ∧ i₂.val = (i₁.val + 1) % k ∧
           (i₂.val + k - 1) % k = i₁.val ∧ (isInt = true ∨ i₁.val + 1 < k)) ∨
        (isLeft₁ = false ∧ isLeft₂ = true ∧ i₁.val = (i₂.val + 1) % k ∧
           (i₁.val + k - 1) % k = i₂.val ∧ (isInt = true ∨ i₂.val + 1 < k))) ∧
       lamE_1 = 0 ∧ lamE_2 = 0 ∧ lamC_1 = lamC_2) ∨
      (i₁ = i₂ ∧ isLeft₁ ≠ isLeft₂ ∧ (isInt = true ∨ 0 < i₁.val) ∧
        (isInt = true ∨ i₁.val + 1 < k) ∧ lamC_1 = 0 ∧ lamC_2 = 0 ∧ lamE_1 = lamE_2) := by
    clear hSlant hWallTetCramer hCornerEq hRimProps hMasterEval hMemCases hWallRecs_def wallRecs
    let hk_pos : 0 < k := by omega
    let prevOf : Fin k → Fin k := fun a => ⟨(a.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩
    let nextOf : Fin k → Fin k := fun a => ⟨(a.val + 1) % k, Nat.mod_lt _ hk_pos⟩
    let Q_at : Fin k → ℝ × ℝ := fun a => Q_u[a.val]'(Nat.lt_of_lt_of_eq a.isLt hlen.symm)
    have hNextPrevFin : ∀ a : Fin k, prevOf (nextOf a) = a :=
      fun a => Fin.ext (hNextPrev hus3 a)
    have hPrevNextFin : ∀ a : Fin k, nextOf (prevOf a) = a :=
      fun a => Fin.ext (hPrevNext hus3 a)
    have hNextInj : ∀ {a b : Fin k}, nextOf a = nextOf b → a = b := by
      intro a b hab
      calc a = prevOf (nextOf a) := (hNextPrevFin a).symm
        _ = prevOf (nextOf b) := by rw [hab]
        _ = b := hNextPrevFin b
    have hQ_inj : ∀ {a b : Fin k}, Q_at a = Q_at b → a = b := by
      intro a b hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hQ_nodup).mp hab)
    have hQ_ne : ∀ a : Fin k, Q_at a ≠ p₀ :=
      fun a => hQ_ne_p0 (Q_at a) (List.getElem_mem _)
    have hConv3 : ∀ (A B C : ℝ × ℝ) (α₀ α₁ α₂ : ℝ),
        0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        α₀ • A + α₁ • B + α₂ • C ∈ triHull2D (A, B, C) := by
      intro A B C α₀ α₁ α₂ h0 h1 h2 hsum
      let S : Set (ℝ × ℝ) := {A, B, C}
      have hA : A ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have hB : B ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have hC : C ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      by_cases h12 : α₁ + α₂ = 0
      · have ha1 : α₁ = 0 := by linarith
        have ha2 : α₂ = 0 := by linarith
        have ha0 : α₀ = 1 := by linarith
        rw [ha0, ha1, ha2]
        simpa [triHull2D, S] using hA
      · have h12_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let w : ℝ × ℝ := (α₁ / (α₁ + α₂)) • B + (α₂ / (α₁ + α₂)) • C
        have hw : w ∈ convexHull ℝ S :=
          (convex_convexHull ℝ S) hB hC (div_nonneg h1 (le_of_lt h12_pos))
            (div_nonneg h2 (le_of_lt h12_pos)) (by field_simp [h12])
        have hcomb : α₀ • A + (α₁ + α₂) • w ∈ convexHull ℝ S :=
          (convex_convexHull ℝ S) hA hw h0 (le_of_lt h12_pos) (by linarith)
        have heq_w : α₀ • A + (α₁ + α₂) • w = α₀ • A + α₁ • B + α₂ • C := by
          dsimp [w]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            <;> field_simp [h12] <;> ring
        rw [← heq_w]
        exact hcomb
    have hSecActOf : ∀ (i : Fin k) (isLeft : Bool),
        (if isLeft then (isInt = true ∨ i.val + 1 < k) else (isInt = true ∨ 0 < i.val)) →
        let sec : Fin k := if isLeft then i else prevOf i
        isInt = true ∨ sec.val + 1 < k := by
      intro i isLeft hAct
      cases isLeft
      · dsimp only [Bool.false_eq_true, ↓reduceIte] at hAct ⊢
        rcases hAct with hInt | hi_pos
        · exact Or.inl hInt
        · right
          have hi_lt := i.isLt
          have h1 : i.val + k - 1 = (i.val - 1) + k := by omega
          have h2 : ((i.val - 1) + k) % k = i.val - 1 := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          dsimp [prevOf]
          rw [h1, h2]
          omega
      · simpa using hAct
    have hHalfWallProps : ∀ (i : Fin k) (isLeft : Bool) (lam0 lamE lamC : ℝ),
        (if isLeft then (isInt = true ∨ i.val + 1 < k) else (isInt = true ∨ 0 < i.val)) →
        0 ≤ lam0 → 0 ≤ lamE → 0 ≤ lamC → lam0 + lamE + lamC = 1 →
        let sec : Fin k := if isLeft then i else prevOf i
        let E := Q_at i
        let c_pt := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_at sec + (1 / 3 : ℝ) • Q_at (nextOf sec)
        let q := lam0 • p₀ + lamE • E + lamC • c_pt
        det2D (E - p₀) (c_pt - p₀) ≠ 0 ∧
        q ∈ triHull2D (p₀, Q_at sec, Q_at (nextOf sec)) ∧
        (isLeft = true →
          q = (lam0 + (1 / 3) * lamC) • p₀ + (lamE + (1 / 3) * lamC) • Q_at sec +
              ((1 / 3) * lamC) • Q_at (nextOf sec)) ∧
        (isLeft = false →
          q = (lam0 + (1 / 3) * lamC) • p₀ + ((1 / 3) * lamC) • Q_at sec +
              (lamE + (1 / 3) * lamC) • Q_at (nextOf sec)) := by
      intro i isLeft lam0 lamE lamC hAct h0 hE hC hsum sec E c_pt q
      have hSecAct := hSecActOf i isLeft hAct
      have hDetSec : 0 < det2D (Q_at sec - p₀) (Q_at (nextOf sec) - p₀) :=
        hSecDet sec hSecAct
      cases isLeft
      · 
        have hsec_eq : sec = prevOf i := rfl
        have hnext_sec : nextOf sec = i := hPrevNextFin i
        have hE_eq : E = Q_at (nextOf sec) := by dsimp [E]; rw [hnext_sec]
        have hdet_neg : det2D (E - p₀) (c_pt - p₀) =
            -(1 / 3 : ℝ) * det2D (Q_at sec - p₀) (Q_at (nextOf sec) - p₀) := by
          rw [hE_eq]; dsimp [c_pt, det2D]; ring
        have hq_exp : q = (lam0 + (1 / 3) * lamC) • p₀ + ((1 / 3) * lamC) • Q_at sec +
            (lamE + (1 / 3) * lamC) • Q_at (nextOf sec) := by
          dsimp [q, c_pt]; rw [hE_eq]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            <;> ring
        refine ⟨by linarith, ?_, ?_, ?_⟩
        · rw [hq_exp]
          exact hConv3 p₀ (Q_at sec) (Q_at (nextOf sec)) _ _ _
            (by linarith) (by linarith) (by linarith) (by linarith)
        · intro h; nomatch h
        · intro _; exact hq_exp
      · 
        have hsec_eq : sec = i := rfl
        have hE_eq : E = Q_at sec := rfl
        have hdet_pos : det2D (E - p₀) (c_pt - p₀) =
            (1 / 3 : ℝ) * det2D (Q_at sec - p₀) (Q_at (nextOf sec) - p₀) := by
          rw [hE_eq]; dsimp [c_pt, det2D]; ring
        have hq_exp : q = (lam0 + (1 / 3) * lamC) • p₀ + (lamE + (1 / 3) * lamC) • Q_at sec +
            ((1 / 3) * lamC) • Q_at (nextOf sec) := by
          dsimp [q, c_pt]; rw [hE_eq]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            <;> ring
        refine ⟨by linarith, ?_, ?_, ?_⟩
        · rw [hq_exp]
          exact hConv3 p₀ (Q_at sec) (Q_at (nextOf sec)) _ _ _
            (by linarith) (by linarith) (by linarith) (by linarith)
        · intro _; exact hq_exp
        · intro h; nomatch h
    
    have hAdjRay : ∀ (i_a i_b : Fin k) (isLeft_a isLeft_b : Bool)
        (l0_a lE_a lC_a l0_b lE_b lC_b : ℝ),
        let sec_a : Fin k := if isLeft_a then i_a else prevOf i_a
        let sec_b : Fin k := if isLeft_b then i_b else prevOf i_b
        let E_a := Q_at i_a
        let E_b := Q_at i_b
        let c_a := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_at sec_a + (1 / 3 : ℝ) • Q_at (nextOf sec_a)
        let c_b := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_at sec_b + (1 / 3 : ℝ) • Q_at (nextOf sec_b)
        (if isLeft_a then (isInt = true ∨ i_a.val + 1 < k) else (isInt = true ∨ 0 < i_a.val)) →
        (if isLeft_b then (isInt = true ∨ i_b.val + 1 < k) else (isInt = true ∨ 0 < i_b.val)) →
        0 ≤ l0_a → 0 ≤ lE_a → 0 ≤ lC_a → l0_a + lE_a + lC_a = 1 →
        0 ≤ l0_b → 0 ≤ lE_b → 0 ≤ lC_b → l0_b + lE_b + lC_b = 1 →
        sec_a ≠ sec_b →
        nextOf sec_a = sec_b →
        l0_a • p₀ + lE_a • E_a + lC_a • c_a = l0_b • p₀ + lE_b • E_b + lC_b • c_b →
        (lE_a = 0 ∧ lC_a = 0 ∧ lE_b = 0 ∧ lC_b = 0) ∨
        (i_a = i_b ∧ isLeft_a = false ∧ isLeft_b = true ∧
          (isInt = true ∨ 0 < i_a.val) ∧ (isInt = true ∨ i_a.val + 1 < k) ∧
          lC_a = 0 ∧ lC_b = 0 ∧ lE_a = lE_b) := by
      intro i_a i_b isLeft_a isLeft_b l0_a lE_a lC_a l0_b lE_b lC_b
        sec_a sec_b E_a E_b c_a c_b hAct_a hAct_b
        hl0_a hlE_a hlC_a hsum_a hl0_b hlE_b hlC_b hsum_b hsec_ne hadj hq_eq
      obtain ⟨hdet_a, hq_in_a, hq_La, hq_Ra⟩ :=
        hHalfWallProps i_a isLeft_a l0_a lE_a lC_a hAct_a hl0_a hlE_a hlC_a hsum_a
      obtain ⟨hdet_b, hq_in_b, hq_Lb, hq_Rb⟩ :=
        hHalfWallProps i_b isLeft_b l0_b lE_b lC_b hAct_b hl0_b hlE_b hlC_b hsum_b
      let q := l0_a • p₀ + lE_a • E_a + lC_a • c_a
      have hq_mem_inter : q ∈ triHull2D (p₀, Q_at sec_a, Q_at (nextOf sec_a)) ∩
          triHull2D (p₀, Q_at sec_b, Q_at (nextOf sec_b)) := by
        refine ⟨hq_in_a, ?_⟩
        dsimp [q]; rw [hq_eq]; exact hq_in_b
      have hSecAct_a := hSecActOf i_a isLeft_a hAct_a
      have hSecAct_b := hSecActOf i_b isLeft_b hAct_b
      rw [hPrimInter sec_a sec_b hSecAct_a hSecAct_b] at hq_mem_inter
      have hnot_rev : nextOf sec_b ≠ sec_a := by
        intro hrev
        exact hNo2Cycle hus3 sec_a sec_b (congrArg Fin.val hadj) (congrArg Fin.val hrev)
      have hInterSub : (({p₀, Q_at sec_a, Q_at (nextOf sec_a)} : Set (ℝ × ℝ)) ∩
          {p₀, Q_at sec_b, Q_at (nextOf sec_b)}) ⊆ {p₀, Q_at sec_b} := by
        rintro z ⟨hz1, hz2⟩
        rcases hz1 with hzp | hzb | hzc
        · exact Or.inl hzp
        · rw [hzb] at hz2
          rcases hz2 with hp | hbb | hbc
          · exact absurd hp (hQ_ne sec_a)
          · exact absurd (hQ_inj hbb) hsec_ne
          · exact absurd (hQ_inj hbc).symm hnot_rev
        · rw [hzc, hadj]; exact Or.inr rfl
      let SegSet : Set (ℝ × ℝ) := {w | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ w = (1 - t) • p₀ + t • Q_at sec_b}
      have hSegConv : Convex ℝ SegSet := by
        rintro w₁ ⟨t₁, ht₁0, ht₁1, rfl⟩ w₂ ⟨t₂, ht₂0, ht₂1, rfl⟩ u_w v_w hu hv huv
        refine ⟨u_w * t₁ + v_w * t₂, by positivity, by nlinarith, ?_⟩
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · linear_combination huv * p₀.1
        · linear_combination huv * p₀.2
      have hPairSubSeg : ({p₀, Q_at sec_b} : Set (ℝ × ℝ)) ⊆ SegSet := by
        rintro z (hzp | hzb)
        · rw [hzp]; exact ⟨0, by norm_num, by norm_num, by simp⟩
        · rw [hzb]; exact ⟨1, by norm_num, by norm_num, by simp⟩
      have hq_seg : q ∈ SegSet :=
        convexHull_min (Set.Subset.trans hInterSub hPairSubSeg) hSegConv hq_mem_inter
      rcases hq_seg with ⟨t, ht0, ht1, hq_t⟩
      by_cases ht_zero : t = 0
      · left
        have hqp0 : q = (1 : ℝ) • p₀ + (0 : ℝ) • E_a + (0 : ℝ) • c_a := by
          rw [hq_t, ht_zero]; simp
        obtain ⟨_, hEa0, hCa0⟩ := hCramer2D hdet_a hqp0 hsum_a (by norm_num)
        have hqp0_b : l0_b • p₀ + lE_b • E_b + lC_b • c_b =
            (1 : ℝ) • p₀ + (0 : ℝ) • E_b + (0 : ℝ) • c_b := by
          rw [← hq_eq]; change q = _; rw [hq_t, ht_zero]; simp
        obtain ⟨_, hEb0, hCb0⟩ := hCramer2D hdet_b hqp0_b hsum_b (by norm_num)
        exact ⟨hEa0, hCa0, hEb0, hCb0⟩
      · right
        have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
        have hDet_sa : det2D (Q_at sec_a - p₀) (Q_at (nextOf sec_a) - p₀) ≠ 0 :=
          ne_of_gt (hSecDet sec_a hSecAct_a)
        have hDet_sb : det2D (Q_at sec_b - p₀) (Q_at (nextOf sec_b) - p₀) ≠ 0 :=
          ne_of_gt (hSecDet sec_b hSecAct_b)
        have hisLa : isLeft_a = false := by
          cases hLa : isLeft_a
          · rfl
          · have h1 := hq_La hLa
            have h2 : q = (1 - t) • p₀ + (0 : ℝ) • Q_at sec_a + t • Q_at (nextOf sec_a) := by
              rw [hq_t, hadj]; simp
            obtain ⟨_, hc1, hc2⟩ := hCramer2D hDet_sa (h1.symm.trans h2)
              (by linarith) (by ring)
            linarith
        have hisLb : isLeft_b = true := by
          cases hLb : isLeft_b
          · have h1 : q = (l0_b + (1 / 3) * lC_b) • p₀ + ((1 / 3) * lC_b) • Q_at sec_b +
                (lE_b + (1 / 3) * lC_b) • Q_at (nextOf sec_b) := by
              dsimp [q]; rw [hq_eq]; exact hq_Rb hLb
            have h2 : q = (1 - t) • p₀ + t • Q_at sec_b + (0 : ℝ) • Q_at (nextOf sec_b) := by
              rw [hq_t]; simp
            obtain ⟨_, hc1, hc2⟩ := hCramer2D hDet_sb (h1.symm.trans h2)
              (by linarith) (by ring)
            linarith
          · rfl
        have hia_eq_secb : i_a = sec_b := by
          have hsec_a_eq : sec_a = prevOf i_a := by dsimp [sec_a]; rw [hisLa]; rfl
          rw [← hadj, hsec_a_eq]
          exact (hPrevNextFin i_a).symm
        have hib_eq_secb : i_b = sec_b := by
          dsimp [sec_b]; rw [hisLb]; rfl
        have hia_eq_ib : i_a = i_b := hia_eq_secb.trans hib_eq_secb.symm
        have h1_a := hq_Ra hisLa
        have h2_a : q = (1 - t) • p₀ + (0 : ℝ) • Q_at sec_a + t • Q_at (nextOf sec_a) := by
          rw [hq_t, hadj]; simp
        obtain ⟨_, hc1_a, hc2_a⟩ := hCramer2D hDet_sa (h1_a.symm.trans h2_a)
          (by linarith) (by ring)
        have hlC_a0 : lC_a = 0 := by linarith
        have hlE_at : lE_a = t := by linarith
        have h1_b : q = (l0_b + (1 / 3) * lC_b) • p₀ + (lE_b + (1 / 3) * lC_b) • Q_at sec_b +
            ((1 / 3) * lC_b) • Q_at (nextOf sec_b) := by
          dsimp [q]; rw [hq_eq]; exact hq_Lb hisLb
        have h2_b : q = (1 - t) • p₀ + t • Q_at sec_b + (0 : ℝ) • Q_at (nextOf sec_b) := by
          rw [hq_t]; simp
        obtain ⟨_, hc1_b, hc2_b⟩ := hCramer2D hDet_sb (h1_b.symm.trans h2_b)
          (by linarith) (by ring)
        have hlC_b0 : lC_b = 0 := by linarith
        have hlE_bt : lE_b = t := by linarith
        have hGuardR : isInt = true ∨ 0 < i_a.val := by
          rw [hisLa] at hAct_a; exact hAct_a
        have hGuardL : isInt = true ∨ i_a.val + 1 < k := by
          rw [hia_eq_ib]; rw [hisLb] at hAct_b; exact hAct_b
        exact ⟨hia_eq_ib, hisLa, hisLb, hGuardR, hGuardL, hlC_a0, hlC_b0, hlE_at.trans hlE_bt.symm⟩

    intro i₁ i₂ isLeft₁ isLeft₂ lam0_1 lamE_1 lamC_1 lam0_2 lamE_2 lamC_2
      prev₁ prev₂ sec₁ sec₂ E₁ E₂ c₁_pt c₂_pt
      hAct₁ hAct₂ hl0_1 hlE_1 hlC_1 hsum₁ hl0_2 hlE_2 hlC_2 hsum₂ hq_eq
    have hc₁_eq : c₁_pt = (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_at sec₁ +
        (1 / 3 : ℝ) • Q_at (nextOf sec₁) := rfl
    have hc₂_eq : c₂_pt = (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_at sec₂ +
        (1 / 3 : ℝ) • Q_at (nextOf sec₂) := rfl
    by_cases hSameHalf : i₁ = i₂ ∧ isLeft₁ = isLeft₂
    · 
      rcases hSameHalf with ⟨rfl, rfl⟩
      obtain ⟨hdet₁, _, _, _⟩ :=
        hHalfWallProps i₁ isLeft₁ lam0_1 lamE_1 lamC_1 hAct₁ hl0_1 hlE_1 hlC_1 hsum₁
      obtain ⟨h0_eq, hE_eq, hC_eq⟩ := hCramer2D hdet₁ hq_eq hsum₁ hsum₂
      exact Or.inl ⟨rfl, rfl, h0_eq, hE_eq, hC_eq⟩
    · by_cases hSameSec : sec₁ = sec₂
      · 
        obtain ⟨_, _, hq_L1, hq_R1⟩ :=
          hHalfWallProps i₁ isLeft₁ lam0_1 lamE_1 lamC_1 hAct₁ hl0_1 hlE_1 hlC_1 hsum₁
        obtain ⟨_, _, hq_L2, hq_R2⟩ :=
          hHalfWallProps i₂ isLeft₂ lam0_2 lamE_2 lamC_2 hAct₂ hl0_2 hlE_2 hlC_2 hsum₂
        have hSecAct₁ := hSecActOf i₁ isLeft₁ hAct₁
        have hDet₁ : det2D (Q_at sec₁ - p₀) (Q_at (nextOf sec₁) - p₀) ≠ 0 :=
          ne_of_gt (hSecDet sec₁ hSecAct₁)
        cases hL1 : isLeft₁ <;> cases hL2 : isLeft₂
        · 
          have hp_eq : prevOf i₁ = prevOf i₂ := by
            simpa [sec₁, sec₂, prev₁, prev₂, prevOf, hL1, hL2] using hSameSec
          have hi_eq : i₁ = i₂ := by
            calc i₁ = nextOf (prevOf i₁) := (hPrevNextFin i₁).symm
              _ = nextOf (prevOf i₂) := by rw [hp_eq]
              _ = i₂ := hPrevNextFin i₂
          exact False.elim (hSameHalf ⟨hi_eq, by rw [hL1, hL2]⟩)
        · 
          have hsec_eq' : prevOf i₁ = i₂ := by
            simpa [sec₁, sec₂, prev₁, prevOf, hL1, hL2] using hSameSec
          have hi1_prev : (i₁.val + k - 1) % k = i₂.val := congrArg Fin.val hsec_eq'
          have hi1_next : i₁.val = (i₂.val + 1) % k := by
            have hnext_eq := congrArg (fun a : Fin k => (nextOf a).val) hsec_eq'
            dsimp only [nextOf, prevOf] at hnext_eq
            rw [hPrevNext hus3 i₁] at hnext_eq
            exact hnext_eq
          have h1 := hq_R1 hL1
          have h2 := hq_L2 hL2
          have hcomb_eq : (lam0_1 + (1 / 3) * lamC_1) • p₀ + ((1 / 3) * lamC_1) • Q_at sec₁ +
              (lamE_1 + (1 / 3) * lamC_1) • Q_at (nextOf sec₁) =
              (lam0_2 + (1 / 3) * lamC_2) • p₀ + (lamE_2 + (1 / 3) * lamC_2) • Q_at sec₁ +
              ((1 / 3) * lamC_2) • Q_at (nextOf sec₁) := by
            calc _ = lam0_1 • p₀ + lamE_1 • E₁ + lamC_1 • c₁_pt := h1.symm
              _ = lam0_2 • p₀ + lamE_2 • E₂ + lamC_2 • c₂_pt := hq_eq
              _ = (lam0_2 + (1 / 3) * lamC_2) • p₀ + (lamE_2 + (1 / 3) * lamC_2) • Q_at sec₂ +
                  ((1 / 3) * lamC_2) • Q_at (nextOf sec₂) := h2
              _ = _ := by rw [hSameSec]
          obtain ⟨_, hc1, hc2⟩ := hCramer2D hDet₁ hcomb_eq (by linarith) (by linarith)
          have hGuard2 : isInt = true ∨ i₂.val + 1 < k := by rw [hL2] at hAct₂; exact hAct₂
          exact Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl, hi1_next, hi1_prev, hGuard2⟩,
            by linarith, by linarith, by linarith⟩))
        · 
          have hsec_eq' : i₁ = prevOf i₂ := by
            simpa [sec₁, sec₂, prev₂, prevOf, hL1, hL2] using hSameSec
          have hi2_prev : (i₂.val + k - 1) % k = i₁.val := (congrArg Fin.val hsec_eq').symm
          have hi2_next : i₂.val = (i₁.val + 1) % k := by
            have hnext_eq := congrArg (fun a : Fin k => (nextOf a).val) hsec_eq'
            dsimp only [nextOf, prevOf] at hnext_eq
            rw [hPrevNext hus3 i₂] at hnext_eq
            exact hnext_eq.symm
          have h1 := hq_L1 hL1
          have h2 := hq_R2 hL2
          have hcomb_eq : (lam0_1 + (1 / 3) * lamC_1) • p₀ + (lamE_1 + (1 / 3) * lamC_1) • Q_at sec₁ +
              ((1 / 3) * lamC_1) • Q_at (nextOf sec₁) =
              (lam0_2 + (1 / 3) * lamC_2) • p₀ + ((1 / 3) * lamC_2) • Q_at sec₁ +
              (lamE_2 + (1 / 3) * lamC_2) • Q_at (nextOf sec₁) := by
            calc _ = lam0_1 • p₀ + lamE_1 • E₁ + lamC_1 • c₁_pt := h1.symm
              _ = lam0_2 • p₀ + lamE_2 • E₂ + lamC_2 • c₂_pt := hq_eq
              _ = (lam0_2 + (1 / 3) * lamC_2) • p₀ + ((1 / 3) * lamC_2) • Q_at sec₂ +
                  (lamE_2 + (1 / 3) * lamC_2) • Q_at (nextOf sec₂) := h2
              _ = _ := by rw [hSameSec]
          obtain ⟨_, hc1, hc2⟩ := hCramer2D hDet₁ hcomb_eq (by linarith) (by linarith)
          have hGuard1 : isInt = true ∨ i₁.val + 1 < k := by rw [hL1] at hAct₁; exact hAct₁
          exact Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl, hi2_next, hi2_prev, hGuard1⟩,
            by linarith, by linarith, by linarith⟩))
        · 
          have hi_eq : i₁ = i₂ := by simpa [sec₁, sec₂, hL1, hL2] using hSameSec
          exact False.elim (hSameHalf ⟨hi_eq, by rw [hL1, hL2]⟩)
      · 
        by_cases hadj12 : nextOf sec₁ = sec₂
        · rcases hAdjRay i₁ i₂ isLeft₁ isLeft₂ lam0_1 lamE_1 lamC_1 lam0_2 lamE_2 lamC_2
              hAct₁ hAct₂ hl0_1 hlE_1 hlC_1 hsum₁ hl0_2 hlE_2 hlC_2 hsum₂ hSameSec hadj12 hq_eq with
            hApex | ⟨hi_eq, hL1, hL2, hgR, hgL, hC1, hC2, hE12⟩
          · exact Or.inr (Or.inl hApex)
          · exact Or.inr (Or.inr (Or.inr ⟨hi_eq, by rw [hL1, hL2]; decide, hgR, hgL, hC1, hC2, hE12⟩))
        · by_cases hadj21 : nextOf sec₂ = sec₁
          · rcases hAdjRay i₂ i₁ isLeft₂ isLeft₁ lam0_2 lamE_2 lamC_2 lam0_1 lamE_1 lamC_1
                hAct₂ hAct₁ hl0_2 hlE_2 hlC_2 hsum₂ hl0_1 hlE_1 hlC_1 hsum₁
                (Ne.symm hSameSec) hadj21 hq_eq.symm with
              ⟨hE2, hC2, hE1, hC1⟩ | ⟨hi_eq, hL2, hL1, hgR, hgL, hC2, hC1, hE21⟩
            · exact Or.inr (Or.inl ⟨hE1, hC1, hE2, hC2⟩)
            · subst hi_eq
              exact Or.inr (Or.inr (Or.inr ⟨rfl, by rw [hL1, hL2]; decide, hgR, hgL,
                hC1, hC2, hE21.symm⟩))
          · 
            obtain ⟨hdet₁, hq_in₁, _, _⟩ :=
              hHalfWallProps i₁ isLeft₁ lam0_1 lamE_1 lamC_1 hAct₁ hl0_1 hlE_1 hlC_1 hsum₁
            obtain ⟨hdet₂, hq_in₂, _, _⟩ :=
              hHalfWallProps i₂ isLeft₂ lam0_2 lamE_2 lamC_2 hAct₂ hl0_2 hlE_2 hlC_2 hsum₂
            let q := lam0_1 • p₀ + lamE_1 • E₁ + lamC_1 • c₁_pt
            have hq_mem_inter : q ∈ triHull2D (p₀, Q_at sec₁, Q_at (nextOf sec₁)) ∩
                triHull2D (p₀, Q_at sec₂, Q_at (nextOf sec₂)) := by
              refine ⟨hq_in₁, ?_⟩
              dsimp [q]; rw [hq_eq]; exact hq_in₂
            rw [hPrimInter sec₁ sec₂ (hSecActOf i₁ isLeft₁ hAct₁) (hSecActOf i₂ isLeft₂ hAct₂)]
              at hq_mem_inter
            have hInterSub : (({p₀, Q_at sec₁, Q_at (nextOf sec₁)} : Set (ℝ × ℝ)) ∩
                {p₀, Q_at sec₂, Q_at (nextOf sec₂)}) ⊆ {p₀} := by
              rintro z ⟨hz1, hz2⟩
              rcases hz1 with hzp | hzb | hzc
              · exact Set.mem_singleton_iff.mpr hzp
              · rw [hzb] at hz2
                rcases hz2 with hp | hbb | hbc
                · exact absurd hp (hQ_ne sec₁)
                · exact absurd (hQ_inj hbb) hSameSec
                · exact absurd (hQ_inj hbc).symm hadj21
              · rw [hzc] at hz2
                rcases hz2 with hp | hcb | hcc
                · exact absurd hp (hQ_ne (nextOf sec₁))
                · exact absurd (hQ_inj hcb) hadj12
                · exact absurd (hNextInj (hQ_inj hcc)) hSameSec
            have hq_p0 : q = p₀ := by
              have hmem := convexHull_mono hInterSub hq_mem_inter
              rwa [convexHull_singleton, Set.mem_singleton_iff] at hmem
            have hqp0_1 : lam0_1 • p₀ + lamE_1 • E₁ + lamC_1 • c₁_pt =
                (1 : ℝ) • p₀ + (0 : ℝ) • E₁ + (0 : ℝ) • c₁_pt := by
              change q = _; rw [hq_p0]; simp
            have hqp0_2 : lam0_2 • p₀ + lamE_2 • E₂ + lamC_2 • c₂_pt =
                (1 : ℝ) • p₀ + (0 : ℝ) • E₂ + (0 : ℝ) • c₂_pt := by
              rw [← hq_eq]; change q = _; rw [hq_p0]; simp
            obtain ⟨_, hE1, hC1⟩ := hCramer2D hdet₁ hqp0_1 hsum₁ (by norm_num)
            obtain ⟨_, hE2, hC2⟩ := hCramer2D hdet₂ hqp0_2 hsum₂ (by norm_num)
            exact Or.inr (Or.inl ⟨hE1, hC1, hE2, hC2⟩)

  
  
  
  let δ_of : Fin k → ℝ := fun i => Classical.choose (hSlant i)
  have hδ_spec : ∀ i : Fin k,
      let v := us[i.val]'i.isLt
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      |δ_of i| < 1 / 64 ∧
      (((p₀.1 + B.1) / 2, mBotZOf v) : ℝ × ℝ) = (1 / 2 - δ_of i) • p₀ + (1 / 2 + δ_of i) • B :=
    fun i => Classical.choose_spec (hSlant i)

  have hPairwise : ∀ rec₁ ∈ wallRecs, ∀ rec₂ ∈ wallRecs,
      ∀ x ∈ polyCellSet (tetCell rec₁.1) ∩ polyCellSet (tetCell rec₂.1),
      cut2cwTetAffEval rec₁.1 rec₁.2 x = cut2cwTetAffEval rec₂.1 rec₂.2 x := by
    intro rec₁ hrec₁ rec₂ hrec₂ x ⟨hx₁, hx₂⟩
    obtain ⟨i₁, isLeft₁, hAct₁, hRim2_1, hb_last_1, hShape₁⟩ := hMemCases rec₁ hrec₁
    obtain ⟨i₂, isLeft₂, hAct₂, hRim2_2, hb_last_2, hShape₂⟩ := hMemCases rec₂ hrec₂
    obtain ⟨hDet₁, hCramer₁⟩ := hWallTetCramer rec₁ hrec₁
    obtain ⟨hDet₂, hCramer₂⟩ := hWallTetCramer rec₂ hrec₂
    obtain ⟨lam0_1, lamE_1, lamC_1, hl0_1, hlE_1, hlC_1, hsum₁, hproj₁, hx1_0,
      hE0_imp₁, hEvalLe₁, hEvalGt₁⟩ :=
      hMasterEval _ _ _ (δ_of i₁) _ _ _ _ rec₁ x hRim2_1
        (hδ_spec i₁).1 (hδ_spec i₁).2 hDet₁ (hCramer₁ x) hx₁ hShape₁
    obtain ⟨lam0_2, lamE_2, lamC_2, hl0_2, hlE_2, hlC_2, hsum₂, hproj₂, _,
      hE0_imp₂, hEvalLe₂, hEvalGt₂⟩ :=
      hMasterEval _ _ _ (δ_of i₂) _ _ _ _ rec₂ x hRim2_2
        (hδ_spec i₂).1 (hδ_spec i₂).2 hDet₂ (hCramer₂ x) hx₂ hShape₂
    have hproj_eq := hproj₁.symm.trans hproj₂
    rcases hSeamTrichotomy i₁ i₂ isLeft₁ isLeft₂ lam0_1 lamE_1 lamC_1 lam0_2 lamE_2 lamC_2
        hAct₁ hAct₂ hl0_1 hlE_1 hlC_1 hsum₁ hl0_2 hlE_2 hlC_2 hsum₂ hproj_eq with
      ⟨rfl, rfl, _, rfl, rfl⟩ |
      ⟨hE1, hC1, hE2, hC2⟩ |
      ⟨hMedDir, hE1, hE2, hC12⟩ |
      ⟨rfl, hisL_ne, hgR, hgL, hC1, hC2, hE12⟩
    · 
      rcases le_or_gt (x 1) lamC_1 with hle | hgt
      · rw [hEvalLe₁ hle, hEvalLe₂ hle]
      · rw [hEvalGt₁ hgt, hEvalGt₂ hgt]
    · 
      have hx1_le1 : x 1 ≤ lamC_1 := hE0_imp₁ hE1
      have hx1_zero : x 1 = 0 := le_antisymm (by linarith) hx1_0
      have hx1_le2 : x 1 ≤ lamC_2 := by linarith
      rw [hEvalLe₁ hx1_le1, hEvalLe₂ hx1_le2, hE1, hC1, hE2, hC2, hx1_zero]
      simp
    · 
      clear hShape₁ hShape₂ hMasterEval hMemCases hSeamTrichotomy hWallTetCramer hPrimInter
        hSecDet hRimProps hWallRecs_def
      have hx1_le1 : x 1 ≤ lamC_1 := hE0_imp₁ hE1
      have hx1_le2 : x 1 ≤ lamC_2 := hE0_imp₂ hE2
      rw [hEvalLe₁ hx1_le1, hEvalLe₂ hx1_le2, hb_last_1, hb_last_2, hE1, hE2, ← hC12]
      clear hEvalLe₁ hEvalGt₁ hEvalLe₂ hEvalGt₂ hb_last_1 hb_last_2
      dsimp only [k] at *
      rcases hMedDir with ⟨hL1, hL2, hi2_val, hi2_prev, hGuard1⟩ |
          ⟨hL1, hL2, hi1_val, hi1_prev, hGuard2⟩
      · subst hL1 hL2
        simp only [↓reduceIte, Bool.false_eq_true]
        have hv2_eq : us[i₂.val]'i₂.isLt =
            us[(i₁.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) :=
          hListGetEq us _ _ _ _ hi2_val
        have hy2_eq : us[(i₂.val + us.length - 1) % us.length]'
            (Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) =
            us[i₁.val]'i₁.isLt :=
          hListGetEq us _ _ _ _ hi2_prev
        have hset_eq : ({v_u, vMap (us[i₁.val]'i₁.isLt),
            vMap (us[(i₁.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)))} :
              Finset (Fin n)) =
            {v_u, vMap (us[i₂.val]'i₂.isLt),
             vMap (us[(i₂.val + us.length - 1) % us.length]'
               (Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)))} := by
          rw [hv2_eq, hy2_eq]
          exact hFinsetSwap _ _ _
        have hcorner := hCornerEq i₁ hGuard1
        have hrim2_eq : (if isInt = false ∧ i₂.val = us.length - 1 then
            cut2cBdryEdgeRimSimps v_u (vMap (us[i₂.val]'i₂.isLt))
              (tChainBdry (us[i₂.val]'i₂.isLt)) (wChainBdry (us[i₂.val]'i₂.isLt))
          else
            ((cut2cIntEdgeRimSimps v_u (vMap (us[i₂.val]'i₂.isLt))
              (tChainInt (us[i₂.val]'i₂.isLt)) (wChainInt (us[i₂.val]'i₂.isLt))).take
                ((wChainInt (us[i₂.val]'i₂.isLt)).length + 1)).reverse) =
          (if isInt = false ∧ (i₁.val + 1) % us.length = us.length - 1 then
            cut2cBdryEdgeRimSimps v_u
              (vMap (us[(i₁.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt))))
              (tChainBdry (us[(i₁.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt))))
              (wChainBdry (us[(i₁.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt))))
          else
            ((cut2cIntEdgeRimSimps v_u
              (vMap (us[(i₁.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt))))
              (tChainInt (us[(i₁.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt))))
              (wChainInt (us[(i₁.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt))))).take
                ((wChainInt (us[(i₁.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)))).length + 1)).reverse) := by
          rw [hv2_eq, hi2_val]
        have hlast_eq : (if isInt = false ∧ i₁.val = 0 then
            cut2cBdryEdgeRimSimps v_u (vMap (us[i₁.val]'i₁.isLt))
              (tChainBdry (us[i₁.val]'i₁.isLt)) (wChainBdry (us[i₁.val]'i₁.isLt))
          else
            (cut2cIntEdgeRimSimps v_u (vMap (us[i₁.val]'i₁.isLt))
              (tChainInt (us[i₁.val]'i₁.isLt)) (wChainInt (us[i₁.val]'i₁.isLt))).drop
                (wChainInt (us[i₁.val]'i₁.isLt)).length).getLastD
            {v_u, vMap (us[i₁.val]'i₁.isLt),
             vMap (us[(i₁.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)))} =
          (if isInt = false ∧ i₂.val = us.length - 1 then
            cut2cBdryEdgeRimSimps v_u (vMap (us[i₂.val]'i₂.isLt))
              (tChainBdry (us[i₂.val]'i₂.isLt)) (wChainBdry (us[i₂.val]'i₂.isLt))
          else
            ((cut2cIntEdgeRimSimps v_u (vMap (us[i₂.val]'i₂.isLt))
              (tChainInt (us[i₂.val]'i₂.isLt)) (wChainInt (us[i₂.val]'i₂.isLt))).take
                ((wChainInt (us[i₂.val]'i₂.isLt)).length + 1)).reverse).getLastD
            {v_u, vMap (us[i₂.val]'i₂.isLt),
             vMap (us[(i₂.val + us.length - 1) % us.length]'
               (Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)))} := by
          rw [hrim2_eq, hv2_eq, hy2_eq]
          exact hcorner
        rw [hlast_eq, hset_eq, mul_zero, zero_smul, zero_smul]
      · subst hL1 hL2
        simp only [↓reduceIte, Bool.false_eq_true]
        have hv1_eq : us[i₁.val]'i₁.isLt =
            us[(i₂.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) :=
          hListGetEq us _ _ _ _ hi1_val
        have hy1_eq : us[(i₁.val + us.length - 1) % us.length]'
            (Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) =
            us[i₂.val]'i₂.isLt :=
          hListGetEq us _ _ _ _ hi1_prev
        have hset_eq : ({v_u, vMap (us[i₁.val]'i₁.isLt),
            vMap (us[(i₁.val + us.length - 1) % us.length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)))} :
              Finset (Fin n)) =
            {v_u, vMap (us[i₂.val]'i₂.isLt),
             vMap (us[(i₂.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)))} := by
          rw [hv1_eq, hy1_eq]
          exact hFinsetSwap _ _ _
        have hcorner := hCornerEq i₂ hGuard2
        have hrim1_eq : (if isInt = false ∧ i₁.val = us.length - 1 then
            cut2cBdryEdgeRimSimps v_u (vMap (us[i₁.val]'i₁.isLt))
              (tChainBdry (us[i₁.val]'i₁.isLt)) (wChainBdry (us[i₁.val]'i₁.isLt))
          else
            ((cut2cIntEdgeRimSimps v_u (vMap (us[i₁.val]'i₁.isLt))
              (tChainInt (us[i₁.val]'i₁.isLt)) (wChainInt (us[i₁.val]'i₁.isLt))).take
                ((wChainInt (us[i₁.val]'i₁.isLt)).length + 1)).reverse) =
          (if isInt = false ∧ (i₂.val + 1) % us.length = us.length - 1 then
            cut2cBdryEdgeRimSimps v_u
              (vMap (us[(i₂.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt))))
              (tChainBdry (us[(i₂.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt))))
              (wChainBdry (us[(i₂.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt))))
          else
            ((cut2cIntEdgeRimSimps v_u
              (vMap (us[(i₂.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt))))
              (tChainInt (us[(i₂.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt))))
              (wChainInt (us[(i₂.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt))))).take
                ((wChainInt (us[(i₂.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)))).length + 1)).reverse) := by
          rw [hv1_eq, hi1_val]
        have hlast_eq : (if isInt = false ∧ i₁.val = us.length - 1 then
            cut2cBdryEdgeRimSimps v_u (vMap (us[i₁.val]'i₁.isLt))
              (tChainBdry (us[i₁.val]'i₁.isLt)) (wChainBdry (us[i₁.val]'i₁.isLt))
          else
            ((cut2cIntEdgeRimSimps v_u (vMap (us[i₁.val]'i₁.isLt))
              (tChainInt (us[i₁.val]'i₁.isLt)) (wChainInt (us[i₁.val]'i₁.isLt))).take
                ((wChainInt (us[i₁.val]'i₁.isLt)).length + 1)).reverse).getLastD
            {v_u, vMap (us[i₁.val]'i₁.isLt),
             vMap (us[(i₁.val + us.length - 1) % us.length]'
               (Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)))} =
          (if isInt = false ∧ i₂.val = 0 then
            cut2cBdryEdgeRimSimps v_u (vMap (us[i₂.val]'i₂.isLt))
              (tChainBdry (us[i₂.val]'i₂.isLt)) (wChainBdry (us[i₂.val]'i₂.isLt))
          else
            (cut2cIntEdgeRimSimps v_u (vMap (us[i₂.val]'i₂.isLt))
              (tChainInt (us[i₂.val]'i₂.isLt)) (wChainInt (us[i₂.val]'i₂.isLt))).drop
                (wChainInt (us[i₂.val]'i₂.isLt)).length).getLastD
            {v_u, vMap (us[i₂.val]'i₂.isLt),
             vMap (us[(i₂.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)))} := by
          rw [hrim1_eq, hv1_eq, hy1_eq]
          exact hcorner.symm
        rw [hlast_eq, hset_eq, mul_zero, zero_smul, zero_smul]
    · 
      clear hShape₁ hShape₂ hMasterEval hMemCases hSeamTrichotomy hWallTetCramer hPrimInter
        hSecDet hCornerEq hWallRecs_def
      rcases le_or_gt (x 1) 0 with hx1_le0 | hx1_pos
      · have hx1_zero : x 1 = 0 := le_antisymm hx1_le0 hx1_0
        have hle1 : x 1 ≤ lamC_1 := by linarith
        have hle2 : x 1 ≤ lamC_2 := by linarith
        rw [hEvalLe₁ hle1, hEvalLe₂ hle2, hC1, hC2, hx1_zero, hE12]
        simp
      · have hgt1 : lamC_1 < x 1 := by linarith
        have hgt2 : lamC_2 < x 1 := by linarith
        rw [hEvalGt₁ hgt1, hEvalGt₂ hgt2, hC1, hC2, zero_div, hInterpZero _ hRim2_1,
          hInterpZero _ hRim2_2, List.getElem_map, List.getElem_map, hE12]
        clear hEvalLe₁ hEvalGt₁ hEvalLe₂ hEvalGt₂ hb_last_1 hb_last_2
        dsimp only [k] at *
        have hRim0_RL := (hRimProps i₁).2.2 hgR hgL
        let rimL_i := if isInt = false ∧ i₁.val = 0 then
            cut2cBdryEdgeRimSimps v_u (vMap (us[i₁.val]'i₁.isLt))
              (tChainBdry (us[i₁.val]'i₁.isLt)) (wChainBdry (us[i₁.val]'i₁.isLt))
          else
            (cut2cIntEdgeRimSimps v_u (vMap (us[i₁.val]'i₁.isLt))
              (tChainInt (us[i₁.val]'i₁.isLt)) (wChainInt (us[i₁.val]'i₁.isLt))).drop
                (wChainInt (us[i₁.val]'i₁.isLt)).length
        let rimR_i := if isInt = false ∧ i₁.val = us.length - 1 then
            cut2cBdryEdgeRimSimps v_u (vMap (us[i₁.val]'i₁.isLt))
              (tChainBdry (us[i₁.val]'i₁.isLt)) (wChainBdry (us[i₁.val]'i₁.isLt))
          else
            ((cut2cIntEdgeRimSimps v_u (vMap (us[i₁.val]'i₁.isLt))
              (tChainInt (us[i₁.val]'i₁.isLt)) (wChainInt (us[i₁.val]'i₁.isLt))).take
                ((wChainInt (us[i₁.val]'i₁.isLt)).length + 1)).reverse
        have hRim0_eq : ∀ (b₁ b₂ : Bool) (hb : b₁ ≠ b₂)
            (h1 : 0 < (if b₁ = true then rimL_i else rimR_i).length)
            (h2 : 0 < (if b₂ = true then rimL_i else rimR_i).length),
            (if b₁ = true then rimL_i else rimR_i)[0]'h1 =
              (if b₂ = true then rimL_i else rimR_i)[0]'h2 := by
          intro b₁ b₂ hb h1 h2
          cases b₁ <;> cases b₂
          · exact False.elim (hb rfl)
          · exact hRim0_RL h1 h2
          · exact (hRim0_RL h2 h1).symm
          · exact False.elim (hb rfl)
        rw [hRim0_eq isLeft₁ isLeft₂ hisL_ne _ _]

  have hEvalList : ∀ (L : List (Cut2CWTetRec n)),
      (∀ r ∈ L, r ∈ wallRecs) →
      ∀ rec ∈ L, ∀ x ∈ polyCellSet (tetCell rec.1),
      cut2cwWallEvalAux v_u x L = cut2cwTetAffEval rec.1 rec.2 x := by
    intro L
    induction L with
    | nil =>
      intro _ rec hrec
      cases hrec
    | cons r₀ tail ih =>
      cases tail with
      | nil =>
        intro _ rec hrec x _
        rcases List.mem_singleton.mp hrec with rfl
        rfl
      | cons r₁ rs' =>
        intro hSub rec hrec x hx
        change (letI := Classical.propDecidable;
          if x ∈ polyCellSet (tetCell r₀.1) then cut2cwTetAffEval r₀.1 r₀.2 x
          else cut2cwWallEvalAux v_u x (r₁ :: rs')) = cut2cwTetAffEval rec.1 rec.2 x
        split_ifs with hxr₀
        · exact hPairwise r₀ (hSub r₀ (List.mem_cons_self ..))
            rec (hSub rec hrec) x ⟨hxr₀, hx⟩
        · rcases List.mem_cons.mp hrec with rfl | hrec_tail
          · exact False.elim (hxr₀ hx)
          · exact ih (fun r hr => hSub r (List.mem_cons_of_mem r₀ hr)) rec hrec_tail x hx

  exact ⟨hPairwise, hEvalList wallRecs (fun _ h => h)⟩


theorem cut2cw_lid_wall_cone_seam_agree {n N₂ : ℕ} (h' : Fin n → ℝ) (c₁ δ : ℝ)
    (C'₂ : Finset (Fin n)) (v_u : Fin n) (p₀ : ℝ × ℝ) (vMap : Fin N₂ → Fin n)
    (us : List (Fin N₂)) (Q_u : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ)
    (tChainInt : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
    (wChainInt : Fin N₂ → List (Fin n))
    (tChainBdry : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
    (wChainBdry : Fin N₂ → List (Fin n))
    (isInt : Bool) (Ψ_lid : ℝ × ℝ → (Fin n → ℝ)) :
    let D_lid := cut2cwLidSetP0 p₀ us Q_u mBotZOf isInt
    let wallRecs := cut2cwWallRecords h' c₁ δ C'₂ v_u p₀ vMap us Q_u mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry isInt
    3 ≤ us.length →
    ∀ (hlen : Q_u.length = us.length),
    (∀ q ∈ Q_u, q ≠ p₀) →
    Q_u.Nodup →
    (∀ i : Fin us.length,
      let v := us[i.val]'i.isLt
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      ∃ δ_B : ℝ, |δ_B| < 1 / 64 ∧
        (((p₀.1 + B.1) / 2, mBotZOf v) : ℝ × ℝ) = (1 / 2 - δ_B) • p₀ + (1 / 2 + δ_B) • B) →
    (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      let C := Q_u[(i.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
      0 < det2D (B - p₀) (C - p₀)) →
    (∀ i₁ i₂ : Fin us.length,
      (isInt = true ∨ i₁.val + 1 < us.length) →
      (isInt = true ∨ i₂.val + 1 < us.length) →
      let B₁ := Q_u[i₁.val]'(Nat.lt_of_lt_of_eq i₁.isLt hlen.symm)
      let C₁ := Q_u[(i₁.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) hlen.symm)
      let B₂ := Q_u[i₂.val]'(Nat.lt_of_lt_of_eq i₂.isLt hlen.symm)
      let C₂ := Q_u[(i₂.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) hlen.symm)
      triHull2D (p₀, B₁, C₁) ∩ triHull2D (p₀, B₂, C₂) =
        convexHull ℝ (({p₀, B₁, C₁} : Set (ℝ × ℝ)) ∩ {p₀, B₂, C₂})) →
    (∀ rec ∈ wallRecs,
      0 < tetDet rec.1 ∧
      ∀ x : R3,
        (x ∈ polyCellSet (tetCell rec.1) ↔ ∀ j : Fin 4, 0 ≤ cut2cwTetBary rec.1 x j) ∧
        x = cut2cwTetBary rec.1 x 0 • rec.1.1 + cut2cwTetBary rec.1 x 1 • rec.1.2.1 +
            cut2cwTetBary rec.1 x 2 • rec.1.2.2.1 + cut2cwTetBary rec.1 x 3 • rec.1.2.2.2) →
    (∀ i : Fin us.length,
      let prev := (i.val + us.length - 1) % us.length
      let next := (i.val + 1) % us.length
      let v := us[i.val]'i.isLt
      let A := Q_u.getD prev p₀
      let B := Q_u.getD i.val p₀
      let C := Q_u.getD next p₀
      let m₁_2d : ℝ × ℝ := (((p₀.1 + B.1) / 2), mBotZOf v)
      let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let rim_R := if isInt = false ∧ i.val = us.length - 1 then
          cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
        else
          ((cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).take
            ((wChainInt v).length + 1)).reverse
      let rim_L := if isInt = false ∧ i.val = 0 then
          cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
        else
          (cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).drop
            (wChainInt v).length
      ((isInt = true ∨ 0 < i.val) →
        2 ≤ rim_R.length ∧
        ∀ (r : Fin (rim_R.length - 1)) (γ : ℝ), γ ∈ Set.Icc (0 : ℝ) 1 →
          let S := rim_R.length - 1
          let s₀ : ℝ := (r.val : ℝ) / (S : ℝ)
          let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S : ℝ)
          Ψ_lid ((1 - γ) • ((1 - s₀) • m₁_2d + s₀ • c_R) + γ • ((1 - s₁) • m₁_2d + s₁ • c_R)) =
            (1 - γ) • cut2cFlagPt n h' c₁ δ C'₂ (rim_R[r.val]'(by have := r.isLt; omega)) +
            γ • cut2cFlagPt n h' c₁ δ C'₂ (rim_R[r.val + 1]'(by have := r.isLt; omega))) ∧
      ((isInt = true ∨ i.val + 1 < us.length) →
        2 ≤ rim_L.length ∧
        ∀ (r : Fin (rim_L.length - 1)) (γ : ℝ), γ ∈ Set.Icc (0 : ℝ) 1 →
          let S := rim_L.length - 1
          let s₀ : ℝ := (r.val : ℝ) / (S : ℝ)
          let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S : ℝ)
          Ψ_lid ((1 - γ) • ((1 - s₀) • m₁_2d + s₀ • c_L) + γ • ((1 - s₁) • m₁_2d + s₁ • c_L)) =
            (1 - γ) • cut2cFlagPt n h' c₁ δ C'₂ (rim_L[r.val]'(by have := r.isLt; omega)) +
            γ • cut2cFlagPt n h' c₁ δ C'₂ (rim_L[r.val + 1]'(by have := r.isLt; omega)))) →
    ∀ rec ∈ wallRecs,
      ∀ x ∈ cut2cwLidConeSet p₀ D_lid ∩ polyCellSet (tetCell rec.1),
      cut2cwLidEval v_u p₀ Ψ_lid x = cut2cwTetAffEval rec.1 rec.2 x :=
by
  intro D_lid wallRecs hus3 hlen hQ_ne_p0 hQ_nodup hSlant hSecDet hPrimInter hWallTetCramer hRimSegs
  classical
  have hDlid_def : D_lid = cut2cwLidSetP0 p₀ us Q_u mBotZOf isInt := rfl
  have hWallRecs_def : wallRecs = cut2cwWallRecords h' c₁ δ C'₂ v_u p₀ vMap us Q_u mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry isInt := rfl
  clear_value wallRecs D_lid

  
  have hCol1 : ∀ (τ : ℝ) (q : ℝ × ℝ), (cut2cMkColPt τ q) 1 = τ := by
    intro τ q
    simp [cut2cMkColPt, BraidClosure.mkR3]
  have hColProj : ∀ (τ : ℝ) (q : ℝ × ℝ), cut2cProj02 (cut2cMkColPt τ q) = q := by
    intro τ q
    ext <;> simp [cut2cProj02, cut2cMkColPt, BraidClosure.mkR3]
  have hProjAdd : ∀ x y : R3, cut2cProj02 (x + y) = cut2cProj02 x + cut2cProj02 y := by
    intro x y
    ext <;> simp [cut2cProj02]
  have hProjSmul : ∀ (c : ℝ) (x : R3), cut2cProj02 (c • x) = c • cut2cProj02 x := by
    intro c x
    ext <;> simp [cut2cProj02]
  have hBarySum : ∀ (T : Tet3) (x : R3), 0 < tetDet T →
      cut2cwTetBary T x 0 + cut2cwTetBary T x 1 +
        cut2cwTetBary T x 2 + cut2cwTetBary T x 3 = 1 := by
    intro T x hDet
    have hPoly : tetDet (x, T.2.1, T.2.2.1, T.2.2.2) +
        tetDet (T.1, x, T.2.2.1, T.2.2.2) +
        tetDet (T.1, T.2.1, x, T.2.2.2) +
        tetDet (T.1, T.2.1, T.2.2.1, x) = tetDet T := by
      unfold tetDet det3Vec
      simp only [PiLp.sub_apply]
      ring
    have hNe : tetDet T ≠ 0 := ne_of_gt hDet
    change tetDet (x, T.2.1, T.2.2.1, T.2.2.2) / tetDet T +
        tetDet (T.1, x, T.2.2.1, T.2.2.2) / tetDet T +
        tetDet (T.1, T.2.1, x, T.2.2.2) / tetDet T +
        tetDet (T.1, T.2.1, T.2.2.1, x) / tetDet T = 1
    field_simp [hNe]
    exact hPoly
  have hAffEvalExpand : ∀ (T : Tet3) (W : Fin 4 → (Fin n → ℝ)) (x : R3),
      cut2cwTetAffEval T W x =
        cut2cwTetBary T x 0 • W 0 + cut2cwTetBary T x 1 • W 1 +
        cut2cwTetBary T x 2 • W 2 + cut2cwTetBary T x 3 • W 3 := by
    intro T W x
    unfold cut2cwTetAffEval
    rw [Fin.sum_univ_four]
  have hCramer2D : ∀ {P E C : ℝ × ℝ} (hDet : det2D (E - P) (C - P) ≠ 0)
      {a0 a1 a2 b0 b1 b2 : ℝ}
      (hEq : a0 • P + a1 • E + a2 • C = b0 • P + b1 • E + b2 • C)
      (ha : a0 + a1 + a2 = 1) (hb : b0 + b1 + b2 = 1),
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
    intro P E C hDet a0 a1 a2 b0 b1 b2 hEq ha hb
    have hEq1 : a0 * P.1 + a1 * E.1 + a2 * C.1 = b0 * P.1 + b1 * E.1 + b2 * C.1 := by
      simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hEq
    have hEq2 : a0 * P.2 + a1 * E.2 + a2 * C.2 = b0 * P.2 + b1 * E.2 + b2 * C.2 := by
      simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hEq
    have hDet1 : (a1 - b1) * det2D (E - P) (C - P) = 0 := by
      unfold det2D
      simp only [Prod.fst_sub, Prod.snd_sub]
      linear_combination (C.2 - P.2) * hEq1 - (C.1 - P.1) * hEq2 -
        ((C.2 - P.2) * P.1 - (C.1 - P.1) * P.2) * ha +
        ((C.2 - P.2) * P.1 - (C.1 - P.1) * P.2) * hb
    have hDet2 : (a2 - b2) * det2D (E - P) (C - P) = 0 := by
      unfold det2D
      simp only [Prod.fst_sub, Prod.snd_sub]
      linear_combination -(E.2 - P.2) * hEq1 + (E.1 - P.1) * hEq2 +
        ((E.2 - P.2) * P.1 - (E.1 - P.1) * P.2) * ha -
        ((E.2 - P.2) * P.1 - (E.1 - P.1) * P.2) * hb
    have ha1 : a1 = b1 := sub_eq_zero.mp ((mul_eq_zero.mp hDet1).resolve_right hDet)
    have ha2 : a2 = b2 := sub_eq_zero.mp ((mul_eq_zero.mp hDet2).resolve_right hDet)
    exact ⟨by linarith, ha1, ha2⟩
  have hTriHull2D : ∀ {A B C q : ℝ × ℝ},
      q ∈ triHull2D (A, B, C) ↔
        ∃ a0 a1 a2 : ℝ, 0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ a0 + a1 + a2 = 1 ∧
          q = a0 • A + a1 • B + a2 • C := by
    intro A B C q
    constructor
    · intro hq
      let H : Set (ℝ × ℝ) := {p | ∃ a0 a1 a2 : ℝ,
        0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ a0 + a1 + a2 = 1 ∧ p = a0 • A + a1 • B + a2 • C}
      have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ H := by
        rintro p (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ H := by
        rintro x ⟨a0, a1, a2, ha0, ha1, ha2, ha, rfl⟩
          y ⟨b0, b1, b2, hb0, hb1, hb2, hb, rfl⟩ u v hu hv huv
        refine ⟨u * a0 + v * b0, u * a1 + v * b1, u * a2 + v * b2,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext <;> simp <;> ring
      exact convexHull_min hSub hConv hq
    · rintro ⟨a0, a1, a2, ha0, ha1, ha2, hsum, rfl⟩
      unfold triHull2D
      let S : Set (ℝ × ℝ) := {A, B, C}
      have hA : A ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have hB : B ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have hC : C ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have hConvS : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
      by_cases h12 : a1 + a2 = 0
      · have ha1_0 : a1 = 0 := by linarith
        have ha2_0 : a2 = 0 := by linarith
        have ha0_1 : a0 = 1 := by linarith
        simpa [S, ha0_1, ha1_0, ha2_0] using hA
      · have h12_pos : 0 < a1 + a2 := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let w : ℝ × ℝ := (a1 / (a1 + a2)) • B + (a2 / (a1 + a2)) • C
        have hw : w ∈ convexHull ℝ S := hConvS hB hC
          (div_nonneg ha1 (le_of_lt h12_pos)) (div_nonneg ha2 (le_of_lt h12_pos))
          (by field_simp [h12])
        have hw2 : a0 • A + (a1 + a2) • w ∈ convexHull ℝ S :=
          hConvS hA hw ha0 (le_of_lt h12_pos) (by linarith)
        have hEqW : a0 • A + a1 • B + a2 • C = a0 • A + (a1 + a2) • w := by
          ext <;> simp [w] <;> field_simp [h12] <;> ring
        simpa only [S, hEqW] using hw2
  have hPairHull2D : ∀ {A B q : ℝ × ℝ},
      q ∈ convexHull ℝ ({A, B} : Set (ℝ × ℝ)) →
        ∃ t ∈ Set.Icc (0 : ℝ) 1, q = (1 - t) • A + t • B := by
    intro A B q hq
    let H : Set (ℝ × ℝ) := {p | ∃ t ∈ Set.Icc (0 : ℝ) 1, p = (1 - t) • A + t • B}
    have hSub : ({A, B} : Set (ℝ × ℝ)) ⊆ H := by
      rintro p (rfl | rfl)
      · exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
      · exact ⟨1, ⟨by norm_num, by norm_num⟩, by simp⟩
    have hConv : Convex ℝ H := by
      rintro x ⟨t1, ⟨ht10, ht11⟩, rfl⟩ y ⟨t2, ⟨ht20, ht21⟩, rfl⟩ u v hu hv huv
      refine ⟨u * t1 + v * t2, ⟨by positivity, by nlinarith⟩, ?_⟩
      ext
      · simp; linear_combination A.1 * huv
      · simp; linear_combination A.2 * huv
    exact convexHull_min hSub hConv hq

  
  have hk_pos : 0 < us.length := by omega
  let Q_at : Fin us.length → ℝ × ℝ := fun s =>
    Q_u[s.val]'(Nat.lt_of_lt_of_eq s.isLt hlen.symm)
  let nextIdx : Fin us.length → Fin us.length := fun s =>
    ⟨(s.val + 1) % us.length, Nat.mod_lt _ hk_pos⟩
  let prevIdx : Fin us.length → Fin us.length := fun s =>
    ⟨(s.val + us.length - 1) % us.length, Nat.mod_lt _ hk_pos⟩
  let secCentroid : Fin us.length → ℝ × ℝ := fun s =>
    (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_at s + (1 / 3 : ℝ) • Q_at (nextIdx s)
  let m1Of : Fin us.length → ℝ × ℝ := fun s =>
    (((p₀.1 + (Q_at s).1) / 2), mBotZOf (us[s.val]'s.isLt))

  have hQuGetD : ∀ s : Fin us.length, Q_u.getD s.val p₀ = Q_at s := by
    intro s
    exact List.getD_eq_getElem Q_u p₀ (Nat.lt_of_lt_of_eq s.isLt hlen.symm)
  have hQatInj : Function.Injective Q_at := by
    intro s1 s2 hEq
    have hInj := List.nodup_iff_injective_getElem.mp hQ_nodup
    have hFinEq : (⟨s1.val, Nat.lt_of_lt_of_eq s1.isLt hlen.symm⟩ : Fin Q_u.length) =
        ⟨s2.val, Nat.lt_of_lt_of_eq s2.isLt hlen.symm⟩ := hInj hEq
    exact Fin.ext (Fin.mk.inj hFinEq)
  have hQat_ne_p0 : ∀ s : Fin us.length, Q_at s ≠ p₀ := by
    intro s
    exact hQ_ne_p0 (Q_at s) (List.getElem_mem _)
  have hListGetElemEq : ∀ {α : Type} {L₁ L₂ : List α} (h : L₁ = L₂) (m : ℕ)
      (hm₁ : m < L₁.length) (hm₂ : m < L₂.length), L₁[m]'hm₁ = L₂[m]'hm₂ := by
    intro α L₁ L₂ h m hm₁ hm₂
    subst h
    rfl
  have hGetLastDEq : ∀ {α : Type} (L : List α) {d : α} (hpos : 0 < L.length),
      L.getLastD d = L[L.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) := by
    intro α L d hpos
    have hne : L ≠ [] := List.ne_nil_of_length_pos hpos
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
      List.getLast_eq_getElem]

  have hNextModVal : ∀ a : ℕ, a < us.length →
      (a + 1) % us.length = if a + 1 < us.length then a + 1 else 0 := by
    intro a ha
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : a + 1 = us.length := by omega
      rw [heq, Nat.mod_self]
  have hNextIdxInj : Function.Injective nextIdx := by
    intro a b hEq
    have hVal : (a.val + 1) % us.length = (b.val + 1) % us.length := Fin.mk.inj hEq
    rw [hNextModVal a.val a.isLt, hNextModVal b.val b.isLt] at hVal
    ext
    have ha := a.isLt
    have hb := b.isLt
    split_ifs at hVal <;> omega
  have hPrevVal : ∀ a : ℕ, a < us.length →
      (a + us.length - 1) % us.length = if a = 0 then us.length - 1 else a - 1 := by
    intro a ha
    split_ifs with ha0
    · subst ha0
      simp only [Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    · have hRewrite : a + us.length - 1 = (a - 1) + us.length := by omega
      rw [hRewrite, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hPrevSucc : ∀ i : Fin us.length, nextIdx (prevIdx i) = i := by
    intro i
    ext
    change ((prevIdx i).val + 1) % us.length = i.val
    have hp : (prevIdx i).val = if i.val = 0 then us.length - 1 else i.val - 1 :=
      hPrevVal i.val i.isLt
    rw [hp]
    have hi := i.isLt
    split_ifs with hi0
    · have h1 : us.length - 1 + 1 = us.length := by omega
      rw [h1, Nat.mod_self, hi0]
    · have h1 : i.val - 1 + 1 = i.val := by omega
      rw [h1, Nat.mod_eq_of_lt hi]
  have hPrevNext : ∀ i : Fin us.length, prevIdx (nextIdx i) = i := by
    intro i
    exact hNextIdxInj ((hPrevSucc (nextIdx i)).trans rfl)
  have hPrevValid : ∀ i : Fin us.length,
      (isInt = true ∨ 0 < i.val) → (isInt = true ∨ (prevIdx i).val + 1 < us.length) := by
    intro i hAct
    rcases hAct with hInt | hPos
    · exact Or.inl hInt
    · right
      have hp : (prevIdx i).val = if i.val = 0 then us.length - 1 else i.val - 1 :=
        hPrevVal i.val i.isLt
      rw [hp]
      have hi := i.isLt
      split_ifs <;> omega
  have hCycleNo2 : ∀ s1 s2 : Fin us.length, nextIdx s1 = s2 → nextIdx s2 ≠ s1 := by
    intro s1 s2 h12 h21
    have hv1 : (s1.val + 1) % us.length = s2.val := Fin.mk.inj h12
    have hv2 : (s2.val + 1) % us.length = s1.val := Fin.mk.inj h21
    rw [hNextModVal s1.val s1.isLt] at hv1
    rw [hNextModVal s2.val s2.isLt] at hv2
    have hs1 := s1.isLt
    have hs2 := s2.isLt
    split_ifs at hv1 hv2 <;> omega

  have hSecInterCases : ∀ (s1 s2 : Fin us.length),
      (isInt = true ∨ s1.val + 1 < us.length) →
      (isInt = true ∨ s2.val + 1 < us.length) →
      s1 ≠ s2 →
      ∀ q ∈ triHull2D (p₀, Q_at s1, Q_at (nextIdx s1)) ∩
            triHull2D (p₀, Q_at s2, Q_at (nextIdx s2)),
      q = p₀ ∨
      (nextIdx s1 = s2 ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, q = (1 - t) • p₀ + t • Q_at s2) ∨
      (nextIdx s2 = s1 ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, q = (1 - t) • p₀ + t • Q_at s1) := by
    intro s1 s2 hs1 hs2 hne q hq
    have hInter := hPrimInter s1 s2 hs1 hs2
    change triHull2D (p₀, Q_at s1, Q_at (nextIdx s1)) ∩
        triHull2D (p₀, Q_at s2, Q_at (nextIdx s2)) =
      convexHull ℝ (({p₀, Q_at s1, Q_at (nextIdx s1)} : Set (ℝ × ℝ)) ∩
        {p₀, Q_at s2, Q_at (nextIdx s2)}) at hInter
    rw [hInter] at hq
    by_cases h12 : nextIdx s1 = s2
    · have hnot21 : nextIdx s2 ≠ s1 := hCycleNo2 s1 s2 h12
      have hSub : (({p₀, Q_at s1, Q_at (nextIdx s1)} : Set (ℝ × ℝ)) ∩
          {p₀, Q_at s2, Q_at (nextIdx s2)}) ⊆ {p₀, Q_at s2} := by
        rintro z ⟨hz1, hz2⟩
        rcases hz2 with rfl | rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ rfl
        · exfalso
          rcases hz1 with hzp | hzs1 | hzn1
          · exact hQat_ne_p0 (nextIdx s2) hzp
          · exact hnot21 (hQatInj hzs1)
          · exact hne (hNextIdxInj (hQatInj hzn1.symm))
      obtain ⟨t, ht, hqt⟩ := hPairHull2D (convexHull_mono hSub hq)
      exact Or.inr (Or.inl ⟨h12, t, ht, hqt⟩)
    · by_cases h21 : nextIdx s2 = s1
      · have hSub : (({p₀, Q_at s1, Q_at (nextIdx s1)} : Set (ℝ × ℝ)) ∩
            {p₀, Q_at s2, Q_at (nextIdx s2)}) ⊆ {p₀, Q_at s1} := by
          rintro z ⟨hz1, hz2⟩
          rcases hz1 with rfl | rfl | rfl
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ rfl
          · exfalso
            rcases hz2 with hzp | hzs2 | hzn2
            · exact hQat_ne_p0 (nextIdx s1) hzp
            · exact h12 (hQatInj hzs2)
            · exact hne (hNextIdxInj (hQatInj hzn2))
        obtain ⟨t, ht, hqt⟩ := hPairHull2D (convexHull_mono hSub hq)
        exact Or.inr (Or.inr ⟨h21, t, ht, hqt⟩)
      · have hSub : (({p₀, Q_at s1, Q_at (nextIdx s1)} : Set (ℝ × ℝ)) ∩
            {p₀, Q_at s2, Q_at (nextIdx s2)}) ⊆ {p₀} := by
          rintro z ⟨hz1, hz2⟩
          rcases hz1 with rfl | rfl | rfl
          · exact Set.mem_singleton _
          · exfalso
            rcases hz2 with hzp | hzs2 | hzn2
            · exact hQat_ne_p0 s1 hzp
            · exact hne (hQatInj hzs2)
            · exact h21 (hQatInj hzn2.symm)
          · exfalso
            rcases hz2 with hzp | hzs2 | hzn2
            · exact hQat_ne_p0 (nextIdx s1) hzp
            · exact h12 (hQatInj hzs2)
            · exact hne (hNextIdxInj (hQatInj hzn2))
        have hqSing : q ∈ convexHull ℝ ({p₀} : Set (ℝ × ℝ)) := convexHull_mono hSub hq
        rw [convexHull_singleton] at hqSing
        exact Or.inl (Set.mem_singleton_iff.mp hqSing)

  
  obtain ⟨δ_of, hδ_spec⟩ : ∃ f : Fin us.length → ℝ,
      ∀ i : Fin us.length, |f i| < 1 / 64 ∧
        m1Of i = (1 / 2 - f i) • p₀ + (1 / 2 + f i) • Q_at i :=
    ⟨fun i => Classical.choose (hSlant i), fun i => Classical.choose_spec (hSlant i)⟩
  have hδ_pos_minus : ∀ i : Fin us.length, 0 < 1 / 2 - δ_of i := by
    intro i
    linarith [(abs_lt.mp (hδ_spec i).1).2]
  have hδ_pos_plus : ∀ i : Fin us.length, 0 < 1 / 2 + δ_of i := by
    intro i
    linarith [(abs_lt.mp (hδ_spec i).1).1]

  obtain ⟨rimR_of, hrimR_def⟩ : ∃ f : Fin us.length → List (Finset (Fin n)),
      ∀ i : Fin us.length, f i =
        (let v := us[i.val]'i.isLt
         if isInt = false ∧ i.val = us.length - 1 then
           cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
         else
           ((cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).take
             ((wChainInt v).length + 1)).reverse) := ⟨_, fun _ => rfl⟩
  obtain ⟨rimL_of, hrimL_def⟩ : ∃ f : Fin us.length → List (Finset (Fin n)),
      ∀ i : Fin us.length, f i =
        (let v := us[i.val]'i.isLt
         if isInt = false ∧ i.val = 0 then
           cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
         else
           (cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).drop
             (wChainInt v).length) := ⟨_, fun _ => rfl⟩

  let O₀ : R3 := cut2cMkColPt 0 p₀
  let b_u : Fin n → ℝ := simpBarycenter n {v_u}

  obtain ⟨IsRecDecomp, hIsRecDecomp_def⟩ :
      ∃ P : Fin us.length → Bool → R3 → (Fin n → ℝ) → ℝ → ℝ → ℝ → Prop,
      ∀ (i : Fin us.length) (isLeft : Bool) (x : R3) (val : Fin n → ℝ) (lam0 lamE lamC : ℝ),
        P i isLeft x val lam0 lamE lamC ↔
          let sec := if isLeft then i else prevIdx i
          let rim := if isLeft then rimL_of i else rimR_of i
          let E := Q_at i
          let c := secCentroid sec
          let v := us[i.val]'i.isLt
          let y_idx := if isLeft then nextIdx i else prevIdx i
          let y_other := us[y_idx.val]'y_idx.isLt
          let b_e := simpBarycenter n {v_u, vMap v}
          let b_f := simpBarycenter n {v_u, vMap v, vMap y_other}
          ∃ hRim2 : 2 ≤ rim.length,
            let S := rim.length - 1
            let b_last := cut2cFlagPt n h' c₁ δ C'₂ (rim[S]'(by omega))
            (∃ bO0 bM0 bC0 bC1 : ℝ,
              0 ≤ bO0 ∧ 0 ≤ bM0 ∧ 0 ≤ bC0 ∧ 0 ≤ bC1 ∧
              bO0 + bM0 + bC0 + bC1 = 1 ∧
              x 1 = bC1 ∧
              lam0 = bO0 + (1 / 2 : ℝ) * bM0 ∧
              lamE = (1 / 2 : ℝ) * bM0 ∧
              lamC = bC0 + bC1 ∧
              val = bO0 • b_u + bM0 • b_e + bC0 • b_f + bC1 • b_last) ∨
            (∃ (r : Fin S) (bO0 bM0 bQ0 bQ1 : ℝ),
              let s₀ : ℝ := (r.val : ℝ) / (S : ℝ)
              let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S : ℝ)
              let μ_m : ℝ := bQ0 * (1 - s₀) + bQ1 * (1 - s₁)
              let μ_c : ℝ := bQ0 * s₀ + bQ1 * s₁
              let w₀ := cut2cFlagPt n h' c₁ δ C'₂ (rim[r.val]'(by have := r.isLt; omega))
              let w₁ := cut2cFlagPt n h' c₁ δ C'₂ (rim[r.val + 1]'(by have := r.isLt; omega))
              0 ≤ bO0 ∧ 0 ≤ bM0 ∧ 0 ≤ bQ0 ∧ 0 ≤ bQ1 ∧
              bO0 + bM0 + bQ0 + bQ1 = 1 ∧
              x 1 = bQ0 + bQ1 ∧
              x = bO0 • O₀ + bM0 • cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • E) +
                  bQ0 • cut2cMkColPt 1 ((1 - s₀) • m1Of i + s₀ • c) +
                  bQ1 • cut2cMkColPt 1 ((1 - s₁) • m1Of i + s₁ • c) ∧
              lam0 = bO0 + (1 / 2 : ℝ) * bM0 + (1 / 2 - δ_of i) * μ_m ∧
              lamE = (1 / 2 : ℝ) * bM0 + (1 / 2 + δ_of i) * μ_m ∧
              lamC = μ_c ∧
              val = bO0 • b_u + bM0 • b_e + bQ0 • w₀ + bQ1 • w₁) := ⟨_, fun _ _ _ _ _ _ _ => Iff.rfl⟩

  have hHalfToPrim : ∀ (i : Fin us.length) (isLeft : Bool) {q : ℝ × ℝ} {l0 lE lC : ℝ},
      0 ≤ l0 → 0 ≤ lE → 0 ≤ lC → l0 + lE + lC = 1 →
      let sec := if isLeft then i else prevIdx i
      q = l0 • p₀ + lE • Q_at i + lC • secCentroid sec →
      let u0 := l0 + (1 / 3 : ℝ) * lC
      let u1 := if isLeft then lE + (1 / 3 : ℝ) * lC else (1 / 3 : ℝ) * lC
      let u2 := if isLeft then (1 / 3 : ℝ) * lC else lE + (1 / 3 : ℝ) * lC
      0 ≤ u0 ∧ 0 ≤ u1 ∧ 0 ≤ u2 ∧ u0 + u1 + u2 = 1 ∧
      q = u0 • p₀ + u1 • Q_at sec + u2 • Q_at (nextIdx sec) ∧
      q ∈ triHull2D (p₀, Q_at sec, Q_at (nextIdx sec)) := by
    intro i isLeft q l0 lE lC hl0 hlE hlC hsum sec hq u0 u1 u2
    have hu0 : 0 ≤ u0 := by dsimp only [u0]; linarith
    have hu1 : 0 ≤ u1 := by dsimp only [u1]; cases isLeft <;> simp <;> linarith
    have hu2 : 0 ≤ u2 := by dsimp only [u2]; cases isLeft <;> simp <;> linarith
    have husum : u0 + u1 + u2 = 1 := by
      dsimp only [u0, u1, u2]
      cases isLeft <;> simp <;> linarith
    have hqPrim : q = u0 • p₀ + u1 • Q_at sec + u2 • Q_at (nextIdx sec) := by
      rw [hq]
      dsimp only [sec, secCentroid, u0, u1, u2]
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte, hPrevSucc i]
        ext <;> simp <;> ring
      · simp only [↓reduceIte]
        ext <;> simp <;> ring
    refine ⟨hu0, hu1, hu2, husum, hqPrim, ?_⟩
    exact hTriHull2D.mpr ⟨u0, u1, u2, hu0, hu1, hu2, husum, hqPrim⟩

  have hHalfDetNe : ∀ (i : Fin us.length) (isLeft : Bool),
      (if isLeft then isInt = true ∨ i.val + 1 < us.length else isInt = true ∨ 0 < i.val) →
      let sec := if isLeft then i else prevIdx i
      (isInt = true ∨ sec.val + 1 < us.length) ∧
      det2D (Q_at i - p₀) (secCentroid sec - p₀) ≠ 0 := by
    intro i isLeft hAct sec
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hAct
      have hSec : isInt = true ∨ (prevIdx i).val + 1 < us.length := hPrevValid i hAct
      refine ⟨hSec, ?_⟩
      have hDetPos : 0 < det2D (Q_at (prevIdx i) - p₀) (Q_at (nextIdx (prevIdx i)) - p₀) :=
        hSecDet (prevIdx i) hSec
      have hEqDet : det2D (Q_at i - p₀) (secCentroid (prevIdx i) - p₀) =
          -(1 / 3 : ℝ) * det2D (Q_at (prevIdx i) - p₀) (Q_at (nextIdx (prevIdx i)) - p₀) := by
        dsimp only [secCentroid]
        rw [hPrevSucc i]
        unfold det2D
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      dsimp only [sec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hEqDet]
      linarith
    · simp only [↓reduceIte] at hAct
      refine ⟨hAct, ?_⟩
      have hDetPos : 0 < det2D (Q_at i - p₀) (Q_at (nextIdx i) - p₀) := hSecDet i hAct
      have hEqDet : det2D (Q_at i - p₀) (secCentroid i - p₀) =
          (1 / 3 : ℝ) * det2D (Q_at i - p₀) (Q_at (nextIdx i) - p₀) := by
        dsimp only [secCentroid]
        unfold det2D
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      dsimp only [sec]
      simp only [↓reduceIte]
      rw [hEqDet]
      linarith

  have hUnpackWallRec : ∀ (rec : Cut2CWTetRec n), rec ∈ wallRecs →
      ∀ (x : R3), x ∈ polyCellSet (tetCell rec.1) →
      ∃ (i : Fin us.length) (isLeft : Bool) (lam0 lamE lamC : ℝ),
        (if isLeft then isInt = true ∨ i.val + 1 < us.length else isInt = true ∨ 0 < i.val) ∧
        0 ≤ lam0 ∧ 0 ≤ lamE ∧ 0 ≤ lamC ∧ lam0 + lamE + lamC = 1 ∧
        cut2cProj02 x = lam0 • p₀ + lamE • Q_at i +
          lamC • secCentroid (if isLeft then i else prevIdx i) ∧
        IsRecDecomp i isLeft x (cut2cwTetAffEval rec.1 rec.2 x) lam0 lamE lamC := by
    intro rec hrec x hx
    obtain ⟨hDetRec, hCramerRec⟩ := hWallTetCramer rec hrec
    have hb_nonneg : ∀ j : Fin 4, 0 ≤ cut2cwTetBary rec.1 x j := (hCramerRec x).1.mp hx
    have hx_eq : x = cut2cwTetBary rec.1 x 0 • rec.1.1 + cut2cwTetBary rec.1 x 1 • rec.1.2.1 +
        cut2cwTetBary rec.1 x 2 • rec.1.2.2.1 + cut2cwTetBary rec.1 x 3 • rec.1.2.2.2 :=
      (hCramerRec x).2
    have hb_sum : cut2cwTetBary rec.1 x 0 + cut2cwTetBary rec.1 x 1 +
        cut2cwTetBary rec.1 x 2 + cut2cwTetBary rec.1 x 3 = 1 :=
      hBarySum rec.1 x hDetRec
    have hval_eq : cut2cwTetAffEval rec.1 rec.2 x =
        cut2cwTetBary rec.1 x 0 • rec.2 0 + cut2cwTetBary rec.1 x 1 • rec.2 1 +
        cut2cwTetBary rec.1 x 2 • rec.2 2 + cut2cwTetBary rec.1 x 3 • rec.2 3 :=
      hAffEvalExpand rec.1 rec.2 x
    set b0 := cut2cwTetBary rec.1 x 0
    set b1 := cut2cwTetBary rec.1 x 1
    set b2 := cut2cwTetBary rec.1 x 2
    set b3 := cut2cwTetBary rec.1 x 3
    set val := cut2cwTetAffEval rec.1 rec.2 x
    have hb0 : 0 ≤ b0 := hb_nonneg 0
    have hb1 : 0 ≤ b1 := hb_nonneg 1
    have hb2 : 0 ≤ b2 := hb_nonneg 2
    have hb3 : 0 ≤ b3 := hb_nonneg 3
    clear_value b0 b1 b2 b3 val
    clear hb_nonneg hCramerRec hDetRec hx hWallTetCramer
    rw [hWallRecs_def] at hrec
    unfold cut2cwWallRecords at hrec
    rcases List.mem_flatMap.mp hrec with ⟨i, _, hrec_i⟩
    have hm0_fst : (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q_u.getD i.val p₀).1,
        mBotZOf (us[i.val]'i.isLt)) = m1Of i := by
      rw [hQuGetD i]
      ext
      · dsimp only [m1Of]; simp; ring
      · rfl
    rcases List.mem_append.mp hrec_i with hR | hL
    · 
      by_cases hActR : isInt = true ∨ 0 < i.val
      · simp only [hActR, ↓reduceIte] at hR
        let raw_rim_R : List (Finset (Fin n)) :=
          let v := us[i.val]'i.isLt
          if isInt = false ∧ i.val = us.length - 1 then
            cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
          else
            ((cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).take
              ((wChainInt v).length + 1)).reverse
        have hRawEqR : raw_rim_R = rimR_of i := (hrimR_def i).symm
        have hLenR : raw_rim_R.length = (rimR_of i).length := congrArg List.length hRawEqR
        have hcR_eq : (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_u.getD ((i.val + us.length - 1) % us.length) p₀ +
            (1 / 3 : ℝ) • Q_u.getD i.val p₀ = secCentroid (prevIdx i) := by
          change (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_u.getD (prevIdx i).val p₀ +
              (1 / 3 : ℝ) • Q_u.getD i.val p₀ = secCentroid (prevIdx i)
          rw [hQuGetD (prevIdx i), hQuGetD i]
          dsimp only [secCentroid]
          rw [hPrevSucc i]
        have hRim2R : 2 ≤ (rimR_of i).length := by
          have h2 : 2 ≤ raw_rim_R.length := ((hRimSegs i).1 hActR).1
          omega
        rcases List.mem_cons.mp hR with hBaseR | hRimR
        · 
          subst hBaseR
          dsimp only at hx_eq hval_eq
          change val = b0 • b_u + b1 • simpBarycenter n {v_u, vMap (us[i.val]'i.isLt)} +
              b2 • simpBarycenter n {v_u, vMap (us[i.val]'i.isLt), vMap (us[(prevIdx i).val]'(prevIdx i).isLt)} +
              b3 • cut2cFlagPt n h' c₁ δ C'₂
                (raw_rim_R.getLastD {v_u, vMap (us[i.val]'i.isLt), vMap (us[(prevIdx i).val]'(prevIdx i).isLt)}) at hval_eq
          rw [hRawEqR] at hval_eq
          have hPosR : 0 < (rimR_of i).length := by omega
          rw [hGetLastDEq (rimR_of i) hPosR] at hval_eq
          rw [hcR_eq, hQuGetD i] at hx_eq
          have hx1 : x 1 = b3 := by
            have h1 := congrArg (fun z : R3 => z 1) hx_eq
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCol1] at h1
            linarith
          have hxProj : cut2cProj02 x =
              (b0 + (1 / 2 : ℝ) * b1) • p₀ + ((1 / 2 : ℝ) * b1) • Q_at i +
              (b2 + b3) • secCentroid (prevIdx i) := by
            have hp := congrArg cut2cProj02 hx_eq
            simp only [hProjAdd, hProjSmul, hColProj] at hp
            rw [hp]
            ext <;> simp <;> ring
          refine ⟨i, false, b0 + (1 / 2 : ℝ) * b1, (1 / 2 : ℝ) * b1, b2 + b3,
            by simpa using hActR, by linarith, by linarith, by linarith, by linarith,
            by simpa using hxProj, ?_⟩
          rw [hIsRecDecomp_def]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hRim2R, Or.inl ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hb_sum, hx1,
            rfl, rfl, rfl, hval_eq⟩⟩
        · 
          rcases List.mem_map.mp hRimR with ⟨r_raw, _, hRecEq⟩
          subst hRecEq
          dsimp only at hx_eq hval_eq
          have hr_lt_R : r_raw.val < (rimR_of i).length - 1 := by
            have hr_lt : r_raw.val < raw_rim_R.length - 1 := r_raw.isLt
            omega
          let r_fin : Fin ((rimR_of i).length - 1) := ⟨r_raw.val, hr_lt_R⟩
          have hw0_eq : cut2cFlagPt n h' c₁ δ C'₂ (raw_rim_R[r_raw.val]'(by have : r_raw.val < raw_rim_R.length - 1 := r_raw.isLt; omega)) =
              cut2cFlagPt n h' c₁ δ C'₂ ((rimR_of i)[r_fin.val]'(by omega)) := by
            congr 1
            exact hListGetElemEq hRawEqR r_raw.val _ _
          have hw1_eq : cut2cFlagPt n h' c₁ δ C'₂ (raw_rim_R[r_raw.val + 1]'(by have : r_raw.val < raw_rim_R.length - 1 := r_raw.isLt; omega)) =
              cut2cFlagPt n h' c₁ δ C'₂ ((rimR_of i)[r_fin.val + 1]'(by omega)) := by
            congr 1
            exact hListGetElemEq hRawEqR (r_raw.val + 1) _ _
          change val = b0 • b_u + b1 • simpBarycenter n {v_u, vMap (us[i.val]'i.isLt)} +
              b2 • cut2cFlagPt n h' c₁ δ C'₂ (raw_rim_R[r_raw.val + 1]'(by have : r_raw.val < raw_rim_R.length - 1 := r_raw.isLt; omega)) +
              b3 • cut2cFlagPt n h' c₁ δ C'₂ (raw_rim_R[r_raw.val]'(by have : r_raw.val < raw_rim_R.length - 1 := r_raw.isLt; omega)) at hval_eq
          rw [hw0_eq, hw1_eq] at hval_eq
          have hval_swapped : val = b0 • b_u + b1 • simpBarycenter n {v_u, vMap (us[i.val]'i.isLt)} +
              b3 • cut2cFlagPt n h' c₁ δ C'₂ ((rimR_of i)[r_fin.val]'(by omega)) +
              b2 • cut2cFlagPt n h' c₁ δ C'₂ ((rimR_of i)[r_fin.val + 1]'(by omega)) := by
            rw [hval_eq]; abel
          generalize hk_eq : r_raw.val = k_idx at hx_eq
          change x = b0 • O₀ + b1 • cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q_u.getD i.val p₀) +
              b2 • cut2cMkColPt 1 ((1 - ((k_idx + 1 : ℕ) : ℝ) / ((raw_rim_R.length - 1 : ℕ) : ℝ)) •
                (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q_u.getD i.val p₀).1, mBotZOf (us[i.val]'i.isLt)) +
                (((k_idx + 1 : ℕ) : ℝ) / ((raw_rim_R.length - 1 : ℕ) : ℝ)) •
                  ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_u.getD ((i.val + us.length - 1) % us.length) p₀ +
                    (1 / 3 : ℝ) • Q_u.getD i.val p₀)) +
              b3 • cut2cMkColPt 1 ((1 - (k_idx : ℝ) / ((raw_rim_R.length - 1 : ℕ) : ℝ)) •
                (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q_u.getD i.val p₀).1, mBotZOf (us[i.val]'i.isLt)) +
                ((k_idx : ℝ) / ((raw_rim_R.length - 1 : ℕ) : ℝ)) •
                  ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_u.getD ((i.val + us.length - 1) % us.length) p₀ +
                    (1 / 3 : ℝ) • Q_u.getD i.val p₀)) at hx_eq
          rw [hLenR, hm0_fst, hcR_eq, hQuGetD i] at hx_eq
          have hk_fin : k_idx = r_fin.val := hk_eq.symm
          rw [hk_fin] at hx_eq
          let S := (rimR_of i).length - 1
          let s₀ : ℝ := (r_fin.val : ℝ) / (S : ℝ)
          let s₁ : ℝ := ((r_fin.val + 1 : ℕ) : ℝ) / (S : ℝ)
          have hx_swapped : x = b0 • O₀ + b1 • cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q_at i) +
              b3 • cut2cMkColPt 1 ((1 - s₀) • m1Of i + s₀ • secCentroid (prevIdx i)) +
              b2 • cut2cMkColPt 1 ((1 - s₁) • m1Of i + s₁ • secCentroid (prevIdx i)) := by
            rw [hx_eq]; abel
          have hx1 : x 1 = b3 + b2 := by
            have h1 := congrArg (fun z : R3 => z 1) hx_swapped
            simp only [O₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCol1] at h1
            linarith
          have hS_pos : (0 : ℝ) < (S : ℝ) := by
            dsimp only [S]
            exact Nat.cast_pos.mpr (by omega)
          have hs0_nonneg : 0 ≤ s₀ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hS_pos)
          have hs0_le1 : s₀ ≤ 1 := (div_le_one hS_pos).mpr (by exact_mod_cast le_of_lt r_fin.isLt)
          have hs1_nonneg : 0 ≤ s₁ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hS_pos)
          have hs1_le1 : s₁ ≤ 1 := (div_le_one hS_pos).mpr (by exact_mod_cast r_fin.isLt)
          let μ_m : ℝ := b3 * (1 - s₀) + b2 * (1 - s₁)
          let μ_c : ℝ := b3 * s₀ + b2 * s₁
          have hμm_nonneg : 0 ≤ μ_m := by
            dsimp only [μ_m]
            have h1s0 : 0 ≤ 1 - s₀ := by linarith
            have h1s1 : 0 ≤ 1 - s₁ := by linarith
            positivity
          have hμc_nonneg : 0 ≤ μ_c := by
            dsimp only [μ_c]; positivity
          let lam0 := b0 + (1 / 2 : ℝ) * b1 + (1 / 2 - δ_of i) * μ_m
          let lamE := (1 / 2 : ℝ) * b1 + (1 / 2 + δ_of i) * μ_m
          let lamC := μ_c
          have hlam0 : 0 ≤ lam0 := by
            dsimp only [lam0]; have := hδ_pos_minus i; positivity
          have hlamE : 0 ≤ lamE := by
            dsimp only [lamE]; have := hδ_pos_plus i; positivity
          have hlam_sum : lam0 + lamE + lamC = 1 := by
            dsimp only [lam0, lamE, lamC, μ_m, μ_c]
            linear_combination hb_sum
          have hxProj : cut2cProj02 x = lam0 • p₀ + lamE • Q_at i + lamC • secCentroid (prevIdx i) := by
            have hp := congrArg cut2cProj02 hx_swapped
            simp only [O₀, hProjAdd, hProjSmul, hColProj] at hp
            rw [hp, (hδ_spec i).2]
            dsimp only [lam0, lamE, lamC, μ_m, μ_c]
            ext <;> simp <;> ring
          refine ⟨i, false, lam0, lamE, lamC, by simpa using hActR,
            hlam0, hlamE, hμc_nonneg, hlam_sum, by simpa using hxProj, ?_⟩
          rw [hIsRecDecomp_def]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hRim2R, Or.inr ⟨r_fin, b0, b1, b3, b2, hb0, hb1, hb3, hb2,
            by linarith, hx1, hx_swapped, rfl, rfl, rfl, hval_swapped⟩⟩
      · simp only [hActR, ↓reduceIte, List.not_mem_nil] at hR
    · 
      by_cases hActL : isInt = true ∨ i.val + 1 < us.length
      · simp only [hActL, ↓reduceIte] at hL
        let raw_rim_L : List (Finset (Fin n)) :=
          let v := us[i.val]'i.isLt
          if isInt = false ∧ i.val = 0 then
            cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
          else
            (cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).drop
              (wChainInt v).length
        have hRawEqL : raw_rim_L = rimL_of i := (hrimL_def i).symm
        have hLenL : raw_rim_L.length = (rimL_of i).length := congrArg List.length hRawEqL
        have hcL_eq : (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_u.getD i.val p₀ +
            (1 / 3 : ℝ) • Q_u.getD ((i.val + 1) % us.length) p₀ = secCentroid i := by
          change (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_u.getD i.val p₀ +
              (1 / 3 : ℝ) • Q_u.getD (nextIdx i).val p₀ = secCentroid i
          rw [hQuGetD i, hQuGetD (nextIdx i)]
        have hRim2L : 2 ≤ (rimL_of i).length := by
          have h2 : 2 ≤ raw_rim_L.length := ((hRimSegs i).2 hActL).1
          omega
        rcases List.mem_cons.mp hL with hBaseL | hRimL
        · 
          subst hBaseL
          dsimp only at hx_eq hval_eq
          change val = b0 • b_u + b1 • simpBarycenter n {v_u, vMap (us[i.val]'i.isLt)} +
              b2 • cut2cFlagPt n h' c₁ δ C'₂
                (raw_rim_L.getLastD {v_u, vMap (us[i.val]'i.isLt), vMap (us[(nextIdx i).val]'(nextIdx i).isLt)}) +
              b3 • simpBarycenter n {v_u, vMap (us[i.val]'i.isLt), vMap (us[(nextIdx i).val]'(nextIdx i).isLt)} at hval_eq
          rw [hRawEqL] at hval_eq
          have hPosL : 0 < (rimL_of i).length := by omega
          rw [hGetLastDEq (rimL_of i) hPosL] at hval_eq
          have hval_swapped : val = b0 • b_u + b1 • simpBarycenter n {v_u, vMap (us[i.val]'i.isLt)} +
              b3 • simpBarycenter n {v_u, vMap (us[i.val]'i.isLt), vMap (us[(nextIdx i).val]'(nextIdx i).isLt)} +
              b2 • cut2cFlagPt n h' c₁ δ C'₂ ((rimL_of i)[(rimL_of i).length - 1]'(by omega)) := by
            rw [hval_eq]; abel
          rw [hcL_eq, hQuGetD i] at hx_eq
          have hx1 : x 1 = b2 := by
            have h1 := congrArg (fun z : R3 => z 1) hx_eq
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCol1] at h1
            linarith
          have hxProj : cut2cProj02 x =
              (b0 + (1 / 2 : ℝ) * b1) • p₀ + ((1 / 2 : ℝ) * b1) • Q_at i +
              (b3 + b2) • secCentroid i := by
            have hp := congrArg cut2cProj02 hx_eq
            simp only [hProjAdd, hProjSmul, hColProj] at hp
            rw [hp]
            ext <;> simp <;> ring
          refine ⟨i, true, b0 + (1 / 2 : ℝ) * b1, (1 / 2 : ℝ) * b1, b3 + b2,
            by simpa using hActL, by linarith, by linarith, by linarith, by linarith,
            by simpa using hxProj, ?_⟩
          rw [hIsRecDecomp_def]
          simp only [↓reduceIte]
          exact ⟨hRim2L, Or.inl ⟨b0, b1, b3, b2, hb0, hb1, hb3, hb2, by linarith, hx1,
            rfl, rfl, rfl, hval_swapped⟩⟩
        · 
          rcases List.mem_map.mp hRimL with ⟨r_raw, _, hRecEq⟩
          subst hRecEq
          dsimp only at hx_eq hval_eq
          have hr_lt_L : r_raw.val < (rimL_of i).length - 1 := by
            have hr_lt : r_raw.val < raw_rim_L.length - 1 := r_raw.isLt
            omega
          let r_fin : Fin ((rimL_of i).length - 1) := ⟨r_raw.val, hr_lt_L⟩
          have hw0_eq : cut2cFlagPt n h' c₁ δ C'₂ (raw_rim_L[r_raw.val]'(by have : r_raw.val < raw_rim_L.length - 1 := r_raw.isLt; omega)) =
              cut2cFlagPt n h' c₁ δ C'₂ ((rimL_of i)[r_fin.val]'(by omega)) := by
            congr 1
            exact hListGetElemEq hRawEqL r_raw.val _ _
          have hw1_eq : cut2cFlagPt n h' c₁ δ C'₂ (raw_rim_L[r_raw.val + 1]'(by have : r_raw.val < raw_rim_L.length - 1 := r_raw.isLt; omega)) =
              cut2cFlagPt n h' c₁ δ C'₂ ((rimL_of i)[r_fin.val + 1]'(by omega)) := by
            congr 1
            exact hListGetElemEq hRawEqL (r_raw.val + 1) _ _
          change val = b0 • b_u + b1 • simpBarycenter n {v_u, vMap (us[i.val]'i.isLt)} +
              b2 • cut2cFlagPt n h' c₁ δ C'₂ (raw_rim_L[r_raw.val]'(by have : r_raw.val < raw_rim_L.length - 1 := r_raw.isLt; omega)) +
              b3 • cut2cFlagPt n h' c₁ δ C'₂ (raw_rim_L[r_raw.val + 1]'(by have : r_raw.val < raw_rim_L.length - 1 := r_raw.isLt; omega)) at hval_eq
          rw [hw0_eq, hw1_eq] at hval_eq
          generalize hk_eq : r_raw.val = k_idx at hx_eq
          change x = b0 • O₀ + b1 • cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q_u.getD i.val p₀) +
              b2 • cut2cMkColPt 1 ((1 - (k_idx : ℝ) / ((raw_rim_L.length - 1 : ℕ) : ℝ)) •
                (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q_u.getD i.val p₀).1, mBotZOf (us[i.val]'i.isLt)) +
                ((k_idx : ℝ) / ((raw_rim_L.length - 1 : ℕ) : ℝ)) •
                  ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_u.getD i.val p₀ +
                    (1 / 3 : ℝ) • Q_u.getD ((i.val + 1) % us.length) p₀)) +
              b3 • cut2cMkColPt 1 ((1 - ((k_idx + 1 : ℕ) : ℝ) / ((raw_rim_L.length - 1 : ℕ) : ℝ)) •
                (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q_u.getD i.val p₀).1, mBotZOf (us[i.val]'i.isLt)) +
                (((k_idx + 1 : ℕ) : ℝ) / ((raw_rim_L.length - 1 : ℕ) : ℝ)) •
                  ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_u.getD i.val p₀ +
                    (1 / 3 : ℝ) • Q_u.getD ((i.val + 1) % us.length) p₀)) at hx_eq
          rw [hLenL, hm0_fst, hcL_eq, hQuGetD i] at hx_eq
          have hk_fin : k_idx = r_fin.val := hk_eq.symm
          rw [hk_fin] at hx_eq
          let S := (rimL_of i).length - 1
          let s₀ : ℝ := (r_fin.val : ℝ) / (S : ℝ)
          let s₁ : ℝ := ((r_fin.val + 1 : ℕ) : ℝ) / (S : ℝ)
          have hx1 : x 1 = b2 + b3 := by
            have h1 := congrArg (fun z : R3 => z 1) hx_eq
            simp only [O₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCol1] at h1
            linarith
          have hS_pos : (0 : ℝ) < (S : ℝ) := by
            dsimp only [S]
            exact Nat.cast_pos.mpr (by omega)
          have hs0_nonneg : 0 ≤ s₀ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hS_pos)
          have hs0_le1 : s₀ ≤ 1 := (div_le_one hS_pos).mpr (by exact_mod_cast le_of_lt r_fin.isLt)
          have hs1_nonneg : 0 ≤ s₁ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hS_pos)
          have hs1_le1 : s₁ ≤ 1 := (div_le_one hS_pos).mpr (by exact_mod_cast r_fin.isLt)
          let μ_m : ℝ := b2 * (1 - s₀) + b3 * (1 - s₁)
          let μ_c : ℝ := b2 * s₀ + b3 * s₁
          have hμm_nonneg : 0 ≤ μ_m := by
            dsimp only [μ_m]
            have h1s0 : 0 ≤ 1 - s₀ := by linarith
            have h1s1 : 0 ≤ 1 - s₁ := by linarith
            positivity
          have hμc_nonneg : 0 ≤ μ_c := by
            dsimp only [μ_c]; positivity
          let lam0 := b0 + (1 / 2 : ℝ) * b1 + (1 / 2 - δ_of i) * μ_m
          let lamE := (1 / 2 : ℝ) * b1 + (1 / 2 + δ_of i) * μ_m
          let lamC := μ_c
          have hlam0 : 0 ≤ lam0 := by
            dsimp only [lam0]; have := hδ_pos_minus i; positivity
          have hlamE : 0 ≤ lamE := by
            dsimp only [lamE]; have := hδ_pos_plus i; positivity
          have hlam_sum : lam0 + lamE + lamC = 1 := by
            dsimp only [lam0, lamE, lamC, μ_m, μ_c]
            linear_combination hb_sum
          have hxProj : cut2cProj02 x = lam0 • p₀ + lamE • Q_at i + lamC • secCentroid i := by
            have hp := congrArg cut2cProj02 hx_eq
            simp only [O₀, hProjAdd, hProjSmul, hColProj] at hp
            rw [hp, (hδ_spec i).2]
            dsimp only [lam0, lamE, lamC, μ_m, μ_c, s₀, s₁, S]
            ext <;> simp <;> ring
          refine ⟨i, true, lam0, lamE, lamC, by simpa using hActL,
            hlam0, hlamE, hμc_nonneg, hlam_sum, by simpa using hxProj, ?_⟩
          rw [hIsRecDecomp_def]
          simp only [↓reduceIte]
          exact ⟨hRim2L, Or.inr ⟨r_fin, b0, b1, b2, b3, hb0, hb1, hb2, hb3,
            hb_sum, hx1, hx_eq, rfl, rfl, rfl, hval_eq⟩⟩
      · simp only [hActL, ↓reduceIte, List.not_mem_nil] at hL

  
  intro rec hrec x ⟨hx_cone, hx_cell⟩
  obtain ⟨i, isLeft, lam0, lamE, lamC, hAct, hlam0, hlamE, hlamC, hlam_sum, hxProj, hDecomp⟩ :=
    hUnpackWallRec rec hrec x hx_cell
  let sec : Fin us.length := if isLeft then i else prevIdx i
  obtain ⟨hSecValid, hDetEc⟩ := hHalfDetNe i isLeft hAct
  change cut2cProj02 x = lam0 • p₀ + lamE • Q_at i + lamC • secCentroid sec at hxProj
  obtain ⟨hu0, hu1, hu2, husum, hPrimEq, hx_in_sec⟩ :=
    hHalfToPrim i isLeft hlam0 hlamE hlamC hlam_sum hxProj

  rcases hx_cone with ⟨⟨hx1_lo, hx1_hi⟩, hApex | ⟨hτ_pos, hqlid_mem⟩⟩
  · 
    rcases hApex with ⟨hx1_zero, hxProj_p0⟩
    have hLidApex : cut2cwLidEval v_u p₀ Ψ_lid x = b_u := by
      unfold cut2cwLidEval
      simp [hx1_zero, b_u]
    have hEqP0 : lam0 • p₀ + lamE • Q_at i + lamC • secCentroid sec =
        (1 : ℝ) • p₀ + (0 : ℝ) • Q_at i + (0 : ℝ) • secCentroid sec := by
      rw [← hxProj, hxProj_p0]
      simp
    obtain ⟨_, hlamE_0, hlamC_0⟩ := hCramer2D hDetEc hEqP0 hlam_sum (by norm_num)
    rw [hIsRecDecomp_def] at hDecomp
    obtain ⟨hRim2, hBase | hRim⟩ := hDecomp
    · rcases hBase with ⟨bO0, bM0, bC0, bC1, hbO0, hbM0, hbC0, hbC1, hbs, hx1_b, _, hle, hlc, hval⟩
      have hbC1_0 : bC1 = 0 := by linarith
      have hbC0_0 : bC0 = 0 := by linarith
      have hbM0_0 : bM0 = 0 := by linarith
      have hbO0_1 : bO0 = 1 := by linarith
      rw [hLidApex, hval, hbO0_1, hbM0_0, hbC0_0, hbC1_0]
      simp
    · rcases hRim with ⟨r, bO0, bM0, bQ0, bQ1, hbO0, hbM0, hbQ0, hbQ1, hbs, hx1_b, _, _, hle, _, hval⟩
      have hbQ0_0 : bQ0 = 0 := by linarith
      have hbQ1_0 : bQ1 = 0 := by linarith
      have hbM0_0 : bM0 = 0 := by
        simp only [hbQ0_0, hbQ1_0, zero_mul, add_zero, mul_zero] at hle
        linarith
      have hbO0_1 : bO0 = 1 := by linarith
      rw [hLidApex, hval, hbO0_1, hbM0_0, hbQ0_0, hbQ1_0]
      simp

  · 
    set τ : ℝ := x 1
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
    have hLidPos : cut2cwLidEval v_u p₀ Ψ_lid x =
        (1 - τ) • b_u + τ • Ψ_lid (p₀ + τ⁻¹ • (cut2cProj02 x - p₀)) := by
      unfold cut2cwLidEval
      have hnot : ¬ (x 1 ≤ 0) := not_le.mpr hτ_pos
      simp [hnot, τ, b_u]
    set q_lid : ℝ × ℝ := p₀ + τ⁻¹ • (cut2cProj02 x - p₀)
    have hProjRay : cut2cProj02 x = (1 - τ) • p₀ + τ • q_lid := by
      dsimp only [q_lid]
      ext <;> simp <;> field_simp [hτ_ne] <;> ring
    have hp0_trap : cut2cProj02 x = p₀ →
        ∃ α0 αm αc : ℝ, 0 ≤ α0 ∧ 0 ≤ αm ∧ 0 ≤ αc ∧ α0 + αm + αc = 1 ∧
          q_lid = α0 • p₀ + αm • m1Of i + αc • secCentroid sec := by
      intro hqp0
      refine ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      dsimp only [q_lid]
      simp [hqp0]

    
    have hqlid_unpack : ∃ (j : Fin us.length) (isLeft' : Bool) (a0' am' ac' : ℝ),
        (isInt = true ∨ j.val + 1 < us.length) ∧
        0 ≤ a0' ∧ 0 ≤ am' ∧ 0 ≤ ac' ∧ a0' + am' + ac' = 1 ∧
        q_lid = a0' • p₀ + am' • m1Of (if isLeft' then j else nextIdx j) + ac' • secCentroid j := by
      rw [hDlid_def] at hqlid_mem
      rcases hqlid_mem with ⟨S', hS'_mem, hq_in_S'⟩
      unfold cut2cwLidSectorsP0 at hS'_mem
      rcases List.mem_flatMap.mp hS'_mem with ⟨j, _, hS'_j⟩
      by_cases hj_valid : isInt = true ∨ j.val + 1 < us.length
      · simp only [hj_valid, ↓reduceIte] at hS'_j
        have hmB_eq : (((p₀.1 + (Q_u.getD j.val p₀).1) / 2), mBotZOf (us[j.val]'j.isLt)) = m1Of j := by
          rw [hQuGetD j]
        have hmC_eq : (((p₀.1 + (Q_u.getD ((j.val + 1) % us.length) p₀).1) / 2),
            mBotZOf (us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) =
            m1Of (nextIdx j) := by
          change (((p₀.1 + (Q_u.getD (nextIdx j).val p₀).1) / 2),
            mBotZOf (us[(nextIdx j).val]'(nextIdx j).isLt)) = m1Of (nextIdx j)
          rw [hQuGetD (nextIdx j)]
        have hcT_eq : (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_u.getD j.val p₀ +
            (1 / 3 : ℝ) • Q_u.getD ((j.val + 1) % us.length) p₀ = secCentroid j := by
          change (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_u.getD j.val p₀ +
              (1 / 3 : ℝ) • Q_u.getD (nextIdx j).val p₀ = secCentroid j
          rw [hQuGetD j, hQuGetD (nextIdx j)]
        rcases List.mem_cons.mp hS'_j with hSL | hSR_list
        · subst hSL
          rw [hmB_eq, hcT_eq] at hq_in_S'
          obtain ⟨a0', am', ac', ha0', ham', hac', hasum', hq_eq'⟩ := hTriHull2D.mp hq_in_S'
          exact ⟨j, true, a0', am', ac', hj_valid, ha0', ham', hac', hasum', by simpa using hq_eq'⟩
        · simp only [List.mem_singleton] at hSR_list
          subst hSR_list
          rw [hcT_eq, hmC_eq] at hq_in_S'
          obtain ⟨a0', ac', am', ha0', hac', ham', hasum', hq_eq'⟩ := hTriHull2D.mp hq_in_S'
          refine ⟨j, false, a0', am', ac', hj_valid, ha0', ham', hac', by linarith, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hq_eq']
          abel
      · simp only [hj_valid, ↓reduceIte, List.not_mem_nil] at hS'_j

    obtain ⟨j, isLeft', a0', am', ac', hj_valid, ha0', ham', hac', hasum', hqlid_eq'⟩ := hqlid_unpack
    let i' : Fin us.length := if isLeft' then j else nextIdx j
    have hsec_i' : (if isLeft' then i' else prevIdx i') = j := by
      dsimp only [i']
      cases isLeft'
      · simp [hPrevNext j]
      · simp
    let lam0' : ℝ := (1 - τ) + τ * a0' + τ * (1 / 2 - δ_of i') * am'
    let lamE' : ℝ := τ * (1 / 2 + δ_of i') * am'
    let lamC' : ℝ := τ * ac'
    have hlam0' : 0 ≤ lam0' := by
      dsimp only [lam0']
      have h1τ : 0 ≤ 1 - τ := by linarith
      have hd := hδ_pos_minus i'
      positivity
    have hlamE' : 0 ≤ lamE' := by
      dsimp only [lamE']
      have hd := hδ_pos_plus i'
      positivity
    have hlamC' : 0 ≤ lamC' := by
      dsimp only [lamC']; positivity
    have hlam_sum' : lam0' + lamE' + lamC' = 1 := by
      dsimp only [lam0', lamE', lamC']
      linear_combination τ * hasum'
    have hxProj' : cut2cProj02 x =
        lam0' • p₀ + lamE' • Q_at i' + lamC' • secCentroid (if isLeft' then i' else prevIdx i') := by
      rw [hsec_i', hProjRay, hqlid_eq']
      change (1 - τ) • p₀ + τ • (a0' • p₀ + am' • m1Of i' + ac' • secCentroid j) =
        lam0' • p₀ + lamE' • Q_at i' + lamC' • secCentroid j
      rw [(hδ_spec i').2]
      dsimp only [lam0', lamE', lamC']
      ext <;> simp <;> ring
    obtain ⟨hu0', hu1', hu2', husum', hPrimEq', hx_in_j⟩ :=
      hHalfToPrim i' isLeft' hlam0' hlamE' hlamC' hlam_sum' hxProj'
    rw [hsec_i'] at hPrimEq' hx_in_j

    have hTrap : ∃ α0 αm αc : ℝ, 0 ≤ α0 ∧ 0 ≤ αm ∧ 0 ≤ αc ∧ α0 + αm + αc = 1 ∧
        q_lid = α0 • p₀ + αm • m1Of i + αc • secCentroid sec := by
      by_cases hj_eq : j = sec
      · by_cases hSideEq : isLeft' = isLeft
        · have hi'_eq : (if isLeft' then j else nextIdx j) = i := by
            rw [hj_eq, hSideEq]
            dsimp only [sec]
            cases isLeft
            · simp [hPrevSucc i]
            · simp
          refine ⟨a0', am', ac', ha0', ham', hac', hasum', ?_⟩
          rw [hqlid_eq', hi'_eq, hj_eq]
        · rw [hj_eq] at hPrimEq' hqlid_eq'
          have hDetSecNe : det2D (Q_at sec - p₀) (Q_at (nextIdx sec) - p₀) ≠ 0 :=
            ne_of_gt (hSecDet sec hSecValid)
          have hBothPrim := hPrimEq.symm.trans hPrimEq'
          obtain ⟨_, hEqU1, hEqU2⟩ := hCramer2D hDetSecNe hBothPrim husum husum'
          have hlamE'_zero : lamE' = 0 := by
            cases isLeft <;> cases isLeft'
            · exact absurd rfl hSideEq
            · simp only [Bool.false_eq_true, ↓reduceIte] at hEqU1 hEqU2
              linarith
            · simp only [Bool.false_eq_true, ↓reduceIte] at hEqU1 hEqU2
              linarith
            · exact absurd rfl hSideEq
          have ham'_zero : am' = 0 := by
            dsimp only [lamE'] at hlamE'_zero
            have hpos_fac : 0 < τ * (1 / 2 + δ_of i') := mul_pos hτ_pos (hδ_pos_plus i')
            nlinarith
          refine ⟨a0', 0, ac', ha0', le_rfl, hac', by linarith, ?_⟩
          simpa [ham'_zero] using hqlid_eq'
      · have hInterCases := hSecInterCases sec j hSecValid hj_valid (Ne.symm hj_eq)
          (cut2cProj02 x) ⟨hx_in_sec, hx_in_j⟩
        rcases hInterCases with hqp0 | ⟨hNextSec, t, ⟨ht0, ht1⟩, hqt⟩ | ⟨hNextJ, t, ⟨ht0, ht1⟩, hqt⟩
        · exact hp0_trap hqp0
        · 
          cases hL_bool : isLeft
          · 
            cases hL'_bool : isLeft'
            · 
              have hDetJNe : det2D (Q_at j - p₀) (Q_at (nextIdx j) - p₀) ≠ 0 :=
                ne_of_gt (hSecDet j hj_valid)
              have hInJ : (1 - t) • p₀ + t • Q_at j + (0 : ℝ) • Q_at (nextIdx j) =
                  (lam0' + (1 / 3 : ℝ) * lamC') • p₀ +
                  (if isLeft' then lamE' + (1 / 3 : ℝ) * lamC' else (1 / 3 : ℝ) * lamC') • Q_at j +
                  (if isLeft' then (1 / 3 : ℝ) * lamC' else lamE' + (1 / 3 : ℝ) * lamC') • Q_at (nextIdx j) := by
                simpa [hqt] using hPrimEq'
              obtain ⟨_, ht_eq1, ht_eq2⟩ := hCramer2D hDetJNe hInJ (by ring) husum'
              simp only [hL'_bool, Bool.false_eq_true, ↓reduceIte] at ht_eq1 ht_eq2
              have ht_zero : t = 0 := by linarith
              exact hp0_trap (by simpa [ht_zero] using hqt)
            · 
              have hDetJNe : det2D (Q_at j - p₀) (Q_at (nextIdx j) - p₀) ≠ 0 :=
                ne_of_gt (hSecDet j hj_valid)
              have hInJ : (1 - t) • p₀ + t • Q_at j + (0 : ℝ) • Q_at (nextIdx j) =
                  (lam0' + (1 / 3 : ℝ) * lamC') • p₀ +
                  (if isLeft' then lamE' + (1 / 3 : ℝ) * lamC' else (1 / 3 : ℝ) * lamC') • Q_at j +
                  (if isLeft' then (1 / 3 : ℝ) * lamC' else lamE' + (1 / 3 : ℝ) * lamC') • Q_at (nextIdx j) := by
                simpa [hqt] using hPrimEq'
              obtain ⟨_, _, ht_eq2⟩ := hCramer2D hDetJNe hInJ (by ring) husum'
              simp only [hL'_bool, ↓reduceIte] at ht_eq2
              have hlamC'_zero : lamC' = 0 := by linarith
              have hac'_zero : ac' = 0 := by
                dsimp only [lamC'] at hlamC'_zero
                exact (mul_eq_zero.mp hlamC'_zero).resolve_left hτ_ne
              have hi'_eq : i' = i := by
                dsimp only [i', sec] at hNextSec ⊢
                simp only [hL_bool, Bool.false_eq_true, ↓reduceIte] at hNextSec
                simp only [hL'_bool, ↓reduceIte]
                exact hNextSec.symm.trans (hPrevSucc i)
              refine ⟨a0', am', 0, ha0', ham', le_rfl, by linarith, ?_⟩
              have hq_tmp : q_lid = a0' • p₀ + am' • m1Of i' + ac' • secCentroid j := hqlid_eq'
              simpa [hac'_zero, hi'_eq] using hq_tmp
          · 
            have hDetSecNe : det2D (Q_at sec - p₀) (Q_at (nextIdx sec) - p₀) ≠ 0 :=
              ne_of_gt (hSecDet sec hSecValid)
            have hInSec : (1 - t) • p₀ + (0 : ℝ) • Q_at sec + t • Q_at (nextIdx sec) =
                (lam0 + (1 / 3 : ℝ) * lamC) • p₀ +
                (if isLeft then lamE + (1 / 3 : ℝ) * lamC else (1 / 3 : ℝ) * lamC) • Q_at sec +
                (if isLeft then (1 / 3 : ℝ) * lamC else lamE + (1 / 3 : ℝ) * lamC) • Q_at (nextIdx sec) := by
              rw [← hNextSec] at hqt
              simpa [hqt] using hPrimEq
            obtain ⟨_, hs_eq1, hs_eq2⟩ := hCramer2D hDetSecNe hInSec (by ring) husum
            simp only [hL_bool, ↓reduceIte] at hs_eq1 hs_eq2
            have ht_zero : t = 0 := by linarith
            exact hp0_trap (by simpa [ht_zero] using hqt)
        · 
          cases hL_bool : isLeft
          · 
            have hDetSecNe : det2D (Q_at sec - p₀) (Q_at (nextIdx sec) - p₀) ≠ 0 :=
              ne_of_gt (hSecDet sec hSecValid)
            have hInSec : (1 - t) • p₀ + t • Q_at sec + (0 : ℝ) • Q_at (nextIdx sec) =
                (lam0 + (1 / 3 : ℝ) * lamC) • p₀ +
                (if isLeft then lamE + (1 / 3 : ℝ) * lamC else (1 / 3 : ℝ) * lamC) • Q_at sec +
                (if isLeft then (1 / 3 : ℝ) * lamC else lamE + (1 / 3 : ℝ) * lamC) • Q_at (nextIdx sec) := by
              simpa [hqt] using hPrimEq
            obtain ⟨_, hs_eq1, hs_eq2⟩ := hCramer2D hDetSecNe hInSec (by ring) husum
            simp only [hL_bool, Bool.false_eq_true, ↓reduceIte] at hs_eq1 hs_eq2
            have ht_zero : t = 0 := by linarith
            exact hp0_trap (by simpa [ht_zero] using hqt)
          · 
            cases hL'_bool : isLeft'
            · 
              have hDetJNe : det2D (Q_at j - p₀) (Q_at (nextIdx j) - p₀) ≠ 0 :=
                ne_of_gt (hSecDet j hj_valid)
              have hInJ : (1 - t) • p₀ + (0 : ℝ) • Q_at j + t • Q_at (nextIdx j) =
                  (lam0' + (1 / 3 : ℝ) * lamC') • p₀ +
                  (if isLeft' then lamE' + (1 / 3 : ℝ) * lamC' else (1 / 3 : ℝ) * lamC') • Q_at j +
                  (if isLeft' then (1 / 3 : ℝ) * lamC' else lamE' + (1 / 3 : ℝ) * lamC') • Q_at (nextIdx j) := by
                rw [← hNextJ] at hqt
                simpa [hqt] using hPrimEq'
              obtain ⟨_, hj_eq1, _⟩ := hCramer2D hDetJNe hInJ (by ring) husum'
              simp only [hL'_bool, Bool.false_eq_true, ↓reduceIte] at hj_eq1
              have hlamC'_zero : lamC' = 0 := by linarith
              have hac'_zero : ac' = 0 := by
                dsimp only [lamC'] at hlamC'_zero
                exact (mul_eq_zero.mp hlamC'_zero).resolve_left hτ_ne
              have hi'_eq : i' = i := by
                dsimp only [i', sec] at hNextJ ⊢
                simp only [hL_bool, ↓reduceIte] at hNextJ
                simp only [hL'_bool, Bool.false_eq_true, ↓reduceIte]
                exact hNextJ
              refine ⟨a0', am', 0, ha0', ham', le_rfl, by linarith, ?_⟩
              have hq_tmp : q_lid = a0' • p₀ + am' • m1Of i' + ac' • secCentroid j := hqlid_eq'
              simpa [hac'_zero, hi'_eq] using hq_tmp
            · 
              have hDetJNe : det2D (Q_at j - p₀) (Q_at (nextIdx j) - p₀) ≠ 0 :=
                ne_of_gt (hSecDet j hj_valid)
              have hInJ : (1 - t) • p₀ + (0 : ℝ) • Q_at j + t • Q_at (nextIdx j) =
                  (lam0' + (1 / 3 : ℝ) * lamC') • p₀ +
                  (if isLeft' then lamE' + (1 / 3 : ℝ) * lamC' else (1 / 3 : ℝ) * lamC') • Q_at j +
                  (if isLeft' then (1 / 3 : ℝ) * lamC' else lamE' + (1 / 3 : ℝ) * lamC') • Q_at (nextIdx j) := by
                rw [← hNextJ] at hqt
                simpa [hqt] using hPrimEq'
              obtain ⟨_, hj_eq1, hj_eq2⟩ := hCramer2D hDetJNe hInJ (by ring) husum'
              simp only [hL'_bool, ↓reduceIte] at hj_eq1 hj_eq2
              have ht_zero : t = 0 := by linarith
              exact hp0_trap (by simpa [ht_zero] using hqt)

    
    obtain ⟨α0, αm, αc, hα0, hαm, hαc, hα_sum, hqlid_trap⟩ := hTrap
    have hProjTrap : lam0 • p₀ + lamE • Q_at i + lamC • secCentroid sec =
        ((1 - τ) + τ * α0 + τ * (1 / 2 - δ_of i) * αm) • p₀ +
        (τ * (1 / 2 + δ_of i) * αm) • Q_at i +
        (τ * αc) • secCentroid sec := by
      rw [← hxProj, hProjRay, hqlid_trap, (hδ_spec i).2]
      ext <;> simp <;> ring
    obtain ⟨_, hlamE_eq, hlamC_eq⟩ := hCramer2D hDetEc hProjTrap hlam_sum
      (by linear_combination τ * hα_sum)
    have hPhi1_eq : (1 / 2 + δ_of i) * (τ - lamC) - lamE = τ * (1 / 2 + δ_of i) * α0 := by
      rw [hlamE_eq, hlamC_eq]
      linear_combination -τ * (1 / 2 + δ_of i) * hα_sum
    have hFac_pos : 0 < τ * (1 / 2 + δ_of i) := mul_pos hτ_pos (hδ_pos_plus i)
    have hPhi1_nonneg : 0 ≤ τ * (1 / 2 + δ_of i) * α0 := mul_nonneg (le_of_lt hFac_pos) hα0

    
    let rim := if isLeft then rimL_of i else rimR_of i
    have hRimLin : ∀ (r : Fin (rim.length - 1)) (γ : ℝ), γ ∈ Set.Icc (0 : ℝ) 1 →
        let S := rim.length - 1
        let s₀ : ℝ := (r.val : ℝ) / (S : ℝ)
        let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S : ℝ)
        Ψ_lid ((1 - γ) • ((1 - s₀) • m1Of i + s₀ • secCentroid sec) +
               γ • ((1 - s₁) • m1Of i + s₁ • secCentroid sec)) =
          (1 - γ) • cut2cFlagPt n h' c₁ δ C'₂ (rim[r.val]'(by have := r.isLt; omega)) +
          γ • cut2cFlagPt n h' c₁ δ C'₂ (rim[r.val + 1]'(by have := r.isLt; omega)) := by
      dsimp only [rim, sec]
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at hAct ⊢
        intro r γ hγ
        let raw_rim_R : List (Finset (Fin n)) :=
          let v := us[i.val]'i.isLt
          if isInt = false ∧ i.val = us.length - 1 then
            cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
          else
            ((cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).take
              ((wChainInt v).length + 1)).reverse
        have hRawEqR : raw_rim_R = rimR_of i := (hrimR_def i).symm
        have hLenEq : raw_rim_R.length = (rimR_of i).length := congrArg List.length hRawEqR
        have hLinR := ((hRimSegs i).1 hAct).2
        have hm_eq : (((p₀.1 + (Q_u.getD i.val p₀).1) / 2), mBotZOf (us[i.val]'i.isLt)) = m1Of i := by
          rw [hQuGetD i]
        have hcR_eq : (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_u.getD ((i.val + us.length - 1) % us.length) p₀ +
            (1 / 3 : ℝ) • Q_u.getD i.val p₀ = secCentroid (prevIdx i) := by
          change (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_u.getD (prevIdx i).val p₀ +
              (1 / 3 : ℝ) • Q_u.getD i.val p₀ = secCentroid (prevIdx i)
          rw [hQuGetD (prevIdx i), hQuGetD i]
          dsimp only [secCentroid]
          rw [hPrevSucc i]
        have hr_raw_lt : r.val < raw_rim_R.length - 1 := by
          have hr_lt : r.val < (rimR_of i).length - 1 := r.isLt
          omega
        have hCall := hLinR ⟨r.val, hr_raw_lt⟩ γ hγ
        dsimp only at hCall
        rw [hm_eq, hcR_eq] at hCall
        change Ψ_lid ((1 - γ) • ((1 - (r.val : ℝ) / ((raw_rim_R.length - 1 : ℕ) : ℝ)) • m1Of i +
              ((r.val : ℝ) / ((raw_rim_R.length - 1 : ℕ) : ℝ)) • secCentroid (prevIdx i)) +
            γ • ((1 - ((r.val + 1 : ℕ) : ℝ) / ((raw_rim_R.length - 1 : ℕ) : ℝ)) • m1Of i +
              (((r.val + 1 : ℕ) : ℝ) / ((raw_rim_R.length - 1 : ℕ) : ℝ)) • secCentroid (prevIdx i))) =
          (1 - γ) • cut2cFlagPt n h' c₁ δ C'₂ (raw_rim_R[r.val]'(by omega)) +
          γ • cut2cFlagPt n h' c₁ δ C'₂ (raw_rim_R[r.val + 1]'(by omega)) at hCall
        have hg0 : raw_rim_R[r.val]'(by omega) = (rimR_of i)[r.val]'(by have := r.isLt; omega) :=
          hListGetElemEq hRawEqR r.val _ _
        have hg1 : raw_rim_R[r.val + 1]'(by omega) = (rimR_of i)[r.val + 1]'(by have := r.isLt; omega) :=
          hListGetElemEq hRawEqR (r.val + 1) _ _
        rw [hg0, hg1, hLenEq] at hCall
        exact hCall
      · simp only [↓reduceIte] at hAct ⊢
        intro r γ hγ
        let raw_rim_L : List (Finset (Fin n)) :=
          let v := us[i.val]'i.isLt
          if isInt = false ∧ i.val = 0 then
            cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
          else
            (cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).drop
              (wChainInt v).length
        have hRawEqL : raw_rim_L = rimL_of i := (hrimL_def i).symm
        have hLenEq : raw_rim_L.length = (rimL_of i).length := congrArg List.length hRawEqL
        have hLinL := ((hRimSegs i).2 hAct).2
        have hm_eq : (((p₀.1 + (Q_u.getD i.val p₀).1) / 2), mBotZOf (us[i.val]'i.isLt)) = m1Of i := by
          rw [hQuGetD i]
        have hcL_eq : (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_u.getD i.val p₀ +
            (1 / 3 : ℝ) • Q_u.getD ((i.val + 1) % us.length) p₀ = secCentroid i := by
          change (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_u.getD i.val p₀ +
              (1 / 3 : ℝ) • Q_u.getD (nextIdx i).val p₀ = secCentroid i
          rw [hQuGetD i, hQuGetD (nextIdx i)]
        have hr_raw_lt : r.val < raw_rim_L.length - 1 := by
          have hr_lt : r.val < (rimL_of i).length - 1 := r.isLt
          omega
        have hCall := hLinL ⟨r.val, hr_raw_lt⟩ γ hγ
        dsimp only at hCall
        rw [hm_eq, hcL_eq] at hCall
        change Ψ_lid ((1 - γ) • ((1 - (r.val : ℝ) / ((raw_rim_L.length - 1 : ℕ) : ℝ)) • m1Of i +
              ((r.val : ℝ) / ((raw_rim_L.length - 1 : ℕ) : ℝ)) • secCentroid i) +
            γ • ((1 - ((r.val + 1 : ℕ) : ℝ) / ((raw_rim_L.length - 1 : ℕ) : ℝ)) • m1Of i +
              (((r.val + 1 : ℕ) : ℝ) / ((raw_rim_L.length - 1 : ℕ) : ℝ)) • secCentroid i)) =
          (1 - γ) • cut2cFlagPt n h' c₁ δ C'₂ (raw_rim_L[r.val]'(by omega)) +
          γ • cut2cFlagPt n h' c₁ δ C'₂ (raw_rim_L[r.val + 1]'(by omega)) at hCall
        have hg0 : raw_rim_L[r.val]'(by omega) = (rimL_of i)[r.val]'(by have := r.isLt; omega) :=
          hListGetElemEq hRawEqL r.val _ _
        have hg1 : raw_rim_L[r.val + 1]'(by omega) = (rimL_of i)[r.val + 1]'(by have := r.isLt; omega) :=
          hListGetElemEq hRawEqL (r.val + 1) _ _
        rw [hg0, hg1, hLenEq] at hCall
        exact hCall

    rw [hIsRecDecomp_def] at hDecomp
    obtain ⟨hRim2, hBase | hRim⟩ := hDecomp
    change 2 ≤ rim.length at hRim2
    · 
      rcases hBase with ⟨bO0, bM0, bC0, bC1, hbO0, hbM0, hbC0, hbC1, hbs, hx1_b, hl0_b, hlE_b, hlC_b, hval⟩
      have hτ_bC1 : τ = bC1 := hx1_b
      have hPhi_base : -(1 / 2 + δ_of i) * bC0 - (1 / 2 : ℝ) * bM0 = τ * (1 / 2 + δ_of i) * α0 := by
        rw [← hPhi1_eq, hlE_b, hlC_b, hτ_bC1]
        ring
      have hd_plus : 0 < 1 / 2 + δ_of i := hδ_pos_plus i
      have hTermC0 : 0 ≤ (1 / 2 + δ_of i) * bC0 := mul_nonneg (le_of_lt hd_plus) hbC0
      have hbM0_0 : bM0 = 0 := by linarith
      have hProdC0_0 : (1 / 2 + δ_of i) * bC0 = 0 := by linarith
      have hbC0_0 : bC0 = 0 := (mul_eq_zero.mp hProdC0_0).resolve_left (ne_of_gt hd_plus)
      have hProdα0_0 : τ * (1 / 2 + δ_of i) * α0 = 0 := by linarith
      have hα0_0 : α0 = 0 := (mul_eq_zero.mp hProdα0_0).resolve_left (ne_of_gt hFac_pos)
      have hlamE_0 : lamE = 0 := by rw [hlE_b, hbM0_0]; ring
      have hαm_0 : αm = 0 := by
        rw [hlamE_0] at hlamE_eq
        exact (mul_eq_zero.mp hlamE_eq.symm).resolve_left (ne_of_gt hFac_pos)
      have hαc_1 : αc = 1 := by linarith
      have hqlid_c : q_lid = secCentroid sec := by
        rw [hqlid_trap, hα0_0, hαm_0, hαc_1]
        simp
      have hbO0_eq : bO0 = 1 - τ := by linarith
      let S := rim.length - 1
      have hS_ge1 : 1 ≤ S := by dsimp only [S]; omega
      let r_last : Fin S := ⟨S - 1, by omega⟩
      have hAtEnd := hRimLin r_last 1 ⟨by norm_num, by norm_num⟩
      dsimp only at hAtEnd
      have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hs1_end : ((r_last.val + 1 : ℕ) : ℝ) / (S : ℝ) = 1 := by
        have h_idx : r_last.val + 1 = S := by dsimp only [r_last]; omega
        rw [h_idx, div_self hS_ne]
      rw [hs1_end] at hAtEnd
      simp only [sub_self, zero_smul, zero_add, one_smul] at hAtEnd
      have hIdxEq : rim[r_last.val + 1]'(by have := r_last.isLt; omega) = rim[S]'(by omega) := by
        have h1 : r_last.val + 1 = S := by dsimp only [r_last]; omega
        simp only [h1]
      rw [hIdxEq] at hAtEnd
      dsimp only [S, rim] at hAtEnd
      rw [hLidPos, hqlid_c, hAtEnd, hval, hbO0_eq, hbM0_0, hbC0_0, ← hτ_bC1]
      simp
    · 
      rcases hRim with ⟨r, bO0, bM0, bQ0, bQ1, hbO0, hbM0, hbQ0, hbQ1, hbs, hx1_b, hx3d, hl0_r, hlE_r, hlC_r, hval⟩
      let S := rim.length - 1
      let s₀ : ℝ := (r.val : ℝ) / (S : ℝ)
      let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S : ℝ)
      have hτ_bQ : τ = bQ0 + bQ1 := hx1_b
      have hPhi_rim : -(1 / 2 : ℝ) * bM0 = τ * (1 / 2 + δ_of i) * α0 := by
        rw [← hPhi1_eq, hlE_r, hlC_r, hτ_bQ]
        ring
      have hbM0_0 : bM0 = 0 := by linarith
      have hbO0_eq : bO0 = 1 - τ := by linarith
      let γ : ℝ := bQ1 / τ
      have hγ0 : 0 ≤ γ := div_nonneg hbQ1 (le_of_lt hτ_pos)
      have hγ1 : γ ≤ 1 := (div_le_one hτ_pos).mpr (by linarith)
      let q₀ : ℝ × ℝ := (1 - s₀) • m1Of i + s₀ • secCentroid sec
      let q₁ : ℝ × ℝ := (1 - s₁) • m1Of i + s₁ • secCentroid sec
      have hProj3d : cut2cProj02 x = (1 - τ) • p₀ + bQ0 • q₀ + bQ1 • q₁ := by
        have hp := congrArg cut2cProj02 hx3d
        rw [hbM0_0, hbO0_eq] at hp
        simp only [O₀, zero_smul, add_zero, hProjAdd, hProjSmul, hColProj] at hp
        exact hp
      have h1γ : 1 - γ = bQ0 / τ := by
        dsimp only [γ]
        field_simp [hτ_ne]
        linarith
      have hqlid_seg : q_lid = (1 - γ) • q₀ + γ • q₁ := by
        rw [h1γ]
        dsimp only [q_lid, γ]
        rw [hProj3d]
        ext <;> simp <;> field_simp [hτ_ne] <;> ring
      have hAtSeg := hRimLin r γ ⟨hγ0, hγ1⟩
      dsimp only [q₀, q₁, s₀, s₁, S] at hqlid_seg
      dsimp only at hAtSeg
      rw [hLidPos, hqlid_seg, hAtSeg, hval, hbO0_eq, hbM0_0]
      dsimp only [rim]
      have hτγ : τ * γ = bQ1 := mul_div_cancel₀ bQ1 hτ_ne
      have hτ1γ : τ * (1 - γ) = bQ0 := by linarith
      ext w_idx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
      linear_combination
        (cut2cFlagPt n h' c₁ δ C'₂ ((if isLeft then rimL_of i else rimR_of i)[r.val]'(by have := r.isLt; omega)) w_idx) * hτ1γ +
        (cut2cFlagPt n h' c₁ δ C'₂ ((if isLeft then rimL_of i else rimR_of i)[r.val + 1]'(by have := r.isLt; omega)) w_idx) * hτγ


theorem cut2cw_lid_affinity_cont_and_tau_eval (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ δ : ℝ)
    (N₂ : ℕ) (p₀ : ℝ × ℝ) (vMap : Fin N₂ → Fin K'.n)
    (us : List (Fin N₂)) (Q_u : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ)
    (tChainInt : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainInt : Fin N₂ → List (Fin K'.n))
    (tChainBdry : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainBdry : Fin N₂ → List (Fin K'.n))
    (u : Fin N₂) (b isInt : Bool)
    (lidTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Φ_star : ℝ × ℝ → (Fin (cut2cSdCard K') → ℝ)) :
    let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
    let D_lid := cut2cwLidSetP0 p₀ us Q_u mBotZOf isInt
    let Ψ_lid : ℝ × ℝ → (Fin K'.n → ℝ) := fun q => cut2cSdWeightedIncl K' h' c₁ δ C'₂ (Φ_star q)
    let wallRecs := cut2cwWallRecords h' c₁ δ C'₂ (vMap u) p₀ vMap us Q_u mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry isInt
    let Ψ_cup := cut2cwCupMap (vMap u) p₀ D_lid Ψ_lid wallRecs
    let cupTets := cut2cwCupTets p₀ lidTris2D wallRecs
    let Cyl_u : Set R3 := {x : R3 | ∃ T ∈ cupTets, x ∈ polyCellSet (tetCell T)}
    0 < δ →
    (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty → ∀ w ∈ zhTetFinset t \ C'₂, 3 * δ ≤ |h' w - c₁|) →
    D_lid = {q : ℝ × ℝ | ∃ d ∈ lidTris2D, q ∈ triHull2D d} →
    (∀ d ∈ lidTris2D,
      (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin (cut2cSdCard K') → ℝ), Set.EqOn Φ_star A (triHull2D d)) ∧
      (∃ f ∈ cut2cLidTris K' h' c₁ vMap u b, Φ_star '' (triHull2D d) ⊆ simplexCarrier (cut2cSdCard K') f)) →
    (∀ T ∈ cupTets,
      0 < tetDet T ∧
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      ∀ x : R3,
        (x ∈ polyCellSet (tetCell T) ↔ ∀ j : Fin 4, 0 ≤ cut2cwTetBary T x j) ∧
        x = cut2cwTetBary T x 0 • T.1 + cut2cwTetBary T x 1 • T.2.1 +
            cut2cwTetBary T x 2 • T.2.2.1 + cut2cwTetBary T x 3 • T.2.2.2) →
    (∀ i : Fin us.length,
      let v := us[i.val]'i.isLt
      let rim_R := if isInt = false ∧ i.val = us.length - 1 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry v) (wChainBdry v)
        else
          ((cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).take
            ((wChainInt v).length + 1)).reverse
      let rim_L := if isInt = false ∧ i.val = 0 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry v) (wChainBdry v)
        else
          (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).drop
            (wChainInt v).length
      ((isInt = true ∨ 0 < i.val) →
        2 ≤ rim_R.length ∧ ∀ s ∈ rim_R, vMap u ∈ s ∧ (s \ C'₂).Nonempty ∧ ∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧
      ((isInt = true ∨ i.val + 1 < us.length) →
        2 ≤ rim_L.length ∧ ∀ s ∈ rim_L, vMap u ∈ s ∧ (s \ C'₂).Nonempty ∧ ∃ t ∈ K'.tets, s ⊆ zhTetFinset t)) →
    (∀ rec ∈ wallRecs, Set.EqOn Ψ_cup (cut2cwTetAffEval rec.1 rec.2) (polyCellSet (tetCell rec.1))) →
    ContinuousOn Ψ_cup Cyl_u ∧
    (∀ T ∈ cupTets,
      (∃ A : R3 →ᵃ[ℝ] (Fin K'.n → ℝ), Set.EqOn Ψ_cup A (polyCellSet (tetCell T))) ∧
      (∀ x ∈ polyCellSet (tetCell T),
        Ψ_cup x = cut2cwTetAffEval T ![Ψ_cup T.1, Ψ_cup T.2.1, Ψ_cup T.2.2.1, Ψ_cup T.2.2.2] x)) ∧
    (∀ x ∈ Cyl_u, cut2cwTauExt h' c₁ δ C'₂ (Ψ_cup x) = x 1) :=
by
  intro C'₂ D_lid Ψ_lid wallRecs Ψ_cup cupTets Cyl_u
    hDeltaPos hThreeDelta hLidCover hLidTri hTetCramer hRimMeta hWallEq
  have hC'₂_def : C'₂ = Finset.univ.image vMap := rfl
  have hΨ_lid_def : Ψ_lid = fun q => cut2cSdWeightedIncl K' h' c₁ δ C'₂ (Φ_star q) := rfl
  have hWallRecs_def : wallRecs = cut2cwWallRecords h' c₁ δ C'₂ (vMap u) p₀ vMap us Q_u mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry isInt := rfl
  have hΨ_cup_def : Ψ_cup = cut2cwCupMap (vMap u) p₀ D_lid Ψ_lid wallRecs := rfl
  have hCupTets_def : cupTets = cut2cwCupTets p₀ lidTris2D wallRecs := rfl
  have hCyl_def : Cyl_u = {x : R3 | ∃ T ∈ cupTets, x ∈ polyCellSet (tetCell T)} := rfl
  clear_value Cyl_u cupTets Ψ_cup wallRecs Ψ_lid D_lid C'₂

  have hMkColPt : ∀ (τ : ℝ) (q : ℝ × ℝ),
      cut2cMkColPt τ q 0 = q.1 ∧ cut2cMkColPt τ q 1 = τ ∧ cut2cMkColPt τ q 2 = q.2 := by
    intro τ q
    simp [cut2cMkColPt, BraidClosure.mkR3]

  have hConv3 : ∀ {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {q₁ q₂ q₃ : ℝ × ℝ},
      q₁ ∈ S → q₂ ∈ S → q₃ ∈ S →
      ∀ {a₁ a₂ a₃ : ℝ}, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → a₁ + a₂ + a₃ = 1 →
      a₁ • q₁ + a₂ • q₂ + a₃ • q₃ ∈ S := by
    intro S hS q₁ q₂ q₃ h₁ h₂ h₃ a₁ a₂ a₃ ha₁ ha₂ ha₃ hsum
    rcases eq_or_lt_of_le (add_nonneg ha₂ ha₃) with h23_zero | h23_pos
    · have ha2_0 : a₂ = 0 := by linarith
      have ha3_0 : a₃ = 0 := by linarith
      have ha1_1 : a₁ = 1 := by linarith
      simpa [ha1_1, ha2_0, ha3_0] using h₁
    · have h23_ne : a₂ + a₃ ≠ 0 := ne_of_gt h23_pos
      have hm : (a₂ / (a₂ + a₃)) • q₂ + (a₃ / (a₂ + a₃)) • q₃ ∈ S :=
        hS h₂ h₃ (div_nonneg ha₂ (le_of_lt h23_pos)) (div_nonneg ha₃ (le_of_lt h23_pos))
          (by field_simp [h23_ne])
      have hcomb : a₁ • q₁ + (a₂ + a₃) • ((a₂ / (a₂ + a₃)) • q₂ + (a₃ / (a₂ + a₃)) • q₃) ∈ S :=
        hS h₁ hm ha₁ (le_of_lt h23_pos) (by linarith)
      have heq : a₁ • q₁ + (a₂ + a₃) • ((a₂ / (a₂ + a₃)) • q₂ + (a₃ / (a₂ + a₃)) • q₃) =
          a₁ • q₁ + a₂ • q₂ + a₃ • q₃ := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h23_ne, mul_div_cancel₀ _ h23_ne, add_assoc]
      rwa [heq] at hcomb

  have hBarySum : ∀ (T : Tet3), 0 < tetDet T → ∀ x : R3,
      cut2cwTetBary T x 0 + cut2cwTetBary T x 1 + cut2cwTetBary T x 2 + cut2cwTetBary T x 3 = 1 := by
    intro T hD x
    have hD_ne : tetDet T ≠ 0 := ne_of_gt hD
    have hNum : tetDet (x, T.2.1, T.2.2.1, T.2.2.2) + tetDet (T.1, x, T.2.2.1, T.2.2.2) +
        tetDet (T.1, T.2.1, x, T.2.2.2) + tetDet (T.1, T.2.1, T.2.2.1, x) = tetDet T := by
      simp only [tetDet, det3Vec, PiLp.sub_apply]
      ring
    change tetDet (x, T.2.1, T.2.2.1, T.2.2.2) / tetDet T +
      tetDet (T.1, x, T.2.2.1, T.2.2.2) / tetDet T +
      tetDet (T.1, T.2.1, x, T.2.2.2) / tetDet T +
      tetDet (T.1, T.2.1, T.2.2.1, x) / tetDet T = 1
    rw [← add_div, ← add_div, ← add_div, hNum, div_self hD_ne]

  have hVertEval : ∀ (T : Tet3), 0 < tetDet T → ∀ (W : Fin 4 → (Fin K'.n → ℝ)),
      cut2cwTetAffEval T W T.1 = W 0 ∧
      cut2cwTetAffEval T W T.2.1 = W 1 ∧
      cut2cwTetAffEval T W T.2.2.1 = W 2 ∧
      cut2cwTetAffEval T W T.2.2.2 = W 3 := by
    intro T hD W
    have hD_ne : tetDet T ≠ 0 := ne_of_gt hD
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hb0 : cut2cwTetBary T T.1 0 = 1 := by
        change tetDet T / tetDet T = 1; exact div_self hD_ne
      have hb1 : cut2cwTetBary T T.1 1 = 0 := by
        change tetDet (T.1, T.1, T.2.2.1, T.2.2.2) / tetDet T = 0
        have h0 : tetDet (T.1, T.1, T.2.2.1, T.2.2.2) = 0 := by
          simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
        rw [h0, zero_div]
      have hb2 : cut2cwTetBary T T.1 2 = 0 := by
        change tetDet (T.1, T.2.1, T.1, T.2.2.2) / tetDet T = 0
        have h0 : tetDet (T.1, T.2.1, T.1, T.2.2.2) = 0 := by
          simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
        rw [h0, zero_div]
      have hb3 : cut2cwTetBary T T.1 3 = 0 := by
        change tetDet (T.1, T.2.1, T.2.2.1, T.1) / tetDet T = 0
        have h0 : tetDet (T.1, T.2.1, T.2.2.1, T.1) = 0 := by
          simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
        rw [h0, zero_div]
      dsimp only [cut2cwTetAffEval]
      rw [Fin.sum_univ_four, hb0, hb1, hb2, hb3]
      simp
    · have hb0 : cut2cwTetBary T T.2.1 0 = 0 := by
        change tetDet (T.2.1, T.2.1, T.2.2.1, T.2.2.2) / tetDet T = 0
        have h0 : tetDet (T.2.1, T.2.1, T.2.2.1, T.2.2.2) = 0 := by
          simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
        rw [h0, zero_div]
      have hb1 : cut2cwTetBary T T.2.1 1 = 1 := by
        change tetDet T / tetDet T = 1; exact div_self hD_ne
      have hb2 : cut2cwTetBary T T.2.1 2 = 0 := by
        change tetDet (T.1, T.2.1, T.2.1, T.2.2.2) / tetDet T = 0
        have h0 : tetDet (T.1, T.2.1, T.2.1, T.2.2.2) = 0 := by
          simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
        rw [h0, zero_div]
      have hb3 : cut2cwTetBary T T.2.1 3 = 0 := by
        change tetDet (T.1, T.2.1, T.2.2.1, T.2.1) / tetDet T = 0
        have h0 : tetDet (T.1, T.2.1, T.2.2.1, T.2.1) = 0 := by
          simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
        rw [h0, zero_div]
      dsimp only [cut2cwTetAffEval]
      rw [Fin.sum_univ_four, hb0, hb1, hb2, hb3]
      simp
    · have hb0 : cut2cwTetBary T T.2.2.1 0 = 0 := by
        change tetDet (T.2.2.1, T.2.1, T.2.2.1, T.2.2.2) / tetDet T = 0
        have h0 : tetDet (T.2.2.1, T.2.1, T.2.2.1, T.2.2.2) = 0 := by
          simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
        rw [h0, zero_div]
      have hb1 : cut2cwTetBary T T.2.2.1 1 = 0 := by
        change tetDet (T.1, T.2.2.1, T.2.2.1, T.2.2.2) / tetDet T = 0
        have h0 : tetDet (T.1, T.2.2.1, T.2.2.1, T.2.2.2) = 0 := by
          simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
        rw [h0, zero_div]
      have hb2 : cut2cwTetBary T T.2.2.1 2 = 1 := by
        change tetDet T / tetDet T = 1; exact div_self hD_ne
      have hb3 : cut2cwTetBary T T.2.2.1 3 = 0 := by
        change tetDet (T.1, T.2.1, T.2.2.1, T.2.2.1) / tetDet T = 0
        have h0 : tetDet (T.1, T.2.1, T.2.2.1, T.2.2.1) = 0 := by
          simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
        rw [h0, zero_div]
      dsimp only [cut2cwTetAffEval]
      rw [Fin.sum_univ_four, hb0, hb1, hb2, hb3]
      simp
    · have hb0 : cut2cwTetBary T T.2.2.2 0 = 0 := by
        change tetDet (T.2.2.2, T.2.1, T.2.2.1, T.2.2.2) / tetDet T = 0
        have h0 : tetDet (T.2.2.2, T.2.1, T.2.2.1, T.2.2.2) = 0 := by
          simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
        rw [h0, zero_div]
      have hb1 : cut2cwTetBary T T.2.2.2 1 = 0 := by
        change tetDet (T.1, T.2.2.2, T.2.2.1, T.2.2.2) / tetDet T = 0
        have h0 : tetDet (T.1, T.2.2.2, T.2.2.1, T.2.2.2) = 0 := by
          simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
        rw [h0, zero_div]
      have hb2 : cut2cwTetBary T T.2.2.2 2 = 0 := by
        change tetDet (T.1, T.2.1, T.2.2.2, T.2.2.2) / tetDet T = 0
        have h0 : tetDet (T.1, T.2.1, T.2.2.2, T.2.2.2) = 0 := by
          simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
        rw [h0, zero_div]
      have hb3 : cut2cwTetBary T T.2.2.2 3 = 1 := by
        change tetDet T / tetDet T = 1; exact div_self hD_ne
      dsimp only [cut2cwTetAffEval]
      rw [Fin.sum_univ_four, hb0, hb1, hb2, hb3]
      simp

  have hAffMapOfTet : ∀ (T : Tet3), 0 < tetDet T → ∀ (W : Fin 4 → (Fin K'.n → ℝ)),
      ∃ A : R3 →ᵃ[ℝ] (Fin K'.n → ℝ), ∀ x : R3, cut2cwTetAffEval T W x = A x := by
    intro T hD W
    let L : R3 →ₗ[ℝ] (Fin K'.n → ℝ) := {
      toFun := fun v =>
        (det3Vec v (T.2.2.1 - T.1) (T.2.2.2 - T.1) / tetDet T) • (W 1 - W 0) +
        (det3Vec (T.2.1 - T.1) v (T.2.2.2 - T.1) / tetDet T) • (W 2 - W 0) +
        (det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) v / tetDet T) • (W 3 - W 0)
      map_add' := fun u_v v_v => by
        ext k
        simp only [det3Vec, PiLp.add_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r v_v => by
        ext k
        simp only [det3Vec, PiLp.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        ring
    }
    let A : R3 →ᵃ[ℝ] (Fin K'.n → ℝ) := {
      toFun := fun x => W 0 + L (x - T.1)
      linear := L
      map_vadd' := fun p v_v => by
        simp only [vadd_eq_add]
        have hsub : v_v + p - T.1 = v_v + (p - T.1) := by abel
        rw [hsub, L.map_add]
        abel
    }
    refine ⟨A, fun x => ?_⟩
    have hb0 : cut2cwTetBary T x 0 =
        1 - cut2cwTetBary T x 1 - cut2cwTetBary T x 2 - cut2cwTetBary T x 3 := by
      linarith [hBarySum T hD x]
    have hb1 : cut2cwTetBary T x 1 = det3Vec (x - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) / tetDet T := rfl
    have hb2 : cut2cwTetBary T x 2 = det3Vec (T.2.1 - T.1) (x - T.1) (T.2.2.2 - T.1) / tetDet T := rfl
    have hb3 : cut2cwTetBary T x 3 = det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (x - T.1) / tetDet T := rfl
    ext k
    change (∑ j : Fin 4, cut2cwTetBary T x j • W j) k = (W 0 + L (x - T.1)) k
    rw [Fin.sum_univ_four, hb0]
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hb1, ← hb2, ← hb3]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

  let tauLin : (Fin K'.n → ℝ) →ₗ[ℝ] ℝ := {
    toFun := cut2cwTauExt h' c₁ δ C'₂
    map_add' := fun x y => by
      simp only [cut2cwTauExt, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      simp only [cut2cwTauExt, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply,
        ← Finset.mul_sum]
  }

  have hvMap_mem : ∀ w : Fin N₂, vMap w ∈ C'₂ := by
    intro w
    rw [hC'₂_def]
    exact Finset.mem_image_of_mem vMap (Finset.mem_univ w)

  have hTauBary : ∀ s : Finset (Fin K'.n), s ⊆ C'₂ →
      tauLin (simpBarycenter K'.n s) = 0 := by
    intro s hs
    change ∑ w ∈ Finset.univ \ C'₂, simpBarycenter K'.n s w * (|h' w - c₁| / δ) = 0
    refine Finset.sum_eq_zero (fun w hw => ?_)
    have hw_not_C2 : w ∉ C'₂ := (Finset.mem_sdiff.mp hw).2
    have hw_not_s : w ∉ s := fun hws => hw_not_C2 (hs hws)
    simp [simpBarycenter, hw_not_s]

  have hTauFlag : ∀ s : Finset (Fin K'.n),
      vMap u ∈ s → (s \ C'₂).Nonempty → (∃ t ∈ K'.tets, s ⊆ zhTetFinset t) →
      tauLin (cut2cFlagPt K'.n h' c₁ δ C'₂ s) = 1 := by
    intro s hu_s hsB_ne ⟨t, ht, hs_sub_t⟩
    let sA := s ∩ C'₂
    let sB := s \ C'₂
    have hu_sA : vMap u ∈ sA := Finset.mem_inter.mpr ⟨hu_s, hvMap_mem u⟩
    have hsA_pos : 0 < sA.card := Finset.Nonempty.card_pos ⟨vMap u, hu_sA⟩
    have hsB_pos : 0 < sB.card := Finset.Nonempty.card_pos hsB_ne
    have hsB_card_ne : sB.card ≠ 0 := ne_of_gt hsB_pos
    have hsA_r_ne : (sA.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hsA_pos)
    have hsB_r_ne : (sB.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsB_card_ne
    have ht_inter_ne : (zhTetFinset t ∩ C'₂).Nonempty :=
      ⟨vMap u, Finset.mem_inter.mpr ⟨hs_sub_t hu_s, hvMap_mem u⟩⟩
    have hDelta_ne : δ ≠ 0 := ne_of_gt hDeltaPos
    have hCross : ∀ u' ∈ sA, ∀ b' ∈ sB,
        tauLin (cut2cCrossPt K'.n h' c₁ δ u' b') = 1 := by
      intro u' hu' b' hb'
      have hu'_C2 : u' ∈ C'₂ := (Finset.mem_inter.mp hu').2
      have hb'_s : b' ∈ s := (Finset.mem_sdiff.mp hb').1
      have hb'_not_C2 : b' ∉ C'₂ := (Finset.mem_sdiff.mp hb').2
      have hb'_t : b' ∈ zhTetFinset t \ C'₂ :=
        Finset.mem_sdiff.mpr ⟨hs_sub_t hb'_s, hb'_not_C2⟩
      have h3d : 3 * δ ≤ |h' b' - c₁| := hThreeDelta t ht ht_inter_ne b' hb'_t
      have hdiff_ne : |h' b' - c₁| ≠ 0 := ne_of_gt (by linarith)
      have hSingleU : tauLin (Pi.single u' (1 : ℝ) : Fin K'.n → ℝ) = 0 := by
        change ∑ w ∈ Finset.univ \ C'₂,
          (Pi.single u' (1 : ℝ) : Fin K'.n → ℝ) w * (|h' w - c₁| / δ) = 0
        refine Finset.sum_eq_zero (fun w hw => ?_)
        have hw_ne : w ≠ u' := fun hEq => (Finset.mem_sdiff.mp hw).2 (hEq ▸ hu'_C2)
        simp [Pi.single_eq_of_ne hw_ne]
      have hSingleB : tauLin (Pi.single b' (1 : ℝ) : Fin K'.n → ℝ) = |h' b' - c₁| / δ := by
        change ∑ w ∈ Finset.univ \ C'₂,
          (Pi.single b' (1 : ℝ) : Fin K'.n → ℝ) w * (|h' w - c₁| / δ) = |h' b' - c₁| / δ
        have hb'_univ : b' ∈ Finset.univ \ C'₂ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ b', hb'_not_C2⟩
        rw [Finset.sum_eq_single b']
        · simp [Pi.single_eq_same]
        · intro w _ hw_ne
          simp [Pi.single_eq_of_ne hw_ne]
        · intro h_abs
          exact False.elim (h_abs hb'_univ)
      dsimp only [cut2cCrossPt]
      rw [tauLin.map_add, tauLin.map_smul, tauLin.map_smul, hSingleU, hSingleB]
      simp only [smul_eq_mul, mul_zero, zero_add]
      field_simp [hdiff_ne, hDelta_ne]
    have hFlag_eq : cut2cFlagPt K'.n h' c₁ δ C'₂ s =
        ((sA.card : ℝ) * (sB.card : ℝ))⁻¹ •
          ∑ u' ∈ sA, ∑ b' ∈ sB, cut2cCrossPt K'.n h' c₁ δ u' b' := by
      dsimp only [cut2cFlagPt, sA, sB]
      rw [if_neg hsB_card_ne]
    rw [hFlag_eq, tauLin.map_smul, map_sum]
    simp only [smul_eq_mul]
    have hSumA : (∑ u' ∈ sA, tauLin (∑ b' ∈ sB, cut2cCrossPt K'.n h' c₁ δ u' b')) =
        (sA.card : ℝ) * (sB.card : ℝ) := by
      calc (∑ u' ∈ sA, tauLin (∑ b' ∈ sB, cut2cCrossPt K'.n h' c₁ δ u' b'))
          = ∑ u' ∈ sA, ∑ b' ∈ sB, tauLin (cut2cCrossPt K'.n h' c₁ δ u' b') := by
            refine Finset.sum_congr rfl (fun u' _ => ?_)
            exact map_sum tauLin _ _
        _ = ∑ u' ∈ sA, ∑ b' ∈ sB, (1 : ℝ) := by
            refine Finset.sum_congr rfl (fun u' hu' => ?_)
            exact Finset.sum_congr rfl (fun b' hb' => hCross u' hu' b' hb')
        _ = (sA.card : ℝ) * (sB.card : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    rw [hSumA]
    field_simp [hsA_r_ne, hsB_r_ne]

  have hTauLidCarrier : ∀ f ∈ cut2cLidTris K' h' c₁ vMap u b,
      ∀ ω ∈ simplexCarrier (cut2cSdCard K') f,
      tauLin (cut2cSdWeightedIncl K' h' c₁ δ C'₂ ω) = 1 := by
    classical
    intro f hf ω hω
    rcases hω with ⟨_, hω_sum, hω_supp⟩
    dsimp only [cut2cLidTris] at hf
    rcases List.mem_map.mp hf with ⟨⟨fl, hfl⟩, _, hf_eq⟩
    have hfl_filt := (Finset.mem_filter.mp hfl).2
    rcases hfl_filt with ⟨_, hu_fl1, ⟨w_b, hw_b_mem, _⟩, hsub12, hsub23, ⟨t, ht, hfl3_eq⟩⟩
    have hsub12' : fl.1 ⊆ fl.2.1 := subset_of_ssubset hsub12
    have hsub23' : fl.2.1 ⊆ fl.2.2 := subset_of_ssubset hsub23
    have hsub13' : fl.1 ⊆ fl.2.2 := Finset.Subset.trans hsub12' hsub23'
    have hw_b_sdiff : w_b ∈ fl.1 \ C'₂ := by rwa [hC'₂_def]
    have hFlSimp : ∀ s : Finset (Fin K'.n), fl.1 ⊆ s → s ⊆ fl.2.2 →
        tauLin (cut2cFlagPt K'.n h' c₁ δ C'₂ s) = 1 := by
      intro s hs_lo hs_hi
      refine hTauFlag s (hs_lo hu_fl1)
        ⟨w_b, Finset.sdiff_subset_sdiff hs_lo Finset.Subset.rfl hw_b_sdiff⟩
        ⟨t, ht, hfl3_eq ▸ hs_hi⟩
    have hj_tau : ∀ j ∈ f,
        tauLin (cut2cFlagPt K'.n h' c₁ δ C'₂ ((cut2cSdEquiv K').symm j).1) = 1 := by
      intro j hj
      rw [← hf_eq] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · rw [Equiv.symm_apply_apply]
        exact hFlSimp fl.1 Finset.Subset.rfl hsub13'
      · rw [Equiv.symm_apply_apply]
        exact hFlSimp fl.2.1 hsub12' hsub23'
      · rw [Equiv.symm_apply_apply]
        exact hFlSimp fl.2.2 hsub13' Finset.Subset.rfl
    dsimp only [cut2cSdWeightedIncl, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    have hterm : ∀ j : Fin (cut2cSdCard K'),
        tauLin (ω j • cut2cFlagPt K'.n h' c₁ δ C'₂ ((cut2cSdEquiv K').symm j).1) = ω j := by
      intro j
      rw [tauLin.map_smul, smul_eq_mul]
      by_cases hj : j ∈ f
      · rw [hj_tau j hj, mul_one]
      · rw [hω_supp j hj, zero_mul]
    calc (∑ j : Fin (cut2cSdCard K'),
          tauLin (ω j • cut2cFlagPt K'.n h' c₁ δ C'₂ ((cut2cSdEquiv K').symm j).1))
        = ∑ j : Fin (cut2cSdCard K'), ω j := Finset.sum_congr rfl (fun j _ => hterm j)
      _ = 1 := hω_sum

  have hSub_u : ({vMap u} : Finset (Fin K'.n)) ⊆ C'₂ := by
    intro z hz
    rw [Finset.mem_singleton.mp hz]
    exact hvMap_mem u
  have hSub_uv : ∀ v : Fin N₂, ({vMap u, vMap v} : Finset (Fin K'.n)) ⊆ C'₂ := by
    intro v z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hvMap_mem u
    · exact hvMap_mem v
  have hSub_uvy : ∀ v y : Fin N₂, ({vMap u, vMap v, vMap y} : Finset (Fin K'.n)) ⊆ C'₂ := by
    intro v y z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hvMap_mem u
    · exact hvMap_mem v
    · exact hvMap_mem y
  have hTauBu : tauLin (simpBarycenter K'.n {vMap u}) = 0 := hTauBary _ hSub_u

  have hTauWallRecs : ∀ rec ∈ wallRecs,
      tauLin (rec.2 0) = rec.1.1 1 ∧
      tauLin (rec.2 1) = rec.1.2.1 1 ∧
      tauLin (rec.2 2) = rec.1.2.2.1 1 ∧
      tauLin (rec.2 3) = rec.1.2.2.2 1 := by
    intro rec hrec
    rw [hWallRecs_def] at hrec
    dsimp only [cut2cwWallRecords] at hrec
    rcases List.mem_flatMap.mp hrec with ⟨i, _, hrec_i⟩
    rcases List.mem_append.mp hrec_i with hrec_R | hrec_L
    · by_cases hActR : isInt = true ∨ 0 < i.val
      · rw [if_pos hActR] at hrec_R
        obtain ⟨hLenR, hMemR⟩ := (hRimMeta i).1 hActR
        set rim_R : List (Finset (Fin K'.n)) :=
          if isInt = false ∧ i.val = us.length - 1 then
            cut2cBdryEdgeRimSimps (vMap u) (vMap (us[i.val]'i.isLt))
              (tChainBdry (us[i.val]'i.isLt)) (wChainBdry (us[i.val]'i.isLt))
          else
            ((cut2cIntEdgeRimSimps (vMap u) (vMap (us[i.val]'i.isLt))
              (tChainInt (us[i.val]'i.isLt)) (wChainInt (us[i.val]'i.isLt))).take
              ((wChainInt (us[i.val]'i.isLt)).length + 1)).reverse
        have hneR : rim_R ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hLastMemR : ∀ d_def : Finset (Fin K'.n), rim_R.getLastD d_def ∈ rim_R := by
          intro d_def
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hneR]
          exact List.getLast_mem hneR
        rcases List.mem_cons.mp hrec_R with rfl | hrec_R_map
        · obtain ⟨hu_L, hsB_L, ht_L⟩ := hMemR _ (hLastMemR _)
          refine ⟨?_, ?_, ?_, ?_⟩
          · simpa [(hMkColPt _ _).2.1] using hTauBu
          · simpa [(hMkColPt _ _).2.1] using hTauBary _ (hSub_uv _)
          · simpa [(hMkColPt _ _).2.1] using hTauBary _ (hSub_uvy _ _)
          · simpa [(hMkColPt _ _).2.1] using hTauFlag _ hu_L hsB_L ht_L
        · rcases List.mem_map.mp hrec_R_map with ⟨r, _, rfl⟩
          obtain ⟨hu_r0, hsB_r0, ht_r0⟩ := hMemR _ (List.getElem_mem _)
          obtain ⟨hu_r1, hsB_r1, ht_r1⟩ := hMemR _ (List.getElem_mem _)
          refine ⟨?_, ?_, ?_, ?_⟩
          · simpa [(hMkColPt _ _).2.1] using hTauBu
          · simpa [(hMkColPt _ _).2.1] using hTauBary _ (hSub_uv _)
          · simpa [(hMkColPt _ _).2.1] using hTauFlag _ hu_r1 hsB_r1 ht_r1
          · simpa [(hMkColPt _ _).2.1] using hTauFlag _ hu_r0 hsB_r0 ht_r0
      · rw [if_neg hActR] at hrec_R
        cases hrec_R
    · by_cases hActL : isInt = true ∨ i.val + 1 < us.length
      · rw [if_pos hActL] at hrec_L
        obtain ⟨hLenL, hMemL⟩ := (hRimMeta i).2 hActL
        set rim_L : List (Finset (Fin K'.n)) :=
          if isInt = false ∧ i.val = 0 then
            cut2cBdryEdgeRimSimps (vMap u) (vMap (us[i.val]'i.isLt))
              (tChainBdry (us[i.val]'i.isLt)) (wChainBdry (us[i.val]'i.isLt))
          else
            (cut2cIntEdgeRimSimps (vMap u) (vMap (us[i.val]'i.isLt))
              (tChainInt (us[i.val]'i.isLt)) (wChainInt (us[i.val]'i.isLt))).drop
              (wChainInt (us[i.val]'i.isLt)).length
        have hneL : rim_L ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hLastMemL : ∀ d_def : Finset (Fin K'.n), rim_L.getLastD d_def ∈ rim_L := by
          intro d_def
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hneL]
          exact List.getLast_mem hneL
        rcases List.mem_cons.mp hrec_L with rfl | hrec_L_map
        · obtain ⟨hu_L, hsB_L, ht_L⟩ := hMemL _ (hLastMemL _)
          refine ⟨?_, ?_, ?_, ?_⟩
          · simpa [(hMkColPt _ _).2.1] using hTauBu
          · simpa [(hMkColPt _ _).2.1] using hTauBary _ (hSub_uv _)
          · simpa [(hMkColPt _ _).2.1] using hTauFlag _ hu_L hsB_L ht_L
          · simpa [(hMkColPt _ _).2.1] using hTauBary _ (hSub_uvy _ _)
        · rcases List.mem_map.mp hrec_L_map with ⟨r, _, rfl⟩
          obtain ⟨hu_r0, hsB_r0, ht_r0⟩ := hMemL _ (List.getElem_mem _)
          obtain ⟨hu_r1, hsB_r1, ht_r1⟩ := hMemL _ (List.getElem_mem _)
          refine ⟨?_, ?_, ?_, ?_⟩
          · simpa [(hMkColPt _ _).2.1] using hTauBu
          · simpa [(hMkColPt _ _).2.1] using hTauBary _ (hSub_uv _)
          · simpa [(hMkColPt _ _).2.1] using hTauFlag _ hu_r0 hsB_r0 ht_r0
          · simpa [(hMkColPt _ _).2.1] using hTauFlag _ hu_r1 hsB_r1 ht_r1
      · rw [if_neg hActL] at hrec_L
        cases hrec_L

  
  have hAllTets : ∀ T ∈ cupTets,
      ∃ W : Fin 4 → (Fin K'.n → ℝ),
        Set.EqOn Ψ_cup (cut2cwTetAffEval T W) (polyCellSet (tetCell T)) ∧
        tauLin (W 0) = T.1 1 ∧
        tauLin (W 1) = T.2.1 1 ∧
        tauLin (W 2) = T.2.2.1 1 ∧
        tauLin (W 3) = T.2.2.2 1 := by
    intro T hT
    have hT' : T ∈ cut2cwCupTets p₀ lidTris2D wallRecs := hCupTets_def ▸ hT
    dsimp only [cut2cwCupTets] at hT'
    rcases List.mem_append.mp hT' with hT_lid | hT_wall
    · rcases List.mem_map.mp hT_lid with ⟨d, hd, rfl⟩
      let O₀ : R3 := cut2cMkColPt 0 p₀
      let T_d : Tet3 := (O₀, cut2cMkColPt 1 d.1, cut2cMkColPt 1 d.2.2, cut2cMkColPt 1 d.2.1)
      let W_d : Fin 4 → (Fin K'.n → ℝ) :=
        ![simpBarycenter K'.n {vMap u}, Ψ_lid d.1, Ψ_lid d.2.2, Ψ_lid d.2.1]
      have hd1_mem : d.1 ∈ triHull2D d :=
        subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)) (by simp)
      have hd21_mem : d.2.1 ∈ triHull2D d :=
        subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)) (by simp)
      have hd22_mem : d.2.2 ∈ triHull2D d :=
        subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)) (by simp)
      have hd_sub_D : triHull2D d ⊆ D_lid := by
        intro q hq
        rw [hLidCover]
        exact ⟨d, hd, hq⟩
      obtain ⟨⟨A₀, hA₀_eq⟩, ⟨f_lid, hf_lid_mem, hf_lid_sub⟩⟩ := hLidTri d hd
      let B_d : (ℝ × ℝ) →ᵃ[ℝ] (Fin K'.n → ℝ) :=
        (cut2cSdWeightedIncl K' h' c₁ δ C'₂).toAffineMap.comp A₀
      have hΨ_lid_Bd : ∀ q ∈ triHull2D d, Ψ_lid q = B_d q := by
        intro q hq
        rw [hΨ_lid_def]
        dsimp only
        rw [hA₀_eq hq]
        rfl
      have hBd_decomp : ∀ q : ℝ × ℝ, B_d q = B_d.linear q + B_d 0 := by
        intro q
        simpa only [vadd_eq_add, add_zero] using B_d.map_vadd (0 : ℝ × ℝ) q
      obtain ⟨hDet_Td, _, hBary_Td⟩ := hTetCramer T_d hT
      refine ⟨W_d, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hb_nonneg : ∀ j : Fin 4, 0 ≤ cut2cwTetBary T_d x j := (hBary_Td x).1.mp hx
        have hx_comb : x = cut2cwTetBary T_d x 0 • T_d.1 + cut2cwTetBary T_d x 1 • T_d.2.1 +
            cut2cwTetBary T_d x 2 • T_d.2.2.1 + cut2cwTetBary T_d x 3 • T_d.2.2.2 :=
          (hBary_Td x).2
        let b₀ := cut2cwTetBary T_d x 0
        let b₁ := cut2cwTetBary T_d x 1
        let b₂ := cut2cwTetBary T_d x 2
        let b₃ := cut2cwTetBary T_d x 3
        have hb0_nn : 0 ≤ b₀ := hb_nonneg 0
        have hb1_nn : 0 ≤ b₁ := hb_nonneg 1
        have hb2_nn : 0 ≤ b₂ := hb_nonneg 2
        have hb3_nn : 0 ≤ b₃ := hb_nonneg 3
        have hb_sum : b₀ + b₁ + b₂ + b₃ = 1 := hBarySum T_d hDet_Td x
        have hx0 : x 0 = b₀ * p₀.1 + b₁ * d.1.1 + b₂ * d.2.2.1 + b₃ * d.2.1.1 := by
          have h0 := congrArg (fun z : R3 => z 0) hx_comb
          simp only [T_d, O₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            (hMkColPt _ _).1] at h0
          exact h0
        have hx1 : x 1 = b₁ + b₂ + b₃ := by
          have h1 := congrArg (fun z : R3 => z 1) hx_comb
          simp only [T_d, O₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            (hMkColPt _ _).2.1] at h1
          linarith
        have hx2 : x 2 = b₀ * p₀.2 + b₁ * d.1.2 + b₂ * d.2.2.2 + b₃ * d.2.1.2 := by
          have h2 := congrArg (fun z : R3 => z 2) hx_comb
          simp only [T_d, O₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            (hMkColPt _ _).2.2] at h2
          exact h2
        have hx1_Icc : x 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        rcases eq_or_lt_of_le hx1_Icc.1 with hx1_zero | hx1_pos
        · have hx1_0 : x 1 = 0 := hx1_zero.symm
          have hb1_0 : b₁ = 0 := by linarith
          have hb2_0 : b₂ = 0 := by linarith
          have hb3_0 : b₃ = 0 := by linarith
          have hb0_1 : b₀ = 1 := by linarith
          have hproj : cut2cProj02 x = p₀ := by
            ext
            · change x 0 = p₀.1; rw [hx0, hb0_1, hb1_0, hb2_0, hb3_0]; ring
            · change x 2 = p₀.2; rw [hx2, hb0_1, hb1_0, hb2_0, hb3_0]; ring
          have hx_cone : x ∈ cut2cwLidConeSet p₀ D_lid :=
            ⟨hx1_Icc, Or.inl ⟨hx1_0, hproj⟩⟩
          rw [hΨ_cup_def]
          dsimp only [cut2cwCupMap]
          rw [if_pos hx_cone]
          dsimp only [cut2cwLidEval]
          rw [if_pos (le_of_eq hx1_0)]
          change simpBarycenter K'.n {vMap u} = ∑ j : Fin 4, cut2cwTetBary T_d x j • W_d j
          rw [Fin.sum_univ_four]
          change simpBarycenter K'.n {vMap u} =
            b₀ • simpBarycenter K'.n {vMap u} + b₁ • Ψ_lid d.1 + b₂ • Ψ_lid d.2.2 + b₃ • Ψ_lid d.2.1
          rw [hb0_1, hb1_0, hb2_0, hb3_0]
          simp
        · let τ : ℝ := x 1
          have hτ_pos : 0 < τ := hx1_pos
          have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
          have hτ_eq : τ = b₁ + b₂ + b₃ := hx1
          have hb0_eq : b₀ = 1 - τ := by linarith
          let q_lid : ℝ × ℝ := p₀ + τ⁻¹ • (cut2cProj02 x - p₀)
          have hq_eq : q_lid = (b₁ / τ) • d.1 + (b₂ / τ) • d.2.2 + (b₃ / τ) • d.2.1 := by
            ext
            · change p₀.1 + τ⁻¹ * (x 0 - p₀.1) = (b₁ / τ) * d.1.1 + (b₂ / τ) * d.2.2.1 + (b₃ / τ) * d.2.1.1
              rw [hx0, hb0_eq]
              field_simp [hτ_ne]
              ring
            · change p₀.2 + τ⁻¹ * (x 2 - p₀.2) = (b₁ / τ) * d.1.2 + (b₂ / τ) * d.2.2.2 + (b₃ / τ) * d.2.1.2
              rw [hx2, hb0_eq]
              field_simp [hτ_ne]
              ring
          have hq_in_tri : q_lid ∈ triHull2D d := by
            rw [hq_eq]
            exact hConv3 (convex_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)))
              hd1_mem hd22_mem hd21_mem
              (div_nonneg hb1_nn (le_of_lt hτ_pos))
              (div_nonneg hb2_nn (le_of_lt hτ_pos))
              (div_nonneg hb3_nn (le_of_lt hτ_pos))
              (by rw [← add_div, ← add_div, ← hτ_eq, div_self hτ_ne])
          have hx_cone : x ∈ cut2cwLidConeSet p₀ D_lid :=
            ⟨hx1_Icc, Or.inr ⟨hτ_pos, hd_sub_D hq_in_tri⟩⟩
          rw [hΨ_cup_def]
          dsimp only [cut2cwCupMap]
          rw [if_pos hx_cone]
          dsimp only [cut2cwLidEval]
          rw [if_neg (not_le_of_gt hτ_pos)]
          change (1 - τ) • simpBarycenter K'.n {vMap u} + τ • Ψ_lid q_lid =
            ∑ j : Fin 4, cut2cwTetBary T_d x j • W_d j
          rw [Fin.sum_univ_four]
          change (1 - τ) • simpBarycenter K'.n {vMap u} + τ • Ψ_lid q_lid =
            b₀ • simpBarycenter K'.n {vMap u} + b₁ • Ψ_lid d.1 + b₂ • Ψ_lid d.2.2 + b₃ • Ψ_lid d.2.1
          rw [hΨ_lid_Bd q_lid hq_in_tri, hΨ_lid_Bd d.1 hd1_mem,
              hΨ_lid_Bd d.2.2 hd22_mem, hΨ_lid_Bd d.2.1 hd21_mem]
          have hLin_q : B_d q_lid = (b₁ / τ) • B_d.linear d.1 +
              (b₂ / τ) • B_d.linear d.2.2 + (b₃ / τ) • B_d.linear d.2.1 + B_d 0 := by
            rw [hBd_decomp q_lid, hq_eq, B_d.linear.map_add, B_d.linear.map_add,
                B_d.linear.map_smul, B_d.linear.map_smul, B_d.linear.map_smul]
          rw [hLin_q, hBd_decomp d.1, hBd_decomp d.2.2, hBd_decomp d.2.1, hb0_eq]
          ext k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
              mul_div_cancel₀ _ hτ_ne, mul_div_cancel₀ _ hτ_ne, mul_div_cancel₀ _ hτ_ne]
          rw [hτ_eq]
          ring
      · simpa [W_d, T_d, O₀, (hMkColPt _ _).2.1] using hTauBu
      · have hω1 : Φ_star d.1 ∈ simplexCarrier (cut2cSdCard K') f_lid :=
          hf_lid_sub (Set.mem_image_of_mem _ hd1_mem)
        rw [show W_d 1 = cut2cSdWeightedIncl K' h' c₁ δ C'₂ (Φ_star d.1) by
          change Ψ_lid d.1 = _; rw [hΨ_lid_def]]
        simpa [T_d, (hMkColPt _ _).2.1] using hTauLidCarrier f_lid hf_lid_mem _ hω1
      · have hω22 : Φ_star d.2.2 ∈ simplexCarrier (cut2cSdCard K') f_lid :=
          hf_lid_sub (Set.mem_image_of_mem _ hd22_mem)
        rw [show W_d 2 = cut2cSdWeightedIncl K' h' c₁ δ C'₂ (Φ_star d.2.2) by
          change Ψ_lid d.2.2 = _; rw [hΨ_lid_def]]
        simpa [T_d, (hMkColPt _ _).2.1] using hTauLidCarrier f_lid hf_lid_mem _ hω22
      · have hω21 : Φ_star d.2.1 ∈ simplexCarrier (cut2cSdCard K') f_lid :=
          hf_lid_sub (Set.mem_image_of_mem _ hd21_mem)
        rw [show W_d 3 = cut2cSdWeightedIncl K' h' c₁ δ C'₂ (Φ_star d.2.1) by
          change Ψ_lid d.2.1 = _; rw [hΨ_lid_def]]
        simpa [T_d, (hMkColPt _ _).2.1] using hTauLidCarrier f_lid hf_lid_mem _ hω21
    · rcases List.mem_map.mp hT_wall with ⟨rec, hrec, rfl⟩
      obtain ⟨ht0, ht1, ht2, ht3⟩ := hTauWallRecs rec hrec
      exact ⟨rec.2, hWallEq rec hrec, ht0, ht1, ht2, ht3⟩

  have hAffAndBary : ∀ T ∈ cupTets,
      (∃ A : R3 →ᵃ[ℝ] (Fin K'.n → ℝ), Set.EqOn Ψ_cup A (polyCellSet (tetCell T))) ∧
      (∀ x ∈ polyCellSet (tetCell T),
        Ψ_cup x = cut2cwTetAffEval T ![Ψ_cup T.1, Ψ_cup T.2.1, Ψ_cup T.2.2.1, Ψ_cup T.2.2.2] x) := by
    intro T hT
    obtain ⟨W, hEqW, _, _, _, _⟩ := hAllTets T hT
    obtain ⟨hDetT, hConvT, _⟩ := hTetCramer T hT
    obtain ⟨A, hA_all⟩ := hAffMapOfTet T hDetT W
    obtain ⟨hv0, hv1, hv2, hv3⟩ := hVertEval T hDetT W
    have hT0_mem : T.1 ∈ polyCellSet (tetCell T) := by
      rw [hConvT]; exact subset_convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) (by simp)
    have hT1_mem : T.2.1 ∈ polyCellSet (tetCell T) := by
      rw [hConvT]; exact subset_convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) (by simp)
    have hT2_mem : T.2.2.1 ∈ polyCellSet (tetCell T) := by
      rw [hConvT]; exact subset_convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) (by simp)
    have hT3_mem : T.2.2.2 ∈ polyCellSet (tetCell T) := by
      rw [hConvT]; exact subset_convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) (by simp)
    have hW_eq : ![Ψ_cup T.1, Ψ_cup T.2.1, Ψ_cup T.2.2.1, Ψ_cup T.2.2.2] = W := by
      ext j k
      fin_cases j
      · change Ψ_cup T.1 k = W 0 k; rw [hEqW hT0_mem, hv0]
      · change Ψ_cup T.2.1 k = W 1 k; rw [hEqW hT1_mem, hv1]
      · change Ψ_cup T.2.2.1 k = W 2 k; rw [hEqW hT2_mem, hv2]
      · change Ψ_cup T.2.2.2 k = W 3 k; rw [hEqW hT3_mem, hv3]
    refine ⟨⟨A, fun x hx => (hEqW hx).trans (hA_all x)⟩, ?_⟩
    intro x hx
    rw [hW_eq]
    exact hEqW hx

  have hPolyClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
      ext x
      simp [polyCellSet]
    rw [hEq]
    exact isClosed_biInter (fun p _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const)

  have hListCont : ∀ L : List Tet3,
      (∀ T ∈ L, ContinuousOn Ψ_cup (polyCellSet (tetCell T))) →
      IsClosed {x : R3 | ∃ T ∈ L, x ∈ polyCellSet (tetCell T)} ∧
      ContinuousOn Ψ_cup {x : R3 | ∃ T ∈ L, x ∈ polyCellSet (tetCell T)} := by
    intro L
    induction L with
    | nil =>
      intro _
      have hEmpty : {x : R3 | ∃ T ∈ ([] : List Tet3), x ∈ polyCellSet (tetCell T)} = ∅ := by
        ext x; simp
      rw [hEmpty]
      exact ⟨isClosed_empty, continuousOn_empty Ψ_cup⟩
    | cons T₀ rest ih =>
      intro hL
      obtain ⟨hClosed_rest, hCont_rest⟩ := ih (fun T hT => hL T (by simp [hT]))
      have hCont_T0 : ContinuousOn Ψ_cup (polyCellSet (tetCell T₀)) := hL T₀ (by simp)
      have hClosed_T0 : IsClosed (polyCellSet (tetCell T₀)) := hPolyClosed (tetCell T₀)
      have hUnion : {x : R3 | ∃ T ∈ T₀ :: rest, x ∈ polyCellSet (tetCell T)} =
          polyCellSet (tetCell T₀) ∪ {x : R3 | ∃ T ∈ rest, x ∈ polyCellSet (tetCell T)} := by
        ext x; simp [List.mem_cons, exists_eq_or_imp]
      rw [hUnion]
      exact ⟨hClosed_T0.union hClosed_rest,
        hCont_T0.union_of_isClosed hCont_rest hClosed_T0 hClosed_rest⟩

  have hCont : ContinuousOn Ψ_cup Cyl_u := by
    rw [hCyl_def]
    refine (hListCont cupTets (fun T hT => ?_)).2
    obtain ⟨A, hEqA⟩ := (hAffAndBary T hT).1
    exact A.continuous_of_finiteDimensional.continuousOn.congr hEqA

  have hTauEq : ∀ x ∈ Cyl_u, cut2cwTauExt h' c₁ δ C'₂ (Ψ_cup x) = x 1 := by
    intro x hx
    rw [hCyl_def] at hx
    rcases hx with ⟨T, hT, hxT⟩
    obtain ⟨W, hEqW, ht0, ht1, ht2, ht3⟩ := hAllTets T hT
    have hx_comb : x = cut2cwTetBary T x 0 • T.1 + cut2cwTetBary T x 1 • T.2.1 +
        cut2cwTetBary T x 2 • T.2.2.1 + cut2cwTetBary T x 3 • T.2.2.2 :=
      ((hTetCramer T hT).2.2 x).2
    have hx1_comb : x 1 = cut2cwTetBary T x 0 * T.1 1 + cut2cwTetBary T x 1 * T.2.1 1 +
        cut2cwTetBary T x 2 * T.2.2.1 1 + cut2cwTetBary T x 3 * T.2.2.2 1 := by
      have h1 := congrArg (fun z : R3 => z 1) hx_comb
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
      exact h1
    change tauLin (Ψ_cup x) = x 1
    rw [hEqW hxT]
    dsimp only [cut2cwTetAffEval]
    rw [Fin.sum_univ_four, tauLin.map_add, tauLin.map_add, tauLin.map_add,
        tauLin.map_smul, tauLin.map_smul, tauLin.map_smul, tauLin.map_smul]
    simp only [smul_eq_mul, ht0, ht1, ht2, ht3]
    exact hx1_comb.symm

  exact ⟨hCont, hAffAndBary, hTauEq⟩

