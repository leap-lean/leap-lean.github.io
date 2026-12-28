import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part155

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem clamped_miter_outer_and_band_simplicity : ∀ (C_dom C_tgt : List (ℝ × ℝ)) (δ r_clear : ℝ),
      5 ≤ C_dom.length →
      C_tgt.length = C_dom.length →
      0 < δ → 0 < r_clear → r_clear ≤ δ / 2 →
      IsSimplePoly2D C_dom → IsSimplePoly2D C_tgt →
      (∀ (h0 : 0 < C_dom.length) (h1 : 1 < C_dom.length)
         (hM2 : C_dom.length - 2 < C_dom.length) (hM1 : C_dom.length - 1 < C_dom.length)
         (h0t : 0 < C_tgt.length) (hM1t : C_tgt.length - 1 < C_tgt.length),
        let M := C_dom.length
        let v₀ := C_dom[0]'h0
        let v₁ := C_dom[1]'h1
        let v_pen := C_dom[M - 2]'hM2
        let v_last := C_dom[M - 1]'hM1
        v₀.1 = -2 * δ ∧ v₁.1 = 0 ∧ v_pen.1 = 0 ∧ v_last.1 = -2 * δ ∧
        v₀.2 < v_last.2 ∧ v₁.2 < v_pen.2 ∧
        (∀ m : Fin M, m.val ≠ 0 → m.val ≠ M - 1 → 0 ≤ (C_dom[m.val]'m.isLt).1) ∧
        C_tgt[0]'h0t = v₀ ∧ C_tgt[C_tgt.length - 1]'hM1t = v_last ∧
        (∀ z ∈ jordanDisk2D C_tgt,
          z.1 ≤ -δ ∧
          0 ≤ det2D (v₁ - v₀) (z - v₀) ∧
          0 ≤ det2D (v_last - v_pen) (z - v_pen) ∧
          (-2 * δ = z.1 → z ∈ segment ℝ v₀ v_last))) →
      ∃ ε : ℝ, 0 < ε ∧
        let P_out := cmOuterPoly C_dom ε
        let M := C_dom.length
        IsSimplePoly2D P_out ∧
        IsSimplePoly2D (P_out ++ C_dom.reverse) ∧
        IsSimplePoly2D (P_out ++ C_tgt.reverse) ∧
        (∀ (h0p : 0 < P_out.length) (hLp : P_out.length - 1 < P_out.length)
           (h0c : 0 < C_dom.length) (hLc : C_dom.length - 1 < C_dom.length),
          (P_out[0]'h0p).1 = -2 * δ ∧
          (P_out[P_out.length - 1]'hLp).1 = -2 * δ ∧
          (P_out[0]'h0p).2 < (C_dom[0]'h0c).2 ∧
          (C_dom[C_dom.length - 1]'hLc).2 < (P_out[P_out.length - 1]'hLp).2 ∧
          (∀ m : Fin P_out.length, m.val ≠ 0 → m.val ≠ P_out.length - 1 →
            -2 * δ < (P_out[m.val]'m.isLt).1)) ∧
        (∀ p ∈ polyEdgeSet2D (P_out ++ C_tgt.reverse) \ cmOpenChainSet C_tgt,
          p ∉ jordanDisk2D C_tgt) ∧
        (∀ (h0c : 0 < C_dom.length) (hLc : C_dom.length - 1 < C_dom.length),
          ∀ p ∈ cmOpenChainSet C_dom,
            p = C_dom[0]'h0c ∨ p = C_dom[C_dom.length - 1]'hLc ∨ p ∉ polyEdgeSet2D P_out) ∧
        (∀ m : Fin (M - 1),
          let v_m := C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _))
          let v_m1 := C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt)
          let w_m := P_out[m.val]'(by
            simp only [P_out, cmOuterPoly, List.length_ofFn]
            exact Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _))
          let w_m1 := P_out[m.val + 1]'(by
            simp only [P_out, cmOuterPoly, List.length_ofFn]
            exact Nat.add_lt_of_lt_sub m.isLt)
          0 < det2D (w_m - v_m) (w_m1 - v_m) ∧
          0 < det2D (w_m1 - v_m) (v_m1 - v_m) ∧
          ∀ p ∈ triHull2D (v_m, w_m, w_m1) ∪ triHull2D (v_m, w_m1, v_m1),
            -2 * δ ≤ p.1 ∧ ∃ q ∈ segment ℝ v_m v_m1, ‖p - q‖ ≤ r_clear) :=
by
  intro C_dom C_tgt δ r_clear hLen5 hLenEq hδ hr_pos _hr_le hSimpleDom hSimpleTgt hGeom
  have hGetEq : ∀ (L : List (ℝ × ℝ)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro _ _ _ _ _ rfl; rfl
  let M : ℕ := C_dom.length
  have hM_def : M = C_dom.length := rfl
  have hM5 : 5 ≤ M := hLen5
  have h0_dom : 0 < M := by omega
  have h1_dom : 1 < M := by omega
  have hM2_dom : M - 2 < M := by omega
  have hM1_dom : M - 1 < M := by omega
  have h0_tgt : 0 < C_tgt.length := by omega
  have hM1_tgt : C_tgt.length - 1 < C_tgt.length := by omega
  obtain ⟨hv0_x, hv1_x, hvpen_x, hvlast_x, hv0_lt_vlast, _hv1_lt_vpen,
      hInt_nonneg, hCtgt_0, hCtgt_last, hDiskTgt⟩ :=
    hGeom h0_dom h1_dom hM2_dom hM1_dom h0_tgt hM1_tgt

  let u : ℕ → ℝ × ℝ := cmMiterVec C_dom
  let d : Fin (M - 1) → ℝ × ℝ := fun m =>
    C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt) -
      C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _))
  let V_seg : Fin (M - 1) → Set (ℝ × ℝ) := fun m =>
    segment ℝ (C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)))
      (C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt))

  have mem_seg_iff : ∀ a b p : ℝ × ℝ,
      p ∈ segment ℝ a b ↔ ∃ α ∈ Set.Icc (0 : ℝ) 1, p = (1 - α) • a + α • b := by
    intro a b p
    rw [segment_eq_image]
    constructor
    · rintro ⟨α, hα, rfl⟩; exact ⟨α, hα, rfl⟩
    · rintro ⟨α, hα, rfl⟩; exact ⟨α, hα, rfl⟩

  
  have hd_ne : ∀ m : Fin (M - 1), d m ≠ (0, 0) := by
    intro m hEq
    have hm0 : m.val < C_dom.length := Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)
    have hm1 : m.val + 1 < C_dom.length := Nat.add_lt_of_lt_sub m.isLt
    have hmod : (m.val + 1) % C_dom.length = m.val + 1 := Nat.mod_eq_of_lt hm1
    have hne := hSimpleDom.2.1 ⟨m.val, hm0⟩
    dsimp only at hne
    rw [hGetEq C_dom _ (m.val + 1) _ hm1 hmod] at hne
    exact hne (sub_eq_zero.mp hEq).symm

  have hV_adj : ∀ (k : ℕ) (hk : k + 2 < M),
      V_seg ⟨k, by omega⟩ ∩ V_seg ⟨k + 1, by omega⟩ ⊆ {C_dom[k + 1]'(by omega)} := by
    intro k hk
    have hk0 : k < C_dom.length := by omega
    have hk1 : k + 1 < C_dom.length := by omega
    have hk2 : k + 2 < C_dom.length := by omega
    have hmod1 : (k + 1) % C_dom.length = k + 1 := Nat.mod_eq_of_lt hk1
    have hmod2 : (k + 2) % C_dom.length = k + 2 := Nat.mod_eq_of_lt hk2
    have hadj := hSimpleDom.2.2.1 ⟨k, hk0⟩
    dsimp only at hadj
    rw [hGetEq C_dom _ (k + 1) _ hk1 hmod1,
        hGetEq C_dom _ (k + 2) _ hk2 hmod2] at hadj
    exact hadj

  have hV_nonadj : ∀ (i j : Fin (M - 1)), i.val + 2 ≤ j.val → Disjoint (V_seg i) (V_seg j) := by
    intro i j hij
    have hi0 : i.val < C_dom.length := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
    have hi1 : i.val + 1 < C_dom.length := Nat.add_lt_of_lt_sub i.isLt
    have hj0 : j.val < C_dom.length := Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)
    have hj1 : j.val + 1 < C_dom.length := Nat.add_lt_of_lt_sub j.isLt
    have hmodi : (i.val + 1) % C_dom.length = i.val + 1 := Nat.mod_eq_of_lt hi1
    have hmodj : (j.val + 1) % C_dom.length = j.val + 1 := Nat.mod_eq_of_lt hj1
    have hdisj := hSimpleDom.2.2.2 ⟨i.val, hi0⟩ ⟨j.val, hj0⟩
      (by dsimp only; omega)
      (by dsimp only; rw [hmodi]; omega)
      (by dsimp only; rw [hmodj]; omega)
    dsimp only at hdisj
    rw [hGetEq C_dom _ (i.val + 1) _ hi1 hmodi,
        hGetEq C_dom _ (j.val + 1) _ hj1 hmodj] at hdisj
    exact hdisj

  
  have hu0 : u 0 = (0, -1) := by
    simp [u, cmMiterVec]

  have huL : u (M - 1) = (0, 1) := by
    dsimp only [u, cmMiterVec]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

  have hSqPos : ∀ z : ℝ × ℝ, z ≠ (0, 0) → 0 < z.1 ^ 2 + z.2 ^ 2 := by
    intro z hz
    by_contra hle
    have h1 : z.1 ^ 2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    have h2 : z.2 ^ 2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    exact hz (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))

  have hUnitProps : ∀ z : ℝ × ℝ, z ≠ (0, 0) →
      0 < cmNorm2D z ∧
      cmNorm2D z • cmUnit2D z = z ∧
      (cmUnit2D z).1 ^ 2 + (cmUnit2D z).2 ^ 2 = 1 := by
    intro z hz
    have hsq : 0 < z.1 ^ 2 + z.2 ^ 2 := hSqPos z hz
    have hr : 0 < cmNorm2D z := Real.sqrt_pos.mpr hsq
    have hr_ne : cmNorm2D z ≠ 0 := ne_of_gt hr
    have hr_sq : cmNorm2D z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (le_of_lt hsq)
    refine ⟨hr, ?_, ?_⟩
    · ext <;> simp [cmUnit2D, mul_div_cancel₀ _ hr_ne]
    · simp only [cmUnit2D]
      calc (z.1 / cmNorm2D z) ^ 2 + (z.2 / cmNorm2D z) ^ 2
          = (z.1 ^ 2 + z.2 ^ 2) / cmNorm2D z ^ 2 := by ring
        _ = (z.1 ^ 2 + z.2 ^ 2) / (z.1 ^ 2 + z.2 ^ 2) := by rw [hr_sq]
        _ = 1 := div_self (ne_of_gt hsq)

  have hIntMiter : ∀ (k : ℕ) (hk_lo : 1 ≤ k) (hk_hi : k + 1 < M),
      det2D (d ⟨k - 1, by omega⟩) (u k) < 0 ∧
      det2D (d ⟨k, by omega⟩) (u k) < 0 := by
    intro k hk_lo hk_hi
    have hk_ne0 : k ≠ 0 := by omega
    have hkm1_lt : k - 1 < C_dom.length := by omega
    have hk_lt : k < C_dom.length := by omega
    have hk1_lt : k + 1 < C_dom.length := hk_hi
    have hu_eq : u k =
        cmRightNorm2D (cmUnit2D (d ⟨k - 1, by omega⟩)) +
          cmRightNorm2D (cmUnit2D (d ⟨k, by omega⟩)) := by
      dsimp only [u, cmMiterVec]
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hk_ne0 h)),
          ite_eq_left_iff.mpr (fun h => False.elim (h hk1_lt))]
      have hg1 : C_dom.getD (k - 1) (0, 0) = C_dom[k - 1]'hkm1_lt :=
        List.getD_eq_getElem C_dom (0, 0) hkm1_lt
      have hg2 : C_dom.getD k (0, 0) = C_dom[k]'hk_lt :=
        List.getD_eq_getElem C_dom (0, 0) hk_lt
      have hg3 : C_dom.getD (k + 1) (0, 0) = C_dom[k + 1]'hk1_lt :=
        List.getD_eq_getElem C_dom (0, 0) hk1_lt
      rw [hg1, hg2, hg3]
      have hd_km1 : C_dom[k]'hk_lt - C_dom[k - 1]'hkm1_lt = d ⟨k - 1, by omega⟩ := by
        dsimp only [d]
        rw [hGetEq C_dom (k - 1 + 1) k _ hk_lt (by omega)]
      rw [hd_km1]
    let d₁ := d ⟨k - 1, by omega⟩
    let d₂ := d ⟨k, by omega⟩
    let e₁ := cmUnit2D d₁
    let e₂ := cmUnit2D d₂
    obtain ⟨hr₁, hd₁_eq, he₁_sq⟩ := hUnitProps d₁ (hd_ne ⟨k - 1, by omega⟩)
    obtain ⟨hr₂, hd₂_eq, he₂_sq⟩ := hUnitProps d₂ (hd_ne ⟨k, by omega⟩)
    have he₁_sq' : e₁.1 ^ 2 + e₁.2 ^ 2 = 1 := he₁_sq
    have he₂_sq' : e₂.1 ^ 2 + e₂.2 ^ 2 = 1 := he₂_sq
    have he_sum_ne : e₁ + e₂ ≠ (0, 0) := by
      intro hsum
      have he₂_neg : e₂ = -e₁ := eq_neg_of_add_eq_zero_right hsum
      let lam : ℝ := cmNorm2D d₂ / cmNorm2D d₁
      have hlam_pos : 0 < lam := div_pos hr₂ hr₁
      have hd₂_neg : d₂ = (-lam) • d₁ := by
        rw [← hd₂_eq]
        change cmNorm2D d₂ • e₂ = (-lam) • d₁
        rw [he₂_neg, ← hd₁_eq]
        change cmNorm2D d₂ • (-e₁) = (-lam) • (cmNorm2D d₁ • e₁)
        ext <;> simp only [lam, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg,
          smul_eq_mul] <;> field_simp [ne_of_gt hr₁]
      let s : ℝ := min 1 lam
      have hs_pos : 0 < s := lt_min one_pos hlam_pos
      have hs_le1 : s ≤ 1 := min_le_left 1 lam
      have hs_le_lam : s ≤ lam := min_le_right 1 lam
      let t : ℝ := s / lam
      have ht_nonneg : 0 ≤ t := div_nonneg (le_of_lt hs_pos) (le_of_lt hlam_pos)
      have ht_le1 : t ≤ 1 := (div_le_one hlam_pos).mpr hs_le_lam
      have ht_mul : t * lam = s := div_mul_cancel₀ s (ne_of_gt hlam_pos)
      let p : ℝ × ℝ := C_dom[k]'hk_lt - s • d₁
      have hp1 : p ∈ V_seg ⟨k - 1, by omega⟩ := by
        rw [mem_seg_iff]
        refine ⟨1 - s, ⟨by linarith, by linarith⟩, ?_⟩
        have hvk : C_dom[k - 1 + 1]'(by omega) = C_dom[k]'hk_lt :=
          hGetEq C_dom (k - 1 + 1) k _ hk_lt (by omega)
        dsimp only [p, d₁, d]
        rw [hvk]
        ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hp2 : p ∈ V_seg ⟨k, by omega⟩ := by
        rw [mem_seg_iff]
        refine ⟨t, ⟨ht_nonneg, ht_le1⟩, ?_⟩
        have htd : t • d₂ = -(s • d₁) := by
          rw [hd₂_neg, smul_smul]
          have htl : t * (-lam) = -s := by linarith
          rw [htl, neg_smul]
        have hsub : C_dom[k]'hk_lt + t • d₂ =
            (1 - t) • C_dom[k]'hk_lt + t • C_dom[k + 1]'hk1_lt := by
          dsimp only [d₂, d]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        dsimp only [p]
        rw [← hsub, htd, sub_eq_add_neg]
      have hp_eq : p = C_dom[k - 1 + 1]'(by omega) :=
        hV_adj (k - 1) (by omega) ⟨hp1, by
          have hseg_eq : V_seg ⟨k - 1 + 1, by omega⟩ = V_seg ⟨k, by omega⟩ := by
            congr 1; apply Fin.ext; dsimp only; omega
          rwa [hseg_eq]⟩
      have hvk : C_dom[k - 1 + 1]'(by omega) = C_dom[k]'hk_lt :=
        hGetEq C_dom (k - 1 + 1) k _ hk_lt (by omega)
      rw [hvk] at hp_eq
      have hsd0 : s • d₁ = 0 := sub_eq_self.mp hp_eq
      have hd₁0 : d₁ = (0, 0) := (smul_eq_zero.mp hsd0).resolve_left (ne_of_gt hs_pos)
      exact hd_ne ⟨k - 1, by omega⟩ hd₁0
    have hS_pos : 0 < (e₁.1 + e₂.1) ^ 2 + (e₁.2 + e₂.2) ^ 2 := by
      have := hSqPos (e₁ + e₂) he_sum_ne
      simpa only [Prod.fst_add, Prod.snd_add] using this
    have hdet_e₁ : det2D e₁ (u k) = -((e₁.1 + e₂.1) ^ 2 + (e₁.2 + e₂.2) ^ 2) / 2 := by
      rw [hu_eq]
      change det2D e₁ (cmRightNorm2D e₁ + cmRightNorm2D e₂) = _
      simp only [det2D, cmRightNorm2D, Prod.fst_add, Prod.snd_add]
      linear_combination -(he₁_sq' / 2) + (he₂_sq' / 2)
    have hdet_e₂ : det2D e₂ (u k) = -((e₁.1 + e₂.1) ^ 2 + (e₁.2 + e₂.2) ^ 2) / 2 := by
      rw [hu_eq]
      change det2D e₂ (cmRightNorm2D e₁ + cmRightNorm2D e₂) = _
      simp only [det2D, cmRightNorm2D, Prod.fst_add, Prod.snd_add]
      linear_combination (he₁_sq' / 2) - (he₂_sq' / 2)
    have hdet₁_neg : det2D e₁ (u k) < 0 := by linarith
    have hdet₂_neg : det2D e₂ (u k) < 0 := by linarith
    constructor
    · change det2D d₁ (u k) < 0
      rw [← hd₁_eq]
      have hlin : det2D (cmNorm2D d₁ • e₁) (u k) = cmNorm2D d₁ * det2D e₁ (u k) := by
        simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hlin]
      exact mul_neg_of_pos_of_neg hr₁ hdet₁_neg
    · change det2D d₂ (u k) < 0
      rw [← hd₂_eq]
      have hlin : det2D (cmNorm2D d₂ • e₂) (u k) = cmNorm2D d₂ * det2D e₂ (u k) := by
        simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hlin]
      exact mul_neg_of_pos_of_neg hr₂ hdet₂_neg

  have hOut : ∀ m : Fin (M - 1), det2D (d m) (u m.val) < 0 ∧ det2D (d m) (u (m.val + 1)) < 0 := by
    intro m
    constructor
    · by_cases hm0 : m.val = 0
      · have hd0_x : (d m).1 = 2 * δ := by
          dsimp only [d]
          rw [hGetEq C_dom (m.val + 1) 1 _ h1_dom (by omega),
              hGetEq C_dom m.val 0 _ h0_dom hm0,
              Prod.fst_sub, hv1_x, hv0_x]
          ring
        rw [hm0, hu0]
        simp only [det2D, hd0_x]
        linarith
      · exact (hIntMiter m.val (by omega) (by omega)).2
    · by_cases hmL : m.val = M - 2
      · have hdL_x : (d m).1 = -2 * δ := by
          dsimp only [d]
          rw [hGetEq C_dom (m.val + 1) (C_dom.length - 1) _ hM1_dom (by omega),
              hGetEq C_dom m.val (C_dom.length - 2) _ hM2_dom (by omega),
              Prod.fst_sub, hvlast_x, hvpen_x]
          ring
        have hm1_eq : m.val + 1 = M - 1 := by omega
        rw [hm1_eq, huL]
        simp only [det2D, hdL_x]
        linarith
      · have h := (hIntMiter (m.val + 1) (by omega) (by omega)).1
        have hidx : (⟨m.val + 1 - 1, by omega⟩ : Fin (M - 1)) = m := by
          apply Fin.ext; dsimp only; omega
        rwa [hidx] at h

  
  let EvSmall : (ℝ → Prop) → Prop :=
    fun P => ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → P ε
  have evSmall_const : ∀ {P : ℝ → Prop}, (∀ ε : ℝ, 0 < ε → P ε) → EvSmall P :=
    fun h => ⟨1, one_pos, fun ε hε _ => h ε hε⟩
  have evSmall_and : ∀ {P Q : ℝ → Prop}, EvSmall P → EvSmall Q →
      EvSmall (fun ε => P ε ∧ Q ε) := by
    rintro P Q ⟨ε₁, hε₁, hP⟩ ⟨ε₂, hε₂, hQ⟩
    exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hpos hle =>
      ⟨hP ε hpos (le_trans hle (min_le_left _ _)),
       hQ ε hpos (le_trans hle (min_le_right _ _))⟩⟩
  have evSmall_forall_fin : ∀ (n : ℕ) {P : Fin n → ℝ → Prop},
      (∀ i : Fin n, EvSmall (P i)) → EvSmall (fun ε => ∀ i : Fin n, P i ε) := by
    intro n
    induction n with
    | zero =>
      intro P _
      exact evSmall_const (fun _ _ i => Fin.elim0 i)
    | succ n ih =>
      intro P hP
      obtain ⟨ε₀, hε₀, h0n⟩ := evSmall_and (hP 0) (ih (fun i => hP i.succ))
      refine ⟨ε₀, hε₀, fun ε hpos hle i => ?_⟩
      obtain ⟨h0, hsucc⟩ := h0n ε hpos hle
      exact Fin.cases h0 hsucc i
  have evSmall_linear_pos : ∀ (A B : ℝ), 0 < A →
      EvSmall (fun ε => A / 2 ≤ A + ε * B) := by
    intro A B hA
    have hden : 0 < 2 * (|B| + 1) := by positivity
    refine ⟨A / (2 * (|B| + 1)), div_pos hA hden, fun ε hpos hle => ?_⟩
    have hmul : ε * (2 * (|B| + 1)) ≤ A := (le_div_iff₀ hden).mp hle
    have habs : -|B| ≤ B := neg_abs_le B
    nlinarith
  have evSmall_quad_ne_zero : ∀ (Δ L Q : ℝ), Δ ≠ 0 →
      EvSmall (fun ε => Δ + ε * L + ε ^ 2 * Q ≠ 0) := by
    intro Δ L Q hΔ
    have hA : 0 < |Δ| := abs_pos.mpr hΔ
    obtain ⟨ε₁, hε₁, hlin⟩ := evSmall_linear_pos |Δ| (-(|L| + |Q|)) hA
    refine ⟨min 1 ε₁, lt_min one_pos hε₁, fun ε hpos hle hEq => ?_⟩
    have hle1 : ε ≤ 1 := le_trans hle (min_le_left _ _)
    have hle_ε₁ : ε ≤ ε₁ := le_trans hle (min_le_right _ _)
    have h1 : |Δ| / 2 ≤ |Δ| + ε * (-(|L| + |Q|)) := hlin ε hpos hle_ε₁
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    have hL_bound : |ε * L| = ε * |L| := by rw [abs_mul, abs_of_pos hpos]
    have hQ_bound : |ε ^ 2 * Q| ≤ ε * |Q| := by
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hpos)]
      exact mul_le_mul_of_nonneg_right hsq (abs_nonneg Q)
    have hsum_abs : |ε * L + ε ^ 2 * Q| ≤ ε * (|L| + |Q|) := by
      calc |ε * L + ε ^ 2 * Q| ≤ |ε * L| + |ε ^ 2 * Q| := abs_add_le _ _
        _ ≤ ε * |L| + ε * |Q| := by linarith
        _ = ε * (|L| + |Q|) := by ring
    have hΔ_eq : Δ = -(ε * L + ε ^ 2 * Q) := by linarith
    have hΔ_abs : |Δ| = |ε * L + ε ^ 2 * Q| := by rw [hΔ_eq, abs_neg]
    linarith

  let w_pt : ℝ → (m : ℕ) → m < M → ℝ × ℝ := fun ε m hm => C_dom[m]'hm + ε • u m
  let W_seg : ℝ → Fin (M - 1) → Set (ℝ × ℝ) := fun ε m =>
    segment ℝ (w_pt ε m.val (Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)))
      (w_pt ε (m.val + 1) (Nat.add_lt_of_lt_sub m.isLt))

  
  have hEv_xint : EvSmall (fun ε => ∀ m : Fin M, m.val ≠ 0 → m.val ≠ M - 1 →
      -δ < (w_pt ε m.val m.isLt).1) := by
    apply evSmall_forall_fin M
    intro m
    by_cases hm0 : m.val = 0
    · exact evSmall_const (fun _ _ hne0 _ => False.elim (hne0 hm0))
    · by_cases hmL : m.val = M - 1
      · exact evSmall_const (fun _ _ _ hneL => False.elim (hneL hmL))
      · have hv_nonneg : 0 ≤ (C_dom[m.val]'m.isLt).1 := hInt_nonneg m hm0 hmL
        obtain ⟨ε₀, hε₀, hlin⟩ := evSmall_linear_pos δ (u m.val).1 hδ
        refine ⟨ε₀, hε₀, fun ε hpos hle _ _ => ?_⟩
        have h1 : δ / 2 ≤ δ + ε * (u m.val).1 := hlin ε hpos hle
        dsimp only [w_pt]
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linarith

  
  have hEv_collar : EvSmall (fun ε => ∀ m : Fin (M - 1),
      let hm0 := Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)
      let hm1 := Nat.add_lt_of_lt_sub m.isLt
      let vm := C_dom[m.val]'hm0
      let vm1 := C_dom[m.val + 1]'hm1
      let wm := w_pt ε m.val hm0
      let wm1 := w_pt ε (m.val + 1) hm1
      wm ≠ wm1 ∧
      0 < det2D (wm - vm) (wm1 - vm) ∧
      0 < det2D (wm1 - vm) (vm1 - vm) ∧
      (∀ p ∈ triHull2D (vm, wm, wm1) ∪ triHull2D (vm, wm1, vm1),
        ∃ q ∈ V_seg m, ‖p - q‖ ≤ r_clear)) := by
    apply evSmall_forall_fin (M - 1)
    intro m
    have hm0 : m.val < M := Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)
    have hm1 : m.val + 1 < M := Nat.add_lt_of_lt_sub m.isLt
    have hdm_norm : 0 < ‖d m‖ := norm_pos_iff.mpr (hd_ne m)
    have hout1 : 0 < -det2D (d m) (u m.val) := by linarith [(hOut m).1]
    have hout2 : 0 < -det2D (d m) (u (m.val + 1)) := by linarith [(hOut m).2]
    obtain ⟨ε_det, hε_det, hdet_lin⟩ :=
      evSmall_linear_pos (-det2D (d m) (u m.val)) (det2D (u m.val) (u (m.val + 1))) hout1
    let ε_ne : ℝ := ‖d m‖ / (2 * (‖u (m.val + 1) - u m.val‖ + 1))
    have hε_ne : 0 < ε_ne := div_pos hdm_norm (by positivity)
    let ε_rc : ℝ := r_clear / (‖u m.val‖ + ‖u (m.val + 1)‖ + 1)
    have hε_rc : 0 < ε_rc := div_pos hr_pos (by positivity)
    refine ⟨min ε_det (min ε_ne ε_rc), lt_min hε_det (lt_min hε_ne hε_rc), fun ε hpos hle => ?_⟩
    have hle_det : ε ≤ ε_det := le_trans hle (min_le_left _ _)
    have hle_ne : ε ≤ ε_ne := le_trans hle (le_trans (min_le_right _ _) (min_le_left _ _))
    have hle_rc : ε ≤ ε_rc := le_trans hle (le_trans (min_le_right _ _) (min_le_right _ _))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hEq
      have hdiff : d m = (-ε) • (u (m.val + 1) - u m.val) := by
        dsimp only [w_pt] at hEq
        dsimp only [d]
        ext
        · have := congrArg Prod.fst hEq
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
          simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; linarith
        · have := congrArg Prod.snd hEq
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
          simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; linarith
      have hnorm_eq : ‖d m‖ = ε * ‖u (m.val + 1) - u m.val‖ := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hpos]
      have hmul : ε * (2 * (‖u (m.val + 1) - u m.val‖ + 1)) ≤ ‖d m‖ :=
        (le_div_iff₀ (by positivity)).mp hle_ne
      linarith
    · have hid : det2D (w_pt ε m.val hm0 - C_dom[m.val]'hm0)
          (w_pt ε (m.val + 1) hm1 - C_dom[m.val]'hm0) =
          ε * (-det2D (d m) (u m.val) + ε * det2D (u m.val) (u (m.val + 1))) := by
        dsimp only [w_pt, d]
        simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hid]
      have h1 : (-det2D (d m) (u m.val)) / 2 ≤
          -det2D (d m) (u m.val) + ε * det2D (u m.val) (u (m.val + 1)) :=
        hdet_lin ε hpos hle_det
      exact mul_pos hpos (by linarith)
    · have hid : det2D (w_pt ε (m.val + 1) hm1 - C_dom[m.val]'hm0)
          (C_dom[m.val + 1]'hm1 - C_dom[m.val]'hm0) =
          ε * (-det2D (d m) (u (m.val + 1))) := by
        dsimp only [w_pt, d]
        simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hid]
      exact mul_pos hpos hout2
    · let S_m : Set (ℝ × ℝ) := {p | ∃ q ∈ V_seg m, ‖p - q‖ ≤ r_clear}
      have hConvS : Convex ℝ S_m := by
        rintro p₁ ⟨q₁, hq₁, hd₁⟩ p₂ ⟨q₂, hq₂, hd₂⟩ a b ha hb hab
        refine ⟨a • q₁ + b • q₂, (convex_segment _ _) hq₁ hq₂ ha hb hab, ?_⟩
        have hsub : (a • p₁ + b • p₂) - (a • q₁ + b • q₂) =
            a • (p₁ - q₁) + b • (p₂ - q₂) := by
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        rw [hsub]
        calc ‖a • (p₁ - q₁) + b • (p₂ - q₂)‖
            ≤ ‖a • (p₁ - q₁)‖ + ‖b • (p₂ - q₂)‖ := norm_add_le _ _
          _ = a * ‖p₁ - q₁‖ + b * ‖p₂ - q₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ a * r_clear + b * r_clear :=
              add_le_add (mul_le_mul_of_nonneg_left hd₁ ha) (mul_le_mul_of_nonneg_left hd₂ hb)
          _ = r_clear := by linear_combination r_clear * hab
      have hmul_rc : ε * (‖u m.val‖ + ‖u (m.val + 1)‖ + 1) ≤ r_clear :=
        (le_div_iff₀ (by positivity)).mp hle_rc
      have hvm_mem : C_dom[m.val]'hm0 ∈ S_m :=
        ⟨C_dom[m.val]'hm0, left_mem_segment ℝ _ _, by simp [le_of_lt hr_pos]⟩
      have hvm1_mem : C_dom[m.val + 1]'hm1 ∈ S_m :=
        ⟨C_dom[m.val + 1]'hm1, right_mem_segment ℝ _ _, by simp [le_of_lt hr_pos]⟩
      have hwm_mem : w_pt ε m.val hm0 ∈ S_m := by
        refine ⟨C_dom[m.val]'hm0, left_mem_segment ℝ _ _, ?_⟩
        dsimp only [w_pt]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hpos)]
        nlinarith [norm_nonneg (u (m.val + 1))]
      have hwm1_mem : w_pt ε (m.val + 1) hm1 ∈ S_m := by
        refine ⟨C_dom[m.val + 1]'hm1, right_mem_segment ℝ _ _, ?_⟩
        dsimp only [w_pt]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hpos)]
        nlinarith [norm_nonneg (u m.val)]
      have hSub1 : triHull2D (C_dom[m.val]'hm0, w_pt ε m.val hm0, w_pt ε (m.val + 1) hm1) ⊆ S_m := by
        refine convexHull_min ?_ hConvS
        rintro x (rfl | rfl | rfl)
        · exact hvm_mem
        · exact hwm_mem
        · exact hwm1_mem
      have hSub2 : triHull2D (C_dom[m.val]'hm0, w_pt ε (m.val + 1) hm1, C_dom[m.val + 1]'hm1) ⊆ S_m := by
        refine convexHull_min ?_ hConvS
        rintro x (rfl | rfl | rfl)
        · exact hvm_mem
        · exact hwm1_mem
        · exact hvm1_mem
      rintro p (hp1 | hp2)
      · exact hSub1 hp1
      · exact hSub2 hp2

  
  have hConvNeg : ∀ {α a b : ℝ}, 0 ≤ α → α ≤ 1 → a < 0 → b < 0 →
      (1 - α) * a + α * b < 0 := by
    intro α a b hα0 hα1 ha hb
    have h1a : 0 ≤ 1 - α := by linarith
    calc (1 - α) * a + α * b
        ≤ (1 - α) * max a b + α * max a b :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left a b) h1a)
            (mul_le_mul_of_nonneg_left (le_max_right a b) hα0)
      _ = max a b := by ring
      _ < 0 := max_lt ha hb

  have hW_det_neg : ∀ (ε : ℝ), 0 < ε → ∀ (m : Fin (M - 1)) (p : ℝ × ℝ),
      p ∈ W_seg ε m →
      det2D (d m) (p - C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _))) < 0 ∧
      det2D (d m) (p - C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt)) < 0 := by
    intro ε hε m p hp
    obtain ⟨α, ⟨hα0, hα1⟩, rfl⟩ := (mem_seg_iff _ _ _).mp hp
    have hcomb : (1 - α) * det2D (d m) (u m.val) + α * det2D (d m) (u (m.val + 1)) < 0 :=
      hConvNeg hα0 hα1 (hOut m).1 (hOut m).2
    have hid1 : det2D (d m)
        (((1 - α) • w_pt ε m.val (Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) +
            α • w_pt ε (m.val + 1) (Nat.add_lt_of_lt_sub m.isLt)) -
          C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _))) =
        ε * ((1 - α) * det2D (d m) (u m.val) + α * det2D (d m) (u (m.val + 1))) := by
      dsimp only [w_pt, d]
      simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hid2 : det2D (d m)
        (((1 - α) • w_pt ε m.val (Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) +
            α • w_pt ε (m.val + 1) (Nat.add_lt_of_lt_sub m.isLt)) -
          C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt)) =
        ε * ((1 - α) * det2D (d m) (u m.val) + α * det2D (d m) (u (m.val + 1))) := by
      dsimp only [w_pt, d]
      simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    exact ⟨by rw [hid1]; exact mul_neg_of_pos_of_neg hε hcomb,
           by rw [hid2]; exact mul_neg_of_pos_of_neg hε hcomb⟩

  have hDisj_same : ∀ (ε : ℝ), 0 < ε → ∀ m : Fin (M - 1), Disjoint (W_seg ε m) (V_seg m) := by
    intro ε hε m
    rw [Set.disjoint_left]
    intro p hpW hpV
    have hlt := (hW_det_neg ε hε m p hpW).1
    obtain ⟨β, _, rfl⟩ := (mem_seg_iff _ _ _).mp hpV
    have hzero : det2D (d m)
        (((1 - β) • C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) +
            β • C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt)) -
          C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _))) = 0 := by
      dsimp only [d]
      simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    linarith

  
  have isCompact_seg : ∀ a b : ℝ × ℝ, IsCompact (segment ℝ a b) := by
    intro a b
    rw [segment_eq_image]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))

  have hW_approx : ∀ (ε : ℝ), 0 < ε → ∀ (m : Fin (M - 1)) (p : ℝ × ℝ),
      p ∈ W_seg ε m → ∃ p₀ ∈ V_seg m, ‖p - p₀‖ ≤ ε * (‖u m.val‖ + ‖u (m.val + 1)‖) := by
    intro ε hε m p hp
    obtain ⟨α, ⟨hα0, hα1⟩, rfl⟩ := (mem_seg_iff _ _ _).mp hp
    let p₀ := (1 - α) • C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) +
      α • C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt)
    refine ⟨p₀, (mem_seg_iff _ _ _).mpr ⟨α, ⟨hα0, hα1⟩, rfl⟩, ?_⟩
    have hdiff : ((1 - α) • w_pt ε m.val (Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) +
        α • w_pt ε (m.val + 1) (Nat.add_lt_of_lt_sub m.isLt)) - p₀ =
        (ε * (1 - α)) • u m.val + (ε * α) • u (m.val + 1) := by
      dsimp only [w_pt, p₀]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    rw [hdiff]
    have h1a : 0 ≤ 1 - α := by linarith
    have h_inner : (1 - α) * ‖u m.val‖ + α * ‖u (m.val + 1)‖ ≤ ‖u m.val‖ + ‖u (m.val + 1)‖ := by
      nlinarith [norm_nonneg (u m.val), norm_nonneg (u (m.val + 1))]
    calc ‖(ε * (1 - α)) • u m.val + (ε * α) • u (m.val + 1)‖
        ≤ ‖(ε * (1 - α)) • u m.val‖ + ‖(ε * α) • u (m.val + 1)‖ := norm_add_le _ _
      _ = (ε * (1 - α)) * ‖u m.val‖ + (ε * α) * ‖u (m.val + 1)‖ := by
          rw [norm_smul, norm_smul,
              Real.norm_of_nonneg (mul_nonneg (le_of_lt hε) h1a),
              Real.norm_of_nonneg (mul_nonneg (le_of_lt hε) hα0)]
      _ = ε * ((1 - α) * ‖u m.val‖ + α * ‖u (m.val + 1)‖) := by ring
      _ ≤ ε * (‖u m.val‖ + ‖u (m.val + 1)‖) := mul_le_mul_of_nonneg_left h_inner (le_of_lt hε)

  have hEv_nonadj : EvSmall (fun ε => ∀ i j : Fin (M - 1), i.val + 2 ≤ j.val →
      Disjoint (W_seg ε i) (W_seg ε j) ∧
      Disjoint (W_seg ε i) (V_seg j) ∧
      Disjoint (W_seg ε j) (V_seg i)) := by
    apply evSmall_forall_fin (M - 1)
    intro i
    apply evSmall_forall_fin (M - 1)
    intro j
    by_cases hij : i.val + 2 ≤ j.val
    · have hDisjV : Disjoint (V_seg i) (V_seg j) := hV_nonadj i j hij
      have hComp : IsCompact (V_seg i ×ˢ V_seg j) :=
        (isCompact_seg _ _).prod (isCompact_seg _ _)
      have hNe : (V_seg i ×ˢ V_seg j).Nonempty :=
        ⟨(C_dom[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
          C_dom[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))),
         left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
      have hCont : ContinuousOn (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => ‖pq.1 - pq.2‖)
          (V_seg i ×ˢ V_seg j) :=
        (continuous_fst.sub continuous_snd).norm.continuousOn
      obtain ⟨⟨p_min, q_min⟩, ⟨hp_min, hq_min⟩, hMin⟩ :=
        hComp.exists_isMinOn hNe hCont
      have hpq_ne : p_min ≠ q_min := fun hEq =>
        Set.disjoint_left.mp hDisjV hp_min (hEq ▸ hq_min)
      let δ_ij : ℝ := ‖p_min - q_min‖
      have hδ_ij_pos : 0 < δ_ij := norm_sub_pos_iff.mpr hpq_ne
      have hMin_bound : ∀ p₀ ∈ V_seg i, ∀ q₀ ∈ V_seg j, δ_ij ≤ ‖p₀ - q₀‖ :=
        fun p₀ hp₀ q₀ hq₀ => isMinOn_iff.mp hMin (p₀, q₀) ⟨hp₀, hq₀⟩
      let M_u : ℝ := ‖u i.val‖ + ‖u (i.val + 1)‖ + ‖u j.val‖ + ‖u (j.val + 1)‖ + 1
      have hMu_pos : 0 < M_u := by positivity
      refine ⟨δ_ij / (3 * M_u), div_pos hδ_ij_pos (by positivity), fun ε hpos hle _ => ?_⟩
      have hmul : ε * (3 * M_u) ≤ δ_ij := (le_div_iff₀ (by positivity)).mp hle
      have hε_i : ε * (‖u i.val‖ + ‖u (i.val + 1)‖) < δ_ij / 3 := by
        dsimp only [M_u] at hmul
        nlinarith [norm_nonneg (u j.val), norm_nonneg (u (j.val + 1))]
      have hε_j : ε * (‖u j.val‖ + ‖u (j.val + 1)‖) < δ_ij / 3 := by
        dsimp only [M_u] at hmul
        nlinarith [norm_nonneg (u i.val), norm_nonneg (u (i.val + 1))]
      refine ⟨?_, ?_, ?_⟩
      · rw [Set.disjoint_left]
        intro p hpW hqW
        obtain ⟨p₀, hp₀, hdp⟩ := hW_approx ε hpos i p hpW
        obtain ⟨q₀, hq₀, hdq⟩ := hW_approx ε hpos j p hqW
        have hsep : δ_ij ≤ ‖p₀ - q₀‖ := hMin_bound p₀ hp₀ q₀ hq₀
        have htri : ‖p₀ - q₀‖ ≤ ‖p - p₀‖ + ‖p - q₀‖ := by
          calc ‖p₀ - q₀‖ = ‖(p₀ - p) + (p - q₀)‖ := by abel_nf
            _ ≤ ‖p₀ - p‖ + ‖p - q₀‖ := norm_add_le _ _
            _ = ‖p - p₀‖ + ‖p - q₀‖ := by rw [norm_sub_rev]
        linarith
      · rw [Set.disjoint_left]
        intro p hpW hpV
        obtain ⟨p₀, hp₀, hdp⟩ := hW_approx ε hpos i p hpW
        have hsep : δ_ij ≤ ‖p₀ - p‖ := hMin_bound p₀ hp₀ p hpV
        rw [norm_sub_rev] at hsep
        linarith
      · rw [Set.disjoint_left]
        intro q hqW hqV
        obtain ⟨q₀, hq₀, hdq⟩ := hW_approx ε hpos j q hqW
        have hsep : δ_ij ≤ ‖q - q₀‖ := hMin_bound q hqV q₀ hq₀
        linarith
    · exact evSmall_const (fun _ _ h => False.elim (hij h))

  
  have hEv_adj : EvSmall (fun ε => ∀ k : Fin (M - 2),
      W_seg ε ⟨k.val, by omega⟩ ∩ W_seg ε ⟨k.val + 1, by omega⟩ ⊆
        {w_pt ε (k.val + 1) (by omega)} ∧
      Disjoint (W_seg ε ⟨k.val, by omega⟩) (V_seg ⟨k.val + 1, by omega⟩) ∧
      Disjoint (W_seg ε ⟨k.val + 1, by omega⟩) (V_seg ⟨k.val, by omega⟩)) := by
    apply evSmall_forall_fin (M - 2)
    intro k
    have hk2 : k.val + 2 < M := by omega
    have hk1 : k.val + 1 < M := by omega
    have hk0 : k.val < M := by omega
    let m₁ : Fin (M - 1) := ⟨k.val, by omega⟩
    let m₂ : Fin (M - 1) := ⟨k.val + 1, by omega⟩
    let d₁ := d m₁
    let d₂ := d m₂
    let Δ := det2D d₁ d₂
    by_cases hΔ : Δ = 0
    · 
      let N₁ : ℝ := d₁.1 ^ 2 + d₁.2 ^ 2
      have hN₁ : 0 < N₁ := hSqPos d₁ (hd_ne m₁)
      have hN₁_ne : N₁ ≠ 0 := ne_of_gt hN₁
      let μ : ℝ := dot2D d₁ d₂ / N₁
      have hd₂_eq : d₂ = μ • d₁ := by
        have hdet0 : d₁.1 * d₂.2 - d₁.2 * d₂.1 = 0 := hΔ
        ext
        · change d₂.1 = (dot2D d₁ d₂ / N₁) * d₁.1
          rw [div_mul_eq_mul_div, eq_div_iff hN₁_ne]
          dsimp only [dot2D, N₁]
          linear_combination -d₁.2 * hdet0
        · change d₂.2 = (dot2D d₁ d₂ / N₁) * d₁.2
          rw [div_mul_eq_mul_div, eq_div_iff hN₁_ne]
          dsimp only [dot2D, N₁]
          linear_combination d₁.1 * hdet0
      have hμ_ne : μ ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hd₂_eq
        exact hd_ne m₂ hd₂_eq
      have hμ_pos : 0 < μ := by
        rcases lt_or_gt_of_ne hμ_ne with hneg | hpos
        · exfalso
          let lam : ℝ := -μ
          have hlam_pos : 0 < lam := by linarith
          let s : ℝ := min 1 lam
          have hs_pos : 0 < s := lt_min one_pos hlam_pos
          have hs_le1 : s ≤ 1 := min_le_left 1 lam
          have hs_le_lam : s ≤ lam := min_le_right 1 lam
          let t : ℝ := s / lam
          have ht_nonneg : 0 ≤ t := div_nonneg (le_of_lt hs_pos) (le_of_lt hlam_pos)
          have ht_le1 : t ≤ 1 := (div_le_one hlam_pos).mpr hs_le_lam
          have ht_mul : t * lam = s := div_mul_cancel₀ s (ne_of_gt hlam_pos)
          let p : ℝ × ℝ := C_dom[k.val + 1]'hk1 - s • d₁
          have hp1 : p ∈ V_seg m₁ := by
            rw [mem_seg_iff]
            refine ⟨1 - s, ⟨by linarith, by linarith⟩, ?_⟩
            dsimp only [p, d₁, m₁, d]
            ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          have hp2 : p ∈ V_seg m₂ := by
            rw [mem_seg_iff]
            refine ⟨t, ⟨ht_nonneg, ht_le1⟩, ?_⟩
            have htd : t • d₂ = -(s • d₁) := by
              rw [hd₂_eq, smul_smul]
              have htl : t * μ = -s := by dsimp only [lam] at ht_mul; linarith
              rw [htl, neg_smul]
            have hsub : C_dom[k.val + 1]'hk1 + t • d₂ =
                (1 - t) • C_dom[k.val + 1]'hk1 + t • C_dom[k.val + 2]'hk2 := by
              dsimp only [d₂, m₂, d]
              ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
            dsimp only [p]
            rw [← hsub, htd, sub_eq_add_neg]
          have hp_eq : p = C_dom[k.val + 1]'hk1 := hV_adj k.val hk2 ⟨hp1, hp2⟩
          have hsd0 : s • d₁ = 0 := sub_eq_self.mp hp_eq
          exact hd_ne m₁ ((smul_eq_zero.mp hsd0).resolve_left (ne_of_gt hs_pos))
        · exact hpos
      have hμN₁ : 0 < μ * N₁ := mul_pos hμ_pos hN₁
      obtain ⟨ε₁, hε₁, hlin₁⟩ :=
        evSmall_linear_pos N₁ (dot2D (u (k.val + 1) - u k.val) d₁) hN₁
      obtain ⟨ε₂, hε₂, hlin₂⟩ :=
        evSmall_linear_pos (μ * N₁) (dot2D (u (k.val + 2) - u (k.val + 1)) d₁) hμN₁
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hpos hle => ?_⟩
      have hle₁ : ε ≤ ε₁ := le_trans hle (min_le_left _ _)
      have hle₂ : ε ≤ ε₂ := le_trans hle (min_le_right _ _)
      refine ⟨?_, ?_, ?_⟩
      · intro p ⟨hp1, hp2⟩
        obtain ⟨α, ⟨hα0, hα1⟩, hp_eq1⟩ := (mem_seg_iff _ _ _).mp hp1
        obtain ⟨β, ⟨hβ0, _⟩, hp_eq2⟩ := (mem_seg_iff _ _ _).mp hp2
        let δ₁ := w_pt ε (k.val + 1) hk1 - w_pt ε k.val hk0
        let δ₂ := w_pt ε (k.val + 2) hk2 - w_pt ε (k.val + 1) hk1
        have hrel : (-(1 - α)) • δ₁ = β • δ₂ := by
          dsimp only [δ₁, δ₂]
          ext
          · have h1 := congrArg Prod.fst hp_eq1
            have h2 := congrArg Prod.fst hp_eq2
            simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at h1 h2 ⊢
            linarith
          · have h1 := congrArg Prod.snd hp_eq1
            have h2 := congrArg Prod.snd hp_eq2
            simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at h1 h2 ⊢
            linarith
        have hdot1 : dot2D δ₁ d₁ = N₁ + ε * dot2D (u (k.val + 1) - u k.val) d₁ := by
          dsimp only [δ₁, w_pt, d₁, m₁, d, N₁]
          simp only [dot2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        have hdot2 : dot2D δ₂ d₁ = μ * N₁ + ε * dot2D (u (k.val + 2) - u (k.val + 1)) d₁ := by
          have hd₂_def : C_dom[k.val + 2]'hk2 - C_dom[k.val + 1]'hk1 = d₂ := rfl
          have hw_diff : δ₂ = d₂ + ε • (u (k.val + 2) - u (k.val + 1)) := by
            dsimp only [δ₂, w_pt]
            rw [← hd₂_def]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          rw [hw_diff, hd₂_eq]
          dsimp only [N₁]
          simp only [dot2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        have hb1 : N₁ / 2 ≤ N₁ + ε * dot2D (u (k.val + 1) - u k.val) d₁ := hlin₁ ε hpos hle₁
        have hb2 : (μ * N₁) / 2 ≤ μ * N₁ + ε * dot2D (u (k.val + 2) - u (k.val + 1)) d₁ :=
          hlin₂ ε hpos hle₂
        have hpos1 : 0 < dot2D δ₁ d₁ := by linarith
        have hpos2 : 0 < dot2D δ₂ d₁ := by linarith
        have hdot_rel : -(1 - α) * dot2D δ₁ d₁ = β * dot2D δ₂ d₁ := by
          calc -(1 - α) * dot2D δ₁ d₁ = dot2D ((-(1 - α)) • δ₁) d₁ := by
                simp only [dot2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
            _ = dot2D (β • δ₂) d₁ := by rw [hrel]
            _ = β * dot2D δ₂ d₁ := by
                simp only [dot2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        have h1a : 0 ≤ 1 - α := by linarith
        have hβ_zero : β = 0 := by nlinarith
        rw [Set.mem_singleton_iff, hp_eq2, hβ_zero]
        simp
      · rw [Set.disjoint_left]
        intro p hpW hpV
        have hlt : det2D d₁ (p - C_dom[k.val + 1]'hk1) < 0 :=
          (hW_det_neg ε hpos m₁ p hpW).2
        obtain ⟨β, _, rfl⟩ := (mem_seg_iff _ _ _).mp hpV
        have hsub : ((1 - β) • C_dom[k.val + 1]'hk1 + β • C_dom[k.val + 2]'hk2) -
            C_dom[k.val + 1]'hk1 = β • d₂ := by
          dsimp only [d₂, m₂, d]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        rw [hsub, hd₂_eq] at hlt
        have hzero : det2D d₁ (β • (μ • d₁)) = 0 := by
          simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        linarith
      · rw [Set.disjoint_left]
        intro p hpW hpV
        have hlt : det2D d₂ (p - C_dom[k.val + 1]'hk1) < 0 :=
          (hW_det_neg ε hpos m₂ p hpW).1
        obtain ⟨β, _, rfl⟩ := (mem_seg_iff _ _ _).mp hpV
        have hsub : ((1 - β) • C_dom[k.val]'hk0 + β • C_dom[k.val + 1]'hk1) -
            C_dom[k.val + 1]'hk1 = (-(1 - β)) • d₁ := by
          dsimp only [d₁, m₁, d]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        rw [hsub, hd₂_eq] at hlt
        have hzero : det2D (μ • d₁) ((-(1 - β)) • d₁) = 0 := by
          simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        linarith
    · 
      let L_k : ℝ := det2D d₁ (u (k.val + 2) - u (k.val + 1)) +
        det2D (u (k.val + 1) - u k.val) d₂
      let Q_k : ℝ := det2D (u (k.val + 1) - u k.val) (u (k.val + 2) - u (k.val + 1))
      obtain ⟨ε_q, hε_q, hquad⟩ := evSmall_quad_ne_zero Δ L_k Q_k hΔ
      obtain ⟨ε_r1, hε_r1, hlin_r1⟩ :=
        evSmall_linear_pos |Δ| (-det2D d₂ (u k.val)) (abs_pos.mpr hΔ)
      obtain ⟨ε_r2, hε_r2, hlin_r2⟩ :=
        evSmall_linear_pos |Δ| (-det2D d₁ (u (k.val + 2))) (abs_pos.mpr hΔ)
      refine ⟨min ε_q (min ε_r1 ε_r2), lt_min hε_q (lt_min hε_r1 hε_r2), fun ε hpos hle => ?_⟩
      have hle_q : ε ≤ ε_q := le_trans hle (min_le_left _ _)
      have hle_r1 : ε ≤ ε_r1 := le_trans hle (le_trans (min_le_right _ _) (min_le_left _ _))
      have hle_r2 : ε ≤ ε_r2 := le_trans hle (le_trans (min_le_right _ _) (min_le_right _ _))
      refine ⟨?_, ?_, ?_⟩
      · intro p ⟨hp1, hp2⟩
        obtain ⟨α, _, hp_eq1⟩ := (mem_seg_iff _ _ _).mp hp1
        obtain ⟨β, _, hp_eq2⟩ := (mem_seg_iff _ _ _).mp hp2
        let δ₁ := w_pt ε (k.val + 1) hk1 - w_pt ε k.val hk0
        let δ₂ := w_pt ε (k.val + 2) hk2 - w_pt ε (k.val + 1) hk1
        have hrel : (-(1 - α)) • δ₁ = β • δ₂ := by
          dsimp only [δ₁, δ₂]
          ext
          · have h1 := congrArg Prod.fst hp_eq1
            have h2 := congrArg Prod.fst hp_eq2
            simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at h1 h2 ⊢
            linarith
          · have h1 := congrArg Prod.snd hp_eq1
            have h2 := congrArg Prod.snd hp_eq2
            simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at h1 h2 ⊢
            linarith
        have hdet_exp : det2D δ₁ δ₂ = Δ + ε * L_k + ε ^ 2 * Q_k := by
          dsimp only [δ₁, δ₂, w_pt, Δ, L_k, Q_k, d₁, d₂, m₁, m₂, d]
          simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        have hdet_ne : det2D δ₁ δ₂ ≠ 0 := by
          rw [hdet_exp]; exact hquad ε hpos hle_q
        have hβ_det : β * det2D δ₁ δ₂ = 0 := by
          calc β * det2D δ₁ δ₂ = det2D δ₁ (β • δ₂) := by
                simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
            _ = det2D δ₁ ((-(1 - α)) • δ₁) := by rw [← hrel]
            _ = 0 := by
                simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        have hβ_zero : β = 0 := (mul_eq_zero.mp hβ_det).resolve_right hdet_ne
        rw [Set.mem_singleton_iff, hp_eq2, hβ_zero]
        simp
      · rw [Set.disjoint_left]
        intro p hpW hpV
        obtain ⟨α, ⟨hα0, hα1⟩, hp_eq1⟩ := (mem_seg_iff _ _ _).mp hpW
        obtain ⟨β, ⟨hβ0, _⟩, hp_eq2⟩ := (mem_seg_iff _ _ _).mp hpV
        rcases lt_or_gt_of_ne hΔ with hΔ_neg | hΔ_pos
        · have habs : |Δ| = -Δ := abs_of_neg hΔ_neg
          have hr1 : |Δ| / 2 ≤ |Δ| + ε * (-det2D d₂ (u k.val)) := hlin_r1 ε hpos hle_r1
          rw [habs] at hr1
          have hc1 : 0 < (-Δ) + ε * (-det2D d₂ (u k.val)) := by linarith
          have hc2 : 0 < ε * (-det2D d₂ (u (k.val + 1))) :=
            mul_pos hpos (by linarith [(hOut m₂).1])
          have hid : (1 - α) * ((-Δ) + ε * (-det2D d₂ (u k.val))) +
              α * (ε * (-det2D d₂ (u (k.val + 1)))) = 0 := by
            have heq_fst := (congrArg Prod.fst hp_eq1).symm.trans (congrArg Prod.fst hp_eq2)
            have heq_snd := (congrArg Prod.snd hp_eq1).symm.trans (congrArg Prod.snd hp_eq2)
            dsimp only [w_pt] at heq_fst heq_snd
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] at heq_fst heq_snd
            have hrel_x : -(1 - α) * d₁.1 + ε * ((1 - α) * (u k.val).1 + α * (u (k.val + 1)).1) -
                β * d₂.1 = 0 := by
              dsimp only [d₁, d₂, m₁, m₂, d]
              simp only [Prod.fst_sub]; linarith
            have hrel_y : -(1 - α) * d₁.2 + ε * ((1 - α) * (u k.val).2 + α * (u (k.val + 1)).2) -
                β * d₂.2 = 0 := by
              dsimp only [d₁, d₂, m₁, m₂, d]
              simp only [Prod.snd_sub]; linarith
            dsimp only [Δ, det2D]
            linear_combination d₂.2 * hrel_x - d₂.1 * hrel_y
          have hneg_comb : (1 - α) * (-(((-Δ) + ε * (-det2D d₂ (u k.val))))) +
              α * (-(ε * (-det2D d₂ (u (k.val + 1))))) < 0 :=
            hConvNeg hα0 hα1 (by linarith) (by linarith)
          linarith
        · have hlt : det2D d₁ (p - C_dom[k.val + 1]'hk1) < 0 :=
            (hW_det_neg ε hpos m₁ p hpW).2
          have hge : 0 ≤ det2D d₁ (p - C_dom[k.val + 1]'hk1) := by
            rw [hp_eq2]
            have hid : det2D d₁
                (((1 - β) • C_dom[k.val + 1]'hk1 + β • C_dom[k.val + 2]'hk2) -
                  C_dom[k.val + 1]'hk1) = β * Δ := by
              dsimp only [Δ, d₂, m₂, d]
              simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              ring
            rw [hid]
            exact mul_nonneg hβ0 (le_of_lt hΔ_pos)
          linarith
      · rw [Set.disjoint_left]
        intro p hpW hpV
        obtain ⟨α, ⟨hα0, hα1⟩, hp_eq1⟩ := (mem_seg_iff _ _ _).mp hpW
        obtain ⟨β, ⟨_, hβ1⟩, hp_eq2⟩ := (mem_seg_iff _ _ _).mp hpV
        rcases lt_or_gt_of_ne hΔ with hΔ_neg | hΔ_pos
        · have habs : |Δ| = -Δ := abs_of_neg hΔ_neg
          have hr2 : |Δ| / 2 ≤ |Δ| + ε * (-det2D d₁ (u (k.val + 2))) := hlin_r2 ε hpos hle_r2
          rw [habs] at hr2
          have hc1 : 0 < (-Δ) + ε * (-det2D d₁ (u (k.val + 2))) := by linarith
          have hc2 : 0 < ε * (-det2D d₁ (u (k.val + 1))) :=
            mul_pos hpos (by linarith [(hOut m₁).2])
          have hid : α * ((-Δ) + ε * (-det2D d₁ (u (k.val + 2)))) +
              (1 - α) * (ε * (-det2D d₁ (u (k.val + 1)))) = 0 := by
            have heq_fst := (congrArg Prod.fst hp_eq1).symm.trans (congrArg Prod.fst hp_eq2)
            have heq_snd := (congrArg Prod.snd hp_eq1).symm.trans (congrArg Prod.snd hp_eq2)
            dsimp only [w_pt] at heq_fst heq_snd
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] at heq_fst heq_snd
            have hrel_x : (1 - β) * d₁.1 + α * d₂.1 +
                ε * ((1 - α) * (u (k.val + 1)).1 + α * (u (k.val + 2)).1) = 0 := by
              dsimp only [d₁, d₂, m₁, m₂, d]
              simp only [Prod.fst_sub]; linarith
            have hrel_y : (1 - β) * d₁.2 + α * d₂.2 +
                ε * ((1 - α) * (u (k.val + 1)).2 + α * (u (k.val + 2)).2) = 0 := by
              dsimp only [d₁, d₂, m₁, m₂, d]
              simp only [Prod.snd_sub]; linarith
            dsimp only [Δ, det2D]
            linear_combination d₁.2 * hrel_x - d₁.1 * hrel_y
          have hneg_comb : (1 - α) * (-(ε * (-det2D d₁ (u (k.val + 1))))) +
              α * (-(((-Δ) + ε * (-det2D d₁ (u (k.val + 2)))))) < 0 :=
            hConvNeg hα0 hα1 (by linarith) (by linarith)
          linarith
        · have hlt : det2D d₂ (p - C_dom[k.val + 1]'hk1) < 0 :=
            (hW_det_neg ε hpos m₂ p hpW).1
          have hge : 0 ≤ det2D d₂ (p - C_dom[k.val + 1]'hk1) := by
            rw [hp_eq2]
            have hid : det2D d₂
                (((1 - β) • C_dom[k.val]'hk0 + β • C_dom[k.val + 1]'hk1) -
                  C_dom[k.val + 1]'hk1) = (1 - β) * Δ := by
              dsimp only [Δ, d₁, m₁, d]
              simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              ring
            rw [hid]
            exact mul_nonneg (by linarith) (le_of_lt hΔ_pos)
          linarith

  
  obtain ⟨ε, hε_pos, hAllEv⟩ :=
    evSmall_and hEv_xint (evSmall_and hEv_collar (evSmall_and hEv_nonadj hEv_adj))
  obtain ⟨hx_int, hCollar_ev, hNonadj_ev, hAdj_ev⟩ := hAllEv ε hε_pos le_rfl

  let P_out : List (ℝ × ℝ) := cmOuterPoly C_dom ε
  have hLenP : P_out.length = M := by
    simp [P_out, cmOuterPoly, M]
  have hP_get : ∀ (m : ℕ) (hmP : m < P_out.length) (hmM : m < M),
      P_out[m]'hmP = w_pt ε m hmM := by
    intro m hmP hmM
    simp [P_out, cmOuterPoly, w_pt, u]

  have hDisj_WV : ∀ i j : Fin (M - 1), Disjoint (W_seg ε i) (V_seg j) := by
    intro i j
    by_cases hij_eq : i.val = j.val
    · have hij_fin : i = j := Fin.ext hij_eq
      rw [hij_fin]
      exact hDisj_same ε hε_pos j
    · by_cases hij1 : i.val + 1 = j.val
      · have h := (hAdj_ev ⟨i.val, by omega⟩).2.1
        have heq1 : (⟨i.val, by omega⟩ : Fin (M - 1)) = i := by apply Fin.ext; rfl
        have heq2 : (⟨i.val + 1, by omega⟩ : Fin (M - 1)) = j := by apply Fin.ext; exact hij1
        rwa [heq1, heq2] at h
      · by_cases hji1 : j.val + 1 = i.val
        · have h := (hAdj_ev ⟨j.val, by omega⟩).2.2
          have heq1 : (⟨j.val + 1, by omega⟩ : Fin (M - 1)) = i := by apply Fin.ext; exact hji1
          have heq2 : (⟨j.val, by omega⟩ : Fin (M - 1)) = j := by apply Fin.ext; rfl
          rwa [heq1, heq2] at h
        · by_cases hij2 : i.val + 2 ≤ j.val
          · exact (hNonadj_ev i j hij2).2.1
          · exact (hNonadj_ev j i (by omega)).2.2

  
  have hw0_eq : w_pt ε 0 h0_dom = (-2 * δ, (C_dom[0]'h0_dom).2 - ε) := by
    dsimp only [w_pt]
    rw [hu0]
    ext
    · simp [hv0_x]
    · simp; ring
  have hwL_eq : w_pt ε (M - 1) hM1_dom = (-2 * δ, (C_dom[M - 1]'hM1_dom).2 + ε) := by
    dsimp only [w_pt]
    rw [huL]
    ext
    · rw [hGetEq C_dom (M - 1) (C_dom.length - 1) hM1_dom hM1_dom rfl]
      simp [hvlast_x]
    · simp

  have hw0_x : (w_pt ε 0 h0_dom).1 = -2 * δ := by rw [hw0_eq]
  have hwL_x : (w_pt ε (M - 1) hM1_dom).1 = -2 * δ := by rw [hwL_eq]
  have hw0_y_lt : (w_pt ε 0 h0_dom).2 < (C_dom[0]'h0_dom).2 := by rw [hw0_eq]; linarith
  have hwL_y_gt : (C_dom[M - 1]'hM1_dom).2 < (w_pt ε (M - 1) hM1_dom).2 := by
    rw [hwL_eq]; linarith

  
  have seg_wall_left : ∀ {a b p : ℝ × ℝ}, a.1 = -2 * δ → -2 * δ < b.1 →
      p ∈ segment ℝ a b → p.1 = -2 * δ → p = a := by
    intro a b p ha hb hp hpx
    obtain ⟨α, ⟨_, _⟩, rfl⟩ := (mem_seg_iff a b p).mp hp
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ha] at hpx
    have hmul0 : α * (b.1 + 2 * δ) = 0 := by linarith
    have hα0 : α = 0 := (mul_eq_zero.mp hmul0).resolve_right (by linarith)
    rw [hα0]; simp

  have seg_wall_right : ∀ {a b p : ℝ × ℝ}, -2 * δ < a.1 → b.1 = -2 * δ →
      p ∈ segment ℝ a b → p.1 = -2 * δ → p = b := by
    intro a b p ha hb hp hpx
    rw [segment_symm] at hp
    exact seg_wall_left hb ha hp hpx

  have seg_gt_x : ∀ {a b p : ℝ × ℝ} {c : ℝ}, c < a.1 → c < b.1 →
      p ∈ segment ℝ a b → c < p.1 := by
    intro a b p c ha hb hp
    obtain ⟨α, ⟨hα0, hα1⟩, rfl⟩ := (mem_seg_iff a b p).mp hp
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have h := hConvNeg hα0 hα1 (show c - a.1 < 0 by linarith) (show c - b.1 < 0 by linarith)
    linarith

  have seg_on_wall : ∀ {a b p : ℝ × ℝ}, a.1 = -2 * δ → b.1 = -2 * δ →
      p ∈ segment ℝ a b → p.1 = -2 * δ ∧ min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2 := by
    intro a b p ha hb hp
    obtain ⟨α, ⟨hα0, hα1⟩, rfl⟩ := (mem_seg_iff a b p).mp hp
    have h1a : 0 ≤ 1 - α := by linarith
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ha, hb]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc min a.2 b.2 = (1 - α) * min a.2 b.2 + α * min a.2 b.2 := by ring
        _ ≤ (1 - α) * a.2 + α * b.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) h1a)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hα0)
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc (1 - α) * a.2 + α * b.2
          ≤ (1 - α) * max a.2 b.2 + α * max a.2 b.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1a)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hα0)
        _ = max a.2 b.2 := by ring

  have seg_y_le_left : ∀ {a b p : ℝ × ℝ}, a.2 < b.2 → p ∈ segment ℝ a b →
      p.2 ≤ a.2 → p = a := by
    intro a b p hab hp hpy
    obtain ⟨α, ⟨hα0, _⟩, rfl⟩ := (mem_seg_iff a b p).mp hp
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hpy
    have hα_nonpos : α * (b.2 - a.2) ≤ 0 := by linarith
    have hα_nonneg : 0 ≤ α * (b.2 - a.2) := mul_nonneg hα0 (by linarith)
    have hα0' : α = 0 :=
      (mul_eq_zero.mp (le_antisymm hα_nonpos hα_nonneg)).resolve_right (by linarith)
    rw [hα0']; simp

  have seg_y_ge_right : ∀ {a b p : ℝ × ℝ}, a.2 < b.2 → p ∈ segment ℝ a b →
      b.2 ≤ p.2 → p = b := by
    intro a b p hab hp hpy
    obtain ⟨α, ⟨_, hα1⟩, rfl⟩ := (mem_seg_iff a b p).mp hp
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hpy
    have h1a : 0 ≤ 1 - α := by linarith
    have h_nonpos : (1 - α) * (b.2 - a.2) ≤ 0 := by linarith
    have h_nonneg : 0 ≤ (1 - α) * (b.2 - a.2) := mul_nonneg h1a (by linarith)
    have h1a0 : 1 - α = 0 :=
      (mul_eq_zero.mp (le_antisymm h_nonpos h_nonneg)).resolve_right (by linarith)
    have hα_eq : α = 1 := by linarith
    rw [hα_eq]; simp

  
  have hw1_gt : -δ < (w_pt ε 1 h1_dom).1 :=
    hx_int ⟨1, h1_dom⟩ (by dsimp only; omega) (by dsimp only; omega)
  have hwM2_gt : -δ < (w_pt ε (M - 2) hM2_dom).1 :=
    hx_int ⟨M - 2, hM2_dom⟩ (by dsimp only; omega) (by dsimp only; omega)

  have hW0_wall : ∀ p ∈ W_seg ε ⟨0, by omega⟩, p.1 = -2 * δ → p = w_pt ε 0 h0_dom :=
    fun p hp hpx => seg_wall_left hw0_x (by linarith) hp hpx

  have hWM2_wall : ∀ p ∈ W_seg ε ⟨M - 2, by omega⟩, p.1 = -2 * δ → p = w_pt ε (M - 1) hM1_dom := by
    intro p hp hpx
    have hseg : W_seg ε ⟨M - 2, by omega⟩ =
        segment ℝ (w_pt ε (M - 2) hM2_dom) (w_pt ε (M - 1) hM1_dom) := by
      dsimp only [W_seg, w_pt]
      congr 1
      rw [hGetEq C_dom (M - 2 + 1) (M - 1) _ hM1_dom (by omega),
          show M - 2 + 1 = M - 1 by omega]
    rw [hseg] at hp
    exact seg_wall_right (by linarith) hwL_x hp hpx

  have hWk_gt_neg_delta : ∀ (k : Fin (M - 1)), k.val ≠ 0 → k.val ≠ M - 2 →
      ∀ p ∈ W_seg ε k, -δ < p.1 := by
    intro k hk0 hkM2 p hp
    have h1 : -δ < (w_pt ε k.val (Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))).1 :=
      hx_int ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩ hk0 (by dsimp only; omega)
    have h2 : -δ < (w_pt ε (k.val + 1) (Nat.add_lt_of_lt_sub k.isLt)).1 :=
      hx_int ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ (by dsimp only; omega) (by dsimp only; omega)
    exact seg_gt_x h1 h2 hp

  have hV_wall : ∀ (m : Fin (M - 1)) (p : ℝ × ℝ), p ∈ V_seg m → p.1 = -2 * δ →
      p = C_dom[0]'h0_dom ∨ p = C_dom[M - 1]'hM1_dom := by
    intro m p hp hpx
    by_cases hm0 : m.val = 0
    · left
      have hseg : V_seg m = segment ℝ (C_dom[0]'h0_dom) (C_dom[1]'h1_dom) := by
        dsimp only [V_seg]
        rw [hGetEq C_dom m.val 0 _ h0_dom hm0,
            hGetEq C_dom (m.val + 1) 1 _ h1_dom (by omega)]
      rw [hseg] at hp
      exact seg_wall_left hv0_x (by rw [hv1_x]; linarith) hp hpx
    · by_cases hmM2 : m.val = M - 2
      · right
        have hseg : V_seg m = segment ℝ (C_dom[M - 2]'hM2_dom) (C_dom[M - 1]'hM1_dom) := by
          dsimp only [V_seg]
          rw [hGetEq C_dom m.val (M - 2) _ hM2_dom hmM2,
              hGetEq C_dom (m.val + 1) (M - 1) _ hM1_dom (by omega)]
        rw [hseg] at hp
        have hvpen_x' : (C_dom[M - 2]'hM2_dom).1 = 0 := hvpen_x
        have hvlast_x' : (C_dom[M - 1]'hM1_dom).1 = -2 * δ := hvlast_x
        exact seg_wall_right (by rw [hvpen_x']; linarith) hvlast_x' hp hpx
      · exfalso
        have h1 : -2 * δ < (C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _))).1 := by
          have := hInt_nonneg ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)⟩ hm0
            (by dsimp only; omega)
          linarith
        have h2 : -2 * δ < (C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt)).1 := by
          have := hInt_nonneg ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩
            (by dsimp only; omega) (by dsimp only; omega)
          linarith
        have hgt := seg_gt_x h1 h2 hp
        linarith

  
  let W_close : Set (ℝ × ℝ) := segment ℝ (w_pt ε (M - 1) hM1_dom) (w_pt ε 0 h0_dom)
  have hP_edge_char : ∀ i : Fin P_out.length,
      let e_i := segment ℝ (P_out[i.val]'i.isLt)
        (P_out[(i.val + 1) % P_out.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
      (∀ hi : i.val < M - 1, e_i = W_seg ε ⟨i.val, hi⟩) ∧
      (i.val = M - 1 → e_i = W_close) := by
    intro i
    constructor
    · intro hi
      have hm1 : (i.val + 1) % P_out.length = i.val + 1 :=
        Nat.mod_eq_of_lt (by omega)
      dsimp only [W_seg]
      rw [hP_get i.val i.isLt (by omega),
          hGetEq P_out _ (i.val + 1) _ (by omega) hm1,
          hP_get (i.val + 1) (by omega) (by omega)]
    · intro hiL
      have hm0 : (i.val + 1) % P_out.length = 0 := by
        rw [show i.val + 1 = P_out.length by omega, Nat.mod_self]
      dsimp only [W_close]
      rw [hGetEq P_out i.val (M - 1) i.isLt (by omega) hiL,
          hP_get (M - 1) (by omega) hM1_dom,
          hGetEq P_out _ 0 _ (by omega) hm0,
          hP_get 0 (by omega) h0_dom]

  have hSimple_Pout : IsSimplePoly2D P_out := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i.val < M - 1
      · have hm1 : (i.val + 1) % P_out.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hP_get i.val i.isLt (by omega),
            hGetEq P_out _ (i.val + 1) _ (by omega) hm1,
            hP_get (i.val + 1) (by omega) (by omega)]
        exact (hCollar_ev ⟨i.val, hi⟩).1
      · have hiL : i.val = M - 1 := by omega
        have hm0 : (i.val + 1) % P_out.length = 0 := by
          rw [show i.val + 1 = P_out.length by omega, Nat.mod_self]
        rw [hGetEq P_out i.val (M - 1) i.isLt (by omega) hiL,
            hP_get (M - 1) (by omega) hM1_dom,
            hGetEq P_out _ 0 _ (by omega) hm0,
            hP_get 0 (by omega) h0_dom]
        intro hEq
        have hy := congrArg Prod.snd hEq
        have hvlast_y : (C_dom[C_dom.length - 1]'hM1_dom).2 = (C_dom[M - 1]'hM1_dom).2 := rfl
        linarith
    · intro i
      by_cases hi2 : i.val < M - 2
      · have hm1 : (i.val + 1) % P_out.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hm2 : (i.val + 2) % P_out.length = i.val + 2 := Nat.mod_eq_of_lt (by omega)
        have he1 : segment ℝ (P_out[i.val]'i.isLt)
            (P_out[(i.val + 1) % P_out.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            W_seg ε ⟨i.val, by omega⟩ := (hP_edge_char i).1 (by omega)
        have he2 : segment ℝ
            (P_out[(i.val + 1) % P_out.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
            (P_out[(i.val + 2) % P_out.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            W_seg ε ⟨i.val + 1, by omega⟩ := by
          dsimp only [W_seg]
          rw [hGetEq P_out _ (i.val + 1) _ (by omega) hm1,
              hP_get (i.val + 1) (by omega) (by omega),
              hGetEq P_out _ (i.val + 2) _ (by omega) hm2,
              hP_get (i.val + 2) (by omega) (by omega)]
        rw [he1, he2, hGetEq P_out _ (i.val + 1) _ (by omega) hm1,
            hP_get (i.val + 1) (by omega) (by omega)]
        exact (hAdj_ev ⟨i.val, hi2⟩).1
      · by_cases hiM2 : i.val = M - 2
        · have hm1 : (i.val + 1) % P_out.length = M - 1 := by
            rw [show i.val + 1 = M - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          have hm2 : (i.val + 2) % P_out.length = 0 := by
            rw [show i.val + 2 = P_out.length by omega, Nat.mod_self]
          have he1 : segment ℝ (P_out[i.val]'i.isLt)
              (P_out[(i.val + 1) % P_out.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
              W_seg ε ⟨M - 2, by omega⟩ := by
            rw [(hP_edge_char i).1 (by omega)]
            congr 1; apply Fin.ext; exact hiM2
          have he2 : segment ℝ
              (P_out[(i.val + 1) % P_out.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
              (P_out[(i.val + 2) % P_out.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
              W_close := by
            dsimp only [W_close]
            rw [hGetEq P_out _ (M - 1) _ (by omega) hm1,
                hP_get (M - 1) (by omega) hM1_dom,
                hGetEq P_out _ 0 _ (by omega) hm2,
                hP_get 0 (by omega) h0_dom]
          rw [he1, he2, hGetEq P_out _ (M - 1) _ (by omega) hm1,
              hP_get (M - 1) (by omega) hM1_dom]
          rintro p ⟨hp1, hp2⟩
          rw [Set.mem_singleton_iff]
          exact hWM2_wall p hp1 (seg_on_wall hwL_x hw0_x hp2).1
        · have hiM1 : i.val = M - 1 := by omega
          have hm1 : (i.val + 1) % P_out.length = 0 := by
            rw [show i.val + 1 = P_out.length by omega, Nat.mod_self]
          have hm2 : (i.val + 2) % P_out.length = 1 := by
            have h1 : i.val + 2 = 1 + P_out.length := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have he1 := (hP_edge_char i).2 hiM1
          have he2 : segment ℝ
              (P_out[(i.val + 1) % P_out.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
              (P_out[(i.val + 2) % P_out.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
              W_seg ε ⟨0, by omega⟩ := by
            dsimp only [W_seg]
            rw [hGetEq P_out _ 0 _ (by omega) hm1,
                hP_get 0 (by omega) h0_dom,
                hGetEq P_out _ 1 _ (by omega) hm2,
                hP_get 1 (by omega) h1_dom]
          rw [he1, he2, hGetEq P_out _ 0 _ (by omega) hm1,
              hP_get 0 (by omega) h0_dom]
          rintro p ⟨hp1, hp2⟩
          rw [Set.mem_singleton_iff]
          exact hW0_wall p hp2 (seg_on_wall hwL_x hw0_x hp1).1
    · have hNonAdjPair : ∀ i j : Fin P_out.length,
          i.val < j.val →
          (i.val + 1) % P_out.length ≠ j.val →
          (j.val + 1) % P_out.length ≠ i.val →
          Disjoint
            (segment ℝ (P_out[i.val]'i.isLt)
              (P_out[(i.val + 1) % P_out.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
            (segment ℝ (P_out[j.val]'j.isLt)
              (P_out[(j.val + 1) % P_out.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) := by
        intro i j hij hne_ij hne_ji
        have hmodi : (i.val + 1) % P_out.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        by_cases hj : j.val < M - 1
        · rw [(hP_edge_char i).1 (by omega), (hP_edge_char j).1 hj]
          exact (hNonadj_ev ⟨i.val, by omega⟩ ⟨j.val, hj⟩ (by dsimp only; omega)).1
        · have hjL : j.val = M - 1 := by omega
          have hmodj : (j.val + 1) % P_out.length = 0 := by
            rw [show j.val + 1 = P_out.length by omega, Nat.mod_self]
          have hi_ne0 : i.val ≠ 0 := by rw [hmodj] at hne_ji; exact hne_ji.symm
          have hi_neM2 : i.val ≠ M - 2 := by rw [hmodi, hjL] at hne_ij; omega
          rw [(hP_edge_char i).1 (by omega), (hP_edge_char j).2 hjL, Set.disjoint_left]
          intro p hpW hpC
          have hgt := hWk_gt_neg_delta ⟨i.val, by omega⟩ hi_ne0 hi_neM2 p hpW
          have heq := (seg_on_wall hwL_x hw0_x hpC).1
          linarith
      intro i j hij hne_ij hne_ji
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hNonAdjPair i j hlt hne_ij hne_ji
      · exact (hNonAdjPair j i hgt hne_ji hne_ij).symm

  have hChain_dom_not_out : ∀ (h0c : 0 < C_dom.length) (hLc : C_dom.length - 1 < C_dom.length),
      ∀ p ∈ cmOpenChainSet C_dom,
        p = C_dom[0]'h0c ∨ p = C_dom[C_dom.length - 1]'hLc ∨ p ∉ polyEdgeSet2D P_out := by
    intro h0c hLc p hpChain
    by_cases hp0 : p = C_dom[0]'h0c
    · exact Or.inl hp0
    · by_cases hpL : p = C_dom[C_dom.length - 1]'hLc
      · exact Or.inr (Or.inl hpL)
      · right; right
        intro hpOut
        obtain ⟨m, hpV⟩ := Set.mem_iUnion.mp hpChain
        obtain ⟨i, hpE⟩ := Set.mem_iUnion.mp hpOut
        by_cases hi : i.val < M - 1
        · rw [(hP_edge_char i).1 hi] at hpE
          exact Set.disjoint_left.mp (hDisj_WV ⟨i.val, hi⟩ m) hpE hpV
        · have hiL : i.val = M - 1 := by omega
          rw [(hP_edge_char i).2 hiL] at hpE
          have hpx : p.1 = -2 * δ := (seg_on_wall hwL_x hw0_x hpE).1
          rcases hV_wall m p hpV hpx with h0_eq | hL_eq
          · exact hp0 h0_eq
          · exact hpL hL_eq

  
  have hW_disj_diskTgt : ∀ k : Fin (M - 1), Disjoint (W_seg ε k) (jordanDisk2D C_tgt) := by
    intro k
    rw [Set.disjoint_left]
    intro p hpW hpD
    obtain ⟨hp_le_nd, hdet0_ge, hdetL_ge, _⟩ := hDiskTgt p hpD
    by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk_eq] at hpW
      have hlt := (hW_det_neg ε hε_pos ⟨0, by omega⟩ p hpW).1
      dsimp only [d] at hlt
      linarith
    · by_cases hkM2 : k.val = M - 2
      · have hk_eq : k = ⟨M - 2, by omega⟩ := Fin.ext hkM2
        rw [hk_eq] at hpW
        have hlt := (hW_det_neg ε hε_pos ⟨M - 2, by omega⟩ p hpW).1
        dsimp only [d] at hlt
        rw [hGetEq C_dom (M - 2 + 1) (C_dom.length - 1) _ hM1_dom (by omega)] at hlt
        linarith
      · have hgt := hWk_gt_neg_delta k hk0 hkM2 p hpW
        linarith

  let T_top : Set (ℝ × ℝ) := segment ℝ (w_pt ε (M - 1) hM1_dom) (C_dom[M - 1]'hM1_dom)
  let T_bot : Set (ℝ × ℝ) := segment ℝ (C_dom[0]'h0_dom) (w_pt ε 0 h0_dom)

  have hTtop_diskTgt : ∀ p ∈ T_top, p ∈ jordanDisk2D C_tgt → p = C_dom[M - 1]'hM1_dom := by
    intro p hpT hpD
    have hvlast_x' : (C_dom[M - 1]'hM1_dom).1 = -2 * δ := hvlast_x
    have hpx : p.1 = -2 * δ := (seg_on_wall hwL_x hvlast_x' hpT).1
    have hp_seg : p ∈ segment ℝ (C_dom[0]'h0_dom) (C_dom[M - 1]'hM1_dom) :=
      (hDiskTgt p hpD).2.2.2 hpx.symm
    have hpy_le : p.2 ≤ max (C_dom[0]'h0_dom).2 (C_dom[M - 1]'hM1_dom).2 :=
      (seg_on_wall hv0_x hvlast_x' hp_seg).2.2
    rw [max_eq_right (le_of_lt hv0_lt_vlast)] at hpy_le
    dsimp only [T_top] at hpT
    rw [segment_symm] at hpT
    exact seg_y_le_left hwL_y_gt hpT hpy_le

  have hTbot_diskTgt : ∀ p ∈ T_bot, p ∈ jordanDisk2D C_tgt → p = C_dom[0]'h0_dom := by
    intro p hpT hpD
    have hpx : p.1 = -2 * δ := (seg_on_wall hv0_x hw0_x hpT).1
    have hp_seg : p ∈ segment ℝ (C_dom[0]'h0_dom) (C_dom[M - 1]'hM1_dom) :=
      (hDiskTgt p hpD).2.2.2 hpx.symm
    have hpy_ge : min (C_dom[0]'h0_dom).2 (C_dom[M - 1]'hM1_dom).2 ≤ p.2 :=
      (seg_on_wall hv0_x hvlast_x hp_seg).2.1
    rw [min_eq_left (le_of_lt hv0_lt_vlast)] at hpy_ge
    dsimp only [T_bot] at hpT
    rw [segment_symm] at hpT
    exact seg_y_ge_right hw0_y_lt hpT hpy_ge

  
  have hBandEdges : ∀ (C : List (ℝ × ℝ)) (hLenC : C.length = M)
      (h0C : 0 < C.length) (hLC : C.length - 1 < C.length),
      C[0]'h0C = C_dom[0]'h0_dom →
      C[C.length - 1]'hLC = C_dom[M - 1]'hM1_dom →
      let B := P_out ++ C.reverse
      B.length = 2 * M ∧
      (∀ (k : ℕ) (hkB : k < B.length),
        (∀ hkM : k < M, B[k]'hkB = w_pt ε k hkM) ∧
        (∀ hkge : M ≤ k, B[k]'hkB = C[2 * M - 1 - k]'(by omega))) ∧
      (∀ (k : ℕ) (hkB : k < B.length),
        let edge_k := segment ℝ (B[k]'hkB)
          (B[(k + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkB)))
        (∀ hk1 : k < M - 1, edge_k = W_seg ε ⟨k, hk1⟩) ∧
        (k = M - 1 → edge_k = T_top) ∧
        (∀ (_ : M ≤ k) (_ : k < 2 * M - 1),
          edge_k = segment ℝ (C[2 * M - 2 - k]'(by omega)) (C[2 * M - 2 - k + 1]'(by omega))) ∧
        (k = 2 * M - 1 → edge_k = T_bot)) := by
    intro C hLenC h0C hLC hC0 hCL B
    have hB_len : B.length = 2 * M := by
      simp only [B, List.length_append, List.length_reverse, hLenP, hLenC]; omega
    have hB_vert : ∀ (k : ℕ) (hkB : k < B.length),
        (∀ hkM : k < M, B[k]'hkB = w_pt ε k hkM) ∧
        (∀ hkge : M ≤ k, B[k]'hkB = C[2 * M - 1 - k]'(by omega)) := by
      intro k hkB
      constructor
      · intro hkM
        dsimp only [B]
        rw [List.getElem_append_left (by omega), hP_get k _ hkM]
      · intro hkge
        dsimp only [B]
        rw [List.getElem_append_right (by omega), List.getElem_reverse]
        exact hGetEq C _ _ _ _ (by omega)
    refine ⟨hB_len, hB_vert, ?_⟩
    intro k hkB
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hk1
      have hmod : (k + 1) % B.length = k + 1 := Nat.mod_eq_of_lt (by omega)
      dsimp only [W_seg]
      rw [(hB_vert k hkB).1 (by omega),
          hGetEq B _ (k + 1) _ (by omega) hmod,
          (hB_vert (k + 1) (by omega)).1 (by omega)]
    · intro hkM1
      have hmod : (k + 1) % B.length = M := by
        rw [show k + 1 = M by omega, Nat.mod_eq_of_lt (by omega)]
      dsimp only [T_top]
      rw [hGetEq B k (M - 1) hkB (by omega) hkM1,
          (hB_vert (M - 1) (by omega)).1 hM1_dom,
          hGetEq B _ M _ (by omega) hmod,
          (hB_vert M (by omega)).2 le_rfl,
          hGetEq C (2 * M - 1 - M) (C.length - 1) _ hLC (by omega),
          hCL]
    · intro hk_lo hk_hi
      have hmod : (k + 1) % B.length = k + 1 := Nat.mod_eq_of_lt (by omega)
      rw [(hB_vert k hkB).2 hk_lo,
          hGetEq B _ (k + 1) _ (by omega) hmod,
          (hB_vert (k + 1) (by omega)).2 (by omega),
          segment_symm]
      congr 1
      · exact hGetEq C _ _ _ _ (by omega)
      · exact hGetEq C _ _ _ _ (by omega)
    · intro hkLast
      have hmod : (k + 1) % B.length = 0 := by
        rw [show k + 1 = B.length by omega, Nat.mod_self]
      dsimp only [T_bot]
      rw [hGetEq B k (2 * M - 1) hkB (by omega) hkLast,
          (hB_vert (2 * M - 1) (by omega)).2 (by omega),
          hGetEq C (2 * M - 1 - (2 * M - 1)) 0 _ h0C (by omega),
          hC0,
          hGetEq B _ 0 _ (by omega) hmod,
          (hB_vert 0 (by omega)).1 h0_dom]

  
  have hBdry_btgt : ∀ p ∈ polyEdgeSet2D (P_out ++ C_tgt.reverse) \ cmOpenChainSet C_tgt,
      p ∉ jordanDisk2D C_tgt := by
    obtain ⟨hBtgt_len, _, hBtgt_edge⟩ :=
      hBandEdges C_tgt hLenEq h0_tgt hM1_tgt hCtgt_0 hCtgt_last
    rintro p ⟨hpEdge, hpNotChain⟩ hpDisk
    obtain ⟨i, hp_i⟩ := Set.mem_iUnion.mp hpEdge
    have hi_lt : i.val < 2 * M := by omega
    by_cases hR1 : i.val < M - 1
    · rw [(hBtgt_edge i.val i.isLt).1 hR1] at hp_i
      exact Set.disjoint_left.mp (hW_disj_diskTgt ⟨i.val, hR1⟩) hp_i hpDisk
    · by_cases hR2 : i.val = M - 1
      · rw [(hBtgt_edge i.val i.isLt).2.1 hR2] at hp_i
        have hp_eq := hTtop_diskTgt p hp_i hpDisk
        apply hpNotChain
        unfold cmOpenChainSet
        refine Set.mem_iUnion.mpr ⟨⟨C_tgt.length - 2, by omega⟩, ?_⟩
        rw [hp_eq, ← hCtgt_last]
        have hidx : C_tgt.length - 2 + 1 = C_tgt.length - 1 := by omega
        rw [hGetEq C_tgt (C_tgt.length - 2 + 1) (C_tgt.length - 1) _ hM1_tgt hidx]
        exact right_mem_segment ℝ _ _
      · by_cases hR3 : i.val < 2 * M - 1
        · rw [(hBtgt_edge i.val i.isLt).2.2.1 (by omega) hR3] at hp_i
          apply hpNotChain
          unfold cmOpenChainSet
          refine Set.mem_iUnion.mpr ⟨⟨2 * M - 2 - i.val, by omega⟩, hp_i⟩
        · have hR4 : i.val = 2 * M - 1 := by omega
          rw [(hBtgt_edge i.val i.isLt).2.2.2 hR4] at hp_i
          have hp_eq := hTbot_diskTgt p hp_i hpDisk
          apply hpNotChain
          unfold cmOpenChainSet
          refine Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩
          rw [hp_eq, ← hCtgt_0]
          exact left_mem_segment ℝ _ _

  
  have hDisj_Ttop_Tbot : Disjoint T_top T_bot := by
    rw [Set.disjoint_left]
    intro p hpTop hpBot
    have hvlast_x' : (C_dom[M - 1]'hM1_dom).1 = -2 * δ := hvlast_x
    have hy1 := (seg_on_wall hwL_x hvlast_x' hpTop).2.1
    have hy2 := (seg_on_wall hv0_x hw0_x hpBot).2.2
    rw [min_eq_right (le_of_lt hwL_y_gt)] at hy1
    rw [max_eq_left (le_of_lt hw0_y_lt)] at hy2
    linarith

  have hTtop_W : ∀ k : Fin (M - 1),
      (k.val = M - 2 → W_seg ε k ∩ T_top ⊆ {w_pt ε (M - 1) hM1_dom}) ∧
      (k.val ≠ M - 2 → Disjoint (W_seg ε k) T_top) := by
    intro k
    have hvlast_x' : (C_dom[M - 1]'hM1_dom).1 = -2 * δ := hvlast_x
    constructor
    · intro hkM2 p ⟨hpW, hpT⟩
      have hk_eq : k = ⟨M - 2, by omega⟩ := Fin.ext hkM2
      rw [hk_eq] at hpW
      rw [Set.mem_singleton_iff]
      exact hWM2_wall p hpW (seg_on_wall hwL_x hvlast_x' hpT).1
    · intro hk_ne
      rw [Set.disjoint_left]
      intro p hpW hpT
      have hpx := (seg_on_wall hwL_x hvlast_x' hpT).1
      by_cases hk0 : k.val = 0
      · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk_eq] at hpW
        have hp_eq := hW0_wall p hpW hpx
        have hy_ge := (seg_on_wall hwL_x hvlast_x' hpT).2.1
        rw [min_eq_right (le_of_lt hwL_y_gt), hp_eq] at hy_ge
        linarith
      · have hgt := hWk_gt_neg_delta k hk0 hk_ne p hpW
        linarith

  have hTbot_W : ∀ k : Fin (M - 1),
      (k.val = 0 → T_bot ∩ W_seg ε k ⊆ {w_pt ε 0 h0_dom}) ∧
      (k.val ≠ 0 → Disjoint (W_seg ε k) T_bot) := by
    intro k
    constructor
    · intro hk0 p ⟨hpT, hpW⟩
      have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk_eq] at hpW
      rw [Set.mem_singleton_iff]
      exact hW0_wall p hpW (seg_on_wall hv0_x hw0_x hpT).1
    · intro hk_ne
      rw [Set.disjoint_left]
      intro p hpW hpT
      have hpx := (seg_on_wall hv0_x hw0_x hpT).1
      by_cases hkM2 : k.val = M - 2
      · have hk_eq : k = ⟨M - 2, by omega⟩ := Fin.ext hkM2
        rw [hk_eq] at hpW
        have hp_eq := hWM2_wall p hpW hpx
        have hy_le := (seg_on_wall hv0_x hw0_x hpT).2.2
        rw [max_eq_left (le_of_lt hw0_y_lt), hp_eq] at hy_le
        linarith
      · have hgt := hWk_gt_neg_delta k hk_ne hkM2 p hpW
        linarith

  
  have hBandSimple : ∀ (C : List (ℝ × ℝ)) (hLenC : C.length = M)
      (h0C : 0 < C.length) (hLC : C.length - 1 < C.length),
      IsSimplePoly2D C →
      C[0]'h0C = C_dom[0]'h0_dom →
      C[C.length - 1]'hLC = C_dom[M - 1]'hM1_dom →
      (∀ (k m : Fin (M - 1)),
        Disjoint (W_seg ε k) (segment ℝ (C[m.val]'(by omega)) (C[m.val + 1]'(by omega)))) →
      (∀ m : Fin (M - 1),
        T_top ∩ segment ℝ (C[m.val]'(by omega)) (C[m.val + 1]'(by omega)) ⊆
          {C_dom[M - 1]'hM1_dom}) →
      (∀ m : Fin (M - 1),
        T_bot ∩ segment ℝ (C[m.val]'(by omega)) (C[m.val + 1]'(by omega)) ⊆
          {C_dom[0]'h0_dom}) →
      IsSimplePoly2D (P_out ++ C.reverse) := by
    intro C hLenC h0C hLC hSimpleC hC0 hCL hDisjWC hTtopC hTbotC
    obtain ⟨hB_len, hB_vert, hB_edge⟩ := hBandEdges C hLenC h0C hLC hC0 hCL
    let EC : Fin (M - 1) → Set (ℝ × ℝ) := fun m =>
      segment ℝ (C[m.val]'(by omega)) (C[m.val + 1]'(by omega))
    have hv0_ne_vL : C_dom[0]'h0_dom ≠ C_dom[M - 1]'hM1_dom := by
      intro hEq
      have hy := congrArg Prod.snd hEq
      linarith
    
    have hEC_ne : ∀ m : Fin (M - 1), C[m.val]'(by omega) ≠ C[m.val + 1]'(by omega) := by
      intro m
      have hm0 : m.val < C.length := by omega
      have hm1 : m.val + 1 < C.length := by omega
      have hmod : (m.val + 1) % C.length = m.val + 1 := Nat.mod_eq_of_lt hm1
      have h := hSimpleC.2.1 ⟨m.val, hm0⟩
      dsimp only at h
      rwa [hGetEq C _ (m.val + 1) _ hm1 hmod] at h
    have hEC_adj : ∀ (m : ℕ) (hm2 : m + 2 < M),
        EC ⟨m, by omega⟩ ∩ EC ⟨m + 1, by omega⟩ ⊆ {C[m + 1]'(by omega)} := by
      intro m hm2
      have hm0 : m < C.length := by omega
      have hm1 : m + 1 < C.length := by omega
      have hm2' : m + 2 < C.length := by omega
      have hmod1 : (m + 1) % C.length = m + 1 := Nat.mod_eq_of_lt hm1
      have hmod2 : (m + 2) % C.length = m + 2 := Nat.mod_eq_of_lt hm2'
      have h := hSimpleC.2.2.1 ⟨m, hm0⟩
      dsimp only at h
      rwa [hGetEq C _ (m + 1) _ hm1 hmod1,
           hGetEq C _ (m + 2) _ hm2' hmod2] at h
    have hEC_nonadj : ∀ i j : Fin (M - 1), i.val + 2 ≤ j.val → Disjoint (EC i) (EC j) := by
      intro i j hij
      have hi0 : i.val < C.length := by omega
      have hi1 : i.val + 1 < C.length := by omega
      have hj0 : j.val < C.length := by omega
      have hj1 : j.val + 1 < C.length := by omega
      have hmodi : (i.val + 1) % C.length = i.val + 1 := Nat.mod_eq_of_lt hi1
      have hmodj : (j.val + 1) % C.length = j.val + 1 := Nat.mod_eq_of_lt hj1
      have h := hSimpleC.2.2.2 ⟨i.val, hi0⟩ ⟨j.val, hj0⟩
        (by dsimp only; omega)
        (by dsimp only; rw [hmodi]; omega)
        (by dsimp only; rw [hmodj]; omega)
      dsimp only at h
      rwa [hGetEq C _ (i.val + 1) _ hi1 hmodi,
           hGetEq C _ (j.val + 1) _ hj1 hmodj] at h
    
    have hvL_not_EC : ∀ m : Fin (M - 1), m.val ≠ M - 2 → C_dom[M - 1]'hM1_dom ∉ EC m := by
      intro m hm_ne hmem
      have hClose_mod : (C.length - 1 + 1) % C.length = 0 := by
        rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
      have hvL_in_close : C_dom[M - 1]'hM1_dom ∈
          segment ℝ (C[C.length - 1]'hLC)
            (C[(C.length - 1 + 1) % C.length]'(Nat.mod_lt _ h0C)) := by
        rw [hCL]; exact left_mem_segment ℝ _ _
      by_cases hm0 : m.val = 0
      · have hm_eq : m = ⟨0, by omega⟩ := Fin.ext hm0
        rw [hm_eq] at hmem
        have hmod2 : (C.length - 1 + 2) % C.length = 1 := by
          rw [show C.length - 1 + 2 = 1 + C.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        have hadj := hSimpleC.2.2.1 ⟨C.length - 1, hLC⟩
        dsimp only at hadj
        have hsub : C_dom[M - 1]'hM1_dom ∈
            ({C[(C.length - 1 + 1) % C.length]'(Nat.mod_lt _ h0C)} : Set (ℝ × ℝ)) := by
          apply hadj
          refine ⟨hvL_in_close, ?_⟩
          rw [hGetEq C _ 0 _ h0C hClose_mod, hGetEq C _ 1 _ (by omega) hmod2]
          exact hmem
        rw [Set.mem_singleton_iff, hGetEq C _ 0 _ h0C hClose_mod, hC0] at hsub
        exact hv0_ne_vL hsub.symm
      · have hmodi : (m.val + 1) % C.length = m.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hdisj := hSimpleC.2.2.2 ⟨m.val, by omega⟩ ⟨C.length - 1, hLC⟩
          (by dsimp only; omega)
          (by dsimp only; rw [hmodi]; omega)
          (by dsimp only; rw [hClose_mod]; omega)
        dsimp only at hdisj
        rw [hGetEq C _ (m.val + 1) _ (by omega) hmodi] at hdisj
        exact Set.disjoint_left.mp hdisj hmem hvL_in_close
    have hv0_not_EC : ∀ m : Fin (M - 1), m.val ≠ 0 → C_dom[0]'h0_dom ∉ EC m := by
      intro m hm_ne hmem
      have hClose_mod : (C.length - 1 + 1) % C.length = 0 := by
        rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
      have hv0_in_close : C_dom[0]'h0_dom ∈
          segment ℝ (C[C.length - 1]'hLC)
            (C[(C.length - 1 + 1) % C.length]'(Nat.mod_lt _ h0C)) := by
        rw [hGetEq C _ 0 _ h0C hClose_mod, hC0]; exact right_mem_segment ℝ _ _
      by_cases hmM2 : m.val = M - 2
      · have hm_eq : m = ⟨M - 2, by omega⟩ := Fin.ext hmM2
        rw [hm_eq] at hmem
        have hmod1 : (C.length - 2 + 1) % C.length = C.length - 1 := by
          rw [show C.length - 2 + 1 = C.length - 1 by omega, Nat.mod_eq_of_lt hLC]
        have hmod2 : (C.length - 2 + 2) % C.length = 0 := by
          rw [show C.length - 2 + 2 = C.length by omega, Nat.mod_self]
        have hadj := hSimpleC.2.2.1 ⟨C.length - 2, by omega⟩
        dsimp only at hadj
        have hsub : C_dom[0]'h0_dom ∈
            ({C[(C.length - 2 + 1) % C.length]'(Nat.mod_lt _ h0C)} : Set (ℝ × ℝ)) := by
          apply hadj
          refine ⟨?_, ?_⟩
          · rw [hGetEq C _ (C.length - 1) _ hLC hmod1]
            dsimp only [EC] at hmem
            rwa [hGetEq C (M - 2) (C.length - 2) _ (by omega) (by omega),
                 hGetEq C (M - 2 + 1) (C.length - 1) _ hLC (by omega)] at hmem
          · rw [hGetEq C _ (C.length - 1) _ hLC hmod1,
                hGetEq C _ 0 _ h0C hmod2]
            rw [hGetEq C _ 0 _ h0C hClose_mod] at hv0_in_close
            exact hv0_in_close
        rw [Set.mem_singleton_iff, hGetEq C _ (C.length - 1) _ hLC hmod1, hCL] at hsub
        exact hv0_ne_vL hsub
      · have hmodi : (m.val + 1) % C.length = m.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hdisj := hSimpleC.2.2.2 ⟨m.val, by omega⟩ ⟨C.length - 1, hLC⟩
          (by dsimp only; omega)
          (by dsimp only; rw [hmodi]; omega)
          (by dsimp only; rw [hClose_mod]; omega)
        dsimp only at hdisj
        rw [hGetEq C _ (m.val + 1) _ (by omega) hmodi] at hdisj
        exact Set.disjoint_left.mp hdisj hmem hv0_in_close

    have hDisj_Ttop_EC : ∀ m : Fin (M - 1), m.val ≠ M - 2 → Disjoint T_top (EC m) := by
      intro m hm_ne
      rw [Set.disjoint_left]
      intro p hpT hpEC
      have hp_eq : p = C_dom[M - 1]'hM1_dom :=
        Set.mem_singleton_iff.mp (hTtopC m ⟨hpT, hpEC⟩)
      rw [hp_eq] at hpEC
      exact hvL_not_EC m hm_ne hpEC

    have hDisj_Tbot_EC : ∀ m : Fin (M - 1), m.val ≠ 0 → Disjoint T_bot (EC m) := by
      intro m hm_ne
      rw [Set.disjoint_left]
      intro p hpT hpEC
      have hp_eq : p = C_dom[0]'h0_dom :=
        Set.mem_singleton_iff.mp (hTbotC m ⟨hpT, hpEC⟩)
      rw [hp_eq] at hpEC
      exact hv0_not_EC m hm_ne hpEC

    let B := P_out ++ C.reverse
    have hB_len' : B.length = 2 * M := hB_len
    refine ⟨by omega, ?_, ?_, ?_⟩
    · 
      intro i
      by_cases hR1 : i.val < M - 1
      · have hmod : (i.val + 1) % B.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [(hB_vert i.val i.isLt).1 (by omega),
            hGetEq B _ (i.val + 1) _ (by omega) hmod,
            (hB_vert (i.val + 1) (by omega)).1 (by omega)]
        exact (hCollar_ev ⟨i.val, hR1⟩).1
      · by_cases hR2 : i.val = M - 1
        · have hmod : (i.val + 1) % B.length = M := by
            rw [show i.val + 1 = M by omega, Nat.mod_eq_of_lt (by omega)]
          rw [hGetEq B i.val (M - 1) i.isLt (by omega) hR2,
              (hB_vert (M - 1) (by omega)).1 hM1_dom,
              hGetEq B _ M _ (by omega) hmod,
              (hB_vert M (by omega)).2 le_rfl,
              hGetEq C (2 * M - 1 - M) (C.length - 1) _ hLC (by omega),
              hCL]
          intro hEq
          have hy := congrArg Prod.snd hEq
          linarith
        · by_cases hR3 : i.val < 2 * M - 1
          · have hmod : (i.val + 1) % B.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [(hB_vert i.val i.isLt).2 (by omega),
                hGetEq B _ (i.val + 1) _ (by omega) hmod,
                (hB_vert (i.val + 1) (by omega)).2 (by omega)]
            intro hEq
            have hm_eq : C[2 * M - 2 - i.val]'(by omega) =
                C[2 * M - 2 - i.val + 1]'(by omega) := by
              rw [hGetEq C (2 * M - 2 - i.val) (2 * M - 1 - (i.val + 1)) _ (by omega) (by omega),
                  ← hEq,
                  hGetEq C (2 * M - 1 - i.val) (2 * M - 2 - i.val + 1) _ (by omega) (by omega)]
            exact hEC_ne ⟨2 * M - 2 - i.val, by omega⟩ hm_eq
          · have hR4 : i.val = 2 * M - 1 := by omega
            have hmod : (i.val + 1) % B.length = 0 := by
              rw [show i.val + 1 = B.length by omega, Nat.mod_self]
            rw [hGetEq B i.val (2 * M - 1) i.isLt (by omega) hR4,
                (hB_vert (2 * M - 1) (by omega)).2 (by omega),
                hGetEq C (2 * M - 1 - (2 * M - 1)) 0 _ h0C (by omega),
                hC0,
                hGetEq B _ 0 _ (by omega) hmod,
                (hB_vert 0 (by omega)).1 h0_dom]
            intro hEq
            have hy := congrArg Prod.snd hEq
            linarith
    · 
      intro i
      have hNextEdge : ∀ (k : ℕ) (hk : k < B.length),
          segment ℝ (B[(k + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)))
            (B[(k + 2) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk))) =
          segment ℝ (B[(k + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)))
            (B[((k + 1) % B.length + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk))) := by
        intro k hk
        have hmod2 : (k + 2) % B.length = ((k + 1) % B.length + 1) % B.length := by
          rw [Nat.add_mod ((k + 1) % B.length) 1, Nat.mod_mod, ← Nat.add_mod,
              show k + 1 + 1 = k + 2 from rfl]
        rw [hGetEq B ((k + 2) % B.length) (((k + 1) % B.length + 1) % B.length) _ _ hmod2]
      rw [hNextEdge i.val i.isLt]
      by_cases hkM2 : i.val < M - 2
      · have hmod1 : (i.val + 1) % B.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [(hB_edge i.val i.isLt).1 (by omega)]
        have he2 : segment ℝ
            (B[(i.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
            (B[((i.val + 1) % B.length + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            W_seg ε ⟨i.val + 1, by omega⟩ := by
          have h := (hB_edge ((i.val + 1) % B.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).1
            (by omega)
          rw [h]
          congr 1; apply Fin.ext; exact hmod1
        rw [he2, hGetEq B _ (i.val + 1) _ (by omega) hmod1,
            (hB_vert (i.val + 1) (by omega)).1 (by omega)]
        exact (hAdj_ev ⟨i.val, hkM2⟩).1
      · by_cases hk_eqM2 : i.val = M - 2
        · have hmod1 : (i.val + 1) % B.length = M - 1 := by
            rw [show i.val + 1 = M - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          have he1 : segment ℝ (B[i.val]'i.isLt)
              (B[(i.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
              W_seg ε ⟨M - 2, by omega⟩ := by
            rw [(hB_edge i.val i.isLt).1 (by omega)]
            congr 1; apply Fin.ext; exact hk_eqM2
          have he2 := (hB_edge ((i.val + 1) % B.length)
            (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2.1 hmod1
          rw [he1, he2, hGetEq B _ (M - 1) _ (by omega) hmod1,
              (hB_vert (M - 1) (by omega)).1 hM1_dom]
          exact (hTtop_W ⟨M - 2, by omega⟩).1 rfl
        · by_cases hk_eqM1 : i.val = M - 1
          · have hmod1 : (i.val + 1) % B.length = M := by
              rw [show i.val + 1 = M by omega, Nat.mod_eq_of_lt (by omega)]
            have he1 := (hB_edge i.val i.isLt).2.1 hk_eqM1
            have he2 : segment ℝ
                (B[(i.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
                (B[((i.val + 1) % B.length + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
                EC ⟨M - 2, by omega⟩ := by
              have h := (hB_edge ((i.val + 1) % B.length)
                (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2.2.1 (by omega) (by omega)
              rw [h]
              dsimp only [EC]
              congr 1
              · exact hGetEq C _ _ _ _ (by omega)
              · exact hGetEq C _ _ _ _ (by omega)
            rw [he1, he2, hGetEq B _ M _ (by omega) hmod1,
                (hB_vert M (by omega)).2 le_rfl,
                hGetEq C (2 * M - 1 - M) (C.length - 1) _ hLC (by omega),
                hCL]
            exact hTtopC ⟨M - 2, by omega⟩
          · by_cases hk_lt2M2 : i.val < 2 * M - 2
            · have hmod1 : (i.val + 1) % B.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              let m' : ℕ := 2 * M - 3 - i.val
              have hm'2 : m' + 2 < M := by omega
              have he1 : segment ℝ (B[i.val]'i.isLt)
                  (B[(i.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
                  EC ⟨m' + 1, by omega⟩ := by
                rw [(hB_edge i.val i.isLt).2.2.1 (by omega) (by omega)]
                dsimp only [EC]
                congr 1
                · exact hGetEq C _ _ _ _ (by omega)
                · exact hGetEq C _ _ _ _ (by omega)
              have he2 : segment ℝ
                  (B[(i.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
                  (B[((i.val + 1) % B.length + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
                  EC ⟨m', by omega⟩ := by
                rw [(hB_edge ((i.val + 1) % B.length)
                  (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2.2.1 (by omega) (by omega)]
                dsimp only [EC]
                congr 1
                · exact hGetEq C _ _ _ _ (by omega)
                · exact hGetEq C _ _ _ _ (by omega)
              rw [he1, he2, Set.inter_comm,
                  hGetEq B _ (i.val + 1) _ (by omega) hmod1,
                  (hB_vert (i.val + 1) (by omega)).2 (by omega),
                  hGetEq C (2 * M - 1 - (i.val + 1)) (m' + 1) _ (by omega) (by omega)]
              exact hEC_adj m' hm'2
            · by_cases hk_eq2M2 : i.val = 2 * M - 2
              · have hmod1 : (i.val + 1) % B.length = 2 * M - 1 := by
                  rw [show i.val + 1 = 2 * M - 1 by omega, Nat.mod_eq_of_lt (by omega)]
                have he1 : segment ℝ (B[i.val]'i.isLt)
                    (B[(i.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
                    EC ⟨0, by omega⟩ := by
                  rw [(hB_edge i.val i.isLt).2.2.1 (by omega) (by omega)]
                  dsimp only [EC]
                  congr 1
                  · exact hGetEq C _ _ _ _ (by omega)
                  · exact hGetEq C _ _ _ _ (by omega)
                have he2 := (hB_edge ((i.val + 1) % B.length)
                  (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2.2.2 hmod1
                rw [he1, he2, Set.inter_comm,
                    hGetEq B _ (2 * M - 1) _ (by omega) hmod1,
                    (hB_vert (2 * M - 1) (by omega)).2 (by omega),
                    hGetEq C (2 * M - 1 - (2 * M - 1)) 0 _ h0C (by omega),
                    hC0]
                exact hTbotC ⟨0, by omega⟩
              · have hk_eq2M1 : i.val = 2 * M - 1 := by omega
                have hmod1 : (i.val + 1) % B.length = 0 := by
                  rw [show i.val + 1 = B.length by omega, Nat.mod_self]
                have he1 := (hB_edge i.val i.isLt).2.2.2 hk_eq2M1
                have he2 : segment ℝ
                    (B[(i.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
                    (B[((i.val + 1) % B.length + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
                    W_seg ε ⟨0, by omega⟩ := by
                  rw [(hB_edge ((i.val + 1) % B.length)
                    (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).1 (by omega)]
                  congr 1; apply Fin.ext; exact hmod1
                rw [he1, he2, hGetEq B _ 0 _ (by omega) hmod1,
                    (hB_vert 0 (by omega)).1 h0_dom]
                exact (hTbot_W ⟨0, by omega⟩).1 rfl
    · 
      have hNonAdjB : ∀ i j : Fin B.length,
          i.val < j.val →
          (i.val + 1) % B.length ≠ j.val →
          (j.val + 1) % B.length ≠ i.val →
          Disjoint
            (segment ℝ (B[i.val]'i.isLt)
              (B[(i.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
            (segment ℝ (B[j.val]'j.isLt)
              (B[(j.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) := by
        intro i j hij hne_ij hne_ji
        have hmodi : (i.val + 1) % B.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hij2 : i.val + 2 ≤ j.val := by omega
        by_cases hi1 : i.val < M - 1
        · rw [(hB_edge i.val i.isLt).1 hi1]
          by_cases hj1 : j.val < M - 1
          · rw [(hB_edge j.val j.isLt).1 hj1]
            exact (hNonadj_ev ⟨i.val, hi1⟩ ⟨j.val, hj1⟩ hij2).1
          · by_cases hj2 : j.val = M - 1
            · rw [(hB_edge j.val j.isLt).2.1 hj2]
              exact (hTtop_W ⟨i.val, hi1⟩).2 (by dsimp only; omega)
            · by_cases hj3 : j.val < 2 * M - 1
              · rw [(hB_edge j.val j.isLt).2.2.1 (by omega) hj3]
                exact hDisjWC ⟨i.val, hi1⟩ ⟨2 * M - 2 - j.val, by omega⟩
              · have hj4 : j.val = 2 * M - 1 := by omega
                have hmodj : (j.val + 1) % B.length = 0 := by
                  rw [show j.val + 1 = B.length by omega, Nat.mod_self]
                have hi_ne0 : i.val ≠ 0 := by rw [hmodj] at hne_ji; exact hne_ji.symm
                rw [(hB_edge j.val j.isLt).2.2.2 hj4]
                exact (hTbot_W ⟨i.val, hi1⟩).2 hi_ne0
        · by_cases hi2 : i.val = M - 1
          · rw [(hB_edge i.val i.isLt).2.1 hi2]
            by_cases hj3 : j.val < 2 * M - 1
            · rw [(hB_edge j.val j.isLt).2.2.1 (by omega) hj3]
              exact hDisj_Ttop_EC ⟨2 * M - 2 - j.val, by omega⟩ (by dsimp only; omega)
            · have hj4 : j.val = 2 * M - 1 := by omega
              rw [(hB_edge j.val j.isLt).2.2.2 hj4]
              exact hDisj_Ttop_Tbot
          · have hi3 : i.val < 2 * M - 1 := by omega
            rw [(hB_edge i.val i.isLt).2.2.1 (by omega) hi3]
            by_cases hj3 : j.val < 2 * M - 1
            · rw [(hB_edge j.val j.isLt).2.2.1 (by omega) hj3]
              exact (hEC_nonadj ⟨2 * M - 2 - j.val, by omega⟩
                ⟨2 * M - 2 - i.val, by omega⟩ (by dsimp only; omega)).symm
            · have hj4 : j.val = 2 * M - 1 := by omega
              rw [(hB_edge j.val j.isLt).2.2.2 hj4]
              exact (hDisj_Tbot_EC ⟨2 * M - 2 - i.val, by omega⟩ (by dsimp only; omega)).symm
      intro i j hij hne_ij hne_ji
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hNonAdjB i j hlt hne_ij hne_ji
      · exact (hNonAdjB j i hgt hne_ji hne_ij).symm

  
  have hSimple_bdom : IsSimplePoly2D (P_out ++ C_dom.reverse) := by
    refine hBandSimple C_dom rfl h0_dom hM1_dom hSimpleDom rfl rfl hDisj_WV ?_ ?_
    · rintro m p ⟨hpT, hpV⟩
      have hvlast_x' : (C_dom[M - 1]'hM1_dom).1 = -2 * δ := hvlast_x
      have hpx := (seg_on_wall hwL_x hvlast_x' hpT).1
      have hy_ge := (seg_on_wall hwL_x hvlast_x' hpT).2.1
      rw [min_eq_right (le_of_lt hwL_y_gt)] at hy_ge
      rw [Set.mem_singleton_iff]
      rcases hV_wall m p hpV hpx with hp0 | hpL
      · exfalso; rw [hp0] at hy_ge; linarith
      · exact hpL
    · rintro m p ⟨hpT, hpV⟩
      have hpx := (seg_on_wall hv0_x hw0_x hpT).1
      have hy_le := (seg_on_wall hv0_x hw0_x hpT).2.2
      rw [max_eq_left (le_of_lt hw0_y_lt)] at hy_le
      rw [Set.mem_singleton_iff]
      rcases hV_wall m p hpV hpx with hp0 | hpL
      · exact hp0
      · exfalso; rw [hpL] at hy_le
        have hvlast_y : (C_dom[C_dom.length - 1]'hM1_dom).2 = (C_dom[M - 1]'hM1_dom).2 := rfl
        linarith

  have hCtgt_seg_sub_disk : ∀ m : Fin (M - 1),
      segment ℝ (C_tgt[m.val]'(by omega)) (C_tgt[m.val + 1]'(by omega)) ⊆ jordanDisk2D C_tgt := by
    intro m p hp
    apply Set.subset_union_left
    unfold polyEdgeSet2D
    refine Set.mem_iUnion.mpr ⟨⟨m.val, by omega⟩, ?_⟩
    have hmod : (m.val + 1) % C_tgt.length = m.val + 1 := Nat.mod_eq_of_lt (by omega)
    dsimp only
    rwa [hGetEq C_tgt _ (m.val + 1) _ (by omega) hmod]

  have hSimple_btgt : IsSimplePoly2D (P_out ++ C_tgt.reverse) := by
    refine hBandSimple C_tgt hLenEq h0_tgt hM1_tgt hSimpleTgt hCtgt_0 hCtgt_last ?_ ?_ ?_
    · intro k m
      exact (hW_disj_diskTgt k).mono_right (hCtgt_seg_sub_disk m)
    · rintro m p ⟨hpT, hpG⟩
      rw [Set.mem_singleton_iff]
      exact hTtop_diskTgt p hpT (hCtgt_seg_sub_disk m hpG)
    · rintro m p ⟨hpT, hpG⟩
      rw [Set.mem_singleton_iff]
      exact hTbot_diskTgt p hpT (hCtgt_seg_sub_disk m hpG)

  
  refine ⟨ε, hε_pos, hSimple_Pout, hSimple_bdom, hSimple_btgt, ?_, hBdry_btgt, hChain_dom_not_out, ?_⟩
  · intro h0p hLp h0c hLc
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hP_get 0 h0p h0_dom]; exact hw0_x
    · rw [hGetEq P_out (P_out.length - 1) (M - 1) hLp (by omega) (by omega),
          hP_get (M - 1) (by omega) hM1_dom]
      exact hwL_x
    · rw [hP_get 0 h0p h0_dom, hGetEq C_dom 0 0 h0c h0_dom rfl]
      exact hw0_y_lt
    · rw [hGetEq C_dom (C_dom.length - 1) (M - 1) hLc hM1_dom rfl,
          hGetEq P_out (P_out.length - 1) (M - 1) hLp (by omega) (by omega),
          hP_get (M - 1) (by omega) hM1_dom]
      exact hwL_y_gt
    · intro m hm0 hmL
      have hLenP' : (cmOuterPoly C_dom ε).length = M := hLenP
      have hmM : m.val < M := by omega
      rw [hP_get m.val m.isLt hmM]
      have hgt : -δ < (w_pt ε m.val hmM).1 := hx_int ⟨m.val, hmM⟩ hm0 (by dsimp only; omega)
      linarith
  · intro m
    have hm0 : m.val < M := Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)
    have hm1 : m.val + 1 < M := Nat.add_lt_of_lt_sub m.isLt
    obtain ⟨_, hdet1, hdet2, hrc⟩ := hCollar_ev m
    have hw_m_eq : P_out[m.val]'(by
        simp only [P_out, cmOuterPoly, List.length_ofFn]
        exact Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) = w_pt ε m.val hm0 :=
      hP_get m.val _ hm0
    have hw_m1_eq : P_out[m.val + 1]'(by
        simp only [P_out, cmOuterPoly, List.length_ofFn]
        exact Nat.add_lt_of_lt_sub m.isLt) = w_pt ε (m.val + 1) hm1 :=
      hP_get (m.val + 1) _ hm1
    dsimp only
    rw [hw_m_eq, hw_m1_eq]
    refine ⟨hdet1, hdet2, ?_⟩
    intro p hpTri
    refine ⟨?_, hrc p hpTri⟩
    have hConvWall : Convex ℝ {q : ℝ × ℝ | -2 * δ ≤ q.1} := by
      intro x hx y hy a b ha hb hab
      change -2 * δ ≤ a * x.1 + b * y.1
      change -2 * δ ≤ x.1 at hx
      change -2 * δ ≤ y.1 at hy
      calc -2 * δ = (a + b) * (-2 * δ) := by rw [hab, one_mul]
        _ = a * (-2 * δ) + b * (-2 * δ) := by ring
        _ ≤ a * x.1 + b * y.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    have hv_ge : ∀ (idx : ℕ) (hidx : idx < M), -2 * δ ≤ (C_dom[idx]'hidx).1 := by
      intro idx hidx
      by_cases h0 : idx = 0
      · rw [hGetEq C_dom idx 0 hidx h0_dom h0, hv0_x]
      · by_cases hL : idx = M - 1
        · rw [hGetEq C_dom idx (C_dom.length - 1) hidx hM1_dom hL, hvlast_x]
        · linarith [hInt_nonneg ⟨idx, hidx⟩ h0 hL]
    have hw_ge : ∀ (idx : ℕ) (hidx : idx < M), -2 * δ ≤ (w_pt ε idx hidx).1 := by
      intro idx hidx
      by_cases h0 : idx = 0
      · have h_eq : w_pt ε idx hidx = w_pt ε 0 h0_dom := by subst h0; rfl
        rw [h_eq, hw0_x]
      · by_cases hL : idx = M - 1
        · have h_eq : w_pt ε idx hidx = w_pt ε (M - 1) hM1_dom := by subst hL; rfl
          rw [h_eq, hwL_x]
        · linarith [hx_int ⟨idx, hidx⟩ h0 hL]
    rcases hpTri with hp1 | hp2
    · refine convexHull_min ?_ hConvWall hp1
      rintro q (rfl | rfl | rfl)
      · exact hv_ge m.val hm0
      · exact hw_ge m.val hm0
      · exact hw_ge (m.val + 1) hm1
    · refine convexHull_min ?_ hConvWall hp2
      rintro q (rfl | rfl | rfl)
      · exact hv_ge m.val hm0
      · exact hw_ge (m.val + 1) hm1
      · exact hv_ge (m.val + 1) hm1


theorem clamped_wall_ccw_and_collar_winding : WindingEngineSpec → MeistersParabolaProp →
    ((∀ (Q : List (ℝ × ℝ)) (x_wall : ℝ) (idx : Fin Q.length),
        IsSimplePoly2D Q →
        (∀ v ∈ Q, x_wall ≤ v.1) →
        let a := Q[idx.val]'idx.isLt
        let b := Q[(idx.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
        a.1 = x_wall → b.1 = x_wall → b.2 < a.2 →
        ∀ x : ℝ × ℝ, wRay Q x = 0 ∨ wRay Q x = 1) ∧
     (∀ (P C : List (ℝ × ℝ)) (x_wall : ℝ),
        3 ≤ C.length → P.length = C.length →
        (∀ (h0P : 0 < P.length) (hLP : P.length - 1 < P.length)
           (h0C : 0 < C.length) (hLC : C.length - 1 < C.length),
          (P[0]'h0P).1 = x_wall ∧ (C[0]'h0C).1 = x_wall ∧
          (C[C.length - 1]'hLC).1 = x_wall ∧ (P[P.length - 1]'hLP).1 = x_wall ∧
          (P[0]'h0P).2 ≤ (C[0]'h0C).2 ∧ (C[0]'h0C).2 ≤ (C[C.length - 1]'hLC).2 ∧
          (C[C.length - 1]'hLC).2 ≤ (P[P.length - 1]'hLP).2) →
        ∀ x : ℝ × ℝ, wRay (P ++ C.reverse) x + wRay C x = wRay P x) ∧
     (∀ (P C : List (ℝ × ℝ)),
        3 ≤ C.length → ∀ (hPC : P.length = C.length),
        ∀ x : ℝ × ℝ, wRay (P ++ C.reverse) x =
          ∑ m : Fin (C.length - 1),
            (wRay [C[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)),
                   P[m.val]'(Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) hPC.symm),
                   P[m.val + 1]'(Nat.lt_of_lt_of_eq (Nat.add_lt_of_lt_sub m.isLt) hPC.symm)] x +
             wRay [C[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)),
                   P[m.val + 1]'(Nat.lt_of_lt_of_eq (Nat.add_lt_of_lt_sub m.isLt) hPC.symm),
                   C[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt)] x))) :=
by
  intro hWind hMeisters
  obtain ⟨hw_anti, hw_subdiv, hw_const, hw_jump, _, _⟩ := hWind
  have hGetEq : ∀ (L : List (ℝ × ℝ)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro _ _ _ _ _ rfl
    rfl

  have hConj1 : ∀ (Q : List (ℝ × ℝ)) (x_wall : ℝ) (idx : Fin Q.length),
      IsSimplePoly2D Q →
      (∀ v ∈ Q, x_wall ≤ v.1) →
      let a := Q[idx.val]'idx.isLt
      let b := Q[(idx.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
      a.1 = x_wall → b.1 = x_wall → b.2 < a.2 →
      ∀ x : ℝ × ℝ, wRay Q x = 0 ∨ wRay Q x = 1 := by
    intro Q x_wall idx hSimple hWall
    dsimp only
    intro ha_x hb_x hba_y
    have hLen3 : 3 ≤ Q.length := hSimple.1
    have hFoldMax : ∀ (L : List ℝ) (y : ℝ), y ∈ L → y ≤ L.foldr max 0 := by
      intro L
      induction L with
      | nil =>
        intro y hy
        simp at hy
      | cons z zs ih =>
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact le_max_left y (zs.foldr max 0)
        · exact le_trans (ih y hmem) (le_max_right z (zs.foldr max 0))
    let Y_top : ℝ := (Q.map Prod.snd).foldr max 0
    let Y_max : ℝ := Y_top + 1
    have hVertY : ∀ v ∈ Q, v.2 ≤ Y_top := by
      intro v hv
      exact hFoldMax (Q.map Prod.snd) v.2 (List.mem_map.mpr ⟨v, hv, rfl⟩)
    let B_poly : Set (ℝ × ℝ) := {p : ℝ × ℝ | x_wall ≤ p.1 ∧ p.2 ≤ Y_top}
    have hConv_B : Convex ℝ B_poly := by
      intro p hp q hq α β hα hβ hαβ
      rcases hp with ⟨hp1, hp2⟩
      rcases hq with ⟨hq1, hq2⟩
      refine ⟨?_, ?_⟩
      · show x_wall ≤ α * p.1 + β * q.1
        calc x_wall = (α + β) * x_wall := by rw [hαβ, one_mul]
          _ = α * x_wall + β * x_wall := by ring
          _ ≤ α * p.1 + β * q.1 :=
            add_le_add (mul_le_mul_of_nonneg_left hp1 hα) (mul_le_mul_of_nonneg_left hq1 hβ)
      · show α * p.2 + β * q.2 ≤ Y_top
        calc α * p.2 + β * q.2
            ≤ α * Y_top + β * Y_top :=
              add_le_add (mul_le_mul_of_nonneg_left hp2 hα) (mul_le_mul_of_nonneg_left hq2 hβ)
          _ = (α + β) * Y_top := by ring
          _ = Y_top := by rw [hαβ, one_mul]
    have hEdgeSub : polyEdgeSet2D Q ⊆ B_poly := by
      unfold polyEdgeSet2D
      refine Set.iUnion_subset fun i => ?_
      have hi_mem : Q[i.val]'i.isLt ∈ Q := List.getElem_mem _
      have hj_mem : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) ∈ Q :=
        List.getElem_mem _
      exact hConv_B.segment_subset ⟨hWall _ hi_mem, hVertY _ hi_mem⟩
        ⟨hWall _ hj_mem, hVertY _ hj_mem⟩
    let H_left : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < x_wall}
    let H_top : Set (ℝ × ℝ) := {p : ℝ × ℝ | Y_max ≤ p.2}
    let S_out : Set (ℝ × ℝ) := H_left ∪ H_top
    have hConv_left : Convex ℝ H_left := by
      intro p hp q hq α β hα hβ hαβ
      change α * p.1 + β * q.1 < x_wall
      change p.1 < x_wall at hp
      change q.1 < x_wall at hq
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        rw [hβ1]
        linarith
      · have h1 : α * p.1 < α * x_wall := mul_lt_mul_of_pos_left hp hα_pos
        have h2 : β * q.1 ≤ β * x_wall := mul_le_mul_of_nonneg_left (le_of_lt hq) hβ
        calc α * p.1 + β * q.1
            < α * x_wall + β * x_wall := add_lt_add_of_lt_of_le h1 h2
          _ = (α + β) * x_wall := by ring
          _ = x_wall := by rw [hαβ, one_mul]
    have hConv_top : Convex ℝ H_top := by
      intro p hp q hq α β hα hβ hαβ
      change Y_max ≤ α * p.2 + β * q.2
      change Y_max ≤ p.2 at hp
      change Y_max ≤ q.2 at hq
      calc Y_max = (α + β) * Y_max := by rw [hαβ, one_mul]
        _ = α * Y_max + β * Y_max := by ring
        _ ≤ α * p.2 + β * q.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hp hα) (mul_le_mul_of_nonneg_left hq hβ)
    let p_join : ℝ × ℝ := (x_wall - 1, Y_max)
    have hp_left : p_join ∈ H_left := by
      change x_wall - 1 < x_wall
      linarith
    have hp_top : p_join ∈ H_top := by
      change Y_max ≤ Y_max
      exact le_rfl
    have hPre_Sout : IsPreconnected S_out :=
      hConv_left.isPreconnected.union p_join hp_left hp_top hConv_top.isPreconnected
    have hDisj_Sout : Disjoint S_out (polyEdgeSet2D Q) := by
      rw [Set.disjoint_left]
      intro p hpOut hpEdge
      obtain ⟨hx_ge, hy_le⟩ := hEdgeSub hpEdge
      rcases hpOut with hpL | hpT
      · change p.1 < x_wall at hpL
        linarith
      · change Y_top + 1 ≤ p.2 at hpT
        linarith
    have hw_join : wRay Q p_join = 0 := by
      unfold wRay
      rw [← Fin.sum_univ_def]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hu_y : (Q[i.val]'i.isLt).2 ≤ Y_top := hVertY _ (List.getElem_mem _)
      have hw_y : (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2 ≤ Y_top :=
        hVertY _ (List.getElem_mem _)
      have hp_y : p_join.2 = Y_top + 1 := rfl
      unfold edgeCrossInt
      have h1 : ¬ ((Q[i.val]'i.isLt).2 ≤ p_join.2 ∧
          p_join.2 < (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2) := by
        rintro ⟨_, hlt⟩
        linarith
      have h2 : ¬ ((Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2 ≤ p_join.2 ∧
          p_join.2 < (Q[i.val]'i.isLt).2) := by
        rintro ⟨_, hlt⟩
        linarith
      simp only [h1, h2, ↓reduceIte]
    have hw_left : ∀ p : ℝ × ℝ, p.1 < x_wall → wRay Q p = 0 := by
      intro p hp
      have hpS : p ∈ S_out := Or.inl hp
      exact (hw_const Q hLen3 S_out hPre_Sout hDisj_Sout p hpS p_join (Or.inl hp_left)).trans hw_join
    obtain ⟨δ₀, hδ₀_pos, hJump⟩ := hw_jump Q hSimple idx
    let a := Q[idx.val]'idx.isLt
    let b := Q[(idx.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
    let mid : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
    let δ' : ℝ := δ₀ / 2
    have hδ'_pos : 0 < δ' := half_pos hδ₀_pos
    have hδ'_lt : δ' < δ₀ := half_lt_self hδ₀_pos
    obtain ⟨hPlusNotEdge, _, hDiff1⟩ := hJump δ' hδ'_pos hδ'_lt
    change wRay Q (mid + δ' • nL) - wRay Q (mid - δ' • nL) = 1 at hDiff1
    change mid + δ' • nL ∉ polyEdgeSet2D Q at hPlusNotEdge
    have hMinusLeft : (mid - δ' • nL).1 < x_wall := by
      have hfst : (mid - δ' • nL).1 = x_wall - δ' * (a.2 - b.2) := by
        change (1 / 2 : ℝ) * a.1 + (1 / 2 : ℝ) * b.1 - δ' * (-(b.2 - a.2)) =
          x_wall - δ' * (a.2 - b.2)
        dsimp only [a, b]
        rw [ha_x, hb_x]
        ring
      rw [hfst]
      have hpos : 0 < δ' * (a.2 - b.2) := mul_pos hδ'_pos (sub_pos.mpr hba_y)
      linarith
    have hw_minus : wRay Q (mid - δ' • nL) = 0 := hw_left (mid - δ' • nL) hMinusLeft
    have hw_plus : wRay Q (mid + δ' • nL) = 1 := by omega
    obtain ⟨ε_Q, tris_Q, hPT, _⟩ := hMeisters Q hSimple
    obtain ⟨_, _, _, _, hOffEdge, hAllCCW⟩ := hPT
    have hε_cases : wRay Q (mid + δ' • nL) = 0 ∨ wRay Q (mid + δ' • nL) = ε_Q :=
      (hOffEdge (mid + δ' • nL) hPlusNotEdge).2
    have hε1 : ε_Q = 1 := by omega
    exact hAllCCW hε1

  have hSingleSplit : ∀ (K : ℕ) (L : List (ℝ × ℝ)),
      L.length = K + 1 →
      ∀ x : ℝ × ℝ,
        wRay L x =
          (∑ m : Fin K, edgeCrossInt (L.getD m.val (0, 0)) (L.getD (m.val + 1) (0, 0)) x) +
          edgeCrossInt (L.getD K (0, 0)) (L.getD 0 (0, 0)) x := by
    intro K L hLen x
    unfold wRay
    rw [← Fin.sum_univ_def]
    let eL : Fin (K + 1) ≃ Fin L.length := finCongr hLen.symm
    rw [← eL.sum_comp, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      have hm1_lt : m.val + 1 < L.length := by have := m.isLt; omega
      have hm_lt : m.val < L.length := by omega
      have hidx0 : (eL m.castSucc).val = m.val := rfl
      have hidx1 : ((eL m.castSucc).val + 1) % L.length = m.val + 1 := by
        rw [hidx0, Nat.mod_eq_of_lt hm1_lt]
      have hv0 : L[(eL m.castSucc).val]'(eL m.castSucc).isLt = L.getD m.val (0, 0) := by
        rw [hGetEq L _ m.val _ hm_lt hidx0, (List.getD_eq_getElem L (0, 0) hm_lt).symm]
      have hv1 : L[((eL m.castSucc).val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (eL m.castSucc).isLt)) =
          L.getD (m.val + 1) (0, 0) := by
        rw [hGetEq L _ (m.val + 1) _ hm1_lt hidx1, (List.getD_eq_getElem L (0, 0) hm1_lt).symm]
      rw [hv0, hv1]
    · have hK_lt : K < L.length := by omega
      have h0_lt : 0 < L.length := by omega
      have hidx0 : (eL (Fin.last K)).val = K := rfl
      have hidx1 : ((eL (Fin.last K)).val + 1) % L.length = 0 := by
        rw [hidx0, ← hLen, Nat.mod_self]
      have hv0 : L[(eL (Fin.last K)).val]'(eL (Fin.last K)).isLt = L.getD K (0, 0) := by
        rw [hGetEq L _ K _ hK_lt hidx0, (List.getD_eq_getElem L (0, 0) hK_lt).symm]
      have hv1 : L[((eL (Fin.last K)).val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (eL (Fin.last K)).isLt)) =
          L.getD 0 (0, 0) := by
        rw [hGetEq L _ 0 _ h0_lt hidx1, (List.getD_eq_getElem L (0, 0) h0_lt).symm]
      rw [hv0, hv1]

  have hBandSum : ∀ (P C : List (ℝ × ℝ)),
      3 ≤ C.length → P.length = C.length →
      ∀ x : ℝ × ℝ,
        wRay (P ++ C.reverse) x =
          (∑ m : Fin (C.length - 1),
            edgeCrossInt (P.getD m.val (0, 0)) (P.getD (m.val + 1) (0, 0)) x) +
          edgeCrossInt (P.getD (C.length - 1) (0, 0)) (C.getD (C.length - 1) (0, 0)) x +
          (∑ m : Fin (C.length - 1),
            edgeCrossInt (C.getD (m.val + 1) (0, 0)) (C.getD m.val (0, 0)) x) +
          edgeCrossInt (C.getD 0 (0, 0)) (P.getD 0 (0, 0)) x := by
    intro P C hC3 hPC x
    set K : ℕ := C.length - 1
    have hKC : C.length = K + 1 := by omega
    have hKP : P.length = K + 1 := by omega
    let L : List (ℝ × ℝ) := P ++ C.reverse
    have hLenL : L.length = (K + 1) + (K + 1) := by
      simp only [L, List.length_append, List.length_reverse]
      omega
    have hLeft : ∀ (a : ℕ) (haL : a < L.length) (haP : a < P.length),
        L[a]'haL = P.getD a (0, 0) := by
      intro a haL haP
      dsimp only [L]
      rw [List.getElem_append_left haP, (List.getD_eq_getElem P (0, 0) haP).symm]
    have hRight : ∀ (r : ℕ) (hr : r < K + 1) (haL : (K + 1) + r < L.length),
        L[(K + 1) + r]'haL = C.getD (K - r) (0, 0) := by
      intro r hr haL
      have hle : P.length ≤ (K + 1) + r := by omega
      have hKr_lt : K - r < C.length := by omega
      dsimp only [L]
      rw [List.getElem_append_right hle, List.getElem_reverse]
      rw [hGetEq C _ (K - r) _ hKr_lt (by omega), (List.getD_eq_getElem C (0, 0) hKr_lt).symm]
    unfold wRay
    rw [← Fin.sum_univ_def]
    let eB : Fin ((K + 1) + (K + 1)) ≃ Fin L.length := finCongr hLenL.symm
    rw [← eB.sum_comp, Fin.sum_univ_add, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rw [← add_assoc]
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun m _ => ?_
          have hmP : m.val < P.length := by have := m.isLt; omega
          have hm1P : m.val + 1 < P.length := by have := m.isLt; omega
          have hmL : m.val < L.length := by omega
          have hm1L : m.val + 1 < L.length := by omega
          have hi0 : (eB (Fin.castAdd (K + 1) m.castSucc)).val = m.val := rfl
          have hi1 : ((eB (Fin.castAdd (K + 1) m.castSucc)).val + 1) % L.length = m.val + 1 := by
            rw [hi0, Nat.mod_eq_of_lt hm1L]
          rw [hGetEq L _ m.val _ hmL hi0, hLeft m.val hmL hmP,
              hGetEq L _ (m.val + 1) _ hm1L hi1, hLeft (m.val + 1) hm1L hm1P]
        · have hKP_lt : K < P.length := by omega
          have hKL : K < L.length := by omega
          have hK1L : (K + 1) + 0 < L.length := by omega
          have hi0 : (eB (Fin.castAdd (K + 1) (Fin.last K))).val = K := rfl
          have hi1 : ((eB (Fin.castAdd (K + 1) (Fin.last K))).val + 1) % L.length = (K + 1) + 0 := by
            rw [hi0, Nat.mod_eq_of_lt (by omega : K + 1 < L.length)]
          rw [hGetEq L _ K _ hKL hi0, hLeft K hKL hKP_lt,
              hGetEq L _ ((K + 1) + 0) _ hK1L hi1, hRight 0 (by omega) hK1L, Nat.sub_zero]
      · have hRevSum :
            (∑ r : Fin K,
              edgeCrossInt
                (L[(eB (Fin.natAdd (K + 1) r.castSucc)).val]'(eB (Fin.natAdd (K + 1) r.castSucc)).isLt)
                (L[((eB (Fin.natAdd (K + 1) r.castSucc)).val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (eB (Fin.natAdd (K + 1) r.castSucc)).isLt)))
                x) =
            ∑ r : Fin K,
              edgeCrossInt (C.getD (K - r.val) (0, 0)) (C.getD (K - (r.val + 1)) (0, 0)) x := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr_lt : r.val < K + 1 := by have := r.isLt; omega
          have hr1_lt : r.val + 1 < K + 1 := by have := r.isLt; omega
          have hL0 : (K + 1) + r.val < L.length := by omega
          have hL1 : (K + 1) + (r.val + 1) < L.length := by omega
          have hi0 : (eB (Fin.natAdd (K + 1) r.castSucc)).val = (K + 1) + r.val := rfl
          have hi1 : ((eB (Fin.natAdd (K + 1) r.castSucc)).val + 1) % L.length =
              (K + 1) + (r.val + 1) := by
            rw [hi0, Nat.mod_eq_of_lt (by omega : (K + 1) + r.val + 1 < L.length)]
            omega
          rw [hGetEq L _ ((K + 1) + r.val) _ hL0 hi0, hRight r.val hr_lt hL0,
              hGetEq L _ ((K + 1) + (r.val + 1)) _ hL1 hi1, hRight (r.val + 1) hr1_lt hL1]
        rw [hRevSum]
        let revFin : Fin K ≃ Fin K := {
          toFun := fun m => ⟨K - 1 - m.val, by have := m.isLt; omega⟩
          invFun := fun r => ⟨K - 1 - r.val, by have := r.isLt; omega⟩
          left_inv := fun m => by ext; have := m.isLt; dsimp only; omega
          right_inv := fun r => by ext; have := r.isLt; dsimp only; omega
        }
        rw [← revFin.sum_comp]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hmK : m.val < K := m.isLt
        have h1 : K - (revFin m).val = m.val + 1 := by dsimp [revFin]; omega
        have h2 : K - ((revFin m).val + 1) = m.val := by dsimp [revFin]; omega
        rw [h1, h2]
    · have hEndL : (K + 1) + K < L.length := by omega
      have h0P : 0 < P.length := by omega
      have h0L : 0 < L.length := by omega
      have hi0 : (eB (Fin.natAdd (K + 1) (Fin.last K))).val = (K + 1) + K := rfl
      have hi1 : ((eB (Fin.natAdd (K + 1) (Fin.last K))).val + 1) % L.length = 0 := by
        rw [hi0, show (K + 1) + K + 1 = L.length by omega, Nat.mod_self]
      rw [hGetEq L _ ((K + 1) + K) _ hEndL hi0, hRight K (by omega) hEndL, Nat.sub_self,
          hGetEq L _ 0 _ h0L hi1, hLeft 0 h0L h0P]

  have hConj2 : ∀ (P C : List (ℝ × ℝ)) (x_wall : ℝ),
      3 ≤ C.length → P.length = C.length →
      (∀ (h0P : 0 < P.length) (hLP : P.length - 1 < P.length)
         (h0C : 0 < C.length) (hLC : C.length - 1 < C.length),
        (P[0]'h0P).1 = x_wall ∧ (C[0]'h0C).1 = x_wall ∧
        (C[C.length - 1]'hLC).1 = x_wall ∧ (P[P.length - 1]'hLP).1 = x_wall ∧
        (P[0]'h0P).2 ≤ (C[0]'h0C).2 ∧ (C[0]'h0C).2 ≤ (C[C.length - 1]'hLC).2 ∧
        (C[C.length - 1]'hLC).2 ≤ (P[P.length - 1]'hLP).2) →
      ∀ x : ℝ × ℝ, wRay (P ++ C.reverse) x + wRay C x = wRay P x := by
    intro P C x_wall hC3 hPC hWall x
    have hVertSeg : ∀ u v w : ℝ × ℝ,
        u.1 = x_wall → v.1 = x_wall → w.1 = x_wall →
        w.2 ≤ v.2 → v.2 ≤ u.2 → v ∈ segment ℝ u w := by
      intro u v w hu_x hv_x hw_x hwv hvu
      rcases eq_or_lt_of_le (le_trans hwv hvu) with hEqY | hLtY
      · have hv_y : v.2 = u.2 := by linarith
        have hvu_eq : v = u := Prod.ext (hv_x.trans hu_x.symm) hv_y
        rw [hvu_eq]
        exact left_mem_segment ℝ u w
      · rw [segment_eq_image]
        let θ : ℝ := (u.2 - v.2) / (u.2 - w.2)
        have hpos : 0 < u.2 - w.2 := sub_pos.mpr hLtY
        have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hvu) (le_of_lt hpos)
        have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
        refine ⟨θ, ⟨hθ0, hθ1⟩, Prod.ext ?_ ?_⟩
        · change (1 - θ) * u.1 + θ * w.1 = v.1
          rw [hu_x, hw_x, hv_x]
          ring
        · change (1 - θ) * u.2 + θ * w.2 = v.2
          have hcalc : (1 - θ) * u.2 + θ * w.2 = u.2 - θ * (u.2 - w.2) := by ring
          rw [hcalc]
          dsimp only [θ]
          rw [div_mul_cancel₀ (u.2 - v.2) (ne_of_gt hpos)]
          ring
    set K : ℕ := C.length - 1
    have hKC : C.length = K + 1 := by omega
    have hKP : P.length = K + 1 := by omega
    have h0P : 0 < P.length := by omega
    have hLP : P.length - 1 < P.length := by omega
    have h0C : 0 < C.length := by omega
    have hLC : C.length - 1 < C.length := by omega
    obtain ⟨hp0_x, hc0_x, hcK_x, hpK_x, hp0_c0, hc0_cK, hcK_pK⟩ := hWall h0P hLP h0C hLC
    have hp0_eq : P[0]'h0P = P.getD 0 (0, 0) := (List.getD_eq_getElem P (0, 0) h0P).symm
    have hpK_eq : P[P.length - 1]'hLP = P.getD K (0, 0) := by
      have hKL : K < P.length := by omega
      rw [hGetEq P (P.length - 1) K hLP hKL (by omega), (List.getD_eq_getElem P (0, 0) hKL).symm]
    have hc0_eq : C[0]'h0C = C.getD 0 (0, 0) := (List.getD_eq_getElem C (0, 0) h0C).symm
    have hcK_eq : C[C.length - 1]'hLC = C.getD K (0, 0) :=
      (List.getD_eq_getElem C (0, 0) hLC).symm
    rw [hp0_eq] at hp0_x hp0_c0
    rw [hpK_eq] at hpK_x hcK_pK
    rw [hc0_eq] at hc0_x hp0_c0 hc0_cK
    rw [hcK_eq] at hcK_x hc0_cK hcK_pK
    let p₀ := P.getD 0 (0, 0)
    let p_K := P.getD K (0, 0)
    let c₀ := C.getD 0 (0, 0)
    let c_K := C.getD K (0, 0)
    have hSub1 : edgeCrossInt p_K c_K x + edgeCrossInt c_K p₀ x = edgeCrossInt p_K p₀ x :=
      hw_subdiv p_K p₀ c_K x
        (hVertSeg p_K c_K p₀ hpK_x hcK_x hp0_x (le_trans hp0_c0 hc0_cK) hcK_pK)
    have hSub2 : edgeCrossInt c_K c₀ x + edgeCrossInt c₀ p₀ x = edgeCrossInt c_K p₀ x :=
      hw_subdiv c_K p₀ c₀ x
        (hVertSeg c_K c₀ p₀ hcK_x hc0_x hp0_x hp0_c0 hc0_cK)
    have hCancelC :
        (∑ m : Fin K, edgeCrossInt (C.getD (m.val + 1) (0, 0)) (C.getD m.val (0, 0)) x) =
        -(∑ m : Fin K, edgeCrossInt (C.getD m.val (0, 0)) (C.getD (m.val + 1) (0, 0)) x) := by
      have hTerm : ∀ m : Fin K,
          edgeCrossInt (C.getD (m.val + 1) (0, 0)) (C.getD m.val (0, 0)) x =
          -edgeCrossInt (C.getD m.val (0, 0)) (C.getD (m.val + 1) (0, 0)) x :=
        fun m => hw_anti _ _ x
      simp_rw [hTerm, Finset.sum_neg_distrib]
    have hBS := hBandSum P C hC3 hPC x
    have hSC := hSingleSplit K C hKC x
    have hSP := hSingleSplit K P hKP x
    change wRay (P ++ C.reverse) x =
      (∑ m : Fin K, edgeCrossInt (P.getD m.val (0, 0)) (P.getD (m.val + 1) (0, 0)) x) +
      edgeCrossInt p_K c_K x +
      (∑ m : Fin K, edgeCrossInt (C.getD (m.val + 1) (0, 0)) (C.getD m.val (0, 0)) x) +
      edgeCrossInt c₀ p₀ x at hBS
    change wRay C x =
      (∑ m : Fin K, edgeCrossInt (C.getD m.val (0, 0)) (C.getD (m.val + 1) (0, 0)) x) +
      edgeCrossInt c_K c₀ x at hSC
    change wRay P x =
      (∑ m : Fin K, edgeCrossInt (P.getD m.val (0, 0)) (P.getD (m.val + 1) (0, 0)) x) +
      edgeCrossInt p_K p₀ x at hSP
    omega

  have hConj3 : ∀ (P C : List (ℝ × ℝ)),
      3 ≤ C.length → ∀ (hPC : P.length = C.length),
      ∀ x : ℝ × ℝ, wRay (P ++ C.reverse) x =
        ∑ m : Fin (C.length - 1),
          (wRay [C[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)),
                 P[m.val]'(Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) hPC.symm),
                 P[m.val + 1]'(Nat.lt_of_lt_of_eq (Nat.add_lt_of_lt_sub m.isLt) hPC.symm)] x +
           wRay [C[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)),
                 P[m.val + 1]'(Nat.lt_of_lt_of_eq (Nat.add_lt_of_lt_sub m.isLt) hPC.symm),
                 C[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt)] x) := by
    have hw3 : ∀ a b c y : ℝ × ℝ,
        wRay [a, b, c] y = edgeCrossInt a b y + edgeCrossInt b c y + edgeCrossInt c a y := by
      intro a b c y
      unfold wRay
      rw [← Fin.sum_univ_def]
      change (∑ i : Fin 3,
        edgeCrossInt ([a, b, c][i.val]'i.isLt)
          ([a, b, c][(i.val + 1) % 3]'(Nat.mod_lt _ (by decide))) y) = _
      rw [Fin.sum_univ_three]
      rfl
    have hTel : ∀ (f : ℕ → ℤ) (k : ℕ),
        (∑ m : Fin k, (f m.val - f (m.val + 1))) = f 0 - f k := by
      intro f k
      induction k with
      | zero =>
        simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        omega
    intro P C hC3 hPC x
    let g : ℕ → ℤ := fun r => edgeCrossInt (C.getD r (0, 0)) (P.getD r (0, 0)) x
    have hQuad : ∀ m : Fin (C.length - 1),
        wRay [C[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)),
              P[m.val]'(Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) hPC.symm),
              P[m.val + 1]'(Nat.lt_of_lt_of_eq (Nat.add_lt_of_lt_sub m.isLt) hPC.symm)] x +
        wRay [C[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)),
              P[m.val + 1]'(Nat.lt_of_lt_of_eq (Nat.add_lt_of_lt_sub m.isLt) hPC.symm),
              C[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt)] x =
        (edgeCrossInt (P.getD m.val (0, 0)) (P.getD (m.val + 1) (0, 0)) x +
         edgeCrossInt (C.getD (m.val + 1) (0, 0)) (C.getD m.val (0, 0)) x) +
        (g m.val - g (m.val + 1)) := by
      intro m
      have hmC : m.val < C.length := Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)
      have hmP : m.val < P.length := Nat.lt_of_lt_of_eq hmC hPC.symm
      have hm1C : m.val + 1 < C.length := Nat.add_lt_of_lt_sub m.isLt
      have hm1P : m.val + 1 < P.length := Nat.lt_of_lt_of_eq hm1C hPC.symm
      rw [(List.getD_eq_getElem C (0, 0) hmC).symm,
          (List.getD_eq_getElem P (0, 0) hmP).symm,
          (List.getD_eq_getElem P (0, 0) hm1P).symm,
          (List.getD_eq_getElem C (0, 0) hm1C).symm]
      rw [hw3, hw3]
      have hDiag : edgeCrossInt (P.getD (m.val + 1) (0, 0)) (C.getD m.val (0, 0)) x =
          -edgeCrossInt (C.getD m.val (0, 0)) (P.getD (m.val + 1) (0, 0)) x :=
        hw_anti _ _ x
      have hRung : edgeCrossInt (P.getD (m.val + 1) (0, 0)) (C.getD (m.val + 1) (0, 0)) x =
          -g (m.val + 1) :=
        hw_anti _ _ x
      have hRung0 : edgeCrossInt (C.getD m.val (0, 0)) (P.getD m.val (0, 0)) x = g m.val := rfl
      omega
    simp_rw [hQuad]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hTel g (C.length - 1)]
    have hBS := hBandSum P C hC3 hPC x
    have hg0 : g 0 = edgeCrossInt (C.getD 0 (0, 0)) (P.getD 0 (0, 0)) x := rfl
    have hgK : edgeCrossInt (P.getD (C.length - 1) (0, 0)) (C.getD (C.length - 1) (0, 0)) x =
        -g (C.length - 1) :=
      hw_anti _ _ x
    omega

  exact ⟨hConj1, hConj2, hConj3⟩


theorem collar_core_jordan_split_and_pa_paste : WindingEngineSpec → MeistersParabolaProp → PairedPolyHomeoProp →
    ∀ (P_out C_dom C_tgt : List (ℝ × ℝ)) (x_wall : ℝ),
      4 ≤ C_dom.length →
      ∀ (hLenP : P_out.length = C_dom.length),
      C_tgt.length = C_dom.length →
      IsSimplePoly2D P_out →
      IsSimplePoly2D C_dom →
      IsSimplePoly2D C_tgt →
      IsSimplePoly2D (P_out ++ C_dom.reverse) →
      IsSimplePoly2D (P_out ++ C_tgt.reverse) →
      (∀ x : ℝ × ℝ, wRay P_out x = 0 ∨ wRay P_out x = 1) →
      (∀ x : ℝ × ℝ, wRay C_dom x = 0 ∨ wRay C_dom x = 1) →
      (∀ x : ℝ × ℝ, wRay C_tgt x = 0 ∨ wRay C_tgt x = 1) →
      (∀ x : ℝ × ℝ, wRay (P_out ++ C_dom.reverse) x = 0 ∨ wRay (P_out ++ C_dom.reverse) x = 1) →
      (∀ x : ℝ × ℝ, wRay (P_out ++ C_tgt.reverse) x = 0 ∨ wRay (P_out ++ C_tgt.reverse) x = 1) →
      (∀ x : ℝ × ℝ, wRay (P_out ++ C_dom.reverse) x + wRay C_dom x = wRay P_out x) →
      (∀ x : ℝ × ℝ, wRay (P_out ++ C_tgt.reverse) x + wRay C_tgt x = wRay P_out x) →
      (∀ m : Fin (C_dom.length - 1),
        let v_m := C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _))
        let v_m1 := C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt)
        let w_m := P_out[m.val]'(Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) hLenP.symm)
        let w_m1 := P_out[m.val + 1]'(Nat.lt_of_lt_of_eq (Nat.add_lt_of_lt_sub m.isLt) hLenP.symm)
        0 < det2D (w_m - v_m) (w_m1 - v_m) ∧ 0 < det2D (w_m1 - v_m) (v_m1 - v_m)) →
      (∀ x : ℝ × ℝ, wRay (P_out ++ C_dom.reverse) x =
        ∑ m : Fin (C_dom.length - 1),
          (wRay [C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)),
                 P_out[m.val]'(Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) hLenP.symm),
                 P_out[m.val + 1]'(Nat.lt_of_lt_of_eq (Nat.add_lt_of_lt_sub m.isLt) hLenP.symm)] x +
           wRay [C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)),
                 P_out[m.val + 1]'(Nat.lt_of_lt_of_eq (Nat.add_lt_of_lt_sub m.isLt) hLenP.symm),
                 C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt)] x)) →
      (∀ (h0p : 0 < P_out.length) (hLp : P_out.length - 1 < P_out.length)
         (h0c : 0 < C_dom.length) (hLc : C_dom.length - 1 < C_dom.length)
         (h0t : 0 < C_tgt.length) (hLt : C_tgt.length - 1 < C_tgt.length),
        let E_in := C_dom[0]'h0c
        let E_out := C_dom[C_dom.length - 1]'hLc
        C_tgt[0]'h0t = E_in ∧ C_tgt[C_tgt.length - 1]'hLt = E_out ∧
        E_in.1 = x_wall ∧ E_out.1 = x_wall ∧ E_in.2 < E_out.2 ∧
        (P_out[0]'h0p).1 = x_wall ∧ (P_out[P_out.length - 1]'hLp).1 = x_wall ∧
        (P_out[0]'h0p).2 < E_in.2 ∧ E_out.2 < (P_out[P_out.length - 1]'hLp).2 ∧
        (∀ m : Fin P_out.length, m.val ≠ 0 → m.val ≠ P_out.length - 1 →
          x_wall < (P_out[m.val]'m.isLt).1) ∧
        (∀ p ∈ cmOpenChainSet C_dom,
          p = E_in ∨ p = E_out ∨ (x_wall < p.1 ∧ p ∉ polyEdgeSet2D P_out)) ∧
        (∀ p ∈ cmOpenChainSet C_tgt,
          p = E_in ∨ p = E_out ∨ x_wall < p.1) ∧
        jordanDisk2D C_tgt ⊆ jordanDisk2D C_dom ∧
        (∀ p ∈ polyEdgeSet2D (P_out ++ C_tgt.reverse) \ cmOpenChainSet C_tgt,
          p ∉ jordanDisk2D C_tgt)) →
      ∃ (domTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (ψ_loc ψ_loc_inv : ℝ × ℝ → ℝ × ℝ),
        wt2IsLocalDiskPAHomeo P_out domTris ψ_loc ψ_loc_inv ∧
        IsCompact (jordanDisk2D P_out) ∧
        (∀ p ∈ jordanDisk2D P_out,
          p ∈ jordanDisk2D C_dom ∨
          ∃ m : Fin (C_dom.length - 1),
            p ∈ triHull2D (C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)),
                           P_out[m.val]'(Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) hLenP.symm),
                           P_out[m.val + 1]'(Nat.lt_of_lt_of_eq (Nat.add_lt_of_lt_sub m.isLt) hLenP.symm)) ∪
                triHull2D (C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)),
                           P_out[m.val + 1]'(Nat.lt_of_lt_of_eq (Nat.add_lt_of_lt_sub m.isLt) hLenP.symm),
                           C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt))) ∧
        (∀ (h0c : 0 < C_dom.length) (hLc : C_dom.length - 1 < C_dom.length),
          let E_in := C_dom[0]'h0c
          let E_out := C_dom[C_dom.length - 1]'hLc
          E_in ∈ jordanDisk2D P_out ∧
          E_out ∈ jordanDisk2D P_out ∧
          cmOpenChainSet C_dom ⊆ jordanDisk2D P_out ∧
          ψ_loc E_in = E_in ∧
          ψ_loc E_out = E_out ∧
          ψ_loc '' (cmOpenChainSet C_dom) = cmOpenChainSet C_tgt) :=
by
  classical
  intro hWind hMeisters hPair P_out C_dom C_tgt x_wall hLen4 hLenP hLenT
    hSimple_out hSimple_dom hSimple_tgt hSimple_bdom hSimple_btgt
    hw_out hw_dom hw_tgt hw_bdom hw_btgt
    hAdd_dom hAdd_tgt hDet hTel hWall_all
  have h0p : 0 < P_out.length := by omega
  have hLp : P_out.length - 1 < P_out.length := by omega
  have h0c : 0 < C_dom.length := by omega
  have hLc : C_dom.length - 1 < C_dom.length := by omega
  have h0t : 0 < C_tgt.length := by omega
  have hLt : C_tgt.length - 1 < C_tgt.length := by omega
  let E_in : ℝ × ℝ := C_dom[0]'h0c
  let E_out : ℝ × ℝ := C_dom[C_dom.length - 1]'hLc
  obtain ⟨hCtgt0, hCtgtL, hEin_x, hEout_x, hEin_lt_Eout,
      hP0_x, hPL_x, hP0_lt_Ein, hEout_lt_PL, hP_mid_x,
      hChain_dom, hChain_tgt, hSub_tgt_dom, hDisj_btgt⟩ :=
    hWall_all h0p hLp h0c hLc h0t hLt
  change C_tgt[0]'h0t = E_in at hCtgt0
  change C_tgt[C_tgt.length - 1]'hLt = E_out at hCtgtL
  change E_in.1 = x_wall at hEin_x
  change E_out.1 = x_wall at hEout_x
  change E_in.2 < E_out.2 at hEin_lt_Eout
  change (P_out[0]'h0p).2 < E_in.2 at hP0_lt_Ein
  change E_out.2 < (P_out[P_out.length - 1]'hLp).2 at hEout_lt_PL
  change ∀ p ∈ cmOpenChainSet C_dom,
    p = E_in ∨ p = E_out ∨ (x_wall < p.1 ∧ p ∉ polyEdgeSet2D P_out) at hChain_dom
  change ∀ p ∈ cmOpenChainSet C_tgt, p = E_in ∨ p = E_out ∨ x_wall < p.1 at hChain_tgt

  have hGetEq : ∀ (L : List (ℝ × ℝ)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro _ _ _ _ _ rfl; rfl

  have hVert_out : ∀ v ∈ P_out, x_wall ≤ v.1 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    by_cases hi0 : i = 0
    · rw [hGetEq P_out i 0 hi h0p hi0, hP0_x]
    · by_cases hiL : i = P_out.length - 1
      · rw [hGetEq P_out i (P_out.length - 1) hi hLp hiL, hPL_x]
      · exact le_of_lt (hP_mid_x ⟨i, hi⟩ hi0 hiL)

  have hSegClosed : ∀ u v : ℝ × ℝ, IsClosed (segment ℝ u v) := by
    intro u v
    rw [segment_eq_image]
    exact (isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))).isClosed

  have hEdgeClosed : ∀ Q : List (ℝ × ℝ), IsClosed (polyEdgeSet2D Q) := by
    intro Q
    unfold polyEdgeSet2D
    exact isClosed_iUnion_of_finite (fun i => hSegClosed _ _)

  have hTriListCompact : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      IsCompact (⋃ t ∈ L, triHull2D t) := by
    intro L
    induction L with
    | nil => simp [isCompact_empty]
    | cons t tl ih =>
      simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left]
      exact (Set.Finite.isCompact_convexHull ℝ
        (Set.Finite.insert t.1 (Set.Finite.insert t.2.1 (Set.finite_singleton t.2.2)))).union ih

  have hBaryHull : ∀ (a b c p : ℝ × ℝ),
      p ∈ triHull2D (a, b, c) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          p = α₀ • a + α₁ • b + α₂ • c := by
    intro a b c p
    let S : Set (ℝ × ℝ) := {x | ∃ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧ x = α₀ • a + α₁ • b + α₂ • c}
    have hConvS : Convex ℝ S := by
      rintro x ⟨α₀, α₁, α₂, hα0, hα1, hα2, hαs, rfl⟩
             y ⟨γ₀, γ₁, γ₂, hγ0, hγ1, hγ2, hγs, rfl⟩ u v hu hv huv
      refine ⟨u * α₀ + v * γ₀, u * α₁ + v * γ₁, u * α₂ + v * γ₂,
        add_nonneg (mul_nonneg hu hα0) (mul_nonneg hv hγ0),
        add_nonneg (mul_nonneg hu hα1) (mul_nonneg hv hγ1),
        add_nonneg (mul_nonneg hu hα2) (mul_nonneg hv hγ2),
        by linear_combination u * hαs + v * hγs + huv,
        by ext <;> simp <;> ring⟩
    have hSub1 : triHull2D (a, b, c) ⊆ S := by
      refine convexHull_min ?_ hConvS
      rintro x (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    constructor
    · exact fun hp => hSub1 hp
    · rintro ⟨α₀, α₁, α₂, hα0, hα1, hα2, hαs, rfl⟩
      have ha_mem : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hb_mem : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hc_mem : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hConvH : Convex ℝ (triHull2D (a, b, c)) := convex_convexHull ℝ _
      by_cases h12 : α₁ + α₂ = 0
      · have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        rw [h0, h1, h2]
        simpa using ha_mem
      · have hpos : 0 < α₁ + α₂ := lt_of_le_of_ne (add_nonneg hα1 hα2) (Ne.symm h12)
        have hne : α₁ + α₂ ≠ 0 := ne_of_gt hpos
        let w : ℝ × ℝ := (α₁ / (α₁ + α₂)) • b + (α₂ / (α₁ + α₂)) • c
        have hw_mem : w ∈ triHull2D (a, b, c) :=
          hConvH hb_mem hc_mem (div_nonneg hα1 (le_of_lt hpos)) (div_nonneg hα2 (le_of_lt hpos))
            (by rw [← add_div, div_self hne])
        have hp_mem : α₀ • a + (α₁ + α₂) • w ∈ triHull2D (a, b, c) :=
          hConvH ha_mem hw_mem hα0 (le_of_lt hpos) (by linarith)
        have hp_eq : α₀ • a + (α₁ + α₂) • w = α₀ • a + α₁ • b + α₂ • c := by
          dsimp [w]
          ext <;> simp <;> field_simp [hne] <;> ring
        rwa [← hp_eq]

  
  have hPolyEdgeSplit : ∀ (Q : List (ℝ × ℝ)) (_h3 : 3 ≤ Q.length)
      (h0Q : 0 < Q.length) (hLQ : Q.length - 1 < Q.length),
      polyEdgeSet2D Q = cmOpenChainSet Q ∪ segment ℝ (Q[Q.length - 1]'hLQ) (Q[0]'h0Q) := by
    intro Q h3 h0Q hLQ
    ext p
    constructor
    · intro hp
      rcases Set.mem_iUnion.mp hp with ⟨i, hi_seg⟩
      by_cases hi : i.val < Q.length - 1
      · have hmod : (i.val + 1) % Q.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        left
        refine Set.mem_iUnion.mpr ⟨⟨i.val, hi⟩, ?_⟩
        dsimp only
        have he0 : Q[i.val]'(Nat.lt_of_lt_of_le hi (Nat.sub_le _ _)) = Q[i.val]'i.isLt := rfl
        have he1 : Q[i.val + 1]'(Nat.add_lt_of_lt_sub hi) =
            Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
          hGetEq Q _ _ _ _ hmod.symm
        rwa [he0, he1]
      · have hi_eq : i.val = Q.length - 1 := by omega
        have hmod : (i.val + 1) % Q.length = 0 := by
          rw [show i.val + 1 = Q.length by omega, Nat.mod_self]
        right
        have he0 : Q[Q.length - 1]'hLQ = Q[i.val]'i.isLt := hGetEq Q _ _ _ _ hi_eq.symm
        have he1 : Q[0]'h0Q =
            Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
          hGetEq Q _ _ _ _ hmod.symm
        rwa [he0, he1]
    · rintro (hp_ch | hp_cl)
      · rcases Set.mem_iUnion.mp hp_ch with ⟨m, hm_seg⟩
        have hm_lt : m.val < Q.length := Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)
        have hmod : (m.val + 1) % Q.length = m.val + 1 :=
          Nat.mod_eq_of_lt (Nat.add_lt_of_lt_sub m.isLt)
        refine Set.mem_iUnion.mpr ⟨⟨m.val, hm_lt⟩, ?_⟩
        dsimp only
        have he1 : Q[(m.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm_lt)) =
            Q[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt) :=
          hGetEq Q _ _ _ _ hmod
        rwa [he1]
      · refine Set.mem_iUnion.mpr ⟨⟨Q.length - 1, hLQ⟩, ?_⟩
        dsimp only
        have hmod : (Q.length - 1 + 1) % Q.length = 0 := by
          rw [show Q.length - 1 + 1 = Q.length by omega, Nat.mod_self]
        have he1 : Q[(Q.length - 1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hLQ)) =
            Q[0]'h0Q :=
          hGetEq Q _ _ _ _ hmod
        rwa [he1]

  have hRevSeamIdx : ∀ (C : List (ℝ × ℝ)) (hLenC : C.length = C_dom.length)
      (m : Fin (C.length - 1))
      (hk : 2 * C_dom.length - 2 - m.val < (P_out ++ C.reverse).length)
      (hk1 : (2 * C_dom.length - 2 - m.val + 1) % (P_out ++ C.reverse).length <
        (P_out ++ C.reverse).length),
      (P_out ++ C.reverse)[2 * C_dom.length - 2 - m.val]'hk =
        C[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt) ∧
      (P_out ++ C.reverse)[(2 * C_dom.length - 2 - m.val + 1) % (P_out ++ C.reverse).length]'hk1 =
        C[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) := by
    intro C hLenC m hk hk1
    have hm_lt : m.val < C_dom.length - 1 := by have := m.isLt; omega
    have hLen_b : (P_out ++ C.reverse).length = 2 * C_dom.length := by
      simp [hLenP, hLenC]; omega
    have hge0 : P_out.length ≤ 2 * C_dom.length - 2 - m.val := by omega
    have hmod : (2 * C_dom.length - 2 - m.val + 1) % (P_out ++ C.reverse).length =
        2 * C_dom.length - 1 - m.val := by
      rw [hLen_b, show 2 * C_dom.length - 2 - m.val + 1 = 2 * C_dom.length - 1 - m.val by omega]
      exact Nat.mod_eq_of_lt (by omega)
    have hk1' : 2 * C_dom.length - 1 - m.val < (P_out ++ C.reverse).length := by omega
    have hge1 : P_out.length ≤ 2 * C_dom.length - 1 - m.val := by omega
    constructor
    · rw [List.getElem_append_right hge0, List.getElem_reverse]
      exact hGetEq C _ _ _ _ (by omega)
    · rw [hGetEq (P_out ++ C.reverse) _ _ hk1 hk1' hmod,
          List.getElem_append_right hge1, List.getElem_reverse]
      exact hGetEq C _ _ _ _ (by omega)

  have hBandEdgeSplit : ∀ (C : List (ℝ × ℝ)) (hLenC : C.length = C_dom.length)
      (h0C : 0 < C.length) (hLC : C.length - 1 < C.length),
      polyEdgeSet2D (P_out ++ C.reverse) =
        cmOpenChainSet P_out ∪ segment ℝ (P_out[P_out.length - 1]'hLp) (C[C.length - 1]'hLC) ∪
        cmOpenChainSet C ∪ segment ℝ (C[0]'h0C) (P_out[0]'h0p) := by
    intro C hLenC h0C hLC
    have hLen_b : (P_out ++ C.reverse).length = 2 * C_dom.length := by
      simp [hLenP, hLenC]; omega
    ext p
    constructor
    · intro hp
      rcases Set.mem_iUnion.mp hp with ⟨k, hk_seg⟩
      have hk_lt : k.val < 2 * C_dom.length := by have := k.isLt; omega
      by_cases h1 : k.val < P_out.length - 1
      · left; left; left
        have hk0_p : k.val < P_out.length := by omega
        have hk1_p : k.val + 1 < P_out.length := by omega
        have hk1_b : k.val + 1 < (P_out ++ C.reverse).length := by omega
        have hmod : (k.val + 1) % (P_out ++ C.reverse).length = k.val + 1 :=
          Nat.mod_eq_of_lt hk1_b
        have he0 : (P_out ++ C.reverse)[k.val]'k.isLt = P_out[k.val]'hk0_p :=
          List.getElem_append_left hk0_p
        have he1 : (P_out ++ C.reverse)[(k.val + 1) % (P_out ++ C.reverse).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            P_out[k.val + 1]'hk1_p := by
          rw [hGetEq (P_out ++ C.reverse) _ (k.val + 1) _ hk1_b hmod]
          exact List.getElem_append_left hk1_p
        rw [he0, he1] at hk_seg
        exact Set.mem_iUnion.mpr ⟨⟨k.val, h1⟩, hk_seg⟩
      · by_cases h2 : k.val = P_out.length - 1
        · left; left; right
          have hP_lt_b : P_out.length < (P_out ++ C.reverse).length := by omega
          have hmod : (k.val + 1) % (P_out ++ C.reverse).length = P_out.length := by
            rw [show k.val + 1 = P_out.length by omega]
            exact Nat.mod_eq_of_lt hP_lt_b
          have he0 : (P_out ++ C.reverse)[k.val]'k.isLt = P_out[P_out.length - 1]'hLp := by
            have hk_p : k.val < P_out.length := by omega
            rw [List.getElem_append_left hk_p]
            exact hGetEq P_out _ _ _ _ h2
          have he1 : (P_out ++ C.reverse)[(k.val + 1) % (P_out ++ C.reverse).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              C[C.length - 1]'hLC := by
            rw [hGetEq (P_out ++ C.reverse) _ P_out.length _ hP_lt_b hmod,
                List.getElem_append_right le_rfl, List.getElem_reverse]
            exact hGetEq C _ _ _ _ (by omega)
          rwa [he0, he1] at hk_seg
        · by_cases h3 : k.val < 2 * C_dom.length - 1
          · left; right
            let m : Fin (C.length - 1) := ⟨2 * C_dom.length - 2 - k.val, by omega⟩
            have hm_eq : 2 * C_dom.length - 2 - m.val = k.val := by dsimp [m]; omega
            have hkm : 2 * C_dom.length - 2 - m.val < (P_out ++ C.reverse).length := by omega
            have hkm1 : (2 * C_dom.length - 2 - m.val + 1) % (P_out ++ C.reverse).length <
                (P_out ++ C.reverse).length :=
              Nat.mod_lt _ (by omega)
            obtain ⟨he0', he1'⟩ := hRevSeamIdx C hLenC m hkm hkm1
            have he0 : (P_out ++ C.reverse)[k.val]'k.isLt =
                C[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt) :=
              (hGetEq (P_out ++ C.reverse) _ _ _ hkm hm_eq.symm).trans he0'
            have he1 : (P_out ++ C.reverse)[(k.val + 1) % (P_out ++ C.reverse).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
                C[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) :=
              (hGetEq (P_out ++ C.reverse) _ _ _ hkm1 (by rw [hm_eq])).trans he1'
            rw [he0, he1, segment_symm] at hk_seg
            exact Set.mem_iUnion.mpr ⟨m, hk_seg⟩
          · right
            have hk_eq : k.val = 2 * C_dom.length - 1 := by omega
            have hmod : (k.val + 1) % (P_out ++ C.reverse).length = 0 := by
              rw [show k.val + 1 = (P_out ++ C.reverse).length by omega, Nat.mod_self]
            have h0_b : 0 < (P_out ++ C.reverse).length := by omega
            have hge : P_out.length ≤ k.val := by omega
            have he0 : (P_out ++ C.reverse)[k.val]'k.isLt = C[0]'h0C := by
              rw [List.getElem_append_right hge, List.getElem_reverse]
              exact hGetEq C _ _ _ _ (by omega)
            have he1 : (P_out ++ C.reverse)[(k.val + 1) % (P_out ++ C.reverse).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
                P_out[0]'h0p := by
              rw [hGetEq (P_out ++ C.reverse) _ 0 _ h0_b hmod]
              exact List.getElem_append_left h0p
            rwa [he0, he1] at hk_seg
    · rintro (((hp_p | hp_top) | hp_c) | hp_bot)
      · rcases Set.mem_iUnion.mp hp_p with ⟨m, hm_seg⟩
        have hm_b : m.val < (P_out ++ C.reverse).length := by have := m.isLt; omega
        have hm1_b : m.val + 1 < (P_out ++ C.reverse).length := by have := m.isLt; omega
        have hmod : (m.val + 1) % (P_out ++ C.reverse).length = m.val + 1 :=
          Nat.mod_eq_of_lt hm1_b
        refine Set.mem_iUnion.mpr ⟨⟨m.val, hm_b⟩, ?_⟩
        dsimp only
        have he0 : (P_out ++ C.reverse)[m.val]'hm_b =
            P_out[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) :=
          List.getElem_append_left _
        have he1 : (P_out ++ C.reverse)[(m.val + 1) % (P_out ++ C.reverse).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm_b)) =
            P_out[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt) := by
          rw [hGetEq (P_out ++ C.reverse) _ (m.val + 1) _ hm1_b hmod]
          exact List.getElem_append_left _
        rwa [he0, he1]
      · have hk_b : P_out.length - 1 < (P_out ++ C.reverse).length := by omega
        have hP_b : P_out.length < (P_out ++ C.reverse).length := by omega
        have hmod : (P_out.length - 1 + 1) % (P_out ++ C.reverse).length = P_out.length := by
          rw [show P_out.length - 1 + 1 = P_out.length by omega]
          exact Nat.mod_eq_of_lt hP_b
        refine Set.mem_iUnion.mpr ⟨⟨P_out.length - 1, hk_b⟩, ?_⟩
        dsimp only
        have he0 : (P_out ++ C.reverse)[P_out.length - 1]'hk_b = P_out[P_out.length - 1]'hLp :=
          List.getElem_append_left hLp
        have he1 : (P_out ++ C.reverse)[(P_out.length - 1 + 1) % (P_out ++ C.reverse).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_b)) =
            C[C.length - 1]'hLC := by
          rw [hGetEq (P_out ++ C.reverse) _ P_out.length _ hP_b hmod,
              List.getElem_append_right le_rfl, List.getElem_reverse]
          exact hGetEq C _ _ _ _ (by omega)
        rwa [he0, he1]
      · rcases Set.mem_iUnion.mp hp_c with ⟨m, hm_seg⟩
        have hkm : 2 * C_dom.length - 2 - m.val < (P_out ++ C.reverse).length := by
          have := m.isLt; omega
        have hkm1 : (2 * C_dom.length - 2 - m.val + 1) % (P_out ++ C.reverse).length <
            (P_out ++ C.reverse).length :=
          Nat.mod_lt _ (by omega)
        obtain ⟨he0, he1⟩ := hRevSeamIdx C hLenC m hkm hkm1
        refine Set.mem_iUnion.mpr ⟨⟨2 * C_dom.length - 2 - m.val, hkm⟩, ?_⟩
        dsimp only
        rw [he0, he1, segment_symm]
        exact hm_seg
      · have hk_b : 2 * C_dom.length - 1 < (P_out ++ C.reverse).length := by omega
        have h0_b : 0 < (P_out ++ C.reverse).length := by omega
        have hmod : (2 * C_dom.length - 1 + 1) % (P_out ++ C.reverse).length = 0 := by
          rw [hLen_b, show 2 * C_dom.length - 1 + 1 = 2 * C_dom.length by omega, Nat.mod_self]
        refine Set.mem_iUnion.mpr ⟨⟨2 * C_dom.length - 1, hk_b⟩, ?_⟩
        dsimp only
        have he0 : (P_out ++ C.reverse)[2 * C_dom.length - 1]'hk_b = C[0]'h0C := by
          rw [List.getElem_append_right (by omega), List.getElem_reverse]
          exact hGetEq C _ _ _ _ (by omega)
        have he1 : (P_out ++ C.reverse)[(2 * C_dom.length - 1 + 1) % (P_out ++ C.reverse).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_b)) =
            P_out[0]'h0p := by
          rw [hGetEq (P_out ++ C.reverse) _ 0 _ h0_b hmod]
          exact List.getElem_append_left h0p
        rwa [he0, he1]

  have hVertSeg : ∀ (u v : ℝ × ℝ), u.1 = x_wall → v.1 = x_wall → v.2 ≤ u.2 →
      segment ℝ u v = {p | p.1 = x_wall ∧ v.2 ≤ p.2 ∧ p.2 ≤ u.2} := by
    intro u v hu hv hvu
    rw [segment_symm, segment_eq_image]
    ext p
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · change (1 - θ) * v.1 + θ * u.1 = x_wall
        rw [hv, hu]; ring
      · change v.2 ≤ (1 - θ) * v.2 + θ * u.2
        nlinarith
      · change (1 - θ) * v.2 + θ * u.2 ≤ u.2
        nlinarith
    · rintro ⟨hp1, hp_lo, hp_hi⟩
      by_cases huv : u.2 = v.2
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        ext
        · simp [hv, hp1]
        · simp; linarith
      · have hpos : 0 < u.2 - v.2 := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr huv).symm
        have hne : u.2 - v.2 ≠ 0 := ne_of_gt hpos
        refine ⟨(p.2 - v.2) / (u.2 - v.2),
          ⟨div_nonneg (by linarith) (le_of_lt hpos),
           (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
        ext
        · change (1 - (p.2 - v.2) / (u.2 - v.2)) * v.1 + ((p.2 - v.2) / (u.2 - v.2)) * u.1 = p.1
          rw [hv, hu, hp1]; ring
        · change (1 - (p.2 - v.2) / (u.2 - v.2)) * v.2 + ((p.2 - v.2) / (u.2 - v.2)) * u.2 = p.2
          field_simp [hne]; ring

  have hWall3Split :
      segment ℝ (P_out[P_out.length - 1]'hLp) (P_out[0]'h0p) =
        segment ℝ (P_out[P_out.length - 1]'hLp) E_out ∪
        segment ℝ E_out E_in ∪
        segment ℝ E_in (P_out[0]'h0p) := by
    rw [hVertSeg (P_out[P_out.length - 1]'hLp) (P_out[0]'h0p) hPL_x hP0_x (by linarith),
        hVertSeg (P_out[P_out.length - 1]'hLp) E_out hPL_x hEout_x (le_of_lt hEout_lt_PL),
        hVertSeg E_out E_in hEout_x hEin_x (le_of_lt hEin_lt_Eout),
        hVertSeg E_in (P_out[0]'h0p) hEin_x hP0_x (le_of_lt hP0_lt_Ein)]
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨hx, hlo, hhi⟩
      rcases le_total p.2 E_in.2 with h1 | h1
      · exact Or.inr ⟨hx, hlo, h1⟩
      · rcases le_total p.2 E_out.2 with h2 | h2
        · exact Or.inl (Or.inr ⟨hx, h1, h2⟩)
        · exact Or.inl (Or.inl ⟨hx, h2, hhi⟩)
    · rintro ((⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩) | ⟨hx, h1, h2⟩) <;>
        exact ⟨hx, by linarith, by linarith⟩

  have hEdge_Pout :
      polyEdgeSet2D P_out =
        cmOpenChainSet P_out ∪
          (segment ℝ (P_out[P_out.length - 1]'hLp) E_out ∪
           segment ℝ E_out E_in ∪
           segment ℝ E_in (P_out[0]'h0p)) := by
    rw [hPolyEdgeSplit P_out hSimple_out.1 h0p hLp, hWall3Split]

  have hWall_sub_Pout : segment ℝ E_out E_in ⊆ polyEdgeSet2D P_out := by
    intro p hp
    rw [hEdge_Pout]
    exact Or.inr (Or.inl (Or.inr hp))

  have hOuterWall : ∀ q ∈ cmOpenChainSet P_out, q.1 ≤ x_wall →
      q = P_out[0]'h0p ∨ q = P_out[P_out.length - 1]'hLp := by
    intro q hq hqx
    rcases Set.mem_iUnion.mp hq with ⟨m, hm_seg⟩
    rw [segment_eq_image] at hm_seg
    rcases hm_seg with ⟨α, ⟨hα0, hα1⟩, hq_eq⟩
    let pm := P_out[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _))
    let pm1 := P_out[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt)
    change (1 - α) • pm + α • pm1 = q at hq_eq
    have hq1 : q.1 = (1 - α) * pm.1 + α * pm1.1 := by rw [← hq_eq]; rfl
    by_cases hm0 : m.val = 0
    · have hpm_eq : pm = P_out[0]'h0p := hGetEq P_out _ _ _ _ hm0
      have h1_lt : 1 < P_out.length := by omega
      have hpm1_eq : pm1 = P_out[1]'h1_lt := hGetEq P_out _ _ _ _ (by omega)
      have hx1 : x_wall < (P_out[1]'h1_lt).1 :=
        hP_mid_x ⟨1, h1_lt⟩ (by dsimp only; omega) (by dsimp only; omega)
      have hα_zero : α = 0 := by
        rw [hpm_eq, hpm1_eq, hP0_x] at hq1
        nlinarith
      left
      rw [← hq_eq, hα_zero, hpm_eq]
      simp
    · by_cases hmL : m.val = P_out.length - 2
      · have hx_m : x_wall < pm.1 :=
          hP_mid_x ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)⟩ hm0 (by dsimp only; omega)
        have hpm1_eq : pm1 = P_out[P_out.length - 1]'hLp := hGetEq P_out _ _ _ _ (by omega)
        have hα_one : α = 1 := by
          rw [hpm1_eq, hPL_x] at hq1
          nlinarith
        right
        rw [← hq_eq, hα_one, hpm1_eq]
        simp
      · have hm_lt : m.val < P_out.length - 1 := m.isLt
        have hx_m : x_wall < pm.1 :=
          hP_mid_x ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)⟩ hm0 (by dsimp only; omega)
        have hx_m1 : x_wall < pm1.1 :=
          hP_mid_x ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩ (by dsimp only; omega) (by dsimp only; omega)
        exfalso
        rcases eq_or_lt_of_le hα0 with rfl | hα_pos
        · simp only [sub_zero, one_mul, zero_mul, add_zero] at hq1
          linarith
        · have h1 : (1 - α) * x_wall ≤ (1 - α) * pm.1 :=
            mul_le_mul_of_nonneg_left (le_of_lt hx_m) (by linarith)
          have h2 : α * x_wall < α * pm1.1 :=
            mul_lt_mul_of_pos_left hx_m1 hα_pos
          have hsum : (1 - α) * x_wall + α * x_wall = x_wall := by ring
          linarith

  have hWestAndEdgeDisj : ∀ (C : List (ℝ × ℝ)) (hLenC : C.length = C_dom.length)
      (h0C : 0 < C.length) (hLC : C.length - 1 < C.length),
      C[0]'h0C = E_in → C[C.length - 1]'hLC = E_out →
      (∀ p ∈ cmOpenChainSet C, p = E_in ∨ p = E_out ∨ x_wall < p.1) →
      (∀ p ∈ segment ℝ E_out E_in, p ∉ cmOpenChainSet C →
        Disjoint (segment ℝ (x_wall - 1, p.2) p) (polyEdgeSet2D (P_out ++ C.reverse))) ∧
      (∀ p ∈ polyEdgeSet2D (P_out ++ C.reverse) \ cmOpenChainSet C,
        p ∉ polyEdgeSet2D C) := by
    intro C hLenC h0C hLC hC0 hCL hChainC
    have hEin_mem : E_in ∈ cmOpenChainSet C := by
      have h0_sub : 0 < C.length - 1 := by omega
      refine Set.mem_iUnion.mpr ⟨⟨0, h0_sub⟩, ?_⟩
      dsimp only
      rw [hGetEq C 0 0 _ h0C rfl, hC0]
      exact left_mem_segment ℝ _ _
    have hEout_mem : E_out ∈ cmOpenChainSet C := by
      have hL_sub : C.length - 2 < C.length - 1 := by omega
      refine Set.mem_iUnion.mpr ⟨⟨C.length - 2, hL_sub⟩, ?_⟩
      dsimp only
      rw [hGetEq C (C.length - 2 + 1) (C.length - 1) _ hLC (by omega), hCL]
      exact right_mem_segment ℝ _ _
    have hWest : ∀ p ∈ segment ℝ E_out E_in, p ∉ cmOpenChainSet C →
        Disjoint (segment ℝ (x_wall - 1, p.2) p) (polyEdgeSet2D (P_out ++ C.reverse)) := by
      intro p hp_seg hp_nch
      have hp_vert : p.1 = x_wall ∧ E_in.2 ≤ p.2 ∧ p.2 ≤ E_out.2 := by
        rwa [hVertSeg E_out E_in hEout_x hEin_x (le_of_lt hEin_lt_Eout)] at hp_seg
      have hp_ne_in : p ≠ E_in := fun h => hp_nch (h ▸ hEin_mem)
      have hp_ne_out : p ≠ E_out := fun h => hp_nch (h ▸ hEout_mem)
      have hp2_gt : E_in.2 < p.2 := by
        refine lt_of_le_of_ne hp_vert.2.1 (fun h => hp_ne_in ?_)
        exact Prod.ext (hp_vert.1.trans hEin_x.symm) h.symm
      have hp2_lt : p.2 < E_out.2 := by
        refine lt_of_le_of_ne hp_vert.2.2 (fun h => hp_ne_out ?_)
        exact Prod.ext (hp_vert.1.trans hEout_x.symm) h
      rw [Set.disjoint_left]
      intro q hq_west hq_edge
      rw [segment_eq_image] at hq_west
      rcases hq_west with ⟨θ, ⟨hθ0, hθ1⟩, hq_eq⟩
      have hq1 : q.1 ≤ x_wall := by
        have h1 : q.1 = (1 - θ) * (x_wall - 1) + θ * p.1 := by rw [← hq_eq]; rfl
        rw [hp_vert.1] at h1
        linarith
      have hq2 : q.2 = p.2 := by
        have h2 : q.2 = (1 - θ) * p.2 + θ * p.2 := by rw [← hq_eq]; rfl
        linarith
      rw [hBandEdgeSplit C hLenC h0C hLC] at hq_edge
      rcases hq_edge with ((hq_p | hq_top) | hq_c) | hq_bot
      · rcases hOuterWall q hq_p hq1 with rfl | rfl
        · linarith
        · linarith
      · rw [hCL, hVertSeg (P_out[P_out.length - 1]'hLp) E_out hPL_x hEout_x (le_of_lt hEout_lt_PL)] at hq_top
        linarith [hq_top.2.1]
      · rcases hChainC q hq_c with rfl | rfl | hqx_gt
        · linarith
        · linarith
        · linarith
      · rw [hC0, hVertSeg E_in (P_out[0]'h0p) hEin_x hP0_x (le_of_lt hP0_lt_Ein)] at hq_bot
        linarith [hq_bot.2.2]
    refine ⟨hWest, ?_⟩
    rintro p ⟨hp_b, hp_nch⟩ hp_c
    rw [hPolyEdgeSplit C (by omega) h0C hLC, hC0, hCL] at hp_c
    rcases hp_c with hp_ch | hp_wall
    · exact hp_nch hp_ch
    · exact Set.disjoint_left.mp (hWest p hp_wall hp_nch) (right_mem_segment ℝ _ _) hp_b

  obtain ⟨hWest_dom, hEdgeDisj_dom⟩ := hWestAndEdgeDisj C_dom rfl h0c hLc rfl rfl
    (fun p hp => by
      rcases hChain_dom p hp with h | h | ⟨hx, _⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr hx))

  obtain ⟨hWest_tgt, _⟩ := hWestAndEdgeDisj C_tgt hLenT h0t hLt hCtgt0 hCtgtL hChain_tgt

  
  obtain ⟨ε_out, tris_out, hTri_out, _⟩ := hMeisters P_out hSimple_out
  have hDiskOut_eq_tri : jordanDisk2D P_out = ⋃ t ∈ tris_out, triHull2D t := by
    ext p
    constructor
    · rintro (hp_e | ⟨hp_ne, hp_w⟩)
      · exact hTri_out.2.2.2.1 hp_e
      · rcases (hTri_out.2.2.2.2.1 p hp_ne).2 with h0 | hε
        · exact (hp_w h0).elim
        · exact (hTri_out.2.2.2.2.1 p hp_ne).1.mpr hε
    · intro hp
      by_cases hp_e : p ∈ polyEdgeSet2D P_out
      · exact Or.inl hp_e
      · have hw_ε : wRay P_out p = ε_out := (hTri_out.2.2.2.2.1 p hp_e).1.mp hp
        have hε_ne : ε_out ≠ 0 := by rcases hTri_out.1 with rfl | rfl <;> decide
        exact Or.inr ⟨hp_e, by rw [hw_ε]; exact hε_ne⟩

  have hComp_out : IsCompact (jordanDisk2D P_out) := by
    rw [hDiskOut_eq_tri]
    exact hTriListCompact tris_out

  have hDiskOut_wall : ∀ p ∈ jordanDisk2D P_out, x_wall ≤ p.1 := by
    have hConv_wall : Convex ℝ {q : ℝ × ℝ | x_wall ≤ q.1} := by
      intro x hx y hy a b ha hb hab
      change x_wall ≤ a * x.1 + b * y.1
      calc x_wall = (a + b) * x_wall := by rw [hab, one_mul]
        _ = a * x_wall + b * x_wall := add_mul a b x_wall
        _ ≤ a * x.1 + b * y.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    intro p hp
    rw [hDiskOut_eq_tri] at hp
    obtain ⟨t, ht_mem, hpt⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨ht1, ht2, ht3, _⟩ := hTri_out.2.1 t ht_mem
    refine convexHull_min ?_ hConv_wall hpt
    rintro q (rfl | rfl | rfl)
    · exact hVert_out t.1 ht1
    · exact hVert_out t.2.1 ht2
    · exact hVert_out t.2.2 ht3

  have hBaryPerturb : ∀ (a b c q : ℝ × ℝ) (r : ℝ),
      0 < det2D (b - a) (c - a) →
      q ∈ triHull2D (a, b, c) →
      0 < r →
      ∃ z ∈ Metric.ball q r, z ∈ triInt2D (a, b, c) := by
    intro a b c q r hD hq hr
    obtain ⟨α₀, α₁, α₂, hα0, hα1, hα2, hαs, hq_eq⟩ := (hBaryHull a b c q).mp hq
    let bary : ℝ × ℝ := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
    let denom : ℝ := 2 * (‖bary - q‖ + 1)
    have hnorm_nn : 0 ≤ ‖bary - q‖ := norm_nonneg _
    have hdenom_pos : 0 < denom := by dsimp [denom]; linarith
    let t : ℝ := min (1 / 2 : ℝ) (r / denom)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr hdenom_pos)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let z : ℝ × ℝ := (1 - t) • q + t • bary
    let β₀ : ℝ := (1 - t) * α₀ + t / 3
    let β₁ : ℝ := (1 - t) * α₁ + t / 3
    let β₂ : ℝ := (1 - t) * α₂ + t / 3
    have h1t_pos : 0 < 1 - t := by linarith
    have hβ0_pos : 0 < β₀ := by
      dsimp [β₀]; linarith [mul_nonneg (le_of_lt h1t_pos) hα0]
    have hβ1_pos : 0 < β₁ := by
      dsimp [β₁]; linarith [mul_nonneg (le_of_lt h1t_pos) hα1]
    have hβ2_pos : 0 < β₂ := by
      dsimp [β₂]; linarith [mul_nonneg (le_of_lt h1t_pos) hα2]
    have hβ_sum : β₀ + β₁ + β₂ = 1 := by
      dsimp [β₀, β₁, β₂]; linear_combination (1 - t) * hαs
    have hz_bary : z = β₀ • a + β₁ • b + β₂ • c := by
      dsimp [z, bary, β₀, β₁, β₂]
      rw [hq_eq]
      ext <;> simp <;> ring
    have hz_ball : z ∈ Metric.ball q r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hzq : z - q = t • (bary - q) := by
        dsimp [z]; ext <;> simp <;> ring
      rw [hzq, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      have ht_le : t ≤ r / denom := min_le_right _ _
      have hmul_le : t * denom ≤ (r / denom) * denom :=
        mul_le_mul_of_nonneg_right ht_le (le_of_lt hdenom_pos)
      rw [div_mul_cancel₀ r (ne_of_gt hdenom_pos)] at hmul_le
      have hexp : t * denom = 2 * (t * ‖bary - q‖) + 2 * t := by
        dsimp [denom]; ring
      have htn_nn : 0 ≤ t * ‖bary - q‖ := mul_nonneg (le_of_lt ht_pos) hnorm_nn
      linarith
    have hz_hull : z ∈ triHull2D (a, b, c) :=
      (hBaryHull a b c z).mpr
        ⟨β₀, β₁, β₂, le_of_lt hβ0_pos, le_of_lt hβ1_pos, le_of_lt hβ2_pos, hβ_sum, hz_bary⟩
    refine ⟨z, hz_ball, hz_hull, ?_⟩
    rintro ((hz_ab | hz_bc) | hz_ca)
    · rw [segment_eq_image] at hz_ab
      rcases hz_ab with ⟨s, _, hs_eq⟩
      have hd1 : det2D (b - a) (z - a) = β₂ * det2D (b - a) (c - a) := by
        have h0' : β₀ = 1 - β₁ - β₂ := by linarith
        rw [hz_bary, h0']
        dsimp [det2D]; ring
      have hd0 : det2D (b - a) (z - a) = 0 := by
        rw [← hs_eq]
        dsimp [det2D]; ring
      linarith [mul_pos hβ2_pos hD]
    · rw [segment_eq_image] at hz_bc
      rcases hz_bc with ⟨s, _, hs_eq⟩
      have hd1 : det2D (c - b) (z - b) = β₀ * det2D (b - a) (c - a) := by
        have h1' : β₁ = 1 - β₀ - β₂ := by linarith
        rw [hz_bary, h1']
        dsimp [det2D]; ring
      have hd0 : det2D (c - b) (z - b) = 0 := by
        rw [← hs_eq]
        dsimp [det2D]; ring
      linarith [mul_pos hβ0_pos hD]
    · rw [segment_eq_image] at hz_ca
      rcases hz_ca with ⟨s, _, hs_eq⟩
      have hd1 : det2D (z - a) (c - a) = β₁ * det2D (b - a) (c - a) := by
        have h0' : β₀ = 1 - β₁ - β₂ := by linarith
        rw [hz_bary, h0']
        dsimp [det2D]; ring
      have hd0 : det2D (z - a) (c - a) = 0 := by
        rw [← hs_eq]
        dsimp [det2D]; ring
      linarith [mul_pos hβ1_pos hD]

  let T1 (m : Fin (C_dom.length - 1)) : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    (C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)),
     P_out[m.val]'(Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) hLenP.symm),
     P_out[m.val + 1]'(Nat.lt_of_lt_of_eq (Nat.add_lt_of_lt_sub m.isLt) hLenP.symm))
  let T2 (m : Fin (C_dom.length - 1)) : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    (C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)),
     P_out[m.val + 1]'(Nat.lt_of_lt_of_eq (Nat.add_lt_of_lt_sub m.isLt) hLenP.symm),
     C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt))

  have hCollarTriWind : ∀ (m : Fin (C_dom.length - 1)),
      (∀ x : ℝ × ℝ, x ∉ triHull2D (T1 m) → wRay [(T1 m).1, (T1 m).2.1, (T1 m).2.2] x = 0) ∧
      (∀ x : ℝ × ℝ, x ∈ triInt2D (T1 m) → wRay [(T1 m).1, (T1 m).2.1, (T1 m).2.2] x = 1) ∧
      (∀ x : ℝ × ℝ, 0 ≤ wRay [(T1 m).1, (T1 m).2.1, (T1 m).2.2] x) ∧
      (∀ x : ℝ × ℝ, x ∉ triHull2D (T2 m) → wRay [(T2 m).1, (T2 m).2.1, (T2 m).2.2] x = 0) ∧
      (∀ x : ℝ × ℝ, x ∈ triInt2D (T2 m) → wRay [(T2 m).1, (T2 m).2.1, (T2 m).2.2] x = 1) ∧
      (∀ x : ℝ × ℝ, 0 ≤ wRay [(T2 m).1, (T2 m).2.1, (T2 m).2.2] x) := by
    intro m
    obtain ⟨h1_out, h1_int, h1_bin⟩ :=
      hWind.2.2.2.2.1 (T1 m).1 (T1 m).2.1 (T1 m).2.2 1 (Or.inl rfl) (by simpa using (hDet m).1)
    obtain ⟨h2_out, h2_int, h2_bin⟩ :=
      hWind.2.2.2.2.1 (T2 m).1 (T2 m).2.1 (T2 m).2.2 1 (Or.inl rfl) (by simpa using (hDet m).2)
    refine ⟨h1_out, h1_int, fun x => ?_, h2_out, h2_int, fun x => ?_⟩
    · rcases h1_bin rfl x with h0 | h1 <;> omega
    · rcases h2_bin rfl x with h0 | h1 <;> omega

  have hCollarHullPerturb : ∀ (m : Fin (C_dom.length - 1)) (q : ℝ × ℝ) (r : ℝ),
      q ∈ triHull2D (T1 m) ∪ triHull2D (T2 m) → 0 < r →
      ∃ z ∈ Metric.ball q r, 1 ≤ wRay (P_out ++ C_dom.reverse) z := by
    intro m q r hq hr
    have hSumNonneg : ∀ (z : ℝ × ℝ) (i : Fin (C_dom.length - 1)), i ∈ Finset.univ →
        0 ≤ wRay [(T1 i).1, (T1 i).2.1, (T1 i).2.2] z +
            wRay [(T2 i).1, (T2 i).2.1, (T2 i).2.2] z := by
      intro z i _
      exact add_nonneg ((hCollarTriWind i).2.2.1 z) ((hCollarTriWind i).2.2.2.2.2 z)
    rcases hq with hq1 | hq2
    · obtain ⟨z, hz_ball, hz_int⟩ :=
        hBaryPerturb (T1 m).1 (T1 m).2.1 (T1 m).2.2 q r (hDet m).1 hq1 hr
      refine ⟨z, hz_ball, ?_⟩
      have hw1 : wRay [(T1 m).1, (T1 m).2.1, (T1 m).2.2] z = 1 :=
        (hCollarTriWind m).2.1 z hz_int
      have hw2 : 0 ≤ wRay [(T2 m).1, (T2 m).2.1, (T2 m).2.2] z :=
        (hCollarTriWind m).2.2.2.2.2 z
      have hle := Finset.single_le_sum (hSumNonneg z) (Finset.mem_univ m)
      have htel_z := hTel z
      change wRay (P_out ++ C_dom.reverse) z =
        ∑ i : Fin (C_dom.length - 1),
          (wRay [(T1 i).1, (T1 i).2.1, (T1 i).2.2] z +
           wRay [(T2 i).1, (T2 i).2.1, (T2 i).2.2] z) at htel_z
      omega
    · obtain ⟨z, hz_ball, hz_int⟩ :=
        hBaryPerturb (T2 m).1 (T2 m).2.1 (T2 m).2.2 q r (hDet m).2 hq2 hr
      refine ⟨z, hz_ball, ?_⟩
      have hw1 : 0 ≤ wRay [(T1 m).1, (T1 m).2.1, (T1 m).2.2] z :=
        (hCollarTriWind m).2.2.1 z
      have hw2 : wRay [(T2 m).1, (T2 m).2.1, (T2 m).2.2] z = 1 :=
        (hCollarTriWind m).2.2.2.2.1 z hz_int
      have hle := Finset.single_le_sum (hSumNonneg z) (Finset.mem_univ m)
      have htel_z := hTel z
      change wRay (P_out ++ C_dom.reverse) z =
        ∑ i : Fin (C_dom.length - 1),
          (wRay [(T1 i).1, (T1 i).2.1, (T1 i).2.2] z +
           wRay [(T2 i).1, (T2 i).2.1, (T2 i).2.2] z) at htel_z
      omega

  have hEin_in_out : E_in ∈ jordanDisk2D P_out :=
    Set.subset_union_left (hWall_sub_Pout (right_mem_segment ℝ E_out E_in))

  have hEout_in_out : E_out ∈ jordanDisk2D P_out :=
    Set.subset_union_left (hWall_sub_Pout (left_mem_segment ℝ E_out E_in))

  have hChainDom_sub_out : cmOpenChainSet C_dom ⊆ jordanDisk2D P_out := by
    intro p hp
    rcases hChain_dom p hp with rfl | rfl | ⟨_, hp_nout⟩
    · exact hEin_in_out
    · exact hEout_in_out
    · rcases Set.mem_iUnion.mp hp with ⟨m, hm_seg⟩
      have hp_T2 : p ∈ triHull2D (T2 m) :=
        (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (by simp [T2]))
          (subset_convexHull ℝ _ (by simp [T2])) hm_seg
      have hOpen_compl : IsOpen ((polyEdgeSet2D P_out)ᶜ) := (hEdgeClosed P_out).isOpen_compl
      obtain ⟨r, hr, hBall_sub⟩ := Metric.isOpen_iff.mp hOpen_compl p hp_nout
      have hBall_disj : Disjoint (Metric.ball p r) (polyEdgeSet2D P_out) :=
        Set.subset_compl_iff_disjoint_right.mp hBall_sub
      obtain ⟨z, hz_ball, hz_w⟩ := hCollarHullPerturb m p r (Or.inr hp_T2) hr
      have hw_dom_z : 0 ≤ wRay C_dom z := by rcases hw_dom z with h0 | h1 <;> omega
      have hw_out_z : 1 ≤ wRay P_out z := by linarith [hAdd_dom z]
      have hw_eq : wRay P_out p = wRay P_out z :=
        hWind.2.2.1 P_out hSimple_out.1 (Metric.ball p r)
          (convex_ball p r).isPreconnected hBall_disj p (Metric.mem_ball_self hr) z hz_ball
      exact Or.inr ⟨hp_nout, by omega⟩

  have hDiskDom_sub_out : jordanDisk2D C_dom ⊆ jordanDisk2D P_out := by
    rintro p (hp_e | ⟨_, hp_w⟩)
    · rw [hPolyEdgeSplit C_dom hSimple_dom.1 h0c hLc] at hp_e
      rcases hp_e with hp_ch | hp_wall
      · exact hChainDom_sub_out hp_ch
      · exact Set.subset_union_left (hWall_sub_Pout hp_wall)
    · by_cases hp_out_e : p ∈ polyEdgeSet2D P_out
      · exact Or.inl hp_out_e
      · have hw_c1 : wRay C_dom p = 1 := by rcases hw_dom p with h0 | h1; exact (hp_w h0).elim; exact h1
        have hw_b0 : 0 ≤ wRay (P_out ++ C_dom.reverse) p := by
          rcases hw_bdom p with h0 | h1 <;> omega
        have hw_p : 1 ≤ wRay P_out p := by linarith [hAdd_dom p]
        exact Or.inr ⟨hp_out_e, by omega⟩

  have hOuterPiecesInCollar : ∀ p ∈ cmOpenChainSet P_out ∪
        segment ℝ (P_out[P_out.length - 1]'hLp) E_out ∪
        segment ℝ E_in (P_out[0]'h0p),
      ∃ m : Fin (C_dom.length - 1), p ∈ triHull2D (T1 m) ∪ triHull2D (T2 m) := by
    rintro p ((hp_ch | hp_top) | hp_bot)
    · rcases Set.mem_iUnion.mp hp_ch with ⟨j, hj_seg⟩
      let m : Fin (C_dom.length - 1) := ⟨j.val, by have := j.isLt; omega⟩
      refine ⟨m, Or.inl ?_⟩
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp [T1, m]))
        (subset_convexHull ℝ _ (by simp [T1, m])) hj_seg
    · let m : Fin (C_dom.length - 1) := ⟨C_dom.length - 2, by omega⟩
      refine ⟨m, Or.inr ?_⟩
      have he1 : P_out[P_out.length - 1]'hLp = (T2 m).2.1 :=
        hGetEq P_out _ _ _ _ (by dsimp [m]; omega)
      have he2 : E_out = (T2 m).2.2 :=
        hGetEq C_dom _ _ _ _ (by dsimp [m]; omega)
      rw [he1, he2] at hp_top
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) hp_top
    · let m : Fin (C_dom.length - 1) := ⟨0, by omega⟩
      refine ⟨m, Or.inl ?_⟩
      have he1 : E_in = (T1 m).1 := rfl
      have he2 : P_out[0]'h0p = (T1 m).2.1 := rfl
      rw [he1, he2] at hp_bot
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) hp_bot

  have hDisj_bdom : ∀ p ∈ polyEdgeSet2D (P_out ++ C_dom.reverse) \ cmOpenChainSet C_dom,
      p ∉ jordanDisk2D C_dom := by
    rintro p ⟨hp_b, hp_nch⟩ hp_disk
    have hp_ne_c : p ∉ polyEdgeSet2D C_dom := hEdgeDisj_dom p ⟨hp_b, hp_nch⟩
    rcases hp_disk with hp_e | ⟨_, hp_w⟩
    · exact hp_ne_c hp_e
    · have hw_c1 : wRay C_dom p = 1 := by
        rcases hw_dom p with h0 | h1
        · exact (hp_w h0).elim
        · exact h1
      have hp_three : p ∈ cmOpenChainSet P_out ∪
          segment ℝ (P_out[P_out.length - 1]'hLp) E_out ∪
          segment ℝ E_in (P_out[0]'h0p) := by
        rw [hBandEdgeSplit C_dom rfl h0c hLc] at hp_b
        rcases hp_b with ((h1 | h2) | h3) | h4
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · exact (hp_nch h3).elim
        · exact Or.inr h4
      obtain ⟨m, hp_col⟩ := hOuterPiecesInCollar p hp_three
      have hOpen_compl : IsOpen ((polyEdgeSet2D C_dom)ᶜ) := (hEdgeClosed C_dom).isOpen_compl
      obtain ⟨r, hr, hBall_sub⟩ := Metric.isOpen_iff.mp hOpen_compl p hp_ne_c
      have hBall_disj : Disjoint (Metric.ball p r) (polyEdgeSet2D C_dom) :=
        Set.subset_compl_iff_disjoint_right.mp hBall_sub
      obtain ⟨z, hz_ball, hz_wb⟩ := hCollarHullPerturb m p r hp_col hr
      have hw_cz : wRay C_dom z = wRay C_dom p :=
        (hWind.2.2.1 C_dom hSimple_dom.1 (Metric.ball p r)
          (convex_ball p r).isPreconnected hBall_disj p (Metric.mem_ball_self hr) z hz_ball).symm
      have hw_out_z := hw_out z
      have hadd_z := hAdd_dom z
      omega

  have hCollarCover : ∀ p ∈ jordanDisk2D P_out,
      p ∈ jordanDisk2D C_dom ∨
      ∃ m : Fin (C_dom.length - 1), p ∈ triHull2D (T1 m) ∪ triHull2D (T2 m) := by
    intro p hp
    by_cases hp_dom : p ∈ jordanDisk2D C_dom
    · exact Or.inl hp_dom
    · right
      have hp_ne_c : p ∉ polyEdgeSet2D C_dom := fun h => hp_dom (Or.inl h)
      have hp_nwall : p ∉ segment ℝ E_out E_in := by
        intro hw
        apply hp_ne_c
        rw [hPolyEdgeSplit C_dom hSimple_dom.1 h0c hLc]
        exact Or.inr hw
      rcases hp with hp_e | ⟨_, hp_w⟩
      · rw [hEdge_Pout] at hp_e
        rcases hp_e with h1 | ((h2 | h3) | h4)
        · exact hOuterPiecesInCollar p (Or.inl (Or.inl h1))
        · exact hOuterPiecesInCollar p (Or.inl (Or.inr h2))
        · exact (hp_nwall h3).elim
        · exact hOuterPiecesInCollar p (Or.inr h4)
      · have hw_c0 : wRay C_dom p = 0 := by
          by_contra hne
          exact hp_dom (Or.inr ⟨hp_ne_c, hne⟩)
        have hw_b_ne : wRay (P_out ++ C_dom.reverse) p ≠ 0 := by
          have hadd := hAdd_dom p
          omega
        by_contra h_none
        push_neg at h_none
        have hsum0 : (∑ m : Fin (C_dom.length - 1),
            (wRay [(T1 m).1, (T1 m).2.1, (T1 m).2.2] p +
             wRay [(T2 m).1, (T2 m).2.1, (T2 m).2.2] p)) = 0 := by
          refine Finset.sum_eq_zero (fun m _ => ?_)
          have hn1 : p ∉ triHull2D (T1 m) := fun h => h_none m (Or.inl h)
          have hn2 : p ∉ triHull2D (T2 m) := fun h => h_none m (Or.inr h)
          rw [(hCollarTriWind m).1 p hn1, (hCollarTriWind m).2.2.2.1 p hn2, add_zero]
        have htel_p := hTel p
        change wRay (P_out ++ C_dom.reverse) p =
          ∑ m : Fin (C_dom.length - 1),
            (wRay [(T1 m).1, (T1 m).2.1, (T1 m).2.2] p +
             wRay [(T2 m).1, (T2 m).2.1, (T2 m).2.2] p) at htel_p
        exact hw_b_ne (htel_p.trans hsum0)

  
  have hCrosscutSplit : ∀ (C : List (ℝ × ℝ)) (hLenC : C.length = C_dom.length)
      (h0C : 0 < C.length) (hLC : C.length - 1 < C.length),
      C[0]'h0C = E_in → C[C.length - 1]'hLC = E_out →
      (∀ x : ℝ × ℝ, wRay C x = 0 ∨ wRay C x = 1) →
      (∀ x : ℝ × ℝ, wRay (P_out ++ C.reverse) x = 0 ∨ wRay (P_out ++ C.reverse) x = 1) →
      (∀ x : ℝ × ℝ, wRay (P_out ++ C.reverse) x + wRay C x = wRay P_out x) →
      jordanDisk2D C ⊆ jordanDisk2D P_out →
      (∀ p ∈ polyEdgeSet2D (P_out ++ C.reverse) \ cmOpenChainSet C, p ∉ jordanDisk2D C) →
      (∀ p ∈ segment ℝ E_out E_in, p ∉ cmOpenChainSet C →
        Disjoint (segment ℝ (x_wall - 1, p.2) p) (polyEdgeSet2D (P_out ++ C.reverse))) →
      jordanDisk2D (P_out ++ C.reverse) ∪ jordanDisk2D C = jordanDisk2D P_out ∧
      jordanDisk2D (P_out ++ C.reverse) ∩ jordanDisk2D C = cmOpenChainSet C := by
    intro C hLenC h0C hLC hC0 hCL hw_C hw_bC hAdd_C hSub_C_out hDisj_bC hWest_C
    let P_b := P_out ++ C.reverse
    have hEdge_C : polyEdgeSet2D C = cmOpenChainSet C ∪ segment ℝ E_out E_in := by
      rw [hPolyEdgeSplit C (by omega) h0C hLC, hC0, hCL]
    have hEdge_Pb : polyEdgeSet2D P_b =
        cmOpenChainSet P_out ∪ segment ℝ (P_out[P_out.length - 1]'hLp) E_out ∪
        cmOpenChainSet C ∪ segment ℝ E_in (P_out[0]'h0p) := by
      simpa only [P_b, hC0, hCL] using hBandEdgeSplit C hLenC h0C hLC
    constructor
    · ext p
      simp only [Set.mem_union]
      constructor
      · rintro (hp_b | hp_c)
        · rcases hp_b with hp_eb | ⟨_, hp_wb⟩
          · rw [hEdge_Pb] at hp_eb
            rcases hp_eb with ((h1 | h2) | h3) | h4
            · exact Or.inl (by rw [hEdge_Pout]; exact Or.inl h1)
            · exact Or.inl (by rw [hEdge_Pout]; exact Or.inr (Or.inl (Or.inl h2)))
            · exact hSub_C_out (Or.inl (by rw [hEdge_C]; exact Or.inl h3))
            · exact Or.inl (by rw [hEdge_Pout]; exact Or.inr (Or.inr h4))
          · by_cases hp_ep : p ∈ polyEdgeSet2D P_out
            · exact Or.inl hp_ep
            · have hwb1 : wRay P_b p = 1 := by
                rcases hw_bC p with h0 | h1; exact (hp_wb h0).elim; exact h1
              have hwc0 : 0 ≤ wRay C p := by rcases hw_C p with h0 | h1 <;> omega
              have hwp : 1 ≤ wRay P_out p := by linarith [hAdd_C p]
              exact Or.inr ⟨hp_ep, by omega⟩
        · exact hSub_C_out hp_c
      · rintro (hp_ep | ⟨_, hp_wp⟩)
        · rw [hEdge_Pout] at hp_ep
          rcases hp_ep with h1 | ((h2 | h3) | h4)
          · exact Or.inl (Or.inl (by rw [hEdge_Pb]; exact Or.inl (Or.inl (Or.inl h1))))
          · exact Or.inl (Or.inl (by rw [hEdge_Pb]; exact Or.inl (Or.inl (Or.inr h2))))
          · exact Or.inr (Or.inl (by rw [hEdge_C]; exact Or.inr h3))
          · exact Or.inl (Or.inl (by rw [hEdge_Pb]; exact Or.inr h4))
        · by_cases hp_eb : p ∈ polyEdgeSet2D P_b
          · exact Or.inl (Or.inl hp_eb)
          · by_cases hp_ec : p ∈ polyEdgeSet2D C
            · exact Or.inr (Or.inl hp_ec)
            · have hsum_ne : wRay P_b p + wRay C p ≠ 0 := by rwa [hAdd_C p]
              by_cases hwb : wRay P_b p = 0
              · exact Or.inr (Or.inr ⟨hp_ec, by omega⟩)
              · exact Or.inl (Or.inr ⟨hp_eb, hwb⟩)
    · ext p
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨hp_b, hp_c⟩
        by_contra hp_nch
        rcases hp_b with hp_eb | ⟨hp_neb, hp_wb⟩
        · exact hDisj_bC p ⟨hp_eb, hp_nch⟩ hp_c
        · have hwb1 : wRay P_b p = 1 := by
            rcases hw_bC p with h0 | h1; exact (hp_wb h0).elim; exact h1
          rcases hp_c with hp_ec | ⟨_, hp_wc⟩
          · rw [hEdge_C] at hp_ec
            rcases hp_ec with hp_ch | hp_wall
            · exact hp_nch hp_ch
            · let q_west : ℝ × ℝ := (x_wall - 1, p.2)
              have hq_ndisk : q_west ∉ jordanDisk2D P_out := by
                intro hq
                have hx := hDiskOut_wall q_west hq
                dsimp [q_west] at hx
                linarith
              have hq_wp0 : wRay P_out q_west = 0 := by
                by_contra hne
                have hne_e : q_west ∉ polyEdgeSet2D P_out := fun he => hq_ndisk (Or.inl he)
                exact hq_ndisk (Or.inr ⟨hne_e, hne⟩)
              have hq_wb0 : wRay P_b q_west = 0 := by
                have h1 := hw_bC q_west
                have h2 := hw_C q_west
                have h3 := hAdd_C q_west
                dsimp only [P_b] at *
                omega
              have hLenPb3 : 3 ≤ P_b.length := by
                simp only [P_b, List.length_append, List.length_reverse]; omega
              have hDisj_seg := hWest_C p hp_wall hp_nch
              have hw_eq : wRay P_b p = wRay P_b q_west :=
                hWind.2.2.1 P_b hLenPb3 (segment ℝ q_west p)
                  (convex_segment q_west p).isPreconnected hDisj_seg
                  p (right_mem_segment ℝ q_west p) q_west (left_mem_segment ℝ q_west p)
              omega
          · have hwc1 : wRay C p = 1 := by
              rcases hw_C p with h0 | h1; exact (hp_wc h0).elim; exact h1
            have hwp_bin := hw_out p
            have hadd_p := hAdd_C p
            dsimp only [P_b] at *
            omega
      · intro hp_ch
        exact ⟨Or.inl (by rw [hEdge_Pb]; exact Or.inl (Or.inr hp_ch)),
               Or.inl (by rw [hEdge_C]; exact Or.inl hp_ch)⟩

  obtain ⟨hUnion_dom, hInter_dom⟩ := hCrosscutSplit C_dom rfl h0c hLc rfl rfl
    hw_dom hw_bdom hAdd_dom hDiskDom_sub_out hDisj_bdom hWest_dom

  obtain ⟨hUnion_tgt, hInter_tgt⟩ := hCrosscutSplit C_tgt hLenT h0t hLt hCtgt0 hCtgtL
    hw_tgt hw_btgt hAdd_tgt (hSub_tgt_dom.trans hDiskDom_sub_out) hDisj_btgt hWest_tgt

  
  let P_b_dom := P_out ++ C_dom.reverse
  let P_b_tgt := P_out ++ C_tgt.reverse
  have hLen_b_eq : P_b_dom.length = P_b_tgt.length := by
    simp [P_b_dom, P_b_tgt, hLenT]

  obtain ⟨_, _, intDom_b, intTgt_b, idxTris_b, φ_b, φ_b_inv,
      _, _, _, _, _, _, hConf_b, _, _, _, _, _, hHullDom_b, hHullTgt_b,
      _, _, _, _, hCont_b, hContInv_b, hMaps_b, hMapsInv_b, hLeft_b, hRight_b,
      hBary_b, hBdry_b⟩ :=
    hPair P_b_dom P_b_tgt hSimple_bdom hSimple_btgt hLen_b_eq (fun x _ => hw_bdom x)

  obtain ⟨_, _, intDom_c, intTgt_c, idxTris_c, φ_c, φ_c_inv,
      _, _, _, _, _, _, hConf_c, _, _, _, _, _, hHullDom_c, hHullTgt_c,
      _, _, _, _, hCont_c, hContInv_c, hMaps_c, hMapsInv_c, hLeft_c, hRight_c,
      hBary_c, hBdry_c⟩ :=
    hPair C_dom C_tgt hSimple_dom hSimple_tgt hLenT.symm (fun x _ => hw_dom x)

  let domTris_b := idxTris_b.map (evalIdxTri2D intDom_b P_b_dom)
  let tgtTris_b := idxTris_b.map (evalIdxTri2D intTgt_b P_b_tgt)
  let domTris_c := idxTris_c.map (evalIdxTri2D intDom_c C_dom)
  let tgtTris_c := idxTris_c.map (evalIdxTri2D intTgt_c C_tgt)
  let D_b_dom := jordanDisk2D P_b_dom
  let D_c_dom := jordanDisk2D C_dom
  let D_b_tgt := jordanDisk2D P_b_tgt
  let D_c_tgt := jordanDisk2D C_tgt
  let D_out := jordanDisk2D P_out

  have hClosed_Db_dom : IsClosed D_b_dom := by
    change IsClosed (jordanDisk2D P_b_dom)
    rw [← hHullDom_b]
    exact (hTriListCompact domTris_b).isClosed
  have hClosed_Dc_dom : IsClosed D_c_dom := by
    change IsClosed (jordanDisk2D C_dom)
    rw [← hHullDom_c]
    exact (hTriListCompact domTris_c).isClosed
  have hClosed_Db_tgt : IsClosed D_b_tgt := by
    change IsClosed (jordanDisk2D P_b_tgt)
    rw [← hHullTgt_b]
    exact (hTriListCompact tgtTris_b).isClosed
  have hClosed_Dc_tgt : IsClosed D_c_tgt := by
    change IsClosed (jordanDisk2D C_tgt)
    rw [← hHullTgt_c]
    exact (hTriListCompact tgtTris_c).isClosed

  have hSeamEdge : ∀ (m : Fin (C_dom.length - 1)) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      let q := (1 - α) • (C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _))) +
               α • (C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt))
      let y := (1 - α) • (C_tgt[m.val]'(Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) hLenT.symm)) +
               α • (C_tgt[m.val + 1]'(Nat.lt_of_lt_of_eq (Nat.add_lt_of_lt_sub m.isLt) hLenT.symm))
      q ∈ cmOpenChainSet C_dom ∧
      y ∈ cmOpenChainSet C_tgt ∧
      φ_c q = y ∧
      φ_b q = y := by
    intro m α hα
    dsimp only
    let v0 := C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _))
    let v1 := C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt)
    let u0 := C_tgt[m.val]'(Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) hLenT.symm)
    let u1 := C_tgt[m.val + 1]'(Nat.lt_of_lt_of_eq (Nat.add_lt_of_lt_sub m.isLt) hLenT.symm)
    have hq_mem : (1 - α) • v0 + α • v1 ∈ cmOpenChainSet C_dom := by
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      rw [segment_eq_image]
      exact ⟨α, hα, rfl⟩
    have hy_mem : (1 - α) • u0 + α • u1 ∈ cmOpenChainSet C_tgt := by
      let mt : Fin (C_tgt.length - 1) := ⟨m.val, by have := m.isLt; omega⟩
      refine Set.mem_iUnion.mpr ⟨mt, ?_⟩
      rw [segment_eq_image]
      exact ⟨α, hα, rfl⟩
    have hφc_eq : φ_c ((1 - α) • v0 + α • v1) = (1 - α) • u0 + α • u1 := by
      have hk_c : m.val < C_dom.length := Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)
      have hmod_c : (m.val + 1) % C_dom.length = m.val + 1 :=
        Nat.mod_eq_of_lt (Nat.add_lt_of_lt_sub m.isLt)
      have hc := hBdry_c ⟨m.val, hk_c⟩ α hα
      dsimp only at hc
      have he_dom1 : C_dom[(m.val + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_c)) = v1 :=
        hGetEq C_dom _ _ _ _ hmod_c
      have he_tgt0 : C_tgt.getD m.val (0, 0) = u0 :=
        List.getD_eq_getElem C_tgt (0, 0) (Nat.lt_of_lt_of_eq hk_c hLenT.symm)
      have he_tgt1 : C_tgt.getD ((m.val + 1) % C_dom.length) (0, 0) = u1 := by
        rw [hmod_c]
        exact List.getD_eq_getElem C_tgt (0, 0)
          (Nat.lt_of_lt_of_eq (Nat.add_lt_of_lt_sub m.isLt) hLenT.symm)
      rwa [he_dom1, he_tgt0, he_tgt1] at hc
    have hφb_eq : φ_b ((1 - α) • v0 + α • v1) = (1 - α) • u0 + α • u1 := by
      have hLen_b : P_b_dom.length = 2 * C_dom.length := by
        simp [P_b_dom, hLenP]; omega
      let kb_val := 2 * C_dom.length - 2 - m.val
      have hkb_lt : kb_val < P_b_dom.length := by have := m.isLt; omega
      have hkb1_lt : (kb_val + 1) % P_b_dom.length < P_b_dom.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hkb_lt)
      obtain ⟨hd0, hd1⟩ := hRevSeamIdx C_dom rfl m hkb_lt hkb1_lt
      have hkb_lt_t : kb_val < P_b_tgt.length := by rw [← hLen_b_eq]; exact hkb_lt
      have hkb1_lt_t : (kb_val + 1) % P_b_dom.length < P_b_tgt.length := by
        rw [← hLen_b_eq]; exact hkb1_lt
      have hkb1_lt_t' : (kb_val + 1) % P_b_tgt.length < P_b_tgt.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hkb_lt_t)
      let mt : Fin (C_tgt.length - 1) := ⟨m.val, by have := m.isLt; omega⟩
      obtain ⟨ht0, ht1⟩ := hRevSeamIdx C_tgt hLenT mt hkb_lt_t hkb1_lt_t'
      have hβ : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
      have hb := hBdry_b ⟨kb_val, hkb_lt⟩ (1 - α) hβ
      dsimp only at hb
      rw [hd0, hd1, List.getD_eq_getElem P_b_tgt (0, 0) hkb_lt_t,
          List.getD_eq_getElem P_b_tgt (0, 0) hkb1_lt_t] at hb
      have ht1' : P_b_tgt[(kb_val + 1) % P_b_dom.length]'hkb1_lt_t = u0 := by
        rw [hGetEq P_b_tgt _ _ hkb1_lt_t hkb1_lt_t' (by rw [hLen_b_eq])]
        exact ht1
      rw [ht0, ht1'] at hb
      have hlhs : (1 - (1 - α)) • v1 + (1 - α) • v0 = (1 - α) • v0 + α • v1 := by
        ext <;> simp <;> ring
      have hrhs : (1 - (1 - α)) • u1 + (1 - α) • u0 = (1 - α) • u0 + α • u1 := by
        ext <;> simp <;> ring
      rwa [hlhs, hrhs] at hb
    exact ⟨hq_mem, hy_mem, hφc_eq, hφb_eq⟩

  let domTris := domTris_b ++ domTris_c
  let ψ_loc : ℝ × ℝ → ℝ × ℝ := fun p => if p ∈ D_b_dom then φ_b p else φ_c p
  let ψ_loc_inv : ℝ × ℝ → ℝ × ℝ := fun y => if y ∈ D_b_tgt then φ_b_inv y else φ_c_inv y

  have hEqOn_b : Set.EqOn ψ_loc φ_b D_b_dom := fun p hp => if_pos hp

  have hEqOn_c : Set.EqOn ψ_loc φ_c D_c_dom := by
    intro p hp
    dsimp [ψ_loc]
    by_cases hp_b : p ∈ D_b_dom
    · rw [if_pos hp_b]
      have hp_ch : p ∈ cmOpenChainSet C_dom := by
        rw [← hInter_dom]; exact ⟨hp_b, hp⟩
      rcases Set.mem_iUnion.mp hp_ch with ⟨m, hm_seg⟩
      rw [segment_eq_image] at hm_seg
      rcases hm_seg with ⟨α, hα, rfl⟩
      obtain ⟨_, _, hfc, hfb⟩ := hSeamEdge m α hα
      exact hfb.trans hfc.symm
    · exact if_neg hp_b

  have hEqOnInv_b : Set.EqOn ψ_loc_inv φ_b_inv D_b_tgt := fun y hy => if_pos hy

  have hEqOnInv_c : Set.EqOn ψ_loc_inv φ_c_inv D_c_tgt := by
    intro y hy
    dsimp [ψ_loc_inv]
    by_cases hy_b : y ∈ D_b_tgt
    · rw [if_pos hy_b]
      have hy_ch : y ∈ cmOpenChainSet C_tgt := by
        rw [← hInter_tgt]; exact ⟨hy_b, hy⟩
      rcases Set.mem_iUnion.mp hy_ch with ⟨mt, hmt_seg⟩
      rw [segment_eq_image] at hmt_seg
      rcases hmt_seg with ⟨α, hα, rfl⟩
      let m : Fin (C_dom.length - 1) := ⟨mt.val, by have := mt.isLt; omega⟩
      obtain ⟨hq_ch, _, hfc, hfb⟩ := hSeamEdge m α hα
      have hq_inter : (1 - α) • (C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _))) +
          α • (C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt)) ∈ D_b_dom ∩ D_c_dom := by
        rwa [hInter_dom]
      have h1 : φ_b_inv (φ_b _) = _ := hLeft_b _ hq_inter.1
      have h2 : φ_c_inv (φ_c _) = _ := hLeft_c _ hq_inter.2
      rw [hfb] at h1
      rw [hfc] at h2
      exact h1.trans h2.symm
    · exact if_neg hy_b

  have hImg_chain : ψ_loc '' (cmOpenChainSet C_dom) = cmOpenChainSet C_tgt := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq_c : q ∈ D_c_dom := by
        have hq_in : q ∈ D_b_dom ∩ D_c_dom := by rwa [hInter_dom]
        exact hq_in.2
      rw [hEqOn_c hq_c]
      rcases Set.mem_iUnion.mp hq with ⟨m, hm_seg⟩
      rw [segment_eq_image] at hm_seg
      rcases hm_seg with ⟨α, hα, rfl⟩
      obtain ⟨_, hy_mem, hfc, _⟩ := hSeamEdge m α hα
      rwa [hfc]
    · intro hy
      rcases Set.mem_iUnion.mp hy with ⟨mt, hmt_seg⟩
      rw [segment_eq_image] at hmt_seg
      rcases hmt_seg with ⟨α, hα, rfl⟩
      let m : Fin (C_dom.length - 1) := ⟨mt.val, by have := mt.isLt; omega⟩
      obtain ⟨hq_mem, _, hfc, _⟩ := hSeamEdge m α hα
      let q_pt : ℝ × ℝ :=
        (1 - α) • (C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _))) +
        α • (C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt))
      have hq_in : q_pt ∈ D_b_dom ∩ D_c_dom := by rwa [hInter_dom]
      exact ⟨q_pt, hq_mem, (hEqOn_c hq_in.2).trans hfc⟩

  have hBdry_Pout : ∀ p ∈ polyEdgeSet2D P_out, ψ_loc p = p := by
    have hLen_b : P_b_dom.length = 2 * C_dom.length := by
      simp [P_b_dom, hLenP]; omega
    intro p hp
    rw [hEdge_Pout] at hp
    rcases hp with hp_ch | ((hp_top | hp_wall) | hp_bot)
    · have hp_eb : p ∈ D_b_dom :=
        Or.inl (by rw [hBandEdgeSplit C_dom rfl h0c hLc]; exact Or.inl (Or.inl (Or.inl hp_ch)))
      rw [hEqOn_b hp_eb]
      rcases Set.mem_iUnion.mp hp_ch with ⟨m, hm_seg⟩
      rw [segment_eq_image] at hm_seg
      rcases hm_seg with ⟨α, hα, rfl⟩
      have hk_b : m.val < P_b_dom.length := by have := m.isLt; omega
      have hk1_b : m.val + 1 < P_b_dom.length := by have := m.isLt; omega
      have hmod : (m.val + 1) % P_b_dom.length = m.val + 1 := Nat.mod_eq_of_lt hk1_b
      have hk_bt : m.val < P_b_tgt.length := by rw [← hLen_b_eq]; exact hk_b
      have hk1_bt : m.val + 1 < P_b_tgt.length := by rw [← hLen_b_eq]; exact hk1_b
      have hb := hBdry_b ⟨m.val, hk_b⟩ α hα
      dsimp only at hb
      have hd0 : P_b_dom[m.val]'hk_b =
          P_out[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) :=
        List.getElem_append_left _
      have hd1 : P_b_dom[(m.val + 1) % P_b_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_b)) =
          P_out[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt) := by
        rw [hGetEq P_b_dom _ (m.val + 1) _ hk1_b hmod]
        exact List.getElem_append_left _
      have ht0 : P_b_tgt.getD m.val (0, 0) =
          P_out[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) := by
        rw [List.getD_eq_getElem P_b_tgt (0, 0) hk_bt]
        exact List.getElem_append_left _
      have ht1 : P_b_tgt.getD ((m.val + 1) % P_b_dom.length) (0, 0) =
          P_out[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt) := by
        rw [hmod, List.getD_eq_getElem P_b_tgt (0, 0) hk1_bt]
        exact List.getElem_append_left _
      rwa [hd0, hd1, ht0, ht1] at hb
    · have hp_eb : p ∈ D_b_dom :=
        Or.inl (by rw [hBandEdgeSplit C_dom rfl h0c hLc]; exact Or.inl (Or.inl (Or.inr hp_top)))
      rw [hEqOn_b hp_eb]
      rw [segment_eq_image] at hp_top
      rcases hp_top with ⟨α, hα, rfl⟩
      have hk_b : P_out.length - 1 < P_b_dom.length := by omega
      have hP_b : P_out.length < P_b_dom.length := by omega
      have hmod : (P_out.length - 1 + 1) % P_b_dom.length = P_out.length := by
        rw [show P_out.length - 1 + 1 = P_out.length by omega]
        exact Nat.mod_eq_of_lt hP_b
      have hk_bt : P_out.length - 1 < P_b_tgt.length := by rw [← hLen_b_eq]; exact hk_b
      have hP_bt : P_out.length < P_b_tgt.length := by rw [← hLen_b_eq]; exact hP_b
      have hb := hBdry_b ⟨P_out.length - 1, hk_b⟩ α hα
      dsimp only at hb
      have hd0 : P_b_dom[P_out.length - 1]'hk_b = P_out[P_out.length - 1]'hLp :=
        List.getElem_append_left hLp
      have hd1 : P_b_dom[(P_out.length - 1 + 1) % P_b_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_b)) =
          E_out := by
        rw [hGetEq P_b_dom _ P_out.length _ hP_b hmod,
            List.getElem_append_right le_rfl, List.getElem_reverse]
        exact hGetEq C_dom _ _ _ _ (by omega)
      have ht0 : P_b_tgt.getD (P_out.length - 1) (0, 0) = P_out[P_out.length - 1]'hLp := by
        rw [List.getD_eq_getElem P_b_tgt (0, 0) hk_bt]
        exact List.getElem_append_left hLp
      have ht1 : P_b_tgt.getD ((P_out.length - 1 + 1) % P_b_dom.length) (0, 0) = E_out := by
        rw [hmod, List.getD_eq_getElem P_b_tgt (0, 0) hP_bt,
            List.getElem_append_right le_rfl, List.getElem_reverse]
        exact (hGetEq C_tgt _ _ _ hLt (by omega)).trans hCtgtL
      rwa [hd0, hd1, ht0, ht1] at hb
    · have hp_ec : p ∈ D_c_dom :=
        Or.inl (by rw [hPolyEdgeSplit C_dom hSimple_dom.1 h0c hLc]; exact Or.inr hp_wall)
      rw [hEqOn_c hp_ec]
      rw [segment_eq_image] at hp_wall
      rcases hp_wall with ⟨α, hα, rfl⟩
      have hmod : (C_dom.length - 1 + 1) % C_dom.length = 0 := by
        rw [show C_dom.length - 1 + 1 = C_dom.length by omega, Nat.mod_self]
      have hc := hBdry_c ⟨C_dom.length - 1, hLc⟩ α hα
      dsimp only at hc
      have hd1 : C_dom[(C_dom.length - 1 + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hLc)) =
          E_in :=
        hGetEq C_dom _ 0 _ h0c hmod
      have ht0 : C_tgt.getD (C_dom.length - 1) (0, 0) = E_out := by
        have hLc_t : C_dom.length - 1 < C_tgt.length := by omega
        rw [List.getD_eq_getElem C_tgt (0, 0) hLc_t]
        exact (hGetEq C_tgt _ _ _ hLt (by omega)).trans hCtgtL
      have ht1 : C_tgt.getD ((C_dom.length - 1 + 1) % C_dom.length) (0, 0) = E_in := by
        rw [hmod, List.getD_eq_getElem C_tgt (0, 0) h0t]
        exact hCtgt0
      rwa [hd1, ht0, ht1] at hc
    · have hp_eb : p ∈ D_b_dom :=
        Or.inl (by rw [hBandEdgeSplit C_dom rfl h0c hLc]; exact Or.inr hp_bot)
      rw [hEqOn_b hp_eb]
      rw [segment_eq_image] at hp_bot
      rcases hp_bot with ⟨α, hα, rfl⟩
      have hk_b : 2 * C_dom.length - 1 < P_b_dom.length := by omega
      have h0_b : 0 < P_b_dom.length := by omega
      have hmod : (2 * C_dom.length - 1 + 1) % P_b_dom.length = 0 := by
        rw [hLen_b, show 2 * C_dom.length - 1 + 1 = 2 * C_dom.length by omega, Nat.mod_self]
      have hk_bt : 2 * C_dom.length - 1 < P_b_tgt.length := by rw [← hLen_b_eq]; exact hk_b
      have h0_bt : 0 < P_b_tgt.length := by rw [← hLen_b_eq]; exact h0_b
      have hb := hBdry_b ⟨2 * C_dom.length - 1, hk_b⟩ α hα
      dsimp only at hb
      have hd0 : P_b_dom[2 * C_dom.length - 1]'hk_b = E_in := by
        rw [List.getElem_append_right (by omega), List.getElem_reverse]
        exact hGetEq C_dom _ 0 _ h0c (by omega)
      have hd1 : P_b_dom[(2 * C_dom.length - 1 + 1) % P_b_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_b)) =
          P_out[0]'h0p := by
        rw [hGetEq P_b_dom _ 0 _ h0_b hmod]
        exact List.getElem_append_left h0p
      have ht0 : P_b_tgt.getD (2 * C_dom.length - 1) (0, 0) = E_in := by
        rw [List.getD_eq_getElem P_b_tgt (0, 0) hk_bt,
            List.getElem_append_right (by omega), List.getElem_reverse]
        exact (hGetEq C_tgt _ 0 _ h0t (by omega)).trans hCtgt0
      have ht1 : P_b_tgt.getD ((2 * C_dom.length - 1 + 1) % P_b_dom.length) (0, 0) =
          P_out[0]'h0p := by
        rw [hmod, List.getD_eq_getElem P_b_tgt (0, 0) h0_bt]
        exact List.getElem_append_left h0p
      rwa [hd0, hd1, ht0, ht1] at hb

  have hLocPA : wt2IsLocalDiskPAHomeo P_out domTris ψ_loc ψ_loc_inv := by
    refine ⟨hSimple_out, fun x _ => hw_out x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hBdry_Pout, ?_⟩
    · intro d hd
      rcases List.mem_append.mp hd with hdb | hdc
      · exact hConf_b.2.1 d hdb
      · exact hConf_c.2.1 d hdc
    · change (⋃ d ∈ domTris_b ++ domTris_c, triHull2D d) = D_out
      have hSplitU : (⋃ d ∈ domTris_b ++ domTris_c, triHull2D d) =
          (⋃ d ∈ domTris_b, triHull2D d) ∪ (⋃ d ∈ domTris_c, triHull2D d) := by
        ext p
        simp only [Set.mem_iUnion₂, Set.mem_union, List.mem_append]
        constructor
        · rintro ⟨d, hdb | hdc, hp⟩
          · exact Or.inl ⟨d, hdb, hp⟩
          · exact Or.inr ⟨d, hdc, hp⟩
        · rintro (⟨d, hdb, hp⟩ | ⟨d, hdc, hp⟩)
          · exact ⟨d, Or.inl hdb, hp⟩
          · exact ⟨d, Or.inr hdc, hp⟩
      rw [hSplitU, hHullDom_b, hHullDom_c]
      exact hUnion_dom
    · change ContinuousOn ψ_loc D_out
      rw [show D_out = D_b_dom ∪ D_c_dom from hUnion_dom.symm]
      exact ContinuousOn.union_of_isClosed
        (hCont_b.congr hEqOn_b) (hCont_c.congr hEqOn_c) hClosed_Db_dom hClosed_Dc_dom
    · change ContinuousOn ψ_loc_inv D_out
      rw [show D_out = D_b_tgt ∪ D_c_tgt from hUnion_tgt.symm]
      exact ContinuousOn.union_of_isClosed
        (hContInv_b.congr hEqOnInv_b) (hContInv_c.congr hEqOnInv_c)
        hClosed_Db_tgt hClosed_Dc_tgt
    · intro p hp
      change ψ_loc p ∈ jordanDisk2D P_out
      rw [← hUnion_dom] at hp
      rw [← hUnion_tgt]
      rcases hp with hp_b | hp_c
      · rw [hEqOn_b hp_b]
        exact Or.inl (hMaps_b hp_b)
      · rw [hEqOn_c hp_c]
        exact Or.inr (hMaps_c hp_c)
    · intro y hy
      change ψ_loc_inv y ∈ jordanDisk2D P_out
      rw [← hUnion_tgt] at hy
      rw [← hUnion_dom]
      rcases hy with hy_b | hy_c
      · rw [hEqOnInv_b hy_b]
        exact Or.inl (hMapsInv_b hy_b)
      · rw [hEqOnInv_c hy_c]
        exact Or.inr (hMapsInv_c hy_c)
    · intro p hp
      rw [← hUnion_dom] at hp
      rcases hp with hp_b | hp_c
      · rw [hEqOn_b hp_b, hEqOnInv_b (hMaps_b hp_b)]
        exact hLeft_b p hp_b
      · rw [hEqOn_c hp_c, hEqOnInv_c (hMaps_c hp_c)]
        exact hLeft_c p hp_c
    · intro y hy
      rw [← hUnion_tgt] at hy
      rcases hy with hy_b | hy_c
      · rw [hEqOnInv_b hy_b, hEqOn_b (hMapsInv_b hy_b)]
        exact hRight_b y hy_b
      · rw [hEqOnInv_c hy_c, hEqOn_c (hMapsInv_c hy_c)]
        exact hRight_c y hy_c
    · intro d hd α β γ hα hβ hγ hsum
      rcases List.mem_append.mp hd with hdb | hdc
      · rcases List.mem_map.mp hdb with ⟨t, ht, rfl⟩
        let d₀ := evalIdxTri2D intDom_b P_b_dom t
        let u₀ := evalIdxTri2D intTgt_b P_b_tgt t
        have hSub : triHull2D d₀ ⊆ D_b_dom := by
          change triHull2D d₀ ⊆ jordanDisk2D P_b_dom
          rw [← hHullDom_b]
          intro x hx
          exact Set.mem_iUnion₂.mpr ⟨d₀, hdb, hx⟩
        have hv1 : d₀.1 ∈ D_b_dom := hSub (subset_convexHull ℝ _ (by simp))
        have hv2 : d₀.2.1 ∈ D_b_dom := hSub (subset_convexHull ℝ _ (by simp))
        have hv3 : d₀.2.2 ∈ D_b_dom := hSub (subset_convexHull ℝ _ (by simp))
        have hcomb : α • d₀.1 + β • d₀.2.1 + γ • d₀.2.2 ∈ D_b_dom :=
          hSub ((hBaryHull d₀.1 d₀.2.1 d₀.2.2 _).mpr ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩)
        have hf1 : φ_b d₀.1 = u₀.1 := by
          simpa using hBary_b t ht 1 0 0 zero_le_one le_rfl le_rfl (by norm_num)
        have hf2 : φ_b d₀.2.1 = u₀.2.1 := by
          simpa using hBary_b t ht 0 1 0 le_rfl zero_le_one le_rfl (by norm_num)
        have hf3 : φ_b d₀.2.2 = u₀.2.2 := by
          simpa using hBary_b t ht 0 0 1 le_rfl le_rfl zero_le_one (by norm_num)
        change ψ_loc (α • d₀.1 + β • d₀.2.1 + γ • d₀.2.2) =
          α • ψ_loc d₀.1 + β • ψ_loc d₀.2.1 + γ • ψ_loc d₀.2.2
        rw [hEqOn_b hcomb, hEqOn_b hv1, hEqOn_b hv2, hEqOn_b hv3, hf1, hf2, hf3]
        exact hBary_b t ht α β γ hα hβ hγ hsum
      · rcases List.mem_map.mp hdc with ⟨t, ht, rfl⟩
        let d₀ := evalIdxTri2D intDom_c C_dom t
        let u₀ := evalIdxTri2D intTgt_c C_tgt t
        have hSub : triHull2D d₀ ⊆ D_c_dom := by
          change triHull2D d₀ ⊆ jordanDisk2D C_dom
          rw [← hHullDom_c]
          intro x hx
          exact Set.mem_iUnion₂.mpr ⟨d₀, hdc, hx⟩
        have hv1 : d₀.1 ∈ D_c_dom := hSub (subset_convexHull ℝ _ (by simp))
        have hv2 : d₀.2.1 ∈ D_c_dom := hSub (subset_convexHull ℝ _ (by simp))
        have hv3 : d₀.2.2 ∈ D_c_dom := hSub (subset_convexHull ℝ _ (by simp))
        have hcomb : α • d₀.1 + β • d₀.2.1 + γ • d₀.2.2 ∈ D_c_dom :=
          hSub ((hBaryHull d₀.1 d₀.2.1 d₀.2.2 _).mpr ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩)
        have hf1 : φ_c d₀.1 = u₀.1 := by
          simpa using hBary_c t ht 1 0 0 zero_le_one le_rfl le_rfl (by norm_num)
        have hf2 : φ_c d₀.2.1 = u₀.2.1 := by
          simpa using hBary_c t ht 0 1 0 le_rfl zero_le_one le_rfl (by norm_num)
        have hf3 : φ_c d₀.2.2 = u₀.2.2 := by
          simpa using hBary_c t ht 0 0 1 le_rfl le_rfl zero_le_one (by norm_num)
        change ψ_loc (α • d₀.1 + β • d₀.2.1 + γ • d₀.2.2) =
          α • ψ_loc d₀.1 + β • ψ_loc d₀.2.1 + γ • ψ_loc d₀.2.2
        rw [hEqOn_c hcomb, hEqOn_c hv1, hEqOn_c hv2, hEqOn_c hv3, hf1, hf2, hf3]
        exact hBary_c t ht α β γ hα hβ hγ hsum

  refine ⟨domTris, ψ_loc, ψ_loc_inv, hLocPA, hComp_out, hCollarCover, ?_⟩
  intro h0c' hLc'
  have he_in : C_dom[0]'h0c' = E_in := rfl
  have he_out : C_dom[C_dom.length - 1]'hLc' = E_out := rfl
  dsimp only
  rw [he_in, he_out]
  exact ⟨hEin_in_out, hEout_in_out, hChainDom_sub_out,
         hBdry_Pout E_in (hWall_sub_Pout (right_mem_segment ℝ E_out E_in)),
         hBdry_Pout E_out (hWall_sub_Pout (left_mem_segment ℝ E_out E_in)),
         hImg_chain⟩


theorem clamped_miter_polygon_local_pa_homeo : WindingEngineSpec → MeistersParabolaProp → PairedPolyHomeoProp →
    ∀ (A : List (ℝ × ℝ)) (E_in E_out : ℝ × ℝ) (δ : ℝ) (W_open : Set (ℝ × ℝ)),
      3 ≤ A.length →
      0 < δ → δ < 1 / 8 →
      (∀ h0 : 0 < A.length, ∀ hL : A.length - 1 < A.length,
        let p₀ := A[0]'h0
        let p_L := A[A.length - 1]'hL
        let K_base := jordanDisk2D A ∪ convexHull ℝ ({E_in, p₀, p_L, E_out} : Set (ℝ × ℝ))
        p₀.1 = 0 ∧ p_L.1 = 0 ∧ p₀.2 < p_L.2 ∧
        p_L.2 - p₀.2 < 1 ∧ E_out.2 - E_in.2 < 1 ∧
        E_in.1 = -2 * δ ∧ E_out.1 = -2 * δ ∧
        E_in.2 < E_out.2 ∧
        IsSimplePoly2D A ∧
        (∀ i : ℕ, ∀ hi : i + 1 < A.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          let q := (1 - α) • (A[i]'(Nat.lt_of_succ_lt hi)) + α • (A[i + 1]'hi)
          ((i = 0 ∧ α = 0) ∨ (i + 1 = A.length - 1 ∧ α = 1)) ∨ (0 < q.1 ∧ q.1 < 1 - 4 * δ)) ∧
        Disjoint (segment ℝ E_in p₀) (segment ℝ p_L E_out) ∧
        (∀ k n : ℤ, (k ≠ 0 ∨ n ≠ 0) →
          Disjoint K_base ((fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (n : ℝ))) '' K_base)) ∧
        IsOpen W_open ∧
        K_base ⊆ W_open) →
      ∃ (P_out : List (ℝ × ℝ))
        (domTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (ψ_loc ψ_loc_inv : ℝ × ℝ → ℝ × ℝ),
        let K_supp := jordanDisk2D P_out
        wt2IsLocalDiskPAHomeo P_out domTris ψ_loc ψ_loc_inv ∧
        IsCompact K_supp ∧
        K_supp ⊆ W_open ∧
        K_supp ⊆ {p : ℝ × ℝ | -2 * δ ≤ p.1 ∧ p.1 ≤ 1 - 3 * δ} ∧
        (∀ k n : ℤ, (k ≠ 0 ∨ n ≠ 0) →
          Disjoint K_supp ((fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (n : ℝ))) '' K_supp)) ∧
        (∀ h0 : 0 < A.length, ∀ hL : A.length - 1 < A.length,
          let p₀ := A[0]'h0
          let p_L := A[A.length - 1]'hL
          let M_in : ℝ × ℝ := (1 / 2 : ℝ) • (E_in + p₀)
          let M_out : ℝ × ℝ := (1 / 2 : ℝ) • (E_out + p_L)
          let chainSet :=
            segment ℝ E_in p₀ ∪
              (⋃ i : Fin (A.length - 1),
                segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
                  (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) ∪
              segment ℝ p_L E_out
          E_in ∈ K_supp ∧ E_out ∈ K_supp ∧ chainSet ⊆ K_supp ∧
          ψ_loc E_in = E_in ∧ ψ_loc E_out = E_out ∧
          ψ_loc '' chainSet =
            segment ℝ E_in M_in ∪
            segment ℝ M_in M_out ∪
            segment ℝ M_out E_out) :=
by
  intro hWind hMeisters hPair A E_in E_out δ W_open hLen3 hδ_pos hδ_lt hProps
  have hGetEq : ∀ (L : List (ℝ × ℝ)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro _ _ _ _ _ rfl
    rfl
  have h0 : 0 < A.length := by omega
  have hL : A.length - 1 < A.length := by omega
  obtain ⟨hp₀_x, hpL_x, hp_lt, hp_diff, hE_diff, hEin_x, hEout_x, hE_lt,
      hSimpleA, hIntA, hDisj_seg, hDisj_Z2, hOpenW, hSubW⟩ := hProps h0 hL
  obtain ⟨hLen_dom, hLen_tgt, hSimple_dom, hSimple_tgt, hDisk_dom, hDisk_tgt_sub,
      hDisk_tgt_props, hChain_dom, hChain_tgt, hWall_dom, hWall_tgt,
      r_clear, hr_pos, hr_le, hClear⟩ :=
    miter_core_target_polys_and_clearance hWind hMeisters A E_in E_out δ W_open
      hLen3 hδ_pos hδ_lt hProps h0 hL
  let p₀ := A[0]'h0
  let p_L := A[A.length - 1]'hL
  let M_in : ℝ × ℝ := (1 / 2 : ℝ) • (E_in + p₀)
  let M_out : ℝ × ℝ := (1 / 2 : ℝ) • (E_out + p_L)
  let K_base := jordanDisk2D A ∪ convexHull ℝ ({E_in, p₀, p_L, E_out} : Set (ℝ × ℝ))
  let C_dom := cmCoreDom A E_in E_out
  let C_tgt := cmCoreTgt A E_in E_out
  have hLen_dom' : C_dom.length = A.length + 2 := hLen_dom
  have hLen_tgt' : C_tgt.length = A.length + 2 := hLen_tgt
  have hLen5 : 5 ≤ C_dom.length := by omega
  have hLen_eq : C_tgt.length = C_dom.length := by omega
  have h0_dom : 0 < C_dom.length := by omega
  have h1_dom : 1 < C_dom.length := by omega
  have hM2_dom : C_dom.length - 2 < C_dom.length := by omega
  have hM1_dom : C_dom.length - 1 < C_dom.length := by omega
  have h0_tgt : 0 < C_tgt.length := by omega
  have hM1_tgt : C_tgt.length - 1 < C_tgt.length := by omega

  have hA_nonneg : ∀ i : Fin A.length, 0 ≤ (A[i.val]'i.isLt).1 := by
    intro i
    by_cases hi0 : i.val = 0
    · have hEq : A[i.val]'i.isLt = p₀ := hGetEq A i.val 0 i.isLt h0 hi0
      rw [hEq, hp₀_x]
    · by_cases hiL : i.val = A.length - 1
      · have hEq : A[i.val]'i.isLt = p_L := hGetEq A i.val (A.length - 1) i.isLt hL hiL
        rw [hEq, hpL_x]
      · have hj : (i.val - 1) + 1 < A.length := by omega
        have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
        rcases hIntA (i.val - 1) hj 1 h1_mem with (⟨_, h10⟩ | ⟨hjL, _⟩) | hq
        · norm_num at h10
        · omega
        · have hEq : (1 - (1 : ℝ)) • (A[i.val - 1]'(Nat.lt_of_succ_lt hj)) +
              (1 : ℝ) • (A[(i.val - 1) + 1]'hj) = A[i.val]'i.isLt := by
            rw [sub_self, zero_smul, zero_add, one_smul]
            exact hGetEq A ((i.val - 1) + 1) i.val hj i.isLt (by omega)
          rw [hEq] at hq
          exact le_of_lt hq.1

  have hCdom_0 : C_dom[0]'h0_dom = E_in := rfl

  have hCdom_succ : ∀ (k : ℕ) (hk : k < (A ++ [E_out]).length) (hk1 : k + 1 < C_dom.length),
      C_dom[k + 1]'hk1 = (A ++ [E_out])[k]'hk := fun _ _ _ => rfl

  have hCdom_1 : C_dom[1]'h1_dom = p₀ := by
    have hk : 0 < (A ++ [E_out]).length := by simp
    rw [hCdom_succ 0 hk h1_dom, List.getElem_append_left h0]

  have hCdom_M2 : C_dom[C_dom.length - 2]'hM2_dom = p_L := by
    have hIdx : C_dom.length - 2 = (A.length - 1) + 1 := by omega
    have hA_lt : (A.length - 1) + 1 < C_dom.length := by omega
    have hk : A.length - 1 < (A ++ [E_out]).length := by simp
    rw [hGetEq C_dom (C_dom.length - 2) ((A.length - 1) + 1) hM2_dom hA_lt hIdx,
        hCdom_succ (A.length - 1) hk hA_lt, List.getElem_append_left hL]

  have hCdom_M1 : C_dom[C_dom.length - 1]'hM1_dom = E_out := by
    have hIdx : C_dom.length - 1 = A.length + 1 := by omega
    have hA_lt : A.length + 1 < C_dom.length := by omega
    have hk : A.length < (A ++ [E_out]).length := by simp
    rw [hGetEq C_dom (C_dom.length - 1) (A.length + 1) hM1_dom hA_lt hIdx,
        hCdom_succ A.length hk hA_lt, List.getElem_append_right le_rfl]
    simp

  have hCdom_mid_nonneg : ∀ m : Fin C_dom.length,
      m.val ≠ 0 → m.val ≠ C_dom.length - 1 → 0 ≤ (C_dom[m.val]'m.isLt).1 := by
    intro m hm0 hm1
    have hm_lt : m.val < C_dom.length := m.isLt
    have hi : m.val - 1 < A.length := by omega
    have hIdx : m.val = (m.val - 1) + 1 := by omega
    have hm_lt' : (m.val - 1) + 1 < C_dom.length := by omega
    have hk : m.val - 1 < (A ++ [E_out]).length := by simp; omega
    have hEq : C_dom[m.val]'m.isLt = A[m.val - 1]'hi := by
      rw [hGetEq C_dom m.val ((m.val - 1) + 1) m.isLt hm_lt' hIdx,
          hCdom_succ (m.val - 1) hk hm_lt', List.getElem_append_left hi]
    rw [hEq]
    exact hA_nonneg ⟨m.val - 1, hi⟩

  have hCtgt_0 : C_tgt[0]'h0_tgt = E_in := rfl

  have hCtgt_M1 : C_tgt[C_tgt.length - 1]'hM1_tgt = E_out := by
    let midList := List.ofFn (fun j : Fin A.length =>
      (1 - (j.val : ℝ) / ((A.length - 1 : ℕ) : ℝ)) •
        ((1 / 2 : ℝ) • (E_in + A.getD 0 (0, 0))) +
      ((j.val : ℝ) / ((A.length - 1 : ℕ) : ℝ)) •
        ((1 / 2 : ℝ) • (E_out + A.getD (A.length - 1) (0, 0))))
    have hCtgt_succ : ∀ (k : ℕ) (hk : k < (midList ++ [E_out]).length)
        (hk1 : k + 1 < C_tgt.length),
        C_tgt[k + 1]'hk1 = (midList ++ [E_out])[k]'hk := fun _ _ _ => rfl
    have hMid_len : midList.length = A.length := List.length_ofFn
    have hIdx : C_tgt.length - 1 = midList.length + 1 := by omega
    have h_lt : midList.length + 1 < C_tgt.length := by omega
    have hk : midList.length < (midList ++ [E_out]).length := by simp
    rw [hGetEq C_tgt (C_tgt.length - 1) (midList.length + 1) hM1_tgt h_lt hIdx,
        hCtgt_succ midList.length hk h_lt, List.getElem_append_right le_rfl]
    simp

  obtain ⟨ε, hε_pos, hSimple_out, hSimple_bdom, hSimple_btgt,
      hPout_wall, hBdry_btgt, hChain_dom_not_out, hCollar_props⟩ :=
    clamped_miter_outer_and_band_simplicity C_dom C_tgt δ r_clear
      hLen5 hLen_eq hδ_pos hr_pos hr_le hSimple_dom hSimple_tgt
      (fun h0' h1' hM2' hM1' h0t' hM1t' => by
        have e0 : C_dom[0]'h0' = E_in := (hGetEq C_dom 0 0 h0' h0_dom rfl).trans hCdom_0
        have e1 : C_dom[1]'h1' = p₀ := (hGetEq C_dom 1 1 h1' h1_dom rfl).trans hCdom_1
        have eM2 : C_dom[C_dom.length - 2]'hM2' = p_L :=
          (hGetEq C_dom _ _ hM2' hM2_dom rfl).trans hCdom_M2
        have eM1 : C_dom[C_dom.length - 1]'hM1' = E_out :=
          (hGetEq C_dom _ _ hM1' hM1_dom rfl).trans hCdom_M1
        have et0 : C_tgt[0]'h0t' = E_in := (hGetEq C_tgt 0 0 h0t' h0_tgt rfl).trans hCtgt_0
        have etM1 : C_tgt[C_tgt.length - 1]'hM1t' = E_out :=
          (hGetEq C_tgt _ _ hM1t' hM1_tgt rfl).trans hCtgt_M1
        dsimp only
        rw [e0, e1, eM2, eM1, et0, etM1]
        refine ⟨hEin_x, hp₀_x, hpL_x, hEout_x, hE_lt, hp_lt, hCdom_mid_nonneg, rfl, rfl, ?_⟩
        intro z hz
        obtain ⟨_, hz_hi, hdet1, hdet2, hz_seg⟩ := hDisk_tgt_props z hz
        exact ⟨hz_hi, hdet1, hdet2, hz_seg⟩)

  let P_out := cmOuterPoly C_dom ε
  have hLen_out : P_out.length = C_dom.length := by
    simp [P_out, cmOuterPoly]
  have h0_out : 0 < P_out.length := by omega
  have hM1_out : P_out.length - 1 < P_out.length := by omega
  obtain ⟨hPout0_x, hPoutL_x, hPout0_lt, hPoutL_gt, hPout_mid⟩ :=
    hPout_wall h0_out hM1_out h0_dom hM1_dom
  rw [hCdom_0] at hPout0_lt
  rw [hCdom_M1] at hPoutL_gt

  obtain ⟨hCCW_wall, hWind_add, hWind_tel⟩ :=
    clamped_wall_ccw_and_collar_winding hWind hMeisters

  have hVert_out : ∀ v ∈ P_out, -2 * δ ≤ v.1 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    by_cases hi0 : i = 0
    · rw [hGetEq P_out i 0 hi h0_out hi0, hPout0_x]
    · by_cases hiL : i = P_out.length - 1
      · rw [hGetEq P_out i (P_out.length - 1) hi hM1_out hiL, hPoutL_x]
      · exact le_of_lt (hPout_mid ⟨i, hi⟩ hi0 hiL)

  have hVert_dom : ∀ v ∈ C_dom, -2 * δ ≤ v.1 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    by_cases hi0 : i = 0
    · rw [hGetEq C_dom i 0 hi h0_dom hi0, hCdom_0, hEin_x]
    · by_cases hiL : i = C_dom.length - 1
      · rw [hGetEq C_dom i (C_dom.length - 1) hi hM1_dom hiL, hCdom_M1, hEout_x]
      · have h0_le := hCdom_mid_nonneg ⟨i, hi⟩ hi0 hiL
        linarith

  have hVert_tgt : ∀ v ∈ C_tgt, -2 * δ ≤ v.1 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hmem_edge : C_tgt[i]'hi ∈ polyEdgeSet2D C_tgt := by
      unfold polyEdgeSet2D
      refine Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ?_⟩
      exact left_mem_segment ℝ _ _
    have hmem_disk : C_tgt[i]'hi ∈ jordanDisk2D C_tgt := Set.subset_union_left hmem_edge
    exact (hDisk_tgt_props _ hmem_disk).1

  have hVert_bdom : ∀ v ∈ P_out ++ C_dom.reverse, -2 * δ ≤ v.1 := by
    intro v hv
    rcases List.mem_append.mp hv with h1 | h2
    · exact hVert_out v h1
    · exact hVert_dom v (List.mem_reverse.mp h2)

  have hVert_btgt : ∀ v ∈ P_out ++ C_tgt.reverse, -2 * δ ≤ v.1 := by
    intro v hv
    rcases List.mem_append.mp hv with h1 | h2
    · exact hVert_out v h1
    · exact hVert_tgt v (List.mem_reverse.mp h2)

  have hw_out : ∀ x : ℝ × ℝ, wRay P_out x = 0 ∨ wRay P_out x = 1 := by
    refine hCCW_wall P_out (-2 * δ) ⟨P_out.length - 1, hM1_out⟩ hSimple_out hVert_out
      hPoutL_x ?_ ?_
    · have hmod : (P_out.length - 1 + 1) % P_out.length = 0 := by
        rw [show P_out.length - 1 + 1 = P_out.length by omega, Nat.mod_self]
      rw [hGetEq P_out _ 0 _ h0_out hmod]
      exact hPout0_x
    · have hmod : (P_out.length - 1 + 1) % P_out.length = 0 := by
        rw [show P_out.length - 1 + 1 = P_out.length by omega, Nat.mod_self]
      rw [hGetEq P_out _ 0 _ h0_out hmod]
      linarith

  have hw_dom : ∀ x : ℝ × ℝ, wRay C_dom x = 0 ∨ wRay C_dom x = 1 := by
    refine hCCW_wall C_dom (-2 * δ) ⟨C_dom.length - 1, hM1_dom⟩ hSimple_dom hVert_dom
      (by rw [hCdom_M1]; exact hEout_x) ?_ ?_
    · have hmod : (C_dom.length - 1 + 1) % C_dom.length = 0 := by
        rw [show C_dom.length - 1 + 1 = C_dom.length by omega, Nat.mod_self]
      rw [hGetEq C_dom _ 0 _ h0_dom hmod, hCdom_0]
      exact hEin_x
    · have hmod : (C_dom.length - 1 + 1) % C_dom.length = 0 := by
        rw [show C_dom.length - 1 + 1 = C_dom.length by omega, Nat.mod_self]
      rw [hGetEq C_dom _ 0 _ h0_dom hmod, hCdom_0, hCdom_M1]
      exact hE_lt

  have hw_tgt : ∀ x : ℝ × ℝ, wRay C_tgt x = 0 ∨ wRay C_tgt x = 1 := by
    refine hCCW_wall C_tgt (-2 * δ) ⟨C_tgt.length - 1, hM1_tgt⟩ hSimple_tgt hVert_tgt
      (by rw [hCtgt_M1]; exact hEout_x) ?_ ?_
    · have hmod : (C_tgt.length - 1 + 1) % C_tgt.length = 0 := by
        rw [show C_tgt.length - 1 + 1 = C_tgt.length by omega, Nat.mod_self]
      rw [hGetEq C_tgt _ 0 _ h0_tgt hmod, hCtgt_0]
      exact hEin_x
    · have hmod : (C_tgt.length - 1 + 1) % C_tgt.length = 0 := by
        rw [show C_tgt.length - 1 + 1 = C_tgt.length by omega, Nat.mod_self]
      rw [hGetEq C_tgt _ 0 _ h0_tgt hmod, hCtgt_0, hCtgt_M1]
      exact hE_lt

  have hw_bdom : ∀ x : ℝ × ℝ, wRay (P_out ++ C_dom.reverse) x = 0 ∨
      wRay (P_out ++ C_dom.reverse) x = 1 := by
    have hIdx_lt : P_out.length - 1 < (P_out ++ C_dom.reverse).length := by
      simp only [List.length_append, List.length_reverse]; omega
    have hNxt_mod : (P_out.length - 1 + 1) % (P_out ++ C_dom.reverse).length = P_out.length := by
      have h1 : P_out.length - 1 + 1 = P_out.length := by omega
      have h2 : P_out.length < (P_out ++ C_dom.reverse).length := by
        simp only [List.length_append, List.length_reverse]; omega
      rw [h1, Nat.mod_eq_of_lt h2]
    have ha_eq : (P_out ++ C_dom.reverse)[P_out.length - 1]'hIdx_lt = P_out[P_out.length - 1]'hM1_out :=
      List.getElem_append_left hM1_out
    have hb_eq : (P_out ++ C_dom.reverse)[(P_out.length - 1 + 1) % (P_out ++ C_dom.reverse).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hIdx_lt)) =
        E_out := by
      have hP_lt : P_out.length < (P_out ++ C_dom.reverse).length := by
        simp only [List.length_append, List.length_reverse]; omega
      rw [hGetEq (P_out ++ C_dom.reverse) _ P_out.length _ hP_lt hNxt_mod,
          List.getElem_append_right le_rfl, List.getElem_reverse]
      exact (hGetEq C_dom _ _ _ hM1_dom (by omega)).trans hCdom_M1
    refine hCCW_wall (P_out ++ C_dom.reverse) (-2 * δ) ⟨P_out.length - 1, hIdx_lt⟩
      hSimple_bdom hVert_bdom ?_ ?_ ?_
    · dsimp only; rw [ha_eq]; exact hPoutL_x
    · dsimp only; rw [hb_eq]; exact hEout_x
    · dsimp only; rw [ha_eq, hb_eq]; exact hPoutL_gt

  have hw_btgt : ∀ x : ℝ × ℝ, wRay (P_out ++ C_tgt.reverse) x = 0 ∨
      wRay (P_out ++ C_tgt.reverse) x = 1 := by
    have hIdx_lt : P_out.length - 1 < (P_out ++ C_tgt.reverse).length := by
      simp only [List.length_append, List.length_reverse]; omega
    have hNxt_mod : (P_out.length - 1 + 1) % (P_out ++ C_tgt.reverse).length = P_out.length := by
      have h1 : P_out.length - 1 + 1 = P_out.length := by omega
      have h2 : P_out.length < (P_out ++ C_tgt.reverse).length := by
        simp only [List.length_append, List.length_reverse]; omega
      rw [h1, Nat.mod_eq_of_lt h2]
    have ha_eq : (P_out ++ C_tgt.reverse)[P_out.length - 1]'hIdx_lt = P_out[P_out.length - 1]'hM1_out :=
      List.getElem_append_left hM1_out
    have hb_eq : (P_out ++ C_tgt.reverse)[(P_out.length - 1 + 1) % (P_out ++ C_tgt.reverse).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hIdx_lt)) =
        E_out := by
      have hP_lt : P_out.length < (P_out ++ C_tgt.reverse).length := by
        simp only [List.length_append, List.length_reverse]; omega
      rw [hGetEq (P_out ++ C_tgt.reverse) _ P_out.length _ hP_lt hNxt_mod,
          List.getElem_append_right le_rfl, List.getElem_reverse]
      exact (hGetEq C_tgt _ _ _ hM1_tgt (by omega)).trans hCtgt_M1
    refine hCCW_wall (P_out ++ C_tgt.reverse) (-2 * δ) ⟨P_out.length - 1, hIdx_lt⟩
      hSimple_btgt hVert_btgt ?_ ?_ ?_
    · dsimp only; rw [ha_eq]; exact hPoutL_x
    · dsimp only; rw [hb_eq]; exact hEout_x
    · dsimp only; rw [ha_eq, hb_eq]; exact hPoutL_gt

  have hAdd_dom : ∀ x : ℝ × ℝ, wRay (P_out ++ C_dom.reverse) x + wRay C_dom x = wRay P_out x := by
    refine hWind_add P_out C_dom (-2 * δ) (by omega) hLen_out (fun h0p hLp h0c hLc => ?_)
    have ep0 : P_out[0]'h0p = P_out[0]'h0_out := hGetEq P_out 0 0 h0p h0_out rfl
    have epL : P_out[P_out.length - 1]'hLp = P_out[P_out.length - 1]'hM1_out :=
      hGetEq P_out _ _ hLp hM1_out rfl
    have ec0 : C_dom[0]'h0c = E_in := (hGetEq C_dom 0 0 h0c h0_dom rfl).trans hCdom_0
    have ecL : C_dom[C_dom.length - 1]'hLc = E_out :=
      (hGetEq C_dom _ _ hLc hM1_dom rfl).trans hCdom_M1
    rw [ep0, epL, ec0, ecL]
    exact ⟨hPout0_x, hEin_x, hEout_x, hPoutL_x,
      le_of_lt hPout0_lt, le_of_lt hE_lt, le_of_lt hPoutL_gt⟩

  have hAdd_tgt : ∀ x : ℝ × ℝ, wRay (P_out ++ C_tgt.reverse) x + wRay C_tgt x = wRay P_out x := by
    refine hWind_add P_out C_tgt (-2 * δ) (by omega) (by omega) (fun h0p hLp h0t hLt => ?_)
    have ep0 : P_out[0]'h0p = P_out[0]'h0_out := hGetEq P_out 0 0 h0p h0_out rfl
    have epL : P_out[P_out.length - 1]'hLp = P_out[P_out.length - 1]'hM1_out :=
      hGetEq P_out _ _ hLp hM1_out rfl
    have et0 : C_tgt[0]'h0t = E_in := (hGetEq C_tgt 0 0 h0t h0_tgt rfl).trans hCtgt_0
    have etL : C_tgt[C_tgt.length - 1]'hLt = E_out :=
      (hGetEq C_tgt _ _ hLt hM1_tgt rfl).trans hCtgt_M1
    rw [ep0, epL, et0, etL]
    exact ⟨hPout0_x, hEin_x, hEout_x, hPoutL_x,
      le_of_lt hPout0_lt, le_of_lt hE_lt, le_of_lt hPoutL_gt⟩

  obtain ⟨domTris, ψ_loc, ψ_loc_inv, hLocPA, hComp_supp, hCover_supp, hChain_res⟩ :=
    collar_core_jordan_split_and_pa_paste hWind hMeisters hPair P_out C_dom C_tgt (-2 * δ)
      (by omega) hLen_out hLen_eq
      hSimple_out hSimple_dom hSimple_tgt hSimple_bdom hSimple_btgt
      hw_out hw_dom hw_tgt hw_bdom hw_btgt
      hAdd_dom hAdd_tgt
      (fun m => ⟨(hCollar_props m).1, (hCollar_props m).2.1⟩)
      (hWind_tel P_out C_dom (by omega) hLen_out)
      (fun h0p hLp h0c hLc h0t hLt => by
        have ep0 : P_out[0]'h0p = P_out[0]'h0_out := hGetEq P_out 0 0 h0p h0_out rfl
        have epL : P_out[P_out.length - 1]'hLp = P_out[P_out.length - 1]'hM1_out :=
          hGetEq P_out _ _ hLp hM1_out rfl
        have ec0 : C_dom[0]'h0c = E_in := (hGetEq C_dom 0 0 h0c h0_dom rfl).trans hCdom_0
        have ecL : C_dom[C_dom.length - 1]'hLc = E_out :=
          (hGetEq C_dom _ _ hLc hM1_dom rfl).trans hCdom_M1
        have et0 : C_tgt[0]'h0t = E_in := (hGetEq C_tgt 0 0 h0t h0_tgt rfl).trans hCtgt_0
        have etL : C_tgt[C_tgt.length - 1]'hLt = E_out :=
          (hGetEq C_tgt _ _ hLt hM1_tgt rfl).trans hCtgt_M1
        dsimp only
        rw [ep0, epL, ec0, ecL, et0, etL]
        refine ⟨rfl, rfl, hEin_x, hEout_x, hE_lt, hPout0_x, hPoutL_x,
          hPout0_lt, hPoutL_gt, hPout_mid, ?_, hWall_tgt, ?_, hBdry_btgt⟩
        · intro p hp
          rcases hWall_dom p hp with rfl | rfl | hp_gt
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · rcases hChain_dom_not_out h0_dom hM1_dom p hp with hEq0 | hEqL | hp_nout
            · rw [hCdom_0] at hEq0; exact Or.inl hEq0
            · rw [hCdom_M1] at hEqL; exact Or.inr (Or.inl hEqL)
            · exact Or.inr (Or.inr ⟨hp_gt, hp_nout⟩)
        · rw [hDisk_dom]
          exact hDisk_tgt_sub)

  have hConv_wall : Convex ℝ {q : ℝ × ℝ | -2 * δ ≤ q.1} := by
    intro x hx y hy a b ha hb hab
    change -2 * δ ≤ a * x.1 + b * y.1
    change -2 * δ ≤ x.1 at hx
    change -2 * δ ≤ y.1 at hy
    calc -2 * δ = (a + b) * (-2 * δ) := by rw [hab, one_mul]
      _ = a * (-2 * δ) + b * (-2 * δ) := by ring
      _ ≤ a * x.1 + b * y.1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

  have hKbase_wall : ∀ p ∈ K_base, -2 * δ ≤ p.1 := by
    obtain ⟨ε_A, tris_A, hTriA, _⟩ := hMeisters A hSimpleA
    have hVertA_wall : ∀ v ∈ A, -2 * δ ≤ v.1 := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      have h0_le := hA_nonneg ⟨i, hi⟩
      linarith
    rintro p (hpA | hpTrap)
    · have hpD : p ∈ ⋃ t ∈ tris_A, triHull2D t := by
        rcases hpA with hpEdge | ⟨hpNEdge, hpRay⟩
        · exact hTriA.2.2.2.1 hpEdge
        · rcases (hTriA.2.2.2.2.1 p hpNEdge).2 with h0_ray | hε_ray
          · exact False.elim (hpRay h0_ray)
          · exact (hTriA.2.2.2.2.1 p hpNEdge).1.mpr hε_ray
      obtain ⟨t, ht_mem, hpt⟩ := Set.mem_iUnion₂.mp hpD
      obtain ⟨ht1, ht2, ht3, _⟩ := hTriA.2.1 t ht_mem
      have hSub_t : triHull2D t ⊆ {q : ℝ × ℝ | -2 * δ ≤ q.1} := by
        refine convexHull_min ?_ hConv_wall
        rintro q (rfl | rfl | rfl)
        · exact hVertA_wall t.1 ht1
        · exact hVertA_wall t.2.1 ht2
        · exact hVertA_wall t.2.2 ht3
      exact hSub_t hpt
    · have hSub_trap : convexHull ℝ ({E_in, p₀, p_L, E_out} : Set (ℝ × ℝ)) ⊆
          {q : ℝ × ℝ | -2 * δ ≤ q.1} := by
        refine convexHull_min ?_ hConv_wall
        rintro q (hq | hq | hq | hq) <;> rw [hq]
        · change -2 * δ ≤ E_in.1; linarith
        · change -2 * δ ≤ p₀.1; linarith
        · change -2 * δ ≤ p_L.1; linarith
        · change -2 * δ ≤ E_out.1; linarith
      exact hSub_trap hpTrap

  obtain ⟨hSupp_W, hSupp_x, hSupp_Z2⟩ := hClear (jordanDisk2D P_out) hComp_supp (fun p hp => by
    rcases hCover_supp p hp with hp_dom | ⟨m, hp_tri⟩
    · rw [hDisk_dom] at hp_dom
      exact ⟨hKbase_wall p hp_dom, Or.inl hp_dom⟩
    · obtain ⟨hp_x, q, hq_seg, hdist⟩ := (hCollar_props m).2.2 p hp_tri
      exact ⟨hp_x, Or.inr ⟨q, Set.mem_iUnion.mpr ⟨m, hq_seg⟩, hdist⟩⟩)

  refine ⟨P_out, domTris, ψ_loc, ψ_loc_inv,
    hLocPA, hComp_supp, hSupp_W, hSupp_x, hSupp_Z2, ?_⟩
  intro h0' hL'
  obtain ⟨hEin_in, hEout_in, hChain_sub, hψ_Ein, hψ_Eout, hψ_img⟩ :=
    hChain_res h0_dom hM1_dom
  dsimp only at hEin_in hEout_in hChain_sub hψ_Ein hψ_Eout hψ_img ⊢
  rw [hCdom_0] at hEin_in hψ_Ein
  rw [hCdom_M1] at hEout_in hψ_Eout
  have hp0_eq : A[0]'h0' = p₀ := rfl
  have hpL_eq : A[A.length - 1]'hL' = p_L := rfl
  rw [hp0_eq, hpL_eq]
  rw [hChain_dom] at hChain_sub hψ_img
  rw [hChain_tgt] at hψ_img
  exact ⟨hEin_in, hEout_in, hChain_sub, hψ_Ein, hψ_Eout, hψ_img⟩


theorem z2_periodic_polygon_disk_pa_lift_and_cone : WindingEngineSpec → MeistersParabolaProp →
    ∀ (P_out : List (ℝ × ℝ))
      (domTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (ψ_loc ψ_loc_inv : ℝ × ℝ → ℝ × ℝ),
      wt2IsLocalDiskPAHomeo P_out domTris ψ_loc ψ_loc_inv →
      (∀ k n : ℤ, (k ≠ 0 ∨ n ≠ 0) →
        Disjoint (jordanInt2D P_out)
          ((fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (n : ℝ))) '' jordanInt2D P_out)) →
      ∃ Ψ Ψ_inv : ℝ × ℝ → ℝ × ℝ,
        wt2IsZ2PAHomeo Ψ Ψ_inv ∧
        (∀ p ∈ jordanDisk2D P_out, Ψ p = ψ_loc p) ∧
        (∀ p : ℝ × ℝ,
          (∀ k n : ℤ, (p.1 - (k : ℝ), p.2 - (n : ℝ)) ∉ jordanInt2D P_out) → Ψ p = p) :=
by
  intro hWind hMeisters P_out domTris ψ_loc ψ_loc_inv hLoc hDisj
  classical
  rcases hLoc with ⟨hSimple, hwRay01, hDomDet, hDomUnion, hCont_loc, hCont_inv,
    hMaps_loc, hMaps_inv, hLeft_loc, hRight_loc, hBdry_loc, hBary_loc⟩
  let M : ℕ := P_out.length
  have hM3 : 3 ≤ M := hSimple.1
  let C : List (ℝ × ℝ) := parabolaPoly M
  let convC : Set (ℝ × ℝ) := convexHull ℝ {p : ℝ × ℝ | p ∈ C}
  let U : Set (ℝ × ℝ) := jordanInt2D P_out
  let K : Set (ℝ × ℝ) := jordanDisk2D P_out

  
  
  
  have hU_sub_K : U ⊆ K := Set.subset_union_right
  have hEdge_sub_K : polyEdgeSet2D P_out ⊆ K := Set.subset_union_left
  have hK_diff_U : K \ U = polyEdgeSet2D P_out := by
    ext p
    simp only [K, U, jordanDisk2D, jordanInt2D, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq]
    tauto

  have hComp_seg : ∀ a b : ℝ × ℝ, IsCompact (segment ℝ a b) := by
    intro a b
    rw [segment_eq_image]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))

  have hClosed_edge : IsClosed (polyEdgeSet2D P_out) := by
    unfold polyEdgeSet2D
    exact isClosed_iUnion_of_finite (fun _ => (hComp_seg _ _).isClosed)

  have hOpen_U : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro p hp
    have hp_compl : p ∈ (polyEdgeSet2D P_out)ᶜ := hp.1
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hClosed_edge.isOpen_compl p hp_compl
    refine ⟨r, hr, ?_⟩
    intro q hq
    have hq_not_edge : q ∉ polyEdgeSet2D P_out := hball hq
    have hDisj_ball : Disjoint (Metric.ball p r) (polyEdgeSet2D P_out) :=
      Set.disjoint_left.mpr (fun _ hz he => hball hz he)
    have hw_eq : wRay P_out q = wRay P_out p :=
      hWind.2.2.1 P_out hSimple.1 (Metric.ball p r) (convex_ball p r).isPreconnected hDisj_ball
        q hq p (Metric.mem_ball_self hr)
    exact ⟨hq_not_edge, by rw [hw_eq]; exact hp.2⟩

  have hComp_tri : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsCompact (triHull2D t) := by
    intro t
    let Δ₂ : Set (ℝ × ℝ) := {st : ℝ × ℝ | 0 ≤ st.1 ∧ 0 ≤ st.2 ∧ st.1 + st.2 ≤ 1}
    have hCl_Δ₂ : IsClosed Δ₂ := by
      have h1 : IsClosed {st : ℝ × ℝ | (0 : ℝ) ≤ st.1} :=
        isClosed_le continuous_const continuous_fst
      have h2 : IsClosed {st : ℝ × ℝ | (0 : ℝ) ≤ st.2} :=
        isClosed_le continuous_const continuous_snd
      have h3 : IsClosed {st : ℝ × ℝ | (fun p : ℝ × ℝ => p.1 + p.2) st ≤ (1 : ℝ)} :=
        isClosed_le (continuous_fst.add continuous_snd) continuous_const
      have hEq : Δ₂ = {st : ℝ × ℝ | (0 : ℝ) ≤ st.1} ∩
          ({st : ℝ × ℝ | (0 : ℝ) ≤ st.2} ∩
           {st : ℝ × ℝ | (fun p : ℝ × ℝ => p.1 + p.2) st ≤ (1 : ℝ)}) := by
        ext st; rfl
      rw [hEq]
      exact h1.inter (h2.inter h3)
    have hComp_Δ₂ : IsCompact Δ₂ :=
      ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).prod
        (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))).of_isClosed_subset hCl_Δ₂
        (fun st hst => ⟨⟨hst.1, by linarith [hst.2.1, hst.2.2]⟩,
                        ⟨hst.2.1, by linarith [hst.1, hst.2.2]⟩⟩)
    let g_tri : ℝ × ℝ → ℝ × ℝ := fun st =>
      (1 - st.1 - st.2) • t.1 + st.1 • t.2.1 + st.2 • t.2.2
    have hCont_gtri : Continuous g_tri :=
      ((((continuous_const.sub continuous_fst).sub continuous_snd).smul continuous_const).add
        (continuous_fst.smul continuous_const)).add
        (continuous_snd.smul continuous_const)
    have hEq_tri : triHull2D t = g_tri '' Δ₂ := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ ?_
        · rintro p (rfl | rfl | rfl)
          · exact ⟨(0, 0), ⟨le_rfl, le_rfl, by norm_num⟩, by dsimp [g_tri]; ext <;> simp⟩
          · exact ⟨(1, 0), ⟨zero_le_one, le_rfl, by norm_num⟩, by dsimp [g_tri]; ext <;> simp⟩
          · exact ⟨(0, 1), ⟨le_rfl, zero_le_one, by norm_num⟩, by dsimp [g_tri]; ext <;> simp⟩
        · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
          refine ⟨a • u + b • v,
            ⟨add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1),
             add_nonneg (mul_nonneg ha hu.2.1) (mul_nonneg hb hv.2.1), ?_⟩, ?_⟩
          · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            calc (a * u.1 + b * v.1) + (a * u.2 + b * v.2)
                = a * (u.1 + u.2) + b * (v.1 + v.2) := by ring
              _ ≤ a * 1 + b * 1 :=
                  add_le_add (mul_le_mul_of_nonneg_left hu.2.2 ha)
                    (mul_le_mul_of_nonneg_left hv.2.2 hb)
              _ = 1 := by linarith
          · dsimp only [g_tri]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul]
            · calc (1 - (a * u.1 + b * v.1) - (a * u.2 + b * v.2)) * t.1.1 +
                    (a * u.1 + b * v.1) * t.2.1.1 + (a * u.2 + b * v.2) * t.2.2.1
                  = ((a + b) - (a * u.1 + b * v.1) - (a * u.2 + b * v.2)) * t.1.1 +
                    (a * u.1 + b * v.1) * t.2.1.1 + (a * u.2 + b * v.2) * t.2.2.1 := by rw [hab]
                _ = a * ((1 - u.1 - u.2) * t.1.1 + u.1 * t.2.1.1 + u.2 * t.2.2.1) +
                    b * ((1 - v.1 - v.2) * t.1.1 + v.1 * t.2.1.1 + v.2 * t.2.2.1) := by ring
            · calc (1 - (a * u.1 + b * v.1) - (a * u.2 + b * v.2)) * t.1.2 +
                    (a * u.1 + b * v.1) * t.2.1.2 + (a * u.2 + b * v.2) * t.2.2.2
                  = ((a + b) - (a * u.1 + b * v.1) - (a * u.2 + b * v.2)) * t.1.2 +
                    (a * u.1 + b * v.1) * t.2.1.2 + (a * u.2 + b * v.2) * t.2.2.2 := by rw [hab]
                _ = a * ((1 - u.1 - u.2) * t.1.2 + u.1 * t.2.1.2 + u.2 * t.2.2.2) +
                    b * ((1 - v.1 - v.2) * t.1.2 + v.1 * t.2.1.2 + v.2 * t.2.2.2) := by ring
      · rintro _ ⟨st, ⟨hs0, ht0, hst1⟩, rfl⟩
        have hv0 : t.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
        have hv1 : t.2.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
        have hv2 : t.2.2 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
        by_cases hsum0 : st.1 + st.2 = 0
        · have hs_z : st.1 = 0 := by linarith
          have ht_z : st.2 = 0 := by linarith
          have hg0 : g_tri st = t.1 := by dsimp [g_tri]; rw [hs_z, ht_z]; ext <;> simp
          rw [hg0]
          exact hv0
        · have hsum_pos : 0 < st.1 + st.2 := lt_of_le_of_ne (by linarith) (Ne.symm hsum0)
          have hsum_ne : st.1 + st.2 ≠ 0 := ne_of_gt hsum_pos
          let s := st.1 + st.2
          have h12 : (st.1 / s) • t.2.1 + (st.2 / s) • t.2.2 ∈ triHull2D t :=
            (convex_convexHull ℝ _) hv1 hv2
              (div_nonneg hs0 (le_of_lt hsum_pos)) (div_nonneg ht0 (le_of_lt hsum_pos))
              (by dsimp [s]; field_simp)
          have hcomb : (1 - s) • t.1 + s • ((st.1 / s) • t.2.1 + (st.2 / s) • t.2.2) ∈
              triHull2D t :=
            (convex_convexHull ℝ _) hv0 h12 (by dsimp [s]; linarith) (le_of_lt hsum_pos) (by ring)
          have hcomb_eq : (1 - s) • t.1 + s • ((st.1 / s) • t.2.1 + (st.2 / s) • t.2.2) =
              g_tri st := by
            dsimp [g_tri, s]
            ext <;> simp <;> field_simp <;> ring
          rwa [← hcomb_eq]
    rw [hEq_tri]
    exact hComp_Δ₂.image hCont_gtri

  have hComp_listUnion : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      IsCompact (⋃ d ∈ L, triHull2D d) := by
    intro L
    induction L with
    | nil =>
      have hEq : (⋃ d ∈ ([] : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))), triHull2D d) = ∅ := by simp
      rw [hEq]
      exact isCompact_empty
    | cons d ds ih =>
      have hEq : (⋃ x ∈ d :: ds, triHull2D x) = triHull2D d ∪ ⋃ x ∈ ds, triHull2D x := by
        ext p
        simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union]
        constructor
        · rintro ⟨x, rfl | hx, hp⟩
          · exact Or.inl hp
          · exact Or.inr ⟨x, hx, hp⟩
        · rintro (hp | ⟨x, hx, hp⟩)
          · exact ⟨d, Or.inl rfl, hp⟩
          · exact ⟨x, Or.inr hx, hp⟩
      rw [hEq]
      exact (hComp_tri d).union ih

  have hDomUnion_K : (⋃ d ∈ domTris, triHull2D d) = K := hDomUnion
  have hComp_K : IsCompact K := by
    rw [← hDomUnion_K]
    exact hComp_listUnion domTris
  have hKne : K.Nonempty := by
    have h0M : 0 < P_out.length := by omega
    refine ⟨P_out[0]'h0M, hEdge_sub_K ?_⟩
    exact Set.mem_iUnion.mpr ⟨⟨0, h0M⟩, left_mem_segment ℝ _ _⟩

  obtain ⟨ε_out, tris_out, hTriData, hParabImp⟩ := hMeisters P_out hSimple
  have hε1 : ε_out = 1 := by
    obtain ⟨δ₀, hδ₀, hJump⟩ := hWind.2.2.2.1 P_out hSimple ⟨0, by omega⟩
    obtain ⟨hx_pos_out, hx_neg_out, hw_diff⟩ := hJump (δ₀ / 2) (by linarith) (by linarith)
    have hw_pos := hwRay01 _ hx_pos_out
    have hw_neg := hwRay01 _ hx_neg_out
    have hTri_pos := (hTriData.2.2.2.2.1 _ hx_pos_out).2
    omega

  have hDout_eq_K : (⋃ t ∈ tris_out, triHull2D t) = K := by
    ext x
    by_cases hx : x ∈ polyEdgeSet2D P_out
    · exact ⟨fun _ => hEdge_sub_K hx, fun _ => hTriData.2.2.2.1 hx⟩
    · have hiff1 := (hTriData.2.2.2.2.1 x hx).1
      rw [hε1] at hiff1
      have hw01 := hwRay01 x hx
      simp only [K, jordanDisk2D, jordanInt2D, Set.mem_union, Set.mem_ofPred_eq, hx,
        false_or, not_false_eq_true, true_and]
      rw [hiff1]
      omega

  obtain ⟨uTris_out, Φ_par, hParab⟩ := hParabImp hε1
  have hLen_uTris : uTris_out.length = tris_out.length := hParab.1
  have hUnion_uTris : (⋃ u ∈ uTris_out, triHull2D u) = convC := hParab.2.1
  have hComp_convC : IsCompact convC := by
    rw [← hUnion_uTris]
    exact hComp_listUnion uTris_out
  have hBij_par : Set.BijOn Φ_par convC K := by
    have hb := hParab.2.2.2.2.1
    rwa [hDout_eq_K] at hb
  have hEdge_par : Φ_par '' polyEdgeSet2D C = polyEdgeSet2D P_out := hParab.2.2.2.2.2.1

  have hCont_Φpar_each : ∀ u ∈ uTris_out, ContinuousOn Φ_par (triHull2D u) := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    have hi_t : i < tris_out.length := hLen_uTris ▸ hi
    obtain ⟨_, m00, m01, m10, m11, b0, b1, _, hAff⟩ := hParab.2.2.2.2.2.2.1 ⟨i, hi_t⟩ hi
    have hContAff : Continuous (fun p : ℝ × ℝ =>
        (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)) :=
      (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add
        continuous_const).prodMk
      (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add
        continuous_const)
    exact hContAff.continuousOn.congr (fun p hp => hAff p hp)

  have hCont_Φpar : ContinuousOn Φ_par convC := by
    have hInd : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        (∀ u ∈ L, ContinuousOn Φ_par (triHull2D u)) →
        ContinuousOn Φ_par (⋃ u ∈ L, triHull2D u) := by
      intro L
      induction L with
      | nil =>
        intro _
        have hEq : (⋃ u ∈ ([] : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))), triHull2D u) = ∅ := by simp
        rw [hEq]
        exact continuousOn_empty Φ_par
      | cons d ds ih =>
        intro hAll
        have hEq : (⋃ x ∈ d :: ds, triHull2D x) = triHull2D d ∪ ⋃ x ∈ ds, triHull2D x := by
          ext p
          simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union]
          constructor
          · rintro ⟨x, rfl | hx, hp⟩
            · exact Or.inl hp
            · exact Or.inr ⟨x, hx, hp⟩
          · rintro (hp | ⟨x, hx, hp⟩)
            · exact ⟨d, Or.inl rfl, hp⟩
            · exact ⟨x, Or.inr hx, hp⟩
        rw [hEq]
        exact (hAll d (List.mem_cons_self ..)).union_of_isClosed
          (ih (fun u hu => hAll u (List.mem_cons_of_mem d hu)))
          (hComp_tri d).isClosed (hComp_listUnion ds).isClosed
    rw [← hUnion_uTris]
    exact hInd uTris_out hCont_Φpar_each

  let e_par : convC ≃ K := hBij_par.equiv
  have hCont_epar : Continuous e_par := by
    have hRestr : Continuous (convC.domRestrict Φ_par) :=
      continuousOn_iff_continuous_domRestrict.mp hCont_Φpar
    exact hRestr.codRestrict (fun x => hBij_par.mapsTo x.2)
  have : CompactSpace convC := isCompact_iff_compactSpace.mp hComp_convC
  have hCont_epar_symm : Continuous e_par.symm :=
    hCont_epar.continuous_symm_of_equiv_compact_to_t2

  let Φ_par_inv : ℝ × ℝ → ℝ × ℝ :=
    fun p => if hp : p ∈ K then (e_par.symm ⟨p, hp⟩).1 else (0, 0)
  have hCont_Φpar_inv : ContinuousOn Φ_par_inv K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : K.domRestrict Φ_par_inv = fun x : K => (e_par.symm x).1 := by
      funext x
      change Φ_par_inv x.1 = (e_par.symm x).1
      dsimp only [Φ_par_inv]
      simp only [x.2, ↓reduceDIte]
    rw [hEq]
    exact continuous_subtype_val.comp hCont_epar_symm
  have hMaps_Φpar : Set.MapsTo Φ_par convC K := hBij_par.mapsTo
  have hMaps_Φpar_inv : Set.MapsTo Φ_par_inv K convC := by
    intro p hp
    dsimp only [Φ_par_inv]
    rw [dif_pos hp]
    exact (e_par.symm ⟨p, hp⟩).2
  have hLeft_par : ∀ u ∈ convC, Φ_par_inv (Φ_par u) = u := by
    intro u hu
    have hΦu : Φ_par u ∈ K := hMaps_Φpar hu
    dsimp only [Φ_par_inv]
    rw [dif_pos hΦu]
    have hSub : (⟨Φ_par u, hΦu⟩ : K) = e_par ⟨u, hu⟩ := Subtype.ext rfl
    rw [hSub, e_par.symm_apply_apply]
  have hRight_par : ∀ p ∈ K, Φ_par (Φ_par_inv p) = p := by
    intro p hp
    dsimp only [Φ_par_inv]
    rw [dif_pos hp]
    change (e_par (e_par.symm ⟨p, hp⟩)).1 = p
    rw [e_par.apply_symm_apply]

  have hLenC : C.length = M := by simp [C, parabolaPoly]
  let c_pt : ℕ → ℝ × ℝ := fun k => ((k : ℝ), (k : ℝ) ^ 2)
  have hGetC : ∀ (k : ℕ) (hk : k < C.length), C[k]'hk = c_pt k := by
    intro k hk
    simp [C, parabolaPoly, c_pt]
  have hc_mem_convC : ∀ k < M, c_pt k ∈ convC := by
    intro k hk
    exact subset_convexHull ℝ {p : ℝ × ℝ | p ∈ C}
      (List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩)
  have hEdgeC_sub_convC : polyEdgeSet2D C ⊆ convC := by
    intro u hu
    rcases Set.mem_iUnion.mp hu with ⟨i, hi_seg⟩
    have hi_lt : i.val < M := hLenC ▸ i.isLt
    have hj_lt : (i.val + 1) % C.length < M := hLenC ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
    have h0 : C[i.val]'i.isLt ∈ convC := by
      rw [hGetC i.val i.isLt]
      exact hc_mem_convC i.val hi_lt
    have h1 : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) ∈ convC := by
      rw [hGetC]
      exact hc_mem_convC _ hj_lt
    exact (convex_convexHull ℝ _).segment_subset h0 h1 hi_seg

  have hPar_inv_edge : ∀ p ∈ polyEdgeSet2D P_out, Φ_par_inv p ∈ polyEdgeSet2D C := by
    intro p hp
    rw [← hEdge_par] at hp
    rcases hp with ⟨u, hu, rfl⟩
    rw [hLeft_par u (hEdgeC_sub_convC hu)]
    exact hu
  have hPar_int_to_U : ∀ w ∈ convC \ polyEdgeSet2D C, Φ_par w ∈ U := by
    rintro w ⟨hw_conv, hw_not_edge⟩
    have hΦw_K : Φ_par w ∈ K := hMaps_Φpar hw_conv
    have hΦw_not_edge : Φ_par w ∉ polyEdgeSet2D P_out := by
      intro hmem
      have hw_edge := hPar_inv_edge (Φ_par w) hmem
      rw [hLeft_par w hw_conv] at hw_edge
      exact hw_not_edge hw_edge
    rcases hΦw_K with h_ed | h_in
    · exact (hΦw_not_edge h_ed).elim
    · exact h_in

  
  
  
  let m : ℕ := M - 1
  have hm2 : 2 ≤ m := by omega
  have hm_succ : m + 1 = M := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith

  let b₀ : ℝ × ℝ := (1, 5 / 3)
  have hb₀_convC : b₀ ∈ convC := by
    have hc0 : c_pt 0 ∈ convC := hc_mem_convC 0 (by omega)
    have hc1 : c_pt 1 ∈ convC := hc_mem_convC 1 (by omega)
    have hc2 : c_pt 2 ∈ convC := hc_mem_convC 2 (by omega)
    have hm01 : (1 / 2 : ℝ) • c_pt 0 + (1 / 2 : ℝ) • c_pt 1 ∈ convC :=
      (convex_convexHull ℝ _) hc0 hc1 (by norm_num) (by norm_num) (by norm_num)
    have hb : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • c_pt 0 + (1 / 2 : ℝ) • c_pt 1) +
        (1 / 3 : ℝ) • c_pt 2 ∈ convC :=
      (convex_convexHull ℝ _) hm01 hc2 (by norm_num) (by norm_num) (by norm_num)
    convert hb using 1
    ext <;> simp [b₀, c_pt] <;> norm_num

  let ℓ : Fin M → (ℝ × ℝ) → ℝ := fun i p =>
    if i.val < m then
      p.2 - (2 * (i.val : ℝ) + 1) * p.1 + (i.val : ℝ) * ((i.val : ℝ) + 1)
    else
      (m : ℝ) * p.1 - p.2

  have hCont_ℓ : ∀ i : Fin M, Continuous (ℓ i) := by
    intro i
    dsimp only [ℓ]
    split_ifs
    · exact (continuous_snd.sub (continuous_const.mul continuous_fst)).add continuous_const
    · exact (continuous_const.mul continuous_fst).sub continuous_snd

  have hAff_ℓ : ∀ (i : Fin M) (p q : ℝ × ℝ) (α β : ℝ), α + β = 1 →
      ℓ i (α • p + β • q) = α * ℓ i p + β * ℓ i q := by
    intro i p q α β hαβ
    dsimp only [ℓ]
    split_ifs
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      calc (α * p.2 + β * q.2) - (2 * (i.val : ℝ) + 1) * (α * p.1 + β * q.1) +
            (i.val : ℝ) * ((i.val : ℝ) + 1)
          = (α * p.2 + β * q.2) - (2 * (i.val : ℝ) + 1) * (α * p.1 + β * q.1) +
            (α + β) * ((i.val : ℝ) * ((i.val : ℝ) + 1)) := by rw [hαβ, one_mul]
        _ = α * (p.2 - (2 * (i.val : ℝ) + 1) * p.1 + (i.val : ℝ) * ((i.val : ℝ) + 1)) +
            β * (q.2 - (2 * (i.val : ℝ) + 1) * q.1 + (i.val : ℝ) * ((i.val : ℝ) + 1)) := by ring
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring

  have hℓ_b₀_pos : ∀ i : Fin M, 0 < ℓ i b₀ := by
    intro i
    dsimp only [ℓ, b₀]
    split_ifs with hi
    · have hsq : 0 ≤ ((i.val : ℝ) - 1 / 2) ^ 2 := sq_nonneg _
      nlinarith
    · have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith

  have hConvC_sub_half : convC ⊆ {p : ℝ × ℝ | ∀ i : Fin M, 0 ≤ ℓ i p} := by
    refine convexHull_min ?_ ?_
    · intro p hp i
      rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩
      dsimp only [ℓ]
      split_ifs with hi
      · by_cases hki : k.val ≤ i.val
        · have hkir : (k.val : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr hki
          nlinarith
        · have hki1 : i.val + 1 ≤ k.val := by omega
          have hki1r : (i.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hki1
          nlinarith
      · have hkm : k.val ≤ m := by omega
        have hkmr : (k.val : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
        have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
        nlinarith
    · intro p hp q hq α β hα hβ hαβ i
      rw [hAff_ℓ i p q α β hαβ]
      exact add_nonneg (mul_nonneg hα (hp i)) (mul_nonneg hβ (hq i))

  let i₀_fin : Fin M := ⟨0, by omega⟩
  let i_m1_fin : Fin M := ⟨m - 1, by omega⟩
  let i_m_fin : Fin M := ⟨m, by omega⟩
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]

  have hHalf_x_bounds : ∀ p : ℝ × ℝ, (∀ i : Fin M, 0 ≤ ℓ i p) →
      0 ≤ p.1 ∧ p.1 ≤ (m : ℝ) := by
    intro p hp
    have h0 := hp i₀_fin
    have hm1 := hp i_m1_fin
    have hm_last := hp i_m_fin
    have hi0_lt : i₀_fin.val < m := by dsimp [i₀_fin]; omega
    have him1_lt : i_m1_fin.val < m := by dsimp [i_m1_fin]; omega
    have him_nlt : ¬ (i_m_fin.val < m) := by dsimp [i_m_fin]; omega
    dsimp only [ℓ] at h0 hm1 hm_last
    rw [if_pos hi0_lt] at h0
    rw [if_pos him1_lt] at hm1
    rw [if_neg him_nlt] at hm_last
    dsimp only [i₀_fin, i_m1_fin] at h0 hm1
    rw [Nat.cast_zero] at h0
    rw [hm1_cast] at hm1
    have hsum1 : 0 ≤ ((m : ℝ) - 1) * p.1 := by linarith
    have hsum2 : 0 ≤ ((m : ℝ) - 1) * ((m : ℝ) - p.1) := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩

  have hConvC_iff : ∀ p : ℝ × ℝ, p ∈ convC ↔ ∀ i : Fin M, 0 ≤ ℓ i p := by
    intro p
    refine ⟨fun hp => hConvC_sub_half hp, ?_⟩
    intro hp
    rcases p with ⟨x, y⟩
    obtain ⟨hx0, hxm⟩ := hHalf_x_bounds (x, y) hp
    let k₀ : ℕ := min (Int.floor x).toNat (m - 1)
    have hk₀_lt_m : k₀ < m := by
      have hle : k₀ ≤ m - 1 := Nat.min_le_right _ _
      omega
    have hfl_nonneg : 0 ≤ Int.floor x := Int.floor_nonneg.mpr hx0
    have htoNat_eq : ((Int.floor x).toNat : ℝ) = (Int.floor x : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
    have hk₀_le_x : (k₀ : ℝ) ≤ x := by
      have hle : k₀ ≤ (Int.floor x).toNat := Nat.min_le_left _ _
      calc (k₀ : ℝ) ≤ ((Int.floor x).toNat : ℝ) := Nat.cast_le.mpr hle
        _ = (Int.floor x : ℝ) := htoNat_eq
        _ ≤ x := Int.floor_le x
    have hx_le_k₀1 : x ≤ (k₀ : ℝ) + 1 := by
      by_cases hmin : (Int.floor x).toNat ≤ m - 1
      · have hk_eq : k₀ = (Int.floor x).toNat := Nat.min_eq_left hmin
        rw [hk_eq, htoNat_eq]
        exact le_of_lt (Int.lt_floor_add_one x)
      · have hk_eq : k₀ = m - 1 := Nat.min_eq_right (by omega)
        rw [hk_eq, hm1_cast]
        linarith
    let α : ℝ := x - (k₀ : ℝ)
    let p_lo : ℝ × ℝ := (1 - α) • c_pt k₀ + α • c_pt (k₀ + 1)
    have hp_lo_conv : p_lo ∈ convC :=
      (convex_convexHull ℝ _) (hc_mem_convC k₀ (by omega)) (hc_mem_convC (k₀ + 1) (by omega))
        (by dsimp [α]; linarith) (by dsimp [α]; linarith) (by ring)
    have hp_lo_eq : p_lo = (x, (2 * (k₀ : ℝ) + 1) * x - (k₀ : ℝ) * ((k₀ : ℝ) + 1)) := by
      dsimp only [p_lo, α, c_pt]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Nat.cast_add, Nat.cast_one] <;> ring
    let β : ℝ := x / (m : ℝ)
    have hβ0 : 0 ≤ β := div_nonneg hx0 (le_of_lt hm_pos)
    have hβ1 : β ≤ 1 := (div_le_one hm_pos).mpr hxm
    let p_hi : ℝ × ℝ := (1 - β) • c_pt 0 + β • c_pt m
    have hp_hi_conv : p_hi ∈ convC :=
      (convex_convexHull ℝ _) (hc_mem_convC 0 (by omega)) (hc_mem_convC m (by omega))
        (by linarith) hβ0 (by ring)
    have hp_hi_eq : p_hi = (x, (m : ℝ) * x) := by
      dsimp only [p_hi, β, c_pt]
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Nat.cast_zero]
      · field_simp; ring
      · field_simp; ring
    have hy_lo : p_lo.2 ≤ y := by
      have hk := hp ⟨k₀, by omega⟩
      dsimp only [ℓ] at hk
      rw [if_pos hk₀_lt_m] at hk
      rw [hp_lo_eq]
      linarith
    have hy_hi : y ≤ p_hi.2 := by
      have hm_last := hp i_m_fin
      dsimp only [ℓ, i_m_fin] at hm_last
      rw [if_neg (by omega : ¬ (m < m))] at hm_last
      rw [hp_hi_eq]
      linarith
    by_cases h_eq : p_hi.2 = p_lo.2
    · have hxy_eq : (x, y) = p_lo := by
        ext
        · rw [hp_lo_eq]
        · dsimp only; linarith
      rw [hxy_eq]
      exact hp_lo_conv
    · have h_pos : 0 < p_hi.2 - p_lo.2 := by
        have hlt : p_lo.2 < p_hi.2 := lt_of_le_of_ne (le_trans hy_lo hy_hi) (Ne.symm h_eq)
        linarith
      let τ : ℝ := (y - p_lo.2) / (p_hi.2 - p_lo.2)
      have hτ0 : 0 ≤ τ := div_nonneg (by linarith) (le_of_lt h_pos)
      have hτ1 : τ ≤ 1 := (div_le_one h_pos).mpr (by linarith)
      have hcomb : (1 - τ) • p_lo + τ • p_hi ∈ convC :=
        (convex_convexHull ℝ _) hp_lo_conv hp_hi_conv (by linarith) hτ0 (by ring)
      have hcomb_eq : (1 - τ) • p_lo + τ • p_hi = (x, y) := by
        have hne_d : p_hi.2 - p_lo.2 ≠ 0 := ne_of_gt h_pos
        have hp_lo_1 : p_lo.1 = x := by rw [hp_lo_eq]
        have hp_hi_1 : p_hi.1 = x := by rw [hp_hi_eq]
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hp_lo_1, hp_hi_1]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, τ]; field_simp; ring
      rwa [← hcomb_eq]

  have hEpigraph : ∀ p ∈ convC, p.1 ^ 2 ≤ p.2 := by
    have hSub : convC ⊆ {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2} := by
      refine convexHull_min ?_ ?_
      · intro p hp
        rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩
        exact (le_rfl : (k.val : ℝ) ^ 2 ≤ (k.val : ℝ) ^ 2)
      · intro p hp q hq a b ha hb hab
        change (a * p.1 + b * q.1) ^ 2 ≤ a * p.2 + b * q.2
        have hdiff : 0 ≤ a * b * (p.1 - q.1) ^ 2 :=
          mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
        have hid : (a * p.1 + b * q.1) ^ 2 =
            (a + b) * (a * p.1 ^ 2 + b * q.1 ^ 2) - a * b * (p.1 - q.1) ^ 2 := by ring
        rw [hid, hab, one_mul]
        have h1 : a * p.1 ^ 2 ≤ a * p.2 := mul_le_mul_of_nonneg_left hp ha
        have h2 : b * q.1 ^ 2 ≤ b * q.2 := mul_le_mul_of_nonneg_left hq hb
        linarith
    exact fun p hp => hSub hp

  let hne_M : (Finset.univ : Finset (Fin M)).Nonempty := ⟨i₀_fin, Finset.mem_univ _⟩
  let ρ : ℝ × ℝ → ℝ := fun u => Finset.univ.sup' hne_M (fun i => 1 - ℓ i u / ℓ i b₀)

  have hCont_ρ : Continuous ρ :=
    Continuous.finset_sup'_apply hne_M
      (fun i _ => continuous_const.sub ((hCont_ℓ i).div_const (ℓ i b₀)))

  have hρ_nonneg : ∀ u : ℝ × ℝ, 0 ≤ ρ u := by
    intro u
    have hid : (ℓ i₀_fin u - ℓ i₀_fin b₀) + (ℓ i_m1_fin u - ℓ i_m1_fin b₀) +
        2 * (ℓ i_m_fin u - ℓ i_m_fin b₀) = 0 := by
      have hi0_lt : i₀_fin.val < m := by dsimp [i₀_fin]; omega
      have him1_lt : i_m1_fin.val < m := by dsimp [i_m1_fin]; omega
      have him_nlt : ¬ (i_m_fin.val < m) := by dsimp [i_m_fin]; omega
      simp only [ℓ, hi0_lt, him1_lt, him_nlt, ↓reduceIte, i₀_fin, i_m1_fin, Nat.cast_zero, hm1_cast]
      ring
    have hex : ∃ j : Fin M, ℓ j u ≤ ℓ j b₀ := by
      by_contra hnone
      have h1 : ℓ i₀_fin b₀ < ℓ i₀_fin u := not_le.mp (fun h => hnone ⟨i₀_fin, h⟩)
      have h2 : ℓ i_m1_fin b₀ < ℓ i_m1_fin u := not_le.mp (fun h => hnone ⟨i_m1_fin, h⟩)
      have h3 : ℓ i_m_fin b₀ < ℓ i_m_fin u := not_le.mp (fun h => hnone ⟨i_m_fin, h⟩)
      linarith
    obtain ⟨j, hj⟩ := hex
    have hdiv_le : ℓ j u / ℓ j b₀ ≤ 1 := (div_le_one (hℓ_b₀_pos j)).mpr hj
    have hterm_nonneg : 0 ≤ 1 - ℓ j u / ℓ j b₀ := by linarith
    exact le_trans hterm_nonneg
      (Finset.le_sup' (fun i : Fin M => 1 - ℓ i u / ℓ i b₀) (Finset.mem_univ j))

  have hρ_b₀ : ρ b₀ = 0 := by
    apply le_antisymm
    · refine Finset.sup'_le hne_M _ (fun i _ => ?_)
      rw [div_self (ne_of_gt (hℓ_b₀_pos i)), sub_self]
    · exact hρ_nonneg b₀

  have hρ_le_one_iff : ∀ u : ℝ × ℝ, ρ u ≤ 1 ↔ u ∈ convC := by
    intro u
    rw [hConvC_iff u]
    dsimp only [ρ]
    rw [Finset.sup'_le_iff]
    constructor
    · intro h i
      have hi := h i (Finset.mem_univ i)
      have hdiv : 0 ≤ ℓ i u / ℓ i b₀ := by linarith
      exact ((div_nonneg_iff.mp hdiv).resolve_right
        (fun hneg => by linarith [hℓ_b₀_pos i, hneg.2])).1
    · intro h i _
      have hdiv : 0 ≤ ℓ i u / ℓ i b₀ := div_nonneg (h i) (le_of_lt (hℓ_b₀_pos i))
      linarith

  have hρ_homog : ∀ (u : ℝ × ℝ) (s : ℝ), 0 ≤ s → ρ (b₀ + s • (u - b₀)) = s * ρ u := by
    intro u s hs
    have hpt : b₀ + s • (u - b₀) = (1 - s) • b₀ + s • u := by
      ext <;> simp <;> ring
    have hterm : ∀ i : Fin M,
        1 - ℓ i (b₀ + s • (u - b₀)) / ℓ i b₀ = s * (1 - ℓ i u / ℓ i b₀) := by
      intro i
      rw [hpt, hAff_ℓ i b₀ u (1 - s) s (by ring)]
      have hne : ℓ i b₀ ≠ 0 := ne_of_gt (hℓ_b₀_pos i)
      field_simp
      ring
    apply le_antisymm
    · refine Finset.sup'_le hne_M _ (fun i _ => ?_)
      rw [hterm i]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j : Fin M => 1 - ℓ j u / ℓ j b₀) (Finset.mem_univ i)) hs
    · obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup' hne_M (fun j : Fin M => 1 - ℓ j u / ℓ j b₀)
      change s * (Finset.univ.sup' hne_M (fun j : Fin M => 1 - ℓ j u / ℓ j b₀)) ≤ _
      rw [hi₀, ← hterm i₀]
      exact Finset.le_sup'
        (fun j : Fin M => 1 - ℓ j (b₀ + s • (u - b₀)) / ℓ j b₀) (Finset.mem_univ i₀)

  have hρ_eq_one_iff : ∀ u ∈ convC, ρ u = 1 ↔ u ∈ polyEdgeSet2D C := by
    intro u hu
    constructor
    · intro hρ1
      rcases u with ⟨x, y⟩
      obtain ⟨hx0, hxm⟩ := hHalf_x_bounds (x, y) ((hConvC_iff (x, y)).mp hu)
      have hx2y : x ^ 2 ≤ y := hEpigraph (x, y) hu
      obtain ⟨i, _, hi_sup⟩ :=
        Finset.exists_mem_eq_sup' hne_M (fun j : Fin M => 1 - ℓ j (x, y) / ℓ j b₀)
      have hterm1 : 1 - ℓ i (x, y) / ℓ i b₀ = 1 := hi_sup.symm.trans hρ1
      have hdiv0 : ℓ i (x, y) / ℓ i b₀ = 0 := by linarith
      have hℓ0 : ℓ i (x, y) = 0 :=
        (div_eq_zero_iff.mp hdiv0).resolve_right (ne_of_gt (hℓ_b₀_pos i))
      have hiC : i.val < C.length := hLenC.symm ▸ i.isLt
      by_cases hi_m : i.val < m
      · dsimp only [ℓ] at hℓ0
        rw [if_pos hi_m] at hℓ0
        have hprod : (x - (i.val : ℝ)) * (x - ((i.val : ℝ) + 1)) ≤ 0 := by nlinarith
        have hxi_lo : (i.val : ℝ) ≤ x := by
          by_contra hlt
          nlinarith
        have hxi_hi : x ≤ (i.val : ℝ) + 1 := by
          by_contra hgt
          nlinarith
        let θ : ℝ := x - (i.val : ℝ)
        have hi1_lt : i.val + 1 < C.length := by rw [hLenC]; omega
        have hmod : (i.val + 1) % C.length = i.val + 1 := Nat.mod_eq_of_lt hi1_lt
        refine Set.mem_iUnion.mpr ⟨⟨i.val, hiC⟩, ?_⟩
        rw [segment_eq_image]
        refine ⟨θ, ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩, ?_⟩
        have hget1 : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiC)) =
            c_pt (i.val + 1) := by
          rw [hGetC, hmod]
        rw [hGetC i.val hiC, hget1]
        dsimp only [c_pt, θ]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, Nat.cast_add, Nat.cast_one]
        · ring
        · nlinarith
      · have hi_eq_m : i.val = m := by omega
        dsimp only [ℓ] at hℓ0
        rw [if_neg hi_m] at hℓ0
        let θ : ℝ := 1 - x / (m : ℝ)
        have hθ0 : 0 ≤ θ := by
          have hdiv1 : x / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hxm
          dsimp [θ]; linarith
        have hθ1 : θ ≤ 1 := by
          have hdiv0' : 0 ≤ x / (m : ℝ) := div_nonneg hx0 (le_of_lt hm_pos)
          dsimp [θ]; linarith
        have hmod : (i.val + 1) % C.length = 0 := by
          rw [hi_eq_m, hLenC, hm_succ, Nat.mod_self]
        refine Set.mem_iUnion.mpr ⟨⟨i.val, hiC⟩, ?_⟩
        rw [segment_eq_image]
        refine ⟨θ, ⟨hθ0, hθ1⟩, ?_⟩
        have hget0 : C[i.val]'hiC = c_pt m := by rw [hGetC, hi_eq_m]
        have hget1 : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiC)) =
            c_pt 0 := by rw [hGetC, hmod]
        rw [hget0, hget1]
        have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        dsimp only [c_pt, θ]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, Nat.cast_zero]
        · field_simp; ring
        · have hy_eq : y = (m : ℝ) * x := by linarith
          rw [hy_eq]
          field_simp
          ring
    · intro hu_edge
      rcases Set.mem_iUnion.mp hu_edge with ⟨j, hj_seg⟩
      let i : Fin M := ⟨j.val, hLenC ▸ j.isLt⟩
      have hℓ_end0 : ℓ i (C[j.val]'j.isLt) = 0 := by
        rw [hGetC]
        dsimp only [ℓ, i, c_pt]
        split_ifs with hi_m
        · ring
        · have hj_eq_m : j.val = m := by have := j.isLt; omega
          rw [hj_eq_m]; ring
      have hℓ_end1 :
          ℓ i (C[(j.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) = 0 := by
        rw [hGetC]
        dsimp only [ℓ, i, c_pt]
        split_ifs with hi_m
        · have hlt : j.val + 1 < C.length := by omega
          rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
          ring
        · have hj_eq_m : j.val = m := by have := j.isLt; omega
          have hmod : (j.val + 1) % C.length = 0 := by
            rw [hj_eq_m, hLenC, hm_succ, Nat.mod_self]
          rw [hmod, Nat.cast_zero]
          ring
      rw [segment_eq_image] at hj_seg
      rcases hj_seg with ⟨θ, _, rfl⟩
      have hℓ_u : ℓ i ((1 - θ) • (C[j.val]'j.isLt) +
          θ • (C[(j.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) = 0 := by
        rw [hAff_ℓ i _ _ (1 - θ) θ (by ring), hℓ_end0, hℓ_end1]
        ring
      apply le_antisymm
      · exact (hρ_le_one_iff _).mpr hu
      · have hge := Finset.le_sup'
          (fun k : Fin M => 1 - ℓ k ((1 - θ) • (C[j.val]'j.isLt) +
            θ • (C[(j.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) / ℓ k b₀)
          (Finset.mem_univ i)
        dsimp only [ρ]
        rw [hℓ_u, zero_div, sub_zero] at hge
        exact hge

  have hRay_int : ∀ u ∈ convC, ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
      (1 - θ) • u + θ • b₀ ∈ convC \ polyEdgeSet2D C := by
    intro u hu θ ⟨hθ0, hθ1⟩
    let u_θ : ℝ × ℝ := (1 - θ) • u + θ • b₀
    have hu_θ_conv : u_θ ∈ convC :=
      (convex_convexHull ℝ _) hu hb₀_convC (by linarith) (le_of_lt hθ0) (by ring)
    have hu_θ_eq : u_θ = b₀ + (1 - θ) • (u - b₀) := by
      dsimp only [u_θ]; ext <;> simp <;> ring
    have hρ_lt1 : ρ u_θ < 1 := by
      rw [hu_θ_eq, hρ_homog u (1 - θ) (by linarith)]
      have hρu_le1 : ρ u ≤ 1 := (hρ_le_one_iff u).mpr hu
      have hprod : (1 - θ) * ρ u ≤ (1 - θ) * 1 :=
        mul_le_mul_of_nonneg_left hρu_le1 (by linarith)
      linarith
    exact ⟨hu_θ_conv, fun hedge => ne_of_lt hρ_lt1 ((hρ_eq_one_iff u_θ hu_θ_conv).mpr hedge)⟩

  have hK_sub_closU : K ⊆ closure U := by
    intro p hp
    rw [Metric.mem_closure_iff]
    intro ε hε
    let u : ℝ × ℝ := Φ_par_inv p
    have hu_conv : u ∈ convC := hMaps_Φpar_inv hp
    have hΦu : Φ_par u = p := hRight_par p hp
    obtain ⟨δ, hδ, hCont_δ⟩ := Metric.continuousOn_iff.mp hCont_Φpar u hu_conv ε hε
    let θ : ℝ := min 1 (δ / (2 * (‖b₀ - u‖ + 1)))
    have hdenom_pos : 0 < 2 * (‖b₀ - u‖ + 1) := by linarith [norm_nonneg (b₀ - u)]
    have hθ_pos : 0 < θ := lt_min zero_lt_one (div_pos hδ hdenom_pos)
    have hθ_le1 : θ ≤ 1 := min_le_left _ _
    let w : ℝ × ℝ := (1 - θ) • u + θ • b₀
    have hw_int : w ∈ convC \ polyEdgeSet2D C := hRay_int u hu_conv θ ⟨hθ_pos, hθ_le1⟩
    have hΦw_U : Φ_par w ∈ U := hPar_int_to_U w hw_int
    have hw_diff : w - u = θ • (b₀ - u) := by dsimp [w]; ext <;> simp <;> ring
    have hdist_wu : dist w u < δ := by
      rw [dist_eq_norm, hw_diff, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
      have hθ_le_div : θ ≤ δ / (2 * (‖b₀ - u‖ + 1)) := min_le_right _ _
      have hle1 : θ * ‖b₀ - u‖ ≤ (δ / (2 * (‖b₀ - u‖ + 1))) * (‖b₀ - u‖ + 1) := by
        calc θ * ‖b₀ - u‖ ≤ (δ / (2 * (‖b₀ - u‖ + 1))) * ‖b₀ - u‖ :=
              mul_le_mul_of_nonneg_right hθ_le_div (norm_nonneg _)
          _ ≤ (δ / (2 * (‖b₀ - u‖ + 1))) * (‖b₀ - u‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (div_pos hδ hdenom_pos))
      have heq_half : (δ / (2 * (‖b₀ - u‖ + 1))) * (‖b₀ - u‖ + 1) = δ / 2 := by
        have hne : ‖b₀ - u‖ + 1 ≠ 0 := by linarith [norm_nonneg (b₀ - u)]
        field_simp
      linarith
    refine ⟨Φ_par w, hΦw_U, ?_⟩
    rw [dist_comm, ← hΦu]
    exact hCont_δ w hw_int.1 hdist_wu

  
  let g : ℝ × ℝ → ℝ × ℝ := fun u => Φ_par_inv (ψ_loc (Φ_par u))
  let g_inv : ℝ × ℝ → ℝ × ℝ := fun v => Φ_par_inv (ψ_loc_inv (Φ_par v))
  have hCont_g : ContinuousOn g convC :=
    hCont_Φpar_inv.comp (hCont_loc.comp hCont_Φpar hMaps_Φpar) (hMaps_loc.comp hMaps_Φpar)
  have hCont_ginv : ContinuousOn g_inv convC :=
    hCont_Φpar_inv.comp (hCont_inv.comp hCont_Φpar hMaps_Φpar) (hMaps_inv.comp hMaps_Φpar)
  have hMaps_g : Set.MapsTo g convC convC :=
    hMaps_Φpar_inv.comp (hMaps_loc.comp hMaps_Φpar)
  have hMaps_ginv : Set.MapsTo g_inv convC convC :=
    hMaps_Φpar_inv.comp (hMaps_inv.comp hMaps_Φpar)
  have hLeft_g : ∀ u ∈ convC, g_inv (g u) = u := by
    intro u hu
    dsimp only [g, g_inv]
    have h1 : Φ_par u ∈ K := hMaps_Φpar hu
    have h2 : ψ_loc (Φ_par u) ∈ K := hMaps_loc h1
    rw [hRight_par _ h2, hLeft_loc _ h1, hLeft_par u hu]
  have hRight_g : ∀ v ∈ convC, g (g_inv v) = v := by
    intro v hv
    dsimp only [g, g_inv]
    have h1 : Φ_par v ∈ K := hMaps_Φpar hv
    have h2 : ψ_loc_inv (Φ_par v) ∈ K := hMaps_inv h1
    rw [hRight_par _ h2, hRight_loc _ h1, hLeft_par v hv]
  have hBdry_g : ∀ u ∈ polyEdgeSet2D C, g u = u := by
    intro u hu
    dsimp only [g]
    have hΦu_edge : Φ_par u ∈ polyEdgeSet2D P_out := by
      rw [← hEdge_par]; exact Set.mem_image_of_mem Φ_par hu
    rw [hBdry_loc _ hΦu_edge, hLeft_par u (hEdgeC_sub_convC hu)]
  have hBdry_ginv : ∀ u ∈ polyEdgeSet2D C, g_inv u = u := by
    intro u hu
    calc g_inv u = g_inv (g u) := by rw [hBdry_g u hu]
      _ = u := hLeft_g u (hEdgeC_sub_convC hu)

  
  let coneOp : (ℝ × ℝ → ℝ × ℝ) → ℝ × (ℝ × ℝ) → ℝ × ℝ := fun f tu =>
    if tu.1 ≤ ρ tu.2 then tu.2
    else b₀ + tu.1 • (f (b₀ + tu.1⁻¹ • (tu.2 - b₀)) - b₀)

  have hCone_pair : ∀ (f f_inv : ℝ × ℝ → ℝ × ℝ),
      ContinuousOn f convC →
      Set.MapsTo f convC convC →
      (∀ u ∈ convC, f_inv (f u) = u) →
      (∀ u ∈ polyEdgeSet2D C, f u = u) →
      (∀ u ∈ polyEdgeSet2D C, f_inv u = u) →
      ContinuousOn (coneOp f) (Set.Icc (0 : ℝ) 1 ×ˢ convC) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.MapsTo (fun u => coneOp f (t, u)) convC convC) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ convC, coneOp f_inv (t, coneOp f (t, u)) = u) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ polyEdgeSet2D C, coneOp f (t, u) = u) ∧
      (∀ u ∈ convC, coneOp f (0, u) = u) ∧
      (∀ u ∈ convC, coneOp f (1, u) = f u) := by
    intro f f_inv hf_cont hf_maps hf_left hf_bdry hfinv_bdry
    have hf_int : ∀ w ∈ convC, ρ w < 1 → ρ (f w) < 1 := by
      intro w hw hρw
      have hfw : f w ∈ convC := hf_maps hw
      have hle1 : ρ (f w) ≤ 1 := (hρ_le_one_iff _).mpr hfw
      refine lt_of_le_of_ne hle1 ?_
      intro heq1
      have hfw_edge : f w ∈ polyEdgeSet2D C := (hρ_eq_one_iff _ hfw).mp heq1
      have hw_eq : w = f w := by
        calc w = f_inv (f w) := (hf_left w hw).symm
          _ = f w := hfinv_bdry (f w) hfw_edge
      rw [← hw_eq] at heq1
      linarith
    have hMaps_cone : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Set.MapsTo (fun u => coneOp f (t, u)) convC convC := by
      rintro t ⟨ht0, ht1⟩ u hu
      dsimp only [coneOp]
      split_ifs with hle
      · exact hu
      · push_neg at hle
        have ht_pos : 0 < t := lt_of_le_of_lt (hρ_nonneg u) hle
        let w : ℝ × ℝ := b₀ + t⁻¹ • (u - b₀)
        have hρw : ρ w < 1 := by
          dsimp only [w]
          rw [hρ_homog u t⁻¹ (inv_nonneg.mpr (le_of_lt ht_pos))]
          exact (inv_mul_lt_iff₀ ht_pos).mpr (by linarith)
        have hw_conv : w ∈ convC := (hρ_le_one_iff w).mp (le_of_lt hρw)
        have hfw_conv : f w ∈ convC := hf_maps hw_conv
        have hρ_out : ρ (b₀ + t • (f w - b₀)) ≤ 1 := by
          rw [hρ_homog (f w) t ht0]
          have hρfw : ρ (f w) ≤ 1 := (hρ_le_one_iff _).mpr hfw_conv
          nlinarith
        exact (hρ_le_one_iff _).mp hρ_out
    have hInv_cone : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ convC,
        coneOp f_inv (t, coneOp f (t, u)) = u := by
      rintro t ⟨ht0, ht1⟩ u hu
      by_cases hle : t ≤ ρ u
      · have h1 : coneOp f (t, u) = u := if_pos hle
        rw [h1]
        exact if_pos hle
      · have h1 : coneOp f (t, u) = b₀ + t • (f (b₀ + t⁻¹ • (u - b₀)) - b₀) := if_neg hle
        rw [h1]
        push_neg at hle
        have ht_pos : 0 < t := lt_of_le_of_lt (hρ_nonneg u) hle
        have ht_ne : t ≠ 0 := ne_of_gt ht_pos
        let w : ℝ × ℝ := b₀ + t⁻¹ • (u - b₀)
        have hρw : ρ w < 1 := by
          dsimp only [w]
          rw [hρ_homog u t⁻¹ (inv_nonneg.mpr (le_of_lt ht_pos))]
          exact (inv_mul_lt_iff₀ ht_pos).mpr (by linarith)
        have hw_conv : w ∈ convC := (hρ_le_one_iff w).mp (le_of_lt hρw)
        have hρfw : ρ (f w) < 1 := hf_int w hw_conv hρw
        let v : ℝ × ℝ := b₀ + t • (f w - b₀)
        have hρv_lt_t : ρ v < t := by
          dsimp only [v]
          rw [hρ_homog (f w) t ht0]
          nlinarith
        have hnot_le_v : ¬ (t ≤ ρ v) := not_le.mpr hρv_lt_t
        change coneOp f_inv (t, v) = u
        dsimp only [coneOp]
        rw [if_neg hnot_le_v]
        have hv_inner : b₀ + t⁻¹ • (v - b₀) = f w := by
          dsimp only [v]
          ext <;> simp [ht_ne] <;> field_simp <;> ring
        rw [hv_inner, hf_left w hw_conv]
        dsimp only [w]
        ext <;> simp [ht_ne] <;> field_simp <;> ring
    have hBdry_cone : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ polyEdgeSet2D C, coneOp f (t, u) = u := by
      rintro t ⟨_, ht1⟩ u hu
      have hρ1 : ρ u = 1 := (hρ_eq_one_iff u (hEdgeC_sub_convC hu)).mpr hu
      exact if_pos (by linarith)
    have hZero_cone : ∀ u ∈ convC, coneOp f (0, u) = u :=
      fun u _ => if_pos (hρ_nonneg u)
    have hOne_cone : ∀ u ∈ convC, coneOp f (1, u) = f u := by
      intro u hu
      dsimp only [coneOp]
      split_ifs with h1
      · have hρ_le : ρ u ≤ 1 := (hρ_le_one_iff u).mpr hu
        have hρ_eq : ρ u = 1 := le_antisymm hρ_le h1
        exact (hf_bdry u ((hρ_eq_one_iff u hu).mp hρ_eq)).symm
      · simp
    
    let Ω : Set (ℝ × (ℝ × ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ convC
    obtain ⟨z_max, _, hz_max⟩ := hComp_convC.exists_isMaxOn ⟨b₀, hb₀_convC⟩
      (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
    let R_par : ℝ := ‖z_max - b₀‖
    have hR_par_nonneg : 0 ≤ R_par := norm_nonneg _
    have hR_par_bound : ∀ z ∈ convC, ‖z - b₀‖ ≤ R_par := isMaxOn_iff.mp hz_max
    have hDisp_bound : ∀ p ∈ Ω, ‖coneOp f p - p.2‖ ≤ 2 * R_par * p.1 := by
      rintro ⟨t, u⟩ ⟨⟨ht0, _⟩, hu⟩
      dsimp only [coneOp]
      split_ifs with hle
      · rw [sub_self, norm_zero]
        nlinarith
      · push_neg at hle
        have ht_pos : 0 < t := lt_of_le_of_lt (hρ_nonneg u) hle
        have ht_ne : t ≠ 0 := ne_of_gt ht_pos
        let w : ℝ × ℝ := b₀ + t⁻¹ • (u - b₀)
        have hρw : ρ w < 1 := by
          dsimp only [w]
          rw [hρ_homog u t⁻¹ (inv_nonneg.mpr (le_of_lt ht_pos))]
          exact (inv_mul_lt_iff₀ ht_pos).mpr (by linarith)
        have hw_conv : w ∈ convC := (hρ_le_one_iff w).mp (le_of_lt hρw)
        have hfw_conv : f w ∈ convC := hf_maps hw_conv
        have hdiff_eq : b₀ + t • (f w - b₀) - u = t • ((f w - b₀) - (w - b₀)) := by
          dsimp only [w]
          ext <;> simp <;> field_simp [ht_ne] <;> ring
        rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        have htri : ‖(f w - b₀) - (w - b₀)‖ ≤ 2 * R_par := by
          calc ‖(f w - b₀) - (w - b₀)‖ ≤ ‖f w - b₀‖ + ‖w - b₀‖ := norm_sub_le _ _
            _ ≤ R_par + R_par := add_le_add (hR_par_bound _ hfw_conv) (hR_par_bound _ hw_conv)
            _ = 2 * R_par := by ring
        nlinarith
    have hCont_cone : ContinuousOn (coneOp f) Ω := by
      rintro ⟨t₀, u₀⟩ ⟨⟨ht₀0, ht₀1⟩, hu₀⟩
      rcases eq_or_lt_of_le ht₀0 with rfl | ht₀_pos
      · rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have hden : 0 < 4 * R_par + 1 := by linarith
        let δ : ℝ := min (ε / (4 * R_par + 1)) (ε / 2)
        have hδ : 0 < δ := lt_min (div_pos hε hden) (by linarith)
        refine ⟨δ, hδ, ?_⟩
        rintro ⟨t, u⟩ hp_mem hdist
        rw [hZero_cone u₀ hu₀]
        have ht0 : 0 ≤ t := hp_mem.1.1
        have ht_lt : t < δ := by
          have hd1 : dist t 0 ≤ dist (t, u) (0, u₀) := le_max_left _ _
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0] at hd1
          exact lt_of_le_of_lt hd1 hdist
        have hu_lt : dist u u₀ < δ := lt_of_le_of_lt (le_max_right _ _) hdist
        have ht_div : t < ε / (4 * R_par + 1) := lt_of_lt_of_le ht_lt (min_le_left _ _)
        have hu_div : dist u u₀ < ε / 2 := lt_of_lt_of_le hu_lt (min_le_right _ _)
        have hdisp := hDisp_bound (t, u) hp_mem
        have h2Rt : 2 * R_par * t < ε / 2 := by
          have hmul : (4 * R_par + 1) * t < ε := ( lt_div_iff₀' hden ).mp ht_div
          nlinarith
        calc dist (coneOp f (t, u)) u₀
            ≤ dist (coneOp f (t, u)) u + dist u u₀ := dist_triangle _ _ _
          _ = ‖coneOp f (t, u) - u‖ + dist u u₀ := by rw [dist_eq_norm]
          _ ≤ 2 * R_par * t + dist u u₀ := add_le_add hdisp le_rfl
          _ < ε / 2 + ε / 2 := add_lt_add h2Rt hu_div
          _ = ε := add_halves ε
      · let K_t : Set (ℝ × (ℝ × ℝ)) := Set.Icc (t₀ / 2) 1 ×ˢ convC
        have hCl_Kt : IsClosed K_t := isClosed_Icc.prod hComp_convC.isClosed
        let Ω_mid : Set (ℝ × (ℝ × ℝ)) := K_t ∩ {p | ρ p.2 ≤ p.1}
        let Ω_out : Set (ℝ × (ℝ × ℝ)) := K_t ∩ {p | p.1 ≤ ρ p.2}
        have hCl_mid : IsClosed Ω_mid :=
          hCl_Kt.inter (isClosed_le (hCont_ρ.comp continuous_snd) continuous_fst)
        have hCl_out : IsClosed Ω_out :=
          hCl_Kt.inter (isClosed_le continuous_fst (hCont_ρ.comp continuous_snd))
        have hKt_union : K_t = Ω_mid ∪ Ω_out := by
          ext p
          simp only [Ω_mid, Ω_out, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
          exact ⟨fun hp => (le_total (ρ p.2) p.1).elim (fun h => Or.inl ⟨hp, h⟩)
            (fun h => Or.inr ⟨hp, h⟩),
            fun h => h.elim And.left And.left⟩
        have hCont_out : ContinuousOn (coneOp f) Ω_out :=
          continuous_snd.continuousOn.congr (fun p hp => if_pos hp.2)
        let φ_rad : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p => b₀ + p.1⁻¹ • (p.2 - b₀)
        have hCont_φrad : ContinuousOn φ_rad Ω_mid := by
          refine continuousOn_const.add ((continuousOn_fst.inv₀ ?_).smul
            (continuousOn_snd.sub continuousOn_const))
          intro p hp
          have ht_lo : t₀ / 2 ≤ p.1 := hp.1.1.1
          linarith
        have hMaps_φrad : Set.MapsTo φ_rad Ω_mid convC := by
          intro p hp
          have ht_pos : 0 < p.1 := by linarith [hp.1.1.1]
          have hp2 : ρ p.2 ≤ p.1 := hp.2
          have hρ_le : ρ (φ_rad p) ≤ 1 := by
            dsimp only [φ_rad]
            rw [hρ_homog p.2 p.1⁻¹ (inv_nonneg.mpr (le_of_lt ht_pos))]
            exact (inv_mul_le_iff₀ ht_pos).mpr (by linarith)
          exact (hρ_le_one_iff _).mp hρ_le
        let F_act : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p => b₀ + p.1 • (f (φ_rad p) - b₀)
        have hCont_Fact : ContinuousOn F_act Ω_mid :=
          continuousOn_const.add (continuousOn_fst.smul
            ((hf_cont.comp hCont_φrad hMaps_φrad).sub continuousOn_const))
        have hCont_mid : ContinuousOn (coneOp f) Ω_mid := by
          refine hCont_Fact.congr (fun p hp => ?_)
          rcases p with ⟨t, u⟩
          have ht_pos : 0 < t := by linarith [hp.1.1.1]
          have ht_ne : t ≠ 0 := ne_of_gt ht_pos
          dsimp only [coneOp, F_act, φ_rad]
          split_ifs with hle
          · have hρ_eq : ρ u = t := le_antisymm hp.2 hle
            have hρ_rad1 : ρ (b₀ + t⁻¹ • (u - b₀)) = 1 := by
              rw [hρ_homog u t⁻¹ (inv_nonneg.mpr (le_of_lt ht_pos)), hρ_eq, inv_mul_cancel₀ ht_ne]
            have hrad_conv : b₀ + t⁻¹ • (u - b₀) ∈ convC := hMaps_φrad hp
            have hrad_edge : b₀ + t⁻¹ • (u - b₀) ∈ polyEdgeSet2D C :=
              (hρ_eq_one_iff _ hrad_conv).mp hρ_rad1
            rw [hf_bdry _ hrad_edge]
            ext <;> simp [ht_ne] <;> field_simp <;> ring
          · rfl
        have hCont_Kt : ContinuousOn (coneOp f) K_t := by
          rw [hKt_union]
          exact hCont_mid.union_of_isClosed hCont_out hCl_mid hCl_out
        have hp₀_Kt : (t₀, u₀) ∈ K_t := ⟨⟨by linarith, ht₀1⟩, hu₀⟩
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨δ₁, hδ₁, hKt_δ₁⟩ := Metric.continuousOn_iff.mp hCont_Kt (t₀, u₀) hp₀_Kt ε hε
        refine ⟨min δ₁ (t₀ / 2), lt_min hδ₁ (by linarith), ?_⟩
        rintro ⟨t, u⟩ hp_mem hdist
        have ht_dist : |t - t₀| < t₀ / 2 := by
          have hd1 : dist t t₀ ≤ dist (t, u) (t₀, u₀) := le_max_left _ _
          rw [Real.dist_eq] at hd1
          exact lt_of_le_of_lt hd1 (lt_of_lt_of_le hdist (min_le_right _ _))
        have ht_lo : t₀ / 2 ≤ t := by linarith [(abs_lt.mp ht_dist).1]
        exact hKt_δ₁ (t, u) ⟨⟨ht_lo, hp_mem.1.2⟩, hp_mem.2⟩
          (lt_of_lt_of_le hdist (min_le_left _ _))
    exact ⟨hCont_cone, hMaps_cone, hInv_cone, hBdry_cone, hZero_cone, hOne_cone⟩

  obtain ⟨hCont_G, hMaps_G, hLeft_G, hBdry_G, hG0, hG1⟩ :=
    hCone_pair g g_inv hCont_g hMaps_g hLeft_g hBdry_g hBdry_ginv
  obtain ⟨hCont_Ginv, hMaps_Ginv, hRight_G, hBdry_Ginv, _, _⟩ :=
    hCone_pair g_inv g hCont_ginv hMaps_ginv hRight_g hBdry_ginv hBdry_g

  
  let H_loc : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun tp => Φ_par (coneOp g (tp.1, Φ_par_inv tp.2))
  let H_loc_inv : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun tq => Φ_par (coneOp g_inv (tq.1, Φ_par_inv tq.2))
  have hStep_par_inv : ContinuousOn (fun tp : ℝ × (ℝ × ℝ) => (tp.1, Φ_par_inv tp.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ K) :=
    continuousOn_fst.prodMk (hCont_Φpar_inv.comp continuousOn_snd (fun _ hp => hp.2))
  have hMaps_step_par : Set.MapsTo (fun tp : ℝ × (ℝ × ℝ) => (tp.1, Φ_par_inv tp.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ K) (Set.Icc (0 : ℝ) 1 ×ˢ convC) :=
    fun _ hp => ⟨hp.1, hMaps_Φpar_inv hp.2⟩
  have hCont_Hloc : ContinuousOn H_loc (Set.Icc (0 : ℝ) 1 ×ˢ K) :=
    hCont_Φpar.comp (hCont_G.comp hStep_par_inv hMaps_step_par)
      (fun tp htp => hMaps_G tp.1 htp.1 (hMaps_Φpar_inv htp.2))
  have hCont_Hloc_inv : ContinuousOn H_loc_inv (Set.Icc (0 : ℝ) 1 ×ˢ K) :=
    hCont_Φpar.comp (hCont_Ginv.comp hStep_par_inv hMaps_step_par)
      (fun tq htq => hMaps_Ginv tq.1 htq.1 (hMaps_Φpar_inv htq.2))
  have hMaps_Hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.MapsTo (fun u => H_loc (t, u)) K K :=
    fun t ht _ hu => hMaps_Φpar (hMaps_G t ht (hMaps_Φpar_inv hu))
  have hMaps_Hloc_inv : ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.MapsTo (fun v => H_loc_inv (t, v)) K K :=
    fun t ht _ hv => hMaps_Φpar (hMaps_Ginv t ht (hMaps_Φpar_inv hv))
  have hLeft_Hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ K, H_loc_inv (t, H_loc (t, u)) = u := by
    intro t ht u hu
    dsimp only [H_loc, H_loc_inv]
    have h1 : coneOp g (t, Φ_par_inv u) ∈ convC := hMaps_G t ht (hMaps_Φpar_inv hu)
    rw [hLeft_par _ h1, hLeft_G t ht _ (hMaps_Φpar_inv hu), hRight_par u hu]
  have hRight_Hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ K, H_loc (t, H_loc_inv (t, v)) = v := by
    intro t ht v hv
    dsimp only [H_loc, H_loc_inv]
    have h1 : coneOp g_inv (t, Φ_par_inv v) ∈ convC := hMaps_Ginv t ht (hMaps_Φpar_inv hv)
    rw [hLeft_par _ h1, hRight_G t ht _ (hMaps_Φpar_inv hv), hRight_par v hv]
  have hBdry_Hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ K \ U, H_loc (t, u) = u := by
    intro t ht u hu_diff
    have hu_K : u ∈ K := hu_diff.1
    rw [hK_diff_U] at hu_diff
    dsimp only [H_loc]
    rw [hBdry_G t ht _ (hPar_inv_edge u hu_diff), hRight_par u hu_K]
  have hBdry_Hloc_inv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ K \ U, H_loc_inv (t, u) = u := by
    intro t ht u hu_diff
    calc H_loc_inv (t, u) = H_loc_inv (t, H_loc (t, u)) := by rw [hBdry_Hloc t ht u hu_diff]
      _ = u := hLeft_Hloc t ht u hu_diff.1
  have hHloc0 : ∀ u ∈ K, H_loc (0, u) = u := by
    intro u hu
    dsimp only [H_loc]
    rw [hG0 _ (hMaps_Φpar_inv hu), hRight_par u hu]
  have hHloc1 : ∀ u ∈ K, H_loc (1, u) = ψ_loc u := by
    intro u hu
    dsimp only [H_loc]
    rw [hG1 _ (hMaps_Φpar_inv hu)]
    dsimp only [g]
    rw [hRight_par u hu, hRight_par _ (hMaps_loc hu)]

  
  
  
  have hMaps_Hloc_U : ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.MapsTo (fun u => H_loc (t, u)) U U := by
    intro t ht u hu
    have h_inK : H_loc (t, u) ∈ K := hMaps_Hloc t ht (hU_sub_K hu)
    by_contra h_notU
    dsimp only at h_notU
    have h_eq : u = H_loc (t, u) := by
      calc u = H_loc_inv (t, H_loc (t, u)) := (hLeft_Hloc t ht u (hU_sub_K hu)).symm
        _ = H_loc (t, u) := hBdry_Hloc_inv t ht _ ⟨h_inK, h_notU⟩
    rw [← h_eq] at h_notU
    exact h_notU hu

  have hMaps_Hloc_inv_U : ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.MapsTo (fun v => H_loc_inv (t, v)) U U := by
    intro t ht v hv
    have h_inK : H_loc_inv (t, v) ∈ K := hMaps_Hloc_inv t ht (hU_sub_K hv)
    by_contra h_notU
    dsimp only at h_notU
    have h_eq : v = H_loc_inv (t, v) := by
      calc v = H_loc (t, H_loc_inv (t, v)) := (hRight_Hloc t ht v (hU_sub_K hv)).symm
        _ = H_loc_inv (t, v) := hBdry_Hloc t ht _ ⟨h_inK, h_notU⟩
    rw [← h_eq] at h_notU
    exact h_notU hv

  have hShift_unique : ∀ (p : ℝ × ℝ) (kn₁ kn₂ : ℤ × ℤ),
      (p.1 - (kn₁.1 : ℝ), p.2 - (kn₁.2 : ℝ)) ∈ U →
      (p.1 - (kn₂.1 : ℝ), p.2 - (kn₂.2 : ℝ)) ∈ U →
      kn₁ = kn₂ := by
    rintro p ⟨k₁, n₁⟩ ⟨k₂, n₂⟩ h₁ h₂
    by_contra hne
    have hkn_ne : k₁ - k₂ ≠ 0 ∨ n₁ - n₂ ≠ 0 := by
      by_contra hboth
      push_neg at hboth
      exact hne (Prod.ext (by omega) (by omega))
    have hmem_img : (p.1 - (k₂ : ℝ), p.2 - (n₂ : ℝ)) ∈
        (fun q : ℝ × ℝ => (q.1 + ((k₁ - k₂ : ℤ) : ℝ), q.2 + ((n₁ - n₂ : ℤ) : ℝ))) '' U := by
      refine ⟨(p.1 - (k₁ : ℝ), p.2 - (n₁ : ℝ)), h₁, ?_⟩
      ext <;> push_cast <;> ring
    exact Set.disjoint_left.mp (hDisj (k₁ - k₂) (n₁ - n₂) hkn_ne) h₂ hmem_img

  have hBdry_ext_Z2 : ∀ u ∈ K \ U, ∀ (k₀ n₀ k₁ n₁ : ℤ),
      ((u.1 + (k₀ : ℝ)) - (k₁ : ℝ), (u.2 + (n₀ : ℝ)) - (n₁ : ℝ)) ∉ U := by
    rintro u ⟨huK, huNotU⟩ k₀ n₀ k₁ n₁ hmem
    let dk : ℤ := k₀ - k₁
    let dn : ℤ := n₀ - n₁
    have hmem' : (u.1 + (dk : ℝ), u.2 + (dn : ℝ)) ∈ U := by
      convert hmem using 1
      ext <;> dsimp [dk, dn] <;> push_cast <;> ring
    have hne : dk ≠ 0 ∨ dn ≠ 0 := by
      by_contra hboth
      push_neg at hboth
      rw [hboth.1, hboth.2] at hmem'
      simp only [Int.cast_zero, add_zero] at hmem'
      exact huNotU hmem'
    let T_sh : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 + (dk : ℝ), q.2 + (dn : ℝ))
    have hCont_T : Continuous T_sh :=
      (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)
    have hOpen_pre : IsOpen (T_sh ⁻¹' U) := hOpen_U.preimage hCont_T
    have hu_pre : u ∈ T_sh ⁻¹' U := hmem'
    obtain ⟨q, hq_pre, hqU⟩ := mem_closure_iff.mp (hK_sub_closU huK) (T_sh ⁻¹' U) hOpen_pre hu_pre
    exact Set.disjoint_left.mp (hDisj dk dn hne) hq_pre (Set.mem_image_of_mem T_sh hqU)

  let liftZ2 : (ℝ × (ℝ × ℝ) → ℝ × ℝ) → ℝ × (ℝ × ℝ) → ℝ × ℝ := fun F_loc tp =>
    if h : ∃ kn : ℤ × ℤ, (tp.2.1 - (kn.1 : ℝ), tp.2.2 - (kn.2 : ℝ)) ∈ U then
      let kn := Classical.choose h
      let q := F_loc (tp.1, (tp.2.1 - (kn.1 : ℝ), tp.2.2 - (kn.2 : ℝ)))
      (q.1 + (kn.1 : ℝ), q.2 + (kn.2 : ℝ))
    else
      tp.2

  have hLift_shift_K : ∀ (F_loc : ℝ × (ℝ × ℝ) → ℝ × ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ K \ U, F_loc (t, u) = u) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (k n : ℤ), ∀ u ∈ K,
        liftZ2 F_loc (t, (u.1 + (k : ℝ), u.2 + (n : ℝ))) =
          ((F_loc (t, u)).1 + (k : ℝ), (F_loc (t, u)).2 + (n : ℝ)) := by
    intro F_loc hF_bdry t ht k n u huK
    by_cases huU : u ∈ U
    · have hex : ∃ kn : ℤ × ℤ,
          ((u.1 + (k : ℝ)) - (kn.1 : ℝ), (u.2 + (n : ℝ)) - (kn.2 : ℝ)) ∈ U := by
        refine ⟨(k, n), ?_⟩
        simpa using huU
      dsimp only [liftZ2]
      rw [dif_pos hex]
      have hspec := Classical.choose_spec hex
      have hsub_kn : ((u.1 + (k : ℝ)) - (k : ℝ), (u.2 + (n : ℝ)) - (n : ℝ)) ∈ U := by
        simpa using huU
      have hkn_eq : Classical.choose hex = (k, n) :=
        hShift_unique (u.1 + (k : ℝ), u.2 + (n : ℝ)) _ (k, n) hspec hsub_kn
      rw [hkn_eq]
      simp only [add_sub_cancel_right]
    · have hnot : ¬ ∃ kn : ℤ × ℤ,
          ((u.1 + (k : ℝ)) - (kn.1 : ℝ), (u.2 + (n : ℝ)) - (kn.2 : ℝ)) ∈ U := by
        rintro ⟨⟨k₁, n₁⟩, hmem⟩
        exact hBdry_ext_Z2 u ⟨huK, huU⟩ k n k₁ n₁ hmem
      dsimp only [liftZ2]
      rw [dif_neg hnot, hF_bdry t ht u ⟨huK, huU⟩]

  
  obtain ⟨u_maxK, _, hu_maxK⟩ := hComp_K.exists_isMaxOn hKne
    ((continuous_fst.abs).max (continuous_snd.abs)).continuousOn
  let M_K : ℝ := max (max (|u_maxK.1|) (|u_maxK.2|)) 0
  have hMK_nonneg : 0 ≤ M_K := le_max_right _ _
  have hK_in_sq : K ⊆ closedSquare2 M_K := by
    intro u hu
    have hle : max (|u.1|) (|u.2|) ≤ max (|u_maxK.1|) (|u_maxK.2|) := isMaxOn_iff.mp hu_maxK u hu
    have hle' : max (|u.1|) (|u.2|) ≤ M_K := le_trans hle (le_max_left _ _)
    exact ⟨le_trans (le_max_left _ _) hle', le_trans (le_max_right _ _) hle'⟩

  
  have hLift_cont : ∀ (F_loc : ℝ × (ℝ × ℝ) → ℝ × ℝ),
      ContinuousOn F_loc (Set.Icc (0 : ℝ) 1 ×ˢ K) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ K \ U, F_loc (t, u) = u) →
      ContinuousOn (liftZ2 F_loc) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    intro F_loc hF_cont hF_bdry
    have hCont_SR : ∀ R : ℝ, 0 < R →
        ContinuousOn (liftZ2 F_loc) (Set.Icc (0 : ℝ) 1 ×ˢ closedSquare2 R) := by
      intro R hR
      let B : ℕ := (Int.ceil (R + M_K)).toNat + 1
      have hRMK_lt_B : R + M_K < (B : ℝ) := by
        have hfl_nonneg : 0 ≤ Int.ceil (R + M_K) := Int.ceil_nonneg (by linarith)
        have htoNat : ((Int.ceil (R + M_K)).toNat : ℝ) = (Int.ceil (R + M_K) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
        have hle_ceil : R + M_K ≤ (Int.ceil (R + M_K) : ℝ) := Int.le_ceil _
        dsimp only [B]
        rw [Nat.cast_add, Nat.cast_one, htoNat]
        linarith
      let I_B : List ℤ := (List.range (2 * B + 1)).map (fun j : ℕ => (j : ℤ) - (B : ℤ))
      let L_kn : List (ℤ × ℤ) := I_B.flatMap (fun k => I_B.map (fun n => (k, n)))
      have hMem_IB : ∀ z : ℤ, -(B : ℤ) ≤ z → z ≤ (B : ℤ) → z ∈ I_B := by
        intro z hz_lo hz_hi
        refine List.mem_map.mpr ⟨(z + (B : ℤ)).toNat, List.mem_range.mpr (by omega), ?_⟩
        omega
      have hHit_Lkn : ∀ (p : ℝ × ℝ) (k n : ℤ),
          p ∈ closedSquare2 R → (p.1 - (k : ℝ), p.2 - (n : ℝ)) ∈ K → (k, n) ∈ L_kn := by
        intro p k n hp hsub
        obtain ⟨hpx, hpy⟩ := hp
        obtain ⟨hux, huy⟩ := hK_in_sq hsub
        dsimp only at hux huy
        rcases abs_le.mp hpx with ⟨hpx1, hpx2⟩
        rcases abs_le.mp hpy with ⟨hpy1, hpy2⟩
        rcases abs_le.mp hux with ⟨hux1, hux2⟩
        rcases abs_le.mp huy with ⟨huy1, huy2⟩
        have hk_lo_r : (-(B : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
        have hk_hi_r : (k : ℝ) < ((B : ℤ) : ℝ) := by push_cast; linarith
        have hn_lo_r : (-(B : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
        have hn_hi_r : (n : ℝ) < ((B : ℤ) : ℝ) := by push_cast; linarith
        have hk_lo : -(B : ℤ) < k := by exact_mod_cast hk_lo_r
        have hk_hi : k < (B : ℤ) := by exact_mod_cast hk_hi_r
        have hn_lo : -(B : ℤ) < n := by exact_mod_cast hn_lo_r
        have hn_hi : n < (B : ℤ) := by exact_mod_cast hn_hi_r
        exact List.mem_flatMap.mpr ⟨k, hMem_IB k (le_of_lt hk_lo) (le_of_lt hk_hi),
          List.mem_map.mpr ⟨n, hMem_IB n (le_of_lt hn_lo) (le_of_lt hn_hi), rfl⟩⟩
      have hCl_sq : IsClosed (closedSquare2 R) :=
        (isClosed_le continuous_fst.abs continuous_const).inter
          (isClosed_le continuous_snd.abs continuous_const)
      let U_sh : ℤ × ℤ → Set (ℝ × ℝ) :=
        fun kn => (fun p : ℝ × ℝ => (p.1 - (kn.1 : ℝ), p.2 - (kn.2 : ℝ))) ⁻¹' U
      have hOpen_Unear : ∀ L : List (ℤ × ℤ), IsOpen (⋃ kn ∈ L, U_sh kn) := by
        intro L
        induction L with
        | nil => simp
        | cons kn kns ih =>
          have hEq : (⋃ x ∈ kn :: kns, U_sh x) = U_sh kn ∪ ⋃ x ∈ kns, U_sh x := by
            ext p
            simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union]
            exact ⟨fun ⟨x, hx, hp⟩ => hx.elim (fun h => Or.inl (h ▸ hp))
              (fun h => Or.inr ⟨x, h, hp⟩),
              fun h => h.elim (fun hp => ⟨kn, Or.inl rfl, hp⟩)
                (fun ⟨x, hx, hp⟩ => ⟨x, Or.inr hx, hp⟩)⟩
          rw [hEq]
          exact (hOpen_U.preimage ((continuous_fst.sub continuous_const).prodMk
            (continuous_snd.sub continuous_const))).union ih
      let C_ext : Set (ℝ × (ℝ × ℝ)) :=
        Set.Icc (0 : ℝ) 1 ×ˢ (closedSquare2 R \ ⋃ kn ∈ L_kn, U_sh kn)
      have hCl_Cext : IsClosed C_ext := by
        refine isClosed_Icc.prod ?_
        rw [Set.diff_eq]
        exact hCl_sq.inter (hOpen_Unear L_kn).isClosed_compl
      have hCont_Cext : ContinuousOn (liftZ2 F_loc) C_ext := by
        refine continuous_snd.continuousOn.congr (fun tp htp => ?_)
        rcases tp with ⟨t, p⟩
        have hnot : ¬ ∃ kn : ℤ × ℤ, (p.1 - (kn.1 : ℝ), p.2 - (kn.2 : ℝ)) ∈ U := by
          rintro ⟨⟨k, n⟩, hmem⟩
          have hkn_L : (k, n) ∈ L_kn := hHit_Lkn p k n htp.2.1 (hU_sub_K hmem)
          exact htp.2.2 (Set.mem_iUnion₂.mpr ⟨(k, n), hkn_L, hmem⟩)
        exact dif_neg hnot
      let C_tile : ℤ × ℤ → Set (ℝ × (ℝ × ℝ)) := fun kn =>
        Set.Icc (0 : ℝ) 1 ×ˢ
          (closedSquare2 R ∩ ((fun u : ℝ × ℝ => (u.1 + (kn.1 : ℝ), u.2 + (kn.2 : ℝ))) '' K))
      have hCl_tile : ∀ kn : ℤ × ℤ, IsClosed (C_tile kn) := by
        intro kn
        have hComp_img : IsCompact
            ((fun u : ℝ × ℝ => (u.1 + (kn.1 : ℝ), u.2 + (kn.2 : ℝ))) '' K) :=
          hComp_K.image
            ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const))
        exact isClosed_Icc.prod (hCl_sq.inter hComp_img.isClosed)
      have hCont_tile : ∀ kn : ℤ × ℤ, ContinuousOn (liftZ2 F_loc) (C_tile kn) := by
        rintro ⟨k, n⟩
        let sub_kn : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) :=
          fun tp => (tp.1, (tp.2.1 - (k : ℝ), tp.2.2 - (n : ℝ)))
        have hCont_sub : Continuous sub_kn :=
          continuous_fst.prodMk
            (((continuous_fst.comp continuous_snd).sub continuous_const).prodMk
             ((continuous_snd.comp continuous_snd).sub continuous_const))
        have hMaps_sub : Set.MapsTo sub_kn (C_tile (k, n)) (Set.Icc (0 : ℝ) 1 ×ˢ K) := by
          rintro ⟨t, p⟩ ⟨ht, _, ⟨u, huK, rfl⟩⟩
          refine ⟨ht, ?_⟩
          simpa [sub_kn] using huK
        let add_kn : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 + (k : ℝ), q.2 + (n : ℝ))
        have hCont_add : Continuous add_kn :=
          (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)
        have hCont_expr : ContinuousOn (fun tp => add_kn (F_loc (sub_kn tp))) (C_tile (k, n)) :=
          hCont_add.comp_continuousOn (hF_cont.comp hCont_sub.continuousOn hMaps_sub)
        refine hCont_expr.congr ?_
        rintro ⟨t, p⟩ ⟨ht, _, ⟨u, huK, rfl⟩⟩
        have hsh := hLift_shift_K F_loc hF_bdry t ht k n u huK
        simpa [add_kn, sub_kn] using hsh
      have hTiles_ind : ∀ L : List (ℤ × ℤ),
          IsClosed (⋃ kn ∈ L, C_tile kn) ∧ ContinuousOn (liftZ2 F_loc) (⋃ kn ∈ L, C_tile kn) := by
        intro L
        induction L with
        | nil =>
          have hEq : (⋃ kn ∈ ([] : List (ℤ × ℤ)), C_tile kn) = ∅ := by simp
          rw [hEq]
          exact ⟨isClosed_empty, continuousOn_empty _⟩
        | cons kn kns ih =>
          have hEq : (⋃ x ∈ kn :: kns, C_tile x) = C_tile kn ∪ ⋃ x ∈ kns, C_tile x := by
            ext tp
            simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union]
            exact ⟨fun ⟨x, hx, hp⟩ => hx.elim (fun h => Or.inl (h ▸ hp))
              (fun h => Or.inr ⟨x, h, hp⟩),
              fun h => h.elim (fun hp => ⟨kn, Or.inl rfl, hp⟩)
                (fun ⟨x, hx, hp⟩ => ⟨x, Or.inr hx, hp⟩)⟩
          rw [hEq]
          exact ⟨(hCl_tile kn).union ih.1,
            (hCont_tile kn).union_of_isClosed ih.2 (hCl_tile kn) ih.1⟩
      have hSR_union : Set.Icc (0 : ℝ) 1 ×ˢ closedSquare2 R =
          C_ext ∪ ⋃ kn ∈ L_kn, C_tile kn := by
        ext ⟨t, p⟩
        constructor
        · rintro ⟨ht, hp⟩
          by_cases h_in : p ∈ ⋃ kn ∈ L_kn, U_sh kn
          · rcases Set.mem_iUnion₂.mp h_in with ⟨⟨k, n⟩, hkn, hpU⟩
            refine Or.inr (Set.mem_iUnion₂.mpr ⟨(k, n), hkn, ht, hp, ?_⟩)
            exact ⟨(p.1 - (k : ℝ), p.2 - (n : ℝ)), hU_sub_K hpU, by ext <;> simp⟩
          · exact Or.inl ⟨ht, hp, h_in⟩
        · rintro (⟨ht, hp, _⟩ | h_tile)
          · exact ⟨ht, hp⟩
          · rcases Set.mem_iUnion₂.mp h_tile with ⟨_, _, ht, hp, _⟩
            exact ⟨ht, hp⟩
      rw [hSR_union]
      exact hCont_Cext.union_of_isClosed (hTiles_ind L_kn).2 hCl_Cext (hTiles_ind L_kn).1
    rintro ⟨t₀, q₀⟩ ⟨ht₀, _⟩
    let R : ℝ := max (|q₀.1|) (|q₀.2|) + 1
    have hR_pos : 0 < R := by
      have h0 : 0 ≤ max (|q₀.1|) (|q₀.2|) := le_trans (abs_nonneg _) (le_max_left _ _)
      dsimp [R]; linarith
    have hp₀_SR : (t₀, q₀) ∈ Set.Icc (0 : ℝ) 1 ×ˢ closedSquare2 R :=
      ⟨ht₀, ⟨by dsimp [R]; linarith [le_max_left (|q₀.1|) (|q₀.2|)],
             by dsimp [R]; linarith [le_max_right (|q₀.1|) (|q₀.2|)]⟩⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hSR_δ₁⟩ :=
      Metric.continuousOn_iff.mp (hCont_SR R hR_pos) (t₀, q₀) hp₀_SR ε hε
    refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, ?_⟩
    rintro ⟨t, q⟩ ⟨ht, _⟩ hdist
    have hdist_q : dist q q₀ < 1 :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
    have hqx : |q.1 - q₀.1| < 1 := by
      have hd1 : dist q.1 q₀.1 ≤ dist q q₀ := le_max_left _ _
      rw [Real.dist_eq] at hd1
      exact lt_of_le_of_lt hd1 hdist_q
    have hqy : |q.2 - q₀.2| < 1 := by
      have hd2 : dist q.2 q₀.2 ≤ dist q q₀ := le_max_right _ _
      rw [Real.dist_eq] at hd2
      exact lt_of_le_of_lt hd2 hdist_q
    have hq_SR : q ∈ closedSquare2 R := by
      constructor
      · have htri : |q.1| ≤ |q₀.1| + |q.1 - q₀.1| := by
          have := abs_add_le q₀.1 (q.1 - q₀.1)
          simpa using this
        dsimp [R]; linarith [le_max_left (|q₀.1|) (|q₀.2|)]
      · have htri : |q.2| ≤ |q₀.2| + |q.2 - q₀.2| := by
          have := abs_add_le q₀.2 (q.2 - q₀.2)
          simpa using this
        dsimp [R]; linarith [le_max_right (|q₀.1|) (|q₀.2|)]
    exact hSR_δ₁ (t, q) ⟨ht, hq_SR⟩ (lt_of_lt_of_le hdist (min_le_left _ _))

  let H_glob : ℝ × (ℝ × ℝ) → ℝ × ℝ := liftZ2 H_loc
  let H_glob_inv : ℝ × (ℝ × ℝ) → ℝ × ℝ := liftZ2 H_loc_inv
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun p => H_glob (1, p)
  let Ψ_inv : ℝ × ℝ → ℝ × ℝ := fun q => H_glob_inv (1, q)

  have hCont_Hglob : ContinuousOn H_glob (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    hLift_cont H_loc hCont_Hloc hBdry_Hloc
  have hCont_Hglob_inv : ContinuousOn H_glob_inv (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    hLift_cont H_loc_inv hCont_Hloc_inv hBdry_Hloc_inv

  have hCont_Ψ : Continuous Ψ := by
    rw [← continuousOn_univ]
    exact hCont_Hglob.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨⟨zero_le_one, le_rfl⟩, trivial⟩)
  have hCont_Ψinv : Continuous Ψ_inv := by
    rw [← continuousOn_univ]
    exact hCont_Hglob_inv.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨⟨zero_le_one, le_rfl⟩, trivial⟩)

  have hHglob_shift_K : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (k n : ℤ), ∀ u ∈ K,
      H_glob (t, (u.1 + (k : ℝ), u.2 + (n : ℝ))) =
        ((H_loc (t, u)).1 + (k : ℝ), (H_loc (t, u)).2 + (n : ℝ)) :=
    hLift_shift_K H_loc hBdry_Hloc
  have hHglob_inv_shift_K : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (k n : ℤ), ∀ u ∈ K,
      H_glob_inv (t, (u.1 + (k : ℝ), u.2 + (n : ℝ))) =
        ((H_loc_inv (t, u)).1 + (k : ℝ), (H_loc_inv (t, u)).2 + (n : ℝ)) :=
    hLift_shift_K H_loc_inv hBdry_Hloc_inv

  have hHglob_equiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (p : ℝ × ℝ) (k n : ℤ),
      H_glob (t, (p.1 + (k : ℝ), p.2 + (n : ℝ))) =
        ((H_glob (t, p)).1 + (k : ℝ), (H_glob (t, p)).2 + (n : ℝ)) := by
    intro t ht p k n
    by_cases hex : ∃ kn : ℤ × ℤ, (p.1 - (kn.1 : ℝ), p.2 - (kn.2 : ℝ)) ∈ U
    · rcases hex with ⟨⟨k₀, n₀⟩, huU⟩
      let u : ℝ × ℝ := (p.1 - (k₀ : ℝ), p.2 - (n₀ : ℝ))
      have hp_eq : p = (u.1 + (k₀ : ℝ), u.2 + (n₀ : ℝ)) := by dsimp [u]; ext <;> simp
      have hp_sh_eq : (p.1 + (k : ℝ), p.2 + (n : ℝ)) =
          (u.1 + ((k₀ + k : ℤ) : ℝ), u.2 + ((n₀ + n : ℤ) : ℝ)) := by
        rw [hp_eq]; ext <;> push_cast <;> ring
      rw [hp_sh_eq, hHglob_shift_K t ht (k₀ + k) (n₀ + n) u (hU_sub_K huU)]
      rw [hp_eq, hHglob_shift_K t ht k₀ n₀ u (hU_sub_K huU)]
      ext <;> push_cast <;> ring
    · have hex2 : ¬ ∃ kn : ℤ × ℤ,
          ((p.1 + (k : ℝ)) - (kn.1 : ℝ), (p.2 + (n : ℝ)) - (kn.2 : ℝ)) ∈ U := by
        rintro ⟨⟨k₁, n₁⟩, hmem⟩
        apply hex
        refine ⟨(k₁ - k, n₁ - n), ?_⟩
        convert hmem using 1
        ext <;> push_cast <;> ring
      have h1 : H_glob (t, (p.1 + (k : ℝ), p.2 + (n : ℝ))) = (p.1 + (k : ℝ), p.2 + (n : ℝ)) :=
        dif_neg hex2
      have h2 : H_glob (t, p) = p := dif_neg hex
      rw [h1, h2]

  have hHglob_left : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ,
      H_glob_inv (t, H_glob (t, p)) = p := by
    intro t ht p
    by_cases hex : ∃ kn : ℤ × ℤ, (p.1 - (kn.1 : ℝ), p.2 - (kn.2 : ℝ)) ∈ U
    · rcases hex with ⟨⟨k₀, n₀⟩, huU⟩
      let u : ℝ × ℝ := (p.1 - (k₀ : ℝ), p.2 - (n₀ : ℝ))
      have hp_eq : p = (u.1 + (k₀ : ℝ), u.2 + (n₀ : ℝ)) := by dsimp [u]; ext <;> simp
      rw [hp_eq, hHglob_shift_K t ht k₀ n₀ u (hU_sub_K huU)]
      have hHu_K : H_loc (t, u) ∈ K := hU_sub_K (hMaps_Hloc_U t ht huU)
      rw [hHglob_inv_shift_K t ht k₀ n₀ (H_loc (t, u)) hHu_K,
          hLeft_Hloc t ht u (hU_sub_K huU)]
    · have h1 : H_glob (t, p) = p := dif_neg hex
      have h2 : H_glob_inv (t, p) = p := dif_neg hex
      rw [h1, h2]

  have hHglob_right : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q : ℝ × ℝ,
      H_glob (t, H_glob_inv (t, q)) = q := by
    intro t ht q
    by_cases hex : ∃ kn : ℤ × ℤ, (q.1 - (kn.1 : ℝ), q.2 - (kn.2 : ℝ)) ∈ U
    · rcases hex with ⟨⟨k₀, n₀⟩, hvU⟩
      let v : ℝ × ℝ := (q.1 - (k₀ : ℝ), q.2 - (n₀ : ℝ))
      have hq_eq : q = (v.1 + (k₀ : ℝ), v.2 + (n₀ : ℝ)) := by dsimp [v]; ext <;> simp
      rw [hq_eq, hHglob_inv_shift_K t ht k₀ n₀ v (hU_sub_K hvU)]
      have hHv_K : H_loc_inv (t, v) ∈ K := hU_sub_K (hMaps_Hloc_inv_U t ht hvU)
      rw [hHglob_shift_K t ht k₀ n₀ (H_loc_inv (t, v)) hHv_K,
          hRight_Hloc t ht v (hU_sub_K hvU)]
    · have h1 : H_glob_inv (t, q) = q := dif_neg hex
      have h2 : H_glob (t, q) = q := dif_neg hex
      rw [h1, h2]

  have hHglob0 : ∀ p : ℝ × ℝ, H_glob (0, p) = p := by
    intro p
    by_cases hex : ∃ kn : ℤ × ℤ, (p.1 - (kn.1 : ℝ), p.2 - (kn.2 : ℝ)) ∈ U
    · rcases hex with ⟨⟨k₀, n₀⟩, huU⟩
      let u : ℝ × ℝ := (p.1 - (k₀ : ℝ), p.2 - (n₀ : ℝ))
      have hp_eq : p = (u.1 + (k₀ : ℝ), u.2 + (n₀ : ℝ)) := by dsimp [u]; ext <;> simp
      rw [hp_eq, hHglob_shift_K 0 ⟨le_rfl, zero_le_one⟩ k₀ n₀ u (hU_sub_K huU),
          hHloc0 u (hU_sub_K huU)]
    · exact dif_neg hex

  have hΨ_shift_K : ∀ (k n : ℤ), ∀ u ∈ K,
      Ψ (u.1 + (k : ℝ), u.2 + (n : ℝ)) =
        ((ψ_loc u).1 + (k : ℝ), (ψ_loc u).2 + (n : ℝ)) := by
    intro k n u hu
    change H_glob (1, (u.1 + (k : ℝ), u.2 + (n : ℝ))) = _
    rw [hHglob_shift_K 1 ⟨zero_le_one, le_rfl⟩ k n u hu, hHloc1 u hu]

  have hΨ_on_K : ∀ p ∈ K, Ψ p = ψ_loc p := by
    intro p hp
    have h0 := hΨ_shift_K 0 0 p hp
    simpa using h0

  have hΨ_out : ∀ p : ℝ × ℝ,
      (∀ k n : ℤ, (p.1 - (k : ℝ), p.2 - (n : ℝ)) ∉ U) → Ψ p = p := by
    intro p hp
    have hnot : ¬ ∃ kn : ℤ × ℤ, (p.1 - (kn.1 : ℝ), p.2 - (kn.2 : ℝ)) ∈ U := by
      rintro ⟨⟨k, n⟩, hmem⟩
      exact hp k n hmem
    exact dif_neg hnot

  have hEquivBij : wt2IsZ2EquivBij Ψ Ψ_inv :=
    ⟨hCont_Ψ, hCont_Ψinv,
     hHglob_left 1 ⟨zero_le_one, le_rfl⟩,
     hHglob_right 1 ⟨zero_le_one, le_rfl⟩,
     hHglob_equiv 1 ⟨zero_le_one, le_rfl⟩⟩

  have hIsoToId : wt2IsZ2EquivIsotopicToId Ψ := by
    refine ⟨H_glob, hCont_Hglob, ?_, hHglob_equiv, hHglob0, fun _ => rfl⟩
    intro t ht
    refine ⟨?_, fun q => ⟨H_glob_inv (t, q), hHglob_right t ht q⟩⟩
    intro p₁ p₂ hEq
    dsimp only at hEq
    calc p₁ = H_glob_inv (t, H_glob (t, p₁)) := (hHglob_left t ht p₁).symm
      _ = H_glob_inv (t, H_glob (t, p₂)) := by rw [hEq]
      _ = p₂ := hHglob_left t ht p₂

  
  
  
  let triDirEdges : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun d => [(d.1, d.2.1), (d.2.1, d.2.2), (d.2.2, d.1)]

  have hTriHull_iff : ∀ d ∈ domTris, ∀ u : ℝ × ℝ,
      u ∈ triHull2D d ↔ ∀ e ∈ triDirEdges d, 0 ≤ det2D (e.2 - e.1) (u - e.1) := by
    intro d hd u
    have hD_pos : 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1) := hDomDet d hd
    have hD_ne : det2D (d.2.1 - d.1) (d.2.2 - d.1) ≠ 0 := ne_of_gt hD_pos
    constructor
    · intro hu
      have hSub : triHull2D d ⊆
          {p : ℝ × ℝ | ∀ e ∈ triDirEdges d, 0 ≤ det2D (e.2 - e.1) (p - e.1)} := by
        refine convexHull_min ?_ ?_
        · rintro p (rfl | rfl | rfl) e he <;>
            simp only [triDirEdges, List.mem_cons, List.not_mem_nil, or_false] at he <;>
            rcases he with rfl | rfl | rfl <;>
            simp only [det2D, Prod.fst_sub, Prod.snd_sub] at hD_pos ⊢ <;> linarith
        · intro p hp q hq a b ha hb hab e he
          have hlin : det2D (e.2 - e.1) ((a • p + b • q) - e.1) =
              a * det2D (e.2 - e.1) (p - e.1) + b * det2D (e.2 - e.1) (q - e.1) := by
            dsimp only [det2D]
            simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            calc (e.2.1 - e.1.1) * (a * p.2 + b * q.2 - e.1.2) -
                  (e.2.2 - e.1.2) * (a * p.1 + b * q.1 - e.1.1)
                = (e.2.1 - e.1.1) * (a * p.2 + b * q.2 - (a + b) * e.1.2) -
                  (e.2.2 - e.1.2) * (a * p.1 + b * q.1 - (a + b) * e.1.1) := by rw [hab, one_mul, one_mul]
              _ = a * ((e.2.1 - e.1.1) * (p.2 - e.1.2) - (e.2.2 - e.1.2) * (p.1 - e.1.1)) +
                  b * ((e.2.1 - e.1.1) * (q.2 - e.1.2) - (e.2.2 - e.1.2) * (q.1 - e.1.1)) := by ring
          rw [hlin]
          exact add_nonneg (mul_nonneg ha (hp e he)) (mul_nonneg hb (hq e he))
      exact hSub hu
    · intro hall
      have h0 : 0 ≤ det2D (d.2.1 - d.1) (u - d.1) := hall (d.1, d.2.1) (by simp [triDirEdges])
      have h1 : 0 ≤ det2D (d.2.2 - d.2.1) (u - d.2.1) := hall (d.2.1, d.2.2) (by simp [triDirEdges])
      have h2 : 0 ≤ det2D (d.1 - d.2.2) (u - d.2.2) := hall (d.2.2, d.1) (by simp [triDirEdges])
      let D : ℝ := det2D (d.2.1 - d.1) (d.2.2 - d.1)
      let α : ℝ := det2D (d.2.2 - d.2.1) (u - d.2.1) / D
      let β : ℝ := det2D (d.1 - d.2.2) (u - d.2.2) / D
      let γ_w : ℝ := det2D (d.2.1 - d.1) (u - d.1) / D
      have hα : 0 ≤ α := div_nonneg h1 (le_of_lt hD_pos)
      have hβ : 0 ≤ β := div_nonneg h2 (le_of_lt hD_pos)
      have hγ_w : 0 ≤ γ_w := div_nonneg h0 (le_of_lt hD_pos)
      have hD_ne_exp : (d.2.1.1 - d.1.1) * (d.2.2.2 - d.1.2) -
          (d.2.1.2 - d.1.2) * (d.2.2.1 - d.1.1) ≠ 0 := by
        simpa only [det2D, Prod.fst_sub, Prod.snd_sub] using hD_ne
      have hsum1 : α + β + γ_w = 1 := by
        simp only [α, β, γ_w, D, det2D, Prod.fst_sub, Prod.snd_sub]
        field_simp
        ring
      have hu_eq : α • d.1 + β • d.2.1 + γ_w • d.2.2 = u := by
        ext <;> simp only [α, β, γ_w, D, det2D, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · field_simp; ring
        · field_simp; ring
      have hv0 : d.1 ∈ triHull2D d := subset_convexHull ℝ _ (by simp)
      have hv1 : d.2.1 ∈ triHull2D d := subset_convexHull ℝ _ (by simp)
      have hv2 : d.2.2 ∈ triHull2D d := subset_convexHull ℝ _ (by simp)
      rw [← hu_eq]
      by_cases hα1 : α = 1
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ_w = 0 := by linarith
        rw [hα1, hβ0, hγ0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
        exact hv0
      · have h1mα : 0 < 1 - α := by
          have hα_lt1 : α < 1 := lt_of_le_of_ne (by linarith) hα1
          linarith
        have h12 : (β / (1 - α)) • d.2.1 + (γ_w / (1 - α)) • d.2.2 ∈ triHull2D d :=
          (convex_convexHull ℝ _) hv1 hv2
            (div_nonneg hβ (le_of_lt h1mα)) (div_nonneg hγ_w (le_of_lt h1mα))
            (by have hne : 1 - α ≠ 0 := ne_of_gt h1mα; field_simp; linarith)
        have hcomb : α • d.1 + (1 - α) • ((β / (1 - α)) • d.2.1 + (γ_w / (1 - α)) • d.2.2) ∈
            triHull2D d :=
          (convex_convexHull ℝ _) hv0 h12 hα (le_of_lt h1mα) (by ring)
        have hcomb_eq :
            α • d.1 + (1 - α) • ((β / (1 - α)) • d.2.1 + (γ_w / (1 - α)) • d.2.2) =
            α • d.1 + β • d.2.1 + γ_w • d.2.2 := by
          have hne : 1 - α ≠ 0 := ne_of_gt h1mα
          ext <;> simp <;> field_simp <;> ring
        rwa [← hcomb_eq]

  have hΨ_aff_on_tri : ∀ d ∈ domTris, ∀ (k n : ℤ) (p₀ p₁ : ℝ × ℝ),
      (p₀.1 - (k : ℝ), p₀.2 - (n : ℝ)) ∈ triHull2D d →
      (p₁.1 - (k : ℝ), p₁.2 - (n : ℝ)) ∈ triHull2D d →
      ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        Ψ ((1 - θ) • p₀ + θ • p₁) = (1 - θ) • Ψ p₀ + θ • Ψ p₁ := by
    intro d hd k n p₀ p₁ hu₀ hu₁ θ ⟨hθ0, hθ1⟩
    let D : ℝ := det2D (d.2.1 - d.1) (d.2.2 - d.1)
    have hD_pos : 0 < D := hDomDet d hd
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hD_ne_exp : (d.2.1.1 - d.1.1) * (d.2.2.2 - d.1.2) -
        (d.2.1.2 - d.1.2) * (d.2.2.1 - d.1.1) ≠ 0 := by
      simpa only [D, det2D, Prod.fst_sub, Prod.snd_sub] using hD_ne
    let u₀ : ℝ × ℝ := (p₀.1 - (k : ℝ), p₀.2 - (n : ℝ))
    let u₁ : ℝ × ℝ := (p₁.1 - (k : ℝ), p₁.2 - (n : ℝ))
    let u_θ : ℝ × ℝ := (1 - θ) • u₀ + θ • u₁
    have hd_sub_K : triHull2D d ⊆ K := by
      rw [← hDomUnion_K]
      exact fun x hx => Set.mem_iUnion₂.mpr ⟨d, hd, hx⟩
    have hbary : ∀ u ∈ triHull2D d,
        ∃ α β γ_w : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ_w ∧ α + β + γ_w = 1 ∧
          u = α • d.1 + β • d.2.1 + γ_w • d.2.2 := by
      intro u hu
      have hall := (hTriHull_iff d hd u).mp hu
      refine ⟨det2D (d.2.2 - d.2.1) (u - d.2.1) / D,
              det2D (d.1 - d.2.2) (u - d.2.2) / D,
              det2D (d.2.1 - d.1) (u - d.1) / D,
              div_nonneg (hall (d.2.1, d.2.2) (by simp [triDirEdges])) (le_of_lt hD_pos),
              div_nonneg (hall (d.2.2, d.1) (by simp [triDirEdges])) (le_of_lt hD_pos),
              div_nonneg (hall (d.1, d.2.1) (by simp [triDirEdges])) (le_of_lt hD_pos),
              by simp only [D, det2D, Prod.fst_sub, Prod.snd_sub]; field_simp; ring,
              by ext <;> simp only [D, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
                   Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
                   (field_simp; ring)⟩
    obtain ⟨α₀, β₀, γ₀, hα₀, hβ₀, hγ₀, hsum₀, hu₀_eq⟩ := hbary u₀ hu₀
    obtain ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, hu₁_eq⟩ := hbary u₁ hu₁
    have hu_θ_in : u_θ ∈ triHull2D d :=
      (convex_convexHull ℝ _) hu₀ hu₁ (by linarith) hθ0 (by ring)
    have hu_θ_bary : u_θ =
        ((1 - θ) * α₀ + θ * α₁) • d.1 +
        ((1 - θ) * β₀ + θ * β₁) • d.2.1 +
        ((1 - θ) * γ₀ + θ * γ₁) • d.2.2 := by
      dsimp only [u_θ]
      rw [hu₀_eq, hu₁_eq]
      ext <;> simp <;> ring
    have hψ_θ : ψ_loc u_θ = (1 - θ) • ψ_loc u₀ + θ • ψ_loc u₁ := by
      have h_bθ := hBary_loc d hd
        ((1 - θ) * α₀ + θ * α₁) ((1 - θ) * β₀ + θ * β₁) ((1 - θ) * γ₀ + θ * γ₁)
        (add_nonneg (mul_nonneg (by linarith) hα₀) (mul_nonneg hθ0 hα₁))
        (add_nonneg (mul_nonneg (by linarith) hβ₀) (mul_nonneg hθ0 hβ₁))
        (add_nonneg (mul_nonneg (by linarith) hγ₀) (mul_nonneg hθ0 hγ₁))
        (by nlinarith)
      have h_b0 := hBary_loc d hd α₀ β₀ γ₀ hα₀ hβ₀ hγ₀ hsum₀
      have h_b1 := hBary_loc d hd α₁ β₁ γ₁ hα₁ hβ₁ hγ₁ hsum₁
      rw [hu_θ_bary, h_bθ, hu₀_eq, h_b0, hu₁_eq, h_b1]
      ext <;> simp <;> ring
    have hp₀_eq : p₀ = (u₀.1 + (k : ℝ), u₀.2 + (n : ℝ)) := by dsimp [u₀]; ext <;> simp
    have hp₁_eq : p₁ = (u₁.1 + (k : ℝ), u₁.2 + (n : ℝ)) := by dsimp [u₁]; ext <;> simp
    have hp_θ_eq : (1 - θ) • p₀ + θ • p₁ = (u_θ.1 + (k : ℝ), u_θ.2 + (n : ℝ)) := by
      dsimp [u_θ, u₀, u₁]; ext <;> simp <;> ring
    rw [hp_θ_eq, hΨ_shift_K k n u_θ (hd_sub_K hu_θ_in),
        hp₀_eq, hΨ_shift_K k n u₀ (hd_sub_K hu₀),
        hp₁_eq, hΨ_shift_K k n u₁ (hd_sub_K hu₁), hψ_θ]
    ext <;> simp <;> ring

  have hPA_pres : ∀ (a b : ℝ) (γ : ℝ → ℝ × ℝ), a < b → wt2Is1DPAOn a b γ →
      wt2Is1DPAOn a b (Ψ ∘ γ) := by
    intro a b γ hab ⟨hCont_γ, ts, hts_len, hts_pw, hts_head, hts_last, hts_aff⟩
    have hCont_comp : ContinuousOn (Ψ ∘ γ) (Set.Icc a b) := hCont_Ψ.comp_continuousOn hCont_γ
    
    have hComp_imgγ : IsCompact (γ '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hCont_γ
    have hNe_imgγ : (γ '' Set.Icc a b).Nonempty :=
      ⟨γ a, Set.mem_image_of_mem γ ⟨le_rfl, le_of_lt hab⟩⟩
    obtain ⟨q_max, _, hq_max⟩ := hComp_imgγ.exists_isMaxOn hNe_imgγ
      ((continuous_fst.abs).max (continuous_snd.abs)).continuousOn
    let R : ℝ := max (max (|q_max.1|) (|q_max.2|)) 0 + 1
    have hR_pos : 0 < R := by linarith [le_max_right (max (|q_max.1|) (|q_max.2|)) 0]
    have hγ_in_sq : ∀ t ∈ Set.Icc a b, γ t ∈ closedSquare2 R := by
      intro t ht
      have hle := isMaxOn_iff.mp hq_max (γ t) (Set.mem_image_of_mem γ ht)
      have hle' : max (|(γ t).1|) (|(γ t).2|) ≤ R := by
        dsimp [R]; linarith [le_max_left (max (|q_max.1|) (|q_max.2|)) 0]
      exact ⟨le_trans (le_max_left _ _) hle', le_trans (le_max_right _ _) hle'⟩

    let B : ℕ := (Int.ceil (R + M_K)).toNat + 1
    have hRMK_lt_B : R + M_K < (B : ℝ) := by
      have hfl_nonneg : 0 ≤ Int.ceil (R + M_K) := Int.ceil_nonneg (by linarith)
      have htoNat : ((Int.ceil (R + M_K)).toNat : ℝ) = (Int.ceil (R + M_K) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
      have hle_ceil : R + M_K ≤ (Int.ceil (R + M_K) : ℝ) := Int.le_ceil _
      dsimp only [B]
      rw [Nat.cast_add, Nat.cast_one, htoNat]
      linarith
    let I_B : List ℤ := (List.range (2 * B + 1)).map (fun j : ℕ => (j : ℤ) - (B : ℤ))
    let L_kn : List (ℤ × ℤ) := I_B.flatMap (fun k => I_B.map (fun n => (k, n)))
    have hMem_IB : ∀ z : ℤ, -(B : ℤ) ≤ z → z ≤ (B : ℤ) → z ∈ I_B := by
      intro z hz_lo hz_hi
      refine List.mem_map.mpr ⟨(z + (B : ℤ)).toNat, List.mem_range.mpr (by omega), ?_⟩
      omega
    have hHit_Lkn : ∀ (p : ℝ × ℝ) (k n : ℤ),
        p ∈ closedSquare2 R → (p.1 - (k : ℝ), p.2 - (n : ℝ)) ∈ K → (k, n) ∈ L_kn := by
      intro p k n hp hsub
      obtain ⟨hpx, hpy⟩ := hp
      obtain ⟨hux, huy⟩ := hK_in_sq hsub
      dsimp only at hux huy
      rcases abs_le.mp hpx with ⟨hpx1, hpx2⟩
      rcases abs_le.mp hpy with ⟨hpy1, hpy2⟩
      rcases abs_le.mp hux with ⟨hux1, hux2⟩
      rcases abs_le.mp huy with ⟨huy1, huy2⟩
      have hk_lo_r : (-(B : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
      have hk_hi_r : (k : ℝ) < ((B : ℤ) : ℝ) := by push_cast; linarith
      have hn_lo_r : (-(B : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
      have hn_hi_r : (n : ℝ) < ((B : ℤ) : ℝ) := by push_cast; linarith
      have hk_lo : -(B : ℤ) < k := by exact_mod_cast hk_lo_r
      have hk_hi : k < (B : ℤ) := by exact_mod_cast hk_hi_r
      have hn_lo : -(B : ℤ) < n := by exact_mod_cast hn_lo_r
      have hn_hi : n < (B : ℤ) := by exact_mod_cast hn_hi_r
      exact List.mem_flatMap.mpr ⟨k, hMem_IB k (le_of_lt hk_lo) (le_of_lt hk_hi),
        List.mem_map.mpr ⟨n, hMem_IB n (le_of_lt hn_lo) (le_of_lt hn_hi), rfl⟩⟩

    
    have hts_0_lt : 0 < ts.length := by omega
    have hts_last_lt : ts.length - 1 < ts.length := by omega
    have hts_get0 : ts[0]'hts_0_lt = a := by
      have hne : ts ≠ [] := by intro h; simp [h] at hts_0_lt
      rw [List.head?_eq_some_head hne, Option.some.injEq] at hts_head
      rwa [← List.head_eq_getElem]
    have hts_getLast : ts[ts.length - 1]'hts_last_lt = b := by
      have hne : ts ≠ [] := by intro h; simp [h] at hts_0_lt
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hts_last
      rw [← hts_last, List.getLast_eq_getElem]
    have hts_mono : ∀ {i j : ℕ} (hi : i < ts.length) (hj : j < ts.length),
        i ≤ j → ts[i]'hi ≤ ts[j]'hj := by
      intro i j hi hj hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (List.Pairwise.rel_get_of_lt hts_pw (Fin.mk_lt_mk.mpr hlt))
    have hts_bounds : ∀ x ∈ ts, a ≤ x ∧ x ≤ b := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨hts_get0 ▸ hts_mono hts_0_lt hk (Nat.zero_le k),
             hts_getLast ▸ hts_mono hk hts_last_lt (by omega)⟩

    
    let extraPts : List ℝ :=
      (List.finRange (ts.length - 1)).flatMap fun i =>
        let t₀ := ts[i.val]'(by have := i.isLt; omega)
        let t₁ := ts[i.val + 1]'(by have := i.isLt; omega)
        let A₀ := γ t₀
        let A₁ := γ t₁
        L_kn.flatMap fun kn =>
          domTris.flatMap fun d =>
            (triDirEdges d).filterMap fun e =>
              let slope := det2D (e.2 - e.1) (A₁ - A₀)
              let c₀ := det2D (e.2 - e.1) ((A₀.1 - (kn.1 : ℝ), A₀.2 - (kn.2 : ℝ)) - e.1)
              let α_star := -c₀ / slope
              if slope ≠ 0 ∧ 0 ≤ α_star ∧ α_star ≤ 1 then
                some (t₀ + α_star * (t₁ - t₀))
              else
                none

    let S_all : Finset ℝ := (ts ++ extraPts).toFinset
    have ha_S : a ∈ S_all := by
      rw [List.mem_toFinset, List.mem_append, ← hts_get0]
      exact Or.inl (List.getElem_mem hts_0_lt)
    have hb_S : b ∈ S_all := by
      rw [List.mem_toFinset, List.mem_append, ← hts_getLast]
      exact Or.inl (List.getElem_mem hts_last_lt)
    have hS_bounds : ∀ x ∈ S_all, a ≤ x ∧ x ≤ b := by
      intro x hx
      rw [List.mem_toFinset, List.mem_append] at hx
      rcases hx with hx_ts | hx_ex
      · exact hts_bounds x hx_ts
      · rcases List.mem_flatMap.mp hx_ex with ⟨i, _, hx1⟩
        rcases List.mem_flatMap.mp hx1 with ⟨kn, _, hx2⟩
        rcases List.mem_flatMap.mp hx2 with ⟨d, _, hx3⟩
        rcases List.mem_filterMap.mp hx3 with ⟨e, _, hopt⟩
        dsimp only at hopt
        split_ifs at hopt with hcond
        simp only [Option.some.injEq] at hopt
        rcases hcond with ⟨_, hα0, hα1⟩
        have hi0 : i.val < ts.length := by have := i.isLt; omega
        have hi1 : i.val + 1 < ts.length := by have := i.isLt; omega
        have ht0_ge : a ≤ ts[i.val]'hi0 := (hts_bounds _ (List.getElem_mem hi0)).1
        have ht1_le : ts[i.val + 1]'hi1 ≤ b := (hts_bounds _ (List.getElem_mem hi1)).2
        have ht0_lt_t1 : ts[i.val]'hi0 < ts[i.val + 1]'hi1 :=
          List.Pairwise.rel_get_of_lt hts_pw (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
        rw [← hopt]
        exact ⟨by nlinarith, by nlinarith⟩

    let ts_final : List ℝ := S_all.sort (· ≤ ·)
    have hpw_final : List.Pairwise (· < ·) ts_final := (S_all.sortedLT_sort).pairwise
    have hmem_final : ∀ x : ℝ, x ∈ ts_final ↔ x ∈ S_all := fun x => S_all.mem_sort (· ≤ ·)
    have hlen_final : 2 ≤ ts_final.length := by
      have haL : a ∈ ts_final := (hmem_final a).mpr ha_S
      have hbL : b ∈ ts_final := (hmem_final b).mpr hb_S
      match ts_final, haL, hbL with
      | [], ha0, _ => simp at ha0
      | [x], ha1, hb1 =>
        simp only [List.mem_singleton] at ha1 hb1
        linarith [ha1.trans hb1.symm]
      | _ :: _ :: _, _, _ => simp
    have h0_final : 0 < ts_final.length := by omega
    have hLast_final : ts_final.length - 1 < ts_final.length := by omega
    have hhead_final : ts_final.head? = some a := by
      have haL : a ∈ ts_final := (hmem_final a).mpr ha_S
      obtain ⟨k, hk, hget_a⟩ := List.mem_iff_getElem.mp haL
      have h0_ge_a : a ≤ ts_final[0]'h0_final :=
        (hS_bounds _ ((hmem_final _).mp (List.getElem_mem h0_final))).1
      have h0_le_a : ts_final[0]'h0_final ≤ a := by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · exact le_of_eq hget_a
        · exact le_of_lt (hget_a ▸ List.Pairwise.rel_get_of_lt hpw_final (Fin.mk_lt_mk.mpr hk_pos))
      have h0_eq : ts_final[0]'h0_final = a := le_antisymm h0_le_a h0_ge_a
      cases h_eq : ts_final with
      | nil => simp [h_eq] at h0_final
      | cons x xs =>
        simp only [h_eq, List.getElem_cons_zero] at h0_eq
        simp [h0_eq]
    have hlast_final : ts_final.getLast? = some b := by
      have hbL : b ∈ ts_final := (hmem_final b).mpr hb_S
      obtain ⟨k, hk, hget_b⟩ := List.mem_iff_getElem.mp hbL
      have hL_le_b : ts_final[ts_final.length - 1]'hLast_final ≤ b :=
        (hS_bounds _ ((hmem_final _).mp (List.getElem_mem hLast_final))).2
      have hb_le_L : b ≤ ts_final[ts_final.length - 1]'hLast_final := by
        rcases eq_or_lt_of_le (show k ≤ ts_final.length - 1 by omega) with rfl | hk_lt
        · exact le_of_eq hget_b.symm
        · exact le_of_lt (hget_b ▸ List.Pairwise.rel_get_of_lt hpw_final (Fin.mk_lt_mk.mpr hk_lt))
      have hL_eq : ts_final[ts_final.length - 1]'hLast_final = b := le_antisymm hL_le_b hb_le_L
      have hne : ts_final ≠ [] := by intro h; simp [h] at h0_final
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem, hL_eq]

    have hNoInt_S : ∀ (r : ℕ) (hr : r + 1 < ts_final.length), ∀ x ∈ S_all,
        ¬ (ts_final[r]'(Nat.lt_of_succ_lt hr) < x ∧ x < ts_final[r + 1]'hr) := by
      intro r hr x hx ⟨h1, h2⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((hmem_final x).mpr hx)
      by_cases hkr : k ≤ r
      · rcases eq_or_lt_of_le hkr with rfl | hlt
        · exact lt_irrefl _ h1
        · have := List.Pairwise.rel_get_of_lt hpw_final
            (Fin.mk_lt_mk.mpr hlt : (⟨k, hk⟩ : Fin ts_final.length) < ⟨r, Nat.lt_of_succ_lt hr⟩)
          dsimp only [List.get_eq_getElem] at this
          linarith
      · have hr1k : r + 1 ≤ k := by omega
        rcases eq_or_lt_of_le hr1k with rfl | hlt
        · exact lt_irrefl _ h2
        · have := List.Pairwise.rel_get_of_lt hpw_final
            (Fin.mk_lt_mk.mpr hlt : (⟨r + 1, hr⟩ : Fin ts_final.length) < ⟨k, hk⟩)
          dsimp only [List.get_eq_getElem] at this
          linarith

    refine ⟨hCont_comp, ts_final, hlen_final, hpw_final, hhead_final, hlast_final, ?_⟩
    intro r hr
    dsimp only
    let s₀ : ℝ := ts_final[r]'(Nat.lt_of_succ_lt hr)
    let s₁ : ℝ := ts_final[r + 1]'hr
    have hs₀_lt_s₁ : s₀ < s₁ :=
      List.Pairwise.rel_get_of_lt hpw_final (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
    have hs₀_bounds : a ≤ s₀ ∧ s₀ ≤ b :=
      hS_bounds s₀ ((hmem_final s₀).mp (List.getElem_mem (Nat.lt_of_succ_lt hr)))
    have hs₁_bounds : a ≤ s₁ ∧ s₁ ≤ b :=
      hS_bounds s₁ ((hmem_final s₁).mp (List.getElem_mem hr))

    
    let I_lo : Finset ℕ :=
      (Finset.range ts.length).filter (fun j => if hj : j < ts.length then ts[j]'hj ≤ s₀ else False)
    have h0_Ilo : 0 ∈ I_lo := by
      simp only [I_lo, Finset.mem_filter, Finset.mem_range, hts_0_lt, ↓reduceDIte, hts_get0]
      exact ⟨trivial, hs₀_bounds.1⟩
    let i : ℕ := I_lo.max' ⟨0, h0_Ilo⟩
    have hi_mem : i ∈ I_lo := Finset.max'_mem I_lo ⟨0, h0_Ilo⟩
    have hi_lt_len : i < ts.length := (Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1)
    have htsi_le_s₀ : ts[i]'hi_lt_len ≤ s₀ := by
      have hcond := (Finset.mem_filter.mp hi_mem).2
      simpa [hi_lt_len] using hcond
    have hi1_lt_len : i + 1 < ts.length := by
      by_contra hge
      have hi_eq : i = ts.length - 1 := by omega
      have hts_b : ts[i]'hi_lt_len = b := by
        have : ts[i]'hi_lt_len = ts[ts.length - 1]'hts_last_lt := by congr 1
        rw [this, hts_getLast]
      linarith [hs₁_bounds.2]
    have hs₁_le_tsi1 : s₁ ≤ ts[i + 1]'hi1_lt_len := by
      have hnot_mem : i + 1 ∉ I_lo := by
        intro hm
        have hle := Finset.le_max' I_lo (i + 1) hm
        omega
      have hgt_s₀ : s₀ < ts[i + 1]'hi1_lt_len := by
        by_contra hle
        apply hnot_mem
        simp only [I_lo, Finset.mem_filter, Finset.mem_range, hi1_lt_len, ↓reduceDIte]
        exact ⟨trivial, not_lt.mp hle⟩
      have hmem_S : ts[i + 1]'hi1_lt_len ∈ S_all := by
        rw [List.mem_toFinset, List.mem_append]
        exact Or.inl (List.getElem_mem hi1_lt_len)
      have hno_int := hNoInt_S r hr _ hmem_S
      by_contra hlt
      exact hno_int ⟨hgt_s₀, not_le.mp hlt⟩

    let t₀ : ℝ := ts[i]'hi_lt_len
    let t₁ : ℝ := ts[i + 1]'hi1_lt_len
    have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_lt htsi_le_s₀ (lt_of_lt_of_le hs₀_lt_s₁ hs₁_le_tsi1)
    have ht₁_sub_ne : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht₀_lt_t₁)
    have hγ_seg : ∀ t ∈ Set.Icc s₀ s₁,
        γ t = γ t₀ + ((t - t₀) / (t₁ - t₀)) • (γ t₁ - γ t₀) := by
      rintro t ⟨hts₀, hts₁⟩
      let α_t : ℝ := (t - t₀) / (t₁ - t₀)
      have hα_t : α_t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (by linarith),
         (div_le_one (by linarith : 0 < t₁ - t₀)).mpr (by linarith)⟩
      have ht_eq : (1 - α_t) * t₀ + α_t * t₁ = t := by dsimp [α_t]; field_simp; ring
      have haff : γ ((1 - α_t) * t₀ + α_t * t₁) = (1 - α_t) • γ t₀ + α_t • γ t₁ :=
        hts_aff i hi1_lt_len α_t hα_t
      change γ t = γ t₀ + α_t • (γ t₁ - γ t₀)
      rw [← ht_eq, haff]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

    have hγ_aff_s : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        γ ((1 - α) * s₀ + α * s₁) = (1 - α) • γ s₀ + α • γ s₁ := by
      intro α ⟨hα0, hα1⟩
      have hs_mem : (1 - α) * s₀ + α * s₁ ∈ Set.Icc s₀ s₁ :=
        ⟨by nlinarith, by nlinarith⟩
      rw [hγ_seg _ hs_mem, hγ_seg s₀ ⟨le_rfl, le_of_lt hs₀_lt_s₁⟩,
          hγ_seg s₁ ⟨le_of_lt hs₀_lt_s₁, le_rfl⟩]
      ext <;> simp <;> field_simp <;> ring

    
    have hEdge_linear : ∀ (kn : ℤ × ℤ) (d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
        (e : (ℝ × ℝ) × (ℝ × ℝ)),
        kn ∈ L_kn → d ∈ domTris → e ∈ triDirEdges d →
        ∀ u ∈ Set.Icc s₀ s₁, ∀ v : ℝ, s₀ < v → v < s₁ →
        det2D (e.2 - e.1) (((γ u).1 - (kn.1 : ℝ), (γ u).2 - (kn.2 : ℝ)) - e.1) < 0 →
        0 ≤ det2D (e.2 - e.1) (((γ v).1 - (kn.1 : ℝ), (γ v).2 - (kn.2 : ℝ)) - e.1) →
        False := by
      intro kn d e hkn hd he u hu v hv_lo hv_hi hneg hnonneg
      have hv : v ∈ Set.Icc s₀ s₁ := ⟨le_of_lt hv_lo, le_of_lt hv_hi⟩
      let A₀ := γ t₀
      let A₁ := γ t₁
      let slope := det2D (e.2 - e.1) (A₁ - A₀)
      let c₀ := det2D (e.2 - e.1) ((A₀.1 - (kn.1 : ℝ), A₀.2 - (kn.2 : ℝ)) - e.1)
      have hEval : ∀ t ∈ Set.Icc s₀ s₁,
          det2D (e.2 - e.1) (((γ t).1 - (kn.1 : ℝ), (γ t).2 - (kn.2 : ℝ)) - e.1) =
            c₀ + slope * ((t - t₀) / (t₁ - t₀)) := by
        intro t ht
        rw [hγ_seg t ht]
        dsimp only [c₀, slope, A₀, A₁, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hEval u hu] at hneg
      rw [hEval v hv] at hnonneg
      have hslope_ne : slope ≠ 0 := by
        intro h0
        rw [h0, zero_mul, add_zero] at hneg hnonneg
        linarith
      let α_u : ℝ := (u - t₀) / (t₁ - t₀)
      let α_v : ℝ := (v - t₀) / (t₁ - t₀)
      let α_star : ℝ := -c₀ / slope
      have hc₀_eq : c₀ = -slope * α_star := by
        dsimp [α_star]; field_simp
      have hu_prod : slope * (α_u - α_star) < 0 := by
        dsimp [α_u] at *; linarith
      have hv_prod : 0 ≤ slope * (α_v - α_star) := by
        dsimp [α_v] at *; linarith
      have hαu_01 : 0 ≤ α_u ∧ α_u ≤ 1 :=
        ⟨div_nonneg (by linarith [hu.1]) (by linarith),
         (div_le_one (by linarith : 0 < t₁ - t₀)).mpr (by linarith [hu.2])⟩
      have hαv_01 : 0 ≤ α_v ∧ α_v ≤ 1 :=
        ⟨div_nonneg (by linarith [hv.1]) (by linarith),
         (div_le_one (by linarith : 0 < t₁ - t₀)).mpr (by linarith [hv.2])⟩
      have htu_eq : t₀ + α_u * (t₁ - t₀) = u := by dsimp [α_u]; field_simp; ring
      have htv_eq : t₀ + α_v * (t₁ - t₀) = v := by dsimp [α_v]; field_simp; ring
      have hstar_ord : (α_u < α_star ∧ α_star ≤ α_v) ∨ (α_v ≤ α_star ∧ α_star < α_u) := by
        rcases lt_or_gt_of_ne hslope_ne with hsl_neg | hsl_pos
        · exact Or.inr ⟨by nlinarith, by nlinarith⟩
        · exact Or.inl ⟨by nlinarith, by nlinarith⟩
      have hα_star_01 : 0 ≤ α_star ∧ α_star ≤ 1 := by
        rcases hstar_ord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith [hαu_01.1], by linarith [hαv_01.2]⟩
        · exact ⟨by linarith [hαv_01.1], by linarith [hαu_01.2]⟩
      have ht_star_Ioo : s₀ < t₀ + α_star * (t₁ - t₀) ∧ t₀ + α_star * (t₁ - t₀) < s₁ := by
        rcases hstar_ord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hlt_u : u < t₀ + α_star * (t₁ - t₀) := by rw [← htu_eq]; nlinarith
          have hle_v : t₀ + α_star * (t₁ - t₀) ≤ v := by rw [← htv_eq]; nlinarith
          exact ⟨by linarith [hu.1], by linarith⟩
        · have hlt_u : t₀ + α_star * (t₁ - t₀) < u := by rw [← htu_eq]; nlinarith
          have hle_v : v ≤ t₀ + α_star * (t₁ - t₀) := by rw [← htv_eq]; nlinarith
          exact ⟨by linarith, by linarith [hu.2]⟩
      have hi_sub : i < ts.length - 1 := by omega
      have hmem_extra : t₀ + α_star * (t₁ - t₀) ∈ extraPts := by
        refine List.mem_flatMap.mpr ⟨⟨i, hi_sub⟩, List.mem_finRange _, ?_⟩
        refine List.mem_flatMap.mpr ⟨kn, hkn, ?_⟩
        refine List.mem_flatMap.mpr ⟨d, hd, ?_⟩
        refine List.mem_filterMap.mpr ⟨e, he, ?_⟩
        dsimp only [t₀, t₁, A₀, A₁, slope, c₀, α_star] at *
        rw [if_pos ⟨hslope_ne, hα_star_01.1, hα_star_01.2⟩]
      have hmem_S : t₀ + α_star * (t₁ - t₀) ∈ S_all := by
        rw [List.mem_toFinset, List.mem_append]
        exact Or.inr hmem_extra
      exact hNoInt_S r hr _ hmem_S ht_star_Ioo

    
    let m_r : ℝ := (s₀ + s₁) / 2
    have hm_r_lo : s₀ < m_r := by dsimp [m_r]; linarith
    have hm_r_hi : m_r < s₁ := by dsimp [m_r]; linarith
    by_cases hHit_mid : ∃ kn ∈ L_kn, ∃ d ∈ domTris,
        ((γ m_r).1 - (kn.1 : ℝ), (γ m_r).2 - (kn.2 : ℝ)) ∈ triHull2D d
    · rcases hHit_mid with ⟨⟨k, n⟩, hkn, d, hd, hmid_tri⟩
      have hmid_edges := (hTriHull_iff d hd _).mp hmid_tri
      have hall_Icc : ∀ t ∈ Set.Icc s₀ s₁,
          ((γ t).1 - (k : ℝ), (γ t).2 - (n : ℝ)) ∈ triHull2D d := by
        intro t ht
        rw [hTriHull_iff d hd]
        intro e he
        by_contra hlt
        exact hEdge_linear (k, n) d e hkn hd he t ht m_r hm_r_lo hm_r_hi
          (not_le.mp hlt) (hmid_edges e he)
      have hs₀_tri := hall_Icc s₀ ⟨le_rfl, le_of_lt hs₀_lt_s₁⟩
      have hs₁_tri := hall_Icc s₁ ⟨le_of_lt hs₀_lt_s₁, le_rfl⟩
      intro α hα
      change Ψ (γ ((1 - α) * s₀ + α * s₁)) = (1 - α) • Ψ (γ s₀) + α • Ψ (γ s₁)
      rw [hγ_aff_s α hα]
      exact hΨ_aff_on_tri d hd k n (γ s₀) (γ s₁) hs₀_tri hs₁_tri α hα
    · push_neg at hHit_mid
      have hAvoid_Ioo : ∀ t ∈ Set.Ioo s₀ s₁, ∀ k n : ℤ,
          ((γ t).1 - (k : ℝ), (γ t).2 - (n : ℝ)) ∉ U := by
        rintro t ⟨ht_lo, ht_hi⟩ k n hmemU
        have ht_ab : t ∈ Set.Icc a b := ⟨by linarith [hs₀_bounds.1], by linarith [hs₁_bounds.2]⟩
        have hmemK : ((γ t).1 - (k : ℝ), (γ t).2 - (n : ℝ)) ∈ K := hU_sub_K hmemU
        have hkn_L : (k, n) ∈ L_kn := hHit_Lkn (γ t) k n (hγ_in_sq t ht_ab) hmemK
        rw [← hDomUnion_K] at hmemK
        rcases Set.mem_iUnion₂.mp hmemK with ⟨d, hd, ht_tri⟩
        have hnot_mid := hHit_mid (k, n) hkn_L d hd
        rw [hTriHull_iff d hd] at ht_tri hnot_mid
        push_neg at hnot_mid
        obtain ⟨e, he, hmid_neg⟩ := hnot_mid
        exact hEdge_linear (k, n) d e hkn_L hd he m_r ⟨le_of_lt hm_r_lo, le_of_lt hm_r_hi⟩
          t ht_lo ht_hi hmid_neg (ht_tri e he)
      have hAvoid_Icc : ∀ t ∈ Set.Icc s₀ s₁, ∀ k n : ℤ,
          ((γ t).1 - (k : ℝ), (γ t).2 - (n : ℝ)) ∉ U := by
        intro t_e ht_e k n hmemU
        have ht_e_ab : t_e ∈ Set.Icc a b :=
          ⟨by linarith [hs₀_bounds.1, ht_e.1], by linarith [hs₁_bounds.2, ht_e.2]⟩
        obtain ⟨r_U, hr_U, hball_U⟩ := Metric.isOpen_iff.mp hOpen_U _ hmemU
        obtain ⟨δ_γ, hδ_γ, hCont_δ⟩ :=
          Metric.continuousOn_iff.mp hCont_γ t_e ht_e_ab r_U hr_U
        let η : ℝ := min (δ_γ / 2) ((s₁ - s₀) / 4)
        have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
        have hη_lt_δ : η < δ_γ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hη_le_q : η ≤ (s₁ - s₀) / 4 := min_le_right _ _
        let t' : ℝ := if t_e ≤ m_r then t_e + η else t_e - η
        have ht'_Ioo : t' ∈ Set.Ioo s₀ s₁ := by
          dsimp only [t', m_r]
          split_ifs with hle
          · exact ⟨by linarith [ht_e.1], by linarith⟩
          · exact ⟨by linarith, by linarith [ht_e.2]⟩
        have ht'_ab : t' ∈ Set.Icc a b :=
          ⟨by linarith [hs₀_bounds.1, ht'_Ioo.1], by linarith [hs₁_bounds.2, ht'_Ioo.2]⟩
        have hdist_t' : dist t' t_e < δ_γ := by
          rw [Real.dist_eq]
          dsimp only [t']
          split_ifs
          · rw [add_sub_cancel_left, abs_of_pos hη_pos]; exact hη_lt_δ
          · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη_pos]; exact hη_lt_δ
        have hdist_γ : dist (γ t') (γ t_e) < r_U := hCont_δ t' ht'_ab hdist_t'
        have hdist_sh : dist ((γ t').1 - (k : ℝ), (γ t').2 - (n : ℝ))
            ((γ t_e).1 - (k : ℝ), (γ t_e).2 - (n : ℝ)) < r_U := by
          have heq : dist ((γ t').1 - (k : ℝ), (γ t').2 - (n : ℝ))
              ((γ t_e).1 - (k : ℝ), (γ t_e).2 - (n : ℝ)) = dist (γ t') (γ t_e) := by
            simp only [Prod.dist_eq, Real.dist_eq]
            congr 1 <;> congr 1 <;> ring
          rwa [heq]
        exact hAvoid_Ioo t' ht'_Ioo k n (hball_U hdist_sh)
      have hΨ_id_Icc : ∀ t ∈ Set.Icc s₀ s₁, Ψ (γ t) = γ t :=
        fun t ht => hΨ_out (γ t) (hAvoid_Icc t ht)
      intro α hα
      have hs_mem : (1 - α) * s₀ + α * s₁ ∈ Set.Icc s₀ s₁ :=
        ⟨by nlinarith [hα.1, hα.2], by nlinarith [hα.1, hα.2]⟩
      change Ψ (γ ((1 - α) * s₀ + α * s₁)) = (1 - α) • Ψ (γ s₀) + α • Ψ (γ s₁)
      rw [hΨ_id_Icc _ hs_mem, hΨ_id_Icc s₀ ⟨le_rfl, le_of_lt hs₀_lt_s₁⟩,
          hΨ_id_Icc s₁ ⟨le_of_lt hs₀_lt_s₁, le_rfl⟩]
      exact hγ_aff_s α hα

  exact ⟨Ψ, Ψ_inv, ⟨hEquivBij, hIsoToId, hPA_pres⟩, hΨ_on_K, hΨ_out⟩

