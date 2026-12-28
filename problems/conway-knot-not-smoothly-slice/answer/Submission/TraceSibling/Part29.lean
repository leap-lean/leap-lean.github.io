import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part28

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem blue_miter_swept_torus_avoidance : ∀ u ∈ Set.Icc (0 : ℝ) (5 / 16384),
      Disjoint
        (plPolyImage (miterOffsetVerts u) ∪
          ⋃ k : Fin (miterOffsetVerts u).length, cornerTri (miterOffsetVerts u) (1 / 65536 : ℝ) k)
        rbgTorus3 :=
by
  have hGetEq : ∀ (M : List R3) (a b : ℕ) (ha : a < M.length) (hb : b < M.length),
      a = b → M[a]'ha = M[b]'hb := by
    intro M a b ha hb hab
    subst hab
    rfl
  have hGetD : ∀ {α : Type} (M : List α) (idx : ℕ) (d : α) (h : idx < M.length),
      M.getD idx d = M[idx]'h := by
    intro α M idx d h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  have hBs0 : ∀ p : BsPt3, (bsScaleToR3 1073741824 p) 0 = (p.1 : ℝ) / 1073741824 := by
    intro p; simp [bsScaleToR3, BraidClosure.mkR3]
  have hBs1 : ∀ p : BsPt3, (bsScaleToR3 1073741824 p) 1 = (p.2.1 : ℝ) / 1073741824 := by
    intro p; simp [bsScaleToR3, BraidClosure.mkR3]
  have hBs2 : ∀ p : BsPt3, (bsScaleToR3 1073741824 p) 2 = (p.2.2 : ℝ) / 1073741824 := by
    intro p; simp [bsScaleToR3, BraidClosure.mkR3]
  have hAvoidBridge : ∀ (pts : List BsPt3),
      f10mAvoidsTorusZ pts = true →
      ∃ C : Set R3,
        Convex ℝ C ∧
        Disjoint C rbgTorus3 ∧
        ∀ p ∈ pts, bsScaleToR3 1073741824 p ∈ C := by
    intro pts h
    unfold f10mAvoidsTorusZ at h
    dsimp only at h
    simp only [Bool.or_eq_true] at h
    rcases h with h123 | h4
    · rcases h123 with h12 | h3
      · rcases h12 with h1 | h2
        · refine ⟨{x : R3 | (1 / 16 : ℝ) < x 2}, ?_, ?_, ?_⟩
          · intro x hx y hy a b ha hb hab
            change (1 / 16 : ℝ) < (a • x + b • y) 2
            have hx' : (1 / 16 : ℝ) < x 2 := hx
            have hy' : (1 / 16 : ℝ) < y 2 := hy
            have hcoord : (a • x + b • y) 2 = a * x 2 + b * y 2 := by simp
            rw [hcoord]
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · nlinarith
            · nlinarith
          · rw [Set.disjoint_left]
            intro x hxC hxT
            have hx2_gt : (1 / 16 : ℝ) < x 2 := hxC
            have hx2_le : x 2 ≤ 1 / 16 := (abs_le.mp hxT.2.2).2
            linarith
          · intro p hp
            have hpZ : (67108864 : ℤ) < p.2.2 :=
              decide_eq_true_eq.mp (List.all_eq_true.mp h1 p hp)
            have hpR : (67108864 : ℝ) < (p.2.2 : ℝ) := by exact_mod_cast hpZ
            change (1 / 16 : ℝ) < (bsScaleToR3 1073741824 p) 2
            rw [hBs2]
            linarith
        · refine ⟨{x : R3 | x 2 < -(1 / 16 : ℝ)}, ?_, ?_, ?_⟩
          · intro x hx y hy a b ha hb hab
            change (a • x + b • y) 2 < -(1 / 16 : ℝ)
            have hx' : x 2 < -(1 / 16 : ℝ) := hx
            have hy' : y 2 < -(1 / 16 : ℝ) := hy
            have hcoord : (a • x + b • y) 2 = a * x 2 + b * y 2 := by simp
            rw [hcoord]
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · nlinarith
            · nlinarith
          · rw [Set.disjoint_left]
            intro x hxC hxT
            have hx2_lt : x 2 < -(1 / 16 : ℝ) := hxC
            have hx2_ge : -(1 / 16 : ℝ) ≤ x 2 := (abs_le.mp hxT.2.2).1
            linarith
          · intro p hp
            have hpZ : p.2.2 < (-67108864 : ℤ) :=
              decide_eq_true_eq.mp (List.all_eq_true.mp h2 p hp)
            have hpR : (p.2.2 : ℝ) < -67108864 := by exact_mod_cast hpZ
            change (bsScaleToR3 1073741824 p) 2 < -(1 / 16 : ℝ)
            rw [hBs2]
            linarith
      · refine ⟨{x : R3 | x 0 < -(9 / 8 : ℝ)}, ?_, ?_, ?_⟩
        · intro x hx y hy a b ha hb hab
          change (a • x + b • y) 0 < -(9 / 8 : ℝ)
          have hx' : x 0 < -(9 / 8 : ℝ) := hx
          have hy' : y 0 < -(9 / 8 : ℝ) := hy
          have hcoord : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
          rw [hcoord]
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · nlinarith
          · nlinarith
        · rw [Set.disjoint_left]
          intro x hxC hxT
          have hx0_lt : x 0 < -(9 / 8 : ℝ) := hxC
          have hxT_hi : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := hxT.2.1
          have hprod : 0 < (x 0 + 9 / 8) * (x 0 - 9 / 8) :=
            mul_pos_of_neg_of_neg (by linarith) (by linarith)
          have hsq1 : 0 ≤ (x 1) ^ 2 := sq_nonneg (x 1)
          have hid : (x 0 + 9 / 8) * (x 0 - 9 / 8) = (x 0) ^ 2 - (9 / 8 : ℝ) ^ 2 := by ring
          linarith
        · intro p hp
          have hpZ : p.1 < (-1207959552 : ℤ) :=
            decide_eq_true_eq.mp (List.all_eq_true.mp h3 p hp)
          have hpR : (p.1 : ℝ) < -1207959552 := by exact_mod_cast hpZ
          change (bsScaleToR3 1073741824 p) 0 < -(9 / 8 : ℝ)
          rw [hBs0]
          linarith
    · refine ⟨{x : R3 | (x 0) ^ 2 + (x 1) ^ 2 < (7 / 8 : ℝ) ^ 2}, ?_, ?_, ?_⟩
      · intro x hx y hy a b ha hb hab
        change ((a • x + b • y) 0) ^ 2 + ((a • x + b • y) 1) ^ 2 < (7 / 8 : ℝ) ^ 2
        have hx' : (x 0) ^ 2 + (x 1) ^ 2 < (7 / 8 : ℝ) ^ 2 := hx
        have hy' : (y 0) ^ 2 + (y 1) ^ 2 < (7 / 8 : ℝ) ^ 2 := hy
        have hc0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
        have hc1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
        rw [hc0, hc1]
        have hcomb : a * ((x 0) ^ 2 + (x 1) ^ 2) + b * ((y 0) ^ 2 + (y 1) ^ 2) <
            (7 / 8 : ℝ) ^ 2 := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · nlinarith
          · nlinarith
        have hnonneg : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :=
          mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
        have hident :
            (a + b) * (a * ((x 0) ^ 2 + (x 1) ^ 2) + b * ((y 0) ^ 2 + (y 1) ^ 2)) -
              ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2) =
              a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
        rw [hab, one_mul] at hident
        linarith
      · rw [Set.disjoint_left]
        intro x hxC hxT
        have hx_lt : (x 0) ^ 2 + (x 1) ^ 2 < (7 / 8 : ℝ) ^ 2 := hxC
        have hx_ge : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := hxT.1
        linarith
      · intro p hp
        have hpZ : p.1 * p.1 + p.2.1 * p.2.1 < (939524096 : ℤ) * 939524096 :=
          decide_eq_true_eq.mp (List.all_eq_true.mp h4 p hp)
        have hpR : (p.1 : ℝ) * (p.1 : ℝ) + (p.2.1 : ℝ) * (p.2.1 : ℝ) <
            (939524096 : ℝ) * 939524096 := by exact_mod_cast hpZ
        change ((bsScaleToR3 1073741824 p) 0) ^ 2 + ((bsScaleToR3 1073741824 p) 1) ^ 2 <
          (7 / 8 : ℝ) ^ 2
        rw [hBs0, hBs1]
        have hrew : ((p.1 : ℝ) / 1073741824) ^ 2 + ((p.2.1 : ℝ) / 1073741824) ^ 2 =
            ((p.1 : ℝ) * (p.1 : ℝ) + (p.2.1 : ℝ) * (p.2.1 : ℝ)) /
              ((1073741824 : ℝ) * 1073741824) := by ring
        rw [hrew]
        linarith
  have hCert : f10mAllSweptAvoidBool = true := by decide
  have hCertPair :
      (List.range 28).all (fun i => f10mAvoidsTorusZ (f10mSweptEdgePts i)) = true ∧
      (List.range 28).all (fun k => f10mAvoidsTorusZ (f10mSweptCornerPts k)) = true := by
    simpa only [f10mAllSweptAvoidBool, Bool.and_eq_true] using hCert
  have hEdgeCert : ∀ i < 28, f10mAvoidsTorusZ (f10mSweptEdgePts i) = true := by
    intro i hi
    exact List.all_eq_true.mp hCertPair.1 i (List.mem_range.mpr hi)
  have hCornerCert : ∀ k < 28, f10mAvoidsTorusZ (f10mSweptCornerPts k) = true := by
    intro k hk
    exact List.all_eq_true.mp hCertPair.2 k (List.mem_range.mpr hk)
  have hLenQ4096 : frame10BlueVtQ4096.length = 28 := by decide
  have hLenInt5 : blueMiterInt5.length = 28 := by decide
  have hLenB : frame10BlueVtVerts.length = 28 := by
    simp [frame10BlueVtVerts, hLenQ4096]
  have hLenM : blueMiterVecs.length = 28 := by
    simp [blueMiterVecs, hLenInt5]
  have hLenQ0 : f10mQ0.length = 28 := by
    simp [f10mQ0, hLenQ4096]
  have hLenQ1 : f10mQ1.length = 28 := by
    simp [f10mQ1, List.length_zipWith, hLenQ4096, hLenInt5]
  intro u hu
  set L : List R3 := miterOffsetVerts u
  have hLenL : L.length = 28 := by
    simp [L, miterOffsetVerts, List.length_zipWith, hLenB, hLenM]
  have hL_ne : L.length ≠ 0 := by omega
  have hLenLR : (L.length : ℝ) = 28 := by exact_mod_cast hLenL
  set lam : ℝ := (16384 / 5 : ℝ) * u
  have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith [hu.1]
  have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith [hu.2]
  have h1lam0 : 0 ≤ 1 - lam := by linarith
  have hlam_sum : (1 - lam) + lam = 1 := by ring
  have hu_eq : u = lam * (5 / 16384 : ℝ) := by dsimp [lam]; ring
  set ε₀ : ℝ := 1 / 65536
  have hVertInterp : ∀ (i : ℕ) (hi : i < 28),
      L[i]'(by rw [hLenL]; exact hi) =
        (1 - lam) • bsScaleToR3 1073741824
          (f10mScalePt 65536 (f10mQ0[i]'(by rw [hLenQ0]; exact hi))) +
        lam • bsScaleToR3 1073741824
          (f10mScalePt 65536 (f10mQ1[i]'(by rw [hLenQ1]; exact hi))) := by
    intro i hi
    apply PiLp.ext
    intro c
    fin_cases c <;>
      simp [L, miterOffsetVerts, frame10BlueVtVerts, blueMiterVecs, f10mQ0, f10mQ1,
        f10mScalePt, q4096ToR3, z3ToR3, bsScaleToR3, BraidClosure.mkR3,
        List.getElem_zipWith, List.getElem_map, hu_eq] <;>
      push_cast <;> ring
  have hChordInterp : ∀ (a b : ℕ) (ha : a < 28) (hb : b < 28),
      (1 - ε₀) • L[a]'(by rw [hLenL]; exact ha) + ε₀ • L[b]'(by rw [hLenL]; exact hb) =
        (1 - lam) • bsScaleToR3 1073741824
          (f10mAddPt (f10mScalePt 65535 (f10mQ0[a]'(by rw [hLenQ0]; exact ha)))
            (f10mQ0[b]'(by rw [hLenQ0]; exact hb))) +
        lam • bsScaleToR3 1073741824
          (f10mAddPt (f10mScalePt 65535 (f10mQ1[a]'(by rw [hLenQ1]; exact ha)))
            (f10mQ1[b]'(by rw [hLenQ1]; exact hb))) := by
    intro a b ha hb
    rw [hVertInterp a ha, hVertInterp b hb]
    apply PiLp.ext
    intro c
    fin_cases c <;>
      simp [ε₀, f10mAddPt, f10mScalePt, bsScaleToR3, BraidClosure.mkR3] <;>
      push_cast <;> ring
  have hPlCurveIco : ∀ t ∈ Set.Ico (0 : ℝ) 28,
      ∃ (i : ℕ) (hi : i < 28) (α : ℝ),
        0 ≤ α ∧ α ≤ 1 ∧
        plCurve L t =
          (1 - α) • L[i]'(by rw [hLenL]; exact hi) +
          α • L[(i + 1) % 28]'(by rw [hLenL]; exact Nat.mod_lt _ (by omega)) := by
    intro t ht
    unfold plCurve
    simp only [hL_ne, ↓reduceDIte]
    set s : ℝ := t - (L.length : ℝ) * (Int.floor (t / (L.length : ℝ)) : ℝ)
    set i : ℕ := (Int.floor s).toNat
    set α : ℝ := s - (i : ℝ)
    have hfl0 : Int.floor (t / (L.length : ℝ)) = 0 := by
      rw [hLenLR, Int.floor_eq_iff]
      norm_num
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hs_eq : s = t := by
      dsimp [s]
      rw [hfl0]
      simp
    have hfl_nonneg : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht.1
    have hfl_lt28 : Int.floor t < 28 := by
      by_contra hge
      push_neg at hge
      have hgeR : (28 : ℝ) ≤ (Int.floor t : ℝ) := by exact_mod_cast hge
      linarith [Int.floor_le t, ht.2]
    have hi_int : (i : ℤ) = Int.floor t := by
      dsimp [i]
      rw [hs_eq]
      exact Int.toNat_of_nonneg hfl_nonneg
    have hi : i < 28 := by omega
    have hiR : (i : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hi_int
    have hα0 : 0 ≤ α := by
      dsimp [α]
      rw [hs_eq, hiR]
      linarith [Int.floor_le t]
    have hα1 : α ≤ 1 := by
      dsimp [α]
      rw [hs_eq, hiR]
      linarith [Int.lt_floor_add_one t]
    refine ⟨i, hi, α, hα0, hα1, ?_⟩
    change (1 - α) • L[i % L.length]'_ + α • L[(i + 1) % L.length]'_ = _
    rw [hGetEq L (i % L.length) i _ _ (by rw [hLenL]; omega),
        hGetEq L ((i + 1) % L.length) ((i + 1) % 28) _ _ (by rw [hLenL])]
  have hPlPlus : ∀ (k : ℕ) (hk : k < 28),
      plCurve L ((k : ℝ) + ε₀) =
        (1 - ε₀) • L[k]'(by rw [hLenL]; exact hk) +
        ε₀ • L[(k + 1) % 28]'(by rw [hLenL]; exact Nat.mod_lt _ (by omega)) := by
    intro k hk
    have hkR_lo : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hkR_hi : (k : ℝ) ≤ 27 := by exact_mod_cast (show k ≤ 27 by omega)
    unfold plCurve
    simp only [hL_ne, ↓reduceDIte]
    set s : ℝ := (k : ℝ) + ε₀ - (L.length : ℝ) * (Int.floor (((k : ℝ) + ε₀) / (L.length : ℝ)) : ℝ)
    set m : ℕ := (Int.floor s).toNat
    set α : ℝ := s - (m : ℝ)
    have hfl0 : Int.floor (((k : ℝ) + ε₀) / (L.length : ℝ)) = 0 := by
      rw [hLenLR, Int.floor_eq_iff]
      dsimp [ε₀]
      norm_num
      exact ⟨by linarith, by linarith⟩
    have hs_eq : s = (k : ℝ) + ε₀ := by
      dsimp [s]
      rw [hfl0]
      simp
    have hfl_s : Int.floor s = (k : ℤ) := by
      rw [hs_eq, Int.floor_eq_iff]
      push_cast
      dsimp [ε₀]
      exact ⟨by linarith, by linarith⟩
    have hm : m = k := by
      dsimp [m]
      rw [hfl_s]
      omega
    have hα : α = ε₀ := by
      dsimp [α]
      rw [hs_eq, hm]
      ring
    change (1 - α) • L[m % L.length]'_ + α • L[(m + 1) % L.length]'_ = _
    rw [hα,
        hGetEq L (m % L.length) k _ _ (by rw [hm, hLenL]; omega),
        hGetEq L ((m + 1) % L.length) ((k + 1) % 28) _ _ (by rw [hm, hLenL])]
  have hPlMinus : ∀ (k : ℕ) (hk : k < 28),
      plCurve L ((k : ℝ) - ε₀) =
        (1 - ε₀) • L[k]'(by rw [hLenL]; exact hk) +
        ε₀ • L[(k + 27) % 28]'(by rw [hLenL]; exact Nat.mod_lt _ (by omega)) := by
    intro k hk
    unfold plCurve
    simp only [hL_ne, ↓reduceDIte]
    set s : ℝ := (k : ℝ) - ε₀ - (L.length : ℝ) * (Int.floor (((k : ℝ) - ε₀) / (L.length : ℝ)) : ℝ)
    set m : ℕ := (Int.floor s).toNat
    set α : ℝ := s - (m : ℝ)
    change (1 - α) • L[m % L.length]'_ + α • L[(m + 1) % L.length]'_ = _
    by_cases hk0 : k = 0
    · have hfl_div : Int.floor (((k : ℝ) - ε₀) / (L.length : ℝ)) = -1 := by
        rw [hk0, hLenLR, Int.floor_eq_iff]
        dsimp [ε₀]
        norm_num
      have hs_eq : s = 28 - ε₀ := by
        dsimp [s]
        rw [hfl_div, hk0, hLenLR]
        norm_num
      have hfl_s : Int.floor s = 27 := by
        rw [hs_eq, Int.floor_eq_iff]
        dsimp [ε₀]
        norm_num
      have hm : m = 27 := by
        dsimp [m]
        rw [hfl_s]
        rfl
      have hα : α = 1 - ε₀ := by
        dsimp [α]
        rw [hs_eq, hm]
        norm_num
      rw [hα,
          hGetEq L (m % L.length) ((k + 27) % 28) _ _ (by rw [hm, hk0, hLenL]),
          hGetEq L ((m + 1) % L.length) k _ _ (by rw [hm, hk0, hLenL]),
          show 1 - (1 - ε₀) = ε₀ by ring,
          add_comm]
    · have hk1 : 1 ≤ k := by omega
      have hkR_lo : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hkR_hi : (k : ℝ) ≤ 27 := by exact_mod_cast (show k ≤ 27 by omega)
      have hfl_div : Int.floor (((k : ℝ) - ε₀) / (L.length : ℝ)) = 0 := by
        rw [hLenLR, Int.floor_eq_iff]
        dsimp [ε₀]
        norm_num
        exact ⟨by linarith, by linarith⟩
      have hs_eq : s = (k : ℝ) - ε₀ := by
        dsimp [s]
        rw [hfl_div]
        simp
      have hfl_s : Int.floor s = (k : ℤ) - 1 := by
        rw [hs_eq, Int.floor_eq_iff]
        push_cast
        dsimp [ε₀]
        exact ⟨by linarith, by linarith⟩
      have hm : m = k - 1 := by
        dsimp [m]
        rw [hfl_s]
        omega
      have hmR : (m : ℝ) = (k : ℝ) - 1 := by
        rw [hm, Nat.cast_sub hk1]
        norm_num
      have hα : α = 1 - ε₀ := by
        dsimp [α]
        rw [hs_eq, hmR]
        ring
      rw [hα,
          hGetEq L (m % L.length) ((k + 27) % 28) _ _ (by rw [hm, hLenL]; omega),
          hGetEq L ((m + 1) % L.length) k _ _ (by rw [hm, hLenL]; omega),
          show 1 - (1 - ε₀) = ε₀ by ring,
          add_comm]
  have hPolyDisj : Disjoint (plPolyImage L) rbgTorus3 := by
    rw [Set.disjoint_left]
    rintro x ⟨t, ht_raw, rfl⟩
    rw [hLenLR] at ht_raw
    obtain ⟨i, hi, α, hα0, hα1, hPlEq⟩ := hPlCurveIco t ht_raw
    obtain ⟨C, hConv, hDisj, hPts⟩ := hAvoidBridge (f10mSweptEdgePts i) (hEdgeCert i hi)
    have hj : (i + 1) % 28 < 28 := Nat.mod_lt _ (by omega)
    have hp0 := hPts _ (.head _)
    have hp1 := hPts _ (.tail _ (.head _))
    have hp2 := hPts _ (.tail _ (.tail _ (.head _)))
    have hp3 := hPts _ (.tail _ (.tail _ (.tail _ (.head _))))
    rw [Nat.mod_eq_of_lt hi, hGetD f10mQ0 i (0, 0, 0) (by rw [hLenQ0]; exact hi)] at hp0
    rw [hGetD f10mQ0 ((i + 1) % 28) (0, 0, 0) (by rw [hLenQ0]; exact hj)] at hp1
    rw [Nat.mod_eq_of_lt hi, hGetD f10mQ1 i (0, 0, 0) (by rw [hLenQ1]; exact hi)] at hp2
    rw [hGetD f10mQ1 ((i + 1) % 28) (0, 0, 0) (by rw [hLenQ1]; exact hj)] at hp3
    have hLi : L[i]'(by rw [hLenL]; exact hi) ∈ C := by
      rw [hVertInterp i hi]
      exact hConv hp0 hp2 h1lam0 hlam0 hlam_sum
    have hLj : L[(i + 1) % 28]'(by rw [hLenL]; exact hj) ∈ C := by
      rw [hVertInterp ((i + 1) % 28) hj]
      exact hConv hp1 hp3 h1lam0 hlam0 hlam_sum
    have hxC : plCurve L t ∈ C := by
      rw [hPlEq]
      exact hConv hLi hLj (by linarith) hα0 (by ring)
    exact Set.disjoint_left.mp hDisj hxC
  have hCornerDisj : ∀ k : Fin L.length, Disjoint (cornerTri L ε₀ k) rbgTorus3 := by
    intro k
    have hk : k.val < 28 := by rw [← hLenL]; exact k.isLt
    have hkp : (k.val + 27) % 28 < 28 := Nat.mod_lt _ (by omega)
    have hkn : (k.val + 1) % 28 < 28 := Nat.mod_lt _ (by omega)
    obtain ⟨C, hConv, hDisj, hPts⟩ :=
      hAvoidBridge (f10mSweptCornerPts k.val) (hCornerCert k.val hk)
    have hp0 := hPts _ (.head _)
    have hp1 := hPts _ (.tail _ (.head _))
    have hp2 := hPts _ (.tail _ (.tail _ (.head _)))
    have hp3 := hPts _ (.tail _ (.tail _ (.tail _ (.head _))))
    have hp4 := hPts _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    have hp5 := hPts _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    rw [Nat.mod_eq_of_lt hk,
        hGetD f10mQ0 k.val (0, 0, 0) (by rw [hLenQ0]; exact hk),
        hGetD f10mQ0 ((k.val + 27) % 28) (0, 0, 0) (by rw [hLenQ0]; exact hkp)] at hp0
    rw [Nat.mod_eq_of_lt hk,
        hGetD f10mQ0 k.val (0, 0, 0) (by rw [hLenQ0]; exact hk)] at hp1
    rw [Nat.mod_eq_of_lt hk,
        hGetD f10mQ0 k.val (0, 0, 0) (by rw [hLenQ0]; exact hk),
        hGetD f10mQ0 ((k.val + 1) % 28) (0, 0, 0) (by rw [hLenQ0]; exact hkn)] at hp2
    rw [Nat.mod_eq_of_lt hk,
        hGetD f10mQ1 k.val (0, 0, 0) (by rw [hLenQ1]; exact hk),
        hGetD f10mQ1 ((k.val + 27) % 28) (0, 0, 0) (by rw [hLenQ1]; exact hkp)] at hp3
    rw [Nat.mod_eq_of_lt hk,
        hGetD f10mQ1 k.val (0, 0, 0) (by rw [hLenQ1]; exact hk)] at hp4
    rw [Nat.mod_eq_of_lt hk,
        hGetD f10mQ1 k.val (0, 0, 0) (by rw [hLenQ1]; exact hk),
        hGetD f10mQ1 ((k.val + 1) % 28) (0, 0, 0) (by rw [hLenQ1]; exact hkn)] at hp5
    have hGenMinus : plCurve L ((k.val : ℝ) - ε₀) ∈ C := by
      rw [hPlMinus k.val hk, hChordInterp k.val ((k.val + 27) % 28) hk hkp]
      exact hConv hp0 hp3 h1lam0 hlam0 hlam_sum
    have hGenVert : L[k.val]'k.isLt ∈ C := by
      rw [hVertInterp k.val hk]
      exact hConv hp1 hp4 h1lam0 hlam0 hlam_sum
    have hGenPlus : plCurve L ((k.val : ℝ) + ε₀) ∈ C := by
      rw [hPlPlus k.val hk, hChordInterp k.val ((k.val + 1) % 28) hk hkn]
      exact hConv hp2 hp5 h1lam0 hlam0 hlam_sum
    have hSub : cornerTri L ε₀ k ⊆ C := by
      unfold cornerTri
      apply convexHull_min _ hConv
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hGenMinus
      · exact hGenVert
      · exact hGenPlus
    exact Disjoint.mono_left hSub hDisj
  exact Set.disjoint_union_left.mpr ⟨hPolyDisj, Set.disjoint_iUnion_left.mpr hCornerDisj⟩


theorem blue_miter_cross_pos_and_two_edge_disjoint (B_vt : Knot) (W_miter : ℝ → R3)
    (hLenB : frame10BlueVtVerts.length = 28)
    (hLenM : blueMiterVecs.length = 28)
    (hStrip : ∀ (k : ℤ) (θ : ℝ),
      let s : ℝ := 28 * θ / (2 * Real.pi)
      s ∈ Set.Icc ((k : ℝ) - 1 + 1 / 65536) ((k : ℝ) + 1 - 1 / 65536) →
      let u_k : ℝ := s - (k : ℝ)
      let idx : ℕ := (k % 28).toNat
      let v_prev : R3 := frame10BlueVtVerts[(idx + 27) % 28]'(by rw [hLenB]; exact Nat.mod_lt _ (by omega))
      let v_curr : R3 := frame10BlueVtVerts[idx % 28]'(by rw [hLenB]; exact Nat.mod_lt _ (by omega))
      let v_next : R3 := frame10BlueVtVerts[(idx + 1) % 28]'(by rw [hLenB]; exact Nat.mod_lt _ (by omega))
      let d_in : R3 := v_curr - v_prev
      let d_out : R3 := v_next - v_curr
      let w_prev : R3 := blueMiterVecs[(idx + 27) % 28]'(by rw [hLenM]; exact Nat.mod_lt _ (by omega))
      let w_curr : R3 := blueMiterVecs[idx % 28]'(by rw [hLenM]; exact Nat.mod_lt _ (by omega))
      let w_next : R3 := blueMiterVecs[(idx + 1) % 28]'(by rw [hLenM]; exact Nat.mod_lt _ (by omega))
      (∃ α ∈ Set.Icc (0 : ℝ) 1,
        deriv B_vt.curve θ = (28 / (2 * Real.pi)) • ((1 - α) • d_in + α • d_out) ∧
        (u_k ≤ -(1 / 65536 : ℝ) → α = 0) ∧
        ((1 / 65536 : ℝ) ≤ u_k → α = 1)) ∧
      W_miter θ ∈ convexHull ℝ ({w_prev, w_curr, w_next} : Set R3) ∧
      (u_k ≤ -(1 / 65536 : ℝ) → W_miter θ ∈ segment ℝ w_prev w_curr) ∧
      ((1 / 65536 : ℝ) ≤ u_k → W_miter θ ∈ segment ℝ w_curr w_next) ∧
      (|u_k| ≤ 1 / 4 →
        W_miter θ ∈ convexHull ℝ
          ({(3 / 4 : ℝ) • w_curr + (1 / 4 : ℝ) • w_prev,
            w_curr,
            (3 / 4 : ℝ) • w_curr + (1 / 4 : ℝ) • w_next} : Set R3))) :
    (∀ θ : ℝ, 0 < (deriv B_vt.curve θ) 0 * (W_miter θ) 1 - (deriv B_vt.curve θ) 1 * (W_miter θ) 0) ∧
    (∀ u ∈ Set.Ioc (0 : ℝ) (5 / 16384),
      ∀ (k : ℤ) (θ₁ θ₂ : ℝ),
        28 * θ₁ / (2 * Real.pi) ∈ Set.Icc ((k : ℝ) - 1 + 1 / 65536) ((k : ℝ) + 1 - 1 / 65536) →
        28 * θ₂ / (2 * Real.pi) ∈ Set.Icc ((k : ℝ) - 1 + 1 / 65536) ((k : ℝ) + 1 - 1 / 65536) →
        B_vt.curve θ₁ + u • W_miter θ₁ ≠ B_vt.curve θ₂) :=
by
  let linForm : ℝ → ℝ → ℝ → R3 → ℝ :=
    fun c₀ c₁ c₂ x => c₀ * x 0 + c₁ * x 1 + c₂ * x 2
  let det2 : R3 → R3 → ℝ :=
    fun x y => x 0 * y 1 - x 1 * y 0
  have hLinAdd : ∀ (c₀ c₁ c₂ : ℝ) (x y : R3),
      linForm c₀ c₁ c₂ (x + y) = linForm c₀ c₁ c₂ x + linForm c₀ c₁ c₂ y := by
    intro c₀ c₁ c₂ x y
    dsimp [linForm]
    ring
  have hLinSub : ∀ (c₀ c₁ c₂ : ℝ) (x y : R3),
      linForm c₀ c₁ c₂ (x - y) = linForm c₀ c₁ c₂ x - linForm c₀ c₁ c₂ y := by
    intro c₀ c₁ c₂ x y
    dsimp [linForm]
    ring
  have hLinSmul : ∀ (c₀ c₁ c₂ r : ℝ) (x : R3),
      linForm c₀ c₁ c₂ (r • x) = r * linForm c₀ c₁ c₂ x := by
    intro c₀ c₁ c₂ r x
    dsimp [linForm]
    ring
  have hLinNeg : ∀ (c₀ c₁ c₂ : ℝ) (x : R3),
      linForm c₀ c₁ c₂ (-x) = -linForm c₀ c₁ c₂ x := by
    intro c₀ c₁ c₂ x
    rw [← neg_one_smul ℝ x, hLinSmul]
    ring
  have hLinMap : ∀ c₀ c₁ c₂ : ℝ, IsLinearMap ℝ (linForm c₀ c₁ c₂) := by
    intro c₀ c₁ c₂
    exact ⟨hLinAdd c₀ c₁ c₂, hLinSmul c₀ c₁ c₂⟩
  have hDet2Left : ∀ x y : R3, det2 x y = linForm (y 1) (-y 0) 0 x := by
    intro x y
    dsimp [det2, linForm]
    ring
  have hDet2Right : ∀ d y : R3, det2 d y = linForm (-d 1) (d 0) 0 y := by
    intro d y
    dsimp [det2, linForm]
    ring
  have hDet2Comb : ∀ (r α : ℝ) (d₁ d₂ y : R3),
      det2 (r • ((1 - α) • d₁ + α • d₂)) y = r * ((1 - α) * det2 d₁ y + α * det2 d₂ y) := by
    intro r α d₁ d₂ y
    dsimp [det2]
    ring
  have hDet2Self : ∀ (r : ℝ) (w : R3), det2 (r • w) w = 0 := by
    intro r w
    dsimp [det2]
    ring
  have hDet2NegSelf : ∀ (r : ℝ) (w : R3), det2 (-(r • w)) w = 0 := by
    intro r w
    rw [← neg_one_smul ℝ (r • w), smul_smul]
    exact hDet2Self _ w
  have hDiffB : Differentiable ℝ B_vt.curve := B_vt.smooth.differentiable (by decide)
  have hCoordDeriv : ∀ (j : Fin 3) (τ : ℝ),
      HasDerivAt (fun t => (B_vt.curve t) j) ((deriv B_vt.curve τ) j) τ := by
    intro j τ
    change HasDerivAt ((inscribedProjR3 j) ∘ B_vt.curve)
      (inscribedProjR3 j (deriv B_vt.curve τ)) τ
    exact HasFDerivAt.comp_hasDerivAt τ (inscribedProjR3 j).hasFDerivAt (hDiffB τ).hasDerivAt
  have hLinDeriv : ∀ (c₀ c₁ c₂ τ : ℝ),
      HasDerivAt (fun t => linForm c₀ c₁ c₂ (B_vt.curve t))
        (linForm c₀ c₁ c₂ (deriv B_vt.curve τ)) τ := by
    intro c₀ c₁ c₂ τ
    dsimp [linForm]
    exact (((hCoordDeriv 0 τ).const_mul c₀).add ((hCoordDeriv 1 τ).const_mul c₁)).add
      ((hCoordDeriv 2 τ).const_mul c₂)
  have hMVT : ∀ (c₀ c₁ c₂ a b : ℝ), a < b →
      ∃ ξ ∈ Set.Ioo a b,
        linForm c₀ c₁ c₂ (B_vt.curve b - B_vt.curve a) =
          (b - a) * linForm c₀ c₁ c₂ (deriv B_vt.curve ξ) := by
    intro c₀ c₁ c₂ a b hab
    let f : ℝ → ℝ := fun t => linForm c₀ c₁ c₂ (B_vt.curve t)
    let f' : ℝ → ℝ := fun t => linForm c₀ c₁ c₂ (deriv B_vt.curve t)
    have hfCont : Continuous f :=
      continuous_iff_continuousAt.mpr (fun τ => (hLinDeriv c₀ c₁ c₂ τ).continuousAt)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' hab hfCont.continuousOn
      (fun τ _ => hLinDeriv c₀ c₁ c₂ τ)
    refine ⟨ξ, hξ_mem, ?_⟩
    have hba_ne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    have hmul : (b - a) * f' ξ = f b - f a := by
      rw [hξ_eq]
      field_simp [hba_ne]
    dsimp [f, f'] at hmul
    rw [hLinSub]
    exact hmul.symm
  let zSub : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) :=
    fun p q => (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2)
  let zDet2 : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℤ :=
    fun d m => d.1 * m.2.1 - d.2.1 * m.1
  let zDot3 : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℤ :=
    fun w v => w.1 * v.1 + w.2.1 * v.2.1 + w.2.2 * v.2.2
  let zComb31 : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) :=
    fun a b => (3 * a.1 + b.1, 3 * a.2.1 + b.2.1, 3 * a.2.2 + b.2.2)
  have hVertGet : ∀ (j : ℕ) (hjB : j < frame10BlueVtVerts.length)
      (hjQ : j < frame10BlueVtQ4096.length),
      frame10BlueVtVerts[j]'hjB = q4096ToR3 (frame10BlueVtQ4096[j]'hjQ) := by
    intro j hjB hjQ
    simp [frame10BlueVtVerts, List.getElem_map]
  have hMiterGet : ∀ (j : ℕ) (hjM : j < blueMiterVecs.length)
      (hjI : j < blueMiterInt5.length),
      blueMiterVecs[j]'hjM = (1 / 5 : ℝ) • z3ToR3 (blueMiterInt5[j]'hjI) := by
    intro j hjM hjI
    simp [blueMiterVecs, List.getElem_map]
  have hQ4096Coord : ∀ q : ℤ × ℤ × ℤ,
      (q4096ToR3 q) 0 = (q.1 : ℝ) / 4096 ∧
      (q4096ToR3 q) 1 = (q.2.1 : ℝ) / 4096 ∧
      (q4096ToR3 q) 2 = (q.2.2 : ℝ) / 4096 := by
    intro q
    refine ⟨?_, ?_, ?_⟩ <;> simp [q4096ToR3, BraidClosure.mkR3]
  have hZ3Coord : ∀ m : ℤ × ℤ × ℤ,
      (z3ToR3 m) 0 = (m.1 : ℝ) ∧
      (z3ToR3 m) 1 = (m.2.1 : ℝ) ∧
      (z3ToR3 m) 2 = (m.2.2 : ℝ) := by
    intro m
    refine ⟨?_, ?_, ?_⟩ <;> simp [z3ToR3, BraidClosure.mkR3]
  have hScaleDet2 : ∀ (q₁ q₂ m : ℤ × ℤ × ℤ),
      det2 (q4096ToR3 q₂ - q4096ToR3 q₁) ((1 / 5 : ℝ) • z3ToR3 m) =
        (zDet2 (zSub q₂ q₁) m : ℝ) / 20480 := by
    intro q₁ q₂ m
    rcases hQ4096Coord q₁ with ⟨hq₁0, hq₁1, _⟩
    rcases hQ4096Coord q₂ with ⟨hq₂0, hq₂1, _⟩
    rcases hZ3Coord m with ⟨hm0, hm1, _⟩
    dsimp [det2, zDet2, zSub]
    rw [hq₁0, hq₁1, hq₂0, hq₂1, hm0, hm1]
    push_cast
    ring
  have hScaleDet2Comb : ∀ (q₁ q₂ ma mb : ℤ × ℤ × ℤ),
      det2 (q4096ToR3 q₂ - q4096ToR3 q₁)
        ((3 / 4 : ℝ) • ((1 / 5 : ℝ) • z3ToR3 ma) + (1 / 4 : ℝ) • ((1 / 5 : ℝ) • z3ToR3 mb)) =
        (zDet2 (zSub q₂ q₁) (zComb31 ma mb) : ℝ) / 81920 := by
    intro q₁ q₂ ma mb
    rcases hQ4096Coord q₁ with ⟨hq₁0, hq₁1, _⟩
    rcases hQ4096Coord q₂ with ⟨hq₂0, hq₂1, _⟩
    rcases hZ3Coord ma with ⟨hma0, hma1, _⟩
    rcases hZ3Coord mb with ⟨hmb0, hmb1, _⟩
    dsimp [det2, zDet2, zSub, zComb31]
    rw [hq₁0, hq₁1, hq₂0, hq₂1, hma0, hma1, hmb0, hmb1]
    push_cast
    ring
  have hScaleDotEdge : ∀ (w q₁ q₂ : ℤ × ℤ × ℤ),
      linForm (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) (q4096ToR3 q₂ - q4096ToR3 q₁) =
        (zDot3 w (zSub q₂ q₁) : ℝ) / 4096 := by
    intro w q₁ q₂
    rcases hQ4096Coord q₁ with ⟨hq₁0, hq₁1, hq₁2⟩
    rcases hQ4096Coord q₂ with ⟨hq₂0, hq₂1, hq₂2⟩
    dsimp [linForm, zDot3, zSub]
    rw [hq₁0, hq₁1, hq₁2, hq₂0, hq₂1, hq₂2]
    push_cast
    ring
  have hScaleDotMiter : ∀ (w m : ℤ × ℤ × ℤ),
      linForm (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) ((1 / 5 : ℝ) • z3ToR3 m) =
        (zDot3 w m : ℝ) / 5 := by
    intro w m
    rcases hZ3Coord m with ⟨hm0, hm1, hm2⟩
    dsimp [linForm, zDot3]
    rw [hm0, hm1, hm2]
    push_cast
    ring
  have hSegPos : ∀ (t a b : R3), 0 < det2 t a → 0 < det2 t b →
      ∀ y ∈ segment ℝ a b, 0 < det2 t y := by
    intro t a b ha hb y hy
    have hConv : Convex ℝ {z : R3 | 0 < linForm (-t 1) (t 0) 0 z} :=
      convex_halfSpace_gt (hLinMap (-t 1) (t 0) 0) 0
    have ha' : a ∈ {z : R3 | 0 < linForm (-t 1) (t 0) 0 z} := by
      change 0 < linForm (-t 1) (t 0) 0 a
      rw [← hDet2Right]
      exact ha
    have hb' : b ∈ {z : R3 | 0 < linForm (-t 1) (t 0) 0 z} := by
      change 0 < linForm (-t 1) (t 0) 0 b
      rw [← hDet2Right]
      exact hb
    have hy' : 0 < linForm (-t 1) (t 0) 0 y := hConv.segment_subset ha' hb' hy
    rw [← hDet2Right] at hy'
    exact hy'
  have hHull3Pos : ∀ (t g₁ g₂ g₃ : R3),
      0 < det2 t g₁ → 0 < det2 t g₂ → 0 < det2 t g₃ →
      ∀ y ∈ convexHull ℝ ({g₁, g₂, g₃} : Set R3), 0 < det2 t y := by
    intro t g₁ g₂ g₃ h₁ h₂ h₃ y hy
    have hConv : Convex ℝ {z : R3 | 0 < linForm (-t 1) (t 0) 0 z} :=
      convex_halfSpace_gt (hLinMap (-t 1) (t 0) 0) 0
    have hSub : convexHull ℝ ({g₁, g₂, g₃} : Set R3) ⊆
        {z : R3 | 0 < linForm (-t 1) (t 0) 0 z} := by
      apply convexHull_min _ hConv
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · change 0 < linForm (-t 1) (t 0) 0 _
        rw [← hDet2Right]; exact h₁
      · change 0 < linForm (-t 1) (t 0) 0 _
        rw [← hDet2Right]; exact h₂
      · change 0 < linForm (-t 1) (t 0) 0 _
        rw [← hDet2Right]; exact h₃
    have hy' : 0 < linForm (-t 1) (t 0) 0 y := hSub hy
    rw [← hDet2Right] at hy'
    exact hy'
  have hHull3AbsLe : ∀ (c₀ c₁ c₂ M : ℝ) (g₁ g₂ g₃ : R3),
      |linForm c₀ c₁ c₂ g₁| ≤ M →
      |linForm c₀ c₁ c₂ g₂| ≤ M →
      |linForm c₀ c₁ c₂ g₃| ≤ M →
      ∀ y ∈ convexHull ℝ ({g₁, g₂, g₃} : Set R3), |linForm c₀ c₁ c₂ y| ≤ M := by
    intro c₀ c₁ c₂ M g₁ g₂ g₃ h₁ h₂ h₃ y hy
    have hConv : Convex ℝ ({z : R3 | -M ≤ linForm c₀ c₁ c₂ z} ∩
        {z : R3 | linForm c₀ c₁ c₂ z ≤ M}) :=
      (convex_halfSpace_ge (hLinMap c₀ c₁ c₂) (-M)).inter
        (convex_halfSpace_le (hLinMap c₀ c₁ c₂) M)
    have hSub : convexHull ℝ ({g₁, g₂, g₃} : Set R3) ⊆
        {z : R3 | -M ≤ linForm c₀ c₁ c₂ z} ∩ {z : R3 | linForm c₀ c₁ c₂ z ≤ M} := by
      apply convexHull_min _ hConv
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact abs_le.mp h₁
      · exact abs_le.mp h₂
      · exact abs_le.mp h₃
    exact abs_le.mpr (hSub hy)
  let bank2Edge : List (ℤ × ℤ × ℤ) := [(0, 0, 1), (1, -5, 0), (-4, 5, -1), (1, -1, 1)]
  have hCert : ∀ i : Fin 28,
      let ip : ℕ := (i.val + 27) % 28
      let ic : ℕ := i.val % 28
      let inxt : ℕ := (i.val + 1) % 28
      let q_prev := frame10BlueVtQ4096[ip]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
      let q_curr := frame10BlueVtQ4096[ic]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
      let q_next := frame10BlueVtQ4096[inxt]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
      let din := zSub q_curr q_prev
      let dout := zSub q_next q_curr
      let mp := blueMiterInt5[ip]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
      let mc := blueMiterInt5[ic]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
      let mn := blueMiterInt5[inxt]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
      0 < zDet2 din mp ∧ 0 < zDet2 din mc ∧
      0 < zDet2 dout mc ∧ 0 < zDet2 dout mn ∧
      0 < zDet2 din (zComb31 mc mp) ∧ 0 < zDet2 din (zComb31 mc mn) ∧
      0 < zDet2 dout (zComb31 mc mp) ∧ 0 < zDet2 dout (zComb31 mc mn) ∧
      (∃ w ∈ bank2Edge,
        let cmin : ℤ := min (zDot3 w din) (zDot3 w dout)
        let mmax : ℤ := max |zDot3 w mp| (max |zDot3 w mc| |zDot3 w mn|)
        4 * mmax < 3 * cmin) := by
    dsimp only [zSub, zDet2, zDot3, zComb31, bank2Edge]
    decide
  have hIdxLt : ∀ k : ℤ, (k % 28).toNat < 28 := by
    intro k
    have h0 : 0 ≤ k % 28 := Int.emod_nonneg k (by omega)
    have h1 : k % 28 < 28 := Int.emod_lt_of_pos k (by omega)
    omega
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hScale_pos : (0 : ℝ) < 28 / (2 * Real.pi) := div_pos (by norm_num) h2pi_pos
  have hSMono : ∀ {a b : ℝ}, a < b → 28 * a / (2 * Real.pi) < 28 * b / (2 * Real.pi) := by
    intro a b hab
    have hdiff : 28 * b / (2 * Real.pi) - 28 * a / (2 * Real.pi) =
        (28 / (2 * Real.pi)) * (b - a) := by ring
    have hpos : 0 < (28 / (2 * Real.pi)) * (b - a) := mul_pos hScale_pos (sub_pos.mpr hab)
    linarith
  have hStripThreeRegimes : ∀ (k : ℤ) (θ_a θ_b : ℝ),
      28 * θ_a / (2 * Real.pi) ∈ Set.Icc ((k : ℝ) - 1 + 1 / 65536) ((k : ℝ) + 1 - 1 / 65536) →
      28 * θ_b / (2 * Real.pi) ∈ Set.Icc ((k : ℝ) - 1 + 1 / 65536) ((k : ℝ) + 1 - 1 / 65536) →
      (28 * θ_a / (2 * Real.pi) - (k : ℝ) ≤ -(1 / 65536 : ℝ) →
        28 * θ_b / (2 * Real.pi) - (k : ℝ) ≤ -(1 / 65536 : ℝ) →
        0 < det2 (deriv B_vt.curve θ_a) (W_miter θ_b)) ∧
      ((1 / 65536 : ℝ) ≤ 28 * θ_a / (2 * Real.pi) - (k : ℝ) →
        (1 / 65536 : ℝ) ≤ 28 * θ_b / (2 * Real.pi) - (k : ℝ) →
        0 < det2 (deriv B_vt.curve θ_a) (W_miter θ_b)) ∧
      (|28 * θ_b / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 4 →
        0 < det2 (deriv B_vt.curve θ_a) (W_miter θ_b)) := by
    intro k θ_a θ_b hs_a hs_b
    let idx : ℕ := (k % 28).toNat
    let ip : ℕ := (idx + 27) % 28
    let ic : ℕ := idx % 28
    let inxt : ℕ := (idx + 1) % 28
    let q_prev := frame10BlueVtQ4096[ip]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    let q_curr := frame10BlueVtQ4096[ic]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    let q_next := frame10BlueVtQ4096[inxt]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    let mp := blueMiterInt5[ip]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    let mc := blueMiterInt5[ic]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    let mn := blueMiterInt5[inxt]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    let v_prev : R3 := frame10BlueVtVerts[ip]'(by rw [hLenB]; exact Nat.mod_lt _ (by omega))
    let v_curr : R3 := frame10BlueVtVerts[ic]'(by rw [hLenB]; exact Nat.mod_lt _ (by omega))
    let v_next : R3 := frame10BlueVtVerts[inxt]'(by rw [hLenB]; exact Nat.mod_lt _ (by omega))
    let d_in : R3 := v_curr - v_prev
    let d_out : R3 := v_next - v_curr
    let w_prev : R3 := blueMiterVecs[ip]'(by rw [hLenM]; exact Nat.mod_lt _ (by omega))
    let w_curr : R3 := blueMiterVecs[ic]'(by rw [hLenM]; exact Nat.mod_lt _ (by omega))
    let w_next : R3 := blueMiterVecs[inxt]'(by rw [hLenM]; exact Nat.mod_lt _ (by omega))
    have hv_p : v_prev = q4096ToR3 q_prev := hVertGet ip _ _
    have hv_c : v_curr = q4096ToR3 q_curr := hVertGet ic _ _
    have hv_n : v_next = q4096ToR3 q_next := hVertGet inxt _ _
    have hw_p : w_prev = (1 / 5 : ℝ) • z3ToR3 mp := hMiterGet ip _ _
    have hw_c : w_curr = (1 / 5 : ℝ) • z3ToR3 mc := hMiterGet ic _ _
    have hw_n : w_next = (1 / 5 : ℝ) • z3ToR3 mn := hMiterGet inxt _ _
    have hC := hCert ⟨idx, hIdxLt k⟩
    dsimp only at hC
    rcases hC with ⟨hInP, hInC, hOutC, hOutN, hMidInP, hMidInN, hMidOutP, hMidOutN, _⟩
    have hDetInP : 0 < det2 d_in w_prev := by
      dsimp [d_in]; rw [hv_c, hv_p, hw_p, hScaleDet2]
      exact div_pos (by exact_mod_cast hInP) (by norm_num)
    have hDetInC : 0 < det2 d_in w_curr := by
      dsimp [d_in]; rw [hv_c, hv_p, hw_c, hScaleDet2]
      exact div_pos (by exact_mod_cast hInC) (by norm_num)
    have hDetOutC : 0 < det2 d_out w_curr := by
      dsimp [d_out]; rw [hv_n, hv_c, hw_c, hScaleDet2]
      exact div_pos (by exact_mod_cast hOutC) (by norm_num)
    have hDetOutN : 0 < det2 d_out w_next := by
      dsimp [d_out]; rw [hv_n, hv_c, hw_n, hScaleDet2]
      exact div_pos (by exact_mod_cast hOutN) (by norm_num)
    have hDetMidInP : 0 < det2 d_in ((3 / 4 : ℝ) • w_curr + (1 / 4 : ℝ) • w_prev) := by
      dsimp [d_in]; rw [hv_c, hv_p, hw_c, hw_p, hScaleDet2Comb]
      exact div_pos (by exact_mod_cast hMidInP) (by norm_num)
    have hDetMidInN : 0 < det2 d_in ((3 / 4 : ℝ) • w_curr + (1 / 4 : ℝ) • w_next) := by
      dsimp [d_in]; rw [hv_c, hv_p, hw_c, hw_n, hScaleDet2Comb]
      exact div_pos (by exact_mod_cast hMidInN) (by norm_num)
    have hDetMidOutP : 0 < det2 d_out ((3 / 4 : ℝ) • w_curr + (1 / 4 : ℝ) • w_prev) := by
      dsimp [d_out]; rw [hv_n, hv_c, hw_c, hw_p, hScaleDet2Comb]
      exact div_pos (by exact_mod_cast hMidOutP) (by norm_num)
    have hDetMidOutN : 0 < det2 d_out ((3 / 4 : ℝ) • w_curr + (1 / 4 : ℝ) • w_next) := by
      dsimp [d_out]; rw [hv_n, hv_c, hw_c, hw_n, hScaleDet2Comb]
      exact div_pos (by exact_mod_cast hMidOutN) (by norm_num)
    have hSa := hStrip k θ_a hs_a
    have hSb := hStrip k θ_b hs_b
    dsimp only at hSa hSb
    rcases hSa with ⟨⟨α, hα_mem, hDeriv_a, hα0, hα1⟩, _, _, _, _⟩
    rcases hSb with ⟨_, _, hSegIn_b, hSegOut_b, hMid_b⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hu_a hu_b
      have hα_eq : α = 0 := hα0 hu_a
      have hPos : 0 < det2 d_in (W_miter θ_b) :=
        hSegPos d_in w_prev w_curr hDetInP hDetInC (W_miter θ_b) (hSegIn_b hu_b)
      rw [hDeriv_a, hDet2Comb, hα_eq]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact mul_pos hScale_pos hPos
    · intro hu_a hu_b
      have hα_eq : α = 1 := hα1 hu_a
      have hPos : 0 < det2 d_out (W_miter θ_b) :=
        hSegPos d_out w_curr w_next hDetOutC hDetOutN (W_miter θ_b) (hSegOut_b hu_b)
      rw [hDeriv_a, hDet2Comb, hα_eq]
      simp only [sub_self, zero_mul, one_mul, zero_add]
      exact mul_pos hScale_pos hPos
    · intro hu_b
      have hW_mid := hMid_b hu_b
      have hPosIn : 0 < det2 d_in (W_miter θ_b) :=
        hHull3Pos d_in _ _ _ hDetMidInP hDetInC hDetMidInN (W_miter θ_b) hW_mid
      have hPosOut : 0 < det2 d_out (W_miter θ_b) :=
        hHull3Pos d_out _ _ _ hDetMidOutP hDetOutC hDetMidOutN (W_miter θ_b) hW_mid
      have hCombPos : 0 < (1 - α) * det2 d_in (W_miter θ_b) + α * det2 d_out (W_miter θ_b) := by
        let m_det : ℝ := min (det2 d_in (W_miter θ_b)) (det2 d_out (W_miter θ_b))
        have hm_pos : 0 < m_det := lt_min hPosIn hPosOut
        have h1 : (1 - α) * m_det ≤ (1 - α) * det2 d_in (W_miter θ_b) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hα_mem.2)
        have h2 : α * m_det ≤ α * det2 d_out (W_miter θ_b) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hα_mem.1
        have hsum : (1 - α) * m_det + α * m_det = m_det := by ring
        linarith
      rw [hDeriv_a, hDet2Comb]
      exact mul_pos hScale_pos hCombPos
  have hStripForwardSep : ∀ (u : ℝ), u ∈ Set.Ioc (0 : ℝ) (5 / 16384) →
      ∀ (k : ℤ) (θ₁ a b : ℝ),
        28 * θ₁ / (2 * Real.pi) ∈ Set.Icc ((k : ℝ) - 1 + 1 / 65536) ((k : ℝ) + 1 - 1 / 65536) →
        a < b →
        (∀ ξ ∈ Set.Ioo a b,
          28 * ξ / (2 * Real.pi) ∈ Set.Icc ((k : ℝ) - 1 + 1 / 65536) ((k : ℝ) + 1 - 1 / 65536)) →
        (3 / 16 : ℝ) ≤ (28 / (2 * Real.pi)) * (b - a) →
        ∃ c₀ c₁ c₂ : ℝ,
          |linForm c₀ c₁ c₂ (u • W_miter θ₁)| <
            linForm c₀ c₁ c₂ (B_vt.curve b - B_vt.curve a) := by
    intro u hu k θ₁ a b hs₁ hab hξ_strip hWide
    let idx : ℕ := (k % 28).toNat
    let ip : ℕ := (idx + 27) % 28
    let ic : ℕ := idx % 28
    let inxt : ℕ := (idx + 1) % 28
    let q_prev := frame10BlueVtQ4096[ip]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    let q_curr := frame10BlueVtQ4096[ic]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    let q_next := frame10BlueVtQ4096[inxt]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    let mp := blueMiterInt5[ip]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    let mc := blueMiterInt5[ic]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    let mn := blueMiterInt5[inxt]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    let v_prev : R3 := frame10BlueVtVerts[ip]'(by rw [hLenB]; exact Nat.mod_lt _ (by omega))
    let v_curr : R3 := frame10BlueVtVerts[ic]'(by rw [hLenB]; exact Nat.mod_lt _ (by omega))
    let v_next : R3 := frame10BlueVtVerts[inxt]'(by rw [hLenB]; exact Nat.mod_lt _ (by omega))
    let d_in : R3 := v_curr - v_prev
    let d_out : R3 := v_next - v_curr
    let w_prev : R3 := blueMiterVecs[ip]'(by rw [hLenM]; exact Nat.mod_lt _ (by omega))
    let w_curr : R3 := blueMiterVecs[ic]'(by rw [hLenM]; exact Nat.mod_lt _ (by omega))
    let w_next : R3 := blueMiterVecs[inxt]'(by rw [hLenM]; exact Nat.mod_lt _ (by omega))
    have hv_p : v_prev = q4096ToR3 q_prev := hVertGet ip _ _
    have hv_c : v_curr = q4096ToR3 q_curr := hVertGet ic _ _
    have hv_n : v_next = q4096ToR3 q_next := hVertGet inxt _ _
    have hw_p : w_prev = (1 / 5 : ℝ) • z3ToR3 mp := hMiterGet ip _ _
    have hw_c : w_curr = (1 / 5 : ℝ) • z3ToR3 mc := hMiterGet ic _ _
    have hw_n : w_next = (1 / 5 : ℝ) • z3ToR3 mn := hMiterGet inxt _ _
    have hC := hCert ⟨idx, hIdxLt k⟩
    dsimp only at hC
    rcases hC with ⟨_, _, _, _, _, _, _, _, w, _, hBankIneq⟩
    set cmin : ℤ := min (zDot3 w (zSub q_curr q_prev)) (zDot3 w (zSub q_next q_curr))
    set mmax : ℤ := max |zDot3 w mp| (max |zDot3 w mc| |zDot3 w mn|)
    have hmmax_nonnegZ : 0 ≤ mmax := le_trans (abs_nonneg _) (le_max_left _ _)
    have hcmin_posZ : 0 < cmin := by omega
    have hmmax_nonneg : (0 : ℝ) ≤ (mmax : ℝ) := by exact_mod_cast hmmax_nonnegZ
    have hcmin_pos : (0 : ℝ) < (cmin : ℝ) := by exact_mod_cast hcmin_posZ
    have hStrictR : 4 * (mmax : ℝ) < 3 * (cmin : ℝ) := by exact_mod_cast hBankIneq
    refine ⟨(w.1 : ℝ), (w.2.1 : ℝ), (w.2.2 : ℝ), ?_⟩
    obtain ⟨ξ, hξ_mem, hξ_mvt⟩ := hMVT (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) a b hab
    have hSξ := hStrip k ξ (hξ_strip ξ hξ_mem)
    dsimp only at hSξ
    rcases hSξ with ⟨⟨α, hα_mem, hDeriv_ξ, _, _⟩, _, _, _, _⟩
    have hInGe : (cmin : ℝ) / 4096 ≤ linForm (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) d_in := by
      dsimp [d_in]; rw [hv_c, hv_p, hScaleDotEdge]
      have h1 : (cmin : ℝ) ≤ (zDot3 w (zSub q_curr q_prev) : ℝ) := by
        exact_mod_cast (min_le_left _ _)
      linarith
    have hOutGe : (cmin : ℝ) / 4096 ≤ linForm (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) d_out := by
      dsimp [d_out]; rw [hv_n, hv_c, hScaleDotEdge]
      have h1 : (cmin : ℝ) ≤ (zDot3 w (zSub q_next q_curr) : ℝ) := by
        exact_mod_cast (min_le_right _ _)
      linarith
    have hDerivGe :
        (28 / (2 * Real.pi)) * ((cmin : ℝ) / 4096) ≤
          linForm (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) (deriv B_vt.curve ξ) := by
      rw [hDeriv_ξ, hLinSmul, hLinAdd, hLinSmul, hLinSmul]
      have hCombGe : (cmin : ℝ) / 4096 ≤
          (1 - α) * linForm (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) d_in +
            α * linForm (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) d_out := by
        nlinarith [hα_mem.1, hα_mem.2]
      exact mul_le_mul_of_nonneg_left hCombGe (le_of_lt hScale_pos)
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hChordGe :
        3 * (cmin : ℝ) / 65536 ≤
          linForm (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) (B_vt.curve b - B_vt.curve a) := by
      rw [hξ_mvt]
      have h1 : (b - a) * ((28 / (2 * Real.pi)) * ((cmin : ℝ) / 4096)) ≤
          (b - a) * linForm (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) (deriv B_vt.curve ξ) :=
        mul_le_mul_of_nonneg_left hDerivGe (le_of_lt hba_pos)
      nlinarith
    have hMiterGenLe : ∀ (m : ℤ × ℤ × ℤ), |zDot3 w m| ≤ mmax →
        |linForm (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) ((1 / 5 : ℝ) • z3ToR3 m)| ≤
          (mmax : ℝ) / 5 := by
      intro m hm
      rw [hScaleDotMiter, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      have hmR : ((|zDot3 w m| : ℤ) : ℝ) ≤ (mmax : ℝ) := by exact_mod_cast hm
      rw [Int.cast_abs] at hmR
      linarith
    have hWpLe : |linForm (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) w_prev| ≤ (mmax : ℝ) / 5 := by
      rw [hw_p]; exact hMiterGenLe mp (le_max_left _ _)
    have hWcLe : |linForm (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) w_curr| ≤ (mmax : ℝ) / 5 := by
      rw [hw_c]; exact hMiterGenLe mc (le_trans (le_max_left _ _) (le_max_right _ _))
    have hWnLe : |linForm (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) w_next| ≤ (mmax : ℝ) / 5 := by
      rw [hw_n]; exact hMiterGenLe mn (le_trans (le_max_right _ _) (le_max_right _ _))
    have hS1 := hStrip k θ₁ hs₁
    dsimp only at hS1
    have hW1Le : |linForm (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) (W_miter θ₁)| ≤ (mmax : ℝ) / 5 :=
      hHull3AbsLe (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) ((mmax : ℝ) / 5)
        w_prev w_curr w_next hWpLe hWcLe hWnLe (W_miter θ₁) hS1.2.1
    have hUWLe :
        |linForm (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) (u • W_miter θ₁)| ≤
          4 * (mmax : ℝ) / 65536 := by
      rw [hLinSmul, abs_mul, abs_of_pos hu.1]
      nlinarith [hu.1, hu.2, abs_nonneg (linForm (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ) (W_miter θ₁))]
    linarith
  have hCrossPos : ∀ θ : ℝ,
      0 < (deriv B_vt.curve θ) 0 * (W_miter θ) 1 - (deriv B_vt.curve θ) 1 * (W_miter θ) 0 := by
    intro θ
    change 0 < det2 (deriv B_vt.curve θ) (W_miter θ)
    let s : ℝ := 28 * θ / (2 * Real.pi)
    let k : ℤ := Int.floor (s + 1 / 2)
    have hk_lo : (k : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
    have hk_hi : s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
    have hs_mem : s ∈ Set.Icc ((k : ℝ) - 1 + 1 / 65536) ((k : ℝ) + 1 - 1 / 65536) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨hIn, hOut, hMid⟩ := hStripThreeRegimes k θ θ hs_mem hs_mem
    rcases le_or_gt |s - (k : ℝ)| (1 / 4) with hAbsLe | hAbsGt
    · exact hMid hAbsLe
    · rcases lt_abs.mp hAbsGt with hGt | hNegGt
      · exact hOut (by linarith) (by linarith)
      · exact hIn (by linarith) (by linarith)
  refine ⟨hCrossPos, ?_⟩
  intro u hu k θ₁ θ₂ hs₁ hs₂ hEq
  have hOrdered : ∀ (a b : ℝ), a < b →
      28 * a / (2 * Real.pi) ∈ Set.Icc ((k : ℝ) - 1 + 1 / 65536) ((k : ℝ) + 1 - 1 / 65536) →
      28 * b / (2 * Real.pi) ∈ Set.Icc ((k : ℝ) - 1 + 1 / 65536) ((k : ℝ) + 1 - 1 / 65536) →
      (|28 * θ₁ / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 4 ∨
       (28 * b / (2 * Real.pi) - (k : ℝ) ≤ -(1 / 65536 : ℝ) ∧
        28 * θ₁ / (2 * Real.pi) - (k : ℝ) ≤ -(1 / 65536 : ℝ)) ∨
       ((1 / 65536 : ℝ) ≤ 28 * a / (2 * Real.pi) - (k : ℝ) ∧
        (1 / 65536 : ℝ) ≤ 28 * θ₁ / (2 * Real.pi) - (k : ℝ)) ∨
       (3 / 16 : ℝ) ≤ 28 * b / (2 * Real.pi) - 28 * a / (2 * Real.pi)) →
      B_vt.curve b - B_vt.curve a ≠ u • W_miter θ₁ ∧
      B_vt.curve b - B_vt.curve a ≠ -(u • W_miter θ₁) := by
    intro a b hab hsa hsb hCases
    have hξ_bounds : ∀ ξ ∈ Set.Ioo a b,
        28 * a / (2 * Real.pi) < 28 * ξ / (2 * Real.pi) ∧
        28 * ξ / (2 * Real.pi) < 28 * b / (2 * Real.pi) :=
      fun _ hξ => ⟨hSMono hξ.1, hSMono hξ.2⟩
    have hξ_strip : ∀ ξ ∈ Set.Ioo a b,
        28 * ξ / (2 * Real.pi) ∈ Set.Icc ((k : ℝ) - 1 + 1 / 65536) ((k : ℝ) + 1 - 1 / 65536) := by
      intro ξ hξ
      obtain ⟨h1, h2⟩ := hξ_bounds ξ hξ
      exact ⟨by linarith [hsa.1], by linarith [hsb.2]⟩
    have hContradict2D :
        (∀ ξ ∈ Set.Ioo a b, 0 < det2 (deriv B_vt.curve ξ) (W_miter θ₁)) →
        B_vt.curve b - B_vt.curve a ≠ u • W_miter θ₁ ∧
        B_vt.curve b - B_vt.curve a ≠ -(u • W_miter θ₁) := by
      intro hAllPos
      obtain ⟨ξ, hξ_mem, hξ_mvt⟩ :=
        hMVT ((W_miter θ₁) 1) (-(W_miter θ₁) 0) 0 a b hab
      rw [← hDet2Left, ← hDet2Left] at hξ_mvt
      have hChordPos : 0 < det2 (B_vt.curve b - B_vt.curve a) (W_miter θ₁) := by
        rw [hξ_mvt]
        exact mul_pos (sub_pos.mpr hab) (hAllPos ξ hξ_mem)
      refine ⟨?_, ?_⟩
      · intro hPosEq
        rw [hPosEq, hDet2Self] at hChordPos
        exact lt_irrefl 0 hChordPos
      · intro hNegEq
        rw [hNegEq, hDet2NegSelf] at hChordPos
        exact lt_irrefl 0 hChordPos
    rcases hCases with hMid1 | ⟨hb_in, h1_in⟩ | ⟨ha_out, h1_out⟩ | hWideRaw
    · exact hContradict2D (fun ξ hξ =>
        (hStripThreeRegimes k ξ θ₁ (hξ_strip ξ hξ) hs₁).2.2 hMid1)
    · exact hContradict2D (fun ξ hξ =>
        (hStripThreeRegimes k ξ θ₁ (hξ_strip ξ hξ) hs₁).1
          (by linarith [(hξ_bounds ξ hξ).2]) h1_in)
    · exact hContradict2D (fun ξ hξ =>
        (hStripThreeRegimes k ξ θ₁ (hξ_strip ξ hξ) hs₁).2.1
          (by linarith [(hξ_bounds ξ hξ).1]) h1_out)
    · have hWide : (3 / 16 : ℝ) ≤ (28 / (2 * Real.pi)) * (b - a) := by
        have hdiff : 28 * b / (2 * Real.pi) - 28 * a / (2 * Real.pi) =
            (28 / (2 * Real.pi)) * (b - a) := by ring
        linarith
      obtain ⟨c₀, c₁, c₂, hSep⟩ := hStripForwardSep u hu k θ₁ a b hs₁ hab hξ_strip hWide
      refine ⟨?_, ?_⟩
      · intro hPosEq
        rw [hPosEq] at hSep
        linarith [le_abs_self (linForm c₀ c₁ c₂ (u • W_miter θ₁))]
      · intro hNegEq
        rw [hNegEq, hLinNeg] at hSep
        linarith [neg_le_abs (linForm c₀ c₁ c₂ (u • W_miter θ₁))]
  rcases lt_trichotomy θ₁ θ₂ with hlt | rfl | hgt
  · have hDiffEq : B_vt.curve θ₂ - B_vt.curve θ₁ = u • W_miter θ₁ := by
      rw [← hEq]
      abel
    have hs_lt : 28 * θ₁ / (2 * Real.pi) < 28 * θ₂ / (2 * Real.pi) := hSMono hlt
    have hCases :
        |28 * θ₁ / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 4 ∨
        (28 * θ₂ / (2 * Real.pi) - (k : ℝ) ≤ -(1 / 65536 : ℝ) ∧
         28 * θ₁ / (2 * Real.pi) - (k : ℝ) ≤ -(1 / 65536 : ℝ)) ∨
        ((1 / 65536 : ℝ) ≤ 28 * θ₁ / (2 * Real.pi) - (k : ℝ) ∧
         (1 / 65536 : ℝ) ≤ 28 * θ₁ / (2 * Real.pi) - (k : ℝ)) ∨
        (3 / 16 : ℝ) ≤ 28 * θ₂ / (2 * Real.pi) - 28 * θ₁ / (2 * Real.pi) := by
      rcases le_or_gt |28 * θ₁ / (2 * Real.pi) - (k : ℝ)| (1 / 4) with hAbsLe | hAbsGt
      · exact Or.inl hAbsLe
      · rcases lt_abs.mp hAbsGt with hGt | hNegGt
        · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
        · rcases le_or_gt (28 * θ₂ / (2 * Real.pi) - (k : ℝ)) (-(1 / 65536 : ℝ)) with h2Le | h2Gt
          · exact Or.inr (Or.inl ⟨h2Le, by linarith⟩)
          · exact Or.inr (Or.inr (Or.inr (by linarith)))
    exact (hOrdered θ₁ θ₂ hlt hs₁ hs₂ hCases).1 hDiffEq
  · have hZero : u • W_miter θ₁ = 0 := by
      rw [← add_sub_cancel_left (B_vt.curve θ₁) (u • W_miter θ₁), hEq, sub_self]
    have hu_ne : u ≠ 0 := ne_of_gt hu.1
    have hw0 : (W_miter θ₁) 0 = 0 := by
      have h0 : u * (W_miter θ₁) 0 = 0 := congrArg (fun x : R3 => x 0) hZero
      exact (mul_eq_zero.mp h0).resolve_left hu_ne
    have hw1 : (W_miter θ₁) 1 = 0 := by
      have h1 : u * (W_miter θ₁) 1 = 0 := congrArg (fun x : R3 => x 1) hZero
      exact (mul_eq_zero.mp h1).resolve_left hu_ne
    have hPos := hCrossPos θ₁
    rw [hw0, hw1] at hPos
    norm_num at hPos
  · have hDiffEq : B_vt.curve θ₁ - B_vt.curve θ₂ = -(u • W_miter θ₁) := by
      rw [← hEq]
      abel
    have hs_lt : 28 * θ₂ / (2 * Real.pi) < 28 * θ₁ / (2 * Real.pi) := hSMono hgt
    have hCases :
        |28 * θ₁ / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 4 ∨
        (28 * θ₁ / (2 * Real.pi) - (k : ℝ) ≤ -(1 / 65536 : ℝ) ∧
         28 * θ₁ / (2 * Real.pi) - (k : ℝ) ≤ -(1 / 65536 : ℝ)) ∨
        ((1 / 65536 : ℝ) ≤ 28 * θ₂ / (2 * Real.pi) - (k : ℝ) ∧
         (1 / 65536 : ℝ) ≤ 28 * θ₁ / (2 * Real.pi) - (k : ℝ)) ∨
        (3 / 16 : ℝ) ≤ 28 * θ₁ / (2 * Real.pi) - 28 * θ₂ / (2 * Real.pi) := by
      rcases le_or_gt |28 * θ₁ / (2 * Real.pi) - (k : ℝ)| (1 / 4) with hAbsLe | hAbsGt
      · exact Or.inl hAbsLe
      · rcases lt_abs.mp hAbsGt with hGt | hNegGt
        · rcases le_or_gt (1 / 65536 : ℝ) (28 * θ₂ / (2 * Real.pi) - (k : ℝ)) with h2Ge | h2Lt
          · exact Or.inr (Or.inr (Or.inl ⟨h2Ge, by linarith⟩))
          · exact Or.inr (Or.inr (Or.inr (by linarith)))
        · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    exact (hOrdered θ₂ θ₁ hgt hs₂ hs₁ hCases).2 hDiffEq


theorem blue_miter_offset_shells_and_planar_immersion (B_vt : Knot)
    (hBvt : B_vt.curve = smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ))
    (hSimpBvt : IsSimplePoly frame10BlueVtVerts)
    (hValidBvt : ValidRoundingRadius frame10BlueVtVerts (1 / 65536 : ℝ)) :
    Disjoint (Set.range B_vt.curve) rbgTorus3 ∧
    (∀ u ∈ Set.Ioc (0 : ℝ) (5 / 16384),
      IsSimplePoly (miterOffsetVerts u) ∧
      ValidRoundingRadius (miterOffsetVerts u) (1 / 65536 : ℝ) ∧
      Disjoint (Set.range (smoothCornerRound (miterOffsetVerts u) (1 / 65536 : ℝ)))
        (rbgTorus3 ∪ Set.range B_vt.curve)) ∧
    Set.InjOn (projXY ∘ B_vt.curve) (Set.Ico 0 (2 * Real.pi)) ∧
    ContDiff ℝ (⊤ : ℕ∞) (smoothCornerRound blueMiterVecs (1 / 65536 : ℝ)) ∧
    (∀ θ : ℝ,
      smoothCornerRound blueMiterVecs (1 / 65536 : ℝ) (θ + 2 * Real.pi) =
        smoothCornerRound blueMiterVecs (1 / 65536 : ℝ) θ) ∧
    (∀ θ : ℝ, (smoothCornerRound blueMiterVecs (1 / 65536 : ℝ) θ) 2 = 0) ∧
    (∀ θ : ℝ,
      0 < (deriv B_vt.curve θ) 0 * (smoothCornerRound blueMiterVecs (1 / 65536 : ℝ) θ) 1 -
          (deriv B_vt.curve θ) 1 * (smoothCornerRound blueMiterVecs (1 / 65536 : ℝ) θ) 0) ∧
    (∀ (u θ : ℝ),
      smoothCornerRound (miterOffsetVerts u) (1 / 65536 : ℝ) θ =
        B_vt.curve θ + u • smoothCornerRound blueMiterVecs (1 / 65536 : ℝ) θ) ∧
    (∀ φ ∈ Set.Icc (-(Real.pi / 28)) (Real.pi / 28),
      B_vt.curve φ =
        q4096ToR3 (-2470, -896, 0) + φ • ((7 / Real.pi : ℝ) • q4096ToR3 (6, -8, 640)) ∧
      deriv B_vt.curve φ = (7 / Real.pi : ℝ) • q4096ToR3 (6, -8, 640) ∧
      smoothCornerRound blueMiterVecs (1 / 65536 : ℝ) φ =
        BraidClosure.mkR3 (4 / 5) (3 / 5) 0) :=
by
  have hGetEq : ∀ (L : List R3) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro L a b ha hb hab
    subst hab
    rfl
  set ε₀ : ℝ := 1 / 65536
  have hEpsPos : 0 < ε₀ := by norm_num [ε₀]
  have hEpsLe : ε₀ ≤ 1 / 4 := by norm_num [ε₀]
  have hLenB : frame10BlueVtVerts.length = 28 := by
    simp [frame10BlueVtVerts, frame10BlueVtQ4096]
  have hLenM : blueMiterVecs.length = 28 := by
    simp [blueMiterVecs, blueMiterInt5]
  have hLenU : ∀ u : ℝ, (miterOffsetVerts u).length = 28 := by
    intro u
    simp [miterOffsetVerts, List.length_zipWith, hLenB, hLenM]
  have hMiter0 : miterOffsetVerts 0 = frame10BlueVtVerts := by
    apply List.ext_getElem
    · rw [hLenU 0, hLenB]
    · intro i hi₁ hi₂
      simp [miterOffsetVerts, List.getElem_zipWith]
  obtain ⟨W_miter, hW_def⟩ :
      ∃ W : ℝ → R3, W = smoothCornerRound blueMiterVecs (1 / 65536 : ℝ) := ⟨_, rfl⟩
  rw [← hW_def]
  have hLenB3 : 3 ≤ frame10BlueVtVerts.length := by omega
  have hLenMB : blueMiterVecs.length = frame10BlueVtVerts.length := by omega
  obtain ⟨hZipLin_raw, hWSmooth_raw, hWPer_raw, hWZ_raw, hMapZ_raw, hStrip_raw, _⟩ :=
    smooth_corner_round_general_spline_calculus frame10BlueVtVerts blueMiterVecs ε₀
      hLenB3 hLenMB hEpsPos hEpsLe
  have hLin : ∀ (u θ : ℝ),
      smoothCornerRound (miterOffsetVerts u) (1 / 65536 : ℝ) θ =
        B_vt.curve θ + u • W_miter θ := by
    intro u θ
    have h1 := hZipLin_raw u θ
    change smoothCornerRound (miterOffsetVerts u) (1 / 65536 : ℝ) θ =
      smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ) θ +
        u • smoothCornerRound blueMiterVecs (1 / 65536 : ℝ) θ at h1
    rw [← hBvt, ← hW_def] at h1
    exact h1
  have hWSmooth : ContDiff ℝ (⊤ : ℕ∞) W_miter := by
    rw [hW_def]
    exact hWSmooth_raw
  have hWPer : ∀ θ : ℝ, W_miter (θ + 2 * Real.pi) = W_miter θ := by
    intro θ
    rw [hW_def]
    exact hWPer_raw θ
  have hMiterVecZ : ∀ v ∈ blueMiterVecs, v 2 = 0 := by
    have hqZ : ∀ q ∈ blueMiterInt5, q.2.2 = 0 := by decide
    intro v hv
    rcases List.mem_map.mp hv with ⟨q, hq, rfl⟩
    have hq0 : q.2.2 = 0 := hqZ q hq
    simp [z3ToR3, BraidClosure.mkR3, hq0]
  have hWZ : ∀ θ : ℝ, (W_miter θ) 2 = 0 := by
    intro θ
    rw [hW_def]
    exact hWZ_raw hMiterVecZ θ
  have hTorusAll : ∀ u ∈ Set.Icc (0 : ℝ) (5 / 16384),
      Disjoint (Set.range (smoothCornerRound (miterOffsetVerts u) (1 / 65536 : ℝ))) rbgTorus3 := by
    intro u hu
    have hLen3 : 3 ≤ (miterOffsetVerts u).length := by rw [hLenU u]; omega
    exact Disjoint.mono_left
      (corner_round_avoidance_and_radius_tools.1 (miterOffsetVerts u) (1 / 65536 : ℝ)
        hLen3 hEpsPos hEpsLe)
      (blue_miter_swept_torus_avoidance u hu)
  have hDisjBvtTorus : Disjoint (Set.range B_vt.curve) rbgTorus3 := by
    have h0 := hTorusAll 0 ⟨le_rfl, by norm_num⟩
    rw [hMiter0, ← hBvt] at h0
    exact h0
  have hInjConst : ∀ (L : List R3) (ε : ℝ),
      0 < ε → ε ≤ 1 / 4 → IsSimplePoly L → ValidRoundingRadius L ε →
      Set.InjOn (smoothCornerRound L ε) (Set.Ico 0 (2 * Real.pi)) := by
    intro L ε hPos hLe hSimp hValid
    have hFam := parametric_corner_round_knot_family L.length (fun _ => L) (fun _ => ε)
      (fun _ => rfl) (fun _ => contDiff_const) contDiff_const
      (fun _ => ⟨hPos, hLe⟩) (fun _ _ => hSimp) (fun _ _ => hValid)
    exact hFam.2.2.1 0 ⟨le_rfl, zero_le_one⟩
  have hInjXY : Set.InjOn (projXY ∘ B_vt.curve) (Set.Ico 0 (2 * Real.pi)) := by
    have hFlat0 := blue_miter_planar_swept_simplicity_and_valid_radius.1 0 ⟨le_rfl, by norm_num⟩
    dsimp only at hFlat0
    rw [hMiter0] at hFlat0
    rcases hFlat0 with ⟨hSimpFlat, hValidFlat, _, _⟩
    let π₀ : R3 → R3 := fun v => BraidClosure.mkR3 (v 0) (v 1) 0
    have hInjFlat : Set.InjOn (smoothCornerRound (frame10BlueVtVerts.map π₀) (1 / 65536 : ℝ))
        (Set.Ico 0 (2 * Real.pi)) :=
      hInjConst (frame10BlueVtVerts.map π₀) (1 / 65536 : ℝ) hEpsPos hEpsLe hSimpFlat hValidFlat
    intro θ₁ hθ₁ θ₂ hθ₂ hEqXY
    have h0 : (B_vt.curve θ₁) 0 = (B_vt.curve θ₂) 0 := congrArg Prod.fst hEqXY
    have h1 : (B_vt.curve θ₁) 1 = (B_vt.curve θ₂) 1 := congrArg Prod.snd hEqXY
    apply hInjFlat hθ₁ hθ₂
    have heq₁ : smoothCornerRound (frame10BlueVtVerts.map π₀) (1 / 65536 : ℝ) θ₁ =
        BraidClosure.mkR3 ((B_vt.curve θ₁) 0) ((B_vt.curve θ₁) 1) 0 := by
      have hm := hMapZ_raw θ₁
      change smoothCornerRound (frame10BlueVtVerts.map π₀) (1 / 65536 : ℝ) θ₁ =
        BraidClosure.mkR3
          ((smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ) θ₁) 0)
          ((smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ) θ₁) 1) 0 at hm
      rw [← hBvt] at hm
      exact hm
    have heq₂ : smoothCornerRound (frame10BlueVtVerts.map π₀) (1 / 65536 : ℝ) θ₂ =
        BraidClosure.mkR3 ((B_vt.curve θ₂) 0) ((B_vt.curve θ₂) 1) 0 := by
      have hm := hMapZ_raw θ₂
      change smoothCornerRound (frame10BlueVtVerts.map π₀) (1 / 65536 : ℝ) θ₂ =
        BraidClosure.mkR3
          ((smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ) θ₂) 0)
          ((smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ) θ₂) 1) 0 at hm
      rw [← hBvt] at hm
      exact hm
    rw [heq₁, heq₂, h0, h1]
  have hStripFull : ∀ (k : ℤ) (θ : ℝ),
      let s : ℝ := 28 * θ / (2 * Real.pi)
      s ∈ Set.Icc ((k : ℝ) - 1 + 1 / 65536) ((k : ℝ) + 1 - 1 / 65536) →
      let u_k : ℝ := s - (k : ℝ)
      let idx : ℕ := (k % 28).toNat
      let v_prev : R3 := frame10BlueVtVerts[(idx + 27) % 28]'(by rw [hLenB]; exact Nat.mod_lt _ (by omega))
      let v_curr : R3 := frame10BlueVtVerts[idx % 28]'(by rw [hLenB]; exact Nat.mod_lt _ (by omega))
      let v_next : R3 := frame10BlueVtVerts[(idx + 1) % 28]'(by rw [hLenB]; exact Nat.mod_lt _ (by omega))
      let d_in : R3 := v_curr - v_prev
      let d_out : R3 := v_next - v_curr
      let w_prev : R3 := blueMiterVecs[(idx + 27) % 28]'(by rw [hLenM]; exact Nat.mod_lt _ (by omega))
      let w_curr : R3 := blueMiterVecs[idx % 28]'(by rw [hLenM]; exact Nat.mod_lt _ (by omega))
      let w_next : R3 := blueMiterVecs[(idx + 1) % 28]'(by rw [hLenM]; exact Nat.mod_lt _ (by omega))
      B_vt.curve θ =
        v_curr + (u_k / 2) • (d_in + d_out) + (smoothAbs ε₀ u_k / 2) • (d_out - d_in) ∧
      ((∃ α ∈ Set.Icc (0 : ℝ) 1,
        deriv B_vt.curve θ = (28 / (2 * Real.pi)) • ((1 - α) • d_in + α • d_out) ∧
        (u_k ≤ -(1 / 65536 : ℝ) → α = 0) ∧
        ((1 / 65536 : ℝ) ≤ u_k → α = 1)) ∧
      W_miter θ ∈ convexHull ℝ ({w_prev, w_curr, w_next} : Set R3) ∧
      (u_k ≤ -(1 / 65536 : ℝ) → W_miter θ ∈ segment ℝ w_prev w_curr) ∧
      ((1 / 65536 : ℝ) ≤ u_k → W_miter θ ∈ segment ℝ w_curr w_next) ∧
      (|u_k| ≤ 1 / 4 →
        W_miter θ ∈ convexHull ℝ
          ({(3 / 4 : ℝ) • w_curr + (1 / 4 : ℝ) • w_prev,
            w_curr,
            (3 / 4 : ℝ) • w_curr + (1 / 4 : ℝ) • w_next} : Set R3))) := by
    dsimp only
    intro k θ hs
    have hLenBR : (frame10BlueVtVerts.length : ℝ) = 28 := by exact_mod_cast hLenB
    have hLenBZ : (frame10BlueVtVerts.length : ℤ) = 28 := by exact_mod_cast hLenB
    have hs_raw : (frame10BlueVtVerts.length : ℝ) * θ / (2 * Real.pi) ∈
        Set.Icc ((k : ℝ) - 1 + ε₀) ((k : ℝ) + 1 - ε₀) := by
      rw [hLenBR]
      exact hs
    have hR := hStrip_raw k θ hs_raw
    dsimp only at hR
    have hPrevIdx : ((k % (frame10BlueVtVerts.length : ℤ)).toNat + frame10BlueVtVerts.length - 1) %
        frame10BlueVtVerts.length = ((k % 28).toNat + 27) % 28 := by
      rw [hLenBZ, hLenB]; rfl
    have hCurrIdx : (k % (frame10BlueVtVerts.length : ℤ)).toNat % frame10BlueVtVerts.length =
        (k % 28).toNat % 28 := by
      rw [hLenBZ, hLenB]
    have hNextIdx : ((k % (frame10BlueVtVerts.length : ℤ)).toNat + 1) % frame10BlueVtVerts.length =
        ((k % 28).toNat + 1) % 28 := by
      rw [hLenBZ, hLenB]
    have hv_p : frame10BlueVtVerts[((k % (frame10BlueVtVerts.length : ℤ)).toNat +
        frame10BlueVtVerts.length - 1) % frame10BlueVtVerts.length]'(Nat.mod_lt _ (by omega)) =
        frame10BlueVtVerts[((k % 28).toNat + 27) % 28]'(by rw [hLenB]; exact Nat.mod_lt _ (by omega)) :=
      hGetEq frame10BlueVtVerts _ _ _ _ hPrevIdx
    have hv_c : frame10BlueVtVerts[(k % (frame10BlueVtVerts.length : ℤ)).toNat %
        frame10BlueVtVerts.length]'(Nat.mod_lt _ (by omega)) =
        frame10BlueVtVerts[(k % 28).toNat % 28]'(by rw [hLenB]; exact Nat.mod_lt _ (by omega)) :=
      hGetEq frame10BlueVtVerts _ _ _ _ hCurrIdx
    have hv_n : frame10BlueVtVerts[((k % (frame10BlueVtVerts.length : ℤ)).toNat + 1) %
        frame10BlueVtVerts.length]'(Nat.mod_lt _ (by omega)) =
        frame10BlueVtVerts[((k % 28).toNat + 1) % 28]'(by rw [hLenB]; exact Nat.mod_lt _ (by omega)) :=
      hGetEq frame10BlueVtVerts _ _ _ _ hNextIdx
    have hw_p : blueMiterVecs[((k % (frame10BlueVtVerts.length : ℤ)).toNat +
        frame10BlueVtVerts.length - 1) % frame10BlueVtVerts.length]'(by
          rw [hLenMB]; exact Nat.mod_lt _ (by omega)) =
        blueMiterVecs[((k % 28).toNat + 27) % 28]'(by rw [hLenM]; exact Nat.mod_lt _ (by omega)) :=
      hGetEq blueMiterVecs _ _ _ _ hPrevIdx
    have hw_c : blueMiterVecs[(k % (frame10BlueVtVerts.length : ℤ)).toNat %
        frame10BlueVtVerts.length]'(by rw [hLenMB]; exact Nat.mod_lt _ (by omega)) =
        blueMiterVecs[(k % 28).toNat % 28]'(by rw [hLenM]; exact Nat.mod_lt _ (by omega)) :=
      hGetEq blueMiterVecs _ _ _ _ hCurrIdx
    have hw_n : blueMiterVecs[((k % (frame10BlueVtVerts.length : ℤ)).toNat + 1) %
        frame10BlueVtVerts.length]'(by rw [hLenMB]; exact Nat.mod_lt _ (by omega)) =
        blueMiterVecs[((k % 28).toNat + 1) % 28]'(by rw [hLenM]; exact Nat.mod_lt _ (by omega)) :=
      hGetEq blueMiterVecs _ _ _ _ hNextIdx
    rcases hR with ⟨hCurveEq, hDerivEx, hWHull, hWSegIn, hWSegOut, hWMid⟩
    have hW_eps : smoothCornerRound blueMiterVecs ε₀ = W_miter := hW_def.symm
    have hEpsVal : ε₀ = 1 / 65536 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hBvt, hv_p, hv_c, hv_n, hLenBR] at hCurveEq
      exact hCurveEq
    · rcases hDerivEx with ⟨α, hα_mem, hDerivEq, hα_in, hα_out⟩
      refine ⟨α, hα_mem, ?_, ?_, ?_⟩
      · rw [← hBvt, hv_p, hv_c, hv_n, hLenBR] at hDerivEq
        exact hDerivEq
      · rw [hLenBR, hEpsVal] at hα_in
        exact hα_in
      · rw [hLenBR, hEpsVal] at hα_out
        exact hα_out
    · rw [hW_eps, hw_p, hw_c, hw_n] at hWHull
      exact hWHull
    · rw [hW_eps, hw_p, hw_c, hLenBR, hEpsVal] at hWSegIn
      exact hWSegIn
    · rw [hW_eps, hw_c, hw_n, hLenBR, hEpsVal] at hWSegOut
      exact hWSegOut
    · rw [hW_eps, hw_p, hw_c, hw_n, hLenBR] at hWMid
      exact hWMid
  obtain ⟨hCrossPos, hLocDisj⟩ :=
    blue_miter_cross_pos_and_two_edge_disjoint B_vt W_miter hLenB hLenM
      (fun k θ hs => (hStripFull k θ hs).2)
  have hCollar : ∀ φ ∈ Set.Icc (-(Real.pi / 28)) (Real.pi / 28),
      B_vt.curve φ =
        q4096ToR3 (-2470, -896, 0) + φ • ((7 / Real.pi : ℝ) • q4096ToR3 (6, -8, 640)) ∧
      deriv B_vt.curve φ = (7 / Real.pi : ℝ) • q4096ToR3 (6, -8, 640) ∧
      W_miter φ = BraidClosure.mkR3 (4 / 5) (3 / 5) 0 := by
    have hq27 : frame10BlueVtQ4096[27]'(by decide) = (-2473, -892, -320) := by decide
    have hq0  : frame10BlueVtQ4096[0]'(by decide)  = (-2470, -896, 0) := by decide
    have hq1  : frame10BlueVtQ4096[1]'(by decide)  = (-2467, -900, 320) := by decide
    have hm27 : blueMiterInt5[27]'(by decide) = (4, 3, 0) := by decide
    have hm0  : blueMiterInt5[0]'(by decide)  = (4, 3, 0) := by decide
    have hm1  : blueMiterInt5[1]'(by decide)  = (4, 3, 0) := by decide
    have hv27 : frame10BlueVtVerts[(((0 : ℤ) % 28).toNat + 27) % 28]'(by
        rw [hLenB]; exact Nat.mod_lt _ (by omega)) = q4096ToR3 (-2473, -892, -320) := by
      have hidx : (((0 : ℤ) % 28).toNat + 27) % 28 = 27 := by decide
      rw [hGetEq frame10BlueVtVerts _ 27 _ (by rw [hLenB]; decide) hidx]
      simp [frame10BlueVtVerts, List.getElem_map, hq27]
    have hv0 : frame10BlueVtVerts[((0 : ℤ) % 28).toNat % 28]'(by
        rw [hLenB]; exact Nat.mod_lt _ (by omega)) = q4096ToR3 (-2470, -896, 0) := by
      have hidx : ((0 : ℤ) % 28).toNat % 28 = 0 := by decide
      rw [hGetEq frame10BlueVtVerts _ 0 _ (by rw [hLenB]; decide) hidx]
      simp [frame10BlueVtVerts, List.getElem_map, hq0]
    have hv1 : frame10BlueVtVerts[(((0 : ℤ) % 28).toNat + 1) % 28]'(by
        rw [hLenB]; exact Nat.mod_lt _ (by omega)) = q4096ToR3 (-2467, -900, 320) := by
      have hidx : (((0 : ℤ) % 28).toNat + 1) % 28 = 1 := by decide
      rw [hGetEq frame10BlueVtVerts _ 1 _ (by rw [hLenB]; decide) hidx]
      simp [frame10BlueVtVerts, List.getElem_map, hq1]
    have hc_vec : (1 / 5 : ℝ) • z3ToR3 (4, 3, 0) = BraidClosure.mkR3 (4 / 5) (3 / 5) 0 := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [z3ToR3, BraidClosure.mkR3] <;> norm_num
    have hw27 : blueMiterVecs[(((0 : ℤ) % 28).toNat + 27) % 28]'(by
        rw [hLenM]; exact Nat.mod_lt _ (by omega)) = BraidClosure.mkR3 (4 / 5) (3 / 5) 0 := by
      have hidx : (((0 : ℤ) % 28).toNat + 27) % 28 = 27 := by decide
      rw [hGetEq blueMiterVecs _ 27 _ (by rw [hLenM]; decide) hidx]
      simp only [blueMiterVecs, List.getElem_map, hm27]
      exact hc_vec
    have hw0 : blueMiterVecs[((0 : ℤ) % 28).toNat % 28]'(by
        rw [hLenM]; exact Nat.mod_lt _ (by omega)) = BraidClosure.mkR3 (4 / 5) (3 / 5) 0 := by
      have hidx : ((0 : ℤ) % 28).toNat % 28 = 0 := by decide
      rw [hGetEq blueMiterVecs _ 0 _ (by rw [hLenM]; decide) hidx]
      simp only [blueMiterVecs, List.getElem_map, hm0]
      exact hc_vec
    have hw1 : blueMiterVecs[(((0 : ℤ) % 28).toNat + 1) % 28]'(by
        rw [hLenM]; exact Nat.mod_lt _ (by omega)) = BraidClosure.mkR3 (4 / 5) (3 / 5) 0 := by
      have hidx : (((0 : ℤ) % 28).toNat + 1) % 28 = 1 := by decide
      rw [hGetEq blueMiterVecs _ 1 _ (by rw [hLenM]; decide) hidx]
      simp only [blueMiterVecs, List.getElem_map, hm1]
      exact hc_vec
    have hd_in : q4096ToR3 (-2470, -896, 0) - q4096ToR3 (-2473, -892, -320) =
        q4096ToR3 (3, -4, 320) := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [q4096ToR3, BraidClosure.mkR3] <;> norm_num
    have hd_out : q4096ToR3 (-2467, -900, 320) - q4096ToR3 (-2470, -896, 0) =
        q4096ToR3 (3, -4, 320) := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [q4096ToR3, BraidClosure.mkR3] <;> norm_num
    intro φ hφ
    have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hs : 28 * φ / (2 * Real.pi) ∈
        Set.Icc (((0 : ℤ) : ℝ) - 1 + 1 / 65536) (((0 : ℤ) : ℝ) + 1 - 1 / 65536) := by
      have hlo : -(1 / 2 : ℝ) ≤ 28 * φ / (2 * Real.pi) := by
        rw [le_div_iff₀ h2pi]
        linarith [hφ.1]
      have hhi : 28 * φ / (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ h2pi]
        linarith [hφ.2]
      constructor <;> norm_num <;> linarith
    obtain ⟨hCurve0, ⟨α, _, hDeriv0, _, _⟩, hW0, _, _, _⟩ := hStripFull 0 φ hs
    rw [hv27, hv0, hv1, hd_in, hd_out, sub_self, smul_zero, add_zero] at hCurve0
    rw [hv27, hv0, hv1, hd_in, hd_out, sub_smul, one_smul, sub_add_cancel] at hDeriv0
    rw [hw27, hw0, hw1] at hW0
    have hSetEq : ({BraidClosure.mkR3 (4 / 5) (3 / 5) 0,
        BraidClosure.mkR3 (4 / 5) (3 / 5) 0,
        BraidClosure.mkR3 (4 / 5) (3 / 5) 0} : Set R3) =
        ({BraidClosure.mkR3 (4 / 5) (3 / 5) 0} : Set R3) := by
      simp
    rw [hSetEq, convexHull_singleton, Set.mem_singleton_iff] at hW0
    refine ⟨?_, ?_, hW0⟩
    · rw [hCurve0]
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [q4096ToR3, BraidClosure.mkR3] <;> field_simp <;> ring
    · rw [hDeriv0]
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [q4096ToR3, BraidClosure.mkR3] <;> field_simp <;> ring
  have hClassify : ∀ (v_u θ : ℝ),
      let s : ℝ := 28 * θ / (2 * Real.pi)
      let k : ℤ := Int.floor (s + 1 / 2)
      (|s - (k : ℝ)| ≤ ε₀ ∧
        s ∈ Set.Icc ((k : ℝ) - ε₀) ((k : ℝ) + ε₀) ∧
        ∃ i : Fin (miterOffsetVerts v_u).length,
          i.val = (k % 28).toNat ∧
          smoothCornerRound (miterOffsetVerts v_u) (1 / 65536 : ℝ) θ ∈
            cornerTri (miterOffsetVerts v_u) (1 / 65536 : ℝ) i) ∨
      (∃ m : ℤ,
        k - 1 ≤ m ∧ m ≤ k ∧
        s ∈ Set.Icc ((m : ℝ) + ε₀) ((m : ℝ) + 1 - ε₀) ∧
        ∃ j : Fin (miterOffsetVerts v_u).length,
          j.val = (m % 28).toNat ∧
          smoothCornerRound (miterOffsetVerts v_u) (1 / 65536 : ℝ) θ ∈
            truncSeg (miterOffsetVerts v_u) (1 / 65536 : ℝ) j) := by
    intro v_u θ
    have hLen3 : 3 ≤ (miterOffsetVerts v_u).length := by rw [hLenU v_u]; omega
    have hLenMU : blueMiterVecs.length = (miterOffsetVerts v_u).length := by
      rw [hLenM, hLenU v_u]
    have hPiece := (smooth_corner_round_general_spline_calculus
      (miterOffsetVerts v_u) blueMiterVecs ε₀ hLen3 hLenMU hEpsPos hEpsLe).2.2.2.2.2.2 θ
    dsimp only at hPiece ⊢
    set n_u : ℕ := (miterOffsetVerts v_u).length
    have hn_u : n_u = 28 := hLenU v_u
    have hn_uR : (n_u : ℝ) = 28 := by exact_mod_cast hn_u
    have hn_uZ : (n_u : ℤ) = 28 := by exact_mod_cast hn_u
    set s : ℝ := 28 * θ / (2 * Real.pi)
    have hs_eq : (n_u : ℝ) * θ / (2 * Real.pi) = s := by rw [hn_uR]
    set k : ℤ := Int.floor (s + 1 / 2)
    have hk_lo : (k : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
    have hk_hi : s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
    rcases le_or_gt |s - (k : ℝ)| ε₀ with hAbsLe | hAbsGt
    · left
      have hBounds := abs_le.mp hAbsLe
      refine ⟨hAbsLe, ⟨by linarith, by linarith⟩, ?_⟩
      let idx_u : Fin n_u := ⟨(k % (n_u : ℤ)).toNat % n_u, Nat.mod_lt _ (by omega)⟩
      refine ⟨idx_u, ?_, ?_⟩
      · change (k % (n_u : ℤ)).toNat % n_u = (k % 28).toNat
        rw [hn_uZ, hn_u]; omega
      · have h1 := hPiece.1
        rw [hs_eq] at h1
        exact h1 hAbsLe
    · right
      rcases lt_abs.mp hAbsGt with hGt | hNegGt
      · refine ⟨k, by omega, le_rfl, ⟨by linarith, by norm_num [ε₀] at *; linarith⟩, ?_⟩
        let idx_u : Fin n_u := ⟨(k % (n_u : ℤ)).toNat % n_u, Nat.mod_lt _ (by omega)⟩
        refine ⟨idx_u, ?_, ?_⟩
        · change (k % (n_u : ℤ)).toNat % n_u = (k % 28).toNat
          rw [hn_uZ, hn_u]; omega
        · have h2 := hPiece.2.1
          rw [hs_eq] at h2
          exact h2 (le_of_lt hGt)
      · have hLt : s - (k : ℝ) < -ε₀ := by linarith
        refine ⟨k - 1, le_rfl, by omega,
          ⟨by push_cast; norm_num [ε₀] at *; linarith,
           by push_cast; norm_num [ε₀] at *; linarith⟩, ?_⟩
        let j_u : Fin n_u :=
          ⟨((k % (n_u : ℤ)).toNat % n_u + n_u - 1) % n_u, Nat.mod_lt _ (by omega)⟩
        refine ⟨j_u, ?_, ?_⟩
        · change ((k % (n_u : ℤ)).toNat % n_u + n_u - 1) % n_u = ((k - 1) % 28).toNat
          rw [hn_uZ, hn_u]; omega
        · have h3 := hPiece.2.2
          rw [hs_eq] at h3
          exact h3 (le_of_lt hLt)
  have hToNatMod28 : ∀ a b : ℤ,
      ((a % 28).toNat = (b % 28).toNat → a % 28 = b % 28) ∧
      (((a % 28).toNat + 1) % 28 = (b % 28).toNat → (a + 1) % 28 = b % 28) := by
    intro a b
    omega
  have hShells : ∀ u ∈ Set.Ioc (0 : ℝ) (5 / 16384),
      IsSimplePoly (miterOffsetVerts u) ∧
      ValidRoundingRadius (miterOffsetVerts u) (1 / 65536 : ℝ) ∧
      Disjoint (Set.range (smoothCornerRound (miterOffsetVerts u) (1 / 65536 : ℝ)))
        (rbgTorus3 ∪ Set.range B_vt.curve) := by
    intro u hu
    have hu_cc : u ∈ Set.Icc (0 : ℝ) (5 / 16384) := ⟨le_of_lt hu.1, hu.2⟩
    have h0_cc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (5 / 16384) := ⟨le_rfl, by norm_num⟩
    obtain ⟨_, _, hSimpU, hValidU⟩ := blue_miter_planar_swept_simplicity_and_valid_radius.1 u hu_cc
    refine ⟨hSimpU, hValidU, Set.disjoint_union_right.mpr ⟨hTorusAll u hu_cc, ?_⟩⟩
    rw [Set.disjoint_left]
    rintro _ ⟨θ₁, rfl⟩ ⟨θ₂, hEq_raw⟩
    have hEpsVal : ε₀ = 1 / 65536 := rfl
    obtain ⟨k₁, hk₁_def⟩ :
        ∃ k : ℤ, k = Int.floor (28 * θ₁ / (2 * Real.pi) + 1 / 2) := ⟨_, rfl⟩
    obtain ⟨k₂_raw, hk₂_raw_def⟩ :
        ∃ k : ℤ, k = Int.floor (28 * θ₂ / (2 * Real.pi) + 1 / 2) := ⟨_, rfl⟩
    obtain ⟨q, hq_def⟩ : ∃ z : ℤ, z = (k₂_raw - k₁ + 14) / 28 := ⟨_, rfl⟩
    let θ₂' : ℝ := θ₂ - (q : ℝ) * (2 * Real.pi)
    have hPerB : Function.Periodic B_vt.curve (2 * Real.pi) := B_vt.periodic
    have hBvt_shift : B_vt.curve θ₂' = B_vt.curve θ₂ := hPerB.sub_int_mul_eq q
    have hCollisionB :
        B_vt.curve θ₁ + u • W_miter θ₁ = B_vt.curve θ₂' := by
      rw [← hLin u θ₁, hBvt_shift, ← hEq_raw]
    have hCollisionRound :
        smoothCornerRound (miterOffsetVerts 0) (1 / 65536 : ℝ) θ₂' =
          smoothCornerRound (miterOffsetVerts u) (1 / 65536 : ℝ) θ₁ := by
      rw [hMiter0, ← hBvt, hBvt_shift, hEq_raw]
    have hs₂_rel :
        28 * θ₂' / (2 * Real.pi) = 28 * θ₂ / (2 * Real.pi) + ((-28 * q : ℤ) : ℝ) := by
      dsimp [θ₂']
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      push_cast
      field_simp
      ring
    obtain ⟨k₂, hk₂_def⟩ :
        ∃ k : ℤ, k = Int.floor (28 * θ₂' / (2 * Real.pi) + 1 / 2) := ⟨_, rfl⟩
    have hk₂_rel : k₂ = k₂_raw - 28 * q := by
      have h_add : 28 * θ₂' / (2 * Real.pi) + 1 / 2 =
          (28 * θ₂ / (2 * Real.pi) + 1 / 2) + ((-28 * q : ℤ) : ℝ) := by
        rw [hs₂_rel]; ring
      rw [hk₂_def, h_add, Int.floor_add_intCast, ← hk₂_raw_def]
      omega
    have hk_diff : -14 ≤ k₂ - k₁ ∧ k₂ - k₁ ≤ 13 := by
      omega
    obtain ⟨hSepCC_u0, hSepCT_u0, hSepTT_u0⟩ :=
      blue_miter_planar_swept_simplicity_and_valid_radius.2 u hu_cc 0 h0_cc
    obtain ⟨_, hSepCT_0u, _⟩ :=
      blue_miter_planar_swept_simplicity_and_valid_radius.2 0 h0_cc u hu_cc
    have hC₁ := hClassify u θ₁
    dsimp only at hC₁
    rw [← hk₁_def, hEpsVal] at hC₁
    have hC₂ := hClassify 0 θ₂'
    dsimp only at hC₂
    rw [← hk₂_def, hEpsVal] at hC₂
    rcases hC₁ with
      ⟨_, hs₁, i₁, hi₁, hMem₁⟩ | ⟨m₁, hm₁_lo, hm₁_hi, hs₁, j₁, hj₁, hMem₁⟩ <;>
    rcases hC₂ with
      ⟨_, hs₂, i₂, hi₂, hMem₂⟩ | ⟨m₂, hm₂_lo, hm₂_hi, hs₂, j₂, hj₂, hMem₂⟩
    · rw [hCollisionRound] at hMem₂
      by_cases hij : i₁.val = i₂.val
      · rw [hi₁, hi₂] at hij
        have hmod := (hToNatMod28 k₁ k₂).1 hij
        have hk_eq : k₁ = k₂ := by omega
        have hk_eqR : (k₁ : ℝ) = (k₂ : ℝ) := by exact_mod_cast hk_eq
        exact hLocDisj u hu k₁ θ₁ θ₂'
          ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
          ⟨by linarith [hs₂.1, hk_eqR], by linarith [hs₂.2, hk_eqR]⟩
          hCollisionB
      · exact Set.disjoint_left.mp (hSepCC_u0 i₁ i₂ hij) hMem₁ hMem₂
    · rw [hCollisionRound] at hMem₂
      by_cases hjk : j₂.val = i₁.val
      · rw [hj₂, hi₁] at hjk
        have hmod := (hToNatMod28 m₂ k₁).1 hjk
        have hm_eq : m₂ = k₁ := by omega
        have hm_eqR : (m₂ : ℝ) = (k₁ : ℝ) := by exact_mod_cast hm_eq
        exact hLocDisj u hu k₁ θ₁ θ₂'
          ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
          ⟨by linarith [hs₂.1, hm_eqR], by linarith [hs₂.2, hm_eqR]⟩
          hCollisionB
      · by_cases hjk1 : (j₂.val + 1) % 28 = i₁.val
        · rw [hj₂, hi₁] at hjk1
          have hmod := (hToNatMod28 m₂ k₁).2 hjk1
          have hm_eq : m₂ = k₁ - 1 := by omega
          have hm_eqR : (m₂ : ℝ) = (k₁ : ℝ) - 1 := by
            have h1 : ((m₂ : ℤ) : ℝ) = ((k₁ - 1 : ℤ) : ℝ) := by exact_mod_cast hm_eq
            push_cast at h1
            exact h1
          exact hLocDisj u hu k₁ θ₁ θ₂'
            ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
            ⟨by linarith [hs₂.1, hm_eqR], by linarith [hs₂.2, hm_eqR]⟩
            hCollisionB
        · exact Set.disjoint_left.mp (hSepCT_u0 i₁ j₂ hjk hjk1) hMem₁ hMem₂
    · rw [hCollisionRound] at hMem₂
      by_cases hjk : j₁.val = i₂.val
      · rw [hj₁, hi₂] at hjk
        have hmod := (hToNatMod28 m₁ k₂).1 hjk
        have hm_eq : m₁ = k₂ := by omega
        have hm_eqR : (m₁ : ℝ) = (k₂ : ℝ) := by exact_mod_cast hm_eq
        exact hLocDisj u hu k₂ θ₁ θ₂'
          ⟨by linarith [hs₁.1, hm_eqR], by linarith [hs₁.2, hm_eqR]⟩
          ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
          hCollisionB
      · by_cases hjk1 : (j₁.val + 1) % 28 = i₂.val
        · rw [hj₁, hi₂] at hjk1
          have hmod := (hToNatMod28 m₁ k₂).2 hjk1
          have hm_eq : m₁ = k₂ - 1 := by omega
          have hm_eqR : (m₁ : ℝ) = (k₂ : ℝ) - 1 := by
            have h1 : ((m₁ : ℤ) : ℝ) = ((k₂ - 1 : ℤ) : ℝ) := by exact_mod_cast hm_eq
            push_cast at h1
            exact h1
          exact hLocDisj u hu k₂ θ₁ θ₂'
            ⟨by linarith [hs₁.1, hm_eqR], by linarith [hs₁.2, hm_eqR]⟩
            ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
            hCollisionB
        · exact Set.disjoint_left.mp (hSepCT_0u i₂ j₁ hjk hjk1) hMem₂ hMem₁
    · rw [hCollisionRound] at hMem₂
      by_cases hjj : j₁.val = j₂.val
      · rw [hj₁, hj₂] at hjj
        have hmod := (hToNatMod28 m₁ m₂).1 hjj
        have hm_eq : m₁ = m₂ := by omega
        have hm_eqR : (m₁ : ℝ) = (m₂ : ℝ) := by exact_mod_cast hm_eq
        exact hLocDisj u hu m₁ θ₁ θ₂'
          ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
          ⟨by linarith [hs₂.1, hm_eqR], by linarith [hs₂.2, hm_eqR]⟩
          hCollisionB
      · by_cases hjj1 : (j₁.val + 1) % 28 = j₂.val
        · rw [hj₁, hj₂] at hjj1
          have hmod := (hToNatMod28 m₁ m₂).2 hjj1
          have hm_eq : m₁ = m₂ - 1 := by omega
          have hm_eqR : (m₁ : ℝ) = (m₂ : ℝ) - 1 := by
            have h1 : ((m₁ : ℤ) : ℝ) = ((m₂ - 1 : ℤ) : ℝ) := by exact_mod_cast hm_eq
            push_cast at h1
            exact h1
          exact hLocDisj u hu m₂ θ₁ θ₂'
            ⟨by linarith [hs₁.1, hm_eqR], by linarith [hs₁.2, hm_eqR]⟩
            ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
            hCollisionB
        · by_cases hjj2 : (j₂.val + 1) % 28 = j₁.val
          · rw [hj₁, hj₂] at hjj2
            have hmod := (hToNatMod28 m₂ m₁).2 hjj2
            have hm_eq : m₂ = m₁ - 1 := by omega
            have hm_eqR : (m₂ : ℝ) = (m₁ : ℝ) - 1 := by
              have h1 : ((m₂ : ℤ) : ℝ) = ((m₁ - 1 : ℤ) : ℝ) := by exact_mod_cast hm_eq
              push_cast at h1
              exact h1
            exact hLocDisj u hu m₁ θ₁ θ₂'
              ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
              ⟨by linarith [hs₂.1, hm_eqR], by linarith [hs₂.2, hm_eqR]⟩
              hCollisionB
          · exact Set.disjoint_left.mp (hSepTT_u0 j₁ j₂ hjj hjj1 hjj2) hMem₁ hMem₂
  exact ⟨hDisjBvtTorus, hShells, hInjXY, hWSmooth, hWPer, hWZ, hCrossPos, hLin, hCollar⟩


theorem planar_immersed_miter_zero_framed_tube (hGauss : RBGGaussHomotopyInv)
    (hDiskZero : ∀ (γ₁ γ₂ : ℝ → R3),
      ContDiff ℝ (⊤ : ℕ∞) γ₁ →
      (∀ θ, γ₁ (θ + 2 * Real.pi) = γ₁ θ) →
      ContDiff ℝ (⊤ : ℕ∞) γ₂ →
      (∀ θ, γ₂ (θ + 2 * Real.pi) = γ₂ θ) →
      DisjointUpperDiskBounds γ₁ γ₂ →
      gaussLinking γ₁ γ₂ = 0)
    (K : Knot) (W : ℝ → R3)
    (hInjXY : Set.InjOn (projXY ∘ K.curve) (Set.Ico 0 (2 * Real.pi)))
    (hWSmooth : ContDiff ℝ (⊤ : ℕ∞) W)
    (hWPer : ∀ θ : ℝ, W (θ + 2 * Real.pi) = W θ)
    (hWZ : ∀ θ : ℝ, (W θ) 2 = 0)
    (hCrossPos : ∀ θ : ℝ, 0 < (deriv K.curve θ) 0 * (W θ) 1 - (deriv K.curve θ) 1 * (W θ) 0)
    (avoid : Set R3) (r_max : ℝ)
    (hClosed : IsClosed avoid)
    (hDisjAv : Disjoint (Set.range K.curve) avoid)
    (hr_max : 0 < r_max) :
    ∃ r_B : ℝ,
      0 < r_B ∧
      r_B ≤ r_max ∧
      r_B ≤ 5 / 4096 ∧
      (let τ_B : ℝ × (ℝ × ℝ) → R3 := fun p =>
         K.curve p.1 + (r_B * p.2.1) • W p.1 +
           (r_B * p.2.2) • crossR3 (deriv K.curve p.1) (W p.1)
       IsFramedTube K 0 τ_B ∧
       Disjoint (τ_B '' Set.prod Set.univ (openDisk2 1)) avoid ∧
       (∀ θ : ℝ, ∀ w ∈ openDisk2 1, ‖τ_B (θ, w) - K.curve θ‖ < r_max)) :=
by
  
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi2 : 0 < 2 * Real.pi := Real.two_pi_pos
  have h_mk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x :=
    fun x y z => by simp [BraidClosure.mkR3]
  have h_mk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y :=
    fun x y z => by simp [BraidClosure.mkR3]
  have h_mk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z :=
    fun x y z => by simp [BraidClosure.mkR3]
  have h_mk_basis : ∀ x y z : ℝ,
      BraidClosure.mkR3 x y z =
        x • BraidClosure.mkR3 1 0 0 +
        y • BraidClosure.mkR3 0 1 0 +
        z • BraidClosure.mkR3 0 0 1 := by
    intro x y z
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3]
  let pr0 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let pr1 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  let pr2 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have h_smooth_deriv : ∀ f : ℝ → R3,
      ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
    intro f hf
    have hf1 : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) f := by simpa using hf
    exact (contDiff_succ_iff_deriv.mp hf1).2.2
  have h_per_deriv : ∀ f : ℝ → R3,
      (∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ) →
      ∀ θ : ℝ, deriv f (θ + 2 * Real.pi) = deriv f θ := by
    intro f hf θ
    have hfn : (fun s : ℝ => f (s + 2 * Real.pi)) = f := funext hf
    calc deriv f (θ + 2 * Real.pi)
        = deriv (fun s : ℝ => f (s + 2 * Real.pi)) θ :=
          (deriv_comp_add_const f (2 * Real.pi) θ).symm
      _ = deriv f θ := by rw [hfn]
  have h_per_int : ∀ {α : Type} (g : ℝ → α),
      (∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) →
      ∀ k : ℤ, ∀ θ : ℝ, g (θ + (k : ℝ) * (2 * Real.pi)) = g θ := by
    intro α g hg k θ
    have h_nat : ∀ n : ℕ, ∀ y : ℝ, g (y + (n : ℝ) * (2 * Real.pi)) = g y := by
      intro n
      induction n with
      | zero => intro y; simp
      | succ n ih =>
        intro y
        have h_eq : y + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
            (y + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [h_eq, hg, ih]
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using h_nat n θ
    · rw [Int.cast_neg, Int.cast_natCast]
      have h_eq : (θ + -(n : ℝ) * (2 * Real.pi)) + (n : ℝ) * (2 * Real.pi) = θ := by ring
      calc g (θ + -(n : ℝ) * (2 * Real.pi))
          = g ((θ + -(n : ℝ) * (2 * Real.pi)) + (n : ℝ) * (2 * Real.pi)) := (h_nat n _).symm
        _ = g θ := congrArg g h_eq
  have h_mod_Ico : ∀ θ : ℝ,
      θ - (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    intro θ
    refine ⟨?_, ?_⟩
    · have h1 := (le_div_iff₀ hpi2).mp (Int.floor_le (θ / (2 * Real.pi)))
      linarith
    · have h2 := (div_lt_iff₀ hpi2).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
      linarith
  have hIcc_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, hpi2.le⟩
  have h_max_per : ∀ g : ℝ → ℝ, Continuous g →
      (∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : ℝ, g θ ≤ M := by
    intro g hg_cont hg_per
    obtain ⟨θ_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hg_cont.continuousOn
    refine ⟨max (g θ_max) 0, le_max_right _ _, fun θ => ?_⟩
    let k : ℤ := Int.floor (θ / (2 * Real.pi))
    let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hθ_eq : θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
    have hθ₀_Icc : θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := Set.Ico_subset_Icc_self (h_mod_Ico θ)
    rw [hθ_eq, h_per_int g hg_per k θ₀]
    exact le_trans (hmax hθ₀_Icc) (le_max_left _ _)
  have h_min_per_pos : ∀ g : ℝ → ℝ, Continuous g →
      (∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) →
      (∀ θ : ℝ, 0 < g θ) →
      ∃ m : ℝ, 0 < m ∧ ∀ θ : ℝ, m ≤ g θ := by
    intro g hg_cont hg_per hg_pos
    obtain ⟨θ_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hg_cont.continuousOn
    refine ⟨g θ_min, hg_pos θ_min, fun θ => ?_⟩
    let k : ℤ := Int.floor (θ / (2 * Real.pi))
    let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hθ_eq : θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
    have hθ₀_Icc : θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := Set.Ico_subset_Icc_self (h_mod_Ico θ)
    rw [hθ_eq, h_per_int g hg_per k θ₀]
    exact hmin hθ₀_Icc
  have h_disk_tendsto : ∀ {φ : ℕ → ℕ} (hφ : StrictMono φ) (z : ℕ → ℝ × ℝ),
      (∀ m : ℕ, z m ∈ openDisk2 (1 / ((m : ℝ) + 1))) →
      Filter.Tendsto (fun k => (z (φ k)).1) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k => (z (φ k)).2) Filter.atTop (nhds 0) := by
    intro φ hφ z hz
    have h_inv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have h_neg_inv : Filter.Tendsto (fun k : ℕ => -((1 : ℝ) / ((φ k : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      simpa using h_inv.neg
    have hb1_lo : ∀ k : ℕ, -((1 : ℝ) / ((φ k : ℝ) + 1)) ≤ (z (φ k)).1 := by
      intro k
      have hk := hz (φ k)
      change (z (φ k)).1 ^ 2 + (z (φ k)).2 ^ 2 < (1 / ((φ k : ℝ) + 1)) ^ 2 at hk
      have hpos : (0 : ℝ) < 1 / ((φ k : ℝ) + 1) := by positivity
      nlinarith
    have hb1_hi : ∀ k : ℕ, (z (φ k)).1 ≤ (1 : ℝ) / ((φ k : ℝ) + 1) := by
      intro k
      have hk := hz (φ k)
      change (z (φ k)).1 ^ 2 + (z (φ k)).2 ^ 2 < (1 / ((φ k : ℝ) + 1)) ^ 2 at hk
      have hpos : (0 : ℝ) < 1 / ((φ k : ℝ) + 1) := by positivity
      nlinarith
    have hb2_lo : ∀ k : ℕ, -((1 : ℝ) / ((φ k : ℝ) + 1)) ≤ (z (φ k)).2 := by
      intro k
      have hk := hz (φ k)
      change (z (φ k)).1 ^ 2 + (z (φ k)).2 ^ 2 < (1 / ((φ k : ℝ) + 1)) ^ 2 at hk
      have hpos : (0 : ℝ) < 1 / ((φ k : ℝ) + 1) := by positivity
      nlinarith
    have hb2_hi : ∀ k : ℕ, (z (φ k)).2 ≤ (1 : ℝ) / ((φ k : ℝ) + 1) := by
      intro k
      have hk := hz (φ k)
      change (z (φ k)).1 ^ 2 + (z (φ k)).2 ^ 2 < (1 / ((φ k : ℝ) + 1)) ^ 2 at hk
      have hpos : (0 : ℝ) < 1 / ((φ k : ℝ) + 1) := by positivity
      nlinarith
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le h_neg_inv h_inv hb1_lo hb1_hi,
      tendsto_of_tendsto_of_tendsto_of_le_of_le h_neg_inv h_inv hb2_lo hb2_hi⟩

  
  let T : ℝ → R3 := deriv K.curve
  let N : ℝ → R3 := fun θ => crossR3 (T θ) (W θ)
  let W' : ℝ → R3 := deriv W
  let N' : ℝ → R3 := deriv N
  have hTSmooth : ContDiff ℝ (⊤ : ℕ∞) T := h_smooth_deriv K.curve K.smooth
  have hTPer : ∀ θ : ℝ, T (θ + 2 * Real.pi) = T θ := h_per_deriv K.curve K.periodic
  have hNSmooth : ContDiff ℝ (⊤ : ℕ∞) N := by
    have h_eq : N = fun θ =>
        ((T θ 1 * W θ 2 - T θ 2 * W θ 1) • BraidClosure.mkR3 1 0 0 +
         (T θ 2 * W θ 0 - T θ 0 * W θ 2) • BraidClosure.mkR3 0 1 0) +
        (T θ 0 * W θ 1 - T θ 1 * W θ 0) • BraidClosure.mkR3 0 0 1 := by
      funext θ
      dsimp [N, crossR3]
      rw [h_mk_basis]
    rw [h_eq]
    have t0 := pr0.contDiff.comp hTSmooth
    have t1 := pr1.contDiff.comp hTSmooth
    have t2 := pr2.contDiff.comp hTSmooth
    have w0 := pr0.contDiff.comp hWSmooth
    have w1 := pr1.contDiff.comp hWSmooth
    have w2 := pr2.contDiff.comp hWSmooth
    exact ((((t1.mul w2).sub (t2.mul w1)).smul contDiff_const).add
      (((t2.mul w0).sub (t0.mul w2)).smul contDiff_const)).add
      (((t0.mul w1).sub (t1.mul w0)).smul contDiff_const)
  have hNPer : ∀ θ : ℝ, N (θ + 2 * Real.pi) = N θ := by
    intro θ
    dsimp [N]
    rw [hTPer θ, hWPer θ]
  have hW'Smooth : ContDiff ℝ (⊤ : ℕ∞) W' := h_smooth_deriv W hWSmooth
  have hW'Per : ∀ θ : ℝ, W' (θ + 2 * Real.pi) = W' θ := h_per_deriv W hWPer
  have hN'Smooth : ContDiff ℝ (⊤ : ℕ∞) N' := h_smooth_deriv N hNSmooth
  have hN'Per : ∀ θ : ℝ, N' (θ + 2 * Real.pi) = N' θ := h_per_deriv N hNPer

  have h_det3_cont : ∀ u v w : ℝ → R3,
      Continuous u → Continuous v → Continuous w →
      Continuous (fun θ => det3Vec (u θ) (v θ) (w θ)) := by
    intro u v w hu hv hw
    dsimp [det3Vec]
    have u0 := pr0.continuous.comp hu
    have u1 := pr1.continuous.comp hu
    have u2 := pr2.continuous.comp hu
    have v0 := pr0.continuous.comp hv
    have v1 := pr1.continuous.comp hv
    have v2 := pr2.continuous.comp hv
    have w0 := pr0.continuous.comp hw
    have w1 := pr1.continuous.comp hw
    have w2 := pr2.continuous.comp hw
    exact ((u0.mul ((v1.mul w2).sub (v2.mul w1))).sub
      (u1.mul ((v0.mul w2).sub (v2.mul w0)))).add
      (u2.mul ((v0.mul w1).sub (v1.mul w0)))

  have hDetCross : ∀ u v : R3,
      det3Vec u v (crossR3 u v) =
        (u 1 * v 2 - u 2 * v 1) ^ 2 +
        (u 2 * v 0 - u 0 * v 2) ^ 2 +
        (u 0 * v 1 - u 1 * v 0) ^ 2 := by
    intro u v
    simp [det3Vec, crossR3, BraidClosure.mkR3]
    ring

  let D₀ : ℝ → ℝ := fun θ => det3Vec (T θ) (W θ) (N θ)
  have hD₀_pos : ∀ θ : ℝ, 0 < D₀ θ := by
    intro θ
    dsimp [D₀, N]
    rw [hDetCross]
    have hpos : 0 < (T θ 0 * W θ 1 - T θ 1 * W θ 0) ^ 2 := sq_pos_of_pos (hCrossPos θ)
    positivity
  have hD₀_cont : Continuous D₀ :=
    h_det3_cont T W N hTSmooth.continuous hWSmooth.continuous hNSmooth.continuous
  have hD₀_per : ∀ θ : ℝ, D₀ (θ + 2 * Real.pi) = D₀ θ := by
    intro θ; dsimp [D₀]; rw [hTPer θ, hWPer θ, hNPer θ]
  obtain ⟨m_det, hm_det_pos, hm_det_le⟩ := h_min_per_pos D₀ hD₀_cont hD₀_per hD₀_pos

  let E_det : ℝ → ℝ := fun θ =>
    |det3Vec (W' θ) (W θ) (N θ)| + |det3Vec (N' θ) (W θ) (N θ)|
  have hE_det_cont : Continuous E_det :=
    ((h_det3_cont W' W N hW'Smooth.continuous hWSmooth.continuous hNSmooth.continuous).abs).add
      ((h_det3_cont N' W N hN'Smooth.continuous hWSmooth.continuous hNSmooth.continuous).abs)
  have hE_det_per : ∀ θ : ℝ, E_det (θ + 2 * Real.pi) = E_det θ := by
    intro θ; dsimp [E_det]; rw [hW'Per θ, hN'Per θ, hWPer θ, hNPer θ]
  obtain ⟨M_det, hM_det_nn, hE_det_le⟩ := h_max_per E_det hE_det_cont hE_det_per

  let r_det : ℝ := m_det / (2 * (M_det + 1))
  have hr_det_pos : 0 < r_det := by dsimp [r_det]; positivity

  
  let τ_R3 : R3 → R3 := fun q => K.curve (q 0) + (q 1) • W (q 0) + (q 2) • N (q 0)
  let τ_un : ℝ × (ℝ × ℝ) → R3 := fun p => K.curve p.1 + p.2.1 • W p.1 + p.2.2 • N p.1
  have hτ_R3_smooth : ContDiff ℝ (⊤ : ℕ∞) τ_R3 :=
    ((K.smooth.comp pr0.contDiff).add
      (pr1.contDiff.smul (hWSmooth.comp pr0.contDiff))).add
      (pr2.contDiff.smul (hNSmooth.comp pr0.contDiff))
  have hτ_un_smooth : ContDiff ℝ (⊤ : ℕ∞) τ_un :=
    ((K.smooth.comp contDiff_fst).add
      ((contDiff_fst.comp contDiff_snd).smul (hWSmooth.comp contDiff_fst))).add
      ((contDiff_snd.comp contDiff_snd).smul (hNSmooth.comp contDiff_fst))
  have hτ_un_eq_R3 : ∀ (θ : ℝ) (z : ℝ × ℝ),
      τ_un (θ, z) = τ_R3 (BraidClosure.mkR3 θ z.1 z.2) := by
    intro θ z
    dsimp [τ_un, τ_R3]
    rw [h_mk0, h_mk1, h_mk2]
  have hτ_un_per : ∀ (θ : ℝ) (z : ℝ × ℝ), τ_un (θ + 2 * Real.pi, z) = τ_un (θ, z) := by
    intro θ z
    dsimp [τ_un]
    rw [K.periodic θ, hWPer θ, hNPer θ]

  have h_local_chart : ∀ θ : ℝ,
      ∃ ψ : OpenPartialHomeomorph R3 R3,
        (ψ : R3 → R3) = τ_R3 ∧ BraidClosure.mkR3 θ 0 0 ∈ ψ.source := by
    intro θ
    let q_θ : R3 := BraidClosure.mkR3 θ 0 0
    have hq0 : pr0 q_θ = θ := h_mk0 θ 0 0
    have hq0' : q_θ 0 = θ := h_mk0 θ 0 0
    have hq1 : pr1 q_θ = 0 := h_mk1 θ 0 0
    have hq2 : pr2 q_θ = 0 := h_mk2 θ 0 0
    have hd_curve : ∀ (g : ℝ → R3), ContDiff ℝ (⊤ : ℕ∞) g →
        HasFDerivAt (fun q : R3 => g (q 0)) (pr0.smulRight (deriv g θ)) q_θ := by
      intro g hg
      have hd1 : HasDerivAt g (deriv g (pr0 q_θ)) (pr0 q_θ) :=
        (hg.differentiable (by simp) (pr0 q_θ)).hasDerivAt
      have hd2 : HasFDerivAt (fun q : R3 => g (pr0 q))
          (((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv g (pr0 q_θ))).comp pr0) q_θ :=
        hd1.hasFDerivAt.comp q_θ pr0.hasFDerivAt
      have h_clm : ((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv g (pr0 q_θ))).comp pr0 =
          pr0.smulRight (deriv g θ) := by
        ext v; simp [hq0]
      rw [h_clm] at hd2
      exact hd2
    have hd_K := hd_curve K.curve K.smooth
    have hd_W := hd_curve W hWSmooth
    have hd_N := hd_curve N hNSmooth
    have hd_term1 : HasFDerivAt (fun q : R3 => (q 1) • W (q 0)) (pr1.smulRight (W θ)) q_θ := by
      have hd := pr1.hasFDerivAt.smul hd_W
      have h_clm : (pr1 q_θ) • pr0.smulRight (deriv W θ) + pr1.smulRight (W (q_θ 0)) =
          pr1.smulRight (W θ) := by
        ext v; simp [hq1, hq0']
      rw [h_clm] at hd
      exact hd
    have hd_term2 : HasFDerivAt (fun q : R3 => (q 2) • N (q 0)) (pr2.smulRight (N θ)) q_θ := by
      have hd := pr2.hasFDerivAt.smul hd_N
      have h_clm : (pr2 q_θ) • pr0.smulRight (deriv N θ) + pr2.smulRight (N (q_θ 0)) =
          pr2.smulRight (N θ) := by
        ext v; simp [hq2, hq0']
      rw [h_clm] at hd
      exact hd
    let M_θ : R3 →L[ℝ] R3 := pr0.smulRight (T θ) + pr1.smulRight (W θ) + pr2.smulRight (N θ)
    have hd_M : HasFDerivAt τ_R3 M_θ q_θ := (hd_K.add hd_term1).add hd_term2
    have hM_apply : ∀ v : R3, M_θ v = (v 0) • T θ + (v 1) • W θ + (v 2) • N θ := by
      intro v; simp [M_θ, pr0, pr1, pr2]
    have hM_inj : Function.Injective M_θ := by
      intro v₁ v₂ hv_eq
      let v : R3 := v₁ - v₂
      have hv : M_θ v = 0 := by simp [v, map_sub, hv_eq]
      have hD_ne : D₀ θ ≠ 0 := ne_of_gt (hD₀_pos θ)
      have hc0 : det3Vec (M_θ v) (W θ) (N θ) = (v 0) * D₀ θ := by
        rw [hM_apply v]; dsimp [D₀]; simp [det3Vec]; ring
      have hc1 : det3Vec (T θ) (M_θ v) (N θ) = (v 1) * D₀ θ := by
        rw [hM_apply v]; dsimp [D₀]; simp [det3Vec]; ring
      have hc2 : det3Vec (T θ) (W θ) (M_θ v) = (v 2) * D₀ θ := by
        rw [hM_apply v]; dsimp [D₀]; simp [det3Vec]; ring
      have hz0 : det3Vec (0 : R3) (W θ) (N θ) = 0 := by simp [det3Vec]
      have hz1 : det3Vec (T θ) (0 : R3) (N θ) = 0 := by simp [det3Vec]
      have hz2 : det3Vec (T θ) (W θ) (0 : R3) = 0 := by simp [det3Vec]
      rw [hv, hz0] at hc0
      rw [hv, hz1] at hc1
      rw [hv, hz2] at hc2
      have hv0 : v 0 = 0 := (mul_eq_zero.mp hc0.symm).resolve_right hD_ne
      have hv1 : v 1 = 0 := (mul_eq_zero.mp hc1.symm).resolve_right hD_ne
      have hv2 : v 2 = 0 := (mul_eq_zero.mp hc2.symm).resolve_right hD_ne
      have hv_zero : v = 0 := by
        ext i; fin_cases i
        · exact hv0
        · exact hv1
        · exact hv2
      exact sub_eq_zero.mp hv_zero
    have hM_surj : Function.Surjective M_θ :=
      (LinearMap.injective_iff_surjective (f := M_θ.toLinearMap)).mp hM_inj
    let e_θ : R3 ≃L[ℝ] R3 :=
      (LinearEquiv.ofBijective M_θ.toLinearMap ⟨hM_inj, hM_surj⟩).toContinuousLinearEquiv
    have he_eq : (e_θ : R3 →L[ℝ] R3) = M_θ := by ext v; rfl
    have hf_cd : ContDiffAt ℝ (⊤ : ℕ∞) τ_R3 q_θ := hτ_R3_smooth.contDiffAt
    have hf_der : HasFDerivAt τ_R3 (e_θ : R3 →L[ℝ] R3) q_θ := he_eq ▸ hd_M
    let ψ : OpenPartialHomeomorph R3 R3 :=
      ContDiffAt.toOpenPartialHomeomorph τ_R3 hf_cd hf_der (by simp)
    exact ⟨ψ,
      ContDiffAt.toOpenPartialHomeomorph_coe hf_cd hf_der (by simp),
      ContDiffAt.mem_toOpenPartialHomeomorph_source hf_cd hf_der (by simp)⟩

  have h_mk_tendsto : ∀ (θ_seq : ℕ → ℝ) (z_seq : ℕ → ℝ × ℝ) (θ_lim : ℝ),
      Filter.Tendsto θ_seq Filter.atTop (nhds θ_lim) →
      Filter.Tendsto (fun k => (z_seq k).1) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun k => (z_seq k).2) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun k => BraidClosure.mkR3 (θ_seq k) (z_seq k).1 (z_seq k).2)
        Filter.atTop (nhds (BraidClosure.mkR3 θ_lim 0 0)) := by
    intro θ_seq z_seq θ_lim hθ hz1 hz2
    have hfn : (fun k => BraidClosure.mkR3 (θ_seq k) (z_seq k).1 (z_seq k).2) =
        fun k =>
          (θ_seq k) • BraidClosure.mkR3 1 0 0 +
          (z_seq k).1 • BraidClosure.mkR3 0 1 0 +
          (z_seq k).2 • BraidClosure.mkR3 0 0 1 :=
      funext fun k => h_mk_basis _ _ _
    rw [hfn, h_mk_basis θ_lim 0 0]
    exact ((hθ.smul tendsto_const_nhds).add (hz1.smul tendsto_const_nhds)).add
      (hz2.smul tendsto_const_nhds)

  have h_exists_m₁ : ∃ m₁ : ℕ,
      Set.InjOn τ_un (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 (1 / ((m₁ : ℝ) + 1)))) := by
    by_contra! h_not_inj
    have h_pair : ∀ m : ℕ, ∃ pq : (ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ)),
        pq.1 ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 (1 / ((m : ℝ) + 1))) ∧
        pq.2 ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 (1 / ((m : ℝ) + 1))) ∧
        τ_un pq.1 = τ_un pq.2 ∧ pq.1 ≠ pq.2 := by
      intro m
      have hm := h_not_inj m
      unfold Set.InjOn at hm
      push_neg at hm
      obtain ⟨p, hp, q, hq, hτpq, hpq⟩ := hm
      exact ⟨(p, q), hp, hq, hτpq, hpq⟩
    let pq : ℕ → (ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ)) := fun m => Classical.choose (h_pair m)
    have hpq : ∀ m : ℕ,
        (pq m).1 ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 (1 / ((m : ℝ) + 1))) ∧
        (pq m).2 ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 (1 / ((m : ℝ) + 1))) ∧
        τ_un (pq m).1 = τ_un (pq m).2 ∧ (pq m).1 ≠ (pq m).2 :=
      fun m => Classical.choose_spec (h_pair m)
    have hθ_mem : ∀ m : ℕ,
        ((pq m).1.1, (pq m).2.1) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      fun m => ⟨Set.Ico_subset_Icc_self (hpq m).1.1, Set.Ico_subset_Icc_self (hpq m).2.1.1⟩
    obtain ⟨⟨θ₁_lim, θ₂_lim⟩, ⟨hθ₁_Icc, hθ₂_Icc⟩, φ, hφ_mono, hθ_tend⟩ :=
      (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hθ_mem
    have hθ₁_tend : Filter.Tendsto (fun k => (pq (φ k)).1.1) Filter.atTop (nhds θ₁_lim) :=
      (continuous_fst.tendsto _).comp hθ_tend
    have hθ₂_tend : Filter.Tendsto (fun k => (pq (φ k)).2.1) Filter.atTop (nhds θ₂_lim) :=
      (continuous_snd.tendsto _).comp hθ_tend
    obtain ⟨hz₁_1, hz₁_2⟩ := h_disk_tendsto hφ_mono (fun m => (pq m).1.2) (fun m => (hpq m).1.2)
    obtain ⟨hz₂_1, hz₂_2⟩ := h_disk_tendsto hφ_mono (fun m => (pq m).2.2) (fun m => (hpq m).2.1.2)
    have hp₁_tend : Filter.Tendsto
        (fun k => BraidClosure.mkR3 (pq (φ k)).1.1 (pq (φ k)).1.2.1 (pq (φ k)).1.2.2)
        Filter.atTop (nhds (BraidClosure.mkR3 θ₁_lim 0 0)) :=
      h_mk_tendsto _ _ _ hθ₁_tend hz₁_1 hz₁_2
    have hp₂_tend : Filter.Tendsto
        (fun k => BraidClosure.mkR3 (pq (φ k)).2.1 (pq (φ k)).2.2.1 (pq (φ k)).2.2.2)
        Filter.atTop (nhds (BraidClosure.mkR3 θ₂_lim 0 0)) :=
      h_mk_tendsto _ _ _ hθ₂_tend hz₂_1 hz₂_2
    have hτ₁_tend : Filter.Tendsto (fun k => τ_un (pq (φ k)).1)
        Filter.atTop (nhds (τ_R3 (BraidClosure.mkR3 θ₁_lim 0 0))) := by
      have hfn : (fun k => τ_un (pq (φ k)).1) =
          fun k => τ_R3 (BraidClosure.mkR3 (pq (φ k)).1.1 (pq (φ k)).1.2.1 (pq (φ k)).1.2.2) :=
        funext fun k => hτ_un_eq_R3 _ _
      rw [hfn]
      exact (hτ_R3_smooth.continuous.tendsto _).comp hp₁_tend
    have hτ₂_tend : Filter.Tendsto (fun k => τ_un (pq (φ k)).2)
        Filter.atTop (nhds (τ_R3 (BraidClosure.mkR3 θ₂_lim 0 0))) := by
      have hfn : (fun k => τ_un (pq (φ k)).2) =
          fun k => τ_R3 (BraidClosure.mkR3 (pq (φ k)).2.1 (pq (φ k)).2.2.1 (pq (φ k)).2.2.2) :=
        funext fun k => hτ_un_eq_R3 _ _
      rw [hfn]
      exact (hτ_R3_smooth.continuous.tendsto _).comp hp₂_tend
    have hτ_seq_eq : (fun k => τ_un (pq (φ k)).1) = (fun k => τ_un (pq (φ k)).2) :=
      funext fun k => (hpq (φ k)).2.2.1
    have hK_lim_eq : K.curve θ₁_lim = K.curve θ₂_lim := by
      have hlim := tendsto_nhds_unique (hτ_seq_eq ▸ hτ₁_tend) hτ₂_tend
      dsimp [τ_R3] at hlim
      rw [h_mk0, h_mk1, h_mk2, h_mk0, h_mk1, h_mk2] at hlim
      simpa using hlim
    let red : ℝ → ℝ := fun a => if a = 2 * Real.pi then 0 else a
    have hred_Ico : ∀ a ∈ Set.Icc (0 : ℝ) (2 * Real.pi), red a ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      intro a ha
      dsimp [red]
      split_ifs with h
      · exact ⟨le_rfl, hpi2⟩
      · exact ⟨ha.1, lt_of_le_of_ne ha.2 h⟩
    have hred_K : ∀ a : ℝ, K.curve (red a) = K.curve a := by
      intro a
      dsimp [red]
      split_ifs with h
      · rw [h, show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, K.periodic 0]
      · rfl
    have hred_eq : red θ₁_lim = red θ₂_lim := by
      apply K.injOn (hred_Ico θ₁_lim hθ₁_Icc) (hred_Ico θ₂_lim hθ₂_Icc)
      rw [hred_K, hred_K, hK_lim_eq]
    by_cases hθ_same : θ₁_lim = θ₂_lim
    · obtain ⟨ψ, hψ_coe, hψ_mem⟩ := h_local_chart θ₁_lim
      have hnhds : ψ.source ∈ nhds (BraidClosure.mkR3 θ₁_lim 0 0) :=
        ψ.open_source.mem_nhds hψ_mem
      have hev₁ := hp₁_tend.eventually hnhds
      have hev₂ := (hθ_same ▸ hp₂_tend).eventually hnhds
      obtain ⟨k₀, hk₁, hk₂⟩ := (hev₁.and hev₂).exists
      have hψ_eq : ψ (BraidClosure.mkR3 (pq (φ k₀)).1.1 (pq (φ k₀)).1.2.1 (pq (φ k₀)).1.2.2) =
          ψ (BraidClosure.mkR3 (pq (φ k₀)).2.1 (pq (φ k₀)).2.2.1 (pq (φ k₀)).2.2.2) := by
        rw [hψ_coe, ← hτ_un_eq_R3, ← hτ_un_eq_R3]
        exact (hpq (φ k₀)).2.2.1
      have hmk_eq := ψ.injOn hk₁ hk₂ hψ_eq
      have heq1 : (pq (φ k₀)).1.1 = (pq (φ k₀)).2.1 := by
        have := congrArg (fun v : R3 => v 0) hmk_eq
        simpa [h_mk0] using this
      have heq2 : (pq (φ k₀)).1.2.1 = (pq (φ k₀)).2.2.1 := by
        have := congrArg (fun v : R3 => v 1) hmk_eq
        simpa [h_mk1] using this
      have heq3 : (pq (φ k₀)).1.2.2 = (pq (φ k₀)).2.2.2 := by
        have := congrArg (fun v : R3 => v 2) hmk_eq
        simpa [h_mk2] using this
      apply (hpq (φ k₀)).2.2.2
      exact Prod.ext heq1 (Prod.ext heq2 heq3)
    · obtain ⟨ψ, hψ_coe, hψ_mem⟩ := h_local_chart (2 * Real.pi)
      have hnhds : ψ.source ∈ nhds (BraidClosure.mkR3 (2 * Real.pi) 0 0) :=
        ψ.open_source.mem_nhds hψ_mem
      by_cases h1_2pi : θ₁_lim = 2 * Real.pi
      · have h2_ne : θ₂_lim ≠ 2 * Real.pi := fun h2 => hθ_same (h1_2pi.trans h2.symm)
        have h2_zero : θ₂_lim = 0 := by
          dsimp [red] at hred_eq
          rw [if_pos h1_2pi, if_neg h2_ne] at hred_eq
          exact hred_eq.symm
        have hp₂_shift : Filter.Tendsto
            (fun k => BraidClosure.mkR3 ((pq (φ k)).2.1 + 2 * Real.pi)
              (pq (φ k)).2.2.1 (pq (φ k)).2.2.2)
            Filter.atTop (nhds (BraidClosure.mkR3 (2 * Real.pi) 0 0)) := by
          have hθ₂_sh : Filter.Tendsto (fun k => (pq (φ k)).2.1 + 2 * Real.pi)
              Filter.atTop (nhds (2 * Real.pi)) := by
            simpa [h2_zero] using hθ₂_tend.add tendsto_const_nhds
          exact h_mk_tendsto _ _ _ hθ₂_sh hz₂_1 hz₂_2
        have hev₁ := (h1_2pi ▸ hp₁_tend).eventually hnhds
        have hev₂ := hp₂_shift.eventually hnhds
        obtain ⟨k₀, hk₁, hk₂⟩ := (hev₁.and hev₂).exists
        have hψ_eq : ψ (BraidClosure.mkR3 (pq (φ k₀)).1.1 (pq (φ k₀)).1.2.1 (pq (φ k₀)).1.2.2) =
            ψ (BraidClosure.mkR3 ((pq (φ k₀)).2.1 + 2 * Real.pi)
              (pq (φ k₀)).2.2.1 (pq (φ k₀)).2.2.2) := by
          rw [hψ_coe, ← hτ_un_eq_R3, ← hτ_un_eq_R3, hτ_un_per]
          exact (hpq (φ k₀)).2.2.1
        have hmk_eq := ψ.injOn hk₁ hk₂ hψ_eq
        have heq1 : (pq (φ k₀)).1.1 = (pq (φ k₀)).2.1 + 2 * Real.pi := by
          have := congrArg (fun v : R3 => v 0) hmk_eq
          simpa [h_mk0] using this
        have hlt1 : (pq (φ k₀)).1.1 < 2 * Real.pi := (hpq (φ k₀)).1.1.2
        have hge2 : 0 ≤ (pq (φ k₀)).2.1 := (hpq (φ k₀)).2.1.1.1
        linarith
      · have h2_2pi : θ₂_lim = 2 * Real.pi := by
          by_contra h2_ne
          dsimp [red] at hred_eq
          rw [if_neg h1_2pi, if_neg h2_ne] at hred_eq
          exact hθ_same hred_eq
        have h1_zero : θ₁_lim = 0 := by
          dsimp [red] at hred_eq
          rw [if_neg h1_2pi, if_pos h2_2pi] at hred_eq
          exact hred_eq
        have hp₁_shift : Filter.Tendsto
            (fun k => BraidClosure.mkR3 ((pq (φ k)).1.1 + 2 * Real.pi)
              (pq (φ k)).1.2.1 (pq (φ k)).1.2.2)
            Filter.atTop (nhds (BraidClosure.mkR3 (2 * Real.pi) 0 0)) := by
          have hθ₁_sh : Filter.Tendsto (fun k => (pq (φ k)).1.1 + 2 * Real.pi)
              Filter.atTop (nhds (2 * Real.pi)) := by
            simpa [h1_zero] using hθ₁_tend.add tendsto_const_nhds
          exact h_mk_tendsto _ _ _ hθ₁_sh hz₁_1 hz₁_2
        have hev₁ := hp₁_shift.eventually hnhds
        have hev₂ := (h2_2pi ▸ hp₂_tend).eventually hnhds
        obtain ⟨k₀, hk₁, hk₂⟩ := (hev₁.and hev₂).exists
        have hψ_eq : ψ (BraidClosure.mkR3 ((pq (φ k₀)).1.1 + 2 * Real.pi)
            (pq (φ k₀)).1.2.1 (pq (φ k₀)).1.2.2) =
            ψ (BraidClosure.mkR3 (pq (φ k₀)).2.1 (pq (φ k₀)).2.2.1 (pq (φ k₀)).2.2.2) := by
          rw [hψ_coe, ← hτ_un_eq_R3, ← hτ_un_eq_R3, hτ_un_per]
          exact (hpq (φ k₀)).2.2.1
        have hmk_eq := ψ.injOn hk₁ hk₂ hψ_eq
        have heq1 : (pq (φ k₀)).1.1 + 2 * Real.pi = (pq (φ k₀)).2.1 := by
          have := congrArg (fun v : R3 => v 0) hmk_eq
          simpa [h_mk0] using this
        have hge1 : 0 ≤ (pq (φ k₀)).1.1 := (hpq (φ k₀)).1.1.1
        have hlt2 : (pq (φ k₀)).2.1 < 2 * Real.pi := (hpq (φ k₀)).2.1.1.2
        linarith
  obtain ⟨m₁, hInj_un⟩ := h_exists_m₁

  have h_exists_m₃ : ∃ m₃ : ℕ,
      Disjoint (τ_un '' Set.prod Set.univ (openDisk2 (1 / ((m₃ : ℝ) + 1)))) avoid := by
    by_contra! h_not_disj
    have h_wit : ∀ m : ℕ, ∃ p : ℝ × (ℝ × ℝ),
        p.1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
        p.2 ∈ openDisk2 (1 / ((m : ℝ) + 1)) ∧
        τ_un p ∈ avoid := by
      intro m
      obtain ⟨y, ⟨⟨θ, z⟩, ⟨_, hz⟩, rfl⟩, hy_av⟩ := Set.not_disjoint_iff.mp (h_not_disj m)
      let k : ℤ := Int.floor (θ / (2 * Real.pi))
      let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hθ_eq : θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
      have hτ_eq : τ_un (θ₀, z) = τ_un (θ, z) := by
        rw [hθ_eq]
        exact (h_per_int (fun s => τ_un (s, z)) (fun s => hτ_un_per s z) k θ₀).symm
      exact ⟨(θ₀, z), Set.Ico_subset_Icc_self (h_mod_Ico θ), hz, hτ_eq ▸ hy_av⟩
    let pw : ℕ → ℝ × (ℝ × ℝ) := fun m => Classical.choose (h_wit m)
    have hpw : ∀ m : ℕ,
        (pw m).1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
        (pw m).2 ∈ openDisk2 (1 / ((m : ℝ) + 1)) ∧
        τ_un (pw m) ∈ avoid :=
      fun m => Classical.choose_spec (h_wit m)
    obtain ⟨θ_lim, _, φ, hφ_mono, hθ_tend⟩ :=
      isCompact_Icc.tendsto_subseq (fun m => (hpw m).1)
    obtain ⟨hz1, hz2⟩ := h_disk_tendsto hφ_mono (fun m => (pw m).2) (fun m => (hpw m).2.1)
    have hp_tend := h_mk_tendsto _ _ _ hθ_tend hz1 hz2
    have hτ_tend : Filter.Tendsto (fun k => τ_un (pw (φ k)))
        Filter.atTop (nhds (K.curve θ_lim)) := by
      have hfn : (fun k => τ_un (pw (φ k))) =
          fun k => τ_R3 (BraidClosure.mkR3 (pw (φ k)).1 (pw (φ k)).2.1 (pw (φ k)).2.2) :=
        funext fun k => hτ_un_eq_R3 _ _
      have hlim_val : τ_R3 (BraidClosure.mkR3 θ_lim 0 0) = K.curve θ_lim := by
        dsimp [τ_R3]
        rw [h_mk0, h_mk1, h_mk2]
        simp
      rw [hfn, ← hlim_val]
      exact (hτ_R3_smooth.continuous.tendsto _).comp hp_tend
    have hK_av : K.curve θ_lim ∈ avoid :=
      hClosed.mem_of_tendsto hτ_tend (Filter.Eventually.of_forall fun k => (hpw (φ k)).2.2)
    exact Set.disjoint_left.mp hDisjAv ⟨θ_lim, rfl⟩ hK_av
  obtain ⟨m₃, hDisj_un⟩ := h_exists_m₃

  obtain ⟨M_WN, hM_WN_nn, hM_WN_le⟩ :=
    h_max_per (fun θ => ‖W θ‖ + ‖N θ‖)
      (hWSmooth.continuous.norm.add hNSmooth.continuous.norm)
      (fun θ => by rw [hWPer θ, hNPer θ])
  let r_obs : ℝ := r_max / (M_WN + 1)
  have hr_obs_pos : 0 < r_obs := by dsimp [r_obs]; positivity

  
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have h_exists_m₂ : ∃ m₂ : ℕ,
      ∀ ρ ∈ Set.Ioc (0 : ℝ) (1 / ((m₂ : ℝ) + 1)),
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ,
        K.curve s ≠ K.curve t + ρ • ((1 - u) • W t + u • e₂) := by
    by_contra! h_coll
    have h_wit2 : ∀ m : ℕ, ∃ q : ℝ × ((ℝ × ℝ) × ℝ),
        0 < q.1 ∧ q.1 ≤ 1 / ((m : ℝ) + 1) ∧
        q.2.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        q.2.1.2 ∈ Set.Icc (-Real.pi) (3 * Real.pi) ∧
        q.2.2 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
        |q.2.1.2 - q.2.2| ≤ Real.pi ∧
        K.curve q.2.1.2 = K.curve q.2.2 + q.1 • ((1 - q.2.1.1) • W q.2.2 + q.2.1.1 • e₂) := by
      intro m
      obtain ⟨ρ, ⟨hρ0, hρ1⟩, u, hu, s, t, heq⟩ := h_coll m
      let kt : ℤ := Int.floor (t / (2 * Real.pi))
      let t' : ℝ := t - (kt : ℝ) * (2 * Real.pi)
      have ht_eq : t = t' + (kt : ℝ) * (2 * Real.pi) := by dsimp [t']; ring
      have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := Set.Ico_subset_Icc_self (h_mod_Ico t)
      let ks : ℤ := Int.floor ((s - t' + Real.pi) / (2 * Real.pi))
      let s' : ℝ := s - (ks : ℝ) * (2 * Real.pi)
      have hs_eq : s = s' + (ks : ℝ) * (2 * Real.pi) := by dsimp [s']; ring
      have hdiff_lo : -Real.pi ≤ s' - t' := by
        have := (le_div_iff₀ hpi2).mp (Int.floor_le ((s - t' + Real.pi) / (2 * Real.pi)))
        dsimp [s', ks]; linarith
      have hdiff_hi : s' - t' ≤ Real.pi := by
        have := (div_lt_iff₀ hpi2).mp (Int.lt_floor_add_one ((s - t' + Real.pi) / (2 * Real.pi)))
        dsimp [s', ks]; linarith
      have hs'_Icc : s' ∈ Set.Icc (-Real.pi) (3 * Real.pi) :=
        ⟨by linarith [ht'_Icc.1], by linarith [ht'_Icc.2]⟩
      have habs : |s' - t'| ≤ Real.pi := abs_le.mpr ⟨hdiff_lo, hdiff_hi⟩
      have hK_s : K.curve s = K.curve s' := by rw [hs_eq, h_per_int K.curve K.periodic ks s']
      have hK_t : K.curve t = K.curve t' := by rw [ht_eq, h_per_int K.curve K.periodic kt t']
      have hW_t : W t = W t' := by rw [ht_eq, h_per_int W hWPer kt t']
      rw [hK_s, hK_t, hW_t] at heq
      exact ⟨(ρ, ((u, s'), t')), hρ0, hρ1, hu, hs'_Icc, ht'_Icc, habs, heq⟩
    let qw : ℕ → ℝ × ((ℝ × ℝ) × ℝ) := fun m => Classical.choose (h_wit2 m)
    have hqw : ∀ m : ℕ,
        0 < (qw m).1 ∧ (qw m).1 ≤ 1 / ((m : ℝ) + 1) ∧
        (qw m).2.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        (qw m).2.1.2 ∈ Set.Icc (-Real.pi) (3 * Real.pi) ∧
        (qw m).2.2 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
        |(qw m).2.1.2 - (qw m).2.2| ≤ Real.pi ∧
        K.curve (qw m).2.1.2 =
          K.curve (qw m).2.2 + (qw m).1 • ((1 - (qw m).2.1.1) • W (qw m).2.2 + (qw m).2.1.1 • e₂) :=
      fun m => Classical.choose_spec (h_wit2 m)
    have h_in_comp : ∀ m : ℕ,
        (qw m).2 ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-Real.pi) (3 * Real.pi)) ×ˢ
          Set.Icc (0 : ℝ) (2 * Real.pi) :=
      fun m => ⟨⟨(hqw m).2.2.1, (hqw m).2.2.2.1⟩, (hqw m).2.2.2.2.1⟩
    obtain ⟨⟨⟨u_lim, s_lim⟩, t_lim⟩, _, φ, hφ_mono, h_tend⟩ :=
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).tendsto_subseq h_in_comp
    have hu_tend : Filter.Tendsto (fun k => (qw (φ k)).2.1.1) Filter.atTop (nhds u_lim) :=
      (continuous_fst.tendsto _).comp ((continuous_fst.tendsto _).comp h_tend)
    have hs_tend : Filter.Tendsto (fun k => (qw (φ k)).2.1.2) Filter.atTop (nhds s_lim) :=
      (continuous_snd.tendsto _).comp ((continuous_fst.tendsto _).comp h_tend)
    have ht_tend : Filter.Tendsto (fun k => (qw (φ k)).2.2) Filter.atTop (nhds t_lim) :=
      (continuous_snd.tendsto _).comp h_tend
    have hρ_tend : Filter.Tendsto (fun k => (qw (φ k)).1) Filter.atTop (nhds 0) := by
      have h_inv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_inv
        (fun k => (hqw (φ k)).1.le) (fun k => (hqw (φ k)).2.1)
    have habs_lim : |s_lim - t_lim| ≤ Real.pi := by
      have h_abs_tend : Filter.Tendsto (fun k => |(qw (φ k)).2.1.2 - (qw (φ k)).2.2|)
          Filter.atTop (nhds |s_lim - t_lim|) :=
        (hs_tend.sub ht_tend).abs
      exact le_of_tendsto_of_tendsto h_abs_tend tendsto_const_nhds
        (Filter.Eventually.of_forall fun k => (hqw (φ k)).2.2.2.2.2.1)
    have hK_lhs : Filter.Tendsto (fun k => K.curve (qw (φ k)).2.1.2)
        Filter.atTop (nhds (K.curve s_lim)) :=
      (K.smooth.continuous.tendsto _).comp hs_tend
    have hK_rhs : Filter.Tendsto
        (fun k => K.curve (qw (φ k)).2.2 +
          (qw (φ k)).1 • ((1 - (qw (φ k)).2.1.1) • W (qw (φ k)).2.2 + (qw (φ k)).2.1.1 • e₂))
        Filter.atTop
        (nhds (K.curve t_lim + (0 : ℝ) • ((1 - u_lim) • W t_lim + u_lim • e₂))) :=
      ((K.smooth.continuous.tendsto _).comp ht_tend).add
        (hρ_tend.smul
          (((tendsto_const_nhds.sub hu_tend).smul ((hWSmooth.continuous.tendsto _).comp ht_tend)).add
            (hu_tend.smul tendsto_const_nhds)))
    have hseq_eq : (fun k => K.curve (qw (φ k)).2.1.2) =
        fun k => K.curve (qw (φ k)).2.2 +
          (qw (φ k)).1 • ((1 - (qw (φ k)).2.1.1) • W (qw (φ k)).2.2 + (qw (φ k)).2.1.1 • e₂) :=
      funext fun k => (hqw (φ k)).2.2.2.2.2.2
    have hK_st_eq : K.curve s_lim = K.curve t_lim := by
      have h := tendsto_nhds_unique (hseq_eq ▸ hK_lhs) hK_rhs
      simpa using h
    have hs_eq_t : s_lim = t_lim := by
      let ks : ℤ := Int.floor (s_lim / (2 * Real.pi))
      let kt : ℤ := Int.floor (t_lim / (2 * Real.pi))
      let s₀ : ℝ := s_lim - (ks : ℝ) * (2 * Real.pi)
      let t₀ : ℝ := t_lim - (kt : ℝ) * (2 * Real.pi)
      have hs_d : s_lim = s₀ + (ks : ℝ) * (2 * Real.pi) := by dsimp [s₀]; ring
      have ht_d : t_lim = t₀ + (kt : ℝ) * (2 * Real.pi) := by dsimp [t₀]; ring
      have h_eq0 : s₀ = t₀ := by
        apply K.injOn (h_mod_Ico s_lim) (h_mod_Ico t_lim)
        have h1 : K.curve s_lim = K.curve s₀ := by rw [hs_d, h_per_int K.curve K.periodic ks s₀]
        have h2 : K.curve t_lim = K.curve t₀ := by rw [ht_d, h_per_int K.curve K.periodic kt t₀]
        rw [← h1, ← h2, hK_st_eq]
      have h_diff_int : s_lim - t_lim = ((ks - kt : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; linarith [hs_d, ht_d, h_eq0]
      obtain ⟨hlo, hhi⟩ := abs_le.mp habs_lim
      rw [h_diff_int] at hlo hhi
      have hm_gt : (-1 : ℝ) < ((ks - kt : ℤ) : ℝ) := by nlinarith
      have hm_lt : ((ks - kt : ℤ) : ℝ) < 1 := by nlinarith
      have hm_z_gt : (-1 : ℤ) < ks - kt := by exact_mod_cast hm_gt
      have hm_z_lt : ks - kt < (1 : ℤ) := by exact_mod_cast hm_lt
      have hm0 : ks - kt = 0 := by omega
      rw [hm0, Int.cast_zero, zero_mul] at h_diff_int
      linarith
    let F_cr : ℝ × ℝ → ℝ := fun p => T p.1 0 * W p.2 1 - T p.1 1 * W p.2 0
    have hF_cont : Continuous F_cr :=
      ((pr0.continuous.comp (hTSmooth.continuous.comp continuous_fst)).mul
        (pr1.continuous.comp (hWSmooth.continuous.comp continuous_snd))).sub
      ((pr1.continuous.comp (hTSmooth.continuous.comp continuous_fst)).mul
        (pr0.continuous.comp (hWSmooth.continuous.comp continuous_snd)))
    have hF_open : IsOpen {p : ℝ × ℝ | 0 < F_cr p} := isOpen_lt continuous_const hF_cont
    have hF_mem : (t_lim, t_lim) ∈ {p : ℝ × ℝ | 0 < F_cr p} := hCrossPos t_lim
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hF_open (t_lim, t_lim) hF_mem
    have hs_ev : ∀ᶠ k in Filter.atTop, |(qw (φ k)).2.1.2 - t_lim| < δ := by
      have := (Metric.tendsto_nhds.mp (hs_eq_t ▸ hs_tend)) δ hδ_pos
      simpa [Real.dist_eq] using this
    have ht_ev : ∀ᶠ k in Filter.atTop, |(qw (φ k)).2.2 - t_lim| < δ := by
      have := (Metric.tendsto_nhds.mp ht_tend) δ hδ_pos
      simpa [Real.dist_eq] using this
    obtain ⟨k₀, hsk, htk⟩ := (hs_ev.and ht_ev).exists
    let ρ₀ := (qw (φ k₀)).1
    let u₀ := (qw (φ k₀)).2.1.1
    let s₀ := (qw (φ k₀)).2.1.2
    let t₀ := (qw (φ k₀)).2.2
    have hρ₀_pos : 0 < ρ₀ := (hqw (φ k₀)).1
    have h_coll₀ : K.curve s₀ = K.curve t₀ + ρ₀ • ((1 - u₀) • W t₀ + u₀ • e₂) :=
      (hqw (φ k₀)).2.2.2.2.2.2
    by_cases hst_eq : s₀ = t₀
    · rw [hst_eq] at h_coll₀
      have h_vec_zero : ρ₀ • ((1 - u₀) • W t₀ + u₀ • e₂) = 0 := by
        have h1 : K.curve t₀ + 0 = K.curve t₀ + ρ₀ • ((1 - u₀) • W t₀ + u₀ • e₂) := by
          simpa using h_coll₀
        exact (add_left_cancel h1).symm
      have h_comb_zero : (1 - u₀) • W t₀ + u₀ • e₂ = 0 :=
        (smul_eq_zero.mp h_vec_zero).resolve_left (ne_of_gt hρ₀_pos)
      have hu₀_zero : u₀ = 0 := by
        have hc2 := congrArg (fun v : R3 => v 2) h_comb_zero
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
          hWZ t₀, e₂, h_mk2, mul_zero, zero_add, mul_one] at hc2
        exact hc2
      rw [hu₀_zero, sub_zero, one_smul, zero_smul, add_zero] at h_comb_zero
      have hcr := hCrossPos t₀
      rw [h_comb_zero] at hcr
      simp at hcr
    · let g_det : ℝ → ℝ := fun τ => K.curve τ 0 * W t₀ 1 - K.curve τ 1 * W t₀ 0
      have hg_deriv : ∀ τ : ℝ, HasDerivAt g_det (F_cr (τ, t₀)) τ := by
        intro τ
        have hdK : HasDerivAt K.curve (T τ) τ :=
          (K.smooth.differentiable (by simp) τ).hasDerivAt
        have hd0 : HasDerivAt (fun x => K.curve x 0) (T τ 0) τ :=
          pr0.hasFDerivAt.comp_hasDerivAt τ hdK
        have hd1 : HasDerivAt (fun x => K.curve x 1) (T τ 1) τ :=
          pr1.hasFDerivAt.comp_hasDerivAt τ hdK
        exact (hd0.mul_const (W t₀ 1)).sub (hd1.mul_const (W t₀ 0))
      have hg_cont : Continuous g_det :=
        ((pr0.continuous.comp K.smooth.continuous).mul continuous_const).sub
          ((pr1.continuous.comp K.smooth.continuous).mul continuous_const)
      have hg_pos_Icc : ∀ τ ∈ Set.Icc (min s₀ t₀) (max s₀ t₀), 0 < deriv g_det τ := by
        intro τ hτ
        rw [(hg_deriv τ).deriv]
        apply hδ_ball
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hsk
        obtain ⟨ht_lo, ht_hi⟩ := abs_lt.mp htk
        have hmin_gt : -δ < min s₀ t₀ - t_lim := by
          rcases min_cases s₀ t₀ with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
        have hmax_lt : max s₀ t₀ - t_lim < δ := by
          rcases max_cases s₀ t₀ with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
        refine ⟨?_, by simpa [Real.dist_eq] using htk⟩
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have h_mono : StrictMonoOn g_det (Set.Icc (min s₀ t₀) (max s₀ t₀)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hg_cont.continuousOn ?_
        intro τ hτ
        exact hg_pos_Icc τ (interior_subset hτ)
      have hg_ne : g_det s₀ ≠ g_det t₀ := by
        have hlt_mm : min s₀ t₀ < max s₀ t₀ := min_lt_max.mpr hst_eq
        have h_lt_val := h_mono ⟨le_rfl, hlt_mm.le⟩ ⟨hlt_mm.le, le_rfl⟩ hlt_mm
        rcases lt_or_gt_of_ne hst_eq with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le] at h_lt_val
          exact ne_of_lt h_lt_val
        · rw [min_eq_right hgt.le, max_eq_left hgt.le] at h_lt_val
          exact ne_of_gt h_lt_val
      have hg_eq : g_det s₀ = g_det t₀ := by
        have hc0 := congrArg (fun v : R3 => v 0) h_coll₀
        have hc1 := congrArg (fun v : R3 => v 1) h_coll₀
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₂, h_mk0, h_mk1,
          mul_zero, add_zero] at hc0 hc1
        dsimp [g_det]
        rw [hc0, hc1]
        ring
      exact hg_ne hg_eq
  obtain ⟨m₂, hNoColl⟩ := h_exists_m₂

  
  have h_upper_disks : ∀ δ : ℝ, 0 < δ →
      DisjointUpperDiskBounds K.curve (fun θ => K.curve θ + BraidClosure.mkR3 0 0 δ) := by
    intro δ hδ_pos
    let η : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1)
    have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    let g_cone : ℝ × ℝ → R3 := fun z => η (z.1 ^ 2 + z.2 ^ 2) • K.curve (polarAngle z)
    have hnsq_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2) :=
      (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
    have hg_cone_smooth : ContDiff ℝ (⊤ : ℕ∞) g_cone := by
      rw [contDiff_iff_contDiffAt]
      intro z₀
      by_cases hz_small : z₀.1 ^ 2 + z₀.2 ^ 2 < 1 / 2
      · have hO : IsOpen {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1 / 2} :=
          isOpen_lt hnsq_smooth.continuous continuous_const
        refine (contDiffAt_const (c := (0 : R3))).congr_of_eventuallyEq ?_
        filter_upwards [hO.mem_nhds hz_small] with z hz
        change η (z.1 ^ 2 + z.2 ^ 2) • K.curve (polarAngle z) = 0
        have hle : 2 * (z.1 ^ 2 + z.2 ^ 2) - 1 ≤ 0 := by change z.1 ^ 2 + z.2 ^ 2 < 1 / 2 at hz; linarith
        have hη0 : η (z.1 ^ 2 + z.2 ^ 2) = 0 := Real.smoothTransition.zero_of_nonpos hle
        rw [hη0, zero_smul]
      · push_neg at hz_small
        have h_ang_smooth : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => K.curve (polarAngle z)) z₀ := by
          rcases lt_trichotomy z₀.1 0 with hx_neg | hx_zero | hx_pos
          · 
            have hO : IsOpen {z : ℝ × ℝ | z.1 < 0} := isOpen_lt continuous_fst continuous_const
            have h_br : ContDiffAt ℝ (⊤ : ℕ∞)
                (fun z : ℝ × ℝ => K.curve (Real.pi + Real.arctan (z.2 / z.1))) z₀ :=
              K.smooth.contDiffAt.comp z₀
                (contDiffAt_const.add
                  (Real.contDiff_arctan.contDiffAt.comp z₀
                    (contDiff_snd.contDiffAt.div contDiff_fst.contDiffAt (ne_of_lt hx_neg))))
            refine h_br.congr_of_eventuallyEq ?_
            filter_upwards [hO.mem_nhds hx_neg] with z hz
            change z.1 < 0 at hz
            dsimp [polarAngle]
            rw [if_neg (not_lt.mpr hz.le)]
            by_cases hy_pos : 0 < z.2
            · rw [if_pos hy_pos]
              have hquot_neg : z.2 / z.1 < 0 := div_neg_of_pos_of_neg hy_pos hz
              have hinv : z.1 / z.2 = (z.2 / z.1)⁻¹ := (inv_div z.2 z.1).symm
              rw [hinv, Real.arctan_inv_of_neg hquot_neg]
              congr 1
              ring
            · rw [if_neg hy_pos, if_pos hz]
          · 
            have hy_ne : z₀.2 ≠ 0 := by
              intro hy0
              rw [hx_zero, hy0] at hz_small
              norm_num at hz_small
            rcases lt_or_gt_of_ne hy_ne with hy_neg | hy_pos
            · 
              have hO : IsOpen {z : ℝ × ℝ | z.2 < 0} := isOpen_lt continuous_snd continuous_const
              have h_br : ContDiffAt ℝ (⊤ : ℕ∞)
                  (fun z : ℝ × ℝ => K.curve (-(Real.pi / 2) - Real.arctan (z.1 / z.2))) z₀ :=
                K.smooth.contDiffAt.comp z₀
                  (contDiffAt_const.sub
                    (Real.contDiff_arctan.contDiffAt.comp z₀
                      (contDiff_fst.contDiffAt.div contDiff_snd.contDiffAt (ne_of_lt hy_neg))))
              refine h_br.congr_of_eventuallyEq ?_
              filter_upwards [hO.mem_nhds hy_neg] with z hz
              change z.2 < 0 at hz
              dsimp [polarAngle]
              by_cases hx_p : 0 < z.1
              · rw [if_pos hx_p]
                have hquot_neg : z.1 / z.2 < 0 := div_neg_of_pos_of_neg hx_p hz
                have hinv : z.2 / z.1 = (z.1 / z.2)⁻¹ := (inv_div z.1 z.2).symm
                rw [hinv, Real.arctan_inv_of_neg hquot_neg]
              · rw [if_neg hx_p, if_neg (not_lt.mpr hz.le)]
                by_cases hx_n : z.1 < 0
                · rw [if_pos hx_n]
                  have hquot_pos : 0 < z.1 / z.2 := div_pos_of_neg_of_neg hx_n hz
                  have hinv : z.2 / z.1 = (z.1 / z.2)⁻¹ := (inv_div z.1 z.2).symm
                  rw [hinv, Real.arctan_inv_of_pos hquot_pos]
                  have hang : Real.pi + (Real.pi / 2 - Real.arctan (z.1 / z.2)) =
                      (-(Real.pi / 2) - Real.arctan (z.1 / z.2)) + 2 * Real.pi := by ring
                  rw [hang, K.periodic]
                · rw [if_neg hx_n]
            · 
              have hO : IsOpen {z : ℝ × ℝ | 0 < z.2} := isOpen_lt continuous_const continuous_snd
              have h_br : ContDiffAt ℝ (⊤ : ℕ∞)
                  (fun z : ℝ × ℝ => K.curve (Real.pi / 2 - Real.arctan (z.1 / z.2))) z₀ :=
                K.smooth.contDiffAt.comp z₀
                  (contDiffAt_const.sub
                    (Real.contDiff_arctan.contDiffAt.comp z₀
                      (contDiff_fst.contDiffAt.div contDiff_snd.contDiffAt (ne_of_gt hy_pos))))
              refine h_br.congr_of_eventuallyEq ?_
              filter_upwards [hO.mem_nhds hy_pos] with z hz
              change 0 < z.2 at hz
              dsimp [polarAngle]
              by_cases hx_p : 0 < z.1
              · rw [if_pos hx_p]
                have hquot_pos : 0 < z.1 / z.2 := div_pos hx_p hz
                have hinv : z.2 / z.1 = (z.1 / z.2)⁻¹ := (inv_div z.1 z.2).symm
                rw [hinv, Real.arctan_inv_of_pos hquot_pos]
              · rw [if_neg hx_p, if_pos hz]
          · 
            have hO : IsOpen {z : ℝ × ℝ | 0 < z.1} := isOpen_lt continuous_const continuous_fst
            have h_br : ContDiffAt ℝ (⊤ : ℕ∞)
                (fun z : ℝ × ℝ => K.curve (Real.arctan (z.2 / z.1))) z₀ :=
              K.smooth.contDiffAt.comp z₀
                (Real.contDiff_arctan.contDiffAt.comp z₀
                  (contDiff_snd.contDiffAt.div contDiff_fst.contDiffAt (ne_of_gt hx_pos)))
            refine h_br.congr_of_eventuallyEq ?_
            filter_upwards [hO.mem_nhds hx_pos] with z hz
            change 0 < z.1 at hz
            dsimp [polarAngle]
            rw [if_pos hz]
        exact ((hη_smooth.comp hnsq_smooth).contDiffAt).smul h_ang_smooth

    have h_circle_angle : ∀ θ : ℝ, K.curve (polarAngle (Real.cos θ, Real.sin θ)) = K.curve θ := by
      intro θ
      let c := Real.cos θ
      let s := Real.sin θ
      let α := polarAngle (c, s)
      have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have h_trig : Real.cos α = c ∧ Real.sin α = s := by
        dsimp [α, polarAngle]
        by_cases hc_pos : 0 < c
        · rw [if_pos hc_pos]
          have h1 : 1 + (s / c) ^ 2 = (1 / c) ^ 2 := by
            field_simp [ne_of_gt hc_pos]; linarith [hcs]
          have hsqrt : Real.sqrt (1 + (s / c) ^ 2) = 1 / c := by
            rw [h1, Real.sqrt_sq (by positivity)]
          rw [Real.cos_arctan, Real.sin_arctan, hsqrt]
          exact ⟨by field_simp [ne_of_gt hc_pos], by field_simp [ne_of_gt hc_pos]⟩
        · rw [if_neg hc_pos]
          by_cases hs_pos : 0 < s
          · rw [if_pos hs_pos]
            have h1 : 1 + (c / s) ^ 2 = (1 / s) ^ 2 := by
              field_simp [ne_of_gt hs_pos]; linarith [hcs]
            have hsqrt : Real.sqrt (1 + (c / s) ^ 2) = 1 / s := by
              rw [h1, Real.sqrt_sq (by positivity)]
            rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
              Real.sin_arctan, Real.cos_arctan, hsqrt]
            exact ⟨by field_simp [ne_of_gt hs_pos], by field_simp [ne_of_gt hs_pos]⟩
          · rw [if_neg hs_pos]
            by_cases hc_neg : c < 0
            · rw [if_pos hc_neg]
              have hmc_pos : 0 < -c := neg_pos.mpr hc_neg
              have h1 : 1 + (s / c) ^ 2 = (1 / (-c)) ^ 2 := by
                field_simp [ne_of_lt hc_neg]; linarith [hcs]
              have hsqrt : Real.sqrt (1 + (s / c) ^ 2) = 1 / (-c) := by
                rw [h1, Real.sqrt_sq (by positivity)]
              have hcos_pi : Real.cos (Real.pi + Real.arctan (s / c)) =
                  -Real.cos (Real.arctan (s / c)) := by
                rw [Real.cos_add, Real.cos_pi, Real.sin_pi]; ring
              have hsin_pi : Real.sin (Real.pi + Real.arctan (s / c)) =
                  -Real.sin (Real.arctan (s / c)) := by
                rw [Real.sin_add, Real.sin_pi, Real.cos_pi]; ring
              rw [hcos_pi, hsin_pi, Real.cos_arctan, Real.sin_arctan, hsqrt]
              exact ⟨by field_simp [ne_of_lt hc_neg], by field_simp [ne_of_lt hc_neg]⟩
            · rw [if_neg hc_neg]
              have hc0 : c = 0 := le_antisymm (not_lt.mp hc_pos) (not_lt.mp hc_neg)
              have hs_le : s ≤ 0 := not_lt.mp hs_pos
              have hs_m1 : s = -1 := by
                rw [hc0] at hcs
                nlinarith
              rw [hc0, hs_m1, zero_div, Real.arctan_zero, sub_zero,
                Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
              exact ⟨rfl, rfl⟩
      have hexp : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          h_trig.1, h_trig.2]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have hα_eq : α = θ + (k : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hk
        simpa [mul_assoc] using him
      change K.curve α = K.curve θ
      rw [hα_eq, h_per_int K.curve K.periodic k θ]

    let v_δ : R3 := BraidClosure.mkR3 0 0 δ
    let E₁ : ℝ × ℝ → R3 × ℝ := fun z => (g_cone z, 1 - (z.1 ^ 2 + z.2 ^ 2))
    let E₂ : ℝ × ℝ → R3 × ℝ := fun z => (g_cone z + v_δ, 1 - (z.1 ^ 2 + z.2 ^ 2))
    refine ⟨E₁, E₂,
      hg_cone_smooth.prodMk (contDiff_const.sub hnsq_smooth),
      (hg_cone_smooth.add contDiff_const).prodMk (contDiff_const.sub hnsq_smooth),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp q hq heq
      have h2 := congrArg Prod.snd heq
      dsimp [E₁, E₂] at h2
      have hsq_eq : p.1 ^ 2 + p.2 ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by linarith
      have h1 := congrArg Prod.fst heq
      dsimp [E₁, E₂, g_cone] at h1
      rw [hsq_eq] at h1
      let α_s : ℝ := η (q.1 ^ 2 + q.2 ^ 2)
      change α_s • K.curve (polarAngle p) = α_s • K.curve (polarAngle q) + v_δ at h1
      by_cases hα0 : α_s = 0
      · rw [hα0, zero_smul, zero_smul, zero_add] at h1
        have hc2 := congrArg (fun v : R3 => v 2) h1
        simp only [PiLp.zero_apply, v_δ, h_mk2] at hc2
        linarith
      · have hc0 := congrArg (fun v : R3 => v 0) h1
        have hc1 := congrArg (fun v : R3 => v 1) h1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_δ, h_mk0, h_mk1, add_zero]
          at hc0 hc1
        have hpq0 : K.curve (polarAngle p) 0 = K.curve (polarAngle q) 0 :=
          mul_left_cancel₀ hα0 hc0
        have hpq1 : K.curve (polarAngle p) 1 = K.curve (polarAngle q) 1 :=
          mul_left_cancel₀ hα0 hc1
        let kp : ℤ := Int.floor (polarAngle p / (2 * Real.pi))
        let kq : ℤ := Int.floor (polarAngle q / (2 * Real.pi))
        let θp : ℝ := polarAngle p - (kp : ℝ) * (2 * Real.pi)
        let θq : ℝ := polarAngle q - (kq : ℝ) * (2 * Real.pi)
        have hp_d : polarAngle p = θp + (kp : ℝ) * (2 * Real.pi) := by dsimp [θp]; ring
        have hq_d : polarAngle q = θq + (kq : ℝ) * (2 * Real.pi) := by dsimp [θq]; ring
        have hKp : K.curve (polarAngle p) = K.curve θp := by
          rw [hp_d, h_per_int K.curve K.periodic kp θp]
        have hKq : K.curve (polarAngle q) = K.curve θq := by
          rw [hq_d, h_per_int K.curve K.periodic kq θq]
        have hθ_eq : θp = θq := by
          apply hInjXY (h_mod_Ico (polarAngle p)) (h_mod_Ico (polarAngle q))
          simp only [Function.comp_apply, projXY]
          rw [← hKp, ← hKq, hpq0, hpq1]
        have hK_full_eq : K.curve (polarAngle p) = K.curve (polarAngle q) := by
          rw [hKp, hKq, hθ_eq]
        have hc2 := congrArg (fun v : R3 => v 2) h1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_δ, h_mk2, hK_full_eq] at hc2
        linarith
    · intro p hp
      change 0 ≤ 1 - (p.1 ^ 2 + p.2 ^ 2)
      change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
      linarith
    · intro q hq
      change 0 ≤ 1 - (q.1 ^ 2 + q.2 ^ 2)
      change q.1 ^ 2 + q.2 ^ 2 ≤ 1 at hq
      linarith
    · intro θ
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hη1 : η 1 = 1 := by
        dsimp [η]
        norm_num
      dsimp [E₁, g_cone]
      rw [hcs, hη1, one_smul, h_circle_angle θ, sub_self]
    · intro θ
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hη1 : η 1 = 1 := by
        dsimp [η]
        norm_num
      dsimp [E₂, g_cone, v_δ]
      rw [hcs, hη1, one_smul, h_circle_angle θ, sub_self]

  
  let r₁ : ℝ := 1 / ((m₁ : ℝ) + 1)
  let r₂ : ℝ := 1 / ((m₂ : ℝ) + 1)
  let r₃ : ℝ := 1 / ((m₃ : ℝ) + 1)
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  have hr₂_pos : 0 < r₂ := by dsimp [r₂]; positivity
  have hr₃_pos : 0 < r₃ := by dsimp [r₃]; positivity
  let r_B : ℝ :=
    min (min (min r_det r₁) (min r₃ r_obs)) (min r₂ (min r_max (5 / 4096)))
  have hrB_pos : 0 < r_B :=
    lt_min
      (lt_min (lt_min hr_det_pos hr₁_pos) (lt_min hr₃_pos hr_obs_pos))
      (lt_min hr₂_pos (lt_min hr_max (by norm_num)))
  have hrB_le_left : r_B ≤ min (min r_det r₁) (min r₃ r_obs) := min_le_left _ _
  have hrB_le_right : r_B ≤ min r₂ (min r_max (5 / 4096)) := min_le_right _ _
  have hrB_le_det : r_B ≤ r_det :=
    le_trans hrB_le_left (le_trans (min_le_left _ _) (min_le_left _ _))
  have hrB_le_r₁ : r_B ≤ r₁ :=
    le_trans hrB_le_left (le_trans (min_le_left _ _) (min_le_right _ _))
  have hrB_le_r₃ : r_B ≤ r₃ :=
    le_trans hrB_le_left (le_trans (min_le_right _ _) (min_le_left _ _))
  have hrB_le_obs : r_B ≤ r_obs :=
    le_trans hrB_le_left (le_trans (min_le_right _ _) (min_le_right _ _))
  have hrB_le_r₂ : r_B ≤ r₂ := le_trans hrB_le_right (min_le_left _ _)
  have hrB_le_max : r_B ≤ r_max :=
    le_trans hrB_le_right (le_trans (min_le_right _ _) (min_le_left _ _))
  have hrB_le_5 : r_B ≤ 5 / 4096 :=
    le_trans hrB_le_right (le_trans (min_le_right _ _) (min_le_right _ _))

  let τ_B : ℝ × (ℝ × ℝ) → R3 := fun p =>
    K.curve p.1 + (r_B * p.2.1) • W p.1 + (r_B * p.2.2) • crossR3 (deriv K.curve p.1) (W p.1)
  have hτB_eq_un : ∀ (θ : ℝ) (w : ℝ × ℝ), τ_B (θ, w) = τ_un (θ, (r_B * w.1, r_B * w.2)) :=
    fun _ _ => rfl
  have hτB_smooth : ContDiff ℝ (⊤ : ℕ∞) τ_B :=
    ((K.smooth.comp contDiff_fst).add
      ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).smul (hWSmooth.comp contDiff_fst))).add
      ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).smul (hNSmooth.comp contDiff_fst))
  have hτB_per : ∀ (θ : ℝ) (w : ℝ × ℝ), τ_B (θ + 2 * Real.pi, w) = τ_B (θ, w) := by
    intro θ w
    rw [hτB_eq_un, hτB_eq_un]
    exact hτ_un_per θ (r_B * w.1, r_B * w.2)
  have hτB_core : ∀ θ : ℝ, τ_B (θ, (0, 0)) = K.curve θ := by
    intro θ
    dsimp [τ_B]
    simp

  have h_scale_disk : ∀ {R : ℝ}, r_B ≤ R → ∀ w ∈ openDisk2 1,
      (r_B * w.1, r_B * w.2) ∈ openDisk2 R := by
    intro R hR w hw
    change w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 at hw
    change (r_B * w.1) ^ 2 + (r_B * w.2) ^ 2 < R ^ 2
    calc (r_B * w.1) ^ 2 + (r_B * w.2) ^ 2
        = r_B ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by ring
      _ < r_B ^ 2 * 1 := mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hrB_pos)
      _ ≤ R ^ 2 := by nlinarith [hrB_pos, hR]

  have hτB_inj : Set.InjOn τ_B (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) := by
    rintro ⟨θ₁, w₁⟩ ⟨hθ₁, hw₁⟩ ⟨θ₂, w₂⟩ ⟨hθ₂, hw₂⟩ heq
    rw [hτB_eq_un, hτB_eq_un] at heq
    have hinj := @hInj_un (θ₁, (r_B * w₁.1, r_B * w₁.2))
      ⟨hθ₁, h_scale_disk hrB_le_r₁ w₁ hw₁⟩
      (θ₂, (r_B * w₂.1, r_B * w₂.2))
      ⟨hθ₂, h_scale_disk hrB_le_r₁ w₂ hw₂⟩ heq
    have hθ_eq : θ₁ = θ₂ := congrArg Prod.fst hinj
    have hz_eq : (r_B * w₁.1, r_B * w₁.2) = (r_B * w₂.1, r_B * w₂.2) :=
      congrArg Prod.snd hinj
    have hw1_eq : w₁.1 = w₂.1 :=
      mul_left_cancel₀ (ne_of_gt hrB_pos) (congrArg Prod.fst hz_eq)
    have hw2_eq : w₁.2 = w₂.2 :=
      mul_left_cancel₀ (ne_of_gt hrB_pos) (congrArg Prod.snd hz_eq)
    exact Prod.ext hθ_eq (Prod.ext hw1_eq hw2_eq)

  have hτB_det : ∀ θ : ℝ, ∀ w ∈ openDisk2 1,
      let L := fderiv ℝ τ_B (θ, w)
      0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) := by
    intro θ w hw
    let L := fderiv ℝ τ_B (θ, w)
    have hL_fderiv : HasFDerivAt τ_B L (θ, w) :=
      (hτB_smooth.differentiable (by simp) (θ, w)).hasFDerivAt
    have hL0 : L (1, (0, 0)) = T θ + (r_B * w.1) • W' θ + (r_B * w.2) • N' θ := by
      have hd_line : HasDerivAt (fun s : ℝ => (s, w)) (1, (0, 0)) θ :=
        (hasDerivAt_id θ).prodMk (hasDerivAt_const θ w)
      have hd1 : HasDerivAt (τ_B ∘ fun s : ℝ => (s, w)) (L (1, (0, 0))) θ :=
        HasFDerivAt.comp_hasDerivAt θ hL_fderiv hd_line
      have hdK : HasDerivAt K.curve (T θ) θ :=
        (K.smooth.differentiable (by simp) θ).hasDerivAt
      have hdW : HasDerivAt W (W' θ) θ :=
        (hWSmooth.differentiable (by simp) θ).hasDerivAt
      have hdN : HasDerivAt N (N' θ) θ :=
        (hNSmooth.differentiable (by simp) θ).hasDerivAt
      have hd2 : HasDerivAt (fun s : ℝ => K.curve s + (r_B * w.1) • W s + (r_B * w.2) • N s)
          (T θ + (r_B * w.1) • W' θ + (r_B * w.2) • N' θ) θ :=
        (hdK.add (hdW.const_smul (r_B * w.1))).add (hdN.const_smul (r_B * w.2))
      exact hd1.unique hd2
    have hL1 : L (0, (1, 0)) = r_B • W θ := by
      have hd_line : HasDerivAt (fun u : ℝ => (θ, (u, w.2))) (0, (1, 0)) w.1 :=
        (hasDerivAt_const w.1 θ).prodMk ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2))
      have hd1 : HasDerivAt (τ_B ∘ fun u : ℝ => (θ, (u, w.2))) (L (0, (1, 0))) w.1 :=
        HasFDerivAt.comp_hasDerivAt w.1 hL_fderiv hd_line
      have hd_sc : HasDerivAt (fun u : ℝ => r_B * u) r_B w.1 := by
        simpa using (hasDerivAt_id w.1).const_mul r_B
      have hd_mid : HasDerivAt (fun u : ℝ => (r_B * u) • W θ) (r_B • W θ) w.1 :=
        hd_sc.smul_const (W θ)
      have hd2 : HasDerivAt
          (fun u : ℝ => K.curve θ + (r_B * u) • W θ + (r_B * w.2) • N θ)
          (r_B • W θ) w.1 := by
        simpa using (hd_mid.const_add (K.curve θ)).add_const ((r_B * w.2) • N θ)
      exact hd1.unique hd2
    have hL2 : L (0, (0, 1)) = r_B • N θ := by
      have hd_line : HasDerivAt (fun v : ℝ => (θ, (w.1, v))) (0, (0, 1)) w.2 :=
        (hasDerivAt_const w.2 θ).prodMk ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2))
      have hd1 : HasDerivAt (τ_B ∘ fun v : ℝ => (θ, (w.1, v))) (L (0, (0, 1))) w.2 :=
        HasFDerivAt.comp_hasDerivAt w.2 hL_fderiv hd_line
      have hd_sc : HasDerivAt (fun v : ℝ => r_B * v) r_B w.2 := by
        simpa using (hasDerivAt_id w.2).const_mul r_B
      have hd_end : HasDerivAt (fun v : ℝ => (r_B * v) • N θ) (r_B • N θ) w.2 :=
        hd_sc.smul_const (N θ)
      have hd2 : HasDerivAt
          (fun v : ℝ => K.curve θ + (r_B * w.1) • W θ + (r_B * v) • N θ)
          (r_B • N θ) w.2 := by
        simpa using hd_end.const_add (K.curve θ + (r_B * w.1) • W θ)
      exact hd1.unique hd2
    change 0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))
    rw [hL0, hL1, hL2]
    have h_alg : det3Vec (T θ + (r_B * w.1) • W' θ + (r_B * w.2) • N' θ)
        (r_B • W θ) (r_B • N θ) =
        r_B ^ 2 * (D₀ θ + r_B * w.1 * det3Vec (W' θ) (W θ) (N θ) +
          r_B * w.2 * det3Vec (N' θ) (W θ) (N θ)) := by
      dsimp [D₀]
      simp [det3Vec]
      ring
    rw [h_alg]
    change w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 at hw
    have hw1_le : |w.1| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hw2_le : |w.2| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    let A₁ := det3Vec (W' θ) (W θ) (N θ)
    let A₂ := det3Vec (N' θ) (W θ) (N θ)
    have hpert1 : -(r_B * |A₁|) ≤ r_B * w.1 * A₁ := by
      have hwA : |w.1| * |A₁| ≤ |A₁| := by nlinarith [abs_nonneg A₁]
      have h1 : |r_B * w.1 * A₁| ≤ r_B * |A₁| := by
        rw [abs_mul, abs_mul, abs_of_pos hrB_pos, mul_assoc]
        nlinarith [hrB_pos]
      exact (abs_le.mp h1).1
    have hpert2 : -(r_B * |A₂|) ≤ r_B * w.2 * A₂ := by
      have hwA : |w.2| * |A₂| ≤ |A₂| := by nlinarith [abs_nonneg A₂]
      have h2 : |r_B * w.2 * A₂| ≤ r_B * |A₂| := by
        rw [abs_mul, abs_mul, abs_of_pos hrB_pos, mul_assoc]
        nlinarith [hrB_pos]
      exact (abs_le.mp h2).1
    have hE_ub : |A₁| + |A₂| ≤ M_det := hE_det_le θ
    have hr_prod : r_B * (M_det + 1) ≤ m_det / 2 := by
      have hpos_M : 0 < M_det + 1 := by linarith
      have hr_le : r_B ≤ m_det / (2 * (M_det + 1)) := hrB_le_det
      have := mul_le_mul_of_nonneg_right hr_le hpos_M.le
      have hsimp : m_det / (2 * (M_det + 1)) * (M_det + 1) = m_det / 2 := by
        field_simp [ne_of_gt hpos_M]
      linarith
    have hsum_pos : 0 < D₀ θ + r_B * w.1 * A₁ + r_B * w.2 * A₂ := by
      have hD_lb : m_det ≤ D₀ θ := hm_det_le θ
      nlinarith [hrB_pos, hm_det_pos]
    exact mul_pos (sq_pos_of_pos hrB_pos) hsum_pos

  have hτB_lk : gaussLinking K.curve (fun θ => τ_B (θ, (1 / 2, 0))) = ((0 : ℤ) : ℝ) := by
    let ρ : ℝ := r_B / 2
    have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
    have hρ_le_r₂ : ρ ≤ r₂ := by dsimp [ρ]; linarith
    have h_push_eq : (fun θ : ℝ => τ_B (θ, (1 / 2, 0))) = (fun θ : ℝ => K.curve θ + ρ • W θ) := by
      funext θ
      dsimp [τ_B, ρ]
      have hhalf : r_B * (1 / 2 : ℝ) = r_B / 2 := by ring
      rw [hhalf, mul_zero, zero_smul, add_zero]
    rw [h_push_eq]
    let γ₁ : ℝ × ℝ → R3 := fun p => K.curve p.2
    let γ₂ : ℝ × ℝ → R3 := fun p => K.curve p.2 + ρ • ((1 - p.1) • W p.2 + p.1 • e₂)
    have hγ₁_sm : ContDiff ℝ (⊤ : ℕ∞) γ₁ := K.smooth.comp contDiff_snd
    have hγ₁_per : ∀ u s : ℝ, γ₁ (u, s + 2 * Real.pi) = γ₁ (u, s) :=
      fun _ s => K.periodic s
    have hγ₂_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
      (K.smooth.comp contDiff_snd).add
        ((contDiff_const (c := ρ)).smul
          ((((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).smul
            (hWSmooth.comp contDiff_snd)).add
            (contDiff_fst.smul (contDiff_const (c := e₂)))))
    have hγ₂_per : ∀ u t : ℝ, γ₂ (u, t + 2 * Real.pi) = γ₂ (u, t) := by
      intro u t
      dsimp [γ₂]
      rw [K.periodic t, hWPer t]
    have h_hom_eq := hGauss γ₁ γ₂ hγ₁_sm hγ₁_per hγ₂_sm hγ₂_per
      (fun u hu s t => hNoColl ρ ⟨hρ_pos, hρ_le_r₂⟩ u hu s t)
    have hγ₂_0 : (fun t : ℝ => γ₂ (0, t)) = (fun θ : ℝ => K.curve θ + ρ • W θ) := by
      funext t; dsimp [γ₂]; simp
    have hγ₂_1 : (fun t : ℝ => γ₂ (1, t)) =
        (fun θ : ℝ => K.curve θ + BraidClosure.mkR3 0 0 ρ) := by
      funext t
      dsimp [γ₂, e₂]
      rw [sub_self, zero_smul, zero_add, one_smul]
      congr 1
      ext i
      fin_cases i <;> simp [BraidClosure.mkR3]
    change gaussLinking K.curve (fun t : ℝ => γ₂ (1, t)) =
      gaussLinking K.curve (fun t : ℝ => γ₂ (0, t)) at h_hom_eq
    rw [hγ₂_0, hγ₂_1] at h_hom_eq
    rw [← h_hom_eq, Int.cast_zero]
    exact hDiskZero K.curve (fun θ => K.curve θ + BraidClosure.mkR3 0 0 ρ)
      K.smooth K.periodic (K.smooth.add contDiff_const)
      (fun θ => by rw [K.periodic θ])
      (h_upper_disks ρ hρ_pos)

  have hτB_disj : Disjoint (τ_B '' Set.prod Set.univ (openDisk2 1)) avoid := by
    refine Disjoint.mono_left ?_ hDisj_un
    rintro y ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
    exact ⟨(θ, (r_B * w.1, r_B * w.2)), ⟨ trivial, h_scale_disk hrB_le_r₃ w hw ⟩, rfl⟩

  have hτB_norm : ∀ θ : ℝ, ∀ w ∈ openDisk2 1, ‖τ_B (θ, w) - K.curve θ‖ < r_max := by
    intro θ w hw
    change w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 at hw
    have hw1_le : |w.1| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hw2_le : |w.2| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hdiff : τ_B (θ, w) - K.curve θ = (r_B * w.1) • W θ + (r_B * w.2) • N θ := by
      dsimp [τ_B, N]
      abel
    rw [hdiff]
    have htri : ‖(r_B * w.1) • W θ + (r_B * w.2) • N θ‖ ≤
        |r_B * w.1| * ‖W θ‖ + |r_B * w.2| * ‖N θ‖ := by
      calc ‖(r_B * w.1) • W θ + (r_B * w.2) • N θ‖
          ≤ ‖(r_B * w.1) • W θ‖ + ‖(r_B * w.2) • N θ‖ := norm_add_le _ _
        _ = |r_B * w.1| * ‖W θ‖ + |r_B * w.2| * ‖N θ‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hle1 : |r_B * w.1| * ‖W θ‖ ≤ r_B * ‖W θ‖ := by
      have hwW : |w.1| * ‖W θ‖ ≤ ‖W θ‖ := by nlinarith [norm_nonneg (W θ)]
      rw [abs_mul, abs_of_pos hrB_pos, mul_assoc]
      nlinarith [hrB_pos]
    have hle2 : |r_B * w.2| * ‖N θ‖ ≤ r_B * ‖N θ‖ := by
      have hwN : |w.2| * ‖N θ‖ ≤ ‖N θ‖ := by nlinarith [norm_nonneg (N θ)]
      rw [abs_mul, abs_of_pos hrB_pos, mul_assoc]
      nlinarith [hrB_pos]
    have hWN_ub : ‖W θ‖ + ‖N θ‖ ≤ M_WN := hM_WN_le θ
    have hr_obs_ub : r_B * (M_WN + 1) ≤ r_max := by
      have hpos_M : 0 < M_WN + 1 := by linarith
      have := mul_le_mul_of_nonneg_right hrB_le_obs hpos_M.le
      have hsimp : r_obs * (M_WN + 1) = r_max := by
        dsimp [r_obs]; field_simp [ne_of_gt hpos_M]
      linarith
    nlinarith [hrB_pos]

  exact ⟨r_B, hrB_pos, hrB_le_max, hrB_le_5,
    ⟨hτB_smooth, hτB_per, hτB_core, hτB_inj, hτB_det, hτB_lk⟩,
    hτB_disj, hτB_norm⟩


theorem frame10_verticalize_and_blue_miter_tube (hAvoidIso : AvoidPLChainIsoProp)
    (B₁₀ G₁₀ : Knot)
    (hChk10 : IsFrame10Checkpoint B₁₀ G₁₀)
    (hLk10 : gaussLinking G₁₀.curve B₁₀.curve = 0) :
    ∃ B_vt G₀ : Knot,
      B_vt.curve = smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ) ∧
      G₀.curve = smoothCornerRound frame10GreenW0Verts (1 / 65536 : ℝ) ∧
      RBGAnnulusChain B₁₀ 0 G₁₀ 0 B_vt 0 G₀ 0 ∧
      gaussLinking G₀.curve B_vt.curve = 0 ∧
      BlueMiterTubeSpec B_vt :=
by
  have hUnpackConstFam : ∀ (f : ℝ → R3),
      IsSmoothKnotFamily (fun _ θ => f θ) →
      ∃ K : Knot, K.curve = f := by
    intro f hFam
    have ht0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    refine ⟨{
      curve := f
      smooth := hFam.1.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
      periodic := hFam.2.1 0 ht0
      injOn := hFam.2.2.1 0 ht0
      immersion := hFam.2.2.2 0 ht0
    }, rfl⟩
  have hMkConstKnot : ∀ (L : List R3) (ε₀ : ℝ),
      0 < ε₀ → ε₀ ≤ 1 / 4 → IsSimplePoly L → ValidRoundingRadius L ε₀ →
      ∃ K : Knot, K.curve = smoothCornerRound L ε₀ := by
    intro L ε₀ hEpsPos hEpsLe hSimp hValid
    exact hUnpackConstFam (smoothCornerRound L ε₀)
      (parametric_corner_round_knot_family L.length (fun _ => L) (fun _ => ε₀)
        (fun _ => rfl)
        (fun _ => contDiff_const)
        contDiff_const
        (fun _ => ⟨hEpsPos, hEpsLe⟩)
        (fun _ _ => hSimp)
        (fun _ _ => hValid))
  obtain ⟨hSimpBvt, hValidBvt, hSimpG0, hValidG0, hChains⟩ :=
    frame10_riser_alignment_avoid_chains
  have hEpsPos : (0 : ℝ) < 1 / 65536 := by norm_num
  have hEpsLe : (1 / 65536 : ℝ) ≤ 1 / 4 := by norm_num
  obtain ⟨B_vt, hBvt_eq⟩ :=
    hMkConstKnot frame10BlueVtVerts (1 / 65536 : ℝ) hEpsPos hEpsLe hSimpBvt hValidBvt
  obtain ⟨G₀, hG0_eq⟩ :=
    hMkConstKnot frame10GreenW0Verts (1 / 65536 : ℝ) hEpsPos hEpsLe hSimpG0 hValidG0
  obtain ⟨hDisj10, ⟨Ψ_B, hFixB, hImgB1, hImgG1⟩, ⟨Ψ_G, hFixG, hImgB2, hImgG2⟩⟩ :=
    hChains hAvoidIso B₁₀ G₁₀ B_vt G₀ hChk10 hBvt_eq hG0_eq
  have hStep1 : RBGAnnulusStep B₁₀ 0 G₁₀ 0 B_vt 0 G₁₀ 0 :=
    RBGAnnulusStep.isotopy B₁₀ 0 G₁₀ 0 B_vt G₁₀ Ψ_B hFixB hImgB1 hImgG1
  have hStep2 : RBGAnnulusStep B_vt 0 G₁₀ 0 B_vt 0 G₀ 0 :=
    RBGAnnulusStep.isotopy B_vt 0 G₁₀ 0 B_vt G₀ Ψ_G hFixG hImgB2 hImgG2
  have hChain : RBGAnnulusChain B₁₀ 0 G₁₀ 0 B_vt 0 G₀ 0 :=
    RBGAnnulusChain.step B₁₀ 0 G₁₀ 0 B_vt 0 G₁₀ 0 B_vt 0 G₀ 0 hStep1
      (RBGAnnulusChain.step B_vt 0 G₁₀ 0 B_vt 0 G₀ 0 B_vt 0 G₀ 0 hStep2
        (RBGAnnulusChain.refl B_vt 0 G₀ 0))
  have hGauss : RBGGaussHomotopyInv := rbg_annulus_gauss_shrink_birth_extract.1
  have hLk_mid : gaussLinking G₁₀.curve B_vt.curve = 0 :=
    ambient_isotopy_preserves_zero_gauss_linking hGauss B₁₀ G₁₀ B_vt G₁₀
      hDisj10 Ψ_B hImgB1 hImgG1 hLk10
  have hΨB_inj : Function.Injective (Ψ_B.H 1) := by
    intro x y hxy
    have h1 := congrArg (Ψ_B.Hinv 1) hxy
    rw [Ψ_B.inv_left 1, Ψ_B.inv_left 1] at h1
    exact h1
  have hDisj_mid : Disjoint (Set.range B_vt.curve) (Set.range G₁₀.curve) := by
    rw [← hImgB1, ← hImgG1]
    exact Set.disjoint_image_of_injective hΨB_inj hDisj10
  have hLk0 : gaussLinking G₀.curve B_vt.curve = 0 :=
    ambient_isotopy_preserves_zero_gauss_linking hGauss B_vt G₁₀ B_vt G₀
      hDisj_mid Ψ_G hImgB2 hImgG2 hLk_mid
  have hMiterPack :
      ∃ W_miter : ℝ → R3,
        Disjoint (Set.range B_vt.curve) rbgTorus3 ∧
        (∀ u ∈ Set.Ioc (0 : ℝ) (5 / 16384),
          IsSimplePoly (miterOffsetVerts u) ∧
          ValidRoundingRadius (miterOffsetVerts u) (1 / 65536 : ℝ) ∧
          Disjoint (Set.range (smoothCornerRound (miterOffsetVerts u) (1 / 65536 : ℝ)))
            (rbgTorus3 ∪ Set.range B_vt.curve)) ∧
        Set.InjOn (projXY ∘ B_vt.curve) (Set.Ico 0 (2 * Real.pi)) ∧
        ContDiff ℝ (⊤ : ℕ∞) W_miter ∧
        (∀ θ : ℝ, W_miter (θ + 2 * Real.pi) = W_miter θ) ∧
        (∀ θ : ℝ, (W_miter θ) 2 = 0) ∧
        (∀ θ : ℝ, 0 < (deriv B_vt.curve θ) 0 * (W_miter θ) 1 -
                      (deriv B_vt.curve θ) 1 * (W_miter θ) 0) ∧
        (∀ (u θ : ℝ),
          smoothCornerRound (miterOffsetVerts u) (1 / 65536 : ℝ) θ =
            B_vt.curve θ + u • W_miter θ) ∧
        (∀ φ ∈ Set.Icc (-(Real.pi / 28)) (Real.pi / 28),
          B_vt.curve φ =
            q4096ToR3 (-2470, -896, 0) + φ • ((7 / Real.pi : ℝ) • q4096ToR3 (6, -8, 640)) ∧
          deriv B_vt.curve φ = (7 / Real.pi : ℝ) • q4096ToR3 (6, -8, 640) ∧
          W_miter φ = BraidClosure.mkR3 (4 / 5) (3 / 5) 0) :=
    ⟨smoothCornerRound blueMiterVecs (1 / 65536 : ℝ),
      blue_miter_offset_shells_and_planar_immersion B_vt hBvt_eq hSimpBvt hValidBvt⟩
  obtain ⟨W_miter, hDisjTorus, hShells, hInjXY, hWSmooth, hWPer, hWZ, hCrossPos, hLin, hCollar⟩ :=
    hMiterPack
  have hMiterSpec : BlueMiterTubeSpec B_vt := by
    refine ⟨hSimpBvt, hValidBvt, hDisjTorus, hShells, ?_⟩
    intro avoid r_max hClosed hDisjAv hr_max
    obtain ⟨r_B, hrB_pos, hrB_max, hrB_bound, hFramed, hDisjTube, hNormLt⟩ :=
      planar_immersed_miter_zero_framed_tube hGauss gauss_linking_zero_of_disjoint_upper_disks
        B_vt W_miter hInjXY hWSmooth hWPer hWZ hCrossPos avoid r_max hClosed hDisjAv hr_max
    let τ_B : ℝ × (ℝ × ℝ) → R3 := fun p =>
      B_vt.curve p.1 + (r_B * p.2.1) • W_miter p.1 +
        (r_B * p.2.2) • crossR3 (deriv B_vt.curve p.1) (W_miter p.1)
    refine ⟨r_B, τ_B, hrB_pos, hrB_max, hrB_bound, hFramed, hDisjTube, hNormLt, ?_, ?_⟩
    · intro θ
      change B_vt.curve θ + (r_B * (1 / 4)) • W_miter θ +
        (r_B * 0) • crossR3 (deriv B_vt.curve θ) (W_miter θ) =
        smoothCornerRound (miterOffsetVerts (r_B / 4)) (1 / 65536 : ℝ) θ
      have h_quarter : r_B * (1 / 4 : ℝ) = r_B / 4 := by ring
      rw [h_quarter, mul_zero, zero_smul, add_zero]
      exact (hLin (r_B / 4) θ).symm
    · intro φ hφ w _
      rcases hCollar φ hφ with ⟨hC1, hC2, hC3⟩
      change B_vt.curve φ + (r_B * w.1) • W_miter φ +
        (r_B * w.2) • crossR3 (deriv B_vt.curve φ) (W_miter φ) = _
      rw [hC1, hC2, hC3]
  exact ⟨B_vt, G₀, hBvt_eq, hG0_eq, hChain, hLk0, hMiterSpec⟩


theorem smooth_family_isotopy_and_zero_linking : (∀ (avoid : Set R3), IsClosed avoid →
      ∀ (Γ : ℝ → ℝ → R3), IsSmoothKnotFamily Γ →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ t)) avoid) →
        ∃ Ψ : AmbientIsotopy,
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ avoid, Ψ.H t x = x) ∧
          Ψ.H 1 '' Set.range (Γ 0) = Set.range (Γ 1)) ∧
    (RBGGaussHomotopyInv →
      ∀ (K₁ K₂ B : Knot) (Ψ : AmbientIsotopy),
        Disjoint (Set.range K₁.curve) (Set.range B.curve) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.range B.curve, Ψ.H t x = x) →
        Ψ.H 1 '' Set.range K₁.curve = Set.range K₂.curve →
        gaussLinking K₁.curve B.curve = 0 →
        gaussLinking K₂.curve B.curve = 0) :=
by
  constructor
  · intro avoid hClosed Γ hFam hDisj_fam
    let I : Set ℝ := Set.Icc (0 : ℝ) 1
    let AmbIsoFixing : Set R3 → Set R3 → Prop := fun A B =>
      ∃ Ψ : AmbientIsotopy,
        (∀ t ∈ I, ∀ x ∈ avoid, Ψ.H t x = x) ∧
        Ψ.H 1 '' A = B
    have hSymm : ∀ {A B : Set R3}, AmbIsoFixing A B → AmbIsoFixing B A := by
      rintro A B ⟨Ψ, hFix, hImg⟩
      refine ⟨{
        H := Ψ.Hinv
        Hinv := Ψ.H
        smooth := Ψ.smooth_inv
        smooth_inv := Ψ.smooth
        inv_left := Ψ.inv_right
        inv_right := Ψ.inv_left
        start := by
          funext x
          calc Ψ.Hinv 0 x = Ψ.Hinv 0 (Ψ.H 0 x) := by rw [Ψ.start]; rfl
            _ = x := Ψ.inv_left 0 x
      }, ?_, ?_⟩
      · intro t ht x hx
        calc Ψ.Hinv t x = Ψ.Hinv t (Ψ.H t x) := by rw [hFix t ht x hx]
          _ = x := Ψ.inv_left t x
      · change Ψ.Hinv 1 '' B = A
        rw [← hImg, Set.image_image]
        simp only [Ψ.inv_left 1, Set.image_id']
    have hTrans : ∀ {A B C : Set R3},
        AmbIsoFixing A B → AmbIsoFixing B C → AmbIsoFixing A C := by
      rintro A B C ⟨Ψ₁, hFix₁, hImg₁⟩ ⟨Ψ₂, hFix₂, hImg₂⟩
      have hSm : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t x => Ψ₂.H t (Ψ₁.H t x)) := by
        change ContDiff ℝ (⊤ : ℕ∞)
          ((Function.uncurry Ψ₂.H) ∘ fun p : ℝ × R3 => (p.1, Function.uncurry Ψ₁.H p))
        exact Ψ₂.smooth.comp (contDiff_fst.prodMk Ψ₁.smooth)
      have hSmInv : ContDiff ℝ (⊤ : ℕ∞)
          (Function.uncurry fun t z => Ψ₁.Hinv t (Ψ₂.Hinv t z)) := by
        change ContDiff ℝ (⊤ : ℕ∞)
          ((Function.uncurry Ψ₁.Hinv) ∘ fun p : ℝ × R3 => (p.1, Function.uncurry Ψ₂.Hinv p))
        exact Ψ₁.smooth_inv.comp (contDiff_fst.prodMk Ψ₂.smooth_inv)
      refine ⟨{
        H := fun t x => Ψ₂.H t (Ψ₁.H t x)
        Hinv := fun t z => Ψ₁.Hinv t (Ψ₂.Hinv t z)
        smooth := hSm
        smooth_inv := hSmInv
        inv_left := fun t x => by rw [Ψ₂.inv_left, Ψ₁.inv_left]
        inv_right := fun t z => by rw [Ψ₁.inv_right, Ψ₂.inv_right]
        start := by
          funext x
          change Ψ₂.H 0 (Ψ₁.H 0 x) = x
          rw [Ψ₁.start, Ψ₂.start]
          rfl
      }, ?_, ?_⟩
      · intro t ht x hx
        change Ψ₂.H t (Ψ₁.H t x) = x
        rw [hFix₁ t ht x hx, hFix₂ t ht x hx]
      · change (fun x => Ψ₂.H 1 (Ψ₁.H 1 x)) '' A = C
        rw [← Set.image_image, hImg₁, hImg₂]
    have hLocal : ∀ t₀ ∈ I, ∃ δ : ℝ, 0 < δ ∧
        ∀ t ∈ I, |t - t₀| < δ → AmbIsoFixing (Set.range (Γ t₀)) (Set.range (Γ t)) := by
      intro t₀ ht₀
      let K₀ : Knot := {
        curve := Γ t₀
        smooth := hFam.1.comp (contDiff_const.prodMk contDiff_id)
        periodic := hFam.2.1 t₀ ht₀
        injOn := hFam.2.2.1 t₀ ht₀
        immersion := hFam.2.2.2 t₀ ht₀
      }
      obtain ⟨r₀, Φ, hr₀_pos, hr₀_le, hΦ_src, hΦ_diff, hΦ_symm_diff, hΦ_core⟩ :=
        knot_solid_torus_tubular_nhd K₀
      have hCore_img : Φ '' stdUnitCircle = Set.range (Γ t₀) := by
        unfold stdUnitCircle
        rw [← Set.range_comp]
        exact congrArg Set.range (funext hΦ_core)
      obtain ⟨r₁, hr₁_pos, hr₁_le, hDisj_r₁, hSec⟩ :=
        knot_family_avoiding_tubular_sections avoid hClosed Γ hFam t₀ ht₀
          (hDisj_fam t₀ ht₀) r₀ Φ hr₀_pos hr₀_le hΦ_src hΦ_diff hΦ_symm_diff hΦ_core
      obtain ⟨δ_sec, hδ_sec_pos, hSupIso⟩ :=
        supported_solid_torus_section_isotopy r₀ Φ hr₀_pos hr₀_le hΦ_src
          hΦ_diff hΦ_symm_diff r₁ hr₁_pos hr₁_le
      obtain ⟨δ_t, hδ_t_pos, hNear⟩ := hSec δ_sec hδ_sec_pos
      refine ⟨δ_t, hδ_t_pos, fun t ht hdist => ?_⟩
      obtain ⟨ξ, hξ_sm, hξ_per, hξ_bd, hξ_img⟩ := hNear t ht hdist
      obtain ⟨Ψ, hΨ_supp, hΨ_img⟩ := hSupIso ξ hξ_sm hξ_per hξ_bd
      refine ⟨Ψ, ?_, ?_⟩
      · intro s _ x hx
        exact hΨ_supp s x (fun hx_in => Set.disjoint_left.mp hDisj_r₁ hx_in hx)
      · rw [hCore_img, hξ_img] at hΨ_img
        exact hΨ_img
    let P_iso : ℝ → Prop := fun t => AmbIsoFixing (Set.range (Γ 0)) (Set.range (Γ t))
    let GoodBall : ℝ → ℝ → Prop := fun t₀ δ =>
      t₀ ∈ I ∧ 0 < δ ∧ ∀ t ∈ I, |t - t₀| < δ → AmbIsoFixing (Set.range (Γ t₀)) (Set.range (Γ t))
    let U₁ : Set ℝ := {x : ℝ | ∃ t₀ δ : ℝ, P_iso t₀ ∧ GoodBall t₀ δ ∧ x ∈ Metric.ball t₀ δ}
    let U₂ : Set ℝ := {x : ℝ | ∃ t₀ δ : ℝ, ¬ P_iso t₀ ∧ GoodBall t₀ δ ∧ x ∈ Metric.ball t₀ δ}
    have hU₁_open : IsOpen U₁ := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨t₀, δ, hp, hb, hx⟩
      exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx)
        (fun y hy => ⟨t₀, δ, hp, hb, hy⟩)
    have hU₂_open : IsOpen U₂ := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨t₀, δ, hnp, hb, hx⟩
      exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx)
        (fun y hy => ⟨t₀, δ, hnp, hb, hy⟩)
    have hCover : I ⊆ U₁ ∪ U₂ := by
      intro t ht
      obtain ⟨δ, hδ_pos, hδ_near⟩ := hLocal t ht
      have hb : GoodBall t δ := ⟨ht, hδ_pos, hδ_near⟩
      have hmem : t ∈ Metric.ball t δ := Metric.mem_ball_self hδ_pos
      by_cases hp : P_iso t
      · exact Or.inl ⟨t, δ, hp, hb, hmem⟩
      · exact Or.inr ⟨t, δ, hp, hb, hmem⟩
    have hDisj_U : I ∩ (U₁ ∩ U₂) = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx_I, ⟨t₁, δ₁, hp₁, hb₁, hx₁⟩, ⟨t₂, δ₂, hnp₂, hb₂, hx₂⟩⟩
      rw [Metric.mem_ball, Real.dist_eq] at hx₁ hx₂
      have h₁x : AmbIsoFixing (Set.range (Γ t₁)) (Set.range (Γ x)) := hb₁.2.2 x hx_I hx₁
      have h₂x : AmbIsoFixing (Set.range (Γ t₂)) (Set.range (Γ x)) := hb₂.2.2 x hx_I hx₂
      exact hnp₂ (hTrans hp₁ (hTrans h₁x (hSymm h₂x)))
    have hSub_or : I ⊆ U₁ ∨ I ⊆ U₂ :=
      isPreconnected_iff_subset_of_disjoint.mp isPreconnected_Icc
        U₁ U₂ hU₁_open hU₂_open hCover hDisj_U
    have h0_I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    have h1_I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
    rcases hSub_or with hSub₁ | hSub₂
    · obtain ⟨t₁, δ₁, hp₁, hb₁, hx₁⟩ := hSub₁ h1_I
      rw [Metric.mem_ball, Real.dist_eq] at hx₁
      exact hTrans hp₁ (hb₁.2.2 1 h1_I hx₁)
    · exfalso
      obtain ⟨t₂, δ₂, hnp₂, hb₂, hx₂⟩ := hSub₂ h0_I
      rw [Metric.mem_ball, Real.dist_eq] at hx₂
      exact hnp₂ (hSymm (hb₂.2.2 0 h0_I hx₂))
  · intro hGauss K₁ K₂ B Ψ hDisj hFix hImgK hLk
    have h1_I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hImgB : Ψ.H 1 '' Set.range B.curve = Set.range B.curve := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [hFix 1 h1_I x hx]
      · intro hy
        exact ⟨y, hy, hFix 1 h1_I y hy⟩
    exact ambient_isotopy_preserves_zero_gauss_linking
      hGauss B K₁ B K₂ hDisj.symm Ψ hImgB hImgK hLk


theorem collinear_subdiv_and_cyclic_shift_tools : (∀ (L_a L_b : List R3) (A C : R3) (ε₀ α : ℝ),
      let U := L_a ++ [A, C] ++ L_b
      let P_α := (1 - α) • A + α • C
      let U' := L_a ++ [A, P_α, C] ++ L_b
      IsSimplePoly U →
      ValidRoundingRadius U ε₀ →
      0 < ε₀ →
      ε₀ ≤ 1 / 16 →
      α ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) →
      IsSimplePoly U' ∧
      plPolyImage U' = plPolyImage U ∧
      ValidRoundingRadius U' ε₀ ∧
      (∀ k : Fin U'.length,
        cornerTri U' ε₀ k ⊆ plPolyImage U ∪ ⋃ j : Fin U.length, cornerTri U ε₀ j)) ∧
    (∀ (avoid : Set R3) (pref suff : List R3) (ε₀ : ℝ),
      suff ≠ [] →
      IsSimplePoly (pref ++ suff) →
      ValidRoundingRadius (pref ++ suff) ε₀ →
      Disjoint (plPolyImage (pref ++ suff)) avoid →
      (∀ k : Fin (pref ++ suff).length, Disjoint (cornerTri (pref ++ suff) ε₀ k) avoid) →
      IsSimplePoly (suff ++ pref) ∧
      ValidRoundingRadius (suff ++ pref) ε₀ ∧
      Set.range (smoothCornerRound (suff ++ pref) ε₀) =
        Set.range (smoothCornerRound (pref ++ suff) ε₀) ∧
      (∀ k : Fin (suff ++ pref).length, Disjoint (cornerTri (suff ++ pref) ε₀ k) avoid) ∧
      Relation.ReflTransGen (AvoidPLStep avoid) (pref ++ suff) (suff ++ pref)) :=
by
  have getElem_congr_idx :
      ∀ {L : List R3} {a b : ℕ} (h : a = b) (ha : a < L.length) (hb : b < L.length),
        L[a]'ha = L[b]'hb := by
    rintro _ _ _ rfl _ _
    rfl
  have plCurve_add_int_mul :
      ∀ (W : List R3) (t : ℝ) (q : ℤ),
        plCurve W (t + (q : ℝ) * (W.length : ℝ)) = plCurve W t := by
    intro W t q
    unfold plCurve
    split_ifs with h
    · rfl
    · have hn_pos : (0 : ℝ) < (W.length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      have hn_ne : (W.length : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hdiv :
          (t + (q : ℝ) * (W.length : ℝ)) / (W.length : ℝ) = t / (W.length : ℝ) + (q : ℝ) := by
        rw [add_div, mul_div_cancel_right₀ (q : ℝ) hn_ne]
      have hs :
          t + (q : ℝ) * (W.length : ℝ) -
              (W.length : ℝ) *
                (Int.floor ((t + (q : ℝ) * (W.length : ℝ)) / (W.length : ℝ)) : ℝ) =
            t - (W.length : ℝ) * (Int.floor (t / (W.length : ℝ)) : ℝ) := by
        rw [hdiv, Int.floor_add_intCast]
        push_cast
        ring
      dsimp only []
      simp only [hs]
  have plCurve_add_len :
      ∀ (W : List R3) (t : ℝ), plCurve W (t + (W.length : ℝ)) = plCurve W t := by
    intro W t
    simpa using plCurve_add_int_mul W t 1
  have plCurve_sub_len :
      ∀ (W : List R3) (t : ℝ), plCurve W (t - (W.length : ℝ)) = plCurve W t := by
    intro W t
    have h := plCurve_add_int_mul W t (-1)
    simpa [sub_eq_add_neg] using h
  have plCurve_seg :
      ∀ (W : List R3) (h : W.length ≠ 0) (m : ℕ) (hm : m < W.length) (β : ℝ),
        0 ≤ β → β < 1 →
        plCurve W ((m : ℝ) + β) =
          (1 - β) • (W[m]'hm) +
            β • (W[(m + 1) % W.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h))) := by
    intro W h m hm β hβ0 hβ1
    unfold plCurve
    simp only [h, ↓reduceDIte]
    have hm_le : (m : ℝ) + 1 ≤ (W.length : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
    have hn_pos : (0 : ℝ) < (W.length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have h_t0 : 0 ≤ (m : ℝ) + β := by positivity
    have h_tn : (m : ℝ) + β < (W.length : ℝ) := by linarith
    have hfl_div : Int.floor (((m : ℝ) + β) / (W.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simpa using div_nonneg h_t0 (le_of_lt hn_pos),
        by simpa using (div_lt_one hn_pos).mpr h_tn⟩
    have hs_eq :
        (m : ℝ) + β - (W.length : ℝ) * (Int.floor (((m : ℝ) + β) / (W.length : ℝ)) : ℝ) =
          (m : ℝ) + β := by
      rw [hfl_div]
      ring
    have hfl_s : Int.floor ((m : ℝ) + β) = (m : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    simp only [hs_eq, hfl_s, Int.toNat_natCast]
    have hα_eq : (m : ℝ) + β - (m : ℝ) = β := by ring
    rw [hα_eq, getElem_congr_idx (Nat.mod_eq_of_lt hm) _ hm]
  have plCurve_edge_icc :
      ∀ (W : List R3) (h : W.length ≠ 0) (m : ℕ) (hm : m < W.length) (β : ℝ),
        0 ≤ β → β ≤ 1 →
        plCurve W ((m : ℝ) + β) =
          (1 - β) • (W[m]'hm) +
            β • (W[(m + 1) % W.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h))) := by
    intro W h m hm β hβ0 hβ1
    rcases lt_or_eq_of_le hβ1 with hlt | rfl
    · exact plCurve_seg W h m hm β hβ0 hlt
    · rw [sub_self, zero_smul, zero_add, one_smul]
      by_cases hm1 : m + 1 < W.length
      · have h1 : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) + 0 := by push_cast; ring
        rw [h1, plCurve_seg W h (m + 1) hm1 0 le_rfl zero_lt_one]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact getElem_congr_idx (Nat.mod_eq_of_lt hm1).symm hm1 _
      · have hm_eq : m + 1 = W.length := by omega
        have h1 : (m : ℝ) + 1 = ((0 : ℕ) : ℝ) + 0 + (W.length : ℝ) := by
          have : (m : ℝ) + 1 = (W.length : ℝ) := by exact_mod_cast hm_eq
          push_cast; linarith
        have h0_lt : 0 < W.length := Nat.pos_of_ne_zero h
        rw [h1, plCurve_add_len, plCurve_seg W h 0 h0_lt 0 le_rfl zero_lt_one]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        have hmod0 : (m + 1) % W.length = 0 := by rw [hm_eq, Nat.mod_self]
        exact getElem_congr_idx hmod0.symm h0_lt _
  have plCurve_subseg_eq_image :
      ∀ (W : List R3) (h : W.length ≠ 0) (m : ℕ) (hm : m < W.length) (a b : ℝ),
        0 ≤ a → a ≤ b → b ≤ 1 →
        segment ℝ (plCurve W ((m : ℝ) + a)) (plCurve W ((m : ℝ) + b)) =
          plCurve W '' Set.Icc ((m : ℝ) + a) ((m : ℝ) + b) := by
    intro W h m hm a b ha hab hb
    let P : R3 := W[m]'hm
    let Q : R3 := W[(m + 1) % W.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h))
    have hpa : plCurve W ((m : ℝ) + a) = (1 - a) • P + a • Q :=
      plCurve_edge_icc W h m hm a ha (le_trans hab hb)
    have hpb : plCurve W ((m : ℝ) + b) = (1 - b) • P + b • Q :=
      plCurve_edge_icc W h m hm b (le_trans ha hab) hb
    apply Set.Subset.antisymm
    · intro x hx
      rw [segment_eq_image] at hx
      rcases hx with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      let u : ℝ := (1 - θ) * a + θ * b
      have hua : a ≤ u := by dsimp [u]; nlinarith
      have hub : u ≤ b := by dsimp [u]; nlinarith
      refine ⟨(m : ℝ) + u, ⟨by linarith, by linarith⟩, ?_⟩
      rw [plCurve_edge_icc W h m hm u (le_trans ha hua) (le_trans hub hb), hpa, hpb]
      dsimp [u]
      module
    · rintro x ⟨s, ⟨hsa, hsb⟩, rfl⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · have hs_eq : s = (m : ℝ) + a := by linarith
        rw [hs_eq]
        exact left_mem_segment ℝ _ _
      · let u : ℝ := s - (m : ℝ)
        have hu0 : 0 ≤ u := by dsimp [u]; linarith
        have hu1 : u ≤ 1 := by dsimp [u]; linarith
        have hs_u : s = (m : ℝ) + u := by dsimp [u]; ring
        let θ : ℝ := (u - a) / (b - a)
        have hba_pos : 0 < b - a := by linarith
        have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
        have hθ0 : 0 ≤ θ := div_nonneg (by dsimp [u]; linarith) (le_of_lt hba_pos)
        have hθ1 : θ ≤ 1 := (div_le_one hba_pos).mpr (by dsimp [u]; linarith)
        have hu_comb : (1 - θ) * a + θ * b = u := by
          dsimp [θ]
          field_simp [hba_ne]
          ring
        rw [segment_eq_image]
        refine ⟨θ, ⟨hθ0, hθ1⟩, ?_⟩
        rw [hs_u, plCurve_edge_icc W h m hm u hu0 hu1, hpa, hpb, ← hu_comb]
        module
  have mem_convexHull_three :
      ∀ (p₁ p₂ p₃ x : R3),
        x ∈ convexHull ℝ ({p₁, p₂, p₃} : Set R3) →
        ∃ w₁ w₂ w₃ : ℝ,
          0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
          x = w₁ • p₁ + w₂ • p₂ + w₃ • p₃ := by
    intro p₁ p₂ p₃ x hx
    let H : Set R3 := {y : R3 | ∃ w₁ w₂ w₃ : ℝ,
      0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧ y = w₁ • p₁ + w₂ • p₂ + w₃ • p₃}
    have hSub : ({p₁, p₂, p₃} : Set R3) ⊆ H := by
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    have hConv : Convex ℝ H := by
      rintro y₁ ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, hu_sum, rfl⟩
        y₂ ⟨v₁, v₂, v₃, hv₁, hv₂, hv₃, hv_sum, rfl⟩ a b ha hb hab
      refine ⟨a * u₁ + b * v₁, a * u₂ + b * v₂, a * u₃ + b * v₃,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      module
    exact convexHull_min hSub hConv hx

  
  have hStepShift :
      ∀ (v : R3) (vs : List R3) (ε₀ : ℝ),
        (IsSimplePoly (v :: vs) ↔ IsSimplePoly (vs ++ [v])) ∧
        plPolyImage (v :: vs) = plPolyImage (vs ++ [v]) ∧
        (ValidRoundingRadius (v :: vs) ε₀ ↔ ValidRoundingRadius (vs ++ [v]) ε₀) ∧
        Set.range (smoothCornerRound (vs ++ [v]) ε₀) =
          Set.range (smoothCornerRound (v :: vs) ε₀) ∧
        (⋃ k : Fin (vs ++ [v]).length, cornerTri (vs ++ [v]) ε₀ k) =
          ⋃ j : Fin (v :: vs).length, cornerTri (v :: vs) ε₀ j := by
    intro v vs ε₀
    let V₁ : List R3 := v :: vs
    let V₂ : List R3 := vs ++ [v]
    let n : ℕ := vs.length + 1
    have hlen1 : V₁.length = n := rfl
    have hlen2 : V₂.length = n := by simp [V₂, n]
    have hn_pos : 0 < n := by omega
    have hn_pos1 : 0 < V₁.length := by rw [hlen1]; exact hn_pos
    have hn_pos2 : 0 < V₂.length := by rw [hlen2]; exact hn_pos
    have hn_ne1 : V₁.length ≠ 0 := ne_of_gt hn_pos1
    have hn_ne2 : V₂.length ≠ 0 := ne_of_gt hn_pos2
    have hn_r_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hn_r_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hGetShift :
        ∀ (m : ℕ) (hm : m < n),
          V₂[m]'(by rw [hlen2]; exact hm) = V₁[(m + 1) % n]'(by rw [hlen1]; exact Nat.mod_lt _ hn_pos) := by
      intro m hm
      by_cases hlt : m < vs.length
      · have hm1 : m + 1 < n := by omega
        have hmod : (m + 1) % n = m + 1 := Nat.mod_eq_of_lt hm1
        have hL : V₂[m]'(by rw [hlen2]; exact hm) = vs[m]'hlt := List.getElem_append_left hlt
        have hR : V₁[(m + 1) % n]'(by rw [hlen1]; exact Nat.mod_lt _ hn_pos) =
            V₁[m + 1]'(by rw [hlen1]; exact hm1) :=
          getElem_congr_idx hmod _ (by rw [hlen1]; exact hm1)
        rw [hL, hR]
        rfl
      · have hm_eq : m = vs.length := by omega
        have hmod : (m + 1) % n = 0 := by
          have : m + 1 = n := by omega
          rw [this, Nat.mod_self]
        have hL : V₂[m]'(by rw [hlen2]; exact hm) = v := by
          subst hm_eq
          simp [V₂]
        have hR : V₁[(m + 1) % n]'(by rw [hlen1]; exact Nat.mod_lt _ hn_pos) =
            V₁[0]'hn_pos1 :=
          getElem_congr_idx hmod _ hn_pos1
        rw [hL, hR]
        rfl
    have hModShift :
        ∀ (k : ℕ),
          V₂[k % n]'(by rw [hlen2]; exact Nat.mod_lt _ hn_pos) =
            V₁[(k + 1) % n]'(by rw [hlen1]; exact Nat.mod_lt _ hn_pos) := by
      intro k
      have h1 := hGetShift (k % n) (Nat.mod_lt k hn_pos)
      have hmod : (k % n + 1) % n = (k + 1) % n := Nat.mod_add_mod k n 1
      rw [h1]
      exact getElem_congr_idx hmod _ _
    have hPlShift : ∀ t : ℝ, plCurve V₂ t = plCurve V₁ (t + 1) := by
      intro t
      let q : ℤ := Int.floor (t / (n : ℝ))
      let s : ℝ := t - (n : ℝ) * (q : ℝ)
      have hs0 : 0 ≤ s := by
        have hfl : (q : ℝ) ≤ t / (n : ℝ) := Int.floor_le _
        have hmul : (q : ℝ) * (n : ℝ) ≤ t := (le_div_iff₀ hn_r_pos).mp hfl
        dsimp [s]; linarith
      have hsn : s < (n : ℝ) := by
        have hlt : t / (n : ℝ) < (q : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul : t < ((q : ℝ) + 1) * (n : ℝ) := (div_lt_iff₀ hn_r_pos).mp hlt
        dsimp [s]; linarith
      let k : ℕ := (Int.floor s).toNat
      have hfls0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
      have hflsn : Int.floor s < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hsn)
      have hk_lt : k < n := by dsimp [k]; omega
      have hk_r : (k : ℝ) = (Int.floor s : ℝ) := by
        dsimp [k]; exact_mod_cast Int.toNat_of_nonneg hfls0
      let β : ℝ := s - (k : ℝ)
      have hβ0 : 0 ≤ β := by
        have := Int.floor_le s
        dsimp [β]; linarith
      have hβ1 : β < 1 := by
        have := Int.lt_floor_add_one s
        dsimp [β]; linarith
      have ht_decomp : t = ((k : ℝ) + β) + (q : ℝ) * (V₂.length : ℝ) := by
        rw [hlen2]; dsimp [β, s]; ring
      have ht1_decomp : t + 1 = (((k + 1 : ℕ) : ℝ) + β) + (q : ℝ) * (V₁.length : ℝ) := by
        rw [hlen1]; push_cast; dsimp [β, s]; ring
      have hLHS : plCurve V₂ t = plCurve V₂ ((k : ℝ) + β) := by
        rw [ht_decomp, plCurve_add_int_mul]
      have hRHS : plCurve V₁ (t + 1) = plCurve V₁ (((k + 1 : ℕ) : ℝ) + β) := by
        rw [ht1_decomp, plCurve_add_int_mul]
      rw [hLHS, hRHS, plCurve_seg V₂ hn_ne2 k (by rw [hlen2]; exact hk_lt) β hβ0 hβ1]
      by_cases hk1 : k + 1 < n
      · rw [plCurve_seg V₁ hn_ne1 (k + 1) (by rw [hlen1]; exact hk1) β hβ0 hβ1]
        have hA : V₂[k]'(by rw [hlen2]; exact hk_lt) = V₁[k + 1]'(by rw [hlen1]; exact hk1) := by
          rw [hGetShift k hk_lt]
          exact getElem_congr_idx (Nat.mod_eq_of_lt hk1) _ _
        have hB :
            V₂[(k + 1) % V₂.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne2)) =
              V₁[(k + 1 + 1) % V₁.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne1)) := by
          have hL :
              V₂[(k + 1) % V₂.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne2)) =
                V₂[(k + 1) % n]'(by rw [hlen2]; exact Nat.mod_lt _ hn_pos) :=
            getElem_congr_idx (by rw [hlen2]) _ _
          have hR :
              V₁[(k + 1 + 1) % V₁.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne1)) =
                V₁[(k + 1 + 1) % n]'(by rw [hlen1]; exact Nat.mod_lt _ hn_pos) :=
            getElem_congr_idx (by rw [hlen1]) _ _
          rw [hL, hR]
          exact hModShift (k + 1)
        rw [hA, hB]
      · have hk_eq : k + 1 = n := by omega
        have hwrap : ((k + 1 : ℕ) : ℝ) + β = ((0 : ℕ) : ℝ) + β + (V₁.length : ℝ) := by
          have hk_r_eq : ((k + 1 : ℕ) : ℝ) = (V₁.length : ℝ) := by
            rw [hlen1]
            exact_mod_cast hk_eq
          rw [hk_r_eq]
          push_cast
          ring
        rw [hwrap, plCurve_add_len, plCurve_seg V₁ hn_ne1 0 hn_pos1 β hβ0 hβ1]
        have hA : V₂[k]'(by rw [hlen2]; exact hk_lt) = V₁[0]'hn_pos1 := by
          rw [hGetShift k hk_lt]
          have hmod0 : (k + 1) % n = 0 := by rw [hk_eq, Nat.mod_self]
          exact getElem_congr_idx hmod0 _ _
        have hB :
            V₂[(k + 1) % V₂.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne2)) =
              V₁[(0 + 1) % V₁.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne1)) := by
          have hmod0 : (k + 1) % V₂.length = 0 := by rw [hlen2, hk_eq, Nat.mod_self]
          rw [getElem_congr_idx hmod0 _ hn_pos2, hGetShift 0 hn_pos]
          exact getElem_congr_idx (by rw [hlen1]) _ _
        rw [hA, hB]
    let cycFwd : ℝ → ℝ := fun s => if s + 1 < (n : ℝ) then s + 1 else s + 1 - (n : ℝ)
    let cycBwd : ℝ → ℝ := fun u => if 1 ≤ u then u - 1 else u - 1 + (n : ℝ)
    have hFwd_mem : ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ), cycFwd s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
      intro s ⟨hs0, hsn⟩
      dsimp [cycFwd]
      split_ifs with h
      · exact ⟨by linarith, h⟩
      · exact ⟨by linarith, by linarith⟩
    have hBwd_mem : ∀ u ∈ Set.Ico (0 : ℝ) (n : ℝ), cycBwd u ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
      intro u ⟨hu0, hun⟩
      dsimp [cycBwd]
      split_ifs with h
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hBwdFwd : ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ), cycBwd (cycFwd s) = s := by
      intro s ⟨hs0, hsn⟩
      dsimp [cycFwd, cycBwd]
      split_ifs with h1 h2 h2
      · ring
      · linarith
      · linarith
      · ring
    have hFwdBwd : ∀ u ∈ Set.Ico (0 : ℝ) (n : ℝ), cycFwd (cycBwd u) = u := by
      intro u ⟨hu0, hun⟩
      dsimp [cycFwd, cycBwd]
      split_ifs with h1 h2 h2
      · ring
      · linarith
      · linarith
      · ring
    have hPlFwd : ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ), plCurve V₂ s = plCurve V₁ (cycFwd s) := by
      intro s _
      dsimp [cycFwd]
      split_ifs with h
      · exact hPlShift s
      · rw [hPlShift s, ← plCurve_sub_len V₁ (s + 1)]
        rfl
    have hImgEq : plPolyImage V₁ = plPolyImage V₂ := by
      unfold plPolyImage
      rw [hlen1, hlen2]
      apply Set.Subset.antisymm
      · rintro x ⟨u, hu, rfl⟩
        refine ⟨cycBwd u, hBwd_mem u hu, ?_⟩
        rw [hPlFwd (cycBwd u) (hBwd_mem u hu), hFwdBwd u hu]
      · rintro x ⟨s, hs, rfl⟩
        exact ⟨cycFwd s, hFwd_mem s hs, (hPlFwd s hs).symm⟩
    have hSimpIff : IsSimplePoly V₁ ↔ IsSimplePoly V₂ := by
      unfold IsSimplePoly
      rw [hlen1, hlen2]
      constructor
      · rintro ⟨h3, hinj⟩
        refine ⟨h3, fun s hs t ht heq => ?_⟩
        rw [hPlFwd s hs, hPlFwd t ht] at heq
        have h_eq := hinj (cycFwd s) (hFwd_mem s hs) (cycFwd t) (hFwd_mem t ht) heq
        calc s = cycBwd (cycFwd s) := (hBwdFwd s hs).symm
          _ = cycBwd (cycFwd t) := by rw [h_eq]
          _ = t := hBwdFwd t ht
      · rintro ⟨h3, hinj⟩
        refine ⟨h3, fun u hu w hw heq => ?_⟩
        have hu' : plCurve V₂ (cycBwd u) = plCurve V₁ u := by
          rw [hPlFwd (cycBwd u) (hBwd_mem u hu), hFwdBwd u hu]
        have hw' : plCurve V₂ (cycBwd w) = plCurve V₁ w := by
          rw [hPlFwd (cycBwd w) (hBwd_mem w hw), hFwdBwd w hw]
        rw [← hu', ← hw'] at heq
        have h_eq := hinj (cycBwd u) (hBwd_mem u hu) (cycBwd w) (hBwd_mem w hw) heq
        calc u = cycFwd (cycBwd u) := (hFwdBwd u hu).symm
          _ = cycFwd (cycBwd w) := by rw [h_eq]
          _ = w := hFwdBwd w hw
    let σ : Fin V₂.length → Fin V₁.length :=
      fun k => ⟨(k.val + 1) % n, by rw [hlen1]; exact Nat.mod_lt _ hn_pos⟩
    let τ : Fin V₁.length → Fin V₂.length :=
      fun j => ⟨(j.val + n - 1) % n, by rw [hlen2]; exact Nat.mod_lt _ hn_pos⟩
    have hτσ : ∀ k : Fin V₂.length, τ (σ k) = k := by
      intro k
      apply Fin.ext
      dsimp [σ, τ]
      have hk : k.val < n := by have := k.isLt; omega
      by_cases hk1 : k.val + 1 < n
      · rw [Nat.mod_eq_of_lt hk1]
        have h1 : k.val + 1 + n - 1 = k.val + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have hk_eq : k.val + 1 = n := by omega
        rw [hk_eq, Nat.mod_self]
        have h1 : 0 + n - 1 = k.val := by omega
        rw [h1, Nat.mod_eq_of_lt hk]
    have hστ : ∀ j : Fin V₁.length, σ (τ j) = j := by
      intro j
      apply Fin.ext
      dsimp [σ, τ]
      have hj : j.val < n := j.isLt
      by_cases hj0 : j.val = 0
      · have h0_sub : 0 + n - 1 = n - 1 := by omega
        have hn1_lt : n - 1 < n := by omega
        have hn1_add : n - 1 + 1 = n := by omega
        rw [hj0, h0_sub, Nat.mod_eq_of_lt hn1_lt, hn1_add, Nat.mod_self]
      · have hj_ge1 : 1 ≤ j.val := by omega
        have hj1_lt : j.val - 1 < n := by omega
        have h1 : j.val + n - 1 = (j.val - 1) + n := by omega
        have h2 : j.val - 1 + 1 = j.val := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj1_lt, h2, Nat.mod_eq_of_lt hj]
    have hPlFinShift :
        ∀ (k : Fin V₂.length) (z : ℝ),
          plCurve V₂ ((k.val : ℝ) + z) = plCurve V₁ (((σ k).val : ℝ) + z) := by
      intro k z
      rw [hPlShift]
      dsimp [σ]
      have hk : k.val < n := by have := k.isLt; omega
      by_cases hk1 : k.val + 1 < n
      · rw [Nat.mod_eq_of_lt hk1]
        push_cast
        ring
      · have hk_eq : k.val + 1 = n := by omega
        rw [hk_eq, Nat.mod_self]
        have h1 : (k.val : ℝ) + z + 1 = ((0 : ℕ) : ℝ) + z + (V₁.length : ℝ) := by
          rw [hlen1]
          have : (k.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hk_eq
          push_cast; linarith
        rw [h1, plCurve_add_len]
    have hTriShift : ∀ k : Fin V₂.length, cornerTri V₂ ε₀ k = cornerTri V₁ ε₀ (σ k) := by
      intro k
      unfold cornerTri
      have h1 := hPlFinShift k (-ε₀)
      have h2 := hPlFinShift k ε₀
      simp only [sub_eq_add_neg] at h1 ⊢
      rw [h1, h2]
      have hV : V₂[k.val]'k.isLt = V₁[(σ k).val]'(σ k).isLt :=
        hGetShift k.val (by have := k.isLt; omega)
      rw [hV]
    have hSegShift : ∀ k : Fin V₂.length, truncSeg V₂ ε₀ k = truncSeg V₁ ε₀ (σ k) := by
      intro k
      unfold truncSeg
      have h1 := hPlFinShift k ε₀
      have h2 := hPlFinShift k (1 - ε₀)
      have ha : (k.val : ℝ) + 1 - ε₀ = (k.val : ℝ) + (1 - ε₀) := by ring
      have hb : ((σ k).val : ℝ) + 1 - ε₀ = ((σ k).val : ℝ) + (1 - ε₀) := by ring
      rw [ha, hb, h1, h2]
    have hUnionEq :
        (⋃ k : Fin V₂.length, cornerTri V₂ ε₀ k) =
          ⋃ j : Fin V₁.length, cornerTri V₁ ε₀ j := by
      apply Set.Subset.antisymm
      · intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨k, hk⟩
        rw [hTriShift k] at hk
        exact Set.mem_iUnion.mpr ⟨σ k, hk⟩
      · intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
        rw [← hστ j, ← hTriShift (τ j)] at hj
        exact Set.mem_iUnion.mpr ⟨τ j, hj⟩
    have hModSuccInj :
        ∀ {a b : ℕ}, a < n → b < n → (a + 1) % n = (b + 1) % n → a = b := by
      intro a b ha hb hmod
      by_cases ha1 : a + 1 < n <;> by_cases hb1 : b + 1 < n
      · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hmod
        omega
      · have hb_eq : b + 1 = n := by omega
        rw [Nat.mod_eq_of_lt ha1, hb_eq, Nat.mod_self] at hmod
        omega
      · have ha_eq : a + 1 = n := by omega
        rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hmod
        omega
      · omega
    have hModV2 : ∀ a : ℕ, a % V₂.length = a % n := fun a => congrArg (a % ·) hlen2
    have hValidIff : ValidRoundingRadius V₁ ε₀ ↔ ValidRoundingRadius V₂ ε₀ := by
      unfold ValidRoundingRadius
      constructor
      · rintro ⟨h3, he0, he4, htri, hseg⟩
        refine ⟨by rw [hlen2]; rw [hlen1] at h3; exact h3, he0, he4, ?_, ?_⟩
        · intro i j hij
          rw [hTriShift i, hTriShift j]
          apply htri
          intro heq
          apply hij
          calc i = τ (σ i) := (hτσ i).symm
            _ = τ (σ j) := by rw [heq]
            _ = j := hτσ j
        · intro k j hjk hmod
          rw [hTriShift k, hSegShift j]
          apply hseg (σ k) (σ j)
          · intro heq
            apply hjk
            have := congrArg (fun x : Fin V₂.length => x.val)
              (show j = k by
                calc j = τ (σ j) := (hτσ j).symm
                  _ = τ (σ k) := by rw [Fin.ext heq]
                  _ = k := hτσ k)
            exact this
          · intro hmod'
            apply hmod
            change ((σ j).val + 1) % n = (σ k).val at hmod'
            rw [hModV2]
            dsimp [σ] at hmod'
            have hk_lt : k.val < n := by have := k.isLt; omega
            exact hModSuccInj (Nat.mod_lt (j.val + 1) hn_pos) hk_lt hmod'
      · rintro ⟨h3, he0, he4, htri, hseg⟩
        refine ⟨by rw [hlen1]; rw [hlen2] at h3; exact h3, he0, he4, ?_, ?_⟩
        · intro i j hij
          rw [← hστ i, ← hστ j, ← hTriShift (τ i), ← hTriShift (τ j)]
          apply htri
          intro heq
          apply hij
          calc i = σ (τ i) := (hστ i).symm
            _ = σ (τ j) := by rw [heq]
            _ = j := hστ j
        · intro k j hjk hmod
          rw [← hστ k, ← hστ j, ← hTriShift (τ k), ← hSegShift (τ j)]
          apply hseg (τ k) (τ j)
          · intro heq
            apply hjk
            have := congrArg (fun x : Fin V₁.length => x.val)
              (show j = k by
                calc j = σ (τ j) := (hστ j).symm
                  _ = σ (τ k) := by rw [Fin.ext heq]
                  _ = k := hστ k)
            exact this
          · intro hmod'
            apply hmod
            rw [hModV2] at hmod'
            change (j.val + 1) % n = k.val
            have h1 : ((τ j).val + 1) % n = (σ (τ j)).val := rfl
            rw [h1, hστ j] at hmod'
            have h2 := congrArg (fun x => (x + 1) % n) hmod'
            change (j.val + 1) % n = (σ (τ k)).val at h2
            rwa [hστ k] at h2
    have hSmoothShift :
        ∀ t : ℝ,
          smoothCornerRound V₂ ε₀ t = smoothCornerRound V₁ ε₀ (t + 2 * Real.pi / (n : ℝ)) := by
      intro t
      unfold smoothCornerRound
      simp only [hn_ne2, hn_ne1, ↓reduceDIte]
      have hn_r_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_r_pos
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt Real.two_pi_pos
      have hlen2_r : (V₂.length : ℝ) = (n : ℝ) := by exact_mod_cast hlen2
      have hlen1_r : (V₁.length : ℝ) = (n : ℝ) := by exact_mod_cast hlen1
      have hlen2_z : (V₂.length : ℤ) = (n : ℤ) := by exact_mod_cast hlen2
      have hlen1_z : (V₁.length : ℤ) = (n : ℤ) := by exact_mod_cast hlen1
      set s : ℝ := (n : ℝ) * t / (2 * Real.pi)
      have hs2 : (V₂.length : ℝ) * t / (2 * Real.pi) = s := by rw [hlen2_r]
      have hs' : (V₁.length : ℝ) * (t + 2 * Real.pi / (n : ℝ)) / (2 * Real.pi) = s + 1 := by
        rw [hlen1_r]
        dsimp [s]
        field_simp [hn_r_ne, h2pi_ne]
      set k : ℤ := Int.floor (s + 1 / 2)
      have hk' : Int.floor ((s + 1) + 1 / 2) = k + 1 := by
        have h1 : (s + 1) + 1 / 2 = (s + 1 / 2) + (1 : ℤ) := by push_cast; ring
        rw [h1, Int.floor_add_intCast]
      have hu' : (s + 1) - ((k + 1 : ℤ) : ℝ) = s - (k : ℝ) := by push_cast; ring
      set idx : ℕ := (k % (n : ℤ)).toNat
      set idx' : ℕ := ((k + 1) % (n : ℤ)).toNat
      have hn_z_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
      have hn_z_ne : (n : ℤ) ≠ 0 := ne_of_gt hn_z_pos
      have hidx_z : (idx : ℤ) = k % (n : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg k hn_z_ne)
      have hidx'_z : (idx' : ℤ) = (k + 1) % (n : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg (k + 1) hn_z_ne)
      have hidx_eq : idx' = (idx + 1) % n := by
        have hz : (idx' : ℤ) = (((idx + 1) % n : ℕ) : ℤ) := by
          calc (idx' : ℤ) = (k + 1) % (n : ℤ) := hidx'_z
            _ = (k % (n : ℤ) + 1) % (n : ℤ) := (Int.emod_add_emod k (n : ℤ) 1).symm
            _ = ((idx : ℤ) + 1) % (n : ℤ) := by rw [hidx_z]
            _ = (((idx + 1 : ℕ) : ℤ) % (n : ℤ)) := by rw [Nat.cast_add idx 1, Nat.cast_one]
            _ = (((idx + 1) % n : ℕ) : ℤ) := (Int.natCast_mod (idx + 1) n).symm
        exact_mod_cast hz
      simp only [hs2, hs', hk', hu', hlen2_z, hlen1_z]
      have hCurr :
          V₂[idx % V₂.length]'(Nat.mod_lt _ hn_pos2) =
            V₁[idx' % V₁.length]'(Nat.mod_lt _ hn_pos1) := by
        have hL : V₂[idx % V₂.length]'(Nat.mod_lt _ hn_pos2) =
            V₂[idx % n]'(by rw [hlen2]; exact Nat.mod_lt _ hn_pos) :=
          getElem_congr_idx (by rw [hlen2]) _ _
        have hR : V₁[idx' % V₁.length]'(Nat.mod_lt _ hn_pos1) =
            V₁[(idx + 1) % n]'(by rw [hlen1]; exact Nat.mod_lt _ hn_pos) := by
          have hm : idx' % V₁.length = (idx + 1) % n := by
            rw [hlen1, hidx_eq, Nat.mod_eq_of_lt (Nat.mod_lt _ hn_pos)]
          exact getElem_congr_idx hm _ _
        rw [hL, hR]
        exact hModShift idx
      have hNext :
          V₂[(idx + 1) % V₂.length]'(Nat.mod_lt _ hn_pos2) =
            V₁[(idx' + 1) % V₁.length]'(Nat.mod_lt _ hn_pos1) := by
        have hL : V₂[(idx + 1) % V₂.length]'(Nat.mod_lt _ hn_pos2) =
            V₂[(idx + 1) % n]'(by rw [hlen2]; exact Nat.mod_lt _ hn_pos) :=
          getElem_congr_idx (by rw [hlen2]) _ _
        have hR : V₁[(idx' + 1) % V₁.length]'(Nat.mod_lt _ hn_pos1) =
            V₁[(idx + 1 + 1) % n]'(by rw [hlen1]; exact Nat.mod_lt _ hn_pos) := by
          have hm : (idx' + 1) % V₁.length = (idx + 1 + 1) % n := by
            rw [hlen1, hidx_eq, Nat.mod_add_mod]
          exact getElem_congr_idx hm _ _
        rw [hL, hR]
        exact hModShift (idx + 1)
      have hPrev :
          V₂[(idx + V₂.length - 1) % V₂.length]'(Nat.mod_lt _ hn_pos2) =
            V₁[(idx' + V₁.length - 1) % V₁.length]'(Nat.mod_lt _ hn_pos1) := by
        have hL : V₂[(idx + V₂.length - 1) % V₂.length]'(Nat.mod_lt _ hn_pos2) =
            V₂[(idx + n - 1) % n]'(by rw [hlen2]; exact Nat.mod_lt _ hn_pos) :=
          getElem_congr_idx (by rw [hlen2]) _ _
        have hR : V₁[(idx' + V₁.length - 1) % V₁.length]'(Nat.mod_lt _ hn_pos1) =
            V₁[(idx + n - 1 + 1) % n]'(by rw [hlen1]; exact Nat.mod_lt _ hn_pos) := by
          have hm : (idx' + V₁.length - 1) % V₁.length = (idx + n - 1 + 1) % n := by
            rw [hlen1]
            have h1 : idx + n - 1 + 1 = idx + n := by omega
            have h2 : idx' + n - 1 = idx' + (n - 1) := Nat.add_sub_assoc hn_pos idx'
            have h3 : idx + 1 + (n - 1) = idx + n := by omega
            rw [h1, h2, hidx_eq, Nat.mod_add_mod, h3]
          exact getElem_congr_idx hm _ _
        rw [hL, hR]
        exact hModShift (idx + n - 1)
      rw [hCurr, hNext, hPrev]
    have hRangeEq :
        Set.range (smoothCornerRound V₂ ε₀) = Set.range (smoothCornerRound V₁ ε₀) := by
      have hfn :
          smoothCornerRound V₂ ε₀ =
            (smoothCornerRound V₁ ε₀) ∘ (fun t : ℝ => t + 2 * Real.pi / (n : ℝ)) :=
        funext hSmoothShift
      rw [hfn, Function.Surjective.range_comp (add_right_surjective _)]
    exact ⟨hSimpIff, hImgEq, hValidIff, hRangeEq, hUnionEq⟩

  
  have hRot :
      ∀ (pref suff : List R3) (ε₀ : ℝ),
        (IsSimplePoly (pref ++ suff) ↔ IsSimplePoly (suff ++ pref)) ∧
        plPolyImage (pref ++ suff) = plPolyImage (suff ++ pref) ∧
        (ValidRoundingRadius (pref ++ suff) ε₀ ↔ ValidRoundingRadius (suff ++ pref) ε₀) ∧
        Set.range (smoothCornerRound (suff ++ pref) ε₀) =
          Set.range (smoothCornerRound (pref ++ suff) ε₀) ∧
        ((⋃ k : Fin (suff ++ pref).length, cornerTri (suff ++ pref) ε₀ k) =
          ⋃ j : Fin (pref ++ suff).length, cornerTri (pref ++ suff) ε₀ j) ∧
        (∀ avoid : Set R3,
          IsSimplePoly (pref ++ suff) →
          Disjoint (plPolyImage (pref ++ suff)) avoid →
          Relation.ReflTransGen (AvoidPLStep avoid) (pref ++ suff) (suff ++ pref)) := by
    intro pref
    induction pref with
    | nil =>
        intro suff ε₀
        rw [List.nil_append, List.append_nil]
        exact ⟨Iff.rfl, rfl, Iff.rfl, rfl, rfl, fun _ _ _ => Relation.ReflTransGen.refl⟩
    | cons v vs ih =>
        intro suff ε₀
        have hCons : (v :: vs) ++ suff = v :: (vs ++ suff) := rfl
        have hMid : (vs ++ suff) ++ [v] = vs ++ (suff ++ [v]) := List.append_assoc vs suff [v]
        have hEnd : (suff ++ [v]) ++ vs = suff ++ (v :: vs) := by simp [List.append_assoc]
        obtain ⟨hS1, hI1, hV1, hR1, hU1⟩ := hStepShift v (vs ++ suff) ε₀
        obtain ⟨hS2, hI2, hV2, hR2, hU2, hCh2⟩ := ih (suff ++ [v]) ε₀
        rw [hCons]
        have hSimpAll : IsSimplePoly (v :: (vs ++ suff)) ↔ IsSimplePoly (suff ++ (v :: vs)) := by
          rw [hS1, hMid, hS2, hEnd]
        have hImgAll : plPolyImage (v :: (vs ++ suff)) = plPolyImage (suff ++ (v :: vs)) := by
          rw [hI1, hMid, hI2, hEnd]
        have hValAll :
            ValidRoundingRadius (v :: (vs ++ suff)) ε₀ ↔
              ValidRoundingRadius (suff ++ (v :: vs)) ε₀ := by
          rw [hV1, hMid, hV2, hEnd]
        have hRngAll :
            Set.range (smoothCornerRound (suff ++ (v :: vs)) ε₀) =
              Set.range (smoothCornerRound (v :: (vs ++ suff)) ε₀) := by
          rw [← hEnd, hR2, ← hMid, hR1]
        have hUniMid :
            (⋃ k : Fin (vs ++ (suff ++ [v])).length, cornerTri (vs ++ (suff ++ [v])) ε₀ k) =
              ⋃ k : Fin ((vs ++ suff) ++ [v]).length, cornerTri ((vs ++ suff) ++ [v]) ε₀ k := by
          rw [hMid]
        have hUniEnd :
            (⋃ k : Fin (suff ++ (v :: vs)).length, cornerTri (suff ++ (v :: vs)) ε₀ k) =
              ⋃ k : Fin ((suff ++ [v]) ++ vs).length, cornerTri ((suff ++ [v]) ++ vs) ε₀ k := by
          rw [hEnd]
        have hUniAll :
            (⋃ k : Fin (suff ++ (v :: vs)).length, cornerTri (suff ++ (v :: vs)) ε₀ k) =
              ⋃ j : Fin (v :: (vs ++ suff)).length, cornerTri (v :: (vs ++ suff)) ε₀ j := by
          rw [hUniEnd, hU2, hUniMid, hU1]
        refine ⟨hSimpAll, hImgAll, hValAll, hRngAll, hUniAll, ?_⟩
        intro avoid hSimp0 hDisj0
        have hSimp_mid : IsSimplePoly ((vs ++ suff) ++ [v]) := hS1.mp hSimp0
        have hDisj_mid : Disjoint (plPolyImage ((vs ++ suff) ++ [v])) avoid := by
          rwa [← hI1]
        have hStep1 : AvoidPLStep avoid (v :: (vs ++ suff)) ((vs ++ suff) ++ [v]) :=
          ⟨hSimp0, hSimp_mid, hDisj0, hDisj_mid, Or.inl ⟨v, vs ++ suff, rfl, rfl⟩⟩
        rw [hMid] at hStep1 hSimp_mid hDisj_mid
        have hRest := hCh2 avoid hSimp_mid hDisj_mid
        rw [hEnd] at hRest
        exact Relation.ReflTransGen.head hStep1 hRest

  
  have hHeadSubdiv :
      ∀ (A C : R3) (R : List R3) (ε₀ α : ℝ),
        let U₀ := A :: C :: R
        let P_α := (1 - α) • A + α • C
        let U₀' := A :: P_α :: C :: R
        IsSimplePoly U₀ →
        ValidRoundingRadius U₀ ε₀ →
        0 < ε₀ →
        ε₀ ≤ 1 / 16 →
        α ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) →
        IsSimplePoly U₀' ∧
        plPolyImage U₀' = plPolyImage U₀ ∧
        ValidRoundingRadius U₀' ε₀ ∧
        (∀ k : Fin U₀'.length,
          cornerTri U₀' ε₀ k ⊆ plPolyImage U₀ ∪ ⋃ j : Fin U₀.length, cornerTri U₀ ε₀ j) := by
    intro A C R ε₀ α U₀ P_α U₀' hSimp hValid hEps0 hEps16 hα
    obtain ⟨hα_lo, hα_hi⟩ := hα
    have hα0 : 0 < α := by linarith
    have hα1 : α < 1 := by linarith
    have h1α0 : 0 < 1 - α := by linarith
    let n : ℕ := U₀.length
    have hn_ge3 : 3 ≤ n := hSimp.1
    have hn_ne : U₀.length ≠ 0 := by omega
    have hn'_eq : U₀'.length = n + 1 := rfl
    have hn'_ne : U₀'.length ≠ 0 := by rw [hn'_eq]; omega
    let τ_α : ℝ → ℝ :=
      fun t => if t < 1 then α * t else if t < 2 then α + (1 - α) * (t - 1) else t - 1
    let τ_inv : ℝ → ℝ :=
      fun y => if y < α then y / α else if y < 1 then 1 + (y - α) / (1 - α) else y + 1

    
    have hPlTau :
        ∀ t ∈ Set.Ico (0 : ℝ) (U₀'.length : ℝ), plCurve U₀' t = plCurve U₀ (τ_α t) := by
      intro t ⟨ht0, htn'⟩
      have htn_r : t < (n : ℝ) + 1 := by
        rw [hn'_eq] at htn'
        push_cast at htn'
        exact htn'
      dsimp [τ_α]
      split_ifs with ht1 ht2
      · have hαt0 : 0 ≤ α * t := mul_nonneg (le_of_lt hα0) ht0
        have hαt1 : α * t < 1 := by nlinarith
        have hLHS : plCurve U₀' t = (1 - t) • A + t • P_α := by
          have ht_eq : t = ((0 : ℕ) : ℝ) + t := by simp
          conv_lhs => rw [ht_eq]
          rw [plCurve_seg U₀' hn'_ne 0 (by rw [hn'_eq]; omega) t ht0 ht1]
          have hmod1' : (0 + 1) % U₀'.length = 1 := Nat.mod_eq_of_lt (by rw [hn'_eq]; omega)
          rw [getElem_congr_idx hmod1' _ (by rw [hn'_eq]; omega)]
          rfl
        have hRHS : plCurve U₀ (α * t) = (1 - α * t) • A + (α * t) • C := by
          have hαt_eq : α * t = ((0 : ℕ) : ℝ) + α * t := by simp
          conv_lhs => rw [hαt_eq]
          rw [plCurve_seg U₀ hn_ne 0 (by omega) (α * t) hαt0 hαt1]
          have hmod1 : (0 + 1) % U₀.length = 1 := Nat.mod_eq_of_lt (by omega)
          rw [getElem_congr_idx hmod1 _ (by omega)]
          rfl
        rw [hLHS, hRHS]
        dsimp [P_α]
        module
      · let β : ℝ := t - 1
        have hβ0 : 0 ≤ β := by dsimp [β]; linarith
        have hβ1 : β < 1 := by dsimp [β]; linarith
        let γ : ℝ := α + (1 - α) * β
        have hγ0 : 0 ≤ γ := by dsimp [γ]; nlinarith
        have hγ1 : γ < 1 := by dsimp [γ]; nlinarith
        have hLHS : plCurve U₀' t = (1 - β) • P_α + β • C := by
          have ht_eq : t = ((1 : ℕ) : ℝ) + β := by dsimp [β]; push_cast; ring
          conv_lhs => rw [ht_eq]
          rw [plCurve_seg U₀' hn'_ne 1 (by rw [hn'_eq]; omega) β hβ0 hβ1]
          have hmod2' : (1 + 1) % U₀'.length = 2 := Nat.mod_eq_of_lt (by rw [hn'_eq]; omega)
          rw [getElem_congr_idx hmod2' _ (by rw [hn'_eq]; omega)]
          rfl
        have hRHS : plCurve U₀ (α + (1 - α) * (t - 1)) = (1 - γ) • A + γ • C := by
          have hγ_eq : α + (1 - α) * (t - 1) = ((0 : ℕ) : ℝ) + γ := by dsimp [γ, β]; simp
          conv_lhs => rw [hγ_eq]
          rw [plCurve_seg U₀ hn_ne 0 (by omega) γ hγ0 hγ1]
          have hmod1 : (0 + 1) % U₀.length = 1 := Nat.mod_eq_of_lt (by omega)
          rw [getElem_congr_idx hmod1 _ (by omega)]
          rfl
        rw [hLHS, hRHS]
        dsimp [P_α, γ]
        module
      · let y : ℝ := t - 1
        have hy1 : 1 ≤ y := by dsimp [y]; linarith
        have hyn : y < (n : ℝ) := by dsimp [y]; linarith
        have hfly1 : (1 : ℤ) ≤ Int.floor y := Int.le_floor.mpr (by exact_mod_cast hy1)
        have hflyn : Int.floor y < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hyn)
        let k : ℕ := (Int.floor y).toNat
        have hk1 : 1 ≤ k := by dsimp [k]; omega
        have hk_lt : k < n := by dsimp [k]; omega
        have hk_r : (k : ℝ) = (Int.floor y : ℝ) := by
          dsimp [k]; exact_mod_cast Int.toNat_of_nonneg (by omega)
        let β : ℝ := y - (k : ℝ)
        have hβ0 : 0 ≤ β := by have := Int.floor_le y; dsimp [β]; linarith
        have hβ1 : β < 1 := by have := Int.lt_floor_add_one y; dsimp [β]; linarith
        have hLHS :
            plCurve U₀' t =
              (1 - β) • (U₀'[k + 1]'(by rw [hn'_eq]; omega)) +
                β • (U₀'[(k + 1 + 1) % U₀'.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn'_ne))) := by
          have ht_eq : t = ((k + 1 : ℕ) : ℝ) + β := by dsimp [β, y]; push_cast; ring
          conv_lhs => rw [ht_eq]
          exact plCurve_seg U₀' hn'_ne (k + 1) (by rw [hn'_eq]; omega) β hβ0 hβ1
        have hRHS :
            plCurve U₀ (t - 1) =
              (1 - β) • (U₀[k]'hk_lt) +
                β • (U₀[(k + 1) % U₀.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne))) := by
          have hy_eq : t - 1 = (k : ℝ) + β := by dsimp [β, y]; ring
          conv_lhs => rw [hy_eq]
          exact plCurve_seg U₀ hn_ne k hk_lt β hβ0 hβ1
        rw [hLHS, hRHS]
        have hTailGet :
            ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjn : j < n),
              U₀'[j + 1]'(by rw [hn'_eq]; omega) = U₀[j]'hjn := by
          intro j hj1 hjn
          rcases Nat.exists_eq_add_of_le' hj1 with ⟨r, rfl⟩
          rfl
        rw [hTailGet k hk1 hk_lt]
        by_cases hk_next : k + 1 < n
        · have hm' : (k + 1 + 1) % U₀'.length = k + 2 :=
            Nat.mod_eq_of_lt (by rw [hn'_eq]; omega)
          have hm : (k + 1) % U₀.length = k + 1 := Nat.mod_eq_of_lt hk_next
          rw [getElem_congr_idx hm' _ (by rw [hn'_eq]; omega),
            getElem_congr_idx hm _ hk_next,
            hTailGet (k + 1) (by omega) hk_next]
        · have hk_eq : k + 1 = n := by omega
          have hm' : (k + 1 + 1) % U₀'.length = 0 := by
            rw [hn'_eq, show k + 1 + 1 = n + 1 by omega, Nat.mod_self]
          have hm : (k + 1) % U₀.length = 0 := by
            change (k + 1) % n = 0
            rw [hk_eq, Nat.mod_self]
          rw [getElem_congr_idx hm' _ (by rw [hn'_eq]; omega),
            getElem_congr_idx hm _ (by omega)]
          rfl

    
    have hTau_mem :
        ∀ t ∈ Set.Ico (0 : ℝ) (U₀'.length : ℝ), τ_α t ∈ Set.Ico (0 : ℝ) (U₀.length : ℝ) := by
      intro t ⟨ht0, htn'⟩
      have htn : t < (n : ℝ) + 1 := by rw [hn'_eq] at htn'; push_cast at htn'; exact htn'
      have hn_r : (3 : ℝ) ≤ (U₀.length : ℝ) := by exact_mod_cast hn_ge3
      dsimp [τ_α]
      split_ifs with h1 h2
      · exact ⟨mul_nonneg (le_of_lt hα0) ht0, by nlinarith⟩
      · exact ⟨by nlinarith, by nlinarith⟩
      · exact ⟨by linarith, by change t - 1 < (n : ℝ); linarith⟩
    have hInv_mem :
        ∀ y ∈ Set.Ico (0 : ℝ) (U₀.length : ℝ), τ_inv y ∈ Set.Ico (0 : ℝ) (U₀'.length : ℝ) := by
      intro y ⟨hy0, hyn⟩
      have hyn' : (U₀'.length : ℝ) = (U₀.length : ℝ) + 1 := by rw [hn'_eq]; push_cast; rfl
      have hn_r : (3 : ℝ) ≤ (U₀.length : ℝ) := by exact_mod_cast hn_ge3
      rw [hyn']
      dsimp [τ_inv]
      split_ifs with h1 h2
      · exact ⟨div_nonneg hy0 (le_of_lt hα0),
          lt_trans ((div_lt_one hα0).mpr h1) (by linarith)⟩
      · have hdiv0 : 0 ≤ (y - α) / (1 - α) := div_nonneg (by linarith) (le_of_lt h1α0)
        have hdiv1 : (y - α) / (1 - α) < 1 := (div_lt_one h1α0).mpr (by linarith)
        exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hInvTau : ∀ t ∈ Set.Ico (0 : ℝ) (U₀'.length : ℝ), τ_inv (τ_α t) = t := by
      intro t ⟨ht0, _⟩
      have hα_ne : α ≠ 0 := ne_of_gt hα0
      have h1α_ne : 1 - α ≠ 0 := ne_of_gt h1α0
      dsimp [τ_α, τ_inv]
      split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
      · exact mul_div_cancel_left₀ t hα_ne
      · nlinarith
      · nlinarith
      · nlinarith
      · field_simp [h1α_ne]; ring
      · nlinarith
      · linarith
      · linarith
      · ring
    have hTauInv : ∀ y ∈ Set.Ico (0 : ℝ) (U₀.length : ℝ), τ_α (τ_inv y) = y := by
      intro y ⟨hy0, _⟩
      have hα_ne : α ≠ 0 := ne_of_gt hα0
      have h1α_ne : 1 - α ≠ 0 := ne_of_gt h1α0
      dsimp [τ_α, τ_inv]
      split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
      · exact mul_div_cancel₀ y hα_ne
      · have : y / α < 1 := (div_lt_one hα0).mpr h1
        linarith
      · have : y / α < 1 := (div_lt_one hα0).mpr h1
        linarith
      · have : 0 ≤ (y - α) / (1 - α) := div_nonneg (by linarith) (le_of_lt h1α0)
        linarith
      · field_simp [h1α_ne]; ring
      · have : (y - α) / (1 - α) < 1 := (div_lt_one h1α0).mpr (by linarith)
        linarith
      · linarith
      · linarith
      · ring
    have hSimp' : IsSimplePoly U₀' := by
      refine ⟨by rw [hn'_eq]; omega, fun s hs t ht heq => ?_⟩
      rw [hPlTau s hs, hPlTau t ht] at heq
      have h_eq := hSimp.2 (τ_α s) (hTau_mem s hs) (τ_α t) (hTau_mem t ht) heq
      calc s = τ_inv (τ_α s) := (hInvTau s hs).symm
        _ = τ_inv (τ_α t) := by rw [h_eq]
        _ = t := hInvTau t ht
    have hImg' : plPolyImage U₀' = plPolyImage U₀ := by
      unfold plPolyImage
      apply Set.Subset.antisymm
      · rintro x ⟨t, ht, rfl⟩
        exact ⟨τ_α t, hTau_mem t ht, (hPlTau t ht).symm⟩
      · rintro x ⟨y, hy, rfl⟩
        refine ⟨τ_inv y, hInv_mem y hy, ?_⟩
        rw [hPlTau (τ_inv y) (hInv_mem y hy), hTauInv y hy]

    
    let k0_U0 : Fin U₀.length := ⟨0, by omega⟩
    let k1_U0 : Fin U₀.length := ⟨1, by omega⟩
    let D_pt : R3 := U₀[2]'(by omega)
    let V_last : R3 := U₀[n - 1]'(by omega)
    have hPlU0_seg0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, plCurve U₀ t = (1 - t) • A + t • C := by
      intro t ⟨ht0, ht1⟩
      have h1 : t = ((0 : ℕ) : ℝ) + t := by simp
      conv_lhs => rw [h1]
      rw [plCurve_edge_icc U₀ hn_ne 0 (by omega) t ht0 ht1]
      have hm : (0 + 1) % U₀.length = 1 := Nat.mod_eq_of_lt (by omega)
      rw [getElem_congr_idx hm _ (by omega)]
      rfl
    have hPlU0_0 : plCurve U₀ 0 = A := by
      simpa using hPlU0_seg0 0 ⟨le_rfl, zero_le_one⟩
    have hPlU0_1 : plCurve U₀ 1 = C := by
      simpa using hPlU0_seg0 1 ⟨zero_le_one, le_rfl⟩
    have hPlU0_2 : plCurve U₀ 2 = D_pt := by
      have h1 : (2 : ℝ) = ((2 : ℕ) : ℝ) + 0 := by norm_num
      rw [h1, plCurve_seg U₀ hn_ne 2 (by omega) 0 le_rfl zero_lt_one]
      simp [D_pt]
    have hPlU0_last : plCurve U₀ ((n - 1 : ℕ) : ℝ) = V_last := by
      have h1 : ((n - 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) + 0 := by ring
      rw [h1, plCurve_seg U₀ hn_ne (n - 1) (by omega) 0 le_rfl zero_lt_one]
      simp [V_last]
    have hPlU0_neg_eps : plCurve U₀ (-ε₀) = ε₀ • V_last + (1 - ε₀) • A := by
      have h1 : -ε₀ = ((n - 1 : ℕ) : ℝ) + (1 - ε₀) - (U₀.length : ℝ) := by
        change -ε₀ = ((n - 1 : ℕ) : ℝ) + (1 - ε₀) - (n : ℝ)
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          have hle : 1 ≤ n := by omega
          simpa using (Nat.cast_sub (R := ℝ) hle)
        linarith
      rw [h1, plCurve_sub_len,
        plCurve_seg U₀ hn_ne (n - 1) (by omega) (1 - ε₀) (by linarith) (by linarith)]
      have hm : (n - 1 + 1) % U₀.length = 0 := by
        change (n - 1 + 1) % n = 0
        rw [show n - 1 + 1 = n by omega, Nat.mod_self]
      rw [getElem_congr_idx hm _ (by omega)]
      change (1 - (1 - ε₀)) • V_last + (1 - ε₀) • A = ε₀ • V_last + (1 - ε₀) • A
      module
    have hPlU0_eps : plCurve U₀ ε₀ = (1 - ε₀) • A + ε₀ • C :=
      hPlU0_seg0 ε₀ ⟨le_of_lt hEps0, by linarith⟩
    have hPlU0_1_sub_eps : plCurve U₀ (1 - ε₀) = ε₀ • A + (1 - ε₀) • C := by
      rw [hPlU0_seg0 (1 - ε₀) ⟨by linarith, by linarith⟩]
      module
    have hPlU0_1_add_eps : plCurve U₀ (1 + ε₀) = (1 - ε₀) • C + ε₀ • D_pt := by
      have h1 : 1 + ε₀ = ((1 : ℕ) : ℝ) + ε₀ := by norm_num
      rw [h1, plCurve_seg U₀ hn_ne 1 (by omega) ε₀ (le_of_lt hEps0) (by linarith)]
      have hm : (1 + 1) % U₀.length = 2 := Nat.mod_eq_of_lt (by omega)
      rw [getElem_congr_idx hm _ (by omega)]
      rfl

    have hExcl0 : ∀ t ∈ Set.Ioc ε₀ 1, plCurve U₀ t ∉ cornerTri U₀ ε₀ k0_U0 := by
      intro t ⟨ht_gt, ht_le⟩ hmem
      unfold cornerTri at hmem
      change plCurve U₀ t ∈
        convexHull ℝ ({plCurve U₀ ((0 : ℕ) - ε₀), A, plCurve U₀ ((0 : ℕ) + ε₀)} : Set R3) at hmem
      simp only [Nat.cast_zero, zero_sub, zero_add, hPlU0_neg_eps, hPlU0_eps] at hmem
      obtain ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hw_sum, hx_eq⟩ :=
        mem_convexHull_three _ _ _ _ hmem
      rw [hPlU0_seg0 t ⟨by linarith, ht_le⟩] at hx_eq
      have hw₂_eq : w₂ = 1 - w₁ - w₃ := by linarith
      rw [hw₂_eq] at hx_eq
      let a : ℝ := t - w₃ * ε₀
      let b : ℝ := w₁ * ε₀
      have ha_pos : 0 < a := by dsimp [a]; nlinarith
      have h_vec : a • (C - A) = b • (V_last - A) := by
        have h0 : a • (C - A) - b • (V_last - A) =
            ((1 - t) • A + t • C) -
              (w₁ • (ε₀ • V_last + (1 - ε₀) • A) + (1 - w₁ - w₃) • A +
                w₃ • ((1 - ε₀) • A + ε₀ • C)) := by
          dsimp [a, b]
          module
        rw [hx_eq, sub_self] at h0
        exact sub_eq_zero.mp h0
      have hn_r : (3 : ℝ) ≤ (U₀.length : ℝ) := by exact_mod_cast hn_ge3
      rcases eq_or_lt_of_le hw₁ with rfl | hw₁_pos
      · have hb0 : b = 0 := by dsimp [b]; ring
        rw [hb0, zero_smul] at h_vec
        have hCA : C = A := sub_eq_zero.mp ((smul_eq_zero.mp h_vec).resolve_left (ne_of_gt ha_pos))
        have h01 : plCurve U₀ 1 = plCurve U₀ 0 := by rw [hPlU0_1, hPlU0_0, hCA]
        have := hSimp.2 1 ⟨zero_le_one, by linarith⟩ 0 ⟨le_rfl, by linarith⟩ h01
        norm_num at this
      · have hb_pos : 0 < b := mul_pos hw₁_pos hEps0
        by_cases hab : a ≤ b
        · let lam : ℝ := a / b
          have hlam0 : 0 < lam := div_pos ha_pos hb_pos
          have hlam1 : lam ≤ 1 := (div_le_one hb_pos).mpr hab
          have hV_eq : V_last = (1 - lam) • A + lam • C := by
            have h1 : b⁻¹ • (a • (C - A)) = b⁻¹ • (b • (V_last - A)) :=
              congrArg (fun v : R3 => b⁻¹ • v) h_vec
            rw [smul_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hb_pos), one_smul] at h1
            have hlam_inv : b⁻¹ * a = lam := by dsimp [lam]; ring
            rw [hlam_inv] at h1
            calc V_last = A + (V_last - A) := by abel
              _ = A + lam • (C - A) := by rw [← h1]
              _ = (1 - lam) • A + lam • C := by module
          have hPl_lam : plCurve U₀ lam = V_last := by
            rw [hPlU0_seg0 lam ⟨le_of_lt hlam0, hlam1⟩, hV_eq]
          have hlast_ge2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
          have hlast_lt : ((n - 1 : ℕ) : ℝ) < (U₀.length : ℝ) := by
            exact_mod_cast (show n - 1 < n by omega)
          have h_eq_s := hSimp.2 lam ⟨le_of_lt hlam0, by linarith⟩
            ((n - 1 : ℕ) : ℝ) ⟨by linarith, hlast_lt⟩ (by rw [hPl_lam, hPlU0_last])
          linarith
        · have hba : b < a := lt_of_not_ge hab
          let mu : ℝ := b / a
          have hmu0 : 0 < mu := div_pos hb_pos ha_pos
          have hmu1 : mu < 1 := (div_lt_one ha_pos).mpr hba
          have hC_eq : C = mu • V_last + (1 - mu) • A := by
            have h1 : a⁻¹ • (a • (C - A)) = a⁻¹ • (b • (V_last - A)) :=
              congrArg (fun v : R3 => a⁻¹ • v) h_vec
            rw [smul_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt ha_pos), one_smul] at h1
            have hmu_inv : a⁻¹ * b = mu := by dsimp [mu]; ring
            rw [hmu_inv] at h1
            calc C = A + (C - A) := by abel
              _ = A + mu • (V_last - A) := by rw [h1]
              _ = mu • V_last + (1 - mu) • A := by module
          let s_star : ℝ := ((n - 1 : ℕ) : ℝ) + (1 - mu)
          have hPl_star : plCurve U₀ s_star = C := by
            dsimp [s_star]
            rw [plCurve_seg U₀ hn_ne (n - 1) (by omega) (1 - mu) (by linarith) (by linarith)]
            have hm : (n - 1 + 1) % U₀.length = 0 := by
              change (n - 1 + 1) % n = 0
              rw [show n - 1 + 1 = n by omega, Nat.mod_self]
            rw [getElem_congr_idx hm _ (by omega), hC_eq]
            change (1 - (1 - mu)) • V_last + (1 - mu) • A = mu • V_last + (1 - mu) • A
            module
          have hlast_ge2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
          have hlast_eq : ((n - 1 : ℕ) : ℝ) + 1 = (U₀.length : ℝ) := by
            exact_mod_cast (show n - 1 + 1 = n by omega)
          have h_eq_s := hSimp.2 1 ⟨zero_le_one, by linarith⟩
            s_star ⟨by dsimp [s_star]; linarith, by dsimp [s_star]; linarith⟩
            (by rw [hPlU0_1, hPl_star])
          dsimp [s_star] at h_eq_s
          linarith

    have hExcl1 : ∀ t ∈ Set.Ico (0 : ℝ) (1 - ε₀), plCurve U₀ t ∉ cornerTri U₀ ε₀ k1_U0 := by
      intro t ⟨ht0, ht_lt⟩ hmem
      unfold cornerTri at hmem
      change plCurve U₀ t ∈
        convexHull ℝ ({plCurve U₀ (((1 : ℕ) : ℝ) - ε₀), C,
          plCurve U₀ (((1 : ℕ) : ℝ) + ε₀)} : Set R3) at hmem
      simp only [Nat.cast_one, hPlU0_1_sub_eps, hPlU0_1_add_eps] at hmem
      obtain ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hw_sum, hx_eq⟩ :=
        mem_convexHull_three _ _ _ _ hmem
      let s : ℝ := 1 - t
      have hs_gt : ε₀ < s := by dsimp [s]; linarith
      have hs_le : s ≤ 1 := by dsimp [s]; linarith
      rw [hPlU0_seg0 t ⟨ht0, by linarith⟩] at hx_eq
      have hw₂_eq : w₂ = 1 - w₁ - w₃ := by linarith
      rw [hw₂_eq] at hx_eq
      let a : ℝ := s - w₁ * ε₀
      let b : ℝ := w₃ * ε₀
      have ha_pos : 0 < a := by dsimp [a]; nlinarith
      have h_vec : a • (A - C) = b • (D_pt - C) := by
        have h0 : a • (A - C) - b • (D_pt - C) =
            ((1 - t) • A + t • C) -
              (w₁ • (ε₀ • A + (1 - ε₀) • C) + (1 - w₁ - w₃) • C +
                w₃ • ((1 - ε₀) • C + ε₀ • D_pt)) := by
          dsimp [a, b, s]
          module
        rw [hx_eq, sub_self] at h0
        exact sub_eq_zero.mp h0
      have hn_r : (3 : ℝ) ≤ (U₀.length : ℝ) := by exact_mod_cast hn_ge3
      rcases eq_or_lt_of_le hw₃ with rfl | hw₃_pos
      · have hb0 : b = 0 := by dsimp [b]; ring
        rw [hb0, zero_smul] at h_vec
        have hAC : A = C := sub_eq_zero.mp ((smul_eq_zero.mp h_vec).resolve_left (ne_of_gt ha_pos))
        have h01 : plCurve U₀ 0 = plCurve U₀ 1 := by rw [hPlU0_0, hPlU0_1, hAC]
        have := hSimp.2 0 ⟨le_rfl, by linarith⟩ 1 ⟨zero_le_one, by linarith⟩ h01
        norm_num at this
      · have hb_pos : 0 < b := mul_pos hw₃_pos hEps0
        by_cases hab : a ≤ b
        · let lam : ℝ := a / b
          have hlam0 : 0 < lam := div_pos ha_pos hb_pos
          have hlam1 : lam ≤ 1 := (div_le_one hb_pos).mpr hab
          have hD_eq : D_pt = (1 - (1 - lam)) • A + (1 - lam) • C := by
            have h1 : b⁻¹ • (a • (A - C)) = b⁻¹ • (b • (D_pt - C)) :=
              congrArg (fun v : R3 => b⁻¹ • v) h_vec
            rw [smul_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hb_pos), one_smul] at h1
            have hlam_inv : b⁻¹ * a = lam := by dsimp [lam]; ring
            rw [hlam_inv] at h1
            calc D_pt = C + (D_pt - C) := by abel
              _ = C + lam • (A - C) := by rw [← h1]
              _ = (1 - (1 - lam)) • A + (1 - lam) • C := by module
          have hPl_1lam : plCurve U₀ (1 - lam) = D_pt := by
            rw [hPlU0_seg0 (1 - lam) ⟨by linarith, by linarith⟩, hD_eq]
          have h_eq_s := hSimp.2 (1 - lam) ⟨by linarith, by linarith⟩
            2 ⟨by norm_num, by linarith⟩ (by rw [hPl_1lam, hPlU0_2])
          linarith
        · have hba : b < a := lt_of_not_ge hab
          let mu : ℝ := b / a
          have hmu0 : 0 < mu := div_pos hb_pos ha_pos
          have hmu1 : mu < 1 := (div_lt_one ha_pos).mpr hba
          have hA_eq : A = (1 - mu) • C + mu • D_pt := by
            have h1 : a⁻¹ • (a • (A - C)) = a⁻¹ • (b • (D_pt - C)) :=
              congrArg (fun v : R3 => a⁻¹ • v) h_vec
            rw [smul_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt ha_pos), one_smul] at h1
            have hmu_inv : a⁻¹ * b = mu := by dsimp [mu]; ring
            rw [hmu_inv] at h1
            calc A = C + (A - C) := by abel
              _ = C + mu • (D_pt - C) := by rw [h1]
              _ = (1 - mu) • C + mu • D_pt := by module
          have hPl_1mu : plCurve U₀ (1 + mu) = A := by
            have h1 : 1 + mu = ((1 : ℕ) : ℝ) + mu := by norm_num
            rw [h1, plCurve_seg U₀ hn_ne 1 (by omega) mu (le_of_lt hmu0) hmu1]
            have hm : (1 + 1) % U₀.length = 2 := Nat.mod_eq_of_lt (by omega)
            rw [getElem_congr_idx hm _ (by omega), hA_eq]
            rfl
          have h_eq_s := hSimp.2 0 ⟨le_rfl, by linarith⟩
            (1 + mu) ⟨by linarith, by linarith⟩ (by rw [hPlU0_0, hPl_1mu])
          linarith

    
    let t_L : ℝ := α * (1 - ε₀)
    let t_R : ℝ := α + (1 - α) * ε₀
    have htL_gt_eps : ε₀ < t_L := by dsimp [t_L]; nlinarith
    have htL_lt_α : t_L < α := by dsimp [t_L]; nlinarith
    have hα_lt_tR : α < t_R := by dsimp [t_R]; nlinarith
    have htR_lt_1eps : t_R < 1 - ε₀ := by dsimp [t_R]; nlinarith
    have hn'_r_ge4 : (4 : ℝ) ≤ (U₀'.length : ℝ) := by
      rw [hn'_eq]; exact_mod_cast (show 4 ≤ n + 1 by omega)
    have hn_r_ge3 : (3 : ℝ) ≤ (U₀.length : ℝ) := by exact_mod_cast hn_ge3

    have hTau_eval0 : ∀ t : ℝ, t < 1 → τ_α t = α * t := by
      intro t ht; dsimp [τ_α]; split_ifs; rfl
    have hTau_eval1 : ∀ t : ℝ, ¬ (t < 1) → t < 2 → τ_α t = α + (1 - α) * (t - 1) := by
      intro t ht1 ht2; dsimp [τ_α]; split_ifs; rfl
    have hTau_eval2 : ∀ t : ℝ, ¬ (t < 1) → ¬ (t < 2) → τ_α t = t - 1 := by
      intro t ht1 ht2; dsimp [τ_α]; split_ifs; rfl

    have hPl'_eps : plCurve U₀' ε₀ = plCurve U₀ (α * ε₀) := by
      rw [hPlTau ε₀ ⟨le_of_lt hEps0, by linarith⟩, hTau_eval0 ε₀ (by linarith)]
    have hPl'_1_sub_eps : plCurve U₀' (1 - ε₀) = plCurve U₀ t_L := by
      rw [hPlTau (1 - ε₀) ⟨by linarith, by linarith⟩, hTau_eval0 (1 - ε₀) (by linarith)]
    have hPl'_1_add_eps : plCurve U₀' (1 + ε₀) = plCurve U₀ t_R := by
      rw [hPlTau (1 + ε₀) ⟨by linarith, by linarith⟩,
        hTau_eval1 (1 + ε₀) (by linarith) (by linarith)]
      dsimp [t_R]; ring_nf
    have hPl'_2_sub_eps : plCurve U₀' (2 - ε₀) = plCurve U₀ (1 - (1 - α) * ε₀) := by
      rw [hPlTau (2 - ε₀) ⟨by linarith, by linarith⟩,
        hTau_eval1 (2 - ε₀) (by linarith) (by linarith)]
      ring_nf
    have hPl'_2_add_eps : plCurve U₀' (2 + ε₀) = plCurve U₀ (1 + ε₀) := by
      rw [hPlTau (2 + ε₀) ⟨by linarith, by linarith⟩,
        hTau_eval2 (2 + ε₀) (by linarith) (by linarith)]
      ring_nf
    have hPl'_neg_eps : plCurve U₀' (-ε₀) = plCurve U₀ (-ε₀) := by
      rw [← plCurve_add_len U₀' (-ε₀),
        hPlTau (-ε₀ + (U₀'.length : ℝ)) ⟨by linarith, by linarith⟩,
        hTau_eval2 (-ε₀ + (U₀'.length : ℝ)) (by linarith) (by linarith)]
      have h1 : -ε₀ + (U₀'.length : ℝ) - 1 = -ε₀ + (U₀.length : ℝ) := by
        rw [hn'_eq]; push_cast; ring
      rw [h1, plCurve_add_len]

    have hGen0_1 : plCurve U₀ (-ε₀) ∈ cornerTri U₀ ε₀ k0_U0 := by
      unfold cornerTri
      apply subset_convexHull
      left
      change plCurve U₀ (-ε₀) = plCurve U₀ (((0 : ℕ) : ℝ) - ε₀)
      simp
    have hGen0_2 : A ∈ cornerTri U₀ ε₀ k0_U0 := by
      unfold cornerTri
      exact subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
    have hGen0_3 : plCurve U₀ ε₀ ∈ cornerTri U₀ ε₀ k0_U0 := by
      unfold cornerTri
      apply subset_convexHull
      right; right
      change plCurve U₀ ε₀ = plCurve U₀ (((0 : ℕ) : ℝ) + ε₀)
      simp

    have hGen1_1 : plCurve U₀ (1 - ε₀) ∈ cornerTri U₀ ε₀ k1_U0 := by
      unfold cornerTri
      apply subset_convexHull
      left
      change plCurve U₀ (1 - ε₀) = plCurve U₀ (((1 : ℕ) : ℝ) - ε₀)
      simp
    have hGen1_2 : C ∈ cornerTri U₀ ε₀ k1_U0 := by
      unfold cornerTri
      exact subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
    have hGen1_3 : plCurve U₀ (1 + ε₀) ∈ cornerTri U₀ ε₀ k1_U0 := by
      unfold cornerTri
      apply subset_convexHull
      right; right
      change plCurve U₀ (1 + ε₀) = plCurve U₀ (((1 : ℕ) : ℝ) + ε₀)
      simp

    have hTri0 : ∀ k : Fin U₀'.length, k.val = 0 → cornerTri U₀' ε₀ k ⊆ cornerTri U₀ ε₀ k0_U0 := by
      intro k hk0
      unfold cornerTri
      apply convexHull_min _ (convex_convexHull ℝ _)
      have hk_r : (k.val : ℝ) = 0 := by exact_mod_cast hk0
      have hk_v : U₀'[k.val]'k.isLt = A := by
        rw [getElem_congr_idx hk0 k.isLt (by rw [hn'_eq]; omega)]
        rfl
      rw [hk_r, hk_v, zero_sub, zero_add, hPl'_neg_eps, hPl'_eps]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hGen0_1
      · exact hGen0_2
      · have hcomb : plCurve U₀ (α * ε₀) = (1 - α) • A + α • plCurve U₀ ε₀ := by
          rw [hPlU0_seg0 (α * ε₀) ⟨by positivity, by nlinarith⟩, hPlU0_eps]
          module
        rw [hcomb]
        exact (convex_convexHull ℝ _) hGen0_2 hGen0_3 (le_of_lt h1α0) (le_of_lt hα0) (by ring)

    have hSubSeg0 :
        ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
          segment ℝ (plCurve U₀ a) (plCurve U₀ b) = plCurve U₀ '' Set.Icc a b := by
      intro a b ha hab hb
      simpa using plCurve_subseg_eq_image U₀ hn_ne 0 (by omega) a b ha hab hb

    have hTrunc0_eq : truncSeg U₀ ε₀ k0_U0 = plCurve U₀ '' Set.Icc ε₀ (1 - ε₀) := by
      unfold truncSeg
      change segment ℝ (plCurve U₀ (((0 : ℕ) : ℝ) + ε₀)) (plCurve U₀ (((0 : ℕ) : ℝ) + 1 - ε₀)) = _
      simp only [Nat.cast_zero, zero_add]
      exact hSubSeg0 ε₀ (1 - ε₀) (le_of_lt hEps0) (by linarith) (by linarith)

    have hTri1 : ∀ k : Fin U₀'.length, k.val = 1 → cornerTri U₀' ε₀ k ⊆ plCurve U₀ '' Set.Icc t_L t_R := by
      intro k hk1
      rw [← hSubSeg0 t_L t_R (by linarith) (by linarith) (by linarith)]
      unfold cornerTri
      apply convexHull_min _ (convex_segment _ _)
      have hk_r : (k.val : ℝ) = 1 := by exact_mod_cast hk1
      have hk_v : U₀'[k.val]'k.isLt = P_α := by
        rw [getElem_congr_idx hk1 k.isLt (by rw [hn'_eq]; omega)]
        rfl
      rw [hk_r, hk_v, hPl'_1_sub_eps, hPl'_1_add_eps,
        hSubSeg0 t_L t_R (by linarith) (by linarith) (by linarith)]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨t_L, ⟨le_rfl, by linarith⟩, rfl⟩
      · refine ⟨α, ⟨le_of_lt htL_lt_α, le_of_lt hα_lt_tR⟩, ?_⟩
        exact hPlU0_seg0 α ⟨le_of_lt hα0, le_of_lt hα1⟩
      · exact ⟨t_R, ⟨by linarith, le_rfl⟩, rfl⟩

    have hTri2 : ∀ k : Fin U₀'.length, k.val = 2 → cornerTri U₀' ε₀ k ⊆ cornerTri U₀ ε₀ k1_U0 := by
      intro k hk2
      unfold cornerTri
      apply convexHull_min _ (convex_convexHull ℝ _)
      have hk_r : (k.val : ℝ) = 2 := by exact_mod_cast hk2
      have hk_v : U₀'[k.val]'k.isLt = C := by
        rw [getElem_congr_idx hk2 k.isLt (by rw [hn'_eq]; omega)]
        rfl
      rw [hk_r, hk_v, hPl'_2_sub_eps, hPl'_2_add_eps]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · have hcomb : plCurve U₀ (1 - (1 - α) * ε₀) =
            (1 - α) • plCurve U₀ (1 - ε₀) + α • C := by
          rw [hPlU0_seg0 (1 - (1 - α) * ε₀) ⟨by nlinarith, by nlinarith⟩, hPlU0_1_sub_eps]
          module
        rw [hcomb]
        exact (convex_convexHull ℝ _) hGen1_1 hGen1_2 (le_of_lt h1α0) (le_of_lt hα0) (by ring)
      · exact hGen1_2
      · exact hGen1_3

    have hTriGe3 :
        ∀ (k : Fin U₀'.length) (hk : 3 ≤ k.val),
          cornerTri U₀' ε₀ k = cornerTri U₀ ε₀ ⟨k.val - 1, by omega⟩ := by
      intro k hk
      have hk_lt_n1 : k.val < n + 1 := k.isLt
      have hk_r_ge3 : (3 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hk
      have hk_r_le_n : (k.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k.val ≤ n by omega)
      have hn'_r : (U₀'.length : ℝ) = (n : ℝ) + 1 := by rw [hn'_eq]; push_cast; ring
      have hk_sub1 : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
        simpa using (Nat.cast_sub (R := ℝ) (show 1 ≤ k.val by omega))
      have hL : plCurve U₀' ((k.val : ℝ) - ε₀) = plCurve U₀ (((k.val - 1 : ℕ) : ℝ) - ε₀) := by
        rw [hPlTau ((k.val : ℝ) - ε₀) ⟨by linarith, by linarith⟩,
          hTau_eval2 ((k.val : ℝ) - ε₀) (by linarith) (by linarith), hk_sub1]
        ring_nf
      have hR : plCurve U₀' ((k.val : ℝ) + ε₀) = plCurve U₀ (((k.val - 1 : ℕ) : ℝ) + ε₀) := by
        rw [hPlTau ((k.val : ℝ) + ε₀) ⟨by linarith, by linarith⟩,
          hTau_eval2 ((k.val : ℝ) + ε₀) (by linarith) (by linarith), hk_sub1]
        ring_nf
      have hV : U₀'[k.val]'k.isLt = U₀[k.val - 1]'(by omega) := by
        rcases Nat.exists_eq_add_of_le' hk with ⟨r, hr⟩
        have hr1 : k.val - 1 = r + 2 := by omega
        rw [getElem_congr_idx hr k.isLt (by omega),
          getElem_congr_idx hr1 (by omega) (by omega)]
        rfl
      unfold cornerTri
      dsimp only []
      rw [hL, hV, hR]

    have hEnv' :
        ∀ k : Fin U₀'.length,
          cornerTri U₀' ε₀ k ⊆ plPolyImage U₀ ∪ ⋃ j : Fin U₀.length, cornerTri U₀ ε₀ j := by
      intro k
      by_cases hk0 : k.val = 0
      · exact Set.Subset.trans (hTri0 k hk0)
          (Set.Subset.trans (Set.subset_iUnion (fun j => cornerTri U₀ ε₀ j) k0_U0)
            Set.subset_union_right)
      · by_cases hk1 : k.val = 1
        · apply Set.Subset.trans (hTri1 k hk1)
          apply Set.Subset.trans _ Set.subset_union_left
          rintro x ⟨t, ⟨ht1, ht2⟩, rfl⟩
          exact ⟨t, ⟨by linarith, by linarith⟩, rfl⟩
        · by_cases hk2 : k.val = 2
          · exact Set.Subset.trans (hTri2 k hk2)
              (Set.Subset.trans (Set.subset_iUnion (fun j => cornerTri U₀ ε₀ j) k1_U0)
                Set.subset_union_right)
          · have hk3 : 3 ≤ k.val := by omega
            rw [hTriGe3 k hk3]
            exact Set.Subset.trans
              (Set.subset_iUnion (fun j => cornerTri U₀ ε₀ j) ⟨k.val - 1, by omega⟩)
              Set.subset_union_right

    have hSeg0_img :
        ∀ j : Fin U₀'.length, j.val = 0 → truncSeg U₀' ε₀ j = plCurve U₀ '' Set.Icc (α * ε₀) t_L := by
      intro j hj0
      unfold truncSeg
      have hj_r : (j.val : ℝ) = 0 := by exact_mod_cast hj0
      simp only [hj_r, zero_add]
      rw [hPl'_eps, hPl'_1_sub_eps]
      exact hSubSeg0 (α * ε₀) t_L (by positivity) (by dsimp [t_L]; nlinarith) (by linarith)

    have hSeg0_union :
        ∀ j : Fin U₀'.length, j.val = 0 →
          truncSeg U₀' ε₀ j ⊆ cornerTri U₀ ε₀ k0_U0 ∪ truncSeg U₀ ε₀ k0_U0 := by
      intro j hj0
      rw [hSeg0_img j hj0]
      rintro x ⟨u, ⟨hu_lo, hu_hi⟩, rfl⟩
      by_cases hu_eps : u ≤ ε₀
      · left
        set θ : ℝ := u / ε₀ with hθ_def
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hEps0)
        have hθ1 : θ ≤ 1 := (div_le_one hEps0).mpr hu_eps
        have hθe : θ * ε₀ = u := div_mul_cancel₀ u (ne_of_gt hEps0)
        have hcomb : plCurve U₀ u = (1 - θ) • A + θ • plCurve U₀ ε₀ := by
          rw [hPlU0_seg0 u ⟨by linarith, by linarith⟩, hPlU0_eps, ← hθe]
          module
        rw [hcomb]
        exact (convex_convexHull ℝ _) hGen0_2 hGen0_3 (by linarith) hθ0 (by ring)
      · right
        rw [hTrunc0_eq]
        exact ⟨u, ⟨by linarith, by linarith⟩, rfl⟩

    have hSeg1_img :
        ∀ j : Fin U₀'.length, j.val = 1 →
          truncSeg U₀' ε₀ j = plCurve U₀ '' Set.Icc t_R (1 - (1 - α) * ε₀) := by
      intro j hj1
      unfold truncSeg
      have hj_r : (j.val : ℝ) = 1 := by exact_mod_cast hj1
      have h2e : (1 : ℝ) + 1 - ε₀ = 2 - ε₀ := by ring
      rw [hj_r, h2e, hPl'_1_add_eps, hPl'_2_sub_eps]
      exact hSubSeg0 t_R (1 - (1 - α) * ε₀) (by linarith) (by dsimp [t_R]; nlinarith) (by nlinarith)

    have hSeg1_union :
        ∀ j : Fin U₀'.length, j.val = 1 →
          truncSeg U₀' ε₀ j ⊆ truncSeg U₀ ε₀ k0_U0 ∪ cornerTri U₀ ε₀ k1_U0 := by
      intro j hj1
      rw [hSeg1_img j hj1]
      rintro x ⟨u, ⟨hu_lo, hu_hi⟩, rfl⟩
      by_cases hu_1eps : u ≤ 1 - ε₀
      · left
        rw [hTrunc0_eq]
        exact ⟨u, ⟨by linarith, hu_1eps⟩, rfl⟩
      · right
        set θ : ℝ := (1 - u) / ε₀ with hθ_def
        have hθ0 : 0 ≤ θ := div_nonneg (by nlinarith) (le_of_lt hEps0)
        have hθ1 : θ ≤ 1 := (div_le_one hEps0).mpr (by linarith)
        have hθe : θ * ε₀ = 1 - u := div_mul_cancel₀ (1 - u) (ne_of_gt hEps0)
        have hu_eq : u = 1 - θ * ε₀ := by linarith
        have hcomb : plCurve U₀ u = θ • plCurve U₀ (1 - ε₀) + (1 - θ) • C := by
          rw [hPlU0_seg0 u ⟨by linarith, by nlinarith⟩, hPlU0_1_sub_eps, hu_eq]
          module
        rw [hcomb]
        exact (convex_convexHull ℝ _) hGen1_1 hGen1_2 hθ0 (by linarith) (by ring)

    have hSegGe2 :
        ∀ (j : Fin U₀'.length) (hj : 2 ≤ j.val),
          truncSeg U₀' ε₀ j = truncSeg U₀ ε₀ ⟨j.val - 1, by omega⟩ := by
      intro j hj
      have hj_lt_n1 : j.val < n + 1 := j.isLt
      have hj_r_ge2 : (2 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj
      have hj_r_le_n : (j.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show j.val ≤ n by omega)
      have hn'_r : (U₀'.length : ℝ) = (n : ℝ) + 1 := by rw [hn'_eq]; push_cast; ring
      have hj_sub1 : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
        simpa using (Nat.cast_sub (R := ℝ) (show 1 ≤ j.val by omega))
      have hL : plCurve U₀' ((j.val : ℝ) + ε₀) = plCurve U₀ (((j.val - 1 : ℕ) : ℝ) + ε₀) := by
        rw [hPlTau ((j.val : ℝ) + ε₀) ⟨by linarith, by linarith⟩,
          hTau_eval2 ((j.val : ℝ) + ε₀) (by linarith) (by linarith), hj_sub1]
        ring_nf
      have hR :
          plCurve U₀' ((j.val : ℝ) + 1 - ε₀) = plCurve U₀ (((j.val - 1 : ℕ) : ℝ) + 1 - ε₀) := by
        rw [hPlTau ((j.val : ℝ) + 1 - ε₀) ⟨by linarith, by linarith⟩,
          hTau_eval2 ((j.val : ℝ) + 1 - ε₀) (by linarith) (by linarith), hj_sub1]
        ring_nf
      unfold truncSeg
      dsimp only []
      rw [hL, hR]

    
    obtain ⟨_, _, _, hV_tri, hV_seg⟩ := hValid
    have hTriTri_lt :
        ∀ (i j : Fin U₀'.length), i.val < j.val →
          Disjoint (cornerTri U₀' ε₀ i) (cornerTri U₀' ε₀ j) := by
      intro i j hlt
      by_cases hi0 : i.val = 0
      · by_cases hj1 : j.val = 1
        · apply Disjoint.mono (hTri0 i hi0) (hTri1 j hj1)
          rw [Set.disjoint_left]
          rintro x hx ⟨t, ⟨ht1, ht2⟩, rfl⟩
          exact hExcl0 t ⟨by linarith, by linarith⟩ hx
        · by_cases hj2 : j.val = 2
          · exact Disjoint.mono (hTri0 i hi0) (hTri2 j hj2)
              (hV_tri k0_U0 k1_U0 (by intro h; injection h; omega))
          · have hj3 : 3 ≤ j.val := by omega
            rw [hTriGe3 j hj3]
            exact Disjoint.mono_left (hTri0 i hi0)
              (hV_tri k0_U0 ⟨j.val - 1, by omega⟩ (by intro h; injection h; omega))
      · by_cases hi1 : i.val = 1
        · by_cases hj2 : j.val = 2
          · apply Disjoint.mono (hTri1 i hi1) (hTri2 j hj2)
            rw [Set.disjoint_left]
            rintro x ⟨t, ⟨ht1, ht2⟩, rfl⟩ hx
            exact hExcl1 t ⟨by linarith, by linarith⟩ hx
          · have hj3 : 3 ≤ j.val := by omega
            rw [hTriGe3 j hj3]
            have h1_sub_trunc : cornerTri U₀' ε₀ i ⊆ truncSeg U₀ ε₀ k0_U0 := by
              apply Set.Subset.trans (hTri1 i hi1)
              rw [hTrunc0_eq]
              rintro x ⟨t, ⟨ht1, ht2⟩, rfl⟩
              exact ⟨t, ⟨by linarith, by linarith⟩, rfl⟩
            apply Disjoint.mono_left h1_sub_trunc
            apply (hV_seg ⟨j.val - 1, by omega⟩ k0_U0 (by dsimp [k0_U0]; omega) ?_).symm
            dsimp [k0_U0]
            rw [Nat.mod_eq_of_lt (show 1 < U₀.length by omega)]
            omega
        · by_cases hi2 : i.val = 2
          · have hj3 : 3 ≤ j.val := by omega
            rw [hTriGe3 j hj3]
            exact Disjoint.mono_left (hTri2 i hi2)
              (hV_tri k1_U0 ⟨j.val - 1, by omega⟩ (by intro h; injection h; omega))
          · have hi3 : 3 ≤ i.val := by omega
            have hj3 : 3 ≤ j.val := by omega
            rw [hTriGe3 i hi3, hTriGe3 j hj3]
            exact hV_tri ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
              (by intro h; injection h; omega)

    have hTriTri' :
        ∀ (i j : Fin U₀'.length), i ≠ j →
          Disjoint (cornerTri U₀' ε₀ i) (cornerTri U₀' ε₀ j) := by
      intro i j hij
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hTriTri_lt i j hlt
      · exact (hTriTri_lt j i hgt).symm

    have hTriSeg' :
        ∀ (k j : Fin U₀'.length),
          j.val ≠ k.val → (j.val + 1) % U₀'.length ≠ k.val →
          Disjoint (cornerTri U₀' ε₀ k) (truncSeg U₀' ε₀ j) := by
      intro k j hjk hmod
      have hj_lt_n1 : j.val < n + 1 := j.isLt
      have hk_lt_n1 : k.val < n + 1 := k.isLt
      change (j.val + 1) % (n + 1) ≠ k.val at hmod
      by_cases hk0 : k.val = 0
      · by_cases hj0 : j.val = 0
        · omega
        · by_cases hj1 : j.val = 1
          · apply Disjoint.mono (hTri0 k hk0) (by rw [hSeg1_img j hj1])
            rw [Set.disjoint_left]
            rintro x hx ⟨t, ⟨ht1, ht2⟩, rfl⟩
            exact hExcl0 t ⟨by linarith, by nlinarith⟩ hx
          · have hj2 : 2 ≤ j.val := by omega
            have hj_ne_n : j.val ≠ n := by
              intro hjn
              apply hmod
              rw [hjn, Nat.mod_self, hk0]
            have hj_lt_n : j.val < n := by omega
            rw [hSegGe2 j hj2]
            apply Disjoint.mono_left (hTri0 k hk0)
            apply hV_seg k0_U0 ⟨j.val - 1, by omega⟩ (by dsimp [k0_U0]; omega)
            dsimp [k0_U0]
            change (j.val - 1 + 1) % n ≠ 0
            rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj_lt_n]
            omega
      · by_cases hk1 : k.val = 1
        · by_cases hj0 : j.val = 0
          · exfalso
            apply hmod
            rw [hj0, Nat.mod_eq_of_lt (by omega), hk1]
          · by_cases hj1 : j.val = 1
            · omega
            · have hj2 : 2 ≤ j.val := by omega
              rw [hSegGe2 j hj2]
              apply Disjoint.mono_left (hTri1 k hk1)
              have hTrunc_j :
                  truncSeg U₀ ε₀ ⟨j.val - 1, by omega⟩ =
                    plCurve U₀ '' Set.Icc (((j.val - 1 : ℕ) : ℝ) + ε₀)
                      (((j.val - 1 : ℕ) : ℝ) + (1 - ε₀)) := by
                unfold truncSeg
                dsimp only []
                have h_add_sub :
                    ((j.val - 1 : ℕ) : ℝ) + 1 - ε₀ = ((j.val - 1 : ℕ) : ℝ) + (1 - ε₀) := by ring
                rw [h_add_sub, plCurve_subseg_eq_image U₀ hn_ne (j.val - 1) (by omega)
                  ε₀ (1 - ε₀) (le_of_lt hEps0) (by linarith) (by linarith)]
              rw [hTrunc_j, Set.disjoint_left]
              rintro x ⟨s₁, ⟨hs₁_lo, hs₁_hi⟩, rfl⟩ ⟨s₂, ⟨hs₂_lo, hs₂_hi⟩, hs_eq⟩
              have hj1_ge1 : (1 : ℝ) ≤ ((j.val - 1 : ℕ) : ℝ) := by
                exact_mod_cast (show 1 ≤ j.val - 1 by omega)
              have hj1_le : ((j.val - 1 : ℕ) : ℝ) + 1 ≤ (U₀.length : ℝ) := by
                exact_mod_cast (show j.val - 1 + 1 ≤ n by omega)
              have hs_same := hSimp.2 s₁ ⟨by linarith, by linarith⟩
                s₂ ⟨by linarith, by linarith⟩ hs_eq.symm
              linarith
        · by_cases hk2 : k.val = 2
          · by_cases hj0 : j.val = 0
            · apply Disjoint.mono (hTri2 k hk2) (by rw [hSeg0_img j hj0])
              rw [Set.disjoint_left]
              rintro x hx ⟨t, ⟨ht1, ht2⟩, rfl⟩
              exact hExcl1 t ⟨by nlinarith, by linarith⟩ hx
            · by_cases hj1 : j.val = 1
              · exfalso
                apply hmod
                rw [hj1, Nat.mod_eq_of_lt (by omega), hk2]
              · by_cases hj2 : j.val = 2
                · omega
                · have hj3 : 3 ≤ j.val := by omega
                  rw [hSegGe2 j (by omega)]
                  apply Disjoint.mono_left (hTri2 k hk2)
                  apply hV_seg k1_U0 ⟨j.val - 1, by omega⟩ (by change j.val - 1 ≠ 1; omega)
                  change (j.val - 1 + 1) % n ≠ 1
                  rw [show j.val - 1 + 1 = j.val by omega]
                  by_cases hjn : j.val < n
                  · rw [Nat.mod_eq_of_lt hjn]; omega
                  · rw [show j.val = n by omega, Nat.mod_self]; omega
          · have hk3 : 3 ≤ k.val := by omega
            rw [hTriGe3 k hk3]
            by_cases hj0 : j.val = 0
            · apply Disjoint.mono_right (hSeg0_union j hj0)
              apply Disjoint.union_right
              · exact hV_tri ⟨k.val - 1, by omega⟩ k0_U0 (by intro h; injection h; omega)
              · apply hV_seg ⟨k.val - 1, by omega⟩ k0_U0 (by dsimp [k0_U0]; omega)
                dsimp [k0_U0]
                rw [Nat.mod_eq_of_lt (show 1 < U₀.length by omega)]
                omega
            · by_cases hj1 : j.val = 1
              · apply Disjoint.mono_right (hSeg1_union j hj1)
                apply Disjoint.union_right
                · apply hV_seg ⟨k.val - 1, by omega⟩ k0_U0 (by dsimp [k0_U0]; omega)
                  dsimp [k0_U0]
                  rw [Nat.mod_eq_of_lt (show 1 < U₀.length by omega)]
                  omega
                · exact hV_tri ⟨k.val - 1, by omega⟩ k1_U0 (by intro h; injection h; omega)
              · have hj2 : 2 ≤ j.val := by omega
                rw [hSegGe2 j hj2]
                apply hV_seg ⟨k.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp; omega)
                change (j.val - 1 + 1) % n ≠ k.val - 1
                rw [show j.val - 1 + 1 = j.val by omega]
                by_cases hjn : j.val < n
                · rw [Nat.mod_eq_of_lt hjn]
                  intro heq
                  apply hmod
                  rw [show j.val + 1 = k.val by omega, Nat.mod_eq_of_lt hk_lt_n1]
                · rw [show j.val = n by omega, Nat.mod_self]
                  omega

    have hValid' : ValidRoundingRadius U₀' ε₀ :=
      ⟨by rw [hn'_eq]; omega, hEps0, by linarith, hTriTri', hTriSeg'⟩
    exact ⟨hSimp', hImg', hValid', hEnv'⟩

  
  refine ⟨?_, ?_⟩
  · intro L_a L_b A C ε₀ α U P_α U' hSimpU hValidU hEps0 hEps16 hα
    let R : List R3 := L_b ++ L_a
    let U₀ : List R3 := A :: C :: R
    let U₀' : List R3 := A :: P_α :: C :: R
    have hU_eq : U = L_a ++ ([A, C] ++ L_b) := by simp [U, List.append_assoc]
    have hU0_eq : ([A, C] ++ L_b) ++ L_a = U₀ := by simp [U₀, R]
    obtain ⟨hS_f, hI_f, hV_f, _, hUni_f, _⟩ := hRot L_a ([A, C] ++ L_b) ε₀
    have hSimp0 : IsSimplePoly U₀ := hU0_eq ▸ hS_f.mp (hU_eq ▸ hSimpU)
    have hValid0 : ValidRoundingRadius U₀ ε₀ := hU0_eq ▸ hV_f.mp (hU_eq ▸ hValidU)
    have hImg0 : plPolyImage U₀ = plPolyImage U := by
      rw [← hU0_eq, ← hI_f, ← hU_eq]
    have hUni0 :
        (⋃ j : Fin U₀.length, cornerTri U₀ ε₀ j) =
          ⋃ j : Fin U.length, cornerTri U ε₀ j := by
      have h1 :
          (⋃ j : Fin U₀.length, cornerTri U₀ ε₀ j) =
            ⋃ j : Fin (([A, C] ++ L_b) ++ L_a).length, cornerTri (([A, C] ++ L_b) ++ L_a) ε₀ j := by
        rw [hU0_eq]
      have h2 :
          (⋃ j : Fin (L_a ++ ([A, C] ++ L_b)).length, cornerTri (L_a ++ ([A, C] ++ L_b)) ε₀ j) =
            ⋃ j : Fin U.length, cornerTri U ε₀ j := by
        rw [← hU_eq]
      rw [h1, hUni_f, h2]
    obtain ⟨hSimp0', hImg0', hValid0', hEnv0'⟩ :=
      hHeadSubdiv A C R ε₀ α hSimp0 hValid0 hEps0 hEps16 hα
    have hU0'_eq : U₀' = ([A, P_α, C] ++ L_b) ++ L_a := by simp [U₀', R]
    have hU'_eq : L_a ++ ([A, P_α, C] ++ L_b) = U' := by simp [U', List.append_assoc]
    obtain ⟨hS_b, hI_b, hV_b, _, hUni_b, _⟩ := hRot ([A, P_α, C] ++ L_b) L_a ε₀
    have hSimpU' : IsSimplePoly U' := hU'_eq ▸ hS_b.mp (hU0'_eq ▸ hSimp0')
    have hValidU' : ValidRoundingRadius U' ε₀ := hU'_eq ▸ hV_b.mp (hU0'_eq ▸ hValid0')
    have hImgU' : plPolyImage U' = plPolyImage U := by
      rw [← hU'_eq, ← hI_b, ← hU0'_eq, hImg0', hImg0]
    have hUni0' :
        (⋃ k : Fin U'.length, cornerTri U' ε₀ k) =
          ⋃ k : Fin U₀'.length, cornerTri U₀' ε₀ k := by
      have h1 :
          (⋃ k : Fin U'.length, cornerTri U' ε₀ k) =
            ⋃ k : Fin (L_a ++ ([A, P_α, C] ++ L_b)).length,
              cornerTri (L_a ++ ([A, P_α, C] ++ L_b)) ε₀ k := by
        rw [hU'_eq]
      have h2 :
          (⋃ k : Fin (([A, P_α, C] ++ L_b) ++ L_a).length,
              cornerTri (([A, P_α, C] ++ L_b) ++ L_a) ε₀ k) =
            ⋃ k : Fin U₀'.length, cornerTri U₀' ε₀ k := by
        rw [hU0'_eq]
      rw [h1, hUni_b, h2]
    refine ⟨hSimpU', hImgU', hValidU', ?_⟩
    intro k x hx
    have hx_uni : x ∈ ⋃ m : Fin U'.length, cornerTri U' ε₀ m :=
      Set.mem_iUnion.mpr ⟨k, hx⟩
    rw [hUni0'] at hx_uni
    rcases Set.mem_iUnion.mp hx_uni with ⟨m₀, hm₀⟩
    have hx_env := hEnv0' m₀ hm₀
    rwa [hImg0, hUni0] at hx_env
  · intro avoid pref suff ε₀ _ hSimp hValid hDisjPl hDisjTri
    obtain ⟨hS, _, hV, hR, hUni, hCh⟩ := hRot pref suff ε₀
    refine ⟨hS.mp hSimp, hV.mp hValid, hR, ?_, hCh avoid hSimp hDisjPl⟩
    have hDisjUni :
        Disjoint (⋃ j : Fin (pref ++ suff).length, cornerTri (pref ++ suff) ε₀ j) avoid :=
      Set.disjoint_iUnion_left.mpr hDisjTri
    rw [← hUni] at hDisjUni
    exact Set.disjoint_iUnion_left.mp hDisjUni


theorem blue_vt_thick_box_separation (B_vt : Knot) (gx gy : ℝ)
    (hBvt : B_vt.curve = smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ))
    (hDisj : Disjoint (eqRibbonThickBox gx gy) rbgTorus3) :
    (∀ φ ∈ Set.Icc (Real.pi / 28) (2 * Real.pi - Real.pi / 28),
      ∀ y ∈ eqRibbonThickBox gx gy, (1 / 128 : ℝ) ≤ ‖B_vt.curve φ - y‖) ∧
    (∀ x ∈ eqRibbonThickBox gx gy,
      0 < inner ℝ (x - q4096ToR3 (-2470, -896, 0)) (BraidClosure.mkR3 (4 / 5) (3 / 5) 0) →
      x ∉ rbgTorus3 ∪ Set.range B_vt.curve) :=
by
  have hCellInt : ∀ idx : Fin 28, idx.val ≠ 0 →
      let p := frame10BlueVtQ4096[(idx.val + 27) % 28]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by decide)) (rfl : 28 = frame10BlueVtQ4096.length))
      let c := frame10BlueVtQ4096[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt (rfl : 28 = frame10BlueVtQ4096.length))
      let nxt := frame10BlueVtQ4096[(idx.val + 1) % 28]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by decide)) (rfl : 28 = frame10BlueVtQ4096.length))
      (320 ≤ p.2.2 + c.2.2 ∧ 160 ≤ c.2.2 ∧ 320 ≤ c.2.2 + nxt.2.2) ∨
      (p.2.2 + c.2.2 ≤ -320 ∧ c.2.2 ≤ -160 ∧ c.2.2 + nxt.2.2 ≤ -320) ∨
      (p.1 + c.1 ≤ -7424 ∧ c.1 ≤ -3712 ∧ c.1 + nxt.1 ≤ -7424) := by
    decide

  
  have hBoxBounds : ∀ y ∈ eqRibbonThickBox gx gy,
      -(2 / 128 : ℝ) ≤ y 2 ∧ y 2 ≤ 2 / 128 ∧ -(113 / 128 : ℝ) < y 0 := by
    intro y hy
    rcases hy with ⟨hy2_abs, p, hp_seg, hy_rad⟩
    obtain ⟨hy2_lo, hy2_hi⟩ := abs_le.mp hy2_abs
    let M_G0 : R3 := BraidClosure.mkR3 gx gy 0
    let M_B0 : R3 := q4096ToR3 (-2470, -896, 0)
    change p ∈ segment ℝ M_G0 M_B0 at hp_seg
    rw [segment_eq_image] at hp_seg
    rcases hp_seg with ⟨b₀, ⟨hb₀_lo, hb₀_hi⟩, hp_eq⟩
    let q : ℝ → R3 := fun t => (1 - t) • M_G0 + t • M_B0
    have hq0 : ∀ t : ℝ, q t 0 = (1 - t) * gx + t * (-2470 / 4096 : ℝ) := by
      intro t
      simp [q, M_G0, M_B0, q4096ToR3, BraidClosure.mkR3]
    have hq1 : ∀ t : ℝ, q t 1 = (1 - t) * gy + t * (-896 / 4096 : ℝ) := by
      intro t
      simp [q, M_G0, M_B0, q4096ToR3, BraidClosure.mkR3]
    have hq2 : ∀ t : ℝ, q t 2 = 0 := by
      intro t
      simp [q, M_G0, M_B0, q4096ToR3, BraidClosure.mkR3]
    let f : ℝ → ℝ := fun t => (q t 0) ^ 2 + (q t 1) ^ 2
    have hq0_cont : Continuous (fun t : ℝ => q t 0) := by
      simp only [hq0]
      exact ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hq1_cont : Continuous (fun t : ℝ => q t 1) := by
      simp only [hq1]
      exact ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hf_cont : Continuous f := (hq0_cont.pow 2).add (hq1_cont.pow 2)
    have hf1 : f 1 < (7 / 8 : ℝ) ^ 2 := by
      dsimp [f]
      rw [hq0 1, hq1 1]
      norm_num
    have hf_b0 : f b₀ < (7 / 8 : ℝ) ^ 2 := by
      by_contra h_ge
      have h_ge' : (7 / 8 : ℝ) ^ 2 ≤ f b₀ := not_lt.mp h_ge
      have h_mem : (7 / 8 : ℝ) ^ 2 ∈ Set.Icc (f 1) (f b₀) := ⟨le_of_lt hf1, h_ge'⟩
      obtain ⟨t_star, ⟨ht_lo, ht_hi⟩, hft⟩ :=
        intermediate_value_Icc' hb₀_hi hf_cont.continuousOn h_mem
      have hq_seg : q t_star ∈ segment ℝ M_G0 M_B0 := by
        rw [segment_eq_image]
        exact ⟨t_star, ⟨le_trans hb₀_lo ht_lo, ht_hi⟩, rfl⟩
      have hq_box : q t_star ∈ eqRibbonThickBox gx gy := by
        refine ⟨?_, q t_star, hq_seg, ?_⟩
        · rw [hq2 t_star]; norm_num
        · norm_num
      have hq_tor : q t_star ∈ rbgTorus3 := by
        refine ⟨?_, ?_, ?_⟩
        · change (7 / 8 : ℝ) ^ 2 ≤ f t_star; linarith
        · change f t_star ≤ (9 / 8 : ℝ) ^ 2; rw [hft]; norm_num
        · rw [hq2 t_star]; norm_num
      exact Set.disjoint_left.mp hDisj hq_box hq_tor
    have hp_rad : (p 0) ^ 2 + (p 1) ^ 2 < (7 / 8 : ℝ) ^ 2 := by
      rw [← hp_eq]
      exact hf_b0
    have hp0_gt : -(7 / 8 : ℝ) < p 0 := by
      by_contra hle
      nlinarith [sq_nonneg (p 1)]
    have hy0_diff : -(8 / 1024 : ℝ) ≤ y 0 - p 0 := by
      by_contra hlt
      nlinarith [sq_nonneg (y 1 - p 1)]
    exact ⟨by linarith, by linarith, by linarith⟩

  
  let ε₀ : ℝ := 1 / 65536
  have hSmoothAbs : ∀ u : ℝ, -(1 / 2 : ℝ) ≤ u → u ≤ 1 / 2 →
      |u| ≤ smoothAbs ε₀ u ∧ smoothAbs ε₀ u ≤ 1 / 2 := by
    let ψ : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
    have hψ_eq : ∀ σ : ℝ,
        ψ σ = Real.smoothTransition ((σ + 1) / 2) - Real.smoothTransition ((1 - σ) / 2) := by
      intro σ
      dsimp [ψ, symmStep]
      rw [show 1 - (σ + 1) / 2 = (1 - σ) / 2 by ring]
      ring
    have hst_cont : Continuous Real.smoothTransition :=
      (Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).continuous
    have hψ_cont : Continuous ψ := by
      rw [funext hψ_eq]
      exact (hst_cont.comp ((continuous_id.add continuous_const).div_const 2)).sub
        (hst_cont.comp ((continuous_const.sub continuous_id).div_const 2))
    have hInt : ∀ a b : ℝ, IntervalIntegrable ψ MeasureTheory.volume a b :=
      fun a b => hψ_cont.intervalIntegrable a b
    have hψ_lo : ∀ σ : ℝ, -1 ≤ ψ σ := by
      intro σ; rw [hψ_eq]
      have h1 := Real.smoothTransition.nonneg ((σ + 1) / 2)
      have h2 := Real.smoothTransition.le_one ((1 - σ) / 2)
      linarith
    have hψ_hi : ∀ σ : ℝ, ψ σ ≤ 1 := by
      intro σ; rw [hψ_eq]
      have h1 := Real.smoothTransition.le_one ((σ + 1) / 2)
      have h2 := Real.smoothTransition.nonneg ((1 - σ) / 2)
      linarith
    have hψ_neg1 : ∀ σ : ℝ, σ ≤ -1 → ψ σ = -1 := by
      intro σ hσ; rw [hψ_eq]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith)]
      norm_num
    have hψ_pos1 : ∀ σ : ℝ, 1 ≤ σ → ψ σ = 1 := by
      intro σ hσ; rw [hψ_eq]
      rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
    have hψ_nonpos : ∀ σ : ℝ, σ ≤ 0 → ψ σ ≤ 0 := by
      intro σ hσ; rw [hψ_eq]
      have hm := Real.smoothTransition.monotone (show (σ + 1) / 2 ≤ (1 - σ) / 2 by linarith)
      linarith
    have hψ_nonneg : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ ψ σ := by
      intro σ hσ; rw [hψ_eq]
      have hm := Real.smoothTransition.monotone (show (1 - σ) / 2 ≤ (σ + 1) / 2 by linarith)
      linarith
    have hψ_odd : ∀ σ : ℝ, ψ (-σ) = -ψ σ := by
      intro σ
      rw [hψ_eq (-σ), hψ_eq σ, show (-σ + 1) / 2 = (1 - σ) / 2 by ring,
          show (1 - -σ) / 2 = (σ + 1) / 2 by ring]
      ring
    have hInt_zero : (∫ σ in (-1 : ℝ)..1, ψ σ) = 0 := by
      have h1 : (∫ σ in (-1 : ℝ)..1, ψ (-σ)) = ∫ σ in (-1 : ℝ)..1, ψ σ := by
        rw [intervalIntegral.integral_comp_neg]
        norm_num
      have h2 : (∫ σ in (-1 : ℝ)..1, ψ (-σ)) = -(∫ σ in (-1 : ℝ)..1, ψ σ) := by
        simp_rw [hψ_odd]
        exact intervalIntegral.integral_neg
      linarith
    have hUnit_le_neg1 : ∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w := by
      intro w hw
      change 1 + (∫ σ in (-1 : ℝ)..w, ψ σ) = -w
      rw [intervalIntegral.integral_symm w (-1)]
      have h_le : (∫ σ in w..(-1 : ℝ), ψ σ) ≤ ∫ _ in w..(-1 : ℝ), (-1 : ℝ) :=
        intervalIntegral.integral_mono_on hw (hInt w (-1))
          (continuous_const.intervalIntegrable w (-1)) (fun σ hσ => le_of_eq (hψ_neg1 σ hσ.2))
      have h_ge : (∫ _ in w..(-1 : ℝ), (-1 : ℝ)) ≤ ∫ σ in w..(-1 : ℝ), ψ σ :=
        intervalIntegral.integral_mono_on hw (continuous_const.intervalIntegrable w (-1))
          (hInt w (-1)) (fun σ _ => hψ_lo σ)
      have h_eq : (∫ σ in w..(-1 : ℝ), ψ σ) = w + 1 := by
        have hc : (∫ _ in w..(-1 : ℝ), (-1 : ℝ)) = w + 1 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        linarith
      linarith
    have hUnit_neg1_0 : ∀ w : ℝ, -1 ≤ w → w ≤ 0 →
        -w ≤ smoothAbsUnit w ∧ smoothAbsUnit w ≤ 1 := by
      intro w hw_lo hw_hi
      change -w ≤ 1 + (∫ σ in (-1 : ℝ)..w, ψ σ) ∧ 1 + (∫ σ in (-1 : ℝ)..w, ψ σ) ≤ 1
      have h_ge : (∫ _ in (-1 : ℝ)..w, (-1 : ℝ)) ≤ ∫ σ in (-1 : ℝ)..w, ψ σ :=
        intervalIntegral.integral_mono_on hw_lo (continuous_const.intervalIntegrable (-1) w)
          (hInt (-1) w) (fun σ _ => hψ_lo σ)
      have h_le : (∫ σ in (-1 : ℝ)..w, ψ σ) ≤ ∫ _ in (-1 : ℝ)..w, (0 : ℝ) :=
        intervalIntegral.integral_mono_on hw_lo (hInt (-1) w)
          (continuous_const.intervalIntegrable (-1) w) (fun σ hσ => hψ_nonpos σ (le_trans hσ.2 hw_hi))
      have hc1 : (∫ _ in (-1 : ℝ)..w, (-1 : ℝ)) = -w - 1 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hc0 : (∫ _ in (-1 : ℝ)..w, (0 : ℝ)) = 0 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      exact ⟨by linarith, by linarith⟩
    have hUnit_0_1 : ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
        w ≤ smoothAbsUnit w ∧ smoothAbsUnit w ≤ 1 := by
      intro w hw_lo hw_hi
      change w ≤ 1 + (∫ σ in (-1 : ℝ)..w, ψ σ) ∧ 1 + (∫ σ in (-1 : ℝ)..w, ψ σ) ≤ 1
      have h_adj := intervalIntegral.integral_add_adjacent_intervals (hInt (-1) w) (hInt w 1)
      have h_ge : (∫ _ in w..(1 : ℝ), (0 : ℝ)) ≤ ∫ σ in w..(1 : ℝ), ψ σ :=
        intervalIntegral.integral_mono_on hw_hi (continuous_const.intervalIntegrable w 1)
          (hInt w 1) (fun σ hσ => hψ_nonneg σ (le_trans hw_lo hσ.1))
      have h_le : (∫ σ in w..(1 : ℝ), ψ σ) ≤ ∫ _ in w..(1 : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_mono_on hw_hi (hInt w 1)
          (continuous_const.intervalIntegrable w 1) (fun σ _ => hψ_hi σ)
      have hc0 : (∫ _ in w..(1 : ℝ), (0 : ℝ)) = 0 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hc1 : (∫ _ in w..(1 : ℝ), (1 : ℝ)) = 1 - w := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      exact ⟨by linarith, by linarith⟩
    have hUnit_ge_1 : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      intro w hw
      change 1 + (∫ σ in (-1 : ℝ)..w, ψ σ) = w
      have h_adj := intervalIntegral.integral_add_adjacent_intervals (hInt (-1) 1) (hInt 1 w)
      have h_ge : (∫ _ in (1 : ℝ)..w, (1 : ℝ)) ≤ ∫ σ in (1 : ℝ)..w, ψ σ :=
        intervalIntegral.integral_mono_on hw (continuous_const.intervalIntegrable 1 w)
          (hInt 1 w) (fun σ hσ => le_of_eq (hψ_pos1 σ hσ.1).symm)
      have h_le : (∫ σ in (1 : ℝ)..w, ψ σ) ≤ ∫ _ in (1 : ℝ)..w, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hw (hInt 1 w)
          (continuous_const.intervalIntegrable 1 w) (fun σ _ => hψ_hi σ)
      have hc1 : (∫ _ in (1 : ℝ)..w, (1 : ℝ)) = w - 1 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      linarith
    intro u hu_lo hu_hi
    have hε_not_le : ¬ (ε₀ ≤ 0) := by dsimp [ε₀]; norm_num
    have hε_pos : 0 < ε₀ := by dsimp [ε₀]; norm_num
    have h_unfold : smoothAbs ε₀ u = ε₀ * smoothAbsUnit (u / ε₀) := by
      unfold smoothAbs
      simp only [hε_not_le, ↓reduceIte]
    rw [h_unfold]
    set w : ℝ := u / ε₀
    have hu_eq : u = ε₀ * w := by dsimp [w, ε₀]; ring
    rcases le_total w (-1) with hw_neg1 | hw_gt_neg1
    · rw [hUnit_le_neg1 w hw_neg1]
      have hu_nonpos : u ≤ 0 := by dsimp [ε₀] at hu_eq; linarith
      rw [abs_of_nonpos hu_nonpos]
      dsimp [ε₀] at hu_eq ⊢
      exact ⟨by linarith, by linarith⟩
    · rcases le_total w 0 with hw_0 | hw_gt_0
      · obtain ⟨hb1, hb2⟩ := hUnit_neg1_0 w hw_gt_neg1 hw_0
        have hu_nonpos : u ≤ 0 := by dsimp [ε₀] at hu_eq; linarith
        rw [abs_of_nonpos hu_nonpos]
        dsimp [ε₀] at hu_eq ⊢
        exact ⟨by linarith, by linarith⟩
      · rcases le_total w 1 with hw_1 | hw_gt_1
        · obtain ⟨hb1, hb2⟩ := hUnit_0_1 w hw_gt_0 hw_1
          have hu_nonneg : 0 ≤ u := by dsimp [ε₀] at hu_eq; linarith
          rw [abs_of_nonneg hu_nonneg]
          dsimp [ε₀] at hu_eq ⊢
          exact ⟨by linarith, by linarith⟩
        · rw [hUnit_ge_1 w hw_gt_1]
          have hu_nonneg : 0 ≤ u := by dsimp [ε₀] at hu_eq; linarith
          rw [abs_of_nonneg hu_nonneg]
          dsimp [ε₀] at hu_eq ⊢
          exact ⟨by linarith, by linarith⟩

  have hCellScalar : ∀ P C N u a : ℝ,
      C + (u / 2) * ((C - P) + (N - C)) + (a / 2) * ((N - C) - (C - P)) =
        ((a - u) / 2) * (P + C) + (1 - 2 * a) * C + ((a + u) / 2) * (C + N) := by
    intros; ring

  
  have hLenV : frame10BlueVtVerts.length = 28 := rfl
  have hLenQ : frame10BlueVtQ4096.length = 28 := rfl
  have hV_ne : frame10BlueVtVerts.length ≠ 0 := by rw [hLenV]; decide
  have hIdxCongr : ∀ {L : List (ℤ × ℤ × ℤ)} {i j : ℕ} (hij : i = j)
      (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj := by
    rintro L i _ rfl _ _
    rfl
  have hGetV : ∀ (m : ℕ) (hm : m < frame10BlueVtVerts.length),
      frame10BlueVtVerts[m]'hm =
        q4096ToR3 (frame10BlueVtQ4096[m]'(by simpa [frame10BlueVtVerts] using hm)) := by
    intro m hm
    simp [frame10BlueVtVerts]
  have hCollar0 : ∀ t : ℝ,
      let s : ℝ := 28 * t / (2 * Real.pi)
      let k : ℤ := Int.floor (s + 1 / 2)
      let u : ℝ := s - (k : ℝ)
      (k % (28 : ℤ)).toNat = 0 →
      smoothCornerRound frame10BlueVtVerts ε₀ t =
        q4096ToR3 (-2470, -896, 0) + u • q4096ToR3 (3, -4, 320) := by
    intro t s k u hIdx0
    unfold smoothCornerRound
    simp only [hV_ne, ↓reduceDIte]
    rw [hGetV, hGetV, hGetV]
    have hIdx0' : (Int.floor ((frame10BlueVtVerts.length : ℝ) * t / (2 * Real.pi) + 1 / 2) %
        (frame10BlueVtVerts.length : ℤ)).toNat = 0 := by
      simpa only [hLenV, Nat.cast_ofNat] using hIdx0
    have hq_prev : ∀ h,
        frame10BlueVtQ4096[((Int.floor ((frame10BlueVtVerts.length : ℝ) * t / (2 * Real.pi) + 1 / 2) %
          (frame10BlueVtVerts.length : ℤ)).toNat + frame10BlueVtVerts.length - 1) %
          frame10BlueVtVerts.length]'h = (-2473, -892, -320) := by
      intro h
      have h_idx : ((Int.floor ((frame10BlueVtVerts.length : ℝ) * t / (2 * Real.pi) + 1 / 2) %
          (frame10BlueVtVerts.length : ℤ)).toNat + frame10BlueVtVerts.length - 1) %
          frame10BlueVtVerts.length = 27 := by
        rw [hIdx0', hLenV]
      exact hIdxCongr h_idx h (by decide)
    have hq_curr : ∀ h,
        frame10BlueVtQ4096[(Int.floor ((frame10BlueVtVerts.length : ℝ) * t / (2 * Real.pi) + 1 / 2) %
          (frame10BlueVtVerts.length : ℤ)).toNat % frame10BlueVtVerts.length]'h = (-2470, -896, 0) := by
      intro h
      have h_idx : (Int.floor ((frame10BlueVtVerts.length : ℝ) * t / (2 * Real.pi) + 1 / 2) %
          (frame10BlueVtVerts.length : ℤ)).toNat % frame10BlueVtVerts.length = 0 := by
        rw [hIdx0', hLenV]
      exact hIdxCongr h_idx h (by decide)
    have hq_next : ∀ h,
        frame10BlueVtQ4096[((Int.floor ((frame10BlueVtVerts.length : ℝ) * t / (2 * Real.pi) + 1 / 2) %
          (frame10BlueVtVerts.length : ℤ)).toNat + 1) % frame10BlueVtVerts.length]'h = (-2467, -900, 320) := by
      intro h
      have h_idx : ((Int.floor ((frame10BlueVtVerts.length : ℝ) * t / (2 * Real.pi) + 1 / 2) %
          (frame10BlueVtVerts.length : ℤ)).toNat + 1) % frame10BlueVtVerts.length = 1 := by
        rw [hIdx0', hLenV]
      exact hIdxCongr h_idx h (by decide)
    rw [hq_prev, hq_curr, hq_next]
    have hu_eq : (frame10BlueVtVerts.length : ℝ) * t / (2 * Real.pi) -
        (Int.floor ((frame10BlueVtVerts.length : ℝ) * t / (2 * Real.pi) + 1 / 2) : ℝ) = u := by
      simp only [hLenV, Nat.cast_ofNat]; rfl
    rw [hu_eq]
    ext i
    fin_cases i <;> simp [q4096ToR3, BraidClosure.mkR3] <;> ring

  
  have hConj1 : ∀ φ ∈ Set.Icc (Real.pi / 28) (2 * Real.pi - Real.pi / 28),
      ∀ y ∈ eqRibbonThickBox gx gy, (1 / 128 : ℝ) ≤ ‖B_vt.curve φ - y‖ := by
    intro φ ⟨hφ_lo, hφ_hi⟩ y hy
    obtain ⟨hy2_lo, hy2_hi, hy0_gt⟩ := hBoxBounds y hy
    rw [hBvt]
    change (1 / 128 : ℝ) ≤ ‖smoothCornerRound frame10BlueVtVerts ε₀ φ - y‖
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    set s : ℝ := 28 * φ / (2 * Real.pi)
    set k : ℤ := Int.floor (s + 1 / 2)
    set u : ℝ := s - (k : ℝ)
    have hs_lo : (1 / 2 : ℝ) ≤ s := by
      dsimp [s]
      rw [le_div_iff₀ h2pi_pos]
      linarith
    have hs_hi : s ≤ 55 / 2 := by
      dsimp [s]
      rw [div_le_iff₀ h2pi_pos]
      linarith
    have hfl_le : (k : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
    have hfl_lt : s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
    have hu_lo : -(1 / 2 : ℝ) ≤ u := by dsimp [u]; linarith
    have hu_hi : u ≤ 1 / 2 := by dsimp [u]; linarith
    have hk_lo_r : (0 : ℝ) < (k : ℝ) := by linarith
    have hk_hi_r : (k : ℝ) ≤ 28 := by linarith
    have hk_lo : 1 ≤ k := by
      have : (0 : ℤ) < k := by exact_mod_cast hk_lo_r
      omega
    have hk_hi : k ≤ 28 := by exact_mod_cast hk_hi_r
    rcases eq_or_lt_of_le hk_hi with hk_eq28 | hk_lt28
    · 
      have hk_eq28_r : (k : ℝ) = 28 := by exact_mod_cast hk_eq28
      have hs_eq : s = 55 / 2 := by linarith
      have hu_eq : u = -(1 / 2 : ℝ) := by dsimp [u]; linarith
      have hIdx0 : (k % (28 : ℤ)).toNat = 0 := by rw [hk_eq28]; decide
      have hCol := hCollar0 φ hIdx0
      change smoothCornerRound frame10BlueVtVerts ε₀ φ =
        q4096ToR3 (-2470, -896, 0) + u • q4096ToR3 (3, -4, 320) at hCol
      have hz_val : (smoothCornerRound frame10BlueVtVerts ε₀ φ) 2 = -(5 / 128 : ℝ) := by
        rw [hCol, hu_eq]
        simp [q4096ToR3, BraidClosure.mkR3]
        norm_num
      have h_norm2 : |(smoothCornerRound frame10BlueVtVerts ε₀ φ - y) 2| ≤
          ‖smoothCornerRound frame10BlueVtVerts ε₀ φ - y‖ :=
        PiLp.norm_apply_le (smoothCornerRound frame10BlueVtVerts ε₀ φ - y) 2
      have h_sub2 : (smoothCornerRound frame10BlueVtVerts ε₀ φ - y) 2 =
          (smoothCornerRound frame10BlueVtVerts ε₀ φ) 2 - y 2 := rfl
      rw [h_sub2, hz_val] at h_norm2
      have h_abs : (3 / 128 : ℝ) ≤ |-(5 / 128 : ℝ) - y 2| := by
        have : -(5 / 128 : ℝ) - y 2 ≤ -(3 / 128 : ℝ) := by linarith
        rw [abs_of_nonpos (by linarith)]
        linarith
      linarith
    · 
      have hk_nonneg : 0 ≤ k := by omega
      have hk_mod : k % (28 : ℤ) = k := Int.emod_eq_of_lt hk_nonneg hk_lt28
      set idx : ℕ := (k % (28 : ℤ)).toNat
      have hIdx_eq_k : (idx : ℤ) = k := by
        dsimp [idx]
        rw [hk_mod]
        exact Int.toNat_of_nonneg hk_nonneg
      have hIdx_lt : idx < 28 := by omega
      have hIdx_ne0 : idx ≠ 0 := by omega
      set a : ℝ := smoothAbs ε₀ u
      obtain ⟨ha_lo, ha_hi⟩ := hSmoothAbs u hu_lo hu_hi
      obtain ⟨hu_abs1, hu_abs2⟩ := abs_le.mp ha_lo
      have hw1 : 0 ≤ (a - u) / 2 := by linarith
      have hw2 : 0 ≤ 1 - 2 * a := by linarith
      have hw3 : 0 ≤ (a + u) / 2 := by linarith
      let p_q := frame10BlueVtQ4096[(idx + 27) % 28]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by decide)) hLenQ.symm)
      let c_q := frame10BlueVtQ4096[idx]'(Nat.lt_of_lt_of_eq hIdx_lt hLenQ.symm)
      let n_q := frame10BlueVtQ4096[(idx + 1) % 28]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by decide)) hLenQ.symm)
      have hCoordEq : ∀ j : Fin 3,
          (smoothCornerRound frame10BlueVtVerts ε₀ φ) j =
            ((a - u) / 2) * ((q4096ToR3 p_q) j + (q4096ToR3 c_q) j) +
            (1 - 2 * a) * (q4096ToR3 c_q) j +
            ((a + u) / 2) * ((q4096ToR3 c_q) j + (q4096ToR3 n_q) j) := by
        intro j
        unfold smoothCornerRound
        simp only [hV_ne, ↓reduceDIte]
        rw [hGetV, hGetV, hGetV]
        have hIdx_raw : (Int.floor ((frame10BlueVtVerts.length : ℝ) * φ / (2 * Real.pi) + 1 / 2) %
            (frame10BlueVtVerts.length : ℤ)).toNat = idx := by
          simp only [hLenV, Nat.cast_ofNat]; rfl
        have hq_p : ∀ h,
            frame10BlueVtQ4096[((Int.floor ((frame10BlueVtVerts.length : ℝ) * φ / (2 * Real.pi) + 1 / 2) %
              (frame10BlueVtVerts.length : ℤ)).toNat + frame10BlueVtVerts.length - 1) %
              frame10BlueVtVerts.length]'h = p_q := by
          intro h
          have h_idx : ((Int.floor ((frame10BlueVtVerts.length : ℝ) * φ / (2 * Real.pi) + 1 / 2) %
              (frame10BlueVtVerts.length : ℤ)).toNat + frame10BlueVtVerts.length - 1) %
              frame10BlueVtVerts.length = (idx + 27) % 28 := by
            rw [hIdx_raw, hLenV]; omega
          exact hIdxCongr h_idx h _
        have hq_c : ∀ h,
            frame10BlueVtQ4096[(Int.floor ((frame10BlueVtVerts.length : ℝ) * φ / (2 * Real.pi) + 1 / 2) %
              (frame10BlueVtVerts.length : ℤ)).toNat % frame10BlueVtVerts.length]'h = c_q := by
          intro h
          have h_idx : (Int.floor ((frame10BlueVtVerts.length : ℝ) * φ / (2 * Real.pi) + 1 / 2) %
              (frame10BlueVtVerts.length : ℤ)).toNat % frame10BlueVtVerts.length = idx := by
            rw [hIdx_raw, hLenV]; exact Nat.mod_eq_of_lt hIdx_lt
          exact hIdxCongr h_idx h _
        have hq_n : ∀ h,
            frame10BlueVtQ4096[((Int.floor ((frame10BlueVtVerts.length : ℝ) * φ / (2 * Real.pi) + 1 / 2) %
              (frame10BlueVtVerts.length : ℤ)).toNat + 1) % frame10BlueVtVerts.length]'h = n_q := by
          intro h
          have h_idx : ((Int.floor ((frame10BlueVtVerts.length : ℝ) * φ / (2 * Real.pi) + 1 / 2) %
              (frame10BlueVtVerts.length : ℤ)).toNat + 1) % frame10BlueVtVerts.length = (idx + 1) % 28 := by
            rw [hIdx_raw, hLenV]
          exact hIdxCongr h_idx h _
        rw [hq_p, hq_c, hq_n]
        have hu_raw : (frame10BlueVtVerts.length : ℝ) * φ / (2 * Real.pi) -
            (Int.floor ((frame10BlueVtVerts.length : ℝ) * φ / (2 * Real.pi) + 1 / 2) : ℝ) = u := by
          simp only [hLenV, Nat.cast_ofNat]; rfl
        rw [hu_raw]
        change (q4096ToR3 c_q + (u / 2) • ((q4096ToR3 c_q - q4096ToR3 p_q) + (q4096ToR3 n_q - q4096ToR3 c_q)) +
            (a / 2) • ((q4096ToR3 n_q - q4096ToR3 c_q) - (q4096ToR3 c_q - q4096ToR3 p_q))) j = _
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        exact hCellScalar ((q4096ToR3 p_q) j) ((q4096ToR3 c_q) j) ((q4096ToR3 n_q) j) u a
      have hTri := hCellInt ⟨idx, hIdx_lt⟩ hIdx_ne0
      change (320 ≤ p_q.2.2 + c_q.2.2 ∧ 160 ≤ c_q.2.2 ∧ 320 ≤ c_q.2.2 + n_q.2.2) ∨
        (p_q.2.2 + c_q.2.2 ≤ -320 ∧ c_q.2.2 ≤ -160 ∧ c_q.2.2 + n_q.2.2 ≤ -320) ∨
        (p_q.1 + c_q.1 ≤ -7424 ∧ c_q.1 ≤ -3712 ∧ c_q.1 + n_q.1 ≤ -7424) at hTri
      rcases hTri with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · 
        have hr1 : (320 : ℝ) ≤ (p_q.2.2 : ℝ) + (c_q.2.2 : ℝ) := by exact_mod_cast h1
        have hr2 : (160 : ℝ) ≤ (c_q.2.2 : ℝ) := by exact_mod_cast h2
        have hr3 : (320 : ℝ) ≤ (c_q.2.2 : ℝ) + (n_q.2.2 : ℝ) := by exact_mod_cast h3
        have hz_ge : (5 / 128 : ℝ) ≤ (smoothCornerRound frame10BlueVtVerts ε₀ φ) 2 := by
          rw [hCoordEq 2]
          simp only [q4096ToR3, BraidClosure.mkR3]
          dsimp
          nlinarith
        have h_norm2 : |(smoothCornerRound frame10BlueVtVerts ε₀ φ - y) 2| ≤
            ‖smoothCornerRound frame10BlueVtVerts ε₀ φ - y‖ :=
          PiLp.norm_apply_le (smoothCornerRound frame10BlueVtVerts ε₀ φ - y) 2
        have h_sub2 : (smoothCornerRound frame10BlueVtVerts ε₀ φ - y) 2 =
            (smoothCornerRound frame10BlueVtVerts ε₀ φ) 2 - y 2 := rfl
        rw [h_sub2] at h_norm2
        have h_pos : (3 / 128 : ℝ) ≤ (smoothCornerRound frame10BlueVtVerts ε₀ φ) 2 - y 2 := by linarith
        have h_le_abs := le_abs_self ((smoothCornerRound frame10BlueVtVerts ε₀ φ) 2 - y 2)
        linarith
      · 
        have hr1 : (p_q.2.2 : ℝ) + (c_q.2.2 : ℝ) ≤ -320 := by exact_mod_cast h1
        have hr2 : (c_q.2.2 : ℝ) ≤ -160 := by exact_mod_cast h2
        have hr3 : (c_q.2.2 : ℝ) + (n_q.2.2 : ℝ) ≤ -320 := by exact_mod_cast h3
        have hz_le : (smoothCornerRound frame10BlueVtVerts ε₀ φ) 2 ≤ -(5 / 128 : ℝ) := by
          rw [hCoordEq 2]
          simp only [q4096ToR3, BraidClosure.mkR3]
          dsimp
          nlinarith
        have h_norm2 : |(smoothCornerRound frame10BlueVtVerts ε₀ φ - y) 2| ≤
            ‖smoothCornerRound frame10BlueVtVerts ε₀ φ - y‖ :=
          PiLp.norm_apply_le (smoothCornerRound frame10BlueVtVerts ε₀ φ - y) 2
        have h_sub2 : (smoothCornerRound frame10BlueVtVerts ε₀ φ - y) 2 =
            (smoothCornerRound frame10BlueVtVerts ε₀ φ) 2 - y 2 := rfl
        rw [h_sub2] at h_norm2
        have h_neg_le := neg_le_abs ((smoothCornerRound frame10BlueVtVerts ε₀ φ) 2 - y 2)
        linarith
      · 
        have hr1 : (p_q.1 : ℝ) + (c_q.1 : ℝ) ≤ -7424 := by exact_mod_cast h1
        have hr2 : (c_q.1 : ℝ) ≤ -3712 := by exact_mod_cast h2
        have hr3 : (c_q.1 : ℝ) + (n_q.1 : ℝ) ≤ -7424 := by exact_mod_cast h3
        have hx0_le : (smoothCornerRound frame10BlueVtVerts ε₀ φ) 0 ≤ -(116 / 128 : ℝ) := by
          rw [hCoordEq 0]
          simp only [q4096ToR3, BraidClosure.mkR3]
          dsimp
          nlinarith
        have h_norm0 : |(smoothCornerRound frame10BlueVtVerts ε₀ φ - y) 0| ≤
            ‖smoothCornerRound frame10BlueVtVerts ε₀ φ - y‖ :=
          PiLp.norm_apply_le (smoothCornerRound frame10BlueVtVerts ε₀ φ - y) 0
        have h_sub0 : (smoothCornerRound frame10BlueVtVerts ε₀ φ - y) 0 =
            (smoothCornerRound frame10BlueVtVerts ε₀ φ) 0 - y 0 := rfl
        rw [h_sub0] at h_norm0
        have h_neg_le := neg_le_abs ((smoothCornerRound frame10BlueVtVerts ε₀ φ) 0 - y 0)
        linarith

  
  have hConj2 : ∀ x ∈ eqRibbonThickBox gx gy,
      0 < inner ℝ (x - q4096ToR3 (-2470, -896, 0)) (BraidClosure.mkR3 (4 / 5) (3 / 5) 0) →
      x ∉ rbgTorus3 ∪ Set.range B_vt.curve := by
    intro x hx_box h_pos hx_mem
    rcases hx_mem with hx_tor | ⟨θ, hθ_eq⟩
    · exact Set.disjoint_left.mp hDisj hx_box hx_tor
    · have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      let m : ℤ := Int.floor ((θ + Real.pi / 28) / (2 * Real.pi))
      let φ : ℝ := θ - (m : ℝ) * (2 * Real.pi)
      have hPer : Function.Periodic B_vt.curve (2 * Real.pi) := B_vt.periodic
      have hφ_eq : B_vt.curve φ = x := by
        rw [hPer.sub_int_mul_eq m, hθ_eq]
      have hm_le : (m : ℝ) ≤ (θ + Real.pi / 28) / (2 * Real.pi) := Int.floor_le _
      have hm_lt : (θ + Real.pi / 28) / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have hmul_le : (m : ℝ) * (2 * Real.pi) ≤ θ + Real.pi / 28 := (le_div_iff₀ h2pi_pos).mp hm_le
      have hmul_lt : θ + Real.pi / 28 < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hm_lt
      have hφ_lo : -(Real.pi / 28) ≤ φ := by dsimp [φ]; linarith
      have hφ_hi : φ < 2 * Real.pi - Real.pi / 28 := by dsimp [φ]; linarith
      by_cases hφ_ge : Real.pi / 28 ≤ φ
      · have h_sep := hConj1 φ ⟨hφ_ge, le_of_lt hφ_hi⟩ x hx_box
        rw [hφ_eq, sub_self, norm_zero] at h_sep
        linarith
      · have hφ_lt : φ < Real.pi / 28 := not_le.mp hφ_ge
        set s : ℝ := 28 * φ / (2 * Real.pi)
        have hs_lo : -(1 / 2 : ℝ) ≤ s := by
          dsimp [s]; rw [le_div_iff₀ h2pi_pos]; linarith
        have hs_hi : s < 1 / 2 := by
          dsimp [s]; rw [div_lt_iff₀ h2pi_pos]; linarith
        have hk0 : Int.floor (s + 1 / 2) = 0 := by
          rw [Int.floor_eq_iff]
          exact ⟨by norm_num; linarith, by norm_num; linarith⟩
        have hIdx0 : ((Int.floor (s + 1 / 2)) % (28 : ℤ)).toNat = 0 := by
          rw [hk0]; decide
        have hCol := hCollar0 φ hIdx0
        rw [hBvt] at hφ_eq
        change smoothCornerRound frame10BlueVtVerts ε₀ φ = x at hφ_eq
        rw [hφ_eq] at hCol
        set u : ℝ := s - ((Int.floor (s + 1 / 2) : ℤ) : ℝ)
        have hx_sub : x - q4096ToR3 (-2470, -896, 0) = u • q4096ToR3 (3, -4, 320) := by
          rw [hCol, add_sub_cancel_left]
        rw [hx_sub] at h_pos
        have h_inner_zero : inner ℝ (u • q4096ToR3 (3, -4, 320)) (BraidClosure.mkR3 (4 / 5) (3 / 5) 0) = 0 := by
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp [RCLike.inner_apply, q4096ToR3, BraidClosure.mkR3]
          ring
        linarith

  exact ⟨hConj1, hConj2⟩

