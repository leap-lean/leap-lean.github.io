import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part24
import Submission.TraceSibling.Part26

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem slide2_round_planar_loop_ccw_actenv (r_tube : ℝ) (K_std B_rot : Knot)
    (hr_pos : 0 < r_tube)
    (hr_le : r_tube ≤ 1 / 4096)
    (hSpec : s2RndReparamSpec r_tube)
    (hK_std : K_std.curve = slide2StdCurve r_tube)
    (hB_rot : B_rot.curve = smoothCornerRound slide2AfterRotVerts (1 / 1024 : ℝ))
    (hRefl : ∀ t : ℝ, ∀ θ ∈ Set.Icc (13 * Real.pi / 16) (27 * Real.pi / 16),
      s2RndFamily r_tube K_std B_rot t (5 * Real.pi / 2 - θ) =
        s2RndReflectY (s2RndFamily r_tube K_std B_rot t θ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let P := s2RndFamily r_tube K_std B_rot t
      (∀ θ ∈ Set.Icc (13 * Real.pi / 16) (27 * Real.pi / 16), deriv P θ ≠ 0) ∧
      Set.InjOn P (Set.Icc (13 * Real.pi / 16) (27 * Real.pi / 16)) ∧
      (∀ θ ∈ Set.Icc (13 * Real.pi / 16) (27 * Real.pi / 16),
        P θ ∈ s2RndActEnv r_tube ∧ (P θ) 2 = 0) :=
by
  
  rcases hSpec with ⟨hSpecA, hSpecB, hSpecC, hSpecD⟩
  rcases hSpecA with ⟨hAbs_even, hAbs_of_ge, hAbs_ge_abs, hAbs_le_eps, hAbs_deriv⟩
  rcases hSpecB with
    ⟨hChi_smooth, hUStd_smooth, _, _, hChi_one, _, _, _, _, _, _, _, _,
      hUV_pos_half, hUStd_bds, _, _, hUV_q1⟩
  rcases hSpecC with ⟨_, hSig_smooth, hSig_props⟩
  rcases hSpecD with
    ⟨hS47_smooth, hS47_deriv, _, _, _, _, _, _,
      hS47_13pi16, hS47_5pi4, hS47_mneck, hS47_17pi16, hCLoop_mem, hS47_loop_eq⟩
  have hr_le256 : r_tube ≤ 1 / 256 := by linarith
  obtain ⟨hSig0, hSigPi4, _, hSigAff0, _, hSigIcc⟩ := hSig_props r_tube hr_pos hr_le256
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi_gt : (31415 / 10000 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d4
    norm_num at h ⊢
    exact h
  have hpi_lt : Real.pi < (31416 / 10000 : ℝ) := by
    have h := Real.pi_lt_d4
    norm_num at h ⊢
    exact h

  
  
  
  have hRectGe : ∀ (x y x0 x1 y0 y1 α β M : ℝ),
      x0 ≤ x → x ≤ x1 → y0 ≤ y → y ≤ y1 →
      M ≤ α * x0 + β * y0 → M ≤ α * x0 + β * y1 →
      M ≤ α * x1 + β * y0 → M ≤ α * x1 + β * y1 →
      M ≤ α * x + β * y := by
    intro x y x0 x1 y0 y1 α β M hx0 hx1 hy0 hy1 h00 h01 h10 h11
    by_cases hα : 0 ≤ α <;> by_cases hβ : 0 ≤ β <;> nlinarith

  have hRectGt0 : ∀ (x y x0 x1 y0 y1 α β : ℝ),
      x0 ≤ x → x ≤ x1 → y0 ≤ y → y ≤ y1 →
      0 < α * x0 + β * y0 → 0 < α * x0 + β * y1 →
      0 < α * x1 + β * y0 → 0 < α * x1 + β * y1 →
      0 < α * x + β * y := by
    intro x y x0 x1 y0 y1 α β hx0 hx1 hy0 hy1 h00 h01 h10 h11
    by_cases hα : 0 ≤ α <;> by_cases hβ : 0 ≤ β <;> nlinarith

  have hFloorLe : ∀ (x : ℝ) (z : ℤ), x < (z : ℝ) + 1 → Int.floor x ≤ z := by
    intro x z hx
    have h1 : (Int.floor x : ℝ) ≤ x := Int.floor_le x
    have h2 : (Int.floor x : ℝ) < ((z + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h3 : Int.floor x < z + 1 := Int.cast_lt.mp h2
    omega

  have hFloorZero : ∀ w : ℝ, 0 ≤ w → w < 2 * Real.pi → Int.floor (w / (2 * Real.pi)) = 0 := by
    intro w hw0 hw2
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [Int.floor_eq_iff]; push_cast; rw [zero_add]
    exact ⟨div_nonneg hw0 (le_of_lt h2pi), (div_lt_one h2pi).mpr hw2⟩

  have hConvBounds : ∀ (lam a b lo hi : ℝ),
      0 ≤ lam → lam ≤ 1 → lo ≤ a → a ≤ hi → lo ≤ b → b ≤ hi →
      lo ≤ (1 - lam) * a + lam * b ∧ (1 - lam) * a + lam * b ≤ hi := by
    intro lam a b lo hi h0 h1 ha0 ha1 hb0 hb1
    have c1 : (1 - lam) * lo ≤ (1 - lam) * a := mul_le_mul_of_nonneg_left ha0 (by linarith)
    have c2 : lam * lo ≤ lam * b := mul_le_mul_of_nonneg_left hb0 h0
    have c3 : (1 - lam) * a ≤ (1 - lam) * hi := mul_le_mul_of_nonneg_left ha1 (by linarith)
    have c4 : lam * b ≤ lam * hi := mul_le_mul_of_nonneg_left hb1 h0
    exact ⟨by linarith, by linarith⟩

  have hConvPos : ∀ (lam a b : ℝ),
      0 ≤ lam → lam ≤ 1 → 0 < a → 0 < b → 0 < (1 - lam) * a + lam * b := by
    intro lam a b h0 h1 ha hb
    by_cases h : lam ≤ 1 / 2
    · have p1 : (1 / 2 : ℝ) * a ≤ (1 - lam) * a :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt ha)
      have p2 : 0 ≤ lam * b := mul_nonneg h0 (le_of_lt hb)
      linarith
    · have h' : 1 / 2 < lam := not_le.mp h
      have p1 : 0 ≤ (1 - lam) * a := mul_nonneg (by linarith) (le_of_lt ha)
      have p2 : (1 / 2 : ℝ) * b ≤ lam * b :=
        mul_le_mul_of_nonneg_right (le_of_lt h') (le_of_lt hb)
      linarith

  have hQuadPos : ∀ (lam A B C : ℝ),
      0 ≤ lam → lam ≤ 1 → 0 < A → 0 < B → 0 < C →
      0 < (1 - lam) ^ 2 * A + (1 - lam) * lam * B + lam ^ 2 * C := by
    intro lam A B C h0 h1 hA hB hC
    have pB : 0 ≤ (1 - lam) * lam * B := mul_nonneg (mul_nonneg (by linarith) h0) (le_of_lt hB)
    by_cases h : lam ≤ 1 / 2
    · have hsq : (1 / 4 : ℝ) ≤ (1 - lam) ^ 2 := by
        calc (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2) := by norm_num
          _ ≤ (1 - lam) * (1 - lam) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
          _ = (1 - lam) ^ 2 := by ring
      have pA : (1 / 4 : ℝ) * A ≤ (1 - lam) ^ 2 * A :=
        mul_le_mul_of_nonneg_right hsq (le_of_lt hA)
      have pC : 0 ≤ lam ^ 2 * C := mul_nonneg (sq_nonneg _) (le_of_lt hC)
      linarith
    · have h' : 1 / 2 < lam := not_le.mp h
      have hsq : (1 / 4 : ℝ) ≤ lam ^ 2 := by
        calc (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2) := by norm_num
          _ ≤ lam * lam := mul_le_mul (le_of_lt h') (le_of_lt h') (by norm_num) h0
          _ = lam ^ 2 := by ring
      have pA : 0 ≤ (1 - lam) ^ 2 * A := mul_nonneg (sq_nonneg _) (le_of_lt hA)
      have pC : (1 / 4 : ℝ) * C ≤ lam ^ 2 * C :=
        mul_le_mul_of_nonneg_right hsq (le_of_lt hC)
      linarith

  have hBary3Ge : ∀ (w1 w2 w3 M a1 a2 a3 : ℝ),
      0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → w1 + w2 + w3 = 1 →
      M ≤ a1 → M ≤ a2 → M ≤ a3 →
      M ≤ w1 * a1 + w2 * a2 + w3 * a3 := by
    intro w1 w2 w3 M a1 a2 a3 hw1 hw2 hw3 hw ha1 ha2 ha3
    have p1 : w1 * M ≤ w1 * a1 := mul_le_mul_of_nonneg_left ha1 hw1
    have p2 : w2 * M ≤ w2 * a2 := mul_le_mul_of_nonneg_left ha2 hw2
    have p3 : w3 * M ≤ w3 * a3 := mul_le_mul_of_nonneg_left ha3 hw3
    have hId : w1 * M + w2 * M + w3 * M = (w1 + w2 + w3) * M := by ring
    rw [hw, one_mul] at hId
    linarith

  have hBary3Pos : ∀ (w1 w2 w3 a1 a2 a3 : ℝ),
      0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → w1 + w2 + w3 = 1 →
      0 < a1 → 0 < a2 → 0 < a3 →
      0 < w1 * a1 + w2 * a2 + w3 * a3 := by
    intro w1 w2 w3 a1 a2 a3 hw1 hw2 hw3 hw ha1 ha2 ha3
    let m0 := min a1 (min a2 a3)
    have hm0 : 0 < m0 := lt_min ha1 (lt_min ha2 ha3)
    have hge := hBary3Ge w1 w2 w3 m0 a1 a2 a3 hw1 hw2 hw3 hw
      (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))
    exact lt_of_lt_of_le hm0 hge

  have hLagrangeBound : ∀ (Nx Ny M xr yr : ℝ),
      0 < Nx ^ 2 + Ny ^ 2 → 0 < M →
      107 * (Nx ^ 2 + Ny ^ 2) * (65536 : ℝ) ^ 2 ≤ 200 * M ^ 2 →
      M / 65536 ≤ Nx * xr + Ny * yr →
      107 / 200 ≤ xr ^ 2 + yr ^ 2 := by
    intro Nx Ny M xr yr hN hM hLag hProj
    have hLagId : (Nx ^ 2 + Ny ^ 2) * (xr ^ 2 + yr ^ 2) =
        (Nx * xr + Ny * yr) ^ 2 + (Nx * yr - Ny * xr) ^ 2 := by ring
    have hSq1 : (M / 65536) ^ 2 ≤ (Nx * xr + Ny * yr) ^ 2 := by
      have hm_nn : 0 ≤ M / 65536 := by positivity
      calc (M / 65536) ^ 2 = (M / 65536) * (M / 65536) := by ring
        _ ≤ (Nx * xr + Ny * yr) * (Nx * xr + Ny * yr) :=
          mul_le_mul hProj hProj hm_nn (le_trans hm_nn hProj)
        _ = (Nx * xr + Ny * yr) ^ 2 := by ring
    have hSq2 : 0 ≤ (Nx * yr - Ny * xr) ^ 2 := sq_nonneg _
    have hComb : (Nx ^ 2 + Ny ^ 2) * (107 / 200) ≤ (Nx ^ 2 + Ny ^ 2) * (xr ^ 2 + yr ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hComb hN

  have hBary3SqBound : ∀ (w1 w2 w3 x1 y1 x2 y2 x3 y3 B : ℝ),
      0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → w1 + w2 + w3 = 1 →
      x1 ^ 2 + y1 ^ 2 ≤ B → x2 ^ 2 + y2 ^ 2 ≤ B → x3 ^ 2 + y3 ^ 2 ≤ B →
      (w1 * x1 + w2 * x2 + w3 * x3) ^ 2 + (w1 * y1 + w2 * y2 + w3 * y3) ^ 2 ≤ B := by
    intro w1 w2 w3 x1 y1 x2 y2 x3 y3 B hw1 hw2 hw3 hw hb1 hb2 hb3
    have hJen : ∀ a b c : ℝ, (w1 * a + w2 * b + w3 * c) ^ 2 ≤ w1 * a ^ 2 + w2 * b ^ 2 + w3 * c ^ 2 := by
      intro a b c
      have hDiff : (w1 + w2 + w3) * (w1 * a ^ 2 + w2 * b ^ 2 + w3 * c ^ 2) -
          (w1 * a + w2 * b + w3 * c) ^ 2 =
          w1 * w2 * (a - b) ^ 2 + w2 * w3 * (b - c) ^ 2 + w3 * w1 * (c - a) ^ 2 := by ring
      have hnn : 0 ≤ w1 * w2 * (a - b) ^ 2 + w2 * w3 * (b - c) ^ 2 + w3 * w1 * (c - a) ^ 2 := by
        positivity
      rw [hw, one_mul] at hDiff; linarith
    have hx := hJen x1 x2 x3
    have hy := hJen y1 y2 y3
    have p1 : w1 * (x1 ^ 2 + y1 ^ 2) ≤ w1 * B := mul_le_mul_of_nonneg_left hb1 hw1
    have p2 : w2 * (x2 ^ 2 + y2 ^ 2) ≤ w2 * B := mul_le_mul_of_nonneg_left hb2 hw2
    have p3 : w3 * (x3 ^ 2 + y3 ^ 2) ≤ w3 * B := mul_le_mul_of_nonneg_left hb3 hw3
    have hId : w1 * B + w2 * B + w3 * B = (w1 + w2 + w3) * B := by ring
    rw [hw, one_mul] at hId
    linarith

  have hNeckShell : ∀ (x y : ℝ),
      47 / 64 ≤ x → x ≤ 3 / 4 → 0 < y → y ≤ 2 / 64 →
      (87 / 128 : ℝ) ^ 2 ≤ x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 ≤ (55 / 64 : ℝ) ^ 2 := by
    intro x y hx0 hx1 hy0 hy1
    have hx_lo : (47 / 64 : ℝ) ^ 2 ≤ x ^ 2 := by
      calc (47 / 64 : ℝ) ^ 2 = (47 / 64 : ℝ) * (47 / 64) := by ring
        _ ≤ x * x := mul_le_mul hx0 hx0 (by norm_num) (by linarith)
        _ = x ^ 2 := by ring
    have hx_hi : x ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      calc x ^ 2 = x * x := by ring
        _ ≤ (3 / 4 : ℝ) * (3 / 4) := mul_le_mul hx1 hx1 (by linarith) (by norm_num)
        _ = (3 / 4 : ℝ) ^ 2 := by ring
    have hy_lo : 0 ≤ y ^ 2 := sq_nonneg y
    have hy_hi : y ^ 2 ≤ (2 / 64 : ℝ) ^ 2 := by
      calc y ^ 2 = y * y := by ring
        _ ≤ (2 / 64 : ℝ) * (2 / 64) := mul_le_mul hy1 hy1 (le_of_lt hy0) (by norm_num)
        _ = (2 / 64 : ℝ) ^ 2 := by ring
    exact ⟨by linarith, by linarith⟩

  have hShellQuad : ∀ (lam xs ys xr yr : ℝ),
      0 ≤ lam → lam ≤ 1 →
      14 / 25 ≤ xs ^ 2 + ys ^ 2 → xs ^ 2 + ys ^ 2 ≤ 57 / 100 →
      19 / 50 ≤ xs * xr + ys * yr →
      107 / 200 ≤ xr ^ 2 + yr ^ 2 → xr ^ 2 + yr ^ 2 ≤ 57 / 100 →
      (87 / 128 : ℝ) ^ 2 ≤ ((1 - lam) * xs + lam * xr) ^ 2 + ((1 - lam) * ys + lam * yr) ^ 2 ∧
      ((1 - lam) * xs + lam * xr) ^ 2 + ((1 - lam) * ys + lam * yr) ^ 2 ≤ (55 / 64 : ℝ) ^ 2 := by
    intro lam xs ys xr yr h0 h1 hAs hAh hB hCs hCh
    constructor
    · have hId : ((1 - lam) * xs + lam * xr) ^ 2 + ((1 - lam) * ys + lam * yr) ^ 2 =
          (1 - lam) ^ 2 * (xs ^ 2 + ys ^ 2) + 2 * ((1 - lam) * lam) * (xs * xr + ys * yr) +
          lam ^ 2 * (xr ^ 2 + yr ^ 2) := by ring
      have hComp : (1 - lam) ^ 2 * (14 / 25 : ℝ) + 2 * ((1 - lam) * lam) * (19 / 50) +
          lam ^ 2 * (107 / 200) - (87 / 128 : ℝ) ^ 2 =
          (67 * lam - 36) ^ 2 / 13400 + 35909 / 27443200 := by ring
      have t1 : (1 - lam) ^ 2 * (14 / 25) ≤ (1 - lam) ^ 2 * (xs ^ 2 + ys ^ 2) :=
        mul_le_mul_of_nonneg_left hAs (sq_nonneg _)
      have t2 : 2 * ((1 - lam) * lam) * (19 / 50) ≤ 2 * ((1 - lam) * lam) * (xs * xr + ys * yr) :=
        mul_le_mul_of_nonneg_left hB (mul_nonneg (by norm_num) (mul_nonneg (by linarith) h0))
      have t3 : lam ^ 2 * (107 / 200) ≤ lam ^ 2 * (xr ^ 2 + yr ^ 2) :=
        mul_le_mul_of_nonneg_left hCs (sq_nonneg _)
      have hSq : 0 ≤ (67 * lam - 36) ^ 2 / 13400 := by positivity
      linarith
    · have hId : ((1 - lam) + lam) * ((1 - lam) * (xs ^ 2 + ys ^ 2) + lam * (xr ^ 2 + yr ^ 2)) -
          (((1 - lam) * xs + lam * xr) ^ 2 + ((1 - lam) * ys + lam * yr) ^ 2) =
          (1 - lam) * lam * ((xs - xr) ^ 2 + (ys - yr) ^ 2) := by ring
      have h1_sum : (1 - lam) + lam = 1 := by ring
      rw [h1_sum, one_mul] at hId
      have hDiff : 0 ≤ (1 - lam) * lam * ((xs - xr) ^ 2 + (ys - yr) ^ 2) :=
        mul_nonneg (mul_nonneg (by linarith) h0) (by positivity)
      have u1 : (1 - lam) * (xs ^ 2 + ys ^ 2) ≤ (1 - lam) * (57 / 100) :=
        mul_le_mul_of_nonneg_left hAh (by linarith)
      have u2 : lam * (xr ^ 2 + yr ^ 2) ≤ lam * (57 / 100) :=
        mul_le_mul_of_nonneg_left hCh h0
      linarith

  let e0 : R3 := BraidClosure.mkR3 1 0 0
  let e1 : R3 := BraidClosure.mkR3 0 1 0
  let e2 : R3 := BraidClosure.mkR3 0 0 1
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hMk_basis : ∀ x y z : ℝ, BraidClosure.mkR3 x y z = x • e0 + y • e1 + z • e2 := by
    intro x y z
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [e0, e1, e2, BraidClosure.mkR3]
  have hHasDerivMk : ∀ (f0 f1 f2 : ℝ → ℝ) (v0 v1 v2 u : ℝ),
      HasDerivAt f0 v0 u → HasDerivAt f1 v1 u → HasDerivAt f2 v2 u →
      HasDerivAt (fun w => BraidClosure.mkR3 (f0 w) (f1 w) (f2 w))
        (BraidClosure.mkR3 v0 v1 v2) u := by
    intro f0 f1 f2 v0 v1 v2 u d0 d1 d2
    have heq : (fun w => BraidClosure.mkR3 (f0 w) (f1 w) (f2 w)) =
        (fun w => f0 w • e0 + f1 w • e1 + f2 w • e2) := by
      funext w; exact hMk_basis (f0 w) (f1 w) (f2 w)
    rw [heq, hMk_basis v0 v1 v2]
    exact ((d0.smul_const e0).add (d1.smul_const e1)).add (d2.smul_const e2)
  have hHasDerivCoord : ∀ (f : ℝ → R3) (v : R3) (u : ℝ) (i : Fin 3),
      HasDerivAt f v u → HasDerivAt (fun w => (f w) i) (v i) u := by
    intro f v u i hf
    exact HasFDerivAt.comp_hasDerivAt u (inscribedProjR3 i).hasFDerivAt hf
  have hDerivIcc : ∀ (f g g' : ℝ → R3) (a b : ℝ),
      Differentiable ℝ f → a < b →
      (∀ x ∈ Set.Icc a b, f x = g x) →
      (∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) →
      ∀ x ∈ Set.Icc a b, deriv f x = g' x := by
    intro f g g' a b hf hab heq hd x hx
    have hu : UniqueDiffWithinAt ℝ (Set.Icc a b) x := uniqueDiffOn_Icc hab x hx
    have hgw : HasDerivWithinAt f (g' x) (Set.Icc a b) x :=
      (hd x hx).hasDerivWithinAt.congr (fun y hy => heq y hy) (heq x hx)
    exact ((hf x).derivWithin hu).symm.trans (hgw.derivWithin hu)
  have hDerivIccR : ∀ (f g g' : ℝ → ℝ) (a b : ℝ),
      Differentiable ℝ f → a < b →
      (∀ x ∈ Set.Icc a b, f x = g x) →
      (∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) →
      ∀ x ∈ Set.Icc a b, deriv f x = g' x := by
    intro f g g' a b hf hab heq hd x hx
    have hu : UniqueDiffWithinAt ℝ (Set.Icc a b) x := uniqueDiffOn_Icc hab x hx
    have hgw : HasDerivWithinAt f (g' x) (Set.Icc a b) x :=
      (hd x hx).hasDerivWithinAt.congr (fun y hy => heq y hy) (heq x hx)
    exact ((hf x).derivWithin hu).symm.trans (hgw.derivWithin hu)
  have hSymmBounds : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    constructor <;> linarith
  have hEpsVal : s2RndEps = 1 / 1024 := rfl

  
  
  
  let γ_rot : ℝ → R3 := fun s => B_rot.curve ((2 * Real.pi / 47) * s)
  have hγ_rot_smooth : ContDiff ℝ (⊤ : ℕ∞) γ_rot :=
    B_rot.smooth.comp (contDiff_const.mul contDiff_id)
  have hγ_rot_diff : Differentiable ℝ γ_rot :=
    hγ_rot_smooth.differentiable (by decide)

  obtain ⟨qLoopF, rotV, hqLoop0, hqLoop1, hRotV_loop, hRotSeg, hRotCorner, hRotZ, hRotY, hWinCert⟩ :
      ∃ (qLoopF : ℕ → ℤ × ℤ) (rotV : ℕ → R3),
        qLoopF 0 = (48, 1) ∧
        qLoopF 1 = (44, 19) ∧
        (∀ m : ℕ, 30 ≤ m → m ≤ 39 →
          rotV m = BraidClosure.mkR3
            (((qLoopF (m - 30)).1 : ℝ) / 64) (((qLoopF (m - 30)).2 : ℝ) / 64) 0) ∧
        (∀ s ∈ Set.Icc (30 + s2RndEps) (30 + 1 / 2),
          γ_rot s = BraidClosure.mkR3 ((48 - 4 * (s - 30)) / 64) ((1 + 18 * (s - 30)) / 64) 0 ∧
          deriv γ_rot s = BraidClosure.mkR3 (-4 / 64) (18 / 64) 0) ∧
        (∀ k : ℕ, 31 ≤ k → k ≤ 38 →
          ∀ s ∈ Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2),
            let u := s - (k : ℝ)
            let d_in := rotV k - rotV (k - 1)
            let d_out := rotV (k + 1) - rotV k
            let τ := symmStep ((u + s2RndEps) / (2 * s2RndEps))
            γ_rot s = rotV k + (u / 2) • (d_in + d_out) + (smoothAbs s2RndEps u / 2) • (d_out - d_in) ∧
            deriv γ_rot s = (1 - τ) • d_in + τ • d_out) ∧
        (∀ s ∈ Set.Icc (30 + s2RndEps) 38, (γ_rot s) 2 = 0 ∧ (deriv γ_rot s) 2 = 0) ∧
        (∀ s ∈ Set.Ico (30 + s2RndEps) 38, 0 < (γ_rot s) 1) ∧
        (∃ (cLoF cHiF sLoF sHiF : ℕ → ℤ),
          (∀ m : ℕ, m ≤ 12 →
            (cLoF m : ℝ) / 4000 ≤ Real.cos ((m : ℝ) * Real.pi / 12) ∧
            Real.cos ((m : ℝ) * Real.pi / 12) ≤ (cHiF m : ℝ) / 4000 ∧
            (sLoF m : ℝ) / 4000 ≤ Real.sin ((m : ℝ) * Real.pi / 12) ∧
            Real.sin ((m : ℝ) * Real.pi / 12) ≤ (sHiF m : ℝ) / 4000 ∧
            0 ≤ sLoF m) ∧
          (∀ j : ℕ, j < 16 →
            ∃ (mlo mhi : ℕ) (X_lo X_hi Y_lo Y_hi : ℤ) (P1 P2 P3 d1 d2 N : ℤ × ℤ),
              mlo ≤ mhi ∧ mhi ≤ 12 ∧
              (mlo = 0 ∨ 6 * (16 - (j : ℤ)) * 100000000 ≤ (12 - (mlo : ℤ)) * 25358 * 31415) ∧
              (mhi = 12 ∨ (12 - (mhi : ℤ)) * 25363 * 31416 ≤ 6 * (15 - (j : ℤ)) * 100000000) ∧
              X_lo = min (1535 * cLoF mhi) (1536 * cLoF mhi) ∧
              X_hi = max (1535 * cHiF mlo) (1536 * cHiF mlo) ∧
              (let syPair : ℤ × ℤ :=
                 if mhi ≤ 6 then (sLoF mlo, sHiF mhi)
                 else if 6 ≤ mlo then (sLoF mhi, sHiF mlo)
                 else (min (sLoF mlo) (sLoF mhi), 4000)
               Y_lo = 1535 * syPair.1 ∧ Y_hi = 1536 * syPair.2) ∧
              ((j = 0 ∧
                  P1 = (1024 * (qLoopF 0).1, 1024 * (qLoopF 0).2) ∧
                  P2 = (512 * ((qLoopF 0).1 + (qLoopF 1).1), 512 * ((qLoopF 0).2 + (qLoopF 1).2)) ∧
                  P3 = P2 ∧
                  d1 = ((qLoopF 1).1 - (qLoopF 0).1, (qLoopF 1).2 - (qLoopF 0).2) ∧
                  d2 = d1) ∨
               (j ≠ 0 ∧ j % 2 = 1 ∧
                  let idx := (j + 1) / 2
                  P1 = (512 * ((qLoopF (idx - 1)).1 + (qLoopF idx).1),
                        512 * ((qLoopF (idx - 1)).2 + (qLoopF idx).2)) ∧
                  P2 = (1024 * (qLoopF idx).1, 1024 * (qLoopF idx).2) ∧
                  P3 = (1023 * (qLoopF idx).1 + (qLoopF (idx + 1)).1,
                        1023 * (qLoopF idx).2 + (qLoopF (idx + 1)).2) ∧
                  d1 = ((qLoopF idx).1 - (qLoopF (idx - 1)).1, (qLoopF idx).2 - (qLoopF (idx - 1)).2) ∧
                  d2 = ((qLoopF (idx + 1)).1 - (qLoopF idx).1, (qLoopF (idx + 1)).2 - (qLoopF idx).2)) ∨
               (j ≠ 0 ∧ j % 2 ≠ 1 ∧
                  let idx := j / 2
                  P1 = (1023 * (qLoopF idx).1 + (qLoopF (idx - 1)).1,
                        1023 * (qLoopF idx).2 + (qLoopF (idx - 1)).2) ∧
                  P2 = (1024 * (qLoopF idx).1, 1024 * (qLoopF idx).2) ∧
                  P3 = (512 * ((qLoopF idx).1 + (qLoopF (idx + 1)).1),
                        512 * ((qLoopF idx).2 + (qLoopF (idx + 1)).2)) ∧
                  d1 = ((qLoopF idx).1 - (qLoopF (idx - 1)).1, (qLoopF idx).2 - (qLoopF (idx - 1)).2) ∧
                  d2 = ((qLoopF (idx + 1)).1 - (qLoopF idx).1, (qLoopF (idx + 1)).2 - (qLoopF idx).2))) ∧
              (let M_proj : ℤ :=
                 min (N.1 * P1.1 + N.2 * P1.2)
                   (min (N.1 * P2.1 + N.2 * P2.2) (N.1 * P3.1 + N.2 * P3.2))
               0 < N.1 * N.1 + N.2 * N.2 ∧
               0 < M_proj ∧
               107 * (N.1 * N.1 + N.2 * N.2) * 4294967296 ≤ 200 * M_proj * M_proj ∧
               (100 * (P1.1 * P1.1 + P1.2 * P1.2) ≤ 57 * 4294967296 ∧
                100 * (P2.1 * P2.1 + P2.2 * P2.2) ≤ 57 * 4294967296 ∧
                100 * (P3.1 * P3.1 + P3.2 * P3.2) ≤ 57 * 4294967296) ∧
               ((19 * 8192000 * 65536 ≤ 50 * (X_lo * P1.1 + Y_lo * P1.2) ∧
                 19 * 8192000 * 65536 ≤ 50 * (X_lo * P2.1 + Y_lo * P2.2) ∧
                 19 * 8192000 * 65536 ≤ 50 * (X_lo * P3.1 + Y_lo * P3.2)) ∧
                (19 * 8192000 * 65536 ≤ 50 * (X_lo * P1.1 + Y_hi * P1.2) ∧
                 19 * 8192000 * 65536 ≤ 50 * (X_lo * P2.1 + Y_hi * P2.2) ∧
                 19 * 8192000 * 65536 ≤ 50 * (X_lo * P3.1 + Y_hi * P3.2)) ∧
                (19 * 8192000 * 65536 ≤ 50 * (X_hi * P1.1 + Y_lo * P1.2) ∧
                 19 * 8192000 * 65536 ≤ 50 * (X_hi * P2.1 + Y_lo * P2.2) ∧
                 19 * 8192000 * 65536 ≤ 50 * (X_hi * P3.1 + Y_lo * P3.2)) ∧
                (19 * 8192000 * 65536 ≤ 50 * (X_hi * P1.1 + Y_hi * P1.2) ∧
                 19 * 8192000 * 65536 ≤ 50 * (X_hi * P2.1 + Y_hi * P2.2) ∧
                 19 * 8192000 * 65536 ≤ 50 * (X_hi * P3.1 + Y_hi * P3.2))) ∧
               ((0 < X_lo * d1.2 - Y_lo * d1.1 ∧ 0 < X_lo * d2.2 - Y_lo * d2.1) ∧
                (0 < X_lo * d1.2 - Y_hi * d1.1 ∧ 0 < X_lo * d2.2 - Y_hi * d2.1) ∧
                (0 < X_hi * d1.2 - Y_lo * d1.1 ∧ 0 < X_hi * d2.2 - Y_lo * d2.1) ∧
                (0 < X_hi * d1.2 - Y_hi * d1.1 ∧ 0 < X_hi * d2.2 - Y_hi * d2.1)) ∧
               ((0 < P1.1 * d1.2 - P1.2 * d1.1 ∧ 0 < P1.1 * d2.2 - P1.2 * d2.1) ∧
                (0 < P2.1 * d1.2 - P2.2 * d1.1 ∧ 0 < P2.1 * d2.2 - P2.2 * d2.1) ∧
                (0 < P3.1 * d1.2 - P3.2 * d1.1 ∧ 0 < P3.1 * d2.2 - P3.2 * d2.1))))) := by
    let rotQ : List (ℤ × ℤ × ℤ) := b8AfterSlideQ64.drop 35 ++ b8AfterSlideQ64.take 35
    let rotV : ℕ → R3 := fun m => q64ToR3 (rotQ.getD m (0, 0, 0))
    let qLoop : List (ℤ × ℤ) :=
      [(48, 1), (44, 19), (34, 34), (18, 44), (0, 48),
       (-18, 44), (-34, 34), (-44, 19), (-48, 0), (-44, -19)]
    let qLoopF : ℕ → ℤ × ℤ := fun i => qLoop.getD i (0, 0)
    have hRotVerts_eq : slide2AfterRotVerts = rotQ.map q64ToR3 := by
      unfold slide2AfterRotVerts b8AfterSlideVerts
      rw [List.map_append, List.map_drop, List.map_take]
    have hRotQ_len : rotQ.length = 47 := by decide
    have hRotVerts_len : slide2AfterRotVerts.length = 47 := by
      rw [hRotVerts_eq, List.length_map, hRotQ_len]
    have hRotVerts_get : ∀ (m : ℕ) (hm : m < slide2AfterRotVerts.length),
        slide2AfterRotVerts[m]'hm = rotV m := by
      intro m hm
      have hm47 : m < rotQ.length := by rw [hRotVerts_len] at hm; rw [hRotQ_len]; exact hm
      simp only [hRotVerts_eq, List.getElem_map, rotV]
      rw [List.getD_eq_getElem rotQ (0, 0, 0) hm47]
    have hRotV_loop : ∀ m : ℕ, 30 ≤ m → m ≤ 39 →
        rotV m = BraidClosure.mkR3
          (((qLoopF (m - 30)).1 : ℝ) / 64) (((qLoopF (m - 30)).2 : ℝ) / 64) 0 := by
      have hBool :
          ((List.range 10).all (fun i =>
            let q := (b8AfterSlideQ64.drop 35 ++ b8AfterSlideQ64.take 35).getD (30 + i) (0, 0, 0)
            let p := [(48, 1), (44, 19), (34, 34), (18, 44), (0, 48),
                      (-18, 44), (-34, 34), (-44, 19), (-48, 0), (-44, -19)].getD i (0, 0)
            q == (p.1, p.2, (0 : ℤ)))) = true := by decide
      intro m hm1 hm2
      have hi : m - 30 ∈ List.range 10 := List.mem_range.mpr (by omega)
      have h := (List.all_eq_true.mp hBool) (m - 30) hi
      have hm_eq : 30 + (m - 30) = m := by omega
      change ((rotQ.getD (30 + (m - 30)) (0, 0, 0)) ==
        ((qLoopF (m - 30)).1, (qLoopF (m - 30)).2, (0 : ℤ))) = true at h
      rw [hm_eq, beq_iff_eq] at h
      dsimp only [rotV]
      rw [h]
      simp [q64ToR3]

    have hGammaAtFloor : ∀ (m : ℕ) (s : ℝ),
        1 ≤ m → m ≤ 39 → Int.floor (s + 1 / 2) = (m : ℤ) →
        let u := s - (m : ℝ)
        let d_in := rotV m - rotV (m - 1)
        let d_out := rotV (m + 1) - rotV m
        γ_rot s = rotV m + (u / 2) • (d_in + d_out) + (smoothAbs s2RndEps u / 2) • (d_out - d_in) := by
      intro m s hm1 hm2 hfl
      have hLenNe : slide2AfterRotVerts.length ≠ 0 := by rw [hRotVerts_len]; decide
      have hScale : (slide2AfterRotVerts.length : ℝ) * ((2 * Real.pi / 47) * s) / (2 * Real.pi) = s := by
        rw [hRotVerts_len]; push_cast; field_simp
      change B_rot.curve ((2 * Real.pi / 47) * s) = _
      rw [hB_rot]
      unfold smoothCornerRound
      simp only [hLenNe, ↓reduceDIte, hScale, hfl, hRotVerts_get]
      have hidx : (((m : ℤ) % (slide2AfterRotVerts.length : ℤ))).toNat = m := by
        rw [hRotVerts_len]; omega
      have hp : (m + slide2AfterRotVerts.length - 1) % slide2AfterRotVerts.length = m - 1 := by
        rw [hRotVerts_len]; omega
      have hc : m % slide2AfterRotVerts.length = m := by
        rw [hRotVerts_len]; omega
      have hn : (m + 1) % slide2AfterRotVerts.length = m + 1 := by
        rw [hRotVerts_len]; omega
      simp only [hidx, hp, hc, hn, ← hEpsVal, Int.cast_natCast]

    have hAbs_half : smoothAbs s2RndEps (1 / 2) = 1 / 2 ∧ smoothAbs s2RndEps (-(1 / 2)) = 1 / 2 := by
      have h1 : smoothAbs s2RndEps (1 / 2) = 1 / 2 := hAbs_of_ge (1 / 2) (by rw [hEpsVal]; norm_num)
      exact ⟨h1, (hAbs_even (1 / 2)).trans h1⟩

    have hRotCorner : ∀ k : ℕ, 31 ≤ k → k ≤ 38 →
        ∀ s ∈ Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2),
          let u := s - (k : ℝ)
          let d_in := rotV k - rotV (k - 1)
          let d_out := rotV (k + 1) - rotV k
          let τ := symmStep ((u + s2RndEps) / (2 * s2RndEps))
          γ_rot s = rotV k + (u / 2) • (d_in + d_out) + (smoothAbs s2RndEps u / 2) • (d_out - d_in) ∧
          deriv γ_rot s = (1 - τ) • d_in + τ • d_out := by
      intro k hk1 hk2
      let d_in := rotV k - rotV (k - 1)
      let d_out := rotV (k + 1) - rotV k
      let gk : ℝ → R3 := fun w =>
        rotV k + ((w - (k : ℝ)) / 2) • (d_in + d_out) +
          (smoothAbs s2RndEps (w - (k : ℝ)) / 2) • (d_out - d_in)
      let gk' : ℝ → R3 := fun w =>
        let τ := symmStep (((w - (k : ℝ)) + s2RndEps) / (2 * s2RndEps))
        (1 - τ) • d_in + τ • d_out
      have hEqOn : ∀ w ∈ Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2), γ_rot w = gk w := by
        intro w hw
        by_cases hlt : w < (k : ℝ) + 1 / 2
        · have hfl : Int.floor (w + 1 / 2) = (k : ℤ) := by
            rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hw.1]
          exact hGammaAtFloor k w (by omega) (by omega) hfl
        · have hw_eq : w = (k : ℝ) + 1 / 2 := le_antisymm hw.2 (not_lt.mp hlt)
          rw [hw_eq]
          have hfl1 : Int.floor (((k : ℝ) + 1 / 2) + 1 / 2) = ((k + 1 : ℕ) : ℤ) := by
            rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
          have hAt := hGammaAtFloor (k + 1) ((k : ℝ) + 1 / 2) (by omega) (by omega) hfl1
          have hu1 : (k : ℝ) + 1 / 2 - ((k + 1 : ℕ) : ℝ) = -(1 / 2 : ℝ) := by push_cast; ring
          have hu0 : (k : ℝ) + 1 / 2 - (k : ℝ) = (1 / 2 : ℝ) := by ring
          have hkp : k + 1 - 1 = k := by omega
          dsimp only at hAt
          rw [hu1, hAbs_half.2, hkp] at hAt
          dsimp only [gk, d_in, d_out]
          rw [hAt, hu0, hAbs_half.1]
          apply PiLp.ext; intro i; simp; ring
      have hDerOn : ∀ w ∈ Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2), HasDerivAt gk (gk' w) w := by
        intro w _
        have hu_d : HasDerivAt (fun x => x - (k : ℝ)) 1 w := (hasDerivAt_id w).sub_const (k : ℝ)
        have h1 : HasDerivAt (fun x => (x - (k : ℝ)) / 2) (1 / 2 : ℝ) w := hu_d.div_const (2 : ℝ)
        have h2_raw := (hAbs_deriv (w - (k : ℝ))).scomp w hu_d
        have h2 : HasDerivAt (fun x => smoothAbs s2RndEps (x - (k : ℝ)) / 2)
            (((1 : ℝ) • (2 * symmStep (((w - (k : ℝ)) + s2RndEps) / (2 * s2RndEps)) - 1)) / 2) w :=
          h2_raw.div_const (2 : ℝ)
        have hComb : HasDerivAt gk
            ((0 : R3) + (1 / 2 : ℝ) • (d_in + d_out) +
              (((1 : ℝ) • (2 * symmStep (((w - (k : ℝ)) + s2RndEps) / (2 * s2RndEps)) - 1)) / 2) •
                (d_out - d_in)) w :=
          ((hasDerivAt_const w (rotV k)).add (h1.smul_const (d_in + d_out))).add
            (h2.smul_const (d_out - d_in))
        have hVecEq :
            (0 : R3) + (1 / 2 : ℝ) • (d_in + d_out) +
              (((1 : ℝ) • (2 * symmStep (((w - (k : ℝ)) + s2RndEps) / (2 * s2RndEps)) - 1)) / 2) •
                (d_out - d_in) = gk' w := by
          dsimp only [gk']
          apply PiLp.ext; intro i; simp; ring
        rwa [hVecEq] at hComb
      intro s hs
      exact ⟨hEqOn s hs,
        hDerivIcc γ_rot gk gk' ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)
          hγ_rot_diff (by linarith) hEqOn hDerOn s hs⟩

    have hRotSeg : ∀ s ∈ Set.Icc (30 + s2RndEps) (30 + 1 / 2),
        γ_rot s = BraidClosure.mkR3 ((48 - 4 * (s - 30)) / 64) ((1 + 18 * (s - 30)) / 64) 0 ∧
        deriv γ_rot s = BraidClosure.mkR3 (-4 / 64) (18 / 64) 0 := by
      let g0 : ℝ → R3 := fun w =>
        BraidClosure.mkR3 ((48 - 4 * (w - 30)) / 64) ((1 + 18 * (w - 30)) / 64) 0
      let v0 : R3 := BraidClosure.mkR3 (-4 / 64) (18 / 64) 0
      have hv30 : rotV 30 = BraidClosure.mkR3 (48 / 64) (1 / 64) 0 := by
        simpa [qLoopF, qLoop] using hRotV_loop 30 le_rfl (by omega)
      have hv31 : rotV 31 = BraidClosure.mkR3 (44 / 64) (19 / 64) 0 := by
        simpa [qLoopF, qLoop] using hRotV_loop 31 (by omega) (by omega)
      have hEqOn : ∀ w ∈ Set.Icc (30 + s2RndEps) (30 + 1 / 2), γ_rot w = g0 w := by
        intro w hw
        by_cases hlt : w < 30 + 1 / 2
        · have hfl : Int.floor (w + 1 / 2) = (30 : ℤ) := by
            rw [Int.floor_eq_iff]; push_cast; rw [hEpsVal] at hw; constructor <;> linarith [hw.1]
          have hAt := hGammaAtFloor 30 w (by omega) (by omega) hfl
          have hAbs_w : smoothAbs s2RndEps (w - 30) = w - 30 :=
            hAbs_of_ge (w - 30) (by linarith [hw.1])
          dsimp only at hAt
          rw [Nat.cast_ofNat, hAbs_w] at hAt
          have hSimp : rotV 30 + ((w - 30) / 2) • ((rotV 30 - rotV 29) + (rotV 31 - rotV 30)) +
              ((w - 30) / 2) • ((rotV 31 - rotV 30) - (rotV 30 - rotV 29)) =
              rotV 30 + (w - 30) • (rotV 31 - rotV 30) := by
            apply PiLp.ext; intro i; simp; ring
          rw [hAt, hSimp, hv30, hv31]
          apply PiLp.ext; intro i; fin_cases i <;> simp [g0, BraidClosure.mkR3] <;> ring
        · have hw_eq : w = 30 + 1 / 2 := le_antisymm hw.2 (not_lt.mp hlt)
          rw [hw_eq]
          have h31 := (hRotCorner 31 le_rfl (by omega) (30 + 1 / 2)
            ⟨by norm_num, by norm_num⟩).1
          change γ_rot (30 + 1 / 2) = _ at h31
          have hu : (30 + 1 / 2 : ℝ) - ((31 : ℕ) : ℝ) = -(1 / 2 : ℝ) := by norm_num
          rw [hu, hAbs_half.2] at h31
          have hMid : rotV 31 + (-(1 / 2 : ℝ) / 2) • ((rotV 31 - rotV 30) + (rotV 32 - rotV 31)) +
              ((1 / 2 : ℝ) / 2) • ((rotV 32 - rotV 31) - (rotV 31 - rotV 30)) =
              (1 / 2 : ℝ) • (rotV 30 + rotV 31) := by
            apply PiLp.ext; intro i; simp; ring
          rw [h31, hMid, hv30, hv31]
          apply PiLp.ext; intro i; fin_cases i <;> simp [g0, BraidClosure.mkR3] <;> norm_num
      have hDerOn : ∀ w ∈ Set.Icc (30 + s2RndEps) (30 + 1 / 2), HasDerivAt g0 v0 w := by
        intro w _
        have hd0 : HasDerivAt (fun x => (48 - 4 * (x - 30)) / 64) (-4 / 64) w := by
          have h := (((hasDerivAt_id w).sub_const (30 : ℝ)).const_mul (4 : ℝ))
          have h2 := (h.const_sub (48 : ℝ)).div_const (64 : ℝ)
          have hval : -(4 * (1 : ℝ)) / 64 = (-4 / 64 : ℝ) := by norm_num
          rwa [hval] at h2
        have hd1 : HasDerivAt (fun x => (1 + 18 * (x - 30)) / 64) (18 / 64) w := by
          have h2 := ((((hasDerivAt_id w).sub_const (30 : ℝ)).const_mul (18 : ℝ)).add_const (1 : ℝ)).div_const (64 : ℝ)
          have hfn : (fun x : ℝ => (18 * (id x - 30) + 1) / 64) =
              (fun x : ℝ => (1 + 18 * (x - 30)) / 64) := by funext x; dsimp only [id]; ring
          have hval : ((18 : ℝ) * 1) / 64 = (18 / 64 : ℝ) := by norm_num
          rw [hfn, hval] at h2
          exact h2
        exact hHasDerivMk _ _ _ _ _ _ w hd0 hd1 (hasDerivAt_const w 0)
      intro s hs
      exact ⟨hEqOn s hs,
        hDerivIcc γ_rot g0 (fun _ => v0) (30 + s2RndEps) (30 + 1 / 2)
          hγ_rot_diff (by rw [hEpsVal]; norm_num) hEqOn hDerOn s hs⟩

    have hRotV_z0 : ∀ m : ℕ, 30 ≤ m → m ≤ 39 → (rotV m) 2 = 0 := by
      intro m hm1 hm2
      rw [hRotV_loop m hm1 hm2, hMk2]
    have hRotV_y_nonneg : ∀ m : ℕ, 30 ≤ m → m ≤ 38 → 0 ≤ (rotV m) 1 := by
      intro m hm1 hm2
      rw [hRotV_loop m hm1 (by omega), hMk1]
      rcases (show m - 30 = 0 ∨ m - 30 = 1 ∨ m - 30 = 2 ∨ m - 30 = 3 ∨ m - 30 = 4 ∨
          m - 30 = 5 ∨ m - 30 = 6 ∨ m - 30 = 7 ∨ m - 30 = 8 by omega) with
        h | h | h | h | h | h | h | h | h <;> rw [h] <;> simp [qLoopF, qLoop] <;> norm_num
    have hRotV_y_pos : ∀ m : ℕ, 31 ≤ m → m ≤ 37 → (19 / 64 : ℝ) ≤ (rotV m) 1 := by
      intro m hm1 hm2
      rw [hRotV_loop m (by omega) (by omega), hMk1]
      rcases (show m - 30 = 1 ∨ m - 30 = 2 ∨ m - 30 = 3 ∨ m - 30 = 4 ∨
          m - 30 = 5 ∨ m - 30 = 6 ∨ m - 30 = 7 by omega) with
        h | h | h | h | h | h | h <;> rw [h] <;> simp [qLoopF, qLoop] <;> norm_num

    have hRotZ : ∀ s ∈ Set.Icc (30 + s2RndEps) 38,
        (γ_rot s) 2 = 0 ∧ (deriv γ_rot s) 2 = 0 := by
      intro s hs
      by_cases hs0 : s ≤ 30 + 1 / 2
      · obtain ⟨hp, hd⟩ := hRotSeg s ⟨hs.1, hs0⟩
        rw [hp, hd, hMk2]
        exact ⟨rfl, rfl⟩
      · have hs0' : 30 + 1 / 2 < s := not_le.mp hs0
        let k : ℕ := min 38 (Int.floor (s + 1 / 2)).toNat
        have hfl_lo : (31 : ℤ) ≤ Int.floor (s + 1 / 2) :=
          Int.le_floor.mpr (by push_cast; linarith)
        have hfl_hi : Int.floor (s + 1 / 2) ≤ 38 :=
          hFloorLe (s + 1 / 2) 38 (by push_cast; linarith [hs.2])
        have hk_eq : (k : ℤ) = Int.floor (s + 1 / 2) := by
          have htn : ((Int.floor (s + 1 / 2)).toNat : ℤ) = Int.floor (s + 1 / 2) :=
            Int.toNat_of_nonneg (by omega)
          have hle : (Int.floor (s + 1 / 2)).toNat ≤ 38 := by omega
          dsimp [k]; rw [Nat.min_eq_right hle, htn]
        have hk_bds : 31 ≤ k ∧ k ≤ 38 := by omega
        have hs_mem : s ∈ Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
          have h1 : (Int.floor (s + 1 / 2) : ℝ) ≤ s + 1 / 2 := Int.floor_le _
          have h2 : s + 1 / 2 < (Int.floor (s + 1 / 2) : ℝ) + 1 := Int.lt_floor_add_one _
          rw [← hk_eq, Int.cast_natCast] at h1 h2
          exact ⟨by linarith, by linarith⟩
        obtain ⟨hp, hd⟩ := hRotCorner k hk_bds.1 hk_bds.2 s hs_mem
        have hz1 := hRotV_z0 (k - 1) (by omega) (by omega)
        have hz2 := hRotV_z0 k (by omega) (by omega)
        have hz3 := hRotV_z0 (k + 1) (by omega) (by omega)
        rw [hp, hd]
        constructor <;> simp [hz1, hz2, hz3]

    have hAbs_le_half : ∀ u : ℝ, |u| ≤ 1 / 2 → smoothAbs s2RndEps u ≤ 1 / 2 := by
      intro u hu
      by_cases hue : |u| ≤ s2RndEps
      · exact le_trans (hAbs_le_eps u hue) (by rw [hEpsVal]; norm_num)
      · have hue' : s2RndEps < |u| := not_le.mp hue
        have heq : smoothAbs s2RndEps u = |u| := by
          by_cases hpos : 0 ≤ u
          · rw [abs_of_nonneg hpos] at hue' ⊢
            exact hAbs_of_ge u (le_of_lt hue')
          · have hneg : u < 0 := not_le.mp hpos
            rw [abs_of_neg hneg] at hue' ⊢
            rw [← hAbs_even u]
            exact hAbs_of_ge (-u) (le_of_lt hue')
        linarith

    have hRotY : ∀ s ∈ Set.Ico (30 + s2RndEps) 38, 0 < (γ_rot s) 1 := by
      intro s hs
      by_cases hs0 : s ≤ 30 + 1 / 2
      · obtain ⟨hp, _⟩ := hRotSeg s ⟨hs.1, hs0⟩
        have hs1 := hs.1
        rw [hEpsVal] at hs1
        rw [hp, hMk1]
        linarith
      · have hs0' : 30 + 1 / 2 < s := not_le.mp hs0
        let k : ℕ := min 38 (Int.floor (s + 1 / 2)).toNat
        have hfl_lo : (31 : ℤ) ≤ Int.floor (s + 1 / 2) :=
          Int.le_floor.mpr (by push_cast; linarith)
        have hfl_hi : Int.floor (s + 1 / 2) ≤ 38 :=
          hFloorLe (s + 1 / 2) 38 (by push_cast; linarith [hs.2])
        have hk_eq : (k : ℤ) = Int.floor (s + 1 / 2) := by
          have htn : ((Int.floor (s + 1 / 2)).toNat : ℤ) = Int.floor (s + 1 / 2) :=
            Int.toNat_of_nonneg (by omega)
          have hle : (Int.floor (s + 1 / 2)).toNat ≤ 38 := by omega
          dsimp [k]; rw [Nat.min_eq_right hle, htn]
        have hk_bds : 31 ≤ k ∧ k ≤ 38 := by omega
        have hs_mem : s ∈ Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
          have h1 : (Int.floor (s + 1 / 2) : ℝ) ≤ s + 1 / 2 := Int.floor_le _
          have h2 : s + 1 / 2 < (Int.floor (s + 1 / 2) : ℝ) + 1 := Int.lt_floor_add_one _
          rw [← hk_eq, Int.cast_natCast] at h1 h2
          exact ⟨by linarith, by linarith⟩
        obtain ⟨hp, _⟩ := hRotCorner k hk_bds.1 hk_bds.2 s hs_mem
        rw [hp]
        by_cases hk38 : k = 38
        · rw [hk38]
          have hy37 : (rotV 37) 1 = 19 / 64 := by
            rw [hRotV_loop 37 (by omega) (by omega), hMk1]; simp [qLoopF, qLoop]
          have hy38 : (rotV 38) 1 = 0 := by
            rw [hRotV_loop 38 (by omega) (by omega), hMk1]; simp [qLoopF, qLoop]
          have hy39 : (rotV 39) 1 = -19 / 64 := by
            rw [hRotV_loop 39 (by omega) (by omega), hMk1]; simp [qLoopF, qLoop]
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          rw [hy37, hy38, hy39]
          have hs38 : s < 38 := hs.2
          norm_num
          linarith
        · have hk37 : k ≤ 37 := by omega
          let u := s - (k : ℝ)
          let a := smoothAbs s2RndEps u
          have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp [u]; linarith [hs_mem.1], by dsimp [u]; linarith [hs_mem.2]⟩
          have ha_ge : |u| ≤ a := hAbs_ge_abs u
          have ha_le : a ≤ 1 / 2 := hAbs_le_half u hu_abs
          have hu_lo : -a ≤ u := (abs_le.mp ha_ge).1
          have hu_hi : u ≤ a := (abs_le.mp ha_ge).2
          have hy_prev := hRotV_y_nonneg (k - 1) (by omega) (by omega)
          have hy_curr := hRotV_y_pos k hk_bds.1 hk37
          have hy_next := hRotV_y_nonneg (k + 1) (by omega) (by omega)
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          change (rotV k) 1 + (u / 2) * (((rotV k) 1 - (rotV (k - 1)) 1) + ((rotV (k + 1)) 1 - (rotV k) 1)) +
            (a / 2) * (((rotV (k + 1)) 1 - (rotV k) 1) - ((rotV k) 1 - (rotV (k - 1)) 1)) > 0
          have hId : (rotV k) 1 + (u / 2) * (((rotV k) 1 - (rotV (k - 1)) 1) + ((rotV (k + 1)) 1 - (rotV k) 1)) +
              (a / 2) * (((rotV (k + 1)) 1 - (rotV k) 1) - ((rotV k) 1 - (rotV (k - 1)) 1)) =
              ((a - u) / 2) * (rotV (k - 1)) 1 + (1 - a) * (rotV k) 1 + ((a + u) / 2) * (rotV (k + 1)) 1 := by ring
          rw [hId]
          have p1 : 0 ≤ ((a - u) / 2) * (rotV (k - 1)) 1 := mul_nonneg (by linarith) hy_prev
          have p2 : (19 / 128 : ℝ) ≤ (1 - a) * (rotV k) 1 := by
            calc (19 / 128 : ℝ) = (1 / 2) * (19 / 64) := by norm_num
              _ ≤ (1 - a) * (rotV k) 1 := mul_le_mul (by linarith) hy_curr (by norm_num) (by linarith)
          have p3 : 0 ≤ ((a + u) / 2) * (rotV (k + 1)) 1 := mul_nonneg (by linarith) hy_next
          linarith

    
    let cLoL : List ℤ := [4000, 3863, 3464, 2828, 2000, 1034, 0, -1036, -2000, -2830, -3466, -3865, -4000]
    let cHiL : List ℤ := [4000, 3865, 3466, 2830, 2000, 1036, 0, -1034, -2000, -2828, -3464, -3863, -4000]
    let sLoL : List ℤ := [0, 1034, 2000, 2828, 3464, 3863, 4000, 3863, 3464, 2828, 2000, 1034, 0]
    let sHiL : List ℤ := [0, 1036, 2000, 2830, 3466, 3865, 4000, 3865, 3466, 2830, 2000, 1036, 0]
    let cLoF : ℕ → ℤ := fun m => cLoL.getD m 0
    let cHiF : ℕ → ℤ := fun m => cHiL.getD m 0
    let sLoF : ℕ → ℤ := fun m => sLoL.getD m 0
    let sHiF : ℕ → ℤ := fun m => sHiL.getD m 0

    have hTrigGrid : ∀ m : ℕ, m ≤ 12 →
        (cLoF m : ℝ) / 4000 ≤ Real.cos ((m : ℝ) * Real.pi / 12) ∧
        Real.cos ((m : ℝ) * Real.pi / 12) ≤ (cHiF m : ℝ) / 4000 ∧
        (sLoF m : ℝ) / 4000 ≤ Real.sin ((m : ℝ) * Real.pi / 12) ∧
        Real.sin ((m : ℝ) * Real.pi / 12) ≤ (sHiF m : ℝ) / 4000 ∧
        0 ≤ sLoF m := by
      have hr2_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hr2_hi : Real.sqrt 2 < 1415 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hr3_lo : (1732 / 1000 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hr3_hi : Real.sqrt 3 < 1733 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hr6_lo : (2449 / 1000 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hr6_hi : Real.sqrt 6 < 2450 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hMul : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      have hc1 : Real.cos (Real.pi / 12) = (Real.sqrt 6 + Real.sqrt 2) / 4 := by
        have hEq : Real.pi / 12 = Real.pi / 3 - Real.pi / 4 := by ring
        rw [hEq, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three,
          Real.cos_pi_div_four, Real.sin_pi_div_four]
        calc (1 / 2 : ℝ) * (Real.sqrt 2 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 2 / 2)
            = (Real.sqrt 3 * Real.sqrt 2 + Real.sqrt 2) / 4 := by ring
          _ = (Real.sqrt 6 + Real.sqrt 2) / 4 := by rw [hMul]
      have hs1 : Real.sin (Real.pi / 12) = (Real.sqrt 6 - Real.sqrt 2) / 4 := by
        have hEq : Real.pi / 12 = Real.pi / 3 - Real.pi / 4 := by ring
        rw [hEq, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three,
          Real.cos_pi_div_four, Real.sin_pi_div_four]
        calc Real.sqrt 3 / 2 * (Real.sqrt 2 / 2) - (1 / 2 : ℝ) * (Real.sqrt 2 / 2)
            = (Real.sqrt 3 * Real.sqrt 2 - Real.sqrt 2) / 4 := by ring
          _ = (Real.sqrt 6 - Real.sqrt 2) / 4 := by rw [hMul]
      have hHalf : ∀ m : ℕ, m ≤ 6 →
          (cLoF m : ℝ) / 4000 ≤ Real.cos ((m : ℝ) * Real.pi / 12) ∧
          Real.cos ((m : ℝ) * Real.pi / 12) ≤ (cHiF m : ℝ) / 4000 ∧
          (sLoF m : ℝ) / 4000 ≤ Real.sin ((m : ℝ) * Real.pi / 12) ∧
          Real.sin ((m : ℝ) * Real.pi / 12) ≤ (sHiF m : ℝ) / 4000 ∧
          0 ≤ sLoF m := by
        intro m hm
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [cLoF, cHiF, sLoF, sHiF, cLoL, cHiL, sLoL, sHiL]
        · simp only [cLoF, cHiF, sLoF, sHiF, cLoL, cHiL, sLoL, sHiL,
            List.getD_cons_succ, List.getD_cons_zero, Nat.cast_one, one_mul]
          rw [hc1, hs1]; norm_num; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have he : (2 : ℝ) * Real.pi / 12 = Real.pi / 6 := by ring
          simp only [cLoF, cHiF, sLoF, sHiF, cLoL, cHiL, sLoL, sHiL,
            List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat]
          rw [he, Real.cos_pi_div_six, Real.sin_pi_div_six]; norm_num
          exact ⟨by linarith, by linarith⟩
        · have he : (3 : ℝ) * Real.pi / 12 = Real.pi / 4 := by ring
          simp only [cLoF, cHiF, sLoF, sHiF, cLoL, cHiL, sLoL, sHiL,
            List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat]
          rw [he, Real.cos_pi_div_four, Real.sin_pi_div_four]; norm_num
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have he : (4 : ℝ) * Real.pi / 12 = Real.pi / 3 := by ring
          simp only [cLoF, cHiF, sLoF, sHiF, cLoL, cHiL, sLoL, sHiL,
            List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat]
          rw [he, Real.cos_pi_div_three, Real.sin_pi_div_three]; norm_num
          exact ⟨by linarith, by linarith⟩
        · have he : (5 : ℝ) * Real.pi / 12 = Real.pi / 2 - Real.pi / 12 := by ring
          simp only [cLoF, cHiF, sLoF, sHiF, cLoL, cHiL, sLoL, sHiL,
            List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat]
          rw [he, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, hc1, hs1]; norm_num
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have he : (6 : ℝ) * Real.pi / 12 = Real.pi / 2 := by ring
          simp only [cLoF, cHiF, sLoF, sHiF, cLoL, cHiL, sLoL, sHiL,
            List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat]
          rw [he, Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
      intro m hm
      by_cases hm6 : m ≤ 6
      · exact hHalf m hm6
      · have hm_mirror : 12 - m ≤ 6 := by omega
        obtain ⟨h1, h2, h3, h4, _⟩ := hHalf (12 - m) hm_mirror
        have hAng : (m : ℝ) * Real.pi / 12 = Real.pi - ((12 - m : ℕ) : ℝ) * Real.pi / 12 := by
          rw [Nat.cast_sub hm]; push_cast; ring
        rw [hAng, Real.cos_pi_sub, Real.sin_pi_sub]
        rcases (show m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [cLoF, cHiF, sLoF, sHiF, cLoL, cHiL, sLoL, sHiL] at h1 h2 h3 h4 ⊢
          norm_num at h1 h2 h3 h4 ⊢; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · simp only [cLoF, cHiF, sLoF, sHiF, cLoL, cHiL, sLoL, sHiL] at h1 h2 h3 h4 ⊢
          norm_num at h1 h2 h3 h4 ⊢; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · simp only [cLoF, cHiF, sLoF, sHiF, cLoL, cHiL, sLoL, sHiL] at h1 h2 h3 h4 ⊢
          norm_num at h1 h2 h3 h4 ⊢; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · simp only [cLoF, cHiF, sLoF, sHiF, cLoL, cHiL, sLoL, sHiL] at h1 h2 h3 h4 ⊢
          norm_num at h1 h2 h3 h4 ⊢; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · simp only [cLoF, cHiF, sLoF, sHiF, cLoL, cHiL, sLoL, sHiL] at h1 h2 h3 h4 ⊢
          norm_num at h1 h2 h3 h4 ⊢; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · simp only [cLoF, cHiF, sLoF, sHiF, cLoL, cHiL, sLoL, sHiL] at h1 h2 h3 h4 ⊢
          norm_num at h1 h2 h3 h4 ⊢

    have hWinCert : ∀ j : ℕ, j < 16 →
        ∃ (mlo mhi : ℕ) (X_lo X_hi Y_lo Y_hi : ℤ) (P1 P2 P3 d1 d2 N : ℤ × ℤ),
          mlo ≤ mhi ∧ mhi ≤ 12 ∧
          (mlo = 0 ∨ 6 * (16 - (j : ℤ)) * 100000000 ≤ (12 - (mlo : ℤ)) * 25358 * 31415) ∧
          (mhi = 12 ∨ (12 - (mhi : ℤ)) * 25363 * 31416 ≤ 6 * (15 - (j : ℤ)) * 100000000) ∧
          X_lo = min (1535 * cLoF mhi) (1536 * cLoF mhi) ∧
          X_hi = max (1535 * cHiF mlo) (1536 * cHiF mlo) ∧
          (let syPair : ℤ × ℤ :=
             if mhi ≤ 6 then (sLoF mlo, sHiF mhi)
             else if 6 ≤ mlo then (sLoF mhi, sHiF mlo)
             else (min (sLoF mlo) (sLoF mhi), 4000)
           Y_lo = 1535 * syPair.1 ∧ Y_hi = 1536 * syPair.2) ∧
          ((j = 0 ∧
              P1 = (1024 * (qLoopF 0).1, 1024 * (qLoopF 0).2) ∧
              P2 = (512 * ((qLoopF 0).1 + (qLoopF 1).1), 512 * ((qLoopF 0).2 + (qLoopF 1).2)) ∧
              P3 = P2 ∧
              d1 = ((qLoopF 1).1 - (qLoopF 0).1, (qLoopF 1).2 - (qLoopF 0).2) ∧
              d2 = d1) ∨
           (j ≠ 0 ∧ j % 2 = 1 ∧
              let idx := (j + 1) / 2
              P1 = (512 * ((qLoopF (idx - 1)).1 + (qLoopF idx).1),
                    512 * ((qLoopF (idx - 1)).2 + (qLoopF idx).2)) ∧
              P2 = (1024 * (qLoopF idx).1, 1024 * (qLoopF idx).2) ∧
              P3 = (1023 * (qLoopF idx).1 + (qLoopF (idx + 1)).1,
                    1023 * (qLoopF idx).2 + (qLoopF (idx + 1)).2) ∧
              d1 = ((qLoopF idx).1 - (qLoopF (idx - 1)).1, (qLoopF idx).2 - (qLoopF (idx - 1)).2) ∧
              d2 = ((qLoopF (idx + 1)).1 - (qLoopF idx).1, (qLoopF (idx + 1)).2 - (qLoopF idx).2)) ∨
           (j ≠ 0 ∧ j % 2 ≠ 1 ∧
              let idx := j / 2
              P1 = (1023 * (qLoopF idx).1 + (qLoopF (idx - 1)).1,
                    1023 * (qLoopF idx).2 + (qLoopF (idx - 1)).2) ∧
              P2 = (1024 * (qLoopF idx).1, 1024 * (qLoopF idx).2) ∧
              P3 = (512 * ((qLoopF idx).1 + (qLoopF (idx + 1)).1),
                    512 * ((qLoopF idx).2 + (qLoopF (idx + 1)).2)) ∧
              d1 = ((qLoopF idx).1 - (qLoopF (idx - 1)).1, (qLoopF idx).2 - (qLoopF (idx - 1)).2) ∧
              d2 = ((qLoopF (idx + 1)).1 - (qLoopF idx).1, (qLoopF (idx + 1)).2 - (qLoopF idx).2))) ∧
          (let M_proj : ℤ :=
             min (N.1 * P1.1 + N.2 * P1.2)
               (min (N.1 * P2.1 + N.2 * P2.2) (N.1 * P3.1 + N.2 * P3.2))
           0 < N.1 * N.1 + N.2 * N.2 ∧
           0 < M_proj ∧
           107 * (N.1 * N.1 + N.2 * N.2) * 4294967296 ≤ 200 * M_proj * M_proj ∧
           (100 * (P1.1 * P1.1 + P1.2 * P1.2) ≤ 57 * 4294967296 ∧
            100 * (P2.1 * P2.1 + P2.2 * P2.2) ≤ 57 * 4294967296 ∧
            100 * (P3.1 * P3.1 + P3.2 * P3.2) ≤ 57 * 4294967296) ∧
           ((19 * 8192000 * 65536 ≤ 50 * (X_lo * P1.1 + Y_lo * P1.2) ∧
             19 * 8192000 * 65536 ≤ 50 * (X_lo * P2.1 + Y_lo * P2.2) ∧
             19 * 8192000 * 65536 ≤ 50 * (X_lo * P3.1 + Y_lo * P3.2)) ∧
            (19 * 8192000 * 65536 ≤ 50 * (X_lo * P1.1 + Y_hi * P1.2) ∧
             19 * 8192000 * 65536 ≤ 50 * (X_lo * P2.1 + Y_hi * P2.2) ∧
             19 * 8192000 * 65536 ≤ 50 * (X_lo * P3.1 + Y_hi * P3.2)) ∧
            (19 * 8192000 * 65536 ≤ 50 * (X_hi * P1.1 + Y_lo * P1.2) ∧
             19 * 8192000 * 65536 ≤ 50 * (X_hi * P2.1 + Y_lo * P2.2) ∧
             19 * 8192000 * 65536 ≤ 50 * (X_hi * P3.1 + Y_lo * P3.2)) ∧
            (19 * 8192000 * 65536 ≤ 50 * (X_hi * P1.1 + Y_hi * P1.2) ∧
             19 * 8192000 * 65536 ≤ 50 * (X_hi * P2.1 + Y_hi * P2.2) ∧
             19 * 8192000 * 65536 ≤ 50 * (X_hi * P3.1 + Y_hi * P3.2))) ∧
           ((0 < X_lo * d1.2 - Y_lo * d1.1 ∧ 0 < X_lo * d2.2 - Y_lo * d2.1) ∧
            (0 < X_lo * d1.2 - Y_hi * d1.1 ∧ 0 < X_lo * d2.2 - Y_hi * d2.1) ∧
            (0 < X_hi * d1.2 - Y_lo * d1.1 ∧ 0 < X_hi * d2.2 - Y_lo * d2.1) ∧
            (0 < X_hi * d1.2 - Y_hi * d1.1 ∧ 0 < X_hi * d2.2 - Y_hi * d2.1)) ∧
           ((0 < P1.1 * d1.2 - P1.2 * d1.1 ∧ 0 < P1.1 * d2.2 - P1.2 * d2.1) ∧
            (0 < P2.1 * d1.2 - P2.2 * d1.1 ∧ 0 < P2.1 * d2.2 - P2.2 * d2.1) ∧
            (0 < P3.1 * d1.2 - P3.2 * d1.1 ∧ 0 < P3.1 * d2.2 - P3.2 * d2.1))) := by
      let mLoL : List ℕ := [0, 0, 1, 2, 2, 3, 4, 5, 5, 6, 7, 8, 8, 9, 10, 11]
      let mHiL : List ℕ := [1, 2, 3, 3, 4, 5, 6, 6, 7, 8, 9, 9, 10, 11, 12, 12]
      let normalsL : List (ℤ × ℤ) :=
        [(23, 5), (58, 13), (62, 41), (53, 36), (2, 3), (38, 61), (13, 58), (9, 46),
         (-9, 46), (-13, 58), (-38, 61), (-42, 63), (-53, 36), (-62, 41), (-52, 11), (-63, 13)]
      let winData : ℕ →
          (ℕ × ℕ) × (ℤ × ℤ × ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) ×
            ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) := fun j =>
        let mlo := mLoL.getD j 0
        let mhi := mHiL.getD j 0
        let cx_lo := cLoF mhi
        let cx_hi := cHiF mlo
        let syPair : ℤ × ℤ :=
          if mhi ≤ 6 then (sLoF mlo, sHiF mhi)
          else if 6 ≤ mlo then (sLoF mhi, sHiF mlo)
          else (min (sLoF mlo) (sLoF mhi), 4000)
        let X_lo := min (1535 * cx_lo) (1536 * cx_lo)
        let X_hi := max (1535 * cx_hi) (1536 * cx_hi)
        let Y_lo := 1535 * syPair.1
        let Y_hi := 1536 * syPair.2
        let (P1, P2, P3, d1, d2) :=
          if j = 0 then
            let q0 := qLoopF 0
            let q1 := qLoopF 1
            ((1024 * q0.1, 1024 * q0.2),
             (512 * (q0.1 + q1.1), 512 * (q0.2 + q1.2)),
             (512 * (q0.1 + q1.1), 512 * (q0.2 + q1.2)),
             (q1.1 - q0.1, q1.2 - q0.2),
             (q1.1 - q0.1, q1.2 - q0.2))
          else if j % 2 = 1 then
            let idx := (j + 1) / 2
            let qp := qLoopF (idx - 1)
            let qc := qLoopF idx
            let qn := qLoopF (idx + 1)
            ((512 * (qp.1 + qc.1), 512 * (qp.2 + qc.2)),
             (1024 * qc.1, 1024 * qc.2),
             (1023 * qc.1 + qn.1, 1023 * qc.2 + qn.2),
             (qc.1 - qp.1, qc.2 - qp.2),
             (qn.1 - qc.1, qn.2 - qc.2))
          else
            let idx := j / 2
            let qp := qLoopF (idx - 1)
            let qc := qLoopF idx
            let qn := qLoopF (idx + 1)
            ((1023 * qc.1 + qp.1, 1023 * qc.2 + qp.2),
             (1024 * qc.1, 1024 * qc.2),
             (512 * (qc.1 + qn.1), 512 * (qc.2 + qn.2)),
             (qc.1 - qp.1, qc.2 - qp.2),
             (qn.1 - qc.1, qn.2 - qc.2))
        let N := normalsL.getD j (0, 0)
        ((mlo, mhi), (X_lo, X_hi, Y_lo, Y_hi), (P1, P2, P3), (d1, d2), N)
      let winOk : ℕ → Bool := fun j =>
        let ((mlo, mhi), (X_lo, X_hi, Y_lo, Y_hi), (P1, P2, P3), (d1, d2), N) := winData j
        let M_proj : ℤ :=
          min (N.1 * P1.1 + N.2 * P1.2)
            (min (N.1 * P2.1 + N.2 * P2.2) (N.1 * P3.1 + N.2 * P3.2))
        let corners := [(X_lo, Y_lo), (X_lo, Y_hi), (X_hi, Y_lo), (X_hi, Y_hi)]
        let pts := [P1, P2, P3]
        let dirs := [d1, d2]
        decide (mlo ≤ mhi) && decide (mhi ≤ 12) &&
        (decide (mlo = 0) || decide (6 * (16 - (j : ℤ)) * 100000000 ≤ (12 - (mlo : ℤ)) * 25358 * 31415)) &&
        (decide (mhi = 12) || decide ((12 - (mhi : ℤ)) * 25363 * 31416 ≤ 6 * (15 - (j : ℤ)) * 100000000)) &&
        decide (0 < N.1 * N.1 + N.2 * N.2) &&
        decide (0 < M_proj) &&
        decide (107 * (N.1 * N.1 + N.2 * N.2) * 4294967296 ≤ 200 * M_proj * M_proj) &&
        pts.all (fun P => decide (100 * (P.1 * P.1 + P.2 * P.2) ≤ 57 * 4294967296)) &&
        corners.all (fun C => pts.all (fun P => decide (19 * 8192000 * 65536 ≤ 50 * (C.1 * P.1 + C.2 * P.2)))) &&
        corners.all (fun C => dirs.all (fun d => decide (0 < C.1 * d.2 - C.2 * d.1))) &&
        pts.all (fun P => dirs.all (fun d => decide (0 < P.1 * d.2 - P.2 * d.1)))
      have hAllWins : (List.range 16).all winOk = true := by decide
      intro j hj
      have hOk : winOk j = true := (List.all_eq_true.mp hAllWins) j (List.mem_range.mpr hj)
      dsimp only [winOk] at hOk
      rcases hWD : winData j with ⟨⟨mlo, mhi⟩, ⟨X_lo, X_hi, Y_lo, Y_hi⟩, ⟨P1, P2, P3⟩, ⟨d1, d2⟩, N⟩
      rw [hWD] at hOk
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.all_cons, List.all_nil, and_true] at hOk
      rcases hOk with
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmlo_hi, hmhi_12⟩, hSecLoZ⟩, hSecHiZ⟩, hN_pos⟩, hM_pos⟩, hLagZ⟩,
          hPtNormZ⟩, hDotZ⟩, hDetStdZ⟩, hDetRotZ⟩
      have hFst : (winData j).1 = (mlo, mhi) := by rw [hWD]
      have hmlo_eq : mlo = mLoL.getD j 0 := (Prod.mk.inj hFst).1.symm
      have hmhi_eq : mhi = mHiL.getD j 0 := (Prod.mk.inj hFst).2.symm
      have hBox : (winData j).2.1 = (X_lo, X_hi, Y_lo, Y_hi) := by rw [hWD]
      dsimp only [winData] at hBox
      rw [← hmlo_eq, ← hmhi_eq] at hBox
      rcases Prod.mk.inj hBox with ⟨hXlo, hBox2⟩
      rcases Prod.mk.inj hBox2 with ⟨hXhi, hBox3⟩
      rcases Prod.mk.inj hBox3 with ⟨hYlo, hYhi⟩
      have hPD : ((winData j).2.2.1, (winData j).2.2.2.1) = ((P1, P2, P3), (d1, d2)) := by rw [hWD]
      dsimp only [winData] at hPD
      have hCasesPD :
          (j = 0 ∧
              P1 = (1024 * (qLoopF 0).1, 1024 * (qLoopF 0).2) ∧
              P2 = (512 * ((qLoopF 0).1 + (qLoopF 1).1), 512 * ((qLoopF 0).2 + (qLoopF 1).2)) ∧
              P3 = P2 ∧
              d1 = ((qLoopF 1).1 - (qLoopF 0).1, (qLoopF 1).2 - (qLoopF 0).2) ∧
              d2 = d1) ∨
          (j ≠ 0 ∧ j % 2 = 1 ∧
              let idx := (j + 1) / 2
              P1 = (512 * ((qLoopF (idx - 1)).1 + (qLoopF idx).1),
                    512 * ((qLoopF (idx - 1)).2 + (qLoopF idx).2)) ∧
              P2 = (1024 * (qLoopF idx).1, 1024 * (qLoopF idx).2) ∧
              P3 = (1023 * (qLoopF idx).1 + (qLoopF (idx + 1)).1,
                    1023 * (qLoopF idx).2 + (qLoopF (idx + 1)).2) ∧
              d1 = ((qLoopF idx).1 - (qLoopF (idx - 1)).1, (qLoopF idx).2 - (qLoopF (idx - 1)).2) ∧
              d2 = ((qLoopF (idx + 1)).1 - (qLoopF idx).1, (qLoopF (idx + 1)).2 - (qLoopF idx).2)) ∨
          (j ≠ 0 ∧ j % 2 ≠ 1 ∧
              let idx := j / 2
              P1 = (1023 * (qLoopF idx).1 + (qLoopF (idx - 1)).1,
                    1023 * (qLoopF idx).2 + (qLoopF (idx - 1)).2) ∧
              P2 = (1024 * (qLoopF idx).1, 1024 * (qLoopF idx).2) ∧
              P3 = (512 * ((qLoopF idx).1 + (qLoopF (idx + 1)).1),
                    512 * ((qLoopF idx).2 + (qLoopF (idx + 1)).2)) ∧
              d1 = ((qLoopF idx).1 - (qLoopF (idx - 1)).1, (qLoopF idx).2 - (qLoopF (idx - 1)).2) ∧
              d2 = ((qLoopF (idx + 1)).1 - (qLoopF idx).1, (qLoopF (idx + 1)).2 - (qLoopF idx).2)) := by
        by_cases hj0 : j = 0
        · simp only [hj0, ↓reduceIte] at hPD
          rcases Prod.mk.inj hPD with ⟨hPs, hDs⟩
          rcases Prod.mk.inj hPs with ⟨hP1, hP23⟩
          rcases Prod.mk.inj hP23 with ⟨hP2, hP3⟩
          rcases Prod.mk.inj hDs with ⟨hd1, hd2⟩
          exact Or.inl ⟨hj0, hP1.symm, hP2.symm, hP3.symm.trans hP2, hd1.symm, hd2.symm.trans hd1⟩
        · simp only [hj0, ↓reduceIte] at hPD
          by_cases hj_odd : j % 2 = 1
          · simp only [hj_odd, ↓reduceIte] at hPD
            rcases Prod.mk.inj hPD with ⟨hPs, hDs⟩
            rcases Prod.mk.inj hPs with ⟨hP1, hP23⟩
            rcases Prod.mk.inj hP23 with ⟨hP2, hP3⟩
            rcases Prod.mk.inj hDs with ⟨hd1, hd2⟩
            exact Or.inr (Or.inl ⟨hj0, hj_odd, hP1.symm, hP2.symm, hP3.symm, hd1.symm, hd2.symm⟩)
          · simp only [hj_odd, ↓reduceIte] at hPD
            rcases Prod.mk.inj hPD with ⟨hPs, hDs⟩
            rcases Prod.mk.inj hPs with ⟨hP1, hP23⟩
            rcases Prod.mk.inj hP23 with ⟨hP2, hP3⟩
            rcases Prod.mk.inj hDs with ⟨hd1, hd2⟩
            exact Or.inr (Or.inr ⟨hj0, hj_odd, hP1.symm, hP2.symm, hP3.symm, hd1.symm, hd2.symm⟩)
      exact ⟨mlo, mhi, X_lo, X_hi, Y_lo, Y_hi, P1, P2, P3, d1, d2, N,
        hmlo_hi, hmhi_12, hSecLoZ, hSecHiZ, hXlo.symm, hXhi.symm, ⟨hYlo.symm, hYhi.symm⟩,
        hCasesPD, hN_pos, hM_pos, hLagZ, hPtNormZ, hDotZ, hDetStdZ, hDetRotZ⟩

    exact ⟨qLoopF, rotV, rfl, rfl, hRotV_loop, hRotSeg, hRotCorner, hRotZ, hRotY,
      ⟨cLoF, cHiF, sLoF, sHiF, hTrigGrid, hWinCert⟩⟩

  obtain ⟨cLoF, cHiF, sLoF, sHiF, hTrigGrid, hWinCert⟩ := hWinCert

  
  have hS47_mono : StrictMono (s2RndS47 r_tube) :=
    strictMono_of_deriv_pos (fun θ => (hS47_deriv θ).2)
  have hS47_diff : Differentiable ℝ (s2RndS47 r_tube) :=
    hS47_smooth.differentiable (by decide)
  have hAlpha_smooth : ContDiff ℝ (⊤ : ℕ∞) (s2RndAlpha r_tube) :=
    contDiff_const.mul hS47_smooth
  let p_rot_fn : ℝ → R3 := fun θ => B_rot.curve (s2RndAlpha r_tube θ)
  have hp_rot_eq : ∀ θ : ℝ, p_rot_fn θ = γ_rot (s2RndS47 r_tube θ) := fun _ => rfl
  have hp_rot_deriv : ∀ θ : ℝ,
      deriv p_rot_fn θ = deriv (s2RndS47 r_tube) θ • deriv γ_rot (s2RndS47 r_tube θ) := by
    intro θ
    have hd1 : HasDerivAt γ_rot (deriv γ_rot (s2RndS47 r_tube θ)) (s2RndS47 r_tube θ) :=
      (hγ_rot_diff (s2RndS47 r_tube θ)).hasDerivAt
    have hd2 : HasDerivAt (s2RndS47 r_tube) (deriv (s2RndS47 r_tube) θ) θ :=
      (hS47_diff θ).hasDerivAt
    exact (hd1.scomp θ hd2).deriv
  have hp_rot_diff : Differentiable ℝ p_rot_fn :=
    (B_rot.smooth.comp hAlpha_smooth).differentiable (by decide)
  have hK_std_diff : Differentiable ℝ K_std.curve :=
    K_std.smooth.differentiable (by decide)

  
  
  
  have hVStd_smooth : ContDiff ℝ (⊤ : ℕ∞) slide2VStd := by
    unfold slide2VStd
    exact contDiff_const.add (contDiff_const.mul (hChi_smooth.comp (contDiff_id.add contDiff_const)))
  have hVStd_diff : Differentiable ℝ slide2VStd := hVStd_smooth.differentiable (by decide)
  have hUStd_diff : Differentiable ℝ slide2UStd := hUStd_smooth.differentiable (by decide)
  have hVStd_deriv_zero : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, deriv slide2VStd s = 0 := by
    have hEq : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, slide2VStd s = (3 / 4 : ℝ) :=
      fun s hs => (hUV_pos_half s hs).1
    have hDer : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, HasDerivAt (fun _ : ℝ => (3 / 4 : ℝ)) 0 s :=
      fun s _ => hasDerivAt_const s (3 / 4 : ℝ)
    exact hDerivIccR slide2VStd (fun _ => 3 / 4) (fun _ => 0) (1 / 2) 1
      hVStd_diff (by norm_num) hEq hDer

  have hKstd_neck_polar : ∀ θ ∈ Set.Icc (13 * Real.pi / 16) (17 * Real.pi / 16),
      ∃ R φ R' φ' : ℝ,
        K_std.curve θ = BraidClosure.mkR3 (R * Real.cos φ) (R * Real.sin φ) 0 ∧
        deriv K_std.curve θ = BraidClosure.mkR3
          (R' * Real.cos φ - R * φ' * Real.sin φ)
          (R' * Real.sin φ + R * φ' * Real.cos φ) 0 ∧
        767 / 1024 ≤ R ∧ R ≤ 3 / 4 ∧
        0 < φ ∧ φ < 1 / 1024 ∧
        0 < φ' ∧ 0 ≤ R' ∧
        ((θ ≤ 7 * Real.pi / 8 ∧ R' ≤ 21 / 4096) ∨ R' = 0) := by
    
    let su : ℝ → ℝ := fun w => -1 + (4 / Real.pi) * (w - Real.pi / 2)
    let R1 : ℝ → ℝ := fun w => 3 / 4 - 8 * r_tube * (1 - slide2VStd (su w))
    let φ1 : ℝ → ℝ := fun w => -(r_tube * slide2UStd (su w))
    let R1' : ℝ → ℝ := fun w => (32 / Real.pi) * r_tube * deriv slide2VStd (su w)
    let φ1' : ℝ → ℝ := fun w => -(4 / Real.pi) * r_tube * deriv slide2UStd (su w)
    let g1 : ℝ → R3 := fun w => BraidClosure.mkR3 (R1 w * Real.cos (φ1 w)) (R1 w * Real.sin (φ1 w)) 0
    let g1' : ℝ → R3 := fun w => BraidClosure.mkR3
      (R1' w * Real.cos (φ1 w) - R1 w * φ1' w * Real.sin (φ1 w))
      (R1' w * Real.sin (φ1 w) + R1 w * φ1' w * Real.cos (φ1 w)) 0
    have hEq1 : ∀ w ∈ Set.Icc (13 * Real.pi / 16) Real.pi, K_std.curve w = g1 w := by
      intro w hw
      have hfl : Int.floor (w / (2 * Real.pi)) = 0 :=
        hFloorZero w (by linarith [hw.1]) (by linarith [hw.2])
      have hsu_mem : su w ∈ Set.Icc (1 / 4 : ℝ) 1 := by
        dsimp [su]
        constructor
        · have h : Real.pi * (5 / 16 : ℝ) ≤ w - Real.pi / 2 := by linarith [hw.1]
          have h2 : (5 / 4 : ℝ) ≤ (4 / Real.pi) * (w - Real.pi / 2) := by
            calc (5 / 4 : ℝ) = (4 / Real.pi) * (Real.pi * (5 / 16)) := by field_simp; ring
              _ ≤ (4 / Real.pi) * (w - Real.pi / 2) :=
                mul_le_mul_of_nonneg_left h (by positivity)
          linarith
        · have h : w - Real.pi / 2 ≤ Real.pi / 2 := by linarith [hw.2]
          have h2 : (4 / Real.pi) * (w - Real.pi / 2) ≤ 2 := by
            calc (4 / Real.pi) * (w - Real.pi / 2) ≤ (4 / Real.pi) * (Real.pi / 2) :=
                  mul_le_mul_of_nonneg_left h (by positivity)
              _ = 2 := by field_simp; ring
          linarith
      have hv_lo : 1 / 2 ≤ slide2VStd (su w) := (hUV_q1 (su w) hsu_mem).1
      have hc1 : slide2ChiInt (16 * slide2VStd (su w) + 10) = 1 := hChi_one _ (by linarith)
      have hc2 : slide2ChiInt (slide2VStd (su w) + 1 / 2) = 1 := hChi_one _ (by linarith)
      have hcond1 : ¬ (w ≤ Real.pi / 2) := by linarith [hw.1]
      have hcond2 : w ≤ Real.pi := hw.2
      rw [hK_std]
      unfold slide2StdCurve
      simp only [hfl, Int.cast_zero, mul_zero, sub_zero, hcond1, hcond2, ↓reduceIte]
      unfold slide2BetaBox
      dsimp only [g1, R1, φ1, su]
      rw [hc1, hc2, Real.cos_neg, Real.sin_neg]
      apply PiLp.ext; intro i; fin_cases i <;> simp [BraidClosure.mkR3]
    have hDer1 : ∀ w ∈ Set.Icc (13 * Real.pi / 16) Real.pi, HasDerivAt g1 (g1' w) w := by
      intro w _
      have hd_su : HasDerivAt su (4 / Real.pi) w := by
        have h := ((hasDerivAt_id w).sub_const (Real.pi / 2)).const_mul (4 / Real.pi)
        have h2 := (hasDerivAt_const w (-1 : ℝ)).add h
        have hfn : ((fun _ : ℝ => (-1 : ℝ)) + fun y => (4 / Real.pi) * (id y - Real.pi / 2)) = su := rfl
        have hval : (0 : ℝ) + (4 / Real.pi) * 1 = 4 / Real.pi := by ring
        rw [hfn, hval] at h2
        exact h2
      have hd_v : HasDerivAt (fun x => slide2VStd (su x)) (deriv slide2VStd (su w) * (4 / Real.pi)) w :=
        (hVStd_diff (su w)).hasDerivAt.comp w hd_su
      have hd_u : HasDerivAt (fun x => slide2UStd (su x)) (deriv slide2UStd (su w) * (4 / Real.pi)) w :=
        (hUStd_diff (su w)).hasDerivAt.comp w hd_su
      have hd_R1 : HasDerivAt R1 (R1' w) w := by
        have h := (hd_v.const_sub (1 : ℝ)).const_mul (8 * r_tube)
        have h2 := h.const_sub (3 / 4 : ℝ)
        have hfn : (fun x => (3 / 4 : ℝ) - 8 * r_tube * (1 - slide2VStd (su x))) = R1 := rfl
        have hval : -(8 * r_tube * -(deriv slide2VStd (su w) * (4 / Real.pi))) = R1' w := by
          dsimp [R1']; ring
        rwa [hval] at h2
      have hd_φ1 : HasDerivAt φ1 (φ1' w) w := by
        have h := (hd_u.const_mul r_tube).neg
        have hval : -(r_tube * (deriv slide2UStd (su w) * (4 / Real.pi))) = φ1' w := by
          dsimp [φ1']; ring
        rwa [hval] at h
      have hd_cos : HasDerivAt (fun x => Real.cos (φ1 x)) (-Real.sin (φ1 w) * φ1' w) w :=
        (Real.hasDerivAt_cos (φ1 w)).comp w hd_φ1
      have hd_sin : HasDerivAt (fun x => Real.sin (φ1 x)) (Real.cos (φ1 w) * φ1' w) w :=
        (Real.hasDerivAt_sin (φ1 w)).comp w hd_φ1
      have hdx : HasDerivAt (fun x => R1 x * Real.cos (φ1 x))
          (R1' w * Real.cos (φ1 w) - R1 w * φ1' w * Real.sin (φ1 w)) w := by
        have h := hd_R1.mul hd_cos
        have hfn : (R1 * fun x => Real.cos (φ1 x)) = (fun x => R1 x * Real.cos (φ1 x)) := rfl
        have hval : R1' w * Real.cos (φ1 w) + R1 w * (-Real.sin (φ1 w) * φ1' w) =
            R1' w * Real.cos (φ1 w) - R1 w * φ1' w * Real.sin (φ1 w) := by ring
        rwa [hval] at h
      have hdy : HasDerivAt (fun x => R1 x * Real.sin (φ1 x))
          (R1' w * Real.sin (φ1 w) + R1 w * φ1' w * Real.cos (φ1 w)) w := by
        have h := hd_R1.mul hd_sin
        have hval : R1' w * Real.sin (φ1 w) + R1 w * (Real.cos (φ1 w) * φ1' w) =
            R1' w * Real.sin (φ1 w) + R1 w * φ1' w * Real.cos (φ1 w) := by ring
        rwa [hval] at h
      exact hHasDerivMk _ _ _ _ _ _ w hdx hdy (hasDerivAt_const w 0)
    have hDerivEq1 := hDerivIcc K_std.curve g1 g1' (13 * Real.pi / 16) Real.pi
      hK_std_diff (by linarith) hEq1 hDer1

    
    let R2 : ℝ := 3 / 4 - 2 * r_tube
    let φ2 : ℝ → ℝ := fun w => r_tube + (2 / Real.pi) * r_tube * (w - Real.pi)
    let φ2' : ℝ := (2 / Real.pi) * r_tube
    let g2 : ℝ → R3 := fun w => BraidClosure.mkR3 (R2 * Real.cos (φ2 w)) (R2 * Real.sin (φ2 w)) 0
    let g2' : ℝ → R3 := fun w => BraidClosure.mkR3
      (0 * Real.cos (φ2 w) - R2 * φ2' * Real.sin (φ2 w))
      (0 * Real.sin (φ2 w) + R2 * φ2' * Real.cos (φ2 w)) 0
    have hEq2 : ∀ w ∈ Set.Icc Real.pi (17 * Real.pi / 16), K_std.curve w = g2 w := by
      intro w hw
      by_cases hw_pi : w = Real.pi
      · subst hw_pi
        rw [hEq1 Real.pi ⟨by linarith, le_rfl⟩]
        have hsu1 : su Real.pi = 1 := by dsimp [su]; field_simp; ring
        have hv1 : slide2VStd 1 = 3 / 4 := (hUV_pos_half 1 ⟨by norm_num, le_rfl⟩).1
        have hu1 : slide2UStd 1 = -1 := by
          have h := (hUV_pos_half 1 ⟨by norm_num, le_rfl⟩).2; linarith
        dsimp only [g1, g2, R1, R2, φ1, φ2]
        rw [hsu1, hv1, hu1]
        have hR_eq : (3 / 4 : ℝ) - 8 * r_tube * (1 - 3 / 4) = 3 / 4 - 2 * r_tube := by ring
        have hφ_eq : -(r_tube * (-1 : ℝ)) = r_tube + (2 / Real.pi) * r_tube * (Real.pi - Real.pi) := by ring
        rw [hR_eq, hφ_eq]
      · have hw_gt : Real.pi < w := lt_of_le_of_ne hw.1 (Ne.symm hw_pi)
        have hfl : Int.floor (w / (2 * Real.pi)) = 0 :=
          hFloorZero w (by linarith) (by linarith [hw.2])
        have hsig : slide2SigmaAux r_tube (w - Real.pi) = φ2 w :=
          hSigAff0 (w - Real.pi) ⟨by linarith, by linarith [hw.2]⟩
        have hcond1 : ¬ (w ≤ Real.pi / 2) := by linarith
        have hcond2 : ¬ (w ≤ Real.pi) := by linarith
        have hcond3 : w ≤ 3 * Real.pi / 2 := by linarith [hw.2]
        rw [hK_std]
        unfold slide2StdCurve
        simp only [hfl, Int.cast_zero, mul_zero, sub_zero, hcond1, hcond2, hcond3, ↓reduceIte]
        unfold slide2Tau2
        rw [hsig]
        dsimp only [g2]
        have hR_eq : (3 / 4 : ℝ) - 8 * r_tube * (1 / 4) = R2 := by dsimp [R2]; ring
        have h0 : 8 * r_tube * 0 = 0 := mul_zero _
        rw [hR_eq, h0]
    have hDer2 : ∀ w ∈ Set.Icc Real.pi (17 * Real.pi / 16), HasDerivAt g2 (g2' w) w := by
      intro w _
      have hd_φ2 : HasDerivAt φ2 φ2' w := by
        have h := ((hasDerivAt_id w).sub_const Real.pi).const_mul ((2 / Real.pi) * r_tube)
        have h2 := (hasDerivAt_const w r_tube).add h
        have hfn : ((fun _ : ℝ => r_tube) + fun y => (2 / Real.pi) * r_tube * (id y - Real.pi)) = φ2 := rfl
        have hval : (0 : ℝ) + (2 / Real.pi) * r_tube * 1 = φ2' := by dsimp [φ2']; ring
        rw [hfn, hval] at h2
        exact h2
      have hd_cos : HasDerivAt (fun x => Real.cos (φ2 x)) (-Real.sin (φ2 w) * φ2') w :=
        (Real.hasDerivAt_cos (φ2 w)).comp w hd_φ2
      have hd_sin : HasDerivAt (fun x => Real.sin (φ2 x)) (Real.cos (φ2 w) * φ2') w :=
        (Real.hasDerivAt_sin (φ2 w)).comp w hd_φ2
      have hdx : HasDerivAt (fun x => R2 * Real.cos (φ2 x))
          (0 * Real.cos (φ2 w) - R2 * φ2' * Real.sin (φ2 w)) w := by
        have h := hd_cos.const_mul R2
        have hval : R2 * (-Real.sin (φ2 w) * φ2') =
            0 * Real.cos (φ2 w) - R2 * φ2' * Real.sin (φ2 w) := by ring
        rwa [hval] at h
      have hdy : HasDerivAt (fun x => R2 * Real.sin (φ2 x))
          (0 * Real.sin (φ2 w) + R2 * φ2' * Real.cos (φ2 w)) w := by
        have h := hd_sin.const_mul R2
        have hval : R2 * (Real.cos (φ2 w) * φ2') =
            0 * Real.sin (φ2 w) + R2 * φ2' * Real.cos (φ2 w) := by ring
        rwa [hval] at h
      exact hHasDerivMk _ _ _ _ _ _ w hdx hdy (hasDerivAt_const w 0)
    have hDerivEq2 := hDerivIcc K_std.curve g2 g2' Real.pi (17 * Real.pi / 16)
      hK_std_diff (by linarith) hEq2 hDer2

    intro θ hθ
    by_cases hle_pi : θ ≤ Real.pi
    · have hθ1 : θ ∈ Set.Icc (13 * Real.pi / 16) Real.pi := ⟨hθ.1, hle_pi⟩
      have hsu_mem : su θ ∈ Set.Icc (1 / 4 : ℝ) 1 := by
        dsimp [su]
        constructor
        · have h : Real.pi * (5 / 16 : ℝ) ≤ θ - Real.pi / 2 := by linarith [hθ.1]
          have h2 : (5 / 4 : ℝ) ≤ (4 / Real.pi) * (θ - Real.pi / 2) := by
            calc (5 / 4 : ℝ) = (4 / Real.pi) * (Real.pi * (5 / 16)) := by field_simp; ring
              _ ≤ (4 / Real.pi) * (θ - Real.pi / 2) :=
                mul_le_mul_of_nonneg_left h (by positivity)
          linarith
        · have h : θ - Real.pi / 2 ≤ Real.pi / 2 := by linarith [hle_pi]
          have h2 : (4 / Real.pi) * (θ - Real.pi / 2) ≤ 2 := by
            calc (4 / Real.pi) * (θ - Real.pi / 2) ≤ (4 / Real.pi) * (Real.pi / 2) :=
                  mul_le_mul_of_nonneg_left h (by positivity)
              _ = 2 := by field_simp; ring
          linarith
      obtain ⟨hv_lo, hv_hi, hdu_hi, hdv_lo, hdv_hi⟩ := hUV_q1 (su θ) hsu_mem
      obtain ⟨hu_lo, hu_hi⟩ := hUStd_bds (su θ) ⟨by linarith [hsu_mem.1], hsu_mem.2⟩
      refine ⟨R1 θ, φ1 θ, R1' θ, φ1' θ, hEq1 θ hθ1, hDerivEq1 θ hθ1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp [R1]
        have h := mul_le_mul_of_nonneg_left (show 1 - slide2VStd (su θ) ≤ 1 / 2 by linarith)
          (show (0 : ℝ) ≤ 8 * r_tube by positivity)
        linarith
      · dsimp [R1]
        have h : 0 ≤ 8 * r_tube * (1 - slide2VStd (su θ)) := mul_nonneg (by positivity) (by linarith)
        linarith
      · dsimp [φ1]
        have h := mul_le_mul_of_nonneg_left hu_hi (le_of_lt hr_pos)
        linarith
      · dsimp [φ1]
        have h := mul_le_mul_of_nonneg_left hu_lo (le_of_lt hr_pos)
        linarith
      · dsimp [φ1']
        have hpos_c : (0 : ℝ) < (1 / Real.pi) * r_tube := by positivity
        have h1 : (1 / Real.pi) * r_tube ≤ -(4 / Real.pi) * r_tube * deriv slide2UStd (su θ) := by
          have hmul := mul_le_mul_of_nonneg_left hdu_hi (show (0 : ℝ) ≤ (4 / Real.pi) * r_tube by positivity)
          have hlhs : -(4 / Real.pi) * r_tube * deriv slide2UStd (su θ) =
              -((4 / Real.pi) * r_tube * deriv slide2UStd (su θ)) := by ring
          have hrhs : (4 / Real.pi) * r_tube * (-1 / 4) = -((1 / Real.pi) * r_tube) := by ring
          rw [hlhs]; rw [hrhs] at hmul; linarith
        exact lt_of_lt_of_le hpos_c h1
      · dsimp [R1']
        have hpos_c : (0 : ℝ) ≤ (32 / Real.pi) * r_tube := by positivity
        exact mul_nonneg hpos_c hdv_lo
      · by_cases h78 : θ ≤ 7 * Real.pi / 8
        · left
          refine ⟨h78, ?_⟩
          dsimp [R1']
          have h21 : (64 / Real.pi) < (21 : ℝ) := by
            rw [div_lt_iff₀ hpi_pos]; linarith
          calc (32 / Real.pi) * r_tube * deriv slide2VStd (su θ)
              ≤ (32 / Real.pi) * r_tube * 2 :=
                mul_le_mul_of_nonneg_left hdv_hi (by positivity)
            _ = (64 / Real.pi) * r_tube := by ring
            _ ≤ 21 * r_tube :=
                mul_le_mul_of_nonneg_right (le_of_lt h21) (le_of_lt hr_pos)
            _ ≤ 21 / 4096 := by linarith
        · right
          have h78' : 7 * Real.pi / 8 < θ := not_le.mp h78
          have hsu_half : su θ ∈ Set.Icc (1 / 2 : ℝ) 1 := by
            refine ⟨?_, hsu_mem.2⟩
            dsimp [su]
            have h : Real.pi * (3 / 8 : ℝ) < θ - Real.pi / 2 := by linarith
            have h2 : (3 / 2 : ℝ) < (4 / Real.pi) * (θ - Real.pi / 2) := by
              calc (3 / 2 : ℝ) = (4 / Real.pi) * (Real.pi * (3 / 8)) := by field_simp; ring
                _ < (4 / Real.pi) * (θ - Real.pi / 2) :=
                  mul_lt_mul_of_pos_left h (by positivity)
            linarith
          dsimp [R1']
          rw [hVStd_deriv_zero (su θ) hsu_half, mul_zero]
    · have hgt_pi : Real.pi < θ := not_le.mp hle_pi
      have hθ2 : θ ∈ Set.Icc Real.pi (17 * Real.pi / 16) := ⟨le_of_lt hgt_pi, hθ.2⟩
      refine ⟨R2, φ2 θ, 0, φ2', hEq2 θ hθ2, hDerivEq2 θ hθ2, ?_, ?_, ?_, ?_, ?_, le_rfl, Or.inr rfl⟩
      · dsimp [R2]; linarith
      · dsimp [R2]; linarith
      · dsimp [φ2]
        have hnn : (0 : ℝ) ≤ (2 / Real.pi) * r_tube * (θ - Real.pi) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
      · dsimp [φ2]
        have hhi : (2 / Real.pi) * r_tube * (θ - Real.pi) ≤ (1 / 8 : ℝ) * r_tube := by
          have hd : θ - Real.pi ≤ Real.pi / 16 := by linarith [hθ.2]
          calc (2 / Real.pi) * r_tube * (θ - Real.pi)
              ≤ (2 / Real.pi) * r_tube * (Real.pi / 16) :=
                mul_le_mul_of_nonneg_left hd (by positivity)
            _ = (1 / 8 : ℝ) * r_tube := by field_simp; ring
        linarith
      · dsimp [φ2']; positivity

  
  
  
  let R_arc : ℝ := 3 / 4 - 2 * r_tube
  let φ_arc : ℝ → ℝ := fun θ => slide2SigmaAux r_tube (θ - Real.pi)
  have hSig_diff : Differentiable ℝ (slide2SigmaAux r_tube) :=
    hSig_smooth.differentiable (by decide)
  have hKstd_arc : ∀ θ ∈ Set.Icc (17 * Real.pi / 16) (5 * Real.pi / 4),
      K_std.curve θ = BraidClosure.mkR3 (R_arc * Real.cos (φ_arc θ)) (R_arc * Real.sin (φ_arc θ)) 0 ∧
      deriv K_std.curve θ = deriv (slide2SigmaAux r_tube) (θ - Real.pi) •
        BraidClosure.mkR3 (-R_arc * Real.sin (φ_arc θ)) (R_arc * Real.cos (φ_arc θ)) 0 := by
    let ga : ℝ → R3 := fun w =>
      BraidClosure.mkR3 (R_arc * Real.cos (φ_arc w)) (R_arc * Real.sin (φ_arc w)) 0
    let ga' : ℝ → R3 := fun w =>
      deriv (slide2SigmaAux r_tube) (w - Real.pi) •
        BraidClosure.mkR3 (-R_arc * Real.sin (φ_arc w)) (R_arc * Real.cos (φ_arc w)) 0
    have hEqA : ∀ w ∈ Set.Icc (17 * Real.pi / 16) (5 * Real.pi / 4), K_std.curve w = ga w := by
      intro w hw
      have hfl : Int.floor (w / (2 * Real.pi)) = 0 :=
        hFloorZero w (by linarith [hw.1]) (by linarith [hw.2])
      have hcond1 : ¬ (w ≤ Real.pi / 2) := by linarith [hw.1]
      have hcond2 : ¬ (w ≤ Real.pi) := by linarith [hw.1]
      have hcond3 : w ≤ 3 * Real.pi / 2 := by linarith [hw.2]
      rw [hK_std]; unfold slide2StdCurve
      simp only [hfl, Int.cast_zero, mul_zero, sub_zero, hcond1, hcond2, hcond3, ↓reduceIte]
      unfold slide2Tau2
      dsimp only [ga, φ_arc]
      have hR_eq : (3 / 4 : ℝ) - 8 * r_tube * (1 / 4) = R_arc := by dsimp [R_arc]; ring
      have h0 : 8 * r_tube * 0 = 0 := mul_zero _
      rw [hR_eq, h0]
    have hDerA : ∀ w ∈ Set.Icc (17 * Real.pi / 16) (5 * Real.pi / 4), HasDerivAt ga (ga' w) w := by
      intro w _
      let dφ := deriv (slide2SigmaAux r_tube) (w - Real.pi)
      have hd_φ : HasDerivAt φ_arc dφ w := by
        have h := (hSig_diff (w - Real.pi)).hasDerivAt.scomp w ((hasDerivAt_id w).sub_const Real.pi)
        have hval : (1 : ℝ) • dφ = dφ := one_smul ℝ dφ
        rwa [hval] at h
      have hdx : HasDerivAt (fun x => R_arc * Real.cos (φ_arc x))
          (dφ * (-R_arc * Real.sin (φ_arc w))) w := by
        have h := ((Real.hasDerivAt_cos (φ_arc w)).comp w hd_φ).const_mul R_arc
        have hval : R_arc * (-Real.sin (φ_arc w) * dφ) = dφ * (-R_arc * Real.sin (φ_arc w)) := by ring
        rwa [hval] at h
      have hdy : HasDerivAt (fun x => R_arc * Real.sin (φ_arc x))
          (dφ * (R_arc * Real.cos (φ_arc w))) w := by
        have h := ((Real.hasDerivAt_sin (φ_arc w)).comp w hd_φ).const_mul R_arc
        have hval : R_arc * (Real.cos (φ_arc w) * dφ) = dφ * (R_arc * Real.cos (φ_arc w)) := by ring
        rwa [hval] at h
      have hComb := hHasDerivMk _ _ _ _ _ _ w hdx hdy (hasDerivAt_const w 0)
      have hVecEq : BraidClosure.mkR3
          (dφ * (-R_arc * Real.sin (φ_arc w))) (dφ * (R_arc * Real.cos (φ_arc w))) 0 = ga' w := by
        apply PiLp.ext; intro i; fin_cases i <;> simp [ga', dφ, BraidClosure.mkR3]
      rwa [hVecEq] at hComb
    intro θ hθ
    exact ⟨hEqA θ hθ,
      hDerivIcc K_std.curve ga ga' (17 * Real.pi / 16) (5 * Real.pi / 4)
        hK_std_diff (by linarith) hEqA hDerA θ hθ⟩

  have hSig_mono : StrictMonoOn (slide2SigmaAux r_tube) (Set.Icc 0 (Real.pi / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      hSig_smooth.continuous.continuousOn
    intro u hu
    have hu_icc : u ∈ Set.Icc 0 (Real.pi / 2) := interior_subset hu
    exact lt_of_lt_of_le (by positivity) (hSigIcc u hu_icc).2.2

  have hSinMonoIcc : MonotoneOn Real.sin (Set.Icc 0 (Real.pi / 2)) :=
    Real.strictMonoOn_sin.monotoneOn.mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
  have hSinAntiIcc : AntitoneOn Real.sin (Set.Icc (Real.pi / 2) Real.pi) := by
    intro a ha b hb hab
    have ha' : Real.pi - a ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hb' : Real.pi - b ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    rw [← Real.sin_pi_sub a, ← Real.sin_pi_sub b]
    exact hSinMonoIcc hb' ha' (by linarith)

  
  
  
  intro t _ht
  let P : ℝ → R3 := s2RndFamily r_tube K_std B_rot t
  let lam : ℝ := symmStep t
  have hlam_lo : 0 ≤ lam := (hSymmBounds t).1
  have hlam_hi : lam ≤ 1 := (hSymmBounds t).2
  have hSmoothP : ContDiff ℝ (⊤ : ℕ∞) P := by
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun θ => (1 - symmStep t) • K_std.curve θ + (symmStep t) • B_rot.curve (s2RndAlpha r_tube θ))
    exact ((contDiff_const (c := 1 - symmStep t)).smul K_std.smooth).add
      ((contDiff_const (c := symmStep t)).smul (B_rot.smooth.comp hAlpha_smooth))
  have hDerivP_eq : ∀ θ : ℝ,
      deriv P θ = (1 - lam) • deriv K_std.curve θ + lam • deriv p_rot_fn θ := by
    intro θ
    have hd1 : HasDerivAt (fun u => (1 - lam) • K_std.curve u) ((1 - lam) • deriv K_std.curve θ) θ :=
      (hK_std_diff θ).hasDerivAt.const_smul (1 - lam)
    have hd2 : HasDerivAt (fun u => lam • p_rot_fn u) (lam • deriv p_rot_fn θ) θ :=
      (hp_rot_diff θ).hasDerivAt.const_smul lam
    exact (hd1.add hd2).deriv

  
  have hNorth_neck : ∀ θ ∈ Set.Icc (13 * Real.pi / 16) (17 * Real.pi / 16),
      P θ ∈ s2RndActEnv r_tube ∧ (P θ) 2 = 0 ∧ 0 < (P θ) 1 ∧
      0 < (P θ) 0 * (deriv P θ) 1 - (P θ) 1 * (deriv P θ) 0 := by
    intro θ hθ
    let s := s2RndS47 r_tube θ
    have hs_lo : 30 + s2RndEps ≤ s := by
      rw [← hS47_13pi16]; exact hS47_mono.monotone hθ.1
    have hs_lo_num : 30 + (1 / 1024 : ℝ) ≤ s := by simpa [hEpsVal] using hs_lo
    have hs_17 : s ≤ s2RndS47 r_tube (17 * Real.pi / 16) := hS47_mono.monotone hθ.2
    have hs_lt_30034 : s < 30034 / 1000 := lt_of_le_of_lt hs_17 hS47_17pi16.2
    have hs_hi : s ≤ 30 + 1 / 2 := by linarith
    obtain ⟨hpr_val, hpr_der⟩ := hRotSeg s ⟨hs_lo, hs_hi⟩
    have hpr_eq : p_rot_fn θ = BraidClosure.mkR3 ((48 - 4 * (s - 30)) / 64) ((1 + 18 * (s - 30)) / 64) 0 :=
      (hp_rot_eq θ).trans hpr_val
    have hpr_deriv_eq : deriv p_rot_fn θ =
        deriv (s2RndS47 r_tube) θ • BraidClosure.mkR3 (-4 / 64) (18 / 64) 0 := by
      rw [hp_rot_deriv θ, hpr_der]
    have hs'_pos : 0 < deriv (s2RndS47 r_tube) θ := (hS47_deriv θ).2
    obtain ⟨R, φ, R', φ', hps_eq, hps_der, hR_lo, hR_hi, hφ_pos, hφ_hi, hφ'_pos, hR'_nn, hR'_cases⟩ :=
      hKstd_neck_polar θ hθ
    have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_mem_Ioo ⟨hφ_pos, by linarith⟩
    have hsin_le : Real.sin φ ≤ φ := Real.sin_le (le_of_lt hφ_pos)
    have hcos_lo : 1 - φ ^ 2 / 2 ≤ Real.cos φ := Real.one_sub_sq_div_two_le_cos
    have hcos_hi : Real.cos φ ≤ 1 := Real.cos_le_one φ
    have hcos_1023 : (1023 / 1024 : ℝ) < Real.cos φ := by
      have hφ2 : φ ^ 2 ≤ (1 / 1024 : ℝ) ^ 2 := by
        calc φ ^ 2 = φ * φ := by ring
          _ ≤ (1 / 1024) * (1 / 1024) := mul_le_mul (le_of_lt hφ_hi) (le_of_lt hφ_hi) (le_of_lt hφ_pos) (by norm_num)
          _ = (1 / 1024 : ℝ) ^ 2 := by ring
      linarith
    let xs := R * Real.cos φ
    let ys := R * Real.sin φ
    let xr := (48 - 4 * (s - 30)) / 64
    let yr := (1 + 18 * (s - 30)) / 64
    have hxs_lo : 47 / 64 ≤ xs := by
      dsimp [xs]
      calc (47 / 64 : ℝ) ≤ (767 / 1024) * (1023 / 1024) := by norm_num
        _ ≤ R * Real.cos φ := mul_le_mul hR_lo (le_of_lt hcos_1023) (by norm_num) (by linarith)
    have hxs_hi : xs ≤ 3 / 4 := by
      dsimp [xs]
      have hcos_pos_aux : 0 ≤ Real.cos φ := by linarith
      calc R * Real.cos φ ≤ (3 / 4) * 1 := mul_le_mul hR_hi hcos_hi hcos_pos_aux (by norm_num)
        _ = 3 / 4 := mul_one _
    have hys_pos : 0 < ys := by dsimp [ys]; positivity
    have hys_hi : ys ≤ 2 / 64 := by
      dsimp [ys]
      calc R * Real.sin φ ≤ (3 / 4) * (1 / 1024) :=
            mul_le_mul hR_hi (le_of_lt (lt_of_le_of_lt hsin_le hφ_hi)) (le_of_lt hsin_pos) (by norm_num)
        _ ≤ 2 / 64 := by norm_num
    have hxr_lo : 47 / 64 ≤ xr := by dsimp [xr]; linarith
    have hxr_hi : xr ≤ 3 / 4 := by dsimp [xr]; linarith
    have hyr_pos : 1 / 64 < yr := by dsimp [yr]; linarith
    have hyr_hi : yr ≤ 2 / 64 := by dsimp [yr]; linarith
    have hP0 : (P θ) 0 = (1 - lam) * xs + lam * xr := by
      change ((1 - lam) • K_std.curve θ + lam • p_rot_fn θ) 0 = _
      rw [hps_eq, hpr_eq]; simp [BraidClosure.mkR3, xs, xr]
    have hP1 : (P θ) 1 = (1 - lam) * ys + lam * yr := by
      change ((1 - lam) • K_std.curve θ + lam • p_rot_fn θ) 1 = _
      rw [hps_eq, hpr_eq]; simp [BraidClosure.mkR3, ys, yr]
    have hP2 : (P θ) 2 = 0 := by
      change ((1 - lam) • K_std.curve θ + lam • p_rot_fn θ) 2 = 0
      rw [hps_eq, hpr_eq]; simp [BraidClosure.mkR3]
    obtain ⟨hP0_lo, hP0_hi⟩ : 47 / 64 ≤ (P θ) 0 ∧ (P θ) 0 ≤ 3 / 4 := by
      rw [hP0]; exact hConvBounds lam xs xr (47 / 64) (3 / 4) hlam_lo hlam_hi hxs_lo hxs_hi hxr_lo hxr_hi
    have hP1_pos : 0 < (P θ) 1 := by
      rw [hP1]; exact hConvPos lam ys yr hlam_lo hlam_hi hys_pos (by linarith)
    have hP1_hi : (P θ) 1 ≤ 2 / 64 := by
      rw [hP1]
      exact (hConvBounds lam ys yr 0 (2 / 64) hlam_lo hlam_hi (le_of_lt hys_pos) hys_hi (by linarith) hyr_hi).2
    obtain ⟨hShell_lo, hShell_hi⟩ := hNeckShell ((P θ) 0) ((P θ) 1) hP0_lo hP0_hi hP1_pos hP1_hi
    have hEnv : P θ ∈ s2RndActEnv r_tube := by
      refine ⟨⟨hShell_lo, hShell_hi, ?_, ?_⟩, Or.inl ⟨by rw [hP2], by rw [hP2]; norm_num⟩⟩
      · rw [hP2]; norm_num
      · rw [hP2]; norm_num
    let dxs := R' * Real.cos φ - R * φ' * Real.sin φ
    let dys := R' * Real.sin φ + R * φ' * Real.cos φ
    let dxr := deriv (s2RndS47 r_tube) θ * (-4 / 64)
    let dyr := deriv (s2RndS47 r_tube) θ * (18 / 64)
    have hdP0 : (deriv P θ) 0 = (1 - lam) * dxs + lam * dxr := by
      rw [hDerivP_eq θ, hps_der, hpr_deriv_eq]; simp [BraidClosure.mkR3, dxs, dxr]
    have hdP1 : (deriv P θ) 1 = (1 - lam) * dys + lam * dyr := by
      rw [hDerivP_eq θ, hps_der, hpr_deriv_eq]; simp [BraidClosure.mkR3, dys, dyr]
    have hDss : xs * dys - ys * dxs = R ^ 2 * φ' := by
      dsimp [xs, ys, dxs, dys]
      calc (R * Real.cos φ) * (R' * Real.sin φ + R * φ' * Real.cos φ) -
            (R * Real.sin φ) * (R' * Real.cos φ - R * φ' * Real.sin φ)
          = R ^ 2 * φ' * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = R ^ 2 * φ' := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hDss_pos : 0 < xs * dys - ys * dxs := by rw [hDss]; positivity
    have hDrr : xr * dyr - yr * dxr = (868 / 4096) * deriv (s2RndS47 r_tube) θ := by
      dsimp [xr, yr, dxr, dyr]; ring
    have hDrr_pos : 0 < xr * dyr - yr * dxr := by rw [hDrr]; positivity
    have hDrs_id : xr * dys - yr * dxs =
        R' * (xr * Real.sin φ - yr * Real.cos φ) + φ' * (xr * xs + yr * ys) := by
      dsimp [xs, ys, dxs, dys]; ring
    have hCross_pos : 0 < (xs * dyr - ys * dxr) + (xr * dys - yr * dxs) := by
      have hDsr_lo : (846 / 4096) * deriv (s2RndS47 r_tube) θ < xs * dyr - ys * dxr := by
        have hId : xs * dyr - ys * dxr =
            deriv (s2RndS47 r_tube) θ * ((18 / 64) * xs + (4 / 64) * ys) := by
          dsimp [dxr, dyr]; ring
        have h1 : (846 / 4096 : ℝ) < (18 / 64) * xs + (4 / 64) * ys := by linarith
        rw [hId]
        calc (846 / 4096 : ℝ) * deriv (s2RndS47 r_tube) θ
            = deriv (s2RndS47 r_tube) θ * (846 / 4096) := by ring
          _ < deriv (s2RndS47 r_tube) θ * ((18 / 64) * xs + (4 / 64) * ys) :=
            mul_lt_mul_of_pos_left h1 hs'_pos
      have hφ_dot_pos : 0 < φ' * (xr * xs + yr * ys) := by positivity
      have hDrs_lo : -R' * yr < xr * dys - yr * dxs := by
        rw [hDrs_id]
        have h1 : 0 ≤ R' * (xr * Real.sin φ) := by positivity
        have h2 : R' * (yr * Real.cos φ) ≤ R' * yr :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by linarith) hcos_hi) hR'_nn
        have hDist : R' * (xr * Real.sin φ - yr * Real.cos φ) =
            R' * (xr * Real.sin φ) - R' * (yr * Real.cos φ) := by ring
        linarith
      rcases hR'_cases with ⟨hθ78, hR'_hi⟩ | hR'0
      · have hs'_mn : (1 / 32 : ℝ) ≤ deriv (s2RndS47 r_tube) θ := by
          simpa [s2RndMNeck] using hS47_mneck θ ⟨hθ.1, hθ78⟩
        have hp1 : (846 / 131072 : ℝ) ≤ (846 / 4096) * deriv (s2RndS47 r_tube) θ := by
          calc (846 / 131072 : ℝ) = (846 / 4096) * (1 / 32) := by norm_num
            _ ≤ (846 / 4096) * deriv (s2RndS47 r_tube) θ :=
              mul_le_mul_of_nonneg_left hs'_mn (by norm_num)
        have hp2 : R' * yr ≤ 21 / 131072 := by
          calc R' * yr ≤ (21 / 4096) * (2 / 64) :=
                mul_le_mul hR'_hi hyr_hi (by linarith) (by norm_num)
            _ = 21 / 131072 := by norm_num
        linarith
      · rw [hR'0] at hDrs_lo
        linarith [mul_pos (show (0 : ℝ) < 846 / 4096 by norm_num) hs'_pos]
    have hDet : (P θ) 0 * (deriv P θ) 1 - (P θ) 1 * (deriv P θ) 0 =
        (1 - lam) ^ 2 * (xs * dys - ys * dxs) +
        (1 - lam) * lam * ((xs * dyr - ys * dxr) + (xr * dys - yr * dxs)) +
        lam ^ 2 * (xr * dyr - yr * dxr) := by
      rw [hP0, hP1, hdP0, hdP1]; ring
    refine ⟨hEnv, hP2, hP1_pos, ?_⟩
    rw [hDet]
    exact hQuadPos lam _ _ _ hlam_lo hlam_hi hDss_pos hCross_pos hDrr_pos

  
  have hNorth_arc :
      (∀ θ ∈ Set.Icc (17 * Real.pi / 16) (5 * Real.pi / 4),
        P θ ∈ s2RndActEnv r_tube ∧ (P θ) 2 = 0 ∧
        0 < (P θ) 0 * (deriv P θ) 1 - (P θ) 1 * (deriv P θ) 0) ∧
      (∀ θ ∈ Set.Ico (17 * Real.pi / 16) (5 * Real.pi / 4), 0 < (P θ) 1) := by
    have hR_lo : 1535 / 2048 ≤ R_arc := by dsimp [R_arc]; linarith
    have hR_hi : R_arc ≤ 3 / 4 := by dsimp [R_arc]; linarith
    have hR2_lo : 14 / 25 ≤ R_arc ^ 2 := by
      calc (14 / 25 : ℝ) ≤ (1535 / 2048) * (1535 / 2048) := by norm_num
        _ ≤ R_arc * R_arc := mul_le_mul hR_lo hR_lo (by norm_num) (by linarith)
        _ = R_arc ^ 2 := by ring
    have hR2_hi : R_arc ^ 2 ≤ 57 / 100 := by
      calc R_arc ^ 2 = R_arc * R_arc := by ring
        _ ≤ (3 / 4) * (3 / 4) := mul_le_mul hR_hi hR_hi (by linarith) (by norm_num)
        _ ≤ 57 / 100 := by norm_num
    refine ⟨?_, ?_⟩
    · intro θ hθ
      obtain ⟨hps_eq, hps_der⟩ := hKstd_arc θ hθ
      let s := s2RndS47 r_tube θ
      let φ := φ_arc θ
      let φ' := deriv (slide2SigmaAux r_tube) (θ - Real.pi)
      have hs'_pos : 0 < deriv (s2RndS47 r_tube) θ := (hS47_deriv θ).2
      have hφ'_pos : 0 < φ' :=
        lt_of_lt_of_le (by positivity) (hSigIcc (θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).2.2
      have hφ_pos : 0 < φ := by
        have hlt := @hSig_mono 0 ⟨le_rfl, by positivity⟩ (θ - Real.pi)
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (by linarith [hθ.1])
        rw [hSig0] at hlt
        exact lt_trans hr_pos hlt
      have hφ_le_pi : φ ≤ Real.pi := by
        rw [← hSigPi4]
        exact hSig_mono.monotoneOn ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          ⟨by positivity, by linarith⟩ (by linarith [hθ.2])
      have hs_lo_eps : 30 + s2RndEps ≤ s := by
        have h17 : 30033 / 1000 < s2RndS47 r_tube (17 * Real.pi / 16) := hS47_17pi16.1
        have hm : s2RndS47 r_tube (17 * Real.pi / 16) ≤ s := hS47_mono.monotone hθ.1
        rw [hEpsVal]; linarith
      have hs_lo_num : 30 + (1 / 1024 : ℝ) ≤ s := by simpa [hEpsVal] using hs_lo_eps
      have hs_le_38 : s ≤ 38 := by
        rw [← hS47_5pi4]; exact hS47_mono.monotone hθ.2
      obtain ⟨hpr_z, _⟩ := hRotZ s ⟨hs_lo_eps, hs_le_38⟩
      have hP2 : (P θ) 2 = 0 := by
        change ((1 - lam) • K_std.curve θ + lam • γ_rot s) 2 = 0
        rw [hps_eq]; simp [BraidClosure.mkR3, hpr_z]

      
      let nfl : ℤ := Int.floor (2 * (s - 30))
      let j : ℕ := min 15 nfl.toNat
      have hj_lt16 : j < 16 := by omega
      have hnfl_nn : 0 ≤ nfl := Int.floor_nonneg.mpr (by linarith)
      have hnfl_hi : nfl ≤ 16 := hFloorLe (2 * (s - 30)) 16 (by norm_num; linarith)
      have hs_win : 30 + (j : ℝ) / 2 ≤ s ∧ s ≤ 30 + ((j : ℝ) + 1) / 2 := by
        by_cases h16 : nfl = 16
        · have hle : (16 : ℝ) ≤ 2 * (s - 30) := by
            simpa [nfl, h16] using Int.floor_le (2 * (s - 30))
          have hs38 : s = 38 := by linarith
          have hj15 : j = 15 := by dsimp [j]; rw [h16]; decide
          rw [hs38, hj15]; norm_num
        · have hnfl_15 : nfl ≤ 15 := by omega
          have hj_eq : (j : ℤ) = nfl := by
            have htn : (nfl.toNat : ℤ) = nfl := Int.toNat_of_nonneg hnfl_nn
            have hle15 : nfl.toNat ≤ 15 := by omega
            dsimp [j]; rw [Nat.min_eq_right hle15, htn]
          have h1 : (nfl : ℝ) ≤ 2 * (s - 30) := Int.floor_le _
          have h2 : 2 * (s - 30) < (nfl : ℝ) + 1 := Int.lt_floor_add_one _
          rw [← hj_eq, Int.cast_natCast] at h1 h2
          exact ⟨by linarith, by linarith⟩

      
      obtain ⟨mlo, mhi, X_lo, X_hi, Y_lo, Y_hi, P1, P2, P3, d1, d2, N,
        hmlo_hi, hmhi_12, hSecLoZ, hSecHiZ, hXlo_def, hXhi_def, hY_defs,
        hCasesPD, hN_pos, hM_pos, hLagZ, hPtNormZ, hDotZ, hDetStdZ, hDetRotZ⟩ :=
        hWinCert j hj_lt16

      
      have hs_aff : s = 38 + s2RndCLoop r_tube * (φ - Real.pi) := hS47_loop_eq θ hθ
      have hc_lo : 25358 / 10000 < s2RndCLoop r_tube := hCLoop_mem.1
      have hc_hi : s2RndCLoop r_tube < 25363 / 10000 := hCLoop_mem.2
      have hφ_sec_lo : (mlo : ℝ) * Real.pi / 12 ≤ φ := by
        rcases hSecLoZ with h0 | hZ
        · rw [h0]; simp; exact le_of_lt hφ_pos
        · have hZ' : (6 : ℝ) * (16 - (j : ℝ)) * 100000000 ≤
              (12 - (mlo : ℝ)) * 25358 * 31415 := by exact_mod_cast hZ
          have h12_pos : (0 : ℝ) < 12 - (mlo : ℝ) := by
            have : mlo < 12 := by
              by_contra hge
              have hm12 : mlo = 12 := by omega
              rw [hm12] at hZ; omega
            exact sub_pos.mpr (by exact_mod_cast this)
          have hProd : (25358 / 10000 : ℝ) * (31415 / 10000) < s2RndCLoop r_tube * Real.pi :=
            mul_lt_mul'' hc_lo hpi_gt (by norm_num) (by norm_num)
          have hProd2 : ((12 - (mlo : ℝ)) / 12) * ((25358 / 10000) * (31415 / 10000)) <
              ((12 - (mlo : ℝ)) / 12) * (s2RndCLoop r_tube * Real.pi) :=
            mul_lt_mul_of_pos_left hProd (by positivity)
          have hSub : 38 - s ≤ (16 - (j : ℝ)) / 2 := by linarith [hs_win.1]
          have hEq : s2RndCLoop r_tube * (Real.pi - φ) = 38 - s := by linarith [hs_aff]
          have hLt : s2RndCLoop r_tube * (Real.pi - φ) < s2RndCLoop r_tube * ((12 - (mlo : ℝ)) * Real.pi / 12) := by
            linarith
          have hCancel : Real.pi - φ < (12 - (mlo : ℝ)) * Real.pi / 12 :=
            lt_of_mul_lt_mul_left hLt (by linarith)
          linarith
      have hφ_sec_hi : φ ≤ (mhi : ℝ) * Real.pi / 12 := by
        by_cases hm12 : mhi = 12
        · rw [hm12]; push_cast; linarith
        · rcases hSecHiZ with h12 | hZ
          · exact absurd h12 hm12
          · have hZ' : (12 - (mhi : ℝ)) * 25363 * 31416 ≤
                (6 : ℝ) * (15 - (j : ℝ)) * 100000000 := by exact_mod_cast hZ
            have h12_pos : (0 : ℝ) < 12 - (mhi : ℝ) := by
              have hlt12 : mhi < 12 := Nat.lt_of_le_of_ne hmhi_12 hm12
              exact sub_pos.mpr (by exact_mod_cast hlt12)
            have hProd : s2RndCLoop r_tube * Real.pi < (25363 / 10000 : ℝ) * (31416 / 10000) :=
              mul_lt_mul'' hc_hi hpi_lt (by linarith) (by linarith)
            have hProd2 : ((12 - (mhi : ℝ)) / 12) * (s2RndCLoop r_tube * Real.pi) <
                ((12 - (mhi : ℝ)) / 12) * ((25363 / 10000) * (31416 / 10000)) :=
              mul_lt_mul_of_pos_left hProd (by positivity)
            have hSub : (15 - (j : ℝ)) / 2 ≤ 38 - s := by linarith [hs_win.2]
            have hEq : s2RndCLoop r_tube * (Real.pi - φ) = 38 - s := by linarith [hs_aff]
            have hLt : s2RndCLoop r_tube * ((12 - (mhi : ℝ)) * Real.pi / 12) < s2RndCLoop r_tube * (Real.pi - φ) := by
              linarith
            have hCancel : (12 - (mhi : ℝ)) * Real.pi / 12 < Real.pi - φ :=
              lt_of_mul_lt_mul_left hLt (by linarith)
            linarith

      
      obtain ⟨_, hT_lo_chi, hT_lo_s, hT_lo_shi, hT_lo_snn⟩ := hTrigGrid mlo (by omega)
      obtain ⟨hT_hi_clo, _, hT_hi_s, hT_hi_shi, hT_hi_snn⟩ := hTrigGrid mhi hmhi_12
      have hcos_bds : (cLoF mhi : ℝ) / 4000 ≤ Real.cos φ ∧ Real.cos φ ≤ (cHiF mlo : ℝ) / 4000 := by
        have hAnti := Real.strictAntiOn_cos.antitoneOn
        have hmlo12 : (mlo : ℝ) ≤ 12 := by exact_mod_cast (le_trans hmlo_hi hmhi_12)
        have hmhi12 : (mhi : ℝ) ≤ 12 := by exact_mod_cast hmhi_12
        have hlo_mem : (mlo : ℝ) * Real.pi / 12 ∈ Set.Icc 0 Real.pi := by
          refine ⟨by positivity, ?_⟩
          have := mul_le_mul_of_nonneg_right hmlo12 (le_of_lt hpi_pos)
          linarith
        have hhi_mem : (mhi : ℝ) * Real.pi / 12 ∈ Set.Icc 0 Real.pi := by
          refine ⟨by positivity, ?_⟩
          have := mul_le_mul_of_nonneg_right hmhi12 (le_of_lt hpi_pos)
          linarith
        have hφ_mem : φ ∈ Set.Icc 0 Real.pi := ⟨le_of_lt hφ_pos, hφ_le_pi⟩
        exact ⟨le_trans hT_hi_clo (hAnti hφ_mem hhi_mem hφ_sec_hi),
          le_trans (hAnti hlo_mem hφ_mem hφ_sec_lo) hT_lo_chi⟩
      have hGridPi_le : ∀ (m : ℕ) (c : ℝ), (m : ℝ) ≤ c → (m : ℝ) * Real.pi / 12 ≤ c * Real.pi / 12 := by
        intro m c hmc
        have := mul_le_mul_of_nonneg_right hmc (le_of_lt hpi_pos)
        linarith
      have hGridPi_ge : ∀ (m : ℕ) (c : ℝ), c ≤ (m : ℝ) → c * Real.pi / 12 ≤ (m : ℝ) * Real.pi / 12 := by
        intro m c hcm
        have := mul_le_mul_of_nonneg_right hcm (le_of_lt hpi_pos)
        linarith
      let syPair : ℤ × ℤ :=
        if mhi ≤ 6 then (sLoF mlo, sHiF mhi)
        else if 6 ≤ mlo then (sLoF mhi, sHiF mlo)
        else (min (sLoF mlo) (sLoF mhi), 4000)
      have hsin_bds : 0 ≤ (syPair.1 : ℝ) ∧
          (syPair.1 : ℝ) / 4000 ≤ Real.sin φ ∧ Real.sin φ ≤ (syPair.2 : ℝ) / 4000 := by
        have hnn1 : (0 : ℝ) ≤ (sLoF mlo : ℝ) := by exact_mod_cast hT_lo_snn
        have hnn2 : (0 : ℝ) ≤ (sLoF mhi : ℝ) := by exact_mod_cast hT_hi_snn
        dsimp only [syPair]
        split_ifs with hc1 hc2
        · have hmhi6 : (mhi : ℝ) * Real.pi / 12 ≤ Real.pi / 2 := by
            linarith [hGridPi_le mhi 6 (by exact_mod_cast hc1)]
          have hmlo6 : (mlo : ℝ) * Real.pi / 12 ≤ Real.pi / 2 := by
            linarith [hGridPi_le mlo 6 (by exact_mod_cast le_trans hmlo_hi hc1)]
          have hlo_m : (mlo : ℝ) * Real.pi / 12 ∈ Set.Icc 0 (Real.pi / 2) := ⟨by positivity, hmlo6⟩
          have hhi_m : (mhi : ℝ) * Real.pi / 12 ∈ Set.Icc 0 (Real.pi / 2) := ⟨by positivity, hmhi6⟩
          have hφ_m : φ ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_of_lt hφ_pos, le_trans hφ_sec_hi hmhi6⟩
          exact ⟨hnn1,
            le_trans hT_lo_s (hSinMonoIcc hlo_m hφ_m hφ_sec_lo),
            le_trans (hSinMonoIcc hφ_m hhi_m hφ_sec_hi) hT_hi_shi⟩
        · have hmlo6 : Real.pi / 2 ≤ (mlo : ℝ) * Real.pi / 12 := by
            linarith [hGridPi_ge mlo 6 (by exact_mod_cast hc2)]
          have hmhi6 : Real.pi / 2 ≤ (mhi : ℝ) * Real.pi / 12 := by
            linarith [hGridPi_ge mhi 6 (by exact_mod_cast le_trans hc2 hmlo_hi)]
          have hmlo12 : (mlo : ℝ) * Real.pi / 12 ≤ Real.pi := by
            linarith [hGridPi_le mlo 12 (by exact_mod_cast le_trans hmlo_hi hmhi_12)]
          have hmhi12 : (mhi : ℝ) * Real.pi / 12 ≤ Real.pi := by
            linarith [hGridPi_le mhi 12 (by exact_mod_cast hmhi_12)]
          have hlo_m : (mlo : ℝ) * Real.pi / 12 ∈ Set.Icc (Real.pi / 2) Real.pi := ⟨hmlo6, hmlo12⟩
          have hhi_m : (mhi : ℝ) * Real.pi / 12 ∈ Set.Icc (Real.pi / 2) Real.pi := ⟨hmhi6, hmhi12⟩
          have hφ_m : φ ∈ Set.Icc (Real.pi / 2) Real.pi := ⟨le_trans hmlo6 hφ_sec_lo, hφ_le_pi⟩
          exact ⟨hnn2,
            le_trans hT_hi_s (hSinAntiIcc hφ_m hhi_m hφ_sec_hi),
            le_trans (hSinAntiIcc hlo_m hφ_m hφ_sec_lo) hT_lo_shi⟩
        · have hc1' : 6 ≤ mhi := by omega
          have hc2' : mlo ≤ 6 := by omega
          have hmin_nn : (0 : ℝ) ≤ ((min (sLoF mlo) (sLoF mhi) : ℤ) : ℝ) := by
            rw [Int.cast_min]; exact le_min hnn1 hnn2
          refine ⟨hmin_nn, ?_, by linarith [Real.sin_le_one φ]⟩
          rw [Int.cast_min]
          by_cases hφ2 : φ ≤ Real.pi / 2
          · have hmlo6 : (mlo : ℝ) * Real.pi / 12 ≤ Real.pi / 2 := by
              linarith [hGridPi_le mlo 6 (by exact_mod_cast hc2')]
            have hlo_m : (mlo : ℝ) * Real.pi / 12 ∈ Set.Icc 0 (Real.pi / 2) := ⟨by positivity, hmlo6⟩
            have hφ_m : φ ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_of_lt hφ_pos, hφ2⟩
            have h1 := le_trans hT_lo_s (hSinMonoIcc hlo_m hφ_m hφ_sec_lo)
            have hle_m : min (sLoF mlo : ℝ) (sLoF mhi : ℝ) ≤ (sLoF mlo : ℝ) := min_le_left _ _
            linarith
          · have hφ2' : Real.pi / 2 < φ := not_le.mp hφ2
            have hmhi6 : Real.pi / 2 ≤ (mhi : ℝ) * Real.pi / 12 := by
              linarith [hGridPi_ge mhi 6 (by exact_mod_cast hc1')]
            have hmhi12 : (mhi : ℝ) * Real.pi / 12 ≤ Real.pi := by
              linarith [hGridPi_le mhi 12 (by exact_mod_cast hmhi_12)]
            have hhi_m : (mhi : ℝ) * Real.pi / 12 ∈ Set.Icc (Real.pi / 2) Real.pi := ⟨hmhi6, hmhi12⟩
            have hφ_m : φ ∈ Set.Icc (Real.pi / 2) Real.pi := ⟨le_of_lt hφ2', hφ_le_pi⟩
            have h1 := le_trans hT_hi_s (hSinAntiIcc hφ_m hhi_m hφ_sec_hi)
            have hle_m : min (sLoF mlo : ℝ) (sLoF mhi : ℝ) ≤ (sLoF mhi : ℝ) := min_le_right _ _
            linarith

      let xs := R_arc * Real.cos φ
      let ys := R_arc * Real.sin φ
      have hxs_box : (X_lo : ℝ) / 8192000 ≤ xs ∧ xs ≤ (X_hi : ℝ) / 8192000 := by
        rw [hXlo_def, hXhi_def, Int.cast_min, Int.cast_max]
        push_cast; dsimp [xs]
        have hR_pos : 0 ≤ R_arc := by linarith
        have h1 : R_arc * ((cLoF mhi : ℝ) / 4000) ≤ R_arc * Real.cos φ :=
          mul_le_mul_of_nonneg_left hcos_bds.1 hR_pos
        have h2 : R_arc * Real.cos φ ≤ R_arc * ((cHiF mlo : ℝ) / 4000) :=
          mul_le_mul_of_nonneg_left hcos_bds.2 hR_pos
        constructor
        · by_cases hc : (0 : ℝ) ≤ (cLoF mhi : ℝ)
          · have hmin : min (1535 * (cLoF mhi : ℝ)) (1536 * (cLoF mhi : ℝ)) ≤
                1535 * (cLoF mhi : ℝ) := min_le_left _ _
            have hm := mul_le_mul_of_nonneg_right hR_lo (show (0 : ℝ) ≤ (cLoF mhi : ℝ) / 4000 by positivity)
            linarith
          · have hmin : min (1535 * (cLoF mhi : ℝ)) (1536 * (cLoF mhi : ℝ)) ≤
                1536 * (cLoF mhi : ℝ) := min_le_right _ _
            have hc' : (cLoF mhi : ℝ) / 4000 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hc)) (by norm_num)
            have hm := mul_le_mul_of_nonpos_right hR_hi hc'
            linarith
        · by_cases hc : (0 : ℝ) ≤ (cHiF mlo : ℝ)
          · have hmax : 1536 * (cHiF mlo : ℝ) ≤
                max (1535 * (cHiF mlo : ℝ)) (1536 * (cHiF mlo : ℝ)) := le_max_right _ _
            have hm := mul_le_mul_of_nonneg_right hR_hi (show (0 : ℝ) ≤ (cHiF mlo : ℝ) / 4000 by positivity)
            linarith
          · have hmax : 1535 * (cHiF mlo : ℝ) ≤
                max (1535 * (cHiF mlo : ℝ)) (1536 * (cHiF mlo : ℝ)) := le_max_left _ _
            have hc' : (cHiF mlo : ℝ) / 4000 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hc)) (by norm_num)
            have hm := mul_le_mul_of_nonpos_right hR_lo hc'
            linarith
      have hys_box : (Y_lo : ℝ) / 8192000 ≤ ys ∧ ys ≤ (Y_hi : ℝ) / 8192000 := by
        change Y_lo = 1535 * syPair.1 ∧ Y_hi = 1536 * syPair.2 at hY_defs
        rw [hY_defs.1, hY_defs.2]; push_cast; dsimp [ys]
        have hs0 : 0 ≤ (syPair.1 : ℝ) / 4000 := div_nonneg hsin_bds.1 (by norm_num)
        have hm1 : (1535 / 2048) * ((syPair.1 : ℝ) / 4000) ≤ R_arc * Real.sin φ :=
          mul_le_mul hR_lo hsin_bds.2.1 hs0 (by linarith)
        have hm2 : R_arc * Real.sin φ ≤ (3 / 4) * ((syPair.2 : ℝ) / 4000) :=
          mul_le_mul hR_hi hsin_bds.2.2 (le_trans hs0 hsin_bds.2.1) (by norm_num)
        exact ⟨by linarith, by linarith⟩

      
      have hBaryRot : ∃ w1 w2 w3 τ_d : ℝ,
          0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧ w1 + w2 + w3 = 1 ∧
          0 ≤ τ_d ∧ τ_d ≤ 1 ∧
          (p_rot_fn θ) 0 = w1 * ((P1.1 : ℝ) / 65536) + w2 * ((P2.1 : ℝ) / 65536) + w3 * ((P3.1 : ℝ) / 65536) ∧
          (p_rot_fn θ) 1 = w1 * ((P1.2 : ℝ) / 65536) + w2 * ((P2.2 : ℝ) / 65536) + w3 * ((P3.2 : ℝ) / 65536) ∧
          (deriv γ_rot s) 0 = (1 - τ_d) * ((d1.1 : ℝ) / 64) + τ_d * ((d2.1 : ℝ) / 64) ∧
          (deriv γ_rot s) 1 = (1 - τ_d) * ((d1.2 : ℝ) / 64) + τ_d * ((d2.2 : ℝ) / 64) := by
        rcases hCasesPD with
          ⟨hj0, hP1, hP2, hP3, hd1_eq, hd2_eq⟩ |
          ⟨hj0, hj_odd, hP1, hP2, hP3, hd1_eq, hd2_eq⟩ |
          ⟨hj0, hj_even, hP1, hP2, hP3, hd1_eq, hd2_eq⟩
        · have hs05 : s ≤ 30 + 1 / 2 := by simpa [hj0] using hs_win.2
          obtain ⟨hseg_p, hseg_d⟩ := hRotSeg s ⟨hs_lo_eps, hs05⟩
          refine ⟨1 - 2 * (s - 30), 2 * (s - 30), 0, 0, by linarith, by linarith, le_rfl,
            by ring, le_rfl, zero_le_one, ?_, ?_, ?_, ?_⟩
          · rw [hp_rot_eq θ, hseg_p, hMk0, hP3, hP1, hP2, hqLoop0, hqLoop1]; norm_num; ring
          · rw [hp_rot_eq θ, hseg_p, hMk1, hP3, hP1, hP2, hqLoop0, hqLoop1]; norm_num; ring
          · rw [hseg_d, hMk0, hd2_eq, hd1_eq, hqLoop0, hqLoop1]; norm_num
          · rw [hseg_d, hMk1, hd2_eq, hd1_eq, hqLoop0, hqLoop1]; norm_num
        · let idx := (j + 1) / 2
          let k := 30 + idx
          have hidx_bds : 1 ≤ idx ∧ idx ≤ 8 := by omega
          have hk_bds : 31 ≤ k ∧ k ≤ 38 := by omega
          have hj_rel : j = 2 * idx - 1 := by omega
          have hs_k : s ∈ Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
            have h1 : (j : ℝ) = 2 * (idx : ℝ) - 1 := by
              rw [hj_rel, Nat.cast_sub (by omega)]; push_cast; ring
            have hk_r : (k : ℝ) = 30 + (idx : ℝ) := by dsimp [k]; push_cast; ring
            exact ⟨by linarith [hs_win.1], by linarith [hs_win.2]⟩
          have hs_le_k : s ≤ (k : ℝ) := by
            have h1 : (j : ℝ) = 2 * (idx : ℝ) - 1 := by
              rw [hj_rel, Nat.cast_sub (by omega)]; push_cast; ring
            have hk_r : (k : ℝ) = 30 + (idx : ℝ) := by dsimp [k]; push_cast; ring
            linarith [hs_win.2]
          obtain ⟨hcp, hcd⟩ := hRotCorner k hk_bds.1 hk_bds.2 s hs_k
          let u := s - (k : ℝ)
          let a := smoothAbs s2RndEps u
          let τ := symmStep ((u + s2RndEps) / (2 * s2RndEps))
          have hu_bds : -1 / 2 ≤ u ∧ u ≤ 0 := ⟨by dsimp [u]; linarith [hs_k.1], by dsimp [u]; linarith⟩
          have ha_ge : -u ≤ a := by
            have h := hAbs_ge_abs u; rw [abs_of_nonpos hu_bds.2] at h; exact h
          let w1 := a - u
          let w3 := 512 * (a + u)
          let w2 := 1 - a + u - w3
          have hw2_nn : 0 ≤ w2 := by
            dsimp [w2, w3]
            by_cases hue : u ≤ -s2RndEps
            · have ha_eq : a = -u := by
                dsimp [a]; rw [← hAbs_even u]; exact hAbs_of_ge (-u) (by linarith)
              rw [ha_eq]; linarith [hu_bds.1]
            · have hue' : -s2RndEps < u := not_le.mp hue
              have ha_le : a ≤ 1 / 1024 :=
                (hAbs_le_eps u (abs_le.mpr ⟨by linarith, by linarith [hu_bds.2]⟩)).trans_eq hEpsVal
              have hue_num : -(1 / 1024 : ℝ) < u := by rwa [hEpsVal] at hue'
              linarith
          have hvp := hRotV_loop (k - 1) (by omega) (by omega)
          have hvc := hRotV_loop k (by omega) (by omega)
          have hvn := hRotV_loop (k + 1) (by omega) (by omega)
          have hsub1 : k - 1 - 30 = idx - 1 := by omega
          have hsub2 : k - 30 = idx := by omega
          have hsub3 : k + 1 - 30 = idx + 1 := by omega
          rw [hsub1] at hvp; rw [hsub2] at hvc; rw [hsub3] at hvn
          refine ⟨w1, w2, w3, τ, by dsimp [w1]; linarith, hw2_nn, by dsimp [w3]; linarith,
            by dsimp [w1, w2, w3]; ring, (hSymmBounds _).1, (hSymmBounds _).2, ?_, ?_, ?_, ?_⟩
          · rw [hp_rot_eq θ, hcp, hP1, hP2, hP3]
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              hvp, hvc, hvn, hMk0]
            push_cast; dsimp [w1, w2, w3, u, a]; ring
          · rw [hp_rot_eq θ, hcp, hP1, hP2, hP3]
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              hvp, hvc, hvn, hMk1]
            push_cast; dsimp [w1, w2, w3, u, a]; ring
          · rw [hcd, hd1_eq, hd2_eq]
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              hvp, hvc, hvn, hMk0]
            push_cast; dsimp [τ, u]; ring
          · rw [hcd, hd1_eq, hd2_eq]
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              hvp, hvc, hvn, hMk1]
            push_cast; dsimp [τ, u]; ring
        · let idx := j / 2
          let k := 30 + idx
          have hidx_bds : 1 ≤ idx ∧ idx ≤ 7 := by omega
          have hk_bds : 31 ≤ k ∧ k ≤ 37 := by omega
          have hj_rel : j = 2 * idx := by omega
          have hs_k : s ∈ Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
            have h1 : (j : ℝ) = 2 * (idx : ℝ) := by rw [hj_rel]; push_cast; ring
            have hk_r : (k : ℝ) = 30 + (idx : ℝ) := by dsimp [k]; push_cast; ring
            exact ⟨by linarith [hs_win.1], by linarith [hs_win.2]⟩
          have hk_le_s : (k : ℝ) ≤ s := by
            have h1 : (j : ℝ) = 2 * (idx : ℝ) := by rw [hj_rel]; push_cast; ring
            have hk_r : (k : ℝ) = 30 + (idx : ℝ) := by dsimp [k]; push_cast; ring
            linarith [hs_win.1]
          obtain ⟨hcp, hcd⟩ := hRotCorner k hk_bds.1 (by omega) s hs_k
          let u := s - (k : ℝ)
          let a := smoothAbs s2RndEps u
          let τ := symmStep ((u + s2RndEps) / (2 * s2RndEps))
          have hu_bds : 0 ≤ u ∧ u ≤ 1 / 2 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith [hs_k.2]⟩
          have ha_ge : u ≤ a := by
            have h := hAbs_ge_abs u; rw [abs_of_nonneg hu_bds.1] at h; exact h
          let w1 := 512 * (a - u)
          let w3 := a + u
          let w2 := 1 - a - u - w1
          have hw2_nn : 0 ≤ w2 := by
            dsimp [w2, w1]
            by_cases hue : s2RndEps ≤ u
            · have ha_eq : a = u := hAbs_of_ge u hue
              rw [ha_eq]; linarith [hu_bds.2]
            · have hue' : u < s2RndEps := not_le.mp hue
              have ha_le : a ≤ 1 / 1024 :=
                (hAbs_le_eps u (abs_le.mpr ⟨by linarith [hr_pos, hu_bds.1, (show (0 : ℝ) < s2RndEps by rw [hEpsVal]; norm_num)],
                  le_of_lt hue'⟩)).trans_eq hEpsVal
              have hue_num : u < 1 / 1024 := by rwa [hEpsVal] at hue'
              linarith [hu_bds.1]
          have hvp := hRotV_loop (k - 1) (by omega) (by omega)
          have hvc := hRotV_loop k (by omega) (by omega)
          have hvn := hRotV_loop (k + 1) (by omega) (by omega)
          have hsub1 : k - 1 - 30 = idx - 1 := by omega
          have hsub2 : k - 30 = idx := by omega
          have hsub3 : k + 1 - 30 = idx + 1 := by omega
          rw [hsub1] at hvp; rw [hsub2] at hvc; rw [hsub3] at hvn
          refine ⟨w1, w2, w3, τ, by dsimp [w1]; linarith, hw2_nn, by dsimp [w3]; linarith,
            by dsimp [w1, w2, w3]; ring, (hSymmBounds _).1, (hSymmBounds _).2, ?_, ?_, ?_, ?_⟩
          · rw [hp_rot_eq θ, hcp, hP1, hP2, hP3]
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              hvp, hvc, hvn, hMk0]
            push_cast; dsimp [w1, w2, w3, u, a]; ring
          · rw [hp_rot_eq θ, hcp, hP1, hP2, hP3]
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              hvp, hvc, hvn, hMk1]
            push_cast; dsimp [w1, w2, w3, u, a]; ring
          · rw [hcd, hd1_eq, hd2_eq]
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              hvp, hvc, hvn, hMk0]
            push_cast; dsimp [τ, u]; ring
          · rw [hcd, hd1_eq, hd2_eq]
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              hvp, hvc, hvn, hMk1]
            push_cast; dsimp [τ, u]; ring

      obtain ⟨w1, w2, w3, τ_d, hw1, hw2, hw3, hw_sum, hτ0, hτ1, hxr_eq, hyr_eq, hdxr_s, hdyr_s⟩ := hBaryRot
      let xr := (p_rot_fn θ) 0
      let yr := (p_rot_fn θ) 1
      let Dxr := (deriv γ_rot s) 0
      let Dyr := (deriv γ_rot s) 1

      
      let M_proj : ℤ :=
        min (N.1 * P1.1 + N.2 * P1.2)
          (min (N.1 * P2.1 + N.2 * P2.2) (N.1 * P3.1 + N.2 * P3.2))
      have hM1 : (M_proj : ℝ) ≤ (N.1 : ℝ) * (P1.1 : ℝ) + (N.2 : ℝ) * (P1.2 : ℝ) := by
        exact_mod_cast (min_le_left _ _)
      have hM2 : (M_proj : ℝ) ≤ (N.1 : ℝ) * (P2.1 : ℝ) + (N.2 : ℝ) * (P2.2 : ℝ) := by
        exact_mod_cast (le_trans (min_le_right _ _) (min_le_left _ _))
      have hM3 : (M_proj : ℝ) ≤ (N.1 : ℝ) * (P3.1 : ℝ) + (N.2 : ℝ) * (P3.2 : ℝ) := by
        exact_mod_cast (le_trans (min_le_right _ _) (min_le_right _ _))
      have hM_pos_r : (0 : ℝ) < (M_proj : ℝ) := by exact_mod_cast hM_pos
      have hN_pos_r : (0 : ℝ) < (N.1 : ℝ) ^ 2 + (N.2 : ℝ) ^ 2 := by
        have : (0 : ℝ) < (N.1 : ℝ) * (N.1 : ℝ) + (N.2 : ℝ) * (N.2 : ℝ) := by exact_mod_cast hN_pos
        linarith
      have hLag_r : 107 * ((N.1 : ℝ) ^ 2 + (N.2 : ℝ) ^ 2) * (65536 : ℝ) ^ 2 ≤ 200 * (M_proj : ℝ) ^ 2 := by
        have h : (107 : ℝ) * ((N.1 : ℝ) * (N.1 : ℝ) + (N.2 : ℝ) * (N.2 : ℝ)) * 4294967296 ≤
            200 * (M_proj : ℝ) * (M_proj : ℝ) := by exact_mod_cast hLagZ
        linarith
      have hProjRot : (M_proj : ℝ) / 65536 ≤ (N.1 : ℝ) * xr + (N.2 : ℝ) * yr := by
        dsimp [xr, yr]; rw [hxr_eq, hyr_eq]
        have hLin : (N.1 : ℝ) * (w1 * ((P1.1 : ℝ) / 65536) + w2 * ((P2.1 : ℝ) / 65536) + w3 * ((P3.1 : ℝ) / 65536)) +
            (N.2 : ℝ) * (w1 * ((P1.2 : ℝ) / 65536) + w2 * ((P2.2 : ℝ) / 65536) + w3 * ((P3.2 : ℝ) / 65536)) =
            (w1 * ((N.1 : ℝ) * (P1.1 : ℝ) + (N.2 : ℝ) * (P1.2 : ℝ)) +
             w2 * ((N.1 : ℝ) * (P2.1 : ℝ) + (N.2 : ℝ) * (P2.2 : ℝ)) +
             w3 * ((N.1 : ℝ) * (P3.1 : ℝ) + (N.2 : ℝ) * (P3.2 : ℝ))) / 65536 := by ring
        have hGe := hBary3Ge w1 w2 w3 (M_proj : ℝ) _ _ _ hw1 hw2 hw3 hw_sum hM1 hM2 hM3
        rw [hLin]; linarith
      have hRotSq_lo : 107 / 200 ≤ xr ^ 2 + yr ^ 2 :=
        hLagrangeBound (N.1 : ℝ) (N.2 : ℝ) (M_proj : ℝ) xr yr hN_pos_r hM_pos_r hLag_r hProjRot

      have hRotSq_hi : xr ^ 2 + yr ^ 2 ≤ 57 / 100 := by
        rcases hPtNormZ with ⟨hN1, hN2, hN3⟩
        have hN1r : ((P1.1 : ℝ) / 65536) ^ 2 + ((P1.2 : ℝ) / 65536) ^ 2 ≤ 57 / 100 := by
          have : (100 : ℝ) * ((P1.1 : ℝ) * (P1.1 : ℝ) + (P1.2 : ℝ) * (P1.2 : ℝ)) ≤ 57 * 4294967296 := by
            exact_mod_cast hN1
          linarith
        have hN2r : ((P2.1 : ℝ) / 65536) ^ 2 + ((P2.2 : ℝ) / 65536) ^ 2 ≤ 57 / 100 := by
          have : (100 : ℝ) * ((P2.1 : ℝ) * (P2.1 : ℝ) + (P2.2 : ℝ) * (P2.2 : ℝ)) ≤ 57 * 4294967296 := by
            exact_mod_cast hN2
          linarith
        have hN3r : ((P3.1 : ℝ) / 65536) ^ 2 + ((P3.2 : ℝ) / 65536) ^ 2 ≤ 57 / 100 := by
          have : (100 : ℝ) * ((P3.1 : ℝ) * (P3.1 : ℝ) + (P3.2 : ℝ) * (P3.2 : ℝ)) ≤ 57 * 4294967296 := by
            exact_mod_cast hN3
          linarith
        dsimp [xr, yr]; rw [hxr_eq, hyr_eq]
        exact hBary3SqBound w1 w2 w3 _ _ _ _ _ _ (57 / 100) hw1 hw2 hw3 hw_sum hN1r hN2r hN3r

      have hDotPt : ∀ Pq : ℤ × ℤ,
          (19 * 8192000 * 65536 ≤ 50 * (X_lo * Pq.1 + Y_lo * Pq.2)) →
          (19 * 8192000 * 65536 ≤ 50 * (X_lo * Pq.1 + Y_hi * Pq.2)) →
          (19 * 8192000 * 65536 ≤ 50 * (X_hi * Pq.1 + Y_lo * Pq.2)) →
          (19 * 8192000 * 65536 ≤ 50 * (X_hi * Pq.1 + Y_hi * Pq.2)) →
          19 / 50 ≤ ((Pq.1 : ℝ) / 65536) * xs + ((Pq.2 : ℝ) / 65536) * ys := by
        intro Pq h00 h01 h10 h11
        apply hRectGe xs ys ((X_lo : ℝ) / 8192000) ((X_hi : ℝ) / 8192000)
          ((Y_lo : ℝ) / 8192000) ((Y_hi : ℝ) / 8192000)
          ((Pq.1 : ℝ) / 65536) ((Pq.2 : ℝ) / 65536) (19 / 50)
          hxs_box.1 hxs_box.2 hys_box.1 hys_box.2
        · have h : (19 : ℝ) * 8192000 * 65536 ≤ 50 * ((X_lo : ℝ) * (Pq.1 : ℝ) + (Y_lo : ℝ) * (Pq.2 : ℝ)) := by exact_mod_cast h00
          linarith
        · have h : (19 : ℝ) * 8192000 * 65536 ≤ 50 * ((X_lo : ℝ) * (Pq.1 : ℝ) + (Y_hi : ℝ) * (Pq.2 : ℝ)) := by exact_mod_cast h01
          linarith
        · have h : (19 : ℝ) * 8192000 * 65536 ≤ 50 * ((X_hi : ℝ) * (Pq.1 : ℝ) + (Y_lo : ℝ) * (Pq.2 : ℝ)) := by exact_mod_cast h10
          linarith
        · have h : (19 : ℝ) * 8192000 * 65536 ≤ 50 * ((X_hi : ℝ) * (Pq.1 : ℝ) + (Y_hi : ℝ) * (Pq.2 : ℝ)) := by exact_mod_cast h11
          linarith

      rcases hDotZ with ⟨⟨hD00_1, hD00_2, hD00_3⟩, ⟨hD01_1, hD01_2, hD01_3⟩,
        ⟨hD10_1, hD10_2, hD10_3⟩, ⟨hD11_1, hD11_2, hD11_3⟩⟩
      have hDot1 := hDotPt P1 hD00_1 hD01_1 hD10_1 hD11_1
      have hDot2 := hDotPt P2 hD00_2 hD01_2 hD10_2 hD11_2
      have hDot3 := hDotPt P3 hD00_3 hD01_3 hD10_3 hD11_3
      have hDot_lo : 19 / 50 ≤ xs * xr + ys * yr := by
        dsimp [xr, yr]; rw [hxr_eq, hyr_eq]
        have hLin : xs * (w1 * ((P1.1 : ℝ) / 65536) + w2 * ((P2.1 : ℝ) / 65536) + w3 * ((P3.1 : ℝ) / 65536)) +
            ys * (w1 * ((P1.2 : ℝ) / 65536) + w2 * ((P2.2 : ℝ) / 65536) + w3 * ((P3.2 : ℝ) / 65536)) =
            w1 * (((P1.1 : ℝ) / 65536) * xs + ((P1.2 : ℝ) / 65536) * ys) +
            w2 * (((P2.1 : ℝ) / 65536) * xs + ((P2.2 : ℝ) / 65536) * ys) +
            w3 * (((P3.1 : ℝ) / 65536) * xs + ((P3.2 : ℝ) / 65536) * ys) := by ring
        rw [hLin]
        exact hBary3Ge w1 w2 w3 (19 / 50) _ _ _ hw1 hw2 hw3 hw_sum hDot1 hDot2 hDot3

      have hDetStdDir : ∀ dq : ℤ × ℤ,
          0 < X_lo * dq.2 - Y_lo * dq.1 →
          0 < X_lo * dq.2 - Y_hi * dq.1 →
          0 < X_hi * dq.2 - Y_lo * dq.1 →
          0 < X_hi * dq.2 - Y_hi * dq.1 →
          0 < xs * ((dq.2 : ℝ) / 64) - ys * ((dq.1 : ℝ) / 64) := by
        intro dq h00 h01 h10 h11
        have heq_goal : xs * ((dq.2 : ℝ) / 64) - ys * ((dq.1 : ℝ) / 64) =
            ((dq.2 : ℝ) / 64) * xs + (-((dq.1 : ℝ) / 64)) * ys := by ring
        rw [heq_goal]
        apply hRectGt0 xs ys ((X_lo : ℝ) / 8192000) ((X_hi : ℝ) / 8192000)
          ((Y_lo : ℝ) / 8192000) ((Y_hi : ℝ) / 8192000)
          ((dq.2 : ℝ) / 64) (-((dq.1 : ℝ) / 64))
          hxs_box.1 hxs_box.2 hys_box.1 hys_box.2
        · have r : (0 : ℝ) < (X_lo : ℝ) * (dq.2 : ℝ) - (Y_lo : ℝ) * (dq.1 : ℝ) := by exact_mod_cast h00
          have he : ((dq.2 : ℝ) / 64) * ((X_lo : ℝ) / 8192000) + (-((dq.1 : ℝ) / 64)) * ((Y_lo : ℝ) / 8192000) =
              ((X_lo : ℝ) * (dq.2 : ℝ) - (Y_lo : ℝ) * (dq.1 : ℝ)) / (64 * 8192000) := by ring
          rw [he]; positivity
        · have r : (0 : ℝ) < (X_lo : ℝ) * (dq.2 : ℝ) - (Y_hi : ℝ) * (dq.1 : ℝ) := by exact_mod_cast h01
          have he : ((dq.2 : ℝ) / 64) * ((X_lo : ℝ) / 8192000) + (-((dq.1 : ℝ) / 64)) * ((Y_hi : ℝ) / 8192000) =
              ((X_lo : ℝ) * (dq.2 : ℝ) - (Y_hi : ℝ) * (dq.1 : ℝ)) / (64 * 8192000) := by ring
          rw [he]; positivity
        · have r : (0 : ℝ) < (X_hi : ℝ) * (dq.2 : ℝ) - (Y_lo : ℝ) * (dq.1 : ℝ) := by exact_mod_cast h10
          have he : ((dq.2 : ℝ) / 64) * ((X_hi : ℝ) / 8192000) + (-((dq.1 : ℝ) / 64)) * ((Y_lo : ℝ) / 8192000) =
              ((X_hi : ℝ) * (dq.2 : ℝ) - (Y_lo : ℝ) * (dq.1 : ℝ)) / (64 * 8192000) := by ring
          rw [he]; positivity
        · have r : (0 : ℝ) < (X_hi : ℝ) * (dq.2 : ℝ) - (Y_hi : ℝ) * (dq.1 : ℝ) := by exact_mod_cast h11
          have he : ((dq.2 : ℝ) / 64) * ((X_hi : ℝ) / 8192000) + (-((dq.1 : ℝ) / 64)) * ((Y_hi : ℝ) / 8192000) =
              ((X_hi : ℝ) * (dq.2 : ℝ) - (Y_hi : ℝ) * (dq.1 : ℝ)) / (64 * 8192000) := by ring
          rw [he]; positivity

      rcases hDetStdZ with ⟨⟨hS00_1, hS00_2⟩, ⟨hS01_1, hS01_2⟩, ⟨hS10_1, hS10_2⟩, ⟨hS11_1, hS11_2⟩⟩
      have hStdD1 := hDetStdDir d1 hS00_1 hS01_1 hS10_1 hS11_1
      have hStdD2 := hDetStdDir d2 hS00_2 hS01_2 hS10_2 hS11_2
      have hDetStdRot_pos : 0 < xs * Dyr - ys * Dxr := by
        dsimp [Dxr, Dyr]; rw [hdxr_s, hdyr_s]
        have hLin : xs * ((1 - τ_d) * ((d1.2 : ℝ) / 64) + τ_d * ((d2.2 : ℝ) / 64)) -
            ys * ((1 - τ_d) * ((d1.1 : ℝ) / 64) + τ_d * ((d2.1 : ℝ) / 64)) =
            (1 - τ_d) * (xs * ((d1.2 : ℝ) / 64) - ys * ((d1.1 : ℝ) / 64)) +
            τ_d * (xs * ((d2.2 : ℝ) / 64) - ys * ((d2.1 : ℝ) / 64)) := by ring
        rw [hLin]; exact hConvPos τ_d _ _ hτ0 hτ1 hStdD1 hStdD2

      rcases hDetRotZ with ⟨⟨hR1_1, hR1_2⟩, ⟨hR2_1, hR2_2⟩, ⟨hR3_1, hR3_2⟩⟩
      have hRotDirPos : ∀ Pq dq : ℤ × ℤ, 0 < Pq.1 * dq.2 - Pq.2 * dq.1 →
          0 < ((Pq.1 : ℝ) / 65536) * ((dq.2 : ℝ) / 64) - ((Pq.2 : ℝ) / 65536) * ((dq.1 : ℝ) / 64) := by
        intro Pq dq h
        have hr : (0 : ℝ) < (Pq.1 : ℝ) * (dq.2 : ℝ) - (Pq.2 : ℝ) * (dq.1 : ℝ) := by exact_mod_cast h
        linarith
      have hDetRotRot_pos : 0 < xr * Dyr - yr * Dxr := by
        have h11 := hRotDirPos P1 d1 hR1_1
        have h12 := hRotDirPos P1 d2 hR1_2
        have h21 := hRotDirPos P2 d1 hR2_1
        have h22 := hRotDirPos P2 d2 hR2_2
        have h31 := hRotDirPos P3 d1 hR3_1
        have h32 := hRotDirPos P3 d2 hR3_2
        have hP1D : 0 < ((P1.1 : ℝ) / 65536) * Dyr - ((P1.2 : ℝ) / 65536) * Dxr := by
          dsimp [Dxr, Dyr]; rw [hdxr_s, hdyr_s]
          have : ((P1.1 : ℝ) / 65536) * ((1 - τ_d) * ((d1.2 : ℝ) / 64) + τ_d * ((d2.2 : ℝ) / 64)) -
              ((P1.2 : ℝ) / 65536) * ((1 - τ_d) * ((d1.1 : ℝ) / 64) + τ_d * ((d2.1 : ℝ) / 64)) =
              (1 - τ_d) * (((P1.1 : ℝ) / 65536) * ((d1.2 : ℝ) / 64) - ((P1.2 : ℝ) / 65536) * ((d1.1 : ℝ) / 64)) +
              τ_d * (((P1.1 : ℝ) / 65536) * ((d2.2 : ℝ) / 64) - ((P1.2 : ℝ) / 65536) * ((d2.1 : ℝ) / 64)) := by ring
          rw [this]; exact hConvPos τ_d _ _ hτ0 hτ1 h11 h12
        have hP2D : 0 < ((P2.1 : ℝ) / 65536) * Dyr - ((P2.2 : ℝ) / 65536) * Dxr := by
          dsimp [Dxr, Dyr]; rw [hdxr_s, hdyr_s]
          have : ((P2.1 : ℝ) / 65536) * ((1 - τ_d) * ((d1.2 : ℝ) / 64) + τ_d * ((d2.2 : ℝ) / 64)) -
              ((P2.2 : ℝ) / 65536) * ((1 - τ_d) * ((d1.1 : ℝ) / 64) + τ_d * ((d2.1 : ℝ) / 64)) =
              (1 - τ_d) * (((P2.1 : ℝ) / 65536) * ((d1.2 : ℝ) / 64) - ((P2.2 : ℝ) / 65536) * ((d1.1 : ℝ) / 64)) +
              τ_d * (((P2.1 : ℝ) / 65536) * ((d2.2 : ℝ) / 64) - ((P2.2 : ℝ) / 65536) * ((d2.1 : ℝ) / 64)) := by ring
          rw [this]; exact hConvPos τ_d _ _ hτ0 hτ1 h21 h22
        have hP3D : 0 < ((P3.1 : ℝ) / 65536) * Dyr - ((P3.2 : ℝ) / 65536) * Dxr := by
          dsimp [Dxr, Dyr]; rw [hdxr_s, hdyr_s]
          have : ((P3.1 : ℝ) / 65536) * ((1 - τ_d) * ((d1.2 : ℝ) / 64) + τ_d * ((d2.2 : ℝ) / 64)) -
              ((P3.2 : ℝ) / 65536) * ((1 - τ_d) * ((d1.1 : ℝ) / 64) + τ_d * ((d2.1 : ℝ) / 64)) =
              (1 - τ_d) * (((P3.1 : ℝ) / 65536) * ((d1.2 : ℝ) / 64) - ((P3.2 : ℝ) / 65536) * ((d1.1 : ℝ) / 64)) +
              τ_d * (((P3.1 : ℝ) / 65536) * ((d2.2 : ℝ) / 64) - ((P3.2 : ℝ) / 65536) * ((d2.1 : ℝ) / 64)) := by ring
          rw [this]; exact hConvPos τ_d _ _ hτ0 hτ1 h31 h32
        dsimp [xr, yr]; rw [hxr_eq, hyr_eq]
        have hLin : (w1 * ((P1.1 : ℝ) / 65536) + w2 * ((P2.1 : ℝ) / 65536) + w3 * ((P3.1 : ℝ) / 65536)) * Dyr -
            (w1 * ((P1.2 : ℝ) / 65536) + w2 * ((P2.2 : ℝ) / 65536) + w3 * ((P3.2 : ℝ) / 65536)) * Dxr =
            w1 * (((P1.1 : ℝ) / 65536) * Dyr - ((P1.2 : ℝ) / 65536) * Dxr) +
            w2 * (((P2.1 : ℝ) / 65536) * Dyr - ((P2.2 : ℝ) / 65536) * Dxr) +
            w3 * (((P3.1 : ℝ) / 65536) * Dyr - ((P3.2 : ℝ) / 65536) * Dxr) := by ring
        rw [hLin]; exact hBary3Pos w1 w2 w3 _ _ _ hw1 hw2 hw3 hw_sum hP1D hP2D hP3D

      
      have hStdSq : xs ^ 2 + ys ^ 2 = R_arc ^ 2 := by
        dsimp [xs, ys]
        calc (R_arc * Real.cos φ) ^ 2 + (R_arc * Real.sin φ) ^ 2
            = R_arc ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
          _ = R_arc ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hP0 : (P θ) 0 = (1 - lam) * xs + lam * xr := by
        change ((1 - lam) • K_std.curve θ + lam • p_rot_fn θ) 0 = _
        rw [hps_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0]; rfl
      have hP1 : (P θ) 1 = (1 - lam) * ys + lam * yr := by
        change ((1 - lam) • K_std.curve θ + lam • p_rot_fn θ) 1 = _
        rw [hps_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk1]; rfl
      obtain ⟨hShell_lo, hShell_hi⟩ :=
        hShellQuad lam xs ys xr yr hlam_lo hlam_hi
          (hStdSq.symm ▸ hR2_lo) (hStdSq.symm ▸ hR2_hi) hDot_lo hRotSq_lo hRotSq_hi
      have hEnv : P θ ∈ s2RndActEnv r_tube := by
        refine ⟨⟨?_, ?_, ?_, ?_⟩, Or.inl ⟨by rw [hP2], by rw [hP2]; norm_num⟩⟩
        · rw [hP0, hP1]; exact hShell_lo
        · rw [hP0, hP1]; exact hShell_hi
        · rw [hP2]; norm_num
        · rw [hP2]; norm_num
      have hdP0 : (deriv P θ) 0 = (1 - lam) * (-φ' * ys) + lam * (deriv (s2RndS47 r_tube) θ * Dxr) := by
        rw [hDerivP_eq θ, hps_der, hp_rot_deriv θ]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0]
        dsimp [ys, φ', φ, Dxr, s]; ring
      have hdP1 : (deriv P θ) 1 = (1 - lam) * (φ' * xs) + lam * (deriv (s2RndS47 r_tube) θ * Dyr) := by
        rw [hDerivP_eq θ, hps_der, hp_rot_deriv θ]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk1]
        rfl
      have hDet_id : (P θ) 0 * (deriv P θ) 1 - (P θ) 1 * (deriv P θ) 0 =
          (1 - lam) ^ 2 * (φ' * (xs ^ 2 + ys ^ 2)) +
          (1 - lam) * lam * (φ' * (xs * xr + ys * yr) + deriv (s2RndS47 r_tube) θ * (xs * Dyr - ys * Dxr)) +
          lam ^ 2 * (deriv (s2RndS47 r_tube) θ * (xr * Dyr - yr * Dxr)) := by
        rw [hP0, hP1, hdP0, hdP1]; ring
      refine ⟨hEnv, hP2, ?_⟩
      rw [hDet_id, hStdSq]
      have hTerm1 : 0 < φ' * R_arc ^ 2 := by positivity
      have hTerm2 : 0 < φ' * (xs * xr + ys * yr) + deriv (s2RndS47 r_tube) θ * (xs * Dyr - ys * Dxr) :=
        add_pos (mul_pos hφ'_pos (lt_of_lt_of_le (by norm_num) hDot_lo)) (mul_pos hs'_pos hDetStdRot_pos)
      have hTerm3 : 0 < deriv (s2RndS47 r_tube) θ * (xr * Dyr - yr * Dxr) :=
        mul_pos hs'_pos hDetRotRot_pos
      exact hQuadPos lam _ _ _ hlam_lo hlam_hi hTerm1 hTerm2 hTerm3
    · intro θ hθ
      obtain ⟨hps_eq, _⟩ := hKstd_arc θ ⟨hθ.1, le_of_lt hθ.2⟩
      let s := s2RndS47 r_tube θ
      let φ := φ_arc θ
      have hφ_pos : 0 < φ := by
        have hlt := @hSig_mono 0 ⟨le_rfl, by positivity⟩ (θ - Real.pi)
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (by linarith [hθ.1])
        rw [hSig0] at hlt; exact lt_trans hr_pos hlt
      have hφ_lt_pi : φ < Real.pi := by
        rw [← hSigPi4]
        exact hSig_mono ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          ⟨by positivity, by linarith⟩ (by linarith [hθ.2])
      have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_mem_Ioo ⟨hφ_pos, hφ_lt_pi⟩
      have hys_pos : 0 < R_arc * Real.sin φ := mul_pos (by linarith) hsin_pos
      have hs_lo : 30 + s2RndEps ≤ s := by
        have h17 : 30033 / 1000 < s2RndS47 r_tube (17 * Real.pi / 16) := hS47_17pi16.1
        have hm : s2RndS47 r_tube (17 * Real.pi / 16) ≤ s := hS47_mono.monotone hθ.1
        rw [hEpsVal]; linarith
      have hs_lt_38 : s < 38 := by rw [← hS47_5pi4]; exact hS47_mono hθ.2
      have hyr_pos : 0 < (γ_rot s) 1 := hRotY s ⟨hs_lo, hs_lt_38⟩
      change 0 < ((1 - lam) • K_std.curve θ + lam • γ_rot s) 1
      rw [hps_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk1]
      exact hConvPos lam _ _ hlam_lo hlam_hi hys_pos hyr_pos

  
  have hNorth_main : ∀ θ ∈ Set.Icc (13 * Real.pi / 16) (5 * Real.pi / 4),
      P θ ∈ s2RndActEnv r_tube ∧ (P θ) 2 = 0 ∧
      0 < (P θ) 0 * (deriv P θ) 1 - (P θ) 1 * (deriv P θ) 0 := by
    intro θ hθ
    by_cases h17 : θ ≤ 17 * Real.pi / 16
    · obtain ⟨h1, h2, _, h4⟩ := hNorth_neck θ ⟨hθ.1, h17⟩
      exact ⟨h1, h2, h4⟩
    · exact hNorth_arc.1 θ ⟨le_of_lt (not_le.mp h17), hθ.2⟩
  have hNorth_y : ∀ θ ∈ Set.Ico (13 * Real.pi / 16) (5 * Real.pi / 4), 0 < (P θ) 1 := by
    intro θ hθ
    by_cases h17 : θ ≤ 17 * Real.pi / 16
    · exact (hNorth_neck θ ⟨hθ.1, h17⟩).2.2.1
    · exact hNorth_arc.2 θ ⟨le_of_lt (not_le.mp h17), hθ.2⟩

  
  
  
  let a := 13 * Real.pi / 16
  let m := 5 * Real.pi / 4
  let b := 27 * Real.pi / 16
  have hab : a < b := by dsimp [a, b]; linarith
  have hRefl_c0 : ∀ p : R3, (s2RndReflectY p) 0 = p 0 := fun _ => rfl
  have hRefl_c1 : ∀ p : R3, (s2RndReflectY p) 1 = -p 1 := fun _ => rfl
  have hRefl_c2 : ∀ p : R3, (s2RndReflectY p) 2 = p 2 := fun _ => rfl
  have hRefl_invol : ∀ p : R3, s2RndReflectY (s2RndReflectY p) = p := by
    intro p; apply PiLp.ext; intro i; fin_cases i <;> simp [s2RndReflectY, BraidClosure.mkR3]
  have hRefl_env : ∀ p : R3, p ∈ s2RndActEnv r_tube → s2RndReflectY p ∈ s2RndActEnv r_tube := by
    rintro p ⟨⟨hr_lo, hr_hi, hz_lo, hz_hi⟩, hCases⟩
    refine ⟨⟨?_, ?_, hRefl_c2 p ▸ hz_lo, hRefl_c2 p ▸ hz_hi⟩, ?_⟩
    · rw [hRefl_c0, hRefl_c1, neg_sq]; exact hr_lo
    · rw [hRefl_c0, hRefl_c1, neg_sq]; exact hr_hi
    · rcases hCases with ⟨hz0, hz8⟩ | ⟨hz8, hx43, hy_lim⟩
      · left; exact ⟨hz0, hz8⟩
      · right; rw [hRefl_c2, hRefl_c0, hRefl_c1, abs_neg]; exact ⟨hz8, hx43, hy_lim⟩
  have hRefl_P_symm : ∀ θ ∈ Set.Icc a b, P θ = s2RndReflectY (P (5 * Real.pi / 2 - θ)) := by
    intro θ hθ
    have hEq := hRefl t θ hθ
    change P (5 * Real.pi / 2 - θ) = s2RndReflectY (P θ) at hEq
    rw [hEq, hRefl_invol]

  have hFull_env_z : ∀ θ ∈ Set.Icc a b, P θ ∈ s2RndActEnv r_tube ∧ (P θ) 2 = 0 := by
    intro θ hθ
    by_cases hm : θ ≤ m
    · exact ⟨(hNorth_main θ ⟨hθ.1, hm⟩).1, (hNorth_main θ ⟨hθ.1, hm⟩).2.1⟩
    · have hm' : m < θ := not_le.mp hm
      have hθ' : 5 * Real.pi / 2 - θ ∈ Set.Icc a m :=
        ⟨by dsimp [a, b] at hθ ⊢; linarith [hθ.2], by dsimp [m] at hm' ⊢; linarith⟩
      obtain ⟨he, hz, _⟩ := hNorth_main (5 * Real.pi / 2 - θ) hθ'
      rw [hRefl_P_symm θ hθ]
      exact ⟨hRefl_env _ he, by rw [hRefl_c2, hz]⟩

  have hMid_y0 : (P m) 1 = 0 := by
    have hm_mem : m ∈ Set.Icc a b := ⟨by dsimp [a, m]; linarith, by dsimp [m, b]; linarith⟩
    have hEq := hRefl t m hm_mem
    have h52 : 5 * Real.pi / 2 - m = m := by dsimp [m]; ring
    change P (5 * Real.pi / 2 - m) = s2RndReflectY (P m) at hEq
    rw [h52] at hEq
    have h1 := congrArg (fun p : R3 => p 1) hEq
    rw [hRefl_c1] at h1
    linarith
  have hSouth_y_neg : ∀ θ ∈ Set.Ioc m b, (P θ) 1 < 0 := by
    intro θ hθ
    have hθ_ab : θ ∈ Set.Icc a b := ⟨by dsimp [a, m] at hθ ⊢; linarith [hθ.1], hθ.2⟩
    have hθ' : 5 * Real.pi / 2 - θ ∈ Set.Ico a m :=
      ⟨by dsimp [a, b] at hθ ⊢; linarith [hθ.2], by dsimp [m] at hθ ⊢; linarith [hθ.1]⟩
    have hy' := hNorth_y (5 * Real.pi / 2 - θ) hθ'
    rw [hRefl_P_symm θ hθ_ab, hRefl_c1]
    linarith

  
  have hImm_north : ∀ θ ∈ Set.Icc a m, deriv P θ ≠ 0 := by
    intro θ hθ h0
    have hPos := (hNorth_main θ hθ).2.2
    rw [h0] at hPos
    simp at hPos
  let L_refl : R3 →L[ℝ] R3 :=
    ContinuousLinearMap.id ℝ R3 - ((2 : ℝ) • inscribedProjR3 1).smulRight e1
  have hL_eq : ∀ p : R3, L_refl p = s2RndReflectY p := by
    intro p
    have hp1 : inscribedProjR3 1 p = p 1 := rfl
    apply PiLp.ext; intro i
    fin_cases i <;>
      (change (ContinuousLinearMap.id ℝ R3 p - ((2 : ℝ) * (inscribedProjR3 1 p)) • e1) _ = _;
       rw [hp1]; simp [e1, s2RndReflectY, BraidClosure.mkR3]; try ring)
  have hL_invol : ∀ p : R3, L_refl (L_refl p) = p := by
    intro p; rw [hL_eq, hL_eq, hRefl_invol]
  have hDiffP : Differentiable ℝ P := hSmoothP.differentiable (by decide)
  have hDerivRefl : ∀ θ ∈ Set.Icc a b,
      deriv P θ = L_refl (-deriv P (5 * Real.pi / 2 - θ)) := by
    let g_refl : ℝ → R3 := fun u => L_refl (P (5 * Real.pi / 2 - u))
    let g_refl' : ℝ → R3 := fun u => L_refl (-deriv P (5 * Real.pi / 2 - u))
    have hEqR : ∀ u ∈ Set.Icc a b, P u = g_refl u := by
      intro u hu
      dsimp [g_refl]; rw [hL_eq]; exact hRefl_P_symm u hu
    have hDerR : ∀ u ∈ Set.Icc a b, HasDerivAt g_refl (g_refl' u) u := by
      intro u _
      have hd_in : HasDerivAt (fun x => P (5 * Real.pi / 2 - x))
          (-deriv P (5 * Real.pi / 2 - u)) u := by
        have h := (hDiffP (5 * Real.pi / 2 - u)).hasDerivAt.scomp u
          ((hasDerivAt_id u).const_sub (5 * Real.pi / 2))
        have hval : (-1 : ℝ) • deriv P (5 * Real.pi / 2 - u) = -deriv P (5 * Real.pi / 2 - u) :=
          neg_one_smul ℝ _
        rwa [hval] at h
      exact HasFDerivAt.comp_hasDerivAt u L_refl.hasFDerivAt hd_in
    exact hDerivIcc P g_refl g_refl' a b hDiffP hab hEqR hDerR

  have hFull_imm : ∀ θ ∈ Set.Icc a b, deriv P θ ≠ 0 := by
    intro θ hθ
    by_cases hm : θ ≤ m
    · exact hImm_north θ ⟨hθ.1, hm⟩
    · have hm' : m < θ := not_le.mp hm
      intro h0
      rw [hDerivRefl θ hθ] at h0
      have hApp := congrArg L_refl h0
      rw [hL_invol, ContinuousLinearMap.map_zero] at hApp
      have hθ' : 5 * Real.pi / 2 - θ ∈ Set.Icc a m :=
        ⟨by dsimp [a, b] at hθ ⊢; linarith [hθ.2], by dsimp [m] at hm' ⊢; linarith⟩
      exact hImm_north (5 * Real.pi / 2 - θ) hθ' (neg_eq_zero.mp hApp)

  
  let Q : ℝ → ℝ := fun θ => (P θ) 0 / (P θ) 1
  have hPx_cont : Continuous (fun θ => (P θ) 0) :=
    (inscribedProjR3 0).continuous.comp hSmoothP.continuous
  have hPy_cont : Continuous (fun θ => (P θ) 1) :=
    (inscribedProjR3 1).continuous.comp hSmoothP.continuous
  have hQ_contOn : ContinuousOn Q (Set.Ico a m) :=
    hPx_cont.continuousOn.div hPy_cont.continuousOn (fun θ hθ => ne_of_gt (hNorth_y θ hθ))
  have hQ_anti : StrictAntiOn Q (Set.Ico a m) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico a m) hQ_contOn
    intro θ hθ_int
    have hθ : θ ∈ Set.Ico a m := interior_subset hθ_int
    have hy_pos : 0 < (P θ) 1 := hNorth_y θ hθ
    have hdet_pos : 0 < (P θ) 0 * (deriv P θ) 1 - (P θ) 1 * (deriv P θ) 0 :=
      (hNorth_main θ ⟨hθ.1, le_of_lt hθ.2⟩).2.2
    have hdx : HasDerivAt (fun u => (P u) 0) ((deriv P θ) 0) θ :=
      hHasDerivCoord P (deriv P θ) θ 0 (hDiffP θ).hasDerivAt
    have hdy : HasDerivAt (fun u => (P u) 1) ((deriv P θ) 1) θ :=
      hHasDerivCoord P (deriv P θ) θ 1 (hDiffP θ).hasDerivAt
    have hdQ : HasDerivAt Q
        (((deriv P θ) 0 * (P θ) 1 - (P θ) 0 * (deriv P θ) 1) / ((P θ) 1) ^ 2) θ :=
      hdx.div hdy (ne_of_gt hy_pos)
    rw [hdQ.deriv]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hInj_north : Set.InjOn P (Set.Ico a m) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hEq
    have hQEq : Q θ₁ = Q θ₂ := by dsimp [Q]; rw [hEq]
    exact hQ_anti.injOn hθ₁ hθ₂ hQEq

  have hFull_inj : Set.InjOn P (Set.Icc a b) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hEq
    have hyEq : (P θ₁) 1 = (P θ₂) 1 := congrArg (fun p : R3 => p 1) hEq
    rcases lt_trichotomy θ₁ m with h1_lt | rfl | h1_gt <;>
    rcases lt_trichotomy θ₂ m with h2_lt | rfl | h2_gt
    · exact hInj_north ⟨hθ₁.1, h1_lt⟩ ⟨hθ₂.1, h2_lt⟩ hEq
    · have := hNorth_y θ₁ ⟨hθ₁.1, h1_lt⟩; linarith [hMid_y0]
    · have := hNorth_y θ₁ ⟨hθ₁.1, h1_lt⟩
      have := hSouth_y_neg θ₂ ⟨h2_gt, hθ₂.2⟩
      linarith
    · have := hNorth_y θ₂ ⟨hθ₂.1, h2_lt⟩; linarith [hMid_y0]
    · rfl
    · have := hSouth_y_neg θ₂ ⟨h2_gt, hθ₂.2⟩; linarith [hMid_y0]
    · have := hSouth_y_neg θ₁ ⟨h1_gt, hθ₁.2⟩
      have := hNorth_y θ₂ ⟨hθ₂.1, h2_lt⟩
      linarith
    · have := hSouth_y_neg θ₁ ⟨h1_gt, hθ₁.2⟩; linarith [hMid_y0]
    · have hr1 : 5 * Real.pi / 2 - θ₁ ∈ Set.Ico a m :=
        ⟨by dsimp [a, b] at hθ₁ ⊢; linarith [hθ₁.2], by dsimp [m] at h1_gt ⊢; linarith⟩
      have hr2 : 5 * Real.pi / 2 - θ₂ ∈ Set.Ico a m :=
        ⟨by dsimp [a, b] at hθ₂ ⊢; linarith [hθ₂.2], by dsimp [m] at h2_gt ⊢; linarith⟩
      have hEqRefl : P (5 * Real.pi / 2 - θ₁) = P (5 * Real.pi / 2 - θ₂) := by
        have heq1 := hRefl t θ₁ hθ₁
        have heq2 := hRefl t θ₂ hθ₂
        change P (5 * Real.pi / 2 - θ₁) = s2RndReflectY (P θ₁) at heq1
        change P (5 * Real.pi / 2 - θ₂) = s2RndReflectY (P θ₂) at heq2
        rw [heq1, heq2, hEq]
      have hArgEq := hInj_north hr1 hr2 hEqRefl
      linarith

  exact ⟨hFull_imm, hFull_inj, hFull_env_z⟩


theorem slide2_cylindrical_rounding_to_b8after (r_tube : ℝ) (K_std B_rot : Knot) (avoid : Set R3)
    (hr_pos : 0 < r_tube)
    (hr_le : r_tube ≤ 1 / 4096)
    (hK_std : K_std.curve = slide2StdCurve r_tube)
    (hSimp_rot : IsSimplePoly slide2AfterRotVerts)
    (hValid_rot : ValidRoundingRadius slide2AfterRotVerts (1 / 1024 : ℝ))
    (hB_rot : B_rot.curve = smoothCornerRound slide2AfterRotVerts (1 / 1024 : ℝ))
    (hDisj_rot : Disjoint (Set.range B_rot.curve) avoid)
    (hDisj_shell : Disjoint slide2SafeShell avoid) :
    ∃ Γ_round : ℝ → ℝ → R3,
      IsSmoothKnotFamily Γ_round ∧
      Set.range (Γ_round 0) = Set.range K_std.curve ∧
      Set.range (Γ_round 1) = Set.range B_rot.curve ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ_round t)) avoid :=
by
  let Γ_round : ℝ → ℝ → R3 := s2RndFamily r_tube K_std B_rot
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hq_pos : (0 : ℝ) < s2RndQ := by
    unfold s2RndQ
    positivity
  have hq_2pi : 1024 * s2RndQ = 2 * Real.pi := by
    unfold s2RndQ
    ring
  have hq_5pi2 : 1280 * s2RndQ = 5 * Real.pi / 2 := by
    unfold s2RndQ
    ring
  have hq_416 : 416 * s2RndQ = 13 * Real.pi / 16 := by
    unfold s2RndQ
    ring
  have hq_864 : 864 * s2RndQ = 27 * Real.pi / 16 := by
    unfold s2RndQ
    ring
  have hSpec : s2RndReparamSpec r_tube :=
    slide2_round_reparam_and_step_spec r_tube hr_pos hr_le
  have hS47_smooth : ContDiff ℝ (⊤ : ℕ∞) (s2RndS47 r_tube) := hSpec.2.2.2.1
  have hS47_deriv_pos : ∀ θ : ℝ, 0 < deriv (s2RndS47 r_tube) θ := fun θ => (hSpec.2.2.2.2.1 θ).2
  have hS47_per : ∀ θ : ℝ, s2RndS47 r_tube (θ + 2 * Real.pi) = s2RndS47 r_tube θ + 47 :=
    hSpec.2.2.2.2.2.1
  have hS47_symm : ∀ θ : ℝ, s2RndS47 r_tube (5 * Real.pi / 2 - θ) = 76 - s2RndS47 r_tube θ :=
    hSpec.2.2.2.2.2.2.1
  have hS47_sh : ∀ θ ∈ Set.Icc (62 * s2RndQ) (194 * s2RndQ),
      s2RndS47 r_tube θ = s2RndS47At r_tube θ :=
    hSpec.2.2.2.2.2.2.2.1
  have hS47_194_hi : s2RndS47At r_tube (194 * s2RndQ) < 29 - s2RndEps :=
    hSpec.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hSh_eq, hSh_notEnv, hSymm_act⟩ :=
    slide2_round_shared_arc_actenv_and_reflectY r_tube K_std B_rot hr_pos hr_le hSpec hK_std hB_rot
  have hNorth :=
    slide2_round_north_collar_bridge_actenv r_tube K_std B_rot hr_pos hr_le hSpec hK_std hB_rot
  have hRefl_loop : ∀ t : ℝ, ∀ θ ∈ Set.Icc (13 * Real.pi / 16) (27 * Real.pi / 16),
      s2RndFamily r_tube K_std B_rot t (5 * Real.pi / 2 - θ) =
        s2RndReflectY (s2RndFamily r_tube K_std B_rot t θ) := by
    intro t θ hθ
    exact hSymm_act t θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hLoop :=
    slide2_round_planar_loop_ccw_actenv r_tube K_std B_rot hr_pos hr_le hSpec hK_std hB_rot
      hRefl_loop
  
  have hSmoothTrans : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition :=
    Real.smoothTransition.contDiff
  have hSmoothSymm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((hSmoothTrans.add contDiff_const).sub
      (hSmoothTrans.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymm0 : symmStep 0 = 0 := by
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num),
      sub_zero, Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  have hSymm1 : symmStep 1 = 1 := by
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le (by norm_num),
      sub_self, Real.smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  have hSmoothAlpha : ContDiff ℝ (⊤ : ℕ∞) (s2RndAlpha r_tube) := by
    unfold s2RndAlpha
    exact contDiff_const.mul hS47_smooth
  have hLerpSmooth : ∀ (f g : ℝ → R3) (α : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f →
      ContDiff ℝ (⊤ : ℕ∞) g →
      ContDiff ℝ (⊤ : ℕ∞) α →
      ContDiff ℝ (⊤ : ℕ∞)
        (Function.uncurry (fun t θ => (1 - symmStep t) • f θ + (symmStep t) • g (α θ))) := by
    intro f g α hf hg hα
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (1 - symmStep p.1) • f p.2 + (symmStep p.1) • g (α p.2))
    exact ((contDiff_const.sub (hSmoothSymm.comp contDiff_fst)).smul
      (hf.comp contDiff_snd)).add
        ((hSmoothSymm.comp contDiff_fst).smul (hg.comp (hα.comp contDiff_snd)))
  have hUncurry : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Γ_round) :=
    hLerpSmooth K_std.curve B_rot.curve (s2RndAlpha r_tube) K_std.smooth B_rot.smooth hSmoothAlpha
  
  have hS47_mono : StrictMono (s2RndS47 r_tube) :=
    strictMono_of_deriv_pos hS47_deriv_pos
  have hAlpha_mono : StrictMono (s2RndAlpha r_tube) := by
    intro a b hab
    unfold s2RndAlpha
    exact mul_lt_mul_of_pos_left (hS47_mono hab) (by positivity)
  have hAlpha_per : ∀ θ : ℝ, s2RndAlpha r_tube (θ + 2 * Real.pi) = s2RndAlpha r_tube θ + 2 * Real.pi := by
    intro θ
    unfold s2RndAlpha
    rw [hS47_per θ]
    ring
  have hΓ_per : ∀ (t θ : ℝ), Γ_round t (θ + 2 * Real.pi) = Γ_round t θ := by
    intro t θ
    change (1 - symmStep t) • K_std.curve (θ + 2 * Real.pi) +
        (symmStep t) • B_rot.curve (s2RndAlpha r_tube (θ + 2 * Real.pi)) =
      (1 - symmStep t) • K_std.curve θ + (symmStep t) • B_rot.curve (s2RndAlpha r_tube θ)
    rw [K_std.periodic θ, hAlpha_per θ, B_rot.periodic (s2RndAlpha r_tube θ)]
  have hRange0 : Set.range (Γ_round 0) = Set.range K_std.curve := by
    have hEq0 : Γ_round 0 = K_std.curve := by
      funext θ
      change (1 - symmStep 0) • K_std.curve θ + (symmStep 0) • B_rot.curve (s2RndAlpha r_tube θ) =
        K_std.curve θ
      rw [hSymm0]
      simp
    rw [hEq0]
  have hAlpha_surj : Function.Surjective (s2RndAlpha r_tube) := by
    intro y
    let g : ℝ → ℝ := fun θ => s2RndAlpha r_tube θ - θ
    have hg_per : Function.Periodic g (2 * Real.pi) := by
      intro θ
      dsimp [g]
      rw [hAlpha_per θ]
      ring
    have hAlpha_int : ∀ m : ℤ,
        s2RndAlpha r_tube ((m : ℝ) * (2 * Real.pi)) =
          s2RndAlpha r_tube 0 + (m : ℝ) * (2 * Real.pi) := by
      intro m
      have hm := hg_per.int_mul m 0
      dsimp [g] at hm
      rw [zero_add, sub_zero] at hm
      linarith
    let m : ℤ := Int.floor ((y - s2RndAlpha r_tube 0) / (2 * Real.pi))
    let a : ℝ := (m : ℝ) * (2 * Real.pi)
    let b : ℝ := ((m + 1 : ℤ) : ℝ) * (2 * Real.pi)
    have hab : a ≤ b := by
      dsimp [a, b]
      push_cast
      linarith
    have ha_le : s2RndAlpha r_tube a ≤ y := by
      dsimp [a]
      rw [hAlpha_int m]
      have hfl : (m : ℝ) ≤ (y - s2RndAlpha r_tube 0) / (2 * Real.pi) := Int.floor_le _
      have hmul : (m : ℝ) * (2 * Real.pi) ≤ y - s2RndAlpha r_tube 0 := (le_div_iff₀ h2pi).mp hfl
      linarith
    have hy_le : y ≤ s2RndAlpha r_tube b := by
      dsimp [b]
      rw [hAlpha_int (m + 1)]
      push_cast
      have hlt : (y - s2RndAlpha r_tube 0) / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have hmul : y - s2RndAlpha r_tube 0 < ((m : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ h2pi).mp hlt
      linarith
    obtain ⟨θ, _, hθ⟩ :=
      intermediate_value_Icc hab hSmoothAlpha.continuous.continuousOn ⟨ha_le, hy_le⟩
    exact ⟨θ, hθ⟩
  have hRange1 : Set.range (Γ_round 1) = Set.range B_rot.curve := by
    have hEq1 : Γ_round 1 = B_rot.curve ∘ s2RndAlpha r_tube := by
      funext θ
      change (1 - symmStep 1) • K_std.curve θ + (symmStep 1) • B_rot.curve (s2RndAlpha r_tube θ) =
        B_rot.curve (s2RndAlpha r_tube θ)
      rw [hSymm1]
      simp
    rw [hEq1]
    exact hAlpha_surj.range_comp B_rot.curve
  
  let e1 : R3 := BraidClosure.mkR3 0 1 0
  let L_refl : R3 →L[ℝ] R3 :=
    ContinuousLinearMap.id ℝ R3 - ((2 : ℝ) • inscribedProjR3 1).smulRight e1
  have hProj_apply : ∀ (i : Fin 3) (x : R3), inscribedProjR3 i x = x i := fun _ _ => rfl
  have hRefl_c0 : ∀ p : R3, (s2RndReflectY p) 0 = p 0 := by
    intro p
    simp [s2RndReflectY, BraidClosure.mkR3]
  have hRefl_c1 : ∀ p : R3, (s2RndReflectY p) 1 = -p 1 := by
    intro p
    simp [s2RndReflectY, BraidClosure.mkR3]
  have hRefl_c2 : ∀ p : R3, (s2RndReflectY p) 2 = p 2 := by
    intro p
    simp [s2RndReflectY, BraidClosure.mkR3]
  have hL_eq : ∀ p : R3, L_refl p = s2RndReflectY p := by
    intro p
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [L_refl, e1, s2RndReflectY, BraidClosure.mkR3, hProj_apply] <;> ring
  have hRefl_invol : ∀ p : R3, s2RndReflectY (s2RndReflectY p) = p := by
    intro p
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [s2RndReflectY, BraidClosure.mkR3]
  have hL_invol : ∀ p : R3, L_refl (L_refl p) = p := by
    intro p
    rw [hL_eq, hL_eq, hRefl_invol]
  have hRefl_env : ∀ p : R3, p ∈ s2RndActEnv r_tube → s2RndReflectY p ∈ s2RndActEnv r_tube := by
    rintro p ⟨⟨hr_lo, hr_hi, hz_lo, hz_hi⟩, hCases⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hRefl_c0, hRefl_c1, neg_sq]
      exact hr_lo
    · rw [hRefl_c0, hRefl_c1, neg_sq]
      exact hr_hi
    · rw [hRefl_c2]
      exact hz_lo
    · rw [hRefl_c2]
      exact hz_hi
    · rcases hCases with ⟨hz0, hz8⟩ | ⟨hz8, hx43, hy_lim⟩
      · left
        rw [hRefl_c2]
        exact ⟨hz0, hz8⟩
      · right
        rw [hRefl_c2, hRefl_c0, hRefl_c1, abs_neg]
        exact ⟨hz8, hx43, hy_lim⟩
  
  have hS47_193_lt_29 : s2RndS47 r_tube (193 * s2RndQ) < 29 := by
    have hlt194 : s2RndS47 r_tube (193 * s2RndQ) < s2RndS47 r_tube (194 * s2RndQ) :=
      hS47_mono (by linarith)
    have hEq194 : s2RndS47 r_tube (194 * s2RndQ) = s2RndS47At r_tube (194 * s2RndQ) :=
      hS47_sh (194 * s2RndQ) ⟨by linarith, le_rfl⟩
    have hEps : (0 : ℝ) < s2RndEps := by unfold s2RndEps; norm_num
    linarith
  have hS47_63_pos : 0 < s2RndS47 r_tube (63 * s2RndQ) := by
    have hArgEq : 5 * Real.pi / 2 - 63 * s2RndQ = 193 * s2RndQ + 2 * Real.pi := by linarith
    have hSymm63 := hS47_symm (63 * s2RndQ)
    rw [hArgEq, hS47_per (193 * s2RndQ)] at hSymm63
    linarith
  
  have hChainDeriv : ∀ (f : ℝ → R3) (α : ℝ → ℝ) (θ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f →
      ContDiff ℝ (⊤ : ℕ∞) α →
      deriv (fun u => f (α u)) θ = deriv α θ • deriv f (α θ) := by
    intro f α θ hf hα
    have hf_d : DifferentiableAt ℝ f (α θ) := (hf.differentiable (by decide)).differentiableAt
    have hα_d : DifferentiableAt ℝ α θ := (hα.differentiable (by decide)).differentiableAt
    exact (hf_d.hasDerivAt.scomp θ hα_d.hasDerivAt).deriv
  have hScaleDeriv : ∀ (s : ℝ → ℝ) (c θ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) s →
      deriv (fun u => c * s u) θ = c * deriv s θ := by
    intro s c θ hs
    have hs_d : DifferentiableAt ℝ s θ := (hs.differentiable (by decide)).differentiableAt
    exact (hs_d.hasDerivAt.const_mul c).deriv
  have hReflDeriv : ∀ (F : ℝ → ℝ → R3) (L : R3 →L[ℝ] R3) (t θ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) →
      deriv (fun u => L (F t (5 * Real.pi / 2 - u))) θ =
        L (-deriv (F t) (5 * Real.pi / 2 - θ)) := by
    intro F L t θ hF
    have hf : ContDiff ℝ (⊤ : ℕ∞) (F t) :=
      hF.comp ((contDiff_const (c := t)).prodMk contDiff_id)
    have hg : ContDiff ℝ (⊤ : ℕ∞) (fun u => F t (5 * Real.pi / 2 - u)) :=
      hf.comp (contDiff_const.sub contDiff_id)
    have hg_diff : DifferentiableAt ℝ (fun u => F t (5 * Real.pi / 2 - u)) θ :=
      (hg.differentiable (by decide)).differentiableAt
    have hCompL : HasDerivAt (fun u => L (F t (5 * Real.pi / 2 - u)))
        (L (deriv (fun u => F t (5 * Real.pi / 2 - u)) θ)) θ :=
      HasFDerivAt.comp_hasDerivAt θ L.hasFDerivAt hg_diff.hasDerivAt
    rw [hCompL.deriv, deriv_comp_const_sub (F t) (5 * Real.pi / 2) θ]
  
  have hImm_fund : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ θ ∈ Set.Ico (63 * s2RndQ) (1087 * s2RndQ), deriv (Γ_round t) θ ≠ 0 := by
    intro t ht θ hθ
    by_cases h1 : θ ≤ 193 * s2RndQ
    · 
      have hθ_open : θ ∈ Set.Ioo (62 * s2RndQ) (194 * s2RndQ) := ⟨by linarith [hθ.1], by linarith⟩
      have hEv : Γ_round t =ᶠ[nhds θ] (fun u => B_rot.curve (s2RndAlpha r_tube u)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hθ_open] with u hu
        change (1 - symmStep t) • K_std.curve u +
          (symmStep t) • B_rot.curve (s2RndAlpha r_tube u) = B_rot.curve (s2RndAlpha r_tube u)
        rw [hSh_eq u hu, ← add_smul, sub_add_cancel, one_smul]
      rw [hEv.deriv_eq, hChainDeriv B_rot.curve (s2RndAlpha r_tube) θ B_rot.smooth hSmoothAlpha]
      have hα_deriv : deriv (s2RndAlpha r_tube) θ =
          (2 * Real.pi / 47) * deriv (s2RndS47 r_tube) θ :=
        hScaleDeriv (s2RndS47 r_tube) (2 * Real.pi / 47) θ hS47_smooth
      rw [hα_deriv]
      have hα_pos : 0 < (2 * Real.pi / 47) * deriv (s2RndS47 r_tube) θ :=
        mul_pos (by positivity) (hS47_deriv_pos θ)
      exact smul_ne_zero (ne_of_gt hα_pos) (B_rot.immersion (s2RndAlpha r_tube θ))
    · push_neg at h1
      by_cases h2 : θ < 13 * Real.pi / 16
      · 
        exact (hNorth t ht).1 θ ⟨le_of_lt h1, h2⟩
      · push_neg at h2
        by_cases h3 : θ ≤ 27 * Real.pi / 16
        · 
          exact (hLoop t ht).1 θ ⟨h2, h3⟩
        · 
          push_neg at h3
          have hθ_act : θ ∈ Set.Ioo (193 * s2RndQ) (1087 * s2RndQ) := ⟨by linarith, hθ.2⟩
          have hEv_s : Γ_round t =ᶠ[nhds θ]
              (fun u => L_refl (Γ_round t (5 * Real.pi / 2 - u))) := by
            filter_upwards [isOpen_Ioo.mem_nhds hθ_act] with u hu
            have hSymm_u := hSymm_act t u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
            change Γ_round t u = L_refl (Γ_round t (5 * Real.pi / 2 - u))
            rw [hL_eq]
            change Γ_round t (5 * Real.pi / 2 - u) = s2RndReflectY (Γ_round t u) at hSymm_u
            rw [hSymm_u, hRefl_invol]
          rw [hEv_s.deriv_eq, hReflDeriv Γ_round L_refl t θ hUncurry]
          intro hZero
          have hApp := congrArg L_refl hZero
          rw [hL_invol, ContinuousLinearMap.map_zero] at hApp
          have hDeriv0 : deriv (Γ_round t) (5 * Real.pi / 2 - θ) = 0 := neg_eq_zero.mp hApp
          have hReflMem : 5 * Real.pi / 2 - θ ∈ Set.Ico (193 * s2RndQ) (13 * Real.pi / 16) :=
            ⟨by linarith [hθ.2], by linarith⟩
          exact (hNorth t ht).1 (5 * Real.pi / 2 - θ) hReflMem hDeriv0
  have hImm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, deriv (Γ_round t) θ ≠ 0 := by
    intro t ht θ
    let m : ℤ := Int.floor ((θ - 63 * s2RndQ) / (2 * Real.pi))
    let a : ℝ := (m : ℝ) * (2 * Real.pi)
    let θ₀ : ℝ := θ - a
    have hPer_t : Function.Periodic (Γ_round t) (2 * Real.pi) := hΓ_per t
    have hShiftFn : (fun u => Γ_round t (u - a)) = Γ_round t := by
      funext u
      exact hPer_t.sub_int_mul_eq m
    have hDerivEq : deriv (Γ_round t) θ₀ = deriv (Γ_round t) θ := by
      have hc := deriv_comp_sub_const (Γ_round t) a θ
      rw [hShiftFn] at hc
      exact hc.symm
    have hθ₀_mem : θ₀ ∈ Set.Ico (63 * s2RndQ) (1087 * s2RndQ) := by
      constructor
      · have hle : (m : ℝ) ≤ (θ - 63 * s2RndQ) / (2 * Real.pi) := Int.floor_le _
        have hmul : (m : ℝ) * (2 * Real.pi) ≤ θ - 63 * s2RndQ := (le_div_iff₀ h2pi).mp hle
        dsimp [θ₀, a]
        linarith
      · have hlt : (θ - 63 * s2RndQ) / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul : θ - 63 * s2RndQ < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt
        dsimp [θ₀, a]
        linarith
    rw [← hDerivEq]
    exact hImm_fund t ht θ₀ hθ₀_mem
  
  have hSh_val : ∀ (t : ℝ), ∀ θ ∈ Set.Icc (63 * s2RndQ) (193 * s2RndQ),
      Γ_round t θ = B_rot.curve (s2RndAlpha r_tube θ) := by
    intro t θ hθ
    have hθ_open : θ ∈ Set.Ioo (62 * s2RndQ) (194 * s2RndQ) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    change (1 - symmStep t) • K_std.curve θ +
      (symmStep t) • B_rot.curve (s2RndAlpha r_tube θ) = B_rot.curve (s2RndAlpha r_tube θ)
    rw [hSh_eq θ hθ_open, ← add_smul, sub_add_cancel, one_smul]
  have hInj_sh : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Set.InjOn (Γ_round t) (Set.Icc (63 * s2RndQ) (193 * s2RndQ)) := by
    intro t _ θ₁ hθ₁ θ₂ hθ₂ hEq
    rw [hSh_val t θ₁ hθ₁, hSh_val t θ₂ hθ₂] at hEq
    have hInIco : ∀ θ ∈ Set.Icc (63 * s2RndQ) (193 * s2RndQ),
        s2RndAlpha r_tube θ ∈ Set.Ico 0 (2 * Real.pi) := by
      intro θ hθ
      have hlo : 0 < s2RndS47 r_tube θ :=
        lt_of_lt_of_le hS47_63_pos (hS47_mono.monotone hθ.1)
      have hhi : s2RndS47 r_tube θ < 47 :=
        lt_trans (lt_of_le_of_lt (hS47_mono.monotone hθ.2) hS47_193_lt_29) (by norm_num)
      constructor
      · unfold s2RndAlpha
        exact le_of_lt (mul_pos (by positivity) hlo)
      · unfold s2RndAlpha
        have hmul : (2 * Real.pi / 47) * s2RndS47 r_tube θ < (2 * Real.pi / 47) * 47 :=
          mul_lt_mul_of_pos_left hhi (by positivity)
        linarith
    have hαEq : s2RndAlpha r_tube θ₁ = s2RndAlpha r_tube θ₂ :=
      B_rot.injOn (hInIco θ₁ hθ₁) (hInIco θ₂ hθ₂) hEq
    exact hAlpha_mono.injective hαEq
  have hSouth_props : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Set.InjOn (Γ_round t) (Set.Ioo (27 * Real.pi / 16) (1087 * s2RndQ)) ∧
      (∀ θ ∈ Set.Ioo (27 * Real.pi / 16) (1087 * s2RndQ),
        Γ_round t θ ∈ s2RndActEnv r_tube ∧ 0 < (Γ_round t θ) 2 ∧ (Γ_round t θ) 1 < 0) := by
    intro t ht
    have hValS : ∀ θ ∈ Set.Ioo (27 * Real.pi / 16) (1087 * s2RndQ),
        Γ_round t θ = s2RndReflectY (Γ_round t (5 * Real.pi / 2 - θ)) := by
      intro θ hθ
      have hSymm := hSymm_act t θ ⟨by linarith [hθ.1], le_of_lt hθ.2⟩
      change Γ_round t (5 * Real.pi / 2 - θ) = s2RndReflectY (Γ_round t θ) at hSymm
      rw [hSymm, hRefl_invol]
    have hMemN : ∀ θ ∈ Set.Ioo (27 * Real.pi / 16) (1087 * s2RndQ),
        5 * Real.pi / 2 - θ ∈ Set.Ioo (193 * s2RndQ) (13 * Real.pi / 16) := by
      intro θ hθ
      exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    refine ⟨?_, ?_⟩
    · intro θ₁ hθ₁ θ₂ hθ₂ hEq
      rw [hValS θ₁ hθ₁, hValS θ₂ hθ₂] at hEq
      have hEqRefl := congrArg s2RndReflectY hEq
      rw [hRefl_invol, hRefl_invol] at hEqRefl
      have hEqArg := (hNorth t ht).2.1 (hMemN θ₁ hθ₁) (hMemN θ₂ hθ₂) hEqRefl
      linarith
    · intro θ hθ
      obtain ⟨hEnvN, hzN, hyN⟩ := (hNorth t ht).2.2 (5 * Real.pi / 2 - θ) (hMemN θ hθ)
      rw [hValS θ hθ]
      refine ⟨hRefl_env _ hEnvN, ?_, ?_⟩
      · rw [hRefl_c2]
        exact hzN
      · rw [hRefl_c1]
        linarith
  have hZone_class : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ θ ∈ Set.Ico (63 * s2RndQ) (1087 * s2RndQ),
        (θ ∈ Set.Icc (63 * s2RndQ) (193 * s2RndQ) ∧ Γ_round t θ ∉ s2RndActEnv r_tube) ∨
        (θ ∈ Set.Ioo (193 * s2RndQ) (13 * Real.pi / 16) ∧
          Γ_round t θ ∈ s2RndActEnv r_tube ∧ 0 < (Γ_round t θ) 2 ∧ 0 < (Γ_round t θ) 1) ∨
        (θ ∈ Set.Icc (13 * Real.pi / 16) (27 * Real.pi / 16) ∧
          Γ_round t θ ∈ s2RndActEnv r_tube ∧ (Γ_round t θ) 2 = 0) ∨
        (θ ∈ Set.Ioo (27 * Real.pi / 16) (1087 * s2RndQ) ∧
          Γ_round t θ ∈ s2RndActEnv r_tube ∧ 0 < (Γ_round t θ) 2 ∧ (Γ_round t θ) 1 < 0) := by
    intro t ht θ hθ
    by_cases h1 : θ ≤ 193 * s2RndQ
    · left
      have hθ_sh : θ ∈ Set.Icc (63 * s2RndQ) (193 * s2RndQ) := ⟨hθ.1, h1⟩
      refine ⟨hθ_sh, ?_⟩
      rw [hSh_val t θ hθ_sh]
      exact hSh_notEnv θ hθ_sh
    · push_neg at h1
      by_cases h2 : θ < 13 * Real.pi / 16
      · right; left
        have hθ_n : θ ∈ Set.Ioo (193 * s2RndQ) (13 * Real.pi / 16) := ⟨h1, h2⟩
        exact ⟨hθ_n, (hNorth t ht).2.2 θ hθ_n⟩
      · push_neg at h2
        by_cases h3 : θ ≤ 27 * Real.pi / 16
        · right; right; left
          have hθ_l : θ ∈ Set.Icc (13 * Real.pi / 16) (27 * Real.pi / 16) := ⟨h2, h3⟩
          exact ⟨hθ_l, (hLoop t ht).2.2 θ hθ_l⟩
        · right; right; right
          push_neg at h3
          have hθ_s : θ ∈ Set.Ioo (27 * Real.pi / 16) (1087 * s2RndQ) := ⟨h3, hθ.2⟩
          exact ⟨hθ_s, (hSouth_props t ht).2 θ hθ_s⟩
  have hInj_fund : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Set.InjOn (Γ_round t) (Set.Ico (63 * s2RndQ) (1087 * s2RndQ)) := by
    intro t ht θ₁ hθ₁ θ₂ hθ₂ hEq
    rcases hZone_class t ht θ₁ hθ₁ with
      ⟨hm1, hnot1⟩ | ⟨hm1, henv1, hz1, hy1⟩ | ⟨hm1, henv1, hz1⟩ | ⟨hm1, henv1, hz1, hy1⟩ <;>
    rcases hZone_class t ht θ₂ hθ₂ with
      ⟨hm2, hnot2⟩ | ⟨hm2, henv2, hz2, hy2⟩ | ⟨hm2, henv2, hz2⟩ | ⟨hm2, henv2, hz2, hy2⟩
    · exact hInj_sh t ht hm1 hm2 hEq
    · exact False.elim (hnot1 (hEq ▸ henv2))
    · exact False.elim (hnot1 (hEq ▸ henv2))
    · exact False.elim (hnot1 (hEq ▸ henv2))
    · exact False.elim (hnot2 (hEq ▸ henv1))
    · exact (hNorth t ht).2.1 hm1 hm2 hEq
    · have hzEq := congrArg (fun p : R3 => p 2) hEq
      linarith
    · have hyEq := congrArg (fun p : R3 => p 1) hEq
      linarith
    · exact False.elim (hnot2 (hEq ▸ henv1))
    · have hzEq := congrArg (fun p : R3 => p 2) hEq
      linarith
    · exact (hLoop t ht).2.1 hm1 hm2 hEq
    · have hzEq := congrArg (fun p : R3 => p 2) hEq
      linarith
    · exact False.elim (hnot2 (hEq ▸ henv1))
    · have hyEq := congrArg (fun p : R3 => p 1) hEq
      linarith
    · have hzEq := congrArg (fun p : R3 => p 2) hEq
      linarith
    · exact (hSouth_props t ht).1 hm1 hm2 hEq
  have hInj : ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (Γ_round t) (Set.Ico 0 (2 * Real.pi)) := by
    intro t ht θ₁ hθ₁ θ₂ hθ₂ hEq
    let sh : ℝ → ℝ := fun θ => if θ < 63 * s2RndQ then θ + 2 * Real.pi else θ
    have hsh_mem : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        sh θ ∈ Set.Ico (63 * s2RndQ) (1087 * s2RndQ) := by
      intro θ hθ
      dsimp [sh]
      split_ifs with hlt
      · exact ⟨by linarith [hθ.1], by linarith⟩
      · exact ⟨by linarith, by linarith [hθ.2]⟩
    have hsh_val : ∀ θ : ℝ, Γ_round t (sh θ) = Γ_round t θ := by
      intro θ
      dsimp [sh]
      split_ifs
      · exact hΓ_per t θ
      · rfl
    have hEqSh : Γ_round t (sh θ₁) = Γ_round t (sh θ₂) := by
      rw [hsh_val θ₁, hsh_val θ₂]
      exact hEq
    have hShEq : sh θ₁ = sh θ₂ := hInj_fund t ht (hsh_mem θ₁ hθ₁) (hsh_mem θ₂ hθ₂) hEqSh
    dsimp [sh] at hShEq
    split_ifs at hShEq with hc1 hc2 hc2
    · linarith
    · linarith [hθ₁.1, hθ₂.2]
    · linarith [hθ₂.1, hθ₁.2]
    · exact hShEq
  
  have hDisj : ∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ_round t)) avoid := by
    intro t ht
    rw [Set.disjoint_left]
    rintro p ⟨θ, rfl⟩
    let m : ℤ := Int.floor ((θ - 63 * s2RndQ) / (2 * Real.pi))
    let θ₀ : ℝ := θ - (m : ℝ) * (2 * Real.pi)
    have hPer_t : Function.Periodic (Γ_round t) (2 * Real.pi) := hΓ_per t
    have hValEq : Γ_round t θ₀ = Γ_round t θ := hPer_t.sub_int_mul_eq m
    have hθ₀_mem : θ₀ ∈ Set.Ico (63 * s2RndQ) (1087 * s2RndQ) := by
      constructor
      · have hle : (m : ℝ) ≤ (θ - 63 * s2RndQ) / (2 * Real.pi) := Int.floor_le _
        have hmul : (m : ℝ) * (2 * Real.pi) ≤ θ - 63 * s2RndQ := (le_div_iff₀ h2pi).mp hle
        dsimp [θ₀]
        linarith
      · have hlt : (θ - 63 * s2RndQ) / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul : θ - 63 * s2RndQ < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt
        dsimp [θ₀]
        linarith
    rw [← hValEq]
    rcases hZone_class t ht θ₀ hθ₀_mem with
      ⟨hm, _⟩ | ⟨_, henv, _, _⟩ | ⟨_, henv, _⟩ | ⟨_, henv, _, _⟩
    · rw [hSh_val t θ₀ hm]
      exact Set.disjoint_left.mp hDisj_rot ⟨s2RndAlpha r_tube θ₀, rfl⟩
    · exact Set.disjoint_left.mp hDisj_shell henv.1
    · exact Set.disjoint_left.mp hDisj_shell henv.1
    · exact Set.disjoint_left.mp hDisj_shell henv.1
  exact ⟨Γ_round, ⟨hUncurry, fun t _ θ => hΓ_per t θ, hInj, hImm⟩, hRange0, hRange1, hDisj⟩


theorem b8prep_slide2_to_b8after (hAvoidIso : AvoidPLChainIsoProp)
    (hBand : GeneralBandSumStepProp)
    (B₈_prep G₈ B_after : Knot)
    (hSimp_prep : IsSimplePoly b8PrepVerts)
    (hValid_prep : ValidRoundingRadius b8PrepVerts (1 / 1024 : ℝ))
    (hSimp_after : IsSimplePoly b8AfterSlideVerts)
    (hValid_after : ValidRoundingRadius b8AfterSlideVerts (1 / 1024 : ℝ))
    (hB_prep : B₈_prep.curve = smoothCornerRound b8PrepVerts (1 / 1024 : ℝ))
    (hG8 : G₈.curve = smoothCornerRound frame8GreenVerts (1 / 1024 : ℝ))
    (hB_after : B_after.curve = smoothCornerRound b8AfterSlideVerts (1 / 1024 : ℝ)) :
    RBGAnnulusChain B₈_prep (-2) G₈ 0 B_after 0 G₈ 0 :=
by
  let avoid : Set R3 := rbgTorus3 ∪ Set.range G₈.curve
  have hClosed_avoid : IsClosed avoid := by
    have hc0 : Continuous (fun x : R3 => x 0) := (inscribedProjR3 0).continuous
    have hc1 : Continuous (fun x : R3 => x 1) := (inscribedProjR3 1).continuous
    have hc2 : Continuous (fun x : R3 => x 2) := (inscribedProjR3 2).continuous
    have hxy : Continuous (fun x : R3 => (x 0) ^ 2 + (x 1) ^ 2) :=
      (hc0.pow 2).add (hc1.pow 2)
    have hz : Continuous (fun x : R3 => |x 2|) := hc2.abs
    have hT_eq : rbgTorus3 =
        {x : R3 | (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2} ∩
        ({x : R3 | (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2} ∩
         {x : R3 | |x 2| ≤ 1 / 16}) := by
      ext x; rfl
    have hClosedT : IsClosed rbgTorus3 := by
      rw [hT_eq]
      exact (isClosed_le continuous_const hxy).inter
        ((isClosed_le hxy continuous_const).inter (isClosed_le hz continuous_const))
    have hperG : Function.Periodic G₈.curve (2 * Real.pi) := G₈.periodic
    have hRange_eq : Set.range G₈.curve = G₈.curve '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
      apply Set.Subset.antisymm
      · rintro y ⟨θ, rfl⟩
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        let m : ℤ := Int.floor (θ / (2 * Real.pi))
        let u : ℝ := θ - (m : ℝ) * (2 * Real.pi)
        have hm_le : (m : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le (θ / (2 * Real.pi))
        have hm_lt : θ / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one (θ / (2 * Real.pi))
        have hu0 : 0 ≤ u := by
          have := (le_div_iff₀ h2pi).mp hm_le
          dsimp [u]; linarith
        have hu1 : u ≤ 2 * Real.pi := by
          have := (div_lt_iff₀ h2pi).mp hm_lt
          dsimp [u]; linarith
        refine ⟨u, ⟨hu0, hu1⟩, ?_⟩
        have hθ : θ = u + (m : ℝ) * (2 * Real.pi) := by dsimp [u]; ring
        conv_rhs => rw [hθ]
        exact (hperG.int_mul m u).symm
      · exact Set.image_subset_range G₈.curve _
    have hClosedG : IsClosed (Set.range G₈.curve) := by
      rw [hRange_eq]
      exact (isCompact_Icc.image G₈.smooth.continuous).isClosed
    exact hClosedT.union hClosedG
  have hDropTake : ∀ (k : ℕ) (V : List R3), k ≤ V.length →
      (IsSimplePoly V ↔ IsSimplePoly (V.drop k ++ V.take k)) ∧
      (∀ ε : ℝ, ValidRoundingRadius V ε ↔ ValidRoundingRadius (V.drop k ++ V.take k) ε) ∧
      (∀ ε : ℝ, Set.range (smoothCornerRound V ε) =
        Set.range (smoothCornerRound (V.drop k ++ V.take k) ε)) := by
    intro k
    induction k with
    | zero =>
        intro V _
        simp
    | succ k ih =>
        intro V hk
        cases V with
        | nil =>
            simp at hk
        | cons v vs =>
            have hk_vs : k ≤ vs.length := by
              simp at hk
              omega
            have hk_app : k ≤ (vs ++ [v]).length := by
              simp
              omega
            have h1 := reindexing_smooth_corner_round_invariance.1 v vs
            have h2 := ih (vs ++ [v]) hk_app
            have hEqList : (vs ++ [v]).drop k ++ (vs ++ [v]).take k =
                (v :: vs).drop (k + 1) ++ (v :: vs).take (k + 1) := by
              rw [List.drop_append_of_le_length hk_vs, List.take_append_of_le_length hk_vs]
              simp [List.append_assoc]
            rw [hEqList] at h2
            refine ⟨h1.1.trans h2.1, fun ε => (h1.2.2.1 ε).trans (h2.2.1 ε),
              fun ε => (h1.2.2.2 ε).trans (h2.2.2 ε)⟩
  have hLen_after : b8AfterSlideVerts.length = 47 := by
    change (b8AfterSlideQ64.map q64ToR3).length = 47
    rw [List.length_map]
    rfl
  have h35_le : 35 ≤ b8AfterSlideVerts.length := by omega
  have hRotProps := hDropTake 35 b8AfterSlideVerts h35_le
  have hSimp_rot : IsSimplePoly slide2AfterRotVerts :=
    hRotProps.1.mp hSimp_after
  have hValid_rot : ValidRoundingRadius slide2AfterRotVerts (1 / 1024 : ℝ) :=
    (hRotProps.2.1 (1 / 1024 : ℝ)).mp hValid_after
  have hRange_rot_eq :
      Set.range (smoothCornerRound slide2AfterRotVerts (1 / 1024 : ℝ)) =
        Set.range B_after.curve := by
    rw [hB_after]
    exact (hRotProps.2.2 (1 / 1024 : ℝ)).symm
  have hLen_rot : slide2AfterRotVerts.length = 47 := by
    unfold slide2AfterRotVerts
    rw [List.length_append, List.length_drop, List.length_take, hLen_after]
    omega
  have hSliceSmooth : ∀ (f : ℝ → R3),
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fun (_ : ℝ) (θ : ℝ) => f θ)) →
      ContDiff ℝ (⊤ : ℕ∞) f := by
    intro f hf
    have hPair : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => ((0 : ℝ), θ)) :=
      (contDiff_const (c := (0 : ℝ))).prodMk contDiff_id
    exact hf.comp hPair
  have hSliceSmooth2 : ∀ (F : ℝ → ℝ → R3) (t₀ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) →
      ContDiff ℝ (⊤ : ℕ∞) (F t₀) := by
    intro F t₀ hF
    have hPair : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => (t₀, θ)) :=
      (contDiff_const (c := t₀)).prodMk contDiff_id
    exact hF.comp hPair
  have hMkConstKnot : ∀ (n : ℕ) (L : List R3),
      L.length = n →
      IsSimplePoly L →
      ValidRoundingRadius L (1 / 1024 : ℝ) →
      ∃ K : Knot, K.curve = smoothCornerRound L (1 / 1024 : ℝ) := by
    intro n L hLen0 hSimp hValid
    have hFam : IsSmoothKnotFamily
        (fun _ θ => smoothCornerRound L (1 / 1024 : ℝ) θ) :=
      parametric_corner_round_knot_family n (fun _ => L) (fun _ => (1 / 1024 : ℝ))
        (fun _ => hLen0)
        (fun _ => contDiff_const)
        contDiff_const
        (fun _ => by constructor <;> norm_num)
        (fun _ _ => hSimp)
        (fun _ _ => hValid)
    rcases hFam with ⟨hUncurry, hPer, hInj, hImm⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    exact ⟨{
      curve := smoothCornerRound L (1 / 1024 : ℝ)
      smooth := hSliceSmooth (smoothCornerRound L (1 / 1024 : ℝ)) hUncurry
      periodic := hPer 0 h0_mem
      injOn := hInj 0 h0_mem
      immersion := hImm 0 h0_mem
    }, rfl⟩
  obtain ⟨B_rot, hB_rot⟩ :=
    hMkConstKnot 47 slide2AfterRotVerts hLen_rot hSimp_rot hValid_rot
  have hB_rot_range : Set.range B_rot.curve = Set.range B_after.curve := by
    rw [hB_rot]
    exact hRange_rot_eq
  have hLiftFamily : ∀ (K₁ K₂ : Knot) (Γ : ℝ → ℝ → R3),
      IsSmoothKnotFamily Γ →
      Set.range (Γ 0) = Set.range K₁.curve →
      Set.range (Γ 1) = Set.range K₂.curve →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ t)) avoid) →
      RBGAnnulusStep K₁ 0 G₈ 0 K₂ 0 G₈ 0 := by
    intro K₁ K₂ Γ hFam hΓ0 hΓ1 hΓ_disj
    let RelIso : Set R3 → Set R3 → Prop := fun A B =>
      ∃ Ψ : AmbientIsotopy,
        (∀ t : ℝ, ∀ x ∈ avoid, Ψ.H t x = x) ∧ Ψ.H 1 '' A = B
    have hRel_refl : ∀ A : Set R3, RelIso A A := by
      intro A
      exact ⟨{
        H := fun _ x => x
        Hinv := fun _ x => x
        smooth := contDiff_snd
        smooth_inv := contDiff_snd
        inv_left := fun _ _ => rfl
        inv_right := fun _ _ => rfl
        start := rfl
      }, fun _ _ _ => rfl, Set.image_id A⟩
    have hRel_symm : ∀ A B : Set R3, RelIso A B → RelIso B A := by
      rintro A B ⟨Ψ, hFix, hImg⟩
      let Ψ' : AmbientIsotopy := {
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
      }
      refine ⟨Ψ', ?_, ?_⟩
      · intro t x hx
        change Ψ.Hinv t x = x
        calc Ψ.Hinv t x = Ψ.Hinv t (Ψ.H t x) := by rw [hFix t x hx]
          _ = x := Ψ.inv_left t x
      · change Ψ.Hinv 1 '' B = A
        rw [← hImg, Set.image_image]
        simp only [Ψ.inv_left 1, Set.image_id']
    have hRel_trans : ∀ A B C : Set R3, RelIso A B → RelIso B C → RelIso A C := by
      rintro A B C ⟨Ψ₁, hFix₁, hImg₁⟩ ⟨Ψ₂, hFix₂, hImg₂⟩
      have hSmooth : ContDiff ℝ (⊤ : ℕ∞)
          (Function.uncurry (fun t x => Ψ₂.H t (Ψ₁.H t x))) := by
        have heq : Function.uncurry (fun t x => Ψ₂.H t (Ψ₁.H t x)) =
            (Function.uncurry Ψ₂.H) ∘ (fun p : ℝ × R3 => (p.1, Function.uncurry Ψ₁.H p)) := by
          funext ⟨t, x⟩; rfl
        rw [heq]
        exact Ψ₂.smooth.comp (contDiff_fst.prodMk Ψ₁.smooth)
      have hSmoothInv : ContDiff ℝ (⊤ : ℕ∞)
          (Function.uncurry (fun t y => Ψ₁.Hinv t (Ψ₂.Hinv t y))) := by
        have heq : Function.uncurry (fun t y => Ψ₁.Hinv t (Ψ₂.Hinv t y)) =
            (Function.uncurry Ψ₁.Hinv) ∘
              (fun p : ℝ × R3 => (p.1, Function.uncurry Ψ₂.Hinv p)) := by
          funext ⟨t, y⟩; rfl
        rw [heq]
        exact Ψ₁.smooth_inv.comp (contDiff_fst.prodMk Ψ₂.smooth_inv)
      let Ψ₁₂ : AmbientIsotopy := {
        H := fun t x => Ψ₂.H t (Ψ₁.H t x)
        Hinv := fun t y => Ψ₁.Hinv t (Ψ₂.Hinv t y)
        smooth := hSmooth
        smooth_inv := hSmoothInv
        inv_left := fun t x => by simp [Ψ₂.inv_left, Ψ₁.inv_left]
        inv_right := fun t y => by simp [Ψ₁.inv_right, Ψ₂.inv_right]
        start := by funext x; simp [Ψ₁.start, Ψ₂.start]
      }
      refine ⟨Ψ₁₂, ?_, ?_⟩
      · intro t x hx
        change Ψ₂.H t (Ψ₁.H t x) = x
        rw [hFix₁ t x hx, hFix₂ t x hx]
      · change (fun x => Ψ₂.H 1 (Ψ₁.H 1 x)) '' A = C
        rw [← Set.image_image, hImg₁, hImg₂]
    have hLoc : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ →
          RelIso (Set.range (Γ t₀)) (Set.range (Γ t)) := by
      intro t₀ ht₀
      let K_t₀ : Knot := {
        curve := Γ t₀
        smooth := hSliceSmooth2 Γ t₀ hFam.1
        periodic := hFam.2.1 t₀ ht₀
        injOn := hFam.2.2.1 t₀ ht₀
        immersion := hFam.2.2.2 t₀ ht₀
      }
      obtain ⟨r₀, Φ, hr₀_pos, hr₀_le, hΦ_src, hΦ_diff, hΦ_symm_diff, hΦ_core⟩ :=
        knot_solid_torus_tubular_nhd K_t₀
      obtain ⟨r₁, hr₁_pos, hr₁_le, hDisj_tor, hSec⟩ :=
        knot_family_avoiding_tubular_sections avoid hClosed_avoid Γ hFam t₀ ht₀
          (hΓ_disj t₀ ht₀) r₀ Φ hr₀_pos hr₀_le hΦ_src hΦ_diff hΦ_symm_diff hΦ_core
      obtain ⟨δ_sec, hδ_sec_pos, hLiftSec⟩ :=
        supported_solid_torus_section_isotopy r₀ Φ hr₀_pos hr₀_le hΦ_src hΦ_diff
          hΦ_symm_diff r₁ hr₁_pos hr₁_le
      obtain ⟨δ_t, hδ_t_pos, hGetXi⟩ := hSec δ_sec hδ_sec_pos
      have hUnit_eq : Φ '' stdUnitCircle = Set.range (Γ t₀) := by
        ext y
        constructor
        · rintro ⟨u, ⟨θ, rfl⟩, rfl⟩
          exact ⟨θ, (hΦ_core θ).symm⟩
        · rintro ⟨θ, rfl⟩
          exact ⟨BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0, ⟨θ, rfl⟩, hΦ_core θ⟩
      refine ⟨δ_t, hδ_t_pos, ?_⟩
      intro t ht hdist
      obtain ⟨ξ, hξ_sm, hξ_per, hξ_bd, hξ_img⟩ := hGetXi t ht hdist
      obtain ⟨Ψ, hΨ_supp, hΨ_img⟩ := hLiftSec ξ hξ_sm hξ_per hξ_bd
      refine ⟨Ψ, ?_, ?_⟩
      · intro s x hx
        exact hΨ_supp s x (fun hmem => Set.disjoint_left.mp hDisj_tor hmem hx)
      · rw [← hUnit_eq, hΨ_img, hξ_img]
    have hRel01 : RelIso (Set.range (Γ 0)) (Set.range (Γ 1)) := by
      classical
      let R : ℝ → ℝ → Prop := fun s t => RelIso (Set.range (Γ s)) (Set.range (Γ t))
      have hLocAll : ∀ t₀ : ℝ, ∃ δ : ℝ, 0 < δ ∧
          (t₀ ∈ Set.Icc (0 : ℝ) 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ → R t₀ t) := by
        intro t₀
        by_cases ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1
        · obtain ⟨δ, hδ, hR⟩ := hLoc t₀ ht₀
          exact ⟨δ, hδ, fun _ => hR⟩
        · exact ⟨1, one_pos, fun h => False.elim (ht₀ h)⟩
      choose δ hδ_pos hδ_rel using hLocAll
      let U : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ R 0 t}
      let V : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ ¬ R 0 t}
      let O₁ : Set ℝ := ⋃ t₀ ∈ U, Metric.ball t₀ (δ t₀)
      let O₂ : Set ℝ := ⋃ t₀ ∈ V, Metric.ball t₀ (δ t₀)
      have hO₁_open : IsOpen O₁ := isOpen_biUnion (fun _ _ => Metric.isOpen_ball)
      have hO₂_open : IsOpen O₂ := isOpen_biUnion (fun _ _ => Metric.isOpen_ball)
      have hCov : Set.Icc (0 : ℝ) 1 ⊆ O₁ ∪ O₂ := by
        intro t ht
        by_cases hRt : R 0 t
        · left
          exact Set.mem_biUnion (show t ∈ U from ⟨ht, hRt⟩) (Metric.mem_ball_self (hδ_pos t))
        · right
          exact Set.mem_biUnion (show t ∈ V from ⟨ht, hRt⟩) (Metric.mem_ball_self (hδ_pos t))
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hNon1 : (Set.Icc (0 : ℝ) 1 ∩ O₁).Nonempty :=
        ⟨0, h0_mem, Set.mem_biUnion (show (0 : ℝ) ∈ U from ⟨h0_mem, hRel_refl _⟩)
          (Metric.mem_ball_self (hδ_pos 0))⟩
      by_contra hNot01
      have hNon2 : (Set.Icc (0 : ℝ) 1 ∩ O₂).Nonempty :=
        ⟨1, h1_mem, Set.mem_biUnion (show (1 : ℝ) ∈ V from ⟨h1_mem, hNot01⟩)
          (Metric.mem_ball_self (hδ_pos 1))⟩
      obtain ⟨t, ht_Icc, ht_O₁, ht_O₂⟩ :=
        isPreconnected_Icc O₁ O₂ hO₁_open hO₂_open hCov hNon1 hNon2
      rcases Set.mem_iUnion₂.mp ht_O₁ with ⟨t₁, ht₁U, ht_b1⟩
      rcases Set.mem_iUnion₂.mp ht_O₂ with ⟨t₂, ht₂V, ht_b2⟩
      rw [Metric.mem_ball, Real.dist_eq] at ht_b1 ht_b2
      have h0_t : R 0 t := hRel_trans _ _ _ ht₁U.2 (hδ_rel t₁ ht₁U.1 t ht_Icc ht_b1)
      have ht_t₂ : R t t₂ := hRel_symm _ _ (hδ_rel t₂ ht₂V.1 t ht_Icc ht_b2)
      exact ht₂V.2 (hRel_trans _ _ _ h0_t ht_t₂)
    obtain ⟨Ψ_sm, hFix_sm, hImg_sm⟩ := hRel01
    rw [hΓ0, hΓ1] at hImg_sm
    have hG_sm : Ψ_sm.H 1 '' Set.range G₈.curve = Set.range G₈.curve := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hFix_sm 1 x (Or.inr hx)]
        exact hx
      · intro hy
        exact ⟨y, hy, hFix_sm 1 y (Or.inr hy)⟩
    exact RBGAnnulusStep.isotopy K₁ 0 G₈ 0 K₂ G₈ Ψ_sm
      (fun t _ x hx => hFix_sm t x (Or.inl hx)) hImg_sm hG_sm
  have hGauss : RBGGaussHomotopyInv := rbg_annulus_gauss_shrink_birth_extract.1
  obtain ⟨B_sub, R_in, hSimp_sub, hValid_sub, hB_sub, hRin, hStep1,
      hDisjB_rin, hDisjG_rin, hDisjB_av, hDisjAfter_av, hDisjShell_av, hLk⟩ :=
    b8prep_to_subdiv_and_rin_linking hAvoidIso hGauss B₈_prep G₈ B_after
      hSimp_prep hValid_prep hSimp_after hValid_after hB_prep hG8 hB_after
  obtain ⟨r_tube, K_sum, τ₁, τ_sum, σ₁, σ₂, γ₁, γ₂,
      hr_pos, hr_le, hStep2, hWit⟩ :=
    slide2_band_box_and_handle_slide hBand B_sub G₈ R_in
      hSimp_sub hValid_sub hB_sub hRin hClosed_avoid
      hDisjB_rin hDisjG_rin hDisjB_av hDisjShell_av hLk
  obtain ⟨K_std, Γ_norm, hK_std, hFam_norm, hNorm0, hNorm1, hNorm_disj⟩ :=
    slide2_polar_uturn_normalization B_sub R_in K_sum avoid r_tube
      τ₁ τ_sum σ₁ σ₂ γ₁ γ₂
      hSimp_sub hValid_sub hB_sub hRin hr_pos hr_le hWit
  have hStep3 : RBGAnnulusStep K_sum 0 G₈ 0 K_std 0 G₈ 0 :=
    hLiftFamily K_sum K_std Γ_norm hFam_norm hNorm0 hNorm1 hNorm_disj
  have hDisjRot_av : Disjoint (Set.range B_rot.curve) avoid := by
    rw [hB_rot_range]
    exact hDisjAfter_av
  obtain ⟨Γ_round, hFam_round, hRound0, hRound1, hRound_disj⟩ :=
    slide2_cylindrical_rounding_to_b8after r_tube K_std B_rot avoid
      hr_pos hr_le hK_std hSimp_rot hValid_rot hB_rot hDisjRot_av hDisjShell_av
  have hRound1_after : Set.range (Γ_round 1) = Set.range B_after.curve :=
    hRound1.trans hB_rot_range
  have hStep4 : RBGAnnulusStep K_std 0 G₈ 0 B_after 0 G₈ 0 :=
    hLiftFamily K_std B_after Γ_round hFam_round hRound0 hRound1_after hRound_disj
  exact RBGAnnulusChain.step B₈_prep (-2) G₈ 0 B_sub (-2) G₈ 0 B_after 0 G₈ 0 hStep1
    (RBGAnnulusChain.step B_sub (-2) G₈ 0 K_sum 0 G₈ 0 B_after 0 G₈ 0 hStep2
      (RBGAnnulusChain.step K_sum 0 G₈ 0 K_std 0 G₈ 0 B_after 0 G₈ 0 hStep3
        (RBGAnnulusChain.step K_std 0 G₈ 0 B_after 0 G₈ 0 B_after 0 G₈ 0 hStep4
          (RBGAnnulusChain.refl B_after 0 G₈ 0))))


theorem b8after_swave_to_frame10_chain : IsSimplePoly b8AfterSlideVerts ∧
    ValidRoundingRadius b8AfterSlideVerts (1 / 1024 : ℝ) ∧
    IsSimplePoly frame10BlueVerts ∧
    ValidRoundingRadius frame10BlueVerts (1 / 1024 : ℝ) ∧
    IsSimplePoly frame10GreenVerts ∧
    ValidRoundingRadius frame10GreenVerts (1 / 1024 : ℝ) ∧
    ∀ (hAvoidIso : AvoidPLChainIsoProp) (B_after G₈ B₁₀ G₁₀ : Knot),
      B_after.curve = smoothCornerRound b8AfterSlideVerts (1 / 1024 : ℝ) →
      G₈.curve = smoothCornerRound frame8GreenVerts (1 / 1024 : ℝ) →
      IsFrame10Checkpoint B₁₀ G₁₀ →
      RBGAnnulusChain B_after 0 G₈ 0 B₁₀ 0 G₁₀ 0 :=
by
  have hSliceSmooth : ∀ (f : ℝ → R3),
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fun (_ : ℝ) (θ : ℝ) => f θ)) →
      ContDiff ℝ (⊤ : ℕ∞) f := by
    intro f hf
    have hPair : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => ((0 : ℝ), θ)) :=
      (contDiff_const (c := (0 : ℝ))).prodMk contDiff_id
    exact hf.comp hPair
  let roundEnv := fun (V : List R3) (ε : ℝ) =>
    plPolyImage V ∪ ⋃ k : Fin V.length, cornerTri V ε k
  let ValidEndLink := fun (V_B V_G : List R3) (ε : ℝ) =>
    IsSimplePoly V_B ∧ ValidRoundingRadius V_B ε ∧
    IsSimplePoly V_G ∧ ValidRoundingRadius V_G ε ∧
    Disjoint (roundEnv V_B ε) rbgTorus3 ∧
    Disjoint (roundEnv V_G ε) rbgTorus3 ∧
    Disjoint (roundEnv V_B ε) (roundEnv V_G ε)
  let SinglePolyStep := fun (avoid : Set R3) (V₁ V₂ : List R3) =>
    IsSimplePoly V₁ ∧ IsSimplePoly V₂ ∧
    Disjoint (plPolyImage V₁) avoid ∧ Disjoint (plPolyImage V₂) avoid ∧
    ((∃ k : ℕ, k ≤ V₁.length ∧ V₂ = V₁.drop k ++ V₁.take k) ∨
     AvoidElementaryExpand avoid V₁ V₂ ∨
     AvoidElementaryExpand avoid V₂ V₁)
  let PolyLinkStep := fun (s₁ s₂ : List R3 × List R3) =>
    (s₂.2 = s₁.2 ∧ SinglePolyStep (rbgTorus3 ∪ plPolyImage s₁.2) s₁.1 s₂.1) ∨
    (s₂.1 = s₁.1 ∧ SinglePolyStep (rbgTorus3 ∪ plPolyImage s₁.1) s₁.2 s₂.2)
  let subZ := fun (a b : ℤ × ℤ × ℤ) => (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
  let negZ := fun (a : ℤ × ℤ × ℤ) => (-a.1, -a.2.1, -a.2.2)
  let dotZ := fun (a b : ℤ × ℤ × ℤ) => a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
  let crossZ := fun (a b : ℤ × ℤ × ℤ) =>
    (a.2.1 * b.2.2 - a.2.2 * b.2.1,
     a.2.2 * b.1 - a.1 * b.2.2,
     a.1 * b.2.1 - a.2.1 * b.1)
  let scaleR3 := fun (d : ℕ) (p : ℤ × ℤ × ℤ) =>
    BraidClosure.mkR3 ((p.1 : ℝ) / (d : ℝ)) ((p.2.1 : ℝ) / (d : ℝ)) ((p.2.2 : ℝ) / (d : ℝ))
  let hullZ := fun (d : ℕ) (pts : List (ℤ × ℤ × ℤ)) =>
    convexHull ℝ {x : R3 | x ∈ pts.map (scaleR3 d)}
  let axes6 : List (ℤ × ℤ × ℤ) :=
    [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
  let withNegs := fun (vs : List (ℤ × ℤ × ℤ)) => vs.flatMap (fun v => [v, negZ v])
  let strictSepByZ := fun (n : ℤ × ℤ × ℤ) (pts1 pts2 : List (ℤ × ℤ × ℤ)) =>
    pts1.any (fun p_max =>
      pts1.all (fun p => decide (dotZ n p ≤ dotZ n p_max)) &&
      pts2.all (fun q => decide (dotZ n p_max < dotZ n q)))
  let farkasByZ := fun (n p a : ℤ × ℤ × ℤ) (qs : List (ℤ × ℤ × ℤ)) =>
    decide (dotZ n p < dotZ n a) &&
    qs.all (fun q => decide (dotZ n a ≤ dotZ n q))
  let segSegExtraCands := fun (p1 q1 p2 q2 : ℤ × ℤ × ℤ) =>
    let e1 := subZ q1 p1
    let e2 := subZ q2 p2
    let cp := crossZ e1 e2
    let n_pl := if cp == (0, 0, 0) then crossZ e1 (subZ p2 p1) else cp
    withNegs [cp, crossZ n_pl e1, crossZ n_pl e2, e1, e2, subZ p2 p1, subZ q2 q1]
  let segTriExtraCands := fun (p q a b c : ℤ × ℤ × ℤ) =>
    let fn := crossZ (subZ b a) (subZ c a)
    let es := subZ q p
    let e1 := subZ b a
    let e2 := subZ c b
    let e3 := subZ a c
    withNegs [fn,
      crossZ es e1, crossZ es e2, crossZ es e3,
      crossZ fn e1, crossZ fn e2, crossZ fn e3, crossZ fn es,
      subZ a p, subZ b p, subZ c p,
      subZ a q, subZ b q, subZ c q]
  let triTriExtraCands := fun (a1 b1 c1 a2 b2 c2 : ℤ × ℤ × ℤ) =>
    let fn1 := crossZ (subZ b1 a1) (subZ c1 a1)
    let fn2 := crossZ (subZ b2 a2) (subZ c2 a2)
    let es1 := [subZ b1 a1, subZ c1 b1, subZ a1 c1]
    let es2 := [subZ b2 a2, subZ c2 b2, subZ a2 c2]
    withNegs (
      [fn1, fn2] ++
      es1.map (crossZ fn1) ++
      es2.map (crossZ fn2) ++
      es1.flatMap (fun e1 => es2.map (crossZ e1)) ++
      [a1, b1, c1].flatMap (fun v1 => [a2, b2, c2].map (fun v2 => subZ v2 v1)))
  let farkasSegCands := fun (p a q : ℤ × ℤ × ℤ) =>
    let d1 := subZ a p
    let d2 := subZ q a
    let ip := crossZ (crossZ d1 d2) d2
    [d1, d2, (d1.1 + d2.1, d1.2.1 + d2.2.1, d1.2.2 + d2.2.2), ip, negZ ip]
  let farkasTriCands := fun (p a b c : ℤ × ℤ × ℤ) =>
    let dp := subZ a p
    let db := subZ b a
    let dc := subZ c a
    let fn := crossZ db dc
    axes6 ++ [dp, db, dc] ++
    withNegs [fn, crossZ fn db, crossZ fn dc,
      crossZ (crossZ dp db) db, crossZ (crossZ dp dc) dc]
  let checkSegSegZ := fun (p1 q1 p2 q2 : ℤ × ℤ × ℤ) =>
    axes6.any (fun n => strictSepByZ n [p1, q1] [p2, q2]) ||
    (segSegExtraCands p1 q1 p2 q2).any (fun n => strictSepByZ n [p1, q1] [p2, q2])
  let checkSegTriZ := fun (p q a b c : ℤ × ℤ × ℤ) =>
    axes6.any (fun n => strictSepByZ n [p, q] [a, b, c]) ||
    (segTriExtraCands p q a b c).any (fun n => strictSepByZ n [p, q] [a, b, c])
  let checkTriTriZ := fun (a1 b1 c1 a2 b2 c2 : ℤ × ℤ × ℤ) =>
    axes6.any (fun n => strictSepByZ n [a1, b1, c1] [a2, b2, c2]) ||
    (triTriExtraCands a1 b1 c1 a2 b2 c2).any (fun n => strictSepByZ n [a1, b1, c1] [a2, b2, c2])
  let checkAdjSegZ := fun (p a q : ℤ × ℤ × ℤ) =>
    (farkasSegCands p a q).any (fun n => farkasByZ n p a [q])
  let checkAdjTriZ := fun (p a b c : ℤ × ℤ × ℤ) =>
    (farkasTriCands p a b c).any (fun n => farkasByZ n p a [b, c])
  let avoidsTorusZ := fun (d : ℕ) (pts : List (ℤ × ℤ × ℤ)) =>
    let z_lim : ℤ := ((d / 16 : ℕ) : ℤ)
    let r_in  : ℤ := 7 * ((d / 8 : ℕ) : ℤ)
    let r_out : ℤ := 9 * ((d / 8 : ℕ) : ℤ)
    pts.all (fun p => decide (z_lim < p.2.2)) ||
    pts.all (fun p => decide (p.2.2 < -z_lim)) ||
    pts.all (fun p => decide (p.1 * p.1 + p.2.1 * p.2.1 < r_in * r_in)) ||
    let cx := pts.foldl (fun s p => s + p.1) 0
    let cy := pts.foldl (fun s p => s + p.2.1) 0
    let cands2d : List (ℤ × ℤ) :=
      [(cx, cy), (1, 0), (-1, 0), (0, 1), (0, -1)] ++
      pts.map (fun p => (p.1, p.2.1)) ++
      pts.flatMap (fun u => pts.flatMap (fun v =>
        let dx := v.1 - u.1
        let dy := v.2.1 - u.2.1
        let d2 := dx * dx + dy * dy
        let num := -(u.1 * dx + u.2.1 * dy)
        if decide (0 < num ∧ num < d2) then
          [(-dy, dx), (u.1 * d2 + num * dx, u.2.1 * d2 + num * dy)]
        else
          [(-dy, dx)]))
    cands2d.any (fun (nx, ny) =>
      pts.any (fun p_min =>
        let l_min := nx * p_min.1 + ny * p_min.2.1
        decide (0 < l_min) &&
        decide (r_out * r_out * (nx * nx + ny * ny) < l_min * l_min) &&
        pts.all (fun p => decide (l_min ≤ nx * p.1 + ny * p.2.1))))
  let cornerTri65536 := fun (V : List (ℤ × ℤ × ℤ)) (k : Fin V.length) =>
    let n := V.length
    let pm := V[(k.val + n - 1) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let p0 := V[k.val]'k.isLt
    let pp := V[(k.val + 1) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    [(pm.1 + 1023 * p0.1, pm.2.1 + 1023 * p0.2.1, pm.2.2 + 1023 * p0.2.2),
     (1024 * p0.1, 1024 * p0.2.1, 1024 * p0.2.2),
     (1023 * p0.1 + pp.1, 1023 * p0.2.1 + pp.2.1, 1023 * p0.2.2 + pp.2.2)]
  let truncSeg65536 := fun (V : List (ℤ × ℤ × ℤ)) (j : Fin V.length) =>
    let n := V.length
    let p0 := V[j.val]'j.isLt
    let p1 := V[(j.val + 1) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    [(1023 * p0.1 + p1.1, 1023 * p0.2.1 + p1.2.1, 1023 * p0.2.2 + p1.2.2),
     (p0.1 + 1023 * p1.1, p0.2.1 + 1023 * p1.2.1, p0.2.2 + 1023 * p1.2.2)]
  let fullSeg65536 := fun (V : List (ℤ × ℤ × ℤ)) (i : Fin V.length) =>
    let n := V.length
    let p0 := V[i.val]'i.isLt
    let p1 := V[(i.val + 1) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    [(1024 * p0.1, 1024 * p0.2.1, 1024 * p0.2.2),
     (1024 * p1.1, 1024 * p1.2.1, 1024 * p1.2.2)]
  let checkEndpointPolyZ := fun (V : List (ℤ × ℤ × ℤ)) =>
    let n := V.length
    decide (3 ≤ n) &&
    (List.finRange n).all (fun i =>
      let p0 := V[i.val]'i.isLt
      let p1 := V[(i.val + 1) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let p2 := V[(i.val + 2) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let ci := cornerTri65536 V i
      checkAdjSegZ p0 p1 p2 &&
      avoidsTorusZ 64 [p0, p1] &&
      avoidsTorusZ 65536 ci &&
      (List.finRange n).all (fun j =>
        let q0 := V[j.val]'j.isLt
        let q1 := V[(j.val + 1) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
        let cj := cornerTri65536 V j
        let tj := truncSeg65536 V j
        (if decide (i.val ≠ j.val ∧ (i.val + 1) % n ≠ j.val ∧ (j.val + 1) % n ≠ i.val) then
           checkSegSegZ p0 p1 q0 q1 else true) &&
        (if decide (i ≠ j) then
           match ci, cj with
           | [a1, b1, c1], [a2, b2, c2] => checkTriTriZ a1 b1 c1 a2 b2 c2
           | _, _ => false
         else true) &&
        (if decide (j.val ≠ i.val ∧ (j.val + 1) % n ≠ i.val) then
           match tj, ci with
           | [s0, s1], [a1, b1, c1] => checkSegTriZ s0 s1 a1 b1 c1
           | _, _ => false
         else true)))
  let checkCrossEnvZ := fun (VB VG : List (ℤ × ℤ × ℤ)) =>
    (List.finRange VB.length).all (fun i =>
      let sB := fullSeg65536 VB i
      let cB := cornerTri65536 VB i
      (List.finRange VG.length).all (fun j =>
        let sG := fullSeg65536 VG j
        let cG := cornerTri65536 VG j
        match sB, cB, sG, cG with
        | [sb0, sb1], [cb0, cb1, cb2], [sg0, sg1], [cg0, cg1, cg2] =>
          checkSegSegZ sb0 sb1 sg0 sg1 &&
          checkSegTriZ sb0 sb1 cg0 cg1 cg2 &&
          checkSegTriZ sg0 sg1 cb0 cb1 cb2 &&
          checkTriTriZ cb0 cb1 cb2 cg0 cg1 cg2
        | _, _, _, _ => false))
  let chainEdges := fun (L : List (ℤ × ℤ × ℤ)) => L.zip L.tail
  let cycleEdges := fun (W : List (ℤ × ℤ × ℤ)) =>
    match W with
    | [] => []
    | w0 :: ws =>
      let L := (w0 :: ws) ++ [w0]
      L.zip L.tail
  let checkHeadTriZ := fun (A B C D : ℤ × ℤ × ℤ) (rest W : List (ℤ × ℤ × ℤ)) =>
    let P_last := (D :: rest).getLast (List.cons_ne_nil D rest)
    (crossZ (subZ B A) (subZ C A) != (0, 0, 0)) &&
    avoidsTorusZ 64 [A, B, C] &&
    checkAdjTriZ P_last A B C &&
    checkAdjTriZ D C A B &&
    (chainEdges (D :: rest)).all (fun e => checkSegTriZ e.1 e.2 A B C) &&
    (cycleEdges W).all (fun e => checkSegTriZ e.1 e.2 A B C)
  let stepLinkZ := fun (st : List (ℤ × ℤ × ℤ) × List (ℤ × ℤ × ℤ)) (m : ℕ × ℕ × (ℤ × ℤ × ℤ)) =>
    let (VB, VG) := st
    let (tag, k, pt) := m
    if tag == 0 then
      if k ≤ VB.length then some (VB.drop k ++ VB.take k, VG) else none
    else if tag == 1 then
      if k ≤ VG.length then some (VB, VG.drop k ++ VG.take k) else none
    else if tag == 2 then
      match VB with
      | A :: C :: D :: rest =>
        if checkHeadTriZ A pt C D rest VG then some (A :: pt :: C :: D :: rest, VG) else none
      | _ => none
    else if tag == 3 then
      match VB with
      | A :: B :: C :: D :: rest =>
        if checkHeadTriZ A B C D rest VG then some (A :: C :: D :: rest, VG) else none
      | _ => none
    else if tag == 4 then
      match VG with
      | A :: C :: D :: rest =>
        if checkHeadTriZ A pt C D rest VB then some (VB, A :: pt :: C :: D :: rest) else none
      | _ => none
    else
      match VG with
      | A :: B :: C :: D :: rest =>
        if checkHeadTriZ A B C D rest VB then some (VB, A :: C :: D :: rest) else none
      | _ => none
  let replayZ := fun (stOpt : Option (List (ℤ × ℤ × ℤ) × List (ℤ × ℤ × ℤ)))
      (ms : List (ℕ × ℕ × (ℤ × ℤ × ℤ))) =>
    ms.foldl (fun acc m => match acc with | none => none | some st => stepLinkZ st m) stOpt

  
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => by simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => by simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => by simp [BraidClosure.mkR3]
  have hHullPair : ∀ (d : ℕ) (p q : ℤ × ℤ × ℤ),
      hullZ d [p, q] = segment ℝ (scaleR3 d p) (scaleR3 d q) := by
    intro d p q
    change convexHull ℝ {x : R3 | x ∈ [scaleR3 d p, scaleR3 d q]} = _
    have hSet : {x : R3 | x ∈ [scaleR3 d p, scaleR3 d q]} = ({scaleR3 d p, scaleR3 d q} : Set R3) := by
      ext x; simp
    rw [hSet, convexHull_pair]
  have hHullTriple : ∀ (d : ℕ) (a b c : ℤ × ℤ × ℤ),
      hullZ d [a, b, c] = convexHull ℝ ({scaleR3 d a, scaleR3 d b, scaleR3 d c} : Set R3) := by
    intro d a b c
    change convexHull ℝ {x : R3 | x ∈ [scaleR3 d a, scaleR3 d b, scaleR3 d c]} = _
    congr 1; ext x; simp

  
  
  
  have hGeom :
      (∀ (d : ℕ), 0 < d → ∀ (n : ℤ × ℤ × ℤ) (pts1 pts2 : List (ℤ × ℤ × ℤ)),
        strictSepByZ n pts1 pts2 = true → Disjoint (hullZ d pts1) (hullZ d pts2)) ∧
      (∀ (d : ℕ), 0 < d → ∀ (p1 q1 p2 q2 : ℤ × ℤ × ℤ),
        checkSegSegZ p1 q1 p2 q2 = true → Disjoint (hullZ d [p1, q1]) (hullZ d [p2, q2])) ∧
      (∀ (d : ℕ), 0 < d → ∀ (p q a b c : ℤ × ℤ × ℤ),
        checkSegTriZ p q a b c = true → Disjoint (hullZ d [p, q]) (hullZ d [a, b, c])) ∧
      (∀ (d : ℕ), 0 < d → ∀ (a1 b1 c1 a2 b2 c2 : ℤ × ℤ × ℤ),
        checkTriTriZ a1 b1 c1 a2 b2 c2 = true →
          Disjoint (hullZ d [a1, b1, c1]) (hullZ d [a2, b2, c2])) ∧
      (∀ (d : ℕ), 0 < d → ∀ (p a q : ℤ × ℤ × ℤ),
        checkAdjSegZ p a q = true →
          scaleR3 d p ≠ scaleR3 d a ∧
          segment ℝ (scaleR3 d p) (scaleR3 d a) ∩ segment ℝ (scaleR3 d a) (scaleR3 d q) ⊆
            {scaleR3 d a}) ∧
      (∀ (d : ℕ), 0 < d → ∀ (p a b c : ℤ × ℤ × ℤ),
        checkAdjTriZ p a b c = true →
          scaleR3 d p ≠ scaleR3 d a ∧
          segment ℝ (scaleR3 d p) (scaleR3 d a) ∩
            convexHull ℝ ({scaleR3 d a, scaleR3 d b, scaleR3 d c} : Set R3) ⊆ {scaleR3 d a}) ∧
      (∀ (d : ℕ), 0 < d → ∀ (a b c : ℤ × ℤ × ℤ),
        crossZ (subZ b a) (subZ c a) ≠ (0, 0, 0) →
          ¬ Collinear ℝ ({scaleR3 d a, scaleR3 d b, scaleR3 d c} : Set R3)) ∧
      (∀ (d : ℕ), 0 < d → 16 ∣ d → ∀ (pts : List (ℤ × ℤ × ℤ)),
        avoidsTorusZ d pts = true → Disjoint (hullZ d pts) rbgTorus3) := by
    let ellLin : (ℤ × ℤ × ℤ) → (R3 →ₗ[ℝ] ℝ) := fun n =>
      { toFun := fun x => (n.1 : ℝ) * x 0 + (n.2.1 : ℝ) * x 1 + (n.2.2 : ℝ) * x 2
        map_add' := fun x y => by simp only [PiLp.add_apply]; ring
        map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hEllScale : ∀ (d : ℕ) (n p : ℤ × ℤ × ℤ),
        ellLin n (scaleR3 d p) = (dotZ n p : ℝ) / (d : ℝ) := by
      intro d n p
      change (n.1 : ℝ) * (scaleR3 d p) 0 + (n.2.1 : ℝ) * (scaleR3 d p) 1 +
        (n.2.2 : ℝ) * (scaleR3 d p) 2 = _
      rw [hMk0, hMk1, hMk2]
      simp only [dotZ]
      push_cast
      ring
    have hEllApply : ∀ (n : ℤ × ℤ × ℤ) (x : R3),
        ellLin n x = (n.1 : ℝ) * x 0 + (n.2.1 : ℝ) * x 1 + (n.2.2 : ℝ) * x 2 :=
      fun _ _ => rfl
    have hStrictSep : ∀ (d : ℕ), 0 < d → ∀ (n : ℤ × ℤ × ℤ) (pts1 pts2 : List (ℤ × ℤ × ℤ)),
        strictSepByZ n pts1 pts2 = true → Disjoint (hullZ d pts1) (hullZ d pts2) := by
      intro d hd n pts1 pts2 hSep
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      obtain ⟨p_max, _, hBoth⟩ := List.any_eq_true.mp hSep
      obtain ⟨hAll1, hAll2⟩ := Bool.and_eq_true_iff.mp hBoth
      let α : ℝ := (dotZ n p_max : ℝ) / (d : ℝ)
      have hSub1 : hullZ d pts1 ⊆ ellLin n ⁻¹' Set.Iic α := by
        apply convexHull_min
        · intro x hx
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          have hle : dotZ n p ≤ dotZ n p_max := of_decide_eq_true (List.all_eq_true.mp hAll1 p hp)
          change ellLin n (scaleR3 d p) ≤ α
          rw [hEllScale]
          exact div_le_div_of_nonneg_right (Int.cast_le.mpr hle) hdR.le
        · exact Convex.linear_preimage (convex_Iic α) (ellLin n)
      have hSub2 : hullZ d pts2 ⊆ ellLin n ⁻¹' Set.Ioi α := by
        apply convexHull_min
        · intro y hy
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
          have hlt : dotZ n p_max < dotZ n q := of_decide_eq_true (List.all_eq_true.mp hAll2 q hq)
          change α < ellLin n (scaleR3 d q)
          rw [hEllScale]
          exact div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) hdR
        · exact Convex.linear_preimage (convex_Ioi α) (ellLin n)
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have h1 : ellLin n x ≤ α := hSub1 hx1
      have h2 : α < ellLin n x := hSub2 hx2
      linarith
    have hFarkas : ∀ (d : ℕ), 0 < d → ∀ (n p a : ℤ × ℤ × ℤ) (qs : List (ℤ × ℤ × ℤ)),
        farkasByZ n p a qs = true →
          scaleR3 d p ≠ scaleR3 d a ∧
          segment ℝ (scaleR3 d p) (scaleR3 d a) ∩ hullZ d (a :: qs) ⊆ {scaleR3 d a} := by
      intro d hd n p a qs hF
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      obtain ⟨hLtB, hAllQ⟩ := Bool.and_eq_true_iff.mp hF
      have hLtZ : dotZ n p < dotZ n a := of_decide_eq_true hLtB
      let P := scaleR3 d p
      let A := scaleR3 d a
      have hPA_lt : ellLin n P < ellLin n A := by
        rw [hEllScale, hEllScale]
        exact div_lt_div_of_pos_right (Int.cast_lt.mpr hLtZ) hdR
      have hHullGe : hullZ d (a :: qs) ⊆ ellLin n ⁻¹' Set.Ici (ellLin n A) := by
        apply convexHull_min
        · intro y hy
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
          rcases List.mem_cons.mp hu with rfl | hu_qs
          · change ellLin n A ≤ ellLin n A
            exact le_rfl
          · have hle : dotZ n a ≤ dotZ n u := of_decide_eq_true (List.all_eq_true.mp hAllQ u hu_qs)
            change ellLin n A ≤ ellLin n (scaleR3 d u)
            rw [hEllScale, hEllScale]
            exact div_le_div_of_nonneg_right (Int.cast_le.mpr hle) hdR.le
        · exact Convex.linear_preimage (convex_Ici (ellLin n A)) (ellLin n)
      refine ⟨fun hEq => by change P = A at hEq; rw [hEq] at hPA_lt; exact lt_irrefl _ hPA_lt, ?_⟩
      rintro x ⟨hxSeg, hxHull⟩
      rw [segment_eq_image] at hxSeg
      rcases hxSeg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have hGe : ellLin n A ≤ ellLin n ((1 - θ) • P + θ • A) := hHullGe hxHull
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hGe
      have hθ_eq : θ = 1 := by nlinarith
      subst hθ_eq
      simp
    have hCross : ∀ (d : ℕ), 0 < d → ∀ (a b c : ℤ × ℤ × ℤ),
        crossZ (subZ b a) (subZ c a) ≠ (0, 0, 0) →
          ¬ Collinear ℝ ({scaleR3 d a, scaleR3 d b, scaleR3 d c} : Set R3) := by
      intro d hd a b c hNe hCol
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hd2 : (d : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hdR.ne'
      let A := scaleR3 d a
      let B := scaleR3 d b
      let C := scaleR3 d c
      obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set R3))).mp hCol
      obtain ⟨rB, hrB⟩ := hv B (by simp)
      obtain ⟨rC, hrC⟩ := hv C (by simp)
      rw [vadd_eq_add] at hrB hrC
      have hSubB : ∀ i : Fin 3, B i - A i = rB * v i := fun i => by
        rw [hrB]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hSubC : ∀ i : Fin 3, C i - A i = rC * v i := fun i => by
        rw [hrC]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h0 : (B 1 - A 1) * (C 2 - A 2) - (B 2 - A 2) * (C 1 - A 1) = 0 := by
        rw [hSubB 1, hSubC 2, hSubB 2, hSubC 1]; ring
      have h1 : (B 2 - A 2) * (C 0 - A 0) - (B 0 - A 0) * (C 2 - A 2) = 0 := by
        rw [hSubB 2, hSubC 0, hSubB 0, hSubC 2]; ring
      have h2 : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) = 0 := by
        rw [hSubB 0, hSubC 1, hSubB 1, hSubC 0]; ring
      simp only [A, B, C, scaleR3, hMk0, hMk1, hMk2] at h0 h1 h2
      have hd0 : (d : ℝ) ≠ 0 := hdR.ne'
      apply hNe
      ext
      · apply Int.cast_injective (α := ℝ)
        simp only [crossZ, subZ, Int.cast_sub, Int.cast_mul, Int.cast_zero]
        have hEq : (((b.2.1 : ℝ) - a.2.1) * (c.2.2 - a.2.2) -
            (b.2.2 - a.2.2) * (c.2.1 - a.2.1)) =
            (d : ℝ) ^ 2 * (((b.2.1 : ℝ) / d - a.2.1 / d) * (c.2.2 / d - a.2.2 / d) -
              (b.2.2 / d - a.2.2 / d) * (c.2.1 / d - a.2.1 / d)) := by
          field_simp [hd0]
        rw [hEq, h0, mul_zero]
      · apply Int.cast_injective (α := ℝ)
        simp only [crossZ, subZ, Int.cast_sub, Int.cast_mul, Int.cast_zero]
        have hEq : (((b.2.2 : ℝ) - a.2.2) * (c.1 - a.1) -
            (b.1 - a.1) * (c.2.2 - a.2.2)) =
            (d : ℝ) ^ 2 * (((b.2.2 : ℝ) / d - a.2.2 / d) * (c.1 / d - a.1 / d) -
              (b.1 / d - a.1 / d) * (c.2.2 / d - a.2.2 / d)) := by
          field_simp [hd0]
        rw [hEq, h1, mul_zero]
      · apply Int.cast_injective (α := ℝ)
        simp only [crossZ, subZ, Int.cast_sub, Int.cast_mul, Int.cast_zero]
        have hEq : (((b.1 : ℝ) - a.1) * (c.2.1 - a.2.1) -
            (b.2.1 - a.2.1) * (c.1 - a.1)) =
            (d : ℝ) ^ 2 * (((b.1 : ℝ) / d - a.1 / d) * (c.2.1 / d - a.2.1 / d) -
              (b.2.1 / d - a.2.1 / d) * (c.1 / d - a.1 / d)) := by
          field_simp [hd0]
        rw [hEq, h2, mul_zero]
    have hTorus : ∀ (d : ℕ), 0 < d → 16 ∣ d → ∀ (pts : List (ℤ × ℤ × ℤ)),
        avoidsTorusZ d pts = true → Disjoint (hullZ d pts) rbgTorus3 := by
      intro d hd hd16 pts hAv
      obtain ⟨k, hk_eq⟩ := hd16
      have hk_pos : 0 < k := by omega
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hd16_div : d / 16 = k := by omega
      have hd8_div : d / 8 = 2 * k := by omega
      let z_lim : ℤ := ((d / 16 : ℕ) : ℤ)
      let r_in  : ℤ := 7 * ((d / 8 : ℕ) : ℤ)
      let r_out : ℤ := 9 * ((d / 8 : ℕ) : ℤ)
      have hz_lim : z_lim = (k : ℤ) := by dsimp [z_lim]; omega
      have hrin_eq : r_in = 14 * (k : ℤ) := by dsimp [r_in]; omega
      have hrout_eq : r_out = 18 * (k : ℤ) := by dsimp [r_out]; omega
      have hz_val : (z_lim : ℝ) / (d : ℝ) = 1 / 16 := by
        rw [hz_lim, hk_eq]; push_cast; field_simp [hkR]
      have hrin_val : (r_in : ℝ) / (d : ℝ) = 7 / 8 := by
        rw [hrin_eq, hk_eq]; push_cast; field_simp [hkR]; ring
      have hrout_val : (r_out : ℝ) / (d : ℝ) = 9 / 8 := by
        rw [hrout_eq, hk_eq]; push_cast; field_simp [hkR]; ring
      change (_ || _ || _ || _) = true at hAv
      rcases Bool.or_eq_true_iff.mp hAv with hOr123 | hCase4
      · rcases Bool.or_eq_true_iff.mp hOr123 with hOr12 | hCase3
        · rcases Bool.or_eq_true_iff.mp hOr12 with hCase1 | hCase2
          · 
            have hSub : hullZ d pts ⊆ ellLin (0, 0, 1) ⁻¹' Set.Ioi (1 / 16 : ℝ) := by
              apply convexHull_min
              · intro x hx
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
                have hlt : z_lim < p.2.2 := of_decide_eq_true (List.all_eq_true.mp hCase1 p hp)
                change (1 / 16 : ℝ) < ellLin (0, 0, 1) (scaleR3 d p)
                rw [hEllScale, ← hz_val]
                have hDot : dotZ (0, 0, 1) p = p.2.2 := by simp [dotZ]
                rw [hDot]
                exact div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) hdR
              · exact Convex.linear_preimage (convex_Ioi (1 / 16 : ℝ)) (ellLin (0, 0, 1))
            rw [Set.disjoint_left]
            intro x hxH hxT
            have h1 : (1 / 16 : ℝ) < ellLin (0, 0, 1) x := hSub hxH
            rw [hEllApply] at h1; push_cast at h1
            have h2 : x 2 ≤ 1 / 16 := (abs_le.mp hxT.2.2).2
            linarith
          · 
            have hSub : hullZ d pts ⊆ ellLin (0, 0, -1) ⁻¹' Set.Ioi (1 / 16 : ℝ) := by
              apply convexHull_min
              · intro x hx
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
                have hlt : p.2.2 < -z_lim := of_decide_eq_true (List.all_eq_true.mp hCase2 p hp)
                have hlt' : (z_lim : ℝ) < -(p.2.2 : ℝ) := by
                  have hZ : z_lim < -p.2.2 := by omega
                  exact_mod_cast hZ
                change (1 / 16 : ℝ) < ellLin (0, 0, -1) (scaleR3 d p)
                rw [hEllScale, ← hz_val]
                have hDot : dotZ (0, 0, -1) p = -p.2.2 := by simp [dotZ]
                rw [hDot, Int.cast_neg]
                exact div_lt_div_of_pos_right hlt' hdR
              · exact Convex.linear_preimage (convex_Ioi (1 / 16 : ℝ)) (ellLin (0, 0, -1))
            rw [Set.disjoint_left]
            intro x hxH hxT
            have h1 : (1 / 16 : ℝ) < ellLin (0, 0, -1) x := hSub hxH
            rw [hEllApply] at h1; push_cast at h1
            have h2 : -(1 / 16 : ℝ) ≤ x 2 := (abs_le.mp hxT.2.2).1
            linarith
        · 
          let D_in : Set R3 := {x : R3 | (x 0) ^ 2 + (x 1) ^ 2 < (7 / 8 : ℝ) ^ 2}
          have hConvDin : Convex ℝ D_in := by
            intro x hx y hy a b ha hb hab
            change (x 0) ^ 2 + (x 1) ^ 2 < (7 / 8 : ℝ) ^ 2 at hx
            change (y 0) ^ 2 + (y 1) ^ 2 < (7 / 8 : ℝ) ^ 2 at hy
            change ((a • x + b • y) 0) ^ 2 + ((a • x + b • y) 1) ^ 2 < (7 / 8 : ℝ) ^ 2
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have hId : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 =
                (a + b) * (a * ((x 0) ^ 2 + (x 1) ^ 2) + b * ((y 0) ^ 2 + (y 1) ^ 2)) -
                a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
            have hNonneg : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :=
              mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
            rw [hId, hab, one_mul]
            by_cases ha0 : a = 0
            · subst ha0
              have hb1 : b = 1 := by linarith
              subst hb1; linarith
            · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
              have h1 : a * ((x 0) ^ 2 + (x 1) ^ 2) < a * (7 / 8 : ℝ) ^ 2 :=
                mul_lt_mul_of_pos_left hx ha_pos
              have h2 : b * ((y 0) ^ 2 + (y 1) ^ 2) ≤ b * (7 / 8 : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hy.le hb
              have h3 : a * (7 / 8 : ℝ) ^ 2 + b * (7 / 8 : ℝ) ^ 2 = (7 / 8 : ℝ) ^ 2 := by
                linear_combination (7 / 8 : ℝ) ^ 2 * hab
              linarith
          have hSub : hullZ d pts ⊆ D_in := by
            apply convexHull_min _ hConvDin
            intro x hx
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
            have hlt : p.1 * p.1 + p.2.1 * p.2.1 < r_in * r_in :=
              of_decide_eq_true (List.all_eq_true.mp hCase3 p hp)
            have hltR : ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2) < (r_in : ℝ) ^ 2 := by
              have hCast : ((p.1 * p.1 + p.2.1 * p.2.1 : ℤ) : ℝ) < ((r_in * r_in : ℤ) : ℝ) :=
                Int.cast_lt.mpr hlt
              push_cast at hCast
              nlinarith
            change ((scaleR3 d p) 0) ^ 2 + ((scaleR3 d p) 1) ^ 2 < (7 / 8 : ℝ) ^ 2
            rw [hMk0, hMk1, ← hrin_val]
            have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := sq_pos_of_pos hdR
            calc ((p.1 : ℝ) / (d : ℝ)) ^ 2 + ((p.2.1 : ℝ) / (d : ℝ)) ^ 2
                = ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2) / (d : ℝ) ^ 2 := by ring
              _ < (r_in : ℝ) ^ 2 / (d : ℝ) ^ 2 := div_lt_div_of_pos_right hltR hd2_pos
              _ = ((r_in : ℝ) / (d : ℝ)) ^ 2 := by ring
          rw [Set.disjoint_left]
          intro x hxH hxT
          have h1 : (x 0) ^ 2 + (x 1) ^ 2 < (7 / 8 : ℝ) ^ 2 := hSub hxH
          have h2 : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := hxT.1
          linarith
      · 
        obtain ⟨⟨nx, ny⟩, _, hAnyMin⟩ := List.any_eq_true.mp hCase4
        obtain ⟨p_min, _, hConds⟩ := List.any_eq_true.mp hAnyMin
        obtain ⟨⟨hPosB, hSqB⟩, hAllGe⟩ :=
          (Bool.and_eq_true_iff.mp hConds).imp_left Bool.and_eq_true_iff.mp
        let l_min : ℤ := nx * p_min.1 + ny * p_min.2.1
        have hPosZ : 0 < l_min := of_decide_eq_true hPosB
        have hSqZ : r_out * r_out * (nx * nx + ny * ny) < l_min * l_min := of_decide_eq_true hSqB
        let γ : ℝ := (l_min : ℝ) / (d : ℝ)
        have hγ_pos : 0 < γ := div_pos (Int.cast_pos.mpr hPosZ) hdR
        have hSub : hullZ d pts ⊆ ellLin (nx, ny, 0) ⁻¹' Set.Ici γ := by
          apply convexHull_min
          · intro x hx
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
            have hge : l_min ≤ nx * p.1 + ny * p.2.1 :=
              of_decide_eq_true (List.all_eq_true.mp hAllGe p hp)
            change γ ≤ ellLin (nx, ny, 0) (scaleR3 d p)
            rw [hEllScale]
            have hDot : dotZ (nx, ny, 0) p = nx * p.1 + ny * p.2.1 := by simp [dotZ]
            rw [hDot]
            exact div_le_div_of_nonneg_right (Int.cast_le.mpr hge) hdR.le
          · exact Convex.linear_preimage (convex_Ici γ) (ellLin (nx, ny, 0))
        have hSqR : (9 / 8 : ℝ) ^ 2 * ((nx : ℝ) ^ 2 + (ny : ℝ) ^ 2) < γ ^ 2 := by
          have hCast : ((r_out * r_out * (nx * nx + ny * ny) : ℤ) : ℝ) <
              ((l_min * l_min : ℤ) : ℝ) := Int.cast_lt.mpr hSqZ
          push_cast at hCast
          have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := sq_pos_of_pos hdR
          have hDiv := div_lt_div_of_pos_right hCast hd2_pos
          rw [← hrout_val]
          calc ((r_out : ℝ) / (d : ℝ)) ^ 2 * ((nx : ℝ) ^ 2 + (ny : ℝ) ^ 2)
              = (r_out : ℝ) * (r_out : ℝ) * ((nx : ℝ) * (nx : ℝ) + (ny : ℝ) * (ny : ℝ)) /
                  (d : ℝ) ^ 2 := by ring
            _ < (l_min : ℝ) * (l_min : ℝ) / (d : ℝ) ^ 2 := hDiv
            _ = γ ^ 2 := by dsimp [γ]; ring
        rw [Set.disjoint_left]
        intro x hxH hxT
        have hGe : γ ≤ ellLin (nx, ny, 0) x := hSub hxH
        rw [hEllApply] at hGe; push_cast at hGe
        have hRad : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := hxT.2.1
        nlinarith [sq_nonneg ((nx : ℝ) * x 1 - (ny : ℝ) * x 0),
          sq_nonneg (nx : ℝ), sq_nonneg (ny : ℝ)]
    refine ⟨hStrictSep, ?_, ?_, ?_, ?_, ?_, hCross, hTorus⟩
    · intro d hd p1 q1 p2 q2 hB
      rcases Bool.or_eq_true_iff.mp hB with h1 | h2 <;>
      · obtain ⟨n, _, hn⟩ := List.any_eq_true.mp ‹_›
        exact hStrictSep d hd n [p1, q1] [p2, q2] hn
    · intro d hd p q a b c hB
      rcases Bool.or_eq_true_iff.mp hB with h1 | h2 <;>
      · obtain ⟨n, _, hn⟩ := List.any_eq_true.mp ‹_›
        exact hStrictSep d hd n [p, q] [a, b, c] hn
    · intro d hd a1 b1 c1 a2 b2 c2 hB
      rcases Bool.or_eq_true_iff.mp hB with h1 | h2 <;>
      · obtain ⟨n, _, hn⟩ := List.any_eq_true.mp ‹_›
        exact hStrictSep d hd n [a1, b1, c1] [a2, b2, c2] hn
    · intro d hd p a q hB
      obtain ⟨n, _, hn⟩ := List.any_eq_true.mp hB
      have hF := hFarkas d hd n p a [q] hn
      rwa [hHullPair d a q] at hF
    · intro d hd p a b c hB
      obtain ⟨n, _, hn⟩ := List.any_eq_true.mp hB
      have hF := hFarkas d hd n p a [b, c] hn
      rwa [hHullTriple d a b c] at hF

  rcases hGeom with
    ⟨hStrictSound, hSegSegSound, hSegTriSound, hTriTriSound, hAdjSegSound, hAdjTriSound,
     hCrossSound, hTorusSound⟩

  
  
  
  have hScale64 : scaleR3 64 = q64ToR3 := rfl
  have hGetCongr : ∀ {L : List R3} {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    rintro _ _ _ _ _ rfl; rfl
  have hEndpoints :
      IsSimplePoly b8AfterSlideVerts ∧
      ValidRoundingRadius b8AfterSlideVerts (1 / 1024 : ℝ) ∧
      IsSimplePoly frame10BlueVerts ∧
      ValidRoundingRadius frame10BlueVerts (1 / 1024 : ℝ) ∧
      IsSimplePoly frame10GreenVerts ∧
      ValidRoundingRadius frame10GreenVerts (1 / 1024 : ℝ) ∧
      ValidEndLink b8AfterSlideVerts frame8GreenVerts (1 / 1024 : ℝ) ∧
      ValidEndLink frame10BlueVerts frame10GreenVerts (1 / 1024 : ℝ) := by
    have hPlUnit : ∀ (L : List R3) (hLen : 3 ≤ L.length) (m : ℕ) (hm : m < L.length) (β : ℝ),
        0 ≤ β → β < 1 →
        plCurve L ((m : ℝ) + β) =
          (1 - β) • (L[m]'hm) +
            β • (L[(m + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
      intro L hLen m hm β hβ0 hβ1
      have hNe : L.length ≠ 0 := by omega
      have hnR_pos : (0 : ℝ) < (L.length : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_le : (m : ℝ) + 1 ≤ (L.length : ℝ) := by exact_mod_cast hm
      have hDivFloor : Int.floor (((m : ℝ) + β) / (L.length : ℝ)) = 0 := by
        rw [Int.floor_eq_iff]
        simp only [Int.cast_zero, zero_add]
        exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg m) hβ0) hnR_pos.le,
          (div_lt_one hnR_pos).mpr (by linarith)⟩
      have hsFloor : Int.floor ((m : ℝ) + β) = (m : ℤ) := by
        rw [Int.floor_eq_iff]
        simp only [Int.cast_natCast]
        exact ⟨by linarith, by linarith⟩
      unfold plCurve
      simp only [hNe, ↓reduceDIte, hDivFloor, Int.cast_zero, mul_zero, sub_zero, hsFloor,
        Int.toNat_natCast, add_sub_cancel_left]
      rw [hGetCongr _ hm (Nat.mod_eq_of_lt hm)]
    have hPlNegEps : ∀ (L : List R3), 3 ≤ L.length → ∀ (k : Fin L.length),
        plCurve L ((k.val : ℝ) - (1 / 1024 : ℝ)) =
          (1 / 1024 : ℝ) •
              (L[(k.val + L.length - 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) +
            (1023 / 1024 : ℝ) • (L[k.val]'k.isLt) := by
      intro L hLen k
      by_cases hk0 : k.val = 0
      · have hNe : L.length ≠ 0 := by omega
        have hnR_pos : (0 : ℝ) < (L.length : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn3 : (3 : ℝ) ≤ (L.length : ℝ) := by exact_mod_cast hLen
        have hDivFloor : Int.floor (((0 : ℝ) - (1 / 1024 : ℝ)) / (L.length : ℝ)) = -1 := by
          rw [Int.floor_eq_iff]
          refine ⟨?_, ?_⟩
          · rw [le_div_iff₀ hnR_pos]; push_cast; linarith
          · rw [div_lt_iff₀ hnR_pos]; push_cast; linarith
        let s : ℝ := ((0 : ℝ) - (1 / 1024 : ℝ)) - (L.length : ℝ) * ((-1 : ℤ) : ℝ)
        have hs_eq : s = ((L.length - 1 : ℕ) : ℝ) + (1023 / 1024 : ℝ) := by
          dsimp [s]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hsFloor : Int.floor s = ((L.length - 1 : ℕ) : ℤ) := by
          rw [hs_eq, Int.floor_eq_iff]
          refine ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hModPrev : (L.length - 1) % L.length = (k.val + L.length - 1) % L.length := by
          rw [hk0, zero_add]
        have hModZero : (L.length - 1 + 1) % L.length = k.val := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self, hk0]
        have hParam0 : (k.val : ℝ) - (1 / 1024 : ℝ) = (0 : ℝ) - (1 / 1024 : ℝ) := by
          rw [hk0, Nat.cast_zero]
        rw [hParam0]
        unfold plCurve
        simp only [hNe, ↓reduceDIte, hDivFloor]
        change (1 - (s - (((Int.floor s).toNat : ℕ) : ℝ))) • L[(Int.floor s).toNat % L.length]'_ +
          (s - (((Int.floor s).toNat : ℕ) : ℝ)) • L[((Int.floor s).toNat + 1) % L.length]'_ = _
        have hToNat : (Int.floor s).toNat = L.length - 1 := by rw [hsFloor]; rfl
        have hAlpha : s - (((Int.floor s).toNat : ℕ) : ℝ) = 1023 / 1024 := by
          rw [hToNat, hs_eq]; ring
        have hOneSub : 1 - (s - (((Int.floor s).toNat : ℕ) : ℝ)) = 1 / 1024 := by
          rw [hAlpha]; norm_num
        have hGet1 : L[(Int.floor s).toNat % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hNe)) =
            L[(k.val + L.length - 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) :=
          hGetCongr _ _ (by rw [hToNat, hModPrev])
        have hGet2 : L[((Int.floor s).toNat + 1) % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hNe)) =
            L[k.val]'k.isLt :=
          hGetCongr _ _ (by rw [hToNat, hModZero])
        rw [hOneSub, hAlpha, hGet1, hGet2]
      · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
        have hm_lt : k.val - 1 < L.length := by omega
        have hEqParam : (k.val : ℝ) - (1 / 1024 : ℝ) =
            ((k.val - 1 : ℕ) : ℝ) + (1023 / 1024 : ℝ) := by
          rw [Nat.cast_sub hk_pos]; push_cast; ring
        rw [hEqParam, hPlUnit L hLen (k.val - 1) hm_lt (1023 / 1024) (by norm_num) (by norm_num)]
        have hPrevIdx : k.val - 1 = (k.val + L.length - 1) % L.length := by
          have : k.val + L.length - 1 = L.length + (k.val - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hm_lt]
        have hCurrIdx : (k.val - 1 + 1) % L.length = k.val := by
          rw [Nat.sub_add_cancel hk_pos, Nat.mod_eq_of_lt k.isLt]
        rw [hGetCongr hm_lt (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) hPrevIdx,
            hGetCongr _ k.isLt hCurrIdx]
        norm_num
    have hScale1024 : ∀ p : ℤ × ℤ × ℤ,
        q64ToR3 p = scaleR3 65536 (1024 * p.1, 1024 * p.2.1, 1024 * p.2.2) := by
      intro p; ext i; fin_cases i <;> simp [q64ToR3, scaleR3, BraidClosure.mkR3] <;> ring
    have hScaleCombPos : ∀ p q : ℤ × ℤ × ℤ,
        (1 - (1 / 1024 : ℝ)) • q64ToR3 p + (1 / 1024 : ℝ) • q64ToR3 q =
          scaleR3 65536 (1023 * p.1 + q.1, 1023 * p.2.1 + q.2.1, 1023 * p.2.2 + q.2.2) := by
      intro p q; ext i
      fin_cases i <;>
        simp [q64ToR3, scaleR3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        ring
    have hScaleCombNeg : ∀ p q : ℤ × ℤ × ℤ,
        (1 / 1024 : ℝ) • q64ToR3 p + (1023 / 1024 : ℝ) • q64ToR3 q =
          scaleR3 65536 (p.1 + 1023 * q.1, p.2.1 + 1023 * q.2.1, p.2.2 + 1023 * q.2.2) := by
      intro p q; ext i
      fin_cases i <;>
        simp [q64ToR3, scaleR3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        ring
    have hCornerEq : ∀ (V : List (ℤ × ℤ × ℤ)), 3 ≤ V.length →
        ∀ (k : Fin (V.map q64ToR3).length),
          cornerTri (V.map q64ToR3) (1 / 1024 : ℝ) k =
            hullZ 65536 (cornerTri65536 V ⟨k.val, by simpa using k.isLt⟩) := by
      intro V hLen k
      have hLenR : 3 ≤ (V.map q64ToR3).length := by simpa using hLen
      let k' : Fin V.length := ⟨k.val, by simpa using k.isLt⟩
      have hNeg := hPlNegEps (V.map q64ToR3) hLenR k
      have hPos := hPlUnit (V.map q64ToR3) hLenR k.val k.isLt (1 / 1024) (by norm_num) (by norm_num)
      unfold cornerTri
      rw [hNeg, hPos]
      simp only [List.length_map, List.getElem_map]
      rw [hScaleCombNeg, hScaleCombPos, hScale1024 (V[k.val]'k'.isLt)]
      exact (hHullTriple 65536 _ _ _).symm
    have hTruncEq : ∀ (V : List (ℤ × ℤ × ℤ)), 3 ≤ V.length →
        ∀ (j : Fin (V.map q64ToR3).length),
          truncSeg (V.map q64ToR3) (1 / 1024 : ℝ) j =
            hullZ 65536 (truncSeg65536 V ⟨j.val, by simpa using j.isLt⟩) := by
      intro V hLen j
      have hLenR : 3 ≤ (V.map q64ToR3).length := by simpa using hLen
      have hEq1 : (j.val : ℝ) + 1 - (1 / 1024 : ℝ) = (j.val : ℝ) + (1023 / 1024 : ℝ) := by ring
      have hPos1 := hPlUnit (V.map q64ToR3) hLenR j.val j.isLt (1 / 1024) (by norm_num) (by norm_num)
      have hPos2 := hPlUnit (V.map q64ToR3) hLenR j.val j.isLt (1023 / 1024) (by norm_num) (by norm_num)
      have h1Sub : (1 : ℝ) - (1023 / 1024 : ℝ) = 1 / 1024 := by norm_num
      unfold truncSeg
      rw [hEq1, hPos1, hPos2, h1Sub]
      simp only [List.length_map, List.getElem_map]
      rw [hScaleCombPos, hScaleCombNeg]
      exact (hHullPair 65536 _ _).symm
    have hFullSegEq : ∀ (V : List (ℤ × ℤ × ℤ)) (i : Fin V.length),
        segment ℝ ((V.map q64ToR3)[i.val]'(by simp))
          ((V.map q64ToR3)[(i.val + 1) % V.length]'(by
            rw [List.length_map]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          hullZ 65536 (fullSeg65536 V i) := by
      intro V i
      simp only [List.getElem_map, hScale1024]
      exact (hHullPair 65536 _ _).symm
    have hEndpointSound : ∀ (V : List (ℤ × ℤ × ℤ)),
        checkEndpointPolyZ V = true →
        IsSimplePoly (V.map q64ToR3) ∧
        ValidRoundingRadius (V.map q64ToR3) (1 / 1024 : ℝ) ∧
        Disjoint (roundEnv (V.map q64ToR3) (1 / 1024 : ℝ)) rbgTorus3 := by
      intro V hChk
      obtain ⟨hLenB, hAllI⟩ := Bool.and_eq_true_iff.mp hChk
      have hLen : 3 ≤ V.length := of_decide_eq_true hLenB
      have hLenR : 3 ≤ (V.map q64ToR3).length := by simpa using hLen
      have hRow : ∀ i : Fin V.length, _ := fun i =>
        List.all_eq_true.mp hAllI i (List.mem_finRange i)
      have hSegSimp : SegmentSimple (V.map q64ToR3) := by
        refine ⟨hLenR, ?_, ?_, ?_⟩
        · intro i
          let i' : Fin V.length := ⟨i.val, by simpa using i.isLt⟩
          obtain ⟨⟨⟨hAdj, _⟩, _⟩, _⟩ :=
            (((Bool.and_eq_true_iff.mp (hRow i')).imp_left Bool.and_eq_true_iff.mp).imp_left
              (fun h => h.imp_left Bool.and_eq_true_iff.mp))
          have hA := (hAdjSegSound 64 (by decide) _ _ _ hAdj).1
          rw [hScale64] at hA
          simpa [i', List.length_map, List.getElem_map] using hA
        · intro i
          let i' : Fin V.length := ⟨i.val, by simpa using i.isLt⟩
          obtain ⟨⟨⟨hAdj, _⟩, _⟩, _⟩ :=
            (((Bool.and_eq_true_iff.mp (hRow i')).imp_left Bool.and_eq_true_iff.mp).imp_left
              (fun h => h.imp_left Bool.and_eq_true_iff.mp))
          have hA := (hAdjSegSound 64 (by decide) _ _ _ hAdj).2
          rw [hScale64] at hA
          simpa [i', List.length_map, List.getElem_map] using hA
        · intro i j hij hij1 hji1
          let i' : Fin V.length := ⟨i.val, by simpa using i.isLt⟩
          let j' : Fin V.length := ⟨j.val, by simpa using j.isLt⟩
          have hAllJ := (Bool.and_eq_true_iff.mp (hRow i')).2
          have hCell := List.all_eq_true.mp hAllJ j' (List.mem_finRange j')
          have hNonAdjB := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hCell).1).1
          have hCond : i'.val ≠ j'.val ∧ (i'.val + 1) % V.length ≠ j'.val ∧
              (j'.val + 1) % V.length ≠ i'.val := by
            refine ⟨hij, ?_, ?_⟩
            · simpa [List.length_map] using hij1
            · simpa [List.length_map] using hji1
          simp only [decide_eq_true hCond, ↓reduceIte] at hNonAdjB
          have hDisj := hSegSegSound 64 (by decide) _ _ _ _ hNonAdjB
          rw [hHullPair, hHullPair, hScale64] at hDisj
          simpa [i', j', List.length_map, List.getElem_map] using hDisj
      have hIff := pl_curve_iff_segment_simple (V.map q64ToR3) hLenR
      have hSimp : IsSimplePoly (V.map q64ToR3) := hIff.2.1.mpr hSegSimp
      have hValid : ValidRoundingRadius (V.map q64ToR3) (1 / 1024 : ℝ) := by
        refine ⟨hLenR, by norm_num, by norm_num, ?_, ?_⟩
        · intro i j hij
          let i' : Fin V.length := ⟨i.val, by simpa using i.isLt⟩
          let j' : Fin V.length := ⟨j.val, by simpa using j.isLt⟩
          have hij' : i' ≠ j' := fun hEq => hij (Fin.ext (Fin.mk.inj hEq))
          have hAllJ := (Bool.and_eq_true_iff.mp (hRow i')).2
          have hCell := List.all_eq_true.mp hAllJ j' (List.mem_finRange j')
          have hTriB := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hCell).1).2
          simp only [decide_eq_true hij', ↓reduceIte] at hTriB
          rw [hCornerEq V hLen i, hCornerEq V hLen j]
          exact hTriTriSound 65536 (by decide) _ _ _ _ _ _ hTriB
        · intro k j hjk hmod
          let k' : Fin V.length := ⟨k.val, by simpa using k.isLt⟩
          let j' : Fin V.length := ⟨j.val, by simpa using j.isLt⟩
          have hCond : j'.val ≠ k'.val ∧ (j'.val + 1) % V.length ≠ k'.val :=
            ⟨hjk, by simpa [List.length_map] using hmod⟩
          have hAllJ := (Bool.and_eq_true_iff.mp (hRow k')).2
          have hCell := List.all_eq_true.mp hAllJ j' (List.mem_finRange j')
          have hSegTriB := (Bool.and_eq_true_iff.mp hCell).2
          simp only [decide_eq_true hCond, ↓reduceIte] at hSegTriB
          rw [hCornerEq V hLen k, hTruncEq V hLen j]
          exact (hSegTriSound 65536 (by decide) _ _ _ _ _ hSegTriB).symm
      have hDisjTorus : Disjoint (roundEnv (V.map q64ToR3) (1 / 1024 : ℝ)) rbgTorus3 := by
        change Disjoint (plPolyImage (V.map q64ToR3) ∪ _) rbgTorus3
        rw [hIff.1, Set.disjoint_union_left]
        refine ⟨Set.disjoint_iUnion_left.mpr ?_, Set.disjoint_iUnion_left.mpr ?_⟩
        · intro i
          let i' : Fin V.length := ⟨i.val, by simpa using i.isLt⟩
          obtain ⟨⟨⟨_, hAvSeg⟩, _⟩, _⟩ :=
            (((Bool.and_eq_true_iff.mp (hRow i')).imp_left Bool.and_eq_true_iff.mp).imp_left
              (fun h => h.imp_left Bool.and_eq_true_iff.mp))
          have hD := hTorusSound 64 (by decide) (by decide) _ hAvSeg
          rw [hHullPair, hScale64] at hD
          simpa [i', List.length_map, List.getElem_map] using hD
        · intro k
          let k' : Fin V.length := ⟨k.val, by simpa using k.isLt⟩
          have hAvTri := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hRow k')).1).2
          rw [hCornerEq V hLen k]
          exact hTorusSound 65536 (by decide) (by decide) _ hAvTri
      exact ⟨hSimp, hValid, hDisjTorus⟩
    have hCrossSoundEnv : ∀ (VB VG : List (ℤ × ℤ × ℤ)),
        3 ≤ VB.length → 3 ≤ VG.length →
        checkCrossEnvZ VB VG = true →
        Disjoint (roundEnv (VB.map q64ToR3) (1 / 1024 : ℝ))
          (roundEnv (VG.map q64ToR3) (1 / 1024 : ℝ)) := by
      intro VB VG hLenB hLenG hCross
      have hIffB := pl_curve_iff_segment_simple (VB.map q64ToR3) (by simpa using hLenB)
      have hIffG := pl_curve_iff_segment_simple (VG.map q64ToR3) (by simpa using hLenG)
      change Disjoint (plPolyImage (VB.map q64ToR3) ∪ _) (plPolyImage (VG.map q64ToR3) ∪ _)
      rw [hIffB.1, hIffG.1, Set.disjoint_union_left]
      refine ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩, Set.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
      · refine Set.disjoint_iUnion_left.mpr (fun i => Set.disjoint_iUnion_right.mpr (fun j => ?_))
        let i' : Fin VB.length := ⟨i.val, by simpa using i.isLt⟩
        let j' : Fin VG.length := ⟨j.val, by simpa using j.isLt⟩
        have hCell := List.all_eq_true.mp
          (List.all_eq_true.mp hCross i' (List.mem_finRange i')) j' (List.mem_finRange j')
        have h1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp hCell).1).1).1
        have hD := hSegSegSound 65536 (by decide) _ _ _ _ h1
        rw [← hFullSegEq VB i', ← hFullSegEq VG j'] at hD
        simpa [i', j', List.length_map] using hD
      · refine Set.disjoint_iUnion_left.mpr (fun i => Set.disjoint_iUnion_right.mpr (fun j => ?_))
        let i' : Fin VB.length := ⟨i.val, by simpa using i.isLt⟩
        let j' : Fin VG.length := ⟨j.val, by simpa using j.isLt⟩
        have hCell := List.all_eq_true.mp
          (List.all_eq_true.mp hCross i' (List.mem_finRange i')) j' (List.mem_finRange j')
        have h2 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp hCell).1).1).2
        rw [hCornerEq VG hLenG j]
        have hD := hSegTriSound 65536 (by decide) _ _ _ _ _ h2
        rw [← hFullSegEq VB i'] at hD
        simpa [i', List.length_map] using hD
      · refine Set.disjoint_iUnion_left.mpr (fun i => Set.disjoint_iUnion_right.mpr (fun j => ?_))
        let i' : Fin VB.length := ⟨i.val, by simpa using i.isLt⟩
        let j' : Fin VG.length := ⟨j.val, by simpa using j.isLt⟩
        have hCell := List.all_eq_true.mp
          (List.all_eq_true.mp hCross i' (List.mem_finRange i')) j' (List.mem_finRange j')
        have h3 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hCell).1).2
        rw [hCornerEq VB hLenB i]
        have hD := (hSegTriSound 65536 (by decide) _ _ _ _ _ h3).symm
        rw [← hFullSegEq VG j'] at hD
        simpa [j', List.length_map] using hD
      · refine Set.disjoint_iUnion_left.mpr (fun i => Set.disjoint_iUnion_right.mpr (fun j => ?_))
        let i' : Fin VB.length := ⟨i.val, by simpa using i.isLt⟩
        let j' : Fin VG.length := ⟨j.val, by simpa using j.isLt⟩
        have hCell := List.all_eq_true.mp
          (List.all_eq_true.mp hCross i' (List.mem_finRange i')) j' (List.mem_finRange j')
        have h4 := (Bool.and_eq_true_iff.mp hCell).2
        rw [hCornerEq VB hLenB i, hCornerEq VG hLenG j]
        exact hTriTriSound 65536 (by decide) _ _ _ _ _ _ h4
    have hD1 : checkEndpointPolyZ b8AfterSlideQ64 = true := by decide
    have hD2 : checkEndpointPolyZ frame8GreenQ64 = true := by decide
    have hD3 : checkEndpointPolyZ frame10BlueQ64 = true := by decide
    have hD4 : checkEndpointPolyZ frame10GreenQ64 = true := by decide
    have hD5 : checkCrossEnvZ b8AfterSlideQ64 frame8GreenQ64 = true := by decide
    have hD6 : checkCrossEnvZ frame10BlueQ64 frame10GreenQ64 = true := by decide
    obtain ⟨hSB8, hVB8, hTB8⟩ := hEndpointSound b8AfterSlideQ64 hD1
    obtain ⟨hSG8, hVG8, hTG8⟩ := hEndpointSound frame8GreenQ64 hD2
    obtain ⟨hSB10, hVB10, hTB10⟩ := hEndpointSound frame10BlueQ64 hD3
    obtain ⟨hSG10, hVG10, hTG10⟩ := hEndpointSound frame10GreenQ64 hD4
    have hCross8 := hCrossSoundEnv b8AfterSlideQ64 frame8GreenQ64 (by decide) (by decide) hD5
    have hCross10 := hCrossSoundEnv frame10BlueQ64 frame10GreenQ64 (by decide) (by decide) hD6
    exact ⟨hSB8, hVB8, hSB10, hVB10, hSG10, hVG10,
      ⟨hSB8, hVB8, hSG8, hVG8, hTB8, hTG8, hCross8⟩,
      ⟨hSB10, hVB10, hSG10, hVG10, hTB10, hTG10, hCross10⟩⟩

  rcases hEndpoints with
    ⟨hSimp_after, hValid_after, hSimp_b10, hValid_b10, hSimp_g10, hValid_g10, hEndStart, hEnd10⟩

  
  
  
  have hPolyChain :
      Relation.ReflTransGen PolyLinkStep
        (b8AfterSlideVerts, frame8GreenVerts) (frame10BlueVerts, frame10GreenVerts) := by
    have hChainMem : ∀ (L : List (ℤ × ℤ × ℤ)) (k : ℕ) (hk : k + 1 < L.length),
        (L[k]'(Nat.lt_of_succ_lt hk), L[k + 1]'hk) ∈ chainEdges L := by
      intro L
      induction L with
      | nil => intro k hk; simp at hk
      | cons x tl ih =>
        cases tl with
        | nil => intro k hk; simp at hk
        | cons y tl' =>
          intro k hk
          cases k with
          | zero => exact List.mem_cons_self
          | succ k' =>
            exact List.mem_cons_of_mem _ (ih k' (by simpa using hk))
    have hCycleMem : ∀ (W : List (ℤ × ℤ × ℤ)), 3 ≤ W.length →
        ∀ j : Fin W.length,
          (W[j.val]'j.isLt,
           W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ∈ cycleEdges W := by
      intro W hLenW j
      cases W with
      | nil => simp at hLenW
      | cons w0 ws =>
        let L := (w0 :: ws) ++ [w0]
        have hjL : j.val + 1 < L.length := by simp [L]; omega
        have hMem := hChainMem L j.val hjL
        have hFirst : L[j.val]'(Nat.lt_of_succ_lt hjL) = (w0 :: ws)[j.val]'j.isLt :=
          List.getElem_append_left j.isLt
        have hSecond : L[j.val + 1]'hjL =
            (w0 :: ws)[(j.val + 1) % (w0 :: ws).length]'(Nat.mod_lt _ (by simp)) := by
          by_cases hlt : j.val + 1 < (w0 :: ws).length
          · rw [List.getElem_append_left hlt]
            congr 1
            exact (Nat.mod_eq_of_lt hlt).symm
          · have hEqLen : j.val + 1 = (w0 :: ws).length := by have := j.isLt; omega
            have hGe : (w0 :: ws).length ≤ j.val + 1 := hEqLen.symm.le
            rw [List.getElem_append_right hGe]
            simp [hEqLen]
        rw [hFirst, hSecond] at hMem
        exact hMem
    have hNonColProps : ∀ (A B C : R3), ¬ Collinear ℝ ({A, B, C} : Set R3) →
        A ≠ B ∧ B ≠ C ∧ A ≠ C ∧
        C ∉ segment ℝ A B ∧
        A ∉ segment ℝ B C ∧
        segment ℝ A B ∩ segment ℝ B C ⊆ {B} := by
      intro A B C hNC
      have hAB : A ≠ B := fun hEq => hNC (by subst hEq; simpa using collinear_pair ℝ A C)
      have hBC : B ≠ C := fun hEq => hNC (by subst hEq; simpa using collinear_pair ℝ A B)
      have hAC : A ≠ C := fun hEq => hNC (by
        subst hEq
        have : ({A, B, A} : Set R3) = {A, B} := by ext x; simp [or_comm]
        rw [this]; exact collinear_pair ℝ A B)
      have hC_not : C ∉ segment ℝ A B := by
        intro hMem
        rw [segment_eq_image] at hMem
        rcases hMem with ⟨θ, _, hC⟩
        dsimp only at hC
        apply hNC
        rw [collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set R3))]
        refine ⟨B - A, fun p hp => ?_⟩
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp [vadd_eq_add]⟩
        · refine ⟨θ, ?_⟩
          rw [← hC, vadd_eq_add, smul_sub, sub_smul, one_smul]
          abel
      have hA_not : A ∉ segment ℝ B C := by
        intro hMem
        rw [segment_eq_image] at hMem
        rcases hMem with ⟨θ, _, hA⟩
        dsimp only at hA
        apply hNC
        rw [collinear_iff_of_mem (by simp : C ∈ ({A, B, C} : Set R3))]
        refine ⟨B - C, fun p hp => ?_⟩
        rcases hp with rfl | rfl | rfl
        · refine ⟨1 - θ, ?_⟩
          rw [← hA, vadd_eq_add, smul_sub, sub_smul, one_smul, sub_smul, one_smul]
          abel
        · exact ⟨1, by simp [vadd_eq_add]⟩
        · exact ⟨0, by simp⟩
      have hInter : segment ℝ A B ∩ segment ℝ B C ⊆ {B} := by
        rintro x ⟨hx1, hx2⟩
        rw [segment_eq_image] at hx1 hx2
        rcases hx1 with ⟨θ₁, ⟨hθ₁0, hθ₁1⟩, rfl⟩
        rcases hx2 with ⟨θ₂, ⟨hθ₂0, hθ₂1⟩, hEq⟩
        dsimp only at hEq ⊢
        by_cases h1 : θ₁ = 1
        · subst h1; simp
        · exfalso
          have hlt1 : θ₁ < 1 := lt_of_le_of_ne hθ₁1 h1
          have hPos : 0 < 1 - θ₁ := by linarith
          have hRel : A = (θ₂ / (1 - θ₁)) • (C - B) + B := by
            have hVec : (1 - θ₁) • (A - B) = θ₂ • (C - B) := by
              calc (1 - θ₁) • (A - B)
                  = ((1 - θ₁) • A + θ₁ • B) - B := by
                      rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul]; abel
                _ = ((1 - θ₂) • B + θ₂ • C) - B := by rw [hEq]
                _ = θ₂ • (C - B) := by rw [smul_sub, sub_smul, one_smul]; abel
            have hScale := congrArg ((1 - θ₁)⁻¹ • ·) hVec
            rw [inv_smul_smul₀ hPos.ne', smul_smul, inv_mul_eq_div] at hScale
            calc A = (A - B) + B := by abel
              _ = (θ₂ / (1 - θ₁)) • (C - B) + B := by rw [hScale]
          apply hNC
          rw [collinear_iff_of_mem (by simp : B ∈ ({A, B, C} : Set R3))]
          refine ⟨C - B, fun p hp => ?_⟩
          rcases hp with rfl | rfl | rfl
          · exact ⟨θ₂ / (1 - θ₁), by rw [vadd_eq_add]; exact hRel⟩
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp [vadd_eq_add]⟩
      exact ⟨hAB, hBC, hAC, hC_not, hA_not, hInter⟩
    
    have hHeadSound : ∀ (A B C D : ℤ × ℤ × ℤ) (rest W : List (ℤ × ℤ × ℤ)),
        checkHeadTriZ A B C D rest W = true →
        IsSimplePoly (W.map q64ToR3) →
        Disjoint (plPolyImage (W.map q64ToR3)) rbgTorus3 →
        let V₁ := (A :: C :: D :: rest).map q64ToR3
        let V₂ := (A :: B :: C :: D :: rest).map q64ToR3
        let W_R := W.map q64ToR3
        (IsSimplePoly V₁ → Disjoint (plPolyImage V₁) rbgTorus3 →
          Disjoint (plPolyImage V₁) (plPolyImage W_R) →
          IsSimplePoly V₂ ∧ Disjoint (plPolyImage V₂) rbgTorus3 ∧
            Disjoint (plPolyImage V₂) (plPolyImage W_R) ∧
            SinglePolyStep (rbgTorus3 ∪ plPolyImage W_R) V₁ V₂) ∧
        (IsSimplePoly V₂ → Disjoint (plPolyImage V₂) rbgTorus3 →
          Disjoint (plPolyImage V₂) (plPolyImage W_R) →
          IsSimplePoly V₁ ∧ Disjoint (plPolyImage V₁) rbgTorus3 ∧
            Disjoint (plPolyImage V₁) (plPolyImage W_R) ∧
            SinglePolyStep (rbgTorus3 ∪ plPolyImage W_R) V₂ V₁) := by
      intro A B C D rest W hChk hSimpW _ V₁ V₂ W_R
      obtain ⟨⟨⟨⟨⟨hCrB, hAvB⟩, hPrevB⟩, hNextB⟩, hMidB⟩, hOtherB⟩ :=
        (((((Bool.and_eq_true_iff.mp hChk).imp_left Bool.and_eq_true_iff.mp).imp_left
          (fun h => h.imp_left Bool.and_eq_true_iff.mp)).imp_left
          (fun h => h.imp_left (fun h2 => h2.imp_left Bool.and_eq_true_iff.mp))).imp_left
          (fun h => h.imp_left (fun h2 => h2.imp_left (fun h3 => h3.imp_left Bool.and_eq_true_iff.mp))))
      let A_R := q64ToR3 A
      let B_R := q64ToR3 B
      let C_R := q64ToR3 C
      let D_R := q64ToR3 D
      let P_last := (D :: rest).getLast (List.cons_ne_nil D rest)
      let P_R := q64ToR3 P_last
      let T := convexHull ℝ ({A_R, B_R, C_R} : Set R3)
      let m := rest.length + 3
      have hm_len1 : V₁.length = m := by simp [V₁, m]
      have hm_len2 : V₂.length = m + 1 := by simp [V₂, m]
      have hm3 : 3 ≤ m := by omega
      have hNC : ¬ Collinear ℝ ({A_R, B_R, C_R} : Set R3) := by
        simpa [hScale64] using hCrossSound 64 (by decide) A B C (bne_iff_ne.mp hCrB)
      obtain ⟨hAB, hBC, hAC, hC_not_AB, hA_not_BC, hAB_BC⟩ := hNonColProps A_R B_R C_R hNC
      have hT_torus : Disjoint T rbgTorus3 := by
        have hD := hTorusSound 64 (by decide) (by decide) [A, B, C] hAvB
        rw [hHullTriple, hScale64] at hD
        exact hD
      have hPrev : segment ℝ P_R A_R ∩ T ⊆ {A_R} := by
        simpa [hScale64] using (hAdjTriSound 64 (by decide) P_last A B C hPrevB).2
      have hNext : segment ℝ C_R D_R ∩ T ⊆ {C_R} := by
        have hN : segment ℝ D_R C_R ∩ convexHull ℝ {C_R, A_R, B_R} ⊆ {C_R} := by
          simpa [hScale64, A_R, B_R, C_R, D_R] using (hAdjTriSound 64 (by decide) D C A B hNextB).2
        have hPerm : ({C_R, A_R, B_R} : Set R3) = {A_R, B_R, C_R} := by
          ext x; simp [or_left_comm, or_comm]
        rw [segment_symm ℝ D_R C_R, hPerm] at hN
        exact hN
      have hLenW : 3 ≤ W.length := by have := hSimpW.1; simpa [W_R] using this
      have hOther : Disjoint (plPolyImage W_R) T := by
        rw [(pl_curve_iff_segment_simple W_R hSimpW.1).1]
        unfold plEdgeUnion
        rw [Set.disjoint_iUnion_left]
        intro j
        let j' : Fin W.length := ⟨j.val, by simpa [W_R] using j.isLt⟩
        have hMem := hCycleMem W hLenW j'
        have hSegTri := List.all_eq_true.mp hOtherB _ hMem
        have hD := hSegTriSound 64 (by decide) _ _ A B C hSegTri
        rw [hHullPair, hHullTriple, hScale64] at hD
        simpa [j', W_R, T, List.length_map, List.getElem_map] using hD
      
      let v₁ : ℕ → R3 := fun r => V₁.getD r 0
      let v₂ : ℕ → R3 := fun r => V₂.getD r 0
      let e₁ : ℕ → Set R3 := fun r => segment ℝ (v₁ r) (v₁ ((r + 1) % m))
      let e₂ : ℕ → Set R3 := fun r => segment ℝ (v₂ r) (v₂ ((r + 1) % (m + 1)))
      have hv1_get : ∀ (r : ℕ) (hr : r < V₁.length), V₁[r]'hr = v₁ r :=
        fun r hr => (List.getD_eq_getElem V₁ 0 hr).symm
      have hv2_get : ∀ (r : ℕ) (hr : r < V₂.length), V₂[r]'hr = v₂ r :=
        fun r hr => (List.getD_eq_getElem V₂ 0 hr).symm
      have hv1_mod : ∀ (k : ℕ), k % V₁.length = k % m := fun k => by rw [hm_len1]
      have hv2_mod : ∀ (k : ℕ), k % V₂.length = k % (m + 1) := fun k => by rw [hm_len2]
      have hv1_0 : v₁ 0 = A_R := rfl
      have hv1_1 : v₁ 1 = C_R := rfl
      have hv1_2 : v₁ 2 = D_R := rfl
      have hv2_0 : v₂ 0 = A_R := rfl
      have hv2_1 : v₂ 1 = B_R := rfl
      have hv2_2 : v₂ 2 = C_R := rfl
      have hv1_last : v₁ (m - 1) = P_R := by
        have hlt : m - 1 < V₁.length := by rw [hm_len1]; omega
        rw [← hv1_get (m - 1) hlt]
        have hEq : P_last = (D :: rest)[rest.length]'(by simp) := by
          dsimp [P_last]; rw [List.getLast_eq_getElem]; simp
        have hIdx : m - 1 = rest.length + 2 := by omega
        simp only [V₁, P_R, hEq, hIdx, List.getElem_map, List.getElem_cons_succ]
      have hv2_shift : ∀ (r : ℕ), 1 ≤ r → r < m → v₂ (r + 1) = v₁ r := by
        intro r hr1 hrm
        rw [← hv2_get (r + 1) (by rw [hm_len2]; omega), ← hv1_get r (by rw [hm_len1]; exact hrm)]
        obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := Nat.exists_eq_add_of_le' hr1
        simp [V₁, V₂]
      have he1_seg : ∀ i : Fin V₁.length,
          segment ℝ (V₁[i.val]'i.isLt)
            (V₁[(i.val + 1) % V₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) = e₁ i.val := by
        intro i
        rw [hv1_get, hv1_get, hv1_mod]
      have he1_seg2 : ∀ i : Fin V₁.length,
          segment ℝ (V₁[(i.val + 1) % V₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
            (V₁[(i.val + 2) % V₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            e₁ ((i.val + 1) % m) := by
        intro i
        rw [hv1_get, hv1_get, hv1_mod, hv1_mod]
        have : (i.val + 2) % m = ((i.val + 1) % m + 1) % m := by rw [Nat.mod_add_mod]
        rw [this]
      have he2_seg : ∀ i : Fin V₂.length,
          segment ℝ (V₂[i.val]'i.isLt)
            (V₂[(i.val + 1) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) = e₂ i.val := by
        intro i
        rw [hv2_get, hv2_get, hv2_mod]
      have he2_seg2 : ∀ i : Fin V₂.length,
          segment ℝ (V₂[(i.val + 1) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
            (V₂[(i.val + 2) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            e₂ ((i.val + 1) % (m + 1)) := by
        intro i
        rw [hv2_get, hv2_get, hv2_mod, hv2_mod]
        have : (i.val + 2) % (m + 1) = ((i.val + 1) % (m + 1) + 1) % (m + 1) := by
          rw [Nat.mod_add_mod]
        rw [this]
      have he2_shift : ∀ (r : ℕ), 1 ≤ r → r < m → e₂ (r + 1) = e₁ r := by
        intro r hr1 hrm
        dsimp [e₁, e₂]
        rw [hv2_shift r hr1 hrm]
        congr 1
        by_cases hlt : r + 1 < m
        · rw [Nat.mod_eq_of_lt (by omega : r + 1 + 1 < m + 1),
              Nat.mod_eq_of_lt hlt, hv2_shift (r + 1) (by omega) hlt]
        · have hm1 : r + 1 + 1 = m + 1 := by omega
          have hm2 : r + 1 = m := by omega
          rw [hm1, hm2, Nat.mod_self, Nat.mod_self, hv2_0, hv1_0]
      have he1_0 : e₁ 0 = segment ℝ A_R C_R := by
        dsimp [e₁]; rw [Nat.mod_eq_of_lt (by omega : 1 < m), hv1_0, hv1_1]
      have he1_1 : e₁ 1 = segment ℝ C_R D_R := by
        dsimp [e₁]; rw [Nat.mod_eq_of_lt (by omega : 2 < m), hv1_1, hv1_2]
      have he1_last : e₁ (m - 1) = segment ℝ P_R A_R := by
        dsimp [e₁]
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self, hv1_last, hv1_0]
      have he2_0 : e₂ 0 = segment ℝ A_R B_R := by
        dsimp [e₂]; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1), hv2_0, hv2_1]
      have he2_1 : e₂ 1 = segment ℝ B_R C_R := by
        dsimp [e₂]; rw [Nat.mod_eq_of_lt (by omega : 2 < m + 1), hv2_1, hv2_2]
      have hMid : ∀ (r : ℕ), 2 ≤ r → r + 1 < m → Disjoint (e₁ r) T := by
        intro r hr2 hr_lt
        let k := r - 2
        have hk_eq : r = k + 2 := by omega
        have hk_lt : k + 1 < (D :: rest).length := by simp; omega
        have hMem := hChainMem (D :: rest) k hk_lt
        have hSegTri := List.all_eq_true.mp hMidB _ hMem
        have hD := hSegTriSound 64 (by decide) _ _ A B C hSegTri
        rw [hHullPair, hHullTriple, hScale64] at hD
        have hEqSeg : e₁ r =
            segment ℝ (q64ToR3 ((D :: rest)[k]'(Nat.lt_of_succ_lt hk_lt)))
              (q64ToR3 ((D :: rest)[k + 1]'hk_lt)) := by
          dsimp [e₁]
          have hm1 : (r + 1) % m = k + 3 := by rw [Nat.mod_eq_of_lt hr_lt]; omega
          rw [hm1, hk_eq, ← hv1_get (k + 2) (by rw [hm_len1]; omega),
              ← hv1_get (k + 3) (by rw [hm_len1]; omega)]
          simp only [V₁, List.getElem_map, List.getElem_cons_succ]
        rw [hEqSeg]
        exact hD
      have hAC_sub_T : segment ℝ A_R C_R ⊆ T :=
        segment_subset_convexHull (by simp) (by simp)
      have hAB_sub_T : segment ℝ A_R B_R ⊆ T :=
        segment_subset_convexHull (by simp) (by simp)
      have hBC_sub_T : segment ℝ B_R C_R ⊆ T :=
        segment_subset_convexHull (by simp) (by simp)
      have hEdgeInterT : plEdgeUnion V₁ ∩ T = segment ℝ A_R C_R := by
        apply Set.Subset.antisymm
        · rintro x ⟨hxU, hxT⟩
          rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
          rw [he1_seg i] at hxi
          have hi_lt : i.val < m := by simpa [hm_len1] using i.isLt
          by_cases h0 : i.val = 0
          · rwa [h0, he1_0] at hxi
          · by_cases h1 : i.val = 1
            · rw [h1, he1_1] at hxi
              have hxC : x = C_R := hNext ⟨hxi, hxT⟩
              rw [hxC]; exact right_mem_segment ℝ A_R C_R
            · by_cases hlast : i.val = m - 1
              · rw [hlast, he1_last] at hxi
                have hxA : x = A_R := hPrev ⟨hxi, hxT⟩
                rw [hxA]; exact left_mem_segment ℝ A_R C_R
              · exfalso
                exact Set.disjoint_left.mp (hMid i.val (by omega) (by omega)) hxi hxT
        · refine Set.subset_inter ?_ hAC_sub_T
          intro x hx
          refine Set.mem_iUnion.mpr ⟨⟨0, by rw [hm_len1]; omega⟩, ?_⟩
          rw [he1_seg]
          simpa [he1_0] using hx
      have hEdgeSub12 : plEdgeUnion V₂ ⊆ plEdgeUnion V₁ ∪ T := by
        intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
        rw [he2_seg i] at hxi
        have hi_lt : i.val < m + 1 := by simpa [hm_len2] using i.isLt
        by_cases h0 : i.val = 0
        · rw [h0, he2_0] at hxi; exact Or.inr (hAB_sub_T hxi)
        · by_cases h1 : i.val = 1
          · rw [h1, he2_1] at hxi; exact Or.inr (hBC_sub_T hxi)
          · left
            have hEq : i.val = (i.val - 1) + 1 := by omega
            rw [hEq, he2_shift (i.val - 1) (by omega) (by omega)] at hxi
            refine Set.mem_iUnion.mpr ⟨⟨i.val - 1, by rw [hm_len1]; omega⟩, ?_⟩
            rwa [he1_seg]
      have hEdgeSub21 : plEdgeUnion V₁ ⊆ plEdgeUnion V₂ ∪ T := by
        intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
        rw [he1_seg i] at hxi
        have hi_lt : i.val < m := by simpa [hm_len1] using i.isLt
        by_cases h0 : i.val = 0
        · rw [h0, he1_0] at hxi; exact Or.inr (hAC_sub_T hxi)
        · left
          rw [← he2_shift i.val (by omega) hi_lt] at hxi
          refine Set.mem_iUnion.mpr ⟨⟨i.val + 1, by rw [hm_len2]; omega⟩, ?_⟩
          rwa [he2_seg]
      have hSimpFwd : SegmentSimple V₁ → SegmentSimple V₂ := by
        rintro ⟨_, hNe1, hAdj1, hDisj1⟩
        have hLen2 : 3 ≤ V₂.length := by rw [hm_len2]; omega
        refine ⟨hLen2, ?_, ?_, ?_⟩
        · intro i
          have hi_lt : i.val < m + 1 := by simpa [hm_len2] using i.isLt
          rw [hv2_get, hv2_get, hv2_mod]
          by_cases h0 : i.val = 0
          · rw [h0, Nat.mod_eq_of_lt (by omega : 1 < m + 1), hv2_0, hv2_1]; exact hAB
          · by_cases h1 : i.val = 1
            · rw [h1, Nat.mod_eq_of_lt (by omega : 2 < m + 1), hv2_1, hv2_2]; exact hBC
            · let r := i.val - 1
              have hr1 : 1 ≤ r := by omega
              have hrm : r < m := by omega
              have hi_eq : i.val = r + 1 := by omega
              have h1 := hNe1 ⟨r, by rw [hm_len1]; exact hrm⟩
              simp only [hv1_get, hm_len1] at h1
              rw [hi_eq, hv2_shift r hr1 hrm]
              by_cases hlt : r + 1 < m
              · rw [Nat.mod_eq_of_lt (by omega : r + 1 + 1 < m + 1),
                    hv2_shift (r + 1) (by omega) hlt, ← Nat.mod_eq_of_lt hlt]
                exact h1
              · have hm1 : r + 1 + 1 = m + 1 := by omega
                have hm2 : r + 1 = m := by omega
                rw [hm1, Nat.mod_self, hv2_0, ← hv1_0]
                simpa [hm2] using h1
        · intro i
          have hi_lt : i.val < m + 1 := by simpa [hm_len2] using i.isLt
          rw [he2_seg i, he2_seg2 i, hv2_get, hv2_mod]
          by_cases h0 : i.val = 0
          · rw [h0, Nat.mod_eq_of_lt (by omega : 1 < m + 1), he2_0, he2_1, hv2_1]; exact hAB_BC
          · by_cases h1 : i.val = 1
            · rw [h1, Nat.mod_eq_of_lt (by omega : 2 < m + 1), he2_1,
                  he2_shift 1 le_rfl (by omega), he1_1, hv2_2]
              exact fun x hx => hNext ⟨hx.2, hBC_sub_T hx.1⟩
            · by_cases hm_eq : i.val = m
              · have he2_m : e₂ m = e₁ (m - 1) := by
                  have := he2_shift (m - 1) (by omega) (by omega)
                  rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at this
                rw [hm_eq, Nat.mod_self, he2_m, he1_last, he2_0, hv2_0]
                exact fun x hx => hPrev ⟨hx.1, hAB_sub_T hx.2⟩
              · let r := i.val - 1
                have hr1 : 1 ≤ r := by omega
                have hrm1 : r + 1 < m := by omega
                have hi_eq : i.val = r + 1 := by omega
                have hA1 := hAdj1 ⟨r, by rw [hm_len1]; omega⟩
                rw [he1_seg, he1_seg2, hv1_get] at hA1
                simp only [hm_len1] at hA1
                rw [hi_eq, Nat.mod_eq_of_lt (by omega : r + 1 + 1 < m + 1),
                    he2_shift r hr1 (by omega), he2_shift (r + 1) (by omega) hrm1,
                    hv2_shift (r + 1) (by omega) hrm1, ← Nat.mod_eq_of_lt hrm1]
                exact hA1
        · have hSym : ∀ (i j : ℕ), i < m + 1 → j < m + 1 →
              i < j → (i + 1) % (m + 1) ≠ j → (j + 1) % (m + 1) ≠ i →
              Disjoint (e₂ i) (e₂ j) := by
            intro i j hi hj hij hij1 hji1
            have hij_gap : i + 2 ≤ j := by
              have : (i + 1) % (m + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
              omega
            by_cases h0 : i = 0
            · have hj_lt_m : j < m := by
                by_contra hge
                apply hji1
                have hjm : j = m := by omega
                rw [hjm, h0, Nat.mod_self]
              have hS2 : e₂ j = e₁ (j - 1) := by
                have := he2_shift (j - 1) (by omega) (by omega)
                rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at this
              rw [h0, he2_0, hS2]
              by_cases hj2 : j = 2
              · rw [hj2, show 2 - 1 = 1 from rfl, he1_1, Set.disjoint_left]
                intro x hxAB hxCD
                have hxC : x = C_R := hNext ⟨hxCD, hAB_sub_T hxAB⟩
                rw [hxC] at hxAB; exact hC_not_AB hxAB
              · exact Disjoint.mono_left hAB_sub_T (hMid (j - 1) (by omega) (by omega)).symm
            · by_cases h1 : i = 1
              · have hS2 : e₂ j = e₁ (j - 1) := by
                  have := he2_shift (j - 1) (by omega) (by omega)
                  rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at this
                rw [h1, he2_1, hS2]
                by_cases hjm : j = m
                · rw [hjm, he1_last, Set.disjoint_left]
                  intro x hxBC hxPA
                  have hxA : x = A_R := hPrev ⟨hxPA, hBC_sub_T hxBC⟩
                  rw [hxA] at hxBC; exact hA_not_BC hxBC
                · exact Disjoint.mono_left hBC_sub_T (hMid (j - 1) (by omega) (by omega)).symm
              · have hi2 : 2 ≤ i := by omega
                have hSi : e₂ i = e₁ (i - 1) := by
                  have := he2_shift (i - 1) (by omega) (by omega)
                  rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at this
                have hSj : e₂ j = e₁ (j - 1) := by
                  have := he2_shift (j - 1) (by omega) (by omega)
                  rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at this
                rw [hSi, hSj]
                let fi : Fin V₁.length := ⟨i - 1, by rw [hm_len1]; omega⟩
                let fj : Fin V₁.length := ⟨j - 1, by rw [hm_len1]; omega⟩
                have hD1 := hDisj1 fi fj (by simp [fi, fj]; omega)
                  (by
                    simp only [fi, fj, hm_len1]
                    rw [Nat.sub_add_cancel (by omega : 1 ≤ i), Nat.mod_eq_of_lt (by omega : i < m)]
                    omega)
                  (by
                    simp only [fi, fj, hm_len1]
                    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
                    by_cases hjm : j = m
                    · rw [hjm, Nat.mod_self]; omega
                    · rw [Nat.mod_eq_of_lt (by omega : j < m)]; omega)
                rwa [he1_seg fi, he1_seg fj] at hD1
          intro i j hij hij1 hji1
          rw [he2_seg i, he2_seg j]
          have hi : i.val < m + 1 := by simpa [hm_len2] using i.isLt
          have hj : j.val < m + 1 := by simpa [hm_len2] using j.isLt
          rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
          · exact hSym i.val j.val hi hj hlt
              (by simpa [hm_len2] using hij1) (by simpa [hm_len2] using hji1)
          · exact (hSym j.val i.val hj hi hgt
              (by simpa [hm_len2] using hji1) (by simpa [hm_len2] using hij1)).symm
      have hSimpBwd : SegmentSimple V₂ → SegmentSimple V₁ := by
        rintro ⟨_, hNe2, hAdj2, hDisj2⟩
        have hLen1 : 3 ≤ V₁.length := by rw [hm_len1]; omega
        refine ⟨hLen1, ?_, ?_, ?_⟩
        · intro i
          have hi_lt : i.val < m := by simpa [hm_len1] using i.isLt
          rw [hv1_get, hv1_get, hv1_mod]
          by_cases h0 : i.val = 0
          · rw [h0, Nat.mod_eq_of_lt (by omega : 1 < m), hv1_0, hv1_1]; exact hAC
          · have hr1 : 1 ≤ i.val := by omega
            have h2 := hNe2 ⟨i.val + 1, by rw [hm_len2]; omega⟩
            simp only [hv2_get, hm_len2] at h2
            rw [← hv2_shift i.val hr1 hi_lt]
            by_cases hlt : i.val + 1 < m
            · rw [Nat.mod_eq_of_lt hlt, ← hv2_shift (i.val + 1) (by omega) hlt,
                  ← Nat.mod_eq_of_lt (by omega : i.val + 1 + 1 < m + 1)]
              exact h2
            · have hm1 : i.val + 1 = m := by omega
              have hm2 : i.val + 1 + 1 = m + 1 := by omega
              rw [hm1, Nat.mod_self, hv1_0, ← hv2_0]
              rw [hm2, Nat.mod_self, hm1] at h2
              exact h2
        · intro i
          have hi_lt : i.val < m := by simpa [hm_len1] using i.isLt
          rw [he1_seg i, he1_seg2 i, hv1_get, hv1_mod]
          by_cases h0 : i.val = 0
          · rw [h0, Nat.mod_eq_of_lt (by omega : 1 < m), he1_0, he1_1, hv1_1]
            exact fun x hx => hNext ⟨hx.2, hAC_sub_T hx.1⟩
          · by_cases hlast : i.val = m - 1
            · rw [hlast, Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self,
                  he1_last, he1_0, hv1_0]
              exact fun x hx => hPrev ⟨hx.1, hAC_sub_T hx.2⟩
            · have hr1 : 1 ≤ i.val := by omega
              have hlt1 : i.val + 1 < m := by omega
              have hA2 := hAdj2 ⟨i.val + 1, by rw [hm_len2]; omega⟩
              rw [he2_seg, he2_seg2, hv2_get] at hA2
              simp only [hm_len2] at hA2
              rw [Nat.mod_eq_of_lt hlt1, ← he2_shift i.val hr1 hi_lt,
                  ← he2_shift (i.val + 1) (by omega) hlt1,
                  ← hv2_shift (i.val + 1) (by omega) hlt1,
                  ← Nat.mod_eq_of_lt (by omega : i.val + 1 + 1 < m + 1)]
              exact hA2
        · have hSym : ∀ (i j : ℕ), i < m → j < m →
              i < j → (i + 1) % m ≠ j → (j + 1) % m ≠ i →
              Disjoint (e₁ i) (e₁ j) := by
            intro i j hi hj hij hij1 hji1
            have hij_gap : i + 2 ≤ j := by
              have : (i + 1) % m = i + 1 := Nat.mod_eq_of_lt (by omega)
              omega
            by_cases h0 : i = 0
            · have hj_lt : j + 1 < m := by
                by_contra hge
                apply hji1
                have hjm : j = m - 1 := by omega
                rw [hjm, h0, Nat.sub_add_cancel (by omega), Nat.mod_self]
              rw [h0, he1_0]
              exact Disjoint.mono_left hAC_sub_T (hMid j (by omega) hj_lt).symm
            · rw [← he2_shift i (by omega) hi, ← he2_shift j (by omega) hj]
              let fi : Fin V₂.length := ⟨i + 1, by rw [hm_len2]; omega⟩
              let fj : Fin V₂.length := ⟨j + 1, by rw [hm_len2]; omega⟩
              have hD2 := hDisj2 fi fj (by simp [fi, fj]; omega)
                (by
                  simp only [fi, fj, hm_len2]
                  rw [Nat.mod_eq_of_lt (by omega : i + 1 + 1 < m + 1)]
                  omega)
                (by
                  simp only [fi, fj, hm_len2]
                  by_cases hjm : j = m - 1
                  · have : j + 1 + 1 = m + 1 := by omega
                    rw [this, Nat.mod_self]; omega
                  · rw [Nat.mod_eq_of_lt (by omega : j + 1 + 1 < m + 1)]; omega)
              rwa [he2_seg fi, he2_seg fj] at hD2
          intro i j hij hij1 hji1
          rw [he1_seg i, he1_seg j]
          have hi : i.val < m := by simpa [hm_len1] using i.isLt
          have hj : j.val < m := by simpa [hm_len1] using j.isLt
          rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
          · exact hSym i.val j.val hi hj hlt
              (by simpa [hm_len1] using hij1) (by simpa [hm_len1] using hji1)
          · exact (hSym j.val i.val hj hi hgt
              (by simpa [hm_len1] using hji1) (by simpa [hm_len1] using hij1)).symm
      have hIff1 := pl_curve_iff_segment_simple V₁ (by rw [hm_len1]; omega)
      have hIff2 := pl_curve_iff_segment_simple V₂ (by rw [hm_len2]; omega)
      have hT_avoid : Disjoint T (rbgTorus3 ∪ plPolyImage W_R) :=
        Set.disjoint_union_right.mpr ⟨hT_torus, hOther.symm⟩
      have hExpWitness : AvoidElementaryExpand (rbgTorus3 ∪ plPolyImage W_R) V₁ V₂ :=
        ⟨[], A_R, B_R, C_R, (D :: rest).map q64ToR3, rfl, rfl, hNC,
          by rw [hIff1.1]; exact hEdgeInterT, hT_avoid⟩
      constructor
      · intro hS1 hD1_tor hD1_W
        have hS2 : IsSimplePoly V₂ := hIff2.2.1.mpr (hSimpFwd (hIff1.2.1.mp hS1))
        have hD1_av : Disjoint (plPolyImage V₁) (rbgTorus3 ∪ plPolyImage W_R) :=
          Set.disjoint_union_right.mpr ⟨hD1_tor, hD1_W⟩
        have hD2_av : Disjoint (plPolyImage V₂) (rbgTorus3 ∪ plPolyImage W_R) := by
          rw [hIff2.1]
          exact Disjoint.mono_left hEdgeSub12
            (Set.disjoint_union_left.mpr ⟨by rwa [← hIff1.1], hT_avoid⟩)
        exact ⟨hS2, (Set.disjoint_union_right.mp hD2_av).1,
          (Set.disjoint_union_right.mp hD2_av).2,
          ⟨hS1, hS2, hD1_av, hD2_av, Or.inr (Or.inl hExpWitness)⟩⟩
      · intro hS2 hD2_tor hD2_W
        have hS1 : IsSimplePoly V₁ := hIff1.2.1.mpr (hSimpBwd (hIff2.2.1.mp hS2))
        have hD2_av : Disjoint (plPolyImage V₂) (rbgTorus3 ∪ plPolyImage W_R) :=
          Set.disjoint_union_right.mpr ⟨hD2_tor, hD2_W⟩
        have hD1_av : Disjoint (plPolyImage V₁) (rbgTorus3 ∪ plPolyImage W_R) := by
          rw [hIff1.1]
          exact Disjoint.mono_left hEdgeSub21
            (Set.disjoint_union_left.mpr ⟨by rwa [← hIff2.1], hT_avoid⟩)
        exact ⟨hS1, (Set.disjoint_union_right.mp hD1_av).1,
          (Set.disjoint_union_right.mp hD1_av).2,
          ⟨hS2, hS1, hD2_av, hD1_av, Or.inr (Or.inr hExpWitness)⟩⟩
    
    have hStepSound : ∀ (st st' : List (ℤ × ℤ × ℤ) × List (ℤ × ℤ × ℤ))
        (m : ℕ × ℕ × (ℤ × ℤ × ℤ)),
        stepLinkZ st m = some st' →
        let VB := st.1.map q64ToR3
        let VG := st.2.map q64ToR3
        let VB' := st'.1.map q64ToR3
        let VG' := st'.2.map q64ToR3
        IsSimplePoly VB → IsSimplePoly VG →
        Disjoint (plPolyImage VB) rbgTorus3 →
        Disjoint (plPolyImage VG) rbgTorus3 →
        Disjoint (plPolyImage VB) (plPolyImage VG) →
        IsSimplePoly VB' ∧ IsSimplePoly VG' ∧
        Disjoint (plPolyImage VB') rbgTorus3 ∧
        Disjoint (plPolyImage VG') rbgTorus3 ∧
        Disjoint (plPolyImage VB') (plPolyImage VG') ∧
        Relation.ReflTransGen PolyLinkStep (VB, VG) (VB', VG') := by
      rintro ⟨UB, UG⟩ ⟨UB', UG'⟩ ⟨tag, k, pt⟩ hStep VB VG VB' VG' hSB hSG hDB hDG hDBG
      dsimp only [stepLinkZ] at hStep
      by_cases ht0 : (tag == 0) = true
      · simp only [ht0, ↓reduceIte] at hStep
        split_ifs at hStep with hk
        injection hStep with hEq; cases hEq
        have hkR : k ≤ VB.length := by simpa [VB] using hk
        have hMapRot : (UB.drop k ++ UB.take k).map q64ToR3 = VB.drop k ++ VB.take k := by
          simp [VB, List.map_append, List.map_drop, List.map_take]
        have hCyc := (pl_cyclic_and_reverse_delta_equiv VB hSB).2 k hkR
        have hSB' : IsSimplePoly VB' := by dsimp [VB']; rw [hMapRot]; exact hCyc.2.2.1
        have hImgEq : plPolyImage VB' = plPolyImage VB := by
          dsimp [VB']; rw [hMapRot]; exact hCyc.2.2.2.1
        have hAv : Disjoint (plPolyImage VB) (rbgTorus3 ∪ plPolyImage VG) :=
          Set.disjoint_union_right.mpr ⟨hDB, hDBG⟩
        refine ⟨hSB', hSG, hImgEq ▸ hDB, hDG, hImgEq ▸ hDBG,
          Relation.ReflTransGen.single (Or.inl ⟨rfl, hSB, hSB', hAv, hImgEq ▸ hAv,
            Or.inl ⟨k, hkR, hMapRot⟩⟩)⟩
      · simp only [Bool.not_eq_true] at ht0
        simp only [ht0, Bool.false_eq_true, ↓reduceIte] at hStep
        by_cases ht1 : (tag == 1) = true
        · simp only [ht1, ↓reduceIte] at hStep
          split_ifs at hStep with hk
          injection hStep with hEq; cases hEq
          have hkR : k ≤ VG.length := by simpa [VG] using hk
          have hMapRot : (UG.drop k ++ UG.take k).map q64ToR3 = VG.drop k ++ VG.take k := by
            simp [VG, List.map_append, List.map_drop, List.map_take]
          have hCyc := (pl_cyclic_and_reverse_delta_equiv VG hSG).2 k hkR
          have hSG' : IsSimplePoly VG' := by dsimp [VG']; rw [hMapRot]; exact hCyc.2.2.1
          have hImgEq : plPolyImage VG' = plPolyImage VG := by
            dsimp [VG']; rw [hMapRot]; exact hCyc.2.2.2.1
          have hAv : Disjoint (plPolyImage VG) (rbgTorus3 ∪ plPolyImage VB) :=
            Set.disjoint_union_right.mpr ⟨hDG, hDBG.symm⟩
          refine ⟨hSB, hSG', hDB, hImgEq ▸ hDG, hImgEq ▸ hDBG,
            Relation.ReflTransGen.single (Or.inr ⟨rfl, hSG, hSG', hAv, hImgEq ▸ hAv,
              Or.inl ⟨k, hkR, hMapRot⟩⟩)⟩
        · simp only [Bool.not_eq_true] at ht1
          simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hStep
          by_cases ht2 : (tag == 2) = true
          · simp only [ht2, ↓reduceIte] at hStep
            rcases UB with _ | ⟨A, _ | ⟨C, _ | ⟨D, rest⟩⟩⟩ <;> try simp at hStep
            rcases hStep with ⟨hChk, rfl, rfl⟩
            obtain ⟨hSB', hDB', hDBG', hSingle⟩ :=
              (hHeadSound A pt C D rest UG hChk hSG hDG).1 hSB hDB hDBG
            exact ⟨hSB', hSG, hDB', hDG, hDBG',
              Relation.ReflTransGen.single (Or.inl ⟨rfl, hSingle⟩)⟩
          · simp only [Bool.not_eq_true] at ht2
            simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hStep
            by_cases ht3 : (tag == 3) = true
            · simp only [ht3, ↓reduceIte] at hStep
              rcases UB with _ | ⟨A, _ | ⟨B, _ | ⟨C, _ | ⟨D, rest⟩⟩⟩⟩ <;> try simp at hStep
              rcases hStep with ⟨hChk, rfl, rfl⟩
              obtain ⟨hSB', hDB', hDBG', hSingle⟩ :=
                (hHeadSound A B C D rest UG hChk hSG hDG).2 hSB hDB hDBG
              exact ⟨hSB', hSG, hDB', hDG, hDBG',
                Relation.ReflTransGen.single (Or.inl ⟨rfl, hSingle⟩)⟩
            · simp only [Bool.not_eq_true] at ht3
              simp only [ht3, Bool.false_eq_true, ↓reduceIte] at hStep
              by_cases ht4 : (tag == 4) = true
              · simp only [ht4, ↓reduceIte] at hStep
                rcases UG with _ | ⟨A, _ | ⟨C, _ | ⟨D, rest⟩⟩⟩ <;> try simp at hStep
                rcases hStep with ⟨hChk, rfl, rfl⟩
                obtain ⟨hSG', hDG', hDGB', hSingle⟩ :=
                  (hHeadSound A pt C D rest UB hChk hSB hDB).1 hSG hDG hDBG.symm
                exact ⟨hSB, hSG', hDB, hDG', hDGB'.symm,
                  Relation.ReflTransGen.single (Or.inr ⟨rfl, hSingle⟩)⟩
              · simp only [Bool.not_eq_true] at ht4
                simp only [ht4, Bool.false_eq_true, ↓reduceIte] at hStep
                rcases UG with _ | ⟨A, _ | ⟨B, _ | ⟨C, _ | ⟨D, rest⟩⟩⟩⟩ <;> try simp at hStep
                rcases hStep with ⟨hChk, rfl, rfl⟩
                obtain ⟨hSG', hDG', hDGB', hSingle⟩ :=
                  (hHeadSound A B C D rest UB hChk hSB hDB).2 hSG hDG hDBG.symm
                exact ⟨hSB, hSG', hDB, hDG', hDGB'.symm,
                  Relation.ReflTransGen.single (Or.inr ⟨rfl, hSingle⟩)⟩
    have hReplayNone : ∀ ms, replayZ none ms = none := by
      intro ms; induction ms with
      | nil => rfl
      | cons _ tl ih => exact ih
    have hReplaySound : ∀ (ms : List (ℕ × ℕ × (ℤ × ℤ × ℤ)))
        (st st_end : List (ℤ × ℤ × ℤ) × List (ℤ × ℤ × ℤ)),
        replayZ (some st) ms = some st_end →
        IsSimplePoly (st.1.map q64ToR3) →
        IsSimplePoly (st.2.map q64ToR3) →
        Disjoint (plPolyImage (st.1.map q64ToR3)) rbgTorus3 →
        Disjoint (plPolyImage (st.2.map q64ToR3)) rbgTorus3 →
        Disjoint (plPolyImage (st.1.map q64ToR3)) (plPolyImage (st.2.map q64ToR3)) →
        Relation.ReflTransGen PolyLinkStep
          (st.1.map q64ToR3, st.2.map q64ToR3)
          (st_end.1.map q64ToR3, st_end.2.map q64ToR3) := by
      intro ms
      induction ms with
      | nil =>
        intro st st_end hEq _ _ _ _ _
        injection hEq with h; subst h; exact Relation.ReflTransGen.refl
      | cons m tl ih =>
        intro st st_end hRep hSB hSG hDB hDG hDBG
        change replayZ (stepLinkZ st m) tl = some st_end at hRep
        cases hOpt : stepLinkZ st m with
        | none =>
          rw [hOpt, hReplayNone] at hRep; simp at hRep
        | some st' =>
          rw [hOpt] at hRep
          obtain ⟨hSB', hSG', hDB', hDG', hDBG', h1⟩ :=
            hStepSound st st' m hOpt hSB hSG hDB hDG hDBG
          exact Relation.ReflTransGen.trans h1 (ih st' st_end hRep hSB' hSG' hDB' hDG' hDBG')
    let rotB := fun (k : ℕ) => ((0 : ℕ), k, ((0 : ℤ), (0 : ℤ), (0 : ℤ)))
    let rotG := fun (k : ℕ) => ((1 : ℕ), k, ((0 : ℤ), (0 : ℤ), (0 : ℤ)))
    let headExpB := fun (pt : ℤ × ℤ × ℤ) => ((2 : ℕ), (0 : ℕ), pt)
    let headConB : ℕ × ℕ × (ℤ × ℤ × ℤ) := ((3 : ℕ), (0 : ℕ), (0, 0, 0))
    let headExpG := fun (pt : ℤ × ℤ × ℤ) => ((4 : ℕ), (0 : ℕ), pt)
    let headConG : ℕ × ℕ × (ℤ × ℤ × ℤ) := ((5 : ℕ), (0 : ℕ), (0, 0, 0))
    let m1 : List (ℕ × ℕ × (ℤ × ℤ × ℤ)) := [
      rotB 16, headConB, rotB 17, headConB, headConB, headConB, rotB 25, headConB, headConB,
      rotB 40, headConB, headConB, rotB 38, headConB, headConB, rotB 36, headConB, headConB,
      rotB 34, headConB, headConB, rotB 32, headConB, headConB, rotB 30, headConB, headConB,
      rotB 28, headConB, headConB, headConB, rotB 7, headConB, rotB 19,
      headExpB (-47, -22, 16), rotB 25, headConB, rotB 2, headExpB (-35, -39, 16), rotB 25,
      headConB, rotB 2, headExpB (-17, -49, 16), rotB 25, headConB, rotB 2,
      headExpB (3, -52, 16), rotB 25, headConB, rotB 2, headExpB (23, -47, 16), rotB 25,
      headConB, rotB 2, headExpB (39, -34, 16), rotB 25, headConB, rotB 2,
      headExpB (49, -16, 16), rotB 25, headConB, headExpG (37, -4, 64), rotG 50, headConG,
      rotG 2, headExpG (90, -6, 64), rotG 50, headConG, rotG 2, headExpG (98, -3, 64), rotG 50,
      headConG, rotG 2, headExpG (99, 77, 64), rotG 50, headConG, rotG 2]
    let m2 : List (ℕ × ℕ × (ℤ × ℤ × ℤ)) := [
      headExpG (91, 80, 64), rotG 50, headConG, rotG 2, headExpG (-38, 82, 64), rotG 50,
      headConG, rotG 2, headExpG (-45, 65, 48), rotG 50, headConG, rotG 1,
      headExpG (-46, 65, 64), rotG 50, headConG, rotG 4, headExpG (18, 40, 64), rotG 50,
      headConG, rotG 3, headExpG (86, -50, 64), rotG 50, headConG, rotG 2,
      headExpG (40, -74, 48), rotG 50, headConG, rotG 1, headExpG (39, -74, 64), rotG 50,
      headConG, rotG 4, headExpG (31, -37, 64), rotG 50, headConG, rotG 2,
      headExpG (40, -44, 64), rotG 50, headConG, rotG 2, headExpG (48, -51, 64), rotG 50,
      headConG, rotG 2, headExpG (55, -55, 64), rotG 50, headConG, rotG 2,
      headExpG (73, -52, 64), rotG 50, headConG, rotG 2, headExpG (75, -35, 48), rotG 50,
      headConG, rotG 1, headExpG (74, -35, 64), rotG 50, headConG, rotG 12,
      headExpG (73, -40, 48), rotG 50, headConG, rotG 1, headExpG (72, -40, 64), rotG 50]
    let m3 : List (ℕ × ℕ × (ℤ × ℤ × ℤ)) := [
      headConG, rotG 2, headExpG (58, -51, 64), rotG 50, headConG, rotG 2,
      headExpG (50, -47, 64), rotG 50, headConG, rotG 2, headExpG (42, -41, 64), rotG 50,
      headConG, rotG 2, headExpG (33, -34, 64), rotG 50, headConG, rotG 2,
      headExpG (7, -31, 64), rotG 50, headConG, rotG 4, headExpG (92, -56, 64), rotG 50,
      headConG, rotG 3, headExpG (15, 47, 64), rotG 50, headConG, rotG 4,
      headExpG (-35, 72, 48), rotG 50, headConG, rotG 1, headExpG (-36, 72, 64), rotG 50,
      headConG, rotG 2, headExpG (88, 76, 64), rotG 50, headConG, rotG 2, headExpG (96, 3, 64),
      rotG 50, headConG, rotG 2, headExpG (82, -2, 48), rotG 50, headConG, rotG 1,
      headExpG (81, -2, 64), rotG 50, headConG, rotG 14, headExpG (100, -6, 32), rotG 50,
      headConG, rotG 31, headExpG (107, 16, 32), rotG 50, headConG, rotG 32]
    let m4 : List (ℕ × ℕ × (ℤ × ℤ × ℤ)) := [
      headExpG (75, -35, -19), rotG 50, headConG, rotG 1, headExpG (74, -35, -22), rotG 50,
      headConG, rotG 10, headExpG (73, -40, -18), rotG 50, headConG, rotG 1,
      headExpG (72, -40, -20), rotG 50, headConG, rotG 43, headExpG (35, -18, -22), rotG 50,
      headConG, rotG 8, headExpG (34, -21, -20), rotG 50, headConG, rotB 14, headConB,
      rotB 23, headConB, rotG 46, headConG, rotG 48, headConG, rotB 3,
      headExpB (-41, -12, -16), headExpB (15, -17, -26), rotB 24, headConB,
      headExpG (20, -11, -22), rotG 48, headConG, rotB 23, headExpB (24, -12, 32), rotB 24,
      headConB, rotB 2, headExpB (23, -15, -26), rotB 24, headConB, headExpB (24, -14, -16),
      headExpB (24, -9, -16), rotB 25, headConB, headExpB (17, -8, -16), rotB 25, headConB,
      headConB, rotG 2, headExpG (17, -13, -20), rotG 48, headConG, rotG 2,
      headExpG (15, -15, -20), rotG 48, headConG, rotG 2, headExpG (20, -18, -20), rotG 48,
      headConG, rotG 47, headConG, rotB 22, headExpB (-75, 10, 64), rotB 24, headConB, rotB 2]
    let m5 : List (ℕ × ℕ × (ℤ × ℤ × ℤ)) := [
      headExpB (-75, 10, -16), rotB 24, headConB, rotB 2, headExpB (-41, 10, -16), rotB 24,
      headConB, rotB 5, headExpB (-75, -12, -26), rotB 22, headExpB (24, -2, -15), rotB 25,
      headConB, rotB 1, headExpB (24, 6, -16), rotB 25, headConB, rotG 45,
      headExpG (35, 5, -22), rotG 47, headConG, rotG 2, headExpG (20, 4, -22), rotG 47,
      headConG, rotB 2, headExpB (25, -7, -16), rotB 25, headConB, rotB 1,
      headExpB (24, 1, -16), rotB 25, headConB, rotB 2, headExpB (23, 0, -26), rotB 25,
      headConB, rotG 2, headExpG (17, 1, -20), rotG 47, headConG, rotG 2,
      headExpG (20, -3, -20), rotG 47, headConG, rotG 2, headExpG (34, -4, -20), rotG 47,
      headConG, rotB 2, headExpB (15, -5, -26), rotB 25, headConB, rotB 1,
      headExpB (-78, -5, -26), rotB 25, headConB, rotG 46, headExpG (-77, 0, -20), rotG 47,
      headConG, headExpG (-74, 4, -22), rotG 47, headConG, rotG 3, headExpG (-74, -3, -20),
      rotG 47, headConG, rotB 23, headExpB (-73, 6, -16), rotB 25, headConB, rotB 2]
    let m6 : List (ℕ × ℕ × (ℤ × ℤ × ℤ)) := [
      headExpB (-73, 1, -16), rotB 25, headConB, rotB 2, headExpB (-73, 0, -26), rotB 25,
      headConB, rotB 22, headConB, rotG 1, headConG, rotG 42, headConG, rotB 5,
      headExpB (-75, -12, -16), rotB 24, headConB, rotB 19, headConB, rotB 1,
      headExpB (-73, 6, 64), rotB 23, headConB, rotB 2, headExpB (-75, 2, 64), rotB 23,
      headConB, rotB 22, headConB, rotG 1, headExpG (-72, 5, -22), rotG 45, headConG, rotG 2,
      headExpG (-79, 1, -20), rotG 45, headConG, rotG 2, headExpG (-72, -3, -20), rotG 45,
      headConG, rotB 2, headExpB (-75, 1, -26), rotB 22, headConB, rotB 2,
      headExpB (-75, -5, -26), rotB 22, headConB, rotB 1, headExpB (-75, -6, 64), rotG 43,
      headExpG (63, -44, -22), rotG 1, headExpG (38, -66, -22), rotG 1, headExpG (0, -76, -22),
      rotG 1, headExpG (-38, -66, -22), rotG 1, headExpG (-66, -38, -22), rotG 4,
      headExpG (64, -45, -20), headExpG (39, -68, -20), headExpG (0, -78, -20),
      headExpG (-39, -68, -20), headExpG (-68, -39, -20), rotG 53, headExpG (-73, 5, -30)]
    let m7 : List (ℕ × ℕ × (ℤ × ℤ × ℤ)) := [
      rotG 55, headConG, rotG 1, headExpG (-78, 5, -30), rotG 3, headExpG (-69, -3, -20),
      rotG 56, headConG, rotG 54, headExpG (-73, -8, -30), rotG 56, headConG, rotG 2,
      headExpG (-78, -8, -30), rotG 56, headConG, rotG 3, headExpG (-78, -11, -20),
      headExpG (-73, -7, -20), rotG 55, headExpG (-76, -11, -22), rotG 58, headConG, rotG 2,
      headExpG (-77, -6, -22), rotG 58, headConG, rotG 2, headExpG (-77, 0, -22), rotG 58,
      headConG, rotG 57, headConG, rotB 21, headExpB (-74, 5, 64), rotB 23, headConB, rotB 2,
      headExpB (-74, 2, -26), rotB 23, headConB, rotB 1, headExpB (-75, 4, -26), rotB 23,
      headConB, rotB 22, headConB, rotG 1, headExpG (-77, 2, -22), rotG 57, headConG, rotG 1,
      headExpG (-73, 2, -22), rotB 2, headExpB (-74, -2, -26), rotB 22, headConB, rotB 1,
      headExpB (-75, 1, -26), rotB 22, headConB, rotB 2, headExpB (-74, -3, 64), rotB 22,
      headConB, rotB 1, headExpB (-75, -1, 64), rotB 22, headConB, rotB 1,
      headExpB (-74, -4, 64), rotB 1, headExpB (-75, -4, 64), rotB 23, headConB, rotG 2,
      headExpG (-73, -2, -20), rotG 58, headConG, rotG 2, headExpG (-78, -2, -20), rotG 58,
      headConG, rotB 2, rotG 28]
    have hCert506 : replayZ (some (b8AfterSlideQ64, frame8GreenQ64))
        (m1 ++ m2 ++ m3 ++ m4 ++ m5 ++ m6 ++ m7) =
        some (frame10BlueQ64, frame10GreenQ64) := by
      set_option maxRecDepth 200000 in decide
    exact hReplaySound _ (b8AfterSlideQ64, frame8GreenQ64) (frame10BlueQ64, frame10GreenQ64)
      hCert506 hSimp_after hEndStart.2.2.1
      (Disjoint.mono_left Set.subset_union_left hEndStart.2.2.2.2.1)
      (Disjoint.mono_left Set.subset_union_left hEndStart.2.2.2.2.2.1)
      (Disjoint.mono Set.subset_union_left Set.subset_union_left hEndStart.2.2.2.2.2.2)

  
  
  
  clear hGetCongr hScale64 hTorusSound hCrossSound hAdjTriSound hAdjSegSound
    hTriTriSound hSegTriSound hSegSegSound hStrictSound hHullTriple hHullPair hMk2 hMk1 hMk0
    replayZ stepLinkZ checkHeadTriZ cycleEdges chainEdges checkCrossEnvZ
    checkEndpointPolyZ fullSeg65536 truncSeg65536 cornerTri65536 avoidsTorusZ
    checkAdjTriZ checkAdjSegZ checkTriTriZ checkSegTriZ checkSegSegZ
    farkasTriCands farkasSegCands triTriExtraCands segTriExtraCands segSegExtraCands
    farkasByZ strictSepByZ withNegs axes6 hullZ scaleR3 crossZ dotZ negZ subZ
  refine ⟨hSimp_after, hValid_after, hSimp_b10, hValid_b10, hSimp_g10, hValid_g10, ?_⟩
  intro hAvoidIso B_after G₈ B₁₀ G₁₀ hB_after hG8 ⟨hB10, hG10⟩
  rcases corner_round_avoidance_and_radius_tools with ⟨hRangeSub, hShrinkRad, hPickRad, _⟩
  have hClosedTorus : IsClosed rbgTorus3 := by
    have hc0 : Continuous (fun x : R3 => x 0) := (inscribedProjR3 0).continuous
    have hc1 : Continuous (fun x : R3 => x 1) := (inscribedProjR3 1).continuous
    have hc2 : Continuous (fun x : R3 => x 2) := (inscribedProjR3 2).continuous
    have hxy : Continuous (fun x : R3 => (x 0) ^ 2 + (x 1) ^ 2) := (hc0.pow 2).add (hc1.pow 2)
    exact (isClosed_le continuous_const hxy).inter
      ((isClosed_le hxy continuous_const).inter (isClosed_le hc2.abs continuous_const))
  have hClosedKnot : ∀ K : Knot, IsClosed (Set.range K.curve) := by
    intro K
    have hPer : Function.Periodic K.curve (2 * Real.pi) := K.periodic
    rw [← hPer.image_Icc Real.two_pi_pos 0]
    exact (isCompact_Icc.image K.smooth.continuous).isClosed
  have hClosedPoly : ∀ V : List R3, 3 ≤ V.length → IsClosed (plPolyImage V) := by
    intro V hLen
    rw [(pl_curve_iff_segment_simple V hLen).1]
    refine isClosed_iUnion_of_finite (fun i => ?_)
    rw [← convexHull_pair]
    exact Set.Finite.isClosed_convexHull ℝ (Set.toFinite _)
  have hClosedEnv : ∀ (V : List R3) (δ : ℝ), 3 ≤ V.length → IsClosed (roundEnv V δ) := by
    intro V δ hLen
    exact (hClosedPoly V hLen).union
      (isClosed_iUnion_of_finite (fun _ => Set.Finite.isClosed_convexHull ℝ (Set.toFinite _)))
  have hMkKnot : ∀ (V : List R3) (δ : ℝ),
      IsSimplePoly V → ValidRoundingRadius V δ →
      ∃ K : Knot, K.curve = smoothCornerRound V δ := by
    intro V δ hSimp hVal
    have hFam : IsSmoothKnotFamily (fun _ θ => smoothCornerRound V δ θ) :=
      parametric_corner_round_knot_family V.length (fun _ => V) (fun _ => δ)
        (fun _ => rfl) (fun _ => contDiff_const) contDiff_const
        (fun _ => ⟨hVal.2.1, hVal.2.2.1⟩) (fun _ _ => hSimp) (fun _ _ => hVal)
    rcases hFam with ⟨hUnc, hPer, hInj, hImm⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    refine ⟨{
      curve := smoothCornerRound V δ
      smooth := hSliceSmooth (smoothCornerRound V δ) hUnc
      periodic := hPer 0 h0
      injOn := hInj 0 h0
      immersion := hImm 0 h0
    }, rfl⟩
  have hEnvMono : ∀ (V : List R3) (δ₁ δ₂ : ℝ),
      ValidRoundingRadius V δ₁ → 0 < δ₂ → δ₂ ≤ δ₁ →
      ValidRoundingRadius V δ₂ ∧ roundEnv V δ₂ ⊆ roundEnv V δ₁ := by
    intro V δ₁ δ₂ hV1 hPos hLe
    obtain ⟨hV2, hSubK⟩ := hShrinkRad V δ₁ δ₂ hV1 hPos hLe
    refine ⟨hV2, ?_⟩
    intro x hx
    rcases hx with hxP | hxC
    · exact Or.inl hxP
    · rcases Set.mem_iUnion.mp hxC with ⟨k, hxk⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, hSubK k hxk⟩)
  have hRotAvoidChain : ∀ (avoid : Set R3) (V : List R3) (k : ℕ),
      IsSimplePoly V → Disjoint (plPolyImage V) avoid → k ≤ V.length →
      Relation.ReflTransGen (AvoidPLStep avoid) V (V.drop k ++ V.take k) := by
    intro avoid V k hSimp hDisj hk
    induction k with
    | zero => simp; exact Relation.ReflTransGen.refl
    | succ j ih =>
      have hj_lt : j < V.length := Nat.lt_of_succ_le hk
      have hPrev := ih (Nat.le_of_lt hj_lt)
      have hCycJ := (pl_cyclic_and_reverse_delta_equiv V hSimp).2 j (Nat.le_of_lt hj_lt)
      have hCycJ1 := (pl_cyclic_and_reverse_delta_equiv V hSimp).2 (j + 1) hk
      have hTake : V.take (j + 1) = V.take j ++ [V[j]'hj_lt] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj_lt]; rfl
      have hShift : CyclicShiftStep (V.drop j ++ V.take j) (V.drop (j + 1) ++ V.take (j + 1)) := by
        refine ⟨V[j]'hj_lt, V.drop (j + 1) ++ V.take j, ?_, ?_⟩
        · rw [List.drop_eq_getElem_cons hj_lt, List.cons_append]
        · rw [hTake, List.append_assoc]
      exact Relation.ReflTransGen.tail hPrev
        ⟨hCycJ.2.2.1, hCycJ1.2.2.1, hCycJ.2.2.2.1 ▸ hDisj, hCycJ1.2.2.2.1 ▸ hDisj,
          Or.inl hShift⟩
  have hLiftIso : ∀ (V₁ V₂ : List R3) (δ₁ δ₂ : ℝ) (K₁ K₂ K_other : Knot),
      let avoid := rbgTorus3 ∪ Set.range K_other.curve
      IsSimplePoly V₁ → IsSimplePoly V₂ →
      ValidRoundingRadius V₁ δ₁ → ValidRoundingRadius V₂ δ₂ →
      Relation.ReflTransGen (AvoidPLStep avoid) V₁ V₂ →
      Disjoint (roundEnv V₁ δ₁) avoid →
      Disjoint (roundEnv V₂ δ₂) avoid →
      K₁.curve = smoothCornerRound V₁ δ₁ →
      K₂.curve = smoothCornerRound V₂ δ₂ →
      ∃ Ψ : AmbientIsotopy,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3, Ψ.H t x = x) ∧
        Ψ.H 1 '' Set.range K₁.curve = Set.range K₂.curve ∧
        Ψ.H 1 '' Set.range K_other.curve = Set.range K_other.curve := by
    intro V₁ V₂ δ₁ δ₂ K₁ K₂ K_other avoid hS1 hS2 hV1 hV2 hCh hD1 hD2 hK1 hK2
    let P₁ : PLKnot := ⟨V₁, hS1.1⟩
    let P₂ : PLKnot := ⟨V₂, hS2.1⟩
    have hP1 : P₁.IsSimple := fun s t hs ht hEq => hS1.2 s hs t ht hEq
    have hP2 : P₂.IsSimple := fun s t hs ht hEq => hS2.2 s hs t ht hEq
    have hClosedAv : IsClosed avoid := hClosedTorus.union (hClosedKnot K_other)
    obtain ⟨Ψ, hFix, hImg1⟩ := hAvoidIso avoid hClosedAv P₁ P₂ hP1 hP2
      (Disjoint.mono_left Set.subset_union_left hD1) hCh δ₁ δ₂ hV1 hV2
      (fun k => Disjoint.mono_left
        (Set.subset_union_of_subset_right (Set.subset_iUnion _ k) _) hD1)
      (fun k => Disjoint.mono_left
        (Set.subset_union_of_subset_right (Set.subset_iUnion _ k) _) hD2)
      K₁ K₂ hK1 hK2
    have h1Mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine ⟨Ψ, fun t ht x hx => hFix t ht x (Or.inl hx), hImg1, ?_⟩
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [hFix 1 h1Mem x (Or.inr hx)]
    · intro hy
      exact ⟨y, hy, hFix 1 h1Mem y (Or.inr hy)⟩

  
  let DynPair := fun (V₁ V₂ : List R3) (ε₁ ε₂ : ℝ) (K₁ K₂ : Knot) =>
    IsSimplePoly V₁ ∧ ValidRoundingRadius V₁ ε₁ ∧ K₁.curve = smoothCornerRound V₁ ε₁ ∧
    IsSimplePoly V₂ ∧ ValidRoundingRadius V₂ ε₂ ∧ K₂.curve = smoothCornerRound V₂ ε₂ ∧
    Disjoint (roundEnv V₁ ε₁) rbgTorus3 ∧
    Disjoint (roundEnv V₂ ε₂) rbgTorus3 ∧
    Disjoint (roundEnv V₁ ε₁) (roundEnv V₂ ε₂)
  have hCurveSub : ∀ (V : List R3) (δ : ℝ) (K : Knot),
      ValidRoundingRadius V δ → K.curve = smoothCornerRound V δ →
      Set.range K.curve ⊆ roundEnv V δ := by
    intro V δ K hVal hK
    rw [hK]
    exact hRangeSub V δ hVal.1 hVal.2.1 hVal.2.2.1
  have hStepFirst : ∀ (V₁ V₂ V₁' : List R3) (ε₁ ε₂ : ℝ) (K₁ K₂ : Knot),
      DynPair V₁ V₂ ε₁ ε₂ K₁ K₂ →
      SinglePolyStep (rbgTorus3 ∪ plPolyImage V₂) V₁ V₁' →
      ∃ (ε₁' ε₂' : ℝ) (K₁' K₂' : Knot) (Ψ_sh Ψ_mv : AmbientIsotopy),
        DynPair V₁' V₂ ε₁' ε₂' K₁' K₂' ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3, Ψ_sh.H t x = x) ∧
        Ψ_sh.H 1 '' Set.range K₁.curve = Set.range K₁.curve ∧
        Ψ_sh.H 1 '' Set.range K₂.curve = Set.range K₂'.curve ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3, Ψ_mv.H t x = x) ∧
        Ψ_mv.H 1 '' Set.range K₁.curve = Set.range K₁'.curve ∧
        Ψ_mv.H 1 '' Set.range K₂'.curve = Set.range K₂'.curve := by
    intro V₁ V₂ V₁' ε₁ ε₂ K₁ K₂
      ⟨hS1, hV1, hK1, hS2, hV2, hK2, hDT1, hDT2, hD12⟩
      ⟨_, hS1', hAv1, hAv1', hMoveCases⟩
    have hSwept : ∃ T_move : Set R3,
        IsClosed T_move ∧
        plPolyImage V₁' ⊆ T_move ∧
        Disjoint T_move (rbgTorus3 ∪ plPolyImage V₂) ∧
        (∀ obs : Set R3, Disjoint T_move obs →
          Relation.ReflTransGen (AvoidPLStep obs) V₁ V₁') := by
      rcases hMoveCases with ⟨k, hk, rfl⟩ | hExp | hCon
      · refine ⟨plPolyImage V₁, hClosedPoly V₁ hS1.1, ?_, hAv1, ?_⟩
        · rw [((pl_cyclic_and_reverse_delta_equiv V₁ hS1).2 k hk).2.2.2.1]
        · intro obs hDObs
          exact hRotAvoidChain obs V₁ k hS1 hDObs hk
      · rcases hExp with ⟨L₁, A, B, C, L₂, hE1, hE2, hNC, hInt, hDTri⟩
        refine ⟨(plPolyImage V₁ ∪ plPolyImage V₁') ∪ convexHull ℝ ({A, B, C} : Set R3),
          ((hClosedPoly V₁ hS1.1).union (hClosedPoly V₁' hS1'.1)).union
            (Set.Finite.isClosed_convexHull ℝ (Set.toFinite _)),
          Set.subset_union_of_subset_left Set.subset_union_right _,
          Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨hAv1, hAv1'⟩, hDTri⟩, ?_⟩
        intro obs hDObs
        obtain ⟨⟨hD1_o, hD1'_o⟩, hDT_o⟩ :=
          (Set.disjoint_union_left.mp hDObs).imp_left Set.disjoint_union_left.mp
        exact Relation.ReflTransGen.single
          ⟨hS1, hS1', hD1_o, hD1'_o,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨L₁, A, B, C, L₂, hE1, hE2, hNC, hInt, hDT_o⟩))))⟩
      · rcases hCon with ⟨L₁, A, B, C, L₂, hE1, hE2, hNC, hInt, hDTri⟩
        refine ⟨(plPolyImage V₁ ∪ plPolyImage V₁') ∪ convexHull ℝ ({A, B, C} : Set R3),
          ((hClosedPoly V₁ hS1.1).union (hClosedPoly V₁' hS1'.1)).union
            (Set.Finite.isClosed_convexHull ℝ (Set.toFinite _)),
          Set.subset_union_of_subset_left Set.subset_union_right _,
          Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨hAv1, hAv1'⟩, hDTri⟩, ?_⟩
        intro obs hDObs
        obtain ⟨⟨hD1_o, hD1'_o⟩, hDT_o⟩ :=
          (Set.disjoint_union_left.mp hDObs).imp_left Set.disjoint_union_left.mp
        exact Relation.ReflTransGen.single
          ⟨hS1, hS1', hD1_o, hD1'_o,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨L₁, A, B, C, L₂, hE1, hE2, hNC, hInt, hDT_o⟩))))⟩
    obtain ⟨T_move, hClosedT, hSubV1', hDisjT, hMkChain⟩ := hSwept
    obtain ⟨hDT_tor, hDT_V2⟩ := Set.disjoint_union_right.mp hDisjT
    
    have hV2_disj : Disjoint (plPolyImage V₂) (rbgTorus3 ∪ T_move) :=
      Set.disjoint_union_right.mpr ⟨Disjoint.mono_left Set.subset_union_left hDT2, hDT_V2.symm⟩
    obtain ⟨ε₂_safe, hVal2Safe, hCorner2Safe⟩ :=
      hPickRad (rbgTorus3 ∪ T_move) (hClosedTorus.union hClosedT) V₂ hS2 hV2_disj
    have hEnv2Safe : Disjoint (roundEnv V₂ ε₂_safe) (rbgTorus3 ∪ T_move) :=
      Set.disjoint_union_left.mpr ⟨hV2_disj, Set.disjoint_iUnion_left.mpr hCorner2Safe⟩
    let ε₂' : ℝ := min ε₂ ε₂_safe
    have hPos2' : 0 < ε₂' := lt_min hV2.2.1 hVal2Safe.2.1
    obtain ⟨hV2', hSub2_old⟩ := hEnvMono V₂ ε₂ ε₂' hV2 hPos2' (min_le_left _ _)
    obtain ⟨_, hSub2_safe⟩ := hEnvMono V₂ ε₂_safe ε₂' hVal2Safe hPos2' (min_le_right _ _)
    obtain ⟨K₂', hK2'⟩ := hMkKnot V₂ ε₂' hS2 hV2'
    have hEnv2_avK1 : Disjoint (roundEnv V₂ ε₂) (rbgTorus3 ∪ Set.range K₁.curve) :=
      Set.disjoint_union_right.mpr
        ⟨hDT2, Disjoint.mono_right (hCurveSub V₁ ε₁ K₁ hV1 hK1) hD12.symm⟩
    obtain ⟨Ψ_sh, hFix_sh, hImg2_sh, hImg1_sh⟩ :=
      hLiftIso V₂ V₂ ε₂ ε₂' K₂ K₂' K₁ hS2 hS2 hV2 hV2' Relation.ReflTransGen.refl
        hEnv2_avK1 (Disjoint.mono_left hSub2_old hEnv2_avK1) hK2 hK2'
    
    have hEnv2'_disj : Disjoint (roundEnv V₂ ε₂') (rbgTorus3 ∪ T_move) :=
      Disjoint.mono_left hSub2_safe hEnv2Safe
    obtain ⟨hDT2', hEnv2'_T⟩ := Set.disjoint_union_right.mp hEnv2'_disj
    have hT_disj_env2' : Disjoint T_move (rbgTorus3 ∪ roundEnv V₂ ε₂') :=
      Set.disjoint_union_right.mpr ⟨hDT_tor, hEnv2'_T.symm⟩
    have hV1'_disj : Disjoint (plPolyImage V₁') (rbgTorus3 ∪ roundEnv V₂ ε₂') :=
      Disjoint.mono_left hSubV1' hT_disj_env2'
    obtain ⟨ε₁', hV1', hCorner1'⟩ :=
      hPickRad (rbgTorus3 ∪ roundEnv V₂ ε₂')
        (hClosedTorus.union (hClosedEnv V₂ ε₂' hS2.1)) V₁' hS1' hV1'_disj
    have hEnv1'_disj : Disjoint (roundEnv V₁' ε₁') (rbgTorus3 ∪ roundEnv V₂ ε₂') :=
      Set.disjoint_union_left.mpr ⟨hV1'_disj, Set.disjoint_iUnion_left.mpr hCorner1'⟩
    obtain ⟨hDT1', hD1'2'⟩ := Set.disjoint_union_right.mp hEnv1'_disj
    obtain ⟨K₁', hK1'⟩ := hMkKnot V₁' ε₁' hS1' hV1'
    have hObsSub : rbgTorus3 ∪ Set.range K₂'.curve ⊆ rbgTorus3 ∪ roundEnv V₂ ε₂' :=
      Set.union_subset_union_right _ (hCurveSub V₂ ε₂' K₂' hV2' hK2')
    have hEnv1_avK2' : Disjoint (roundEnv V₁ ε₁) (rbgTorus3 ∪ Set.range K₂'.curve) :=
      Disjoint.mono_right hObsSub
        (Set.disjoint_union_right.mpr ⟨hDT1, Disjoint.mono_right hSub2_old hD12⟩)
    obtain ⟨Ψ_mv, hFix_mv, hImg1_mv, hImg2_mv⟩ :=
      hLiftIso V₁ V₁' ε₁ ε₁' K₁ K₁' K₂' hS1 hS1' hV1 hV1'
        (hMkChain _ (Disjoint.mono_right hObsSub hT_disj_env2'))
        hEnv1_avK2' (Disjoint.mono_right hObsSub hEnv1'_disj) hK1 hK1'
    exact ⟨ε₁', ε₂', K₁', K₂', Ψ_sh, Ψ_mv,
      ⟨hS1', hV1', hK1', hS2, hV2', hK2', hDT1', hDT2', hD1'2'⟩,
      hFix_sh, hImg1_sh, hImg2_sh, hFix_mv, hImg1_mv, hImg2_mv⟩

  
  have hDynEnd : DynPair frame10BlueVerts frame10GreenVerts (1 / 1024 : ℝ) (1 / 1024 : ℝ) B₁₀ G₁₀ :=
    ⟨hEnd10.1, hEnd10.2.1, hB10, hEnd10.2.2.1, hEnd10.2.2.2.1, hG10,
     hEnd10.2.2.2.2.1, hEnd10.2.2.2.2.2.1, hEnd10.2.2.2.2.2.2⟩
  have hAlignEnd : ∀ (ε_B ε_G : ℝ) (K_B K_G : Knot),
      DynPair frame10BlueVerts frame10GreenVerts ε_B ε_G K_B K_G →
      RBGAnnulusChain K_B 0 K_G 0 B₁₀ 0 G₁₀ 0 := by
    intro ε_B ε_G K_B K_G ⟨hSB, hVB, hKB, hSG, hVG, hKG, hDTB, hDTG, hDBG⟩
    let ε_min : ℝ := min ε_B (1 / 1024 : ℝ)
    have hPosMin : 0 < ε_min := lt_min hVB.2.1 (by norm_num)
    obtain ⟨hVB_min, hSubMinB⟩ :=
      hEnvMono frame10BlueVerts ε_B ε_min hVB hPosMin (min_le_left _ _)
    obtain ⟨_, hSubMin10⟩ :=
      hEnvMono frame10BlueVerts (1 / 1024 : ℝ) ε_min hDynEnd.2.1 hPosMin (min_le_right _ _)
    obtain ⟨K_B_min, hKB_min⟩ := hMkKnot frame10BlueVerts ε_min hSB hVB_min
    have hAvKG : Disjoint (roundEnv frame10BlueVerts ε_B) (rbgTorus3 ∪ Set.range K_G.curve) :=
      Set.disjoint_union_right.mpr ⟨hDTB, Disjoint.mono_right (hCurveSub _ _ K_G hVG hKG) hDBG⟩
    obtain ⟨Ψ₁, hFix₁, hB₁, hG₁⟩ :=
      hLiftIso frame10BlueVerts frame10BlueVerts ε_B ε_min K_B K_B_min K_G
        hSB hSB hVB hVB_min Relation.ReflTransGen.refl
        hAvKG (Disjoint.mono_left hSubMinB hAvKG) hKB hKB_min
    have hSubKB_min : Set.range K_B_min.curve ⊆ roundEnv frame10BlueVerts ε_min :=
      hCurveSub _ _ K_B_min hVB_min hKB_min
    have hAvG_old : Disjoint (roundEnv frame10GreenVerts ε_G)
        (rbgTorus3 ∪ Set.range K_B_min.curve) :=
      Set.disjoint_union_right.mpr
        ⟨hDTG, Disjoint.mono_right (hSubKB_min.trans hSubMinB) hDBG.symm⟩
    have hAvG_new : Disjoint (roundEnv frame10GreenVerts (1 / 1024 : ℝ))
        (rbgTorus3 ∪ Set.range K_B_min.curve) :=
      Set.disjoint_union_right.mpr
        ⟨hDynEnd.2.2.2.2.2.2.2.1,
         Disjoint.mono_right (hSubKB_min.trans hSubMin10) hDynEnd.2.2.2.2.2.2.2.2.symm⟩
    obtain ⟨Ψ₂, hFix₂, hG₂, hB₂⟩ :=
      hLiftIso frame10GreenVerts frame10GreenVerts ε_G (1 / 1024 : ℝ) K_G G₁₀ K_B_min
        hSG hSG hVG hDynEnd.2.2.2.2.1 Relation.ReflTransGen.refl
        hAvG_old hAvG_new hKG hG10
    have hAvG10 : Disjoint (roundEnv frame10BlueVerts (1 / 1024 : ℝ))
        (rbgTorus3 ∪ Set.range G₁₀.curve) :=
      Set.disjoint_union_right.mpr
        ⟨hDynEnd.2.2.2.2.2.2.1,
         Disjoint.mono_right (hCurveSub _ _ G₁₀ hDynEnd.2.2.2.2.1 hG10) hDynEnd.2.2.2.2.2.2.2.2⟩
    obtain ⟨Ψ₃, hFix₃, hB₃, hG₃⟩ :=
      hLiftIso frame10BlueVerts frame10BlueVerts ε_min (1 / 1024 : ℝ) K_B_min B₁₀ G₁₀
        hSB hSB hVB_min hDynEnd.2.1 Relation.ReflTransGen.refl
        (Disjoint.mono_left hSubMin10 hAvG10) hAvG10 hKB_min hB10
    exact RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _
      (RBGAnnulusStep.isotopy K_B 0 K_G 0 K_B_min K_G Ψ₁ hFix₁ hB₁ hG₁)
      (RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _
        (RBGAnnulusStep.isotopy K_B_min 0 K_G 0 K_B_min G₁₀ Ψ₂ hFix₂ hB₂ hG₂)
        (RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _
          (RBGAnnulusStep.isotopy K_B_min 0 G₁₀ 0 B₁₀ G₁₀ Ψ₃ hFix₃ hB₃ hG₃)
          (RBGAnnulusChain.refl B₁₀ 0 G₁₀ 0)))
  have hMainLift : ∀ {s : List R3 × List R3},
      Relation.ReflTransGen PolyLinkStep s (frame10BlueVerts, frame10GreenVerts) →
      ∀ (ε_B ε_G : ℝ) (K_B K_G : Knot),
        DynPair s.1 s.2 ε_B ε_G K_B K_G →
        RBGAnnulusChain K_B 0 K_G 0 B₁₀ 0 G₁₀ 0 := by
    intro s hCh
    induction hCh using Relation.ReflTransGen.head_induction_on with
    | refl => exact hAlignEnd
    | head hSt _ ih =>
      rename_i s₁ s₂ _
      rcases s₁ with ⟨V_B, V_G⟩
      rcases s₂ with ⟨V_B', V_G'⟩
      intro ε_B ε_G K_B K_G hDyn
      rcases hSt with ⟨hEqG, hSingleB⟩ | ⟨hEqB, hSingleG⟩
      · dsimp at hEqG; cases hEqG.symm
        obtain ⟨ε_B', ε_G', K_B', K_G', Ψ_sh, Ψ_mv, hDyn',
            hF_sh, hB_sh, hG_sh, hF_mv, hB_mv, hG_mv⟩ :=
          hStepFirst V_B V_G V_B' ε_B ε_G K_B K_G hDyn hSingleB
        exact RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _
          (RBGAnnulusStep.isotopy K_B 0 K_G 0 K_B K_G' Ψ_sh hF_sh hB_sh hG_sh)
          (RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _
            (RBGAnnulusStep.isotopy K_B 0 K_G' 0 K_B' K_G' Ψ_mv hF_mv hB_mv hG_mv)
            (ih ε_B' ε_G' K_B' K_G' hDyn'))
      · dsimp at hEqB; cases hEqB.symm
        have hDynSwap : DynPair V_G V_B ε_G ε_B K_G K_B :=
          ⟨hDyn.2.2.2.1, hDyn.2.2.2.2.1, hDyn.2.2.2.2.2.1,
           hDyn.1, hDyn.2.1, hDyn.2.2.1,
           hDyn.2.2.2.2.2.2.2.1, hDyn.2.2.2.2.2.2.1, hDyn.2.2.2.2.2.2.2.2.symm⟩
        obtain ⟨ε_G', ε_B', K_G', K_B', Ψ_sh, Ψ_mv, hDynSwap',
            hF_sh, hG_sh, hB_sh, hF_mv, hG_mv, hB_mv⟩ :=
          hStepFirst V_G V_B V_G' ε_G ε_B K_G K_B hDynSwap hSingleG
        have hDyn' : DynPair V_B V_G' ε_B' ε_G' K_B' K_G' :=
          ⟨hDynSwap'.2.2.2.1, hDynSwap'.2.2.2.2.1, hDynSwap'.2.2.2.2.2.1,
           hDynSwap'.1, hDynSwap'.2.1, hDynSwap'.2.2.1,
           hDynSwap'.2.2.2.2.2.2.2.1, hDynSwap'.2.2.2.2.2.2.1, hDynSwap'.2.2.2.2.2.2.2.2.symm⟩
        exact RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _
          (RBGAnnulusStep.isotopy K_B 0 K_G 0 K_B' K_G Ψ_sh hF_sh hB_sh hG_sh)
          (RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _
            (RBGAnnulusStep.isotopy K_B' 0 K_G 0 K_B' K_G' Ψ_mv hF_mv hB_mv hG_mv)
            (ih ε_B' ε_G' K_B' K_G' hDyn'))
  exact hMainLift hPolyChain (1 / 1024 : ℝ) (1 / 1024 : ℝ) B_after G₈
    ⟨hEndStart.1, hEndStart.2.1, hB_after, hEndStart.2.2.1, hEndStart.2.2.2.1, hG8,
     hEndStart.2.2.2.2.1, hEndStart.2.2.2.2.2.1, hEndStart.2.2.2.2.2.2⟩

