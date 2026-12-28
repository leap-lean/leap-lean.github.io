import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part15
import Submission.TraceSibling.Part16

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem f6b_exterior_core_box_and_obstacle_avoidance : (∀ (V : List R3) (ε : ℝ),
      3 ≤ V.length → 0 < ε → ε ≤ 1 / 4 →
      Set.range (smoothCornerRound V ε) ⊆
        plPolyImage V ∪ ⋃ k : Fin V.length, cornerTri V ε k) →
    (Disjoint (plPolyImage frame6BlueVerts)
        (rbgInitAvoid3 ∪ rInTorus3 ∪ meridianCorridor3) ∧
      ∀ k : Fin frame6BlueVerts.length,
        Disjoint (cornerTri frame6BlueVerts (1 / 4096 : ℝ) k)
          (rbgInitAvoid3 ∪ rInTorus3 ∪ meridianCorridor3)) →
    ∀ (B_init G₆ : Knot),
      B_init.curve = smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) →
      G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ) →
      ∃ S_ext : Set R3,
        IsClosed S_ext ∧
        frame6Tau2 '' Set.prod Set.univ (openDisk2 1) ⊆ S_ext ∧
        rbgTorus3 ∪ Set.range G₆.curve ⊆ S_ext ∧
        frame6BetaBox '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
          (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) ⊆ S_ext ∧
        (∀ x y z : ℝ,
          x ∈ Set.Icc (183 / 256 : ℝ) (200 / 256) →
          y ∈ Set.Icc (15 / 256 : ℝ) (17 / 256) →
          z ∈ Set.Icc (72 / 256 : ℝ) (90 / 256) →
          BraidClosure.mkR3 x y z ∈ S_ext) ∧
        (∀ x y z : ℝ,
          0 < y → (3 / 16 : ℝ) < z →
          BraidClosure.mkR3 x y z ∉
            (frame6Tau2 '' Set.prod Set.univ (openDisk2 1)) ∪ (rbgTorus3 ∪ Set.range G₆.curve)) ∧
        (∀ θ ∈ Set.Icc (Real.pi / 112) (2 * Real.pi - Real.pi / 112),
          B_init.curve θ ∉ S_ext) :=
by
  intro hEnv hBlueAvoid B_init G₆ hB6 hG6
  let BoxG6 : Set R3 :=
    {x | (37 / 64 : ℝ) ≤ x 0 ∧ x 0 ≤ 81 / 64 ∧
         (-4 / 64 : ℝ) ≤ x 1 ∧ x 1 ≤ -2 / 64 ∧
         (-16 / 64 : ℝ) ≤ x 2 ∧ x 2 ≤ 32 / 64}
  let CylTau2 : Set R3 :=
    {x | (-13 / 16 : ℝ) ≤ x 0 ∧ x 0 ≤ 13 / 16 ∧
         (-13 / 16 : ℝ) ≤ x 1 ∧ x 1 ≤ 13 / 16 ∧
         (-3 / 16 : ℝ) ≤ x 2 ∧ x 2 ≤ 3 / 16 ∧
         (11 / 16 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2}
  let BetaLo : Set R3 :=
    {x | (183 / 256 : ℝ) ≤ x 0 ∧ x 0 ≤ 200 / 256 ∧
         (-1 / 256 : ℝ) ≤ x 1 ∧ x 1 ≤ 17 / 256 ∧
         (6 / 256 : ℝ) ≤ x 2 ∧ x 2 ≤ 72 / 256}
  let BetaHi : Set R3 :=
    {x | (183 / 256 : ℝ) ≤ x 0 ∧ x 0 ≤ 200 / 256 ∧
         (15 / 256 : ℝ) ≤ x 1 ∧ x 1 ≤ 17 / 256 ∧
         (72 / 256 : ℝ) ≤ x 2 ∧ x 2 ≤ 90 / 256}
  let S_ext : Set R3 :=
    rbgTorus3 ∪ BoxG6 ∪ CylTau2 ∪ BetaLo ∪ BetaHi
  have hMkR3_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := by
    intro x y z; unfold BraidClosure.mkR3; simp
  have hMkR3_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := by
    intro x y z; unfold BraidClosure.mkR3; simp
  have hMkR3_2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z; unfold BraidClosure.mkR3; simp
  have hLin_apply : ∀ (α β : ℝ) (u v : R3) (c : Fin 3),
      (α • u + β • v) c = α * u c + β * v c := by
    intro α β u v c
    simp [PiLp.add_apply, PiLp.smul_apply]
  have hPillar1 :
      IsClosed S_ext ∧
      frame6Tau2 '' Set.prod Set.univ (openDisk2 1) ⊆ CylTau2 ∧
      Set.range G₆.curve ⊆ BoxG6 ∧
      frame6BetaBox '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
        (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) ⊆
        BetaLo ∪ BetaHi := by
    have hc0 : Continuous (fun x : R3 => x 0) := (inscribedProjR3 0).continuous
    have hc1 : Continuous (fun x : R3 => x 1) := (inscribedProjR3 1).continuous
    have hc2 : Continuous (fun x : R3 => x 2) := (inscribedProjR3 2).continuous
    have hxy : Continuous (fun x : R3 => (x 0) ^ 2 + (x 1) ^ 2) :=
      (hc0.pow 2).add (hc1.pow 2)
    have hz : Continuous (fun x : R3 => |x 2|) := hc2.abs
    have hClosedBox : ∀ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ,
        IsClosed {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂} := by
      intro a₀ b₀ a₁ b₁ a₂ b₂
      have hEq : {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂} =
          {x : R3 | a₀ ≤ x 0} ∩ ({x : R3 | x 0 ≤ b₀} ∩ ({x : R3 | a₁ ≤ x 1} ∩
            ({x : R3 | x 1 ≤ b₁} ∩ ({x : R3 | a₂ ≤ x 2} ∩ {x : R3 | x 2 ≤ b₂})))) := by
        ext x; rfl
      rw [hEq]
      exact (isClosed_le continuous_const hc0).inter
        ((isClosed_le hc0 continuous_const).inter
          ((isClosed_le continuous_const hc1).inter
            ((isClosed_le hc1 continuous_const).inter
              ((isClosed_le continuous_const hc2).inter (isClosed_le hc2 continuous_const)))))
    have hClosedT : IsClosed rbgTorus3 := by
      have hT_eq : rbgTorus3 =
          {x : R3 | (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2} ∩
          ({x : R3 | (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2} ∩
           {x : R3 | |x 2| ≤ 1 / 16}) := by
        ext x; rfl
      rw [hT_eq]
      exact (isClosed_le continuous_const hxy).inter
        ((isClosed_le hxy continuous_const).inter (isClosed_le hz continuous_const))
    have hClosedCyl : IsClosed CylTau2 := by
      have hEq : CylTau2 =
          {x : R3 | (-13 / 16 : ℝ) ≤ x 0 ∧ x 0 ≤ 13 / 16 ∧
            (-13 / 16 : ℝ) ≤ x 1 ∧ x 1 ≤ 13 / 16 ∧
            (-3 / 16 : ℝ) ≤ x 2 ∧ x 2 ≤ 3 / 16} ∩
          {x : R3 | (11 / 16 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2} := by
        ext x
        simp only [CylTau2, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
      rw [hEq]
      exact (hClosedBox _ _ _ _ _ _).inter (isClosed_le continuous_const hxy)
    have hClosedS : IsClosed S_ext :=
      (((hClosedT.union (hClosedBox _ _ _ _ _ _)).union hClosedCyl).union
        (hClosedBox _ _ _ _ _ _)).union (hClosedBox _ _ _ _ _ _)
    have hTau2Sub : frame6Tau2 '' Set.prod Set.univ (openDisk2 1) ⊆ CylTau2 := by
      rintro _ ⟨⟨θ, ⟨w₁, w₂⟩⟩, ⟨_, hw⟩, rfl⟩
      change w₁ ^ 2 + w₂ ^ 2 < (1 : ℝ) ^ 2 at hw
      have hw1_lo : -1 < w₁ := by nlinarith only [hw]
      have hw1_hi : w₁ < 1 := by nlinarith only [hw]
      have hw2_lo : -1 < w₂ := by nlinarith only [hw]
      have hw2_hi : w₂ < 1 := by nlinarith only [hw]
      dsimp only [frame6Tau2, CylTau2]
      simp only [Set.mem_ofPred_eq]
      rw [hMkR3_0, hMkR3_1, hMkR3_2]
      set r : ℝ := 3 / 4 + (1 / 16) * w₂
      have hr_lo : 11 / 16 < r := by dsimp [r]; linarith only [hw2_lo]
      have hr_hi : r < 13 / 16 := by dsimp [r]; linarith only [hw2_hi]
      obtain ⟨hcos_lo, hcos_hi⟩ := abs_le.mp (Real.abs_cos_le_one θ)
      obtain ⟨hsin_lo, hsin_hi⟩ := abs_le.mp (Real.abs_sin_le_one θ)
      have hsc : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
            = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq θ]
          _ = r ^ 2 := mul_one _
      refine ⟨by nlinarith only [hr_lo, hr_hi, hcos_lo],
              by nlinarith only [hr_lo, hr_hi, hcos_hi],
              by nlinarith only [hr_lo, hr_hi, hsin_lo],
              by nlinarith only [hr_lo, hr_hi, hsin_hi],
              by linarith only [hw1_lo],
              by linarith only [hw1_hi],
              by nlinarith only [hsc, hr_lo]⟩
    have hConvG6 : Convex ℝ BoxG6 := by
      rw [convex_iff_forall_pos]
      intro u hu v hv α β hα hβ hαβ
      dsimp only [BoxG6] at hu hv ⊢
      simp only [Set.mem_ofPred_eq] at hu hv ⊢
      rw [hLin_apply, hLin_apply, hLin_apply]
      have hα0 : 0 ≤ α := le_of_lt hα
      have hβ0 : 0 ≤ β := le_of_lt hβ
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left hu.1 hα0
        have h2 := mul_le_mul_of_nonneg_left hv.1 hβ0
        have h3 : α * (37 / 64 : ℝ) + β * (37 / 64 : ℝ) = 37 / 64 := by
          linear_combination (37 / 64 : ℝ) * hαβ
        linarith only [h1, h2, h3]
      · have h1 := mul_le_mul_of_nonneg_left hu.2.1 hα0
        have h2 := mul_le_mul_of_nonneg_left hv.2.1 hβ0
        have h3 : α * (81 / 64 : ℝ) + β * (81 / 64 : ℝ) = 81 / 64 := by
          linear_combination (81 / 64 : ℝ) * hαβ
        linarith only [h1, h2, h3]
      · have h1 := mul_le_mul_of_nonneg_left hu.2.2.1 hα0
        have h2 := mul_le_mul_of_nonneg_left hv.2.2.1 hβ0
        have h3 : α * (-4 / 64 : ℝ) + β * (-4 / 64 : ℝ) = -4 / 64 := by
          linear_combination (-4 / 64 : ℝ) * hαβ
        linarith only [h1, h2, h3]
      · have h1 := mul_le_mul_of_nonneg_left hu.2.2.2.1 hα0
        have h2 := mul_le_mul_of_nonneg_left hv.2.2.2.1 hβ0
        have h3 : α * (-2 / 64 : ℝ) + β * (-2 / 64 : ℝ) = -2 / 64 := by
          linear_combination (-2 / 64 : ℝ) * hαβ
        linarith only [h1, h2, h3]
      · have h1 := mul_le_mul_of_nonneg_left hu.2.2.2.2.1 hα0
        have h2 := mul_le_mul_of_nonneg_left hv.2.2.2.2.1 hβ0
        have h3 : α * (-16 / 64 : ℝ) + β * (-16 / 64 : ℝ) = -16 / 64 := by
          linear_combination (-16 / 64 : ℝ) * hαβ
        linarith only [h1, h2, h3]
      · have h1 := mul_le_mul_of_nonneg_left hu.2.2.2.2.2 hα0
        have h2 := mul_le_mul_of_nonneg_left hv.2.2.2.2.2 hβ0
        have h3 : α * (32 / 64 : ℝ) + β * (32 / 64 : ℝ) = 32 / 64 := by
          linear_combination (32 / 64 : ℝ) * hαβ
        linarith only [h1, h2, h3]
    have hGlen : frame6GreenVerts.length = 4 := by
      unfold frame6GreenVerts; rw [List.length_map]; rfl
    have hGne : frame6GreenVerts.length ≠ 0 := by omega
    have hGVert : ∀ i : Fin frame6GreenVerts.length, frame6GreenVerts[i.val]'i.isLt ∈ BoxG6 := by
      rintro ⟨m, hm⟩
      have hm4 : m < 4 := by rw [hGlen] at hm; exact hm
      have hEq : frame6GreenVerts[m]'hm = q64ToR3 (frame6GreenQ64.getD m (0, 0, 0)) := by
        have hQ : m < frame6GreenQ64.length := hm4
        simp only [frame6GreenVerts, List.getElem_map, List.getD_eq_getElem _ _ hQ]
      rw [hEq]
      rcases m with _ | _ | _ | _ | m
      · simp [frame6GreenQ64, q64ToR3, BraidClosure.mkR3, BoxG6]; norm_num
      · simp [frame6GreenQ64, q64ToR3, BraidClosure.mkR3, BoxG6]; norm_num
      · simp [frame6GreenQ64, q64ToR3, BraidClosure.mkR3, BoxG6]; norm_num
      · simp [frame6GreenQ64, q64ToR3, BraidClosure.mkR3, BoxG6]; norm_num
      · omega
    have hPlG6 : ∀ t : ℝ, plCurve frame6GreenVerts t ∈ BoxG6 := by
      intro t
      unfold plCurve
      rw [dite_eq_right_of_eq_false (eq_false hGne)]
      dsimp only
      set n : ℕ := frame6GreenVerts.length
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hGne)
      set s : ℝ := t - (n : ℝ) * (Int.floor (t / (n : ℝ)) : ℝ)
      have hs_nn : 0 ≤ s := by
        have hfl : (Int.floor (t / (n : ℝ)) : ℝ) ≤ t / (n : ℝ) := Int.floor_le _
        have hmul := (le_div_iff₀ hn_pos).mp hfl
        dsimp [s]; linarith only [hmul]
      set z : ℤ := Int.floor s
      have hz_nn : 0 ≤ z := Int.floor_nonneg.mpr hs_nn
      set k : ℕ := z.toNat
      have hk_z : (k : ℤ) = z := Int.toNat_of_nonneg hz_nn
      have hk_r : (k : ℝ) = (z : ℝ) := by exact_mod_cast hk_z
      have hα_nn : 0 ≤ s - (k : ℝ) := by
        have h1 : (z : ℝ) ≤ s := Int.floor_le s
        linarith only [h1, hk_r]
      have h1α_nn : 0 ≤ 1 - (s - (k : ℝ)) := by
        have h2 : s < (z : ℝ) + 1 := Int.lt_floor_add_one s
        linarith only [h2, hk_r]
      exact hConvG6 (hGVert ⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hGne)⟩)
        (hGVert ⟨(k + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hGne)⟩)
        h1α_nn hα_nn (by ring)
    have hG6Sub : Set.range G₆.curve ⊆ BoxG6 := by
      rw [hG6]
      have hSubEnv := hEnv frame6GreenVerts (1 / 1024 : ℝ) (by omega) (by norm_num) (by norm_num)
      refine Set.Subset.trans hSubEnv ?_
      rintro x (⟨t, _, rfl⟩ | hxTri)
      · exact hPlG6 t
      · rcases Set.mem_iUnion.mp hxTri with ⟨k, hk⟩
        have hTriSub : cornerTri frame6GreenVerts (1 / 1024 : ℝ) k ⊆ BoxG6 := by
          refine convexHull_min ?_ hConvG6
          rintro w (rfl | rfl | rfl)
          · exact hPlG6 _
          · exact hGVert k
          · exact hPlG6 _
        exact hTriSub hk
    have hBetaSub :
        frame6BetaBox '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
          (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) ⊆
          BetaLo ∪ BetaHi := by
      rintro _ ⟨⟨u, ⟨v, zb⟩⟩, ⟨hu, ⟨hv, hzb⟩⟩, rfl⟩
      change u ∈ Set.Icc (-5 / 4 : ℝ) (5 / 4) at hu
      change v ∈ Set.Icc (-7 / 8 : ℝ) (7 / 8) at hv
      change zb ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) at hzb
      dsimp only [frame6BetaBox, BetaLo, BetaHi]
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      rw [hMkR3_0, hMkR3_1, hMkR3_2]
      set chi : ℝ := symmStep (v + 1 / 2)
      set rfac : ℝ := 3 / 4 - (1 / 16) * zb
      set θ_b : ℝ := frame6Delta2 * u
      have hθ_lo : (-5 / 16384 : ℝ) ≤ θ_b := by dsimp [θ_b, frame6Delta2]; linarith only [hu.1]
      have hθ_hi : θ_b ≤ 5 / 16384 := by dsimp [θ_b, frame6Delta2]; linarith only [hu.2]
      have hrfac_lo : (184 / 256 : ℝ) ≤ rfac := by dsimp [rfac]; linarith only [hzb.2]
      have hrfac_hi : rfac ≤ 200 / 256 := by dsimp [rfac]; linarith only [hzb.1]
      have hchi_bounds : 0 ≤ chi ∧ chi ≤ 1 := by
        dsimp [chi, symmStep]
        have h1 := Real.smoothTransition.nonneg (v + 1 / 2)
        have h2 := Real.smoothTransition.le_one (v + 1 / 2)
        have h3 := Real.smoothTransition.nonneg (1 - (v + 1 / 2))
        have h4 := Real.smoothTransition.le_one (1 - (v + 1 / 2))
        exact ⟨by linarith only [h1, h4], by linarith only [h2, h3]⟩
      have hcos_hi : Real.cos θ_b ≤ 1 := Real.cos_le_one θ_b
      have hcos_lo : (255 / 256 : ℝ) ≤ Real.cos θ_b := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := θ_b)
        nlinarith only [h1, hθ_lo, hθ_hi]
      have hx0_lo : (183 / 256 : ℝ) ≤ rfac * ((1 - chi) + chi * Real.cos θ_b) := by
        have hfac_lo : (255 / 256 : ℝ) ≤ (1 - chi) + chi * Real.cos θ_b := by
          nlinarith only [hchi_bounds.1, hchi_bounds.2, hcos_lo]
        nlinarith only [hrfac_lo, hfac_lo]
      have hx0_hi : rfac * ((1 - chi) + chi * Real.cos θ_b) ≤ 200 / 256 := by
        have hfac_hi : (1 - chi) + chi * Real.cos θ_b ≤ 1 := by
          nlinarith only [hchi_bounds.1, hchi_bounds.2, hcos_hi]
        have hfac_nn : 0 ≤ (1 - chi) + chi * Real.cos θ_b := by
          nlinarith only [hchi_bounds.1, hchi_bounds.2, hcos_lo]
        nlinarith only [hrfac_hi, hrfac_lo, hfac_hi, hfac_nn]
      have hA_eq : 1 / 16 + (3 / 4) * frame6Delta2 * u = 1 / 16 + (3 / 4) * θ_b := by
        dsimp [θ_b]; ring
      rw [hA_eq]
      by_cases hv_split : v ≤ -1 / 2
      · right
        refine ⟨hx0_lo, hx0_hi, ?_⟩
        have hchi0 : chi = 0 := by
          dsimp [chi, symmStep]
          rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hv_split]),
              Real.smoothTransition.one_of_one_le (by linarith only [hv_split])]
          norm_num
        rw [hchi0]
        exact ⟨by linarith only [hθ_lo], by linarith only [hθ_hi],
               by linarith only [hv_split], by linarith only [hv.1]⟩
      · left
        refine ⟨hx0_lo, hx0_hi, ?_⟩
        have hθ_abs : |θ_b| ≤ 5 / 16384 :=
          abs_le.mpr ⟨by linarith only [hθ_lo], hθ_hi⟩
        have hsin_abs : |Real.sin θ_b| ≤ 5 / 16384 :=
          le_trans Real.abs_sin_le_abs hθ_abs
        obtain ⟨hsin_lo, hsin_hi⟩ := abs_le.mp hsin_abs
        set A : ℝ := 1 / 16 + (3 / 4) * θ_b
        set B : ℝ := rfac * Real.sin θ_b
        have hA_lo : (-1 / 256 : ℝ) ≤ A := by dsimp [A]; linarith only [hθ_lo]
        have hA_hi : A ≤ 17 / 256 := by dsimp [A]; linarith only [hθ_hi]
        have hB_lo : (-1 / 256 : ℝ) ≤ B := by
          dsimp [B]; nlinarith only [hrfac_lo, hrfac_hi, hsin_lo]
        have hB_hi : B ≤ 17 / 256 := by
          dsimp [B]; nlinarith only [hrfac_lo, hrfac_hi, hsin_hi]
        have hy_eq : (1 - chi) * A + chi * rfac * Real.sin θ_b = (1 - chi) * A + chi * B := by
          dsimp [B]; ring
        rw [hy_eq]
        exact ⟨by nlinarith only [hchi_bounds.1, hchi_bounds.2, hA_lo, hB_lo],
               by nlinarith only [hchi_bounds.1, hchi_bounds.2, hA_hi, hB_hi],
               by linarith only [hv.2],
               by linarith only [hv_split]⟩
    exact ⟨hClosedS, hTau2Sub, hG6Sub, hBetaSub⟩
  have hPillar2 : Disjoint (Set.range B_init.curve) (rbgTorus3 ∪ BoxG6 ∪ CylTau2) := by
    let addZ3 : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) :=
      fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
    let scaleZ3 : ℤ → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) :=
      fun c a => (c * a.1, c * a.2.1, c * a.2.2)
    let q20ToR3 : (ℤ × ℤ × ℤ) → R3 :=
      fun p => BraidClosure.mkR3 ((p.1 : ℝ) / 1048576) ((p.2.1 : ℝ) / 1048576) ((p.2.2 : ℝ) / 1048576)
    let edgeTri : ℕ → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) := fun i =>
      let p := scaleZ3 4096 (frame6BlueQ256.getD i (0, 0, 0))
      let q := scaleZ3 4096 (frame6BlueQ256.getD ((i + 1) % 112) (0, 0, 0))
      (p, p, q)
    let cornerTriZ : ℕ → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) := fun k =>
      let qk := frame6BlueQ256.getD k (0, 0, 0)
      let qp := frame6BlueQ256.getD ((k + 111) % 112) (0, 0, 0)
      let qn := frame6BlueQ256.getD ((k + 1) % 112) (0, 0, 0)
      (addZ3 (scaleZ3 4095 qk) qp, scaleZ3 4096 qk, addZ3 (scaleZ3 4095 qk) qn)
    let hull3 : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → Set R3 := fun t =>
      convexHull ℝ ({q20ToR3 t.1, q20ToR3 t.2.1, q20ToR3 t.2.2} : Set R3)
    let tau2Sep : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → Bool := fun t =>
      let p1 := t.1; let p2 := t.2.1; let p3 := t.2.2
      decide (196608 < p1.2.2 ∧ 196608 < p2.2.2 ∧ 196608 < p3.2.2) ||
      decide (p1.2.2 < -196608 ∧ p2.2.2 < -196608 ∧ p3.2.2 < -196608) ||
      decide (851968 < p1.1 ∧ 851968 < p2.1 ∧ 851968 < p3.1) ||
      decide (p1.1 < -851968 ∧ p2.1 < -851968 ∧ p3.1 < -851968) ||
      decide (851968 < p1.2.1 ∧ 851968 < p2.2.1 ∧ 851968 < p3.2.1) ||
      decide (p1.2.1 < -851968 ∧ p2.2.1 < -851968 ∧ p3.2.1 < -851968) ||
      decide (256 * (p1.1 ^ 2 + p1.2.1 ^ 2) < 121 * (1048576 : ℤ) ^ 2 ∧
              256 * (p2.1 ^ 2 + p2.2.1 ^ 2) < 121 * (1048576 : ℤ) ^ 2 ∧
              256 * (p3.1 ^ 2 + p3.2.1 ^ 2) < 121 * (1048576 : ℤ) ^ 2)
    have hTau2Ok : ((List.range 112).all (fun idx =>
        tau2Sep (edgeTri idx) && tau2Sep (cornerTriZ idx))) = true := by
      dsimp only [edgeTri, cornerTriZ, tau2Sep, addZ3, scaleZ3]
      decide
    have hConvLt : ∀ (c : Fin 3) (B : ℝ), Convex ℝ {w : R3 | w c < B} := by
      intro c B
      rw [convex_iff_forall_pos]
      intro u hu v hv α β hα hβ hαβ
      show (α • u + β • v) c < B
      rw [hLin_apply]
      have h1 : α * u c < α * B := mul_lt_mul_of_pos_left hu hα
      have h2 : β * v c < β * B := mul_lt_mul_of_pos_left hv hβ
      have h3 : α * B + β * B = B := by linear_combination B * hαβ
      linarith only [h1, h2, h3]
    have hConvGt : ∀ (c : Fin 3) (B : ℝ), Convex ℝ {w : R3 | B < w c} := by
      intro c B
      rw [convex_iff_forall_pos]
      intro u hu v hv α β hα hβ hαβ
      show B < (α • u + β • v) c
      rw [hLin_apply]
      have h1 : α * B < α * u c := mul_lt_mul_of_pos_left hu hα
      have h2 : β * B < β * v c := mul_lt_mul_of_pos_left hv hβ
      have h3 : α * B + β * B = B := by linear_combination B * hαβ
      linarith only [h1, h2, h3]
    have hTau2Sound : ∀ t, tau2Sep t = true → Disjoint (hull3 t) CylTau2 := by
      intro t h
      dsimp only [tau2Sep] at h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with (((((hZhi | hZlo) | hXhi) | hXlo) | hYhi) | hYlo) | hRin
      · have hSub : hull3 t ⊆ {w : R3 | (3 / 16 : ℝ) < w 2} := by
          refine convexHull_min ?_ (hConvGt 2 (3 / 16 : ℝ))
          rintro w (rfl | rfl | rfl)
          · have h1 : (196608 : ℝ) < (t.1.2.2 : ℝ) := by exact_mod_cast hZhi.1
            show (3 / 16 : ℝ) < (q20ToR3 t.1) 2
            rw [show (q20ToR3 t.1) 2 = (t.1.2.2 : ℝ) / 1048576 from hMkR3_2 _ _ _]
            linarith only [h1]
          · have h2 : (196608 : ℝ) < (t.2.1.2.2 : ℝ) := by exact_mod_cast hZhi.2.1
            show (3 / 16 : ℝ) < (q20ToR3 t.2.1) 2
            rw [show (q20ToR3 t.2.1) 2 = (t.2.1.2.2 : ℝ) / 1048576 from hMkR3_2 _ _ _]
            linarith only [h2]
          · have h3 : (196608 : ℝ) < (t.2.2.2.2 : ℝ) := by exact_mod_cast hZhi.2.2
            show (3 / 16 : ℝ) < (q20ToR3 t.2.2) 2
            rw [show (q20ToR3 t.2.2) 2 = (t.2.2.2.2 : ℝ) / 1048576 from hMkR3_2 _ _ _]
            linarith only [h3]
        exact Set.disjoint_left.mpr (fun x hxH hxC => by
          have hx1 : (3 / 16 : ℝ) < x 2 := hSub hxH
          have hx2 : x 2 ≤ 3 / 16 := hxC.2.2.2.2.2.1
          linarith only [hx1, hx2])
      · have hSub : hull3 t ⊆ {w : R3 | w 2 < (-3 / 16 : ℝ)} := by
          refine convexHull_min ?_ (hConvLt 2 (-3 / 16 : ℝ))
          rintro w (rfl | rfl | rfl)
          · have h1 : (t.1.2.2 : ℝ) < -196608 := by exact_mod_cast hZlo.1
            show (q20ToR3 t.1) 2 < (-3 / 16 : ℝ)
            rw [show (q20ToR3 t.1) 2 = (t.1.2.2 : ℝ) / 1048576 from hMkR3_2 _ _ _]
            linarith only [h1]
          · have h2 : (t.2.1.2.2 : ℝ) < -196608 := by exact_mod_cast hZlo.2.1
            show (q20ToR3 t.2.1) 2 < (-3 / 16 : ℝ)
            rw [show (q20ToR3 t.2.1) 2 = (t.2.1.2.2 : ℝ) / 1048576 from hMkR3_2 _ _ _]
            linarith only [h2]
          · have h3 : (t.2.2.2.2 : ℝ) < -196608 := by exact_mod_cast hZlo.2.2
            show (q20ToR3 t.2.2) 2 < (-3 / 16 : ℝ)
            rw [show (q20ToR3 t.2.2) 2 = (t.2.2.2.2 : ℝ) / 1048576 from hMkR3_2 _ _ _]
            linarith only [h3]
        exact Set.disjoint_left.mpr (fun x hxH hxC => by
          have hx1 : x 2 < (-3 / 16 : ℝ) := hSub hxH
          have hx2 : (-3 / 16 : ℝ) ≤ x 2 := hxC.2.2.2.2.1
          linarith only [hx1, hx2])
      · have hSub : hull3 t ⊆ {w : R3 | (13 / 16 : ℝ) < w 0} := by
          refine convexHull_min ?_ (hConvGt 0 (13 / 16 : ℝ))
          rintro w (rfl | rfl | rfl)
          · have h1 : (851968 : ℝ) < (t.1.1 : ℝ) := by exact_mod_cast hXhi.1
            show (13 / 16 : ℝ) < (q20ToR3 t.1) 0
            rw [show (q20ToR3 t.1) 0 = (t.1.1 : ℝ) / 1048576 from hMkR3_0 _ _ _]
            linarith only [h1]
          · have h2 : (851968 : ℝ) < (t.2.1.1 : ℝ) := by exact_mod_cast hXhi.2.1
            show (13 / 16 : ℝ) < (q20ToR3 t.2.1) 0
            rw [show (q20ToR3 t.2.1) 0 = (t.2.1.1 : ℝ) / 1048576 from hMkR3_0 _ _ _]
            linarith only [h2]
          · have h3 : (851968 : ℝ) < (t.2.2.1 : ℝ) := by exact_mod_cast hXhi.2.2
            show (13 / 16 : ℝ) < (q20ToR3 t.2.2) 0
            rw [show (q20ToR3 t.2.2) 0 = (t.2.2.1 : ℝ) / 1048576 from hMkR3_0 _ _ _]
            linarith only [h3]
        exact Set.disjoint_left.mpr (fun x hxH hxC => by
          have hx1 : (13 / 16 : ℝ) < x 0 := hSub hxH
          have hx2 : x 0 ≤ 13 / 16 := hxC.2.1
          linarith only [hx1, hx2])
      · have hSub : hull3 t ⊆ {w : R3 | w 0 < (-13 / 16 : ℝ)} := by
          refine convexHull_min ?_ (hConvLt 0 (-13 / 16 : ℝ))
          rintro w (rfl | rfl | rfl)
          · have h1 : (t.1.1 : ℝ) < -851968 := by exact_mod_cast hXlo.1
            show (q20ToR3 t.1) 0 < (-13 / 16 : ℝ)
            rw [show (q20ToR3 t.1) 0 = (t.1.1 : ℝ) / 1048576 from hMkR3_0 _ _ _]
            linarith only [h1]
          · have h2 : (t.2.1.1 : ℝ) < -851968 := by exact_mod_cast hXlo.2.1
            show (q20ToR3 t.2.1) 0 < (-13 / 16 : ℝ)
            rw [show (q20ToR3 t.2.1) 0 = (t.2.1.1 : ℝ) / 1048576 from hMkR3_0 _ _ _]
            linarith only [h2]
          · have h3 : (t.2.2.1 : ℝ) < -851968 := by exact_mod_cast hXlo.2.2
            show (q20ToR3 t.2.2) 0 < (-13 / 16 : ℝ)
            rw [show (q20ToR3 t.2.2) 0 = (t.2.2.1 : ℝ) / 1048576 from hMkR3_0 _ _ _]
            linarith only [h3]
        exact Set.disjoint_left.mpr (fun x hxH hxC => by
          have hx1 : x 0 < (-13 / 16 : ℝ) := hSub hxH
          have hx2 : (-13 / 16 : ℝ) ≤ x 0 := hxC.1
          linarith only [hx1, hx2])
      · have hSub : hull3 t ⊆ {w : R3 | (13 / 16 : ℝ) < w 1} := by
          refine convexHull_min ?_ (hConvGt 1 (13 / 16 : ℝ))
          rintro w (rfl | rfl | rfl)
          · have h1 : (851968 : ℝ) < (t.1.2.1 : ℝ) := by exact_mod_cast hYhi.1
            show (13 / 16 : ℝ) < (q20ToR3 t.1) 1
            rw [show (q20ToR3 t.1) 1 = (t.1.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
            linarith only [h1]
          · have h2 : (851968 : ℝ) < (t.2.1.2.1 : ℝ) := by exact_mod_cast hYhi.2.1
            show (13 / 16 : ℝ) < (q20ToR3 t.2.1) 1
            rw [show (q20ToR3 t.2.1) 1 = (t.2.1.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
            linarith only [h2]
          · have h3 : (851968 : ℝ) < (t.2.2.2.1 : ℝ) := by exact_mod_cast hYhi.2.2
            show (13 / 16 : ℝ) < (q20ToR3 t.2.2) 1
            rw [show (q20ToR3 t.2.2) 1 = (t.2.2.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
            linarith only [h3]
        exact Set.disjoint_left.mpr (fun x hxH hxC => by
          have hx1 : (13 / 16 : ℝ) < x 1 := hSub hxH
          have hx2 : x 1 ≤ 13 / 16 := hxC.2.2.2.1
          linarith only [hx1, hx2])
      · have hSub : hull3 t ⊆ {w : R3 | w 1 < (-13 / 16 : ℝ)} := by
          refine convexHull_min ?_ (hConvLt 1 (-13 / 16 : ℝ))
          rintro w (rfl | rfl | rfl)
          · have h1 : (t.1.2.1 : ℝ) < -851968 := by exact_mod_cast hYlo.1
            show (q20ToR3 t.1) 1 < (-13 / 16 : ℝ)
            rw [show (q20ToR3 t.1) 1 = (t.1.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
            linarith only [h1]
          · have h2 : (t.2.1.2.1 : ℝ) < -851968 := by exact_mod_cast hYlo.2.1
            show (q20ToR3 t.2.1) 1 < (-13 / 16 : ℝ)
            rw [show (q20ToR3 t.2.1) 1 = (t.2.1.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
            linarith only [h2]
          · have h3 : (t.2.2.2.1 : ℝ) < -851968 := by exact_mod_cast hYlo.2.2
            show (q20ToR3 t.2.2) 1 < (-13 / 16 : ℝ)
            rw [show (q20ToR3 t.2.2) 1 = (t.2.2.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
            linarith only [h3]
        exact Set.disjoint_left.mpr (fun x hxH hxC => by
          have hx1 : x 1 < (-13 / 16 : ℝ) := hSub hxH
          have hx2 : (-13 / 16 : ℝ) ≤ x 1 := hxC.2.2.1
          linarith only [hx1, hx2])
      · have hSub : hull3 t ⊆ {w : R3 | (w 0) ^ 2 + (w 1) ^ 2 < (11 / 16 : ℝ) ^ 2} := by
          apply convexHull_min
          · rintro w (rfl | rfl | rfl)
            · have h1 : 256 * ((t.1.1 : ℝ) ^ 2 + (t.1.2.1 : ℝ) ^ 2) < 121 * (1048576 : ℝ) ^ 2 := by
                exact_mod_cast hRin.1
              show ((q20ToR3 t.1) 0) ^ 2 + ((q20ToR3 t.1) 1) ^ 2 < (11 / 16 : ℝ) ^ 2
              rw [show (q20ToR3 t.1) 0 = (t.1.1 : ℝ) / 1048576 from hMkR3_0 _ _ _,
                  show (q20ToR3 t.1) 1 = (t.1.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
              have hlt : (256 * ((t.1.1 : ℝ) ^ 2 + (t.1.2.1 : ℝ) ^ 2)) / (256 * (1048576 : ℝ) ^ 2) <
                  (121 * (1048576 : ℝ) ^ 2) / (256 * (1048576 : ℝ) ^ 2) :=
                div_lt_div_of_pos_right h1 (by positivity)
              have hEq : ((t.1.1 : ℝ) / 1048576) ^ 2 + ((t.1.2.1 : ℝ) / 1048576) ^ 2 =
                  (256 * ((t.1.1 : ℝ) ^ 2 + (t.1.2.1 : ℝ) ^ 2)) / (256 * (1048576 : ℝ) ^ 2) := by
                ring
              have hRhs : (11 / 16 : ℝ) ^ 2 =
                  (121 * (1048576 : ℝ) ^ 2) / (256 * (1048576 : ℝ) ^ 2) := by norm_num
              linarith only [hlt, hEq, hRhs]
            · have h2 : 256 * ((t.2.1.1 : ℝ) ^ 2 + (t.2.1.2.1 : ℝ) ^ 2) < 121 * (1048576 : ℝ) ^ 2 := by
                exact_mod_cast hRin.2.1
              show ((q20ToR3 t.2.1) 0) ^ 2 + ((q20ToR3 t.2.1) 1) ^ 2 < (11 / 16 : ℝ) ^ 2
              rw [show (q20ToR3 t.2.1) 0 = (t.2.1.1 : ℝ) / 1048576 from hMkR3_0 _ _ _,
                  show (q20ToR3 t.2.1) 1 = (t.2.1.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
              have hlt : (256 * ((t.2.1.1 : ℝ) ^ 2 + (t.2.1.2.1 : ℝ) ^ 2)) / (256 * (1048576 : ℝ) ^ 2) <
                  (121 * (1048576 : ℝ) ^ 2) / (256 * (1048576 : ℝ) ^ 2) :=
                div_lt_div_of_pos_right h2 (by positivity)
              have hEq : ((t.2.1.1 : ℝ) / 1048576) ^ 2 + ((t.2.1.2.1 : ℝ) / 1048576) ^ 2 =
                  (256 * ((t.2.1.1 : ℝ) ^ 2 + (t.2.1.2.1 : ℝ) ^ 2)) / (256 * (1048576 : ℝ) ^ 2) := by
                ring
              have hRhs : (11 / 16 : ℝ) ^ 2 =
                  (121 * (1048576 : ℝ) ^ 2) / (256 * (1048576 : ℝ) ^ 2) := by norm_num
              linarith only [hlt, hEq, hRhs]
            · have h3 : 256 * ((t.2.2.1 : ℝ) ^ 2 + (t.2.2.2.1 : ℝ) ^ 2) < 121 * (1048576 : ℝ) ^ 2 := by
                exact_mod_cast hRin.2.2
              show ((q20ToR3 t.2.2) 0) ^ 2 + ((q20ToR3 t.2.2) 1) ^ 2 < (11 / 16 : ℝ) ^ 2
              rw [show (q20ToR3 t.2.2) 0 = (t.2.2.1 : ℝ) / 1048576 from hMkR3_0 _ _ _,
                  show (q20ToR3 t.2.2) 1 = (t.2.2.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
              have hlt : (256 * ((t.2.2.1 : ℝ) ^ 2 + (t.2.2.2.1 : ℝ) ^ 2)) / (256 * (1048576 : ℝ) ^ 2) <
                  (121 * (1048576 : ℝ) ^ 2) / (256 * (1048576 : ℝ) ^ 2) :=
                div_lt_div_of_pos_right h3 (by positivity)
              have hEq : ((t.2.2.1 : ℝ) / 1048576) ^ 2 + ((t.2.2.2.1 : ℝ) / 1048576) ^ 2 =
                  (256 * ((t.2.2.1 : ℝ) ^ 2 + (t.2.2.2.1 : ℝ) ^ 2)) / (256 * (1048576 : ℝ) ^ 2) := by
                ring
              have hRhs : (11 / 16 : ℝ) ^ 2 =
                  (121 * (1048576 : ℝ) ^ 2) / (256 * (1048576 : ℝ) ^ 2) := by norm_num
              linarith only [hlt, hEq, hRhs]
          · rw [convex_iff_forall_pos]
            intro u hu v hv α β hα hβ hαβ
            show ((α • u + β • v) 0) ^ 2 + ((α • u + β • v) 1) ^ 2 < (11 / 16 : ℝ) ^ 2
            rw [hLin_apply, hLin_apply]
            have hu' : (u 0) ^ 2 + (u 1) ^ 2 < (11 / 16 : ℝ) ^ 2 := hu
            have hv' : (v 0) ^ 2 + (v 1) ^ 2 < (11 / 16 : ℝ) ^ 2 := hv
            have hβ_eq : β = 1 - α := by linarith only [hαβ]
            have hId : α * ((u 0) ^ 2 + (u 1) ^ 2) + β * ((v 0) ^ 2 + (v 1) ^ 2) -
                ((α * u 0 + β * v 0) ^ 2 + (α * u 1 + β * v 1) ^ 2) =
                α * β * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
              rw [hβ_eq]; ring
            have hNonneg : 0 ≤ α * β * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by positivity
            have h1 : α * ((u 0) ^ 2 + (u 1) ^ 2) < α * (11 / 16 : ℝ) ^ 2 :=
              mul_lt_mul_of_pos_left hu' hα
            have h2 : β * ((v 0) ^ 2 + (v 1) ^ 2) < β * (11 / 16 : ℝ) ^ 2 :=
              mul_lt_mul_of_pos_left hv' hβ
            have h3 : α * (11 / 16 : ℝ) ^ 2 + β * (11 / 16 : ℝ) ^ 2 = (11 / 16 : ℝ) ^ 2 := by
              linear_combination (11 / 16 : ℝ) ^ 2 * hαβ
            linarith only [hId, hNonneg, h1, h2, h3]
        exact Set.disjoint_left.mpr (fun x hxH hxC => by
          have hx1 : (x 0) ^ 2 + (x 1) ^ 2 < (11 / 16 : ℝ) ^ 2 := hSub hxH
          have hx2 : (11 / 16 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := hxC.2.2.2.2.2.2
          linarith only [hx1, hx2])
    have hV_mid : ∀ A : ℤ × ℤ × ℤ, q256ToR3 A = q20ToR3 (scaleZ3 4096 A) := by
      intro A
      ext c
      fin_cases c <;> simp [q256ToR3, q20ToR3, scaleZ3, BraidClosure.mkR3] <;> ring
    have hV_in : ∀ A B : ℤ × ℤ × ℤ,
        (1 - (4095 / 4096 : ℝ)) • q256ToR3 B + (4095 / 4096 : ℝ) • q256ToR3 A =
          q20ToR3 (addZ3 (scaleZ3 4095 A) B) := by
      intro A B
      ext c
      fin_cases c <;> simp [q256ToR3, q20ToR3, addZ3, scaleZ3, BraidClosure.mkR3] <;> ring
    have hV_out : ∀ A B : ℤ × ℤ × ℤ,
        (1 - (1 / 4096 : ℝ)) • q256ToR3 A + (1 / 4096 : ℝ) • q256ToR3 B =
          q20ToR3 (addZ3 (scaleZ3 4095 A) B) := by
      intro A B
      ext c
      fin_cases c <;> simp [q256ToR3, q20ToR3, addZ3, scaleZ3, BraidClosure.mkR3] <;> ring
    have hQlen : frame6BlueQ256.length = 112 := rfl
    have hVlen : frame6BlueVerts.length = 112 := by
      unfold frame6BlueVerts; rw [List.length_map]; exact hQlen
    have hVne : frame6BlueVerts.length ≠ 0 := by omega
    have hVertEq : ∀ (idx : ℕ) (h : idx < frame6BlueVerts.length),
        frame6BlueVerts[idx]'h = q256ToR3 (frame6BlueQ256.getD idx (0, 0, 0)) := by
      intro idx h
      have hQ : idx < frame6BlueQ256.length := by omega
      simp only [frame6BlueVerts, List.getElem_map, List.getD_eq_getElem _ _ hQ]
    have hPlEval : ∀ (t : ℝ) (q : ℤ) (idx : ℕ) (α : ℝ),
        Int.floor (t / 112) = q →
        Int.floor (t - 112 * (q : ℝ)) = (idx : ℤ) →
        (t - 112 * (q : ℝ)) - (idx : ℝ) = α →
        plCurve frame6BlueVerts t =
          (1 - α) • q256ToR3 (frame6BlueQ256.getD (idx % 112) (0, 0, 0)) +
            α • q256ToR3 (frame6BlueQ256.getD ((idx + 1) % 112) (0, 0, 0)) := by
      intro t q idx α hq hidx hα
      unfold plCurve
      rw [dite_eq_right_of_eq_false (eq_false hVne)]
      dsimp only
      simp only [hVertEq, hVlen]
      push_cast at hq hidx hα ⊢
      rw [hq, hidx, Int.toNat_natCast, hα]
    have hPolySub : plPolyImage frame6BlueVerts ⊆ ⋃ i : Fin 112, hull3 (edgeTri i.val) := by
      rintro x ⟨t, ht, rfl⟩
      have ht0 : 0 ≤ t := ht.1
      have ht112 : t < 112 := by rw [hVlen] at ht; exact ht.2
      have hfl_div : Int.floor (t / 112) = 0 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith only [ht0], by norm_num; linarith only [ht112]⟩
      set z : ℤ := Int.floor t
      have hz0 : 0 ≤ z := Int.floor_nonneg.mpr ht0
      have hz112 : z < 112 := Int.floor_lt.mpr (by norm_num; exact ht112)
      set idx : ℕ := z.toNat
      have hidx_z : (idx : ℤ) = z := Int.toNat_of_nonneg hz0
      have hidx_lt : idx < 112 := by omega
      have hfl_s : Int.floor (t - 112 * ((0 : ℤ) : ℝ)) = (idx : ℤ) := by
        simp only [Int.cast_zero, mul_zero, sub_zero, hidx_z]
        rfl
      have hα_eq : (t - 112 * ((0 : ℤ) : ℝ)) - (idx : ℝ) = t - (idx : ℝ) := by ring
      rw [hPlEval t 0 idx (t - (idx : ℝ)) hfl_div hfl_s hα_eq,
          Nat.mod_eq_of_lt hidx_lt, hV_mid, hV_mid]
      have hα0 : 0 ≤ t - (idx : ℝ) := by
        have h1 : (z : ℝ) ≤ t := Int.floor_le t
        have h2 : (idx : ℝ) = (z : ℝ) := by exact_mod_cast hidx_z
        linarith only [h1, h2]
      have hα1 : 0 ≤ 1 - (t - (idx : ℝ)) := by
        have h1 : t < (z : ℝ) + 1 := Int.lt_floor_add_one t
        have h2 : (idx : ℝ) = (z : ℝ) := by exact_mod_cast hidx_z
        linarith only [h1, h2]
      refine Set.mem_iUnion.mpr ⟨⟨idx, hidx_lt⟩, ?_⟩
      have hP_mem : q20ToR3 (edgeTri idx).1 ∈ hull3 (edgeTri idx) :=
        subset_convexHull ℝ _ (Set.mem_insert _ _)
      have hQ_mem : q20ToR3 (edgeTri idx).2.2 ∈ hull3 (edgeTri idx) :=
        subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      exact convex_convexHull ℝ _ hP_mem hQ_mem hα1 hα0 (by ring)
    have hCornerEq : ∀ k : Fin frame6BlueVerts.length,
        cornerTri frame6BlueVerts (1 / 4096 : ℝ) k = hull3 (cornerTriZ k.val) := by
      intro k
      rcases k with ⟨m, hm_vlen⟩
      have hm_lt : m < 112 := by omega
      change cornerTri frame6BlueVerts (1 / 4096 : ℝ) ⟨m, hm_vlen⟩ = hull3 (cornerTriZ m)
      have hIn : plCurve frame6BlueVerts ((m : ℝ) - (1 / 4096 : ℝ)) =
          q20ToR3 (cornerTriZ m).1 := by
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · rw [hm0]
          have hfl_div : Int.floor ((((0 : ℕ) : ℝ) - (1 / 4096 : ℝ)) / 112) = -1 :=
            Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
          have hfl_s : Int.floor ((((0 : ℕ) : ℝ) - (1 / 4096 : ℝ)) -
              112 * ((-1 : ℤ) : ℝ)) = (111 : ℤ) :=
            Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
          have hα_eq : ((((0 : ℕ) : ℝ) - (1 / 4096 : ℝ)) -
              112 * ((-1 : ℤ) : ℝ)) - ((111 : ℕ) : ℝ) = (4095 / 4096 : ℝ) := by norm_num
          rw [hPlEval _ (-1) 111 (4095 / 4096 : ℝ) hfl_div hfl_s hα_eq]
          have hm1 : 111 % 112 = (0 + 111) % 112 := rfl
          have hm2 : (111 + 1) % 112 = 0 := rfl
          rw [hm1, hm2, hV_in]
        · set r : ℕ := m - 1
          have hm_r : m = r + 1 := by omega
          have ht_eq : (m : ℝ) - (1 / 4096 : ℝ) = (r : ℝ) + (4095 / 4096 : ℝ) := by
            rw [hm_r]; push_cast; ring
          have hfl_div : Int.floor (((m : ℝ) - (1 / 4096 : ℝ)) / 112) = 0 := by
            rw [ht_eq]
            have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
            have hr_le : (r : ℝ) ≤ 110 := by exact_mod_cast (show r ≤ 110 by omega)
            exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [hr_nonneg],
                                        by push_cast; linarith only [hr_le]⟩
          have hfl_s : Int.floor (((m : ℝ) - (1 / 4096 : ℝ)) - 112 * ((0 : ℤ) : ℝ)) = (r : ℤ) := by
            simp only [Int.cast_zero, mul_zero, sub_zero, ht_eq]
            exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith only, by push_cast; linarith only⟩
          have hα_eq : (((m : ℝ) - (1 / 4096 : ℝ)) - 112 * ((0 : ℤ) : ℝ)) - (r : ℝ) =
              (4095 / 4096 : ℝ) := by
            rw [ht_eq]; ring
          rw [hPlEval _ 0 r (4095 / 4096 : ℝ) hfl_div hfl_s hα_eq]
          have hm1 : r % 112 = (m + 111) % 112 := by omega
          have hm2 : (r + 1) % 112 = m := by omega
          rw [hm1, hm2, hV_in]
      have hMid : frame6BlueVerts[m]'hm_vlen = q20ToR3 (cornerTriZ m).2.1 := by
        rw [hVertEq, hV_mid]
      have hOut : plCurve frame6BlueVerts ((m : ℝ) + (1 / 4096 : ℝ)) =
          q20ToR3 (cornerTriZ m).2.2 := by
        have hfl_div : Int.floor (((m : ℝ) + (1 / 4096 : ℝ)) / 112) = 0 := by
          have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hm_le : (m : ℝ) ≤ 111 := by exact_mod_cast (show m ≤ 111 by omega)
          exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [hm_nonneg],
                                      by push_cast; linarith only [hm_le]⟩
        have hfl_s : Int.floor (((m : ℝ) + (1 / 4096 : ℝ)) - 112 * ((0 : ℤ) : ℝ)) = (m : ℤ) := by
          simp only [Int.cast_zero, mul_zero, sub_zero]
          exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith only, by push_cast; linarith only⟩
        have hα_eq : (((m : ℝ) + (1 / 4096 : ℝ)) - 112 * ((0 : ℤ) : ℝ)) - (m : ℝ) =
            (1 / 4096 : ℝ) := by ring
        rw [hPlEval _ 0 m (1 / 4096 : ℝ) hfl_div hfl_s hα_eq,
            Nat.mod_eq_of_lt hm_lt, hV_out]
      unfold cornerTri
      dsimp only
      rw [hIn, hMid, hOut]
    have hIdxTau2 : ∀ i : Fin 112,
        Disjoint (hull3 (edgeTri i.val)) CylTau2 ∧
        Disjoint (hull3 (cornerTriZ i.val)) CylTau2 := by
      intro i
      have hi_mem : i.val ∈ List.range 112 := List.mem_range.mpr i.isLt
      have h_i := (List.all_eq_true.mp hTau2Ok) i.val hi_mem
      simp only [Bool.and_eq_true] at h_i
      exact ⟨hTau2Sound _ h_i.1, hTau2Sound _ h_i.2⟩
    have hEnvSub : Set.range B_init.curve ⊆
        plPolyImage frame6BlueVerts ∪ ⋃ k : Fin frame6BlueVerts.length,
          cornerTri frame6BlueVerts (1 / 4096 : ℝ) k := by
      rw [hB6]
      exact hEnv frame6BlueVerts (1 / 4096 : ℝ) (by omega) (by norm_num) (by norm_num)
    have hTGSub : rbgTorus3 ∪ BoxG6 ⊆ rbgInitAvoid3 ∪ rInTorus3 ∪ meridianCorridor3 := by
      intro x hx
      rcases hx with hxT | hxG
      · exact Or.inl (Or.inl (Or.inl hxT))
      · exact Or.inr (Or.inr
          ⟨by linarith only [hxG.1],
           by linarith only [hxG.2.1],
           by linarith only [hxG.2.2.1],
           by linarith only [hxG.2.2.2.1],
           by linarith only [hxG.2.2.2.2.1],
           by linarith only [hxG.2.2.2.2.2]⟩)
    have hDisjTG : Disjoint (Set.range B_init.curve) (rbgTorus3 ∪ BoxG6) :=
      Disjoint.mono hEnvSub hTGSub
        (Disjoint.union_left hBlueAvoid.1 (Set.disjoint_iUnion_left.mpr hBlueAvoid.2))
    have hDisjTau2 : Disjoint (Set.range B_init.curve) CylTau2 := by
      refine Disjoint.mono_left hEnvSub (Disjoint.union_left ?_ ?_)
      · exact Disjoint.mono_left hPolySub
          (Set.disjoint_iUnion_left.mpr (fun i => (hIdxTau2 i).1))
      · refine Set.disjoint_iUnion_left.mpr (fun k => ?_)
        rw [hCornerEq k]
        exact (hIdxTau2 ⟨k.val, by omega⟩).2
    exact Disjoint.union_right hDisjTG hDisjTau2
  have hPillar3 : ∀ θ ∈ Set.Icc (Real.pi / 112) (2 * Real.pi - Real.pi / 112),
      B_init.curve θ ∉ BetaLo ∪ BetaHi := by
    have hSmoothAbsBounds : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        |u| ≤ smoothAbs (1 / 4096 : ℝ) u ∧ smoothAbs (1 / 4096 : ℝ) u ≤ 1 / 2 := by
      have hUnit : ∀ w : ℝ, |w| ≤ 2048 → |w| ≤ smoothAbsUnit w ∧ smoothAbsUnit w ≤ 2048 := by
        intro w hw
        let g : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
        have hg_cont : Continuous g := by
          dsimp only [g, symmStep]
          exact ((continuous_const.mul
            (((Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const 2)).add
              continuous_const).sub
              (Real.smoothTransition.continuous.comp
                (continuous_const.sub ((continuous_id.add continuous_const).div_const 2)))
              |>.div_const 2)).sub continuous_const)
        have hg_int : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b :=
          fun a b => hg_cont.intervalIntegrable a b
        have hg_bounds : ∀ σ : ℝ, -1 ≤ g σ ∧ g σ ≤ 1 := by
          intro σ
          dsimp only [g, symmStep]
          set arg := (σ + 1) / 2
          have h1 := Real.smoothTransition.nonneg arg
          have h2 := Real.smoothTransition.le_one arg
          have h3 := Real.smoothTransition.nonneg (1 - arg)
          have h4 := Real.smoothTransition.le_one (1 - arg)
          exact ⟨by linarith only [h1, h4], by linarith only [h2, h3]⟩
        have hg_neg1 : ∀ σ : ℝ, σ ≤ -1 → g σ = -1 := by
          intro σ hσ
          dsimp only [g, symmStep]
          have h1 : Real.smoothTransition ((σ + 1) / 2) = 0 :=
            Real.smoothTransition.zero_of_nonpos (by linarith only [hσ])
          have h2 : Real.smoothTransition (1 - (σ + 1) / 2) = 1 :=
            Real.smoothTransition.one_of_one_le (by linarith only [hσ])
          rw [h1, h2]
          norm_num
        have hg_pos1 : ∀ σ : ℝ, 1 ≤ σ → g σ = 1 := by
          intro σ hσ
          dsimp only [g, symmStep]
          have h1 : Real.smoothTransition ((σ + 1) / 2) = 1 :=
            Real.smoothTransition.one_of_one_le (by linarith only [hσ])
          have h2 : Real.smoothTransition (1 - (σ + 1) / 2) = 0 :=
            Real.smoothTransition.zero_of_nonpos (by linarith only [hσ])
          rw [h1, h2]
          norm_num
        have hg_odd : ∀ σ : ℝ, g (-σ) = -g σ := by
          intro σ
          dsimp only [g, symmStep]
          have harg1 : (-σ + 1) / 2 = 1 - (σ + 1) / 2 := by ring
          rw [harg1, sub_sub_cancel]
          ring
        have hg_zero : intervalIntegral g (-1) 1 MeasureTheory.volume = 0 := by
          have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := (1 : ℝ)) g
          have hneg_fn : (fun x : ℝ => g (-x)) = (fun x : ℝ => -g x) := funext hg_odd
          rw [hneg_fn, intervalIntegral.integral_neg] at hcomp
          norm_num at hcomp
          linarith only [hcomp]
        by_cases hw_lo : w ≤ -1
        · have h_eq : smoothAbsUnit w = -w := by
            unfold smoothAbsUnit
            change 1 + intervalIntegral g (-1) w MeasureTheory.volume = -w
            rw [intervalIntegral.integral_symm w (-1)]
            have hcongr : intervalIntegral g w (-1) MeasureTheory.volume =
                intervalIntegral (fun _ : ℝ => (-1 : ℝ)) w (-1) MeasureTheory.volume := by
              refine intervalIntegral.integral_congr (fun σ hσ => ?_)
              rw [Set.uIcc_of_le hw_lo] at hσ
              exact hg_neg1 σ hσ.2
            rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
            ring
          have habs : |w| = -w := abs_of_neg (by linarith only [hw_lo])
          exact ⟨by linarith only [h_eq, habs], by linarith only [h_eq, habs, hw]⟩
        · by_cases hw_hi : 1 ≤ w
          · have h_eq : smoothAbsUnit w = w := by
              unfold smoothAbsUnit
              change 1 + intervalIntegral g (-1) w MeasureTheory.volume = w
              rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int (-1) 1) (hg_int 1 w),
                  hg_zero, zero_add]
              have hcongr : intervalIntegral g 1 w MeasureTheory.volume =
                  intervalIntegral (fun _ : ℝ => (1 : ℝ)) 1 w MeasureTheory.volume := by
                refine intervalIntegral.integral_congr (fun σ hσ => ?_)
                rw [Set.uIcc_of_le hw_hi] at hσ
                exact hg_pos1 σ hσ.1
              rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
              ring
            have habs : |w| = w := abs_of_pos (by linarith only [hw_hi])
            exact ⟨by linarith only [h_eq, habs], by linarith only [h_eq, habs, hw]⟩
          · have hw1 : -1 ≤ w := by linarith only [hw_lo]
            have hw2 : w ≤ 1 := by linarith only [hw_hi]
            have h_ge_neg : -w - 1 ≤ intervalIntegral g (-1) w MeasureTheory.volume := by
              have hm := intervalIntegral.integral_mono_on hw1 intervalIntegrable_const (hg_int (-1) w)
                (fun σ _ => (hg_bounds σ).1)
              rw [intervalIntegral.integral_const, smul_eq_mul] at hm
              linarith only [hm]
            have h_le_pos : intervalIntegral g (-1) w MeasureTheory.volume ≤ w + 1 := by
              have hm := intervalIntegral.integral_mono_on hw1 (hg_int (-1) w) intervalIntegrable_const
                (fun σ _ => (hg_bounds σ).2)
              rw [intervalIntegral.integral_const, smul_eq_mul] at hm
              linarith only [hm]
            have h_w_to_1 : intervalIntegral g w 1 MeasureTheory.volume ≤ 1 - w := by
              have hm := intervalIntegral.integral_mono_on hw2 (hg_int w 1) intervalIntegrable_const
                (fun σ _ => (hg_bounds σ).2)
              rw [intervalIntegral.integral_const, smul_eq_mul] at hm
              linarith only [hm]
            have h_adj := intervalIntegral.integral_add_adjacent_intervals (hg_int (-1) w) (hg_int w 1)
            rw [hg_zero] at h_adj
            have h_ge_pos : w - 1 ≤ intervalIntegral g (-1) w MeasureTheory.volume := by
              linarith only [h_adj, h_w_to_1]
            unfold smoothAbsUnit
            change |w| ≤ 1 + intervalIntegral g (-1) w MeasureTheory.volume ∧
              1 + intervalIntegral g (-1) w MeasureTheory.volume ≤ 2048
            exact ⟨abs_le.mpr ⟨by linarith only [h_ge_neg], by linarith only [h_ge_pos]⟩,
                   by linarith only [h_le_pos, hw2]⟩
      intro u hu
      have hw_abs : |u / (1 / 4096 : ℝ)| = 4096 * |u| := by
        rw [show u / (1 / 4096 : ℝ) = 4096 * u by ring,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4096)]
      have hw_le : |u / (1 / 4096 : ℝ)| ≤ 2048 := by
        have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hu.1], hu.2⟩
        linarith only [hw_abs, hu_abs]
      obtain ⟨h1, h2⟩ := hUnit (u / (1 / 4096 : ℝ)) hw_le
      unfold smoothAbs
      simp only [show ¬ ((1 / 4096 : ℝ) ≤ 0) by norm_num, ↓reduceIte]
      exact ⟨by linarith only [hw_abs, h1], by linarith only [h2]⟩
    let addZ3 : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) :=
      fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
    let scaleZ3 : ℤ → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) :=
      fun c a => (c * a.1, c * a.2.1, c * a.2.2)
    let q512ToR3 : (ℤ × ℤ × ℤ) → R3 :=
      fun p => BraidClosure.mkR3 ((p.1 : ℝ) / 512) ((p.2.1 : ℝ) / 512) ((p.2.2 : ℝ) / 512)
    let midTriZ : ℕ → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) := fun idx =>
      let qp := frame6BlueQ256.getD ((idx + 111) % 112) (0, 0, 0)
      let qk := frame6BlueQ256.getD idx (0, 0, 0)
      let qn := frame6BlueQ256.getD ((idx + 1) % 112) (0, 0, 0)
      (addZ3 qp qk, scaleZ3 2 qk, addZ3 qk qn)
    let sepLo : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → Bool := fun t =>
      let p1 := t.1; let p2 := t.2.1; let p3 := t.2.2
      decide (p1.1 < 366 ∧ p2.1 < 366 ∧ p3.1 < 366) ||
      decide (400 < p1.1 ∧ 400 < p2.1 ∧ 400 < p3.1) ||
      decide (p1.2.1 < -2 ∧ p2.2.1 < -2 ∧ p3.2.1 < -2) ||
      decide (34 < p1.2.1 ∧ 34 < p2.2.1 ∧ 34 < p3.2.1) ||
      decide (p1.2.2 < 12 ∧ p2.2.2 < 12 ∧ p3.2.2 < 12) ||
      decide (144 < p1.2.2 ∧ 144 < p2.2.2 ∧ 144 < p3.2.2)
    let sepHi : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → Bool := fun t =>
      let p1 := t.1; let p2 := t.2.1; let p3 := t.2.2
      decide (p1.1 < 366 ∧ p2.1 < 366 ∧ p3.1 < 366) ||
      decide (400 < p1.1 ∧ 400 < p2.1 ∧ 400 < p3.1) ||
      decide (p1.2.1 < 30 ∧ p2.2.1 < 30 ∧ p3.2.1 < 30) ||
      decide (34 < p1.2.1 ∧ 34 < p2.2.1 ∧ 34 < p3.2.1) ||
      decide (p1.2.2 < 144 ∧ p2.2.2 < 144 ∧ p3.2.2 < 144) ||
      decide (180 < p1.2.2 ∧ 180 < p2.2.2 ∧ 180 < p3.2.2)
    have hMidOk : ((List.range 111).all (fun m =>
        let t := midTriZ (m + 1)
        sepLo t && sepHi t)) = true := by
      dsimp only [midTriZ, sepLo, sepHi, addZ3, scaleZ3]
      decide
    have hBaryLt : ∀ (w₁ w₂ w₃ : ℝ) (P₁ P₂ P₃ : R3) (c : Fin 3) (B : ℝ),
        0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₁ + w₂ + w₃ = 1 →
        P₁ c < B → P₂ c < B → P₃ c < B →
        (w₁ • P₁ + w₂ • P₂ + w₃ • P₃) c < B := by
      intro w₁ w₂ w₃ P₁ P₂ P₃ c B hw1 hw2 hw3 hwsum h1 h2 h3
      have hEval : (w₁ • P₁ + w₂ • P₂ + w₃ • P₃) c = w₁ * P₁ c + w₂ * P₂ c + w₃ * P₃ c := by
        simp [PiLp.add_apply, PiLp.smul_apply]
      rw [hEval]
      set M : ℝ := max (P₁ c) (max (P₂ c) (P₃ c))
      have hM_lt : M < B := max_lt h1 (max_lt h2 h3)
      have hm1 : w₁ * P₁ c ≤ w₁ * M := mul_le_mul_of_nonneg_left (le_max_left _ _) hw1
      have hm2 : w₂ * P₂ c ≤ w₂ * M :=
        mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_right _ _)) hw2
      have hm3 : w₃ * P₃ c ≤ w₃ * M :=
        mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _)) hw3
      have hsumM : w₁ * M + w₂ * M + w₃ * M = M := by linear_combination M * hwsum
      linarith only [hM_lt, hm1, hm2, hm3, hsumM]
    have hBaryGt : ∀ (w₁ w₂ w₃ : ℝ) (P₁ P₂ P₃ : R3) (c : Fin 3) (B : ℝ),
        0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₁ + w₂ + w₃ = 1 →
        B < P₁ c → B < P₂ c → B < P₃ c →
        B < (w₁ • P₁ + w₂ • P₂ + w₃ • P₃) c := by
      intro w₁ w₂ w₃ P₁ P₂ P₃ c B hw1 hw2 hw3 hwsum h1 h2 h3
      have hEval : (w₁ • P₁ + w₂ • P₂ + w₃ • P₃) c = w₁ * P₁ c + w₂ * P₂ c + w₃ * P₃ c := by
        simp [PiLp.add_apply, PiLp.smul_apply]
      rw [hEval]
      set m : ℝ := min (P₁ c) (min (P₂ c) (P₃ c))
      have hm_gt : B < m := lt_min h1 (lt_min h2 h3)
      have hm1 : w₁ * m ≤ w₁ * P₁ c := mul_le_mul_of_nonneg_left (min_le_left _ _) hw1
      have hm2 : w₂ * m ≤ w₂ * P₂ c :=
        mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_left _ _)) hw2
      have hm3 : w₃ * m ≤ w₃ * P₃ c :=
        mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_right _ _)) hw3
      have hsumm : w₁ * m + w₂ * m + w₃ * m = m := by linear_combination m * hwsum
      linarith only [hm_gt, hm1, hm2, hm3, hsumm]
    have hSepLoSound : ∀ (t : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) (w₁ w₂ w₃ : ℝ),
        sepLo t = true →
        0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₁ + w₂ + w₃ = 1 →
        (w₁ • q512ToR3 t.1 + w₂ • q512ToR3 t.2.1 + w₃ • q512ToR3 t.2.2) ∉ BetaLo := by
      intro t w₁ w₂ w₃ hsep hw1 hw2 hw3 hwsum hmem
      dsimp only [sepLo] at hsep
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hsep
      rcases hsep with ((((hXlo | hXhi) | hYlo) | hYhi) | hZlo) | hZhi
      · have hlt := hBaryLt w₁ w₂ w₃ (q512ToR3 t.1) (q512ToR3 t.2.1) (q512ToR3 t.2.2)
          0 (183 / 256 : ℝ) hw1 hw2 hw3 hwsum
          (by rw [show (q512ToR3 t.1) 0 = (t.1.1 : ℝ) / 512 from hMkR3_0 _ _ _]
              have h1 : (t.1.1 : ℝ) < 366 := by exact_mod_cast hXlo.1
              linarith only [h1])
          (by rw [show (q512ToR3 t.2.1) 0 = (t.2.1.1 : ℝ) / 512 from hMkR3_0 _ _ _]
              have h2 : (t.2.1.1 : ℝ) < 366 := by exact_mod_cast hXlo.2.1
              linarith only [h2])
          (by rw [show (q512ToR3 t.2.2) 0 = (t.2.2.1 : ℝ) / 512 from hMkR3_0 _ _ _]
              have h3 : (t.2.2.1 : ℝ) < 366 := by exact_mod_cast hXlo.2.2
              linarith only [h3])
        have hge : (183 / 256 : ℝ) ≤ (w₁ • q512ToR3 t.1 + w₂ • q512ToR3 t.2.1 + w₃ • q512ToR3 t.2.2) 0 :=
          hmem.1
        linarith only [hlt, hge]
      · have hgt := hBaryGt w₁ w₂ w₃ (q512ToR3 t.1) (q512ToR3 t.2.1) (q512ToR3 t.2.2)
          0 (200 / 256 : ℝ) hw1 hw2 hw3 hwsum
          (by rw [show (q512ToR3 t.1) 0 = (t.1.1 : ℝ) / 512 from hMkR3_0 _ _ _]
              have h1 : (400 : ℝ) < (t.1.1 : ℝ) := by exact_mod_cast hXhi.1
              linarith only [h1])
          (by rw [show (q512ToR3 t.2.1) 0 = (t.2.1.1 : ℝ) / 512 from hMkR3_0 _ _ _]
              have h2 : (400 : ℝ) < (t.2.1.1 : ℝ) := by exact_mod_cast hXhi.2.1
              linarith only [h2])
          (by rw [show (q512ToR3 t.2.2) 0 = (t.2.2.1 : ℝ) / 512 from hMkR3_0 _ _ _]
              have h3 : (400 : ℝ) < (t.2.2.1 : ℝ) := by exact_mod_cast hXhi.2.2
              linarith only [h3])
        have hle : (w₁ • q512ToR3 t.1 + w₂ • q512ToR3 t.2.1 + w₃ • q512ToR3 t.2.2) 0 ≤ 200 / 256 :=
          hmem.2.1
        linarith only [hgt, hle]
      · have hlt := hBaryLt w₁ w₂ w₃ (q512ToR3 t.1) (q512ToR3 t.2.1) (q512ToR3 t.2.2)
          1 (-1 / 256 : ℝ) hw1 hw2 hw3 hwsum
          (by rw [show (q512ToR3 t.1) 1 = (t.1.2.1 : ℝ) / 512 from hMkR3_1 _ _ _]
              have h1 : (t.1.2.1 : ℝ) < -2 := by exact_mod_cast hYlo.1
              linarith only [h1])
          (by rw [show (q512ToR3 t.2.1) 1 = (t.2.1.2.1 : ℝ) / 512 from hMkR3_1 _ _ _]
              have h2 : (t.2.1.2.1 : ℝ) < -2 := by exact_mod_cast hYlo.2.1
              linarith only [h2])
          (by rw [show (q512ToR3 t.2.2) 1 = (t.2.2.2.1 : ℝ) / 512 from hMkR3_1 _ _ _]
              have h3 : (t.2.2.2.1 : ℝ) < -2 := by exact_mod_cast hYlo.2.2
              linarith only [h3])
        have hge : (-1 / 256 : ℝ) ≤ (w₁ • q512ToR3 t.1 + w₂ • q512ToR3 t.2.1 + w₃ • q512ToR3 t.2.2) 1 :=
          hmem.2.2.1
        linarith only [hlt, hge]
      · have hgt := hBaryGt w₁ w₂ w₃ (q512ToR3 t.1) (q512ToR3 t.2.1) (q512ToR3 t.2.2)
          1 (17 / 256 : ℝ) hw1 hw2 hw3 hwsum
          (by rw [show (q512ToR3 t.1) 1 = (t.1.2.1 : ℝ) / 512 from hMkR3_1 _ _ _]
              have h1 : (34 : ℝ) < (t.1.2.1 : ℝ) := by exact_mod_cast hYhi.1
              linarith only [h1])
          (by rw [show (q512ToR3 t.2.1) 1 = (t.2.1.2.1 : ℝ) / 512 from hMkR3_1 _ _ _]
              have h2 : (34 : ℝ) < (t.2.1.2.1 : ℝ) := by exact_mod_cast hYhi.2.1
              linarith only [h2])
          (by rw [show (q512ToR3 t.2.2) 1 = (t.2.2.2.1 : ℝ) / 512 from hMkR3_1 _ _ _]
              have h3 : (34 : ℝ) < (t.2.2.2.1 : ℝ) := by exact_mod_cast hYhi.2.2
              linarith only [h3])
        have hle : (w₁ • q512ToR3 t.1 + w₂ • q512ToR3 t.2.1 + w₃ • q512ToR3 t.2.2) 1 ≤ 17 / 256 :=
          hmem.2.2.2.1
        linarith only [hgt, hle]
      · have hlt := hBaryLt w₁ w₂ w₃ (q512ToR3 t.1) (q512ToR3 t.2.1) (q512ToR3 t.2.2)
          2 (6 / 256 : ℝ) hw1 hw2 hw3 hwsum
          (by rw [show (q512ToR3 t.1) 2 = (t.1.2.2 : ℝ) / 512 from hMkR3_2 _ _ _]
              have h1 : (t.1.2.2 : ℝ) < 12 := by exact_mod_cast hZlo.1
              linarith only [h1])
          (by rw [show (q512ToR3 t.2.1) 2 = (t.2.1.2.2 : ℝ) / 512 from hMkR3_2 _ _ _]
              have h2 : (t.2.1.2.2 : ℝ) < 12 := by exact_mod_cast hZlo.2.1
              linarith only [h2])
          (by rw [show (q512ToR3 t.2.2) 2 = (t.2.2.2.2 : ℝ) / 512 from hMkR3_2 _ _ _]
              have h3 : (t.2.2.2.2 : ℝ) < 12 := by exact_mod_cast hZlo.2.2
              linarith only [h3])
        have hge : (6 / 256 : ℝ) ≤ (w₁ • q512ToR3 t.1 + w₂ • q512ToR3 t.2.1 + w₃ • q512ToR3 t.2.2) 2 :=
          hmem.2.2.2.2.1
        linarith only [hlt, hge]
      · have hgt := hBaryGt w₁ w₂ w₃ (q512ToR3 t.1) (q512ToR3 t.2.1) (q512ToR3 t.2.2)
          2 (72 / 256 : ℝ) hw1 hw2 hw3 hwsum
          (by rw [show (q512ToR3 t.1) 2 = (t.1.2.2 : ℝ) / 512 from hMkR3_2 _ _ _]
              have h1 : (144 : ℝ) < (t.1.2.2 : ℝ) := by exact_mod_cast hZhi.1
              linarith only [h1])
          (by rw [show (q512ToR3 t.2.1) 2 = (t.2.1.2.2 : ℝ) / 512 from hMkR3_2 _ _ _]
              have h2 : (144 : ℝ) < (t.2.1.2.2 : ℝ) := by exact_mod_cast hZhi.2.1
              linarith only [h2])
          (by rw [show (q512ToR3 t.2.2) 2 = (t.2.2.2.2 : ℝ) / 512 from hMkR3_2 _ _ _]
              have h3 : (144 : ℝ) < (t.2.2.2.2 : ℝ) := by exact_mod_cast hZhi.2.2
              linarith only [h3])
        have hle : (w₁ • q512ToR3 t.1 + w₂ • q512ToR3 t.2.1 + w₃ • q512ToR3 t.2.2) 2 ≤ 72 / 256 :=
          hmem.2.2.2.2.2
        linarith only [hgt, hle]
    have hSepHiSound : ∀ (t : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) (w₁ w₂ w₃ : ℝ),
        sepHi t = true →
        0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₁ + w₂ + w₃ = 1 →
        (w₁ • q512ToR3 t.1 + w₂ • q512ToR3 t.2.1 + w₃ • q512ToR3 t.2.2) ∉ BetaHi := by
      intro t w₁ w₂ w₃ hsep hw1 hw2 hw3 hwsum hmem
      dsimp only [sepHi] at hsep
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hsep
      rcases hsep with ((((hXlo | hXhi) | hYlo) | hYhi) | hZlo) | hZhi
      · have hlt := hBaryLt w₁ w₂ w₃ (q512ToR3 t.1) (q512ToR3 t.2.1) (q512ToR3 t.2.2)
          0 (183 / 256 : ℝ) hw1 hw2 hw3 hwsum
          (by rw [show (q512ToR3 t.1) 0 = (t.1.1 : ℝ) / 512 from hMkR3_0 _ _ _]
              have h1 : (t.1.1 : ℝ) < 366 := by exact_mod_cast hXlo.1
              linarith only [h1])
          (by rw [show (q512ToR3 t.2.1) 0 = (t.2.1.1 : ℝ) / 512 from hMkR3_0 _ _ _]
              have h2 : (t.2.1.1 : ℝ) < 366 := by exact_mod_cast hXlo.2.1
              linarith only [h2])
          (by rw [show (q512ToR3 t.2.2) 0 = (t.2.2.1 : ℝ) / 512 from hMkR3_0 _ _ _]
              have h3 : (t.2.2.1 : ℝ) < 366 := by exact_mod_cast hXlo.2.2
              linarith only [h3])
        have hge : (183 / 256 : ℝ) ≤ (w₁ • q512ToR3 t.1 + w₂ • q512ToR3 t.2.1 + w₃ • q512ToR3 t.2.2) 0 :=
          hmem.1
        linarith only [hlt, hge]
      · have hgt := hBaryGt w₁ w₂ w₃ (q512ToR3 t.1) (q512ToR3 t.2.1) (q512ToR3 t.2.2)
          0 (200 / 256 : ℝ) hw1 hw2 hw3 hwsum
          (by rw [show (q512ToR3 t.1) 0 = (t.1.1 : ℝ) / 512 from hMkR3_0 _ _ _]
              have h1 : (400 : ℝ) < (t.1.1 : ℝ) := by exact_mod_cast hXhi.1
              linarith only [h1])
          (by rw [show (q512ToR3 t.2.1) 0 = (t.2.1.1 : ℝ) / 512 from hMkR3_0 _ _ _]
              have h2 : (400 : ℝ) < (t.2.1.1 : ℝ) := by exact_mod_cast hXhi.2.1
              linarith only [h2])
          (by rw [show (q512ToR3 t.2.2) 0 = (t.2.2.1 : ℝ) / 512 from hMkR3_0 _ _ _]
              have h3 : (400 : ℝ) < (t.2.2.1 : ℝ) := by exact_mod_cast hXhi.2.2
              linarith only [h3])
        have hle : (w₁ • q512ToR3 t.1 + w₂ • q512ToR3 t.2.1 + w₃ • q512ToR3 t.2.2) 0 ≤ 200 / 256 :=
          hmem.2.1
        linarith only [hgt, hle]
      · have hlt := hBaryLt w₁ w₂ w₃ (q512ToR3 t.1) (q512ToR3 t.2.1) (q512ToR3 t.2.2)
          1 (15 / 256 : ℝ) hw1 hw2 hw3 hwsum
          (by rw [show (q512ToR3 t.1) 1 = (t.1.2.1 : ℝ) / 512 from hMkR3_1 _ _ _]
              have h1 : (t.1.2.1 : ℝ) < 30 := by exact_mod_cast hYlo.1
              linarith only [h1])
          (by rw [show (q512ToR3 t.2.1) 1 = (t.2.1.2.1 : ℝ) / 512 from hMkR3_1 _ _ _]
              have h2 : (t.2.1.2.1 : ℝ) < 30 := by exact_mod_cast hYlo.2.1
              linarith only [h2])
          (by rw [show (q512ToR3 t.2.2) 1 = (t.2.2.2.1 : ℝ) / 512 from hMkR3_1 _ _ _]
              have h3 : (t.2.2.2.1 : ℝ) < 30 := by exact_mod_cast hYlo.2.2
              linarith only [h3])
        have hge : (15 / 256 : ℝ) ≤ (w₁ • q512ToR3 t.1 + w₂ • q512ToR3 t.2.1 + w₃ • q512ToR3 t.2.2) 1 :=
          hmem.2.2.1
        linarith only [hlt, hge]
      · have hgt := hBaryGt w₁ w₂ w₃ (q512ToR3 t.1) (q512ToR3 t.2.1) (q512ToR3 t.2.2)
          1 (17 / 256 : ℝ) hw1 hw2 hw3 hwsum
          (by rw [show (q512ToR3 t.1) 1 = (t.1.2.1 : ℝ) / 512 from hMkR3_1 _ _ _]
              have h1 : (34 : ℝ) < (t.1.2.1 : ℝ) := by exact_mod_cast hYhi.1
              linarith only [h1])
          (by rw [show (q512ToR3 t.2.1) 1 = (t.2.1.2.1 : ℝ) / 512 from hMkR3_1 _ _ _]
              have h2 : (34 : ℝ) < (t.2.1.2.1 : ℝ) := by exact_mod_cast hYhi.2.1
              linarith only [h2])
          (by rw [show (q512ToR3 t.2.2) 1 = (t.2.2.2.1 : ℝ) / 512 from hMkR3_1 _ _ _]
              have h3 : (34 : ℝ) < (t.2.2.2.1 : ℝ) := by exact_mod_cast hYhi.2.2
              linarith only [h3])
        have hle : (w₁ • q512ToR3 t.1 + w₂ • q512ToR3 t.2.1 + w₃ • q512ToR3 t.2.2) 1 ≤ 17 / 256 :=
          hmem.2.2.2.1
        linarith only [hgt, hle]
      · have hlt := hBaryLt w₁ w₂ w₃ (q512ToR3 t.1) (q512ToR3 t.2.1) (q512ToR3 t.2.2)
          2 (72 / 256 : ℝ) hw1 hw2 hw3 hwsum
          (by rw [show (q512ToR3 t.1) 2 = (t.1.2.2 : ℝ) / 512 from hMkR3_2 _ _ _]
              have h1 : (t.1.2.2 : ℝ) < 144 := by exact_mod_cast hZlo.1
              linarith only [h1])
          (by rw [show (q512ToR3 t.2.1) 2 = (t.2.1.2.2 : ℝ) / 512 from hMkR3_2 _ _ _]
              have h2 : (t.2.1.2.2 : ℝ) < 144 := by exact_mod_cast hZlo.2.1
              linarith only [h2])
          (by rw [show (q512ToR3 t.2.2) 2 = (t.2.2.2.2 : ℝ) / 512 from hMkR3_2 _ _ _]
              have h3 : (t.2.2.2.2 : ℝ) < 144 := by exact_mod_cast hZlo.2.2
              linarith only [h3])
        have hge : (72 / 256 : ℝ) ≤ (w₁ • q512ToR3 t.1 + w₂ • q512ToR3 t.2.1 + w₃ • q512ToR3 t.2.2) 2 :=
          hmem.2.2.2.2.1
        linarith only [hlt, hge]
      · have hgt := hBaryGt w₁ w₂ w₃ (q512ToR3 t.1) (q512ToR3 t.2.1) (q512ToR3 t.2.2)
          2 (90 / 256 : ℝ) hw1 hw2 hw3 hwsum
          (by rw [show (q512ToR3 t.1) 2 = (t.1.2.2 : ℝ) / 512 from hMkR3_2 _ _ _]
              have h1 : (180 : ℝ) < (t.1.2.2 : ℝ) := by exact_mod_cast hZhi.1
              linarith only [h1])
          (by rw [show (q512ToR3 t.2.1) 2 = (t.2.1.2.2 : ℝ) / 512 from hMkR3_2 _ _ _]
              have h2 : (180 : ℝ) < (t.2.1.2.2 : ℝ) := by exact_mod_cast hZhi.2.1
              linarith only [h2])
          (by rw [show (q512ToR3 t.2.2) 2 = (t.2.2.2.2 : ℝ) / 512 from hMkR3_2 _ _ _]
              have h3 : (180 : ℝ) < (t.2.2.2.2 : ℝ) := by exact_mod_cast hZhi.2.2
              linarith only [h3])
        have hle : (w₁ • q512ToR3 t.1 + w₂ • q512ToR3 t.2.1 + w₃ • q512ToR3 t.2.2) 2 ≤ 90 / 256 :=
          hmem.2.2.2.2.2
        linarith only [hgt, hle]
    have hQlen : frame6BlueQ256.length = 112 := rfl
    have hVlen : frame6BlueVerts.length = 112 := by
      unfold frame6BlueVerts; rw [List.length_map]; exact hQlen
    have hVne : frame6BlueVerts.length ≠ 0 := by omega
    have hVertEq : ∀ (idx : ℕ) (h : idx < frame6BlueVerts.length),
        frame6BlueVerts[idx]'h = q256ToR3 (frame6BlueQ256.getD idx (0, 0, 0)) := by
      intro idx h
      have hQ : idx < frame6BlueQ256.length := by omega
      simp only [frame6BlueVerts, List.getElem_map, List.getD_eq_getElem _ _ hQ]
    have hBaryId : ∀ (A B C : ℤ × ℤ × ℤ) (u s_a : ℝ),
        q256ToR3 B + (u / 2) • ((q256ToR3 B - q256ToR3 A) + (q256ToR3 C - q256ToR3 B)) +
          (s_a / 2) • ((q256ToR3 C - q256ToR3 B) - (q256ToR3 B - q256ToR3 A)) =
        (s_a - u) • q512ToR3 (addZ3 A B) + (1 - 2 * s_a) • q512ToR3 (scaleZ3 2 B) +
          (s_a + u) • q512ToR3 (addZ3 B C) := by
      intro A B C u s_a
      ext c
      fin_cases c <;> simp [q256ToR3, q512ToR3, addZ3, scaleZ3, BraidClosure.mkR3] <;> ring
    intro θ hθ
    rw [hB6]
    rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
    · have hs_val : (((112 : ℕ) : ℝ) * (2 * Real.pi - Real.pi / 112) / (2 * Real.pi)) = 223 / 2 := by
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        push_cast
        field_simp [hpi_ne]
        ring
      have hk_val : Int.floor ((223 / 2 : ℝ) + 1 / 2) = 112 :=
        Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
      have hidx_val : ((112 : ℤ) % ((112 : ℕ) : ℤ)).toNat = 0 := by decide
      have hpt_eq : smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) (2 * Real.pi - Real.pi / 112) =
          BraidClosure.mkR3 (192 / 256) (14 / 256) (84 / 256) := by
        unfold smoothCornerRound
        rw [dite_eq_right_of_eq_false (eq_false hVne)]
        dsimp only
        simp only [hVertEq, hVlen]
        rw [hs_val, hk_val, hidx_val]
        have hm1 : (0 + 112 - 1) % 112 = 111 := rfl
        have hm2 : 0 % 112 = 0 := rfl
        have hm3 : (0 + 1) % 112 = 1 := rfl
        rw [hm1, hm2, hm3]
        have hget111 : frame6BlueQ256.getD 111 (0, 0, 0) = (192, 12, 84) := rfl
        have hget0 : frame6BlueQ256.getD 0 (0, 0, 0) = (192, 16, 84) := rfl
        have hget1 : frame6BlueQ256.getD 1 (0, 0, 0) = (192, 20, 84) := rfl
        rw [hget111, hget0, hget1]
        have hd_zero : (q256ToR3 (192, 20, 84) - q256ToR3 (192, 16, 84)) -
            (q256ToR3 (192, 16, 84) - q256ToR3 (192, 12, 84)) = 0 := by
          ext c
          (fin_cases c <;> simp [q256ToR3, BraidClosure.mkR3]); norm_num
        rw [hd_zero, smul_zero, add_zero]
        ext c
        (fin_cases c <;> simp [q256ToR3, BraidClosure.mkR3]); norm_num
      rw [hpt_eq]
      rintro (hLo | hHi)
      · have hz_le : (BraidClosure.mkR3 (192 / 256) (14 / 256) (84 / 256)) 2 ≤ 72 / 256 :=
          hLo.2.2.2.2.2
        rw [hMkR3_2] at hz_le
        linarith only [hz_le]
      · have hy_ge : (15 / 256 : ℝ) ≤ (BraidClosure.mkR3 (192 / 256) (14 / 256) (84 / 256)) 1 :=
          hHi.2.2.1
        rw [hMkR3_1] at hy_ge
        linarith only [hy_ge]
    · have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      set s : ℝ := ((112 : ℕ) : ℝ) * θ / (2 * Real.pi)
      have hs_lo : 1 / 2 ≤ s := by
        dsimp [s]
        rw [le_div_iff₀ h2pi_pos]
        linarith only [hθ.1, hpi_pos]
      have hs_hi : s < 223 / 2 := by
        dsimp [s]
        rw [div_lt_iff₀ h2pi_pos]
        linarith only [hθ_lt, hpi_pos]
      set k : ℤ := Int.floor (s + 1 / 2)
      have hk_lo : 1 ≤ k := Int.le_floor.mpr (by norm_num; linarith only [hs_lo])
      have hk_hi : k < 112 := Int.floor_lt.mpr (by norm_num; linarith only [hs_hi])
      set idx : ℕ := (k % ((112 : ℕ) : ℤ)).toNat
      have hidx_z : (idx : ℤ) = k := by
        dsimp [idx]
        have hmod : k % 112 = k := by omega
        rw [hmod]
        exact Int.toNat_of_nonneg (by omega)
      have hidx_lo : 1 ≤ idx := by omega
      have hidx_hi : idx < 112 := by omega
      set u : ℝ := s - (k : ℝ)
      have hu_lo : -1 / 2 ≤ u := by
        have hfl := Int.floor_le (s + 1 / 2)
        dsimp [u, k] at hfl ⊢
        linarith only [hfl]
      have hu_hi : u ≤ 1 / 2 := by
        have hfl := Int.lt_floor_add_one (s + 1 / 2)
        dsimp [u, k] at hfl ⊢
        linarith only [hfl]
      obtain ⟨hsa_abs, hsa_hi⟩ := hSmoothAbsBounds u ⟨hu_lo, hu_hi⟩
      obtain ⟨hu_ge_neg, hu_le_sa⟩ := abs_le.mp hsa_abs
      set s_a : ℝ := smoothAbs (1 / 4096 : ℝ) u
      have hw1 : 0 ≤ s_a - u := by linarith only [hu_le_sa]
      have hw2 : 0 ≤ 1 - 2 * s_a := by linarith only [hsa_hi]
      have hw3 : 0 ≤ s_a + u := by linarith only [hu_ge_neg]
      have hwsum : (s_a - u) + (1 - 2 * s_a) + (s_a + u) = 1 := by ring
      have hpt_bary : smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) θ =
          (s_a - u) • q512ToR3 (midTriZ idx).1 +
          (1 - 2 * s_a) • q512ToR3 (midTriZ idx).2.1 +
          (s_a + u) • q512ToR3 (midTriZ idx).2.2 := by
        unfold smoothCornerRound
        rw [dite_eq_right_of_eq_false (eq_false hVne)]
        dsimp only
        simp only [hVertEq, hVlen]
        change (let v_prev := q256ToR3 (frame6BlueQ256.getD ((idx + 112 - 1) % 112) (0, 0, 0))
                let v_curr := q256ToR3 (frame6BlueQ256.getD (idx % 112) (0, 0, 0))
                let v_next := q256ToR3 (frame6BlueQ256.getD ((idx + 1) % 112) (0, 0, 0))
                let d_in := v_curr - v_prev
                let d_out := v_next - v_curr
                v_curr + (u / 2) • (d_in + d_out) + (s_a / 2) • (d_out - d_in)) =
          (s_a - u) • q512ToR3 (midTriZ idx).1 +
          (1 - 2 * s_a) • q512ToR3 (midTriZ idx).2.1 +
          (s_a + u) • q512ToR3 (midTriZ idx).2.2
        dsimp only
        have hm_prev : (idx + 112 - 1) % 112 = (idx + 111) % 112 := by omega
        have hm_curr : idx % 112 = idx := Nat.mod_eq_of_lt hidx_hi
        rw [hm_prev, hm_curr]
        exact hBaryId
          (frame6BlueQ256.getD ((idx + 111) % 112) (0, 0, 0))
          (frame6BlueQ256.getD idx (0, 0, 0))
          (frame6BlueQ256.getD ((idx + 1) % 112) (0, 0, 0))
          u s_a
      rw [hpt_bary]
      have hm_mem : idx - 1 ∈ List.range 111 := List.mem_range.mpr (by omega)
      have h_m := (List.all_eq_true.mp hMidOk) (idx - 1) hm_mem
      rw [show idx - 1 + 1 = idx by omega] at h_m
      simp only [Bool.and_eq_true] at h_m
      rintro (hLo | hHi)
      · exact hSepLoSound (midTriZ idx) (s_a - u) (1 - 2 * s_a) (s_a + u)
          h_m.1 hw1 hw2 hw3 hwsum hLo
      · exact hSepHiSound (midTriZ idx) (s_a - u) (1 - 2 * s_a) (s_a + u)
          h_m.2 hw1 hw2 hw3 hwsum hHi
  rcases hPillar1 with ⟨hClosed, hTau2Sub, hG6Sub, hBetaSub⟩
  refine ⟨S_ext, hClosed, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact Or.inl (Or.inl (Or.inr (hTau2Sub hx)))
  · rintro x (hxT | hxG)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hxT)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (hG6Sub hxG))))
  · intro x hx
    rcases hBetaSub hx with hxLo | hxHi
    · exact Or.inl (Or.inr hxLo)
    · exact Or.inr hxHi
  · intro x y z hx hy hz
    refine Or.inr ?_
    dsimp only [BetaHi]
    simp only [Set.mem_ofPred_eq]
    rw [hMkR3_0, hMkR3_1, hMkR3_2]
    exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩
  · rintro x y z hy hz (hTau2 | (hTor | hG6))
    · have hc := hTau2Sub hTau2
      have hz_le : (BraidClosure.mkR3 x y z) 2 ≤ 3 / 16 := hc.2.2.2.2.2.1
      rw [hMkR3_2] at hz_le
      linarith only [hz, hz_le]
    · have hz_abs : |(BraidClosure.mkR3 x y z) 2| ≤ 1 / 16 := hTor.2.2
      rw [hMkR3_2] at hz_abs
      have hz_le : z ≤ 1 / 16 := (abs_le.mp hz_abs).2
      linarith only [hz, hz_le]
    · have hb := hG6Sub hG6
      have hy_le : (BraidClosure.mkR3 x y z) 1 ≤ -2 / 64 := hb.2.2.2.1
      rw [hMkR3_1] at hy_le
      linarith only [hy, hy_le]
  · intro θ hθ hMem
    rcases hMem with (((hTor | hG6) | hTau2) | hLo) | hHi
    · exact Set.disjoint_left.mp hPillar2 ⟨θ, rfl⟩ (Or.inl (Or.inl hTor))
    · exact Set.disjoint_left.mp hPillar2 ⟨θ, rfl⟩ (Or.inl (Or.inr hG6))
    · exact Set.disjoint_left.mp hPillar2 ⟨θ, rfl⟩ (Or.inr hTau2)
    · exact hPillar3 θ hθ (Or.inl hLo)
    · exact hPillar3 θ hθ (Or.inr hHi)


theorem f6b_collar_tube_embedding_and_avoidance : (∀ (V : List R3) (ε : ℝ),
      3 ≤ V.length → 0 < ε → ε ≤ 1 / 4 →
      Set.range (smoothCornerRound V ε) ⊆
        plPolyImage V ∪ ⋃ k : Fin V.length, cornerTri V ε k) →
    ∀ (B_init G₆ : Knot),
      B_init.curve = smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) →
      G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ) →
      ∃ ρ₀ ∈ Set.Ioo (0 : ℝ) (1 / 16384),
        let τ₁ := f6bTau1 B_init ρ₀
        ContDiff ℝ (⊤ : ℕ∞) τ₁ ∧
        (∀ θ w, τ₁ (θ + 2 * Real.pi, w) = τ₁ (θ, w)) ∧
        (∀ θ, τ₁ (θ, (0, 0)) = B_init.curve θ) ∧
        Set.InjOn τ₁ (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) ∧
        (∀ θ : ℝ, ∀ w ∈ openDisk2 1,
          let L := fderiv ℝ τ₁ (θ, w)
          0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) ∧
        Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
          (frame6Tau2 '' Set.prod Set.univ (openDisk2 1)) ∧
        Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
          (rbgTorus3 ∪ Set.range G₆.curve) ∧
        (∀ θ ∈ Set.Icc (-(3 / 2) * frame6Delta1) ((3 / 2) * frame6Delta1),
          ∀ w ∈ openDisk2 1,
            τ₁ (θ, w) = frame6BetaBox (θ / frame6Delta1, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2))) ∧
        (∀ θ ∈ Set.Icc ((3 / 2) * frame6Delta1) (2 * Real.pi - (3 / 2) * frame6Delta1),
          ∀ w ∈ openDisk2 1,
            τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) ∉
              frame6BetaBox '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
                (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) :=
by
  intro hEnv B_init G₆ hB6 hG6
  obtain ⟨hF1_sm, hF2_sm, hF_props, hColFam⟩ :=
    f6b_frame_regularity_and_straight_collar B_init hB6
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h8pi : (0 : ℝ) < 8 * Real.pi := by positivity
  obtain ⟨r_emb, hr_emb_pos, hΨ_inj, hΨ_det⟩ :=
    f6b_isotropic_arc_tube_shrinking B_init (f6bF1 B_init) (f6bBhor B_init)
      (Real.pi / 224) (2 * Real.pi - Real.pi / 224)
      hF1_sm hF2_sm (fun θ => (hF_props θ).2.2)
      (by linarith) (by linarith) (by linarith)
  obtain ⟨S_ext, hS_closed, hS_tau2, hS_av, hS_beta, hS_subcol, hHalf_disj, hCore_out⟩ :=
    f6b_exterior_core_box_and_obstacle_avoidance hEnv frame6_blue_poly_and_corners_avoid
      B_init G₆ hB6 hG6
  let I_core : Set ℝ := Set.Icc (Real.pi / 112) (2 * Real.pi - Real.pi / 112)
  let K_arc : Set R3 := B_init.curve '' I_core
  have hK_compact : IsCompact K_arc :=
    isCompact_Icc.image B_init.smooth.continuous
  have hLocClear : ∀ p : R3, ∃ r : ℝ, 0 < r ∧ (p ∈ K_arc → Metric.ball p r ⊆ S_extᶜ) := by
    intro p
    by_cases hp : p ∈ K_arc
    · rcases hp with ⟨θ, hθ, rfl⟩
      obtain ⟨r, hr_pos, hr_sub⟩ :=
        Metric.isOpen_iff.mp hS_closed.isOpen_compl _ (hCore_out θ hθ)
      exact ⟨r, hr_pos, fun _ => hr_sub⟩
    · exact ⟨1, one_pos, fun h => False.elim (hp h)⟩
  classical
  choose r_loc hr_loc_pos hr_loc_sub using hLocClear
  obtain ⟨F_cov, hF_in, hF_cov⟩ :=
    hK_compact.elim_nhds_subcover (fun p => Metric.ball p (r_loc p / 2))
      (fun p _ => Metric.ball_mem_nhds p (half_pos (hr_loc_pos p)))
  have hpi_mem : Real.pi ∈ I_core := ⟨by linarith, by linarith⟩
  have hF_ne : F_cov.Nonempty := by
    have hmem : B_init.curve Real.pi ∈ ⋃ p ∈ F_cov, Metric.ball p (r_loc p / 2) :=
      hF_cov ⟨Real.pi, hpi_mem, rfl⟩
    rcases Set.mem_iUnion₂.mp hmem with ⟨p, hpF, _⟩
    exact ⟨p, hpF⟩
  let r_avoid : ℝ := F_cov.inf' hF_ne (fun p => r_loc p / 2)
  have hr_avoid_pos : 0 < r_avoid :=
    (Finset.lt_inf'_iff hF_ne).mpr (fun p _ => half_pos (hr_loc_pos p))
  have hAvoidClear : ∀ θ ∈ I_core, ∀ y : R3, ‖y - B_init.curve θ‖ < r_avoid → y ∉ S_ext := by
    intro θ hθ y hy_norm
    have hmem : B_init.curve θ ∈ ⋃ p ∈ F_cov, Metric.ball p (r_loc p / 2) :=
      hF_cov ⟨θ, hθ, rfl⟩
    rcases Set.mem_iUnion₂.mp hmem with ⟨p₀, hp₀F, hθ_ball⟩
    have hr_le : r_avoid ≤ r_loc p₀ / 2 := Finset.inf'_le (fun p => r_loc p / 2) hp₀F
    have hy_dist : dist y p₀ < r_loc p₀ := by
      calc dist y p₀ ≤ dist y (B_init.curve θ) + dist (B_init.curve θ) p₀ := dist_triangle _ _ _
        _ = ‖y - B_init.curve θ‖ + dist (B_init.curve θ) p₀ := by rw [dist_eq_norm]
        _ < r_avoid + r_loc p₀ / 2 := add_lt_add hy_norm (Metric.mem_ball.mp hθ_ball)
        _ ≤ r_loc p₀ / 2 + r_loc p₀ / 2 := by linarith
        _ = r_loc p₀ := add_halves _
    exact hr_loc_sub p₀ (hF_in p₀ hp₀F) (Metric.mem_ball.mpr hy_dist)
  let ρ₀ : ℝ := min (1 / 32768) (min (r_emb / 2) (r_avoid / 4))
  have hρ₀_pos : 0 < ρ₀ :=
    lt_min (by norm_num) (lt_min (half_pos hr_emb_pos) (by linarith))
  have hρ₀_le_num : ρ₀ ≤ 1 / 32768 := min_le_left _ _
  have hρ₀_le_emb : ρ₀ ≤ r_emb / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ₀_le_av : ρ₀ ≤ r_avoid / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hρ₀_lt : ρ₀ < 1 / 16384 := by linarith
  have hρ₀_mem : ρ₀ ∈ Set.Ioo (0 : ℝ) (1 / 16384) := ⟨hρ₀_pos, hρ₀_lt⟩
  obtain ⟨hSm, hPer, hCore, hChi_zero, hCol_form, hCol_det, hCol_beta, hCol_nonre⟩ :=
    hColFam ρ₀ hρ₀_mem
  have hDelta1_eq : frame6Delta1 = (3 / 14336 : ℝ) * Real.pi := by
    unfold frame6Delta1 frame6Delta2
    ring
  have h74_lt_224 : (7 / 4 : ℝ) * frame6Delta1 < Real.pi / 224 := by
    rw [hDelta1_eq]; linarith
  have h32_pos : (0 : ℝ) < (3 / 2) * frame6Delta1 := by
    rw [hDelta1_eq]; linarith
  have hChi_bounds : ∀ θ : ℝ, 0 ≤ f6bChiCol θ ∧ f6bChiCol θ ≤ 1 := by
    intro θ
    unfold f6bChiCol symmStep
    set arg := (Real.cos θ - Real.cos ((7 / 4) * frame6Delta1)) /
      (Real.cos ((3 / 2) * frame6Delta1) - Real.cos ((7 / 4) * frame6Delta1))
    have h1 := Real.smoothTransition.nonneg arg
    have h2 := Real.smoothTransition.le_one arg
    have h3 := Real.smoothTransition.nonneg (1 - arg)
    have h4 := Real.smoothTransition.le_one (1 - arg)
    exact ⟨by linarith, by linarith⟩
  have hR1_bounds : ∀ θ : ℝ, ρ₀ ≤ f6bR1 ρ₀ θ ∧ f6bR1 ρ₀ θ ≤ 3 / 128 := by
    intro θ
    unfold f6bR1
    obtain ⟨hc0, hc1⟩ := hChi_bounds θ
    exact ⟨by nlinarith, by nlinarith⟩
  have hR2_bounds : ∀ θ : ℝ, ρ₀ ≤ f6bR2 ρ₀ θ ∧ f6bR2 ρ₀ θ ≤ 1 / 128 := by
    intro θ
    unfold f6bR2
    obtain ⟨hc0, hc1⟩ := hChi_bounds θ
    exact ⟨by nlinarith, by nlinarith⟩
  have hw_abs : ∀ w ∈ openDisk2 1, |w.1| < 1 ∧ |w.2| < 1 := by
    intro w hw
    change w.1 ^ 2 + w.2 ^ 2 < (1 : ℝ) ^ 2 at hw
    exact ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩,
           abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩
  have hw_half : ∀ w ∈ openDisk2 1, ((1 / 2 : ℝ) * w.1, (1 / 2 : ℝ) * w.2) ∈ openDisk2 1 := by
    intro w hw
    change w.1 ^ 2 + w.2 ^ 2 < (1 : ℝ) ^ 2 at hw
    change ((1 / 2 : ℝ) * w.1) ^ 2 + ((1 / 2 : ℝ) * w.2) ^ 2 < (1 : ℝ) ^ 2
    nlinarith
  let Ψ : ℝ × (ℝ × ℝ) → R3 :=
    fun p => B_init.curve p.1 + p.2.1 • f6bF1 B_init p.1 + p.2.2 • f6bBhor B_init p.1
  have hTau_eq_Psi : ∀ θ ∈ Set.Ioo ((7 / 4) * frame6Delta1) (2 * Real.pi - (7 / 4) * frame6Delta1),
      ∀ w : ℝ × ℝ, f6bTau1 B_init ρ₀ (θ, w) = Ψ (θ, (ρ₀ * w.1, ρ₀ * w.2)) := by
    intro θ hθ w
    have hchi0 : f6bChiCol θ = 0 := hChi_zero θ hθ
    unfold f6bTau1 f6bR1 f6bR2
    simp only [hchi0, mul_zero, add_zero]
    rfl
  have hw_scale_emb : ∀ w ∈ openDisk2 1, (ρ₀ * w.1, ρ₀ * w.2) ∈ openDisk2 r_emb := by
    intro w hw
    change w.1 ^ 2 + w.2 ^ 2 < (1 : ℝ) ^ 2 at hw
    change (ρ₀ * w.1) ^ 2 + (ρ₀ * w.2) ^ 2 < r_emb ^ 2
    have h1 : (ρ₀ * w.1) ^ 2 + (ρ₀ * w.2) ^ 2 = ρ₀ ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by ring
    have h2 : ρ₀ ^ 2 * (w.1 ^ 2 + w.2 ^ 2) < ρ₀ ^ 2 * 1 :=
      mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hρ₀_pos)
    have h3 : ρ₀ < r_emb := by linarith
    nlinarith
  have hExt_out : ∀ θ ∈ I_core, ∀ w ∈ openDisk2 1, f6bTau1 B_init ρ₀ (θ, w) ∉ S_ext := by
    intro θ hθ w hw
    have hθ_ioo : θ ∈ Set.Ioo ((7 / 4) * frame6Delta1) (2 * Real.pi - (7 / 4) * frame6Delta1) :=
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have heq := hTau_eq_Psi θ hθ_ioo w
    obtain ⟨hw1, hw2⟩ := hw_abs w hw
    obtain ⟨hF1_n, hF2_n, _⟩ := hF_props θ
    have hdiff : f6bTau1 B_init ρ₀ (θ, w) - B_init.curve θ =
        (ρ₀ * w.1) • f6bF1 B_init θ + (ρ₀ * w.2) • f6bBhor B_init θ := by
      rw [heq]
      dsimp [Ψ]
      abel
    have hnorm : ‖f6bTau1 B_init ρ₀ (θ, w) - B_init.curve θ‖ < r_avoid := by
      rw [hdiff]
      calc ‖(ρ₀ * w.1) • f6bF1 B_init θ + (ρ₀ * w.2) • f6bBhor B_init θ‖
          ≤ ‖(ρ₀ * w.1) • f6bF1 B_init θ‖ + ‖(ρ₀ * w.2) • f6bBhor B_init θ‖ := norm_add_le _ _
        _ = |ρ₀ * w.1| * ‖f6bF1 B_init θ‖ + |ρ₀ * w.2| * ‖f6bBhor B_init θ‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = ρ₀ * |w.1| + ρ₀ * |w.2| := by
            rw [hF1_n, hF2_n, mul_one, mul_one, abs_mul, abs_mul, abs_of_pos hρ₀_pos]
        _ < ρ₀ * 1 + ρ₀ * 1 := by nlinarith
        _ ≤ r_avoid := by linarith
    exact hAvoidClear θ hθ (f6bTau1 B_init ρ₀ (θ, w)) hnorm
  have hPer_int : ∀ (m : ℤ) (θ : ℝ) (w : ℝ × ℝ),
      f6bTau1 B_init ρ₀ (θ + (m : ℝ) * (2 * Real.pi), w) = f6bTau1 B_init ρ₀ (θ, w) := by
    intro m θ w
    exact (show Function.Periodic (fun t => f6bTau1 B_init ρ₀ (t, w)) (2 * Real.pi) from
      fun t => hPer t w).int_mul m θ
  have hPer_sub : ∀ (θ : ℝ) (w : ℝ × ℝ),
      f6bTau1 B_init ρ₀ (θ - 2 * Real.pi, w) = f6bTau1 B_init ρ₀ (θ, w) := by
    intro θ w
    calc f6bTau1 B_init ρ₀ (θ - 2 * Real.pi, w)
        = f6bTau1 B_init ρ₀ ((θ - 2 * Real.pi) + 2 * Real.pi, w) :=
            (hPer (θ - 2 * Real.pi) w).symm
      _ = f6bTau1 B_init ρ₀ (θ, w) := by rw [sub_add_cancel]
  have hFderiv_int : ∀ (m : ℤ) (θ₀ : ℝ) (w : ℝ × ℝ),
      fderiv ℝ (f6bTau1 B_init ρ₀) (θ₀ + (m : ℝ) * (2 * Real.pi), w) =
        fderiv ℝ (f6bTau1 B_init ρ₀) (θ₀, w) := by
    intro m θ₀ w
    let a : ℝ × (ℝ × ℝ) := ((m : ℝ) * (2 * Real.pi), (0, 0))
    have hfun : (fun q : ℝ × (ℝ × ℝ) => f6bTau1 B_init ρ₀ (q + a)) = f6bTau1 B_init ρ₀ := by
      funext ⟨t, u⟩
      change f6bTau1 B_init ρ₀ (t + (m : ℝ) * (2 * Real.pi), (u.1 + 0, u.2 + 0)) =
        f6bTau1 B_init ρ₀ (t, u)
      simp only [add_zero]
      exact hPer_int m t u
    have hshift : ((θ₀, w) : ℝ × (ℝ × ℝ)) + a = (θ₀ + (m : ℝ) * (2 * Real.pi), w) := by
      ext <;> simp [a]
    rw [← hshift, ← fderiv_comp_add_right a, hfun]
  have hMod2pi : ∀ θ : ℝ, ∃ (m : ℤ) (θ₀ : ℝ),
      θ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ θ = θ₀ + (m : ℝ) * (2 * Real.pi) := by
    intro θ
    let m : ℤ := Int.floor (θ / (2 * Real.pi))
    let θ₀ : ℝ := θ - (m : ℝ) * (2 * Real.pi)
    have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))
    have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
    exact ⟨m, θ₀, ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩, by dsimp [θ₀]; ring⟩
  let φ_col : ℝ → ℝ := fun t => if t < Real.pi / 112 then t else t - 2 * Real.pi
  have hφ_mem : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      (θ < Real.pi / 112 ∨ 2 * Real.pi - Real.pi / 112 < θ) →
      φ_col θ ∈ Set.Ioo (-Real.pi / 112) (Real.pi / 112) := by
    intro θ hθ hZ
    dsimp [φ_col]
    split_ifs with hlt
    · exact ⟨by linarith [hθ.1], hlt⟩
    · rcases hZ with h1 | h2
      · exact False.elim (hlt h1)
      · exact ⟨by linarith, by linarith [hθ.2]⟩
  have hφ_eq : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      (θ < Real.pi / 112 ∨ 2 * Real.pi - Real.pi / 112 < θ) →
      ∀ w : ℝ × ℝ, f6bTau1 B_init ρ₀ (θ, w) = f6bTau1 B_init ρ₀ (φ_col θ, w) := by
    intro θ _ _ w
    dsimp [φ_col]
    split_ifs with hlt
    · rfl
    · exact (hPer_sub θ w).symm
  have hSubColInS : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      θ ∉ Set.Icc (Real.pi / 224) (2 * Real.pi - Real.pi / 224) →
      (θ < Real.pi / 112 ∨ 2 * Real.pi - Real.pi / 112 < θ) ∧
      ∀ w ∈ openDisk2 1, f6bTau1 B_init ρ₀ (θ, w) ∈ S_ext := by
    intro θ hθ hnot
    have hZ_and_abs : (θ < Real.pi / 112 ∨ 2 * Real.pi - Real.pi / 112 < θ) ∧
        |φ_col θ| < Real.pi / 224 := by
      by_cases hlo : θ < Real.pi / 224
      · have hlt112 : θ < Real.pi / 112 := by linarith
        refine ⟨Or.inl hlt112, ?_⟩
        dsimp [φ_col]
        split_ifs
        exact abs_lt.mpr ⟨by linarith [hθ.1], hlo⟩
      · have hhi : 2 * Real.pi - Real.pi / 224 < θ := by
          by_contra hle
          exact hnot ⟨by linarith, by linarith⟩
        have hnot112 : ¬ (θ < Real.pi / 112) := by linarith
        refine ⟨Or.inr (by linarith), ?_⟩
        dsimp [φ_col]
        split_ifs
        exact abs_lt.mpr ⟨by linarith, by linarith [hθ.2]⟩
    refine ⟨hZ_and_abs.1, ?_⟩
    intro w hw
    rw [hφ_eq θ hθ hZ_and_abs.1 w, hCol_form (φ_col θ) (hφ_mem θ hθ hZ_and_abs.1) w]
    obtain ⟨hw1, hw2⟩ := hw_abs w hw
    rw [abs_lt] at hw1 hw2
    obtain ⟨hr1_lo, hr1_hi⟩ := hR1_bounds (φ_col θ)
    obtain ⟨hr2_lo, hr2_hi⟩ := hR2_bounds (φ_col θ)
    have hφ_bounds := abs_lt.mp hZ_and_abs.2
    have hy_lo : (-1 / 256 : ℝ) ≤ 7 * φ_col θ / (8 * Real.pi) := by
      rw [le_div_iff₀ h8pi]; linarith
    have hy_hi : 7 * φ_col θ / (8 * Real.pi) ≤ (1 / 256 : ℝ) := by
      rw [div_le_iff₀ h8pi]; linarith
    exact hS_subcol _ _ _
      ⟨by nlinarith, by nlinarith⟩
      ⟨by linarith, by linarith⟩
      ⟨by nlinarith, by nlinarith⟩
  refine ⟨ρ₀, hρ₀_mem, hSm, hPer, hCore, ?_, ?_, ?_, ?_, hCol_beta, ?_⟩
  · 
    rintro ⟨θ₁, w₁⟩ ⟨hθ₁, hw₁⟩ ⟨θ₂, w₂⟩ ⟨hθ₂, hw₂⟩ heq
    change θ₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) at hθ₁
    change w₁ ∈ openDisk2 1 at hw₁
    change θ₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) at hθ₂
    change w₂ ∈ openDisk2 1 at hw₂
    change f6bTau1 B_init ρ₀ (θ₁, w₁) = f6bTau1 B_init ρ₀ (θ₂, w₂) at heq
    by_cases hBothCol : (θ₁ < Real.pi / 112 ∨ 2 * Real.pi - Real.pi / 112 < θ₁) ∧
                        (θ₂ < Real.pi / 112 ∨ 2 * Real.pi - Real.pi / 112 < θ₂)
    · rcases hBothCol with ⟨hZ₁, hZ₂⟩
      have heq' : BraidClosure.mkR3 (3 / 4 - f6bR2 ρ₀ (φ_col θ₁) * w₁.2)
                                    (1 / 16 + 7 * φ_col θ₁ / (8 * Real.pi))
                                    (21 / 64 - f6bR1 ρ₀ (φ_col θ₁) * w₁.1) =
                  BraidClosure.mkR3 (3 / 4 - f6bR2 ρ₀ (φ_col θ₂) * w₂.2)
                                    (1 / 16 + 7 * φ_col θ₂ / (8 * Real.pi))
                                    (21 / 64 - f6bR1 ρ₀ (φ_col θ₂) * w₂.1) := by
        calc BraidClosure.mkR3 (3 / 4 - f6bR2 ρ₀ (φ_col θ₁) * w₁.2)
                               (1 / 16 + 7 * φ_col θ₁ / (8 * Real.pi))
                               (21 / 64 - f6bR1 ρ₀ (φ_col θ₁) * w₁.1)
            = f6bTau1 B_init ρ₀ (φ_col θ₁, w₁) :=
                (hCol_form (φ_col θ₁) (hφ_mem θ₁ hθ₁ hZ₁) w₁).symm
          _ = f6bTau1 B_init ρ₀ (θ₁, w₁) := (hφ_eq θ₁ hθ₁ hZ₁ w₁).symm
          _ = f6bTau1 B_init ρ₀ (θ₂, w₂) := heq
          _ = f6bTau1 B_init ρ₀ (φ_col θ₂, w₂) := hφ_eq θ₂ hθ₂ hZ₂ w₂
          _ = BraidClosure.mkR3 (3 / 4 - f6bR2 ρ₀ (φ_col θ₂) * w₂.2)
                                (1 / 16 + 7 * φ_col θ₂ / (8 * Real.pi))
                                (21 / 64 - f6bR1 ρ₀ (φ_col θ₂) * w₂.1) :=
                hCol_form (φ_col θ₂) (hφ_mem θ₂ hθ₂ hZ₂) w₂
      have hx : 3 / 4 - f6bR2 ρ₀ (φ_col θ₁) * w₁.2 =
                3 / 4 - f6bR2 ρ₀ (φ_col θ₂) * w₂.2 :=
        congr_arg (fun v : R3 => v 0) heq'
      have hy : 1 / 16 + 7 * φ_col θ₁ / (8 * Real.pi) =
                1 / 16 + 7 * φ_col θ₂ / (8 * Real.pi) :=
        congr_arg (fun v : R3 => v 1) heq'
      have hz : 21 / 64 - f6bR1 ρ₀ (φ_col θ₁) * w₁.1 =
                21 / 64 - f6bR1 ρ₀ (φ_col θ₂) * w₂.1 :=
        congr_arg (fun v : R3 => v 2) heq'
      have hφ_eq12 : φ_col θ₁ = φ_col θ₂ := by
        have hdiv : 7 * φ_col θ₁ / (8 * Real.pi) = 7 * φ_col θ₂ / (8 * Real.pi) := by linarith
        have hmul := congr_arg (· * (8 * Real.pi)) hdiv
        simp only [div_mul_cancel₀ _ (ne_of_gt h8pi)] at hmul
        linarith
      have hθ_eq : θ₁ = θ₂ := by
        dsimp [φ_col] at hφ_eq12
        split_ifs at hφ_eq12 with h1 h2 h2
        · exact hφ_eq12
        · linarith [hθ₁.1, hθ₂.2]
        · linarith [hθ₂.1, hθ₁.2]
        · linarith
      rw [hφ_eq12] at hx hz
      have hr1_pos : 0 < f6bR1 ρ₀ (φ_col θ₂) :=
        lt_of_lt_of_le hρ₀_pos (hR1_bounds (φ_col θ₂)).1
      have hr2_pos : 0 < f6bR2 ρ₀ (φ_col θ₂) :=
        lt_of_lt_of_le hρ₀_pos (hR2_bounds (φ_col θ₂)).1
      have hw1_eq : w₁.1 = w₂.1 := by nlinarith
      have hw2_eq : w₁.2 = w₂.2 := by nlinarith
      exact Prod.ext hθ_eq (Prod.ext hw1_eq hw2_eq)
    · by_cases hBothExt : θ₁ ∈ Set.Icc (Real.pi / 224) (2 * Real.pi - Real.pi / 224) ∧
                          θ₂ ∈ Set.Icc (Real.pi / 224) (2 * Real.pi - Real.pi / 224)
      · rcases hBothExt with ⟨hE₁, hE₂⟩
        have hioo₁ : θ₁ ∈ Set.Ioo ((7 / 4) * frame6Delta1) (2 * Real.pi - (7 / 4) * frame6Delta1) :=
          ⟨by linarith [hE₁.1], by linarith [hE₁.2]⟩
        have hioo₂ : θ₂ ∈ Set.Ioo ((7 / 4) * frame6Delta1) (2 * Real.pi - (7 / 4) * frame6Delta1) :=
          ⟨by linarith [hE₂.1], by linarith [hE₂.2]⟩
        have hΨ_eq : Ψ (θ₁, (ρ₀ * w₁.1, ρ₀ * w₁.2)) = Ψ (θ₂, (ρ₀ * w₂.1, ρ₀ * w₂.2)) := by
          rw [← hTau_eq_Psi θ₁ hioo₁ w₁, ← hTau_eq_Psi θ₂ hioo₂ w₂]
          exact heq
        have hinj := hΨ_inj ⟨hE₁, hw_scale_emb w₁ hw₁⟩ ⟨hE₂, hw_scale_emb w₂ hw₂⟩ hΨ_eq
        have hθ_eq : θ₁ = θ₂ := congr_arg Prod.fst hinj
        have hw_sc := congr_arg Prod.snd hinj
        have hw1_sc : ρ₀ * w₁.1 = ρ₀ * w₂.1 := congr_arg Prod.fst hw_sc
        have hw2_sc : ρ₀ * w₁.2 = ρ₀ * w₂.2 := congr_arg Prod.snd hw_sc
        exact Prod.ext hθ_eq (Prod.ext (by nlinarith) (by nlinarith))
      · by_cases hE₁ : θ₁ ∈ Set.Icc (Real.pi / 224) (2 * Real.pi - Real.pi / 224)
        · have hnotE₂ : θ₂ ∉ Set.Icc (Real.pi / 224) (2 * Real.pi - Real.pi / 224) :=
            fun h => hBothExt ⟨hE₁, h⟩
          obtain ⟨hZ₂, hIn₂⟩ := hSubColInS θ₂ hθ₂ hnotE₂
          have hnotZ₁ : ¬ (θ₁ < Real.pi / 112 ∨ 2 * Real.pi - Real.pi / 112 < θ₁) :=
            fun h => hBothCol ⟨h, hZ₂⟩
          have hCore₁ : θ₁ ∈ I_core :=
            ⟨not_lt.mp (fun h => hnotZ₁ (Or.inl h)),
             not_lt.mp (fun h => hnotZ₁ (Or.inr h))⟩
          have hmem₁ : f6bTau1 B_init ρ₀ (θ₁, w₁) ∈ S_ext := by
            rw [heq]
            exact hIn₂ w₂ hw₂
          exact False.elim (hExt_out θ₁ hCore₁ w₁ hw₁ hmem₁)
        · obtain ⟨hZ₁, hIn₁⟩ := hSubColInS θ₁ hθ₁ hE₁
          have hnotZ₂ : ¬ (θ₂ < Real.pi / 112 ∨ 2 * Real.pi - Real.pi / 112 < θ₂) :=
            fun h => hBothCol ⟨hZ₁, h⟩
          have hCore₂ : θ₂ ∈ I_core :=
            ⟨not_lt.mp (fun h => hnotZ₂ (Or.inl h)),
             not_lt.mp (fun h => hnotZ₂ (Or.inr h))⟩
          have hmem₂ : f6bTau1 B_init ρ₀ (θ₂, w₂) ∈ S_ext := by
            rw [← heq]
            exact hIn₁ w₁ hw₁
          exact False.elim (hExt_out θ₂ hCore₂ w₂ hw₂ hmem₂)
  · 
    intro θ w hw
    obtain ⟨m, θ₀, hθ₀, rfl⟩ := hMod2pi θ
    change 0 < det3Vec
      (fderiv ℝ (f6bTau1 B_init ρ₀) (θ₀ + (m : ℝ) * (2 * Real.pi), w) (1, (0, 0)))
      (fderiv ℝ (f6bTau1 B_init ρ₀) (θ₀ + (m : ℝ) * (2 * Real.pi), w) (0, (1, 0)))
      (fderiv ℝ (f6bTau1 B_init ρ₀) (θ₀ + (m : ℝ) * (2 * Real.pi), w) (0, (0, 1)))
    rw [hFderiv_int m θ₀ w]
    by_cases hCol₀ : θ₀ < Real.pi / 112 ∨ 2 * Real.pi - Real.pi / 112 < θ₀
    · rcases hCol₀ with hlt | hgt
      · exact hCol_det θ₀ ⟨by linarith [hθ₀.1], hlt⟩ w hw
      · have hsub_eq : fderiv ℝ (f6bTau1 B_init ρ₀) (θ₀, w) =
            fderiv ℝ (f6bTau1 B_init ρ₀) (θ₀ - 2 * Real.pi, w) := by
          have h := (hFderiv_int (-1) θ₀ w).symm
          have hpt : (θ₀ + ((-1 : ℤ) : ℝ) * (2 * Real.pi), w) = (θ₀ - 2 * Real.pi, w) := by
            ext <;> simp [sub_eq_add_neg]
          rwa [hpt] at h
        rw [hsub_eq]
        exact hCol_det (θ₀ - 2 * Real.pi) ⟨by linarith, by linarith [hθ₀.2]⟩ w hw
    · have hCol₀_lo : Real.pi / 112 ≤ θ₀ := not_lt.mp (fun h => hCol₀ (Or.inl h))
      have hCol₀_hi : θ₀ ≤ 2 * Real.pi - Real.pi / 112 := not_lt.mp (fun h => hCol₀ (Or.inr h))
      let fst3 := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
      let snd3 := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
      let w1CLM := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp snd3
      let w2CLM := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp snd3
      let S_ρ₀ : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
        fst3.prod ((ρ₀ • w1CLM).prod (ρ₀ • w2CLM))
      let U_open : Set (ℝ × (ℝ × ℝ)) :=
        Set.prod (Set.Ioo ((7 / 4) * frame6Delta1) (2 * Real.pi - (7 / 4) * frame6Delta1)) Set.univ
      have hU_open : IsOpen U_open := isOpen_Ioo.prod isOpen_univ
      have hp_mem : (θ₀, w) ∈ U_open :=
        ⟨⟨by linarith, by linarith⟩, trivial⟩
      have hev : f6bTau1 B_init ρ₀ =ᶠ[nhds (θ₀, w)] (Ψ ∘ S_ρ₀) :=
        Filter.eventuallyEq_of_mem (hU_open.mem_nhds hp_mem)
          (fun q hq => hTau_eq_Psi q.1 hq.1 q.2)
      have hΨ_sm : ContDiff ℝ (⊤ : ℕ∞) Ψ := by
        dsimp [Ψ]
        exact ((B_init.smooth.comp contDiff_fst).add
          ((contDiff_fst.comp contDiff_snd).smul (hF1_sm.comp contDiff_fst))).add
          ((contDiff_snd.comp contDiff_snd).smul (hF2_sm.comp contDiff_fst))
      have hfderiv_eq : fderiv ℝ (f6bTau1 B_init ρ₀) (θ₀, w) =
          (fderiv ℝ Ψ (θ₀, (ρ₀ * w.1, ρ₀ * w.2))).comp S_ρ₀ := by
        rw [hev.fderiv_eq]
        exact ((hΨ_sm.differentiable (by simp) (S_ρ₀ (θ₀, w))).hasFDerivAt.comp
          (θ₀, w) S_ρ₀.hasFDerivAt).fderiv
      rw [hfderiv_eq]
      let LΨ := fderiv ℝ Ψ (θ₀, (ρ₀ * w.1, ρ₀ * w.2))
      have hS1 : S_ρ₀ (1, (0, 0)) = (1, (0, 0)) := by
        ext <;> simp [S_ρ₀, fst3, snd3, w1CLM, w2CLM]
      have hS2 : S_ρ₀ (0, (1, 0)) = ρ₀ • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by
        ext <;> simp [S_ρ₀, fst3, snd3, w1CLM, w2CLM]
      have hS3 : S_ρ₀ (0, (0, 1)) = ρ₀ • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
        ext <;> simp [S_ρ₀, fst3, snd3, w1CLM, w2CLM]
      change 0 < det3Vec (LΨ (S_ρ₀ (1, (0, 0)))) (LΨ (S_ρ₀ (0, (1, 0)))) (LΨ (S_ρ₀ (0, (0, 1))))
      rw [hS1, hS2, hS3, map_smul, map_smul]
      have hdet_scale : det3Vec (LΨ (1, (0, 0))) (ρ₀ • LΨ (0, (1, 0))) (ρ₀ • LΨ (0, (0, 1))) =
          ρ₀ ^ 2 * det3Vec (LΨ (1, (0, 0))) (LΨ (0, (1, 0))) (LΨ (0, (0, 1))) := by
        unfold det3Vec
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hdet_scale]
      have hposΨ := hΨ_det θ₀ ⟨by linarith, by linarith⟩
        (ρ₀ * w.1, ρ₀ * w.2) (hw_scale_emb w hw)
      exact mul_pos (sq_pos_of_pos hρ₀_pos) hposΨ
  · 
    rw [Set.disjoint_left]
    rintro _ ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩ hmem2
    change w ∈ openDisk2 1 at hw
    change f6bTau1 B_init ρ₀ (θ, w) ∈ frame6Tau2 '' Set.prod Set.univ (openDisk2 1) at hmem2
    obtain ⟨m, θ₀, hθ₀, rfl⟩ := hMod2pi θ
    rw [hPer_int m θ₀ w] at hmem2
    by_cases hZ : θ₀ < Real.pi / 112 ∨ 2 * Real.pi - Real.pi / 112 < θ₀
    · rw [hφ_eq θ₀ hθ₀ hZ w, hCol_form (φ_col θ₀) (hφ_mem θ₀ hθ₀ hZ) w] at hmem2
      have hφ := hφ_mem θ₀ hθ₀ hZ
      obtain ⟨hw1, _⟩ := hw_abs w hw
      rw [abs_lt] at hw1
      obtain ⟨_, hr1_hi⟩ := hR1_bounds (φ_col θ₀)
      have hy_gt : (-1 / 128 : ℝ) < 7 * φ_col θ₀ / (8 * Real.pi) := by
        rw [lt_div_iff₀ h8pi]; linarith [hφ.1]
      exact hHalf_disj _ _ _ (by linarith) (by nlinarith) (Or.inl hmem2)
    · have hCore₀ : θ₀ ∈ I_core :=
        ⟨not_lt.mp (fun h => hZ (Or.inl h)), not_lt.mp (fun h => hZ (Or.inr h))⟩
      exact hExt_out θ₀ hCore₀ w hw (hS_tau2 hmem2)
  · 
    rw [Set.disjoint_left]
    rintro _ ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩ hmemAv
    change w ∈ openDisk2 1 at hw
    change f6bTau1 B_init ρ₀ (θ, w) ∈ rbgTorus3 ∪ Set.range G₆.curve at hmemAv
    obtain ⟨m, θ₀, hθ₀, rfl⟩ := hMod2pi θ
    rw [hPer_int m θ₀ w] at hmemAv
    by_cases hZ : θ₀ < Real.pi / 112 ∨ 2 * Real.pi - Real.pi / 112 < θ₀
    · rw [hφ_eq θ₀ hθ₀ hZ w, hCol_form (φ_col θ₀) (hφ_mem θ₀ hθ₀ hZ) w] at hmemAv
      have hφ := hφ_mem θ₀ hθ₀ hZ
      obtain ⟨hw1, _⟩ := hw_abs w hw
      rw [abs_lt] at hw1
      obtain ⟨_, hr1_hi⟩ := hR1_bounds (φ_col θ₀)
      have hy_gt : (-1 / 128 : ℝ) < 7 * φ_col θ₀ / (8 * Real.pi) := by
        rw [lt_div_iff₀ h8pi]; linarith [hφ.1]
      exact hHalf_disj _ _ _ (by linarith) (by nlinarith) (Or.inr hmemAv)
    · have hCore₀ : θ₀ ∈ I_core :=
        ⟨not_lt.mp (fun h => hZ (Or.inl h)), not_lt.mp (fun h => hZ (Or.inr h))⟩
      exact hExt_out θ₀ hCore₀ w hw (hS_av hmemAv)
  · 
    intro θ hθ w hw
    by_cases hlo : θ < Real.pi / 112
    · have habs : |θ| = θ := abs_of_pos (lt_of_lt_of_le h32_pos hθ.1)
      exact hCol_nonre θ (by rw [habs]; exact hθ.1) (by rw [habs]; exact hlo) w hw
    · by_cases hhi : 2 * Real.pi - Real.pi / 112 < θ
      · have hneg : θ - 2 * Real.pi < 0 := by linarith [hθ.2]
        have habs : |θ - 2 * Real.pi| = 2 * Real.pi - θ := by
          rw [abs_of_neg hneg]; ring
        rw [← hPer_sub θ ((1 / 2) * w.1, (1 / 2) * w.2)]
        exact hCol_nonre (θ - 2 * Real.pi)
          (by rw [habs]; linarith [hθ.2])
          (by rw [habs]; linarith) w hw
      · have hCore_θ : θ ∈ I_core := ⟨by linarith, by linarith⟩
        intro hmem_beta
        exact hExt_out θ hCore_θ ((1 / 2) * w.1, (1 / 2) * w.2) (hw_half w hw)
          (hS_beta hmem_beta)


theorem frame6_blue_zero_framed_tube_and_rin_linking (hGauss : RBGGaussHomotopyInv)
    (B_init G₆ R_in : Knot)
    (hB6 : B_init.curve = smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ))
    (hG6 : G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ))
    (hRin : IsInnerRLongitude R_in)
    (hB_rin : Disjoint (Set.range B_init.curve) rInTorus3) :
    gaussLinking B_init.curve R_in.curve = 1 ∧
    ∃ τ₁ : ℝ × (ℝ × ℝ) → R3,
      IsFramedTube B_init 0 τ₁ ∧
      Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
        (frame6Tau2 '' Set.prod Set.univ (openDisk2 1)) ∧
      Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
        (rbgTorus3 ∪ Set.range G₆.curve) ∧
      (∀ θ ∈ Set.Icc (-(3 / 2) * frame6Delta1) ((3 / 2) * frame6Delta1),
        ∀ w ∈ openDisk2 1,
          τ₁ (θ, w) = frame6BetaBox (θ / frame6Delta1, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2))) ∧
      (∀ θ ∈ Set.Icc ((3 / 2) * frame6Delta1) (2 * Real.pi - (3 / 2) * frame6Delta1),
        ∀ w ∈ openDisk2 1,
          τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) ∉
            frame6BetaBox '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
              (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) :=
by
  have hEnv := corner_round_avoidance_and_radius_tools.1
  obtain ⟨hLkRinEq, crsRin, hSpecRin, hSumRin⟩ :=
    f6b_rin16_homotopy_and_crossings hGauss B_init R_in hB6 hRin hB_rin
  have hLkRin : gaussLinking B_init.curve R_in.curve = 1 := by
    rw [hLkRinEq, f6b_polygonal_gauss_linking_via_arctan hGauss frame6BlueVerts f6bRin16Verts
          (1 / 4096 : ℝ) crsRin hSpecRin, hSumRin]
    norm_num
  obtain ⟨ρ₀, hρ₀_mem, hSm, hPer, hCore, hInj, hDet, hDisjTau2, hDisjAv, hCol, hNonRe⟩ :=
    f6b_collar_tube_embedding_and_avoidance hEnv B_init G₆ hB6 hG6
  rcases hρ₀_mem with ⟨hρ₀_pos, hρ₀_lt⟩
  let τ₁ : ℝ × (ℝ × ℝ) → R3 := f6bTau1 B_init ρ₀
  obtain ⟨⟨ρ_hom, hρ_hom_pos, hHomPush⟩, crsPush, hSpecPush, hSumPush⟩ :=
    f6b_miter_homotopy_and_crossings hGauss hEnv B_init hB6
  let ρ₁ : ℝ := min (ρ₀ / 2) (ρ_hom / 2)
  have hρ₁_pos : 0 < ρ₁ := lt_min (half_pos hρ₀_pos) (half_pos hρ_hom_pos)
  have hρ₁_le_ρ₀ : ρ₁ ≤ ρ₀ / 2 := min_le_left _ _
  have hρ₁_lt_hom : ρ₁ < ρ_hom := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ_hom_pos)
  have hCoreAvoid : ∀ (s t : ℝ) (w : ℝ × ℝ),
      w ∈ openDisk2 1 → w ≠ (0, 0) → B_init.curve s ≠ τ₁ (t, w) := by
    intro s t w hw hw_ne heq
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let ms : ℤ := Int.floor (s / (2 * Real.pi))
    let s₀ : ℝ := s - (ms : ℝ) * (2 * Real.pi)
    let mt : ℤ := Int.floor (t / (2 * Real.pi))
    let t₀ : ℝ := t - (mt : ℝ) * (2 * Real.pi)
    have hs₀_mem : s₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      have h1 : (ms : ℝ) ≤ s / (2 * Real.pi) := Int.floor_le _
      have h2 : s / (2 * Real.pi) < (ms : ℝ) + 1 := Int.lt_floor_add_one _
      have h3 := (le_div_iff₀ h2pi).mp h1
      have h4 := (div_lt_iff₀ h2pi).mp h2
      exact ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    have ht₀_mem : t₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      have h1 : (mt : ℝ) ≤ t / (2 * Real.pi) := Int.floor_le _
      have h2 : t / (2 * Real.pi) < (mt : ℝ) + 1 := Int.lt_floor_add_one _
      have h3 := (le_div_iff₀ h2pi).mp h1
      have h4 := (div_lt_iff₀ h2pi).mp h2
      exact ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    have hPer0 : Function.Periodic (fun θ => τ₁ (θ, (0, 0))) (2 * Real.pi) :=
      fun θ => hPer θ (0, 0)
    have hPerW : Function.Periodic (fun θ => τ₁ (θ, w)) (2 * Real.pi) :=
      fun θ => hPer θ w
    have hs_eq : τ₁ (s, (0, 0)) = τ₁ (s₀, (0, 0)) := by
      have hs_decomp : s = s₀ + (ms : ℝ) * (2 * Real.pi) := by dsimp [s₀]; ring
      conv_lhs => rw [hs_decomp]
      exact hPer0.int_mul ms s₀
    have ht_eq : τ₁ (t, w) = τ₁ (t₀, w) := by
      have ht_decomp : t = t₀ + (mt : ℝ) * (2 * Real.pi) := by dsimp [t₀]; ring
      conv_lhs => rw [ht_decomp]
      exact hPerW.int_mul mt t₀
    have h00_mem : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
      change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < (1 : ℝ) ^ 2
      norm_num
    have hτ_eq : τ₁ (s₀, (0, 0)) = τ₁ (t₀, w) := by
      calc τ₁ (s₀, (0, 0)) = τ₁ (s, (0, 0)) := hs_eq.symm
        _ = B_init.curve s := hCore s
        _ = τ₁ (t, w) := heq
        _ = τ₁ (t₀, w) := ht_eq
    have hinj_eq := hInj ⟨hs₀_mem, h00_mem⟩ ⟨ht₀_mem, hw⟩ hτ_eq
    exact hw_ne (congr_arg Prod.snd hinj_eq).symm
  have hSymm_sm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hChi_sm : ContDiff ℝ (⊤ : ℕ∞) f6bChiCol := by
    unfold f6bChiCol
    exact hSymm_sm.comp ((Real.contDiff_cos.sub contDiff_const).div_const _)
  have hChi_nonneg : ∀ θ : ℝ, 0 ≤ f6bChiCol θ := by
    intro θ
    unfold f6bChiCol symmStep
    have h1 := Real.smoothTransition.nonneg
      ((Real.cos θ - Real.cos ((7 / 4) * frame6Delta1)) /
        (Real.cos ((3 / 2) * frame6Delta1) - Real.cos ((7 / 4) * frame6Delta1)))
    have h2 := Real.smoothTransition.le_one
      (1 - (Real.cos θ - Real.cos ((7 / 4) * frame6Delta1)) /
        (Real.cos ((3 / 2) * frame6Delta1) - Real.cos ((7 / 4) * frame6Delta1)))
    linarith
  have hR2_sm : ContDiff ℝ (⊤ : ℕ∞) (f6bR2 ρ₀) := by
    unfold f6bR2
    exact contDiff_const.add (contDiff_const.mul hChi_sm)
  have hR2_per : ∀ θ : ℝ, f6bR2 ρ₀ (θ + 2 * Real.pi) = f6bR2 ρ₀ θ := by
    intro θ
    unfold f6bR2 f6bChiCol
    rw [Real.cos_add_two_pi]
  have hR2_ge : ∀ θ : ℝ, ρ₀ ≤ f6bR2 ρ₀ θ := by
    intro θ
    unfold f6bR2
    have hdiff_pos : 0 < 1 / 128 - ρ₀ := by linarith
    have hmul_nn : 0 ≤ (1 / 128 - ρ₀) * f6bChiCol θ :=
      mul_nonneg hdiff_pos.le (hChi_nonneg θ)
    linarith
  have hR2_pos : ∀ θ : ℝ, 0 < f6bR2 ρ₀ θ := fun θ => lt_of_lt_of_le hρ₀_pos (hR2_ge θ)
  let γ₁_const : ℝ × ℝ → R3 := fun p => B_init.curve p.2
  have hγ₁_sm : ContDiff ℝ (⊤ : ℕ∞) γ₁_const := B_init.smooth.comp contDiff_snd
  have hγ₁_per : ∀ u s : ℝ, γ₁_const (u, s + 2 * Real.pi) = γ₁_const (u, s) :=
    fun _ s => B_init.periodic s
  let γ₂_rot : ℝ × ℝ → R3 := fun p =>
    τ₁ (p.2, ((1 / 2 : ℝ) * Real.cos ((Real.pi / 2) * p.1),
              (1 / 2 : ℝ) * Real.sin ((Real.pi / 2) * p.1)))
  have hγ₂_rot_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂_rot := by
    refine hSm.comp (contDiff_snd.prodMk ?_)
    exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))).prodMk
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)))
  have hγ₂_rot_per : ∀ u t : ℝ, γ₂_rot (u, t + 2 * Real.pi) = γ₂_rot (u, t) :=
    fun _ t => hPer t _
  have hγ₂_rot_disj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, γ₁_const (u, s) ≠ γ₂_rot (u, t) := by
    intro u _ s t
    let w_u : ℝ × ℝ :=
      ((1 / 2 : ℝ) * Real.cos ((Real.pi / 2) * u),
       (1 / 2 : ℝ) * Real.sin ((Real.pi / 2) * u))
    have hw_norm : w_u.1 ^ 2 + w_u.2 ^ 2 = 1 / 4 := by
      dsimp [w_u]
      have hsc := Real.cos_sq_add_sin_sq ((Real.pi / 2) * u)
      nlinarith
    have hw_mem : w_u ∈ openDisk2 1 := by
      change w_u.1 ^ 2 + w_u.2 ^ 2 < (1 : ℝ) ^ 2
      linarith
    have hw_ne : w_u ≠ (0, 0) := by
      intro h0
      rw [h0] at hw_norm
      norm_num at hw_norm
    exact hCoreAvoid s t w_u hw_mem hw_ne
  have hLk_rot_raw := hGauss γ₁_const γ₂_rot hγ₁_sm hγ₁_per hγ₂_rot_sm hγ₂_rot_per hγ₂_rot_disj
  have hrot0 : (fun t => γ₂_rot (0, t)) = (fun θ => τ₁ (θ, (1 / 2, 0))) := by
    funext θ
    dsimp [γ₂_rot]
    simp [Real.cos_zero, Real.sin_zero]
  have hrot1 : (fun t => γ₂_rot (1, t)) = (fun θ => τ₁ (θ, (0, 1 / 2))) := by
    funext θ
    dsimp [γ₂_rot]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  let γ₂_rad : ℝ × ℝ → R3 := fun p =>
    τ₁ (p.2, (0, (1 - p.1) * (1 / 2 : ℝ) + p.1 * (ρ₁ / f6bR2 ρ₀ p.2)))
  have hγ₂_rad_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂_rad := by
    refine hSm.comp (contDiff_snd.prodMk (contDiff_const.prodMk ?_))
    have hdiv_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ρ₁ / f6bR2 ρ₀ p.2) :=
      contDiff_const.div (hR2_sm.comp contDiff_snd) (fun p => ne_of_gt (hR2_pos p.2))
    exact ((contDiff_const.sub contDiff_fst).mul contDiff_const).add (contDiff_fst.mul hdiv_sm)
  have hγ₂_rad_per : ∀ u t : ℝ, γ₂_rad (u, t + 2 * Real.pi) = γ₂_rad (u, t) := by
    intro u t
    dsimp [γ₂_rad]
    rw [hR2_per t]
    exact hPer t _
  have hγ₂_rad_disj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, γ₁_const (u, s) ≠ γ₂_rad (u, t) := by
    intro u hu s t
    have hR2_t_pos : 0 < f6bR2 ρ₀ t := hR2_pos t
    have hR2_t_ge : ρ₀ ≤ f6bR2 ρ₀ t := hR2_ge t
    have hdiv_pos : 0 < ρ₁ / f6bR2 ρ₀ t := div_pos hρ₁_pos hR2_t_pos
    have hdiv_le : ρ₁ / f6bR2 ρ₀ t ≤ 1 / 2 := by
      rw [div_le_iff₀ hR2_t_pos]
      linarith
    let r_ut : ℝ := (1 - u) * (1 / 2 : ℝ) + u * (ρ₁ / f6bR2 ρ₀ t)
    have hr_pos : 0 < r_ut := by
      dsimp [r_ut]
      nlinarith [hu.1, hu.2, hdiv_pos]
    have hr_le : r_ut ≤ 1 / 2 := by
      dsimp [r_ut]
      nlinarith [hu.1, hu.2, hdiv_le]
    have hw_mem : ((0 : ℝ), r_ut) ∈ openDisk2 1 := by
      change (0 : ℝ) ^ 2 + r_ut ^ 2 < (1 : ℝ) ^ 2
      nlinarith
    have hw_ne : ((0 : ℝ), r_ut) ≠ (0, 0) := by
      intro h0
      have hr0 : r_ut = 0 := congr_arg Prod.snd h0
      linarith
    exact hCoreAvoid s t (0, r_ut) hw_mem hw_ne
  have hLk_rad_raw := hGauss γ₁_const γ₂_rad hγ₁_sm hγ₁_per hγ₂_rad_sm hγ₂_rad_per hγ₂_rad_disj
  have hrad0 : (fun t => γ₂_rad (0, t)) = (fun θ => τ₁ (θ, (0, 1 / 2))) := by
    funext θ
    dsimp [γ₂_rad]
    norm_num
  have hrad1 : (fun t => γ₂_rad (1, t)) = (fun θ => B_init.curve θ + ρ₁ • f6bBhor B_init θ) := by
    funext θ
    change f6bTau1 B_init ρ₀ (θ, (0, (1 - 1) * (1 / 2 : ℝ) + 1 * (ρ₁ / f6bR2 ρ₀ θ))) =
      B_init.curve θ + ρ₁ • f6bBhor B_init θ
    unfold f6bTau1
    have hne : f6bR2 ρ₀ θ ≠ 0 := ne_of_gt (hR2_pos θ)
    have hmul : f6bR2 ρ₀ θ * ((1 - 1) * (1 / 2 : ℝ) + 1 * (ρ₁ / f6bR2 ρ₀ θ)) = ρ₁ := by
      calc f6bR2 ρ₀ θ * ((1 - 1) * (1 / 2 : ℝ) + 1 * (ρ₁ / f6bR2 ρ₀ θ))
          = f6bR2 ρ₀ θ * (ρ₁ / f6bR2 ρ₀ θ) := by ring
        _ = ρ₁ := mul_div_cancel₀ ρ₁ hne
    simp only [mul_zero, zero_smul, add_zero, hmul]
  have hLk_zero : gaussLinking B_init.curve (fun θ => τ₁ (θ, (1 / 2, 0))) = ((0 : ℤ) : ℝ) := by
    have h1 : gaussLinking B_init.curve (fun θ => τ₁ (θ, (1 / 2, 0))) =
        gaussLinking B_init.curve (fun θ => τ₁ (θ, (0, 1 / 2))) := by
      have h := hLk_rot_raw.symm
      rwa [hrot0, hrot1] at h
    have h2 : gaussLinking B_init.curve (fun θ => τ₁ (θ, (0, 1 / 2))) =
        gaussLinking B_init.curve (fun θ => B_init.curve θ + ρ₁ • f6bBhor B_init θ) := by
      have h := hLk_rad_raw.symm
      rwa [hrad0, hrad1] at h
    rw [h1, h2, hHomPush ρ₁ ⟨hρ₁_pos, hρ₁_lt_hom⟩,
        f6b_polygonal_gauss_linking_via_arctan hGauss frame6BlueVerts f6bPushVerts
          (1 / 4096 : ℝ) crsPush hSpecPush,
        hSumPush]
    norm_num
  exact ⟨hLkRin, τ₁, ⟨hSm, hPer, hCore, hInj, hDet, hLk_zero⟩,
    hDisjTau2, hDisjAv, hCol, hNonRe⟩


theorem f6s_box_and_angle_shear_diffeo : ContDiff ℝ (⊤ : ℕ∞) f6sBoxShear3 ∧
    Function.Injective f6sBoxShear3 ∧
    f6sBoxShear3 '' openBandBox3 = openBandBox3 ∧
    f6sBoxShear3 '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
      (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) =
      Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
        (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) ∧
    (∀ p : ℝ × (ℝ × ℝ),
      let D := fderiv ℝ f6sBoxShear3 p
      0 < deriv (fun u => frame6BoxShear1 u p.2.1) p.1 ∧
      D (1, (0, 0)) = (deriv (fun u => frame6BoxShear1 u p.2.1) p.1, (0, 0)) ∧
      D (0, (1, 0)) = (deriv (fun v => frame6BoxShear1 p.1 v) p.2.1, (1, 0)) ∧
      D (0, (0, 1)) = (0, (0, 1))) ∧
    (∀ v : ℝ, StrictMono (fun u => frame6BoxShear1 u v)) ∧
    (∀ ut v : ℝ, 5 / 4 ≤ |ut| → frame6BoxShear1 ut v = ut) ∧
    frame6ShearPhi (-3 / 4) = 0 ∧
    frame6ShearPhi (3 / 4) = 0 ∧
    (∀ v : ℝ, 7 / 8 ≤ |v| → frame6ShearPhi v = 0) ∧
    (∀ δ : ℝ, 0 < δ → δ < Real.pi / 4 →
      ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => f6sAngleShear δ q.1 q.2) ∧
      (∀ θ v : ℝ, f6sAngleShear δ (θ + 2 * Real.pi) v = f6sAngleShear δ θ v + 2 * Real.pi) ∧
      (∀ v θ : ℝ, 0 < deriv (fun u => f6sAngleShear δ u v) θ) ∧
      (∀ v θ : ℝ, frame6ShearPhi v = 0 → f6sAngleShear δ θ v = θ) ∧
      (∀ θ v : ℝ, (∀ k : ℤ, (5 / 4) * δ ≤ |θ - 2 * Real.pi * (k : ℝ)|) →
        f6sAngleShear δ θ v = θ)) :=
by
  have hSymm_sm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymm_add : ∀ x : ℝ, symmStep x + symmStep (1 - x) = 1 := by
    intro x
    unfold symmStep
    rw [show (1 : ℝ) - (1 - x) = x by ring]
    ring
  have hSymm_zero : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos hx,
      Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 1 - x)]
    norm_num
  have hSymm_one : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hx,
      Real.smoothTransition.zero_of_nonpos (by linarith : 1 - x ≤ 0)]
    norm_num
  have hSymm_bd : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    have h0 := Real.smoothTransition.nonneg x
    have h1 := Real.smoothTransition.le_one x
    have h0' := Real.smoothTransition.nonneg (1 - x)
    have h1' := Real.smoothTransition.le_one (1 - x)
    unfold symmStep
    constructor <;> linarith
  have hBump_sm : ContDiff ℝ (⊤ : ℕ∞) frame6Bump16 := by
    unfold frame6Bump16
    exact (hSymm_sm.comp (contDiff_const.mul contDiff_id)).mul
      (hSymm_sm.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  have hBump_cont : Continuous frame6Bump16 := hBump_sm.continuous
  have hBump_zero_le : ∀ x : ℝ, x ≤ 0 → frame6Bump16 x = 0 := by
    intro x hx
    unfold frame6Bump16
    rw [hSymm_zero (16 * x) (by linarith), zero_mul]
  have hBump_zero_ge : ∀ x : ℝ, 1 ≤ x → frame6Bump16 x = 0 := by
    intro x hx
    unfold frame6Bump16
    rw [hSymm_zero (16 * (1 - x)) (by linarith), mul_zero]
  have hBump_bd : ∀ x : ℝ, 0 ≤ frame6Bump16 x ∧ frame6Bump16 x ≤ 1 := by
    intro x
    obtain ⟨ha0, ha1⟩ := hSymm_bd (16 * x)
    obtain ⟨hb0, hb1⟩ := hSymm_bd (16 * (1 - x))
    unfold frame6Bump16
    exact ⟨mul_nonneg ha0 hb0, by nlinarith⟩
  have hBump_symm : ∀ x : ℝ, frame6Bump16 (1 - x) = frame6Bump16 x := by
    intro x
    unfold frame6Bump16
    rw [show (1 : ℝ) - (1 - x) = x by ring]
    ring
  have hInt1 : (∫ u in (0 : ℝ)..(1 / 16), frame6Bump16 u) = 1 / 32 := by
    have hcongr : (∫ u in (0 : ℝ)..(1 / 16), frame6Bump16 u) =
        ∫ u in (0 : ℝ)..(1 / 16), symmStep (16 * u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 16)] at hu
      unfold frame6Bump16
      rw [hSymm_one (16 * (1 - u)) (by linarith [hu.2]), mul_one]
    rw [hcongr]
    let f1 : ℝ → ℝ := fun u => symmStep (16 * u)
    have hf1_cont : Continuous f1 :=
      (hSymm_sm.comp (contDiff_const.mul contDiff_id)).continuous
    let f2 : ℝ → ℝ := fun u => f1 (1 / 16 - u)
    have hf2_cont : Continuous f2 :=
      hf1_cont.comp (continuous_const.sub continuous_id)
    have hrefl : (∫ u in (0 : ℝ)..(1 / 16), f2 u) =
        ∫ u in (0 : ℝ)..(1 / 16), f1 u := by
      change (∫ u in (0 : ℝ)..(1 / 16), f1 (1 / 16 - u)) = ∫ u in (0 : ℝ)..(1 / 16), f1 u
      have h := intervalIntegral.integral_comp_sub_left f1 (1 / 16 : ℝ) (a := 0) (b := 1 / 16)
      rw [sub_self, sub_zero] at h
      exact h
    have hsum : (∫ u in (0 : ℝ)..(1 / 16), f1 u) +
        (∫ u in (0 : ℝ)..(1 / 16), f2 u) = 1 / 16 := by
      rw [← intervalIntegral.integral_add
        (hf1_cont.intervalIntegrable 0 (1 / 16))
        (hf2_cont.intervalIntegrable 0 (1 / 16))]
      have h_one : ∀ u : ℝ, f1 u + f2 u = 1 := by
        intro u
        dsimp [f1, f2]
        rw [show (16 : ℝ) * (1 / 16 - u) = 1 - 16 * u by ring]
        exact hSymm_add (16 * u)
      simp_rw [h_one]
      simp [intervalIntegral.integral_const]
    change (∫ u in (0 : ℝ)..(1 / 16), f1 u) = 1 / 32
    linarith
  have hInt2 : (∫ u in (1 / 16 : ℝ)..(15 / 16), frame6Bump16 u) = 7 / 8 := by
    have hcongr : (∫ u in (1 / 16 : ℝ)..(15 / 16), frame6Bump16 u) =
        ∫ _ in (1 / 16 : ℝ)..(15 / 16), (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (1 / 16 : ℝ) ≤ 15 / 16)] at hu
      unfold frame6Bump16
      rw [hSymm_one (16 * u) (by linarith [hu.1]),
        hSymm_one (16 * (1 - u)) (by linarith [hu.2]), mul_one]
    rw [hcongr]
    simp [intervalIntegral.integral_const]
    norm_num
  have hInt3 : (∫ u in (15 / 16 : ℝ)..1, frame6Bump16 u) = 1 / 32 := by
    have heq : (∫ u in (15 / 16 : ℝ)..1, frame6Bump16 u) =
        ∫ u in (15 / 16 : ℝ)..1, frame6Bump16 (1 - u) := by
      simp_rw [hBump_symm]
    rw [heq]
    have h := intervalIntegral.integral_comp_sub_left frame6Bump16 (1 : ℝ) (a := 15 / 16) (b := 1)
    rw [sub_self, show (1 : ℝ) - 15 / 16 = 1 / 16 by norm_num] at h
    rw [h, hInt1]
  have hBump_int01 : (∫ u in (0 : ℝ)..1, frame6Bump16 u) = 15 / 16 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hBump_cont.intervalIntegrable 0 (15 / 16))
      (hBump_cont.intervalIntegrable (15 / 16) 1),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hBump_cont.intervalIntegrable 0 (1 / 16))
      (hBump_cont.intervalIntegrable (1 / 16) (15 / 16)),
      hInt1, hInt2, hInt3]
    norm_num
  have hStep_hd : ∀ x : ℝ, HasDerivAt frame6Step16 ((16 / 15 : ℝ) * frame6Bump16 x) x := by
    intro x
    unfold frame6Step16
    exact ((hBump_cont.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul (16 / 15 : ℝ)
  have hStep_sm : ContDiff ℝ (⊤ : ℕ∞) frame6Step16 := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (hStep_hd x).differentiableAt, ?_⟩
    have hder : deriv frame6Step16 = fun x => (16 / 15 : ℝ) * frame6Bump16 x :=
      funext fun x => (hStep_hd x).deriv
    rw [hder]
    exact contDiff_const.mul hBump_sm
  have hStep_zero : ∀ x : ℝ, x ≤ 0 → frame6Step16 x = 0 := by
    intro x hx
    unfold frame6Step16
    change (16 / 15 : ℝ) * (∫ t in (0 : ℝ)..x, frame6Bump16 t) = 0
    rw [intervalIntegral.integral_symm x 0]
    have hz : (∫ t in x..(0 : ℝ), frame6Bump16 t) = ∫ _ in x..(0 : ℝ), (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact hBump_zero_le t ht.2
    rw [hz]
    simp
  have hStep_one : ∀ x : ℝ, 1 ≤ x → frame6Step16 x = 1 := by
    intro x hx
    unfold frame6Step16
    change (16 / 15 : ℝ) * (∫ t in (0 : ℝ)..x, frame6Bump16 t) = 1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hBump_cont.intervalIntegrable 0 1) (hBump_cont.intervalIntegrable 1 x)]
    have hz : (∫ t in (1 : ℝ)..x, frame6Bump16 t) = ∫ _ in (1 : ℝ)..x, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact hBump_zero_ge t ht.1
    rw [hz, hBump_int01]
    simp
  have hSgn_sm : ContDiff ℝ (⊤ : ℕ∞) frame6ShearSgn := by
    unfold frame6ShearSgn
    exact ((hStep_sm.comp ((contDiff_id.add contDiff_const).div_const (13 / 32))).sub
      (contDiff_const.mul
        (hStep_sm.comp ((contDiff_id.add contDiff_const).div_const (1 / 2))))).add
      (hStep_sm.comp ((contDiff_id.sub contDiff_const).div_const (13 / 32)))
  have hSgn_supp : ∀ ut : ℝ, 5 / 4 ≤ |ut| → frame6ShearSgn ut = 0 := by
    intro ut hut
    unfold frame6ShearSgn
    rcases le_abs.mp hut with hpos | hneg
    · rw [hStep_one _ (by linarith), hStep_one _ (by linarith), hStep_one _ (by linarith)]
      norm_num
    · rw [hStep_zero _ (by linarith), hStep_zero _ (by linarith), hStep_zero _ (by linarith)]
      norm_num
  have hSgn_deriv_bd : ∀ ut : ℝ,
      -(64 / 15 : ℝ) ≤ deriv frame6ShearSgn ut ∧ deriv frame6ShearSgn ut ≤ 512 / 195 := by
    intro ut
    let a1 : ℝ := (ut + 5 / 4) / (13 / 32)
    let a2 : ℝ := (ut + 1 / 4) / (1 / 2)
    let a3 : ℝ := (ut - 27 / 32) / (13 / 32)
    have ha1_hd : HasDerivAt (fun x : ℝ => (x + 5 / 4) / (13 / 32)) ((1 : ℝ) / (13 / 32)) ut :=
      ((hasDerivAt_id ut).add_const (5 / 4)).div_const (13 / 32)
    have ha2_hd : HasDerivAt (fun x : ℝ => (x + 1 / 4) / (1 / 2)) ((1 : ℝ) / (1 / 2)) ut :=
      ((hasDerivAt_id ut).add_const (1 / 4)).div_const (1 / 2)
    have ha3_hd : HasDerivAt (fun x : ℝ => (x - 27 / 32) / (13 / 32)) ((1 : ℝ) / (13 / 32)) ut :=
      ((hasDerivAt_id ut).sub_const (27 / 32)).div_const (13 / 32)
    have hd1 := HasDerivAt.comp ut (hStep_hd a1) ha1_hd
    have hd2 := HasDerivAt.comp ut (hStep_hd a2) ha2_hd
    have hd3 := HasDerivAt.comp ut (hStep_hd a3) ha3_hd
    have hd_all : HasDerivAt frame6ShearSgn
        ((((16 / 15 : ℝ) * frame6Bump16 a1) * ((1 : ℝ) / (13 / 32)) -
          2 * (((16 / 15 : ℝ) * frame6Bump16 a2) * ((1 : ℝ) / (1 / 2)))) +
          ((16 / 15 : ℝ) * frame6Bump16 a3) * ((1 : ℝ) / (13 / 32))) ut :=
      (hd1.sub (hd2.const_mul 2)).add hd3
    rw [hd_all.deriv]
    obtain ⟨hb1_0, hb1_1⟩ := hBump_bd a1
    obtain ⟨hb2_0, hb2_1⟩ := hBump_bd a2
    obtain ⟨hb3_0, hb3_1⟩ := hBump_bd a3
    rcases le_or_gt ut 0 with hut0 | hut0
    · have hb3_z : frame6Bump16 a3 = 0 := hBump_zero_le a3 (by dsimp [a3]; linarith)
      rw [hb3_z]
      constructor <;> linarith
    · have hb1_z : frame6Bump16 a1 = 0 := hBump_zero_ge a1 (by dsimp [a1]; linarith)
      rw [hb1_z]
      constructor <;> linarith
  let phiArg : ℝ → ℝ := fun v =>
    1 + 2048 * ((9 / 16 - v ^ 2) * (1 - symmStep ((v ^ 2 - 9 / 16) * 4096)))
  have hPhiArg_sm : ContDiff ℝ (⊤ : ℕ∞) phiArg := by
    dsimp [phiArg]
    exact contDiff_const.add (contDiff_const.mul
      ((contDiff_const.sub (contDiff_id.pow 2)).mul
        (contDiff_const.sub
          (hSymm_sm.comp (((contDiff_id.pow 2).sub contDiff_const).mul contDiff_const)))))
  have hPhiArg_bd : ∀ v : ℝ, 1 / 2 ≤ phiArg v ∧ phiArg v ≤ 1153 := by
    intro v
    let s : ℝ := 1 - symmStep ((v ^ 2 - 9 / 16) * 4096)
    obtain ⟨hs0, hs1⟩ := hSymm_bd ((v ^ 2 - 9 / 16) * 4096)
    have hs_bd : 0 ≤ s ∧ s ≤ 1 := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have hq_bd : -(1 / 4096 : ℝ) ≤ (9 / 16 - v ^ 2) * s ∧ (9 / 16 - v ^ 2) * s ≤ 9 / 16 := by
      rcases le_or_gt (v ^ 2) (9 / 16) with hv1 | hv1
      · have hv2_nn : 0 ≤ v ^ 2 := sq_nonneg v
        exact ⟨by nlinarith [hs_bd.1, hs_bd.2], by nlinarith [hs_bd.1, hs_bd.2]⟩
      · rcases lt_or_ge (v ^ 2) (9 / 16 + 1 / 4096) with hv2 | hv2
        · exact ⟨by nlinarith [hs_bd.1, hs_bd.2], by nlinarith [hs_bd.1, hs_bd.2]⟩
        · have hs_z : s = 0 := by
            dsimp [s]
            rw [hSymm_one _ (by linarith)]
            ring
          rw [hs_z, mul_zero]
          norm_num
    change 1 / 2 ≤ 1 + 2048 * ((9 / 16 - v ^ 2) * s) ∧
      1 + 2048 * ((9 / 16 - v ^ 2) * s) ≤ 1153
    constructor <;> linarith [hq_bd.1, hq_bd.2]
  have hPhi_sm : ContDiff ℝ (⊤ : ℕ∞) frame6ShearPhi := by
    have heq : frame6ShearPhi = fun v => (3 / 64 : ℝ) * Real.log (phiArg v) := rfl
    rw [heq]
    exact contDiff_const.mul (hPhiArg_sm.log (fun v => by linarith [(hPhiArg_bd v).1]))
  have hPhi_m34 : frame6ShearPhi (-3 / 4) = 0 := by
    unfold frame6ShearPhi
    rw [show (9 / 16 : ℝ) - (-3 / 4 : ℝ) ^ 2 = 0 by norm_num]
    simp
  have hPhi_p34 : frame6ShearPhi (3 / 4) = 0 := by
    unfold frame6ShearPhi
    rw [show (9 / 16 : ℝ) - (3 / 4 : ℝ) ^ 2 = 0 by norm_num]
    simp
  have hPhi_out : ∀ v : ℝ, 7 / 8 ≤ |v| → frame6ShearPhi v = 0 := by
    intro v hv
    have hv2 : (49 / 64 : ℝ) ≤ v ^ 2 := by
      have hsq : (7 / 8 : ℝ) ^ 2 ≤ |v| ^ 2 := by nlinarith
      rw [sq_abs] at hsq
      linarith
    unfold frame6ShearPhi
    rw [hSymm_one ((v ^ 2 - 9 / 16) * 4096) (by linarith)]
    simp
  have hPhi_bd : ∀ v : ℝ, -(3 / 64 : ℝ) < frame6ShearPhi v ∧ frame6ShearPhi v < 3 / 8 := by
    intro v
    have hexp1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    obtain ⟨hg1, hg2⟩ := hPhiArg_bd v
    have hg_pos : 0 < phiArg v := by linarith
    have hlog_lo : -1 < Real.log (phiArg v) := by
      rw [Real.lt_log_iff_exp_lt hg_pos]
      have hprod : Real.exp (-1) * Real.exp 1 = 1 := by
        rw [← Real.exp_add]; norm_num
      have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
      nlinarith
    have hlog_hi : Real.log (phiArg v) < 8 := by
      rw [Real.log_lt_iff_lt_exp hg_pos]
      have hpow : (5 / 2 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
        pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      have hexp8 : (Real.exp 1) ^ 8 = Real.exp 8 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith [show (1153 : ℝ) < (5 / 2 : ℝ) ^ 8 by norm_num]
    change -(3 / 64 : ℝ) < (3 / 64 : ℝ) * Real.log (phiArg v) ∧
      (3 / 64 : ℝ) * Real.log (phiArg v) < 3 / 8
    exact ⟨by linarith, by linarith⟩
  have hSm1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => frame6BoxShear1 q.1 q.2) := by
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ => q.1 - frame6ShearSgn q.1 * frame6ShearPhi q.2)
    exact contDiff_fst.sub ((hSgn_sm.comp contDiff_fst).mul (hPhi_sm.comp contDiff_snd))
  have hId1 : ∀ ut v : ℝ, 5 / 4 ≤ |ut| → frame6BoxShear1 ut v = ut := by
    intro ut v hut
    unfold frame6BoxShear1
    rw [hSgn_supp ut hut, zero_mul, sub_zero]
  have hZero1 : ∀ v u : ℝ, frame6ShearPhi v = 0 → frame6BoxShear1 u v = u := by
    intro v u hv
    unfold frame6BoxShear1
    rw [hv, mul_zero, sub_zero]
  have hPos1 : ∀ v u : ℝ, 0 < deriv (fun t => frame6BoxShear1 t v) u := by
    intro v u
    have hd : HasDerivAt (fun t => frame6BoxShear1 t v)
        (1 - deriv frame6ShearSgn u * frame6ShearPhi v) u := by
      unfold frame6BoxShear1
      exact (hasDerivAt_id u).sub
        (((hSgn_sm.differentiable (by simp) u).hasDerivAt).mul_const (frame6ShearPhi v))
    rw [hd.deriv]
    obtain ⟨hs1, hs2⟩ := hSgn_deriv_bd u
    obtain ⟨hp1, hp2⟩ := hPhi_bd v
    rcases le_or_gt 0 (frame6ShearPhi v) with hphi | hphi
    · nlinarith
    · nlinarith
  have hMono1 : ∀ v : ℝ, StrictMono (fun u => frame6BoxShear1 u v) :=
    fun v => strictMono_of_deriv_pos (hPos1 v)
  have hBox3_sm : ContDiff ℝ (⊤ : ℕ∞) f6sBoxShear3 := by
    have heq : f6sBoxShear3 =
        fun p : ℝ × (ℝ × ℝ) =>
          ((fun q : ℝ × ℝ => frame6BoxShear1 q.1 q.2) (p.1, p.2.1), p.2) := rfl
    rw [heq]
    exact (hSm1.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk contDiff_snd
  have hBox3_inj : Function.Injective f6sBoxShear3 := by
    rintro ⟨u1, w1⟩ ⟨u2, w2⟩ h
    have hw : w1 = w2 := congr_arg Prod.snd h
    subst hw
    have hu : frame6BoxShear1 u1 w1.1 = frame6BoxShear1 u2 w1.1 := congr_arg Prod.fst h
    exact Prod.ext ((hMono1 w1.1).injective hu) rfl
  have hProd_img : ∀ (U : Set ℝ) (W : Set (ℝ × ℝ)),
      (∀ v : ℝ, (fun u => frame6BoxShear1 u v) '' U = U) →
      f6sBoxShear3 '' Set.prod U W = Set.prod U W := by
    intro U W hU
    ext ⟨y, w⟩
    constructor
    · rintro ⟨⟨u, w'⟩, ⟨hu, hw'⟩, heq⟩
      have hw_eq : w' = w := congr_arg Prod.snd heq
      subst hw_eq
      have hy_eq : frame6BoxShear1 u w'.1 = y := congr_arg Prod.fst heq
      refine ⟨?_, hw'⟩
      rw [← hU w'.1]
      exact ⟨u, hu, hy_eq⟩
    · rintro ⟨hy, hw⟩
      rw [← hU w.1] at hy
      rcases hy with ⟨u, hu, hfu⟩
      exact ⟨(u, w), ⟨hu, hw⟩, Prod.ext hfu rfl⟩
  have hBox3_open : f6sBoxShear3 '' openBandBox3 = openBandBox3 := by
    unfold openBandBox3
    apply hProd_img
    intro v
    have hcont : Continuous (fun u => frame6BoxShear1 u v) :=
      (hSm1.comp (contDiff_id.prodMk contDiff_const)).continuous
    have h := ContinuousOn.image_Ioo_of_strictMonoOn (by norm_num : (-2 : ℝ) ≤ 2)
      hcont.continuousOn ((hMono1 v).strictMonoOn _)
    rw [hId1 (-2) v (by norm_num), hId1 2 v (by norm_num)] at h
    exact h
  have hBox3_comp :
      f6sBoxShear3 '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
        (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) =
      Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
        (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
    apply hProd_img
    intro v
    have hcont : Continuous (fun u => frame6BoxShear1 u v) :=
      (hSm1.comp (contDiff_id.prodMk contDiff_const)).continuous
    have h := ContinuousOn.image_Icc_of_monotoneOn (by norm_num : (-5 / 4 : ℝ) ≤ 5 / 4)
      hcont.continuousOn ((hMono1 v).monotone.monotoneOn _)
    rw [hId1 (-5 / 4) v (by norm_num), hId1 (5 / 4) v (by norm_num)] at h
    exact h
  have hBox3_fderiv : ∀ p : ℝ × (ℝ × ℝ),
      let D := fderiv ℝ f6sBoxShear3 p
      0 < deriv (fun u => frame6BoxShear1 u p.2.1) p.1 ∧
      D (1, (0, 0)) = (deriv (fun u => frame6BoxShear1 u p.2.1) p.1, (0, 0)) ∧
      D (0, (1, 0)) = (deriv (fun v => frame6BoxShear1 p.1 v) p.2.1, (1, 0)) ∧
      D (0, (0, 1)) = (0, (0, 1)) := by
    rintro ⟨u0, ⟨v0, z0⟩⟩
    dsimp only
    have hFp : HasFDerivAt f6sBoxShear3 (fderiv ℝ f6sBoxShear3 (u0, (v0, z0))) (u0, (v0, z0)) :=
      (hBox3_sm.differentiable (by simp) (u0, (v0, z0))).hasFDerivAt
    have hdu_sm : ContDiff ℝ (⊤ : ℕ∞) (fun u => frame6BoxShear1 u v0) :=
      hSm1.comp (contDiff_id.prodMk contDiff_const)
    have hdv_sm : ContDiff ℝ (⊤ : ℕ∞) (fun v => frame6BoxShear1 u0 v) :=
      hSm1.comp (contDiff_const.prodMk contDiff_id)
    have hD1 : (fderiv ℝ f6sBoxShear3 (u0, (v0, z0))) (1, (0, 0)) =
        (deriv (fun u => frame6BoxShear1 u v0) u0, (0, 0)) := by
      have h_γ1 : HasDerivAt (fun t : ℝ => (t, (v0, z0))) (1, (0, 0)) u0 :=
        (hasDerivAt_id u0).prodMk ((hasDerivAt_const u0 v0).prodMk (hasDerivAt_const u0 z0))
      have h_lhs := HasFDerivAt.comp_hasDerivAt u0 hFp h_γ1
      have h_rhs : HasDerivAt (f6sBoxShear3 ∘ fun t : ℝ => (t, (v0, z0)))
          (deriv (fun u => frame6BoxShear1 u v0) u0, (0, 0)) u0 :=
        ((hdu_sm.differentiable (by simp) u0).hasDerivAt).prodMk
          ((hasDerivAt_const u0 v0).prodMk (hasDerivAt_const u0 z0))
      exact h_lhs.unique h_rhs
    have hD2 : (fderiv ℝ f6sBoxShear3 (u0, (v0, z0))) (0, (1, 0)) =
        (deriv (fun v => frame6BoxShear1 u0 v) v0, (1, 0)) := by
      have h_γ2 : HasDerivAt (fun t : ℝ => (u0, (t, z0))) (0, (1, 0)) v0 :=
        (hasDerivAt_const v0 u0).prodMk ((hasDerivAt_id v0).prodMk (hasDerivAt_const v0 z0))
      have h_lhs := HasFDerivAt.comp_hasDerivAt v0 hFp h_γ2
      have h_rhs : HasDerivAt (f6sBoxShear3 ∘ fun t : ℝ => (u0, (t, z0)))
          (deriv (fun v => frame6BoxShear1 u0 v) v0, (1, 0)) v0 :=
        ((hdv_sm.differentiable (by simp) v0).hasDerivAt).prodMk
          ((hasDerivAt_id v0).prodMk (hasDerivAt_const v0 z0))
      exact h_lhs.unique h_rhs
    have hD3 : (fderiv ℝ f6sBoxShear3 (u0, (v0, z0))) (0, (0, 1)) = (0, (0, 1)) := by
      have h_γ3 : HasDerivAt (fun t : ℝ => (u0, (v0, t))) (0, (0, 1)) z0 :=
        (hasDerivAt_const z0 u0).prodMk ((hasDerivAt_const z0 v0).prodMk (hasDerivAt_id z0))
      have h_lhs := HasFDerivAt.comp_hasDerivAt z0 hFp h_γ3
      have h_rhs : HasDerivAt (f6sBoxShear3 ∘ fun t : ℝ => (u0, (v0, t))) (0, (0, 1)) z0 :=
        (hasDerivAt_const z0 (frame6BoxShear1 u0 v0)).prodMk
          ((hasDerivAt_const z0 v0).prodMk (hasDerivAt_id z0))
      exact h_lhs.unique h_rhs
    exact ⟨hPos1 v0 u0, hD1, hD2, hD3⟩
  have hAng : ∀ δ : ℝ, 0 < δ → δ < Real.pi / 4 →
      ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => f6sAngleShear δ q.1 q.2) ∧
      (∀ θ v : ℝ, f6sAngleShear δ (θ + 2 * Real.pi) v = f6sAngleShear δ θ v + 2 * Real.pi) ∧
      (∀ v θ : ℝ, 0 < deriv (fun u => f6sAngleShear δ u v) θ) ∧
      (∀ v θ : ℝ, frame6ShearPhi v = 0 → f6sAngleShear δ θ v = θ) ∧
      (∀ θ v : ℝ, (∀ k : ℤ, (5 / 4) * δ ≤ |θ - 2 * Real.pi * (k : ℝ)|) →
        f6sAngleShear δ θ v = θ) := by
    intro δ hδ_pos hδ_lt
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hUnbr : ∀ θ v : ℝ,
        f6sAngleShear δ θ v =
          2 * Real.pi * (Int.floor (θ / (2 * Real.pi) + 1 / 2) : ℝ) +
            δ * frame6BoxShear1
              ((θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi) + 1 / 2) : ℝ)) / δ) v := by
      intro θ v
      dsimp only [f6sAngleShear]
      set k : ℤ := Int.floor (θ / (2 * Real.pi) + 1 / 2)
      set θ_sym : ℝ := θ - 2 * Real.pi * (k : ℝ)
      split_ifs with h_if
      · rfl
      · have h54 : (5 / 4) * δ ≤ |θ_sym| := by linarith
        have hdiv : 5 / 4 ≤ |θ_sym / δ| := by
          rw [abs_div, abs_of_pos hδ_pos, le_div_iff₀ hδ_pos]
          exact h54
        rw [hId1 (θ_sym / δ) v hdiv, mul_div_cancel₀ θ_sym hδ_ne]
    have hPer : ∀ θ v : ℝ,
        f6sAngleShear δ (θ + 2 * Real.pi) v = f6sAngleShear δ θ v + 2 * Real.pi := by
      intro θ v
      rw [hUnbr, hUnbr]
      have harg : (θ + 2 * Real.pi) / (2 * Real.pi) + 1 / 2 =
          (θ / (2 * Real.pi) + 1 / 2) + 1 := by
        field_simp [hpi_ne]; ring
      rw [harg, Int.floor_add_one]
      have hsym : (θ + 2 * Real.pi) -
          2 * Real.pi * ((Int.floor (θ / (2 * Real.pi) + 1 / 2) + 1 : ℤ) : ℝ) =
          θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi) + 1 / 2) : ℝ) := by
        push_cast; ring
      rw [hsym]
      push_cast
      ring
    have hZero : ∀ v θ : ℝ, frame6ShearPhi v = 0 → f6sAngleShear δ θ v = θ := by
      intro v θ hv
      rw [hUnbr, hZero1 v _ hv, mul_div_cancel₀ _ hδ_ne]
      ring
    have hOut : ∀ θ v : ℝ,
        (∀ k : ℤ, (5 / 4) * δ ≤ |θ - 2 * Real.pi * (k : ℝ)|) →
        f6sAngleShear δ θ v = θ := by
      intro θ v hk
      rw [hUnbr]
      set k : ℤ := Int.floor (θ / (2 * Real.pi) + 1 / 2)
      have hdiv : 5 / 4 ≤ |(θ - 2 * Real.pi * (k : ℝ)) / δ| := by
        rw [abs_div, abs_of_pos hδ_pos, le_div_iff₀ hδ_pos]
        exact hk k
      rw [hId1 _ v hdiv, mul_div_cancel₀ _ hδ_ne]
      ring
    have hChart : ∀ θ0 v0 : ℝ,
        ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => f6sAngleShear δ q.1 q.2) (θ0, v0) ∧
        0 < deriv (fun u => f6sAngleShear δ u v0) θ0 := by
      intro θ0 v0
      let k0 : ℤ := Int.floor (θ0 / (2 * Real.pi) + 1 / 2)
      have hk0_le : (k0 : ℝ) ≤ θ0 / (2 * Real.pi) + 1 / 2 :=
        Int.floor_le (θ0 / (2 * Real.pi) + 1 / 2)
      have hk0_lt : θ0 / (2 * Real.pi) + 1 / 2 < (k0 : ℝ) + 1 :=
        Int.lt_floor_add_one (θ0 / (2 * Real.pi) + 1 / 2)
      have hθ0_lo : -Real.pi ≤ θ0 - 2 * Real.pi * (k0 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hk0_le h2pi_pos.le
        have hlin : (θ0 / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) = θ0 + Real.pi := by
          field_simp [hpi_ne]
        linarith
      have hθ0_hi : θ0 - 2 * Real.pi * (k0 : ℝ) < Real.pi := by
        have hmul := mul_lt_mul_of_pos_right hk0_lt h2pi_pos
        have hlin : (θ0 / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) = θ0 + Real.pi := by
          field_simp [hpi_ne]
        linarith
      rcases lt_or_ge |θ0 - 2 * Real.pi * (k0 : ℝ)| (3 * Real.pi / 4) with h_in | h_far
      · have hFloor_loc : ∀ θ : ℝ, |θ - 2 * Real.pi * (k0 : ℝ)| < Real.pi →
            Int.floor (θ / (2 * Real.pi) + 1 / 2) = k0 := by
          intro θ hθ
          obtain ⟨h1, h2⟩ := abs_lt.mp hθ
          rw [Int.floor_eq_iff]
          have hrew : θ / (2 * Real.pi) + 1 / 2 =
              (k0 : ℝ) + (θ - 2 * Real.pi * (k0 : ℝ) + Real.pi) / (2 * Real.pi) := by
            field_simp [hpi_ne]; ring
          rw [hrew]
          have hpos_num : 0 < (θ - 2 * Real.pi * (k0 : ℝ) + Real.pi) / (2 * Real.pi) :=
            div_pos (by linarith) h2pi_pos
          have hlt_num : (θ - 2 * Real.pi * (k0 : ℝ) + Real.pi) / (2 * Real.pi) < 1 :=
            (div_lt_one h2pi_pos).mpr (by linarith)
          exact ⟨by linarith, by linarith⟩
        let F2 : ℝ × ℝ → ℝ := fun q =>
          2 * Real.pi * (k0 : ℝ) +
            δ * frame6BoxShear1 ((q.1 - 2 * Real.pi * (k0 : ℝ)) / δ) q.2
        have hF2_sm : ContDiff ℝ (⊤ : ℕ∞) F2 :=
          contDiff_const.add (contDiff_const.mul
            (hSm1.comp (((contDiff_fst.sub contDiff_const).div_const δ).prodMk contDiff_snd)))
        let U2 : Set (ℝ × ℝ) := {q | |q.1 - 2 * Real.pi * (k0 : ℝ)| < Real.pi}
        have hU2_open : IsOpen U2 :=
          isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const
        have hq0_U2 : (θ0, v0) ∈ U2 := by
          change |θ0 - 2 * Real.pi * (k0 : ℝ)| < Real.pi
          linarith [Real.pi_pos]
        have heq2 : ∀ q ∈ U2, f6sAngleShear δ q.1 q.2 = F2 q := by
          intro q hq
          rw [hUnbr, hFloor_loc q.1 hq]
        have hCD : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => f6sAngleShear δ q.1 q.2) (θ0, v0) :=
          hF2_sm.contDiffAt.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (hU2_open.mem_nhds hq0_U2) heq2)
        let U1 : Set ℝ := {u | |u - 2 * Real.pi * (k0 : ℝ)| < Real.pi}
        have hU1_open : IsOpen U1 :=
          isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const
        have hθ0_U1 : θ0 ∈ U1 := hq0_U2
        let f1 : ℝ → ℝ := fun u =>
          2 * Real.pi * (k0 : ℝ) +
            δ * frame6BoxShear1 ((u - 2 * Real.pi * (k0 : ℝ)) / δ) v0
        have heq1 : ∀ u ∈ U1, f6sAngleShear δ u v0 = f1 u :=
          fun u hu => heq2 (u, v0) hu
        have hder_eq : deriv (fun u => f6sAngleShear δ u v0) θ0 = deriv f1 θ0 :=
          Filter.EventuallyEq.deriv_eq
            (Filter.eventuallyEq_of_mem (hU1_open.mem_nhds hθ0_U1) heq1)
        let u_sc : ℝ := (θ0 - 2 * Real.pi * (k0 : ℝ)) / δ
        have hdu_sm : ContDiff ℝ (⊤ : ℕ∞) (fun t => frame6BoxShear1 t v0) :=
          hSm1.comp (contDiff_id.prodMk contDiff_const)
        have hdf1 : HasDerivAt f1
            (0 + δ * (deriv (fun t => frame6BoxShear1 t v0) u_sc * ((1 : ℝ) / δ))) θ0 := by
          have h_inner : HasDerivAt (fun u : ℝ => (u - 2 * Real.pi * (k0 : ℝ)) / δ)
              ((1 : ℝ) / δ) θ0 :=
            ((hasDerivAt_id θ0).sub_const (2 * Real.pi * (k0 : ℝ))).div_const δ
          have h_outer : HasDerivAt (fun t => frame6BoxShear1 t v0)
              (deriv (fun t => frame6BoxShear1 t v0) u_sc) u_sc :=
            (hdu_sm.differentiable (by simp) u_sc).hasDerivAt
          have h_comp := HasDerivAt.comp θ0 h_outer h_inner
          exact (hasDerivAt_const θ0 (2 * Real.pi * (k0 : ℝ))).add (h_comp.const_mul δ)
        have hPos_loc : 0 < deriv (fun u => f6sAngleShear δ u v0) θ0 := by
          rw [hder_eq, hdf1.deriv]
          have hcancel :
              0 + δ * (deriv (fun t => frame6BoxShear1 t v0) u_sc * ((1 : ℝ) / δ)) =
                deriv (fun t => frame6BoxShear1 t v0) u_sc := by
            field_simp [hδ_ne]; ring
          rw [hcancel]
          exact hPos1 v0 u_sc
        exact ⟨hCD, hPos_loc⟩
      · have hAll_m : ∀ m : ℤ, 3 * Real.pi / 4 ≤ |θ0 - 2 * Real.pi * (m : ℝ)| := by
          intro m
          rcases lt_trichotomy m k0 with hm | rfl | hm
          · have hm_le : m ≤ k0 - 1 := by omega
            have hmr : (m : ℝ) ≤ (k0 : ℝ) - 1 := by exact_mod_cast hm_le
            have hpos : 3 * Real.pi / 4 ≤ θ0 - 2 * Real.pi * (m : ℝ) := by
              nlinarith [Real.pi_pos]
            exact le_trans hpos (le_abs_self _)
          · exact h_far
          · have hm_ge : k0 + 1 ≤ m := by omega
            have hmr : (k0 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_ge
            have hneg : 3 * Real.pi / 4 ≤ -(θ0 - 2 * Real.pi * (m : ℝ)) := by
              nlinarith [Real.pi_pos]
            exact le_trans hneg (neg_le_abs _)
        have hLoc_id : ∀ θ v : ℝ, |θ - θ0| < Real.pi / 4 → f6sAngleShear δ θ v = θ := by
          intro θ v hθ
          apply hOut
          intro m
          have htri : |θ0 - 2 * Real.pi * (m : ℝ)| ≤
              |θ0 - θ| + |θ - 2 * Real.pi * (m : ℝ)| := by
            have h := abs_add_le (θ0 - θ) (θ - 2 * Real.pi * (m : ℝ))
            rwa [show (θ0 - θ) + (θ - 2 * Real.pi * (m : ℝ)) =
              θ0 - 2 * Real.pi * (m : ℝ) by ring] at h
          rw [abs_sub_comm θ0 θ] at htri
          linarith [hAll_m m, Real.pi_pos]
        let U2 : Set (ℝ × ℝ) := {q | |q.1 - θ0| < Real.pi / 4}
        have hU2_open : IsOpen U2 :=
          isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const
        have hq0_U2 : (θ0, v0) ∈ U2 := by
          change |θ0 - θ0| < Real.pi / 4
          rw [sub_self, abs_zero]
          linarith [Real.pi_pos]
        have heq2 : ∀ q ∈ U2, f6sAngleShear δ q.1 q.2 = q.1 :=
          fun q hq => hLoc_id q.1 q.2 hq
        have hCD : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => f6sAngleShear δ q.1 q.2) (θ0, v0) :=
          contDiff_fst.contDiffAt.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (hU2_open.mem_nhds hq0_U2) heq2)
        let U1 : Set ℝ := {u | |u - θ0| < Real.pi / 4}
        have hU1_open : IsOpen U1 :=
          isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const
        have hθ0_U1 : θ0 ∈ U1 := hq0_U2
        have heq1 : ∀ u ∈ U1, f6sAngleShear δ u v0 = id u :=
          fun u hu => hLoc_id u v0 hu
        have hder_eq : deriv (fun u => f6sAngleShear δ u v0) θ0 = deriv id θ0 :=
          Filter.EventuallyEq.deriv_eq
            (Filter.eventuallyEq_of_mem (hU1_open.mem_nhds hθ0_U1) heq1)
        have hPos_loc : 0 < deriv (fun u => f6sAngleShear δ u v0) θ0 := by
          rw [hder_eq, (hasDerivAt_id θ0).deriv]
          exact one_pos
        exact ⟨hCD, hPos_loc⟩
    exact ⟨contDiff_iff_contDiffAt.mpr (fun q => (hChart q.1 q.2).1),
      hPer, fun v θ => (hChart θ v).2, hZero, hOut⟩
  exact ⟨hBox3_sm, hBox3_inj, hBox3_open, hBox3_comp, hBox3_fderiv,
    hMono1, hId1, hPhi_m34, hPhi_p34, hPhi_out, hAng⟩


theorem f6s_unsheared_betabox_embedding_and_avoidance (hEnv : ∀ (V : List R3) (ε : ℝ),
      3 ≤ V.length → 0 < ε → ε ≤ 1 / 4 →
      Set.range (smoothCornerRound V ε) ⊆
        plPolyImage V ∪ ⋃ k : Fin V.length, cornerTri V ε k)
    (G₆ : Knot)
    (hG6 : G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) frame6BetaBox ∧
    Set.InjOn frame6BetaBox openBandBox3 ∧
    (∀ p ∈ openBandBox3,
      let L := fderiv ℝ frame6BetaBox p
      0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) ∧
    Disjoint (frame6BetaBox '' openBandBox3) (rbgTorus3 ∪ Set.range G₆.curve) ∧
    Disjoint (frame6BetaBox '' openBandBox3)
      (frame6Tau2 '' Set.prod Set.univ (openDisk2 (1 / 16))) :=
by
  have hSymm_sm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    have htr : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition :=
      (@Real.smoothTransition.contDiff (⊤ : ℕ∞))
    exact ((htr.add contDiff_const).sub (htr.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymm_bdd : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    unfold symmStep
    constructor <;> linarith
  have hBox_sm : ContDiff ℝ (⊤ : ℕ∞) frame6BetaBox := by
    have hu : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => p.1) := contDiff_fst
    have hv : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => p.2.1) :=
      contDiff_fst.comp contDiff_snd
    have hzb : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => p.2.2) :=
      contDiff_snd.comp contDiff_snd
    have hchi : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => symmStep (p.2.1 + 1 / 2)) :=
      hSymm_sm.comp (hv.add contDiff_const)
    have hrfac : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => (3 / 4 : ℝ) - (1 / 16) * p.2.2) :=
      contDiff_const.sub (contDiff_const.mul hzb)
    have hth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => frame6Delta2 * p.1) :=
      contDiff_const.mul hu
    let F₀ : ℝ × (ℝ × ℝ) → ℝ := fun p =>
      let u := p.1
      let v := p.2.1
      let zb := p.2.2
      let chi := symmStep (v + 1 / 2)
      let rfac := 3 / 4 - (1 / 16) * zb
      rfac * ((1 - chi) + chi * Real.cos (frame6Delta2 * u))
    let F₁ : ℝ × (ℝ × ℝ) → ℝ := fun p =>
      let u := p.1
      let v := p.2.1
      let zb := p.2.2
      let chi := symmStep (v + 1 / 2)
      let rfac := 3 / 4 - (1 / 16) * zb
      (1 - chi) * (1 / 16 + (3 / 4) * frame6Delta2 * u) +
        chi * rfac * Real.sin (frame6Delta2 * u)
    let F₂ : ℝ × (ℝ × ℝ) → ℝ := fun p => (3 / 16) * (1 - p.2.1)
    have hF₀ : ContDiff ℝ (⊤ : ℕ∞) F₀ :=
      hrfac.mul ((contDiff_const.sub hchi).add (hchi.mul (Real.contDiff_cos.comp hth)))
    have hF₁ : ContDiff ℝ (⊤ : ℕ∞) F₁ :=
      ((contDiff_const.sub hchi).mul
        (contDiff_const.add (contDiff_const.mul hu))).add
        ((hchi.mul hrfac).mul (Real.contDiff_sin.comp hth))
    have hF₂ : ContDiff ℝ (⊤ : ℕ∞) F₂ :=
      contDiff_const.mul (contDiff_const.sub hv)
    let g : ℝ × (ℝ × ℝ) → (Fin 3 → ℝ) := fun p i =>
      if i.val = 0 then F₀ p
      else if i.val = 1 then F₁ p
      else F₂ p
    have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · exact hF₀
      · exact hF₁
      · exact hF₂
    have heq : frame6BetaBox =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm ∘ g := by
      funext p; rfl
    rw [heq]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp hg
  have hU_trig : ∀ u : ℝ, -2 < u → u < 2 →
      -(1 / 2048 : ℝ) < frame6Delta2 * u ∧
      frame6Delta2 * u < 1 / 2048 ∧
      -(Real.pi / 2) < frame6Delta2 * u ∧
      frame6Delta2 * u < Real.pi / 2 ∧
      0 < Real.cos (frame6Delta2 * u) ∧
      Real.cos (frame6Delta2 * u) ≤ 1 ∧
      -(1 / 2048 : ℝ) < Real.sin (frame6Delta2 * u) ∧
      Real.sin (frame6Delta2 * u) < 1 / 2048 := by
    intro u hu1 hu2
    have hth1 : -(1 / 2048 : ℝ) < frame6Delta2 * u := by
      unfold frame6Delta2; linarith
    have hth2 : frame6Delta2 * u < 1 / 2048 := by
      unfold frame6Delta2; linarith
    have hpi1 : -(Real.pi / 2) < frame6Delta2 * u := by
      linarith [Real.pi_gt_three]
    have hpi2 : frame6Delta2 * u < Real.pi / 2 := by
      linarith [Real.pi_gt_three]
    have hcos_pos : 0 < Real.cos (frame6Delta2 * u) :=
      Real.cos_pos_of_mem_Ioo ⟨hpi1, hpi2⟩
    have hcos_le : Real.cos (frame6Delta2 * u) ≤ 1 :=
      Real.cos_le_one (frame6Delta2 * u)
    have habs_th : |frame6Delta2 * u| < 1 / 2048 := abs_lt.mpr ⟨hth1, hth2⟩
    have habs_sin : |Real.sin (frame6Delta2 * u)| < 1 / 2048 :=
      lt_of_le_of_lt Real.abs_sin_le_abs habs_th
    obtain ⟨hsin1, hsin2⟩ := abs_lt.mp habs_sin
    exact ⟨hth1, hth2, hpi1, hpi2, hcos_pos, hcos_le, hsin1, hsin2⟩
  have hD_bdd : ∀ (u chi : ℝ), -2 < u → u < 2 → 0 ≤ chi → chi ≤ 1 →
      0 < (1 - chi) + chi * Real.cos (frame6Delta2 * u) ∧
      (1 - chi) + chi * Real.cos (frame6Delta2 * u) ≤ 1 := by
    intro u chi hu1 hu2 hchi0 hchi1
    obtain ⟨_, _, _, _, hcos_pos, hcos_le, _, _⟩ := hU_trig u hu1 hu2
    constructor
    · by_cases hhalf : chi ≤ 1 / 2
      · have hprod : 0 ≤ chi * Real.cos (frame6Delta2 * u) := mul_nonneg hchi0 hcos_pos.le
        linarith
      · have hchi_pos : 0 < chi := by linarith
        have hprod : 0 < chi * Real.cos (frame6Delta2 * u) := mul_pos hchi_pos hcos_pos
        linarith
    · nlinarith
  have hBox_inj : Set.InjOn frame6BetaBox openBandBox3 := by
    rintro ⟨u₁, v₁, z₁⟩ hp₁ ⟨u₂, v₂, z₂⟩ hp₂ heq
    have hu₁_lo : -2 < u₁ := hp₁.1.1
    have hu₁_hi : u₁ < 2 := hp₁.1.2
    have hz₁_lo : -1 < z₁ := hp₁.2.2.1
    have hz₁_hi : z₁ < 1 := hp₁.2.2.2
    have hu₂_lo : -2 < u₂ := hp₂.1.1
    have hu₂_hi : u₂ < 2 := hp₂.1.2
    have hz₂_lo : -1 < z₂ := hp₂.2.2.1
    have hz₂_hi : z₂ < 1 := hp₂.2.2.2
    have hz_coord : (frame6BetaBox (u₁, (v₁, z₁))) 2 = (frame6BetaBox (u₂, (v₂, z₂))) 2 :=
      congr_arg (fun q : R3 => q 2) heq
    change (3 / 16 : ℝ) * (1 - v₁) = (3 / 16 : ℝ) * (1 - v₂) at hz_coord
    have hv_eq : v₁ = v₂ := by linarith
    subst hv_eq
    have h_not_lt : ∀ a₁ a₂ b₁ b₂ : ℝ,
        -2 < a₁ → a₁ < a₂ → a₂ < 2 →
        -1 < b₁ → b₁ < 1 → -1 < b₂ → b₂ < 1 →
        frame6BetaBox (a₁, (v₁, b₁)) = frame6BetaBox (a₂, (v₁, b₂)) → False := by
      intro a₁ a₂ b₁ b₂ ha₁ ha₁₂ ha₂ hb₁_lo hb₁_hi hb₂_lo hb₂_hi h_eq
      set chi := symmStep (v₁ + 1 / 2)
      obtain ⟨hchi0, hchi1⟩ := hSymm_bdd (v₁ + 1 / 2)
      set θ₁ := frame6Delta2 * a₁
      set θ₂ := frame6Delta2 * a₂
      set r₁ := (3 / 4 : ℝ) - (1 / 16) * b₁
      set r₂ := (3 / 4 : ℝ) - (1 / 16) * b₂
      set D₁ := (1 - chi) + chi * Real.cos θ₁
      set D₂ := (1 - chi) + chi * Real.cos θ₂
      have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
      have hD₁_pos : 0 < D₁ := (hD_bdd a₁ chi ha₁ (lt_trans ha₁₂ ha₂) hchi0 hchi1).1
      have hD₂_pos : 0 < D₂ := (hD_bdd a₂ chi (lt_trans ha₁ ha₁₂) ha₂ hchi0 hchi1).1
      obtain ⟨_, _, hθ₁_pi1, hθ₁_pi2, _, _, _, _⟩ :=
        hU_trig a₁ ha₁ (lt_trans ha₁₂ ha₂)
      obtain ⟨_, _, hθ₂_pi1, hθ₂_pi2, _, _, _, _⟩ :=
        hU_trig a₂ (lt_trans ha₁ ha₁₂) ha₂
      have hθ_lt : θ₁ < θ₂ := by
        dsimp [θ₁, θ₂]; unfold frame6Delta2; linarith
      have hθ_sub_pos : 0 < θ₂ - θ₁ := sub_pos.mpr hθ_lt
      have hθ_sub_pi : θ₂ - θ₁ < Real.pi := by
        linarith [Real.pi_gt_three]
      have hsin_lt : Real.sin θ₁ < Real.sin θ₂ :=
        Real.strictMonoOn_sin ⟨hθ₁_pi1.le, hθ₁_pi2.le⟩ ⟨hθ₂_pi1.le, hθ₂_pi2.le⟩ hθ_lt
      have hsin_diff_pos : 0 < Real.sin θ₂ - Real.sin θ₁ := sub_pos.mpr hsin_lt
      have hsin_sub_pos : 0 < Real.sin (θ₂ - θ₁) :=
        Real.sin_pos_of_pos_of_lt_pi hθ_sub_pos hθ_sub_pi
      have hX : (frame6BetaBox (a₁, (v₁, b₁))) 0 = (frame6BetaBox (a₂, (v₁, b₂))) 0 :=
        congr_arg (fun q : R3 => q 0) h_eq
      change r₁ * D₁ = r₂ * D₂ at hX
      have hY : (frame6BetaBox (a₁, (v₁, b₁))) 1 = (frame6BetaBox (a₂, (v₁, b₂))) 1 :=
        congr_arg (fun q : R3 => q 1) h_eq
      change (1 - chi) * (1 / 16 + (3 / 4) * frame6Delta2 * a₁) + chi * r₁ * Real.sin θ₁ =
        (1 - chi) * (1 / 16 + (3 / 4) * frame6Delta2 * a₂) + chi * r₂ * Real.sin θ₂ at hY
      set A := (3 / 4 : ℝ) * (θ₂ - θ₁) * D₁ * D₂
      set B := (r₁ * D₁) * (Real.sin θ₂ - Real.sin θ₁)
      set C := (r₁ * D₁) * Real.sin (θ₂ - θ₁)
      have hA_pos : 0 < A := by dsimp [A]; positivity
      have hB_pos : 0 < B := by dsimp [B]; positivity
      have hC_pos : 0 < C := by dsimp [C]; positivity
      have h_id : (0 : ℝ) = (1 - chi) * A + chi * (1 - chi) * B + chi ^ 2 * C := by
        calc (0 : ℝ)
          _ = (((1 - chi) * (1 / 16 + (3 / 4) * frame6Delta2 * a₂) + chi * r₂ * Real.sin θ₂) -
               ((1 - chi) * (1 / 16 + (3 / 4) * frame6Delta2 * a₁) + chi * r₁ * Real.sin θ₁)) *
              D₁ * D₂ := by
                rw [hY, sub_self, zero_mul, zero_mul]
          _ = (1 - chi) * (3 / 4) * (θ₂ - θ₁) * D₁ * D₂ +
              chi * (r₂ * D₂) * Real.sin θ₂ * D₁ -
              chi * (r₁ * D₁) * Real.sin θ₁ * D₂ := by
                dsimp [θ₁, θ₂]; ring
          _ = (1 - chi) * (3 / 4) * (θ₂ - θ₁) * D₁ * D₂ +
              (r₁ * D₁) * chi * (Real.sin θ₂ * D₁ - Real.sin θ₁ * D₂) := by
                rw [← hX]; ring
          _ = (1 - chi) * A + chi * (1 - chi) * B + chi ^ 2 * C := by
                dsimp [A, B, C, D₁, D₂]
                rw [Real.sin_sub θ₂ θ₁]
                ring
      have hmid_nn : 0 ≤ chi * (1 - chi) * B :=
        mul_nonneg (mul_nonneg hchi0 (by linarith)) hB_pos.le
      by_cases hhalf : chi ≤ 1 / 2
      · have hC_nn : 0 ≤ chi ^ 2 * C := mul_nonneg (sq_nonneg chi) hC_pos.le
        have hA_lo : (1 / 2 : ℝ) * A ≤ (1 - chi) * A := by nlinarith
        linarith
      · have hA_nn : 0 ≤ (1 - chi) * A := mul_nonneg (by linarith) hA_pos.le
        have hchi_sq : (1 / 4 : ℝ) ≤ chi ^ 2 := by nlinarith
        have hC_lo : (1 / 4 : ℝ) * C ≤ chi ^ 2 * C := by nlinarith
        linarith
    have hu_eq : u₁ = u₂ := by
      rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
      · exfalso
        exact h_not_lt u₁ u₂ z₁ z₂ hu₁_lo hlt hu₂_hi hz₁_lo hz₁_hi hz₂_lo hz₂_hi heq
      · rfl
      · exfalso
        exact h_not_lt u₂ u₁ z₂ z₁ hu₂_lo hgt hu₁_hi hz₂_lo hz₂_hi hz₁_lo hz₁_hi heq.symm
    subst hu_eq
    have hX0 : (frame6BetaBox (u₁, (v₁, z₁))) 0 = (frame6BetaBox (u₁, (v₁, z₂))) 0 :=
      congr_arg (fun q : R3 => q 0) heq
    set chi := symmStep (v₁ + 1 / 2)
    obtain ⟨hchi0, hchi1⟩ := hSymm_bdd (v₁ + 1 / 2)
    set D₁ := (1 - chi) + chi * Real.cos (frame6Delta2 * u₁)
    have hD₁_pos : 0 < D₁ := (hD_bdd u₁ chi hu₁_lo hu₁_hi hchi0 hchi1).1
    change ((3 / 4 : ℝ) - (1 / 16) * z₁) * D₁ = ((3 / 4 : ℝ) - (1 / 16) * z₂) * D₁ at hX0
    have hr_eq : (3 / 4 : ℝ) - (1 / 16) * z₁ = (3 / 4 : ℝ) - (1 / 16) * z₂ :=
      mul_right_cancel₀ (ne_of_gt hD₁_pos) hX0
    have hz_eq : z₁ = z₂ := by linarith
    subst hz_eq
    rfl
  have hBox_det : ∀ p ∈ openBandBox3,
      let L := fderiv ℝ frame6BetaBox p
      0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) := by
    rintro ⟨u, v, zb⟩ hp
    set L := fderiv ℝ frame6BetaBox (u, (v, zb))
    set chi := symmStep (v + 1 / 2)
    set r := (3 / 4 : ℝ) - (1 / 16) * zb
    set θ := frame6Delta2 * u
    have hfd : HasFDerivAt frame6BetaBox L (u, (v, zb)) :=
      (hBox_sm.differentiable (by simp) (u, (v, zb))).hasFDerivAt
    have hLine1 : HasDerivAt (fun t : ℝ => (t, (v, zb))) (1, (0, 0)) u :=
      (hasDerivAt_id' u).prodMk (hasDerivAt_const u (v, zb))
    have hLine2 : HasDerivAt (fun t : ℝ => (u, (t, zb))) (0, (1, 0)) v :=
      (hasDerivAt_const v u).prodMk ((hasDerivAt_id' v).prodMk (hasDerivAt_const v zb))
    have hLine3 : HasDerivAt (fun t : ℝ => (u, (v, t))) (0, (0, 1)) zb :=
      (hasDerivAt_const zb u).prodMk ((hasDerivAt_const zb v).prodMk (hasDerivAt_id' zb))
    have hth_d : HasDerivAt (fun t : ℝ => frame6Delta2 * t) frame6Delta2 u := by
      simpa using (hasDerivAt_id' u).const_mul frame6Delta2
    have hcos_d : HasDerivAt (fun t : ℝ => Real.cos (frame6Delta2 * t))
        (-Real.sin θ * frame6Delta2) u :=
      (Real.hasDerivAt_cos θ).comp u hth_d
    have hsin_d : HasDerivAt (fun t : ℝ => Real.sin (frame6Delta2 * t))
        (Real.cos θ * frame6Delta2) u :=
      (Real.hasDerivAt_sin θ).comp u hth_d
    have hr_d : HasDerivAt (fun t : ℝ => (3 / 4 : ℝ) - (1 / 16) * t) (-(1 / 16 : ℝ)) zb := by
      have hsub := (hasDerivAt_const zb (3 / 4 : ℝ)).sub ((hasDerivAt_id' zb).const_mul (1 / 16 : ℝ))
      convert hsub using 1
      ring
    have hfd1 : HasFDerivAt frame6BetaBox L ((fun t : ℝ => (t, (v, zb))) u) := hfd
    have hfd2 : HasFDerivAt frame6BetaBox L ((fun t : ℝ => (u, (t, zb))) v) := hfd
    have hfd3 : HasFDerivAt frame6BetaBox L ((fun t : ℝ => (u, (v, t))) zb) := hfd
    have hL1 := HasFDerivAt.comp_hasDerivAt u hfd1 hLine1
    have hL2 := HasFDerivAt.comp_hasDerivAt v hfd2 hLine2
    have hL3 := HasFDerivAt.comp_hasDerivAt zb hfd3 hLine3
    have h10 : (L (1, (0, 0))) 0 = -r * chi * frame6Delta2 * Real.sin θ := by
      have hp10 := (inscribedProjR3 0).hasFDerivAt.comp_hasDerivAt u hL1
      have hs10 : HasDerivAt (fun t : ℝ => r * ((1 - chi) + chi * Real.cos (frame6Delta2 * t)))
          (r * (0 + chi * (-Real.sin θ * frame6Delta2))) u :=
        ((hasDerivAt_const u (1 - chi)).add (hcos_d.const_mul chi)).const_mul r
      have heq : (L (1, (0, 0))) 0 = r * (0 + chi * (-Real.sin θ * frame6Delta2)) :=
        hp10.unique hs10
      linarith
    have h11 : (L (1, (0, 0))) 1 =
        (1 - chi) * (3 / 4) * frame6Delta2 + chi * r * frame6Delta2 * Real.cos θ := by
      have hp11 := (inscribedProjR3 1).hasFDerivAt.comp_hasDerivAt u hL1
      have hlin_u : HasDerivAt (fun t : ℝ => (1 / 16 : ℝ) + (3 / 4) * frame6Delta2 * t)
          (0 + ((3 / 4 : ℝ) * frame6Delta2) * 1) u :=
        (hasDerivAt_const u (1 / 16 : ℝ)).add ((hasDerivAt_id' u).const_mul ((3 / 4 : ℝ) * frame6Delta2))
      have hs11 : HasDerivAt
          (fun t : ℝ => (1 - chi) * (1 / 16 + (3 / 4) * frame6Delta2 * t) +
            chi * r * Real.sin (frame6Delta2 * t))
          ((1 - chi) * (0 + ((3 / 4 : ℝ) * frame6Delta2) * 1) +
            (chi * r) * (Real.cos θ * frame6Delta2)) u :=
        (hlin_u.const_mul (1 - chi)).add (hsin_d.const_mul (chi * r))
      have heq : (L (1, (0, 0))) 1 =
          (1 - chi) * (0 + ((3 / 4 : ℝ) * frame6Delta2) * 1) +
            (chi * r) * (Real.cos θ * frame6Delta2) :=
        hp11.unique hs11
      linarith
    have h12 : (L (1, (0, 0))) 2 = 0 := by
      have hp12 := (inscribedProjR3 2).hasFDerivAt.comp_hasDerivAt u hL1
      exact hp12.unique (hasDerivAt_const u ((3 / 16 : ℝ) * (1 - v)))
    have h22 : (L (0, (1, 0))) 2 = -(3 / 16 : ℝ) := by
      have hp22 := (inscribedProjR3 2).hasFDerivAt.comp_hasDerivAt v hL2
      have hs22 : HasDerivAt (fun t : ℝ => (3 / 16 : ℝ) * (1 - t)) ((3 / 16 : ℝ) * (0 - 1)) v :=
        ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id' v)).const_mul (3 / 16 : ℝ)
      have heq : (L (0, (1, 0))) 2 = (3 / 16 : ℝ) * (0 - 1) := hp22.unique hs22
      linarith
    have h30 : (L (0, (0, 1))) 0 = -(1 / 16 : ℝ) * ((1 - chi) + chi * Real.cos θ) := by
      have hp30 := (inscribedProjR3 0).hasFDerivAt.comp_hasDerivAt zb hL3
      have hs30 : HasDerivAt
          (fun t : ℝ => ((3 / 4 : ℝ) - (1 / 16) * t) * ((1 - chi) + chi * Real.cos θ))
          (-(1 / 16 : ℝ) * ((1 - chi) + chi * Real.cos θ)) zb :=
        hr_d.mul_const ((1 - chi) + chi * Real.cos θ)
      exact hp30.unique hs30
    have h31 : (L (0, (0, 1))) 1 = -(1 / 16 : ℝ) * chi * Real.sin θ := by
      have hp31 := (inscribedProjR3 1).hasFDerivAt.comp_hasDerivAt zb hL3
      have hs31 : HasDerivAt
          (fun t : ℝ => (1 - chi) * (1 / 16 + (3 / 4) * frame6Delta2 * u) +
            chi * ((3 / 4 : ℝ) - (1 / 16) * t) * Real.sin θ)
          (0 + (chi * -(1 / 16 : ℝ)) * Real.sin θ) zb :=
        (hasDerivAt_const zb ((1 - chi) * (1 / 16 + (3 / 4) * frame6Delta2 * u))).add
          ((hr_d.const_mul chi).mul_const (Real.sin θ))
      have heq : (L (0, (0, 1))) 1 = 0 + (chi * -(1 / 16 : ℝ)) * Real.sin θ :=
        hp31.unique hs31
      linarith
    have h32 : (L (0, (0, 1))) 2 = 0 := by
      have hp32 := (inscribedProjR3 2).hasFDerivAt.comp_hasDerivAt zb hL3
      exact hp32.unique (hasDerivAt_const zb ((3 / 16 : ℝ) * (1 - v)))
    change 0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))
    have hdet_eq : det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) =
        (3 * frame6Delta2 / 256) *
          ((3 / 4) * (1 - chi) ^ 2 + (3 / 4 + r) * (1 - chi) * chi * Real.cos θ + r * chi ^ 2) := by
      unfold det3Vec
      rw [h10, h11, h12, h22, h30, h31, h32]
      linear_combination (3 * frame6Delta2 / 256) * r * chi ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [hdet_eq]
    obtain ⟨hchi0, hchi1⟩ := hSymm_bdd (v + 1 / 2)
    obtain ⟨_, _, _, _, hcos_pos, _, _, _⟩ := hU_trig u hp.1.1 hp.1.2
    have hr_lo : (11 / 16 : ℝ) < r := by
      dsimp [r]; linarith [hp.2.2.2]
    have hmid_nn : 0 ≤ (3 / 4 + r) * (1 - chi) * chi * Real.cos θ := by
      have h34r : 0 ≤ 3 / 4 + r := by linarith
      have h1c : 0 ≤ 1 - chi := by linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg h34r h1c) hchi0) hcos_pos.le
    have hsq_pos : 0 < (3 / 4 : ℝ) * (1 - chi) ^ 2 + r * chi ^ 2 := by
      nlinarith [sq_nonneg (1 - 2 * chi), sq_nonneg chi]
    have hbr_pos : 0 < (3 / 4 : ℝ) * (1 - chi) ^ 2 +
        (3 / 4 + r) * (1 - chi) * chi * Real.cos θ + r * chi ^ 2 := by
      linarith
    have hdel_pos : (0 : ℝ) < 3 * frame6Delta2 / 256 := by
      unfold frame6Delta2; norm_num
    exact mul_pos hdel_pos hbr_pos
  have hDisj_av : Disjoint (frame6BetaBox '' openBandBox3) (rbgTorus3 ∪ Set.range G₆.curve) := by
    have hR3_smul : ∀ (c : ℝ) (x : R3) (j : Fin 3), (c • x) j = c * x j :=
      fun c x j => (inscribedProjR3 j).map_smul c x
    have hR3_add : ∀ (x y : R3) (j : Fin 3), (x + y) j = x j + y j :=
      fun x y j => (inscribedProjR3 j).map_add x y
    let H : Set R3 := {x : R3 | x 1 ≤ -1 / 32}
    have hConvH : Convex ℝ H := by
      intro x hx y hy a b ha hb hab
      change (a • x + b • y) 1 ≤ -1 / 32
      rw [hR3_add, hR3_smul, hR3_smul]
      change x 1 ≤ -1 / 32 at hx
      change y 1 ≤ -1 / 32 at hy
      nlinarith
    have hLenG : frame6GreenVerts.length = 4 := by
      unfold frame6GreenVerts frame6GreenQ64; rfl
    have hVertH : ∀ (m : ℕ) (hm : m < frame6GreenVerts.length),
        (frame6GreenVerts[m]'hm) ∈ H := by
      intro m hm
      have hm4 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm4 with rfl | rfl | rfl | rfl <;>
        · simp [H, frame6GreenVerts, frame6GreenQ64, q64ToR3, BraidClosure.mkR3]
          norm_num
    have hPlH : ∀ t : ℝ, plCurve frame6GreenVerts t ∈ H := by
      intro t
      unfold plCurve
      have hne : frame6GreenVerts.length ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      set n : ℕ := frame6GreenVerts.length
      have hn_eq : (n : ℝ) = 4 := by exact_mod_cast hLenG
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      set s : ℝ := t - (n : ℝ) * (Int.floor (t / (n : ℝ)) : ℝ)
      have hs_nn : 0 ≤ s := by
        have hfl := Int.floor_le (t / (n : ℝ))
        have hmul : (n : ℝ) * (Int.floor (t / (n : ℝ)) : ℝ) ≤ (n : ℝ) * (t / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hfl hn_pos.le
        rw [mul_div_cancel₀ t (ne_of_gt hn_pos)] at hmul
        dsimp [s]; linarith
      have hfls_nn : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs_nn
      set k : ℕ := (Int.floor s).toNat
      have hk_cast : (k : ℝ) = (Int.floor s : ℝ) := by
        have hk_z : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hfls_nn
        exact_mod_cast hk_z
      set α : ℝ := s - (k : ℝ)
      have hα0 : 0 ≤ α := by
        dsimp [α]; rw [hk_cast]; linarith [Int.floor_le s]
      have hα1 : 0 ≤ 1 - α := by
        dsimp [α]; rw [hk_cast]; linarith [Int.lt_floor_add_one s]
      exact hConvH
        (hVertH (k % n) (Nat.mod_lt _ (Nat.pos_of_ne_zero hne)))
        (hVertH ((k + 1) % n) (Nat.mod_lt _ (Nat.pos_of_ne_zero hne)))
        hα1 hα0 (by ring)
    have hRangeH : Set.range G₆.curve ⊆ H := by
      rw [hG6]
      have hSub := hEnv frame6GreenVerts (1 / 1024 : ℝ) (by omega) (by norm_num) (by norm_num)
      intro x hx
      rcases hSub hx with hx_pl | hx_tri
      · rcases hx_pl with ⟨t, _, rfl⟩
        exact hPlH t
      · rcases Set.mem_iUnion.mp hx_tri with ⟨k, hk_mem⟩
        have hSubTri : cornerTri frame6GreenVerts (1 / 1024 : ℝ) k ⊆ H := by
          unfold cornerTri
          refine convexHull_min ?_ hConvH
          intro z hz
          rcases hz with rfl | rfl | rfl
          · exact hPlH _
          · exact hVertH k.val k.isLt
          · exact hPlH _
        exact hSubTri hk_mem
    rw [Set.disjoint_left]
    rintro q ⟨⟨u, v, zb⟩, hp, rfl⟩ hq_av
    set chi := symmStep (v + 1 / 2)
    obtain ⟨hchi0, hchi1⟩ := hSymm_bdd (v + 1 / 2)
    set r := (3 / 4 : ℝ) - (1 / 16) * zb
    have hr_lo : (11 / 16 : ℝ) < r := by dsimp [r]; linarith [hp.2.2.2]
    have hr_hi : r < 13 / 16 := by dsimp [r]; linarith [hp.2.2.1]
    obtain ⟨hth1, hth2, _, _, _, _, hsin1, hsin2⟩ := hU_trig u hp.1.1 hp.1.2
    obtain ⟨hD_pos, hD_le⟩ := hD_bdd u chi hp.1.1 hp.1.2 hchi0 hchi1
    set q := frame6BetaBox (u, (v, zb))
    have hq0_pos : 0 < q 0 := by
      change 0 < r * ((1 - chi) + chi * Real.cos (frame6Delta2 * u))
      exact mul_pos (by linarith) hD_pos
    have hq0_hi : q 0 < 13 / 16 := by
      change r * ((1 - chi) + chi * Real.cos (frame6Delta2 * u)) < 13 / 16
      nlinarith
    have hcr0 : 0 ≤ chi * r := mul_nonneg hchi0 (by linarith)
    have hcr1 : chi * r ≤ 13 / 16 := by nlinarith
    have hsin_term_lo : -(13 / 32768 : ℝ) ≤ (chi * r) * Real.sin (frame6Delta2 * u) := by
      nlinarith
    have hsin_term_hi : (chi * r) * Real.sin (frame6Delta2 * u) ≤ 13 / 32768 := by
      nlinarith
    have hlin_lo : 0 ≤ (1 - chi) * (1 / 16 + (3 / 4) * frame6Delta2 * u) := by
      have h1 : 0 ≤ 1 - chi := by linarith
      have h2 : 0 ≤ (1 / 16 : ℝ) + (3 / 4) * frame6Delta2 * u := by linarith
      exact mul_nonneg h1 h2
    have hlin_hi : (1 - chi) * (1 / 16 + (3 / 4) * frame6Delta2 * u) ≤ 9 / 128 := by
      have h2 : (1 / 16 : ℝ) + (3 / 4) * frame6Delta2 * u < 9 / 128 := by linarith
      nlinarith
    have hq1_lo : -(1 / 32 : ℝ) < q 1 := by
      change -(1 / 32 : ℝ) <
        (1 - chi) * (1 / 16 + (3 / 4) * frame6Delta2 * u) +
          chi * r * Real.sin (frame6Delta2 * u)
      linarith
    have hq1_hi : q 1 < 1 / 8 := by
      change (1 - chi) * (1 / 16 + (3 / 4) * frame6Delta2 * u) +
          chi * r * Real.sin (frame6Delta2 * u) < 1 / 8
      linarith
    rcases hq_av with hq_tor | hq_G
    · have hrad : (7 / 8 : ℝ) ^ 2 ≤ (q 0) ^ 2 + (q 1) ^ 2 := hq_tor.1
      have hq0_sq : (q 0) ^ 2 < (13 / 16 : ℝ) ^ 2 := by nlinarith
      have hq1_sq : (q 1) ^ 2 < (1 / 8 : ℝ) ^ 2 := by nlinarith
      linarith
    · have hq1_le : q 1 ≤ -1 / 32 := hRangeH hq_G
      linarith
  have hDisj_t2 : Disjoint (frame6BetaBox '' openBandBox3)
      (frame6Tau2 '' Set.prod Set.univ (openDisk2 (1 / 16))) := by
    rw [Set.disjoint_left]
    rintro q ⟨⟨u, v, zb⟩, hp, rfl⟩ ⟨⟨φ, w⟩, hw_prod, htau_eq⟩
    have hv_hi : v < 15 / 16 := hp.2.1.2
    have hw_disk : w.1 ^ 2 + w.2 ^ 2 < (1 / 16 : ℝ) ^ 2 := hw_prod.2
    have hw1_lt : w.1 < 1 / 16 := by nlinarith [sq_nonneg w.2]
    have hz_eq : (frame6Tau2 (φ, w)) 2 = (frame6BetaBox (u, (v, zb))) 2 :=
      congr_arg (fun x : R3 => x 2) htau_eq
    change (3 / 16 : ℝ) * w.1 = (3 / 16 : ℝ) * (1 - v) at hz_eq
    linarith
  exact ⟨hBox_sm, hBox_inj, hBox_det, hDisj_av, hDisj_t2⟩


theorem f6s_unsheared_tau2_tube_and_collar (hUpperZero : ∀ γ₁ γ₂ : ℝ → R3,
      ContDiff ℝ (⊤ : ℕ∞) γ₁ →
      (∀ θ, γ₁ (θ + 2 * Real.pi) = γ₁ θ) →
      ContDiff ℝ (⊤ : ℕ∞) γ₂ →
      (∀ θ, γ₂ (θ + 2 * Real.pi) = γ₂ θ) →
      DisjointUpperDiskBounds γ₁ γ₂ →
      gaussLinking γ₁ γ₂ = 0)
    (hEnv : ∀ (V : List R3) (ε : ℝ),
      3 ≤ V.length → 0 < ε → ε ≤ 1 / 4 →
      Set.range (smoothCornerRound V ε) ⊆
        plPolyImage V ∪ ⋃ k : Fin V.length, cornerTri V ε k)
    (G₆ R_in : Knot)
    (hG6 : G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ))
    (hRin : IsInnerRLongitude R_in) :
    IsFramedTube R_in 0 frame6Tau2 ∧
    Disjoint (frame6Tau2 '' Set.prod Set.univ (openDisk2 1))
      (rbgTorus3 ∪ Set.range G₆.curve) ∧
    (∀ u : ℝ, ∀ w ∈ openDisk2 1,
      frame6Tau2 (frame6Delta2 * u, (1 / 4 + (1 / 8) * w.1, (1 / 8) * (-1 : ℝ) * w.2)) =
        frame6BetaBox (u, (3 / 4 - (1 / 8) * w.1, (1 / 8) * w.2))) ∧
    (∀ θ ∈ Set.Icc ((3 / 2) * frame6Delta2) (2 * Real.pi - (3 / 2) * frame6Delta2),
      ∀ w ∈ openDisk2 1,
        frame6Tau2 ((-1 : ℝ) * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * (-1 : ℝ) * w.2)) ∉
          frame6BetaBox '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) :=
by
  have hAngleEq : ∀ α β : ℝ, Real.cos α = Real.cos β → Real.sin α = Real.sin β →
      ∃ k : ℤ, α = β + (k : ℝ) * (2 * Real.pi) := by
    intro α β hcos hsin
    have hexp : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h_im := congr_arg Complex.im hk
    simp [Complex.mul_im, Complex.add_im] at h_im
    linarith
  have hSymmOne : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hx,
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  have hLin : ∀ (a b : ℝ) (u v : R3) (j : Fin 3), (a • u + b • v) j = a * u j + b * v j := by
    intro a b u v j
    change inscribedProjR3 j (a • u + b • v) = a * inscribedProjR3 j u + b * inscribedProjR3 j v
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hC1 : IsFramedTube R_in 0 frame6Tau2 := by
    have hSmooth : ContDiff ℝ (⊤ : ℕ∞) frame6Tau2 := by
      let g : ℝ × (ℝ × ℝ) → (Fin 3 → ℝ) := fun p i =>
        if i.val = 0 then (3 / 4 + (1 / 16) * p.2.2) * Real.cos p.1
        else if i.val = 1 then (3 / 4 + (1 / 16) * p.2.2) * Real.sin p.1
        else (3 / 16) * p.2.1
      have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
        rw [contDiff_pi]
        intro i
        fin_cases i
        · change ContDiff ℝ (⊤ : ℕ∞)
            (fun p : ℝ × (ℝ × ℝ) => (3 / 4 + (1 / 16) * p.2.2) * Real.cos p.1)
          exact (contDiff_const.add
            (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).mul
            (Real.contDiff_cos.comp contDiff_fst)
        · change ContDiff ℝ (⊤ : ℕ∞)
            (fun p : ℝ × (ℝ × ℝ) => (3 / 4 + (1 / 16) * p.2.2) * Real.sin p.1)
          exact (contDiff_const.add
            (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).mul
            (Real.contDiff_sin.comp contDiff_fst)
        · change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => (3 / 16 : ℝ) * p.2.1)
          exact contDiff_const.mul (contDiff_fst.comp contDiff_snd)
      have heq : frame6Tau2 =
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm ∘ g := by
        funext p; rfl
      rw [heq]
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp hg
    have hPer : ∀ θ w, frame6Tau2 (θ + 2 * Real.pi, w) = frame6Tau2 (θ, w) := by
      intro θ w
      simp [frame6Tau2, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hCore : ∀ θ, frame6Tau2 (θ, (0, 0)) = R_in.curve θ := by
      intro θ
      rw [hRin θ]
      unfold frame6Tau2
      congr 1 <;> ring
    have hInj : Set.InjOn frame6Tau2 (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) := by
      rintro ⟨φ₁, w₁⟩ ⟨hφ₁, hw₁⟩ ⟨φ₂, w₂⟩ ⟨hφ₂, hw₂⟩ heq
      change w₁.1 ^ 2 + w₁.2 ^ 2 < 1 ^ 2 at hw₁
      change w₂.1 ^ 2 + w₂.2 ^ 2 < 1 ^ 2 at hw₂
      have hw₁_2 : -1 < w₁.2 := by nlinarith
      have hw₂_2 : -1 < w₂.2 := by nlinarith
      set r₁ : ℝ := 3 / 4 + (1 / 16) * w₁.2
      set r₂ : ℝ := 3 / 4 + (1 / 16) * w₂.2
      have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith
      have hr₂ : 0 < r₂ := by dsimp [r₂]; linarith
      have h0 : (frame6Tau2 (φ₁, w₁)) 0 = (frame6Tau2 (φ₂, w₂)) 0 :=
        congr_arg (fun v : R3 => v 0) heq
      have h1 : (frame6Tau2 (φ₁, w₁)) 1 = (frame6Tau2 (φ₂, w₂)) 1 :=
        congr_arg (fun v : R3 => v 1) heq
      have h2 : (frame6Tau2 (φ₁, w₁)) 2 = (frame6Tau2 (φ₂, w₂)) 2 :=
        congr_arg (fun v : R3 => v 2) heq
      change r₁ * Real.cos φ₁ = r₂ * Real.cos φ₂ at h0
      change r₁ * Real.sin φ₁ = r₂ * Real.sin φ₂ at h1
      change (3 / 16 : ℝ) * w₁.1 = (3 / 16 : ℝ) * w₂.1 at h2
      have hw_fst : w₁.1 = w₂.1 := by linarith
      have hsq : r₁ ^ 2 = r₂ ^ 2 := by
        calc r₁ ^ 2 = r₁ ^ 2 * (Real.sin φ₁ ^ 2 + Real.cos φ₁ ^ 2) := by
              rw [Real.sin_sq_add_cos_sq, mul_one]
          _ = (r₁ * Real.cos φ₁) ^ 2 + (r₁ * Real.sin φ₁) ^ 2 := by ring
          _ = (r₂ * Real.cos φ₂) ^ 2 + (r₂ * Real.sin φ₂) ^ 2 := by rw [h0, h1]
          _ = r₂ ^ 2 * (Real.sin φ₂ ^ 2 + Real.cos φ₂ ^ 2) := by ring
          _ = r₂ ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
      have hr_eq : r₁ = r₂ := by nlinarith
      have hw_snd : w₁.2 = w₂.2 := by
        dsimp [r₁, r₂] at hr_eq
        linarith
      rw [← hr_eq] at h0 h1
      have hcos : Real.cos φ₁ = Real.cos φ₂ := mul_left_cancel₀ (ne_of_gt hr₁) h0
      have hsin : Real.sin φ₁ = Real.sin φ₂ := mul_left_cancel₀ (ne_of_gt hr₁) h1
      obtain ⟨k, hk⟩ := hAngleEq φ₁ φ₂ hcos hsin
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [hφ₁.1, hφ₂.2, Real.pi_pos]
      have hk_lt : (k : ℝ) < (1 : ℝ) := by nlinarith [hφ₁.2, hφ₂.1, Real.pi_pos]
      have hk_gt_z : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have hk_lt_z : k < (1 : ℤ) := by exact_mod_cast hk_lt
      have hk0 : k = 0 := by omega
      subst hk0
      simp at hk
      exact Prod.ext hk (Prod.ext hw_fst hw_snd)
    have hDet : ∀ θ : ℝ, ∀ w ∈ openDisk2 1,
        let L := fderiv ℝ frame6Tau2 (θ, w)
        0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) := by
      intro θ w hw
      dsimp only
      change w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 at hw
      have hw2 : -1 < w.2 := by nlinarith
      set r : ℝ := 3 / 4 + (1 / 16) * w.2
      have hr : 0 < r := by dsimp [r]; linarith
      set L := fderiv ℝ frame6Tau2 (θ, w)
      have hf : HasFDerivAt frame6Tau2 L (θ, w) :=
        (hSmooth.differentiable (by simp) (θ, w)).hasFDerivAt
      let c₁ : ℝ → ℝ × (ℝ × ℝ) := fun t => (t, (w.1, w.2))
      let c₂ : ℝ → ℝ × (ℝ × ℝ) := fun t => (θ, (t, w.2))
      let c₃ : ℝ → ℝ × (ℝ × ℝ) := fun t => (θ, (w.1, t))
      have hc₁ : HasDerivAt c₁ (1, (0, 0)) θ :=
        (hasDerivAt_id θ).prodMk ((hasDerivAt_const θ w.1).prodMk (hasDerivAt_const θ w.2))
      have hc₂ : HasDerivAt c₂ (0, (1, 0)) w.1 :=
        (hasDerivAt_const w.1 θ).prodMk ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2))
      have hc₃ : HasDerivAt c₃ (0, (0, 1)) w.2 :=
        (hasDerivAt_const w.2 θ).prodMk ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2))
      have hd₁ : HasDerivAt (frame6Tau2 ∘ c₁) (L (1, (0, 0))) θ :=
        hf.comp_hasDerivAt θ hc₁
      have hd₂ : HasDerivAt (frame6Tau2 ∘ c₂) (L (0, (1, 0))) w.1 :=
        hf.comp_hasDerivAt w.1 hc₂
      have hd₃ : HasDerivAt (frame6Tau2 ∘ c₃) (L (0, (0, 1))) w.2 :=
        hf.comp_hasDerivAt w.2 hc₃
      have h10 : (L (1, (0, 0))) 0 = r * (-Real.sin θ) := by
        have hA : HasDerivAt (fun t => inscribedProjR3 0 (frame6Tau2 (c₁ t)))
            (inscribedProjR3 0 (L (1, (0, 0)))) θ :=
          (inscribedProjR3 0).hasFDerivAt.comp_hasDerivAt θ hd₁
        have hB : HasDerivAt (fun t => r * Real.cos t) (r * (-Real.sin θ)) θ :=
          (Real.hasDerivAt_cos θ).const_mul r
        exact hA.unique hB
      have h11 : (L (1, (0, 0))) 1 = r * Real.cos θ := by
        have hA : HasDerivAt (fun t => inscribedProjR3 1 (frame6Tau2 (c₁ t)))
            (inscribedProjR3 1 (L (1, (0, 0)))) θ :=
          (inscribedProjR3 1).hasFDerivAt.comp_hasDerivAt θ hd₁
        have hB : HasDerivAt (fun t => r * Real.sin t) (r * Real.cos θ) θ :=
          (Real.hasDerivAt_sin θ).const_mul r
        exact hA.unique hB
      have h12 : (L (1, (0, 0))) 2 = 0 := by
        have hA : HasDerivAt (fun t => inscribedProjR3 2 (frame6Tau2 (c₁ t)))
            (inscribedProjR3 2 (L (1, (0, 0)))) θ :=
          (inscribedProjR3 2).hasFDerivAt.comp_hasDerivAt θ hd₁
        have hB : HasDerivAt (fun _ : ℝ => (3 / 16 : ℝ) * w.1) 0 θ :=
          hasDerivAt_const θ ((3 / 16 : ℝ) * w.1)
        exact hA.unique hB
      have h20 : (L (0, (1, 0))) 0 = 0 := by
        have hA : HasDerivAt (fun t => inscribedProjR3 0 (frame6Tau2 (c₂ t)))
            (inscribedProjR3 0 (L (0, (1, 0)))) w.1 :=
          (inscribedProjR3 0).hasFDerivAt.comp_hasDerivAt w.1 hd₂
        have hB : HasDerivAt (fun _ : ℝ => r * Real.cos θ) 0 w.1 :=
          hasDerivAt_const w.1 (r * Real.cos θ)
        exact hA.unique hB
      have h21 : (L (0, (1, 0))) 1 = 0 := by
        have hA : HasDerivAt (fun t => inscribedProjR3 1 (frame6Tau2 (c₂ t)))
            (inscribedProjR3 1 (L (0, (1, 0)))) w.1 :=
          (inscribedProjR3 1).hasFDerivAt.comp_hasDerivAt w.1 hd₂
        have hB : HasDerivAt (fun _ : ℝ => r * Real.sin θ) 0 w.1 :=
          hasDerivAt_const w.1 (r * Real.sin θ)
        exact hA.unique hB
      have h22 : (L (0, (1, 0))) 2 = 3 / 16 := by
        have hA : HasDerivAt (fun t => inscribedProjR3 2 (frame6Tau2 (c₂ t)))
            (inscribedProjR3 2 (L (0, (1, 0)))) w.1 :=
          (inscribedProjR3 2).hasFDerivAt.comp_hasDerivAt w.1 hd₂
        have hB : HasDerivAt (fun t : ℝ => (3 / 16 : ℝ) * t) (3 / 16) w.1 :=
          hasDerivAt_const_mul (3 / 16 : ℝ)
        exact hA.unique hB
      have h30 : (L (0, (0, 1))) 0 = (1 / 16 : ℝ) * Real.cos θ := by
        have hA : HasDerivAt (fun t => inscribedProjR3 0 (frame6Tau2 (c₃ t)))
            (inscribedProjR3 0 (L (0, (0, 1)))) w.2 :=
          (inscribedProjR3 0).hasFDerivAt.comp_hasDerivAt w.2 hd₃
        have hB : HasDerivAt (fun t : ℝ => (3 / 4 + (1 / 16 : ℝ) * t) * Real.cos θ)
            ((1 / 16 : ℝ) * Real.cos θ) w.2 :=
          ((hasDerivAt_const_mul (1 / 16 : ℝ)).const_add (3 / 4 : ℝ)).mul_const (Real.cos θ)
        exact hA.unique hB
      have h31 : (L (0, (0, 1))) 1 = (1 / 16 : ℝ) * Real.sin θ := by
        have hA : HasDerivAt (fun t => inscribedProjR3 1 (frame6Tau2 (c₃ t)))
            (inscribedProjR3 1 (L (0, (0, 1)))) w.2 :=
          (inscribedProjR3 1).hasFDerivAt.comp_hasDerivAt w.2 hd₃
        have hB : HasDerivAt (fun t : ℝ => (3 / 4 + (1 / 16 : ℝ) * t) * Real.sin θ)
            ((1 / 16 : ℝ) * Real.sin θ) w.2 :=
          ((hasDerivAt_const_mul (1 / 16 : ℝ)).const_add (3 / 4 : ℝ)).mul_const (Real.sin θ)
        exact hA.unique hB
      have h32 : (L (0, (0, 1))) 2 = 0 := by
        have hA : HasDerivAt (fun t => inscribedProjR3 2 (frame6Tau2 (c₃ t)))
            (inscribedProjR3 2 (L (0, (0, 1)))) w.2 :=
          (inscribedProjR3 2).hasFDerivAt.comp_hasDerivAt w.2 hd₃
        have hB : HasDerivAt (fun _ : ℝ => (3 / 16 : ℝ) * w.1) 0 w.2 :=
          hasDerivAt_const w.2 ((3 / 16 : ℝ) * w.1)
        exact hA.unique hB
      have hval : det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) = (3 / 256) * r := by
        unfold det3Vec
        rw [h10, h11, h12, h20, h21, h22, h30, h31, h32]
        calc r * (-Real.sin θ) * (0 * 0 - 3 / 16 * (1 / 16 * Real.sin θ)) -
              r * Real.cos θ * (0 * 0 - 3 / 16 * (1 / 16 * Real.cos θ)) +
              0 * (0 * (1 / 16 * Real.sin θ) - 0 * (1 / 16 * Real.cos θ))
            = (3 / 256) * r * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
          _ = (3 / 256) * r := by rw [Real.sin_sq_add_cos_sq, mul_one]
      rw [hval]
      linarith
    have hLk : gaussLinking R_in.curve (fun θ => frame6Tau2 (θ, (1 / 2, 0))) = ((0 : ℤ) : ℝ) := by
      have hDiskSm : ∀ z₀ : ℝ, ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ =>
            (BraidClosure.mkR3 ((3 / 4) * p.1) ((3 / 4) * p.2) z₀, (0 : ℝ))) := by
        intro z₀
        let gD : ℝ × ℝ → (Fin 3 → ℝ) := fun p i =>
          if i.val = 0 then (3 / 4) * p.1
          else if i.val = 1 then (3 / 4) * p.2
          else z₀
        have hgD : ContDiff ℝ (⊤ : ℕ∞) gD := by
          rw [contDiff_pi]
          intro i
          fin_cases i
          · change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (3 / 4 : ℝ) * p.1)
            exact contDiff_const.mul contDiff_fst
          · change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (3 / 4 : ℝ) * p.2)
            exact contDiff_const.mul contDiff_snd
          · change ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ => z₀)
            exact contDiff_const
        have heqD : (fun p : ℝ × ℝ => BraidClosure.mkR3 ((3 / 4) * p.1) ((3 / 4) * p.2) z₀) =
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm ∘ gD := by
          funext p; rfl
        have hFst : ContDiff ℝ (⊤ : ℕ∞)
            (fun p : ℝ × ℝ => BraidClosure.mkR3 ((3 / 4) * p.1) ((3 / 4) * p.2) z₀) := by
          rw [heqD]
          exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp hgD
        exact hFst.prodMk contDiff_const
      let E₁ : ℝ × ℝ → R3 × ℝ := fun p =>
        (BraidClosure.mkR3 ((3 / 4) * p.1) ((3 / 4) * p.2) 0, 0)
      let E₂ : ℝ × ℝ → R3 × ℝ := fun q =>
        (BraidClosure.mkR3 ((3 / 4) * q.1) ((3 / 4) * q.2) (3 / 32), 0)
      have hγ₂_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => frame6Tau2 (θ, (1 / 2, 0))) :=
        hSmooth.comp (contDiff_id.prodMk contDiff_const)
      have hγ₂_per : ∀ θ : ℝ,
          frame6Tau2 (θ + 2 * Real.pi, (1 / 2, 0)) = frame6Tau2 (θ, (1 / 2, 0)) :=
        fun θ => hPer θ (1 / 2, 0)
      have hBounds : DisjointUpperDiskBounds R_in.curve
          (fun θ => frame6Tau2 (θ, (1 / 2, 0))) := by
        refine ⟨E₁, E₂, hDiskSm 0, hDiskSm (3 / 32), ?_, ?_, ?_, ?_, ?_⟩
        · intro p _ q _ heq
          have hz := congr_arg (fun x : R3 × ℝ => x.1 2) heq
          change (0 : ℝ) = 3 / 32 at hz
          norm_num at hz
        · intro _ _; exact le_rfl
        · intro _ _; exact le_rfl
        · intro θ
          dsimp [E₁]
          rw [hRin θ]
        · intro θ
          dsimp [E₂, frame6Tau2]
          apply Prod.ext
          · congr 1 <;> ring
          · rfl
      rw [Int.cast_zero]
      exact hUpperZero R_in.curve (fun θ => frame6Tau2 (θ, (1 / 2, 0)))
        R_in.smooth R_in.periodic hγ₂_sm hγ₂_per hBounds
    exact ⟨hSmooth, hPer, hCore, hInj, hDet, hLk⟩
  have hC2 : Disjoint (frame6Tau2 '' Set.prod Set.univ (openDisk2 1))
      (rbgTorus3 ∪ Set.range G₆.curve) := by
    have hTubeBounds : ∀ q ∈ frame6Tau2 '' Set.prod Set.univ (openDisk2 1),
        (11 / 16 : ℝ) ^ 2 < (q 0) ^ 2 + (q 1) ^ 2 ∧
        (q 0) ^ 2 + (q 1) ^ 2 < (13 / 16 : ℝ) ^ 2 ∧
        q 0 < 13 / 16 ∧
        -3 / 16 < q 2 ∧ q 2 < 3 / 16 := by
      rintro q ⟨⟨φ, w⟩, ⟨_, hw⟩, rfl⟩
      change w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 at hw
      have hw1_lo : -1 < w.1 := by nlinarith
      have hw1_hi : w.1 < 1 := by nlinarith
      have hw2_lo : -1 < w.2 := by nlinarith
      have hw2_hi : w.2 < 1 := by nlinarith
      set r : ℝ := 3 / 4 + (1 / 16) * w.2
      have hr_lo : 11 / 16 < r := by dsimp [r]; linarith
      have hr_hi : r < 13 / 16 := by dsimp [r]; linarith
      have hq0 : (frame6Tau2 (φ, w)) 0 = r * Real.cos φ := rfl
      have hq1 : (frame6Tau2 (φ, w)) 1 = r * Real.sin φ := rfl
      have hq2 : (frame6Tau2 (φ, w)) 2 = (3 / 16) * w.1 := rfl
      have hxy : ((frame6Tau2 (φ, w)) 0) ^ 2 + ((frame6Tau2 (φ, w)) 1) ^ 2 = r ^ 2 := by
        rw [hq0, hq1]
        calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
            = r ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
      have hxy_lo : (11 / 16 : ℝ) ^ 2 <
          ((frame6Tau2 (φ, w)) 0) ^ 2 + ((frame6Tau2 (φ, w)) 1) ^ 2 := by
        rw [hxy]; nlinarith
      have hxy_hi : ((frame6Tau2 (φ, w)) 0) ^ 2 + ((frame6Tau2 (φ, w)) 1) ^ 2 <
          (13 / 16 : ℝ) ^ 2 := by
        rw [hxy]; nlinarith
      have hx_hi : (frame6Tau2 (φ, w)) 0 < 13 / 16 := by
        nlinarith [hxy_hi, sq_nonneg ((frame6Tau2 (φ, w)) 1)]
      refine ⟨hxy_lo, hxy_hi, hx_hi, ?_, ?_⟩ <;> (rw [hq2]; linarith)
    rw [Set.disjoint_union_right]
    constructor
    · rw [Set.disjoint_left]
      intro q hq ht
      obtain ⟨_, hxy_hi, _, _, _⟩ := hTubeBounds q hq
      have ht_lo : (7 / 8 : ℝ) ^ 2 ≤ (q 0) ^ 2 + (q 1) ^ 2 := ht.1
      linarith
    · let V : List R3 := frame6GreenVerts
      have hLen : V.length = 4 := rfl
      have hNe0 : V.length ≠ 0 := by rw [hLen]; omega
      let v₀ : R3 := q64ToR3 (37, -4, 32)
      let v₁ : R3 := q64ToR3 (81, -2, 32)
      let v₂ : R3 := q64ToR3 (81, -2, -16)
      let v₃ : R3 := q64ToR3 (41, -3, -16)
      have hV_list : V = [v₀, v₁, v₂, v₃] := rfl
      have hPlPer : ∀ t : ℝ, plCurve V (t + 4) = plCurve V t := by
        intro t
        have hs_eq :
            (t + 4) - (V.length : ℝ) * (Int.floor ((t + 4) / (V.length : ℝ)) : ℝ) =
              t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) := by
          rw [hLen]
          push_cast
          have hdiv : (t + 4) / 4 = t / 4 + 1 := by ring
          rw [hdiv, Int.floor_add_one]
          push_cast
          ring
        dsimp only [plCurve]
        simp only [dif_neg hNe0, hs_eq]
      have hPlAt : ∀ (m : ℕ) (α : ℝ) (hm : m < 4), 0 ≤ α → α < 1 →
          plCurve V ((m : ℝ) + α) =
            (1 - α) • V[m]'(by rw [hLen]; exact hm) +
              α • V[(m + 1) % 4]'(by rw [hLen]; exact Nat.mod_lt _ (by omega)) := by
        intro m α hm hα0 hα1
        have hm_le : (m : ℝ) ≤ 3 := by
          have : m ≤ 3 := by omega
          exact_mod_cast this
        have hfl4 : Int.floor (((m : ℝ) + α) / 4) = 0 := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]
        have hs_val : ((m : ℝ) + α) - (V.length : ℝ) *
            (Int.floor (((m : ℝ) + α) / (V.length : ℝ)) : ℝ) = (m : ℝ) + α := by
          rw [hLen]
          push_cast
          rw [hfl4]
          norm_num
        have hfl_s : Int.floor ((m : ℝ) + α) = (m : ℤ) := by
          rw [Int.floor_eq_iff]
          push_cast
          exact ⟨by linarith, by linarith⟩
        have hk_val : (Int.floor ((m : ℝ) + α)).toNat = m := by
          rw [hfl_s, Int.toNat_natCast]
        dsimp only [plCurve]
        simp only [dif_neg hNe0, hs_val, hk_val]
        have hsub : ((m : ℝ) + α) - (m : ℝ) = α := by ring
        simp only [hsub, hLen, Nat.mod_eq_of_lt hm]
      have hSub : Set.range G₆.curve ⊆
          plPolyImage V ∪ ⋃ k : Fin V.length, cornerTri V (1 / 1024 : ℝ) k := by
        rw [hG6]
        exact hEnv V (1 / 1024 : ℝ) (by rw [hLen]; omega) (by norm_num) (by norm_num)
      refine Disjoint.mono_right hSub ?_
      rw [Set.disjoint_union_right]
      constructor
      · rw [Set.disjoint_left]
        rintro q hq ⟨t, ht, rfl⟩
        obtain ⟨hxy_lo, _, hx_hi, hz_lo, hz_hi⟩ := hTubeBounds (plCurve V t) hq
        rw [hLen] at ht
        push_cast at ht
        obtain ⟨m, hm_z⟩ : ∃ m : ℕ, (m : ℤ) = Int.floor t :=
          ⟨(Int.floor t).toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht.1)⟩
        have hz4 : Int.floor t < 4 := Int.floor_lt.mpr (by exact_mod_cast ht.2)
        have hm4 : m < 4 := by omega
        let α : ℝ := t - (Int.floor t : ℝ)
        have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le t)
        have hα1 : α < 1 := by
          change t - (Int.floor t : ℝ) < 1
          linarith [Int.lt_floor_add_one t]
        have ht_eq : t = (m : ℝ) + α := by
          change t = (m : ℝ) + (t - (Int.floor t : ℝ))
          have hm_r : (m : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hm_z
          linarith
        have hpt := hPlAt m α hm4 hα0 hα1
        rw [← ht_eq] at hpt
        clear hm_z ht_eq
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
        · have hz_pt : (plCurve V t) 2 = 1 / 2 := by
            rw [hpt, hLin]
            simp only [hV_list]
            dsimp [v₀, v₁, v₂, v₃, q64ToR3, BraidClosure.mkR3]
            norm_num
            ring
          linarith
        · have hx_pt : (plCurve V t) 0 = 81 / 64 := by
            rw [hpt, hLin]
            simp only [hV_list]
            dsimp [v₀, v₁, v₂, v₃, q64ToR3, BraidClosure.mkR3]
            norm_num
            ring
          linarith
        · have hz_pt : (plCurve V t) 2 = -1 / 4 := by
            rw [hpt, hLin]
            simp only [hV_list]
            dsimp [v₀, v₁, v₂, v₃, q64ToR3, BraidClosure.mkR3]
            norm_num
            ring
          linarith
        · have hx_pt : (plCurve V t) 0 = (1 - α) * (41 / 64) + α * (37 / 64) := by
            rw [hpt, hLin]
            simp only [hV_list]
            dsimp [v₀, v₁, v₂, v₃, q64ToR3, BraidClosure.mkR3]
            norm_num
          have hy_pt : (plCurve V t) 1 = (1 - α) * (-3 / 64) + α * (-4 / 64) := by
            rw [hpt, hLin]
            simp only [hV_list]
            dsimp [v₀, v₁, v₂, v₃, q64ToR3, BraidClosure.mkR3]
            norm_num
          have hx0 : 0 ≤ (plCurve V t) 0 := by rw [hx_pt]; linarith
          have hx1 : (plCurve V t) 0 ≤ 41 / 64 := by rw [hx_pt]; linarith
          have hy0 : -4 / 64 ≤ (plCurve V t) 1 := by rw [hy_pt]; linarith
          have hy1 : (plCurve V t) 1 ≤ 0 := by rw [hy_pt]; linarith
          have hsq_le : ((plCurve V t) 0) ^ 2 + ((plCurve V t) 1) ^ 2 ≤
              (41 / 64 : ℝ) ^ 2 + (4 / 64 : ℝ) ^ 2 := by nlinarith
          linarith
      · rw [Set.disjoint_left]
        intro q hq hmem
        obtain ⟨_, _, _, hz_lo, hz_hi⟩ := hTubeBounds q hq
        rcases Set.mem_iUnion.mp hmem with ⟨k, hk_tri⟩
        have hConvHi : Convex ℝ {p : R3 | (3 / 16 : ℝ) ≤ p 2} := by
          intro x hx y hy a b ha hb hab
          change (3 / 16 : ℝ) ≤ (a • x + b • y) 2
          rw [hLin]
          change (3 / 16 : ℝ) ≤ x 2 at hx
          change (3 / 16 : ℝ) ≤ y 2 at hy
          nlinarith
        have hConvLo : Convex ℝ {p : R3 | p 2 ≤ (-3 / 16 : ℝ)} := by
          intro x hx y hy a b ha hb hab
          change (a • x + b • y) 2 ≤ (-3 / 16 : ℝ)
          rw [hLin]
          change x 2 ≤ (-3 / 16 : ℝ) at hx
          change y 2 ≤ (-3 / 16 : ℝ) at hy
          nlinarith
        have hk4 : k.val < 4 := by rw [← hLen]; exact k.isLt
        unfold cornerTri at hk_tri
        rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3) with hk0 | hk1 | hk2 | hk3
        · have hSubHi : ({plCurve V ((k.val : ℝ) - (1 / 1024 : ℝ)), V[k.val]'k.isLt,
              plCurve V ((k.val : ℝ) + (1 / 1024 : ℝ))} : Set R3) ⊆
              {p : R3 | (3 / 16 : ℝ) ≤ p 2} := by
            intro p hp
            rcases hp with rfl | rfl | rfl
            · change (3 / 16 : ℝ) ≤ (plCurve V ((k.val : ℝ) - 1 / 1024)) 2
              rw [hk0, show ((0 : ℕ) : ℝ) - 1 / 1024 = -1 / 1024 by norm_num,
                  ← hPlPer (-1 / 1024),
                  show (-1 / 1024 : ℝ) + 4 = ((3 : ℕ) : ℝ) + 1023 / 1024 by norm_num,
                  hPlAt 3 (1023 / 1024) (by omega) (by norm_num) (by norm_num), hLin]
              simp only [hV_list]
              dsimp [v₀, v₁, v₂, v₃, q64ToR3, BraidClosure.mkR3]
              norm_num
            · change (3 / 16 : ℝ) ≤ (V[k.val]'k.isLt) 2
              simp only [hk0, hV_list]
              dsimp [v₀, v₁, v₂, v₃, q64ToR3, BraidClosure.mkR3]
              norm_num
            · change (3 / 16 : ℝ) ≤ (plCurve V ((k.val : ℝ) + 1 / 1024)) 2
              rw [hk0, hPlAt 0 (1 / 1024) (by omega) (by norm_num) (by norm_num), hLin]
              simp only [hV_list]
              dsimp [v₀, v₁, v₂, v₃, q64ToR3, BraidClosure.mkR3]
              norm_num
          have hq_ge : (3 / 16 : ℝ) ≤ q 2 := convexHull_min hSubHi hConvHi hk_tri
          linarith
        · have hSubHi : ({plCurve V ((k.val : ℝ) - (1 / 1024 : ℝ)), V[k.val]'k.isLt,
              plCurve V ((k.val : ℝ) + (1 / 1024 : ℝ))} : Set R3) ⊆
              {p : R3 | (3 / 16 : ℝ) ≤ p 2} := by
            intro p hp
            rcases hp with rfl | rfl | rfl
            · change (3 / 16 : ℝ) ≤ (plCurve V ((k.val : ℝ) - 1 / 1024)) 2
              rw [hk1, show ((1 : ℕ) : ℝ) - 1 / 1024 = ((0 : ℕ) : ℝ) + 1023 / 1024 by norm_num,
                  hPlAt 0 (1023 / 1024) (by omega) (by norm_num) (by norm_num), hLin]
              simp only [hV_list]
              dsimp [v₀, v₁, v₂, v₃, q64ToR3, BraidClosure.mkR3]
              norm_num
            · change (3 / 16 : ℝ) ≤ (V[k.val]'k.isLt) 2
              simp only [hk1, hV_list]
              dsimp [v₀, v₁, v₂, v₃, q64ToR3, BraidClosure.mkR3]
              norm_num
            · change (3 / 16 : ℝ) ≤ (plCurve V ((k.val : ℝ) + 1 / 1024)) 2
              rw [hk1, hPlAt 1 (1 / 1024) (by omega) (by norm_num) (by norm_num), hLin]
              simp only [hV_list]
              dsimp [v₀, v₁, v₂, v₃, q64ToR3, BraidClosure.mkR3]
              norm_num
          have hq_ge : (3 / 16 : ℝ) ≤ q 2 := convexHull_min hSubHi hConvHi hk_tri
          linarith
        · have hSubLo : ({plCurve V ((k.val : ℝ) - (1 / 1024 : ℝ)), V[k.val]'k.isLt,
              plCurve V ((k.val : ℝ) + (1 / 1024 : ℝ))} : Set R3) ⊆
              {p : R3 | p 2 ≤ (-3 / 16 : ℝ)} := by
            intro p hp
            rcases hp with rfl | rfl | rfl
            · change (plCurve V ((k.val : ℝ) - 1 / 1024)) 2 ≤ (-3 / 16 : ℝ)
              rw [hk2, show ((2 : ℕ) : ℝ) - 1 / 1024 = ((1 : ℕ) : ℝ) + 1023 / 1024 by norm_num,
                  hPlAt 1 (1023 / 1024) (by omega) (by norm_num) (by norm_num), hLin]
              simp only [hV_list]
              dsimp [v₀, v₁, v₂, v₃, q64ToR3, BraidClosure.mkR3]
              norm_num
            · change (V[k.val]'k.isLt) 2 ≤ (-3 / 16 : ℝ)
              simp only [hk2, hV_list]
              dsimp [v₀, v₁, v₂, v₃, q64ToR3, BraidClosure.mkR3]
              norm_num
            · change (plCurve V ((k.val : ℝ) + 1 / 1024)) 2 ≤ (-3 / 16 : ℝ)
              rw [hk2, hPlAt 2 (1 / 1024) (by omega) (by norm_num) (by norm_num), hLin]
              simp only [hV_list]
              dsimp [v₀, v₁, v₂, v₃, q64ToR3, BraidClosure.mkR3]
              norm_num
          have hq_le : q 2 ≤ (-3 / 16 : ℝ) := convexHull_min hSubLo hConvLo hk_tri
          linarith
        · have hSubLo : ({plCurve V ((k.val : ℝ) - (1 / 1024 : ℝ)), V[k.val]'k.isLt,
              plCurve V ((k.val : ℝ) + (1 / 1024 : ℝ))} : Set R3) ⊆
              {p : R3 | p 2 ≤ (-3 / 16 : ℝ)} := by
            intro p hp
            rcases hp with rfl | rfl | rfl
            · change (plCurve V ((k.val : ℝ) - 1 / 1024)) 2 ≤ (-3 / 16 : ℝ)
              rw [hk3, show ((3 : ℕ) : ℝ) - 1 / 1024 = ((2 : ℕ) : ℝ) + 1023 / 1024 by norm_num,
                  hPlAt 2 (1023 / 1024) (by omega) (by norm_num) (by norm_num), hLin]
              simp only [hV_list]
              dsimp [v₀, v₁, v₂, v₃, q64ToR3, BraidClosure.mkR3]
              norm_num
            · change (V[k.val]'k.isLt) 2 ≤ (-3 / 16 : ℝ)
              simp only [hk3, hV_list]
              dsimp [v₀, v₁, v₂, v₃, q64ToR3, BraidClosure.mkR3]
              norm_num
            · change (plCurve V ((k.val : ℝ) + 1 / 1024)) 2 ≤ (-3 / 16 : ℝ)
              rw [hk3, hPlAt 3 (1 / 1024) (by omega) (by norm_num) (by norm_num), hLin]
              simp only [hV_list]
              dsimp [v₀, v₁, v₂, v₃, q64ToR3, BraidClosure.mkR3]
              norm_num
          have hq_le : q 2 ≤ (-3 / 16 : ℝ) := convexHull_min hSubLo hConvLo hk_tri
          linarith
  have hC3 : ∀ u : ℝ, ∀ w ∈ openDisk2 1,
      frame6Tau2 (frame6Delta2 * u, (1 / 4 + (1 / 8) * w.1, (1 / 8) * (-1 : ℝ) * w.2)) =
        frame6BetaBox (u, (3 / 4 - (1 / 8) * w.1, (1 / 8) * w.2)) := by
    intro u w hw
    change w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 at hw
    have hw1 : w.1 < 1 := by nlinarith
    have hchi : symmStep ((3 / 4 - (1 / 8) * w.1) + 1 / 2) = 1 :=
      hSymmOne _ (by linarith)
    unfold frame6Tau2 frame6BetaBox
    dsimp only
    rw [hchi]
    congr 1 <;> ring
  have hC4 : ∀ θ ∈ Set.Icc ((3 / 2) * frame6Delta2) (2 * Real.pi - (3 / 2) * frame6Delta2),
      ∀ w ∈ openDisk2 1,
        frame6Tau2 ((-1 : ℝ) * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * (-1 : ℝ) * w.2)) ∉
          frame6BetaBox '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
    rintro θ hθ w hw ⟨⟨u, ⟨v, zb⟩⟩, ⟨hu, hv, hzb⟩, heq⟩
    change w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 at hw
    have hw1 : w.1 < 1 := by nlinarith
    have hw2 : w.2 < 1 := by nlinarith
    have h2 : (frame6BetaBox (u, (v, zb))) 2 =
        (frame6Tau2 ((-1 : ℝ) * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * (-1 : ℝ) * w.2))) 2 :=
      congr_arg (fun q : R3 => q 2) heq
    change (3 / 16 : ℝ) * (1 - v) = (3 / 16 : ℝ) * (1 / 4 + (1 / 16) * w.1) at h2
    have hv_eq : v = 3 / 4 - (1 / 16) * w.1 := by linarith
    have hchi : symmStep (v + 1 / 2) = 1 := hSymmOne _ (by linarith)
    set rb : ℝ := 3 / 4 - (1 / 16) * zb
    set r2 : ℝ := 3 / 4 + (1 / 16) * ((1 / 16) * (-1 : ℝ) * w.2)
    have hrb : 0 < rb := by dsimp [rb]; linarith [hzb.2]
    have hr2 : 0 < r2 := by dsimp [r2]; linarith [hw2]
    have h0_raw : (frame6BetaBox (u, (v, zb))) 0 =
        (frame6Tau2 ((-1 : ℝ) * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * (-1 : ℝ) * w.2))) 0 :=
      congr_arg (fun q : R3 => q 0) heq
    have h1_raw : (frame6BetaBox (u, (v, zb))) 1 =
        (frame6Tau2 ((-1 : ℝ) * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * (-1 : ℝ) * w.2))) 1 :=
      congr_arg (fun q : R3 => q 1) heq
    change rb * ((1 - symmStep (v + 1 / 2)) +
        symmStep (v + 1 / 2) * Real.cos (frame6Delta2 * u)) =
      r2 * Real.cos ((-1 : ℝ) * θ) at h0_raw
    change (1 - symmStep (v + 1 / 2)) * (1 / 16 + (3 / 4) * frame6Delta2 * u) +
        symmStep (v + 1 / 2) * rb * Real.sin (frame6Delta2 * u) =
      r2 * Real.sin ((-1 : ℝ) * θ) at h1_raw
    rw [hchi] at h0_raw h1_raw
    have h0 : rb * Real.cos (frame6Delta2 * u) = r2 * Real.cos ((-1 : ℝ) * θ) := by
      linarith
    have h1 : rb * Real.sin (frame6Delta2 * u) = r2 * Real.sin ((-1 : ℝ) * θ) := by
      linarith
    have hsq : rb ^ 2 = r2 ^ 2 := by
      calc rb ^ 2 = rb ^ 2 * (Real.sin (frame6Delta2 * u) ^ 2 +
              Real.cos (frame6Delta2 * u) ^ 2) := by
            rw [Real.sin_sq_add_cos_sq, mul_one]
        _ = (rb * Real.cos (frame6Delta2 * u)) ^ 2 +
            (rb * Real.sin (frame6Delta2 * u)) ^ 2 := by ring
        _ = (r2 * Real.cos ((-1 : ℝ) * θ)) ^ 2 +
            (r2 * Real.sin ((-1 : ℝ) * θ)) ^ 2 := by rw [h0, h1]
        _ = r2 ^ 2 * (Real.sin ((-1 : ℝ) * θ) ^ 2 +
            Real.cos ((-1 : ℝ) * θ) ^ 2) := by ring
        _ = r2 ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    have hrb_eq : rb = r2 := by nlinarith
    rw [← hrb_eq] at h0 h1
    have hcos : Real.cos (frame6Delta2 * u) = Real.cos ((-1 : ℝ) * θ) :=
      mul_left_cancel₀ (ne_of_gt hrb) h0
    have hsin : Real.sin (frame6Delta2 * u) = Real.sin ((-1 : ℝ) * θ) :=
      mul_left_cancel₀ (ne_of_gt hrb) h1
    obtain ⟨k, hk⟩ := hAngleEq (frame6Delta2 * u) ((-1 : ℝ) * θ) hcos hsin
    have hDel_pos : 0 < frame6Delta2 := by unfold frame6Delta2; norm_num
    have hsum_lo : (1 / 4) * frame6Delta2 ≤ θ + frame6Delta2 * u := by
      nlinarith [hθ.1, hu.1, hDel_pos]
    have hsum_hi : θ + frame6Delta2 * u ≤ 2 * Real.pi - (1 / 4) * frame6Delta2 := by
      nlinarith [hθ.2, hu.2, hDel_pos]
    have hk_eq : (k : ℝ) * (2 * Real.pi) = θ + frame6Delta2 * u := by linarith
    have hk_gt : (0 : ℝ) < (k : ℝ) := by
      nlinarith [hsum_lo, hDel_pos, hk_eq, Real.pi_pos]
    have hk_lt : (k : ℝ) < (1 : ℝ) := by
      nlinarith [hsum_hi, hDel_pos, hk_eq, Real.pi_pos]
    have hk_gt_z : (0 : ℤ) < k := by exact_mod_cast hk_gt
    have hk_lt_z : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  exact ⟨hC1, hC2, hC3, hC4⟩


theorem f6s_angle_sheared_tube_transfer_and_tau1_gluing : (RBGGaussHomotopyInv →
      ∀ (K : Knot) (m : ℤ) (τ τ' : ℝ × (ℝ × ℝ) → R3) (α : ℝ × ℝ → ℝ),
        IsFramedTube K m τ →
        ContDiff ℝ (⊤ : ℕ∞) τ' →
        (∀ θ w, τ' (θ + 2 * Real.pi, w) = τ' (θ, w)) →
        ContDiff ℝ (⊤ : ℕ∞) α →
        (∀ θ w₁, α (θ + 2 * Real.pi, w₁) = α (θ, w₁) + 2 * Real.pi) →
        (∀ w₁ θ, 0 < deriv (fun u => α (u, w₁)) θ) →
        (∀ θ, α (θ, 0) = θ) →
        (∀ θ : ℝ, ∀ w ∈ openDisk2 1, τ' (θ, w) = τ (α (θ, w.1), w)) →
        IsFramedTube K m τ' ∧
        (∀ R : ℝ, 0 < R → R ≤ 1 →
          τ' '' Set.prod Set.univ (openDisk2 R) = τ '' Set.prod Set.univ (openDisk2 R))) ∧
    (∀ (τ₁ : ℝ × (ℝ × ℝ) → R3),
      ContDiff ℝ (⊤ : ℕ∞) frame6BetaBoxSheared →
      (∀ v : ℝ, StrictMono (fun u => frame6BoxShear1 u v)) →
      (∀ ut v : ℝ, 5 / 4 ≤ |ut| → frame6BoxShear1 ut v = ut) →
      ContDiff ℝ (⊤ : ℕ∞) τ₁ →
      (∀ θ w, τ₁ (θ + 2 * Real.pi, w) = τ₁ (θ, w)) →
      (∀ θ ∈ Set.Icc (-(3 / 2) * frame6Delta1) ((3 / 2) * frame6Delta1),
        ∀ w ∈ openDisk2 1,
          τ₁ (θ, w) = frame6BetaBox (θ / frame6Delta1, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2))) →
      ContDiff ℝ (⊤ : ℕ∞) (frame6Tau1Sheared τ₁) ∧
      (∀ θ w, frame6Tau1Sheared τ₁ (θ + 2 * Real.pi, w) = frame6Tau1Sheared τ₁ (θ, w)) ∧
      (∀ θ : ℝ, ∀ w ∈ openDisk2 1,
        frame6Tau1Sheared τ₁ (θ, w) =
          τ₁ (f6sAngleShear frame6Delta1 θ (-3 / 4 + (1 / 8) * w.1), w)) ∧
      (∀ θ ∈ Set.Icc (-(3 / 2) * frame6Delta1) ((3 / 2) * frame6Delta1),
        ∀ w ∈ openDisk2 1,
          frame6Tau1Sheared τ₁ (θ, w) =
            frame6BetaBoxSheared (θ / frame6Delta1, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2))) ∧
      (∀ θ ∈ Set.Icc ((3 / 2) * frame6Delta1) (2 * Real.pi - (3 / 2) * frame6Delta1),
        ∀ w : ℝ × ℝ,
          frame6Tau1Sheared τ₁ (θ, w) = τ₁ (θ, w))) :=
by
  constructor
  · 
    intro hGauss K m τ τ' α hTau hTau'_sm hTau'_per hα_sm hα_per hα_pos hα_zero hTau'_eq
    rcases hTau with ⟨hTau_sm, hTau_per, hTau_core, hTau_inj, hTau_det, hTau_lk⟩
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let mod2pi : ℝ → ℝ := fun x => x - (Int.floor (x / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
    have hmod_mem : ∀ x : ℝ, mod2pi x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      intro x
      have hle : ((Int.floor (x / (2 * Real.pi)) : ℤ) : ℝ) ≤ x / (2 * Real.pi) :=
        Int.floor_le (x / (2 * Real.pi))
      have hlt : x / (2 * Real.pi) < ((Int.floor (x / (2 * Real.pi)) : ℤ) : ℝ) + 1 :=
        Int.lt_floor_add_one (x / (2 * Real.pi))
      have hle' := (le_div_iff₀ h2pi).mp hle
      have hlt' := (div_lt_iff₀ h2pi).mp hlt
      exact ⟨by dsimp [mod2pi]; linarith, by dsimp [mod2pi]; linarith⟩
    have hTau_mod : ∀ (x : ℝ) (w : ℝ × ℝ), τ (x, w) = τ (mod2pi x, w) := by
      intro x w
      have hper : Function.Periodic (fun u => τ (u, w)) (2 * Real.pi) := fun u => hTau_per u w
      have hx : x = mod2pi x + (Int.floor (x / (2 * Real.pi)) : ℝ) * (2 * Real.pi) := by
        dsimp [mod2pi]; ring
      conv_lhs => rw [hx]
      exact hper.int_mul (Int.floor (x / (2 * Real.pi))) (mod2pi x)
    have hMono : ∀ w₁ : ℝ, StrictMono (fun u => α (u, w₁)) :=
      fun w₁ => strictMono_of_deriv_pos (hα_pos w₁)
    have hα_int : ∀ (w₁ : ℝ) (k : ℤ) (u : ℝ),
        α (u + (k : ℝ) * (2 * Real.pi), w₁) = α (u, w₁) + (k : ℝ) * (2 * Real.pi) := by
      intro w₁ k u
      let d : ℝ → ℝ := fun x => α (x, w₁) - x
      have hd_per : Function.Periodic d (2 * Real.pi) := by
        intro x
        dsimp [d]
        rw [hα_per x w₁]
        ring
      have hk := hd_per.int_mul k u
      dsimp [d] at hk
      linarith
    have hSurj : ∀ w₁ : ℝ, Function.Surjective (fun u => α (u, w₁)) := by
      intro w₁ y
      obtain ⟨N, hN⟩ := exists_nat_gt (|y - α (0, w₁)| / (2 * Real.pi))
      have hN_mul : |y - α (0, w₁)| < (N : ℝ) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hN
      have habs := abs_lt.mp hN_mul
      let a : ℝ := -((N : ℝ) * (2 * Real.pi))
      let b : ℝ := (N : ℝ) * (2 * Real.pi)
      have hab : a ≤ b := by
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        dsimp [a, b]; nlinarith
      have hfa : α (a, w₁) ≤ y := by
        have ha_eq : a = 0 + ((-(N : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
          dsimp [a]; push_cast; ring
        rw [ha_eq, hα_int w₁ (-(N : ℤ)) 0]
        push_cast
        linarith [habs.1]
      have hfb : y ≤ α (b, w₁) := by
        have hb_eq : b = 0 + ((N : ℤ) : ℝ) * (2 * Real.pi) := by
          dsimp [b]; push_cast; ring
        rw [hb_eq, hα_int w₁ (N : ℤ) 0]
        push_cast
        linarith [habs.2]
      have hcont : ContinuousOn (fun u => α (u, w₁)) (Set.Icc a b) :=
        (hα_sm.comp (contDiff_id.prodMk contDiff_const)).continuous.continuousOn
      obtain ⟨u, _, hu⟩ := intermediate_value_Icc hab hcont ⟨hfa, hfb⟩
      exact ⟨u, hu⟩
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
      unfold openDisk2; norm_num
    have h120 : ((1 / 2 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
      unfold openDisk2; norm_num
    have hCore' : ∀ θ : ℝ, τ' (θ, (0, 0)) = K.curve θ := by
      intro θ
      rw [hTau'_eq θ (0, 0) h00, hα_zero θ, hTau_core θ]
    have hInj' : Set.InjOn τ' (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) := by
      rintro ⟨θ₁, w⟩ ⟨hθ₁, hw⟩ ⟨θ₂, w'⟩ ⟨hθ₂, hw'⟩ heq
      rw [hTau'_eq θ₁ w hw, hTau'_eq θ₂ w' hw',
          hTau_mod (α (θ₁, w.1)) w, hTau_mod (α (θ₂, w'.1)) w'] at heq
      have hpair := @hTau_inj (mod2pi (α (θ₁, w.1)), w) ⟨hmod_mem (α (θ₁, w.1)), hw⟩
        (mod2pi (α (θ₂, w'.1)), w') ⟨hmod_mem (α (θ₂, w'.1)), hw'⟩ heq
      have hw_eq : w = w' := congr_arg Prod.snd hpair
      subst hw_eq
      have hmod_eq : mod2pi (α (θ₁, w.1)) = mod2pi (α (θ₂, w.1)) := congr_arg Prod.fst hpair
      let k : ℤ := Int.floor (α (θ₁, w.1) / (2 * Real.pi)) -
        Int.floor (α (θ₂, w.1) / (2 * Real.pi))
      have hdiff : α (θ₁, w.1) - α (θ₂, w.1) = (k : ℝ) * (2 * Real.pi) := by
        dsimp [mod2pi, k] at hmod_eq ⊢
        push_cast
        linarith
      have hlt_lo : α (θ₂, w.1) - 2 * Real.pi < α (θ₁, w.1) := by
        have h1 : θ₂ - 2 * Real.pi < θ₁ := by linarith [hθ₁.1, hθ₂.2]
        have h2 := hMono w.1 h1
        dsimp only at h2
        have h3 : θ₂ - 2 * Real.pi = θ₂ + ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [h3, hα_int w.1 (-1) θ₂] at h2
        push_cast at h2
        linarith
      have hlt_hi : α (θ₁, w.1) < α (θ₂, w.1) + 2 * Real.pi := by
        have h1 : θ₁ < θ₂ + 2 * Real.pi := by linarith [hθ₁.2, hθ₂.1]
        have h2 := hMono w.1 h1
        dsimp only at h2
        rw [hα_per θ₂ w.1] at h2
        exact h2
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [hdiff, hlt_lo, Real.pi_pos]
      have hk_lt : (k : ℝ) < (1 : ℝ) := by nlinarith [hdiff, hlt_hi, Real.pi_pos]
      have hk_gt_z : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have hk_lt_z : k < (1 : ℤ) := by exact_mod_cast hk_lt
      have hk0 : k = 0 := by omega
      have hα_eq : α (θ₁, w.1) = α (θ₂, w.1) := by
        rw [hk0] at hdiff
        push_cast at hdiff
        linarith
      exact Prod.ext ((hMono w.1).injective hα_eq) rfl
    have hDet' : ∀ θ : ℝ, ∀ w ∈ openDisk2 1,
        let L := fderiv ℝ τ' (θ, w)
        0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) := by
      intro θ w hw
      let Φ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p => (α (p.1, p.2.1), p.2)
      have hΦ_sm : ContDiff ℝ (⊤ : ℕ∞) Φ :=
        (hα_sm.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk contDiff_snd
      have hDisk_open : IsOpen (openDisk2 1) :=
        isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      have hU_open : IsOpen (Set.prod (Set.univ : Set ℝ) (openDisk2 1)) :=
        isOpen_univ.prod hDisk_open
      have hev : τ' =ᶠ[nhds (θ, w)] (τ ∘ Φ) := by
        apply Filter.eventuallyEq_of_mem (hU_open.mem_nhds ⟨trivial, hw⟩)
        rintro ⟨θ', w'⟩ ⟨_, hw'⟩
        exact hTau'_eq θ' w' hw'
      set L₀ := fderiv ℝ τ (α (θ, w.1), w)
      set D := fderiv ℝ Φ (θ, w)
      have hL_eq : fderiv ℝ τ' (θ, w) = L₀.comp D := by
        rw [hev.fderiv_eq]
        exact fderiv_comp (θ, w)
          (hTau_sm.differentiable (by simp) (Φ (θ, w)))
          (hΦ_sm.differentiable (by simp) (θ, w))
      have hΦ_fd : HasFDerivAt Φ D (θ, w) :=
        (hΦ_sm.differentiable (by simp) (θ, w)).hasFDerivAt
      set du : ℝ := deriv (fun u => α (u, w.1)) θ
      set dv : ℝ := deriv (fun v => α (θ, v)) w.1
      have hD1 : D (1, (0, 0)) = (du, (0, 0)) := by
        have hc1 : HasDerivAt (fun u : ℝ => (u, w)) (1, (0, 0)) θ :=
          (hasDerivAt_id θ).prodMk (hasDerivAt_const θ w)
        have hcomp1 : HasDerivAt (Φ ∘ fun u : ℝ => (u, w)) (D (1, (0, 0))) θ :=
          hΦ_fd.comp_hasDerivAt θ hc1
        have hα_u : HasDerivAt (fun u : ℝ => α (u, w.1)) du θ :=
          ((hα_sm.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) θ).hasDerivAt
        have hdir1 : HasDerivAt (fun u : ℝ => (α (u, w.1), w)) (du, (0, 0)) θ :=
          hα_u.prodMk (hasDerivAt_const θ w)
        exact hcomp1.unique hdir1
      have hD2 : D (0, (1, 0)) = (dv, (1, 0)) := by
        have hc2 : HasDerivAt (fun v : ℝ => (θ, (v, w.2))) (0, (1, 0)) w.1 :=
          (hasDerivAt_const w.1 θ).prodMk ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2))
        have hcomp2 : HasDerivAt (Φ ∘ fun v : ℝ => (θ, (v, w.2))) (D (0, (1, 0))) w.1 :=
          hΦ_fd.comp_hasDerivAt w.1 hc2
        have hα_v : HasDerivAt (fun v : ℝ => α (θ, v)) dv w.1 :=
          ((hα_sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) w.1).hasDerivAt
        have hdir2 : HasDerivAt (fun v : ℝ => (α (θ, v), (v, w.2))) (dv, (1, 0)) w.1 :=
          hα_v.prodMk ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2))
        exact hcomp2.unique hdir2
      have hD3 : D (0, (0, 1)) = (0, (0, 1)) := by
        have hc3 : HasDerivAt (fun z : ℝ => (θ, (w.1, z))) (0, (0, 1)) w.2 :=
          (hasDerivAt_const w.2 θ).prodMk ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2))
        have hcomp3 : HasDerivAt (Φ ∘ fun z : ℝ => (θ, (w.1, z))) (D (0, (0, 1))) w.2 :=
          hΦ_fd.comp_hasDerivAt w.2 hc3
        have hdir3 : HasDerivAt (fun z : ℝ => (α (θ, w.1), (w.1, z))) (0, (0, 1)) w.2 :=
          (hasDerivAt_const w.2 (α (θ, w.1))).prodMk
            ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2))
        exact hcomp3.unique hdir3
      have hD1_vec : (du, ((0 : ℝ), (0 : ℝ))) = du • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) := by
        ext <;> simp
      have hD2_vec : (dv, ((1 : ℝ), (0 : ℝ))) =
          dv • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by
        ext <;> simp
      have hL1 : (fderiv ℝ τ' (θ, w)) (1, (0, 0)) = du • L₀ (1, (0, 0)) := by
        rw [hL_eq, ContinuousLinearMap.comp_apply, hD1, hD1_vec, map_smul]
      have hL2 : (fderiv ℝ τ' (θ, w)) (0, (1, 0)) = dv • L₀ (1, (0, 0)) + L₀ (0, (1, 0)) := by
        rw [hL_eq, ContinuousLinearMap.comp_apply, hD2, hD2_vec, map_add, map_smul]
      have hL3 : (fderiv ℝ τ' (θ, w)) (0, (0, 1)) = L₀ (0, (0, 1)) := by
        rw [hL_eq, ContinuousLinearMap.comp_apply, hD3]
      have hR3_smul : ∀ (c : ℝ) (x : R3) (j : Fin 3), (c • x) j = c * x j :=
        fun c x j => (inscribedProjR3 j).map_smul c x
      have hR3_add : ∀ (x y : R3) (j : Fin 3), (x + y) j = x j + y j :=
        fun x y j => (inscribedProjR3 j).map_add x y
      change 0 < det3Vec ((fderiv ℝ τ' (θ, w)) (1, (0, 0)))
        ((fderiv ℝ τ' (θ, w)) (0, (1, 0)))
        ((fderiv ℝ τ' (θ, w)) (0, (0, 1)))
      rw [hL1, hL2, hL3]
      have hDet_eq :
          det3Vec (du • L₀ (1, (0, 0))) (dv • L₀ (1, (0, 0)) + L₀ (0, (1, 0))) (L₀ (0, (0, 1))) =
          du * det3Vec (L₀ (1, (0, 0))) (L₀ (0, (1, 0))) (L₀ (0, (0, 1))) := by
        unfold det3Vec
        simp only [hR3_add, hR3_smul]
        ring
      rw [hDet_eq]
      exact mul_pos (hα_pos w.1 θ) (hTau_det (α (θ, w.1)) w hw)
    have hLk' : gaussLinking K.curve (fun θ => τ' (θ, (1 / 2, 0))) = (m : ℝ) := by
      have hpush_eq :
          (fun θ => τ' (θ, (1 / 2, 0))) = (fun θ => τ (α (θ, 1 / 2), (1 / 2, 0))) := by
        funext θ
        exact hTau'_eq θ (1 / 2, 0) h120
      rw [hpush_eq]
      let γ₁ : ℝ × ℝ → R3 := fun q => K.curve q.2
      let γ₂ : ℝ × ℝ → R3 := fun q => τ ((1 - q.1) * q.2 + q.1 * α (q.2, 1 / 2), (1 / 2, 0))
      have hγ₁_sm : ContDiff ℝ (⊤ : ℕ∞) γ₁ := K.smooth.comp contDiff_snd
      have hγ₁_per : ∀ u s : ℝ, γ₁ (u, s + 2 * Real.pi) = γ₁ (u, s) :=
        fun _ s => K.periodic s
      have hγ₂_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
        hTau_sm.comp
          (((((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
              (contDiff_fst.mul (hα_sm.comp (contDiff_snd.prodMk contDiff_const))))).prodMk
            contDiff_const)
      have hγ₂_per : ∀ u t : ℝ, γ₂ (u, t + 2 * Real.pi) = γ₂ (u, t) := by
        intro u t
        dsimp [γ₂]
        have hang : (1 - u) * (t + 2 * Real.pi) + u * α (t + 2 * Real.pi, 1 / 2) =
            ((1 - u) * t + u * α (t, 1 / 2)) + 2 * Real.pi := by
          rw [hα_per t (1 / 2)]; ring
        rw [hang]
        exact hTau_per _ (1 / 2, 0)
      have hdisj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, γ₁ (u, s) ≠ γ₂ (u, t) := by
        intro u _ s t heq
        dsimp [γ₁, γ₂] at heq
        rw [← hTau_core s, hTau_mod s (0, 0),
            hTau_mod ((1 - u) * t + u * α (t, 1 / 2)) (1 / 2, 0)] at heq
        have hpair := @hTau_inj (mod2pi s, (0, 0)) ⟨hmod_mem s, h00⟩
          (mod2pi ((1 - u) * t + u * α (t, 1 / 2)), (1 / 2, 0))
          ⟨hmod_mem ((1 - u) * t + u * α (t, 1 / 2)), h120⟩ heq
        have h012 : (0 : ℝ) = 1 / 2 := congr_arg (fun p => p.2.1) hpair
        norm_num at h012
      have hhom := hGauss γ₁ γ₂ hγ₁_sm hγ₁_per hγ₂_sm hγ₂_per hdisj
      have hγ₂_1 : (fun t => γ₂ (1, t)) = (fun t => τ (α (t, 1 / 2), (1 / 2, 0))) := by
        funext t; dsimp [γ₂]; congr 1; ext <;> simp
      have hγ₂_0 : (fun t => γ₂ (0, t)) = (fun t => τ (t, (1 / 2, 0))) := by
        funext t; dsimp [γ₂]; congr 1; ext <;> simp
      change gaussLinking (fun s => γ₁ (1, s)) (fun t => τ (α (t, 1 / 2), (1 / 2, 0))) = (m : ℝ)
      rw [← hγ₂_1, hhom, hγ₂_0]
      exact hTau_lk
    have hImg' : ∀ R : ℝ, 0 < R → R ≤ 1 →
        τ' '' Set.prod Set.univ (openDisk2 R) = τ '' Set.prod Set.univ (openDisk2 R) := by
      intro R hR_pos hR_le
      have hsub : openDisk2 R ⊆ openDisk2 1 := by
        intro w hw
        change w.1 ^ 2 + w.2 ^ 2 < R ^ 2 at hw
        change w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2
        nlinarith [hR_pos, hR_le]
      ext q
      constructor
      · rintro ⟨⟨θ, w⟩, ⟨_, hwR⟩, rfl⟩
        rw [hTau'_eq θ w (hsub hwR)]
        exact ⟨(α (θ, w.1), w), ⟨trivial, hwR⟩, rfl⟩
      · rintro ⟨⟨φ, w⟩, ⟨_, hwR⟩, rfl⟩
        obtain ⟨θ, hθ⟩ := hSurj w.1 φ
        dsimp only at hθ
        refine ⟨(θ, w), ⟨trivial, hwR⟩, ?_⟩
        rw [hTau'_eq θ w (hsub hwR), hθ]
    exact ⟨⟨hTau'_sm, hTau'_per, hCore', hInj', hDet', hLk'⟩, hImg'⟩
  · 
    intro τ₁ hBox_sm hShear_mono hShear_id hTau1_sm hTau1_per hCol1
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hDel1_pos : 0 < frame6Delta1 := by
      unfold frame6Delta1 frame6Delta2; linarith [Real.pi_pos]
    have hDel1_ne : frame6Delta1 ≠ 0 := ne_of_gt hDel1_pos
    have hDel1_lt : 2 * frame6Delta1 < Real.pi := by
      unfold frame6Delta1 frame6Delta2; linarith [Real.pi_pos]
    have hSymm_sm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
      unfold symmStep
      exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
    have hSymm_zero : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
      intro x hx
      unfold symmStep
      rw [Real.smoothTransition.zero_of_nonpos hx,
          Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    have hSymm_one : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
      intro x hx
      unfold symmStep
      rw [Real.smoothTransition.one_of_one_le hx,
          Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    have hChi_one : ∀ s : ℝ, |s| ≤ (11 / 8) * frame6Delta1 →
        1 - symmStep ((|s| - (11 / 8) * frame6Delta1) / ((1 / 16) * frame6Delta1)) = 1 := by
      intro s hs
      have harg : (|s| - (11 / 8) * frame6Delta1) / ((1 / 16) * frame6Delta1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      rw [hSymm_zero _ harg, sub_zero]
    have hChi_zero : ∀ s : ℝ, (23 / 16) * frame6Delta1 ≤ |s| →
        1 - symmStep ((|s| - (11 / 8) * frame6Delta1) / ((1 / 16) * frame6Delta1)) = 0 := by
      intro s hs
      have hden : (0 : ℝ) < (1 / 16) * frame6Delta1 := by positivity
      have harg : 1 ≤ (|s| - (11 / 8) * frame6Delta1) / ((1 / 16) * frame6Delta1) :=
        (le_div_iff₀ hden).mpr (by linarith)
      rw [hSymm_one _ harg, sub_self]
    have hFloor_lock : ∀ (θ : ℝ) (k : ℤ),
        -Real.pi ≤ θ - 2 * Real.pi * (k : ℝ) →
        θ - 2 * Real.pi * (k : ℝ) < Real.pi →
        Int.floor (θ / (2 * Real.pi) + 1 / 2) = k := by
      intro θ k hlo hhi
      rw [Int.floor_eq_iff]
      constructor
      · have h1 : ((k : ℝ) - 1 / 2) * (2 * Real.pi) ≤ θ := by linarith
        have h2 := (le_div_iff₀ h2pi).mpr h1
        linarith
      · have h1 : θ < ((k : ℝ) + 1 / 2) * (2 * Real.pi) := by linarith
        have h2 := (div_lt_iff₀ h2pi).mpr h1
        linarith
    have hTau1_shift : ∀ (k : ℤ) (s : ℝ) (w : ℝ × ℝ),
        τ₁ (2 * Real.pi * (k : ℝ) + s, w) = τ₁ (s, w) := by
      intro k s w
      have hper : Function.Periodic (fun u => τ₁ (u, w)) (2 * Real.pi) :=
        fun u => hTau1_per u w
      have heq : 2 * Real.pi * (k : ℝ) + s = s + (k : ℝ) * (2 * Real.pi) := by ring
      rw [heq]
      exact hper.int_mul k s
    
    have hB1 : ContDiff ℝ (⊤ : ℕ∞) (frame6Tau1Sheared τ₁) := by
      rw [contDiff_iff_contDiffAt]
      intro p₀
      let θ₀ : ℝ := p₀.1
      let k₀ : ℤ := Int.floor (θ₀ / (2 * Real.pi) + 1 / 2)
      let d₀ : ℝ := θ₀ - 2 * Real.pi * (k₀ : ℝ)
      have hd₀_lo : -Real.pi ≤ d₀ := by
        have hfl : (k₀ : ℝ) ≤ θ₀ / (2 * Real.pi) + 1 / 2 :=
          Int.floor_le (θ₀ / (2 * Real.pi) + 1 / 2)
        have hle : (k₀ : ℝ) - 1 / 2 ≤ θ₀ / (2 * Real.pi) := by linarith
        have hle' := (le_div_iff₀ h2pi).mp hle
        dsimp [d₀]; linarith
      have hd₀_hi : d₀ < Real.pi := by
        have hfl : θ₀ / (2 * Real.pi) + 1 / 2 < (k₀ : ℝ) + 1 :=
          Int.lt_floor_add_one (θ₀ / (2 * Real.pi) + 1 / 2)
        have hlt : θ₀ / (2 * Real.pi) < (k₀ : ℝ) + 1 / 2 := by linarith
        have hlt' := (div_lt_iff₀ h2pi).mp hlt
        dsimp [d₀]; linarith
      by_cases h_far : (3 / 2) * frame6Delta1 ≤ |d₀|
      · have hall_k : ∀ k : ℤ, (3 / 2) * frame6Delta1 ≤ |θ₀ - 2 * Real.pi * (k : ℝ)| := by
          intro k
          rcases lt_trichotomy k k₀ with hk | rfl | hk
          · have hkle : k ≤ k₀ - 1 := by omega
            have hkr : (k : ℝ) ≤ (k₀ : ℝ) - 1 := by exact_mod_cast hkle
            have hpos : (3 / 2) * frame6Delta1 ≤ θ₀ - 2 * Real.pi * (k : ℝ) := by
              have : θ₀ - 2 * Real.pi * (k : ℝ) = d₀ + 2 * Real.pi * ((k₀ : ℝ) - (k : ℝ)) := by
                dsimp [d₀]; ring
              nlinarith [Real.pi_pos, hDel1_lt, hd₀_lo]
            exact le_trans hpos (le_abs_self _)
          · exact h_far
          · have hkge : k₀ + 1 ≤ k := by omega
            have hkr : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkge
            have hneg : (3 / 2) * frame6Delta1 ≤ -(θ₀ - 2 * Real.pi * (k : ℝ)) := by
              have : -(θ₀ - 2 * Real.pi * (k : ℝ)) =
                  2 * Real.pi * ((k : ℝ) - (k₀ : ℝ)) - d₀ := by
                dsimp [d₀]; ring
              nlinarith [Real.pi_pos, hDel1_lt, hd₀_hi]
            exact le_trans hneg (neg_le_abs _)
        let U₃ : Set (ℝ × (ℝ × ℝ)) :=
          Set.prod (Set.Ioo (θ₀ - (1 / 16) * frame6Delta1) (θ₀ + (1 / 16) * frame6Delta1))
            Set.univ
        have hU₃_open : IsOpen U₃ := isOpen_Ioo.prod isOpen_univ
        have hp₀_U₃ : p₀ ∈ U₃ := ⟨⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩, trivial⟩
        have hev₃ : frame6Tau1Sheared τ₁ =ᶠ[nhds p₀] τ₁ := by
          apply Filter.eventuallyEq_of_mem (hU₃_open.mem_nhds hp₀_U₃)
          rintro ⟨θ, w⟩ ⟨hθ_in, _⟩
          dsimp only [frame6Tau1Sheared]
          set k : ℤ := Int.floor (θ / (2 * Real.pi) + 1 / 2)
          have hk_bd := hall_k k
          have habs_ge : (23 / 16) * frame6Delta1 ≤ |θ - 2 * Real.pi * (k : ℝ)| := by
            rcases le_total 0 (θ₀ - 2 * Real.pi * (k : ℝ)) with h0 | h0
            · rw [abs_of_nonneg h0] at hk_bd
              have : (23 / 16) * frame6Delta1 ≤ θ - 2 * Real.pi * (k : ℝ) := by
                linarith [hθ_in.1, hk_bd]
              exact le_trans this (le_abs_self _)
            · rw [abs_of_nonpos h0] at hk_bd
              have : (23 / 16) * frame6Delta1 ≤ -(θ - 2 * Real.pi * (k : ℝ)) := by
                linarith [hθ_in.2, hk_bd]
              exact le_trans this (neg_le_abs _)
          rw [hChi_zero _ habs_ge]
          simp
        exact hTau1_sm.contDiffAt.congr_of_eventuallyEq hev₃
      · have h_far' : |d₀| < (3 / 2) * frame6Delta1 := lt_of_not_ge h_far
        have hd₀_abs := abs_lt.mp h_far'
        let g_sh : ℝ × (ℝ × ℝ) → R3 := fun p =>
          frame6BetaBoxSheared
            ((p.1 - 2 * Real.pi * (k₀ : ℝ)) / frame6Delta1,
             (-3 / 4 + (1 / 8) * p.2.1, (1 / 8) * p.2.2))
        have hg_sh_sm : ContDiff ℝ (⊤ : ℕ∞) g_sh :=
          hBox_sm.comp
            (((contDiff_fst.sub contDiff_const).div_const frame6Delta1).prodMk
              ((contDiff_const.add (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
                (contDiff_const.mul (contDiff_snd.comp contDiff_snd))))
        rcases lt_trichotomy d₀ 0 with hd_neg | hd_zero | hd_pos
        · 
          let U₂b : Set (ℝ × (ℝ × ℝ)) :=
            Set.prod (Set.Ioo (2 * Real.pi * (k₀ : ℝ) - 2 * frame6Delta1) (2 * Real.pi * (k₀ : ℝ)))
              Set.univ
          have hU₂b_open : IsOpen U₂b := isOpen_Ioo.prod isOpen_univ
          have hp₀_U₂b : p₀ ∈ U₂b :=
            ⟨⟨by dsimp [θ₀, d₀] at hd₀_abs ⊢; linarith [hd₀_abs.1, hDel1_pos],
              by dsimp [θ₀, d₀] at hd_neg ⊢; linarith⟩, trivial⟩
          let chi_neg : ℝ × (ℝ × ℝ) → ℝ := fun p =>
            1 - symmStep (((-(p.1 - 2 * Real.pi * (k₀ : ℝ))) - (11 / 8) * frame6Delta1) /
              ((1 / 16) * frame6Delta1))
          have hchi_neg_sm : ContDiff ℝ (⊤ : ℕ∞) chi_neg :=
            contDiff_const.sub (hSymm_sm.comp
              ((((contDiff_fst.sub contDiff_const).neg).sub contDiff_const).div_const _))
          let m_neg : ℝ × (ℝ × ℝ) → R3 := fun p =>
            (1 - chi_neg p) • τ₁ p + chi_neg p • g_sh p
          have hm_neg_sm : ContDiff ℝ (⊤ : ℕ∞) m_neg :=
            ((contDiff_const.sub hchi_neg_sm).smul hTau1_sm).add (hchi_neg_sm.smul hg_sh_sm)
          have hev₂b : frame6Tau1Sheared τ₁ =ᶠ[nhds p₀] m_neg := by
            apply Filter.eventuallyEq_of_mem (hU₂b_open.mem_nhds hp₀_U₂b)
            rintro ⟨θ, w⟩ ⟨hθ_in, _⟩
            have hfl : Int.floor (θ / (2 * Real.pi) + 1 / 2) = k₀ :=
              hFloor_lock θ k₀ (by linarith [hθ_in.1, hDel1_lt])
                (by linarith [hθ_in.2, Real.pi_pos])
            dsimp only [frame6Tau1Sheared, m_neg, chi_neg, g_sh]
            rw [hfl, abs_of_neg (by linarith [hθ_in.2])]
          exact hm_neg_sm.contDiffAt.congr_of_eventuallyEq hev₂b
        · 
          let U₁ : Set (ℝ × (ℝ × ℝ)) :=
            Set.prod
              (Set.Ioo (2 * Real.pi * (k₀ : ℝ) - (11 / 8) * frame6Delta1)
                       (2 * Real.pi * (k₀ : ℝ) + (11 / 8) * frame6Delta1))
              Set.univ
          have hU₁_open : IsOpen U₁ := isOpen_Ioo.prod isOpen_univ
          have hp₀_U₁ : p₀ ∈ U₁ :=
            ⟨⟨by dsimp [θ₀, d₀] at hd_zero ⊢; linarith [hDel1_pos],
              by dsimp [θ₀, d₀] at hd_zero ⊢; linarith [hDel1_pos]⟩, trivial⟩
          have hev₁ : frame6Tau1Sheared τ₁ =ᶠ[nhds p₀] g_sh := by
            apply Filter.eventuallyEq_of_mem (hU₁_open.mem_nhds hp₀_U₁)
            rintro ⟨θ, w⟩ ⟨hθ_in, _⟩
            have hfl : Int.floor (θ / (2 * Real.pi) + 1 / 2) = k₀ :=
              hFloor_lock θ k₀ (by linarith [hθ_in.1, hDel1_lt, hDel1_pos])
                (by linarith [hθ_in.2, hDel1_lt, hDel1_pos])
            have habs_le : |θ - 2 * Real.pi * (k₀ : ℝ)| ≤ (11 / 8) * frame6Delta1 :=
              abs_le.mpr ⟨by linarith [hθ_in.1], by linarith [hθ_in.2]⟩
            dsimp only [frame6Tau1Sheared, g_sh]
            rw [hfl, hChi_one _ habs_le]
            simp
          exact hg_sh_sm.contDiffAt.congr_of_eventuallyEq hev₁
        · 
          let U₂a : Set (ℝ × (ℝ × ℝ)) :=
            Set.prod (Set.Ioo (2 * Real.pi * (k₀ : ℝ)) (2 * Real.pi * (k₀ : ℝ) + 2 * frame6Delta1))
              Set.univ
          have hU₂a_open : IsOpen U₂a := isOpen_Ioo.prod isOpen_univ
          have hp₀_U₂a : p₀ ∈ U₂a :=
            ⟨⟨by dsimp [θ₀, d₀] at hd_pos ⊢; linarith,
              by dsimp [θ₀, d₀] at hd₀_abs ⊢; linarith [hd₀_abs.2, hDel1_pos]⟩, trivial⟩
          let chi_pos : ℝ × (ℝ × ℝ) → ℝ := fun p =>
            1 - symmStep (((p.1 - 2 * Real.pi * (k₀ : ℝ)) - (11 / 8) * frame6Delta1) /
              ((1 / 16) * frame6Delta1))
          have hchi_pos_sm : ContDiff ℝ (⊤ : ℕ∞) chi_pos :=
            contDiff_const.sub (hSymm_sm.comp
              (((contDiff_fst.sub contDiff_const).sub contDiff_const).div_const _))
          let m_pos : ℝ × (ℝ × ℝ) → R3 := fun p =>
            (1 - chi_pos p) • τ₁ p + chi_pos p • g_sh p
          have hm_pos_sm : ContDiff ℝ (⊤ : ℕ∞) m_pos :=
            ((contDiff_const.sub hchi_pos_sm).smul hTau1_sm).add (hchi_pos_sm.smul hg_sh_sm)
          have hev₂a : frame6Tau1Sheared τ₁ =ᶠ[nhds p₀] m_pos := by
            apply Filter.eventuallyEq_of_mem (hU₂a_open.mem_nhds hp₀_U₂a)
            rintro ⟨θ, w⟩ ⟨hθ_in, _⟩
            have hfl : Int.floor (θ / (2 * Real.pi) + 1 / 2) = k₀ :=
              hFloor_lock θ k₀ (by linarith [hθ_in.1, Real.pi_pos])
                (by linarith [hθ_in.2, hDel1_lt])
            dsimp only [frame6Tau1Sheared, m_pos, chi_pos, g_sh]
            rw [hfl, abs_of_pos (by linarith [hθ_in.1])]
          exact hm_pos_sm.contDiffAt.congr_of_eventuallyEq hev₂a
    
    have hB2 : ∀ θ w, frame6Tau1Sheared τ₁ (θ + 2 * Real.pi, w) = frame6Tau1Sheared τ₁ (θ, w) := by
      intro θ w
      have harg : (θ + 2 * Real.pi) / (2 * Real.pi) + 1 / 2 =
          (θ / (2 * Real.pi) + 1 / 2) + 1 := by
        field_simp [hpi_ne]; ring
      have hsym : (θ + 2 * Real.pi) -
            2 * Real.pi * (Int.floor ((θ + 2 * Real.pi) / (2 * Real.pi) + 1 / 2) : ℝ) =
          θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi) + 1 / 2) : ℝ) := by
        rw [harg, Int.floor_add_one]
        push_cast
        ring
      dsimp only [frame6Tau1Sheared]
      rw [hsym, hTau1_per θ w]
    
    have hCore_col : ∀ (θ : ℝ), ∀ w ∈ openDisk2 1,
        let k := Int.floor (θ / (2 * Real.pi) + 1 / 2)
        let θ_sym := θ - 2 * Real.pi * (k : ℝ)
        |θ_sym| ≤ (3 / 2) * frame6Delta1 →
        frame6Tau1Sheared τ₁ (θ, w) =
          frame6BetaBoxSheared (θ_sym / frame6Delta1, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2)) := by
      intro θ w hw k θ_sym hle
      dsimp only [frame6Tau1Sheared]
      change (1 - symmStep ((|θ_sym| - (11 / 8) * frame6Delta1) / ((1 / 16) * frame6Delta1)) |>
        fun chi_col =>
          (1 - chi_col) • τ₁ (θ, w) +
          chi_col • frame6BetaBoxSheared
            (θ_sym / frame6Delta1, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2))) =
        frame6BetaBoxSheared (θ_sym / frame6Delta1, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2))
      dsimp only
      rcases le_or_gt (|θ_sym|) ((5 / 4) * frame6Delta1) with h_in | h_ann
      · rw [hChi_one θ_sym (by linarith [h_in, hDel1_pos])]
        simp
      · have hut : 5 / 4 ≤ |θ_sym / frame6Delta1| := by
          rw [abs_div, abs_of_pos hDel1_pos]
          exact (le_div_iff₀ hDel1_pos).mpr (by linarith)
        have hbox_eq :
            frame6BetaBoxSheared
              (θ_sym / frame6Delta1, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2)) =
            frame6BetaBox (θ_sym / frame6Delta1, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2)) := by
          unfold frame6BetaBoxSheared
          dsimp only
          rw [hShear_id (θ_sym / frame6Delta1) (-3 / 4 + (1 / 8) * w.1) hut]
        have hθ_sym_mem : θ_sym ∈ Set.Icc (-(3 / 2) * frame6Delta1) ((3 / 2) * frame6Delta1) := by
          have hab := abs_le.mp hle
          exact ⟨by linarith [hab.1], hab.2⟩
        have hτ1_eq : τ₁ (θ, w) =
            frame6BetaBoxSheared
              (θ_sym / frame6Delta1, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2)) := by
          have hθ_split : θ = 2 * Real.pi * (k : ℝ) + θ_sym := by dsimp [θ_sym]; ring
          conv_lhs => rw [hθ_split]
          rw [hTau1_shift k θ_sym w, hCol1 θ_sym hθ_sym_mem w hw, hbox_eq]
        rw [hτ1_eq, ← add_smul, sub_add_cancel, one_smul]
    
    have hB3 : ∀ θ : ℝ, ∀ w ∈ openDisk2 1,
        frame6Tau1Sheared τ₁ (θ, w) =
          τ₁ (f6sAngleShear frame6Delta1 θ (-3 / 4 + (1 / 8) * w.1), w) := by
      intro θ w hw
      set k : ℤ := Int.floor (θ / (2 * Real.pi) + 1 / 2)
      set θ_sym : ℝ := θ - 2 * Real.pi * (k : ℝ)
      set v_w : ℝ := -3 / 4 + (1 / 8) * w.1
      dsimp only [f6sAngleShear]
      change frame6Tau1Sheared τ₁ (θ, w) =
        τ₁ (2 * Real.pi * (k : ℝ) +
          (if |θ_sym| ≤ (3 / 2) * frame6Delta1 then
            frame6Delta1 * frame6BoxShear1 (θ_sym / frame6Delta1) v_w
           else θ_sym), w)
      split_ifs with h_if
      · rw [hCore_col θ w hw h_if, hTau1_shift k _ w]
        set u_sh : ℝ := frame6BoxShear1 (θ_sym / frame6Delta1) v_w
        have hab := abs_le.mp h_if
        have hu_lo : -(3 / 2 : ℝ) ≤ θ_sym / frame6Delta1 :=
          (le_div_iff₀ hDel1_pos).mpr (by linarith [hab.1])
        have hu_hi : θ_sym / frame6Delta1 ≤ (3 / 2 : ℝ) :=
          (div_le_iff₀ hDel1_pos).mpr hab.2
        have hsh_lo : -(3 / 2 : ℝ) ≤ u_sh := by
          have h1 := (hShear_mono v_w).monotone hu_lo
          rw [hShear_id (-(3 / 2)) v_w (by norm_num)] at h1
          exact h1
        have hsh_hi : u_sh ≤ (3 / 2 : ℝ) := by
          have h1 := (hShear_mono v_w).monotone hu_hi
          rw [hShear_id (3 / 2) v_w (by norm_num)] at h1
          exact h1
        have h_ush_mem :
            frame6Delta1 * u_sh ∈ Set.Icc (-(3 / 2) * frame6Delta1) ((3 / 2) * frame6Delta1) :=
          ⟨by nlinarith [hDel1_pos, hsh_lo], by nlinarith [hDel1_pos, hsh_hi]⟩
        rw [hCol1 (frame6Delta1 * u_sh) h_ush_mem w hw, mul_div_cancel_left₀ u_sh hDel1_ne]
        rfl
      · have habs_ge : (23 / 16) * frame6Delta1 ≤ |θ_sym| := by linarith [h_if, hDel1_pos]
        dsimp only [frame6Tau1Sheared]
        change (1 - symmStep ((|θ_sym| - (11 / 8) * frame6Delta1) / ((1 / 16) * frame6Delta1)) |>
          fun chi_col =>
            (1 - chi_col) • τ₁ (θ, w) +
            chi_col • frame6BetaBoxSheared (θ_sym / frame6Delta1, (v_w, (1 / 8) * w.2))) =
          τ₁ (2 * Real.pi * (k : ℝ) + θ_sym, w)
        dsimp only
        rw [hChi_zero θ_sym habs_ge]
        have hcancel : 2 * Real.pi * (k : ℝ) + θ_sym = θ := by dsimp [θ_sym]; ring
        rw [hcancel]
        simp
    
    have hB4 : ∀ θ ∈ Set.Icc (-(3 / 2) * frame6Delta1) ((3 / 2) * frame6Delta1),
        ∀ w ∈ openDisk2 1,
          frame6Tau1Sheared τ₁ (θ, w) =
            frame6BetaBoxSheared (θ / frame6Delta1, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2)) := by
      intro θ hθ w hw
      have hk0 : Int.floor (θ / (2 * Real.pi) + 1 / 2) = 0 :=
        hFloor_lock θ 0
          (by push_cast; linarith [hθ.1, hDel1_lt, hDel1_pos])
          (by push_cast; linarith [hθ.2, hDel1_lt, hDel1_pos])
      have habs : |θ - 2 * Real.pi * ((0 : ℤ) : ℝ)| ≤ (3 / 2) * frame6Delta1 := by
        push_cast; simp only [mul_zero, sub_zero]
        exact abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
      have hcol := hCore_col θ w hw (by rw [hk0]; exact habs)
      rw [hk0] at hcol
      simpa using hcol
    
    have hB5 : ∀ θ ∈ Set.Icc ((3 / 2) * frame6Delta1) (2 * Real.pi - (3 / 2) * frame6Delta1),
        ∀ w : ℝ × ℝ,
          frame6Tau1Sheared τ₁ (θ, w) = τ₁ (θ, w) := by
      intro θ hθ w
      dsimp only [frame6Tau1Sheared]
      set k : ℤ := Int.floor (θ / (2 * Real.pi) + 1 / 2)
      have habs_ge : (23 / 16) * frame6Delta1 ≤ |θ - 2 * Real.pi * (k : ℝ)| := by
        by_cases hk : k ≤ 0
        · have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast hk
          have hpos : (23 / 16) * frame6Delta1 ≤ θ - 2 * Real.pi * (k : ℝ) := by
            nlinarith [hθ.1, hDel1_pos, Real.pi_pos, hkr]
          exact le_trans hpos (le_abs_self _)
        · have hk1 : 1 ≤ k := by omega
          have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hneg : (23 / 16) * frame6Delta1 ≤ -(θ - 2 * Real.pi * (k : ℝ)) := by
            nlinarith [hθ.2, hDel1_pos, Real.pi_pos, hkr]
          exact le_trans hneg (neg_le_abs _)
      rw [hChi_zero _ habs_ge]
      simp
    exact ⟨hB1, hB2, hB3, hB4, hB5⟩


theorem frame6_sheared_box_and_collar_tubes (hGauss : RBGGaussHomotopyInv)
    (hUpperZero : ∀ γ₁ γ₂ : ℝ → R3,
      ContDiff ℝ (⊤ : ℕ∞) γ₁ →
      (∀ θ, γ₁ (θ + 2 * Real.pi) = γ₁ θ) →
      ContDiff ℝ (⊤ : ℕ∞) γ₂ →
      (∀ θ, γ₂ (θ + 2 * Real.pi) = γ₂ θ) →
      DisjointUpperDiskBounds γ₁ γ₂ →
      gaussLinking γ₁ γ₂ = 0)
    (B_init G₆ R_in : Knot) (τ₁ : ℝ × (ℝ × ℝ) → R3)
    (hG6 : G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ))
    (hRin : IsInnerRLongitude R_in)
    (hTau1 : IsFramedTube B_init 0 τ₁)
    (hDisj12 : Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
      (frame6Tau2 '' Set.prod Set.univ (openDisk2 1)))
    (hDisj1Av : Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
      (rbgTorus3 ∪ Set.range G₆.curve))
    (hCol1 : ∀ θ ∈ Set.Icc (-(3 / 2) * frame6Delta1) ((3 / 2) * frame6Delta1),
      ∀ w ∈ openDisk2 1,
        τ₁ (θ, w) = frame6BetaBox (θ / frame6Delta1, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2)))
    (hNonRe1 : ∀ θ ∈ Set.Icc ((3 / 2) * frame6Delta1) (2 * Real.pi - (3 / 2) * frame6Delta1),
      ∀ w ∈ openDisk2 1,
        τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) ∉
          frame6BetaBox '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) :
    ContDiff ℝ (⊤ : ℕ∞) frame6BetaBoxSheared ∧
    Set.InjOn frame6BetaBoxSheared openBandBox3 ∧
    (∀ p ∈ openBandBox3,
      let L := fderiv ℝ frame6BetaBoxSheared p
      0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) ∧
    IsFramedTube B_init 0 (frame6Tau1Sheared τ₁) ∧
    IsFramedTube R_in 0 frame6Tau2Sheared ∧
    Disjoint (frame6Tau1Sheared τ₁ '' Set.prod Set.univ (openDisk2 1))
      (frame6Tau2Sheared '' Set.prod Set.univ (openDisk2 1)) ∧
    Disjoint (frame6Tau1Sheared τ₁ '' Set.prod Set.univ (openDisk2 1))
      (rbgTorus3 ∪ Set.range G₆.curve) ∧
    Disjoint (frame6Tau2Sheared '' Set.prod Set.univ (openDisk2 1))
      (rbgTorus3 ∪ Set.range G₆.curve) ∧
    Disjoint (frame6BetaBoxSheared '' openBandBox3)
      (rbgTorus3 ∪ Set.range G₆.curve) ∧
    Disjoint (frame6BetaBoxSheared '' openBandBox3)
      (frame6Tau2Sheared '' Set.prod Set.univ (openDisk2 (1 / 16))) ∧
    (∀ θ ∈ Set.Icc (-(3 / 2) * frame6Delta1) ((3 / 2) * frame6Delta1), ∀ w ∈ openDisk2 1,
      frame6Tau1Sheared τ₁ (θ, w) =
        frame6BetaBoxSheared (θ / frame6Delta1, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2))) ∧
    (∀ θ ∈ Set.Icc ((3 / 2) * frame6Delta1) (2 * Real.pi - (3 / 2) * frame6Delta1),
      ∀ w ∈ openDisk2 1,
        frame6Tau1Sheared τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) ∉
          frame6BetaBoxSheared '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) ∧
    (∀ θ ∈ Set.Icc (-(3 / 2) * frame6Delta2) ((3 / 2) * frame6Delta2), ∀ w ∈ openDisk2 1,
      frame6Tau2Sheared ((-1 : ℝ) * θ, (1 / 4 + (1 / 8) * w.1, (1 / 8) * (-1 : ℝ) * w.2)) =
        frame6BetaBoxSheared (-θ / frame6Delta2, (3 / 4 - (1 / 8) * w.1, (1 / 8) * w.2))) ∧
    (∀ θ ∈ Set.Icc ((3 / 2) * frame6Delta2) (2 * Real.pi - (3 / 2) * frame6Delta2),
      ∀ w ∈ openDisk2 1,
        frame6Tau2Sheared ((-1 : ℝ) * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * (-1 : ℝ) * w.2)) ∉
          frame6BetaBoxSheared '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) ∧
    (∀ θ z₂ : ℝ, z₂ ∈ Set.Ioo (-1 : ℝ) 1 →
      frame6Tau1Sheared τ₁ (θ, (0, z₂)) = τ₁ (θ, (0, z₂))) ∧
    (∀ φ z₂ : ℝ, frame6Tau2Sheared (φ, (1 / 4, z₂)) = frame6Tau2 (φ, (1 / 4, z₂))) :=
by
  have hEnv := corner_round_avoidance_and_radius_tools.1
  obtain ⟨hΨ_sm, hΨ_inj, hΨ_open, hΨ_comp, hΨ_fderiv, hShear_mono, hShear_id,
      hPhi_m34, hPhi_p34, hPhi_out, hAng⟩ := f6s_box_and_angle_shear_diffeo
  obtain ⟨hBox0_sm, hBox0_inj, hBox0_det, hBox0_av, hBox0_t2⟩ :=
    f6s_unsheared_betabox_embedding_and_avoidance hEnv G₆ hG6
  obtain ⟨hTau2_0, hTau2_av, hTau2_col, hTau2_nonre⟩ :=
    f6s_unsheared_tau2_tube_and_collar hUpperZero hEnv G₆ R_in hG6 hRin
  obtain ⟨hTransfer, hTau1_glue⟩ := f6s_angle_sheared_tube_transfer_and_tau1_gluing
  have hBox_eq : frame6BetaBoxSheared = frame6BetaBox ∘ f6sBoxShear3 := rfl
  have hC1 : ContDiff ℝ (⊤ : ℕ∞) frame6BetaBoxSheared := by
    rw [hBox_eq]
    exact hBox0_sm.comp hΨ_sm
  have hC2 : Set.InjOn frame6BetaBoxSheared openBandBox3 := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hq₁ : f6sBoxShear3 p₁ ∈ openBandBox3 := by
      rw [← hΨ_open]; exact ⟨p₁, hp₁, rfl⟩
    have hq₂ : f6sBoxShear3 p₂ ∈ openBandBox3 := by
      rw [← hΨ_open]; exact ⟨p₂, hp₂, rfl⟩
    exact hΨ_inj (hBox0_inj hq₁ hq₂ heq)
  have hC3 : ∀ p ∈ openBandBox3,
      let L := fderiv ℝ frame6BetaBoxSheared p
      0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) := by
    intro p hp
    have hq : f6sBoxShear3 p ∈ openBandBox3 := by
      rw [← hΨ_open]; exact ⟨p, hp, rfl⟩
    obtain ⟨hdu_pos, hD1, hD2, hD3⟩ := hΨ_fderiv p
    set L₀ := fderiv ℝ frame6BetaBox (f6sBoxShear3 p)
    set D := fderiv ℝ f6sBoxShear3 p
    have hL_eq : fderiv ℝ frame6BetaBoxSheared p = L₀.comp D := by
      change fderiv ℝ (frame6BetaBox ∘ f6sBoxShear3) p = L₀.comp D
      exact fderiv_comp p (hBox0_sm.differentiable (by simp) (f6sBoxShear3 p))
        (hΨ_sm.differentiable (by simp) p)
    set du : ℝ := deriv (fun u => frame6BoxShear1 u p.2.1) p.1
    set dv : ℝ := deriv (fun v => frame6BoxShear1 p.1 v) p.2.1
    have hD1_vec : (du, ((0 : ℝ), (0 : ℝ))) = du • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) := by
      ext <;> simp
    have hD2_vec : (dv, ((1 : ℝ), (0 : ℝ))) =
        dv • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by
      ext <;> simp
    have hL1 : (fderiv ℝ frame6BetaBoxSheared p) (1, (0, 0)) = du • L₀ (1, (0, 0)) := by
      rw [hL_eq, ContinuousLinearMap.comp_apply, hD1, hD1_vec, map_smul]
    have hL2 : (fderiv ℝ frame6BetaBoxSheared p) (0, (1, 0)) =
        dv • L₀ (1, (0, 0)) + L₀ (0, (1, 0)) := by
      rw [hL_eq, ContinuousLinearMap.comp_apply, hD2, hD2_vec, map_add, map_smul]
    have hL3 : (fderiv ℝ frame6BetaBoxSheared p) (0, (0, 1)) = L₀ (0, (0, 1)) := by
      rw [hL_eq, ContinuousLinearMap.comp_apply, hD3]
    have hR3_smul : ∀ (c : ℝ) (x : R3) (j : Fin 3), (c • x) j = c * x j :=
      fun c x j => (inscribedProjR3 j).map_smul c x
    have hR3_add : ∀ (x y : R3) (j : Fin 3), (x + y) j = x j + y j :=
      fun x y j => (inscribedProjR3 j).map_add x y
    change 0 < det3Vec ((fderiv ℝ frame6BetaBoxSheared p) (1, (0, 0)))
      ((fderiv ℝ frame6BetaBoxSheared p) (0, (1, 0)))
      ((fderiv ℝ frame6BetaBoxSheared p) (0, (0, 1)))
    rw [hL1, hL2, hL3]
    have hDet_eq :
        det3Vec (du • L₀ (1, (0, 0))) (dv • L₀ (1, (0, 0)) + L₀ (0, (1, 0))) (L₀ (0, (0, 1))) =
        du * det3Vec (L₀ (1, (0, 0))) (L₀ (0, (1, 0))) (L₀ (0, (0, 1))) := by
      unfold det3Vec
      simp only [hR3_add, hR3_smul]
      ring
    rw [hDet_eq]
    exact mul_pos hdu_pos (hBox0_det (f6sBoxShear3 p) hq)
  have hDel2_pos : 0 < frame6Delta2 := by
    unfold frame6Delta2; norm_num
  have hDel2_lt4 : frame6Delta2 < Real.pi / 4 := by
    unfold frame6Delta2; linarith [Real.pi_gt_three]
  have hDel1_pos : 0 < frame6Delta1 := by
    unfold frame6Delta1 frame6Delta2; linarith [Real.pi_pos]
  have hDel1_lt4 : frame6Delta1 < Real.pi / 4 := by
    unfold frame6Delta1 frame6Delta2; linarith [Real.pi_pos]
  obtain ⟨hT1_sm, hT1_per, hT1_ang, hC11, hT1_ext⟩ :=
    hTau1_glue τ₁ hC1 hShear_mono hShear_id hTau1.1 hTau1.2.1 hCol1
  obtain ⟨hA1_sm0, hA1_per0, hA1_pos0, hA1_zero0, _⟩ :=
    hAng frame6Delta1 hDel1_pos hDel1_lt4
  let α₁ : ℝ × ℝ → ℝ := fun q => f6sAngleShear frame6Delta1 q.1 (-3 / 4 + (1 / 8) * q.2)
  have hα₁_sm : ContDiff ℝ (⊤ : ℕ∞) α₁ := by
    have heq : α₁ = (fun q : ℝ × ℝ => f6sAngleShear frame6Delta1 q.1 q.2) ∘
        (fun q : ℝ × ℝ => (q.1, -3 / 4 + (1 / 8) * q.2)) := rfl
    rw [heq]
    exact hA1_sm0.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd)))
  have hα₁_per : ∀ θ w₁, α₁ (θ + 2 * Real.pi, w₁) = α₁ (θ, w₁) + 2 * Real.pi :=
    fun θ w₁ => hA1_per0 θ (-3 / 4 + (1 / 8) * w₁)
  have hα₁_pos : ∀ w₁ θ, 0 < deriv (fun u => α₁ (u, w₁)) θ :=
    fun w₁ θ => hA1_pos0 (-3 / 4 + (1 / 8) * w₁) θ
  have hα₁_0 : ∀ θ, α₁ (θ, 0) = θ := by
    intro θ
    change f6sAngleShear frame6Delta1 θ (-3 / 4 + (1 / 8) * 0) = θ
    rw [show (-3 / 4 : ℝ) + (1 / 8) * (0 : ℝ) = -3 / 4 by ring]
    exact hA1_zero0 (-3 / 4) θ hPhi_m34
  obtain ⟨hC4, hImg1⟩ :=
    hTransfer hGauss B_init 0 τ₁ (frame6Tau1Sheared τ₁) α₁
      hTau1 hT1_sm hT1_per hα₁_sm hα₁_per hα₁_pos hα₁_0 hT1_ang
  obtain ⟨hA2_sm0, hA2_per0, hA2_pos0, hA2_zero0, hA2_out0⟩ :=
    hAng frame6Delta2 hDel2_pos hDel2_lt4
  have hTau2_eq : ∀ p : ℝ × (ℝ × ℝ),
      frame6Tau2Sheared p = frame6Tau2 (f6sAngleShear frame6Delta2 p.1 (1 - p.2.1), p.2) := by
    rintro ⟨φ, w⟩
    have hPer2 : Function.Periodic (fun θ => frame6Tau2 (θ, w)) (2 * Real.pi) :=
      fun θ => hTau2_0.2.1 θ w
    dsimp only [frame6Tau2Sheared, f6sAngleShear]
    set k : ℤ := Int.floor (φ / (2 * Real.pi) + 1 / 2)
    split_ifs with h_if
    · have h_shift :
          2 * Real.pi * (k : ℝ) +
            frame6Delta2 * frame6BoxShear1 ((φ - 2 * Real.pi * (k : ℝ)) / frame6Delta2) (1 - w.1) =
          frame6Delta2 * frame6BoxShear1 ((φ - 2 * Real.pi * (k : ℝ)) / frame6Delta2) (1 - w.1) +
            (k : ℝ) * (2 * Real.pi) := by ring
      rw [h_shift]
      exact (hPer2.int_mul k _).symm
    · have h_cancel : 2 * Real.pi * (k : ℝ) + (φ - 2 * Real.pi * (k : ℝ)) = φ := by ring
      rw [h_cancel]
  let α₂ : ℝ × ℝ → ℝ := fun q => f6sAngleShear frame6Delta2 q.1 (1 - q.2)
  have hα₂_sm : ContDiff ℝ (⊤ : ℕ∞) α₂ := by
    have heq : α₂ = (fun q : ℝ × ℝ => f6sAngleShear frame6Delta2 q.1 q.2) ∘
        (fun q : ℝ × ℝ => (q.1, 1 - q.2)) := rfl
    rw [heq]
    exact hA2_sm0.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd))
  have hα₂_per : ∀ θ w₁, α₂ (θ + 2 * Real.pi, w₁) = α₂ (θ, w₁) + 2 * Real.pi :=
    fun θ w₁ => hA2_per0 θ (1 - w₁)
  have hα₂_pos : ∀ w₁ θ, 0 < deriv (fun u => α₂ (u, w₁)) θ :=
    fun w₁ θ => hA2_pos0 (1 - w₁) θ
  have hα₂_0 : ∀ θ, α₂ (θ, 0) = θ := by
    intro θ
    change f6sAngleShear frame6Delta2 θ (1 - 0) = θ
    rw [sub_zero]
    exact hA2_zero0 1 θ (hPhi_out 1 (by norm_num))
  have hT2_sm : ContDiff ℝ (⊤ : ℕ∞) frame6Tau2Sheared := by
    have heq : frame6Tau2Sheared =
        frame6Tau2 ∘ (fun p : ℝ × (ℝ × ℝ) => (α₂ (p.1, p.2.1), p.2)) :=
      funext hTau2_eq
    rw [heq]
    exact hTau2_0.1.comp
      ((hα₂_sm.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk contDiff_snd)
  have hT2_per : ∀ θ w, frame6Tau2Sheared (θ + 2 * Real.pi, w) = frame6Tau2Sheared (θ, w) := by
    intro θ w
    rw [hTau2_eq, hTau2_eq]
    change frame6Tau2 (α₂ (θ + 2 * Real.pi, w.1), w) = frame6Tau2 (α₂ (θ, w.1), w)
    rw [hα₂_per, hTau2_0.2.1]
  obtain ⟨hC5, hImg2⟩ :=
    hTransfer hGauss R_in 0 frame6Tau2 frame6Tau2Sheared α₂
      hTau2_0 hT2_sm hT2_per hα₂_sm hα₂_per hα₂_pos hα₂_0 (fun θ w _ => hTau2_eq (θ, w))
  have hImg1_1 : frame6Tau1Sheared τ₁ '' Set.prod Set.univ (openDisk2 1) =
      τ₁ '' Set.prod Set.univ (openDisk2 1) :=
    hImg1 1 one_pos le_rfl
  have hImg2_1 : frame6Tau2Sheared '' Set.prod Set.univ (openDisk2 1) =
      frame6Tau2 '' Set.prod Set.univ (openDisk2 1) :=
    hImg2 1 one_pos le_rfl
  have hImg2_16 : frame6Tau2Sheared '' Set.prod Set.univ (openDisk2 (1 / 16)) =
      frame6Tau2 '' Set.prod Set.univ (openDisk2 (1 / 16)) :=
    hImg2 (1 / 16) (by norm_num) (by norm_num)
  have hImgBox_open : frame6BetaBoxSheared '' openBandBox3 = frame6BetaBox '' openBandBox3 := by
    rw [hBox_eq, Set.image_comp, hΨ_open]
  have hImgBox_comp :
      frame6BetaBoxSheared '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
        (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) =
      frame6BetaBox '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
        (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
    rw [hBox_eq, Set.image_comp, hΨ_comp]
  have hC6 : Disjoint (frame6Tau1Sheared τ₁ '' Set.prod Set.univ (openDisk2 1))
      (frame6Tau2Sheared '' Set.prod Set.univ (openDisk2 1)) := by
    rw [hImg1_1, hImg2_1]; exact hDisj12
  have hC7 : Disjoint (frame6Tau1Sheared τ₁ '' Set.prod Set.univ (openDisk2 1))
      (rbgTorus3 ∪ Set.range G₆.curve) := by
    rw [hImg1_1]; exact hDisj1Av
  have hC8 : Disjoint (frame6Tau2Sheared '' Set.prod Set.univ (openDisk2 1))
      (rbgTorus3 ∪ Set.range G₆.curve) := by
    rw [hImg2_1]; exact hTau2_av
  have hC9 : Disjoint (frame6BetaBoxSheared '' openBandBox3)
      (rbgTorus3 ∪ Set.range G₆.curve) := by
    rw [hImgBox_open]; exact hBox0_av
  have hC10 : Disjoint (frame6BetaBoxSheared '' openBandBox3)
      (frame6Tau2Sheared '' Set.prod Set.univ (openDisk2 (1 / 16))) := by
    rw [hImgBox_open, hImg2_16]; exact hBox0_t2
  have hC12 : ∀ θ ∈ Set.Icc ((3 / 2) * frame6Delta1) (2 * Real.pi - (3 / 2) * frame6Delta1),
      ∀ w ∈ openDisk2 1,
        frame6Tau1Sheared τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) ∉
          frame6BetaBoxSheared '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
    intro θ hθ w hw
    rw [hT1_ext θ hθ, hImgBox_comp]
    exact hNonRe1 θ hθ w hw
  have hC13 : ∀ θ ∈ Set.Icc (-(3 / 2) * frame6Delta2) ((3 / 2) * frame6Delta2),
      ∀ w ∈ openDisk2 1,
        frame6Tau2Sheared ((-1 : ℝ) * θ, (1 / 4 + (1 / 8) * w.1, (1 / 8) * (-1 : ℝ) * w.2)) =
          frame6BetaBoxSheared (-θ / frame6Delta2, (3 / 4 - (1 / 8) * w.1, (1 / 8) * w.2)) := by
    intro θ hθ w hw
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hφ_lo : -Real.pi ≤ (-1 : ℝ) * θ := by
      unfold frame6Delta2 at hθ
      linarith [hθ.2, Real.pi_gt_three]
    have hφ_hi : (-1 : ℝ) * θ < Real.pi := by
      unfold frame6Delta2 at hθ
      linarith [hθ.1, Real.pi_gt_three]
    have hk0 : Int.floor (((-1 : ℝ) * θ) / (2 * Real.pi) + 1 / 2) = 0 := by
      rw [Int.floor_eq_iff]
      constructor
      · have hdiv : -Real.pi / (2 * Real.pi) ≤ ((-1 : ℝ) * θ) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hφ_lo h2pi.le
        have hhalf : -Real.pi / (2 * Real.pi) = -1 / 2 := by field_simp
        push_cast
        linarith
      · have hdiv : ((-1 : ℝ) * θ) / (2 * Real.pi) < Real.pi / (2 * Real.pi) :=
          div_lt_div_of_pos_right hφ_hi h2pi
        have hhalf : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp
        push_cast
        linarith
    dsimp only [frame6Tau2Sheared]
    rw [hk0]
    simp only [Int.cast_zero, mul_zero, sub_zero]
    have habs : |(-1 : ℝ) * θ| ≤ (3 / 2) * frame6Delta2 := by
      rw [abs_le]
      exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    simp only [habs, ↓reduceIte]
    have h_u : ((-1 : ℝ) * θ) / frame6Delta2 = -θ / frame6Delta2 := by ring
    have h_v : (1 : ℝ) - (1 / 4 + (1 / 8) * w.1) = 3 / 4 - (1 / 8) * w.1 := by ring
    rw [h_u, h_v]
    exact hTau2_col (frame6BoxShear1 (-θ / frame6Delta2) (3 / 4 - (1 / 8) * w.1)) w hw
  have hC14 : ∀ θ ∈ Set.Icc ((3 / 2) * frame6Delta2) (2 * Real.pi - (3 / 2) * frame6Delta2),
      ∀ w ∈ openDisk2 1,
        frame6Tau2Sheared ((-1 : ℝ) * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * (-1 : ℝ) * w.2)) ∉
          frame6BetaBoxSheared '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
    intro θ hθ w hw
    rw [hTau2_eq, hImgBox_comp]
    have hAng_id : f6sAngleShear frame6Delta2 ((-1 : ℝ) * θ)
        (1 - (1 / 4 + (1 / 16) * w.1)) = (-1 : ℝ) * θ := by
      apply hA2_out0
      intro k
      rcases lt_trichotomy k (-1) with hk | rfl | hk
      · have hkle : k ≤ -2 := by omega
        have hkr : (k : ℝ) ≤ -2 := by exact_mod_cast hkle
        have hpos : (5 / 4) * frame6Delta2 ≤ (-1 : ℝ) * θ - 2 * Real.pi * (k : ℝ) := by
          nlinarith [hθ.2, hDel2_pos, Real.pi_gt_three]
        exact le_trans hpos (le_abs_self _)
      · push_cast
        have hpos : (5 / 4) * frame6Delta2 ≤ (-1 : ℝ) * θ - 2 * Real.pi * (-1 : ℝ) := by
          linarith [hθ.2, hDel2_pos]
        exact le_trans hpos (le_abs_self _)
      · have hkge : 0 ≤ k := by omega
        have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkge
        have hneg : (5 / 4) * frame6Delta2 ≤ -((-1 : ℝ) * θ - 2 * Real.pi * (k : ℝ)) := by
          nlinarith [hθ.1, hDel2_pos, Real.pi_gt_three]
        exact le_trans hneg (neg_le_abs _)
    rw [hAng_id]
    exact hTau2_nonre θ hθ w hw
  have hC15 : ∀ θ z₂ : ℝ, z₂ ∈ Set.Ioo (-1 : ℝ) 1 →
      frame6Tau1Sheared τ₁ (θ, (0, z₂)) = τ₁ (θ, (0, z₂)) := by
    intro θ z₂ hz₂
    have hw0 : ((0 : ℝ), z₂) ∈ openDisk2 1 := by
      change (0 : ℝ) ^ 2 + z₂ ^ 2 < 1 ^ 2
      nlinarith [hz₂.1, hz₂.2]
    rw [hT1_ang θ (0, z₂) hw0]
    change τ₁ (f6sAngleShear frame6Delta1 θ (-3 / 4 + (1 / 8) * 0), (0, z₂)) = τ₁ (θ, (0, z₂))
    rw [show (-3 / 4 : ℝ) + (1 / 8) * (0 : ℝ) = -3 / 4 by ring,
        hA1_zero0 (-3 / 4) θ hPhi_m34]
  have hC16 : ∀ φ z₂ : ℝ,
      frame6Tau2Sheared (φ, (1 / 4, z₂)) = frame6Tau2 (φ, (1 / 4, z₂)) := by
    intro φ z₂
    rw [hTau2_eq]
    change frame6Tau2 (f6sAngleShear frame6Delta2 φ (1 - 1 / 4), (1 / 4, z₂)) =
      frame6Tau2 (φ, (1 / 4, z₂))
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by ring, hA2_zero0 (3 / 4) φ hPhi_p34]
  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12, hC13, hC14, hC15, hC16⟩

