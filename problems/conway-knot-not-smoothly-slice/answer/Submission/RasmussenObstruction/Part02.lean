import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem hex_polar_realization_convex_and_disk (R : ℕ) (hR : 2 ≤ R)
    (hRing : ∀ j : ℕ, 1 ≤ j → j ≤ R → ∀ m < 6 * j,
      hexPolarPoint R 0 (hexPolarRingStart j + m) =
        (((j : ℝ) / (R : ℝ)) * Real.cos (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ))),
         ((j : ℝ) / (R : ℝ)) * Real.sin (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ))))) :
    Convex ℝ (hexPolarRealization R 0) ∧ hexPolarRealization R 0 ⊆ disk2 :=
by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  let dot₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a b => a.1 * b.1 + a.2 * b.2
  let det₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a b => a.1 * b.2 - a.2 * b.1
  let uvec : ℝ → (ℝ × ℝ) := fun α => (Real.cos α, Real.sin α)
  let ν : ℕ → ℕ → (ℝ × ℝ) := fun m k => uvec (Real.pi * (2 * (k : ℝ) + 1) / (6 * (m : ℝ)))
  let L : ℕ → ℝ := fun m => ((m : ℝ) / (R : ℝ)) * Real.cos (Real.pi / (6 * (m : ℝ)))
  let Q : ℕ → ℕ → (ℝ × ℝ) := fun m n =>
    ((m : ℝ) / (R : ℝ)) • uvec (Real.pi * (n : ℝ) / (3 * (m : ℝ)))
  have hLR_eq : L R = Real.cos (Real.pi / (6 * (R : ℝ))) := by
    dsimp [L]
    rw [div_self hR_ne, one_mul]
  have h_dot_add : ∀ a b c : ℝ × ℝ, dot₂ (a + b) c = dot₂ a c + dot₂ b c := by
    intro a b c; dsimp [dot₂]; ring
  have h_dot_smul : ∀ (r : ℝ) (a b : ℝ × ℝ), dot₂ (r • a) b = r * dot₂ a b := by
    intro r a b; dsimp [dot₂]; ring
  have h_dot_uvec : ∀ α β : ℝ, dot₂ (uvec α) (uvec β) = Real.cos (α - β) := by
    intro α β; dsimp [dot₂, uvec]; rw [Real.cos_sub]
  have h_det_uvec : ∀ α β : ℝ, det₂ (uvec α) (uvec β) = Real.sin (β - α) := by
    intro α β; dsimp [det₂, uvec]; rw [Real.sin_sub]; ring
  have h_det_neg : ∀ a b : ℝ × ℝ, det₂ a b = -det₂ b a := by
    intro a b; dsimp [det₂]; ring
  have h_det_smul_l : ∀ (r : ℝ) (a b : ℝ × ℝ), det₂ (r • a) b = r * det₂ a b := by
    intro r a b; dsimp [det₂]; ring
  have h_det_smul_r : ∀ (r : ℝ) (a b : ℝ × ℝ), det₂ a (r • b) = r * det₂ a b := by
    intro r a b; dsimp [det₂]; ring
  have h_cramer : ∀ A B p : ℝ × ℝ, det₂ A B • p = det₂ p B • A + det₂ A p • B := by
    intro A B p; ext <;> dsimp [det₂] <;> ring

  
  let φ : ℕ → ((ℝ × ℝ) →ₗ[ℝ] ℝ) := fun q =>
    { toFun := fun z => dot₂ z (ν R q)
      map_add' := fun x y => h_dot_add x y (ν R q)
      map_smul' := fun c x => by simp [h_dot_smul] }
  let polyR : Set (ℝ × ℝ) := ⋂ q : Fin (6 * R), (φ q.val) ⁻¹' Set.Iic (L R)
  have hConvPoly : Convex ℝ polyR :=
    convex_iInter (fun q => (convex_Iic (L R)).linear_preimage (φ q.val))

  
  have h_cos_pos : ∀ m : ℕ, 1 ≤ m → 0 < Real.cos (Real.pi / (6 * (m : ℝ))) := by
    intro m hm
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h_pos : 0 < Real.pi / (6 * (m : ℝ)) := by positivity
    have h_lt : Real.pi / (6 * (m : ℝ)) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, h_lt⟩
  have hL_pos : ∀ m : ℕ, 1 ≤ m → 0 < L m := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hc := h_cos_pos m hm
    dsimp [L]
    positivity
  have h_apothem_R : ((R : ℝ) - 1) / (R : ℝ) < L R := by
    rw [hLR_eq]
    let x : ℝ := Real.pi / (12 * (R : ℝ))
    have hx_pos : 0 < x := by positivity
    have h2x : Real.pi / (6 * (R : ℝ)) = 2 * x := by dsimp [x]; ring
    rw [h2x]
    have h_cos2 : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
      have h1 := Real.cos_two_mul' x
      have h2 := Real.cos_sq_add_sin_sq x
      linarith
    have h_abs : |Real.sin x| ≤ x := by
      have h := Real.abs_sin_le_abs (x := x)
      rwa [abs_of_pos hx_pos] at h
    have h_sin_bounds := abs_le.mp h_abs
    have h_sin_sq : Real.sin x ^ 2 ≤ x ^ 2 := by nlinarith
    have hx_lt : x < 1 / (3 * (R : ℝ)) := by
      dsimp [x]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_lt_four]
    have hy_pos : 0 < 1 / (3 * (R : ℝ)) := by positivity
    have hx2_lt : x ^ 2 < (1 / (3 * (R : ℝ))) ^ 2 := by nlinarith
    have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have h_gap : ((R : ℝ) - 1) / (R : ℝ) + 2 * (1 / (3 * (R : ℝ))) ^ 2 < 1 := by
      have h_eq : 1 - (((R : ℝ) - 1) / (R : ℝ) + 2 * (1 / (3 * (R : ℝ))) ^ 2) =
          (9 * (R : ℝ) - 2) / (9 * (R : ℝ) ^ 2) := by
        field_simp
        ring
      have h_rhs_pos : 0 < (9 * (R : ℝ) - 2) / (9 * (R : ℝ) ^ 2) :=
        div_pos (by linarith) (by positivity)
      linarith
    linarith
  have h_cos_bound_R : ∀ t : ℝ, 1 ≤ t → t ≤ 12 * (R : ℝ) - 1 →
      Real.cos (Real.pi * t / (6 * (R : ℝ))) ≤ L R := by
    intro t ht1 ht2
    rw [hLR_eq]
    have ha_mem : Real.pi / (6 * (R : ℝ)) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    by_cases ht_mid : t ≤ 6 * (R : ℝ)
    · have hb_mem : Real.pi * t / (6 * (R : ℝ)) ∈ Set.Icc 0 Real.pi := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hab : Real.pi / (6 * (R : ℝ)) ≤ Real.pi * t / (6 * (R : ℝ)) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      exact Real.antitoneOn_cos ha_mem hb_mem hab
    · let t' : ℝ := 12 * (R : ℝ) - t
      have ht'1 : 1 ≤ t' := by dsimp [t']; linarith
      have ht'2 : t' ≤ 6 * (R : ℝ) := by dsimp [t']; linarith
      have h_ang : Real.pi * t / (6 * (R : ℝ)) =
          -(Real.pi * t' / (6 * (R : ℝ))) + 2 * Real.pi := by
        dsimp [t']
        field_simp
        ring
      rw [h_ang, Real.cos_add_two_pi, Real.cos_neg]
      have hb_mem : Real.pi * t' / (6 * (R : ℝ)) ∈ Set.Icc 0 Real.pi := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hab : Real.pi / (6 * (R : ℝ)) ≤ Real.pi * t' / (6 * (R : ℝ)) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      exact Real.antitoneOn_cos ha_mem hb_mem hab
  have h_outer_cos : ∀ m < 6 * R, ∀ q < 6 * R,
      dot₂ (uvec (2 * Real.pi * (m : ℝ) / (6 * (R : ℝ)))) (ν R q) ≤ L R := by
    intro m hm q hq
    dsimp [ν]
    rw [h_dot_uvec]
    have hm_ub : (m : ℝ) ≤ 6 * (R : ℝ) - 1 := by
      have : m + 1 ≤ 6 * R := by omega
      have h_cast : (m : ℝ) + 1 ≤ 6 * (R : ℝ) := by exact_mod_cast this
      linarith
    have hq_ub : (q : ℝ) ≤ 6 * (R : ℝ) - 1 := by
      have : q + 1 ≤ 6 * R := by omega
      have h_cast : (q : ℝ) + 1 ≤ 6 * (R : ℝ) := by exact_mod_cast this
      linarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    by_cases hmq : q + 1 ≤ m
    · have hmq_r : (q : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hmq
      have h_eq : 2 * Real.pi * (m : ℝ) / (6 * (R : ℝ)) -
          Real.pi * (2 * (q : ℝ) + 1) / (6 * (R : ℝ)) =
          Real.pi * (2 * (m : ℝ) - 2 * (q : ℝ) - 1) / (6 * (R : ℝ)) := by ring
      rw [h_eq]
      exact h_cos_bound_R (2 * (m : ℝ) - 2 * (q : ℝ) - 1) (by linarith) (by linarith)
    · have hmq_r : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show m ≤ q by omega)
      have h_eq : 2 * Real.pi * (m : ℝ) / (6 * (R : ℝ)) -
          Real.pi * (2 * (q : ℝ) + 1) / (6 * (R : ℝ)) =
          -(Real.pi * (2 * (q : ℝ) + 1 - 2 * (m : ℝ)) / (6 * (R : ℝ))) := by ring
      rw [h_eq, Real.cos_neg]
      exact h_cos_bound_R (2 * (q : ℝ) + 1 - 2 * (m : ℝ)) (by linarith) (by linarith)

  
  have hF1_eq0 : ∀ m : ℕ, 1 ≤ m → ∀ k' : ℕ, dot₂ (Q m k') (ν m k') = L m := by
    intro m _ k'
    dsimp [Q, ν, L]
    rw [h_dot_smul, h_dot_uvec]
    have h_eq : Real.pi * (k' : ℝ) / (3 * (m : ℝ)) -
        Real.pi * (2 * (k' : ℝ) + 1) / (6 * (m : ℝ)) =
        -(Real.pi / (6 * (m : ℝ))) := by ring
    rw [h_eq, Real.cos_neg]
  have hF1_eq1 : ∀ m : ℕ, 1 ≤ m → ∀ k' : ℕ, dot₂ (Q m (k' + 1)) (ν m k') = L m := by
    intro m _ k'
    dsimp [Q, ν, L]
    rw [h_dot_smul, h_dot_uvec]
    congr 1
    congr 1
    push_cast
    ring
  have hF1_le : ∀ m : ℕ, 1 ≤ m → ∀ n ≤ m, ∀ k' < m, dot₂ (Q m n) (ν m k') ≤ L m := by
    intro m hm n hnm k' hk'm
    dsimp [Q, ν, L]
    rw [h_dot_smul, h_dot_uvec]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hnm_r : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    have hk'_r : (k' : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k' + 1 ≤ m by omega)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hk'_nn : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ha_mem : Real.pi / (6 * (m : ℝ)) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    by_cases hnk : k' + 1 ≤ n
    · have hnk_r : (k' : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnk
      let t : ℝ := 2 * (n : ℝ) - 2 * (k' : ℝ) - 1
      have ht1 : 1 ≤ t := by dsimp [t]; linarith
      have ht2 : t ≤ 6 * (m : ℝ) := by dsimp [t]; linarith
      have h_eq : Real.pi * (n : ℝ) / (3 * (m : ℝ)) -
          Real.pi * (2 * (k' : ℝ) + 1) / (6 * (m : ℝ)) =
          Real.pi * t / (6 * (m : ℝ)) := by dsimp [t]; ring
      rw [h_eq]
      have hb_mem : Real.pi * t / (6 * (m : ℝ)) ∈ Set.Icc 0 Real.pi := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact Real.antitoneOn_cos ha_mem hb_mem
        (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
    · have hnk_r : (n : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (show n ≤ k' by omega)
      let t : ℝ := 2 * (k' : ℝ) + 1 - 2 * (n : ℝ)
      have ht1 : 1 ≤ t := by dsimp [t]; linarith
      have ht2 : t ≤ 6 * (m : ℝ) := by dsimp [t]; linarith
      have h_eq : Real.pi * (n : ℝ) / (3 * (m : ℝ)) -
          Real.pi * (2 * (k' : ℝ) + 1) / (6 * (m : ℝ)) =
          -(Real.pi * t / (6 * (m : ℝ))) := by dsimp [t]; ring
      rw [h_eq, Real.cos_neg]
      have hb_mem : Real.pi * t / (6 * (m : ℝ)) ∈ Set.Icc 0 Real.pi := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact Real.antitoneOn_cos ha_mem hb_mem
        (div_le_div_of_nonneg_right (by nlinarith) (by positivity))

  
  let P₀ : ℕ → (ℝ × ℝ) := hexPolarPoint R 0
  have hP0_zero : P₀ 0 = (0, 0) := by
    dsimp [P₀]
    unfold hexPolarPoint
    exact if_pos (Or.inl rfl)
  let IsMeshPt : (ℝ × ℝ) → Prop := fun p =>
    p = (0, 0) ∨ ∃ j : ℕ, 1 ≤ j ∧ j ≤ R ∧ ∃ m < 6 * j,
      p = ((j : ℝ) / (R : ℝ)) • uvec (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ)))
  have h_ring_mesh : ∀ j : ℕ, 1 ≤ j → j ≤ R → ∀ m < 6 * j,
      IsMeshPt (P₀ (hexPolarRingStart j + m)) := by
    intro j hj1 hjR m hm
    right
    refine ⟨j, hj1, hjR, m, hm, ?_⟩
    exact hRing j hj1 hjR m hm
  have h_tri_mesh : ∀ t ∈ hexPolarTriangles R,
      IsMeshPt (P₀ t.1) ∧ IsMeshPt (P₀ t.2.1) ∧ IsMeshPt (P₀ t.2.2) := by
    intro t ht
    unfold hexPolarTriangles at ht
    rw [if_neg (by omega : R ≠ 0)] at ht
    rcases List.mem_append.mp ht with hfan | hstrips
    · rcases List.mem_map.mp hfan with ⟨s, hs_mem, rfl⟩
      have hs : s < 6 := List.mem_range.mp hs_mem
      refine ⟨Or.inl hP0_zero, ?_, ?_⟩
      · have h1 : (1 + s : ℕ) = hexPolarRingStart 1 + s := rfl
        rw [h1]
        exact h_ring_mesh 1 (le_refl 1) (by omega) s (by omega)
      · have h2 : (1 + (s + 1) % 6 : ℕ) = hexPolarRingStart 1 + (s + 1) % 6 := rfl
        rw [h2]
        exact h_ring_mesh 1 (le_refl 1) (by omega) ((s + 1) % 6) (Nat.mod_lt _ (by omega))
    · rcases List.mem_flatMap.mp hstrips with ⟨j, hj_mem, hj_body⟩
      rcases List.mem_map.mp hj_mem with ⟨d, hd_mem, rfl⟩
      have hd : d < R - 1 := List.mem_range.mp hd_mem
      set j := d + 2
      have hj2 : 2 ≤ j := by omega
      have hjR : j ≤ R := by omega
      rcases List.mem_flatMap.mp hj_body with ⟨s, _, ht_ud⟩
      have h_inV : ∀ k : ℕ,
          IsMeshPt (P₀ (hexPolarRingStart (j - 1) + ((j - 1) * s + k) % (6 * (j - 1)))) :=
        fun k => h_ring_mesh (j - 1) (by omega) (by omega) _ (Nat.mod_lt _ (by omega))
      have h_outV : ∀ k : ℕ,
          IsMeshPt (P₀ (hexPolarRingStart j + (j * s + k) % (6 * j))) :=
        fun k => h_ring_mesh j (by omega) hjR _ (Nat.mod_lt _ (by omega))
      rcases List.mem_append.mp ht_ud with h_up | h_dn
      · rcases List.mem_map.mp h_up with ⟨k, _, rfl⟩
        exact ⟨h_inV k, h_outV k, h_outV (k + 1)⟩
      · rcases List.mem_map.mp h_dn with ⟨k, _, rfl⟩
        exact ⟨h_inV k, h_outV (k + 1), h_inV (k + 1)⟩
  have h_mesh_bounds : ∀ p : ℝ × ℝ, IsMeshPt p →
      p ∈ disk2 ∧ ∀ q < 6 * R, dot₂ p (ν R q) ≤ L R := by
    intro p hp
    rcases hp with rfl | ⟨j, hj1, hjR, m, hm, rfl⟩
    · refine ⟨by change (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 1; norm_num, ?_⟩
      intro q _
      have h0 : dot₂ (0, 0) (ν R q) = 0 := by dsimp [dot₂]; ring
      rw [h0]
      exact le_of_lt (hL_pos R (by omega))
    · constructor
      · change (((j : ℝ) / (R : ℝ)) * Real.cos (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ)))) ^ 2 +
          (((j : ℝ) / (R : ℝ)) * Real.sin (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ)))) ^ 2 ≤ 1
        have h_sq : (((j : ℝ) / (R : ℝ)) * Real.cos (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ)))) ^ 2 +
            (((j : ℝ) / (R : ℝ)) * Real.sin (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ)))) ^ 2 =
            ((j : ℝ) / (R : ℝ)) ^ 2 *
              (Real.cos (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ))) ^ 2 +
               Real.sin (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ))) ^ 2) := by ring
        rw [h_sq, Real.cos_sq_add_sin_sq, mul_one]
        have hj_le : (j : ℝ) ≤ (R : ℝ) := by exact_mod_cast hjR
        have h_div_nn : 0 ≤ (j : ℝ) / (R : ℝ) := by positivity
        have h_div_le : (j : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hR_pos).mpr hj_le
        nlinarith
      · intro q hq
        rw [h_dot_smul]
        by_cases hj_eq : j = R
        · subst hj_eq
          rw [div_self hR_ne, one_mul]
          exact h_outer_cos m hm q hq
        · have hj_lt : j ≤ R - 1 := by omega
          have hj_le_r : (j : ℝ) ≤ (R : ℝ) - 1 := by
            have : j + 1 ≤ R := by omega
            have h_c : (j : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast this
            linarith
          have h_cos_le : dot₂ (uvec (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ)))) (ν R q) ≤ 1 := by
            dsimp [ν]
            rw [h_dot_uvec]
            exact Real.cos_le_one _
          have h_prod_le : ((j : ℝ) / (R : ℝ)) *
              dot₂ (uvec (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ)))) (ν R q) ≤
              (j : ℝ) / (R : ℝ) := by
            have : 0 ≤ (j : ℝ) / (R : ℝ) := by positivity
            nlinarith
          have h_rad_le : (j : ℝ) / (R : ℝ) ≤ ((R : ℝ) - 1) / (R : ℝ) :=
            div_le_div_of_nonneg_right hj_le_r (le_of_lt hR_pos)
          linarith
  have h_sub_both : hexPolarRealization R 0 ⊆ polyR ∧ hexPolarRealization R 0 ⊆ disk2 := by
    constructor
    · rintro z ⟨t, ht, w, ⟨hw1, hw2, hw3, hw_sum⟩, rfl⟩
      obtain ⟨hm1, hm2, hm3⟩ := h_tri_mesh t ht
      have hp1 := (h_mesh_bounds _ hm1).2
      have hp2 := (h_mesh_bounds _ hm2).2
      have hp3 := (h_mesh_bounds _ hm3).2
      rw [Set.mem_iInter]
      intro q
      change dot₂ (plEvalDom P₀ t w) (ν R q.val) ≤ L R
      unfold plEvalDom
      rw [h_dot_add, h_dot_add, h_dot_smul, h_dot_smul, h_dot_smul]
      have h1 := mul_le_mul_of_nonneg_left (hp1 q.val q.isLt) hw1
      have h2 := mul_le_mul_of_nonneg_left (hp2 q.val q.isLt) hw2
      have h3 := mul_le_mul_of_nonneg_left (hp3 q.val q.isLt) hw3
      have h_sum_L : w.1 * L R + w.2.1 * L R + w.2.2 * L R = L R := by
        rw [← add_mul, ← add_mul, hw_sum, one_mul]
      linarith
    · rintro z ⟨t, ht, w, ⟨hw1, hw2, hw3, hw_sum⟩, rfl⟩
      obtain ⟨hm1, hm2, hm3⟩ := h_tri_mesh t ht
      have hd1 : (P₀ t.1).1 ^ 2 + (P₀ t.1).2 ^ 2 ≤ 1 := (h_mesh_bounds _ hm1).1
      have hd2 : (P₀ t.2.1).1 ^ 2 + (P₀ t.2.1).2 ^ 2 ≤ 1 := (h_mesh_bounds _ hm2).1
      have hd3 : (P₀ t.2.2).1 ^ 2 + (P₀ t.2.2).2 ^ 2 ≤ 1 := (h_mesh_bounds _ hm3).1
      change (plEvalDom P₀ t w).1 ^ 2 + (plEvalDom P₀ t w).2 ^ 2 ≤ 1
      have h_id : (plEvalDom P₀ t w).1 ^ 2 + (plEvalDom P₀ t w).2 ^ 2 =
          (w.1 + w.2.1 + w.2.2) *
            (w.1 * ((P₀ t.1).1 ^ 2 + (P₀ t.1).2 ^ 2) +
             w.2.1 * ((P₀ t.2.1).1 ^ 2 + (P₀ t.2.1).2 ^ 2) +
             w.2.2 * ((P₀ t.2.2).1 ^ 2 + (P₀ t.2.2).2 ^ 2)) -
          w.1 * w.2.1 * (((P₀ t.1).1 - (P₀ t.2.1).1) ^ 2 + ((P₀ t.1).2 - (P₀ t.2.1).2) ^ 2) -
          w.2.1 * w.2.2 * (((P₀ t.2.1).1 - (P₀ t.2.2).1) ^ 2 + ((P₀ t.2.1).2 - (P₀ t.2.2).2) ^ 2) -
          w.1 * w.2.2 * (((P₀ t.1).1 - (P₀ t.2.2).1) ^ 2 + ((P₀ t.1).2 - (P₀ t.2.2).2) ^ 2) := by
        unfold plEvalDom
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have h_nn12 : 0 ≤ w.1 * w.2.1 *
          (((P₀ t.1).1 - (P₀ t.2.1).1) ^ 2 + ((P₀ t.1).2 - (P₀ t.2.1).2) ^ 2) := by positivity
      have h_nn23 : 0 ≤ w.2.1 * w.2.2 *
          (((P₀ t.2.1).1 - (P₀ t.2.2).1) ^ 2 + ((P₀ t.2.1).2 - (P₀ t.2.2).2) ^ 2) := by positivity
      have h_nn13 : 0 ≤ w.1 * w.2.2 *
          (((P₀ t.1).1 - (P₀ t.2.2).1) ^ 2 + ((P₀ t.1).2 - (P₀ t.2.2).2) ^ 2) := by positivity
      rw [h_id, hw_sum, one_mul]
      nlinarith

  
  have h_ray_seg : ∀ (β₁ α₂ α₃ β₂ r₁ r₂ : ℝ) (z' : ℝ × ℝ),
      0 ≤ β₁ → β₁ ≤ α₂ → α₂ < α₃ → α₃ ≤ β₂ → β₂ ≤ Real.pi / 3 →
      0 < r₁ → 0 < r₂ → z' ≠ (0, 0) →
      0 ≤ det₂ (uvec α₂) z' → 0 ≤ det₂ z' (uvec α₃) →
      ∃ α lam : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ 0 < lam ∧
        (1 - α) • (r₁ • uvec β₁) + α • (r₂ • uvec β₂) = lam • z' := by
    intro β₁ α₂ α₃ β₂ r₁ r₂ z' hβ₁_nn h12 h23 h34 hβ₂_ub hr₁ hr₂ hz'_ne h_cone_l h_cone_r
    have h_uv_pos : 0 < det₂ (uvec α₂) (uvec α₃) := by
      rw [h_det_uvec]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h_ab_pos : 0 < det₂ (r₁ • uvec β₁) (r₂ • uvec β₂) := by
      rw [h_det_smul_l, h_det_smul_r, h_det_uvec]
      have hs : 0 < Real.sin (β₂ - β₁) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      positivity
    have h_b1_a2 : 0 ≤ det₂ (uvec β₁) (uvec α₂) := by
      rw [h_det_uvec]
      exact Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have h_b1_a3 : 0 ≤ det₂ (uvec β₁) (uvec α₃) := by
      rw [h_det_uvec]
      exact Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have h_a2_b2 : 0 ≤ det₂ (uvec α₂) (uvec β₂) := by
      rw [h_det_uvec]
      exact Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have h_a3_b2 : 0 ≤ det₂ (uvec α₃) (uvec β₂) := by
      rw [h_det_uvec]
      exact Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have h_cone_id_l : det₂ (uvec α₂) (uvec α₃) * det₂ (uvec β₁) z' =
        det₂ z' (uvec α₃) * det₂ (uvec β₁) (uvec α₂) +
        det₂ (uvec α₂) z' * det₂ (uvec β₁) (uvec α₃) := by
      dsimp [det₂]; ring
    have h_cone_id_r : det₂ (uvec α₂) (uvec α₃) * det₂ z' (uvec β₂) =
        det₂ z' (uvec α₃) * det₂ (uvec α₂) (uvec β₂) +
        det₂ (uvec α₂) z' * det₂ (uvec α₃) (uvec β₂) := by
      dsimp [det₂]; ring
    have h_b1_z : 0 ≤ det₂ (uvec β₁) z' := by nlinarith
    have h_z_b2 : 0 ≤ det₂ z' (uvec β₂) := by nlinarith
    set A := r₁ • uvec β₁
    set B := r₂ • uvec β₂
    have hsB_nn : 0 ≤ det₂ A z' := by
      dsimp [A]; rw [h_det_smul_l]; positivity
    have hsA_nn : 0 ≤ det₂ z' B := by
      dsimp [B]; rw [h_det_smul_r]; positivity
    let S : ℝ := det₂ z' B + det₂ A z'
    have hS_pos : 0 < S := by
      by_contra hS_le
      have hA0 : det₂ z' B = 0 := by dsimp [S] at hS_le; linarith
      have hB0 : det₂ A z' = 0 := by dsimp [S] at hS_le; linarith
      have hcr := h_cramer A B z'
      rw [hA0, hB0, zero_smul, zero_smul, add_zero] at hcr
      rcases smul_eq_zero.mp hcr with h_det0 | hz0
      · linarith
      · exact hz'_ne hz0
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    refine ⟨det₂ A z' / S, det₂ A B / S, div_nonneg hsB_nn (le_of_lt hS_pos),
      (div_le_one hS_pos).mpr (by dsimp [S]; linarith), div_pos h_ab_pos hS_pos, ?_⟩
    have h1m : 1 - det₂ A z' / S = det₂ z' B / S := by
      rw [sub_eq_iff_eq_add, ← add_div]
      exact (div_self hS_ne).symm
    rw [h1m]
    have hcr := h_cramer A B z'
    ext <;>
    · have hcr1 := congrArg Prod.fst hcr
      have hcr2 := congrArg Prod.snd hcr
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hcr1 hcr2 ⊢
      field_simp
      linarith
  have h_shared_interp : ∀ (V₀ V₁ V₂ z' : ℝ × ℝ) (α₁ α₂ lam₁ lam₂ : ℝ),
      0 ≤ α₁ → α₁ ≤ 1 → 0 ≤ α₂ → α₂ ≤ 1 →
      (1 - α₁) • V₀ + α₁ • V₁ = lam₁ • z' →
      (1 - α₂) • V₀ + α₂ • V₂ = lam₂ • z' →
      lam₁ ≤ 1 → 1 ≤ lam₂ →
      ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        z' = w₀ • V₀ + w₁ • V₁ + w₂ • V₂ := by
    intro V₀ V₁ V₂ z' α₁ α₂ lam₁ lam₂ hα₁_nn hα₁_le hα₂_nn hα₂_le hp₁ hp₂ hlam₁ hlam₂
    by_cases h_eq : lam₁ = lam₂
    · have hlam1_one : lam₁ = 1 := by linarith
      rw [hlam1_one, one_smul] at hp₁
      refine ⟨1 - α₁, α₁, 0, by linarith, hα₁_nn, le_refl 0, by ring, ?_⟩
      rw [zero_smul, add_zero, hp₁]
    · have h_diff_pos : 0 < lam₂ - lam₁ := by
        have : lam₁ < lam₂ := lt_of_le_of_ne (by linarith) h_eq
        linarith
      let t : ℝ := (1 - lam₁) / (lam₂ - lam₁)
      have ht_nn : 0 ≤ t := div_nonneg (by linarith) (le_of_lt h_diff_pos)
      have ht_le : t ≤ 1 := (div_le_one h_diff_pos).mpr (by linarith)
      have h1mt_nn : 0 ≤ 1 - t := by linarith
      have ht_comb : (1 - t) * lam₁ + t * lam₂ = 1 := by
        dsimp [t]
        field_simp [ne_of_gt h_diff_pos]
        ring
      refine ⟨(1 - t) * (1 - α₁) + t * (1 - α₂), (1 - t) * α₁, t * α₂,
        by positivity, by positivity, by positivity, by ring, ?_⟩
      have h_lin : ((1 - t) * (1 - α₁) + t * (1 - α₂)) • V₀ + ((1 - t) * α₁) • V₁ + (t * α₂) • V₂ =
          (1 - t) • ((1 - α₁) • V₀ + α₁ • V₁) + t • ((1 - α₂) • V₀ + α₂ • V₂) := by
        ext <;> simp <;> ring
      rw [h_lin, hp₁, hp₂]
      have h_z : (1 - t) • (lam₁ • z') + t • (lam₂ • z') = ((1 - t) * lam₁ + t * lam₂) • z' := by
        ext <;> simp <;> ring
      rw [h_z, ht_comb, one_smul]
  have h_ivt : ∀ (f : ℕ → ℝ) (N : ℕ), 1 ≤ N → 0 ≤ f 0 → f N ≤ 0 →
      ∃ m < N, 0 ≤ f m ∧ f (m + 1) ≤ 0 := by
    intro f N hN hf0 hfN
    induction N with
    | zero => omega
    | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; exact ⟨0, by omega, hf0, hfN⟩
        · by_cases hfn : f n ≤ 0
          · obtain ⟨m, hm, h1, h2⟩ := ih (by omega) hfn
            exact ⟨m, by omega, h1, h2⟩
          · exact ⟨n, by omega, by linarith, hfN⟩
  have h_unwrap : ∀ m : ℕ, 1 ≤ m → m ≤ R → ∀ n : ℕ,
      P₀ (hexPolarRingStart m + n % (6 * m)) = Q m n := by
    intro m hm1 hmR n
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (show 0 < m by omega))
    have h_mod : n % (6 * m) < 6 * m := Nat.mod_lt n (by omega)
    dsimp [P₀]
    rw [hRing m hm1 hmR (n % (6 * m)) h_mod]
    have h_div : 6 * m * (n / (6 * m)) + n % (6 * m) = n := Nat.div_add_mod n (6 * m)
    have h_div_r : (6 : ℝ) * (m : ℝ) * ((n / (6 * m) : ℕ) : ℝ) +
        ((n % (6 * m) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h_div
    have h_ang : Real.pi * (n : ℝ) / (3 * (m : ℝ)) =
        2 * Real.pi * ((n % (6 * m) : ℕ) : ℝ) / (6 * (m : ℝ)) +
        ((n / (6 * m) : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [← h_div_r]
      field_simp [hm_ne]
      ring
    dsimp [Q, uvec]
    rw [h_ang, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

  
  have h_sup_poly : polyR ⊆ hexPolarRealization R 0 := by
    intro z hz_mem
    have hz_poly : ∀ q < 6 * R, dot₂ z (ν R q) ≤ L R := by
      intro q hq
      exact Set.mem_iInter.mp hz_mem ⟨q, hq⟩
    
    let d : ℕ → ℝ := fun m =>
      Real.cos (Real.pi * (m : ℝ) / 3) * z.2 - Real.sin (Real.pi * (m : ℝ) / 3) * z.1
    have hd0 : d 0 = z.2 := by dsimp [d]; simp
    have hd3 : d 3 = -z.2 := by
      dsimp [d]
      push_cast
      have h3 : Real.pi * (3 : ℝ) / 3 = Real.pi := by ring
      rw [h3, Real.cos_pi, Real.sin_pi]
      ring
    have hd6 : d 6 = z.2 := by
      dsimp [d]
      push_cast
      have h6 : Real.pi * (6 : ℝ) / 3 = 2 * Real.pi := by ring
      rw [h6, Real.cos_two_pi, Real.sin_two_pi]
      ring
    have h_sector : ∃ s < 6, 0 ≤ d s ∧ d (s + 1) ≤ 0 := by
      by_cases hz2 : 0 ≤ z.2
      · by_cases hd1 : d 1 ≤ 0
        · exact ⟨0, by omega, by linarith, hd1⟩
        · by_cases hd2 : d 2 ≤ 0
          · exact ⟨1, by omega, by linarith, hd2⟩
          · exact ⟨2, by omega, by linarith, by linarith⟩
      · by_cases hd4 : d 4 ≤ 0
        · exact ⟨3, by omega, by linarith, hd4⟩
        · by_cases hd5 : d 5 ≤ 0
          · exact ⟨4, by omega, by linarith, hd5⟩
          · exact ⟨5, by omega, by linarith, by linarith⟩
    obtain ⟨s, hs6, hds_nn, hds1_np⟩ := h_sector
    let θ : ℝ := Real.pi * (s : ℝ) / 3
    let z' : ℝ × ℝ := (z.1 * Real.cos θ + z.2 * Real.sin θ, -z.1 * Real.sin θ + z.2 * Real.cos θ)
    have hz'_u0 : 0 ≤ det₂ (uvec 0) z' := by
      have h_eq : det₂ (uvec 0) z' = d s := by
        dsimp [det₂, uvec, z', d, θ]
        simp [Real.cos_zero, Real.sin_zero]
        ring
      linarith
    have hz'_cone : 0 ≤ det₂ z' (uvec (Real.pi / 3)) := by
      have h_eq : det₂ z' (uvec (Real.pi / 3)) = -d (s + 1) := by
        dsimp [det₂, uvec, z', d, θ]
        have h_ang : Real.pi * ((s + 1 : ℕ) : ℝ) / 3 = Real.pi * (s : ℝ) / 3 + Real.pi / 3 := by
          push_cast; ring
        rw [h_ang, Real.cos_add, Real.sin_add]
        ring
      linarith
    have hz'_poly : ∀ k < R, dot₂ z' (ν R k) ≤ L R := by
      intro k hk
      have hq_lt : R * s + k < 6 * R := by nlinarith
      have h_ang : Real.pi * (2 * ((R * s + k : ℕ) : ℝ) + 1) / (6 * (R : ℝ)) =
          θ + Real.pi * (2 * (k : ℝ) + 1) / (6 * (R : ℝ)) := by
        dsimp [θ]
        push_cast
        field_simp [hR_ne]
        ring
      have h_dot_eq : dot₂ z' (ν R k) = dot₂ z (ν R (R * s + k)) := by
        dsimp [dot₂, z', ν, uvec]
        rw [h_ang, Real.cos_add, Real.sin_add]
        ring
      rw [h_dot_eq]
      exact hz_poly (R * s + k) hq_lt

    
    let rotP : (ℝ × ℝ) → (ℝ × ℝ) := fun p =>
      (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ)
    have h_rotP_z' : rotP z' = z := by
      ext
      · calc (rotP z').1 = z.1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by dsimp [rotP, z']; ring
          _ = z.1 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      · calc (rotP z').2 = z.2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by dsimp [rotP, z']; ring
          _ = z.2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have h_rotP_lin : ∀ (w₁ w₂ w₃ : ℝ) (p₁ p₂ p₃ : ℝ × ℝ),
        rotP (w₁ • p₁ + w₂ • p₂ + w₃ • p₃) =
          w₁ • rotP p₁ + w₂ • rotP p₂ + w₃ • rotP p₃ := by
      intro w₁ w₂ w₃ p₁ p₂ p₃
      ext <;> dsimp [rotP] <;> ring
    have h_rotP_zero : rotP (0, 0) = P₀ 0 := by
      rw [hP0_zero]
      ext <;> dsimp [rotP] <;> ring
    have h_rotP_Q : ∀ m : ℕ, 1 ≤ m → m ≤ R → ∀ k : ℕ,
        rotP (Q m k) = P₀ (hexPolarRingStart m + (m * s + k) % (6 * m)) := by
      intro m hm1 hmR k
      rw [h_unwrap m hm1 hmR (m * s + k)]
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (show 0 < m by omega))
      have h_ang : Real.pi * ((m * s + k : ℕ) : ℝ) / (3 * (m : ℝ)) =
          θ + Real.pi * (k : ℝ) / (3 * (m : ℝ)) := by
        dsimp [θ]
        push_cast
        field_simp [hm_ne]
      dsimp [Q, uvec, rotP]
      rw [h_ang, Real.cos_add, Real.sin_add]
      ext <;> simp <;> ring
    have h_lift_fan : ∀ w : ℝ × ℝ × ℝ, IsBarycentric3 w →
        z' = w.1 • ((0 : ℝ), (0 : ℝ)) + w.2.1 • Q 1 0 + w.2.2 • Q 1 1 →
        z ∈ hexPolarRealization R 0 := by
      intro w hw hz'_eq
      have ht_mem : (0, 1 + s, 1 + (s + 1) % 6) ∈ hexPolarTriangles R := by
        unfold hexPolarTriangles
        rw [if_neg (by omega : R ≠ 0)]
        apply List.mem_append_left
        rw [List.mem_map]
        exact ⟨s, List.mem_range.mpr hs6, rfl⟩
      refine ⟨(0, 1 + s, 1 + (s + 1) % 6), ht_mem, w, hw, ?_⟩
      have h_ap := congrArg rotP hz'_eq
      rw [h_rotP_z', h_rotP_lin, h_rotP_zero, h_rotP_Q 1 (le_refl 1) (by omega) 0,
        h_rotP_Q 1 (le_refl 1) (by omega) 1] at h_ap
      have h_rs1 : hexPolarRingStart 1 = 1 := rfl
      have h_idx0 : hexPolarRingStart 1 + (1 * s + 0) % (6 * 1) = 1 + s := by
        rw [h_rs1]; omega
      have h_idx1 : hexPolarRingStart 1 + (1 * s + 1) % (6 * 1) = 1 + (s + 1) % 6 := by
        rw [h_rs1]; omega
      rw [h_idx0, h_idx1] at h_ap
      exact h_ap
    have h_lift_up : ∀ j : ℕ, 2 ≤ j → j ≤ R → ∀ k < j, ∀ w : ℝ × ℝ × ℝ, IsBarycentric3 w →
        z' = w.1 • Q (j - 1) k + w.2.1 • Q j k + w.2.2 • Q j (k + 1) →
        z ∈ hexPolarRealization R 0 := by
      intro j hj2 hjR k hk w hw hz'_eq
      let inV := fun n => hexPolarRingStart (j - 1) + ((j - 1) * s + n) % (6 * (j - 1))
      let outV := fun n => hexPolarRingStart j + (j * s + n) % (6 * j)
      have ht_mem : (inV k, outV k, outV (k + 1)) ∈ hexPolarTriangles R := by
        unfold hexPolarTriangles
        rw [if_neg (by omega : R ≠ 0)]
        apply List.mem_append_right
        rw [List.mem_flatMap]
        refine ⟨j, ?_, ?_⟩
        · rw [List.mem_map]
          exact ⟨j - 2, List.mem_range.mpr (by omega), by omega⟩
        · rw [List.mem_flatMap]
          refine ⟨s, List.mem_range.mpr hs6, ?_⟩
          apply List.mem_append_left
          rw [List.mem_map]
          exact ⟨k, List.mem_range.mpr hk, rfl⟩
      refine ⟨(inV k, outV k, outV (k + 1)), ht_mem, w, hw, ?_⟩
      have h_ap := congrArg rotP hz'_eq
      rw [h_rotP_z', h_rotP_lin, h_rotP_Q (j - 1) (by omega) (by omega) k,
        h_rotP_Q j (by omega) hjR k, h_rotP_Q j (by omega) hjR (k + 1)] at h_ap
      exact h_ap
    have h_lift_dn : ∀ j : ℕ, 2 ≤ j → j ≤ R → ∀ k < j - 1, ∀ w : ℝ × ℝ × ℝ, IsBarycentric3 w →
        z' = w.1 • Q (j - 1) k + w.2.1 • Q j (k + 1) + w.2.2 • Q (j - 1) (k + 1) →
        z ∈ hexPolarRealization R 0 := by
      intro j hj2 hjR k hk w hw hz'_eq
      let inV := fun n => hexPolarRingStart (j - 1) + ((j - 1) * s + n) % (6 * (j - 1))
      let outV := fun n => hexPolarRingStart j + (j * s + n) % (6 * j)
      have ht_mem : (inV k, outV (k + 1), inV (k + 1)) ∈ hexPolarTriangles R := by
        unfold hexPolarTriangles
        rw [if_neg (by omega : R ≠ 0)]
        apply List.mem_append_right
        rw [List.mem_flatMap]
        refine ⟨j, ?_, ?_⟩
        · rw [List.mem_map]
          exact ⟨j - 2, List.mem_range.mpr (by omega), by omega⟩
        · rw [List.mem_flatMap]
          refine ⟨s, List.mem_range.mpr hs6, ?_⟩
          apply List.mem_append_right
          rw [List.mem_map]
          exact ⟨k, List.mem_range.mpr hk, rfl⟩
      refine ⟨(inV k, outV (k + 1), inV (k + 1)), ht_mem, w, hw, ?_⟩
      have h_ap := congrArg rotP hz'_eq
      rw [h_rotP_z', h_rotP_lin, h_rotP_Q (j - 1) (by omega) (by omega) k,
        h_rotP_Q j (by omega) hjR (k + 1), h_rotP_Q (j - 1) (by omega) (by omega) (k + 1)] at h_ap
      exact h_ap

    
    let P_sec : ℕ → Prop := fun m => 1 ≤ m ∧ ∀ k < m, dot₂ z' (ν m k) ≤ L m
    haveI : DecidablePred P_sec := Classical.decPred P_sec
    have hPR : P_sec R := ⟨by omega, hz'_poly⟩
    let hex_P : ∃ m, P_sec m := ⟨R, hPR⟩
    let j : ℕ := Nat.find hex_P
    have hj_spec : P_sec j := Nat.find_spec hex_P
    have hj_le_R : j ≤ R := Nat.find_min' hex_P hPR
    have hj_min : ∀ m < j, ¬ P_sec m := fun m hm => Nat.find_min hex_P hm
    by_cases hj1_eq : j = 1
    · 
      have hz'_L1 : dot₂ z' (ν 1 0) ≤ L 1 := by
        have hspec1 : P_sec 1 := hj1_eq ▸ hj_spec
        exact hspec1.2 0 (by omega)
      let A := Q 1 0
      let B := Q 1 1
      have hA_eq : A = ((1 : ℝ) / (R : ℝ)) • uvec 0 := by
        dsimp [A, Q]; push_cast; simp
      have hB_eq : B = ((1 : ℝ) / (R : ℝ)) • uvec (Real.pi / 3) := by
        dsimp [B, Q]; push_cast; congr 2; ring
      have h_detAB_pos : 0 < det₂ A B := by
        rw [hA_eq, hB_eq, h_det_smul_l, h_det_smul_r, h_det_uvec, sub_zero]
        have hs : 0 < Real.sin (Real.pi / 3) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
        positivity
      have h_detzB_nn : 0 ≤ det₂ z' B := by
        rw [hB_eq, h_det_smul_r]; positivity
      have h_detAz_nn : 0 ≤ det₂ A z' := by
        rw [hA_eq, h_det_smul_l]; positivity
      let w₂ : ℝ := det₂ z' B / det₂ A B
      let w₃ : ℝ := det₂ A z' / det₂ A B
      let w₁ : ℝ := 1 - w₂ - w₃
      have hw₂_nn : 0 ≤ w₂ := div_nonneg h_detzB_nn (le_of_lt h_detAB_pos)
      have hw₃_nn : 0 ≤ w₃ := div_nonneg h_detAz_nn (le_of_lt h_detAB_pos)
      have hz'_comb : z' = w₂ • A + w₃ • B := by
        have hcr := h_cramer A B z'
        have hne : det₂ A B ≠ 0 := ne_of_gt h_detAB_pos
        dsimp [w₂, w₃]
        ext <;>
        · have hcr1 := congrArg Prod.fst hcr
          have hcr2 := congrArg Prod.snd hcr
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            at hcr1 hcr2 ⊢
          field_simp
          linarith
      have hw₁_nn : 0 ≤ w₁ := by
        have h_eval : dot₂ z' (ν 1 0) = (w₂ + w₃) * L 1 := by
          rw [hz'_comb, h_dot_add, h_dot_smul w₂ A _, h_dot_smul w₃ B _]
          have hA_dot : dot₂ A (ν 1 0) = L 1 := hF1_eq0 1 (le_refl 1) 0
          have hB_dot : dot₂ B (ν 1 0) = L 1 := hF1_eq1 1 (le_refl 1) 0
          rw [hA_dot, hB_dot]
          ring
        have hL1_pos : 0 < L 1 := hL_pos 1 (le_refl 1)
        have hw23_le : w₂ + w₃ ≤ 1 := by nlinarith
        dsimp [w₁]; linarith
      apply h_lift_fan (w₁, w₂, w₃) ⟨hw₁_nn, hw₂_nn, hw₃_nn, by dsimp [w₁]; ring⟩
      rw [hz'_comb]
      dsimp [A, B]
      ext <;> simp
    · 
      have hj2 : 2 ≤ j := by
        have hj1 := hj_spec.1
        omega
      have hz'_ne : z' ≠ (0, 0) := by
        intro hz0
        apply hj_min 1 (by omega)
        refine ⟨le_refl 1, fun k _ => ?_⟩
        rw [hz0]
        have h0 : dot₂ (0, 0) (ν 1 k) = 0 := by dsimp [dot₂]; ring
        rw [h0]
        exact le_of_lt (hL_pos 1 (le_refl 1))
      have h_not_jm1 : ¬ ∀ k < j - 1, dot₂ z' (ν (j - 1) k) ≤ L (j - 1) := by
        intro hall
        exact hj_min (j - 1) (by omega) ⟨by omega, hall⟩
      push_neg at h_not_jm1
      obtain ⟨k_star, hk_star_lt, hk_star_gt⟩ := h_not_jm1
      have hL_jm1_pos : 0 < L (j - 1) := hL_pos (j - 1) (by omega)
      have hL_j_pos : 0 < L j := hL_pos j (by omega)
      let jm1 : ℝ := ((j - 1 : ℕ) : ℝ)
      have hjm1_eq : jm1 = (j : ℝ) - 1 := by
        dsimp [jm1]
        rw [Nat.cast_sub (by omega : 1 ≤ j)]
        push_cast
        rfl
      have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      have hjm1_pos : 0 < jm1 := by linarith
      have hj_pos : 0 < (j : ℝ) := by linarith
      let r_in : ℝ := jm1 / (R : ℝ)
      let r_out : ℝ := (j : ℝ) / (R : ℝ)
      have hr_in_pos : 0 < r_in := by positivity
      have hr_out_pos : 0 < r_out := by positivity
      let ϑ : ℕ → ℝ := fun m =>
        if m % 2 = 0 then Real.pi * ((m / 2 : ℕ) : ℝ) / (3 * jm1)
        else Real.pi * ((m / 2 + 1 : ℕ) : ℝ) / (3 * (j : ℝ))
      have hϑ0 : ϑ 0 = 0 := by dsimp [ϑ]; simp
      have hϑ_end : ϑ (2 * (j - 1)) = Real.pi / 3 := by
        dsimp [ϑ]
        rw [if_pos (by omega : (2 * (j - 1)) % 2 = 0)]
        have h_div : (2 * (j - 1)) / 2 = j - 1 := by omega
        rw [h_div]
        change Real.pi * jm1 / (3 * jm1) = Real.pi / 3
        field_simp [ne_of_gt hjm1_pos]
      obtain ⟨m, hm_lt, hm_l, hm_r⟩ := h_ivt (fun m => det₂ (uvec (ϑ m)) z') (2 * (j - 1))
        (by omega)
        (by rw [hϑ0]; exact hz'_u0)
        (by rw [hϑ_end, h_det_neg]; linarith)
      have hm_r' : 0 ≤ det₂ z' (uvec (ϑ (m + 1))) := by
        rw [h_det_neg z' _]
        linarith
      by_cases hm_even : m % 2 = 0
      · 
        let k : ℕ := m / 2
        have hk_lt : k < j - 1 := by dsimp [k]; omega
        have hk_le_jm1 : (k : ℝ) + 1 ≤ jm1 := by
          dsimp [jm1]
          have h_nat : k + 1 ≤ j - 1 := by omega
          have h_c : ((k + 1 : ℕ) : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h_nat
          push_cast at h_c
          exact h_c
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hϑm : ϑ m = Real.pi * (k : ℝ) / (3 * jm1) := by
          dsimp [ϑ, k]; rw [if_pos hm_even]
        have hϑm1 : ϑ (m + 1) = Real.pi * ((k + 1 : ℕ) : ℝ) / (3 * (j : ℝ)) := by
          dsimp [ϑ, k]
          rw [if_neg (by omega : (m + 1) % 2 ≠ 0)]
          have h_div : (m + 1) / 2 = m / 2 := by omega
          rw [h_div]
        let α₁ : ℝ := Real.pi * (k : ℝ) / (3 * (j : ℝ))
        let α₂ : ℝ := Real.pi * (k : ℝ) / (3 * jm1)
        let α₃ : ℝ := Real.pi * ((k + 1 : ℕ) : ℝ) / (3 * (j : ℝ))
        let α₄ : ℝ := Real.pi * ((k + 1 : ℕ) : ℝ) / (3 * jm1)
        rw [hϑm] at hm_l
        rw [hϑm1] at hm_r'
        have hα1_nn : 0 ≤ α₁ := by positivity
        have hα12 : α₁ ≤ α₂ := by
          dsimp [α₁, α₂]
          rw [mul_div_assoc, mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hpi_pos)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hα23 : α₂ < α₃ := by
          dsimp [α₂, α₃]
          rw [mul_div_assoc, mul_div_assoc]
          apply mul_lt_mul_of_pos_left _ hpi_pos
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          push_cast
          nlinarith
        have hα34 : α₃ < α₄ := by
          dsimp [α₃, α₄]
          rw [mul_div_assoc, mul_div_assoc]
          apply mul_lt_mul_of_pos_left _ hpi_pos
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          push_cast
          nlinarith
        have hα4_ub : α₄ ≤ Real.pi / 3 := by
          dsimp [α₄]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          have h_prod : ((k : ℝ) + 1) * 3 ≤ 3 * jm1 := by linarith
          nlinarith
        obtain ⟨α_I, lam_I, hαI_nn, hαI_le, hlamI_pos, hp_I⟩ :=
          h_ray_seg α₂ α₂ α₃ α₄ r_in r_in z' (by linarith) (le_refl α₂) hα23 (le_of_lt hα34)
            hα4_ub hr_in_pos hr_in_pos hz'_ne hm_l hm_r'
        obtain ⟨α_D, lam_D, hαD_nn, hαD_le, _, hp_D⟩ :=
          h_ray_seg α₂ α₂ α₃ α₃ r_in r_out z' (by linarith) (le_refl α₂) hα23 (le_refl α₃)
            (by linarith) hr_in_pos hr_out_pos hz'_ne hm_l hm_r'
        obtain ⟨α_O, lam_O, hαO_nn, hαO_le, hlamO_pos, hp_O⟩ :=
          h_ray_seg α₁ α₂ α₃ α₃ r_out r_out z' hα1_nn hα12 hα23 (le_refl α₃)
            (by linarith) hr_out_pos hr_out_pos hz'_ne hm_l hm_r'
        change (1 - α_I) • Q (j - 1) k + α_I • Q (j - 1) (k + 1) = lam_I • z' at hp_I
        change (1 - α_D) • Q (j - 1) k + α_D • Q j (k + 1) = lam_D • z' at hp_D
        change (1 - α_O) • Q j k + α_O • Q j (k + 1) = lam_O • z' at hp_O
        have hlamI_le : lam_I ≤ 1 := by
          have h_dotI := congrArg (fun p => dot₂ p (ν (j - 1) k_star)) hp_I
          rw [h_dot_add, h_dot_smul (1 - α_I) _ _, h_dot_smul α_I _ _, h_dot_smul lam_I _ _] at h_dotI
          have hq0 := mul_le_mul_of_nonneg_left
            (hF1_le (j - 1) (by omega) k (by omega) k_star hk_star_lt) (by linarith : 0 ≤ 1 - α_I)
          have hq1 := mul_le_mul_of_nonneg_left
            (hF1_le (j - 1) (by omega) (k + 1) (by omega) k_star hk_star_lt) hαI_nn
          have h_comb_L : (1 - α_I) * L (j - 1) + α_I * L (j - 1) = L (j - 1) := by ring
          have hz'_pos_kstar : 0 < dot₂ z' (ν (j - 1) k_star) := by linarith
          by_contra h_gt
          have h_mul := mul_lt_mul_of_pos_right (not_le.mp h_gt) hz'_pos_kstar
          linarith
        have hlamO_ge : 1 ≤ lam_O := by
          have h_dotO := congrArg (fun p => dot₂ p (ν j k)) hp_O
          rw [h_dot_add, h_dot_smul (1 - α_O) _ _, h_dot_smul α_O _ _, h_dot_smul lam_O _ _,
            hF1_eq0 j (by omega) k, hF1_eq1 j (by omega) k] at h_dotO
          have h_lhs : (1 - α_O) * L j + α_O * L j = L j := by ring
          rw [h_lhs] at h_dotO
          have hz'_le_Lj : dot₂ z' (ν j k) ≤ L j := hj_spec.2 k (by omega)
          have hz'_pos_dot : 0 < dot₂ z' (ν j k) := by
            by_contra h_le
            have h_np := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlamO_pos) (not_lt.mp h_le)
            linarith
          by_contra h_lt
          have h_mul := mul_lt_mul_of_pos_right (not_le.mp h_lt) hz'_pos_dot
          linarith
        by_cases hD1 : 1 ≤ lam_D
        · obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hz'_w⟩ :=
            h_shared_interp (Q (j - 1) k) (Q (j - 1) (k + 1)) (Q j (k + 1)) z'
              α_I α_D lam_I lam_D hαI_nn hαI_le hαD_nn hαD_le hp_I hp_D hlamI_le hD1
          apply h_lift_dn j hj2 hj_le_R k hk_lt (w₀, w₂, w₁) ⟨hw₀, hw₂, hw₁, by linarith⟩
          rw [hz'_w]
          ext <;> simp <;> ring
        · have hp_D' : (1 - (1 - α_D)) • Q j (k + 1) + (1 - α_D) • Q (j - 1) k = lam_D • z' := by
            rw [sub_sub_cancel, add_comm]
            exact hp_D
          have hp_O' : (1 - (1 - α_O)) • Q j (k + 1) + (1 - α_O) • Q j k = lam_O • z' := by
            rw [sub_sub_cancel, add_comm]
            exact hp_O
          obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hz'_w⟩ :=
            h_shared_interp (Q j (k + 1)) (Q (j - 1) k) (Q j k) z'
              (1 - α_D) (1 - α_O) lam_D lam_O (by linarith) (by linarith) (by linarith) (by linarith)
              hp_D' hp_O' (by linarith) hlamO_ge
          apply h_lift_up j hj2 hj_le_R k (by omega) (w₁, w₂, w₀) ⟨hw₁, hw₂, hw₀, by linarith⟩
          rw [hz'_w]
          ext <;> simp <;> ring
      · 
        let k' : ℕ := m / 2
        have hk'_lt : k' < j - 1 := by dsimp [k']; omega
        have hk'_le_jm1 : (k' : ℝ) + 1 ≤ jm1 := by
          dsimp [jm1]
          have h_nat : k' + 1 ≤ j - 1 := by omega
          have h_c : ((k' + 1 : ℕ) : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h_nat
          push_cast at h_c
          exact h_c
        have hk'_nn : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
        have hϑm : ϑ m = Real.pi * ((k' + 1 : ℕ) : ℝ) / (3 * (j : ℝ)) := by
          dsimp [ϑ, k']; rw [if_neg hm_even]
        have hϑm1 : ϑ (m + 1) = Real.pi * ((k' + 1 : ℕ) : ℝ) / (3 * jm1) := by
          dsimp [ϑ, k']
          rw [if_pos (by omega : (m + 1) % 2 = 0)]
          have h_div : (m + 1) / 2 = m / 2 + 1 := by omega
          rw [h_div]
        let α₁ : ℝ := Real.pi * (k' : ℝ) / (3 * jm1)
        let α₂ : ℝ := Real.pi * ((k' + 1 : ℕ) : ℝ) / (3 * (j : ℝ))
        let α₃ : ℝ := Real.pi * ((k' + 1 : ℕ) : ℝ) / (3 * jm1)
        let α₄ : ℝ := Real.pi * ((k' + 2 : ℕ) : ℝ) / (3 * (j : ℝ))
        rw [hϑm] at hm_l
        rw [hϑm1] at hm_r'
        have hα1_nn : 0 ≤ α₁ := by positivity
        have hα12 : α₁ < α₂ := by
          dsimp [α₁, α₂]
          rw [mul_div_assoc, mul_div_assoc]
          apply mul_lt_mul_of_pos_left _ hpi_pos
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          push_cast
          nlinarith
        have hα23 : α₂ < α₃ := by
          dsimp [α₂, α₃]
          rw [mul_div_assoc, mul_div_assoc]
          apply mul_lt_mul_of_pos_left _ hpi_pos
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          push_cast
          nlinarith
        have hα34 : α₃ ≤ α₄ := by
          dsimp [α₃, α₄]
          rw [mul_div_assoc, mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hpi_pos)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          nlinarith
        have hα4_ub : α₄ ≤ Real.pi / 3 := by
          dsimp [α₄]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          have h_prod : ((k' : ℝ) + 2) * 3 ≤ 3 * (j : ℝ) := by linarith
          nlinarith
        obtain ⟨α_I, lam_I, hαI_nn, hαI_le, hlamI_pos, hp_I⟩ :=
          h_ray_seg α₁ α₂ α₃ α₃ r_in r_in z' hα1_nn (le_of_lt hα12) hα23 (le_refl α₃)
            (by linarith) hr_in_pos hr_in_pos hz'_ne hm_l hm_r'
        obtain ⟨α_D, lam_D, hαD_nn, hαD_le, _, hp_D⟩ :=
          h_ray_seg α₂ α₂ α₃ α₃ r_out r_in z' (by linarith) (le_refl α₂) hα23 (le_refl α₃)
            (by linarith) hr_out_pos hr_in_pos hz'_ne hm_l hm_r'
        obtain ⟨α_O, lam_O, hαO_nn, hαO_le, hlamO_pos, hp_O⟩ :=
          h_ray_seg α₂ α₂ α₃ α₄ r_out r_out z' (by linarith) (le_refl α₂) hα23 hα34
            hα4_ub hr_out_pos hr_out_pos hz'_ne hm_l hm_r'
        change (1 - α_I) • Q (j - 1) k' + α_I • Q (j - 1) (k' + 1) = lam_I • z' at hp_I
        change (1 - α_D) • Q j (k' + 1) + α_D • Q (j - 1) (k' + 1) = lam_D • z' at hp_D
        change (1 - α_O) • Q j (k' + 1) + α_O • Q j (k' + 2) = lam_O • z' at hp_O
        have hlamI_le : lam_I ≤ 1 := by
          have h_dotI := congrArg (fun p => dot₂ p (ν (j - 1) k_star)) hp_I
          rw [h_dot_add, h_dot_smul (1 - α_I) _ _, h_dot_smul α_I _ _, h_dot_smul lam_I _ _] at h_dotI
          have hq0 := mul_le_mul_of_nonneg_left
            (hF1_le (j - 1) (by omega) k' (by omega) k_star hk_star_lt) (by linarith : 0 ≤ 1 - α_I)
          have hq1 := mul_le_mul_of_nonneg_left
            (hF1_le (j - 1) (by omega) (k' + 1) (by omega) k_star hk_star_lt) hαI_nn
          have h_comb_L : (1 - α_I) * L (j - 1) + α_I * L (j - 1) = L (j - 1) := by ring
          have hz'_pos_kstar : 0 < dot₂ z' (ν (j - 1) k_star) := by linarith
          by_contra h_gt
          have h_mul := mul_lt_mul_of_pos_right (not_le.mp h_gt) hz'_pos_kstar
          linarith
        have hlamO_ge : 1 ≤ lam_O := by
          have h_dotO := congrArg (fun p => dot₂ p (ν j (k' + 1))) hp_O
          rw [h_dot_add, h_dot_smul (1 - α_O) _ _, h_dot_smul α_O _ _, h_dot_smul lam_O _ _,
            hF1_eq0 j (by omega) (k' + 1), hF1_eq1 j (by omega) (k' + 1)] at h_dotO
          have h_lhs : (1 - α_O) * L j + α_O * L j = L j := by ring
          rw [h_lhs] at h_dotO
          have hz'_le_Lj : dot₂ z' (ν j (k' + 1)) ≤ L j := hj_spec.2 (k' + 1) (by omega)
          have hz'_pos_dot : 0 < dot₂ z' (ν j (k' + 1)) := by
            by_contra h_le
            have h_np := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlamO_pos) (not_lt.mp h_le)
            linarith
          by_contra h_lt
          have h_mul := mul_lt_mul_of_pos_right (not_le.mp h_lt) hz'_pos_dot
          linarith
        by_cases hD1 : 1 ≤ lam_D
        · have hp_I' : (1 - (1 - α_I)) • Q (j - 1) (k' + 1) + (1 - α_I) • Q (j - 1) k' = lam_I • z' := by
            rw [sub_sub_cancel, add_comm]
            exact hp_I
          have hp_D' : (1 - (1 - α_D)) • Q (j - 1) (k' + 1) + (1 - α_D) • Q j (k' + 1) = lam_D • z' := by
            rw [sub_sub_cancel, add_comm]
            exact hp_D
          obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hz'_w⟩ :=
            h_shared_interp (Q (j - 1) (k' + 1)) (Q (j - 1) k') (Q j (k' + 1)) z'
              (1 - α_I) (1 - α_D) lam_I lam_D (by linarith) (by linarith) (by linarith) (by linarith)
              hp_I' hp_D' hlamI_le hD1
          apply h_lift_dn j hj2 hj_le_R k' hk'_lt (w₁, w₂, w₀) ⟨hw₁, hw₂, hw₀, by linarith⟩
          rw [hz'_w]
          ext <;> simp <;> ring
        · obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hz'_w⟩ :=
            h_shared_interp (Q j (k' + 1)) (Q (j - 1) (k' + 1)) (Q j (k' + 2)) z'
              α_D α_O lam_D lam_O hαD_nn hαD_le hαO_nn hαO_le hp_D hp_O (by linarith) hlamO_ge
          apply h_lift_up j hj2 hj_le_R (k' + 1) (by omega) (w₁, w₀, w₂) ⟨hw₁, hw₀, hw₂, by linarith⟩
          rw [hz'_w]
          ext <;> simp <;> ring

  
  have h_eq_poly : hexPolarRealization R 0 = polyR :=
    Set.Subset.antisymm h_sub_both.1 h_sup_poly
  rw [h_eq_poly]
  exact ⟨hConvPoly, h_eq_poly ▸ h_sub_both.2⟩


theorem hex_polar_barycentric_uniqueness (R : ℕ) (hR : 2 ≤ R)
    (hRing : ∀ j : ℕ, 1 ≤ j → j ≤ R → ∀ m < 6 * j,
      hexPolarPoint R 0 (hexPolarRingStart j + m) =
        (((j : ℝ) / (R : ℝ)) * Real.cos (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ))),
         ((j : ℝ) / (R : ℝ)) * Real.sin (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ)))))
    (hTri : ∀ t ∈ hexPolarTriangles R,
      t.1 < hexPolarNumVerts R ∧
      t.2.1 < hexPolarNumVerts R ∧
      t.2.2 < hexPolarNumVerts R ∧
      List.Nodup [t.1, t.2.1, t.2.2] ∧
      0 < ((hexPolarPoint R 0 t.2.1).1 - (hexPolarPoint R 0 t.1).1) *
            ((hexPolarPoint R 0 t.2.2).2 - (hexPolarPoint R 0 t.1).2) -
          ((hexPolarPoint R 0 t.2.1).2 - (hexPolarPoint R 0 t.1).2) *
            ((hexPolarPoint R 0 t.2.2).1 - (hexPolarPoint R 0 t.1).1)) :
    ∀ t₁ ∈ hexPolarTriangles R, ∀ w₁ : ℝ × ℝ × ℝ, IsBarycentric3 w₁ →
    ∀ t₂ ∈ hexPolarTriangles R, ∀ w₂ : ℝ × ℝ × ℝ, IsBarycentric3 w₂ →
      plEvalDom (hexPolarPoint R 0) t₁ w₁ = plEvalDom (hexPolarPoint R 0) t₂ w₂ →
      ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u :=
by
  
  have hSame : ∀ (P : ℕ → ℝ × ℝ) (t : ℕ × ℕ × ℕ) (w₁ w₂ : ℝ × ℝ × ℝ),
      IsBarycentric3 w₁ → IsBarycentric3 w₂ →
      ((P t.2.1).1 - (P t.1).1) * ((P t.2.2).2 - (P t.1).2) -
        ((P t.2.1).2 - (P t.1).2) * ((P t.2.2).1 - (P t.1).1) ≠ 0 →
      plEvalDom P t w₁ = plEvalDom P t w₂ →
      ∀ u : ℕ, plTriWeight t w₁ u = plTriWeight t w₂ u := by
    clear R hR hRing hTri
    intro P t w₁ w₂ hw₁ hw₂ hdet heq u
    rcases hw₁ with ⟨_, _, _, hsum₁⟩
    rcases hw₂ with ⟨_, _, _, hsum₂⟩
    have hx_raw : (plEvalDom P t w₁).1 = (plEvalDom P t w₂).1 := congrArg Prod.fst heq
    have hy_raw : (plEvalDom P t w₁).2 = (plEvalDom P t w₂).2 := congrArg Prod.snd heq
    simp only [plEvalDom, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx_raw hy_raw
    set e1x := (P t.2.1).1 - (P t.1).1
    set e1y := (P t.2.1).2 - (P t.1).2
    set e2x := (P t.2.2).1 - (P t.1).1
    set e2y := (P t.2.2).2 - (P t.1).2
    set d1 := w₁.2.1 - w₂.2.1
    set d2 := w₁.2.2 - w₂.2.2
    have hx : d1 * e1x + d2 * e2x = 0 := by
      have hw1 : w₁.1 = 1 - w₁.2.1 - w₁.2.2 := by linarith
      have hw2 : w₂.1 = 1 - w₂.2.1 - w₂.2.2 := by linarith
      rw [hw1, hw2] at hx_raw
      dsimp only [d1, d2, e1x, e2x]
      linarith
    have hy : d1 * e1y + d2 * e2y = 0 := by
      have hw1 : w₁.1 = 1 - w₁.2.1 - w₁.2.2 := by linarith
      have hw2 : w₂.1 = 1 - w₂.2.1 - w₂.2.2 := by linarith
      rw [hw1, hw2] at hy_raw
      dsimp only [d1, d2, e1y, e2y]
      linarith
    have hd1_mul : d1 * (e1x * e2y - e1y * e2x) = 0 := by
      calc d1 * (e1x * e2y - e1y * e2x)
          = (d1 * e1x + d2 * e2x) * e2y - (d1 * e1y + d2 * e2y) * e2x := by ring
        _ = 0 := by rw [hx, hy]; ring
    have hd2_mul : d2 * (e1x * e2y - e1y * e2x) = 0 := by
      calc d2 * (e1x * e2y - e1y * e2x)
          = e1x * (d1 * e1y + d2 * e2y) - e1y * (d1 * e1x + d2 * e2x) := by ring
        _ = 0 := by rw [hx, hy]; ring
    have hd1 : d1 = 0 := (mul_eq_zero.mp hd1_mul).resolve_right hdet
    have hd2 : d2 = 0 := (mul_eq_zero.mp hd2_mul).resolve_right hdet
    have hw_eq : w₁ = w₂ := by
      rcases w₁ with ⟨a1, b1, c1⟩
      rcases w₂ with ⟨a2, b2, c2⟩
      dsimp only [d1, d2] at hd1 hd2 hsum₁ hsum₂
      ext <;> dsimp only <;> linarith
    rw [hw_eq]

  
  have hSep : ∀ (P : ℕ → ℝ × ℝ) (t₁ t₂ : ℕ × ℕ × ℕ) (w₁ w₂ : ℝ × ℝ × ℝ),
      IsBarycentric3 w₁ → IsBarycentric3 w₂ →
      plEvalDom P t₁ w₁ = plEvalDom P t₂ w₂ →
      ∀ (c : ℝ × ℝ) (L : ℝ) (a b : ℕ),
        (a = b ∨ P a ≠ P b) →
        (∀ u ∈ [t₁.1, t₁.2.1, t₁.2.2],
          c.1 * (P u).1 + c.2 * (P u).2 ≤ L ∧
          (c.1 * (P u).1 + c.2 * (P u).2 = L → u = a ∨ u = b)) →
        (∀ v ∈ [t₂.1, t₂.2.1, t₂.2.2],
          L ≤ c.1 * (P v).1 + c.2 * (P v).2 ∧
          (c.1 * (P v).1 + c.2 * (P v).2 = L → v = a ∨ v = b)) →
        ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u := by
    clear R hR hRing hTri hSame
    intro P t₁ t₂ w₁ w₂ hw₁ hw₂ heq c L a b hab h1 h2
    rcases hw₁ with ⟨hw1_1, hw1_2, hw1_3, hsum1⟩
    rcases hw₂ with ⟨hw2_1, hw2_2, hw2_3, hsum2⟩
    have ⟨h1_1_le, h1_1_eq⟩ := h1 t₁.1 (by simp)
    have ⟨h1_2_le, h1_2_eq⟩ := h1 t₁.2.1 (by simp)
    have ⟨h1_3_le, h1_3_eq⟩ := h1 t₁.2.2 (by simp)
    have ⟨h2_1_le, h2_1_eq⟩ := h2 t₂.1 (by simp)
    have ⟨h2_2_le, h2_2_eq⟩ := h2 t₂.2.1 (by simp)
    have ⟨h2_3_le, h2_3_eq⟩ := h2 t₂.2.2 (by simp)
    have hphi_eq : c.1 * (plEvalDom P t₁ w₁).1 + c.2 * (plEvalDom P t₁ w₁).2 =
        c.1 * (plEvalDom P t₂ w₂).1 + c.2 * (plEvalDom P t₂ w₂).2 := by
      rw [heq]
    simp only [plEvalDom, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hphi_eq
    have h6_zero :
        w₁.1 * (L - (c.1 * (P t₁.1).1 + c.2 * (P t₁.1).2)) +
        w₁.2.1 * (L - (c.1 * (P t₁.2.1).1 + c.2 * (P t₁.2.1).2)) +
        w₁.2.2 * (L - (c.1 * (P t₁.2.2).1 + c.2 * (P t₁.2.2).2)) +
        w₂.1 * ((c.1 * (P t₂.1).1 + c.2 * (P t₂.1).2) - L) +
        w₂.2.1 * ((c.1 * (P t₂.2.1).1 + c.2 * (P t₂.2.1).2) - L) +
        w₂.2.2 * ((c.1 * (P t₂.2.2).1 + c.2 * (P t₂.2.2).2) - L) = 0 := by
      have hL1 : L = (w₁.1 + w₁.2.1 + w₁.2.2) * L := by rw [hsum1, one_mul]
      have hL2 : L = (w₂.1 + w₂.2.1 + w₂.2.2) * L := by rw [hsum2, one_mul]
      linarith
    have hp1_1 : 0 ≤ w₁.1 * (L - (c.1 * (P t₁.1).1 + c.2 * (P t₁.1).2)) :=
      mul_nonneg hw1_1 (by linarith)
    have hp1_2 : 0 ≤ w₁.2.1 * (L - (c.1 * (P t₁.2.1).1 + c.2 * (P t₁.2.1).2)) :=
      mul_nonneg hw1_2 (by linarith)
    have hp1_3 : 0 ≤ w₁.2.2 * (L - (c.1 * (P t₁.2.2).1 + c.2 * (P t₁.2.2).2)) :=
      mul_nonneg hw1_3 (by linarith)
    have hp2_1 : 0 ≤ w₂.1 * ((c.1 * (P t₂.1).1 + c.2 * (P t₂.1).2) - L) :=
      mul_nonneg hw2_1 (by linarith)
    have hp2_2 : 0 ≤ w₂.2.1 * ((c.1 * (P t₂.2.1).1 + c.2 * (P t₂.2.1).2) - L) :=
      mul_nonneg hw2_2 (by linarith)
    have hp2_3 : 0 ≤ w₂.2.2 * ((c.1 * (P t₂.2.2).1 + c.2 * (P t₂.2.2).2) - L) :=
      mul_nonneg hw2_3 (by linarith)
    have hsl1_1 : w₁.1 = 0 ∨ t₁.1 = a ∨ t₁.1 = b := by
      rcases mul_eq_zero.mp (by linarith : w₁.1 * (L - (c.1 * (P t₁.1).1 + c.2 * (P t₁.1).2)) = 0) with hz | hz
      · exact Or.inl hz
      · exact Or.inr (h1_1_eq (by linarith))
    have hsl1_2 : w₁.2.1 = 0 ∨ t₁.2.1 = a ∨ t₁.2.1 = b := by
      rcases mul_eq_zero.mp (by linarith : w₁.2.1 * (L - (c.1 * (P t₁.2.1).1 + c.2 * (P t₁.2.1).2)) = 0) with hz | hz
      · exact Or.inl hz
      · exact Or.inr (h1_2_eq (by linarith))
    have hsl1_3 : w₁.2.2 = 0 ∨ t₁.2.2 = a ∨ t₁.2.2 = b := by
      rcases mul_eq_zero.mp (by linarith : w₁.2.2 * (L - (c.1 * (P t₁.2.2).1 + c.2 * (P t₁.2.2).2)) = 0) with hz | hz
      · exact Or.inl hz
      · exact Or.inr (h1_3_eq (by linarith))
    have hsl2_1 : w₂.1 = 0 ∨ t₂.1 = a ∨ t₂.1 = b := by
      rcases mul_eq_zero.mp (by linarith : w₂.1 * ((c.1 * (P t₂.1).1 + c.2 * (P t₂.1).2) - L) = 0) with hz | hz
      · exact Or.inl hz
      · exact Or.inr (h2_1_eq (by linarith))
    have hsl2_2 : w₂.2.1 = 0 ∨ t₂.2.1 = a ∨ t₂.2.1 = b := by
      rcases mul_eq_zero.mp (by linarith : w₂.2.1 * ((c.1 * (P t₂.2.1).1 + c.2 * (P t₂.2.1).2) - L) = 0) with hz | hz
      · exact Or.inl hz
      · exact Or.inr (h2_2_eq (by linarith))
    have hsl2_3 : w₂.2.2 = 0 ∨ t₂.2.2 = a ∨ t₂.2.2 = b := by
      rcases mul_eq_zero.mp (by linarith : w₂.2.2 * ((c.1 * (P t₂.2.2).1 + c.2 * (P t₂.2.2).2) - L) = 0) with hz | hz
      · exact Or.inl hz
      · exact Or.inr (h2_3_eq (by linarith))
    have hSlotOut : ∀ (vtx : ℕ) (wt : ℝ), (wt = 0 ∨ vtx = a ∨ vtx = b) →
        ∀ u : ℕ, u ≠ a → u ≠ b → (if u = vtx then wt else 0) = 0 := by
      intro vtx wt hsl u hua hub
      split_ifs with huv
      · subst huv
        rcases hsl with rfl | rfl | rfl
        · rfl
        · exact False.elim (hua rfl)
        · exact False.elim (hub rfl)
      · rfl
    by_cases hab_eq : a = b
    · subst hab_eq
      have hSlotA : ∀ (vtx : ℕ) (wt : ℝ), (wt = 0 ∨ vtx = a ∨ vtx = a) →
          (if a = vtx then wt else 0) = wt := by
        intro vtx wt hsl
        rcases hsl with rfl | rfl | rfl <;> simp
      intro u
      by_cases hua : u = a
      · subst hua
        unfold plTriWeight
        rw [hSlotA _ _ hsl1_1, hSlotA _ _ hsl1_2, hSlotA _ _ hsl1_3,
            hSlotA _ _ hsl2_1, hSlotA _ _ hsl2_2, hSlotA _ _ hsl2_3, hsum1, hsum2]
      · unfold plTriWeight
        rw [hSlotOut _ _ hsl1_1 u hua hua, hSlotOut _ _ hsl1_2 u hua hua, hSlotOut _ _ hsl1_3 u hua hua,
            hSlotOut _ _ hsl2_1 u hua hua, hSlotOut _ _ hsl2_2 u hua hua, hSlotOut _ _ hsl2_3 u hua hua]
    · have hPa_ne : P a ≠ P b := hab.resolve_left hab_eq
      have hSlotSum : ∀ (vtx : ℕ) (wt : ℝ), (wt = 0 ∨ vtx = a ∨ vtx = b) →
          (if a = vtx then wt else 0) + (if b = vtx then wt else 0) = wt := by
        intro vtx wt hsl
        rcases hsl with rfl | rfl | rfl
        · simp
        · simp [Ne.symm hab_eq]
        · simp [hab_eq]
      have hSlotPt : ∀ (vtx : ℕ) (wt : ℝ), (wt = 0 ∨ vtx = a ∨ vtx = b) →
          (if a = vtx then wt else 0) • P a + (if b = vtx then wt else 0) • P b = wt • P vtx := by
        intro vtx wt hsl
        rcases hsl with rfl | rfl | rfl
        · simp
        · simp [Ne.symm hab_eq]
        · simp [hab_eq]
      have hαβ1_sum : plTriWeight t₁ w₁ a + plTriWeight t₁ w₁ b = 1 := by
        calc plTriWeight t₁ w₁ a + plTriWeight t₁ w₁ b
            = ((if a = t₁.1 then w₁.1 else 0) + (if b = t₁.1 then w₁.1 else 0)) +
              ((if a = t₁.2.1 then w₁.2.1 else 0) + (if b = t₁.2.1 then w₁.2.1 else 0)) +
              ((if a = t₁.2.2 then w₁.2.2 else 0) + (if b = t₁.2.2 then w₁.2.2 else 0)) := by
                unfold plTriWeight; ring
          _ = w₁.1 + w₁.2.1 + w₁.2.2 := by
                rw [hSlotSum _ _ hsl1_1, hSlotSum _ _ hsl1_2, hSlotSum _ _ hsl1_3]
          _ = 1 := hsum1
      have hαβ2_sum : plTriWeight t₂ w₂ a + plTriWeight t₂ w₂ b = 1 := by
        calc plTriWeight t₂ w₂ a + plTriWeight t₂ w₂ b
            = ((if a = t₂.1 then w₂.1 else 0) + (if b = t₂.1 then w₂.1 else 0)) +
              ((if a = t₂.2.1 then w₂.2.1 else 0) + (if b = t₂.2.1 then w₂.2.1 else 0)) +
              ((if a = t₂.2.2 then w₂.2.2 else 0) + (if b = t₂.2.2 then w₂.2.2 else 0)) := by
                unfold plTriWeight; ring
          _ = w₂.1 + w₂.2.1 + w₂.2.2 := by
                rw [hSlotSum _ _ hsl2_1, hSlotSum _ _ hsl2_2, hSlotSum _ _ hsl2_3]
          _ = 1 := hsum2
      have hEval1 : plTriWeight t₁ w₁ a • P a + plTriWeight t₁ w₁ b • P b = plEvalDom P t₁ w₁ := by
        calc plTriWeight t₁ w₁ a • P a + plTriWeight t₁ w₁ b • P b
            = ((if a = t₁.1 then w₁.1 else 0) • P a + (if b = t₁.1 then w₁.1 else 0) • P b) +
              ((if a = t₁.2.1 then w₁.2.1 else 0) • P a + (if b = t₁.2.1 then w₁.2.1 else 0) • P b) +
              ((if a = t₁.2.2 then w₁.2.2 else 0) • P a + (if b = t₁.2.2 then w₁.2.2 else 0) • P b) := by
                unfold plTriWeight
                ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          _ = plEvalDom P t₁ w₁ := by
                rw [hSlotPt _ _ hsl1_1, hSlotPt _ _ hsl1_2, hSlotPt _ _ hsl1_3]; rfl
      have hEval2 : plTriWeight t₂ w₂ a • P a + plTriWeight t₂ w₂ b • P b = plEvalDom P t₂ w₂ := by
        calc plTriWeight t₂ w₂ a • P a + plTriWeight t₂ w₂ b • P b
            = ((if a = t₂.1 then w₂.1 else 0) • P a + (if b = t₂.1 then w₂.1 else 0) • P b) +
              ((if a = t₂.2.1 then w₂.2.1 else 0) • P a + (if b = t₂.2.1 then w₂.2.1 else 0) • P b) +
              ((if a = t₂.2.2 then w₂.2.2 else 0) • P a + (if b = t₂.2.2 then w₂.2.2 else 0) • P b) := by
                unfold plTriWeight
                ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          _ = plEvalDom P t₂ w₂ := by
                rw [hSlotPt _ _ hsl2_1, hSlotPt _ _ hsl2_2, hSlotPt _ _ hsl2_3]; rfl
      have hEvalEq : plTriWeight t₁ w₁ a • P a + plTriWeight t₁ w₁ b • P b =
          plTriWeight t₂ w₂ a • P a + plTriWeight t₂ w₂ b • P b := by
        rw [hEval1, hEval2, heq]
      have hα_eq : plTriWeight t₁ w₁ a = plTriWeight t₂ w₂ a := by
        by_contra hne
        have hdiff_ne : plTriWeight t₁ w₁ a - plTriWeight t₂ w₂ a ≠ 0 := sub_ne_zero.mpr hne
        have hfx := congrArg Prod.fst hEvalEq
        have hfy := congrArg Prod.snd hEvalEq
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hfx hfy
        have hb1 : plTriWeight t₁ w₁ b = 1 - plTriWeight t₁ w₁ a := by linarith
        have hb2 : plTriWeight t₂ w₂ b = 1 - plTriWeight t₂ w₂ a := by linarith
        have hm1 : (plTriWeight t₁ w₁ a - plTriWeight t₂ w₂ a) * ((P a).1 - (P b).1) = 0 := by
          calc (plTriWeight t₁ w₁ a - plTriWeight t₂ w₂ a) * ((P a).1 - (P b).1)
              = (plTriWeight t₁ w₁ a * (P a).1 + (1 - plTriWeight t₁ w₁ a) * (P b).1) -
                (plTriWeight t₂ w₂ a * (P a).1 + (1 - plTriWeight t₂ w₂ a) * (P b).1) := by ring
            _ = 0 := by rw [← hb1, ← hb2, hfx, sub_self]
        have hm2 : (plTriWeight t₁ w₁ a - plTriWeight t₂ w₂ a) * ((P a).2 - (P b).2) = 0 := by
          calc (plTriWeight t₁ w₁ a - plTriWeight t₂ w₂ a) * ((P a).2 - (P b).2)
              = (plTriWeight t₁ w₁ a * (P a).2 + (1 - plTriWeight t₁ w₁ a) * (P b).2) -
                (plTriWeight t₂ w₂ a * (P a).2 + (1 - plTriWeight t₂ w₂ a) * (P b).2) := by ring
            _ = 0 := by rw [← hb1, ← hb2, hfy, sub_self]
        have hx0 : (P a).1 - (P b).1 = 0 := (mul_eq_zero.mp hm1).resolve_left hdiff_ne
        have hy0 : (P a).2 - (P b).2 = 0 := (mul_eq_zero.mp hm2).resolve_left hdiff_ne
        apply hPa_ne
        ext <;> linarith
      have hβ_eq : plTriWeight t₁ w₁ b = plTriWeight t₂ w₂ b := by linarith
      intro u
      by_cases hua : u = a
      · subst hua; exact hα_eq
      · by_cases hub : u = b
        · subst hub; exact hβ_eq
        · unfold plTriWeight
          rw [hSlotOut _ _ hsl1_1 u hua hub, hSlotOut _ _ hsl1_2 u hua hub, hSlotOut _ _ hsl1_3 u hua hub,
              hSlotOut _ _ hsl2_1 u hua hub, hSlotOut _ _ hsl2_2 u hua hub, hSlotOut _ _ hsl2_3 u hua hub]

  
  have hCosLB : ∀ δ : ℝ, 1 - δ ^ 2 / 2 ≤ Real.cos δ := by
    clear R hR hRing hTri hSame hSep
    intro δ
    have hdouble : Real.cos δ = Real.cos (δ / 2) ^ 2 - Real.sin (δ / 2) ^ 2 := by
      have hd : δ = δ / 2 - -(δ / 2) := by ring
      conv_lhs => rw [hd]
      rw [Real.cos_sub, Real.cos_neg, Real.sin_neg]
      ring
    have hsq : Real.sin (δ / 2) ^ 2 ≤ (δ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (δ / 2)), ← sq_abs (δ / 2)]
      nlinarith [@Real.abs_sin_le_abs (δ / 2), abs_nonneg (Real.sin (δ / 2))]
    linarith [Real.cos_sq_add_sin_sq (δ / 2)]

  have hP0_zero : hexPolarPoint R 0 0 = (0, 0) := by
    unfold hexPolarPoint
    rw [if_pos (Or.inl rfl)]

  have hRingRec : ∀ r : ℕ, 1 ≤ r → hexPolarRingStart (r + 1) = hexPolarRingStart r + 6 * r := by
    clear R hR hRing hTri hSame hSep hCosLB hP0_zero
    intro r hr
    have ⟨d, hd⟩ : ∃ d : ℕ, r = d + 1 := ⟨r - 1, by omega⟩
    subst hd
    unfold hexPolarRingStart
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring

  have hRingMono : ∀ a b : ℕ, a ≤ b → hexPolarRingStart a ≤ hexPolarRingStart b := by
    clear R hR hRing hTri hSame hSep hCosLB hP0_zero
    intro a b hab
    induction hab with
    | refl => exact le_refl _
    | @step k _ ih =>
        by_cases hk : k = 0
        · subst hk
          have h0 : hexPolarRingStart 0 = 0 := rfl
          have h1 : hexPolarRingStart 1 = 1 := rfl
          omega
        · rw [hRingRec k (by omega)]
          omega

  have hRingDecomp : ∀ k : ℕ, 1 ≤ k → ∀ u < hexPolarRingStart k,
      u = 0 ∨ ∃ r : ℕ, 1 ≤ r ∧ r < k ∧ ∃ q < 6 * r, u = hexPolarRingStart r + q := by
    clear R hR hRing hTri hSame hSep hCosLB hP0_zero hRingMono
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
        intro u hu
        by_cases hm : m = 0
        · subst hm
          change u < 1 at hu
          left; omega
        · rw [hRingRec m (by omega)] at hu
          by_cases hu_lt : u < hexPolarRingStart m
          · rcases ih (by omega) u hu_lt with rfl | ⟨r, hr1, hrm, q, hq, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨r, hr1, by omega, q, hq, rfl⟩
          · right
            refine ⟨m, by omega, by omega, u - hexPolarRingStart m, by omega, by omega⟩

  have hUnwrap : ∀ r : ℕ, 1 ≤ r → r ≤ R → ∀ n : ℕ,
      hexPolarPoint R 0 (hexPolarRingStart r + n % (6 * r)) =
        (((r : ℝ) / (R : ℝ)) * Real.cos (Real.pi * (n : ℝ) / (3 * (r : ℝ))),
         ((r : ℝ) / (R : ℝ)) * Real.sin (Real.pi * (n : ℝ) / (3 * (r : ℝ)))) := by
    clear hTri hSame hSep hCosLB hP0_zero hRingRec hRingMono hRingDecomp
    intro r hr1 hrR n
    set q := n % (6 * r)
    set d := n / (6 * r)
    have hq : q < 6 * r := Nat.mod_lt n (by omega)
    have hdiv : 6 * r * d + q = n := Nat.div_add_mod n (6 * r)
    have hdivR : (6 : ℝ) * (r : ℝ) * (d : ℝ) + (q : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
    have hang : Real.pi * (n : ℝ) / (3 * (r : ℝ)) =
        2 * Real.pi * (q : ℝ) / (6 * (r : ℝ)) + (d : ℝ) * (2 * Real.pi) := by
      rw [← hdivR]
      field_simp
      ring
    rw [hRing r hr1 hrR q hq, hang, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

  have hRingPt : ∀ r : ℕ, 1 ≤ r → r ≤ R → ∀ q < 6 * r,
      hexPolarPoint R 0 (hexPolarRingStart r + q) =
        (((r : ℝ) / (R : ℝ)) * Real.cos (Real.pi * (q : ℝ) / (3 * (r : ℝ))),
         ((r : ℝ) / (R : ℝ)) * Real.sin (Real.pi * (q : ℝ) / (3 * (r : ℝ)))) := by
    intro r hr1 hrR q hq
    have hmod : q % (6 * r) = q := Nat.mod_eq_of_lt hq
    simpa [hmod] using hUnwrap r hr1 hrR q

  have hNormSqRing : ∀ r : ℕ, 1 ≤ r → r ≤ R → ∀ q < 6 * r,
      (hexPolarPoint R 0 (hexPolarRingStart r + q)).1 ^ 2 +
      (hexPolarPoint R 0 (hexPolarRingStart r + q)).2 ^ 2 = ((r : ℝ) / (R : ℝ)) ^ 2 := by
    intro r hr1 hrR q hq
    rw [hRingPt r hr1 hrR q hq]
    dsimp only
    calc (((r : ℝ) / (R : ℝ)) * Real.cos (Real.pi * (q : ℝ) / (3 * (r : ℝ)))) ^ 2 +
         (((r : ℝ) / (R : ℝ)) * Real.sin (Real.pi * (q : ℝ) / (3 * (r : ℝ)))) ^ 2
        = ((r : ℝ) / (R : ℝ)) ^ 2 *
            (Real.cos (Real.pi * (q : ℝ) / (3 * (r : ℝ))) ^ 2 +
             Real.sin (Real.pi * (q : ℝ) / (3 * (r : ℝ))) ^ 2) := by ring
      _ = ((r : ℝ) / (R : ℝ)) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

  have hInj : ∀ u₁ < hexPolarRingStart (R + 1), ∀ u₂ < hexPolarRingStart (R + 1),
      hexPolarPoint R 0 u₁ = hexPolarPoint R 0 u₂ → u₁ = u₂ := by
    clear hRing hTri hSame hSep hCosLB hRingRec hRingMono hUnwrap
    intro u₁ hu₁ u₂ hu₂ heq
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hns_eq : (hexPolarPoint R 0 u₁).1 ^ 2 + (hexPolarPoint R 0 u₁).2 ^ 2 =
        (hexPolarPoint R 0 u₂).1 ^ 2 + (hexPolarPoint R 0 u₂).2 ^ 2 := by
      rw [heq]
    rcases hRingDecomp (R + 1) (by omega) u₁ hu₁ with rfl | ⟨r₁, hr1_lb, hr1_ub, q₁, hq₁, rfl⟩
    · rcases hRingDecomp (R + 1) (by omega) u₂ hu₂ with rfl | ⟨r₂, hr2_lb, hr2_ub, q₂, hq₂, rfl⟩
      · rfl
      · rw [hP0_zero, hNormSqRing r₂ hr2_lb (by omega) q₂ hq₂] at hns_eq
        have hr2_pos : (0 : ℝ) < (r₂ : ℝ) / (R : ℝ) := by
          have : (0 : ℝ) < (r₂ : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        nlinarith
    · rcases hRingDecomp (R + 1) (by omega) u₂ hu₂ with rfl | ⟨r₂, hr2_lb, hr2_ub, q₂, hq₂, rfl⟩
      · rw [hP0_zero, hNormSqRing r₁ hr1_lb (by omega) q₁ hq₁] at hns_eq
        have hr1_pos : (0 : ℝ) < (r₁ : ℝ) / (R : ℝ) := by
          have : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        nlinarith
      · rw [hNormSqRing r₁ hr1_lb (by omega) q₁ hq₁,
            hNormSqRing r₂ hr2_lb (by omega) q₂ hq₂] at hns_eq
        have hr1_nn : (0 : ℝ) ≤ (r₁ : ℝ) / (R : ℝ) := by positivity
        have hr2_nn : (0 : ℝ) ≤ (r₂ : ℝ) / (R : ℝ) := by positivity
        have hdiv_eq : (r₁ : ℝ) / (R : ℝ) = (r₂ : ℝ) / (R : ℝ) := by nlinarith
        have hr_cast_eq : (r₁ : ℝ) = (r₂ : ℝ) :=
          (div_left_inj' (ne_of_gt hR_pos)).mp hdiv_eq
        have hr_eq : r₁ = r₂ := Nat.cast_injective hr_cast_eq
        subst hr_eq
        have hp1 := hRingPt r₁ hr1_lb (by omega) q₁ hq₁
        have hp2 := hRingPt r₁ hr1_lb (by omega) q₂ hq₂
        rw [hp1, hp2] at heq
        have hfx := congrArg Prod.fst heq
        have hfy := congrArg Prod.snd heq
        dsimp only at hfx hfy
        set θ₁ := Real.pi * (q₁ : ℝ) / (3 * (r₁ : ℝ))
        set θ₂ := Real.pi * (q₂ : ℝ) / (3 * (r₁ : ℝ))
        have hr1_pos : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr (by omega)
        have hrho_pos : (0 : ℝ) < (r₁ : ℝ) / (R : ℝ) := div_pos hr1_pos hR_pos
        have hdot : ((r₁ : ℝ) / (R : ℝ)) * Real.cos (θ₂ - θ₁) = (r₁ : ℝ) / (R : ℝ) := by
          calc ((r₁ : ℝ) / (R : ℝ)) * Real.cos (θ₂ - θ₁)
              = (((r₁ : ℝ) / (R : ℝ)) * Real.cos θ₂) * Real.cos θ₁ +
                (((r₁ : ℝ) / (R : ℝ)) * Real.sin θ₂) * Real.sin θ₁ := by
                  rw [Real.cos_sub]; ring
            _ = (((r₁ : ℝ) / (R : ℝ)) * Real.cos θ₁) * Real.cos θ₁ +
                (((r₁ : ℝ) / (R : ℝ)) * Real.sin θ₁) * Real.sin θ₁ := by
                  rw [← hfx, ← hfy]
            _ = ((r₁ : ℝ) / (R : ℝ)) * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) := by ring
            _ = (r₁ : ℝ) / (R : ℝ) := by rw [Real.cos_sq_add_sin_sq, mul_one]
        have hcos1 : Real.cos (θ₂ - θ₁) = 1 := by
          have : ((r₁ : ℝ) / (R : ℝ)) * (Real.cos (θ₂ - θ₁) - 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h0 | h0 <;> linarith
        by_cases hq_eq : q₁ = q₂
        · rw [hq_eq]
        · exfalso
          set d : ℕ := if q₁ ≤ q₂ then q₂ - q₁ else q₁ - q₂
          have hd_lb : 1 ≤ d := by dsimp only [d]; split_ifs <;> omega
          have hd_ub : d < 6 * r₁ := by dsimp only [d]; split_ifs <;> omega
          set δ : ℝ := Real.pi * (d : ℝ) / (3 * (r₁ : ℝ))
          have hcos_δ : Real.cos δ = 1 := by
            by_cases hle : q₁ ≤ q₂
            · have hdR : (d : ℝ) = (q₂ : ℝ) - (q₁ : ℝ) := by
                dsimp only [d]; rw [if_pos hle]; exact Nat.cast_sub hle
              have hδ_eq : δ = θ₂ - θ₁ := by
                dsimp only [δ, θ₁, θ₂]; rw [hdR]; ring
              rw [hδ_eq, hcos1]
            · have hle' : q₂ ≤ q₁ := by omega
              have hdR : (d : ℝ) = (q₁ : ℝ) - (q₂ : ℝ) := by
                dsimp only [d]; rw [if_neg hle]; exact Nat.cast_sub hle'
              have hδ_eq : θ₂ - θ₁ = -δ := by
                dsimp only [δ, θ₁, θ₂]; rw [hdR]; ring
              rw [hδ_eq, Real.cos_neg] at hcos1
              exact hcos1
          have hδ_pos : 0 < δ := by
            have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
            positivity
          have hδ_lt_2pi : δ < 2 * Real.pi := by
            have hd_lt : (d : ℝ) < 6 * (r₁ : ℝ) := by exact_mod_cast hd_ub
            have h3r_pos : (0 : ℝ) < 3 * (r₁ : ℝ) := by positivity
            rw [div_lt_iff₀ h3r_pos]
            nlinarith [Real.pi_pos]
          by_cases hδ_le_pi : δ ≤ Real.pi
          · have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hδ_le_pi hδ_pos
            rw [Real.cos_zero] at hlt
            linarith
          · have h1 : 0 < 2 * Real.pi - δ := by linarith
            have h2 : 2 * Real.pi - δ ≤ Real.pi := by linarith
            have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) h2 h1
            rw [Real.cos_two_pi_sub, Real.cos_zero] at hlt
            linarith

  
  have hOuterSep : ∀ j₂ : ℕ, 2 ≤ j₂ → j₂ ≤ R → ∀ s₂ < 6, ∀ t₂ : ℕ × ℕ × ℕ,
      (let inV := fun k => hexPolarRingStart (j₂ - 1) + ((j₂ - 1) * s₂ + k) % (6 * (j₂ - 1))
       let outV := fun k => hexPolarRingStart j₂ + (j₂ * s₂ + k) % (6 * j₂)
       (∃ k < j₂, t₂ = (inV k, outV k, outV (k + 1))) ∨
       (∃ k < j₂ - 1, t₂ = (inV k, outV (k + 1), inV (k + 1)))) →
      ∃ (c : ℝ × ℝ) (L : ℝ) (a b : ℕ),
        (a = b ∨ hexPolarPoint R 0 a ≠ hexPolarPoint R 0 b) ∧
        (∀ u < hexPolarRingStart j₂,
          c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 ≤ L ∧
          (c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 = L → u = a ∨ u = b)) ∧
        (∀ v ∈ [t₂.1, t₂.2.1, t₂.2.2],
          L ≤ c.1 * (hexPolarPoint R 0 v).1 + c.2 * (hexPolarPoint R 0 v).2 ∧
          (c.1 * (hexPolarPoint R 0 v).1 + c.2 * (hexPolarPoint R 0 v).2 = L → v = a ∨ v = b)) := by
    clear hRing hTri hSame hSep hRingPt
    intro j₂ hj₂_lb hj₂_ub s₂ hs₂ t₂ ht₂
    dsimp only at ht₂
    set m : ℕ := j₂ - 1
    have hm_lb : 1 ≤ m := by omega
    have hm_ub : m ≤ R := by omega
    have hj₂_eq : j₂ = m + 1 := by omega
    have hj₂R_eq : (j₂ : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hj₂_eq
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj₂_pos : (0 : ℝ) < (j₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    set inV := fun k => hexPolarRingStart m + (m * s₂ + k) % (6 * m)
    set outV := fun k => hexPolarRingStart j₂ + (j₂ * s₂ + k) % (6 * j₂)
    have h_j2_le_R1 : hexPolarRingStart j₂ ≤ hexPolarRingStart (R + 1) :=
      hRingMono j₂ (R + 1) (by omega)
    rcases ht₂ with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · 
      have hk_le_m : k ≤ m := by omega
      set a := inV k
      set α₀ : ℝ := Real.pi * ((m * s₂ + k : ℕ) : ℝ) / (3 * (m : ℝ))
      set c : ℝ × ℝ := (Real.cos α₀, Real.sin α₀)
      set L : ℝ := (m : ℝ) / (R : ℝ)
      have hL_pos : 0 < L := div_pos hm_pos hR_pos
      have hc_unit : c.1 ^ 2 + c.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq α₀
      have hPa : hexPolarPoint R 0 a = (L * c.1, L * c.2) := hUnwrap m hm_lb hm_ub (m * s₂ + k)
      have ha_lt_j2 : a < hexPolarRingStart j₂ := by
        rw [hj₂_eq, hRingRec m hm_lb]
        have : (m * s₂ + k) % (6 * m) < 6 * m := Nat.mod_lt _ (by omega)
        dsimp only [a, inV]; omega
      refine ⟨c, L, a, a, Or.inl rfl, ?_, ?_⟩
      · intro u hu
        have hu_ns : (hexPolarPoint R 0 u).1 ^ 2 + (hexPolarPoint R 0 u).2 ^ 2 ≤ L ^ 2 := by
          rcases hRingDecomp j₂ (by omega) u hu with rfl | ⟨r, hr1, hrj, q, hq, rfl⟩
          · rw [hP0_zero]; dsimp only; nlinarith [sq_nonneg L]
          · rw [hNormSqRing r hr1 (by omega) q hq]
            have hr_le_m : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : r ≤ m)
            have hr_div_le : (r : ℝ) / (R : ℝ) ≤ L :=
              div_le_div_of_nonneg_right hr_le_m (le_of_lt hR_pos)
            have hr_nn : (0 : ℝ) ≤ (r : ℝ) / (R : ℝ) := by positivity
            nlinarith
        set p := hexPolarPoint R 0 u
        have h_sos : 2 * L * (L - (c.1 * p.1 + c.2 * p.2)) =
            (L ^ 2 - (p.1 ^ 2 + p.2 ^ 2)) + (p.1 - L * c.1) ^ 2 + (p.2 - L * c.2) ^ 2 := by
          calc 2 * L * (L - (c.1 * p.1 + c.2 * p.2))
              = (L ^ 2 - (p.1 ^ 2 + p.2 ^ 2)) + (p.1 - L * c.1) ^ 2 + (p.2 - L * c.2) ^ 2 +
                  L ^ 2 * (1 - (c.1 ^ 2 + c.2 ^ 2)) := by ring
            _ = (L ^ 2 - (p.1 ^ 2 + p.2 ^ 2)) + (p.1 - L * c.1) ^ 2 + (p.2 - L * c.2) ^ 2 := by
                  rw [hc_unit]; ring
        have h_le : c.1 * p.1 + c.2 * p.2 ≤ L := by
          nlinarith [sq_nonneg (p.1 - L * c.1), sq_nonneg (p.2 - L * c.2)]
        refine ⟨h_le, ?_⟩
        intro h_eq
        have hp_eq : p = hexPolarPoint R 0 a := by
          rw [hPa]
          have hx0 : (p.1 - L * c.1) ^ 2 ≤ 0 := by
            nlinarith [sq_nonneg (p.2 - L * c.2)]
          have hy0 : (p.2 - L * c.2) ^ 2 ≤ 0 := by
            nlinarith [sq_nonneg (p.1 - L * c.1)]
          ext <;> nlinarith [sq_nonneg (p.1 - L * c.1), sq_nonneg (p.2 - L * c.2)]
        exact Or.inl (hInj u (lt_of_lt_of_le hu h_j2_le_R1) a (lt_of_lt_of_le ha_lt_j2 h_j2_le_R1) hp_eq)
      · have hOutGt : ∀ r : ℕ, (r = k ∨ r = k + 1) →
            L < c.1 * (hexPolarPoint R 0 (outV r)).1 + c.2 * (hexPolarPoint R 0 (outV r)).2 := by
          intro r hr
          rw [hUnwrap j₂ (by omega) hj₂_ub (j₂ * s₂ + r)]
          dsimp only [c]
          set θ := Real.pi * ((j₂ * s₂ + r : ℕ) : ℝ) / (3 * (j₂ : ℝ))
          have hdot : Real.cos α₀ * (((j₂ : ℝ) / (R : ℝ)) * Real.cos θ) +
              Real.sin α₀ * (((j₂ : ℝ) / (R : ℝ)) * Real.sin θ) =
              ((j₂ : ℝ) / (R : ℝ)) * Real.cos (θ - α₀) := by
            rw [Real.cos_sub]; ring
          rw [hdot]
          have hdiff : θ - α₀ =
              Real.pi * ((m : ℝ) * (r : ℝ) - ((m : ℝ) + 1) * (k : ℝ)) /
                (3 * (j₂ : ℝ) * (m : ℝ)) := by
            dsimp only [θ, α₀]
            push_cast
            rw [hj₂R_eq]
            field_simp [ne_of_gt hm_pos, ne_of_gt hj₂_pos]
            ring
          have hkR_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hkR_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le_m
          have hnum_lb : -(m : ℝ) ≤ (m : ℝ) * (r : ℝ) - ((m : ℝ) + 1) * (k : ℝ) := by
            rcases hr with rfl | rfl <;> push_cast <;> nlinarith
          have hnum_ub : (m : ℝ) * (r : ℝ) - ((m : ℝ) + 1) * (k : ℝ) ≤ (m : ℝ) := by
            rcases hr with rfl | rfl <;> push_cast <;> nlinarith
          have hden_pos : (0 : ℝ) < 3 * (j₂ : ℝ) * (m : ℝ) := by positivity
          have hθ_lb : -(4 / (3 * (j₂ : ℝ))) < θ - α₀ := by
            rw [hdiff, lt_div_iff₀ hden_pos]
            have h1 : -(4 / (3 * (j₂ : ℝ))) * (3 * (j₂ : ℝ) * (m : ℝ)) = -4 * (m : ℝ) := by
              field_simp [ne_of_gt hj₂_pos]
            rw [h1]
            nlinarith [Real.pi_pos, Real.pi_lt_four]
          have hθ_ub : θ - α₀ < 4 / (3 * (j₂ : ℝ)) := by
            rw [hdiff, div_lt_iff₀ hden_pos]
            have h1 : (4 / (3 * (j₂ : ℝ))) * (3 * (j₂ : ℝ) * (m : ℝ)) = 4 * (m : ℝ) := by
              field_simp [ne_of_gt hj₂_pos]
            rw [h1]
            nlinarith [Real.pi_pos, Real.pi_lt_four]
          have hθ_sq : (θ - α₀) ^ 2 < (4 / (3 * (j₂ : ℝ))) ^ 2 := by nlinarith
          have hcos_lb1 := hCosLB (θ - α₀)
          have hj₂_ge2 : (2 : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hj₂_lb
          have hcos_gt : (m : ℝ) / (j₂ : ℝ) < Real.cos (θ - α₀) := by
            have h1 : (m : ℝ) / (j₂ : ℝ) = 1 - 1 / (j₂ : ℝ) := by
              rw [hj₂R_eq]; field_simp [ne_of_gt hj₂_pos]; ring
            have h2 : (4 / (3 * (j₂ : ℝ))) ^ 2 / 2 < 1 / (j₂ : ℝ) := by
              rw [div_lt_div_iff₀ (by positivity) hj₂_pos]
              have : (4 / (3 * (j₂ : ℝ))) ^ 2 * (j₂ : ℝ) = 16 / (9 * (j₂ : ℝ)) := by
                field_simp [ne_of_gt hj₂_pos]; ring
              rw [this, div_lt_iff₀ (by positivity)]
              linarith
            linarith
          have hmul : ((j₂ : ℝ) / (R : ℝ)) * ((m : ℝ) / (j₂ : ℝ)) <
              ((j₂ : ℝ) / (R : ℝ)) * Real.cos (θ - α₀) :=
            mul_lt_mul_of_pos_left hcos_gt (div_pos hj₂_pos hR_pos)
          have hL_eq : ((j₂ : ℝ) / (R : ℝ)) * ((m : ℝ) / (j₂ : ℝ)) = L := by
            dsimp only [L]; field_simp [ne_of_gt hj₂_pos, ne_of_gt hR_pos]
          linarith
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · refine ⟨?_, fun _ => Or.inl rfl⟩
          rw [hPa]
          dsimp only
          have : c.1 * (L * c.1) + c.2 * (L * c.2) = L * (c.1 ^ 2 + c.2 ^ 2) := by ring
          rw [this, hc_unit, mul_one]
        · have hgt := hOutGt k (Or.inl rfl)
          exact ⟨le_of_lt hgt, fun heq => False.elim (by linarith)⟩
        · have hgt := hOutGt (k + 1) (Or.inr rfl)
          exact ⟨le_of_lt hgt, fun heq => False.elim (by linarith)⟩
    · 
      set n₀ : ℕ := m * s₂ + k
      have hn₀_lt : n₀ < 6 * m := by
        dsimp only [n₀]; nlinarith
      set a := inV k
      set b := inV (k + 1)
      have ha_eq : a = hexPolarRingStart m + n₀ := by
        dsimp only [a, inV, n₀]
        rw [Nat.mod_eq_of_lt hn₀_lt]
      have hb_eq : b = hexPolarRingStart m + (n₀ + 1) % (6 * m) := by
        dsimp only [b, inV, n₀]
        have : m * s₂ + (k + 1) = m * s₂ + k + 1 := by omega
        rw [this]
      have ha_lt_j2 : a < hexPolarRingStart j₂ := by
        rw [hj₂_eq, hRingRec m hm_lb, ha_eq]; omega
      have hb_lt_j2 : b < hexPolarRingStart j₂ := by
        rw [hj₂_eq, hRingRec m hm_lb, hb_eq]
        have : (n₀ + 1) % (6 * m) < 6 * m := Nat.mod_lt _ (by omega)
        omega
      have hab_ne : a ≠ b := by
        rw [ha_eq, hb_eq]
        by_cases hwrap : n₀ + 1 < 6 * m
        · rw [Nat.mod_eq_of_lt hwrap]; omega
        · have hn1 : n₀ + 1 = 6 * m := by omega
          rw [hn1, Nat.mod_self]; omega
      have hPab_ne : hexPolarPoint R 0 a ≠ hexPolarPoint R 0 b := by
        intro hp_eq
        exact hab_ne (hInj a (lt_of_lt_of_le ha_lt_j2 h_j2_le_R1)
                           b (lt_of_lt_of_le hb_lt_j2 h_j2_le_R1) hp_eq)
      set β : ℝ := Real.pi * (2 * (n₀ : ℝ) + 1) / (6 * (m : ℝ))
      set c : ℝ × ℝ := (Real.cos β, Real.sin β)
      set L : ℝ := ((m : ℝ) / (R : ℝ)) * Real.cos (Real.pi / (6 * (m : ℝ)))
      have hc_unit : c.1 ^ 2 + c.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq β
      have hcos_pos : 0 < Real.cos (Real.pi / (6 * (m : ℝ))) := by
        apply Real.cos_pos_of_mem_Ioo
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lb
        constructor
        · have : 0 < Real.pi / (6 * (m : ℝ)) := by positivity
          linarith [Real.pi_pos]
        · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos]
      have hL_gt_inner : ((m : ℝ) - 1) / (R : ℝ) < L := by
        have h_ang_pos : 0 < Real.pi / (6 * (m : ℝ)) := by positivity
        have h_ang_lt : Real.pi / (6 * (m : ℝ)) < 2 / (3 * (m : ℝ)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_lt_four]
        have h_ang_sq : (Real.pi / (6 * (m : ℝ))) ^ 2 < (2 / (3 * (m : ℝ))) ^ 2 := by
          nlinarith [h_ang_pos, h_ang_lt]
        have hcos_lb1 := hCosLB (Real.pi / (6 * (m : ℝ)))
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lb
        have hcos_gt : ((m : ℝ) - 1) / (m : ℝ) < Real.cos (Real.pi / (6 * (m : ℝ))) := by
          have h1 : ((m : ℝ) - 1) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
            field_simp [ne_of_gt hm_pos]
          have h2 : (2 / (3 * (m : ℝ))) ^ 2 / 2 < 1 / (m : ℝ) := by
            rw [div_lt_div_iff₀ (by positivity) hm_pos]
            have : (2 / (3 * (m : ℝ))) ^ 2 * (m : ℝ) = 4 / (9 * (m : ℝ)) := by
              field_simp [ne_of_gt hm_pos]; ring
            rw [this, div_lt_iff₀ (by positivity)]
            linarith
          linarith
        have hmul := mul_lt_mul_of_pos_left hcos_gt (div_pos hm_pos hR_pos)
        have h_lhs : ((m : ℝ) / (R : ℝ)) * (((m : ℝ) - 1) / (m : ℝ)) = ((m : ℝ) - 1) / (R : ℝ) := by
          field_simp [ne_of_gt hm_pos, ne_of_gt hR_pos]
        linarith
      have hL_pos : 0 < L := mul_pos (div_pos hm_pos hR_pos) hcos_pos
      have hVal_a : c.1 * (hexPolarPoint R 0 a).1 + c.2 * (hexPolarPoint R 0 a).2 = L := by
        dsimp only [a, inV, c, L]
        rw [hUnwrap m hm_lb hm_ub (m * s₂ + k)]
        dsimp only
        have hdot : Real.cos β * (((m : ℝ) / (R : ℝ)) * Real.cos (Real.pi * ((m * s₂ + k : ℕ) : ℝ) / (3 * (m : ℝ)))) +
            Real.sin β * (((m : ℝ) / (R : ℝ)) * Real.sin (Real.pi * ((m * s₂ + k : ℕ) : ℝ) / (3 * (m : ℝ)))) =
            ((m : ℝ) / (R : ℝ)) * Real.cos (Real.pi * ((n₀ : ℕ) : ℝ) / (3 * (m : ℝ)) - β) := by
          dsimp only [n₀]; rw [Real.cos_sub]; ring
        rw [hdot]
        have hang : Real.pi * (n₀ : ℝ) / (3 * (m : ℝ)) - β = -(Real.pi / (6 * (m : ℝ))) := by
          dsimp only [β]; field_simp [ne_of_gt hm_pos]; ring
        rw [hang, Real.cos_neg]
      have hVal_b : c.1 * (hexPolarPoint R 0 b).1 + c.2 * (hexPolarPoint R 0 b).2 = L := by
        dsimp only [b, inV, c, L]
        rw [hUnwrap m hm_lb hm_ub (m * s₂ + (k + 1))]
        dsimp only
        have hn1_cast : ((m * s₂ + (k + 1) : ℕ) : ℝ) = (n₀ : ℝ) + 1 := by
          dsimp only [n₀]; push_cast; ring
        rw [hn1_cast]
        have hdot : Real.cos β * (((m : ℝ) / (R : ℝ)) * Real.cos (Real.pi * ((n₀ : ℝ) + 1) / (3 * (m : ℝ)))) +
            Real.sin β * (((m : ℝ) / (R : ℝ)) * Real.sin (Real.pi * ((n₀ : ℝ) + 1) / (3 * (m : ℝ)))) =
            ((m : ℝ) / (R : ℝ)) * Real.cos (Real.pi * ((n₀ : ℝ) + 1) / (3 * (m : ℝ)) - β) := by
          rw [Real.cos_sub]; ring
        rw [hdot]
        have hang : Real.pi * ((n₀ : ℝ) + 1) / (3 * (m : ℝ)) - β = Real.pi / (6 * (m : ℝ)) := by
          dsimp only [β]; field_simp [ne_of_gt hm_pos]; ring
        rw [hang]
      refine ⟨c, L, a, b, Or.inr hPab_ne, ?_, ?_⟩
      · intro u hu
        rw [hj₂_eq, hRingRec m hm_lb] at hu
        by_cases hu_m : u < hexPolarRingStart m
        · 
          have hm1_nn : (0 : ℝ) ≤ ((m : ℝ) - 1) / (R : ℝ) := by
            have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lb
            exact div_nonneg (by linarith) (le_of_lt hR_pos)
          have hu_ns_lt : (hexPolarPoint R 0 u).1 ^ 2 + (hexPolarPoint R 0 u).2 ^ 2 < L ^ 2 := by
            have hu_ns_le : (hexPolarPoint R 0 u).1 ^ 2 + (hexPolarPoint R 0 u).2 ^ 2 ≤
                (((m : ℝ) - 1) / (R : ℝ)) ^ 2 := by
              rcases hRingDecomp m hm_lb u hu_m with rfl | ⟨r, hr1, hrm, q, hq, rfl⟩
              · rw [hP0_zero]; dsimp only; nlinarith [sq_nonneg (((m : ℝ) - 1) / (R : ℝ))]
              · rw [hNormSqRing r hr1 (by omega) q hq]
                have hr_le : (r : ℝ) ≤ (m : ℝ) - 1 := by
                  have : r + 1 ≤ m := by omega
                  have hcast : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
                  linarith
                have hr_div : (r : ℝ) / (R : ℝ) ≤ ((m : ℝ) - 1) / (R : ℝ) :=
                  div_le_div_of_nonneg_right hr_le (le_of_lt hR_pos)
                have hr_nn : (0 : ℝ) ≤ (r : ℝ) / (R : ℝ) := by positivity
                nlinarith
            nlinarith
          set p := hexPolarPoint R 0 u
          have h_sos : 2 * L * (L - (c.1 * p.1 + c.2 * p.2)) =
              (L ^ 2 - (p.1 ^ 2 + p.2 ^ 2)) + (p.1 - L * c.1) ^ 2 + (p.2 - L * c.2) ^ 2 := by
            calc 2 * L * (L - (c.1 * p.1 + c.2 * p.2))
                = (L ^ 2 - (p.1 ^ 2 + p.2 ^ 2)) + (p.1 - L * c.1) ^ 2 + (p.2 - L * c.2) ^ 2 +
                    L ^ 2 * (1 - (c.1 ^ 2 + c.2 ^ 2)) := by ring
              _ = (L ^ 2 - (p.1 ^ 2 + p.2 ^ 2)) + (p.1 - L * c.1) ^ 2 + (p.2 - L * c.2) ^ 2 := by
                    rw [hc_unit]; ring
          have hlt : c.1 * p.1 + c.2 * p.2 < L := by
            nlinarith [sq_nonneg (p.1 - L * c.1), sq_nonneg (p.2 - L * c.2)]
          exact ⟨le_of_lt hlt, fun heq => False.elim (by linarith)⟩
        · 
          set q : ℕ := u - hexPolarRingStart m
          have hq_lt : q < 6 * m := by omega
          have hu_eq : u = hexPolarRingStart m + q := by omega
          by_cases hqa : q = n₀
          · have hua : u = a := by rw [hu_eq, hqa, ha_eq]
            rw [hua, hVal_a]
            exact ⟨le_refl L, fun _ => Or.inl rfl⟩
          · by_cases hqb : q = (n₀ + 1) % (6 * m)
            · have hub : u = b := by rw [hu_eq, hqb, hb_eq]
              rw [hub, hVal_b]
              exact ⟨le_refl L, fun _ => Or.inr rfl⟩
            · 
              rw [hu_eq]
              have hpt : hexPolarPoint R 0 (hexPolarRingStart m + q) =
                  (((m : ℝ) / (R : ℝ)) * Real.cos (Real.pi * (q : ℝ) / (3 * (m : ℝ))),
                   ((m : ℝ) / (R : ℝ)) * Real.sin (Real.pi * (q : ℝ) / (3 * (m : ℝ)))) := by
                have hmod : q % (6 * m) = q := Nat.mod_eq_of_lt hq_lt
                simpa [hmod] using hUnwrap m hm_lb hm_ub q
              rw [hpt]
              dsimp only [c]
              have hdot : Real.cos β * (((m : ℝ) / (R : ℝ)) * Real.cos (Real.pi * (q : ℝ) / (3 * (m : ℝ)))) +
                  Real.sin β * (((m : ℝ) / (R : ℝ)) * Real.sin (Real.pi * (q : ℝ) / (3 * (m : ℝ)))) =
                  ((m : ℝ) / (R : ℝ)) * Real.cos (Real.pi * (q : ℝ) / (3 * (m : ℝ)) - β) := by
                rw [Real.cos_sub]; ring
              rw [hdot]
              set A : ℕ := if n₀ < q then 2 * (q - n₀) - 1 else 2 * (n₀ - q) + 1
              have hA_bounds : 3 ≤ A ∧ A ≤ 12 * m - 3 := by
                dsimp only [A]
                split_ifs with hnq
                · have hmod_eq : (n₀ + 1) % (6 * m) = n₀ + 1 := Nat.mod_eq_of_lt (by omega)
                  rw [hmod_eq] at hqb
                  omega
                · by_cases hwrap : n₀ + 1 = 6 * m
                  · rw [hwrap, Nat.mod_self] at hqb
                    omega
                  · omega
              have hcos_eq : Real.cos (Real.pi * (q : ℝ) / (3 * (m : ℝ)) - β) =
                  Real.cos (Real.pi * (A : ℝ) / (6 * (m : ℝ))) := by
                by_cases hnq : n₀ < q
                · have hAR : (A : ℝ) = 2 * (q : ℝ) - 2 * (n₀ : ℝ) - 1 := by
                    have hsub1 : 1 ≤ 2 * (q - n₀) := by omega
                    have hle : n₀ ≤ q := by omega
                    dsimp only [A]
                    rw [if_pos hnq, Nat.cast_sub hsub1, Nat.cast_mul, Nat.cast_sub hle]
                    norm_num; ring
                  have hang : Real.pi * (q : ℝ) / (3 * (m : ℝ)) - β =
                      Real.pi * (A : ℝ) / (6 * (m : ℝ)) := by
                    dsimp only [β]; rw [hAR]; field_simp [ne_of_gt hm_pos]; ring
                  rw [hang]
                · have hle : q ≤ n₀ := by omega
                  have hAR : (A : ℝ) = 2 * (n₀ : ℝ) - 2 * (q : ℝ) + 1 := by
                    dsimp only [A]
                    rw [if_neg hnq]
                    push_cast [Nat.cast_sub hle]
                    ring
                  have hang : Real.pi * (q : ℝ) / (3 * (m : ℝ)) - β =
                      -(Real.pi * (A : ℝ) / (6 * (m : ℝ))) := by
                    dsimp only [β]; rw [hAR]; field_simp [ne_of_gt hm_pos]; ring
                  rw [hang, Real.cos_neg]
              rw [hcos_eq]
              have hcos_lt : Real.cos (Real.pi * (A : ℝ) / (6 * (m : ℝ))) <
                  Real.cos (Real.pi / (6 * (m : ℝ))) := by
                by_cases hA_le : A ≤ 6 * m
                · apply Real.cos_lt_cos_of_nonneg_of_le_pi
                  · positivity
                  · have hAR_le : (A : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast hA_le
                    rw [div_le_iff₀ (by positivity)]
                    nlinarith [Real.pi_pos]
                  · have hAR_gt : (1 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 1 < A)
                    apply div_lt_div_of_pos_right _ (by positivity)
                    nlinarith [Real.pi_pos, hAR_gt]
                · set B : ℕ := 12 * m - A
                  have hB_lb : 3 ≤ B := by omega
                  have hB_ub : B ≤ 6 * m := by omega
                  have hAB : (A : ℝ) = 12 * (m : ℝ) - (B : ℝ) := by
                    have hle12 : A ≤ 12 * m := by omega
                    dsimp only [B]
                    rw [Nat.cast_sub hle12]
                    push_cast; ring
                  have h2pi : Real.pi * (A : ℝ) / (6 * (m : ℝ)) =
                      2 * Real.pi - Real.pi * (B : ℝ) / (6 * (m : ℝ)) := by
                    rw [hAB]; field_simp [ne_of_gt hm_pos]; ring
                  rw [h2pi, Real.cos_two_pi_sub]
                  apply Real.cos_lt_cos_of_nonneg_of_le_pi
                  · positivity
                  · have hBR_le : (B : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast hB_ub
                    rw [div_le_iff₀ (by positivity)]
                    nlinarith [Real.pi_pos]
                  · have hBR_gt : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
                    apply div_lt_div_of_pos_right _ (by positivity)
                    nlinarith [Real.pi_pos, hBR_gt]
              have hlt : ((m : ℝ) / (R : ℝ)) * Real.cos (Real.pi * (A : ℝ) / (6 * (m : ℝ))) < L :=
                mul_lt_mul_of_pos_left hcos_lt (div_pos hm_pos hR_pos)
              exact ⟨le_of_lt hlt, fun heq => False.elim (by linarith)⟩
      · 
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · rw [hVal_a]; exact ⟨le_refl L, fun _ => Or.inl rfl⟩
        · 
          rw [hUnwrap j₂ (by omega) hj₂_ub (j₂ * s₂ + (k + 1))]
          dsimp only [c]
          set θ_d := Real.pi * ((j₂ * s₂ + (k + 1) : ℕ) : ℝ) / (3 * (j₂ : ℝ))
          have hdot : Real.cos β * (((j₂ : ℝ) / (R : ℝ)) * Real.cos θ_d) +
              Real.sin β * (((j₂ : ℝ) / (R : ℝ)) * Real.sin θ_d) =
              ((j₂ : ℝ) / (R : ℝ)) * Real.cos (θ_d - β) := by
            rw [Real.cos_sub]; ring
          rw [hdot]
          have hdiff : θ_d - β =
              Real.pi * ((m : ℝ) - 1 - 2 * (k : ℝ)) / (6 * (j₂ : ℝ) * (m : ℝ)) := by
            dsimp only [θ_d, β, n₀]
            push_cast
            rw [hj₂R_eq]
            field_simp [ne_of_gt hm_pos, ne_of_gt hj₂_pos]
            ring
          have hkR_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hkR_lt : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ m)
          have hden_pos : (0 : ℝ) < 6 * (j₂ : ℝ) * (m : ℝ) := by positivity
          have h_abs_lt : |θ_d - β| < Real.pi / (6 * (m : ℝ)) := by
            rw [abs_lt]
            constructor
            · rw [hdiff, lt_div_iff₀ hden_pos]
              have h1 : -(Real.pi / (6 * (m : ℝ))) * (6 * (j₂ : ℝ) * (m : ℝ)) =
                  -Real.pi * (j₂ : ℝ) := by
                field_simp [ne_of_gt hm_pos]
              rw [h1, hj₂R_eq]
              nlinarith [Real.pi_pos]
            · rw [hdiff, div_lt_iff₀ hden_pos]
              have h1 : (Real.pi / (6 * (m : ℝ))) * (6 * (j₂ : ℝ) * (m : ℝ)) =
                  Real.pi * (j₂ : ℝ) := by
                field_simp [ne_of_gt hm_pos]
              rw [h1, hj₂R_eq]
              nlinarith [Real.pi_pos]
          have h_le_pi : Real.pi / (6 * (m : ℝ)) ≤ Real.pi := by
            rw [div_le_iff₀ (by positivity)]
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lb
            nlinarith [Real.pi_pos]
          have hcos_gt : Real.cos (Real.pi / (6 * (m : ℝ))) < Real.cos (θ_d - β) := by
            have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) h_le_pi h_abs_lt
            rwa [Real.cos_abs] at hlt
          have hlt_L : L < ((j₂ : ℝ) / (R : ℝ)) * Real.cos (θ_d - β) := by
            have hj_gt_m : (m : ℝ) / (R : ℝ) < (j₂ : ℝ) / (R : ℝ) := by
              rw [hj₂R_eq]; exact div_lt_div_of_pos_right (by linarith) hR_pos
            have h1 : ((m : ℝ) / (R : ℝ)) * Real.cos (Real.pi / (6 * (m : ℝ))) <
                ((j₂ : ℝ) / (R : ℝ)) * Real.cos (Real.pi / (6 * (m : ℝ))) :=
              mul_lt_mul_of_pos_right hj_gt_m hcos_pos
            have h2 : ((j₂ : ℝ) / (R : ℝ)) * Real.cos (Real.pi / (6 * (m : ℝ))) <
                ((j₂ : ℝ) / (R : ℝ)) * Real.cos (θ_d - β) :=
              mul_lt_mul_of_pos_left hcos_gt (div_pos hj₂_pos hR_pos)
            dsimp only [L]
            linarith
          exact ⟨le_of_lt hlt_L, fun heq => False.elim (by linarith)⟩
        · rw [hVal_b]; exact ⟨le_refl L, fun _ => Or.inr rfl⟩

  
  have hSectorSep : ∀ j : ℕ, 1 ≤ j → j ≤ R → ∀ s₁ < 6, ∀ s₂ < 6, s₁ ≠ s₂ →
      ∃ (c : ℝ × ℝ) (L : ℝ) (a b : ℕ),
        (a = b ∨ hexPolarPoint R 0 a ≠ hexPolarPoint R 0 b) ∧
        (∀ m : ℕ, (m = j - 1 ∨ m = j) → ∀ r ≤ m,
          let u := if m = 0 then 0 else hexPolarRingStart m + (m * s₁ + r) % (6 * m)
          c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 ≤ L ∧
          (c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 = L → u = a ∨ u = b)) ∧
        (∀ m : ℕ, (m = j - 1 ∨ m = j) → ∀ r ≤ m,
          let v := if m = 0 then 0 else hexPolarRingStart m + (m * s₂ + r) % (6 * m)
          L ≤ c.1 * (hexPolarPoint R 0 v).1 + c.2 * (hexPolarPoint R 0 v).2 ∧
          (c.1 * (hexPolarPoint R 0 v).1 + c.2 * (hexPolarPoint R 0 v).2 = L → v = a ∨ v = b)) := by
    clear hRing hTri hSame hSep hCosLB hRingRec hRingMono hRingDecomp hRingPt hNormSqRing hInj hOuterSep
    intro j hj_lb hj_ub
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    set vGrid : ℕ → ℕ → ℕ := fun m n =>
      if m = 0 then 0 else hexPolarRingStart m + n % (6 * m)
    
    have hSector12 : ∀ s₁ < 6, ∀ s₂ < 6,
        ((s₂ + 6 - s₁) % 6 = 1 ∨ (s₂ + 6 - s₁) % 6 = 2) →
        ∃ (c : ℝ × ℝ) (L : ℝ) (a b : ℕ),
          (a = b ∨ hexPolarPoint R 0 a ≠ hexPolarPoint R 0 b) ∧
          (∀ m : ℕ, (m = j - 1 ∨ m = j) → ∀ r ≤ m,
            let u := vGrid m (m * s₁ + r)
            c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 ≤ L ∧
            (c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 = L → u = a ∨ u = b)) ∧
          (∀ m : ℕ, (m = j - 1 ∨ m = j) → ∀ r ≤ m,
            let v := vGrid m (m * s₂ + r)
            L ≤ c.1 * (hexPolarPoint R 0 v).1 + c.2 * (hexPolarPoint R 0 v).2 ∧
            (c.1 * (hexPolarPoint R 0 v).1 + c.2 * (hexPolarPoint R 0 v).2 = L → v = a ∨ v = b)) := by
      intro s₁ hs₁ s₂ hs₂ hds
      set ψ : ℝ := Real.pi * ((s₁ : ℝ) + 1) / 3
      set c : ℝ × ℝ := (-Real.sin ψ, Real.cos ψ)
      set a : ℕ := vGrid (j - 1) ((j - 1) * (s₁ + 1))
      set b : ℕ := vGrid j (j * (s₁ + 1))
      have hPab_ne : hexPolarPoint R 0 a ≠ hexPolarPoint R 0 b := by
        intro hp_eq
        have hns_eq : (hexPolarPoint R 0 a).1 ^ 2 + (hexPolarPoint R 0 a).2 ^ 2 =
            (hexPolarPoint R 0 b).1 ^ 2 + (hexPolarPoint R 0 b).2 ^ 2 := by
          rw [hp_eq]
        have hns_b : (hexPolarPoint R 0 b).1 ^ 2 + (hexPolarPoint R 0 b).2 ^ 2 =
            ((j : ℝ) / (R : ℝ)) ^ 2 := by
          have hb_unw : hexPolarPoint R 0 b =
              (((j : ℝ) / (R : ℝ)) * Real.cos (Real.pi * ((j * (s₁ + 1) : ℕ) : ℝ) / (3 * (j : ℝ))),
               ((j : ℝ) / (R : ℝ)) * Real.sin (Real.pi * ((j * (s₁ + 1) : ℕ) : ℝ) / (3 * (j : ℝ)))) := by
            dsimp only [b, vGrid]
            rw [if_neg (by omega : j ≠ 0)]
            exact hUnwrap j hj_lb hj_ub (j * (s₁ + 1))
          rw [hb_unw]; dsimp only
          calc (((j : ℝ) / (R : ℝ)) * Real.cos _) ^ 2 + (((j : ℝ) / (R : ℝ)) * Real.sin _) ^ 2
              = ((j : ℝ) / (R : ℝ)) ^ 2 * (Real.cos _ ^ 2 + Real.sin _ ^ 2) := by ring
            _ = ((j : ℝ) / (R : ℝ)) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        have hns_a : (hexPolarPoint R 0 a).1 ^ 2 + (hexPolarPoint R 0 a).2 ^ 2 =
            (((j - 1 : ℕ) : ℝ) / (R : ℝ)) ^ 2 := by
          by_cases hj1 : j = 1
          · have ha0 : a = 0 := by dsimp only [a, vGrid]; rw [hj1]; simp
            rw [ha0, hP0_zero, hj1]; norm_num
          · have ha_unw : hexPolarPoint R 0 a =
                ((((j - 1 : ℕ) : ℝ) / (R : ℝ)) * Real.cos (Real.pi * (((j - 1) * (s₁ + 1) : ℕ) : ℝ) / (3 * ((j - 1 : ℕ) : ℝ))),
                 (((j - 1 : ℕ) : ℝ) / (R : ℝ)) * Real.sin (Real.pi * (((j - 1) * (s₁ + 1) : ℕ) : ℝ) / (3 * ((j - 1 : ℕ) : ℝ)))) := by
              dsimp only [a, vGrid]
              rw [if_neg (by omega : j - 1 ≠ 0)]
              exact hUnwrap (j - 1) (by omega) (by omega) ((j - 1) * (s₁ + 1))
            rw [ha_unw]; dsimp only
            calc ((((j - 1 : ℕ) : ℝ) / (R : ℝ)) * Real.cos _) ^ 2 +
                 ((((j - 1 : ℕ) : ℝ) / (R : ℝ)) * Real.sin _) ^ 2
                = (((j - 1 : ℕ) : ℝ) / (R : ℝ)) ^ 2 * (Real.cos _ ^ 2 + Real.sin _ ^ 2) := by ring
              _ = (((j - 1 : ℕ) : ℝ) / (R : ℝ)) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [hns_a, hns_b] at hns_eq
        have hlt_nat : j - 1 < j := by omega
        have hlt_real : ((j - 1 : ℕ) : ℝ) / (R : ℝ) < (j : ℝ) / (R : ℝ) :=
          div_lt_div_of_pos_right (by exact_mod_cast hlt_nat) hR_pos
        have hnn : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) / (R : ℝ) := by positivity
        nlinarith
      refine ⟨c, 0, a, b, Or.inr hPab_ne, ?_, ?_⟩
      · 
        intro m hm r hr
        dsimp only
        by_cases hm0 : m = 0
        · have hj1 : j - 1 = 0 := by omega
          have ha0 : a = 0 := by dsimp only [a, vGrid]; rw [hj1]; simp
          have hu0 : vGrid m (m * s₁ + r) = 0 := by dsimp only [vGrid]; rw [if_pos hm0]
          rw [hu0, hP0_zero]
          dsimp only
          rw [mul_zero, mul_zero, add_zero]
          exact ⟨le_refl 0, fun _ => Or.inl ha0.symm⟩
        · have hm_lb : 1 ≤ m := by omega
          have hm_ub : m ≤ R := by omega
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_lb
          have hu_eq : vGrid m (m * s₁ + r) = hexPolarRingStart m + (m * s₁ + r) % (6 * m) := by
            dsimp only [vGrid]; rw [if_neg hm0]
          rw [hu_eq, hUnwrap m hm_lb hm_ub (m * s₁ + r)]
          dsimp only [c]
          set θ := Real.pi * ((m * s₁ + r : ℕ) : ℝ) / (3 * (m : ℝ))
          have hdot : -Real.sin ψ * (((m : ℝ) / (R : ℝ)) * Real.cos θ) +
              Real.cos ψ * (((m : ℝ) / (R : ℝ)) * Real.sin θ) =
              ((m : ℝ) / (R : ℝ)) * Real.sin (θ - ψ) := by
            rw [Real.sin_sub]; ring
          rw [hdot]
          have hdiff : θ - ψ = -(Real.pi * ((m : ℝ) - (r : ℝ)) / (3 * (m : ℝ))) := by
            dsimp only [θ, ψ]; push_cast; field_simp [ne_of_gt hm_pos]; ring
          by_cases hrm : r = m
          · subst hrm
            rw [hdiff]
            have : -(Real.pi * ((r : ℝ) - (r : ℝ)) / (3 * (r : ℝ))) = 0 := by ring
            rw [this, Real.sin_zero, mul_zero]
            refine ⟨le_refl 0, fun _ => ?_⟩
            have hms : r * s₁ + r = r * (s₁ + 1) := by ring
            rcases hm with hr_eq | hr_eq
            · left
              dsimp only [a, vGrid]
              rw [← hr_eq, if_neg hm0, hms]
            · right
              dsimp only [b, vGrid]
              rw [← hr_eq, if_neg hm0, hms]
          · have hr_lt : (r : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : r < m)
            have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
            have hsin_neg : Real.sin (θ - ψ) < 0 := by
              rw [hdiff]
              apply Real.sin_neg_of_neg_of_neg_pi_lt
              · have : 0 < Real.pi * ((m : ℝ) - (r : ℝ)) / (3 * (m : ℝ)) := by
                  exact div_pos (mul_pos Real.pi_pos (by linarith)) (by positivity)
                linarith
              · have : Real.pi * ((m : ℝ) - (r : ℝ)) / (3 * (m : ℝ)) < Real.pi := by
                  rw [div_lt_iff₀ (by positivity)]
                  nlinarith [Real.pi_pos]
                linarith
            have hlt : ((m : ℝ) / (R : ℝ)) * Real.sin (θ - ψ) < 0 :=
              mul_neg_of_pos_of_neg (div_pos hm_pos hR_pos) hsin_neg
            exact ⟨le_of_lt hlt, fun heq => False.elim (by linarith)⟩
      · 
        intro m hm r hr
        dsimp only
        by_cases hm0 : m = 0
        · have hj1 : j - 1 = 0 := by omega
          have ha0 : a = 0 := by dsimp only [a, vGrid]; rw [hj1]; simp
          have hv0 : vGrid m (m * s₂ + r) = 0 := by dsimp only [vGrid]; rw [if_pos hm0]
          rw [hv0, hP0_zero]
          dsimp only
          rw [mul_zero, mul_zero, add_zero]
          exact ⟨le_refl 0, fun _ => Or.inl ha0.symm⟩
        · have hm_lb : 1 ≤ m := by omega
          have hm_ub : m ≤ R := by omega
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_lb
          have hv_eq : vGrid m (m * s₂ + r) = hexPolarRingStart m + (m * s₂ + r) % (6 * m) := by
            dsimp only [vGrid]; rw [if_neg hm0]
          rw [hv_eq, hUnwrap m hm_lb hm_ub (m * s₂ + r)]
          dsimp only [c]
          set θ := Real.pi * ((m * s₂ + r : ℕ) : ℝ) / (3 * (m : ℝ))
          have hdot : -Real.sin ψ * (((m : ℝ) / (R : ℝ)) * Real.cos θ) +
              Real.cos ψ * (((m : ℝ) / (R : ℝ)) * Real.sin θ) =
              ((m : ℝ) / (R : ℝ)) * Real.sin (θ - ψ) := by
            rw [Real.sin_sub]; ring
          rw [hdot]
          rcases hds with hds1 | hds2
          · 
            have hs_cases : s₂ = s₁ + 1 ∨ (s₁ = 5 ∧ s₂ = 0) := by omega
            have hsin_eq : Real.sin (θ - ψ) = Real.sin (Real.pi * (r : ℝ) / (3 * (m : ℝ))) := by
              rcases hs_cases with rfl | ⟨rfl, rfl⟩
              · have : θ - ψ = Real.pi * (r : ℝ) / (3 * (m : ℝ)) := by
                  dsimp only [θ, ψ]; push_cast; field_simp [ne_of_gt hm_pos]; ring
                rw [this]
              · have : θ - ψ = Real.pi * (r : ℝ) / (3 * (m : ℝ)) - 2 * Real.pi := by
                  dsimp only [θ, ψ]; push_cast; field_simp [ne_of_gt hm_pos]; ring
                rw [this, Real.sin_sub_two_pi]
            rw [hsin_eq]
            by_cases hr0 : r = 0
            · subst hr0
              simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, add_zero]
              refine ⟨le_refl 0, fun _ => ?_⟩
              have hmod_match : (m * s₂) % (6 * m) = (m * (s₁ + 1)) % (6 * m) := by
                rcases hs_cases with rfl | ⟨rfl, rfl⟩
                · rfl
                · simp only [Nat.mul_zero, Nat.zero_mod]
                  rw [show m * (5 + 1) = 6 * m by ring, Nat.mod_self]
              rcases hm with hm_eq | hm_eq
              · left
                dsimp only [a, vGrid]
                rw [← hm_eq, if_neg hm0, hmod_match]
              · right
                dsimp only [b, vGrid]
                rw [← hm_eq, if_neg hm0, hmod_match]
            · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
              have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr
              have hsin_pos : 0 < Real.sin (Real.pi * (r : ℝ) / (3 * (m : ℝ))) := by
                apply Real.sin_pos_of_mem_Ioo
                constructor
                · positivity
                · rw [div_lt_iff₀ (by positivity)]
                  nlinarith [Real.pi_pos]
              have hgt : 0 < ((m : ℝ) / (R : ℝ)) * Real.sin (Real.pi * (r : ℝ) / (3 * (m : ℝ))) :=
                mul_pos (div_pos hm_pos hR_pos) hsin_pos
              exact ⟨le_of_lt hgt, fun heq => False.elim (by linarith)⟩
          · 
            have hs_cases : s₂ = s₁ + 2 ∨ s₁ = s₂ + 4 := by omega
            have hsin_eq : Real.sin (θ - ψ) =
                Real.sin (Real.pi / 3 + Real.pi * (r : ℝ) / (3 * (m : ℝ))) := by
              rcases hs_cases with rfl | rfl
              · have : θ - ψ = Real.pi / 3 + Real.pi * (r : ℝ) / (3 * (m : ℝ)) := by
                  dsimp only [θ, ψ]; push_cast; field_simp [ne_of_gt hm_pos]; ring
                rw [this]
              · have : θ - ψ = (Real.pi / 3 + Real.pi * (r : ℝ) / (3 * (m : ℝ))) - 2 * Real.pi := by
                  dsimp only [θ, ψ]; push_cast; field_simp [ne_of_gt hm_pos]; ring
                rw [this, Real.sin_sub_two_pi]
            rw [hsin_eq]
            have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
            have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr
            have hsin_pos : 0 < Real.sin (Real.pi / 3 + Real.pi * (r : ℝ) / (3 * (m : ℝ))) := by
              apply Real.sin_pos_of_mem_Ioo
              constructor
              · have : 0 ≤ Real.pi * (r : ℝ) / (3 * (m : ℝ)) := by positivity
                linarith [Real.pi_pos]
              · have : Real.pi * (r : ℝ) / (3 * (m : ℝ)) ≤ Real.pi / 3 := by
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith [Real.pi_pos]
                linarith [Real.pi_pos]
            have hgt : 0 < ((m : ℝ) / (R : ℝ)) *
                Real.sin (Real.pi / 3 + Real.pi * (r : ℝ) / (3 * (m : ℝ))) :=
              mul_pos (div_pos hm_pos hR_pos) hsin_pos
            exact ⟨le_of_lt hgt, fun heq => False.elim (by linarith)⟩
    intro s₁ hs₁ s₂ hs₂ hs_ne
    have hds_all : (s₂ + 6 - s₁) % 6 = 1 ∨ (s₂ + 6 - s₁) % 6 = 2 ∨
        (s₂ + 6 - s₁) % 6 = 3 ∨ (s₂ + 6 - s₁) % 6 = 4 ∨ (s₂ + 6 - s₁) % 6 = 5 := by
      omega
    rcases hds_all with h1 | h2 | h3 | h4 | h5
    · exact hSector12 s₁ hs₁ s₂ hs₂ (Or.inl h1)
    · exact hSector12 s₁ hs₁ s₂ hs₂ (Or.inr h2)
    · 
      have hs_opp : s₂ = s₁ + 3 ∨ s₁ = s₂ + 3 := by omega
      set μ : ℝ := Real.pi * (2 * (s₁ : ℝ) + 1) / 6
      set c : ℝ × ℝ := (-Real.cos μ, -Real.sin μ)
      refine ⟨c, 0, 0, 0, Or.inl rfl, ?_, ?_⟩
      · intro m hm r hr
        dsimp only
        by_cases hm0 : m = 0
        · rw [if_pos hm0, hP0_zero]
          dsimp only; rw [mul_zero, mul_zero, add_zero]
          exact ⟨le_refl 0, fun _ => Or.inl rfl⟩
        · rw [if_neg hm0]
          have hm_lb : 1 ≤ m := by omega
          have hm_ub : m ≤ R := by omega
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_lb
          rw [hUnwrap m hm_lb hm_ub (m * s₁ + r)]
          dsimp only [c]
          set δ := Real.pi * (2 * (r : ℝ) - (m : ℝ)) / (6 * (m : ℝ))
          have hdot : -Real.cos μ * (((m : ℝ) / (R : ℝ)) * Real.cos (Real.pi * ((m * s₁ + r : ℕ) : ℝ) / (3 * (m : ℝ)))) +
              -Real.sin μ * (((m : ℝ) / (R : ℝ)) * Real.sin (Real.pi * ((m * s₁ + r : ℕ) : ℝ) / (3 * (m : ℝ)))) =
              -((m : ℝ) / (R : ℝ)) * Real.cos (Real.pi * ((m * s₁ + r : ℕ) : ℝ) / (3 * (m : ℝ)) - μ) := by
            rw [Real.cos_sub]; ring
          rw [hdot]
          have hang : Real.pi * ((m * s₁ + r : ℕ) : ℝ) / (3 * (m : ℝ)) - μ = δ := by
            dsimp only [μ, δ]; push_cast; field_simp [ne_of_gt hm_pos]; ring
          rw [hang]
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr
          have hcos_pos : 0 < Real.cos δ := by
            apply Real.cos_pos_of_mem_Ioo
            constructor
            · dsimp only [δ]
              rw [← neg_div, div_lt_div_iff₀ (by positivity) (by positivity)]
              nlinarith [Real.pi_pos, hr_nn, hm_pos]
            · dsimp only [δ]
              rw [div_lt_div_iff₀ (by positivity) (by positivity)]
              nlinarith [Real.pi_pos, hr_le, hm_pos]
          have hlt : -((m : ℝ) / (R : ℝ)) * Real.cos δ < 0 := by
            have : 0 < ((m : ℝ) / (R : ℝ)) * Real.cos δ := mul_pos (div_pos hm_pos hR_pos) hcos_pos
            linarith
          exact ⟨le_of_lt hlt, fun heq => False.elim (by linarith)⟩
      · intro m hm r hr
        dsimp only
        by_cases hm0 : m = 0
        · rw [if_pos hm0, hP0_zero]
          dsimp only; rw [mul_zero, mul_zero, add_zero]
          exact ⟨le_refl 0, fun _ => Or.inl rfl⟩
        · rw [if_neg hm0]
          have hm_lb : 1 ≤ m := by omega
          have hm_ub : m ≤ R := by omega
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_lb
          rw [hUnwrap m hm_lb hm_ub (m * s₂ + r)]
          dsimp only [c]
          set δ := Real.pi * (2 * (r : ℝ) - (m : ℝ)) / (6 * (m : ℝ))
          have hdot : -Real.cos μ * (((m : ℝ) / (R : ℝ)) * Real.cos (Real.pi * ((m * s₂ + r : ℕ) : ℝ) / (3 * (m : ℝ)))) +
              -Real.sin μ * (((m : ℝ) / (R : ℝ)) * Real.sin (Real.pi * ((m * s₂ + r : ℕ) : ℝ) / (3 * (m : ℝ)))) =
              -((m : ℝ) / (R : ℝ)) * Real.cos (Real.pi * ((m * s₂ + r : ℕ) : ℝ) / (3 * (m : ℝ)) - μ) := by
            rw [Real.cos_sub]; ring
          rw [hdot]
          have hcos_neg : Real.cos (Real.pi * ((m * s₂ + r : ℕ) : ℝ) / (3 * (m : ℝ)) - μ) =
              -Real.cos δ := by
            rcases hs_opp with rfl | rfl
            · have : Real.pi * ((m * (s₁ + 3) + r : ℕ) : ℝ) / (3 * (m : ℝ)) - μ = δ + Real.pi := by
                dsimp only [μ, δ]; push_cast; field_simp [ne_of_gt hm_pos]; ring
              rw [this, Real.cos_add_pi]
            · have : Real.pi * ((m * s₂ + r : ℕ) : ℝ) / (3 * (m : ℝ)) - μ = δ - Real.pi := by
                dsimp only [μ, δ]; push_cast; field_simp [ne_of_gt hm_pos]; ring
              rw [this, Real.cos_sub_pi]
          rw [hcos_neg]
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr
          have hcos_pos : 0 < Real.cos δ := by
            apply Real.cos_pos_of_mem_Ioo
            constructor
            · dsimp only [δ]
              rw [← neg_div, div_lt_div_iff₀ (by positivity) (by positivity)]
              nlinarith [Real.pi_pos, hr_nn, hm_pos]
            · dsimp only [δ]
              rw [div_lt_div_iff₀ (by positivity) (by positivity)]
              nlinarith [Real.pi_pos, hr_le, hm_pos]
          have hgt : 0 < -((m : ℝ) / (R : ℝ)) * -Real.cos δ := by
            have : -((m : ℝ) / (R : ℝ)) * -Real.cos δ = ((m : ℝ) / (R : ℝ)) * Real.cos δ := by ring
            rw [this]
            exact mul_pos (div_pos hm_pos hR_pos) hcos_pos
          exact ⟨le_of_lt hgt, fun heq => False.elim (by linarith)⟩
    · 
      obtain ⟨c', L', a, b, hab, hS2, hS1⟩ := hSector12 s₂ hs₂ s₁ hs₁ (Or.inr (by omega))
      refine ⟨(-c'.1, -c'.2), -L', a, b, hab, ?_, ?_⟩
      · intro m hm r hr
        obtain ⟨hle, heq⟩ := hS1 m hm r hr
        exact ⟨by dsimp only at hle ⊢; linarith, fun h => heq (by dsimp only at h heq; linarith)⟩
      · intro m hm r hr
        obtain ⟨hle, heq⟩ := hS2 m hm r hr
        exact ⟨by dsimp only at hle ⊢; linarith, fun h => heq (by dsimp only at h heq; linarith)⟩
    · 
      obtain ⟨c', L', a, b, hab, hS2, hS1⟩ := hSector12 s₂ hs₂ s₁ hs₁ (Or.inl (by omega))
      refine ⟨(-c'.1, -c'.2), -L', a, b, hab, ?_, ?_⟩
      · intro m hm r hr
        obtain ⟨hle, heq⟩ := hS1 m hm r hr
        exact ⟨by dsimp only at hle ⊢; linarith, fun h => heq (by dsimp only at h heq; linarith)⟩
      · intro m hm r hr
        obtain ⟨hle, heq⟩ := hS2 m hm r hr
        exact ⟨by dsimp only at hle ⊢; linarith, fun h => heq (by dsimp only at h heq; linarith)⟩

  
  have hIntraSep : ∀ j : ℕ, 2 ≤ j → j ≤ R → ∀ s < 6, ∀ t₁ t₂ : ℕ × ℕ × ℕ, t₁ ≠ t₂ →
      (let inV := fun k => hexPolarRingStart (j - 1) + ((j - 1) * s + k) % (6 * (j - 1))
       let outV := fun k => hexPolarRingStart j + (j * s + k) % (6 * j)
       ((∃ k < j, t₁ = (inV k, outV k, outV (k + 1))) ∨
        (∃ k < j - 1, t₁ = (inV k, outV (k + 1), inV (k + 1)))) ∧
       ((∃ k < j, t₂ = (inV k, outV k, outV (k + 1))) ∨
        (∃ k < j - 1, t₂ = (inV k, outV (k + 1), inV (k + 1))))) →
      0 < ((hexPolarPoint R 0 t₁.2.1).1 - (hexPolarPoint R 0 t₁.1).1) *
            ((hexPolarPoint R 0 t₁.2.2).2 - (hexPolarPoint R 0 t₁.1).2) -
          ((hexPolarPoint R 0 t₁.2.1).2 - (hexPolarPoint R 0 t₁.1).2) *
            ((hexPolarPoint R 0 t₁.2.2).1 - (hexPolarPoint R 0 t₁.1).1) →
      0 < ((hexPolarPoint R 0 t₂.2.1).1 - (hexPolarPoint R 0 t₂.1).1) *
            ((hexPolarPoint R 0 t₂.2.2).2 - (hexPolarPoint R 0 t₂.1).2) -
          ((hexPolarPoint R 0 t₂.2.1).2 - (hexPolarPoint R 0 t₂.1).2) *
            ((hexPolarPoint R 0 t₂.2.2).1 - (hexPolarPoint R 0 t₂.1).1) →
      ∃ (c : ℝ × ℝ) (L : ℝ) (a b : ℕ),
        (a = b ∨ hexPolarPoint R 0 a ≠ hexPolarPoint R 0 b) ∧
        (∀ u ∈ [t₁.1, t₁.2.1, t₁.2.2],
          c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 ≤ L ∧
          (c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 = L → u = a ∨ u = b)) ∧
        (∀ v ∈ [t₂.1, t₂.2.1, t₂.2.2],
          L ≤ c.1 * (hexPolarPoint R 0 v).1 + c.2 * (hexPolarPoint R 0 v).2 ∧
          (c.1 * (hexPolarPoint R 0 v).1 + c.2 * (hexPolarPoint R 0 v).2 = L → v = a ∨ v = b)) := by
    clear hRing hTri hSame hSep hCosLB hP0_zero hRingRec hRingMono hRingDecomp hRingPt hNormSqRing hInj hOuterSep hSectorSep
    intro j hj_lb hj_ub s hs
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    set m_in : ℕ := j - 1
    have hmin_lb : 1 ≤ m_in := by omega
    have hmin_ub : m_in ≤ R := by omega
    have hj_eq : j = m_in + 1 := by omega
    have hjR_eq : (j : ℝ) = (m_in : ℝ) + 1 := by exact_mod_cast hj_eq
    have hmin_pos : (0 : ℝ) < (m_in : ℝ) := Nat.cast_pos.mpr hmin_lb
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    set inV := fun k => hexPolarRingStart m_in + (m_in * s + k) % (6 * m_in)
    set outV := fun k => hexPolarRingStart j + (j * s + k) % (6 * j)
    
    have hFlip : ∀ (t₁ t₂ : ℕ × ℕ × ℕ),
        (∃ (c : ℝ × ℝ) (L : ℝ) (a b : ℕ),
          (a = b ∨ hexPolarPoint R 0 a ≠ hexPolarPoint R 0 b) ∧
          (∀ u ∈ [t₂.1, t₂.2.1, t₂.2.2],
            c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 ≤ L ∧
            (c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 = L → u = a ∨ u = b)) ∧
          (∀ v ∈ [t₁.1, t₁.2.1, t₁.2.2],
            L ≤ c.1 * (hexPolarPoint R 0 v).1 + c.2 * (hexPolarPoint R 0 v).2 ∧
            (c.1 * (hexPolarPoint R 0 v).1 + c.2 * (hexPolarPoint R 0 v).2 = L → v = a ∨ v = b))) →
        ∃ (c : ℝ × ℝ) (L : ℝ) (a b : ℕ),
          (a = b ∨ hexPolarPoint R 0 a ≠ hexPolarPoint R 0 b) ∧
          (∀ u ∈ [t₁.1, t₁.2.1, t₁.2.2],
            c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 ≤ L ∧
            (c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 = L → u = a ∨ u = b)) ∧
          (∀ v ∈ [t₂.1, t₂.2.1, t₂.2.2],
            L ≤ c.1 * (hexPolarPoint R 0 v).1 + c.2 * (hexPolarPoint R 0 v).2 ∧
            (c.1 * (hexPolarPoint R 0 v).1 + c.2 * (hexPolarPoint R 0 v).2 = L → v = a ∨ v = b)) := by
      rintro t₁ t₂ ⟨c, L, a, b, hab, h2, h1⟩
      refine ⟨(-c.1, -c.2), -L, a, b, hab, ?_, ?_⟩
      · intro u hu
        obtain ⟨hle, heq⟩ := h1 u hu
        exact ⟨by dsimp only; linarith, fun h => heq (by dsimp only at h; linarith)⟩
      · intro v hv
        obtain ⟨hle, heq⟩ := h2 v hv
        exact ⟨by dsimp only; linarith, fun h => heq (by dsimp only at h; linarith)⟩
    
    have hOuterRay : ∀ m : ℕ, 1 ≤ m → m ≤ m_in →
        let ψ := Real.pi * (s : ℝ) / 3 + Real.pi * (m : ℝ) / (3 * (j : ℝ))
        let c := (-Real.sin ψ, Real.cos ψ)
        let a := outV m
        (∀ u ∈ [inV (m - 1), outV (m - 1), outV m],
          c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 ≤ 0 ∧
          (c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 = 0 → u = a ∨ u = a)) ∧
        (∀ r : ℕ, m ≤ r → r ≤ m_in →
          0 < c.1 * (hexPolarPoint R 0 (inV r)).1 + c.2 * (hexPolarPoint R 0 (inV r)).2) ∧
        (∀ r : ℕ, m ≤ r → r ≤ j →
          0 ≤ c.1 * (hexPolarPoint R 0 (outV r)).1 + c.2 * (hexPolarPoint R 0 (outV r)).2 ∧
          (c.1 * (hexPolarPoint R 0 (outV r)).1 + c.2 * (hexPolarPoint R 0 (outV r)).2 = 0 →
            outV r = a ∨ outV r = a)) := by
      intro m hm1 hm_le
      dsimp only
      set ψ := Real.pi * (s : ℝ) / 3 + Real.pi * (m : ℝ) / (3 * (j : ℝ))
      have hmR_lb : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hmR_ub : (m : ℝ) ≤ (m_in : ℝ) := by exact_mod_cast hm_le
      have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm1, Nat.cast_one]
      have hInEval : ∀ r : ℕ,
          -Real.sin ψ * (hexPolarPoint R 0 (inV r)).1 +
          Real.cos ψ * (hexPolarPoint R 0 (inV r)).2 =
          ((m_in : ℝ) / (R : ℝ)) *
            Real.sin (Real.pi * ((j : ℝ) * (r : ℝ) - (m_in : ℝ) * (m : ℝ)) /
              (3 * (j : ℝ) * (m_in : ℝ))) := by
        intro r
        dsimp only [inV]
        rw [hUnwrap m_in hmin_lb hmin_ub (m_in * s + r)]
        dsimp only
        set θ := Real.pi * ((m_in * s + r : ℕ) : ℝ) / (3 * (m_in : ℝ))
        have hdot : -Real.sin ψ * (((m_in : ℝ) / (R : ℝ)) * Real.cos θ) +
            Real.cos ψ * (((m_in : ℝ) / (R : ℝ)) * Real.sin θ) =
            ((m_in : ℝ) / (R : ℝ)) * Real.sin (θ - ψ) := by
          rw [Real.sin_sub]; ring
        rw [hdot]
        congr 2
        dsimp only [θ, ψ]; push_cast; field_simp [ne_of_gt hmin_pos, ne_of_gt hj_pos]; ring
      have hOutEval : ∀ r : ℕ,
          -Real.sin ψ * (hexPolarPoint R 0 (outV r)).1 +
          Real.cos ψ * (hexPolarPoint R 0 (outV r)).2 =
          ((j : ℝ) / (R : ℝ)) * Real.sin (Real.pi * ((r : ℝ) - (m : ℝ)) / (3 * (j : ℝ))) := by
        intro r
        dsimp only [outV]
        rw [hUnwrap j (by omega) hj_ub (j * s + r)]
        dsimp only
        set θ := Real.pi * ((j * s + r : ℕ) : ℝ) / (3 * (j : ℝ))
        have hdot : -Real.sin ψ * (((j : ℝ) / (R : ℝ)) * Real.cos θ) +
            Real.cos ψ * (((j : ℝ) / (R : ℝ)) * Real.sin θ) =
            ((j : ℝ) / (R : ℝ)) * Real.sin (θ - ψ) := by
          rw [Real.sin_sub]; ring
        rw [hdot]
        congr 2
        dsimp only [θ, ψ]; push_cast; field_simp [ne_of_gt hj_pos]; ring
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · rw [hInEval (m - 1), hm1_cast]
          have hden_pos : (0 : ℝ) < 3 * (j : ℝ) * (m_in : ℝ) := by positivity
          have hN_neg : (j : ℝ) * ((m : ℝ) - 1) - (m_in : ℝ) * (m : ℝ) < 0 := by
            rw [hjR_eq]; nlinarith
          have hN_gt : -(3 * (j : ℝ) * (m_in : ℝ)) <
              (j : ℝ) * ((m : ℝ) - 1) - (m_in : ℝ) * (m : ℝ) := by
            rw [hjR_eq]; nlinarith
          have hsin_neg : Real.sin (Real.pi * ((j : ℝ) * ((m : ℝ) - 1) - (m_in : ℝ) * (m : ℝ)) /
              (3 * (j : ℝ) * (m_in : ℝ))) < 0 := by
            apply Real.sin_neg_of_neg_of_neg_pi_lt
            · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos hN_neg) hden_pos
            · rw [lt_div_iff₀ hden_pos]
              have hm := mul_lt_mul_of_pos_left hN_gt Real.pi_pos
              linarith
          have hlt := mul_neg_of_pos_of_neg (div_pos hmin_pos hR_pos) hsin_neg
          exact ⟨le_of_lt hlt, fun heq => False.elim (by linarith)⟩
        · rw [hOutEval (m - 1), hm1_cast]
          have hsin_neg : Real.sin (Real.pi * ((m : ℝ) - 1 - (m : ℝ)) / (3 * (j : ℝ))) < 0 := by
            apply Real.sin_neg_of_neg_of_neg_pi_lt
            · rw [div_lt_iff₀ (by positivity), zero_mul]
              nlinarith [Real.pi_pos]
            · rw [lt_div_iff₀ (by positivity)]
              nlinarith [Real.pi_pos, hj_pos]
          have hlt := mul_neg_of_pos_of_neg (div_pos hj_pos hR_pos) hsin_neg
          exact ⟨le_of_lt hlt, fun heq => False.elim (by linarith)⟩
        · rw [hOutEval m]
          have : Real.pi * ((m : ℝ) - (m : ℝ)) / (3 * (j : ℝ)) = 0 := by ring
          rw [this, Real.sin_zero, mul_zero]
          exact ⟨le_refl 0, fun _ => Or.inl rfl⟩
      · intro r hr_lb hr_ub
        rw [hInEval r]
        have hrR_lb : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_lb
        have hrR_ub : (r : ℝ) ≤ (m_in : ℝ) := by exact_mod_cast hr_ub
        have hden_pos : (0 : ℝ) < 3 * (j : ℝ) * (m_in : ℝ) := by positivity
        have hN_pos : 0 < (j : ℝ) * (r : ℝ) - (m_in : ℝ) * (m : ℝ) := by
          rw [hjR_eq]; nlinarith
        have hN_lt : (j : ℝ) * (r : ℝ) - (m_in : ℝ) * (m : ℝ) < 3 * (j : ℝ) * (m_in : ℝ) := by
          rw [hjR_eq]; nlinarith
        apply mul_pos (div_pos hmin_pos hR_pos)
        apply Real.sin_pos_of_mem_Ioo
        constructor
        · exact div_pos (mul_pos Real.pi_pos hN_pos) hden_pos
        · rw [div_lt_iff₀ hden_pos]
          exact mul_lt_mul_of_pos_left hN_lt Real.pi_pos
      · intro r hr_lb hr_ub
        rw [hOutEval r]
        by_cases hrm : r = m
        · subst hrm
          have : Real.pi * ((r : ℝ) - (r : ℝ)) / (3 * (j : ℝ)) = 0 := by ring
          rw [this, Real.sin_zero, mul_zero]
          exact ⟨le_refl 0, fun _ => Or.inl rfl⟩
        · have hrR_gt : (m : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : m < r)
          have hrR_ub : (r : ℝ) ≤ (j : ℝ) := by exact_mod_cast hr_ub
          have hsin_pos : 0 < Real.sin (Real.pi * ((r : ℝ) - (m : ℝ)) / (3 * (j : ℝ))) := by
            apply Real.sin_pos_of_mem_Ioo
            constructor
            · exact div_pos (mul_pos Real.pi_pos (by linarith)) (by positivity)
            · rw [div_lt_iff₀ (by positivity)]
              nlinarith [Real.pi_pos]
          have hgt := mul_pos (div_pos hj_pos hR_pos) hsin_pos
          exact ⟨le_of_lt hgt, fun heq => False.elim (by linarith)⟩
    
    have hInnerRay : ∀ m : ℕ, 1 ≤ m → m + 1 ≤ m_in →
        let ψ := Real.pi * (s : ℝ) / 3 + Real.pi * (m : ℝ) / (3 * (m_in : ℝ))
        let c := (-Real.sin ψ, Real.cos ψ)
        let a := inV m
        (∀ u ∈ [inV (m - 1), outV m, inV m],
          c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 ≤ 0 ∧
          (c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 = 0 → u = a ∨ u = a)) ∧
        (∀ r : ℕ, m ≤ r → r ≤ m_in →
          0 ≤ c.1 * (hexPolarPoint R 0 (inV r)).1 + c.2 * (hexPolarPoint R 0 (inV r)).2 ∧
          (c.1 * (hexPolarPoint R 0 (inV r)).1 + c.2 * (hexPolarPoint R 0 (inV r)).2 = 0 →
            inV r = a ∨ inV r = a)) ∧
        (∀ r : ℕ, m + 1 ≤ r → r ≤ j →
          0 < c.1 * (hexPolarPoint R 0 (outV r)).1 + c.2 * (hexPolarPoint R 0 (outV r)).2) := by
      intro m hm1 hm_lt
      dsimp only
      set ψ := Real.pi * (s : ℝ) / 3 + Real.pi * (m : ℝ) / (3 * (m_in : ℝ))
      have hmR_lb : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hmR_lt : (m : ℝ) + 1 ≤ (m_in : ℝ) := by exact_mod_cast hm_lt
      have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm1, Nat.cast_one]
      have hInEval : ∀ r : ℕ,
          -Real.sin ψ * (hexPolarPoint R 0 (inV r)).1 +
          Real.cos ψ * (hexPolarPoint R 0 (inV r)).2 =
          ((m_in : ℝ) / (R : ℝ)) * Real.sin (Real.pi * ((r : ℝ) - (m : ℝ)) / (3 * (m_in : ℝ))) := by
        intro r
        dsimp only [inV]
        rw [hUnwrap m_in hmin_lb hmin_ub (m_in * s + r)]
        dsimp only
        set θ := Real.pi * ((m_in * s + r : ℕ) : ℝ) / (3 * (m_in : ℝ))
        have hdot : -Real.sin ψ * (((m_in : ℝ) / (R : ℝ)) * Real.cos θ) +
            Real.cos ψ * (((m_in : ℝ) / (R : ℝ)) * Real.sin θ) =
            ((m_in : ℝ) / (R : ℝ)) * Real.sin (θ - ψ) := by
          rw [Real.sin_sub]; ring
        rw [hdot]
        congr 2
        dsimp only [θ, ψ]; push_cast; field_simp [ne_of_gt hmin_pos]; ring
      have hOutEval : ∀ r : ℕ,
          -Real.sin ψ * (hexPolarPoint R 0 (outV r)).1 +
          Real.cos ψ * (hexPolarPoint R 0 (outV r)).2 =
          ((j : ℝ) / (R : ℝ)) *
            Real.sin (Real.pi * ((m_in : ℝ) * (r : ℝ) - (j : ℝ) * (m : ℝ)) /
              (3 * (j : ℝ) * (m_in : ℝ))) := by
        intro r
        dsimp only [outV]
        rw [hUnwrap j (by omega) hj_ub (j * s + r)]
        dsimp only
        set θ := Real.pi * ((j * s + r : ℕ) : ℝ) / (3 * (j : ℝ))
        have hdot : -Real.sin ψ * (((j : ℝ) / (R : ℝ)) * Real.cos θ) +
            Real.cos ψ * (((j : ℝ) / (R : ℝ)) * Real.sin θ) =
            ((j : ℝ) / (R : ℝ)) * Real.sin (θ - ψ) := by
          rw [Real.sin_sub]; ring
        rw [hdot]
        congr 2
        dsimp only [θ, ψ]; push_cast; field_simp [ne_of_gt hj_pos, ne_of_gt hmin_pos]; ring
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · rw [hInEval (m - 1), hm1_cast]
          have hsin_neg : Real.sin (Real.pi * ((m : ℝ) - 1 - (m : ℝ)) / (3 * (m_in : ℝ))) < 0 := by
            apply Real.sin_neg_of_neg_of_neg_pi_lt
            · rw [div_lt_iff₀ (by positivity), zero_mul]
              nlinarith [Real.pi_pos]
            · rw [lt_div_iff₀ (by positivity)]
              nlinarith [Real.pi_pos]
          have hlt := mul_neg_of_pos_of_neg (div_pos hmin_pos hR_pos) hsin_neg
          exact ⟨le_of_lt hlt, fun heq => False.elim (by linarith)⟩
        · rw [hOutEval m]
          have hden_pos : (0 : ℝ) < 3 * (j : ℝ) * (m_in : ℝ) := by positivity
          have hN_neg : (m_in : ℝ) * (m : ℝ) - (j : ℝ) * (m : ℝ) < 0 := by
            rw [hjR_eq]; nlinarith
          have hN_gt : -(3 * (j : ℝ) * (m_in : ℝ)) <
              (m_in : ℝ) * (m : ℝ) - (j : ℝ) * (m : ℝ) := by
            rw [hjR_eq]; nlinarith
          have hsin_neg : Real.sin (Real.pi * ((m_in : ℝ) * (m : ℝ) - (j : ℝ) * (m : ℝ)) /
              (3 * (j : ℝ) * (m_in : ℝ))) < 0 := by
            apply Real.sin_neg_of_neg_of_neg_pi_lt
            · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos hN_neg) hden_pos
            · rw [lt_div_iff₀ hden_pos]
              have hm := mul_lt_mul_of_pos_left hN_gt Real.pi_pos
              linarith
          have hlt := mul_neg_of_pos_of_neg (div_pos hj_pos hR_pos) hsin_neg
          exact ⟨le_of_lt hlt, fun heq => False.elim (by linarith)⟩
        · rw [hInEval m]
          have : Real.pi * ((m : ℝ) - (m : ℝ)) / (3 * (m_in : ℝ)) = 0 := by ring
          rw [this, Real.sin_zero, mul_zero]
          exact ⟨le_refl 0, fun _ => Or.inl rfl⟩
      · intro r hr_lb hr_ub
        rw [hInEval r]
        by_cases hrm : r = m
        · subst hrm
          have : Real.pi * ((r : ℝ) - (r : ℝ)) / (3 * (m_in : ℝ)) = 0 := by ring
          rw [this, Real.sin_zero, mul_zero]
          exact ⟨le_refl 0, fun _ => Or.inl rfl⟩
        · have hrR_gt : (m : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : m < r)
          have hrR_ub : (r : ℝ) ≤ (m_in : ℝ) := by exact_mod_cast hr_ub
          have hsin_pos : 0 < Real.sin (Real.pi * ((r : ℝ) - (m : ℝ)) / (3 * (m_in : ℝ))) := by
            apply Real.sin_pos_of_mem_Ioo
            constructor
            · exact div_pos (mul_pos Real.pi_pos (by linarith)) (by positivity)
            · rw [div_lt_iff₀ (by positivity)]
              nlinarith [Real.pi_pos]
          have hgt := mul_pos (div_pos hmin_pos hR_pos) hsin_pos
          exact ⟨le_of_lt hgt, fun heq => False.elim (by linarith)⟩
      · intro r hr_lb hr_ub
        rw [hOutEval r]
        have hrR_lb : (m : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr_lb
        have hrR_ub : (r : ℝ) ≤ (j : ℝ) := by exact_mod_cast hr_ub
        have hden_pos : (0 : ℝ) < 3 * (j : ℝ) * (m_in : ℝ) := by positivity
        have hN_pos : 0 < (m_in : ℝ) * (r : ℝ) - (j : ℝ) * (m : ℝ) := by
          rw [hjR_eq]; nlinarith
        have hN_lt : (m_in : ℝ) * (r : ℝ) - (j : ℝ) * (m_in : ℝ) + ((j : ℝ) * (m_in : ℝ) - (j : ℝ) * (m : ℝ)) < 3 * (j : ℝ) * (m_in : ℝ) := by
          rw [hjR_eq]; nlinarith
        have hN_lt' : (m_in : ℝ) * (r : ℝ) - (j : ℝ) * (m : ℝ) < 3 * (j : ℝ) * (m_in : ℝ) := by
          rw [hjR_eq]; nlinarith
        apply mul_pos (div_pos hj_pos hR_pos)
        apply Real.sin_pos_of_mem_Ioo
        constructor
        · exact div_pos (mul_pos Real.pi_pos hN_pos) hden_pos
        · rw [div_lt_iff₀ hden_pos]
          exact mul_lt_mul_of_pos_left hN_lt' Real.pi_pos
    
    have hUpDn : ∀ k₁ < j, ∀ k₂ < m_in,
        0 < ((hexPolarPoint R 0 (outV k₁)).1 - (hexPolarPoint R 0 (inV k₁)).1) *
              ((hexPolarPoint R 0 (outV (k₁ + 1))).2 - (hexPolarPoint R 0 (inV k₁)).2) -
            ((hexPolarPoint R 0 (outV k₁)).2 - (hexPolarPoint R 0 (inV k₁)).2) *
              ((hexPolarPoint R 0 (outV (k₁ + 1))).1 - (hexPolarPoint R 0 (inV k₁)).1) →
        0 < ((hexPolarPoint R 0 (outV (k₂ + 1))).1 - (hexPolarPoint R 0 (inV k₂)).1) *
              ((hexPolarPoint R 0 (inV (k₂ + 1))).2 - (hexPolarPoint R 0 (inV k₂)).2) -
            ((hexPolarPoint R 0 (outV (k₂ + 1))).2 - (hexPolarPoint R 0 (inV k₂)).2) *
              ((hexPolarPoint R 0 (inV (k₂ + 1))).1 - (hexPolarPoint R 0 (inV k₂)).1) →
        ∃ (c : ℝ × ℝ) (L : ℝ) (a b : ℕ),
          (a = b ∨ hexPolarPoint R 0 a ≠ hexPolarPoint R 0 b) ∧
          (∀ u ∈ [inV k₁, outV k₁, outV (k₁ + 1)],
            c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 ≤ L ∧
            (c.1 * (hexPolarPoint R 0 u).1 + c.2 * (hexPolarPoint R 0 u).2 = L → u = a ∨ u = b)) ∧
          (∀ v ∈ [inV k₂, outV (k₂ + 1), inV (k₂ + 1)],
            L ≤ c.1 * (hexPolarPoint R 0 v).1 + c.2 * (hexPolarPoint R 0 v).2 ∧
            (c.1 * (hexPolarPoint R 0 v).1 + c.2 * (hexPolarPoint R 0 v).2 = L → v = a ∨ v = b)) := by
      intro k₁ hk₁ k₂ hk₂ hdet₁ hdet₂
      have hcases : k₁ < k₂ ∨ k₂ + 2 ≤ k₁ ∨ k₁ = k₂ ∨ k₁ = k₂ + 1 := by omega
      rcases hcases with hlt | hgt2 | rfl | rfl
      · 
        obtain ⟨hL, hInPos, hOutNN⟩ := hOuterRay (k₁ + 1) (by omega) (by omega)
        set ψ := Real.pi * (s : ℝ) / 3 + Real.pi * ((k₁ + 1 : ℕ) : ℝ) / (3 * (j : ℝ))
        refine ⟨(-Real.sin ψ, Real.cos ψ), 0, outV (k₁ + 1), outV (k₁ + 1), Or.inl rfl, hL, ?_⟩
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · have hpos := hInPos k₂ (by omega) (by omega)
          exact ⟨le_of_lt hpos, fun heq => False.elim (by linarith)⟩
        · exact hOutNN (k₂ + 1) (by omega) (by omega)
        · have hpos := hInPos (k₂ + 1) (by omega) (by omega)
          exact ⟨le_of_lt hpos, fun heq => False.elim (by linarith)⟩
      · 
        apply hFlip (inV k₁, outV k₁, outV (k₁ + 1)) (inV k₂, outV (k₂ + 1), inV (k₂ + 1))
        obtain ⟨hL, hInNN, hOutPos⟩ := hInnerRay (k₂ + 1) (by omega) (by omega)
        set ψ := Real.pi * (s : ℝ) / 3 + Real.pi * ((k₂ + 1 : ℕ) : ℝ) / (3 * (m_in : ℝ))
        refine ⟨(-Real.sin ψ, Real.cos ψ), 0, inV (k₂ + 1), inV (k₂ + 1), Or.inl rfl, hL, ?_⟩
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact hInNN k₁ (by omega) (by omega)
        · have hpos := hOutPos k₁ (by omega) (by omega)
          exact ⟨le_of_lt hpos, fun heq => False.elim (by linarith)⟩
        · have hpos := hOutPos (k₁ + 1) (by omega) (by omega)
          exact ⟨le_of_lt hpos, fun heq => False.elim (by linarith)⟩
      · 
        set a := inV k₁
        set b := outV (k₁ + 1)
        set pa := hexPolarPoint R 0 a
        set pb := hexPolarPoint R 0 b
        set c : ℝ × ℝ := (-(pb.2 - pa.2), pb.1 - pa.1)
        set L : ℝ := c.1 * pa.1 + c.2 * pa.2
        have hPab_ne : pa ≠ pb := by
          intro h_eq
          rw [h_eq] at hdet₂
          linarith
        refine ⟨c, L, a, b, Or.inr hPab_ne, ?_, ?_⟩
        · intro u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact ⟨le_refl L, fun _ => Or.inl rfl⟩
          · have hlt : c.1 * (hexPolarPoint R 0 (outV k₁)).1 +
                c.2 * (hexPolarPoint R 0 (outV k₁)).2 < L := by
              dsimp only [c, L, pa, pb]
              linarith
            exact ⟨le_of_lt hlt, fun heq => False.elim (by linarith)⟩
          · have heq_b : c.1 * pb.1 + c.2 * pb.2 = L := by dsimp only [c, L]; ring
            exact ⟨by linarith, fun _ => Or.inr rfl⟩
        · intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨le_refl L, fun _ => Or.inl rfl⟩
          · have heq_b : c.1 * pb.1 + c.2 * pb.2 = L := by dsimp only [c, L]; ring
            exact ⟨by linarith, fun _ => Or.inr rfl⟩
          · have hgt : L < c.1 * (hexPolarPoint R 0 (inV (k₁ + 1))).1 +
                c.2 * (hexPolarPoint R 0 (inV (k₁ + 1))).2 := by
              dsimp only [c, L, pa, pb]
              linarith
            exact ⟨le_of_lt hgt, fun heq => False.elim (by linarith)⟩
      · 
        set a := inV (k₂ + 1)
        set b := outV (k₂ + 1)
        set pa := hexPolarPoint R 0 a
        set pb := hexPolarPoint R 0 b
        set c : ℝ × ℝ := (pb.2 - pa.2, -(pb.1 - pa.1))
        set L : ℝ := c.1 * pa.1 + c.2 * pa.2
        have hPab_ne : pa ≠ pb := by
          intro h_eq
          rw [h_eq] at hdet₁
          linarith
        refine ⟨c, L, a, b, Or.inr hPab_ne, ?_, ?_⟩
        · intro u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact ⟨le_refl L, fun _ => Or.inl rfl⟩
          · have heq_b : c.1 * pb.1 + c.2 * pb.2 = L := by dsimp only [c, L]; ring
            exact ⟨by linarith, fun _ => Or.inr rfl⟩
          · have hlt : c.1 * (hexPolarPoint R 0 (outV (k₂ + 1 + 1))).1 +
                c.2 * (hexPolarPoint R 0 (outV (k₂ + 1 + 1))).2 < L := by
              dsimp only [c, L, pa, pb]
              linarith
            exact ⟨le_of_lt hlt, fun heq => False.elim (by linarith)⟩
        · intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · have hgt : L < c.1 * (hexPolarPoint R 0 (inV k₂)).1 +
                c.2 * (hexPolarPoint R 0 (inV k₂)).2 := by
              dsimp only [c, L, pa, pb]
              linarith
            exact ⟨le_of_lt hgt, fun heq => False.elim (by linarith)⟩
          · have heq_b : c.1 * pb.1 + c.2 * pb.2 = L := by dsimp only [c, L]; ring
            exact ⟨by linarith, fun _ => Or.inr rfl⟩
          · exact ⟨le_refl L, fun _ => Or.inl rfl⟩
    
    intro t₁ t₂ hne ⟨ht₁, ht₂⟩ hdet₁ hdet₂
    rcases ht₁ with ⟨k₁, hk₁, rfl⟩ | ⟨k₁, hk₁, rfl⟩
    · rcases ht₂ with ⟨k₂, hk₂, rfl⟩ | ⟨k₂, hk₂, rfl⟩
      · 
        have hk_ne : k₁ ≠ k₂ := by
          intro h; subst h; exact hne rfl
        by_cases hlt : k₁ < k₂
        · obtain ⟨hL, hInPos, hOutNN⟩ := hOuterRay (k₁ + 1) (by omega) (by omega)
          set ψ := Real.pi * (s : ℝ) / 3 + Real.pi * ((k₁ + 1 : ℕ) : ℝ) / (3 * (j : ℝ))
          refine ⟨(-Real.sin ψ, Real.cos ψ), 0, outV (k₁ + 1), outV (k₁ + 1), Or.inl rfl, hL, ?_⟩
          intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · have hpos := hInPos k₂ (by omega) (by omega)
            exact ⟨le_of_lt hpos, fun heq => False.elim (by linarith)⟩
          · exact hOutNN k₂ (by omega) (by omega)
          · exact hOutNN (k₂ + 1) (by omega) (by omega)
        · apply hFlip
          have hlt' : k₂ < k₁ := by omega
          obtain ⟨hL, hInPos, hOutNN⟩ := hOuterRay (k₂ + 1) (by omega) (by omega)
          set ψ := Real.pi * (s : ℝ) / 3 + Real.pi * ((k₂ + 1 : ℕ) : ℝ) / (3 * (j : ℝ))
          refine ⟨(-Real.sin ψ, Real.cos ψ), 0, outV (k₂ + 1), outV (k₂ + 1), Or.inl rfl, hL, ?_⟩
          intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · have hpos := hInPos k₁ (by omega) (by omega)
            exact ⟨le_of_lt hpos, fun heq => False.elim (by linarith)⟩
          · exact hOutNN k₁ (by omega) (by omega)
          · exact hOutNN (k₁ + 1) (by omega) (by omega)
      · 
        exact hUpDn k₁ hk₁ k₂ hk₂ hdet₁ hdet₂
    · rcases ht₂ with ⟨k₂, hk₂, rfl⟩ | ⟨k₂, hk₂, rfl⟩
      · 
        exact hFlip _ _ (hUpDn k₂ hk₂ k₁ hk₁ hdet₂ hdet₁)
      · 
        have hk_ne : k₁ ≠ k₂ := by
          intro h; subst h; exact hne rfl
        by_cases hlt : k₁ < k₂
        · obtain ⟨hL, hInNN, hOutPos⟩ := hInnerRay (k₁ + 1) (by omega) (by omega)
          set ψ := Real.pi * (s : ℝ) / 3 + Real.pi * ((k₁ + 1 : ℕ) : ℝ) / (3 * (m_in : ℝ))
          refine ⟨(-Real.sin ψ, Real.cos ψ), 0, inV (k₁ + 1), inV (k₁ + 1), Or.inl rfl, hL, ?_⟩
          intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact hInNN k₂ (by omega) (by omega)
          · have hpos := hOutPos (k₂ + 1) (by omega) (by omega)
            exact ⟨le_of_lt hpos, fun heq => False.elim (by linarith)⟩
          · exact hInNN (k₂ + 1) (by omega) (by omega)
        · apply hFlip
          have hlt' : k₂ < k₁ := by omega
          obtain ⟨hL, hInNN, hOutPos⟩ := hInnerRay (k₂ + 1) (by omega) (by omega)
          set ψ := Real.pi * (s : ℝ) / 3 + Real.pi * ((k₂ + 1 : ℕ) : ℝ) / (3 * (m_in : ℝ))
          refine ⟨(-Real.sin ψ, Real.cos ψ), 0, inV (k₂ + 1), inV (k₂ + 1), Or.inl rfl, hL, ?_⟩
          intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact hInNN k₁ (by omega) (by omega)
          · have hpos := hOutPos (k₁ + 1) (by omega) (by omega)
            exact ⟨le_of_lt hpos, fun heq => False.elim (by linarith)⟩
          · exact hInNN (k₁ + 1) (by omega) (by omega)

  
  have hTriClass : ∀ t ∈ hexPolarTriangles R,
      ∃ j s : ℕ, 1 ≤ j ∧ j ≤ R ∧ s < 6 ∧
        ((j = 1 ∧ t = (0, 1 + s, 1 + (s + 1) % 6)) ∨
         (2 ≤ j ∧
          (let inV := fun k => hexPolarRingStart (j - 1) + ((j - 1) * s + k) % (6 * (j - 1))
           let outV := fun k => hexPolarRingStart j + (j * s + k) % (6 * j)
           (∃ k < j, t = (inV k, outV k, outV (k + 1))) ∨
           (∃ k < j - 1, t = (inV k, outV (k + 1), inV (k + 1)))))) := by
    intro t ht
    unfold hexPolarTriangles at ht
    rw [if_neg (by omega : R ≠ 0), List.mem_append] at ht
    rcases ht with hfan | hstrips
    · rw [List.mem_map] at hfan
      rcases hfan with ⟨s, hs_mem, rfl⟩
      rw [List.mem_range] at hs_mem
      exact ⟨1, s, le_refl 1, by omega, hs_mem, Or.inl ⟨rfl, rfl⟩⟩
    · rw [List.mem_flatMap] at hstrips
      rcases hstrips with ⟨j, hj_mem, hsec⟩
      rw [List.mem_map] at hj_mem
      rcases hj_mem with ⟨d, hd_mem, rfl⟩
      rw [List.mem_range] at hd_mem
      rw [List.mem_flatMap] at hsec
      rcases hsec with ⟨s, hs_mem, htris⟩
      rw [List.mem_range] at hs_mem
      rw [List.mem_append] at htris
      refine ⟨d + 2, s, by omega, by omega, hs_mem, Or.inr ⟨by omega, ?_⟩⟩
      dsimp only
      rcases htris with hup | hdn
      · rw [List.mem_map] at hup
        rcases hup with ⟨k, hk_mem, rfl⟩
        rw [List.mem_range] at hk_mem
        exact Or.inl ⟨k, hk_mem, rfl⟩
      · rw [List.mem_map] at hdn
        rcases hdn with ⟨k, hk_mem, rfl⟩
        rw [List.mem_range] at hk_mem
        exact Or.inr ⟨k, hk_mem, rfl⟩

  have hTriVertBound : ∀ (j s : ℕ) (t : ℕ × ℕ × ℕ),
      s < 6 →
      ((j = 1 ∧ t = (0, 1 + s, 1 + (s + 1) % 6)) ∨
       (2 ≤ j ∧
        (let inV := fun k => hexPolarRingStart (j - 1) + ((j - 1) * s + k) % (6 * (j - 1))
         let outV := fun k => hexPolarRingStart j + (j * s + k) % (6 * j)
         (∃ k < j, t = (inV k, outV k, outV (k + 1))) ∨
         (∃ k < j - 1, t = (inV k, outV (k + 1), inV (k + 1)))))) →
      ∀ j' : ℕ, j < j' → ∀ u ∈ [t.1, t.2.1, t.2.2], u < hexPolarRingStart j' := by
    intro j s t hs hcls j' hjj' u hu
    have hmono : hexPolarRingStart (j + 1) ≤ hexPolarRingStart j' :=
      hRingMono (j + 1) j' (by omega)
    suffices hlt : u < hexPolarRingStart (j + 1) by omega
    rcases hcls with ⟨rfl, rfl⟩ | ⟨hj2, htri⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      change u < 7
      have hmod : (s + 1) % 6 < 6 := Nat.mod_lt _ (by omega)
      rcases hu with rfl | rfl | rfl <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      dsimp only at htri
      have hin_lt : ∀ r : ℕ,
          hexPolarRingStart (j - 1) + ((j - 1) * s + r) % (6 * (j - 1)) <
          hexPolarRingStart (j + 1) := by
        intro r
        have h1 : hexPolarRingStart j = hexPolarRingStart (j - 1) + 6 * (j - 1) := by
          simpa [show j - 1 + 1 = j by omega] using hRingRec (j - 1) (by omega)
        have h2 : hexPolarRingStart (j + 1) = hexPolarRingStart j + 6 * j :=
          hRingRec j (by omega)
        have hmod : ((j - 1) * s + r) % (6 * (j - 1)) < 6 * (j - 1) :=
          Nat.mod_lt _ (by omega)
        omega
      have hout_lt : ∀ r : ℕ,
          hexPolarRingStart j + (j * s + r) % (6 * j) < hexPolarRingStart (j + 1) := by
        intro r
        have h2 : hexPolarRingStart (j + 1) = hexPolarRingStart j + 6 * j :=
          hRingRec j (by omega)
        have hmod : (j * s + r) % (6 * j) < 6 * j := Nat.mod_lt _ (by omega)
        omega
      rcases htri with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
      · rcases hu with rfl | rfl | rfl
        · exact hin_lt k
        · exact hout_lt k
        · exact hout_lt (k + 1)
      · rcases hu with rfl | rfl | rfl
        · exact hin_lt k
        · exact hout_lt (k + 1)
        · exact hin_lt (k + 1)

  have hTriGridRep : ∀ (j s : ℕ) (t : ℕ × ℕ × ℕ),
      s < 6 →
      ((j = 1 ∧ t = (0, 1 + s, 1 + (s + 1) % 6)) ∨
       (2 ≤ j ∧
        (let inV := fun k => hexPolarRingStart (j - 1) + ((j - 1) * s + k) % (6 * (j - 1))
         let outV := fun k => hexPolarRingStart j + (j * s + k) % (6 * j)
         (∃ k < j, t = (inV k, outV k, outV (k + 1))) ∨
         (∃ k < j - 1, t = (inV k, outV (k + 1), inV (k + 1)))))) →
      ∀ u ∈ [t.1, t.2.1, t.2.2],
        ∃ m : ℕ, (m = j - 1 ∨ m = j) ∧
          ∃ r ≤ m, u = (if m = 0 then 0 else hexPolarRingStart m + (m * s + r) % (6 * m)) := by
    intro j s t hs hcls u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hcls with ⟨rfl, rfl⟩ | ⟨hj2, htri⟩
    · have hrs1 : hexPolarRingStart 1 = 1 := rfl
      rcases hu with rfl | rfl | rfl
      · exact ⟨0, Or.inl rfl, 0, le_refl 0, rfl⟩
      · refine ⟨1, Or.inr rfl, 0, by omega, ?_⟩
        simp [hrs1, Nat.mod_eq_of_lt hs]
      · refine ⟨1, Or.inr rfl, 1, by omega, ?_⟩
        simp [hrs1]
    · dsimp only at htri
      rcases htri with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · rcases hu with rfl | rfl | rfl
        · refine ⟨j - 1, Or.inl rfl, k, by omega, ?_⟩
          rw [if_neg (by omega : j - 1 ≠ 0)]
        · refine ⟨j, Or.inr rfl, k, by omega, ?_⟩
          rw [if_neg (by omega : j ≠ 0)]
        · refine ⟨j, Or.inr rfl, k + 1, by omega, ?_⟩
          rw [if_neg (by omega : j ≠ 0)]
      · rcases hu with rfl | rfl | rfl
        · refine ⟨j - 1, Or.inl rfl, k, by omega, ?_⟩
          rw [if_neg (by omega : j - 1 ≠ 0)]
        · refine ⟨j, Or.inr rfl, k + 1, by omega, ?_⟩
          rw [if_neg (by omega : j ≠ 0)]
        · refine ⟨j - 1, Or.inl rfl, k + 1, by omega, ?_⟩
          rw [if_neg (by omega : j - 1 ≠ 0)]

  
  intro t₁ ht₁ w₁ hw₁ t₂ ht₂ w₂ hw₂ heq
  by_cases h_eq_t : t₁ = t₂
  · subst h_eq_t
    have hdet₁ := (hTri t₁ ht₁).2.2.2.2
    exact hSame (hexPolarPoint R 0) t₁ w₁ w₂ hw₁ hw₂ (ne_of_gt hdet₁) heq
  · obtain ⟨j₁, s₁, hj1_lb, hj1_ub, hs₁, hcls₁⟩ := hTriClass t₁ ht₁
    obtain ⟨j₂, s₂, hj2_lb, hj2_ub, hs₂, hcls₂⟩ := hTriClass t₂ ht₂
    rcases lt_trichotomy j₁ j₂ with hj_lt | hj_eq | hj_gt
    · 
      rcases hcls₂ with ⟨rfl, _⟩ | ⟨hj2_ge2, htri₂⟩
      · omega
      · obtain ⟨c, L, a, b, hab, hIn, hOut⟩ :=
          hOuterSep j₂ hj2_ge2 hj2_ub s₂ hs₂ t₂ htri₂
        exact hSep (hexPolarPoint R 0) t₁ t₂ w₁ w₂ hw₁ hw₂ heq c L a b hab
          (fun u hu => hIn u (hTriVertBound j₁ s₁ t₁ hs₁ hcls₁ j₂ hj_lt u hu)) hOut
    · 
      subst hj_eq
      by_cases hs_eq : s₁ = s₂
      · 
        subst hs_eq
        rcases hcls₁ with ⟨rfl, rfl⟩ | ⟨hj_ge2, htri₁⟩
        · rcases hcls₂ with ⟨_, rfl⟩ | ⟨hj2_ge2, _⟩
          · exact False.elim (h_eq_t rfl)
          · omega
        · rcases hcls₂ with ⟨rfl, _⟩ | ⟨_, htri₂⟩
          · omega
          · obtain ⟨c, L, a, b, hab, h1, h2⟩ :=
              hIntraSep j₁ hj_ge2 hj1_ub s₁ hs₁ t₁ t₂ h_eq_t ⟨htri₁, htri₂⟩
                (hTri t₁ ht₁).2.2.2.2 (hTri t₂ ht₂).2.2.2.2
            exact hSep (hexPolarPoint R 0) t₁ t₂ w₁ w₂ hw₁ hw₂ heq c L a b hab h1 h2
      · 
        obtain ⟨c, L, a, b, hab, hS1, hS2⟩ :=
          hSectorSep j₁ hj1_lb hj1_ub s₁ hs₁ s₂ hs₂ hs_eq
        refine hSep (hexPolarPoint R 0) t₁ t₂ w₁ w₂ hw₁ hw₂ heq c L a b hab ?_ ?_
        · intro u hu
          obtain ⟨m, hm, r, hr, rfl⟩ := hTriGridRep j₁ s₁ t₁ hs₁ hcls₁ u hu
          exact hS1 m hm r hr
        · intro v hv
          obtain ⟨m, hm, r, hr, rfl⟩ := hTriGridRep j₁ s₂ t₂ hs₂ hcls₂ v hv
          exact hS2 m hm r hr
    · 
      rcases hcls₁ with ⟨rfl, _⟩ | ⟨hj1_ge2, htri₁⟩
      · omega
      · obtain ⟨c, L, a, b, hab, hIn, hOut⟩ :=
          hOuterSep j₁ hj1_ge2 hj1_ub s₁ hs₁ t₁ htri₁
        have hsym := hSep (hexPolarPoint R 0) t₂ t₁ w₂ w₁ hw₂ hw₁ heq.symm c L a b hab
          (fun v hv => hIn v (hTriVertBound j₂ s₂ t₂ hs₂ hcls₂ j₁ hj_gt v hv)) hOut
        intro u
        exact (hsym u).symm


theorem hex_polar_link_six_cycle (R : ℕ) (hR : 2 ≤ R) (v : ℕ) (hv : v < hexPolarNumIntVerts R) :
    (hexPolarLink R v).length = 6 ∧
    ∀ k < 6,
      let u₁ := (hexPolarLink R v).getD k 0
      let u₂ := (hexPolarLink R v).getD ((k + 1) % 6) 0
      (v, u₁, u₂) ∈ hexPolarTriangles R ∨
      (u₂, v, u₁) ∈ hexPolarTriangles R ∨
      (u₁, u₂, v) ∈ hexPolarTriangles R :=
by
  let pairFn : ℕ → ℕ × ℕ × ℕ → Option (ℕ × ℕ) := fun w t =>
    if t.1 == w then some (t.2.1, t.2.2)
    else if t.2.1 == w then some (t.2.2, t.1)
    else if t.2.2 == w then some (t.1, t.2.1)
    else none
  let linkPairs : ℕ → ℕ → List (ℕ × ℕ) := fun R' w =>
    (hexPolarTriangles R').filterMap (pairFn w)
  let ringV : ℕ → ℕ → ℕ := fun m x =>
    hexPolarRingStart m + x % (6 * m)
  let upTris : ℕ → ℕ → List (ℕ × ℕ × ℕ) := fun j' s' =>
    let inV := fun k => hexPolarRingStart (j' - 1) + ((j' - 1) * s' + k) % (6 * (j' - 1))
    let outV := fun k => hexPolarRingStart j' + (j' * s' + k) % (6 * j')
    (List.range j').map (fun k => (inV k, outV k, outV (k + 1)))
  let dnTris : ℕ → ℕ → List (ℕ × ℕ × ℕ) := fun j' s' =>
    let inV := fun k => hexPolarRingStart (j' - 1) + ((j' - 1) * s' + k) % (6 * (j' - 1))
    let outV := fun k => hexPolarRingStart j' + (j' * s' + k) % (6 * j')
    (List.range (j' - 1)).map (fun k => (inV k, outV (k + 1), inV (k + 1)))
  let stripTris : ℕ → List (ℕ × ℕ × ℕ) := fun j' =>
    (List.range 6).flatMap (fun s' => upTris j' s' ++ dnTris j' s')
  let fanTris : List (ℕ × ℕ × ℕ) :=
    (List.range 6).map (fun s' => (0, 1 + s', 1 + (s' + 1) % 6))

  
  have h_pair_none : ∀ {w a b c : ℕ}, a ≠ w → b ≠ w → c ≠ w → pairFn w (a, b, c) = none := by
    intro w a b c ha hb hc
    simp [pairFn, ha, hb, hc]
  have h_pair_1 : ∀ {w a b c : ℕ}, a = w → pairFn w (a, b, c) = some (b, c) := by
    intro w a b c ha
    subst ha
    simp [pairFn]
  have h_pair_2 : ∀ {w a b c : ℕ}, a ≠ w → b = w → pairFn w (a, b, c) = some (c, a) := by
    intro w a b c ha hb
    subst hb
    simp [pairFn, ha]
  have h_pair_3 : ∀ {w a b c : ℕ}, a ≠ w → b ≠ w → c = w → pairFn w (a, b, c) = some (a, b) := by
    intro w a b c ha hb hc
    subst hc
    simp [pairFn, ha, hb]

  
  have h_flatMap_unique : ∀ {α β : Type} (L : List α) (g : α → List β) (a : α),
      L.Nodup → a ∈ L → (∀ x ∈ L, x ≠ a → g x = []) → L.flatMap g = g a := by
    intro α β L g a hnd ha hzero
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    have hs_mem : ∀ x ∈ s, x ∈ s ++ a :: t := fun x hx => List.mem_append_left _ hx
    have ht_mem : ∀ x ∈ t, x ∈ s ++ a :: t := fun x hx =>
      List.mem_append_right _ (List.mem_cons_of_mem a hx)
    rw [List.nodup_append] at hnd
    obtain ⟨_, hnd_at, hdisj⟩ := hnd
    rw [List.nodup_cons] at hnd_at
    obtain ⟨ha_not_t, _⟩ := hnd_at
    have hs_zero : s.flatMap g = [] := List.flatMap_eq_nil_iff.mpr fun x hx =>
      hzero x (hs_mem x hx) (fun h_eq => hdisj x hx a (by simp) h_eq)
    have ht_zero : t.flatMap g = [] := List.flatMap_eq_nil_iff.mpr fun x hx =>
      hzero x (ht_mem x hx) (fun h_eq => ha_not_t (h_eq ▸ hx))
    simp [List.flatMap_append, hs_zero, ht_zero]

  have h_flatMap_two : ∀ {α β : Type} (L : List α) (g : α → List β) (a b : α),
      L.Nodup → a ∈ L → b ∈ L → a ≠ b →
      (∀ x ∈ L, x ≠ a → x ≠ b → g x = []) →
      List.Perm (L.flatMap g) (g a ++ g b) := by
    intro α β L g a b hnd ha hb hab hzero
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    rw [List.nodup_append] at hnd
    obtain ⟨hs_nd, hnd_at, hdisj⟩ := hnd
    rw [List.nodup_cons] at hnd_at
    obtain ⟨ha_not_t, ht_nd⟩ := hnd_at
    have hnd_st : (s ++ t).Nodup := List.nodup_append.mpr
      ⟨hs_nd, ht_nd, fun x hx y hy => hdisj x hx y (by simp [hy])⟩
    have hb_st : b ∈ s ++ t := by
      simp only [List.mem_append, List.mem_cons] at hb ⊢
      rcases hb with hb | rfl | hb
      · exact Or.inl hb
      · exact False.elim (hab rfl)
      · exact Or.inr hb
    have h_st_eq : (s ++ t).flatMap g = g b := by
      apply h_flatMap_unique (s ++ t) g b hnd_st hb_st
      intro x hx hxb
      have hx_L : x ∈ s ++ a :: t := by
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        exact hx.elim Or.inl (fun h => Or.inr (Or.inr h))
      have hxa : x ≠ a := by
        rintro rfl
        simp only [List.mem_append] at hx
        exact hx.elim (fun h => hdisj x h x (by simp) rfl) ha_not_t
      exact hzero x hx_L hxa hxb
    rw [List.flatMap_append] at h_st_eq
    rw [List.flatMap_append, List.flatMap_cons, ← h_st_eq, ← List.append_assoc]
    refine (List.Perm.append_right (t.flatMap g) List.perm_append_comm).trans ?_
    rw [List.append_assoc]

  have h_filterMap_unique : ∀ {α β : Type} (L : List α) (f : α → Option β) (a : α),
      L.Nodup → a ∈ L → (∀ x ∈ L, x ≠ a → f x = none) →
      L.filterMap f = (f a).toList := by
    intro α β L f a hnd ha hnone
    rw [List.filterMap_eq_flatMap_toList]
    exact h_flatMap_unique L (fun x => (f x).toList) a hnd ha
      (fun x hx hxa => by simp [hnone x hx hxa])

  have h_filterMap_two : ∀ {α β : Type} (L : List α) (f : α → Option β) (a b : α),
      L.Nodup → a ∈ L → b ∈ L → a ≠ b →
      (∀ x ∈ L, x ≠ a → x ≠ b → f x = none) →
      List.Perm (L.filterMap f) ((f a).toList ++ (f b).toList) := by
    intro α β L f a b hnd ha hb hab hnone
    rw [List.filterMap_eq_flatMap_toList]
    exact h_flatMap_two L (fun x => (f x).toList) a b hnd ha hb hab
      (fun x hx hxa hxb => by simp [hnone x hx hxa hxb])

  
  have h_ringStart_succ : ∀ m : ℕ, 1 ≤ m →
      hexPolarRingStart (m + 1) = hexPolarRingStart m + 6 * m := by
    intro m hm
    rcases m with _ | d
    · omega
    · unfold hexPolarRingStart
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      ring

  have h_ringStart_mono : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      hexPolarRingStart a ≤ hexPolarRingStart b := by
    intro a b ha hab
    unfold hexPolarRingStart
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    simp only [ha0, hb0, ↓reduceIte]
    have hmul : (a - 1) * a ≤ (b - 1) * b := Nat.mul_le_mul (by omega) hab
    nlinarith

  have h_ringV_bounds : ∀ (m x : ℕ), 1 ≤ m →
      hexPolarRingStart m ≤ ringV m x ∧ ringV m x < hexPolarRingStart (m + 1) := by
    intro m x hm
    have hlt : x % (6 * m) < 6 * m := Nat.mod_lt x (by omega)
    rw [h_ringStart_succ m hm]
    dsimp only [ringV]
    omega

  have h_ringV_ne_of_lt : ∀ {m₁ m₂ x y : ℕ}, 1 ≤ m₁ → m₁ < m₂ →
      ringV m₁ x ≠ ringV m₂ y := by
    intro m₁ m₂ x y hm₁ hlt
    have hb₁ := (h_ringV_bounds m₁ x hm₁).2
    have hm_le := h_ringStart_mono (m₁ + 1) m₂ (by omega) (by omega)
    have hb₂ := (h_ringV_bounds m₂ y (by omega)).1
    omega

  have h_mod_ne_of_add_lt : ∀ {y d n : ℕ}, 0 < d → d < n → (y + d) % n ≠ y % n := by
    intro y d n hd_pos hd_lt h_eq
    have h1 := Nat.div_add_mod (y + d) n
    have h2 := Nat.div_add_mod y n
    rw [h_eq] at h1
    by_cases hdiv : (y + d) / n ≤ y / n
    · have hmul : n * ((y + d) / n) ≤ n * (y / n) := Nat.mul_le_mul_left n hdiv
      omega
    · have hmul : n * (y / n + 1) ≤ n * ((y + d) / n) := Nat.mul_le_mul_left n (by omega)
      have hexp : n * (y / n + 1) = n * (y / n) + n := by ring
      omega

  have h_ringV_ne_of_add_lt : ∀ {m y d : ℕ}, 0 < d → d < 6 * m →
      ringV m (y + d) ≠ ringV m y := by
    intro m y d hd_pos hd_lt h_eq
    dsimp only [ringV] at h_eq
    have hmod : (y + d) % (6 * m) = y % (6 * m) := by omega
    exact h_mod_ne_of_add_lt hd_pos hd_lt hmod

  have h_strip_bounds : ∀ (j' : ℕ), 2 ≤ j' → ∀ t ∈ stripTris j',
      (hexPolarRingStart (j' - 1) ≤ t.1 ∧ t.1 < hexPolarRingStart (j' + 1)) ∧
      (hexPolarRingStart (j' - 1) ≤ t.2.1 ∧ t.2.1 < hexPolarRingStart (j' + 1)) ∧
      (hexPolarRingStart (j' - 1) ≤ t.2.2 ∧ t.2.2 < hexPolarRingStart (j' + 1)) := by
    intro j' hj' t ht
    have h_in : ∀ x : ℕ, hexPolarRingStart (j' - 1) ≤ ringV (j' - 1) x ∧
        ringV (j' - 1) x < hexPolarRingStart (j' + 1) := by
      intro x
      have hb := h_ringV_bounds (j' - 1) x (by omega)
      have hsub : j' - 1 + 1 = j' := by omega
      rw [hsub] at hb
      have hle := h_ringStart_mono j' (j' + 1) (by omega) (by omega)
      exact ⟨hb.1, lt_of_lt_of_le hb.2 hle⟩
    have h_out : ∀ x : ℕ, hexPolarRingStart (j' - 1) ≤ ringV j' x ∧
        ringV j' x < hexPolarRingStart (j' + 1) := by
      intro x
      have hb := h_ringV_bounds j' x (by omega)
      have hle := h_ringStart_mono (j' - 1) j' (by omega) (by omega)
      exact ⟨le_trans hle hb.1, hb.2⟩
    dsimp only [stripTris] at ht
    rw [List.mem_flatMap] at ht
    obtain ⟨s', _, hs'⟩ := ht
    rw [List.mem_append] at hs'
    rcases hs' with hup | hdn
    · dsimp only [upTris] at hup
      rw [List.mem_map] at hup
      obtain ⟨k', _, rfl⟩ := hup
      exact ⟨h_in _, h_out _, h_out _⟩
    · dsimp only [dnTris] at hdn
      rw [List.mem_map] at hdn
      obtain ⟨k', _, rfl⟩ := hdn
      exact ⟨h_in _, h_out _, h_in _⟩

  have h_inj6 : ∀ (c₀ c₁ c₂ c₃ c₄ c₅ : ℕ),
      [c₀, c₁, c₂, c₃, c₄, c₅].Nodup →
      Function.Injective (fun i : Fin 6 =>
        match i.val with
        | 0 => c₀ | 1 => c₁ | 2 => c₂ | 3 => c₃ | 4 => c₄ | _ => c₅) := by
    intro c₀ c₁ c₂ c₃ c₄ c₅ hnd i j hij
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    rcases hnd with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩,
      ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
    rcases i with ⟨_ | _ | _ | _ | _ | _ | n, hi⟩ <;>
      rcases j with ⟨_ | _ | _ | _ | _ | _ | m, hj⟩ <;>
      dsimp only at hij <;>
      first | rfl | omega | exact False.elim (by tauto)

  
  have h_s1 : ∀ (cyc : Fin 6 → ℕ), Function.Injective cyc →
      List.Perm (linkPairs R v)
        (List.ofFn (fun i : Fin 6 => (cyc i, cyc ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩))) →
      (hexPolarLink R v).length = 6 ∧
      ∀ k < 6,
        let u₁ := (hexPolarLink R v).getD k 0
        let u₂ := (hexPolarLink R v).getD ((k + 1) % 6) 0
        (v, u₁, u₂) ∈ hexPolarTriangles R ∨
        (u₂, v, u₁) ∈ hexPolarTriangles R ∨
        (u₁, u₂, v) ∈ hexPolarTriangles R := by
    intro cyc hInj hPerm
    let nextIdx : Fin 6 → Fin 6 := fun i => ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
    let edge : Fin 6 → ℕ × ℕ := fun i => (cyc i, cyc (nextIdx i))
    have hlen : (linkPairs R v).length = 6 := by
      rw [hPerm.length_eq, List.length_ofFn]
    have h_step : ∀ i : Fin 6,
        (((linkPairs R v).find? (fun p => p.1 == cyc i)).map Prod.snd).getD (cyc i) =
          cyc (nextIdx i) := by
      intro i
      have hedge_mem : edge i ∈ linkPairs R v :=
        hPerm.mem_iff.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
      have hisSome : ((linkPairs R v).find? (fun p => p.1 == cyc i)).isSome = true :=
        List.find?_isSome.mpr ⟨edge i, hedge_mem, beq_iff_eq.mpr rfl⟩
      obtain ⟨q, hfind⟩ := Option.isSome_iff_exists.mp hisSome
      have hq_mem : q ∈ linkPairs R v := List.mem_of_find?_eq_some hfind
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (hPerm.mem_iff.mp hq_mem)
      have hq_eq : ((edge j).1 == cyc i) = true := (List.find?_eq_some_iff_append.mp hfind).1
      have hji : j = i := hInj (beq_iff_eq.mp hq_eq)
      subst hji
      rw [hfind]
      rfl
    have h_walk : ∀ (m : ℕ) (i : Fin 6),
        hexPolarLinkWalk (linkPairs R v) m (cyc i) =
          List.ofFn (fun r : Fin m => cyc ⟨(i.val + r.val) % 6, Nat.mod_lt _ (by decide)⟩) := by
      intro m
      induction m with
      | zero =>
          intro i
          simp [hexPolarLinkWalk]
      | succ m ih =>
          intro i
          simp only [hexPolarLinkWalk, h_step i, ih (nextIdx i)]
          rw [List.ofFn_succ]
          congr 1
          · simp only [Fin.val_zero, add_zero]
            congr 1
            ext
            exact (Nat.mod_eq_of_lt i.isLt).symm
          · congr 1
            funext r
            congr 1
            ext
            simp only [nextIdx, Fin.val_succ]
            omega
    have hlink_def : hexPolarLink R v =
        match linkPairs R v with
        | [] => []
        | p0 :: _ => hexPolarLinkWalk (linkPairs R v) (linkPairs R v).length p0.1 := rfl
    cases hp : linkPairs R v with
    | nil =>
        rw [hp] at hlen
        cases hlen
    | cons p0 rest =>
        have hlink_eq : hexPolarLink R v = hexPolarLinkWalk (linkPairs R v) 6 p0.1 := by
          rw [hlink_def, hp]
          dsimp only
          rw [← hp, hlen]
        have hp0_mem : p0 ∈ linkPairs R v := by simp [hp]
        obtain ⟨i0, hi0⟩ := List.mem_ofFn.mp (hPerm.mem_iff.mp hp0_mem)
        have hp0_fst : p0.1 = cyc i0 := by rw [← hi0]
        have hlk : hexPolarLink R v =
            List.ofFn (fun r : Fin 6 => cyc ⟨(i0.val + r.val) % 6, Nat.mod_lt _ (by decide)⟩) := by
          rw [hlink_eq, hp0_fst, h_walk 6 i0]
        refine ⟨by rw [hlk, List.length_ofFn], ?_⟩
        intro k hk
        dsimp only
        let j1 : Fin 6 := ⟨(i0.val + k) % 6, Nat.mod_lt _ (by decide)⟩
        let j2 : Fin 6 := ⟨(i0.val + (k + 1) % 6) % 6, Nat.mod_lt _ (by decide)⟩
        have hu1 : (hexPolarLink R v).getD k 0 = cyc j1 := by
          rw [hlk, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk),
            List.getElem_ofFn]
        have hk1 : (k + 1) % 6 < 6 := Nat.mod_lt _ (by decide)
        have hu2 : (hexPolarLink R v).getD ((k + 1) % 6) 0 = cyc j2 := by
          rw [hlk, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk1),
            List.getElem_ofFn]
        rw [hu1, hu2]
        have hj2_eq : j2 = nextIdx j1 := by
          ext
          simp only [j1, j2, nextIdx]
          omega
        have hpair_mem : (cyc j1, cyc j2) ∈ linkPairs R v := by
          rw [hj2_eq]
          exact hPerm.mem_iff.mpr (List.mem_ofFn.mpr ⟨j1, rfl⟩)
        obtain ⟨⟨a, b, c⟩, ht_mem, ht_eq⟩ := List.mem_filterMap.mp hpair_mem
        dsimp only [pairFn] at ht_eq
        split_ifs at ht_eq with ha hb hc
        · simp only [Option.some.injEq, Prod.mk.injEq] at ht_eq
          obtain ⟨rfl, rfl⟩ := ht_eq
          obtain rfl := beq_iff_eq.mp ha
          exact Or.inl ht_mem
        · simp only [Option.some.injEq, Prod.mk.injEq] at ht_eq
          obtain ⟨rfl, rfl⟩ := ht_eq
          obtain rfl := beq_iff_eq.mp hb
          exact Or.inr (Or.inl ht_mem)
        · simp only [Option.some.injEq, Prod.mk.injEq] at ht_eq
          obtain ⟨rfl, rfl⟩ := ht_eq
          obtain rfl := beq_iff_eq.mp hc
          exact Or.inr (Or.inr ht_mem)

  
  by_cases hv7 : v < 7
  · 
    have h_stab : linkPairs R v = linkPairs 2 v := by
      have hR0 : R ≠ 0 := by omega
      have htriR : hexPolarTriangles R =
          fanTris ++ ((List.range (R - 1)).map (fun d => d + 2)).flatMap stripTris := by
        unfold hexPolarTriangles
        simp only [hR0, ↓reduceIte]
        rfl
      have htri2 : hexPolarTriangles 2 =
          fanTris ++ ((List.range (2 - 1)).map (fun d => d + 2)).flatMap stripTris := by
        unfold hexPolarTriangles
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
        rfl
      dsimp only [linkPairs]
      rw [htriR, htri2, List.filterMap_append, List.filterMap_append,
        List.filterMap_flatMap, List.filterMap_flatMap]
      congr 1
      let L_j := (List.range (R - 1)).map (fun d => d + 2)
      have hL_nd : L_j.Nodup := List.nodup_range.map (fun x y h => by omega)
      have h2_mem : 2 ∈ L_j := List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
      have h_lhs : L_j.flatMap (fun j' => (stripTris j').filterMap (pairFn v)) =
          (stripTris 2).filterMap (pairFn v) := by
        apply h_flatMap_unique L_j _ 2 hL_nd h2_mem
        intro j' hj' hj'2
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hj'
        apply List.filterMap_eq_nil_iff.mpr
        intro ⟨a, b, c⟩ ht
        have hb := h_strip_bounds (d + 2) (by omega) (a, b, c) ht
        dsimp only at hb
        have hsub : d + 2 - 1 = d + 1 := rfl
        rw [hsub] at hb
        have h7 : 7 ≤ hexPolarRingStart (d + 1) := by
          have := h_ringStart_mono 2 (d + 1) (by omega) (by omega)
          have h2val : hexPolarRingStart 2 = 7 := rfl
          omega
        exact h_pair_none (by omega) (by omega) (by omega)
      have h_rhs : ((List.range (2 - 1)).map (fun d => d + 2)).flatMap
          (fun j' => (stripTris j').filterMap (pairFn v)) =
          (stripTris 2).filterMap (pairFn v) := by
        change [2].flatMap (fun j' => (stripTris j').filterMap (pairFn v)) = _
        simp
      rw [h_lhs, h_rhs]
    interval_cases v
    · apply h_s1 (fun i : Fin 6 => 1 + i.val)
      · decide
      · rw [h_stab]; decide
    · apply h_s1 (fun i : Fin 6 => match i.val with
        | 0 => 7 | 1 => 8 | 2 => 2 | 3 => 0 | 4 => 6 | _ => 18)
      · decide
      · rw [h_stab]; decide
    · apply h_s1 (fun i : Fin 6 => match i.val with
        | 0 => 9 | 1 => 10 | 2 => 3 | 3 => 0 | 4 => 1 | _ => 8)
      · decide
      · rw [h_stab]; decide
    · apply h_s1 (fun i : Fin 6 => match i.val with
        | 0 => 11 | 1 => 12 | 2 => 4 | 3 => 0 | 4 => 2 | _ => 10)
      · decide
      · rw [h_stab]; decide
    · apply h_s1 (fun i : Fin 6 => match i.val with
        | 0 => 13 | 1 => 14 | 2 => 5 | 3 => 0 | 4 => 3 | _ => 12)
      · decide
      · rw [h_stab]; decide
    · apply h_s1 (fun i : Fin 6 => match i.val with
        | 0 => 15 | 1 => 16 | 2 => 6 | 3 => 0 | 4 => 4 | _ => 14)
      · decide
      · rw [h_stab]; decide
    · apply h_s1 (fun i : Fin 6 => match i.val with
        | 0 => 17 | 1 => 18 | 2 => 1 | 3 => 0 | 4 => 5 | _ => 16)
      · decide
      · rw [h_stab]; decide
  · 
    have h_ringStart_R : hexPolarRingStart R = hexPolarNumIntVerts R := by
      unfold hexPolarRingStart hexPolarNumIntVerts
      have hR0 : R ≠ 0 := by omega
      simp only [hR0, ↓reduceIte]
      ring
    have h_find_ring : ∀ n : ℕ, 2 ≤ n → v < hexPolarRingStart n →
        ∃ j : ℕ, 2 ≤ j ∧ j ≤ n - 1 ∧
          hexPolarRingStart j ≤ v ∧ v < hexPolarRingStart j + 6 * j := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
          intro hn hv_lt
          by_cases hn2 : n < 2
          · have hn1 : n = 1 := by omega
            subst hn1
            change v < hexPolarRingStart 2 at hv_lt
            have h2val : hexPolarRingStart 2 = 7 := rfl
            omega
          · rw [h_ringStart_succ n (by omega)] at hv_lt
            by_cases hv_n : v < hexPolarRingStart n
            · obtain ⟨j, hj1, hj2, hj3, hj4⟩ := ih (by omega) hv_n
              exact ⟨j, hj1, by omega, hj3, hj4⟩
            · exact ⟨n, by omega, by omega, by omega, hv_lt⟩
    rw [← h_ringStart_R] at hv
    obtain ⟨j, hj_lo, hj_hi, hv_lo, hv_hi⟩ := h_find_ring R hR hv
    have hv_hi' : v < hexPolarRingStart (j + 1) := by
      rw [h_ringStart_succ j (by omega)]
      exact hv_hi

    have h_in_ne_v : ∀ x : ℕ, ringV (j - 1) x ≠ v := by
      intro x
      have hb := (h_ringV_bounds (j - 1) x (by omega)).2
      have hsub : j - 1 + 1 = j := by omega
      rw [hsub] at hb
      exact ne_of_lt (lt_of_lt_of_le hb hv_lo)

    have h_out_ne_v : ∀ x : ℕ, ringV (j + 1) x ≠ v := by
      intro x
      exact ne_of_gt (lt_of_lt_of_le hv_hi' (h_ringV_bounds (j + 1) x (by omega)).1)

    
    have h_loc_perm : List.Perm (linkPairs R v)
        ((stripTris j).filterMap (pairFn v) ++
          (stripTris (j + 1)).filterMap (pairFn v)) := by
      have hR0 : R ≠ 0 := by omega
      have htriR : hexPolarTriangles R =
          fanTris ++ ((List.range (R - 1)).map (fun d => d + 2)).flatMap stripTris := by
        unfold hexPolarTriangles
        simp only [hR0, ↓reduceIte]
        rfl
      have hfan_nil : fanTris.filterMap (pairFn v) = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro t ht
        dsimp only [fanTris] at ht
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp ht
        have hs'_lt : s' < 6 := List.mem_range.mp hs'
        exact h_pair_none (by omega) (by omega) (by omega)
      dsimp only [linkPairs]
      rw [htriR, List.filterMap_append, hfan_nil, List.nil_append, List.filterMap_flatMap]
      let L_j := (List.range (R - 1)).map (fun d => d + 2)
      have hL_nd : L_j.Nodup := List.nodup_range.map (fun x y h => by omega)
      have hj_mem : j ∈ L_j := List.mem_map.mpr ⟨j - 2, List.mem_range.mpr (by omega), by omega⟩
      have hj1_mem : j + 1 ∈ L_j :=
        List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), by omega⟩
      apply h_flatMap_two L_j _ j (j + 1) hL_nd hj_mem hj1_mem (by omega)
      intro j' hj' hj'_ne1 hj'_ne2
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hj'
      apply List.filterMap_eq_nil_iff.mpr
      intro ⟨a, b, c⟩ ht
      have hb := h_strip_bounds (d + 2) (by omega) (a, b, c) ht
      dsimp only at hb
      have hsub1 : d + 2 - 1 = d + 1 := rfl
      have hsub2 : d + 2 + 1 = d + 3 := rfl
      rw [hsub1, hsub2] at hb
      by_cases hlt : d + 2 < j
      · have hle := h_ringStart_mono (d + 3) j (by omega) (by omega)
        exact h_pair_none (by omega) (by omega) (by omega)
      · have hle := h_ringStart_mono (j + 1) (d + 1) (by omega) (by omega)
        exact h_pair_none (by omega) (by omega) (by omega)

    
    obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = v - hexPolarRingStart j := ⟨v - hexPolarRingStart j, rfl⟩
    obtain ⟨s, hs_def⟩ : ∃ s : ℕ, s = m / j := ⟨m / j, rfl⟩
    obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = m % j := ⟨m % j, rfl⟩
    have hm_lt : m < 6 * j := by omega
    have hs_lt : s < 6 := by
      rw [hs_def]
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hk_lt : k < j := by
      rw [hk_def]
      exact Nat.mod_lt m (by omega)
    have hjs_k : j * s + k = m := by
      rw [hs_def, hk_def]
      exact Nat.div_add_mod m j
    have hv_decomp : v = hexPolarRingStart j + j * s + k := by omega

    by_cases hk0 : k = 0
    · 
      have hv_eq : v = hexPolarRingStart j + j * s := by omega
      obtain ⟨s', hs'_def⟩ : ∃ s' : ℕ, s' = (s + 5) % 6 := ⟨(s + 5) % 6, rfl⟩
      have hs'_lt : s' < 6 := by rw [hs'_def]; exact Nat.mod_lt _ (by decide)
      have hss' : s ≠ s' := by omega
      have hs'1_mod : (s' + 1) % 6 = s := by omega

      have h_corner_hit : ∀ (s'' m' : ℕ), s'' < 6 → m' ≤ j →
          (ringV j (j * s'' + m') = v ↔ (s'' = s ∧ m' = 0) ∨ (s'' = s' ∧ m' = j)) := by
        intro s'' m' hs'' hm'
        constructor
        · intro hhit
          dsimp only [ringV] at hhit
          have hmod6 : (j * s'' + m') % (6 * j) = j * s := by omega
          have hmod_j : (j * s'' + m') % j = (j * s) % j := by
            have hdvd : j ∣ 6 * j := ⟨6, by ring⟩
            rw [← Nat.mod_mod_of_dvd (j * s'' + m') hdvd, hmod6]
          rw [Nat.mul_add_mod, Nat.mul_mod_right] at hmod_j
          by_cases hm'0 : m' = 0
          · subst hm'0
            rw [add_zero, Nat.mod_eq_of_lt (by nlinarith)] at hmod6
            have hs_eq : s'' = s := by nlinarith
            exact Or.inl ⟨hs_eq, rfl⟩
          · have hm'j : m' = j := by
              by_contra hnej
              have : m' % j = m' := Nat.mod_eq_of_lt (by omega)
              omega
            rw [hm'j] at hmod6 ⊢
            have hmul_mod : (j * s'' + j) % (6 * j) = j * ((s'' + 1) % 6) := by
              have h1 : j * s'' + j = j * (s'' + 1) := by ring
              have h2 : 6 * j = j * 6 := by ring
              rw [h1, h2, Nat.mul_mod_mul_left]
            rw [hmul_mod] at hmod6
            have hs1 : (s'' + 1) % 6 = s := by nlinarith
            exact Or.inr ⟨by omega, rfl⟩
        · rintro (⟨hs'', hm'⟩ | ⟨hs'', hm'⟩)
          · rw [hs'', hm']
            dsimp only [ringV]
            rw [add_zero, Nat.mod_eq_of_lt (by nlinarith)]
            exact hv_eq.symm
          · rw [hs'', hm']
            dsimp only [ringV]
            have hmul_mod : (j * s' + j) % (6 * j) = j * ((s' + 1) % 6) := by
              have h1 : j * s' + j = j * (s' + 1) := by ring
              have h2 : 6 * j = j * 6 := by ring
              rw [h1, h2, Nat.mul_mod_mul_left]
            rw [hmul_mod, hs'1_mod]
            exact hv_eq.symm

      have h_corner_miss : ∀ (s'' m' : ℕ), s'' < 6 → m' ≤ j →
          ¬ ((s'' = s ∧ m' = 0) ∨ (s'' = s' ∧ m' = j)) →
          ringV j (j * s'' + m') ≠ v := by
        intro s'' m' hs'' hm' hnot hhit
        exact hnot ((h_corner_hit s'' m' hs'' hm').mp hhit)

      have hW1 : ∀ m₀ : ℕ, 1 ≤ m₀ → ringV m₀ (m₀ * s' + m₀) = ringV m₀ (m₀ * s) := by
        intro m₀ hm₀
        dsimp only [ringV]
        congr 1
        have h1 : m₀ * s' + m₀ = m₀ * (s' + 1) := by ring
        have h2 : 6 * m₀ = m₀ * 6 := by ring
        rw [h1, h2, Nat.mul_mod_mul_left, hs'1_mod, Nat.mod_eq_of_lt (by nlinarith)]

      have hW2 : ∀ m₀ : ℕ, 1 ≤ m₀ →
          ringV m₀ (m₀ * s' + (m₀ - 1)) = ringV m₀ (m₀ * s + 6 * m₀ - 1) := by
        intro m₀ hm₀
        dsimp only [ringV]
        congr 1
        by_cases hs0 : s = 0
        · have hs'5 : s' = 5 := by omega
          rw [hs0, hs'5]
          congr 1
          omega
        · have hs'pred : s' = s - 1 := by omega
          rw [hs'pred]
          have h_lhs : m₀ * (s - 1) + (m₀ - 1) = m₀ * s - 1 := by
            rcases s with _ | s₀
            · omega
            · simp only [Nat.add_sub_cancel]
              have : m₀ * (s₀ + 1) = m₀ * s₀ + m₀ := by ring
              omega
          have h_rhs : m₀ * s + 6 * m₀ - 1 = (m₀ * s - 1) + 6 * m₀ := by
            have hpos : 1 ≤ m₀ * s := Nat.mul_pos hm₀ (by omega)
            omega
          rw [h_lhs, h_rhs, Nat.add_mod_right]

      let c₀ := ringV (j + 1) ((j + 1) * s)
      let c₁ := ringV (j + 1) ((j + 1) * s + 1)
      let c₂ := ringV j (j * s + 1)
      let c₃ := ringV (j - 1) ((j - 1) * s)
      let c₄ := ringV j (j * s + 6 * j - 1)
      let c₅ := ringV (j + 1) ((j + 1) * s + 6 * (j + 1) - 1)
      let cyc : Fin 6 → ℕ := fun i => match i.val with
        | 0 => c₀ | 1 => c₁ | 2 => c₂ | 3 => c₃ | 4 => c₄ | _ => c₅

      
      have h_dn_j_nil : ∀ s'' < 6, (dnTris j s'').filterMap (pairFn v) = [] := by
        intro s'' hs''
        dsimp only [dnTris]
        rw [List.filterMap_map, List.filterMap_eq_nil_iff]
        intro k' hk'
        have hk'_lt : k' < j - 1 := List.mem_range.mp hk'
        exact h_pair_none (h_in_ne_v _)
          (h_corner_miss s'' (k' + 1) hs'' (by omega) (by omega))
          (h_in_ne_v _)

      have h_strip_j : List.Perm ((stripTris j).filterMap (pairFn v)) [(c₂, c₃), (c₃, c₄)] := by
        dsimp only [stripTris]
        rw [List.filterMap_flatMap]
        refine (h_flatMap_two (List.range 6) _ s s' List.nodup_range
          (List.mem_range.mpr hs_lt) (List.mem_range.mpr hs'_lt) hss' ?_).trans ?_
        · intro s'' hs'' h1 h2
          have hs''_lt : s'' < 6 := List.mem_range.mp hs''
          rw [List.filterMap_append, h_dn_j_nil s'' hs''_lt, List.append_nil]
          dsimp only [upTris]
          rw [List.filterMap_map, List.filterMap_eq_nil_iff]
          intro k' hk'
          have hk'_lt : k' < j := List.mem_range.mp hk'
          exact h_pair_none (h_in_ne_v _)
            (h_corner_miss s'' k' hs''_lt (by omega) (by omega))
            (h_corner_miss s'' (k' + 1) hs''_lt (by omega) (by omega))
        · rw [List.filterMap_append, List.filterMap_append,
            h_dn_j_nil s hs_lt, h_dn_j_nil s' hs'_lt, List.append_nil, List.append_nil]
          have h_up_s : (upTris j s).filterMap (pairFn v) = [(c₂, c₃)] := by
            dsimp only [upTris]
            rw [List.filterMap_map,
              h_filterMap_unique (List.range j) _ 0 List.nodup_range
                (List.mem_range.mpr (by omega))]
            · dsimp only [Function.comp_apply]
              have ho0 : ringV j (j * s + 0) = v :=
                (h_corner_hit s 0 hs_lt (by omega)).mpr (Or.inl ⟨rfl, rfl⟩)
              change (pairFn v (ringV (j - 1) ((j - 1) * s + 0),
                ringV j (j * s + 0), ringV j (j * s + 1))).toList = [(c₂, c₃)]
              rw [h_pair_2 (h_in_ne_v _) ho0]
              simp [c₂, c₃, ringV]
            · intro k' hk' hk'0
              have hk'_lt : k' < j := List.mem_range.mp hk'
              exact h_pair_none (h_in_ne_v _)
                (h_corner_miss s k' hs_lt (by omega) (by omega))
                (h_corner_miss s (k' + 1) hs_lt (by omega) (by omega))
          have h_up_s' : (upTris j s').filterMap (pairFn v) = [(c₃, c₄)] := by
            dsimp only [upTris]
            rw [List.filterMap_map,
              h_filterMap_unique (List.range j) _ (j - 1) List.nodup_range
                (List.mem_range.mpr (by omega))]
            · dsimp only [Function.comp_apply]
              have hsub : j - 1 + 1 = j := by omega
              have ho2 : ringV j (j * s' + (j - 1 + 1)) = v := by
                rw [hsub]
                exact (h_corner_hit s' j hs'_lt (le_refl j)).mpr (Or.inr ⟨rfl, rfl⟩)
              change (pairFn v (ringV (j - 1) ((j - 1) * s' + (j - 1)),
                ringV j (j * s' + (j - 1)), ringV j (j * s' + (j - 1 + 1)))).toList = [(c₃, c₄)]
              rw [h_pair_3 (h_in_ne_v _)
                (h_corner_miss s' (j - 1) hs'_lt (by omega) (by omega)) ho2]
              simp only [Option.toList_some, List.cons.injEq, and_true, Prod.mk.injEq]
              exact ⟨hW1 (j - 1) (by omega), hW2 j (by omega)⟩
            · intro k' hk' hk'ne
              have hk'_lt : k' < j := List.mem_range.mp hk'
              exact h_pair_none (h_in_ne_v _)
                (h_corner_miss s' k' hs'_lt (by omega) (by omega))
                (h_corner_miss s' (k' + 1) hs'_lt (by omega) (by omega))
          rw [h_up_s, h_up_s']
          exact List.Perm.refl _

      
      have h_strip_j1 : List.Perm ((stripTris (j + 1)).filterMap (pairFn v))
          [(c₀, c₁), (c₁, c₂), (c₅, c₀), (c₄, c₅)] := by
        dsimp only [stripTris]
        rw [List.filterMap_flatMap]
        refine (h_flatMap_two (List.range 6) _ s s' List.nodup_range
          (List.mem_range.mpr hs_lt) (List.mem_range.mpr hs'_lt) hss' ?_).trans ?_
        · intro s'' hs'' h1 h2
          have hs''_lt : s'' < 6 := List.mem_range.mp hs''
          rw [List.filterMap_append]
          have h_u : (upTris (j + 1) s'').filterMap (pairFn v) = [] := by
            dsimp only [upTris, Nat.add_sub_cancel]
            rw [List.filterMap_map, List.filterMap_eq_nil_iff]
            intro k' hk'
            have hk'_lt : k' < j + 1 := List.mem_range.mp hk'
            exact h_pair_none (h_corner_miss s'' k' hs''_lt (by omega) (by omega))
              (h_out_ne_v _) (h_out_ne_v _)
          have h_d : (dnTris (j + 1) s'').filterMap (pairFn v) = [] := by
            dsimp only [dnTris, Nat.add_sub_cancel]
            rw [List.filterMap_map, List.filterMap_eq_nil_iff]
            intro k' hk'
            have hk'_lt : k' < j := List.mem_range.mp hk'
            exact h_pair_none (h_corner_miss s'' k' hs''_lt (by omega) (by omega))
              (h_out_ne_v _)
              (h_corner_miss s'' (k' + 1) hs''_lt (by omega) (by omega))
          rw [h_u, h_d, List.append_nil]
        · rw [List.filterMap_append, List.filterMap_append]
          have h_up_s : (upTris (j + 1) s).filterMap (pairFn v) = [(c₀, c₁)] := by
            dsimp only [upTris, Nat.add_sub_cancel]
            rw [List.filterMap_map,
              h_filterMap_unique (List.range (j + 1)) _ 0 List.nodup_range
                (List.mem_range.mpr (by omega))]
            · dsimp only [Function.comp_apply]
              have hi0 : ringV j (j * s + 0) = v :=
                (h_corner_hit s 0 hs_lt (by omega)).mpr (Or.inl ⟨rfl, rfl⟩)
              change (pairFn v (ringV j (j * s + 0),
                ringV (j + 1) ((j + 1) * s + 0),
                ringV (j + 1) ((j + 1) * s + 1))).toList = [(c₀, c₁)]
              rw [h_pair_1 hi0]
              simp [c₀, c₁, ringV]
            · intro k' hk' hk'0
              have hk'_lt : k' < j + 1 := List.mem_range.mp hk'
              exact h_pair_none (h_corner_miss s k' hs_lt (by omega) (by omega))
                (h_out_ne_v _) (h_out_ne_v _)
          have h_dn_s : (dnTris (j + 1) s).filterMap (pairFn v) = [(c₁, c₂)] := by
            dsimp only [dnTris]
            simp only [Nat.add_sub_cancel]
            rw [List.filterMap_map,
              h_filterMap_unique (List.range j) _ 0 List.nodup_range
                (List.mem_range.mpr (by omega))]
            · dsimp only [Function.comp_apply]
              have hi0 : ringV j (j * s + 0) = v :=
                (h_corner_hit s 0 hs_lt (by omega)).mpr (Or.inl ⟨rfl, rfl⟩)
              change (pairFn v (ringV j (j * s + 0),
                ringV (j + 1) ((j + 1) * s + 1),
                ringV j (j * s + 1))).toList = [(c₁, c₂)]
              rw [h_pair_1 hi0]
              rfl
            · intro k' hk' hk'0
              have hk'_lt : k' < j := List.mem_range.mp hk'
              exact h_pair_none (h_corner_miss s k' hs_lt (by omega) (by omega))
                (h_out_ne_v _)
                (h_corner_miss s (k' + 1) hs_lt (by omega) (by omega))
          have h_up_s' : (upTris (j + 1) s').filterMap (pairFn v) = [(c₅, c₀)] := by
            dsimp only [upTris]
            simp only [Nat.add_sub_cancel]
            rw [List.filterMap_map,
              h_filterMap_unique (List.range (j + 1)) _ j List.nodup_range
                (List.mem_range.mpr (by omega))]
            · dsimp only [Function.comp_apply]
              have hij : ringV j (j * s' + j) = v :=
                (h_corner_hit s' j hs'_lt (le_refl j)).mpr (Or.inr ⟨rfl, rfl⟩)
              change (pairFn v (ringV j (j * s' + j),
                ringV (j + 1) ((j + 1) * s' + j),
                ringV (j + 1) ((j + 1) * s' + (j + 1)))).toList = [(c₅, c₀)]
              rw [h_pair_1 hij]
              simp only [Option.toList_some, List.cons.injEq, and_true, Prod.mk.injEq]
              exact ⟨hW2 (j + 1) (by omega), hW1 (j + 1) (by omega)⟩
            · intro k' hk' hk'j
              have hk'_lt : k' < j + 1 := List.mem_range.mp hk'
              exact h_pair_none (h_corner_miss s' k' hs'_lt (by omega) (by omega))
                (h_out_ne_v _) (h_out_ne_v _)
          have h_dn_s' : (dnTris (j + 1) s').filterMap (pairFn v) = [(c₄, c₅)] := by
            dsimp only [dnTris]
            simp only [Nat.add_sub_cancel]
            rw [List.filterMap_map,
              h_filterMap_unique (List.range j) _ (j - 1) List.nodup_range
                (List.mem_range.mpr (by omega))]
            · dsimp only [Function.comp_apply]
              have hsub : j - 1 + 1 = j := by omega
              have hi2 : ringV j (j * s' + (j - 1 + 1)) = v := by
                rw [hsub]
                exact (h_corner_hit s' j hs'_lt (le_refl j)).mpr (Or.inr ⟨rfl, rfl⟩)
              change (pairFn v (ringV j (j * s' + (j - 1)),
                ringV (j + 1) ((j + 1) * s' + (j - 1 + 1)),
                ringV j (j * s' + (j - 1 + 1)))).toList = [(c₄, c₅)]
              rw [h_pair_3 (h_corner_miss s' (j - 1) hs'_lt (by omega) (by omega))
                (h_out_ne_v _) hi2]
              simp only [Option.toList_some, List.cons.injEq, and_true, Prod.mk.injEq, hsub]
              exact ⟨hW2 j (by omega), hW2 (j + 1) (by omega)⟩
            · intro k' hk' hk'ne
              have hk'_lt : k' < j := List.mem_range.mp hk'
              exact h_pair_none (h_corner_miss s' k' hs'_lt (by omega) (by omega))
                (h_out_ne_v _)
                (h_corner_miss s' (k' + 1) hs'_lt (by omega) (by omega))
          rw [h_up_s, h_dn_s, h_up_s', h_dn_s']
          exact List.Perm.refl _

      
      have hc01 : c₀ ≠ c₁ := (h_ringV_ne_of_add_lt (d := 1) (by omega) (by omega)).symm
      have hc05 : c₀ ≠ c₅ := by
        have heq : ringV (j + 1) ((j + 1) * s + 6 * (j + 1) - 1 + 1) = c₀ := by
          dsimp only [c₀, ringV]
          congr 1
          have : (j + 1) * s + 6 * (j + 1) - 1 + 1 = (j + 1) * s + 6 * (j + 1) := by omega
          rw [this, Nat.add_mod_right]
        rw [← heq]
        exact h_ringV_ne_of_add_lt (d := 1) (by omega) (by omega)
      have hc15 : c₁ ≠ c₅ := by
        have heq : ringV (j + 1) ((j + 1) * s + 6 * (j + 1) - 1 + 2) = c₁ := by
          dsimp only [c₁, ringV]
          congr 1
          have : (j + 1) * s + 6 * (j + 1) - 1 + 2 = ((j + 1) * s + 1) + 6 * (j + 1) := by omega
          rw [this, Nat.add_mod_right]
        rw [← heq]
        exact h_ringV_ne_of_add_lt (d := 2) (by omega) (by omega)
      have hc24 : c₂ ≠ c₄ := by
        have heq : ringV j (j * s + 6 * j - 1 + 2) = c₂ := by
          dsimp only [c₂, ringV]
          congr 1
          have : j * s + 6 * j - 1 + 2 = (j * s + 1) + 6 * j := by omega
          rw [this, Nat.add_mod_right]
        rw [← heq]
        exact h_ringV_ne_of_add_lt (d := 2) (by omega) (by omega)

      apply h_s1 cyc
      · apply h_inj6
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hc01, (h_ringV_ne_of_lt (by omega) (by omega)).symm,
          (h_ringV_ne_of_lt (by omega) (by omega)).symm,
          (h_ringV_ne_of_lt (by omega) (by omega)).symm, hc05⟩,
          ⟨(h_ringV_ne_of_lt (by omega) (by omega)).symm,
            (h_ringV_ne_of_lt (by omega) (by omega)).symm,
            (h_ringV_ne_of_lt (by omega) (by omega)).symm, hc15⟩,
          ⟨(h_ringV_ne_of_lt (by omega) (by omega)).symm, hc24,
            h_ringV_ne_of_lt (by omega) (by omega)⟩,
          ⟨h_ringV_ne_of_lt (by omega) (by omega),
            h_ringV_ne_of_lt (by omega) (by omega)⟩,
          h_ringV_ne_of_lt (by omega) (by omega)⟩
      · refine h_loc_perm.trans ((h_strip_j.append h_strip_j1).trans ?_)
        change List.Perm [(c₂, c₃), (c₃, c₄), (c₀, c₁), (c₁, c₂), (c₅, c₀), (c₄, c₅)]
          [(c₀, c₁), (c₁, c₂), (c₂, c₃), (c₃, c₄), (c₄, c₅), (c₅, c₀)]
        refine (List.perm_middle (l₁ := [(c₂, c₃), (c₃, c₄)]) (a := (c₀, c₁))
          (l₂ := [(c₁, c₂), (c₅, c₀), (c₄, c₅)])).trans ?_
        apply List.Perm.cons
        refine (List.perm_middle (l₁ := [(c₂, c₃), (c₃, c₄)]) (a := (c₁, c₂))
          (l₂ := [(c₅, c₀), (c₄, c₅)])).trans ?_
        apply List.Perm.cons
        apply List.Perm.cons
        apply List.Perm.cons
        exact List.perm_middle (l₁ := [(c₅, c₀)]) (a := (c₄, c₅)) (l₂ := [])

    · 
      have hk_lo : 1 ≤ k := by omega

      have h_nc_hit : ∀ (s'' m' : ℕ), s'' < 6 → m' ≤ j →
          (ringV j (j * s'' + m') = v ↔ s'' = s ∧ m' = k) := by
        intro s'' m' hs'' hm'
        constructor
        · intro hhit
          dsimp only [ringV] at hhit
          have hmod6 : (j * s'' + m') % (6 * j) = j * s + k := by omega
          have hmod_j : (j * s'' + m') % j = (j * s + k) % j := by
            have hdvd : j ∣ 6 * j := ⟨6, by ring⟩
            rw [← Nat.mod_mod_of_dvd (j * s'' + m') hdvd, hmod6]
          rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt] at hmod_j
          have hm'_ne_j : m' ≠ j := by
            rintro rfl
            rw [Nat.mod_self] at hmod_j
            omega
          have hm'_eq : m' = k := by
            have : m' % j = m' := Nat.mod_eq_of_lt (by omega)
            omega
          rw [hm'_eq] at hmod6 ⊢
          rw [Nat.mod_eq_of_lt (by nlinarith)] at hmod6
          have hs_eq : s'' = s := by nlinarith
          exact ⟨hs_eq, rfl⟩
        · rintro ⟨rfl, rfl⟩
          dsimp only [ringV]
          rw [Nat.mod_eq_of_lt (by nlinarith)]
          omega

      have h_nc_miss : ∀ (s'' m' : ℕ), s'' < 6 → m' ≤ j → ¬ (s'' = s ∧ m' = k) →
          ringV j (j * s'' + m') ≠ v := by
        intro s'' m' hs'' hm' hnot hhit
        exact hnot ((h_nc_hit s'' m' hs'' hm').mp hhit)

      let c₀ := ringV (j + 1) ((j + 1) * s + k)
      let c₁ := ringV (j + 1) ((j + 1) * s + k + 1)
      let c₂ := ringV j (j * s + k + 1)
      let c₃ := ringV (j - 1) ((j - 1) * s + k)
      let c₄ := ringV (j - 1) ((j - 1) * s + k - 1)
      let c₅ := ringV j (j * s + k - 1)
      let cyc : Fin 6 → ℕ := fun i => match i.val with
        | 0 => c₀ | 1 => c₁ | 2 => c₂ | 3 => c₃ | 4 => c₄ | _ => c₅

      
      have h_strip_j : List.Perm ((stripTris j).filterMap (pairFn v))
          [(c₄, c₅), (c₂, c₃), (c₃, c₄)] := by
        dsimp only [stripTris]
        rw [List.filterMap_flatMap,
          h_flatMap_unique (List.range 6) _ s List.nodup_range (List.mem_range.mpr hs_lt)]
        · rw [List.filterMap_append]
          have h_up_s : List.Perm ((upTris j s).filterMap (pairFn v)) [(c₄, c₅), (c₂, c₃)] := by
            dsimp only [upTris]
            rw [List.filterMap_map]
            refine (h_filterMap_two (List.range j) _ (k - 1) k List.nodup_range
              (List.mem_range.mpr (by omega)) (List.mem_range.mpr hk_lt) (by omega) ?_).trans ?_
            · intro k' hk' h1 h2
              have hk'_lt : k' < j := List.mem_range.mp hk'
              exact h_pair_none (h_in_ne_v _)
                (h_nc_miss s k' hs_lt (by omega) (by omega))
                (h_nc_miss s (k' + 1) hs_lt (by omega) (by omega))
            · dsimp only [Function.comp_apply]
              have hk_sub : k - 1 + 1 = k := by omega
              have ho2_a : ringV j (j * s + (k - 1 + 1)) = v := by
                rw [hk_sub]; exact (h_nc_hit s k hs_lt (by omega)).mpr ⟨rfl, rfl⟩
              have ho1_b : ringV j (j * s + k) = v :=
                (h_nc_hit s k hs_lt (by omega)).mpr ⟨rfl, rfl⟩
              change List.Perm
                ((pairFn v (ringV (j - 1) ((j - 1) * s + (k - 1)),
                  ringV j (j * s + (k - 1)),
                  ringV j (j * s + (k - 1 + 1)))).toList ++
                 (pairFn v (ringV (j - 1) ((j - 1) * s + k),
                  ringV j (j * s + k),
                  ringV j (j * s + (k + 1)))).toList)
                [(c₄, c₅), (c₂, c₃)]
              rw [h_pair_3 (h_in_ne_v _) (h_nc_miss s (k - 1) hs_lt (by omega) (by omega)) ho2_a,
                h_pair_2 (h_in_ne_v _) ho1_b]
              have heq_c4 : ringV (j - 1) ((j - 1) * s + (k - 1)) = c₄ := by
                dsimp only [c₄]; congr 1; omega
              have heq_c5 : ringV j (j * s + (k - 1)) = c₅ := by
                dsimp only [c₅]; congr 1; omega
              have heq_c2 : ringV j (j * s + (k + 1)) = c₂ := rfl
              rw [heq_c4, heq_c5, heq_c2]
              exact List.Perm.refl _
          have h_dn_s : (dnTris j s).filterMap (pairFn v) = [(c₃, c₄)] := by
            dsimp only [dnTris]
            rw [List.filterMap_map,
              h_filterMap_unique (List.range (j - 1)) _ (k - 1) List.nodup_range
                (List.mem_range.mpr (by omega))]
            · dsimp only [Function.comp_apply]
              have hk_sub : k - 1 + 1 = k := by omega
              have ho_a : ringV j (j * s + (k - 1 + 1)) = v := by
                rw [hk_sub]; exact (h_nc_hit s k hs_lt (by omega)).mpr ⟨rfl, rfl⟩
              change (pairFn v (ringV (j - 1) ((j - 1) * s + (k - 1)),
                ringV j (j * s + (k - 1 + 1)),
                ringV (j - 1) ((j - 1) * s + (k - 1 + 1)))).toList = [(c₃, c₄)]
              rw [h_pair_2 (h_in_ne_v _) ho_a]
              have heq_c4 : ringV (j - 1) ((j - 1) * s + (k - 1)) = c₄ := by
                dsimp only [c₄]; congr 1; omega
              rw [hk_sub, heq_c4]
              rfl
            · intro k' hk' hk'ne
              have hk'_lt : k' < j - 1 := List.mem_range.mp hk'
              exact h_pair_none (h_in_ne_v _)
                (h_nc_miss s (k' + 1) hs_lt (by omega) (by omega))
                (h_in_ne_v _)
          rw [h_dn_s]
          exact h_up_s.append_right [(c₃, c₄)]
        · intro s'' hs'' hs''ne
          have hs''_lt : s'' < 6 := List.mem_range.mp hs''
          rw [List.filterMap_append]
          have h_u : (upTris j s'').filterMap (pairFn v) = [] := by
            dsimp only [upTris]
            rw [List.filterMap_map, List.filterMap_eq_nil_iff]
            intro k' hk'
            have hk'_lt : k' < j := List.mem_range.mp hk'
            exact h_pair_none (h_in_ne_v _)
              (h_nc_miss s'' k' hs''_lt (by omega) (by omega))
              (h_nc_miss s'' (k' + 1) hs''_lt (by omega) (by omega))
          have h_d : (dnTris j s'').filterMap (pairFn v) = [] := by
            dsimp only [dnTris]
            rw [List.filterMap_map, List.filterMap_eq_nil_iff]
            intro k' hk'
            have hk'_lt : k' < j - 1 := List.mem_range.mp hk'
            exact h_pair_none (h_in_ne_v _)
              (h_nc_miss s'' (k' + 1) hs''_lt (by omega) (by omega))
              (h_in_ne_v _)
          rw [h_u, h_d, List.append_nil]

      
      have h_strip_j1 : List.Perm ((stripTris (j + 1)).filterMap (pairFn v))
          [(c₀, c₁), (c₅, c₀), (c₁, c₂)] := by
        dsimp only [stripTris]
        rw [List.filterMap_flatMap,
          h_flatMap_unique (List.range 6) _ s List.nodup_range (List.mem_range.mpr hs_lt)]
        · rw [List.filterMap_append]
          have h_up_s : (upTris (j + 1) s).filterMap (pairFn v) = [(c₀, c₁)] := by
            dsimp only [upTris, Nat.add_sub_cancel]
            rw [List.filterMap_map,
              h_filterMap_unique (List.range (j + 1)) _ k List.nodup_range
                (List.mem_range.mpr (by omega))]
            · dsimp only [Function.comp_apply]
              have hik : ringV j (j * s + k) = v :=
                (h_nc_hit s k hs_lt (by omega)).mpr ⟨rfl, rfl⟩
              change (pairFn v (ringV j (j * s + k),
                ringV (j + 1) ((j + 1) * s + k),
                ringV (j + 1) ((j + 1) * s + (k + 1)))).toList = [(c₀, c₁)]
              rw [h_pair_1 hik]
              rfl
            · intro k' hk' hk'ne
              have hk'_lt : k' < j + 1 := List.mem_range.mp hk'
              exact h_pair_none (h_nc_miss s k' hs_lt (by omega) (by omega))
                (h_out_ne_v _) (h_out_ne_v _)
          have h_dn_s : List.Perm ((dnTris (j + 1) s).filterMap (pairFn v)) [(c₅, c₀), (c₁, c₂)] := by
            dsimp only [dnTris, Nat.add_sub_cancel]
            rw [List.filterMap_map]
            refine (h_filterMap_two (List.range j) _ (k - 1) k List.nodup_range
              (List.mem_range.mpr (by omega)) (List.mem_range.mpr hk_lt) (by omega) ?_).trans ?_
            · intro k' hk' h1 h2
              have hk'_lt : k' < j := List.mem_range.mp hk'
              exact h_pair_none (h_nc_miss s k' hs_lt (by omega) (by omega))
                (h_out_ne_v _)
                (h_nc_miss s (k' + 1) hs_lt (by omega) (by omega))
            · dsimp only [Function.comp_apply]
              have hk_sub : k - 1 + 1 = k := by omega
              have hi2_a : ringV j (j * s + (k - 1 + 1)) = v := by
                rw [hk_sub]; exact (h_nc_hit s k hs_lt (by omega)).mpr ⟨rfl, rfl⟩
              have hi1_b : ringV j (j * s + k) = v :=
                (h_nc_hit s k hs_lt (by omega)).mpr ⟨rfl, rfl⟩
              change List.Perm
                ((pairFn v (ringV j (j * s + (k - 1)),
                  ringV (j + 1) ((j + 1) * s + (k - 1 + 1)),
                  ringV j (j * s + (k - 1 + 1)))).toList ++
                 (pairFn v (ringV j (j * s + k),
                  ringV (j + 1) ((j + 1) * s + (k + 1)),
                  ringV j (j * s + (k + 1)))).toList)
                [(c₅, c₀), (c₁, c₂)]
              rw [h_pair_3 (h_nc_miss s (k - 1) hs_lt (by omega) (by omega))
                (h_out_ne_v _) hi2_a, h_pair_1 hi1_b]
              have heq_c5 : ringV j (j * s + (k - 1)) = c₅ := by
                dsimp only [c₅]; congr 1; omega
              have heq_c0 : ringV (j + 1) ((j + 1) * s + (k - 1 + 1)) = c₀ := by
                dsimp only [c₀]; congr 1; omega
              rw [heq_c5, heq_c0]
              exact List.Perm.refl _
          rw [h_up_s]
          exact List.Perm.cons (c₀, c₁) h_dn_s
        · intro s'' hs'' hs''ne
          have hs''_lt : s'' < 6 := List.mem_range.mp hs''
          rw [List.filterMap_append]
          have h_u : (upTris (j + 1) s'').filterMap (pairFn v) = [] := by
            dsimp only [upTris, Nat.add_sub_cancel]
            rw [List.filterMap_map, List.filterMap_eq_nil_iff]
            intro k' hk'
            have hk'_lt : k' < j + 1 := List.mem_range.mp hk'
            exact h_pair_none (h_nc_miss s'' k' hs''_lt (by omega) (by omega))
              (h_out_ne_v _) (h_out_ne_v _)
          have h_d : (dnTris (j + 1) s'').filterMap (pairFn v) = [] := by
            dsimp only [dnTris, Nat.add_sub_cancel]
            rw [List.filterMap_map, List.filterMap_eq_nil_iff]
            intro k' hk'
            have hk'_lt : k' < j := List.mem_range.mp hk'
            exact h_pair_none (h_nc_miss s'' k' hs''_lt (by omega) (by omega))
              (h_out_ne_v _)
              (h_nc_miss s'' (k' + 1) hs''_lt (by omega) (by omega))
          rw [h_u, h_d, List.append_nil]

      
      have hc01 : c₀ ≠ c₁ := (h_ringV_ne_of_add_lt (d := 1) (by omega) (by omega)).symm
      have hc25 : c₂ ≠ c₅ := by
        have heq : ringV j ((j * s + k - 1) + 2) = c₂ := by
          dsimp only [c₂]; congr 1; omega
        rw [← heq]
        exact h_ringV_ne_of_add_lt (d := 2) (by omega) (by omega)
      have hc34 : c₃ ≠ c₄ := by
        have heq : ringV (j - 1) (((j - 1) * s + k - 1) + 1) = c₃ := by
          dsimp only [c₃]; congr 1; omega
        rw [← heq]
        exact h_ringV_ne_of_add_lt (d := 1) (by omega) (by omega)

      apply h_s1 cyc
      · apply h_inj6
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hc01, (h_ringV_ne_of_lt (by omega) (by omega)).symm,
          (h_ringV_ne_of_lt (by omega) (by omega)).symm,
          (h_ringV_ne_of_lt (by omega) (by omega)).symm,
          (h_ringV_ne_of_lt (by omega) (by omega)).symm⟩,
          ⟨(h_ringV_ne_of_lt (by omega) (by omega)).symm,
            (h_ringV_ne_of_lt (by omega) (by omega)).symm,
            (h_ringV_ne_of_lt (by omega) (by omega)).symm,
            (h_ringV_ne_of_lt (by omega) (by omega)).symm⟩,
          ⟨(h_ringV_ne_of_lt (by omega) (by omega)).symm,
            (h_ringV_ne_of_lt (by omega) (by omega)).symm, hc25⟩,
          ⟨hc34, h_ringV_ne_of_lt (by omega) (by omega)⟩,
          h_ringV_ne_of_lt (by omega) (by omega)⟩
      · refine h_loc_perm.trans ((h_strip_j.append h_strip_j1).trans ?_)
        change List.Perm [(c₄, c₅), (c₂, c₃), (c₃, c₄), (c₀, c₁), (c₅, c₀), (c₁, c₂)]
          [(c₀, c₁), (c₁, c₂), (c₂, c₃), (c₃, c₄), (c₄, c₅), (c₅, c₀)]
        refine (List.perm_middle (l₁ := [(c₄, c₅), (c₂, c₃), (c₃, c₄)]) (a := (c₀, c₁))
          (l₂ := [(c₅, c₀), (c₁, c₂)])).trans ?_
        apply List.Perm.cons
        refine (List.perm_middle (l₁ := [(c₄, c₅), (c₂, c₃), (c₃, c₄), (c₅, c₀)])
          (a := (c₁, c₂)) (l₂ := [])).trans ?_
        apply List.Perm.cons
        refine (List.perm_middle (l₁ := [(c₄, c₅)]) (a := (c₂, c₃))
          (l₂ := [(c₃, c₄), (c₅, c₀)])).trans ?_
        apply List.Perm.cons
        refine (List.perm_middle (l₁ := [(c₄, c₅)]) (a := (c₃, c₄))
          (l₂ := [(c₅, c₀)])).trans ?_
        exact List.Perm.refl _


theorem six_cycle_linear_sign_changes (R : ℕ) (hR : 2 ≤ R)
    (v : ℕ) (lk : List ℕ) (P₀ : ℕ → ℝ × ℝ) (X : ℕ → R3 × ℝ) (g : ℝ × ℝ)
    (hLen : lk.length = 6)
    (hCyc : ∀ k < 6,
      let u₁ := lk.getD k 0
      let u₂ := lk.getD ((k + 1) % 6) 0
      1 / (R : ℝ) ≤ polarRadius (P₀ u₁ - P₀ v) ∧
      polarRadius (P₀ u₁ - P₀ v) ≤ 3 / (2 * (R : ℝ)) ∧
      1 / (R : ℝ) ≤ polarRadius (P₀ u₂ - P₀ v) ∧
      polarRadius (P₀ u₂ - P₀ v) ≤ 3 / (2 * (R : ℝ)) ∧
      polarRadius (P₀ u₂ - P₀ u₁) ≤ 3 / (2 * (R : ℝ)) ∧
      3 / (4 * (R : ℝ) ^ 2) ≤
        ((P₀ u₁).1 - (P₀ v).1) * ((P₀ u₂).2 - (P₀ v).2) -
        ((P₀ u₁).2 - (P₀ v).2) * ((P₀ u₂).1 - (P₀ v).1))
    (hg : 0 < polarRadius g)
    (hNoise : ∀ u ∈ lk,
      |(X u).2 - (X v).2 - (g.1 * ((P₀ u).1 - (P₀ v).1) + g.2 * ((P₀ u).2 - (P₀ v).2))| ≤
        polarRadius g / (8 * (R : ℝ))) :
    ((List.range lk.length).filter (fun k =>
      let b1 := @decide ((X v).2 < (X (lk.getD k 0)).2) (Classical.propDecidable _)
      let b2 := @decide ((X v).2 < (X (lk.getD ((k + 1) % lk.length) 0)).2) (Classical.propDecidable _)
      b1 != b2)).length = 2 :=
by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
  let r_g : ℝ := polarRadius g
  have hr_g_pos : 0 < r_g := hg
  have hr_g_ne : r_g ≠ 0 := ne_of_gt hr_g_pos
  have hr_g_sq : r_g ^ 2 = g.1 ^ 2 + g.2 ^ 2 := by
    dsimp [r_g, polarRadius]
    exact Real.sq_sqrt (by positivity)
  let ghat : ℝ × ℝ := (g.1 / r_g, g.2 / r_g)
  have h_ghat_norm : ghat.1 ^ 2 + ghat.2 ^ 2 = 1 := by
    dsimp [ghat]
    rw [div_pow, div_pow, ← add_div, ← hr_g_sq, div_self (pow_ne_zero 2 hr_g_ne)]
  let u : Fin 6 → ℕ := fun k => lk.getD k.val 0
  let d : Fin 6 → ℝ × ℝ := fun k => P₀ (u k) - P₀ v
  let ρ : Fin 6 → ℝ := fun k => polarRadius (d k)
  let q : Fin 6 → ℝ × ℝ := fun k =>
    (ghat.1 * (d k).1 + ghat.2 * (d k).2, -ghat.2 * (d k).1 + ghat.1 * (d k).2)
  have hq_normSq : ∀ k : Fin 6, (q k).1 ^ 2 + (q k).2 ^ 2 = (ρ k) ^ 2 := by
    intro k
    have h1 : (q k).1 ^ 2 + (q k).2 ^ 2 =
        (ghat.1 ^ 2 + ghat.2 ^ 2) * ((d k).1 ^ 2 + (d k).2 ^ 2) := by
      dsimp [q]; ring
    have h2 : (ρ k) ^ 2 = (d k).1 ^ 2 + (d k).2 ^ 2 := by
      dsimp [ρ, polarRadius]
      exact Real.sq_sqrt (by positivity)
    rw [h1, h_ghat_norm, one_mul, h2]
  have hq_det : ∀ k₁ k₂ : Fin 6,
      (q k₁).1 * (q k₂).2 - (q k₁).2 * (q k₂).1 =
      (d k₁).1 * (d k₂).2 - (d k₁).2 * (d k₂).1 := by
    intro k₁ k₂
    calc (q k₁).1 * (q k₂).2 - (q k₁).2 * (q k₂).1
        = (ghat.1 ^ 2 + ghat.2 ^ 2) * ((d k₁).1 * (d k₂).2 - (d k₁).2 * (d k₂).1) := by
            dsimp [q]; ring
      _ = (d k₁).1 * (d k₂).2 - (d k₁).2 * (d k₂).1 := by rw [h_ghat_norm, one_mul]
  have hq_chordSq : ∀ k₁ k₂ : Fin 6,
      ((q k₂).1 - (q k₁).1) ^ 2 + ((q k₂).2 - (q k₁).2) ^ 2 =
      polarRadius (P₀ (u k₂) - P₀ (u k₁)) ^ 2 := by
    intro k₁ k₂
    have hd1 : (d k₂).1 - (d k₁).1 = (P₀ (u k₂)).1 - (P₀ (u k₁)).1 := by
      dsimp [d]; ring
    have hd2 : (d k₂).2 - (d k₁).2 = (P₀ (u k₂)).2 - (P₀ (u k₁)).2 := by
      dsimp [d]; ring
    have h1 : ((q k₂).1 - (q k₁).1) ^ 2 + ((q k₂).2 - (q k₁).2) ^ 2 =
        (ghat.1 ^ 2 + ghat.2 ^ 2) *
          (((d k₂).1 - (d k₁).1) ^ 2 + ((d k₂).2 - (d k₁).2) ^ 2) := by
      dsimp [q]; ring
    have h2 : polarRadius (P₀ (u k₂) - P₀ (u k₁)) ^ 2 =
        ((P₀ (u k₂)).1 - (P₀ (u k₁)).1) ^ 2 + ((P₀ (u k₂)).2 - (P₀ (u k₁)).2) ^ 2 := by
      unfold polarRadius
      dsimp only [Prod.fst_sub, Prod.snd_sub]
      exact Real.sq_sqrt (by positivity)
    rw [h1, h_ghat_norm, one_mul, hd1, hd2, h2]
  have hq_proj : ∀ k : Fin 6, r_g * (q k).1 = g.1 * (d k).1 + g.2 * (d k).2 := by
    intro k
    dsimp [q, ghat]
    calc r_g * (g.1 / r_g * (d k).1 + g.2 / r_g * (d k).2)
        = (r_g * (g.1 / r_g)) * (d k).1 + (r_g * (g.2 / r_g)) * (d k).2 := by ring
      _ = g.1 * (d k).1 + g.2 * (d k).2 := by
          rw [mul_div_cancel₀ _ hr_g_ne, mul_div_cancel₀ _ hr_g_ne]

  let nxt : Fin 6 → Fin 6 := fun k => ⟨(k.val + 1) % 6, by omega⟩
  have hρ_lb : ∀ k : Fin 6, 1 / (R : ℝ) ≤ ρ k := fun k => (hCyc k.val k.isLt).1
  have hρ_ub : ∀ k : Fin 6, ρ k ≤ 3 / (2 * (R : ℝ)) := fun k => (hCyc k.val k.isLt).2.1
  have hρ_pos : ∀ k : Fin 6, 0 < ρ k := by
    intro k
    have h1 : (0 : ℝ) < 1 / (R : ℝ) := by positivity
    linarith [hρ_lb k]
  have hρ_ne : ∀ k : Fin 6, ρ k ≠ 0 := fun k => ne_of_gt (hρ_pos k)
  have h_chord_sq : ∀ k : Fin 6,
      ((q (nxt k)).1 - (q k).1) ^ 2 + ((q (nxt k)).2 - (q k).2) ^ 2 ≤
      (3 / (2 * (R : ℝ))) ^ 2 := by
    intro k
    have hch : polarRadius (P₀ (u (nxt k)) - P₀ (u k)) ≤ 3 / (2 * (R : ℝ)) :=
      (hCyc k.val k.isLt).2.2.2.2.1
    have hch_nonneg : 0 ≤ polarRadius (P₀ (u (nxt k)) - P₀ (u k)) := by
      unfold polarRadius; positivity
    rw [hq_chordSq k (nxt k)]
    nlinarith
  have h_det_lb : ∀ k : Fin 6,
      3 / (4 * (R : ℝ) ^ 2) ≤ (q k).1 * (q (nxt k)).2 - (q k).2 * (q (nxt k)).1 := by
    intro k
    rw [hq_det k (nxt k)]
    simpa [d, u, nxt] using (hCyc k.val k.isLt).2.2.2.2.2

  let w : Fin 6 → ℝ × ℝ := fun k => ((q k).1 / ρ k, (q k).2 / ρ k)
  let c : Fin 6 → ℝ := fun k => (w k).1 * (w (nxt k)).1 + (w k).2 * (w (nxt k)).2
  let sn : Fin 6 → ℝ := fun k => (w k).1 * (w (nxt k)).2 - (w k).2 * (w (nxt k)).1
  have hw_norm : ∀ k : Fin 6, (w k).1 ^ 2 + (w k).2 ^ 2 = 1 := by
    intro k
    dsimp [w]
    rw [div_pow, div_pow, ← add_div, hq_normSq k, div_self (pow_ne_zero 2 (hρ_ne k))]
  have hcs_norm : ∀ k : Fin 6, (c k) ^ 2 + (sn k) ^ 2 = 1 := by
    intro k
    calc (c k) ^ 2 + (sn k) ^ 2
        = ((w k).1 ^ 2 + (w k).2 ^ 2) * ((w (nxt k)).1 ^ 2 + (w (nxt k)).2 ^ 2) := by
            dsimp [c, sn]; ring
      _ = 1 := by rw [hw_norm k, hw_norm (nxt k), mul_one]
  have hc_bounds : ∀ k : Fin 6, -1 ≤ c k ∧ c k ≤ 1 := by
    intro k
    constructor <;> nlinarith [hcs_norm k, sq_nonneg (sn k), sq_nonneg (c k + 1), sq_nonneg (c k - 1)]
  have hsn_lb : ∀ k : Fin 6, 1 / 3 ≤ sn k := by
    intro k
    have hρ1 : 0 < ρ k := hρ_pos k
    have hρ2 : 0 < ρ (nxt k) := hρ_pos (nxt k)
    have hprod_pos : 0 < ρ k * ρ (nxt k) := mul_pos hρ1 hρ2
    have hprod_ub : ρ k * ρ (nxt k) ≤ 9 / (4 * (R : ℝ) ^ 2) := by
      calc ρ k * ρ (nxt k)
          ≤ (3 / (2 * (R : ℝ))) * (3 / (2 * (R : ℝ))) :=
            mul_le_mul (hρ_ub k) (hρ_ub (nxt k)) (le_of_lt hρ2) (by positivity)
        _ = 9 / (4 * (R : ℝ) ^ 2) := by ring
    have hsn_eq : (ρ k * ρ (nxt k)) * sn k =
        (q k).1 * (q (nxt k)).2 - (q k).2 * (q (nxt k)).1 := by
      dsimp [sn, w]
      have hne1 := hρ_ne k
      have hne2 := hρ_ne (nxt k)
      field_simp [hne1, hne2]
    have h_ineq : (ρ k * ρ (nxt k)) * (1 / 3) ≤ (ρ k * ρ (nxt k)) * sn k := by
      calc (ρ k * ρ (nxt k)) * (1 / 3)
          ≤ (9 / (4 * (R : ℝ) ^ 2)) * (1 / 3) :=
            mul_le_mul_of_nonneg_right hprod_ub (by norm_num)
        _ = 3 / (4 * (R : ℝ) ^ 2) := by ring
        _ ≤ (q k).1 * (q (nxt k)).2 - (q k).2 * (q (nxt k)).1 := h_det_lb k
        _ = (ρ k * ρ (nxt k)) * sn k := hsn_eq.symm
    exact le_of_mul_le_mul_left h_ineq hprod_pos
  have hc_lb : ∀ k : Fin 6, -1 / 8 ≤ c k := by
    intro k
    have hρ1 : 0 < ρ k := hρ_pos k
    have hρ2 : 0 < ρ (nxt k) := hρ_pos (nxt k)
    have hprod_pos : 0 < ρ k * ρ (nxt k) := mul_pos hρ1 hρ2
    have hsq1 : (1 / (R : ℝ)) ^ 2 ≤ (q k).1 ^ 2 + (q k).2 ^ 2 := by
      rw [hq_normSq k]
      nlinarith [hρ_lb k, show (0 : ℝ) ≤ 1 / (R : ℝ) by positivity]
    have hsq2 : (1 / (R : ℝ)) ^ 2 ≤ (q (nxt k)).1 ^ 2 + (q (nxt k)).2 ^ 2 := by
      rw [hq_normSq (nxt k)]
      nlinarith [hρ_lb (nxt k), show (0 : ℝ) ≤ 1 / (R : ℝ) by positivity]
    have hpol : 2 * ((q k).1 * (q (nxt k)).1 + (q k).2 * (q (nxt k)).2) =
        ((q k).1 ^ 2 + (q k).2 ^ 2) + ((q (nxt k)).1 ^ 2 + (q (nxt k)).2 ^ 2) -
        (((q (nxt k)).1 - (q k).1) ^ 2 + ((q (nxt k)).2 - (q k).2) ^ 2) := by ring
    have hcomb : (1 / (R : ℝ)) ^ 2 + (1 / (R : ℝ)) ^ 2 - (3 / (2 * (R : ℝ))) ^ 2 =
        2 * (-1 / (8 * (R : ℝ) ^ 2)) := by ring
    have hdot_lb : -1 / (8 * (R : ℝ) ^ 2) ≤ (q k).1 * (q (nxt k)).1 + (q k).2 * (q (nxt k)).2 := by
      linarith [hsq1, hsq2, h_chord_sq k, hpol, hcomb]
    have hprod_lb : 1 / (R : ℝ) ^ 2 ≤ ρ k * ρ (nxt k) := by
      calc 1 / (R : ℝ) ^ 2
          = (1 / (R : ℝ)) * (1 / (R : ℝ)) := by ring
        _ ≤ ρ k * ρ (nxt k) :=
            mul_le_mul (hρ_lb k) (hρ_lb (nxt k)) (by positivity) (le_of_lt hρ1)
    have hc_eq : (ρ k * ρ (nxt k)) * c k =
        (q k).1 * (q (nxt k)).1 + (q k).2 * (q (nxt k)).2 := by
      dsimp [c, w]
      have hne1 := hρ_ne k
      have hne2 := hρ_ne (nxt k)
      field_simp [hne1, hne2]
    have h_ineq : (ρ k * ρ (nxt k)) * (-1 / 8) ≤ (ρ k * ρ (nxt k)) * c k := by
      have hflip : (ρ k * ρ (nxt k)) * (-1 / 8) ≤ -1 / (8 * (R : ℝ) ^ 2) := by
        have h_diff_nn : 0 ≤ (ρ k * ρ (nxt k) - 1 / (R : ℝ) ^ 2) * (1 / 8) :=
          mul_nonneg (by linarith) (by norm_num)
        have h_id : (1 / (R : ℝ) ^ 2) * (-1 / 8) = -1 / (8 * (R : ℝ) ^ 2) := by ring
        linarith
      linarith
    exact le_of_mul_le_mul_left h_ineq hprod_pos

  let α : ℝ × ℝ → ℝ := fun z =>
    if 0 ≤ z.2 then Real.arccos z.1 else 2 * Real.pi - Real.arccos z.1
  have hα_spec : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = 1 →
      0 ≤ α z ∧ α z < 2 * Real.pi ∧ Real.cos (α z) = z.1 ∧ Real.sin (α z) = z.2 := by
    intro z hz
    have hz1_lb : -1 ≤ z.1 := by nlinarith [sq_nonneg z.2, sq_nonneg (z.1 + 1)]
    have hz1_ub : z.1 ≤ 1 := by nlinarith [sq_nonneg z.2, sq_nonneg (z.1 - 1)]
    dsimp [α]
    split_ifs with hz2
    · refine ⟨Real.arccos_nonneg z.1, ?_, Real.cos_arccos hz1_lb hz1_ub, ?_⟩
      · linarith [Real.arccos_le_pi z.1, Real.pi_pos]
      · rw [Real.sin_arccos]
        have hsq : 1 - z.1 ^ 2 = z.2 ^ 2 := by linarith
        rw [hsq, Real.sqrt_sq hz2]
    · have hz2' : z.2 < 0 := lt_of_not_ge hz2
      have hz2_sq_pos : 0 < z.2 ^ 2 := sq_pos_of_neg hz2'
      have hz1_lt : z.1 < 1 := lt_of_not_ge fun hge => by nlinarith
      have harc_pos : 0 < Real.arccos z.1 := Real.arccos_pos.mpr hz1_lt
      have harc_le : Real.arccos z.1 ≤ Real.pi := Real.arccos_le_pi z.1
      refine ⟨by linarith [Real.pi_pos], by linarith, ?_, ?_⟩
      · rw [Real.cos_two_pi_sub, Real.cos_arccos hz1_lb hz1_ub]
      · rw [Real.sin_two_pi_sub, Real.sin_arccos]
        have hsq : 1 - z.1 ^ 2 = (-z.2) ^ 2 := by nlinarith
        have hneg_nonneg : 0 ≤ -z.2 := by linarith
        rw [hsq, Real.sqrt_sq hneg_nonneg]
        ring

  obtain ⟨s, _, hs_min_univ⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin 6)) (fun k => α (w k)) Finset.univ_nonempty
  have hs_min : ∀ k : Fin 6, α (w s) ≤ α (w k) := fun k => hs_min_univ k (Finset.mem_univ k)
  let idx : ℕ → Fin 6 := fun j => ⟨(s.val + j) % 6, by omega⟩
  have hidx_zero : idx 0 = s := by
    ext; dsimp [idx]; omega
  have hidx_six : idx 6 = s := by
    ext; dsimp [idx]; omega
  have hidx_succ : ∀ j : ℕ, nxt (idx j) = idx (j + 1) := by
    intro j; ext; dsimp [nxt, idx]; omega
  let δ : ℕ → ℝ := fun j => Real.arccos (c (idx j))
  let ϑ : ℕ → ℝ := fun j => Nat.rec (α (w s)) (fun m acc => acc + δ m) j
  have hϑ_zero : ϑ 0 = α (w s) := rfl
  have hϑ_succ : ∀ j : ℕ, ϑ (j + 1) = ϑ j + δ j := fun _ => rfl
  have hδ_cos : ∀ j : ℕ, Real.cos (δ j) = c (idx j) := by
    intro j
    exact Real.cos_arccos (hc_bounds (idx j)).1 (hc_bounds (idx j)).2
  have hδ_sin : ∀ j : ℕ, Real.sin (δ j) = sn (idx j) := by
    intro j
    dsimp [δ]
    rw [Real.sin_arccos]
    have hsq : 1 - (c (idx j)) ^ 2 = (sn (idx j)) ^ 2 := by linarith [hcs_norm (idx j)]
    have hsn_nn : 0 ≤ sn (idx j) := by linarith [hsn_lb (idx j)]
    rw [hsq, Real.sqrt_sq hsn_nn]
  have hϑ_trig : ∀ j : ℕ, Real.cos (ϑ j) = (w (idx j)).1 ∧ Real.sin (ϑ j) = (w (idx j)).2 := by
    intro j
    induction j with
    | zero =>
        rw [hϑ_zero, hidx_zero]
        exact ⟨(hα_spec (w s) (hw_norm s)).2.2.1, (hα_spec (w s) (hw_norm s)).2.2.2⟩
    | succ j ih =>
        rw [hϑ_succ j, Real.cos_add, Real.sin_add, ih.1, ih.2, hδ_cos j, hδ_sin j, ← hidx_succ j]
        constructor
        · calc (w (idx j)).1 * c (idx j) - (w (idx j)).2 * sn (idx j)
              = ((w (idx j)).1 ^ 2 + (w (idx j)).2 ^ 2) * (w (nxt (idx j))).1 := by
                  dsimp [c, sn]; ring
            _ = (w (nxt (idx j))).1 := by rw [hw_norm (idx j), one_mul]
        · calc (w (idx j)).2 * c (idx j) + (w (idx j)).1 * sn (idx j)
              = ((w (idx j)).1 ^ 2 + (w (idx j)).2 ^ 2) * (w (nxt (idx j))).2 := by
                  dsimp [c, sn]; ring
            _ = (w (nxt (idx j))).2 := by rw [hw_norm (idx j), one_mul]

  let αp : ℝ := Real.arccos (1 / 8)
  have hcos_α : Real.cos αp = 1 / 8 := Real.cos_arccos (by norm_num) (by norm_num)
  have hα_gt : Real.pi / 3 < αp := by
    have h1 : Real.arccos (1 / 2) < αp :=
      Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    have h2 : Real.arccos (1 / 2) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three]
      exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith
  have hα_lt : αp < Real.pi / 2 := by
    have h1 : αp < Real.arccos 0 :=
      Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    rw [Real.arccos_zero] at h1
    exact h1
  have hδ_lb : ∀ j : ℕ, Real.pi - 2 * αp < δ j := by
    intro j
    have hcos_gap : Real.cos (Real.pi - 2 * αp) = 31 / 32 := by
      rw [Real.cos_pi_sub, Real.cos_two_mul, hcos_α]
      norm_num
    have harc_gap : Real.arccos (31 / 32) = Real.pi - 2 * αp := by
      rw [← hcos_gap]
      exact Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])
    have hc_lt : c (idx j) < 31 / 32 :=
      lt_of_not_ge fun hge => by nlinarith [hcs_norm (idx j), hsn_lb (idx j)]
    rw [← harc_gap]
    exact Real.arccos_lt_arccos (hc_bounds (idx j)).1 hc_lt (by norm_num)
  have hδ_ub : ∀ j : ℕ, δ j < 2 * Real.pi / 3 := by
    intro j
    have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have h_eq : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [h_eq, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    have harc_2pi3 : Real.arccos (-1 / 2) = 2 * Real.pi / 3 := by
      rw [← hcos_2pi3]
      exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [← harc_2pi3]
    exact Real.arccos_lt_arccos (by norm_num) (by linarith [hc_lb (idx j)]) (hc_bounds (idx j)).2

  have hϑ6_expand : ϑ 6 = ϑ 0 + δ 0 + δ 1 + δ 2 + δ 3 + δ 4 + δ 5 := by
    simp only [hϑ_succ]
  have h_wind : ϑ 6 = ϑ 0 + 2 * Real.pi := by
    have h_diff_gt : -(2 * Real.pi) < (ϑ 6 - ϑ 0) - 2 * Real.pi := by
      linarith [hϑ6_expand, hδ_lb 0, hδ_lb 1, hδ_lb 2, hδ_lb 3, hδ_lb 4, hδ_lb 5, hα_lt]
    have h_diff_lt : (ϑ 6 - ϑ 0) - 2 * Real.pi < 2 * Real.pi := by
      linarith [hϑ6_expand, hδ_ub 0, hδ_ub 1, hδ_ub 2, hδ_ub 3, hδ_ub 4, hδ_ub 5]
    have h_cos_one : Real.cos ((ϑ 6 - ϑ 0) - 2 * Real.pi) = 1 := by
      rw [Real.cos_sub_two_pi, Real.cos_sub, (hϑ_trig 6).1, (hϑ_trig 0).1,
          (hϑ_trig 6).2, (hϑ_trig 0).2, hidx_six, hidx_zero]
      linarith [hw_norm s]
    have h_zero : (ϑ 6 - ϑ 0) - 2 * Real.pi = 0 :=
      (Real.cos_eq_one_iff_of_lt_of_lt h_diff_gt h_diff_lt).mp h_cos_one
    linarith
  have hϑ_le_add : ∀ m d : ℕ, ϑ m ≤ ϑ (m + d) := by
    intro m d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [← Nat.add_assoc, hϑ_succ (m + d)]
        linarith [ih, hδ_lb (m + d), hα_lt]
  have hϑ_mono : ∀ m₁ m₂ : ℕ, m₁ < m₂ → ϑ m₁ + (Real.pi - 2 * αp) < ϑ m₂ := by
    intro m₁ m₂ hlt
    have hm_eq : m₂ = (m₁ + 1) + (m₂ - (m₁ + 1)) := by omega
    have h1 : ϑ m₁ + (Real.pi - 2 * αp) < ϑ (m₁ + 1) := by
      rw [hϑ_succ m₁]
      linarith [hδ_lb m₁]
    have h2 : ϑ (m₁ + 1) ≤ ϑ m₂ := by
      rw [hm_eq]
      exact hϑ_le_add (m₁ + 1) (m₂ - (m₁ + 1))
    linarith
  have hϑ_eq_α : ∀ j < 6, ϑ j = α (w (idx j)) := by
    intro j hj
    have h0_le_j : ϑ 0 ≤ ϑ j := by
      simpa using hϑ_le_add 0 j
    have hj_lt_6 : ϑ j < ϑ 6 := by
      linarith [hϑ_mono j 6 hj, hα_lt]
    have hαs_spec := hα_spec (w s) (hw_norm s)
    have hαj_spec := hα_spec (w (idx j)) (hw_norm (idx j))
    have hmin_j : ϑ 0 ≤ α (w (idx j)) := by
      rw [hϑ_zero]
      exact hs_min (idx j)
    have h_diff_gt : -(2 * Real.pi) < ϑ j - α (w (idx j)) := by
      linarith [hϑ_zero, hαs_spec.1, h0_le_j, hαj_spec.2.1]
    have h_diff_lt : ϑ j - α (w (idx j)) < 2 * Real.pi := by
      linarith [hj_lt_6, h_wind, hmin_j]
    have h_cos_one : Real.cos (ϑ j - α (w (idx j))) = 1 := by
      rw [Real.cos_sub, (hϑ_trig j).1, hαj_spec.2.2.1, (hϑ_trig j).2, hαj_spec.2.2.2]
      linarith [hw_norm (idx j)]
    have h_zero : ϑ j - α (w (idx j)) = 0 :=
      (Real.cos_eq_one_iff_of_lt_of_lt h_diff_gt h_diff_lt).mp h_cos_one
    linarith
  have hϑ_bounds : ∀ j < 6, 0 ≤ ϑ j ∧ ϑ j < 2 * Real.pi := by
    intro j hj
    rw [hϑ_eq_α j hj]
    exact ⟨(hα_spec (w (idx j)) (hw_norm (idx j))).1,
           (hα_spec (w (idx j)) (hw_norm (idx j))).2.1⟩

  let f : Fin 6 → Bool := fun k =>
    @decide ((X v).2 < (X (u k)).2) (Classical.propDecidable _)
  have h_height_bd : ∀ k : Fin 6,
      r_g * (ρ k * (w k).1) - r_g / (8 * (R : ℝ)) ≤ (X (u k)).2 - (X v).2 ∧
      (X (u k)).2 - (X v).2 ≤ r_g * (ρ k * (w k).1) + r_g / (8 * (R : ℝ)) := by
    intro k
    have hk_lt : k.val < lk.length := by omega
    have hu_mem : u k ∈ lk := by
      dsimp [u]
      rw [List.getD_eq_getElem _ _ hk_lt]
      exact List.getElem_mem hk_lt
    have hn := abs_le.mp (hNoise (u k) hu_mem)
    have hlin : g.1 * ((P₀ (u k)).1 - (P₀ v).1) + g.2 * ((P₀ (u k)).2 - (P₀ v).2) =
        r_g * (ρ k * (w k).1) := by
      have h1 : g.1 * ((P₀ (u k)).1 - (P₀ v).1) + g.2 * ((P₀ (u k)).2 - (P₀ v).2) =
          r_g * (q k).1 := by
        simpa [d] using (hq_proj k).symm
      have h2 : ρ k * (w k).1 = (q k).1 := by
        dsimp [w]
        exact mul_div_cancel₀ (q k).1 (hρ_ne k)
      rw [h1, h2]
    dsimp [r_g] at hn ⊢
    constructor <;> linarith
  have hz_pos_of_cos : ∀ j < 6, 1 / 8 < Real.cos (ϑ j) → f (idx j) = true := by
    intro j _ hcos
    have hρ_ge : 1 / (R : ℝ) ≤ ρ (idx j) := hρ_lb (idx j)
    have hcos_pos : 0 < Real.cos (ϑ j) := by linarith
    have h1 : (1 / (R : ℝ)) * (1 / 8) < (1 / (R : ℝ)) * Real.cos (ϑ j) :=
      mul_lt_mul_of_pos_left hcos (by positivity)
    have h2 : (1 / (R : ℝ)) * Real.cos (ϑ j) ≤ ρ (idx j) * Real.cos (ϑ j) :=
      mul_le_mul_of_nonneg_right hρ_ge (le_of_lt hcos_pos)
    have h3 : r_g / (8 * (R : ℝ)) < r_g * (ρ (idx j) * Real.cos (ϑ j)) := by
      have heq : r_g / (8 * (R : ℝ)) = r_g * ((1 / (R : ℝ)) * (1 / 8)) := by ring
      rw [heq]
      exact mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 h2) hr_g_pos
    have hbd := (h_height_bd (idx j)).1
    rw [← (hϑ_trig j).1] at hbd
    have hlt : (X v).2 < (X (u (idx j))).2 := by linarith
    dsimp [f]
    exact @decide_eq_true _ (Classical.propDecidable _) hlt
  have hz_neg_of_cos : ∀ j < 6, Real.cos (ϑ j) ≤ -1 / 8 → f (idx j) = false := by
    intro j _ hcos
    have hρ_ge : 1 / (R : ℝ) ≤ ρ (idx j) := hρ_lb (idx j)
    have h1 : ρ (idx j) * Real.cos (ϑ j) ≤ -1 / (8 * (R : ℝ)) := by
      have hprod_nn : 0 ≤ (ρ (idx j) - 1 / (R : ℝ)) * (-Real.cos (ϑ j)) :=
        mul_nonneg (by linarith) (by linarith)
      have heq : (1 / (R : ℝ)) * (-1 / 8) = -1 / (8 * (R : ℝ)) := by ring
      have hstep : (1 / (R : ℝ)) * Real.cos (ϑ j) ≤ (1 / (R : ℝ)) * (-1 / 8) :=
        mul_le_mul_of_nonneg_left hcos (by positivity)
      nlinarith
    have h2 : r_g * (ρ (idx j) * Real.cos (ϑ j)) ≤ -(r_g / (8 * (R : ℝ))) := by
      have heq : -(r_g / (8 * (R : ℝ))) = r_g * (-1 / (8 * (R : ℝ))) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left h1 (le_of_lt hr_g_pos)
    have hbd := (h_height_bd (idx j)).2
    rw [← (hϑ_trig j).1] at hbd
    have hnlt : ¬ ((X v).2 < (X (u (idx j))).2) := by linarith
    dsimp [f]
    exact @decide_eq_false _ (Classical.propDecidable _) hnlt
  have hz_left : ∀ j < 6, ϑ j < αp → f (idx j) = true := by
    intro j hj hlt
    have hb := hϑ_bounds j hj
    have hcos : 1 / 8 < Real.cos (ϑ j) := by
      rw [← hcos_α]
      exact Real.strictAntiOn_cos ⟨hb.1, by linarith [hα_lt, Real.pi_pos]⟩
        ⟨by linarith [hα_gt, Real.pi_pos], by linarith [hα_lt, Real.pi_pos]⟩ hlt
    exact hz_pos_of_cos j hj hcos
  have hz_right : ∀ j < 6, 2 * Real.pi - αp < ϑ j → f (idx j) = true := by
    intro j hj hgt
    have hb := hϑ_bounds j hj
    have hcos : 1 / 8 < Real.cos (ϑ j) := by
      rw [← hcos_α, ← Real.cos_two_pi_sub (ϑ j)]
      exact Real.strictAntiOn_cos ⟨by linarith, by linarith [hα_lt, Real.pi_pos]⟩
        ⟨by linarith [hα_gt, Real.pi_pos], by linarith [hα_lt, Real.pi_pos]⟩ (by linarith)
    exact hz_pos_of_cos j hj hcos
  have hz_mid : ∀ j < 6, Real.pi - αp ≤ ϑ j → ϑ j ≤ Real.pi + αp → f (idx j) = false := by
    intro j hj hlo hhi
    have hb := hϑ_bounds j hj
    have hcos_pi_sub : Real.cos (Real.pi - αp) = -1 / 8 := by
      rw [Real.cos_pi_sub, hcos_α]; ring
    have hcos : Real.cos (ϑ j) ≤ -1 / 8 := by
      rcases le_or_gt (ϑ j) Real.pi with hle | hgt
      · rw [← hcos_pi_sub]
        exact Real.antitoneOn_cos
          ⟨by linarith [hα_lt, Real.pi_pos], by linarith [hα_gt, Real.pi_pos]⟩
          ⟨hb.1, hle⟩ hlo
      · rw [← hcos_pi_sub, ← Real.cos_two_pi_sub (ϑ j)]
        exact Real.antitoneOn_cos
          ⟨by linarith [hα_lt, Real.pi_pos], by linarith [hα_gt, Real.pi_pos]⟩
          ⟨by linarith, by linarith⟩ (by linarith)
    exact hz_neg_of_cos j hj hcos

  have h_end : f s = true ∨ f (idx 5) = true := by
    by_contra hne
    have hne' := not_or.mp hne
    have hf0 : f (idx 0) = false := by
      rw [hidx_zero]
      exact Bool.eq_false_iff.mpr hne'.1
    have hf5 : f (idx 5) = false := Bool.eq_false_iff.mpr hne'.2
    have h0_ge : αp ≤ ϑ 0 :=
      le_of_not_gt fun hlt => Bool.false_ne_true (hf0.symm.trans (hz_left 0 (by omega) hlt))
    have h5_le : ϑ 5 ≤ 2 * Real.pi - αp :=
      le_of_not_gt fun hgt => Bool.false_ne_true (hf5.symm.trans (hz_right 5 (by omega) hgt))
    have h6_step : ϑ 6 = ϑ 5 + δ 5 := hϑ_succ 5
    linarith [h_wind, h6_step, hδ_ub 5, hα_gt]
  have h_ex_false : ∃ k : Fin 6, f k = false := by
    by_contra hall
    have hall' := not_exists.mp hall
    have h_not_mid : ∀ j < 6, ϑ j < Real.pi - αp ∨ Real.pi + αp < ϑ j := by
      intro j hj
      rcases lt_or_ge (ϑ j) (Real.pi - αp) with hlo | hlo
      · exact Or.inl hlo
      · rcases lt_or_ge (Real.pi + αp) (ϑ j) with hhi | hhi
        · exact Or.inr hhi
        · exact False.elim (hall' (idx j) (hz_mid j hj hlo hhi))
    have h6_step : ϑ 6 = ϑ 5 + δ 5 := hϑ_succ 5
    have h0_lt : ϑ 0 < Real.pi - αp := by
      have h0_ub : ϑ 0 < Real.pi + αp := by
        linarith [h_wind, h6_step, (hϑ_bounds 5 (by omega)).2, hδ_ub 5, hα_gt, Real.pi_pos]
      rcases h_not_mid 0 (by omega) with h | h
      · exact h
      · linarith
    have h_step_lt : ∀ j < 5, ϑ j < Real.pi - αp → ϑ (j + 1) < Real.pi - αp := by
      intro j hj hlt
      have h_ub : ϑ (j + 1) < Real.pi + αp := by
        rw [hϑ_succ j]
        linarith [hδ_ub j, hα_gt]
      rcases h_not_mid (j + 1) (by omega) with h | h
      · exact h
      · linarith
    have h1_lt : ϑ 1 < Real.pi - αp := h_step_lt 0 (by omega) h0_lt
    have h2_lt : ϑ 2 < Real.pi - αp := h_step_lt 1 (by omega) h1_lt
    have h3_lt : ϑ 3 < Real.pi - αp := h_step_lt 2 (by omega) h2_lt
    have h4_lt : ϑ 4 < Real.pi - αp := h_step_lt 3 (by omega) h3_lt
    have h5_lt : ϑ 5 < Real.pi - αp := h_step_lt 4 (by omega) h4_lt
    linarith [h_wind, h6_step, (hϑ_bounds 0 (by omega)).1, hδ_ub 5, hα_gt, Real.pi_pos]
  have h_no_ftf : ∀ a b c_idx : ℕ, a < b → b < c_idx → c_idx < 6 →
      ¬ (f (idx a) = false ∧ f (idx b) = true ∧ f (idx c_idx) = false) := by
    intro a b c_idx hab hbc hc6 ⟨ha, hb, hc⟩
    have ha_ge : αp ≤ ϑ a :=
      le_of_not_gt fun hlt => Bool.false_ne_true (ha.symm.trans (hz_left a (by omega) hlt))
    have hc_le : ϑ c_idx ≤ 2 * Real.pi - αp :=
      le_of_not_gt fun hgt => Bool.false_ne_true (hc.symm.trans (hz_right c_idx hc6 hgt))
    have hb_out : ϑ b < Real.pi - αp ∨ Real.pi + αp < ϑ b := by
      rcases lt_or_ge (ϑ b) (Real.pi - αp) with hlo | hlo
      · exact Or.inl hlo
      · rcases lt_or_ge (Real.pi + αp) (ϑ b) with hhi | hhi
        · exact Or.inr hhi
        · exact False.elim (Bool.false_ne_true ((hz_mid b (by omega) hlo hhi).symm.trans hb))
    rcases hb_out with hb_lo | hb_hi
    · linarith [hϑ_mono a b hab]
    · linarith [hϑ_mono b c_idx hbc]

  let getB : List Bool → ℕ → Bool := fun bs k => bs.getD (k % 6) false
  let checkValid6 : List Bool → ℕ → Bool := fun bs s0 =>
    !( (getB bs s0 || getB bs (s0 + 5)) &&
       (List.range 6).any (fun j => !getB bs j) &&
       (List.range 6).all (fun a =>
         (List.range 6).all (fun b =>
           (List.range 6).all (fun c0 =>
             !(decide (a < b) && decide (b < c0) &&
               !getB bs (s0 + a) && getB bs (s0 + b) && !getB bs (s0 + c0))))) ) ||
    (((List.range 6).filter (fun m => getB bs m != getB bs (m + 1))).length == 2)
  have h_checkAll6 :
      (allBoolLists 6).all (fun bs => (List.range 6).all (fun s0 => checkValid6 bs s0)) = true :=
    rfl
  have h_mem_step : ∀ (k : ℕ) (b : Bool) (xs : List Bool),
      xs ∈ allBoolLists k → (b :: xs) ∈ allBoolLists (k + 1) := by
    intro k b xs hxs
    cases b
    · exact List.mem_append_left _ (List.mem_map_of_mem hxs)
    · exact List.mem_append_right _ (List.mem_map_of_mem hxs)
  let bs : List Bool :=
    [f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩,
     f ⟨3, by omega⟩, f ⟨4, by omega⟩, f ⟨5, by omega⟩]
  have hbs_mem : bs ∈ allBoolLists 6 :=
    h_mem_step 5 _ _ (h_mem_step 4 _ _ (h_mem_step 3 _ _
      (h_mem_step 2 _ _ (h_mem_step 1 _ _ (h_mem_step 0 _ [] (by simp [allBoolLists]))))))
  have h_bs_getD : ∀ (m : ℕ) (hm : m < 6), bs.getD m false = f ⟨m, hm⟩ := by
    intro m hm
    dsimp [bs]
    interval_cases m <;> rfl
  have h_getB_eq : ∀ k : ℕ, getB bs k = f ⟨k % 6, by omega⟩ :=
    fun k => h_bs_getD (k % 6) (Nat.mod_lt k (by omega))
  have h_valid_bs : checkValid6 bs s.val = true := by
    have h1 := List.all_eq_true.mp h_checkAll6 bs hbs_mem
    exact List.all_eq_true.mp h1 s.val (List.mem_range.mpr s.isLt)
  have hb_end : (getB bs s.val || getB bs (s.val + 5)) = true := by
    rw [h_getB_eq s.val, h_getB_eq (s.val + 5)]
    have hs_eq : (⟨s.val % 6, by omega⟩ : Fin 6) = s := by
      ext; exact Nat.mod_eq_of_lt s.isLt
    rw [hs_eq]
    change (f s || f (idx 5)) = true
    rcases h_end with h | h <;> simp [h]
  have hb_any : (List.range 6).any (fun j => !getB bs j) = true := by
    obtain ⟨k0, hk0⟩ := h_ex_false
    rw [List.any_eq_true]
    refine ⟨k0.val, List.mem_range.mpr k0.isLt, ?_⟩
    rw [h_getB_eq k0.val]
    have hk_eq : (⟨k0.val % 6, by omega⟩ : Fin 6) = k0 := by
      ext; exact Nat.mod_eq_of_lt k0.isLt
    rw [hk_eq, hk0]
    rfl
  have hb_all : (List.range 6).all (fun a =>
      (List.range 6).all (fun b =>
        (List.range 6).all (fun c0 =>
          !(decide (a < b) && decide (b < c0) &&
            !getB bs (s.val + a) && getB bs (s.val + b) && !getB bs (s.val + c0))))) = true := by
    rw [List.all_eq_true]
    intro a _
    rw [List.all_eq_true]
    intro b _
    rw [List.all_eq_true]
    intro c0 hc0
    have hc6 : c0 < 6 := List.mem_range.mp hc0
    rw [h_getB_eq (s.val + a), h_getB_eq (s.val + b), h_getB_eq (s.val + c0)]
    change !(decide (a < b) && decide (b < c0) &&
      !f (idx a) && f (idx b) && !f (idx c0)) = true
    by_cases hab : a < b
    · by_cases hbc : b < c0
      · have hnot := h_no_ftf a b c0 hab hbc hc6
        simp only [decide_eq_true hab, decide_eq_true hbc, Bool.true_and]
        cases hfa : f (idx a) <;> cases hfb : f (idx b) <;> cases hfc : f (idx c0) <;>
          simp_all
      · simp [hbc]
    · simp [hab]
  dsimp only [checkValid6] at h_valid_bs
  rw [hb_end, hb_any, hb_all] at h_valid_bs
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h_valid_bs
  rw [hLen]
  have h_filt_eq :
      (List.range 6).filter (fun k =>
        let b1 := @decide ((X v).2 < (X (lk.getD k 0)).2) (Classical.propDecidable _)
        let b2 := @decide ((X v).2 < (X (lk.getD ((k + 1) % 6) 0)).2) (Classical.propDecidable _)
        b1 != b2) =
      (List.range 6).filter (fun m => getB bs m != getB bs (m + 1)) := by
    apply List.filter_congr
    intro m hm
    have hm6 : m < 6 := List.mem_range.mp hm
    have hm_mod : m % 6 = m := Nat.mod_eq_of_lt hm6
    rw [h_getB_eq m, h_getB_eq (m + 1)]
    dsimp [f, u]
    simp only [hm_mod]
  rw [h_filt_eq]
  exact h_valid_bs


theorem hex_polar_mesh_geometry (R : ℕ) (θ₀ : ℝ) (hR : 2 ≤ R) :
    HexPolarMeshSpec R θ₀ :=
by
  let rot₂ : ℝ → ((ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := fun θ =>
    { toFun := fun z => (z.1 * Real.cos θ - z.2 * Real.sin θ, z.1 * Real.sin θ + z.2 * Real.cos θ)
      map_add' := by intro x y; ext <;> simp <;> ring
      map_smul' := by intro c x; ext <;> simp <;> ring }
  have h_rot_fst : ∀ θ : ℝ, ∀ z : ℝ × ℝ, (rot₂ θ z).1 = z.1 * Real.cos θ - z.2 * Real.sin θ :=
    fun _ _ => rfl
  have h_rot_snd : ∀ θ : ℝ, ∀ z : ℝ × ℝ, (rot₂ θ z).2 = z.1 * Real.sin θ + z.2 * Real.cos θ :=
    fun _ _ => rfl
  have h_rot_pt : ∀ u : ℕ, hexPolarPoint R θ₀ u = rot₂ θ₀ (hexPolarPoint R 0 u) := by
    intro u
    unfold hexPolarPoint
    split_ifs with hu
    · ext <;> simp [h_rot_fst, h_rot_snd]
    · dsimp only
      ext <;> simp only [h_rot_fst, h_rot_snd, zero_add, Real.cos_add, Real.sin_add] <;> ring
  have h_rot_inv : ∀ θ : ℝ, ∀ z : ℝ × ℝ, rot₂ (-θ) (rot₂ θ z) = z := by
    intro θ z
    ext
    · calc (rot₂ (-θ) (rot₂ θ z)).1
          = z.1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
              simp only [h_rot_fst, h_rot_snd, Real.cos_neg, Real.sin_neg]; ring
        _ = z.1 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    · calc (rot₂ (-θ) (rot₂ θ z)).2
          = z.2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
              simp only [h_rot_fst, h_rot_snd, Real.cos_neg, Real.sin_neg]; ring
        _ = z.2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have h_rot_normSq : ∀ θ : ℝ, ∀ z : ℝ × ℝ,
      (rot₂ θ z).1 ^ 2 + (rot₂ θ z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
    intro θ z
    calc (rot₂ θ z).1 ^ 2 + (rot₂ θ z).2 ^ 2
        = (z.1 ^ 2 + z.2 ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
            simp only [h_rot_fst, h_rot_snd]; ring
      _ = z.1 ^ 2 + z.2 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have h_rot_radius : ∀ θ : ℝ, ∀ z : ℝ × ℝ, polarRadius (rot₂ θ z) = polarRadius z := by
    intro θ z
    unfold polarRadius
    rw [h_rot_normSq]
  have h_radius_sub_comm : ∀ x y : ℝ × ℝ, polarRadius (x - y) = polarRadius (y - x) := by
    intro x y
    unfold polarRadius
    congr 1
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  have h_rot_det : ∀ θ : ℝ, ∀ u v : ℝ × ℝ,
      (rot₂ θ u).1 * (rot₂ θ v).2 - (rot₂ θ u).2 * (rot₂ θ v).1 = u.1 * v.2 - u.2 * v.1 := by
    intro θ u v
    calc (rot₂ θ u).1 * (rot₂ θ v).2 - (rot₂ θ u).2 * (rot₂ θ v).1
        = (u.1 * v.2 - u.2 * v.1) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
            simp only [h_rot_fst, h_rot_snd]; ring
      _ = u.1 * v.2 - u.2 * v.1 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have h_rot_eval : ∀ t : ℕ × ℕ × ℕ, ∀ w : ℝ × ℝ × ℝ,
      plEvalDom (hexPolarPoint R θ₀) t w = rot₂ θ₀ (plEvalDom (hexPolarPoint R 0) t w) := by
    intro t w
    unfold plEvalDom
    simp only [h_rot_pt, map_add, map_smul]
  have h_real_eq : hexPolarRealization R θ₀ = (rot₂ θ₀) '' (hexPolarRealization R 0) := by
    ext z
    constructor
    · rintro ⟨t, ht, w, hw, rfl⟩
      refine ⟨plEvalDom (hexPolarPoint R 0) t w, ⟨t, ht, w, hw, rfl⟩, ?_⟩
      exact (h_rot_eval t w).symm
    · rintro ⟨z₀, ⟨t, ht, w, hw, rfl⟩, rfl⟩
      exact ⟨t, ht, w, hw, (h_rot_eval t w).symm⟩
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    have : 0 < R := by omega
    exact Nat.cast_pos.mpr this
  have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
  obtain ⟨hInt₀, hBdy₀, hRing₀, hTri₀⟩ := hex_polar_ring_and_triangle_bounds R hR
  obtain ⟨hConv₀, hSub₀⟩ := hex_polar_realization_convex_and_disk R hR hRing₀
  have hBary₀ := hex_polar_barycentric_uniqueness R hR hRing₀ (by
    intro t ht
    obtain ⟨h1, h2, h3, hnd, _, _, _, _, _, _, hdet⟩ := hTri₀ t ht
    refine ⟨h1, h2, h3, hnd, ?_⟩
    have hpos : (0 : ℝ) < 3 / (4 * (R : ℝ) ^ 2) := by positivity
    linarith)
  unfold HexPolarMeshSpec
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hv₀ : hexPolarPoint R 0 v ∈ openDisk2 1 := hInt₀ v hv
    change (hexPolarPoint R θ₀ v).1 ^ 2 + (hexPolarPoint R θ₀ v).2 ^ 2 < 1 ^ 2
    rw [h_rot_pt v, h_rot_normSq]
    exact hv₀
  · intro w hw₁ hw₂
    have hw₀ : hexPolarPoint R 0 w ∈ circle1 := hBdy₀ w hw₁ hw₂
    change (hexPolarPoint R θ₀ w).1 ^ 2 + (hexPolarPoint R θ₀ w).2 ^ 2 = 1
    rw [h_rot_pt w, h_rot_normSq]
    exact hw₀
  · intro m hm
    have hm₀ := hRing₀ R (by omega) (le_refl R) m hm
    rw [div_self hR_ne, one_mul, one_mul] at hm₀
    rw [h_rot_pt, hm₀]
    ext <;> simp only [h_rot_fst, h_rot_snd, Real.cos_add, Real.sin_add] <;> ring
  · intro k hk
    have hk₀ := hRing₀ (R - 1) (by omega) (by omega) k hk
    rw [h_rot_pt, hk₀]
    ext <;> simp only [h_rot_fst, h_rot_snd, Real.cos_add, Real.sin_add] <;> ring
  · intro t ht
    obtain ⟨h1, h2, h3, hnd, _, he12_ub, _, he23_ub, _, he31_ub, hdet⟩ := hTri₀ t ht
    have h_half_le : 3 / (2 * (R : ℝ)) ≤ 2 / (R : ℝ) := by
      have hdiff : 2 / (R : ℝ) - 3 / (2 * (R : ℝ)) = 1 / (2 * (R : ℝ)) := by ring
      have hpos : (0 : ℝ) < 1 / (2 * (R : ℝ)) := by positivity
      linarith
    have h_area_le : 1 / (2 * (R : ℝ) ^ 2) ≤ 3 / (4 * (R : ℝ) ^ 2) := by
      have hdiff : 3 / (4 * (R : ℝ) ^ 2) - 1 / (2 * (R : ℝ) ^ 2) = 1 / (4 * (R : ℝ) ^ 2) := by ring
      have hpos : (0 : ℝ) < 1 / (4 * (R : ℝ) ^ 2) := by positivity
      linarith
    refine ⟨h1, h2, h3, hnd, ?_, ?_, ?_, ?_⟩
    · rw [h_rot_pt t.2.1, h_rot_pt t.1, ← map_sub, h_rot_radius]
      exact le_trans he12_ub h_half_le
    · rw [h_rot_pt t.2.2, h_rot_pt t.2.1, ← map_sub, h_rot_radius]
      exact le_trans he23_ub h_half_le
    · rw [h_rot_pt t.1, h_rot_pt t.2.2, ← map_sub, h_rot_radius]
      exact le_trans he31_ub h_half_le
    · have h_det_eq :
          ((hexPolarPoint R θ₀ t.2.1).1 - (hexPolarPoint R θ₀ t.1).1) *
            ((hexPolarPoint R θ₀ t.2.2).2 - (hexPolarPoint R θ₀ t.1).2) -
          ((hexPolarPoint R θ₀ t.2.1).2 - (hexPolarPoint R θ₀ t.1).2) *
            ((hexPolarPoint R θ₀ t.2.2).1 - (hexPolarPoint R θ₀ t.1).1) =
          ((hexPolarPoint R 0 t.2.1).1 - (hexPolarPoint R 0 t.1).1) *
            ((hexPolarPoint R 0 t.2.2).2 - (hexPolarPoint R 0 t.1).2) -
          ((hexPolarPoint R 0 t.2.1).2 - (hexPolarPoint R 0 t.1).2) *
            ((hexPolarPoint R 0 t.2.2).1 - (hexPolarPoint R 0 t.1).1) := by
        change (hexPolarPoint R θ₀ t.2.1 - hexPolarPoint R θ₀ t.1).1 *
                 (hexPolarPoint R θ₀ t.2.2 - hexPolarPoint R θ₀ t.1).2 -
               (hexPolarPoint R θ₀ t.2.1 - hexPolarPoint R θ₀ t.1).2 *
                 (hexPolarPoint R θ₀ t.2.2 - hexPolarPoint R θ₀ t.1).1 =
               (hexPolarPoint R 0 t.2.1 - hexPolarPoint R 0 t.1).1 *
                 (hexPolarPoint R 0 t.2.2 - hexPolarPoint R 0 t.1).2 -
               (hexPolarPoint R 0 t.2.1 - hexPolarPoint R 0 t.1).2 *
                 (hexPolarPoint R 0 t.2.2 - hexPolarPoint R 0 t.1).1
        rw [h_rot_pt t.2.1, h_rot_pt t.2.2, h_rot_pt t.1, ← map_sub, ← map_sub]
        exact h_rot_det θ₀ _ _
      rw [h_det_eq]
      exact le_trans h_area_le hdet
  · rw [h_real_eq]
    exact hConv₀.linear_image (rot₂ θ₀)
  · rw [h_real_eq]
    rintro z ⟨z₀, hz₀, rfl⟩
    have hz₀_disk : z₀ ∈ disk2 := hSub₀ hz₀
    change (rot₂ θ₀ z₀).1 ^ 2 + (rot₂ θ₀ z₀).2 ^ 2 ≤ 1
    rw [h_rot_normSq]
    exact hz₀_disk
  · intro t₁ ht₁ w₁ hw₁ t₂ ht₂ w₂ hw₂ h_eq
    rw [h_rot_eval t₁ w₁, h_rot_eval t₂ w₂] at h_eq
    have h_eq₀ : plEvalDom (hexPolarPoint R 0) t₁ w₁ = plEvalDom (hexPolarPoint R 0) t₂ w₂ := by
      have h_ap := congrArg (rot₂ (-θ₀)) h_eq
      rw [h_rot_inv, h_rot_inv] at h_ap
      exact h_ap
    exact hBary₀ t₁ ht₁ w₁ hw₁ t₂ ht₂ w₂ hw₂ h_eq₀
  · intro v hv X g hg hNoise
    obtain ⟨hLen, hCyc⟩ := hex_polar_link_six_cycle R hR v hv
    let g₀ : ℝ × ℝ := rot₂ (-θ₀) g
    have hg₀ : 0 < polarRadius g₀ := by
      dsimp only [g₀]
      rw [h_rot_radius]
      exact hg
    have hNoise₀ : ∀ u ∈ hexPolarLink R v,
        |(X u).2 - (X v).2 -
          (g₀.1 * ((hexPolarPoint R 0 u).1 - (hexPolarPoint R 0 v).1) +
           g₀.2 * ((hexPolarPoint R 0 u).2 - (hexPolarPoint R 0 v).2))| ≤
        polarRadius g₀ / (8 * (R : ℝ)) := by
      intro u hu
      have h_inner :
          g₀.1 * ((hexPolarPoint R 0 u).1 - (hexPolarPoint R 0 v).1) +
          g₀.2 * ((hexPolarPoint R 0 u).2 - (hexPolarPoint R 0 v).2) =
          g.1 * ((hexPolarPoint R θ₀ u).1 - (hexPolarPoint R θ₀ v).1) +
          g.2 * ((hexPolarPoint R θ₀ u).2 - (hexPolarPoint R θ₀ v).2) := by
        dsimp only [g₀]
        rw [h_rot_pt u, h_rot_pt v]
        simp only [h_rot_fst, h_rot_snd, Real.cos_neg, Real.sin_neg]
        ring
      have h_rad : polarRadius g₀ = polarRadius g := h_rot_radius (-θ₀) g
      rw [h_inner, h_rad]
      exact hNoise u hu
    have hCyc₀ : ∀ k < 6,
        let u₁ := (hexPolarLink R v).getD k 0
        let u₂ := (hexPolarLink R v).getD ((k + 1) % 6) 0
        1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 u₁ - hexPolarPoint R 0 v) ∧
        polarRadius (hexPolarPoint R 0 u₁ - hexPolarPoint R 0 v) ≤ 3 / (2 * (R : ℝ)) ∧
        1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 u₂ - hexPolarPoint R 0 v) ∧
        polarRadius (hexPolarPoint R 0 u₂ - hexPolarPoint R 0 v) ≤ 3 / (2 * (R : ℝ)) ∧
        polarRadius (hexPolarPoint R 0 u₂ - hexPolarPoint R 0 u₁) ≤ 3 / (2 * (R : ℝ)) ∧
        3 / (4 * (R : ℝ) ^ 2) ≤
          ((hexPolarPoint R 0 u₁).1 - (hexPolarPoint R 0 v).1) *
            ((hexPolarPoint R 0 u₂).2 - (hexPolarPoint R 0 v).2) -
          ((hexPolarPoint R 0 u₁).2 - (hexPolarPoint R 0 v).2) *
            ((hexPolarPoint R 0 u₂).1 - (hexPolarPoint R 0 v).1) := by
      intro k hk
      dsimp only
      set u₁ := (hexPolarLink R v).getD k 0
      set u₂ := (hexPolarLink R v).getD ((k + 1) % 6) 0
      rcases hCyc k hk with h1 | h2 | h3
      · obtain ⟨_, _, _, _, ha_lb, ha_ub, hb_lb, hb_ub, hc_lb, hc_ub, hdet⟩ := hTri₀ (v, u₁, u₂) h1
        dsimp only at ha_lb ha_ub hb_lb hb_ub hc_lb hc_ub hdet
        rw [h_radius_sub_comm (hexPolarPoint R 0 v) (hexPolarPoint R 0 u₂)] at hc_lb hc_ub
        exact ⟨ha_lb, ha_ub, hc_lb, hc_ub, hb_ub, hdet⟩
      · obtain ⟨_, _, _, _, ha_lb, ha_ub, hb_lb, hb_ub, hc_lb, hc_ub, hdet⟩ := hTri₀ (u₂, v, u₁) h2
        dsimp only at ha_lb ha_ub hb_lb hb_ub hc_lb hc_ub hdet
        rw [h_radius_sub_comm (hexPolarPoint R 0 v) (hexPolarPoint R 0 u₂)] at ha_lb ha_ub
        refine ⟨hb_lb, hb_ub, ha_lb, ha_ub, hc_ub, ?_⟩
        have hdet_cyc :
            ((hexPolarPoint R 0 u₁).1 - (hexPolarPoint R 0 v).1) *
              ((hexPolarPoint R 0 u₂).2 - (hexPolarPoint R 0 v).2) -
            ((hexPolarPoint R 0 u₁).2 - (hexPolarPoint R 0 v).2) *
              ((hexPolarPoint R 0 u₂).1 - (hexPolarPoint R 0 v).1) =
            ((hexPolarPoint R 0 v).1 - (hexPolarPoint R 0 u₂).1) *
              ((hexPolarPoint R 0 u₁).2 - (hexPolarPoint R 0 u₂).2) -
            ((hexPolarPoint R 0 v).2 - (hexPolarPoint R 0 u₂).2) *
              ((hexPolarPoint R 0 u₁).1 - (hexPolarPoint R 0 u₂).1) := by ring
        rw [hdet_cyc]
        exact hdet
      · obtain ⟨_, _, _, _, ha_lb, ha_ub, hb_lb, hb_ub, hc_lb, hc_ub, hdet⟩ := hTri₀ (u₁, u₂, v) h3
        dsimp only at ha_lb ha_ub hb_lb hb_ub hc_lb hc_ub hdet
        rw [h_radius_sub_comm (hexPolarPoint R 0 v) (hexPolarPoint R 0 u₂)] at hb_lb hb_ub
        refine ⟨hc_lb, hc_ub, hb_lb, hb_ub, ha_ub, ?_⟩
        have hdet_cyc :
            ((hexPolarPoint R 0 u₁).1 - (hexPolarPoint R 0 v).1) *
              ((hexPolarPoint R 0 u₂).2 - (hexPolarPoint R 0 v).2) -
            ((hexPolarPoint R 0 u₁).2 - (hexPolarPoint R 0 v).2) *
              ((hexPolarPoint R 0 u₂).1 - (hexPolarPoint R 0 v).1) =
            ((hexPolarPoint R 0 u₂).1 - (hexPolarPoint R 0 u₁).1) *
              ((hexPolarPoint R 0 v).2 - (hexPolarPoint R 0 u₁).2) -
            ((hexPolarPoint R 0 u₂).2 - (hexPolarPoint R 0 u₁).2) *
              ((hexPolarPoint R 0 v).1 - (hexPolarPoint R 0 u₁).1) := by ring
        rw [hdet_cyc]
        exact hdet
    unfold plSignChanges
    exact six_cycle_linear_sign_changes R hR v (hexPolarLink R v) (hexPolarPoint R 0) X g₀
      hLen hCyc₀ hg₀ hNoise₀


theorem two_step_gp_nudge (R : ℕ) (X₀ : ℕ → R3 × ℝ) (δ_gp : ℝ)
    (hR : 2 ≤ R) (hδ : 0 < δ_gp)
    (hBdy0 : ∀ w : ℕ, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → (X₀ w).2 = 0)
    (hIntPos : ∀ v : ℕ, v < hexPolarNumIntVerts R → 0 < (X₀ v).2)
    (hTriV : ∀ t ∈ hexPolarTriangles R,
      t.1 < hexPolarNumVerts R ∧ t.2.1 < hexPolarNumVerts R ∧ t.2.2 < hexPolarNumVerts R) :
    ∃ X : ℕ → R3 × ℝ,
      (∀ u < hexPolarNumVerts R, ‖X u - X₀ u‖ ≤ δ_gp) ∧
      (∀ w : ℕ, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → X w = X₀ w) ∧
      (∀ v : ℕ, hexPolarRingStart (R - 1) ≤ v → v < hexPolarNumIntVerts R → (X v).1 = (X₀ v).1) ∧
      (∀ v : ℕ, v < hexPolarNumIntVerts R → 0 < (X v).2) ∧
      (∀ v₁ v₂ : ℕ, v₁ < v₂ → v₂ < hexPolarNumIntVerts R → (X v₁).2 ≠ (X v₂).2) ∧
      (∀ v : ℕ, v < hexPolarRingStart (R - 1) →
        ∀ t ∈ hexPolarTriangles R, v ∉ [t.1, t.2.1, t.2.2] →
          ∀ w : ℝ × ℝ × ℝ, IsBarycentric3 w →
            (plEvalTri X t w).2 = (X v).2 →
            projXY (plEvalTri X t w).1 ≠ projXY (X v).1) :=
by
  classical
  let N_in : ℕ := hexPolarRingStart (R - 1)
  let V_int : ℕ := hexPolarNumIntVerts R
  let V : ℕ := hexPolarNumVerts R
  have h_int_eq : V_int = N_in + 6 * (R - 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, R = d + 2 := ⟨R - 2, by omega⟩
    have hd1 : d + 2 - 1 = d + 1 := by omega
    have hd2 : d + 1 - 1 = d := by omega
    simp only [V_int, N_in, hexPolarNumIntVerts, hexPolarRingStart, hd1]
    simp only [Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceIte, hd2]
    ring
  have h_verts_eq : V = V_int + 6 * R := by
    obtain ⟨d, rfl⟩ : ∃ d, R = d + 2 := ⟨R - 2, by omega⟩
    have hd1 : d + 2 - 1 = d + 1 := by omega
    simp only [V, V_int, hexPolarNumVerts, hexPolarNumIntVerts, hd1]
    ring
  have hN_lt_Vint : N_in < V_int := by omega
  have hVint_lt_V : V_int < V := by omega

  have h_projXY_add : ∀ u v : R3, projXY (u + v) = projXY u + projXY v := by
    intro u v; apply Prod.ext <;> rfl
  have h_projXY_sub : ∀ u v : R3, projXY (u - v) = projXY u - projXY v := by
    intro u v; apply Prod.ext <;> rfl
  have h_projXY_smul : ∀ (a : ℝ) (u : R3), projXY (a • u) = a • projXY u := by
    intro a u; apply Prod.ext <;> rfl

  let ι_r3 : ℝ × ℝ → R3 := fun ξ => BraidClosure.mkR3 ξ.1 ξ.2 0
  have h_projXY_ι : ∀ ξ : ℝ × ℝ, projXY (ι_r3 ξ) = ξ := by
    intro ξ; apply Prod.ext <;> rfl
  have h_norm_ι_sq : ∀ ξ : ℝ × ℝ, ‖ι_r3 ξ‖ ^ 2 = ξ.1 ^ 2 + ξ.2 ^ 2 := by
    intro ξ
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change ξ.1 ^ 2 + ξ.2 ^ 2 + (0 : ℝ) ^ 2 = ξ.1 ^ 2 + ξ.2 ^ 2
    ring

  have h_eval_snd : ∀ (Y : ℕ → R3 × ℝ) (t : ℕ × ℕ × ℕ) (w : ℝ × ℝ × ℝ),
      (plEvalTri Y t w).2 = w.1 * (Y t.1).2 + w.2.1 * (Y t.2.1).2 + w.2.2 * (Y t.2.2).2 := by
    intro Y t w
    unfold plEvalTri
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have h_eval_xy : ∀ (Y : ℕ → R3 × ℝ) (t : ℕ × ℕ × ℕ) (w : ℝ × ℝ × ℝ),
      projXY (plEvalTri Y t w).1 =
        w.1 • projXY (Y t.1).1 + w.2.1 • projXY (Y t.2.1).1 + w.2.2 • projXY (Y t.2.2).1 := by
    intro Y t w
    unfold plEvalTri
    simp only [Prod.fst_add, Prod.smul_fst, h_projXY_add, h_projXY_smul]

  let S_pairs : Finset (ℕ × ℕ) :=
    ((Finset.range V_int) ×ˢ (Finset.range V_int)).filter (fun p => (X₀ p.1).2 ≠ (X₀ p.2).2)
  let g_min : ℝ :=
    if hS : S_pairs.Nonempty then
      S_pairs.inf' hS (fun p => |(X₀ p.1).2 - (X₀ p.2).2|)
    else 1
  have hg_min_pos : 0 < g_min := by
    dsimp only [g_min]
    split_ifs with hS
    · rw [Finset.lt_inf'_iff]
      intro p hp
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
    · exact zero_lt_one
  let δ_h : ℝ := min (δ_gp / 2) (g_min / 2)
  have hδ_h_pos : 0 < δ_h := lt_min (half_pos hδ) (half_pos hg_min_pos)
  have hδ_h_le_gp : δ_h ≤ δ_gp / 2 := min_le_left _ _
  have hδ_h_le_g : δ_h ≤ g_min / 2 := min_le_right _ _
  let η : ℕ → ℝ := fun u => (((u : ℝ) + 1) / ((V_int : ℝ) + 1)) * δ_h
  have hVint_den_pos : (0 : ℝ) < (V_int : ℝ) + 1 := by positivity
  have hη_pos : ∀ u : ℕ, 0 < η u := by
    intro u
    exact mul_pos (div_pos (by positivity) hVint_den_pos) hδ_h_pos
  have hη_lt : ∀ u : ℕ, u < V_int → η u < δ_h := by
    intro u hu
    have hu_lt : (u : ℝ) < (V_int : ℝ) := Nat.cast_lt.mpr hu
    have hfrac : ((u : ℝ) + 1) / ((V_int : ℝ) + 1) < 1 :=
      (div_lt_one hVint_den_pos).mpr (by linarith)
    nlinarith [hδ_h_pos]

  let X₁ : ℕ → R3 × ℝ := fun u => ((X₀ u).1, (X₀ u).2 + if u < V_int then η u else 0)
  have hX₁_fst : ∀ u : ℕ, (X₁ u).1 = (X₀ u).1 := fun _ => rfl
  have hX₁_bdy : ∀ w : ℕ, V_int ≤ w → X₁ w = X₀ w := by
    intro w hw
    have hnot : ¬ (w < V_int) := not_lt.mpr hw
    apply Prod.ext
    · rfl
    · dsimp [X₁]; rw [if_neg hnot, add_zero]
  have hX₁_dist : ∀ u : ℕ, ‖X₁ u - X₀ u‖ ≤ δ_gp / 2 := by
    intro u
    rw [Prod.norm_def]
    have hfst : (X₁ u - X₀ u).1 = 0 := sub_self (X₀ u).1
    have hsnd : (X₁ u - X₀ u).2 = if u < V_int then η u else 0 := by
      change ((X₀ u).2 + if u < V_int then η u else 0) - (X₀ u).2 = _
      ring
    rw [hfst, hsnd, norm_zero, Real.norm_eq_abs]
    refine max_le (le_of_lt (half_pos hδ)) ?_
    split_ifs with hu
    · rw [abs_of_pos (hη_pos u)]
      exact le_trans (le_of_lt (hη_lt u hu)) hδ_h_le_gp
    · rw [abs_zero]
      exact le_of_lt (half_pos hδ)
  have hX₁_pos : ∀ v : ℕ, v < V_int → 0 < (X₁ v).2 := by
    intro v hv
    dsimp [X₁]
    rw [if_pos hv]
    linarith [hIntPos v hv, hη_pos v]
  have hX₁_inj : ∀ v₁ v₂ : ℕ, v₁ < v₂ → v₂ < V_int → (X₁ v₁).2 ≠ (X₁ v₂).2 := by
    intro v₁ v₂ hv12 hv2 h_eq
    have hv1 : v₁ < V_int := lt_trans hv12 hv2
    dsimp [X₁] at h_eq
    rw [if_pos hv1, if_pos hv2] at h_eq
    have hη_diff_pos : 0 < η v₂ - η v₁ := by
      have h_eq_diff : η v₂ - η v₁ = (((v₂ : ℝ) - (v₁ : ℝ)) / ((V_int : ℝ) + 1)) * δ_h := by
        dsimp [η]; ring
      rw [h_eq_diff]
      have hv_lt_real : (v₁ : ℝ) < (v₂ : ℝ) := Nat.cast_lt.mpr hv12
      exact mul_pos (div_pos (by linarith) hVint_den_pos) hδ_h_pos
    have hη_diff_lt : η v₂ - η v₁ < δ_h := by
      linarith [hη_pos v₁, hη_lt v₂ hv2]
    have hX₀_diff : (X₀ v₁).2 - (X₀ v₂).2 = η v₂ - η v₁ := by linarith
    have hX₀_ne : (X₀ v₁).2 ≠ (X₀ v₂).2 := by linarith
    have hp_mem : (v₁, v₂) ∈ S_pairs :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hv1, Finset.mem_range.mpr hv2⟩, hX₀_ne⟩
    have hS : S_pairs.Nonempty := ⟨(v₁, v₂), hp_mem⟩
    have hg_le : g_min ≤ |(X₀ v₁).2 - (X₀ v₂).2| := by
      dsimp only [g_min]
      rw [dif_pos hS]
      exact Finset.inf'_le _ hp_mem
    rw [hX₀_diff, abs_of_pos hη_diff_pos] at hg_le
    linarith
  have hX₁_ne_all : ∀ m < V_int, ∀ u < V, u ≠ m → (X₁ u).2 ≠ (X₁ m).2 := by
    intro m hm u hu hum
    by_cases hu_int : u < V_int
    · rcases lt_trichotomy u m with hlt | rfl | hgt
      · exact hX₁_inj u m hlt hm
      · exact False.elim (hum rfl)
      · exact Ne.symm (hX₁_inj m u hgt hu_int)
    · have hu_ge : V_int ≤ u := not_lt.mp hu_int
      have h0 : (X₁ u).2 = 0 := by
        rw [hX₁_bdy u hu_ge]
        exact hBdy0 u hu_ge hu
      linarith [hX₁_pos m hm]

  have h_avoid : ∀ (lines : List ((ℝ × ℝ) × (ℝ × ℝ))) (r : ℝ), 0 < r →
      ∃ ξ : ℝ × ℝ, ‖ξ‖ ≤ r / 2 ∧ ξ.1 ^ 2 + ξ.2 ^ 2 ≤ r ^ 2 ∧
        ∀ l ∈ lines, ∀ s : ℝ, ξ ≠ l.1 + s • l.2 := by
    intro lines r hr
    let K : ℕ := lines.length
    have hK_den_pos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
    let f_α : ℕ → ℝ := fun k => ((k : ℝ) + 1) / ((K : ℝ) + 2)
    have hf_α_inj : Function.Injective f_α := by
      intro k₁ k₂ h
      have hmul : f_α k₁ * ((K : ℝ) + 2) = f_α k₂ * ((K : ℝ) + 2) :=
        congrArg (· * ((K : ℝ) + 2)) h
      dsimp [f_α] at hmul
      rw [div_mul_cancel₀ _ (ne_of_gt hK_den_pos),
          div_mul_cancel₀ _ (ne_of_gt hK_den_pos)] at hmul
      have hk : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
      exact Nat.cast_inj.mp hk
    have hf_α_bounds : ∀ k < K + 1, 0 < f_α k ∧ f_α k < 1 := by
      intro k hk
      have hk_le : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (by omega)
      exact ⟨div_pos (by positivity) hK_den_pos,
        (div_lt_one hK_den_pos).mpr (by linarith)⟩
    let slopeOf : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
      fun l => if l.2.1 = 0 then 0 else l.2.2 / l.2.1
    let B_slope : Finset ℝ := (lines.map slopeOf).toFinset
    have hB_slope_card : B_slope.card ≤ K := by
      simpa [B_slope, K] using List.toFinset_card_le (lines.map slopeOf)
    let C_α : Finset ℝ := (Finset.range (K + 1)).image f_α
    have hC_α_card : C_α.card = K + 1 := by
      rw [Finset.card_image_of_injective _ hf_α_inj, Finset.card_range]
    obtain ⟨α, hα_mem, hα_notMem⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (by omega : B_slope.card < C_α.card)
    obtain ⟨k₀, hk₀_mem, rfl⟩ := Finset.mem_image.mp hα_mem
    have ⟨hα_pos, hα_lt1⟩ := hf_α_bounds k₀ (Finset.mem_range.mp hk₀_mem)
    have h_trans : ∀ l ∈ lines, l.2 ≠ (0, 0) → l.2.2 - f_α k₀ * l.2.1 ≠ 0 := by
      intro l hl hl2 hzero
      by_cases hx0 : l.2.1 = 0
      · have hy0 : l.2.2 = 0 := by rw [hx0] at hzero; linarith
        exact hl2 (Prod.ext hx0 hy0)
      · have hα_eq : f_α k₀ = l.2.2 / l.2.1 := (eq_div_iff hx0).mpr (by linarith)
        have hsl : slopeOf l = l.2.2 / l.2.1 := if_neg hx0
        have hin : slopeOf l ∈ B_slope :=
          List.mem_toFinset.mpr (List.mem_map_of_mem hl)
        rw [hsl, ← hα_eq] at hin
        exact hα_notMem hin

    let lamOf : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun l =>
      if l.2 = (0, 0) then l.1.1
      else (l.1.1 * l.2.2 - l.1.2 * l.2.1) / (l.2.2 - f_α k₀ * l.2.1)
    let B_lam : Finset ℝ := (lines.map lamOf).toFinset
    have hB_lam_card : B_lam.card ≤ K := by
      simpa [B_lam, K] using List.toFinset_card_le (lines.map lamOf)
    let f_lam : ℕ → ℝ := fun k => f_α k * (r / 2)
    have hf_lam_inj : Function.Injective f_lam := by
      intro k₁ k₂ h
      exact hf_α_inj (mul_right_cancel₀ (by linarith : r / 2 ≠ 0) h)
    let C_lam : Finset ℝ := (Finset.range (K + 1)).image f_lam
    have hC_lam_card : C_lam.card = K + 1 := by
      rw [Finset.card_image_of_injective _ hf_lam_inj, Finset.card_range]
    obtain ⟨lam, hlam_mem, hlam_notMem⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (by omega : B_lam.card < C_lam.card)
    obtain ⟨k₁, hk₁_mem, rfl⟩ := Finset.mem_image.mp hlam_mem
    have ⟨hf1_pos, hf1_lt1⟩ := hf_α_bounds k₁ (Finset.mem_range.mp hk₁_mem)
    have hlam_pos : 0 < f_lam k₁ := mul_pos hf1_pos (half_pos hr)
    have hlam_le : f_lam k₁ ≤ r / 2 := by
      dsimp [f_lam]
      nlinarith [half_pos hr]

    refine ⟨(f_lam k₁, f_lam k₁ * f_α k₀), ?_, ?_, ?_⟩
    · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
      have hprod_pos : 0 < f_lam k₁ * f_α k₀ := mul_pos hlam_pos hα_pos
      have hprod_le : f_lam k₁ * f_α k₀ ≤ r / 2 := by nlinarith
      rw [abs_of_pos hlam_pos, abs_of_pos hprod_pos]
      exact ⟨hlam_le, hprod_le⟩
    · dsimp only
      have hα_sq : (f_α k₀) ^ 2 ≤ 1 := by nlinarith
      have hlam_sq : (f_lam k₁) ^ 2 ≤ (r / 2) ^ 2 := by nlinarith
      have h_id : (f_lam k₁) ^ 2 + (f_lam k₁ * f_α k₀) ^ 2 =
          (f_lam k₁) ^ 2 * (1 + (f_α k₀) ^ 2) := by ring
      rw [h_id]
      nlinarith [sq_nonneg (f_lam k₁)]
    · intro l hl s h_eq
      have h1 : f_lam k₁ = l.1.1 + s * l.2.1 := by
        simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst h_eq
      have h2 : f_lam k₁ * f_α k₀ = l.1.2 + s * l.2.2 := by
        simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd h_eq
      have hin : lamOf l ∈ B_lam :=
        List.mem_toFinset.mpr (List.mem_map_of_mem hl)
      by_cases hl0 : l.2 = (0, 0)
      · have hx0 : l.2.1 = 0 := congrArg Prod.fst hl0
        rw [hx0] at h1
        have hlam_eq : lamOf l = f_lam k₁ := by
          dsimp [lamOf]
          rw [if_pos hl0]
          linarith
        rw [hlam_eq] at hin
        exact hlam_notMem hin
      · have hD : l.2.2 - f_α k₀ * l.2.1 ≠ 0 := h_trans l hl hl0
        have h_prod : f_lam k₁ * (l.2.2 - f_α k₀ * l.2.1) =
            l.1.1 * l.2.2 - l.1.2 * l.2.1 := by
          calc f_lam k₁ * (l.2.2 - f_α k₀ * l.2.1)
              = f_lam k₁ * l.2.2 - (f_lam k₁ * f_α k₀) * l.2.1 := by ring
            _ = (l.1.1 + s * l.2.1) * l.2.2 - (l.1.2 + s * l.2.2) * l.2.1 := by rw [h2, h1]
            _ = l.1.1 * l.2.2 - l.1.2 * l.2.1 := by ring
        have hlam_eq : lamOf l = f_lam k₁ := by
          dsimp [lamOf]
          rw [if_neg hl0]
          exact ((eq_div_iff hD).mpr h_prod).symm
        rw [hlam_eq] at hin
        exact hlam_notMem hin

  have h_slice_clear : ∀ (Y : ℕ → R3 × ℝ) (t : ℕ × ℕ × ℕ) (v : ℕ),
      (∀ w : ℝ × ℝ × ℝ, IsBarycentric3 w →
        (plEvalTri Y t w).2 = (Y v).2 →
        projXY (plEvalTri Y t w).1 ≠ projXY (Y v).1) →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ w : ℝ × ℝ × ℝ, IsBarycentric3 w →
          (plEvalTri Y t w).2 = (Y v).2 →
          ε ≤ ‖projXY (plEvalTri Y t w).1 - projXY (Y v).1‖ := by
    intro Y t v h_av
    let B_box : Set (ℝ × ℝ × ℝ) :=
      Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    let S_vt : Set (ℝ × ℝ × ℝ) :=
      B_box ∩ ({w | w.1 + w.2.1 + w.2.2 = 1} ∩
        {w | w.1 * (Y t.1).2 + w.2.1 * (Y t.2.1).2 + w.2.2 * (Y t.2.2).2 = (Y v).2})
    have hB_comp : IsCompact B_box :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have h_w1 : Continuous (fun w : ℝ × ℝ × ℝ => w.1) := continuous_fst
    have h_w2 : Continuous (fun w : ℝ × ℝ × ℝ => w.2.1) := continuous_fst.comp continuous_snd
    have h_w3 : Continuous (fun w : ℝ × ℝ × ℝ => w.2.2) := continuous_snd.comp continuous_snd
    have hC1 : IsClosed {w : ℝ × ℝ × ℝ | w.1 + w.2.1 + w.2.2 = 1} :=
      isClosed_eq ((h_w1.add h_w2).add h_w3) continuous_const
    have hC2 : IsClosed {w : ℝ × ℝ × ℝ |
        w.1 * (Y t.1).2 + w.2.1 * (Y t.2.1).2 + w.2.2 * (Y t.2.2).2 = (Y v).2} :=
      isClosed_eq
        (((h_w1.mul continuous_const).add (h_w2.mul continuous_const)).add
          (h_w3.mul continuous_const))
        continuous_const
    have hS_comp : IsCompact S_vt := hB_comp.inter_right (hC1.inter hC2)
    have hS_mem : ∀ w : ℝ × ℝ × ℝ,
        w ∈ S_vt ↔ IsBarycentric3 w ∧ (plEvalTri Y t w).2 = (Y v).2 := by
      intro w
      constructor
      · rintro ⟨⟨⟨hw1_0, _⟩, ⟨hw2_0, _⟩, ⟨hw3_0, _⟩⟩, hw_sum, hw_h⟩
        refine ⟨⟨hw1_0, hw2_0, hw3_0, hw_sum⟩, ?_⟩
        rw [h_eval_snd]
        exact hw_h
      · rintro ⟨⟨hw1_0, hw2_0, hw3_0, hw_sum⟩, hw_h⟩
        refine ⟨⟨⟨hw1_0, by linarith⟩, ⟨hw2_0, by linarith⟩, ⟨hw3_0, by linarith⟩⟩, hw_sum, ?_⟩
        change w.1 * (Y t.1).2 + w.2.1 * (Y t.2.1).2 + w.2.2 * (Y t.2.2).2 = (Y v).2
        rw [← h_eval_snd]
        exact hw_h
    let f_xy : ℝ × ℝ × ℝ → ℝ × ℝ := fun w =>
      (w.1 • projXY (Y t.1).1 + w.2.1 • projXY (Y t.2.1).1 + w.2.2 • projXY (Y t.2.2).1) -
        projXY (Y v).1
    let f_dist : ℝ × ℝ × ℝ → ℝ := fun w => ‖f_xy w‖
    have hf_xy_cont : Continuous f_xy :=
      (((h_w1.smul continuous_const).add (h_w2.smul continuous_const)).add
        (h_w3.smul continuous_const)).sub continuous_const
    have hf_dist_cont : Continuous f_dist := hf_xy_cont.norm
    have hf_eq : ∀ w : ℝ × ℝ × ℝ,
        f_dist w = ‖projXY (plEvalTri Y t w).1 - projXY (Y v).1‖ := by
      intro w
      dsimp [f_dist, f_xy]
      rw [h_eval_xy]
    by_cases hS_ne : S_vt.Nonempty
    · obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
        hS_comp.exists_isMinOn hS_ne hf_dist_cont.continuousOn
      have ⟨hw₀_bary, hw₀_snd⟩ := (hS_mem w₀).mp hw₀_mem
      have hw₀_ne : projXY (plEvalTri Y t w₀).1 ≠ projXY (Y v).1 :=
        h_av w₀ hw₀_bary hw₀_snd
      have hpos : 0 < f_dist w₀ := by
        rw [hf_eq]
        exact norm_pos_iff.mpr (sub_ne_zero.mpr hw₀_ne)
      refine ⟨f_dist w₀, hpos, ?_⟩
      intro w hw_bary hw_snd
      have hw_in : w ∈ S_vt := (hS_mem w).mpr ⟨hw_bary, hw_snd⟩
      have hle : f_dist w₀ ≤ f_dist w := isMinOn_iff.mp hw₀_min w hw_in
      rwa [hf_eq w] at hle
    · refine ⟨1, zero_lt_one, ?_⟩
      intro w hw_bary hw_snd
      exact False.elim (hS_ne ⟨w, (hS_mem w).mpr ⟨hw_bary, hw_snd⟩⟩)

  have h_slice_line : ∀ (Y : ℕ → R3 × ℝ) (t : ℕ × ℕ × ℕ) (m : ℕ),
      (Y t.1).2 ≠ (Y m).2 →
      ∃ l : (ℝ × ℝ) × (ℝ × ℝ),
        ∀ w : ℝ × ℝ × ℝ, IsBarycentric3 w →
          (plEvalTri Y t w).2 = (Y m).2 →
          ∃ s : ℝ, projXY (plEvalTri Y t w).1 - projXY (Y m).1 = l.1 + s • l.2 := by
    intro Y t m h1_ne
    let h₁ : ℝ := (Y t.1).2
    let h₂ : ℝ := (Y t.2.1).2
    let h₃ : ℝ := (Y t.2.2).2
    let h_star : ℝ := (Y m).2
    let p₁ : ℝ × ℝ := projXY (Y t.1).1
    let p₂ : ℝ × ℝ := projXY (Y t.2.1).1
    let p₃ : ℝ × ℝ := projXY (Y t.2.2).1
    let p_m : ℝ × ℝ := projXY (Y m).1
    by_cases h21 : h₂ ≠ h₁
    · have hd21 : h₂ - h₁ ≠ 0 := sub_ne_zero.mpr h21
      let a₀ : ℝ := (h_star - h₁) / (h₂ - h₁)
      let a₁ : ℝ := -(h₃ - h₁) / (h₂ - h₁)
      let q : ℝ × ℝ := (1 - a₀) • p₁ + a₀ • p₂ - p_m
      let d : ℝ × ℝ := (-(1 + a₁)) • p₁ + a₁ • p₂ + p₃
      refine ⟨(q, d), ?_⟩
      intro w ⟨_, _, _, hw_sum⟩ hw_snd
      rw [h_eval_snd] at hw_snd
      have h_rel : w.2.1 * (h₂ - h₁) = (h_star - h₁) - w.2.2 * (h₃ - h₁) := by
        calc w.2.1 * (h₂ - h₁)
            = (w.1 * h₁ + w.2.1 * h₂ + w.2.2 * h₃) - (w.1 + w.2.1 + w.2.2) * h₁ -
                w.2.2 * (h₃ - h₁) := by ring
          _ = (h_star - h₁) - w.2.2 * (h₃ - h₁) := by
              dsimp [h₁, h₂, h₃, h_star]
              rw [hw_snd, hw_sum]
              ring
      have h_rhs : (a₀ + a₁ * w.2.2) * (h₂ - h₁) = (h_star - h₁) - w.2.2 * (h₃ - h₁) := by
        calc (a₀ + a₁ * w.2.2) * (h₂ - h₁)
            = a₀ * (h₂ - h₁) + w.2.2 * (a₁ * (h₂ - h₁)) := by ring
          _ = (h_star - h₁) + w.2.2 * (-(h₃ - h₁)) := by
              rw [div_mul_cancel₀ (h_star - h₁) hd21, div_mul_cancel₀ (-(h₃ - h₁)) hd21]
          _ = (h_star - h₁) - w.2.2 * (h₃ - h₁) := by ring
      have hw2_eq : w.2.1 = a₀ + a₁ * w.2.2 :=
        mul_right_cancel₀ hd21 (h_rel.trans h_rhs.symm)
      have hw1_eq : w.1 = (1 - a₀) - (1 + a₁) * w.2.2 := by linarith
      refine ⟨w.2.2, ?_⟩
      rw [h_eval_xy]
      change (w.1 • p₁ + w.2.1 • p₂ + w.2.2 • p₃) - p_m = q + w.2.2 • d
      rw [hw1_eq, hw2_eq]
      apply Prod.ext <;> simp [q, d, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    · push_neg at h21
      by_cases h31 : h₃ ≠ h₁
      · have hd31 : h₃ - h₁ ≠ 0 := sub_ne_zero.mpr h31
        let c₃ : ℝ := (h_star - h₁) / (h₃ - h₁)
        let q : ℝ × ℝ := (1 - c₃) • p₁ + c₃ • p₃ - p_m
        let d : ℝ × ℝ := p₂ - p₁
        refine ⟨(q, d), ?_⟩
        intro w ⟨_, _, _, hw_sum⟩ hw_snd
        rw [h_eval_snd] at hw_snd
        have h_rel : w.2.2 * (h₃ - h₁) = h_star - h₁ := by
          calc w.2.2 * (h₃ - h₁)
              = (w.1 * h₁ + w.2.1 * h₁ + w.2.2 * h₃) - (w.1 + w.2.1 + w.2.2) * h₁ := by ring
            _ = h_star - h₁ := by
                dsimp [h₁, h₂, h₃, h_star] at h21 ⊢
                rw [h21] at hw_snd
                rw [hw_snd, hw_sum]
                ring
        have h_rhs : c₃ * (h₃ - h₁) = h_star - h₁ :=
          div_mul_cancel₀ (h_star - h₁) hd31
        have hw3_eq : w.2.2 = c₃ :=
          mul_right_cancel₀ hd31 (h_rel.trans h_rhs.symm)
        have hw1_eq : w.1 = (1 - c₃) - w.2.1 := by linarith
        refine ⟨w.2.1, ?_⟩
        rw [h_eval_xy]
        change (w.1 • p₁ + w.2.1 • p₂ + w.2.2 • p₃) - p_m = q + w.2.1 • d
        rw [hw1_eq, hw3_eq]
        apply Prod.ext <;> simp [q, d, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      · push_neg at h31
        refine ⟨((0, 0), (0, 0)), ?_⟩
        intro w ⟨_, _, _, hw_sum⟩ hw_snd
        rw [h_eval_snd] at hw_snd
        have heq : (Y t.1).2 = (Y m).2 := by
          calc (Y t.1).2
              = (w.1 + w.2.1 + w.2.2) * (Y t.1).2 := by rw [hw_sum, one_mul]
            _ = w.1 * (Y t.1).2 + w.2.1 * (Y t.1).2 + w.2.2 * (Y t.1).2 := by ring
            _ = (Y m).2 := by
                dsimp [h₁, h₂, h₃] at h21 h31
                rw [h21, h31] at hw_snd
                exact hw_snd
        exact False.elim (h1_ne heq)

  have h_ind : ∀ m : ℕ, m ≤ N_in →
      ∃ Y : ℕ → R3 × ℝ,
        (∀ u : ℕ, (Y u).2 = (X₁ u).2) ∧
        (∀ u : ℕ, m ≤ u → Y u = X₁ u) ∧
        (∀ u : ℕ, ‖Y u - X₁ u‖ ≤ δ_gp / 2) ∧
        (∀ v : ℕ, v < m →
          ∀ t ∈ hexPolarTriangles R, v ∉ [t.1, t.2.1, t.2.2] →
            ∀ w : ℝ × ℝ × ℝ, IsBarycentric3 w →
              (plEvalTri Y t w).2 = (Y v).2 →
              projXY (plEvalTri Y t w).1 ≠ projXY (Y v).1) := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨X₁, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
        · intro u
          rw [sub_self, norm_zero]
          exact le_of_lt (half_pos hδ)
        · intro v hv
          omega
    | succ m ih =>
        intro hm_succ
        have hm_le : m ≤ N_in := by omega
        have hm_int : m < V_int := by omega
        obtain ⟨Y, hY_snd, hY_fix, hY_dist, hY_gp⟩ := ih hm_le

        let P_vt : Finset (ℕ × (ℕ × ℕ × ℕ)) :=
          ((Finset.range m) ×ˢ (hexPolarTriangles R).toFinset).filter
            (fun p => p.1 ∉ [p.2.1, p.2.2.1, p.2.2.2])
        have hP_vt_gp : ∀ p ∈ P_vt,
            ∀ w : ℝ × ℝ × ℝ, IsBarycentric3 w →
              (plEvalTri Y p.2 w).2 = (Y p.1).2 →
              projXY (plEvalTri Y p.2 w).1 ≠ projXY (Y p.1).1 := by
          intro p hp
          have ⟨hp_prod, hp_notIn⟩ := Finset.mem_filter.mp hp
          have ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
          exact hY_gp p.1 (Finset.mem_range.mp hp1) p.2 (List.mem_toFinset.mp hp2) hp_notIn
        let epsOf : ℕ × (ℕ × ℕ × ℕ) → ℝ := fun p =>
          if hp : p ∈ P_vt then
            Classical.choose (h_slice_clear Y p.2 p.1 (hP_vt_gp p hp))
          else 1
        have heps_spec : ∀ p ∈ P_vt,
            0 < epsOf p ∧
              ∀ w : ℝ × ℝ × ℝ, IsBarycentric3 w →
                (plEvalTri Y p.2 w).2 = (Y p.1).2 →
                epsOf p ≤ ‖projXY (plEvalTri Y p.2 w).1 - projXY (Y p.1).1‖ := by
          intro p hp
          dsimp only [epsOf]
          rw [dif_pos hp]
          exact Classical.choose_spec (h_slice_clear Y p.2 p.1 (hP_vt_gp p hp))
        let r_m : ℝ :=
          if hP : P_vt.Nonempty then min (δ_gp / 2) (P_vt.inf' hP epsOf) else δ_gp / 2
        have hr_m_pos : 0 < r_m := by
          dsimp only [r_m]
          split_ifs with hP
          · refine lt_min (half_pos hδ) ?_
            rw [Finset.lt_inf'_iff]
            intro p hp
            exact (heps_spec p hp).1
          · exact half_pos hδ
        have hr_m_le_gp : r_m ≤ δ_gp / 2 := by
          dsimp only [r_m]
          split_ifs with hP
          · exact min_le_left _ _
          · exact le_rfl
        have hr_m_le_eps : ∀ p ∈ P_vt, r_m ≤ epsOf p := by
          intro p hp
          have hP : P_vt.Nonempty := ⟨p, hp⟩
          dsimp only [r_m]
          rw [dif_pos hP]
          exact le_trans (min_le_right _ _) (Finset.inf'_le epsOf hp)

        let T_rem : List (ℕ × ℕ × ℕ) :=
          (hexPolarTriangles R).filter (fun t => decide (m ∉ [t.1, t.2.1, t.2.2]))
        let lineOf : ℕ × ℕ × ℕ → (ℝ × ℝ) × (ℝ × ℝ) := fun t =>
          if hne : (Y t.1).2 ≠ (Y m).2 then
            Classical.choose (h_slice_line Y t m hne)
          else ((0, 0), (0, 0))
        let lines_m : List ((ℝ × ℝ) × (ℝ × ℝ)) := T_rem.map lineOf

        obtain ⟨ξ, hξ_norm, hξ_sq, hξ_avoid⟩ := h_avoid lines_m r_m hr_m_pos
        let Y' : ℕ → R3 × ℝ := fun u =>
          if u = m then ((Y m).1 + ι_r3 ξ, (Y m).2) else Y u

        have hY'_snd_eq_Y : ∀ u : ℕ, (Y' u).2 = (Y u).2 := by
          intro u
          dsimp [Y']
          split_ifs with hum
          · subst hum; rfl
          · rfl
        have hY'_eval_snd : ∀ (t : ℕ × ℕ × ℕ) (w : ℝ × ℝ × ℝ),
            (plEvalTri Y' t w).2 = (plEvalTri Y t w).2 := by
          intro t w
          rw [h_eval_snd, h_eval_snd, hY'_snd_eq_Y, hY'_snd_eq_Y, hY'_snd_eq_Y]

        refine ⟨Y', ?_, ?_, ?_, ?_⟩
        · intro u
          rw [hY'_snd_eq_Y u]
          exact hY_snd u
        · intro u hu
          have hum : u ≠ m := by omega
          dsimp [Y']
          rw [if_neg hum]
          exact hY_fix u (by omega)
        · intro u
          by_cases hum : u = m
          · subst hum
            have hYm_eq : Y u = X₁ u := hY_fix u le_rfl
            dsimp [Y']
            rw [if_pos rfl, hYm_eq, Prod.norm_def]
            have hfst : (((X₁ u).1 + ι_r3 ξ, (X₁ u).2) - X₁ u).1 = ι_r3 ξ := by
              change ((X₁ u).1 + ι_r3 ξ) - (X₁ u).1 = ι_r3 ξ
              exact add_sub_cancel_left _ _
            have hsnd : (((X₁ u).1 + ι_r3 ξ, (X₁ u).2) - X₁ u).2 = 0 :=
              sub_self (X₁ u).2
            rw [hfst, hsnd, norm_zero]
            have hι_le_rm : ‖ι_r3 ξ‖ ≤ r_m := by
              by_contra hlt
              push_neg at hlt
              nlinarith [norm_nonneg (ι_r3 ξ), h_norm_ι_sq ξ, hξ_sq, hr_m_pos]
            exact max_le (le_trans hι_le_rm hr_m_le_gp) (le_of_lt (half_pos hδ))
          · dsimp [Y']
            rw [if_neg hum]
            exact hY_dist u
        · intro v hv t ht hv_notIn w hw hw_snd
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv_lt | rfl
          · have hvm : v ≠ m := by omega
            have hY'v : Y' v = Y v := by dsimp [Y']; exact if_neg hvm
            have hw_snd_Y : (plEvalTri Y t w).2 = (Y v).2 := by
              rw [← hY'_eval_snd, hw_snd, hY'v]
            have hp_in : (v, t) ∈ P_vt :=
              Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hv_lt, List.mem_toFinset.mpr ht⟩,
                  hv_notIn⟩
            have h_clear_lb : r_m ≤ ‖projXY (plEvalTri Y t w).1 - projXY (Y v).1‖ :=
              le_trans (hr_m_le_eps (v, t) hp_in) ((heps_spec (v, t) hp_in).2 w hw hw_snd_Y)
            have h_vert_shift : ∀ u : ℕ,
                ‖projXY (Y' u).1 - projXY (Y u).1‖ ≤ r_m / 2 := by
              intro u
              dsimp [Y']
              split_ifs with hum
              · subst hum
                rw [h_projXY_add, h_projXY_ι, add_sub_cancel_left]
                exact hξ_norm
              · rw [sub_self, norm_zero]
                exact le_of_lt (half_pos hr_m_pos)
            rcases hw with ⟨hw1, hw2, hw3, hw_sum⟩
            have h_tri_diff :
                projXY (plEvalTri Y' t w).1 - projXY (plEvalTri Y t w).1 =
                  w.1 • (projXY (Y' t.1).1 - projXY (Y t.1).1) +
                  w.2.1 • (projXY (Y' t.2.1).1 - projXY (Y t.2.1).1) +
                  w.2.2 • (projXY (Y' t.2.2).1 - projXY (Y t.2.2).1) := by
              rw [h_eval_xy, h_eval_xy]
              simp only [smul_sub]
              abel
            have h_tri_shift :
                ‖projXY (plEvalTri Y' t w).1 - projXY (plEvalTri Y t w).1‖ ≤ r_m / 2 := by
              rw [h_tri_diff]
              have htri :
                  ‖w.1 • (projXY (Y' t.1).1 - projXY (Y t.1).1) +
                    w.2.1 • (projXY (Y' t.2.1).1 - projXY (Y t.2.1).1) +
                    w.2.2 • (projXY (Y' t.2.2).1 - projXY (Y t.2.2).1)‖ ≤
                  ‖w.1 • (projXY (Y' t.1).1 - projXY (Y t.1).1)‖ +
                  ‖w.2.1 • (projXY (Y' t.2.1).1 - projXY (Y t.2.1).1)‖ +
                  ‖w.2.2 • (projXY (Y' t.2.2).1 - projXY (Y t.2.2).1)‖ :=
                le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
              rw [norm_smul, norm_smul, norm_smul,
                Real.norm_of_nonneg hw1, Real.norm_of_nonneg hw2,
                Real.norm_of_nonneg hw3] at htri
              have b1 := mul_le_mul_of_nonneg_left (h_vert_shift t.1) hw1
              have b2 := mul_le_mul_of_nonneg_left (h_vert_shift t.2.1) hw2
              have b3 := mul_le_mul_of_nonneg_left (h_vert_shift t.2.2) hw3
              have hsum_c : w.1 * (r_m / 2) + w.2.1 * (r_m / 2) + w.2.2 * (r_m / 2) =
                  r_m / 2 := by
                calc w.1 * (r_m / 2) + w.2.1 * (r_m / 2) + w.2.2 * (r_m / 2)
                    = (w.1 + w.2.1 + w.2.2) * (r_m / 2) := by ring
                  _ = r_m / 2 := by rw [hw_sum, one_mul]
              linarith
            intro h_col
            rw [hY'v] at h_col
            have h_eq_neg :
                projXY (plEvalTri Y t w).1 - projXY (Y v).1 =
                  -(projXY (plEvalTri Y' t w).1 - projXY (plEvalTri Y t w).1) := by
              rw [h_col, neg_sub]
            have h_ub : ‖projXY (plEvalTri Y t w).1 - projXY (Y v).1‖ ≤ r_m / 2 := by
              rw [h_eq_neg, norm_neg]
              exact h_tri_shift
            linarith
          · have ht1_ne : t.1 ≠ v := fun h => hv_notIn (by simp [h])
            have ht2_ne : t.2.1 ≠ v := fun h => hv_notIn (by simp [h])
            have ht3_ne : t.2.2 ≠ v := fun h => hv_notIn (by simp [h])
            have hY't1 : Y' t.1 = Y t.1 := by dsimp [Y']; exact if_neg ht1_ne
            have hY't2 : Y' t.2.1 = Y t.2.1 := by dsimp [Y']; exact if_neg ht2_ne
            have hY't3 : Y' t.2.2 = Y t.2.2 := by dsimp [Y']; exact if_neg ht3_ne
            have h_eval_eq : plEvalTri Y' t w = plEvalTri Y t w := by
              unfold plEvalTri
              rw [hY't1, hY't2, hY't3]
            have hY'v_xy : projXY (Y' v).1 = projXY (Y v).1 + ξ := by
              dsimp [Y']
              rw [if_pos rfl, h_projXY_add, h_projXY_ι]
            have hw_snd_Y : (plEvalTri Y t w).2 = (Y v).2 := by
              rw [← h_eval_eq, hw_snd, hY'_snd_eq_Y]
            have ht1_lt : t.1 < V := (hTriV t ht).1
            have hYt1_ne : (Y t.1).2 ≠ (Y v).2 := by
              rw [hY_snd t.1, hY_snd v]
              exact hX₁_ne_all v hm_int t.1 ht1_lt ht1_ne
            have ht_rem : t ∈ T_rem :=
              List.mem_filter.mpr ⟨ht, decide_eq_true hv_notIn⟩
            have hline_mem : lineOf t ∈ lines_m :=
              List.mem_map_of_mem ht_rem
            have hline_spec : ∃ s : ℝ,
                projXY (plEvalTri Y t w).1 - projXY (Y v).1 =
                  (lineOf t).1 + s • (lineOf t).2 := by
              have hspec := Classical.choose_spec (h_slice_line Y t v hYt1_ne) w hw hw_snd_Y
              have hl_eq : lineOf t = Classical.choose (h_slice_line Y t v hYt1_ne) :=
                dif_pos hYt1_ne
              rwa [← hl_eq] at hspec
            obtain ⟨s, hs⟩ := hline_spec
            intro h_col
            rw [h_eval_eq, hY'v_xy] at h_col
            have hξ_eq : ξ = projXY (plEvalTri Y t w).1 - projXY (Y v).1 := by
              exact eq_sub_iff_add_eq'.mpr h_col.symm
            rw [hs] at hξ_eq
            exact hξ_avoid (lineOf t) hline_mem s hξ_eq

  obtain ⟨X, hX_snd, hX_fix, hX_dist1, hX_gp⟩ := h_ind N_in le_rfl
  refine ⟨X, ?_, ?_, ?_, ?_, ?_, hX_gp⟩
  · intro u _
    have h_split : X u - X₀ u = (X u - X₁ u) + (X₁ u - X₀ u) :=
      (sub_add_sub_cancel (X u) (X₁ u) (X₀ u)).symm
    rw [h_split]
    have htri := norm_add_le (X u - X₁ u) (X₁ u - X₀ u)
    linarith [hX_dist1 u, hX₁_dist u]
  · intro w hw_lo _
    have hw_ge_Nin : N_in ≤ w := by omega
    rw [hX_fix w hw_ge_Nin]
    exact hX₁_bdy w hw_lo
  · intro v hv_lo _
    rw [hX_fix v hv_lo]
  · intro v hv
    rw [hX_snd v]
    exact hX₁_pos v hv
  · intro v₁ v₂ hv12 hv2
    rw [hX_snd v₁, hX_snd v₂]
    exact hX₁_inj v₁ v₂ hv12 hv2


theorem pl_convex_segment_directional_injectivity (R : ℕ) (θ₀ : ℝ)
    (hR : 2 ≤ R) (hMesh : HexPolarMeshSpec R θ₀)
    (Y : ℕ → R3 × ℝ)
    (t₁ : ℕ × ℕ × ℕ) (ht₁ : t₁ ∈ hexPolarTriangles R)
    (w₁ : ℝ × ℝ × ℝ) (hw₁ : IsBarycentric3 w₁)
    (t₂ : ℕ × ℕ × ℕ) (ht₂ : t₂ ∈ hexPolarTriangles R)
    (w₂ : ℝ × ℝ × ℝ) (hw₂ : IsBarycentric3 w₂)
    (hDir : plEvalDom (hexPolarPoint R θ₀) t₁ w₁ ≠ plEvalDom (hexPolarPoint R θ₀) t₂ w₂ →
      plEvalTri Y t₁ w₁ ≠ plEvalTri Y t₂ w₂ ∨
      ∃ (L_ref : (ℝ × ℝ) →L[ℝ] (R3 × ℝ)) (c₀ : ℝ),
        0 < c₀ ∧
        c₀ ^ 2 * (polarRadius (plEvalDom (hexPolarPoint R θ₀) t₂ w₂ -
          plEvalDom (hexPolarPoint R θ₀) t₁ w₁)) ^ 2 ≤
          normSq4 (L_ref (plEvalDom (hexPolarPoint R θ₀) t₂ w₂ -
            plEvalDom (hexPolarPoint R θ₀) t₁ w₁)) ∧
        ∀ t ∈ hexPolarTriangles R,
          (∃ w : ℝ × ℝ × ℝ, IsBarycentric3 w ∧
            plEvalDom (hexPolarPoint R θ₀) t w ∈
              segment ℝ (plEvalDom (hexPolarPoint R θ₀) t₁ w₁)
                (plEvalDom (hexPolarPoint R θ₀) t₂ w₂)) →
          ‖(Y t.2.1 - Y t.1) - L_ref (hexPolarPoint R θ₀ t.2.1 - hexPolarPoint R θ₀ t.1)‖ ≤
            (c₀ / 32) / (R : ℝ) ∧
          ‖(Y t.2.2 - Y t.1) - L_ref (hexPolarPoint R θ₀ t.2.2 - hexPolarPoint R θ₀ t.1)‖ ≤
            (c₀ / 32) / (R : ℝ))
    (hEq : plEvalTri Y t₁ w₁ = plEvalTri Y t₂ w₂) :
    ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u :=
by
  have ⟨_hM_int, _hM_bdy, _hM_ringR, _hM_ringRm1, hM_tri, hM_conv, _hM_sub, hM_uniq, _hM_sign⟩ :=
    hMesh
  let P : ℕ → ℝ × ℝ := hexPolarPoint R θ₀
  let p₁ : ℝ × ℝ := plEvalDom P t₁ w₁
  let p₂ : ℝ × ℝ := plEvalDom P t₂ w₂
  by_cases hp_eq : p₁ = p₂
  · exact hM_uniq t₁ ht₁ w₁ hw₁ t₂ ht₂ w₂ hw₂ hp_eq
  · exfalso
    rcases hDir hp_eq with hEvalNe | ⟨L_ref, c₀, hc₀, hCoer, hEdgeErr⟩
    · exact hEvalNe hEq
    · have hR_real : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
      have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
      have h_pr_nonneg : ∀ z : ℝ × ℝ, 0 ≤ polarRadius z := fun _ => Real.sqrt_nonneg _
      have h_pr_sq : ∀ z : ℝ × ℝ, (polarRadius z) ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
        fun z => Real.sq_sqrt (by positivity)
      let v : ℝ × ℝ := p₂ - p₁
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hp_eq)
      have hv_sq_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
        by_contra hle
        push_neg at hle
        have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
        have hv2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
        exact hv_ne (Prod.ext hv1 hv2)
      have hv_pr_pos : 0 < polarRadius v := Real.sqrt_pos.mpr hv_sq_pos
      let W : R3 × ℝ := L_ref v
      have h_det_cs : ∀ a b : ℝ × ℝ, |a.1 * b.2 - a.2 * b.1| ≤ polarRadius a * polarRadius b := by
        intro a b
        have ha0 : 0 ≤ polarRadius a := h_pr_nonneg a
        have hb0 : 0 ≤ polarRadius b := h_pr_nonneg b
        have hsq : (a.1 * b.2 - a.2 * b.1) ^ 2 ≤ (polarRadius a * polarRadius b) ^ 2 := by
          rw [mul_pow, h_pr_sq a, h_pr_sq b]
          nlinarith [sq_nonneg (a.1 * b.1 + a.2 * b.2)]
        by_contra hlt
        push_neg at hlt
        have hprod0 : 0 ≤ polarRadius a * polarRadius b := mul_nonneg ha0 hb0
        nlinarith [sq_abs (a.1 * b.2 - a.2 * b.1)]
      have h_s1 : ∀ (t : ℕ × ℕ × ℕ), t ∈ hexPolarTriangles R →
          ∀ (w_a w_b : ℝ × ℝ × ℝ) (η : ℝ),
            IsBarycentric3 w_a → IsBarycentric3 w_b → 0 < η →
            plEvalDom P t w_b - plEvalDom P t w_a = η • v →
            ‖(Y t.2.1 - Y t.1) - L_ref (P t.2.1 - P t.1)‖ ≤ (c₀ / 32) / (R : ℝ) →
            ‖(Y t.2.2 - Y t.1) - L_ref (P t.2.2 - P t.1)‖ ≤ (c₀ / 32) / (R : ℝ) →
            inner4 (plEvalTri Y t w_a) W < inner4 (plEvalTri Y t w_b) W := by
        intro t ht w_a w_b η hw_a hw_b hη h_dom_step h_err1 h_err2
        have ⟨_, _, _, _, he1_pr, _, he31_pr, harea⟩ := hM_tri t ht
        let e₁ : ℝ × ℝ := P t.2.1 - P t.1
        let e₂ : ℝ × ℝ := P t.2.2 - P t.1
        let D : ℝ := e₁.1 * e₂.2 - e₁.2 * e₂.1
        have harea' : 1 / (2 * (R : ℝ) ^ 2) ≤ D := harea
        have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) harea'
        have hD_ne : D ≠ 0 := ne_of_gt hD_pos
        have he2_pr : polarRadius e₂ ≤ 2 / (R : ℝ) := by
          have h_eq : polarRadius e₂ = polarRadius (P t.1 - P t.2.2) := by
            unfold polarRadius
            congr 1
            simp only [e₂, Prod.fst_sub, Prod.snd_sub]
            ring
          rw [h_eq]
          exact he31_pr
        let c₁ : ℝ := (v.1 * e₂.2 - v.2 * e₂.1) / D
        let c₂ : ℝ := (e₁.1 * v.2 - e₁.2 * v.1) / D
        have hv_decomp : v = c₁ • e₁ + c₂ • e₂ := by
          apply Prod.ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, c₁, c₂]
            calc v.1 = (v.1 * D) / D := (mul_div_cancel_right₀ v.1 hD_ne).symm
              _ = ((v.1 * e₂.2 - v.2 * e₂.1) * e₁.1 + (e₁.1 * v.2 - e₁.2 * v.1) * e₂.1) / D := by
                    congr 1; dsimp only [D]; ring
              _ = (v.1 * e₂.2 - v.2 * e₂.1) / D * e₁.1 + (e₁.1 * v.2 - e₁.2 * v.1) / D * e₂.1 := by
                    ring
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, c₁, c₂]
            calc v.2 = (v.2 * D) / D := (mul_div_cancel_right₀ v.2 hD_ne).symm
              _ = ((v.1 * e₂.2 - v.2 * e₂.1) * e₁.2 + (e₁.1 * v.2 - e₁.2 * v.1) * e₂.2) / D := by
                    congr 1; dsimp only [D]; ring
              _ = (v.1 * e₂.2 - v.2 * e₂.1) / D * e₁.2 + (e₁.1 * v.2 - e₁.2 * v.1) / D * e₂.2 := by
                    ring
        let Δw₂ : ℝ := w_b.2.1 - w_a.2.1
        let Δw₃ : ℝ := w_b.2.2 - w_a.2.2
        have hw_a1 : w_a.1 = 1 - w_a.2.1 - w_a.2.2 := by linarith [hw_a.2.2.2]
        have hw_b1 : w_b.1 = 1 - w_b.2.1 - w_b.2.2 := by linarith [hw_b.2.2.2]
        have h_bary_dom : plEvalDom P t w_b - plEvalDom P t w_a = Δw₂ • e₁ + Δw₃ • e₂ := by
          unfold plEvalDom
          rw [hw_a1, hw_b1]
          simp only [Δw₂, Δw₃, e₁, e₂, sub_smul, one_smul, smul_sub]
          abel
        have h_bary_tri : plEvalTri Y t w_b - plEvalTri Y t w_a =
            Δw₂ • (Y t.2.1 - Y t.1) + Δw₃ • (Y t.2.2 - Y t.1) := by
          unfold plEvalTri
          rw [hw_a1, hw_b1]
          simp only [Δw₂, Δw₃, sub_smul, one_smul, smul_sub]
          abel
        have h_eq_dom : Δw₂ • e₁ + Δw₃ • e₂ = η • v := h_bary_dom.symm.trans h_dom_step
        have h_eq1 : Δw₂ * e₁.1 + Δw₃ * e₂.1 = η * v.1 := by
          simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst h_eq_dom
        have h_eq2 : Δw₂ * e₁.2 + Δw₃ * e₂.2 = η * v.2 := by
          simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd h_eq_dom
        have hΔw₂_D : Δw₂ * D = η * (v.1 * e₂.2 - v.2 * e₂.1) := by
          calc Δw₂ * D
              = (Δw₂ * e₁.1 + Δw₃ * e₂.1) * e₂.2 - (Δw₂ * e₁.2 + Δw₃ * e₂.2) * e₂.1 := by
                  dsimp only [D]; ring
            _ = η * (v.1 * e₂.2 - v.2 * e₂.1) := by rw [h_eq1, h_eq2]; ring
        have hΔw₃_D : Δw₃ * D = η * (e₁.1 * v.2 - e₁.2 * v.1) := by
          calc Δw₃ * D
              = e₁.1 * (Δw₂ * e₁.2 + Δw₃ * e₂.2) - e₁.2 * (Δw₂ * e₁.1 + Δw₃ * e₂.1) := by
                  dsimp only [D]; ring
            _ = η * (e₁.1 * v.2 - e₁.2 * v.1) := by rw [h_eq1, h_eq2]; ring
        have hΔw₂ : Δw₂ = η * c₁ := by
          dsimp only [c₁]
          calc Δw₂ = (Δw₂ * D) / D := by field_simp [hD_ne]
            _ = (η * (v.1 * e₂.2 - v.2 * e₂.1)) / D := by rw [hΔw₂_D]
            _ = η * ((v.1 * e₂.2 - v.2 * e₂.1) / D) := by ring
        have hΔw₃ : Δw₃ = η * c₂ := by
          dsimp only [c₂]
          calc Δw₃ = (Δw₃ * D) / D := by field_simp [hD_ne]
            _ = (η * (e₁.1 * v.2 - e₁.2 * v.1)) / D := by rw [hΔw₃_D]
            _ = η * ((e₁.1 * v.2 - e₁.2 * v.1) / D) := by ring
        let A_v : R3 × ℝ := c₁ • (Y t.2.1 - Y t.1) + c₂ • (Y t.2.2 - Y t.1)
        have h_tri_step : plEvalTri Y t w_b - plEvalTri Y t w_a = η • A_v := by
          rw [h_bary_tri, hΔw₂, hΔw₃]
          dsimp only [A_v]
          rw [mul_smul, mul_smul, smul_add]
        have hc₁_abs : |c₁| ≤ 4 * (R : ℝ) * polarRadius v := by
          dsimp only [c₁]
          rw [abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
          have hnum : |v.1 * e₂.2 - v.2 * e₂.1| ≤ polarRadius v * (2 / (R : ℝ)) :=
            le_trans (h_det_cs v e₂) (mul_le_mul_of_nonneg_left he2_pr (h_pr_nonneg v))
          have hden : polarRadius v * (2 / (R : ℝ)) ≤ (4 * (R : ℝ) * polarRadius v) * D := by
            calc polarRadius v * (2 / (R : ℝ))
                = (4 * (R : ℝ) * polarRadius v) * (1 / (2 * (R : ℝ) ^ 2)) := by
                    field_simp [hR_ne]; ring
              _ ≤ (4 * (R : ℝ) * polarRadius v) * D :=
                    mul_le_mul_of_nonneg_left harea' (mul_nonneg (by positivity) (h_pr_nonneg v))
          linarith
        have hc₂_abs : |c₂| ≤ 4 * (R : ℝ) * polarRadius v := by
          dsimp only [c₂]
          rw [abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
          have hnum : |e₁.1 * v.2 - e₁.2 * v.1| ≤ (2 / (R : ℝ)) * polarRadius v :=
            le_trans (h_det_cs e₁ v) (mul_le_mul_of_nonneg_right he1_pr (h_pr_nonneg v))
          have hden : (2 / (R : ℝ)) * polarRadius v ≤ (4 * (R : ℝ) * polarRadius v) * D := by
            calc (2 / (R : ℝ)) * polarRadius v
                = (4 * (R : ℝ) * polarRadius v) * (1 / (2 * (R : ℝ) ^ 2)) := by
                    field_simp [hR_ne]; ring
              _ ≤ (4 * (R : ℝ) * polarRadius v) * D :=
                    mul_le_mul_of_nonneg_left harea' (mul_nonneg (by positivity) (h_pr_nonneg v))
          linarith
        have hW_decomp : W = c₁ • L_ref e₁ + c₂ • L_ref e₂ := by
          dsimp only [W]
          conv_lhs => rw [hv_decomp]
          rw [map_add, map_smul, map_smul]
        let E : R3 × ℝ := A_v - W
        have hE_eq : E = c₁ • ((Y t.2.1 - Y t.1) - L_ref e₁) +
            c₂ • ((Y t.2.2 - Y t.1) - L_ref e₂) := by
          dsimp only [E, A_v]
          rw [hW_decomp]
          simp only [smul_sub]
          abel
        have hE_norm : ‖E‖ ≤ (c₀ / 4) * polarRadius v := by
          rw [hE_eq]
          have htri : ‖c₁ • ((Y t.2.1 - Y t.1) - L_ref e₁) +
              c₂ • ((Y t.2.2 - Y t.1) - L_ref e₂)‖ ≤
              |c₁| * ‖(Y t.2.1 - Y t.1) - L_ref e₁‖ +
              |c₂| * ‖(Y t.2.2 - Y t.1) - L_ref e₂‖ := by
            simpa [norm_smul, Real.norm_eq_abs] using
              norm_add_le (c₁ • ((Y t.2.1 - Y t.1) - L_ref e₁))
                (c₂ • ((Y t.2.2 - Y t.1) - L_ref e₂))
          have hb1 : |c₁| * ‖(Y t.2.1 - Y t.1) - L_ref e₁‖ ≤
              (4 * (R : ℝ) * polarRadius v) * ((c₀ / 32) / (R : ℝ)) :=
            mul_le_mul hc₁_abs h_err1 (norm_nonneg _) (mul_nonneg (by positivity) (h_pr_nonneg v))
          have hb2 : |c₂| * ‖(Y t.2.2 - Y t.1) - L_ref e₂‖ ≤
              (4 * (R : ℝ) * polarRadius v) * ((c₀ / 32) / (R : ℝ)) :=
            mul_le_mul hc₂_abs h_err2 (norm_nonneg _) (mul_nonneg (by positivity) (h_pr_nonneg v))
          have h_simp : 2 * ((4 * (R : ℝ) * polarRadius v) * ((c₀ / 32) / (R : ℝ))) =
              (c₀ / 4) * polarRadius v := by
            field_simp [hR_ne]; ring
          linarith
        have hE_normSq4 : normSq4 E ≤ (1 / 8) * (c₀ ^ 2 * (polarRadius v) ^ 2) := by
          have h1 : ‖E.1‖ ≤ ‖E‖ := norm_fst_le E
          have h2 : |E.2| ≤ ‖E‖ := by simpa [Real.norm_eq_abs] using norm_snd_le E
          have h1_sq : ‖E.1‖ ^ 2 ≤ ‖E‖ ^ 2 := by nlinarith [norm_nonneg E.1]
          have h2_sq : E.2 ^ 2 ≤ ‖E‖ ^ 2 := by nlinarith [sq_abs E.2, abs_nonneg E.2]
          have hE_sq : ‖E‖ ^ 2 ≤ ((c₀ / 4) * polarRadius v) ^ 2 := by
            nlinarith [norm_nonneg E]
          unfold normSq4
          nlinarith
        have h_quad_nn : 0 ≤ 4 * normSq4 E + 4 * inner4 E W + normSq4 W := by
          have h_nn : 0 ≤ normSq4 ((2 : ℝ) • E + W) := by
            unfold normSq4; positivity
          have h_exp1 : ‖((2 : ℝ) • E + W).1‖ ^ 2 =
              4 * ‖E.1‖ ^ 2 + 4 * inner ℝ E.1 W.1 + ‖W.1‖ ^ 2 := by
            change ‖(2 : ℝ) • E.1 + W.1‖ ^ 2 = _
            rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              real_inner_smul_left]
            ring
          have h_exp2 : (((2 : ℝ) • E + W).2) ^ 2 =
              4 * E.2 ^ 2 + 4 * (E.2 * W.2) + W.2 ^ 2 := by
            change (2 * E.2 + W.2) ^ 2 = _
            ring
          unfold normSq4 at h_nn
          rw [h_exp1, h_exp2] at h_nn
          unfold normSq4 inner4
          linarith
        have hAv_eq : A_v = E + W := by dsimp only [E]; abel
        have hAv_inner : inner4 A_v W = inner4 E W + normSq4 W := by
          rw [hAv_eq]
          unfold inner4 normSq4
          change inner ℝ (E.1 + W.1) W.1 + (E.2 + W.2) * W.2 = _
          rw [inner_add_left, real_inner_self_eq_norm_sq]
          ring
        have hAv_pos : 0 < inner4 A_v W := by
          have h_pos_base : 0 < c₀ ^ 2 * (polarRadius v) ^ 2 :=
            mul_pos (pow_pos hc₀ 2) (pow_pos hv_pr_pos 2)
          have hCoer' : c₀ ^ 2 * (polarRadius v) ^ 2 ≤ normSq4 W := hCoer
          linarith
        have h_qb_eq : plEvalTri Y t w_b = plEvalTri Y t w_a + η • A_v := by
          rw [← h_tri_step]
          abel
        have h_qb_inner : inner4 (plEvalTri Y t w_b) W =
            inner4 (plEvalTri Y t w_a) W + η * inner4 A_v W := by
          rw [h_qb_eq]
          unfold inner4
          change inner ℝ ((plEvalTri Y t w_a).1 + η • A_v.1) W.1 +
              ((plEvalTri Y t w_a).2 + η * A_v.2) * W.2 = _
          rw [inner_add_left, real_inner_smul_left]
          ring
        have h_step_pos : 0 < η * inner4 A_v W := mul_pos hη hAv_pos
        linarith
      let γ : ℝ → ℝ × ℝ := fun r => (1 - r) • p₁ + r • p₂
      have hγ_cont : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      let σ : (ℕ × ℕ × ℕ) → Set (ℝ × ℝ) :=
        fun t => {z | ∃ w : ℝ × ℝ × ℝ, IsBarycentric3 w ∧ z = plEvalDom P t w}
      have hσ_closed : ∀ t ∈ hexPolarTriangles R, IsClosed (σ t) := by
        intro t ht
        have ⟨_, _, _, _, _, _, _, harea⟩ := hM_tri t ht
        let e₁ : ℝ × ℝ := P t.2.1 - P t.1
        let e₂ : ℝ × ℝ := P t.2.2 - P t.1
        let D_t : ℝ := e₁.1 * e₂.2 - e₁.2 * e₂.1
        have hDt_pos : 0 < D_t := lt_of_lt_of_le (by positivity) harea
        have hDt_ne : D_t ≠ 0 := ne_of_gt hDt_pos
        let β₂ : ℝ × ℝ → ℝ :=
          fun z => ((z.1 - (P t.1).1) * e₂.2 - (z.2 - (P t.1).2) * e₂.1) / D_t
        let β₃ : ℝ × ℝ → ℝ :=
          fun z => (e₁.1 * (z.2 - (P t.1).2) - e₁.2 * (z.1 - (P t.1).1)) / D_t
        have hβ₂_cont : Continuous β₂ :=
          (((continuous_fst.sub continuous_const).mul continuous_const).sub
            ((continuous_snd.sub continuous_const).mul continuous_const)).div_const D_t
        have hβ₃_cont : Continuous β₃ :=
          ((continuous_const.mul (continuous_snd.sub continuous_const)).sub
            (continuous_const.mul (continuous_fst.sub continuous_const))).div_const D_t
        have hσ_eq : σ t = {z : ℝ × ℝ | 0 ≤ β₂ z ∧ 0 ≤ β₃ z ∧ β₂ z + β₃ z ≤ 1} := by
          ext z
          simp only [σ, Set.mem_setOf_eq]
          constructor
          · rintro ⟨w, ⟨hw1, hw2, hw3, hwsum⟩, rfl⟩
            have hw1_eq : w.1 = 1 - w.2.1 - w.2.2 := by linarith
            have hβ₂_eq : β₂ (plEvalDom P t w) = w.2.1 := by
              dsimp only [β₂]
              have hnum : ((plEvalDom P t w).1 - (P t.1).1) * e₂.2 -
                  ((plEvalDom P t w).2 - (P t.1).2) * e₂.1 = w.2.1 * D_t := by
                simp only [plEvalDom, e₁, e₂, D_t, Prod.fst_add, Prod.snd_add,
                  Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, hw1_eq]
                ring
              rw [hnum, mul_div_cancel_right₀ _ hDt_ne]
            have hβ₃_eq : β₃ (plEvalDom P t w) = w.2.2 := by
              dsimp only [β₃]
              have hnum : e₁.1 * ((plEvalDom P t w).2 - (P t.1).2) -
                  e₁.2 * ((plEvalDom P t w).1 - (P t.1).1) = w.2.2 * D_t := by
                simp only [plEvalDom, e₁, e₂, D_t, Prod.fst_add, Prod.snd_add,
                  Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, hw1_eq]
                ring
              rw [hnum, mul_div_cancel_right₀ _ hDt_ne]
            rw [hβ₂_eq, hβ₃_eq]
            exact ⟨hw2, hw3, by linarith⟩
          · rintro ⟨h2_nn, h3_nn, h23_le⟩
            refine ⟨(1 - β₂ z - β₃ z, β₂ z, β₃ z), ⟨by linarith, h2_nn, h3_nn, by ring⟩, ?_⟩
            let n₂ : ℝ := (z.1 - (P t.1).1) * e₂.2 - (z.2 - (P t.1).2) * e₂.1
            let n₃ : ℝ := e₁.1 * (z.2 - (P t.1).2) - e₁.2 * (z.1 - (P t.1).1)
            have hw1_div : 1 - β₂ z - β₃ z = (D_t - n₂ - n₃) / D_t := by
              change 1 - n₂ / D_t - n₃ / D_t = (D_t - n₂ - n₃) / D_t
              calc 1 - n₂ / D_t - n₃ / D_t
                  = D_t / D_t - n₂ / D_t - n₃ / D_t := by rw [div_self hDt_ne]
                _ = (D_t - n₂ - n₃) / D_t := by ring
            apply Prod.ext
            · simp only [plEvalDom, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
              rw [hw1_div]
              change z.1 = ((D_t - n₂ - n₃) / D_t) * (P t.1).1 +
                  (n₂ / D_t) * (P t.2.1).1 + (n₃ / D_t) * (P t.2.2).1
              have hnum : (D_t - n₂ - n₃) * (P t.1).1 + n₂ * (P t.2.1).1 + n₃ * (P t.2.2).1 =
                  z.1 * D_t := by
                simp only [n₂, n₃, e₁, e₂, D_t, Prod.fst_sub, Prod.snd_sub]
                ring
              calc z.1 = (z.1 * D_t) / D_t := (mul_div_cancel_right₀ z.1 hDt_ne).symm
                _ = ((D_t - n₂ - n₃) * (P t.1).1 + n₂ * (P t.2.1).1 + n₃ * (P t.2.2).1) / D_t := by
                      rw [hnum]
                _ = ((D_t - n₂ - n₃) / D_t) * (P t.1).1 +
                      (n₂ / D_t) * (P t.2.1).1 + (n₃ / D_t) * (P t.2.2).1 := by ring
            · simp only [plEvalDom, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
              rw [hw1_div]
              change z.2 = ((D_t - n₂ - n₃) / D_t) * (P t.1).2 +
                  (n₂ / D_t) * (P t.2.1).2 + (n₃ / D_t) * (P t.2.2).2
              have hnum : (D_t - n₂ - n₃) * (P t.1).2 + n₂ * (P t.2.1).2 + n₃ * (P t.2.2).2 =
                  z.2 * D_t := by
                simp only [n₂, n₃, e₁, e₂, D_t, Prod.fst_sub, Prod.snd_sub]
                ring
              calc z.2 = (z.2 * D_t) / D_t := (mul_div_cancel_right₀ z.2 hDt_ne).symm
                _ = ((D_t - n₂ - n₃) * (P t.1).2 + n₂ * (P t.2.1).2 + n₃ * (P t.2.2).2) / D_t := by
                      rw [hnum]
                _ = ((D_t - n₂ - n₃) / D_t) * (P t.1).2 +
                      (n₂ / D_t) * (P t.2.1).2 + (n₃ / D_t) * (P t.2.2).2 := by ring
        rw [hσ_eq]
        exact (isClosed_le continuous_const hβ₂_cont).inter
          ((isClosed_le continuous_const hβ₃_cont).inter
            (isClosed_le (hβ₂_cont.add hβ₃_cont) continuous_const))
      classical
      have hp₁_real : p₁ ∈ hexPolarRealization R θ₀ := ⟨t₁, ht₁, w₁, hw₁, rfl⟩
      have hp₂_real : p₂ ∈ hexPolarRealization R θ₀ := ⟨t₂, ht₂, w₂, hw₂, rfl⟩
      have h_s2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - τ| < δ →
            ∃ t ∈ hexPolarTriangles R, ∃ (w_τ w_s : ℝ × ℝ × ℝ),
              IsBarycentric3 w_τ ∧ IsBarycentric3 w_s ∧
              plEvalDom P t w_τ = γ τ ∧ plEvalDom P t w_s = γ s := by
        intro τ _hτ
        let B : Finset (ℕ × ℕ × ℕ) :=
          (hexPolarTriangles R).toFinset.filter (fun t => γ τ ∉ σ t)
        let U : Set ℝ := ⋂ t ∈ B, {r : ℝ | γ r ∉ σ t}
        have hU_open : IsOpen U := by
          apply isOpen_biInter_finset
          intro t htB
          have ht_in : t ∈ hexPolarTriangles R :=
            List.mem_toFinset.mp (Finset.mem_filter.mp htB).1
          exact (hσ_closed t ht_in).isOpen_compl.preimage hγ_cont
        have hτ_in_U : τ ∈ U := by
          rw [Set.mem_iInter₂]
          intro t htB
          exact (Finset.mem_filter.mp htB).2
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open τ hτ_in_U
        refine ⟨δ, hδ_pos, ?_⟩
        intro s hs hs_dist
        have hγs_seg : γ s ∈ segment ℝ p₁ p₂ := by
          rw [segment_eq_image]
          exact ⟨s, hs, rfl⟩
        obtain ⟨t, ht, w_s, hw_s, hγs_eq⟩ :=
          hM_conv.segment_subset hp₁_real hp₂_real hγs_seg
        have hγs_in_σ : γ s ∈ σ t := ⟨w_s, hw_s, hγs_eq⟩
        have hγτ_in_σ : γ τ ∈ σ t := by
          by_contra hγτ_not
          have htB : t ∈ B := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht, hγτ_not⟩
          have hs_ball : s ∈ Metric.ball τ δ := by
            rw [Metric.mem_ball, Real.dist_eq]
            exact hs_dist
          have hs_U : s ∈ U := hball hs_ball
          exact Set.mem_iInter₂.mp hs_U t htB hγs_in_σ
        obtain ⟨w_τ, hw_τ, hγτ_eq⟩ := hγτ_in_σ
        exact ⟨t, ht, w_τ, w_s, hw_τ, hw_s, hγτ_eq.symm, hγs_eq.symm⟩
      have h_tri_sum : ∀ t ∈ hexPolarTriangles R, ∀ w : ℝ × ℝ × ℝ,
          Finset.sum (Finset.range (hexPolarNumVerts R)) (fun u => (plTriWeight t w u) • Y u) =
            plEvalTri Y t w := by
        intro t ht w
        have ⟨ht1_lt, ht21_lt, ht22_lt, _, _, _, _, _⟩ := hM_tri t ht
        have h_term : (fun u : ℕ => (plTriWeight t w u) • Y u) =
            (fun u : ℕ =>
              ((if u = t.1 then w.1 • Y u else 0) +
               (if u = t.2.1 then w.2.1 • Y u else 0)) +
               (if u = t.2.2 then w.2.2 • Y u else 0)) := by
          funext u
          unfold plTriWeight
          rw [add_smul, add_smul]
          congr 1
          · congr 1 <;> split_ifs <;> simp
          · split_ifs <;> simp
        rw [h_term, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq_of_mem' _ t.1 _ (Finset.mem_range.mpr ht1_lt),
          Finset.sum_ite_eq_of_mem' _ t.2.1 _ (Finset.mem_range.mpr ht21_lt),
          Finset.sum_ite_eq_of_mem' _ t.2.2 _ (Finset.mem_range.mpr ht22_lt)]
        rfl
      have h_well_def : ∀ t_a ∈ hexPolarTriangles R, ∀ w_a : ℝ × ℝ × ℝ, IsBarycentric3 w_a →
          ∀ t_b ∈ hexPolarTriangles R, ∀ w_b : ℝ × ℝ × ℝ, IsBarycentric3 w_b →
            plEvalDom P t_a w_a = plEvalDom P t_b w_b →
            plEvalTri Y t_a w_a = plEvalTri Y t_b w_b := by
        intro t_a ht_a w_a hw_a t_b ht_b w_b hw_b hdom_eq
        have hw_eq := hM_uniq t_a ht_a w_a hw_a t_b ht_b w_b hw_b hdom_eq
        rw [← h_tri_sum t_a ht_a w_a, ← h_tri_sum t_b ht_b w_b]
        refine Finset.sum_congr rfl ?_
        intro u _
        rw [hw_eq u]
      let Y_hat : ℝ × ℝ → R3 × ℝ := fun z =>
        if hz : z ∈ hexPolarRealization R θ₀ then
          plEvalTri Y (Classical.choose hz) (Classical.choose (Classical.choose_spec hz).2)
        else 0
      have hY_hat_eq : ∀ t ∈ hexPolarTriangles R, ∀ w : ℝ × ℝ × ℝ, IsBarycentric3 w →
          Y_hat (plEvalDom P t w) = plEvalTri Y t w := by
        intro t ht w hw
        have hz : plEvalDom P t w ∈ hexPolarRealization R θ₀ := ⟨t, ht, w, hw, rfl⟩
        dsimp only [Y_hat]
        rw [dif_pos hz]
        have ht_spec := Classical.choose_spec hz
        have hw_spec := Classical.choose_spec ht_spec.2
        exact h_well_def (Classical.choose hz) ht_spec.1
          (Classical.choose ht_spec.2) hw_spec.1 t ht w hw hw_spec.2.symm
      let φ : ℝ → ℝ := fun s => inner4 (Y_hat (γ s)) W
      have hγ0 : γ 0 = p₁ := by
        dsimp only [γ]
        simp
      have hγ1 : γ 1 = p₂ := by
        dsimp only [γ]
        simp
      have hφ_eq : φ 0 = φ 1 := by
        dsimp only [φ]
        rw [hγ0, hγ1, hY_hat_eq t₁ ht₁ w₁ hw₁, hY_hat_eq t₂ ht₂ w₂ hw₂, hEq]
      have hγ_sub : ∀ r₁ r₂ : ℝ, γ r₂ - γ r₁ = (r₂ - r₁) • v := by
        intro r₁ r₂
        apply Prod.ext <;>
          simp only [γ, v, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          ring
      have hLoc : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
            (s < τ → τ - s < δ → φ s < φ τ) ∧
            (τ < s → s - τ < δ → φ τ < φ s) := by
        intro τ hτ
        obtain ⟨δ, hδ_pos, hδ⟩ := h_s2 τ hτ
        refine ⟨δ, hδ_pos, ?_⟩
        intro s hs
        have hγτ_seg : γ τ ∈ segment ℝ p₁ p₂ := by
          rw [segment_eq_image]
          exact ⟨τ, hτ, rfl⟩
        constructor
        · intro hs_lt h_diff
          have hs_abs : |s - τ| < δ := by
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs_lt)]
            exact h_diff
          obtain ⟨t, ht, w_τ, w_s, hw_τ, hw_s, hdom_τ, hdom_s⟩ := hδ s hs hs_abs
          have ⟨herr1, herr2⟩ := hEdgeErr t ht ⟨w_τ, hw_τ, by rw [hdom_τ]; exact hγτ_seg⟩
          have hstep_dom : plEvalDom P t w_τ - plEvalDom P t w_s = (τ - s) • v := by
            rw [hdom_τ, hdom_s, hγ_sub]
          have hlt := h_s1 t ht w_s w_τ (τ - s) hw_s hw_τ (sub_pos.mpr hs_lt)
            hstep_dom herr1 herr2
          dsimp only [φ]
          rw [← hdom_s, ← hdom_τ, hY_hat_eq t ht w_s hw_s, hY_hat_eq t ht w_τ hw_τ]
          exact hlt
        · intro hτ_lt h_diff
          have hs_abs : |s - τ| < δ := by
            rw [abs_of_pos (sub_pos.mpr hτ_lt)]
            exact h_diff
          obtain ⟨t, ht, w_τ, w_s, hw_τ, hw_s, hdom_τ, hdom_s⟩ := hδ s hs hs_abs
          have ⟨herr1, herr2⟩ := hEdgeErr t ht ⟨w_τ, hw_τ, by rw [hdom_τ]; exact hγτ_seg⟩
          have hstep_dom : plEvalDom P t w_s - plEvalDom P t w_τ = (s - τ) • v := by
            rw [hdom_s, hdom_τ, hγ_sub]
          have hlt := h_s1 t ht w_τ w_s (s - τ) hw_τ hw_s (sub_pos.mpr hτ_lt)
            hstep_dom herr1 herr2
          dsimp only [φ]
          rw [← hdom_τ, ← hdom_s, hY_hat_eq t ht w_τ hw_τ, hY_hat_eq t ht w_s hw_s]
          exact hlt
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hLoc 0 ⟨le_rfl, zero_le_one⟩
      let τ₁ : ℝ := min (1 / 2) (δ₀ / 2)
      have hτ₁_pos : 0 < τ₁ := lt_min (by norm_num) (by linarith)
      have hτ₁_le1 : τ₁ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      have hτ₁_mem : τ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hτ₁_pos, hτ₁_le1⟩
      have hτ₁_diff : τ₁ - 0 < δ₀ := by
        have hle : τ₁ ≤ δ₀ / 2 := min_le_right _ _
        linarith
      have h0_lt_τ₁ : φ 0 < φ τ₁ := (hδ₀ τ₁ hτ₁_mem).2 hτ₁_pos hτ₁_diff
      let S : Set ℝ := {s : ℝ | s ∈ Set.Icc (0 : ℝ) 1 ∧ φ τ₁ ≤ φ s}
      have hτ₁_in_S : τ₁ ∈ S := ⟨hτ₁_mem, le_rfl⟩
      have hS_ne : S.Nonempty := ⟨τ₁, hτ₁_in_S⟩
      have hS_bdd : BddAbove S := ⟨1, fun _ hs => hs.1.2⟩
      let τ_star : ℝ := sSup S
      have hτ₁_le_star : τ₁ ≤ τ_star := le_csSup hS_bdd hτ₁_in_S
      have hstar_le1 : τ_star ≤ 1 := csSup_le hS_ne (fun _ hs => hs.1.2)
      have hstar_mem : τ_star ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (le_of_lt hτ₁_pos) hτ₁_le_star, hstar_le1⟩
      obtain ⟨δ_star, hδ_star_pos, hδ_star⟩ := hLoc τ_star hstar_mem
      have hstar_sub_lt : τ_star - δ_star < sSup S := by
        dsimp only [τ_star]
        linarith
      obtain ⟨s₀, hs₀_S, hs₀_gt⟩ := exists_lt_of_lt_csSup hS_ne hstar_sub_lt
      have hs₀_le : s₀ ≤ τ_star := le_csSup hS_bdd hs₀_S
      have hstar_in_S : τ_star ∈ S := by
        refine ⟨hstar_mem, ?_⟩
        rcases lt_or_eq_of_le hs₀_le with hs₀_lt | rfl
        · have hlt : φ s₀ < φ τ_star :=
            (hδ_star s₀ hs₀_S.1).1 hs₀_lt (by linarith)
          exact le_of_lt (lt_of_le_of_lt hs₀_S.2 hlt)
        · exact hs₀_S.2
      have hstar_eq1 : τ_star = 1 := by
        by_contra hne1
        have hstar_lt1 : τ_star < 1 := lt_of_le_of_ne hstar_le1 hne1
        let τ' : ℝ := min 1 (τ_star + δ_star / 2)
        have hstar_lt_p : τ_star < τ' := lt_min hstar_lt1 (by linarith)
        have hp_mem : τ' ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans hstar_mem.1 (le_of_lt hstar_lt_p), min_le_left _ _⟩
        have hp_diff : τ' - τ_star < δ_star := by
          have hle : τ' ≤ τ_star + δ_star / 2 := min_le_right _ _
          linarith
        have hφ_lt : φ τ_star < φ τ' := (hδ_star τ' hp_mem).2 hstar_lt_p hp_diff
        have hp_in_S : τ' ∈ S :=
          ⟨hp_mem, le_of_lt (lt_of_le_of_lt hstar_in_S.2 hφ_lt)⟩
        have hp_le_star : τ' ≤ τ_star := le_csSup hS_bdd hp_in_S
        linarith
      have h1_in_S : (1 : ℝ) ∈ S := by
        rw [← hstar_eq1]
        exact hstar_in_S
      have hτ₁_le_1 : φ τ₁ ≤ φ 1 := h1_in_S.2
      linarith


theorem hex_polar_link_and_det2_bounds (R : ℕ) (θ₀ : ℝ)
    (hR : 2 ≤ R) (hMesh : HexPolarMeshSpec R θ₀) :
    (∀ (v : ℕ), v < hexPolarNumIntVerts R →
      ∀ u ∈ hexPolarLink R v,
        u < hexPolarNumVerts R ∧
        hexPolarPoint R θ₀ u ∈ disk2 ∧
        polarRadius (hexPolarPoint R θ₀ u - hexPolarPoint R θ₀ v) ≤ 2 / (R : ℝ)) ∧
    (∀ (e₁ e₂ : ℝ × ℝ) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (W₁ W₂ : ℝ × ℝ)
      (sv c_det M₁ ε : ℝ),
      (sv = 1 ∨ sv = -1) →
      0 < c_det → 1 ≤ M₁ → 0 ≤ ε →
      polarRadius e₁ ≤ 2 / (R : ℝ) →
      polarRadius e₂ ≤ 2 / (R : ℝ) →
      1 / (2 * (R : ℝ) ^ 2) ≤ e₁.1 * e₂.2 - e₁.2 * e₂.1 →
      c_det ≤ sv * det2Linear L →
      (∀ u : ℝ × ℝ, polarRadius (L u) ≤ M₁ * polarRadius u) →
      polarRadius (W₁ - L e₁) ≤ ε →
      polarRadius (W₂ - L e₂) ≤ ε →
      ε ≤ min (M₁ / (R : ℝ)) (c_det / (24 * M₁ * (R : ℝ))) →
      0 < sv * (W₁.1 * W₂.2 - W₁.2 * W₂.1)) :=
by
  have hR2_real : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
  have h_pr_nonneg : ∀ z : ℝ × ℝ, 0 ≤ polarRadius z := fun _ => Real.sqrt_nonneg _
  have h_pr_sq : ∀ z : ℝ × ℝ, (polarRadius z) ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
    fun z => Real.sq_sqrt (by positivity)
  have h_pr_zero : polarRadius (0 : ℝ × ℝ) = 0 := by
    unfold polarRadius
    simp
  have h_pr_neg : ∀ z : ℝ × ℝ, polarRadius (-z) = polarRadius z := by
    intro z
    unfold polarRadius
    simp
  have h_pr_sub_comm : ∀ a b : ℝ × ℝ, polarRadius (a - b) = polarRadius (b - a) := by
    intro a b
    rw [← h_pr_neg (a - b), neg_sub]
  constructor
  · intro v _hv u hu_lk
    have h_walk : ∀ (S : ℕ → Prop) (pairs : List (ℕ × ℕ)),
        (∀ p ∈ pairs, S p.2) →
        ∀ (fuel cur : ℕ), S cur → ∀ w ∈ hexPolarLinkWalk pairs fuel cur, S w := by
      intro S pairs h_snd fuel
      induction fuel with
      | zero =>
          intro cur _ w hw
          simp [hexPolarLinkWalk] at hw
      | succ k ih =>
          intro cur hcur w hw
          simp only [hexPolarLinkWalk, List.mem_cons] at hw
          rcases hw with rfl | hw_rest
          · exact hcur
          · refine ih (((pairs.find? (fun p => p.1 == cur)).map Prod.snd).getD cur) ?_ w hw_rest
            cases hfind : pairs.find? (fun p => p.1 == cur) with
            | none => simpa using hcur
            | some q => simpa using h_snd q (List.mem_of_find?_eq_some hfind)
    let S_v : ℕ → Prop := fun w =>
      ∃ t ∈ hexPolarTriangles R, v ∈ [t.1, t.2.1, t.2.2] ∧ w ∈ [t.1, t.2.1, t.2.2]
    let f : ℕ × ℕ × ℕ → Option (ℕ × ℕ) := fun t =>
      if t.1 == v then some (t.2.1, t.2.2)
      else if t.2.1 == v then some (t.2.2, t.1)
      else if t.2.2 == v then some (t.1, t.2.1)
      else none
    have h_pairs : ∀ p ∈ (hexPolarTriangles R).filterMap f, S_v p.1 ∧ S_v p.2 := by
      intro p hp
      obtain ⟨t, ht, hft⟩ := List.mem_filterMap.mp hp
      dsimp only [f] at hft
      by_cases h1 : (t.1 == v) = true
      · rw [if_pos h1] at hft
        injection hft with hp_eq
        have hv_eq : t.1 = v := beq_iff_eq.mp h1
        dsimp only [S_v]
        rw [← hp_eq, ← hv_eq]
        exact ⟨⟨t, ht, by simp, by simp⟩, ⟨t, ht, by simp, by simp⟩⟩
      · rw [if_neg h1] at hft
        by_cases h2 : (t.2.1 == v) = true
        · rw [if_pos h2] at hft
          injection hft with hp_eq
          have hv_eq : t.2.1 = v := beq_iff_eq.mp h2
          dsimp only [S_v]
          rw [← hp_eq, ← hv_eq]
          exact ⟨⟨t, ht, by simp, by simp⟩, ⟨t, ht, by simp, by simp⟩⟩
        · rw [if_neg h2] at hft
          by_cases h3 : (t.2.2 == v) = true
          · rw [if_pos h3] at hft
            injection hft with hp_eq
            have hv_eq : t.2.2 = v := beq_iff_eq.mp h3
            dsimp only [S_v]
            rw [← hp_eq, ← hv_eq]
            exact ⟨⟨t, ht, by simp, by simp⟩, ⟨t, ht, by simp, by simp⟩⟩
          · rw [if_neg h3] at hft
            cases hft
    have hu_Sv : S_v u := by
      unfold hexPolarLink at hu_lk
      change u ∈ (let pairs := (hexPolarTriangles R).filterMap f
        match pairs with
        | [] => []
        | p0 :: _ => hexPolarLinkWalk pairs pairs.length p0.1) at hu_lk
      dsimp only at hu_lk
      generalize hp_list : (hexPolarTriangles R).filterMap f = pairs at hu_lk
      cases pairs with
      | nil =>
          simp at hu_lk
      | cons p0 rest =>
          dsimp only at hu_lk
          have hp0_mem : p0 ∈ (hexPolarTriangles R).filterMap f := by
            rw [hp_list]
            simp
          have h_snd : ∀ p ∈ p0 :: rest, S_v p.2 := by
            intro p hp
            apply (h_pairs p ?_).2
            rw [hp_list]
            exact hp
          exact h_walk S_v (p0 :: rest) h_snd (p0 :: rest).length p0.1
            (h_pairs p0 hp0_mem).1 u hu_lk
    obtain ⟨t, ht, hv_t, hu_t⟩ := hu_Sv
    obtain ⟨hM_int, hM_bdy, _, _, hM_tri, _, _, _, _⟩ := hMesh
    obtain ⟨ht1_lt, ht21_lt, ht22_lt, _, he12, he23, he31, _⟩ := hM_tri t ht
    have hu_lt : u < hexPolarNumVerts R := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_t
      rcases hu_t with rfl | rfl | rfl <;> assumption
    refine ⟨hu_lt, ?_, ?_⟩
    · by_cases hu_int : u < hexPolarNumIntVerts R
      · have h_open : (hexPolarPoint R θ₀ u).1 ^ 2 + (hexPolarPoint R θ₀ u).2 ^ 2 < 1 ^ 2 :=
          hM_int u hu_int
        change (hexPolarPoint R θ₀ u).1 ^ 2 + (hexPolarPoint R θ₀ u).2 ^ 2 ≤ 1
        nlinarith
      · have h_circ : (hexPolarPoint R θ₀ u).1 ^ 2 + (hexPolarPoint R θ₀ u).2 ^ 2 = 1 :=
          hM_bdy u (by omega) hu_lt
        change (hexPolarPoint R θ₀ u).1 ^ 2 + (hexPolarPoint R θ₀ u).2 ^ 2 ≤ 1
        linarith
    · have h0_le : 0 ≤ 2 / (R : ℝ) := div_nonneg (by norm_num) (le_of_lt hR_pos)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_t hv_t
      rcases hu_t with rfl | rfl | rfl <;> rcases hv_t with rfl | rfl | rfl
      · rw [sub_self, h_pr_zero]; exact h0_le
      · rw [h_pr_sub_comm]; exact he12
      · exact he31
      · exact he12
      · rw [sub_self, h_pr_zero]; exact h0_le
      · rw [h_pr_sub_comm]; exact he23
      · rw [h_pr_sub_comm]; exact he31
      · exact he23
      · rw [sub_self, h_pr_zero]; exact h0_le
  · intro e₁ e₂ L W₁ W₂ sv c_det M₁ ε hsv hc_det hM₁ hε he₁ he₂ harea hdetL hL_ub hW₁ hW₂ hε_ub
    have hM₁_pos : 0 < M₁ := by linarith
    have hM₁_ne : M₁ ≠ 0 := ne_of_gt hM₁_pos
    have hL_decomp : ∀ u : ℝ × ℝ,
        (L u).1 = u.1 * (L (1, 0)).1 + u.2 * (L (0, 1)).1 ∧
        (L u).2 = u.1 * (L (1, 0)).2 + u.2 * (L (0, 1)).2 := by
      intro u
      have hu_eq : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      have hLu : L u = u.1 • L (1, 0) + u.2 • L (0, 1) := by
        conv_lhs => rw [hu_eq]
        rw [L.map_add, L.map_smul, L.map_smul]
      rw [hLu]
      exact ⟨rfl, rfl⟩
    have hdet_mul : sv * ((L e₁).1 * (L e₂).2 - (L e₁).2 * (L e₂).1) =
        (e₁.1 * e₂.2 - e₁.2 * e₂.1) * (sv * det2Linear L) := by
      obtain ⟨h11, h12⟩ := hL_decomp e₁
      obtain ⟨h21, h22⟩ := hL_decomp e₂
      rw [h11, h12, h21, h22]
      unfold det2Linear
      ring
    have hDL_lb : c_det / (2 * (R : ℝ) ^ 2) ≤
        sv * ((L e₁).1 * (L e₂).2 - (L e₁).2 * (L e₂).1) := by
      have h_area_pos : 0 < 1 / (2 * (R : ℝ) ^ 2) :=
        div_pos one_pos (mul_pos two_pos (pow_pos hR_pos 2))
      have h_prod : (1 / (2 * (R : ℝ) ^ 2)) * c_det ≤
          (e₁.1 * e₂.2 - e₁.2 * e₂.1) * (sv * det2Linear L) :=
        mul_le_mul harea hdetL (le_of_lt hc_det) (le_trans (le_of_lt h_area_pos) harea)
      have h_lhs_eq : (1 / (2 * (R : ℝ) ^ 2)) * c_det = c_det / (2 * (R : ℝ) ^ 2) := by ring
      rw [h_lhs_eq] at h_prod
      rw [hdet_mul]
      exact h_prod
    have h_cs_det : ∀ a b : ℝ × ℝ, |a.1 * b.2 - a.2 * b.1| ≤ polarRadius a * polarRadius b := by
      intro a b
      have h_prod_nonneg : 0 ≤ polarRadius a * polarRadius b :=
        mul_nonneg (h_pr_nonneg a) (h_pr_nonneg b)
      have h_sq_diff : (polarRadius a * polarRadius b) ^ 2 - |a.1 * b.2 - a.2 * b.1| ^ 2 =
          (a.1 * b.1 + a.2 * b.2) ^ 2 := by
        rw [mul_pow, h_pr_sq a, h_pr_sq b, sq_abs]
        ring
      by_contra hlt
      push_neg at hlt
      nlinarith [sq_nonneg (a.1 * b.1 + a.2 * b.2)]
    let η₁ : ℝ × ℝ := W₁ - L e₁
    let η₂ : ℝ × ℝ := W₂ - L e₂
    have hLe₁_pr : polarRadius (L e₁) ≤ 2 * M₁ / (R : ℝ) := by
      calc polarRadius (L e₁)
          ≤ M₁ * polarRadius e₁ := hL_ub e₁
        _ ≤ M₁ * (2 / (R : ℝ)) := mul_le_mul_of_nonneg_left he₁ (le_of_lt hM₁_pos)
        _ = 2 * M₁ / (R : ℝ) := by ring
    have hLe₂_pr : polarRadius (L e₂) ≤ 2 * M₁ / (R : ℝ) := by
      calc polarRadius (L e₂)
          ≤ M₁ * polarRadius e₂ := hL_ub e₂
        _ ≤ M₁ * (2 / (R : ℝ)) := mul_le_mul_of_nonneg_left he₂ (le_of_lt hM₁_pos)
        _ = 2 * M₁ / (R : ℝ) := by ring
    let D_W : ℝ := W₁.1 * W₂.2 - W₁.2 * W₂.1
    let D_L : ℝ := (L e₁).1 * (L e₂).2 - (L e₁).2 * (L e₂).1
    have h_diff_eq : D_W - D_L =
        ((L e₁).1 * η₂.2 - (L e₁).2 * η₂.1) +
        (η₁.1 * (L e₂).2 - η₁.2 * (L e₂).1) +
        (η₁.1 * η₂.2 - η₁.2 * η₂.1) := by
      change (W₁.1 * W₂.2 - W₁.2 * W₂.1) - ((L e₁).1 * (L e₂).2 - (L e₁).2 * (L e₂).1) =
        ((L e₁).1 * (W₂.2 - (L e₂).2) - (L e₁).2 * (W₂.1 - (L e₂).1)) +
        ((W₁.1 - (L e₁).1) * (L e₂).2 - (W₁.2 - (L e₁).2) * (L e₂).1) +
        ((W₁.1 - (L e₁).1) * (W₂.2 - (L e₂).2) - (W₁.2 - (L e₁).2) * (W₂.1 - (L e₂).1))
      ring
    have ht1 : |(L e₁).1 * η₂.2 - (L e₁).2 * η₂.1| ≤ (2 * M₁ / (R : ℝ)) * ε := by
      calc |(L e₁).1 * η₂.2 - (L e₁).2 * η₂.1|
          ≤ polarRadius (L e₁) * polarRadius η₂ := h_cs_det (L e₁) η₂
        _ ≤ (2 * M₁ / (R : ℝ)) * ε :=
            mul_le_mul hLe₁_pr hW₂ (h_pr_nonneg η₂) (div_nonneg (by positivity) (le_of_lt hR_pos))
    have ht2 : |η₁.1 * (L e₂).2 - η₁.2 * (L e₂).1| ≤ ε * (2 * M₁ / (R : ℝ)) := by
      calc |η₁.1 * (L e₂).2 - η₁.2 * (L e₂).1|
          ≤ polarRadius η₁ * polarRadius (L e₂) := h_cs_det η₁ (L e₂)
        _ ≤ ε * (2 * M₁ / (R : ℝ)) :=
            mul_le_mul hW₁ hLe₂_pr (h_pr_nonneg (L e₂)) hε
    have ht3 : |η₁.1 * η₂.2 - η₁.2 * η₂.1| ≤ ε * ε := by
      calc |η₁.1 * η₂.2 - η₁.2 * η₂.1|
          ≤ polarRadius η₁ * polarRadius η₂ := h_cs_det η₁ η₂
        _ ≤ ε * ε := mul_le_mul hW₁ hW₂ (h_pr_nonneg η₂) hε
    have hε_le_1 : ε ≤ M₁ / (R : ℝ) := le_trans hε_ub (min_le_left _ _)
    have hε_le_2 : ε ≤ c_det / (24 * M₁ * (R : ℝ)) := le_trans hε_ub (min_le_right _ _)
    have hε_sq : ε * ε ≤ (M₁ / (R : ℝ)) * ε := mul_le_mul_of_nonneg_right hε_le_1 hε
    have h_abs_tri : |D_W - D_L| ≤
        |(L e₁).1 * η₂.2 - (L e₁).2 * η₂.1| +
        |η₁.1 * (L e₂).2 - η₁.2 * (L e₂).1| +
        |η₁.1 * η₂.2 - η₁.2 * η₂.1| := by
      rw [h_diff_eq]
      exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    have h_abs_5 : |D_W - D_L| ≤ (5 * M₁ / (R : ℝ)) * ε := by
      have h_lin : (2 * M₁ / (R : ℝ)) * ε + ε * (2 * M₁ / (R : ℝ)) + (M₁ / (R : ℝ)) * ε =
          (5 * M₁ / (R : ℝ)) * ε := by ring
      linarith
    have h_abs_final : |D_W - D_L| ≤ 5 * c_det / (24 * (R : ℝ) ^ 2) := by
      have h_mul : (5 * M₁ / (R : ℝ)) * ε ≤
          (5 * M₁ / (R : ℝ)) * (c_det / (24 * M₁ * (R : ℝ))) :=
        mul_le_mul_of_nonneg_left hε_le_2 (div_nonneg (by positivity) (le_of_lt hR_pos))
      have h_cancel : (5 * M₁ / (R : ℝ)) * (c_det / (24 * M₁ * (R : ℝ))) =
          5 * c_det / (24 * (R : ℝ) ^ 2) := by
        field_simp [hM₁_ne, hR_ne]
      linarith
    obtain ⟨h_err_lo, h_err_hi⟩ := abs_le.mp h_abs_final
    have h_pos_term : 0 < c_det / ((R : ℝ) ^ 2) := div_pos hc_det (pow_pos hR_pos 2)
    have h_half_eq : c_det / (2 * (R : ℝ) ^ 2) = (1 / 2) * (c_det / ((R : ℝ) ^ 2)) := by ring
    have h_524_eq : 5 * c_det / (24 * (R : ℝ) ^ 2) = (5 / 24) * (c_det / ((R : ℝ) ^ 2)) := by ring
    change 0 < sv * D_W
    change c_det / (2 * (R : ℝ) ^ 2) ≤ sv * D_L at hDL_lb
    rcases hsv with rfl | rfl <;> linarith

