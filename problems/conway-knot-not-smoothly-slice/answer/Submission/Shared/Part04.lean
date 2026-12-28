import ChallengeDeps
import Mathlib
import Submission.Shared.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem subdivPoly_image_and_simple (R : ℝ) (F : R3 → R3)
    (hInj : Set.InjOn F (closedCube3 R))
    (planes : List (R3 × ℝ))
    (hPlanes : ∀ C : Set R3, C ⊆ closedCube3 R → Convex ℝ C →
      (∀ p ∈ planes, (∀ x ∈ C, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ C, p.2 ≤ inner ℝ p.1 x)) →
      ∃ A : R3 →ᵃ[ℝ] R3, 0 < LinearMap.det A.linear ∧ Set.EqOn F A C)
    (V : List R3)
    (hSimple : IsSimplePoly V)
    (hInCube : plPolyImage V ⊆ closedCube3 R) :
    IsSimplePoly ((subdivPoly planes V).map F) ∧
    plPolyImage ((subdivPoly planes V).map F) = F '' plPolyImage V :=
by
  let chainEval : List R3 → R3 → ℝ → R3 := fun L endV t =>
    let k : ℕ := (Int.floor t).toNat
    let α : ℝ := t - (k : ℝ)
    if hk : k < L.length then
      let nextV : R3 := if hk1 : k + 1 < L.length then L[k + 1]'hk1 else endV
      (1 - α) • (L[k]'hk) + α • nextV
    else
      endV
  have hFloorIdx : ∀ (m : ℕ) (t : ℝ), t ∈ Set.Ico (0 : ℝ) (m : ℝ) →
      (Int.floor t).toNat < m ∧
      (((Int.floor t).toNat : ℕ) : ℤ) = Int.floor t ∧
      0 ≤ t - (((Int.floor t).toNat : ℕ) : ℝ) ∧
      t - (((Int.floor t).toNat : ℕ) : ℝ) < 1 := by
    rintro m t ⟨ht0, htm⟩
    have hfl0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
    have hk_int : (((Int.floor t).toNat : ℕ) : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl0
    have hfl_lt : Int.floor t < (m : ℤ) := Int.floor_lt.mpr (by exact_mod_cast htm)
    have hk_lt : (Int.floor t).toNat < m := by omega
    have hk_real : (((Int.floor t).toNat : ℕ) : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hk_int
    refine ⟨hk_lt, hk_int, ?_, ?_⟩
    · rw [hk_real]; linarith [Int.floor_le t]
    · rw [hk_real]; linarith [Int.lt_floor_add_one t]
  have hPlCurveEq : ∀ (U : List R3), U ≠ [] →
      ∀ t ∈ Set.Ico (0 : ℝ) (U.length : ℝ),
      plCurve U t = chainEval U (U.headD 0) t := by
    intro U hU t ht
    obtain ⟨hk, _, _, _⟩ := hFloorIdx U.length t ht
    have hn_pos : 0 < U.length := Nat.zero_lt_of_lt hk
    have hn : U.length ≠ 0 := ne_of_gt hn_pos
    have hHeadU : U.headD 0 = U[0]'hn_pos := by
      cases U with
      | nil => exact False.elim (hU rfl)
      | cons u₀ u_rest => rfl
    have hn_rpos : (0 : ℝ) < (U.length : ℝ) := Nat.cast_pos.mpr hn_pos
    have hfl_div : Int.floor (t / (U.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      simp only [Int.cast_zero, zero_add]
      exact ⟨div_nonneg ht.1 (le_of_lt hn_rpos), (div_lt_one hn_rpos).mpr ht.2⟩
    have hs_eq : t - (U.length : ℝ) * (Int.floor (t / (U.length : ℝ)) : ℝ) = t := by
      rw [hfl_div]; ring
    have hmod0 : (Int.floor t).toNat % U.length = (Int.floor t).toNat := Nat.mod_eq_of_lt hk
    simp only [plCurve, chainEval, hn, ↓reduceDIte, hs_eq, hk, hmod0]
    congr 1
    congr 1
    by_cases hk1 : (Int.floor t).toNat + 1 < U.length
    · have hmod1 : ((Int.floor t).toNat + 1) % U.length = (Int.floor t).toNat + 1 :=
        Nat.mod_eq_of_lt hk1
      simp only [hk1, hmod1, ↓reduceDIte]
    · have hk1_eq : (Int.floor t).toNat + 1 = U.length := by omega
      have hmod1 : ((Int.floor t).toNat + 1) % U.length = 0 := by
        rw [hk1_eq, Nat.mod_self]
      simp only [hk1, hmod1, ↓reduceDIte, hHeadU]
  have hVertMem : ∀ (U : List R3) (z : R3), z ∈ U → z ∈ plPolyImage U := by
    intro U z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    have hU : U ≠ [] := by intro h; simp [h] at hk
    have ht : (k : ℝ) ∈ Set.Ico (0 : ℝ) (U.length : ℝ) :=
      ⟨Nat.cast_nonneg k, Nat.cast_lt.mpr hk⟩
    refine ⟨(k : ℝ), ht, ?_⟩
    rw [hPlCurveEq U hU (k : ℝ) ht]
    have hfl : Int.floor (k : ℝ) = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨le_refl _, by linarith⟩
    dsimp only [chainEval]
    simp only [hfl, Int.toNat_natCast, sub_self, sub_zero, one_smul, zero_smul, add_zero, hk,
      ↓reduceDIte]
  have hChainSingle : ∀ (x endV : R3) (u : ℝ), u ∈ Set.Ico (0 : ℝ) 1 →
      chainEval [x] endV u = (1 - u) • x + u • endV := by
    intro x endV u ⟨hu0, hu1⟩
    have hfl : Int.floor u = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨hu0, hu1⟩
    dsimp only [chainEval]
    simp [hfl]
  have hChainAppendLeft : ∀ (L₁ L₂ : List R3) (endV : R3), L₂ ≠ [] →
      ∀ t ∈ Set.Ico (0 : ℝ) (L₁.length : ℝ),
      chainEval (L₁ ++ L₂) endV t = chainEval L₁ (L₂.headD 0) t := by
    intro L₁ L₂ endV hL₂ t ht
    cases L₂ with
    | nil => exact False.elim (hL₂ rfl)
    | cons y rest₂ =>
      obtain ⟨hk, _, _, _⟩ := hFloorIdx L₁.length t ht
      dsimp only [chainEval, List.headD_cons]
      set k : ℕ := (Int.floor t).toNat
      have hk_L₁ : k < L₁.length := hk
      have hk_app : k < (L₁ ++ (y :: rest₂)).length := by simp; omega
      have hk1_app : k + 1 < (L₁ ++ (y :: rest₂)).length := by simp; omega
      simp only [hk_app, hk1_app, hk_L₁, ↓reduceDIte]
      have hv0 : (L₁ ++ (y :: rest₂))[k]'hk_app = L₁[k]'hk_L₁ :=
        List.getElem_append_left hk_L₁
      rw [hv0]
      congr 1
      congr 1
      by_cases hk1 : k + 1 < L₁.length
      · simp only [hk1, ↓reduceDIte]
        exact List.getElem_append_left hk1
      · simp only [hk1, ↓reduceDIte]
        have hk1_eq : L₁.length ≤ k + 1 := by omega
        rw [List.getElem_append_right hk1_eq]
        have hidx : k + 1 - L₁.length = 0 := by omega
        simp only [hidx]
        rfl
  have hChainAppendRight : ∀ (L₁ L₂ : List R3) (endV : R3),
      ∀ t ∈ Set.Ico (L₁.length : ℝ) (((L₁ ++ L₂).length : ℕ) : ℝ),
      chainEval (L₁ ++ L₂) endV t = chainEval L₂ endV (t - (L₁.length : ℝ)) := by
    intro L₁ L₂ endV t ⟨ht_lo, ht_hi⟩
    dsimp only [chainEval]
    set m : ℕ := L₁.length
    have ht_sub : t - (m : ℝ) ∈ Set.Ico (0 : ℝ) (L₂.length : ℝ) := by
      simp only [List.length_append, Nat.cast_add] at ht_hi
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hk', hk'_int, _, _⟩ := hFloorIdx L₂.length (t - (m : ℝ)) ht_sub
    set k' : ℕ := (Int.floor (t - (m : ℝ))).toNat
    have hk'_lt : k' < L₂.length := hk'
    have hfl_sub : Int.floor (t - (m : ℝ)) = Int.floor t - (m : ℤ) :=
      Int.floor_sub_natCast t m
    have hfl_t : Int.floor t = ((m + k' : ℕ) : ℤ) := by
      have : (k' : ℤ) = Int.floor (t - (m : ℝ)) := hk'_int
      push_cast
      omega
    have htoNat_t : (Int.floor t).toNat = m + k' := by
      rw [hfl_t, Int.toNat_natCast]
    have hα_eq : t - (((m + k' : ℕ) : ℝ)) = (t - (m : ℝ)) - (k' : ℝ) := by
      push_cast; ring
    have hk_app : m + k' < (L₁ ++ L₂).length := by
      simp only [List.length_append]
      exact Nat.add_lt_add_left hk'_lt m
    simp only [htoNat_t, hk_app, hk'_lt, ↓reduceDIte, hα_eq]
    have hv0 : (L₁ ++ L₂)[m + k']'hk_app = L₂[k']'hk'_lt := by
      have hge : L₁.length ≤ m + k' := Nat.le_add_right m k'
      rw [List.getElem_append_right hge]
      have hsub : m + k' - L₁.length = k' := Nat.add_sub_cancel_left m k'
      simp only [hsub]
    rw [hv0]
    congr 1
    congr 1
    by_cases hk'1 : k' + 1 < L₂.length
    · have hk1_app : m + k' + 1 < (L₁ ++ L₂).length := by
        simp only [List.length_append]; omega
      simp only [hk1_app, hk'1, ↓reduceDIte]
      have hge : L₁.length ≤ m + k' + 1 := by omega
      rw [List.getElem_append_right hge]
      have hidx : m + k' + 1 - L₁.length = k' + 1 := by omega
      simp only [hidx]
    · have hk1_app : ¬ (m + k' + 1 < (L₁ ++ L₂).length) := by
        simp only [List.length_append]; omega
      simp only [hk1_app, hk'1, ↓reduceDIte]
  have hCubeConv : Convex ℝ (closedCube3 R) := by
    intro x hx y hy a b ha hb hab i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x i + b * y i|
        ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = |a| * |x i| + |b| * |y i| := by rw [abs_mul, abs_mul]
      _ = a * |x i| + b * |y i| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
                                      (mul_le_mul_of_nonneg_left (hy i) hb)
      _ = (a + b) * R := by ring
      _ = R := by rw [hab, one_mul]
  have hEdgeProps : ∀ (X Y : R3),
      (1 ≤ (subdivEdge planes X Y).length ∧
       (subdivEdge planes X Y).headD 0 = X ∧
       ∃ φ : ℝ → ℝ,
         Set.BijOn φ (Set.Ico (0 : ℝ) ((subdivEdge planes X Y).length : ℝ)) (Set.Ico (0 : ℝ) 1) ∧
         ∀ w ∈ Set.Ico (0 : ℝ) ((subdivEdge planes X Y).length : ℝ),
           chainEval (subdivEdge planes X Y) Y w = (1 - φ w) • X + φ w • Y) ∧
      (X ∈ closedCube3 R → Y ∈ closedCube3 R →
        ∀ w ∈ Set.Ico (0 : ℝ) ((subdivEdge planes X Y).length : ℝ),
          chainEval ((subdivEdge planes X Y).map F) (F Y) w =
            F (chainEval (subdivEdge planes X Y) Y w)) := by
    intro X Y
    let S : Finset ℝ := cutParamFinset planes X Y
    let ts : List ℝ := S.sort (· ≤ ·)
    let d : ℕ := ts.length
    have hE_def : subdivEdge planes X Y = ts.map (fun t => (1 - t) • X + t • Y) := rfl
    have hE_len : (subdivEdge planes X Y).length = d := by
      rw [hE_def, List.length_map]
    have hS_bounds : ∀ t ∈ S, 0 ≤ t ∧ t < 1 := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht_rest
      · exact ⟨le_refl 0, zero_lt_one⟩
      · rw [List.mem_toFinset, List.mem_map] at ht_rest
        rcases ht_rest with ⟨p, hp_filt, rfl⟩
        rw [List.mem_filter, decide_eq_true_eq] at hp_filt
        rcases hp_filt.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hden : 0 < inner ℝ p.1 Y - inner ℝ p.1 X := by linarith
          exact ⟨le_of_lt (div_pos (by linarith) hden), (div_lt_one hden).mpr (by linarith)⟩
        · have hden : 0 < inner ℝ p.1 X - inner ℝ p.1 Y := by linarith
          have hne1 : inner ℝ p.1 Y - inner ℝ p.1 X ≠ 0 := by linarith
          have hne2 : inner ℝ p.1 X - inner ℝ p.1 Y ≠ 0 := by linarith
          have heq : (p.2 - inner ℝ p.1 X) / (inner ℝ p.1 Y - inner ℝ p.1 X) =
              (inner ℝ p.1 X - p.2) / (inner ℝ p.1 X - inner ℝ p.1 Y) := by
            field_simp [hne1, hne2]; ring
          rw [heq]
          exact ⟨le_of_lt (div_pos (by linarith) hden), (div_lt_one hden).mpr (by linarith)⟩
    have hts_mem : ∀ t : ℝ, t ∈ ts ↔ t ∈ S := fun _ => Finset.mem_sort (· ≤ ·)
    have hPairLE : List.Pairwise (· ≤ ·) ts := Finset.pairwise_sort S (· ≤ ·)
    have hPairNE : List.Pairwise (· ≠ ·) ts :=
      List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup S (· ≤ ·))
    have hPairLT : List.Pairwise (· < ·) ts :=
      (hPairLE.and hPairNE).imp (fun h => lt_of_le_of_ne h.1 h.2)
    have h0_mem : (0 : ℝ) ∈ ts := (hts_mem 0).mpr (Finset.mem_insert_self 0 _)
    have hd_pos : 0 < d := List.length_pos_of_mem h0_mem
    have hd_ge1 : 1 ≤ d := hd_pos
    have hts0 : ts[0]'hd_pos = 0 := by
      obtain ⟨j, hj, hj0⟩ := List.mem_iff_getElem.mp h0_mem
      by_cases hjz : j = 0
      · subst hjz; exact hj0
      · have hlt0 : ts[0]'hd_pos < ts[j]'hj :=
          (List.pairwise_iff_getElem.mp hPairLT) 0 j hd_pos hj (Nat.pos_of_ne_zero hjz)
        have hnonneg0 :=
          (hS_bounds (ts[0]'hd_pos) ((hts_mem _).mp (List.getElem_mem hd_pos))).1
        linarith
    have hHeadE : (subdivEdge planes X Y).headD 0 = X := by
      rw [hE_def]
      have h0_copy : ts[0]'hd_pos = 0 := hts0
      cases hts_eq : ts with
      | nil =>
        have : d = 0 := by simp [d, hts_eq]
        omega
      | cons t₀ ts_tail =>
        have ht₀ : t₀ = 0 := by simpa [hts_eq] using h0_copy
        simp [ht₀]
    let t_ext : ℕ → ℝ := fun j => if hj : j < d then ts[j]'hj else 1
    have ht_ext_0 : t_ext 0 = 0 := by simp [t_ext, hd_pos, hts0]
    have ht_ext_d : t_ext d = 1 := by simp [t_ext]
    have ht_ext_lt : ∀ i j : ℕ, i < j → j ≤ d → t_ext i < t_ext j := by
      intro i j hij hjd
      by_cases hjl : j < d
      · have hil : i < d := Nat.lt_trans hij hjl
        simp only [t_ext, hil, hjl, ↓reduceDIte]
        exact (List.pairwise_iff_getElem.mp hPairLT) i j hil hjl hij
      · have hjeq : j = d := by omega
        have hil : i < d := by omega
        subst hjeq
        simp only [t_ext, hil, lt_irrefl, ↓reduceDIte]
        exact (hS_bounds _ ((hts_mem _).mp (List.getElem_mem _))).2
    have ht_ext_mono : ∀ i j : ℕ, i ≤ j → j ≤ d → t_ext i ≤ t_ext j := by
      intro i j hij hjd
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_refl _
      · exact le_of_lt (ht_ext_lt i j hlt hjd)
    let Z : ℕ → R3 := fun j => (1 - t_ext j) • X + t_ext j • Y
    have hEval_Z : ∀ w ∈ Set.Ico (0 : ℝ) (d : ℝ),
        let r : ℕ := (Int.floor w).toNat
        let α : ℝ := w - (r : ℝ)
        chainEval (subdivEdge planes X Y) Y w = (1 - α) • Z r + α • Z (r + 1) := by
      intro w hw
      obtain ⟨hr_lt, _, _, _⟩ := hFloorIdx d w hw
      dsimp only [chainEval]
      set r : ℕ := (Int.floor w).toNat
      have hr_E : r < (subdivEdge planes X Y).length := by rw [hE_len]; exact hr_lt
      simp only [hr_E, ↓reduceDIte]
      have hv0 : (subdivEdge planes X Y)[r]'hr_E = Z r := by
        simp only [hE_def, List.getElem_map, Z, t_ext, hr_lt, ↓reduceDIte]
      rw [hv0]
      congr 1
      congr 1
      by_cases hr1 : r + 1 < (subdivEdge planes X Y).length
      · have hr1_d : r + 1 < d := by rwa [← hE_len]
        simp only [hr1, ↓reduceDIte]
        simp only [hE_def, List.getElem_map, Z, t_ext, hr1_d, ↓reduceDIte]
      · have hr1_d : ¬ (r + 1 < d) := by rwa [← hE_len]
        simp only [hr1, ↓reduceDIte, Z, t_ext, hr1_d, sub_self, zero_smul, one_smul, zero_add]
    have hEvalMap_Z : ∀ w ∈ Set.Ico (0 : ℝ) (d : ℝ),
        let r : ℕ := (Int.floor w).toNat
        let α : ℝ := w - (r : ℝ)
        chainEval ((subdivEdge planes X Y).map F) (F Y) w =
          (1 - α) • F (Z r) + α • F (Z (r + 1)) := by
      intro w hw
      obtain ⟨hr_lt, _, _, _⟩ := hFloorIdx d w hw
      dsimp only [chainEval]
      set r : ℕ := (Int.floor w).toNat
      have hr_E : r < (subdivEdge planes X Y).length := by rw [hE_len]; exact hr_lt
      have hr_map : r < ((subdivEdge planes X Y).map F).length := by
        rw [List.length_map]; exact hr_E
      simp only [hr_map, ↓reduceDIte]
      have hv0 : ((subdivEdge planes X Y).map F)[r]'hr_map = F (Z r) := by
        rw [List.getElem_map]
        congr 1
        simp only [hE_def, List.getElem_map, Z, t_ext, hr_lt, ↓reduceDIte]
      rw [hv0]
      congr 1
      congr 1
      by_cases hr1 : r + 1 < ((subdivEdge planes X Y).map F).length
      · have hr1_d : r + 1 < d := by rw [List.length_map, hE_len] at hr1; exact hr1
        simp only [hr1, ↓reduceDIte, List.getElem_map]
        congr 1
        simp only [hE_def, List.getElem_map, Z, t_ext, hr1_d, ↓reduceDIte]
      · have hr1_d : ¬ (r + 1 < d) := by rw [List.length_map, hE_len] at hr1; exact hr1
        simp only [hr1, ↓reduceDIte, Z, t_ext, hr1_d, sub_self, zero_smul, one_smul, zero_add]
    refine ⟨?_, ?_⟩
    · refine ⟨by rw [hE_len]; exact hd_ge1, hHeadE, ?_⟩
      let φ : ℝ → ℝ := fun w =>
        let r : ℕ := (Int.floor w).toNat
        let α : ℝ := w - (r : ℝ)
        (1 - α) * t_ext r + α * t_ext (r + 1)
      have hφ_bounds : ∀ w ∈ Set.Ico (0 : ℝ) (d : ℝ),
          t_ext (Int.floor w).toNat ≤ φ w ∧ φ w < t_ext ((Int.floor w).toNat + 1) := by
        intro w hw
        obtain ⟨hr_lt, _, hα0, hα1⟩ := hFloorIdx d w hw
        let r : ℕ := (Int.floor w).toNat
        have hstep : t_ext r < t_ext (r + 1) :=
          ht_ext_lt r (r + 1) (Nat.lt_succ_self r) (by omega)
        have hlo : 0 ≤ (w - (r : ℝ)) * (t_ext (r + 1) - t_ext r) :=
          mul_nonneg hα0 (by linarith)
        have hhi : 0 < (1 - (w - (r : ℝ))) * (t_ext (r + 1) - t_ext r) :=
          mul_pos (by linarith) (by linarith)
        dsimp only [φ]
        exact ⟨by linarith, by linarith⟩
      have hMaps : Set.MapsTo φ (Set.Ico (0 : ℝ) (d : ℝ)) (Set.Ico (0 : ℝ) 1) := by
        intro w hw
        obtain ⟨hr_lt, _, _, _⟩ := hFloorIdx d w hw
        obtain ⟨hlo, hhi⟩ := hφ_bounds w hw
        have h0_le : 0 ≤ t_ext (Int.floor w).toNat := by
          rw [← ht_ext_0]
          exact ht_ext_mono 0 _ (Nat.zero_le _) (by omega)
        have hle_1 : t_ext ((Int.floor w).toNat + 1) ≤ 1 := by
          rw [← ht_ext_d]
          exact ht_ext_mono _ d (by omega) (le_refl d)
        exact ⟨le_trans h0_le hlo, lt_of_lt_of_le hhi hle_1⟩
      have hStrictMono : StrictMonoOn φ (Set.Ico (0 : ℝ) (d : ℝ)) := by
        intro w₁ hw₁ w₂ hw₂ hlt
        obtain ⟨hr₁, hr₁_int, _, _⟩ := hFloorIdx d w₁ hw₁
        obtain ⟨hr₂, hr₂_int, _, _⟩ := hFloorIdx d w₂ hw₂
        have hfl_le : Int.floor w₁ ≤ Int.floor w₂ := Int.floor_mono (le_of_lt hlt)
        have hr_le : (Int.floor w₁).toNat ≤ (Int.floor w₂).toNat := by omega
        rcases eq_or_lt_of_le hr_le with hreq | hrlt
        · let r : ℕ := (Int.floor w₁).toNat
          have hstep : t_ext r < t_ext (r + 1) :=
            ht_ext_lt r (r + 1) (Nat.lt_succ_self r) (by omega)
          have hdiff : φ w₂ - φ w₁ = (w₂ - w₁) * (t_ext (r + 1) - t_ext r) := by
            dsimp only [φ]
            rw [← hreq]
            ring
          have hpos : 0 < (w₂ - w₁) * (t_ext (r + 1) - t_ext r) :=
            mul_pos (by linarith) (by linarith)
          linarith
        · have h1 : φ w₁ < t_ext ((Int.floor w₁).toNat + 1) := (hφ_bounds w₁ hw₁).2
          have h2 : t_ext ((Int.floor w₁).toNat + 1) ≤ t_ext (Int.floor w₂).toNat :=
            ht_ext_mono _ _ (by omega) (by omega)
          have h3 : t_ext (Int.floor w₂).toNat ≤ φ w₂ := (hφ_bounds w₂ hw₂).1
          exact lt_of_lt_of_le h1 (le_trans h2 h3)
      have hSurj : Set.SurjOn φ (Set.Ico (0 : ℝ) (d : ℝ)) (Set.Ico (0 : ℝ) 1) := by
        intro β ⟨hβ0, hβ1⟩
        have hFind : ∀ m : ℕ, m < d → t_ext 0 ≤ β → β < t_ext (m + 1) →
            ∃ r < m + 1, t_ext r ≤ β ∧ β < t_ext (r + 1) := by
          intro m
          induction m with
          | zero =>
            intro _ h0 h1
            exact ⟨0, Nat.zero_lt_one, h0, h1⟩
          | succ m' ih =>
            intro hm' h0 h1
            by_cases hmid : β < t_ext (m' + 1)
            · obtain ⟨r, hr, hlo, hhi⟩ := ih (by omega) h0 hmid
              exact ⟨r, by omega, hlo, hhi⟩
            · exact ⟨m' + 1, Nat.lt_succ_self (m' + 1), le_of_not_gt hmid, h1⟩
        have hd_sub : d - 1 + 1 = d := by omega
        obtain ⟨r, hr_lt, hlo, hhi⟩ := hFind (d - 1) (by omega)
          (by rw [ht_ext_0]; exact hβ0)
          (by rw [hd_sub, ht_ext_d]; exact hβ1)
        rw [hd_sub] at hr_lt
        have hstep : 0 < t_ext (r + 1) - t_ext r := by linarith
        let α : ℝ := (β - t_ext r) / (t_ext (r + 1) - t_ext r)
        have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hstep)
        have hα1 : α < 1 := (div_lt_one hstep).mpr (by linarith)
        let w : ℝ := (r : ℝ) + α
        have hw_mem : w ∈ Set.Ico (0 : ℝ) (d : ℝ) := by
          have hr_succ : (r : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr_lt
          exact ⟨by dsimp only [w]; linarith [Nat.cast_nonneg (α := ℝ) r], by dsimp only [w]; linarith⟩
        refine ⟨w, hw_mem, ?_⟩
        have hfl_w : Int.floor w = (r : ℤ) := by
          rw [Int.floor_eq_iff]
          push_cast
          exact ⟨by dsimp only [w]; linarith, by dsimp only [w]; linarith⟩
        have htoNat_w : (Int.floor w).toNat = r := by rw [hfl_w, Int.toNat_natCast]
        have hw_sub : w - (r : ℝ) = α := by dsimp only [w]; ring
        dsimp only [φ]
        rw [htoNat_w, hw_sub]
        dsimp only [α]
        have hne : t_ext (r + 1) - t_ext r ≠ 0 := ne_of_gt hstep
        field_simp [hne]
        ring
      refine ⟨φ, ?_, ?_⟩
      · rw [hE_len]
        exact ⟨hMaps, hStrictMono.injOn, hSurj⟩
      · intro w hw
        rw [hE_len] at hw
        rw [hEval_Z w hw]
        let r : ℕ := (Int.floor w).toNat
        let α : ℝ := w - (r : ℝ)
        calc (1 - α) • ((1 - t_ext r) • X + t_ext r • Y) +
              α • ((1 - t_ext (r + 1)) • X + t_ext (r + 1) • Y)
            = ((1 - α) * (1 - t_ext r) + α * (1 - t_ext (r + 1))) • X +
              ((1 - α) * t_ext r + α * t_ext (r + 1)) • Y := by
                rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
                    add_smul, add_smul]
                abel
          _ = (1 - φ w) • X + φ w • Y := by
                congr 2
                dsimp only [φ, r, α]
                ring
    · intro hX hY w hw
      rw [hE_len] at hw
      obtain ⟨hr_lt, _, hα0, hα1⟩ := hFloorIdx d w hw
      let r : ℕ := (Int.floor w).toNat
      let α : ℝ := w - (r : ℝ)
      let a : ℝ := t_ext r
      let b : ℝ := t_ext (r + 1)
      have ha0 : 0 ≤ a := by
        dsimp only [a]
        rw [← ht_ext_0]
        exact ht_ext_mono 0 r (Nat.zero_le r) (by omega)
      have hab : a < b := ht_ext_lt r (r + 1) (Nat.lt_succ_self r) (by omega)
      have hb1 : b ≤ 1 := by
        dsimp only [b]
        rw [← ht_ext_d]
        exact ht_ext_mono (r + 1) d (by omega) (le_refl d)
      have hZr_cube : Z r ∈ closedCube3 R :=
        hCubeConv hX hY (by linarith) ha0 (sub_add_cancel 1 a)
      have hZr1_cube : Z (r + 1) ∈ closedCube3 R :=
        hCubeConv hX hY (by linarith) (by linarith) (sub_add_cancel 1 b)
      let C_r : Set R3 := segment ℝ (Z r) (Z (r + 1))
      have hCr_sub : C_r ⊆ closedCube3 R := hCubeConv.segment_subset hZr_cube hZr1_cube
      have hCr_conv : Convex ℝ C_r := convex_segment (Z r) (Z (r + 1))
      have hCr_planes : ∀ p ∈ planes,
          (∀ z ∈ C_r, inner ℝ p.1 z ≤ p.2) ∨ (∀ z ∈ C_r, p.2 ≤ inner ℝ p.1 z) := by
        intro p hp
        by_contra hNot
        push Not at hNot
        rcases hNot with ⟨⟨z₁, hz₁, hgt⟩, ⟨z₂, hz₂, hlt⟩⟩
        rcases hz₁ with ⟨α₁, β₁, hα₁, hβ₁, hsum₁, rfl⟩
        rcases hz₂ with ⟨α₂, β₂, hα₂, hβ₂, hsum₂, rfl⟩
        let u₁ : ℝ := α₁ * a + β₁ * b
        let u₂ : ℝ := α₂ * a + β₂ * b
        have hu₁_lo : a ≤ u₁ := by
          have : 0 ≤ β₁ * (b - a) := mul_nonneg hβ₁ (by linarith)
          have hcomb : u₁ - a = β₁ * (b - a) := by
            dsimp only [u₁]; linear_combination a * hsum₁
          linarith
        have hu₁_hi : u₁ ≤ b := by
          have : 0 ≤ α₁ * (b - a) := mul_nonneg hα₁ (by linarith)
          have hcomb : b - u₁ = α₁ * (b - a) := by
            dsimp only [u₁]; linear_combination -b * hsum₁
          linarith
        have hu₂_lo : a ≤ u₂ := by
          have : 0 ≤ β₂ * (b - a) := mul_nonneg hβ₂ (by linarith)
          have hcomb : u₂ - a = β₂ * (b - a) := by
            dsimp only [u₂]; linear_combination a * hsum₂
          linarith
        have hu₂_hi : u₂ ≤ b := by
          have : 0 ≤ α₂ * (b - a) := mul_nonneg hα₂ (by linarith)
          have hcomb : b - u₂ = α₂ * (b - a) := by
            dsimp only [u₂]; linear_combination -b * hsum₂
          linarith
        have hz₁_eq : α₁ • Z r + β₁ • Z (r + 1) = (1 - u₁) • X + u₁ • Y := by
          dsimp only [Z]
          change α₁ • ((1 - a) • X + a • Y) + β₁ • ((1 - b) • X + b • Y) =
            (1 - u₁) • X + u₁ • Y
          calc α₁ • ((1 - a) • X + a • Y) + β₁ • ((1 - b) • X + b • Y)
              = (α₁ * (1 - a) + β₁ * (1 - b)) • X + (α₁ * a + β₁ * b) • Y := by
                  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
                      add_smul, add_smul]
                  abel
            _ = (1 - u₁) • X + u₁ • Y := by
                  congr 2
                  dsimp only [u₁]
                  linear_combination hsum₁
        have hz₂_eq : α₂ • Z r + β₂ • Z (r + 1) = (1 - u₂) • X + u₂ • Y := by
          dsimp only [Z]
          change α₂ • ((1 - a) • X + a • Y) + β₂ • ((1 - b) • X + b • Y) =
            (1 - u₂) • X + u₂ • Y
          calc α₂ • ((1 - a) • X + a • Y) + β₂ • ((1 - b) • X + b • Y)
              = (α₂ * (1 - a) + β₂ * (1 - b)) • X + (α₂ * a + β₂ * b) • Y := by
                  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
                      add_smul, add_smul]
                  abel
            _ = (1 - u₂) • X + u₂ • Y := by
                  congr 2
                  dsimp only [u₂]
                  linear_combination hsum₂
        rw [hz₁_eq, inner_add_right, inner_smul_right, inner_smul_right] at hgt
        rw [hz₂_eq, inner_add_right, inner_smul_right, inner_smul_right] at hlt
        let xX : ℝ := inner ℝ p.1 X
        let xY : ℝ := inner ℝ p.1 Y
        have hgt' : p.2 < (1 - u₁) * xX + u₁ * xY := hgt
        have hlt' : (1 - u₂) * xX + u₂ * xY < p.2 := hlt
        have hu₁_0 : 0 ≤ u₁ := le_trans ha0 hu₁_lo
        have hu₁_1 : u₁ ≤ 1 := le_trans hu₁_hi hb1
        have hu₂_0 : 0 ≤ u₂ := le_trans ha0 hu₂_lo
        have hu₂_1 : u₂ ≤ 1 := le_trans hu₂_hi hb1
        have hNotBothLE : ¬ (xX ≤ p.2 ∧ xY ≤ p.2) := by
          rintro ⟨hXle, hYle⟩
          have h1 : (1 - u₁) * xX ≤ (1 - u₁) * p.2 :=
            mul_le_mul_of_nonneg_left hXle (by linarith)
          have h2 : u₁ * xY ≤ u₁ * p.2 :=
            mul_le_mul_of_nonneg_left hYle hu₁_0
          linarith
        have hNotBothGE : ¬ (p.2 ≤ xX ∧ p.2 ≤ xY) := by
          rintro ⟨hXge, hYge⟩
          have h1 : (1 - u₂) * p.2 ≤ (1 - u₂) * xX :=
            mul_le_mul_of_nonneg_left hXge (by linarith)
          have h2 : u₂ * p.2 ≤ u₂ * xY :=
            mul_le_mul_of_nonneg_left hYge hu₂_0
          linarith
        have hSplit : strictSplitsSeg p X Y := by
          by_cases hxX_lt : xX < p.2
          · refine Or.inl ⟨hxX_lt, ?_⟩
            by_contra hxY_le
            exact hNotBothLE ⟨le_of_lt hxX_lt, le_of_not_gt hxY_le⟩
          · have hxX_ge : p.2 ≤ xX := le_of_not_gt hxX_lt
            have hxY_lt : xY < p.2 := by
              by_contra hxY_ge
              exact hNotBothGE ⟨hxX_ge, le_of_not_gt hxY_ge⟩
            have hxX_gt : p.2 < xX := by
              by_contra hxX_le
              exact hNotBothLE ⟨le_of_not_gt hxX_le, le_of_lt hxY_lt⟩
            exact Or.inr ⟨hxY_lt, hxX_gt⟩
        let tStar : ℝ := (p.2 - xX) / (xY - xX)
        have htStar_S : tStar ∈ S := by
          apply Finset.mem_insert_of_mem
          rw [List.mem_toFinset, List.mem_map]
          exact ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hSplit⟩, rfl⟩
        have htStar_ts : tStar ∈ ts := (hts_mem tStar).mpr htStar_S
        obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp htStar_ts
        have hm_d : m < d := hm_lt
        have ht_ext_m : t_ext m = tStar := by simp [t_ext, hm_d, hm_eq]
        have hBetween : a < tStar ∧ tStar < b := by
          rcases hSplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hden : 0 < xY - xX := by dsimp only [xX, xY]; linarith
            have hne : xY - xX ≠ 0 := ne_of_gt hden
            have hid₁ : (1 - u₁) * xX + u₁ * xY - p.2 = (u₁ - tStar) * (xY - xX) := by
              dsimp only [tStar]; field_simp [hne]; ring
            have hid₂ : (1 - u₂) * xX + u₂ * xY - p.2 = (u₂ - tStar) * (xY - xX) := by
              dsimp only [tStar]; field_simp [hne]; ring
            have hu₂_lt : u₂ < tStar := by
              by_contra hge
              have : 0 ≤ (u₂ - tStar) * (xY - xX) :=
                mul_nonneg (by linarith) (le_of_lt hden)
              linarith
            have htStar_lt : tStar < u₁ := by
              by_contra hle
              have : (u₁ - tStar) * (xY - xX) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)
              linarith
            exact ⟨lt_of_le_of_lt hu₂_lo hu₂_lt, lt_of_lt_of_le htStar_lt hu₁_hi⟩
          · have hden : 0 < xX - xY := by dsimp only [xX, xY]; linarith
            have hne : xY - xX ≠ 0 := by linarith
            have hid₁ : (1 - u₁) * xX + u₁ * xY - p.2 = (tStar - u₁) * (xX - xY) := by
              dsimp only [tStar]; field_simp [hne]; ring
            have hid₂ : (1 - u₂) * xX + u₂ * xY - p.2 = (tStar - u₂) * (xX - xY) := by
              dsimp only [tStar]; field_simp [hne]; ring
            have hu₁_lt : u₁ < tStar := by
              by_contra hge
              have : (tStar - u₁) * (xX - xY) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)
              linarith
            have htStar_lt : tStar < u₂ := by
              by_contra hle
              have : 0 ≤ (tStar - u₂) * (xX - xY) :=
                mul_nonneg (by linarith) (le_of_lt hden)
              linarith
            exact ⟨lt_of_le_of_lt hu₁_lo hu₁_lt, lt_of_lt_of_le htStar_lt hu₂_hi⟩
        by_cases hmr : m ≤ r
        · have : t_ext m ≤ t_ext r := ht_ext_mono m r hmr (by omega)
          have : a < t_ext m := by rw [ht_ext_m]; exact hBetween.1
          dsimp only [a] at this
          linarith
        · have : t_ext (r + 1) ≤ t_ext m := ht_ext_mono (r + 1) m (by omega) (by omega)
          have : t_ext m < b := by rw [ht_ext_m]; exact hBetween.2
          dsimp only [b] at this
          linarith
      obtain ⟨A, _, hEqA⟩ := hPlanes C_r hCr_sub hCr_conv hCr_planes
      have hzw_mem : (1 - α) • Z r + α • Z (r + 1) ∈ C_r :=
        ⟨1 - α, α, by linarith, hα0, sub_add_cancel 1 α, rfl⟩
      calc chainEval ((subdivEdge planes X Y).map F) (F Y) w
          = (1 - α) • F (Z r) + α • F (Z (r + 1)) := hEvalMap_Z w hw
        _ = (1 - α) • A (Z r) + α • A (Z (r + 1)) := by
            rw [hEqA (left_mem_segment ℝ _ _), hEqA (right_mem_segment ℝ _ _)]
        _ = A ((1 - α) • Z r + α • Z (r + 1)) :=
            (Convex.combo_affine_apply (sub_add_cancel 1 α)).symm
        _ = F ((1 - α) • Z r + α • Z (r + 1)) := (hEqA hzw_mem).symm
        _ = F (chainEval (subdivEdge planes X Y) Y w) := by rw [hEval_Z w hw]
  have hChainInd : ∀ (L : List R3) (endV : R3),
      L ≠ [] →
      (∀ z ∈ L, z ∈ closedCube3 R) →
      endV ∈ closedCube3 R →
      let C := subdivChain planes endV L
      L.length ≤ C.length ∧
      C.headD 0 = L.headD 0 ∧
      (C.map F).headD 0 = F (L.headD 0) ∧
      (∃ φ : ℝ → ℝ,
        Set.BijOn φ (Set.Ico (0 : ℝ) (C.length : ℝ)) (Set.Ico (0 : ℝ) (L.length : ℝ)) ∧
        ∀ w ∈ Set.Ico (0 : ℝ) (C.length : ℝ),
          chainEval C endV w = chainEval L endV (φ w)) ∧
      (∀ w ∈ Set.Ico (0 : ℝ) (C.length : ℝ),
        chainEval (C.map F) (F endV) w = F (chainEval C endV w)) := by
    intro L
    induction L with
    | nil =>
      intro _ hL_ne
      exact False.elim (hL_ne rfl)
    | cons x tail ih =>
      intro endV _ hL_cube hend_cube
      have hx_cube : x ∈ closedCube3 R := hL_cube x List.mem_cons_self
      cases tail with
      | nil =>
        dsimp only [subdivChain, List.headD_cons, List.length_singleton]
        obtain ⟨⟨hd_ge1, hHeadE, φ, hBij, hEvalE⟩, hMapE⟩ := hEdgeProps x endV
        have hHeadMap : ((subdivEdge planes x endV).map F).headD 0 = F x := by
          have hHead_copy := hHeadE
          cases hE_eq : subdivEdge planes x endV with
          | nil =>
            have : (subdivEdge planes x endV).length = 0 := by simp [hE_eq]
            omega
          | cons e₀ es =>
            have he₀ : e₀ = x := by simpa [hE_eq] using hHead_copy
            simp [he₀]
        refine ⟨hd_ge1, hHeadE, hHeadMap, ⟨φ, ?_, ?_⟩, hMapE hx_cube hend_cube⟩
        · simpa only [Nat.cast_one] using hBij
        · intro w hw
          have hφw : φ w ∈ Set.Ico (0 : ℝ) 1 := hBij.mapsTo hw
          rw [hEvalE w hw, ← hChainSingle x endV (φ w) hφw]
      | cons y rest =>
        dsimp only [subdivChain, List.headD_cons]
        have hL'_ne : (y :: rest) ≠ [] := by simp
        have hL'_cube : ∀ z ∈ y :: rest, z ∈ closedCube3 R :=
          fun z hz => hL_cube z (List.mem_cons_of_mem x hz)
        have hy_cube : y ∈ closedCube3 R := hL'_cube y List.mem_cons_self
        obtain ⟨hLen', hHead', hHeadF', ⟨φ₂, hBij₂, hEval₂⟩, hMap₂⟩ :=
          ih endV hL'_ne hL'_cube hend_cube
        simp only [List.headD_cons] at hHead' hHeadF'
        obtain ⟨⟨hd_ge1, hHeadE, φ₁, hBij₁, hEval₁⟩, hMap₁_raw⟩ := hEdgeProps x y
        have hMap₁ := hMap₁_raw hx_cube hy_cube
        set L' : List R3 := y :: rest
        set E : List R3 := subdivEdge planes x y
        set C' : List R3 := subdivChain planes endV L'
        set d : ℕ := E.length
        set M : ℕ := C'.length
        have hM_ge1 : 1 ≤ M := by
          have : 1 ≤ L'.length := by simp [L']
          omega
        have hC'_ne : C' ≠ [] := by
          intro h; have : M = 0 := by simp [M, h]
          omega
        have hC'F_ne : C'.map F ≠ [] := by
          intro h; exact hC'_ne (List.map_eq_nil_iff.mp h)
        have hHeadApp : (E ++ C').headD 0 = x := by
          have hHead_copy : E.headD 0 = x := hHeadE
          cases hE_eq : E with
          | nil =>
            have : d = 0 := by simp [d, hE_eq]
            omega
          | cons e₀ es =>
            have he₀ : e₀ = x := by simpa [hE_eq] using hHead_copy
            simp [he₀]
        have hHeadMapApp : ((E ++ C').map F).headD 0 = F x := by
          have hHead_copy : E.headD 0 = x := hHeadE
          cases hE_eq : E with
          | nil =>
            have : d = 0 := by simp [d, hE_eq]
            omega
          | cons e₀ es =>
            have he₀ : e₀ = x := by simpa [hE_eq] using hHead_copy
            simp [he₀]
        let φ : ℝ → ℝ := fun w => if w < (d : ℝ) then φ₁ w else 1 + φ₂ (w - (d : ℝ))
        have hLenApp : (x :: L').length ≤ (E ++ C').length := by
          simp only [List.length_append, List.length_cons]
          omega
        have hBijApp : Set.BijOn φ
            (Set.Ico (0 : ℝ) ((E ++ C').length : ℝ))
            (Set.Ico (0 : ℝ) ((x :: L').length : ℝ)) := by
          have hLenC_cast : (((E ++ C').length : ℕ) : ℝ) = (d : ℝ) + (M : ℝ) := by
            simp [List.length_append, d, M]
          have hLenL_cast : (((x :: L').length : ℕ) : ℝ) = 1 + (L'.length : ℝ) := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
            ring
          refine ⟨?_, ?_, ?_⟩
          · intro w ⟨hw0, hwn⟩
            rw [hLenC_cast] at hwn
            rw [hLenL_cast]
            dsimp only [φ]
            split_ifs with hwd
            · obtain ⟨h0, h1⟩ := hBij₁.mapsTo ⟨hw0, hwd⟩
              exact ⟨h0, by linarith [Nat.cast_nonneg (α := ℝ) L'.length]⟩
            · have hw_sub : w - (d : ℝ) ∈ Set.Ico (0 : ℝ) (M : ℝ) := ⟨by linarith, by linarith⟩
              obtain ⟨h0, h1⟩ := hBij₂.mapsTo hw_sub
              exact ⟨by linarith, by linarith⟩
          · intro w₁ ⟨hw₁0, hw₁n⟩ w₂ ⟨hw₂0, hw₂n⟩ hEq
            rw [hLenC_cast] at hw₁n hw₂n
            dsimp only [φ] at hEq
            split_ifs at hEq with h1 h2 h2
            · exact hBij₁.injOn ⟨hw₁0, h1⟩ ⟨hw₂0, h2⟩ hEq
            · have hlt1 : φ₁ w₁ < 1 := (hBij₁.mapsTo ⟨hw₁0, h1⟩).2
              have hw₂_sub : w₂ - (d : ℝ) ∈ Set.Ico (0 : ℝ) (M : ℝ) := ⟨by linarith, by linarith⟩
              have hge0 : 0 ≤ φ₂ (w₂ - (d : ℝ)) := (hBij₂.mapsTo hw₂_sub).1
              linarith
            · have hlt1 : φ₁ w₂ < 1 := (hBij₁.mapsTo ⟨hw₂0, h2⟩).2
              have hw₁_sub : w₁ - (d : ℝ) ∈ Set.Ico (0 : ℝ) (M : ℝ) := ⟨by linarith, by linarith⟩
              have hge0 : 0 ≤ φ₂ (w₁ - (d : ℝ)) := (hBij₂.mapsTo hw₁_sub).1
              linarith
            · have hEq2 : φ₂ (w₁ - (d : ℝ)) = φ₂ (w₂ - (d : ℝ)) := by linarith
              have hw₁_sub : w₁ - (d : ℝ) ∈ Set.Ico (0 : ℝ) (M : ℝ) := ⟨by linarith, by linarith⟩
              have hw₂_sub : w₂ - (d : ℝ) ∈ Set.Ico (0 : ℝ) (M : ℝ) := ⟨by linarith, by linarith⟩
              have hsub := hBij₂.injOn hw₁_sub hw₂_sub hEq2
              linarith
          · intro s ⟨hs0, hsn⟩
            rw [hLenL_cast] at hsn
            by_cases hs1 : s < 1
            · have hs_lo : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs0, hs1⟩
              obtain ⟨w, ⟨hw0, hwd⟩, rfl⟩ := hBij₁.surjOn hs_lo
              refine ⟨w, ?_, ?_⟩
              · rw [hLenC_cast]
                exact ⟨hw0, by linarith [Nat.cast_nonneg (α := ℝ) M]⟩
              · dsimp only [φ]
                simp only [hwd, ↓reduceIte]
            · have hs_sub : s - 1 ∈ Set.Ico (0 : ℝ) (L'.length : ℝ) := ⟨by linarith, by linarith⟩
              obtain ⟨u, ⟨hu0, huM⟩, hu_eq⟩ := hBij₂.surjOn hs_sub
              refine ⟨(d : ℝ) + u, ?_, ?_⟩
              · rw [hLenC_cast]
                exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) d], by linarith⟩
              · have hnot : ¬ ((d : ℝ) + u < (d : ℝ)) := by linarith
                dsimp only [φ]
                simp only [hnot, ↓reduceIte]
                rw [add_sub_cancel_left, hu_eq]
                ring
        refine ⟨hLenApp, hHeadApp, hHeadMapApp, ⟨φ, hBijApp, ?_⟩, ?_⟩
        · intro w hw
          have hLenC_cast : (((E ++ C').length : ℕ) : ℝ) = (d : ℝ) + (M : ℝ) := by
            simp [List.length_append, d, M]
          by_cases hwd : w < (d : ℝ)
          · have hw_d : w ∈ Set.Ico (0 : ℝ) (d : ℝ) := ⟨hw.1, hwd⟩
            have hφ₁_mem : φ₁ w ∈ Set.Ico (0 : ℝ) 1 := hBij₁.mapsTo hw_d
            have hφ_eq : φ w = φ₁ w := by simp [φ, hwd]
            have hL_split : (x :: L') = [x] ++ L' := rfl
            have hHeadL' : L'.headD 0 = y := rfl
            calc chainEval (E ++ C') endV w
                = chainEval E (C'.headD 0) w := hChainAppendLeft E C' endV hC'_ne w hw_d
              _ = chainEval E y w := by rw [hHead']
              _ = (1 - φ₁ w) • x + φ₁ w • y := hEval₁ w hw_d
              _ = chainEval [x] y (φ₁ w) := (hChainSingle x y (φ₁ w) hφ₁_mem).symm
              _ = chainEval [x] (L'.headD 0) (φ₁ w) := by rw [hHeadL']
              _ = chainEval ([x] ++ L') endV (φ₁ w) :=
                  (hChainAppendLeft [x] L' endV hL'_ne (φ₁ w) (by simpa using hφ₁_mem)).symm
              _ = chainEval (x :: L') endV (φ w) := by rw [← hL_split, hφ_eq]
          · have hw_hi : w ∈ Set.Ico (d : ℝ) (((E ++ C').length : ℕ) : ℝ) :=
              ⟨le_of_not_gt hwd, hw.2⟩
            have hu_mem : w - (d : ℝ) ∈ Set.Ico (0 : ℝ) (M : ℝ) := by
              have hwn := hw.2
              rw [hLenC_cast] at hwn
              exact ⟨by linarith, by linarith⟩
            have hφ₂_mem : φ₂ (w - (d : ℝ)) ∈ Set.Ico (0 : ℝ) (L'.length : ℝ) :=
              hBij₂.mapsTo hu_mem
            have hφ_eq : φ w = 1 + φ₂ (w - (d : ℝ)) := by simp [φ, hwd]
            have hφ_hi : φ w ∈ Set.Ico (([x] : List R3).length : ℝ)
                ((([x] ++ L').length : ℕ) : ℝ) := by
              rw [hφ_eq]
              simp only [List.length_singleton, Nat.cast_one, List.length_append, Nat.cast_add]
              exact ⟨by linarith [hφ₂_mem.1], by linarith [hφ₂_mem.2]⟩
            have hφ_sub : φ w - (([x] : List R3).length : ℝ) = φ₂ (w - (d : ℝ)) := by
              rw [hφ_eq]
              simp
            calc chainEval (E ++ C') endV w
                = chainEval C' endV (w - (d : ℝ)) := hChainAppendRight E C' endV w hw_hi
              _ = chainEval L' endV (φ₂ (w - (d : ℝ))) := hEval₂ (w - (d : ℝ)) hu_mem
              _ = chainEval L' endV (φ w - (([x] : List R3).length : ℝ)) := by rw [hφ_sub]
              _ = chainEval ([x] ++ L') endV (φ w) :=
                  (hChainAppendRight [x] L' endV (φ w) hφ_hi).symm
        · intro w hw
          have hLenC_cast : (((E ++ C').length : ℕ) : ℝ) = (d : ℝ) + (M : ℝ) := by
            simp [List.length_append, d, M]
          rw [List.map_append]
          by_cases hwd : w < (d : ℝ)
          · have hw_d : w ∈ Set.Ico (0 : ℝ) (d : ℝ) := ⟨hw.1, hwd⟩
            have hw_dF : w ∈ Set.Ico (0 : ℝ) ((E.map F).length : ℝ) := by
              simpa [List.length_map, d] using hw_d
            calc chainEval (E.map F ++ C'.map F) (F endV) w
                = chainEval (E.map F) ((C'.map F).headD 0) w :=
                  hChainAppendLeft (E.map F) (C'.map F) (F endV) hC'F_ne w hw_dF
              _ = chainEval (E.map F) (F y) w := by rw [hHeadF']
              _ = F (chainEval E y w) := hMap₁ w hw_d
              _ = F (chainEval E (C'.headD 0) w) := by rw [hHead']
              _ = F (chainEval (E ++ C') endV w) := by
                  rw [hChainAppendLeft E C' endV hC'_ne w hw_d]
          · have hw_hi : w ∈ Set.Ico (d : ℝ) (((E ++ C').length : ℕ) : ℝ) :=
              ⟨le_of_not_gt hwd, hw.2⟩
            have hw_hiF : w ∈ Set.Ico ((E.map F).length : ℝ)
                ((((E.map F) ++ (C'.map F)).length : ℕ) : ℝ) := by
              simpa [List.length_append, List.length_map, d] using hw_hi
            have hu_mem : w - (d : ℝ) ∈ Set.Ico (0 : ℝ) (M : ℝ) := by
              have hwn := hw.2
              rw [hLenC_cast] at hwn
              exact ⟨by linarith, by linarith⟩
            have hdF_eq : ((E.map F).length : ℝ) = (d : ℝ) := by simp [d]
            calc chainEval (E.map F ++ C'.map F) (F endV) w
                = chainEval (C'.map F) (F endV) (w - ((E.map F).length : ℝ)) :=
                  hChainAppendRight (E.map F) (C'.map F) (F endV) w hw_hiF
              _ = chainEval (C'.map F) (F endV) (w - (d : ℝ)) := by rw [hdF_eq]
              _ = F (chainEval C' endV (w - (d : ℝ))) := hMap₂ (w - (d : ℝ)) hu_mem
              _ = F (chainEval (E ++ C') endV w) := by
                  rw [hChainAppendRight E C' endV w hw_hi]
  have hV_len3 : 3 ≤ V.length := hSimple.1
  have hV_ne : V ≠ [] := by
    intro h; simp [h] at hV_len3
  have hV_cube : ∀ z ∈ V, z ∈ closedCube3 R :=
    fun z hz => hInCube (hVertMem V z hz)
  have hv₀_mem : V.headD 0 ∈ V := by
    cases hV_eq : V with
    | nil => exact False.elim (hV_ne hV_eq)
    | cons v₀ vs => simp
  have hv₀_cube : V.headD 0 ∈ closedCube3 R := hV_cube (V.headD 0) hv₀_mem
  unfold subdivPoly
  obtain ⟨hLenW, hHeadW, hHeadWF, ⟨φ, hBij, hEvalW⟩, hMapW⟩ :=
    hChainInd V (V.headD 0) hV_ne hV_cube hv₀_cube
  set W : List R3 := subdivChain planes (V.headD 0) V
  have hW_len3 : 3 ≤ W.length := le_trans hV_len3 hLenW
  have hW_ne : W ≠ [] := by
    intro h; have : W.length = 0 := by simp [h]
    omega
  have hWF_ne : W.map F ≠ [] := by
    intro h; exact hW_ne (List.map_eq_nil_iff.mp h)
  have hCurveEq : ∀ u ∈ Set.Ico (0 : ℝ) (W.length : ℝ),
      plCurve (W.map F) u = F (plCurve V (φ u)) := by
    intro u hu
    have huF : u ∈ Set.Ico (0 : ℝ) ((W.map F).length : ℝ) := by
      simpa [List.length_map] using hu
    have hφu : φ u ∈ Set.Ico (0 : ℝ) (V.length : ℝ) := hBij.mapsTo hu
    calc plCurve (W.map F) u
        = chainEval (W.map F) ((W.map F).headD 0) u := hPlCurveEq (W.map F) hWF_ne u huF
      _ = chainEval (W.map F) (F (V.headD 0)) u := by rw [hHeadWF]
      _ = F (chainEval W (V.headD 0) u) := hMapW u hu
      _ = F (chainEval V (V.headD 0) (φ u)) := by rw [hEvalW u hu]
      _ = F (plCurve V (φ u)) := by rw [hPlCurveEq V hV_ne (φ u) hφu]
  refine ⟨?_, ?_⟩
  · refine ⟨by simp only [List.length_map]; exact hW_len3, ?_⟩
    intro s hs t ht hEq
    simp only [List.length_map] at hs ht
    rw [hCurveEq s hs, hCurveEq t ht] at hEq
    have hφs : φ s ∈ Set.Ico (0 : ℝ) (V.length : ℝ) := hBij.mapsTo hs
    have hφt : φ t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) := hBij.mapsTo ht
    have hxs_cube : plCurve V (φ s) ∈ closedCube3 R := hInCube ⟨φ s, hφs, rfl⟩
    have hxt_cube : plCurve V (φ t) ∈ closedCube3 R := hInCube ⟨φ t, hφt, rfl⟩
    have hEqV : plCurve V (φ s) = plCurve V (φ t) := hInj hxs_cube hxt_cube hEq
    have hEqφ : φ s = φ t := hSimple.2 (φ s) hφs (φ t) hφt hEqV
    exact hBij.injOn hs ht hEqφ
  · unfold plPolyImage
    simp only [List.length_map]
    calc plCurve (W.map F) '' Set.Ico (0 : ℝ) (W.length : ℝ)
        = (fun u => F (plCurve V (φ u))) '' Set.Ico (0 : ℝ) (W.length : ℝ) :=
          Set.image_congr hCurveEq
      _ = F '' ((plCurve V ∘ φ) '' Set.Ico (0 : ℝ) (W.length : ℝ)) := by
          rw [← Set.image_image]
          rfl
      _ = F '' (plCurve V '' (φ '' Set.Ico (0 : ℝ) (W.length : ℝ))) := by
          rw [Set.image_comp]
      _ = F '' (plCurve V '' Set.Ico (0 : ℝ) (V.length : ℝ)) := by
          rw [hBij.image_eq]


theorem subdivPoly_pushforward_triangle_expand (R : ℝ) (F : R3 → R3)
    (hInj : Set.InjOn F (closedCube3 R))
    (planes : List (R3 × ℝ))
    (hPlanes : ∀ C : Set R3, C ⊆ closedCube3 R → Convex ℝ C →
      (∀ p ∈ planes, (∀ x ∈ C, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ C, p.2 ≤ inner ℝ p.1 x)) →
      ∃ A : R3 →ᵃ[ℝ] R3, 0 < LinearMap.det A.linear ∧ Set.EqOn F A C)
    (hSubImg : ∀ V : List R3, IsSimplePoly V → plPolyImage V ⊆ closedCube3 R →
      IsSimplePoly ((subdivPoly planes V).map F) ∧
      plPolyImage ((subdivPoly planes V).map F) = F '' plPolyImage V)
    (V₁ V₂ : List R3)
    (hSimple₁ : IsSimplePoly V₁)
    (hSimple₂ : IsSimplePoly V₂)
    (hIn₁ : plPolyImage V₁ ⊆ closedCube3 R)
    (hIn₂ : plPolyImage V₂ ⊆ closedCube3 R)
    (hExp : ElementaryTriangleExpand V₁ V₂) :
    Relation.EqvGen PLDeltaStep ((subdivPoly planes V₁).map F) ((subdivPoly planes V₂).map F) :=
by
  have hNonColIff : ∀ (X₀ X₁ X₂ : R3),
      ¬ Collinear ℝ ({X₀, X₁, X₂} : Set R3) ↔
        ∀ c₁ c₂ : ℝ, c₁ • (X₁ - X₀) + c₂ • (X₂ - X₀) = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro X₀ X₁ X₂
    rw [← affineIndependent_iff_not_collinear_set,
        affineIndependent_iff_linearIndependent_vsub ℝ ![X₀, X₁, X₂] 0,
        Fintype.linearIndependent_iff]
    let i₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let i₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have hi_ne : i₁ ≠ i₂ := by decide
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i₁, i₂} := by
      ext ⟨k, hk⟩
      fin_cases k <;> simp [i₁, i₂] at hk ⊢
    have hsum_eval : ∀ g : {x : Fin 3 // x ≠ 0} → ℝ,
        (∑ i : {x : Fin 3 // x ≠ 0}, g i • (![X₀, X₁, X₂] i.1 -ᵥ ![X₀, X₁, X₂] 0)) =
          g i₁ • (X₁ - X₀) + g i₂ • (X₂ - X₀) := by
      intro g
      rw [huniv, Finset.sum_pair hi_ne]
      rfl
    constructor
    · intro h c₁ c₂ hc
      let g : {x : Fin 3 // x ≠ 0} → ℝ := fun i => if i = i₁ then c₁ else c₂
      have hg1 : g i₁ = c₁ := by simp [g]
      have hg2 : g i₂ = c₂ := by simp [g, hi_ne.symm]
      have hg_zero : ∀ i, g i = 0 := h g (by rw [hsum_eval, hg1, hg2]; exact hc)
      exact ⟨hg1 ▸ hg_zero i₁, hg2 ▸ hg_zero i₂⟩
    · intro h g hg i
      rw [hsum_eval] at hg
      obtain ⟨h1, h2⟩ := h (g i₁) (g i₂) hg
      have hi_mem : i ∈ ({i₁, i₂} : Finset {x : Fin 3 // x ≠ 0}) := huniv ▸ Finset.mem_univ i
      rcases Finset.mem_insert.mp hi_mem with rfl | hi2
      · exact h1
      · rw [Finset.mem_singleton.mp hi2]
        exact h2
  have hs1 :
      (∀ (p₀ : R3 × ℝ), p₀ ∈ planes → ∀ (X Y : R3), strictSplitsSeg p₀ X Y →
        let t₀ : ℝ := (p₀.2 - inner ℝ p₀.1 X) / (inner ℝ p₀.1 Y - inner ℝ p₀.1 X)
        let W : R3 := (1 - t₀) • X + t₀ • Y
        W ∈ openSegment ℝ X Y ∧
        inner ℝ p₀.1 W = p₀.2 ∧
        ∀ (L₁ L₂ : List R3),
          subdivPoly planes (L₁ ++ [X, Y] ++ L₂) = subdivPoly planes (L₁ ++ [X, W, Y] ++ L₂)) ∧
      (∀ (L₁ : List R3) (A B C : R3) (L₂ : List R3),
        (∀ p ∈ planes, ¬ strictSplitsSeg p A C) →
        (∀ p ∈ planes, ¬ strictSplitsSeg p A B) →
        (∀ p ∈ planes, ¬ strictSplitsSeg p B C) →
        ∃ (pref suf : List R3),
          subdivPoly planes (L₁ ++ [A, C] ++ L₂) = pref ++ [A, C] ++ suf ∧
          subdivPoly planes (L₁ ++ [A, B, C] ++ L₂) = pref ++ [A, B, C] ++ suf) := by
    have hPairLT : ∀ (l : List ℝ), List.Pairwise (· ≤ ·) l → l.Nodup → List.Pairwise (· < ·) l := by
      intro l hle hnd
      induction l with
      | nil => exact List.Pairwise.nil
      | cons a rest ih =>
        rw [List.pairwise_cons] at hle ⊢
        rw [List.nodup_cons] at hnd
        refine ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) ?_, ih hle.2 hnd.2⟩
        intro hab
        exact hnd.1 (hab ▸ hb)
    have hSplitsMul : ∀ (q : R3 × ℝ) (U Z : R3),
        strictSplitsSeg q U Z ↔ (inner ℝ q.1 U - q.2) * (inner ℝ q.1 Z - q.2) < 0 := by
      intro q U Z
      rw [mul_neg_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
    have hRootProps : ∀ (q : R3 × ℝ) (U Z : R3), strictSplitsSeg q U Z →
        let t := (q.2 - inner ℝ q.1 U) / (inner ℝ q.1 Z - inner ℝ q.1 U)
        0 < t ∧ t < 1 ∧ inner ℝ q.1 ((1 - t) • U + t • Z) = q.2 := by
      intro q U Z hsp
      dsimp only
      have hne : inner ℝ q.1 Z - inner ℝ q.1 U ≠ 0 := by
        rcases hsp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have hbounds : 0 < (q.2 - inner ℝ q.1 U) / (inner ℝ q.1 Z - inner ℝ q.1 U) ∧
          (q.2 - inner ℝ q.1 U) / (inner ℝ q.1 Z - inner ℝ q.1 U) < 1 := by
        rcases hsp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
        · have hrew : (q.2 - inner ℝ q.1 U) / (inner ℝ q.1 Z - inner ℝ q.1 U) =
              (inner ℝ q.1 U - q.2) / (inner ℝ q.1 U - inner ℝ q.1 Z) := by
            have hne' : inner ℝ q.1 U - inner ℝ q.1 Z ≠ 0 := by linarith
            field_simp [hne, hne']
            ring
          rw [hrew]
          exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      refine ⟨hbounds.1, hbounds.2, ?_⟩
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      field_simp [hne]
      ring
    have hMemCut : ∀ (U Z : R3) (t : ℝ),
        t ∈ cutParamFinset planes U Z ↔
          t = 0 ∨ ∃ q ∈ planes, strictSplitsSeg q U Z ∧
            (q.2 - inner ℝ q.1 U) / (inner ℝ q.1 Z - inner ℝ q.1 U) = t := by
      intro U Z t
      unfold cutParamFinset
      simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro (rfl | ⟨q, ⟨hq1, hq2⟩, hq3⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨q, hq1, hq2, hq3⟩
      · rintro (rfl | ⟨q, hq1, hq2, hq3⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨q, ⟨hq1, hq2⟩, hq3⟩
    have hCutBounds : ∀ (U Z : R3) (t : ℝ),
        t ∈ cutParamFinset planes U Z → 0 ≤ t ∧ t < 1 := by
      intro U Z t ht
      rcases (hMemCut U Z t).mp ht with rfl | ⟨q, _, hsp, rfl⟩
      · exact ⟨le_refl 0, zero_lt_one⟩
      · obtain ⟨h0, h1, _⟩ := hRootProps q U Z hsp
        exact ⟨le_of_lt h0, h1⟩
    have hEdgeHead : ∀ (U Z : R3), ∃ tl : List R3, subdivEdge planes U Z = U :: tl := by
      intro U Z
      let ts := (cutParamFinset planes U Z).sort (· ≤ ·)
      have hlt : List.Pairwise (· < ·) ts :=
        hPairLT ts (Finset.pairwise_sort _ (· ≤ ·)) (Finset.sort_nodup _ (· ≤ ·))
      have h0 : (0 : ℝ) ∈ ts := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self 0 _)
      cases hts : ts with
      | nil =>
        rw [hts] at h0
        cases h0
      | cons a rest =>
        rw [hts] at h0 hlt
        have ha_nonneg : 0 ≤ a := by
          have ha_mem : a ∈ cutParamFinset planes U Z := by
            rw [← Finset.mem_sort (· ≤ ·)]
            change a ∈ ts
            rw [hts]
            exact List.mem_cons_self
          exact (hCutBounds U Z a ha_mem).1
        have ha0 : a = 0 := by
          rcases List.mem_cons.mp h0 with rfl | h0_rest
          · rfl
          · have halt : a < 0 := (List.pairwise_cons.mp hlt).1 0 h0_rest
            linarith
        refine ⟨rest.map (fun t => (1 - t) • U + t • Z), ?_⟩
        unfold subdivEdge
        change ts.map (fun t => (1 - t) • U + t • Z) = _
        rw [hts, ha0]
        simp
    have hEdgeUnsplit : ∀ (U Z : R3),
        (∀ p ∈ planes, ¬ strictSplitsSeg p U Z) → subdivEdge planes U Z = [U] := by
      intro U Z hNo
      have hEqSingleton : cutParamFinset planes U Z = {(0 : ℝ)} := by
        ext t
        rw [hMemCut U Z t, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨q, hq, hsp, _⟩)
          · rfl
          · exact False.elim (hNo q hq hsp)
        · intro ht
          exact Or.inl ht
      unfold subdivEdge
      rw [hEqSingleton, Finset.sort_singleton]
      simp
    have hHeadD : ∀ (L₁ : List R3) (X : R3) (tl₁ tl₂ : List R3),
        (L₁ ++ X :: tl₁).headD 0 = (L₁ ++ X :: tl₂).headD 0 := by
      intro L₁ X tl₁ tl₂
      cases L₁ <;> rfl
    constructor
    · intro p₀ hp₀ X Y hsp₀
      dsimp only
      let t₀ : ℝ := (p₀.2 - inner ℝ p₀.1 X) / (inner ℝ p₀.1 Y - inner ℝ p₀.1 X)
      let W : R3 := (1 - t₀) • X + t₀ • Y
      obtain ⟨ht₀_pos, ht₀_lt1, hW_inner⟩ := hRootProps p₀ X Y hsp₀
      have h1t₀_pos : 0 < 1 - t₀ := by linarith
      have hW_mem : W ∈ openSegment ℝ X Y :=
        ⟨1 - t₀, t₀, h1t₀_pos, ht₀_pos, sub_add_cancel 1 t₀, rfl⟩
      refine ⟨hW_mem, hW_inner, ?_⟩
      have hEdgeSplit : subdivEdge planes X Y = subdivEdge planes X W ++ subdivEdge planes W Y := by
        let φL : ℝ → ℝ := fun u => t₀ * u
        let φR : ℝ → ℝ := fun v => t₀ + (1 - t₀) * v
        let tsXY := (cutParamFinset planes X Y).sort (· ≤ ·)
        let tsXW := (cutParamFinset planes X W).sort (· ≤ ·)
        let tsWY := (cutParamFinset planes W Y).sort (· ≤ ·)
        have hltXY : List.Pairwise (· < ·) tsXY :=
          hPairLT tsXY (Finset.pairwise_sort _ (· ≤ ·)) (Finset.sort_nodup _ (· ≤ ·))
        have hltXW : List.Pairwise (· < ·) tsXW :=
          hPairLT tsXW (Finset.pairwise_sort _ (· ≤ ·)) (Finset.sort_nodup _ (· ≤ ·))
        have hltWY : List.Pairwise (· < ·) tsWY :=
          hPairLT tsWY (Finset.pairwise_sort _ (· ≤ ·)) (Finset.sort_nodup _ (· ≤ ·))
        have hltL : List.Pairwise (· < ·) (tsXW.map φL) := by
          rw [List.pairwise_map]
          exact hltXW.imp (fun h => mul_lt_mul_of_pos_left h ht₀_pos)
        have hltR : List.Pairwise (· < ·) (tsWY.map φR) := by
          rw [List.pairwise_map]
          exact hltWY.imp (fun h => by dsimp only [φR]; linarith [mul_lt_mul_of_pos_left h h1t₀_pos])
        have hltLR : List.Pairwise (· < ·) (tsXW.map φL ++ tsWY.map φR) := by
          rw [List.pairwise_append]
          refine ⟨hltL, hltR, ?_⟩
          intro a ha b hb
          rcases List.mem_map.mp ha with ⟨u, hu, rfl⟩
          rcases List.mem_map.mp hb with ⟨v, hv, rfl⟩
          have hu_mem : u ∈ cutParamFinset planes X W := (Finset.mem_sort (· ≤ ·)).mp hu
          have hv_mem : v ∈ cutParamFinset planes W Y := (Finset.mem_sort (· ≤ ·)).mp hv
          have hu1 : u < 1 := (hCutBounds X W u hu_mem).2
          have hv0 : 0 ≤ v := (hCutBounds W Y v hv_mem).1
          dsimp only [φL, φR]
          have h1 : t₀ * u < t₀ * 1 := mul_lt_mul_of_pos_left hu1 ht₀_pos
          have h2 : 0 ≤ (1 - t₀) * v := mul_nonneg (le_of_lt h1t₀_pos) hv0
          linarith
        have hMemIff : ∀ a : ℝ, a ∈ tsXY ↔ a ∈ tsXW.map φL ++ tsWY.map φR := by
          intro a
          rw [List.mem_append, List.mem_map, List.mem_map]
          simp only [tsXY, tsXW, tsWY, Finset.mem_sort]
          constructor
          · intro ha
            rcases (hMemCut X Y a).mp ha with rfl | ⟨q, hq, hsp, rfl⟩
            · exact Or.inl ⟨0, Finset.mem_insert_self 0 _, mul_zero t₀⟩
            · obtain ⟨ha_pos, ha_lt1, _⟩ := hRootProps q X Y hsp
              let xq : ℝ := inner ℝ q.1 X - q.2
              let yq : ℝ := inner ℝ q.1 Y - q.2
              let wq : ℝ := inner ℝ q.1 W - q.2
              let dq : ℝ := inner ℝ q.1 Y - inner ℝ q.1 X
              let a_q : ℝ := (q.2 - inner ℝ q.1 X) / (inner ℝ q.1 Y - inner ℝ q.1 X)
              have hdq_ne : dq ≠ 0 := by
                dsimp only [dq]
                rcases hsp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
              have hwq_comb : wq = (1 - t₀) * xq + t₀ * yq := by
                dsimp only [xq, yq, wq, W]
                rw [inner_add_right, inner_smul_right, inner_smul_right]
                ring
              have hxq_eq : xq = -dq * a_q := by
                change inner ℝ q.1 X - q.2 = -dq * ((q.2 - inner ℝ q.1 X) / dq)
                rw [neg_mul, mul_div_cancel₀ _ hdq_ne]
                ring
              have hyq_eq : yq = dq * (1 - a_q) := by
                change inner ℝ q.1 Y - q.2 = dq * (1 - (q.2 - inner ℝ q.1 X) / dq)
                rw [mul_sub, mul_one, mul_div_cancel₀ _ hdq_ne]
                dsimp only [dq]
                ring
              have hwq_eq : wq = dq * (t₀ - a_q) := by
                rw [hwq_comb, hxq_eq, hyq_eq]
                ring
              have hsq_pos : 0 < dq ^ 2 := sq_pos_of_ne_zero hdq_ne
              rcases lt_trichotomy a_q t₀ with hlt_at | heq_at | hgt_at
              · left
                refine ⟨a_q / t₀, ?_, ?_⟩
                · rw [hMemCut X W]
                  right
                  refine ⟨q, hq, ?_, ?_⟩
                  · rw [hSplitsMul]
                    change xq * wq < 0
                    have hprod : xq * wq = -(dq ^ 2 * (a_q * (t₀ - a_q))) := by
                      rw [hxq_eq, hwq_eq]
                      ring
                    rw [hprod]
                    have hpos : 0 < dq ^ 2 * (a_q * (t₀ - a_q)) :=
                      mul_pos hsq_pos (mul_pos ha_pos (by linarith))
                    linarith
                  · have hnum1 : q.2 - inner ℝ q.1 X = -xq := by dsimp only [xq]; ring
                    have hden1 : inner ℝ q.1 W - inner ℝ q.1 X = wq - xq := by dsimp only [wq, xq]; ring
                    rw [hnum1, hden1, hxq_eq, hwq_eq]
                    have ht₀_ne : t₀ ≠ 0 := ne_of_gt ht₀_pos
                    field_simp [hdq_ne, ht₀_ne]
                    ring
                · dsimp only [φL]
                  exact mul_div_cancel₀ a_q (ne_of_gt ht₀_pos)
              · right
                refine ⟨0, Finset.mem_insert_self 0 _, ?_⟩
                dsimp only [φR, a_q] at heq_at ⊢
                linarith
              · right
                refine ⟨(a_q - t₀) / (1 - t₀), ?_, ?_⟩
                · rw [hMemCut W Y]
                  right
                  refine ⟨q, hq, ?_, ?_⟩
                  · rw [hSplitsMul]
                    change wq * yq < 0
                    have hprod : wq * yq = -(dq ^ 2 * ((a_q - t₀) * (1 - a_q))) := by
                      rw [hwq_eq, hyq_eq]
                      ring
                    rw [hprod]
                    have hpos : 0 < dq ^ 2 * ((a_q - t₀) * (1 - a_q)) :=
                      mul_pos hsq_pos (mul_pos (by linarith) (by linarith))
                    linarith
                  · have hnum2 : q.2 - inner ℝ q.1 W = -wq := by dsimp only [wq]; ring
                    have hden2 : inner ℝ q.1 Y - inner ℝ q.1 W = yq - wq := by dsimp only [yq, wq]; ring
                    rw [hnum2, hden2, hwq_eq, hyq_eq]
                    have h1t₀_ne : 1 - t₀ ≠ 0 := ne_of_gt h1t₀_pos
                    field_simp [hdq_ne, h1t₀_ne]
                    ring
                · dsimp only [φR]
                  have h1t₀_ne : 1 - t₀ ≠ 0 := ne_of_gt h1t₀_pos
                  field_simp [h1t₀_ne]
                  ring
          · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
            · rcases (hMemCut X W u).mp hu with rfl | ⟨q, hq, hsp, rfl⟩
              · dsimp only [φL]
                rw [mul_zero]
                exact Finset.mem_insert_self 0 _
              · obtain ⟨hu_pos, hu_lt1, hRootU⟩ := hRootProps q X W hsp
                let xq : ℝ := inner ℝ q.1 X - q.2
                let yq : ℝ := inner ℝ q.1 Y - q.2
                let wq : ℝ := inner ℝ q.1 W - q.2
                let u_q : ℝ := (q.2 - inner ℝ q.1 X) / (inner ℝ q.1 W - inner ℝ q.1 X)
                let a_L : ℝ := t₀ * u_q
                have ha_pos : 0 < a_L := mul_pos ht₀_pos hu_pos
                have ha_lt1 : a_L < 1 := by
                  have : t₀ * u_q < t₀ * 1 := mul_lt_mul_of_pos_left hu_lt1 ht₀_pos
                  linarith
                have h1a_pos : 0 < 1 - a_L := by linarith
                have hwq_comb : wq = (1 - t₀) * xq + t₀ * yq := by
                  dsimp only [xq, yq, wq, W]
                  rw [inner_add_right, inner_smul_right, inner_smul_right]
                  ring
                have hu_eq0 : (1 - u_q) * xq + u_q * wq = 0 := by
                  have hR : inner ℝ q.1 ((1 - u_q) • X + u_q • W) = q.2 := hRootU
                  rw [inner_add_right, inner_smul_right, inner_smul_right] at hR
                  dsimp only [xq, wq]
                  linarith
                have ha_eq0 : (1 - a_L) * xq + a_L * yq = 0 := by
                  rw [hwq_comb] at hu_eq0
                  dsimp only [a_L]
                  linear_combination hu_eq0
                have hxq_ne : xq ≠ 0 := by
                  have hm := (hSplitsMul q X W).mp hsp
                  intro h0
                  change xq * wq < 0 at hm
                  rw [h0, zero_mul] at hm
                  exact lt_irrefl 0 hm
                rw [hMemCut X Y]
                right
                refine ⟨q, hq, ?_, ?_⟩
                · rw [hSplitsMul]
                  change xq * yq < 0
                  have hyq_expr : a_L * yq = -(1 - a_L) * xq := by linarith
                  have hprod : a_L * (xq * yq) = -(1 - a_L) * xq ^ 2 := by
                    linear_combination xq * hyq_expr
                  have hrhs_neg : -(1 - a_L) * xq ^ 2 < 0 := by
                    have hsq : 0 < xq ^ 2 := sq_pos_of_ne_zero hxq_ne
                    nlinarith
                  nlinarith
                · have hneXY : inner ℝ q.1 Y - inner ℝ q.1 X ≠ 0 := by
                    intro h0
                    have hxy : yq = xq := by dsimp only [xq, yq]; linarith
                    rw [hxy] at ha_eq0
                    have : xq = 0 := by linarith
                    exact hxq_ne this
                  have hnum : q.2 - inner ℝ q.1 X = a_L * (inner ℝ q.1 Y - inner ℝ q.1 X) := by
                    dsimp only [xq, yq] at ha_eq0
                    linarith
                  calc (q.2 - inner ℝ q.1 X) / (inner ℝ q.1 Y - inner ℝ q.1 X)
                      = a_L * (inner ℝ q.1 Y - inner ℝ q.1 X) / (inner ℝ q.1 Y - inner ℝ q.1 X) := by
                          rw [hnum]
                    _ = a_L := mul_div_cancel_right₀ a_L hneXY
            · rcases (hMemCut W Y v).mp hv with rfl | ⟨q, hq, hsp, rfl⟩
              · dsimp only [φR]
                rw [mul_zero, add_zero, hMemCut X Y]
                exact Or.inr ⟨p₀, hp₀, hsp₀, rfl⟩
              · obtain ⟨hv_pos, hv_lt1, hRootV⟩ := hRootProps q W Y hsp
                let xq : ℝ := inner ℝ q.1 X - q.2
                let yq : ℝ := inner ℝ q.1 Y - q.2
                let wq : ℝ := inner ℝ q.1 W - q.2
                let v_q : ℝ := (q.2 - inner ℝ q.1 W) / (inner ℝ q.1 Y - inner ℝ q.1 W)
                let a_R : ℝ := t₀ + (1 - t₀) * v_q
                have ha_pos : 0 < a_R := by
                  have : 0 < (1 - t₀) * v_q := mul_pos h1t₀_pos hv_pos
                  linarith
                have ha_lt1 : a_R < 1 := by
                  have : (1 - t₀) * v_q < (1 - t₀) * 1 := mul_lt_mul_of_pos_left hv_lt1 h1t₀_pos
                  linarith
                have h1a_pos : 0 < 1 - a_R := by linarith
                have hwq_comb : wq = (1 - t₀) * xq + t₀ * yq := by
                  dsimp only [xq, yq, wq, W]
                  rw [inner_add_right, inner_smul_right, inner_smul_right]
                  ring
                have hv_eq0 : (1 - v_q) * wq + v_q * yq = 0 := by
                  have hR : inner ℝ q.1 ((1 - v_q) • W + v_q • Y) = q.2 := hRootV
                  rw [inner_add_right, inner_smul_right, inner_smul_right] at hR
                  dsimp only [wq, yq]
                  linarith
                have ha_eq0 : (1 - a_R) * xq + a_R * yq = 0 := by
                  rw [hwq_comb] at hv_eq0
                  dsimp only [a_R]
                  linear_combination hv_eq0
                have hyq_ne : yq ≠ 0 := by
                  have hm := (hSplitsMul q W Y).mp hsp
                  intro h0
                  change wq * yq < 0 at hm
                  rw [h0, mul_zero] at hm
                  exact lt_irrefl 0 hm
                rw [hMemCut X Y]
                right
                refine ⟨q, hq, ?_, ?_⟩
                · rw [hSplitsMul]
                  change xq * yq < 0
                  have hxq_expr : (1 - a_R) * xq = -a_R * yq := by linarith
                  have hprod : (1 - a_R) * (xq * yq) = -a_R * yq ^ 2 := by
                    linear_combination yq * hxq_expr
                  have hrhs_neg : -a_R * yq ^ 2 < 0 := by
                    have hsq : 0 < yq ^ 2 := sq_pos_of_ne_zero hyq_ne
                    nlinarith
                  nlinarith
                · have hneXY : inner ℝ q.1 Y - inner ℝ q.1 X ≠ 0 := by
                    intro h0
                    have hxy : xq = yq := by dsimp only [xq, yq]; linarith
                    rw [hxy] at ha_eq0
                    have : yq = 0 := by linarith
                    exact hyq_ne this
                  have hnum : q.2 - inner ℝ q.1 X = a_R * (inner ℝ q.1 Y - inner ℝ q.1 X) := by
                    dsimp only [xq, yq] at ha_eq0
                    linarith
                  calc (q.2 - inner ℝ q.1 X) / (inner ℝ q.1 Y - inner ℝ q.1 X)
                      = a_R * (inner ℝ q.1 Y - inner ℝ q.1 X) / (inner ℝ q.1 Y - inner ℝ q.1 X) := by
                          rw [hnum]
                    _ = a_R := mul_div_cancel_right₀ a_R hneXY
        have hSortEq : tsXY = tsXW.map φL ++ tsWY.map φR :=
          List.Pairwise.eq_of_mem_iff hltXY hltLR hMemIff
        unfold subdivEdge
        change tsXY.map _ = tsXW.map _ ++ tsWY.map _
        rw [hSortEq, List.map_append, List.map_map, List.map_map]
        congr 1
        · apply List.map_congr_left
          intro u _
          dsimp only [Function.comp, φL, W]
          module
        · apply List.map_congr_left
          intro v _
          dsimp only [Function.comp, φR, W]
          module
      intro L₁ L₂
      have hChainEq : ∀ (P : List R3) (endV : R3),
          subdivChain planes endV (P ++ X :: Y :: L₂) =
            subdivChain planes endV (P ++ X :: W :: Y :: L₂) := by
        intro P
        induction P with
        | nil =>
          intro endV
          simp only [List.nil_append, subdivChain, hEdgeSplit, List.append_assoc]
        | cons u rest ih =>
          intro endV
          cases rest with
          | nil =>
            change subdivEdge planes u X ++ subdivChain planes endV ([] ++ X :: Y :: L₂) =
              subdivEdge planes u X ++ subdivChain planes endV ([] ++ X :: W :: Y :: L₂)
            rw [ih endV]
          | cons v rest' =>
            change subdivEdge planes u v ++ subdivChain planes endV ((v :: rest') ++ X :: Y :: L₂) =
              subdivEdge planes u v ++ subdivChain planes endV ((v :: rest') ++ X :: W :: Y :: L₂)
            rw [ih endV]
      have hL₁_XY : L₁ ++ [X, Y] ++ L₂ = L₁ ++ X :: Y :: L₂ := by simp
      have hL₁_XWY : L₁ ++ [X, W, Y] ++ L₂ = L₁ ++ X :: W :: Y :: L₂ := by simp
      rw [hL₁_XY, hL₁_XWY]
      unfold subdivPoly
      rw [hHeadD L₁ X (Y :: L₂) (W :: Y :: L₂)]
      exact hChainEq L₁ ((L₁ ++ X :: W :: Y :: L₂).headD 0)
    · intro L₁ A B C L₂ hAC hAB hBC
      have hEAC : subdivEdge planes A C = [A] := hEdgeUnsplit A C hAC
      have hEAB : subdivEdge planes A B = [A] := hEdgeUnsplit A B hAB
      have hEBC : subdivEdge planes B C = [B] := hEdgeUnsplit B C hBC
      let h₀ : R3 := (L₁ ++ A :: B :: C :: L₂).headD 0
      have hh₀ : (L₁ ++ A :: C :: L₂).headD 0 = h₀ := hHeadD L₁ A (C :: L₂) (B :: C :: L₂)
      have hSuf : ∃ suf : List R3, subdivChain planes h₀ (C :: L₂) = C :: suf := by
        cases L₂ with
        | nil =>
          obtain ⟨tl, htl⟩ := hEdgeHead C h₀
          exact ⟨tl, htl⟩
        | cons d rest =>
          obtain ⟨tl, htl⟩ := hEdgeHead C d
          refine ⟨tl ++ subdivChain planes h₀ (d :: rest), ?_⟩
          simp only [subdivChain, htl, List.cons_append]
      obtain ⟨suf, hsuf⟩ := hSuf
      have hChainUnsplit : ∀ (P : List R3), ∃ pref : List R3,
          subdivChain planes h₀ (P ++ A :: C :: L₂) = pref ++ [A, C] ++ suf ∧
          subdivChain planes h₀ (P ++ A :: B :: C :: L₂) = pref ++ [A, B, C] ++ suf := by
        intro P
        induction P with
        | nil =>
          refine ⟨[], ?_, ?_⟩
          · change subdivEdge planes A C ++ subdivChain planes h₀ (C :: L₂) = [] ++ [A, C] ++ suf
            rw [hEAC, hsuf]
            rfl
          · change subdivEdge planes A B ++ (subdivEdge planes B C ++ subdivChain planes h₀ (C :: L₂)) =
              [] ++ [A, B, C] ++ suf
            rw [hEAB, hEBC, hsuf]
            rfl
        | cons u rest ih =>
          obtain ⟨pref, hp1, hp2⟩ := ih
          cases rest with
          | nil =>
            refine ⟨subdivEdge planes u A ++ pref, ?_, ?_⟩
            · change subdivEdge planes u A ++ subdivChain planes h₀ ([] ++ A :: C :: L₂) = _
              rw [hp1]
              simp [List.append_assoc]
            · change subdivEdge planes u A ++ subdivChain planes h₀ ([] ++ A :: B :: C :: L₂) = _
              rw [hp2]
              simp [List.append_assoc]
          | cons v rest' =>
            refine ⟨subdivEdge planes u v ++ pref, ?_, ?_⟩
            · change subdivEdge planes u v ++ subdivChain planes h₀ ((v :: rest') ++ A :: C :: L₂) = _
              rw [hp1]
              simp [List.append_assoc]
            · change subdivEdge planes u v ++ subdivChain planes h₀ ((v :: rest') ++ A :: B :: C :: L₂) = _
              rw [hp2]
              simp [List.append_assoc]
      obtain ⟨pref, h1, h2⟩ := hChainUnsplit L₁
      have hL₁_AC : L₁ ++ [A, C] ++ L₂ = L₁ ++ A :: C :: L₂ := by simp
      have hL₁_ABC : L₁ ++ [A, B, C] ++ L₂ = L₁ ++ A :: B :: C :: L₂ := by simp
      refine ⟨pref, suf, ?_, ?_⟩
      · rw [hL₁_AC]
        unfold subdivPoly
        rw [hh₀]
        exact h1
      · rw [hL₁_ABC]
        unfold subdivPoly
        exact h2
  have hs2 :
      (∀ (U : List R3) (v : R3), v ∈ U → v ∈ plPolyImage U) ∧
      (∀ (L₁ : List R3) (A M C : R3) (L₂ : List R3),
        IsSimplePoly (L₁ ++ [A, C] ++ L₂) →
        M ∈ openSegment ℝ A C →
        IsSimplePoly (L₁ ++ [A, M, C] ++ L₂) ∧
        plPolyImage (L₁ ++ [A, M, C] ++ L₂) = plPolyImage (L₁ ++ [A, C] ++ L₂)) ∧
      (∀ (L₁ : List R3) (A B C : R3) (L₂ : List R3),
        IsSimplePoly (L₁ ++ [A, C] ++ L₂) →
        ¬ Collinear ℝ ({A, B, C} : Set R3) →
        plPolyImage (L₁ ++ [A, C] ++ L₂) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C →
        IsSimplePoly (L₁ ++ [A, B, C] ++ L₂) ∧
        segment ℝ A B ⊆ plPolyImage (L₁ ++ [A, B, C] ++ L₂) ∧
        segment ℝ B C ⊆ plPolyImage (L₁ ++ [A, B, C] ++ L₂) ∧
        plPolyImage (L₁ ++ [A, B, C] ++ L₂) ⊆
          plPolyImage (L₁ ++ [A, C] ++ L₂) ∪ segment ℝ A B ∪ segment ℝ B C ∧
        plPolyImage (L₁ ++ [A, B, C] ++ L₂) ∩ convexHull ℝ ({A, B, C} : Set R3) =
          segment ℝ A B ∪ segment ℝ B C) := by
    have hPlCurveUnit : ∀ (U : List R3) (hn : U.length ≠ 0) (k : ℕ) (hk : k < U.length) (t : ℝ),
        (k : ℝ) ≤ t → t < (k : ℝ) + 1 →
        plCurve U t =
          (1 - (t - (k : ℝ))) • (U[k]'hk) +
          (t - (k : ℝ)) • (U[(k + 1) % U.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn))) := by
      intro U hn k hk t hlo hhi
      have hn_pos : 0 < U.length := Nat.pos_of_ne_zero hn
      have hn_rpos : (0 : ℝ) < (U.length : ℝ) := Nat.cast_pos.mpr hn_pos
      have hk_succ_le : (k : ℝ) + 1 ≤ (U.length : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
      have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg k) hlo
      have htn : t < (U.length : ℝ) := lt_of_lt_of_le hhi hk_succ_le
      have hfloor_div : Int.floor (t / (U.length : ℝ)) = 0 := by
        rw [Int.floor_eq_iff]
        norm_num
        exact ⟨div_nonneg ht0 (le_of_lt hn_rpos), (div_lt_one hn_rpos).mpr htn⟩
      have hs_eq : t - (U.length : ℝ) * (Int.floor (t / (U.length : ℝ)) : ℝ) = t := by
        rw [hfloor_div]
        ring
      have hfloor_t : Int.floor t = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨hlo, hhi⟩
      have htoNat_t : (Int.floor t).toNat = k := by
        rw [hfloor_t, Int.toNat_natCast]
      have hmod_k : k % U.length = k := Nat.mod_eq_of_lt hk
      simp only [plCurve, hn, ↓reduceDIte, hs_eq, htoNat_t, hmod_k]
    have hVertMemImage : ∀ (U : List R3) (v : R3), v ∈ U → v ∈ plPolyImage U := by
      intro U v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      have hn : U.length ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hk)
      refine ⟨(k : ℝ), ⟨Nat.cast_nonneg k, Nat.cast_lt.mpr hk⟩, ?_⟩
      rw [hPlCurveUnit U hn k hk (k : ℝ) (le_refl _) (by linarith)]
      simp
    have hShiftOne : ∀ (x : R3) (xs : List R3),
        plPolyImage (xs ++ [x]) = plPolyImage (x :: xs) ∧
        (IsSimplePoly (x :: xs) ↔ IsSimplePoly (xs ++ [x])) := by
      intro x xs
      cases hxs : xs with
      | nil =>
        exact ⟨rfl, Iff.rfl⟩
      | cons w rest =>
        rw [← hxs]
        let m : ℕ := xs.length
        have hm1 : 1 ≤ m := by simp [m, hxs]
        have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hLen₂ : (xs ++ [x]).length = m + 1 := by simp [m]
        have hLen₁ : (x :: xs).length = m + 1 := rfl
        have hn_ne₂ : (xs ++ [x]).length ≠ 0 := by omega
        have hn_ne₁ : (x :: xs).length ≠ 0 := by omega
        let φ : ℝ → ℝ := fun t => if t < (m : ℝ) then t + 1 else t - (m : ℝ)
        let ψ : ℝ → ℝ := fun s => if s < 1 then s + (m : ℝ) else s - 1
        have hφ_mem : ∀ t ∈ Set.Ico (0 : ℝ) ((xs ++ [x]).length : ℝ),
            φ t ∈ Set.Ico (0 : ℝ) ((x :: xs).length : ℝ) := by
          intro t ⟨ht0, htn⟩
          rw [hLen₂] at htn; rw [hLen₁]; push_cast at htn ⊢
          dsimp only [φ]; split_ifs <;> exact ⟨by linarith, by linarith⟩
        have hψ_mem : ∀ s ∈ Set.Ico (0 : ℝ) ((x :: xs).length : ℝ),
            ψ s ∈ Set.Ico (0 : ℝ) ((xs ++ [x]).length : ℝ) := by
          intro s ⟨hs0, hsn⟩
          rw [hLen₁] at hsn; rw [hLen₂]; push_cast at hsn ⊢
          dsimp only [ψ]; split_ifs <;> exact ⟨by linarith, by linarith⟩
        have hψφ : ∀ t ∈ Set.Ico (0 : ℝ) ((xs ++ [x]).length : ℝ), ψ (φ t) = t := by
          intro t ⟨ht0, htn⟩
          rw [hLen₂] at htn; push_cast at htn
          dsimp only [φ, ψ]
          split_ifs <;> linarith
        have hφψ : ∀ s ∈ Set.Ico (0 : ℝ) ((x :: xs).length : ℝ), φ (ψ s) = s := by
          intro s ⟨hs0, hsn⟩
          rw [hLen₁] at hsn; push_cast at hsn
          dsimp only [φ, ψ]
          split_ifs <;> linarith
        have hφ_eq : ∀ t ∈ Set.Ico (0 : ℝ) ((xs ++ [x]).length : ℝ),
            plCurve (xs ++ [x]) t = plCurve (x :: xs) (φ t) := by
          intro t ⟨ht0, htn⟩
          rw [hLen₂] at htn; push_cast at htn
          dsimp only [φ]
          split_ifs with htm
          · let k : ℕ := (Int.floor t).toNat
            have hfloor_nonneg : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
            have hk_int : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg hfloor_nonneg
            have hk_real : (k : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hk_int
            have hfloor_lt : Int.floor t < (m : ℤ) := Int.floor_lt.mpr htm
            have hk_lt_m : k < m := by omega
            have hk_lt_len₂ : k < (xs ++ [x]).length := by omega
            have hk1_lt_len₁ : k + 1 < (x :: xs).length := by omega
            have hlo : (k : ℝ) ≤ t := hk_real ▸ Int.floor_le t
            have hhi : t < (k : ℝ) + 1 := hk_real ▸ Int.lt_floor_add_one t
            have hlo1 : ((k + 1 : ℕ) : ℝ) ≤ t + 1 := by push_cast; linarith
            have hhi1 : t + 1 < ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
            rw [hPlCurveUnit (xs ++ [x]) hn_ne₂ k hk_lt_len₂ t hlo hhi,
                hPlCurveUnit (x :: xs) hn_ne₁ (k + 1) hk1_lt_len₁ (t + 1) hlo1 hhi1]
            have hα : t + 1 - ((k + 1 : ℕ) : ℝ) = t - (k : ℝ) := by push_cast; ring
            rw [hα]
            have hv₀ : (xs ++ [x])[k]'hk_lt_len₂ = (x :: xs)[k + 1]'hk1_lt_len₁ := by
              rw [List.getElem_append_left hk_lt_m, List.getElem_cons_succ]
            have hv₁ : (xs ++ [x])[(k + 1) % (xs ++ [x]).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne₂)) =
                (x :: xs)[(k + 1 + 1) % (x :: xs).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne₁)) := by
              by_cases hk1_m : k + 1 < m
              · have hmod₂ : (k + 1) % (xs ++ [x]).length = k + 1 := Nat.mod_eq_of_lt (by omega)
                have hmod₁ : (k + 1 + 1) % (x :: xs).length = k + 1 + 1 := Nat.mod_eq_of_lt (by omega)
                simp only [hmod₂, hmod₁]
                rw [List.getElem_append_left hk1_m, List.getElem_cons_succ]
              · have hk1_eq : k + 1 = m := by omega
                have hmod₂ : (k + 1) % (xs ++ [x]).length = m := by
                  rw [hk1_eq, hLen₂]; exact Nat.mod_eq_of_lt (Nat.lt_succ_self m)
                have hmod₁ : (k + 1 + 1) % (x :: xs).length = 0 := by
                  rw [hk1_eq, hLen₁, Nat.mod_self]
                simp only [hmod₂, hmod₁]
                rw [List.getElem_append_right (le_refl m)]
                simp [m]
            rw [hv₀, hv₁]
          · have hmt : (m : ℝ) ≤ t := le_of_not_gt htm
            have hm_lt_len₂ : m < (xs ++ [x]).length := by omega
            have h0_lt_len₁ : 0 < (x :: xs).length := by omega
            rw [hPlCurveUnit (xs ++ [x]) hn_ne₂ m hm_lt_len₂ t hmt htn,
                hPlCurveUnit (x :: xs) hn_ne₁ 0 h0_lt_len₁ (t - (m : ℝ)) (by simp; linarith) (by simp; linarith)]
            simp only [Nat.cast_zero, sub_zero]
            have hv₀ : (xs ++ [x])[m]'hm_lt_len₂ = (x :: xs)[0]'h0_lt_len₁ := by
              rw [List.getElem_append_right (le_refl m)]
              simp [m]
            have hv₁ : (xs ++ [x])[(m + 1) % (xs ++ [x]).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne₂)) =
                (x :: xs)[(0 + 1) % (x :: xs).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne₁)) := by
              have hmod₂ : (m + 1) % (xs ++ [x]).length = 0 := by rw [hLen₂, Nat.mod_self]
              have hmod₁ : (0 + 1) % (x :: xs).length = 1 := Nat.mod_eq_of_lt (by omega)
              simp only [hmod₂, hmod₁]
              have h0_lt_m : 0 < xs.length := by omega
              rw [List.getElem_append_left h0_lt_m]
              rfl
            rw [hv₀, hv₁]
        refine ⟨?_, ?_⟩
        · apply Set.Subset.antisymm
          · rintro y ⟨t, ht, rfl⟩
            exact ⟨φ t, hφ_mem t ht, (hφ_eq t ht).symm⟩
          · rintro y ⟨s, hs, rfl⟩
            refine ⟨ψ s, hψ_mem s hs, ?_⟩
            rw [hφ_eq (ψ s) (hψ_mem s hs), hφψ s hs]
        · constructor
          · rintro ⟨hLen, hInj⟩
            refine ⟨by omega, fun t₁ ht₁ t₂ ht₂ hEq => ?_⟩
            rw [hφ_eq t₁ ht₁, hφ_eq t₂ ht₂] at hEq
            have hφ_inj := hInj (φ t₁) (hφ_mem t₁ ht₁) (φ t₂) (hφ_mem t₂ ht₂) hEq
            calc t₁ = ψ (φ t₁) := (hψφ t₁ ht₁).symm
              _ = ψ (φ t₂) := by rw [hφ_inj]
              _ = t₂ := hψφ t₂ ht₂
          · rintro ⟨hLen, hInj⟩
            refine ⟨by omega, fun s₁ hs₁ s₂ hs₂ hEq => ?_⟩
            have heq1 : plCurve (xs ++ [x]) (ψ s₁) = plCurve (x :: xs) s₁ := by
              rw [hφ_eq (ψ s₁) (hψ_mem s₁ hs₁), hφψ s₁ hs₁]
            have heq2 : plCurve (xs ++ [x]) (ψ s₂) = plCurve (x :: xs) s₂ := by
              rw [hφ_eq (ψ s₂) (hψ_mem s₂ hs₂), hφψ s₂ hs₂]
            have hψ_inj := hInj (ψ s₁) (hψ_mem s₁ hs₁) (ψ s₂) (hψ_mem s₂ hs₂) (by rw [heq1, heq2, hEq])
            calc s₁ = φ (ψ s₁) := (hφψ s₁ hs₁).symm
              _ = φ (ψ s₂) := by rw [hψ_inj]
              _ = s₂ := hφψ s₂ hs₂
    have hBlockSymm : ∀ (LA LB : List R3),
        plPolyImage (LA ++ LB) = plPolyImage (LB ++ LA) ∧
        (IsSimplePoly (LA ++ LB) ↔ IsSimplePoly (LB ++ LA)) := by
      intro LA
      induction LA with
      | nil =>
        intro LB
        simp
      | cons x xs ih =>
        intro LB
        obtain ⟨hImg1, hSimp1⟩ := hShiftOne x (xs ++ LB)
        obtain ⟨hImg2, hSimp2⟩ := ih (LB ++ [x])
        have hAssoc1 : (xs ++ LB) ++ [x] = xs ++ (LB ++ [x]) := List.append_assoc xs LB [x]
        have hAssoc2 : (LB ++ [x]) ++ xs = LB ++ (x :: xs) := by simp [List.append_assoc]
        rw [hAssoc1] at hImg1 hSimp1
        rw [hAssoc2] at hImg2 hSimp2
        simp only [List.cons_append]
        exact ⟨hImg1.symm.trans hImg2, hSimp1.trans hSimp2⟩
    have hHeadCurveHelpers : ∀ (A X C : R3) (rest : List R3), 1 ≤ rest.length →
        let U₁ := A :: C :: rest
        let U_X := A :: X :: C :: rest
        (∀ t : ℝ, 0 ≤ t → t < 1 → plCurve U₁ t = (1 - t) • A + t • C) ∧
        plCurve U₁ 1 = C ∧
        (∀ s : ℝ, 0 ≤ s → s < 1 → plCurve U_X s = (1 - s) • A + s • X) ∧
        (∀ s : ℝ, 1 ≤ s → s < 2 → plCurve U_X s = (2 - s) • X + (s - 1) • C) ∧
        plCurve U_X 1 = X ∧
        plCurve U_X 2 = C ∧
        (∀ s : ℝ, 2 ≤ s → s < (U_X.length : ℝ) → plCurve U_X s = plCurve U₁ (s - 1)) := by
      intro A X C rest hRestLen
      dsimp only
      let U₁ := A :: C :: rest
      let U_X := A :: X :: C :: rest
      have hn1_ge3 : 3 ≤ U₁.length := by simp [U₁]; omega
      have hnX_eq : U_X.length = U₁.length + 1 := by simp [U₁, U_X]
      have hnX_ge4 : 4 ≤ U_X.length := by omega
      have hn1_ne : U₁.length ≠ 0 := by omega
      have hnX_ne : U_X.length ≠ 0 := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t ht0 ht1
        rw [hPlCurveUnit U₁ hn1_ne 0 (by omega) t (by simp; exact ht0) (by simp; exact ht1)]
        simp [U₁]
      · rw [hPlCurveUnit U₁ hn1_ne 1 (by omega) 1 (by norm_num) (by norm_num)]
        simp [U₁]
      · intro s hs0 hs1
        rw [hPlCurveUnit U_X hnX_ne 0 (by omega) s (by simp; exact hs0) (by simp; exact hs1)]
        simp [U_X]
      · intro s hs1 hs2
        rw [hPlCurveUnit U_X hnX_ne 1 (by omega) s (by norm_num; exact hs1) (by norm_num; exact hs2)]
        have hmod : (1 + 1) % U_X.length = 2 := Nat.mod_eq_of_lt (by omega)
        simp only [U_X, Nat.cast_one, hmod]
        change (1 - (s - 1)) • X + (s - 1) • C = (2 - s) • X + (s - 1) • C
        module
      · rw [hPlCurveUnit U_X hnX_ne 1 (by omega) 1 (by norm_num) (by norm_num)]
        simp [U_X]
      · rw [hPlCurveUnit U_X hnX_ne 2 (by omega) 2 (by norm_num) (by norm_num)]
        simp [U_X]
      · intro s hs2 hsnX
        rw [hnX_eq] at hsnX
        push_cast at hsnX
        let t : ℝ := s - 1
        have ht1 : 1 ≤ t := by dsimp only [t]; linarith
        have htn1 : t < (U₁.length : ℝ) := by dsimp only [t]; linarith
        let k : ℕ := (Int.floor t).toNat
        have hfloor_ge1 : (1 : ℤ) ≤ Int.floor t := Int.le_floor.mpr (by norm_num; exact ht1)
        have hfloor_nonneg : 0 ≤ Int.floor t := by omega
        have hk_int : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg hfloor_nonneg
        have hk_real : (k : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hk_int
        have hfloor_lt : Int.floor t < (U₁.length : ℤ) := Int.floor_lt.mpr htn1
        have hk1 : 1 ≤ k := by omega
        have hk_lt : k < U₁.length := by omega
        have hk1_lt : k + 1 < U_X.length := by omega
        have hlo_t : (k : ℝ) ≤ t := hk_real ▸ Int.floor_le t
        have hhi_t : t < (k : ℝ) + 1 := hk_real ▸ Int.lt_floor_add_one t
        have hlo_s : ((k + 1 : ℕ) : ℝ) ≤ s := by push_cast; dsimp only [t] at hlo_t; linarith
        have hhi_s : s < ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; dsimp only [t] at hhi_t; linarith
        rw [hPlCurveUnit U_X hnX_ne (k + 1) hk1_lt s hlo_s hhi_s,
            hPlCurveUnit U₁ hn1_ne k hk_lt t hlo_t hhi_t]
        have hα : s - ((k + 1 : ℕ) : ℝ) = t - (k : ℝ) := by dsimp only [t]; push_cast; ring
        rw [hα]
        have hGetTail : ∀ (m : ℕ), 1 ≤ m → ∀ (hm1 : m < U₁.length) (hmX : m + 1 < U_X.length),
            U_X[m + 1]'hmX = U₁[m]'hm1 := by
          intro m hm_ge1 hm1 hmX
          cases m with
          | zero => omega
          | succ j => rfl
        have hv₀ : U_X[k + 1]'hk1_lt = U₁[k]'hk_lt := hGetTail k hk1 hk_lt hk1_lt
        have hv₁ : U_X[(k + 1 + 1) % U_X.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hnX_ne)) =
            U₁[(k + 1) % U₁.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn1_ne)) := by
          by_cases hkn : k + 1 < U₁.length
          · have hmX : (k + 1 + 1) % U_X.length = k + 2 := Nat.mod_eq_of_lt (by omega)
            have hm1 : (k + 1) % U₁.length = k + 1 := Nat.mod_eq_of_lt hkn
            simp only [hmX, hm1]
            exact hGetTail (k + 1) (by omega) hkn (by omega)
          · have hmX : (k + 1 + 1) % U_X.length = 0 := by
              have : k + 1 + 1 = U_X.length := by omega
              rw [this, Nat.mod_self]
            have hm1 : (k + 1) % U₁.length = 0 := by
              have : k + 1 = U₁.length := by omega
              rw [this, Nat.mod_self]
            simp only [hmX, hm1]
            rfl
        rw [hv₀, hv₁]
    refine ⟨hVertMemImage, ?_, ?_⟩
    · intro L₁ A M C L₂ hSimpL hM
      let rest : List R3 := L₂ ++ L₁
      let U₁ : List R3 := A :: C :: rest
      let U_M : List R3 := A :: M :: C :: rest
      have hRot1 := hBlockSymm L₁ ([A, C] ++ L₂)
      have hRotM := hBlockSymm L₁ ([A, M, C] ++ L₂)
      have hEq1 : L₁ ++ [A, C] ++ L₂ = L₁ ++ ([A, C] ++ L₂) := List.append_assoc _ _ _
      have hEq1' : ([A, C] ++ L₂) ++ L₁ = U₁ := by simp [U₁, rest]
      have hEqM : L₁ ++ [A, M, C] ++ L₂ = L₁ ++ ([A, M, C] ++ L₂) := List.append_assoc _ _ _
      have hEqM' : ([A, M, C] ++ L₂) ++ L₁ = U_M := by simp [U_M, rest]
      rw [← hEq1, hEq1'] at hRot1
      rw [← hEqM, hEqM'] at hRotM
      have hSimpU₁ : IsSimplePoly U₁ := hRot1.2.mp hSimpL
      have hRestLen : 1 ≤ rest.length := by
        have := hSimpU₁.1
        simp only [U₁, List.length_cons] at this
        omega
      obtain ⟨hU₁_0, _, hUM_0, hUM_1, _, _, hUM_tail⟩ := hHeadCurveHelpers A M C rest hRestLen
      rcases hM with ⟨a, lam, ha_pos, hlam_pos, halam, hM_eq⟩
      have ha_eq : a = 1 - lam := by linarith
      rw [ha_eq] at hM_eq ha_pos
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
      have h1lam_ne : 1 - lam ≠ 0 := ne_of_gt ha_pos
      have hn1_ge3 : 3 ≤ U₁.length := hSimpU₁.1
      have hn1_r : (3 : ℝ) ≤ (U₁.length : ℝ) := by exact_mod_cast hn1_ge3
      have hnM_eq : U_M.length = U₁.length + 1 := by simp [U₁, U_M]
      let θ : ℝ → ℝ := fun s =>
        if s < 1 then lam * s
        else if s < 2 then lam + (1 - lam) * (s - 1)
        else s - 1
      let θ_inv : ℝ → ℝ := fun t =>
        if t < lam then t / lam
        else if t < 1 then 1 + (t - lam) / (1 - lam)
        else t + 1
      have hθ_mem : ∀ s ∈ Set.Ico (0 : ℝ) (U_M.length : ℝ), θ s ∈ Set.Ico (0 : ℝ) (U₁.length : ℝ) := by
        intro s ⟨hs0, hsnM⟩
        rw [hnM_eq] at hsnM; push_cast at hsnM
        dsimp only [θ]
        split_ifs with hs1 hs2
        · exact ⟨mul_nonneg (le_of_lt hlam_pos) hs0, by nlinarith⟩
        · exact ⟨by nlinarith, by nlinarith⟩
        · exact ⟨by linarith, by linarith⟩
      have hθinv_mem : ∀ t ∈ Set.Ico (0 : ℝ) (U₁.length : ℝ),
          θ_inv t ∈ Set.Ico (0 : ℝ) (U_M.length : ℝ) := by
        intro t ⟨ht0, htn1⟩
        rw [hnM_eq]; push_cast
        dsimp only [θ_inv]
        split_ifs with htl ht1
        · refine ⟨div_nonneg ht0 (le_of_lt hlam_pos), ?_⟩
          have : t / lam < 1 := (div_lt_one hlam_pos).mpr htl
          linarith
        · refine ⟨by have : 0 ≤ (t - lam) / (1 - lam) := div_nonneg (by linarith) (le_of_lt ha_pos); linarith, ?_⟩
          have : (t - lam) / (1 - lam) < 1 := (div_lt_one ha_pos).mpr (by linarith)
          linarith
        · exact ⟨by linarith, by linarith⟩
      have hθinv_θ : ∀ s ∈ Set.Ico (0 : ℝ) (U_M.length : ℝ), θ_inv (θ s) = s := by
        intro s ⟨hs0, hsnM⟩
        dsimp only [θ, θ_inv]
        split_ifs with hs1 h1 h2 hs2 h3 h4 h5 h6
        · exact mul_div_cancel_left₀ s hlam_ne
        · exfalso; nlinarith
        · exfalso; nlinarith
        · exfalso; nlinarith
        · field_simp [h1lam_ne]; ring
        · exfalso; nlinarith
        · exfalso; linarith
        · exfalso; linarith
        · ring
      have hθ_θinv : ∀ t ∈ Set.Ico (0 : ℝ) (U₁.length : ℝ), θ (θ_inv t) = t := by
        intro t ⟨ht0, htn1⟩
        dsimp only [θ, θ_inv]
        split_ifs with htl h1 h2 ht1 h3 h4 h5 h6
        · exact mul_div_cancel₀ t hlam_ne
        · have : t / lam < 1 := (div_lt_one hlam_pos).mpr htl; linarith
        · have : t / lam < 1 := (div_lt_one hlam_pos).mpr htl; linarith
        · have : 0 ≤ (t - lam) / (1 - lam) := div_nonneg (by linarith) (le_of_lt ha_pos); linarith
        · field_simp [h1lam_ne]; ring
        · have : (t - lam) / (1 - lam) < 1 := (div_lt_one ha_pos).mpr (by linarith); linarith
        · linarith
        · linarith
        · ring
      have hθ_curve : ∀ s ∈ Set.Ico (0 : ℝ) (U_M.length : ℝ),
          plCurve U_M s = plCurve U₁ (θ s) := by
        intro s hs
        rcases hs with ⟨hs0, hsnM⟩
        dsimp only [θ]
        split_ifs with hs1 hs2
        · rw [hUM_0 s hs0 hs1,
              hU₁_0 (lam * s) (mul_nonneg (le_of_lt hlam_pos) hs0) (by nlinarith),
              ← hM_eq]
          module
        · have hs1_le : 1 ≤ s := le_of_not_gt hs1
          rw [hUM_1 s hs1_le hs2,
              hU₁_0 (lam + (1 - lam) * (s - 1)) (by nlinarith) (by nlinarith),
              ← hM_eq]
          module
        · exact hUM_tail s (le_of_not_gt hs2) hsnM
      have hImgUM : plPolyImage U_M = plPolyImage U₁ := by
        apply Set.Subset.antisymm
        · rintro y ⟨s, hs, rfl⟩
          exact ⟨θ s, hθ_mem s hs, (hθ_curve s hs).symm⟩
        · rintro y ⟨t, ht, rfl⟩
          refine ⟨θ_inv t, hθinv_mem t ht, ?_⟩
          rw [hθ_curve (θ_inv t) (hθinv_mem t ht), hθ_θinv t ht]
      have hSimpUM : IsSimplePoly U_M := by
        refine ⟨by omega, fun s₁ hs₁ s₂ hs₂ hEq => ?_⟩
        rw [hθ_curve s₁ hs₁, hθ_curve s₂ hs₂] at hEq
        have hθ_inj := hSimpU₁.2 (θ s₁) (hθ_mem s₁ hs₁) (θ s₂) (hθ_mem s₂ hs₂) hEq
        calc s₁ = θ_inv (θ s₁) := (hθinv_θ s₁ hs₁).symm
          _ = θ_inv (θ s₂) := by rw [hθ_inj]
          _ = s₂ := hθinv_θ s₂ hs₂
      exact ⟨hRotM.2.mpr hSimpUM, hRotM.1.trans (hImgUM.trans hRot1.1.symm)⟩
    · intro L₁ A B C L₂ hSimpL hNonCol hEmptyL
      let rest : List R3 := L₂ ++ L₁
      let U₁ : List R3 := A :: C :: rest
      let U₂ : List R3 := A :: B :: C :: rest
      have hRot1 := hBlockSymm L₁ ([A, C] ++ L₂)
      have hRot2 := hBlockSymm L₁ ([A, B, C] ++ L₂)
      have hEq1 : L₁ ++ [A, C] ++ L₂ = L₁ ++ ([A, C] ++ L₂) := List.append_assoc _ _ _
      have hEq1' : ([A, C] ++ L₂) ++ L₁ = U₁ := by simp [U₁, rest]
      have hEq2 : L₁ ++ [A, B, C] ++ L₂ = L₁ ++ ([A, B, C] ++ L₂) := List.append_assoc _ _ _
      have hEq2' : ([A, B, C] ++ L₂) ++ L₁ = U₂ := by simp [U₂, rest]
      rw [← hEq1, hEq1'] at hRot1
      rw [← hEq2, hEq2'] at hRot2
      have hSimpU₁ : IsSimplePoly U₁ := hRot1.2.mp hSimpL
      have hEmptyU₁ : plPolyImage U₁ ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C := by
        rw [← hRot1.1]; exact hEmptyL
      have hRestLen : 1 ≤ rest.length := by
        have := hSimpU₁.1
        simp only [U₁, List.length_cons] at this
        omega
      obtain ⟨hU₁_0, hU₁_at1, hU₂_0, hU₂_1, hU₂_at1, hU₂_at2, hU₂_tail⟩ :=
        hHeadCurveHelpers A B C rest hRestLen
      have hn1_ge3 : 3 ≤ U₁.length := hSimpU₁.1
      have hn1_r : (3 : ℝ) ≤ (U₁.length : ℝ) := by exact_mod_cast hn1_ge3
      have hn2_eq : U₂.length = U₁.length + 1 := by simp [U₁, U₂]
      have hn2_ge4 : 4 ≤ U₂.length := by omega
      have hn2_r : (4 : ℝ) ≤ (U₂.length : ℝ) := by exact_mod_cast hn2_ge4
      have hLI := (hNonColIff A B C).mp hNonCol
      have hTailIso : ∀ s : ℝ, 2 ≤ s → s < (U₂.length : ℝ) →
          plCurve U₂ s ∈ convexHull ℝ ({A, B, C} : Set R3) →
          s = 2 ∧ plCurve U₂ s = C := by
        intro s hs2 hsn2 hInHull
        have hs1_mem : s - 1 ∈ Set.Ico (0 : ℝ) (U₁.length : ℝ) := by
          rw [hn2_eq] at hsn2; push_cast at hsn2
          exact ⟨by linarith, by linarith⟩
        have hEq_s : plCurve U₂ s = plCurve U₁ (s - 1) := hU₂_tail s hs2 hsn2
        have hInAC : plCurve U₁ (s - 1) ∈ segment ℝ A C := by
          rw [← hEmptyU₁]
          exact ⟨⟨s - 1, hs1_mem, rfl⟩, hEq_s ▸ hInHull⟩
        rcases hInAC with ⟨a, b, ha, hb, hab, hab_eq⟩
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq] at hab_eq
        by_cases hb1 : b < 1
        · have h_curve_b : plCurve U₁ b = (1 - b) • A + b • C := hU₁_0 b hb hb1
          have hb_mem : b ∈ Set.Ico (0 : ℝ) (U₁.length : ℝ) := ⟨hb, by linarith⟩
          have hs_eq_b : s - 1 = b := hSimpU₁.2 (s - 1) hs1_mem b hb_mem (hab_eq.symm.trans h_curve_b.symm)
          exfalso; linarith
        · have hb_eq1 : b = 1 := by linarith
          rw [hb_eq1] at hab_eq
          simp only [sub_self, zero_smul, one_smul, zero_add] at hab_eq
          have h1_mem : (1 : ℝ) ∈ Set.Ico (0 : ℝ) (U₁.length : ℝ) := ⟨zero_le_one, by linarith⟩
          have hs1_eq1 : s - 1 = 1 :=
            hSimpU₁.2 (s - 1) hs1_mem 1 h1_mem (hab_eq.symm.trans hU₁_at1.symm)
          exact ⟨by linarith, hEq_s.trans hab_eq.symm⟩
      have hCurveInSeg0 : ∀ s : ℝ, 0 ≤ s → s < 1 → plCurve U₂ s ∈ segment ℝ A B := by
        intro s hs0 hs1
        exact ⟨1 - s, s, by linarith, hs0, by ring, (hU₂_0 s hs0 hs1).symm⟩
      have hCurveInSeg1 : ∀ s : ℝ, 1 ≤ s → s < 2 → plCurve U₂ s ∈ segment ℝ B C := by
        intro s hs1 hs2
        exact ⟨2 - s, s - 1, by linarith, by linarith, by ring, (hU₂_1 s hs1 hs2).symm⟩
      have hSimpU₂_le : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ →
          s₁ ∈ Set.Ico (0 : ℝ) (U₂.length : ℝ) →
          s₂ ∈ Set.Ico (0 : ℝ) (U₂.length : ℝ) →
          plCurve U₂ s₁ = plCurve U₂ s₂ → s₁ = s₂ := by
        intro s₁ s₂ hle ⟨hs₁0, hs₁n⟩ ⟨hs₂0, hs₂n⟩ hEq
        by_cases h2_s₁ : 2 ≤ s₁
        · have h2_s₂ : 2 ≤ s₂ := le_trans h2_s₁ hle
          rw [hU₂_tail s₁ h2_s₁ hs₁n, hU₂_tail s₂ h2_s₂ hs₂n] at hEq
          rw [hn2_eq] at hs₁n hs₂n; push_cast at hs₁n hs₂n
          have hsub := hSimpU₁.2 (s₁ - 1) ⟨by linarith, by linarith⟩
            (s₂ - 1) ⟨by linarith, by linarith⟩ hEq
          linarith
        · have hs₁_lt2 : s₁ < 2 := lt_of_not_ge h2_s₁
          by_cases h2_s₂ : 2 ≤ s₂
          · have hs₁_hull : plCurve U₂ s₁ ∈ convexHull ℝ ({A, B, C} : Set R3) := by
              by_cases hs₁_lt1 : s₁ < 1
              · exact segment_subset_convexHull (by simp) (by simp) (hCurveInSeg0 s₁ hs₁0 hs₁_lt1)
              · exact segment_subset_convexHull (by simp) (by simp)
                  (hCurveInSeg1 s₁ (le_of_not_gt hs₁_lt1) hs₁_lt2)
            obtain ⟨_, hCurve2_C⟩ := hTailIso s₂ h2_s₂ hs₂n (hEq ▸ hs₁_hull)
            have hs₁_C : plCurve U₂ s₁ = C := hEq.trans hCurve2_C
            by_cases hs₁_lt1 : s₁ < 1
            · rw [hU₂_0 s₁ hs₁0 hs₁_lt1] at hs₁_C
              have hdiff : s₁ • (B - A) + (-1 : ℝ) • (C - A) = 0 := by
                calc s₁ • (B - A) + (-1 : ℝ) • (C - A)
                    = ((1 - s₁) • A + s₁ • B) - C := by module
                  _ = 0 := sub_eq_zero.mpr hs₁_C
              obtain ⟨_, h2⟩ := hLI _ _ hdiff
              exfalso; linarith
            · rw [hU₂_1 s₁ (le_of_not_gt hs₁_lt1) hs₁_lt2] at hs₁_C
              have hdiff : (2 - s₁) • (B - A) + (s₁ - 2) • (C - A) = 0 := by
                calc (2 - s₁) • (B - A) + (s₁ - 2) • (C - A)
                    = ((2 - s₁) • B + (s₁ - 1) • C) - C := by module
                  _ = 0 := sub_eq_zero.mpr hs₁_C
              obtain ⟨h1, _⟩ := hLI _ _ hdiff
              exfalso; linarith
          · have hs₂_lt2 : s₂ < 2 := lt_of_not_ge h2_s₂
            by_cases hs₂_lt1 : s₂ < 1
            · have hs₁_lt1 : s₁ < 1 := lt_of_le_of_lt hle hs₂_lt1
              rw [hU₂_0 s₁ hs₁0 hs₁_lt1, hU₂_0 s₂ hs₂0 hs₂_lt1] at hEq
              have hdiff : (s₁ - s₂) • (B - A) + (0 : ℝ) • (C - A) = 0 := by
                calc (s₁ - s₂) • (B - A) + (0 : ℝ) • (C - A)
                    = ((1 - s₁) • A + s₁ • B) - ((1 - s₂) • A + s₂ • B) := by module
                  _ = 0 := sub_eq_zero.mpr hEq
              obtain ⟨h1, _⟩ := hLI _ _ hdiff
              linarith
            · have hs₂_ge1 : 1 ≤ s₂ := le_of_not_gt hs₂_lt1
              by_cases hs₁_lt1 : s₁ < 1
              · rw [hU₂_0 s₁ hs₁0 hs₁_lt1, hU₂_1 s₂ hs₂_ge1 hs₂_lt2] at hEq
                have hdiff : (s₁ + s₂ - 2) • (B - A) + (1 - s₂) • (C - A) = 0 := by
                  calc (s₁ + s₂ - 2) • (B - A) + (1 - s₂) • (C - A)
                      = ((1 - s₁) • A + s₁ • B) - ((2 - s₂) • B + (s₂ - 1) • C) := by module
                    _ = 0 := sub_eq_zero.mpr hEq
                obtain ⟨h1, h2⟩ := hLI _ _ hdiff
                exfalso; linarith
              · have hs₁_ge1 : 1 ≤ s₁ := le_of_not_gt hs₁_lt1
                rw [hU₂_1 s₁ hs₁_ge1 hs₁_lt2, hU₂_1 s₂ hs₂_ge1 hs₂_lt2] at hEq
                have hdiff : (s₂ - s₁) • (B - A) + (s₁ - s₂) • (C - A) = 0 := by
                  calc (s₂ - s₁) • (B - A) + (s₁ - s₂) • (C - A)
                      = ((2 - s₁) • B + (s₁ - 1) • C) - ((2 - s₂) • B + (s₂ - 1) • C) := by module
                    _ = 0 := sub_eq_zero.mpr hEq
                obtain ⟨h1, _⟩ := hLI _ _ hdiff
                linarith
      have hSimpU₂ : IsSimplePoly U₂ := by
        refine ⟨by omega, fun s₁ hs₁ s₂ hs₂ hEq => ?_⟩
        rcases le_total s₁ s₂ with hle | hge
        · exact hSimpU₂_le s₁ s₂ hle hs₁ hs₂ hEq
        · exact (hSimpU₂_le s₂ s₁ hge hs₂ hs₁ hEq.symm).symm
      have hSegAB_sub : segment ℝ A B ⊆ plPolyImage U₂ := by
        rintro x ⟨a, b, ha, hb, hab, rfl⟩
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
        by_cases hb1 : b < 1
        · exact ⟨b, ⟨hb, by linarith⟩, hU₂_0 b hb hb1⟩
        · have hb_eq1 : b = 1 := by linarith
          rw [hb_eq1]
          refine ⟨1, ⟨zero_le_one, by linarith⟩, ?_⟩
          simpa using hU₂_at1
      have hSegBC_sub : segment ℝ B C ⊆ plPolyImage U₂ := by
        rintro x ⟨a, b, ha, hb, hab, rfl⟩
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
        by_cases hb1 : b < 1
        · refine ⟨1 + b, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hU₂_1 (1 + b) (by linarith) (by linarith)]
          module
        · have hb_eq1 : b = 1 := by linarith
          rw [hb_eq1]
          refine ⟨2, ⟨by norm_num, by linarith⟩, ?_⟩
          simpa using hU₂_at2
      have hImgU₂_sub : plPolyImage U₂ ⊆ plPolyImage U₁ ∪ segment ℝ A B ∪ segment ℝ B C := by
        rintro x ⟨s, ⟨hs0, hsn2⟩, rfl⟩
        by_cases hs1 : s < 1
        · exact Or.inl (Or.inr (hCurveInSeg0 s hs0 hs1))
        · by_cases hs2 : s < 2
          · exact Or.inr (hCurveInSeg1 s (le_of_not_gt hs1) hs2)
          · have hs2_le : 2 ≤ s := le_of_not_gt hs2
            left; left
            rw [hU₂_tail s hs2_le hsn2]
            rw [hn2_eq] at hsn2; push_cast at hsn2
            exact ⟨s - 1, ⟨by linarith, by linarith⟩, rfl⟩
      have hHullU₂ : plPolyImage U₂ ∩ convexHull ℝ ({A, B, C} : Set R3) =
          segment ℝ A B ∪ segment ℝ B C := by
        apply Set.Subset.antisymm
        · rintro x ⟨⟨s, ⟨hs0, hsn2⟩, rfl⟩, hxHull⟩
          by_cases hs1 : s < 1
          · exact Or.inl (hCurveInSeg0 s hs0 hs1)
          · by_cases hs2 : s < 2
            · exact Or.inr (hCurveInSeg1 s (le_of_not_gt hs1) hs2)
            · obtain ⟨_, hC⟩ := hTailIso s (le_of_not_gt hs2) hsn2 hxHull
              rw [hC]
              exact Or.inr (right_mem_segment ℝ B C)
        · intro x hx
          rcases hx with hxAB | hxBC
          · exact ⟨hSegAB_sub hxAB, segment_subset_convexHull (by simp) (by simp) hxAB⟩
          · exact ⟨hSegBC_sub hxBC, segment_subset_convexHull (by simp) (by simp) hxBC⟩
      refine ⟨hRot2.2.mpr hSimpU₂, ?_, ?_, ?_, ?_⟩
      · rw [hRot2.1]; exact hSegAB_sub
      · rw [hRot2.1]; exact hSegBC_sub
      · rw [hRot2.1, hRot1.1]; exact hImgU₂_sub
      · rw [hRot2.1]; exact hHullU₂
  have hs3 : ∀ (A B C : R3), ¬ Collinear ℝ ({A, B, C} : Set R3) →
      (∀ M ∈ openSegment ℝ A C,
        ¬ Collinear ℝ ({A, B, M} : Set R3) ∧
        ¬ Collinear ℝ ({B, M, C} : Set R3) ∧
        segment ℝ A C ∩ convexHull ℝ ({A, B, M} : Set R3) = segment ℝ A M ∧
        (segment ℝ A B ∪ segment ℝ B C) ∩ convexHull ℝ ({B, M, C} : Set R3) = segment ℝ B C) ∧
      (∀ Q ∈ openSegment ℝ B C,
        ¬ Collinear ℝ ({A, Q, C} : Set R3) ∧
        ¬ Collinear ℝ ({A, B, Q} : Set R3) ∧
        segment ℝ A C ∩ convexHull ℝ ({A, Q, C} : Set R3) = segment ℝ A C ∧
        (segment ℝ A C ∪ segment ℝ A Q ∪ segment ℝ Q C) ∩
          convexHull ℝ ({A, B, Q} : Set R3) = segment ℝ A Q) ∧
      (∀ P ∈ openSegment ℝ A B,
        ¬ Collinear ℝ ({A, P, C} : Set R3) ∧
        ¬ Collinear ℝ ({P, B, C} : Set R3) ∧
        segment ℝ A C ∩ convexHull ℝ ({A, P, C} : Set R3) = segment ℝ A C ∧
        (segment ℝ A C ∪ segment ℝ A P ∪ segment ℝ P C) ∩
          convexHull ℝ ({P, B, C} : Set R3) = segment ℝ P C) := by
    intro A B C hNonCol
    have hConv3Iff : ∀ (X₀ X₁ X₂ x : R3),
        x ∈ convexHull ℝ ({X₀, X₁, X₂} : Set R3) ↔
          ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
            x = w₀ • X₀ + w₁ • X₁ + w₂ • X₂ := by
      intro X₀ X₁ X₂ x
      let S : Set R3 := {y | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        y = w₀ • X₀ + w₁ • X₁ + w₂ • X₂}
      have hSub : ({X₀, X₁, X₂} : Set R3) ⊆ S := by
        intro y hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_refl 0, le_refl 0, by ring, by simp⟩
        · exact ⟨0, 1, 0, le_refl 0, zero_le_one, le_refl 0, by ring, by simp⟩
        · exact ⟨0, 0, 1, le_refl 0, le_refl 0, zero_le_one, by ring, by simp⟩
      have hConvS : Convex ℝ S := by
        rintro y ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw, rfl⟩ z ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hu, rfl⟩ a b ha hb hab
        refine ⟨a * w₀ + b * u₀, a * w₁ + b * u₁, a * w₂ + b * u₂,
          by positivity, by positivity, by positivity,
          by linear_combination a * hw + b * hu + hab, ?_⟩
        module
      constructor
      · intro hx
        exact convexHull_min hSub hConvS hx
      · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw, rfl⟩
        have hX₀ : X₀ ∈ convexHull ℝ ({X₀, X₁, X₂} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hX₁ : X₁ ∈ convexHull ℝ ({X₀, X₁, X₂} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hX₂ : X₂ ∈ convexHull ℝ ({X₀, X₁, X₂} : Set R3) := subset_convexHull ℝ _ (by simp)
        by_cases h12 : w₁ + w₂ = 0
        · have hw1z : w₁ = 0 := by linarith
          have hw2z : w₂ = 0 := by linarith
          have hw01 : w₀ = 1 := by linarith
          rw [hw01, hw1z, hw2z]
          simpa using hX₀
        · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
          have h12_ne : w₁ + w₂ ≠ 0 := ne_of_gt h12_pos
          let p : R3 := (w₁ / (w₁ + w₂)) • X₁ + (w₂ / (w₁ + w₂)) • X₂
          have hp : p ∈ convexHull ℝ ({X₀, X₁, X₂} : Set R3) :=
            (convex_convexHull ℝ _) hX₁ hX₂ (div_nonneg hw₁ (le_of_lt h12_pos))
              (div_nonneg hw₂ (le_of_lt h12_pos)) (by field_simp [h12_ne])
          have hcomb : w₀ • X₀ + (w₁ + w₂) • p ∈ convexHull ℝ ({X₀, X₁, X₂} : Set R3) :=
            (convex_convexHull ℝ _) hX₀ hp hw₀ (le_of_lt h12_pos) (by linarith)
          have heq : w₀ • X₀ + (w₁ + w₂) • p = w₀ • X₀ + w₁ • X₁ + w₂ • X₂ := by
            dsimp only [p]
            rw [smul_add, smul_smul, smul_smul,
                mul_div_cancel₀ w₁ h12_ne, mul_div_cancel₀ w₂ h12_ne, add_assoc]
          exact heq ▸ hcomb
    have hRightGen : ∀ (A' B' C' : R3), ¬ Collinear ℝ ({A', B', C'} : Set R3) →
        ∀ Q ∈ openSegment ℝ B' C',
          ¬ Collinear ℝ ({A', Q, C'} : Set R3) ∧
          ¬ Collinear ℝ ({A', B', Q} : Set R3) ∧
          segment ℝ A' C' ∩ convexHull ℝ ({A', Q, C'} : Set R3) = segment ℝ A' C' ∧
          (segment ℝ A' C' ∪ segment ℝ A' Q ∪ segment ℝ Q C') ∩
            convexHull ℝ ({A', B', Q} : Set R3) = segment ℝ A' Q := by
      intro A' B' C' hNC Q hQ
      have hLI := (hNonColIff A' B' C').mp hNC
      rcases hQ with ⟨a, mu, ha_pos, hmu_pos, hamu, hQ_eq⟩
      have ha_eq : a = 1 - mu := by linarith
      rw [ha_eq] at hQ_eq ha_pos
      have hQ_sub : Q - A' = (1 - mu) • (B' - A') + mu • (C' - A') := by
        rw [← hQ_eq]
        module
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hNonColIff]
        intro c₁ c₂ hc
        have hc' : (c₁ * (1 - mu)) • (B' - A') + (c₁ * mu + c₂) • (C' - A') = 0 := by
          calc (c₁ * (1 - mu)) • (B' - A') + (c₁ * mu + c₂) • (C' - A')
              = c₁ • ((1 - mu) • (B' - A') + mu • (C' - A')) + c₂ • (C' - A') := by module
            _ = c₁ • (Q - A') + c₂ • (C' - A') := by rw [← hQ_sub]
            _ = 0 := hc
        obtain ⟨h1, h2⟩ := hLI _ _ hc'
        have hc1 : c₁ = 0 := by nlinarith
        exact ⟨hc1, by linarith⟩
      · rw [hNonColIff]
        intro c₁ c₂ hc
        have hc' : (c₁ + c₂ * (1 - mu)) • (B' - A') + (c₂ * mu) • (C' - A') = 0 := by
          calc (c₁ + c₂ * (1 - mu)) • (B' - A') + (c₂ * mu) • (C' - A')
              = c₁ • (B' - A') + c₂ • ((1 - mu) • (B' - A') + mu • (C' - A')) := by module
            _ = c₁ • (B' - A') + c₂ • (Q - A') := by rw [← hQ_sub]
            _ = 0 := hc
        obtain ⟨h1, h2⟩ := hLI _ _ hc'
        have hc2 : c₂ = 0 := by nlinarith
        exact ⟨by linarith, hc2⟩
      · exact Set.inter_eq_left.mpr (segment_subset_convexHull (by simp) (by simp))
      · apply Set.Subset.antisymm
        · rintro x ⟨hx_seg, hx_hull⟩
          obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hx_w⟩ :=
            (hConv3Iff A' B' Q x).mp hx_hull
          have hx_rel : x - A' = (w₁ + w₂ * (1 - mu)) • (B' - A') + (w₂ * mu) • (C' - A') := by
            have h1 : x - A' = w₁ • (B' - A') + w₂ • (Q - A') := by
              rw [hx_w]
              have hw0_eq : w₀ = 1 - w₁ - w₂ := by linarith
              rw [hw0_eq]
              module
            rw [h1, hQ_sub]
            module
          rcases hx_seg with (hxAC | hxAQ) | hxQC
          · rcases hxAC with ⟨s, t, hs, ht, hst, rfl⟩
            have hs_eq : s = 1 - t := by linarith
            have hrel2 : ((1 - t) • A' + t • C') - A' = t • (C' - A') := by module
            rw [hs_eq, hrel2] at hx_rel
            have hdiff : (w₁ + w₂ * (1 - mu)) • (B' - A') + (w₂ * mu - t) • (C' - A') = 0 := by
              calc (w₁ + w₂ * (1 - mu)) • (B' - A') + (w₂ * mu - t) • (C' - A')
                  = ((w₁ + w₂ * (1 - mu)) • (B' - A') + (w₂ * mu) • (C' - A')) - t • (C' - A') := by
                      module
                _ = 0 := sub_eq_zero.mpr hx_rel.symm
            obtain ⟨h1, h2⟩ := hLI _ _ hdiff
            have ht_0 : t = 0 := by nlinarith
            rw [hs_eq, ht_0]
            simpa using left_mem_segment ℝ A' Q
          · exact hxAQ
          · rcases hxQC with ⟨s, t, hs, ht, hst, rfl⟩
            have hs_eq : s = 1 - t := by linarith
            have hrel2 : ((1 - t) • Q + t • C') - A' =
                ((1 - t) * (1 - mu)) • (B' - A') + ((1 - t) * mu + t) • (C' - A') := by
              have hstep : ((1 - t) • Q + t • C') - A' = (1 - t) • (Q - A') + t • (C' - A') := by
                module
              rw [hstep, hQ_sub]
              module
            rw [hs_eq, hrel2] at hx_rel
            have hdiff : (w₁ + w₂ * (1 - mu) - (1 - t) * (1 - mu)) • (B' - A') +
                (w₂ * mu - ((1 - t) * mu + t)) • (C' - A') = 0 := by
              calc (w₁ + w₂ * (1 - mu) - (1 - t) * (1 - mu)) • (B' - A') +
                    (w₂ * mu - ((1 - t) * mu + t)) • (C' - A')
                  = ((w₁ + w₂ * (1 - mu)) • (B' - A') + (w₂ * mu) • (C' - A')) -
                      (((1 - t) * (1 - mu)) • (B' - A') + ((1 - t) * mu + t) • (C' - A')) := by
                      module
                _ = 0 := sub_eq_zero.mpr hx_rel.symm
            obtain ⟨_, h2⟩ := hLI _ _ hdiff
            have hw2_le1 : w₂ ≤ 1 := by linarith
            have ht_0 : t = 0 := by nlinarith
            rw [hs_eq, ht_0]
            simpa using right_mem_segment ℝ A' Q
        · intro x hx
          exact ⟨Or.inl (Or.inr hx), segment_subset_convexHull (by simp) (by simp) hx⟩
    refine ⟨?_, hRightGen A B C hNonCol, ?_⟩
    · intro M hM
      have hLI := (hNonColIff A B C).mp hNonCol
      rcases hM with ⟨a, lam, ha_pos, hlam_pos, halam, hM_eq⟩
      have ha_eq : a = 1 - lam := by linarith
      rw [ha_eq] at hM_eq ha_pos
      have hMA : M - A = lam • (C - A) := by
        rw [← hM_eq]
        module
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hNonColIff]
        intro c₁ c₂ hc
        rw [hMA, smul_smul] at hc
        obtain ⟨h1, h2⟩ := hLI c₁ (c₂ * lam) hc
        exact ⟨h1, by nlinarith⟩
      · have hSetEq : ({B, M, C} : Set R3) = {M, B, C} := by
          ext z; simp [or_left_comm]
        rw [hSetEq, hNonColIff]
        intro c₁ c₂ hc
        have hBM : B - M = (B - A) - lam • (C - A) := by
          rw [← hM_eq]; module
        have hCM : C - M = (1 - lam) • (C - A) := by
          rw [← hM_eq]; module
        have hc' : c₁ • (B - A) + (-c₁ * lam + c₂ * (1 - lam)) • (C - A) = 0 := by
          calc c₁ • (B - A) + (-c₁ * lam + c₂ * (1 - lam)) • (C - A)
              = c₁ • ((B - A) - lam • (C - A)) + c₂ • ((1 - lam) • (C - A)) := by module
            _ = c₁ • (B - M) + c₂ • (C - M) := by rw [← hBM, ← hCM]
            _ = 0 := hc
        obtain ⟨h1, h2⟩ := hLI _ _ hc'
        exact ⟨h1, by nlinarith⟩
      · apply Set.Subset.antisymm
        · rintro x ⟨hxAC, hxHull⟩
          obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hx_w⟩ :=
            (hConv3Iff A B M x).mp hxHull
          rcases hxAC with ⟨s, t, hs, ht, hst, rfl⟩
          have hs_eq : s = 1 - t := by linarith
          have hw0_eq : w₀ = 1 - w₁ - w₂ := by linarith
          have hdiff : (-w₁) • (B - A) + (t - w₂ * lam) • (C - A) = 0 := by
            calc (-w₁) • (B - A) + (t - w₂ * lam) • (C - A)
                = ((1 - t) • A + t • C) -
                    ((1 - w₁ - w₂) • A + w₁ • B + w₂ • ((1 - lam) • A + lam • C)) := by module
              _ = (s • A + t • C) - (w₀ • A + w₁ • B + w₂ • M) := by rw [hs_eq, hw0_eq, hM_eq]
              _ = 0 := sub_eq_zero.mpr hx_w
          obtain ⟨h1, _⟩ := hLI _ _ hdiff
          have hw1_0 : w₁ = 0 := by linarith
          refine ⟨w₀, w₂, hw₀, hw₂, by linarith, ?_⟩
          rw [hx_w, hw1_0, zero_smul, add_zero]
        · intro x hx
          have hM_in_AC : M ∈ segment ℝ A C :=
            openSegment_subset_segment ℝ A C ⟨1 - lam, lam, ha_pos, hlam_pos, by ring, hM_eq⟩
          have hAM_sub : segment ℝ A M ⊆ segment ℝ A C :=
            (convex_segment A C).segment_subset (left_mem_segment ℝ A C) hM_in_AC
          exact ⟨hAM_sub hx, segment_subset_convexHull (by simp) (by simp) hx⟩
      · apply Set.Subset.antisymm
        · rintro x ⟨hx_seg, hxHull⟩
          rcases hx_seg with hxAB | hxBC
          · obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hx_w⟩ :=
              (hConv3Iff B M C x).mp hxHull
            rcases hxAB with ⟨s, t, hs, ht, hst, rfl⟩
            have hs_eq : s = 1 - t := by linarith
            have hw0_eq : w₀ = 1 - w₁ - w₂ := by linarith
            have hdiff : (t - (1 - w₁ - w₂)) • (B - A) + (-(w₁ * lam + w₂)) • (C - A) = 0 := by
              calc (t - (1 - w₁ - w₂)) • (B - A) + (-(w₁ * lam + w₂)) • (C - A)
                  = ((1 - t) • A + t • B) -
                      ((1 - w₁ - w₂) • B + w₁ • ((1 - lam) • A + lam • C) + w₂ • C) := by module
                _ = (s • A + t • B) - (w₀ • B + w₁ • M + w₂ • C) := by rw [hs_eq, hw0_eq, hM_eq]
                _ = 0 := sub_eq_zero.mpr hx_w
            obtain ⟨_, h2⟩ := hLI _ _ hdiff
            have hw1_0 : w₁ = 0 := by nlinarith
            have hw2_0 : w₂ = 0 := by nlinarith
            have hw0_1 : w₀ = 1 := by linarith
            rw [hx_w, hw0_1, hw1_0, hw2_0]
            simpa using left_mem_segment ℝ B C
          · exact hxBC
        · intro x hx
          exact ⟨Or.inr hx, segment_subset_convexHull (by simp) (by simp) hx⟩
    · intro P hP
      have hSetCBA : ({C, B, A} : Set R3) = {A, B, C} := by
        ext z; simp [or_comm, or_left_comm]
      have hNC_CBA : ¬ Collinear ℝ ({C, B, A} : Set R3) := hSetCBA ▸ hNonCol
      have hP_BA : P ∈ openSegment ℝ B A := openSegment_symm ℝ A B ▸ hP
      obtain ⟨h1, h2, h3, h4⟩ := hRightGen C B A hNC_CBA P hP_BA
      have hCPA : ({C, P, A} : Set R3) = {A, P, C} := by ext z; simp [or_comm, or_left_comm]
      have hCBP : ({C, B, P} : Set R3) = {P, B, C} := by ext z; simp [or_comm, or_left_comm]
      refine ⟨hCPA ▸ h1, hCBP ▸ h2, ?_, ?_⟩
      · rw [← hCPA, segment_symm ℝ A C]
        exact h3
      · have hUnionEq : segment ℝ A C ∪ segment ℝ A P ∪ segment ℝ P C =
            segment ℝ C A ∪ segment ℝ C P ∪ segment ℝ P A := by
          rw [segment_symm ℝ A C, segment_symm ℝ P C, segment_symm ℝ A P]
          ext z; simp [or_comm, or_left_comm, or_assoc]
        rw [hUnionEq, ← hCBP, segment_symm ℝ P C]
        exact h4
  classical
  have hConvCube : Convex ℝ (closedCube3 R) := by
    intro x hx y hy a b ha hb hab i
    have hx_i : |x i| ≤ R := hx i
    have hy_i : |y i| ≤ R := hy i
    have heval : (a • x + b • y) i = a * x i + b * y i := by simp
    rw [heval]
    calc |a * x i + b * y i|
        ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * R + b * R :=
          add_le_add (mul_le_mul_of_nonneg_left hx_i ha) (mul_le_mul_of_nonneg_left hy_i hb)
      _ = R := by linear_combination R * hab
  let strictlySplitsTri (p : R3 × ℝ) (A B C : R3) : Prop :=
    (∃ v ∈ ({A, B, C} : Set R3), inner ℝ p.1 v < p.2) ∧
    (∃ w ∈ ({A, B, C} : Set R3), p.2 < inner ℝ p.1 w)
  let splitCount (A B C : R3) : ℕ :=
    planes.countP (fun p => decide (strictlySplitsTri p A B C))
  let ValidExpand (L₁ : List R3) (A B C : R3) (L₂ : List R3) : Prop :=
    IsSimplePoly (L₁ ++ [A, C] ++ L₂) ∧
    plPolyImage (L₁ ++ [A, C] ++ L₂) ⊆ closedCube3 R ∧
    B ∈ closedCube3 R ∧
    ¬ Collinear ℝ ({A, B, C} : Set R3) ∧
    plPolyImage (L₁ ++ [A, C] ++ L₂) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C
  let GoalPush (L₁ : List R3) (A B C : R3) (L₂ : List R3) : Prop :=
    Relation.EqvGen PLDeltaStep
      ((subdivPoly planes (L₁ ++ [A, C] ++ L₂)).map F)
      ((subdivPoly planes (L₁ ++ [A, B, C] ++ L₂)).map F)
  have hConvHalfLe : ∀ p : R3 × ℝ, Convex ℝ {x : R3 | inner ℝ p.1 x ≤ p.2} := by
    intro p x hx y hy a b ha hb hab
    change inner ℝ p.1 (a • x + b • y) ≤ p.2
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = p.2 := by linear_combination p.2 * hab
  have hConvHalfGe : ∀ p : R3 × ℝ, Convex ℝ {x : R3 | p.2 ≤ inner ℝ p.1 x} := by
    intro p x hx y hy a b ha hb hab
    change p.2 ≤ inner ℝ p.1 (a • x + b • y)
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc p.2 = a * p.2 + b * p.2 := by linear_combination -p.2 * hab
      _ ≤ a * inner ℝ p.1 x + b * inner ℝ p.1 y :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have hTriSub : ∀ {X₀ X₁ X₂ : R3} {S : Set R3},
      X₀ ∈ S → X₁ ∈ S → X₂ ∈ S → ({X₀, X₁, X₂} : Set R3) ⊆ S := by
    rintro X₀ X₁ X₂ S h0 h1 h2 z (rfl | rfl | rfl)
    · exact h0
    · exact h1
    · exact h2
  have hNotSplitOneSided : ∀ (p : R3 × ℝ) (A B C : R3),
      ¬ strictlySplitsTri p A B C →
      (∀ x ∈ convexHull ℝ ({A, B, C} : Set R3), inner ℝ p.1 x ≤ p.2) ∨
      (∀ x ∈ convexHull ℝ ({A, B, C} : Set R3), p.2 ≤ inner ℝ p.1 x) := by
    intro p A B C hNot
    have hVerts : (∀ v ∈ ({A, B, C} : Set R3), inner ℝ p.1 v ≤ p.2) ∨
        (∀ v ∈ ({A, B, C} : Set R3), p.2 ≤ inner ℝ p.1 v) := by
      by_contra hBoth
      push Not at hBoth
      rcases hBoth with ⟨⟨w, hw, hpw⟩, ⟨v, hv, hvp⟩⟩
      exact hNot ⟨⟨v, hv, hvp⟩, ⟨w, hw, hpw⟩⟩
    rcases hVerts with hLe | hGe
    · exact Or.inl (convexHull_min hLe (hConvHalfLe p))
    · exact Or.inr (convexHull_min hGe (hConvHalfGe p))
  have hValidProps : ∀ (L₁ : List R3) (A B C : R3) (L₂ : List R3),
      ValidExpand L₁ A B C L₂ →
      convexHull ℝ ({A, B, C} : Set R3) ⊆ closedCube3 R ∧
      IsSimplePoly (L₁ ++ [A, B, C] ++ L₂) ∧
      segment ℝ A B ⊆ plPolyImage (L₁ ++ [A, B, C] ++ L₂) ∧
      segment ℝ B C ⊆ plPolyImage (L₁ ++ [A, B, C] ++ L₂) ∧
      plPolyImage (L₁ ++ [A, B, C] ++ L₂) ⊆
        plPolyImage (L₁ ++ [A, C] ++ L₂) ∪ segment ℝ A B ∪ segment ℝ B C ∧
      plPolyImage (L₁ ++ [A, B, C] ++ L₂) ⊆ closedCube3 R ∧
      plPolyImage (L₁ ++ [A, B, C] ++ L₂) ∩ convexHull ℝ ({A, B, C} : Set R3) =
        segment ℝ A B ∪ segment ℝ B C := by
    rintro L₁ A B C L₂ ⟨hS₁, hInU₁, hB_in, hNC, hEmpty⟩
    have hA_in : A ∈ closedCube3 R := hInU₁ (hs2.1 _ A (by simp))
    have hC_in : C ∈ closedCube3 R := hInU₁ (hs2.1 _ C (by simp))
    have hHull_in : convexHull ℝ ({A, B, C} : Set R3) ⊆ closedCube3 R :=
      convexHull_min (by rintro z (rfl | rfl | rfl) <;> assumption) hConvCube
    obtain ⟨hS₂, hAB_sub, hBC_sub, hU₂_union, hU₂_hull⟩ := hs2.2.2 L₁ A B C L₂ hS₁ hNC hEmpty
    have hInU₂ : plPolyImage (L₁ ++ [A, B, C] ++ L₂) ⊆ closedCube3 R := by
      intro x hx
      rcases hU₂_union hx with (hx1 | hxAB) | hxBC
      · exact hInU₁ hx1
      · exact hHull_in (segment_subset_convexHull (by simp) (by simp) hxAB)
      · exact hHull_in (segment_subset_convexHull (by simp) (by simp) hxBC)
    exact ⟨hHull_in, hS₂, hAB_sub, hBC_sub, hU₂_union, hInU₂, hU₂_hull⟩
  have hBaseUnsplit : ∀ (L₁ : List R3) (A B C : R3) (L₂ : List R3),
      ValidExpand L₁ A B C L₂ →
      (∀ p ∈ planes, ¬ strictlySplitsTri p A B C) →
      GoalPush L₁ A B C L₂ := by
    intro L₁ A B C L₂ hVal hNoSplit
    obtain ⟨hHull_in, hS₂, _, _, _, hInU₂, _⟩ := hValidProps L₁ A B C L₂ hVal
    rcases hVal with ⟨hS₁, hInU₁, _, hNC, hEmpty⟩
    have hNoSeg : ∀ X ∈ ({A, B, C} : Set R3), ∀ Y ∈ ({A, B, C} : Set R3),
        ∀ p ∈ planes, ¬ strictSplitsSeg p X Y := by
      intro X hX Y hY p hp hsp
      rcases hsp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hNoSplit p hp ⟨⟨X, hX, h1⟩, ⟨Y, hY, h2⟩⟩
      · exact hNoSplit p hp ⟨⟨Y, hY, h1⟩, ⟨X, hX, h2⟩⟩
    obtain ⟨pref, suf, hSubU₁, hSubU₂⟩ := hs1.2 L₁ A B C L₂
      (hNoSeg A (by simp) C (by simp))
      (hNoSeg A (by simp) B (by simp))
      (hNoSeg B (by simp) C (by simp))
    have hOneSided : ∀ p ∈ planes,
        (∀ x ∈ convexHull ℝ ({A, B, C} : Set R3), inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ convexHull ℝ ({A, B, C} : Set R3), p.2 ≤ inner ℝ p.1 x) :=
      fun p hp => hNotSplitOneSided p A B C (hNoSplit p hp)
    obtain ⟨A_Δ, hDet, hEq⟩ :=
      hPlanes (convexHull ℝ ({A, B, C} : Set R3)) hHull_in (convex_convexHull ℝ _) hOneSided
    have hFA : F A = A_Δ A := hEq (subset_convexHull ℝ _ (by simp))
    have hFB : F B = A_Δ B := hEq (subset_convexHull ℝ _ (by simp))
    have hFC : F C = A_Δ C := hEq (subset_convexHull ℝ _ (by simp))
    have hLinInj : Function.Injective A_Δ.linear := by
      rw [← LinearMap.ker_eq_bot]
      by_contra hKerNe
      have hDet0 : LinearMap.det A_Δ.linear = 0 :=
        LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hKerNe
      linarith
    have hNC_F : ¬ Collinear ℝ ({F A, F B, F C} : Set R3) := by
      rw [hNonColIff]
      intro c₁ c₂ hc
      have hFB_FA : F B - F A = A_Δ.linear (B - A) := by
        rw [hFA, hFB]
        exact (AffineMap.linear_apply_vsub A_Δ B A).symm
      have hFC_FA : F C - F A = A_Δ.linear (C - A) := by
        rw [hFA, hFC]
        exact (AffineMap.linear_apply_vsub A_Δ C A).symm
      rw [hFB_FA, hFC_FA, ← map_smul, ← map_smul, ← map_add] at hc
      have h0 : c₁ • (B - A) + c₂ • (C - A) = 0 := hLinInj (hc.trans (map_zero A_Δ.linear).symm)
      exact (hNonColIff A B C).mp hNC c₁ c₂ h0
    obtain ⟨hSimpFU₁, hImgFU₁⟩ := hSubImg (L₁ ++ [A, C] ++ L₂) hS₁ hInU₁
    obtain ⟨hSimpFU₂, _⟩ := hSubImg (L₁ ++ [A, B, C] ++ L₂) hS₂ hInU₂
    have hHullF : convexHull ℝ ({F A, F B, F C} : Set R3) =
        F '' convexHull ℝ ({A, B, C} : Set R3) := by
      have hSetImg : A_Δ '' ({A, B, C} : Set R3) = {F A, F B, F C} := by
        simp [Set.image_insert_eq, hFA, hFB, hFC]
      rw [← hSetImg, ← AffineMap.image_convexHull, ← Set.EqOn.image_eq hEq]
    have hSegF : F '' segment ℝ A C = segment ℝ (F A) (F C) := by
      have hEqSeg : Set.EqOn F A_Δ (segment ℝ A C) :=
        hEq.mono (segment_subset_convexHull (by simp) (by simp))
      rw [Set.EqOn.image_eq hEqSeg, image_segment ℝ A_Δ A C, hFA, hFC]
    have hEmptyF : plPolyImage ((subdivPoly planes (L₁ ++ [A, C] ++ L₂)).map F) ∩
        convexHull ℝ ({F A, F B, F C} : Set R3) = segment ℝ (F A) (F C) := by
      rw [hImgFU₁, hHullF, ← Set.InjOn.image_inter hInj hInU₁ hHull_in, hEmpty, hSegF]
    have hMapU₁ : (subdivPoly planes (L₁ ++ [A, C] ++ L₂)).map F =
        pref.map F ++ [F A, F C] ++ suf.map F := by
      rw [hSubU₁]
      simp [List.map_append]
    have hMapU₂ : (subdivPoly planes (L₁ ++ [A, B, C] ++ L₂)).map F =
        pref.map F ++ [F A, F B, F C] ++ suf.map F := by
      rw [hSubU₂]
      simp [List.map_append]
    exact Relation.EqvGen.rel _ _
      ⟨hSimpFU₁, hSimpFU₂, Or.inr (Or.inr (Or.inl ⟨pref.map F, F A, F B, F C, suf.map F,
        hMapU₁, hMapU₂, hNC_F, hEmptyF⟩))⟩
  have hCountMono : ∀ (L : List (R3 × ℝ)) (P₁ P₂ : (R3 × ℝ) → Bool),
      (∀ q ∈ L, P₁ q = true → P₂ q = true) → L.countP P₁ ≤ L.countP P₂ := by
    intro L P₁ P₂ hImp
    induction L with
    | nil => simp
    | cons q rest ih =>
      have hrest : rest.countP P₁ ≤ rest.countP P₂ :=
        ih (fun x hx => hImp x (List.mem_cons_of_mem q hx))
      have hq := hImp q List.mem_cons_self
      simp only [List.countP_cons]
      cases h1 : P₁ q <;> cases h2 : P₂ q
      · simp; exact hrest
      · simp; omega
      · exfalso; exact Bool.false_ne_true (h2.symm.trans (hq h1))
      · simp; omega
  have hCountStrict : ∀ (L : List (R3 × ℝ)) (P₁ P₂ : (R3 × ℝ) → Bool),
      (∀ q ∈ L, P₁ q = true → P₂ q = true) →
      (∃ p ∈ L, P₁ p = false ∧ P₂ p = true) →
      L.countP P₁ < L.countP P₂ := by
    intro L P₁ P₂ hImp hWit
    induction L with
    | nil =>
      rcases hWit with ⟨_, hp, _⟩
      cases hp
    | cons q rest ih =>
      rcases hWit with ⟨p, hp_mem, hp1, hp2⟩
      simp only [List.countP_cons]
      rcases List.mem_cons.mp hp_mem with rfl | hp_rest
      · have hrest : rest.countP P₁ ≤ rest.countP P₂ :=
          hCountMono rest P₁ P₂ (fun x hx => hImp x (List.mem_cons_of_mem p hx))
        rw [hp1, hp2]
        simp
        omega
      · have hrest : rest.countP P₁ < rest.countP P₂ :=
          ih (fun x hx => hImp x (List.mem_cons_of_mem q hx)) ⟨p, hp_rest, hp1, hp2⟩
        have hq := hImp q List.mem_cons_self
        cases h1 : P₁ q <;> cases h2 : P₂ q
        · simp; exact hrest
        · simp; omega
        · exfalso; exact Bool.false_ne_true (h2.symm.trans (hq h1))
        · simp; omega
  have hSubTriSplitsImp : ∀ (A B C A' B' C' : R3),
      ({A', B', C'} : Set R3) ⊆ convexHull ℝ ({A, B, C} : Set R3) →
      ∀ q : R3 × ℝ, strictlySplitsTri q A' B' C' → strictlySplitsTri q A B C := by
    intro A B C A' B' C' hSub q hSp'
    by_contra hNotSp
    rcases hSp' with ⟨⟨v, hv, hlt⟩, ⟨w, hw, hgt⟩⟩
    rcases hNotSp' : hNotSplitOneSided q A B C hNotSp with hLe | hGe
    · have := hLe w (hSub hw)
      linarith
    · have := hGe v (hSub hv)
      linarith
  have hSplitCountSubLe : ∀ (A B C A' B' C' : R3),
      ({A', B', C'} : Set R3) ⊆ convexHull ℝ ({A, B, C} : Set R3) →
      splitCount A' B' C' ≤ splitCount A B C := by
    intro A B C A' B' C' hSub
    apply hCountMono
    intro q _ h1
    rw [decide_eq_true_eq] at h1 ⊢
    exact hSubTriSplitsImp A B C A' B' C' hSub q h1
  have hSplitCountSubLt : ∀ (A B C A' B' C' : R3),
      ({A', B', C'} : Set R3) ⊆ convexHull ℝ ({A, B, C} : Set R3) →
      ∀ p ∈ planes, strictlySplitsTri p A B C → ¬ strictlySplitsTri p A' B' C' →
      splitCount A' B' C' < splitCount A B C := by
    intro A B C A' B' C' hSub p hp hSp hNotSp'
    apply hCountStrict
    · intro q _ h1
      rw [decide_eq_true_eq] at h1 ⊢
      exact hSubTriSplitsImp A B C A' B' C' hSub q h1
    · exact ⟨p, hp, decide_eq_false hNotSp', decide_eq_true hSp⟩
  have hCombBase : ∀ (L₁ : List R3) (A B C : R3) (L₂ : List R3),
      ValidExpand L₁ A B C L₂ →
      ∀ p ∈ planes, strictSplitsSeg p A C →
      let t₀ : ℝ := (p.2 - inner ℝ p.1 A) / (inner ℝ p.1 C - inner ℝ p.1 A)
      let M : R3 := (1 - t₀) • A + t₀ • C
      (ValidExpand L₁ A B M (C :: L₂) → GoalPush L₁ A B M (C :: L₂)) →
      (ValidExpand (L₁ ++ [A]) B M C L₂ → GoalPush (L₁ ++ [A]) B M C L₂) →
      GoalPush L₁ A B C L₂ := by
    intro L₁ A B C L₂ hVal p hp hSpAC
    dsimp only
    let t₀ : ℝ := (p.2 - inner ℝ p.1 A) / (inner ℝ p.1 C - inner ℝ p.1 A)
    let M : R3 := (1 - t₀) • A + t₀ • C
    intro hPush1 hPush2
    obtain ⟨hM_open, _, hSubEq⟩ := hs1.1 p hp A C hSpAC
    change M ∈ openSegment ℝ A C at hM_open
    change ∀ L₁' L₂', subdivPoly planes (L₁' ++ [A, C] ++ L₂') =
      subdivPoly planes (L₁' ++ [A, M, C] ++ L₂') at hSubEq
    obtain ⟨hHull_in, hS_U₂, _, _, _, hIn_U₂, hU₂_hull⟩ := hValidProps L₁ A B C L₂ hVal
    rcases hVal with ⟨hS_U₁, hIn_U₁, hB_in, hNC, hEmpty⟩
    obtain ⟨hNC_ABM, hNC_BMC, hInt_ABM, hInt_BMC⟩ := (hs3 A B C hNC).1 M hM_open
    obtain ⟨hS_UM, hImg_UM⟩ := hs2.2.1 L₁ A M C L₂ hS_U₁ hM_open
    have hM_in_hull : M ∈ convexHull ℝ ({A, B, C} : Set R3) :=
      segment_subset_convexHull (by simp) (by simp) (openSegment_subset_segment ℝ A C hM_open)
    have hHull_ABM_sub : convexHull ℝ ({A, B, M} : Set R3) ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
      convexHull_min
        (hTriSub (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hM_in_hull)
        (convex_convexHull ℝ _)
    have hHull_BMC_sub : convexHull ℝ ({B, M, C} : Set R3) ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
      convexHull_min
        (hTriSub (subset_convexHull ℝ _ (by simp)) hM_in_hull (subset_convexHull ℝ _ (by simp)))
        (convex_convexHull ℝ _)
    have hList1 : L₁ ++ [A, M] ++ (C :: L₂) = L₁ ++ [A, M, C] ++ L₂ := by simp
    have hList2 : L₁ ++ [A, B, M] ++ (C :: L₂) = (L₁ ++ [A]) ++ [B, M, C] ++ L₂ := by simp
    have hList3 : (L₁ ++ [A]) ++ [B, C] ++ L₂ = L₁ ++ [A, B, C] ++ L₂ := by simp
    have hVal1 : ValidExpand L₁ A B M (C :: L₂) := by
      refine ⟨hList1 ▸ hS_UM, ?_, hB_in, hNC_ABM, ?_⟩
      · rw [hList1, hImg_UM]; exact hIn_U₁
      · rw [hList1, hImg_UM]
        have hInt : plPolyImage (L₁ ++ [A, C] ++ L₂) ∩ convexHull ℝ ({A, B, M} : Set R3) =
            (plPolyImage (L₁ ++ [A, C] ++ L₂) ∩ convexHull ℝ ({A, B, C} : Set R3)) ∩
              convexHull ℝ ({A, B, M} : Set R3) := by
          rw [Set.inter_assoc, Set.inter_eq_right.mpr hHull_ABM_sub]
        rw [hInt, hEmpty, hInt_ABM]
    have hVal2 : ValidExpand (L₁ ++ [A]) B M C L₂ := by
      refine ⟨hList3 ▸ hS_U₂, hList3 ▸ hIn_U₂, hHull_in hM_in_hull, hNC_BMC, ?_⟩
      rw [hList3]
      have hInt : plPolyImage (L₁ ++ [A, B, C] ++ L₂) ∩ convexHull ℝ ({B, M, C} : Set R3) =
          (plPolyImage (L₁ ++ [A, B, C] ++ L₂) ∩ convexHull ℝ ({A, B, C} : Set R3)) ∩
            convexHull ℝ ({B, M, C} : Set R3) := by
        rw [Set.inter_assoc, Set.inter_eq_right.mpr hHull_BMC_sub]
      rw [hInt, hU₂_hull, hInt_BMC]
    have hG1 : GoalPush L₁ A B M (C :: L₂) := hPush1 hVal1
    have hG2 : GoalPush (L₁ ++ [A]) B M C L₂ := hPush2 hVal2
    dsimp only [GoalPush] at hG1 hG2 ⊢
    rw [hList1, ← hSubEq L₁ L₂] at hG1
    rw [hList2] at hG1
    rw [hList3] at hG2
    exact Relation.EqvGen.trans _ _ _ hG1 (Relation.EqvGen.symm _ _ hG2)
  have hCombRight : ∀ (L₁ : List R3) (A B C : R3) (L₂ : List R3),
      ValidExpand L₁ A B C L₂ →
      ∀ p ∈ planes, strictSplitsSeg p B C →
      let t₀ : ℝ := (p.2 - inner ℝ p.1 B) / (inner ℝ p.1 C - inner ℝ p.1 B)
      let Q : R3 := (1 - t₀) • B + t₀ • C
      (ValidExpand L₁ A Q C L₂ → GoalPush L₁ A Q C L₂) →
      (ValidExpand L₁ A B Q (C :: L₂) → GoalPush L₁ A B Q (C :: L₂)) →
      GoalPush L₁ A B C L₂ := by
    intro L₁ A B C L₂ hVal p hp hSpBC
    dsimp only
    let t₀ : ℝ := (p.2 - inner ℝ p.1 B) / (inner ℝ p.1 C - inner ℝ p.1 B)
    let Q : R3 := (1 - t₀) • B + t₀ • C
    intro hPush1 hPush2
    obtain ⟨hQ_open, _, hSubEq⟩ := hs1.1 p hp B C hSpBC
    change Q ∈ openSegment ℝ B C at hQ_open
    change ∀ L₁' L₂', subdivPoly planes (L₁' ++ [B, C] ++ L₂') =
      subdivPoly planes (L₁' ++ [B, Q, C] ++ L₂') at hSubEq
    obtain ⟨hHull_in, _, _, _, _, _, _⟩ := hValidProps L₁ A B C L₂ hVal
    rcases hVal with ⟨hS_U₁, hIn_U₁, hB_in, hNC, hEmpty⟩
    obtain ⟨hNC_AQC, hNC_ABQ, hInt_AQC, hInt_ABQ⟩ := (hs3 A B C hNC).2.1 Q hQ_open
    have hQ_in_hull : Q ∈ convexHull ℝ ({A, B, C} : Set R3) :=
      segment_subset_convexHull (by simp) (by simp) (openSegment_subset_segment ℝ B C hQ_open)
    have hHull_AQC_sub : convexHull ℝ ({A, Q, C} : Set R3) ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
      convexHull_min
        (hTriSub (subset_convexHull ℝ _ (by simp)) hQ_in_hull (subset_convexHull ℝ _ (by simp)))
        (convex_convexHull ℝ _)
    have hHull_ABQ_sub : convexHull ℝ ({A, B, Q} : Set R3) ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
      convexHull_min
        (hTriSub (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hQ_in_hull)
        (convex_convexHull ℝ _)
    have hVal1 : ValidExpand L₁ A Q C L₂ := by
      refine ⟨hS_U₁, hIn_U₁, hHull_in hQ_in_hull, hNC_AQC, ?_⟩
      have hInt : plPolyImage (L₁ ++ [A, C] ++ L₂) ∩ convexHull ℝ ({A, Q, C} : Set R3) =
          (plPolyImage (L₁ ++ [A, C] ++ L₂) ∩ convexHull ℝ ({A, B, C} : Set R3)) ∩
            convexHull ℝ ({A, Q, C} : Set R3) := by
        rw [Set.inter_assoc, Set.inter_eq_right.mpr hHull_AQC_sub]
      rw [hInt, hEmpty, hInt_AQC]
    obtain ⟨_, hS_UQ, hAQ_sub, _, hUQ_union, hIn_UQ, _⟩ := hValidProps L₁ A Q C L₂ hVal1
    have hList1 : L₁ ++ [A, Q] ++ (C :: L₂) = L₁ ++ [A, Q, C] ++ L₂ := by simp
    have hList2 : L₁ ++ [A, B, Q] ++ (C :: L₂) = (L₁ ++ [A]) ++ [B, Q, C] ++ L₂ := by simp
    have hList3 : (L₁ ++ [A]) ++ [B, C] ++ L₂ = L₁ ++ [A, B, C] ++ L₂ := by simp
    have hVal2 : ValidExpand L₁ A B Q (C :: L₂) := by
      refine ⟨hList1 ▸ hS_UQ, hList1 ▸ hIn_UQ, hB_in, hNC_ABQ, ?_⟩
      rw [hList1]
      apply Set.Subset.antisymm
      · rintro x ⟨hxUQ, hxABQ⟩
        rw [← hInt_ABQ]
        refine ⟨?_, hxABQ⟩
        rcases hUQ_union hxUQ with (hxU₁ | hxAQ) | hxQC
        · left; left
          rw [← hEmpty]
          exact ⟨hxU₁, hHull_ABQ_sub hxABQ⟩
        · exact Or.inl (Or.inr hxAQ)
        · exact Or.inr hxQC
      · intro x hxAQ
        exact ⟨hAQ_sub hxAQ, segment_subset_convexHull (by simp) (by simp) hxAQ⟩
    have hG1 : GoalPush L₁ A Q C L₂ := hPush1 hVal1
    have hG2 : GoalPush L₁ A B Q (C :: L₂) := hPush2 hVal2
    dsimp only [GoalPush] at hG1 hG2 ⊢
    rw [hList1] at hG2
    rw [hList2, ← hSubEq (L₁ ++ [A]) L₂, hList3] at hG2
    exact Relation.EqvGen.trans _ _ _ hG1 hG2
  have hCombLeft : ∀ (L₁ : List R3) (A B C : R3) (L₂ : List R3),
      ValidExpand L₁ A B C L₂ →
      ∀ p ∈ planes, strictSplitsSeg p A B →
      let t₀ : ℝ := (p.2 - inner ℝ p.1 A) / (inner ℝ p.1 B - inner ℝ p.1 A)
      let P : R3 := (1 - t₀) • A + t₀ • B
      (ValidExpand L₁ A P C L₂ → GoalPush L₁ A P C L₂) →
      (ValidExpand (L₁ ++ [A]) P B C L₂ → GoalPush (L₁ ++ [A]) P B C L₂) →
      GoalPush L₁ A B C L₂ := by
    intro L₁ A B C L₂ hVal p hp hSpAB
    dsimp only
    let t₀ : ℝ := (p.2 - inner ℝ p.1 A) / (inner ℝ p.1 B - inner ℝ p.1 A)
    let P : R3 := (1 - t₀) • A + t₀ • B
    intro hPush1 hPush2
    obtain ⟨hP_open, _, hSubEq⟩ := hs1.1 p hp A B hSpAB
    change P ∈ openSegment ℝ A B at hP_open
    change ∀ L₁' L₂', subdivPoly planes (L₁' ++ [A, B] ++ L₂') =
      subdivPoly planes (L₁' ++ [A, P, B] ++ L₂') at hSubEq
    obtain ⟨hHull_in, _, _, _, _, _, _⟩ := hValidProps L₁ A B C L₂ hVal
    rcases hVal with ⟨hS_U₁, hIn_U₁, hB_in, hNC, hEmpty⟩
    obtain ⟨hNC_APC, hNC_PBC, hInt_APC, hInt_PBC⟩ := (hs3 A B C hNC).2.2 P hP_open
    have hP_in_hull : P ∈ convexHull ℝ ({A, B, C} : Set R3) :=
      segment_subset_convexHull (by simp) (by simp) (openSegment_subset_segment ℝ A B hP_open)
    have hHull_APC_sub : convexHull ℝ ({A, P, C} : Set R3) ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
      convexHull_min
        (hTriSub (subset_convexHull ℝ _ (by simp)) hP_in_hull (subset_convexHull ℝ _ (by simp)))
        (convex_convexHull ℝ _)
    have hHull_PBC_sub : convexHull ℝ ({P, B, C} : Set R3) ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
      convexHull_min
        (hTriSub hP_in_hull (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)))
        (convex_convexHull ℝ _)
    have hVal1 : ValidExpand L₁ A P C L₂ := by
      refine ⟨hS_U₁, hIn_U₁, hHull_in hP_in_hull, hNC_APC, ?_⟩
      have hInt : plPolyImage (L₁ ++ [A, C] ++ L₂) ∩ convexHull ℝ ({A, P, C} : Set R3) =
          (plPolyImage (L₁ ++ [A, C] ++ L₂) ∩ convexHull ℝ ({A, B, C} : Set R3)) ∩
            convexHull ℝ ({A, P, C} : Set R3) := by
        rw [Set.inter_assoc, Set.inter_eq_right.mpr hHull_APC_sub]
      rw [hInt, hEmpty, hInt_APC]
    obtain ⟨_, hS_UP, _, hPC_sub, hUP_union, hIn_UP, _⟩ := hValidProps L₁ A P C L₂ hVal1
    have hList1 : (L₁ ++ [A]) ++ [P, C] ++ L₂ = L₁ ++ [A, P, C] ++ L₂ := by simp
    have hList2 : (L₁ ++ [A]) ++ [P, B, C] ++ L₂ = L₁ ++ [A, P, B] ++ (C :: L₂) := by simp
    have hList3 : L₁ ++ [A, B] ++ (C :: L₂) = L₁ ++ [A, B, C] ++ L₂ := by simp
    have hVal2 : ValidExpand (L₁ ++ [A]) P B C L₂ := by
      refine ⟨hList1 ▸ hS_UP, hList1 ▸ hIn_UP, hB_in, hNC_PBC, ?_⟩
      rw [hList1]
      apply Set.Subset.antisymm
      · rintro x ⟨hxUP, hxPBC⟩
        rw [← hInt_PBC]
        refine ⟨?_, hxPBC⟩
        rcases hUP_union hxUP with (hxU₁ | hxAP) | hxPC
        · left; left
          rw [← hEmpty]
          exact ⟨hxU₁, hHull_PBC_sub hxPBC⟩
        · exact Or.inl (Or.inr hxAP)
        · exact Or.inr hxPC
      · intro x hxPC
        exact ⟨hPC_sub hxPC, segment_subset_convexHull (by simp) (by simp) hxPC⟩
    have hG1 : GoalPush L₁ A P C L₂ := hPush1 hVal1
    have hG2 : GoalPush (L₁ ++ [A]) P B C L₂ := hPush2 hVal2
    dsimp only [GoalPush] at hG1 hG2 ⊢
    rw [hList1] at hG2
    rw [hList2, ← hSubEq L₁ (C :: L₂), hList3] at hG2
    exact Relation.EqvGen.trans _ _ _ hG1 hG2
  have hMainInd : ∀ (m : ℕ), ∀ (L₁ : List R3) (A B C : R3) (L₂ : List R3),
      splitCount A B C = m → ValidExpand L₁ A B C L₂ → GoalPush L₁ A B C L₂ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have ih_lt : ∀ (L₁' : List R3) (A' B' C' : R3) (L₂' : List R3),
          splitCount A' B' C' < m → ValidExpand L₁' A' B' C' L₂' → GoalPush L₁' A' B' C' L₂' :=
        fun L₁' A' B' C' L₂' hlt hV => ih (splitCount A' B' C') hlt L₁' A' B' C' L₂' rfl hV
      have hZeroVert : ∀ p ∈ planes, ∀ (L₁' : List R3) (A' B' C' : R3) (L₂' : List R3),
          ValidExpand L₁' A' B' C' L₂' →
          splitCount A' B' C' ≤ m →
          strictlySplitsTri p A' B' C' →
          (inner ℝ p.1 A' = p.2 ∨ inner ℝ p.1 B' = p.2 ∨ inner ℝ p.1 C' = p.2) →
          GoalPush L₁' A' B' C' L₂' := by
        intro p hp L₁' A' B' C' L₂' hVal' hLe_m hSp' hZero
        rcases hZero with hZA | hZB | hZC
        · have hSpBC : strictSplitsSeg p B' C' := by
            rcases hSp' with ⟨⟨v, hv, hlt⟩, ⟨w, hw, hgt⟩⟩
            rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
            all_goals try linarith
            · exact Or.inl ⟨hlt, hgt⟩
            · exact Or.inr ⟨hlt, hgt⟩
          obtain ⟨hQ_open, hZQ, _⟩ := hs1.1 p hp B' C' hSpBC
          let t₀ : ℝ := (p.2 - inner ℝ p.1 B') / (inner ℝ p.1 C' - inner ℝ p.1 B')
          let Q' : R3 := (1 - t₀) • B' + t₀ • C'
          change Q' ∈ openSegment ℝ B' C' at hQ_open
          change inner ℝ p.1 Q' = p.2 at hZQ
          have hQ_hull : Q' ∈ convexHull ℝ ({A', B', C'} : Set R3) :=
            segment_subset_convexHull (by simp) (by simp) (openSegment_subset_segment ℝ B' C' hQ_open)
          apply hCombRight L₁' A' B' C' L₂' hVal' p hp hSpBC
          · intro hV1
            apply ih_lt _ _ _ _ _ ?_ hV1
            apply lt_of_lt_of_le _ hLe_m
            apply hSplitCountSubLt A' B' C' A' Q' C' _ p hp hSp'
            · rintro ⟨⟨v, hv, hlt⟩, ⟨w, hw, hgt⟩⟩
              rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> linarith
            · rintro z (rfl | rfl | rfl)
              · exact subset_convexHull ℝ _ (by simp)
              · exact hQ_hull
              · exact subset_convexHull ℝ _ (by simp)
          · intro hV2
            apply ih_lt _ _ _ _ _ ?_ hV2
            apply lt_of_lt_of_le _ hLe_m
            apply hSplitCountSubLt A' B' C' A' B' Q' _ p hp hSp'
            · rintro ⟨⟨v, hv, hlt⟩, ⟨w, hw, hgt⟩⟩
              rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> linarith
            · rintro z (rfl | rfl | rfl)
              · exact subset_convexHull ℝ _ (by simp)
              · exact subset_convexHull ℝ _ (by simp)
              · exact hQ_hull
        · have hSpAC : strictSplitsSeg p A' C' := by
            rcases hSp' with ⟨⟨v, hv, hlt⟩, ⟨w, hw, hgt⟩⟩
            rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
            all_goals try linarith
            · exact Or.inl ⟨hlt, hgt⟩
            · exact Or.inr ⟨hlt, hgt⟩
          obtain ⟨hM_open, hZM, _⟩ := hs1.1 p hp A' C' hSpAC
          let t₀ : ℝ := (p.2 - inner ℝ p.1 A') / (inner ℝ p.1 C' - inner ℝ p.1 A')
          let M' : R3 := (1 - t₀) • A' + t₀ • C'
          change M' ∈ openSegment ℝ A' C' at hM_open
          change inner ℝ p.1 M' = p.2 at hZM
          have hM_hull : M' ∈ convexHull ℝ ({A', B', C'} : Set R3) :=
            segment_subset_convexHull (by simp) (by simp) (openSegment_subset_segment ℝ A' C' hM_open)
          apply hCombBase L₁' A' B' C' L₂' hVal' p hp hSpAC
          · intro hV1
            apply ih_lt _ _ _ _ _ ?_ hV1
            apply lt_of_lt_of_le _ hLe_m
            apply hSplitCountSubLt A' B' C' A' B' M' _ p hp hSp'
            · rintro ⟨⟨v, hv, hlt⟩, ⟨w, hw, hgt⟩⟩
              rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> linarith
            · rintro z (rfl | rfl | rfl)
              · exact subset_convexHull ℝ _ (by simp)
              · exact subset_convexHull ℝ _ (by simp)
              · exact hM_hull
          · intro hV2
            apply ih_lt _ _ _ _ _ ?_ hV2
            apply lt_of_lt_of_le _ hLe_m
            apply hSplitCountSubLt A' B' C' B' M' C' _ p hp hSp'
            · rintro ⟨⟨v, hv, hlt⟩, ⟨w, hw, hgt⟩⟩
              rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> linarith
            · rintro z (rfl | rfl | rfl)
              · exact subset_convexHull ℝ _ (by simp)
              · exact hM_hull
              · exact subset_convexHull ℝ _ (by simp)
        · have hSpAB : strictSplitsSeg p A' B' := by
            rcases hSp' with ⟨⟨v, hv, hlt⟩, ⟨w, hw, hgt⟩⟩
            rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
            all_goals try linarith
            · exact Or.inl ⟨hlt, hgt⟩
            · exact Or.inr ⟨hlt, hgt⟩
          obtain ⟨hP_open, hZP, _⟩ := hs1.1 p hp A' B' hSpAB
          let t₀ : ℝ := (p.2 - inner ℝ p.1 A') / (inner ℝ p.1 B' - inner ℝ p.1 A')
          let P' : R3 := (1 - t₀) • A' + t₀ • B'
          change P' ∈ openSegment ℝ A' B' at hP_open
          change inner ℝ p.1 P' = p.2 at hZP
          have hP_hull : P' ∈ convexHull ℝ ({A', B', C'} : Set R3) :=
            segment_subset_convexHull (by simp) (by simp) (openSegment_subset_segment ℝ A' B' hP_open)
          apply hCombLeft L₁' A' B' C' L₂' hVal' p hp hSpAB
          · intro hV1
            apply ih_lt _ _ _ _ _ ?_ hV1
            apply lt_of_lt_of_le _ hLe_m
            apply hSplitCountSubLt A' B' C' A' P' C' _ p hp hSp'
            · rintro ⟨⟨v, hv, hlt⟩, ⟨w, hw, hgt⟩⟩
              rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> linarith
            · rintro z (rfl | rfl | rfl)
              · exact subset_convexHull ℝ _ (by simp)
              · exact hP_hull
              · exact subset_convexHull ℝ _ (by simp)
          · intro hV2
            apply ih_lt _ _ _ _ _ ?_ hV2
            apply lt_of_lt_of_le _ hLe_m
            apply hSplitCountSubLt A' B' C' P' B' C' _ p hp hSp'
            · rintro ⟨⟨v, hv, hlt⟩, ⟨w, hw, hgt⟩⟩
              rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> linarith
            · rintro z (rfl | rfl | rfl)
              · exact hP_hull
              · exact subset_convexHull ℝ _ (by simp)
              · exact subset_convexHull ℝ _ (by simp)
      intro L₁ A B C L₂ hm hVal
      by_cases hAnySplit : ∃ p ∈ planes, strictlySplitsTri p A B C
      · rcases hAnySplit with ⟨p, hp, hSp⟩
        by_cases hHasZero : inner ℝ p.1 A = p.2 ∨ inner ℝ p.1 B = p.2 ∨ inner ℝ p.1 C = p.2
        · exact hZeroVert p hp L₁ A B C L₂ hVal (le_of_eq hm) hSp hHasZero
        · push Not at hHasZero
          rcases hHasZero with ⟨hAnz, hBnz, hCnz⟩
          by_cases hSpAC : strictSplitsSeg p A C
          · obtain ⟨hM_open, hZM, _⟩ := hs1.1 p hp A C hSpAC
            let t₀ : ℝ := (p.2 - inner ℝ p.1 A) / (inner ℝ p.1 C - inner ℝ p.1 A)
            let M : R3 := (1 - t₀) • A + t₀ • C
            change M ∈ openSegment ℝ A C at hM_open
            change inner ℝ p.1 M = p.2 at hZM
            have hM_hull : M ∈ convexHull ℝ ({A, B, C} : Set R3) :=
              segment_subset_convexHull (by simp) (by simp) (openSegment_subset_segment ℝ A C hM_open)
            have hSub_ABM : ({A, B, M} : Set R3) ⊆ convexHull ℝ ({A, B, C} : Set R3) := by
              rintro z (rfl | rfl | rfl)
              · exact subset_convexHull ℝ _ (by simp)
              · exact subset_convexHull ℝ _ (by simp)
              · exact hM_hull
            have hSub_BMC : ({B, M, C} : Set R3) ⊆ convexHull ℝ ({A, B, C} : Set R3) := by
              rintro z (rfl | rfl | rfl)
              · exact subset_convexHull ℝ _ (by simp)
              · exact hM_hull
              · exact subset_convexHull ℝ _ (by simp)
            apply hCombBase L₁ A B C L₂ hVal p hp hSpAC
            · intro hV1
              rcases lt_or_gt_of_ne hBnz with hBlt | hBgt <;> rcases hSpAC with ⟨hAlt, hCgt⟩ | ⟨hClt, hAgt⟩
              · apply ih_lt _ _ _ _ _ ?_ hV1
                rw [← hm]
                apply hSplitCountSubLt A B C A B M hSub_ABM p hp hSp
                rintro ⟨_, ⟨w, hw, hgt⟩⟩
                rcases hw with rfl | rfl | rfl <;> linarith
              · apply hZeroVert p hp L₁ A B M (C :: L₂) hV1
                  (hm ▸ hSplitCountSubLe A B C A B M hSub_ABM)
                  ⟨⟨B, by simp, hBlt⟩, ⟨A, by simp, hAgt⟩⟩
                  (Or.inr (Or.inr hZM))
              · apply hZeroVert p hp L₁ A B M (C :: L₂) hV1
                  (hm ▸ hSplitCountSubLe A B C A B M hSub_ABM)
                  ⟨⟨A, by simp, hAlt⟩, ⟨B, by simp, hBgt⟩⟩
                  (Or.inr (Or.inr hZM))
              · apply ih_lt _ _ _ _ _ ?_ hV1
                rw [← hm]
                apply hSplitCountSubLt A B C A B M hSub_ABM p hp hSp
                rintro ⟨⟨v, hv, hlt⟩, _⟩
                rcases hv with rfl | rfl | rfl <;> linarith
            · intro hV2
              rcases lt_or_gt_of_ne hBnz with hBlt | hBgt <;> rcases hSpAC with ⟨hAlt, hCgt⟩ | ⟨hClt, hAgt⟩
              · apply hZeroVert p hp (L₁ ++ [A]) B M C L₂ hV2
                  (hm ▸ hSplitCountSubLe A B C B M C hSub_BMC)
                  ⟨⟨B, by simp, hBlt⟩, ⟨C, by simp, hCgt⟩⟩
                  (Or.inr (Or.inl hZM))
              · apply ih_lt _ _ _ _ _ ?_ hV2
                rw [← hm]
                apply hSplitCountSubLt A B C B M C hSub_BMC p hp hSp
                rintro ⟨_, ⟨w, hw, hgt⟩⟩
                rcases hw with rfl | rfl | rfl <;> linarith
              · apply ih_lt _ _ _ _ _ ?_ hV2
                rw [← hm]
                apply hSplitCountSubLt A B C B M C hSub_BMC p hp hSp
                rintro ⟨⟨v, hv, hlt⟩, _⟩
                rcases hv with rfl | rfl | rfl <;> linarith
              · apply hZeroVert p hp (L₁ ++ [A]) B M C L₂ hV2
                  (hm ▸ hSplitCountSubLe A B C B M C hSub_BMC)
                  ⟨⟨C, by simp, hClt⟩, ⟨B, by simp, hBgt⟩⟩
                  (Or.inr (Or.inl hZM))
          · have hSameAC : (inner ℝ p.1 A < p.2 ∧ inner ℝ p.1 C < p.2 ∧ p.2 < inner ℝ p.1 B) ∨
                (p.2 < inner ℝ p.1 A ∧ p.2 < inner ℝ p.1 C ∧ inner ℝ p.1 B < p.2) := by
              rcases lt_or_gt_of_ne hAnz with hAlt | hAgt <;>
                rcases lt_or_gt_of_ne hCnz with hClt | hCgt
              · rcases lt_or_gt_of_ne hBnz with hBlt | hBgt
                · exfalso
                  rcases hSp with ⟨_, ⟨w, hw, hgt⟩⟩
                  rcases hw with rfl | rfl | rfl <;> linarith
                · exact Or.inl ⟨hAlt, hClt, hBgt⟩
              · exact False.elim (hSpAC (Or.inl ⟨hAlt, hCgt⟩))
              · exact False.elim (hSpAC (Or.inr ⟨hClt, hAgt⟩))
              · rcases lt_or_gt_of_ne hBnz with hBlt | hBgt
                · exact Or.inr ⟨hAgt, hCgt, hBlt⟩
                · exfalso
                  rcases hSp with ⟨⟨v, hv, hlt⟩, _⟩
                  rcases hv with rfl | rfl | rfl <;> linarith
            have hSpBC : strictSplitsSeg p B C := by
              rcases hSameAC with ⟨_, hClt, hBgt⟩ | ⟨_, hCgt, hBlt⟩
              · exact Or.inr ⟨hClt, hBgt⟩
              · exact Or.inl ⟨hBlt, hCgt⟩
            obtain ⟨hQ_open, hZQ, _⟩ := hs1.1 p hp B C hSpBC
            let t₀ : ℝ := (p.2 - inner ℝ p.1 B) / (inner ℝ p.1 C - inner ℝ p.1 B)
            let Q : R3 := (1 - t₀) • B + t₀ • C
            change Q ∈ openSegment ℝ B C at hQ_open
            change inner ℝ p.1 Q = p.2 at hZQ
            have hQ_hull : Q ∈ convexHull ℝ ({A, B, C} : Set R3) :=
              segment_subset_convexHull (by simp) (by simp) (openSegment_subset_segment ℝ B C hQ_open)
            have hSub_AQC : ({A, Q, C} : Set R3) ⊆ convexHull ℝ ({A, B, C} : Set R3) := by
              rintro z (rfl | rfl | rfl)
              · exact subset_convexHull ℝ _ (by simp)
              · exact hQ_hull
              · exact subset_convexHull ℝ _ (by simp)
            have hSub_ABQ : ({A, B, Q} : Set R3) ⊆ convexHull ℝ ({A, B, C} : Set R3) := by
              rintro z (rfl | rfl | rfl)
              · exact subset_convexHull ℝ _ (by simp)
              · exact subset_convexHull ℝ _ (by simp)
              · exact hQ_hull
            apply hCombRight L₁ A B C L₂ hVal p hp hSpBC
            · intro hV1
              apply ih_lt _ _ _ _ _ ?_ hV1
              rw [← hm]
              apply hSplitCountSubLt A B C A Q C hSub_AQC p hp hSp
              rcases hSameAC with ⟨hAlt, hClt, _⟩ | ⟨hAgt, hCgt, _⟩
              · rintro ⟨_, ⟨w, hw, hgt⟩⟩
                rcases hw with rfl | rfl | rfl <;> linarith
              · rintro ⟨⟨v, hv, hlt⟩, _⟩
                rcases hv with rfl | rfl | rfl <;> linarith
            · intro hV2
              rcases hSameAC with ⟨hAlt, _, hBgt⟩ | ⟨hAgt, _, hBlt⟩
              · exact hZeroVert p hp L₁ A B Q (C :: L₂) hV2
                  (hm ▸ hSplitCountSubLe A B C A B Q hSub_ABQ)
                  ⟨⟨A, by simp, hAlt⟩, ⟨B, by simp, hBgt⟩⟩
                  (Or.inr (Or.inr hZQ))
              · exact hZeroVert p hp L₁ A B Q (C :: L₂) hV2
                  (hm ▸ hSplitCountSubLe A B C A B Q hSub_ABQ)
                  ⟨⟨B, by simp, hBlt⟩, ⟨A, by simp, hAgt⟩⟩
                  (Or.inr (Or.inr hZQ))
      · push Not at hAnySplit
        exact hBaseUnsplit L₁ A B C L₂ hVal hAnySplit
  rcases hExp with ⟨L₁, A, B, C, L₂, rfl, rfl, hNC, hEmpty⟩
  have hB_in : B ∈ closedCube3 R := hIn₂ (hs2.1 _ B (by simp))
  exact hMainInd (splitCount A B C) L₁ A B C L₂ rfl ⟨hSimple₁, hIn₁, hB_in, hNC, hEmpty⟩


theorem cube_pl_embed_reduces_to_single_affine (P₁ : PLKnot)
    (hSimple₁ : P₁.IsSimple)
    (R : ℝ) (hR : 0 < R)
    (hInCube : P₁.image ⊆ openCube3 R)
    (F : R3 → R3)
    (hPL : IsOrientPreservingCubePLEmbed R F) :
    ∃ (P_small Q_F : PLKnot) (A₀ : R3 →ᵃ[ℝ] R3),
      P_small.IsSimple ∧
      Q_F.IsSimple ∧
      0 < LinearMap.det A₀.linear ∧
      Q_F.image = F '' P₁.image ∧
      PLDeltaEquiv P₁ P_small ∧
      (∀ Q_small : PLKnot, Q_small.vertices = P_small.vertices.map A₀ → PLDeltaEquiv Q_F Q_small) :=
by
  rcases hPL with ⟨_, _, hInj, planes, hPlanes⟩
  have hOpenSubClosed : openCube3 R ⊆ closedCube3 R := by
    intro x hx i
    exact le_of_lt (hx i)
  have hAvoidSingle : ∀ (c : R3) (r : ℝ), 0 < r → ∀ (n : R3) (rhs : ℝ), n ≠ 0 →
      ∃ (c₁ : R3) (r₁ : ℝ), 0 < r₁ ∧
        Metric.closedBall c₁ r₁ ⊆ Metric.closedBall c r ∧
        ∀ x ∈ Metric.closedBall c₁ r₁, inner ℝ n x ≠ rhs := by
    intro c r hr n rhs hn
    have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
    have hn_ne : ‖n‖ ≠ 0 := ne_of_gt hn_pos
    by_cases hnc : inner ℝ n c = rhs
    · let α : ℝ := r / (2 * ‖n‖)
      have hα_pos : 0 < α := div_pos hr (mul_pos zero_lt_two hn_pos)
      let c₁ : R3 := c + α • n
      refine ⟨c₁, r / 4, by linarith, ?_, ?_⟩
      · intro x hx
        rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
        have hc₁c : c₁ - c = α • n := add_sub_cancel_left c (α • n)
        have hnorm_shift : ‖c₁ - c‖ = r / 2 := by
          rw [hc₁c, norm_smul, Real.norm_of_nonneg (le_of_lt hα_pos)]
          dsimp only [α]
          field_simp [hn_ne]
        have htri : ‖x - c‖ ≤ ‖x - c₁‖ + ‖c₁ - c‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (x - c₁) (c₁ - c)
        linarith
      · intro x hx
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        have hc₁_inner : inner ℝ n c₁ = rhs + r / 2 * ‖n‖ := by
          dsimp only [c₁, α]
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hnc]
          field_simp [hn_ne]
        have hcs : |inner ℝ n (x - c₁)| ≤ ‖n‖ * ‖x - c₁‖ := abs_real_inner_le_norm n (x - c₁)
        rw [inner_sub_right] at hcs
        have hbound : |inner ℝ n x - inner ℝ n c₁| ≤ ‖n‖ * (r / 4) :=
          le_trans hcs (mul_le_mul_of_nonneg_left hx (le_of_lt hn_pos))
        have hpos_prod : 0 < r / 4 * ‖n‖ := mul_pos (by linarith) hn_pos
        have hgt : rhs < inner ℝ n x := by
          linarith [(abs_le.mp hbound).1, hc₁_inner]
        exact ne_of_gt hgt
    · let d : ℝ := |inner ℝ n c - rhs|
      have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hnc)
      let r₁ : ℝ := min r (d / (2 * ‖n‖))
      have hr₁_pos : 0 < r₁ := lt_min hr (div_pos hd_pos (mul_pos zero_lt_two hn_pos))
      refine ⟨c, r₁, hr₁_pos, Metric.closedBall_subset_closedBall (min_le_left _ _), ?_⟩
      intro x hx hEq
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      have hx_le : ‖x - c‖ ≤ d / (2 * ‖n‖) := le_trans hx (min_le_right _ _)
      have hcs : |inner ℝ n (x - c)| ≤ ‖n‖ * ‖x - c‖ := abs_real_inner_le_norm n (x - c)
      rw [inner_sub_right, hEq, abs_sub_comm] at hcs
      have hle : d ≤ ‖n‖ * (d / (2 * ‖n‖)) :=
        le_trans hcs (mul_le_mul_of_nonneg_left hx_le (le_of_lt hn_pos))
      have heq_half : ‖n‖ * (d / (2 * ‖n‖)) = d / 2 := by
        field_simp [hn_ne]
      linarith
  have hAvoidList : ∀ (L : List (R3 × ℝ)) (c : R3) (r : ℝ), 0 < r →
      ∃ (c' : R3) (r' : ℝ), 0 < r' ∧
        Metric.closedBall c' r' ⊆ Metric.closedBall c r ∧
        ∀ p ∈ L, p.1 ≠ 0 → ∀ x ∈ Metric.closedBall c' r', inner ℝ p.1 x ≠ p.2 := by
    intro L
    induction L with
    | nil =>
      intro c r hr
      exact ⟨c, r, hr, Set.Subset.rfl, fun _ hp => False.elim (List.not_mem_nil hp)⟩
    | cons p rest ih =>
      intro c r hr
      by_cases hp0 : p.1 = 0
      · obtain ⟨c', r', hr', hSub, hRest⟩ := ih c r hr
        refine ⟨c', r', hr', hSub, ?_⟩
        intro q hq hq0
        rcases List.mem_cons.mp hq with rfl | hq_rest
        · exact False.elim (hq0 hp0)
        · exact hRest q hq_rest hq0
      · obtain ⟨c₁, r₁, hr₁, hSub₁, hAvoid_p⟩ := hAvoidSingle c r hr p.1 p.2 hp0
        obtain ⟨c', r', hr', hSub', hRest⟩ := ih c₁ r₁ hr₁
        refine ⟨c', r', hr', Set.Subset.trans hSub' hSub₁, ?_⟩
        intro q hq hq0 x hx
        rcases List.mem_cons.mp hq with rfl | hq_rest
        · exact hAvoid_p x (hSub' hx)
        · exact hRest q hq_rest hq0 x hx
  have hInitSubOpen : Metric.closedBall (0 : R3) (R / 2) ⊆ openCube3 R := by
    intro x hx i
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hcoord : |x i| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    linarith
  obtain ⟨c₀, r₀, hr₀, hSubInit, hAvoidBall⟩ := hAvoidList planes 0 (R / 2) (half_pos hR)
  have hBallInOpen : Metric.closedBall c₀ r₀ ⊆ openCube3 R :=
    Set.Subset.trans hSubInit hInitSubOpen
  have hNoSplitOneWay : ∀ p ∈ planes, ∀ X ∈ Metric.closedBall c₀ r₀,
      ∀ Y ∈ Metric.closedBall c₀ r₀, ¬ (inner ℝ p.1 X < p.2 ∧ p.2 < inner ℝ p.1 Y) := by
    rintro p hp X hX Y hY ⟨hlt, hgt⟩
    have hp0 : p.1 ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at hlt hgt
      linarith
    have hden : 0 < inner ℝ p.1 Y - inner ℝ p.1 X := by linarith
    let t : ℝ := (p.2 - inner ℝ p.1 X) / (inner ℝ p.1 Y - inner ℝ p.1 X)
    have ht0 : 0 ≤ t := le_of_lt (div_pos (by linarith) hden)
    have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
    have h1t0 : 0 ≤ 1 - t := by linarith
    let Z : R3 := (1 - t) • X + t • Y
    have hZ_mem : Z ∈ Metric.closedBall c₀ r₀ :=
      (convex_closedBall c₀ r₀) hX hY h1t0 ht0 (sub_add_cancel 1 t)
    have hZ_eq : inner ℝ p.1 Z = p.2 := by
      dsimp only [Z, t]
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hden_ne : inner ℝ p.1 Y - inner ℝ p.1 X ≠ 0 := ne_of_gt hden
      field_simp [hden_ne]
      ring
    exact hAvoidBall p hp hp0 Z hZ_mem hZ_eq
  have hNoSplitBall : ∀ p ∈ planes, ∀ X ∈ Metric.closedBall c₀ r₀,
      ∀ Y ∈ Metric.closedBall c₀ r₀, ¬ strictSplitsSeg p X Y := by
    intro p hp X hX Y hY hSplit
    rcases hSplit with hXY | hYX
    · exact hNoSplitOneWay p hp X hX Y hY hXY
    · exact hNoSplitOneWay p hp Y hY X hX hYX
  have hOneSidedBall : ∀ p ∈ planes,
      (∀ x ∈ Metric.closedBall c₀ r₀, inner ℝ p.1 x ≤ p.2) ∨
      (∀ x ∈ Metric.closedBall c₀ r₀, p.2 ≤ inner ℝ p.1 x) := by
    intro p hp
    by_contra hNot
    push Not at hNot
    rcases hNot with ⟨⟨x₁, hx₁, hgt⟩, ⟨x₂, hx₂, hlt⟩⟩
    exact hNoSplitOneWay p hp x₂ hx₂ x₁ hx₁ ⟨hlt, hgt⟩
  obtain ⟨A₀, hDetA₀, hEqA₀⟩ :=
    hPlanes (Metric.closedBall c₀ r₀)
      (Set.Subset.trans hBallInOpen hOpenSubClosed)
      (convex_closedBall c₀ r₀)
      hOneSidedBall
  have hPlCurveUnit : ∀ (U : List R3) (hn : U.length ≠ 0) (k : ℕ) (hk : k < U.length) (t : ℝ),
      (k : ℝ) ≤ t → t < (k : ℝ) + 1 →
      plCurve U t =
        (1 - (t - (k : ℝ))) • (U[k]'hk) +
        (t - (k : ℝ)) • (U[(k + 1) % U.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn))) := by
    intro U hn k hk t hlo hhi
    have hn_pos : 0 < U.length := Nat.pos_of_ne_zero hn
    have hn_rpos : (0 : ℝ) < (U.length : ℝ) := Nat.cast_pos.mpr hn_pos
    have hk_succ_le : (k : ℝ) + 1 ≤ (U.length : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg k) hlo
    have htn : t < (U.length : ℝ) := lt_of_lt_of_le hhi hk_succ_le
    have hfloor_div : Int.floor (t / (U.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨div_nonneg ht0 (le_of_lt hn_rpos), (div_lt_one hn_rpos).mpr htn⟩
    have hs_eq : t - (U.length : ℝ) * (Int.floor (t / (U.length : ℝ)) : ℝ) = t := by
      rw [hfloor_div]
      ring
    have hfloor_t : Int.floor t = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨hlo, hhi⟩
    have htoNat_t : (Int.floor t).toNat = k := by
      rw [hfloor_t, Int.toNat_natCast]
    have hmod_k : k % U.length = k := Nat.mod_eq_of_lt hk
    simp only [plCurve, hn, ↓reduceDIte, hs_eq, htoNat_t, hmod_k]
  have hVertMemImage : ∀ (U : List R3) (v : R3), v ∈ U → v ∈ plPolyImage U := by
    intro U v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    have hn : U.length ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hk)
    refine ⟨(k : ℝ), ⟨Nat.cast_nonneg k, Nat.cast_lt.mpr hk⟩, ?_⟩
    rw [hPlCurveUnit U hn k hk (k : ℝ) (le_refl _) (by linarith)]
    simp
  have hIsSimpleShift : ∀ (x : R3) (xs : List R3),
      IsSimplePoly (x :: xs) → IsSimplePoly (xs ++ [x]) := by
    intro x xs ⟨hLen, hInjU⟩
    let m : ℕ := xs.length
    have hm2 : 2 ≤ m := by
      simp only [List.length_cons] at hLen
      omega
    have hLen₂ : (xs ++ [x]).length = m + 1 := by
      simp [m]
    have hLen₁ : (x :: xs).length = m + 1 := rfl
    have hn_ne₂ : (xs ++ [x]).length ≠ 0 := by omega
    have hn_ne₁ : (x :: xs).length ≠ 0 := by omega
    refine ⟨by omega, ?_⟩
    let φ : ℝ → ℝ := fun t => if t < (m : ℝ) then t + 1 else t - (m : ℝ)
    have hφ_mem : ∀ t ∈ Set.Ico (0 : ℝ) ((xs ++ [x]).length : ℝ),
        φ t ∈ Set.Ico (0 : ℝ) ((x :: xs).length : ℝ) := by
      intro t ⟨ht0, htn⟩
      rw [hLen₂] at htn
      rw [hLen₁]
      push_cast at htn ⊢
      dsimp only [φ]
      split_ifs with htm
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hφ_eq : ∀ t ∈ Set.Ico (0 : ℝ) ((xs ++ [x]).length : ℝ),
        plCurve (xs ++ [x]) t = plCurve (x :: xs) (φ t) := by
      intro t ⟨ht0, htn⟩
      rw [hLen₂] at htn
      push_cast at htn
      dsimp only [φ]
      split_ifs with htm
      · let k : ℕ := (Int.floor t).toNat
        have hfloor_nonneg : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
        have hk_int : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg hfloor_nonneg
        have hk_real : (k : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hk_int
        have hfloor_lt : Int.floor t < (m : ℤ) := by
          rw [Int.floor_lt]
          exact htm
        have hk_lt_m : k < m := by omega
        have hk_lt_len₂ : k < (xs ++ [x]).length := by omega
        have hk1_lt_len₁ : k + 1 < (x :: xs).length := by omega
        have hlo : (k : ℝ) ≤ t := by
          rw [hk_real]
          exact Int.floor_le t
        have hhi : t < (k : ℝ) + 1 := by
          rw [hk_real]
          exact Int.lt_floor_add_one t
        have hlo1 : ((k + 1 : ℕ) : ℝ) ≤ t + 1 := by
          push_cast
          linarith
        have hhi1 : t + 1 < ((k + 1 : ℕ) : ℝ) + 1 := by
          push_cast
          linarith
        rw [hPlCurveUnit (xs ++ [x]) hn_ne₂ k hk_lt_len₂ t hlo hhi,
            hPlCurveUnit (x :: xs) hn_ne₁ (k + 1) hk1_lt_len₁ (t + 1) hlo1 hhi1]
        have hα : t + 1 - ((k + 1 : ℕ) : ℝ) = t - (k : ℝ) := by
          push_cast
          ring
        rw [hα]
        have hv₀ : (xs ++ [x])[k]'hk_lt_len₂ = (x :: xs)[k + 1]'hk1_lt_len₁ := by
          rw [List.getElem_append_left hk_lt_m, List.getElem_cons_succ]
        have hv₁ : (xs ++ [x])[(k + 1) % (xs ++ [x]).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne₂)) =
            (x :: xs)[(k + 1 + 1) % (x :: xs).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne₁)) := by
          by_cases hk1_m : k + 1 < m
          · have hmod₂ : (k + 1) % (xs ++ [x]).length = k + 1 :=
              Nat.mod_eq_of_lt (by omega)
            have hmod₁ : (k + 1 + 1) % (x :: xs).length = k + 1 + 1 :=
              Nat.mod_eq_of_lt (by omega)
            simp only [hmod₂, hmod₁]
            rw [List.getElem_append_left hk1_m, List.getElem_cons_succ]
          · have hk1_eq : k + 1 = m := by omega
            have hmod₂ : (k + 1) % (xs ++ [x]).length = m := by
              rw [hk1_eq, hLen₂]
              exact Nat.mod_eq_of_lt (Nat.lt_succ_self m)
            have hmod₁ : (k + 1 + 1) % (x :: xs).length = 0 := by
              rw [hk1_eq, hLen₁, Nat.mod_self]
            simp only [hmod₂, hmod₁]
            rw [List.getElem_append_right (le_refl m)]
            simp [m]
        rw [hv₀, hv₁]
      · have hmt : (m : ℝ) ≤ t := le_of_not_gt htm
        have hm_lt_len₂ : m < (xs ++ [x]).length := by omega
        have h0_lt_len₁ : 0 < (x :: xs).length := by omega
        rw [hPlCurveUnit (xs ++ [x]) hn_ne₂ m hm_lt_len₂ t hmt htn,
            hPlCurveUnit (x :: xs) hn_ne₁ 0 h0_lt_len₁ (t - (m : ℝ)) (by simp; linarith) (by simp; linarith)]
        simp only [Nat.cast_zero, sub_zero]
        have hv₀ : (xs ++ [x])[m]'hm_lt_len₂ = (x :: xs)[0]'h0_lt_len₁ := by
          rw [List.getElem_append_right (le_refl m)]
          simp [m]
        have hv₁ : (xs ++ [x])[(m + 1) % (xs ++ [x]).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne₂)) =
            (x :: xs)[(0 + 1) % (x :: xs).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne₁)) := by
          have hmod₂ : (m + 1) % (xs ++ [x]).length = 0 := by
            rw [hLen₂, Nat.mod_self]
          have hmod₁ : (0 + 1) % (x :: xs).length = 1 :=
            Nat.mod_eq_of_lt (by omega)
          simp only [hmod₂, hmod₁]
          have h0_lt_m : 0 < xs.length := by omega
          rw [List.getElem_append_left h0_lt_m]
          rfl
        rw [hv₀, hv₁]
    intro s hs t ht hEq
    have hφs := hφ_mem s hs
    have hφt := hφ_mem t ht
    rw [hφ_eq s hs, hφ_eq t ht] at hEq
    have hφ_inj := hInjU (φ s) hφs (φ t) hφt hEq
    rcases hs with ⟨hs0, hsn⟩
    rcases ht with ⟨ht0, htn⟩
    rw [hLen₂] at hsn htn
    push_cast at hsn htn
    dsimp only [φ] at hφ_inj
    split_ifs at hφ_inj with hsm htm htm
    · linarith
    · linarith
    · linarith
    · linarith
  have hBlockRotate : ∀ (LA LB : List R3),
      IsSimplePoly (LA ++ LB) →
      IsSimplePoly (LB ++ LA) ∧ Relation.EqvGen PLDeltaStep (LA ++ LB) (LB ++ LA) := by
    intro LA
    induction LA with
    | nil =>
      intro LB hS
      simpa only [List.nil_append, List.append_nil] using ⟨hS, Relation.EqvGen.refl _⟩
    | cons x xs ih =>
      intro LB hS
      rw [List.cons_append] at hS
      have hS_next : IsSimplePoly ((xs ++ LB) ++ [x]) := hIsSimpleShift x (xs ++ LB) hS
      have hStep₁ : PLDeltaStep (x :: (xs ++ LB)) ((xs ++ LB) ++ [x]) :=
        ⟨hS, hS_next, Or.inl ⟨x, xs ++ LB, rfl, rfl⟩⟩
      have hAssoc₁ : (xs ++ LB) ++ [x] = xs ++ (LB ++ [x]) := List.append_assoc xs LB [x]
      rw [hAssoc₁] at hS_next
      obtain ⟨hS_end, hEqv_rest⟩ := ih (LB ++ [x]) hS_next
      have hAssoc₂ : (LB ++ [x]) ++ xs = LB ++ (x :: xs) := by
        simp [List.append_assoc]
      rw [hAssoc₂] at hS_end hEqv_rest
      refine ⟨hS_end, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hStep₁) ?_⟩
      simpa only [hAssoc₁] using hEqv_rest
  have hSubdivChainSnoc : ∀ (rest : List R3) (v w w' : R3),
      subdivChain planes w ((w' :: rest) ++ [v]) =
        subdivChain planes v (w' :: rest) ++ subdivEdge planes v w := by
    intro rest
    induction rest with
    | nil =>
      intro v w w'
      rfl
    | cons u rest' ih =>
      intro v w w'
      calc subdivChain planes w ((w' :: u :: rest') ++ [v])
          = subdivEdge planes w' u ++ subdivChain planes w ((u :: rest') ++ [v]) := rfl
        _ = subdivEdge planes w' u ++ (subdivChain planes v (u :: rest') ++ subdivEdge planes v w) := by
            rw [ih v w u]
        _ = (subdivEdge planes w' u ++ subdivChain planes v (u :: rest')) ++ subdivEdge planes v w := by
            rw [List.append_assoc]
        _ = subdivChain planes v (w' :: u :: rest') ++ subdivEdge planes v w := rfl
  have hUnsplitPoly : ∀ (V : List R3), 1 ≤ V.length →
      (∀ p ∈ planes, ∀ X ∈ V, ∀ Y ∈ V, ¬ strictSplitsSeg p X Y) →
      subdivPoly planes V = V := by
    intro V hVlen hNoSplit
    have hEdgeId : ∀ X ∈ V, ∀ Y ∈ V, subdivEdge planes X Y = [X] := by
      intro X hX Y hY
      have hFilt : planes.filter (fun p => decide (strictSplitsSeg p X Y)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        rw [decide_eq_true_eq]
        exact hNoSplit p hp X hX Y hY
      have hCut : cutParamFinset planes X Y = {(0 : ℝ)} := by
        unfold cutParamFinset
        rw [hFilt]
        simp
      simp [subdivEdge, hCut, Finset.sort_singleton]
    have hChainId : ∀ (L : List R3) (endV : R3),
        endV ∈ V → (∀ z ∈ L, z ∈ V) → subdivChain planes endV L = L := by
      intro L
      induction L with
      | nil =>
        intro endV _ _
        rfl
      | cons x tail ih =>
        intro endV hend hMem
        have hx : x ∈ V := hMem x List.mem_cons_self
        cases tail with
        | nil =>
          exact hEdgeId x hx endV hend
        | cons y rest =>
          have hy : y ∈ V := hMem y (List.mem_cons_of_mem x List.mem_cons_self)
          have hRestMem : ∀ z ∈ y :: rest, z ∈ V :=
            fun z hz => hMem z (List.mem_cons_of_mem x hz)
          calc subdivChain planes endV (x :: y :: rest)
              = subdivEdge planes x y ++ subdivChain planes endV (y :: rest) := rfl
            _ = [x] ++ (y :: rest) := by rw [hEdgeId x hx y hy, ih endV hend hRestMem]
            _ = x :: y :: rest := rfl
    cases V with
    | nil =>
      simp at hVlen
    | cons v₀ tail =>
      exact hChainId (v₀ :: tail) v₀ List.mem_cons_self (fun _ hz => hz)
  obtain ⟨P_small, hSimple_small, hSmallInBall, hChain⟩ :=
    homothety_contraction_in_cube P₁ hSimple₁ R hR hInCube c₀ r₀ hr₀ hBallInOpen
  have hSubImg : ∀ V : List R3, IsSimplePoly V → plPolyImage V ⊆ closedCube3 R →
      IsSimplePoly ((subdivPoly planes V).map F) ∧
      plPolyImage ((subdivPoly planes V).map F) = F '' plPolyImage V :=
    subdivPoly_image_and_simple R F hInj planes hPlanes
  have hSimplePoly₁ : IsSimplePoly P₁.vertices :=
    ⟨P₁.three_le, fun s hs t ht hEq => hSimple₁ s t hs ht hEq⟩
  have hInClosed₁ : plPolyImage P₁.vertices ⊆ closedCube3 R :=
    Set.Subset.trans hInCube hOpenSubClosed
  obtain ⟨hSimpleQF_poly, hImgQF_raw⟩ := hSubImg P₁.vertices hSimplePoly₁ hInClosed₁
  let Q_F : PLKnot := ⟨(subdivPoly planes P₁.vertices).map F, hSimpleQF_poly.1⟩
  have hSimple_QF : Q_F.IsSimple :=
    fun s t hs ht hEq => hSimpleQF_poly.2 s hs t ht hEq
  have hQF_img : Q_F.image = F '' P₁.image := hImgQF_raw
  have hSubdivShift : ∀ (v : R3) (vs : List R3),
      IsSimplePoly (v :: vs) →
      plPolyImage (v :: vs) ⊆ closedCube3 R →
      Relation.EqvGen PLDeltaStep ((subdivPoly planes (v :: vs)).map F) ((subdivPoly planes (vs ++ [v])).map F) := by
    intro v vs hSimp hIn
    have hLen : 3 ≤ (v :: vs).length := hSimp.1
    cases vs with
    | nil => simp at hLen
    | cons w rest =>
      have hSub₁ : subdivPoly planes (v :: w :: rest) =
          subdivEdge planes v w ++ subdivChain planes v (w :: rest) := rfl
      have hSub₂ : subdivPoly planes ((w :: rest) ++ [v]) =
          subdivChain planes v (w :: rest) ++ subdivEdge planes v w := by
        calc subdivPoly planes ((w :: rest) ++ [v])
            = subdivChain planes w ((w :: rest) ++ [v]) := rfl
          _ = subdivChain planes v (w :: rest) ++ subdivEdge planes v w :=
              hSubdivChainSnoc rest v w w
      have hSimpMap : IsSimplePoly (((subdivEdge planes v w).map F) ++ ((subdivChain planes v (w :: rest)).map F)) := by
        rw [← List.map_append, ← hSub₁]
        exact (hSubImg (v :: w :: rest) hSimp hIn).1
      have hRot := (hBlockRotate ((subdivEdge planes v w).map F) ((subdivChain planes v (w :: rest)).map F) hSimpMap).2
      rw [hSub₁, hSub₂, List.map_append, List.map_append]
      exact hRot
  have hChainBoth : ∀ {U W : List R3},
      Relation.ReflTransGen (CubePLStep R) U W →
      Relation.EqvGen PLDeltaStep U W ∧
      Relation.EqvGen PLDeltaStep ((subdivPoly planes U).map F) ((subdivPoly planes W).map F) := by
    intro U W hRT
    induction hRT using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩
    | @head U₁ U₂ hStep _ ih =>
      rcases hStep with ⟨hS₁, hS₂, hC₁, hC₂, hMove⟩
      have hSrcStep : PLDeltaStep U₁ U₂ := by
        refine ⟨hS₁, hS₂, ?_⟩
        rcases hMove with hSh | hExp | hCon
        · exact Or.inl hSh
        · exact Or.inr (Or.inr (Or.inl hExp))
        · exact Or.inr (Or.inr (Or.inr hCon))
      have hDstEqv : Relation.EqvGen PLDeltaStep ((subdivPoly planes U₁).map F) ((subdivPoly planes U₂).map F) := by
        rcases hMove with ⟨v, vs, rfl, rfl⟩ | hExp | hCon
        · exact hSubdivShift v vs hS₁ hC₁
        · exact subdivPoly_pushforward_triangle_expand R F hInj planes hPlanes hSubImg U₁ U₂ hS₁ hS₂ hC₁ hC₂ hExp
        · exact Relation.EqvGen.symm _ _
            (subdivPoly_pushforward_triangle_expand R F hInj planes hPlanes hSubImg U₂ U₁ hS₂ hS₁ hC₂ hC₁ hCon)
      exact ⟨Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hSrcStep) ih.1,
             Relation.EqvGen.trans _ _ _ hDstEqv ih.2⟩
  obtain ⟨hEqv_P1_small, hEqv_QF_Fsmall⟩ := hChainBoth hChain
  have hDelta_P1_small : PLDeltaEquiv P₁ P_small :=
    ⟨hSimple₁, hSimple_small, hEqv_P1_small⟩
  have hSmallVertsInBall : ∀ v ∈ P_small.vertices, v ∈ Metric.closedBall c₀ r₀ :=
    fun v hv => hSmallInBall (hVertMemImage P_small.vertices v hv)
  have hSubdivSmall : subdivPoly planes P_small.vertices = P_small.vertices := by
    apply hUnsplitPoly P_small.vertices (by have := P_small.three_le; omega)
    intro p hp X hX Y hY
    exact hNoSplitBall p hp X (hSmallVertsInBall X hX) Y (hSmallVertsInBall Y hY)
  have hMapSmallEq : (subdivPoly planes P_small.vertices).map F = P_small.vertices.map A₀ := by
    rw [hSubdivSmall]
    exact List.map_congr_left (fun v hv => hEqA₀ (hSmallVertsInBall v hv))
  have hSimplePoly_small : IsSimplePoly P_small.vertices :=
    ⟨P_small.three_le, fun s hs t ht hEq => hSimple_small s t hs ht hEq⟩
  have hSmallInClosed : plPolyImage P_small.vertices ⊆ closedCube3 R :=
    Set.Subset.trans hSmallInBall (Set.Subset.trans hBallInOpen hOpenSubClosed)
  have hSimpleMapSmall : IsSimplePoly (P_small.vertices.map A₀) := by
    rw [← hMapSmallEq]
    exact (hSubImg P_small.vertices hSimplePoly_small hSmallInClosed).1
  refine ⟨P_small, Q_F, A₀, hSimple_small, hSimple_QF, hDetA₀, hQF_img, hDelta_P1_small, ?_⟩
  intro Q_small hQ_verts
  have hSimple_Qsmall : Q_small.IsSimple := by
    intro s t hs ht hEq
    have hSimpQ : IsSimplePoly Q_small.vertices := by
      rw [hQ_verts]
      exact hSimpleMapSmall
    exact hSimpQ.2 s hs t ht hEq
  have hEqv_QF_Qsmall : Relation.EqvGen PLDeltaStep Q_F.vertices Q_small.vertices := by
    change Relation.EqvGen PLDeltaStep ((subdivPoly planes P₁.vertices).map F) Q_small.vertices
    rw [hQ_verts, ← hMapSmallEq]
    exact hEqv_QF_Fsmall
  exact ⟨hSimple_QF, hSimple_Qsmall, hEqv_QF_Qsmall⟩


theorem w_ray_engine_and_triangle : WindingEngineSpec :=
by
  have hAnti : ∀ a b x : ℝ × ℝ, edgeCrossInt b a x = -edgeCrossInt a b x := by
    intro a b x
    unfold edgeCrossInt
    split_ifs <;> linarith
  have hCrossUp : ∀ u v z : ℝ × ℝ, u.2 < v.2 →
      edgeCrossInt u v z =
        if u.2 ≤ z.2 ∧ z.2 < v.2 then
          if (z.1 - u.1) * (v.2 - u.2) < (v.1 - u.1) * (z.2 - u.2) then 1 else 0
        else 0 := by
    intro u v z huv
    unfold edgeCrossInt
    split_ifs <;> linarith
  have hSubdiv : ∀ a b m x : ℝ × ℝ, m ∈ segment ℝ a b →
      edgeCrossInt a m x + edgeCrossInt m b x = edgeCrossInt a b x := by
    have hSelf : ∀ p x : ℝ × ℝ, edgeCrossInt p p x = 0 := by
      intro p x
      unfold edgeCrossInt
      split_ifs <;> linarith
    have hUp : ∀ a b x : ℝ × ℝ, ∀ t : ℝ, 0 < t → t < 1 → a.2 < b.2 →
        let m := (1 - t) • a + t • b
        edgeCrossInt a m x + edgeCrossInt m b x = edgeCrossInt a b x := by
      intro a b x t ht0 ht1 hab m
      have hm1 : m.1 = (1 - t) * a.1 + t * b.1 := rfl
      have hm2 : m.2 = (1 - t) * a.2 + t * b.2 := rfl
      have h1t : 0 < 1 - t := by linarith
      have ham : a.2 < m.2 := by rw [hm2]; nlinarith
      have hmb : m.2 < b.2 := by rw [hm2]; nlinarith
      rw [hCrossUp a m x ham, hCrossUp m b x hmb, hCrossUp a b x hab]
      by_cases hxa : x.2 < a.2
      · have h1 : ¬ (a.2 ≤ x.2 ∧ x.2 < m.2) := fun h => by linarith
        have h2 : ¬ (m.2 ≤ x.2 ∧ x.2 < b.2) := fun h => by linarith
        have h3 : ¬ (a.2 ≤ x.2 ∧ x.2 < b.2) := fun h => by linarith
        rw [if_neg h1, if_neg h2, if_neg h3, add_zero]
      · have hxa' : a.2 ≤ x.2 := le_of_not_gt hxa
        by_cases hxm : x.2 < m.2
        · have h1 : a.2 ≤ x.2 ∧ x.2 < m.2 := ⟨hxa', hxm⟩
          have h2 : ¬ (m.2 ≤ x.2 ∧ x.2 < b.2) := fun h => by linarith
          have h3 : a.2 ≤ x.2 ∧ x.2 < b.2 := ⟨hxa', lt_trans hxm hmb⟩
          rw [if_pos h1, if_neg h2, if_pos h3, add_zero]
          have hId : (x.1 - a.1) * (m.2 - a.2) - (m.1 - a.1) * (x.2 - a.2) =
              t * ((x.1 - a.1) * (b.2 - a.2) - (b.1 - a.1) * (x.2 - a.2)) := by
            rw [hm1, hm2]; ring
          have hIff : ((x.1 - a.1) * (m.2 - a.2) < (m.1 - a.1) * (x.2 - a.2)) ↔
              ((x.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (x.2 - a.2)) := by
            constructor <;> intro h <;> nlinarith [hId]
          simp only [hIff]
        · have hxm' : m.2 ≤ x.2 := le_of_not_gt hxm
          by_cases hxb : x.2 < b.2
          · have h1 : ¬ (a.2 ≤ x.2 ∧ x.2 < m.2) := fun h => by linarith
            have h2 : m.2 ≤ x.2 ∧ x.2 < b.2 := ⟨hxm', hxb⟩
            have h3 : a.2 ≤ x.2 ∧ x.2 < b.2 := ⟨hxa', hxb⟩
            rw [if_neg h1, if_pos h2, if_pos h3, zero_add]
            have hId : (x.1 - m.1) * (b.2 - m.2) - (b.1 - m.1) * (x.2 - m.2) =
                (1 - t) * ((x.1 - a.1) * (b.2 - a.2) - (b.1 - a.1) * (x.2 - a.2)) := by
              rw [hm1, hm2]; ring
            have hIff : ((x.1 - m.1) * (b.2 - m.2) < (b.1 - m.1) * (x.2 - m.2)) ↔
                ((x.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (x.2 - a.2)) := by
              constructor <;> intro h <;> nlinarith [hId]
            simp only [hIff]
          · have h1 : ¬ (a.2 ≤ x.2 ∧ x.2 < m.2) := fun h => by linarith
            have h2 : ¬ (m.2 ≤ x.2 ∧ x.2 < b.2) := fun h => by linarith
            have h3 : ¬ (a.2 ≤ x.2 ∧ x.2 < b.2) := fun h => by linarith
            rw [if_neg h1, if_neg h2, if_neg h3, add_zero]
    intro a b m x hm
    rw [segment_eq_image] at hm
    rcases hm with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    dsimp only
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simp [hSelf]
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · simp [hSelf]
      · rcases lt_trichotomy a.2 b.2 with hab | hab | hba
        · exact hUp a b x t ht0' ht1' hab
        · have hHoriz : ∀ u v : ℝ × ℝ, u.2 = v.2 → edgeCrossInt u v x = 0 := by
            intro u v huv; unfold edgeCrossInt; split_ifs <;> linarith
          have hm2 : ((1 - t) • a + t • b).2 = a.2 := by
            change (1 - t) * a.2 + t * b.2 = a.2
            rw [hab]; ring
          rw [hHoriz a _ hm2.symm, hHoriz _ b (hm2.trans hab), hHoriz a b hab]
          rfl
        · have hSwap : (1 - (1 - t)) • b + (1 - t) • a = (1 - t) • a + t • b := by
            ext <;> simp <;> ring
          have hRev := hUp b a x (1 - t) (by linarith) (by linarith) hba
          dsimp only at hRev
          rw [hSwap] at hRev
          rw [hAnti _ b x, hAnti a _ x, hAnti a b x] at hRev
          omega
  have hConstAndJump :
      (∀ (Q : List (ℝ × ℝ)), 3 ≤ Q.length →
        ∀ (S : Set (ℝ × ℝ)), IsPreconnected S → Disjoint S (polyEdgeSet2D Q) →
          ∀ x₀ ∈ S, ∀ x₁ ∈ S, wRay Q x₀ = wRay Q x₁) ∧
      (∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q → ∀ i : Fin Q.length,
        let a := Q[i.val]'i.isLt
        let b := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let mid := ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b)
        let nL := (-(b.2 - a.2), b.1 - a.1)
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
          mid + δ • nL ∉ polyEdgeSet2D Q ∧
          mid - δ • nL ∉ polyEdgeSet2D Q ∧
          wRay Q (mid + δ • nL) - wRay Q (mid - δ • nL) = 1) := by
    let psi (p x₀ : ℝ × ℝ) : ℤ := if p.2 = x₀.2 ∧ x₀.1 < p.1 then 1 else 0
    have hPsiZero : ∀ p x₀ : ℝ × ℝ, p.2 ≠ x₀.2 → psi p x₀ = 0 :=
      fun p x₀ hne => if_neg (fun hc => hne hc.1)
    have hSegOpen : ∀ a b x₀ : ℝ × ℝ, x₀ ∉ segment ℝ a b →
        ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ × ℝ, |y.1 - x₀.1| < r → |y.2 - x₀.2| < r →
          y ∉ segment ℝ a b := by
      intro a b x₀ hx₀
      have hCont : Continuous (fun θ : ℝ => (1 - θ) • a + θ • b) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hComp : IsCompact (segment ℝ a b) := by
        rw [segment_eq_image]
        exact isCompact_Icc.image hCont
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hComp.isClosed.isOpen_compl x₀ hx₀
      refine ⟨r, hr, fun y hy1 hy2 hy_mem => hball ?_ hy_mem⟩
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_lt_iff]
      exact ⟨hy1, hy2⟩
    have hPsiUp : ∀ a b x₀ : ℝ × ℝ, a.2 < b.2 → x₀ ∉ segment ℝ a b →
        ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ × ℝ, |y.1 - x₀.1| < r → |y.2 - x₀.2| < r →
          edgeCrossInt a b y - edgeCrossInt a b x₀ =
            if y.2 < x₀.2 then psi b x₀ - psi a x₀ else 0 := by
      intro a b x₀ hab hx₀
      let dy : ℝ := b.2 - a.2
      let dx : ℝ := b.1 - a.1
      have hdy : 0 < dy := by dsimp [dy]; linarith
      rcases lt_trichotomy x₀.2 a.2 with hxa_lt | hxa_eq | hxa_gt
      · refine ⟨a.2 - x₀.2, by linarith, fun y hy1 hy2 => ?_⟩
        obtain ⟨_, hy2_hi⟩ := abs_lt.mp hy2
        have h1 : ¬ (a.2 ≤ y.2 ∧ y.2 < b.2) := fun h => by linarith
        have h2 : ¬ (a.2 ≤ x₀.2 ∧ x₀.2 < b.2) := fun h => by linarith
        have hpa : psi a x₀ = 0 := hPsiZero a x₀ (by linarith)
        have hpb : psi b x₀ = 0 := hPsiZero b x₀ (by linarith)
        rw [hCrossUp a b y hab, hCrossUp a b x₀ hab, if_neg h1, if_neg h2, hpa, hpb, sub_zero, ite_self]
      · have hpb : psi b x₀ = 0 := hPsiZero b x₀ (by linarith)
        have hx₀_ne_a : x₀.1 ≠ a.1 := by
          intro h1
          exact hx₀ (by rw [Prod.ext h1 hxa_eq]; exact left_mem_segment ℝ a b)
        let d : ℝ := |x₀.1 - a.1|
        have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hx₀_ne_a)
        let r : ℝ := min (min dy (d / 2)) (d * dy / (2 * (|dx| + 1)))
        have hr : 0 < r := by positivity
        have hx₀_val : edgeCrossInt a b x₀ = psi a x₀ := by
          rw [hCrossUp a b x₀ hab]
          have hc : a.2 ≤ x₀.2 ∧ x₀.2 < b.2 := ⟨le_of_eq hxa_eq.symm, by linarith⟩
          have hiff : ((x₀.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (x₀.2 - a.2)) ↔ x₀.1 < a.1 := by
            rw [hxa_eq, sub_self, mul_zero]
            exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
          dsimp [psi]
          rw [if_pos hc]
          simp only [hiff]
          simp only [hxa_eq.symm, true_and]
        refine ⟨r, hr, fun y hy1 hy2 => ?_⟩
        obtain ⟨hy1_lo, hy1_hi⟩ := abs_lt.mp hy1
        obtain ⟨hy2_lo, hy2_hi⟩ := abs_lt.mp hy2
        have hr1 : r ≤ dy := le_trans (min_le_left _ _) (min_le_left _ _)
        have hr2 : r ≤ d / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hr3 : r * (2 * (|dx| + 1)) ≤ d * dy :=
          (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
        rw [hx₀_val, hpb, zero_sub]
        by_cases hy_lt : y.2 < x₀.2
        · have h1 : ¬ (a.2 ≤ y.2 ∧ y.2 < b.2) := fun h => by linarith
          rw [hCrossUp a b y hab, if_neg h1, if_pos hy_lt, zero_sub]
        · have hy_ge : x₀.2 ≤ y.2 := le_of_not_gt hy_lt
          have hc : a.2 ≤ y.2 ∧ y.2 < b.2 := ⟨by linarith, by dsimp [dy] at hr1; linarith⟩
          have hya_nonneg : 0 ≤ y.2 - a.2 := by linarith
          have hya_lt : y.2 - a.2 < r := by linarith
          have hdx_abs : |dx * (y.2 - a.2)| < d * dy / 2 := by
            rw [abs_mul, abs_of_nonneg hya_nonneg]
            nlinarith [abs_nonneg dx]
          obtain ⟨hdx_lo, hdx_hi⟩ := abs_lt.mp hdx_abs
          have hiff : ((y.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (y.2 - a.2)) ↔ x₀.1 < a.1 := by
            change (y.1 - a.1) * dy < dx * (y.2 - a.2) ↔ x₀.1 < a.1
            rcases lt_or_gt_of_ne hx₀_ne_a with hlt | hgt
            · have hd_eq : d = a.1 - x₀.1 := by dsimp [d]; rw [abs_of_neg (by linarith)]; ring
              have hleft : (y.1 - a.1) * dy < -(d * dy / 2) := by nlinarith
              exact ⟨fun _ => hlt, fun _ => by linarith⟩
            · have hd_eq : d = x₀.1 - a.1 := by dsimp [d]; exact abs_of_pos (by linarith)
              have hleft : d * dy / 2 < (y.1 - a.1) * dy := by nlinarith
              exact ⟨fun h => by linarith, fun h => absurd h (by linarith)⟩
          rw [hCrossUp a b y hab, if_pos hc, if_neg hy_lt]
          dsimp [psi]
          simp only [hiff]
          simp only [hxa_eq.symm, true_and, sub_self]
      · rcases lt_trichotomy x₀.2 b.2 with hxb_lt | hxb_eq | hxb_gt
        · have hpa : psi a x₀ = 0 := hPsiZero a x₀ (by linarith)
          have hpb : psi b x₀ = 0 := hPsiZero b x₀ (by linarith)
          let F (z : ℝ × ℝ) : ℝ := (z.1 - a.1) * dy - dx * (z.2 - a.2)
          have hF0 : F x₀ ≠ 0 := by
            intro hEq
            apply hx₀
            rw [segment_eq_image]
            let t : ℝ := (x₀.2 - a.2) / dy
            refine ⟨t, ⟨div_nonneg (by linarith) hdy.le, (div_le_one hdy).mpr (by dsimp [dy]; linarith)⟩, ?_⟩
            ext
            · change (1 - t) * a.1 + t * b.1 = x₀.1
              dsimp [t, dy, dx] at hEq ⊢
              field_simp [hdy.ne']
              linarith
            · change (1 - t) * a.2 + t * b.2 = x₀.2
              dsimp [t, dy]
              field_simp [hdy.ne']
              ring
          have hFabs : 0 < |F x₀| := abs_pos.mpr hF0
          let r : ℝ := min (min (x₀.2 - a.2) (b.2 - x₀.2)) (|F x₀| / (2 * (|dx| + dy + 1)))
          have hr : 0 < r := by
            refine lt_min (lt_min (by linarith) (by linarith)) ?_
            positivity
          refine ⟨r, hr, fun y hy1 hy2 => ?_⟩
          have hr1 : r ≤ x₀.2 - a.2 := le_trans (min_le_left _ _) (min_le_left _ _)
          have hr2 : r ≤ b.2 - x₀.2 := le_trans (min_le_left _ _) (min_le_right _ _)
          have hr3 : r * (2 * (|dx| + dy + 1)) ≤ |F x₀| :=
            (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
          obtain ⟨hy2_lo, hy2_hi⟩ := abs_lt.mp hy2
          have hcy : a.2 ≤ y.2 ∧ y.2 < b.2 := ⟨by linarith, by linarith⟩
          have hcx : a.2 ≤ x₀.2 ∧ x₀.2 < b.2 := ⟨by linarith, hxb_lt⟩
          have hDiff : |F y - F x₀| < |F x₀| / 2 := by
            have hSub : F y - F x₀ = (y.1 - x₀.1) * dy - dx * (y.2 - x₀.2) := by
              dsimp [F]; ring
            rw [hSub]
            have htri : |(y.1 - x₀.1) * dy - dx * (y.2 - x₀.2)| ≤
                |y.1 - x₀.1| * dy + |dx| * |y.2 - x₀.2| := by
              calc |(y.1 - x₀.1) * dy - dx * (y.2 - x₀.2)|
                  ≤ |(y.1 - x₀.1) * dy| + |dx * (y.2 - x₀.2)| := abs_sub _ _
                _ = |y.1 - x₀.1| * dy + |dx| * |y.2 - x₀.2| := by
                    rw [abs_mul, abs_mul, abs_of_pos hdy]
            nlinarith [abs_nonneg dx, abs_nonneg (y.2 - x₀.2)]
          obtain ⟨hd_lo, hd_hi⟩ := abs_lt.mp hDiff
          have hiff : ((y.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (y.2 - a.2)) ↔
              ((x₀.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (x₀.2 - a.2)) := by
            have h1 : ((y.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (y.2 - a.2)) ↔ F y < 0 := by
              dsimp [F, dy, dx]; constructor <;> intro h <;> linarith
            have h2 : ((x₀.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (x₀.2 - a.2)) ↔ F x₀ < 0 := by
              dsimp [F, dy, dx]; constructor <;> intro h <;> linarith
            rw [h1, h2]
            rcases lt_or_gt_of_ne hF0 with hneg | hpos
            · have habs : |F x₀| = -F x₀ := abs_of_neg hneg
              exact ⟨fun _ => hneg, fun _ => by linarith⟩
            · have habs : |F x₀| = F x₀ := abs_of_pos hpos
              exact ⟨fun h => by linarith, fun h => absurd h (by linarith)⟩
          rw [hCrossUp a b y hab, hCrossUp a b x₀ hab, if_pos hcy, if_pos hcx, hpa, hpb]
          simp only [hiff, sub_self, ite_self]
        · have hpa : psi a x₀ = 0 := hPsiZero a x₀ (by linarith)
          have hx₀_ne_b : x₀.1 ≠ b.1 := by
            intro h1
            exact hx₀ (by rw [Prod.ext h1 hxb_eq]; exact right_mem_segment ℝ a b)
          let d : ℝ := |x₀.1 - b.1|
          have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hx₀_ne_b)
          let r : ℝ := min (min dy (d / 2)) (d * dy / (2 * (|dx| + 1)))
          have hr : 0 < r := by positivity
          have hx₀_val : edgeCrossInt a b x₀ = 0 := by
            rw [hCrossUp a b x₀ hab, if_neg (fun h => by linarith)]
          refine ⟨r, hr, fun y hy1 hy2 => ?_⟩
          obtain ⟨hy1_lo, hy1_hi⟩ := abs_lt.mp hy1
          obtain ⟨hy2_lo, hy2_hi⟩ := abs_lt.mp hy2
          have hr1 : r ≤ dy := le_trans (min_le_left _ _) (min_le_left _ _)
          have hr2 : r ≤ d / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
          have hr3 : r * (2 * (|dx| + 1)) ≤ d * dy :=
            (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
          rw [hx₀_val, hpa, sub_zero, sub_zero]
          by_cases hy_lt : y.2 < x₀.2
          · have hc : a.2 ≤ y.2 ∧ y.2 < b.2 := ⟨by dsimp [dy] at hr1; linarith, by linarith⟩
            have hyb_pos : 0 < b.2 - y.2 := by linarith
            have hyb_lt : b.2 - y.2 < r := by linarith
            have hdx_abs : |dx * (y.2 - b.2)| < d * dy / 2 := by
              have habs_yb : |y.2 - b.2| = b.2 - y.2 := by
                rw [abs_of_neg (by linarith)]; ring
              rw [abs_mul, habs_yb]
              nlinarith [abs_nonneg dx]
            obtain ⟨hdx_lo, hdx_hi⟩ := abs_lt.mp hdx_abs
            have hShift : (y.1 - a.1) * (b.2 - a.2) - (b.1 - a.1) * (y.2 - a.2) =
                (y.1 - b.1) * dy - dx * (y.2 - b.2) := by
              dsimp [dy, dx]; ring
            have hiff : ((y.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (y.2 - a.2)) ↔ x₀.1 < b.1 := by
              have h1 : ((y.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (y.2 - a.2)) ↔
                  (y.1 - b.1) * dy < dx * (y.2 - b.2) := by
                constructor <;> intro h <;> linarith [hShift]
              rw [h1]
              rcases lt_or_gt_of_ne hx₀_ne_b with hlt | hgt
              · have hd_eq : d = b.1 - x₀.1 := by dsimp [d]; rw [abs_of_neg (by linarith)]; ring
                have hleft : (y.1 - b.1) * dy < -(d * dy / 2) := by nlinarith
                exact ⟨fun _ => hlt, fun _ => by linarith⟩
              · have hd_eq : d = x₀.1 - b.1 := by dsimp [d]; exact abs_of_pos (by linarith)
                have hleft : d * dy / 2 < (y.1 - b.1) * dy := by nlinarith
                exact ⟨fun h => by linarith, fun h => absurd h (by linarith)⟩
            rw [hCrossUp a b y hab, if_pos hc, if_pos hy_lt]
            dsimp [psi]
            simp only [hiff]
            simp only [hxb_eq.symm, true_and]
          · have hc : ¬ (a.2 ≤ y.2 ∧ y.2 < b.2) := fun h => by linarith
            rw [hCrossUp a b y hab, if_neg hc, if_neg hy_lt]
        · refine ⟨x₀.2 - b.2, by linarith, fun y hy1 hy2 => ?_⟩
          obtain ⟨hy2_lo, _⟩ := abs_lt.mp hy2
          have h1 : ¬ (a.2 ≤ y.2 ∧ y.2 < b.2) := fun h => by linarith
          have h2 : ¬ (a.2 ≤ x₀.2 ∧ x₀.2 < b.2) := fun h => by linarith
          have hpa : psi a x₀ = 0 := hPsiZero a x₀ (by linarith)
          have hpb : psi b x₀ = 0 := hPsiZero b x₀ (by linarith)
          rw [hCrossUp a b y hab, hCrossUp a b x₀ hab, if_neg h1, if_neg h2, hpa, hpb, sub_zero, ite_self]
    have hEdgeLocal : ∀ a b x₀ : ℝ × ℝ, x₀ ∉ segment ℝ a b →
        ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x₀ r,
          y ∉ segment ℝ a b ∧
          edgeCrossInt a b y - edgeCrossInt a b x₀ =
            if y.2 < x₀.2 then psi b x₀ - psi a x₀ else 0 := by
      intro a b x₀ hx₀
      obtain ⟨r_seg, hr_seg, hseg⟩ := hSegOpen a b x₀ hx₀
      have hPsiGen : ∃ r_alg : ℝ, 0 < r_alg ∧ ∀ y : ℝ × ℝ,
          |y.1 - x₀.1| < r_alg → |y.2 - x₀.2| < r_alg →
            edgeCrossInt a b y - edgeCrossInt a b x₀ =
              if y.2 < x₀.2 then psi b x₀ - psi a x₀ else 0 := by
        rcases lt_trichotomy a.2 b.2 with hab | hab | hba
        · exact hPsiUp a b x₀ hab hx₀
        · refine ⟨1, zero_lt_one, fun y _ _ => ?_⟩
          have hHoriz : ∀ z : ℝ × ℝ, edgeCrossInt a b z = 0 := by
            intro z; unfold edgeCrossInt; split_ifs <;> linarith
          rw [hHoriz y, hHoriz x₀, sub_self]
          have hPsiEq : psi b x₀ = psi a x₀ := by
            by_cases hax : a.2 = x₀.2
            · have hbx : b.2 = x₀.2 := hab.symm.trans hax
              dsimp [psi]
              simp only [hax, hbx, true_and]
              by_cases h1 : x₀.1 < b.1 <;> by_cases h2 : x₀.1 < a.1
              · simp [h1, h2]
              · exfalso
                have h2' : a.1 ≤ x₀.1 := le_of_not_gt h2
                apply hx₀
                rw [segment_eq_image]
                have hba1 : 0 < b.1 - a.1 := by linarith
                let t : ℝ := (x₀.1 - a.1) / (b.1 - a.1)
                refine ⟨t, ⟨div_nonneg (by linarith) hba1.le, (div_le_one hba1).mpr (by linarith)⟩, ?_⟩
                ext
                · change (1 - t) * a.1 + t * b.1 = x₀.1
                  dsimp [t]; field_simp [hba1.ne']; ring
                · change (1 - t) * a.2 + t * b.2 = x₀.2
                  rw [hax, hbx]; ring
              · exfalso
                have h1' : b.1 ≤ x₀.1 := le_of_not_gt h1
                apply hx₀
                rw [segment_eq_image]
                have hab1 : 0 < a.1 - b.1 := by linarith
                let t : ℝ := (a.1 - x₀.1) / (a.1 - b.1)
                refine ⟨t, ⟨div_nonneg (by linarith) hab1.le, (div_le_one hab1).mpr (by linarith)⟩, ?_⟩
                ext
                · change (1 - t) * a.1 + t * b.1 = x₀.1
                  dsimp [t]; field_simp [hab1.ne']; ring
                · change (1 - t) * a.2 + t * b.2 = x₀.2
                  rw [hax, hbx]; ring
              · simp [h1, h2]
            · have hbx : b.2 ≠ x₀.2 := fun h => hax (hab.trans h)
              dsimp [psi]; simp [hax, hbx]
          rw [hPsiEq, sub_self, ite_self]
        · have hx₀' : x₀ ∉ segment ℝ b a := by rwa [segment_symm]
          obtain ⟨r_alg, hr_alg, halg⟩ := hPsiUp b a x₀ hba hx₀'
          refine ⟨r_alg, hr_alg, fun y hy1 hy2 => ?_⟩
          have h := halg y hy1 hy2
          rw [hAnti b a y, hAnti b a x₀]
          split_ifs at h ⊢ <;> omega
      obtain ⟨r_alg, hr_alg, halg⟩ := hPsiGen
      refine ⟨min r_seg r_alg, lt_min hr_seg hr_alg, fun y hy => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hy
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_lt_iff, lt_min_iff] at hy
      exact ⟨hseg y hy.1.1 hy.1.2, halg y hy.2.1 hy.2.2⟩
    let cycEquiv (M : ℕ) (hM : 0 < M) : Fin M ≃ Fin M := {
      toFun := fun i => ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩
      invFun := fun j => ⟨(j.val + M - 1) % M, Nat.mod_lt _ hM⟩
      left_inv := fun i => by
        ext; dsimp only
        by_cases h : i.val + 1 = M
        · rw [h, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hlt : i.val + 1 < M := by omega
          rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + M - 1 = i.val + M by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun j => by
        ext; dsimp only
        by_cases h : j.val = 0
        · have hinner : (j.val + M - 1) % M = M - 1 := by
            rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hinner, show M - 1 + 1 = M by omega, Nat.mod_self, h]
        · have hinner : (j.val + M - 1) % M = j.val - 1 := by
            rw [show j.val + M - 1 = (j.val - 1) + M by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hinner, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
    }
    have hCycSum : ∀ (M : ℕ) (hM : 0 < M) (g : Fin M → ℤ),
        ∑ i : Fin M, (g (cycEquiv M hM i) - g i) = 0 := by
      intro M hM g
      rw [Finset.sum_sub_distrib, Equiv.sum_comp (cycEquiv M hM) g, sub_self]
    constructor
    · intro Q hM3 S hPre hDisj x₀ hx₀ x₁ hx₁
      have hM_pos : 0 < Q.length := by omega
      let e : Fin Q.length ≃ Fin Q.length := cycEquiv Q.length hM_pos
      have he_sum : ∀ g : Fin Q.length → ℤ, ∑ i : Fin Q.length, (g (e i) - g i) = 0 :=
        hCycSum Q.length hM_pos
      have hwRaySum : ∀ z : ℝ × ℝ, wRay Q z =
          ∑ i : Fin Q.length, edgeCrossInt (Q[i.val]'i.isLt) (Q[(e i).val]'(e i).isLt) z := by
        intro z
        unfold wRay
        rw [← Fin.sum_univ_def]
        rfl
      have hLocalConst : ∀ z₀ : ℝ × ℝ, z₀ ∉ polyEdgeSet2D Q →
          ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball z₀ r,
            y ∉ polyEdgeSet2D Q ∧ wRay Q y = wRay Q z₀ := by
        intro z₀ hz₀
        have hz₀_seg : ∀ i : Fin Q.length,
            z₀ ∉ segment ℝ (Q[i.val]'i.isLt) (Q[(e i).val]'(e i).isLt) := by
          intro i hmem
          apply hz₀
          rw [polyEdgeSet2D, Set.mem_iUnion]
          exact ⟨i, hmem⟩
        choose rF hrF_pos hrF using fun i : Fin Q.length =>
          hEdgeLocal (Q[i.val]'i.isLt) (Q[(e i).val]'(e i).isLt) z₀ (hz₀_seg i)
        obtain ⟨i₀, _, hi₀_min⟩ :=
          Finset.exists_min_image Finset.univ rF ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
        refine ⟨rF i₀, hrF_pos i₀, fun y hy => ?_⟩
        have hy_i : ∀ i : Fin Q.length, y ∈ Metric.ball z₀ (rF i) :=
          fun i => Metric.ball_subset_ball (hi₀_min i (Finset.mem_univ i)) hy
        refine ⟨?_, ?_⟩
        · intro hy_mem
          rw [polyEdgeSet2D, Set.mem_iUnion] at hy_mem
          rcases hy_mem with ⟨i, hi⟩
          exact (hrF i y (hy_i i)).1 hi
        · have hDiff : wRay Q y - wRay Q z₀ = 0 := by
            rw [hwRaySum y, hwRaySum z₀, ← Finset.sum_sub_distrib]
            have hTerm : ∀ i ∈ (Finset.univ : Finset (Fin Q.length)),
                edgeCrossInt (Q[i.val]'i.isLt) (Q[(e i).val]'(e i).isLt) y -
                  edgeCrossInt (Q[i.val]'i.isLt) (Q[(e i).val]'(e i).isLt) z₀ =
                if y.2 < z₀.2 then
                  psi (Q[(e i).val]'(e i).isLt) z₀ - psi (Q[i.val]'i.isLt) z₀
                else 0 :=
              fun i _ => (hrF i y (hy_i i)).2
            rw [Finset.sum_congr rfl hTerm]
            by_cases hylt : y.2 < z₀.2
            · simp only [hylt, ↓reduceIte]
              exact he_sum (fun i => psi (Q[i.val]'i.isLt) z₀)
            · simp only [hylt, ↓reduceIte, Finset.sum_const_zero]
          omega
      let k : ℤ := wRay Q x₀
      let U : Set (ℝ × ℝ) := {z | z ∉ polyEdgeSet2D Q ∧ wRay Q z = k}
      let V : Set (ℝ × ℝ) := {z | z ∉ polyEdgeSet2D Q ∧ wRay Q z ≠ k}
      have hOpenU : IsOpen U := by
        rw [Metric.isOpen_iff]
        rintro z ⟨hz_not, hz_eq⟩
        obtain ⟨r, hr, hball⟩ := hLocalConst z hz_not
        refine ⟨r, hr, fun y hy => ⟨(hball y hy).1, ?_⟩⟩
        rw [(hball y hy).2]
        exact hz_eq
      have hOpenV : IsOpen V := by
        rw [Metric.isOpen_iff]
        rintro z ⟨hz_not, hz_ne⟩
        obtain ⟨r, hr, hball⟩ := hLocalConst z hz_not
        refine ⟨r, hr, fun y hy => ⟨(hball y hy).1, ?_⟩⟩
        rw [(hball y hy).2]
        exact hz_ne
      have hDisjUV : Disjoint U V :=
        Set.disjoint_left.mpr fun z hU hV => hV.2 hU.2
      have hSubUV : S ⊆ U ∪ V := by
        intro z hz
        have hz_not : z ∉ polyEdgeSet2D Q := Set.disjoint_left.mp hDisj hz
        rcases eq_or_ne (wRay Q z) k with hEq | hNe
        · exact Or.inl ⟨hz_not, hEq⟩
        · exact Or.inr ⟨hz_not, hNe⟩
      have hNonemp : (S ∩ U).Nonempty :=
        ⟨x₀, hx₀, Set.disjoint_left.mp hDisj hx₀, rfl⟩
      have hSubU : S ⊆ U :=
        hPre.subset_left_of_subset_union hOpenU hOpenV hDisjUV hSubUV hNonemp
      exact (hSubU hx₁).2.symm
    · intro Q hSimp i a b mid nL
      rcases hSimp with ⟨hM3, hNeAdj, hInterAdj, hDisjNonAdj⟩
      have hM_pos : 0 < Q.length := by omega
      let e : Fin Q.length ≃ Fin Q.length := cycEquiv Q.length hM_pos
      have he_val : ∀ j : Fin Q.length, (e j).val = (j.val + 1) % Q.length := fun _ => rfl
      have he_sum : ∀ g : Fin Q.length → ℤ, ∑ j : Fin Q.length, (g (e j) - g j) = 0 :=
        hCycSum Q.length hM_pos
      have hab_ne : a ≠ b := hNeAdj i
      let L2 : ℝ := (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2
      have hL2 : 0 < L2 := by
        by_contra hle
        have hle' : L2 ≤ 0 := le_of_not_gt hle
        have h1 : b.1 - a.1 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
        have h2 : b.2 - a.2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
        exact hab_ne (Prod.ext (by linarith) (by linarith))
      have hmid_fst : mid.1 = (a.1 + b.1) / 2 := by change (1 / 2 : ℝ) * a.1 + (1 / 2 : ℝ) * b.1 = _; ring
      have hmid_snd : mid.2 = (a.2 + b.2) / 2 := by change (1 / 2 : ℝ) * a.2 + (1 / 2 : ℝ) * b.2 = _; ring
      have hmid_seg : mid ∈ segment ℝ a b := by
        rw [segment_eq_image]
        refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        ext <;> simp [hmid_fst, hmid_snd] <;> ring
      have hmid_ne_a : mid ≠ a := by
        intro hEq
        have h1 : mid.1 = a.1 := congrArg Prod.fst hEq
        have h2 : mid.2 = a.2 := congrArg Prod.snd hEq
        rw [hmid_fst] at h1; rw [hmid_snd] at h2
        exact hab_ne (Prod.ext (by linarith) (by linarith))
      have hmid_ne_b : mid ≠ b := by
        intro hEq
        have h1 : mid.1 = b.1 := congrArg Prod.fst hEq
        have h2 : mid.2 = b.2 := congrArg Prod.snd hEq
        rw [hmid_fst] at h1; rw [hmid_snd] at h2
        exact hab_ne (Prod.ext (by linarith) (by linarith))
      have hNormAvoidSelf : ∀ s : ℝ, s ≠ 0 → mid + s • nL ∉ segment ℝ a b := by
        intro s hs hmem
        rw [segment_eq_image] at hmem
        rcases hmem with ⟨t, _, htEq⟩
        have h1 : (1 - t) * a.1 + t * b.1 = mid.1 + s * nL.1 := congrArg Prod.fst htEq
        have h2 : (1 - t) * a.2 + t * b.2 = mid.2 + s * nL.2 := congrArg Prod.snd htEq
        rw [hmid_fst] at h1; rw [hmid_snd] at h2
        dsimp [nL] at h1 h2
        have hOrth : s * L2 = 0 := by
          dsimp [L2]
          linear_combination (b.2 - a.2) * h1 - (b.1 - a.1) * h2
        rcases mul_eq_zero.mp hOrth with hs0 | hL20
        · exact hs hs0
        · linarith
      have hGetEq : ∀ (u v : ℕ) (hu : u < Q.length) (hv : v < Q.length),
          u = v → Q[u]'hu = Q[v]'hv := by
        rintro u _ hu _ rfl; rfl
      have hModAdd1 : ∀ k : ℕ, ((k + 1) % Q.length + 1) % Q.length = (k + 2) % Q.length := by
        intro k
        rw [Nat.mod_add_mod]
      have hMidAvoidOther : ∀ j : Fin Q.length, j ≠ i →
          mid ∉ segment ℝ (Q[j.val]'j.isLt) (Q[(e j).val]'(e j).isLt) := by
        intro j hji hmem
        have hj_val : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
        by_cases h1 : (i.val + 1) % Q.length = j.val
        · have hej : (e j).val = (i.val + 2) % Q.length := by
            rw [he_val, ← h1, hModAdd1]
          have hmem' : mid ∈ segment ℝ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos))
              (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ hM_pos)) := by
            rw [hGetEq _ _ _ _ h1, hGetEq _ _ _ _ hej.symm]
            exact hmem
          have hin := hInterAdj i ⟨hmid_seg, hmem'⟩
          exact hmid_ne_b (Set.mem_singleton_iff.mp hin)
        · by_cases h2 : (j.val + 1) % Q.length = i.val
          · have hej2 : (j.val + 2) % Q.length = (i.val + 1) % Q.length := by
              rw [← hModAdd1, h2]
            have hmem1 : mid ∈ segment ℝ (Q[j.val]'j.isLt)
                (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos)) := by
              rw [hGetEq _ _ _ _ (he_val j).symm]
              exact hmem
            have hmem2 : mid ∈ segment ℝ (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos))
                (Q[(j.val + 2) % Q.length]'(Nat.mod_lt _ hM_pos)) := by
              rw [hGetEq _ _ _ _ h2, hGetEq _ _ _ _ hej2]
              exact hmid_seg
            have hin := hInterAdj j ⟨hmem1, hmem2⟩
            have hmid_eq : mid = Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos) :=
              Set.mem_singleton_iff.mp hin
            apply hmid_ne_a
            rw [hmid_eq]
            exact hGetEq _ _ _ _ h2
          · have hdisj := hDisjNonAdj i j hj_val h1 h2
            have hmem' : mid ∈ segment ℝ (Q[j.val]'j.isLt)
                (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos)) := by
              rw [hGetEq _ _ _ _ (he_val j).symm]
              exact hmem
            exact Set.disjoint_left.mp hdisj hmid_seg hmem'
      have hExOther : ∀ j : Fin Q.length,
          ∃ r : ℝ, 0 < r ∧ (j ≠ i → ∀ y ∈ Metric.ball mid r,
            y ∉ segment ℝ (Q[j.val]'j.isLt) (Q[(e j).val]'(e j).isLt) ∧
            edgeCrossInt (Q[j.val]'j.isLt) (Q[(e j).val]'(e j).isLt) y -
              edgeCrossInt (Q[j.val]'j.isLt) (Q[(e j).val]'(e j).isLt) mid =
              if y.2 < mid.2 then
                psi (Q[(e j).val]'(e j).isLt) mid - psi (Q[j.val]'j.isLt) mid
              else 0) := by
        intro j
        by_cases hji : j = i
        · exact ⟨1, zero_lt_one, fun h => absurd hji h⟩
        · obtain ⟨r, hr, hball⟩ :=
            hEdgeLocal (Q[j.val]'j.isLt) (Q[(e j).val]'(e j).isLt) mid (hMidAvoidOther j hji)
          exact ⟨r, hr, fun _ => hball⟩
      choose rO hrO_pos hrO using hExOther
      obtain ⟨j₀, _, hj₀_min⟩ :=
        Finset.exists_min_image Finset.univ rO ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
      let r_other : ℝ := rO j₀
      have hr_other : 0 < r_other := hrO_pos j₀
      have hwRaySplit : ∀ z ∈ Metric.ball mid r_other,
          (∀ j : Fin Q.length, j ≠ i →
            z ∉ segment ℝ (Q[j.val]'j.isLt) (Q[(e j).val]'(e j).isLt)) ∧
          wRay Q z - (∑ j ∈ Finset.univ.erase i,
            edgeCrossInt (Q[j.val]'j.isLt) (Q[(e j).val]'(e j).isLt) mid) =
            edgeCrossInt a b z + (if z.2 < mid.2 then psi a mid - psi b mid else 0) := by
        intro z hz
        have hz_j : ∀ j : Fin Q.length, z ∈ Metric.ball mid (rO j) :=
          fun j => Metric.ball_subset_ball (hj₀_min j (Finset.mem_univ j)) hz
        refine ⟨fun j hji => (hrO j hji z (hz_j j)).1, ?_⟩
        have hw : wRay Q z = edgeCrossInt a b z +
            ∑ j ∈ Finset.univ.erase i,
              edgeCrossInt (Q[j.val]'j.isLt) (Q[(e j).val]'(e j).isLt) z := by
          have hw0 : wRay Q z =
              ∑ k : Fin Q.length, edgeCrossInt (Q[k.val]'k.isLt) (Q[(e k).val]'(e k).isLt) z := by
            unfold wRay
            rw [← Fin.sum_univ_def]
            rfl
          rw [hw0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          rfl
        have hPsiErase : ∑ j ∈ Finset.univ.erase i,
            (psi (Q[(e j).val]'(e j).isLt) mid - psi (Q[j.val]'j.isLt) mid) =
            psi a mid - psi b mid := by
          have hTot := he_sum (fun k => psi (Q[k.val]'k.isLt) mid)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hTot
          have hi_term : psi (Q[(e i).val]'(e i).isLt) mid - psi (Q[i.val]'i.isLt) mid =
              psi b mid - psi a mid := rfl
          rw [hi_term] at hTot
          omega
        have hSumDiff : (∑ j ∈ Finset.univ.erase i,
            edgeCrossInt (Q[j.val]'j.isLt) (Q[(e j).val]'(e j).isLt) z) -
            (∑ j ∈ Finset.univ.erase i,
            edgeCrossInt (Q[j.val]'j.isLt) (Q[(e j).val]'(e j).isLt) mid) =
            if z.2 < mid.2 then psi a mid - psi b mid else 0 := by
          rw [← Finset.sum_sub_distrib]
          have hCong : ∀ j ∈ Finset.univ.erase i,
              edgeCrossInt (Q[j.val]'j.isLt) (Q[(e j).val]'(e j).isLt) z -
                edgeCrossInt (Q[j.val]'j.isLt) (Q[(e j).val]'(e j).isLt) mid =
                if z.2 < mid.2 then
                  psi (Q[(e j).val]'(e j).isLt) mid - psi (Q[j.val]'j.isLt) mid
                else 0 :=
            fun j hj => (hrO j (Finset.ne_of_mem_erase hj) z (hz_j j)).2
          rw [Finset.sum_congr rfl hCong]
          by_cases hlt : z.2 < mid.2
          · simp only [hlt, ↓reduceIte, hPsiErase]
          · simp only [hlt, ↓reduceIte, Finset.sum_const_zero]
        omega
      let Kn : ℝ := |b.2 - a.2| + |b.1 - a.1| + 1
      have hKn : 0 < Kn := by positivity
      let δ_base : ℝ := r_other / Kn
      have hδ_base : 0 < δ_base := div_pos hr_other hKn
      let δ₀ : ℝ := if a.2 = b.2 then δ_base else min δ_base (|b.2 - a.2| / (2 * (|b.1 - a.1| + 1)))
      have hδ₀ : 0 < δ₀ := by
        dsimp [δ₀]
        split_ifs with heq
        · exact hδ_base
        · refine lt_min hδ_base ?_
          have hne : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
          have hpos : 0 < |b.2 - a.2| := abs_pos.mpr hne
          positivity
      refine ⟨δ₀, hδ₀, fun δ hδ_pos hδ_lt => ?_⟩
      have hδ_le_base : δ < δ_base := by
        dsimp [δ₀] at hδ_lt
        split_ifs at hδ_lt with heq
        · exact hδ_lt
        · exact lt_of_lt_of_le hδ_lt (min_le_left _ _)
      have hBall : ∀ s : ℝ, |s| = δ → mid + s • nL ∈ Metric.ball mid r_other := by
        intro s hs
        rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
        simp only [add_sub_cancel_left, Prod.smul_fst, Prod.smul_snd, Real.norm_eq_abs, max_lt_iff]
        have hδKn : δ * Kn < r_other := (lt_div_iff₀ hKn).mp hδ_le_base
        dsimp [nL, Kn] at hδKn ⊢
        rw [abs_mul, abs_mul, hs, abs_neg]
        exact ⟨by nlinarith [abs_nonneg (b.2 - a.2), abs_nonneg (b.1 - a.1)],
               by nlinarith [abs_nonneg (b.2 - a.2), abs_nonneg (b.1 - a.1)]⟩
      let zP : ℝ × ℝ := mid + δ • nL
      let zM : ℝ × ℝ := mid - δ • nL
      have hzM_eq : zM = mid + (-δ) • nL := by
        ext <;> simp [zM] <;> ring
      have hzP_ball : zP ∈ Metric.ball mid r_other := hBall δ (abs_of_pos hδ_pos)
      have hzM_ball : zM ∈ Metric.ball mid r_other := by
        rw [hzM_eq]; exact hBall (-δ) (by rw [abs_neg, abs_of_pos hδ_pos])
      obtain ⟨hzP_other, hzP_w⟩ := hwRaySplit zP hzP_ball
      obtain ⟨hzM_other, hzM_w⟩ := hwRaySplit zM hzM_ball
      have hzP_not : zP ∉ polyEdgeSet2D Q := by
        rw [polyEdgeSet2D, Set.mem_iUnion]
        rintro ⟨j, hj⟩
        by_cases hji : j = i
        · subst hji; exact hNormAvoidSelf δ hδ_pos.ne' hj
        · exact hzP_other j hji hj
      have hzM_not : zM ∉ polyEdgeSet2D Q := by
        rw [polyEdgeSet2D, Set.mem_iUnion]
        rintro ⟨j, hj⟩
        by_cases hji : j = i
        · subst hji
          rw [hzM_eq] at hj
          exact hNormAvoidSelf (-δ) (neg_ne_zero.mpr hδ_pos.ne') hj
        · exact hzM_other j hji hj
      refine ⟨hzP_not, hzM_not, ?_⟩
      have hDiffEq : wRay Q zP - wRay Q zM =
          (edgeCrossInt a b zP - edgeCrossInt a b zM) +
          ((if zP.2 < mid.2 then psi a mid - psi b mid else 0) -
           (if zM.2 < mid.2 then psi a mid - psi b mid else 0)) := by omega
      rw [hDiffEq]
      have hzP1 : zP.1 = (a.1 + b.1) / 2 - δ * (b.2 - a.2) := by
        change mid.1 + δ * nL.1 = _; rw [hmid_fst]; dsimp [nL]; ring
      have hzP2 : zP.2 = (a.2 + b.2) / 2 + δ * (b.1 - a.1) := by
        change mid.2 + δ * nL.2 = _; rw [hmid_snd]
      have hzM1 : zM.1 = (a.1 + b.1) / 2 + δ * (b.2 - a.2) := by
        change mid.1 - δ * nL.1 = _; rw [hmid_fst]; dsimp [nL]; ring
      have hzM2 : zM.2 = (a.2 + b.2) / 2 - δ * (b.1 - a.1) := by
        change mid.2 - δ * nL.2 = _; rw [hmid_snd]
      rcases lt_trichotomy a.2 b.2 with hab2 | hab2 | hba2
      · have heq_false : a.2 ≠ b.2 := ne_of_lt hab2
        have hδ_y : δ < |b.2 - a.2| / (2 * (|b.1 - a.1| + 1)) := by
          dsimp [δ₀] at hδ_lt
          rw [if_neg heq_false] at hδ_lt
          exact lt_of_lt_of_le hδ_lt (min_le_right _ _)
        rw [abs_of_pos (by linarith)] at hδ_y
        have hShiftBnd : δ * |b.1 - a.1| < (b.2 - a.2) / 2 := by
          have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|b.1 - a.1| + 1))).mp hδ_y
          nlinarith [abs_nonneg (b.1 - a.1)]
        have hb1_abs : -(δ * |b.1 - a.1|) ≤ δ * (b.1 - a.1) ∧ δ * (b.1 - a.1) ≤ δ * |b.1 - a.1| := by
          constructor <;> nlinarith [le_abs_self (b.1 - a.1), neg_abs_le (b.1 - a.1)]
        have hpa : psi a mid = 0 := hPsiZero a mid (by linarith)
        have hpb : psi b mid = 0 := hPsiZero b mid (by linarith)
        have hcP : a.2 ≤ zP.2 ∧ zP.2 < b.2 := ⟨by linarith, by linarith⟩
        have hcM : a.2 ≤ zM.2 ∧ zM.2 < b.2 := ⟨by linarith, by linarith⟩
        have hPolyP : (zP.1 - a.1) * (b.2 - a.2) - (b.1 - a.1) * (zP.2 - a.2) = -δ * L2 := by
          rw [hzP1, hzP2]; dsimp [L2]; ring
        have hPolyM : (zM.1 - a.1) * (b.2 - a.2) - (b.1 - a.1) * (zM.2 - a.2) = δ * L2 := by
          rw [hzM1, hzM2]; dsimp [L2]; ring
        have hiltP : (zP.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (zP.2 - a.2) := by nlinarith
        have hiltM : ¬ ((zM.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (zM.2 - a.2)) := by nlinarith
        rw [hCrossUp a b zP hab2, hCrossUp a b zM hab2, if_pos hcP, if_pos hcM,
            if_pos hiltP, if_neg hiltM, hpa, hpb, sub_self, ite_self]
        omega
      · have hHoriz : ∀ z : ℝ × ℝ, edgeCrossInt a b z = 0 := by
          intro z; unfold edgeCrossInt; split_ifs <;> linarith
        rw [hHoriz zP, hHoriz zM]
        have hab1_ne : a.1 ≠ b.1 := fun h1 => hab_ne (Prod.ext h1 hab2)
        have ha_mid2 : a.2 = mid.2 := by rw [hmid_snd, hab2]; ring
        have hb_mid2 : b.2 = mid.2 := by rw [← hab2, ha_mid2]
        rcases lt_or_gt_of_ne hab1_ne with hab1 | hba1
        · have hpa : psi a mid = 0 := by
            dsimp [psi]; simp only [ha_mid2, true_and, ite_eq_right_iff]; intro h; linarith [hmid_fst]
          have hpb : psi b mid = 1 := by
            dsimp [psi]; simp only [hb_mid2, true_and, ite_eq_left_iff, not_lt]; intro h; linarith [hmid_fst]
          have hzP_nlt : ¬ (zP.2 < mid.2) := by rw [hzP2, hmid_snd]; nlinarith
          have hzM_lt : zM.2 < mid.2 := by rw [hzM2, hmid_snd]; nlinarith
          rw [if_neg hzP_nlt, if_pos hzM_lt, hpa, hpb]
          omega
        · have hpa : psi a mid = 1 := by
            dsimp [psi]; simp only [ha_mid2, true_and, ite_eq_left_iff, not_lt]; intro h; linarith [hmid_fst]
          have hpb : psi b mid = 0 := by
            dsimp [psi]; simp only [hb_mid2, true_and, ite_eq_right_iff]; intro h; linarith [hmid_fst]
          have hzP_lt : zP.2 < mid.2 := by rw [hzP2, hmid_snd]; nlinarith
          have hzM_nlt : ¬ (zM.2 < mid.2) := by rw [hzM2, hmid_snd]; nlinarith
          rw [if_pos hzP_lt, if_neg hzM_nlt, hpa, hpb]
          omega
      · have heq_false : a.2 ≠ b.2 := ne_of_gt hba2
        have hδ_y : δ < |b.2 - a.2| / (2 * (|b.1 - a.1| + 1)) := by
          dsimp [δ₀] at hδ_lt
          rw [if_neg heq_false] at hδ_lt
          exact lt_of_lt_of_le hδ_lt (min_le_right _ _)
        have habs_ba : |b.2 - a.2| = a.2 - b.2 := by rw [abs_of_neg (by linarith)]; ring
        rw [habs_ba] at hδ_y
        have hShiftBnd : δ * |b.1 - a.1| < (a.2 - b.2) / 2 := by
          have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|b.1 - a.1| + 1))).mp hδ_y
          nlinarith [abs_nonneg (b.1 - a.1)]
        have hb1_abs : -(δ * |b.1 - a.1|) ≤ δ * (b.1 - a.1) ∧ δ * (b.1 - a.1) ≤ δ * |b.1 - a.1| := by
          constructor <;> nlinarith [le_abs_self (b.1 - a.1), neg_abs_le (b.1 - a.1)]
        have hpa : psi a mid = 0 := hPsiZero a mid (by linarith)
        have hpb : psi b mid = 0 := hPsiZero b mid (by linarith)
        have hcP : b.2 ≤ zP.2 ∧ zP.2 < a.2 := ⟨by linarith, by linarith⟩
        have hcM : b.2 ≤ zM.2 ∧ zM.2 < a.2 := ⟨by linarith, by linarith⟩
        have hPolyP : (zP.1 - b.1) * (a.2 - b.2) - (a.1 - b.1) * (zP.2 - b.2) = δ * L2 := by
          rw [hzP1, hzP2]; dsimp [L2]; ring
        have hPolyM : (zM.1 - b.1) * (a.2 - b.2) - (a.1 - b.1) * (zM.2 - b.2) = -δ * L2 := by
          rw [hzM1, hzM2]; dsimp [L2]; ring
        have hiltP : ¬ ((zP.1 - b.1) * (a.2 - b.2) < (a.1 - b.1) * (zP.2 - b.2)) := by nlinarith
        have hiltM : (zM.1 - b.1) * (a.2 - b.2) < (a.1 - b.1) * (zM.2 - b.2) := by nlinarith
        rw [hAnti b a zP, hAnti b a zM, hCrossUp b a zP hba2, hCrossUp b a zM hba2,
            if_pos hcP, if_pos hcM, if_neg hiltP, if_pos hiltM, hpa, hpb, sub_self, ite_self]
        omega
  obtain ⟨hConst, hJump⟩ := hConstAndJump
  have hTriangle : ∀ (a b c : ℝ × ℝ) (ε : ℤ),
      (ε = 1 ∨ ε = -1) →
      0 < (ε : ℝ) * det2D (b - a) (c - a) →
      (∀ x : ℝ × ℝ, x ∉ triHull2D (a, b, c) → wRay [a, b, c] x = 0) ∧
      (∀ x : ℝ × ℝ, x ∈ triInt2D (a, b, c) → wRay [a, b, c] x = ε) ∧
      (ε = 1 → ∀ x : ℝ × ℝ, wRay [a, b, c] x = 0 ∨ wRay [a, b, c] x = 1) := by
    have hwRay3 : ∀ u v w x : ℝ × ℝ,
        wRay [u, v, w] x = edgeCrossInt u v x + edgeCrossInt v w x + edgeCrossInt w u x := by
      intro u v w x
      simp [wRay, List.finRange_succ, add_assoc]
    have hParabEdge : ∀ p q x : ℝ × ℝ, p ≠ q →
        ∃ δ_pq : ℝ, 0 < δ_pq ∧ ∀ δ : ℝ, 0 < δ → δ < δ_pq →
          (x.1 + δ, x.2 + δ ^ 2) ∉ segment ℝ p q ∧
          edgeCrossInt p q (x.1 + δ, x.2 + δ ^ 2) = edgeCrossInt p q x := by
      intro p q x hpq
      let dx : ℝ := q.1 - p.1
      let dy : ℝ := q.2 - p.2
      have hdxdy : dx ≠ 0 ∨ dy ≠ 0 := by
        by_contra h
        have h1 : dx = 0 := not_ne_iff.mp (fun hne => h (Or.inl hne))
        have h2 : dy = 0 := not_ne_iff.mp (fun hne => h (Or.inr hne))
        exact hpq (Prod.ext (by dsimp [dx] at h1; linarith) (by dsimp [dy] at h2; linarith))
      have hSegEsc : ∃ δ_l : ℝ, 0 < δ_l ∧ ∀ δ : ℝ, 0 < δ → δ < δ_l →
          (x.1 + δ, x.2 + δ ^ 2) ∉ segment ℝ p q := by
        have hOnSeg : ∀ z ∈ segment ℝ p q, dx * (z.2 - p.2) - dy * (z.1 - p.1) = 0 := by
          intro z hz
          rw [segment_eq_image] at hz
          rcases hz with ⟨t, _, rfl⟩
          change dx * (((1 - t) * p.2 + t * q.2) - p.2) - dy * (((1 - t) * p.1 + t * q.1) - p.1) = 0
          dsimp [dx, dy]; ring
        let L0 : ℝ := dx * (x.2 - p.2) - dy * (x.1 - p.1)
        by_cases hL0 : L0 ≠ 0
        · have hL0_pos : 0 < |L0| := abs_pos.mpr hL0
          let δ_l : ℝ := min 1 (|L0| / (2 * (|dx| + |dy| + 1)))
          have hδ_l : 0 < δ_l := lt_min zero_lt_one (by positivity)
          refine ⟨δ_l, hδ_l, fun δ hδ0 hδ1 hmem => ?_⟩
          have hEq0 := hOnSeg _ hmem
          dsimp only at hEq0
          have hPoly : L0 + dx * δ ^ 2 - dy * δ = 0 := by dsimp [L0] at hEq0 ⊢; linarith
          have h1 : δ < 1 := lt_of_lt_of_le hδ1 (min_le_left _ _)
          have h2 : δ * (2 * (|dx| + |dy| + 1)) < |L0| :=
            (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hδ1 (min_le_right _ _))
          have hsq : δ ^ 2 < δ := by nlinarith
          have hBnd : |dx * δ ^ 2 - dy * δ| ≤ |dx| * δ ^ 2 + |dy| * δ := by
            calc |dx * δ ^ 2 - dy * δ|
                ≤ |dx * δ ^ 2| + |dy * δ| := abs_sub _ _
              _ = |dx| * δ ^ 2 + |dy| * δ := by
                  rw [abs_mul, abs_mul, abs_of_pos (pow_pos hδ0 2), abs_of_pos hδ0]
          have hAbsEq : |dx * δ ^ 2 - dy * δ| = |L0| := by
            have : dx * δ ^ 2 - dy * δ = -L0 := by linarith
            rw [this, abs_neg]
          nlinarith [abs_nonneg dx, abs_nonneg dy]
        · have hL0_eq : L0 = 0 := not_ne_iff.mp hL0
          by_cases hdy0 : dy ≠ 0
          · have hdy_pos : 0 < |dy| := abs_pos.mpr hdy0
            let δ_l : ℝ := min 1 (|dy| / (|dx| + 1))
            have hδ_l : 0 < δ_l := lt_min zero_lt_one (by positivity)
            refine ⟨δ_l, hδ_l, fun δ hδ0 hδ1 hmem => ?_⟩
            have hEq0 := hOnSeg _ hmem
            dsimp only at hEq0
            have hPoly : δ * (dx * δ - dy) = 0 := by
              have : L0 + dx * δ ^ 2 - dy * δ = 0 := by dsimp [L0] at hEq0 ⊢; linarith
              rw [hL0_eq, zero_add] at this
              linear_combination this
            have hdxδ : dx * δ = dy := by
              rcases mul_eq_zero.mp hPoly with h0 | h0
              · linarith
              · linarith
            have h2 : δ * (|dx| + 1) < |dy| :=
              (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hδ1 (min_le_right _ _))
            have hAbsEq : |dy| = |dx| * δ := by
              rw [← hdxδ, abs_mul, abs_of_pos hδ0]
            nlinarith [abs_nonneg dx]
          · have hdy_eq : dy = 0 := not_ne_iff.mp hdy0
            have hdx_ne : dx ≠ 0 := hdxdy.resolve_right (not_not.mpr hdy_eq)
            refine ⟨1, zero_lt_one, fun δ hδ0 _ hmem => ?_⟩
            have hEq0 := hOnSeg _ hmem
            dsimp only at hEq0
            have hPoly : dx * δ ^ 2 = 0 := by
              have : L0 + dx * δ ^ 2 - dy * δ = 0 := by dsimp [L0] at hEq0 ⊢; linarith
              rw [hL0_eq, hdy_eq] at this
              linarith
            rcases mul_eq_zero.mp hPoly with h0 | h0
            · exact hdx_ne h0
            · linarith [pow_pos hδ0 2]
      have hValUp : ∀ u v : ℝ × ℝ, u.2 < v.2 →
          ∃ δ_v : ℝ, 0 < δ_v ∧ ∀ δ : ℝ, 0 < δ → δ < δ_v →
            edgeCrossInt u v (x.1 + δ, x.2 + δ ^ 2) = edgeCrossInt u v x := by
        intro u v huv
        let uy : ℝ := v.2 - u.2
        let ux : ℝ := v.1 - u.1
        have huy : 0 < uy := by dsimp [uy]; linarith
        by_cases hxu : x.2 < u.2
        · let δ_v : ℝ := min 1 (u.2 - x.2)
          refine ⟨δ_v, lt_min zero_lt_one (by linarith), fun δ hδ0 hδ1 => ?_⟩
          have h1 : δ < 1 := lt_of_lt_of_le hδ1 (min_le_left _ _)
          have h2 : δ < u.2 - x.2 := lt_of_lt_of_le hδ1 (min_le_right _ _)
          have hsq : δ ^ 2 < δ := by nlinarith
          rw [hCrossUp u v _ huv, hCrossUp u v x huv,
              if_neg (fun h => by dsimp only at h; linarith),
              if_neg (fun h => by linarith)]
        · have hxu' : u.2 ≤ x.2 := le_of_not_gt hxu
          by_cases hxv : x.2 < v.2
          · let F (z : ℝ × ℝ) : ℝ := (z.1 - u.1) * uy - ux * (z.2 - u.2)
            by_cases hFx : F x < 0
            · let δ_v : ℝ := min 1 (min (v.2 - x.2) ((-F x) / (uy + |ux| + 1)))
              have hδ_v : 0 < δ_v :=
                lt_min zero_lt_one (lt_min (by linarith) (div_pos (by linarith) (by positivity)))
              refine ⟨δ_v, hδ_v, fun δ hδ0 hδ1 => ?_⟩
              have h1 : δ < 1 := lt_of_lt_of_le hδ1 (min_le_left _ _)
              have h2 : δ < v.2 - x.2 :=
                lt_of_lt_of_le hδ1 (le_trans (min_le_right _ _) (min_le_left _ _))
              have h3 : δ * (uy + |ux| + 1) < -F x :=
                (lt_div_iff₀ (by positivity)).mp
                  (lt_of_lt_of_le hδ1 (le_trans (min_le_right _ _) (min_le_right _ _)))
              have hsq : 0 < δ ^ 2 ∧ δ ^ 2 < δ := ⟨pow_pos hδ0 2, by nlinarith⟩
              have hcy : u.2 ≤ x.2 + δ ^ 2 ∧ x.2 + δ ^ 2 < v.2 := ⟨by linarith, by linarith⟩
              have hcx : u.2 ≤ x.2 ∧ x.2 < v.2 := ⟨hxu', hxv⟩
              have hFy : F (x.1 + δ, x.2 + δ ^ 2) < 0 := by
                have hId : F (x.1 + δ, x.2 + δ ^ 2) = F x + δ * (uy - ux * δ) := by
                  dsimp [F]; ring
                have hux_bnd : -ux * δ ≤ |ux| * δ := by nlinarith [neg_abs_le ux]
                have hux_le : |ux| * δ ≤ |ux| := by nlinarith [abs_nonneg ux]
                nlinarith
              rw [hCrossUp u v _ huv, hCrossUp u v x huv,
                  if_pos hcy, if_pos hcx,
                  if_pos (by dsimp [F, uy, ux] at hFy; linarith),
                  if_pos (by dsimp [F, uy, ux] at hFx; linarith)]
            · have hFx' : 0 ≤ F x := le_of_not_gt hFx
              let δ_v : ℝ := min 1 (min (v.2 - x.2) (uy / (|ux| + 1)))
              have hδ_v : 0 < δ_v :=
                lt_min zero_lt_one (lt_min (by linarith) (by positivity))
              refine ⟨δ_v, hδ_v, fun δ hδ0 hδ1 => ?_⟩
              have h1 : δ < 1 := lt_of_lt_of_le hδ1 (min_le_left _ _)
              have h2 : δ < v.2 - x.2 :=
                lt_of_lt_of_le hδ1 (le_trans (min_le_right _ _) (min_le_left _ _))
              have h3 : δ * (|ux| + 1) < uy :=
                (lt_div_iff₀ (by positivity)).mp
                  (lt_of_lt_of_le hδ1 (le_trans (min_le_right _ _) (min_le_right _ _)))
              have hsq : 0 < δ ^ 2 ∧ δ ^ 2 < δ := ⟨pow_pos hδ0 2, by nlinarith⟩
              have hcy : u.2 ≤ x.2 + δ ^ 2 ∧ x.2 + δ ^ 2 < v.2 := ⟨by linarith, by linarith⟩
              have hcx : u.2 ≤ x.2 ∧ x.2 < v.2 := ⟨hxu', hxv⟩
              have hFy : 0 < F (x.1 + δ, x.2 + δ ^ 2) := by
                have hId : F (x.1 + δ, x.2 + δ ^ 2) = F x + δ * (uy - ux * δ) := by
                  dsimp [F]; ring
                have hux_bnd : ux * δ ≤ |ux| * δ := by nlinarith [le_abs_self ux]
                have hpos : 0 < uy - ux * δ := by nlinarith [abs_nonneg ux]
                nlinarith
              rw [hCrossUp u v _ huv, hCrossUp u v x huv,
                  if_pos hcy, if_pos hcx,
                  if_neg (by dsimp [F, uy, ux] at hFy; linarith),
                  if_neg (by dsimp [F, uy, ux] at hFx'; linarith)]
          · refine ⟨1, zero_lt_one, fun δ hδ0 _ => ?_⟩
            have hsq : 0 < δ ^ 2 := pow_pos hδ0 2
            rw [hCrossUp u v _ huv, hCrossUp u v x huv,
                if_neg (fun h => by dsimp only at h; linarith),
                if_neg (fun h => by linarith)]
      have hValGen : ∃ δ_v : ℝ, 0 < δ_v ∧ ∀ δ : ℝ, 0 < δ → δ < δ_v →
          edgeCrossInt p q (x.1 + δ, x.2 + δ ^ 2) = edgeCrossInt p q x := by
        rcases lt_trichotomy p.2 q.2 with hpq2 | hpq2 | hqp2
        · exact hValUp p q hpq2
        · refine ⟨1, zero_lt_one, fun δ _ _ => ?_⟩
          have hH : ∀ z : ℝ × ℝ, edgeCrossInt p q z = 0 := by
            intro z; unfold edgeCrossInt; split_ifs <;> linarith
          rw [hH, hH]
        · obtain ⟨δ_v, hδ_v, hv⟩ := hValUp q p hqp2
          refine ⟨δ_v, hδ_v, fun δ hδ0 hδ1 => ?_⟩
          have h := hv δ hδ0 hδ1
          rw [hAnti q p _, hAnti q p x, h]
      obtain ⟨δ_l, hδ_l, hl⟩ := hSegEsc
      obtain ⟨δ_v, hδ_v, hv⟩ := hValGen
      exact ⟨min δ_l δ_v, lt_min hδ_l hδ_v, fun δ hδ0 hδ1 =>
        ⟨hl δ hδ0 (lt_of_lt_of_le hδ1 (min_le_left _ _)),
         hv δ hδ0 (lt_of_lt_of_le hδ1 (min_le_right _ _))⟩⟩
    have hTriCCW : ∀ a b c : ℝ × ℝ, 0 < det2D (b - a) (c - a) →
        (∀ x : ℝ × ℝ, x ∉ triHull2D (a, b, c) → wRay [a, b, c] x = 0) ∧
        (∀ x : ℝ × ℝ, x ∈ triInt2D (a, b, c) → wRay [a, b, c] x = 1) ∧
        (∀ x : ℝ × ℝ, wRay [a, b, c] x = 0 ∨ wRay [a, b, c] x = 1) := by
      intro a b c hD
      let D : ℝ := det2D (b - a) (c - a)
      have hD_pos : 0 < D := hD
      let β (z : ℝ × ℝ) : ℝ := det2D (z - a) (c - a) / D
      let γ (z : ℝ × ℝ) : ℝ := det2D (b - a) (z - a) / D
      let α (z : ℝ × ℝ) : ℝ := 1 - β z - γ z
      have hSum : ∀ z : ℝ × ℝ, α z + β z + γ z = 1 := fun z => by dsimp [α]; ring
      have hRec : ∀ z : ℝ × ℝ, α z • a + β z • b + γ z • c = z := by
        intro z
        ext
        · change α z * a.1 + β z * b.1 + γ z * c.1 = z.1
          dsimp [α, β, γ]
          field_simp [hD_pos.ne']
          dsimp [D, det2D]
          ring
        · change α z * a.2 + β z * b.2 + γ z * c.2 = z.2
          dsimp [α, β, γ]
          field_simp [hD_pos.ne']
          dsimp [D, det2D]
          ring
      have hUniq : ∀ (u v w : ℝ) (z : ℝ × ℝ),
          u + v + w = 1 → u • a + v • b + w • c = z →
          u = α z ∧ v = β z ∧ w = γ z := by
        intro u v w z huvw hz
        have hz1 : u * a.1 + v * b.1 + w * c.1 = z.1 := congrArg Prod.fst hz
        have hz2 : u * a.2 + v * b.2 + w * c.2 = z.2 := congrArg Prod.snd hz
        have hv : v = β z := by
          dsimp [β]
          rw [eq_div_iff hD_pos.ne']
          dsimp [D, det2D]
          rw [← hz1, ← hz2]
          have hu : u = 1 - v - w := by linarith
          rw [hu]; ring
        have hw : w = γ z := by
          dsimp [γ]
          rw [eq_div_iff hD_pos.ne']
          dsimp [D, det2D]
          rw [← hz1, ← hz2]
          have hu : u = 1 - v - w := by linarith
          rw [hu]; ring
        exact ⟨by dsimp [α]; linarith, hv, hw⟩
      have hAff : ∀ (p q : ℝ × ℝ) (s t : ℝ), s + t = 1 →
          α (s • p + t • q) = s * α p + t * α q ∧
          β (s • p + t • q) = s * β p + t * β q ∧
          γ (s • p + t • q) = s * γ p + t * γ q := by
        intro p q s t hst
        have h1 : (s * α p + t * α q) + (s * β p + t * β q) + (s * γ p + t * γ q) = 1 := by
          linear_combination s * hSum p + t * hSum q + hst
        have h2 : (s * α p + t * α q) • a + (s * β p + t * β q) • b + (s * γ p + t * γ q) • c =
            s • p + t • q := by
          have hp := hRec p; have hq := hRec q
          have hp1 := congrArg Prod.fst hp; have hp2 := congrArg Prod.snd hp
          have hq1 := congrArg Prod.fst hq; have hq2 := congrArg Prod.snd hq
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hp1 hp2 hq1 hq2
          ext
          · change (s * α p + t * α q) * a.1 + (s * β p + t * β q) * b.1 + (s * γ p + t * γ q) * c.1 =
              s * p.1 + t * q.1
            linear_combination s * hp1 + t * hq1
          · change (s * α p + t * α q) * a.2 + (s * β p + t * β q) * b.2 + (s * γ p + t * γ q) * c.2 =
              s * p.2 + t * q.2
            linear_combination s * hp2 + t * hq2
        have hU := hUniq _ _ _ _ h1 h2
        exact ⟨hU.1.symm, hU.2.1.symm, hU.2.2.symm⟩
      have hCoordA : α a = 1 ∧ β a = 0 ∧ γ a = 0 := by
        have hU := hUniq 1 0 0 a (by ring) (by simp)
        exact ⟨hU.1.symm, hU.2.1.symm, hU.2.2.symm⟩
      have hCoordB : α b = 0 ∧ β b = 1 ∧ γ b = 0 := by
        have hU := hUniq 0 1 0 b (by ring) (by simp)
        exact ⟨hU.1.symm, hU.2.1.symm, hU.2.2.symm⟩
      have hCoordC : α c = 0 ∧ β c = 0 ∧ γ c = 1 := by
        have hU := hUniq 0 0 1 c (by ring) (by simp)
        exact ⟨hU.1.symm, hU.2.1.symm, hU.2.2.symm⟩
      have hab_ne : a ≠ b := fun h => by have := hCoordA.1; rw [h, hCoordB.1] at this; norm_num at this
      have hbc_ne : b ≠ c := fun h => by have := hCoordB.2.1; rw [h, hCoordC.2.1] at this; norm_num at this
      have hca_ne : c ≠ a := fun h => by have := hCoordC.2.2; rw [h, hCoordA.2.2] at this; norm_num at this
      have hSegAB : ∀ z : ℝ × ℝ, z ∈ segment ℝ a b ↔ 0 ≤ α z ∧ 0 ≤ β z ∧ γ z = 0 := by
        intro z; rw [segment_eq_image]; constructor
        · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
          have hU := hUniq (1 - t) t 0 ((1 - t) • a + t • b) (by ring) (by simp)
          exact ⟨by linarith [hU.1], by linarith [hU.2.1], hU.2.2.symm⟩
        · rintro ⟨hα, hβ, hγ⟩
          have h1 : α z = 1 - β z := by linarith [hSum z]
          refine ⟨β z, ⟨hβ, by linarith⟩, ?_⟩
          calc (1 - β z) • a + β z • b = α z • a + β z • b + γ z • c := by rw [h1, hγ]; simp
            _ = z := hRec z
      have hSegBC : ∀ z : ℝ × ℝ, z ∈ segment ℝ b c ↔ α z = 0 ∧ 0 ≤ β z ∧ 0 ≤ γ z := by
        intro z; rw [segment_eq_image]; constructor
        · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
          have hU := hUniq 0 (1 - t) t ((1 - t) • b + t • c) (by ring) (by simp)
          exact ⟨hU.1.symm, by linarith [hU.2.1], by linarith [hU.2.2]⟩
        · rintro ⟨hα, hβ, hγ⟩
          have h1 : β z = 1 - γ z := by linarith [hSum z]
          refine ⟨γ z, ⟨hγ, by linarith⟩, ?_⟩
          calc (1 - γ z) • b + γ z • c = α z • a + β z • b + γ z • c := by rw [h1, hα]; simp
            _ = z := hRec z
      have hSegCA : ∀ z : ℝ × ℝ, z ∈ segment ℝ c a ↔ 0 ≤ α z ∧ β z = 0 ∧ 0 ≤ γ z := by
        intro z; rw [segment_eq_image]; constructor
        · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
          have hU := hUniq t 0 (1 - t) ((1 - t) • c + t • a) (by ring) (by ext <;> simp <;> ring)
          exact ⟨by linarith [hU.1], hU.2.1.symm, by linarith [hU.2.2]⟩
        · rintro ⟨hα, hβ, hγ⟩
          have h1 : γ z = 1 - α z := by linarith [hSum z]
          refine ⟨α z, ⟨hα, by linarith⟩, ?_⟩
          calc (1 - α z) • c + α z • a = α z • a + β z • b + γ z • c := by
                rw [h1, hβ]; ext <;> simp <;> ring
            _ = z := hRec z
      have hPolyEdges : polyEdgeSet2D [a, b, c] = triEdges2D (a, b, c) := by
        ext z
        simp only [polyEdgeSet2D, triEdges2D, Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨i, hi⟩
          fin_cases i <;> simp at hi
          · exact Or.inl (Or.inl hi)
          · exact Or.inl (Or.inr hi)
          · exact Or.inr hi
        · rintro ((h | h) | h)
          · exact ⟨⟨0, by simp⟩, by simpa using h⟩
          · exact ⟨⟨1, by simp⟩, by simpa using h⟩
          · exact ⟨⟨2, by simp⟩, by simpa using h⟩
      have hSimpABC : IsSimplePoly2D [a, b, c] := by
        refine ⟨by simp, ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> simp [hab_ne, hbc_ne, hca_ne]
        · intro i z hz
          fin_cases i <;> simp only [List.length_cons, List.length_nil] at hz ⊢
          · have h1 := (hSegAB z).mp hz.1
            have h2 := (hSegBC z).mp hz.2
            have hβ1 : β z = 1 := by linarith [hSum z]
            rw [Set.mem_singleton_iff, ← hRec z, h2.1, hβ1, h1.2.2]; simp
          · have h1 := (hSegBC z).mp hz.1
            have h2 := (hSegCA z).mp hz.2
            have hγ1 : γ z = 1 := by linarith [hSum z]
            rw [Set.mem_singleton_iff, ← hRec z, h1.1, h2.2.1, hγ1]; simp
          · have h1 := (hSegCA z).mp hz.1
            have h2 := (hSegAB z).mp hz.2
            have hα1 : α z = 1 := by linarith [hSum z]
            rw [Set.mem_singleton_iff, ← hRec z, hα1, h1.2.1, h2.2.2]; simp
        · intro i j h1 h2 h3
          fin_cases i <;> fin_cases j <;> simp at h1 h2 h3
      have hHullChar : ∀ z : ℝ × ℝ, z ∈ triHull2D (a, b, c) ↔ 0 ≤ α z ∧ 0 ≤ β z ∧ 0 ≤ γ z := by
        let T : Set (ℝ × ℝ) := {z | 0 ≤ α z ∧ 0 ≤ β z ∧ 0 ≤ γ z}
        have hConvT : Convex ℝ T := by
          intro p hp q hq s t hs ht hst
          obtain ⟨hα, hβ, hγ⟩ := hAff p q s t hst
          exact ⟨by rw [hα]; nlinarith [hp.1, hq.1],
                 by rw [hβ]; nlinarith [hp.2.1, hq.2.1],
                 by rw [hγ]; nlinarith [hp.2.2, hq.2.2]⟩
        have hSubT : ({a, b, c} : Set (ℝ × ℝ)) ⊆ T := by
          rintro z (rfl | rfl | rfl)
          · exact ⟨by linarith [hCoordA.1], by linarith [hCoordA.2.1], by linarith [hCoordA.2.2]⟩
          · exact ⟨by linarith [hCoordB.1], by linarith [hCoordB.2.1], by linarith [hCoordB.2.2]⟩
          · exact ⟨by linarith [hCoordC.1], by linarith [hCoordC.2.1], by linarith [hCoordC.2.2]⟩
        have hFwd : triHull2D (a, b, c) ⊆ T := convexHull_min hSubT hConvT
        intro z; constructor
        · intro hz; exact hFwd hz
        · rintro ⟨hα, hβ, hγ⟩
          have hConvH : Convex ℝ (triHull2D (a, b, c)) := convex_convexHull ℝ _
          have haH : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
          have hbH : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
          have hcH : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
          by_cases hvw : β z + γ z = 0
          · have hβ0 : β z = 0 := by linarith
            have hγ0 : γ z = 0 := by linarith
            have hα1 : α z = 1 := by linarith [hSum z]
            rw [← hRec z, hα1, hβ0, hγ0]; simpa using haH
          · have hvw_pos : 0 < β z + γ z := lt_of_le_of_ne (by linarith) (Ne.symm hvw)
            let q : ℝ × ℝ := (β z / (β z + γ z)) • b + (γ z / (β z + γ z)) • c
            have hqH : q ∈ triHull2D (a, b, c) :=
              hConvH hbH hcH (div_nonneg hβ hvw_pos.le) (div_nonneg hγ hvw_pos.le)
                (by field_simp [hvw_pos.ne'])
            have hz_eq : z = α z • a + (β z + γ z) • q := by
              conv_lhs => rw [← hRec z]
              dsimp [q]
              ext <;> simp <;> field_simp [hvw_pos.ne'] <;> ring
            rw [hz_eq]
            exact hConvH haH hqH hα hvw_pos.le (by linarith [hSum z])
      have hIntChar : ∀ z : ℝ × ℝ, z ∈ triInt2D (a, b, c) ↔ 0 < α z ∧ 0 < β z ∧ 0 < γ z := by
        intro z
        simp only [triInt2D, Set.mem_sdiff, hHullChar, triEdges2D, Set.mem_union,
          hSegAB, hSegBC, hSegCA]
        constructor
        · rintro ⟨⟨hα, hβ, hγ⟩, hnot⟩
          refine ⟨lt_of_le_of_ne hα ?_, lt_of_le_of_ne hβ ?_, lt_of_le_of_ne hγ ?_⟩
          · intro h0; exact hnot (Or.inl (Or.inr ⟨h0.symm, hβ, hγ⟩))
          · intro h0; exact hnot (Or.inr ⟨hα, h0.symm, hγ⟩)
          · intro h0; exact hnot (Or.inl (Or.inl ⟨hα, hβ, h0.symm⟩))
        · rintro ⟨hα, hβ, hγ⟩
          refine ⟨⟨hα.le, hβ.le, hγ.le⟩, ?_⟩
          rintro ((h | h) | h) <;> linarith [h.1, h.2.1, h.2.2]
      have hEdgesSubHull : polyEdgeSet2D [a, b, c] ⊆ triHull2D (a, b, c) := by
        rw [hPolyEdges]
        intro z hz
        rw [hHullChar]
        rcases hz with (h | h) | h
        · obtain ⟨h1, h2, h3⟩ := (hSegAB z).mp h; exact ⟨h1, h2, by linarith⟩
        · obtain ⟨h1, h2, h3⟩ := (hSegBC z).mp h; exact ⟨by linarith, h2, h3⟩
        · obtain ⟨h1, h2, h3⟩ := (hSegCA z).mp h; exact ⟨h1, by linarith, h3⟩
      have hExtZero : ∀ x : ℝ × ℝ, x ∉ triHull2D (a, b, c) → wRay [a, b, c] x = 0 := by
        let Hα : Set (ℝ × ℝ) := {z | α z < 0}
        let Hβ : Set (ℝ × ℝ) := {z | β z < 0}
        let Hγ : Set (ℝ × ℝ) := {z | γ z < 0}
        have hHalfPre : ∀ (φ : ℝ × ℝ → ℝ),
            (∀ p q s t, s + t = 1 → φ (s • p + t • q) = s * φ p + t * φ q) →
            IsPreconnected {z | φ z < 0} := by
          intro φ hφ
          apply Convex.isPreconnected
          intro p hp q hq s t hs ht hst
          change φ p < 0 at hp
          change φ q < 0 at hq
          change φ (s • p + t • q) < 0
          rw [hφ p q s t hst]
          rcases eq_or_lt_of_le hs with rfl | hs_pos
          · have ht1 : t = 1 := by linarith
            rw [ht1]; linarith
          · have : s * φ p < 0 := mul_neg_of_pos_of_neg hs_pos hp
            have : t * φ q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (le_of_lt hq)
            linarith
        have hPreα : IsPreconnected Hα := hHalfPre α (fun p q s t h => (hAff p q s t h).1)
        have hPreβ : IsPreconnected Hβ := hHalfPre β (fun p q s t h => (hAff p q s t h).2.1)
        have hPreγ : IsPreconnected Hγ := hHalfPre γ (fun p q s t h => (hAff p q s t h).2.2)
        have hDisjα : Disjoint Hα (polyEdgeSet2D [a, b, c]) :=
          Set.disjoint_left.mpr fun z hz he => by
            change α z < 0 at hz
            linarith [((hHullChar z).mp (hEdgesSubHull he)).1]
        have hDisjβ : Disjoint Hβ (polyEdgeSet2D [a, b, c]) :=
          Set.disjoint_left.mpr fun z hz he => by
            change β z < 0 at hz
            linarith [((hHullChar z).mp (hEdgesSubHull he)).2.1]
        have hDisjγ : Disjoint Hγ (polyEdgeSet2D [a, b, c]) :=
          Set.disjoint_left.mpr fun z hz he => by
            change γ z < 0 at hz
            linarith [((hHullChar z).mp (hEdgesSubHull he)).2.2]
        let pαβ : ℝ × ℝ := (-1 : ℝ) • a + (-1 : ℝ) • b + (3 : ℝ) • c
        let pβγ : ℝ × ℝ := (3 : ℝ) • a + (-1 : ℝ) • b + (-1 : ℝ) • c
        have hpαβ : pαβ ∈ Hα ∧ pαβ ∈ Hβ := by
          have hU := hUniq (-1) (-1) 3 pαβ (by ring) rfl
          exact ⟨by change α pαβ < 0; linarith [hU.1], by change β pαβ < 0; linarith [hU.2.1]⟩
        have hpβγ : pβγ ∈ Hβ ∧ pβγ ∈ Hγ := by
          have hU := hUniq 3 (-1) (-1) pβγ (by ring) rfl
          exact ⟨by change β pβγ < 0; linarith [hU.2.1], by change γ pβγ < 0; linarith [hU.2.2]⟩
        have hEqBase : ∀ z : ℝ × ℝ, z ∉ triHull2D (a, b, c) → wRay [a, b, c] z = wRay [a, b, c] pαβ := by
          intro z hz
          rw [hHullChar] at hz
          by_cases h1 : α z < 0
          · exact hConst [a, b, c] (by simp) Hα hPreα hDisjα z h1 pαβ hpαβ.1
          · by_cases h2 : β z < 0
            · exact hConst [a, b, c] (by simp) Hβ hPreβ hDisjβ z h2 pαβ hpαβ.2
            · have h3 : γ z < 0 := by
                by_contra h3'
                exact hz ⟨le_of_not_gt h1, le_of_not_gt h2, le_of_not_gt h3'⟩
              calc wRay [a, b, c] z
                  = wRay [a, b, c] pβγ := hConst [a, b, c] (by simp) Hγ hPreγ hDisjγ z h3 pβγ hpβγ.2
                _ = wRay [a, b, c] pαβ := hConst [a, b, c] (by simp) Hβ hPreβ hDisjβ pβγ hpβγ.1 pαβ hpαβ.2
        let Mtop : ℝ := max a.2 (max b.2 c.2)
        let z_top : ℝ × ℝ := (0, Mtop + 1)
        have ha_le : a.2 ≤ Mtop := le_max_left _ _
        have hb_le : b.2 ≤ Mtop := le_trans (le_max_left _ _) (le_max_right _ _)
        have hc_le : c.2 ≤ Mtop := le_trans (le_max_right _ _) (le_max_right _ _)
        have hz_top_out : z_top ∉ triHull2D (a, b, c) := by
          rw [hHullChar]
          rintro ⟨hα, hβ, hγ⟩
          have h2 := congrArg Prod.snd (hRec z_top)
          change α z_top * a.2 + β z_top * b.2 + γ z_top * c.2 = Mtop + 1 at h2
          have hle : α z_top * a.2 + β z_top * b.2 + γ z_top * c.2 ≤
              (α z_top + β z_top + γ z_top) * Mtop := by nlinarith
          rw [hSum z_top, one_mul] at hle
          linarith
        have hz_top_zero : wRay [a, b, c] z_top = 0 := by
          rw [hwRay3]
          have hAbove : ∀ u v : ℝ × ℝ, u.2 ≤ Mtop → v.2 ≤ Mtop → edgeCrossInt u v z_top = 0 := by
            intro u v hu hv
            unfold edgeCrossInt
            split_ifs with h1 h2 h3 <;> dsimp [z_top] at * <;> linarith
          rw [hAbove a b ha_le hb_le, hAbove b c hb_le hc_le, hAbove c a hc_le ha_le]
          rfl
        intro x hx
        rw [hEqBase x hx, ← hEqBase z_top hz_top_out, hz_top_zero]
      have hIntOne : ∀ x : ℝ × ℝ, x ∈ triInt2D (a, b, c) → wRay [a, b, c] x = 1 := by
        have hConvInt : Convex ℝ (triInt2D (a, b, c)) := by
          intro p hp q hq s t hs ht hst
          rw [hIntChar] at hp hq ⊢
          obtain ⟨hα, hβ, hγ⟩ := hAff p q s t hst
          rcases eq_or_lt_of_le hs with rfl | hs_pos
          · have ht1 : t = 1 := by linarith
            rw [hα, hβ, hγ, ht1]; simp [hq]
          · exact ⟨by rw [hα]; nlinarith [hp.1, hq.1],
                   by rw [hβ]; nlinarith [hp.2.1, hq.2.1],
                   by rw [hγ]; nlinarith [hp.2.2, hq.2.2]⟩
        have hDisjInt : Disjoint (triInt2D (a, b, c)) (polyEdgeSet2D [a, b, c]) := by
          rw [hPolyEdges, triInt2D]
          exact disjoint_sdiff_self_left
        obtain ⟨δ₀, hδ₀, hJ⟩ := hJump [a, b, c] hSimpABC ⟨0, by simp⟩
        dsimp only at hJ
        let mid : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
        let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
        let L2 : ℝ := (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2
        have hL2 : 0 < L2 := by
          by_contra hle
          have hle' : L2 ≤ 0 := le_of_not_gt hle
          have h1 : b.1 - a.1 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
          have h2 : b.2 - a.2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
          exact hab_ne (Prod.ext (by linarith) (by linarith))
        let Cn : ℝ := |det2D nL (c - a)| + L2 + 1
        have hCn : 0 < Cn := by positivity
        let δ : ℝ := min (δ₀ / 2) (D / (4 * Cn))
        have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
        have hδ_lt : δ < δ₀ := lt_of_lt_of_le (min_lt_of_left_lt (by linarith)) le_rfl
        have hδCn : δ * (4 * Cn) ≤ D :=
          (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
        let zP : ℝ × ℝ := mid + δ • nL
        let zM : ℝ × ℝ := mid - δ • nL
        have hJumpEq : wRay [a, b, c] zP - wRay [a, b, c] zM = 1 := (hJ δ hδ_pos hδ_lt).2.2
        have hγM : γ zM < 0 := by
          have hId : det2D (b - a) (zM - a) = -δ * L2 := by
            dsimp [zM, mid, nL, L2, det2D]; ring
          dsimp [γ]
          rw [hId]
          exact div_neg_of_neg_of_pos (by nlinarith) hD_pos
        have hzM_out : zM ∉ triHull2D (a, b, c) := by
          rw [hHullChar]; intro h; linarith [h.2.2]
        have hwM : wRay [a, b, c] zM = 0 := hExtZero zM hzM_out
        have hwP : wRay [a, b, c] zP = 1 := by omega
        have hzP_in : zP ∈ triInt2D (a, b, c) := by
          rw [hIntChar]
          have hγId : det2D (b - a) (zP - a) = δ * L2 := by
            dsimp [zP, mid, nL, L2, det2D]; ring
          have hγ_pos : 0 < γ zP := by
            dsimp [γ]; rw [hγId]; positivity
          have hγ_lt : γ zP < 1 / 4 := by
            dsimp [γ]
            rw [hγId, div_lt_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 4)]
            dsimp [Cn] at hδCn
            nlinarith [abs_nonneg (det2D nL (c - a))]
          have hβId : det2D (zP - a) (c - a) = (1 / 2) * D + δ * det2D nL (c - a) := by
            dsimp [zP, mid, nL, D, det2D]; ring
          have hβ_lo : 1 / 4 < β zP := by
            dsimp [β]
            rw [hβId, lt_div_iff₀ hD_pos]
            dsimp [Cn] at hδCn
            have hneg : -(δ * |det2D nL (c - a)|) ≤ δ * det2D nL (c - a) := by
              nlinarith [neg_abs_le (det2D nL (c - a))]
            nlinarith [abs_nonneg (det2D nL (c - a))]
          have hβ_hi : β zP < 3 / 4 := by
            dsimp [β]
            rw [hβId, div_lt_iff₀ hD_pos]
            dsimp [Cn] at hδCn
            have hpos : δ * det2D nL (c - a) ≤ δ * |det2D nL (c - a)| := by
              nlinarith [le_abs_self (det2D nL (c - a))]
            nlinarith [abs_nonneg (det2D nL (c - a))]
          have hα_pos : 0 < α zP := by dsimp [α]; linarith
          exact ⟨hα_pos, by linarith, hγ_pos⟩
        intro x hx
        rw [hConst [a, b, c] (by simp) (triInt2D (a, b, c)) hConvInt.isPreconnected hDisjInt x hx zP hzP_in]
        exact hwP
      have hAllZeroOne : ∀ x : ℝ × ℝ, wRay [a, b, c] x = 0 ∨ wRay [a, b, c] x = 1 := by
        intro x
        obtain ⟨δ₁, hδ₁, hE₁⟩ := hParabEdge a b x hab_ne
        obtain ⟨δ₂, hδ₂, hE₂⟩ := hParabEdge b c x hbc_ne
        obtain ⟨δ₃, hδ₃, hE₃⟩ := hParabEdge c a x hca_ne
        let δm : ℝ := min δ₁ (min δ₂ δ₃)
        have hδm : 0 < δm := lt_min hδ₁ (lt_min hδ₂ hδ₃)
        let δ : ℝ := δm / 2
        have hδ_pos : 0 < δ := by dsimp [δ]; linarith
        have hδ_lt_m : δ < δm := by dsimp [δ]; linarith
        obtain ⟨hna, he1⟩ := hE₁ δ hδ_pos (lt_of_lt_of_le hδ_lt_m (min_le_left _ _))
        obtain ⟨hnb, he2⟩ := hE₂ δ hδ_pos (lt_of_lt_of_le hδ_lt_m (le_trans (min_le_right _ _) (min_le_left _ _)))
        obtain ⟨hnc, he3⟩ := hE₃ δ hδ_pos (lt_of_lt_of_le hδ_lt_m (le_trans (min_le_right _ _) (min_le_right _ _)))
        let y : ℝ × ℝ := (x.1 + δ, x.2 + δ ^ 2)
        have hw_eq : wRay [a, b, c] x = wRay [a, b, c] y := by
          rw [hwRay3 a b c x, hwRay3 a b c y, he1, he2, he3]
        rw [hw_eq]
        have hy_not_edges : y ∉ triEdges2D (a, b, c) := by
          simp only [triEdges2D, Set.mem_union]
          rintro ((h | h) | h)
          · exact hna h
          · exact hnb h
          · exact hnc h
        by_cases hy_hull : y ∈ triHull2D (a, b, c)
        · exact Or.inr (hIntOne y ⟨hy_hull, hy_not_edges⟩)
        · exact Or.inl (hExtZero y hy_hull)
      exact ⟨hExtZero, hIntOne, hAllZeroOne⟩
    intro a b c ε hε hDet
    rcases hε with rfl | rfl
    · simp only [Int.cast_one, one_mul] at hDet
      obtain ⟨h1, h2, h3⟩ := hTriCCW a b c hDet
      exact ⟨h1, h2, fun _ => h3⟩
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hDet
      have hDetSwap : 0 < det2D (c - a) (b - a) := by
        dsimp [det2D] at hDet ⊢; linarith
      obtain ⟨hExtSwap, hIntSwap, _⟩ := hTriCCW a c b hDetSwap
      have hHullSwap : triHull2D (a, c, b) = triHull2D (a, b, c) := by
        dsimp [triHull2D]
        congr 1
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hEdgesSwap : triEdges2D (a, c, b) = triEdges2D (a, b, c) := by
        dsimp [triEdges2D]
        rw [segment_symm ℝ a c, segment_symm ℝ c b, segment_symm ℝ b a]
        ext z; simp only [Set.mem_union]; tauto
      have hIntEq : triInt2D (a, c, b) = triInt2D (a, b, c) := by
        dsimp [triInt2D]; rw [hHullSwap, hEdgesSwap]
      have hwSwap : ∀ x : ℝ × ℝ, wRay [a, b, c] x = -wRay [a, c, b] x := by
        intro x
        rw [hwRay3 a b c x, hwRay3 a c b x,
            hAnti b a x, hAnti c b x, hAnti a c x]
        omega
      refine ⟨?_, ?_, fun h => by omega⟩
      · intro x hx
        rw [hwSwap x, ← hHullSwap] at *
        rw [hExtSwap x hx]; rfl
      · intro x hx
        rw [hwSwap x, ← hIntEq] at *
        rw [hIntSwap x hx]
  have hSquare : ∀ R : ℝ, 0 < R → ∀ x : ℝ × ℝ, |x.1| < R → |x.2| < R →
      wRay (squareLoop2D R) x = 1 := by
    intro R hR x hx1 hx2
    obtain ⟨hx1_lo, hx1_hi⟩ := abs_lt.mp hx1
    obtain ⟨hx2_lo, hx2_hi⟩ := abs_lt.mp hx2
    have hw : wRay (squareLoop2D R) x =
        edgeCrossInt (R, -R) (R, R) x +
        edgeCrossInt (R, R) (-R, R) x +
        edgeCrossInt (-R, R) (-R, -R) x +
        edgeCrossInt (-R, -R) (R, -R) x := by
      simp [wRay, squareLoop2D, List.finRange_succ, add_assoc]
    rw [hw]
    have he0 : edgeCrossInt (R, -R) (R, R) x = 1 := by
      unfold edgeCrossInt
      rw [if_pos ⟨le_of_lt hx2_lo, hx2_hi⟩, if_pos (by dsimp only; nlinarith)]
    have he1 : edgeCrossInt (R, R) (-R, R) x = 0 := by
      unfold edgeCrossInt; split_ifs <;> linarith
    have he2 : edgeCrossInt (-R, R) (-R, -R) x = 0 := by
      unfold edgeCrossInt
      rw [if_neg (fun h => by dsimp only at h; linarith),
          if_pos ⟨le_of_lt hx2_lo, hx2_hi⟩,
          if_neg (by dsimp only; nlinarith)]
    have he3 : edgeCrossInt (-R, -R) (R, -R) x = 0 := by
      unfold edgeCrossInt; split_ifs <;> linarith
    omega
  exact ⟨hAnti, hSubdiv, hConst, hJump, hTriangle, hSquare⟩


theorem simple_poly_rot_and_head_chord_split (hWind : WindingEngineSpec) :
    (∀ (P : List (ℝ × ℝ)), 3 ≤ P.length → ∀ m ∉ polyEdgeSet2D P,
      ∃ r : ℝ, 0 < r ∧ Disjoint (Metric.ball m r) (polyEdgeSet2D P) ∧
        ∀ y ∈ Metric.ball m r, wRay P y = wRay P m) ∧
    (∀ (P : List (ℝ × ℝ)) (u : ℕ), u < P.length →
      (rotList2D P u).length = P.length ∧
      (u = 0 → rotList2D P u = P) ∧
      (∀ u₂ : ℕ, u₂ < P.length →
        rotList2D (rotList2D P u) u₂ = rotList2D P ((u + u₂) % P.length)) ∧
      (IsSimplePoly2D P →
        IsSimplePoly2D (rotList2D P u) ∧
        polyEdgeSet2D (rotList2D P u) = polyEdgeSet2D P ∧
        ∀ x : ℝ × ℝ, wRay (rotList2D P u) x = wRay P x)) ∧
    (∀ (Q' : List (ℝ × ℝ)) (d : ℕ),
      2 ≤ d → d + 2 ≤ Q'.length → IsSimplePoly2D Q' →
      ∀ (h0 : 0 < Q'.length) (hd : d < Q'.length),
        let q₀ := Q'[0]'h0
        let q_d := Q'[d]'hd
        let Q₁ := chordPolyLeft Q' d
        let Q₂ := chordPolyRight Q' d
        Disjoint (openSegment ℝ q₀ q_d) (polyEdgeSet2D Q') →
        IsSimplePoly2D Q₁ ∧
        IsSimplePoly2D Q₂ ∧
        polyEdgeSet2D Q₁ ∪ polyEdgeSet2D Q₂ = polyEdgeSet2D Q' ∪ segment ℝ q₀ q_d ∧
        (∀ x : ℝ × ℝ, wRay Q' x = wRay Q₁ x + wRay Q₂ x) ∧
        Disjoint (polyEdgeSet2D Q₁ \ segment ℝ q₀ q_d) (polyEdgeSet2D Q₂) ∧
        Disjoint (polyEdgeSet2D Q₂ \ segment ℝ q₀ q_d) (polyEdgeSet2D Q₁) ∧
        IsPreconnected (polyEdgeSet2D Q₁ \ segment ℝ q₀ q_d) ∧
        IsPreconnected (polyEdgeSet2D Q₂ \ segment ℝ q₀ q_d)) :=
by
  have get_congr : ∀ (L : List (ℝ × ℝ)) {a b : ℕ} {ha : a < L.length}
      (h : a = b) (hb : b < L.length), L[a]'ha = L[b]'hb := by
    intro L a b ha h hb
    subst h
    rfl
  have next_mod : ∀ (L k : ℕ), k < L →
      (k + 1 < L ∧ (k + 1) % L = k + 1) ∨ (k = L - 1 ∧ (k + 1) % L = 0) := by
    intro L k hk
    by_cases hk1 : k + 1 < L
    · exact Or.inl ⟨hk1, Nat.mod_eq_of_lt hk1⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rw [show k + 1 = L by omega, Nat.mod_self]
  have hRotLen : ∀ (P : List (ℝ × ℝ)) (u : ℕ), u < P.length →
      (rotList2D P u).length = P.length := by
    intro P u hu
    simp [rotList2D]
    omega
  have hRotGet : ∀ (P : List (ℝ × ℝ)) (u : ℕ), u < P.length →
      ∀ (i : ℕ) (hi : i < (rotList2D P u).length)
        (hmod : (u + i) % P.length < P.length),
      (rotList2D P u)[i]'hi = P[(u + i) % P.length]'hmod := by
    intro P u hu i hi hmod
    have hiP : i < P.length := by rw [← hRotLen P u hu]; exact hi
    dsimp only [rotList2D] at hi ⊢
    by_cases hi1 : i < (P.drop u).length
    · rw [List.getElem_append_left hi1, List.getElem_drop]
      refine get_congr P ?_ hmod
      have hlt : u + i < P.length := by simp at hi1; omega
      exact (Nat.mod_eq_of_lt hlt).symm
    · rw [List.getElem_append_right (Nat.not_lt.mp hi1), List.getElem_take]
      refine get_congr P ?_ hmod
      have hge : P.length - u ≤ i := by simp at hi1; omega
      have h1 : u + i = (i - (P.length - u)) + P.length := by omega
      have h2 : i - (P.length - u) < P.length := by omega
      calc i - (P.drop u).length
          = i - (P.length - u) := by simp
        _ = (i - (P.length - u)) % P.length := (Nat.mod_eq_of_lt h2).symm
        _ = ((i - (P.length - u)) + P.length) % P.length := (Nat.add_mod_right _ _).symm
        _ = (u + i) % P.length := by rw [h1]
  have hRotSimp : ∀ (P : List (ℝ × ℝ)) (u : ℕ), u < P.length → IsSimplePoly2D P →
      IsSimplePoly2D (rotList2D P u) ∧
      polyEdgeSet2D (rotList2D P u) = polyEdgeSet2D P ∧
      ∀ x : ℝ × ℝ, wRay (rotList2D P u) x = wRay P x := by
    intro P u hu hP
    let M := P.length
    let P' := rotList2D P u
    have hM0 : 0 < M := Nat.zero_lt_of_lt hu
    have hLen : P'.length = M := hRotLen P u hu
    let e : Fin M ≃ Fin M := {
      toFun := fun i => ⟨(u + i.val) % M, Nat.mod_lt _ hM0⟩
      invFun := fun j => ⟨(j.val + (M - u)) % M, Nat.mod_lt _ hM0⟩
      left_inv := fun i => by
        ext
        dsimp only
        rw [Nat.mod_add_mod, show u + i.val + (M - u) = i.val + M by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun j => by
        ext
        dsimp only
        rw [Nat.add_mod_mod, show u + (j.val + (M - u)) = j.val + M by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    }
    let f : Fin P'.length ≃ Fin M := (finCongr hLen).trans e
    have hf_val : ∀ i : Fin P'.length, (f i).val = (u + i.val) % M := by
      intro i
      simp [f, e]
    have hShift : ∀ (i k : ℕ), ((u + i) % M + k) % M = (u + (i + k) % M) % M := by
      intro i k
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    have hV0 : ∀ i : Fin P'.length, P'[i.val]'i.isLt = P[(f i).val]'(f i).isLt := by
      intro i
      rw [hRotGet P u hu i.val i.isLt (Nat.mod_lt _ hM0)]
      exact get_congr P (hf_val i).symm (f i).isLt
    have hVk : ∀ (i : Fin P'.length) (k : ℕ)
        (h1 : (i.val + k) % P'.length < P'.length)
        (h2 : ((f i).val + k) % M < M),
        P'[(i.val + k) % P'.length]'h1 = P[((f i).val + k) % M]'h2 := by
      intro i k h1 h2
      have hmod : (u + (i.val + k) % P'.length) % M < M := Nat.mod_lt _ hM0
      rw [hRotGet P u hu _ h1 hmod]
      refine get_congr P ?_ h2
      have hmod_len : (i.val + k) % P'.length = (i.val + k) % M :=
        congrArg ((i.val + k) % ·) hLen
      rw [hmod_len, hf_val i]
      exact (hShift i.val k).symm
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨hLen.symm ▸ hP.1, ?_, ?_, ?_⟩
      · intro i
        rw [hV0 i, hVk i 1 _ (Nat.mod_lt _ (Nat.zero_lt_of_lt (f i).isLt))]
        exact hP.2.1 (f i)
      · intro i
        rw [hV0 i, hVk i 1 _ (Nat.mod_lt _ (Nat.zero_lt_of_lt (f i).isLt)),
          hVk i 2 _ (Nat.mod_lt _ (Nat.zero_lt_of_lt (f i).isLt))]
        exact hP.2.2.1 (f i)
      · intro i j hij hi1 hj1
        rw [hV0 i, hVk i 1 _ (Nat.mod_lt _ (Nat.zero_lt_of_lt (f i).isLt)),
          hV0 j, hVk j 1 _ (Nat.mod_lt _ (Nat.zero_lt_of_lt (f j).isLt))]
        apply hP.2.2.2 (f i) (f j)
        · intro heq
          exact hij (congrArg Fin.val (f.injective (Fin.ext heq)))
        · intro heq
          let i_next : Fin P'.length := ⟨(i.val + 1) % P'.length,
            Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
          have h_eq_f : f i_next = f j := by
            ext
            rw [hf_val i_next]
            have hmod_len : (i.val + 1) % P'.length = (i.val + 1) % M :=
              congrArg ((i.val + 1) % ·) hLen
            dsimp only [i_next]
            rw [hmod_len, ← hShift, ← hf_val i]
            exact heq
          exact hi1 (congrArg Fin.val (f.injective h_eq_f))
        · intro heq
          let j_next : Fin P'.length := ⟨(j.val + 1) % P'.length,
            Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
          have h_eq_f : f j_next = f i := by
            ext
            rw [hf_val j_next]
            have hmod_len : (j.val + 1) % P'.length = (j.val + 1) % M :=
              congrArg ((j.val + 1) % ·) hLen
            dsimp only [j_next]
            rw [hmod_len, ← hShift, ← hf_val j]
            exact heq
          exact hj1 (congrArg Fin.val (f.injective h_eq_f))
    · let edgeP : Fin M → Set (ℝ × ℝ) := fun k =>
        segment ℝ (P[k.val]'k.isLt)
          (P[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
      calc polyEdgeSet2D P'
          = ⋃ i : Fin P'.length, edgeP (f i) := by
              dsimp only [polyEdgeSet2D, edgeP]
              apply Set.iUnion_congr
              intro i
              rw [hV0 i, hVk i 1 _ (Nat.mod_lt _ (Nat.zero_lt_of_lt (f i).isLt))]
        _ = ⋃ k : Fin M, edgeP k := f.surjective.iUnion_comp edgeP
        _ = polyEdgeSet2D P := rfl
    · intro x
      let crossP : Fin M → ℤ := fun k =>
        edgeCrossInt (P[k.val]'k.isLt)
          (P[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) x
      calc wRay P' x
          = ∑ i : Fin P'.length,
              edgeCrossInt (P'[i.val]'i.isLt)
                (P'[(i.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x := by
              dsimp only [wRay]
              rw [← Fin.sum_univ_def]
        _ = ∑ i : Fin P'.length, crossP (f i) := by
              apply Finset.sum_congr rfl
              intro i _
              dsimp only [crossP]
              rw [hV0 i, hVk i 1 _ (Nat.mod_lt _ (Nat.zero_lt_of_lt (f i).isLt))]
        _ = ∑ k : Fin M, crossP k := Equiv.sum_comp f crossP
        _ = wRay P x := by
              dsimp only [wRay, crossP]
              rw [Fin.sum_univ_def]
  have hFirstPre : ∀ (P : List (ℝ × ℝ)), IsSimplePoly2D P →
      ∀ (h0 : 0 < P.length) (h1 : 1 < P.length),
        IsPreconnected (polyEdgeSet2D P \ segment ℝ (P[0]'h0) (P[1]'h1)) := by
    have hHalfLeft : ∀ (a b : ℝ × ℝ), a ≠ b → IsPreconnected (segment ℝ a b \ {a}) := by
      intro a b hab
      have hEq : segment ℝ a b \ {a} =
          (fun t : ℝ => (1 - t) • a + t • b) '' Set.Ioc (0 : ℝ) 1 := by
        rw [segment_eq_image ℝ a b]
        ext z
        simp only [Set.mem_sdiff, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_Ioc]
        constructor
        · rintro ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, hne⟩
          refine ⟨t, ⟨?_, ht1⟩, rfl⟩
          rcases lt_or_eq_of_le ht0 with hlt | rfl
          · exact hlt
          · exfalso; apply hne; simp
        · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
          refine ⟨⟨t, ⟨le_of_lt ht0, ht1⟩, rfl⟩, ?_⟩
          intro heq
          have hsub : t • (b - a) = 0 := by
            calc t • (b - a) = ((1 - t) • a + t • b) - a := by
                  rw [sub_smul, one_smul, smul_sub]; abel
              _ = a - a := by rw [heq]
              _ = 0 := sub_self a
          rcases smul_eq_zero.mp hsub with ht_zero | hba
          · linarith
          · exact hab (sub_eq_zero.mp hba).symm
      rw [hEq]
      have hcont : Continuous (fun t : ℝ => (1 - t) • a + t • b) := by continuity
      exact isPreconnected_Ioc.image _ hcont.continuousOn
    have hHalfRight : ∀ (a b : ℝ × ℝ), a ≠ b → IsPreconnected (segment ℝ a b \ {b}) := by
      intro a b hab
      rw [segment_symm ℝ a b]
      exact hHalfLeft b a hab.symm
    intro P hP h0 h1
    let L := P.length
    have hL3 : 3 ≤ L := hP.1
    have h2 : 2 < L := by omega
    have hL1 : L - 1 < L := by omega
    let e₀ : Set (ℝ × ℝ) := segment ℝ (P[0]'h0) (P[1]'h1)
    let ek : Fin L → Set (ℝ × ℝ) := fun k =>
      segment ℝ (P[k.val]'k.isLt)
        (P[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
    let T₁ : Set (ℝ × ℝ) := segment ℝ (P[1]'h1) (P[2]'h2) \ {P[1]'h1}
    let T_last : Set (ℝ × ℝ) := segment ℝ (P[L - 1]'hL1) (P[0]'h0) \ {P[0]'h0}
    have hE0 : ek ⟨0, h0⟩ \ e₀ = ∅ := by
      dsimp only [ek, e₀]
      rw [get_congr P (Nat.mod_eq_of_lt h1) h1]
      exact Set.sdiff_self
    have hE1 : ek ⟨1, h1⟩ \ e₀ = T₁ := by
      have hek1 : ek ⟨1, h1⟩ = segment ℝ (P[1]'h1) (P[2]'h2) := by
        dsimp only [ek]
        rw [get_congr P (Nat.mod_eq_of_lt h2) h2]
      have hAdj0 := hP.2.2.1 ⟨0, h0⟩
      dsimp only at hAdj0
      rw [get_congr P (show (0 + 1) % L = 1 from Nat.mod_eq_of_lt h1) h1,
        get_congr P (show (0 + 2) % L = 2 from Nat.mod_eq_of_lt h2) h2] at hAdj0
      rw [hek1]
      ext z
      simp only [T₁, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz, hz_not⟩
        refine ⟨hz, ?_⟩
        rintro rfl
        exact hz_not (right_mem_segment ℝ _ _)
      · rintro ⟨hz, hne⟩
        refine ⟨hz, ?_⟩
        intro hz0
        exact hne (hAdj0 ⟨hz0, hz⟩)
    have hEmid : ∀ (k : ℕ) (hk2 : 2 ≤ k) (hkL : k + 1 < L),
        ek ⟨k, by omega⟩ \ e₀ = segment ℝ (P[k]'(by omega)) (P[k + 1]'hkL) := by
      intro k hk2 hkL
      have hk_fin : k < L := by omega
      have hek_eq : ek ⟨k, hk_fin⟩ = segment ℝ (P[k]'hk_fin) (P[k + 1]'hkL) := by
        dsimp only [ek]
        rw [get_congr P (Nat.mod_eq_of_lt hkL) hkL]
      have hDisj : Disjoint (ek ⟨k, hk_fin⟩) e₀ := by
        have h := hP.2.2.2 ⟨k, hk_fin⟩ ⟨0, h0⟩ (by dsimp only; omega)
          (by dsimp only; rw [Nat.mod_eq_of_lt hkL]; omega)
          (by dsimp only; rw [Nat.mod_eq_of_lt h1]; omega)
        dsimp only [ek, e₀] at h ⊢
        rwa [get_congr P (show (0 + 1) % L = 1 from Nat.mod_eq_of_lt h1) h1] at h
      rw [hDisj.sdiff_eq_left, hek_eq]
    have hElast : ek ⟨L - 1, hL1⟩ \ e₀ = T_last := by
      have hmod0 : (L - 1 + 1) % L = 0 := by
        rw [show L - 1 + 1 = L by omega, Nat.mod_self]
      have hmod1 : (L - 1 + 2) % L = 1 := by
        rw [show L - 1 + 2 = 1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
      have hek_last : ek ⟨L - 1, hL1⟩ = segment ℝ (P[L - 1]'hL1) (P[0]'h0) := by
        dsimp only [ek]
        rw [get_congr P hmod0 h0]
      have hAdjL := hP.2.2.1 ⟨L - 1, hL1⟩
      dsimp only at hAdjL
      rw [get_congr P hmod0 h0, get_congr P hmod1 h1] at hAdjL
      rw [hek_last]
      ext z
      simp only [T_last, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz, hz_not⟩
        refine ⟨hz, ?_⟩
        rintro rfl
        exact hz_not (left_mem_segment ℝ _ _)
      · rintro ⟨hz, hne⟩
        refine ⟨hz, ?_⟩
        intro hz0
        exact hne (hAdjL ⟨hz, hz0⟩)
    let U : ℕ → Set (ℝ × ℝ) := fun m =>
      T₁ ∪ {z | ∃ (k : ℕ) (hk : k + 1 < L),
        2 ≤ k ∧ k ≤ m ∧ z ∈ segment ℝ (P[k]'(by omega)) (P[k + 1]'hk)}
    have hU_chain : ∀ (m : ℕ), 1 ≤ m → ∀ (hm : m + 1 < L),
        IsPreconnected (U m) ∧ P[m + 1]'hm ∈ U m := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro hm_ge hm_lt
        rcases eq_or_lt_of_le hm_ge with h_eq1 | hm_gt1
        · have hm0 : m = 0 := by omega
          subst hm0
          have hU1 : U 1 = T₁ := by
            ext z
            simp only [U, Set.mem_union, Set.mem_ofPred]
            constructor
            · rintro (hz | ⟨k, _, hk2, hk1, _⟩)
              · exact hz
              · omega
            · intro hz
              exact Or.inl hz
          have hne12 : P[1]'h1 ≠ P[2]'h2 := by
            have h := hP.2.1 ⟨1, h1⟩
            dsimp only at h
            rwa [get_congr P (Nat.mod_eq_of_lt h2) h2] at h
          rw [hU1]
          exact ⟨hHalfLeft _ _ hne12, right_mem_segment ℝ _ _, hne12.symm⟩
        · have hm1 : 1 ≤ m := by omega
          have hm_lt1 : m + 1 < L := by omega
          obtain ⟨hPre_m, hMem_m⟩ := ih hm1 hm_lt1
          have hU_succ : U (m + 1) = U m ∪ segment ℝ (P[m + 1]'hm_lt1) (P[m + 2]'hm_lt) := by
            ext z
            simp only [U, Set.mem_union, Set.mem_ofPred]
            constructor
            · rintro (hz | ⟨k, hk, hk2, hkle, hz⟩)
              · exact Or.inl (Or.inl hz)
              · rcases Nat.lt_or_eq_of_le hkle with hklt | rfl
                · exact Or.inl (Or.inr ⟨k, hk, hk2, by omega, hz⟩)
                · exact Or.inr hz
            · rintro ((hz | ⟨k, hk, hk2, hkle, hz⟩) | hz)
              · exact Or.inl hz
              · exact Or.inr ⟨k, hk, hk2, by omega, hz⟩
              · exact Or.inr ⟨m + 1, hm_lt, by omega, le_rfl, hz⟩
          rw [hU_succ]
          exact ⟨hPre_m.union (P[m + 1]'hm_lt1) hMem_m (left_mem_segment ℝ _ _)
            (convex_segment _ _).isPreconnected, Or.inr (right_mem_segment ℝ _ _)⟩
    obtain ⟨hPre_U, hMem_U⟩ := hU_chain (L - 2) (by omega) (by omega)
    rw [get_congr P (show L - 2 + 1 = L - 1 by omega) hL1] at hMem_U
    have hne_last : P[L - 1]'hL1 ≠ P[0]'h0 := by
      have h := hP.2.1 ⟨L - 1, hL1⟩
      dsimp only at h
      have hmod0 : (L - 1 + 1) % L = 0 := by
        rw [show L - 1 + 1 = L by omega, Nat.mod_self]
      rwa [get_congr P hmod0 h0] at h
    have hPre_union : IsPreconnected (U (L - 2) ∪ T_last) :=
      hPre_U.union (P[L - 1]'hL1) hMem_U ⟨left_mem_segment ℝ _ _, hne_last⟩
        (hHalfRight _ _ hne_last)
    have hSetEq : polyEdgeSet2D P \ e₀ = U (L - 2) ∪ T_last := by
      ext z
      constructor
      · rintro ⟨hz_in, hz_not⟩
        rcases Set.mem_iUnion.mp hz_in with ⟨k, hzk⟩
        have hz_diff : z ∈ ek k \ e₀ := ⟨hzk, hz_not⟩
        rcases (by omega : k.val = 0 ∨ k.val = 1 ∨
            (2 ≤ k.val ∧ k.val ≤ L - 2) ∨ k.val = L - 1) with hk0 | hk1 | ⟨hk2, hkle⟩ | hkL1
        · have hk_eq : k = ⟨0, h0⟩ := Fin.ext hk0
          rw [hk_eq, hE0] at hz_diff
          exact False.elim hz_diff
        · have hk_eq : k = ⟨1, h1⟩ := Fin.ext hk1
          rw [hk_eq, hE1] at hz_diff
          exact Or.inl (Or.inl hz_diff)
        · have hk_lt : k.val + 1 < L := by omega
          have hk_eq : k = ⟨k.val, by omega⟩ := rfl
          rw [hk_eq, hEmid k.val hk2 hk_lt] at hz_diff
          exact Or.inl (Or.inr ⟨k.val, hk_lt, hk2, hkle, hz_diff⟩)
        · have hk_eq : k = ⟨L - 1, hL1⟩ := Fin.ext hkL1
          rw [hk_eq, hElast] at hz_diff
          exact Or.inr hz_diff
      · rintro ((hz | ⟨k, hk, hk2, hkle, hz⟩) | hz)
        · rw [← hE1] at hz
          exact ⟨Set.mem_iUnion.mpr ⟨⟨1, h1⟩, hz.1⟩, hz.2⟩
        · have hz_diff : z ∈ ek ⟨k, by omega⟩ \ e₀ := by
            rw [hEmid k hk2 hk]
            exact hz
          exact ⟨Set.mem_iUnion.mpr ⟨⟨k, by omega⟩, hz_diff.1⟩, hz_diff.2⟩
        · rw [← hElast] at hz
          exact ⟨Set.mem_iUnion.mpr ⟨⟨L - 1, hL1⟩, hz.1⟩, hz.2⟩
    rw [hSetEq]
    exact hPre_union
  refine ⟨?_, ?_, ?_⟩
  · intro P hLen3 m hm
    have hClosed : IsClosed (polyEdgeSet2D P) := by
      dsimp only [polyEdgeSet2D]
      apply isClosed_iUnion_of_finite
      intro i
      let a := P[i.val]'i.isLt
      let b := P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      change IsClosed (segment ℝ a b)
      rw [segment_eq_image ℝ a b]
      have hcont : Continuous (fun θ : ℝ => (1 - θ) • a + θ • b) := by continuity
      exact (isCompact_Icc.image hcont).isClosed
    obtain ⟨r, hr, hBallSub⟩ := Metric.isOpen_iff.mp hClosed.isOpen_compl m hm
    have hDisj : Disjoint (Metric.ball m r) (polyEdgeSet2D P) :=
      Set.disjoint_left.mpr (fun y hy hyP => hBallSub hy hyP)
    refine ⟨r, hr, hDisj, ?_⟩
    intro y hy
    exact hWind.2.2.1 P hLen3 (Metric.ball m r) (convex_ball m r).isPreconnected
      hDisj y hy m (Metric.mem_ball_self hr)
  · intro P u hu
    refine ⟨hRotLen P u hu, ?_, ?_, hRotSimp P u hu⟩
    · rintro rfl
      simp [rotList2D]
    · intro u₂ hu₂
      let M := P.length
      have hM0 : 0 < M := Nat.zero_lt_of_lt hu
      have hu12 : (u + u₂) % M < M := Nat.mod_lt _ hM0
      have hu₂' : u₂ < (rotList2D P u).length := by rw [hRotLen P u hu]; exact hu₂
      have hLenL : (rotList2D (rotList2D P u) u₂).length = M := by
        rw [hRotLen _ _ hu₂', hRotLen P u hu]
      have hLenR : (rotList2D P ((u + u₂) % M)).length = M :=
        hRotLen P ((u + u₂) % M) hu12
      apply List.ext_getElem (hLenL.trans hLenR.symm)
      intro i hiL hiR
      have hmod1 : (u₂ + i) % (rotList2D P u).length < (rotList2D P u).length :=
        Nat.mod_lt _ (by omega)
      have hmod2 : (u + (u₂ + i) % (rotList2D P u).length) % M < M :=
        Nat.mod_lt _ hM0
      have hmodR : ((u + u₂) % M + i) % M < M :=
        Nat.mod_lt _ hM0
      rw [hRotGet (rotList2D P u) u₂ hu₂' i hiL hmod1]
      rw [hRotGet P u hu _ hmod1 hmod2]
      rw [hRotGet P ((u + u₂) % M) hu12 i hiR hmodR]
      refine get_congr P ?_ hmodR
      rw [hRotLen P u hu]
      change (u + (u₂ + i) % M) % M = ((u + u₂) % M + i) % M
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  · intro Q' d hd2 hdM hSimp h0 hd
    dsimp only
    intro hDisjOpen
    let M := Q'.length
    let q₀ := Q'[0]'h0
    let q_d := Q'[d]'hd
    let Q₁ := chordPolyLeft Q' d
    let Q₂ := chordPolyRight Q' d
    let C : Set (ℝ × ℝ) := segment ℝ q₀ q_d
    let ek : Fin M → Set (ℝ × ℝ) := fun k =>
      segment ℝ (Q'[k.val]'k.isLt) (Q'[(k.val + 1) % M]'(Nat.mod_lt _ h0))
    have hInc : ∀ (j k : Fin M), Q'[j.val]'j.isLt ∈ ek k →
        j.val = k.val ∨ j.val = (k.val + 1) % M := by
      intro j k hj_mem
      by_contra h_not
      rw [not_or] at h_not
      obtain ⟨hjk, hjk1⟩ := h_not
      have hj_self : Q'[j.val]'j.isLt ∈ ek j := left_mem_segment ℝ _ _
      by_cases hk_next : (j.val + 1) % M = k.val
      · have hAdj := hSimp.2.2.1 j
        have hk_seg : ek k = segment ℝ
            (Q'[(j.val + 1) % M]'(Nat.mod_lt _ h0))
            (Q'[(j.val + 2) % M]'(Nat.mod_lt _ h0)) := by
          dsimp only [ek]
          rw [get_congr Q' hk_next.symm (Nat.mod_lt _ h0),
            get_congr Q' (show (k.val + 1) % M = (j.val + 2) % M by
              rw [← hk_next, Nat.mod_add_mod]) (Nat.mod_lt _ h0)]
        rw [hk_seg] at hj_mem
        have heq := hAdj ⟨hj_self, hj_mem⟩
        exact hSimp.2.1 j heq
      · have hDisj := hSimp.2.2.2 j k hjk hk_next (Ne.symm hjk1)
        exact Set.disjoint_left.mp hDisj hj_self hj_mem
    have hVertInj : ∀ (j₁ j₂ : Fin M), Q'[j₁.val]'j₁.isLt = Q'[j₂.val]'j₂.isLt →
        j₁.val = j₂.val := by
      intro j₁ j₂ heq
      have hmem : Q'[j₁.val]'j₁.isLt ∈ ek j₂ := by
        rw [heq]
        exact left_mem_segment ℝ _ _
      rcases hInc j₁ j₂ hmem with h1 | h2
      · exact h1
      · exfalso
        have h_eq2 : Q'[j₂.val]'j₂.isLt = Q'[(j₂.val + 1) % M]'(Nat.mod_lt _ h0) := by
          rw [← heq]
          exact get_congr Q' h2 (Nat.mod_lt _ h0)
        exact hSimp.2.1 j₂ h_eq2
    have hq_ne : q₀ ≠ q_d := by
      intro heq
      have h := hVertInj ⟨0, h0⟩ ⟨d, hd⟩ heq
      dsimp only at h
      omega
    have hChordCap : ∀ (k : Fin M) (z : ℝ × ℝ), z ∈ ek k → z ∈ C →
        (z = q₀ ∧ (k.val = 0 ∨ k.val = M - 1)) ∨
        (z = q_d ∧ (k.val = d - 1 ∨ k.val = d)) := by
      intro k z hzk hzC
      have hzC' : z ∈ insert q₀ (insert q_d (openSegment ℝ q₀ q_d)) := by
        rwa [insert_endpoints_openSegment ℝ q₀ q_d]
      rcases hzC' with rfl | rfl | hz_open
      · refine Or.inl ⟨rfl, ?_⟩
        have h0k := hInc ⟨0, h0⟩ k hzk
        dsimp only at h0k
        have hnm := next_mod M k.val k.isLt
        omega
      · refine Or.inr ⟨rfl, ?_⟩
        have hdk := hInc ⟨d, hd⟩ k hzk
        dsimp only at hdk
        have hnm := next_mod M k.val k.isLt
        omega
      · exfalso
        exact Set.disjoint_left.mp hDisjOpen hz_open (Set.mem_iUnion.mpr ⟨k, hzk⟩)
    have hQ₁_len : Q₁.length = d + 1 := by
      dsimp only [Q₁, chordPolyLeft]
      simp
      omega
    have hQ₁_get : ∀ (i : ℕ) (hi : i < Q₁.length) (hiM : i < M),
        Q₁[i]'hi = Q'[i]'hiM := by
      intro i hi hiM
      dsimp only [Q₁, chordPolyLeft] at hi ⊢
      rw [List.getElem_take]
    have hQ₁_ends_lt : ∀ (i : Fin Q₁.length) (hi_lt : i.val < d),
        Q₁[i.val]'i.isLt = Q'[i.val]'(by omega) ∧
        Q₁[(i.val + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          Q'[(i.val + 1) % M]'(Nat.mod_lt _ h0) := by
      intro i hi_lt
      refine ⟨hQ₁_get i.val i.isLt (by omega), ?_⟩
      have hmod1 : (i.val + 1) % Q₁.length = i.val + 1 :=
        Nat.mod_eq_of_lt (by omega)
      have hmodM : (i.val + 1) % M = i.val + 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [get_congr Q₁ hmod1 (by omega), hQ₁_get (i.val + 1) (by omega) (by omega),
        get_congr Q' hmodM.symm (Nat.mod_lt _ h0)]
    have hQ₁_ends_last : ∀ (i : Fin Q₁.length), i.val = d →
        Q₁[i.val]'i.isLt = q_d ∧
        Q₁[(i.val + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = q₀ := by
      intro i hi_eq
      refine ⟨?_, ?_⟩
      · rw [get_congr Q₁ hi_eq (by omega), hQ₁_get d (by omega) hd]
      · have hmod0 : (i.val + 1) % Q₁.length = 0 := by
          rw [hi_eq, hQ₁_len, Nat.mod_self]
        rw [get_congr Q₁ hmod0 (by omega), hQ₁_get 0 (by omega) h0]
    have hSimp₁ : IsSimplePoly2D Q₁ := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro i
        rcases (by omega : i.val < d ∨ i.val = d) with hi_lt | hi_eq
        · obtain ⟨hA, hB⟩ := hQ₁_ends_lt i hi_lt
          rw [hA, hB]
          exact hSimp.2.1 ⟨i.val, by omega⟩
        · obtain ⟨hA, hB⟩ := hQ₁_ends_last i hi_eq
          rw [hA, hB]
          exact hq_ne.symm
      · intro i
        rcases (by omega : i.val + 1 < d ∨ i.val = d - 1 ∨ i.val = d) with hi_lt | hi_d1 | hi_d
        · obtain ⟨hA, hB⟩ := hQ₁_ends_lt i (by omega)
          have hmod2_1 : (i.val + 2) % Q₁.length = i.val + 2 :=
            Nat.mod_eq_of_lt (by omega)
          have hmod2_M : (i.val + 2) % M = i.val + 2 :=
            Nat.mod_eq_of_lt (by omega)
          have hC2 : Q₁[(i.val + 2) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              Q'[(i.val + 2) % M]'(Nat.mod_lt _ h0) := by
            rw [get_congr Q₁ hmod2_1 (by omega), hQ₁_get (i.val + 2) (by omega) (by omega),
              get_congr Q' hmod2_M.symm (Nat.mod_lt _ h0)]
          rw [hA, hB, hC2]
          exact hSimp.2.2.1 ⟨i.val, by omega⟩
        · obtain ⟨hA, hB⟩ := hQ₁_ends_lt i (by omega)
          have hmod1_M : (i.val + 1) % M = d := by
            rw [hi_d1, show d - 1 + 1 = d by omega, Nat.mod_eq_of_lt hd]
          have hB_qd : Q'[(i.val + 1) % M]'(Nat.mod_lt _ h0) = q_d :=
            get_congr Q' hmod1_M hd
          have hmod2_1 : (i.val + 2) % Q₁.length = 0 := by
            rw [hi_d1, hQ₁_len, show d - 1 + 2 = d + 1 by omega, Nat.mod_self]
          have hC2 : Q₁[(i.val + 2) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = q₀ := by
            rw [get_congr Q₁ hmod2_1 (by omega), hQ₁_get 0 (by omega) h0]
          rw [hA, hB, hC2, hB_qd]
          intro z ⟨hz1, hz2⟩
          rw [segment_symm ℝ q_d q₀] at hz2
          have hzk : z ∈ ek ⟨d - 1, by omega⟩ := by
            dsimp only [ek]
            rwa [get_congr Q' (show (d - 1 + 1) % M = d by
              rw [show d - 1 + 1 = d by omega, Nat.mod_eq_of_lt hd]) hd,
              get_congr Q' hi_d1.symm (by omega)]
          rcases hChordCap ⟨d - 1, by omega⟩ z hzk hz2 with ⟨_, hbad⟩ | ⟨hz_eq, _⟩
          · dsimp only at hbad; omega
          · exact hz_eq
        · obtain ⟨hA, hB⟩ := hQ₁_ends_last i hi_d
          have hmod2_1 : (i.val + 2) % Q₁.length = 1 := by
            rw [hi_d, hQ₁_len, show d + 2 = 1 + (d + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hC2 : Q₁[(i.val + 2) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              Q'[1]'(by omega) := by
            rw [get_congr Q₁ hmod2_1 (by omega), hQ₁_get 1 (by omega) (by omega)]
          rw [hA, hB, hC2]
          intro z ⟨hz1, hz2⟩
          rw [segment_symm ℝ q_d q₀] at hz1
          have hzk : z ∈ ek ⟨0, h0⟩ := by
            dsimp only [ek]
            rwa [get_congr Q' (Nat.mod_eq_of_lt (by omega : 1 < M)) (by omega)]
          rcases hChordCap ⟨0, h0⟩ z hzk hz1 with ⟨hz_eq, _⟩ | ⟨_, hbad⟩
          · exact hz_eq
          · dsimp only at hbad; omega
      · intro i j hij hi1 hj1
        rcases (by omega : (i.val < d ∧ j.val < d) ∨ (i.val = d ∧ j.val < d) ∨
            (i.val < d ∧ j.val = d)) with ⟨hilt, hjlt⟩ | ⟨hid, hjlt⟩ | ⟨hilt, hjd⟩
        · obtain ⟨hAi, hBi⟩ := hQ₁_ends_lt i hilt
          obtain ⟨hAj, hBj⟩ := hQ₁_ends_lt j hjlt
          rw [hAi, hBi, hAj, hBj]
          apply hSimp.2.2.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
          · dsimp only
            rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < M)]
            rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < Q₁.length)] at hi1
            exact hi1
          · dsimp only
            rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < M)]
            rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < Q₁.length)] at hj1
            exact hj1
        · obtain ⟨hAi, hBi⟩ := hQ₁_ends_last i hid
          obtain ⟨hAj, hBj⟩ := hQ₁_ends_lt j hjlt
          rw [hAi, hBi, hAj, hBj, segment_symm ℝ q_d q₀]
          have hmod0 : (d + 1) % Q₁.length = 0 := by rw [hQ₁_len, Nat.mod_self]
          have hj0 : j.val ≠ 0 := by
            rw [hid, hmod0] at hi1
            exact Ne.symm hi1
          have hjd1 : j.val ≠ d - 1 := by
            rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < Q₁.length), hid] at hj1
            omega
          refine Set.disjoint_left.mpr (fun z hzC hzj => ?_)
          rcases hChordCap ⟨j.val, by omega⟩ z hzj hzC with ⟨_, hbad⟩ | ⟨_, hbad⟩ <;>
            (dsimp only at hbad; omega)
        · obtain ⟨hAi, hBi⟩ := hQ₁_ends_lt i hilt
          obtain ⟨hAj, hBj⟩ := hQ₁_ends_last j hjd
          rw [hAi, hBi, hAj, hBj, segment_symm ℝ q_d q₀]
          have hmod0 : (d + 1) % Q₁.length = 0 := by rw [hQ₁_len, Nat.mod_self]
          have hi0 : i.val ≠ 0 := by
            rw [hjd, hmod0] at hj1
            exact Ne.symm hj1
          have hid1 : i.val ≠ d - 1 := by
            rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < Q₁.length), hjd] at hi1
            omega
          refine Set.disjoint_left.mpr (fun z hzi hzC => ?_)
          rcases hChordCap ⟨i.val, by omega⟩ z hzi hzC with ⟨_, hbad⟩ | ⟨_, hbad⟩ <;>
            (dsimp only at hbad; omega)
    have hQ₂_len : Q₂.length = M - d + 1 := by
      dsimp only [Q₂, M, chordPolyRight]
      cases Q' with
      | nil => contradiction
      | cons x₀ xs => simp
    have hQ₂_0 : ∀ (h : 0 < Q₂.length), Q₂[0]'h = q₀ := by
      intro h
      dsimp only [Q₂, q₀, chordPolyRight] at h ⊢
      cases Q' with
      | nil => contradiction
      | cons x₀ xs => rfl
    have hQ₂_pos : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k < Q₂.length) (hm : d + (k - 1) < M),
        Q₂[k]'hk = Q'[d + (k - 1)]'hm := by
      intro k hk1 hk hm
      dsimp only [Q₂, M, chordPolyRight] at hk hm ⊢
      cases Q' with
      | nil => contradiction
      | cons x₀ xs =>
        dsimp only at hk hm ⊢
        have hk_eq : k = (k - 1) + 1 := by omega
        have hk_bound : (k - 1) + 1 < (x₀ :: (x₀ :: xs).drop d).length := by omega
        rw [get_congr (x₀ :: (x₀ :: xs).drop d) hk_eq hk_bound,
          List.getElem_cons_succ, List.getElem_drop]
    have hQ₂_ends_zero : ∀ (k : Fin Q₂.length), k.val = 0 →
        Q₂[k.val]'k.isLt = q₀ ∧
        Q₂[(k.val + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = q_d := by
      intro k hk0
      refine ⟨?_, ?_⟩
      · rw [get_congr Q₂ hk0 (by omega), hQ₂_0 (by omega)]
      · have hmod1 : (k.val + 1) % Q₂.length = 1 := by
          rw [hk0, Nat.mod_eq_of_lt (by omega)]
        rw [get_congr Q₂ hmod1 (by omega), hQ₂_pos 1 le_rfl (by omega) hd]
        exact get_congr Q' (show d + (1 - 1) = d by omega) hd
    have hQ₂_ends_pos : ∀ (k : Fin Q₂.length) (hk1 : 1 ≤ k.val),
        Q₂[k.val]'k.isLt = Q'[d + (k.val - 1)]'(by omega) ∧
        Q₂[(k.val + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          Q'[(d + (k.val - 1) + 1) % M]'(Nat.mod_lt _ h0) := by
      intro k hk1
      refine ⟨hQ₂_pos k.val hk1 k.isLt (by omega), ?_⟩
      rcases (by omega : k.val + 1 < Q₂.length ∨ k.val = M - d) with hk_lt | hk_last
      · have hmod2 : (k.val + 1) % Q₂.length = k.val + 1 := Nat.mod_eq_of_lt hk_lt
        have hmodM : (d + (k.val - 1) + 1) % M = d + k.val := by
          rw [show d + (k.val - 1) + 1 = d + k.val by omega]
          exact Nat.mod_eq_of_lt (by omega)
        rw [get_congr Q₂ hmod2 hk_lt, hQ₂_pos (k.val + 1) (by omega) hk_lt (by omega)]
        exact get_congr Q' (show d + (k.val + 1 - 1) = (d + (k.val - 1) + 1) % M by omega)
          (Nat.mod_lt _ h0)
      · have hmod2 : (k.val + 1) % Q₂.length = 0 := by
          rw [hk_last, hQ₂_len, Nat.mod_self]
        have hmodM : (d + (k.val - 1) + 1) % M = 0 := by
          rw [show d + (k.val - 1) + 1 = M by omega, Nat.mod_self]
        rw [get_congr Q₂ hmod2 (by omega), hQ₂_0 (by omega)]
        exact get_congr Q' hmodM.symm (Nat.mod_lt _ h0)
    have hSimp₂ : IsSimplePoly2D Q₂ := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro k
        rcases (by omega : k.val = 0 ∨ 1 ≤ k.val) with hk0 | hk1
        · obtain ⟨hA, hB⟩ := hQ₂_ends_zero k hk0
          rw [hA, hB]
          exact hq_ne
        · obtain ⟨hA, hB⟩ := hQ₂_ends_pos k hk1
          rw [hA, hB]
          exact hSimp.2.1 ⟨d + (k.val - 1), by omega⟩
      · intro k
        rcases (by omega : k.val = 0 ∨ (1 ≤ k.val ∧ k.val < M - d) ∨ k.val = M - d) with
            hk0 | ⟨hk1, hk_lt⟩ | hk_last
        · obtain ⟨hA, hB⟩ := hQ₂_ends_zero k hk0
          have hk_one : (1 : ℕ) < Q₂.length := by omega
          obtain ⟨_, hC2_one⟩ := hQ₂_ends_pos ⟨1, hk_one⟩ le_rfl
          dsimp only at hC2_one
          have hmod2 : (k.val + 2) % Q₂.length = (1 + 1) % Q₂.length := by
            rw [hk0]
          have hC2 : Q₂[(k.val + 2) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              Q'[(d + 1) % M]'(Nat.mod_lt _ h0) := by
            rw [get_congr Q₂ hmod2 (Nat.mod_lt _ (by omega)), hC2_one]
          rw [hA, hB, hC2]
          intro z ⟨hzC, hzd⟩
          rcases hChordCap ⟨d, hd⟩ z hzd hzC with ⟨_, hbad⟩ | ⟨hz_eq, _⟩
          · dsimp only at hbad; omega
          · exact hz_eq
        · obtain ⟨hA, hB⟩ := hQ₂_ends_pos k hk1
          let m := d + (k.val - 1)
          have hm_lt : m + 1 < M := by omega
          have hk1_fin : k.val + 1 < Q₂.length := by omega
          obtain ⟨_, hC2_next⟩ := hQ₂_ends_pos ⟨k.val + 1, hk1_fin⟩ (by dsimp only; omega)
          dsimp only at hC2_next
          have hmod_next : (k.val + 2) % Q₂.length = (k.val + 1 + 1) % Q₂.length := rfl
          have hC2 : Q₂[(k.val + 2) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              Q'[(m + 2) % M]'(Nat.mod_lt _ h0) := by
            rw [get_congr Q₂ hmod_next (Nat.mod_lt _ (by omega)), hC2_next]
            exact get_congr Q' (show (d + (k.val + 1 - 1) + 1) % M = (m + 2) % M by
              congr 1; omega) (Nat.mod_lt _ h0)
          rw [hA, hB, hC2]
          exact hSimp.2.2.1 ⟨m, by omega⟩
        · obtain ⟨hA, hB⟩ := hQ₂_ends_pos k (by omega)
          have hmod1_M : (d + (k.val - 1) + 1) % M = 0 := by
            rw [show d + (k.val - 1) + 1 = M by omega, Nat.mod_self]
          have hB_q0 : Q'[(d + (k.val - 1) + 1) % M]'(Nat.mod_lt _ h0) = q₀ :=
            get_congr Q' hmod1_M h0
          have hmod2 : (k.val + 2) % Q₂.length = 1 := by
            rw [hk_last, hQ₂_len, show M - d + 2 = 1 + (M - d + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hC2 : Q₂[(k.val + 2) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = q_d := by
            rw [get_congr Q₂ hmod2 (by omega), hQ₂_pos 1 le_rfl (by omega) hd]
            exact get_congr Q' (show d + (1 - 1) = d by omega) hd
          rw [hA, hB, hC2, hB_q0]
          intro z ⟨hz1, hzC⟩
          have hzk : z ∈ ek ⟨M - 1, by omega⟩ := by
            dsimp only [ek]
            rwa [get_congr Q' (show (M - 1 + 1) % M = 0 by
              rw [show M - 1 + 1 = M by omega, Nat.mod_self]) h0,
              get_congr Q' (show M - 1 = d + (k.val - 1) by omega) (by omega)]
          rcases hChordCap ⟨M - 1, by omega⟩ z hzk hzC with ⟨hz_eq, _⟩ | ⟨_, hbad⟩
          · exact hz_eq
          · dsimp only at hbad; omega
      · intro k₁ k₂ hk12 hk1_next hk2_next
        rcases (by omega : (1 ≤ k₁.val ∧ 1 ≤ k₂.val) ∨ (k₁.val = 0 ∧ 1 ≤ k₂.val) ∨
            (1 ≤ k₁.val ∧ k₂.val = 0)) with ⟨hpos1, hpos2⟩ | ⟨hz1, hpos2⟩ | ⟨hpos1, hz2⟩
        · obtain ⟨hA1, hB1⟩ := hQ₂_ends_pos k₁ hpos1
          obtain ⟨hA2, hB2⟩ := hQ₂_ends_pos k₂ hpos2
          rw [hA1, hB1, hA2, hB2]
          let m₁ := d + (k₁.val - 1)
          let m₂ := d + (k₂.val - 1)
          apply hSimp.2.2.2 ⟨m₁, by omega⟩ ⟨m₂, by omega⟩ (by dsimp only; omega)
          · dsimp only
            rcases next_mod M m₁ (by omega) with ⟨hm1_lt, hm1_mod⟩ | ⟨_, hm1_mod⟩
            · rw [hm1_mod]
              intro heq
              have hk_succ : k₁.val + 1 = k₂.val := by omega
              rw [Nat.mod_eq_of_lt (by omega : k₁.val + 1 < Q₂.length)] at hk1_next
              exact hk1_next hk_succ
            · rw [hm1_mod]
              omega
          · dsimp only
            rcases next_mod M m₂ (by omega) with ⟨hm2_lt, hm2_mod⟩ | ⟨_, hm2_mod⟩
            · rw [hm2_mod]
              intro heq
              have hk_succ : k₂.val + 1 = k₁.val := by omega
              rw [Nat.mod_eq_of_lt (by omega : k₂.val + 1 < Q₂.length)] at hk2_next
              exact hk2_next hk_succ
            · rw [hm2_mod]
              omega
        · obtain ⟨hA1, hB1⟩ := hQ₂_ends_zero k₁ hz1
          obtain ⟨hA2, hB2⟩ := hQ₂_ends_pos k₂ hpos2
          rw [hA1, hB1, hA2, hB2]
          have hmod0 : (M - d + 1) % Q₂.length = 0 := by rw [hQ₂_len, Nat.mod_self]
          have hk2_ne1 : k₂.val ≠ 1 := by
            rw [hz1, Nat.mod_eq_of_lt (by omega : 1 < Q₂.length)] at hk1_next
            exact Ne.symm hk1_next
          have hk2_ne_last : k₂.val ≠ M - d := by
            intro heq
            rw [heq, hmod0, hz1] at hk2_next
            exact hk2_next rfl
          refine Set.disjoint_left.mpr (fun z hzC hzk => ?_)
          rcases hChordCap ⟨d + (k₂.val - 1), by omega⟩ z hzk hzC with
            ⟨_, hbad⟩ | ⟨_, hbad⟩ <;> (dsimp only at hbad; omega)
        · obtain ⟨hA1, hB1⟩ := hQ₂_ends_pos k₁ hpos1
          obtain ⟨hA2, hB2⟩ := hQ₂_ends_zero k₂ hz2
          rw [hA1, hB1, hA2, hB2]
          have hmod0 : (M - d + 1) % Q₂.length = 0 := by rw [hQ₂_len, Nat.mod_self]
          have hk1_ne1 : k₁.val ≠ 1 := by
            rw [hz2, Nat.mod_eq_of_lt (by omega : 1 < Q₂.length)] at hk2_next
            exact Ne.symm hk2_next
          have hk1_ne_last : k₁.val ≠ M - d := by
            intro heq
            rw [heq, hmod0, hz2] at hk1_next
            exact hk1_next rfl
          refine Set.disjoint_left.mpr (fun z hzk hzC => ?_)
          rcases hChordCap ⟨d + (k₁.val - 1), by omega⟩ z hzk hzC with
            ⟨_, hbad⟩ | ⟨_, hbad⟩ <;> (dsimp only at hbad; omega)
    have hUnion : polyEdgeSet2D Q₁ ∪ polyEdgeSet2D Q₂ = polyEdgeSet2D Q' ∪ C := by
      ext z
      constructor
      · rintro (hz1 | hz2)
        · rcases Set.mem_iUnion.mp hz1 with ⟨i, hzi⟩
          rcases (by omega : i.val < d ∨ i.val = d) with hi_lt | hi_eq
          · obtain ⟨hA, hB⟩ := hQ₁_ends_lt i hi_lt
            rw [hA, hB] at hzi
            exact Or.inl (Set.mem_iUnion.mpr ⟨⟨i.val, by omega⟩, hzi⟩)
          · obtain ⟨hA, hB⟩ := hQ₁_ends_last i hi_eq
            rw [hA, hB, segment_symm ℝ q_d q₀] at hzi
            exact Or.inr hzi
        · rcases Set.mem_iUnion.mp hz2 with ⟨k, hzk⟩
          rcases (by omega : k.val = 0 ∨ 1 ≤ k.val) with hk0 | hk1
          · obtain ⟨hA, hB⟩ := hQ₂_ends_zero k hk0
            rw [hA, hB] at hzk
            exact Or.inr hzk
          · obtain ⟨hA, hB⟩ := hQ₂_ends_pos k hk1
            rw [hA, hB] at hzk
            exact Or.inl (Set.mem_iUnion.mpr ⟨⟨d + (k.val - 1), by omega⟩, hzk⟩)
      · rintro (hz' | hzC)
        · rcases Set.mem_iUnion.mp hz' with ⟨k, hzk⟩
          rcases (by omega : k.val < d ∨ d ≤ k.val) with hk_lt | hk_ge
          · left
            refine Set.mem_iUnion.mpr ⟨⟨k.val, by omega⟩, ?_⟩
            obtain ⟨hA, hB⟩ := hQ₁_ends_lt ⟨k.val, by omega⟩ hk_lt
            dsimp only at hA hB
            rw [hA, hB]
            exact hzk
          · right
            let k₂ : Fin Q₂.length := ⟨k.val - d + 1, by omega⟩
            refine Set.mem_iUnion.mpr ⟨k₂, ?_⟩
            obtain ⟨hA, hB⟩ := hQ₂_ends_pos k₂ (by dsimp only [k₂]; omega)
            rw [hA, hB]
            have hm_eq : d + (k₂.val - 1) = k.val := by dsimp only [k₂]; omega
            rwa [get_congr Q' hm_eq k.isLt, get_congr Q' (show (d + (k₂.val - 1) + 1) % M =
              (k.val + 1) % M by rw [hm_eq]) (Nat.mod_lt _ h0)]
        · right
          refine Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩
          obtain ⟨hA, hB⟩ := hQ₂_ends_zero ⟨0, by omega⟩ rfl
          rw [hA, hB]
          exact hzC
    have hWRayAdd : ∀ x : ℝ × ℝ, wRay Q' x = wRay Q₁ x + wRay Q₂ x := by
      intro x
      let g : ℕ → ℤ := fun m =>
        if hm : m < M then
          edgeCrossInt (Q'[m]'hm) (Q'[(m + 1) % M]'(Nat.mod_lt _ h0)) x
        else 0
      have hW_Q' : wRay Q' x =
          (∑ i : Fin d, g i.val) + (∑ j : Fin (M - d), g (d + j.val)) := by
        calc wRay Q' x
            = ∑ k : Fin M, g k.val := by
                dsimp only [wRay]
                rw [← Fin.sum_univ_def]
                apply Finset.sum_congr rfl
                intro k _
                have hkM : k.val < M := k.isLt
                dsimp only [g]
                simp only [hkM, ↓reduceDIte]
                rfl
          _ = ∑ k : Fin (d + (M - d)), g k.val := by
                rw [← Equiv.sum_comp (finCongr (show d + (M - d) = M by omega))]
                rfl
          _ = (∑ i : Fin d, g i.val) + (∑ j : Fin (M - d), g (d + j.val)) := by
                rw [Fin.sum_univ_add]
                rfl
      have hW_Q₁ : wRay Q₁ x = (∑ i : Fin d, g i.val) + edgeCrossInt q_d q₀ x := by
        let f₁ : Fin Q₁.length → ℤ := fun i =>
          edgeCrossInt (Q₁[i.val]'i.isLt)
            (Q₁[(i.val + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x
        calc wRay Q₁ x
            = ∑ i : Fin Q₁.length, f₁ i := by
                dsimp only [wRay, f₁]
                rw [← Fin.sum_univ_def]
          _ = ∑ i : Fin (d + 1), f₁ ((finCongr hQ₁_len.symm) i) := by
                rw [Equiv.sum_comp (finCongr hQ₁_len.symm)]
          _ = (∑ i : Fin d, f₁ ((finCongr hQ₁_len.symm) (Fin.castSucc i))) +
                f₁ ((finCongr hQ₁_len.symm) (Fin.last d)) := by
                rw [Fin.sum_univ_castSucc]
          _ = (∑ i : Fin d, g i.val) + edgeCrossInt q_d q₀ x := by
                congr 1
                · apply Finset.sum_congr rfl
                  intro i _
                  let i₁ : Fin Q₁.length := (finCongr hQ₁_len.symm) (Fin.castSucc i)
                  have hi₁_val : i₁.val = i.val := by simp [i₁]
                  obtain ⟨hA, hB⟩ := hQ₁_ends_lt i₁ (by omega)
                  have hiM : i.val < M := by omega
                  dsimp only [f₁, g]
                  simp only [hiM, ↓reduceDIte]
                  rw [hA, hB, get_congr Q' hi₁_val hiM,
                    get_congr Q' (show (i₁.val + 1) % M = (i.val + 1) % M by
                      rw [hi₁_val]) (Nat.mod_lt _ h0)]
                · let il : Fin Q₁.length := (finCongr hQ₁_len.symm) (Fin.last d)
                  have hil_val : il.val = d := by simp [il]
                  obtain ⟨hA, hB⟩ := hQ₁_ends_last il hil_val
                  dsimp only [f₁]
                  rw [hA, hB]
      have hW_Q₂ : wRay Q₂ x = edgeCrossInt q₀ q_d x + (∑ j : Fin (M - d), g (d + j.val)) := by
        let f₂ : Fin Q₂.length → ℤ := fun k =>
          edgeCrossInt (Q₂[k.val]'k.isLt)
            (Q₂[(k.val + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) x
        have hQ₂_len' : (M - d) + 1 = Q₂.length := hQ₂_len.symm
        calc wRay Q₂ x
            = ∑ k : Fin Q₂.length, f₂ k := by
                dsimp only [wRay, f₂]
                rw [← Fin.sum_univ_def]
          _ = ∑ k : Fin ((M - d) + 1), f₂ ((finCongr hQ₂_len') k) := by
                rw [Equiv.sum_comp (finCongr hQ₂_len')]
          _ = f₂ ((finCongr hQ₂_len') 0) +
                (∑ j : Fin (M - d), f₂ ((finCongr hQ₂_len') j.succ)) := by
                rw [Fin.sum_univ_succ]
          _ = edgeCrossInt q₀ q_d x + (∑ j : Fin (M - d), g (d + j.val)) := by
                congr 1
                · let k₀ : Fin Q₂.length := (finCongr hQ₂_len') 0
                  have hk₀_val : k₀.val = 0 := by simp [k₀]
                  obtain ⟨hA, hB⟩ := hQ₂_ends_zero k₀ hk₀_val
                  dsimp only [f₂]
                  rw [hA, hB]
                · apply Finset.sum_congr rfl
                  intro j _
                  let k_j : Fin Q₂.length := (finCongr hQ₂_len') j.succ
                  have hkj_val : k_j.val = j.val + 1 := by simp [k_j]
                  obtain ⟨hA, hB⟩ := hQ₂_ends_pos k_j (by omega)
                  have hm_eq : d + (k_j.val - 1) = d + j.val := by omega
                  have hdjm : d + j.val < M := by omega
                  dsimp only [f₂, g]
                  simp only [hdjm, ↓reduceDIte]
                  rw [hA, hB, get_congr Q' hm_eq hdjm,
                    get_congr Q' (show (d + (k_j.val - 1) + 1) % M = (d + j.val + 1) % M by
                      rw [hm_eq]) (Nat.mod_lt _ h0)]
      have hAnti := hWind.1 q₀ q_d x
      omega
    have hInterSub : polyEdgeSet2D Q₁ ∩ polyEdgeSet2D Q₂ ⊆ C := by
      rintro z ⟨hz1, hz2⟩
      by_contra hz_not_C
      have hz_ne0 : z ≠ q₀ := fun h => hz_not_C (h ▸ left_mem_segment ℝ q₀ q_d)
      have hz_ned : z ≠ q_d := fun h => hz_not_C (h ▸ right_mem_segment ℝ q₀ q_d)
      rcases Set.mem_iUnion.mp hz1 with ⟨i, hzi⟩
      have hi_lt : i.val < d := by
        rcases (by omega : i.val < d ∨ i.val = d) with hlt | heq
        · exact hlt
        · obtain ⟨hA, hB⟩ := hQ₁_ends_last i heq
          rw [hA, hB, segment_symm ℝ q_d q₀] at hzi
          exact False.elim (hz_not_C hzi)
      obtain ⟨hAi, hBi⟩ := hQ₁_ends_lt i hi_lt
      rw [hAi, hBi] at hzi
      rcases Set.mem_iUnion.mp hz2 with ⟨k, hzk⟩
      have hk1 : 1 ≤ k.val := by
        rcases (by omega : k.val = 0 ∨ 1 ≤ k.val) with hk0 | hge
        · obtain ⟨hA, hB⟩ := hQ₂_ends_zero k hk0
          rw [hA, hB] at hzk
          exact False.elim (hz_not_C hzk)
        · exact hge
      obtain ⟨hAk, hBk⟩ := hQ₂_ends_pos k hk1
      rw [hAk, hBk] at hzk
      let m := d + (k.val - 1)
      have hm_lt : m < M := by omega
      have him_ne : i.val ≠ m := by omega
      by_cases him_adj : (i.val + 1) % M = m
      · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < M)] at him_adj
        have hid1 : i.val = d - 1 := by omega
        have hmd : m = d := by omega
        have hAdj := hSimp.2.2.1 ⟨i.val, by omega⟩
        dsimp only at hAdj
        have hz_eq := hAdj ⟨hzi, by
          rwa [get_congr Q' (show (i.val + 1) % M = m by
            rw [Nat.mod_eq_of_lt (by omega)]; exact him_adj) hm_lt,
            get_congr Q' (show (i.val + 2) % M = (m + 1) % M by
              rw [show i.val + 2 = m + 1 by omega]) (Nat.mod_lt _ h0)]⟩
        rw [get_congr Q' (show (i.val + 1) % M = d by
          rw [Nat.mod_eq_of_lt (by omega)]; omega) hd] at hz_eq
        exact hz_ned hz_eq
      · by_cases hmi_adj : (m + 1) % M = i.val
        · rcases next_mod M m hm_lt with ⟨_, hm_mod⟩ | ⟨hm_last, hm_mod⟩
          · rw [hm_mod] at hmi_adj
            omega
          · rw [hm_mod] at hmi_adj
            have hi0 : i.val = 0 := hmi_adj.symm
            have hAdj := hSimp.2.2.1 ⟨m, hm_lt⟩
            dsimp only at hAdj
            have hz_eq := hAdj ⟨hzk, by
              rwa [get_congr Q' (show (m + 1) % M = i.val by rw [hm_mod, hi0]) (by omega),
                get_congr Q' (show (m + 2) % M = (i.val + 1) % M by
                  rw [hm_last, hi0, show M - 1 + 2 = 1 + M by omega, Nat.add_mod_right])
                  (Nat.mod_lt _ h0)]⟩
            rw [get_congr Q' hm_mod h0] at hz_eq
            exact hz_ne0 hz_eq
        · exact Set.disjoint_left.mp
            (hSimp.2.2.2 ⟨i.val, by omega⟩ ⟨m, hm_lt⟩ him_ne him_adj hmi_adj) hzi hzk
    have hDisj₁ : Disjoint (polyEdgeSet2D Q₁ \ C) (polyEdgeSet2D Q₂) :=
      Set.disjoint_left.mpr (fun z ⟨hz1, hz_not⟩ hz2 => hz_not (hInterSub ⟨hz1, hz2⟩))
    have hDisj₂ : Disjoint (polyEdgeSet2D Q₂ \ C) (polyEdgeSet2D Q₁) :=
      Set.disjoint_left.mpr (fun z ⟨hz2, hz_not⟩ hz1 => hz_not (hInterSub ⟨hz1, hz2⟩))
    have hPre₁ : IsPreconnected (polyEdgeSet2D Q₁ \ C) := by
      let R₁ := rotList2D Q₁ d
      have hd_Q₁ : d < Q₁.length := by omega
      have hR₁_len : R₁.length = Q₁.length := hRotLen Q₁ d hd_Q₁
      obtain ⟨hSimpR₁, hEdgesR₁, _⟩ := hRotSimp Q₁ d hd_Q₁ hSimp₁
      have h0R : 0 < R₁.length := by omega
      have h1R : 1 < R₁.length := by omega
      have hR0 : R₁[0]'h0R = q_d := by
        rw [hRotGet Q₁ d hd_Q₁ 0 h0R (Nat.mod_lt _ (by omega)),
          get_congr Q₁ (show (d + 0) % Q₁.length = d by
            rw [Nat.add_zero, hQ₁_len, Nat.mod_eq_of_lt (by omega)]) hd_Q₁,
          hQ₁_get d hd_Q₁ hd]
      have hR1 : R₁[1]'h1R = q₀ := by
        rw [hRotGet Q₁ d hd_Q₁ 1 h1R (Nat.mod_lt _ (by omega)),
          get_congr Q₁ (show (d + 1) % Q₁.length = 0 by rw [hQ₁_len, Nat.mod_self]) (by omega),
          hQ₁_get 0 (by omega) h0]
      have hEqSet : polyEdgeSet2D Q₁ \ C =
          polyEdgeSet2D R₁ \ segment ℝ (R₁[0]'h0R) (R₁[1]'h1R) := by
        dsimp only [C]
        rw [hEdgesR₁, hR0, hR1, segment_symm ℝ q₀ q_d]
      rw [hEqSet]
      exact hFirstPre R₁ hSimpR₁ h0R h1R
    have hPre₂ : IsPreconnected (polyEdgeSet2D Q₂ \ C) := by
      have h0₂ : 0 < Q₂.length := by omega
      have h1₂ : 1 < Q₂.length := by omega
      have hEqSet : polyEdgeSet2D Q₂ \ C =
          polyEdgeSet2D Q₂ \ segment ℝ (Q₂[0]'h0₂) (Q₂[1]'h1₂) := by
        dsimp only [C]
        rw [hQ₂_0 h0₂, hQ₂_pos 1 le_rfl h1₂ hd,
          get_congr Q' (show d + (1 - 1) = d by omega) hd]
      rw [hEqSet]
      exact hFirstPre Q₂ hSimp₂ h0₂ h1₂
    exact ⟨hSimp₁, hSimp₂, hUnion, hWRayAdd, hDisj₁, hDisj₂, hPre₁, hPre₂⟩


theorem lex_max_corner_and_sector_winding (hWind : WindingEngineSpec) :
    (∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
      ∃ u₀ : ℕ, u₀ < Q.length ∧
        let Q₀ := rotList2D Q u₀
        ∀ j : Fin Q₀.length, j.val ≠ 0 → ∀ h0 : 0 < Q₀.length,
          LexLt2D (Q₀[j.val]'j.isLt) (Q₀[0]'h0)) ∧
    (∀ (P : List (ℝ × ℝ)) (b : ℝ × ℝ),
      (∀ p ∈ P, LexLt2D p b) → wRay P b = 0) ∧
    (∀ (P : List (ℝ × ℝ)), IsSimplePoly2D P →
      ∀ (h0 : 0 < P.length) (h1 : 1 < P.length) (hlast : P.length - 1 < P.length),
        let b := P[0]'h0
        let c := P[1]'h1
        let a := P[P.length - 1]'hlast
        (∀ j : Fin P.length, j.val ≠ 0 → LexLt2D (P[j.val]'j.isLt) b) →
        det2D (b - a) (c - a) ≠ 0 ∧
        ∃ (ε : ℤ) (δ : ℝ),
          (ε = 1 ∨ ε = -1) ∧
          0 < (ε : ℝ) * det2D (b - a) (c - a) ∧
          0 < δ ∧
          (∀ x ∈ Metric.ball b δ,
            (x ∈ triInt2D (a, b, c) → x ∉ polyEdgeSet2D P ∧ wRay P x = ε) ∧
            (x ∉ triHull2D (a, b, c) → wRay P x = 0)) ∧
          (∃ x_in ∈ Metric.ball b δ,
            x_in ∈ triInt2D (a, b, c) ∧ x_in ∉ polyEdgeSet2D P ∧ wRay P x_in = ε)) :=
by
  have hGetEq : ∀ (L : List (ℝ × ℝ)) (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    rintro L i _ hi _ rfl
    rfl
  have hBallIff : ∀ (b x : ℝ × ℝ) (δ : ℝ),
      x ∈ Metric.ball b δ ↔ |x.1 - b.1| < δ ∧ |x.2 - b.2| < δ := by
    intro b x δ
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_lt_iff]
  have hMixed : ∀ (b p q : ℝ × ℝ), p.1 = b.1 → p.2 < b.2 → q.1 < b.1 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball b δ,
        x ∉ segment ℝ p q ∧ edgeCrossInt p q x = 0 := by
    intro b p q hp1 hp2 hq1
    have hhp : 0 < b.2 - p.2 := by linarith
    have hdq : 0 < b.1 - q.1 := by linarith
    have hden : 0 < 4 * (|q.2 - p.2| + 1) := by positivity
    let δ : ℝ := min (min ((b.2 - p.2) / 2) ((b.1 - q.1) / 2))
      (((b.2 - p.2) * (b.1 - q.1)) / (4 * (|q.2 - p.2| + 1)))
    have hδ_pos : 0 < δ := by
      refine lt_min (lt_min (by linarith) (by linarith)) ?_
      exact div_pos (mul_pos hhp hdq) hden
    refine ⟨δ, hδ_pos, ?_⟩
    intro x hx
    obtain ⟨hx1_abs, hx2_abs⟩ := (hBallIff b x δ).mp hx
    have hδ1 : δ ≤ (b.2 - p.2) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ3 : δ ≤ ((b.2 - p.2) * (b.1 - q.1)) / (4 * (|q.2 - p.2| + 1)) := min_le_right _ _
    have hδ3_mul : δ * (4 * (|q.2 - p.2| + 1)) ≤ (b.2 - p.2) * (b.1 - q.1) :=
      (le_div_iff₀ hden).mp hδ3
    have hx2_bounds := abs_lt.mp hx2_abs
    have hx2_low : (b.2 - p.2) / 2 < x.2 - p.2 := by linarith
    have hx2_gt : p.2 < x.2 := by linarith
    have hmul_abs : |(x.1 - b.1) * (q.2 - p.2)| = |x.1 - b.1| * |q.2 - p.2| := abs_mul _ _
    have hneg_abs : -|(x.1 - b.1) * (q.2 - p.2)| ≤ (x.1 - b.1) * (q.2 - p.2) := neg_abs_le _
    have hprod1 : |x.1 - b.1| * |q.2 - p.2| ≤ δ * (|q.2 - p.2| + 1) := by
      nlinarith [abs_nonneg (q.2 - p.2)]
    have hprod2 : (b.2 - p.2) * (b.1 - q.1) / 2 < (b.1 - q.1) * (x.2 - p.2) := by
      have htmp := mul_lt_mul_of_pos_left hx2_low hdq
      linarith [show (b.1 - q.1) * ((b.2 - p.2) / 2) = (b.2 - p.2) * (b.1 - q.1) / 2 by ring]
    have hF_id : (x.1 - p.1) * (q.2 - p.2) - (q.1 - p.1) * (x.2 - p.2) =
        (x.1 - b.1) * (q.2 - p.2) + (b.1 - q.1) * (x.2 - p.2) := by
      rw [hp1]
      ring
    have hF_pos : 0 < (x.1 - p.1) * (q.2 - p.2) - (q.1 - p.1) * (x.2 - p.2) := by
      have hpos_prod : 0 < (b.2 - p.2) * (b.1 - q.1) := mul_pos hhp hdq
      linarith
    refine ⟨?_, ?_⟩
    · intro hx_seg
      rw [segment_eq_image] at hx_seg
      rcases hx_seg with ⟨t, _, htx⟩
      have hF_zero : (x.1 - p.1) * (q.2 - p.2) - (q.1 - p.1) * (x.2 - p.2) = 0 := by
        rw [← htx]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      linarith
    · have h_not_lt1 : ¬ ((x.1 - p.1) * (q.2 - p.2) < (q.1 - p.1) * (x.2 - p.2)) := by linarith
      have h_not_dn : ¬ (q.2 ≤ x.2 ∧ x.2 < p.2) := fun h => by linarith [h.2]
      simp [edgeCrossInt, h_not_lt1, h_not_dn]
  have hLexEdgeZero : ∀ (b p q : ℝ × ℝ), LexLt2D p b → LexLt2D q b →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball b δ,
        x ∉ segment ℝ p q ∧ edgeCrossInt p q x = 0 := by
    intro b p q hp hq
    rcases hp with hp1 | ⟨hp1, hp2⟩ <;> rcases hq with hq1 | ⟨hq1, hq2⟩
    · let δ : ℝ := min ((b.1 - p.1) / 2) ((b.1 - q.1) / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      refine ⟨δ, hδ_pos, ?_⟩
      intro x hx
      obtain ⟨hx1_abs, _⟩ := (hBallIff b x δ).mp hx
      have hx1_bounds := abs_lt.mp hx1_abs
      have hδp : δ ≤ (b.1 - p.1) / 2 := min_le_left _ _
      have hδq : δ ≤ (b.1 - q.1) / 2 := min_le_right _ _
      have hpx1 : p.1 < x.1 := by linarith
      have hqx1 : q.1 < x.1 := by linarith
      refine ⟨?_, ?_⟩
      · intro hx_seg
        rw [segment_eq_image] at hx_seg
        rcases hx_seg with ⟨t, ht, htx⟩
        have hx1_eq : x.1 = (1 - t) * p.1 + t * q.1 := by
          rw [← htx]
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        nlinarith [ht.1, ht.2]
      · dsimp [edgeCrossInt]
        split_ifs with h_up h_lt1 h_dn h_lt2
        · exfalso
          have h_id : (x.1 - p.1) * (q.2 - p.2) - (q.1 - p.1) * (x.2 - p.2) =
              (x.1 - p.1) * (q.2 - x.2) + (x.1 - q.1) * (x.2 - p.2) := by ring
          nlinarith [h_up.1, h_up.2]
        · rfl
        · exfalso
          have h_id : (x.1 - q.1) * (p.2 - q.2) - (p.1 - q.1) * (x.2 - q.2) =
              (x.1 - q.1) * (p.2 - x.2) + (x.1 - p.1) * (x.2 - q.2) := by ring
          nlinarith [h_dn.1, h_dn.2]
        · rfl
        · rfl
    · obtain ⟨δ, hδ_pos, hδ⟩ := hMixed b q p hq1 hq2 hp1
      refine ⟨δ, hδ_pos, ?_⟩
      intro x hx
      obtain ⟨hx_seg, hx_cross⟩ := hδ x hx
      refine ⟨?_, ?_⟩
      · rw [segment_symm]
        exact hx_seg
      · rw [hWind.1 q p x, hx_cross]
        simp
    · exact hMixed b p q hp1 hp2 hq1
    · let δ : ℝ := min ((b.2 - p.2) / 2) ((b.2 - q.2) / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      refine ⟨δ, hδ_pos, ?_⟩
      intro x hx
      obtain ⟨_, hx2_abs⟩ := (hBallIff b x δ).mp hx
      have hx2_bounds := abs_lt.mp hx2_abs
      have hδp : δ ≤ (b.2 - p.2) / 2 := min_le_left _ _
      have hδq : δ ≤ (b.2 - q.2) / 2 := min_le_right _ _
      have hpx2 : p.2 < x.2 := by linarith
      have hqx2 : q.2 < x.2 := by linarith
      refine ⟨?_, ?_⟩
      · intro hx_seg
        rw [segment_eq_image] at hx_seg
        rcases hx_seg with ⟨t, ht, htx⟩
        have hx2_eq : x.2 = (1 - t) * p.2 + t * q.2 := by
          rw [← htx]
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        nlinarith [ht.1, ht.2]
      · have h_not_up : ¬ (p.2 ≤ x.2 ∧ x.2 < q.2) := fun h => by linarith [h.2]
        have h_not_dn : ¬ (q.2 ≤ x.2 ∧ x.2 < p.2) := fun h => by linarith [h.2]
        simp [edgeCrossInt, h_not_up, h_not_dn]
  refine ⟨?_, ?_, ?_⟩
  · 
    intro Q hSimple
    obtain ⟨hLen3, hNeAdj, _, hDisjNonAdj⟩ := hSimple
    have hVertNe : ∀ (i j : Fin Q.length), i.val ≠ j.val → Q[i.val]'i.isLt ≠ Q[j.val]'j.isLt := by
      intro i j hne heq
      by_cases hij : (i.val + 1) % Q.length = j.val
      · have hnext : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            Q[j.val]'j.isLt := hGetEq Q _ _ _ _ hij
        exact hNeAdj i (heq.trans hnext.symm)
      · by_cases hji : (j.val + 1) % Q.length = i.val
        · have hnext : Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
              Q[i.val]'i.isLt := hGetEq Q _ _ _ _ hji
          exact hNeAdj j (heq.symm.trans hnext.symm)
        · have hDisj := hDisjNonAdj i j hne hij hji
          have hi_mem : Q[i.val]'i.isLt ∈
              segment ℝ (Q[i.val]'i.isLt)
                (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) :=
            left_mem_segment ℝ _ _
          have hj_mem : Q[i.val]'i.isLt ∈
              segment ℝ (Q[j.val]'j.isLt)
                (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
            rw [heq]
            exact left_mem_segment ℝ _ _
          exact Set.disjoint_left.mp hDisj hi_mem hj_mem
    have hUnivNe : (Finset.univ : Finset (Fin Q.length)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i₁, _, hi₁_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin Q.length))
        (fun i : Fin Q.length => (Q[i.val]'i.isLt).1) hUnivNe
    let S₁ : Finset (Fin Q.length) :=
      Finset.univ.filter (fun i : Fin Q.length => (Q[i.val]'i.isLt).1 = (Q[i₁.val]'i₁.isLt).1)
    have hi₁_mem : i₁ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    obtain ⟨i_max, hi_max_S₁, hi_max_snd⟩ :=
      Finset.exists_max_image S₁ (fun i : Fin Q.length => (Q[i.val]'i.isLt).2) ⟨i₁, hi₁_mem⟩
    have hi_max_fst : (Q[i_max.val]'i_max.isLt).1 = (Q[i₁.val]'i₁.isLt).1 :=
      (Finset.mem_filter.mp hi_max_S₁).2
    have hLexMaxAll : ∀ k : Fin Q.length, k.val ≠ i_max.val →
        LexLt2D (Q[k.val]'k.isLt) (Q[i_max.val]'i_max.isLt) := by
      intro k hk_ne
      have hk1_le : (Q[k.val]'k.isLt).1 ≤ (Q[i_max.val]'i_max.isLt).1 := by
        rw [hi_max_fst]
        exact hi₁_max k (Finset.mem_univ k)
      rcases lt_or_eq_of_le hk1_le with hk1_lt | hk1_eq
      · exact Or.inl hk1_lt
      · have hk_S₁ : k ∈ S₁ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1_eq.trans hi_max_fst⟩
        have hk2_le : (Q[k.val]'k.isLt).2 ≤ (Q[i_max.val]'i_max.isLt).2 :=
          hi_max_snd k hk_S₁
        rcases lt_or_eq_of_le hk2_le with hk2_lt | hk2_eq
        · exact Or.inr ⟨hk1_eq, hk2_lt⟩
        · exfalso
          exact hVertNe k i_max hk_ne (Prod.ext hk1_eq hk2_eq)
    refine ⟨i_max.val, i_max.isLt, ?_⟩
    dsimp only
    intro j hj_ne h0
    have hi_lt : i_max.val < Q.length := i_max.isLt
    have h0' : 0 < (Q.drop i_max.val ++ Q.take i_max.val).length := h0
    have hj' : j.val < (Q.drop i_max.val ++ Q.take i_max.val).length := j.isLt
    have hQ₀_len : (rotList2D Q i_max.val).length = Q.length := by
      simp [rotList2D]
    have hDropPos : 0 < (Q.drop i_max.val).length := by
      simp
    have hHeadEq : (rotList2D Q i_max.val)[0]'h0 = Q[i_max.val]'i_max.isLt := by
      change (Q.drop i_max.val ++ Q.take i_max.val)[0]'h0' = Q[i_max.val]'i_max.isLt
      rw [List.getElem_append_left hDropPos, List.getElem_drop]
      exact hGetEq Q _ _ _ _ (Nat.add_zero i_max.val)
    rw [hHeadEq]
    by_cases hlt_drop : j.val < (Q.drop i_max.val).length
    · have hk_lt : i_max.val + j.val < Q.length := by
        simp only [List.length_drop] at hlt_drop
        omega
      have hjEq : (rotList2D Q i_max.val)[j.val]'j.isLt = Q[i_max.val + j.val]'hk_lt := by
        change (Q.drop i_max.val ++ Q.take i_max.val)[j.val]'hj' = Q[i_max.val + j.val]'hk_lt
        rw [List.getElem_append_left hlt_drop, List.getElem_drop]
      rw [hjEq]
      exact hLexMaxAll ⟨i_max.val + j.val, hk_lt⟩ (by dsimp only; omega)
    · have hge_drop : (Q.drop i_max.val).length ≤ j.val := Nat.le_of_not_lt hlt_drop
      have hj_lt_Q : j.val < Q.length := Nat.lt_of_lt_of_eq j.isLt hQ₀_len
      have hk_lt : j.val - (Q.drop i_max.val).length < Q.length := by
        simp only [List.length_drop]
        omega
      have hk_ne : j.val - (Q.drop i_max.val).length ≠ i_max.val := by
        have hge' : Q.length - i_max.val ≤ j.val := by
          simpa only [List.length_drop] using hge_drop
        simp only [List.length_drop]
        omega
      have hjEq : (rotList2D Q i_max.val)[j.val]'j.isLt =
          Q[j.val - (Q.drop i_max.val).length]'hk_lt := by
        change (Q.drop i_max.val ++ Q.take i_max.val)[j.val]'hj' =
          Q[j.val - (Q.drop i_max.val).length]'hk_lt
        rw [List.getElem_append_right hge_drop, List.getElem_take]
      rw [hjEq]
      exact hLexMaxAll ⟨j.val - (Q.drop i_max.val).length, hk_lt⟩ (by dsimp only; exact hk_ne)
  · 
    intro P b hAll
    unfold wRay
    apply List.sum_eq_zero
    intro z hz
    rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
    have hp : LexLt2D (P[i.val]'i.isLt) b := hAll _ (List.getElem_mem _)
    have hq : LexLt2D (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) b :=
      hAll _ (List.getElem_mem _)
    obtain ⟨δ, hδ_pos, hδ⟩ := hLexEdgeZero b _ _ hp hq
    exact (hδ b (Metric.mem_ball_self hδ_pos)).2
  · 
    intro P hSimple h0 h1 hlast
    dsimp only
    intro hLex
    obtain ⟨hLen3, _, hAdjInter, _⟩ := hSimple
    let b := P[0]'h0
    let c := P[1]'h1
    let a := P[P.length - 1]'hlast
    have hc_lex : LexLt2D c b := hLex ⟨1, h1⟩ (by dsimp only; omega)
    have ha_lex : LexLt2D a b := hLex ⟨P.length - 1, hlast⟩ (by dsimp only; omega)
    have hNonCol : det2D (b - a) (c - a) ≠ 0 := by
      intro hDet0
      have hDetShift : (a.1 - b.1) * (c.2 - b.2) - (a.2 - b.2) * (c.1 - b.1) =
          -det2D (b - a) (c - a) := by
        dsimp [det2D]
        ring
      have hCross : (a.1 - b.1) * (c.2 - b.2) = (a.2 - b.2) * (c.1 - b.1) := by linarith
      have hScalar : ∃ lam : ℝ, 0 < lam ∧ c - b = lam • (a - b) := by
        rcases ha_lex with ha1 | ⟨ha1, ha2⟩
        · have hc1 : c.1 < b.1 := by
            rcases hc_lex with hc1 | ⟨hc1, hc2⟩
            · exact hc1
            · exfalso
              have hpos : 0 < (a.1 - b.1) * (c.2 - b.2) :=
                mul_pos_of_neg_of_neg (by linarith) (by linarith)
              have hzero : (a.2 - b.2) * (c.1 - b.1) = 0 := by
                rw [hc1, sub_self, mul_zero]
              linarith
          have ha1_ne : a.1 - b.1 ≠ 0 := by linarith
          refine ⟨(c.1 - b.1) / (a.1 - b.1), div_pos_of_neg_of_neg (by linarith) (by linarith), ?_⟩
          ext
          · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
            exact (div_mul_cancel₀ _ ha1_ne).symm
          · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
            rw [div_mul_eq_mul_div, eq_div_iff ha1_ne]
            linarith
        · have ha2_ne : a.2 - b.2 ≠ 0 := by linarith
          have hc1 : c.1 = b.1 := by
            have h0_lhs : (a.1 - b.1) * (c.2 - b.2) = 0 := by
              rw [ha1, sub_self, zero_mul]
            have h0_rhs : (a.2 - b.2) * (c.1 - b.1) = 0 := by linarith
            rcases mul_eq_zero.mp h0_rhs with h_abs | h_sub
            · exact False.elim (ha2_ne h_abs)
            · linarith
          have hc2 : c.2 < b.2 := by
            rcases hc_lex with hc1_lt | ⟨_, hc2⟩
            · linarith
            · exact hc2
          refine ⟨(c.2 - b.2) / (a.2 - b.2), div_pos_of_neg_of_neg (by linarith) (by linarith), ?_⟩
          ext
          · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, ha1, hc1, sub_self, mul_zero]
          · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
            exact (div_mul_cancel₀ _ ha2_ne).symm
      obtain ⟨lam, hlam_pos, hcb⟩ := hScalar
      have hcb1 : c.1 - b.1 = lam * (a.1 - b.1) := by
        simpa [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hcb
      have hcb2 : c.2 - b.2 = lam * (a.2 - b.2) := by
        simpa [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hcb
      have hMod0 : (P.length - 1 + 1) % P.length = 0 := by
        rw [show P.length - 1 + 1 = P.length by omega, Nat.mod_self]
      have hMod1 : (P.length - 1 + 2) % P.length = 1 := by
        rw [show P.length - 1 + 2 = 1 + P.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
      have hInterSub : segment ℝ a b ∩ segment ℝ b c ⊆ {b} := by
        have hRaw := hAdjInter ⟨P.length - 1, hlast⟩
        dsimp only at hRaw
        have hEqB : P[(P.length - 1 + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hlast)) = b :=
          hGetEq P _ _ _ _ hMod0
        have hEqC : P[(P.length - 1 + 2) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hlast)) = c :=
          hGetEq P _ _ _ _ hMod1
        simpa only [hEqB, hEqC] using hRaw
      rcases le_or_gt lam 1 with hlam_le | hlam_gt
      · have hc_ab : c ∈ segment ℝ a b := by
          rw [segment_symm, segment_eq_image]
          refine ⟨lam, ⟨le_of_lt hlam_pos, hlam_le⟩, ?_⟩
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            linarith
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            linarith
        have hc_eq_b : c = b := hInterSub ⟨hc_ab, right_mem_segment ℝ b c⟩
        rcases hc_lex with hlt | ⟨_, hlt⟩ <;> rw [hc_eq_b] at hlt <;> exact lt_irrefl _ hlt
      · let mu : ℝ := 1 / lam
        have hmu_pos : 0 < mu := one_div_pos.mpr hlam_pos
        have hmu_le : mu ≤ 1 := by
          dsimp [mu]
          rw [div_le_iff₀ hlam_pos]
          linarith
        have hlam_ne : lam ≠ 0 := hlam_pos.ne'
        have ha_bc : a ∈ segment ℝ b c := by
          rw [segment_eq_image]
          refine ⟨mu, ⟨le_of_lt hmu_pos, hmu_le⟩, ?_⟩
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mu]
            have h1' : (1 / lam) * (c.1 - b.1) = a.1 - b.1 := by
              rw [hcb1]
              field_simp [hlam_ne]
            linarith
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mu]
            have h2' : (1 / lam) * (c.2 - b.2) = a.2 - b.2 := by
              rw [hcb2]
              field_simp [hlam_ne]
            linarith
        have ha_eq_b : a = b := hInterSub ⟨left_mem_segment ℝ a b, ha_bc⟩
        rcases ha_lex with hlt | ⟨_, hlt⟩ <;> rw [ha_eq_b] at hlt <;> exact lt_irrefl _ hlt
    refine ⟨hNonCol, ?_⟩
    let D : ℝ := det2D (b - a) (c - a)
    let ε : ℤ := if 0 < D then 1 else -1
    have hε_cases : ε = 1 ∨ ε = -1 := by
      dsimp [ε]
      split_ifs <;> simp
    have hDetPos : 0 < (ε : ℝ) * D := by
      dsimp [ε]
      split_ifs with hD
      · simpa using hD
      · have hD_neg : D < 0 := lt_of_le_of_ne (le_of_not_gt hD) hNonCol
        push_cast
        linarith
    obtain ⟨δ_ca, hδ_ca_pos, hδ_ca⟩ := hLexEdgeZero b c a hc_lex ha_lex
    let i₀ : Fin P.length := ⟨0, h0⟩
    let i_last : Fin P.length := ⟨P.length - 1, hlast⟩
    have hi_ne : i_last ≠ i₀ := Fin.ne_of_val_ne (by dsimp only [i_last, i₀]; omega)
    have hEdgeRad : ∀ i : Fin P.length, ∃ r : ℝ, 0 < r ∧
        (i ≠ i₀ → i ≠ i_last → ∀ x ∈ Metric.ball b r,
          x ∉ segment ℝ (P[i.val]'i.isLt) (P[(i.val + 1) % P.length]'(Nat.mod_lt _ h0)) ∧
          edgeCrossInt (P[i.val]'i.isLt) (P[(i.val + 1) % P.length]'(Nat.mod_lt _ h0)) x = 0) := by
      intro i
      by_cases hi : i = i₀ ∨ i = i_last
      · refine ⟨1, one_pos, ?_⟩
        intro hne0 hnel
        exact False.elim (hi.elim hne0 hnel)
      · have hi0 : i ≠ i₀ := fun h => hi (Or.inl h)
        have hil : i ≠ i_last := fun h => hi (Or.inr h)
        have hi0_val : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hil_val : i.val ≠ P.length - 1 := fun h => hil (Fin.ext h)
        have hi_lt : i.val < P.length := i.isLt
        have hi1_lt : i.val + 1 < P.length := by omega
        have hi1_mod : (i.val + 1) % P.length = i.val + 1 := Nat.mod_eq_of_lt hi1_lt
        have hp_i : LexLt2D (P[i.val]'i.isLt) b := hLex i hi0_val
        have hq_i : LexLt2D (P[(i.val + 1) % P.length]'(Nat.mod_lt _ h0)) b :=
          hLex ⟨(i.val + 1) % P.length, Nat.mod_lt _ h0⟩ (by dsimp only; rw [hi1_mod]; omega)
        obtain ⟨r, hr_pos, hr⟩ := hLexEdgeZero b _ _ hp_i hq_i
        exact ⟨r, hr_pos, fun _ _ => hr⟩
    choose r_fn hr_pos hr_prop using hEdgeRad
    obtain ⟨i_min, _, hi_min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin P.length)) r_fn ⟨i₀, Finset.mem_univ _⟩
    let δ : ℝ := min δ_ca (r_fn i_min)
    have hδ_pos : 0 < δ := lt_min hδ_ca_pos (hr_pos i_min)
    obtain ⟨hTriOut, hTriIn, _⟩ := hWind.2.2.2.2.1 a b c ε hε_cases hDetPos
    have hMod0_head : (0 + 1) % P.length = 1 := Nat.mod_eq_of_lt h1
    have hMod0_last : (P.length - 1 + 1) % P.length = 0 := by
      rw [show P.length - 1 + 1 = P.length by omega, Nat.mod_self]
    have hLocalBall : ∀ x ∈ Metric.ball b δ,
        (x ∈ triInt2D (a, b, c) → x ∉ polyEdgeSet2D P ∧ wRay P x = ε) ∧
        (x ∉ triHull2D (a, b, c) → wRay P x = 0) := by
      intro x hx
      have hx_ca : x ∈ Metric.ball b δ_ca := Metric.ball_subset_ball (min_le_left _ _) hx
      have hx_ri : ∀ i : Fin P.length, x ∈ Metric.ball b (r_fn i) := fun i =>
        Metric.ball_subset_ball
          (le_trans (min_le_right _ _) (hi_min i (Finset.mem_univ i))) hx
      have hWRayEq : wRay P x = wRay [a, b, c] x := by
        unfold wRay
        rw [← Fin.sum_univ_def]
        let f : Fin P.length → ℤ := fun i =>
          edgeCrossInt (P[i.val]'i.isLt)
            (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x
        change (∑ i : Fin P.length, f i) = _
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)]
        have hi_last_mem : i_last ∈ Finset.univ.erase i₀ :=
          Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i₀) f hi_last_mem]
        have hRemZero : ∑ i ∈ (Finset.univ.erase i₀).erase i_last, f i = 0 := by
          apply Finset.sum_eq_zero
          intro i hi_mem
          obtain ⟨hi_nel, hi_mem0⟩ := Finset.mem_erase.mp hi_mem
          obtain ⟨hi_ne0, _⟩ := Finset.mem_erase.mp hi_mem0
          exact (hr_prop i hi_ne0 hi_nel x (hx_ri i)).2
        rw [hRemZero, add_zero]
        have hf0 : f i₀ = edgeCrossInt b c x := by
          dsimp [f, i₀]
          rw [hGetEq P ((0 + 1) % P.length) 1 _ h1 hMod0_head]
        have hfl : f i_last = edgeCrossInt a b x := by
          dsimp [f, i_last]
          rw [hGetEq P ((P.length - 1 + 1) % P.length) 0 _ h0 hMod0_last]
        rw [hf0, hfl]
        have hca_zero : edgeCrossInt c a x = 0 := (hδ_ca x hx_ca).2
        simp only [List.length_cons, List.length_nil, List.finRange_succ, List.finRange_zero,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        change edgeCrossInt b c x + edgeCrossInt a b x =
          edgeCrossInt a b x + (edgeCrossInt b c x + (edgeCrossInt c a x + 0))
        rw [hca_zero]
        omega
      have hEdgeSub : x ∈ polyEdgeSet2D P → x ∈ triEdges2D (a, b, c) := by
        intro hx_poly
        rcases Set.mem_iUnion.mp hx_poly with ⟨i, hx_seg⟩
        by_cases hi0 : i = i₀
        · subst hi0
          have hx_bc : x ∈ segment ℝ b c := by
            dsimp [i₀] at hx_seg
            rwa [hGetEq P ((0 + 1) % P.length) 1 _ h1 hMod0_head] at hx_seg
          exact Or.inl (Or.inr hx_bc)
        · by_cases hil : i = i_last
          · subst hil
            have hx_ab : x ∈ segment ℝ a b := by
              dsimp [i_last] at hx_seg
              rwa [hGetEq P ((P.length - 1 + 1) % P.length) 0 _ h0 hMod0_last] at hx_seg
            exact Or.inl (Or.inl hx_ab)
          · exact False.elim ((hr_prop i hi0 hil x (hx_ri i)).1 hx_seg)
      refine ⟨?_, ?_⟩
      · intro hx_int
        exact ⟨fun h => hx_int.2 (hEdgeSub h), hWRayEq.trans (hTriIn x hx_int)⟩
      · intro hx_out
        exact hWRayEq.trans (hTriOut x hx_out)
    
    let K_b : ℝ := |a.1 - b.1| + |a.2 - b.2| + |c.1 - b.1| + |c.2 - b.2| + 1
    have hKb_pos : 0 < K_b := by positivity
    have h2Kb_pos : 0 < 2 * K_b := by positivity
    let η : ℝ := min (1 / 4) (δ / (2 * K_b))
    have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ_pos h2Kb_pos)
    have hη_le : η ≤ 1 / 4 := min_le_left _ _
    have hη_mul : η * (2 * K_b) ≤ δ := (le_div_iff₀ h2Kb_pos).mp (min_le_right _ _)
    let x_in : ℝ × ℝ := (1 - 2 * η) • b + η • a + η • c
    have hx_in_ball : x_in ∈ Metric.ball b δ := by
      rw [hBallIff]
      have hx1_sub : x_in.1 - b.1 = η * (a.1 - b.1) + η * (c.1 - b.1) := by
        dsimp [x_in]
        ring
      have hx2_sub : x_in.2 - b.2 = η * (a.2 - b.2) + η * (c.2 - b.2) := by
        dsimp [x_in]
        ring
      have habs1 : |x_in.1 - b.1| ≤ η * (|a.1 - b.1| + |c.1 - b.1|) := by
        rw [hx1_sub]
        calc |η * (a.1 - b.1) + η * (c.1 - b.1)|
            ≤ |η * (a.1 - b.1)| + |η * (c.1 - b.1)| := abs_add_le _ _
          _ = |η| * |a.1 - b.1| + |η| * |c.1 - b.1| := by rw [abs_mul, abs_mul]
          _ = η * (|a.1 - b.1| + |c.1 - b.1|) := by rw [abs_of_pos hη_pos]; ring
      have habs2 : |x_in.2 - b.2| ≤ η * (|a.2 - b.2| + |c.2 - b.2|) := by
        rw [hx2_sub]
        calc |η * (a.2 - b.2) + η * (c.2 - b.2)|
            ≤ |η * (a.2 - b.2)| + |η * (c.2 - b.2)| := abs_add_le _ _
          _ = |η| * |a.2 - b.2| + |η| * |c.2 - b.2| := by rw [abs_mul, abs_mul]
          _ = η * (|a.2 - b.2| + |c.2 - b.2|) := by rw [abs_of_pos hη_pos]; ring
      have hlt1 : |a.1 - b.1| + |c.1 - b.1| < 2 * K_b := by
        dsimp [K_b]
        linarith [abs_nonneg (a.1 - b.1), abs_nonneg (a.2 - b.2),
                  abs_nonneg (c.1 - b.1), abs_nonneg (c.2 - b.2)]
      have hlt2 : |a.2 - b.2| + |c.2 - b.2| < 2 * K_b := by
        dsimp [K_b]
        linarith [abs_nonneg (a.1 - b.1), abs_nonneg (a.2 - b.2),
                  abs_nonneg (c.1 - b.1), abs_nonneg (c.2 - b.2)]
      refine ⟨?_, ?_⟩
      · exact lt_of_le_of_lt habs1 (lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt1 hη_pos) hη_mul)
      · exact lt_of_le_of_lt habs2 (lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt2 hη_pos) hη_mul)
    have hx_in_hull : x_in ∈ triHull2D (a, b, c) := by
      change x_in ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))
      have hConv := convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))
      have ha_mem : a ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hb_mem : b ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hc_mem : c ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      let m_ac : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • c
      have hm_mem : m_ac ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
        hConv ha_mem hc_mem (by norm_num) (by norm_num) (by norm_num)
      have hx_comb : x_in = (1 - 2 * η) • b + (2 * η) • m_ac := by
        ext <;> dsimp [x_in, m_ac] <;> ring
      rw [hx_comb]
      exact hConv hb_mem hm_mem (by linarith) (by linarith) (by ring)
    have hx_in_not_edges : x_in ∉ triEdges2D (a, b, c) := by
      let Δ : ℝ := det2D (a - b) (c - b)
      have hΔ_eq : Δ = -D := by
        dsimp [Δ, D, det2D]
        ring
      have hΔ_ne : Δ ≠ 0 := by
        intro h0_Δ
        apply hNonCol
        change D = 0
        linarith
      have hDet_ab : det2D (a - b) (x_in - b) = η * Δ := by
        dsimp [x_in, Δ, det2D]
        ring
      have hDet_bc : det2D (x_in - b) (c - b) = η * Δ := by
        dsimp [x_in, Δ, det2D]
        ring
      intro hx_edges
      rcases hx_edges with (hx_ab | hx_bc) | hx_ca_seg
      · rw [segment_eq_image] at hx_ab
        rcases hx_ab with ⟨t, _, htx⟩
        have hZero : det2D (a - b) (x_in - b) = 0 := by
          rw [← htx]
          simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        exact mul_ne_zero hη_pos.ne' hΔ_ne (hDet_ab.symm.trans hZero)
      · rw [segment_eq_image] at hx_bc
        rcases hx_bc with ⟨t, _, htx⟩
        have hZero : det2D (x_in - b) (c - b) = 0 := by
          rw [← htx]
          simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        exact mul_ne_zero hη_pos.ne' hΔ_ne (hDet_bc.symm.trans hZero)
      · rw [segment_eq_image] at hx_ca_seg
        rcases hx_ca_seg with ⟨t, _, htx⟩
        have hSumΔ : det2D (x_in - b) (c - b) + det2D (a - b) (x_in - b) = Δ := by
          rw [← htx]
          simp only [Δ, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hDet_bc, hDet_ab] at hSumΔ
        have hMulZero : (2 * η - 1) * Δ = 0 := by linarith
        exact mul_ne_zero (by linarith : 2 * η - 1 ≠ 0) hΔ_ne hMulZero
    have hx_in_int : x_in ∈ triInt2D (a, b, c) := ⟨hx_in_hull, hx_in_not_edges⟩
    obtain ⟨hx_in_not_poly, hx_in_w⟩ := (hLocalBall x_in hx_in_ball).1 hx_in_int
    exact ⟨ε, δ, hε_cases, hDetPos, hδ_pos, hLocalBall,
      ⟨x_in, hx_in_ball, hx_in_int, hx_in_not_poly, hx_in_w⟩⟩

