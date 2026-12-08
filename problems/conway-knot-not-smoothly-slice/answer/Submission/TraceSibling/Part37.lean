import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part36

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem single_piccirillo_polygon_arc_and_skel_geometry (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray R : ℝ) (tc : PicTargetCounts)
    (hData : NormalizedPiccirilloData P τ k_ray η_ray)
    (hR : 0 < R)
    (hInHalf : P.image ⊆ openCube3 (R / 2))
    (hValidTc : PicValidTargetFor τ k_ray tc)
    (hComb : PicCombinatorialCellSpec tc) :
    (0 < η_ray / 2 ∧ η_ray / 2 < R) ∧
    (P.image = ⋃ e ∈ picSingleKnotEdges3D P τ k_ray η_ray tc, segment ℝ e.1 e.2) ∧
    (picSingleKnotEdges3D P τ k_ray η_ray tc).length = (picAllKnotSegZPairs tc).length ∧
    (picSingleKnotEdges3D P τ k_ray η_ray tc).length = (picSkelKnotEdgeIDs tc).length ∧
    (∀ (idx : ℕ)
       (h1 : idx < (picSingleKnotEdges3D P τ k_ray η_ray tc).length)
       (h2 : idx < (picAllKnotSegZPairs tc).length)
       (h3 : idx < (picSkelKnotEdgeIDs tc).length),
      let e3 := (picSingleKnotEdges3D P τ k_ray η_ray tc)[idx]'h1
      let zp := (picAllKnotSegZPairs tc)[idx]'h2
      let uv := (picSkelKnotEdgeIDs tc)[idx]'h3
      projZ e3.1 = zp.1 ∧
      projZ e3.2 = zp.2 ∧
      projXY e3.1 = picEvalSkelVert P τ k_ray η_ray R tc uv.1 ∧
      projXY e3.2 = picEvalSkelVert P τ k_ray η_ray R tc uv.2) ∧
    (∀ v : PicSkelVert, PicValidSkelVert tc v →
      picEvalSkelVert P τ k_ray η_ray R tc v ∈ closedSquare2 R) ∧
    (∀ u v : PicSkelVert,
      PicValidSkelVert tc u → PicValidSkelVert tc v →
      picEvalSkelVert P τ k_ray η_ray R tc u = picEvalSkelVert P τ k_ray η_ray R tc v →
      u = v) ∧
    (∀ k₁ k₂ : Fin (picSkelEdgeIDs tc).length,
      let e₁ := (picSkelEdgeIDs tc)[k₁.val]'k₁.isLt
      let e₂ := (picSkelEdgeIDs tc)[k₂.val]'k₂.isLt
      let ev := picEvalSkelVert P τ k_ray η_ray R tc
      ∀ p ∈ openSegment ℝ (ev e₁.1) (ev e₁.2),
        p ∉ ({ev e₂.1, ev e₂.2} : Set (ℝ × ℝ)) ∧
        (p ∈ openSegment ℝ (ev e₂.1) (ev e₂.2) → k₁ = k₂)) ∧
    PicArcParamSpec P τ k_ray η_ray R tc ∧
    (∀ f : Fin 58, IsSimplePoly2D (picSingleFacePoly2D P τ k_ray η_ray R tc f)) :=
by
  have hProjXY_aff : ∀ (a b : ℝ) (X Y : R3),
      projXY (a • X + b • Y) = a • projXY X + b • projXY Y := by
    intro a b X Y
    ext <;> simp [projXY]
  have hProjZ_aff : ∀ (a b : ℝ) (X Y : R3),
      projZ (a • X + b • Y) = a * projZ X + b * projZ Y := by
    intro a b X Y
    simp [projZ]
  have hChainCons2 : ∀ {α : Type} (x y : α) (zs : List α),
      chainAdjPairs (x :: y :: zs) = (x, y) :: chainAdjPairs (y :: zs) := by
    intro α x y zs
    unfold chainAdjPairs
    simp only [List.length_cons, Nat.add_sub_cancel, List.range_succ_eq_map,
      List.filterMap_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, List.filterMap_map]
    rfl
  have hChainMap : ∀ {α β : Type} (g : α → β) (L : List α),
      chainAdjPairs (L.map g) = (chainAdjPairs L).map (fun p => (g p.1, g p.2)) := by
    intro α β g L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y zs =>
        simp only [List.map_cons] at ih ⊢
        rw [hChainCons2, hChainCons2, List.map_cons, ih]
  have hChainMem : ∀ {α : Type} (L : List α) (uv : α × α),
      uv ∈ chainAdjPairs L ↔
        ∃ (i : ℕ) (hi1 : i + 1 < L.length),
          uv = (L[i]'(Nat.lt_of_succ_lt hi1), L[i + 1]'hi1) := by
    intro α L
    induction L with
    | nil =>
      intro uv
      simp [chainAdjPairs]
    | cons x xs ih =>
      intro uv
      cases xs with
      | nil =>
        simp [chainAdjPairs]
      | cons y zs =>
        rw [hChainCons2, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨i, hi1, rfl⟩)
          · exact ⟨0, by simp, rfl⟩
          · exact ⟨i + 1, Nat.succ_lt_succ hi1, rfl⟩
        · rintro ⟨i, hi1, rfl⟩
          cases i with
          | zero => exact Or.inl rfl
          | succ i' =>
            exact Or.inr ⟨i', Nat.lt_of_succ_lt_succ hi1, rfl⟩
  
  
  
  let V := P.vertices
  let N := V.length
  have hV3 : 3 ≤ N := P.three_le
  have hN_ne : V.length ≠ 0 := by omega
  have hN_pos : 0 < N := by omega
  have hN_pos_int : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN_pos
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_ne_real : (N : ℝ) ≠ 0 := ne_of_gt hN_pos_real
  have hPer : ∀ (t : ℝ) (q : ℤ), plCurve V (t + (q : ℝ) * (N : ℝ)) = plCurve V t := by
    intro t q
    unfold plCurve
    simp only [hN_ne, ↓reduceDIte]
    have hdiv : (t + (q : ℝ) * (N : ℝ)) / (N : ℝ) = t / (N : ℝ) + (q : ℝ) := by
      rw [add_div, mul_div_cancel_right₀ _ hN_ne_real]
    have hfl : Int.floor ((t + (q : ℝ) * (N : ℝ)) / (N : ℝ)) =
        Int.floor (t / (N : ℝ)) + q := by
      rw [hdiv, Int.floor_add_intCast]
    have hs : (t + (q : ℝ) * (N : ℝ)) -
        (N : ℝ) * (Int.floor ((t + (q : ℝ) * (N : ℝ)) / (N : ℝ)) : ℝ) =
        t - (N : ℝ) * (Int.floor (t / (N : ℝ)) : ℝ) := by
      rw [hfl, Int.cast_add]
      ring
    simp only [show (V.length : ℝ) = (N : ℝ) from rfl, hs]
  have hMemImg : ∀ t : ℝ, plCurve V t ∈ P.image := by
    intro t
    change plCurve V t ∈ plCurve V '' Set.Ico (0 : ℝ) (N : ℝ)
    let q : ℤ := Int.floor (t / (N : ℝ))
    let s : ℝ := t - (N : ℝ) * (q : ℝ)
    have hs0 : 0 ≤ s := by
      have h1 : (q : ℝ) ≤ t / (N : ℝ) := Int.floor_le _
      have h2 : (q : ℝ) * (N : ℝ) ≤ t := (le_div_iff₀ hN_pos_real).mp h1
      dsimp only [s]; linarith
    have hsN : s < (N : ℝ) := by
      have h1 : t / (N : ℝ) < (q : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 : t < ((q : ℝ) + 1) * (N : ℝ) := (div_lt_iff₀ hN_pos_real).mp h1
      dsimp only [s]; linarith
    refine ⟨s, ⟨hs0, hsN⟩, ?_⟩
    have ht : s + (q : ℝ) * (N : ℝ) = t := by dsimp only [s]; ring
    rw [← ht, hPer]
  have hShiftImg : ∀ t₀ : ℝ,
      plCurve V '' Set.Icc t₀ (t₀ + (N : ℝ)) = P.image := by
    intro t₀
    ext y
    constructor
    · rintro ⟨t, _, rfl⟩
      exact hMemImg t
    · rintro ⟨u, ⟨hu0, huN⟩, rfl⟩
      let q : ℤ := Int.floor ((t₀ - u) / (N : ℝ)) + 1
      let t : ℝ := u + (q : ℝ) * (N : ℝ)
      have ht_lo : t₀ ≤ t := by
        have h1 : (t₀ - u) / (N : ℝ) < (Int.floor ((t₀ - u) / (N : ℝ)) : ℝ) + 1 :=
          Int.lt_floor_add_one _
        have h2 : t₀ - u < ((Int.floor ((t₀ - u) / (N : ℝ)) : ℝ) + 1) * (N : ℝ) :=
          (div_lt_iff₀ hN_pos_real).mp h1
        dsimp only [t, q]
        push_cast
        linarith
      have ht_hi : t ≤ t₀ + (N : ℝ) := by
        have h1 : (Int.floor ((t₀ - u) / (N : ℝ)) : ℝ) ≤ (t₀ - u) / (N : ℝ) :=
          Int.floor_le _
        have h2 : (Int.floor ((t₀ - u) / (N : ℝ)) : ℝ) * (N : ℝ) ≤ t₀ - u :=
          (le_div_iff₀ hN_pos_real).mp h1
        dsimp only [t, q]
        push_cast
        linarith
      exact ⟨t, ⟨ht_lo, ht_hi⟩, hPer u q⟩
  have hEvalCell : ∀ (r : ℕ) (hr : r < N) (u : ℝ), 0 ≤ u → u < 1 →
      plCurve V ((r : ℝ) + u) =
        (1 - u) • (V[r]'hr) + u • (V[(r + 1) % N]'(Nat.mod_lt _ hN_pos)) := by
    intro r hr u hu0 hu1
    unfold plCurve
    simp only [hN_ne, ↓reduceDIte]
    have hr1 : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hr
    have hs0 : 0 ≤ (r : ℝ) + u := by
      have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
    have hsN : (r : ℝ) + u < (N : ℝ) := by linarith
    have hfl_div : Int.floor (((r : ℝ) + u) / (N : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · simp only [Int.cast_zero]
        exact div_nonneg hs0 (le_of_lt hN_pos_real)
      · simp only [Int.cast_zero, zero_add]
        exact (div_lt_one hN_pos_real).mpr hsN
    have hs_eq : ((r : ℝ) + u) - (N : ℝ) * (Int.floor (((r : ℝ) + u) / (N : ℝ)) : ℝ) =
        (r : ℝ) + u := by
      rw [hfl_div]; simp
    have hfl_u : Int.floor u = 0 := by
      rw [Int.floor_eq_iff]
      simp [hu0, hu1]
    have hfl_s : Int.floor ((r : ℝ) + u) = (r : ℤ) := by
      have hcast : ((r : ℝ) + u) = ((r : ℤ) : ℝ) + u := by simp
      rw [hcast, Int.floor_intCast_add, hfl_u, add_zero]
    simp only [show (V.length : ℝ) = (N : ℝ) from rfl, hs_eq, hfl_s]
    have htoNat : ((r : ℤ)).toNat = r := rfl
    have hr' : r < V.length := hr
    simp only [htoNat, Nat.mod_eq_of_lt hr', add_sub_cancel_left]
    rfl
  have hIntEval : ∀ n : ℤ,
      let r := (n % (N : ℤ)).toNat
      have hr : r < N := by
        have h0 := Int.emod_nonneg n (ne_of_gt hN_pos_int)
        have h1 := Int.emod_lt_of_pos n hN_pos_int
        omega
      plCurve V (n : ℝ) = V[r]'hr := by
    intro n
    dsimp only
    have h0 : 0 ≤ n % (N : ℤ) := Int.emod_nonneg n (ne_of_gt hN_pos_int)
    have h1 : n % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos n hN_pos_int
    let r := (n % (N : ℤ)).toNat
    have hr : r < N := by omega
    have hr_cast : (r : ℤ) = n % (N : ℤ) := Int.toNat_of_nonneg h0
    have hn_eq : (n : ℝ) = ((r : ℝ) + 0) + ((n / (N : ℤ) : ℤ) : ℝ) * (N : ℝ) := by
      have hdiv := Int.mul_ediv_add_emod n (N : ℤ)
      have hdivR : ((N : ℤ) : ℝ) * ((n / (N : ℤ) : ℤ) : ℝ) + ((n % (N : ℤ) : ℤ) : ℝ) = (n : ℝ) := by
        exact_mod_cast hdiv
      rw [← hr_cast] at hdivR
      push_cast at hdivR
      linarith
    rw [hn_eq, hPer, hEvalCell r hr 0 (le_refl 0) zero_lt_one]
    simp [r]
  have hModSucc : ∀ m : ℤ,
      (((m + 1) % (N : ℤ)).toNat) = ((m % (N : ℤ)).toNat + 1) % N := by
    intro m
    have h0 : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m (ne_of_gt hN_pos_int)
    have h1 : m % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos m hN_pos_int
    let r := (m % (N : ℤ)).toNat
    have hr : r < N := by omega
    have hr_cast : (r : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg h0
    have hm_decomp : (N : ℤ) * (m / (N : ℤ)) + (r : ℤ) = m := by
      rw [hr_cast]
      exact Int.mul_ediv_add_emod m (N : ℤ)
    by_cases hlt : r + 1 < N
    · have hm1 : m + 1 = ((r + 1 : ℕ) : ℤ) + (N : ℤ) * (m / (N : ℤ)) := by
        push_cast; omega
      have hmod : (m + 1) % (N : ℤ) = ((r + 1 : ℕ) : ℤ) := by
        rw [hm1, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)
      rw [hmod]
      change r + 1 = (r + 1) % N
      exact (Nat.mod_eq_of_lt hlt).symm
    · have heq : r + 1 = N := by omega
      have hm1 : m + 1 = (N : ℤ) * (m / (N : ℤ) + 1) := by
        have : (r : ℤ) + 1 = (N : ℤ) := by exact_mod_cast heq
        linarith
      have hmod : (m + 1) % (N : ℤ) = 0 := by
        rw [hm1, Int.mul_emod_right]
      rw [hmod]
      change 0 = (r + 1) % N
      rw [heq, Nat.mod_self]
  have hCellAff : ∀ (m : ℤ),
      let r := (m % (N : ℤ)).toNat
      have hr : r < N := by
        have := Int.emod_nonneg m (ne_of_gt hN_pos_int)
        have := Int.emod_lt_of_pos m hN_pos_int
        omega
      ∀ t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
        plCurve V t = (1 - (t - (m : ℝ))) • (V[r]'hr) +
          (t - (m : ℝ)) • (V[(r + 1) % N]'(Nat.mod_lt _ hN_pos)) := by
    intro m
    dsimp only
    have h0 : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m (ne_of_gt hN_pos_int)
    have h1 : m % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos m hN_pos_int
    let r := (m % (N : ℤ)).toNat
    have hr : r < N := by omega
    have hr_cast : (r : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg h0
    intro t ⟨ht_lo, ht_hi⟩
    rcases eq_or_lt_of_le ht_hi with ht_eq | ht_lt
    · rw [ht_eq]
      have hcast1 : (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) := by push_cast; ring
      rw [hcast1, hIntEval (m + 1)]
      simp only [← hcast1, add_sub_cancel_left, sub_self, zero_smul, one_smul, zero_add]
      congr 1
      exact hModSucc m
    · let u := t - (m : ℝ)
      have hu0 : 0 ≤ u := by dsimp only [u]; linarith
      have hu1 : u < 1 := by dsimp only [u]; linarith
      have hm_decomp := Int.mul_ediv_add_emod m (N : ℤ)
      have hmR : ((N : ℤ) : ℝ) * ((m / (N : ℤ) : ℤ) : ℝ) + (r : ℝ) = (m : ℝ) := by
        have : (N : ℤ) * (m / (N : ℤ)) + (r : ℤ) = m := by rw [hr_cast]; exact hm_decomp
        exact_mod_cast this
      have ht_eq : t = ((r : ℝ) + u) + ((m / (N : ℤ) : ℤ) : ℝ) * (N : ℝ) := by
        dsimp only [u]; push_cast at hmR; linarith
      have hpl : plCurve V t = plCurve V ((r : ℝ) + u) := by
        rw [ht_eq, hPer]
      rw [hpl, hEvalCell r hr u hu0 hu1]
  have hCellSegs : ∀ (m : ℤ) (s₀ s₁ : ℝ),
      (m : ℝ) ≤ s₀ → s₀ < s₁ → s₁ ≤ (m : ℝ) + 1 →
      plCurve V '' Set.Icc s₀ s₁ = segment ℝ (plCurve V s₀) (plCurve V s₁) ∧
      (projXY ∘ plCurve V) '' Set.Icc s₀ s₁ =
        segment ℝ (projXY (plCurve V s₀)) (projXY (plCurve V s₁)) ∧
      (projXY ∘ plCurve V) '' Set.Ioo s₀ s₁ =
        openSegment ℝ (projXY (plCurve V s₀)) (projXY (plCurve V s₁)) := by
    intro m s₀ s₁ hs₀ hlt hs₁
    let g : ℝ → ℝ := fun θ => (1 - θ) * s₀ + θ * s₁
    have hg_aff : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        plCurve V (g θ) = (1 - θ) • plCurve V s₀ + θ • plCurve V s₁ := by
      intro θ ⟨hθ0, hθ1⟩
      have hg_lo : (m : ℝ) ≤ g θ := by
        dsimp only [g]
        nlinarith
      have hg_hi : g θ ≤ (m : ℝ) + 1 := by
        dsimp only [g]
        nlinarith
      rw [hCellAff m (g θ) ⟨hg_lo, hg_hi⟩,
          hCellAff m s₀ ⟨hs₀, le_trans (le_of_lt hlt) hs₁⟩,
          hCellAff m s₁ ⟨le_trans hs₀ (le_of_lt hlt), hs₁⟩]
      ext j
      simp [g]
      ring
    have hg_Icc : g '' Set.Icc (0 : ℝ) 1 = Set.Icc s₀ s₁ := by
      ext t
      constructor
      · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        dsimp only [g]
        exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨ht0, ht1⟩
        have hpos : 0 < s₁ - s₀ := by linarith
        refine ⟨(t - s₀) / (s₁ - s₀), ⟨div_nonneg (by linarith) (le_of_lt hpos),
          (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
        dsimp only [g]
        have hne : s₁ - s₀ ≠ 0 := ne_of_gt hpos
        field_simp [hne]
        ring
    have hg_Ioo : g '' Set.Ioo (0 : ℝ) 1 = Set.Ioo s₀ s₁ := by
      ext t
      constructor
      · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        dsimp only [g]
        exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨ht0, ht1⟩
        have hpos : 0 < s₁ - s₀ := by linarith
        refine ⟨(t - s₀) / (s₁ - s₀), ⟨div_pos (by linarith) hpos,
          (div_lt_one hpos).mpr (by linarith)⟩, ?_⟩
        dsimp only [g]
        have hne : s₁ - s₀ ≠ 0 := ne_of_gt hpos
        field_simp [hne]
        ring
    refine ⟨?_, ?_, ?_⟩
    · rw [← hg_Icc, ← Set.image_comp, segment_eq_image ℝ]
      apply Set.image_congr
      intro θ hθ
      exact hg_aff θ hθ
    · rw [← hg_Icc, ← Set.image_comp, segment_eq_image ℝ]
      apply Set.image_congr
      intro θ hθ
      simp only [Function.comp_apply, hg_aff θ hθ, hProjXY_aff]
    · rw [← hg_Ioo, ← Set.image_comp, openSegment_eq_image ℝ]
      apply Set.image_congr
      intro θ hθ
      simp only [Function.comp_apply, hg_aff θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩, hProjXY_aff]
  
  
  
  rcases hData with ⟨_hSimpP, hN880, hProj, hTau1Pos, hTau110Lt, hFloorGap, hVertZ,
    hKrayLo, hKrayHi, hEtaPos, hpBot, hpTop, hEastClear⟩
  rcases hProj with ⟨_hV3', _hDiagBool, _hEdgeXYNe, _hIntProjInj, hTauMono, hTauPerRaw,
    hTauNotInt, hOpenInj, hOpenTau, hCrSpec⟩
  have hPicLen : piccirilloDiagram.length = 55 := rfl
  have hTauPer : ∀ k : ℤ, τ (k + 110) = τ k + (N : ℝ) := by
    intro k
    have h := hTauPerRaw k
    rw [hPicLen] at h
    simpa using h
  have hEndCrBool :
      ((List.range 110).map (· + 1)).all (fun b =>
        let r := picArcEndCrossing b
        let c := piccirilloDiagram[r.val]'r.isLt
        (c.1 == b) || (crossingOverIn c == b)) = true := by decide
  have hOverRangeBool :
      (List.finRange 55).all (fun r =>
        let o := crossingOverIn (piccirilloDiagram[r.val]'r.isLt)
        Nat.ble 1 o && Nat.ble o 107) = true := by decide
  have hOverListBool :
      ((List.range 110).map (· + 1)).all (fun b =>
        picOverInList.contains b ==
          (List.finRange 55).any (fun r =>
            crossingOverIn (piccirilloDiagram[r.val]'r.isLt) == b)) = true := by decide
  have hArcFlags :
      picArcStartIsOver 1 = false ∧
      picArcStartIsOver 73 = false ∧
      picArcEndIsOver 73 = true := by decide
  let ev := picEvalSkelVert P τ k_ray η_ray R tc
  have hEndCrProj : ∀ b : ℕ, 1 ≤ b → b ≤ 110 →
      ev (PicSkelVert.crossing (picArcEndCrossing b)) =
        projXY (plCurve V (τ (b : ℤ))) := by
    intro b hb1 hb110
    have hb_mem : b ∈ (List.range 110).map (· + 1) := by
      rw [List.mem_map]
      exact ⟨b - 1, List.mem_range.mpr (by omega), by omega⟩
    have hcheck := List.all_eq_true.mp hEndCrBool b hb_mem
    dsimp only at hcheck
    let r := picArcEndCrossing b
    let c := piccirilloDiagram[r.val]'r.isLt
    change projXY (plCurve P.vertices (τ (c.1 : ℤ))) = projXY (plCurve P.vertices (τ (b : ℤ)))
    simp only [Bool.or_eq_true, beq_iff_eq] at hcheck
    rcases hcheck with h_u | h_o
    · rw [h_u]
    · have hcr : projXY (plCurve P.vertices (τ (c.1 : ℤ))) =
          projXY (plCurve P.vertices (τ (crossingOverIn c : ℤ))) := (hCrSpec r).1
      have ho_eq : projXY (plCurve P.vertices (τ (crossingOverIn c : ℤ))) =
          projXY (plCurve P.vertices (τ (b : ℤ))) :=
        congrArg (fun k : ℕ => projXY (plCurve P.vertices (τ (k : ℤ)))) h_o
      exact hcr.trans ho_eq
  have hOverRange : ∀ r : Fin 55,
      1 ≤ crossingOverIn (piccirilloDiagram[r.val]'r.isLt) ∧
      crossingOverIn (piccirilloDiagram[r.val]'r.isLt) ≤ 107 := by
    intro r
    have hr := List.all_eq_true.mp hOverRangeBool r (List.mem_finRange r)
    simp only [Bool.and_eq_true, Nat.ble_eq] at hr
    exact hr
  have hOverMem : ∀ b : ℕ, 1 ≤ b → b ≤ 110 →
      (picOverInList.contains b = true ↔
        ∃ r : Fin 55, crossingOverIn (piccirilloDiagram[r.val]'r.isLt) = b) := by
    intro b hb1 hb110
    have hb_mem : b ∈ (List.range 110).map (· + 1) := by
      rw [List.mem_map]
      exact ⟨b - 1, List.mem_range.mpr (by omega), by omega⟩
    have h := List.all_eq_true.mp hOverListBool b hb_mem
    simp only [beq_iff_eq] at h
    rw [h, List.any_eq_true]
    constructor
    · rintro ⟨r, _, hr⟩
      exact ⟨r, beq_iff_eq.mp hr⟩
    · rintro ⟨r, hr⟩
      exact ⟨r, List.mem_finRange r, beq_iff_eq.mpr hr⟩
  have hFloorStep : ∀ (k : ℤ) (d : ℕ),
      Int.floor (τ k) + 8 * (d : ℤ) ≤ Int.floor (τ (k + (d : ℤ))) := by
    intro k d
    induction d with
    | zero => simp
    | succ d' ih =>
      have hstep := hFloorGap (k + (d' : ℤ))
      have heq : k + ((d' + 1 : ℕ) : ℤ) = (k + (d' : ℤ)) + 1 := by push_cast; ring
      rw [heq]
      push_cast
      omega
  have hFloor110 : Int.floor (τ 110) = Int.floor (τ 0) + (N : ℤ) := by
    have h := hTauPer 0
    simp only [zero_add] at h
    have hcast : τ 110 = τ 0 + ((N : ℤ) : ℝ) := by exact_mod_cast h
    rw [hcast, Int.floor_add_intCast]
  have hVertZNonWrap : ∀ n : ℤ,
      Int.floor (τ 0) ≤ n → n ≤ Int.floor (τ 110) + 1 →
      projZ (plCurve V (n : ℝ)) =
        if ∃ r : Fin 55,
          let n_r := Int.floor (τ (crossingOverIn (piccirilloDiagram[r.val]'r.isLt) : ℤ))
          n = n_r ∨ n = n_r + 1
        then 1 else 0 := by
    intro n hn_lo hn_hi
    rw [hIntEval n]
    have h0 : 0 ≤ n % (N : ℤ) := Int.emod_nonneg n (ne_of_gt hN_pos_int)
    have h1 : n % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos n hN_pos_int
    let idx_n : Fin P.vertices.length := ⟨(n % (N : ℤ)).toNat, show (n % (N : ℤ)).toNat < N by omega⟩
    change projZ (P.vertices[idx_n.val]'idx_n.isLt) = _
    rw [hVertZ idx_n]
    have hiff :
        (∃ r : Fin 55,
          let c := piccirilloDiagram[r.val]'r.isLt
          let m_r := ((Int.floor (τ (crossingOverIn c : ℤ))) % (P.vertices.length : ℤ)).toNat
          idx_n.val = m_r ∨ idx_n.val = (m_r + 1) % P.vertices.length) ↔
        (∃ r : Fin 55,
          let n_r := Int.floor (τ (crossingOverIn (piccirilloDiagram[r.val]'r.isLt) : ℤ))
          n = n_r ∨ n = n_r + 1) := by
      constructor
      · rintro ⟨r, hr_case⟩
        dsimp only [idx_n, V, N] at hr_case
        let o := crossingOverIn (piccirilloDiagram[r.val]'r.isLt)
        have ⟨ho1, ho107⟩ := hOverRange r
        let n_r := Int.floor (τ (o : ℤ))
        have hnr_lo : Int.floor (τ 0) + 8 ≤ n_r := by
          have h := hFloorStep 0 o
          simp only [zero_add] at h
          dsimp only [n_r]
          omega
        have hnr_hi : n_r + 24 ≤ Int.floor (τ 110) := by
          have h := hFloorStep (o : ℤ) (110 - o)
          have heq : (o : ℤ) + ((110 - o : ℕ) : ℤ) = 110 := by omega
          rw [heq] at h
          dsimp only [n_r] at *
          omega
        refine ⟨r, ?_⟩
        have hModEq : ∀ n_star : ℤ, (n_star = n_r ∨ n_star = n_r + 1) →
            (n % (N : ℤ)).toNat = (n_star % (N : ℤ)).toNat → n = n_star := by
          intro n_star hns htoNat
          have hns0 : 0 ≤ n_star % (N : ℤ) := Int.emod_nonneg n_star (ne_of_gt hN_pos_int)
          have hmod_eq : n % (N : ℤ) = n_star % (N : ℤ) := by
            have := congrArg (fun k : ℕ => (k : ℤ)) htoNat
            rwa [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg hns0] at this
          have hdiff_lo : -(N : ℤ) < n - n_star := by omega
          have hdiff_hi : n - n_star < (N : ℤ) := by omega
          have hd1 := Int.mul_ediv_add_emod n (N : ℤ)
          have hd2 := Int.mul_ediv_add_emod n_star (N : ℤ)
          let q := n / (N : ℤ) - n_star / (N : ℤ)
          have hmul : n - n_star = (N : ℤ) * q := by
            dsimp only [q]
            rw [mul_sub]
            linarith
          have hq0 : q = 0 := by
            by_contra hq
            rcases lt_or_gt_of_ne hq with hneg | hpos
            · have hle : q ≤ -1 := by omega
              have : (N : ℤ) * q ≤ (N : ℤ) * (-1) :=
                mul_le_mul_of_nonneg_left hle (le_of_lt hN_pos_int)
              linarith
            · have hge : 1 ≤ q := by omega
              have : (N : ℤ) * 1 ≤ (N : ℤ) * q :=
                mul_le_mul_of_nonneg_left hge (le_of_lt hN_pos_int)
              linarith
          rw [hq0, mul_zero] at hmul
          linarith
        rcases hr_case with h_mr | h_mr1
        · exact Or.inl (hModEq n_r (Or.inl rfl) h_mr)
        · rw [← hModSucc n_r] at h_mr1
          exact Or.inr (hModEq (n_r + 1) (Or.inr rfl) h_mr1)
      · rintro ⟨r, rfl | rfl⟩
        · exact ⟨r, Or.inl rfl⟩
        · exact ⟨r, Or.inr (hModSucc _)⟩
    simp only [hiff]
  
  have hQbaBounds :
      let qba := picArc73ParamQbQa P k_ray η_ray
      (k_ray : ℝ) < qba.1 ∧ qba.1 < qba.2 ∧ qba.2 < (k_ray : ℝ) + 1 := by
    dsimp only [picArc73ParamQbQa]
    let p_bot := projXY (plCurve V (k_ray : ℝ))
    let p_top := projXY (plCurve V ((k_ray : ℝ) + 1))
    have hdy : 0 < p_top.2 - p_bot.2 := by dsimp only [p_bot, p_top]; linarith
    have hαb0 : 0 < (-(η_ray / 2) - p_bot.2) / (p_top.2 - p_bot.2) :=
      div_pos (by dsimp only [p_bot]; linarith) hdy
    have hαba : (-(η_ray / 2) - p_bot.2) / (p_top.2 - p_bot.2) <
        (η_ray / 2 - p_bot.2) / (p_top.2 - p_bot.2) :=
      div_lt_div_of_pos_right (by linarith) hdy
    have hαa1 : (η_ray / 2 - p_bot.2) / (p_top.2 - p_bot.2) < 1 :=
      (div_lt_one hdy).mpr (by dsimp only [p_top]; linarith)
    exact ⟨by linarith, by linarith, by linarith⟩
  
  have hSubdiv : ∀ (s_lo s_hi : ℝ) (f₀ : ℤ) (cnt targ : ℕ),
      1 ≤ cnt → cnt + 1 ≤ targ →
      ((f₀ - 1 : ℤ) : ℝ) ≤ s_lo → s_lo < (f₀ : ℝ) →
      ((f₀ + (cnt : ℤ) - 1 : ℤ) : ℝ) < s_hi → s_hi ≤ ((f₀ + (cnt : ℤ) : ℤ) : ℝ) →
      let ints := List.ofFn (fun j : Fin cnt => ((f₀ + (j.val : ℤ) : ℤ) : ℝ))
      let L := subdivHeadParams ([s_lo] ++ ints ++ [s_hi]) targ
      L.length = targ + 1 ∧
      (∀ h0 : 0 < L.length, L[0]'h0 = s_lo) ∧
      (∀ hT : targ < L.length, L[targ]'hT = s_hi) ∧
      (∀ (i : ℕ) (hi1 : i + 1 < L.length),
        let x₀ := L[i]'(Nat.lt_of_succ_lt hi1)
        let x₁ := L[i + 1]'hi1
        x₀ < x₁ ∧ ∃ m : ℤ,
          f₀ - 1 ≤ m ∧ m ≤ f₀ + (cnt : ℤ) - 1 ∧ (m : ℝ) ≤ x₀ ∧ x₁ ≤ (m : ℝ) + 1) := by
    intro s_lo s_hi f₀ cnt targ hcnt htarg hlo1 hlo2 hhi1 hhi2
    cases cnt with
    | zero => omega
    | succ cnt' =>
      dsimp only
      let ints := List.ofFn (fun j : Fin (cnt' + 1) => ((f₀ + (j.val : ℤ) : ℤ) : ℝ))
      let s₁ : ℝ := ((f₀ + 0 : ℤ) : ℝ)
      let d := targ - (cnt' + 2)
      let headSub := List.ofFn (fun j : Fin (d + 1) =>
        s_lo + ((j.val : ℝ) / ((d + 1 : ℕ) : ℝ)) * (s₁ - s_lo))
      have hShape : subdivHeadParams ([s_lo] ++ ints ++ [s_hi]) targ =
          headSub ++ (ints ++ [s_hi]) := by
        dsimp only [ints]
        rw [List.ofFn_succ]
        simp only [List.nil_append, List.cons_append, subdivHeadParams,
          List.length_append, List.length_ofFn, List.length_singleton]
        rfl
      simp only [show subdivHeadParams (([s_lo] ++ List.ofFn fun j : Fin (cnt' + 1) =>
        ((f₀ + (j.val : ℤ) : ℤ) : ℝ)) ++ [s_hi]) targ = headSub ++ (ints ++ [s_hi]) from hShape]
      have hs₁_eq : s₁ = (f₀ : ℝ) := by dsimp only [s₁]; push_cast; ring
      have hHeadLen : headSub.length = d + 1 := List.length_ofFn
      have hTailLen : (ints ++ [s_hi]).length = cnt' + 2 := by
        simp [ints]
      have hTotLen : (headSub ++ (ints ++ [s_hi])).length = targ + 1 := by
        rw [List.length_append, hHeadLen, hTailLen]
        omega
      refine ⟨hTotLen, ?_, ?_, ?_⟩
      · intro h0
        rw [List.getElem_append_left (by rw [hHeadLen]; omega)]
        simp [headSub]
      · intro hT
        rw [List.getElem_append_right (by rw [hHeadLen]; omega)]
        have hidx : targ - headSub.length = ints.length := by
          rw [hHeadLen]; simp [ints]; omega
        rw [List.getElem_append_right (by omega)]
        simp [hidx]
      · intro i hi1
        have hd_eq : d = targ - (cnt' + 2) := rfl
        have hintsLen : ints.length = cnt' + 1 := List.length_ofFn
        have hi_targ : i < targ := by omega
        have hden : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
        have hdiff : 0 < s₁ - s_lo := by rw [hs₁_eq]; linarith
        have hf0_sub : ((f₀ - 1 : ℤ) : ℝ) + 1 = (f₀ : ℝ) := by push_cast; ring
        by_cases hid : i < d
        · have hiL : i < headSub.length := by rw [hHeadLen]; omega
          have hi1L : i + 1 < headSub.length := by rw [hHeadLen]; omega
          rw [List.getElem_append_left hiL, List.getElem_append_left hi1L]
          dsimp only [headSub]
          simp only [List.getElem_ofFn]
          have hfrac_lt : ((i : ℝ) / ((d + 1 : ℕ) : ℝ)) <
              (((i + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) :=
            div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) hden
          have hstep_lt : ((i : ℝ) / ((d + 1 : ℕ) : ℝ)) * (s₁ - s_lo) <
              (((i + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) * (s₁ - s_lo) :=
            mul_lt_mul_of_pos_right hfrac_lt hdiff
          have hfrac0 : 0 ≤ (i : ℝ) / ((d + 1 : ℕ) : ℝ) :=
            div_nonneg (Nat.cast_nonneg i) (le_of_lt hden)
          have hstep0 : 0 ≤ ((i : ℝ) / ((d + 1 : ℕ) : ℝ)) * (s₁ - s_lo) :=
            mul_nonneg hfrac0 (le_of_lt hdiff)
          have hi1_le : i + 1 ≤ d + 1 := by omega
          have hfrac1 : (((i + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤ 1 :=
            (div_le_one hden).mpr (by exact_mod_cast hi1_le)
          have hstep1 : (((i + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) * (s₁ - s_lo) ≤
              1 * (s₁ - s_lo) :=
            mul_le_mul_of_nonneg_right hfrac1 (le_of_lt hdiff)
          exact ⟨by linarith, f₀ - 1, by omega, by omega, by linarith, by linarith⟩
        · by_cases hieq : i = d
          · subst hieq
            have hdL : d < headSub.length := by rw [hHeadLen]; omega
            rw [List.getElem_append_left hdL,
                List.getElem_append_right (by rw [hHeadLen])]
            have hsub0 : d + 1 - headSub.length = 0 := by rw [hHeadLen]; omega
            simp only [hsub0]
            rw [List.getElem_append_left (by rw [hintsLen]; omega)]
            dsimp only [headSub, ints]
            simp only [List.getElem_ofFn]
            have hfrac0 : 0 ≤ (d : ℝ) / ((d + 1 : ℕ) : ℝ) :=
              div_nonneg (Nat.cast_nonneg d) (le_of_lt hden)
            have hstep0 : 0 ≤ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * (s₁ - s_lo) :=
              mul_nonneg hfrac0 (le_of_lt hdiff)
            have hfrac_lt1 : (d : ℝ) / ((d + 1 : ℕ) : ℝ) < 1 :=
              (div_lt_one hden).mpr (by exact_mod_cast Nat.lt_succ_self d)
            have hstep_lt1 : ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * (s₁ - s_lo) <
                1 * (s₁ - s_lo) :=
              mul_lt_mul_of_pos_right hfrac_lt1 hdiff
            have hf0_eq : ((f₀ + (0 : ℕ) : ℤ) : ℝ) = (f₀ : ℝ) := by push_cast; ring
            rw [hf0_eq]
            exact ⟨by linarith, f₀ - 1, by omega, by omega, by linarith, by linarith⟩
          · have hd1_le : d + 1 ≤ i := by omega
            let u := i - (d + 1)
            have hu_def : u = i - (d + 1) := rfl
            have hu_le : u ≤ cnt' := by omega
            have hx0_step :
                (headSub ++ (ints ++ [s_hi]))[i]'(Nat.lt_of_succ_lt hi1) =
                  (ints ++ [s_hi])[u]'(by rw [hTailLen]; omega) := by
              rw [List.getElem_append_right (by rw [hHeadLen]; omega)]
              simp only [show i - headSub.length = u from congrArg (i - ·) hHeadLen]
            have hx1_step :
                (headSub ++ (ints ++ [s_hi]))[i + 1]'hi1 =
                  (ints ++ [s_hi])[u + 1]'(by rw [hTailLen]; omega) := by
              rw [List.getElem_append_right (by rw [hHeadLen]; omega)]
              simp only [show i + 1 - headSub.length = u + 1 by rw [hHeadLen]; omega]
            rw [hx0_step, hx1_step]
            rcases lt_or_eq_of_le hu_le with hu_lt | hu_eq
            · have hy0 : (ints ++ [s_hi])[u]'(by rw [hTailLen]; omega) =
                  ((f₀ + (u : ℤ) : ℤ) : ℝ) := by
                rw [List.getElem_append_left (by rw [hintsLen]; omega)]
                dsimp only [ints]
                simp only [List.getElem_ofFn]
              have hy1 : (ints ++ [s_hi])[u + 1]'(by rw [hTailLen]; omega) =
                  ((f₀ + ((u + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
                rw [List.getElem_append_left (by rw [hintsLen]; omega)]
                dsimp only [ints]
                simp only [List.getElem_ofFn]
              rw [hy0, hy1]
              refine ⟨by push_cast; linarith, f₀ + (u : ℤ), by omega, by omega, ?_, ?_⟩
              · push_cast; linarith
              · push_cast; linarith
            · have hy0 : (ints ++ [s_hi])[u]'(by rw [hTailLen]; omega) =
                  ((f₀ + (cnt' : ℤ) : ℤ) : ℝ) := by
                rw [List.getElem_append_left (by rw [hintsLen]; omega)]
                dsimp only [ints]
                simp only [List.getElem_ofFn, hu_eq]
              have hy1 : (ints ++ [s_hi])[u + 1]'(by rw [hTailLen]; omega) = s_hi := by
                rw [List.getElem_append_right (by rw [hintsLen]; omega)]
                have hsub_end : u + 1 - ints.length = 0 := by rw [hintsLen]; omega
                simp only [hsub_end, List.getElem_singleton]
              rw [hy0, hy1]
              have hhi1' : ((f₀ + (cnt' : ℤ) : ℤ) : ℝ) < s_hi := by
                have hcast_eq : f₀ + ((cnt' + 1 : ℕ) : ℤ) - 1 = f₀ + (cnt' : ℤ) := by omega
                rwa [hcast_eq] at hhi1
              have hhi2' : s_hi ≤ ((f₀ + (cnt' : ℤ) : ℤ) : ℝ) + 1 := by
                push_cast at hhi2 ⊢; linarith
              exact ⟨hhi1', f₀ + (cnt' : ℤ), by omega, by omega, le_refl _, hhi2'⟩
  
  have hAppendValid : ∀ (L₁ L₂ : List ℝ) (ml₁ mh₁ ml₂ mh₂ ms : ℤ),
      ∀ (h1 : 1 ≤ L₁.length) (h2 : 1 ≤ L₂.length),
      (∀ (i : ℕ) (hi1 : i + 1 < L₁.length),
        let x₀ := L₁[i]'(Nat.lt_of_succ_lt hi1)
        let x₁ := L₁[i + 1]'hi1
        x₀ < x₁ ∧ ∃ m : ℤ, ml₁ ≤ m ∧ m ≤ mh₁ ∧ (m : ℝ) ≤ x₀ ∧ x₁ ≤ (m : ℝ) + 1) →
      (∀ (i : ℕ) (hi1 : i + 1 < L₂.length),
        let x₀ := L₂[i]'(Nat.lt_of_succ_lt hi1)
        let x₁ := L₂[i + 1]'hi1
        x₀ < x₁ ∧ ∃ m : ℤ, ml₂ ≤ m ∧ m ≤ mh₂ ∧ (m : ℝ) ≤ x₀ ∧ x₁ ≤ (m : ℝ) + 1) →
      (L₁[L₁.length - 1]'(by omega) < L₂[0]'(by omega) ∧
        (ms : ℝ) ≤ L₁[L₁.length - 1]'(by omega) ∧
        L₂[0]'(by omega) ≤ (ms : ℝ) + 1) →
      ∀ (i : ℕ) (hi1 : i + 1 < (L₁ ++ L₂).length),
        let x₀ := (L₁ ++ L₂)[i]'(Nat.lt_of_succ_lt hi1)
        let x₁ := (L₁ ++ L₂)[i + 1]'hi1
        x₀ < x₁ ∧ ∃ m : ℤ,
          min ml₁ (min ml₂ ms) ≤ m ∧ m ≤ max mh₁ (max mh₂ ms) ∧
          (m : ℝ) ≤ x₀ ∧ x₁ ≤ (m : ℝ) + 1 := by
    intro L₁ L₂ ml₁ mh₁ ml₂ mh₂ ms h1 h2 hInv₁ hInv₂ hSeam i hi1
    dsimp only
    rw [List.length_append] at hi1
    by_cases hiL1 : i + 1 < L₁.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hiL1),
          List.getElem_append_left hiL1]
      obtain ⟨hlt, m, hml, hmh, hx0, hx1⟩ := hInv₁ i hiL1
      exact ⟨hlt, m, by omega, by omega, hx0, hx1⟩
    · by_cases hieq : i + 1 = L₁.length
      · have hi_eq : i = L₁.length - 1 := by omega
        rw [List.getElem_append_left (by omega),
            List.getElem_append_right (by omega)]
        have hsub : i + 1 - L₁.length = 0 := by omega
        simp only [hsub]
        simp only [hi_eq]
        exact ⟨hSeam.1, ms, by omega, by omega, hSeam.2.1, hSeam.2.2⟩
      · have hge : L₁.length ≤ i := by omega
        rw [List.getElem_append_right hge,
            List.getElem_append_right (by omega)]
        have hi2 : (i - L₁.length) + 1 < L₂.length := by omega
        have hsub1 : i + 1 - L₁.length = (i - L₁.length) + 1 := by omega
        simp only [hsub1]
        obtain ⟨hlt, m, hml, hmh, hx0, hx1⟩ := hInv₂ (i - L₁.length) hi2
        exact ⟨hlt, m, by omega, by omega, hx0, hx1⟩
  
  rcases hValidTc with ⟨hPosTc, hTc73A, hTc73B, hTcStd⟩
  have hPosSegs : ∀ a : ℕ, 1 ≤ a → a ≤ 110 → 2 ≤ picArcTotalSegs tc a := by
    intro a ha1 ha110
    unfold picArcTotalSegs
    rcases hPosTc with ⟨hA, hB, hStd⟩
    by_cases h73 : a == 73
    · simp only [h73, ↓reduceIte]; omega
    · have ha_lt : a - 1 < 110 := by omega
      have h2 := hStd ⟨a - 1, ha_lt⟩
      simp only [h73, Bool.false_eq_true, ↓reduceIte, ha_lt, ↓reduceDIte]
      omega
  have hArcCore : ∀ a : ℕ, 1 ≤ a → a ≤ 110 →
      let pts := picArcParamList P τ k_ray η_ray tc a
      let M_mid := if a == 73 then tc.1.1 + 1 + tc.1.2
                   else if h : a - 1 < 110 then tc.2 ⟨a - 1, h⟩ else 2
      pts.length = picArcTotalSegs tc a + 1 ∧
      (∀ h0 : 0 < pts.length, pts[0]'h0 = τ ((a : ℤ) - 1)) ∧
      (∀ hL : picArcTotalSegs tc a < pts.length, pts[picArcTotalSegs tc a]'hL = τ (a : ℤ)) ∧
      (∀ i : ℕ, ∀ hi1 : i + 1 < pts.length,
        let s₀ := pts[i]'(Nat.lt_of_succ_lt hi1)
        let s₁ := pts[i + 1]'hi1
        s₀ < s₁ ∧ ∃ m : ℤ, (m : ℝ) ≤ s₀ ∧ s₁ ≤ (m : ℝ) + 1) ∧
      pts.map (projZ ∘ plCurve V) =
        (if picArcStartIsOver a then [(1 : ℝ), 1] else []) ++
        List.replicate (M_mid + 1) (0 : ℝ) ++
        (if picArcEndIsOver a then [(1 : ℝ), 1] else []) := by
    intro a ha1 ha110
    dsimp only
    let t₀ := τ ((a : ℤ) - 1)
    let t₁ := τ (a : ℤ)
    let m₀ : ℤ := Int.floor t₀
    let m₁ : ℤ := Int.floor t₁
    have hm₀_lt : (m₀ : ℝ) < t₀ :=
      lt_of_le_of_ne (Int.floor_le t₀) (hTauNotInt ((a : ℤ) - 1) m₀).symm
    have ht₀_lt : t₀ < (m₀ : ℝ) + 1 := Int.lt_floor_add_one t₀
    have hm₁_lt : (m₁ : ℝ) < t₁ :=
      lt_of_le_of_ne (Int.floor_le t₁) (hTauNotInt (a : ℤ) m₁).symm
    have ht₁_lt : t₁ < (m₁ : ℝ) + 1 := Int.lt_floor_add_one t₁
    have hm_gap : m₀ + 8 ≤ m₁ := by
      have h := hFloorGap ((a : ℤ) - 1)
      have heq : (a : ℤ) - 1 + 1 = (a : ℤ) := by ring
      rw [heq] at h
      exact h
    have hm₀_ge0 : Int.floor (τ 0) ≤ m₀ :=
      Int.floor_mono (hTauMono.monotone (by omega))
    have hm₁_le110 : m₁ ≤ Int.floor (τ 110) :=
      Int.floor_mono (hTauMono.monotone (by omega))
    
    have hArcIntZ : ∀ n : ℤ, m₀ ≤ n → n ≤ m₁ + 1 →
        projZ (plCurve V (n : ℝ)) =
          if (picArcStartIsOver a = true ∧ (n = m₀ ∨ n = m₀ + 1)) ∨
             (picArcEndIsOver a = true ∧ (n = m₁ ∨ n = m₁ + 1))
          then 1 else 0 := by
      intro n hn0 hn1
      rw [hVertZNonWrap n (by omega) (by omega)]
      have hiff2 :
          (∃ r : Fin 55,
            let n_r := Int.floor (τ (crossingOverIn (piccirilloDiagram[r.val]'r.isLt) : ℤ))
            n = n_r ∨ n = n_r + 1) ↔
          ((picArcStartIsOver a = true ∧ (n = m₀ ∨ n = m₀ + 1)) ∨
           (picArcEndIsOver a = true ∧ (n = m₁ ∨ n = m₁ + 1))) := by
        constructor
        · rintro ⟨r, hnr⟩
          let o := crossingOverIn (piccirilloDiagram[r.val]'r.isLt)
          have ⟨ho1, ho107⟩ := hOverRange r
          let n_r := Int.floor (τ (o : ℤ))
          change n = n_r ∨ n = n_r + 1 at hnr
          have ho_near : (o : ℤ) = (a : ℤ) - 1 ∨ (o : ℤ) = (a : ℤ) := by
            by_contra hne
            have hne1 : (o : ℤ) ≠ (a : ℤ) - 1 := fun h => hne (Or.inl h)
            have hne2 : (o : ℤ) ≠ (a : ℤ) := fun h => hne (Or.inr h)
            rcases lt_or_gt_of_ne hne1 with hlt_lo | hgt_lo
            · have hstep := hFloorStep (o : ℤ) (((a : ℤ) - 1 - (o : ℤ)).toNat)
              have heq : (o : ℤ) + ((((a : ℤ) - 1 - (o : ℤ)).toNat : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
              rw [heq] at hstep
              have : 1 ≤ ((a : ℤ) - 1 - (o : ℤ)).toNat := by omega
              dsimp only [n_r, m₀, t₀] at *
              omega
            · rcases lt_or_gt_of_ne hne2 with hlt_hi | hgt_hi
              · omega
              · have hstep := hFloorStep (a : ℤ) (((o : ℤ) - (a : ℤ)).toNat)
                have heq : (a : ℤ) + ((((o : ℤ) - (a : ℤ)).toNat : ℕ) : ℤ) = (o : ℤ) := by omega
                rw [heq] at hstep
                have : 1 ≤ ((o : ℤ) - (a : ℤ)).toNat := by omega
                dsimp only [n_r, m₁, t₁] at *
                omega
          rcases ho_near with ho_start | ho_end
          · have ha_gt1 : a ≠ 1 := by intro h1; subst h1; omega
            have ho_nat : o = a - 1 := by omega
            have hStart : picArcStartIsOver a = true := by
              unfold picArcStartIsOver
              have hbeq : (a == 1) = false := beq_false_of_ne ha_gt1
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
              exact (hOverMem (a - 1) (by omega) (by omega)).mpr ⟨r, ho_nat⟩
            have hnr_eq : n_r = m₀ := by dsimp only [n_r, m₀, t₀]; rw [ho_start]
            rw [hnr_eq] at hnr
            exact Or.inl ⟨hStart, hnr⟩
          · have ho_nat : o = a := by exact_mod_cast ho_end
            have hEnd : picArcEndIsOver a = true := by
              unfold picArcEndIsOver
              exact (hOverMem a ha1 ha110).mpr ⟨r, ho_nat⟩
            have hnr_eq : n_r = m₁ := by dsimp only [n_r, m₁, t₁]; rw [ho_end]
            rw [hnr_eq] at hnr
            exact Or.inr ⟨hEnd, hnr⟩
        · rintro (⟨hStart, hnm0⟩ | ⟨hEnd, hnm1⟩)
          · have ha_ne1 : a ≠ 1 := by
              intro h1; subst h1; rw [hArcFlags.1] at hStart; exact Bool.noConfusion hStart
            unfold picArcStartIsOver at hStart
            simp only [beq_false_of_ne ha_ne1, Bool.false_eq_true, ↓reduceIte] at hStart
            obtain ⟨r, hr⟩ := (hOverMem (a - 1) (by omega) (by omega)).mp hStart
            refine ⟨r, ?_⟩
            dsimp only
            have hcast : (crossingOverIn (piccirilloDiagram[r.val]'r.isLt) : ℤ) = (a : ℤ) - 1 := by
              rw [hr]; omega
            rw [hcast]
            exact hnm0
          · unfold picArcEndIsOver at hEnd
            obtain ⟨r, hr⟩ := (hOverMem a ha1 ha110).mp hEnd
            refine ⟨r, ?_⟩
            dsimp only
            rw [hr]
            exact hnm1
      simp only [hiff2]
    have hCellZConst : ∀ (m : ℤ) (c : ℝ) (t : ℝ),
        t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) →
        projZ (plCurve V (m : ℝ)) = c →
        projZ (plCurve V ((m + 1 : ℤ) : ℝ)) = c →
        projZ (plCurve V t) = c := by
      intro m c t ht hc0 hc1
      have h0 := hCellAff m (m : ℝ) ⟨le_refl _, by linarith⟩
      have h1 := hCellAff m ((m + 1 : ℤ) : ℝ) ⟨by push_cast; linarith, by push_cast; linarith⟩
      have ht_aff := hCellAff m t ht
      simp only [sub_self, sub_zero, one_smul, zero_smul, add_zero] at h0
      have h1_sub : ((m + 1 : ℤ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      simp only [h1_sub, sub_self, zero_smul, one_smul, zero_add] at h1
      rw [ht_aff, hProjZ_aff, ← h0, ← h1, hc0, hc1]
      ring
    
    have hMidZZero : ∀ (mid : List ℝ) (ml mh : ℤ),
        2 ≤ mid.length →
        (∀ (i : ℕ) (hi1 : i + 1 < mid.length),
          let x₀ := mid[i]'(Nat.lt_of_succ_lt hi1)
          let x₁ := mid[i + 1]'hi1
          x₀ < x₁ ∧ ∃ m : ℤ, ml ≤ m ∧ m ≤ mh ∧ (m : ℝ) ≤ x₀ ∧ x₁ ≤ (m : ℝ) + 1) →
        (∀ n : ℤ, ml ≤ n → n ≤ mh + 1 → projZ (plCurve V (n : ℝ)) = 0) →
        mid.map (projZ ∘ plCurve V) = List.replicate mid.length (0 : ℝ) := by
      intro mid ml mh hmid2 hCells hZ0
      rw [List.eq_replicate_iff]
      refine ⟨List.length_map _, ?_⟩
      intro z hz
      rcases List.mem_map.mp hz with ⟨t, ht_mem, rfl⟩
      rcases List.mem_iff_getElem.mp ht_mem with ⟨k, hk, rfl⟩
      by_cases hk1 : k + 1 < mid.length
      · obtain ⟨hlt, m, hml, hmh, hs0, hs1⟩ := hCells k hk1
        exact hCellZConst m 0 (mid[k]'hk) ⟨hs0, le_trans (le_of_lt hlt) hs1⟩
          (hZ0 m hml (by omega)) (hZ0 (m + 1) (by omega) (by omega))
      · have hk_eq : k = mid.length - 1 := by omega
        have hk_prev : (mid.length - 2) + 1 < mid.length := by omega
        obtain ⟨hlt, m, hml, hmh, hs0, hs1⟩ := hCells (mid.length - 2) hk_prev
        have hidx : (mid.length - 2) + 1 = k := by omega
        have ht_in : mid[k]'hk ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := by
          simp only [hidx] at hlt hs1
          exact ⟨le_trans hs0 (le_of_lt hlt), hs1⟩
        exact hCellZConst m 0 (mid[k]'hk) ht_in
          (hZ0 m hml (by omega)) (hZ0 (m + 1) (by omega) (by omega))
    
    have hPrePair : picArcStartIsOver a = true →
        let pre : List ℝ := [t₀, ((m₀ + 1 : ℤ) : ℝ)]
        (∀ (i : ℕ) (hi1 : i + 1 < pre.length),
          let x₀ := pre[i]'(Nat.lt_of_succ_lt hi1)
          let x₁ := pre[i + 1]'hi1
          x₀ < x₁ ∧ ∃ m : ℤ, m₀ ≤ m ∧ m ≤ m₀ ∧ (m : ℝ) ≤ x₀ ∧ x₁ ≤ (m : ℝ) + 1) ∧
        pre.map (projZ ∘ plCurve V) = [(1 : ℝ), 1] := by
      intro hStart
      dsimp only
      have hz0 : projZ (plCurve V (m₀ : ℝ)) = 1 := by
        rw [hArcIntZ m₀ (le_refl _) (by omega)]
        simp [hStart]
      have hz1 : projZ (plCurve V ((m₀ + 1 : ℤ) : ℝ)) = 1 := by
        rw [hArcIntZ (m₀ + 1) (by omega) (by omega)]
        simp [hStart]
      have hzt0 : projZ (plCurve V t₀) = 1 :=
        hCellZConst m₀ 1 t₀ ⟨le_of_lt hm₀_lt, le_of_lt ht₀_lt⟩ hz0 hz1
      refine ⟨?_, ?_⟩
      · intro i hi1
        have hi0 : i = 0 := by simp at hi1; omega
        subst hi0
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        refine ⟨by push_cast; linarith, m₀, le_refl _, le_refl _, le_of_lt hm₀_lt, ?_⟩
        push_cast; linarith
      · have hz1' : projZ (plCurve V ((m₀ : ℝ) + 1)) = 1 := by simpa using hz1
        simp [Function.comp_apply, hzt0, hz1']
    have hSufPair : picArcEndIsOver a = true →
        let suf : List ℝ := [(m₁ : ℝ), t₁]
        (∀ (i : ℕ) (hi1 : i + 1 < suf.length),
          let x₀ := suf[i]'(Nat.lt_of_succ_lt hi1)
          let x₁ := suf[i + 1]'hi1
          x₀ < x₁ ∧ ∃ m : ℤ, m₁ ≤ m ∧ m ≤ m₁ ∧ (m : ℝ) ≤ x₀ ∧ x₁ ≤ (m : ℝ) + 1) ∧
        suf.map (projZ ∘ plCurve V) = [(1 : ℝ), 1] := by
      intro hEnd
      dsimp only
      have hz0 : projZ (plCurve V (m₁ : ℝ)) = 1 := by
        rw [hArcIntZ m₁ (by omega) (by omega)]
        simp [hEnd]
      have hz1 : projZ (plCurve V ((m₁ + 1 : ℤ) : ℝ)) = 1 := by
        rw [hArcIntZ (m₁ + 1) (by omega) (by omega)]
        simp [hEnd]
      have hzt1 : projZ (plCurve V t₁) = 1 :=
        hCellZConst m₁ 1 t₁ ⟨le_of_lt hm₁_lt, le_of_lt ht₁_lt⟩ hz0 hz1
      refine ⟨?_, ?_⟩
      · intro i hi1
        have hi0 : i = 0 := by simp at hi1; omega
        subst hi0
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact ⟨hm₁_lt, m₁, le_refl _, le_refl _, le_refl _, le_of_lt ht₁_lt⟩
      · simp [Function.comp_apply, hz0, hzt1]
    by_cases h73 : a == 73
    · have ha_eq : a = 73 := beq_iff_eq.mp h73
      subst ha_eq
      have hStart73 : picArcStartIsOver 73 = false := hArcFlags.2.1
      have hEnd73 : picArcEndIsOver 73 = true := hArcFlags.2.2
      have ht₀_eq : t₀ = τ 72 := by dsimp only [t₀]; norm_num
      have ht₁_eq : t₁ = τ 73 := rfl
      have hm₀_eq : m₀ = Int.floor (τ 72) := by dsimp only [m₀]; rw [ht₀_eq]
      have hm₁_eq : m₁ = Int.floor (τ 73) := rfl
      have hk_lo_int : m₀ + 4 ≤ (k_ray : ℤ) := by
        have hlt_real : ((m₀ + 3 : ℤ) : ℝ) < ((k_ray : ℤ) : ℝ) := by
          push_cast; rw [ht₀_eq] at hm₀_lt; linarith
        have := Int.cast_lt.mp hlt_real
        omega
      have hk_hi_int : (k_ray : ℤ) + 3 ≤ m₁ := by
        have hlt_real : (((k_ray : ℤ) + 2 : ℤ) : ℝ) < (m₁ : ℝ) := by
          push_cast; linarith [hKrayHi, ht₁_lt]
        have := Int.cast_lt.mp hlt_real
        omega
      let cntA := ((k_ray : ℤ) - m₀).toNat
      let cntB := (m₁ - 2 - (k_ray : ℤ)).toNat
      have hcntA1 : 1 ≤ cntA := by dsimp only [cntA]; omega
      have hcntB1 : 1 ≤ cntB := by dsimp only [cntB]; omega
      have hcntA_cast : (cntA : ℤ) = (k_ray : ℤ) - m₀ := Int.toNat_of_nonneg (by omega)
      have hcntB_cast : (cntB : ℤ) = m₁ - 2 - (k_ray : ℤ) := Int.toNat_of_nonneg (by omega)
      have hTargA : cntA + 1 ≤ tc.1.1 := by
        dsimp only [cntA]; rw [hm₀_eq]; exact hTc73A
      have hTargB : cntB + 1 ≤ tc.1.2 := by
        dsimp only [cntB]; rw [hm₁_eq]; exact hTc73B
      let qba := picArc73ParamQbQa P k_ray η_ray
      obtain ⟨hqba0, hqba_mid, hqba1⟩ := hQbaBounds
      obtain ⟨hLenA, hA0, hALast, hACells⟩ := hSubdiv t₀ qba.1 (m₀ + 1) cntA tc.1.1
        hcntA1 hTargA
        (by push_cast; linarith)
        (by push_cast; linarith)
        (by rw [hcntA_cast]; have : m₀ + 1 + ((k_ray : ℤ) - m₀) - 1 = (k_ray : ℤ) := by ring
            rw [this]; exact hqba0)
        (by rw [hcntA_cast]; have : m₀ + 1 + ((k_ray : ℤ) - m₀) = (k_ray : ℤ) + 1 := by ring
            rw [this]; push_cast; linarith)
      obtain ⟨hLenB, hB0, hBLast, hBCells⟩ := hSubdiv qba.2 ((m₁ - 1 : ℤ) : ℝ) ((k_ray : ℤ) + 1) cntB tc.1.2
        hcntB1 hTargB
        (by have : (k_ray : ℤ) + 1 - 1 = (k_ray : ℤ) := by ring
            rw [this]; exact le_of_lt (lt_trans hqba0 hqba_mid))
        (by push_cast; linarith)
        (by rw [hcntB_cast]; push_cast; linarith)
        (by rw [hcntB_cast]; push_cast; linarith)
      let LA := subdivHeadParams ([t₀] ++ List.ofFn (fun j : Fin cntA => ((m₀ + 1 + (j.val : ℤ) : ℤ) : ℝ)) ++ [qba.1]) tc.1.1
      let LB := subdivHeadParams ([qba.2] ++ List.ofFn (fun j : Fin cntB => (((k_ray : ℤ) + 1 + (j.val : ℤ) : ℤ) : ℝ)) ++ [((m₁ - 1 : ℤ) : ℝ)]) tc.1.2
      let suf : List ℝ := [(m₁ : ℝ), t₁]
      have hShape73 : picArcParamList P τ k_ray η_ray tc 73 = (LA ++ LB) ++ suf := by
        unfold picArcParamList
        simp [hEnd73, ht₀_eq, hm₀_eq, LA, LB, suf, t₀, t₁, m₀, m₁, cntA, cntB, qba]
      have hMidCellsRaw := hAppendValid LA LB m₀ (k_ray : ℤ) (k_ray : ℤ) (m₁ - 2) (k_ray : ℤ)
        (by rw [hLenA]; omega) (by rw [hLenB]; omega)
        (fun i hi1 => by
          obtain ⟨hlt, m, hml, hmh, hx0, hx1⟩ := hACells i hi1
          exact ⟨hlt, m, by omega, by rw [hcntA_cast] at hmh; omega, hx0, hx1⟩)
        (fun i hi1 => by
          obtain ⟨hlt, m, hml, hmh, hx0, hx1⟩ := hBCells i hi1
          exact ⟨hlt, m, by omega, by rw [hcntB_cast] at hmh; omega, hx0, hx1⟩)
        (by
          have hlastA : LA[LA.length - 1]'(by rw [hLenA]; omega) = qba.1 := by
            have hidx : LA.length - 1 = tc.1.1 := by rw [hLenA]; omega
            simp only [hidx]
            exact hALast (by rw [hLenA]; omega)
          have hfirstB : LB[0]'(by rw [hLenB]; omega) = qba.2 :=
            hB0 (by rw [hLenB]; omega)
          rw [hlastA, hfirstB]
          exact ⟨hqba_mid, le_of_lt hqba0, le_of_lt hqba1⟩)
      have hMidLen : (LA ++ LB).length = tc.1.1 + 1 + tc.1.2 + 1 := by
        rw [List.length_append, hLenA, hLenB]; omega
      have hMidZ : (LA ++ LB).map (projZ ∘ plCurve V) =
          List.replicate ((tc.1.1 + 1 + tc.1.2) + 1) (0 : ℝ) := by
        rw [← hMidLen]
        apply hMidZZero (LA ++ LB) m₀ (m₁ - 2) (by rw [hMidLen]; omega)
        · intro i hi1
          obtain ⟨hlt, m, hml, hmh, hx0, hx1⟩ := hMidCellsRaw i hi1
          exact ⟨hlt, m, by omega, by omega, hx0, hx1⟩
        · intro n hn0 hn1
          rw [hArcIntZ n hn0 (by omega)]
          simp only [hStart73, Bool.false_eq_true, false_and, false_or, ite_eq_right_iff, one_ne_zero]
          rintro ⟨_, rfl | rfl⟩ <;> omega
      obtain ⟨hSufCells, hSufZ⟩ := hSufPair hEnd73
      have hAllCells := hAppendValid (LA ++ LB) suf m₀ (m₁ - 2) m₁ m₁ (m₁ - 1)
        (by rw [hMidLen]; omega) (by simp [suf])
        (fun i hi1 => by
          obtain ⟨hlt, m, hml, hmh, hx0, hx1⟩ := hMidCellsRaw i hi1
          exact ⟨hlt, m, by omega, by omega, hx0, hx1⟩)
        hSufCells
        (by
          have hlastMid : (LA ++ LB)[(LA ++ LB).length - 1]'(by rw [hMidLen]; omega) =
              ((m₁ - 1 : ℤ) : ℝ) := by
            rw [List.getElem_append_right (by rw [hMidLen, hLenA]; omega)]
            have hidx : (LA ++ LB).length - 1 - LA.length = tc.1.2 := by
              rw [hMidLen, hLenA]; omega
            simp only [hidx]
            exact hBLast (by rw [hLenB]; omega)
          have hfirstSuf : suf[0]'(by simp [suf]) = (m₁ : ℝ) := rfl
          rw [hlastMid, hfirstSuf]
          exact ⟨by push_cast; linarith, le_refl _, by push_cast; linarith⟩)
      have hTot73 : picArcTotalSegs tc 73 = tc.1.1 + 1 + tc.1.2 + 2 := by
        unfold picArcTotalSegs
        simp [hStart73, hEnd73]
      simp only [hShape73]
      have hFullLen : ((LA ++ LB) ++ suf).length = picArcTotalSegs tc 73 + 1 := by
        rw [List.length_append, hMidLen, hTot73]; simp [suf]
      refine ⟨hFullLen, ?_, ?_, ?_, ?_⟩
      · intro h0
        rw [List.getElem_append_left (by rw [hMidLen]; omega),
            List.getElem_append_left (by rw [hLenA]; omega)]
        exact hA0 (by rw [hLenA]; omega)
      · intro hL
        rw [List.getElem_append_right (by rw [hMidLen, hTot73]; omega)]
        have hidx : picArcTotalSegs tc 73 - (LA ++ LB).length = 1 := by
          rw [hTot73, hMidLen]; omega
        simp only [hidx]
        simp [suf, t₁]
      · intro i hi1
        obtain ⟨hlt, m, _, _, hx0, hx1⟩ := hAllCells i hi1
        exact ⟨hlt, m, hx0, hx1⟩
      · simp only [beq_self_eq_true, ↓reduceIte, hStart73, Bool.false_eq_true, List.nil_append,
          hEnd73, List.map_append, hMidZ, suf, hSufZ]
    · 
      have ha_lt : a - 1 < 110 := by omega
      let s_lo : ℝ := if picArcStartIsOver a then ((m₀ + 2 : ℤ) : ℝ) else t₀
      let s_hi : ℝ := if picArcEndIsOver a then ((m₁ - 1 : ℤ) : ℝ) else t₁
      let firstInt : ℤ := if picArcStartIsOver a then m₀ + 3 else m₀ + 1
      let lastInt : ℤ := if picArcEndIsOver a then m₁ - 2 else m₁
      let cnt := (lastInt + 1 - firstInt).toNat
      let targ := tc.2 ⟨a - 1, ha_lt⟩
      have hfl_bounds : m₀ + 1 ≤ firstInt ∧ firstInt ≤ m₀ + 3 ∧
          m₁ - 2 ≤ lastInt ∧ lastInt ≤ m₁ := by
        dsimp only [firstInt, lastInt]
        cases picArcStartIsOver a <;> cases picArcEndIsOver a <;> simp
      have hcnt1 : 1 ≤ cnt := by dsimp only [cnt]; omega
      have hcnt_cast : (cnt : ℤ) = lastInt + 1 - firstInt := Int.toNat_of_nonneg (by omega)
      have hTarg : cnt + 1 ≤ targ := by
        have h := hTcStd ⟨a - 1, ha_lt⟩
        have ha_eq : a - 1 + 1 = a := by omega
        simp only [picBaseZ0CountStd, ha_eq] at h
        exact h
      have hlo1 : ((firstInt - 1 : ℤ) : ℝ) ≤ s_lo := by
        dsimp only [firstInt, s_lo]
        cases picArcStartIsOver a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have : m₀ + 1 - 1 = m₀ := by ring
          rw [this]; exact le_of_lt hm₀_lt
        · simp only [↓reduceIte]; push_cast; linarith
      have hlo2 : s_lo < (firstInt : ℝ) := by
        dsimp only [firstInt, s_lo]
        cases picArcStartIsOver a
        · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; linarith
        · simp only [↓reduceIte]; push_cast; linarith
      have hhi1 : ((firstInt + (cnt : ℤ) - 1 : ℤ) : ℝ) < s_hi := by
        have heq : firstInt + (cnt : ℤ) - 1 = lastInt := by rw [hcnt_cast]; ring
        rw [heq]
        dsimp only [lastInt, s_hi]
        cases picArcEndIsOver a
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hm₁_lt
        · simp only [↓reduceIte]; push_cast; linarith
      have hhi2 : s_hi ≤ ((firstInt + (cnt : ℤ) : ℤ) : ℝ) := by
        have heq : firstInt + (cnt : ℤ) = lastInt + 1 := by rw [hcnt_cast]; ring
        rw [heq]
        dsimp only [lastInt, s_hi]
        cases picArcEndIsOver a
        · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; linarith
        · simp only [↓reduceIte]; push_cast; linarith
      obtain ⟨hLenM, hM0, hMLast, hMCells⟩ := hSubdiv s_lo s_hi firstInt cnt targ
        hcnt1 hTarg hlo1 hlo2 hhi1 hhi2
      let LM := subdivHeadParams ([s_lo] ++ List.ofFn (fun j : Fin cnt =>
        ((firstInt + (j.val : ℤ) : ℤ) : ℝ)) ++ [s_hi]) targ
      let pre : List ℝ := if picArcStartIsOver a then [t₀, ((m₀ + 1 : ℤ) : ℝ)] else []
      let suf : List ℝ := if picArcEndIsOver a then [(m₁ : ℝ), t₁] else []
      have hShapeStd : picArcParamList P τ k_ray η_ray tc a = (pre ++ LM) ++ suf := by
        unfold picArcParamList
        simp [h73, ha_lt, pre, suf, LM, s_lo, s_hi, firstInt, lastInt, cnt, targ, t₀, t₁, m₀, m₁]
      have hLM_Z : LM.map (projZ ∘ plCurve V) = List.replicate (targ + 1) (0 : ℝ) := by
        rw [← hLenM]
        apply hMidZZero LM (firstInt - 1) lastInt (by rw [hLenM]; have := hPosTc.2.2 ⟨a - 1, ha_lt⟩; dsimp only [targ] at *; omega)
        · intro i hi1
          obtain ⟨hlt, m, hml, hmh, hx0, hx1⟩ := hMCells i hi1
          exact ⟨hlt, m, hml, by rw [hcnt_cast] at hmh; omega, hx0, hx1⟩
        · intro n hn0 hn1
          rw [hArcIntZ n (by omega) (by omega)]
          rw [ite_eq_right_iff]
          rintro (⟨hS, rfl | rfl⟩ | ⟨hE, rfl | rfl⟩)
          · dsimp only [firstInt] at hn0; simp only [hS, ↓reduceIte] at hn0; omega
          · dsimp only [firstInt] at hn0; simp only [hS, ↓reduceIte] at hn0; omega
          · dsimp only [lastInt] at hn1; simp only [hE, ↓reduceIte] at hn1; omega
          · dsimp only [lastInt] at hn1; simp only [hE, ↓reduceIte] at hn1; omega
      simp only [hShapeStd, h73, Bool.false_eq_true, ↓reduceIte, ha_lt, ↓reduceDIte]
      have hTotStd : picArcTotalSegs tc a =
          (if picArcStartIsOver a then 2 else 0) + targ + (if picArcEndIsOver a then 2 else 0) := by
        unfold picArcTotalSegs
        simp [h73, ha_lt, targ]
      cases hS : picArcStartIsOver a <;> cases hE : picArcEndIsOver a
      · 
        have hpre0 : pre = [] := by simp [pre, hS]
        have hsuf0 : suf = [] := by simp [suf, hE]
        have hslo_eq : s_lo = t₀ := by simp [s_lo, hS]
        have hshi_eq : s_hi = t₁ := by simp [s_hi, hE]
        simp only [hpre0, hsuf0, List.nil_append, List.append_nil]
        have hTot0 : picArcTotalSegs tc a = targ := by rw [hTotStd, hS, hE]; simp
        refine ⟨by rw [hLenM, hTot0], ?_, ?_, ?_, ?_⟩
        · intro h0; rw [hM0 h0, hslo_eq]
        · intro hL
          have hL' : targ < LM.length := by rw [← hTot0]; exact hL
          simp only [hTot0]
          rw [hMLast hL', hshi_eq]
        · intro i hi1
          obtain ⟨hlt, m, _, _, hx0, hx1⟩ := hMCells i hi1
          exact ⟨hlt, m, hx0, hx1⟩
        · simp [hLM_Z, targ]
      · 
        have hpre0 : pre = [] := by simp [pre, hS]
        have hsuf1 : suf = [(m₁ : ℝ), t₁] := by simp [suf, hE]
        have hslo_eq : s_lo = t₀ := by simp [s_lo, hS]
        have hshi_eq : s_hi = ((m₁ - 1 : ℤ) : ℝ) := by simp [s_hi, hE]
        obtain ⟨hSufC, hSufZ⟩ := hSufPair hE
        simp only [hpre0, List.nil_append]
        have hTot0 : picArcTotalSegs tc a = targ + 2 := by rw [hTotStd, hS, hE]; simp
        have hCombCells := hAppendValid LM suf (firstInt - 1) lastInt m₁ m₁ (m₁ - 1)
          (by rw [hLenM]; omega) (by rw [hsuf1]; simp)
          (fun i hi1 => by
            obtain ⟨hlt, m, hml, hmh, hx0, hx1⟩ := hMCells i hi1
            exact ⟨hlt, m, hml, by rw [hcnt_cast] at hmh; omega, hx0, hx1⟩)
          (by rw [hsuf1]; exact hSufC)
          (by
            have hlast : LM[LM.length - 1]'(by rw [hLenM]; omega) = ((m₁ - 1 : ℤ) : ℝ) := by
              have hidx : LM.length - 1 = targ := by rw [hLenM]; omega
              simp only [hidx]; rw [hMLast (by rw [hLenM]; omega), hshi_eq]
            have hfirst : suf[0]'(by rw [hsuf1]; simp) = (m₁ : ℝ) := by simp [hsuf1]
            rw [hlast, hfirst]
            exact ⟨by push_cast; linarith, le_refl _, by push_cast; linarith⟩)
        refine ⟨by rw [List.length_append, hLenM, hsuf1, hTot0]; simp, ?_, ?_, ?_, ?_⟩
        · intro h0
          rw [List.getElem_append_left (by rw [hLenM]; omega), hM0 (by rw [hLenM]; omega), hslo_eq]
        · intro hL
          rw [List.getElem_append_right (by rw [hLenM, hTot0]; omega)]
          have hidx : picArcTotalSegs tc a - LM.length = 1 := by rw [hTot0, hLenM]; omega
          simp only [hidx]
          simp [hsuf1, t₁]
        · intro i hi1
          obtain ⟨hlt, m, _, _, hx0, hx1⟩ := hCombCells i hi1
          exact ⟨hlt, m, hx0, hx1⟩
        · rw [List.map_append, hLM_Z, hsuf1, hSufZ]; simp [targ]
      · 
        have hpre1 : pre = [t₀, ((m₀ + 1 : ℤ) : ℝ)] := by simp [pre, hS]
        have hsuf0 : suf = [] := by simp [suf, hE]
        have hslo_eq : s_lo = ((m₀ + 2 : ℤ) : ℝ) := by simp [s_lo, hS]
        have hshi_eq : s_hi = t₁ := by simp [s_hi, hE]
        obtain ⟨hPreC, hPreZ⟩ := hPrePair hS
        simp only [hsuf0, List.append_nil]
        have hTot0 : picArcTotalSegs tc a = 2 + targ := by rw [hTotStd, hS, hE]; simp
        have hCombCells := hAppendValid pre LM m₀ m₀ (firstInt - 1) lastInt (m₀ + 1)
          (by rw [hpre1]; simp) (by rw [hLenM]; omega)
          (by rw [hpre1]; exact hPreC)
          (fun i hi1 => by
            obtain ⟨hlt, m, hml, hmh, hx0, hx1⟩ := hMCells i hi1
            exact ⟨hlt, m, hml, by rw [hcnt_cast] at hmh; omega, hx0, hx1⟩)
          (by
            have hlast : pre[pre.length - 1]'(by rw [hpre1]; simp) = ((m₀ + 1 : ℤ) : ℝ) := by
              simp [hpre1]
            have hfirst : LM[0]'(by rw [hLenM]; omega) = ((m₀ + 2 : ℤ) : ℝ) := by
              rw [hM0 (by rw [hLenM]; omega), hslo_eq]
            rw [hlast, hfirst]
            exact ⟨by push_cast; linarith, le_refl _, by push_cast; linarith⟩)
        refine ⟨by rw [List.length_append, hpre1, hLenM, hTot0]; simp; omega, ?_, ?_, ?_, ?_⟩
        · intro h0
          rw [List.getElem_append_left (by rw [hpre1]; simp)]
          simp [hpre1, t₀]
        · intro hL
          rw [List.getElem_append_right (by rw [hpre1, hTot0]; simp)]
          have hidx : picArcTotalSegs tc a - pre.length = targ := by
            rw [hTot0, hpre1]; simp
          simp only [hidx]
          rw [hMLast (by rw [hLenM]; omega), hshi_eq]
        · intro i hi1
          obtain ⟨hlt, m, _, _, hx0, hx1⟩ := hCombCells i hi1
          exact ⟨hlt, m, hx0, hx1⟩
        · rw [List.map_append, hpre1, hPreZ, hLM_Z]; simp [targ]
      · 
        have hpre1 : pre = [t₀, ((m₀ + 1 : ℤ) : ℝ)] := by simp [pre, hS]
        have hsuf1 : suf = [(m₁ : ℝ), t₁] := by simp [suf, hE]
        have hslo_eq : s_lo = ((m₀ + 2 : ℤ) : ℝ) := by simp [s_lo, hS]
        have hshi_eq : s_hi = ((m₁ - 1 : ℤ) : ℝ) := by simp [s_hi, hE]
        obtain ⟨hPreC, hPreZ⟩ := hPrePair hS
        obtain ⟨hSufC, hSufZ⟩ := hSufPair hE
        have hTot0 : picArcTotalSegs tc a = 2 + targ + 2 := by rw [hTotStd, hS, hE]; simp
        have hLeftCells := hAppendValid pre LM m₀ m₀ (firstInt - 1) lastInt (m₀ + 1)
          (by rw [hpre1]; simp) (by rw [hLenM]; omega)
          (by rw [hpre1]; exact hPreC)
          (fun i hi1 => by
            obtain ⟨hlt, m, hml, hmh, hx0, hx1⟩ := hMCells i hi1
            exact ⟨hlt, m, hml, by rw [hcnt_cast] at hmh; omega, hx0, hx1⟩)
          (by
            have hlast : pre[pre.length - 1]'(by rw [hpre1]; simp) = ((m₀ + 1 : ℤ) : ℝ) := by
              simp [hpre1]
            have hfirst : LM[0]'(by rw [hLenM]; omega) = ((m₀ + 2 : ℤ) : ℝ) := by
              rw [hM0 (by rw [hLenM]; omega), hslo_eq]
            rw [hlast, hfirst]
            exact ⟨by push_cast; linarith, le_refl _, by push_cast; linarith⟩)
        have hLeftLen : (pre ++ LM).length = 2 + targ + 1 := by
          rw [List.length_append, hpre1, hLenM]; simp; omega
        have hFullCells := hAppendValid (pre ++ LM) suf m₀ lastInt m₁ m₁ (m₁ - 1)
          (by rw [hLeftLen]; omega) (by rw [hsuf1]; simp)
          (fun i hi1 => by
            obtain ⟨hlt, m, hml, hmh, hx0, hx1⟩ := hLeftCells i hi1
            exact ⟨hlt, m, by omega, by omega, hx0, hx1⟩)
          (by rw [hsuf1]; exact hSufC)
          (by
            have hlast : (pre ++ LM)[(pre ++ LM).length - 1]'(by rw [hLeftLen]; omega) =
                ((m₁ - 1 : ℤ) : ℝ) := by
              rw [List.getElem_append_right (by rw [hLeftLen, hpre1]; simp)]
              have hidx : (pre ++ LM).length - 1 - pre.length = targ := by
                rw [hLeftLen, hpre1]; simp
              simp only [hidx]; rw [hMLast (by rw [hLenM]; omega), hshi_eq]
            have hfirst : suf[0]'(by rw [hsuf1]; simp) = (m₁ : ℝ) := by simp [hsuf1]
            rw [hlast, hfirst]
            exact ⟨by push_cast; linarith, le_refl _, by push_cast; linarith⟩)
        refine ⟨by rw [List.length_append, hLeftLen, hsuf1, hTot0]; simp, ?_, ?_, ?_, ?_⟩
        · intro h0
          rw [List.getElem_append_left (by rw [hLeftLen]; omega),
              List.getElem_append_left (by rw [hpre1]; simp)]
          simp [hpre1, t₀]
        · intro hL
          rw [List.getElem_append_right (by rw [hLeftLen, hTot0]; omega)]
          have hidx : picArcTotalSegs tc a - (pre ++ LM).length = 1 := by
            rw [hTot0, hLeftLen]; omega
          simp only [hidx]
          simp [hsuf1, t₁]
        · intro i hi1
          obtain ⟨hlt, m, _, _, hx0, hx1⟩ := hFullCells i hi1
          exact ⟨hlt, m, hx0, hx1⟩
        · rw [List.map_append, List.map_append, hpre1, hPreZ, hLM_Z, hsuf1, hSufZ]
          simp [targ]
  
  have hArc73Get :
      let qba := picArc73ParamQbQa P k_ray η_ray
      (picArcParamList P τ k_ray η_ray tc 73).getD (picArc73QbIdx tc) 0 = qba.1 ∧
      (picArcParamList P τ k_ray η_ray tc 73).getD (picArc73QaIdx tc) 0 = qba.2 := by
    dsimp only
    let t₀ := τ 72
    let t₁ := τ 73
    let m₀ : ℤ := Int.floor t₀
    let m₁ : ℤ := Int.floor t₁
    have hm₀_lt : (m₀ : ℝ) < t₀ :=
      lt_of_le_of_ne (Int.floor_le t₀) (hTauNotInt 72 m₀).symm
    have ht₀_lt : t₀ < (m₀ : ℝ) + 1 := Int.lt_floor_add_one t₀
    have ht₁_lt : t₁ < (m₁ : ℝ) + 1 := Int.lt_floor_add_one t₁
    have hk_lo_int : m₀ + 4 ≤ (k_ray : ℤ) := by
      have hlt_real : ((m₀ + 3 : ℤ) : ℝ) < ((k_ray : ℤ) : ℝ) := by
        push_cast; dsimp only [t₀] at hm₀_lt; linarith
      have := Int.cast_lt.mp hlt_real
      omega
    have hk_hi_int : (k_ray : ℤ) + 3 ≤ m₁ := by
      have hlt_real : (((k_ray : ℤ) + 2 : ℤ) : ℝ) < (m₁ : ℝ) := by
        push_cast; dsimp only [t₁] at ht₁_lt; linarith
      have := Int.cast_lt.mp hlt_real
      omega
    let cntA := ((k_ray : ℤ) - m₀).toNat
    let cntB := (m₁ - 2 - (k_ray : ℤ)).toNat
    have hcntA_cast : (cntA : ℤ) = (k_ray : ℤ) - m₀ := Int.toNat_of_nonneg (by omega)
    have hcntB_cast : (cntB : ℤ) = m₁ - 2 - (k_ray : ℤ) := Int.toNat_of_nonneg (by omega)
    let qba := picArc73ParamQbQa P k_ray η_ray
    obtain ⟨hqba0, hqba_mid, hqba1⟩ := hQbaBounds
    obtain ⟨hLenA, _, hALast, _⟩ := hSubdiv t₀ qba.1 (m₀ + 1) cntA tc.1.1
      (by dsimp only [cntA]; omega) hTc73A
      (by push_cast; linarith) (by push_cast; linarith)
      (by rw [hcntA_cast]; have : m₀ + 1 + ((k_ray : ℤ) - m₀) - 1 = (k_ray : ℤ) := by ring
          rw [this]; exact hqba0)
      (by rw [hcntA_cast]; have : m₀ + 1 + ((k_ray : ℤ) - m₀) = (k_ray : ℤ) + 1 := by ring
          rw [this]; push_cast; linarith)
    obtain ⟨hLenB, hB0, _, _⟩ := hSubdiv qba.2 ((m₁ - 1 : ℤ) : ℝ) ((k_ray : ℤ) + 1) cntB tc.1.2
      (by dsimp only [cntB]; omega) hTc73B
      (by have : (k_ray : ℤ) + 1 - 1 = (k_ray : ℤ) := by ring
          rw [this]; exact le_of_lt (lt_trans hqba0 hqba_mid))
      (by push_cast; linarith)
      (by rw [hcntB_cast]; push_cast; linarith)
      (by rw [hcntB_cast]; push_cast; linarith)
    let LA := subdivHeadParams ([t₀] ++ List.ofFn (fun j : Fin cntA => ((m₀ + 1 + (j.val : ℤ) : ℤ) : ℝ)) ++ [qba.1]) tc.1.1
    let LB := subdivHeadParams ([qba.2] ++ List.ofFn (fun j : Fin cntB => (((k_ray : ℤ) + 1 + (j.val : ℤ) : ℤ) : ℝ)) ++ [((m₁ - 1 : ℤ) : ℝ)]) tc.1.2
    let suf : List ℝ := [(m₁ : ℝ), t₁]
    have hShape73 : picArcParamList P τ k_ray η_ray tc 73 = (LA ++ LB) ++ suf := by
      unfold picArcParamList
      have hEnd73 : picArcEndIsOver 73 = true := hArcFlags.2.2
      simp [hEnd73, LA, LB, suf, t₀, t₁, m₀, m₁, cntA, cntB, qba]
    rw [hShape73]
    unfold picArc73QbIdx picArc73QaIdx
    have hQbLt : tc.1.1 < ((LA ++ LB) ++ suf).length := by
      rw [List.length_append, List.length_append, hLenA, hLenB]; omega
    have hQaLt : tc.1.1 + 1 < ((LA ++ LB) ++ suf).length := by
      rw [List.length_append, List.length_append, hLenA, hLenB]; omega
    refine ⟨?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ hQbLt,
          List.getElem_append_left (by rw [List.length_append, hLenA]; omega),
          List.getElem_append_left (by rw [hLenA]; omega)]
      exact hALast (by rw [hLenA]; omega)
    · rw [List.getD_eq_getElem _ _ hQaLt,
          List.getElem_append_left (by rw [List.length_append, hLenA, hLenB]; omega),
          List.getElem_append_right (by rw [hLenA])]
      have hidx : tc.1.1 + 1 - LA.length = 0 := by rw [hLenA]; omega
      simp only [hidx]
      exact hB0 (by rw [hLenB]; omega)
  
  have hChainIcc : ∀ (L : List ℝ) (h2 : 2 ≤ L.length),
      (∀ (i : ℕ) (hi1 : i + 1 < L.length), L[i]'(Nat.lt_of_succ_lt hi1) ≤ L[i + 1]'hi1) →
      L[0]'(by omega) ≤ L[L.length - 1]'(by omega) ∧
      Set.Icc (L[0]'(by omega)) (L[L.length - 1]'(by omega)) =
        ⋃ p ∈ chainAdjPairs L, Set.Icc p.1 p.2 := by
    have hBiCons : ∀ (p₀ : ℝ × ℝ) (ps : List (ℝ × ℝ)),
        (⋃ p ∈ p₀ :: ps, Set.Icc p.1 p.2) =
          Set.Icc p₀.1 p₀.2 ∪ ⋃ p ∈ ps, Set.Icc p.1 p.2 := by
      intro p₀ ps; ext; simp
    intro L
    induction L with
    | nil => intro h2; simp at h2
    | cons x xs ih =>
      cases xs with
      | nil => intro h2; simp at h2
      | cons y zs =>
        intro _ hMono
        have hxy : x ≤ y := hMono 0 (by simp)
        cases zs with
        | nil =>
          simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel,
            List.getElem_cons_zero, List.getElem_cons_succ, hChainCons2]
          have hnil : chainAdjPairs [y] = [] := rfl
          rw [hnil]
          exact ⟨hxy, by simp⟩
        | cons z ws =>
          have hMonoTail : ∀ (i : ℕ) (hi1 : i + 1 < (y :: z :: ws).length),
              (y :: z :: ws)[i]'(Nat.lt_of_succ_lt hi1) ≤ (y :: z :: ws)[i + 1]'hi1 := by
            intro i hi1
            exact hMono (i + 1) (Nat.succ_lt_succ hi1)
          obtain ⟨hy_last, hUnionTail⟩ := ih (by simp) hMonoTail
          have hlast_eq : (x :: y :: z :: ws)[(x :: y :: z :: ws).length - 1]'(by simp) =
              (y :: z :: ws)[(y :: z :: ws).length - 1]'(by simp) := rfl
          rw [List.getElem_cons_zero, hlast_eq, hChainCons2, hBiCons, ← hUnionTail]
          simp only [List.getElem_cons_zero] at hy_last ⊢
          exact ⟨le_trans hxy hy_last, (Set.Icc_union_Icc_eq_Icc hxy hy_last).symm⟩
  
  have hVertMap : ∀ a : ℕ, 1 ≤ a → a ≤ 110 →
      (picArcVertIDs tc a).map ev =
        (picArcParamList P τ k_ray η_ray tc a).map (projXY ∘ plCurve V) := by
    intro a ha1 ha110
    let pts := picArcParamList P τ k_ray η_ray tc a
    let M_a := picArcTotalSegs tc a
    have hM2 : 2 ≤ M_a := hPosSegs a ha1 ha110
    obtain ⟨hPtsLen, hPts0, hPtsLast, _, _⟩ := hArcCore a ha1 ha110
    have hVidLen : (picArcVertIDs tc a).length = M_a + 1 := by
      unfold picArcVertIDs
      simp only [List.length_append, List.length_singleton, List.length_map, List.length_range]
      omega
    apply List.ext_getElem
    · rw [List.length_map, List.length_map, hVidLen, hPtsLen]
    · intro k hk1 hk2
      rw [List.length_map, hVidLen] at hk1
      rw [List.getElem_map, List.getElem_map]
      unfold picArcVertIDs
      by_cases hk0 : k = 0
      · subst hk0
        rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp)]
        simp only [List.getElem_singleton, picArcStartCrossing, Function.comp_apply]
        rw [hPts0 (by rw [hPtsLen]; omega)]
        by_cases ha_one : a = 1
        · subst ha_one
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [hEndCrProj 110 (by omega) (by omega)]
          norm_num
          have h110 := hTauPer 0
          simp only [zero_add] at h110
          have h110' : τ 110 = τ 0 + ((1 : ℤ) : ℝ) * (N : ℝ) := by simp [h110]
          rw [h110', hPer]
        · have hbeq : (a == 1) = false := beq_false_of_ne ha_one
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          rw [hEndCrProj (a - 1) (by omega) (by omega)]
          have hcast : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
          rw [hcast]
      · by_cases hkMa : k < M_a
        · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
          simp only [List.length_singleton, List.getElem_map, List.getElem_range]
          have hk_sub : k - 1 + 1 = k := by omega
          rw [hk_sub]
          change projXY (plCurve V (pts.getD k 0)) = projXY (plCurve V (pts[k]'(by rw [hPtsLen]; omega)))
          rw [List.getD_eq_getElem pts 0 (by rw [hPtsLen]; omega)]
        · have hk_eq : k = M_a := by omega
          subst hk_eq
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_singleton, Function.comp_apply]
          rw [hEndCrProj a ha1 ha110]
          have hlast := hPtsLast (by rw [hPtsLen]; omega)
          dsimp only [pts, M_a] at *
          rw [hlast]
  have hArcSpec : PicArcParamSpec P τ k_ray η_ray R tc := by
    refine ⟨⟨hQbaBounds.1, hQbaBounds.2.1, hQbaBounds.2.2, hArc73Get.1, hArc73Get.2⟩, ?_⟩
    intro a ha1 ha110
    dsimp only
    let pts := picArcParamList P τ k_ray η_ray tc a
    let M_a := picArcTotalSegs tc a
    have hM2 : 2 ≤ M_a := hPosSegs a ha1 ha110
    obtain ⟨hPtsLen, hPts0, hPtsLast, hPtsCells, _⟩ := hArcCore a ha1 ha110
    refine ⟨hPtsLen, hVertMap a ha1 ha110, hPts0, hPtsLast, hPtsCells, ?_⟩
    have h2 : 2 ≤ pts.length := by rw [hPtsLen]; omega
    have hIcc := (hChainIcc pts h2 (fun i hi1 => le_of_lt (hPtsCells i hi1).1)).2
    have hp0 : pts[0]'(by omega) = τ ((a : ℤ) - 1) := hPts0 (by omega)
    have hpL : pts[pts.length - 1]'(by omega) = τ (a : ℤ) := by
      have hidx : pts.length - 1 = M_a := by rw [hPtsLen]; omega
      simp only [hidx]
      exact hPtsLast (by rw [hPtsLen]; omega)
    rw [hp0, hpL] at hIcc
    rw [hIcc, Set.image_iUnion₂]
    have hMapPairs : (chainAdjPairs (picArcVertIDs tc a)).map (fun uv => (ev uv.1, ev uv.2)) =
        (chainAdjPairs pts).map (fun p => (projXY (plCurve V p.1), projXY (plCurve V p.2))) := by
      rw [← hChainMap ev (picArcVertIDs tc a), hVertMap a ha1 ha110, hChainMap]
      rfl
    ext q
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨uv, huv, hq⟩
      have hmem1 : (ev uv.1, ev uv.2) ∈
          (chainAdjPairs (picArcVertIDs tc a)).map (fun w => (ev w.1, ev w.2)) :=
        List.mem_map.mpr ⟨uv, huv, rfl⟩
      rw [hMapPairs] at hmem1
      rcases List.mem_map.mp hmem1 with ⟨p, hp, hp_eq⟩
      rcases Prod.mk.inj hp_eq with ⟨hp1, hp2⟩
      change q ∈ segment ℝ (ev uv.1) (ev uv.2) at hq
      rw [← hp1, ← hp2] at hq
      obtain ⟨i, hi1, rfl⟩ := (hChainMem pts p).mp hp
      obtain ⟨hlt, m, hs0, hs1⟩ := hPtsCells i hi1
      rw [← (hCellSegs m _ _ hs0 hlt hs1).2.1] at hq
      exact ⟨(pts[i]'(Nat.lt_of_succ_lt hi1), pts[i + 1]'hi1), hp, hq⟩
    · rintro ⟨p, hp, hq⟩
      obtain ⟨i, hi1, rfl⟩ := (hChainMem pts p).mp hp
      obtain ⟨hlt, m, hs0, hs1⟩ := hPtsCells i hi1
      rw [(hCellSegs m _ _ hs0 hlt hs1).2.1] at hq
      have hmem2 : (projXY (plCurve V (pts[i]'(Nat.lt_of_succ_lt hi1))),
          projXY (plCurve V (pts[i + 1]'hi1))) ∈
          (chainAdjPairs pts).map (fun w => (projXY (plCurve V w.1), projXY (plCurve V w.2))) :=
        List.mem_map.mpr ⟨_, hp, rfl⟩
      rw [← hMapPairs] at hmem2
      rcases List.mem_map.mp hmem2 with ⟨uv, huv, huv_eq⟩
      rcases Prod.mk.inj huv_eq with ⟨huv1, huv2⟩
      rw [← huv1, ← huv2] at hq
      exact ⟨uv, huv, hq⟩
  
  have hImgUnion : P.image =
      ⋃ e ∈ picSingleKnotEdges3D P τ k_ray η_ray tc, segment ℝ e.1 e.2 := by
    have hArc3D : ∀ a : ℕ, 1 ≤ a → a ≤ 110 →
        (⋃ e ∈ chainAdjPairs ((picArcParamList P τ k_ray η_ray tc a).map (plCurve V)),
          segment ℝ e.1 e.2) =
          plCurve V '' Set.Icc (τ ((a : ℤ) - 1)) (τ (a : ℤ)) := by
      intro a ha1 ha110
      let pts := picArcParamList P τ k_ray η_ray tc a
      let M_a := picArcTotalSegs tc a
      have hM2 : 2 ≤ M_a := hPosSegs a ha1 ha110
      obtain ⟨hPtsLen, hPts0, hPtsLast, hPtsCells, _⟩ := hArcCore a ha1 ha110
      have h2 : 2 ≤ pts.length := by rw [hPtsLen]; omega
      have hIcc := (hChainIcc pts h2 (fun i hi1 => le_of_lt (hPtsCells i hi1).1)).2
      have hp0 : pts[0]'(by omega) = τ ((a : ℤ) - 1) := hPts0 (by omega)
      have hpL : pts[pts.length - 1]'(by omega) = τ (a : ℤ) := by
        have hidx : pts.length - 1 = M_a := by rw [hPtsLen]; omega
        simp only [hidx]
        exact hPtsLast (by rw [hPtsLen]; omega)
      rw [hp0, hpL] at hIcc
      rw [hIcc, Set.image_iUnion₂, hChainMap (plCurve V) pts]
      ext y
      simp only [Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨e, ⟨p, hp, rfl⟩, hy⟩
        obtain ⟨i, hi1, rfl⟩ := (hChainMem pts p).mp hp
        obtain ⟨hlt, m, hs0, hs1⟩ := hPtsCells i hi1
        rw [← (hCellSegs m _ _ hs0 hlt hs1).1] at hy
        exact ⟨_, hp, hy⟩
      · rintro ⟨p, hp, hy⟩
        obtain ⟨i, hi1, rfl⟩ := (hChainMem pts p).mp hp
        obtain ⟨hlt, m, hs0, hs1⟩ := hPtsCells i hi1
        rw [(hCellSegs m _ _ hs0 hlt hs1).1] at hy
        exact ⟨_, ⟨_, hp, rfl⟩, hy⟩
    have hRangeIcc : ∀ m : ℕ,
        Set.Icc (τ 0) (τ ((m + 1 : ℕ) : ℤ)) =
          ⋃ a ∈ (List.range (m + 1)).map (fun k : ℕ => k + 1),
            Set.Icc (τ ((a : ℤ) - 1)) (τ (a : ℤ)) := by
      have hBiAppend : ∀ (L₁ L₂ : List ℕ),
          (⋃ a ∈ L₁ ++ L₂, Set.Icc (τ ((a : ℤ) - 1)) (τ (a : ℤ))) =
            (⋃ a ∈ L₁, Set.Icc (τ ((a : ℤ) - 1)) (τ (a : ℤ))) ∪
            (⋃ a ∈ L₂, Set.Icc (τ ((a : ℤ) - 1)) (τ (a : ℤ))) := by
        intro L₁ L₂
        ext x
        simp only [Set.mem_union, Set.mem_iUnion, List.mem_append]
        constructor
        · rintro ⟨a, ha1 | ha2, hx⟩
          · exact Or.inl ⟨a, ha1, hx⟩
          · exact Or.inr ⟨a, ha2, hx⟩
        · rintro (⟨a, ha1, hx⟩ | ⟨a, ha2, hx⟩)
          · exact ⟨a, Or.inl ha1, hx⟩
          · exact ⟨a, Or.inr ha2, hx⟩
      intro m
      induction m with
      | zero =>
        simp
      | succ m' ih =>
        rw [List.range_succ, List.map_append, hBiAppend, ← ih]
        have hsing : (⋃ a ∈ [(m' + 1) + 1], Set.Icc (τ ((a : ℤ) - 1)) (τ (a : ℤ))) =
            Set.Icc (τ ((m' + 1 : ℕ) : ℤ)) (τ ((m' + 2 : ℕ) : ℤ)) := by
          ext x
          simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left]
          have hsub : ((m' + 1 + 1 : ℕ) : ℤ) - 1 = ((m' + 1 : ℕ) : ℤ) := by omega
          rw [hsub]
        simp only [List.map_singleton]
        rw [hsing]
        have h1 : τ 0 ≤ τ ((m' + 1 : ℕ) : ℤ) :=
          hTauMono.monotone (by omega)
        have h2 : τ ((m' + 1 : ℕ) : ℤ) ≤ τ ((m' + 2 : ℕ) : ℤ) :=
          hTauMono.monotone (by omega)
        exact (Set.Icc_union_Icc_eq_Icc h1 h2).symm
    unfold picSingleKnotEdges3D
    have hFlatUnion :
        (⋃ e ∈ ((List.range 110).map (fun k : ℕ => k + 1)).flatMap (fun a =>
          chainAdjPairs ((picArcParamList P τ k_ray η_ray tc a).map (plCurve V))),
          segment ℝ e.1 e.2) =
        ⋃ a ∈ (List.range 110).map (fun k : ℕ => k + 1),
          ⋃ e ∈ chainAdjPairs ((picArcParamList P τ k_ray η_ray tc a).map (plCurve V)),
            segment ℝ e.1 e.2 := by
      ext y
      simp [List.mem_flatMap]
    rw [hFlatUnion]
    have hCongr :
        (⋃ a ∈ (List.range 110).map (fun k : ℕ => k + 1),
          ⋃ e ∈ chainAdjPairs ((picArcParamList P τ k_ray η_ray tc a).map (plCurve V)),
            segment ℝ e.1 e.2) =
        ⋃ a ∈ (List.range 110).map (fun k : ℕ => k + 1),
          plCurve V '' Set.Icc (τ ((a : ℤ) - 1)) (τ (a : ℤ)) := by
      apply Set.iUnion₂_congr
      intro a ha
      rcases List.mem_map.mp ha with ⟨j, hj, rfl⟩
      have hj_lt : j < 110 := List.mem_range.mp hj
      exact hArc3D (j + 1) (by omega) (by omega)
    rw [hCongr, ← Set.image_iUnion₂, ← hRangeIcc 109]
    have h110_eq : τ (((109 + 1 : ℕ) : ℤ)) = τ 0 + (N : ℝ) := by
      have h := hTauPer 0
      simpa using h
    rw [h110_eq, hShiftImg (τ 0)]
  
  have hChainRep : ∀ (n : ℕ) (x : ℝ),
      chainAdjPairs (List.replicate (n + 1) x) = List.replicate n (x, x) := by
    intro n x
    induction n with
    | zero => rfl
    | succ n' ih =>
      simp only [List.replicate_succ] at ih ⊢
      rw [hChainCons2, ih]
  have hChainRepSuf : ∀ (n : ℕ),
      chainAdjPairs (List.replicate (n + 1) (0 : ℝ) ++ [(1 : ℝ), 1]) =
        List.replicate n ((0 : ℝ), (0 : ℝ)) ++ [((0 : ℝ), (1 : ℝ)), ((1 : ℝ), (1 : ℝ))] := by
    intro n
    induction n with
    | zero =>
      change chainAdjPairs [(0 : ℝ), 1, 1] = [((0 : ℝ), (1 : ℝ)), ((1 : ℝ), (1 : ℝ))]
      rw [hChainCons2, hChainCons2]
      rfl
    | succ n' ih =>
      simp only [List.replicate_succ, List.cons_append] at ih ⊢
      rw [hChainCons2, ih]
  have hZListEq :
      (picSingleKnotEdges3D P τ k_ray η_ray tc).map (fun e => (projZ e.1, projZ e.2)) =
        picAllKnotSegZPairs tc := by
    unfold picSingleKnotEdges3D picAllKnotSegZPairs
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro a ha
    rcases List.mem_map.mp ha with ⟨j, hj, rfl⟩
    have hj_lt : j < 110 := List.mem_range.mp hj
    have ha1 : 1 ≤ j + 1 := by omega
    have ha110 : j + 1 ≤ 110 := by omega
    rw [← hChainMap projZ, List.map_map]
    obtain ⟨_, _, _, _, hZMap⟩ := hArcCore (j + 1) ha1 ha110
    rw [hZMap]
    let M_mid := if j + 1 == 73 then tc.1.1 + 1 + tc.1.2
                 else if h : j + 1 - 1 < 110 then tc.2 ⟨j + 1 - 1, h⟩ else 2
    change chainAdjPairs
        ((if picArcStartIsOver (j + 1) then [(1 : ℝ), 1] else []) ++
          List.replicate (M_mid + 1) (0 : ℝ) ++
          (if picArcEndIsOver (j + 1) then [(1 : ℝ), 1] else [])) =
      (if picArcStartIsOver (j + 1) then [((1 : ℝ), (1 : ℝ)), ((1 : ℝ), (0 : ℝ))] else []) ++
        List.replicate M_mid ((0 : ℝ), (0 : ℝ)) ++
        (if picArcEndIsOver (j + 1) then [((0 : ℝ), (1 : ℝ)), ((1 : ℝ), (1 : ℝ))] else [])
    cases picArcStartIsOver (j + 1) <;> cases picArcEndIsOver (j + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
      exact hChainRep M_mid 0
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact hChainRepSuf M_mid
    · simp only [↓reduceIte, Bool.false_eq_true, List.append_nil, List.replicate_succ,
        List.cons_append, List.nil_append]
      rw [hChainCons2, hChainCons2, ← List.replicate_succ, hChainRep M_mid 0]
    · simp only [↓reduceIte, List.replicate_succ, List.cons_append, List.nil_append]
      rw [hChainCons2, hChainCons2, ← List.cons_append, ← List.replicate_succ, hChainRepSuf M_mid]
  have hXYListEq :
      (picSingleKnotEdges3D P τ k_ray η_ray tc).map (fun e => (projXY e.1, projXY e.2)) =
        (picSkelKnotEdgeIDs tc).map (fun uv => (ev uv.1, ev uv.2)) := by
    unfold picSingleKnotEdges3D picSkelKnotEdgeIDs
    rw [List.map_flatMap, List.map_flatMap]
    apply List.flatMap_congr
    intro a ha
    rcases List.mem_map.mp ha with ⟨j, hj, rfl⟩
    have hj_lt : j < 110 := List.mem_range.mp hj
    rw [← hChainMap projXY, List.map_map, ← hVertMap (j + 1) (by omega) (by omega), hChainMap]
  have hLenZ : (picSingleKnotEdges3D P τ k_ray η_ray tc).length =
      (picAllKnotSegZPairs tc).length := by
    have := congrArg List.length hZListEq
    rwa [List.length_map] at this
  have hLenK : (picSingleKnotEdges3D P τ k_ray η_ray tc).length =
      (picSkelKnotEdgeIDs tc).length := by
    have := congrArg List.length hXYListEq
    rwa [List.length_map, List.length_map] at this
  have hKnotAlign : ∀ (idx : ℕ)
      (h1 : idx < (picSingleKnotEdges3D P τ k_ray η_ray tc).length)
      (h2 : idx < (picAllKnotSegZPairs tc).length)
      (h3 : idx < (picSkelKnotEdgeIDs tc).length),
      let e3 := (picSingleKnotEdges3D P τ k_ray η_ray tc)[idx]'h1
      let zp := (picAllKnotSegZPairs tc)[idx]'h2
      let uv := (picSkelKnotEdgeIDs tc)[idx]'h3
      projZ e3.1 = zp.1 ∧ projZ e3.2 = zp.2 ∧
      projXY e3.1 = ev uv.1 ∧ projXY e3.2 = ev uv.2 := by
    intro idx h1 h2 h3
    dsimp only
    have hz_idx : ((picSingleKnotEdges3D P τ k_ray η_ray tc).map
        (fun e => (projZ e.1, projZ e.2)))[idx]'(by rw [List.length_map]; exact h1) =
        (picAllKnotSegZPairs tc)[idx]'h2 := by
      simp [hZListEq]
    rw [List.getElem_map] at hz_idx
    have hxy_idx : ((picSingleKnotEdges3D P τ k_ray η_ray tc).map
        (fun e => (projXY e.1, projXY e.2)))[idx]'(by rw [List.length_map]; exact h1) =
        ((picSkelKnotEdgeIDs tc).map (fun uv => (ev uv.1, ev uv.2)))[idx]'(by
          rw [List.length_map]; exact h3) := by
      simp [hXYListEq]
    rw [List.getElem_map, List.getElem_map] at hxy_idx
    exact ⟨congrArg Prod.fst hz_idx, congrArg Prod.snd hz_idx,
      congrArg Prod.fst hxy_idx, congrArg Prod.snd hxy_idx⟩
  
  
  
  have hCurveInHalf : ∀ t : ℝ,
      |(projXY (plCurve V t)).1| < R / 2 ∧
      |(projXY (plCurve V t)).2| < R / 2 ∧
      projXY (plCurve V t) ∈ projXY '' P.image := by
    intro t
    have hmem := hMemImg t
    have hcube := hInHalf hmem
    exact ⟨hcube ⟨0, by decide⟩, hcube ⟨1, by decide⟩, ⟨plCurve V t, hmem, rfl⟩⟩
  have hEtaBounds : 0 < η_ray / 2 ∧ η_ray / 2 < R := by
    have htop := (hCurveInHalf ((k_ray : ℝ) + 1)).2.1
    have htop_le : (projXY (plCurve V ((k_ray : ℝ) + 1))).2 ≤
        |(projXY (plCurve V ((k_ray : ℝ) + 1))).2| := le_abs_self _
    exact ⟨by linarith, by linarith⟩
  have hBoxProps : ∀ b : Fin 6,
      evalBoxVert R η_ray b ∈ closedSquare2 R ∧
      |(evalBoxVert R η_ray b).1| = R := by
    intro b
    fin_cases b <;>
      · change (|_| ≤ R ∧ |_| ≤ R) ∧ |_| = R
        simp only [evalBoxVert, abs_of_pos hR, abs_neg, abs_of_pos hEtaBounds.1]
        exact ⟨⟨le_refl R, by linarith⟩, trivial⟩
  have hSqVert : ∀ v : PicSkelVert, PicValidSkelVert tc v → ev v ∈ closedSquare2 R := by
    intro v _
    cases v with
    | crossing r =>
      obtain ⟨hx, hy, _⟩ := hCurveInHalf (τ ((piccirilloDiagram[r.val]'r.isLt).1 : ℤ))
      change |(ev (PicSkelVert.crossing r)).1| ≤ R ∧ |(ev (PicSkelVert.crossing r)).2| ≤ R
      exact ⟨by dsimp only [ev, picEvalSkelVert]; linarith,
             by dsimp only [ev, picEvalSkelVert]; linarith⟩
    | arcInt a k =>
      obtain ⟨hx, hy, _⟩ := hCurveInHalf ((picArcParamList P τ k_ray η_ray tc a).getD k 0)
      change |(ev (PicSkelVert.arcInt a k)).1| ≤ R ∧ |(ev (PicSkelVert.arcInt a k)).2| ≤ R
      exact ⟨by dsimp only [ev, picEvalSkelVert]; linarith,
             by dsimp only [ev, picEvalSkelVert]; linarith⟩
    | box b =>
      exact (hBoxProps b).1
  
  have hListStrictMono : ∀ (L : List ℝ),
      (∀ (i : ℕ) (hi1 : i + 1 < L.length), L[i]'(Nat.lt_of_succ_lt hi1) < L[i + 1]'hi1) →
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → L[i]'hi < L[j]'hj := by
    intro L hAdj i j hi hj hij
    induction j with
    | zero => omega
    | succ j' ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
      · exact hAdj i hj
      · exact lt_trans (ih (Nat.lt_of_succ_lt hj) hlt) (hAdj j' hj)
  have hArcIntInIoo : ∀ (a k : ℕ),
      1 ≤ a → a ≤ 110 → 1 ≤ k → k < picArcTotalSegs tc a →
      let pts := picArcParamList P τ k_ray η_ray tc a
      pts.getD k 0 ∈ Set.Ioo (τ ((a : ℤ) - 1)) (τ (a : ℤ)) := by
    intro a k ha1 ha110 hk1 hkM
    dsimp only
    let pts := picArcParamList P τ k_ray η_ray tc a
    obtain ⟨hPtsLen, hPts0, hPtsLast, hPtsCells, _⟩ := hArcCore a ha1 ha110
    have hk_lt : k < pts.length := by rw [hPtsLen]; omega
    have hM_lt : picArcTotalSegs tc a < pts.length := by rw [hPtsLen]; omega
    have h0_lt : 0 < pts.length := by rw [hPtsLen]; omega
    rw [List.getD_eq_getElem pts 0 hk_lt]
    have hMono := hListStrictMono pts (fun i hi1 => (hPtsCells i hi1).1)
    refine ⟨?_, ?_⟩
    · rw [← hPts0 h0_lt]
      exact hMono 0 k h0_lt hk_lt (by omega)
    · rw [← hPtsLast hM_lt]
      exact hMono k (picArcTotalSegs tc a) hk_lt hM_lt hkM
  
  have hOpenArcInj : ∀ (a₁ a₂ : ℕ) (s₁ s₂ : ℝ),
      1 ≤ a₁ → a₁ ≤ 110 → 1 ≤ a₂ → a₂ ≤ 110 →
      s₁ ∈ Set.Ioo (τ ((a₁ : ℤ) - 1)) (τ (a₁ : ℤ)) →
      s₂ ∈ Set.Ioo (τ ((a₂ : ℤ) - 1)) (τ (a₂ : ℤ)) →
      projXY (plCurve V s₁) = projXY (plCurve V s₂) →
      a₁ = a₂ ∧ s₁ = s₂ := by
    intro a₁ a₂ s₁ s₂ ha1_lo ha1_hi ha2_lo ha2_hi hs₁ hs₂ hEq
    have hs₁_0 : τ 0 < s₁ := lt_of_le_of_lt (hTauMono.monotone (by omega)) hs₁.1
    have hs₁_N : s₁ < τ 0 + (N : ℝ) := by
      have h110 := hTauPer 0; simp only [zero_add] at h110
      rw [← h110]
      exact lt_of_lt_of_le hs₁.2 (hTauMono.monotone (by omega))
    have hs₂_0 : τ 0 < s₂ := lt_of_le_of_lt (hTauMono.monotone (by omega)) hs₂.1
    have hs₂_N : s₂ < τ 0 + (N : ℝ) := by
      have h110 := hTauPer 0; simp only [zero_add] at h110
      rw [← h110]
      exact lt_of_lt_of_le hs₂.2 (hTauMono.monotone (by omega))
    have hadd1 : (a₁ : ℤ) - 1 + 1 = (a₁ : ℤ) := by ring
    have hadd2 : (a₂ : ℤ) - 1 + 1 = (a₂ : ℤ) := by ring
    obtain ⟨m, hm⟩ := hOpenInj ((a₁ : ℤ) - 1) ((a₂ : ℤ) - 1) s₁
      ⟨hs₁.1, by rw [hadd1]; exact hs₁.2⟩ s₂ ⟨hs₂.1, by rw [hadd2]; exact hs₂.2⟩ hEq
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hle : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        have : (m : ℝ) * (N : ℝ) ≤ (-1 : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hle (le_of_lt hN_pos_real)
        linarith
      · have hge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        have : (1 : ℝ) * (N : ℝ) ≤ (m : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hge (le_of_lt hN_pos_real)
        linarith
    have hs_eq : s₁ = s₂ := by rw [hm0, Int.cast_zero, zero_mul] at hm; linarith
    refine ⟨?_, hs_eq⟩
    by_contra ha_ne
    rcases lt_or_gt_of_ne ha_ne with hlt | hgt
    · have : τ (a₁ : ℤ) ≤ τ ((a₂ : ℤ) - 1) := hTauMono.monotone (by omega)
      linarith [hs₁.2, hs₂.1]
    · have : τ (a₂ : ℤ) ≤ τ ((a₁ : ℤ) - 1) := hTauMono.monotone (by omega)
      linarith [hs₂.2, hs₁.1]
  
  have hInjVert : ∀ u v : PicSkelVert,
      PicValidSkelVert tc u → PicValidSkelVert tc v → ev u = ev v → u = v := by
    intro u v hu hv hEq
    cases u with
    | crossing r₁ =>
      cases v with
      | crossing r₂ =>
        apply congrArg PicSkelVert.crossing
        by_contra hne
        exact (hCrSpec r₁).2.2.1 r₂ (Ne.symm hne) hEq
      | arcInt a₂ k₂ =>
        rcases hv with ⟨ha2_1, ha2_110, hk2_1, hk2_M⟩
        have hs₂ := hArcIntInIoo a₂ k₂ ha2_1 ha2_110 hk2_1 hk2_M
        have hadd : (a₂ : ℤ) - 1 + 1 = (a₂ : ℤ) := by ring
        exact False.elim (hOpenTau ((a₂ : ℤ) - 1) ((piccirilloDiagram[r₁.val]'r₁.isLt).1 : ℤ)
          _ ⟨hs₂.1, by rw [hadd]; exact hs₂.2⟩ hEq.symm)
      | box b₂ =>
        have hx1 := (hCurveInHalf (τ ((piccirilloDiagram[r₁.val]'r₁.isLt).1 : ℤ))).1
        have hx2 := (hBoxProps b₂).2
        change projXY _ = evalBoxVert R η_ray b₂ at hEq
        rw [hEq] at hx1
        linarith
    | arcInt a₁ k₁ =>
      rcases hu with ⟨ha1_1, ha1_110, hk1_1, hk1_M⟩
      have hs₁ := hArcIntInIoo a₁ k₁ ha1_1 ha1_110 hk1_1 hk1_M
      cases v with
      | crossing r₂ =>
        have hadd : (a₁ : ℤ) - 1 + 1 = (a₁ : ℤ) := by ring
        exact False.elim (hOpenTau ((a₁ : ℤ) - 1) ((piccirilloDiagram[r₂.val]'r₂.isLt).1 : ℤ)
          _ ⟨hs₁.1, by rw [hadd]; exact hs₁.2⟩ hEq)
      | arcInt a₂ k₂ =>
        rcases hv with ⟨ha2_1, ha2_110, hk2_1, hk2_M⟩
        have hs₂ := hArcIntInIoo a₂ k₂ ha2_1 ha2_110 hk2_1 hk2_M
        obtain ⟨ha_eq, hs_eq⟩ := hOpenArcInj a₁ a₂ _ _ ha1_1 ha1_110 ha2_1 ha2_110 hs₁ hs₂ hEq
        subst ha_eq
        apply congrArg (PicSkelVert.arcInt a₁)
        let pts := picArcParamList P τ k_ray η_ray tc a₁
        obtain ⟨hPtsLen, _, _, hPtsCells, _⟩ := hArcCore a₁ ha1_1 ha1_110
        have hk1_lt : k₁ < pts.length := by rw [hPtsLen]; omega
        have hk2_lt : k₂ < pts.length := by rw [hPtsLen]; omega
        rw [List.getD_eq_getElem pts 0 hk1_lt, List.getD_eq_getElem pts 0 hk2_lt] at hs_eq
        have hMono := hListStrictMono pts (fun i hi1 => (hPtsCells i hi1).1)
        by_contra hkne
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · linarith [hMono k₁ k₂ hk1_lt hk2_lt hlt]
        · linarith [hMono k₂ k₁ hk2_lt hk1_lt hgt]
      | box b₂ =>
        have hx1 := (hCurveInHalf ((picArcParamList P τ k_ray η_ray tc a₁).getD k₁ 0)).1
        have hx2 := (hBoxProps b₂).2
        change projXY _ = evalBoxVert R η_ray b₂ at hEq
        rw [hEq] at hx1
        linarith
    | box b₁ =>
      cases v with
      | crossing r₂ =>
        have hx1 := (hBoxProps b₁).2
        have hx2 := (hCurveInHalf (τ ((piccirilloDiagram[r₂.val]'r₂.isLt).1 : ℤ))).1
        change evalBoxVert R η_ray b₁ = projXY _ at hEq
        rw [← hEq] at hx2
        linarith
      | arcInt a₂ k₂ =>
        have hx1 := (hBoxProps b₁).2
        have hx2 := (hCurveInHalf ((picArcParamList P τ k_ray η_ray tc a₂).getD k₂ 0)).1
        change evalBoxVert R η_ray b₁ = projXY _ at hEq
        rw [← hEq] at hx2
        linarith
      | box b₂ =>
        apply congrArg PicSkelVert.box
        change evalBoxVert R η_ray b₁ = evalBoxVert R η_ray b₂ at hEq
        fin_cases b₁ <;> fin_cases b₂ <;>
          simp only [evalBoxVert, Prod.mk.injEq] at hEq ⊢ <;>
          linarith [hR, hEtaBounds.1, hEtaBounds.2]
  
  have hCollarLandmark :
      let p_bot := projXY (plCurve V (k_ray : ℝ))
      let p_top := projXY (plCurve V ((k_ray : ℝ) + 1))
      let α_b := (-(η_ray / 2) - p_bot.2) / (p_top.2 - p_bot.2)
      let α_a := (η_ray / 2 - p_bot.2) / (p_top.2 - p_bot.2)
      (α_a ∈ Set.Icc (0 : ℝ) 1 ∧
        ev (PicSkelVert.arcInt 73 (picArc73QaIdx tc)) = (1 - α_a) • p_bot + α_a • p_top ∧
        (ev (PicSkelVert.arcInt 73 (picArc73QaIdx tc))).2 = η_ray / 2 ∧
        |(ev (PicSkelVert.arcInt 73 (picArc73QaIdx tc))).1| < R / 2) ∧
      (α_b ∈ Set.Icc (0 : ℝ) 1 ∧
        ev (PicSkelVert.arcInt 73 (picArc73QbIdx tc)) = (1 - α_b) • p_bot + α_b • p_top ∧
        (ev (PicSkelVert.arcInt 73 (picArc73QbIdx tc))).2 = -(η_ray / 2) ∧
        |(ev (PicSkelVert.arcInt 73 (picArc73QbIdx tc))).1| < R / 2) := by
    dsimp only
    let p_bot := projXY (plCurve V (k_ray : ℝ))
    let p_top := projXY (plCurve V ((k_ray : ℝ) + 1))
    let α_b := (-(η_ray / 2) - p_bot.2) / (p_top.2 - p_bot.2)
    let α_a := (η_ray / 2 - p_bot.2) / (p_top.2 - p_bot.2)
    obtain ⟨hqba0, hqba_mid, hqba1⟩ := hQbaBounds
    have hdy_ne : p_top.2 - p_bot.2 ≠ 0 := by dsimp only [p_bot, p_top]; linarith
    have hαb_Icc : α_b ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [picArc73ParamQbQa] at hqba0 hqba_mid hqba1
      exact ⟨by dsimp only [α_b, p_bot, p_top]; linarith, by dsimp only [α_b, p_bot, p_top]; linarith⟩
    have hαa_Icc : α_a ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [picArc73ParamQbQa] at hqba0 hqba_mid hqba1
      exact ⟨by dsimp only [α_a, p_bot, p_top]; linarith, by dsimp only [α_a, p_bot, p_top]; linarith⟩
    have hRayAff : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        projXY (plCurve V ((k_ray : ℝ) + α)) = (1 - α) • p_bot + α • p_top := by
      intro α ⟨hα0, hα1⟩
      have hc0 := hCellAff (k_ray : ℤ) (k_ray : ℝ) ⟨by simp, by simp⟩
      have hc1 := hCellAff (k_ray : ℤ) ((k_ray : ℝ) + 1) ⟨by simp, by simp⟩
      have hcα := hCellAff (k_ray : ℤ) ((k_ray : ℝ) + α)
        ⟨by simp [hα0], by simp [hα1]⟩
      simp only [Int.cast_natCast, sub_self, sub_zero, one_smul, zero_smul, add_zero] at hc0
      simp only [Int.cast_natCast, add_sub_cancel_left, sub_self, zero_smul, one_smul, zero_add] at hc1
      simp only [Int.cast_natCast, add_sub_cancel_left] at hcα
      rw [hcα, hProjXY_aff, ← hc0, ← hc1]
    have hev_qa : ev (PicSkelVert.arcInt 73 (picArc73QaIdx tc)) =
        (1 - α_a) • p_bot + α_a • p_top := by
      change projXY (plCurve V ((picArcParamList P τ k_ray η_ray tc 73).getD (picArc73QaIdx tc) 0)) = _
      rw [hArc73Get.2]
      exact hRayAff α_a hαa_Icc
    have hev_qb : ev (PicSkelVert.arcInt 73 (picArc73QbIdx tc)) =
        (1 - α_b) • p_bot + α_b • p_top := by
      change projXY (plCurve V ((picArcParamList P τ k_ray η_ray tc 73).getD (picArc73QbIdx tc) 0)) = _
      rw [hArc73Get.1]
      exact hRayAff α_b hαb_Icc
    have hqa_y : ((1 - α_a) • p_bot + α_a • p_top).2 = η_ray / 2 := by
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      dsimp only [α_a]
      field_simp [hdy_ne]
      ring
    have hqb_y : ((1 - α_b) • p_bot + α_b • p_top).2 = -(η_ray / 2) := by
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      dsimp only [α_b]
      field_simp [hdy_ne]
      ring
    refine ⟨⟨hαa_Icc, hev_qa, by rw [hev_qa, hqa_y], ?_⟩,
            ⟨hαb_Icc, hev_qb, by rw [hev_qb, hqb_y], ?_⟩⟩
    · exact (hCurveInHalf ((picArcParamList P τ k_ray η_ray tc 73).getD (picArc73QaIdx tc) 0)).1
    · exact (hCurveInHalf ((picArcParamList P τ k_ray η_ray tc 73).getD (picArc73QbIdx tc) 0)).1
  
  have hOpenEdgeProps : ∀ e₁ ∈ picSkelEdgeIDs tc, ∀ p ∈ openSegment ℝ (ev e₁.1) (ev e₁.2),
      (∀ v : PicSkelVert, PicValidSkelVert tc v → p ≠ ev v) ∧
      (∀ e₂ ∈ picSkelEdgeIDs tc, p ∈ openSegment ℝ (ev e₂.1) (ev e₂.2) → e₁ = e₂) := by
    
    have hClassify : ∀ e ∈ picSkelEdgeIDs tc, ∀ p ∈ openSegment ℝ (ev e.1) (ev e.2),
        (e ∈ picSkelKnotEdgeIDs tc →
          |p.1| < R ∧ |p.2| < R ∧ p ∈ projXY '' P.image ∧
          (∀ v : PicSkelVert, PicValidSkelVert tc v → p ≠ ev v) ∧
          ∃ (a : ℕ) (i : ℕ) (s : ℝ),
            1 ≤ a ∧ a ≤ 110 ∧
            ∃ hi1 : i + 1 < (picArcVertIDs tc a).length,
            ∃ hi1' : i + 1 < (picArcParamList P τ k_ray η_ray tc a).length,
              e = ((picArcVertIDs tc a)[i]'(Nat.lt_of_succ_lt hi1),
                   (picArcVertIDs tc a)[i + 1]'hi1) ∧
              s ∈ Set.Ioo ((picArcParamList P τ k_ray η_ray tc a)[i]'(Nat.lt_of_succ_lt hi1'))
                          ((picArcParamList P τ k_ray η_ray tc a)[i + 1]'hi1') ∧
              s ∈ Set.Ioo (τ ((a : ℤ) - 1)) (τ (a : ℤ)) ∧
              p = projXY (plCurve V s)) ∧
        (e ∈ picSkelCollarEdgeIDs tc →
          ((e = (PicSkelVert.arcInt 73 (picArc73QaIdx tc), PicSkelVert.box ⟨0, by decide⟩) ∧
              |p.1| < R ∧ |p.2| < R ∧ p ∉ projXY '' P.image ∧ p.2 = η_ray / 2 ∧
              (∀ v : PicSkelVert, PicValidSkelVert tc v → p ≠ ev v)) ∨
           (e = (PicSkelVert.arcInt 73 (picArc73QbIdx tc), PicSkelVert.box ⟨5, by decide⟩) ∧
              |p.1| < R ∧ |p.2| < R ∧ p ∉ projXY '' P.image ∧ p.2 = -(η_ray / 2) ∧
              (∀ v : PicSkelVert, PicValidSkelVert tc v → p ≠ ev v)) ∨
           (¬ (|p.1| < R ∧ |p.2| < R) ∧
              (∀ v : PicSkelVert, PicValidSkelVert tc v → p ≠ ev v) ∧
              ((e = (PicSkelVert.box ⟨5, by decide⟩, PicSkelVert.box ⟨0, by decide⟩) ∧
                  p.1 = R ∧ -(η_ray / 2) < p.2 ∧ p.2 < η_ray / 2) ∨
               (e = (PicSkelVert.box ⟨0, by decide⟩, PicSkelVert.box ⟨1, by decide⟩) ∧
                  p.1 = R ∧ η_ray / 2 < p.2 ∧ p.2 < R) ∨
               (e = (PicSkelVert.box ⟨1, by decide⟩, PicSkelVert.box ⟨2, by decide⟩) ∧
                  -R < p.1 ∧ p.1 < R ∧ p.2 = R) ∨
               (e = (PicSkelVert.box ⟨2, by decide⟩, PicSkelVert.box ⟨3, by decide⟩) ∧
                  p.1 = -R ∧ -R < p.2 ∧ p.2 < R) ∨
               (e = (PicSkelVert.box ⟨3, by decide⟩, PicSkelVert.box ⟨4, by decide⟩) ∧
                  -R < p.1 ∧ p.1 < R ∧ p.2 = -R) ∨
               (e = (PicSkelVert.box ⟨4, by decide⟩, PicSkelVert.box ⟨5, by decide⟩) ∧
                  p.1 = R ∧ -R < p.2 ∧ p.2 < -(η_ray / 2)))))) := by
      intro e _ p hp
      refine ⟨?_, ?_⟩
      · 
        intro heK
        unfold picSkelKnotEdgeIDs at heK
        rcases List.mem_flatMap.mp heK with ⟨a, ha_mem, he_arc⟩
        rcases List.mem_map.mp ha_mem with ⟨j, hj_mem, rfl⟩
        have hj_lt : j < 110 := List.mem_range.mp hj_mem
        let a := j + 1
        have ha1 : 1 ≤ a := by omega
        have ha110 : a ≤ 110 := by omega
        obtain ⟨i, hi1, rfl⟩ := (hChainMem (picArcVertIDs tc a) e).mp he_arc
        let pts := picArcParamList P τ k_ray η_ray tc a
        obtain ⟨hPtsLen, hPts0, hPtsLast, hPtsCells, _⟩ := hArcCore a ha1 ha110
        have hMapEq := hVertMap a ha1 ha110
        have hLenEq : (picArcVertIDs tc a).length = pts.length := by
          have := congrArg List.length hMapEq
          rwa [List.length_map, List.length_map] at this
        have hi1' : i + 1 < pts.length := hLenEq ▸ hi1
        have hev1 : ev ((picArcVertIDs tc a)[i]'(Nat.lt_of_succ_lt hi1)) =
            projXY (plCurve V (pts[i]'(Nat.lt_of_succ_lt hi1'))) := by
          have h := congrArg (fun L => L[i]?) hMapEq
          simp only [List.getElem?_map,
            List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi1),
            List.getElem?_eq_getElem (show i < (picArcParamList P τ k_ray η_ray tc a).length from Nat.lt_of_succ_lt hi1'),
            Option.map_some, Option.some.injEq, Function.comp_apply] at h
          exact h
        have hev2 : ev ((picArcVertIDs tc a)[i + 1]'hi1) =
            projXY (plCurve V (pts[i + 1]'hi1')) := by
          have h := congrArg (fun L => L[i + 1]?) hMapEq
          simp only [List.getElem?_map,
            List.getElem?_eq_getElem hi1,
            List.getElem?_eq_getElem (show i + 1 < (picArcParamList P τ k_ray η_ray tc a).length from hi1'),
            Option.map_some, Option.some.injEq, Function.comp_apply] at h
          exact h
        rw [hev1, hev2] at hp
        obtain ⟨hlt, m, hs0, hs1⟩ := hPtsCells i hi1'
        rw [← (hCellSegs m _ _ hs0 hlt hs1).2.2] at hp
        rcases hp with ⟨s, hs_seg, hps⟩
        change projXY (plCurve V s) = p at hps
        have hMono := hListStrictMono pts (fun idx hidx => (hPtsCells idx hidx).1)
        have hs_arc : s ∈ Set.Ioo (τ ((a : ℤ) - 1)) (τ (a : ℤ)) := by
          have h0_lt : 0 < pts.length := by rw [hPtsLen]; omega
          have h0_le : τ ((a : ℤ) - 1) ≤ pts[i]'(Nat.lt_of_succ_lt hi1') := by
            rw [← hPts0 h0_lt]
            rcases Nat.eq_zero_or_pos i with rfl | hpos
            · exact le_refl _
            · exact le_of_lt (hMono 0 i h0_lt (Nat.lt_of_succ_lt hi1') hpos)
          have h1_le : pts[i + 1]'hi1' ≤ τ (a : ℤ) := by
            have hM_lt : picArcTotalSegs tc a < pts.length := by rw [hPtsLen]; omega
            rw [← hPtsLast hM_lt]
            have hi1_le : i + 1 ≤ picArcTotalSegs tc a := by
              have hlen_eq : pts.length = picArcTotalSegs tc a + 1 := hPtsLen
              omega
            rcases lt_or_eq_of_le hi1_le with hltM | heqM
            · exact le_of_lt (hMono (i + 1) (picArcTotalSegs tc a) hi1' hM_lt hltM)
            · simp only [pts, heqM]; exact le_refl _
          exact ⟨lt_of_le_of_lt h0_le hs_seg.1, lt_of_lt_of_le hs_seg.2 h1_le⟩
        obtain ⟨hpx, hpy, hp_img⟩ := hCurveInHalf s
        rw [hps] at hpx hpy hp_img
        refine ⟨by linarith, by linarith, hp_img, ?_, a, i, s, ha1, ha110, hi1, hi1',
          rfl, hs_seg, hs_arc, hps.symm⟩
        intro v hv hpv
        rw [← hps] at hpv
        cases v with
        | box b =>
          have hbx := (hBoxProps b).2
          change _ = evalBoxVert R η_ray b at hpv
          rw [← hpv] at hbx
          have := (hCurveInHalf s).1
          linarith
        | crossing r =>
          have hadd : (a : ℤ) - 1 + 1 = (a : ℤ) := by ring
          exact hOpenTau ((a : ℤ) - 1) ((piccirilloDiagram[r.val]'r.isLt).1 : ℤ)
            s ⟨hs_arc.1, by rw [hadd]; exact hs_arc.2⟩ hpv
        | arcInt a' k' =>
          rcases hv with ⟨ha'1, ha'110, hk'1, hk'M⟩
          have hs' := hArcIntInIoo a' k' ha'1 ha'110 hk'1 hk'M
          obtain ⟨ha_eq, hs_eq⟩ := hOpenArcInj a a' s _ ha1 ha110 ha'1 ha'110 hs_arc hs' hpv
          subst ha_eq
          have hk'_lt : k' < pts.length := by rw [hPtsLen]; omega
          rw [List.getD_eq_getElem pts 0 hk'_lt] at hs_eq
          by_cases hki : k' ≤ i
          · rcases lt_or_eq_of_le hki with hlt_ki | rfl
            · linarith [hMono k' i hk'_lt (Nat.lt_of_succ_lt hi1') hlt_ki, hs_seg.1]
            · linarith [hs_seg.1]
          · have hik' : i + 1 ≤ k' := by omega
            rcases lt_or_eq_of_le hik' with hlt_ik | rfl
            · linarith [hMono (i + 1) k' hi1' hk'_lt hlt_ik, hs_seg.2]
            · linarith [hs_seg.2]
      · 
        intro heC
        have hNotVertBox : (¬ (|p.1| < R ∧ |p.2| < R)) →
            (∀ b : Fin 6, p ≠ evalBoxVert R η_ray b) →
            ∀ v : PicSkelVert, PicValidSkelVert tc v → p ≠ ev v := by
          intro hOut hNeBox v _ hpv
          cases v with
          | crossing r =>
            obtain ⟨hx, hy, _⟩ := hCurveInHalf (τ ((piccirilloDiagram[r.val]'r.isLt).1 : ℤ))
            change p = projXY _ at hpv
            rw [← hpv] at hx hy
            exact hOut ⟨by linarith, by linarith⟩
          | arcInt a k =>
            obtain ⟨hx, hy, _⟩ := hCurveInHalf ((picArcParamList P τ k_ray η_ray tc a).getD k 0)
            change p = projXY _ at hpv
            rw [← hpv] at hx hy
            exact hOut ⟨by linarith, by linarith⟩
          | box b =>
            exact hNeBox b hpv
        unfold picSkelCollarEdgeIDs at heC
        simp only [List.mem_cons, List.not_mem_nil, or_false] at heC
        rcases hp with ⟨w₁, w₂, hw₁, hw₂, hw_sum, hpw⟩
        have hConvConst : ∀ c : ℝ, w₁ * c + w₂ * c = c := by
          intro c
          calc w₁ * c + w₂ * c = (w₁ + w₂) * c := by ring
            _ = 1 * c := by rw [hw_sum]
            _ = c := one_mul c
        have hConvBetween : ∀ a b : ℝ, a < b → a < w₁ * a + w₂ * b ∧ w₁ * a + w₂ * b < b := by
          intro a b hab
          have h1 : 0 < w₂ * (b - a) := mul_pos hw₂ (by linarith)
          have h2 : 0 < w₁ * (b - a) := mul_pos hw₁ (by linarith)
          have eq1 : w₁ * a + w₂ * b - a = w₂ * (b - a) := by
            have hw : w₁ = 1 - w₂ := by linarith
            rw [hw]; ring
          have eq2 : b - (w₁ * a + w₂ * b) = w₁ * (b - a) := by
            have hw : w₂ = 1 - w₁ := by linarith
            rw [hw]; ring
          exact ⟨by linarith, by linarith⟩
        have hConvBetweenRev : ∀ a b : ℝ, b < a → b < w₁ * a + w₂ * b ∧ w₁ * a + w₂ * b < a := by
          intro a b hba
          have h1 : 0 < w₁ * (a - b) := mul_pos hw₁ (by linarith)
          have h2 : 0 < w₂ * (a - b) := mul_pos hw₂ (by linarith)
          have eq1 : w₁ * a + w₂ * b - b = w₁ * (a - b) := by
            have hw : w₂ = 1 - w₁ := by linarith
            rw [hw]; ring
          have eq2 : a - (w₁ * a + w₂ * b) = w₂ * (a - b) := by
            have hw : w₁ = 1 - w₂ := by linarith
            rw [hw]; ring
          exact ⟨by linarith, by linarith⟩
        have hp1_eq : p.1 = w₁ * (ev e.1).1 + w₂ * (ev e.2).1 := by
          rw [← hpw]; simp
        have hp2_eq : p.2 = w₁ * (ev e.1).2 + w₂ * (ev e.2).2 := by
          rw [← hpw]; simp
        rcases heC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · 
          obtain ⟨⟨hαa_Icc, hqa_eq, hqa_y, hqa_x⟩, _⟩ := hCollarLandmark
          have hb0 : ev (PicSkelVert.box ⟨0, by decide⟩) = (R, η_ray / 2) := rfl
          rw [hb0] at hp1_eq hp2_eq
          have hqa_lo : -R < (ev (PicSkelVert.arcInt 73 (picArc73QaIdx tc))).1 := by
            linarith [(abs_lt.mp hqa_x).1]
          have hqa_hi : (ev (PicSkelVert.arcInt 73 (picArc73QaIdx tc))).1 < R := by
            linarith [(abs_lt.mp hqa_x).2]
          obtain ⟨hp1_gt, hp1_ltR⟩ := hConvBetween _ R hqa_hi
          rw [← hp1_eq] at hp1_gt hp1_ltR
          have hp1_gtNegR : -R < p.1 := lt_trans hqa_lo hp1_gt
          have hp2_val : p.2 = η_ray / 2 := by rw [hp2_eq, hqa_y]; exact hConvConst _
          have hp_not_img : p ∉ projXY '' P.image := by
            have hclear := hEastClear _ hαa_Icc
              (by rw [← hqa_eq, hqa_y]; exact ⟨by linarith, by linarith⟩)
              p.1 (by rw [← hqa_eq]; exact hp1_gt)
            rw [← hqa_eq, hqa_y, ← hp2_val] at hclear
            exact hclear
          refine Or.inl ⟨rfl, abs_lt.mpr ⟨hp1_gtNegR, hp1_ltR⟩,
            by rw [hp2_val, abs_of_pos hEtaBounds.1]; exact hEtaBounds.2,
            hp_not_img, hp2_val, ?_⟩
          intro v _ hpv
          cases v with
          | crossing r =>
            exact hp_not_img (hpv ▸ (hCurveInHalf _).2.2)
          | arcInt a k =>
            exact hp_not_img (hpv ▸ (hCurveInHalf _).2.2)
          | box b =>
            have hbx := (hBoxProps b).2
            change p = evalBoxVert R η_ray b at hpv
            rw [← hpv] at hbx
            have := abs_lt.mpr ⟨hp1_gtNegR, hp1_ltR⟩
            linarith
        · 
          obtain ⟨_, ⟨hαb_Icc, hqb_eq, hqb_y, hqb_x⟩⟩ := hCollarLandmark
          have hb5 : ev (PicSkelVert.box ⟨5, by decide⟩) = (R, -(η_ray / 2)) := rfl
          rw [hb5] at hp1_eq hp2_eq
          have hqb_lo : -R < (ev (PicSkelVert.arcInt 73 (picArc73QbIdx tc))).1 := by
            linarith [(abs_lt.mp hqb_x).1]
          have hqb_hi : (ev (PicSkelVert.arcInt 73 (picArc73QbIdx tc))).1 < R := by
            linarith [(abs_lt.mp hqb_x).2]
          obtain ⟨hp1_gt, hp1_ltR⟩ := hConvBetween _ R hqb_hi
          rw [← hp1_eq] at hp1_gt hp1_ltR
          have hp1_gtNegR : -R < p.1 := lt_trans hqb_lo hp1_gt
          have hp2_val : p.2 = -(η_ray / 2) := by rw [hp2_eq, hqb_y]; exact hConvConst _
          have hp_not_img : p ∉ projXY '' P.image := by
            have hclear := hEastClear _ hαb_Icc
              (by rw [← hqb_eq, hqb_y]; exact ⟨by linarith, by linarith⟩)
              p.1 (by rw [← hqb_eq]; exact hp1_gt)
            rw [← hqb_eq, hqb_y, ← hp2_val] at hclear
            exact hclear
          refine Or.inr (Or.inl ⟨rfl, abs_lt.mpr ⟨hp1_gtNegR, hp1_ltR⟩,
            by rw [hp2_val, abs_neg, abs_of_pos hEtaBounds.1]; exact hEtaBounds.2,
            hp_not_img, hp2_val, ?_⟩)
          intro v _ hpv
          cases v with
          | crossing r =>
            exact hp_not_img (hpv ▸ (hCurveInHalf _).2.2)
          | arcInt a k =>
            exact hp_not_img (hpv ▸ (hCurveInHalf _).2.2)
          | box b =>
            have hbx := (hBoxProps b).2
            change p = evalBoxVert R η_ray b at hpv
            rw [← hpv] at hbx
            have := abs_lt.mpr ⟨hp1_gtNegR, hp1_ltR⟩
            linarith
        · 
          change p.1 = w₁ * R + w₂ * R at hp1_eq
          change p.2 = w₁ * -(η_ray / 2) + w₂ * (η_ray / 2) at hp2_eq
          have hp1 : p.1 = R := hp1_eq.trans (hConvConst R)
          obtain ⟨hp2_lo, hp2_hi⟩ := hConvBetween (-(η_ray / 2)) (η_ray / 2) (by linarith [hEtaBounds.1])
          rw [← hp2_eq] at hp2_lo hp2_hi
          have hOut : ¬ (|p.1| < R ∧ |p.2| < R) := by
            rintro ⟨hx, _⟩; rw [hp1, abs_of_pos hR] at hx; linarith
          refine Or.inr (Or.inr ⟨hOut, hNotVertBox hOut ?_, Or.inl ⟨rfl, hp1, hp2_lo, hp2_hi⟩⟩)
          intro b hpb; fin_cases b <;> simp only [evalBoxVert, Prod.ext_iff] at hpb <;>
            linarith [hR, hEtaBounds.1, hEtaBounds.2]
        · 
          change p.1 = w₁ * R + w₂ * R at hp1_eq
          change p.2 = w₁ * (η_ray / 2) + w₂ * R at hp2_eq
          have hp1 : p.1 = R := hp1_eq.trans (hConvConst R)
          obtain ⟨hp2_lo, hp2_hi⟩ := hConvBetween (η_ray / 2) R hEtaBounds.2
          rw [← hp2_eq] at hp2_lo hp2_hi
          have hOut : ¬ (|p.1| < R ∧ |p.2| < R) := by
            rintro ⟨hx, _⟩; rw [hp1, abs_of_pos hR] at hx; linarith
          refine Or.inr (Or.inr ⟨hOut, hNotVertBox hOut ?_,
            Or.inr (Or.inl ⟨rfl, hp1, hp2_lo, hp2_hi⟩)⟩)
          intro b hpb; fin_cases b <;> simp only [evalBoxVert, Prod.ext_iff] at hpb <;>
            linarith [hR, hEtaBounds.1, hEtaBounds.2]
        · 
          change p.1 = w₁ * R + w₂ * (-R) at hp1_eq
          change p.2 = w₁ * R + w₂ * R at hp2_eq
          obtain ⟨hp1_lo, hp1_hi⟩ := hConvBetweenRev R (-R) (by linarith [hR])
          rw [← hp1_eq] at hp1_lo hp1_hi
          have hp2 : p.2 = R := hp2_eq.trans (hConvConst R)
          have hOut : ¬ (|p.1| < R ∧ |p.2| < R) := by
            rintro ⟨_, hy⟩; rw [hp2, abs_of_pos hR] at hy; linarith
          refine Or.inr (Or.inr ⟨hOut, hNotVertBox hOut ?_,
            Or.inr (Or.inr (Or.inl ⟨rfl, hp1_lo, hp1_hi, hp2⟩))⟩)
          intro b hpb; fin_cases b <;> simp only [evalBoxVert, Prod.ext_iff] at hpb <;>
            linarith [hR, hEtaBounds.1, hEtaBounds.2]
        · 
          change p.1 = w₁ * (-R) + w₂ * (-R) at hp1_eq
          change p.2 = w₁ * R + w₂ * (-R) at hp2_eq
          have hp1 : p.1 = -R := hp1_eq.trans (hConvConst (-R))
          obtain ⟨hp2_lo, hp2_hi⟩ := hConvBetweenRev R (-R) (by linarith [hR])
          rw [← hp2_eq] at hp2_lo hp2_hi
          have hOut : ¬ (|p.1| < R ∧ |p.2| < R) := by
            rintro ⟨hx, _⟩; rw [hp1, abs_neg, abs_of_pos hR] at hx; linarith
          refine Or.inr (Or.inr ⟨hOut, hNotVertBox hOut ?_,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hp1, hp2_lo, hp2_hi⟩)))⟩)
          intro b hpb; fin_cases b <;> simp only [evalBoxVert, Prod.ext_iff] at hpb <;>
            linarith [hR, hEtaBounds.1, hEtaBounds.2]
        · 
          change p.1 = w₁ * (-R) + w₂ * R at hp1_eq
          change p.2 = w₁ * (-R) + w₂ * (-R) at hp2_eq
          obtain ⟨hp1_lo, hp1_hi⟩ := hConvBetween (-R) R (by linarith [hR])
          rw [← hp1_eq] at hp1_lo hp1_hi
          have hp2 : p.2 = -R := hp2_eq.trans (hConvConst (-R))
          have hOut : ¬ (|p.1| < R ∧ |p.2| < R) := by
            rintro ⟨_, hy⟩; rw [hp2, abs_neg, abs_of_pos hR] at hy; linarith
          refine Or.inr (Or.inr ⟨hOut, hNotVertBox hOut ?_,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hp1_lo, hp1_hi, hp2⟩))))⟩)
          intro b hpb; fin_cases b <;> simp only [evalBoxVert, Prod.ext_iff] at hpb <;>
            linarith [hR, hEtaBounds.1, hEtaBounds.2]
        · 
          change p.1 = w₁ * R + w₂ * R at hp1_eq
          change p.2 = w₁ * (-R) + w₂ * -(η_ray / 2) at hp2_eq
          have hp1 : p.1 = R := hp1_eq.trans (hConvConst R)
          obtain ⟨hp2_lo, hp2_hi⟩ := hConvBetween (-R) (-(η_ray / 2)) (by linarith [hEtaBounds.2])
          rw [← hp2_eq] at hp2_lo hp2_hi
          have hOut : ¬ (|p.1| < R ∧ |p.2| < R) := by
            rintro ⟨hx, _⟩; rw [hp1, abs_of_pos hR] at hx; linarith
          refine Or.inr (Or.inr ⟨hOut, hNotVertBox hOut ?_,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hp1, hp2_lo, hp2_hi⟩))))⟩)
          intro b hpb; fin_cases b <;> simp only [evalBoxVert, Prod.ext_iff] at hpb <;>
            linarith [hR, hEtaBounds.1, hEtaBounds.2]
    intro e₁ he₁ p hp₁
    obtain ⟨hK₁, hC₁⟩ := hClassify e₁ he₁ p hp₁
    have he₁_split : e₁ ∈ picSkelKnotEdgeIDs tc ∨ e₁ ∈ picSkelCollarEdgeIDs tc :=
      List.mem_append.mp he₁
    refine ⟨?_, ?_⟩
    · rcases he₁_split with heK₁ | heC₁
      · exact (hK₁ heK₁).2.2.2.1
      · rcases hC₁ heC₁ with ⟨_, _, _, _, _, hV⟩ | ⟨_, _, _, _, _, hV⟩ | ⟨_, hV, _⟩ <;> exact hV
    · intro e₂ he₂ hp₂
      obtain ⟨hK₂, hC₂⟩ := hClassify e₂ he₂ p hp₂
      rcases he₁_split with heK₁ | heC₁
      · obtain ⟨hpx1, hpy1, hp_in1, _, a₁, i₁, s₁, ha1_1, ha1_110, hi1_v, hi1_p, he₁_eq, hs₁_seg, hs₁_arc, hps₁⟩ :=
          hK₁ heK₁
        rcases List.mem_append.mp he₂ with heK₂ | heC₂
        · obtain ⟨_, _, _, _, a₂, i₂, s₂, ha2_1, ha2_110, hi2_v, hi2_p, he₂_eq, hs₂_seg, hs₂_arc, hps₂⟩ :=
            hK₂ heK₂
          obtain ⟨ha_eq, hs_eq⟩ := hOpenArcInj a₁ a₂ s₁ s₂ ha1_1 ha1_110 ha2_1 ha2_110
            hs₁_arc hs₂_arc (hps₁.symm.trans hps₂)
          subst ha_eq
          let pts₁ := picArcParamList P τ k_ray η_ray tc a₁
          obtain ⟨_, _, _, hPtsCells, _⟩ := hArcCore a₁ ha1_1 ha1_110
          have hMono := hListStrictMono pts₁ (fun idx hidx => (hPtsCells idx hidx).1)
          have hi_eq : i₁ = i₂ := by
            by_contra hine
            rcases lt_or_gt_of_ne hine with hlt | hgt
            · have hle : pts₁[i₁ + 1]'hi1_p ≤ pts₁[i₂]'(Nat.lt_of_succ_lt hi2_p) := by
                rcases lt_or_eq_of_le (show i₁ + 1 ≤ i₂ by omega) with hlt' | heq'
                · exact le_of_lt (hMono (i₁ + 1) i₂ hi1_p (Nat.lt_of_succ_lt hi2_p) hlt')
                · exact le_of_eq (by congr 1)
              linarith [hs₁_seg.2, hs₂_seg.1]
            · have hle : pts₁[i₂ + 1]'hi2_p ≤ pts₁[i₁]'(Nat.lt_of_succ_lt hi1_p) := by
                rcases lt_or_eq_of_le (show i₂ + 1 ≤ i₁ by omega) with hlt' | heq'
                · exact le_of_lt (hMono (i₂ + 1) i₁ hi2_p (Nat.lt_of_succ_lt hi1_p) hlt')
                · exact le_of_eq (by congr 1)
              linarith [hs₂_seg.2, hs₁_seg.1]
          subst hi_eq
          exact he₁_eq.trans he₂_eq.symm
        · rcases hC₂ heC₂ with ⟨_, _, _, hnot, _, _⟩ | ⟨_, _, _, hnot, _, _⟩ | ⟨hOut, _, _⟩
          · exact False.elim (hnot hp_in1)
          · exact False.elim (hnot hp_in1)
          · exact False.elim (hOut ⟨hpx1, hpy1⟩)
      · rcases List.mem_append.mp he₂ with heK₂ | heC₂
        · obtain ⟨hpx2, hpy2, hp_in2, _⟩ := hK₂ heK₂
          rcases hC₁ heC₁ with ⟨_, _, _, hnot, _, _⟩ | ⟨_, _, _, hnot, _, _⟩ | ⟨hOut, _, _⟩
          · exact False.elim (hnot hp_in2)
          · exact False.elim (hnot hp_in2)
          · exact False.elim (hOut ⟨hpx2, hpy2⟩)
        · rcases hC₁ heC₁ with
            ⟨rfl, hx1, hy1, _, hp2_1, _⟩ |
            ⟨rfl, hx1, hy1, _, hp2_1, _⟩ |
            ⟨hOut1, _, hB1⟩ <;>
          rcases hC₂ heC₂ with
            ⟨rfl, hx2, hy2, _, hp2_2, _⟩ |
            ⟨rfl, hx2, hy2, _, hp2_2, _⟩ |
            ⟨hOut2, _, hB2⟩
          · rfl
          · linarith [hEtaBounds.1]
          · exact False.elim (hOut2 ⟨hx1, hy1⟩)
          · linarith [hEtaBounds.1]
          · rfl
          · exact False.elim (hOut2 ⟨hx1, hy1⟩)
          · exact False.elim (hOut1 ⟨hx2, hy2⟩)
          · exact False.elim (hOut1 ⟨hx2, hy2⟩)
          · rcases hB1 with ⟨rfl, c1a, c1b, c1c⟩ | ⟨rfl, c1a, c1b, c1c⟩ | ⟨rfl, c1a, c1b, c1c⟩ |
                            ⟨rfl, c1a, c1b, c1c⟩ | ⟨rfl, c1a, c1b, c1c⟩ | ⟨rfl, c1a, c1b, c1c⟩ <;>
            rcases hB2 with ⟨rfl, c2a, c2b, c2c⟩ | ⟨rfl, c2a, c2b, c2c⟩ | ⟨rfl, c2a, c2b, c2c⟩ |
                            ⟨rfl, c2a, c2b, c2c⟩ | ⟨rfl, c2a, c2b, c2c⟩ | ⟨rfl, c2a, c2b, c2c⟩ <;>
            first | rfl | linarith [hR, hEtaBounds.1, hEtaBounds.2]
  have hOpenSkel : ∀ k₁ k₂ : Fin (picSkelEdgeIDs tc).length,
      let e₁ := (picSkelEdgeIDs tc)[k₁.val]'k₁.isLt
      let e₂ := (picSkelEdgeIDs tc)[k₂.val]'k₂.isLt
      let ev := picEvalSkelVert P τ k_ray η_ray R tc
      ∀ p ∈ openSegment ℝ (ev e₁.1) (ev e₁.2),
        p ∉ ({ev e₂.1, ev e₂.2} : Set (ℝ × ℝ)) ∧
        (p ∈ openSegment ℝ (ev e₂.1) (ev e₂.2) → k₁ = k₂) := by
    intro k₁ k₂
    dsimp only
    intro p hp
    let e₁ := (picSkelEdgeIDs tc)[k₁.val]'k₁.isLt
    let e₂ := (picSkelEdgeIDs tc)[k₂.val]'k₂.isLt
    have he₁_mem : e₁ ∈ picSkelEdgeIDs tc := List.getElem_mem k₁.isLt
    have he₂_mem : e₂ ∈ picSkelEdgeIDs tc := List.getElem_mem k₂.isLt
    obtain ⟨hVal2a, hVal2b, _⟩ := hComb.1 e₂ he₂_mem
    obtain ⟨hNotEnd, hUniqueEdge⟩ := hOpenEdgeProps e₁ he₁_mem p hp
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hNotEnd e₂.1 hVal2a, hNotEnd e₂.2 hVal2b⟩
    · intro hp₂
      exact hComb.2.1 k₁ k₂ (Or.inl (hUniqueEdge e₂ he₂_mem hp₂))
  
  
  
  have hSimpFaces : ∀ f : Fin 58,
      IsSimplePoly2D (picSingleFacePoly2D P τ k_ray η_ray R tc f) := by
    intro f
    unfold picSingleFacePoly2D
    obtain ⟨hM3, hNodupL, hValidL, hEdgesL⟩ := hComb.2.2.1 f
    set L := picPolyVertIDs tc f
    set M := L.length
    set Q := L.map ev
    have hM_pos : 0 < M := by omega
    have hQLen : Q.length = M := List.length_map _
    have hQ_pos : 0 < Q.length := by rw [hQLen]; exact hM_pos
    have hNodupQ : Q.Nodup :=
      hNodupL.map_on (fun u hu v hv heq => hInjVert u v (hValidL u hu) (hValidL v hv) heq)
    
    have hMod1Ne : ∀ a : ℕ, a < M → a ≠ (a + 1) % M := by
      intro a ha
      by_cases hlt : a + 1 < M
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have heq : a + 1 = M := by omega
        rw [heq, Nat.mod_self]; omega
    have hMod2Eq : ∀ a : ℕ, a < M → ((a + 1) % M + 1) % M = (a + 2) % M := by
      intro a ha
      by_cases hlt : a + 1 < M
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : a + 1 = M := by omega
        have ha2 : a + 2 = 1 + M := by omega
        rw [heq, Nat.mod_self, zero_add, ha2, Nat.add_mod_right]
    have hMod2Ne : ∀ a : ℕ, a < M → a ≠ (a + 2) % M := by
      intro a ha
      by_cases hlt : a + 2 < M
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have ha2 : a + 2 = (a + 2 - M) + M := by omega
        have hlt' : a + 2 - M < M := by omega
        rw [ha2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
        omega
    have hMod1Inj : ∀ a b : ℕ, a < M → b < M → (a + 1) % M = (b + 1) % M → a = b := by
      intro a b ha hb hmod
      by_cases ha1 : a + 1 < M <;> by_cases hb1 : b + 1 < M
      · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hmod; omega
      · have hbe : b + 1 = M := by omega
        rw [Nat.mod_eq_of_lt ha1, hbe, Nat.mod_self] at hmod; omega
      · have hae : a + 1 = M := by omega
        rw [hae, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hmod; omega
      · omega
    
    have hTwoEdges : ∀ (a b : ℕ) (ha : a < M) (hb : b < M),
        let a1 := (a + 1) % M
        let b1 := (b + 1) % M
        have ha1 : a1 < M := Nat.mod_lt _ hM_pos
        have hb1 : b1 < M := Nat.mod_lt _ hM_pos
        ¬ (a = b ∧ a1 = b1) →
        ¬ (a = b1 ∧ a1 = b) →
        ∀ p ∈ segment ℝ (Q[a]'(hQLen ▸ ha)) (Q[a1]'(hQLen ▸ ha1)) ∩
              segment ℝ (Q[b]'(hQLen ▸ hb)) (Q[b1]'(hQLen ▸ hb1)),
          p ∈ ({Q[a]'(hQLen ▸ ha), Q[a1]'(hQLen ▸ ha1)} : Set (ℝ × ℝ)) ∧
          p ∈ ({Q[b]'(hQLen ▸ hb), Q[b1]'(hQLen ▸ hb1)} : Set (ℝ × ℝ)) := by
      intro a b ha hb
      dsimp only
      intro hNotSame hNotFlip p ⟨hpa, hpb⟩
      let a1 := (a + 1) % M
      let b1 := (b + 1) % M
      have ha1 : a1 < M := Nat.mod_lt _ hM_pos
      have hb1 : b1 < M := Nat.mod_lt _ hM_pos
      have hEdgeIdx : ∀ (c : ℕ) (hc : c < M),
          let c1 := (c + 1) % M
          have hc1 : c1 < M := Nat.mod_lt _ hM_pos
          ∃ k : Fin (picSkelEdgeIDs tc).length,
            let ek := (picSkelEdgeIDs tc)[k.val]'k.isLt
            (ek = (L[c]'hc, L[c1]'hc1) ∨ ek = (L[c1]'hc1, L[c]'hc)) ∧
            openSegment ℝ (ev ek.1) (ev ek.2) =
              openSegment ℝ (Q[c]'(hQLen ▸ hc)) (Q[c1]'(hQLen ▸ hc1)) ∧
            ({ev ek.1, ev ek.2} : Set (ℝ × ℝ)) =
              {Q[c]'(hQLen ▸ hc), Q[c1]'(hQLen ▸ hc1)} := by
        intro c hc
        dsimp only
        let c1 := (c + 1) % M
        have hc1 : c1 < M := Nat.mod_lt _ hM_pos
        have hQc : Q[c]'(hQLen ▸ hc) = ev (L[c]'hc) := by simp [Q]
        have hQc1 : Q[c1]'(hQLen ▸ hc1) = ev (L[c1]'hc1) := by simp [Q]
        rcases hEdgesL ⟨c, hc⟩ with h_fwd | h_rev
        · rcases List.mem_iff_getElem.mp h_fwd with ⟨idx, hidx, hget⟩
          refine ⟨⟨idx, hidx⟩, Or.inl hget, ?_, ?_⟩
          · dsimp only; rw [hget, hQc, hQc1]
          · dsimp only; rw [hget, hQc, hQc1]
        · rcases List.mem_iff_getElem.mp h_rev with ⟨idx, hidx, hget⟩
          refine ⟨⟨idx, hidx⟩, Or.inr hget, ?_, ?_⟩
          · dsimp only; rw [hget, hQc, hQc1, openSegment_symm]
          · dsimp only; rw [hget, hQc, hQc1, Set.pair_comm]
      obtain ⟨ka, hka_eq, hka_open, hka_end⟩ := hEdgeIdx a ha
      obtain ⟨kb, hkb_eq, hkb_open, hkb_end⟩ := hEdgeIdx b hb
      have hkab_ne : ka ≠ kb := by
        intro heq
        have hek_eq : (picSkelEdgeIDs tc)[ka.val]'ka.isLt =
            (picSkelEdgeIDs tc)[kb.val]'kb.isLt := by simp [heq]
        rcases hka_eq with h1 | h1 <;> rcases hkb_eq with h2 | h2 <;>
          rw [h1, h2] at hek_eq <;> rcases Prod.mk.inj hek_eq with ⟨hu, hv⟩
        · exact hNotSame ⟨(hNodupL.getElem_inj_iff).mp hu, (hNodupL.getElem_inj_iff).mp hv⟩
        · exact hNotFlip ⟨(hNodupL.getElem_inj_iff).mp hu, (hNodupL.getElem_inj_iff).mp hv⟩
        · exact hNotFlip ⟨(hNodupL.getElem_inj_iff).mp hv, (hNodupL.getElem_inj_iff).mp hu⟩
        · exact hNotSame ⟨(hNodupL.getElem_inj_iff).mp hv, (hNodupL.getElem_inj_iff).mp hu⟩
      rw [← insert_endpoints_openSegment ℝ] at hpa hpb
      have hNotOpenA : p ∉ openSegment ℝ (Q[a]'(hQLen ▸ ha)) (Q[a1]'(hQLen ▸ ha1)) := by
        intro hp_open
        rw [← hka_open] at hp_open
        obtain ⟨hNotEndB, hSame⟩ := hOpenSkel ka kb p hp_open
        rw [hkb_end] at hNotEndB
        rw [hkb_open] at hSame
        rcases hpb with rfl | rfl | hp_openB
        · exact hNotEndB (Or.inl rfl)
        · exact hNotEndB (Or.inr rfl)
        · exact hkab_ne (hSame hp_openB)
      have hNotOpenB : p ∉ openSegment ℝ (Q[b]'(hQLen ▸ hb)) (Q[b1]'(hQLen ▸ hb1)) := by
        intro hp_open
        rw [← hkb_open] at hp_open
        obtain ⟨hNotEndA, hSame⟩ := hOpenSkel kb ka p hp_open
        rw [hka_end] at hNotEndA
        rw [hka_open] at hSame
        rcases hpa with rfl | rfl | hp_openA
        · exact hNotEndA (Or.inl rfl)
        · exact hNotEndA (Or.inr rfl)
        · exact hkab_ne (hSame hp_openA).symm
      refine ⟨?_, ?_⟩
      · rcases hpa with rfl | rfl | hp_openA
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hNotOpenA hp_openA)
      · rcases hpb with rfl | rfl | hp_openB
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hNotOpenB hp_openB)
    
    refine ⟨by rw [hQLen]; exact hM3, ?_, ?_, ?_⟩
    · intro i heq
      have hiM : i.val < M := hQLen ▸ i.isLt
      have hidx := (hNodupQ.getElem_inj_iff).mp heq
      have hidx' : i.val = (i.val + 1) % M := by simpa only [hQLen] using hidx
      exact hMod1Ne i.val hiM hidx'
    · intro i p hp
      have hiM : i.val < M := hQLen ▸ i.isLt
      let i1 := (i.val + 1) % M
      have hi1M : i1 < M := Nat.mod_lt _ hM_pos
      have hi2M : (i1 + 1) % M < Q.length := by rw [hQLen]; exact Nat.mod_lt (i1 + 1) hM_pos
      have hi2_eq : (i1 + 1) % M = (i.val + 2) % M := hMod2Eq i.val hiM
      simp only [hQLen] at hp ⊢
      have hp' : p ∈ segment ℝ (Q[i.val]'i.isLt) (Q[i1]'(hQLen ▸ hi1M)) ∩
          segment ℝ (Q[i1]'(hQLen ▸ hi1M)) (Q[(i1 + 1) % M]'hi2M) := by
        simpa only [i1, hi2_eq] using hp
      obtain ⟨hEnd1, hEnd2⟩ := hTwoEdges i.val i1 hiM hi1M
        (fun ⟨heq, _⟩ => hMod1Ne i.val hiM heq)
        (fun ⟨heq, _⟩ => hMod2Ne i.val hiM (heq.trans hi2_eq))
        p hp'
      rw [Set.mem_singleton_iff]
      rcases hEnd1 with hpi | hpi1
      · rcases hEnd2 with hpi1' | hpi2
        · exact hpi1'
        · exfalso
          have hQi_eq : Q[i.val]'i.isLt = Q[(i1 + 1) % M]'hi2M :=
            hpi.symm.trans hpi2
          have hidx := (hNodupQ.getElem_inj_iff).mp hQi_eq
          exact hMod2Ne i.val hiM (hidx.trans hi2_eq)
      · exact hpi1
    · intro i j hij hi1j hj1i
      rw [Set.disjoint_left]
      intro p hpi hpj
      have hiM : i.val < M := hQLen ▸ i.isLt
      have hjM : j.val < M := hQLen ▸ j.isLt
      simp only [hQLen] at hi1j hj1i hpi hpj
      obtain ⟨hEnd1, hEnd2⟩ := hTwoEdges i.val j.val hiM hjM
        (fun ⟨h, _⟩ => hij h)
        (fun ⟨h, _⟩ => hj1i h.symm)
        p ⟨hpi, hpj⟩
      rcases hEnd1 with hp_i | hp_i1 <;> rcases hEnd2 with hp_j | hp_j1
      · exact hij ((hNodupQ.getElem_inj_iff).mp (hp_i.symm.trans hp_j))
      · exact hj1i ((hNodupQ.getElem_inj_iff).mp (hp_i.symm.trans hp_j1)).symm
      · exact hi1j ((hNodupQ.getElem_inj_iff).mp (hp_i1.symm.trans hp_j))
      · exact hij (hMod1Inj i.val j.val hiM hjM
          ((hNodupQ.getElem_inj_iff).mp (hp_i1.symm.trans hp_j1)))
  exact ⟨hEtaBounds, hImgUnion, hLenZ, hLenK, hKnotAlign, hSqVert, hInjVert,
    hOpenSkel, hArcSpec, hSimpFaces⟩


theorem piccirillo_face_and_witness_combinatorics (tc : PicTargetCounts)
    (hPos : PicValidPosTarget tc) :
    (∀ (h : Fin 57) (ev : PicSkelVert → ℝ × ℝ),
      (∀ p ∈ picFacePorts h,
        let a := (diagramAllArcsFlat piccirilloDiagram).getD p 0
        1 ≤ a ∧ a ≤ 110 ∧
        (picArcStartCrossing a).val ∈ (picFacePorts h).map (· / 4) ∧
        (picArcEndCrossing a).val ∈ (picFacePorts h).map (· / 4)) ∧
      polyEdgeSet2D ((picRawFaceVertIDs tc h).map ev) =
        ⋃ p ∈ picFacePorts h,
          ⋃ uv ∈ chainAdjPairs (picArcVertIDs tc ((diagramAllArcsFlat piccirilloDiagram).getD p 0)),
            segment ℝ (ev uv.1) (ev uv.2)) ∧
    (∃ i : Fin (picPolyVertIDs tc ⟨0, by decide⟩).length,
      (picPolyVertIDs tc ⟨0, by decide⟩)[i.val]'i.isLt = PicSkelVert.arcInt 73 (picArc73QbIdx tc) ∧
      (picPolyVertIDs tc ⟨0, by decide⟩)[(i.val + 1) % (picPolyVertIDs tc ⟨0, by decide⟩).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        PicSkelVert.arcInt 73 (picArc73QaIdx tc)) ∧
    (∃ i : Fin (picPolyVertIDs tc ⟨56, by decide⟩).length,
      (picPolyVertIDs tc ⟨56, by decide⟩)[i.val]'i.isLt = PicSkelVert.box ⟨5, by decide⟩ ∧
      (picPolyVertIDs tc ⟨56, by decide⟩)[(i.val + 1) % (picPolyVertIDs tc ⟨56, by decide⟩).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        PicSkelVert.box ⟨0, by decide⟩) ∧
    (∃ i : Fin (picPolyVertIDs tc ⟨57, by decide⟩).length,
      (picPolyVertIDs tc ⟨57, by decide⟩)[i.val]'i.isLt = PicSkelVert.box ⟨0, by decide⟩ ∧
      (picPolyVertIDs tc ⟨57, by decide⟩)[(i.val + 1) % (picPolyVertIDs tc ⟨57, by decide⟩).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        PicSkelVert.box ⟨1, by decide⟩) ∧
    (∀ h : Fin 57, 2 ≤ h.val →
      let L := (picRawFaceVertIDs tc h).length
      let faceArcs := (picFacePorts h).map (fun p => (diagramAllArcsFlat piccirilloDiagram).getD p 0)
      let faceVerts := (picFacePorts h).map (· / 4)
      let qs := picWitnessPorts h
      73 ∉ faceArcs ∧
      1 ≤ qs.length ∧
      (∀ q ∈ qs, q < 220 ∧ (diagramAllArcsFlat piccirilloDiagram).getD q 0 ∉ faceArcs) ∧
      (∀ hq0 : 0 < qs.length, qs[0]'hq0 = 90 ∨ qs[0]'hq0 = 143) ∧
      (∀ k : ℕ, ∀ hk1 : k + 1 < qs.length,
        let qk := qs[k]'(Nat.lt_of_succ_lt hk1)
        let qk1 := qs[k + 1]'hk1
        (qk / 4) ∉ faceVerts ∧ (picPortOtherCrossing qk1).val = qk / 4) ∧
      ∃ (r : Fin 55) (j_out j_in : ℕ),
        j_out < 4 ∧ j_in < 4 ∧
        (j_in = (j_out + 2) % 4 ∨ j_in = (j_out + 3) % 4) ∧
        (∀ hql : qs.length - 1 < qs.length, qs[qs.length - 1]'hql = 4 * r.val + j_in) ∧
        (∀ (h0 : 0 < L) (h1 : 1 < L) (hL : L - 1 < L),
          (picRawFaceVertIDs tc h)[0]'h0 = PicSkelVert.crossing r ∧
          (picRawFaceVertIDs tc h)[1]'h1 = picPortStepVert tc (4 * r.val + j_out) ∧
          (picRawFaceVertIDs tc h)[L - 1]'hL = picPortStepVert tc (4 * r.val + (j_out + 1) % 4))) :=
by
  rcases hPos with ⟨hPos1, hPos2, _⟩
  let cycAdjPairs : ∀ {α : Type}, List α → List (α × α) := fun W =>
    (List.finRange W.length).map (fun i =>
      (W[i.val]'i.isLt,
       W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
  have hGetCongr : ∀ {α : Type} (W : List α) {i j : ℕ} (hi : i < W.length) (hj : j < W.length),
      i = j → W[i]'hi = W[j]'hj := by
    rintro _ _ _ _ _ _ rfl; rfl
  have hListCongr : ∀ {α : Type} {L₁ L₂ : List α} (h : L₁ = L₂) {i : ℕ}
      (h₁ : i < L₁.length) (h₂ : i < L₂.length), L₁[i]'h₁ = L₂[i]'h₂ := by
    rintro _ _ _ rfl _ _ _; rfl
  have hChainNil : ∀ {α : Type}, chainAdjPairs ([] : List α) = [] := fun {_} => rfl
  have hChainSing : ∀ {α : Type} (a : α), chainAdjPairs [a] = [] := fun _ => rfl
  have hChainCons2 : ∀ {α : Type} (a b : α) (xs : List α),
      chainAdjPairs (a :: b :: xs) = (a, b) :: chainAdjPairs (b :: xs) := by
    intro α a b xs
    unfold chainAdjPairs
    have hl1 : (a :: b :: xs).length - 1 = xs.length + 1 := rfl
    have hl2 : (b :: xs).length - 1 = xs.length := rfl
    rw [hl1, hl2, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simp
  have hChainSplice : ∀ {α : Type} (L₁ L₂ : List α) (x : α),
      chainAdjPairs (L₁ ++ x :: L₂) = chainAdjPairs (L₁ ++ [x]) ++ chainAdjPairs (x :: L₂) := by
    intro α L₁
    induction L₁ with
    | nil =>
      intro L₂ x
      simp [hChainSing]
    | cons a rest ih =>
      intro L₂ x
      cases rest with
      | nil =>
        simp [hChainCons2, hChainSing]
      | cons b rest' =>
        change chainAdjPairs (a :: b :: (rest' ++ x :: L₂)) =
          chainAdjPairs (a :: b :: (rest' ++ [x])) ++ chainAdjPairs (x :: L₂)
        rw [hChainCons2, hChainCons2, List.cons_append]
        congr 1
        exact ih L₂ x
  have hChainRev : ∀ {α : Type} (L : List α),
      chainAdjPairs L.reverse = ((chainAdjPairs L).reverse).map Prod.swap := by
    intro α L
    induction L with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b rest' =>
        have hrev1 : (a :: b :: rest').reverse = rest'.reverse ++ (b :: [a]) := by
          simp [List.reverse_cons, List.append_assoc]
        have hrev2 : rest'.reverse ++ [b] = (b :: rest').reverse := by
          simp [List.reverse_cons]
        rw [hrev1, hChainSplice rest'.reverse [a] b, hrev2, hChainCons2 b a [], hChainSing]
        rw [ih, hChainCons2 a b rest', List.reverse_cons, List.map_append]
        rfl
  have hChainLen : ∀ {α : Type} (W : List α), (chainAdjPairs W).length = W.length - 1 := by
    intro α W
    induction W with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b rest' =>
        rw [hChainCons2, List.length_cons, ih]
        rfl
  have hChainGet : ∀ {α : Type} (W : List α) (i : ℕ) (hi : i < (chainAdjPairs W).length),
      (chainAdjPairs W)[i]'hi =
        (W[i]'(by rw [hChainLen] at hi; omega),
         W[i + 1]'(by rw [hChainLen] at hi; omega)) := by
    intro α W
    induction W with
    | nil =>
      intro i hi
      simp [hChainNil] at hi
    | cons a rest ih =>
      intro i hi
      cases rest with
      | nil =>
        simp [hChainSing] at hi
      | cons b rest' =>
        cases i with
        | zero =>
          rw [hListCongr (hChainCons2 a b rest') hi (by simp)]
          simp
        | succ k =>
          have hk : k < (chainAdjPairs (b :: rest')).length := by
            rw [hChainCons2, List.length_cons] at hi
            omega
          have hstep : (chainAdjPairs (a :: b :: rest'))[k + 1]'hi =
              (chainAdjPairs (b :: rest'))[k]'hk := by
            rw [hListCongr (hChainCons2 a b rest') hi (by simp [hk])]
            simp
          rw [hstep, ih k hk]
          simp
  have hCycCons : ∀ {α : Type} (x : α) (xs : List α),
      cycAdjPairs (x :: xs) = chainAdjPairs ((x :: xs) ++ [x]) := by
    intro α x xs
    apply List.ext_getElem
    · simp [cycAdjPairs, hChainLen]
    · intro i hi₁ hi₂
      have hi_len : i < (x :: xs).length := by
        simpa only [cycAdjPairs, List.length_map, List.length_finRange] using hi₁
      have h_lhs : (cycAdjPairs (x :: xs))[i]'hi₁ =
          ((x :: xs)[i]'hi_len,
           (x :: xs)[(i + 1) % (x :: xs).length]'(Nat.mod_lt _ (by simp))) := by
        simp [cycAdjPairs]
      rw [h_lhs, hChainGet ((x :: xs) ++ [x]) i hi₂]
      refine Prod.ext ?_ ?_
      · simp only [List.getElem_append_left hi_len]
      · dsimp only
        by_cases hlt : i + 1 < (x :: xs).length
        · have hmod : (i + 1) % (x :: xs).length = i + 1 := Nat.mod_eq_of_lt hlt
          rw [hGetCongr (x :: xs) _ hlt hmod, List.getElem_append_left hlt]
        · have heq : i + 1 = (x :: xs).length := by omega
          have hmod : (i + 1) % (x :: xs).length = 0 := by rw [heq, Nat.mod_self]
          have h0 : 0 < (x :: xs).length := by simp
          rw [hGetCongr (x :: xs) _ h0 hmod,
              List.getElem_append_right (by omega)]
          simp [heq]
  have hPolyEdgeCyc : ∀ (W : List PicSkelVert) (ev : PicSkelVert → ℝ × ℝ),
      polyEdgeSet2D (W.map ev) =
        ⋃ uv ∈ cycAdjPairs W, segment ℝ (ev uv.1) (ev uv.2) := by
    intro W ev
    have hlen : (W.map ev).length = W.length := List.length_map _
    ext z
    simp only [polyEdgeSet2D, cycAdjPairs, Set.mem_iUnion, exists_prop,
      List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hz⟩
      let iW : Fin W.length := ⟨i.val, hlen ▸ i.isLt⟩
      refine ⟨(W[iW.val]'iW.isLt, W[(iW.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iW.isLt))),
        ⟨iW, rfl⟩, ?_⟩
      have h1 : (W.map ev)[i.val]'i.isLt = ev (W[iW.val]'iW.isLt) := by
        simp [iW]
      have h2 : (W.map ev)[(i.val + 1) % (W.map ev).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          ev (W[(iW.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iW.isLt))) := by
        simp [iW, hlen]
      simpa only [h1, h2] using hz
    · rintro ⟨_, ⟨iW, rfl⟩, hz⟩
      let iM : Fin (W.map ev).length := ⟨iW.val, hlen.symm ▸ iW.isLt⟩
      refine ⟨iM, ?_⟩
      have h1 : (W.map ev)[iM.val]'iM.isLt = ev (W[iW.val]'iW.isLt) := by
        simp [iM]
      have h2 : (W.map ev)[(iM.val + 1) % (W.map ev).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iM.isLt)) =
          ev (W[(iW.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iW.isLt))) := by
        simp [iM, hlen]
      simpa only [h1, h2] using hz
  have hPortAudit :
      (List.range 55).all (fun r =>
        (List.range 4).all (fun j =>
          decide (1 ≤ (diagramAllArcsFlat piccirilloDiagram).getD (4 * r + j) 0 ∧
            (diagramAllArcsFlat piccirilloDiagram).getD (4 * r + j) 0 ≤ 110 ∧
            (if refPortIn piccirilloDiagram (4 * r + j) then
              (picArcEndCrossing ((diagramAllArcsFlat piccirilloDiagram).getD (4 * r + j) 0)).val
             else
              (picArcStartCrossing ((diagramAllArcsFlat piccirilloDiagram).getD (4 * r + j) 0)).val) = r))) = true := by
    decide
  have hFaceAudit :
      (List.finRange 57).all (fun h =>
        decide (picFacePorts h ≠ []) &&
        (picFacePorts h).all (fun p =>
          decide (p < 220 ∧
            1 ≤ (diagramAllArcsFlat piccirilloDiagram).getD p 0 ∧
            (diagramAllArcsFlat piccirilloDiagram).getD p 0 ≤ 110 ∧
            (picArcStartCrossing ((diagramAllArcsFlat piccirilloDiagram).getD p 0)).val ∈
              (picFacePorts h).map (· / 4) ∧
            (picArcEndCrossing ((diagramAllArcsFlat piccirilloDiagram).getD p 0)).val ∈
              (picFacePorts h).map (· / 4))) &&
        (chainAdjPairs (picFacePorts h ++ [(picFacePorts h).getD 0 0])).all
          (fun pq => decide ((picPortOtherCrossing pq.1).val = pq.2 / 4))) = true := by
    decide
  have hWitAudit :
      (List.finRange 57).all (fun h =>
        decide (h.val < 2) ||
        (let ps := picFacePorts h
         let faceArcs := ps.map (fun p => (diagramAllArcsFlat piccirilloDiagram).getD p 0)
         let faceVerts := ps.map (· / 4)
         let qs := picWitnessPorts h
         let p₀ := ps.getD 0 0
         let p_last := ps.getD (ps.length - 1) 0
         let r_val := p₀ / 4
         let j_out := p₀ % 4
         let j_in := (qs.getD (qs.length - 1) 0) % 4
         let p_arr := 4 * r_val + (j_out + 1) % 4
         decide (73 ∉ faceArcs ∧ 1 ≤ qs.length) &&
         qs.all (fun q =>
           decide (q < 220 ∧ (diagramAllArcsFlat piccirilloDiagram).getD q 0 ∉ faceArcs)) &&
         decide (qs.getD 0 0 = 90 ∨ qs.getD 0 0 = 143) &&
         (chainAdjPairs qs).all (fun pq =>
           decide ((pq.1 / 4) ∉ faceVerts ∧ (picPortOtherCrossing pq.2).val = pq.1 / 4)) &&
         decide (r_val < 55 ∧ j_out < 4 ∧ j_in < 4 ∧
           (j_in = (j_out + 2) % 4 ∨ j_in = (j_out + 3) % 4) ∧
           qs.getD (qs.length - 1) 0 = 4 * r_val + j_in ∧
           p₀ = 4 * r_val + j_out ∧
           (diagramAllArcsFlat piccirilloDiagram).getD p_arr 0 =
             (diagramAllArcsFlat piccirilloDiagram).getD p_last 0 ∧
           refPortIn piccirilloDiagram p_arr = !refPortIn piccirilloDiagram p_last))) = true := by
    decide
  let portArc : ℕ → ℕ := fun p => (diagramAllArcsFlat piccirilloDiagram).getD p 0
  let dirCh : ℕ → List PicSkelVert := fun p =>
    let ch := picArcVertIDs tc (portArc p)
    if refPortIn piccirilloDiagram p then ch.reverse else ch
  have hPortFacts : ∀ p : ℕ, p < 220 →
      1 ≤ portArc p ∧ portArc p ≤ 110 ∧
      (if refPortIn piccirilloDiagram p then (picArcEndCrossing (portArc p)).val
       else (picArcStartCrossing (portArc p)).val) = p / 4 := by
    intro p hp
    have hr : p / 4 < 55 := by omega
    have hj : p % 4 < 4 := by omega
    have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
    have h1 := (List.all_eq_true.mp hPortAudit) (p / 4) (List.mem_range.mpr hr)
    have h2 := (List.all_eq_true.mp h1) (p % 4) (List.mem_range.mpr hj)
    rw [hp_eq] at h2
    simpa only [decide_eq_true_eq, portArc] using h2
  have hDirChStruct : ∀ (p : ℕ) (hp : p < 220),
      ∃ mids : List PicSkelVert,
        dirCh p =
          (PicSkelVert.crossing ⟨p / 4, by omega⟩ :: mids) ++
            [PicSkelVert.crossing (picPortOtherCrossing p)] := by
    intro p hp
    obtain ⟨_, _, hCr⟩ := hPortFacts p hp
    let a := portArc p
    let mid := (List.range (picArcTotalSegs tc a - 1)).map (fun j => PicSkelVert.arcInt a (j + 1))
    have hch : picArcVertIDs tc a =
        (PicSkelVert.crossing (picArcStartCrossing a) :: mid) ++
          [PicSkelVert.crossing (picArcEndCrossing a)] := rfl
    by_cases href : refPortIn piccirilloDiagram p = true
    · refine ⟨mid.reverse, ?_⟩
      have hend : picArcEndCrossing a = ⟨p / 4, by omega⟩ := by
        ext
        simpa only [href, ↓reduceIte] using hCr
      have hoth : picPortOtherCrossing p = picArcStartCrossing a := by
        simp only [picPortOtherCrossing, href, ↓reduceIte, a, portArc]
      change (if refPortIn piccirilloDiagram p then (picArcVertIDs tc a).reverse else picArcVertIDs tc a) = _
      simp only [href, ↓reduceIte]
      rw [hch, hend, ← hoth]
      simp [List.reverse_append]
    · refine ⟨mid, ?_⟩
      have href_f : refPortIn piccirilloDiagram p = false :=
        Bool.eq_false_iff.mpr href
      have hstart : picArcStartCrossing a = ⟨p / 4, by omega⟩ := by
        ext
        simpa only [href_f, Bool.false_eq_true, ↓reduceIte] using hCr
      have hoth : picPortOtherCrossing p = picArcEndCrossing a := by
        simp only [picPortOtherCrossing, href_f, Bool.false_eq_true, ↓reduceIte, a, portArc]
      change (if refPortIn piccirilloDiagram p then (picArcVertIDs tc a).reverse else picArcVertIDs tc a) = _
      simp only [href_f, Bool.false_eq_true, ↓reduceIte]
      rw [hch, hstart, hoth]
  have hDirChLen : ∀ p : ℕ, p < 220 → 2 ≤ (dirCh p).length := by
    intro p hp
    obtain ⟨mids, hmids⟩ := hDirChStruct p hp
    rw [hmids]
    simp
  have hDirChGet0 : ∀ (p : ℕ) (hp : p < 220) (h0 : 0 < (dirCh p).length),
      (dirCh p)[0]'h0 = PicSkelVert.crossing ⟨p / 4, by omega⟩ := by
    intro p hp h0
    obtain ⟨mids, hmids⟩ := hDirChStruct p hp
    rw [hListCongr hmids h0 (by simp)]
    simp
  have hPortStepEq : ∀ (p : ℕ) (h1 : 1 < (dirCh p).length),
      picPortStepVert tc p = (dirCh p)[1]'h1 := by
    intro p h1
    exact List.getD_eq_getElem (dirCh p) (PicSkelVert.crossing ⟨0, by decide⟩) h1
  have hDirChRevPair : ∀ p₁ p₂ : ℕ,
      portArc p₁ = portArc p₂ →
      refPortIn piccirilloDiagram p₁ = !refPortIn piccirilloDiagram p₂ →
      dirCh p₁ = (dirCh p₂).reverse := by
    intro p₁ p₂ harc href
    dsimp only [dirCh]
    rw [harc]
    cases h₂ : refPortIn piccirilloDiagram p₂
    · simp [href, h₂]
    · simp [href, h₂, List.reverse_reverse]
  have hLinkedFlatten : ∀ (ps : List ℕ) (q : ℕ) (hq : q < 220),
      ps ≠ [] →
      (∀ p ∈ ps, p < 220) →
      (∀ pq ∈ chainAdjPairs (ps ++ [q]), (picPortOtherCrossing pq.1).val = pq.2 / 4) →
      (∃ (hp0 : (ps.getD 0 0) / 4 < 55) (tail : List PicSkelVert),
        ps.flatMap (fun p => (dirCh p).dropLast) =
          PicSkelVert.crossing ⟨(ps.getD 0 0) / 4, hp0⟩ :: tail) ∧
      chainAdjPairs (ps.flatMap (fun p => (dirCh p).dropLast) ++
          [PicSkelVert.crossing ⟨q / 4, by omega⟩]) =
        ps.flatMap (fun p => chainAdjPairs (dirCh p)) := by
    intro ps
    induction ps with
    | nil =>
      intro _ _ hne
      exact absurd rfl hne
    | cons p₁ rest ih =>
      intro q hq _ hmem hadj
      have hp₁ : p₁ < 220 := hmem p₁ (by simp)
      obtain ⟨mids₁, hmids₁⟩ := hDirChStruct p₁ hp₁
      have hdrop₁ : (dirCh p₁).dropLast =
          PicSkelVert.crossing ⟨p₁ / 4, by omega⟩ :: mids₁ := by
        rw [hmids₁, List.dropLast_concat]
      cases rest with
      | nil =>
        refine ⟨⟨by simp; omega, mids₁, by simp [hdrop₁]⟩, ?_⟩
        have hadj₁ : (picPortOtherCrossing p₁).val = q / 4 := by
          apply hadj (p₁, q)
          simp [hChainCons2, hChainSing]
        have hfin₁ : picPortOtherCrossing p₁ = ⟨q / 4, by omega⟩ := Fin.ext hadj₁
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hdrop₁, ← hfin₁, ← hmids₁]
      | cons p₂ tl =>
        have hmem' : ∀ p ∈ (p₂ :: tl), p < 220 := fun p hp => hmem p (List.mem_cons_of_mem _ hp)
        have hadj_head : (picPortOtherCrossing p₁).val = p₂ / 4 := by
          apply hadj (p₁, p₂)
          change (p₁, p₂) ∈ chainAdjPairs (p₁ :: p₂ :: (tl ++ [q]))
          rw [hChainCons2]
          simp
        have hadj_tail : ∀ pq ∈ chainAdjPairs ((p₂ :: tl) ++ [q]),
            (picPortOtherCrossing pq.1).val = pq.2 / 4 := by
          intro pq hpq
          apply hadj pq
          change pq ∈ chainAdjPairs (p₁ :: p₂ :: (tl ++ [q]))
          rw [hChainCons2]
          exact List.mem_cons_of_mem _ hpq
        obtain ⟨⟨hp2_lt, tail', hflat_tail⟩, hchain_tail⟩ :=
          ih q hq (by simp) hmem' hadj_tail
        have hp2_eq : ((p₂ :: tl).getD 0 0) = p₂ := rfl
        have hfin₁₂ : picPortOtherCrossing p₁ = ⟨((p₂ :: tl).getD 0 0) / 4, hp2_lt⟩ := by
          ext
          simpa only [hp2_eq] using hadj_head
        refine ⟨⟨by simp; omega,
          mids₁ ++ (p₂ :: tl).flatMap (fun p => (dirCh p).dropLast), ?_⟩, ?_⟩
        · simp [hdrop₁]
        · change chainAdjPairs (((dirCh p₁).dropLast ++
              (p₂ :: tl).flatMap (fun p => (dirCh p).dropLast)) ++
              [PicSkelVert.crossing ⟨q / 4, by omega⟩]) =
            chainAdjPairs (dirCh p₁) ++ (p₂ :: tl).flatMap (fun p => chainAdjPairs (dirCh p))
          rw [List.append_assoc, hflat_tail, List.cons_append]
          rw [hChainSplice ((dirCh p₁).dropLast)
            (tail' ++ [PicSkelVert.crossing ⟨q / 4, by omega⟩])
            (PicSkelVert.crossing ⟨((p₂ :: tl).getD 0 0) / 4, hp2_lt⟩)]
          have h1 : (dirCh p₁).dropLast ++
              [PicSkelVert.crossing ⟨((p₂ :: tl).getD 0 0) / 4, hp2_lt⟩] = dirCh p₁ := by
            rw [hdrop₁, ← hfin₁₂, ← hmids₁]
          have h2 : PicSkelVert.crossing ⟨((p₂ :: tl).getD 0 0) / 4, hp2_lt⟩ ::
              (tail' ++ [PicSkelVert.crossing ⟨q / 4, by omega⟩]) =
              (p₂ :: tl).flatMap (fun p => (dirCh p).dropLast) ++
                [PicSkelVert.crossing ⟨q / 4, by omega⟩] := by
            rw [hflat_tail, List.cons_append]
          rw [h1, h2, hchain_tail]
  have hFaceFacts : ∀ h : Fin 57,
      let ps := picFacePorts h
      ps ≠ [] ∧
      (∀ p ∈ ps,
        p < 220 ∧
        1 ≤ portArc p ∧ portArc p ≤ 110 ∧
        (picArcStartCrossing (portArc p)).val ∈ ps.map (· / 4) ∧
        (picArcEndCrossing (portArc p)).val ∈ ps.map (· / 4)) ∧
      (∀ pq ∈ chainAdjPairs (ps ++ [ps.getD 0 0]),
        (picPortOtherCrossing pq.1).val = pq.2 / 4) := by
    intro h
    have hh := (List.all_eq_true.mp hFaceAudit) h (List.mem_finRange h)
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hh
    rcases hh with ⟨⟨hne, hps⟩, hadj⟩
    exact ⟨hne, hps, hadj⟩
  have hRawCyc : ∀ h : Fin 57,
      cycAdjPairs (picRawFaceVertIDs tc h) =
        (picFacePorts h).flatMap (fun p => chainAdjPairs (dirCh p)) := by
    intro h
    obtain ⟨hne, hps, hadj⟩ := hFaceFacts h
    let ps := picFacePorts h
    have hpos : 0 < ps.length := List.length_pos_iff.mpr hne
    have hq_mem : ps.getD 0 0 ∈ ps := by
      rw [List.getD_eq_getElem ps 0 hpos]
      exact List.getElem_mem hpos
    have hq_220 : ps.getD 0 0 < 220 := (hps _ hq_mem).1
    have hmem_220 : ∀ p ∈ ps, p < 220 := fun p hp => (hps p hp).1
    obtain ⟨⟨hp0_lt, tail, hflat_cons⟩, hchain_eq⟩ :=
      hLinkedFlatten ps (ps.getD 0 0) hq_220 hne hmem_220 hadj
    have hraw_def : picRawFaceVertIDs tc h = ps.flatMap (fun p => (dirCh p).dropLast) := rfl
    rw [hraw_def, hflat_cons, hCycCons, ← hflat_cons, hchain_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · 
    intro h ev
    refine ⟨?_, ?_⟩
    · intro p hp
      exact ((hFaceFacts h).2.1 p hp).2
    · rw [hPolyEdgeCyc (picRawFaceVertIDs tc h) ev, hRawCyc h]
      have hFlatUnion :
          (⋃ uv ∈ (picFacePorts h).flatMap (fun p => chainAdjPairs (dirCh p)),
              segment ℝ (ev uv.1) (ev uv.2)) =
            ⋃ p ∈ picFacePorts h,
              ⋃ uv ∈ chainAdjPairs (dirCh p),
                segment ℝ (ev uv.1) (ev uv.2) := by
        ext z
        simp only [Set.mem_iUnion, List.mem_flatMap, exists_prop]
        constructor
        · rintro ⟨uv, ⟨p, hp, huv⟩, hz⟩
          exact ⟨p, hp, uv, huv, hz⟩
        · rintro ⟨p, hp, uv, huv, hz⟩
          exact ⟨uv, ⟨p, hp, huv⟩, hz⟩
      rw [hFlatUnion]
      apply Set.iUnion_congr
      intro p
      apply Set.iUnion_congr
      intro _
      let ch := picArcVertIDs tc (portArc p)
      by_cases href : refPortIn piccirilloDiagram p = true
      · have hdir : dirCh p = ch.reverse := by
          simp [dirCh, href, ch]
        rw [hdir, hChainRev ch]
        ext z
        simp only [Set.mem_iUnion, exists_prop, List.mem_map, List.mem_reverse]
        constructor
        · rintro ⟨_, ⟨ab, hab, rfl⟩, hz⟩
          refine ⟨ab, hab, ?_⟩
          simpa only [Prod.fst_swap, Prod.snd_swap, segment_symm ℝ] using hz
        · rintro ⟨ab, hab, hz⟩
          refine ⟨ab.swap, ⟨ab, hab, rfl⟩, ?_⟩
          simpa only [Prod.fst_swap, Prod.snd_swap, segment_symm ℝ] using hz
      · have hdir : dirCh p = ch := by
          simp [dirCh, href, ch]
        rw [hdir]
  · 
    have hStart73 : picArcStartIsOver 73 = false := by decide
    have hEnd73 : picArcEndIsOver 73 = true := by decide
    have hSegs73 : picArcTotalSegs tc 73 = tc.1.1 + tc.1.2 + 3 := by
      unfold picArcTotalSegs
      rw [hStart73, hEnd73]
      simp
      omega
    let mid73 := (List.range (picArcTotalSegs tc 73 - 1)).map
      (fun j => PicSkelVert.arcInt 73 (j + 1))
    let D90 : List PicSkelVert := PicSkelVert.crossing (picArcStartCrossing 73) :: mid73
    have hD90_succ : ∀ (k : ℕ) (hk : k + 1 < D90.length),
        D90[k + 1]'hk = mid73[k]'(by simp [D90] at hk; exact hk) := fun _ _ => rfl
    have hLenMid73 : mid73.length = tc.1.1 + tc.1.2 + 2 := by
      simp [mid73, hSegs73]
    have hLenD90 : D90.length = tc.1.1 + tc.1.2 + 3 := by
      simp [D90, hLenMid73]
    have hArc90 : portArc 90 = 73 := by decide
    have hRef90 : refPortIn piccirilloDiagram 90 = false := by decide
    have hDrop90 : (dirCh 90).dropLast = D90 := by
      have hdir : dirCh 90 = D90 ++ [PicSkelVert.crossing (picArcEndCrossing 73)] := by
        dsimp only [dirCh, D90, mid73]
        rw [hArc90, hRef90]
        rfl
      rw [hdir, List.dropLast_concat]
    let restPorts0 : List ℕ := [142, 19, 119, 113, 67, 191, 145]
    let rest0 : List PicSkelVert := restPorts0.flatMap (fun p => (dirCh p).dropLast)
    have hPorts0 : picFacePorts ⟨0, by decide⟩ = 90 :: restPorts0 := rfl
    have hP0_eq : picPolyVertIDs tc ⟨0, by decide⟩ = D90 ++ rest0 := by
      change picRawFaceVertIDs tc ⟨0, by decide⟩ = D90 ++ rest0
      unfold picRawFaceVertIDs
      rw [hPorts0, List.flatMap_cons]
      change (dirCh 90).dropLast ++ rest0 = D90 ++ rest0
      rw [hDrop90]
    have hi_D90 : tc.1.1 < D90.length := by omega
    have hi1_D90 : tc.1.1 + 1 < D90.length := by omega
    have hLenP0 : (picPolyVertIDs tc ⟨0, by decide⟩).length = D90.length + rest0.length := by
      rw [hP0_eq, List.length_append]
    have hi_P0 : tc.1.1 < (picPolyVertIDs tc ⟨0, by decide⟩).length := by omega
    have hi1_P0 : tc.1.1 + 1 < (picPolyVertIDs tc ⟨0, by decide⟩).length := by omega
    refine ⟨⟨tc.1.1, hi_P0⟩, ?_, ?_⟩
    · rw [hListCongr hP0_eq hi_P0 (by rw [List.length_append]; omega),
          List.getElem_append_left hi_D90]
      have hsub : (tc.1.1 - 1) + 1 = tc.1.1 := by omega
      rw [hGetCongr D90 hi_D90 (by omega) hsub.symm, hD90_succ (tc.1.1 - 1)]
      simp [mid73, picArc73QbIdx, hsub]
    · dsimp only
      have hmod : (tc.1.1 + 1) % (picPolyVertIDs tc ⟨0, by decide⟩).length = tc.1.1 + 1 :=
        Nat.mod_eq_of_lt hi1_P0
      rw [hGetCongr (picPolyVertIDs tc ⟨0, by decide⟩) _ hi1_P0 hmod,
          hListCongr hP0_eq hi1_P0 (by rw [List.length_append]; omega),
          List.getElem_append_left hi1_D90, hD90_succ tc.1.1]
      simp [mid73, picArc73QaIdx]
  · 
    refine ⟨⟨2, by simp [picPolyVertIDs]⟩, ?_, ?_⟩
    · simp [picPolyVertIDs]
    · simp [picPolyVertIDs]
  · 
    let f21 := picRawFaceVertIDs tc ⟨1, by decide⟩
    let pref := f21.drop (picF21QbIdx tc) ++ f21.take (picF21QaIdx tc + 1)
    let box6 : List PicSkelVert :=
      [PicSkelVert.box ⟨0, by decide⟩, PicSkelVert.box ⟨1, by decide⟩,
       PicSkelVert.box ⟨2, by decide⟩, PicSkelVert.box ⟨3, by decide⟩,
       PicSkelVert.box ⟨4, by decide⟩, PicSkelVert.box ⟨5, by decide⟩]
    have hP57 : picPolyVertIDs tc ⟨57, by decide⟩ = pref ++ box6 := by
      simp [picPolyVertIDs, f21, pref, box6]
    have hLenPB : (pref ++ box6).length = pref.length + 6 := by
      rw [List.length_append]
      rfl
    have hLen57 : (picPolyVertIDs tc ⟨57, by decide⟩).length = pref.length + 6 := by
      rw [hP57, hLenPB]
    have hi57 : pref.length < (picPolyVertIDs tc ⟨57, by decide⟩).length := by omega
    have hi57_1 : pref.length + 1 < (picPolyVertIDs tc ⟨57, by decide⟩).length := by omega
    refine ⟨⟨pref.length, hi57⟩, ?_, ?_⟩
    · rw [hListCongr hP57 hi57 (by rw [hLenPB]; omega),
          List.getElem_append_right (Nat.le_refl _)]
      simp [box6]
    · dsimp only
      have hmod : (pref.length + 1) % (picPolyVertIDs tc ⟨57, by decide⟩).length =
          pref.length + 1 := Nat.mod_eq_of_lt hi57_1
      rw [hGetCongr (picPolyVertIDs tc ⟨57, by decide⟩) _ hi57_1 hmod,
          hListCongr hP57 hi57_1 (by rw [hLenPB]; omega),
          List.getElem_append_right (Nat.le_succ _)]
      simp [box6]
  · 
    intro h hh2 L faceArcs faceVerts qs
    let ps := picFacePorts h
    let p₀ := ps.getD 0 0
    let p_last := ps.getD (ps.length - 1) 0
    let r_val := p₀ / 4
    let j_out := p₀ % 4
    let j_in := (qs.getD (qs.length - 1) 0) % 4
    have hw_raw := (List.all_eq_true.mp hWitAudit) h (List.mem_finRange h)
    dsimp only at hw_raw
    have hnot_lt2 : decide (h.val < 2) = false := decide_eq_false (by omega)
    rw [hnot_lt2, Bool.false_or] at hw_raw
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw_raw
    rcases hw_raw with
      ⟨⟨⟨⟨⟨h73not, hqs_len⟩, hqs_mem⟩, hqs_0_d⟩, hqs_adj⟩,
       hr_lt, hj_out, hj_in, hj_or, hqslast_d, hp0_eq, harc_arr, href_arr⟩
    refine ⟨h73not, hqs_len, hqs_mem, ?_, ?_, ?_⟩
    · intro hq0
      rw [← List.getD_eq_getElem qs 0 hq0]
      exact hqs_0_d
    · intro k hk1
      have hk_cap : k < (chainAdjPairs qs).length := by
        rw [hChainLen]
        exact Nat.lt_sub_of_add_lt hk1
      have hmem_k : (qs[k]'(Nat.lt_of_succ_lt hk1), qs[k + 1]'hk1) ∈ chainAdjPairs qs := by
        rw [← hChainGet qs k hk_cap]
        exact List.getElem_mem hk_cap
      exact hqs_adj _ hmem_k
    · let r : Fin 55 := ⟨r_val, hr_lt⟩
      let p_arr := 4 * r.val + (j_out + 1) % 4
      have hp0_out : p₀ = 4 * r.val + j_out := hp0_eq
      refine ⟨r, j_out, j_in, hj_out, hj_in, hj_or, ?_, ?_⟩
      · intro hql
        rw [← List.getD_eq_getElem qs 0 hql]
        exact hqslast_d
      · intro h0 h1 hL
        let W := picRawFaceVertIDs tc h
        let C := cycAdjPairs W
        have hCLen : C.length = L := by simp [C, cycAdjPairs, W, L]
        have hC0_lt : 0 < C.length := by rw [hCLen]; exact h0
        have hCL_lt : L - 1 < C.length := by rw [hCLen]; exact hL
        have hCFlat : C = ps.flatMap (fun p => chainAdjPairs (dirCh p)) := hRawCyc h
        obtain ⟨hps_ne, hps_facts, _⟩ := hFaceFacts h
        have hC0_lhs : C[0]'hC0_lt = (W[0]'h0, W[1]'h1) := by
          have hraw : C[0]'hC0_lt = (W[0]'h0, W[(0 + 1) % L]'(Nat.mod_lt _ h0)) := by
            simp [C, cycAdjPairs, W, L]
          rw [hraw]
          refine Prod.ext rfl ?_
          have hmod : (0 + 1) % L = 1 := Nat.mod_eq_of_lt h1
          exact hGetCongr W _ h1 hmod
        have hC0_rhs : C[0]'hC0_lt =
            (PicSkelVert.crossing r, picPortStepVert tc (4 * r.val + j_out)) := by
          cases hps_eq : ps with
          | nil => exact absurd hps_eq hps_ne
          | cons ph tl =>
            have hph_p0 : ph = p₀ := by simp [p₀, hps_eq]
            rw [hph_p0] at hps_eq
            have hp0_mem : p₀ ∈ ps := by simp [hps_eq]
            have hp0_220 : p₀ < 220 := (hps_facts p₀ hp0_mem).1
            have hdir0_len : 2 ≤ (dirCh p₀).length := hDirChLen p₀ hp0_220
            have hcap0_pos : 0 < (chainAdjPairs (dirCh p₀)).length := by
              rw [hChainLen]; omega
            have hC_cons : C = chainAdjPairs (dirCh p₀) ++
                tl.flatMap (fun p => chainAdjPairs (dirCh p)) := by
              rw [hCFlat, hps_eq, List.flatMap_cons]
            have hC_cons_pos : 0 < (chainAdjPairs (dirCh p₀) ++
                tl.flatMap (fun p => chainAdjPairs (dirCh p))).length := by
              rw [← hC_cons]; exact hC0_lt
            rw [hListCongr hC_cons hC0_lt hC_cons_pos,
                List.getElem_append_left hcap0_pos,
                hChainGet (dirCh p₀) 0 hcap0_pos]
            refine Prod.ext ?_ ?_
            · exact hDirChGet0 p₀ hp0_220 (by omega)
            · dsimp only
              rw [← hPortStepEq p₀ (by omega), hp0_out]
        have hPair0 := Prod.mk.inj (hC0_lhs.symm.trans hC0_rhs)
        refine ⟨hPair0.1, hPair0.2, ?_⟩
        have hCL_lhs : (C[L - 1]'hCL_lt).1 = W[L - 1]'hL := by
          simp [C, cycAdjPairs, W, L]
        have hps_pos : 0 < ps.length := List.length_pos_iff.mpr hps_ne
        have hps_last_lt : ps.length - 1 < ps.length := by omega
        have hgetLast_eq : ps.getLast hps_ne = p_last := by
          rw [List.getLast_eq_getElem hps_ne, ← List.getD_eq_getElem ps 0 hps_last_lt]
        have hplast_mem : p_last ∈ ps := by
          rw [← hgetLast_eq]
          exact List.getLast_mem hps_ne
        have hplast_220 : p_last < 220 := (hps_facts p_last hplast_mem).1
        have hps_split : ps = ps.dropLast ++ [p_last] := by
          rw [← hgetLast_eq, List.dropLast_append_getLast hps_ne]
        let A := ps.dropLast.flatMap (fun p => chainAdjPairs (dirCh p))
        let B := chainAdjPairs (dirCh p_last)
        have hC_AB : C = A ++ B := by
          rw [hCFlat, hps_split, List.flatMap_append]
          simp [A, B]
        have hdirL_len : 2 ≤ (dirCh p_last).length := hDirChLen p_last hplast_220
        have hBLen : B.length = (dirCh p_last).length - 1 := hChainLen (dirCh p_last)
        have hLAB : L = A.length + B.length := by
          rw [← hCLen, hC_AB, List.length_append]
        have hCAB_lt : L - 1 < (A ++ B).length := by
          rw [← hC_AB]; exact hCL_lt
        have hALe : A.length ≤ L - 1 := by omega
        have hSubEq : (L - 1) - A.length = B.length - 1 := by omega
        have hBLt : B.length - 1 < B.length := by omega
        have hCL_B : C[L - 1]'hCL_lt = B[B.length - 1]'hBLt := by
          rw [hListCongr hC_AB hCL_lt hCAB_lt,
              List.getElem_append_right hALe]
          exact hGetCongr B _ hBLt hSubEq
        have hB_fst : (B[B.length - 1]'hBLt).1 =
            (dirCh p_last)[(dirCh p_last).length - 2]'(by omega) := by
          rw [hChainGet (dirCh p_last) (B.length - 1) hBLt]
          dsimp only
          exact hGetCongr (dirCh p_last) _ (by omega) (by omega)
        have hparr_220 : p_arr < 220 := by
          have hr55 : r.val < 55 := r.isLt
          dsimp only [p_arr]
          omega
        have hparr_len : 2 ≤ (dirCh p_arr).length := hDirChLen p_arr hparr_220
        have hrev_arr : dirCh p_arr = (dirCh p_last).reverse :=
          hDirChRevPair p_arr p_last harc_arr href_arr
        have hstep_arr : picPortStepVert tc p_arr =
            (dirCh p_last)[(dirCh p_last).length - 2]'(by omega) := by
          rw [hPortStepEq p_arr (by omega),
              hListCongr hrev_arr (by omega) (by simp; omega),
              List.getElem_reverse]
          exact hGetCongr (dirCh p_last) _ (by omega) (by omega)
        rw [← hCL_lhs, hCL_B, hB_fst, ← hstep_arr]


theorem piccirillo_polygon_port_rays_and_arc_avoidance (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray R : ℝ) (tc : PicTargetCounts)
    (hWind : WindingEngineSpec)
    (hData : NormalizedPiccirilloData P τ k_ray η_ray)
    (hR : 0 < R)
    (hInHalf : P.image ⊆ openCube3 (R / 2))
    (hValidTc : PicValidTargetFor τ k_ray tc)
    (hArcSpec : PicArcParamSpec P τ k_ray η_ray R tc) :
    let ev := picEvalSkelVert P τ k_ray η_ray R tc
    let qb := ev (PicSkelVert.arcInt 73 (picArc73QbIdx tc))
    let qa := ev (PicSkelVert.arcInt 73 (picArc73QaIdx tc))
    let mid73 := (1 / 2 : ℝ) • qb + (1 / 2 : ℝ) • qa
    (0 < η_ray / 2 ∧ η_ray / 2 < R) ∧
    (qb.2 < qa.2 ∧ ∀ x : ℝ, mid73.1 < x → (x, mid73.2) ∉ projXY '' P.image) ∧
    (∀ (r : Fin 55) (j : ℕ),
      0 < det2D (picPortRayVec P.vertices τ r j) (picPortRayVec P.vertices τ r (j + 1)) ∧
      picPortRayVec P.vertices τ r (j + 2) = -picPortRayVec P.vertices τ r j) ∧
    (∀ p : ℕ, ∀ hp : p < 220,
      let r : Fin 55 := ⟨p / 4, by omega⟩
      ∃ lam : ℝ, 0 < lam ∧
        ev (picPortStepVert tc p) = ev (PicSkelVert.crossing r) + lam • picPortRayVec P.vertices τ r (p % 4)) ∧
    (∀ (Q : List (ℝ × ℝ)) (faceArcs faceVerts : List ℕ),
      3 ≤ Q.length →
      (∀ p ∈ Q, p ∈ closedSquare2 R) →
      (∀ a ∈ faceArcs,
        1 ≤ a ∧ a ≤ 110 ∧
        (picArcStartCrossing a).val ∈ faceVerts ∧
        (picArcEndCrossing a).val ∈ faceVerts) →
      polyEdgeSet2D Q ⊆
        (⋃ a ∈ faceArcs,
          ⋃ uv ∈ chainAdjPairs (picArcVertIDs tc a),
            segment ℝ (ev uv.1) (ev uv.2)) →
      polyEdgeSet2D Q ⊆ projXY '' P.image ∧
      (73 ∉ faceArcs → wRay Q mid73 = 0) ∧
      (∀ q₀ : ℕ, ∀ hq₀ : q₀ < 220,
        73 ∉ faceArcs → (q₀ = 90 ∨ q₀ = 143) → (q₀ / 4) ∉ faceVerts →
        wRay Q (ev (PicSkelVert.crossing ⟨q₀ / 4, by omega⟩)) = wRay Q mid73) ∧
      (∀ q : ℕ, ∀ hq : q < 220,
        (diagramAllArcsFlat piccirilloDiagram).getD q 0 ∉ faceArcs →
        (q / 4) ∉ faceVerts →
        (picPortOtherCrossing q).val ∉ faceVerts →
        wRay Q (ev (PicSkelVert.crossing ⟨q / 4, by omega⟩)) =
          wRay Q (ev (PicSkelVert.crossing (picPortOtherCrossing q)))) ∧
      (∀ q₀ : ℕ, ∀ hq₀ : q₀ < 220,
        73 ∉ faceArcs → (q₀ = 90 ∨ q₀ = 143) →
        ∀ ρ : ℝ, 0 < ρ →
        ∃ τ_in : ℝ, 0 < τ_in ∧ τ_in < ρ ∧
          wRay Q (ev (PicSkelVert.crossing ⟨q₀ / 4, by omega⟩) +
            τ_in • picPortRayVec P.vertices τ ⟨q₀ / 4, by omega⟩ (q₀ % 4)) = wRay Q mid73) ∧
      (∀ q : ℕ, ∀ hq : q < 220,
        (diagramAllArcsFlat piccirilloDiagram).getD q 0 ∉ faceArcs →
        (picPortOtherCrossing q).val ∉ faceVerts →
        ∀ ρ : ℝ, 0 < ρ →
        ∃ τ_in : ℝ, 0 < τ_in ∧ τ_in < ρ ∧
          wRay Q (ev (PicSkelVert.crossing ⟨q / 4, by omega⟩) +
            τ_in • picPortRayVec P.vertices τ ⟨q / 4, by omega⟩ (q % 4)) =
            wRay Q (ev (PicSkelVert.crossing (picPortOtherCrossing q))))) :=
by
  intro ev qb qa mid73
  have _ := hR
  have hSegInv : ∀ (Q : List (ℝ × ℝ)), 3 ≤ Q.length →
      ∀ u v : ℝ × ℝ, Disjoint (segment ℝ u v) (polyEdgeSet2D Q) →
        wRay Q u = wRay Q v :=
    fun Q hL u v hD =>
      hWind.2.2.1 Q hL (segment ℝ u v) (convex_segment u v).isPreconnected hD
        u (left_mem_segment ℝ u v) v (right_mem_segment ℝ u v)
  have hFarEastW : ∀ (R₀ : ℝ) (Q : List (ℝ × ℝ)),
      (∀ p ∈ Q, p ∈ closedSquare2 R₀) →
      ∀ x : ℝ × ℝ, R₀ < x.1 → wRay Q x = 0 := by
    intro R₀ Q hSq x hx
    unfold wRay
    apply List.sum_eq_zero
    intro z hz
    rw [List.mem_map] at hz
    rcases hz with ⟨i, _, rfl⟩
    let a := Q[i.val]'i.isLt
    let b := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    have ha_le : a.1 ≤ R₀ := le_trans (le_abs_self _) (hSq a (List.getElem_mem _)).1
    have hb_le : b.1 ≤ R₀ := le_trans (le_abs_self _) (hSq b (List.getElem_mem _)).1
    change edgeCrossInt a b x = 0
    unfold edgeCrossInt
    split_ifs with h1 h2 h3 h4
    · exfalso
      have hm1 : (b.1 - a.1) * (x.2 - a.2) ≤ (x.1 - a.1) * (x.2 - a.2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith [h1.1])
      have hm2 : (x.1 - a.1) * (x.2 - a.2) ≤ (x.1 - a.1) * (b.2 - a.2) :=
        mul_le_mul_of_nonneg_left (by linarith [h1.2]) (by linarith)
      linarith
    · rfl
    · exfalso
      have hm1 : (a.1 - b.1) * (x.2 - b.2) ≤ (x.1 - b.1) * (x.2 - b.2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith [h3.1])
      have hm2 : (x.1 - b.1) * (x.2 - b.2) ≤ (x.1 - b.1) * (a.2 - b.2) :=
        mul_le_mul_of_nonneg_left (by linarith [h3.2]) (by linarith)
      linarith
    · rfl
    · rfl
  rcases hData with ⟨_, hN880, hProj, _, _, _, _,
    hKrayLo, hKrayHi, hEtaPos, hPbotY, hPtopY, hStripClear⟩
  rcases hProj with ⟨hV3, _, _, _, hTauMono, hTauPer,
    hTauNotInt, hOpenInj, hOpenTau, hCrossData⟩
  rcases hValidTc.1 with ⟨hTc11, hTc12, hTc2⟩
  rcases hArcSpec with ⟨⟨hQbaLo, hQbaMid, hQbaHi, hGetQb, hGetQa⟩, hArcPts⟩
  let f : ℝ → ℝ × ℝ := projXY ∘ plCurve P.vertices
  have hN_ne : P.vertices.length ≠ 0 := by omega
  have hN_pos_nat : 0 < P.vertices.length := by omega
  have hN_pos_int : (0 : ℤ) < (P.vertices.length : ℤ) := by exact_mod_cast hN_pos_nat
  have hN_pos : (0 : ℝ) < (P.vertices.length : ℝ) := by exact_mod_cast hN_pos_nat
  have hN_ne_r : (P.vertices.length : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hProjXY_aff : ∀ (a b : ℝ) (X Y : R3),
      projXY (a • X + b • Y) = a • projXY X + b • projXY Y := by
    intro a b X Y
    ext <;> simp [projXY]
  have hV_get : ∀ (i j : ℕ) (hi : i < P.vertices.length) (hj : j < P.vertices.length),
      i = j → P.vertices[i]'hi = P.vertices[j]'hj := by
    rintro i _ hi hj rfl; rfl
  
  have hCrossEq55 : ∀ r : Fin 55,
      f (τ ((piccirilloDiagram[r.val]'r.isLt).1 : ℤ)) =
        f (τ (crossingOverIn (piccirilloDiagram[r.val]'r.isLt) : ℤ)) :=
    fun r => (hCrossData ⟨r.val, r.isLt⟩).1
  have hCrossDist55 : ∀ (r r' : Fin 55), r' ≠ r →
      ev (PicSkelVert.crossing r) ≠ ev (PicSkelVert.crossing r') := by
    intro r r' hne
    have hne_d : (⟨r'.val, r'.isLt⟩ : Fin piccirilloDiagram.length) ≠ ⟨r.val, r.isLt⟩ := by
      intro heq
      exact hne (Fin.ext (congrArg Fin.val heq))
    exact (hCrossData ⟨r.val, r.isLt⟩).2.2.1 ⟨r'.val, r'.isLt⟩ hne_d
  
  let evalS : ℝ → R3 := fun s =>
    let k : ℕ := (Int.floor s).toNat
    let α : ℝ := s - (k : ℝ)
    (1 - α) • P.vertices[k % P.vertices.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hN_ne)) +
      α • P.vertices[(k + 1) % P.vertices.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hN_ne))
  have hpl_eq : ∀ t : ℝ,
      plCurve P.vertices t =
        evalS (t - (P.vertices.length : ℝ) * (Int.floor (t / (P.vertices.length : ℝ)) : ℝ)) := by
    intro t
    simp only [plCurve, hN_ne, ↓reduceDIte, evalS]
  have hpl_per : ∀ (t : ℝ) (q : ℤ),
      plCurve P.vertices (t + (q : ℝ) * (P.vertices.length : ℝ)) = plCurve P.vertices t := by
    intro t q
    rw [hpl_eq, hpl_eq]
    apply congrArg evalS
    have hdiv : (t + (q : ℝ) * (P.vertices.length : ℝ)) / (P.vertices.length : ℝ) =
        t / (P.vertices.length : ℝ) + (q : ℝ) := by
      rw [add_div, mul_div_cancel_right₀ (q : ℝ) hN_ne_r]
    rw [hdiv, Int.floor_add_intCast]
    push_cast
    ring
  have hf_per : ∀ (t : ℝ) (q : ℤ), f (t + (q : ℝ) * (P.vertices.length : ℝ)) = f t :=
    fun t q => congrArg projXY (hpl_per t q)
  have hderiv_per : ∀ (t : ℝ) (q : ℤ),
      deriv f (t + (q : ℝ) * (P.vertices.length : ℝ)) = deriv f t := by
    intro t q
    let c : ℝ := (q : ℝ) * (P.vertices.length : ℝ)
    have hfn : (fun x => f (x + c)) = f := by
      funext x
      exact hf_per x q
    rw [← deriv_comp_add_const f c t, hfn]
  have hpl_mem_img : ∀ t : ℝ, plCurve P.vertices t ∈ P.image := by
    intro t
    let q : ℤ := Int.floor (t / (P.vertices.length : ℝ))
    let s : ℝ := t - (q : ℝ) * (P.vertices.length : ℝ)
    have hs0 : 0 ≤ s := by
      have hle : (q : ℝ) ≤ t / (P.vertices.length : ℝ) := Int.floor_le _
      have hmul : (q : ℝ) * (P.vertices.length : ℝ) ≤ t := (le_div_iff₀ hN_pos).mp hle
      dsimp [s]
      linarith
    have hsN : s < (P.vertices.length : ℝ) := by
      have hlt : t / (P.vertices.length : ℝ) < (q : ℝ) + 1 := Int.lt_floor_add_one _
      have hmul : t < ((q : ℝ) + 1) * (P.vertices.length : ℝ) := (div_lt_iff₀ hN_pos).mp hlt
      dsimp [s]
      linarith
    have ht_eq : t = s + (q : ℝ) * (P.vertices.length : ℝ) := by dsimp [s]; ring
    change plCurve P.vertices t ∈ plCurve P.vertices '' Set.Ico (0 : ℝ) (P.vertices.length : ℝ)
    refine ⟨s, ⟨hs0, hsN⟩, ?_⟩
    rw [ht_eq, hpl_per s q]
  have hpl_mod_lt_one : ∀ (r : ℤ), 0 ≤ r → r < (P.vertices.length : ℤ) →
      ∀ (α : ℝ), 0 ≤ α → α < 1 →
      ∀ (hi0 : r.toNat < P.vertices.length)
        (hi1 : (r.toNat + 1) % P.vertices.length < P.vertices.length),
        plCurve P.vertices ((r : ℝ) + α) =
          (1 - α) • (P.vertices[r.toNat]'hi0) +
            α • (P.vertices[(r.toNat + 1) % P.vertices.length]'hi1) := by
    intro r hr0 hrN α hα0 hα1 hi0 hi1
    have hr_r0 : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
    have hr1_le : (r : ℝ) + 1 ≤ (P.vertices.length : ℝ) := by
      have : r + 1 ≤ (P.vertices.length : ℤ) := by omega
      exact_mod_cast this
    have hfl_div : Int.floor (((r : ℝ) + α) / (P.vertices.length : ℝ)) = 0 := by
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
      · push_cast; exact div_nonneg (by linarith) (le_of_lt hN_pos)
      · push_cast; linarith [(div_lt_one hN_pos).mpr (by linarith : (r : ℝ) + α < (P.vertices.length : ℝ))]
    have hfl_α : Int.floor α = 0 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hfl_s : Int.floor ((r : ℝ) + α) = r := by
      rw [Int.floor_intCast_add, hfl_α, add_zero]
    have hr_nat_z : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    have hr_nat_r : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast hr_nat_z
    have hs_eq : ((r : ℝ) + α) -
        (P.vertices.length : ℝ) * (Int.floor (((r : ℝ) + α) / (P.vertices.length : ℝ)) : ℝ) =
        (r : ℝ) + α := by
      rw [hfl_div]; simp
    rw [hpl_eq, hs_eq]
    dsimp only [evalS]
    have hk_eq : (Int.floor ((r : ℝ) + α)).toNat = r.toNat := by rw [hfl_s]
    have hα_eq : ((r : ℝ) + α) - ((Int.floor ((r : ℝ) + α)).toNat : ℝ) = α := by
      rw [hk_eq, hr_nat_r]; ring
    have hmod0 : (Int.floor ((r : ℝ) + α)).toNat % P.vertices.length = r.toNat := by
      rw [hk_eq]; exact Nat.mod_eq_of_lt hi0
    have hmod1 : ((Int.floor ((r : ℝ) + α)).toNat + 1) % P.vertices.length =
        (r.toNat + 1) % P.vertices.length := by
      rw [hk_eq]
    rw [hα_eq, hV_get _ _ _ hi0 hmod0, hV_get _ _ _ hi1 hmod1]
  have hpl_int : ∀ (n : ℤ),
      ∃ hn : (n % (P.vertices.length : ℤ)).toNat < P.vertices.length,
        plCurve P.vertices (n : ℝ) = P.vertices[(n % (P.vertices.length : ℤ)).toNat]'hn := by
    intro n
    set r := n % (P.vertices.length : ℤ)
    let q := n / (P.vertices.length : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
    have hrN : r < (P.vertices.length : ℤ) := Int.emod_lt_of_pos n hN_pos_int
    have hr_z : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    have hi0 : r.toNat < P.vertices.length := by omega
    refine ⟨hi0, ?_⟩
    have hn_eq : (n : ℝ) = ((r : ℝ) + 0) + (q : ℝ) * (P.vertices.length : ℝ) := by
      have hdiv_mod := Int.mul_ediv_add_emod n (P.vertices.length : ℤ)
      have hcast : ((P.vertices.length : ℤ) * q + r : ℝ) = (n : ℝ) := by
        dsimp [q, r]; exact_mod_cast hdiv_mod
      push_cast at hcast
      linarith
    rw [hn_eq, hpl_per _ q,
      hpl_mod_lt_one r hr0 hrN 0 (le_refl 0) zero_lt_one hi0 (Nat.mod_lt _ hN_pos_nat)]
    simp
  have hf_cell_interp : ∀ (m : ℤ) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      f ((m : ℝ) + α) = (1 - α) • f (m : ℝ) + α • f ((m : ℝ) + 1) := by
    intro m α ⟨hα0, hα1⟩
    rcases eq_or_lt_of_le hα1 with rfl | hα_lt
    · simp
    · set r := m % (P.vertices.length : ℤ)
      let q := m / (P.vertices.length : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by omega)
      have hrN : r < (P.vertices.length : ℤ) := Int.emod_lt_of_pos m hN_pos_int
      have hr_z : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
      have hi0 : r.toNat < P.vertices.length := by omega
      have hi1 : (r.toNat + 1) % P.vertices.length < P.vertices.length := Nat.mod_lt _ hN_pos_nat
      have hm_eq : (m : ℝ) + α = ((r : ℝ) + α) + (q : ℝ) * (P.vertices.length : ℝ) := by
        have hdiv_mod := Int.mul_ediv_add_emod m (P.vertices.length : ℤ)
        have hcast : ((P.vertices.length : ℤ) * q + r : ℝ) = (m : ℝ) := by
          dsimp [q, r]; exact_mod_cast hdiv_mod
        push_cast at hcast
        linarith
      obtain ⟨hm0_lt, hm0_eq⟩ := hpl_int m
      obtain ⟨hm1_lt, hm1_eq⟩ := hpl_int (m + 1)
      have hm1_cast : ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hsucc_mod : ((m + 1) % (P.vertices.length : ℤ)).toNat =
          (r.toNat + 1) % P.vertices.length := by
        have hm_decomp : m = r + q * (P.vertices.length : ℤ) := by
          have h := Int.mul_ediv_add_emod m (P.vertices.length : ℤ)
          dsimp [r, q]; linarith
        by_cases hr1_lt : r + 1 < (P.vertices.length : ℤ)
        · have h1 : m + 1 = (r + 1) + q * (P.vertices.length : ℤ) := by omega
          have hmod : (m + 1) % (P.vertices.length : ℤ) = r + 1 := by
            rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hr1_lt]
          rw [hmod]
          have hnat : r.toNat + 1 < P.vertices.length := by omega
          rw [Nat.mod_eq_of_lt hnat]
          omega
        · have hr1_eq : r + 1 = (P.vertices.length : ℤ) := by omega
          have h1 : m + 1 = 0 + (q + 1) * (P.vertices.length : ℤ) := by
            calc m + 1 = (r + 1) + q * (P.vertices.length : ℤ) := by omega
              _ = (P.vertices.length : ℤ) + q * (P.vertices.length : ℤ) := by rw [hr1_eq]
              _ = 0 + (q + 1) * (P.vertices.length : ℤ) := by ring
          have hmod : (m + 1) % (P.vertices.length : ℤ) = 0 := by
            rw [h1, Int.add_mul_emod_self_right, Int.zero_emod]
          have hnat_eq : r.toNat + 1 = P.vertices.length := by omega
          rw [hmod, hnat_eq, Nat.mod_self]
          rfl
      have hpl_comb : plCurve P.vertices ((m : ℝ) + α) =
          (1 - α) • plCurve P.vertices (m : ℝ) + α • plCurve P.vertices ((m : ℝ) + 1) := by
        rw [hm_eq, hpl_per _ q, hpl_mod_lt_one r hr0 hrN α hα0 hα_lt hi0 hi1,
          hm0_eq, ← hm1_cast, hm1_eq, hV_get _ _ hi0 hm0_lt rfl,
          hV_get _ _ hi1 hm1_lt hsucc_mod.symm]
      change projXY (plCurve P.vertices ((m : ℝ) + α)) = _
      rw [hpl_comb, hProjXY_aff]
      rfl
  have hf_cell_aff : ∀ (m : ℤ) (x : ℝ), x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) →
      f x = f (m : ℝ) + (x - (m : ℝ)) • (f ((m : ℝ) + 1) - f (m : ℝ)) := by
    intro m x ⟨hx0, hx1⟩
    have hα : x - (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hx_eq : x = (m : ℝ) + (x - (m : ℝ)) := by ring
    conv_lhs => rw [hx_eq]
    rw [hf_cell_interp m (x - (m : ℝ)) hα]
    ext <;> simp <;> ring
  have hf_cell_seg : ∀ (m : ℤ) (s₀ s₁ : ℝ),
      (m : ℝ) ≤ s₀ → s₀ ≤ s₁ → s₁ ≤ (m : ℝ) + 1 →
      f '' Set.Icc s₀ s₁ = segment ℝ (f s₀) (f s₁) := by
    intro m s₀ s₁ hs₀ hs₀₁ hs₁
    let A := f (m : ℝ)
    let v := f ((m : ℝ) + 1) - f (m : ℝ)
    have hg_eq : ∀ x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), f x = A + (x - (m : ℝ)) • v :=
      fun x hx => hf_cell_aff m x hx
    have hs₀_mem : s₀ ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := ⟨hs₀, le_trans hs₀₁ hs₁⟩
    have hs₁_mem : s₁ ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := ⟨le_trans hs₀ hs₀₁, hs₁⟩
    ext z
    rw [segment_eq_image]
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, ⟨hx_lo, hx_hi⟩, rfl⟩
      rcases eq_or_lt_of_le hs₀₁ with rfl | hlt
      · have hx_eq : x = s₀ := by linarith
        subst hx_eq
        exact ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
      · let θ : ℝ := (x - s₀) / (s₁ - s₀)
        have hden : 0 < s₁ - s₀ := by linarith
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hden)
        have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hx_comb : x = (1 - θ) * s₀ + θ * s₁ := by
          dsimp [θ]; field_simp [ne_of_gt hden]; ring
        have hx_mem : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) :=
          ⟨le_trans hs₀ hx_lo, le_trans hx_hi hs₁⟩
        refine ⟨θ, ⟨hθ0, hθ1⟩, ?_⟩
        rw [hg_eq s₀ hs₀_mem, hg_eq s₁ hs₁_mem, hg_eq x hx_mem, hx_comb]
        ext <;> simp <;> ring
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      let x : ℝ := (1 - θ) * s₀ + θ * s₁
      have hx_lo : s₀ ≤ x := by
        have hprod : 0 ≤ θ * (s₁ - s₀) := mul_nonneg hθ0 (by linarith)
        dsimp [x]; linarith
      have hx_hi : x ≤ s₁ := by
        have hprod : 0 ≤ (1 - θ) * (s₁ - s₀) := mul_nonneg (by linarith) (by linarith)
        dsimp [x]; linarith
      have hx_mem : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) :=
        ⟨le_trans hs₀ hx_lo, le_trans hx_hi hs₁⟩
      refine ⟨x, ⟨hx_lo, hx_hi⟩, ?_⟩
      rw [hg_eq x hx_mem, hg_eq s₀ hs₀_mem, hg_eq s₁ hs₁_mem]
      dsimp [x]
      ext <;> simp <;> ring
  have hf_cell_tan : ∀ (m : ℤ) (t : ℝ), t ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1) →
      ∀ s ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
        f s = f t + (s - t) • deriv f t := by
    intro m t ⟨ht0, ht1⟩ s hs
    let A := f (m : ℝ)
    let v := f ((m : ℝ) + 1) - f (m : ℝ)
    let g : ℝ → ℝ × ℝ := fun x => A + (x - (m : ℝ)) • v
    have h_ev : f =ᶠ[nhds t] g :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht0 ht1)
        (fun x hx => hf_cell_aff m x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hg_has : HasDerivAt g v t := by
      have h1 : HasDerivAt g ((1 : ℝ) • v) t :=
        (((hasDerivAt_id t).sub_const (m : ℝ)).smul_const v).const_add A
      rwa [one_smul] at h1
    have hderiv_eq : deriv f t = v := (Filter.EventuallyEq.deriv_eq h_ev).trans hg_has.deriv
    rw [hf_cell_aff m s hs, hf_cell_aff m t ⟨le_of_lt ht0, le_of_lt ht1⟩, hderiv_eq]
    ext <;> simp [v] <;> ring
  
  let p_bot := f (k_ray : ℝ)
  let p_top := f ((k_ray : ℝ) + 1)
  have hEtaBounds : 0 < η_ray / 2 ∧ η_ray / 2 < R := by
    have hmem_top : plCurve P.vertices ((k_ray : ℝ) + 1) ∈ P.image := hpl_mem_img ((k_ray : ℝ) + 1)
    have hcube_top : |(plCurve P.vertices ((k_ray : ℝ) + 1)) 1| < R / 2 :=
      hInHalf hmem_top ⟨1, by decide⟩
    have htop_le : p_top.2 ≤ |(plCurve P.vertices ((k_ray : ℝ) + 1)) 1| := le_abs_self _
    have hPtopY' : η_ray < p_top.2 := hPtopY
    exact ⟨by linarith, by linarith⟩
  let qba := picArc73ParamQbQa P k_ray η_ray
  let α_b : ℝ := (-(η_ray / 2) - p_bot.2) / (p_top.2 - p_bot.2)
  let α_a : ℝ := (η_ray / 2 - p_bot.2) / (p_top.2 - p_bot.2)
  have hqba_eq : qba = ((k_ray : ℝ) + α_b, (k_ray : ℝ) + α_a) := rfl
  have hPbotY' : p_bot.2 < -η_ray := hPbotY
  have hPtopY' : η_ray < p_top.2 := hPtopY
  have hden_pos : 0 < p_top.2 - p_bot.2 := by linarith
  have hαb_0 : 0 < α_b := by
    have : (k_ray : ℝ) < (k_ray : ℝ) + α_b := hQbaLo
    linarith
  have hαba : α_b < α_a := by
    have : (k_ray : ℝ) + α_b < (k_ray : ℝ) + α_a := hQbaMid
    linarith
  have hαa_1 : α_a < 1 := by
    have : (k_ray : ℝ) + α_a < (k_ray : ℝ) + 1 := hQbaHi
    linarith
  have hk_cast : ((k_ray : ℤ) : ℝ) = (k_ray : ℝ) := Int.cast_natCast k_ray
  have hqb_f : qb = f qba.1 := by
    change projXY (plCurve P.vertices ((picArcParamList P τ k_ray η_ray tc 73).getD (picArc73QbIdx tc) 0)) =
      f qba.1
    rw [hGetQb]
    rfl
  have hqa_f : qa = f qba.2 := by
    change projXY (plCurve P.vertices ((picArcParamList P τ k_ray η_ray tc 73).getD (picArc73QaIdx tc) 0)) =
      f qba.2
    rw [hGetQa]
    rfl
  have hqb_comb : qb = (1 - α_b) • p_bot + α_b • p_top := by
    rw [hqb_f]
    have h1 : qba.1 = ((k_ray : ℤ) : ℝ) + α_b := by rw [hqba_eq, hk_cast]
    rw [h1, hf_cell_interp (k_ray : ℤ) α_b ⟨le_of_lt hαb_0, le_of_lt (lt_trans hαba hαa_1)⟩, hk_cast]
  have hqa_comb : qa = (1 - α_a) • p_bot + α_a • p_top := by
    rw [hqa_f]
    have h1 : qba.2 = ((k_ray : ℤ) : ℝ) + α_a := by rw [hqba_eq, hk_cast]
    rw [h1, hf_cell_interp (k_ray : ℤ) α_a ⟨le_of_lt (lt_trans hαb_0 hαba), le_of_lt hαa_1⟩, hk_cast]
  have hqb_y : qb.2 = -(η_ray / 2) := by
    rw [hqb_comb]
    simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    dsimp [α_b]
    field_simp [ne_of_gt hden_pos]
    ring
  have hqa_y : qa.2 = η_ray / 2 := by
    rw [hqa_comb]
    simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    dsimp [α_a]
    field_simp [ne_of_gt hden_pos]
    ring
  have hqbqa_lt : qb.2 < qa.2 := by
    rw [hqb_y, hqa_y]; linarith
  let α_mid : ℝ := (α_b + α_a) / 2
  let t_mid73 : ℝ := (qba.1 + qba.2) / 2
  have hα_mid_mem : α_mid ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [α_mid]; linarith, by dsimp [α_mid]; linarith⟩
  have ht_mid_eq : t_mid73 = ((k_ray : ℤ) : ℝ) + α_mid := by
    dsimp [t_mid73, α_mid]; rw [hqba_eq, hk_cast]; ring
  have hmid73_comb : mid73 = (1 - α_mid) • p_bot + α_mid • p_top := by
    change (1 / 2 : ℝ) • qb + (1 / 2 : ℝ) • qa = _
    rw [hqb_comb, hqa_comb]
    ext <;> simp [α_mid] <;> ring
  have hmid73_f : mid73 = f t_mid73 := by
    rw [ht_mid_eq, hf_cell_interp (k_ray : ℤ) α_mid hα_mid_mem, hk_cast, ← hmid73_comb]
  have hmid73_y : mid73.2 = 0 := by
    change ((1 / 2 : ℝ) • qb + (1 / 2 : ℝ) • qa).2 = 0
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hqb_y, hqa_y]
    ring
  have hMid73Clear : ∀ x : ℝ, mid73.1 < x → (x, mid73.2) ∉ projXY '' P.image := by
    intro x hx
    have hq_eq : (1 - α_mid) • projXY (plCurve P.vertices (k_ray : ℝ)) +
        α_mid • projXY (plCurve P.vertices ((k_ray : ℝ) + 1)) = mid73 := hmid73_comb.symm
    have hy_in : mid73.2 ∈ Set.Icc (-η_ray) η_ray := by
      rw [hmid73_y]; exact ⟨by linarith, by linarith⟩
    have hcl := hStripClear α_mid hα_mid_mem
    dsimp only at hcl
    rw [hq_eq] at hcl
    exact hcl hy_in x hx
  have hSeg_qb_mid : segment ℝ qb mid73 ⊆ f '' Set.Ioo (τ 72) (τ 73) := by
    rw [hqb_f, hmid73_f,
      ← hf_cell_seg (k_ray : ℤ) qba.1 t_mid73
        (by rw [hk_cast]; linarith)
        (by dsimp [t_mid73]; linarith)
        (by rw [hk_cast]; dsimp [t_mid73]; linarith)]
    apply Set.image_mono
    intro x ⟨hx0, hx1⟩
    exact ⟨by linarith, by dsimp [t_mid73] at hx1; linarith⟩
  have hSeg_mid_qa : segment ℝ mid73 qa ⊆ f '' Set.Ioo (τ 72) (τ 73) := by
    rw [hmid73_f, hqa_f,
      ← hf_cell_seg (k_ray : ℤ) t_mid73 qba.2
        (by rw [hk_cast]; dsimp [t_mid73]; linarith)
        (by dsimp [t_mid73]; linarith)
        (by rw [hk_cast]; linarith)]
    apply Set.image_mono
    intro x ⟨hx0, hx1⟩
    exact ⟨by dsimp [t_mid73] at hx0; linarith, by linarith⟩
  
  have hRayDetOpp : ∀ (r : Fin 55) (j : ℕ),
      0 < det2D (picPortRayVec P.vertices τ r j) (picPortRayVec P.vertices τ r (j + 1)) ∧
      picPortRayVec P.vertices τ r (j + 2) = -picPortRayVec P.vertices τ r j := by
    intro r j
    have hdet_raw := (hCrossData ⟨r.val, r.isLt⟩).2.2.2
    let vu := deriv (projXY ∘ plCurve P.vertices) (τ ((piccirilloDiagram[r.val]'r.isLt).1 : ℤ))
    let vo := deriv (projXY ∘ plCurve P.vertices)
      (τ (crossingOverIn (piccirilloDiagram[r.val]'r.isLt) : ℤ))
    have hdet_sign : if crossingIsPos (piccirilloDiagram[r.val]'r.isLt) then
        0 < vo.1 * vu.2 - vo.2 * vu.1 else vo.1 * vu.2 - vo.2 * vu.1 < 0 := hdet_raw
    have hj4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hj4 with hj | hj | hj | hj
    · have hj1 : (j + 1) % 4 = 1 := by omega
      have hj2 : (j + 2) % 4 = 2 := by omega
      cases hpos : crossingIsPos (piccirilloDiagram[r.val]'r.isLt)
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hdet_sign
        refine ⟨?_, ?_⟩
        · simp only [picPortRayVec, det2D, hj, hj1, hpos, Bool.false_eq_true, ↓reduceIte,
            Prod.fst_neg, Prod.snd_neg]; linarith
        · simp only [picPortRayVec, hj, hj2, neg_neg]
      · simp only [hpos, ↓reduceIte] at hdet_sign
        refine ⟨?_, ?_⟩
        · simp only [picPortRayVec, det2D, hj, hj1, hpos, ↓reduceIte,
            Prod.fst_neg, Prod.snd_neg]; linarith
        · simp only [picPortRayVec, hj, hj2, neg_neg]
    · have hj1 : (j + 1) % 4 = 2 := by omega
      have hj2 : (j + 2) % 4 = 3 := by omega
      cases hpos : crossingIsPos (piccirilloDiagram[r.val]'r.isLt)
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hdet_sign
        refine ⟨?_, ?_⟩
        · simp only [picPortRayVec, det2D, hj, hj1, hpos, Bool.false_eq_true, ↓reduceIte,
            Prod.fst_neg, Prod.snd_neg]; linarith
        · simp only [picPortRayVec, hj, hj2, hpos, Bool.false_eq_true, ↓reduceIte, neg_neg]
      · simp only [hpos, ↓reduceIte] at hdet_sign
        refine ⟨?_, ?_⟩
        · simp only [picPortRayVec, det2D, hj, hj1, hpos, ↓reduceIte]; linarith
        · simp only [picPortRayVec, hj, hj2, hpos, ↓reduceIte]
    · have hj1 : (j + 1) % 4 = 3 := by omega
      have hj2 : (j + 2) % 4 = 0 := by omega
      cases hpos : crossingIsPos (piccirilloDiagram[r.val]'r.isLt)
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hdet_sign
        refine ⟨?_, ?_⟩
        · simp only [picPortRayVec, det2D, hj, hj1, hpos, Bool.false_eq_true, ↓reduceIte]; linarith
        · simp only [picPortRayVec, hj, hj2]
      · simp only [hpos, ↓reduceIte] at hdet_sign
        refine ⟨?_, ?_⟩
        · simp only [picPortRayVec, det2D, hj, hj1, hpos, ↓reduceIte,
            Prod.fst_neg, Prod.snd_neg]; linarith
        · simp only [picPortRayVec, hj, hj2]
    · have hj1 : (j + 1) % 4 = 0 := by omega
      have hj2 : (j + 2) % 4 = 1 := by omega
      cases hpos : crossingIsPos (piccirilloDiagram[r.val]'r.isLt)
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hdet_sign
        refine ⟨?_, ?_⟩
        · simp only [picPortRayVec, det2D, hj, hj1, hpos, Bool.false_eq_true, ↓reduceIte,
            Prod.fst_neg, Prod.snd_neg]; linarith
        · simp only [picPortRayVec, hj, hj2, hpos, Bool.false_eq_true, ↓reduceIte]
      · simp only [hpos, ↓reduceIte] at hdet_sign
        refine ⟨?_, ?_⟩
        · simp only [picPortRayVec, det2D, hj, hj1, hpos, ↓reduceIte,
            Prod.fst_neg, Prod.snd_neg]; linarith
        · simp only [picPortRayVec, hj, hj2, hpos, ↓reduceIte, neg_neg]
  have hTau110 : τ 110 = τ 0 + (P.vertices.length : ℝ) := by
    have h0 := hTauPer 0
    have h110_idx : (0 : ℤ) + ((2 * piccirilloDiagram.length : ℕ) : ℤ) = 110 := by decide
    rwa [h110_idx] at h0
  have hf_tau110 : f (τ 110) = f (τ 0) := by
    have h1 : τ 110 = τ 0 + ((1 : ℤ) : ℝ) * (P.vertices.length : ℝ) := by
      push_cast; linarith [hTau110]
    rw [h1]; exact hf_per (τ 0) 1
  have hderiv_tau110 : deriv f (τ 110) = deriv f (τ 0) := by
    have h1 : τ 110 = τ 0 + ((1 : ℤ) : ℝ) * (P.vertices.length : ℝ) := by
      push_cast; linarith [hTau110]
    rw [h1]; exact hderiv_per (τ 0) 1
  have hM_ge2 : ∀ a : ℕ, 2 ≤ picArcTotalSegs tc a := by
    intro a
    have hmid : 2 ≤ (if a == 73 then tc.1.1 + 1 + tc.1.2
        else if h : a - 1 < 110 then tc.2 ⟨a - 1, h⟩ else 2) := by
      split_ifs with h73 hlt
      · omega
      · exact hTc2 ⟨a - 1, hlt⟩
      · omega
    unfold picArcTotalSegs
    omega
  have hDiag_getD : ∀ r : Fin 55,
      piccirilloDiagram[r.val]'r.isLt = piccirilloDiagram.getD r.val (0, 0, 0, 0, false) :=
    fun r => (List.getD_eq_getElem piccirilloDiagram (0, 0, 0, 0, false)
      (show r.val < piccirilloDiagram.length from r.isLt)).symm
  have hEvCross_getD : ∀ r : Fin 55,
      ev (PicSkelVert.crossing r) =
        f (τ ((piccirilloDiagram.getD r.val (0, 0, 0, 0, false)).1 : ℤ)) :=
    fun r => congrArg (fun c : Crossing => f (τ (c.1 : ℤ))) (hDiag_getD r)
  have hCrossEq_getD : ∀ r : Fin 55,
      f (τ ((piccirilloDiagram.getD r.val (0, 0, 0, 0, false)).1 : ℤ)) =
        f (τ (crossingOverIn (piccirilloDiagram.getD r.val (0, 0, 0, 0, false)) : ℤ)) := by
    intro r
    have h1 := congrArg (fun c : Crossing => f (τ (c.1 : ℤ))) (hDiag_getD r).symm
    have h2 := congrArg (fun c : Crossing => f (τ (crossingOverIn c : ℤ))) (hDiag_getD r)
    exact (h1.trans (hCrossEq55 r)).trans h2
  have hRayVec_getD : ∀ (r : Fin 55) (j : ℕ),
      let c := piccirilloDiagram.getD r.val (0, 0, 0, 0, false)
      picPortRayVec P.vertices τ r j =
        match j % 4 with
        | 0 => -deriv f (τ (c.1 : ℤ))
        | 1 => if crossingIsPos c then deriv f (τ (crossingOverIn c : ℤ))
               else -deriv f (τ (crossingOverIn c : ℤ))
        | 2 => deriv f (τ (c.1 : ℤ))
        | _ => if crossingIsPos c then -deriv f (τ (crossingOverIn c : ℤ))
               else deriv f (τ (crossingOverIn c : ℤ)) :=
    fun r j => congrArg (fun c : Crossing =>
      match j % 4 with
      | 0 => -deriv f (τ (c.1 : ℤ))
      | 1 => if crossingIsPos c then deriv f (τ (crossingOverIn c : ℤ))
             else -deriv f (τ (crossingOverIn c : ℤ))
      | 2 => deriv f (τ (c.1 : ℤ))
      | _ => if crossingIsPos c then -deriv f (τ (crossingOverIn c : ℤ))
             else deriv f (τ (crossingOverIn c : ℤ))) (hDiag_getD r)
  have hPortCertBool : (List.finRange 55).all (fun r =>
      (List.finRange 4).all (fun j_fin =>
        let pVal := 4 * r.val + j_fin.val
        let j := j_fin.val
        let c := piccirilloDiagram.getD r.val (0, 0, 0, 0, false)
        let a := (diagramAllArcsFlat piccirilloDiagram).getD pVal 0
        decide (1 ≤ a ∧ a ≤ 110) &&
        if refPortIn piccirilloDiagram pVal then
          decide (picArcEndCrossing a = r) &&
          decide ((j = 0 ∧ a = c.1) ∨
                  (j = 1 ∧ crossingIsPos c = false ∧ a = crossingOverIn c) ∨
                  (j = 3 ∧ crossingIsPos c = true ∧ a = crossingOverIn c))
        else
          decide (picArcStartCrossing a = r) &&
          decide ((j = 2 ∧ (a = c.1 + 1 ∨ (a = 1 ∧ c.1 = 110))) ∨
                  (j = 1 ∧ crossingIsPos c = true ∧ a = crossingOverIn c + 1) ∨
                  (j = 3 ∧ crossingIsPos c = false ∧ a = crossingOverIn c + 1)))) = true := by
    decide
  have hPortCert : ∀ (p : ℕ) (hp : p < 220),
      let r : Fin 55 := ⟨p / 4, by omega⟩
      let j := p % 4
      let c := piccirilloDiagram.getD (p / 4) (0, 0, 0, 0, false)
      let a := (diagramAllArcsFlat piccirilloDiagram).getD p 0
      (1 ≤ a ∧ a ≤ 110) ∧
      (if refPortIn piccirilloDiagram p then
        picArcEndCrossing a = r ∧
        ((j = 0 ∧ a = c.1) ∨
         (j = 1 ∧ crossingIsPos c = false ∧ a = crossingOverIn c) ∨
         (j = 3 ∧ crossingIsPos c = true ∧ a = crossingOverIn c))
       else
        picArcStartCrossing a = r ∧
        ((j = 2 ∧ (a = c.1 + 1 ∨ (a = 1 ∧ c.1 = 110))) ∨
         (j = 1 ∧ crossingIsPos c = true ∧ a = crossingOverIn c + 1) ∨
         (j = 3 ∧ crossingIsPos c = false ∧ a = crossingOverIn c + 1))) := by
    intro p hp
    let r : Fin 55 := ⟨p / 4, by omega⟩
    let j_fin : Fin 4 := ⟨p % 4, by omega⟩
    have hp_eq : 4 * r.val + j_fin.val = p := by dsimp [r, j_fin]; omega
    have h1 := (List.all_eq_true.mp hPortCertBool) r (List.mem_finRange r)
    have h2 := (List.all_eq_true.mp h1) j_fin (List.mem_finRange j_fin)
    dsimp only [r, j_fin] at h2
    rw [hp_eq] at h2
    rw [Bool.and_eq_true] at h2
    rcases h2 with ⟨ha_b, hbranch⟩
    refine ⟨of_decide_eq_true ha_b, ?_⟩
    split_ifs at hbranch ⊢ with hRef
    · rw [Bool.and_eq_true] at hbranch
      exact ⟨of_decide_eq_true hbranch.1, of_decide_eq_true hbranch.2⟩
    · rw [Bool.and_eq_true] at hbranch
      exact ⟨of_decide_eq_true hbranch.1, of_decide_eq_true hbranch.2⟩
  have hCollar : ∀ (p : ℕ) (hp : p < 220),
      let r : Fin 55 := ⟨p / 4, by omega⟩
      let a := (diagramAllArcsFlat piccirilloDiagram).getD p 0
      let pts := picArcParamList P τ k_ray η_ray tc a
      let M := picArcTotalSegs tc a
      1 ≤ a ∧ a ≤ 110 ∧ 2 ≤ M ∧
      (if refPortIn piccirilloDiagram p then
        picArcEndCrossing a = r ∧
        picArcStartCrossing a = picPortOtherCrossing p ∧
        ∀ (hM1 : M - 1 < pts.length) (hM : M < pts.length),
          (0 : ℝ) < pts[M]'hM - pts[M - 1]'hM1 ∧
          ∀ s ∈ Set.Icc (0 : ℝ) (pts[M]'hM - pts[M - 1]'hM1),
            f (pts[M]'hM - s) =
              ev (PicSkelVert.crossing r) + s • picPortRayVec P.vertices τ r (p % 4) ∧
            segment ℝ (f (pts[M - 1]'hM1)) (f (pts[M]'hM - s)) =
              f '' Set.Icc (pts[M - 1]'hM1) (pts[M]'hM - s)
       else
        picArcStartCrossing a = r ∧
        picArcEndCrossing a = picPortOtherCrossing p ∧
        ∀ (h0 : 0 < pts.length) (h1 : 1 < pts.length),
          (0 : ℝ) < pts[1]'h1 - pts[0]'h0 ∧
          ∀ s ∈ Set.Icc (0 : ℝ) (pts[1]'h1 - pts[0]'h0),
            f (pts[0]'h0 + s) =
              ev (PicSkelVert.crossing r) + s • picPortRayVec P.vertices τ r (p % 4) ∧
            segment ℝ (f (pts[0]'h0 + s)) (f (pts[1]'h1)) =
              f '' Set.Icc (pts[0]'h0 + s) (pts[1]'h1)) := by
    intro p hp
    dsimp only
    have hPC := hPortCert p hp
    dsimp only at hPC
    have hev_r := hEvCross_getD ⟨p / 4, by omega⟩
    dsimp only at hev_r
    have hCrossEq := hCrossEq_getD ⟨p / 4, by omega⟩
    dsimp only at hCrossEq
    have hRayEq_p := hRayVec_getD ⟨p / 4, by omega⟩ (p % 4)
    dsimp only at hRayEq_p
    rw [Nat.mod_mod] at hRayEq_p
    set c := piccirilloDiagram.getD (p / 4) (0, 0, 0, 0, false)
    set a := (diagramAllArcsFlat piccirilloDiagram).getD p 0
    set pts := picArcParamList P τ k_ray η_ray tc a
    set M := picArcTotalSegs tc a
    obtain ⟨⟨ha1, ha110⟩, hBr⟩ := hPC
    have hM2 : 2 ≤ M := hM_ge2 a
    have hAP := hArcPts a ha1 ha110
    dsimp only at hAP
    have hLenPts : pts.length = M + 1 := hAP.1
    have hPts0 := hAP.2.2.1
    have hPtsM := hAP.2.2.2.1
    have hUnit := hAP.2.2.2.2.1
    refine ⟨ha1, ha110, hM2, ?_⟩
    cases hRef : refPortIn piccirilloDiagram p
    · 
      simp only [hRef, Bool.false_eq_true, ↓reduceIte] at hBr ⊢
      rcases hBr with ⟨hStartEq, hCases⟩
      have hOther : picArcEndCrossing a = picPortOtherCrossing p := by
        simp [picPortOtherCrossing, hRef, a]
      refine ⟨hStartEq, hOther, ?_⟩
      intro h0 h1
      obtain ⟨h01_lt, m, hm_lo, hm_hi⟩ := hUnit 0 h1
      change pts[0]'h0 < pts[1]'h1 at h01_lt
      change (m : ℝ) ≤ pts[0]'h0 at hm_lo
      change pts[1]'h1 ≤ (m : ℝ) + 1 at hm_hi
      have hp0_eq : pts[0]'h0 = τ ((a : ℤ) - 1) := hPts0 h0
      have hp0_ne : pts[0]'h0 ≠ (m : ℝ) := by
        rw [hp0_eq]; exact hTauNotInt ((a : ℤ) - 1) m
      have hp0_gt : (m : ℝ) < pts[0]'h0 := lt_of_le_of_ne hm_lo hp0_ne.symm
      have hp0_lt1 : pts[0]'h0 < (m : ℝ) + 1 := lt_of_lt_of_le h01_lt hm_hi
      refine ⟨by linarith, ?_⟩
      intro s ⟨hs0, hs1⟩
      have htan := hf_cell_tan m (pts[0]'h0) ⟨hp0_gt, hp0_lt1⟩ (pts[0]'h0 + s)
        ⟨by linarith, by linarith⟩
      have hseg := (hf_cell_seg m (pts[0]'h0 + s) (pts[1]'h1)
        (by linarith) (by linarith) hm_hi).symm
      have htan' : f (pts[0]'h0 + s) =
          f (τ ((a : ℤ) - 1)) + s • deriv f (τ ((a : ℤ) - 1)) := by
        rw [htan, hp0_eq, add_sub_cancel_left]
      refine ⟨?_, hseg⟩
      rw [htan', hev_r, hRayEq_p]
      rcases hCases with ⟨hj2, ha_or⟩ | ⟨hj1, hpos, ha_eq⟩ | ⟨hj3, hpos, ha_eq⟩
      · rcases ha_or with ha_eq | ⟨ha_eq, hc1_110⟩
        · have hz : ((a : ℤ) - 1) = (c.1 : ℤ) := by omega
          rw [hz, hj2]; rfl
        · have hz0 : ((a : ℤ) - 1) = 0 := by omega
          have hc1_z : (c.1 : ℤ) = 110 := by exact_mod_cast hc1_110
          rw [hz0, hj2, hc1_z, ← hf_tau110, ← hderiv_tau110]; rfl
      · have hz : ((a : ℤ) - 1) = (crossingOverIn c : ℤ) := by omega
        rw [hz, ← hCrossEq, hj1]
        simp only [hpos, ↓reduceIte]
      · have hz : ((a : ℤ) - 1) = (crossingOverIn c : ℤ) := by omega
        rw [hz, ← hCrossEq, hj3]
        simp only [hpos, Bool.false_eq_true, ↓reduceIte]
    · 
      simp only [hRef, ↓reduceIte] at hBr ⊢
      rcases hBr with ⟨hEndEq, hCases⟩
      have hOther : picArcStartCrossing a = picPortOtherCrossing p := by
        simp [picPortOtherCrossing, hRef, a]
      refine ⟨hEndEq, hOther, ?_⟩
      intro hM1 hM
      have hM_idx : M - 1 + 1 = M := by omega
      have hM' : M - 1 + 1 < pts.length := by omega
      obtain ⟨h_lt_step, m, hm_lo, hm_hi⟩ := hUnit (M - 1) hM'
      change pts[M - 1]'hM1 < pts[M - 1 + 1]'hM' at h_lt_step
      change (m : ℝ) ≤ pts[M - 1]'hM1 at hm_lo
      change pts[M - 1 + 1]'hM' ≤ (m : ℝ) + 1 at hm_hi
      have hget_M : pts[M - 1 + 1]'hM' = pts[M]'hM := by simp [hM_idx]
      rw [hget_M] at h_lt_step hm_hi
      have hpM_eq : pts[M]'hM = τ (a : ℤ) := hPtsM hM
      have hpM_ne : pts[M]'hM ≠ (m : ℝ) + 1 := by
        rw [hpM_eq]
        have hm1_cast : (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) := by push_cast; ring
        rw [hm1_cast]
        exact hTauNotInt (a : ℤ) (m + 1)
      have hpM_lt1 : pts[M]'hM < (m : ℝ) + 1 := lt_of_le_of_ne hm_hi hpM_ne
      have hpM_gt0 : (m : ℝ) < pts[M]'hM := lt_of_le_of_lt hm_lo h_lt_step
      refine ⟨by linarith, ?_⟩
      intro s ⟨hs0, hs1⟩
      have htan := hf_cell_tan m (pts[M]'hM) ⟨hpM_gt0, hpM_lt1⟩ (pts[M]'hM - s)
        ⟨by linarith, by linarith⟩
      have hseg := (hf_cell_seg m (pts[M - 1]'hM1) (pts[M]'hM - s)
        hm_lo (by linarith) (by linarith)).symm
      have htan' : f (pts[M]'hM - s) =
          f (τ (a : ℤ)) + s • (-deriv f (τ (a : ℤ))) := by
        rw [htan, hpM_eq]
        ext <;> simp
      refine ⟨?_, hseg⟩
      rw [htan', hev_r, hRayEq_p]
      rcases hCases with ⟨hj0, ha_eq⟩ | ⟨hj1, hpos, ha_eq⟩ | ⟨hj3, hpos, ha_eq⟩
      · rw [ha_eq, hj0]; rfl
      · rw [ha_eq, ← hCrossEq, hj1]
        simp only [hpos, Bool.false_eq_true, ↓reduceIte]
      · rw [ha_eq, ← hCrossEq, hj3]
        simp only [hpos, ↓reduceIte]
  have hStepAlign : ∀ p : ℕ, ∀ hp : p < 220,
      let r : Fin 55 := ⟨p / 4, by omega⟩
      ∃ lam : ℝ, 0 < lam ∧
        ev (picPortStepVert tc p) =
          ev (PicSkelVert.crossing r) + lam • picPortRayVec P.vertices τ r (p % 4) := by
    intro p hp
    dsimp only
    have hColP := hCollar p hp
    dsimp only at hColP
    set r : Fin 55 := ⟨p / 4, by omega⟩
    set a := (diagramAllArcsFlat piccirilloDiagram).getD p 0
    set ch := picArcVertIDs tc a
    set pts := picArcParamList P τ k_ray η_ray tc a
    set M := picArcTotalSegs tc a
    obtain ⟨ha1, ha110, hM2, hCol⟩ := hColP
    have hAP := hArcPts a ha1 ha110
    dsimp only at hAP
    have hLenPts : pts.length = M + 1 := hAP.1
    have hMapCh : ch.map ev = pts.map f := hAP.2.1
    have hLenCh : ch.length = M + 1 := by
      have h1 := congrArg List.length hMapCh
      simp only [List.length_map] at h1
      exact h1.trans hLenPts
    cases hRef : refPortIn piccirilloDiagram p
    · 
      simp only [hRef, Bool.false_eq_true, ↓reduceIte] at hCol
      have h0 : 0 < pts.length := by omega
      have h1 : 1 < pts.length := by omega
      have h1_ch : 1 < ch.length := by omega
      obtain ⟨_, _, hStep⟩ := hCol
      obtain ⟨hΔ_pos, hRayFn⟩ := hStep h0 h1
      set Δ := pts[1]'h1 - pts[0]'h0
      obtain ⟨hRayEq, _⟩ := hRayFn Δ ⟨le_of_lt hΔ_pos, le_refl Δ⟩
      have hpt_step : pts[0]'h0 + Δ = pts[1]'h1 := by dsimp [Δ]; ring
      rw [hpt_step] at hRayEq
      have hVertEq : picPortStepVert tc p = ch[1]'h1_ch := by
        unfold picPortStepVert
        change (if refPortIn piccirilloDiagram p then ch.reverse else ch).getD 1 _ = _
        simp only [hRef, Bool.false_eq_true, ↓reduceIte]
        exact List.getD_eq_getElem ch _ h1_ch
      have hev_step : ev (ch[1]'h1_ch) = f (pts[1]'h1) := by
        have hget := congrArg (fun L => L[1]?) hMapCh
        simp only [List.getElem?_map, List.getElem?_eq_getElem h1_ch,
          List.getElem?_eq_getElem h1, Option.map_some, Option.some.injEq] at hget
        exact hget
      exact ⟨Δ, hΔ_pos, by rw [hVertEq, hev_step, hRayEq]⟩
    · 
      simp only [hRef, ↓reduceIte] at hCol
      have hM1 : M - 1 < pts.length := by omega
      have hM : M < pts.length := by omega
      have hM1_ch : M - 1 < ch.length := by omega
      have h1_rev : 1 < ch.reverse.length := by simp [hLenCh]; omega
      obtain ⟨_, _, hStep⟩ := hCol
      obtain ⟨hΔ_pos, hRayFn⟩ := hStep hM1 hM
      set Δ := pts[M]'hM - pts[M - 1]'hM1
      obtain ⟨hRayEq, _⟩ := hRayFn Δ ⟨le_of_lt hΔ_pos, le_refl Δ⟩
      have hpt_step : pts[M]'hM - Δ = pts[M - 1]'hM1 := by dsimp [Δ]; ring
      rw [hpt_step] at hRayEq
      have hVertEq : picPortStepVert tc p = ch[M - 1]'hM1_ch := by
        unfold picPortStepVert
        change (if refPortIn piccirilloDiagram p then ch.reverse else ch).getD 1 _ = _
        simp only [hRef, ↓reduceIte]
        rw [List.getD_eq_getElem ch.reverse _ h1_rev, List.getElem_reverse]
        have hidx : ch.length - 1 - 1 = M - 1 := by omega
        simp [hidx]
      have hev_step : ev (ch[M - 1]'hM1_ch) = f (pts[M - 1]'hM1) := by
        have hget := congrArg (fun L => L[M - 1]?) hMapCh
        simp only [List.getElem?_map, List.getElem?_eq_getElem hM1_ch,
          List.getElem?_eq_getElem hM1, Option.map_some, Option.some.injEq] at hget
        exact hget
      exact ⟨Δ, hΔ_pos, by rw [hVertEq, hev_step, hRayEq]⟩
  
  have hEndCertBool : (List.finRange 11).all (fun g =>
      (List.finRange 10).all (fun k =>
        let b := 10 * g.val + k.val + 1
        let r_end := picArcEndCrossing b
        let c := piccirilloDiagram[r_end.val]'r_end.isLt
        decide (c.1 = b ∨ crossingOverIn c = b))) = true := by
    decide
  have hEndEq : ∀ b : ℕ, 1 ≤ b → b ≤ 110 →
      f (τ ((b : ℤ) - 1)) = ev (PicSkelVert.crossing (picArcStartCrossing b)) ∧
      f (τ (b : ℤ)) = ev (PicSkelVert.crossing (picArcEndCrossing b)) := by
    have hEndOnly : ∀ b : ℕ, 1 ≤ b → b ≤ 110 →
        f (τ (b : ℤ)) = ev (PicSkelVert.crossing (picArcEndCrossing b)) := by
      intro b hb1 hb110
      let g : Fin 11 := ⟨(b - 1) / 10, by omega⟩
      let k : Fin 10 := ⟨(b - 1) % 10, by omega⟩
      have hb_eq : 10 * g.val + k.val + 1 = b := by dsimp [g, k]; omega
      have h1 := (List.all_eq_true.mp hEndCertBool) g (List.mem_finRange g)
      have h2 := (List.all_eq_true.mp h1) k (List.mem_finRange k)
      dsimp only at h2
      rw [hb_eq] at h2
      have hCrossB := hCrossEq55 (picArcEndCrossing b)
      rcases of_decide_eq_true h2 with hc1 | hco
      · exact (congrArg (fun n : ℕ => f (τ (n : ℤ))) hc1).symm
      · exact (congrArg (fun n : ℕ => f (τ (n : ℤ))) hco.symm).trans hCrossB.symm
    intro b hb1 hb110
    refine ⟨?_, hEndOnly b hb1 hb110⟩
    by_cases hb_one : b = 1
    · subst hb_one
      have hstart1 : picArcStartCrossing 1 = picArcEndCrossing 110 := rfl
      rw [hstart1]
      norm_num
      rw [← hf_tau110]
      exact hEndOnly 110 (by omega) (by omega)
    · have hb2 : 2 ≤ b := by omega
      have hbeq : (b == 1) = false := by
        rw [beq_eq_false_iff_ne]; exact hb_one
      have hstart_b : picArcStartCrossing b = picArcEndCrossing (b - 1) := by
        unfold picArcStartCrossing; simp [hbeq]
      have hz : ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) := by omega
      rw [hstart_b, hz]
      exact hEndOnly (b - 1) (by omega) (by omega)
  refine ⟨hEtaBounds, ⟨hqbqa_lt, hMid73Clear⟩, hRayDetOpp, hStepAlign, ?_⟩
  intro Q faceArcs faceVerts hLenQ hSqQ hFA hSub
  have hEdgeParam : ∀ z ∈ polyEdgeSet2D Q,
      ∃ a ∈ faceArcs, 1 ≤ a ∧ a ≤ 110 ∧
        ∃ t ∈ Set.Icc (τ ((a : ℤ) - 1)) (τ (a : ℤ)), f t = z := by
    intro z hz
    have hz_u := hSub hz
    simp only [Set.mem_iUnion, exists_prop] at hz_u
    rcases hz_u with ⟨a, ha_mem, uv, huv_mem, hz_seg⟩
    obtain ⟨ha1, ha110, _, _⟩ := hFA a ha_mem
    obtain ⟨_, _, _, _, _, hUnionEq⟩ := hArcPts a ha1 ha110
    have hz_img : z ∈ f '' Set.Icc (τ ((a : ℤ) - 1)) (τ (a : ℤ)) := by
      rw [← hUnionEq]
      exact Set.mem_biUnion huv_mem hz_seg
    rcases hz_img with ⟨t, ht_mem, hft⟩
    exact ⟨a, ha_mem, ha1, ha110, t, ht_mem, hft⟩
  have hSubImg : polyEdgeSet2D Q ⊆ projXY '' P.image := by
    intro z hz
    obtain ⟨_, _, _, _, t, _, rfl⟩ := hEdgeParam z hz
    exact ⟨plCurve P.vertices t, hpl_mem_img t, rfl⟩
  have hOpenDisj : ∀ b : ℕ, 1 ≤ b → b ≤ 110 → b ∉ faceArcs →
      Disjoint (f '' Set.Ioo (τ ((b : ℤ) - 1)) (τ (b : ℤ))) (polyEdgeSet2D Q) := by
    intro b hb1 hb110 hb_not
    rw [Set.disjoint_left]
    rintro z ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩ hz_edge
    obtain ⟨a, ha_mem, ha1, ha110, t, ⟨ht_lo, ht_hi⟩, hft⟩ := hEdgeParam (f s) hz_edge
    have hab_ne : a ≠ b := fun h => hb_not (h ▸ ha_mem)
    have hs_ioo : s ∈ Set.Ioo (τ ((b : ℤ) - 1)) (τ (((b : ℤ) - 1) + 1)) := by
      have : ((b : ℤ) - 1) + 1 = (b : ℤ) := by ring
      rw [this]; exact ⟨hs_lo, hs_hi⟩
    rcases eq_or_lt_of_le ht_lo with rfl | ht_gt
    · exact hOpenTau ((b : ℤ) - 1) ((a : ℤ) - 1) s hs_ioo hft.symm
    · rcases eq_or_lt_of_le ht_hi with rfl | ht_lt
      · exact hOpenTau ((b : ℤ) - 1) (a : ℤ) s hs_ioo hft.symm
      · have ht_ioo : t ∈ Set.Ioo (τ ((a : ℤ) - 1)) (τ (((a : ℤ) - 1) + 1)) := by
          have : ((a : ℤ) - 1) + 1 = (a : ℤ) := by ring
          rw [this]; exact ⟨ht_gt, ht_lt⟩
        obtain ⟨m, hm_diff⟩ := hOpenInj ((b : ℤ) - 1) ((a : ℤ) - 1) s hs_ioo t ht_ioo hft.symm
        have hs0 : τ 0 < s := lt_of_le_of_lt (hTauMono.monotone (by omega)) hs_lo
        have hs110 : s < τ 0 + (P.vertices.length : ℝ) := by
          have : τ (b : ℤ) ≤ τ 110 := hTauMono.monotone (by omega)
          linarith [hTau110]
        have ht0 : τ 0 < t := lt_of_le_of_lt (hTauMono.monotone (by omega)) ht_gt
        have ht110 : t < τ 0 + (P.vertices.length : ℝ) := by
          have : τ (a : ℤ) ≤ τ 110 := hTauMono.monotone (by omega)
          linarith [hTau110]
        have hm0 : m = 0 := by
          by_contra hm_ne
          rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
          · have hm_le : (m : ℝ) ≤ -1 := by
              have : m ≤ -1 := by omega
              exact_mod_cast this
            have hmul : (m : ℝ) * (P.vertices.length : ℝ) ≤ (-1 : ℝ) * (P.vertices.length : ℝ) :=
              mul_le_mul_of_nonneg_right hm_le (le_of_lt hN_pos)
            linarith
          · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by
              have : 1 ≤ m := by omega
              exact_mod_cast this
            have hmul : (1 : ℝ) * (P.vertices.length : ℝ) ≤ (m : ℝ) * (P.vertices.length : ℝ) :=
              mul_le_mul_of_nonneg_right hm_ge (le_of_lt hN_pos)
            linarith
        have hst_eq : s = t := by
          subst hm0; simp at hm_diff; linarith
        subst hst_eq
        have hba : (b : ℤ) - 1 < (a : ℤ) := hTauMono.lt_iff_lt.mp (lt_trans hs_lo ht_lt)
        have hab : (a : ℤ) - 1 < (b : ℤ) := hTauMono.lt_iff_lt.mp (lt_trans ht_gt hs_hi)
        omega
  have hCrossNotMem : ∀ v : Fin 55, v.val ∉ faceVerts →
      ev (PicSkelVert.crossing v) ∉ polyEdgeSet2D Q := by
    intro v hv_not hz_edge
    obtain ⟨a, ha_mem, ha1, ha110, t, ⟨ht_lo, ht_hi⟩, hft⟩ :=
      hEdgeParam (ev (PicSkelVert.crossing v)) hz_edge
    obtain ⟨_, _, hStartIn, hEndIn⟩ := hFA a ha_mem
    obtain ⟨hEndA_start, hEndA_end⟩ := hEndEq a ha1 ha110
    rcases eq_or_lt_of_le ht_lo with rfl | ht_gt
    · rw [hEndA_start] at hft
      by_cases hsv : picArcStartCrossing a = v
      · exact hv_not (hsv ▸ hStartIn)
      · exact hCrossDist55 v (picArcStartCrossing a) hsv hft.symm
    · rcases eq_or_lt_of_le ht_hi with rfl | ht_lt
      · rw [hEndA_end] at hft
        by_cases hev : picArcEndCrossing a = v
        · exact hv_not (hev ▸ hEndIn)
        · exact hCrossDist55 v (picArcEndCrossing a) hev hft.symm
      · have ht_ioo : t ∈ Set.Ioo (τ ((a : ℤ) - 1)) (τ (((a : ℤ) - 1) + 1)) := by
          have : ((a : ℤ) - 1) + 1 = (a : ℤ) := by ring
          rw [this]; exact ⟨ht_gt, ht_lt⟩
        exact hOpenTau ((a : ℤ) - 1) ((piccirilloDiagram[v.val]'v.isLt).1 : ℤ) t ht_ioo hft
  
  have hDisj_Ioo : ∀ (b : ℕ) (I : Set ℝ),
      1 ≤ b → b ≤ 110 → b ∉ faceArcs →
      I ⊆ Set.Ioo (τ ((b : ℤ) - 1)) (τ (b : ℤ)) →
      Disjoint (f '' I) (polyEdgeSet2D Q) := by
    intro b I hb1 hb110 hb_not hI
    exact Disjoint.mono_left (Set.image_mono hI) (hOpenDisj b hb1 hb110 hb_not)
  have hDisj_Ico : ∀ (b : ℕ) (I : Set ℝ),
      1 ≤ b → b ≤ 110 → b ∉ faceArcs →
      (picArcStartCrossing b).val ∉ faceVerts →
      I ⊆ Set.Ico (τ ((b : ℤ) - 1)) (τ (b : ℤ)) →
      Disjoint (f '' I) (polyEdgeSet2D Q) := by
    intro b I hb1 hb110 hb_not hStartNot hI
    rw [Set.disjoint_left]
    rintro z ⟨x, hxI, rfl⟩ hz_edge
    obtain ⟨hx_lo, hx_hi⟩ := hI hxI
    rcases eq_or_lt_of_le hx_lo with rfl | hx_gt
    · rw [(hEndEq b hb1 hb110).1] at hz_edge
      exact hCrossNotMem (picArcStartCrossing b) hStartNot hz_edge
    · exact Set.disjoint_left.mp (hOpenDisj b hb1 hb110 hb_not) ⟨x, ⟨hx_gt, hx_hi⟩, rfl⟩ hz_edge
  have hDisj_Ioc : ∀ (b : ℕ) (I : Set ℝ),
      1 ≤ b → b ≤ 110 → b ∉ faceArcs →
      (picArcEndCrossing b).val ∉ faceVerts →
      I ⊆ Set.Ioc (τ ((b : ℤ) - 1)) (τ (b : ℤ)) →
      Disjoint (f '' I) (polyEdgeSet2D Q) := by
    intro b I hb1 hb110 hb_not hEndNot hI
    rw [Set.disjoint_left]
    rintro z ⟨x, hxI, rfl⟩ hz_edge
    obtain ⟨hx_lo, hx_hi⟩ := hI hxI
    rcases eq_or_lt_of_le hx_hi with rfl | hx_lt
    · rw [(hEndEq b hb1 hb110).2] at hz_edge
      exact hCrossNotMem (picArcEndCrossing b) hEndNot hz_edge
    · exact Set.disjoint_left.mp (hOpenDisj b hb1 hb110 hb_not) ⟨x, ⟨hx_lo, hx_lt⟩, rfl⟩ hz_edge
  have hDisj_Icc : ∀ (b : ℕ) (I : Set ℝ),
      1 ≤ b → b ≤ 110 → b ∉ faceArcs →
      (picArcStartCrossing b).val ∉ faceVerts →
      (picArcEndCrossing b).val ∉ faceVerts →
      I ⊆ Set.Icc (τ ((b : ℤ) - 1)) (τ (b : ℤ)) →
      Disjoint (f '' I) (polyEdgeSet2D Q) := by
    intro b I hb1 hb110 hb_not hStartNot hEndNot hI
    rw [Set.disjoint_left]
    rintro z ⟨x, hxI, rfl⟩ hz_edge
    obtain ⟨hx_lo, hx_hi⟩ := hI hxI
    rcases eq_or_lt_of_le hx_hi with rfl | hx_lt
    · rw [(hEndEq b hb1 hb110).2] at hz_edge
      exact hCrossNotMem (picArcEndCrossing b) hEndNot hz_edge
    · exact Set.disjoint_left.mp
        (hDisj_Ico b {x} hb1 hb110 hb_not hStartNot (fun y hy => by rw [hy]; exact ⟨hx_lo, hx_lt⟩))
        ⟨x, rfl, rfl⟩ hz_edge
  
  have hPtsMono : ∀ (b : ℕ), 1 ≤ b → b ≤ 110 →
      let pts := picArcParamList P τ k_ray η_ray tc b
      ∀ (i j : ℕ) (hij : i ≤ j) (hj : j < pts.length),
        pts[i]'(Nat.lt_of_le_of_lt hij hj) ≤ pts[j]'hj := by
    intro b hb1 hb110 pts i j hij hj
    obtain ⟨_, _, _, _, hUnit, _⟩ := hArcPts b hb1 hb110
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have hk : i + d < pts.length := Nat.lt_of_succ_lt hj
      exact le_trans (ih (Nat.le_add_right i d) hk) (le_of_lt (hUnit (i + d) hj).1)
  have hChainInv : ∀ (b : ℕ), 1 ≤ b → b ≤ 110 →
      let pts := picArcParamList P τ k_ray η_ray tc b
      ∀ (i j : ℕ) (hij : i ≤ j) (hj : j < pts.length),
        Disjoint (f '' Set.Icc (pts[i]'(Nat.lt_of_le_of_lt hij hj)) (pts[j]'hj))
          (polyEdgeSet2D Q) →
        wRay Q (f (pts[i]'(Nat.lt_of_le_of_lt hij hj))) = wRay Q (f (pts[j]'hj)) := by
    intro b hb1 hb110 pts i j hij hj hDisj
    obtain ⟨_, _, _, _, hUnit, _⟩ := hArcPts b hb1 hb110
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => rfl
    | succ d ih =>
      have hk : i + d < pts.length := Nat.lt_of_succ_lt hj
      have h_ik : pts[i]'(Nat.lt_of_le_of_lt (Nat.le_add_right i d) hk) ≤ pts[i + d]'hk :=
        hPtsMono b hb1 hb110 i (i + d) (Nat.le_add_right i d) hk
      obtain ⟨h_step_lt, m, hm_lo, hm_hi⟩ := hUnit (i + d) hj
      have hDisj_ik : Disjoint
          (f '' Set.Icc (pts[i]'(Nat.lt_of_le_of_lt (Nat.le_add_right i d) hk)) (pts[i + d]'hk))
          (polyEdgeSet2D Q) := by
        refine hDisj.mono_left (Set.image_mono ?_)
        intro x hx
        exact ⟨hx.1, le_trans hx.2 (le_of_lt h_step_lt)⟩
      have hDisj_step : Disjoint
          (segment ℝ (f (pts[i + d]'hk)) (f (pts[i + d + 1]'hj)))
          (polyEdgeSet2D Q) := by
        rw [← hf_cell_seg m (pts[i + d]'hk) (pts[i + d + 1]'hj)
          hm_lo (le_of_lt h_step_lt) hm_hi]
        refine hDisj.mono_left (Set.image_mono ?_)
        intro x hx
        exact ⟨le_trans h_ik hx.1, hx.2⟩
      exact (ih (Nat.le_add_right i d) hk hDisj_ik).trans
        (hSegInv Q hLenQ (f (pts[i + d]'hk)) (f (pts[i + d + 1]'hj)) hDisj_step)
  
  have hAP73 := hArcPts 73 (by omega) (by omega)
  dsimp only at hAP73
  set pts₇₃ := picArcParamList P τ k_ray η_ray tc 73
  set M₇₃ := picArcTotalSegs tc 73
  have hLen73 : pts₇₃.length = M₇₃ + 1 := hAP73.1
  have hPts73_0 := hAP73.2.2.1
  have hPts73_M := hAP73.2.2.2.1
  have hM73_eq : M₇₃ = tc.1.1 + 1 + tc.1.2 + 2 := by
    have hso : picArcStartIsOver 73 = false := by decide
    have heo : picArcEndIsOver 73 = true := by decide
    change picArcTotalSegs tc 73 = _
    dsimp [picArcTotalSegs]
    simp [hso, heo]
  have hQb_ge1 : 1 ≤ picArc73QbIdx tc := by dsimp [picArc73QbIdx]; omega
  have hQa_leM1 : picArc73QaIdx tc ≤ M₇₃ - 1 := by dsimp [picArc73QaIdx]; omega
  have hQb_lt : picArc73QbIdx tc < pts₇₃.length := by dsimp [picArc73QbIdx]; omega
  have hQa_lt : picArc73QaIdx tc < pts₇₃.length := by dsimp [picArc73QaIdx]; omega
  have hPts73_qb : pts₇₃[picArc73QbIdx tc]'hQb_lt = qba.1 := by
    rw [← List.getD_eq_getElem pts₇₃ 0 hQb_lt]; exact hGetQb
  have hPts73_qa : pts₇₃[picArc73QaIdx tc]'hQa_lt = qba.2 := by
    rw [← List.getD_eq_getElem pts₇₃ 0 hQa_lt]; exact hGetQa
  have hStart73_val : (picArcStartCrossing 73).val = 22 := by decide
  have hEnd73_val : (picArcEndCrossing 73).val = 35 := by decide
  
  have hMid73Zero : 73 ∉ faceArcs → wRay Q mid73 = 0 := by
    intro h73not
    have ht_mid_in : t_mid73 ∈ Set.Ioo (τ (((73 : ℕ) : ℤ) - 1)) (τ ((73 : ℕ) : ℤ)) := by
      norm_num
      exact ⟨by dsimp [t_mid73]; linarith, by dsimp [t_mid73]; linarith⟩
    have hmid_not_edge : mid73 ∉ polyEdgeSet2D Q := by
      rw [hmid73_f]
      exact Set.disjoint_left.mp (hOpenDisj 73 (by omega) (by omega) h73not)
        ⟨t_mid73, ht_mid_in, rfl⟩
    let z_far : ℝ × ℝ := (max R mid73.1 + 1, mid73.2)
    have hz_far_R : R < z_far.1 := lt_of_le_of_lt (le_max_left R mid73.1) (by linarith)
    have hz_far_mid : mid73.1 < z_far.1 := lt_of_le_of_lt (le_max_right R mid73.1) (by linarith)
    have hfar0 : wRay Q z_far = 0 := hFarEastW R Q hSqQ z_far hz_far_R
    have hDisj_ray : Disjoint (segment ℝ mid73 z_far) (polyEdgeSet2D Q) := by
      rw [Set.disjoint_left]
      intro z hz_seg hz_edge
      rw [segment_eq_image] at hz_seg
      rcases hz_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      dsimp only at hz_edge
      rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
      · simp only [sub_zero, one_smul, zero_smul, add_zero] at hz_edge
        exact hmid_not_edge hz_edge
      · have hz2 : ((1 - θ) • mid73 + θ • z_far).2 = mid73.2 := by
          simp [z_far]; ring
        have hz1 : mid73.1 < ((1 - θ) • mid73 + θ • z_far).1 := by
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          have hprod : 0 < θ * (z_far.1 - mid73.1) := mul_pos hθ_pos (by linarith)
          linarith
        have hpair : (1 - θ) • mid73 + θ • z_far =
            (((1 - θ) • mid73 + θ • z_far).1, mid73.2) := by
          ext; rfl; exact hz2
        rw [hpair] at hz_edge
        exact hMid73Clear _ hz1 (hSubImg hz_edge)
    exact (hSegInv Q hLenQ mid73 z_far hDisj_ray).trans hfar0
  
  have hQ0Cross : ∀ q₀ : ℕ, ∀ hq₀ : q₀ < 220,
      73 ∉ faceArcs → (q₀ = 90 ∨ q₀ = 143) → (q₀ / 4) ∉ faceVerts →
      wRay Q (ev (PicSkelVert.crossing ⟨q₀ / 4, by omega⟩)) = wRay Q mid73 := by
    intro q₀ hq₀ h73not hq₀_or hq₀_notV
    have hDisj73 : Disjoint (f '' Set.Ioo (τ 72) (τ 73)) (polyEdgeSet2D Q) := by
      simpa using hOpenDisj 73 (by omega) (by omega) h73not
    have h0_73 : 0 < pts₇₃.length := by omega
    have hM_73 : M₇₃ < pts₇₃.length := by omega
    obtain ⟨hEnd73_s, hEnd73_e⟩ := hEndEq 73 (by omega) (by omega)
    norm_num at hEnd73_s hEnd73_e
    rcases hq₀_or with rfl | rfl
    · have hr_eq : (⟨90 / 4, by omega⟩ : Fin 55) = picArcStartCrossing 73 := by
        ext; dsimp; rw [hStart73_val]
      have hStartNot : (picArcStartCrossing 73).val ∉ faceVerts := by
        rw [hStart73_val]; exact hq₀_notV
      have hp0_eq : pts₇₃[0]'h0_73 = τ 72 := by simpa using hPts73_0 h0_73
      have hDisj_sub : Disjoint
          (f '' Set.Icc (pts₇₃[0]'h0_73) (pts₇₃[picArc73QbIdx tc]'hQb_lt))
          (polyEdgeSet2D Q) :=
        hDisj_Ico 73 _ (by omega) (by omega) h73not hStartNot (by
          rw [hp0_eq, hPts73_qb]
          intro x ⟨hx0, hx1⟩
          norm_num
          exact ⟨hx0, by linarith⟩)
      have hw1 : wRay Q (f (pts₇₃[0]'h0_73)) = wRay Q qb := by
        have hc := hChainInv 73 (by omega) (by omega) 0 (picArc73QbIdx tc) (Nat.zero_le _) hQb_lt hDisj_sub
        rwa [hPts73_qb, ← hqb_f] at hc
      have hw2 : wRay Q qb = wRay Q mid73 :=
        hSegInv Q hLenQ qb mid73 (Disjoint.mono_left hSeg_qb_mid hDisj73)
      rw [hr_eq, ← hEnd73_s, ← hp0_eq, hw1, hw2]
    · have hr_eq : (⟨143 / 4, by omega⟩ : Fin 55) = picArcEndCrossing 73 := by
        ext; dsimp; rw [hEnd73_val]
      have hEndNot : (picArcEndCrossing 73).val ∉ faceVerts := by
        rw [hEnd73_val]; exact hq₀_notV
      have hpM_eq : pts₇₃[M₇₃]'hM_73 = τ 73 := by simpa using hPts73_M hM_73
      have hQa_le_M : picArc73QaIdx tc ≤ M₇₃ := by omega
      have hDisj_sub : Disjoint
          (f '' Set.Icc (pts₇₃[picArc73QaIdx tc]'hQa_lt) (pts₇₃[M₇₃]'hM_73))
          (polyEdgeSet2D Q) :=
        hDisj_Ioc 73 _ (by omega) (by omega) h73not hEndNot (by
          rw [hPts73_qa, hpM_eq]
          intro x ⟨hx0, hx1⟩
          norm_num
          exact ⟨by linarith, hx1⟩)
      have hw1 : wRay Q qa = wRay Q (f (pts₇₃[M₇₃]'hM_73)) := by
        have hc := hChainInv 73 (by omega) (by omega) (picArc73QaIdx tc) M₇₃ hQa_le_M hM_73 hDisj_sub
        rwa [hPts73_qa, ← hqa_f] at hc
      have hw2 : wRay Q mid73 = wRay Q qa :=
        hSegInv Q hLenQ mid73 qa (Disjoint.mono_left hSeg_mid_qa hDisj73)
      rw [hr_eq, ← hEnd73_e, ← hpM_eq, ← hw1, ← hw2]
  
  have hInterCross : ∀ q : ℕ, ∀ hq : q < 220,
      (diagramAllArcsFlat piccirilloDiagram).getD q 0 ∉ faceArcs →
      (q / 4) ∉ faceVerts →
      (picPortOtherCrossing q).val ∉ faceVerts →
      wRay Q (ev (PicSkelVert.crossing ⟨q / 4, by omega⟩)) =
        wRay Q (ev (PicSkelVert.crossing (picPortOtherCrossing q))) := by
    intro q hq hb_not hq_notV hOther_notV
    have hColQ := hCollar q hq
    dsimp only at hColQ
    set b := (diagramAllArcsFlat piccirilloDiagram).getD q 0
    set r_q : Fin 55 := ⟨q / 4, by omega⟩
    set pts_b := picArcParamList P τ k_ray η_ray tc b
    set M_b := picArcTotalSegs tc b
    obtain ⟨hb1, hb110, hMb2, hCol⟩ := hColQ
    have hAPb := hArcPts b hb1 hb110
    dsimp only at hAPb
    have hLen_b : pts_b.length = M_b + 1 := hAPb.1
    have hPts_b0 := hAPb.2.2.1
    have hPts_bM := hAPb.2.2.2.1
    obtain ⟨hEnd_bs, hEnd_be⟩ := hEndEq b hb1 hb110
    have h0_b : 0 < pts_b.length := by omega
    have hM_b : M_b < pts_b.length := by omega
    cases hRef : refPortIn piccirilloDiagram q
    · simp only [hRef, Bool.false_eq_true, ↓reduceIte] at hCol
      obtain ⟨hStart_eq, hEnd_eq, _⟩ := hCol
      have hStartNot : (picArcStartCrossing b).val ∉ faceVerts := by
        rw [hStart_eq]; exact hq_notV
      have hEndNot : (picArcEndCrossing b).val ∉ faceVerts := by
        rw [hEnd_eq]; exact hOther_notV
      have hDisj_all : Disjoint
          (f '' Set.Icc (pts_b[0]'h0_b) (pts_b[M_b]'hM_b))
          (polyEdgeSet2D Q) :=
        hDisj_Icc b _ hb1 hb110 hb_not hStartNot hEndNot (by
          rw [hPts_b0 h0_b, hPts_bM hM_b])
      have hc := hChainInv b hb1 hb110 0 M_b (Nat.zero_le _) hM_b hDisj_all
      change wRay Q (f (pts_b[0]'h0_b)) = wRay Q (f (pts_b[M_b]'hM_b)) at hc
      rw [hPts_b0 h0_b, hPts_bM hM_b, hEnd_bs, hEnd_be, hStart_eq, hEnd_eq] at hc
      exact hc
    · simp only [hRef, ↓reduceIte] at hCol
      obtain ⟨hEnd_eq, hStart_eq, _⟩ := hCol
      have hStartNot : (picArcStartCrossing b).val ∉ faceVerts := by
        rw [hStart_eq]; exact hOther_notV
      have hEndNot : (picArcEndCrossing b).val ∉ faceVerts := by
        rw [hEnd_eq]; exact hq_notV
      have hDisj_all : Disjoint
          (f '' Set.Icc (pts_b[0]'h0_b) (pts_b[M_b]'hM_b))
          (polyEdgeSet2D Q) :=
        hDisj_Icc b _ hb1 hb110 hb_not hStartNot hEndNot (by
          rw [hPts_b0 h0_b, hPts_bM hM_b])
      have hc := hChainInv b hb1 hb110 0 M_b (Nat.zero_le _) hM_b hDisj_all
      change wRay Q (f (pts_b[0]'h0_b)) = wRay Q (f (pts_b[M_b]'hM_b)) at hc
      rw [hPts_b0 h0_b, hPts_bM hM_b, hEnd_bs, hEnd_be, hStart_eq, hEnd_eq] at hc
      exact hc.symm
  
  have hQ0Ray : ∀ q₀ : ℕ, ∀ hq₀ : q₀ < 220,
      73 ∉ faceArcs → (q₀ = 90 ∨ q₀ = 143) →
      ∀ ρ : ℝ, 0 < ρ →
      ∃ τ_in : ℝ, 0 < τ_in ∧ τ_in < ρ ∧
        wRay Q (ev (PicSkelVert.crossing ⟨q₀ / 4, by omega⟩) +
          τ_in • picPortRayVec P.vertices τ ⟨q₀ / 4, by omega⟩ (q₀ % 4)) = wRay Q mid73 := by
    intro q₀ hq₀ h73not hq₀_or ρ hρ
    have hDisj73 : Disjoint (f '' Set.Ioo (τ 72) (τ 73)) (polyEdgeSet2D Q) := by
      simpa using hOpenDisj 73 (by omega) (by omega) h73not
    rcases hq₀_or with rfl | rfl
    · have ha90 : (diagramAllArcsFlat piccirilloDiagram).getD 90 0 = 73 := by decide
      have hRef90 : refPortIn piccirilloDiagram 90 = false := by decide
      have hCol90_full := hCollar 90 hq₀
      dsimp only at hCol90_full
      obtain ⟨_, _, _, hCol90⟩ := hCol90_full
      simp only [hRef90, Bool.false_eq_true, ↓reduceIte, ha90] at hCol90
      have h0_73 : 0 < pts₇₃.length := by omega
      have h1_73 : 1 < pts₇₃.length := by omega
      obtain ⟨_, _, hStep90⟩ := hCol90
      obtain ⟨hΔ_pos, hRayFn⟩ := hStep90 h0_73 h1_73
      set Δ := pts₇₃[1]'h1_73 - pts₇₃[0]'h0_73
      let τ_in := min (ρ / 2) (Δ / 2)
      have hτ_pos : 0 < τ_in := lt_min (by linarith) (by linarith)
      have hτ_lt_ρ : τ_in < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hτ_lt_Δ : τ_in < Δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      obtain ⟨hRayEq, hSegEq⟩ := hRayFn τ_in ⟨le_of_lt hτ_pos, le_of_lt hτ_lt_Δ⟩
      have hp0_eq : pts₇₃[0]'h0_73 = τ 72 := by simpa using hPts73_0 h0_73
      have hp1_le_qb : pts₇₃[1]'h1_73 ≤ qba.1 := by
        rw [← hPts73_qb]
        exact hPtsMono 73 (by omega) (by omega) 1 (picArc73QbIdx tc) hQb_ge1 hQb_lt
      have hDisj_col : Disjoint
          (segment ℝ (f (pts₇₃[0]'h0_73 + τ_in)) (f (pts₇₃[1]'h1_73)))
          (polyEdgeSet2D Q) := by
        rw [hSegEq]
        refine hDisj73.mono_left (Set.image_mono ?_)
        intro x ⟨hx0, hx1⟩
        exact ⟨by linarith, by linarith⟩
      have hDisj_sub : Disjoint
          (f '' Set.Icc (pts₇₃[1]'h1_73) (pts₇₃[picArc73QbIdx tc]'hQb_lt))
          (polyEdgeSet2D Q) := by
        refine hDisj73.mono_left (Set.image_mono ?_)
        intro x ⟨hx0, hx1⟩
        exact ⟨by linarith, by rw [hPts73_qb] at hx1; linarith⟩
      have hw1 : wRay Q (f (pts₇₃[0]'h0_73 + τ_in)) = wRay Q (f (pts₇₃[1]'h1_73)) :=
        hSegInv Q hLenQ _ _ hDisj_col
      have hw2 : wRay Q (f (pts₇₃[1]'h1_73)) = wRay Q qb := by
        have hc := hChainInv 73 (by omega) (by omega) 1 (picArc73QbIdx tc) hQb_ge1 hQb_lt hDisj_sub
        rwa [hPts73_qb, ← hqb_f] at hc
      have hw3 : wRay Q qb = wRay Q mid73 :=
        hSegInv Q hLenQ qb mid73 (Disjoint.mono_left hSeg_qb_mid hDisj73)
      exact ⟨τ_in, hτ_pos, hτ_lt_ρ, by rw [← hRayEq, hw1, hw2, hw3]⟩
    · have ha143 : (diagramAllArcsFlat piccirilloDiagram).getD 143 0 = 73 := by decide
      have hRef143 : refPortIn piccirilloDiagram 143 = true := by decide
      have hCol143_full := hCollar 143 hq₀
      dsimp only at hCol143_full
      obtain ⟨_, _, _, hCol143⟩ := hCol143_full
      simp only [hRef143, ↓reduceIte, ha143] at hCol143
      have hM1_73 : M₇₃ - 1 < pts₇₃.length := by omega
      have hM_73 : M₇₃ < pts₇₃.length := by omega
      obtain ⟨_, _, hStep143⟩ := hCol143
      obtain ⟨hΔ_pos, hRayFn⟩ := hStep143 hM1_73 hM_73
      set Δ := pts₇₃[M₇₃]'hM_73 - pts₇₃[M₇₃ - 1]'hM1_73
      let τ_in := min (ρ / 2) (Δ / 2)
      have hτ_pos : 0 < τ_in := lt_min (by linarith) (by linarith)
      have hτ_lt_ρ : τ_in < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hτ_lt_Δ : τ_in < Δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      obtain ⟨hRayEq, hSegEq⟩ := hRayFn τ_in ⟨le_of_lt hτ_pos, le_of_lt hτ_lt_Δ⟩
      have hpM_eq : pts₇₃[M₇₃]'hM_73 = τ 73 := by simpa using hPts73_M hM_73
      have hqa_le_M1 : qba.2 ≤ pts₇₃[M₇₃ - 1]'hM1_73 := by
        rw [← hPts73_qa]
        exact hPtsMono 73 (by omega) (by omega) (picArc73QaIdx tc) (M₇₃ - 1) hQa_leM1 hM1_73
      have hDisj_col : Disjoint
          (segment ℝ (f (pts₇₃[M₇₃ - 1]'hM1_73)) (f (pts₇₃[M₇₃]'hM_73 - τ_in)))
          (polyEdgeSet2D Q) := by
        rw [hSegEq]
        refine hDisj73.mono_left (Set.image_mono ?_)
        intro x ⟨hx0, hx1⟩
        exact ⟨by linarith, by linarith⟩
      have hDisj_sub : Disjoint
          (f '' Set.Icc (pts₇₃[picArc73QaIdx tc]'hQa_lt) (pts₇₃[M₇₃ - 1]'hM1_73))
          (polyEdgeSet2D Q) := by
        refine hDisj73.mono_left (Set.image_mono ?_)
        intro x ⟨hx0, hx1⟩
        exact ⟨by rw [hPts73_qa] at hx0; linarith, by linarith⟩
      have hw1 : wRay Q (f (pts₇₃[M₇₃ - 1]'hM1_73)) = wRay Q (f (pts₇₃[M₇₃]'hM_73 - τ_in)) :=
        hSegInv Q hLenQ _ _ hDisj_col
      have hw2 : wRay Q qa = wRay Q (f (pts₇₃[M₇₃ - 1]'hM1_73)) := by
        have hc := hChainInv 73 (by omega) (by omega) (picArc73QaIdx tc) (M₇₃ - 1) hQa_leM1 hM1_73 hDisj_sub
        rwa [hPts73_qa, ← hqa_f] at hc
      have hw3 : wRay Q mid73 = wRay Q qa :=
        hSegInv Q hLenQ mid73 qa (Disjoint.mono_left hSeg_mid_qa hDisj73)
      exact ⟨τ_in, hτ_pos, hτ_lt_ρ, by rw [← hRayEq, ← hw1, ← hw2, ← hw3]⟩
  
  have hFinalRay : ∀ q : ℕ, ∀ hq : q < 220,
      (diagramAllArcsFlat piccirilloDiagram).getD q 0 ∉ faceArcs →
      (picPortOtherCrossing q).val ∉ faceVerts →
      ∀ ρ : ℝ, 0 < ρ →
      ∃ τ_in : ℝ, 0 < τ_in ∧ τ_in < ρ ∧
        wRay Q (ev (PicSkelVert.crossing ⟨q / 4, by omega⟩) +
          τ_in • picPortRayVec P.vertices τ ⟨q / 4, by omega⟩ (q % 4)) =
          wRay Q (ev (PicSkelVert.crossing (picPortOtherCrossing q))) := by
    intro q hq hb_not hOther_notV ρ hρ
    have hColQ := hCollar q hq
    dsimp only at hColQ
    set b := (diagramAllArcsFlat piccirilloDiagram).getD q 0
    set pts_b := picArcParamList P τ k_ray η_ray tc b
    set M_b := picArcTotalSegs tc b
    obtain ⟨hb1, hb110, hMb2, hCol⟩ := hColQ
    have hAPb := hArcPts b hb1 hb110
    dsimp only at hAPb
    have hLen_b : pts_b.length = M_b + 1 := hAPb.1
    have hPts_b0 := hAPb.2.2.1
    have hPts_bM := hAPb.2.2.2.1
    obtain ⟨hEnd_bs, hEnd_be⟩ := hEndEq b hb1 hb110
    have h0_b : 0 < pts_b.length := by omega
    have h1_b : 1 < pts_b.length := by omega
    have hM1_b : M_b - 1 < pts_b.length := by omega
    have hM_b : M_b < pts_b.length := by omega
    cases hRef : refPortIn piccirilloDiagram q
    · simp only [hRef, Bool.false_eq_true, ↓reduceIte] at hCol
      obtain ⟨_, hEnd_eq, hStep⟩ := hCol
      have hEndNot : (picArcEndCrossing b).val ∉ faceVerts := by
        rw [hEnd_eq]; exact hOther_notV
      obtain ⟨hΔ_pos, hRayFn⟩ := hStep h0_b h1_b
      set Δ := pts_b[1]'h1_b - pts_b[0]'h0_b
      let τ_in := min (ρ / 2) (Δ / 2)
      have hτ_pos : 0 < τ_in := lt_min (by linarith) (by linarith)
      have hτ_lt_ρ : τ_in < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hτ_lt_Δ : τ_in < Δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      obtain ⟨hRayEq, hSegEq⟩ := hRayFn τ_in ⟨le_of_lt hτ_pos, le_of_lt hτ_lt_Δ⟩
      have hp0_eq : pts_b[0]'h0_b = τ ((b : ℤ) - 1) := hPts_b0 h0_b
      have hpM_eq : pts_b[M_b]'hM_b = τ (b : ℤ) := hPts_bM hM_b
      have h1_le_M : pts_b[1]'h1_b ≤ pts_b[M_b]'hM_b :=
        hPtsMono b hb1 hb110 1 M_b (by omega) hM_b
      have hDisj_col : Disjoint
          (segment ℝ (f (pts_b[0]'h0_b + τ_in)) (f (pts_b[1]'h1_b)))
          (polyEdgeSet2D Q) := by
        rw [hSegEq]
        exact hDisj_Ioc b _ hb1 hb110 hb_not hEndNot (fun x ⟨hx0, hx1⟩ =>
          ⟨by linarith, by linarith⟩)
      have hDisj_sub : Disjoint
          (f '' Set.Icc (pts_b[1]'h1_b) (pts_b[M_b]'hM_b))
          (polyEdgeSet2D Q) :=
        hDisj_Ioc b _ hb1 hb110 hb_not hEndNot (fun x ⟨hx0, hx1⟩ =>
          ⟨by linarith, by linarith⟩)
      have hw1 : wRay Q (f (pts_b[0]'h0_b + τ_in)) = wRay Q (f (pts_b[1]'h1_b)) :=
        hSegInv Q hLenQ _ _ hDisj_col
      have hw2 : wRay Q (f (pts_b[1]'h1_b)) = wRay Q (ev (PicSkelVert.crossing (picPortOtherCrossing q))) := by
        have hc := hChainInv b hb1 hb110 1 M_b (by omega) hM_b hDisj_sub
        change wRay Q (f (pts_b[1]'h1_b)) = wRay Q (f (pts_b[M_b]'hM_b)) at hc
        rwa [hpM_eq, hEnd_be, hEnd_eq] at hc
      exact ⟨τ_in, hτ_pos, hτ_lt_ρ, by rw [← hRayEq, hw1, hw2]⟩
    · simp only [hRef, ↓reduceIte] at hCol
      obtain ⟨_, hStart_eq, hStep⟩ := hCol
      have hStartNot : (picArcStartCrossing b).val ∉ faceVerts := by
        rw [hStart_eq]; exact hOther_notV
      obtain ⟨hΔ_pos, hRayFn⟩ := hStep hM1_b hM_b
      set Δ := pts_b[M_b]'hM_b - pts_b[M_b - 1]'hM1_b
      let τ_in := min (ρ / 2) (Δ / 2)
      have hτ_pos : 0 < τ_in := lt_min (by linarith) (by linarith)
      have hτ_lt_ρ : τ_in < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hτ_lt_Δ : τ_in < Δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      obtain ⟨hRayEq, hSegEq⟩ := hRayFn τ_in ⟨le_of_lt hτ_pos, le_of_lt hτ_lt_Δ⟩
      have hp0_eq : pts_b[0]'h0_b = τ ((b : ℤ) - 1) := hPts_b0 h0_b
      have hpM_eq : pts_b[M_b]'hM_b = τ (b : ℤ) := hPts_bM hM_b
      have h0_le_M1 : pts_b[0]'h0_b ≤ pts_b[M_b - 1]'hM1_b :=
        hPtsMono b hb1 hb110 0 (M_b - 1) (Nat.zero_le _) hM1_b
      have hDisj_col : Disjoint
          (segment ℝ (f (pts_b[M_b - 1]'hM1_b)) (f (pts_b[M_b]'hM_b - τ_in)))
          (polyEdgeSet2D Q) := by
        rw [hSegEq]
        exact hDisj_Ico b _ hb1 hb110 hb_not hStartNot (fun x ⟨hx0, hx1⟩ =>
          ⟨by linarith, by linarith⟩)
      have hDisj_sub : Disjoint
          (f '' Set.Icc (pts_b[0]'h0_b) (pts_b[M_b - 1]'hM1_b))
          (polyEdgeSet2D Q) :=
        hDisj_Ico b _ hb1 hb110 hb_not hStartNot (fun x ⟨hx0, hx1⟩ =>
          ⟨by linarith, by linarith⟩)
      have hw1 : wRay Q (f (pts_b[M_b - 1]'hM1_b)) = wRay Q (f (pts_b[M_b]'hM_b - τ_in)) :=
        hSegInv Q hLenQ _ _ hDisj_col
      have hw2 : wRay Q (ev (PicSkelVert.crossing (picPortOtherCrossing q))) =
          wRay Q (f (pts_b[M_b - 1]'hM1_b)) := by
        have hc := hChainInv b hb1 hb110 0 (M_b - 1) (Nat.zero_le _) hM1_b hDisj_sub
        change wRay Q (f (pts_b[0]'h0_b)) = wRay Q (f (pts_b[M_b - 1]'hM1_b)) at hc
        rwa [hp0_eq, hEnd_bs, hStart_eq] at hc
      exact ⟨τ_in, hτ_pos, hτ_lt_ρ, by rw [← hRayEq, ← hw1, ← hw2]⟩
  exact ⟨hSubImg, hMid73Zero, hQ0Cross, hInterCross, hQ0Ray, hFinalRay⟩


theorem single_piccirillo_polygon_positive_winding (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray R : ℝ) (tc : PicTargetCounts)
    (hWind : WindingEngineSpec)
    (hData : NormalizedPiccirilloData P τ k_ray η_ray)
    (hR : 0 < R)
    (hInHalf : P.image ⊆ openCube3 (R / 2))
    (hValidTc : PicValidTargetFor τ k_ray tc)
    (hComb : PicCombinatorialCellSpec tc)
    (hArcSpec : PicArcParamSpec P τ k_ray η_ray R tc)
    (hSimp : ∀ f : Fin 58, IsSimplePoly2D (picSingleFacePoly2D P τ k_ray η_ray R tc f))
    (hSq : ∀ f : Fin 58, ∀ p ∈ picSingleFacePoly2D P τ k_ray η_ray R tc f, p ∈ closedSquare2 R) :
    ∀ f : Fin 58,
      ∃ x ∉ polyEdgeSet2D (picSingleFacePoly2D P τ k_ray η_ray R tc f),
        wRay (picSingleFacePoly2D P τ k_ray η_ray R tc f) x = 1 :=
by
  obtain ⟨hFarEast, _, hMidEsc⟩ := simple_poly_east_escape_positive_winding hWind
  obtain ⟨hRawEdges, hIdx0, hIdx56, hIdx57, hWitComb⟩ :=
    piccirillo_face_and_witness_combinatorics tc hValidTc.1
  obtain ⟨hEtaBounds, ⟨hqbqa, hMid73Clear⟩, hRayDetOpp, hStepAlign, hAvoidance⟩ :=
    piccirillo_polygon_port_rays_and_arc_avoidance P τ k_ray η_ray R tc
      hWind hData hR hInHalf hValidTc hArcSpec
  let ev := picEvalSkelVert P τ k_ray η_ray R tc
  let qb := ev (PicSkelVert.arcInt 73 (picArc73QbIdx tc))
  let qa := ev (PicSkelVert.arcInt 73 (picArc73QaIdx tc))
  let mid73 := (1 / 2 : ℝ) • qb + (1 / 2 : ℝ) • qa
  have hRayMod : ∀ (r : Fin 55) (j : ℕ),
      picPortRayVec P.vertices τ r (j % 4) = picPortRayVec P.vertices τ r j := by
    intro r j
    simp only [picPortRayVec, Nat.mod_mod]
  intro f
  by_cases hf0 : f.val = 0
  · have hf_eq : f = ⟨0, by decide⟩ := Fin.ext hf0
    subst hf_eq
    let f0 : Fin 58 := ⟨0, by decide⟩
    let h0_57 : Fin 57 := ⟨0, by decide⟩
    let Qf := picSingleFacePoly2D P τ k_ray η_ray R tc f0
    obtain ⟨hPorts₀, hEdges₀⟩ := hRawEdges h0_57 ev
    let faceArcs₀ :=
      (picFacePorts h0_57).map (fun p => (diagramAllArcsFlat piccirilloDiagram).getD p 0)
    let faceVerts₀ := (picFacePorts h0_57).map (· / 4)
    have hFA₀ : ∀ a ∈ faceArcs₀,
        1 ≤ a ∧ a ≤ 110 ∧
        (picArcStartCrossing a).val ∈ faceVerts₀ ∧
        (picArcEndCrossing a).val ∈ faceVerts₀ := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
      exact hPorts₀ p hp
    have hQf_raw : Qf = (picRawFaceVertIDs tc h0_57).map ev := rfl
    have hSub₀ : polyEdgeSet2D Qf ⊆
        (⋃ a ∈ faceArcs₀,
          ⋃ uv ∈ chainAdjPairs (picArcVertIDs tc a),
            segment ℝ (ev uv.1) (ev uv.2)) := by
      intro z hz
      rw [hQf_raw, hEdges₀] at hz
      simp only [Set.mem_iUnion, exists_prop] at hz ⊢
      rcases hz with ⟨p, hp, uv, huv, hz_seg⟩
      exact ⟨(diagramAllArcsFlat piccirilloDiagram).getD p 0,
        List.mem_map_of_mem hp, uv, huv, hz_seg⟩
    have hSubImg₀ : polyEdgeSet2D Qf ⊆ projXY '' P.image :=
      (hAvoidance Qf faceArcs₀ faceVerts₀ (hSimp f0).1 (hSq f0) hFA₀ hSub₀).1
    obtain ⟨i, hi_a, hi_b⟩ := hIdx0
    have hlenQ : Qf.length = (picPolyVertIDs tc f0).length := List.length_map _
    let iQ : Fin Qf.length := ⟨i.val, hlenQ.symm ▸ i.isLt⟩
    have ha : Qf[iQ.val]'iQ.isLt = qb := by
      have h1 : Qf[iQ.val]'iQ.isLt = ev ((picPolyVertIDs tc f0)[i.val]'i.isLt) := by
        simp [Qf, picSingleFacePoly2D, iQ, ev]
      rw [h1, hi_a]
    have hb : Qf[(iQ.val + 1) % Qf.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) = qa := by
      have h2 : Qf[(iQ.val + 1) % Qf.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
          ev ((picPolyVertIDs tc f0)[(i.val + 1) % (picPolyVertIDs tc f0).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
        simp [Qf, picSingleFacePoly2D, iQ, hlenQ, ev]
      rw [h2, hi_b]
    apply hMidEsc R Qf (hSimp f0) (hSq f0) iQ
    · rw [ha, hb]
      exact hqbqa
    · intro x hx
      have hmid_eq : (1 / 2 : ℝ) • Qf[iQ.val]'iQ.isLt +
          (1 / 2 : ℝ) • Qf[(iQ.val + 1) % Qf.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) = mid73 := by
        rw [ha, hb]
      rw [hmid_eq] at hx ⊢
      intro hmem
      exact hMid73Clear x hx (hSubImg₀ hmem)
  · by_cases hf55 : f.val ≤ 55
    · let h : Fin 57 := ⟨f.val + 1, by omega⟩
      have hh2 : 2 ≤ h.val := by dsimp [h]; omega
      let Qf := picSingleFacePoly2D P τ k_ray η_ray R tc f
      have hPolyEq : picPolyVertIDs tc f = picRawFaceVertIDs tc h := by
        simp only [picPolyVertIDs, hf0, ↓reduceIte, hf55, ↓reduceDIte]
        rfl
      have hQf_raw : Qf = (picRawFaceVertIDs tc h).map ev := by
        dsimp [Qf, picSingleFacePoly2D, ev]
        rw [hPolyEq]
      have hlenQ : Qf.length = (picRawFaceVertIDs tc h).length := by
        rw [hQf_raw, List.length_map]
      obtain ⟨hPorts, hEdges⟩ := hRawEdges h ev
      let faceArcs :=
        (picFacePorts h).map (fun p => (diagramAllArcsFlat piccirilloDiagram).getD p 0)
      let faceVerts := (picFacePorts h).map (· / 4)
      have hFA : ∀ a ∈ faceArcs,
          1 ≤ a ∧ a ≤ 110 ∧
          (picArcStartCrossing a).val ∈ faceVerts ∧
          (picArcEndCrossing a).val ∈ faceVerts := by
        intro a ha
        rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
        exact hPorts p hp
      have hSub : polyEdgeSet2D Qf ⊆
          (⋃ a ∈ faceArcs,
            ⋃ uv ∈ chainAdjPairs (picArcVertIDs tc a),
              segment ℝ (ev uv.1) (ev uv.2)) := by
        intro z hz
        rw [hQf_raw, hEdges] at hz
        simp only [Set.mem_iUnion, exists_prop] at hz ⊢
        rcases hz with ⟨p, hp, uv, huv, hz_seg⟩
        exact ⟨(diagramAllArcsFlat piccirilloDiagram).getD p 0,
          List.mem_map_of_mem hp, uv, huv, hz_seg⟩
      obtain ⟨_, hMid73Zero, hQ0Cross, hInterCross, hQ0Ray, hFinalRay⟩ :=
        hAvoidance Qf faceArcs faceVerts (hSimp f).1 (hSq f) hFA hSub
      obtain ⟨h73not, hqs_len, hqs_mem, hqs_0, hqs_chain,
          r, j_out, j_in, hj_out, hj_in_lt, hj_in_or, hqs_last, hCornerRaw⟩ :=
        hWitComb h hh2
      set qs := picWitnessPorts h
      change 73 ∉ faceArcs at h73not
      have hMid0 : wRay Qf mid73 = 0 := hMid73Zero h73not
      let e₁ := picPortRayVec P.vertices τ r j_out
      let e₂ := picPortRayVec P.vertices τ r (j_out + 1)
      let p₁ := 4 * r.val + j_out
      let p₂ := 4 * r.val + (j_out + 1) % 4
      have hp₁ : p₁ < 220 := by dsimp [p₁]; omega
      have hp₂ : p₂ < 220 := by dsimp [p₂]; omega
      obtain ⟨lam₁, hlam₁, hAlign₁⟩ := hStepAlign p₁ hp₁
      obtain ⟨lam₂, hlam₂, hAlign₂⟩ := hStepAlign p₂ hp₂
      have hp₁_r : (⟨p₁ / 4, by omega⟩ : Fin 55) = r := by ext; dsimp [p₁]; omega
      have hp₁_m : p₁ % 4 = j_out := by dsimp [p₁]; omega
      have hp₂_r : (⟨p₂ / 4, by omega⟩ : Fin 55) = r := by ext; dsimp [p₂]; omega
      have hp₂_m : p₂ % 4 = (j_out + 1) % 4 := by dsimp [p₂]; omega
      have hAlign₁' : ev (picPortStepVert tc p₁) = ev (PicSkelVert.crossing r) + lam₁ • e₁ := by
        simpa only [hp₁_r, hp₁_m] using hAlign₁
      have hAlign₂' : ev (picPortStepVert tc p₂) = ev (PicSkelVert.crossing r) + lam₂ • e₂ := by
        have htmp : ev (picPortStepVert tc p₂) =
            ev (PicSkelVert.crossing r) + lam₂ • picPortRayVec P.vertices τ r ((j_out + 1) % 4) := by
          simpa only [hp₂_r, hp₂_m] using hAlign₂
        rw [htmp, hRayMod r (j_out + 1)]
      have h3L : 3 ≤ (picRawFaceVertIDs tc h).length := by
        have h3Q : 3 ≤ Qf.length := (hSimp f).1
        omega
      have hQ0_eq : ∀ h0 : 0 < Qf.length, Qf[0]'h0 = ev (PicSkelVert.crossing r) := by
        intro h0
        have h0L : 0 < (picRawFaceVertIDs tc h).length := by omega
        have h1L : 1 < (picRawFaceVertIDs tc h).length := by omega
        have hLL : (picRawFaceVertIDs tc h).length - 1 < (picRawFaceVertIDs tc h).length := by omega
        have hget : Qf[0]'h0 = ev ((picRawFaceVertIDs tc h)[0]'h0L) := by
          simp [hQf_raw]
        rw [hget, (hCornerRaw h0L h1L hLL).1]
      have hCorner : ∀ (h0 : 0 < Qf.length) (h1 : 1 < Qf.length) (hL : Qf.length - 1 < Qf.length),
          Qf[1]'h1 = Qf[0]'h0 + lam₁ • e₁ ∧ Qf[Qf.length - 1]'hL = Qf[0]'h0 + lam₂ • e₂ := by
        intro h0 h1 hL
        have h0L : 0 < (picRawFaceVertIDs tc h).length := by omega
        have h1L : 1 < (picRawFaceVertIDs tc h).length := by omega
        have hLL : (picRawFaceVertIDs tc h).length - 1 < (picRawFaceVertIDs tc h).length := by omega
        obtain ⟨hc0, hc1, hcL⟩ := hCornerRaw h0L h1L hLL
        have hget1 : Qf[1]'h1 = ev ((picRawFaceVertIDs tc h)[1]'h1L) := by
          simp [hQf_raw]
        have hgetL : Qf[Qf.length - 1]'hL =
            ev ((picRawFaceVertIDs tc h)[(picRawFaceVertIDs tc h).length - 1]'hLL) := by
          simp [hQf_raw, hlenQ]
        rw [hQ0_eq h0, hget1, hc1, hAlign₁', hgetL, hcL, hAlign₂']
        exact ⟨rfl, rfl⟩
      have hIn : ∀ ρ : ℝ, 0 < ρ →
          ∃ (τ_in : ℝ) (p_in : ℝ × ℝ),
            0 < τ_in ∧ τ_in < ρ ∧ wRay Qf p_in = 0 ∧
            ∀ h0 : 0 < Qf.length, p_in = Qf[0]'h0 - τ_in • e₁ ∨ p_in = Qf[0]'h0 - τ_in • e₂ := by
        intro ρ hρ
        have hex_tau : ∃ τ_in : ℝ, 0 < τ_in ∧ τ_in < ρ ∧
            wRay Qf (ev (PicSkelVert.crossing r) + τ_in • picPortRayVec P.vertices τ r j_in) = 0 := by
          rcases Nat.eq_or_lt_of_le hqs_len with h1eq | h1lt
          · let q₀ := 4 * r.val + j_in
            have hql : qs.length - 1 < qs.length := by omega
            have hq0_lt : 0 < qs.length := by omega
            have hqs0_eq : qs[0]'hq0_lt = q₀ := by
              have hlast : qs[qs.length - 1]'hql = q₀ := hqs_last hql
              have hidx0 : qs.length - 1 = 0 := by omega
              have hget_eq : qs[qs.length - 1]'hql = qs[0]'hq0_lt := by simp [hidx0]
              rw [← hget_eq]
              exact hlast
            have hq₀_220 : q₀ < 220 := by dsimp [q₀]; omega
            have hq₀_or : q₀ = 90 ∨ q₀ = 143 := by
              rw [← hqs0_eq]
              exact hqs_0 hq0_lt
            obtain ⟨τ_in, hτ_pos, hτ_lt, hτ_w⟩ := hQ0Ray q₀ hq₀_220 h73not hq₀_or ρ hρ
            have hq₀_r : (⟨q₀ / 4, by omega⟩ : Fin 55) = r := by ext; dsimp [q₀]; omega
            have hq₀_m : q₀ % 4 = j_in := by dsimp [q₀]; omega
            refine ⟨τ_in, hτ_pos, hτ_lt, ?_⟩
            rw [← hMid0]
            simpa only [hq₀_r, hq₀_m] using hτ_w
          · have hChainZero : ∀ k : ℕ, ∀ hk1 : k + 1 < qs.length,
                ∀ hdiv : qs[k]'(Nat.lt_of_succ_lt hk1) / 4 < 55,
                wRay Qf (ev (PicSkelVert.crossing ⟨qs[k]'(Nat.lt_of_succ_lt hk1) / 4, hdiv⟩)) = 0 := by
              intro k
              induction k with
              | zero =>
                intro hk1 hdiv
                have hq0_mem : qs[0]'(Nat.lt_of_succ_lt hk1) ∈ qs := List.getElem_mem _
                have hq0_220 : qs[0]'(Nat.lt_of_succ_lt hk1) < 220 := (hqs_mem _ hq0_mem).1
                have hq0_notV : (qs[0]'(Nat.lt_of_succ_lt hk1) / 4) ∉ faceVerts :=
                  (hqs_chain 0 hk1).1
                have hq0_or := hqs_0 (Nat.lt_of_succ_lt hk1)
                rw [hQ0Cross _ hq0_220 h73not hq0_or hq0_notV, hMid0]
              | succ k ih =>
                intro hk2 hdiv1
                have hk1 : k + 1 < qs.length := Nat.lt_of_succ_lt hk2
                have hqk1_notV_raw : (qs[k + 1]'hk1 / 4) ∉ faceVerts := (hqs_chain (k + 1) hk2).1
                obtain ⟨hqk_notV_raw, hother_eq_raw⟩ := hqs_chain k hk1
                have hqk_220 : qs[k]'(Nat.lt_of_succ_lt hk1) < 220 :=
                  (hqs_mem _ (List.getElem_mem _)).1
                have hqk1_220 : qs[k + 1]'hk1 < 220 :=
                  (hqs_mem _ (List.getElem_mem _)).1
                have hqk1_notA :
                    (diagramAllArcsFlat piccirilloDiagram).getD (qs[k + 1]'hk1) 0 ∉ faceArcs :=
                  (hqs_mem _ (List.getElem_mem _)).2
                have hprev_notV :
                    (picPortOtherCrossing (qs[k + 1]'hk1)).val ∉ faceVerts := by
                  rw [hother_eq_raw]; exact hqk_notV_raw
                have hstep :=
                  hInterCross (qs[k + 1]'hk1) hqk1_220 hqk1_notA hqk1_notV_raw hprev_notV
                have hfin_eq :
                    picPortOtherCrossing (qs[k + 1]'hk1) =
                      ⟨qs[k]'(Nat.lt_of_succ_lt hk1) / 4, by omega⟩ := by
                  ext; exact hother_eq_raw
                rw [hstep, hfin_eq]
                exact ih hk1 (by omega)
            have hk_pen : (qs.length - 2) + 1 < qs.length := by omega
            have hql : qs.length - 1 < qs.length := by omega
            have hq_prev_220 : qs[qs.length - 2]'(Nat.lt_of_succ_lt hk_pen) < 220 :=
              (hqs_mem _ (List.getElem_mem _)).1
            have hq_last_220 : qs[qs.length - 1]'hql < 220 :=
              (hqs_mem _ (List.getElem_mem _)).1
            have hq_last_notA :
                (diagramAllArcsFlat piccirilloDiagram).getD (qs[qs.length - 1]'hql) 0 ∉ faceArcs :=
              (hqs_mem _ (List.getElem_mem _)).2
            have hidx_eq : (qs.length - 2) + 1 = qs.length - 1 := by omega
            have hq_succ_eq : qs[(qs.length - 2) + 1]'hk_pen = qs[qs.length - 1]'hql := by
              simp [hidx_eq]
            obtain ⟨hq_prev_notV, hother_last⟩ := hqs_chain (qs.length - 2) hk_pen
            rw [hq_succ_eq] at hother_last
            have hprev_last_notV :
                (picPortOtherCrossing (qs[qs.length - 1]'hql)).val ∉ faceVerts := by
              rw [hother_last]; exact hq_prev_notV
            obtain ⟨τ_in, hτ_pos, hτ_lt, hτ_w⟩ :=
              hFinalRay (qs[qs.length - 1]'hql) hq_last_220 hq_last_notA
                hprev_last_notV ρ hρ
            have hq_last_val : qs[qs.length - 1]'hql = 4 * r.val + j_in := hqs_last hql
            have hq_last_r : (⟨(qs[qs.length - 1]'hql) / 4, by omega⟩ : Fin 55) = r := by
              ext
              dsimp only
              rw [hq_last_val]
              omega
            have hq_last_m : (qs[qs.length - 1]'hql) % 4 = j_in := by
              rw [hq_last_val]
              omega
            have hfin_prev :
                picPortOtherCrossing (qs[qs.length - 1]'hql) =
                  ⟨(qs[qs.length - 2]'(Nat.lt_of_succ_lt hk_pen)) / 4, by omega⟩ := by
              ext; exact hother_last
            refine ⟨τ_in, hτ_pos, hτ_lt, ?_⟩
            have hzero_prev := hChainZero (qs.length - 2) hk_pen (by omega)
            have hτ_w' :
                wRay Qf (ev (PicSkelVert.crossing r) + τ_in • picPortRayVec P.vertices τ r j_in) =
                  wRay Qf (ev (PicSkelVert.crossing ⟨(qs[qs.length - 2]'(Nat.lt_of_succ_lt hk_pen)) / 4, by omega⟩)) := by
              simpa only [hq_last_r, hq_last_m, hfin_prev] using hτ_w
            rw [hτ_w', hzero_prev]
        obtain ⟨τ_in, hτ_pos, hτ_lt, hτ_w⟩ := hex_tau
        refine ⟨τ_in, ev (PicSkelVert.crossing r) + τ_in • picPortRayVec P.vertices τ r j_in,
          hτ_pos, hτ_lt, hτ_w, ?_⟩
        intro h0
        rw [hQ0_eq h0]
        rcases hj_in_or with hj2 | hj3
        · left
          rw [hj2, hRayMod r (j_out + 2), (hRayDetOpp r j_out).2, smul_neg, ← sub_eq_add_neg]
        · right
          have hj3' : (j_out + 3) % 4 = ((j_out + 1) + 2) % 4 := by omega
          rw [hj3, hj3', hRayMod r ((j_out + 1) + 2), (hRayDetOpp r (j_out + 1)).2,
            smul_neg, ← sub_eq_add_neg]
      exact simple_poly_corner_sector_l_bridge_positive_winding
        hWind Qf (hSimp f) e₁ e₂ lam₁ lam₂ hlam₁ hlam₂ (hRayDetOpp r j_out).1 hCorner hIn
    · by_cases hf56 : f.val = 56
      · have hf_eq : f = ⟨56, by decide⟩ := Fin.ext hf56
        subst hf_eq
        let Qf := picSingleFacePoly2D P τ k_ray η_ray R tc ⟨56, by decide⟩
        obtain ⟨i, hi_a, hi_b⟩ := hIdx56
        have hlenQ : Qf.length = (picPolyVertIDs tc ⟨56, by decide⟩).length := List.length_map _
        let iQ : Fin Qf.length := ⟨i.val, by rw [hlenQ]; exact i.isLt⟩
        have ha : Qf[iQ.val]'iQ.isLt = (R, -(η_ray / 2)) := by
          have h1 : Qf[iQ.val]'iQ.isLt = ev ((picPolyVertIDs tc ⟨56, by decide⟩)[i.val]'i.isLt) := by
            simp [Qf, picSingleFacePoly2D, iQ, ev]
          rw [h1, hi_a]
          rfl
        have hb : Qf[(iQ.val + 1) % Qf.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
            (R, η_ray / 2) := by
          have h2 : Qf[(iQ.val + 1) % Qf.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
              ev ((picPolyVertIDs tc ⟨56, by decide⟩)[(i.val + 1) % (picPolyVertIDs tc ⟨56, by decide⟩).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
            simp [Qf, picSingleFacePoly2D, iQ, hlenQ, ev]
          rw [h2, hi_b]
          rfl
        apply hMidEsc R Qf (hSimp ⟨56, by decide⟩) (hSq ⟨56, by decide⟩) iQ
        · rw [ha, hb]
          dsimp only
          linarith [hEtaBounds.1]
        · intro x hx
          have hmid1 :
              ((1 / 2 : ℝ) • Qf[iQ.val]'iQ.isLt +
                (1 / 2 : ℝ) • Qf[(iQ.val + 1) % Qf.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt))).1 = R := by
            rw [ha, hb]
            simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
            ring
          rw [hmid1] at hx
          exact (hFarEast R Qf (hSq ⟨56, by decide⟩) (x, _) hx).1
      · have hf57 : f.val = 57 := by omega
        have hf_eq : f = ⟨57, by decide⟩ := Fin.ext hf57
        subst hf_eq
        let Qf := picSingleFacePoly2D P τ k_ray η_ray R tc ⟨57, by decide⟩
        obtain ⟨i, hi_a, hi_b⟩ := hIdx57
        have hlenQ : Qf.length = (picPolyVertIDs tc ⟨57, by decide⟩).length := List.length_map _
        let iQ : Fin Qf.length := ⟨i.val, by rw [hlenQ]; exact i.isLt⟩
        have ha : Qf[iQ.val]'iQ.isLt = (R, η_ray / 2) := by
          have h1 : Qf[iQ.val]'iQ.isLt = ev ((picPolyVertIDs tc ⟨57, by decide⟩)[i.val]'i.isLt) := by
            simp [Qf, picSingleFacePoly2D, iQ, ev]
          rw [h1, hi_a]
          rfl
        have hb : Qf[(iQ.val + 1) % Qf.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
            (R, R) := by
          have h2 : Qf[(iQ.val + 1) % Qf.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
              ev ((picPolyVertIDs tc ⟨57, by decide⟩)[(i.val + 1) % (picPolyVertIDs tc ⟨57, by decide⟩).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
            simp [Qf, picSingleFacePoly2D, iQ, hlenQ, ev]
          rw [h2, hi_b]
          rfl
        apply hMidEsc R Qf (hSimp ⟨57, by decide⟩) (hSq ⟨57, by decide⟩) iQ
        · rw [ha, hb]
          exact hEtaBounds.2
        · intro x hx
          have hmid1 :
              ((1 / 2 : ℝ) • Qf[iQ.val]'iQ.isLt +
                (1 / 2 : ℝ) • Qf[(iQ.val + 1) % Qf.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt))).1 = R := by
            rw [ha, hb]
            simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
            ring
          rw [hmid1] at hx
          exact (hFarEast R Qf (hSq ⟨57, by decide⟩) (x, _) hx).1


theorem fifty_eight_cell_winding_partition_of_square (R η : ℝ) (Q : Fin 58 → List (ℝ × ℝ))
    (tris : Fin 58 → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (hWind : WindingEngineSpec)
    (hR : 0 < R) (hη_pos : 0 < η) (hη_lt : η < R)
    (hSimp : ∀ f : Fin 58, IsSimplePoly2D (Q f))
    (hSq : ∀ f : Fin 58, ∀ p ∈ Q f, p ∈ closedSquare2 R)
    (hSum : ∀ x : ℝ × ℝ,
      ((List.finRange 58).map (fun f => wRay (Q f) x)).sum =
        edgeCrossInt (R, -R) (R, -η) x +
        edgeCrossInt (R, -η) (R, η) x +
        edgeCrossInt (R, η) (R, R) x +
        edgeCrossInt (R, R) (-R, R) x +
        edgeCrossInt (-R, R) (-R, -R) x +
        edgeCrossInt (-R, -R) (R, -R) x)
    (hPT : ∀ f : Fin 58, PolyTriangulationData (Q f) 1 (tris f)) :
    (⋃ f : Fin 58, ⋃ t ∈ tris f, triHull2D t) = closedSquare2 R ∧
    ∀ f g : Fin 58, f ≠ g →
      (⋃ t ∈ tris f, triHull2D t) ∩ (⋃ t ∈ tris g, triHull2D t) ⊆
        polyEdgeSet2D (Q f) ∩ polyEdgeSet2D (Q g) :=
by
  have hSubdiv := hWind.2.1
  have hm₁ : (R, -η) ∈ segment ℝ (R, -R) (R, η) := by
    rw [segment_eq_image ℝ (R, -R) (R, η)]
    refine ⟨(R - η) / (R + η),
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    have hden : R + η ≠ 0 := ne_of_gt (by linarith)
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · ring
    · field_simp [hden]; ring
  have hm₂ : (R, η) ∈ segment ℝ (R, -R) (R, R) := by
    rw [segment_eq_image ℝ (R, -R) (R, R)]
    refine ⟨(R + η) / (2 * R),
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    have hden : 2 * R ≠ 0 := ne_of_gt (by linarith)
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · ring
    · field_simp [hden]; ring
  have hSqLoop : ∀ x : ℝ × ℝ, wRay (squareLoop2D R) x =
      edgeCrossInt (R, -R) (R, R) x +
      edgeCrossInt (R, R) (-R, R) x +
      edgeCrossInt (-R, R) (-R, -R) x +
      edgeCrossInt (-R, -R) (R, -R) x := by
    intro x
    simp [wRay, squareLoop2D, List.finRange_succ]
    omega
  have hSumSq : ∀ x : ℝ × ℝ, (∑ f : Fin 58, wRay (Q f) x) = wRay (squareLoop2D R) x := by
    intro x
    rw [Fin.sum_univ_def, hSum x, hSqLoop x]
    have he₁ := hSubdiv (R, -R) (R, η) (R, -η) x hm₁
    have he₂ := hSubdiv (R, -R) (R, R) (R, η) x hm₂
    omega

  let D : Fin 58 → Set (ℝ × ℝ) := fun f => ⋃ t ∈ tris f, triHull2D t
  let U : Set (ℝ × ℝ) := ⋃ f : Fin 58, D f
  have hConvSq : Convex ℝ (closedSquare2 R) := by
    intro p hp q hq a b ha hb hab
    refine ⟨?_, ?_⟩
    · calc |(a • p + b • q).1| = |a * p.1 + b * q.1| := rfl
        _ ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
        _ = a * |p.1| + b * |q.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * R + b * R :=
          add_le_add (mul_le_mul_of_nonneg_left hp.1 ha) (mul_le_mul_of_nonneg_left hq.1 hb)
        _ = (a + b) * R := by ring
        _ = R := by rw [hab, one_mul]
    · calc |(a • p + b • q).2| = |a * p.2 + b * q.2| := rfl
        _ ≤ |a * p.2| + |b * q.2| := abs_add_le _ _
        _ = a * |p.2| + b * |q.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * R + b * R :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
        _ = (a + b) * R := by ring
        _ = R := by rw [hab, one_mul]
  have hU_sub : U ⊆ closedSquare2 R := by
    refine Set.iUnion_subset (fun f => Set.iUnion₂_subset (fun t ht => ?_))
    obtain ⟨ht1, ht2, ht3, _⟩ := (hPT f).2.1 t ht
    apply convexHull_min _ hConvSq
    intro p hp
    rcases hp with rfl | rfl | rfl
    · exact hSq f t.1 ht1
    · exact hSq f t.2.1 ht2
    · exact hSq f t.2.2 ht3
  have hU_closed : IsClosed U := by
    apply isClosed_iUnion_of_finite
    intro f
    apply (List.finite_toSet (tris f)).isClosed_biUnion
    intro t _
    have hfin : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)).Finite :=
      Set.Finite.insert t.1 (Set.Finite.insert t.2.1 (Set.finite_singleton t.2.2))
    exact hfin.isClosed_convexHull ℝ
  have hEdge_closed : ∀ Q' : List (ℝ × ℝ), IsClosed (polyEdgeSet2D Q') := by
    intro Q'
    unfold polyEdgeSet2D
    apply isClosed_iUnion_of_finite
    intro i
    rw [← convexHull_pair (𝕜 := ℝ)]
    exact (Set.Finite.insert _ (Set.finite_singleton _)).isClosed_convexHull ℝ

  let S_open : Set (ℝ × ℝ) := {x : ℝ × ℝ | |x.1| < R ∧ |x.2| < R}
  have hOpen_sub : S_open ⊆ U := by
    intro x hx
    by_cases hEx : ∃ f : Fin 58, x ∈ polyEdgeSet2D (Q f)
    · rcases hEx with ⟨f₀, hf₀⟩
      exact Set.mem_iUnion.mpr ⟨f₀, (hPT f₀).2.2.2.1 hf₀⟩
    · have hNotEdge : ∀ f : Fin 58, x ∉ polyEdgeSet2D (Q f) := fun f hf => hEx ⟨f, hf⟩
      have hW_sq : wRay (squareLoop2D R) x = 1 := hWind.2.2.2.2.2 R hR x hx.1 hx.2
      have hSum1 : (∑ f : Fin 58, wRay (Q f) x) = 1 := (hSumSq x).trans hW_sq
      have hExNz : ∃ f : Fin 58, wRay (Q f) x ≠ 0 := by
        by_contra hAllZero
        have h0 : (∑ f : Fin 58, wRay (Q f) x) = 0 :=
          Finset.sum_eq_zero (fun f _ => by_contra fun h => hAllZero ⟨f, h⟩)
        omega
      rcases hExNz with ⟨f₀, hf₀_nz⟩
      obtain ⟨hIff, hOr⟩ := (hPT f₀).2.2.2.2.1 x (hNotEdge f₀)
      have hw1 : wRay (Q f₀) x = 1 := by omega
      exact Set.mem_iUnion.mpr ⟨f₀, hIff.mpr hw1⟩
  have hSq_sub_cl : closedSquare2 R ⊆ closure S_open := by
    intro p hp
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (2 * R))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_eps : δ ≤ ε / (2 * R) := min_le_right _ _
    let lam : ℝ := 1 - δ
    have hlam_pos : 0 < lam := by dsimp [lam]; linarith
    have hlam_lt_one : lam < 1 := by dsimp [lam]; linarith
    let y : ℝ × ℝ := (lam * p.1, lam * p.2)
    refine ⟨y, ⟨?_, ?_⟩, ?_⟩
    · calc |y.1| = |lam * p.1| := rfl
        _ = lam * |p.1| := by rw [abs_mul, abs_of_pos hlam_pos]
        _ ≤ lam * R := mul_le_mul_of_nonneg_left hp.1 (le_of_lt hlam_pos)
        _ < 1 * R := mul_lt_mul_of_pos_right hlam_lt_one hR
        _ = R := one_mul R
    · calc |y.2| = |lam * p.2| := rfl
        _ = lam * |p.2| := by rw [abs_mul, abs_of_pos hlam_pos]
        _ ≤ lam * R := mul_le_mul_of_nonneg_left hp.2 (le_of_lt hlam_pos)
        _ < 1 * R := mul_lt_mul_of_pos_right hlam_lt_one hR
        _ = R := one_mul R
    · rw [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have hδR : δ * R ≤ ε / 2 := by
        have h1 := mul_le_mul_of_nonneg_right hδ_le_eps (le_of_lt hR)
        have h2 : ε / (2 * R) * R = ε / 2 := by field_simp [ne_of_gt hR]
        linarith
      apply max_lt
      · have hsub1 : (p - y).1 = δ * p.1 := by dsimp [y, lam]; ring
        rw [hsub1, abs_mul, abs_of_pos hδ_pos]
        have hle1 : δ * |p.1| ≤ δ * R := mul_le_mul_of_nonneg_left hp.1 (le_of_lt hδ_pos)
        linarith
      · have hsub2 : (p - y).2 = δ * p.2 := by dsimp [y, lam]; ring
        rw [hsub2, abs_mul, abs_of_pos hδ_pos]
        have hle2 : δ * |p.2| ≤ δ * R := mul_le_mul_of_nonneg_left hp.2 (le_of_lt hδ_pos)
        linarith
  have hU_eq : U = closedSquare2 R :=
    Set.Subset.antisymm hU_sub (hSq_sub_cl.trans (closure_minimal hOpen_sub hU_closed))

  have hHalf : ∀ f g : Fin 58, f ≠ g → ∀ z ∈ D f, z ∈ D g → z ∈ polyEdgeSet2D (Q f) := by
    intro f g hfg z hz_f hz_g
    by_contra hz_not_f
    have hOpen_compl : IsOpen ((polyEdgeSet2D (Q f))ᶜ) := (hEdge_closed (Q f)).isOpen_compl
    obtain ⟨r₀, hr₀_pos, hBall_sub⟩ := Metric.isOpen_iff.mp hOpen_compl z hz_not_f
    have hDisj_ball : Disjoint (Metric.ball z r₀) (polyEdgeSet2D (Q f)) :=
      Set.disjoint_left.mpr hBall_sub
    have hw_z : wRay (Q f) z = 1 := ((hPT f).2.2.2.2.1 z hz_not_f).1.mp hz_f
    have hw_ball : ∀ w ∈ Metric.ball z r₀, wRay (Q f) w = 1 := by
      intro w hw
      have hEq := hWind.2.2.1 (Q f) (hSimp f).1 (Metric.ball z r₀)
        (convex_ball z r₀).isPreconnected hDisj_ball w hw z (Metric.mem_ball_self hr₀_pos)
      exact hEq.trans hw_z

    have hz_g' : ∃ t ∈ tris g, z ∈ triHull2D t := by simpa [D] using hz_g
    rcases hz_g' with ⟨t₀, ht₀, hz_t₀⟩
    let a : ℝ × ℝ := t₀.1
    let b : ℝ × ℝ := t₀.2.1
    let c : ℝ × ℝ := t₀.2.2
    obtain ⟨ha_mem, hb_mem, hc_mem, hDet_pos_raw⟩ := (hPT g).2.1 t₀ ht₀
    let Δ : ℝ := det2D (b - a) (c - a)
    have hΔ : 0 < Δ := by
      change 0 < det2D (t₀.2.1 - t₀.1) (t₀.2.2 - t₀.1)
      norm_num at hDet_pos_raw
      exact hDet_pos_raw
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
    have ha_sq : a ∈ closedSquare2 R := hSq g a ha_mem
    have hb_sq : b ∈ closedSquare2 R := hSq g b hb_mem
    have hc_sq : c ∈ closedSquare2 R := hSq g c hc_mem

    let β : ℝ × ℝ → ℝ := fun y => det2D (y - a) (c - a) / Δ
    let γ : ℝ × ℝ → ℝ := fun y => det2D (b - a) (y - a) / Δ
    let α : ℝ × ℝ → ℝ := fun y => 1 - β y - γ y

    have hBary_id : ∀ y : ℝ × ℝ, α y • a + β y • b + γ y • c = y := by
      intro y
      ext
      · simp only [α, β, γ, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp [hΔ_ne]
        dsimp [Δ, det2D]
        ring
      · simp only [α, β, γ, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp [hΔ_ne]
        dsimp [Δ, det2D]
        ring

    have hβ_aff : ∀ (y₁ y₂ : ℝ × ℝ) (u v : ℝ), u + v = 1 →
        β (u • y₁ + v • y₂) = u * β y₁ + v * β y₂ := by
      intro y₁ y₂ u v huv
      have hv : v = 1 - u := by linarith
      rw [hv]
      dsimp [β]
      field_simp [hΔ_ne]
      dsimp [det2D]
      ring

    have hγ_aff : ∀ (y₁ y₂ : ℝ × ℝ) (u v : ℝ), u + v = 1 →
        γ (u • y₁ + v • y₂) = u * γ y₁ + v * γ y₂ := by
      intro y₁ y₂ u v huv
      have hv : v = 1 - u := by linarith
      rw [hv]
      dsimp [γ]
      field_simp [hΔ_ne]
      dsimp [det2D]
      ring

    have hα_aff : ∀ (y₁ y₂ : ℝ × ℝ) (u v : ℝ), u + v = 1 →
        α (u • y₁ + v • y₂) = u * α y₁ + v * α y₂ := by
      intro y₁ y₂ u v huv
      dsimp only [α]
      rw [hβ_aff y₁ y₂ u v huv, hγ_aff y₁ y₂ u v huv]
      have hv : v = 1 - u := by linarith
      rw [hv]
      ring

    have hBary_z : 0 ≤ α z ∧ 0 ≤ β z ∧ 0 ≤ γ z := by
      let H_pos : Set (ℝ × ℝ) := {y : ℝ × ℝ | 0 ≤ α y ∧ 0 ≤ β y ∧ 0 ≤ γ y}
      have hConv_H : Convex ℝ H_pos := by
        intro y₁ hy₁ y₂ hy₂ u v hu hv huv
        change 0 ≤ α (u • y₁ + v • y₂) ∧ 0 ≤ β (u • y₁ + v • y₂) ∧ 0 ≤ γ (u • y₁ + v • y₂)
        rw [hα_aff y₁ y₂ u v huv, hβ_aff y₁ y₂ u v huv, hγ_aff y₁ y₂ u v huv]
        exact ⟨add_nonneg (mul_nonneg hu hy₁.1) (mul_nonneg hv hy₂.1),
          add_nonneg (mul_nonneg hu hy₁.2.1) (mul_nonneg hv hy₂.2.1),
          add_nonneg (mul_nonneg hu hy₁.2.2) (mul_nonneg hv hy₂.2.2)⟩
      have hSub_H : ({a, b, c} : Set (ℝ × ℝ)) ⊆ H_pos := by
        intro p hp
        rcases hp with rfl | rfl | rfl
        · have hβa : β a = 0 := by dsimp [β, det2D]; ring
          have hγa : γ a = 0 := by dsimp [γ, det2D]; ring
          have hαa : α a = 1 := by dsimp [α]; rw [hβa, hγa]; ring
          exact ⟨by linarith, by linarith, by linarith⟩
        · have hβb : β b = 1 := div_self hΔ_ne
          have hγb : γ b = 0 := by dsimp [γ, det2D]; ring
          have hαb : α b = 0 := by dsimp [α]; rw [hβb, hγb]; ring
          exact ⟨by linarith, by linarith, by linarith⟩
        · have hβc : β c = 0 := by dsimp [β, det2D]; ring
          have hγc : γ c = 1 := div_self hΔ_ne
          have hαc : α c = 0 := by dsimp [α]; rw [hβc, hγc]; ring
          exact ⟨by linarith, by linarith, by linarith⟩
      exact convexHull_min hSub_H hConv_H hz_t₀

    let m₀ : ℝ × ℝ := ((a.1 + b.1 + c.1) / 3, (a.2 + b.2 + c.2) / 3)
    have hβ_m₀ : β m₀ = 1 / 3 := by
      have hdet : det2D (m₀ - a) (c - a) = Δ / 3 := by dsimp [m₀, Δ, det2D]; ring
      dsimp [β]; rw [hdet]; field_simp [hΔ_ne]
    have hγ_m₀ : γ m₀ = 1 / 3 := by
      have hdet : det2D (b - a) (m₀ - a) = Δ / 3 := by dsimp [m₀, Δ, det2D]; ring
      dsimp [γ]; rw [hdet]; field_simp [hΔ_ne]
    have hα_m₀ : α m₀ = 1 / 3 := by
      dsimp [α]; rw [hβ_m₀, hγ_m₀]; ring

    have hDen_z : 0 < 2 * (‖m₀ - z‖ + 1) := by
      have hnn : 0 ≤ ‖m₀ - z‖ := norm_nonneg _
      linarith
    let lam : ℝ := min (1 / 2) (r₀ / (2 * (‖m₀ - z‖ + 1)))
    have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hr₀_pos hDen_z)
    have hlam_le_half : lam ≤ 1 / 2 := min_le_left _ _
    have hlam_le_r₀ : lam ≤ r₀ / (2 * (‖m₀ - z‖ + 1)) := min_le_right _ _

    let y₀ : ℝ × ℝ := (1 - lam) • z + lam • m₀
    have hy₀_dist : ‖y₀ - z‖ < r₀ / 2 := by
      have hdiff : y₀ - z = lam • (m₀ - z) := by
        ext <;> simp only [y₀, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
      have hmul : lam * (2 * (‖m₀ - z‖ + 1)) ≤ r₀ := (le_div_iff₀ hDen_z).mp hlam_le_r₀
      have hnn : 0 ≤ ‖m₀ - z‖ := norm_nonneg _
      nlinarith

    have h1mlam_nonneg : 0 ≤ 1 - lam := by linarith
    have hα_y₀ : lam / 3 ≤ α y₀ := by
      rw [hα_aff z m₀ (1 - lam) lam (by ring), hα_m₀]
      have := mul_nonneg h1mlam_nonneg hBary_z.1
      linarith
    have hβ_y₀ : lam / 3 ≤ β y₀ := by
      rw [hβ_aff z m₀ (1 - lam) lam (by ring), hβ_m₀]
      have := mul_nonneg h1mlam_nonneg hBary_z.2.1
      linarith
    have hγ_y₀ : lam / 3 ≤ γ y₀ := by
      rw [hγ_aff z m₀ (1 - lam) lam (by ring), hγ_m₀]
      have := mul_nonneg h1mlam_nonneg hBary_z.2.2
      linarith

    let M_lip : ℝ := |c.1 - a.1| + |c.2 - a.2| + |b.1 - a.1| + |b.2 - a.2| + 1
    have hM_lip_pos : 0 < M_lip := by
      have h1 := abs_nonneg (c.1 - a.1)
      have h2 := abs_nonneg (c.2 - a.2)
      have h3 := abs_nonneg (b.1 - a.1)
      have h4 := abs_nonneg (b.2 - a.2)
      dsimp [M_lip]; linarith
    let r₁ : ℝ := min (1 / 2) (min (r₀ / 2) (lam * Δ / (12 * M_lip)))
    have hr₁_pos : 0 < r₁ :=
      lt_min (by norm_num) (lt_min (by linarith)
        (div_pos (mul_pos hlam_pos hΔ) (by linarith)))
    have hr₁_le_half : r₁ ≤ 1 / 2 := min_le_left _ _
    have hr₁_le_r₀ : r₁ ≤ r₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr₁_le_lip : r₁ ≤ lam * Δ / (12 * M_lip) :=
      (min_le_right _ _).trans (min_le_right _ _)

    have hStrictCoord : ∀ (w : ℝ × ℝ), 0 < α w → 0 < β w → 0 < γ w →
        ∀ (x_a x_b x_c x_w : ℝ),
          x_w = α w * x_a + β w * x_b + γ w * x_c →
          |x_a| ≤ R → |x_b| ≤ R → |x_c| ≤ R →
          ¬ (x_a = x_b ∧ x_a = x_c) → |x_w| < R := by
      intro w hαw hβw hγw x_a x_b x_c x_w hxw hxa hxb hxc hNotEq
      have hsum_w : α w + β w + γ w = 1 := by dsimp [α]; ring
      obtain ⟨hxa_lo, hxa_hi⟩ := abs_le.mp hxa
      obtain ⟨hxb_lo, hxb_hi⟩ := abs_le.mp hxb
      obtain ⟨hxc_lo, hxc_hi⟩ := abs_le.mp hxc
      rw [abs_lt]
      constructor
      · by_contra hle
        have hta : 0 ≤ α w * (x_a + R) := mul_nonneg (le_of_lt hαw) (by linarith)
        have htb : 0 ≤ β w * (x_b + R) := mul_nonneg (le_of_lt hβw) (by linarith)
        have htc : 0 ≤ γ w * (x_c + R) := mul_nonneg (le_of_lt hγw) (by linarith)
        have htot : α w * (x_a + R) + β w * (x_b + R) + γ w * (x_c + R) ≤ 0 := by
          have hid : α w * (x_a + R) + β w * (x_b + R) + γ w * (x_c + R) =
              x_w + (α w + β w + γ w) * R := by rw [hxw]; ring
          rw [hid, hsum_w, one_mul]
          linarith
        have ha0 : α w * (x_a + R) = 0 := by linarith
        have hb0 : β w * (x_b + R) = 0 := by linarith
        have hc0 : γ w * (x_c + R) = 0 := by linarith
        have hxa_eq : x_a = -R := by
          rcases mul_eq_zero.mp ha0 with h | h <;> linarith
        have hxb_eq : x_b = -R := by
          rcases mul_eq_zero.mp hb0 with h | h <;> linarith
        have hxc_eq : x_c = -R := by
          rcases mul_eq_zero.mp hc0 with h | h <;> linarith
        exact hNotEq ⟨hxa_eq.trans hxb_eq.symm, hxa_eq.trans hxc_eq.symm⟩
      · by_contra hle
        have hta : 0 ≤ α w * (R - x_a) := mul_nonneg (le_of_lt hαw) (by linarith)
        have htb : 0 ≤ β w * (R - x_b) := mul_nonneg (le_of_lt hβw) (by linarith)
        have htc : 0 ≤ γ w * (R - x_c) := mul_nonneg (le_of_lt hγw) (by linarith)
        have htot : α w * (R - x_a) + β w * (R - x_b) + γ w * (R - x_c) ≤ 0 := by
          have hid : α w * (R - x_a) + β w * (R - x_b) + γ w * (R - x_c) =
              (α w + β w + γ w) * R - x_w := by rw [hxw]; ring
          rw [hid, hsum_w, one_mul]
          linarith
        have ha0 : α w * (R - x_a) = 0 := by linarith
        have hb0 : β w * (R - x_b) = 0 := by linarith
        have hc0 : γ w * (R - x_c) = 0 := by linarith
        have hxa_eq : x_a = R := by
          rcases mul_eq_zero.mp ha0 with h | h <;> linarith
        have hxb_eq : x_b = R := by
          rcases mul_eq_zero.mp hb0 with h | h <;> linarith
        have hxc_eq : x_c = R := by
          rcases mul_eq_zero.mp hc0 with h | h <;> linarith
        exact hNotEq ⟨hxa_eq.trans hxb_eq.symm, hxa_eq.trans hxc_eq.symm⟩

    have hBoxSpec : ∀ w : ℝ × ℝ, |w.1 - y₀.1| < r₁ → |w.2 - y₀.2| < r₁ →
        w ∈ Metric.ball z r₀ ∧ w ∈ D g ∧ |w.1| < R ∧ |w.2| < R := by
      intro w hw1 hw2
      have hwy₀_norm : ‖w - y₀‖ < r₁ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_lt hw1 hw2
      have hw_ball_mem : w ∈ Metric.ball z r₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have htri : ‖w - z‖ ≤ ‖w - y₀‖ + ‖y₀ - z‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (w - y₀) (y₀ - z)
        linarith
      have hLipBound : r₁ * M_lip / Δ ≤ lam / 12 := by
        have h1 : r₁ * (12 * M_lip) ≤ lam * Δ :=
          (le_div_iff₀ (by linarith : 0 < 12 * M_lip)).mp hr₁_le_lip
        rw [div_le_iff₀ hΔ]
        linarith
      have hβ_diff : |β w - β y₀| ≤ lam / 12 := by
        have heq : β w - β y₀ = det2D (w - y₀) (c - a) / Δ := by
          dsimp [β]; field_simp [hΔ_ne]; dsimp [det2D]; ring
        rw [heq, abs_div, abs_of_pos hΔ]
        have hdet_le : |det2D (w - y₀) (c - a)| ≤ r₁ * M_lip := by
          calc |det2D (w - y₀) (c - a)|
              = |(w.1 - y₀.1) * (c.2 - a.2) - (w.2 - y₀.2) * (c.1 - a.1)| := rfl
            _ ≤ |(w.1 - y₀.1) * (c.2 - a.2)| + |(w.2 - y₀.2) * (c.1 - a.1)| := abs_sub _ _
            _ = |w.1 - y₀.1| * |c.2 - a.2| + |w.2 - y₀.2| * |c.1 - a.1| := by
                rw [abs_mul, abs_mul]
            _ ≤ r₁ * |c.2 - a.2| + r₁ * |c.1 - a.1| :=
                add_le_add (mul_le_mul_of_nonneg_right (le_of_lt hw1) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right (le_of_lt hw2) (abs_nonneg _))
            _ ≤ r₁ * M_lip := by
                have hc1 := abs_nonneg (c.1 - a.1)
                have hc2 := abs_nonneg (c.2 - a.2)
                have hb1 := abs_nonneg (b.1 - a.1)
                have hb2 := abs_nonneg (b.2 - a.2)
                have hleM : |c.2 - a.2| + |c.1 - a.1| ≤ M_lip := by dsimp [M_lip]; linarith
                have hmul := mul_le_mul_of_nonneg_left hleM (le_of_lt hr₁_pos)
                linarith
        exact (div_le_div_of_nonneg_right hdet_le (le_of_lt hΔ)).trans hLipBound
      have hγ_diff : |γ w - γ y₀| ≤ lam / 12 := by
        have heq : γ w - γ y₀ = det2D (b - a) (w - y₀) / Δ := by
          dsimp [γ]; field_simp [hΔ_ne]; dsimp [det2D]; ring
        rw [heq, abs_div, abs_of_pos hΔ]
        have hdet_le : |det2D (b - a) (w - y₀)| ≤ r₁ * M_lip := by
          calc |det2D (b - a) (w - y₀)|
              = |(b.1 - a.1) * (w.2 - y₀.2) - (b.2 - a.2) * (w.1 - y₀.1)| := rfl
            _ ≤ |(b.1 - a.1) * (w.2 - y₀.2)| + |(b.2 - a.2) * (w.1 - y₀.1)| := abs_sub _ _
            _ = |b.1 - a.1| * |w.2 - y₀.2| + |b.2 - a.2| * |w.1 - y₀.1| := by
                rw [abs_mul, abs_mul]
            _ ≤ |b.1 - a.1| * r₁ + |b.2 - a.2| * r₁ :=
                add_le_add (mul_le_mul_of_nonneg_left (le_of_lt hw2) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left (le_of_lt hw1) (abs_nonneg _))
            _ ≤ r₁ * M_lip := by
                have hc1 := abs_nonneg (c.1 - a.1)
                have hc2 := abs_nonneg (c.2 - a.2)
                have hb1 := abs_nonneg (b.1 - a.1)
                have hb2 := abs_nonneg (b.2 - a.2)
                have hleM : |b.1 - a.1| + |b.2 - a.2| ≤ M_lip := by dsimp [M_lip]; linarith
                have hmul := mul_le_mul_of_nonneg_left hleM (le_of_lt hr₁_pos)
                linarith
        exact (div_le_div_of_nonneg_right hdet_le (le_of_lt hΔ)).trans hLipBound
      have hβw_pos : 0 < β w := by
        have hlo := (abs_le.mp hβ_diff).1
        linarith
      have hγw_pos : 0 < γ w := by
        have hlo := (abs_le.mp hγ_diff).1
        linarith
      have hαw_pos : 0 < α w := by
        have hβ_hi := (abs_le.mp hβ_diff).2
        have hγ_hi := (abs_le.mp hγ_diff).2
        have hrel : α w = α y₀ - (β w - β y₀) - (γ w - γ y₀) := by dsimp [α]; ring
        linarith
      have hw_t₀ : w ∈ triHull2D t₀ := by
        have ha_hull : a ∈ triHull2D t₀ := subset_convexHull ℝ {a, b, c} (by simp)
        have hb_hull : b ∈ triHull2D t₀ := subset_convexHull ℝ {a, b, c} (by simp)
        have hc_hull : c ∈ triHull2D t₀ := subset_convexHull ℝ {a, b, c} (by simp)
        have hConv_t₀ : Convex ℝ (triHull2D t₀) := convex_convexHull ℝ {a, b, c}
        have hβγ_pos : 0 < β w + γ w := by linarith
        have hβγ_ne : β w + γ w ≠ 0 := ne_of_gt hβγ_pos
        let p_bc : ℝ × ℝ := (β w / (β w + γ w)) • b + (γ w / (β w + γ w)) • c
        have hp_bc : p_bc ∈ triHull2D t₀ :=
          hConv_t₀ hb_hull hc_hull
            (div_nonneg (le_of_lt hβw_pos) (le_of_lt hβγ_pos))
            (div_nonneg (le_of_lt hγw_pos) (le_of_lt hβγ_pos))
            (by field_simp [hβγ_ne])
        have hw_comb : α w • a + (β w + γ w) • p_bc = w := by
          calc α w • a + (β w + γ w) • p_bc
              = α w • a + β w • b + γ w • c := by
                ext <;> simp only [p_bc, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
                  Prod.smul_snd, smul_eq_mul] <;> (field_simp [hβγ_ne]; ring)
            _ = w := hBary_id w
        rw [← hw_comb]
        exact hConv_t₀ ha_hull hp_bc (le_of_lt hαw_pos) (le_of_lt hβγ_pos) (by dsimp [α]; ring)
      have hw_Dg : w ∈ D g := Set.mem_iUnion₂.mpr ⟨t₀, ht₀, hw_t₀⟩
      have hw_id := (hBary_id w).symm
      have hw1_eq : w.1 = α w * a.1 + β w * b.1 + γ w * c.1 := by
        simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hw_id
      have hw2_eq : w.2 = α w * a.2 + β w * b.2 + γ w * c.2 := by
        simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hw_id
      have hNotCol1 : ¬ (a.1 = b.1 ∧ a.1 = c.1) := by
        rintro ⟨hab1, hac1⟩
        have h0 : Δ = 0 := by dsimp [Δ, det2D]; rw [← hab1, ← hac1]; ring
        exact hΔ_ne h0
      have hNotCol2 : ¬ (a.2 = b.2 ∧ a.2 = c.2) := by
        rintro ⟨hab2, hac2⟩
        have h0 : Δ = 0 := by dsimp [Δ, det2D]; rw [← hab2, ← hac2]; ring
        exact hΔ_ne h0
      exact ⟨hw_ball_mem, hw_Dg,
        hStrictCoord w hαw_pos hβw_pos hγw_pos a.1 b.1 c.1 w.1 hw1_eq ha_sq.1 hb_sq.1 hc_sq.1 hNotCol1,
        hStrictCoord w hαw_pos hβw_pos hγw_pos a.2 b.2 c.2 w.2 hw2_eq ha_sq.2 hb_sq.2 hc_sq.2 hNotCol2⟩

    let M : ℕ := (Q g).length
    let s : Fin (2 * M + 1) → ℝ := fun k => ((k.val : ℝ) + 1) / (2 * (M : ℝ) + 2) * r₁
    let w_pt : Fin (2 * M + 1) → ℝ × ℝ := fun k => (y₀.1 + s k, y₀.2 + (s k) ^ 2)

    have hs_bounds : ∀ k : Fin (2 * M + 1), 0 < s k ∧ s k < r₁ := by
      intro k
      have hk_lt : (k.val : ℝ) < 2 * (M : ℝ) + 1 := by exact_mod_cast k.isLt
      have hk_nn : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hden_pos : (0 : ℝ) < 2 * (M : ℝ) + 2 := by linarith
      have hfrac_pos : 0 < ((k.val : ℝ) + 1) / (2 * (M : ℝ) + 2) :=
        div_pos (by linarith) hden_pos
      have hfrac_lt : ((k.val : ℝ) + 1) / (2 * (M : ℝ) + 2) < 1 :=
        (div_lt_one hden_pos).mpr (by linarith)
      refine ⟨mul_pos hfrac_pos hr₁_pos, ?_⟩
      calc s k = ((k.val : ℝ) + 1) / (2 * (M : ℝ) + 2) * r₁ := rfl
        _ < 1 * r₁ := mul_lt_mul_of_pos_right hfrac_lt hr₁_pos
        _ = r₁ := one_mul r₁

    have hs_inj : ∀ k₁ k₂ : Fin (2 * M + 1), k₁ ≠ k₂ → s k₁ ≠ s k₂ := by
      intro k₁ k₂ hne hseq
      apply hne
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hden_ne : (2 * (M : ℝ) + 2) ≠ 0 := ne_of_gt (by linarith)
      have hr₁_ne : r₁ ≠ 0 := ne_of_gt hr₁_pos
      dsimp [s] at hseq
      have hfrac_eq : ((k₁.val : ℝ) + 1) / (2 * (M : ℝ) + 2) =
          ((k₂.val : ℝ) + 1) / (2 * (M : ℝ) + 2) := mul_right_cancel₀ hr₁_ne hseq
      have hnum_eq : (k₁.val : ℝ) + 1 = (k₂.val : ℝ) + 1 := by
        field_simp [hden_ne] at hfrac_eq
        linarith
      have hcast_eq : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
      exact Fin.ext (Nat.cast_inj.mp hcast_eq)

    have hw_in_box : ∀ k : Fin (2 * M + 1),
        |(w_pt k).1 - y₀.1| < r₁ ∧ |(w_pt k).2 - y₀.2| < r₁ := by
      intro k
      obtain ⟨hsk_pos, hsk_lt⟩ := hs_bounds k
      have hsk_lt_one : s k < 1 := by linarith
      have hsq_pos : 0 < (s k) ^ 2 := sq_pos_of_pos hsk_pos
      have hsq_lt : (s k) ^ 2 < r₁ := by nlinarith
      refine ⟨?_, ?_⟩
      · have h1 : (w_pt k).1 - y₀.1 = s k := by dsimp [w_pt]; ring
        rw [h1, abs_of_pos hsk_pos]
        exact hsk_lt
      · have h2 : (w_pt k).2 - y₀.2 = (s k) ^ 2 := by dsimp [w_pt]; ring
        rw [h2, abs_of_pos hsq_pos]
        exact hsq_lt

    have hEscape : ∃ k₀ : Fin (2 * M + 1), w_pt k₀ ∉ polyEdgeSet2D (Q g) := by
      by_contra hAllIn
      have hExIdx : ∀ k : Fin (2 * M + 1), ∃ i : Fin M,
          w_pt k ∈ segment ℝ ((Q g)[i.val]'i.isLt)
            ((Q g)[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
        intro k
        have hk_in : w_pt k ∈ polyEdgeSet2D (Q g) := by_contra fun hk => hAllIn ⟨k, hk⟩
        simpa [polyEdgeSet2D, M] using hk_in
      choose ϕ hϕ using hExIdx
      have hCard : Fintype.card (Fin M) * 2 < Fintype.card (Fin (2 * M + 1)) := by
        simp only [Fintype.card_fin]
        omega
      obtain ⟨i, hi_card⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card ϕ hCard
      obtain ⟨k₁, k₂, k₃, hk₁_mem, hk₂_mem, hk₃_mem, hk₁₂, hk₁₃, hk₂₃⟩ :=
        Finset.two_lt_card_iff.mp hi_card
      have hϕ₁ : ϕ k₁ = i := (Finset.mem_filter.mp hk₁_mem).2
      have hϕ₂ : ϕ k₂ = i := (Finset.mem_filter.mp hk₂_mem).2
      have hϕ₃ : ϕ k₃ = i := (Finset.mem_filter.mp hk₃_mem).2
      let u : ℝ × ℝ := (Q g)[i.val]'i.isLt
      let v : ℝ × ℝ := (Q g)[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      have hSegDet : ∀ p ∈ segment ℝ u v, det2D (v - u) (p - u) = 0 := by
        intro p hp
        rw [segment_eq_image ℝ u v] at hp
        rcases hp with ⟨θ, _, rfl⟩
        dsimp [det2D]
        ring
      have hmem₁ : w_pt k₁ ∈ segment ℝ u v := by simpa [hϕ₁, u, v] using hϕ k₁
      have hmem₂ : w_pt k₂ ∈ segment ℝ u v := by simpa [hϕ₂, u, v] using hϕ k₂
      have hmem₃ : w_pt k₃ ∈ segment ℝ u v := by simpa [hϕ₃, u, v] using hϕ k₃
      have hD₁ : det2D (v - u) (w_pt k₁ - u) = 0 := hSegDet (w_pt k₁) hmem₁
      have hD₂ : det2D (v - u) (w_pt k₂ - u) = 0 := hSegDet (w_pt k₂) hmem₂
      have hD₃ : det2D (v - u) (w_pt k₃ - u) = 0 := hSegDet (w_pt k₃) hmem₃
      let s₁ : ℝ := s k₁
      let s₂ : ℝ := s k₂
      let s₃ : ℝ := s k₃
      let V : ℝ := (s₁ - s₂) * (s₂ - s₃) * (s₃ - s₁)
      have hV_ne : V ≠ 0 :=
        mul_ne_zero
          (mul_ne_zero (sub_ne_zero.mpr (hs_inj k₁ k₂ hk₁₂))
            (sub_ne_zero.mpr (hs_inj k₂ k₃ hk₂₃)))
          (sub_ne_zero.mpr (hs_inj k₃ k₁ hk₁₃.symm))
      have hId1 : (v.1 - u.1) * V =
          -((s₂ - s₃) * det2D (v - u) (w_pt k₁ - u) +
            (s₃ - s₁) * det2D (v - u) (w_pt k₂ - u) +
            (s₁ - s₂) * det2D (v - u) (w_pt k₃ - u)) := by
        dsimp [V, s₁, s₂, s₃, w_pt, det2D]
        ring
      have hId2 : (v.2 - u.2) * V =
          -((s₂ ^ 2 - s₃ ^ 2) * det2D (v - u) (w_pt k₁ - u) +
            (s₃ ^ 2 - s₁ ^ 2) * det2D (v - u) (w_pt k₂ - u) +
            (s₁ ^ 2 - s₂ ^ 2) * det2D (v - u) (w_pt k₃ - u)) := by
        dsimp [V, s₁, s₂, s₃, w_pt, det2D]
        ring
      rw [hD₁, hD₂, hD₃] at hId1 hId2
      simp only [mul_zero, add_zero, neg_zero] at hId1 hId2
      have hv1 : v.1 = u.1 := by
        rcases mul_eq_zero.mp hId1 with h | h
        · linarith
        · exact absurd h hV_ne
      have hv2 : v.2 = u.2 := by
        rcases mul_eq_zero.mp hId2 with h | h
        · linarith
        · exact absurd h hV_ne
      have huv_eq : u = v := Prod.ext hv1.symm hv2.symm
      exact (hSimp g).2.1 i huv_eq

    obtain ⟨k₀, hk₀_not_g⟩ := hEscape
    let w : ℝ × ℝ := w_pt k₀
    obtain ⟨hw_b1, hw_b2⟩ := hw_in_box k₀
    obtain ⟨hw_in_ball, hw_in_Dg, hw_lt1, hw_lt2⟩ := hBoxSpec w hw_b1 hw_b2
    have hw_f : wRay (Q f) w = 1 := hw_ball w hw_in_ball
    have hw_g : wRay (Q g) w = 1 := ((hPT g).2.2.2.2.1 w hk₀_not_g).1.mp hw_in_Dg
    have hw_sum : (∑ h : Fin 58, wRay (Q h) w) = 1 :=
      (hSumSq w).trans (hWind.2.2.2.2.2 R hR w hw_lt1 hw_lt2)
    have hw_nonneg : ∀ h ∈ (Finset.univ : Finset (Fin 58)), 0 ≤ wRay (Q h) w := by
      intro h _
      have hOr := (hPT h).2.2.2.2.2 rfl w
      omega
    have hle : wRay (Q f) w + wRay (Q g) w ≤ ∑ h : Fin 58, wRay (Q h) w :=
      Finset.add_le_sum hw_nonneg (Finset.mem_univ f) (Finset.mem_univ g) hfg
    omega

  refine ⟨hU_eq, ?_⟩
  intro f g hfg z hz
  exact ⟨hHalf f g hfg z hz.1 hz.2, hHalf g f hfg.symm z hz.2 hz.1⟩


theorem normalized_piccirillo_pair_matched_58_cell_complex (hWind : WindingEngineSpec)
    (hTri : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData Q ε tris)
    (P₁ P₂ : PLKnot)
    (hNorm₁ : IsNormalizedPiccirilloPolygon P₁)
    (hNorm₂ : IsNormalizedPiccirilloPolygon P₂)
    (R₁ : ℝ) (hR₁ : 0 < R₁)
    (hInHalf₁ : P₁.image ⊆ openCube3 (R₁ / 2)) :
    ∃ (R₂ : ℝ)
      (knotEdges3D : List ((R3 × R3) × (R3 × R3)))
      (skelEdges2D : List (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))))
      (Q₁ Q₂ : Fin 58 → List (ℝ × ℝ)),
      0 < R₂ ∧
      (P₁.image = ⋃ e ∈ knotEdges3D, segment ℝ e.1.1 e.1.2) ∧
      (P₂.image = ⋃ e ∈ knotEdges3D, segment ℝ e.2.1 e.2.2) ∧
      (∀ e ∈ knotEdges3D,
        projZ e.1.1 = projZ e.2.1 ∧
        projZ e.1.2 = projZ e.2.2 ∧
        ((projXY e.1.1, projXY e.1.2), (projXY e.2.1, projXY e.2.2)) ∈ skelEdges2D) ∧
      (∀ e ∈ skelEdges2D, e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2) ∧
      (∀ e ∈ skelEdges2D,
        ∃ f : Fin 58, ∃ i : Fin (Q₁ f).length, ∃ hlen : (Q₁ f).length = (Q₂ f).length,
          let i1 := (i.val + 1) % (Q₁ f).length
          let a₁ := (Q₁ f)[i.val]'i.isLt
          let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
          let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
          e = ((a₁, b₁), (a₂, b₂)) ∨ e = ((b₁, a₁), (b₂, a₂))) ∧
      (∀ e₁ ∈ skelEdges2D, ∀ e₂ ∈ skelEdges2D,
        (e₁.1.1 = e₂.1.1 ↔ e₁.2.1 = e₂.2.1) ∧
        (e₁.1.1 = e₂.1.2 ↔ e₁.2.1 = e₂.2.2) ∧
        (e₁.1.2 = e₂.1.1 ↔ e₁.2.2 = e₂.2.1) ∧
        (e₁.1.2 = e₂.1.2 ↔ e₁.2.2 = e₂.2.2)) ∧
      (∀ e₁ ∈ skelEdges2D, ∀ e₂ ∈ skelEdges2D, ∀ p ∈ openSegment ℝ e₁.1.1 e₁.1.2,
        p ∉ ({e₂.1.1, e₂.1.2} : Set (ℝ × ℝ)) ∧
        (p ∈ openSegment ℝ e₂.1.1 e₂.1.2 →
          (e₁ = e₂ ∨ (e₁.1 = (e₂.1.2, e₂.1.1) ∧ e₁.2 = (e₂.2.2, e₂.2.1))))) ∧
      (∀ e₁ ∈ skelEdges2D, ∀ e₂ ∈ skelEdges2D, ∀ p ∈ openSegment ℝ e₁.2.1 e₁.2.2,
        p ∉ ({e₂.2.1, e₂.2.2} : Set (ℝ × ℝ)) ∧
        (p ∈ openSegment ℝ e₂.2.1 e₂.2.2 →
          (e₁ = e₂ ∨ (e₁.1 = (e₂.1.2, e₂.1.1) ∧ e₁.2 = (e₂.2.2, e₂.2.1))))) ∧
      (∀ f : Fin 58,
        ∃ hlen : (Q₁ f).length = (Q₂ f).length,
          (∀ p ∈ Q₁ f, p ∈ closedSquare2 R₁) ∧
          (∀ p ∈ Q₂ f, p ∈ closedSquare2 R₂) ∧
          IsSimplePoly2D (Q₁ f) ∧
          IsSimplePoly2D (Q₂ f) ∧
          (∃ x₁ ∉ polyEdgeSet2D (Q₁ f), wRay (Q₁ f) x₁ = 1) ∧
          (∃ x₂ ∉ polyEdgeSet2D (Q₂ f), wRay (Q₂ f) x₂ = 1) ∧
          ∀ i : Fin (Q₁ f).length,
            let i1 := (i.val + 1) % (Q₁ f).length
            let a₁ := (Q₁ f)[i.val]'i.isLt
            let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
            let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
            let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
            (((a₁, b₁), (a₂, b₂)) ∈ skelEdges2D ∨ ((b₁, a₁), (b₂, a₂)) ∈ skelEdges2D)) ∧
      (∀ (tris₁ : Fin 58 → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        (∀ f : Fin 58, PolyTriangulationData (Q₁ f) 1 (tris₁ f)) →
        (⋃ f : Fin 58, ⋃ t ∈ tris₁ f, triHull2D t) = closedSquare2 R₁ ∧
        ∀ f g : Fin 58, f ≠ g →
          (⋃ t ∈ tris₁ f, triHull2D t) ∩ (⋃ t ∈ tris₁ g, triHull2D t) ⊆
            polyEdgeSet2D (Q₁ f) ∩ polyEdgeSet2D (Q₁ g)) ∧
      (∀ (tris₂ : Fin 58 → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        (∀ f : Fin 58, PolyTriangulationData (Q₂ f) 1 (tris₂ f)) →
        (⋃ f : Fin 58, ⋃ t ∈ tris₂ f, triHull2D t) = closedSquare2 R₂ ∧
        ∀ f g : Fin 58, f ≠ g →
          (⋃ t ∈ tris₂ f, triHull2D t) ∩ (⋃ t ∈ tris₂ g, triHull2D t) ⊆
            polyEdgeSet2D (Q₂ f) ∩ polyEdgeSet2D (Q₂ g)) :=
by
  rcases hNorm₁ with ⟨hSimp₁_knot, hLen880₁, τ₁, k_ray₁, η_ray₁, hRest₁⟩
  have hData₁ : NormalizedPiccirilloData P₁ τ₁ k_ray₁ η_ray₁ :=
    ⟨hSimp₁_knot, hLen880₁, hRest₁⟩
  rcases hNorm₂ with ⟨hSimp₂_knot, hLen880₂, τ₂, k_ray₂, η_ray₂, hRest₂⟩
  have hData₂ : NormalizedPiccirilloData P₂ τ₂ k_ray₂ η_ray₂ :=
    ⟨hSimp₂_knot, hLen880₂, hRest₂⟩
  obtain ⟨R₂, hR₂, hInHalf₂⟩ : ∃ R₂ : ℝ, 0 < R₂ ∧ P₂.image ⊆ openCube3 (R₂ / 2) := by
    let S₂ : ℝ := (P₂.vertices.map (fun v : R3 => ‖v‖)).sum
    let R₂ : ℝ := 2 * (S₂ + 1)
    have hListNonneg₂ : ∀ x ∈ P₂.vertices.map (fun v : R3 => ‖v‖), (0 : ℝ) ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
      exact norm_nonneg v
    have hS₂_nonneg : 0 ≤ S₂ := List.sum_nonneg hListNonneg₂
    have hR₂ : 0 < R₂ := by dsimp only [R₂]; linarith
    refine ⟨R₂, hR₂, ?_⟩
    intro y hy
    rcases hy with ⟨t, _, rfl⟩
    have hV₂_ne : P₂.vertices.length ≠ 0 := by
      have h3 := P₂.three_le
      omega
    have hn_pos : (0 : ℝ) < (P₂.vertices.length : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hV₂_ne
    unfold plCurve
    simp only [hV₂_ne, ↓reduceDIte]
    let n : ℕ := P₂.vertices.length
    let s : ℝ := t - (n : ℝ) * Int.floor (t / (n : ℝ))
    let k : ℕ := (Int.floor s).toNat
    let α : ℝ := s - (k : ℝ)
    have hs_nonneg : 0 ≤ s := by
      have hfl : (Int.floor (t / (n : ℝ)) : ℝ) ≤ t / (n : ℝ) := Int.floor_le _
      have hmul : (n : ℝ) * (Int.floor (t / (n : ℝ)) : ℝ) ≤ t := by
        have h1 := mul_le_mul_of_nonneg_left hfl (le_of_lt hn_pos)
        rwa [mul_div_cancel₀ _ (ne_of_gt hn_pos)] at h1
      dsimp only [s, n]
      linarith
    have hfl_s_nonneg : (0 : ℤ) ≤ Int.floor s := Int.floor_nonneg.mpr hs_nonneg
    have hk_cast : (k : ℝ) = (Int.floor s : ℝ) := by
      dsimp only [k]
      exact_mod_cast Int.toNat_of_nonneg hfl_s_nonneg
    have hα_nonneg : 0 ≤ α := by
      dsimp only [α]
      rw [hk_cast]
      have := Int.floor_le s
      linarith
    have h1mα_nonneg : 0 ≤ 1 - α := by
      dsimp only [α]
      rw [hk_cast]
      have := Int.lt_floor_add_one s
      linarith
    let v₀ : R3 := P₂.vertices[k % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV₂_ne))
    let v₁ : R3 := P₂.vertices[(k + 1) % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV₂_ne))
    have hv₀_le : ‖v₀‖ ≤ S₂ :=
      List.single_le_sum hListNonneg₂ ‖v₀‖ (List.mem_map.mpr ⟨v₀, List.getElem_mem _, rfl⟩)
    have hv₁_le : ‖v₁‖ ≤ S₂ :=
      List.single_le_sum hListNonneg₂ ‖v₁‖ (List.mem_map.mpr ⟨v₁, List.getElem_mem _, rfl⟩)
    have hnorm_lt : ‖(1 - α) • v₀ + α • v₁‖ < R₂ / 2 := by
      have htri : ‖(1 - α) • v₀ + α • v₁‖ ≤ (1 - α) * ‖v₀‖ + α * ‖v₁‖ := by
        calc ‖(1 - α) • v₀ + α • v₁‖
            ≤ ‖(1 - α) • v₀‖ + ‖α • v₁‖ := norm_add_le _ _
          _ = ‖1 - α‖ * ‖v₀‖ + ‖α‖ * ‖v₁‖ := by rw [norm_smul, norm_smul]
          _ = (1 - α) * ‖v₀‖ + α * ‖v₁‖ := by
              rw [Real.norm_of_nonneg h1mα_nonneg, Real.norm_of_nonneg hα_nonneg]
      have hcomb : (1 - α) * ‖v₀‖ + α * ‖v₁‖ ≤ S₂ := by
        calc (1 - α) * ‖v₀‖ + α * ‖v₁‖
            ≤ (1 - α) * S₂ + α * S₂ :=
              add_le_add (mul_le_mul_of_nonneg_left hv₀_le h1mα_nonneg)
                (mul_le_mul_of_nonneg_left hv₁_le hα_nonneg)
          _ = S₂ := by ring
      dsimp only [R₂]
      linarith
    intro j
    change |((1 - α) • v₀ + α • v₁) j| < R₂ / 2
    have hcoord : |((1 - α) • v₀ + α • v₁) j| ≤ ‖(1 - α) • v₀ + α • v₁‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ((1 - α) • v₀ + α • v₁) j
    exact lt_of_le_of_lt hcoord hnorm_lt
  obtain ⟨tc, hPosTc, hValidTc₁, hValidTc₂⟩ :
      ∃ tc : PicTargetCounts,
        PicValidPosTarget tc ∧
        PicValidTargetFor τ₁ k_ray₁ tc ∧
        PicValidTargetFor τ₂ k_ray₂ tc := by
    let tc₀ : PicTargetCounts :=
      ((max 2 (max (picBaseZ0CountsArc73 τ₁ k_ray₁).1 (picBaseZ0CountsArc73 τ₂ k_ray₂).1),
        max 2 (max (picBaseZ0CountsArc73 τ₁ k_ray₁).2 (picBaseZ0CountsArc73 τ₂ k_ray₂).2)),
       fun idx =>
         max 2 (max (picBaseZ0CountStd τ₁ (idx.val + 1)) (picBaseZ0CountStd τ₂ (idx.val + 1))))
    have hPos : PicValidPosTarget tc₀ :=
      ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, fun _ => Nat.le_max_left _ _⟩
    refine ⟨tc₀, hPos, ⟨hPos, ?_, ?_, fun _ => ?_⟩, ⟨hPos, ?_, ?_, fun _ => ?_⟩⟩
    · exact le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    · exact le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    · exact le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    · exact le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    · exact le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    · exact le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  obtain ⟨hComb, hWindSum⟩ := combinatorial_58_cell_incidence tc hPosTc
  obtain ⟨hEta₁, hImg₁_raw, hLenZ₁, hLenK₁, hKnot₁, hSqV₁, hInj₁, hOpen₁, hArcSpec₁, hSimp₁⟩ :=
    single_piccirillo_polygon_arc_and_skel_geometry
      P₁ τ₁ k_ray₁ η_ray₁ R₁ tc hData₁ hR₁ hInHalf₁ hValidTc₁ hComb
  obtain ⟨hEta₂, hImg₂_raw, hLenZ₂, hLenK₂, hKnot₂, hSqV₂, hInj₂, hOpen₂, hArcSpec₂, hSimp₂⟩ :=
    single_piccirillo_polygon_arc_and_skel_geometry
      P₂ τ₂ k_ray₂ η_ray₂ R₂ tc hData₂ hR₂ hInHalf₂ hValidTc₂ hComb
  let ev₁ := picEvalSkelVert P₁ τ₁ k_ray₁ η_ray₁ R₁ tc
  let ev₂ := picEvalSkelVert P₂ τ₂ k_ray₂ η_ray₂ R₂ tc
  let Q₁ : Fin 58 → List (ℝ × ℝ) := picSingleFacePoly2D P₁ τ₁ k_ray₁ η_ray₁ R₁ tc
  let Q₂ : Fin 58 → List (ℝ × ℝ) := picSingleFacePoly2D P₂ τ₂ k_ray₂ η_ray₂ R₂ tc
  have hSq₁ : ∀ f : Fin 58, ∀ p ∈ Q₁ f, p ∈ closedSquare2 R₁ := by
    intro f p hp
    rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
    exact hSqV₁ v ((hComb.2.2.1 f).2.2.1 v hv)
  have hSq₂ : ∀ f : Fin 58, ∀ p ∈ Q₂ f, p ∈ closedSquare2 R₂ := by
    intro f p hp
    rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
    exact hSqV₂ v ((hComb.2.2.1 f).2.2.1 v hv)
  have hPosW₁ :=
    single_piccirillo_polygon_positive_winding
      P₁ τ₁ k_ray₁ η_ray₁ R₁ tc hWind hData₁ hR₁ hInHalf₁ hValidTc₁ hComb hArcSpec₁ hSimp₁ hSq₁
  have hPosW₂ :=
    single_piccirillo_polygon_positive_winding
      P₂ τ₂ k_ray₂ η_ray₂ R₂ tc hWind hData₂ hR₂ hInHalf₂ hValidTc₂ hComb hArcSpec₂ hSimp₂ hSq₂
  let edges₁ := picSingleKnotEdges3D P₁ τ₁ k_ray₁ η_ray₁ tc
  let edges₂ := picSingleKnotEdges3D P₂ τ₂ k_ray₂ η_ray₂ tc
  let knotEdges3D : List ((R3 × R3) × (R3 × R3)) := List.zip edges₁ edges₂
  let skelEdges2D : List (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    (picSkelEdgeIDs tc).map (fun uv => ((ev₁ uv.1, ev₁ uv.2), (ev₂ uv.1, ev₂ uv.2)))
  have hLen12 : edges₁.length = edges₂.length := hLenZ₁.trans hLenZ₂.symm
  have hZipLen : knotEdges3D.length = edges₁.length := by
    dsimp only [knotEdges3D]
    rw [List.length_zip, hLen12, min_self]
  refine ⟨R₂, knotEdges3D, skelEdges2D, Q₁, Q₂, hR₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hImg₁_raw]
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨e₁, he₁, hy⟩
      rcases List.mem_iff_getElem.mp he₁ with ⟨idx, hidx₁, rfl⟩
      have hidx₂ : idx < edges₂.length := hLen12 ▸ hidx₁
      have hidxZ : idx < knotEdges3D.length := hZipLen ▸ hidx₁
      refine ⟨knotEdges3D[idx]'hidxZ, List.getElem_mem hidxZ, ?_⟩
      have hget : knotEdges3D[idx]'hidxZ = (edges₁[idx]'hidx₁, edges₂[idx]'hidx₂) := by
        dsimp only [knotEdges3D]
        exact List.getElem_zip
      rw [hget]
      exact hy
    · rintro ⟨e, he, hy⟩
      exact ⟨e.1, (List.of_mem_zip he).1, hy⟩
  · rw [hImg₂_raw]
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨e₂, he₂, hy⟩
      rcases List.mem_iff_getElem.mp he₂ with ⟨idx, hidx₂, rfl⟩
      have hidx₁ : idx < edges₁.length := hLen12.symm ▸ hidx₂
      have hidxZ : idx < knotEdges3D.length := hZipLen ▸ hidx₁
      refine ⟨knotEdges3D[idx]'hidxZ, List.getElem_mem hidxZ, ?_⟩
      have hget : knotEdges3D[idx]'hidxZ = (edges₁[idx]'hidx₁, edges₂[idx]'hidx₂) := by
        dsimp only [knotEdges3D]
        exact List.getElem_zip
      rw [hget]
      exact hy
    · rintro ⟨e, he, hy⟩
      exact ⟨e.2, (List.of_mem_zip he).2, hy⟩
  · intro e he
    rcases List.mem_iff_getElem.mp he with ⟨idx, hidxZ, rfl⟩
    have hidx₁ : idx < edges₁.length := hZipLen ▸ hidxZ
    have hidx₂ : idx < edges₂.length := hLen12 ▸ hidx₁
    have hidxZp : idx < (picAllKnotSegZPairs tc).length := hLenZ₁ ▸ hidx₁
    have hidxK : idx < (picSkelKnotEdgeIDs tc).length := hLenK₁ ▸ hidx₁
    have hget : knotEdges3D[idx]'hidxZ = (edges₁[idx]'hidx₁, edges₂[idx]'hidx₂) := by
      dsimp only [knotEdges3D]
      exact List.getElem_zip
    rw [hget]
    obtain ⟨hz1a, hz1b, hxy1a, hxy1b⟩ := hKnot₁ idx hidx₁ hidxZp hidxK
    obtain ⟨hz2a, hz2b, hxy2a, hxy2b⟩ := hKnot₂ idx hidx₂ hidxZp hidxK
    refine ⟨hz1a.trans hz2a.symm, hz1b.trans hz2b.symm, ?_⟩
    rw [hxy1a, hxy1b, hxy2a, hxy2b]
    let uv := (picSkelKnotEdgeIDs tc)[idx]'hidxK
    have huv_mem : uv ∈ picSkelEdgeIDs tc :=
      List.mem_append_left _ (List.getElem_mem hidxK)
    exact List.mem_map.mpr ⟨uv, huv_mem, rfl⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨uv, huv, rfl⟩
    obtain ⟨hVal1, hVal2, hNe⟩ := hComb.1 uv huv
    exact ⟨fun h1 => hNe (hInj₁ uv.1 uv.2 hVal1 hVal2 h1),
      fun h2 => hNe (hInj₂ uv.1 uv.2 hVal1 hVal2 h2)⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨uv, huv, rfl⟩
    obtain ⟨f, i, huv_eq⟩ := hComb.2.2.2 uv huv
    have hlenQ₁ : (Q₁ f).length = (picPolyVertIDs tc f).length := List.length_map _
    have hlenQ₂ : (Q₂ f).length = (picPolyVertIDs tc f).length := List.length_map _
    have hlen12 : (Q₁ f).length = (Q₂ f).length := hlenQ₁.trans hlenQ₂.symm
    let iQ : Fin (Q₁ f).length := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlenQ₁.symm⟩
    refine ⟨f, iQ, hlen12, ?_⟩
    have ha₁ : (Q₁ f)[iQ.val]'iQ.isLt = ev₁ ((picPolyVertIDs tc f)[i.val]'i.isLt) := by
      simp only [Q₁, picSingleFacePoly2D, List.getElem_map, iQ, ev₁]
    have hb₁ : (Q₁ f)[(iQ.val + 1) % (Q₁ f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
        ev₁ ((picPolyVertIDs tc f)[(i.val + 1) % (picPolyVertIDs tc f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
      simp only [Q₁, picSingleFacePoly2D, List.getElem_map, List.length_map, iQ, ev₁]
    have ha₂ : (Q₂ f)[iQ.val]'(Nat.lt_of_lt_of_eq iQ.isLt hlen12) =
        ev₂ ((picPolyVertIDs tc f)[i.val]'i.isLt) := by
      simp only [Q₂, picSingleFacePoly2D, List.getElem_map, iQ, ev₂]
    have hb₂ : (Q₂ f)[(iQ.val + 1) % (Q₁ f).length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) hlen12) =
        ev₂ ((picPolyVertIDs tc f)[(i.val + 1) % (picPolyVertIDs tc f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
      simp only [Q₁, Q₂, picSingleFacePoly2D, List.getElem_map, List.length_map, iQ, ev₂]
    dsimp only
    rw [ha₁, hb₁, ha₂, hb₂]
    rcases huv_eq with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro e₁ he₁ e₂ he₂
    rcases List.mem_map.mp he₁ with ⟨uv₁, huv₁, rfl⟩
    rcases List.mem_map.mp he₂ with ⟨uv₂, huv₂, rfl⟩
    obtain ⟨hV1a, hV1b, _⟩ := hComb.1 uv₁ huv₁
    obtain ⟨hV2a, hV2b, _⟩ := hComb.1 uv₂ huv₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨fun h => congrArg ev₂ (hInj₁ _ _ hV1a hV2a h),
        fun h => congrArg ev₁ (hInj₂ _ _ hV1a hV2a h)⟩
    · exact ⟨fun h => congrArg ev₂ (hInj₁ _ _ hV1a hV2b h),
        fun h => congrArg ev₁ (hInj₂ _ _ hV1a hV2b h)⟩
    · exact ⟨fun h => congrArg ev₂ (hInj₁ _ _ hV1b hV2a h),
        fun h => congrArg ev₁ (hInj₂ _ _ hV1b hV2a h)⟩
    · exact ⟨fun h => congrArg ev₂ (hInj₁ _ _ hV1b hV2b h),
        fun h => congrArg ev₁ (hInj₂ _ _ hV1b hV2b h)⟩
  · intro e₁ he₁ e₂ he₂ p hp
    rcases List.mem_iff_getElem.mp he₁ with ⟨i₁, hi₁, rfl⟩
    rcases List.mem_iff_getElem.mp he₂ with ⟨i₂, hi₂, rfl⟩
    have hLenSkel : skelEdges2D.length = (picSkelEdgeIDs tc).length := List.length_map _
    let k₁ : Fin (picSkelEdgeIDs tc).length := ⟨i₁, Nat.lt_of_lt_of_eq hi₁ hLenSkel⟩
    let k₂ : Fin (picSkelEdgeIDs tc).length := ⟨i₂, Nat.lt_of_lt_of_eq hi₂ hLenSkel⟩
    have he₁_eq : skelEdges2D[i₁]'hi₁ =
        ((ev₁ ((picSkelEdgeIDs tc)[k₁.val]'k₁.isLt).1,
          ev₁ ((picSkelEdgeIDs tc)[k₁.val]'k₁.isLt).2),
         (ev₂ ((picSkelEdgeIDs tc)[k₁.val]'k₁.isLt).1,
          ev₂ ((picSkelEdgeIDs tc)[k₁.val]'k₁.isLt).2)) := by
      simp only [skelEdges2D, List.getElem_map, k₁]
    have he₂_eq : skelEdges2D[i₂]'hi₂ =
        ((ev₁ ((picSkelEdgeIDs tc)[k₂.val]'k₂.isLt).1,
          ev₁ ((picSkelEdgeIDs tc)[k₂.val]'k₂.isLt).2),
         (ev₂ ((picSkelEdgeIDs tc)[k₂.val]'k₂.isLt).1,
          ev₂ ((picSkelEdgeIDs tc)[k₂.val]'k₂.isLt).2)) := by
      simp only [skelEdges2D, List.getElem_map, k₂]
    rw [he₁_eq] at hp ⊢
    rw [he₂_eq]
    dsimp only at hp ⊢
    obtain ⟨hNotEnd, hSameIdx⟩ := hOpen₁ k₁ k₂ p hp
    refine ⟨hNotEnd, fun hp₂ => Or.inl ?_⟩
    have hk : k₁ = k₂ := hSameIdx hp₂
    have hk_val : k₁.val = k₂.val := congrArg Fin.val hk
    simp only [hk_val]
  · intro e₁ he₁ e₂ he₂ p hp
    rcases List.mem_iff_getElem.mp he₁ with ⟨i₁, hi₁, rfl⟩
    rcases List.mem_iff_getElem.mp he₂ with ⟨i₂, hi₂, rfl⟩
    have hLenSkel : skelEdges2D.length = (picSkelEdgeIDs tc).length := List.length_map _
    let k₁ : Fin (picSkelEdgeIDs tc).length := ⟨i₁, Nat.lt_of_lt_of_eq hi₁ hLenSkel⟩
    let k₂ : Fin (picSkelEdgeIDs tc).length := ⟨i₂, Nat.lt_of_lt_of_eq hi₂ hLenSkel⟩
    have he₁_eq : skelEdges2D[i₁]'hi₁ =
        ((ev₁ ((picSkelEdgeIDs tc)[k₁.val]'k₁.isLt).1,
          ev₁ ((picSkelEdgeIDs tc)[k₁.val]'k₁.isLt).2),
         (ev₂ ((picSkelEdgeIDs tc)[k₁.val]'k₁.isLt).1,
          ev₂ ((picSkelEdgeIDs tc)[k₁.val]'k₁.isLt).2)) := by
      simp only [skelEdges2D, List.getElem_map, k₁]
    have he₂_eq : skelEdges2D[i₂]'hi₂ =
        ((ev₁ ((picSkelEdgeIDs tc)[k₂.val]'k₂.isLt).1,
          ev₁ ((picSkelEdgeIDs tc)[k₂.val]'k₂.isLt).2),
         (ev₂ ((picSkelEdgeIDs tc)[k₂.val]'k₂.isLt).1,
          ev₂ ((picSkelEdgeIDs tc)[k₂.val]'k₂.isLt).2)) := by
      simp only [skelEdges2D, List.getElem_map, k₂]
    rw [he₁_eq] at hp ⊢
    rw [he₂_eq]
    dsimp only at hp ⊢
    obtain ⟨hNotEnd, hSameIdx⟩ := hOpen₂ k₁ k₂ p hp
    refine ⟨hNotEnd, fun hp₂ => Or.inl ?_⟩
    have hk : k₁ = k₂ := hSameIdx hp₂
    have hk_val : k₁.val = k₂.val := congrArg Fin.val hk
    simp only [hk_val]
  · intro f
    have hlenQ₁ : (Q₁ f).length = (picPolyVertIDs tc f).length := List.length_map _
    have hlenQ₂ : (Q₂ f).length = (picPolyVertIDs tc f).length := List.length_map _
    have hlen12 : (Q₁ f).length = (Q₂ f).length := hlenQ₁.trans hlenQ₂.symm
    refine ⟨hlen12, hSq₁ f, hSq₂ f, hSimp₁ f, hSimp₂ f, hPosW₁ f, hPosW₂ f, ?_⟩
    intro i
    let iV : Fin (picPolyVertIDs tc f).length := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlenQ₁⟩
    have ha₁ : (Q₁ f)[i.val]'i.isLt = ev₁ ((picPolyVertIDs tc f)[iV.val]'iV.isLt) := by
      simp only [Q₁, picSingleFacePoly2D, List.getElem_map, iV, ev₁]
    have hb₁ : (Q₁ f)[(i.val + 1) % (Q₁ f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        ev₁ ((picPolyVertIDs tc f)[(iV.val + 1) % (picPolyVertIDs tc f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iV.isLt))) := by
      simp only [Q₁, picSingleFacePoly2D, List.getElem_map, List.length_map, iV, ev₁]
    have ha₂ : (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen12) =
        ev₂ ((picPolyVertIDs tc f)[iV.val]'iV.isLt) := by
      simp only [Q₂, picSingleFacePoly2D, List.getElem_map, iV, ev₂]
    have hb₂ : (Q₂ f)[(i.val + 1) % (Q₁ f).length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen12) =
        ev₂ ((picPolyVertIDs tc f)[(iV.val + 1) % (picPolyVertIDs tc f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iV.isLt))) := by
      simp only [Q₁, Q₂, picSingleFacePoly2D, List.getElem_map, List.length_map, iV, ev₂]
    dsimp only
    rw [ha₁, hb₁, ha₂, hb₂]
    rcases (hComb.2.2.1 f).2.2.2 iV with huv | hvu
    · exact Or.inl (List.mem_map.mpr ⟨_, huv, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_, hvu, rfl⟩)
  · intro tris₁ hPT₁
    exact fifty_eight_cell_winding_partition_of_square
      R₁ (η_ray₁ / 2) Q₁ tris₁ hWind hR₁ hEta₁.1 hEta₁.2 hSimp₁ hSq₁
      (fun x => hWindSum ev₁ x (fun a b => hWind.1 a b x)) hPT₁
  · intro tris₂ hPT₂
    exact fifty_eight_cell_winding_partition_of_square
      R₂ (η_ray₂ / 2) Q₂ tris₂ hWind hR₂ hEta₂.1 hEta₂.2 hSimp₂ hSq₂
      (fun x => hWindSum ev₂ x (fun a b => hWind.1 a b x)) hPT₂

