import ChallengeDeps
import Mathlib
import Submission.Defs.TraceSibling.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem single_normalized_polygon_arc_and_skel_geometry (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray R : ℝ) (tc : TargetCounts)
    (hNorm : NormalizedMirrorData P τ k_ray η_ray)
    (hR : 0 < R)
    (hInHalf : P.image ⊆ openCube3 (R / 2))
    (hValidTc : ValidTargetFor τ k_ray tc)
    (hComb : CombinatorialCellSpec tc) :
    (0 < η_ray / 2 ∧ η_ray / 2 < R) ∧
    (P.image = ⋃ e ∈ singleKnotEdges3D P τ k_ray η_ray tc, segment ℝ e.1 e.2) ∧
    (singleKnotEdges3D P τ k_ray η_ray tc).length = (allKnotSegZPairs tc).length ∧
    (singleKnotEdges3D P τ k_ray η_ray tc).length = (skelKnotEdgeIDs tc).length ∧
    (∀ (idx : ℕ)
      (h1 : idx < (singleKnotEdges3D P τ k_ray η_ray tc).length)
      (h2 : idx < (allKnotSegZPairs tc).length)
      (h3 : idx < (skelKnotEdgeIDs tc).length),
      let e3 := (singleKnotEdges3D P τ k_ray η_ray tc)[idx]'h1
      let zp := (allKnotSegZPairs tc)[idx]'h2
      let uv := (skelKnotEdgeIDs tc)[idx]'h3
      projZ e3.1 = zp.1 ∧
      projZ e3.2 = zp.2 ∧
      projXY e3.1 = evalSkelVert P τ k_ray η_ray R tc uv.1 ∧
      projXY e3.2 = evalSkelVert P τ k_ray η_ray R tc uv.2) ∧
    (∀ v : SkelVert, ValidSkelVert tc v →
      evalSkelVert P τ k_ray η_ray R tc v ∈ closedSquare2 R) ∧
    (∀ u v : SkelVert, ValidSkelVert tc u → ValidSkelVert tc v →
      evalSkelVert P τ k_ray η_ray R tc u = evalSkelVert P τ k_ray η_ray R tc v → u = v) ∧
    (∀ k₁ k₂ : Fin (skelEdgeIDs tc).length,
      let e₁ := (skelEdgeIDs tc)[k₁.val]'k₁.isLt
      let e₂ := (skelEdgeIDs tc)[k₂.val]'k₂.isLt
      let ev := evalSkelVert P τ k_ray η_ray R tc
      ∀ p ∈ openSegment ℝ (ev e₁.1) (ev e₁.2),
        p ∉ ({ev e₂.1, ev e₂.2} : Set (ℝ × ℝ)) ∧
        (p ∈ openSegment ℝ (ev e₂.1) (ev e₂.2) → k₁ = k₂)) ∧
    ArcParamSpec P τ k_ray η_ray R tc ∧
    (∀ f : Fin 14, IsSimplePoly2D (singleFacePoly2D P τ k_ray η_ray R tc f)) :=
by
  
  have hUnit :
      (∀ (t : ℝ) (q : ℤ),
        plCurve P.vertices (t + (q : ℝ) * (P.vertices.length : ℝ)) = plCurve P.vertices t) ∧
      (∀ t : ℝ, plCurve P.vertices t ∈ plCurve P.vertices '' Set.Ico (0 : ℝ) (P.vertices.length : ℝ)) ∧
      (∀ t₀ : ℝ,
        plCurve P.vertices '' Set.Icc t₀ (t₀ + (P.vertices.length : ℝ)) =
          plCurve P.vertices '' Set.Ico (0 : ℝ) (P.vertices.length : ℝ)) ∧
      (∀ m : ℤ, ∃ (i₀ i₁ : Fin P.vertices.length),
        i₀.val = (m % (P.vertices.length : ℤ)).toNat ∧
        i₁.val = (i₀.val + 1) % P.vertices.length ∧
        ∀ t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
          plCurve P.vertices t = (1 - (t - (m : ℝ))) • (P.vertices[i₀.val]'i₀.isLt) +
            (t - (m : ℝ)) • (P.vertices[i₁.val]'i₁.isLt)) ∧
      (∀ (m : ℤ) (s₀ s₁ : ℝ),
        (m : ℝ) ≤ s₀ → s₀ < s₁ → s₁ ≤ (m : ℝ) + 1 →
        plCurve P.vertices '' Set.Icc s₀ s₁ =
          segment ℝ (plCurve P.vertices s₀) (plCurve P.vertices s₁) ∧
        (projXY ∘ plCurve P.vertices) '' Set.Icc s₀ s₁ =
          segment ℝ (projXY (plCurve P.vertices s₀)) (projXY (plCurve P.vertices s₁)) ∧
        (projXY ∘ plCurve P.vertices) '' Set.Ioo s₀ s₁ =
          openSegment ℝ (projXY (plCurve P.vertices s₀)) (projXY (plCurve P.vertices s₁))) := by
    have hV : 3 ≤ P.vertices.length := P.three_le
    have hN_pos : 0 < P.vertices.length := by omega
    have hN_ne : P.vertices.length ≠ 0 := by omega
    have hNZ_pos : (0 : ℤ) < (P.vertices.length : ℤ) := by exact_mod_cast hN_pos
    have hNZ_ne : (P.vertices.length : ℤ) ≠ 0 := by omega
    have hNR_pos : (0 : ℝ) < (P.vertices.length : ℝ) := by exact_mod_cast hN_pos
    have hNR_ne : (P.vertices.length : ℝ) ≠ 0 := ne_of_gt hNR_pos
    have h_per : ∀ (t : ℝ) (q : ℤ),
        plCurve P.vertices (t + (q : ℝ) * (P.vertices.length : ℝ)) = plCurve P.vertices t := by
      intro t q
      have hdiv : (t + (q : ℝ) * (P.vertices.length : ℝ)) / (P.vertices.length : ℝ) =
          t / (P.vertices.length : ℝ) + (q : ℝ) := by
        rw [add_div, mul_div_cancel_right₀ _ hNR_ne]
      have hfl : Int.floor ((t + (q : ℝ) * (P.vertices.length : ℝ)) / (P.vertices.length : ℝ)) =
          Int.floor (t / (P.vertices.length : ℝ)) + q := by
        rw [hdiv, Int.floor_add_intCast]
      have hs : (t + (q : ℝ) * (P.vertices.length : ℝ)) -
          (P.vertices.length : ℝ) *
            (Int.floor ((t + (q : ℝ) * (P.vertices.length : ℝ)) / (P.vertices.length : ℝ)) : ℝ) =
          t - (P.vertices.length : ℝ) * (Int.floor (t / (P.vertices.length : ℝ)) : ℝ) := by
        rw [hfl, Int.cast_add]
        ring
      simp only [plCurve, hN_ne, ↓reduceDIte, hs]
    have h_ico : ∀ t : ℝ,
        plCurve P.vertices t ∈ plCurve P.vertices '' Set.Ico (0 : ℝ) (P.vertices.length : ℝ) := by
      intro t
      let q : ℤ := Int.floor (t / (P.vertices.length : ℝ))
      let s : ℝ := t - (P.vertices.length : ℝ) * (q : ℝ)
      have hq_le : (q : ℝ) * (P.vertices.length : ℝ) ≤ t :=
        (le_div_iff₀ hNR_pos).mp (Int.floor_le (t / (P.vertices.length : ℝ)))
      have hq_lt : t < ((q : ℝ) + 1) * (P.vertices.length : ℝ) :=
        (div_lt_iff₀ hNR_pos).mp (Int.lt_floor_add_one (t / (P.vertices.length : ℝ)))
      have hs0 : 0 ≤ s := by dsimp only [s]; linarith
      have hsN : s < (P.vertices.length : ℝ) := by dsimp only [s]; linarith
      refine ⟨s, ⟨hs0, hsN⟩, ?_⟩
      have ht_eq : t = s + (q : ℝ) * (P.vertices.length : ℝ) := by dsimp only [s]; ring
      rw [ht_eq, h_per s q]
    have h_icc_shift : ∀ t₀ : ℝ,
        plCurve P.vertices '' Set.Icc t₀ (t₀ + (P.vertices.length : ℝ)) =
          plCurve P.vertices '' Set.Ico (0 : ℝ) (P.vertices.length : ℝ) := by
      intro t₀
      ext y
      constructor
      · rintro ⟨t, _, rfl⟩
        exact h_ico t
      · rintro ⟨u, ⟨hu0, huN⟩, rfl⟩
        let q : ℤ := Int.floor ((t₀ - u) / (P.vertices.length : ℝ)) + 1
        let t : ℝ := u + (q : ℝ) * (P.vertices.length : ℝ)
        have h1 : t₀ - u < (q : ℝ) * (P.vertices.length : ℝ) := by
          have := (div_lt_iff₀ hNR_pos).mp (Int.lt_floor_add_one ((t₀ - u) / (P.vertices.length : ℝ)))
          dsimp only [q]
          push_cast
          linarith
        have h2 : ((q : ℝ) - 1) * (P.vertices.length : ℝ) ≤ t₀ - u := by
          have := (le_div_iff₀ hNR_pos).mp (Int.floor_le ((t₀ - u) / (P.vertices.length : ℝ)))
          dsimp only [q]
          push_cast
          linarith
        refine ⟨t, ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩, ?_⟩
        exact h_per u q
    have h_fund_cell : ∀ (r : ℕ) (hr : r < P.vertices.length) (u : ℝ),
        0 ≤ u → u < 1 →
        plCurve P.vertices ((r : ℝ) + u) =
          (1 - u) • (P.vertices[r]'hr) +
            u • (P.vertices[(r + 1) % P.vertices.length]'(Nat.mod_lt _ hN_pos)) := by
      intro r hr u hu0 hu1
      have hr1 : (r : ℝ) + 1 ≤ (P.vertices.length : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hr)
      have hru0 : 0 ≤ (r : ℝ) + u := by positivity
      have hruN : (r : ℝ) + u < (P.vertices.length : ℝ) := by linarith
      have hfl_div : Int.floor (((r : ℝ) + u) / (P.vertices.length : ℝ)) = 0 := by
        rw [Int.floor_eq_iff]
        exact ⟨by simpa using div_nonneg hru0 (le_of_lt hNR_pos),
               by simpa using (div_lt_one hNR_pos).mpr hruN⟩
      have hfl_u : Int.floor u = 0 := by
        rw [Int.floor_eq_iff]
        exact ⟨by simpa using hu0, by simpa using hu1⟩
      have hfl_s' : Int.floor ((r : ℝ) + u) = (r : ℤ) := by
        have : (r : ℝ) + u = ((r : ℤ) : ℝ) + u := by push_cast; rfl
        rw [this, Int.floor_intCast_add, hfl_u, add_zero]
      simp only [plCurve, hN_ne, ↓reduceDIte, hfl_div, Int.cast_zero, mul_zero, sub_zero,
        hfl_s', Int.toNat_natCast, Nat.mod_eq_of_lt hr, add_sub_cancel_left]
    have h_int_lookup : ∀ (n : ℤ) (hrn : (n % (P.vertices.length : ℤ)).toNat < P.vertices.length),
        plCurve P.vertices (n : ℝ) = P.vertices[(n % (P.vertices.length : ℤ)).toNat]'hrn := by
      intro n hrn_lt
      let rn := (n % (P.vertices.length : ℤ)).toNat
      have h1 := Int.emod_nonneg n hNZ_ne
      have hrn_cast : (rn : ℤ) = n % (P.vertices.length : ℤ) := Int.toNat_of_nonneg h1
      have hn_decomp : (n : ℝ) =
          ((rn : ℝ) + 0) + ((n / (P.vertices.length : ℤ) : ℤ) : ℝ) * (P.vertices.length : ℝ) := by
        have hz : n = (rn : ℤ) + (P.vertices.length : ℤ) * (n / (P.vertices.length : ℤ)) := by
          rw [hrn_cast, Int.emod_add_mul_ediv]
        calc (n : ℝ) = (((rn : ℤ) + (P.vertices.length : ℤ) * (n / (P.vertices.length : ℤ)) : ℤ) : ℝ) := by
              rw [← hz]
          _ = ((rn : ℝ) + 0) + ((n / (P.vertices.length : ℤ) : ℤ) : ℝ) * (P.vertices.length : ℝ) := by
              push_cast; ring
      rw [hn_decomp, h_per ((rn : ℝ) + 0) (n / (P.vertices.length : ℤ)),
          h_fund_cell rn hrn_lt 0 (le_refl 0) zero_lt_one]
      simp only [sub_zero, one_smul, zero_smul, add_zero]
      rfl
    have h_unit : ∀ m : ℤ, ∃ (i₀ i₁ : Fin P.vertices.length),
        i₀.val = (m % (P.vertices.length : ℤ)).toNat ∧
        i₁.val = (i₀.val + 1) % P.vertices.length ∧
        ∀ t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
          plCurve P.vertices t = (1 - (t - (m : ℝ))) • (P.vertices[i₀.val]'i₀.isLt) +
            (t - (m : ℝ)) • (P.vertices[i₁.val]'i₁.isLt) := by
      intro m
      have hm_nn := Int.emod_nonneg m hNZ_ne
      have hm_lt := Int.emod_lt_of_pos m hNZ_pos
      let r0 : ℕ := (m % (P.vertices.length : ℤ)).toNat
      have hr0_lt : r0 < P.vertices.length := by omega
      have hr0_cast : (r0 : ℤ) = m % (P.vertices.length : ℤ) := Int.toNat_of_nonneg hm_nn
      let i₀ : Fin P.vertices.length := ⟨r0, hr0_lt⟩
      let i₁ : Fin P.vertices.length := ⟨(r0 + 1) % P.vertices.length, Nat.mod_lt _ hN_pos⟩
      refine ⟨i₀, i₁, rfl, rfl, ?_⟩
      intro t ⟨htm, ht1⟩
      rcases lt_or_eq_of_le ht1 with ht_lt | rfl
      · let u : ℝ := t - (m : ℝ)
        have hu0 : 0 ≤ u := by dsimp only [u]; linarith
        have hu1 : u < 1 := by dsimp only [u]; linarith
        have ht_decomp : t =
            ((r0 : ℝ) + u) + ((m / (P.vertices.length : ℤ) : ℤ) : ℝ) * (P.vertices.length : ℝ) := by
          have hz : m = (r0 : ℤ) + (P.vertices.length : ℤ) * (m / (P.vertices.length : ℤ)) := by
            rw [hr0_cast, Int.emod_add_mul_ediv]
          have hmR : (m : ℝ) =
              (r0 : ℝ) + ((m / (P.vertices.length : ℤ) : ℤ) : ℝ) * (P.vertices.length : ℝ) := by
            calc (m : ℝ) = (((r0 : ℤ) + (P.vertices.length : ℤ) * (m / (P.vertices.length : ℤ)) : ℤ) : ℝ) := by
                  rw [← hz]
              _ = (r0 : ℝ) + ((m / (P.vertices.length : ℤ) : ℤ) : ℝ) * (P.vertices.length : ℝ) := by
                  push_cast; ring
          dsimp only [u]
          linarith
        have h_lhs : plCurve P.vertices t =
            (1 - u) • (P.vertices[r0]'hr0_lt) +
              u • (P.vertices[(r0 + 1) % P.vertices.length]'(Nat.mod_lt _ hN_pos)) := by
          rw [ht_decomp, h_per ((r0 : ℝ) + u) (m / (P.vertices.length : ℤ)),
              h_fund_cell r0 hr0_lt u hu0 hu1]
        exact h_lhs
      · have hm1_cast : (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) := by push_cast; ring
        have hm1_lt : ((m + 1) % (P.vertices.length : ℤ)).toNat < P.vertices.length := by
          have h1 := Int.emod_nonneg (m + 1) hNZ_ne
          have h2 := Int.emod_lt_of_pos (m + 1) hNZ_pos
          omega
        have h_lhs : plCurve P.vertices ((m : ℝ) + 1) =
            P.vertices[((m + 1) % (P.vertices.length : ℤ)).toNat]'hm1_lt := by
          rw [hm1_cast]
          exact h_int_lookup (m + 1) hm1_lt
        have hmod_succ : ((m + 1) % (P.vertices.length : ℤ)).toNat = (r0 + 1) % P.vertices.length := by
          have hz : m = (r0 : ℤ) + (m / (P.vertices.length : ℤ)) * (P.vertices.length : ℤ) := by
            have := Int.emod_add_mul_ediv m (P.vertices.length : ℤ)
            linarith [hr0_cast]
          rcases lt_or_eq_of_le (show r0 + 1 ≤ P.vertices.length by omega) with hlt | heq
          · have hm1 : m + 1 =
                ((r0 + 1 : ℕ) : ℤ) + (m / (P.vertices.length : ℤ)) * (P.vertices.length : ℤ) := by
              push_cast; linarith
            have hrem : (m + 1) % (P.vertices.length : ℤ) = ((r0 + 1 : ℕ) : ℤ) := by
              rw [hm1, Int.add_mul_emod_self_right,
                  Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
            rw [hrem, Int.toNat_natCast, Nat.mod_eq_of_lt hlt]
          · have hm1 : m + 1 = (m / (P.vertices.length : ℤ) + 1) * (P.vertices.length : ℤ) := by
              have hr0N : (r0 : ℤ) + 1 = (P.vertices.length : ℤ) := by exact_mod_cast heq
              linarith
            have hrem : (m + 1) % (P.vertices.length : ℤ) = 0 := by
              rw [hm1, Int.mul_emod_left]
            rw [hrem, heq, Nat.mod_self]
            rfl
        have h_rhs : (1 - (((m : ℝ) + 1) - (m : ℝ))) • (P.vertices[i₀.val]'i₀.isLt) +
            (((m : ℝ) + 1) - (m : ℝ)) • (P.vertices[i₁.val]'i₁.isLt) = P.vertices[i₁.val]'i₁.isLt := by
          have hsub : ((m : ℝ) + 1) - (m : ℝ) = 1 := by ring
          rw [hsub, sub_self, zero_smul, one_smul, zero_add]
        rw [h_lhs, h_rhs]
        congr 1
    have h_seg : ∀ (m : ℤ) (s₀ s₁ : ℝ),
        (m : ℝ) ≤ s₀ → s₀ < s₁ → s₁ ≤ (m : ℝ) + 1 →
        plCurve P.vertices '' Set.Icc s₀ s₁ =
          segment ℝ (plCurve P.vertices s₀) (plCurve P.vertices s₁) ∧
        (projXY ∘ plCurve P.vertices) '' Set.Icc s₀ s₁ =
          segment ℝ (projXY (plCurve P.vertices s₀)) (projXY (plCurve P.vertices s₁)) ∧
        (projXY ∘ plCurve P.vertices) '' Set.Ioo s₀ s₁ =
          openSegment ℝ (projXY (plCurve P.vertices s₀)) (projXY (plCurve P.vertices s₁)) := by
      intro m s₀ s₁ hs0 hlt hs1
      obtain ⟨i₀, i₁, _, _, hcell⟩ := h_unit m
      let A := P.vertices[i₀.val]'i₀.isLt
      let B := P.vertices[i₁.val]'i₁.isLt
      have hs0_eq : plCurve P.vertices s₀ = (1 - (s₀ - (m : ℝ))) • A + (s₀ - (m : ℝ)) • B :=
        hcell s₀ ⟨hs0, le_trans (le_of_lt hlt) hs1⟩
      have hs1_eq : plCurve P.vertices s₁ = (1 - (s₁ - (m : ℝ))) • A + (s₁ - (m : ℝ)) • B :=
        hcell s₁ ⟨le_trans hs0 (le_of_lt hlt), hs1⟩
      let g : ℝ → ℝ := fun θ => (1 - θ) * s₀ + θ * s₁
      have hg_aff : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          plCurve P.vertices (g θ) = (1 - θ) • plCurve P.vertices s₀ + θ • plCurve P.vertices s₁ := by
        intro θ ⟨hθ0, hθ1⟩
        have hg_mem : g θ ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := by
          dsimp only [g]
          constructor <;> nlinarith
        rw [hcell (g θ) hg_mem, hs0_eq, hs1_eq]
        simp only [g, smul_add]
        ext idx
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hproj_lin : ∀ (a b : ℝ) (X Y : R3),
          projXY (a • X + b • Y) = a • projXY X + b • projXY Y := by
        intro a b X Y
        ext <;> simp [projXY]
      have hg_icc : g '' Set.Icc (0 : ℝ) 1 = Set.Icc s₀ s₁ := by
        ext t
        constructor
        · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
          dsimp only [g]
          exact ⟨by nlinarith, by nlinarith⟩
        · rintro ⟨ht0, ht1⟩
          have hdiff : 0 < s₁ - s₀ := sub_pos.mpr hlt
          refine ⟨(t - s₀) / (s₁ - s₀), ⟨div_nonneg (sub_nonneg.mpr ht0) (le_of_lt hdiff),
            (div_le_one hdiff).mpr (sub_le_sub_right ht1 s₀)⟩, ?_⟩
          dsimp only [g]
          field_simp [ne_of_gt hdiff]
          ring
      have hg_ioo : g '' Set.Ioo (0 : ℝ) 1 = Set.Ioo s₀ s₁ := by
        ext t
        constructor
        · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
          dsimp only [g]
          exact ⟨by nlinarith, by nlinarith⟩
        · rintro ⟨ht0, ht1⟩
          have hdiff : 0 < s₁ - s₀ := sub_pos.mpr hlt
          refine ⟨(t - s₀) / (s₁ - s₀), ⟨div_pos (sub_pos.mpr ht0) hdiff,
            (div_lt_one hdiff).mpr (sub_lt_sub_right ht1 s₀)⟩, ?_⟩
          dsimp only [g]
          field_simp [ne_of_gt hdiff]
          ring
      refine ⟨?_, ?_, ?_⟩
      · rw [← hg_icc, ← Set.image_comp, segment_eq_image]
        apply Set.image_congr
        intro θ hθ
        exact hg_aff θ hθ
      · rw [← hg_icc, ← Set.image_comp, segment_eq_image]
        apply Set.image_congr
        intro θ hθ
        dsimp only [Function.comp_apply]
        rw [hg_aff θ hθ, hproj_lin]
      · rw [← hg_ioo, ← Set.image_comp, openSegment_eq_image]
        apply Set.image_congr
        intro θ hθ
        dsimp only [Function.comp_apply]
        rw [hg_aff θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩, hproj_lin]
    exact ⟨h_per, h_ico, h_icc_shift, h_unit, h_seg⟩
  
  have hS2 :
      ArcParamSpec P τ k_ray η_ray R tc ∧
      (P.image = ⋃ e ∈ singleKnotEdges3D P τ k_ray η_ray tc, segment ℝ e.1 e.2) ∧
      (singleKnotEdges3D P τ k_ray η_ray tc).length = (allKnotSegZPairs tc).length ∧
      (singleKnotEdges3D P τ k_ray η_ray tc).length = (skelKnotEdgeIDs tc).length ∧
      (∀ (idx : ℕ)
        (h1 : idx < (singleKnotEdges3D P τ k_ray η_ray tc).length)
        (h2 : idx < (allKnotSegZPairs tc).length)
        (h3 : idx < (skelKnotEdgeIDs tc).length),
        let e3 := (singleKnotEdges3D P τ k_ray η_ray tc)[idx]'h1
        let zp := (allKnotSegZPairs tc)[idx]'h2
        let uv := (skelKnotEdgeIDs tc)[idx]'h3
        projZ e3.1 = zp.1 ∧
        projZ e3.2 = zp.2 ∧
        projXY e3.1 = evalSkelVert P τ k_ray η_ray R tc uv.1 ∧
        projXY e3.2 = evalSkelVert P τ k_ray η_ray R tc uv.2) := by
    obtain ⟨_, hN100, hProj, hFloorGap, hProjZ, hTau1, hTau2, hEtaPos, hPbot, hPtop, _⟩ := hNorm
    obtain ⟨_, _, _, _, hTauMono, hTauPer, hTauNotInt, _, _, hCrProp⟩ := hProj
    obtain ⟨⟨hTc11Pos, hTc12Pos, hTc2Pos⟩, hValidA2_1, hValidA2_2, hValidStd⟩ := hValidTc
    have hN_pos : 0 < P.vertices.length := by omega
    have hNZ_pos : (0 : ℤ) < (P.vertices.length : ℤ) := by exact_mod_cast hN_pos
    have hNZ_ne : (P.vertices.length : ℤ) ≠ 0 := by omega
    have hRewIdx : ∀ {α : Type} {L₁ L₂ : List α} (heq : L₁ = L₂) (k : ℕ) (h1 : k < L₁.length),
        L₁[k]'h1 = L₂[k]'(heq ▸ h1) := by
      rintro _ _ _ rfl _ _; rfl
    have hBiUnionMap : ∀ {α β γ : Type} (L : List α) (f : α → β) (S : β → Set γ),
        (⋃ q ∈ L.map f, S q) = ⋃ x ∈ L, S (f x) := by
      intro α β γ L f S
      ext z
      simp only [Set.mem_iUnion, List.mem_map, exists_prop]
      constructor
      · rintro ⟨q, ⟨x, hx, rfl⟩, hz⟩; exact ⟨x, hx, hz⟩
      · rintro ⟨x, hx, hz⟩; exact ⟨f x, ⟨x, hx, rfl⟩, hz⟩
    have hBiUnionCongr : ∀ {α β : Type} {L : List α} {S T : α → Set β},
        (∀ x ∈ L, S x = T x) → (⋃ x ∈ L, S x) = (⋃ x ∈ L, T x) := by
      intro α β L S T h
      apply Set.iUnion_congr
      intro x
      apply Set.iUnion_congr
      intro hx
      exact h x hx
    have hChainCons2 : ∀ {α : Type} (x y : α) (zs : List α),
        chainAdjPairs (x :: y :: zs) = (x, y) :: chainAdjPairs (y :: zs) := by
      intro α x y zs
      simp only [chainAdjPairs, List.length_cons, Nat.add_sub_cancel]
      rw [List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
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
              simp only [List.map_cons]
              rw [hChainCons2, hChainCons2, List.map_cons]
              congr 1
    have hChainMem : ∀ {α : Type} (L : List α) (p : α × α),
        p ∈ chainAdjPairs L ↔
          ∃ (i : ℕ) (hi1 : i + 1 < L.length), p = (L[i]'(Nat.lt_of_succ_lt hi1), L[i + 1]'hi1) := by
      intro α L p
      constructor
      · intro hp
        rcases List.mem_filterMap.mp hp with ⟨i, hi_mem, hopt⟩
        have hi_lt : i < L.length - 1 := List.mem_range.mp hi_mem
        have hi1 : i + 1 < L.length := by omega
        have hi0 : i < L.length := by omega
        rw [List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hi1] at hopt
        injection hopt with hp_eq
        exact ⟨i, hi1, hp_eq.symm⟩
      · rintro ⟨i, hi1, rfl⟩
        have hi0 : i < L.length := Nat.lt_of_succ_lt hi1
        refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩
        rw [List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hi1]
    have hChainIcc : ∀ (L : List ℝ) (h2 : 2 ≤ L.length),
        (∀ (i : ℕ) (hi1 : i + 1 < L.length), L[i]'(Nat.lt_of_succ_lt hi1) ≤ L[i + 1]'hi1) →
        L[0]'(by omega) ≤ L[L.length - 1]'(by omega) ∧
          (⋃ p ∈ chainAdjPairs L, Set.Icc p.1 p.2) =
            Set.Icc (L[0]'(by omega)) (L[L.length - 1]'(by omega)) := by
      intro L
      induction L with
      | nil => intro h2; simp at h2
      | cons x xs ih =>
          cases xs with
          | nil => intro h2; simp at h2
          | cons y zs =>
              cases zs with
              | nil =>
                  intro _ hmono
                  have hxy : x ≤ y := hmono 0 (by simp)
                  refine ⟨hxy, ?_⟩
                  rw [hChainCons2]
                  have hnil : chainAdjPairs [y] = [] := rfl
                  rw [hnil]
                  simp
              | cons z ws =>
                  intro _ hmono
                  have hxy : x ≤ y := hmono 0 (by simp)
                  have hmono_tail : ∀ (i : ℕ) (hi1 : i + 1 < (y :: z :: ws).length),
                      (y :: z :: ws)[i]'(Nat.lt_of_succ_lt hi1) ≤ (y :: z :: ws)[i + 1]'hi1 := by
                    intro i hi1
                    exact hmono (i + 1) (Nat.succ_lt_succ hi1)
                  obtain ⟨hy_last, hunion_tail⟩ := ih (by simp) hmono_tail
                  refine ⟨le_trans hxy hy_last, ?_⟩
                  have hbi_cons : (⋃ p ∈ (x, y) :: chainAdjPairs (y :: z :: ws), Set.Icc p.1 p.2) =
                      Set.Icc x y ∪ ⋃ p ∈ chainAdjPairs (y :: z :: ws), Set.Icc p.1 p.2 := by
                    ext u; simp
                  rw [hChainCons2, hbi_cons, hunion_tail]
                  have hlast_eq : (x :: y :: z :: ws)[(x :: y :: z :: ws).length - 1]'(by simp) =
                      (y :: z :: ws)[(y :: z :: ws).length - 1]'(by simp) := rfl
                  rw [hlast_eq]
                  exact Set.Icc_union_Icc_eq_Icc hxy hy_last
    have hChainRep : ∀ n : ℕ,
        chainAdjPairs (List.replicate (n + 1) (0 : ℝ)) = List.replicate n ((0 : ℝ), (0 : ℝ)) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          have hcons : List.replicate (n + 2) (0 : ℝ) =
              (0 : ℝ) :: (0 : ℝ) :: List.replicate n (0 : ℝ) := by simp [List.replicate_succ]
          rw [hcons, hChainCons2]
          have htail : (0 : ℝ) :: List.replicate n (0 : ℝ) = List.replicate (n + 1) (0 : ℝ) := by
            simp [List.replicate_succ]
          rw [htail, ih]
          simp [List.replicate_succ]
    have hChainRepSuf : ∀ n : ℕ,
        chainAdjPairs (List.replicate (n + 1) (0 : ℝ) ++ [(1 : ℝ), 1]) =
          List.replicate n ((0 : ℝ), (0 : ℝ)) ++ [((0 : ℝ), (1 : ℝ)), (1, 1)] := by
      intro n
      induction n with
      | zero =>
          change chainAdjPairs [(0 : ℝ), 1, 1] = [((0 : ℝ), (1 : ℝ)), (1, 1)]
          rw [hChainCons2, hChainCons2]
          rfl
      | succ n ih =>
          have hcons : List.replicate (n + 2) (0 : ℝ) ++ [(1 : ℝ), 1] =
              (0 : ℝ) :: (0 : ℝ) :: (List.replicate n (0 : ℝ) ++ [(1 : ℝ), 1]) := by
            simp [List.replicate_succ]
          rw [hcons, hChainCons2]
          have htail : (0 : ℝ) :: (List.replicate n (0 : ℝ) ++ [(1 : ℝ), 1]) =
              List.replicate (n + 1) (0 : ℝ) ++ [(1 : ℝ), 1] := by
            simp [List.replicate_succ]
          rw [htail, ih, List.replicate_succ, List.cons_append]
    have hChainZPattern : ∀ (b1 b2 : Bool) (n : ℕ), 1 ≤ n →
        chainAdjPairs ((if b1 then [(1 : ℝ), 1] else []) ++
          List.replicate (n + 1) (0 : ℝ) ++ (if b2 then [(1 : ℝ), 1] else [])) =
          (if b1 then [((1 : ℝ), (1 : ℝ)), (1, 0)] else []) ++
            List.replicate n ((0 : ℝ), (0 : ℝ)) ++
            (if b2 then [((0 : ℝ), (1 : ℝ)), (1, 1)] else []) := by
      intro b1 b2 n _
      cases b1 <;> cases b2
      · simpa using hChainRep n
      · simpa using hChainRepSuf n
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
        rw [List.replicate_succ]
        change chainAdjPairs ((1 : ℝ) :: 1 :: 0 :: List.replicate n 0) =
          ((1 : ℝ), (1 : ℝ)) :: (1, 0) :: List.replicate n (0, 0)
        rw [hChainCons2, hChainCons2, ← List.replicate_succ, hChainRep n]
      · simp only [↓reduceIte, List.append_assoc]
        rw [List.replicate_succ]
        change chainAdjPairs ((1 : ℝ) :: 1 :: 0 :: (List.replicate n 0 ++ [1, 1])) =
          ((1 : ℝ), (1 : ℝ)) :: (1, 0) :: (List.replicate n (0, 0) ++ [(0, 1), (1, 1)])
        rw [hChainCons2, hChainCons2]
        have htail : (0 : ℝ) :: (List.replicate n (0 : ℝ) ++ [(1 : ℝ), 1]) =
            List.replicate (n + 1) (0 : ℝ) ++ [(1 : ℝ), 1] := by
          simp [List.replicate_succ]
        rw [htail, hChainRepSuf n]
    have hQaQb :
        let qab := arc2ParamQaQb P k_ray η_ray
        (k_ray : ℝ) < qab.1 ∧ qab.1 < qab.2 ∧ qab.2 < (k_ray : ℝ) + 1 := by
      dsimp only [arc2ParamQaQb]
      set p_top := projXY (plCurve P.vertices (k_ray : ℝ))
      set p_bot := projXY (plCurve P.vertices ((k_ray : ℝ) + 1))
      have hΔy : 0 < p_top.2 - p_bot.2 := by linarith
      have hαa_pos : 0 < (p_top.2 - η_ray / 2) / (p_top.2 - p_bot.2) :=
        div_pos (by linarith) hΔy
      have hα_diff : (p_top.2 + η_ray / 2) / (p_top.2 - p_bot.2) -
          (p_top.2 - η_ray / 2) / (p_top.2 - p_bot.2) = η_ray / (p_top.2 - p_bot.2) := by ring
      have hα_pos_diff : 0 < η_ray / (p_top.2 - p_bot.2) := div_pos hEtaPos hΔy
      have hαb_lt1 : (p_top.2 + η_ray / 2) / (p_top.2 - p_bot.2) < 1 :=
        (div_lt_one hΔy).mpr (by linarith)
      exact ⟨by linarith, by linarith, by linarith⟩
    have hSubdiv : ∀ (cnt targ : ℕ) (f₀ : ℤ) (s_lo s_hi : ℝ),
        1 ≤ cnt → cnt + 1 ≤ targ →
        ((f₀ - 1 : ℤ) : ℝ) ≤ s_lo → s_lo < (f₀ : ℝ) →
        ((f₀ + (cnt : ℤ) - 1 : ℤ) : ℝ) < s_hi → s_hi ≤ ((f₀ + (cnt : ℤ) : ℤ) : ℝ) →
        let L := subdivHeadParams
          ([s_lo] ++ List.ofFn (fun j : Fin cnt => ((f₀ + (j.val : ℤ) : ℤ) : ℝ)) ++ [s_hi]) targ
        L.length = targ + 1 ∧
        (∀ h0 : 0 < L.length, L[0]'h0 = s_lo) ∧
        (∀ hlast : targ < L.length, L[targ]'hlast = s_hi) ∧
        (∀ (i : ℕ) (hi1 : i + 1 < L.length),
          L[i]'(Nat.lt_of_succ_lt hi1) < L[i + 1]'hi1 ∧
          ∃ m : ℤ, f₀ - 1 ≤ m ∧ m ≤ f₀ + (cnt : ℤ) - 1 ∧
            (m : ℝ) ≤ L[i]'(Nat.lt_of_succ_lt hi1) ∧ L[i + 1]'hi1 ≤ (m : ℝ) + 1) := by
      intro cnt targ f₀ s_lo s_hi hcnt htarg hlo1 hlo2 hhi1 hhi2
      dsimp only
      set ints := List.ofFn (fun j : Fin cnt => ((f₀ + (j.val : ℤ) : ℤ) : ℝ))
      have hints_len : ints.length = cnt := List.length_ofFn
      let d := targ - (cnt + 1)
      set headPart := List.ofFn (fun j : Fin (d + 1) =>
        s_lo + ((j.val : ℝ) / ((d + 1 : ℕ) : ℝ)) * ((f₀ : ℝ) - s_lo))
      have hhead_len : headPart.length = d + 1 := List.length_ofFn
      have hL_eq : subdivHeadParams ([s_lo] ++ ints ++ [s_hi]) targ =
          headPart ++ (ints ++ [s_hi]) := by
        cases h_ints : ints with
        | nil =>
            exfalso
            rw [h_ints] at hints_len
            simp at hints_len
            omega
        | cons x₁ xs =>
            have hx1 : x₁ = (f₀ : ℝ) := by
              have h0 : (x₁ :: xs)[0]'(by simp) = ints[0]'(by omega) := by simp [h_ints]
              simpa [ints] using h0
            have hxs_len : xs.length = cnt - 1 := by
              rw [h_ints] at hints_len
              simp at hints_len
              omega
            have hcur : (xs ++ [s_hi]).length + 1 = cnt + 1 := by
              simp [hxs_len]; omega
            change subdivHeadParams (s_lo :: x₁ :: (xs ++ [s_hi])) targ =
              headPart ++ ((x₁ :: xs) ++ [s_hi])
            simp only [subdivHeadParams, hcur, hx1]
            rfl
      rw [hL_eq]
      have htot_len : (headPart ++ (ints ++ [s_hi])).length = targ + 1 := by
        simp [hhead_len, hints_len]; omega
      have hGetHead : ∀ (k : ℕ) (hk : k < d + 1) (hkL : k < (headPart ++ (ints ++ [s_hi])).length),
          (headPart ++ (ints ++ [s_hi]))[k]'hkL =
            s_lo + ((k : ℝ) / ((d + 1 : ℕ) : ℝ)) * ((f₀ : ℝ) - s_lo) := by
        intro k hk hkL
        rw [List.getElem_append_left (by rw [hhead_len]; exact hk)]
        simp only [headPart, List.getElem_ofFn]
      have hGetInt : ∀ (k : ℕ) (hk1 : d + 1 ≤ k) (hk2 : k < d + 1 + cnt)
          (hkL : k < (headPart ++ (ints ++ [s_hi])).length),
          (headPart ++ (ints ++ [s_hi]))[k]'hkL = ((f₀ + ((k - (d + 1) : ℕ) : ℤ) : ℤ) : ℝ) := by
        intro k hk1 hk2 hkL
        rw [List.getElem_append_right (by rw [hhead_len]; exact hk1)]
        have hsub_lt : k - headPart.length < ints.length := by rw [hhead_len, hints_len]; omega
        rw [List.getElem_append_left hsub_lt]
        simp only [ints, hhead_len, List.getElem_ofFn]
      have hGetLast : ∀ (hkL : targ < (headPart ++ (ints ++ [s_hi])).length),
          (headPart ++ (ints ++ [s_hi]))[targ]'hkL = s_hi := by
        intro hkL
        rw [List.getElem_append_right (by rw [hhead_len]; omega)]
        rw [List.getElem_append_right (by rw [hhead_len, hints_len]; omega)]
        have hidx0 : targ - headPart.length - ints.length = 0 := by rw [hhead_len, hints_len]; omega
        simp [hidx0]
      refine ⟨htot_len, ?_, hGetLast, ?_⟩
      · intro h0
        rw [hGetHead 0 (by omega) h0]
        simp
      · intro i hi1
        have hi_lt_targ : i < targ := by omega
        have hi0 : i < (headPart ++ (ints ++ [s_hi])).length := Nat.lt_of_succ_lt hi1
        by_cases hi_head : i < d + 1
        · have h_lhs := hGetHead i hi_head hi0
          have h_rhs : (headPart ++ (ints ++ [s_hi]))[i + 1]'hi1 =
              s_lo + (((i + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) * ((f₀ : ℝ) - s_lo) := by
            rcases lt_or_eq_of_le (show i + 1 ≤ d + 1 by omega) with hlt | heq
            · exact hGetHead (i + 1) hlt hi1
            · rw [hGetInt (i + 1) (by omega) (by omega) hi1]
              have hsub0 : i + 1 - (d + 1) = 0 := by omega
              have hd_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              rw [hsub0, heq, div_self hd_ne]
              push_cast
              ring
          rw [h_lhs, h_rhs]
          have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
          have hdiff_pos : 0 < ((f₀ : ℝ) - s_lo) / ((d + 1 : ℕ) : ℝ) :=
            div_pos (sub_pos.mpr hlo2) hd_pos
          have hstep_eq : (s_lo + (((i + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) * ((f₀ : ℝ) - s_lo)) -
              (s_lo + ((i : ℝ) / ((d + 1 : ℕ) : ℝ)) * ((f₀ : ℝ) - s_lo)) =
              ((f₀ : ℝ) - s_lo) / ((d + 1 : ℕ) : ℝ) := by
            push_cast; ring
          have hge_lo : s_lo ≤ s_lo + ((i : ℝ) / ((d + 1 : ℕ) : ℝ)) * ((f₀ : ℝ) - s_lo) := by
            have : 0 ≤ ((i : ℝ) / ((d + 1 : ℕ) : ℝ)) * ((f₀ : ℝ) - s_lo) :=
              mul_nonneg (div_nonneg (Nat.cast_nonneg i) (le_of_lt hd_pos)) (le_of_lt (sub_pos.mpr hlo2))
            linarith
          have hle_f0 : s_lo + (((i + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) * ((f₀ : ℝ) - s_lo) ≤ (f₀ : ℝ) := by
            have hle1 : (((i + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤ 1 :=
              (div_le_one hd_pos).mpr (by exact_mod_cast (show i + 1 ≤ d + 1 by omega))
            nlinarith [sub_pos.mpr hlo2]
          refine ⟨by linarith, f₀ - 1, by omega, by omega, ?_, ?_⟩
          · linarith
          · have : ((f₀ - 1 : ℤ) : ℝ) + 1 = (f₀ : ℝ) := by push_cast; ring
            linarith
        · by_cases hi_mid : i + 1 < d + 1 + cnt
          · rw [hGetInt i (by omega) (by omega) hi0, hGetInt (i + 1) (by omega) hi_mid hi1]
            let j := i - (d + 1)
            have hj1 : i + 1 - (d + 1) = j + 1 := by omega
            rw [hj1]
            refine ⟨by push_cast; linarith, f₀ + (j : ℤ), by omega, by omega, ?_, ?_⟩
            · push_cast; linarith
            · push_cast; linarith
          · have hi_eq : i = d + cnt := by omega
            have hi1_eq : i + 1 = targ := by omega
            rw [hGetInt i (by omega) (by omega) hi0]
            have hlast_val : (headPart ++ (ints ++ [s_hi]))[i + 1]'hi1 = s_hi := by
              have : (headPart ++ (ints ++ [s_hi]))[i + 1]'hi1 =
                  (headPart ++ (ints ++ [s_hi]))[targ]'(hi1_eq ▸ hi1) := by
                simp only [hi1_eq]
              rw [this, hGetLast]
            rw [hlast_val]
            have hsub_cnt : i - (d + 1) = cnt - 1 := by omega
            rw [hsub_cnt]
            have hcast_eq : ((f₀ + ((cnt - 1 : ℕ) : ℤ) : ℤ) : ℝ) = ((f₀ + (cnt : ℤ) - 1 : ℤ) : ℝ) := by
              congr 1; omega
            rw [hcast_eq]
            refine ⟨hhi1, f₀ + (cnt : ℤ) - 1, by omega, by omega, le_refl _, ?_⟩
            have : ((f₀ + (cnt : ℤ) - 1 : ℤ) : ℝ) + 1 = ((f₀ + (cnt : ℤ) : ℤ) : ℝ) := by push_cast; ring
            linarith
    have hAppendValid : ∀ (A B : List ℝ) (lo hi : ℤ),
        1 ≤ A.length → 1 ≤ B.length →
        (∀ (i : ℕ) (hi1 : i + 1 < A.length),
          A[i]'(Nat.lt_of_succ_lt hi1) < A[i + 1]'hi1 ∧
          ∃ m : ℤ, lo ≤ m ∧ m ≤ hi ∧
            (m : ℝ) ≤ A[i]'(Nat.lt_of_succ_lt hi1) ∧ A[i + 1]'hi1 ≤ (m : ℝ) + 1) →
        (∀ (j : ℕ) (hj1 : j + 1 < B.length),
          B[j]'(Nat.lt_of_succ_lt hj1) < B[j + 1]'hj1 ∧
          ∃ m : ℤ, lo ≤ m ∧ m ≤ hi ∧
            (m : ℝ) ≤ B[j]'(Nat.lt_of_succ_lt hj1) ∧ B[j + 1]'hj1 ≤ (m : ℝ) + 1) →
        (∀ (hA : A.length - 1 < A.length) (hB : 0 < B.length),
          A[A.length - 1]'hA < B[0]'hB ∧
          ∃ m : ℤ, lo ≤ m ∧ m ≤ hi ∧ (m : ℝ) ≤ A[A.length - 1]'hA ∧ B[0]'hB ≤ (m : ℝ) + 1) →
        ∀ (k : ℕ) (hk1 : k + 1 < (A ++ B).length),
          (A ++ B)[k]'(Nat.lt_of_succ_lt hk1) < (A ++ B)[k + 1]'hk1 ∧
          ∃ m : ℤ, lo ≤ m ∧ m ≤ hi ∧
            (m : ℝ) ≤ (A ++ B)[k]'(Nat.lt_of_succ_lt hk1) ∧ (A ++ B)[k + 1]'hk1 ≤ (m : ℝ) + 1 := by
      intro A B lo hi hAlen hBlen hAprop hBprop hSeam k hk1
      have hk0 : k < (A ++ B).length := Nat.lt_of_succ_lt hk1
      by_cases hkA1 : k + 1 < A.length
      · have hkA0 : k < A.length := Nat.lt_of_succ_lt hkA1
        rw [List.getElem_append_left hkA0, List.getElem_append_left hkA1]
        exact hAprop k hkA1
      · by_cases hkA0 : k < A.length
        · have hk_eq : k = A.length - 1 := by omega
          have hk1_eq : k + 1 - A.length = 0 := by omega
          rw [List.getElem_append_left hkA0, List.getElem_append_right (by omega)]
          have h1 : A[k]'hkA0 = A[A.length - 1]'(by omega) := by simp only [hk_eq]
          have h2 : B[k + 1 - A.length]'(by simp at hk1; omega) = B[0]'(by omega) := by simp only [hk1_eq]
          rw [h1, h2]
          exact hSeam (by omega) (by omega)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hj1 : k + 1 - A.length = (k - A.length) + 1 := by omega
          have hltB : (k - A.length) + 1 < B.length := by simp at hk1; omega
          have h2 : B[k + 1 - A.length]'(by simp at hk1; omega) = B[(k - A.length) + 1]'hltB := by
            simp only [hj1]
          rw [h2]
          exact hBprop (k - A.length) hltB
    have hTauCellStrict : ∀ k : ℤ,
        (Int.floor (τ k) : ℝ) < τ k ∧ τ k < (Int.floor (τ k) : ℝ) + 1 := by
      intro k
      refine ⟨lt_of_le_of_ne (Int.floor_le (τ k)) (hTauNotInt k (Int.floor (τ k))).symm,
              Int.lt_floor_add_one (τ k)⟩
    have hArcPtsMaster : ∀ (a : ℕ), 1 ≤ a → a ≤ 22 →
        let pts := arcParamList P τ k_ray η_ray tc a
        let m₀ := Int.floor (τ ((a : ℤ) - 1))
        let m₁ := Int.floor (τ (a : ℤ))
        let M_mid := if a == 2 then tc.1.1 + 1 + tc.1.2
                     else if h : a - 1 < 22 then tc.2 ⟨a - 1, h⟩ else 1
        let lo_z0 := if arcStartIsOver a then m₀ + 2 else m₀
        let hi_z0 := if arcEndIsOver a then m₁ - 2 else m₁
        pts.length = arcTotalSegs tc a + 1 ∧
        (∀ h0 : 0 < pts.length, pts[0]'h0 = τ ((a : ℤ) - 1)) ∧
        (∀ hL : arcTotalSegs tc a < pts.length, pts[arcTotalSegs tc a]'hL = τ (a : ℤ)) ∧
        (∀ (i : ℕ) (hi1 : i + 1 < pts.length),
          pts[i]'(Nat.lt_of_succ_lt hi1) < pts[i + 1]'hi1 ∧
          ∃ m : ℤ, m₀ ≤ m ∧ m ≤ m₁ ∧
            (m : ℝ) ≤ pts[i]'(Nat.lt_of_succ_lt hi1) ∧ pts[i + 1]'hi1 ≤ (m : ℝ) + 1) ∧
        ∃ mid : List ℝ,
          mid.length = M_mid + 1 ∧
          pts = (if arcStartIsOver a then [τ ((a : ℤ) - 1), ((m₀ + 1 : ℤ) : ℝ)] else []) ++
            mid ++ (if arcEndIsOver a then [(m₁ : ℝ), τ (a : ℤ)] else []) ∧
          (∀ x ∈ mid, ∃ m : ℤ, lo_z0 ≤ m ∧ m ≤ hi_z0 ∧ x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
      intro a ha1 ha22
      dsimp only
      set t₀ := τ ((a : ℤ) - 1)
      set t₁ := τ (a : ℤ)
      set m₀ := Int.floor t₀
      set m₁ := Int.floor t₁
      obtain ⟨ht0_lo, ht0_hi⟩ := hTauCellStrict ((a : ℤ) - 1)
      obtain ⟨ht1_lo, ht1_hi⟩ := hTauCellStrict (a : ℤ)
      have hm_gap : m₀ + 8 ≤ m₁ := by
        have := hFloorGap ((a : ℤ) - 1)
        simpa [m₀, m₁, t₀, t₁] using this
      by_cases ha2 : a = 2
      · subst ha2
        have hstart2 : arcStartIsOver 2 = true := by decide
        have hend2 : arcEndIsOver 2 = false := by decide
        have ha2_beq : (2 == 2) = true := by decide
        obtain ⟨hq1_lo, hq12, hq2_hi⟩ := hQaQb
        set qab := arc2ParamQaQb P k_ray η_ray
        have ht0_eq : t₀ = τ 1 := by simp [t₀]
        have ht1_eq : t₁ = τ 2 := by simp [t₁]
        have hm0_lo' : (m₀ : ℝ) < τ 1 := ht0_eq ▸ ht0_lo
        have hm1_hi' : τ 2 < (m₁ : ℝ) + 1 := ht1_eq ▸ ht1_hi
        have hm0_kray : m₀ + 4 ≤ (k_ray : ℤ) := by
          have h2 : ((m₀ + 3 : ℤ) : ℝ) < ((k_ray : ℤ) : ℝ) := by push_cast; linarith
          have h3 : m₀ + 3 < (k_ray : ℤ) := Int.cast_lt.mp h2
          omega
        have hkray_m1 : (k_ray : ℤ) + 3 ≤ m₁ := by
          have h2 : (((k_ray : ℤ) + 3 : ℤ) : ℝ) < ((m₁ + 1 : ℤ) : ℝ) := by push_cast; linarith
          have h3 : (k_ray : ℤ) + 3 < m₁ + 1 := Int.cast_lt.mp h2
          omega
        let cntA := ((k_ray : ℤ) + 1 - (m₀ + 3)).toNat
        let cntB := (m₁ + 1 - ((k_ray : ℤ) + 1)).toNat
        have hcntA_ge : 1 ≤ cntA := by omega
        have hcntB_ge : 1 ≤ cntB := by omega
        have hcntA_cast : (cntA : ℤ) = (k_ray : ℤ) + 1 - (m₀ + 3) := Int.toNat_of_nonneg (by omega)
        have hcntB_cast : (cntB : ℤ) = m₁ + 1 - ((k_ray : ℤ) + 1) := Int.toNat_of_nonneg (by omega)
        have htargA : cntA + 1 ≤ tc.1.1 := by
          have : (baseZ0CountsArc2 τ k_ray).1 = cntA + 1 := by
            simp [baseZ0CountsArc2, cntA, m₀, ht0_eq]
          omega
        have htargB : cntB + 1 ≤ tc.1.2 := by
          have : (baseZ0CountsArc2 τ k_ray).2 = cntB + 1 := by
            simp [baseZ0CountsArc2, cntB, m₁, ht1_eq]
          omega
        obtain ⟨hLA_len, hLA_0, hLA_last, hLA_seg⟩ :=
          hSubdiv cntA tc.1.1 (m₀ + 3) ((m₀ + 2 : ℤ) : ℝ) qab.1 hcntA_ge htargA
            (by push_cast; linarith) (by push_cast; linarith)
            (by have : m₀ + 3 + (cntA : ℤ) - 1 = (k_ray : ℤ) := by omega
                rw [this]; exact_mod_cast hq1_lo)
            (by have : m₀ + 3 + (cntA : ℤ) = (k_ray : ℤ) + 1 := by omega
                rw [this]; push_cast; linarith)
        obtain ⟨hLB_len, hLB_0, hLB_last, hLB_seg⟩ :=
          hSubdiv cntB tc.1.2 ((k_ray : ℤ) + 1) qab.2 t₁ hcntB_ge htargB
            (by have : (k_ray : ℤ) + 1 - 1 = (k_ray : ℤ) := by omega
                rw [this]; exact_mod_cast (le_of_lt (lt_trans hq1_lo hq12)))
            (by push_cast; linarith)
            (by have : (k_ray : ℤ) + 1 + (cntB : ℤ) - 1 = m₁ := by omega
                rw [this]; exact ht1_lo)
            (by have : (k_ray : ℤ) + 1 + (cntB : ℤ) = m₁ + 1 := by omega
                rw [this]; push_cast; linarith)
        set LA := subdivHeadParams
          ([((m₀ + 2 : ℤ) : ℝ)] ++ List.ofFn (fun j : Fin cntA => ((m₀ + 3 + (j.val : ℤ) : ℤ) : ℝ)) ++ [qab.1]) tc.1.1
        set LB := subdivHeadParams
          ([qab.2] ++ List.ofFn (fun j : Fin cntB => (((k_ray : ℤ) + 1 + (j.val : ℤ) : ℤ) : ℝ)) ++ [t₁]) tc.1.2
        have hpts2_assoc : arcParamList P τ k_ray η_ray tc 2 =
            [t₀, ((m₀ + 1 : ℤ) : ℝ)] ++ (LA ++ LB) := by
          simp only [arcParamList, ha2_beq, hstart2, ↓reduceIte, List.append_assoc]
          rfl
        have htot2_eq : arcTotalSegs tc 2 = 2 + (tc.1.1 + 1 + tc.1.2) := by
          simp [arcTotalSegs, hstart2, hend2]
        have hmid_seg : ∀ (k : ℕ) (hk1 : k + 1 < (LA ++ LB).length),
            (LA ++ LB)[k]'(Nat.lt_of_succ_lt hk1) < (LA ++ LB)[k + 1]'hk1 ∧
            ∃ m : ℤ, m₀ + 2 ≤ m ∧ m ≤ m₁ ∧
              (m : ℝ) ≤ (LA ++ LB)[k]'(Nat.lt_of_succ_lt hk1) ∧ (LA ++ LB)[k + 1]'hk1 ≤ (m : ℝ) + 1 := by
          refine hAppendValid LA LB (m₀ + 2) m₁ (by omega) (by omega) ?_ ?_ ?_
          · intro i hi1
            obtain ⟨hlt, m, hm1, hm2, h1, h2⟩ := hLA_seg i hi1
            exact ⟨hlt, m, by omega, by omega, h1, h2⟩
          · intro j hj1
            obtain ⟨hlt, m, hm1, hm2, h1, h2⟩ := hLB_seg j hj1
            exact ⟨hlt, m, by omega, by omega, h1, h2⟩
          · intro hA hB
            have hA_idx : LA.length - 1 = tc.1.1 := by omega
            have hA_val : LA[LA.length - 1]'hA = qab.1 := by
              have : LA[LA.length - 1]'hA = LA[tc.1.1]'(by omega) := by simp only [hA_idx]
              rw [this, hLA_last]
            rw [hA_val, hLB_0 hB]
            exact ⟨hq12, (k_ray : ℤ), by omega, by omega,
              by push_cast; linarith, by push_cast; linarith⟩
        have hpre_seg : ∀ (i : ℕ) (hi1 : i + 1 < ([t₀, ((m₀ + 1 : ℤ) : ℝ)]).length),
            ([t₀, ((m₀ + 1 : ℤ) : ℝ)])[i]'(Nat.lt_of_succ_lt hi1) <
              ([t₀, ((m₀ + 1 : ℤ) : ℝ)])[i + 1]'hi1 ∧
            ∃ m : ℤ, m₀ ≤ m ∧ m ≤ m₁ ∧
              (m : ℝ) ≤ ([t₀, ((m₀ + 1 : ℤ) : ℝ)])[i]'(Nat.lt_of_succ_lt hi1) ∧
              ([t₀, ((m₀ + 1 : ℤ) : ℝ)])[i + 1]'hi1 ≤ (m : ℝ) + 1 := by
          intro i hi1
          have hi0 : i = 0 := by simp at hi1; omega
          subst hi0
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          exact ⟨by push_cast; linarith, m₀, le_refl _, by omega, le_of_lt ht0_lo, by push_cast; linarith⟩
        have hall_seg : ∀ (k : ℕ) (hk1 : k + 1 < ([t₀, ((m₀ + 1 : ℤ) : ℝ)] ++ (LA ++ LB)).length),
            ([t₀, ((m₀ + 1 : ℤ) : ℝ)] ++ (LA ++ LB))[k]'(Nat.lt_of_succ_lt hk1) <
              ([t₀, ((m₀ + 1 : ℤ) : ℝ)] ++ (LA ++ LB))[k + 1]'hk1 ∧
            ∃ m : ℤ, m₀ ≤ m ∧ m ≤ m₁ ∧
              (m : ℝ) ≤ ([t₀, ((m₀ + 1 : ℤ) : ℝ)] ++ (LA ++ LB))[k]'(Nat.lt_of_succ_lt hk1) ∧
              ([t₀, ((m₀ + 1 : ℤ) : ℝ)] ++ (LA ++ LB))[k + 1]'hk1 ≤ (m : ℝ) + 1 := by
          refine hAppendValid [t₀, ((m₀ + 1 : ℤ) : ℝ)] (LA ++ LB) m₀ m₁ (by simp)
            (by simp [hLA_len, hLB_len]; omega) hpre_seg ?_ ?_
          · intro j hj1
            obtain ⟨hlt, m, hm1, hm2, h1, h2⟩ := hmid_seg j hj1
            exact ⟨hlt, m, by omega, hm2, h1, h2⟩
          · intro hA hB
            have hB0 : (LA ++ LB)[0]'hB = ((m₀ + 2 : ℤ) : ℝ) := by
              rw [List.getElem_append_left (by omega), hLA_0]
            rw [hB0]
            change ((m₀ + 1 : ℤ) : ℝ) < ((m₀ + 2 : ℤ) : ℝ) ∧ _
            exact ⟨by push_cast; linarith, m₀ + 1, by omega, by omega, le_refl _, by push_cast; linarith⟩
        refine ⟨?_, ?_, ?_, ?_, LA ++ LB, ?_, ?_, ?_⟩
        · rw [hpts2_assoc, htot2_eq]
          simp [hLA_len, hLB_len]; omega
        · intro h0
          rw [hRewIdx hpts2_assoc 0 h0]
          simp
        · intro hL
          rw [hRewIdx hpts2_assoc (arcTotalSegs tc 2) hL]
          rw [List.getElem_append_right (by rw [htot2_eq]; simp)]
          have hlen_pre : [t₀, ((m₀ + 1 : ℤ) : ℝ)].length = 2 := rfl
          rw [List.getElem_append_right (by rw [hlen_pre, hLA_len, htot2_eq]; omega)]
          have hidx : arcTotalSegs tc 2 - [t₀, ((m₀ + 1 : ℤ) : ℝ)].length - LA.length = tc.1.2 := by
            rw [htot2_eq, hlen_pre, hLA_len]; omega
          rw [hRewIdx rfl _ _, show LB[arcTotalSegs tc 2 - [t₀, ((m₀ + 1 : ℤ) : ℝ)].length - LA.length]'(by
              rw [htot2_eq, hlen_pre, hLA_len, hLB_len]; omega) = LB[tc.1.2]'(by omega) from by
              simp only [hidx]]
          exact hLB_last (by omega)
        · intro i hi1
          rw [hRewIdx hpts2_assoc i (Nat.lt_of_succ_lt hi1), hRewIdx hpts2_assoc (i + 1) hi1]
          exact hall_seg i (hpts2_assoc ▸ hi1)
        · simp [hLA_len, hLB_len]; omega
        · simp [hpts2_assoc, hstart2, hend2]
        · intro x hx
          rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
          have hmid_len : (LA ++ LB).length = tc.1.1 + 1 + tc.1.2 + 1 := by
            simp [hLA_len, hLB_len]; omega
          simp only [hstart2, hend2, Bool.false_eq_true, ↓reduceIte]
          by_cases hk_last : k + 1 < (LA ++ LB).length
          · obtain ⟨hlt, m, hm1, hm2, h1, h2⟩ := hmid_seg k hk_last
            exact ⟨m, hm1, hm2, h1, le_trans (le_of_lt hlt) h2⟩
          · have hk_pos : 1 ≤ k := by omega
            obtain ⟨hlt, m, hm1, hm2, h1, h2⟩ := hmid_seg (k - 1) (by omega)
            have h_eq : (LA ++ LB)[(k - 1) + 1]'(by omega) = (LA ++ LB)[k]'hk := by
              congr 1; omega
            rw [h_eq] at hlt h2
            exact ⟨m, hm1, hm2, le_trans h1 (le_of_lt hlt), h2⟩
      · have ha2_beq : (a == 2) = false := beq_false_of_ne ha2
        have ha_sub_lt : a - 1 < 22 := by omega
        let s_lo : ℝ := if arcStartIsOver a then ((m₀ + 2 : ℤ) : ℝ) else t₀
        let s_hi : ℝ := if arcEndIsOver a then ((m₁ - 1 : ℤ) : ℝ) else t₁
        let firstInt : ℤ := if arcStartIsOver a then m₀ + 3 else m₀ + 1
        let lastInt : ℤ := if arcEndIsOver a then m₁ - 2 else m₁
        let cnt := (lastInt + 1 - firstInt).toNat
        let targ := tc.2 ⟨a - 1, ha_sub_lt⟩
        have hcnt_pos_int : 4 ≤ lastInt + 1 - firstInt := by
          dsimp only [firstInt, lastInt]
          cases arcStartIsOver a <;> cases arcEndIsOver a <;> simp <;> omega
        have hcnt_ge : 1 ≤ cnt := by omega
        have hcnt_cast : (cnt : ℤ) = lastInt + 1 - firstInt := Int.toNat_of_nonneg (by omega)
        have htarg : cnt + 1 ≤ targ := by
          have hstd := hValidStd ⟨a - 1, ha_sub_lt⟩
          have ha_succ : (a - 1) + 1 = a := by omega
          rw [ha_succ] at hstd
          exact hstd
        have hlo1 : ((firstInt - 1 : ℤ) : ℝ) ≤ s_lo := by
          dsimp only [firstInt, s_lo]
          cases arcStartIsOver a
          · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; linarith
          · simp only [↓reduceIte]; push_cast; linarith
        have hlo2 : s_lo < (firstInt : ℝ) := by
          dsimp only [firstInt, s_lo]
          cases arcStartIsOver a
          · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; linarith
          · simp only [↓reduceIte]; push_cast; linarith
        have hhi1 : ((firstInt + (cnt : ℤ) - 1 : ℤ) : ℝ) < s_hi := by
          have h_end_int : firstInt + (cnt : ℤ) - 1 = lastInt := by omega
          rw [h_end_int]
          dsimp only [lastInt, s_hi]
          cases arcEndIsOver a
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ht1_lo
          · simp only [↓reduceIte]; push_cast; linarith
        have hhi2 : s_hi ≤ ((firstInt + (cnt : ℤ) : ℤ) : ℝ) := by
          have h_end_int : firstInt + (cnt : ℤ) = lastInt + 1 := by omega
          rw [h_end_int]
          dsimp only [lastInt, s_hi]
          cases arcEndIsOver a
          · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; linarith
          · simp only [↓reduceIte]; push_cast; linarith
        obtain ⟨hLM_len, hLM_0, hLM_last, hLM_seg⟩ :=
          hSubdiv cnt targ firstInt s_lo s_hi hcnt_ge htarg hlo1 hlo2 hhi1 hhi2
        set LM := subdivHeadParams
          ([s_lo] ++ List.ofFn (fun j : Fin cnt => ((firstInt + (j.val : ℤ) : ℤ) : ℝ)) ++ [s_hi]) targ
        have hpts_eq : arcParamList P τ k_ray η_ray tc a =
            ((if arcStartIsOver a then [t₀, ((m₀ + 1 : ℤ) : ℝ)] else []) ++ LM) ++
              (if arcEndIsOver a then [(m₁ : ℝ), t₁] else []) := by
          simp only [arcParamList, ha2_beq, Bool.false_eq_true, ↓reduceIte, ha_sub_lt, ↓reduceDIte]
          rfl
        have htot_eq : arcTotalSegs tc a =
            (if arcStartIsOver a then 2 else 0) + targ + (if arcEndIsOver a then 2 else 0) := by
          simp [arcTotalSegs, ha2_beq, ha_sub_lt, targ]
        have htarg_pos : 1 ≤ targ := hTc2Pos ⟨a - 1, ha_sub_lt⟩
        have hlo_z0_eq : (if arcStartIsOver a then m₀ + 2 else m₀) = firstInt - 1 := by
          dsimp only [firstInt]
          cases arcStartIsOver a
          · simp
          · simp; omega
        have hhi_z0_eq : (if arcEndIsOver a then m₁ - 2 else m₁) = firstInt + (cnt : ℤ) - 1 := by
          have : firstInt + (cnt : ℤ) - 1 = lastInt := by omega
          rw [this]
        set L_pre_mid := (if arcStartIsOver a then [t₀, ((m₀ + 1 : ℤ) : ℝ)] else []) ++ LM
        have hLpm_len : L_pre_mid.length = (if arcStartIsOver a then 2 else 0) + targ + 1 := by
          dsimp only [L_pre_mid]
          cases arcStartIsOver a
          · simp [hLM_len]
          · simp [hLM_len]; omega
        have hLpm_0 : ∀ h0 : 0 < L_pre_mid.length, L_pre_mid[0]'h0 = t₀ := by
          by_cases hs : arcStartIsOver a = true
          · have heq : L_pre_mid = [t₀, ((m₀ + 1 : ℤ) : ℝ)] ++ LM := by simp [L_pre_mid, hs]
            intro h0
            rw [hRewIdx heq 0 h0]
            rfl
          · have hs_f : arcStartIsOver a = false := Bool.eq_false_iff.mpr hs
            have heq : L_pre_mid = LM := by simp [L_pre_mid, hs_f]
            intro h0
            rw [hRewIdx heq 0 h0, hLM_0 (heq ▸ h0)]
            simp [s_lo, hs_f]
        have hLpm_last : ∀ hlast : (if arcStartIsOver a then 2 else 0) + targ < L_pre_mid.length,
            L_pre_mid[(if arcStartIsOver a then 2 else 0) + targ]'hlast = s_hi := by
          by_cases hs : arcStartIsOver a = true
          · have heq : L_pre_mid = [t₀, ((m₀ + 1 : ℤ) : ℝ)] ++ LM := by simp [L_pre_mid, hs]
            intro hlast
            rw [hRewIdx heq _ hlast]
            have hidx_eq : (if arcStartIsOver a then 2 else 0) + targ = 2 + targ := by simp [hs]
            have hsub : L_pre_mid[(if arcStartIsOver a then 2 else 0) + targ]'hlast =
                ([t₀, ((m₀ + 1 : ℤ) : ℝ)] ++ LM)[2 + targ]'(by simp [hLM_len]; omega) := by
              rw [hRewIdx heq]; simp only [hidx_eq]
            rw [← hRewIdx heq _ hlast, hsub]
            rw [List.getElem_append_right (by simp)]
            have : 2 + targ - [t₀, ((m₀ + 1 : ℤ) : ℝ)].length = targ := by simp
            have hlm_eq : LM[2 + targ - [t₀, ((m₀ + 1 : ℤ) : ℝ)].length]'(by simp [hLM_len]) =
                LM[targ]'(by omega) := by simp only [this]
            rw [hlm_eq, hLM_last]
          · have hs_f : arcStartIsOver a = false := Bool.eq_false_iff.mpr hs
            have heq : L_pre_mid = LM := by simp [L_pre_mid, hs_f]
            intro hlast
            rw [hRewIdx heq _ hlast]
            have hidx_eq : (if arcStartIsOver a then 2 else 0) + targ = targ := by simp [hs_f]
            have hlm_eq : LM[(if arcStartIsOver a then 2 else 0) + targ]'(heq ▸ hlast) =
                LM[targ]'(by omega) := by simp only [hidx_eq]
            rw [hlm_eq, hLM_last]
        have hLpm_seg : ∀ (k : ℕ) (hk1 : k + 1 < L_pre_mid.length),
            L_pre_mid[k]'(Nat.lt_of_succ_lt hk1) < L_pre_mid[k + 1]'hk1 ∧
            ∃ m : ℤ, m₀ ≤ m ∧ m ≤ m₁ ∧
              (m : ℝ) ≤ L_pre_mid[k]'(Nat.lt_of_succ_lt hk1) ∧ L_pre_mid[k + 1]'hk1 ≤ (m : ℝ) + 1 := by
          by_cases hs : arcStartIsOver a = true
          · have heq : L_pre_mid = [t₀, ((m₀ + 1 : ℤ) : ℝ)] ++ LM := by simp [L_pre_mid, hs]
            intro k hk1
            rw [hRewIdx heq k (Nat.lt_of_succ_lt hk1), hRewIdx heq (k + 1) hk1]
            refine hAppendValid [t₀, ((m₀ + 1 : ℤ) : ℝ)] LM m₀ m₁ (by simp) (by omega) ?_ ?_ ?_ k (heq ▸ hk1)
            · intro i hi1
              have hi0 : i = 0 := by simp at hi1; omega
              subst hi0
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              exact ⟨by push_cast; linarith, m₀, le_refl _, by omega, le_of_lt ht0_lo, by push_cast; linarith⟩
            · intro j hj1
              obtain ⟨hlt, m, hm1, hm2, h1, h2⟩ := hLM_seg j hj1
              have hm_lo : m₀ ≤ m := by dsimp only [firstInt] at hm1; rw [hs] at hm1; simp at hm1; omega
              have hm_hi : m ≤ m₁ := by
                have : firstInt + (cnt : ℤ) - 1 = lastInt := by omega
                rw [this] at hm2; dsimp only [lastInt] at hm2
                cases he : arcEndIsOver a <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at hm2 <;> omega
              exact ⟨hlt, m, hm_lo, hm_hi, h1, h2⟩
            · intro hA hB
              rw [hLM_0 hB]
              have hs_lo_eq : s_lo = ((m₀ + 2 : ℤ) : ℝ) := by simp [s_lo, hs]
              rw [hs_lo_eq]
              change ((m₀ + 1 : ℤ) : ℝ) < ((m₀ + 2 : ℤ) : ℝ) ∧ _
              exact ⟨by push_cast; linarith, m₀ + 1, by omega, by omega, le_refl _, by push_cast; linarith⟩
          · have hs_f : arcStartIsOver a = false := Bool.eq_false_iff.mpr hs
            have heq : L_pre_mid = LM := by simp [L_pre_mid, hs_f]
            intro k hk1
            rw [hRewIdx heq k (Nat.lt_of_succ_lt hk1), hRewIdx heq (k + 1) hk1]
            obtain ⟨hlt, m, hm1, hm2, h1, h2⟩ := hLM_seg k (heq ▸ hk1)
            have hm_lo : m₀ ≤ m := by dsimp only [firstInt] at hm1; rw [hs_f] at hm1; simp at hm1; omega
            have hm_hi : m ≤ m₁ := by
              have : firstInt + (cnt : ℤ) - 1 = lastInt := by omega
              rw [this] at hm2; dsimp only [lastInt] at hm2
              cases he : arcEndIsOver a <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at hm2 <;> omega
            exact ⟨hlt, m, hm_lo, hm_hi, h1, h2⟩
        have hpts_eq' : arcParamList P τ k_ray η_ray tc a =
            L_pre_mid ++ (if arcEndIsOver a then [(m₁ : ℝ), t₁] else []) := hpts_eq
        refine ⟨?_, ?_, ?_, ?_, LM, ?_, hpts_eq, ?_⟩
        · rw [hpts_eq', htot_eq]
          cases arcEndIsOver a <;> simp [hLpm_len]
        · intro h0
          rw [hRewIdx hpts_eq' 0 h0, List.getElem_append_left (by omega)]
          exact hLpm_0 (by omega)
        · intro hL
          by_cases he : arcEndIsOver a = true
          · have heq : arcParamList P τ k_ray η_ray tc a = L_pre_mid ++ [(m₁ : ℝ), t₁] := by
              rw [hpts_eq']; simp [he]
            rw [hRewIdx heq _ hL]
            rw [List.getElem_append_right (by rw [hLpm_len, htot_eq]; simp [he])]
            have hidx : arcTotalSegs tc a - L_pre_mid.length = 1 := by
              rw [htot_eq, hLpm_len]; simp [he]
            have h1 : [(m₁ : ℝ), t₁][arcTotalSegs tc a - L_pre_mid.length]'(by
                rw [htot_eq, hLpm_len]; simp [he]) = [(m₁ : ℝ), t₁][1]'(by simp) := by
              simp only [hidx]
            rw [h1]; rfl
          · have he_f : arcEndIsOver a = false := Bool.eq_false_iff.mpr he
            have heq : arcParamList P τ k_ray η_ray tc a = L_pre_mid := by
              rw [hpts_eq']; simp [he_f]
            rw [hRewIdx heq _ hL]
            have htot_no_end : arcTotalSegs tc a = (if arcStartIsOver a then 2 else 0) + targ := by
              simp [htot_eq, he_f]
            have h1 : L_pre_mid[arcTotalSegs tc a]'(heq ▸ hL) =
                L_pre_mid[(if arcStartIsOver a then 2 else 0) + targ]'(by omega) := by
              simp only [htot_no_end]
            rw [h1, hLpm_last]; simp [s_hi, he_f]
        · intro k hk1
          by_cases he : arcEndIsOver a = true
          · have heq : arcParamList P τ k_ray η_ray tc a = L_pre_mid ++ [(m₁ : ℝ), t₁] := by
              rw [hpts_eq']; simp [he]
            rw [hRewIdx heq k (Nat.lt_of_succ_lt hk1), hRewIdx heq (k + 1) hk1]
            refine hAppendValid L_pre_mid [(m₁ : ℝ), t₁] m₀ m₁ (by omega) (by simp) hLpm_seg ?_ ?_ k (heq ▸ hk1)
            · intro j hj1
              have hj0 : j = 0 := by simp at hj1; omega
              subst hj0
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              exact ⟨ht1_lo, m₁, by omega, le_refl _, le_refl _, le_of_lt ht1_hi⟩
            · intro hA hB
              have hA_idx : L_pre_mid.length - 1 = (if arcStartIsOver a then 2 else 0) + targ := by omega
              have hA_val : L_pre_mid[L_pre_mid.length - 1]'hA = ((m₁ - 1 : ℤ) : ℝ) := by
                have : L_pre_mid[L_pre_mid.length - 1]'hA =
                    L_pre_mid[(if arcStartIsOver a then 2 else 0) + targ]'(by omega) := by
                  simp only [hA_idx]
                rw [this, hLpm_last]
                simp [s_hi, he]
              rw [hA_val]
              simp only [List.getElem_cons_zero]
              exact ⟨by push_cast; linarith, m₁ - 1, by omega, by omega, le_refl _, by push_cast; linarith⟩
          · have he_f : arcEndIsOver a = false := Bool.eq_false_iff.mpr he
            have heq : arcParamList P τ k_ray η_ray tc a = L_pre_mid := by
              rw [hpts_eq']; simp [he_f]
            rw [hRewIdx heq k (Nat.lt_of_succ_lt hk1), hRewIdx heq (k + 1) hk1]
            exact hLpm_seg k (heq ▸ hk1)
        · simp [ha2_beq, ha_sub_lt, hLM_len, targ]
        · intro x hx
          rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
          rw [hlo_z0_eq, hhi_z0_eq]
          by_cases hk_last : k + 1 < LM.length
          · obtain ⟨hlt, m, hm1, hm2, h1, h2⟩ := hLM_seg k hk_last
            exact ⟨m, hm1, hm2, h1, le_trans (le_of_lt hlt) h2⟩
          · have hk_pos : 1 ≤ k := by omega
            obtain ⟨hlt, m, hm1, hm2, h1, h2⟩ := hLM_seg (k - 1) (by omega)
            have h_eq : LM[(k - 1) + 1]'(by omega) = LM[k]'hk := by congr 1; omega
            rw [h_eq] at hlt h2
            exact ⟨m, hm1, hm2, le_trans h1 (le_of_lt hlt), h2⟩
    have hEndCrMatch : ∀ b : ℕ, 1 ≤ b → b ≤ 22 →
        (mirrorConwayDiagram[(arcEndCrossing b).val]'(arcEndCrossing b).isLt).1 = b ∨
        crossingOverIn (mirrorConwayDiagram[(arcEndCrossing b).val]'(arcEndCrossing b).isLt) = b := by
      have hfin : ∀ idx : Fin 22,
          (mirrorConwayDiagram[(arcEndCrossing (idx.val + 1)).val]'(arcEndCrossing (idx.val + 1)).isLt).1 = idx.val + 1 ∨
          crossingOverIn (mirrorConwayDiagram[(arcEndCrossing (idx.val + 1)).val]'(arcEndCrossing (idx.val + 1)).isLt) = idx.val + 1 := by
        intro idx
        fin_cases idx <;> decide
      intro b hb1 hb22
      have h := hfin ⟨b - 1, by omega⟩
      have hb_eq : (b - 1) + 1 = b := by omega
      dsimp only at h
      rw [hb_eq] at h
      exact h
    have hEndCrEval : ∀ b : ℕ, 1 ≤ b → b ≤ 22 →
        evalSkelVert P τ k_ray η_ray R tc (SkelVert.crossing (arcEndCrossing b)) =
          projXY (plCurve P.vertices (τ (b : ℤ))) := by
      intro b hb1 hb22
      dsimp only [evalSkelVert]
      have hcr_xy : projXY (plCurve P.vertices
          (τ ((mirrorConwayDiagram[(arcEndCrossing b).val]'(arcEndCrossing b).isLt).1 : ℤ))) =
          projXY (plCurve P.vertices
            (τ (crossingOverIn (mirrorConwayDiagram[(arcEndCrossing b).val]'(arcEndCrossing b).isLt) : ℤ))) :=
        (hCrProp ⟨(arcEndCrossing b).val, (arcEndCrossing b).isLt⟩).1
      rcases hEndCrMatch b hb1 hb22 with h1 | h2
      · rw [h1]
      · rw [hcr_xy, h2]
    have hTau22 : τ 22 = τ 0 + (P.vertices.length : ℝ) := by
      simpa [mirrorConwayDiagram] using hTauPer 0
    have hArcSpec : ArcParamSpec P τ k_ray η_ray R tc := by
      refine ⟨?_, ?_⟩
      · obtain ⟨hq1_lo, hq12, hq2_hi⟩ := hQaQb
        have hstart2 : arcStartIsOver 2 = true := by decide
        have ha2_beq : (2 == 2) = true := by decide
        set t₀ := τ ((2 : ℤ) - 1)
        set t₁ := τ (2 : ℤ)
        set m₀ := Int.floor t₀
        set m₁ := Int.floor t₁
        obtain ⟨ht0_lo, _⟩ := hTauCellStrict ((2 : ℤ) - 1)
        obtain ⟨ht1_lo, ht1_hi⟩ := hTauCellStrict (2 : ℤ)
        have ht0_eq : t₀ = τ 1 := by simp [t₀]
        have ht1_eq : t₁ = τ 2 := by simp [t₁]
        have hm0_lo' : (m₀ : ℝ) < τ 1 := ht0_eq ▸ ht0_lo
        have hm1_hi' : τ 2 < (m₁ : ℝ) + 1 := ht1_eq ▸ ht1_hi
        have hm0_kray : m₀ + 4 ≤ (k_ray : ℤ) := by
          have h2 : ((m₀ + 3 : ℤ) : ℝ) < ((k_ray : ℤ) : ℝ) := by push_cast; linarith
          have h3 := Int.cast_lt.mp h2; omega
        have hkray_m1 : (k_ray : ℤ) + 3 ≤ m₁ := by
          have h2 : (((k_ray : ℤ) + 3 : ℤ) : ℝ) < ((m₁ + 1 : ℤ) : ℝ) := by push_cast; linarith
          have h3 := Int.cast_lt.mp h2; omega
        let cntA := ((k_ray : ℤ) + 1 - (m₀ + 3)).toNat
        let cntB := (m₁ + 1 - ((k_ray : ℤ) + 1)).toNat
        have hcntA_cast : (cntA : ℤ) = (k_ray : ℤ) + 1 - (m₀ + 3) := Int.toNat_of_nonneg (by omega)
        have hcntB_cast : (cntB : ℤ) = m₁ + 1 - ((k_ray : ℤ) + 1) := Int.toNat_of_nonneg (by omega)
        have htargA : cntA + 1 ≤ tc.1.1 := by
          have : (baseZ0CountsArc2 τ k_ray).1 = cntA + 1 := by simp [baseZ0CountsArc2, cntA, m₀, ht0_eq]
          omega
        have htargB : cntB + 1 ≤ tc.1.2 := by
          have : (baseZ0CountsArc2 τ k_ray).2 = cntB + 1 := by simp [baseZ0CountsArc2, cntB, m₁, ht1_eq]
          omega
        obtain ⟨hLA_len, _, hLA_last, _⟩ :=
          hSubdiv cntA tc.1.1 (m₀ + 3) ((m₀ + 2 : ℤ) : ℝ) (arc2ParamQaQb P k_ray η_ray).1
            (by omega) htargA (by push_cast; linarith) (by push_cast; linarith)
            (by have : m₀ + 3 + (cntA : ℤ) - 1 = (k_ray : ℤ) := by omega
                rw [this]; exact_mod_cast hq1_lo)
            (by have : m₀ + 3 + (cntA : ℤ) = (k_ray : ℤ) + 1 := by omega
                rw [this]; push_cast; linarith)
        obtain ⟨hLB_len, hLB_0, _, _⟩ :=
          hSubdiv cntB tc.1.2 ((k_ray : ℤ) + 1) (arc2ParamQaQb P k_ray η_ray).2 t₁
            (by omega) htargB
            (by have : (k_ray : ℤ) + 1 - 1 = (k_ray : ℤ) := by omega
                rw [this]; exact_mod_cast (le_of_lt (lt_trans hq1_lo hq12)))
            (by push_cast; linarith)
            (by have : (k_ray : ℤ) + 1 + (cntB : ℤ) - 1 = m₁ := by omega
                rw [this]; exact ht1_lo)
            (by have : (k_ray : ℤ) + 1 + (cntB : ℤ) = m₁ + 1 := by omega
                rw [this]; push_cast; linarith)
        set LA := subdivHeadParams
          ([((m₀ + 2 : ℤ) : ℝ)] ++ List.ofFn (fun j : Fin cntA => ((m₀ + 3 + (j.val : ℤ) : ℤ) : ℝ)) ++
            [(arc2ParamQaQb P k_ray η_ray).1]) tc.1.1
        set LB := subdivHeadParams
          ([(arc2ParamQaQb P k_ray η_ray).2] ++ List.ofFn (fun j : Fin cntB =>
            (((k_ray : ℤ) + 1 + (j.val : ℤ) : ℤ) : ℝ)) ++ [t₁]) tc.1.2
        have hpts2 : arcParamList P τ k_ray η_ray tc 2 = ([t₀, ((m₀ + 1 : ℤ) : ℝ)] ++ LA) ++ LB := by
          simp only [arcParamList, ha2_beq, hstart2, ↓reduceIte]; rfl
        refine ⟨hq1_lo, hq12, hq2_hi, ?_, ?_⟩
        · have hqa_lt : arc2QaIdx tc < (arcParamList P τ k_ray η_ray tc 2).length := by
            rw [hpts2]; simp [arc2QaIdx, hLA_len]; omega
          rw [List.getD_eq_getElem _ 0 hqa_lt, hRewIdx hpts2]
          rw [List.getElem_append_left (by simp [arc2QaIdx, hLA_len]; omega)]
          rw [List.getElem_append_right (by simp [arc2QaIdx])]
          have hidx : arc2QaIdx tc - [t₀, ((m₀ + 1 : ℤ) : ℝ)].length = tc.1.1 := by simp [arc2QaIdx]
          have h1 : LA[arc2QaIdx tc - [t₀, ((m₀ + 1 : ℤ) : ℝ)].length]'(by
              simp [arc2QaIdx, hLA_len]) = LA[tc.1.1]'(by omega) := by simp only [hidx]
          rw [h1, hLA_last]
        · have hqb_lt : arc2QbIdx tc < (arcParamList P τ k_ray η_ray tc 2).length := by
            rw [hpts2]; simp [arc2QbIdx, hLA_len, hLB_len]; omega
          rw [List.getD_eq_getElem _ 0 hqb_lt, hRewIdx hpts2]
          rw [List.getElem_append_right (by simp [arc2QbIdx, hLA_len]; omega)]
          have hidx : arc2QbIdx tc - ([t₀, ((m₀ + 1 : ℤ) : ℝ)] ++ LA).length = 0 := by
            simp [arc2QbIdx, hLA_len]; omega
          have h1 : LB[arc2QbIdx tc - ([t₀, ((m₀ + 1 : ℤ) : ℝ)] ++ LA).length]'(by
              simp [arc2QbIdx, hLA_len, hLB_len]; omega) = LB[0]'(by omega) := by simp only [hidx]
          rw [h1, hLB_0]
      · intro a ha1 ha22
        obtain ⟨hlen, hp0, hpL, hseg, _⟩ := hArcPtsMaster a ha1 ha22
        have hMa_pos : 1 ≤ arcTotalSegs tc a := by
          dsimp only [arcTotalSegs]
          by_cases ha2 : a = 2
          · subst ha2; simp; omega
          · have ha2_beq : (a == 2) = false := beq_false_of_ne ha2
            have ha_lt : a - 1 < 22 := by omega
            have := hTc2Pos ⟨a - 1, ha_lt⟩
            simp only [ha2_beq, Bool.false_eq_true, ↓reduceIte, ha_lt, ↓reduceDIte]
            omega
        have hmap_eq : (arcVertIDs tc a).map (evalSkelVert P τ k_ray η_ray R tc) =
            (arcParamList P τ k_ray η_ray tc a).map (projXY ∘ plCurve P.vertices) := by
          have hlen1 : ((arcVertIDs tc a).map (evalSkelVert P τ k_ray η_ray R tc)).length =
              arcTotalSegs tc a + 1 := by
            simp [arcVertIDs]; omega
          refine List.ext_getElem (by simp [hlen1, hlen]) ?_
          intro k hk1 hk2
          rw [List.getElem_map, List.getElem_map]
          have hk_bound : k < arcTotalSegs tc a + 1 := by simpa [hlen] using hk2
          have hav_eq : arcVertIDs tc a =
              SkelVert.crossing (arcStartCrossing a) ::
                (((List.range (arcTotalSegs tc a - 1)).map (fun j => SkelVert.arcInt a (j + 1))) ++
                  [SkelVert.crossing (arcEndCrossing a)]) := rfl
          cases k with
          | zero =>
              have hv0 : (arcVertIDs tc a)[0]'(List.length_map _ ▸ hk1) =
                  SkelVert.crossing (arcStartCrossing a) := rfl
              rw [hv0, hp0 (by omega)]
              dsimp only [arcStartCrossing, Function.comp_apply]
              by_cases ha_one : a = 1
              · subst ha_one
                simp only [beq_self_eq_true, ↓reduceIte]
                rw [hEndCrEval 22 (by omega) (by omega)]
                norm_num
                have h22_cast : τ 22 = τ 0 + ((1 : ℤ) : ℝ) * (P.vertices.length : ℝ) := by
                  simpa using hTau22
                rw [h22_cast, hUnit.1 (τ 0) 1]
              · have ha_beq1 : (a == 1) = false := beq_false_of_ne ha_one
                simp only [ha_beq1, Bool.false_eq_true, ↓reduceIte]
                rw [hEndCrEval (a - 1) (by omega) (by omega)]
                have hcast : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
                rw [hcast]
          | succ k' =>
              by_cases hk_mid : k' + 1 < arcTotalSegs tc a
              · have hv_mid : (arcVertIDs tc a)[k' + 1]'(List.length_map _ ▸ hk1) =
                    SkelVert.arcInt a (k' + 1) := by
                  rw [hRewIdx hav_eq (k' + 1) (List.length_map _ ▸ hk1)]
                  simp only [List.getElem_cons_succ]
                  rw [List.getElem_append_left (by simp; omega)]
                  simp only [List.getElem_map, List.getElem_range]
                rw [hv_mid]
                dsimp only [evalSkelVert, Function.comp_apply]
                rw [List.getD_eq_getElem _ 0 (by omega)]
              · have hk'_eq : k' = arcTotalSegs tc a - 1 := by omega
                have hv_end : (arcVertIDs tc a)[k' + 1]'(List.length_map _ ▸ hk1) =
                    SkelVert.crossing (arcEndCrossing a) := by
                  rw [hRewIdx hav_eq (k' + 1) (List.length_map _ ▸ hk1)]
                  simp only [List.getElem_cons_succ]
                  rw [List.getElem_append_right (by simp; omega)]
                  have h0_idx : k' - ((List.range (arcTotalSegs tc a - 1)).map
                      (fun j => SkelVert.arcInt a (j + 1))).length = 0 := by
                    simp [hk'_eq]
                  simp [h0_idx]
                have hp_end : (arcParamList P τ k_ray η_ray tc a)[k' + 1]'(List.length_map _ ▸ hk2) =
                    τ (a : ℤ) := by
                  have hk1_eq : k' + 1 = arcTotalSegs tc a := by omega
                  have : (arcParamList P τ k_ray η_ray tc a)[k' + 1]'(List.length_map _ ▸ hk2) =
                      (arcParamList P τ k_ray η_ray tc a)[arcTotalSegs tc a]'(by omega) := by
                    simp only [hk1_eq]
                  rw [this, hpL]
                rw [hv_end, hEndCrEval a ha1 ha22, hp_end]
                rfl
        refine ⟨hlen, hmap_eq, hp0, hpL, ?_, ?_⟩
        · intro i hi1
          obtain ⟨hlt, m, _, _, h1, h2⟩ := hseg i hi1
          exact ⟨hlt, m, h1, h2⟩
        · set pts := arcParamList P τ k_ray η_ray tc a
          have hch_eq : (chainAdjPairs (arcVertIDs tc a)).map
              (fun uv => (evalSkelVert P τ k_ray η_ray R tc uv.1,
                evalSkelVert P τ k_ray η_ray R tc uv.2)) =
              (chainAdjPairs pts).map
                (fun p => (projXY (plCurve P.vertices p.1), projXY (plCurve P.vertices p.2))) := by
            rw [← hChainMap, hmap_eq, hChainMap]
            rfl
          have h2d_union : (⋃ uv ∈ chainAdjPairs (arcVertIDs tc a),
              segment ℝ (evalSkelVert P τ k_ray η_ray R tc uv.1)
                (evalSkelVert P τ k_ray η_ray R tc uv.2)) =
              (⋃ p ∈ chainAdjPairs pts,
                segment ℝ (projXY (plCurve P.vertices p.1)) (projXY (plCurve P.vertices p.2))) := by
            rw [← hBiUnionMap (chainAdjPairs (arcVertIDs tc a))
                  (fun uv => (evalSkelVert P τ k_ray η_ray R tc uv.1,
                    evalSkelVert P τ k_ray η_ray R tc uv.2))
                  (fun q => segment ℝ q.1 q.2),
                hch_eq,
                hBiUnionMap (chainAdjPairs pts)
                  (fun p => (projXY (plCurve P.vertices p.1), projXY (plCurve P.vertices p.2)))
                  (fun q => segment ℝ q.1 q.2)]
          rw [h2d_union]
          have hseg_to_icc : (⋃ p ∈ chainAdjPairs pts,
              segment ℝ (projXY (plCurve P.vertices p.1)) (projXY (plCurve P.vertices p.2))) =
              (⋃ p ∈ chainAdjPairs pts, (projXY ∘ plCurve P.vertices) '' Set.Icc p.1 p.2) := by
            apply hBiUnionCongr
            intro p hp
            obtain ⟨i, hi1, rfl⟩ := (hChainMem pts p).mp hp
            obtain ⟨hlt, m, _, _, hm0, hm1⟩ := hseg i hi1
            exact ((hUnit.2.2.2.2 m _ _ hm0 hlt hm1).2.1).symm
          rw [hseg_to_icc, ← Set.image_iUnion₂]
          have hmono_le : ∀ (i : ℕ) (hi1 : i + 1 < pts.length),
              pts[i]'(Nat.lt_of_succ_lt hi1) ≤ pts[i + 1]'hi1 :=
            fun i hi1 => le_of_lt (hseg i hi1).1
          obtain ⟨_, hicc_eq⟩ := hChainIcc pts (by omega) hmono_le
          rw [hicc_eq]
          have hlast_idx : pts.length - 1 = arcTotalSegs tc a := by omega
          have hlast_val : pts[pts.length - 1]'(by omega) = τ (a : ℤ) := by
            have : pts[pts.length - 1]'(by omega) = pts[arcTotalSegs tc a]'(by omega) := by
              simp only [hlast_idx]
            rw [this, hpL]
          rw [hp0 (by omega), hlast_val]
    have hImg3D : P.image = ⋃ e ∈ singleKnotEdges3D P τ k_ray η_ray tc, segment ℝ e.1 e.2 := by
      have hPerArc3D : ∀ a ∈ (List.range 22).map (fun k : ℕ => k + 1),
          (⋃ e ∈ chainAdjPairs ((arcParamList P τ k_ray η_ray tc a).map (plCurve P.vertices)),
            segment ℝ e.1 e.2) =
            plCurve P.vertices '' Set.Icc (τ ((a : ℤ) - 1)) (τ (a : ℤ)) := by
        intro a ha_mem
        rcases List.mem_map.mp ha_mem with ⟨idx, hidx, rfl⟩
        have hidx_lt : idx < 22 := List.mem_range.mp hidx
        obtain ⟨hlen, hp0, hpL, hseg, _⟩ := hArcPtsMaster (idx + 1) (by omega) (by omega)
        have hMa_pos : 1 ≤ arcTotalSegs tc (idx + 1) := by
          dsimp only [arcTotalSegs]
          by_cases ha2 : idx + 1 = 2
          · rw [ha2]; simp; omega
          · have ha2_beq : (idx + 1 == 2) = false := beq_false_of_ne ha2
            have ha_lt : (idx + 1) - 1 < 22 := by omega
            have := hTc2Pos ⟨(idx + 1) - 1, ha_lt⟩
            simp only [ha2_beq, Bool.false_eq_true, ↓reduceIte, ha_lt, ↓reduceDIte]
            omega
        set pts := arcParamList P τ k_ray η_ray tc (idx + 1)
        rw [hChainMap, hBiUnionMap (chainAdjPairs pts)
              (fun p => (plCurve P.vertices p.1, plCurve P.vertices p.2))
              (fun e => segment ℝ e.1 e.2)]
        have h2 : (⋃ p ∈ chainAdjPairs pts, segment ℝ (plCurve P.vertices p.1) (plCurve P.vertices p.2)) =
            (⋃ p ∈ chainAdjPairs pts, plCurve P.vertices '' Set.Icc p.1 p.2) := by
          apply hBiUnionCongr
          intro p hp
          obtain ⟨i, hi1, rfl⟩ := (hChainMem pts p).mp hp
          obtain ⟨hlt, m, _, _, hm0, hm1⟩ := hseg i hi1
          exact ((hUnit.2.2.2.2 m _ _ hm0 hlt hm1).1).symm
        rw [h2, ← Set.image_iUnion₂]
        obtain ⟨_, hicc_eq⟩ := hChainIcc pts (by omega) (fun i hi1 => le_of_lt (hseg i hi1).1)
        rw [hicc_eq]
        have hlast_idx : pts.length - 1 = arcTotalSegs tc (idx + 1) := by omega
        have hlast_val : pts[pts.length - 1]'(by omega) = τ ((idx + 1 : ℕ) : ℤ) := by
          have : pts[pts.length - 1]'(by omega) = pts[arcTotalSegs tc (idx + 1)]'(by omega) := by
            simp only [hlast_idx]
          rw [this, hpL]
        rw [hp0 (by omega), hlast_val]
      have hTauUnion : ∀ n : ℕ, 1 ≤ n →
          (⋃ a ∈ (List.range n).map (fun k : ℕ => k + 1), Set.Icc (τ ((a : ℤ) - 1)) (τ (a : ℤ))) =
            Set.Icc (τ 0) (τ (n : ℤ)) := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ih =>
            rcases Nat.eq_zero_or_pos n with rfl | hnpos
            · norm_num
            · rw [List.range_succ, List.map_append, List.map_singleton]
              have hsplit : (⋃ a ∈ (List.range n).map (fun k : ℕ => k + 1) ++ [n + 1],
                  Set.Icc (τ ((a : ℤ) - 1)) (τ (a : ℤ))) =
                  (⋃ a ∈ (List.range n).map (fun k : ℕ => k + 1), Set.Icc (τ ((a : ℤ) - 1)) (τ (a : ℤ))) ∪
                    Set.Icc (τ (((n + 1 : ℕ) : ℤ) - 1)) (τ ((n + 1 : ℕ) : ℤ)) := by
                ext x
                simp only [Set.mem_iUnion, Set.mem_union, List.mem_append, List.mem_singleton]
                constructor
                · rintro ⟨a, ha | rfl, hx⟩
                  · exact Or.inl ⟨a, ha, hx⟩
                  · exact Or.inr hx
                · rintro (⟨a, ha, hx⟩ | hx)
                  · exact ⟨a, Or.inl ha, hx⟩
                  · exact ⟨n + 1, Or.inr rfl, hx⟩
              rw [hsplit, ih hnpos]
              have hcast : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by omega
              rw [hcast]
              exact Set.Icc_union_Icc_eq_Icc
                (hTauMono.monotone (by omega)) (hTauMono.monotone (by omega))
      have hflat_union : (⋃ e ∈ singleKnotEdges3D P τ k_ray η_ray tc, segment ℝ e.1 e.2) =
          (⋃ a ∈ (List.range 22).map (fun k : ℕ => k + 1),
            ⋃ e ∈ chainAdjPairs ((arcParamList P τ k_ray η_ray tc a).map (plCurve P.vertices)),
              segment ℝ e.1 e.2) := by
        dsimp only [singleKnotEdges3D]
        ext x
        simp [List.mem_flatMap]
      rw [hflat_union, hBiUnionCongr hPerArc3D, ← Set.image_iUnion₂,
          hTauUnion 22 (by omega)]
      norm_num
      rw [hTau22, hUnit.2.2.1 (τ 0)]
      rfl
    have hFloorGapGen : ∀ (j k : ℤ), j < k → Int.floor (τ j) + 8 ≤ Int.floor (τ k) := by
      have hstep_nat : ∀ (j : ℤ) (d : ℕ),
          Int.floor (τ j) + 8 * (d : ℤ) ≤ Int.floor (τ (j + (d : ℤ))) := by
        intro j d
        induction d with
        | zero => simp
        | succ d ih =>
            have h1 := hFloorGap (j + (d : ℤ))
            have h2 : j + ((d + 1 : ℕ) : ℤ) = j + (d : ℤ) + 1 := by push_cast; ring
            rw [h2]
            push_cast
            linarith
      intro j k hjk
      let d : ℕ := (k - j).toNat
      have hd_pos : 1 ≤ d := by omega
      have hk_eq : k = j + (d : ℤ) := by
        have : (d : ℤ) = k - j := Int.toNat_of_nonneg (by omega)
        omega
      have h1 := hstep_nat j d
      rw [← hk_eq] at h1
      omega
    have hOverInBounds : ∀ r : Fin 11,
        let k_r := (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ)
        1 ≤ k_r ∧ k_r ≤ 21 := by
      intro r
      fin_cases r <;> decide
    have hFloor22 : Int.floor (τ 22) = Int.floor (τ 0) + (P.vertices.length : ℤ) := by
      have hcast : τ 22 = τ 0 + ((P.vertices.length : ℤ) : ℝ) := by simpa using hTau22
      rw [hcast, Int.floor_add_intCast]
    have hProjZInt : ∀ n : ℤ, Int.floor (τ 0) ≤ n → n ≤ Int.floor (τ 22) + 1 →
        projZ (plCurve P.vertices (n : ℝ)) =
          if (∃ r : Fin 11,
            let k_r := (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ)
            n = Int.floor (τ k_r) ∨ n = Int.floor (τ k_r) + 1)
          then 1 else 0 := by
      intro n hn_lo hn_hi
      obtain ⟨i₀, _, hi0_eq, _, hcell_n⟩ := hUnit.2.2.2.1 n
      have hcurve_n : plCurve P.vertices (n : ℝ) = P.vertices[i₀.val]'i₀.isLt := by
        have := hcell_n (n : ℝ) ⟨le_refl _, by linarith⟩
        simpa using this
      rw [hcurve_n, hProjZ i₀]
      suffices hiff : (∃ r : Fin 11,
          let c := mirrorConwayDiagram[r.val]'r.isLt
          let m_r := (Int.floor (τ (crossingOverIn c : ℤ)) % (P.vertices.length : ℤ)).toNat
          i₀.val = m_r ∨ i₀.val = (m_r + 1) % P.vertices.length) ↔
          (∃ r : Fin 11,
            let k_r := (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ)
            n = Int.floor (τ k_r) ∨ n = Int.floor (τ k_r) + 1) by
        simp only [hiff]
      apply exists_congr
      intro r
      dsimp only
      set k_r := (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ)
      set w0 := Int.floor (τ k_r)
      obtain ⟨hkr1, hkr21⟩ := hOverInBounds r
      have hw0_lo : Int.floor (τ 0) + 8 ≤ w0 := hFloorGapGen 0 k_r (by omega)
      have hw0_hi : w0 + 8 ≤ Int.floor (τ 0) + (P.vertices.length : ℤ) := by
        rw [← hFloor22]
        exact hFloorGapGen k_r 22 (by omega)
      have hn_hi' : n ≤ Int.floor (τ 0) + (P.vertices.length : ℤ) + 1 := by linarith [hFloor22]
      let m_r := (w0 % (P.vertices.length : ℤ)).toNat
      have hmr_lt : m_r < P.vertices.length := by
        have := Int.emod_nonneg w0 hNZ_ne
        have := Int.emod_lt_of_pos w0 hNZ_pos
        omega
      have hmr_cast : (m_r : ℤ) = w0 % (P.vertices.length : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg w0 hNZ_ne)
      have hmr1_eq : (m_r + 1) % P.vertices.length = ((w0 + 1) % (P.vertices.length : ℤ)).toNat := by
        have hz : w0 = (m_r : ℤ) + (w0 / (P.vertices.length : ℤ)) * (P.vertices.length : ℤ) := by
          have := Int.emod_add_mul_ediv w0 (P.vertices.length : ℤ)
          linarith [hmr_cast]
        rcases lt_or_eq_of_le (show m_r + 1 ≤ P.vertices.length by omega) with hlt | heq
        · have hw1 : w0 + 1 = ((m_r + 1 : ℕ) : ℤ) + (w0 / (P.vertices.length : ℤ)) * (P.vertices.length : ℤ) := by
            push_cast; linarith
          have hrem : (w0 + 1) % (P.vertices.length : ℤ) = ((m_r + 1 : ℕ) : ℤ) := by
            rw [hw1, Int.add_mul_emod_self_right,
                Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
          rw [hrem, Int.toNat_natCast, Nat.mod_eq_of_lt hlt]
        · have hw1 : w0 + 1 = (w0 / (P.vertices.length : ℤ) + 1) * (P.vertices.length : ℤ) := by
            have : (m_r : ℤ) + 1 = (P.vertices.length : ℤ) := by exact_mod_cast heq
            linarith
          have hrem : (w0 + 1) % (P.vertices.length : ℤ) = 0 := by rw [hw1, Int.mul_emod_left]
          rw [hrem, heq, Nat.mod_self]
          rfl
      have hNoWrap : ∀ w : ℤ, Int.floor (τ 0) + 8 ≤ w →
          w ≤ Int.floor (τ 0) + (P.vertices.length : ℤ) - 7 →
          ((n % (P.vertices.length : ℤ)).toNat = (w % (P.vertices.length : ℤ)).toNat ↔ n = w) := by
        intro w hw_lo hw_hi
        constructor
        · intro h_tonat
          have hn_rem := Int.toNat_of_nonneg (Int.emod_nonneg n hNZ_ne)
          have hw_rem := Int.toNat_of_nonneg (Int.emod_nonneg w hNZ_ne)
          have hmod_eq : n % (P.vertices.length : ℤ) = w % (P.vertices.length : ℤ) := by omega
          have hdiv0 : (n - w) % (P.vertices.length : ℤ) = 0 :=
            Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_eq
          have hed := Int.mul_ediv_add_emod (n - w) (P.vertices.length : ℤ)
          rw [hdiv0, add_zero] at hed
          let q := (n - w) / (P.vertices.length : ℤ)
          have hq0 : q = 0 := by
            by_contra hq_ne
            rcases lt_or_gt_of_ne hq_ne with hneg | hpos
            · nlinarith
            · nlinarith
          change (P.vertices.length : ℤ) * q = n - w at hed
          rw [hq0, mul_zero] at hed
          omega
        · rintro rfl; rfl
      rw [hi0_eq, hmr1_eq]
      exact or_congr (hNoWrap w0 hw0_lo (by omega)) (hNoWrap (w0 + 1) (by omega) (by omega))
    have hStartOverIff : ∀ a : ℕ, 1 ≤ a → a ≤ 22 →
        (arcStartIsOver a = true ↔
          ∃ r : Fin 11, (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ) = (a : ℤ) - 1) := by
      have hfin : ∀ idx : Fin 22,
          arcStartIsOver (idx.val + 1) = true ↔
            ∃ r : Fin 11, (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ) = ((idx.val + 1 : ℕ) : ℤ) - 1 := by
        intro idx
        fin_cases idx <;> decide
      intro a ha1 ha22
      have h := hfin ⟨a - 1, by omega⟩
      have ha_eq : (a - 1) + 1 = a := by omega
      dsimp only at h
      rw [ha_eq] at h
      exact h
    have hEndOverIff : ∀ a : ℕ, 1 ≤ a → a ≤ 22 →
        (arcEndIsOver a = true ↔
          ∃ r : Fin 11, (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ) = (a : ℤ)) := by
      have hfin : ∀ idx : Fin 22,
          arcEndIsOver (idx.val + 1) = true ↔
            ∃ r : Fin 11, (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ) = ((idx.val + 1 : ℕ) : ℤ) := by
        intro idx
        fin_cases idx <;> decide
      intro a ha1 ha22
      have h := hfin ⟨a - 1, by omega⟩
      have ha_eq : (a - 1) + 1 = a := by omega
      dsimp only at h
      rw [ha_eq] at h
      exact h
    have hProjZCell : ∀ (m : ℤ) (t : ℝ), t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) →
        projZ (plCurve P.vertices t) =
          (1 - (t - (m : ℝ))) * projZ (plCurve P.vertices (m : ℝ)) +
            (t - (m : ℝ)) * projZ (plCurve P.vertices (((m + 1 : ℤ) : ℝ))) := by
      intro m t ht
      obtain ⟨i₀, i₁, _, _, hcell⟩ := hUnit.2.2.2.1 m
      have hm0 : plCurve P.vertices (m : ℝ) = P.vertices[i₀.val]'i₀.isLt := by
        have := hcell (m : ℝ) ⟨le_refl _, by linarith⟩
        simpa using this
      have hm1 : plCurve P.vertices (((m + 1 : ℤ) : ℝ)) = P.vertices[i₁.val]'i₁.isLt := by
        have hcast : ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        have := hcell (((m + 1 : ℤ) : ℝ)) ⟨by linarith, by linarith⟩
        rw [hcast] at this
        have hsub : (m : ℝ) + 1 - (m : ℝ) = 1 := by ring
        rw [hsub, sub_self, zero_smul, one_smul, zero_add] at this
        rw [← hcast] at this
        exact this
      rw [hcell t ht, hm0, hm1]
      simp [projZ]
    have hZListEq : (singleKnotEdges3D P τ k_ray η_ray tc).map (fun e => (projZ e.1, projZ e.2)) =
        allKnotSegZPairs tc := by
      dsimp only [singleKnotEdges3D, allKnotSegZPairs]
      rw [List.map_flatMap]
      apply List.flatMap_congr
      intro a ha_mem
      rcases List.mem_map.mp ha_mem with ⟨idx, hidx, rfl⟩
      have hidx_lt : idx < 22 := List.mem_range.mp hidx
      let a := idx + 1
      have ha1 : 1 ≤ a := by omega
      have ha22 : a ≤ 22 := by omega
      obtain ⟨_, _, _, _, mid, hmid_len, hpts_split, hmid_cells⟩ := hArcPtsMaster a ha1 ha22
      set m₀ := Int.floor (τ ((a : ℤ) - 1))
      set m₁ := Int.floor (τ (a : ℤ))
      set M_mid := if a == 2 then tc.1.1 + 1 + tc.1.2
                   else if h : a - 1 < 22 then tc.2 ⟨a - 1, h⟩ else 1
      have hM_mid_pos : 1 ≤ M_mid := by
        dsimp only [M_mid]
        by_cases ha2 : a = 2
        · rw [ha2]; simp; omega
        · have ha2_beq : (a == 2) = false := beq_false_of_ne ha2
          have ha_lt : a - 1 < 22 := by omega
          have := hTc2Pos ⟨a - 1, ha_lt⟩
          simp only [ha2_beq, Bool.false_eq_true, ↓reduceIte, ha_lt, ↓reduceDIte]
          omega
      have hm0_ge0 : Int.floor (τ 0) ≤ m₀ := by
        rcases eq_or_lt_of_le (show (0 : ℤ) ≤ (a : ℤ) - 1 by omega) with h0 | hlt
        · dsimp only [m₀]; rw [← h0]
        · have := hFloorGapGen 0 ((a : ℤ) - 1) hlt; omega
      have hm1_le22 : m₁ + 1 ≤ Int.floor (τ 22) + 1 := by
        rcases eq_or_lt_of_le (show (a : ℤ) ≤ 22 by omega) with h22 | hlt
        · dsimp only [m₁]; rw [h22]
        · have := hFloorGapGen (a : ℤ) 22 hlt; omega
      have hArcIntZ : ∀ n : ℤ, m₀ ≤ n → n ≤ m₁ + 1 →
          projZ (plCurve P.vertices (n : ℝ)) =
            if ((arcStartIsOver a = true ∧ (n = m₀ ∨ n = m₀ + 1)) ∨
                (arcEndIsOver a = true ∧ (n = m₁ ∨ n = m₁ + 1)))
            then 1 else 0 := by
        intro n hn0 hn1
        rw [hProjZInt n (by omega) (by omega)]
        suffices hiff : (∃ r : Fin 11,
            let k_r := (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ)
            n = Int.floor (τ k_r) ∨ n = Int.floor (τ k_r) + 1) ↔
            ((arcStartIsOver a = true ∧ (n = m₀ ∨ n = m₀ + 1)) ∨
             (arcEndIsOver a = true ∧ (n = m₁ ∨ n = m₁ + 1))) by
          simp only [hiff]
        constructor
        · rintro ⟨r, hr_eq⟩
          dsimp only at hr_eq
          set k_r := (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ)
          by_cases h_lt : k_r < (a : ℤ) - 1
          · exfalso; have := hFloorGapGen k_r ((a : ℤ) - 1) h_lt; omega
          · by_cases h_gt : (a : ℤ) < k_r
            · exfalso; have := hFloorGapGen (a : ℤ) k_r h_gt; omega
            · rcases eq_or_lt_of_le (show (a : ℤ) - 1 ≤ k_r by omega) with hstart | h_end'
              · left
                refine ⟨(hStartOverIff a ha1 ha22).mpr ⟨r, hstart.symm⟩, ?_⟩
                rw [← hstart] at hr_eq; exact hr_eq
              · have hend : k_r = (a : ℤ) := by omega
                right
                refine ⟨(hEndOverIff a ha1 ha22).mpr ⟨r, hend⟩, ?_⟩
                rw [hend] at hr_eq; exact hr_eq
        · rintro (⟨hstart, hn_eq⟩ | ⟨hend, hn_eq⟩)
          · obtain ⟨r, hr⟩ := (hStartOverIff a ha1 ha22).mp hstart
            exact ⟨r, by dsimp only; rw [hr]; exact hn_eq⟩
          · obtain ⟨r, hr⟩ := (hEndOverIff a ha1 ha22).mp hend
            exact ⟨r, by dsimp only; rw [hr]; exact hn_eq⟩
      have hm_gap : m₀ + 8 ≤ m₁ := by
        have := hFloorGap ((a : ℤ) - 1)
        simpa [m₀, m₁] using this
      have hMidMapZ : mid.map (fun x => projZ (plCurve P.vertices x)) =
          List.replicate (M_mid + 1) (0 : ℝ) := by
        rw [List.eq_replicate_iff]
        refine ⟨by rw [List.length_map, hmid_len], ?_⟩
        intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        obtain ⟨m, hmlo, hmhi, hx_mem⟩ := hmid_cells x hx
        have hm_bounds : m₀ ≤ m ∧ m + 1 ≤ m₁ + 1 := by
          cases hs : arcStartIsOver a <;> cases he : arcEndIsOver a <;>
            simp only [hs, he, Bool.false_eq_true, ↓reduceIte] at hmlo hmhi <;> omega
        have hz_m0 : projZ (plCurve P.vertices (m : ℝ)) = 0 := by
          rw [hArcIntZ m hm_bounds.1 (by omega)]
          have hfalse : ¬ ((arcStartIsOver a = true ∧ (m = m₀ ∨ m = m₀ + 1)) ∨
              (arcEndIsOver a = true ∧ (m = m₁ ∨ m = m₁ + 1))) := by
            rintro (⟨hs, _⟩ | ⟨he, _⟩)
            · rw [hs] at hmlo; simp at hmlo; omega
            · rw [he] at hmhi; simp at hmhi; omega
          simp only [hfalse, ↓reduceIte]
        have hz_m1 : projZ (plCurve P.vertices (((m + 1 : ℤ) : ℝ))) = 0 := by
          rw [hArcIntZ (m + 1) (by omega) hm_bounds.2]
          have hfalse : ¬ ((arcStartIsOver a = true ∧ (m + 1 = m₀ ∨ m + 1 = m₀ + 1)) ∨
              (arcEndIsOver a = true ∧ (m + 1 = m₁ ∨ m + 1 = m₁ + 1))) := by
            rintro (⟨hs, _⟩ | ⟨he, _⟩)
            · rw [hs] at hmlo; simp at hmlo; omega
            · rw [he] at hmhi; simp at hmhi; omega
          simp only [hfalse, ↓reduceIte]
        rw [hProjZCell m x hx_mem, hz_m0, hz_m1]
        ring
      have hPreMapZ : ((if arcStartIsOver a then [τ ((a : ℤ) - 1), ((m₀ + 1 : ℤ) : ℝ)] else []).map
          (fun x => projZ (plCurve P.vertices x))) =
          if arcStartIsOver a then [(1 : ℝ), 1] else [] := by
        cases hs : arcStartIsOver a
        · simp
        · simp only [↓reduceIte, List.map_cons, List.map_nil]
          obtain ⟨ht0_lo, ht0_hi⟩ := hTauCellStrict ((a : ℤ) - 1)
          have hz0 : projZ (plCurve P.vertices (m₀ : ℝ)) = 1 := by
            rw [hArcIntZ m₀ (le_refl _) (by omega)]; simp [hs]
          have hz1 : projZ (plCurve P.vertices (((m₀ + 1 : ℤ) : ℝ))) = 1 := by
            rw [hArcIntZ (m₀ + 1) (by omega) (by omega)]; simp [hs]
          have hzt0 : projZ (plCurve P.vertices (τ ((a : ℤ) - 1))) = 1 := by
            rw [hProjZCell m₀ (τ ((a : ℤ) - 1)) ⟨le_of_lt ht0_lo, le_of_lt ht0_hi⟩, hz0, hz1]
            ring
          rw [hzt0, hz1]
      have hSufMapZ : ((if arcEndIsOver a then [(m₁ : ℝ), τ (a : ℤ)] else []).map
          (fun x => projZ (plCurve P.vertices x))) =
          if arcEndIsOver a then [(1 : ℝ), 1] else [] := by
        cases he : arcEndIsOver a
        · simp
        · simp only [↓reduceIte, List.map_cons, List.map_nil]
          obtain ⟨ht1_lo, ht1_hi⟩ := hTauCellStrict (a : ℤ)
          have hz0 : projZ (plCurve P.vertices (m₁ : ℝ)) = 1 := by
            rw [hArcIntZ m₁ (by omega) (by omega)]; simp [he]
          have hz1 : projZ (plCurve P.vertices (((m₁ + 1 : ℤ) : ℝ))) = 1 := by
            rw [hArcIntZ (m₁ + 1) (by omega) (le_refl _)]; simp [he]
          have hzt1 : projZ (plCurve P.vertices (τ (a : ℤ))) = 1 := by
            rw [hProjZCell m₁ (τ (a : ℤ)) ⟨le_of_lt ht1_lo, le_of_lt ht1_hi⟩, hz0, hz1]
            ring
          rw [hz0, hzt1]
      have hChainZ : (chainAdjPairs ((arcParamList P τ k_ray η_ray tc a).map (plCurve P.vertices))).map
          (fun e => (projZ e.1, projZ e.2)) =
          chainAdjPairs ((arcParamList P τ k_ray η_ray tc a).map (fun x => projZ (plCurve P.vertices x))) := by
        rw [← hChainMap, List.map_map]
        rfl
      rw [hChainZ, hpts_split, List.map_append, List.map_append, hPreMapZ, hMidMapZ, hSufMapZ]
      exact hChainZPattern (arcStartIsOver a) (arcEndIsOver a) M_mid hM_mid_pos
    have hXYListEq : (singleKnotEdges3D P τ k_ray η_ray tc).map (fun e => (projXY e.1, projXY e.2)) =
        (skelKnotEdgeIDs tc).map (fun uv =>
          (evalSkelVert P τ k_ray η_ray R tc uv.1, evalSkelVert P τ k_ray η_ray R tc uv.2)) := by
      dsimp only [singleKnotEdges3D, skelKnotEdgeIDs]
      rw [List.map_flatMap, List.map_flatMap]
      apply List.flatMap_congr
      intro a ha_mem
      rcases List.mem_map.mp ha_mem with ⟨idx, hidx, rfl⟩
      have hidx_lt : idx < 22 := List.mem_range.mp hidx
      obtain ⟨_, hmap_eq, _, _, _, _⟩ := hArcSpec.2 (idx + 1) (by omega) (by omega)
      rw [← hChainMap, ← hChainMap, List.map_map, ← hmap_eq]
    have hLenZ : (singleKnotEdges3D P τ k_ray η_ray tc).length = (allKnotSegZPairs tc).length := by
      have := congrArg List.length hZListEq
      simpa using this
    have hLenK : (singleKnotEdges3D P τ k_ray η_ray tc).length = (skelKnotEdgeIDs tc).length := by
      have := congrArg List.length hXYListEq
      simpa using this
    refine ⟨hArcSpec, hImg3D, hLenZ, hLenK, ?_⟩
    intro idx h1 h2 h3
    dsimp only
    have hz_idx : ((singleKnotEdges3D P τ k_ray η_ray tc).map
        (fun e => (projZ e.1, projZ e.2)))[idx]'(by simpa using h1) =
        (allKnotSegZPairs tc)[idx]'h2 := by
      simp only [hZListEq]
    rw [List.getElem_map] at hz_idx
    have hxy_idx : ((singleKnotEdges3D P τ k_ray η_ray tc).map
        (fun e => (projXY e.1, projXY e.2)))[idx]'(by simpa using h1) =
        ((skelKnotEdgeIDs tc).map (fun uv =>
          (evalSkelVert P τ k_ray η_ray R tc uv.1,
           evalSkelVert P τ k_ray η_ray R tc uv.2)))[idx]'(by simpa using h3) := by
      simp only [hXYListEq]
    rw [List.getElem_map, List.getElem_map] at hxy_idx
    exact ⟨congrArg Prod.fst hz_idx, congrArg Prod.snd hz_idx,
           congrArg Prod.fst hxy_idx, congrArg Prod.snd hxy_idx⟩
  obtain ⟨hArc, hImg, hLenZ, hLenK, hKnot⟩ := hS2
  
  have hS3 :
      (0 < η_ray / 2 ∧ η_ray / 2 < R) ∧
      (∀ v : SkelVert, ValidSkelVert tc v →
        evalSkelVert P τ k_ray η_ray R tc v ∈ closedSquare2 R) ∧
      (∀ u v : SkelVert, ValidSkelVert tc u → ValidSkelVert tc v →
        evalSkelVert P τ k_ray η_ray R tc u = evalSkelVert P τ k_ray η_ray R tc v → u = v) ∧
      (∀ k₁ k₂ : Fin (skelEdgeIDs tc).length,
        let e₁ := (skelEdgeIDs tc)[k₁.val]'k₁.isLt
        let e₂ := (skelEdgeIDs tc)[k₂.val]'k₂.isLt
        let ev := evalSkelVert P τ k_ray η_ray R tc
        ∀ p ∈ openSegment ℝ (ev e₁.1) (ev e₁.2),
          p ∉ ({ev e₂.1, ev e₂.2} : Set (ℝ × ℝ)) ∧
          (p ∈ openSegment ℝ (ev e₂.1) (ev e₂.2) → k₁ = k₂)) := by
    obtain ⟨_, hN100, hProj, _, _, _, _, hEtaPos, hPbot, hPtop, hEastClear⟩ := hNorm
    obtain ⟨_, _, _, _, hTauMono, hTauPer, _, hOpenInj, hOpenTau, hCrProp⟩ := hProj
    have hNR_pos : (0 : ℝ) < (P.vertices.length : ℝ) := by
      have : 0 < P.vertices.length := by omega
      exact_mod_cast this
    have hCurveHalf : ∀ t : ℝ,
        plCurve P.vertices t ∈ P.image ∧
        |(projXY (plCurve P.vertices t)).1| < R / 2 ∧
        |(projXY (plCurve P.vertices t)).2| < R / 2 := by
      intro t
      have hmem : plCurve P.vertices t ∈ P.image := hUnit.2.1 t
      have hcube := hInHalf hmem
      exact ⟨hmem, hcube 0, hcube 1⟩
    have hEtaHalf : 0 < η_ray / 2 ∧ η_ray / 2 < R := by
      have htop_lt : (projXY (plCurve P.vertices (k_ray : ℝ))).2 < R / 2 :=
        (abs_lt.mp (hCurveHalf (k_ray : ℝ)).2.2).2
      exact ⟨by linarith, by linarith⟩
    have hBoxProps : ∀ b : Fin 6,
        evalBoxVert R η_ray b ∈ closedSquare2 R ∧ |(evalBoxVert R η_ray b).1| = R := by
      intro b
      fin_cases b <;>
        simp [evalBoxVert, closedSquare2, abs_of_pos hR, abs_of_pos hEtaHalf.1, le_of_lt hEtaHalf.2]
    have hSqV : ∀ v : SkelVert, ValidSkelVert tc v →
        evalSkelVert P τ k_ray η_ray R tc v ∈ closedSquare2 R := by
      intro v _
      cases v with
      | crossing r =>
          obtain ⟨_, hx, hy⟩ := hCurveHalf (τ ((mirrorConwayDiagram[r.val]'r.isLt).1 : ℤ))
          dsimp only [evalSkelVert, closedSquare2]
          exact ⟨by linarith, by linarith⟩
      | arcInt a k =>
          obtain ⟨_, hx, hy⟩ := hCurveHalf ((arcParamList P τ k_ray η_ray tc a).getD k 0)
          dsimp only [evalSkelVert, closedSquare2]
          exact ⟨by linarith, by linarith⟩
      | box b => exact (hBoxProps b).1
    have hPtsMono : ∀ (a : ℕ), 1 ≤ a → a ≤ 22 →
        ∀ (i j : ℕ) (hij : i < j) (hj : j < (arcParamList P τ k_ray η_ray tc a).length),
          (arcParamList P τ k_ray η_ray tc a)[i]'(Nat.lt_trans hij hj) <
            (arcParamList P τ k_ray η_ray tc a)[j]'hj := by
      intro a ha1 ha22 i j hij hj
      induction j with
      | zero => omega
      | succ j' ih =>
          have hstep := ((hArc.2 a ha1 ha22).2.2.2.2.1 j' hj).1
          rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
          · exact lt_trans (ih hlt (Nat.lt_of_succ_lt hj)) hstep
          · exact hstep
    have hArcIntParam : ∀ (a k : ℕ), 1 ≤ a → a ≤ 22 → 1 ≤ k → k < arcTotalSegs tc a →
        ∃ hk : k < (arcParamList P τ k_ray η_ray tc a).length,
          (arcParamList P τ k_ray η_ray tc a).getD k 0 = (arcParamList P τ k_ray η_ray tc a)[k]'hk ∧
          (arcParamList P τ k_ray η_ray tc a)[k]'hk ∈ Set.Ioo (τ ((a : ℤ) - 1)) (τ (a : ℤ)) := by
      intro a k ha1 ha22 hk1 hkM
      obtain ⟨hlen, _, hp0, hpL, _, _⟩ := hArc.2 a ha1 ha22
      have hk_lt : k < (arcParamList P τ k_ray η_ray tc a).length := by omega
      have h0_lt : 0 < (arcParamList P τ k_ray η_ray tc a).length := by omega
      have hM_lt : arcTotalSegs tc a < (arcParamList P τ k_ray η_ray tc a).length := by omega
      refine ⟨hk_lt, List.getD_eq_getElem _ 0 hk_lt, ?_, ?_⟩
      · rw [← hp0 h0_lt]
        exact hPtsMono a ha1 ha22 0 k (by omega) hk_lt
      · rw [← hpL hM_lt]
        exact hPtsMono a ha1 ha22 k (arcTotalSegs tc a) hkM hM_lt
    have hTau22 : τ 22 = τ 0 + (P.vertices.length : ℝ) := by
      simpa [mirrorConwayDiagram] using hTauPer 0
    have hOpenArcInj : ∀ (a₁ a₂ : ℕ) (s₁ s₂ : ℝ),
        1 ≤ a₁ → a₁ ≤ 22 → 1 ≤ a₂ → a₂ ≤ 22 →
        s₁ ∈ Set.Ioo (τ ((a₁ : ℤ) - 1)) (τ (a₁ : ℤ)) →
        s₂ ∈ Set.Ioo (τ ((a₂ : ℤ) - 1)) (τ (a₂ : ℤ)) →
        projXY (plCurve P.vertices s₁) = projXY (plCurve P.vertices s₂) →
        a₁ = a₂ ∧ s₁ = s₂ := by
      intro a₁ a₂ s₁ s₂ ha1 ha1_22 ha2 ha2_22 hs1 hs2 heq
      have hs1_lo : τ 0 < s₁ := lt_of_le_of_lt (hTauMono.monotone (by omega)) hs1.1
      have hs1_hi : s₁ < τ 0 + (P.vertices.length : ℝ) :=
        lt_of_lt_of_le hs1.2 (hTau22 ▸ hTauMono.monotone (by omega))
      have hs2_lo : τ 0 < s₂ := lt_of_le_of_lt (hTauMono.monotone (by omega)) hs2.1
      have hs2_hi : s₂ < τ 0 + (P.vertices.length : ℝ) :=
        lt_of_lt_of_le hs2.2 (hTau22 ▸ hTauMono.monotone (by omega))
      obtain ⟨m, hm⟩ := hOpenInj ((a₁ : ℤ) - 1) ((a₂ : ℤ) - 1)
        s₁ ⟨hs1.1, by simpa using hs1.2⟩ s₂ ⟨hs2.1, by simpa using hs2.2⟩ heq
      have hm0 : m = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt hneg)
          nlinarith
        · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpos
          nlinarith
      have hs_eq : s₁ = s₂ := by
        rw [hm0, Int.cast_zero, zero_mul] at hm
        linarith
      refine ⟨?_, hs_eq⟩
      by_contra ha_ne
      rcases lt_or_gt_of_ne ha_ne with hlt | hgt
      · have : τ (a₁ : ℤ) ≤ τ ((a₂ : ℤ) - 1) := hTauMono.monotone (by omega)
        linarith [hs1.2, hs2.1]
      · have : τ (a₂ : ℤ) ≤ τ ((a₁ : ℤ) - 1) := hTauMono.monotone (by omega)
        linarith [hs2.2, hs1.1]
    have hInj : ∀ u v : SkelVert, ValidSkelVert tc u → ValidSkelVert tc v →
        evalSkelVert P τ k_ray η_ray R tc u = evalSkelVert P τ k_ray η_ray R tc v → u = v := by
      intro u v hu hv heq
      cases u with
      | crossing r₁ =>
          cases v with
          | crossing r₂ =>
              congr 1
              by_contra hne
              exact (hCrProp r₁).2.2.1 r₂ (Ne.symm hne) heq
          | arcInt a k =>
              exfalso
              obtain ⟨ha1, ha22, hk1, hkM⟩ := hv
              obtain ⟨hk, hget, hioo⟩ := hArcIntParam a k ha1 ha22 hk1 hkM
              have heq' : projXY (plCurve P.vertices ((arcParamList P τ k_ray η_ray tc a)[k]'hk)) =
                  projXY (plCurve P.vertices (τ ((mirrorConwayDiagram[r₁.val]'r₁.isLt).1 : ℤ))) := by
                dsimp only [evalSkelVert] at heq
                rw [hget] at heq
                exact heq.symm
              exact hOpenTau ((a : ℤ) - 1) ((mirrorConwayDiagram[r₁.val]'r₁.isLt).1 : ℤ)
                _ ⟨hioo.1, by simpa using hioo.2⟩ heq'
          | box b =>
              exfalso
              have hx1 := (hCurveHalf (τ ((mirrorConwayDiagram[r₁.val]'r₁.isLt).1 : ℤ))).2.1
              have hx2 := (hBoxProps b).2
              have heq1 := congrArg Prod.fst heq
              dsimp only [evalSkelVert] at heq1
              rw [heq1, hx2] at hx1
              linarith
      | arcInt a₁ k₁ =>
          cases v with
          | crossing r₂ =>
              exfalso
              obtain ⟨ha1, ha22, hk1, hkM⟩ := hu
              obtain ⟨hk, hget, hioo⟩ := hArcIntParam a₁ k₁ ha1 ha22 hk1 hkM
              have heq' : projXY (plCurve P.vertices ((arcParamList P τ k_ray η_ray tc a₁)[k₁]'hk)) =
                  projXY (plCurve P.vertices (τ ((mirrorConwayDiagram[r₂.val]'r₂.isLt).1 : ℤ))) := by
                dsimp only [evalSkelVert] at heq
                rw [hget] at heq
                exact heq
              exact hOpenTau ((a₁ : ℤ) - 1) ((mirrorConwayDiagram[r₂.val]'r₂.isLt).1 : ℤ)
                _ ⟨hioo.1, by simpa using hioo.2⟩ heq'
          | arcInt a₂ k₂ =>
              obtain ⟨ha1, ha1_22, hk1, hkM1⟩ := hu
              obtain ⟨ha2, ha2_22, hk2, hkM2⟩ := hv
              obtain ⟨hk1_lt, hget1, hioo1⟩ := hArcIntParam a₁ k₁ ha1 ha1_22 hk1 hkM1
              obtain ⟨hk2_lt, hget2, hioo2⟩ := hArcIntParam a₂ k₂ ha2 ha2_22 hk2 hkM2
              have heq' : projXY (plCurve P.vertices ((arcParamList P τ k_ray η_ray tc a₁)[k₁]'hk1_lt)) =
                  projXY (plCurve P.vertices ((arcParamList P τ k_ray η_ray tc a₂)[k₂]'hk2_lt)) := by
                dsimp only [evalSkelVert] at heq
                rw [hget1, hget2] at heq
                exact heq
              obtain ⟨ha_eq, hs_eq⟩ :=
                hOpenArcInj a₁ a₂ _ _ ha1 ha1_22 ha2 ha2_22 hioo1 hioo2 heq'
              subst ha_eq
              congr 1
              by_contra hk_ne
              rcases lt_or_gt_of_ne hk_ne with hlt | hgt
              · exact absurd hs_eq (ne_of_lt (hPtsMono a₁ ha1 ha1_22 k₁ k₂ hlt hk2_lt))
              · exact absurd hs_eq.symm (ne_of_lt (hPtsMono a₁ ha1 ha1_22 k₂ k₁ hgt hk1_lt))
          | box b =>
              exfalso
              have hx1 := (hCurveHalf ((arcParamList P τ k_ray η_ray tc a₁).getD k₁ 0)).2.1
              have hx2 := (hBoxProps b).2
              have heq1 := congrArg Prod.fst heq
              dsimp only [evalSkelVert] at heq1
              rw [heq1, hx2] at hx1
              linarith
      | box b₁ =>
          cases v with
          | crossing r₂ =>
              exfalso
              have hx1 := (hBoxProps b₁).2
              have hx2 := (hCurveHalf (τ ((mirrorConwayDiagram[r₂.val]'r₂.isLt).1 : ℤ))).2.1
              have heq1 := congrArg Prod.fst heq
              dsimp only [evalSkelVert] at heq1
              rw [← heq1, hx1] at hx2
              linarith
          | arcInt a₂ k₂ =>
              exfalso
              have hx1 := (hBoxProps b₁).2
              have hx2 := (hCurveHalf ((arcParamList P τ k_ray η_ray tc a₂).getD k₂ 0)).2.1
              have heq1 := congrArg Prod.fst heq
              dsimp only [evalSkelVert] at heq1
              rw [← heq1, hx1] at hx2
              linarith
          | box b₂ =>
              congr 1
              fin_cases b₁ <;> fin_cases b₂ <;>
                simp [evalSkelVert, evalBoxVert] at heq <;>
                first | rfl | exfalso; linarith
    have hKnotEdgeChar : ∀ e ∈ skelKnotEdgeIDs tc,
        ∃ (a i : ℕ), 1 ≤ a ∧ a ≤ 22 ∧
          ∃ (hiA : i + 1 < (arcVertIDs tc a).length)
            (hiP : i + 1 < (arcParamList P τ k_ray η_ray tc a).length),
            e = ((arcVertIDs tc a)[i]'(Nat.lt_of_succ_lt hiA), (arcVertIDs tc a)[i + 1]'hiA) ∧
            openSegment ℝ (evalSkelVert P τ k_ray η_ray R tc e.1)
              (evalSkelVert P τ k_ray η_ray R tc e.2) =
              (projXY ∘ plCurve P.vertices) '' Set.Ioo
                ((arcParamList P τ k_ray η_ray tc a)[i]'(Nat.lt_of_succ_lt hiP))
                ((arcParamList P τ k_ray η_ray tc a)[i + 1]'hiP) := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨a, ha_mem, he_ch⟩
      rcases List.mem_map.mp ha_mem with ⟨idx, hidx_mem, rfl⟩
      have hidx_lt : idx < 22 := List.mem_range.mp hidx_mem
      have ha1 : 1 ≤ idx + 1 := by omega
      have ha22 : idx + 1 ≤ 22 := by omega
      rcases List.mem_filterMap.mp he_ch with ⟨i, hi_mem, hopt⟩
      have hi_lt_sub : i < (arcVertIDs tc (idx + 1)).length - 1 := List.mem_range.mp hi_mem
      have hiA : i + 1 < (arcVertIDs tc (idx + 1)).length := by omega
      have hiA0 : i < (arcVertIDs tc (idx + 1)).length := by omega
      rw [List.getElem?_eq_getElem hiA0, List.getElem?_eq_getElem hiA] at hopt
      injection hopt with he_eq
      have he_eq' : e = ((arcVertIDs tc (idx + 1))[i]'hiA0, (arcVertIDs tc (idx + 1))[i + 1]'hiA) :=
        he_eq.symm
      obtain ⟨_, hmap_eq, _, _, hcell_arc, _⟩ := hArc.2 (idx + 1) ha1 ha22
      have hlen_eq : (arcVertIDs tc (idx + 1)).length =
          (arcParamList P τ k_ray η_ray tc (idx + 1)).length := by
        have := congrArg List.length hmap_eq
        simpa using this
      have hiP : i + 1 < (arcParamList P τ k_ray η_ray tc (idx + 1)).length := hlen_eq ▸ hiA
      have hiP0 : i < (arcParamList P τ k_ray η_ray tc (idx + 1)).length := Nat.lt_of_succ_lt hiP
      have hev1 : evalSkelVert P τ k_ray η_ray R tc ((arcVertIDs tc (idx + 1))[i]'hiA0) =
          projXY (plCurve P.vertices ((arcParamList P τ k_ray η_ray tc (idx + 1))[i]'hiP0)) := by
        have h1 := congrArg (fun L => L[i]?) hmap_eq
        simp only [List.getElem?_map, List.getElem?_eq_getElem hiA0,
          List.getElem?_eq_getElem hiP0, Option.map_some, Option.some.injEq] at h1
        exact h1
      have hev2 : evalSkelVert P τ k_ray η_ray R tc ((arcVertIDs tc (idx + 1))[i + 1]'hiA) =
          projXY (plCurve P.vertices ((arcParamList P τ k_ray η_ray tc (idx + 1))[i + 1]'hiP)) := by
        have h2 := congrArg (fun L => L[i + 1]?) hmap_eq
        simp only [List.getElem?_map, List.getElem?_eq_getElem hiA,
          List.getElem?_eq_getElem hiP, Option.map_some, Option.some.injEq] at h2
        exact h2
      obtain ⟨hs_lt, m, hm0, hm1⟩ := hcell_arc i hiP
      have hopen := (hUnit.2.2.2.2 m _ _ hm0 hs_lt hm1).2.2
      refine ⟨idx + 1, i, ha1, ha22, hiA, hiP, he_eq', ?_⟩
      rw [he_eq', hev1, hev2, hopen]
    obtain ⟨hq1_lo, hq12, hq2_hi, hqa_get, hqb_get⟩ := hArc.1
    have hKrayAff : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        projXY (plCurve P.vertices ((k_ray : ℝ) + α)) =
          (1 - α) • projXY (plCurve P.vertices (k_ray : ℝ)) +
          α • projXY (plCurve P.vertices ((k_ray : ℝ) + 1)) := by
      obtain ⟨i₀, i₁, _, _, hcell⟩ := hUnit.2.2.2.1 (k_ray : ℤ)
      have h0 : plCurve P.vertices (k_ray : ℝ) = P.vertices[i₀.val]'i₀.isLt := by
        have := hcell (k_ray : ℝ) ⟨by push_cast; linarith, by push_cast; linarith⟩
        simpa using this
      have h1 : plCurve P.vertices ((k_ray : ℝ) + 1) = P.vertices[i₁.val]'i₁.isLt := by
        have hsub : ((k_ray : ℝ) + 1) - ((k_ray : ℤ) : ℝ) = 1 := by push_cast; ring
        have := hcell ((k_ray : ℝ) + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
        rw [hsub, sub_self, zero_smul, one_smul, zero_add] at this
        exact this
      intro α ⟨hα0, hα1⟩
      have hm : (k_ray : ℝ) + α ∈ Set.Icc ((k_ray : ℤ) : ℝ) (((k_ray : ℤ) : ℝ) + 1) :=
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hsub : ((k_ray : ℝ) + α) - ((k_ray : ℤ) : ℝ) = α := by push_cast; ring
      have hc := hcell ((k_ray : ℝ) + α) hm
      rw [hsub, ← h0, ← h1] at hc
      rw [hc]
      ext <;> simp [projXY]
    have hCollarA : ∀ p ∈ openSegment ℝ
        (evalSkelVert P τ k_ray η_ray R tc (SkelVert.arcInt 2 (arc2QaIdx tc)))
        (evalSkelVert P τ k_ray η_ray R tc (SkelVert.box ⟨0, by decide⟩)),
        p.2 = η_ray / 2 ∧ |p.1| < R ∧ |p.2| < R ∧ p ∉ projXY '' P.image := by
      intro p hp
      set p_top := projXY (plCurve P.vertices (k_ray : ℝ))
      set p_bot := projXY (plCurve P.vertices ((k_ray : ℝ) + 1))
      have hΔy : 0 < p_top.2 - p_bot.2 := by linarith
      let α := (p_top.2 - η_ray / 2) / (p_top.2 - p_bot.2)
      have hqa_def : (arc2ParamQaQb P k_ray η_ray).1 = (k_ray : ℝ) + α := rfl
      have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hev_in : evalSkelVert P τ k_ray η_ray R tc (SkelVert.arcInt 2 (arc2QaIdx tc)) =
          (1 - α) • p_top + α • p_bot := by
        dsimp only [evalSkelVert]
        rw [hqa_get, hqa_def]
        exact hKrayAff α hα_mem
      have hy_in : (evalSkelVert P τ k_ray η_ray R tc (SkelVert.arcInt 2 (arc2QaIdx tc))).2 =
          η_ray / 2 := by
        rw [hev_in]
        dsimp only [α, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        field_simp [ne_of_gt hΔy]
        ring
      have hx_in : |(evalSkelVert P τ k_ray η_ray R tc (SkelVert.arcInt 2 (arc2QaIdx tc))).1| < R / 2 :=
        (hCurveHalf ((arcParamList P τ k_ray η_ray tc 2).getD (arc2QaIdx tc) 0)).2.1
      change p ∈ openSegment ℝ _ (R, η_ray / 2) at hp
      rw [openSegment_eq_image] at hp
      rcases hp with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      set q_in := evalSkelVert P τ k_ray η_ray R tc (SkelVert.arcInt 2 (arc2QaIdx tc))
      have hp2 : ((1 - θ) • q_in + θ • (R, η_ray / 2)).2 = η_ray / 2 := by
        simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, hy_in]; ring
      have hx_lo : q_in.1 < ((1 - θ) • q_in + θ • (R, η_ray / 2)).1 := by
        have : q_in.1 < R / 2 := (abs_lt.mp hx_in).2
        simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; nlinarith
      have hx_abs : |((1 - θ) • q_in + θ • (R, η_ray / 2)).1| < R := by
        obtain ⟨h1, h2⟩ := abs_lt.mp hx_in
        simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        rw [abs_lt]; exact ⟨by nlinarith, by nlinarith⟩
      have hy_strip : ((1 - α) • p_top + α • p_bot).2 ∈ Set.Icc (-η_ray) η_ray := by
        rw [← hev_in, hy_in]; exact ⟨by linarith, by linarith⟩
      have hnot_img : ((1 - θ) • q_in + θ • (R, η_ray / 2)) ∉ projXY '' P.image := by
        have hpair : ((1 - θ) • q_in + θ • (R, η_ray / 2)) =
            (((1 - θ) • q_in + θ • (R, η_ray / 2)).1, ((1 - α) • p_top + α • p_bot).2) := by
          ext
          · rfl
          · rw [hp2, ← hev_in, hy_in]
        rw [hpair]
        exact hEastClear α hα_mem hy_strip _ (hev_in ▸ hx_lo)
      exact ⟨hp2, hx_abs, by rw [hp2, abs_of_pos hEtaHalf.1]; exact hEtaHalf.2, hnot_img⟩
    have hCollarB : ∀ p ∈ openSegment ℝ
        (evalSkelVert P τ k_ray η_ray R tc (SkelVert.arcInt 2 (arc2QbIdx tc)))
        (evalSkelVert P τ k_ray η_ray R tc (SkelVert.box ⟨5, by decide⟩)),
        p.2 = -(η_ray / 2) ∧ |p.1| < R ∧ |p.2| < R ∧ p ∉ projXY '' P.image := by
      intro p hp
      set p_top := projXY (plCurve P.vertices (k_ray : ℝ))
      set p_bot := projXY (plCurve P.vertices ((k_ray : ℝ) + 1))
      have hΔy : 0 < p_top.2 - p_bot.2 := by linarith
      let α := (p_top.2 + η_ray / 2) / (p_top.2 - p_bot.2)
      have hqb_def : (arc2ParamQaQb P k_ray η_ray).2 = (k_ray : ℝ) + α := rfl
      have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hev_in : evalSkelVert P τ k_ray η_ray R tc (SkelVert.arcInt 2 (arc2QbIdx tc)) =
          (1 - α) • p_top + α • p_bot := by
        dsimp only [evalSkelVert]
        rw [hqb_get, hqb_def]
        exact hKrayAff α hα_mem
      have hy_in : (evalSkelVert P τ k_ray η_ray R tc (SkelVert.arcInt 2 (arc2QbIdx tc))).2 =
          -(η_ray / 2) := by
        rw [hev_in]
        dsimp only [α, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        field_simp [ne_of_gt hΔy]
        ring
      have hx_in : |(evalSkelVert P τ k_ray η_ray R tc (SkelVert.arcInt 2 (arc2QbIdx tc))).1| < R / 2 :=
        (hCurveHalf ((arcParamList P τ k_ray η_ray tc 2).getD (arc2QbIdx tc) 0)).2.1
      change p ∈ openSegment ℝ _ (R, -(η_ray / 2)) at hp
      rw [openSegment_eq_image] at hp
      rcases hp with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      set q_in := evalSkelVert P τ k_ray η_ray R tc (SkelVert.arcInt 2 (arc2QbIdx tc))
      have hp2 : ((1 - θ) • q_in + θ • (R, -(η_ray / 2))).2 = -(η_ray / 2) := by
        simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, hy_in]; ring
      have hx_lo : q_in.1 < ((1 - θ) • q_in + θ • (R, -(η_ray / 2))).1 := by
        have : q_in.1 < R / 2 := (abs_lt.mp hx_in).2
        simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; nlinarith
      have hx_abs : |((1 - θ) • q_in + θ • (R, -(η_ray / 2))).1| < R := by
        obtain ⟨h1, h2⟩ := abs_lt.mp hx_in
        simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        rw [abs_lt]; exact ⟨by nlinarith, by nlinarith⟩
      have hy_strip : ((1 - α) • p_top + α • p_bot).2 ∈ Set.Icc (-η_ray) η_ray := by
        rw [← hev_in, hy_in]; exact ⟨by linarith, by linarith⟩
      have hnot_img : ((1 - θ) • q_in + θ • (R, -(η_ray / 2))) ∉ projXY '' P.image := by
        have hpair : ((1 - θ) • q_in + θ • (R, -(η_ray / 2))) =
            (((1 - θ) • q_in + θ • (R, -(η_ray / 2))).1, ((1 - α) • p_top + α • p_bot).2) := by
          ext
          · rfl
          · rw [hp2, ← hev_in, hy_in]
        rw [hpair]
        exact hEastClear α hα_mem hy_strip _ (hev_in ▸ hx_lo)
      exact ⟨hp2, hx_abs, by rw [hp2, abs_neg, abs_of_pos hEtaHalf.1]; exact hEtaHalf.2, hnot_img⟩
    have hVertInImgOrBox : ∀ v : SkelVert,
        (evalSkelVert P τ k_ray η_ray R tc v ∈ projXY '' P.image ∧
          |(evalSkelVert P τ k_ray η_ray R tc v).1| < R / 2 ∧
          |(evalSkelVert P τ k_ray η_ray R tc v).2| < R / 2) ∨
        (∃ b : Fin 6, v = SkelVert.box b ∧
          evalSkelVert P τ k_ray η_ray R tc v = evalBoxVert R η_ray b ∧
          |(evalSkelVert P τ k_ray η_ray R tc v).1| = R) := by
      intro v
      cases v with
      | crossing r =>
          obtain ⟨hm, hx, hy⟩ := hCurveHalf (τ ((mirrorConwayDiagram[r.val]'r.isLt).1 : ℤ))
          exact Or.inl ⟨⟨_, hm, rfl⟩, hx, hy⟩
      | arcInt a k =>
          obtain ⟨hm, hx, hy⟩ := hCurveHalf ((arcParamList P τ k_ray η_ray tc a).getD k 0)
          exact Or.inl ⟨⟨_, hm, rfl⟩, hx, hy⟩
      | box b =>
          exact Or.inr ⟨b, rfl, rfl, (hBoxProps b).2⟩
    let boxEdges : List (SkelVert × SkelVert) :=
      [(SkelVert.box ⟨5, by decide⟩, SkelVert.box ⟨0, by decide⟩),
       (SkelVert.box ⟨0, by decide⟩, SkelVert.box ⟨1, by decide⟩),
       (SkelVert.box ⟨1, by decide⟩, SkelVert.box ⟨2, by decide⟩),
       (SkelVert.box ⟨2, by decide⟩, SkelVert.box ⟨3, by decide⟩),
       (SkelVert.box ⟨3, by decide⟩, SkelVert.box ⟨4, by decide⟩),
       (SkelVert.box ⟨4, by decide⟩, SkelVert.box ⟨5, by decide⟩)]
    have hBoxEdgeCases : ∀ e ∈ boxEdges, ∀ p ∈ openSegment ℝ
        (evalSkelVert P τ k_ray η_ray R tc e.1)
        (evalSkelVert P τ k_ray η_ray R tc e.2),
        (e = (SkelVert.box ⟨5, by decide⟩, SkelVert.box ⟨0, by decide⟩) ∧
          p.1 = R ∧ -(η_ray / 2) < p.2 ∧ p.2 < η_ray / 2) ∨
        (e = (SkelVert.box ⟨0, by decide⟩, SkelVert.box ⟨1, by decide⟩) ∧
          p.1 = R ∧ η_ray / 2 < p.2 ∧ p.2 < R) ∨
        (e = (SkelVert.box ⟨1, by decide⟩, SkelVert.box ⟨2, by decide⟩) ∧
          -R < p.1 ∧ p.1 < R ∧ p.2 = R) ∨
        (e = (SkelVert.box ⟨2, by decide⟩, SkelVert.box ⟨3, by decide⟩) ∧
          p.1 = -R ∧ -R < p.2 ∧ p.2 < R) ∨
        (e = (SkelVert.box ⟨3, by decide⟩, SkelVert.box ⟨4, by decide⟩) ∧
          -R < p.1 ∧ p.1 < R ∧ p.2 = -R) ∨
        (e = (SkelVert.box ⟨4, by decide⟩, SkelVert.box ⟨5, by decide⟩) ∧
          p.1 = R ∧ -R < p.2 ∧ p.2 < -(η_ray / 2)) := by
      intro e he p hp
      simp only [boxEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [openSegment_eq_image] at hp; rcases hp with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        simp only [evalSkelVert, evalBoxVert, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, smul_eq_mul]
        exact Or.inl ⟨trivial, by ring, by nlinarith [hEtaHalf.1], by nlinarith [hEtaHalf.1]⟩
      · rw [openSegment_eq_image] at hp; rcases hp with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        simp only [evalSkelVert, evalBoxVert, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, smul_eq_mul]
        exact Or.inr (Or.inl ⟨trivial, by ring, by nlinarith [hEtaHalf.2], by nlinarith [hEtaHalf.2]⟩)
      · rw [openSegment_eq_image] at hp; rcases hp with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        simp only [evalSkelVert, evalBoxVert, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, smul_eq_mul]
        exact Or.inr (Or.inr (Or.inl ⟨trivial, by nlinarith, by nlinarith, by ring⟩))
      · rw [openSegment_eq_image] at hp; rcases hp with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        simp only [evalSkelVert, evalBoxVert, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, smul_eq_mul]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, by ring, by nlinarith, by nlinarith⟩)))
      · rw [openSegment_eq_image] at hp; rcases hp with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        simp only [evalSkelVert, evalBoxVert, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, smul_eq_mul]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, by nlinarith, by nlinarith, by ring⟩))))
      · rw [openSegment_eq_image] at hp; rcases hp with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        simp only [evalSkelVert, evalBoxVert, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, smul_eq_mul]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨trivial, by ring, by nlinarith [hEtaHalf.2], by nlinarith [hEtaHalf.2]⟩))))
    have hBoxEdgeOpen : ∀ e ∈ boxEdges, ∀ p ∈ openSegment ℝ
        (evalSkelVert P τ k_ray η_ray R tc e.1)
        (evalSkelVert P τ k_ray η_ray R tc e.2),
        (|p.1| = R ∨ |p.2| = R) ∧
        (∀ b : Fin 6, p ≠ evalBoxVert R η_ray b) ∧
        (∀ e' ∈ boxEdges, p ∈ openSegment ℝ
          (evalSkelVert P τ k_ray η_ray R tc e'.1)
          (evalSkelVert P τ k_ray η_ray R tc e'.2) → e = e') := by
      intro e he p hp
      have hp_cases := hBoxEdgeCases e he p hp
      have hbdry : |p.1| = R ∨ |p.2| = R := by
        rcases hp_cases with ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, _, _, h2⟩ |
            ⟨_, h1, _, _⟩ | ⟨_, _, _, h2⟩ | ⟨_, h1, _, _⟩
        · exact Or.inl (by rw [h1, abs_of_pos hR])
        · exact Or.inl (by rw [h1, abs_of_pos hR])
        · exact Or.inr (by rw [h2, abs_of_pos hR])
        · exact Or.inl (by rw [h1, abs_neg, abs_of_pos hR])
        · exact Or.inr (by rw [h2, abs_neg, abs_of_pos hR])
        · exact Or.inl (by rw [h1, abs_of_pos hR])
      have hnot_box : ∀ b : Fin 6, p ≠ evalBoxVert R η_ray b := by
        intro b hb_eq
        have h1 := congrArg Prod.fst hb_eq
        have h2 := congrArg Prod.snd hb_eq
        fin_cases b <;> simp only [evalBoxVert] at h1 h2 <;>
          (rcases hp_cases with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ |
              ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> linarith)
      refine ⟨hbdry, hnot_box, ?_⟩
      intro e' he' hp'
      have hp'_cases := hBoxEdgeCases e' he' p hp'
      rcases hp_cases with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ |
          ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;>
        (rcases hp'_cases with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ |
            ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;>
          first | rfl | exfalso; linarith)
    have hSkelSplit : ∀ e ∈ skelEdgeIDs tc,
        e ∈ skelKnotEdgeIDs tc ∨
        e = (SkelVert.arcInt 2 (arc2QaIdx tc), SkelVert.box ⟨0, by decide⟩) ∨
        e = (SkelVert.arcInt 2 (arc2QbIdx tc), SkelVert.box ⟨5, by decide⟩) ∨
        e ∈ boxEdges := by
      intro e he
      rcases List.mem_append.mp he with hk | hc
      · exact Or.inl hk
      · change e ∈ (SkelVert.arcInt 2 (arc2QaIdx tc), SkelVert.box ⟨0, by decide⟩) ::
          (SkelVert.arcInt 2 (arc2QbIdx tc), SkelVert.box ⟨5, by decide⟩) :: boxEdges at hc
        rcases List.mem_cons.mp hc with h1 | hrest1
        · exact Or.inr (Or.inl h1)
        · rcases List.mem_cons.mp hrest1 with h2 | hrest2
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr hrest2))
    have hArcSegInIoo : ∀ (a i : ℕ), 1 ≤ a → a ≤ 22 →
        ∀ (hiP : i + 1 < (arcParamList P τ k_ray η_ray tc a).length) (s : ℝ),
        s ∈ Set.Ioo ((arcParamList P τ k_ray η_ray tc a)[i]'(Nat.lt_of_succ_lt hiP))
          ((arcParamList P τ k_ray η_ray tc a)[i + 1]'hiP) →
        s ∈ Set.Ioo (τ ((a : ℤ) - 1)) (τ (a : ℤ)) := by
      intro a i ha1 ha22 hiP s ⟨hs_lo, hs_hi⟩
      obtain ⟨hlen, _, hp0, hpL, _, _⟩ := hArc.2 a ha1 ha22
      have hiP0 : i < (arcParamList P τ k_ray η_ray tc a).length := Nat.lt_of_succ_lt hiP
      have h0_lt : 0 < (arcParamList P τ k_ray η_ray tc a).length := by omega
      have hM_lt : arcTotalSegs tc a < (arcParamList P τ k_ray η_ray tc a).length := by omega
      have h0_le : (arcParamList P τ k_ray η_ray tc a)[0]'h0_lt ≤
          (arcParamList P τ k_ray η_ray tc a)[i]'hiP0 := by
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · exact le_refl _
        · exact le_of_lt (hPtsMono a ha1 ha22 0 i hipos hiP0)
      have hi1_le : (arcParamList P τ k_ray η_ray tc a)[i + 1]'hiP ≤
          (arcParamList P τ k_ray η_ray tc a)[arcTotalSegs tc a]'hM_lt := by
        rcases lt_or_eq_of_le (show i + 1 ≤ arcTotalSegs tc a by omega) with hlt | heq
        · exact le_of_lt (hPtsMono a ha1 ha22 (i + 1) (arcTotalSegs tc a) hlt hM_lt)
        · simp only [heq]; exact le_refl _
      exact ⟨lt_of_le_of_lt (hp0 h0_lt ▸ h0_le) hs_lo,
             lt_of_lt_of_le hs_hi (hpL hM_lt ▸ hi1_le)⟩
    have hOpenProp : ∀ k₁ k₂ : Fin (skelEdgeIDs tc).length,
        let e₁ := (skelEdgeIDs tc)[k₁.val]'k₁.isLt
        let e₂ := (skelEdgeIDs tc)[k₂.val]'k₂.isLt
        let ev := evalSkelVert P τ k_ray η_ray R tc
        ∀ p ∈ openSegment ℝ (ev e₁.1) (ev e₁.2),
          p ∉ ({ev e₂.1, ev e₂.2} : Set (ℝ × ℝ)) ∧
          (p ∈ openSegment ℝ (ev e₂.1) (ev e₂.2) → k₁ = k₂) := by
      intro k₁ k₂
      dsimp only
      set e₁ := (skelEdgeIDs tc)[k₁.val]'k₁.isLt
      set e₂ := (skelEdgeIDs tc)[k₂.val]'k₂.isLt
      intro p hp1
      have he1_mem : e₁ ∈ skelEdgeIDs tc := List.getElem_mem _
      have he2_mem : e₂ ∈ skelEdgeIDs tc := List.getElem_mem _
      obtain ⟨hv2_1, hv2_2, _⟩ := hComb.1 e₂ he2_mem
      have hAvoidVert : ∀ v : SkelVert, ValidSkelVert tc v →
          p ≠ evalSkelVert P τ k_ray η_ray R tc v := by
        intro v hv hpv
        rcases hSkelSplit e₁ he1_mem with hk1 | he1a | he1b | hb1
        · obtain ⟨a, i, ha1, ha22, _, hiP, _, hopen1⟩ := hKnotEdgeChar e₁ hk1
          have hp1' := hp1
          rw [hopen1] at hp1'
          rcases hp1' with ⟨s, hs_seg, hp_eq⟩
          have hs_arc := hArcSegInIoo a i ha1 ha22 hiP s hs_seg
          have hiP0 : i < (arcParamList P τ k_ray η_ray tc a).length := Nat.lt_of_succ_lt hiP
          cases v with
          | crossing r =>
              have heq' : projXY (plCurve P.vertices s) =
                  projXY (plCurve P.vertices (τ ((mirrorConwayDiagram[r.val]'r.isLt).1 : ℤ))) :=
                hp_eq.trans hpv
              exact hOpenTau ((a : ℤ) - 1) ((mirrorConwayDiagram[r.val]'r.isLt).1 : ℤ)
                s ⟨hs_arc.1, by simpa using hs_arc.2⟩ heq'
          | arcInt a₂ k₂ =>
              obtain ⟨ha2_1, ha2_22, hk2_1, hk2_M⟩ := hv
              obtain ⟨hk2_lt, hget2, hioo2⟩ := hArcIntParam a₂ k₂ ha2_1 ha2_22 hk2_1 hk2_M
              have heq' : projXY (plCurve P.vertices s) =
                  projXY (plCurve P.vertices ((arcParamList P τ k_ray η_ray tc a₂)[k₂]'hk2_lt)) := by
                have htmp := hp_eq.trans hpv
                dsimp only [Function.comp_apply, evalSkelVert] at htmp
                rw [hget2] at htmp
                exact htmp
              obtain ⟨ha_eq, hs_eq⟩ :=
                hOpenArcInj a a₂ s _ ha1 ha22 ha2_1 ha2_22 hs_arc hioo2 heq'
              subst ha_eq
              rcases le_or_gt k₂ i with hle | hgt
              · have h_le : (arcParamList P τ k_ray η_ray tc a)[k₂]'hk2_lt ≤
                    (arcParamList P τ k_ray η_ray tc a)[i]'hiP0 := by
                  rcases lt_or_eq_of_le hle with hlt | rfl
                  · exact le_of_lt (hPtsMono a ha1 ha22 k₂ i hlt hiP0)
                  · exact le_refl _
                linarith [hs_seg.1]
              · have h_ge : (arcParamList P τ k_ray η_ray tc a)[i + 1]'hiP ≤
                    (arcParamList P τ k_ray η_ray tc a)[k₂]'hk2_lt := by
                  rcases lt_or_eq_of_le (show i + 1 ≤ k₂ by omega) with hlt | heq
                  · exact le_of_lt (hPtsMono a ha1 ha22 (i + 1) k₂ hlt hk2_lt)
                  · simp only [heq]; exact le_refl _
                linarith [hs_seg.2]
          | box b =>
              have hx1 := (hCurveHalf s).2.1
              have hx2 := (hBoxProps b).2
              have heq1 := congrArg Prod.fst (hp_eq.trans hpv)
              dsimp only [Function.comp_apply, evalSkelVert] at heq1
              rw [heq1, hx2] at hx1
              linarith
        · have hp1' : p ∈ openSegment ℝ
              (evalSkelVert P τ k_ray η_ray R tc (SkelVert.arcInt 2 (arc2QaIdx tc)))
              (evalSkelVert P τ k_ray η_ray R tc (SkelVert.box ⟨0, by decide⟩)) := by
            simpa only [he1a] using hp1
          obtain ⟨_, hx_lt, _, hnot_img⟩ := hCollarA p hp1'
          rcases hVertInImgOrBox v with ⟨himg, _, _⟩ | ⟨b, _, _, hbx⟩
          · exact hnot_img (hpv ▸ himg)
          · rw [hpv, hbx] at hx_lt; linarith
        · have hp1' : p ∈ openSegment ℝ
              (evalSkelVert P τ k_ray η_ray R tc (SkelVert.arcInt 2 (arc2QbIdx tc)))
              (evalSkelVert P τ k_ray η_ray R tc (SkelVert.box ⟨5, by decide⟩)) := by
            simpa only [he1b] using hp1
          obtain ⟨_, hx_lt, _, hnot_img⟩ := hCollarB p hp1'
          rcases hVertInImgOrBox v with ⟨himg, _, _⟩ | ⟨b, _, _, hbx⟩
          · exact hnot_img (hpv ▸ himg)
          · rw [hpv, hbx] at hx_lt; linarith
        · obtain ⟨hbdry, hnot_box, _⟩ := hBoxEdgeOpen e₁ hb1 p hp1
          rcases hVertInImgOrBox v with ⟨_, hx, hy⟩ | ⟨b, _, hbev, _⟩
          · rw [← hpv] at hx hy
            rcases hbdry with h1 | h2 <;> linarith
          · exact hnot_box b (hpv.trans hbev)
      refine ⟨?_, ?_⟩
      · rintro (h | h)
        · exact hAvoidVert e₂.1 hv2_1 h
        · exact hAvoidVert e₂.2 hv2_2 (Set.mem_singleton_iff.mp h)
      · intro hp2
        suffices he_eq : e₁ = e₂ by
          exact hComb.2.1 k₁ k₂ (Or.inl he_eq)
        have hRegion : ∀ e ∈ skelEdgeIDs tc,
            p ∈ openSegment ℝ (evalSkelVert P τ k_ray η_ray R tc e.1)
              (evalSkelVert P τ k_ray η_ray R tc e.2) →
            (e ∈ skelKnotEdgeIDs tc → p ∈ projXY '' P.image ∧ |p.1| < R / 2 ∧ |p.2| < R / 2) ∧
            (e = (SkelVert.arcInt 2 (arc2QaIdx tc), SkelVert.box ⟨0, by decide⟩) →
              p.2 = η_ray / 2 ∧ |p.1| < R ∧ |p.2| < R ∧ p ∉ projXY '' P.image) ∧
            (e = (SkelVert.arcInt 2 (arc2QbIdx tc), SkelVert.box ⟨5, by decide⟩) →
              p.2 = -(η_ray / 2) ∧ |p.1| < R ∧ |p.2| < R ∧ p ∉ projXY '' P.image) ∧
            (e ∈ boxEdges → |p.1| = R ∨ |p.2| = R) := by
          intro e _ hpe
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro hk
            obtain ⟨a, i, _, _, _, _, _, hopen⟩ := hKnotEdgeChar e hk
            rw [hopen] at hpe
            rcases hpe with ⟨s, _, rfl⟩
            obtain ⟨hm, hx, hy⟩ := hCurveHalf s
            exact ⟨⟨_, hm, rfl⟩, hx, hy⟩
          · rintro rfl; exact hCollarA p hpe
          · rintro rfl; exact hCollarB p hpe
          · intro hb; exact (hBoxEdgeOpen e hb p hpe).1
        obtain ⟨rK1, rEa1, rEb1, rB1⟩ := hRegion e₁ he1_mem hp1
        obtain ⟨rK2, rEa2, rEb2, rB2⟩ := hRegion e₂ he2_mem hp2
        rcases hSkelSplit e₁ he1_mem with hk1 | he1a | he1b | hb1 <;>
          rcases hSkelSplit e₂ he2_mem with hk2 | he2a | he2b | hb2
        · obtain ⟨a₁, i₁, ha1_1, ha1_22, _, hiP1, he1_eq, hopen1⟩ := hKnotEdgeChar e₁ hk1
          obtain ⟨a₂, i₂, ha2_1, ha2_22, _, hiP2, he2_eq, hopen2⟩ := hKnotEdgeChar e₂ hk2
          rw [hopen1] at hp1
          rw [hopen2] at hp2
          rcases hp1 with ⟨s₁, hs1_seg, hp1_eq⟩
          rcases hp2 with ⟨s₂, hs2_seg, hp2_eq⟩
          have hs1_arc := hArcSegInIoo a₁ i₁ ha1_1 ha1_22 hiP1 s₁ hs1_seg
          have hs2_arc := hArcSegInIoo a₂ i₂ ha2_1 ha2_22 hiP2 s₂ hs2_seg
          obtain ⟨ha_eq, hs_eq⟩ := hOpenArcInj a₁ a₂ s₁ s₂ ha1_1 ha1_22 ha2_1 ha2_22
            hs1_arc hs2_arc (hp1_eq.trans hp2_eq.symm)
          subst ha_eq
          have hi_eq : i₁ = i₂ := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hle : (arcParamList P τ k_ray η_ray tc a₁)[i₁ + 1]'hiP1 ≤
                  (arcParamList P τ k_ray η_ray tc a₁)[i₂]'(Nat.lt_of_succ_lt hiP2) := by
                rcases lt_or_eq_of_le (show i₁ + 1 ≤ i₂ by omega) with hlt' | heq'
                · exact le_of_lt (hPtsMono a₁ ha1_1 ha1_22 (i₁ + 1) i₂ hlt' (Nat.lt_of_succ_lt hiP2))
                · simp only [heq']; exact le_refl _
              linarith [hs1_seg.2, hs2_seg.1]
            · have hle : (arcParamList P τ k_ray η_ray tc a₁)[i₂ + 1]'hiP2 ≤
                  (arcParamList P τ k_ray η_ray tc a₁)[i₁]'(Nat.lt_of_succ_lt hiP1) := by
                rcases lt_or_eq_of_le (show i₂ + 1 ≤ i₁ by omega) with hlt' | heq'
                · exact le_of_lt (hPtsMono a₁ ha1_1 ha1_22 (i₂ + 1) i₁ hlt' (Nat.lt_of_succ_lt hiP1))
                · simp only [heq']; exact le_refl _
              linarith [hs2_seg.2, hs1_seg.1]
          subst hi_eq
          rw [he1_eq, he2_eq]
        · exfalso; exact (rEa2 he2a).2.2.2 (rK1 hk1).1
        · exfalso; exact (rEb2 he2b).2.2.2 (rK1 hk1).1
        · exfalso; obtain ⟨_, hx, hy⟩ := rK1 hk1; rcases rB2 hb2 with h | h <;> linarith
        · exfalso; exact (rEa1 he1a).2.2.2 (rK2 hk2).1
        · rw [he1a, he2a]
        · exfalso; linarith [(rEa1 he1a).1, (rEb2 he2b).1, hEtaHalf.1]
        · exfalso; obtain ⟨_, hx, hy, _⟩ := rEa1 he1a; rcases rB2 hb2 with h | h <;> linarith
        · exfalso; exact (rEb1 he1b).2.2.2 (rK2 hk2).1
        · exfalso; linarith [(rEb1 he1b).1, (rEa2 he2a).1, hEtaHalf.1]
        · rw [he1b, he2b]
        · exfalso; obtain ⟨_, hx, hy, _⟩ := rEb1 he1b; rcases rB2 hb2 with h | h <;> linarith
        · exfalso; obtain ⟨_, hx, hy⟩ := rK2 hk2; rcases rB1 hb1 with h | h <;> linarith
        · exfalso; obtain ⟨_, hx, hy, _⟩ := rEa2 he2a; rcases rB1 hb1 with h | h <;> linarith
        · exfalso; obtain ⟨_, hx, hy, _⟩ := rEb2 he2b; rcases rB1 hb1 with h | h <;> linarith
        · exact (hBoxEdgeOpen e₁ hb1 p hp1).2.2 e₂ hb2 hp2
    exact ⟨hEtaHalf, hSqV, hInj, hOpenProp⟩
  obtain ⟨hEta, hSqV, hInj, hOpen⟩ := hS3
  
  have hSimp : ∀ f : Fin 14, IsSimplePoly2D (singleFacePoly2D P τ k_ray η_ray R tc f) := by
    let ev := evalSkelVert P τ k_ray η_ray R tc
    intro f
    change IsSimplePoly2D ((polyVertIDs tc f).map ev)
    obtain ⟨hM3, hNodupL, hValidL, hEdgeL⟩ := hComb.2.2.1 f
    set L := polyVertIDs tc f
    set Q := L.map ev
    have hQ_len : Q.length = L.length := List.length_map _
    have hQ3 : 3 ≤ Q.length := by omega
    have hQ_pos : 0 < Q.length := by omega
    have hNodupQ : Q.Nodup := by
      refine List.Nodup.map_on ?_ hNodupL
      intro u hu v hv heq
      exact hInj u v (hValidL u hu) (hValidL v hv) heq
    have hSegSub : ∀ (a b : ℕ) (ha : a < Q.length) (hb : b < Q.length),
        ¬ ((a = b ∧ (a + 1) % Q.length = (b + 1) % Q.length) ∨
           (a = (b + 1) % Q.length ∧ (a + 1) % Q.length = b)) →
        segment ℝ (Q[a]'ha) (Q[(a + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) ∩
          segment ℝ (Q[b]'hb) (Q[(b + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) ⊆
          ({Q[a]'ha, Q[(a + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)} : Set (ℝ × ℝ)) ∩
            ({Q[b]'hb, Q[(b + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)} : Set (ℝ × ℝ)) := by
      intro a b ha hb h_not_same
      have haL : a < L.length := by omega
      have hbL : b < L.length := by omega
      have ha1 : (a + 1) % Q.length < Q.length := Nat.mod_lt _ hQ_pos
      have hb1 : (b + 1) % Q.length < Q.length := Nat.mod_lt _ hQ_pos
      have ha1L : (a + 1) % Q.length < L.length := by omega
      have hb1L : (b + 1) % Q.length < L.length := by omega
      have hmem_a : (L[a]'haL, L[(a + 1) % Q.length]'ha1L) ∈ skelEdgeIDs tc ∨
          (L[(a + 1) % Q.length]'ha1L, L[a]'haL) ∈ skelEdgeIDs tc := by
        simpa only [hQ_len] using hEdgeL ⟨a, haL⟩
      have hmem_b : (L[b]'hbL, L[(b + 1) % Q.length]'hb1L) ∈ skelEdgeIDs tc ∨
          (L[(b + 1) % Q.length]'hb1L, L[b]'hbL) ∈ skelEdgeIDs tc := by
        simpa only [hQ_len] using hEdgeL ⟨b, hbL⟩
      have hex_k : ∀ (x y : ℕ) (hx : x < Q.length) (hy : y < Q.length)
          (hxL : x < L.length) (hyL : y < L.length),
          ((L[x]'hxL, L[y]'hyL) ∈ skelEdgeIDs tc ∨ (L[y]'hyL, L[x]'hxL) ∈ skelEdgeIDs tc) →
          ∃ k : Fin (skelEdgeIDs tc).length,
            let ek := (skelEdgeIDs tc)[k.val]'k.isLt
            (ek = (L[x]'hxL, L[y]'hyL) ∨ ek = (L[y]'hyL, L[x]'hxL)) ∧
            openSegment ℝ (ev ek.1) (ev ek.2) = openSegment ℝ (Q[x]'hx) (Q[y]'hy) ∧
            ({ev ek.1, ev ek.2} : Set (ℝ × ℝ)) = ({Q[x]'hx, Q[y]'hy} : Set (ℝ × ℝ)) := by
        intro x y hx hy hxL hyL hmem
        have hQx : Q[x]'hx = ev (L[x]'hxL) := List.getElem_map _
        have hQy : Q[y]'hy = ev (L[y]'hyL) := List.getElem_map _
        rcases hmem with hm | hm
        · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hm
          refine ⟨⟨idx, hidx⟩, Or.inl hget, ?_, ?_⟩
          · simp [hget, hQx, hQy]
          · simp [hget, hQx, hQy]
        · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hm
          refine ⟨⟨idx, hidx⟩, Or.inr hget, ?_, ?_⟩
          · simp [hget, hQx, hQy, openSegment_symm]
          · ext z; simp [hget, hQx, hQy, or_comm]
      obtain ⟨ka, hka_eq, hka_open, hka_end⟩ := hex_k a ((a + 1) % Q.length) ha ha1 haL ha1L hmem_a
      obtain ⟨kb, hkb_eq, hkb_open, hkb_end⟩ := hex_k b ((b + 1) % Q.length) hb hb1 hbL hb1L hmem_b
      have hka_ne_kb : ka ≠ kb := by
        intro h_eq
        subst h_eq
        have hinj := fun {u v : ℕ} {hu : u < L.length} {hv : v < L.length} =>
          (List.Nodup.getElem_inj_iff hNodupL (hi := hu) (hj := hv)).mp
        rcases hka_eq with ha_e | ha_e <;> rcases hkb_eq with hb_e | hb_e
        · rw [ha_e] at hb_e
          injection hb_e with h1 h2
          exact h_not_same (Or.inl ⟨hinj h1, hinj h2⟩)
        · rw [ha_e] at hb_e
          injection hb_e with h1 h2
          exact h_not_same (Or.inr ⟨hinj h1, hinj h2⟩)
        · rw [ha_e] at hb_e
          injection hb_e with h1 h2
          exact h_not_same (Or.inr ⟨hinj h2, hinj h1⟩)
        · rw [ha_e] at hb_e
          injection hb_e with h1 h2
          exact h_not_same (Or.inl ⟨hinj h2, hinj h1⟩)
      rintro p ⟨hpa, hpb⟩
      rw [← insert_endpoints_openSegment ℝ] at hpa hpb
      have hnot_oa : p ∉ openSegment ℝ (Q[a]'ha) (Q[(a + 1) % Q.length]'ha1) := by
        intro hoa
        rw [← hka_open] at hoa
        obtain ⟨hnot_end_b, hov⟩ := hOpen ka kb p hoa
        rw [hkb_end] at hnot_end_b
        rw [hkb_open] at hov
        rcases hpb with rfl | rfl | hob
        · exact hnot_end_b (Set.mem_insert _ _)
        · exact hnot_end_b (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        · exact hka_ne_kb (hov hob)
      have hnot_ob : p ∉ openSegment ℝ (Q[b]'hb) (Q[(b + 1) % Q.length]'hb1) := by
        intro hob
        rw [← hkb_open] at hob
        obtain ⟨hnot_end_a, hov⟩ := hOpen kb ka p hob
        rw [hka_end] at hnot_end_a
        rw [hka_open] at hov
        rcases hpa with rfl | rfl | hoa
        · exact hnot_end_a (Set.mem_insert _ _)
        · exact hnot_end_a (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        · exact hka_ne_kb.symm (hov hoa)
      have hpa_end : p ∈ ({Q[a]'ha, Q[(a + 1) % Q.length]'ha1} : Set (ℝ × ℝ)) := by
        rcases hpa with rfl | rfl | hoa
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
        · exact False.elim (hnot_oa hoa)
      have hpb_end : p ∈ ({Q[b]'hb, Q[(b + 1) % Q.length]'hb1} : Set (ℝ × ℝ)) := by
        rcases hpb with rfl | rfl | hob
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
        · exact False.elim (hnot_ob hob)
      exact ⟨hpa_end, hpb_end⟩
    have hMod1Ne : ∀ x : ℕ, x < Q.length → x ≠ (x + 1) % Q.length := by
      intro x hx
      rcases lt_or_eq_of_le (show x + 1 ≤ Q.length by omega) with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [heq, Nat.mod_self]; omega
    have hMod2Ne : ∀ x : ℕ, x < Q.length → x ≠ (x + 2) % Q.length := by
      intro x hx
      by_cases hlt : x + 2 < Q.length
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hsub : (x + 2) % Q.length = x + 2 - Q.length := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub]; omega
    refine ⟨hQ3, ?_, ?_, ?_⟩
    · intro i heq
      exact hMod1Ne i.val i.isLt ((List.Nodup.getElem_inj_iff hNodupQ).mp heq)
    · intro i p hp
      have hi1 : (i.val + 1) % Q.length < Q.length := Nat.mod_lt _ hQ_pos
      have hi1_succ : ((i.val + 1) % Q.length + 1) % Q.length = (i.val + 2) % Q.length := by
        rw [Nat.mod_add_mod]
      have hnot : ¬ ((i.val = (i.val + 1) % Q.length ∧
            (i.val + 1) % Q.length = ((i.val + 1) % Q.length + 1) % Q.length) ∨
          (i.val = ((i.val + 1) % Q.length + 1) % Q.length ∧
            (i.val + 1) % Q.length = (i.val + 1) % Q.length)) := by
        rw [hi1_succ]
        rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact hMod1Ne i.val i.isLt h1
        · exact hMod2Ne i.val i.isLt h2
      have hp_sub : p ∈ segment ℝ (Q[i.val]'i.isLt) (Q[(i.val + 1) % Q.length]'hi1) ∩
          segment ℝ (Q[(i.val + 1) % Q.length]'hi1)
            (Q[((i.val + 1) % Q.length + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
        simpa only [hi1_succ] using hp
      obtain ⟨h1, h2⟩ := hSegSub i.val ((i.val + 1) % Q.length) i.isLt hi1 hnot hp_sub
      rw [Set.mem_singleton_iff]
      rcases h1 with rfl | hp1
      · rcases h2 with hp2 | hp2
        · exact hp2
        · exfalso
          have hidx := (List.Nodup.getElem_inj_iff hNodupQ).mp (Set.mem_singleton_iff.mp hp2)
          rw [hi1_succ] at hidx
          exact hMod2Ne i.val i.isLt hidx
      · exact Set.mem_singleton_iff.mp hp1
    · intro i j hij hi1j hj1i
      rw [Set.disjoint_left]
      intro p hpi hpj
      have hnot : ¬ ((i.val = j.val ∧ (i.val + 1) % Q.length = (j.val + 1) % Q.length) ∨
          (i.val = (j.val + 1) % Q.length ∧ (i.val + 1) % Q.length = j.val)) := by
        rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact hij h1
        · exact hj1i h2.symm
      obtain ⟨h1, h2⟩ := hSegSub i.val j.val i.isLt j.isLt hnot ⟨hpi, hpj⟩
      have hinj := fun {u v : ℕ} {hu : u < Q.length} {hv : v < Q.length} =>
        (List.Nodup.getElem_inj_iff hNodupQ (hi := hu) (hj := hv)).mp
      have hi1_ne_j1 : (i.val + 1) % Q.length ≠ (j.val + 1) % Q.length := by
        intro heq
        rcases lt_or_eq_of_le (show i.val + 1 ≤ Q.length by omega) with hi_lt | hi_eq <;>
          rcases lt_or_eq_of_le (show j.val + 1 ≤ Q.length by omega) with hj_lt | hj_eq
        · rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at heq; omega
        · rw [Nat.mod_eq_of_lt hi_lt, hj_eq, Nat.mod_self] at heq; omega
        · rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj_lt] at heq; omega
        · omega
      rcases h1 with rfl | hp1 <;> rcases h2 with hp2 | hp2
      · exact hij (hinj hp2)
      · exact hj1i (hinj (Set.mem_singleton_iff.mp hp2)).symm
      · rw [Set.mem_singleton_iff.mp hp1] at hp2
        exact hi1j (hinj hp2)
      · have hp1' := Set.mem_singleton_iff.mp hp1
        have hp2' := Set.mem_singleton_iff.mp hp2
        rw [hp1'] at hp2'
        exact hi1_ne_j1 (hinj hp2')
  exact ⟨hEta, hImg, hLenZ, hLenK, hKnot, hSqV, hInj, hOpen, hArc, hSimp⟩


theorem simple_poly_east_escape_positive_winding (hWind : WindingEngineSpec) :
    (∀ (R : ℝ) (Q : List (ℝ × ℝ)),
      (∀ p ∈ Q, p ∈ closedSquare2 R) →
      ∀ x : ℝ × ℝ, R < x.1 → x ∉ polyEdgeSet2D Q ∧ wRay Q x = 0) ∧
    (∀ (Q : List (ℝ × ℝ)), 3 ≤ Q.length →
      ∀ u v : ℝ × ℝ, Disjoint (segment ℝ u v) (polyEdgeSet2D Q) →
        wRay Q u = wRay Q v) ∧
    (∀ (R : ℝ) (Q : List (ℝ × ℝ)),
      IsSimplePoly2D Q →
      (∀ p ∈ Q, p ∈ closedSquare2 R) →
      ∀ i : Fin Q.length,
        let a := Q[i.val]'i.isLt
        let b := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let mid := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
        a.2 < b.2 →
        (∀ x : ℝ, mid.1 < x → (x, mid.2) ∉ polyEdgeSet2D Q) →
        ∃ z ∉ polyEdgeSet2D Q, wRay Q z = 1) :=
by
  have hFarEast : ∀ (R : ℝ) (Q : List (ℝ × ℝ)),
      (∀ p ∈ Q, p ∈ closedSquare2 R) →
      ∀ x : ℝ × ℝ, R < x.1 → x ∉ polyEdgeSet2D Q ∧ wRay Q x = 0 := by
    intro R Q hSq x hxR
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      let a := Q[i.val]'i.isLt
      let b := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      change x ∈ segment ℝ a b at hxi
      have ha1 : a.1 ≤ R := (abs_le.mp (hSq a (List.getElem_mem _)).1).2
      have hb1 : b.1 ≤ R := (abs_le.mp (hSq b (List.getElem_mem _)).1).2
      rw [segment_eq_image ℝ a b] at hxi
      rcases hxi with ⟨θ, ⟨hθ0, hθ1⟩, hxeq⟩
      have h1θ : 0 ≤ 1 - θ := by linarith
      have hx1_eq : (1 - θ) * a.1 + θ * b.1 = x.1 := by
        simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hxeq
      have hx1_le : x.1 ≤ R := by
        calc x.1 = (1 - θ) * a.1 + θ * b.1 := hx1_eq.symm
          _ ≤ (1 - θ) * R + θ * R :=
            add_le_add (mul_le_mul_of_nonneg_left ha1 h1θ) (mul_le_mul_of_nonneg_left hb1 hθ0)
          _ = R := by ring
      linarith
    · have hNoCross : ∀ u v : ℝ × ℝ,
          u.1 < x.1 → v.1 < x.1 → u.2 ≤ x.2 → x.2 < v.2 →
          ¬ ((x.1 - u.1) * (v.2 - u.2) < (v.1 - u.1) * (x.2 - u.2)) := by
        intro u v hu1 hv1 hu2 hv2
        have hid : (x.1 - u.1) * (v.2 - u.2) - (v.1 - u.1) * (x.2 - u.2) =
            (x.1 - u.1) * (v.2 - x.2) + (x.1 - v.1) * (x.2 - u.2) := by ring
        have hp1 : 0 < (x.1 - u.1) * (v.2 - x.2) :=
          mul_pos (by linarith) (by linarith)
        have hp2 : 0 ≤ (x.1 - v.1) * (x.2 - u.2) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      unfold wRay
      apply List.sum_eq_zero
      intro y hy
      rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
      let a := Q[i.val]'i.isLt
      let b := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      change edgeCrossInt a b x = 0
      have ha1 : a.1 < x.1 := lt_of_le_of_lt (abs_le.mp (hSq a (List.getElem_mem _)).1).2 hxR
      have hb1 : b.1 < x.1 := lt_of_le_of_lt (abs_le.mp (hSq b (List.getElem_mem _)).1).2 hxR
      unfold edgeCrossInt
      by_cases h1 : a.2 ≤ x.2 ∧ x.2 < b.2
      · have hnc1 := hNoCross a b ha1 hb1 h1.1 h1.2
        simp only [h1, hnc1, and_self, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : b.2 ≤ x.2 ∧ x.2 < a.2
        · have hnc2 := hNoCross b a hb1 ha1 h2.1 h2.2
          simp only [h2, hnc2, and_self, ↓reduceIte]
        · simp only [h2, ↓reduceIte]
  have hSegInv : ∀ (Q : List (ℝ × ℝ)), 3 ≤ Q.length →
      ∀ u v : ℝ × ℝ, Disjoint (segment ℝ u v) (polyEdgeSet2D Q) →
        wRay Q u = wRay Q v := by
    intro Q hLen u v hDisj
    exact hWind.2.2.1 Q hLen (segment ℝ u v) (convex_segment (𝕜 := ℝ) u v).isPreconnected hDisj
      u (left_mem_segment ℝ u v) v (right_mem_segment ℝ u v)
  refine ⟨hFarEast, hSegInv, ?_⟩
  intro R Q hSimp hSq i
  dsimp only
  intro hab2 hClear
  let M := Q.length
  let a := Q[i.val]'i.isLt
  let b := Q[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
  let mid := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  change a.2 < b.2 at hab2
  change ∀ x : ℝ, mid.1 < x → (x, mid.2) ∉ polyEdgeSet2D Q at hClear
  have hM3 : 3 ≤ M := hSimp.1
  have hM_pos : 0 < M := by omega
  have hmid_seg : mid ∈ segment ℝ a b := by
    rw [segment_eq_image ℝ a b]
    refine ⟨(1 / 2 : ℝ), by norm_num, ?_⟩
    dsimp only
    rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num]
  have hmid2_eq : mid.2 = (1 / 2 : ℝ) * a.2 + (1 / 2 : ℝ) * b.2 := by
    simp only [mid, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have hmid_ne_a : mid ≠ a := by
    intro h
    have h2 : mid.2 = a.2 := congrArg Prod.snd h
    linarith
  have hmid_ne_b : mid ≠ b := by
    intro h
    have h2 : mid.2 = b.2 := congrArg Prod.snd h
    linarith
  let E_other : Set (ℝ × ℝ) :=
    ⋃ j : Fin M,
      if j = i then ∅
      else segment ℝ (Q[j.val]'j.isLt) (Q[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos))
  have hEdgeDecomp : ∀ w ∈ polyEdgeSet2D Q, w ∈ segment ℝ a b ∨ w ∈ E_other := by
    intro w hw
    rcases Set.mem_iUnion.mp hw with ⟨j, hwj⟩
    by_cases hji : j = i
    · subst hji
      exact Or.inl hwj
    · right
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      simpa only [hji, ↓reduceIte] using hwj
  have hGetCongr : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < M) (hk₂ : k₂ < M),
      k₁ = k₂ → Q[k₁]'hk₁ = Q[k₂]'hk₂ := by
    rintro k₁ k₂ hk₁ hk₂ rfl
    rfl
  have hmid_not_other : mid ∉ E_other := by
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hj_mem⟩
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte, Set.mem_empty_iff_false] at hj_mem
    · simp only [hji, ↓reduceIte] at hj_mem
      have hij_val : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
      by_cases hji1 : (j.val + 1) % M = i.val
      · have hj2_mod : (j.val + 2) % M = (i.val + 1) % M := by
          calc (j.val + 2) % M = ((j.val + 1) + 1) % M := rfl
            _ = ((j.val + 1) % M + 1 % M) % M := Nat.add_mod _ _ _
            _ = (i.val + 1 % M) % M := by rw [hji1]
            _ = (i.val % M + 1 % M) % M := by rw [Nat.mod_eq_of_lt i.isLt]
            _ = (i.val + 1) % M := (Nat.add_mod _ _ _).symm
        have hEq1 : Q[(j.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) = a :=
          hGetCongr _ _ _ _ hji1
        have hEq2 : Q[(j.val + 2) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) = b :=
          hGetCongr _ _ _ _ hj2_mod
        have hseg2 : mid ∈ segment ℝ
            (Q[(j.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
            (Q[(j.val + 2) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
          rw [hEq1, hEq2]
          exact hmid_seg
        have hmid_in := hSimp.2.2.1 j ⟨hj_mem, hseg2⟩
        rw [hEq1, Set.mem_singleton_iff] at hmid_in
        exact hmid_ne_a hmid_in
      · by_cases hij1 : (i.val + 1) % M = j.val
        · have hi2_mod : (i.val + 2) % M = (j.val + 1) % M := by
            calc (i.val + 2) % M = ((i.val + 1) + 1) % M := rfl
              _ = ((i.val + 1) % M + 1 % M) % M := Nat.add_mod _ _ _
              _ = (j.val + 1 % M) % M := by rw [hij1]
              _ = (j.val % M + 1 % M) % M := by rw [Nat.mod_eq_of_lt j.isLt]
              _ = (j.val + 1) % M := (Nat.add_mod _ _ _).symm
          have hEq1 : b = Q[j.val]'j.isLt :=
            hGetCongr _ _ _ _ hij1
          have hEq2 : Q[(i.val + 2) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              Q[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos) :=
            hGetCongr _ _ _ _ hi2_mod
          have hj_mem' : mid ∈ segment ℝ b
              (Q[(i.val + 2) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
            rw [hEq1, hEq2]
            exact hj_mem
          have hmid_in := hSimp.2.2.1 i ⟨hmid_seg, hj_mem'⟩
          exact hmid_ne_b (Set.mem_singleton_iff.mp hmid_in)
        · have hDisj := hSimp.2.2.2 i j hij_val hij1 hji1
          exact Set.disjoint_left.mp hDisj hmid_seg hj_mem
  have hE_closed : IsClosed E_other := by
    refine isClosed_iUnion_of_finite (fun j => ?_)
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte, isClosed_empty]
    · simp only [hji, ↓reduceIte, ← convexHull_pair (𝕜 := ℝ)]
      exact Set.Finite.isClosed_convexHull ℝ
        (Set.Finite.insert _ (Set.finite_singleton _))
  obtain ⟨r_mid, hr_mid, hBallSub⟩ :=
    Metric.isOpen_iff.mp hE_closed.isOpen_compl mid hmid_not_other
  let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
  obtain ⟨δ₀, hδ₀, hJump⟩ := hWind.2.2.2.1 Q hSimp i
  have hnL_nonneg : 0 ≤ ‖nL‖ := norm_nonneg nL
  have hden_pos : 0 < 2 * (‖nL‖ + 1) := by linarith
  let δ : ℝ := min (δ₀ / 2) (r_mid / (2 * (‖nL‖ + 1)))
  let δ' : ℝ := r_mid / 2
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hr_mid hden_pos)
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_bound : δ ≤ r_mid / (2 * (‖nL‖ + 1)) := min_le_right _ _
  have hδ'_pos : 0 < δ' := by dsimp only [δ']; linarith
  let z₁ : ℝ × ℝ := mid - δ • nL
  let z₂ : ℝ × ℝ := (mid.1 + δ', mid.2)
  have hz₁_ball : z₁ ∈ Metric.ball mid r_mid := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : z₁ - mid = -(δ • nL) := by dsimp only [z₁]; abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
    have h2 : δ * (2 * (‖nL‖ + 1)) ≤ r_mid := by
      calc δ * (2 * (‖nL‖ + 1))
          ≤ (r_mid / (2 * (‖nL‖ + 1))) * (2 * (‖nL‖ + 1)) :=
            mul_le_mul_of_nonneg_right hδ_bound (le_of_lt hden_pos)
        _ = r_mid := div_mul_cancel₀ r_mid (ne_of_gt hden_pos)
    have hexp : δ * (2 * (‖nL‖ + 1)) = 2 * (δ * ‖nL‖) + 2 * δ := by ring
    linarith [mul_nonneg (le_of_lt hδ_pos) hnL_nonneg]
  have hz₂_ball : z₂ ∈ Metric.ball mid r_mid := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : z₂ - mid = (δ', 0) := by
      ext <;> simp only [z₂, Prod.fst_sub, Prod.snd_sub] <;> ring
    rw [hdiff, Prod.norm_def]
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ'_pos, abs_zero]
    exact max_lt (by dsimp only [δ']; linarith) hr_mid
  have hSegBall : segment ℝ z₁ z₂ ⊆ Metric.ball mid r_mid :=
    (convex_ball mid r_mid).segment_subset hz₁_ball hz₂_ball
  have hDetSegAB : ∀ w ∈ segment ℝ a b, det2D (b - a) (w - mid) = 0 := by
    intro w hw
    rw [segment_eq_image ℝ a b] at hw
    rcases hw with ⟨θ, _, rfl⟩
    dsimp only [mid, det2D]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hDisj12 : Disjoint (segment ℝ z₁ z₂) (polyEdgeSet2D Q) := by
    refine Set.disjoint_left.mpr (fun z hz hmem => ?_)
    have hz_not_other : z ∉ E_other := hBallSub (hSegBall hz)
    rcases hEdgeDecomp z hmem with hz_ab | hz_other
    · have hz_det0 : det2D (b - a) (z - mid) = 0 := hDetSegAB z hz_ab
      rw [segment_eq_image ℝ z₁ z₂] at hz
      rcases hz with ⟨s, ⟨hs0, hs1⟩, rfl⟩
      have h1s : 0 ≤ 1 - s := by linarith
      let A : ℝ := δ * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2)
      let B : ℝ := δ' * (b.2 - a.2)
      have hdet_eq : det2D (b - a) (((1 - s) • z₁ + s • z₂) - mid) =
          -((1 - s) * A + s * B) := by
        dsimp only [z₁, z₂, nL, A, B, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hdy : 0 < b.2 - a.2 := by linarith
      have hA_pos : 0 < A := by
        dsimp only [A]
        exact mul_pos hδ_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hdy))
      have hB_pos : 0 < B := mul_pos hδ'_pos hdy
      have hcomb_pos : 0 < (1 - s) * A + s * B := by
        rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · linarith
        · have h1 : 0 ≤ (1 - s) * A := mul_nonneg h1s (le_of_lt hA_pos)
          have h2 : 0 < s * B := mul_pos hs_pos hB_pos
          linarith
      linarith
    · exact hz_not_other hz_other
  let X_far : ℝ := max R (mid.1 + δ') + 1
  let z₃ : ℝ × ℝ := (X_far, mid.2)
  have hR_lt : R < z₃.1 := by
    dsimp only [z₃, X_far]
    linarith [le_max_left R (mid.1 + δ')]
  have hmid_lt : mid.1 + δ' < X_far := by
    dsimp only [X_far]
    linarith [le_max_right R (mid.1 + δ')]
  have hDisj23 : Disjoint (segment ℝ z₂ z₃) (polyEdgeSet2D Q) := by
    refine Set.disjoint_left.mpr (fun z hz => ?_)
    rw [segment_eq_image ℝ z₂ z₃] at hz
    rcases hz with ⟨s, ⟨hs0, hs1⟩, hzeq⟩
    have h1s : 0 ≤ 1 - s := by linarith
    have hz2_eq : z.2 = mid.2 := by
      have h2 := congrArg Prod.snd hzeq
      dsimp only [z₂, z₃] at h2
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
      linarith
    have hz1_eq : z.1 = (1 - s) * (mid.1 + δ') + s * X_far := by
      have h1 := congrArg Prod.fst hzeq
      dsimp only [z₂, z₃] at h1
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
      linarith
    have hz1_gt : mid.1 < z.1 := by
      have hsX : s * (mid.1 + δ') ≤ s * X_far :=
        mul_le_mul_of_nonneg_left (le_of_lt hmid_lt) hs0
      have hcomb : (1 - s) * (mid.1 + δ') + s * (mid.1 + δ') = mid.1 + δ' := by ring
      linarith
    have hz_eta : (z.1, mid.2) = z := by
      rw [← hz2_eq, Prod.mk.eta]
    rw [← hz_eta]
    exact hClear z.1 hz1_gt
  have hw3 : wRay Q z₃ = 0 := (hFarEast R Q hSq z₃ hR_lt).2
  have hw2 : wRay Q z₂ = 0 := by
    rw [hSegInv Q hM3 z₂ z₃ hDisj23, hw3]
  have hw1 : wRay Q z₁ = 0 := by
    rw [hSegInv Q hM3 z₁ z₂ hDisj12, hw2]
  obtain ⟨hNotMem_plus, _, hDiff⟩ := hJump δ hδ_pos hδ_lt
  refine ⟨mid + δ • nL, hNotMem_plus, ?_⟩
  change wRay Q (mid + δ • nL) - wRay Q z₁ = 1 at hDiff
  omega


theorem simple_poly_corner_sector_l_bridge_positive_winding (hWind : WindingEngineSpec) (Q : List (ℝ × ℝ))
    (hSimp : IsSimplePoly2D Q)
    (e₁ e₂ : ℝ × ℝ) (lam₁ lam₂ : ℝ)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hDet : 0 < det2D e₁ e₂)
    (hCorner : ∀ (h0 : 0 < Q.length) (h1 : 1 < Q.length) (hL : Q.length - 1 < Q.length),
      Q[1]'h1 = Q[0]'h0 + lam₁ • e₁ ∧ Q[Q.length - 1]'hL = Q[0]'h0 + lam₂ • e₂)
    (hIn : ∀ ρ : ℝ, 0 < ρ →
      ∃ (τ_in : ℝ) (p_in : ℝ × ℝ),
        0 < τ_in ∧ τ_in < ρ ∧ wRay Q p_in = 0 ∧
        ∀ h0 : 0 < Q.length, p_in = Q[0]'h0 - τ_in • e₁ ∨ p_in = Q[0]'h0 - τ_in • e₂) :
    ∃ z ∉ polyEdgeSet2D Q, wRay Q z = 1 :=
by
  rcases hSimp with ⟨hLen, hNe, hAdj, hDisj⟩
  have hSimpFull : IsSimplePoly2D Q := ⟨hLen, hNe, hAdj, hDisj⟩
  have h0 : 0 < Q.length := by omega
  have h1 : 1 < Q.length := by omega
  have hL : Q.length - 1 < Q.length := by omega
  let p₀ : ℝ × ℝ := Q[0]'h0
  let b₁ : ℝ × ℝ := Q[1]'h1
  let a_last : ℝ × ℝ := Q[Q.length - 1]'hL
  obtain ⟨hb₁, ha_last⟩ := hCorner h0 h1 hL
  change b₁ = p₀ + lam₁ • e₁ at hb₁
  change a_last = p₀ + lam₂ • e₂ at ha_last
  let edge : Fin Q.length → Set (ℝ × ℝ) := fun k =>
    segment ℝ (Q[k.val]'k.isLt)
      (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
  
  have hmod01 : (0 + 1) % Q.length = 1 := Nat.mod_eq_of_lt h1
  have hmodL1 : (Q.length - 1 + 1) % Q.length = 0 := by
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.mod_self _
  have hmodL2 : (Q.length - 1 + 2) % Q.length = 1 := by
    rw [show Q.length - 1 + 2 = 1 + Q.length by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt h1
  have hget01 : Q[(0 + 1) % Q.length]'(Nat.mod_lt _ h0) = b₁ := by
    simp only [hmod01, b₁]
  have hgetL1 : Q[(Q.length - 1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hL)) = p₀ := by
    simp only [hmodL1, p₀]
  have hgetL2 : Q[(Q.length - 1 + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hL)) = b₁ := by
    simp only [hmodL2, b₁]
  have hedge0 : edge ⟨0, h0⟩ = segment ℝ p₀ b₁ := by
    dsimp only [edge, p₀]
    rw [hget01]
  have hedgeL : edge ⟨Q.length - 1, hL⟩ = segment ℝ a_last p₀ := by
    dsimp only [edge, a_last]
    rw [hgetL1]
  have hp₀_ne_b₁ : p₀ ≠ b₁ := by
    have h := hNe ⟨0, h0⟩
    dsimp only at h
    rwa [hget01] at h
  have hAdj0 : segment ℝ p₀ b₁ ∩ edge ⟨1, h1⟩ ⊆ {b₁} := by
    have h := hAdj ⟨0, h0⟩
    dsimp only [edge] at h ⊢
    rwa [hget01] at h
  have hAdjL : segment ℝ a_last p₀ ∩ segment ℝ p₀ b₁ ⊆ {p₀} := by
    have h := hAdj ⟨Q.length - 1, hL⟩
    dsimp only at h
    rwa [hgetL1, hgetL2] at h
  have hEdge0_inter : ∀ (k : Fin Q.length) (x : ℝ × ℝ),
      k.val ≠ 0 → x ∈ segment ℝ p₀ b₁ → x ∈ edge k →
      (k.val = 1 ∧ x = b₁) ∨ (k.val = Q.length - 1 ∧ x = p₀) := by
    intro k x hk0 hx0 hxk
    by_cases hk1 : k.val = 1
    · have hk_eq : k = ⟨1, h1⟩ := Fin.ext hk1
      subst hk_eq
      exact Or.inl ⟨rfl, Set.mem_singleton_iff.mp (hAdj0 ⟨hx0, hxk⟩)⟩
    · by_cases hkL : k.val = Q.length - 1
      · have hk_eq : k = ⟨Q.length - 1, hL⟩ := Fin.ext hkL
        subst hk_eq
        rw [hedgeL] at hxk
        exact Or.inr ⟨rfl, Set.mem_singleton_iff.mp (hAdjL ⟨hxk, hx0⟩)⟩
      · exfalso
        have hk_plus1_lt : k.val + 1 < Q.length := by omega
        have hmod_k : (k.val + 1) % Q.length = k.val + 1 := Nat.mod_eq_of_lt hk_plus1_lt
        have hdisj := hDisj ⟨0, h0⟩ k (Ne.symm hk0)
          (by dsimp only; rw [hmod01]; exact Ne.symm hk1)
          (by dsimp only; rw [hmod_k]; omega)
        change Disjoint (edge ⟨0, h0⟩) (edge k) at hdisj
        rw [hedge0] at hdisj
        exact Set.disjoint_left.mp hdisj hx0 hxk
  
  have hSegCompact : ∀ u v : ℝ × ℝ, IsCompact (segment ℝ u v) := by
    intro u v
    rw [segment_eq_image]
    apply isCompact_Icc.image
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hCompactClear : ∀ (K E : Set (ℝ × ℝ)),
      IsCompact K → IsCompact E → Disjoint K E →
      ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, ∀ z : ℝ × ℝ, dist y z < δ → z ∉ E := by
    intro K E hK hE hKE
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, zero_lt_one, fun _ hy => False.elim hy⟩
    rcases E.eq_empty_or_nonempty with rfl | hEne
    · exact ⟨1, zero_lt_one, fun _ _ _ _ hz => False.elim hz⟩
    obtain ⟨⟨y₀, w₀⟩, ⟨hy₀, hw₀⟩, hMin⟩ :=
      (hK.prod hE).exists_isMinOn (hKne.prod hEne) continuous_dist.continuousOn
    have hyw_ne : y₀ ≠ w₀ := fun heq => Set.disjoint_left.mp hKE hy₀ (heq ▸ hw₀)
    refine ⟨dist y₀ w₀, dist_pos.mpr hyw_ne, ?_⟩
    intro y hy z hlt hz
    have hle : dist y₀ w₀ ≤ dist y z := isMinOn_iff.mp hMin (y, z) ⟨hy, hz⟩
    linarith
  let S_noninc : Set (Fin Q.length) := {k | k.val ≠ 0 ∧ k.val ≠ Q.length - 1}
  let E_noninc : Set (ℝ × ℝ) := ⋃ k ∈ S_noninc, edge k
  have hE_noninc_comp : IsCompact E_noninc :=
    (Set.toFinite S_noninc).isCompact_biUnion (fun k _ => hSegCompact _ _)
  have hp₀_disj_noninc : Disjoint ({p₀} : Set (ℝ × ℝ)) E_noninc := by
    rw [Set.disjoint_left]
    intro x hx hmem
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simp only [E_noninc, S_noninc, Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨k, ⟨hk0, hkL⟩, hk_edge⟩
    rcases hEdge0_inter k p₀ hk0 (left_mem_segment ℝ p₀ b₁) hk_edge with ⟨_, heq⟩ | ⟨hk_eq, _⟩
    · exact hp₀_ne_b₁ heq
    · exact hkL hk_eq
  obtain ⟨ρ₀, hρ₀, hBallClearRaw⟩ :=
    hCompactClear {p₀} E_noninc isCompact_singleton hE_noninc_comp hp₀_disj_noninc
  have hb₁p₀_denom : 0 < 4 * (‖b₁ - p₀‖ + 1) := by
    have := norm_nonneg (b₁ - p₀)
    linarith
  let τ₀ : ℝ := min (1 / 4) (ρ₀ / (4 * (‖b₁ - p₀‖ + 1)))
  have hτ₀_pos : 0 < τ₀ := lt_min (by norm_num) (div_pos hρ₀ hb₁p₀_denom)
  have hτ₀_le_quarter : τ₀ ≤ 1 / 4 := min_le_left _ _
  have hτ₀_lt_half : τ₀ < 1 / 2 := by linarith
  have hτ₀_norm_lt : τ₀ * ‖b₁ - p₀‖ < ρ₀ / 4 := by
    have hle : τ₀ * (4 * (‖b₁ - p₀‖ + 1)) ≤ ρ₀ :=
      (le_div_iff₀ hb₁p₀_denom).mp (min_le_right _ _)
    have hring : τ₀ * (4 * (‖b₁ - p₀‖ + 1)) = 4 * (τ₀ * ‖b₁ - p₀‖) + 4 * τ₀ := by ring
    linarith
  let q_near : ℝ × ℝ := (1 - τ₀) • p₀ + τ₀ • b₁
  let mid_out : ℝ × ℝ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • b₁
  let S_ne0 : Set (Fin Q.length) := {k | k.val ≠ 0}
  let E_ne0 : Set (ℝ × ℝ) := ⋃ k ∈ S_ne0, edge k
  have hE_ne0_comp : IsCompact E_ne0 :=
    (Set.toFinite S_ne0).isCompact_biUnion (fun k _ => hSegCompact _ _)
  have hSubSeg_disj : Disjoint (segment ℝ q_near mid_out) E_ne0 := by
    rw [Set.disjoint_left]
    intro y hy hmem
    rw [segment_eq_image] at hy
    rcases hy with ⟨s, ⟨hs0, hs1⟩, rfl⟩
    let θ : ℝ := (1 - s) * τ₀ + (1 / 2 : ℝ) * s
    have hθ_eq : θ = τ₀ + s * (1 / 2 - τ₀) := by dsimp only [θ]; ring
    have hθ_ge : τ₀ ≤ θ := by
      rw [hθ_eq]
      have : 0 ≤ s * (1 / 2 - τ₀) := mul_nonneg hs0 (by linarith)
      linarith
    have hθ_le : θ ≤ 1 / 2 := by
      rw [hθ_eq]
      have : s * (1 / 2 - τ₀) ≤ 1 * (1 / 2 - τ₀) :=
        mul_le_mul_of_nonneg_right hs1 (by linarith)
      linarith
    have hθ_pos : 0 < θ := by linarith
    have h1θ_pos : 0 < 1 - θ := by linarith
    let y_pt : ℝ × ℝ := (1 - s) • q_near + s • mid_out
    have hy_comb : y_pt = (1 - θ) • p₀ + θ • b₁ := by
      ext <;> simp only [y_pt, q_near, mid_out, θ, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
    have hy_seg0 : y_pt ∈ segment ℝ p₀ b₁ := by
      rw [hy_comb, segment_eq_image]
      exact ⟨θ, ⟨by linarith, by linarith⟩, rfl⟩
    have hb₁_sub_ne : b₁ - p₀ ≠ 0 := sub_ne_zero.mpr hp₀_ne_b₁.symm
    have hy_ne_p₀ : y_pt ≠ p₀ := by
      intro heq
      have hsub : y_pt - p₀ = θ • (b₁ - p₀) := by
        rw [hy_comb]
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
      rw [heq, sub_self, eq_comm, smul_eq_zero] at hsub
      rcases hsub with hθ0 | hb0
      · linarith
      · exact hb₁_sub_ne hb0
    have hy_ne_b₁ : y_pt ≠ b₁ := by
      intro heq
      have hsub : b₁ - y_pt = (1 - θ) • (b₁ - p₀) := by
        rw [hy_comb]
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
      rw [heq, sub_self, eq_comm, smul_eq_zero] at hsub
      rcases hsub with h1θ0 | hb0
      · linarith
      · exact hb₁_sub_ne hb0
    simp only [E_ne0, S_ne0, Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨k, hk0, hy_edge⟩
    rcases hEdge0_inter k y_pt hk0 hy_seg0 hy_edge with ⟨_, h1'⟩ | ⟨_, h2'⟩
    · exact hy_ne_b₁ h1'
    · exact hy_ne_p₀ h2'
  obtain ⟨δ_tube, hδ_tube, hTubeClear⟩ :=
    hCompactClear (segment ℝ q_near mid_out) E_ne0 (hSegCompact _ _) hE_ne0_comp hSubSeg_disj
  
  let nL : ℝ × ℝ := (-(b₁.2 - p₀.2), b₁.1 - p₀.1)
  let φ₁ : ℝ × ℝ → ℝ := fun v => det2D v e₂
  let φ₂ : ℝ × ℝ → ℝ := fun v => det2D e₁ v
  have he₁_sq : 0 < e₁.1 ^ 2 + e₁.2 ^ 2 := by
    by_contra hle
    have hle' : e₁.1 ^ 2 + e₁.2 ^ 2 ≤ 0 := not_lt.mp hle
    have hsq1 : e₁.1 ^ 2 = 0 := by nlinarith [sq_nonneg e₁.1, sq_nonneg e₁.2]
    have hsq2 : e₁.2 ^ 2 = 0 := by nlinarith [sq_nonneg e₁.1, sq_nonneg e₁.2]
    have he11 : e₁.1 = 0 := sq_eq_zero_iff.mp hsq1
    have he12 : e₁.2 = 0 := sq_eq_zero_iff.mp hsq2
    have hDet0 : det2D e₁ e₂ = 0 := by simp [det2D, he11, he12]
    linarith
  have hφ₂_shift : ∀ (α δ : ℝ), 0 < δ →
      φ₂ (((1 - α) • p₀ + α • b₁ - δ • nL) - p₀) < 0 := by
    intro α δ hδ
    have hid : φ₂ (((1 - α) • p₀ + α • b₁ - δ • nL) - p₀) =
        -(δ * lam₁ * (e₁.1 ^ 2 + e₁.2 ^ 2)) := by
      dsimp only [φ₂, det2D, nL]
      rw [hb₁]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    rw [hid]
    linarith [mul_pos (mul_pos hδ hlam₁) he₁_sq]
  have hSeg0_φ : ∀ w ∈ segment ℝ p₀ b₁, 0 ≤ φ₁ (w - p₀) ∧ φ₂ (w - p₀) = 0 := by
    intro w hw
    rw [segment_eq_image] at hw
    rcases hw with ⟨θ, ⟨hθ0, _⟩, rfl⟩
    have h1 : φ₁ (((1 - θ) • p₀ + θ • b₁) - p₀) = θ * lam₁ * det2D e₁ e₂ := by
      dsimp only [φ₁, det2D]
      rw [hb₁]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    have h2 : φ₂ (((1 - θ) • p₀ + θ • b₁) - p₀) = 0 := by
      dsimp only [φ₂, det2D]
      rw [hb₁]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    exact ⟨h1 ▸ mul_nonneg (mul_nonneg hθ0 hlam₁.le) hDet.le, h2⟩
  have hSegL_φ : ∀ w ∈ segment ℝ a_last p₀, φ₁ (w - p₀) = 0 ∧ 0 ≤ φ₂ (w - p₀) := by
    intro w hw
    rw [segment_eq_image] at hw
    rcases hw with ⟨θ, ⟨_, hθ1⟩, rfl⟩
    have h1 : φ₁ (((1 - θ) • a_last + θ • p₀) - p₀) = 0 := by
      dsimp only [φ₁, det2D]
      rw [ha_last]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    have h2 : φ₂ (((1 - θ) • a_last + θ • p₀) - p₀) = (1 - θ) * lam₂ * det2D e₁ e₂ := by
      dsimp only [φ₂, det2D]
      rw [ha_last]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    exact ⟨h1, h2 ▸ mul_nonneg (mul_nonneg (by linarith) hlam₂.le) hDet.le⟩
  have hInc_φ_nonneg : ∀ w ∈ segment ℝ p₀ b₁ ∪ segment ℝ a_last p₀,
      0 ≤ φ₁ (w - p₀) ∧ 0 ≤ φ₂ (w - p₀) := by
    rintro w (hw0 | hwL)
    · obtain ⟨h1, h2⟩ := hSeg0_φ w hw0
      exact ⟨h1, by linarith⟩
    · obtain ⟨h1, h2⟩ := hSegL_φ w hwL
      exact ⟨by linarith, h2⟩
  
  obtain ⟨δ₀, hδ₀, hJumpRaw⟩ := hWind.2.2.2.1 Q hSimpFull ⟨0, h0⟩
  dsimp only at hJumpRaw
  rw [hget01] at hJumpRaw
  have hnL_denom2 : 0 < 2 * (‖nL‖ + 1) := by have := norm_nonneg nL; linarith
  have hnL_denom4 : 0 < 4 * (‖nL‖ + 1) := by have := norm_nonneg nL; linarith
  let δ' : ℝ := min (δ₀ / 2) (min (δ_tube / (2 * (‖nL‖ + 1))) (ρ₀ / (4 * (‖nL‖ + 1))))
  have hδ'_pos : 0 < δ' :=
    lt_min (half_pos hδ₀) (lt_min (div_pos hδ_tube hnL_denom2) (div_pos hρ₀ hnL_denom4))
  have hδ'_lt_δ₀ : δ' < δ₀ := by
    have : δ' ≤ δ₀ / 2 := min_le_left _ _
    linarith
  have hδ'_tube : δ' * ‖nL‖ < δ_tube := by
    have hle : δ' * (2 * (‖nL‖ + 1)) ≤ δ_tube :=
      (le_div_iff₀ hnL_denom2).mp (le_trans (min_le_right _ _) (min_le_left _ _))
    have hring : δ' * (2 * (‖nL‖ + 1)) = 2 * (δ' * ‖nL‖) + 2 * δ' := by ring
    have hnn : 0 ≤ δ' * ‖nL‖ := mul_nonneg hδ'_pos.le (norm_nonneg nL)
    linarith
  have hδ'_ρ₀ : δ' * ‖nL‖ < ρ₀ / 4 := by
    have hle : δ' * (4 * (‖nL‖ + 1)) ≤ ρ₀ :=
      (le_div_iff₀ hnL_denom4).mp (le_trans (min_le_right _ _) (min_le_right _ _))
    have hring : δ' * (4 * (‖nL‖ + 1)) = 4 * (δ' * ‖nL‖) + 4 * δ' := by ring
    linarith
  have he_denom : 0 < 2 * (‖e₁‖ + ‖e₂‖ + 1) := by
    have := norm_nonneg e₁
    have := norm_nonneg e₂
    linarith
  let ρ_in : ℝ := ρ₀ / (2 * (‖e₁‖ + ‖e₂‖ + 1))
  have hρ_in_pos : 0 < ρ_in := div_pos hρ₀ he_denom
  obtain ⟨τ_in, p_in, hτ_in_pos, hτ_in_lt, hw_in, hp_in_fn⟩ := hIn ρ_in hρ_in_pos
  have hp_in_or : p_in = p₀ - τ_in • e₁ ∨ p_in = p₀ - τ_in • e₂ := hp_in_fn h0
  have hτ_in_prod : 2 * (τ_in * ‖e₁‖) + 2 * (τ_in * ‖e₂‖) + 2 * τ_in < ρ₀ := by
    have hlt : τ_in * (2 * (‖e₁‖ + ‖e₂‖ + 1)) < ρ₀ := (lt_div_iff₀ he_denom).mp hτ_in_lt
    have hring : τ_in * (2 * (‖e₁‖ + ‖e₂‖ + 1)) =
        2 * (τ_in * ‖e₁‖) + 2 * (τ_in * ‖e₂‖) + 2 * τ_in := by ring
    linarith
  have hp_in_ball : p_in ∈ Metric.ball p₀ ρ₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnn1 : 0 ≤ τ_in * ‖e₁‖ := mul_nonneg hτ_in_pos.le (norm_nonneg e₁)
    have hnn2 : 0 ≤ τ_in * ‖e₂‖ := mul_nonneg hτ_in_pos.le (norm_nonneg e₂)
    rcases hp_in_or with hp1 | hp2
    · rw [hp1, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hτ_in_pos.le]
      linarith
    · rw [hp2, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hτ_in_pos.le]
      linarith
  let z_near : ℝ × ℝ := q_near - δ' • nL
  have hz_near_ball : z_near ∈ Metric.ball p₀ ρ₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hz_sub : z_near - p₀ = τ₀ • (b₁ - p₀) - δ' • nL := by
      ext <;> simp only [z_near, q_near, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    calc ‖z_near - p₀‖
        = ‖τ₀ • (b₁ - p₀) - δ' • nL‖ := by rw [hz_sub]
      _ ≤ ‖τ₀ • (b₁ - p₀)‖ + ‖δ' • nL‖ := norm_sub_le _ _
      _ = ‖τ₀‖ * ‖b₁ - p₀‖ + ‖δ'‖ * ‖nL‖ := by rw [norm_smul, norm_smul]
      _ = τ₀ * ‖b₁ - p₀‖ + δ' * ‖nL‖ := by
          rw [Real.norm_of_nonneg hτ₀_pos.le, Real.norm_of_nonneg hδ'_pos.le]
      _ < ρ₀ := by linarith
  have hSeg1_ball : segment ℝ p_in z_near ⊆ Metric.ball p₀ ρ₀ :=
    (convex_ball p₀ ρ₀).segment_subset hp_in_ball hz_near_ball
  have hφ₂_znear : φ₂ (z_near - p₀) < 0 := hφ₂_shift τ₀ δ' hδ'_pos
  
  have hDisj_leg1 : Disjoint (segment ℝ p_in z_near) (polyEdgeSet2D Q) := by
    rw [Set.disjoint_left]
    intro z hz_seg hz_poly
    have hz_not_inc : z ∉ segment ℝ p₀ b₁ ∪ segment ℝ a_last p₀ := by
      intro hz_inc
      obtain ⟨hφ₁_ge, hφ₂_ge⟩ := hInc_φ_nonneg z hz_inc
      rw [segment_eq_image] at hz_seg
      rcases hz_seg with ⟨s, ⟨hs0, hs1⟩, rfl⟩
      let z_pt : ℝ × ℝ := (1 - s) • p_in + s • z_near
      have hφ₁_lin : φ₁ (z_pt - p₀) = (1 - s) * φ₁ (p_in - p₀) + s * φ₁ (z_near - p₀) := by
        dsimp only [z_pt, φ₁, det2D]
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        ring
      have hφ₂_lin : φ₂ (z_pt - p₀) = (1 - s) * φ₂ (p_in - p₀) + s * φ₂ (z_near - p₀) := by
        dsimp only [z_pt, φ₂, det2D]
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        ring
      rcases hp_in_or with hp1 | hp2
      · have hφ₁_pin : φ₁ (p_in - p₀) = -(τ_in * det2D e₁ e₂) := by
          rw [hp1]
          dsimp only [φ₁, det2D]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        have hφ₂_pin : φ₂ (p_in - p₀) = 0 := by
          rw [hp1]
          dsimp only [φ₂, det2D]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · have : φ₁ (z_pt - p₀) < 0 := by
            rw [hφ₁_lin, hφ₁_pin]
            linarith [mul_pos hτ_in_pos hDet]
          linarith
        · have : φ₂ (z_pt - p₀) < 0 := by
            rw [hφ₂_lin, hφ₂_pin]
            have hprod : s * φ₂ (z_near - p₀) < 0 := mul_neg_of_pos_of_neg hs_pos hφ₂_znear
            linarith
          linarith
      · have hφ₂_pin : φ₂ (p_in - p₀) = -(τ_in * det2D e₁ e₂) := by
          rw [hp2]
          dsimp only [φ₂, det2D]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        have hφ₂_pin_neg : φ₂ (p_in - p₀) < 0 := by
          rw [hφ₂_pin]
          linarith [mul_pos hτ_in_pos hDet]
        rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · have : φ₂ (z_pt - p₀) < 0 := by rw [hφ₂_lin]; linarith
          linarith
        · have hterm1 : (1 - s) * φ₂ (p_in - p₀) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) hφ₂_pin_neg.le
          have hterm2 : s * φ₂ (z_near - p₀) < 0 :=
            mul_neg_of_pos_of_neg hs_pos hφ₂_znear
          have : φ₂ (z_pt - p₀) < 0 := by rw [hφ₂_lin]; linarith
          linarith
    have hz_ball : dist p₀ z < ρ₀ := by
      rw [dist_comm]
      exact Metric.mem_ball.mp (hSeg1_ball hz_seg)
    have hz_not_noninc : z ∉ E_noninc :=
      hBallClearRaw p₀ (Set.mem_singleton p₀) z hz_ball
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hz_poly
    rcases hz_poly with ⟨k, hzk⟩
    change z ∈ edge k at hzk
    by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, h0⟩ := Fin.ext hk0
      rw [hk_eq, hedge0] at hzk
      exact hz_not_inc (Or.inl hzk)
    · by_cases hkL : k.val = Q.length - 1
      · have hk_eq : k = ⟨Q.length - 1, hL⟩ := Fin.ext hkL
        rw [hk_eq, hedgeL] at hzk
        exact hz_not_inc (Or.inr hzk)
      · exact hz_not_noninc (Set.mem_biUnion ⟨hk0, hkL⟩ hzk)
  
  have hDisj_leg2 : Disjoint (segment ℝ z_near (mid_out - δ' • nL)) (polyEdgeSet2D Q) := by
    rw [Set.disjoint_left]
    intro z hz_seg hz_poly
    rw [segment_eq_image] at hz_seg
    rcases hz_seg with ⟨s, ⟨hs0, hs1⟩, rfl⟩
    let y : ℝ × ℝ := (1 - s) • q_near + s • mid_out
    let z_pt : ℝ × ℝ := (1 - s) • z_near + s • (mid_out - δ' • nL)
    have hy_mem : y ∈ segment ℝ q_near mid_out := by
      rw [segment_eq_image]
      exact ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hz_eq_shift : z_pt = y - δ' • nL := by
      ext <;> simp only [z_pt, y, z_near, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    let θ : ℝ := (1 - s) * τ₀ + (1 / 2 : ℝ) * s
    have hy_line : y = (1 - θ) • p₀ + θ • b₁ := by
      ext <;> simp only [y, q_near, mid_out, θ, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
    have hz_not_seg0 : z_pt ∉ segment ℝ p₀ b₁ := by
      intro hz0
      have h0_val : φ₂ (z_pt - p₀) = 0 := (hSeg0_φ z_pt hz0).2
      have hneg : φ₂ (z_pt - p₀) < 0 := by
        rw [hz_eq_shift, hy_line]
        exact hφ₂_shift θ δ' hδ'_pos
      linarith
    have hyz_dist : dist y z_pt < δ_tube := by
      have hyz_sub : y - z_pt = δ' • nL := by
        rw [hz_eq_shift, sub_sub_cancel]
      rw [dist_eq_norm, hyz_sub, norm_smul, Real.norm_of_nonneg hδ'_pos.le]
      exact hδ'_tube
    have hz_not_ne0 : z_pt ∉ E_ne0 := hTubeClear y hy_mem z_pt hyz_dist
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hz_poly
    rcases hz_poly with ⟨k, hzk⟩
    change z_pt ∈ edge k at hzk
    by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, h0⟩ := Fin.ext hk0
      rw [hk_eq, hedge0] at hzk
      exact hz_not_seg0 hzk
    · exact hz_not_ne0 (Set.mem_biUnion hk0 hzk)
  
  have hw_leg1 : wRay Q p_in = wRay Q z_near :=
    hWind.2.2.1 Q hLen (segment ℝ p_in z_near) (convex_segment p_in z_near).isPreconnected
      hDisj_leg1 p_in (left_mem_segment ℝ p_in z_near) z_near (right_mem_segment ℝ p_in z_near)
  have hw_leg2 : wRay Q z_near = wRay Q (mid_out - δ' • nL) :=
    hWind.2.2.1 Q hLen (segment ℝ z_near (mid_out - δ' • nL))
      (convex_segment z_near (mid_out - δ' • nL)).isPreconnected hDisj_leg2
      z_near (left_mem_segment ℝ z_near (mid_out - δ' • nL))
      (mid_out - δ' • nL) (right_mem_segment ℝ z_near (mid_out - δ' • nL))
  obtain ⟨hWitNotMem, _, hw_jump⟩ := hJumpRaw δ' hδ'_pos hδ'_lt_δ₀
  change wRay Q (mid_out + δ' • nL) - wRay Q (mid_out - δ' • nL) = 1 at hw_jump
  rw [← hw_leg2, ← hw_leg1, hw_in] at hw_jump
  refine ⟨mid_out + δ' • nL, hWitNotMem, ?_⟩
  omega


theorem mirror_face_and_witness_combinatorics (tc : TargetCounts) (hPos : ValidPosTarget tc) :
    (∀ (h : Fin 13) (ev : SkelVert → ℝ × ℝ),
      (∀ p ∈ mirrorFacePorts h,
        let a := (diagramAllArcsFlat mirrorConwayDiagram).getD p 0
        1 ≤ a ∧ a ≤ 22 ∧
        (arcStartCrossing a).val ∈ (mirrorFacePorts h).map (· / 4) ∧
        (arcEndCrossing a).val ∈ (mirrorFacePorts h).map (· / 4)) ∧
      polyEdgeSet2D ((rawFaceVertIDs tc h).map ev) =
        ⋃ p ∈ mirrorFacePorts h,
          ⋃ uv ∈ chainAdjPairs (arcVertIDs tc ((diagramAllArcsFlat mirrorConwayDiagram).getD p 0)),
            segment ℝ (ev uv.1) (ev uv.2)) ∧
    (∃ i : Fin (polyVertIDs tc ⟨0, by decide⟩).length,
      (polyVertIDs tc ⟨0, by decide⟩)[i.val]'i.isLt = SkelVert.arcInt 2 (arc2QbIdx tc) ∧
      (polyVertIDs tc ⟨0, by decide⟩)[(i.val + 1) % (polyVertIDs tc ⟨0, by decide⟩).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        SkelVert.arcInt 2 (arc2QaIdx tc)) ∧
    (∃ i : Fin (polyVertIDs tc ⟨12, by decide⟩).length,
      (polyVertIDs tc ⟨12, by decide⟩)[i.val]'i.isLt = SkelVert.box ⟨5, by decide⟩ ∧
      (polyVertIDs tc ⟨12, by decide⟩)[(i.val + 1) % (polyVertIDs tc ⟨12, by decide⟩).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        SkelVert.box ⟨0, by decide⟩) ∧
    (∃ i : Fin (polyVertIDs tc ⟨13, by decide⟩).length,
      (polyVertIDs tc ⟨13, by decide⟩)[i.val]'i.isLt = SkelVert.box ⟨0, by decide⟩ ∧
      (polyVertIDs tc ⟨13, by decide⟩)[(i.val + 1) % (polyVertIDs tc ⟨13, by decide⟩).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        SkelVert.box ⟨1, by decide⟩) ∧
    (∀ h : Fin 13, 2 ≤ h.val →
      let L := (rawFaceVertIDs tc h).length
      let faceArcs := (mirrorFacePorts h).map (fun p => (diagramAllArcsFlat mirrorConwayDiagram).getD p 0)
      let faceVerts := (mirrorFacePorts h).map (· / 4)
      let qs := mirrorWitnessPorts h
      2 ∉ faceArcs ∧
      1 ≤ qs.length ∧
      (∀ q ∈ qs, q < 44 ∧ (diagramAllArcsFlat mirrorConwayDiagram).getD q 0 ∉ faceArcs) ∧
      (∀ hq0 : 0 < qs.length, qs[0]'hq0 = 1 ∨ qs[0]'hq0 = 4) ∧
      (∀ k : ℕ, ∀ hk1 : k + 1 < qs.length,
        let qk := qs[k]'(Nat.lt_of_succ_lt hk1)
        let qk1 := qs[k + 1]'hk1
        (qk / 4) ∉ faceVerts ∧ (sigmaArcFlat mirrorConwayDiagram qk1) / 4 = qk / 4) ∧
      ∃ (r : Fin 11) (j_out j_in : ℕ),
        j_out < 4 ∧ j_in < 4 ∧
        (j_in = (j_out + 2) % 4 ∨ j_in = (j_out + 3) % 4) ∧
        (∀ hql : qs.length - 1 < qs.length, qs[qs.length - 1]'hql = 4 * r.val + j_in) ∧
        (∀ (h0 : 0 < L) (h1 : 1 < L) (hL : L - 1 < L),
          (rawFaceVertIDs tc h)[0]'h0 = SkelVert.crossing r ∧
          (rawFaceVertIDs tc h)[1]'h1 = portStepVert tc (4 * r.val + j_out) ∧
          (rawFaceVertIDs tc h)[L - 1]'hL = portStepVert tc (4 * r.val + (j_out + 1) % 4))) :=
by
  rcases hPos with ⟨hPos1, hPos2, _⟩
  
  have hGetCongr : ∀ {α : Type} (W : List α) {i j : ℕ} (hi : i < W.length) (hj : j < W.length),
      i = j → W[i]'hi = W[j]'hj := by
    rintro _ _ _ _ _ _ rfl
    rfl
  have hListCongr : ∀ {α : Type} {L₁ L₂ : List α} (h : L₁ = L₂) {i : ℕ}
      (h₁ : i < L₁.length) (h₂ : i < L₂.length), L₁[i]'h₁ = L₂[i]'h₂ := by
    rintro _ _ _ rfl _ _ _
    rfl
  have hChainNil : ∀ {α : Type}, chainAdjPairs ([] : List α) = [] := fun {_} => rfl
  have hChainSing : ∀ {α : Type} (a : α), chainAdjPairs [a] = [] := fun _ => rfl
  have hChainCons2 : ∀ {α : Type} (a b : α) (xs : List α),
      chainAdjPairs (a :: b :: xs) = (a, b) :: chainAdjPairs (b :: xs) := by
    intro α a b xs
    unfold chainAdjPairs
    have hlen1 : (a :: b :: xs).length - 1 = xs.length + 1 := by simp
    have hlen2 : (b :: xs).length - 1 = xs.length := by simp
    rw [hlen1, hlen2, List.range_succ_eq_map]
    simp
  have hChainSplice : ∀ {α : Type} (L₁ L₂ : List α) (x : α),
      chainAdjPairs (L₁ ++ x :: L₂) = chainAdjPairs (L₁ ++ [x]) ++ chainAdjPairs (x :: L₂) := by
    intro α L₁ L₂ x
    induction L₁ with
    | nil => simp [hChainSing]
    | cons a tail ih =>
      cases tail with
      | nil => simp [hChainCons2, hChainSing]
      | cons b rest =>
        simp only [List.cons_append, hChainCons2] at ih ⊢
        rw [ih]
  have hChainRev : ∀ {α : Type} (L : List α),
      chainAdjPairs L.reverse = ((chainAdjPairs L).reverse).map Prod.swap := by
    intro α L
    induction L with
    | nil => rfl
    | cons a tail ih =>
      cases tail with
      | nil => rfl
      | cons b rest =>
        have hrev : (a :: b :: rest).reverse = rest.reverse ++ b :: [a] := by
          simp [List.reverse_cons, List.append_assoc]
        have hrev2 : rest.reverse ++ [b] = (b :: rest).reverse := by
          simp [List.reverse_cons]
        rw [hrev, hChainSplice rest.reverse [a] b, hrev2, ih]
        simp [hChainCons2, hChainSing]
  have hChainLen : ∀ {α : Type} (W : List α), (chainAdjPairs W).length = W.length - 1 := by
    intro α W
    induction W with
    | nil => rfl
    | cons a tail ih =>
      cases tail with
      | nil => rfl
      | cons b rest =>
        rw [hChainCons2, List.length_cons, ih]
        simp
  have hChainGet : ∀ {α : Type} (W : List α) (i : ℕ) (hi : i < (chainAdjPairs W).length),
      (chainAdjPairs W)[i]'hi =
        (W[i]'(by have := hChainLen W; omega), W[i + 1]'(by have := hChainLen W; omega)) := by
    intro α W
    induction W with
    | nil =>
      intro i hi
      simp [hChainNil] at hi
    | cons a tail ih =>
      intro i hi
      cases tail with
      | nil =>
        simp [hChainSing] at hi
      | cons b rest =>
        cases i with
        | zero => simp [hChainCons2]
        | succ j =>
          have hj : j < (chainAdjPairs (b :: rest)).length := by
            rw [hChainCons2, List.length_cons] at hi
            omega
          have hstep : (chainAdjPairs (a :: b :: rest))[j + 1]'hi =
              (chainAdjPairs (b :: rest))[j]'hj := by
            simp [hChainCons2]
          rw [hstep, ih j hj]
          simp only [List.getElem_cons_succ]
  let cycAdjPairs : ∀ {α : Type}, List α → List (α × α) := fun W =>
    (List.finRange W.length).map (fun i =>
      (W[i.val]'i.isLt,
       W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
  have hCycCons : ∀ {α : Type} (x : α) (xs : List α),
      cycAdjPairs (x :: xs) = chainAdjPairs ((x :: xs) ++ [x]) := by
    intro α x xs
    apply List.ext_getElem
    · simp [cycAdjPairs, hChainLen]
    · intro i hi₁ hi₂
      have hi : i < (x :: xs).length := by simpa [cycAdjPairs] using hi₁
      have hL : (cycAdjPairs (x :: xs))[i]'hi₁ =
          ((x :: xs)[i]'hi,
           (x :: xs)[(i + 1) % (x :: xs).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) := by
        simp [cycAdjPairs]
      rw [hL, hChainGet ((x :: xs) ++ [x]) i hi₂]
      apply Prod.ext
      · dsimp only
        rw [List.getElem_append_left]
      · dsimp only
        by_cases hlt : i + 1 < (x :: xs).length
        · rw [List.getElem_append_left]
          exact hGetCongr (x :: xs) _ hlt (Nat.mod_eq_of_lt hlt)
        · have heq : i + 1 = (x :: xs).length := by omega
          have hmod : (i + 1) % (x :: xs).length = 0 := by
            rw [heq, Nat.mod_self]
          have h1 : (x :: xs)[(i + 1) % (x :: xs).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = x := by
            rw [hGetCongr (x :: xs) _ (Nat.zero_lt_succ xs.length) hmod]
            rfl
          have hle : (x :: xs).length ≤ i + 1 := by omega
          have h2 : ((x :: xs) ++ [x])[i + 1]'(by have := hChainLen ((x :: xs) ++ [x]); omega) = x := by
            rw [List.getElem_append_right hle]
            simp
          rw [h1, h2]
  have hPolyEdgeCyc : ∀ (W : List SkelVert) (ev : SkelVert → ℝ × ℝ),
      polyEdgeSet2D (W.map ev) =
        ⋃ uv ∈ cycAdjPairs W, segment ℝ (ev uv.1) (ev uv.2) := by
    intro W ev
    have hlen : (W.map ev).length = W.length := List.length_map _
    ext z
    simp only [polyEdgeSet2D, cycAdjPairs, Set.mem_iUnion, exists_prop, List.mem_map,
      List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hz⟩
      let iW : Fin W.length := ⟨i.val, hlen ▸ i.isLt⟩
      refine ⟨(W[iW.val]'iW.isLt,
        W[(iW.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iW.isLt))),
        ⟨iW, rfl⟩, ?_⟩
      simpa [iW, hlen] using hz
    · rintro ⟨uv, ⟨iW, rfl⟩, hz⟩
      let iM : Fin (W.map ev).length := ⟨iW.val, hlen.symm ▸ iW.isLt⟩
      refine ⟨iM, ?_⟩
      simpa [iM, hlen] using hz
  
  have hPortAudit :
      (List.range 44).all (fun p =>
        let a := (diagramAllArcsFlat mirrorConwayDiagram).getD p 0
        let q := sigmaArcFlat mirrorConwayDiagram p
        decide (1 ≤ a ∧ a ≤ 22) &&
        decide ((if refPortIn mirrorConwayDiagram p then (arcEndCrossing a).val else (arcStartCrossing a).val) = p / 4) &&
        decide ((if refPortIn mirrorConwayDiagram p then (arcStartCrossing a).val else (arcEndCrossing a).val) = q / 4) &&
        decide (q < 44) &&
        decide ((diagramAllArcsFlat mirrorConwayDiagram).getD q 0 = a) &&
        decide (refPortIn mirrorConwayDiagram q = !refPortIn mirrorConwayDiagram p)) = true := by
    decide
  have hFaceAudit :
      (List.finRange 13).all (fun h =>
        let ps := mirrorFacePorts h
        let vs := ps.map (· / 4)
        decide (ps ≠ []) &&
        ps.all (fun p =>
          let a := (diagramAllArcsFlat mirrorConwayDiagram).getD p 0
          decide (p < 44) &&
          decide (1 ≤ a ∧ a ≤ 22) &&
          decide ((arcStartCrossing a).val ∈ vs) &&
          decide ((arcEndCrossing a).val ∈ vs)) &&
        (chainAdjPairs (ps ++ [ps.getD 0 0])).all
          (fun pq => decide ((sigmaArcFlat mirrorConwayDiagram pq.1) / 4 = pq.2 / 4))) = true := by
    decide
  have hWitAudit :
      (List.finRange 13).all (fun h =>
        decide (h.val < 2) ||
        (let ps := mirrorFacePorts h
         let faceArcs := ps.map (fun p => (diagramAllArcsFlat mirrorConwayDiagram).getD p 0)
         let faceVerts := ps.map (· / 4)
         let qs := mirrorWitnessPorts h
         let p₀ := ps.getD 0 0
         let p_last := ps.getD (ps.length - 1) 0
         let r_val := p₀ / 4
         let j_out := p₀ % 4
         let j_in := (qs.getD (qs.length - 1) 0) % 4
         decide (2 ∉ faceArcs) &&
         decide (1 ≤ qs.length) &&
         qs.all (fun q =>
           decide (q < 44) &&
           decide ((diagramAllArcsFlat mirrorConwayDiagram).getD q 0 ∉ faceArcs)) &&
         decide (qs.getD 0 0 = 1 ∨ qs.getD 0 0 = 4) &&
         (chainAdjPairs qs).all (fun pq =>
           decide ((pq.1 / 4) ∉ faceVerts) &&
           decide ((sigmaArcFlat mirrorConwayDiagram pq.2) / 4 = pq.1 / 4)) &&
         decide (r_val < 11) &&
         decide (j_out < 4 ∧ j_in < 4) &&
         decide (j_in = (j_out + 2) % 4 ∨ j_in = (j_out + 3) % 4) &&
         decide (qs.getD (qs.length - 1) 0 = 4 * r_val + j_in) &&
         decide (p₀ = 4 * r_val + j_out) &&
         decide (sigmaArcFlat mirrorConwayDiagram p_last = 4 * r_val + (j_out + 1) % 4))) = true := by
    decide
  
  let portArc : ℕ → ℕ := fun p => (diagramAllArcsFlat mirrorConwayDiagram).getD p 0
  let dirCh : ℕ → List SkelVert := fun p =>
    let ch := arcVertIDs tc (portArc p)
    if refPortIn mirrorConwayDiagram p then ch.reverse else ch
  have hPortFacts : ∀ p < 44,
      let a := portArc p
      let q := sigmaArcFlat mirrorConwayDiagram p
      (1 ≤ a ∧ a ≤ 22) ∧
      (if refPortIn mirrorConwayDiagram p then (arcEndCrossing a).val else (arcStartCrossing a).val) = p / 4 ∧
      (if refPortIn mirrorConwayDiagram p then (arcStartCrossing a).val else (arcEndCrossing a).val) = q / 4 ∧
      q < 44 ∧
      portArc q = a ∧
      refPortIn mirrorConwayDiagram q = !refPortIn mirrorConwayDiagram p := by
    intro p hp
    have hall := List.all_eq_true.mp hPortAudit p (List.mem_range.mpr hp)
    simpa only [portArc, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hall
  have hDirChStruct : ∀ (p : ℕ) (hp : p < 44),
      let q := sigmaArcFlat mirrorConwayDiagram p
      (∃ mids : List SkelVert,
        dirCh p = (SkelVert.crossing ⟨p / 4, by omega⟩ :: mids) ++
          [SkelVert.crossing ⟨q / 4, by have := (hPortFacts p hp).2.2.2.1; omega⟩]) ∧
      dirCh q = (dirCh p).reverse := by
    intro p hp
    obtain ⟨_, hend1, hend2, hq44, hqa, hqref⟩ := hPortFacts p hp
    dsimp only
    let a := portArc p
    let mid := (List.range (arcTotalSegs tc a - 1)).map (fun j => SkelVert.arcInt a (j + 1))
    by_cases href : refPortIn mirrorConwayDiagram p = true
    · simp only [href, ↓reduceIte] at hend1 hend2
      have hEnd : arcEndCrossing a = ⟨p / 4, by omega⟩ := Fin.ext hend1
      have hStart : arcStartCrossing a = ⟨(sigmaArcFlat mirrorConwayDiagram p) / 4, by omega⟩ :=
        Fin.ext hend2
      constructor
      · refine ⟨mid.reverse, ?_⟩
        simp only [dirCh, href, ↓reduceIte, arcVertIDs, a, mid, hEnd, hStart, List.reverse_append,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      · have hqref' : refPortIn mirrorConwayDiagram (sigmaArcFlat mirrorConwayDiagram p) = false := by
          rw [hqref, href]; rfl
        simp only [dirCh, hqref', Bool.false_eq_true, ↓reduceIte, href, hqa, List.reverse_reverse]
    · have href_f : refPortIn mirrorConwayDiagram p = false := Bool.eq_false_iff.mpr href
      simp only [href_f, Bool.false_eq_true, ↓reduceIte] at hend1 hend2
      have hStart : arcStartCrossing a = ⟨p / 4, by omega⟩ := Fin.ext hend1
      have hEnd : arcEndCrossing a = ⟨(sigmaArcFlat mirrorConwayDiagram p) / 4, by omega⟩ :=
        Fin.ext hend2
      constructor
      · refine ⟨mid, ?_⟩
        simp only [dirCh, href_f, Bool.false_eq_true, ↓reduceIte, arcVertIDs, a, mid, hStart, hEnd,
          List.nil_append, List.cons_append]
      · have hqref' : refPortIn mirrorConwayDiagram (sigmaArcFlat mirrorConwayDiagram p) = true := by
          rw [hqref, href_f]; rfl
        simp only [dirCh, hqref', ↓reduceIte, href_f, Bool.false_eq_true, hqa]
  have hDirChLen : ∀ p < 44, 2 ≤ (dirCh p).length := by
    intro p hp
    rcases (hDirChStruct p hp).1 with ⟨mids, hmids⟩
    rw [hmids]
    simp
  have hDirChGet0 : ∀ (p : ℕ) (hp : p < 44) (h0 : 0 < (dirCh p).length),
      (dirCh p)[0]'h0 = SkelVert.crossing ⟨p / 4, by omega⟩ := by
    intro p hp h0
    rcases (hDirChStruct p hp).1 with ⟨mids, hmids⟩
    rw [hListCongr hmids h0 (hmids ▸ h0), List.getElem_append_left (Nat.zero_lt_succ _)]
    rfl
  have hPortStepEq : ∀ (p : ℕ) (hp : p < 44) (h1 : 1 < (dirCh p).length),
      portStepVert tc p = (dirCh p)[1]'h1 := by
    intro p _ h1
    change (dirCh p).getD 1 (SkelVert.crossing ⟨0, by decide⟩) = (dirCh p)[1]'h1
    exact List.getD_eq_getElem (dirCh p) (SkelVert.crossing ⟨0, by decide⟩) h1
  have hLinkedFlatten : ∀ (ps : List ℕ) (hps_ne : ps ≠ []) (q : ℕ) (hq : q < 44)
      (hps44 : ∀ p ∈ ps, p < 44),
      (∀ pq ∈ chainAdjPairs (ps ++ [q]), (sigmaArcFlat mirrorConwayDiagram pq.1) / 4 = pq.2 / 4) →
      (∃ tail : List SkelVert,
        ps.flatMap (fun p => (dirCh p).dropLast) =
          SkelVert.crossing ⟨(ps.getD 0 0) / 4, by
            have h0lt : 0 < ps.length := List.length_pos_iff.mpr hps_ne
            have hmem0 : ps.getD 0 0 ∈ ps := by
              rw [List.getD_eq_getElem ps 0 h0lt]
              exact List.getElem_mem h0lt
            have := hps44 _ hmem0
            omega⟩ :: tail) ∧
      chainAdjPairs (ps.flatMap (fun p => (dirCh p).dropLast) ++
          [SkelVert.crossing ⟨q / 4, by omega⟩]) =
        ps.flatMap (fun p => chainAdjPairs (dirCh p)) := by
    intro ps
    induction ps with
    | nil =>
      intro hne
      exact absurd rfl hne
    | cons p₁ rest ih =>
      intro _ q hq hps44 hLink
      have hp₁ : p₁ < 44 := hps44 p₁ (List.mem_cons_self)
      rcases (hDirChStruct p₁ hp₁).1 with ⟨mids₁, hmids₁⟩
      have hdrop₁ : (dirCh p₁).dropLast = SkelVert.crossing ⟨p₁ / 4, by omega⟩ :: mids₁ := by
        rw [hmids₁, List.dropLast_concat]
      cases rest with
      | nil =>
        have hlink₁ : (sigmaArcFlat mirrorConwayDiagram p₁) / 4 = q / 4 :=
          hLink (p₁, q) (by simp [hChainCons2, hChainSing])
        have hfin_eq : (⟨(sigmaArcFlat mirrorConwayDiagram p₁) / 4,
            by have := (hPortFacts p₁ hp₁).2.2.2.1; omega⟩ : Fin 11) = ⟨q / 4, by omega⟩ :=
          Fin.ext hlink₁
        refine ⟨⟨mids₁, ?_⟩, ?_⟩
        · simp [hdrop₁]
        · have hcat : (dirCh p₁).dropLast ++ [SkelVert.crossing ⟨q / 4, by omega⟩] = dirCh p₁ := by
            rw [hdrop₁, hmids₁, hfin_eq]
          simp [hcat]
      | cons p₂ tl =>
        have hps2_ne : p₂ :: tl ≠ [] := List.cons_ne_nil p₂ tl
        have hps2_44 : ∀ p ∈ p₂ :: tl, p < 44 := fun p hp => hps44 p (List.mem_cons_of_mem p₁ hp)
        have hp₂ : p₂ < 44 := hps2_44 p₂ List.mem_cons_self
        have hcons_app : (p₁ :: p₂ :: tl) ++ [q] = p₁ :: p₂ :: (tl ++ [q]) := rfl
        have hlink₁ : (sigmaArcFlat mirrorConwayDiagram p₁) / 4 = p₂ / 4 := by
          apply hLink (p₁, p₂)
          rw [hcons_app, hChainCons2]
          exact List.mem_cons_self
        have hLink_tail : ∀ pq ∈ chainAdjPairs ((p₂ :: tl) ++ [q]),
            (sigmaArcFlat mirrorConwayDiagram pq.1) / 4 = pq.2 / 4 := by
          intro pq hpq
          apply hLink pq
          rw [hcons_app, hChainCons2]
          exact List.mem_cons_of_mem _ hpq
        obtain ⟨⟨tail₂, hhead₂⟩, hflat₂⟩ := ih hps2_ne q hq hps2_44 hLink_tail
        have hhead₂' : (p₂ :: tl).flatMap (fun p => (dirCh p).dropLast) =
            SkelVert.crossing ⟨p₂ / 4, by omega⟩ :: tail₂ := by
          simpa using hhead₂
        have hfin₁₂ : (⟨(sigmaArcFlat mirrorConwayDiagram p₁) / 4,
            by have := (hPortFacts p₁ hp₁).2.2.2.1; omega⟩ : Fin 11) = ⟨p₂ / 4, by omega⟩ :=
          Fin.ext hlink₁
        have hcat₁ : (dirCh p₁).dropLast ++ [SkelVert.crossing ⟨p₂ / 4, by omega⟩] = dirCh p₁ := by
          rw [hdrop₁, hmids₁, hfin₁₂]
        refine ⟨⟨mids₁ ++ (p₂ :: tl).flatMap (fun p => (dirCh p).dropLast), ?_⟩, ?_⟩
        · simp [List.flatMap_cons, hdrop₁]
        · rw [List.flatMap_cons, List.append_assoc, hhead₂', List.cons_append]
          rw [hChainSplice ((dirCh p₁).dropLast) (tail₂ ++ [SkelVert.crossing ⟨q / 4, by omega⟩])
            (SkelVert.crossing ⟨p₂ / 4, by omega⟩)]
          rw [hcat₁, ← List.cons_append, ← hhead₂', hflat₂]
          simp only [List.flatMap_cons]
  have hFaceFacts : ∀ h : Fin 13,
      let ps := mirrorFacePorts h
      let vs := ps.map (· / 4)
      ps ≠ [] ∧
      (∀ p ∈ ps,
        let a := portArc p
        p < 44 ∧ 1 ≤ a ∧ a ≤ 22 ∧
        (arcStartCrossing a).val ∈ vs ∧ (arcEndCrossing a).val ∈ vs) ∧
      (∀ pq ∈ chainAdjPairs (ps ++ [ps.getD 0 0]),
        (sigmaArcFlat mirrorConwayDiagram pq.1) / 4 = pq.2 / 4) := by
    intro h
    have hall := List.all_eq_true.mp hFaceAudit h (List.mem_finRange h)
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hall
    rcases hall with ⟨⟨hne, hps⟩, hlink⟩
    refine ⟨hne, ?_, hlink⟩
    intro p hp
    have hp_all := hps p hp
    simpa only [portArc, and_assoc] using hp_all
  have hRawCyc : ∀ h : Fin 13,
      cycAdjPairs (rawFaceVertIDs tc h) =
        (mirrorFacePorts h).flatMap (fun p => chainAdjPairs (dirCh p)) := by
    intro h
    obtain ⟨hne, hps, hlink⟩ := hFaceFacts h
    set ps := mirrorFacePorts h
    have h0lt : 0 < ps.length := List.length_pos_iff.mpr hne
    have hp₀_mem : ps.getD 0 0 ∈ ps := by
      rw [List.getD_eq_getElem ps 0 h0lt]
      exact List.getElem_mem h0lt
    have hp₀_44 : ps.getD 0 0 < 44 := (hps _ hp₀_mem).1
    have hps44 : ∀ p ∈ ps, p < 44 := fun p hp => (hps p hp).1
    obtain ⟨⟨tail, hhead⟩, hflat⟩ := hLinkedFlatten ps hne (ps.getD 0 0) hp₀_44 hps44 hlink
    have hraw_eq : rawFaceVertIDs tc h = ps.flatMap (fun p => (dirCh p).dropLast) := rfl
    rw [hraw_eq, hhead, hCycCons, ← hhead, hflat]
  
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · 
    intro h ev
    obtain ⟨_, hps, _⟩ := hFaceFacts h
    refine ⟨fun p hp => (hps p hp).2, ?_⟩
    rw [hPolyEdgeCyc (rawFaceVertIDs tc h) ev, hRawCyc h]
    have hflat_union :
        (⋃ uv ∈ (mirrorFacePorts h).flatMap (fun p => chainAdjPairs (dirCh p)),
          segment ℝ (ev uv.1) (ev uv.2)) =
        (⋃ p ∈ mirrorFacePorts h,
          ⋃ uv ∈ chainAdjPairs (dirCh p), segment ℝ (ev uv.1) (ev uv.2)) := by
      ext z
      simp only [Set.mem_iUnion, List.mem_flatMap, exists_prop]
      constructor
      · rintro ⟨uv, ⟨p, hp, huv⟩, hz⟩
        exact ⟨p, hp, uv, huv, hz⟩
      · rintro ⟨p, hp, uv, huv, hz⟩
        exact ⟨uv, ⟨p, hp, huv⟩, hz⟩
    rw [hflat_union]
    apply Set.iUnion_congr
    intro p
    apply Set.iUnion_congr
    intro _
    set ch := arcVertIDs tc (portArc p)
    by_cases href : refPortIn mirrorConwayDiagram p = true
    · have hdir : dirCh p = ch.reverse := by simp [dirCh, href, ch]
      rw [hdir, hChainRev ch]
      ext z
      simp only [Set.mem_iUnion, List.mem_map, List.mem_reverse, exists_prop]
      constructor
      · rintro ⟨uv, ⟨ab, hab, rfl⟩, hz⟩
        refine ⟨ab, hab, ?_⟩
        simpa only [Prod.fst_swap, Prod.snd_swap, segment_symm ℝ] using hz
      · rintro ⟨ab, hab, hz⟩
        refine ⟨ab.swap, ⟨ab, hab, rfl⟩, ?_⟩
        simpa only [Prod.fst_swap, Prod.snd_swap, segment_symm ℝ] using hz
    · have href_f : refPortIn mirrorConwayDiagram p = false := Bool.eq_false_iff.mpr href
      have hdir : dirCh p = ch := by simp [dirCh, href_f, ch]
      rw [hdir]
  · 
    have hArc2Segs : arcTotalSegs tc 2 = 3 + tc.1.1 + tc.1.2 := by
      have hs : arcStartIsOver 2 = true := by decide
      have he : arcEndIsOver 2 = false := by decide
      simp only [arcTotalSegs, hs, he, ↓reduceIte, Bool.false_eq_true]
      change 2 + (tc.1.1 + 1 + tc.1.2) + 0 = 3 + tc.1.1 + tc.1.2
      omega
    set mid₂ := (List.range (arcTotalSegs tc 2 - 1)).map (fun j => SkelVert.arcInt 2 (j + 1))
    have hmid₂_len : mid₂.length = 2 + tc.1.1 + tc.1.2 := by
      simp only [mid₂, List.length_map, List.length_range]
      omega
    let D₄ : List SkelVert := SkelVert.crossing (arcEndCrossing 2) :: mid₂.reverse
    have hD₄_eq : (dirCh 4).dropLast = D₄ := by
      have ha4 : portArc 4 = 2 := by decide
      have hr4 : refPortIn mirrorConwayDiagram 4 = true := by decide
      have hdir4 : dirCh 4 = D₄ ++ [SkelVert.crossing (arcStartCrossing 2)] := by
        simp only [dirCh, ha4, hr4, ↓reduceIte, arcVertIDs, mid₂, D₄,
          List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append]
      rw [hdir4, List.dropLast_concat]
    let rest₀ := ([0, 33, 39, 43, 8] : List ℕ).flatMap (fun p => (dirCh p).dropLast)
    have hP0_eq : polyVertIDs tc ⟨0, by decide⟩ = D₄ ++ rest₀ := by
      change rawFaceVertIDs tc ⟨0, by decide⟩ = D₄ ++ rest₀
      change ([4, 0, 33, 39, 43, 8] : List ℕ).flatMap (fun p => (dirCh p).dropLast) = D₄ ++ rest₀
      rw [List.flatMap_cons, hD₄_eq]
    have hD₄_len : D₄.length = 3 + tc.1.1 + tc.1.2 := by
      simp [D₄, hmid₂_len]
      omega
    have hi_D₄ : tc.1.2 < D₄.length := by omega
    have hi1_D₄ : tc.1.2 + 1 < D₄.length := by omega
    have hi_P0 : tc.1.2 < (polyVertIDs tc ⟨0, by decide⟩).length := by
      rw [hP0_eq, List.length_append]
      omega
    have hi1_P0 : tc.1.2 + 1 < (polyVertIDs tc ⟨0, by decide⟩).length := by
      rw [hP0_eq, List.length_append]
      omega
    refine ⟨⟨tc.1.2, hi_P0⟩, ?_, ?_⟩
    · have hget_app : (polyVertIDs tc ⟨0, by decide⟩)[tc.1.2]'hi_P0 = D₄[tc.1.2]'hi_D₄ := by
        rw [hListCongr hP0_eq hi_P0 (hP0_eq ▸ hi_P0), List.getElem_append_left hi_D₄]
      rw [hget_app]
      have hidx_pred : (tc.1.2 - 1) + 1 = tc.1.2 := by omega
      have hk_rev : tc.1.2 - 1 < mid₂.reverse.length := by
        rw [List.length_reverse, hmid₂_len]; omega
      have hD₄_cons : D₄[tc.1.2]'hi_D₄ = (mid₂.reverse)[tc.1.2 - 1]'hk_rev := by
        have hstep : D₄[(tc.1.2 - 1) + 1]'(hidx_pred.symm ▸ hi_D₄) =
            (mid₂.reverse)[tc.1.2 - 1]'hk_rev := rfl
        rw [← hstep]
        exact hGetCongr D₄ hi_D₄ _ hidx_pred.symm
      rw [hD₄_cons, List.getElem_reverse]
      have hrev_idx : mid₂.length - 1 - (tc.1.2 - 1) = 2 + tc.1.1 := by omega
      have h2_lt : 2 + tc.1.1 < mid₂.length := by omega
      rw [hGetCongr mid₂ _ h2_lt hrev_idx]
      simp [mid₂, arc2QbIdx]
      omega
    · dsimp only
      have hmod : (tc.1.2 + 1) % (polyVertIDs tc ⟨0, by decide⟩).length = tc.1.2 + 1 :=
        Nat.mod_eq_of_lt hi1_P0
      rw [hGetCongr (polyVertIDs tc ⟨0, by decide⟩) _ hi1_P0 hmod]
      have hget_app : (polyVertIDs tc ⟨0, by decide⟩)[tc.1.2 + 1]'hi1_P0 = D₄[tc.1.2 + 1]'hi1_D₄ := by
        rw [hListCongr hP0_eq hi1_P0 (hP0_eq ▸ hi1_P0), List.getElem_append_left hi1_D₄]
      rw [hget_app]
      have hk_rev : tc.1.2 < mid₂.reverse.length := by
        rw [List.length_reverse, hmid₂_len]; omega
      have hD₄_cons : D₄[tc.1.2 + 1]'hi1_D₄ = (mid₂.reverse)[tc.1.2]'hk_rev := rfl
      rw [hD₄_cons, List.getElem_reverse]
      have hrev_idx : mid₂.length - 1 - tc.1.2 = 1 + tc.1.1 := by omega
      have h1_lt : 1 + tc.1.1 < mid₂.length := by omega
      rw [hGetCongr mid₂ _ h1_lt hrev_idx]
      simp [mid₂, arc2QaIdx]
      omega
  · 
    refine ⟨⟨2, by simp [polyVertIDs]⟩, ?_, ?_⟩
    · simp [polyVertIDs]
    · simp [polyVertIDs]
  · 
    let f1 := rawFaceVertIDs tc ⟨1, by decide⟩
    let pref := f1.drop (arc2QbIdx tc) ++ f1.take (arc2QaIdx tc + 1)
    let box6 : List SkelVert :=
      [SkelVert.box ⟨0, by decide⟩, SkelVert.box ⟨1, by decide⟩,
       SkelVert.box ⟨2, by decide⟩, SkelVert.box ⟨3, by decide⟩,
       SkelVert.box ⟨4, by decide⟩, SkelVert.box ⟨5, by decide⟩]
    have hP13 : polyVertIDs tc ⟨13, by decide⟩ = pref ++ box6 := by
      simp [polyVertIDs, f1, pref, box6]
    have hP13_len : (polyVertIDs tc ⟨13, by decide⟩).length = pref.length + 6 := by
      rw [hP13, @List.length_append _ pref box6]
      rfl
    have hi_P13 : pref.length < (polyVertIDs tc ⟨13, by decide⟩).length := by omega
    have hi1_P13 : pref.length + 1 < (polyVertIDs tc ⟨13, by decide⟩).length := by omega
    refine ⟨⟨pref.length, hi_P13⟩, ?_, ?_⟩
    · rw [hListCongr hP13 hi_P13 (hP13 ▸ hi_P13), List.getElem_append_right (Nat.le_refl _)]
      simp [box6]
    · dsimp only
      have hmod : (pref.length + 1) % (polyVertIDs tc ⟨13, by decide⟩).length = pref.length + 1 :=
        Nat.mod_eq_of_lt hi1_P13
      rw [hGetCongr (polyVertIDs tc ⟨13, by decide⟩) _ hi1_P13 hmod]
      rw [hListCongr hP13 hi1_P13 (hP13 ▸ hi1_P13), List.getElem_append_right (Nat.le_succ _)]
      have hsub : pref.length + 1 - pref.length = 1 := by omega
      simp [hsub, box6]
  · 
    intro h hh2
    dsimp only
    set ps := mirrorFacePorts h
    set W := rawFaceVertIDs tc h
    set L := W.length
    set faceArcs := ps.map portArc
    set faceVerts := ps.map (· / 4)
    set qs := mirrorWitnessPorts h
    have hwit_raw := List.all_eq_true.mp hWitAudit h (List.mem_finRange h)
    have hnot_lt2 : decide (h.val < 2) = false := decide_eq_false (by omega)
    rw [hnot_lt2, Bool.false_or] at hwit_raw
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc] at hwit_raw
    rcases hwit_raw with
      ⟨h2not, hqs_len, hqs_all, hqs0_or, hqs_adj, hr_lt, hj_out_lt, hj_in_lt, hj_in_or,
       hqs_last_d, hp₀_eq, hp_arr_eq⟩
    refine ⟨h2not, hqs_len, hqs_all, ?_, ?_, ?_⟩
    · intro hq0
      rw [← List.getD_eq_getElem qs 0 hq0]
      exact hqs0_or
    · intro k hk1
      have hk_ch : k < (chainAdjPairs qs).length := by
        rw [hChainLen qs]
        omega
      have hmem_k : (qs[k]'(Nat.lt_of_succ_lt hk1), qs[k + 1]'hk1) ∈ chainAdjPairs qs := by
        have hget := hChainGet qs k hk_ch
        rw [← hget]
        exact List.getElem_mem hk_ch
      exact hqs_adj _ hmem_k
    · set p₀ := ps.getD 0 0
      set p_last := ps.getD (ps.length - 1) 0
      let r : Fin 11 := ⟨p₀ / 4, hr_lt⟩
      let j_out : ℕ := p₀ % 4
      let j_in : ℕ := (qs.getD (qs.length - 1) 0) % 4
      refine ⟨r, j_out, j_in, hj_out_lt, hj_in_lt, hj_in_or, ?_, ?_⟩
      · intro hql
        rw [← List.getD_eq_getElem qs 0 hql]
        exact hqs_last_d
      · intro h0 h1 hL
        obtain ⟨hps_ne, hps_facts, _⟩ := hFaceFacts h
        set C := cycAdjPairs W
        have hC_len : C.length = L := by simp [C, cycAdjPairs, L]
        have hC_flat : C = ps.flatMap (fun p => chainAdjPairs (dirCh p)) := hRawCyc h
        
        have h01 : W[0]'h0 = SkelVert.crossing r ∧
            W[1]'h1 = portStepVert tc (4 * r.val + j_out) := by
          have h0_C : 0 < C.length := hC_len.symm ▸ h0
          have hC0_lhs : C[0]'h0_C = (W[0]'h0, W[1]'h1) := by
            have hraw0 : C[0]'h0_C =
                (W[0]'h0, W[(0 + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h0))) := by
              simp [C, cycAdjPairs, L]
            rw [hraw0]
            refine Prod.ext rfl ?_
            exact hGetCongr W _ h1 (Nat.mod_eq_of_lt h1)
          have hps_pos : 0 < ps.length := List.length_pos_iff.mpr hps_ne
          have hp₀_mem : p₀ ∈ ps := by
            dsimp [p₀]
            rw [List.getD_eq_getElem ps 0 hps_pos]
            exact List.getElem_mem hps_pos
          have hp₀_44 : p₀ < 44 := (hps_facts p₀ hp₀_mem).1
          have hdir0_len : 2 ≤ (dirCh p₀).length := hDirChLen p₀ hp₀_44
          have hch0_pos : 0 < (chainAdjPairs (dirCh p₀)).length := by
            rw [hChainLen]; omega
          have hps_cons : ∃ tl, ps = p₀ :: tl := by
            cases hps_eq : ps with
            | nil => exact absurd hps_eq hps_ne
            | cons hd tl =>
              have hhd : p₀ = hd := by simp [p₀, hps_eq]
              exact ⟨tl, hhd ▸ rfl⟩
          rcases hps_cons with ⟨tl, hps_eq⟩
          have hflat0 : C[0]'h0_C = (chainAdjPairs (dirCh p₀))[0]'hch0_pos := by
            have hC_app : C = chainAdjPairs (dirCh p₀) ++
                tl.flatMap (fun p => chainAdjPairs (dirCh p)) := by
              rw [hC_flat, hps_eq, List.flatMap_cons]
            rw [hListCongr hC_app h0_C (hC_app ▸ h0_C), List.getElem_append_left hch0_pos]
          rw [hChainGet (dirCh p₀) 0 hch0_pos] at hflat0
          have hd0 : (dirCh p₀)[0]'(by omega) = SkelVert.crossing r := by
            rw [hDirChGet0 p₀ hp₀_44 (by omega)]
          have hd1 : (dirCh p₀)[1]'(by omega) = portStepVert tc (4 * r.val + j_out) := by
            rw [← hPortStepEq p₀ hp₀_44 (by omega)]
            exact congrArg (portStepVert tc) hp₀_eq
          rw [hd0, hd1] at hflat0
          exact Prod.mk.inj (hC0_lhs.symm.trans hflat0)
        
        have hlast_eq : W[L - 1]'hL = portStepVert tc (4 * r.val + (j_out + 1) % 4) := by
          have hL_C : L - 1 < C.length := hC_len.symm ▸ hL
          have hCL_lhs : (C[L - 1]'hL_C).1 = W[L - 1]'hL := by
            simp [C, cycAdjPairs]
          have hps_pos : 0 < ps.length := List.length_pos_iff.mpr hps_ne
          have hps_last_lt : ps.length - 1 < ps.length := by omega
          have hp_last_get : ps.getLast hps_ne = p_last := by
            rw [List.getLast_eq_getElem hps_ne]
            exact (List.getD_eq_getElem ps 0 hps_last_lt).symm
          have hp_last_mem : p_last ∈ ps := by
            rw [← hp_last_get]
            exact List.getLast_mem hps_ne
          have hp_last_44 : p_last < 44 := (hps_facts p_last hp_last_mem).1
          have hps_split : ps = ps.dropLast ++ [p_last] := by
            rw [← hp_last_get, List.dropLast_append_getLast hps_ne]
          let A := ps.dropLast.flatMap (fun p => chainAdjPairs (dirCh p))
          let B := chainAdjPairs (dirCh p_last)
          have hC_AB : C = A ++ B := by
            rw [hC_flat, hps_split, List.flatMap_append]
            simp [A, B]
          have hAB_len : A.length + B.length = L := by
            rw [← hC_len, hC_AB, List.length_append]
          have hdir_last_len : 2 ≤ (dirCh p_last).length := hDirChLen p_last hp_last_44
          have hB_len : B.length = (dirCh p_last).length - 1 := hChainLen (dirCh p_last)
          have hA_le : A.length ≤ L - 1 := by omega
          have hB_idx_lt : B.length - 1 < B.length := by omega
          have hCL_rhs : C[L - 1]'hL_C = B[B.length - 1]'hB_idx_lt := by
            rw [hListCongr hC_AB hL_C (hC_AB ▸ hL_C), List.getElem_append_right hA_le]
            exact hGetCongr B _ hB_idx_lt (by omega)
          have hB_fst : (B[B.length - 1]'hB_idx_lt).1 =
              (dirCh p_last)[(dirCh p_last).length - 2]'(by omega) := by
            rw [hChainGet (dirCh p_last) (B.length - 1) hB_idx_lt]
            dsimp only
            exact hGetCongr (dirCh p_last) _ (by omega) (by omega)
          let p_arr := sigmaArcFlat mirrorConwayDiagram p_last
          have hp_arr_44 : p_arr < 44 := (hPortFacts p_last hp_last_44).2.2.2.1
          have hdir_arr_rev : dirCh p_arr = (dirCh p_last).reverse :=
            (hDirChStruct p_last hp_last_44).2
          have hstep_arr : portStepVert tc p_arr =
              (dirCh p_last)[(dirCh p_last).length - 2]'(by omega) := by
            have h1_arr : 1 < (dirCh p_arr).length := by
              have := hDirChLen p_arr hp_arr_44; omega
            rw [hPortStepEq p_arr hp_arr_44 h1_arr]
            rw [hListCongr hdir_arr_rev h1_arr (hdir_arr_rev ▸ h1_arr), List.getElem_reverse]
            exact hGetCongr (dirCh p_last) _ (by omega) (by omega)
          calc W[L - 1]'hL
              = (C[L - 1]'hL_C).1 := hCL_lhs.symm
            _ = (B[B.length - 1]'hB_idx_lt).1 := congrArg Prod.fst hCL_rhs
            _ = (dirCh p_last)[(dirCh p_last).length - 2]'(by omega) := hB_fst
            _ = portStepVert tc p_arr := hstep_arr.symm
            _ = portStepVert tc (4 * r.val + (j_out + 1) % 4) :=
                congrArg (portStepVert tc) hp_arr_eq
        exact ⟨h01.1, h01.2, hlast_eq⟩


theorem normalized_polygon_port_rays_and_arc_avoidance (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray R : ℝ) (tc : TargetCounts)
    (hWind : WindingEngineSpec)
    (hNorm : NormalizedMirrorData P τ k_ray η_ray)
    (hR : 0 < R)
    (hInHalf : P.image ⊆ openCube3 (R / 2))
    (hValidTc : ValidTargetFor τ k_ray tc)
    (hArc : ArcParamSpec P τ k_ray η_ray R tc) :
    let ev := evalSkelVert P τ k_ray η_ray R tc
    let qa := ev (SkelVert.arcInt 2 (arc2QaIdx tc))
    let qb := ev (SkelVert.arcInt 2 (arc2QbIdx tc))
    let mid2 := (1 / 2 : ℝ) • qb + (1 / 2 : ℝ) • qa
    (0 < η_ray / 2 ∧ η_ray / 2 < R) ∧
    (qb.2 < qa.2 ∧ ∀ x : ℝ, mid2.1 < x → (x, mid2.2) ∉ projXY '' P.image) ∧
    (∀ (r : Fin 11) (j : ℕ),
      0 < det2D (portRayVec P.vertices τ r j) (portRayVec P.vertices τ r (j + 1)) ∧
      portRayVec P.vertices τ r (j + 2) = -portRayVec P.vertices τ r j) ∧
    (∀ p : ℕ, ∀ hp : p < 44,
      let r : Fin 11 := ⟨p / 4, by omega⟩
      ∃ lam : ℝ, 0 < lam ∧
        ev (portStepVert tc p) = ev (SkelVert.crossing r) + lam • portRayVec P.vertices τ r (p % 4)) ∧
    (∀ (Q : List (ℝ × ℝ)) (faceArcs faceVerts : List ℕ),
      3 ≤ Q.length →
      (∀ p ∈ Q, p ∈ closedSquare2 R) →
      (∀ a ∈ faceArcs,
        1 ≤ a ∧ a ≤ 22 ∧
        (arcStartCrossing a).val ∈ faceVerts ∧
        (arcEndCrossing a).val ∈ faceVerts) →
      polyEdgeSet2D Q ⊆
        (⋃ a ∈ faceArcs,
          ⋃ uv ∈ chainAdjPairs (arcVertIDs tc a),
            segment ℝ (ev uv.1) (ev uv.2)) →
      polyEdgeSet2D Q ⊆ projXY '' P.image ∧
      (2 ∉ faceArcs → wRay Q mid2 = 0) ∧
      (∀ q₀ : ℕ, ∀ hq₀ : q₀ < 44,
        2 ∉ faceArcs → (q₀ = 1 ∨ q₀ = 4) → (q₀ / 4) ∉ faceVerts →
        wRay Q (ev (SkelVert.crossing ⟨q₀ / 4, by omega⟩)) = wRay Q mid2) ∧
      (∀ q : ℕ, ∀ hq : q < 44,
        (diagramAllArcsFlat mirrorConwayDiagram).getD q 0 ∉ faceArcs →
        (q / 4) ∉ faceVerts →
        ((sigmaArcFlat mirrorConwayDiagram q) / 4) ∉ faceVerts →
        ∀ hprev : (sigmaArcFlat mirrorConwayDiagram q) / 4 < 11,
        wRay Q (ev (SkelVert.crossing ⟨q / 4, by omega⟩)) =
          wRay Q (ev (SkelVert.crossing ⟨(sigmaArcFlat mirrorConwayDiagram q) / 4, hprev⟩))) ∧
      (∀ q₀ : ℕ, ∀ hq₀ : q₀ < 44,
        2 ∉ faceArcs → (q₀ = 1 ∨ q₀ = 4) →
        ∀ ρ : ℝ, 0 < ρ →
        ∃ τ_in : ℝ, 0 < τ_in ∧ τ_in < ρ ∧
          wRay Q (ev (SkelVert.crossing ⟨q₀ / 4, by omega⟩) +
            τ_in • portRayVec P.vertices τ ⟨q₀ / 4, by omega⟩ (q₀ % 4)) = wRay Q mid2) ∧
      (∀ q : ℕ, ∀ hq : q < 44,
        (diagramAllArcsFlat mirrorConwayDiagram).getD q 0 ∉ faceArcs →
        ((sigmaArcFlat mirrorConwayDiagram q) / 4) ∉ faceVerts →
        ∀ (hprev : (sigmaArcFlat mirrorConwayDiagram q) / 4 < 11) (ρ : ℝ), 0 < ρ →
        ∃ τ_in : ℝ, 0 < τ_in ∧ τ_in < ρ ∧
          wRay Q (ev (SkelVert.crossing ⟨q / 4, by omega⟩) +
            τ_in • portRayVec P.vertices τ ⟨q / 4, by omega⟩ (q % 4)) =
            wRay Q (ev (SkelVert.crossing ⟨(sigmaArcFlat mirrorConwayDiagram q) / 4, hprev⟩)))) :=
by
  
  have hPortComb : ∀ p ∈ List.range 44,
      let r := p / 4
      let j := p % 4
      let c := mirrorConwayDiagram.getD r (0, 0, 0, 0, true)
      let a := (diagramAllArcsFlat mirrorConwayDiagram).getD p 0
      1 ≤ a ∧ a ≤ 22 ∧
      (if refPortIn mirrorConwayDiagram p then
        (arcEndCrossing a).val = r ∧
        (arcStartCrossing a).val = (sigmaArcFlat mirrorConwayDiagram p) / 4 ∧
        ((j = 0 ∧ a = c.1) ∨
         (j = 1 ∧ crossingIsPos c = false ∧ a = crossingOverIn c) ∨
         (j = 3 ∧ crossingIsPos c = true ∧ a = crossingOverIn c))
       else
        (arcStartCrossing a).val = r ∧
        (arcEndCrossing a).val = (sigmaArcFlat mirrorConwayDiagram p) / 4 ∧
        ((j = 2 ∧ (a = c.1 + 1 ∨ (a = 1 ∧ c.1 = 22))) ∨
         (j = 1 ∧ crossingIsPos c = true ∧ a = crossingOverIn c + 1) ∨
         (j = 3 ∧ crossingIsPos c = false ∧ a = crossingOverIn c + 1))) := by
    decide
  have hArcEndComb : ∀ k ∈ List.range 22,
      let b := k + 1
      let r := arcEndCrossing b
      let c := mirrorConwayDiagram.getD r.val (0, 0, 0, 0, true)
      c.1 = b ∨ crossingOverIn c = b := by
    decide
  dsimp only
  
  have hCell :
      (∀ (t : ℝ) (q : ℤ),
        plCurve P.vertices (t + (q : ℝ) * (P.vertices.length : ℝ)) = plCurve P.vertices t ∧
        deriv (projXY ∘ plCurve P.vertices) (t + (q : ℝ) * (P.vertices.length : ℝ)) =
          deriv (projXY ∘ plCurve P.vertices) t) ∧
      (∀ t : ℝ, plCurve P.vertices t ∈ P.image) ∧
      (∀ m : ℤ,
        (∀ α ∈ Set.Icc (0 : ℝ) 1,
          (projXY ∘ plCurve P.vertices) ((m : ℝ) + α) =
            (1 - α) • (projXY ∘ plCurve P.vertices) (m : ℝ) +
              α • (projXY ∘ plCurve P.vertices) ((m : ℝ) + 1)) ∧
        (∀ s₀ s₁ : ℝ, (m : ℝ) ≤ s₀ → s₀ ≤ s₁ → s₁ ≤ (m : ℝ) + 1 →
          (projXY ∘ plCurve P.vertices) '' Set.Icc s₀ s₁ =
            segment ℝ ((projXY ∘ plCurve P.vertices) s₀) ((projXY ∘ plCurve P.vertices) s₁)) ∧
        (∀ t ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1), ∀ s ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
          (projXY ∘ plCurve P.vertices) s =
            (projXY ∘ plCurve P.vertices) t +
              (s - t) • deriv (projXY ∘ plCurve P.vertices) t)) := by
    set V := P.vertices
    have hV : 3 ≤ V.length := P.three_le
    have hProjLin : ∀ (a b : ℝ) (X Y : R3),
        projXY (a • X + b • Y) = a • projXY X + b • projXY Y := by
      intro a b X Y
      ext <;> simp [projXY]
    have hN_ne : V.length ≠ 0 := by omega
    have hN_pos : 0 < V.length := by omega
    have hN_zpos : (0 : ℤ) < (V.length : ℤ) := by omega
    have hN_rpos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr hN_pos
    have hN_rne : (V.length : ℝ) ≠ 0 := ne_of_gt hN_rpos
    have hPerCurve : ∀ (t : ℝ) (q : ℤ),
        plCurve V (t + (q : ℝ) * (V.length : ℝ)) = plCurve V t := by
      intro t q
      have hdiv : (t + (q : ℝ) * (V.length : ℝ)) / (V.length : ℝ) =
          t / (V.length : ℝ) + (q : ℝ) := by
        rw [add_div, mul_div_cancel_right₀ _ hN_rne]
      have hfl : Int.floor ((t + (q : ℝ) * (V.length : ℝ)) / (V.length : ℝ)) =
          Int.floor (t / (V.length : ℝ)) + q := by
        rw [hdiv, Int.floor_add_intCast]
      have hs : (t + (q : ℝ) * (V.length : ℝ)) -
          (V.length : ℝ) * (Int.floor ((t + (q : ℝ) * (V.length : ℝ)) / (V.length : ℝ)) : ℝ) =
          t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) := by
        rw [hfl]
        push_cast
        ring
      unfold plCurve
      simp only [hN_ne, ↓reduceDIte, hs]
    have hPerDeriv : ∀ (t : ℝ) (q : ℤ),
        deriv (projXY ∘ plCurve V) (t + (q : ℝ) * (V.length : ℝ)) =
          deriv (projXY ∘ plCurve V) t := by
      intro t q
      let c : ℝ := (q : ℝ) * (V.length : ℝ)
      have hfun : (fun x : ℝ => (projXY ∘ plCurve V) (x + c)) = projXY ∘ plCurve V := by
        funext x
        exact congrArg projXY (hPerCurve x q)
      calc deriv (projXY ∘ plCurve V) (t + c)
          = deriv (fun x : ℝ => (projXY ∘ plCurve V) (x + c)) t :=
            (deriv_comp_add_const (projXY ∘ plCurve V) c t).symm
        _ = deriv (projXY ∘ plCurve V) t := by rw [hfun]
    have hRange : ∀ t : ℝ, plCurve V t ∈ P.image := by
      intro t
      let q : ℤ := Int.floor (t / (V.length : ℝ))
      let s : ℝ := t - (V.length : ℝ) * (q : ℝ)
      have h1 : (q : ℝ) ≤ t / (V.length : ℝ) := Int.floor_le _
      have h2 : t / (V.length : ℝ) < (q : ℝ) + 1 := Int.lt_floor_add_one _
      have hs0 : 0 ≤ s := by
        have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hN_rpos)
        rw [mul_div_cancel₀ _ hN_rne] at hmul
        dsimp only [s]; linarith
      have hsN : s < (V.length : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left h2 hN_rpos
        rw [mul_div_cancel₀ _ hN_rne] at hmul
        dsimp only [s]; linarith
      refine ⟨s, ⟨hs0, hsN⟩, ?_⟩
      have ht_eq : t = s + (q : ℝ) * (V.length : ℝ) := by dsimp only [s]; ring
      rw [ht_eq, hPerCurve s q]
    have hCellBase : ∀ (r : ℤ) (hr0 : 0 ≤ r) (hrN : r < (V.length : ℤ))
        (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1),
        have hr_lt : r.toNat < V.length := by omega
        plCurve V ((r : ℝ) + α) =
          (1 - α) • V[r.toNat]'hr_lt +
            α • V[(r.toNat + 1) % V.length]'(Nat.mod_lt _ hN_pos) := by
      intro r hr0 hrN α hα0 hα1 hr_lt
      have hr1_le : (r : ℝ) + 1 ≤ (V.length : ℝ) := by
        exact_mod_cast (by omega : r + 1 ≤ (V.length : ℤ))
      have hx0 : 0 ≤ (r : ℝ) + α := by
        have : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
        linarith
      have hxN : (r : ℝ) + α < (V.length : ℝ) := by linarith
      have hfl_div : Int.floor (((r : ℝ) + α) / (V.length : ℝ)) = 0 := by
        rw [Int.floor_eq_iff]
        norm_num
        exact ⟨div_nonneg hx0 (le_of_lt hN_rpos), (div_lt_one hN_rpos).mpr hxN⟩
      have hfl_α : Int.floor α = 0 := by
        rw [Int.floor_eq_iff]
        norm_num
        exact ⟨hα0, hα1⟩
      have hfl_s : Int.floor ((r : ℝ) + α) = r := by
        rw [Int.floor_intCast_add, hfl_α, add_zero]
      have hs_eq : ((r : ℝ) + α) - (V.length : ℝ) *
          (Int.floor (((r : ℝ) + α) / (V.length : ℝ)) : ℝ) = (r : ℝ) + α := by
        rw [hfl_div]; push_cast; ring
      have hk_nat : r.toNat % V.length = r.toNat := Nat.mod_eq_of_lt hr_lt
      have hk_cast : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hr0)
      have hα_sub : (r : ℝ) + α - (r : ℝ) = α := by ring
      unfold plCurve
      simp only [hN_ne, ↓reduceDIte, hs_eq, hfl_s, hk_nat, hk_cast, hα_sub]
    have hIntLookup : ∀ n : ℤ,
        have hn_lt : (n % (V.length : ℤ)).toNat < V.length := by
          have h0 := Int.emod_nonneg n (by omega : (V.length : ℤ) ≠ 0)
          have h1 := Int.emod_lt_of_pos n hN_zpos
          omega
        plCurve V (n : ℝ) = V[(n % (V.length : ℤ)).toNat]'hn_lt := by
      intro n hn_lt
      let r := n % (V.length : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
      have hrN : r < (V.length : ℤ) := Int.emod_lt_of_pos n hN_zpos
      have hn_decomp : (n : ℝ) = ((r : ℝ) + 0) + ((n / (V.length : ℤ) : ℤ) : ℝ) * (V.length : ℝ) := by
        have hdiv := Int.emod_add_mul_ediv n (V.length : ℤ)
        have hcast : ((r + (V.length : ℤ) * (n / (V.length : ℤ)) : ℤ) : ℝ) = (n : ℝ) := by
          exact_mod_cast hdiv
        push_cast at hcast
        linarith
      rw [hn_decomp, hPerCurve ((r : ℝ) + 0) (n / (V.length : ℤ)),
        hCellBase r hr0 hrN 0 le_rfl zero_lt_one]
      simp [r]
    refine ⟨fun t q => ⟨hPerCurve t q, hPerDeriv t q⟩, hRange, fun m => ?_⟩
    set f : ℝ → ℝ × ℝ := projXY ∘ plCurve V
    let r := m % (V.length : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg m (by omega)
    have hrN : r < (V.length : ℤ) := Int.emod_lt_of_pos m hN_zpos
    have hr_lt : r.toNat < V.length := by omega
    have hSuccIdx : ((m + 1) % (V.length : ℤ)).toNat = (r.toNat + 1) % V.length := by
      have hm_eq : m = r + (m / (V.length : ℤ)) * (V.length : ℤ) := by
        have h := Int.emod_add_mul_ediv m (V.length : ℤ)
        linarith
      by_cases hlt : r + 1 < (V.length : ℤ)
      · have hm1 : (m + 1) % (V.length : ℤ) = r + 1 := by
          have h1 : m + 1 = (r + 1) + (m / (V.length : ℤ)) * (V.length : ℤ) := by linarith
          rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hlt]
        have hnat_lt : r.toNat + 1 < V.length := by omega
        rw [hm1, Nat.mod_eq_of_lt hnat_lt]
        omega
      · have hr_eq : r + 1 = (V.length : ℤ) := by omega
        have hm1 : (m + 1) % (V.length : ℤ) = 0 := by
          have h1 : m + 1 = 0 + (m / (V.length : ℤ) + 1) * (V.length : ℤ) := by linarith
          rw [h1, Int.add_mul_emod_self_right]
          simp
        have hnat_eq : r.toNat + 1 = V.length := by omega
        rw [hm1, hnat_eq, Nat.mod_self]
        rfl
    have hm_val : plCurve V (m : ℝ) = V[r.toNat]'hr_lt := hIntLookup m
    have hm1_val : plCurve V ((m : ℝ) + 1) =
        V[(r.toNat + 1) % V.length]'(Nat.mod_lt _ hN_pos) := by
      have hcast : (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) := by push_cast; ring
      rw [hcast, hIntLookup (m + 1)]
      congr 1
    have hInterp : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        f ((m : ℝ) + α) = (1 - α) • f (m : ℝ) + α • f ((m : ℝ) + 1) := by
      intro α ⟨hα0, hα1⟩
      rcases eq_or_lt_of_le hα1 with rfl | hα_lt
      · simp
      · have hm_decomp : (m : ℝ) + α =
            ((r : ℝ) + α) + ((m / (V.length : ℤ) : ℤ) : ℝ) * (V.length : ℝ) := by
          have hdiv := Int.emod_add_mul_ediv m (V.length : ℤ)
          have hcast : ((r + (V.length : ℤ) * (m / (V.length : ℤ)) : ℤ) : ℝ) = (m : ℝ) := by
            exact_mod_cast hdiv
          push_cast at hcast
          linarith
        have hcurve : plCurve V ((m : ℝ) + α) =
            (1 - α) • plCurve V (m : ℝ) + α • plCurve V ((m : ℝ) + 1) := by
          rw [hm_decomp, hPerCurve ((r : ℝ) + α) (m / (V.length : ℤ)),
            hCellBase r hr0 hrN α hα0 hα_lt, hm_val, hm1_val]
        change projXY (plCurve V ((m : ℝ) + α)) = _
        rw [hcurve, hProjLin]
        rfl
    let A : ℝ × ℝ := f (m : ℝ)
    let v : ℝ × ℝ := f ((m : ℝ) + 1) - f (m : ℝ)
    have hAff : ∀ x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), f x = A + (x - (m : ℝ)) • v := by
      intro x ⟨hx0, hx1⟩
      have hx_eq : x = (m : ℝ) + (x - (m : ℝ)) := by ring
      have hα : x - (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      calc f x = f ((m : ℝ) + (x - (m : ℝ))) := congrArg f hx_eq
        _ = (1 - (x - (m : ℝ))) • f (m : ℝ) + (x - (m : ℝ)) • f ((m : ℝ) + 1) :=
            hInterp (x - (m : ℝ)) hα
        _ = A + (x - (m : ℝ)) • v := by
            dsimp only [A, v]
            ext <;> simp <;> ring
    refine ⟨hInterp, ?_, ?_⟩
    · intro s₀ s₁ hs₀ hs₀₁ hs₁
      have hs₀_mem : s₀ ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := ⟨hs₀, le_trans hs₀₁ hs₁⟩
      have hs₁_mem : s₁ ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := ⟨le_trans hs₀ hs₀₁, hs₁⟩
      ext z
      constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
        rcases eq_or_lt_of_le hs₀₁ with hs_eq | hlt
        · have hxeq : x = s₀ := by linarith
          rw [hxeq, hs_eq]
          exact left_mem_segment ℝ (f s₁) (f s₁)
        · let θ : ℝ := (x - s₀) / (s₁ - s₀)
          have hpos : 0 < s₁ - s₀ := sub_pos.mpr hlt
          have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hpos)
          have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
          rw [segment_eq_image]
          refine ⟨θ, ⟨hθ0, hθ1⟩, ?_⟩
          dsimp only
          have hx_mem : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := ⟨le_trans hs₀ hx0, le_trans hx1 hs₁⟩
          have hx_eq : x = (1 - θ) * s₀ + θ * s₁ := by
            dsimp only [θ]
            field_simp [ne_of_gt hpos]
            ring
          rw [hAff s₀ hs₀_mem, hAff s₁ hs₁_mem, hAff x hx_mem, hx_eq]
          ext <;> simp <;> ring
      · rw [segment_eq_image]
        rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        dsimp only
        let x : ℝ := (1 - θ) * s₀ + θ * s₁
        have hx0 : s₀ ≤ x := by dsimp only [x]; nlinarith
        have hx1 : x ≤ s₁ := by dsimp only [x]; nlinarith
        have hx_mem : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := ⟨le_trans hs₀ hx0, le_trans hx1 hs₁⟩
        refine ⟨x, ⟨hx0, hx1⟩, ?_⟩
        rw [hAff x hx_mem, hAff s₀ hs₀_mem, hAff s₁ hs₁_mem]
        dsimp only [x]
        ext <;> simp <;> ring
    · intro t ht s hs
      let g : ℝ → ℝ × ℝ := fun x => A + (x - (m : ℝ)) • v
      have heq : f =ᶠ[nhds t] g := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
        exact hAff x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      have hg_deriv : HasDerivAt g ((1 : ℝ) • v) t :=
        (((hasDerivAt_id t).sub_const (m : ℝ)).smul_const v).const_add A
      have hf_deriv : deriv f t = v := by
        rw [heq.deriv_eq, hg_deriv.deriv, one_smul]
      rw [hf_deriv, hAff t ⟨le_of_lt ht.1, le_of_lt ht.2⟩, hAff s hs]
      ext <;> simp <;> ring
  
  rcases hNorm with ⟨_, hN100, hProj, _, _, hTau1K, hKTau2, hEtaPos, hpBot, hpTop, hEastClear⟩
  rcases hProj with ⟨_, _, _, _, hMono, hTauPer, hTauNotInt, hOpenInj, hOpenTau, hCross⟩
  set ev := evalSkelVert P τ k_ray η_ray R tc
  set f : ℝ → ℝ × ℝ := projXY ∘ plCurve P.vertices
  set pts₂ := arcParamList P τ k_ray η_ray tc 2
  set qab := arc2ParamQaQb P k_ray η_ray
  set qa := ev (SkelVert.arcInt 2 (arc2QaIdx tc))
  set qb := ev (SkelVert.arcInt 2 (arc2QbIdx tc))
  set mid2 := (1 / 2 : ℝ) • qb + (1 / 2 : ℝ) • qa
  set p_top := projXY (plCurve P.vertices (k_ray : ℝ))
  set p_bot := projXY (plCurve P.vertices ((k_ray : ℝ) + 1))
  have hp_top_f : f (k_ray : ℝ) = p_top := rfl
  have hp_bot_f : f ((k_ray : ℝ) + 1) = p_bot := rfl
  
  have hEtaBounds : 0 < η_ray / 2 ∧ η_ray / 2 < R := by
    have hmem : plCurve P.vertices (k_ray : ℝ) ∈ P.image := hCell.2.1 (k_ray : ℝ)
    have hcube := hInHalf hmem ⟨1, by decide⟩
    have hptop_lt : p_top.2 < R / 2 := (abs_lt.mp hcube).2
    constructor <;> linarith
  obtain ⟨hk_qa, hqa_qb, hqb_k1, hget_qa, hget_qb⟩ := hArc.1
  change (k_ray : ℝ) < qab.1 at hk_qa
  change qab.1 < qab.2 at hqa_qb
  change qab.2 < (k_ray : ℝ) + 1 at hqb_k1
  change pts₂.getD (arc2QaIdx tc) 0 = qab.1 at hget_qa
  change pts₂.getD (arc2QbIdx tc) 0 = qab.2 at hget_qb
  have hqa_eq_f : qa = f qab.1 := by
    change f (pts₂.getD (arc2QaIdx tc) 0) = f qab.1
    rw [hget_qa]
  have hqb_eq_f : qb = f qab.2 := by
    change f (pts₂.getD (arc2QbIdx tc) 0) = f qab.2
    rw [hget_qb]
  set α_a : ℝ := (p_top.2 - η_ray / 2) / (p_top.2 - p_bot.2)
  set α_b : ℝ := (p_top.2 + η_ray / 2) / (p_top.2 - p_bot.2)
  have hdiff_pos : 0 < p_top.2 - p_bot.2 := by linarith
  have hdiff_ne : p_top.2 - p_bot.2 ≠ 0 := ne_of_gt hdiff_pos
  have hqab1_def : qab.1 = (k_ray : ℝ) + α_a := rfl
  have hqab2_def : qab.2 = (k_ray : ℝ) + α_b := rfl
  have hαa_mem : α_a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hαb_mem : α_b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hCellK := hCell.2.2 (k_ray : ℤ)
  have hk_cast : ((k_ray : ℤ) : ℝ) = (k_ray : ℝ) := Int.cast_natCast k_ray
  have hInterpK : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      f ((k_ray : ℝ) + α) = (1 - α) • p_top + α • p_bot := by
    intro α hα
    have h1 := hCellK.1 α hα
    rw [hk_cast, hp_top_f, hp_bot_f] at h1
    exact h1
  have hqa_comb : qa = (1 - α_a) • p_top + α_a • p_bot := by
    rw [hqa_eq_f, hqab1_def]
    exact hInterpK α_a hαa_mem
  have hqb_comb : qb = (1 - α_b) • p_top + α_b • p_bot := by
    rw [hqb_eq_f, hqab2_def]
    exact hInterpK α_b hαb_mem
  have hqa_y : qa.2 = η_ray / 2 := by
    rw [hqa_comb]
    simp only [α_a, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    field_simp [hdiff_ne]
    ring
  have hqb_y : qb.2 = -(η_ray / 2) := by
    rw [hqb_comb]
    simp only [α_b, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    field_simp [hdiff_ne]
    ring
  set α_mid : ℝ := (α_a + α_b) / 2
  set t_mid2 : ℝ := (qab.1 + qab.2) / 2
  have hαmid_mem : α_mid ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> dsimp only [α_mid] <;> linarith [hαa_mem.1, hαb_mem.1, hαa_mem.2, hαb_mem.2]
  have htmid_eq : t_mid2 = (k_ray : ℝ) + α_mid := by
    simp only [t_mid2, α_mid, hqab1_def, hqab2_def]
    ring
  have hmid2_comb : mid2 = (1 - α_mid) • p_top + α_mid • p_bot := by
    simp only [mid2, α_mid, hqb_comb, hqa_comb]
    ext <;> simp <;> ring
  have hmid2_eq_f : mid2 = f t_mid2 := by
    rw [htmid_eq, hInterpK α_mid hαmid_mem, hmid2_comb]
  have hmid2_y : mid2.2 = 0 := by
    simp only [mid2, Prod.smul_snd, Prod.snd_add, smul_eq_mul, hqb_y, hqa_y]
    ring
  have hMid2Clear : ∀ x : ℝ, mid2.1 < x → (x, mid2.2) ∉ projXY '' P.image := by
    intro x hx
    have hy_in : ((1 - α_mid) • p_top + α_mid • p_bot).2 ∈ Set.Icc (-η_ray) η_ray := by
      rw [← hmid2_comb, hmid2_y]
      exact ⟨by linarith, by linarith⟩
    have hx' : ((1 - α_mid) • p_top + α_mid • p_bot).1 < x := by
      rw [← hmid2_comb]; exact hx
    have hcl : (x, ((1 - α_mid) • p_top + α_mid • p_bot).2) ∉ projXY '' P.image :=
      hEastClear α_mid hαmid_mem hy_in x hx'
    rwa [← hmid2_comb] at hcl
  have hArc2Spec := hArc.2 2 (by omega) (by omega)
  have hPts2Len : pts₂.length = arcTotalSegs tc 2 + 1 := hArc2Spec.1
  have hM2_eq : arcTotalSegs tc 2 = 2 + (tc.1.1 + 1 + tc.1.2) := by
    have hs : arcStartIsOver 2 = true := by decide
    have he : arcEndIsOver 2 = false := by decide
    simp [arcTotalSegs, hs, he]
  have hQaIdx_ge : 1 ≤ arc2QaIdx tc := by
    have := hValidTc.1.1
    dsimp [arc2QaIdx]; omega
  have hQa_lt_Qb : arc2QaIdx tc < arc2QbIdx tc := by
    dsimp [arc2QaIdx, arc2QbIdx]; omega
  have hQbIdx_le : arc2QbIdx tc ≤ arcTotalSegs tc 2 - 1 := by
    have := hValidTc.1.1
    have := hValidTc.1.2.1
    rw [hM2_eq]; dsimp [arc2QbIdx]; omega
  have htmid_bounds : qab.1 < t_mid2 ∧ t_mid2 < qab.2 := by
    dsimp only [t_mid2]; constructor <;> linarith
  have htmid_Ioo : t_mid2 ∈ Set.Ioo (τ 1) (τ 2) := ⟨by linarith, by linarith⟩
  have hSegQaMid : segment ℝ qa mid2 ⊆ f '' Set.Ioo (τ 1) (τ 2) := by
    have hseg_eq : f '' Set.Icc qab.1 t_mid2 = segment ℝ (f qab.1) (f t_mid2) :=
      hCellK.2.1 qab.1 t_mid2 (by rw [hk_cast]; linarith) (by linarith) (by rw [hk_cast]; linarith)
    rw [hqa_eq_f, hmid2_eq_f, ← hseg_eq]
    apply Set.image_mono
    intro x ⟨hx0, hx1⟩
    exact ⟨by linarith, by linarith⟩
  have hSegMidQb : segment ℝ mid2 qb ⊆ f '' Set.Ioo (τ 1) (τ 2) := by
    have hseg_eq : f '' Set.Icc t_mid2 qab.2 = segment ℝ (f t_mid2) (f qab.2) :=
      hCellK.2.1 t_mid2 qab.2 (by rw [hk_cast]; linarith) (by linarith) (by rw [hk_cast]; linarith)
    rw [hmid2_eq_f, hqb_eq_f, ← hseg_eq]
    apply Set.image_mono
    intro x ⟨hx0, hx1⟩
    exact ⟨by linarith, by linarith⟩
  
  have hDetOpp : ∀ (r : Fin 11) (j : ℕ),
      0 < det2D (portRayVec P.vertices τ r j) (portRayVec P.vertices τ r (j + 1)) ∧
      portRayVec P.vertices τ r (j + 2) = -portRayVec P.vertices τ r j := by
    intro r j
    set c := mirrorConwayDiagram[r.val]'r.isLt
    set vu := deriv (projXY ∘ plCurve P.vertices) (τ (c.1 : ℤ))
    set vo := deriv (projXY ∘ plCurve P.vertices) (τ (crossingOverIn c : ℤ))
    have hRayVal : ∀ k : ℕ, portRayVec P.vertices τ r k =
        match k % 4 with
        | 0 => -vu
        | 1 => if crossingIsPos c then vo else -vo
        | 2 => vu
        | _ => if crossingIsPos c then -vo else vo := fun _ => rfl
    rw [hRayVal j, hRayVal (j + 1), hRayVal (j + 2)]
    obtain ⟨_, _, _, hCrossDet⟩ := hCross ⟨r.val, r.isLt⟩
    have hDetSign : if crossingIsPos c then 0 < vo.1 * vu.2 - vo.2 * vu.1
        else vo.1 * vu.2 - vo.2 * vu.1 < 0 := hCrossDet
    have hj4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hj4 with hj | hj | hj | hj <;>
    · have hj1 : (j + 1) % 4 = (j % 4 + 1) % 4 := Nat.add_mod j 1 4
      have hj2 : (j + 2) % 4 = (j % 4 + 2) % 4 := Nat.add_mod j 2 4
      rw [hj] at hj1 hj2
      cases hpos : crossingIsPos c <;>
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hDetSign
        simp only [hj, hj1, hj2, hpos, Bool.false_eq_true, ↓reduceIte, det2D,
          Prod.fst_neg, Prod.snd_neg]
        exact ⟨by linarith, by simp⟩
  have hM_ge_one : ∀ a : ℕ, 1 ≤ a → a ≤ 22 → 1 ≤ arcTotalSegs tc a := by
    intro a ha1 ha22
    unfold arcTotalSegs
    by_cases ha2 : a == 2
    · simp only [ha2, ↓reduceIte]
      have := hValidTc.1.1
      omega
    · have ha_lt : a - 1 < 22 := by omega
      simp only [ha2, Bool.false_eq_true, ↓reduceIte, ha_lt, ↓reduceDIte]
      have := hValidTc.1.2.2 ⟨a - 1, ha_lt⟩
      omega
  have hTau22 : τ 22 = τ 0 + ((1 : ℤ) : ℝ) * (P.vertices.length : ℝ) := by
    have hper := hTauPer 0
    have hlenD : (2 * mirrorConwayDiagram.length : ℕ) = 22 := by decide
    rw [hlenD] at hper
    norm_num at hper
    push_cast
    linarith
  have hCollar : ∀ p : ℕ, ∀ hp : p < 44,
      let r : Fin 11 := ⟨p / 4, by omega⟩
      let a := (diagramAllArcsFlat mirrorConwayDiagram).getD p 0
      let pts := arcParamList P τ k_ray η_ray tc a
      let M := arcTotalSegs tc a
      1 ≤ a ∧ a ≤ 22 ∧ 1 ≤ M ∧
      (if refPortIn mirrorConwayDiagram p then
        arcEndCrossing a = r ∧
        (arcStartCrossing a).val = (sigmaArcFlat mirrorConwayDiagram p) / 4 ∧
        ∀ (hM1 : M - 1 < pts.length) (hM : M < pts.length),
          (0 : ℝ) < pts[M]'hM - pts[M - 1]'hM1 ∧
          ∀ s ∈ Set.Icc (0 : ℝ) (pts[M]'hM - pts[M - 1]'hM1),
            f (pts[M]'hM - s) = ev (SkelVert.crossing r) + s • portRayVec P.vertices τ r (p % 4) ∧
            segment ℝ (f (pts[M - 1]'hM1)) (f (pts[M]'hM - s)) =
              f '' Set.Icc (pts[M - 1]'hM1) (pts[M]'hM - s)
       else
        arcStartCrossing a = r ∧
        (arcEndCrossing a).val = (sigmaArcFlat mirrorConwayDiagram p) / 4 ∧
        ∀ (h0 : 0 < pts.length) (h1 : 1 < pts.length),
          (0 : ℝ) < pts[1]'h1 - pts[0]'h0 ∧
          ∀ s ∈ Set.Icc (0 : ℝ) (pts[1]'h1 - pts[0]'h0),
            f (pts[0]'h0 + s) = ev (SkelVert.crossing r) + s • portRayVec P.vertices τ r (p % 4) ∧
            segment ℝ (f (pts[0]'h0 + s)) (f (pts[1]'h1)) =
              f '' Set.Icc (pts[0]'h0 + s) (pts[1]'h1)) := by
    intro p hp
    dsimp only
    have hCombP := hPortComb p (List.mem_range.mpr hp)
    dsimp only at hCombP
    set r : Fin 11 := ⟨p / 4, by omega⟩
    set a := (diagramAllArcsFlat mirrorConwayDiagram).getD p 0
    set pts := arcParamList P τ k_ray η_ray tc a
    set M := arcTotalSegs tc a
    obtain ⟨ha1, ha22, hCombRest⟩ := hCombP
    have hM1_ge : 1 ≤ M := hM_ge_one a ha1 ha22
    obtain ⟨hPtsLen, _, hPts0, hPtsM, hPtsAdj, _⟩ := hArc.2 a ha1 ha22
    change pts.length = M + 1 at hPtsLen
    obtain ⟨hCrossXY, _, _, _⟩ := hCross ⟨r.val, r.isLt⟩
    set c := mirrorConwayDiagram[r.val]'r.isLt
    change f (τ (c.1 : ℤ)) = f (τ (crossingOverIn c : ℤ)) at hCrossXY
    have hc_getD : mirrorConwayDiagram.getD (p / 4) (0, 0, 0, 0, true) = c :=
      List.getD_eq_getElem mirrorConwayDiagram (0, 0, 0, 0, true) r.isLt
    rw [hc_getD] at hCombRest
    refine ⟨ha1, ha22, hM1_ge, ?_⟩
    cases href : refPortIn mirrorConwayDiagram p
    · simp only [href, Bool.false_eq_true, ↓reduceIte] at hCombRest ⊢
      obtain ⟨hStartVal, hEndVal, hCases⟩ := hCombRest
      refine ⟨Fin.ext hStartVal, hEndVal, fun h0 h1 => ?_⟩
      obtain ⟨hLt01, m, hm0, hm1⟩ := hPtsAdj 0 h1
      change pts[0]'h0 < pts[1]'h1 at hLt01
      change (m : ℝ) ≤ pts[0]'h0 at hm0
      change pts[1]'h1 ≤ (m : ℝ) + 1 at hm1
      have h0_eq : pts[0]'h0 = τ ((a : ℤ) - 1) := hPts0 h0
      have ht0_gt_m : (m : ℝ) < pts[0]'h0 :=
        lt_of_le_of_ne hm0 (by rw [h0_eq]; exact (hTauNotInt ((a : ℤ) - 1) m).symm)
      have ht0_lt_m1 : pts[0]'h0 < (m : ℝ) + 1 := lt_of_lt_of_le hLt01 hm1
      refine ⟨sub_pos.mpr hLt01, fun s ⟨hs0, hs1⟩ => ?_⟩
      have hs_Icc : pts[0]'h0 + s ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := ⟨by linarith, by linarith⟩
      have hTan : f (pts[0]'h0 + s) = f (pts[0]'h0) + ((pts[0]'h0 + s) - pts[0]'h0) • deriv f (pts[0]'h0) :=
        (hCell.2.2 m).2.2 (pts[0]'h0) ⟨ht0_gt_m, ht0_lt_m1⟩ (pts[0]'h0 + s) hs_Icc
      have hSeg : segment ℝ (f (pts[0]'h0 + s)) (f (pts[1]'h1)) = f '' Set.Icc (pts[0]'h0 + s) (pts[1]'h1) :=
        ((hCell.2.2 m).2.1 (pts[0]'h0 + s) (pts[1]'h1) (by linarith) (by linarith) hm1).symm
      have hSub : (pts[0]'h0 + s) - pts[0]'h0 = s := by ring
      rw [hSub] at hTan
      refine ⟨?_, hSeg⟩
      rw [hTan, h0_eq]
      have hVecEq : f (τ ((a : ℤ) - 1)) = ev (SkelVert.crossing r) ∧
          deriv f (τ ((a : ℤ) - 1)) = portRayVec P.vertices τ r (p % 4) := by
        rcases hCases with ⟨hj, ha_sub⟩ | ⟨hj, hpos, ha_eq⟩ | ⟨hj, hpos, ha_eq⟩
        · rcases ha_sub with ha_eq | ⟨ha_eq, hc1_eq⟩
          · have hza : (a : ℤ) - 1 = (c.1 : ℤ) := by omega
            rw [hza]
            refine ⟨rfl, ?_⟩
            unfold portRayVec
            simp [hj, Nat.mod_mod, f, c]
          · have hza : (a : ℤ) - 1 = 0 := by omega
            have hf0 : f (τ 0) = f (τ (c.1 : ℤ)) := by
              rw [hc1_eq]; push_cast
              rw [hTau22]
              exact (congrArg projXY (hCell.1 (τ 0) 1).1).symm
            have hd0 : deriv f (τ 0) = deriv f (τ (c.1 : ℤ)) := by
              rw [hc1_eq]; push_cast
              rw [hTau22]
              exact ((hCell.1 (τ 0) 1).2).symm
            rw [hza, hf0, hd0]
            refine ⟨rfl, ?_⟩
            unfold portRayVec
            simp [hj, Nat.mod_mod, f, c]
        · have hza : (a : ℤ) - 1 = (crossingOverIn c : ℤ) := by omega
          rw [hza]
          refine ⟨hCrossXY.symm, ?_⟩
          unfold portRayVec
          simp [hj, Nat.mod_mod, hpos, f, c]
        · have hza : (a : ℤ) - 1 = (crossingOverIn c : ℤ) := by omega
          rw [hza]
          refine ⟨hCrossXY.symm, ?_⟩
          unfold portRayVec
          simp [hj, Nat.mod_mod, hpos, f, c]
      rw [hVecEq.1, hVecEq.2]
    · simp only [href, ↓reduceIte] at hCombRest ⊢
      obtain ⟨hEndVal, hStartVal, hCases⟩ := hCombRest
      refine ⟨Fin.ext hEndVal, hStartVal, fun hM1 hM => ?_⟩
      have hM_idx : (M - 1) + 1 = M := by omega
      have hM_lt' : (M - 1) + 1 < pts.length := by omega
      obtain ⟨hLtM, m, hm0, hm1⟩ := hPtsAdj (M - 1) hM_lt'
      change pts[M - 1]'hM1 < pts[(M - 1) + 1]'hM_lt' at hLtM
      change (m : ℝ) ≤ pts[M - 1]'hM1 at hm0
      change pts[(M - 1) + 1]'hM_lt' ≤ (m : ℝ) + 1 at hm1
      have hget_M : pts[(M - 1) + 1]'hM_lt' = pts[M]'hM := by simp [hM_idx]
      rw [hget_M] at hLtM hm1
      have hM_eq : pts[M]'hM = τ (a : ℤ) := hPtsM hM
      have htM_lt_m1 : pts[M]'hM < (m : ℝ) + 1 := by
        apply lt_of_le_of_ne hm1
        rw [hM_eq]
        have hcast : (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) := by push_cast; ring
        rw [hcast]
        exact hTauNotInt (a : ℤ) (m + 1)
      have htM_gt_m : (m : ℝ) < pts[M]'hM := lt_of_le_of_lt hm0 hLtM
      refine ⟨sub_pos.mpr hLtM, fun s ⟨hs0, hs1⟩ => ?_⟩
      have hs_Icc : pts[M]'hM - s ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := ⟨by linarith, by linarith⟩
      have hTan : f (pts[M]'hM - s) = f (pts[M]'hM) + ((pts[M]'hM - s) - pts[M]'hM) • deriv f (pts[M]'hM) :=
        (hCell.2.2 m).2.2 (pts[M]'hM) ⟨htM_gt_m, htM_lt_m1⟩ (pts[M]'hM - s) hs_Icc
      have hSeg : segment ℝ (f (pts[M - 1]'hM1)) (f (pts[M]'hM - s)) = f '' Set.Icc (pts[M - 1]'hM1) (pts[M]'hM - s) :=
        ((hCell.2.2 m).2.1 (pts[M - 1]'hM1) (pts[M]'hM - s) hm0 (by linarith) (by linarith)).symm
      have hSub : (pts[M]'hM - s) - pts[M]'hM = -s := by ring
      rw [hSub] at hTan
      refine ⟨?_, hSeg⟩
      rw [hTan, hM_eq, neg_smul, ← smul_neg]
      have hVecEq : f (τ (a : ℤ)) = ev (SkelVert.crossing r) ∧
          -deriv f (τ (a : ℤ)) = portRayVec P.vertices τ r (p % 4) := by
        rcases hCases with ⟨hj, ha_eq⟩ | ⟨hj, hpos, ha_eq⟩ | ⟨hj, hpos, ha_eq⟩
        · rw [ha_eq]
          refine ⟨rfl, ?_⟩
          unfold portRayVec
          simp [hj, Nat.mod_mod, f, c]
        · rw [ha_eq]
          refine ⟨hCrossXY.symm, ?_⟩
          unfold portRayVec
          simp [hj, Nat.mod_mod, hpos, f, c]
        · rw [ha_eq]
          refine ⟨hCrossXY.symm, ?_⟩
          unfold portRayVec
          simp [hj, Nat.mod_mod, hpos, f, c]
      rw [hVecEq.1, hVecEq.2]
  have hStepAlign : ∀ p : ℕ, ∀ hp : p < 44,
      let r : Fin 11 := ⟨p / 4, by omega⟩
      ∃ lam : ℝ, 0 < lam ∧
        ev (portStepVert tc p) = ev (SkelVert.crossing r) + lam • portRayVec P.vertices τ r (p % 4) := by
    intro p hp
    dsimp only
    have hColP := hCollar p hp
    dsimp only at hColP
    set r : Fin 11 := ⟨p / 4, by omega⟩
    set a := (diagramAllArcsFlat mirrorConwayDiagram).getD p 0
    set pts := arcParamList P τ k_ray η_ray tc a
    set M := arcTotalSegs tc a
    set ch := arcVertIDs tc a
    obtain ⟨ha1, ha22, hM1_ge, hColRest⟩ := hColP
    obtain ⟨hPtsLen, hMapEq, _, _, _, _⟩ := hArc.2 a ha1 ha22
    change pts.length = M + 1 at hPtsLen
    change ch.map ev = pts.map f at hMapEq
    have hChLen : ch.length = M + 1 := by
      have h1 : (ch.map ev).length = (pts.map f).length := congrArg List.length hMapEq
      simp only [List.length_map] at h1
      rw [h1, hPtsLen]
    cases href : refPortIn mirrorConwayDiagram p
    · simp only [href, Bool.false_eq_true, ↓reduceIte] at hColRest
      have h0 : 0 < pts.length := by omega
      have h1 : 1 < pts.length := by omega
      have h1_ch : 1 < ch.length := by omega
      obtain ⟨_, _, hSpec⟩ := hColRest
      obtain ⟨hPos, hRay⟩ := hSpec h0 h1
      refine ⟨pts[1]'h1 - pts[0]'h0, hPos, ?_⟩
      have hstep : portStepVert tc p = ch[1]'h1_ch := by
        unfold portStepVert
        simp only [href, Bool.false_eq_true, ↓reduceIte]
        exact List.getD_eq_getElem ch _ h1_ch
      have hev_ch : ev (ch[1]'h1_ch) = f (pts[1]'h1) := by
        have hget := congrArg (fun L => L.getD 1 (0, 0)) hMapEq
        rw [List.getD_eq_getElem (ch.map ev) (0, 0) (by simp; omega),
            List.getD_eq_getElem (pts.map f) (0, 0) (by simp; omega),
            List.getElem_map, List.getElem_map] at hget
        exact hget
      have hadd : pts[0]'h0 + (pts[1]'h1 - pts[0]'h0) = pts[1]'h1 := by ring
      have hRayEnd := (hRay (pts[1]'h1 - pts[0]'h0) ⟨le_of_lt hPos, le_rfl⟩).1
      rw [hadd] at hRayEnd
      rw [hstep, hev_ch, hRayEnd]
    · simp only [href, ↓reduceIte] at hColRest
      have hM1 : M - 1 < pts.length := by omega
      have hM : M < pts.length := by omega
      have h1_rev : 1 < ch.reverse.length := by simp [hChLen]; omega
      have hM1_ch : M - 1 < ch.length := by omega
      obtain ⟨_, _, hSpec⟩ := hColRest
      obtain ⟨hPos, hRay⟩ := hSpec hM1 hM
      refine ⟨pts[M]'hM - pts[M - 1]'hM1, hPos, ?_⟩
      have hstep : portStepVert tc p = ch[M - 1]'hM1_ch := by
        unfold portStepVert
        simp only [href, ↓reduceIte]
        rw [List.getD_eq_getElem ch.reverse _ h1_rev, List.getElem_reverse]
        have hidx : ch.length - 1 - 1 = M - 1 := by omega
        simp [hidx]
      have hev_ch : ev (ch[M - 1]'hM1_ch) = f (pts[M - 1]'hM1) := by
        have hget := congrArg (fun L => L.getD (M - 1) (0, 0)) hMapEq
        rw [List.getD_eq_getElem (ch.map ev) (0, 0) (by simp; omega),
            List.getD_eq_getElem (pts.map f) (0, 0) (by simp; omega),
            List.getElem_map, List.getElem_map] at hget
        exact hget
      have hsub : pts[M]'hM - (pts[M]'hM - pts[M - 1]'hM1) = pts[M - 1]'hM1 := by ring
      have hRayEnd := (hRay (pts[M]'hM - pts[M - 1]'hM1) ⟨le_of_lt hPos, le_rfl⟩).1
      rw [hsub] at hRayEnd
      rw [hstep, hev_ch, hRayEnd]
  
  have hEnd2 : ∀ b : ℕ, 1 ≤ b → b ≤ 22 →
      f (τ (b : ℤ)) = ev (SkelVert.crossing (arcEndCrossing b)) := by
    intro b hb1 hb22
    have hcomb := hArcEndComb (b - 1) (List.mem_range.mpr (by omega))
    dsimp only at hcomb
    have hb_eq : b - 1 + 1 = b := by omega
    rw [hb_eq] at hcomb
    set r := arcEndCrossing b
    have hc_eq : mirrorConwayDiagram.getD r.val (0, 0, 0, 0, true) =
        mirrorConwayDiagram[r.val]'r.isLt :=
      List.getD_eq_getElem mirrorConwayDiagram _ r.isLt
    rw [hc_eq] at hcomb
    obtain ⟨hCrossXY, _, _, _⟩ := hCross ⟨r.val, r.isLt⟩
    change f (τ ((mirrorConwayDiagram[r.val]'r.isLt).1 : ℤ)) =
      f (τ (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ)) at hCrossXY
    rcases hcomb with hc1 | hco
    · change f (τ (b : ℤ)) = f (τ ((mirrorConwayDiagram[r.val]'r.isLt).1 : ℤ))
      rw [hc1]
    · change f (τ (b : ℤ)) = f (τ ((mirrorConwayDiagram[r.val]'r.isLt).1 : ℤ))
      rw [← hco]
      exact hCrossXY.symm
  have hEnd1 : ∀ b : ℕ, 1 ≤ b → b ≤ 22 →
      f (τ ((b : ℤ) - 1)) = ev (SkelVert.crossing (arcStartCrossing b)) := by
    intro b hb1 hb22
    by_cases hb : b = 1
    · subst hb
      have h0 : ((1 : ℕ) : ℤ) - 1 = 0 := by norm_num
      have hsc : arcStartCrossing 1 = arcEndCrossing 22 := rfl
      have hf0 : f (τ 0) = f (τ 22) := by
        rw [hTau22]
        exact (congrArg projXY (hCell.1 (τ 0) 1).1).symm
      rw [h0, hsc, hf0]
      exact hEnd2 22 (by omega) (by omega)
    · have hb_ge2 : 2 ≤ b := by omega
      have hzb : (b : ℤ) - 1 = ((b - 1 : ℕ) : ℤ) := by omega
      have hsc : arcStartCrossing b = arcEndCrossing (b - 1) := by
        unfold arcStartCrossing
        have hbeq : (b == 1) = false := beq_false_of_ne hb
        rw [hbeq]
        rfl
      rw [hzb, hsc]
      exact hEnd2 (b - 1) (by omega) (by omega)
  have hPtsMono : ∀ b : ℕ, 1 ≤ b → b ≤ 22 →
      let pts := arcParamList P τ k_ray η_ray tc b
      ∀ (i j : ℕ) (hij : i ≤ j) (hj : j < pts.length),
        pts[i]'(Nat.lt_of_le_of_lt hij hj) ≤ pts[j]'hj := by
    intro b hb1 hb22
    dsimp only
    set pts := arcParamList P τ k_ray η_ray tc b
    have hAdj := (hArc.2 b hb1 hb22).2.2.2.2.1
    intro i j hij hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have hk1 : (i + d) + 1 < pts.length := by omega
      have hk : i + d < pts.length := by omega
      have hstep : pts[i + d]'hk < pts[(i + d) + 1]'hk1 := (hAdj (i + d) hk1).1
      have hprev : pts[i]'(by omega) ≤ pts[i + d]'hk := ih (by omega) hk
      have heq : pts[i + (d + 1)]'hj = pts[(i + d) + 1]'hk1 := by
        have hidx : i + (d + 1) = (i + d) + 1 := by omega
        simp [hidx]
      rw [heq]
      linarith
  
  refine ⟨hEtaBounds, ⟨by linarith [hqb_y, hqa_y], hMid2Clear⟩, hDetOpp, hStepAlign, ?_⟩
  intro Q faceArcs faceVerts hLenQ hSqQ hFA hSub
  have hSegInv : ∀ u v : ℝ × ℝ, Disjoint (segment ℝ u v) (polyEdgeSet2D Q) → wRay Q u = wRay Q v := by
    intro u v hDisj
    exact hWind.2.2.1 Q hLenQ (segment ℝ u v) (convex_segment u v).isPreconnected hDisj
      u (left_mem_segment ℝ u v) v (right_mem_segment ℝ u v)
  have hCover : ∀ z ∈ polyEdgeSet2D Q,
      ∃ a ∈ faceArcs, 1 ≤ a ∧ a ≤ 22 ∧
        z ∈ f '' Set.Icc (τ ((a : ℤ) - 1)) (τ (a : ℤ)) := by
    intro z hz
    have hz' := hSub hz
    simp only [Set.mem_iUnion, exists_prop] at hz'
    rcases hz' with ⟨a, ha_mem, uv, huv_mem, hz_seg⟩
    obtain ⟨ha1, ha22, _, _⟩ := hFA a ha_mem
    have hArcEq := (hArc.2 a ha1 ha22).2.2.2.2.2
    have hz_union : z ∈ ⋃ w ∈ chainAdjPairs (arcVertIDs tc a),
        segment ℝ (ev w.1) (ev w.2) :=
      Set.mem_biUnion huv_mem hz_seg
    rw [hArcEq] at hz_union
    exact ⟨a, ha_mem, ha1, ha22, hz_union⟩
  have hSubImg : polyEdgeSet2D Q ⊆ projXY '' P.image := by
    intro z hz
    obtain ⟨a, _, _, _, t, _, rfl⟩ := hCover z hz
    exact ⟨plCurve P.vertices t, hCell.2.1 t, rfl⟩
  have hOpenDisj : ∀ b : ℕ, 1 ≤ b → b ≤ 22 → b ∉ faceArcs →
      Disjoint (f '' Set.Ioo (τ ((b : ℤ) - 1)) (τ (b : ℤ))) (polyEdgeSet2D Q) := by
    intro b hb1 hb22 hb_not
    rw [Set.disjoint_left]
    rintro z ⟨s, ⟨hs0, hs1⟩, rfl⟩ hz
    obtain ⟨a, ha_mem, ha1, ha22, t, ⟨ht0, ht1⟩, hft⟩ := hCover (f s) hz
    have hab_ne : a ≠ b := fun h => hb_not (h ▸ ha_mem)
    have hs_Ioo : s ∈ Set.Ioo (τ ((b : ℤ) - 1)) (τ (((b : ℤ) - 1) + 1)) :=
      ⟨hs0, by simpa only [sub_add_cancel] using hs1⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht0_lt
    · exact hOpenTau ((b : ℤ) - 1) ((a : ℤ) - 1) s hs_Ioo hft.symm
    · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
      · exact hOpenTau ((b : ℤ) - 1) (a : ℤ) s hs_Ioo hft.symm
      · have ht_Ioo : t ∈ Set.Ioo (τ ((a : ℤ) - 1)) (τ (((a : ℤ) - 1) + 1)) :=
          ⟨ht0_lt, by simpa only [sub_add_cancel] using ht1_lt⟩
        obtain ⟨m, hm⟩ := hOpenInj ((b : ℤ) - 1) ((a : ℤ) - 1) s hs_Ioo t ht_Ioo hft.symm
        have hs_lo : τ 0 ≤ τ ((b : ℤ) - 1) := hMono.monotone (by omega)
        have hs_hi : τ (b : ℤ) ≤ τ 22 := hMono.monotone (by omega)
        have ht_lo : τ 0 ≤ τ ((a : ℤ) - 1) := hMono.monotone (by omega)
        have ht_hi : τ (a : ℤ) ≤ τ 22 := hMono.monotone (by omega)
        have hN_pos : (0 : ℝ) < (P.vertices.length : ℝ) := by
          have : 0 < P.vertices.length := by omega
          exact Nat.cast_pos.mpr this
        have hTau22' : τ 22 = τ 0 + (P.vertices.length : ℝ) := by
          rw [hTau22]; push_cast; ring
        have hdiff_lt : s - t < (P.vertices.length : ℝ) := by linarith [hTau22']
        have hdiff_gt : -(P.vertices.length : ℝ) < s - t := by linarith [hTau22']
        have hm_lt1 : (m : ℝ) < 1 := by nlinarith
        have hm_gt1 : (-1 : ℝ) < (m : ℝ) := by nlinarith
        have hm_zlt : m < 1 := by exact_mod_cast hm_lt1
        have hm_zgt : -1 < m := by exact_mod_cast hm_gt1
        have hm0 : m = 0 := by omega
        have hst : s = t := by rw [hm0] at hm; simp at hm; linarith
        have hba : (b : ℤ) - 1 < (a : ℤ) := hMono.lt_iff_lt.mp (by linarith)
        have hab : (a : ℤ) - 1 < (b : ℤ) := hMono.lt_iff_lt.mp (by linarith)
        exact hab_ne (by omega)
  have hCrossNotMem : ∀ v : Fin 11, v.val ∉ faceVerts →
      ev (SkelVert.crossing v) ∉ polyEdgeSet2D Q := by
    intro v hv hz
    obtain ⟨a, ha_mem, ha1, ha22, t, ⟨ht0, ht1⟩, hft⟩ := hCover _ hz
    obtain ⟨_, _, hvStart, hvEnd⟩ := hFA a ha_mem
    rcases eq_or_lt_of_le ht0 with rfl | ht0_lt
    · rw [hEnd1 a ha1 ha22] at hft
      by_cases heq : arcStartCrossing a = v
      · exact hv (heq ▸ hvStart)
      · have hne' : (⟨(arcStartCrossing a).val, (arcStartCrossing a).isLt⟩ : Fin mirrorConwayDiagram.length) ≠
            ⟨v.val, v.isLt⟩ := fun h => heq (Fin.ext (Fin.mk.inj h))
        exact (hCross ⟨v.val, v.isLt⟩).2.2.1 _ hne' hft.symm
    · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
      · rw [hEnd2 a ha1 ha22] at hft
        by_cases heq : arcEndCrossing a = v
        · exact hv (heq ▸ hvEnd)
        · have hne' : (⟨(arcEndCrossing a).val, (arcEndCrossing a).isLt⟩ : Fin mirrorConwayDiagram.length) ≠
              ⟨v.val, v.isLt⟩ := fun h => heq (Fin.ext (Fin.mk.inj h))
          exact (hCross ⟨v.val, v.isLt⟩).2.2.1 _ hne' hft.symm
      · have ht_Ioo : t ∈ Set.Ioo (τ ((a : ℤ) - 1)) (τ (((a : ℤ) - 1) + 1)) :=
          ⟨ht0_lt, by simpa only [sub_add_cancel] using ht1_lt⟩
        exact hOpenTau ((a : ℤ) - 1) ((mirrorConwayDiagram[v.val]'v.isLt).1 : ℤ) t ht_Ioo hft
  have hChainInv : ∀ b : ℕ, 1 ≤ b → b ≤ 22 →
      let pts := arcParamList P τ k_ray η_ray tc b
      ∀ (i j : ℕ) (hij : i ≤ j) (hj : j < pts.length),
        Disjoint (f '' Set.Icc (pts[i]'(Nat.lt_of_le_of_lt hij hj)) (pts[j]'hj)) (polyEdgeSet2D Q) →
        wRay Q (f (pts[i]'(Nat.lt_of_le_of_lt hij hj))) = wRay Q (f (pts[j]'hj)) := by
    intro b hb1 hb22
    dsimp only
    set pts := arcParamList P τ k_ray η_ray tc b
    have hAdj := (hArc.2 b hb1 hb22).2.2.2.2.1
    intro i j hij hj hDisj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have hk1 : (i + d) + 1 < pts.length := by omega
      have hk : i + d < pts.length := by omega
      have hi_lt : i < pts.length := by omega
      have heq : pts[i + (d + 1)]'hj = pts[(i + d) + 1]'hk1 := by
        have hidx : i + (d + 1) = (i + d) + 1 := by omega
        simp [hidx]
      rw [heq] at hDisj ⊢
      obtain ⟨hstep_lt, m, hm0, hm1⟩ := hAdj (i + d) hk1
      change pts[i + d]'hk < pts[(i + d) + 1]'hk1 at hstep_lt
      change (m : ℝ) ≤ pts[i + d]'hk at hm0
      change pts[(i + d) + 1]'hk1 ≤ (m : ℝ) + 1 at hm1
      have hmono_ik : pts[i]'hi_lt ≤ pts[i + d]'hk := hPtsMono b hb1 hb22 i (i + d) (by omega) hk
      have hDisjL : Disjoint (f '' Set.Icc (pts[i]'hi_lt) (pts[i + d]'hk)) (polyEdgeSet2D Q) := by
        refine Disjoint.mono_left (Set.image_mono ?_) hDisj
        intro x ⟨hx0, hx1⟩
        exact ⟨hx0, by linarith⟩
      have hDisjR : Disjoint (f '' Set.Icc (pts[i + d]'hk) (pts[(i + d) + 1]'hk1)) (polyEdgeSet2D Q) := by
        refine Disjoint.mono_left (Set.image_mono ?_) hDisj
        intro x ⟨hx0, hx1⟩
        exact ⟨by linarith, hx1⟩
      have hSegEq : f '' Set.Icc (pts[i + d]'hk) (pts[(i + d) + 1]'hk1) =
          segment ℝ (f (pts[i + d]'hk)) (f (pts[(i + d) + 1]'hk1)) :=
        (hCell.2.2 m).2.1 (pts[i + d]'hk) (pts[(i + d) + 1]'hk1) hm0 (le_of_lt hstep_lt) hm1
      rw [hSegEq] at hDisjR
      exact (ih (by omega) hk hDisjL).trans (hSegInv _ _ hDisjR)
  
  have hDisjIco : ∀ b : ℕ, 1 ≤ b → b ≤ 22 → b ∉ faceArcs →
      (arcStartCrossing b).val ∉ faceVerts →
      ∀ s₀ s₁ : ℝ, τ ((b : ℤ) - 1) ≤ s₀ → s₁ < τ (b : ℤ) →
        Disjoint (f '' Set.Icc s₀ s₁) (polyEdgeSet2D Q) := by
    intro b hb1 hb22 hb_not hv_not s₀ s₁ hs₀ hs₁
    rw [Set.disjoint_left]
    rintro z ⟨x, ⟨hx0, hx1⟩, rfl⟩ hz
    have hge : τ ((b : ℤ) - 1) ≤ x := le_trans hs₀ hx0
    have hlt : x < τ (b : ℤ) := lt_of_le_of_lt hx1 hs₁
    rcases eq_or_lt_of_le hge with rfl | hgt
    · rw [hEnd1 b hb1 hb22] at hz
      exact hCrossNotMem (arcStartCrossing b) hv_not hz
    · exact Set.disjoint_left.mp (hOpenDisj b hb1 hb22 hb_not) ⟨x, ⟨hgt, hlt⟩, rfl⟩ hz
  have hDisjIoc : ∀ b : ℕ, 1 ≤ b → b ≤ 22 → b ∉ faceArcs →
      (arcEndCrossing b).val ∉ faceVerts →
      ∀ s₀ s₁ : ℝ, τ ((b : ℤ) - 1) < s₀ → s₁ ≤ τ (b : ℤ) →
        Disjoint (f '' Set.Icc s₀ s₁) (polyEdgeSet2D Q) := by
    intro b hb1 hb22 hb_not hv_not s₀ s₁ hs₀ hs₁
    rw [Set.disjoint_left]
    rintro z ⟨x, ⟨hx0, hx1⟩, rfl⟩ hz
    have hgt : τ ((b : ℤ) - 1) < x := lt_of_lt_of_le hs₀ hx0
    have hle : x ≤ τ (b : ℤ) := le_trans hx1 hs₁
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [hEnd2 b hb1 hb22] at hz
      exact hCrossNotMem (arcEndCrossing b) hv_not hz
    · exact Set.disjoint_left.mp (hOpenDisj b hb1 hb22 hb_not) ⟨x, ⟨hgt, hlt⟩, rfl⟩ hz
  have hDisjIcc : ∀ b : ℕ, 1 ≤ b → b ≤ 22 → b ∉ faceArcs →
      (arcStartCrossing b).val ∉ faceVerts → (arcEndCrossing b).val ∉ faceVerts →
      Disjoint (f '' Set.Icc (τ ((b : ℤ) - 1)) (τ (b : ℤ))) (polyEdgeSet2D Q) := by
    intro b hb1 hb22 hb_not hvS hvE
    rw [Set.disjoint_left]
    rintro z ⟨x, ⟨hx0, hx1⟩, rfl⟩ hz
    rcases eq_or_lt_of_le hx0 with rfl | hgt
    · rw [hEnd1 b hb1 hb22] at hz
      exact hCrossNotMem (arcStartCrossing b) hvS hz
    · rcases eq_or_lt_of_le hx1 with rfl | hlt
      · rw [hEnd2 b hb1 hb22] at hz
        exact hCrossNotMem (arcEndCrossing b) hvE hz
      · exact Set.disjoint_left.mp (hOpenDisj b hb1 hb22 hb_not) ⟨x, ⟨hgt, hlt⟩, rfl⟩ hz
  
  have hMid2Zero : 2 ∉ faceArcs → wRay Q mid2 = 0 := by
    intro h2not
    have hOpen2 : Disjoint (f '' Set.Ioo (τ 1) (τ 2)) (polyEdgeSet2D Q) := by
      simpa using hOpenDisj 2 (by omega) (by omega) h2not
    have hMidNot : mid2 ∉ polyEdgeSet2D Q := by
      rw [hmid2_eq_f]
      exact Set.disjoint_left.mp hOpen2 ⟨t_mid2, htmid_Ioo, rfl⟩
    let z_far : ℝ × ℝ := (max R mid2.1 + 1, mid2.2)
    have hz_R : R < z_far.1 := by dsimp [z_far]; linarith [le_max_left R mid2.1]
    have hz_mid : mid2.1 < z_far.1 := by dsimp [z_far]; linarith [le_max_right R mid2.1]
    have hDisjFar : Disjoint (segment ℝ mid2 z_far) (polyEdgeSet2D Q) := by
      rw [Set.disjoint_left]
      intro z hz_seg hz_edge
      rw [segment_eq_image] at hz_seg
      rcases hz_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      dsimp only at hz_edge
      rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
      · simp at hz_edge
        exact hMidNot hz_edge
      · have hz_y : ((1 - θ) • mid2 + θ • z_far).2 = mid2.2 := by dsimp [z_far]; ring
        have hz_x : mid2.1 < ((1 - θ) • mid2 + θ • z_far).1 := by dsimp [z_far]; nlinarith
        have hz_eta : (1 - θ) • mid2 + θ • z_far = (((1 - θ) • mid2 + θ • z_far).1, mid2.2) := by
          ext; rfl; exact hz_y
        rw [hz_eta] at hz_edge
        exact hMid2Clear _ hz_x (hSubImg hz_edge)
    rw [hSegInv mid2 z_far hDisjFar]
    unfold wRay
    apply List.sum_eq_zero
    intro w hw
    rcases List.mem_map.mp hw with ⟨i, _, rfl⟩
    have ha1 : (Q[i.val]'i.isLt).1 ≤ R := (abs_le.mp (hSqQ _ (List.getElem_mem _)).1).2
    have hb1 : (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).1 ≤ R :=
      (abs_le.mp (hSqQ _ (List.getElem_mem _)).1).2
    unfold edgeCrossInt
    split_ifs <;> first | rfl | (exfalso; nlinarith)
  have hsc2_val : (arcStartCrossing 2).val = 0 := by decide
  have hec2_val : (arcEndCrossing 2).val = 1 := by decide
  have htau2_start : τ (((2 : ℕ) : ℤ) - 1) = τ 1 := by norm_num
  have htau2_end : τ ((2 : ℕ) : ℤ) = τ 2 := by norm_num
  refine ⟨hSubImg, hMid2Zero, ?_, ?_, ?_, ?_⟩
  · 
    intro q₀ hq₀ h2not hq₀_or hq₀_notV
    have hOpen2 : Disjoint (f '' Set.Ioo (τ 1) (τ 2)) (polyEdgeSet2D Q) := by
      simpa using hOpenDisj 2 (by omega) (by omega) h2not
    have h0_lt2 : 0 < pts₂.length := by omega
    have hqa_lt2 : arc2QaIdx tc < pts₂.length := by omega
    have hqb_lt2 : arc2QbIdx tc < pts₂.length := by omega
    have hM2_lt2 : arcTotalSegs tc 2 < pts₂.length := by omega
    have hpts2_0 : pts₂[0]'h0_lt2 = τ 1 := by
      simpa using hArc2Spec.2.2.1 h0_lt2
    have hpts2_M : pts₂[arcTotalSegs tc 2]'hM2_lt2 = τ 2 := by
      simpa using hArc2Spec.2.2.2.1 hM2_lt2
    have hpts2_qa : pts₂[arc2QaIdx tc]'hqa_lt2 = qab.1 := by
      rw [← List.getD_eq_getElem pts₂ 0 hqa_lt2]; exact hget_qa
    have hpts2_qb : pts₂[arc2QbIdx tc]'hqb_lt2 = qab.2 := by
      rw [← List.getD_eq_getElem pts₂ 0 hqb_lt2]; exact hget_qb
    rcases hq₀_or with rfl | rfl
    · have hsc2 : arcStartCrossing 2 = ⟨1 / 4, by omega⟩ := Fin.ext hsc2_val
      have hv_not : (arcStartCrossing 2).val ∉ faceVerts := by rw [hsc2_val]; exact hq₀_notV
      have hDisjSub : Disjoint (f '' Set.Icc (pts₂[0]'h0_lt2) (pts₂[arc2QaIdx tc]'hqa_lt2)) (polyEdgeSet2D Q) := by
        rw [hpts2_0, hpts2_qa]
        exact hDisjIco 2 (by omega) (by omega) h2not hv_not (τ 1) qab.1
          (by linarith [htau2_start]) (by linarith [htau2_end])
      have hw1 : wRay Q (f (pts₂[0]'h0_lt2)) = wRay Q (f (pts₂[arc2QaIdx tc]'hqa_lt2)) :=
        hChainInv 2 (by omega) (by omega) 0 (arc2QaIdx tc) (by omega) hqa_lt2 hDisjSub
      have hf0_eq : f (pts₂[0]'h0_lt2) = ev (SkelVert.crossing ⟨1 / 4, by omega⟩) := by
        rw [hpts2_0, ← hsc2]
        simpa using hEnd1 2 (by omega) (by omega)
      have hfqa_eq : f (pts₂[arc2QaIdx tc]'hqa_lt2) = qa := by rw [hpts2_qa, hqa_eq_f]
      have hw2 : wRay Q qa = wRay Q mid2 :=
        hSegInv qa mid2 (Disjoint.mono_left hSegQaMid hOpen2)
      rw [← hf0_eq, hw1, hfqa_eq, hw2]
    · have hec2 : arcEndCrossing 2 = ⟨4 / 4, by omega⟩ := Fin.ext hec2_val
      have hv_not : (arcEndCrossing 2).val ∉ faceVerts := by rw [hec2_val]; exact hq₀_notV
      have hDisjSub : Disjoint (f '' Set.Icc (pts₂[arc2QbIdx tc]'hqb_lt2) (pts₂[arcTotalSegs tc 2]'hM2_lt2))
          (polyEdgeSet2D Q) := by
        rw [hpts2_qb, hpts2_M]
        exact hDisjIoc 2 (by omega) (by omega) h2not hv_not qab.2 (τ 2)
          (by linarith [htau2_start]) (by linarith [htau2_end])
      have hw1 : wRay Q (f (pts₂[arc2QbIdx tc]'hqb_lt2)) = wRay Q (f (pts₂[arcTotalSegs tc 2]'hM2_lt2)) :=
        hChainInv 2 (by omega) (by omega) (arc2QbIdx tc) (arcTotalSegs tc 2) (by omega) hM2_lt2 hDisjSub
      have hfM_eq : f (pts₂[arcTotalSegs tc 2]'hM2_lt2) = ev (SkelVert.crossing ⟨4 / 4, by omega⟩) := by
        rw [hpts2_M, ← hec2]
        simpa using hEnd2 2 (by omega) (by omega)
      have hfqb_eq : f (pts₂[arc2QbIdx tc]'hqb_lt2) = qb := by rw [hpts2_qb, hqb_eq_f]
      have hw2 : wRay Q mid2 = wRay Q qb :=
        hSegInv mid2 qb (Disjoint.mono_left hSegMidQb hOpen2)
      rw [← hfM_eq, ← hw1, hfqb_eq, ← hw2]
  · 
    intro q hq hb_not hq_notV hprev_notV hprev
    have hColQ := hCollar q hq
    dsimp only at hColQ
    set b := (diagramAllArcsFlat mirrorConwayDiagram).getD q 0
    set pts := arcParamList P τ k_ray η_ray tc b
    set M := arcTotalSegs tc b
    obtain ⟨hb1, hb22, hMb_ge, hColRest⟩ := hColQ
    obtain ⟨hPtsLen, _, hPts0, hPtsM, _, _⟩ := hArc.2 b hb1 hb22
    change pts.length = M + 1 at hPtsLen
    have h0 : 0 < pts.length := by omega
    have hM : M < pts.length := by omega
    cases href : refPortIn mirrorConwayDiagram q
    · simp only [href, Bool.false_eq_true, ↓reduceIte] at hColRest
      obtain ⟨hStartEq, hEndVal, _⟩ := hColRest
      have hEndEqFin : arcEndCrossing b = ⟨(sigmaArcFlat mirrorConwayDiagram q) / 4, hprev⟩ :=
        Fin.ext hEndVal
      have hvS : (arcStartCrossing b).val ∉ faceVerts := by rw [hStartEq]; exact hq_notV
      have hvE : (arcEndCrossing b).val ∉ faceVerts := by rw [hEndVal]; exact hprev_notV
      have hDisjAll : Disjoint (f '' Set.Icc (pts[0]'h0) (pts[M]'hM)) (polyEdgeSet2D Q) := by
        rw [hPts0 h0, hPtsM hM]
        exact hDisjIcc b hb1 hb22 hb_not hvS hvE
      have hw := hChainInv b hb1 hb22 0 M (by omega) hM hDisjAll
      rw [hPts0 h0, hPtsM hM, hEnd1 b hb1 hb22, hEnd2 b hb1 hb22, hStartEq, hEndEqFin] at hw
      exact hw
    · simp only [href, ↓reduceIte] at hColRest
      obtain ⟨hEndEq, hStartVal, _⟩ := hColRest
      have hStartEqFin : arcStartCrossing b = ⟨(sigmaArcFlat mirrorConwayDiagram q) / 4, hprev⟩ :=
        Fin.ext hStartVal
      have hvS : (arcStartCrossing b).val ∉ faceVerts := by rw [hStartVal]; exact hprev_notV
      have hvE : (arcEndCrossing b).val ∉ faceVerts := by rw [hEndEq]; exact hq_notV
      have hDisjAll : Disjoint (f '' Set.Icc (pts[0]'h0) (pts[M]'hM)) (polyEdgeSet2D Q) := by
        rw [hPts0 h0, hPtsM hM]
        exact hDisjIcc b hb1 hb22 hb_not hvS hvE
      have hw := hChainInv b hb1 hb22 0 M (by omega) hM hDisjAll
      rw [hPts0 h0, hPtsM hM, hEnd1 b hb1 hb22, hEnd2 b hb1 hb22, hStartEqFin, hEndEq] at hw
      exact hw.symm
  · 
    intro q₀ hq₀ h2not hq₀_or ρ hρ
    have hOpen2 : Disjoint (f '' Set.Ioo (τ 1) (τ 2)) (polyEdgeSet2D Q) := by
      simpa using hOpenDisj 2 (by omega) (by omega) h2not
    have hpts2_def : arcParamList P τ k_ray η_ray tc 2 = pts₂ := rfl
    have h0_lt2 : 0 < pts₂.length := by omega
    have h1_lt2 : 1 < pts₂.length := by omega
    have hqa_lt2 : arc2QaIdx tc < pts₂.length := by omega
    have hqb_lt2 : arc2QbIdx tc < pts₂.length := by omega
    have hM2_1_lt2 : arcTotalSegs tc 2 - 1 < pts₂.length := by omega
    have hM2_lt2 : arcTotalSegs tc 2 < pts₂.length := by omega
    have hpts2_0 : pts₂[0]'h0_lt2 = τ 1 := by simpa using hArc2Spec.2.2.1 h0_lt2
    have hpts2_M : pts₂[arcTotalSegs tc 2]'hM2_lt2 = τ 2 := by simpa using hArc2Spec.2.2.2.1 hM2_lt2
    have hpts2_qa : pts₂[arc2QaIdx tc]'hqa_lt2 = qab.1 := by
      rw [← List.getD_eq_getElem pts₂ 0 hqa_lt2]; exact hget_qa
    have hpts2_qb : pts₂[arc2QbIdx tc]'hqb_lt2 = qab.2 := by
      rw [← List.getD_eq_getElem pts₂ 0 hqb_lt2]; exact hget_qb
    rcases hq₀_or with rfl | rfl
    · have hCol1 := hCollar 1 hq₀
      dsimp only at hCol1
      have ha1_eq : (diagramAllArcsFlat mirrorConwayDiagram).getD 1 0 = 2 := by decide
      have href1 : refPortIn mirrorConwayDiagram 1 = false := by decide
      rw [ha1_eq, hpts2_def] at hCol1
      simp only [href1, Bool.false_eq_true, ↓reduceIte] at hCol1
      obtain ⟨_, _, _, _, _, hSpec1⟩ := hCol1
      obtain ⟨hΔ_pos, hRay1⟩ := hSpec1 h0_lt2 h1_lt2
      set Δ := pts₂[1]'h1_lt2 - pts₂[0]'h0_lt2 with hΔ_def
      let τ_in : ℝ := min (ρ / 2) (Δ / 2)
      have hτ_pos : 0 < τ_in := lt_min (by linarith) (by linarith)
      have hτ_lt_ρ : τ_in < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hτ_lt_Δ : τ_in < Δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      obtain ⟨hPinEq, hPinSeg⟩ := hRay1 τ_in ⟨le_of_lt hτ_pos, le_of_lt hτ_lt_Δ⟩
      have hmono_1qa : pts₂[1]'h1_lt2 ≤ pts₂[arc2QaIdx tc]'hqa_lt2 :=
        hPtsMono 2 (by omega) (by omega) 1 (arc2QaIdx tc) hQaIdx_ge hqa_lt2
      have hDisjCol : Disjoint (segment ℝ (f (pts₂[0]'h0_lt2 + τ_in)) (f (pts₂[1]'h1_lt2))) (polyEdgeSet2D Q) := by
        rw [hPinSeg]
        refine Disjoint.mono_left (Set.image_mono ?_) hOpen2
        intro x ⟨hx0, hx1⟩
        exact ⟨by linarith [hpts2_0, hΔ_def], by linarith [hpts2_qa, hΔ_def]⟩
      have hDisjChain : Disjoint (f '' Set.Icc (pts₂[1]'h1_lt2) (pts₂[arc2QaIdx tc]'hqa_lt2)) (polyEdgeSet2D Q) := by
        refine Disjoint.mono_left (Set.image_mono ?_) hOpen2
        intro x ⟨hx0, hx1⟩
        exact ⟨by linarith [hpts2_0, hΔ_def], by linarith [hpts2_qa, hΔ_def]⟩
      refine ⟨τ_in, hτ_pos, hτ_lt_ρ, ?_⟩
      rw [← hPinEq,
          hSegInv _ _ hDisjCol,
          hChainInv 2 (by omega) (by omega) 1 (arc2QaIdx tc) hQaIdx_ge hqa_lt2 hDisjChain,
          hpts2_qa, ← hqa_eq_f,
          hSegInv qa mid2 (Disjoint.mono_left hSegQaMid hOpen2)]
    · have hCol4 := hCollar 4 hq₀
      dsimp only at hCol4
      have ha4_eq : (diagramAllArcsFlat mirrorConwayDiagram).getD 4 0 = 2 := by decide
      have href4 : refPortIn mirrorConwayDiagram 4 = true := by decide
      rw [ha4_eq, hpts2_def] at hCol4
      simp only [href4, ↓reduceIte] at hCol4
      obtain ⟨_, _, _, _, _, hSpec4⟩ := hCol4
      obtain ⟨hΔ_pos, hRay4⟩ := hSpec4 hM2_1_lt2 hM2_lt2
      set Δ := pts₂[arcTotalSegs tc 2]'hM2_lt2 - pts₂[arcTotalSegs tc 2 - 1]'hM2_1_lt2 with hΔ_def
      let τ_in : ℝ := min (ρ / 2) (Δ / 2)
      have hτ_pos : 0 < τ_in := lt_min (by linarith) (by linarith)
      have hτ_lt_ρ : τ_in < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hτ_lt_Δ : τ_in < Δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      obtain ⟨hPinEq, hPinSeg⟩ := hRay4 τ_in ⟨le_of_lt hτ_pos, le_of_lt hτ_lt_Δ⟩
      have hmono_qbM : pts₂[arc2QbIdx tc]'hqb_lt2 ≤ pts₂[arcTotalSegs tc 2 - 1]'hM2_1_lt2 :=
        hPtsMono 2 (by omega) (by omega) (arc2QbIdx tc) (arcTotalSegs tc 2 - 1) hQbIdx_le hM2_1_lt2
      have hDisjCol : Disjoint
          (segment ℝ (f (pts₂[arcTotalSegs tc 2 - 1]'hM2_1_lt2)) (f (pts₂[arcTotalSegs tc 2]'hM2_lt2 - τ_in)))
          (polyEdgeSet2D Q) := by
        rw [hPinSeg]
        refine Disjoint.mono_left (Set.image_mono ?_) hOpen2
        intro x ⟨hx0, hx1⟩
        exact ⟨by linarith [hpts2_qb, hΔ_def], by linarith [hpts2_M, hΔ_def]⟩
      have hDisjChain : Disjoint
          (f '' Set.Icc (pts₂[arc2QbIdx tc]'hqb_lt2) (pts₂[arcTotalSegs tc 2 - 1]'hM2_1_lt2))
          (polyEdgeSet2D Q) := by
        refine Disjoint.mono_left (Set.image_mono ?_) hOpen2
        intro x ⟨hx0, hx1⟩
        exact ⟨by linarith [hpts2_qb, hΔ_def], by linarith [hpts2_M, hΔ_def]⟩
      refine ⟨τ_in, hτ_pos, hτ_lt_ρ, ?_⟩
      rw [← hPinEq,
          ← hSegInv _ _ hDisjCol,
          ← hChainInv 2 (by omega) (by omega) (arc2QbIdx tc) (arcTotalSegs tc 2 - 1) hQbIdx_le hM2_1_lt2 hDisjChain,
          hpts2_qb, ← hqb_eq_f,
          ← hSegInv mid2 qb (Disjoint.mono_left hSegMidQb hOpen2)]
  · 
    intro q hq hb_not hprev_notV hprev ρ hρ
    have hColQ := hCollar q hq
    dsimp only at hColQ
    set b := (diagramAllArcsFlat mirrorConwayDiagram).getD q 0
    set pts := arcParamList P τ k_ray η_ray tc b
    set M := arcTotalSegs tc b
    obtain ⟨hb1, hb22, hMb_ge, hColRest⟩ := hColQ
    obtain ⟨hPtsLen, _, hPts0, hPtsM, _, _⟩ := hArc.2 b hb1 hb22
    change pts.length = M + 1 at hPtsLen
    have h0 : 0 < pts.length := by omega
    have h1 : 1 < pts.length := by omega
    have hM1 : M - 1 < pts.length := by omega
    have hM : M < pts.length := by omega
    cases href : refPortIn mirrorConwayDiagram q
    · simp only [href, Bool.false_eq_true, ↓reduceIte] at hColRest
      obtain ⟨_, hEndVal, hSpec⟩ := hColRest
      have hEndEqFin : arcEndCrossing b = ⟨(sigmaArcFlat mirrorConwayDiagram q) / 4, hprev⟩ :=
        Fin.ext hEndVal
      have hvE : (arcEndCrossing b).val ∉ faceVerts := by rw [hEndVal]; exact hprev_notV
      obtain ⟨hΔ_pos, hRay⟩ := hSpec h0 h1
      set Δ := pts[1]'h1 - pts[0]'h0 with hΔ_def
      let τ_in : ℝ := min (ρ / 2) (Δ / 2)
      have hτ_pos : 0 < τ_in := lt_min (by linarith) (by linarith)
      have hτ_lt_ρ : τ_in < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hτ_lt_Δ : τ_in < Δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      obtain ⟨hPinEq, hPinSeg⟩ := hRay τ_in ⟨le_of_lt hτ_pos, le_of_lt hτ_lt_Δ⟩
      have hmono_1M : pts[1]'h1 ≤ pts[M]'hM := hPtsMono b hb1 hb22 1 M hMb_ge hM
      have hpts0_eq : pts[0]'h0 = τ ((b : ℤ) - 1) := hPts0 h0
      have hptsM_eq : pts[M]'hM = τ (b : ℤ) := hPtsM hM
      have hDisjCol : Disjoint (segment ℝ (f (pts[0]'h0 + τ_in)) (f (pts[1]'h1))) (polyEdgeSet2D Q) := by
        rw [hPinSeg]
        exact hDisjIoc b hb1 hb22 hb_not hvE (pts[0]'h0 + τ_in) (pts[1]'h1)
          (by linarith [hpts0_eq, hΔ_def]) (by linarith [hptsM_eq, hΔ_def])
      have hDisjChain : Disjoint (f '' Set.Icc (pts[1]'h1) (pts[M]'hM)) (polyEdgeSet2D Q) :=
        hDisjIoc b hb1 hb22 hb_not hvE (pts[1]'h1) (pts[M]'hM)
          (by linarith [hpts0_eq, hΔ_def]) (by linarith [hptsM_eq, hΔ_def])
      refine ⟨τ_in, hτ_pos, hτ_lt_ρ, ?_⟩
      rw [← hPinEq,
          hSegInv _ _ hDisjCol,
          hChainInv b hb1 hb22 1 M hMb_ge hM hDisjChain,
          hptsM_eq, hEnd2 b hb1 hb22, hEndEqFin]
    · simp only [href, ↓reduceIte] at hColRest
      obtain ⟨_, hStartVal, hSpec⟩ := hColRest
      have hStartEqFin : arcStartCrossing b = ⟨(sigmaArcFlat mirrorConwayDiagram q) / 4, hprev⟩ :=
        Fin.ext hStartVal
      have hvS : (arcStartCrossing b).val ∉ faceVerts := by rw [hStartVal]; exact hprev_notV
      obtain ⟨hΔ_pos, hRay⟩ := hSpec hM1 hM
      set Δ := pts[M]'hM - pts[M - 1]'hM1 with hΔ_def
      let τ_in : ℝ := min (ρ / 2) (Δ / 2)
      have hτ_pos : 0 < τ_in := lt_min (by linarith) (by linarith)
      have hτ_lt_ρ : τ_in < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hτ_lt_Δ : τ_in < Δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      obtain ⟨hPinEq, hPinSeg⟩ := hRay τ_in ⟨le_of_lt hτ_pos, le_of_lt hτ_lt_Δ⟩
      have hmono_0M1 : pts[0]'h0 ≤ pts[M - 1]'hM1 := hPtsMono b hb1 hb22 0 (M - 1) (by omega) hM1
      have hpts0_eq : pts[0]'h0 = τ ((b : ℤ) - 1) := hPts0 h0
      have hptsM_eq : pts[M]'hM = τ (b : ℤ) := hPtsM hM
      have hDisjCol : Disjoint (segment ℝ (f (pts[M - 1]'hM1)) (f (pts[M]'hM - τ_in))) (polyEdgeSet2D Q) := by
        rw [hPinSeg]
        exact hDisjIco b hb1 hb22 hb_not hvS (pts[M - 1]'hM1) (pts[M]'hM - τ_in)
          (by linarith [hpts0_eq, hΔ_def]) (by linarith [hptsM_eq, hΔ_def])
      have hDisjChain : Disjoint (f '' Set.Icc (pts[0]'h0) (pts[M - 1]'hM1)) (polyEdgeSet2D Q) :=
        hDisjIco b hb1 hb22 hb_not hvS (pts[0]'h0) (pts[M - 1]'hM1)
          (by linarith [hpts0_eq, hΔ_def]) (by linarith [hptsM_eq, hΔ_def])
      refine ⟨τ_in, hτ_pos, hτ_lt_ρ, ?_⟩
      rw [← hPinEq,
          ← hSegInv _ _ hDisjCol,
          ← hChainInv b hb1 hb22 0 (M - 1) (by omega) hM1 hDisjChain,
          hpts0_eq, hEnd1 b hb1 hb22, hStartEqFin]


theorem single_normalized_polygon_positive_winding (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray R : ℝ) (tc : TargetCounts)
    (hWind : WindingEngineSpec)
    (hNorm : NormalizedMirrorData P τ k_ray η_ray)
    (hR : 0 < R)
    (hInHalf : P.image ⊆ openCube3 (R / 2))
    (hValidTc : ValidTargetFor τ k_ray tc)
    (hComb : CombinatorialCellSpec tc)
    (hSimp : ∀ f : Fin 14, IsSimplePoly2D (singleFacePoly2D P τ k_ray η_ray R tc f))
    (hSq : ∀ f : Fin 14, ∀ p ∈ singleFacePoly2D P τ k_ray η_ray R tc f, p ∈ closedSquare2 R)
    (hArc : ArcParamSpec P τ k_ray η_ray R tc) :
    ∀ f : Fin 14,
      ∃ x ∉ polyEdgeSet2D (singleFacePoly2D P τ k_ray η_ray R tc f),
        wRay (singleFacePoly2D P τ k_ray η_ray R tc f) x = 1 :=
by
  obtain ⟨hFarEast, _, hMidEsc⟩ := simple_poly_east_escape_positive_winding hWind
  obtain ⟨hRawEdges, hIdx0, hIdx12, hIdx13, hWitComb⟩ :=
    mirror_face_and_witness_combinatorics tc hValidTc.1
  obtain ⟨hEtaBounds, ⟨hqbqa, hMid2Clear⟩, hRayDetOpp, hStepAlign, hAvoidance⟩ :=
    normalized_polygon_port_rays_and_arc_avoidance P τ k_ray η_ray R tc
      hWind hNorm hR hInHalf hValidTc hArc
  let ev := evalSkelVert P τ k_ray η_ray R tc
  let qa := ev (SkelVert.arcInt 2 (arc2QaIdx tc))
  let qb := ev (SkelVert.arcInt 2 (arc2QbIdx tc))
  let mid2 := (1 / 2 : ℝ) • qb + (1 / 2 : ℝ) • qa
  have hRayMod : ∀ (r : Fin 11) (j : ℕ),
      portRayVec P.vertices τ r (j % 4) = portRayVec P.vertices τ r j := by
    intro r j
    simp only [portRayVec, Nat.mod_mod]
  intro f
  by_cases hf0 : f.val = 0
  · have hf_eq : f = ⟨0, by decide⟩ := Fin.ext hf0
    subst hf_eq
    let f0 : Fin 14 := ⟨0, by decide⟩
    let h0_13 : Fin 13 := ⟨0, by decide⟩
    let Qf := singleFacePoly2D P τ k_ray η_ray R tc f0
    obtain ⟨hPorts₀, hEdges₀⟩ := hRawEdges h0_13 ev
    let faceArcs₀ :=
      (mirrorFacePorts h0_13).map (fun p => (diagramAllArcsFlat mirrorConwayDiagram).getD p 0)
    let faceVerts₀ := (mirrorFacePorts h0_13).map (· / 4)
    have hFA₀ : ∀ a ∈ faceArcs₀,
        1 ≤ a ∧ a ≤ 22 ∧
        (arcStartCrossing a).val ∈ faceVerts₀ ∧
        (arcEndCrossing a).val ∈ faceVerts₀ := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
      exact hPorts₀ p hp
    have hQf_raw : Qf = (rawFaceVertIDs tc h0_13).map ev := rfl
    have hSub₀ : polyEdgeSet2D Qf ⊆
        (⋃ a ∈ faceArcs₀,
          ⋃ uv ∈ chainAdjPairs (arcVertIDs tc a),
            segment ℝ (ev uv.1) (ev uv.2)) := by
      intro z hz
      rw [hQf_raw, hEdges₀] at hz
      simp only [Set.mem_iUnion, exists_prop] at hz ⊢
      rcases hz with ⟨p, hp, uv, huv, hz_seg⟩
      exact ⟨(diagramAllArcsFlat mirrorConwayDiagram).getD p 0,
        List.mem_map_of_mem hp, uv, huv, hz_seg⟩
    have hSubImg₀ : polyEdgeSet2D Qf ⊆ projXY '' P.image :=
      (hAvoidance Qf faceArcs₀ faceVerts₀ (hSimp f0).1 (hSq f0) hFA₀ hSub₀).1
    obtain ⟨i, hi_a, hi_b⟩ := hIdx0
    have hlenQ : Qf.length = (polyVertIDs tc f0).length := List.length_map _
    let iQ : Fin Qf.length := ⟨i.val, hlenQ.symm ▸ i.isLt⟩
    have ha : Qf[iQ.val]'iQ.isLt = qb := by
      have h1 : Qf[iQ.val]'iQ.isLt = ev ((polyVertIDs tc f0)[i.val]'i.isLt) := by
        simp [Qf, singleFacePoly2D, iQ, ev]
      rw [h1, hi_a]
    have hb : Qf[(iQ.val + 1) % Qf.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) = qa := by
      have h2 : Qf[(iQ.val + 1) % Qf.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
          ev ((polyVertIDs tc f0)[(i.val + 1) % (polyVertIDs tc f0).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
        simp [Qf, singleFacePoly2D, iQ, hlenQ, ev]
      rw [h2, hi_b]
    apply hMidEsc R Qf (hSimp f0) (hSq f0) iQ
    · rw [ha, hb]
      exact hqbqa
    · intro x hx
      have hmid_eq : (1 / 2 : ℝ) • Qf[iQ.val]'iQ.isLt +
          (1 / 2 : ℝ) • Qf[(iQ.val + 1) % Qf.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) = mid2 := by
        rw [ha, hb]
      rw [hmid_eq] at hx ⊢
      intro hmem
      exact hMid2Clear x hx (hSubImg₀ hmem)
  · by_cases hf11 : f.val ≤ 11
    · let h : Fin 13 := ⟨f.val + 1, by omega⟩
      have hh2 : 2 ≤ h.val := by dsimp [h]; omega
      let Qf := singleFacePoly2D P τ k_ray η_ray R tc f
      have hPolyEq : polyVertIDs tc f = rawFaceVertIDs tc h := by
        simp only [polyVertIDs, hf0, ↓reduceIte, hf11, ↓reduceDIte]
        rfl
      have hQf_raw : Qf = (rawFaceVertIDs tc h).map ev := by
        dsimp [Qf, singleFacePoly2D, ev]
        rw [hPolyEq]
      have hlenQ : Qf.length = (rawFaceVertIDs tc h).length := by
        rw [hQf_raw, List.length_map]
      obtain ⟨hPorts, hEdges⟩ := hRawEdges h ev
      let faceArcs :=
        (mirrorFacePorts h).map (fun p => (diagramAllArcsFlat mirrorConwayDiagram).getD p 0)
      let faceVerts := (mirrorFacePorts h).map (· / 4)
      have hFA : ∀ a ∈ faceArcs,
          1 ≤ a ∧ a ≤ 22 ∧
          (arcStartCrossing a).val ∈ faceVerts ∧
          (arcEndCrossing a).val ∈ faceVerts := by
        intro a ha
        rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
        exact hPorts p hp
      have hSub : polyEdgeSet2D Qf ⊆
          (⋃ a ∈ faceArcs,
            ⋃ uv ∈ chainAdjPairs (arcVertIDs tc a),
              segment ℝ (ev uv.1) (ev uv.2)) := by
        intro z hz
        rw [hQf_raw, hEdges] at hz
        simp only [Set.mem_iUnion, exists_prop] at hz ⊢
        rcases hz with ⟨p, hp, uv, huv, hz_seg⟩
        exact ⟨(diagramAllArcsFlat mirrorConwayDiagram).getD p 0,
          List.mem_map_of_mem hp, uv, huv, hz_seg⟩
      obtain ⟨_, hMid2Zero, hQ0Cross, hInterCross, hQ0Ray, hFinalRay⟩ :=
        hAvoidance Qf faceArcs faceVerts (hSimp f).1 (hSq f) hFA hSub
      obtain ⟨h2not, hqs_len, hqs_mem, hqs_0, hqs_chain,
          r, j_out, j_in, hj_out, hj_in_lt, hj_in_or, hqs_last, hCornerRaw⟩ :=
        hWitComb h hh2
      set qs := mirrorWitnessPorts h
      change 2 ∉ faceArcs at h2not
      have hMid0 : wRay Qf mid2 = 0 := hMid2Zero h2not
      let e₁ := portRayVec P.vertices τ r j_out
      let e₂ := portRayVec P.vertices τ r (j_out + 1)
      let p₁ := 4 * r.val + j_out
      let p₂ := 4 * r.val + (j_out + 1) % 4
      have hp₁ : p₁ < 44 := by dsimp [p₁]; omega
      have hp₂ : p₂ < 44 := by dsimp [p₂]; omega
      obtain ⟨lam₁, hlam₁, hAlign₁⟩ := hStepAlign p₁ hp₁
      obtain ⟨lam₂, hlam₂, hAlign₂⟩ := hStepAlign p₂ hp₂
      have hp₁_r : (⟨p₁ / 4, by omega⟩ : Fin 11) = r := by ext; dsimp [p₁]; omega
      have hp₁_m : p₁ % 4 = j_out := by dsimp [p₁]; omega
      have hp₂_r : (⟨p₂ / 4, by omega⟩ : Fin 11) = r := by ext; dsimp [p₂]; omega
      have hp₂_m : p₂ % 4 = (j_out + 1) % 4 := by dsimp [p₂]; omega
      have hAlign₁' : ev (portStepVert tc p₁) = ev (SkelVert.crossing r) + lam₁ • e₁ := by
        simpa only [hp₁_r, hp₁_m] using hAlign₁
      have hAlign₂' : ev (portStepVert tc p₂) = ev (SkelVert.crossing r) + lam₂ • e₂ := by
        have htmp : ev (portStepVert tc p₂) =
            ev (SkelVert.crossing r) + lam₂ • portRayVec P.vertices τ r ((j_out + 1) % 4) := by
          simpa only [hp₂_r, hp₂_m] using hAlign₂
        rw [htmp, hRayMod r (j_out + 1)]
      have h3L : 3 ≤ (rawFaceVertIDs tc h).length := by
        have h3Q : 3 ≤ Qf.length := (hSimp f).1
        omega
      have hQ0_eq : ∀ h0 : 0 < Qf.length, Qf[0]'h0 = ev (SkelVert.crossing r) := by
        intro h0
        have h0L : 0 < (rawFaceVertIDs tc h).length := by omega
        have h1L : 1 < (rawFaceVertIDs tc h).length := by omega
        have hLL : (rawFaceVertIDs tc h).length - 1 < (rawFaceVertIDs tc h).length := by omega
        have hget : Qf[0]'h0 = ev ((rawFaceVertIDs tc h)[0]'h0L) := by
          simp [hQf_raw]
        rw [hget, (hCornerRaw h0L h1L hLL).1]
      have hCorner : ∀ (h0 : 0 < Qf.length) (h1 : 1 < Qf.length) (hL : Qf.length - 1 < Qf.length),
          Qf[1]'h1 = Qf[0]'h0 + lam₁ • e₁ ∧ Qf[Qf.length - 1]'hL = Qf[0]'h0 + lam₂ • e₂ := by
        intro h0 h1 hL
        have h0L : 0 < (rawFaceVertIDs tc h).length := by omega
        have h1L : 1 < (rawFaceVertIDs tc h).length := by omega
        have hLL : (rawFaceVertIDs tc h).length - 1 < (rawFaceVertIDs tc h).length := by omega
        obtain ⟨hc0, hc1, hcL⟩ := hCornerRaw h0L h1L hLL
        have hget1 : Qf[1]'h1 = ev ((rawFaceVertIDs tc h)[1]'h1L) := by
          simp [hQf_raw]
        have hgetL : Qf[Qf.length - 1]'hL =
            ev ((rawFaceVertIDs tc h)[(rawFaceVertIDs tc h).length - 1]'hLL) := by
          simp [hQf_raw, hlenQ]
        rw [hQ0_eq h0, hget1, hc1, hAlign₁', hgetL, hcL, hAlign₂']
        exact ⟨rfl, rfl⟩
      have hIn : ∀ ρ : ℝ, 0 < ρ →
          ∃ (τ_in : ℝ) (p_in : ℝ × ℝ),
            0 < τ_in ∧ τ_in < ρ ∧ wRay Qf p_in = 0 ∧
            ∀ h0 : 0 < Qf.length, p_in = Qf[0]'h0 - τ_in • e₁ ∨ p_in = Qf[0]'h0 - τ_in • e₂ := by
        intro ρ hρ
        have hex_tau : ∃ τ_in : ℝ, 0 < τ_in ∧ τ_in < ρ ∧
            wRay Qf (ev (SkelVert.crossing r) + τ_in • portRayVec P.vertices τ r j_in) = 0 := by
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
            have hq₀_44 : q₀ < 44 := by dsimp [q₀]; omega
            have hq₀_or : q₀ = 1 ∨ q₀ = 4 := by
              rw [← hqs0_eq]
              exact hqs_0 hq0_lt
            obtain ⟨τ_in, hτ_pos, hτ_lt, hτ_w⟩ := hQ0Ray q₀ hq₀_44 h2not hq₀_or ρ hρ
            have hq₀_r : (⟨q₀ / 4, by omega⟩ : Fin 11) = r := by ext; dsimp [q₀]; omega
            have hq₀_m : q₀ % 4 = j_in := by dsimp [q₀]; omega
            refine ⟨τ_in, hτ_pos, hτ_lt, ?_⟩
            rw [← hMid0]
            simpa only [hq₀_r, hq₀_m] using hτ_w
          · have hChainZero : ∀ k : ℕ, ∀ hk1 : k + 1 < qs.length,
                ∀ hdiv : qs[k]'(Nat.lt_of_succ_lt hk1) / 4 < 11,
                wRay Qf (ev (SkelVert.crossing ⟨qs[k]'(Nat.lt_of_succ_lt hk1) / 4, hdiv⟩)) = 0 := by
              intro k
              induction k with
              | zero =>
                intro hk1 hdiv
                have hq0_mem : qs[0]'(Nat.lt_of_succ_lt hk1) ∈ qs := List.getElem_mem _
                have hq0_44 : qs[0]'(Nat.lt_of_succ_lt hk1) < 44 := (hqs_mem _ hq0_mem).1
                have hq0_notV : (qs[0]'(Nat.lt_of_succ_lt hk1) / 4) ∉ faceVerts :=
                  (hqs_chain 0 hk1).1
                have hq0_or := hqs_0 (Nat.lt_of_succ_lt hk1)
                rw [hQ0Cross _ hq0_44 h2not hq0_or hq0_notV, hMid0]
              | succ k ih =>
                intro hk2 hdiv1
                have hk1 : k + 1 < qs.length := Nat.lt_of_succ_lt hk2
                have hqk1_notV_raw : (qs[k + 1]'hk1 / 4) ∉ faceVerts := (hqs_chain (k + 1) hk2).1
                obtain ⟨hqk_notV_raw, hsig_eq_raw⟩ := hqs_chain k hk1
                have hqk_44 : qs[k]'(Nat.lt_of_succ_lt hk1) < 44 :=
                  (hqs_mem _ (List.getElem_mem _)).1
                have hqk1_44 : qs[k + 1]'hk1 < 44 :=
                  (hqs_mem _ (List.getElem_mem _)).1
                have hqk1_notA :
                    (diagramAllArcsFlat mirrorConwayDiagram).getD (qs[k + 1]'hk1) 0 ∉ faceArcs :=
                  (hqs_mem _ (List.getElem_mem _)).2
                have hprev_notV :
                    ((sigmaArcFlat mirrorConwayDiagram (qs[k + 1]'hk1)) / 4) ∉ faceVerts := by
                  rw [hsig_eq_raw]; exact hqk_notV_raw
                have hprev_lt :
                    (sigmaArcFlat mirrorConwayDiagram (qs[k + 1]'hk1)) / 4 < 11 := by
                  rw [hsig_eq_raw]; omega
                have hstep :=
                  hInterCross (qs[k + 1]'hk1) hqk1_44 hqk1_notA hqk1_notV_raw hprev_notV hprev_lt
                have hfin_eq :
                    (⟨(sigmaArcFlat mirrorConwayDiagram (qs[k + 1]'hk1)) / 4, hprev_lt⟩ : Fin 11) =
                      ⟨qs[k]'(Nat.lt_of_succ_lt hk1) / 4, by omega⟩ := by
                  ext; dsimp only; exact hsig_eq_raw
                rw [hstep, hfin_eq]
                exact ih hk1 (by omega)
            have hk_pen : (qs.length - 2) + 1 < qs.length := by omega
            have hql : qs.length - 1 < qs.length := by omega
            have hq_prev_44 : qs[qs.length - 2]'(Nat.lt_of_succ_lt hk_pen) < 44 :=
              (hqs_mem _ (List.getElem_mem _)).1
            have hq_last_44 : qs[qs.length - 1]'hql < 44 :=
              (hqs_mem _ (List.getElem_mem _)).1
            have hq_last_notA :
                (diagramAllArcsFlat mirrorConwayDiagram).getD (qs[qs.length - 1]'hql) 0 ∉ faceArcs :=
              (hqs_mem _ (List.getElem_mem _)).2
            have hidx_eq : (qs.length - 2) + 1 = qs.length - 1 := by omega
            have hq_succ_eq : qs[(qs.length - 2) + 1]'hk_pen = qs[qs.length - 1]'hql := by
              simp [hidx_eq]
            obtain ⟨hq_prev_notV, hsig_last⟩ := hqs_chain (qs.length - 2) hk_pen
            rw [hq_succ_eq] at hsig_last
            have hprev_last_notV :
                ((sigmaArcFlat mirrorConwayDiagram (qs[qs.length - 1]'hql)) / 4) ∉ faceVerts := by
              rw [hsig_last]; exact hq_prev_notV
            have hprev_last_lt :
                (sigmaArcFlat mirrorConwayDiagram (qs[qs.length - 1]'hql)) / 4 < 11 := by
              rw [hsig_last]; omega
            obtain ⟨τ_in, hτ_pos, hτ_lt, hτ_w⟩ :=
              hFinalRay (qs[qs.length - 1]'hql) hq_last_44 hq_last_notA
                hprev_last_notV hprev_last_lt ρ hρ
            have hq_last_val : qs[qs.length - 1]'hql = 4 * r.val + j_in := hqs_last hql
            have hq_last_r : (⟨(qs[qs.length - 1]'hql) / 4, by omega⟩ : Fin 11) = r := by
              ext
              dsimp only
              rw [hq_last_val]
              omega
            have hq_last_m : (qs[qs.length - 1]'hql) % 4 = j_in := by
              rw [hq_last_val]
              omega
            have hfin_prev :
                (⟨(sigmaArcFlat mirrorConwayDiagram (qs[qs.length - 1]'hql)) / 4, hprev_last_lt⟩ : Fin 11) =
                  ⟨(qs[qs.length - 2]'(Nat.lt_of_succ_lt hk_pen)) / 4, by omega⟩ := by
              ext; dsimp only; exact hsig_last
            refine ⟨τ_in, hτ_pos, hτ_lt, ?_⟩
            have hzero_prev := hChainZero (qs.length - 2) hk_pen (by omega)
            have hτ_w' :
                wRay Qf (ev (SkelVert.crossing r) + τ_in • portRayVec P.vertices τ r j_in) =
                  wRay Qf (ev (SkelVert.crossing ⟨(qs[qs.length - 2]'(Nat.lt_of_succ_lt hk_pen)) / 4, by omega⟩)) := by
              simpa only [hq_last_r, hq_last_m, hfin_prev] using hτ_w
            rw [hτ_w', hzero_prev]
        obtain ⟨τ_in, hτ_pos, hτ_lt, hτ_w⟩ := hex_tau
        refine ⟨τ_in, ev (SkelVert.crossing r) + τ_in • portRayVec P.vertices τ r j_in,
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
    · by_cases hf12 : f.val = 12
      · have hf_eq : f = ⟨12, by decide⟩ := Fin.ext hf12
        subst hf_eq
        let Qf := singleFacePoly2D P τ k_ray η_ray R tc ⟨12, by decide⟩
        obtain ⟨i, hi_a, hi_b⟩ := hIdx12
        have hlenQ : Qf.length = (polyVertIDs tc ⟨12, by decide⟩).length := List.length_map _
        let iQ : Fin Qf.length := ⟨i.val, by rw [hlenQ]; exact i.isLt⟩
        have ha : Qf[iQ.val]'iQ.isLt = (R, -(η_ray / 2)) := by
          have h1 : Qf[iQ.val]'iQ.isLt = ev ((polyVertIDs tc ⟨12, by decide⟩)[i.val]'i.isLt) := by
            simp [Qf, singleFacePoly2D, iQ, ev]
          rw [h1, hi_a]
          rfl
        have hb : Qf[(iQ.val + 1) % Qf.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
            (R, η_ray / 2) := by
          have h2 : Qf[(iQ.val + 1) % Qf.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
              ev ((polyVertIDs tc ⟨12, by decide⟩)[(i.val + 1) % (polyVertIDs tc ⟨12, by decide⟩).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
            simp [Qf, singleFacePoly2D, iQ, hlenQ, ev]
          rw [h2, hi_b]
          rfl
        apply hMidEsc R Qf (hSimp ⟨12, by decide⟩) (hSq ⟨12, by decide⟩) iQ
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
          exact (hFarEast R Qf (hSq ⟨12, by decide⟩) (x, _) hx).1
      · have hf13 : f.val = 13 := by omega
        have hf_eq : f = ⟨13, by decide⟩ := Fin.ext hf13
        subst hf_eq
        let Qf := singleFacePoly2D P τ k_ray η_ray R tc ⟨13, by decide⟩
        obtain ⟨i, hi_a, hi_b⟩ := hIdx13
        have hlenQ : Qf.length = (polyVertIDs tc ⟨13, by decide⟩).length := List.length_map _
        let iQ : Fin Qf.length := ⟨i.val, by rw [hlenQ]; exact i.isLt⟩
        have ha : Qf[iQ.val]'iQ.isLt = (R, η_ray / 2) := by
          have h1 : Qf[iQ.val]'iQ.isLt = ev ((polyVertIDs tc ⟨13, by decide⟩)[i.val]'i.isLt) := by
            simp [Qf, singleFacePoly2D, iQ, ev]
          rw [h1, hi_a]
          rfl
        have hb : Qf[(iQ.val + 1) % Qf.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
            (R, R) := by
          have h2 : Qf[(iQ.val + 1) % Qf.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
              ev ((polyVertIDs tc ⟨13, by decide⟩)[(i.val + 1) % (polyVertIDs tc ⟨13, by decide⟩).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
            simp [Qf, singleFacePoly2D, iQ, hlenQ, ev]
          rw [h2, hi_b]
          rfl
        apply hMidEsc R Qf (hSimp ⟨13, by decide⟩) (hSq ⟨13, by decide⟩) iQ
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
          exact (hFarEast R Qf (hSq ⟨13, by decide⟩) (x, _) hx).1


theorem fourteen_cell_winding_partition_of_square (R η : ℝ) (Q : Fin 14 → List (ℝ × ℝ))
    (tris : Fin 14 → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (hWind : WindingEngineSpec)
    (hR : 0 < R) (hEtaPos : 0 < η) (hEtaLt : η < R)
    (hSimp : ∀ f : Fin 14, IsSimplePoly2D (Q f))
    (hSq : ∀ f : Fin 14, ∀ p ∈ Q f, p ∈ closedSquare2 R)
    (hSum : ∀ x : ℝ × ℝ,
      ((List.finRange 14).map (fun f => wRay (Q f) x)).sum =
        edgeCrossInt (R, -R) (R, -η) x +
        edgeCrossInt (R, -η) (R, η) x +
        edgeCrossInt (R, η) (R, R) x +
        edgeCrossInt (R, R) (-R, R) x +
        edgeCrossInt (-R, R) (-R, -R) x +
        edgeCrossInt (-R, -R) (R, -R) x)
    (hPT : ∀ f : Fin 14, PolyTriangulationData (Q f) 1 (tris f)) :
    (⋃ f : Fin 14, ⋃ t ∈ tris f, triHull2D t) = closedSquare2 R ∧
    ∀ f g : Fin 14, f ≠ g →
      (⋃ t ∈ tris f, triHull2D t) ∩ (⋃ t ∈ tris g, triHull2D t) ⊆
        polyEdgeSet2D (Q f) ∩ polyEdgeSet2D (Q g) :=
by
  
  have hSubdiv := hWind.2.1
  have hSeg1 : (R, -η) ∈ segment ℝ (R, -R) (R, η) := by
    rw [segment_eq_image ℝ (R, -R) (R, η)]
    refine ⟨(R - η) / (R + η), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    have hpos : R + η ≠ 0 := ne_of_gt (by linarith)
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · ring
    · field_simp [hpos]; ring
  have hSeg2 : (R, η) ∈ segment ℝ (R, -R) (R, R) := by
    rw [segment_eq_image ℝ (R, -R) (R, R)]
    refine ⟨(R + η) / (2 * R), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    have hpos : 2 * R ≠ 0 := ne_of_gt (by linarith)
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · ring
    · field_simp [hpos]; ring
  have hSumSq : ∀ x : ℝ × ℝ, ∑ f : Fin 14, wRay (Q f) x = wRay (squareLoop2D R) x := by
    intro x
    have hc1 := hSubdiv (R, -R) (R, η) (R, -η) x hSeg1
    have hc2 := hSubdiv (R, -R) (R, R) (R, η) x hSeg2
    have hSqLoop : wRay (squareLoop2D R) x =
        edgeCrossInt (R, -R) (R, R) x +
        edgeCrossInt (R, R) (-R, R) x +
        edgeCrossInt (-R, R) (-R, -R) x +
        edgeCrossInt (-R, -R) (R, -R) x := by
      simp only [wRay, squareLoop2D, List.length_cons, List.length_nil,
        List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      dsimp only [Fin.val_zero, Fin.val_succ]
      norm_num
      omega
    rw [Fin.sum_univ_def, hSqLoop]
    have h6 := hSum x
    omega
  
  let D : Fin 14 → Set (ℝ × ℝ) := fun f => ⋃ t ∈ tris f, triHull2D t
  let U : Set (ℝ × ℝ) := ⋃ f : Fin 14, D f
  have hSqConv : Convex ℝ (closedSquare2 R) := by
    intro p hp q hq a b ha hb hab
    refine ⟨?_, ?_⟩
    · dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc |a * p.1 + b * q.1|
          ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
        _ = a * |p.1| + b * |q.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * R + b * R :=
            add_le_add (mul_le_mul_of_nonneg_left hp.1 ha) (mul_le_mul_of_nonneg_left hq.1 hb)
        _ = (a + b) * R := by ring
        _ = R := by rw [hab, one_mul]
    · dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc |a * p.2 + b * q.2|
          ≤ |a * p.2| + |b * q.2| := abs_add_le _ _
        _ = a * |p.2| + b * |q.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * R + b * R :=
            add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
        _ = (a + b) * R := by ring
        _ = R := by rw [hab, one_mul]
  have hU_sub : U ⊆ closedSquare2 R := by
    refine Set.iUnion_subset fun f => Set.iUnion₂_subset fun t ht => ?_
    obtain ⟨h1, h2, h3, _⟩ := (hPT f).2.1 t ht
    refine convexHull_min ?_ hSqConv
    rintro p (rfl | rfl | rfl)
    · exact hSq f t.1 h1
    · exact hSq f t.2.1 h2
    · exact hSq f t.2.2 h3
  have hClosedTri : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D t) := by
    intro t
    exact Set.Finite.isClosed_convexHull (E := ℝ × ℝ) (𝕜 := ℝ)
      (Set.Finite.insert t.1 (Set.Finite.insert t.2.1 (Set.finite_singleton t.2.2)))
  have hU_closed : IsClosed U := by
    refine isClosed_iUnion_of_finite fun f => ?_
    exact (List.finite_toSet (tris f)).isClosed_biUnion fun t _ => hClosedTri t
  have hEdge_closed : ∀ Q' : List (ℝ × ℝ), IsClosed (polyEdgeSet2D Q') := by
    intro Q'
    dsimp only [polyEdgeSet2D]
    refine isClosed_iUnion_of_finite fun i => ?_
    rw [← convexHull_pair (𝕜 := ℝ)]
    exact Set.Finite.isClosed_convexHull (E := ℝ × ℝ) (𝕜 := ℝ)
      (Set.Finite.insert _ (Set.finite_singleton _))
  
  let S_open : Set (ℝ × ℝ) := {x | |x.1| < R ∧ |x.2| < R}
  have hOpen_sub : S_open ⊆ U := by
    intro x hx
    by_cases hEx : ∃ f : Fin 14, x ∈ polyEdgeSet2D (Q f)
    · rcases hEx with ⟨f₀, hf₀⟩
      exact Set.mem_iUnion.mpr ⟨f₀, (hPT f₀).2.2.2.1 hf₀⟩
    · have hNotEx : ∀ f : Fin 14, x ∉ polyEdgeSet2D (Q f) := not_exists.mp hEx
      have hSq1 : wRay (squareLoop2D R) x = 1 := hWind.2.2.2.2.2 R hR x hx.1 hx.2
      have hSum1 : ∑ f : Fin 14, wRay (Q f) x = 1 := (hSumSq x).trans hSq1
      have hNotAllZero : ¬ ∀ f : Fin 14, wRay (Q f) x = 0 := by
        intro hAll
        have h0 : ∑ f : Fin 14, wRay (Q f) x = 0 := Finset.sum_eq_zero fun f _ => hAll f
        omega
      rcases not_forall.mp hNotAllZero with ⟨f₀, hf₀_ne⟩
      have hChar := (hPT f₀).2.2.2.2.1 x (hNotEx f₀)
      have hw1 : wRay (Q f₀) x = 1 := by rcases hChar.2 with h0 | h1 <;> omega
      exact Set.mem_iUnion.mpr ⟨f₀, hChar.1.mpr hw1⟩
  have hClosed_in_closure : closedSquare2 R ⊆ closure S_open := by
    intro p hp
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (2 * R))
    have h2R : 0 < 2 * R := by linarith
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε h2R)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_eps : δ ≤ ε / (2 * R) := min_le_right _ _
    let lam : ℝ := 1 - δ
    have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
    have hlam_lt_one : lam < 1 := by dsimp only [lam]; linarith
    refine ⟨(lam * p.1, lam * p.2), ⟨?_, ?_⟩, ?_⟩
    · dsimp only
      rw [abs_mul, abs_of_pos hlam_pos]
      calc lam * |p.1| ≤ lam * R := mul_le_mul_of_nonneg_left hp.1 (le_of_lt hlam_pos)
        _ < 1 * R := mul_lt_mul_of_pos_right hlam_lt_one hR
        _ = R := one_mul R
    · dsimp only
      rw [abs_mul, abs_of_pos hlam_pos]
      calc lam * |p.2| ≤ lam * R := mul_le_mul_of_nonneg_left hp.2 (le_of_lt hlam_pos)
        _ < 1 * R := mul_lt_mul_of_pos_right hlam_lt_one hR
        _ = R := one_mul R
    · rw [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have hSub1 : (p - (lam * p.1, lam * p.2)).1 = δ * p.1 := by
        dsimp only [Prod.fst_sub, lam]; ring
      have hSub2 : (p - (lam * p.1, lam * p.2)).2 = δ * p.2 := by
        dsimp only [Prod.snd_sub, lam]; ring
      rw [hSub1, hSub2, abs_mul, abs_mul, abs_of_pos hδ_pos]
      have hδR : δ * R < ε := by
        calc δ * R ≤ (ε / (2 * R)) * R := mul_le_mul_of_nonneg_right hδ_le_eps (le_of_lt hR)
          _ = ε / 2 := by field_simp [ne_of_gt hR]
          _ < ε := by linarith
      exact max_lt
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp.1 (le_of_lt hδ_pos)) hδR)
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp.2 (le_of_lt hδ_pos)) hδR)
  have hCov : U = closedSquare2 R :=
    Set.Subset.antisymm hU_sub (hClosed_in_closure.trans (closure_minimal hOpen_sub hU_closed))
  
  have hHalf : ∀ f g : Fin 14, f ≠ g → ∀ z ∈ D f, z ∈ D g → z ∈ polyEdgeSet2D (Q f) := by
    intro f g hfg z hzf hzg
    by_contra hz_not_f
    
    have hOpenCompl : IsOpen ((polyEdgeSet2D (Q f))ᶜ) := (hEdge_closed (Q f)).isOpen_compl
    obtain ⟨r₀, hr₀, hBallSub⟩ := Metric.isOpen_iff.mp hOpenCompl z hz_not_f
    have hDisjBall : Disjoint (Metric.ball z r₀) (polyEdgeSet2D (Q f)) :=
      Set.disjoint_left.mpr fun w hw => hBallSub hw
    have hwz_f : wRay (Q f) z = 1 := ((hPT f).2.2.2.2.1 z hz_not_f).1.mp hzf
    have hBallWind : ∀ w ∈ Metric.ball z r₀, wRay (Q f) w = 1 := by
      intro w hw
      have hEq := hWind.2.2.1 (Q f) (hSimp f).1 (Metric.ball z r₀)
        (convex_ball z r₀).isPreconnected hDisjBall z (Metric.mem_ball_self hr₀) w hw
      exact hEq.symm.trans hwz_f
    
    have hzg' : ∃ t₀ ∈ tris g, z ∈ triHull2D t₀ := by
      simpa only [D, Set.mem_iUnion, exists_prop] using hzg
    rcases hzg' with ⟨t₀, ht₀, hzt₀⟩
    let a : ℝ × ℝ := t₀.1
    let b : ℝ × ℝ := t₀.2.1
    let c : ℝ × ℝ := t₀.2.2
    obtain ⟨haQ, hbQ, hcQ, hDetPos1⟩ := (hPT g).2.1 t₀ ht₀
    let Δ : ℝ := det2D (b - a) (c - a)
    have hΔ : 0 < Δ := by dsimp only [Δ, a, b, c]; norm_num at hDetPos1; exact hDetPos1
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
    have haSq := hSq g a haQ
    have hbSq := hSq g b hbQ
    have hcSq := hSq g c hcQ
    let β : ℝ × ℝ → ℝ := fun y => det2D (y - a) (c - a) / Δ
    let γ : ℝ × ℝ → ℝ := fun y => det2D (b - a) (y - a) / Δ
    let α : ℝ × ℝ → ℝ := fun y => 1 - β y - γ y
    have hRecon : ∀ y : ℝ × ℝ, α y • a + β y • b + γ y • c = y := by
      intro y
      ext <;>
        (simp only [α, β, γ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
         field_simp [hΔ_ne]
         dsimp only [Δ, det2D, Prod.fst_sub, Prod.snd_sub]
         ring)
    have hAffβ : ∀ (y₁ y₂ : ℝ × ℝ) (u v : ℝ), u + v = 1 →
        β (u • y₁ + v • y₂) = u * β y₁ + v * β y₂ := by
      intro y₁ y₂ u v huv
      have hv : v = 1 - u := by linarith
      rw [hv]
      simp only [β, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [hΔ_ne]; ring
    have hAffγ : ∀ (y₁ y₂ : ℝ × ℝ) (u v : ℝ), u + v = 1 →
        γ (u • y₁ + v • y₂) = u * γ y₁ + v * γ y₂ := by
      intro y₁ y₂ u v huv
      have hv : v = 1 - u := by linarith
      rw [hv]
      simp only [γ, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [hΔ_ne]; ring
    have hAffα : ∀ (y₁ y₂ : ℝ × ℝ) (u v : ℝ), u + v = 1 →
        α (u • y₁ + v • y₂) = u * α y₁ + v * α y₂ := by
      intro y₁ y₂ u v huv
      dsimp only [α]
      rw [hAffβ y₁ y₂ u v huv, hAffγ y₁ y₂ u v huv]
      have hv : v = 1 - u := by linarith
      rw [hv]; ring
    have hβa : β a = 0 := by simp [β, det2D]
    have hγa : γ a = 0 := by simp [γ, det2D]
    have hαa : α a = 1 := by simp [α, hβa, hγa]
    have hβb : β b = 1 := div_self hΔ_ne
    have hγb : γ b = 0 := by dsimp only [γ, det2D]; field_simp [hΔ_ne]; ring
    have hαb : α b = 0 := by simp [α, hβb, hγb]
    have hβc : β c = 0 := by dsimp only [β, det2D]; field_simp [hΔ_ne]; ring
    have hγc : γ c = 1 := div_self hΔ_ne
    have hαc : α c = 0 := by simp [α, hβc, hγc]
    have hz_bary : 0 ≤ α z ∧ 0 ≤ β z ∧ 0 ≤ γ z := by
      have hConvPos : Convex ℝ {y : ℝ × ℝ | 0 ≤ α y ∧ 0 ≤ β y ∧ 0 ≤ γ y} := by
        intro y₁ hy₁ y₂ hy₂ u v hu hv huv
        refine ⟨?_, ?_, ?_⟩
        · change 0 ≤ α (u • y₁ + v • y₂)
          rw [hAffα y₁ y₂ u v huv]
          exact add_nonneg (mul_nonneg hu hy₁.1) (mul_nonneg hv hy₂.1)
        · change 0 ≤ β (u • y₁ + v • y₂)
          rw [hAffβ y₁ y₂ u v huv]
          exact add_nonneg (mul_nonneg hu hy₁.2.1) (mul_nonneg hv hy₂.2.1)
        · change 0 ≤ γ (u • y₁ + v • y₂)
          rw [hAffγ y₁ y₂ u v huv]
          exact add_nonneg (mul_nonneg hu hy₁.2.2) (mul_nonneg hv hy₂.2.2)
      have hSubPos : triHull2D t₀ ⊆ {y : ℝ × ℝ | 0 ≤ α y ∧ 0 ≤ β y ∧ 0 ≤ γ y} := by
        refine convexHull_min ?_ hConvPos
        rintro p (rfl | rfl | rfl)
        · exact ⟨by rw [hαa]; norm_num, by rw [hβa], by rw [hγa]⟩
        · exact ⟨by rw [hαb], by rw [hβb]; norm_num, by rw [hγb]⟩
        · exact ⟨by rw [hαc], by rw [hβc], by rw [hγc]; norm_num⟩
      exact hSubPos hzt₀
    
    have hPosInHull : ∀ w : ℝ × ℝ, 0 < α w → 0 < β w → 0 < γ w → w ∈ triHull2D t₀ := by
      intro w hαw hβw hγw
      have hs : 0 < β w + γ w := add_pos hβw hγw
      have hs_ne : β w + γ w ≠ 0 := ne_of_gt hs
      let p_bc : ℝ × ℝ := (β w / (β w + γ w)) • b + (γ w / (β w + γ w)) • c
      have ha_mem : a ∈ triHull2D t₀ := subset_convexHull ℝ {a, b, c} (by simp)
      have hb_mem : b ∈ triHull2D t₀ := subset_convexHull ℝ {a, b, c} (by simp)
      have hc_mem : c ∈ triHull2D t₀ := subset_convexHull ℝ {a, b, c} (by simp)
      have hp_bc : p_bc ∈ triHull2D t₀ :=
        (convex_convexHull ℝ {a, b, c}) hb_mem hc_mem
          (div_nonneg (le_of_lt hβw) (le_of_lt hs))
          (div_nonneg (le_of_lt hγw) (le_of_lt hs))
          (by field_simp [hs_ne])
      have hw_comb : α w • a + (β w + γ w) • p_bc ∈ triHull2D t₀ :=
        (convex_convexHull ℝ {a, b, c}) ha_mem hp_bc (le_of_lt hαw) (le_of_lt hs)
          (by dsimp only [α]; ring)
      have hw_eq : α w • a + (β w + γ w) • p_bc = w := by
        calc α w • a + (β w + γ w) • p_bc
            = α w • a + β w • b + γ w • c := by
              ext <;> simp only [p_bc, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul] <;> field_simp [hs_ne] <;> ring
          _ = w := hRecon w
      rwa [← hw_eq]
    have hStrictCoord : ∀ (u₁ u₂ u₃ val : ℝ) (w : ℝ × ℝ),
        0 < α w → 0 < β w → 0 < γ w →
        |u₁| ≤ R → |u₂| ≤ R → |u₃| ≤ R →
        ¬(u₁ = u₂ ∧ u₁ = u₃) →
        val = α w * u₁ + β w * u₂ + γ w * u₃ →
        |val| < R := by
      intro u₁ u₂ u₃ val w hαw hβw hγw hu₁ hu₂ hu₃ hNotEq hval
      rcases abs_le.mp hu₁ with ⟨hu₁_lo, hu₁_hi⟩
      rcases abs_le.mp hu₂ with ⟨hu₂_lo, hu₂_hi⟩
      rcases abs_le.mp hu₃ with ⟨hu₃_lo, hu₃_hi⟩
      have hsum1 : α w + β w + γ w = 1 := by dsimp only [α]; ring
      rw [abs_lt]
      refine ⟨?_, ?_⟩
      · by_contra hle
        have hle' : val ≤ -R := not_lt.mp hle
        have hsum_lo : α w * (-R) + β w * (-R) + γ w * (-R) = -R := by
          calc α w * (-R) + β w * (-R) + γ w * (-R)
              = -(α w + β w + γ w) * R := by ring
            _ = -R := by rw [hsum1]; ring
        have h1 : u₁ = -R := by
          by_contra hne
          have hlt : -R < u₁ := lt_of_le_of_ne hu₁_lo (Ne.symm hne)
          linarith [mul_lt_mul_of_pos_left hlt hαw,
            mul_le_mul_of_nonneg_left hu₂_lo (le_of_lt hβw),
            mul_le_mul_of_nonneg_left hu₃_lo (le_of_lt hγw)]
        have h2 : u₂ = -R := by
          by_contra hne
          have hlt : -R < u₂ := lt_of_le_of_ne hu₂_lo (Ne.symm hne)
          linarith [mul_le_mul_of_nonneg_left hu₁_lo (le_of_lt hαw),
            mul_lt_mul_of_pos_left hlt hβw,
            mul_le_mul_of_nonneg_left hu₃_lo (le_of_lt hγw)]
        have h3 : u₃ = -R := by
          by_contra hne
          have hlt : -R < u₃ := lt_of_le_of_ne hu₃_lo (Ne.symm hne)
          linarith [mul_le_mul_of_nonneg_left hu₁_lo (le_of_lt hαw),
            mul_le_mul_of_nonneg_left hu₂_lo (le_of_lt hβw),
            mul_lt_mul_of_pos_left hlt hγw]
        exact hNotEq ⟨h1.trans h2.symm, h1.trans h3.symm⟩
      · by_contra hge
        have hge' : R ≤ val := not_lt.mp hge
        have hsum_hi : α w * R + β w * R + γ w * R = R := by
          calc α w * R + β w * R + γ w * R
              = (α w + β w + γ w) * R := by ring
            _ = R := by rw [hsum1, one_mul]
        have h1 : u₁ = R := by
          by_contra hne
          have hlt : u₁ < R := lt_of_le_of_ne hu₁_hi hne
          linarith [mul_lt_mul_of_pos_left hlt hαw,
            mul_le_mul_of_nonneg_left hu₂_hi (le_of_lt hβw),
            mul_le_mul_of_nonneg_left hu₃_hi (le_of_lt hγw)]
        have h2 : u₂ = R := by
          by_contra hne
          have hlt : u₂ < R := lt_of_le_of_ne hu₂_hi hne
          linarith [mul_le_mul_of_nonneg_left hu₁_hi (le_of_lt hαw),
            mul_lt_mul_of_pos_left hlt hβw,
            mul_le_mul_of_nonneg_left hu₃_hi (le_of_lt hγw)]
        have h3 : u₃ = R := by
          by_contra hne
          have hlt : u₃ < R := lt_of_le_of_ne hu₃_hi hne
          linarith [mul_le_mul_of_nonneg_left hu₁_hi (le_of_lt hαw),
            mul_le_mul_of_nonneg_left hu₂_hi (le_of_lt hβw),
            mul_lt_mul_of_pos_left hlt hγw]
        exact hNotEq ⟨h1.trans h2.symm, h1.trans h3.symm⟩
    have hPosInOpenSq : ∀ w : ℝ × ℝ, 0 < α w → 0 < β w → 0 < γ w → |w.1| < R ∧ |w.2| < R := by
      intro w hαw hβw hγw
      have hw_rec := hRecon w
      have hw1 : w.1 = α w * a.1 + β w * b.1 + γ w * c.1 := by
        simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using (congrArg Prod.fst hw_rec).symm
      have hw2 : w.2 = α w * a.2 + β w * b.2 + γ w * c.2 := by
        simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using (congrArg Prod.snd hw_rec).symm
      have hNotAll1 : ¬(a.1 = b.1 ∧ a.1 = c.1) := by
        rintro ⟨h12, h13⟩
        have h0 : Δ = 0 := by
          dsimp only [Δ, det2D, Prod.fst_sub, Prod.snd_sub]
          rw [← h12, ← h13]; ring
        exact hΔ_ne h0
      have hNotAll2 : ¬(a.2 = b.2 ∧ a.2 = c.2) := by
        rintro ⟨h12, h13⟩
        have h0 : Δ = 0 := by
          dsimp only [Δ, det2D, Prod.fst_sub, Prod.snd_sub]
          rw [← h12, ← h13]; ring
        exact hΔ_ne h0
      exact ⟨hStrictCoord a.1 b.1 c.1 w.1 w hαw hβw hγw haSq.1 hbSq.1 hcSq.1 hNotAll1 hw1,
        hStrictCoord a.2 b.2 c.2 w.2 w hαw hβw hγw haSq.2 hbSq.2 hcSq.2 hNotAll2 hw2⟩
    
    let m₀ : ℝ × ℝ := ((a.1 + b.1 + c.1) / 3, (a.2 + b.2 + c.2) / 3)
    have hβm₀ : β m₀ = 1 / 3 := by
      dsimp only [β, m₀]
      field_simp [hΔ_ne]
      dsimp only [Δ, det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    have hγm₀ : γ m₀ = 1 / 3 := by
      dsimp only [γ, m₀]
      field_simp [hΔ_ne]
      dsimp only [Δ, det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    have hαm₀ : α m₀ = 1 / 3 := by
      dsimp only [α]; rw [hβm₀, hγm₀]; norm_num
    let lam : ℝ := min (1 / 2) (r₀ / (2 * (‖m₀ - z‖ + 1)))
    have hDenomZ : 0 < 2 * (‖m₀ - z‖ + 1) := by linarith [norm_nonneg (m₀ - z)]
    have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hr₀ hDenomZ)
    have hlam_le_half : lam ≤ 1 / 2 := min_le_left _ _
    have hlam_le_r₀ : lam ≤ r₀ / (2 * (‖m₀ - z‖ + 1)) := min_le_right _ _
    let y₀ : ℝ × ℝ := (1 - lam) • z + lam • m₀
    have hy₀_sub : y₀ - z = lam • (m₀ - z) := by
      ext <;> simp only [y₀, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hy₀_dist : ‖y₀ - z‖ < r₀ / 2 := by
      rw [hy₀_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
      have h1 : ‖m₀ - z‖ < ‖m₀ - z‖ + 1 := by linarith
      have h2 : 0 < ‖m₀ - z‖ + 1 := by linarith [norm_nonneg (m₀ - z)]
      calc lam * ‖m₀ - z‖ < lam * (‖m₀ - z‖ + 1) := mul_lt_mul_of_pos_left h1 hlam_pos
        _ ≤ (r₀ / (2 * (‖m₀ - z‖ + 1))) * (‖m₀ - z‖ + 1) :=
            mul_le_mul_of_nonneg_right hlam_le_r₀ (le_of_lt h2)
        _ = r₀ / 2 := by field_simp [ne_of_gt h2]
    have hβy₀ : lam / 3 ≤ β y₀ := by
      have h := hAffβ z m₀ (1 - lam) lam (by ring)
      dsimp only [y₀]; rw [h, hβm₀]
      have hnonneg : 0 ≤ (1 - lam) * β z := mul_nonneg (by linarith) hz_bary.2.1
      linarith
    have hγy₀ : lam / 3 ≤ γ y₀ := by
      have h := hAffγ z m₀ (1 - lam) lam (by ring)
      dsimp only [y₀]; rw [h, hγm₀]
      have hnonneg : 0 ≤ (1 - lam) * γ z := mul_nonneg (by linarith) hz_bary.2.2
      linarith
    have hαy₀ : lam / 3 ≤ α y₀ := by
      have h := hAffα z m₀ (1 - lam) lam (by ring)
      dsimp only [y₀]; rw [h, hαm₀]
      have hnonneg : 0 ≤ (1 - lam) * α z := mul_nonneg (by linarith) hz_bary.1
      linarith
    let M_lip : ℝ := |c.1 - a.1| + |c.2 - a.2| + |b.1 - a.1| + |b.2 - a.2| + 1
    have hMlip_pos : 0 < M_lip := by
      dsimp only [M_lip]
      linarith [abs_nonneg (c.1 - a.1), abs_nonneg (c.2 - a.2),
        abs_nonneg (b.1 - a.1), abs_nonneg (b.2 - a.2)]
    let r₁ : ℝ := min (1 / 2) (min (r₀ / 2) (lam * Δ / (12 * M_lip)))
    have hr₁_pos : 0 < r₁ :=
      lt_min (by norm_num) (lt_min (by linarith) (div_pos (mul_pos hlam_pos hΔ) (by linarith)))
    have hr₁_le_half : r₁ ≤ 1 / 2 := min_le_left _ _
    have hr₁_le_r₀ : r₁ ≤ r₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr₁_le_lip : r₁ ≤ lam * Δ / (12 * M_lip) := (min_le_right _ _).trans (min_le_right _ _)
    have hBoxProps : ∀ w : ℝ × ℝ, |w.1 - y₀.1| < r₁ → |w.2 - y₀.2| < r₁ →
        w ∈ Metric.ball z r₀ ∧ w ∈ D g ∧ (|w.1| < R ∧ |w.2| < R) := by
      intro w hw1 hw2
      have hw_norm : ‖w - y₀‖ < r₁ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_lt hw1 hw2
      have hw_ball : w ∈ Metric.ball z r₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsplit : w - z = (w - y₀) + (y₀ - z) := by abel
        rw [hsplit]
        calc ‖(w - y₀) + (y₀ - z)‖ ≤ ‖w - y₀‖ + ‖y₀ - z‖ := norm_add_le _ _
          _ < r₀ / 2 + r₀ / 2 := add_lt_add (lt_of_lt_of_le hw_norm hr₁_le_r₀) hy₀_dist
          _ = r₀ := by ring
      have hr₁M : r₁ * M_lip ≤ lam * Δ / 12 := by
        calc r₁ * M_lip ≤ (lam * Δ / (12 * M_lip)) * M_lip :=
              mul_le_mul_of_nonneg_right hr₁_le_lip (le_of_lt hMlip_pos)
          _ = lam * Δ / 12 := by field_simp [ne_of_gt hMlip_pos]
      have hβ_diff : |β w - β y₀| ≤ lam / 12 := by
        have hEq : β w - β y₀ = ((w.1 - y₀.1) * (c.2 - a.2) - (w.2 - y₀.2) * (c.1 - a.1)) / Δ := by
          dsimp only [β, det2D, Prod.fst_sub, Prod.snd_sub]; field_simp [hΔ_ne]; ring
        rw [hEq, abs_div, abs_of_pos hΔ]
        have hNum : |(w.1 - y₀.1) * (c.2 - a.2) - (w.2 - y₀.2) * (c.1 - a.1)| ≤ r₁ * M_lip := by
          calc |(w.1 - y₀.1) * (c.2 - a.2) - (w.2 - y₀.2) * (c.1 - a.1)|
              ≤ |(w.1 - y₀.1) * (c.2 - a.2)| + |(w.2 - y₀.2) * (c.1 - a.1)| := abs_sub _ _
            _ = |w.1 - y₀.1| * |c.2 - a.2| + |w.2 - y₀.2| * |c.1 - a.1| := by rw [abs_mul, abs_mul]
            _ ≤ r₁ * |c.2 - a.2| + r₁ * |c.1 - a.1| :=
                add_le_add
                  (mul_le_mul_of_nonneg_right (le_of_lt hw1) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right (le_of_lt hw2) (abs_nonneg _))
            _ = r₁ * (|c.2 - a.2| + |c.1 - a.1|) := by ring
            _ ≤ r₁ * M_lip := by
                apply mul_le_mul_of_nonneg_left _ (le_of_lt hr₁_pos)
                dsimp only [M_lip]
                linarith [abs_nonneg (b.1 - a.1), abs_nonneg (b.2 - a.2)]
        calc |(w.1 - y₀.1) * (c.2 - a.2) - (w.2 - y₀.2) * (c.1 - a.1)| / Δ
            ≤ (lam * Δ / 12) / Δ := div_le_div_of_nonneg_right (hNum.trans hr₁M) (le_of_lt hΔ)
          _ = lam / 12 := by field_simp [hΔ_ne]
      have hγ_diff : |γ w - γ y₀| ≤ lam / 12 := by
        have hEq : γ w - γ y₀ = ((b.1 - a.1) * (w.2 - y₀.2) - (b.2 - a.2) * (w.1 - y₀.1)) / Δ := by
          dsimp only [γ, det2D, Prod.fst_sub, Prod.snd_sub]; field_simp [hΔ_ne]; ring
        rw [hEq, abs_div, abs_of_pos hΔ]
        have hNum : |(b.1 - a.1) * (w.2 - y₀.2) - (b.2 - a.2) * (w.1 - y₀.1)| ≤ r₁ * M_lip := by
          calc |(b.1 - a.1) * (w.2 - y₀.2) - (b.2 - a.2) * (w.1 - y₀.1)|
              ≤ |(b.1 - a.1) * (w.2 - y₀.2)| + |(b.2 - a.2) * (w.1 - y₀.1)| := abs_sub _ _
            _ = |b.1 - a.1| * |w.2 - y₀.2| + |b.2 - a.2| * |w.1 - y₀.1| := by rw [abs_mul, abs_mul]
            _ ≤ |b.1 - a.1| * r₁ + |b.2 - a.2| * r₁ :=
                add_le_add
                  (mul_le_mul_of_nonneg_left (le_of_lt hw2) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left (le_of_lt hw1) (abs_nonneg _))
            _ = r₁ * (|b.1 - a.1| + |b.2 - a.2|) := by ring
            _ ≤ r₁ * M_lip := by
                apply mul_le_mul_of_nonneg_left _ (le_of_lt hr₁_pos)
                dsimp only [M_lip]
                linarith [abs_nonneg (c.1 - a.1), abs_nonneg (c.2 - a.2)]
        calc |(b.1 - a.1) * (w.2 - y₀.2) - (b.2 - a.2) * (w.1 - y₀.1)| / Δ
            ≤ (lam * Δ / 12) / Δ := div_le_div_of_nonneg_right (hNum.trans hr₁M) (le_of_lt hΔ)
          _ = lam / 12 := by field_simp [hΔ_ne]
      rcases abs_le.mp hβ_diff with ⟨hβ_lo, hβ_hi⟩
      rcases abs_le.mp hγ_diff with ⟨hγ_lo, hγ_hi⟩
      have hβw_pos : 0 < β w := by linarith
      have hγw_pos : 0 < γ w := by linarith
      have hαw_pos : 0 < α w := by dsimp only [α] at hαy₀ ⊢; linarith
      have hw_Dg : w ∈ D g :=
        Set.mem_iUnion₂.mpr ⟨t₀, ht₀, hPosInHull w hαw_pos hβw_pos hγw_pos⟩
      exact ⟨hw_ball, hw_Dg, hPosInOpenSq w hαw_pos hβw_pos hγw_pos⟩
    
    let M : ℕ := (Q g).length
    let s : Fin (2 * M + 1) → ℝ := fun k => (((k.val : ℝ) + 1) / (2 * (M : ℝ) + 2)) * r₁
    let wSample : Fin (2 * M + 1) → ℝ × ℝ := fun k => (y₀.1 + s k, y₀.2 + (s k) ^ 2)
    have hs_bounds : ∀ k : Fin (2 * M + 1), 0 < s k ∧ s k < r₁ ∧ (s k) ^ 2 < r₁ := by
      intro k
      have hk_lt : (k.val : ℝ) + 1 < 2 * (M : ℝ) + 2 := by
        have hk_nat : k.val < 2 * M + 1 := k.isLt
        have : (k.val : ℝ) < (2 * M + 1 : ℕ) := Nat.cast_lt.mpr hk_nat
        push_cast at this
        linarith
      have hden_pos : 0 < 2 * (M : ℝ) + 2 := by positivity
      have hnum_pos : 0 < (k.val : ℝ) + 1 := by positivity
      have hfrac_pos : 0 < ((k.val : ℝ) + 1) / (2 * (M : ℝ) + 2) := div_pos hnum_pos hden_pos
      have hfrac_lt : ((k.val : ℝ) + 1) / (2 * (M : ℝ) + 2) < 1 :=
        (div_lt_one hden_pos).mpr hk_lt
      have hsk_pos : 0 < s k := mul_pos hfrac_pos hr₁_pos
      have hsk_lt : s k < r₁ := by
        dsimp only [s]
        calc (((k.val : ℝ) + 1) / (2 * (M : ℝ) + 2)) * r₁ < 1 * r₁ :=
              mul_lt_mul_of_pos_right hfrac_lt hr₁_pos
          _ = r₁ := one_mul r₁
      have hsk_lt_one : s k < 1 := by linarith
      have hsq_lt : (s k) ^ 2 < r₁ := by
        calc (s k) ^ 2 = s k * s k := sq (s k)
          _ < 1 * s k := mul_lt_mul_of_pos_right hsk_lt_one hsk_pos
          _ = s k := one_mul (s k)
          _ < r₁ := hsk_lt
      exact ⟨hsk_pos, hsk_lt, hsq_lt⟩
    have hs_inj : ∀ k₁ k₂ : Fin (2 * M + 1), k₁ ≠ k₂ → s k₁ ≠ s k₂ := by
      intro k₁ k₂ hne heq
      have hden_ne : (2 * (M : ℝ) + 2) ≠ 0 := ne_of_gt (by positivity)
      have hr₁_ne : r₁ ≠ 0 := ne_of_gt hr₁_pos
      dsimp only [s] at heq
      have hval_eq : (k₁.val : ℝ) = (k₂.val : ℝ) := by
        have h1 : (((k₁.val : ℝ) + 1) / (2 * (M : ℝ) + 2)) =
            (((k₂.val : ℝ) + 1) / (2 * (M : ℝ) + 2)) := mul_right_cancel₀ hr₁_ne heq
        have h2 : (k₁.val : ℝ) + 1 = (k₂.val : ℝ) + 1 :=
          mul_right_cancel₀ hden_ne ((div_eq_div_iff hden_ne hden_ne).mp h1)
        linarith
      exact hne (Fin.ext (Nat.cast_injective hval_eq))
    have hEscape : ∃ k₀ : Fin (2 * M + 1), wSample k₀ ∉ polyEdgeSet2D (Q g) := by
      by_contra hAll
      have hAll' : ∀ k : Fin (2 * M + 1), wSample k ∈ polyEdgeSet2D (Q g) :=
        fun k => Classical.not_not.mp (not_exists.mp hAll k)
      have hAllSeg : ∀ k : Fin (2 * M + 1), ∃ i : Fin M,
          wSample k ∈ segment ℝ ((Q g)[i.val]'i.isLt)
            ((Q g)[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
        intro k
        simpa only [polyEdgeSet2D, M, Set.mem_iUnion] using hAll' k
      choose ϕ hϕ using hAllSeg
      have hCardLt : Fintype.card (Fin M) * 2 < Fintype.card (Fin (2 * M + 1)) := by
        simp only [Fintype.card_fin]; omega
      obtain ⟨i, hi_card⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card ϕ hCardLt
      obtain ⟨k₁, k₂, k₃, hk₁, hk₂, hk₃, hk₁₂, hk₁₃, hk₂₃⟩ :=
        Finset.two_lt_card_iff.mp hi_card
      have hϕ1 : ϕ k₁ = i := (Finset.mem_filter.mp hk₁).2
      have hϕ2 : ϕ k₂ = i := (Finset.mem_filter.mp hk₂).2
      have hϕ3 : ϕ k₃ = i := (Finset.mem_filter.mp hk₃).2
      let u : ℝ × ℝ := (Q g)[i.val]'i.isLt
      let v : ℝ × ℝ := (Q g)[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      have hSegDet : ∀ p ∈ segment ℝ u v, det2D (v - u) (p - u) = 0 := by
        intro p hp
        rw [segment_eq_image ℝ u v] at hp
        rcases hp with ⟨θ, _, rfl⟩
        simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hmem1 : wSample k₁ ∈ segment ℝ u v := by have h := hϕ k₁; rw [hϕ1] at h; exact h
      have hmem2 : wSample k₂ ∈ segment ℝ u v := by have h := hϕ k₂; rw [hϕ2] at h; exact h
      have hmem3 : wSample k₃ ∈ segment ℝ u v := by have h := hϕ k₃; rw [hϕ3] at h; exact h
      have hD1 : det2D (v - u) (wSample k₁ - u) = 0 := hSegDet _ hmem1
      have hD2 : det2D (v - u) (wSample k₂ - u) = 0 := hSegDet _ hmem2
      have hD3 : det2D (v - u) (wSample k₃ - u) = 0 := hSegDet _ hmem3
      let V : ℝ := (s k₁ - s k₂) * (s k₂ - s k₃) * (s k₃ - s k₁)
      have hV_ne : V ≠ 0 :=
        mul_ne_zero
          (mul_ne_zero (sub_ne_zero.mpr (hs_inj k₁ k₂ hk₁₂)) (sub_ne_zero.mpr (hs_inj k₂ k₃ hk₂₃)))
          (sub_ne_zero.mpr (hs_inj k₃ k₁ hk₁₃.symm))
      have hv1 : (v.1 - u.1) * V = 0 := by
        calc (v.1 - u.1) * V
            = -((s k₂ - s k₃) * det2D (v - u) (wSample k₁ - u) +
                (s k₃ - s k₁) * det2D (v - u) (wSample k₂ - u) +
                (s k₁ - s k₂) * det2D (v - u) (wSample k₃ - u)) := by
              dsimp only [V, wSample, det2D, Prod.fst_sub, Prod.snd_sub]; ring
          _ = 0 := by rw [hD1, hD2, hD3]; ring
      have hv2 : (v.2 - u.2) * V = 0 := by
        calc (v.2 - u.2) * V
            = -(((s k₂) ^ 2 - (s k₃) ^ 2) * det2D (v - u) (wSample k₁ - u) +
                ((s k₃) ^ 2 - (s k₁) ^ 2) * det2D (v - u) (wSample k₂ - u) +
                ((s k₁) ^ 2 - (s k₂) ^ 2) * det2D (v - u) (wSample k₃ - u)) := by
              dsimp only [V, wSample, det2D, Prod.fst_sub, Prod.snd_sub]; ring
          _ = 0 := by rw [hD1, hD2, hD3]; ring
      have huv_eq : u = v := by
        have h1 : v.1 - u.1 = 0 := (mul_eq_zero.mp hv1).resolve_right hV_ne
        have h2 : v.2 - u.2 = 0 := (mul_eq_zero.mp hv2).resolve_right hV_ne
        ext <;> linarith
      exact (hSimp g).2.1 i huv_eq
    
    rcases hEscape with ⟨k₀, hwk₀_not_g⟩
    let w := wSample k₀
    obtain ⟨hsk₀_pos, hsk₀_lt, hsq₀_lt⟩ := hs_bounds k₀
    have hw_box1 : |w.1 - y₀.1| < r₁ := by
      dsimp only [w, wSample]
      rw [show y₀.1 + s k₀ - y₀.1 = s k₀ by ring, abs_of_pos hsk₀_pos]
      exact hsk₀_lt
    have hw_box2 : |w.2 - y₀.2| < r₁ := by
      dsimp only [w, wSample]
      rw [show y₀.2 + (s k₀) ^ 2 - y₀.2 = (s k₀) ^ 2 by ring, abs_of_pos (sq_pos_of_pos hsk₀_pos)]
      exact hsq₀_lt
    obtain ⟨hw_ball, hw_Dg, hw_sq⟩ := hBoxProps w hw_box1 hw_box2
    have hwf : wRay (Q f) w = 1 := hBallWind w hw_ball
    have hwg : wRay (Q g) w = 1 := ((hPT g).2.2.2.2.1 w hwk₀_not_g).1.mp hw_Dg
    have hw_sum : ∑ h : Fin 14, wRay (Q h) w = 1 :=
      (hSumSq w).trans (hWind.2.2.2.2.2 R hR w hw_sq.1 hw_sq.2)
    have hw_nonneg : ∀ h ∈ (Finset.univ : Finset (Fin 14)), 0 ≤ wRay (Q h) w := by
      intro h _
      rcases (hPT h).2.2.2.2.2 rfl w with h0 | h1 <;> omega
    have hle := Finset.add_le_sum hw_nonneg (Finset.mem_univ f) (Finset.mem_univ g) hfg
    omega
  
  refine ⟨hCov, ?_⟩
  intro f g hfg z hz
  exact ⟨hHalf f g hfg z hz.1 hz.2, hHalf g f hfg.symm z hz.2 hz.1⟩

