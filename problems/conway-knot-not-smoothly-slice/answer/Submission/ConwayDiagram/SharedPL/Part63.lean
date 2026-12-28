import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zero_y_bridge_three_region_partition_2d (hWind : WindingEngineSpec)
    (hPoly2D : RelPolyHomeo2DSpec) (R₀ : ℝ) (d : ℕ) (Q : List (ℝ × ℝ))
    (hR₀ : 2 < R₀) (hExt : IsExtremalInnerPoly2D R₀ Q d) :
    ∃ tris_in tris_bot tris_top : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      IsThreeRegionBridgePartition2D R₀ d Q tris_in tris_bot tris_top :=
by
  obtain ⟨hSimpQ, _hNodupQ, hd2, hdM, hPosQ, hBoundQ, hExtX⟩ := hExt
  have hR₀_pos : 0 < R₀ := by linarith
  have h0M : 0 < Q.length := by omega
  have hd_lt_M : d < Q.length := by omega
  obtain ⟨hSpreadQ, hXBoundQ⟩ := hExtX h0M hd_lt_M

  
  have hGetEq : ∀ (L : List (ℝ × ℝ)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    clear * -
    rintro L a _ ha _ rfl; rfl

  have hSegMem : ∀ (a b p : ℝ × ℝ), p ∈ segment ℝ a b ↔
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ((1 - θ) * a.1 + θ * b.1, (1 - θ) * a.2 + θ * b.2) = p := by
    clear * -
    intro a b p
    rw [segment_eq_image]
    constructor
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      exact ⟨θ, hθ0, hθ1, by ext <;> simp⟩
    · rintro ⟨θ, hθ0, hθ1, rfl⟩
      exact ⟨θ, ⟨hθ0, hθ1⟩, by ext <;> simp⟩

  have hCvxLo : ∀ {m a b θ : ℝ}, 0 ≤ θ → θ ≤ 1 → m ≤ a → m ≤ b → m ≤ (1 - θ) * a + θ * b := by
    clear * -
    intro m a b θ hθ0 hθ1 ha hb
    have h1 : (1 - θ) * m ≤ (1 - θ) * a := mul_le_mul_of_nonneg_left ha (by linarith)
    have h2 : θ * m ≤ θ * b := mul_le_mul_of_nonneg_left hb hθ0
    linarith

  have hCvxHi : ∀ {K a b θ : ℝ}, 0 ≤ θ → θ ≤ 1 → a ≤ K → b ≤ K → (1 - θ) * a + θ * b ≤ K := by
    clear * -
    intro K a b θ hθ0 hθ1 ha hb
    have h1 : (1 - θ) * a ≤ (1 - θ) * K := mul_le_mul_of_nonneg_left ha (by linarith)
    have h2 : θ * b ≤ θ * K := mul_le_mul_of_nonneg_left hb hθ0
    linarith

  have hCvxAbsLt : ∀ {K a b θ : ℝ}, 0 ≤ θ → θ ≤ 1 → |a| < K → |b| < K →
      |(1 - θ) * a + θ * b| < K := by
    clear * -
    intro K a b θ hθ0 hθ1 ha hb
    rcases abs_lt.mp ha with ⟨ha1, ha2⟩
    rcases abs_lt.mp hb with ⟨hb1, hb2⟩
    rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
    · simp [abs_lt, ha1, ha2]
    · rw [abs_lt]
      constructor
      · have h1 : (1 - θ) * (-K) ≤ (1 - θ) * a :=
          mul_le_mul_of_nonneg_left (le_of_lt ha1) (by linarith)
        have h2 : θ * (-K) < θ * b := mul_lt_mul_of_pos_left hb1 hθ_pos
        linarith
      · have h1 : (1 - θ) * a ≤ (1 - θ) * K :=
          mul_le_mul_of_nonneg_left (le_of_lt ha2) (by linarith)
        have h2 : θ * b < θ * K := mul_lt_mul_of_pos_left hb2 hθ_pos
        linarith

  have hCvxEqRight : ∀ {a b θ : ℝ}, 0 ≤ θ → θ ≤ 1 → a < b → b ≤ (1 - θ) * a + θ * b → θ = 1 := by
    clear * -
    intro a b θ _ hθ1 hab hle
    by_contra hne
    have hlt1 : 0 < 1 - θ := by linarith [lt_of_le_of_ne hθ1 hne]
    have hprod : 0 < (1 - θ) * (b - a) := mul_pos hlt1 (by linarith)
    linarith

  have hCvxEqLeft : ∀ {a b θ : ℝ}, 0 ≤ θ → θ ≤ 1 → a < b → (1 - θ) * a + θ * b ≤ a → θ = 0 := by
    clear * -
    intro a b θ hθ0 _ hab hle
    by_contra hne
    have hpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hne)
    have hprod : 0 < θ * (b - a) := mul_pos hpos (by linarith)
    linarith

  have hPolySegEnv : ∀ (L : List (ℝ × ℝ)) (x_lo x_hi : ℝ),
      (∀ v ∈ L, |v.1| < R₀ / 2 ∧ |v.2| < R₀ / 2) →
      (∀ v ∈ L, x_lo ≤ v.1 ∧ v.1 ≤ x_hi) →
      ∀ (a b : ℝ × ℝ), a ∈ L → b ∈ L →
        ∀ p ∈ segment ℝ a b,
          |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 ∧ x_lo ≤ p.1 ∧ p.1 ≤ x_hi := by
    clear * - hSegMem hCvxLo hCvxHi hCvxAbsLt
    intro L x_lo x_hi hBd hXBd a b ha hb p hp
    obtain ⟨θ, hθ0, hθ1, rfl⟩ := (hSegMem a b p).mp hp
    exact ⟨hCvxAbsLt hθ0 hθ1 (hBd a ha).1 (hBd b hb).1,
      hCvxAbsLt hθ0 hθ1 (hBd a ha).2 (hBd b hb).2,
      hCvxLo hθ0 hθ1 (hXBd a ha).1 (hXBd b hb).1,
      hCvxHi hθ0 hθ1 (hXBd a ha).2 (hXBd b hb).2⟩

  have hVertEdgeFaith : ∀ (L : List (ℝ × ℝ)), IsSimplePoly2D L →
      ∀ (u v : Fin L.length),
        L[u.val]'u.isLt ∈ segment ℝ (L[v.val]'v.isLt)
          (L[(v.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt))) →
        u.val = v.val ∨ u.val = (v.val + 1) % L.length := by
    clear * - hGetEq
    intro L hL ⟨uv, huv⟩ ⟨vv, hvv⟩ hMem
    dsimp only at hMem ⊢
    by_cases h1 : uv = vv
    · exact Or.inl h1
    · by_cases h2 : uv = (vv + 1) % L.length
      · exact Or.inr h2
      · exfalso
        have h0L : 0 < L.length := Nat.zero_lt_of_lt huv
        by_cases hAdj : (uv + 1) % L.length = vv
        · have hMod2 : (vv + 1) % L.length = (uv + 2) % L.length := by
            rw [← hAdj, Nat.mod_add_mod]
          rw [hGetEq L vv ((uv + 1) % L.length) hvv (Nat.mod_lt _ h0L) hAdj.symm,
            hGetEq L ((vv + 1) % L.length) ((uv + 2) % L.length)
              (Nat.mod_lt _ h0L) (Nat.mod_lt _ h0L) hMod2] at hMem
          have hSelf : L[uv]'huv ∈ segment ℝ (L[uv]'huv)
              (L[(uv + 1) % L.length]'(Nat.mod_lt _ h0L)) :=
            left_mem_segment ℝ _ _
          have hEqV : L[uv]'huv = L[(uv + 1) % L.length]'(Nat.mod_lt _ h0L) :=
            hL.2.2.1 ⟨uv, huv⟩ ⟨hSelf, hMem⟩
          exact hL.2.1 ⟨uv, huv⟩ hEqV
        · exact Set.disjoint_left.mp (hL.2.2.2 ⟨uv, huv⟩ ⟨vv, hvv⟩ h1 hAdj (Ne.symm h2))
            (left_mem_segment ℝ _ _) hMem

  have hSegNeg : ∀ (a b p : ℝ × ℝ), p ∈ segment ℝ (-a) (-b) ↔ -p ∈ segment ℝ a b := by
    clear * - hSegMem
    intro a b p
    rw [hSegMem, hSegMem]
    constructor
    · rintro ⟨θ, hθ0, hθ1, hp⟩
      refine ⟨θ, hθ0, hθ1, ?_⟩
      have h1 := congrArg Prod.fst hp
      have h2 := congrArg Prod.snd hp
      ext <;> simp only [Prod.fst_neg, Prod.snd_neg] at h1 h2 ⊢ <;> linarith
    · rintro ⟨θ, hθ0, hθ1, hp⟩
      refine ⟨θ, hθ0, hθ1, ?_⟩
      have h1 := congrArg Prod.fst hp
      have h2 := congrArg Prod.snd hp
      ext <;> simp only [Prod.fst_neg, Prod.snd_neg] at h1 h2 ⊢ <;> linarith

  have hNegSimple : ∀ (L : List (ℝ × ℝ)), IsSimplePoly2D L →
      IsSimplePoly2D (L.map (fun p => -p)) := by
    clear * - hSegNeg
    intro L hL
    have hLen : (L.map (fun p => -p)).length = L.length := List.length_map _
    refine ⟨by rw [hLen]; exact hL.1, ?_, ?_, ?_⟩
    · rintro ⟨iv, hiv⟩
      have hi : iv < L.length := hLen ▸ hiv
      dsimp only
      simp only [List.getElem_map, hLen, ne_eq, neg_inj]
      exact hL.2.1 ⟨iv, hi⟩
    · rintro ⟨iv, hiv⟩ p hp
      have hi : iv < L.length := hLen ▸ hiv
      dsimp only at hp ⊢
      simp only [List.getElem_map, hLen] at hp ⊢
      have hp' : -p ∈ segment ℝ (L[iv]'hi)
            (L[(iv + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) ∧
          -p ∈ segment ℝ (L[(iv + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
            (L[(iv + 2) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) :=
        ⟨(hSegNeg _ _ p).mp hp.1, (hSegNeg _ _ p).mp hp.2⟩
      exact neg_eq_iff_eq_neg.mp (hL.2.2.1 ⟨iv, hi⟩ hp')
    · rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij hij1 hji1
      dsimp only at hij hij1 hji1 ⊢
      rw [hLen] at hij1 hji1
      have hi : iv < L.length := hLen ▸ hiv
      have hj : jv < L.length := hLen ▸ hjv
      rw [Set.disjoint_left]
      intro p hpi hpj
      simp only [List.getElem_map, hLen] at hpi hpj
      exact Set.disjoint_left.mp (hL.2.2.2 ⟨iv, hi⟩ ⟨jv, hj⟩ hij hij1 hji1)
        ((hSegNeg _ _ p).mp hpi) ((hSegNeg _ _ p).mp hpj)

  
  obtain ⟨R_d, hRd_def⟩ : ∃ R_d : List (ℝ × ℝ), R_d = Q.drop d ++ Q.take d := ⟨_, rfl⟩
  have hRdLen : R_d.length = Q.length := by
    clear * - hd_lt_M hRd_def
    rw [hRd_def, List.length_append, List.length_drop, List.length_take]
    omega

  have hRdGet : ∀ (r : ℕ) (hr : r < R_d.length),
      R_d[r]'hr = Q[(r + d) % Q.length]'(Nat.mod_lt _ h0M) := by
    clear * - h0M hd_lt_M hGetEq hRd_def hRdLen
    intro r hr
    have hrM : r < Q.length := hRdLen ▸ hr
    have hr_raw : r < (Q.drop d ++ Q.take d).length := hRd_def ▸ hr
    have hEqR : R_d[r]'hr = (Q.drop d ++ Q.take d)[r]'hr_raw := by subst hRd_def; rfl
    rw [hEqR]
    by_cases hr_lt : r < (Q.drop d).length
    · rw [List.getElem_append_left hr_lt, List.getElem_drop]
      have hltM : r + d < Q.length := by rw [List.length_drop] at hr_lt; omega
      exact hGetEq Q (d + r) ((r + d) % Q.length) _ (Nat.mod_lt _ h0M)
        (by rw [Nat.mod_eq_of_lt hltM]; omega)
    · have hge : (Q.drop d).length ≤ r := Nat.le_of_not_lt hr_lt
      rw [List.getElem_append_right hge, List.getElem_take]
      have hgeM : Q.length ≤ r + d := by rw [List.length_drop] at hge; omega
      have hlt2 : r + d - Q.length < Q.length := by omega
      refine hGetEq Q (r - (Q.drop d).length) ((r + d) % Q.length) _ (Nat.mod_lt _ h0M) ?_
      rw [Nat.mod_eq_sub_mod hgeM, Nat.mod_eq_of_lt hlt2, List.length_drop]
      omega

  have hRd0 : R_d[0]'(by rw [hRdLen]; exact h0M) = Q[d]'hd_lt_M := by
    clear * - h0M hd_lt_M hGetEq hRdLen hRdGet
    rw [hRdGet]
    exact hGetEq Q ((0 + d) % Q.length) d (Nat.mod_lt _ h0M) hd_lt_M
      (by rw [Nat.zero_add, Nat.mod_eq_of_lt hd_lt_M])

  have hRdMd : R_d[Q.length - d]'(by rw [hRdLen]; omega) = Q[0]'h0M := by
    clear * - h0M hd_lt_M hGetEq hRdLen hRdGet
    rw [hRdGet]
    exact hGetEq Q ((Q.length - d + d) % Q.length) 0 (Nat.mod_lt _ h0M) h0M
      (by rw [show Q.length - d + d = Q.length from by omega, Nat.mod_self])

  have hRdMem : ∀ v ∈ R_d, v ∈ Q := by
    clear * - hRd_def
    rw [hRd_def]
    intro v hv
    rcases List.mem_append.mp hv with hv_d | hv_t
    · exact List.mem_of_mem_drop hv_d
    · exact List.mem_of_mem_take hv_t

  have hModShift1 : ∀ r : ℕ, ((r + 1) % Q.length + d) % Q.length = ((r + d) % Q.length + 1) % Q.length := by
    clear * -
    intro r
    rw [Nat.mod_add_mod, Nat.mod_add_mod, show r + 1 + d = r + d + 1 from by omega]

  have hModShift2 : ∀ r : ℕ, ((r + 2) % Q.length + d) % Q.length = ((r + d) % Q.length + 2) % Q.length := by
    clear * -
    intro r
    rw [Nat.mod_add_mod, Nat.mod_add_mod, show r + 2 + d = r + d + 2 from by omega]

  have hModShiftInj : ∀ {r₁ r₂ : ℕ}, r₁ < Q.length → r₂ < Q.length →
      (r₁ + d) % Q.length = (r₂ + d) % Q.length → r₁ = r₂ := by
    clear * - hd_lt_M
    intro r₁ r₂ hr₁ hr₂ hEq
    by_cases h1 : r₁ + d < Q.length <;> by_cases h2 : r₂ + d < Q.length
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hEq; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (Nat.le_of_not_lt h2),
        Nat.mod_eq_of_lt (by omega)] at hEq; omega
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h1), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt h2] at hEq; omega
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h1), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (Nat.le_of_not_lt h2), Nat.mod_eq_of_lt (by omega)] at hEq; omega

  have hSimpRd : IsSimplePoly2D R_d := by
    clear * - h0M hd2 hdM hSimpQ hGetEq hRdLen hRdGet hModShift1 hModShift2 hModShiftInj
    refine ⟨by rw [hRdLen]; omega, ?_, ?_, ?_⟩
    · rintro ⟨iv, hiv⟩
      dsimp only
      rw [hRdGet, hRdGet,
        hGetEq Q (((iv + 1) % R_d.length + d) % Q.length) (((iv + d) % Q.length + 1) % Q.length)
          _ (Nat.mod_lt _ h0M) (by rw [hRdLen, hModShift1 iv])]
      exact hSimpQ.2.1 ⟨(iv + d) % Q.length, Nat.mod_lt _ h0M⟩
    · rintro ⟨iv, hiv⟩ p hp
      dsimp only at hp ⊢
      rw [hRdGet, hRdGet, hRdGet,
        hGetEq Q (((iv + 1) % R_d.length + d) % Q.length) (((iv + d) % Q.length + 1) % Q.length)
          _ (Nat.mod_lt _ h0M) (by rw [hRdLen, hModShift1 iv]),
        hGetEq Q (((iv + 2) % R_d.length + d) % Q.length) (((iv + d) % Q.length + 2) % Q.length)
          _ (Nat.mod_lt _ h0M) (by rw [hRdLen, hModShift2 iv])] at hp
      rw [hRdGet,
        hGetEq Q (((iv + 1) % R_d.length + d) % Q.length) (((iv + d) % Q.length + 1) % Q.length)
          _ (Nat.mod_lt _ h0M) (by rw [hRdLen, hModShift1 iv])]
      exact hSimpQ.2.2.1 ⟨(iv + d) % Q.length, Nat.mod_lt _ h0M⟩ hp
    · rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij hij1 hji1
      dsimp only at hij hij1 hji1 ⊢
      rw [hRdLen] at hij1 hji1
      have hiM : iv < Q.length := hRdLen ▸ hiv
      have hjM : jv < Q.length := hRdLen ▸ hjv
      rw [Set.disjoint_left]
      intro p hpi hpj
      rw [hRdGet, hRdGet,
        hGetEq Q (((iv + 1) % R_d.length + d) % Q.length) (((iv + d) % Q.length + 1) % Q.length)
          _ (Nat.mod_lt _ h0M) (by rw [hRdLen, hModShift1 iv])] at hpi
      rw [hRdGet, hRdGet,
        hGetEq Q (((jv + 1) % R_d.length + d) % Q.length) (((jv + d) % Q.length + 1) % Q.length)
          _ (Nat.mod_lt _ h0M) (by rw [hRdLen, hModShift1 jv])] at hpj
      refine Set.disjoint_left.mp
        (hSimpQ.2.2.2 ⟨(iv + d) % Q.length, Nat.mod_lt _ h0M⟩
          ⟨(jv + d) % Q.length, Nat.mod_lt _ h0M⟩ ?_ ?_ ?_) hpi hpj
      · intro hEq; exact hij (hModShiftInj hiM hjM hEq)
      · intro hEq; rw [← hModShift1 iv] at hEq
        exact hij1 (hModShiftInj (Nat.mod_lt _ h0M) hjM hEq)
      · intro hEq; rw [← hModShift1 jv] at hEq
        exact hji1 (hModShiftInj (Nat.mod_lt _ h0M) hiM hEq)

  have hRdTake : R_d.take (Q.length - d + 1) = Q.drop d ++ Q.take 1 := by
    clear * - hd2 hdM hRd_def
    rw [hRd_def, List.take_append, List.length_drop,
      List.take_of_length_le (by rw [List.length_drop]; omega),
      show Q.length - d + 1 - (Q.length - d) = 1 from by omega,
      List.take_take, Nat.min_eq_left (by omega)]

  
  have hQuadLen : ∀ (B : List (ℝ × ℝ)) (a₀ a₁ a₂ a₃ : ℝ × ℝ) (L : List (ℝ × ℝ)) (k : ℕ),
      B = [a₀, a₁, a₂, a₃] ++ (L.take (k + 1)).reverse →
      k < L.length → B.length = k + 5 := by
    clear * -
    intro B a₀ a₁ a₂ a₃ L k hB hkL
    rw [hB]
    simp only [List.length_append, List.length_cons, List.length_nil,
      List.length_reverse, List.length_take]
    omega

  have hQuadMem : ∀ (B : List (ℝ × ℝ)) (a₀ a₁ a₂ a₃ : ℝ × ℝ) (L : List (ℝ × ℝ)) (k : ℕ),
      B = [a₀, a₁, a₂, a₃] ++ (L.take (k + 1)).reverse →
      ∀ v ∈ B, v = a₀ ∨ v = a₁ ∨ v = a₂ ∨ v = a₃ ∨ v ∈ L := by
    clear * -
    intro B a₀ a₁ a₂ a₃ L k hB v hv
    rw [hB] at hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hv
    rcases hv with (rfl | rfl | rfl | rfl) | hv_take
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_of_mem_take hv_take))))

  have hQuadGet : ∀ (B : List (ℝ × ℝ)) (a₀ a₁ a₂ a₃ : ℝ × ℝ) (L : List (ℝ × ℝ)) (k : ℕ)
      (hB : B = [a₀, a₁, a₂, a₃] ++ (L.take (k + 1)).reverse) (hkL : k < L.length),
      (∀ h0 : 0 < B.length, B[0]'h0 = a₀) ∧
      (∀ h1 : 1 < B.length, B[1]'h1 = a₁) ∧
      (∀ h2 : 2 < B.length, B[2]'h2 = a₂) ∧
      (∀ h3 : 3 < B.length, B[3]'h3 = a₃) ∧
      (∀ (r : ℕ) (hr4 : 4 ≤ r) (hr : r < B.length),
        B[r]'hr = L[k + 4 - r]'(by have := hQuadLen B a₀ a₁ a₂ a₃ L k hB hkL; omega)) := by
    clear * - hGetEq hQuadLen
    rintro B a₀ a₁ a₂ a₃ L k rfl hkL
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h0; rw [List.getElem_append_left (by simp)]; rfl
    · intro h1; rw [List.getElem_append_left (by simp)]; rfl
    · intro h2; rw [List.getElem_append_left (by simp)]; rfl
    · intro h3; rw [List.getElem_append_left (by simp)]; rfl
    · intro r hr4 hr
      have hr_k5 : r < k + 5 := by
        simp only [List.length_append, List.length_cons, List.length_nil,
          List.length_reverse, List.length_take] at hr; omega
      rw [List.getElem_append_right (by simp [hr4]), List.getElem_reverse, List.getElem_take]
      refine hGetEq L ((L.take (k + 1)).length - 1 - (r - [a₀, a₁, a₂, a₃].length)) (k + 4 - r) _ _ ?_
      simp only [List.length_cons, List.length_nil, List.length_take]
      omega

  have hQuadEdge : ∀ (B : List (ℝ × ℝ)) (a₀ a₁ a₂ a₃ : ℝ × ℝ) (L : List (ℝ × ℝ)) (k : ℕ)
      (hB : B = [a₀, a₁, a₂, a₃] ++ (L.take (k + 1)).reverse)
      (_hk1 : 1 ≤ k) (hkL : k < L.length) (h0L : 0 < L.length)
      (r : ℕ) (hr : r < B.length),
      (r = 0 → B[r]'hr = a₀ ∧
        B[(r + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) = a₁) ∧
      (r = 1 → B[r]'hr = a₁ ∧
        B[(r + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) = a₂) ∧
      (r = 2 → B[r]'hr = a₂ ∧
        B[(r + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) = a₃) ∧
      (r = 3 → B[r]'hr = a₃ ∧
        B[(r + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) = L[k]'hkL) ∧
      (∀ (_hr4 : 4 ≤ r) (_hr_lt : r < k + 4),
        B[r]'hr = L[k + 4 - r]'(by omega) ∧
        B[(r + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) = L[k + 3 - r]'(by omega)) ∧
      (r = k + 4 → B[r]'hr = L[0]'h0L ∧
        B[(r + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) = a₀) := by
    clear * - hGetEq hQuadLen hQuadGet
    intro B a₀ a₁ a₂ a₃ L k hB hk1 hkL h0L r hr
    have hBLen : B.length = k + 5 := hQuadLen B a₀ a₁ a₂ a₃ L k hB hkL
    obtain ⟨hG0, hG1, hG2, hG3, hG4⟩ := hQuadGet B a₀ a₁ a₂ a₃ L k hB hkL
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      exact ⟨hG0 hr, by rw [hGetEq B ((0 + 1) % B.length) 1 _ (by omega) (Nat.mod_eq_of_lt (by omega)), hG1]⟩
    · rintro rfl
      exact ⟨hG1 hr, by rw [hGetEq B ((1 + 1) % B.length) 2 _ (by omega) (Nat.mod_eq_of_lt (by omega)), hG2]⟩
    · rintro rfl
      exact ⟨hG2 hr, by rw [hGetEq B ((2 + 1) % B.length) 3 _ (by omega) (Nat.mod_eq_of_lt (by omega)), hG3]⟩
    · rintro rfl
      refine ⟨hG3 hr, ?_⟩
      rw [hGetEq B ((3 + 1) % B.length) 4 _ (by omega) (Nat.mod_eq_of_lt (by omega)),
        hG4 4 (by omega) (by omega)]
      exact hGetEq L (k + 4 - 4) k _ hkL (by omega)
    · intro hr4 hr_lt
      refine ⟨hG4 r hr4 hr, ?_⟩
      rw [hGetEq B ((r + 1) % B.length) (r + 1) _ (by omega) (Nat.mod_eq_of_lt (by omega)),
        hG4 (r + 1) (by omega) (by omega)]
      exact hGetEq L (k + 4 - (r + 1)) (k + 3 - r) _ (by omega) (by omega)
    · rintro rfl
      have hMod : (k + 4 + 1) % B.length = 0 := by
        rw [show k + 4 + 1 = B.length from by omega, Nat.mod_self]
      exact ⟨by rw [hG4 (k + 4) (by omega) hr]; exact hGetEq L (k + 4 - (k + 4)) 0 _ h0L (by omega),
        by rw [hGetEq B ((k + 4 + 1) % B.length) 0 _ (by omega) hMod, hG0]⟩

  have hBotSegProps : ∀ (B L : List (ℝ × ℝ)) (k : ℕ)
      (hB : B = [(-R₀, 0), (-R₀, -R₀), (R₀, -R₀), (R₀, 0)] ++ (L.take (k + 1)).reverse)
      (hk1 : 1 ≤ k) (hkL : k < L.length) (h0L : 0 < L.length)
      (_hBd : ∀ v ∈ L, |v.1| < R₀ / 2 ∧ |v.2| < R₀ / 2)
      (_hXBd : ∀ v ∈ L, (L[0]'h0L).1 ≤ v.1 ∧ v.1 ≤ (L[k]'hkL).1)
      (r : ℕ) (hr : r < B.length) (p : ℝ × ℝ),
      p ∈ segment ℝ (B[r]'hr) (B[(r + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))) →
      (r = 0 → p.1 = -R₀ ∧ -R₀ ≤ p.2 ∧ p.2 ≤ 0) ∧
      (r = 1 → p.2 = -R₀ ∧ -R₀ ≤ p.1 ∧ p.1 ≤ R₀) ∧
      (r = 2 → p.1 = R₀ ∧ -R₀ ≤ p.2 ∧ p.2 ≤ 0) ∧
      (r = 3 → (L[k]'hkL).1 ≤ p.1 ∧ p.1 ≤ R₀ ∧ |p.2| < R₀ / 2 ∧
        (p.1 ≤ (L[k]'hkL).1 → p = L[k]'hkL) ∧ (R₀ ≤ p.1 → p = (R₀, 0))) ∧
      (∀ (_hr4 : 4 ≤ r) (_hr_lt : r < k + 4),
        |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 ∧ (L[0]'h0L).1 ≤ p.1 ∧ p.1 ≤ (L[k]'hkL).1 ∧
        p ∈ segment ℝ (L[k + 3 - r]'(by omega)) (L[k + 4 - r]'(by omega))) ∧
      (r = k + 4 → -R₀ ≤ p.1 ∧ p.1 ≤ (L[0]'h0L).1 ∧ |p.2| < R₀ / 2 ∧
        ((L[0]'h0L).1 ≤ p.1 → p = L[0]'h0L) ∧ (p.1 ≤ -R₀ → p = (-R₀, 0))) := by
    clear * - hR₀_pos hSegMem hCvxLo hCvxHi hCvxAbsLt hCvxEqRight hCvxEqLeft hPolySegEnv hQuadEdge
    intro B L k hB hk1 hkL h0L hBd hXBd r hr p hp
    have hE := hQuadEdge B (-R₀, 0) (-R₀, -R₀) (R₀, -R₀) (R₀, 0) L k hB hk1 hkL h0L r hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hr0; obtain ⟨hc, hn⟩ := hE.1 hr0; rw [hc, hn, hSegMem] at hp
      obtain ⟨θ, hθ0, hθ1, rfl⟩ := hp
      exact ⟨by dsimp; ring, hCvxLo hθ0 hθ1 (by dsimp; linarith) le_rfl,
        hCvxHi hθ0 hθ1 le_rfl (by dsimp; linarith)⟩
    · intro hr1; obtain ⟨hc, hn⟩ := hE.2.1 hr1; rw [hc, hn, hSegMem] at hp
      obtain ⟨θ, hθ0, hθ1, rfl⟩ := hp
      exact ⟨by dsimp; ring, hCvxLo hθ0 hθ1 le_rfl (by dsimp; linarith),
        hCvxHi hθ0 hθ1 (by dsimp; linarith) le_rfl⟩
    · intro hr2; obtain ⟨hc, hn⟩ := hE.2.2.1 hr2; rw [hc, hn, hSegMem] at hp
      obtain ⟨θ, hθ0, hθ1, rfl⟩ := hp
      exact ⟨by dsimp; ring, hCvxLo hθ0 hθ1 le_rfl (by dsimp; linarith),
        hCvxHi hθ0 hθ1 (by dsimp; linarith) le_rfl⟩
    · intro hr3; obtain ⟨hc, hn⟩ := hE.2.2.2.1 hr3; rw [hc, hn, hSegMem] at hp
      obtain ⟨θ, hθ0, hθ1, rfl⟩ := hp
      have hk_bd := hBd (L[k]'hkL) (List.getElem_mem _)
      have hk_lt_R0 : (L[k]'hkL).1 < R₀ := by linarith [(abs_lt.mp hk_bd.1).2]
      have h0_abs : |(0 : ℝ)| < R₀ / 2 := by rw [abs_zero]; linarith
      refine ⟨hCvxLo hθ0 hθ1 (le_of_lt hk_lt_R0) le_rfl,
        hCvxHi hθ0 hθ1 le_rfl (le_of_lt hk_lt_R0),
        hCvxAbsLt hθ0 hθ1 h0_abs hk_bd.2, ?_, ?_⟩
      · intro hle
        have hθ1_eq : 1 - θ = 0 :=
          hCvxEqLeft (show 0 ≤ 1 - θ from by linarith) (by linarith) hk_lt_R0
            (by dsimp at hle; linarith)
        have hθ_eq : θ = 1 := by linarith
        subst hθ_eq; ext <;> simp
      · intro hge
        have hθ1_eq : 1 - θ = 1 :=
          hCvxEqRight (show 0 ≤ 1 - θ from by linarith) (by linarith) hk_lt_R0
            (by dsimp at hge; linarith)
        have hθ_eq : θ = 0 := by linarith
        subst hθ_eq; ext <;> simp
    · intro hr4 hr_lt; obtain ⟨hc, hn⟩ := hE.2.2.2.2.1 hr4 hr_lt; rw [hc, hn] at hp
      have hp_symm : p ∈ segment ℝ (L[k + 3 - r]'(by omega)) (L[k + 4 - r]'(by omega)) := by
        rwa [segment_symm]
      have hEnv := hPolySegEnv L (L[0]'h0L).1 (L[k]'hkL).1 hBd hXBd _ _
        (List.getElem_mem _) (List.getElem_mem _) p hp_symm
      exact ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2, hp_symm⟩
    · intro hrk4; obtain ⟨hc, hn⟩ := hE.2.2.2.2.2 hrk4; rw [hc, hn, hSegMem] at hp
      obtain ⟨θ, hθ0, hθ1, rfl⟩ := hp
      have h0_bd := hBd (L[0]'h0L) (List.getElem_mem _)
      have h0_gt : -R₀ < (L[0]'h0L).1 := by linarith [(abs_lt.mp h0_bd.1).1]
      have h0_abs : |(0 : ℝ)| < R₀ / 2 := by rw [abs_zero]; linarith
      refine ⟨hCvxLo hθ0 hθ1 (le_of_lt h0_gt) le_rfl,
        hCvxHi hθ0 hθ1 le_rfl (le_of_lt h0_gt),
        hCvxAbsLt hθ0 hθ1 h0_bd.2 h0_abs, ?_, ?_⟩
      · intro hge
        have hθ1_eq : 1 - θ = 1 :=
          hCvxEqRight (show 0 ≤ 1 - θ from by linarith) (by linarith) h0_gt
            (by dsimp at hge; linarith)
        have hθ_eq : θ = 0 := by linarith
        subst hθ_eq; ext <;> simp
      · intro hle
        have hθ1_eq : 1 - θ = 0 :=
          hCvxEqLeft (show 0 ≤ 1 - θ from by linarith) (by linarith) h0_gt
            (by dsimp at hle; linarith)
        have hθ_eq : θ = 1 := by linarith
        subst hθ_eq; ext <;> simp

  have hBotSimple : ∀ (L : List (ℝ × ℝ)) (k : ℕ)
      (hk1 : 1 ≤ k) (hkL : k < L.length) (h0L : 0 < L.length),
      IsSimplePoly2D L →
      (∀ v ∈ L, |v.1| < R₀ / 2 ∧ |v.2| < R₀ / 2) →
      (L[0]'h0L).1 < (L[k]'hkL).1 →
      (∀ v ∈ L, (L[0]'h0L).1 ≤ v.1 ∧ v.1 ≤ (L[k]'hkL).1) →
      IsSimplePoly2D (mkBridgeBot2D R₀ L k) := by
    clear * - hR₀_pos hGetEq hVertEdgeFaith hQuadLen hQuadGet hQuadEdge hBotSegProps
    intro L k hk1 hkL h0L hSimpL hBd hSpread hXBd
    obtain ⟨B, hB_eq⟩ : ∃ B, B = mkBridgeBot2D R₀ L k := ⟨_, rfl⟩
    rw [← hB_eq]
    have hB : B = [(-R₀, 0), (-R₀, -R₀), (R₀, -R₀), (R₀, 0)] ++ (L.take (k + 1)).reverse := hB_eq
    have hBLen : B.length = k + 5 := hQuadLen B (-R₀, 0) (-R₀, -R₀) (R₀, -R₀) (R₀, 0) L k hB hkL
    obtain ⟨hG0, hG1, hG2, hG3, hG4⟩ := hQuadGet B (-R₀, 0) (-R₀, -R₀) (R₀, -R₀) (R₀, 0) L k hB hkL
    have hDisjLt : ∀ (r s : ℕ) (hr : r < B.length) (hs : s < B.length),
        r + 2 ≤ s → ¬ (r = 0 ∧ s = k + 4) →
        Disjoint
          (segment ℝ (B[r]'hr) (B[(r + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))))
          (segment ℝ (B[s]'hs) (B[(s + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hs)))) := by
      intro r s hr hs hrs hNotWrap
      rw [Set.disjoint_left]
      intro p hpr hps
      have hPr := hBotSegProps B L k hB hk1 hkL h0L hBd hXBd r hr p hpr
      have hPs := hBotSegProps B L k hB hk1 hkL h0L hBd hXBd s hs p hps
      rcases r with _ | _ | _ | _ | r4
      · have hp1 : p.1 = -R₀ := (hPr.1 rfl).1
        by_cases hs2 : s = 2
        · linarith [(hPs.2.2.1 hs2).1]
        · by_cases hs3 : s = 3
          · have hk_bd := (abs_lt.mp (hBd (L[k]'hkL) (List.getElem_mem _)).1).1
            linarith [(hPs.2.2.2.1 hs3).1]
          · linarith [(abs_lt.mp (hPs.2.2.2.2.1 (by omega) (by omega)).1).1]
      · have hp2 : p.2 = -R₀ := (hPr.2.1 rfl).1
        by_cases hs3 : s = 3
        · linarith [(abs_lt.mp (hPs.2.2.2.1 hs3).2.2.1).1]
        · by_cases hsk4 : s = k + 4
          · linarith [(abs_lt.mp (hPs.2.2.2.2.2 hsk4).2.2.1).1]
          · linarith [(abs_lt.mp (hPs.2.2.2.2.1 (by omega) (by omega)).2.1).1]
      · have hp1 : p.1 = R₀ := (hPr.2.2.1 rfl).1
        by_cases hsk4 : s = k + 4
        · have h0_bd := (abs_lt.mp (hBd (L[0]'h0L) (List.getElem_mem _)).1).2
          linarith [(hPs.2.2.2.2.2 hsk4).2.1]
        · linarith [(abs_lt.mp (hPs.2.2.2.2.1 (by omega) (by omega)).1).2]
      · by_cases hsk4 : s = k + 4
        · linarith [(hPr.2.2.2.1 rfl).1, (hPs.2.2.2.2.2 hsk4).2.1]
        · have hs_ge4 : 4 ≤ s := by clear hPr hPs; omega
          have hs_lt : s < k + 4 := by clear hPr hPs; omega
          have hs_in := hPs.2.2.2.2.1 hs_ge4 hs_lt
          have hp_eq : p = L[k]'hkL := (hPr.2.2.2.1 rfl).2.2.2.1 hs_in.2.2.2.1
          have hs_seg := hs_in.2.2.2.2
          clear hPr hPs hs_in
          have hMod : (k + 3 - s + 1) % L.length = k + 4 - s := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hSegL : L[k]'hkL ∈ segment ℝ (L[k + 3 - s]'(by omega))
              (L[(k + 3 - s + 1) % L.length]'(Nat.mod_lt _ h0L)) := by
            rw [hGetEq L ((k + 3 - s + 1) % L.length) (k + 4 - s) _ (by omega) hMod, ← hp_eq]
            exact hs_seg
          have hFaith := hVertEdgeFaith L hSimpL ⟨k, hkL⟩ ⟨k + 3 - s, by omega⟩ hSegL
          dsimp only at hFaith
          rcases hFaith with hEq1 | hEq2
          · omega
          · rw [hMod] at hEq2; omega
      · have hr_ge4 : 4 ≤ r4 + 4 := by clear hPr hPs; omega
        have hr_lt : r4 + 4 < k + 4 := by clear hPr hPs; omega
        have hr_in := hPr.2.2.2.2.1 hr_ge4 hr_lt
        by_cases hsk4 : s = k + 4
        · have hp_eq : p = L[0]'h0L := (hPs.2.2.2.2.2 hsk4).2.2.2.1 hr_in.2.2.1
          have hr_seg := hr_in.2.2.2.2
          clear hPr hPs hr_in
          have hMod : (k + 3 - (r4 + 4) + 1) % L.length = k + 4 - (r4 + 4) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hSegL : L[0]'h0L ∈ segment ℝ (L[k + 3 - (r4 + 4)]'(by omega))
              (L[(k + 3 - (r4 + 4) + 1) % L.length]'(Nat.mod_lt _ h0L)) := by
            rw [hGetEq L ((k + 3 - (r4 + 4) + 1) % L.length) (k + 4 - (r4 + 4)) _ (by omega) hMod,
              ← hp_eq]
            exact hr_seg
          have hFaith := hVertEdgeFaith L hSimpL ⟨0, h0L⟩ ⟨k + 3 - (r4 + 4), by omega⟩ hSegL
          dsimp only at hFaith
          rcases hFaith with hEq1 | hEq2
          · omega
          · rw [hMod] at hEq2; omega
        · have hs_ge4 : 4 ≤ s := by clear hPr hPs hr_in; omega
          have hs_lt : s < k + 4 := by clear hPr hPs hr_in; omega
          have hr_seg := hr_in.2.2.2.2
          have hs_seg := (hPs.2.2.2.2.1 hs_ge4 hs_lt).2.2.2.2
          clear hPr hPs hr_in
          have hModR : (k + 3 - (r4 + 4) + 1) % L.length = k + 4 - (r4 + 4) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hModS : (k + 3 - s + 1) % L.length = k + 4 - s := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hDisjL := hSimpL.2.2.2 ⟨k + 3 - (r4 + 4), by omega⟩ ⟨k + 3 - s, by omega⟩
            (by dsimp; omega)
            (by dsimp; rw [hModR]; omega)
            (by dsimp; rw [hModS]; omega)
          have hr_seg' : p ∈ segment ℝ (L[k + 3 - (r4 + 4)]'(by omega))
              (L[(k + 3 - (r4 + 4) + 1) % L.length]'(Nat.mod_lt _ h0L)) := by
            rwa [hGetEq L (k + 4 - (r4 + 4)) ((k + 3 - (r4 + 4) + 1) % L.length) _
              (Nat.mod_lt _ h0L) hModR.symm] at hr_seg
          have hs_seg' : p ∈ segment ℝ (L[k + 3 - s]'(by omega))
              (L[(k + 3 - s + 1) % L.length]'(Nat.mod_lt _ h0L)) := by
            rwa [hGetEq L (k + 4 - s) ((k + 3 - s + 1) % L.length) _
              (Nat.mod_lt _ h0L) hModS.symm] at hs_seg
          exact Set.disjoint_left.mp hDisjL hr_seg' hs_seg'
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rintro ⟨iv, hiv⟩
      dsimp only
      have hE := hQuadEdge B (-R₀, 0) (-R₀, -R₀) (R₀, -R₀) (R₀, 0) L k hB hk1 hkL h0L iv hiv
      rcases iv with _ | _ | _ | _ | i4
      · rw [(hE.1 rfl).1, (hE.1 rfl).2]; intro h; have := congrArg Prod.snd h; dsimp at this; linarith
      · rw [(hE.2.1 rfl).1, (hE.2.1 rfl).2]; intro h; have := congrArg Prod.fst h; dsimp at this; linarith
      · rw [(hE.2.2.1 rfl).1, (hE.2.2.1 rfl).2]; intro h; have := congrArg Prod.snd h; dsimp at this; linarith
      · rw [(hE.2.2.2.1 rfl).1, (hE.2.2.2.1 rfl).2]; intro h
        have := congrArg Prod.fst h; dsimp at this
        linarith [(abs_lt.mp (hBd (L[k]'hkL) (List.getElem_mem _)).1).2]
      · by_cases hi_lt : i4 + 4 < k + 4
        · obtain ⟨hc, hn⟩ := hE.2.2.2.2.1 (by omega) hi_lt
          rw [hc, hn]; intro hEq
          apply hSimpL.2.1 ⟨k + 3 - (i4 + 4), by omega⟩
          dsimp only
          rw [hGetEq L ((k + 3 - (i4 + 4) + 1) % L.length) (k + 4 - (i4 + 4)) _ (by omega)
            (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
          exact hEq.symm
        · have hrk4 : i4 + 4 = k + 4 := by omega
          rw [(hE.2.2.2.2.2 hrk4).1, (hE.2.2.2.2.2 hrk4).2]; intro h
          have := congrArg Prod.fst h; dsimp at this
          linarith [(abs_lt.mp (hBd (L[0]'h0L) (List.getElem_mem _)).1).1]
    · rintro ⟨iv, hiv⟩ p hp
      dsimp only at hp ⊢
      have h0B : 0 < B.length := by omega
      have hSegAt : ∀ (r' : ℕ) (hr' : r' < B.length),
          (iv + 1) % B.length = r' →
          p ∈ segment ℝ (B[r']'hr') (B[(r' + 1) % B.length]'(Nat.mod_lt _ h0B)) := by
        intro r' hr' hr'_eq
        have hMod2 : (r' + 1) % B.length = (iv + 2) % B.length := by
          rw [← hr'_eq, Nat.mod_add_mod]
        rw [hGetEq B r' ((iv + 1) % B.length) hr' (Nat.mod_lt _ h0B) hr'_eq.symm,
          hGetEq B ((r' + 1) % B.length) ((iv + 2) % B.length)
            (Nat.mod_lt _ h0B) (Nat.mod_lt _ h0B) hMod2]
        exact hp.2
      have hP1 := hBotSegProps B L k hB hk1 hkL h0L hBd hXBd iv hiv p hp.1
      change p = B[(iv + 1) % B.length]'(Nat.mod_lt _ h0B)
      rcases iv with _ | _ | _ | _ | i4
      · have hr'1 : (0 + 1) % B.length = 1 := Nat.mod_eq_of_lt (by omega)
        have hP2 := hBotSegProps B L k hB hk1 hkL h0L hBd hXBd 1 (by omega) p (hSegAt 1 (by omega) hr'1)
        rw [hGetEq B ((0 + 1) % B.length) 1 _ (by omega) hr'1, hG1]
        exact Prod.ext (hP1.1 rfl).1 (hP2.2.1 rfl).1
      · have hr'2 : (1 + 1) % B.length = 2 := Nat.mod_eq_of_lt (by omega)
        have hP2 := hBotSegProps B L k hB hk1 hkL h0L hBd hXBd 2 (by omega) p (hSegAt 2 (by omega) hr'2)
        rw [hGetEq B ((1 + 1) % B.length) 2 _ (by omega) hr'2, hG2]
        exact Prod.ext (hP2.2.2.1 rfl).1 (hP1.2.1 rfl).1
      · have hr'3 : (2 + 1) % B.length = 3 := Nat.mod_eq_of_lt (by omega)
        have hP2 := hBotSegProps B L k hB hk1 hkL h0L hBd hXBd 3 (by omega) p (hSegAt 3 (by omega) hr'3)
        rw [hGetEq B ((2 + 1) % B.length) 3 _ (by omega) hr'3, hG3]
        exact (hP2.2.2.2.1 rfl).2.2.2.2 (le_of_eq (hP1.2.2.1 rfl).1.symm)
      · have hr'4 : (3 + 1) % B.length = 4 := Nat.mod_eq_of_lt (by omega)
        have hP2 := hBotSegProps B L k hB hk1 hkL h0L hBd hXBd 4 (by omega) p (hSegAt 4 (by omega) hr'4)
        have hp_eq : p = L[k]'hkL :=
          (hP1.2.2.2.1 rfl).2.2.2.1 (hP2.2.2.2.2.1 (by omega) (by omega)).2.2.2.1
        rw [hp_eq, hGetEq B ((3 + 1) % B.length) 4 _ (by omega) hr'4, hG4 4 (by omega) (by omega)]
        exact hGetEq L k (k + 4 - 4) hkL (by omega) (by omega)
      · by_cases hi_lt : i4 + 4 < k + 3
        · have hr'_eq : (i4 + 1 + 1 + 1 + 1 + 1) % B.length = i4 + 5 := Nat.mod_eq_of_lt (by omega)
          have hP2 := hBotSegProps B L k hB hk1 hkL h0L hBd hXBd (i4 + 5) (by omega) p
            (hSegAt (i4 + 5) (by omega) hr'_eq)
          have hs1 := (hP2.2.2.2.2.1 (by omega) (by omega)).2.2.2.2
          have hs2 := (hP1.2.2.2.2.1 (by omega) (by omega)).2.2.2.2
          clear hP1 hP2
          have hm1 : (k + 2 - (i4 + 4) + 1) % L.length = k + 3 - (i4 + 4) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hm2 : (k + 2 - (i4 + 4) + 2) % L.length = k + 4 - (i4 + 4) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hSeg1 : p ∈ segment ℝ (L[k + 2 - (i4 + 4)]'(by omega))
              (L[(k + 2 - (i4 + 4) + 1) % L.length]'(Nat.mod_lt _ h0L)) := by
            rwa [hGetEq L (k + 3 - (i4 + 5)) (k + 2 - (i4 + 4)) _ (by omega) (by omega),
              hGetEq L (k + 4 - (i4 + 5)) ((k + 2 - (i4 + 4) + 1) % L.length) _
                (Nat.mod_lt _ h0L) (by rw [hm1]; omega)] at hs1
          have hSeg2 : p ∈ segment ℝ (L[(k + 2 - (i4 + 4) + 1) % L.length]'(Nat.mod_lt _ h0L))
              (L[(k + 2 - (i4 + 4) + 2) % L.length]'(Nat.mod_lt _ h0L)) := by
            rwa [hGetEq L (k + 3 - (i4 + 4)) ((k + 2 - (i4 + 4) + 1) % L.length) _
                (Nat.mod_lt _ h0L) hm1.symm,
              hGetEq L (k + 4 - (i4 + 4)) ((k + 2 - (i4 + 4) + 2) % L.length) _
                (Nat.mod_lt _ h0L) hm2.symm] at hs2
          have hp_eq : p = L[(k + 2 - (i4 + 4) + 1) % L.length]'(Nat.mod_lt _ h0L) :=
            hSimpL.2.2.1 ⟨k + 2 - (i4 + 4), by omega⟩ ⟨hSeg1, hSeg2⟩
          rw [hp_eq, hGetEq B ((i4 + 1 + 1 + 1 + 1 + 1) % B.length) (i4 + 5) _ (by omega) hr'_eq,
            hG4 (i4 + 5) (by omega) (by omega)]
          exact hGetEq L ((k + 2 - (i4 + 4) + 1) % L.length) (k + 4 - (i4 + 5))
            (Nat.mod_lt _ h0L) (by omega) (by rw [hm1]; omega)
        · by_cases hik3 : i4 + 4 = k + 3
          · have hr'_eq : (i4 + 1 + 1 + 1 + 1 + 1) % B.length = k + 4 := by
              rw [show i4 + 1 + 1 + 1 + 1 + 1 = k + 4 from by omega, Nat.mod_eq_of_lt (by omega)]
            have hP2 := hBotSegProps B L k hB hk1 hkL h0L hBd hXBd (k + 4) (by omega) p
              (hSegAt (k + 4) (by omega) hr'_eq)
            have hp_eq : p = L[0]'h0L :=
              (hP2.2.2.2.2.2 rfl).2.2.2.1 (hP1.2.2.2.2.1 (by omega) (by omega)).2.2.1
            clear hP1 hP2
            rw [hp_eq, hGetEq B ((i4 + 1 + 1 + 1 + 1 + 1) % B.length) (k + 4) _ (by omega) hr'_eq,
              hG4 (k + 4) (by omega) (by omega)]
            exact hGetEq L 0 (k + 4 - (k + 4)) h0L (by omega) (by omega)
          · have hik4 : i4 + 1 + 1 + 1 + 1 = k + 4 := by omega
            have hr'_eq : (i4 + 1 + 1 + 1 + 1 + 1) % B.length = 0 := by
              rw [show i4 + 1 + 1 + 1 + 1 + 1 = B.length from by omega, Nat.mod_self]
            have hP2 := hBotSegProps B L k hB hk1 hkL h0L hBd hXBd 0 (by omega) p
              (hSegAt 0 (by omega) hr'_eq)
            rw [hGetEq B ((i4 + 1 + 1 + 1 + 1 + 1) % B.length) 0 _ (by omega) hr'_eq, hG0]
            exact (hP1.2.2.2.2.2 hik4).2.2.2.2 (le_of_eq (hP2.1 rfl).1)
    · rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij hij1 hji1
      dsimp only at hij hij1 hji1 ⊢
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hModI : (iv + 1) % B.length = iv + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hModI] at hij1
        refine hDisjLt iv jv hiv hjv (by omega) ?_
        rintro ⟨hi0, hjk4⟩
        apply hji1
        rw [hjk4, hi0, show k + 4 + 1 = B.length from by omega, Nat.mod_self]
      · have hModJ : (jv + 1) % B.length = jv + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hModJ] at hji1
        refine (hDisjLt jv iv hjv hiv (by omega) ?_).symm
        rintro ⟨hj0, hik4⟩
        apply hij1
        rw [hik4, hj0, show k + 4 + 1 = B.length from by omega, Nat.mod_self]

  obtain ⟨P_bot, hPbot_def⟩ : ∃ P_bot, P_bot = mkBridgeBot2D R₀ Q d := ⟨_, rfl⟩
  obtain ⟨P_top, hPtop_def⟩ : ∃ P_top, P_top = mkBridgeTop2D R₀ Q d := ⟨_, rfl⟩

  have hBotQuad : P_bot = [(-R₀, 0), (-R₀, -R₀), (R₀, -R₀), (R₀, 0)] ++ (Q.take (d + 1)).reverse :=
    hPbot_def
  have hTopQuad : P_top = [(R₀, 0), (R₀, R₀), (-R₀, R₀), (-R₀, 0)] ++
      (R_d.take (Q.length - d + 1)).reverse := by
    rw [hPtop_def, mkBridgeTop2D, hRdTake]

  have hSimpBot : IsSimplePoly2D P_bot := by
    clear * - hd2 h0M hd_lt_M hSimpQ hBoundQ hSpreadQ hXBoundQ hBotSimple hPbot_def
    rw [hPbot_def]
    exact hBotSimple Q d (by omega) hd_lt_M h0M hSimpQ hBoundQ hSpreadQ hXBoundQ

  have hSimpTop : IsSimplePoly2D P_top := by
    clear * - hd2 hdM h0M hd_lt_M hBoundQ hSpreadQ hXBoundQ hNegSimple hRdLen hRd0 hRdMd hRdMem hSimpRd hRdTake hBotSimple hPtop_def
    obtain ⟨Q', hQ'_def⟩ : ∃ Q' : List (ℝ × ℝ), Q' = R_d.map (fun p => -p) := ⟨_, rfl⟩
    have hQ'Len : Q'.length = Q.length := by rw [hQ'_def, List.length_map, hRdLen]
    have h0Q' : 0 < Q'.length := by omega
    have hkQ' : Q.length - d < Q'.length := by omega
    have hQ'0 : Q'[0]'h0Q' = -(Q[d]'hd_lt_M) := by
      subst hQ'_def; rw [List.getElem_map, hRd0]
    have hQ'k : Q'[Q.length - d]'hkQ' = -(Q[0]'h0M) := by
      subst hQ'_def; rw [List.getElem_map, hRdMd]
    have hBotQ' : IsSimplePoly2D (mkBridgeBot2D R₀ Q' (Q.length - d)) := by
      refine hBotSimple Q' (Q.length - d) (by omega) hkQ' h0Q'
        (by rw [hQ'_def]; exact hNegSimple R_d hSimpRd) ?_ ?_ ?_
      · intro v' hv'; rw [hQ'_def] at hv'
        rcases List.mem_map.mp hv' with ⟨v, hv, rfl⟩
        simpa only [Prod.fst_neg, Prod.snd_neg, abs_neg] using hBoundQ v (hRdMem v hv)
      · rw [hQ'0, hQ'k]; simp only [Prod.fst_neg]; linarith
      · intro v' hv'; rw [hQ'_def] at hv'
        rcases List.mem_map.mp hv' with ⟨v, hv, rfl⟩
        have hvX := hXBoundQ v (hRdMem v hv)
        rw [hQ'0, hQ'k]; simp only [Prod.fst_neg]
        exact ⟨by linarith [hvX.2], by linarith [hvX.1]⟩
    have hMapEq : (mkBridgeBot2D R₀ Q' (Q.length - d)).map (fun p => -p) = P_top := by
      have hId : (fun p : ℝ × ℝ => -p) ∘ (fun p : ℝ × ℝ => -p) = id := by
        funext p; exact neg_neg p
      rw [hPtop_def, hQ'_def]
      unfold mkBridgeBot2D mkBridgeTop2D
      rw [List.map_append, List.map_reverse, ← List.map_take, List.map_map, hId, List.map_id, hRdTake]
      simp only [List.map_cons, List.map_nil, Prod.neg_mk, neg_neg, neg_zero]
    rw [← hMapEq]
    exact hNegSimple _ hBotQ'

  
  have hBotLen : P_bot.length = d + 5 :=
    hQuadLen P_bot (-R₀, 0) (-R₀, -R₀) (R₀, -R₀) (R₀, 0) Q d hBotQuad hd_lt_M
  have hTopLen : P_top.length = Q.length - d + 5 :=
    hQuadLen P_top (R₀, 0) (R₀, R₀) (-R₀, R₀) (-R₀, 0) R_d (Q.length - d) hTopQuad
      (by rw [hRdLen]; omega)

  have hTopSegProps : ∀ (r : ℕ) (hr : r < P_top.length) (p : ℝ × ℝ),
      p ∈ segment ℝ (P_top[r]'hr) (P_top[(r + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))) →
      (r = 0 → p.1 = R₀ ∧ 0 ≤ p.2 ∧ p.2 ≤ R₀) ∧
      (r = 1 → p.2 = R₀ ∧ -R₀ ≤ p.1 ∧ p.1 ≤ R₀) ∧
      (r = 2 → p.1 = -R₀ ∧ 0 ≤ p.2 ∧ p.2 ≤ R₀) ∧
      (r = 3 → -R₀ ≤ p.1 ∧ p.1 ≤ (Q[0]'h0M).1 ∧ |p.2| < R₀ / 2 ∧
        ((Q[0]'h0M).1 ≤ p.1 → p = Q[0]'h0M) ∧
        p ∈ segment ℝ (-R₀, (0 : ℝ)) (Q[0]'h0M)) ∧
      (∀ (_hr4 : 4 ≤ r) (_hr_lt : r < Q.length - d + 4),
        |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 ∧ (Q[0]'h0M).1 ≤ p.1 ∧ p.1 ≤ (Q[d]'hd_lt_M).1 ∧
        p ∈ segment ℝ (Q[Q.length + 3 - r]'(by omega))
          (Q[(Q.length + 3 - r + 1) % Q.length]'(Nat.mod_lt _ h0M))) ∧
      (r = Q.length - d + 4 → (Q[d]'hd_lt_M).1 ≤ p.1 ∧ p.1 ≤ R₀ ∧ |p.2| < R₀ / 2 ∧
        (p.1 ≤ (Q[d]'hd_lt_M).1 → p = Q[d]'hd_lt_M) ∧
        p ∈ segment ℝ (Q[d]'hd_lt_M) (R₀, (0 : ℝ))) := by
    clear * - hR₀_pos hd2 hdM h0M hd_lt_M hBoundQ hXBoundQ hGetEq hSegMem hCvxLo hCvxHi hCvxAbsLt hCvxEqRight hCvxEqLeft hPolySegEnv hRdLen hRdGet hRd0 hRdMd hQuadEdge hTopQuad
    intro r hr p hp
    have hE := hQuadEdge P_top (R₀, 0) (R₀, R₀) (-R₀, R₀) (-R₀, 0) R_d (Q.length - d)
      hTopQuad (by omega) (by rw [hRdLen]; omega) (by rw [hRdLen]; exact h0M) r hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hr0; obtain ⟨hc, hn⟩ := hE.1 hr0; rw [hc, hn, hSegMem] at hp
      obtain ⟨θ, hθ0, hθ1, rfl⟩ := hp
      exact ⟨by dsimp; ring, hCvxLo hθ0 hθ1 le_rfl (by dsimp; linarith),
        hCvxHi hθ0 hθ1 (by dsimp; linarith) le_rfl⟩
    · intro hr1; obtain ⟨hc, hn⟩ := hE.2.1 hr1; rw [hc, hn, hSegMem] at hp
      obtain ⟨θ, hθ0, hθ1, rfl⟩ := hp
      exact ⟨by dsimp; ring, hCvxLo hθ0 hθ1 (by dsimp; linarith) le_rfl,
        hCvxHi hθ0 hθ1 le_rfl (by dsimp; linarith)⟩
    · intro hr2; obtain ⟨hc, hn⟩ := hE.2.2.1 hr2; rw [hc, hn, hSegMem] at hp
      obtain ⟨θ, hθ0, hθ1, rfl⟩ := hp
      exact ⟨by dsimp; ring, hCvxLo hθ0 hθ1 (by dsimp; linarith) le_rfl,
        hCvxHi hθ0 hθ1 le_rfl (by dsimp; linarith)⟩
    · intro hr3; obtain ⟨hc, hn⟩ := hE.2.2.2.1 hr3
      rw [hc, hn, hRdMd] at hp
      have hp_seg : p ∈ segment ℝ (-R₀, (0 : ℝ)) (Q[0]'h0M) := hp
      obtain ⟨θ, hθ0, hθ1, rfl⟩ := (hSegMem _ _ _).mp hp
      have h0_bd := hBoundQ (Q[0]'h0M) (List.getElem_mem _)
      have h0_gt : -R₀ < (Q[0]'h0M).1 := by linarith [(abs_lt.mp h0_bd.1).1]
      have h0_abs : |(0 : ℝ)| < R₀ / 2 := by rw [abs_zero]; linarith
      refine ⟨hCvxLo hθ0 hθ1 le_rfl (le_of_lt h0_gt),
        hCvxHi hθ0 hθ1 (le_of_lt h0_gt) le_rfl,
        hCvxAbsLt hθ0 hθ1 h0_abs h0_bd.2, ?_, hp_seg⟩
      intro hge
      have hθ_eq : θ = 1 :=
        hCvxEqRight hθ0 hθ1 h0_gt (by dsimp at hge; exact hge)
      subst hθ_eq; ext <;> simp
    · intro hr4 hr_lt; obtain ⟨hc, hn⟩ := hE.2.2.2.2.1 hr4 hr_lt
      clear hE
      rw [hc, hn, hRdGet, hRdGet, segment_symm] at hp
      have hIdx1 : (Q.length - d + 3 - r + d) % Q.length = Q.length + 3 - r := by
        rw [show Q.length - d + 3 - r + d = Q.length + 3 - r from by omega,
          Nat.mod_eq_of_lt (by omega)]
      have hIdx2 : (Q.length - d + 4 - r + d) % Q.length = (Q.length + 3 - r + 1) % Q.length := by
        congr 1; omega
      have hpQ : p ∈ segment ℝ (Q[Q.length + 3 - r]'(by omega))
          (Q[(Q.length + 3 - r + 1) % Q.length]'(Nat.mod_lt _ h0M)) := by
        rwa [hGetEq Q ((Q.length - d + 3 - r + d) % Q.length) (Q.length + 3 - r) _ (by omega) hIdx1,
          hGetEq Q ((Q.length - d + 4 - r + d) % Q.length) ((Q.length + 3 - r + 1) % Q.length) _
            (Nat.mod_lt _ h0M) hIdx2] at hp
      have hEnv := hPolySegEnv Q (Q[0]'h0M).1 (Q[d]'hd_lt_M).1 hBoundQ hXBoundQ _ _
        (List.getElem_mem _) (List.getElem_mem _) p hpQ
      exact ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2, hpQ⟩
    · intro hrk4; obtain ⟨hc, hn⟩ := hE.2.2.2.2.2 hrk4
      rw [hc, hn, hRd0] at hp
      have hp_seg : p ∈ segment ℝ (Q[d]'hd_lt_M) (R₀, (0 : ℝ)) := hp
      obtain ⟨θ, hθ0, hθ1, rfl⟩ := (hSegMem _ _ _).mp hp
      have hk_bd := hBoundQ (Q[d]'hd_lt_M) (List.getElem_mem _)
      have hk_lt : (Q[d]'hd_lt_M).1 < R₀ := by linarith [(abs_lt.mp hk_bd.1).2]
      have h0_abs : |(0 : ℝ)| < R₀ / 2 := by rw [abs_zero]; linarith
      refine ⟨hCvxLo hθ0 hθ1 le_rfl (le_of_lt hk_lt),
        hCvxHi hθ0 hθ1 (le_of_lt hk_lt) le_rfl,
        hCvxAbsLt hθ0 hθ1 hk_bd.2 h0_abs, ?_, hp_seg⟩
      intro hle
      have hθ_eq : θ = 0 :=
        hCvxEqLeft hθ0 hθ1 hk_lt (by dsimp at hle; exact hle)
      subst hθ_eq; ext <;> simp

  have hQEdgeEnv : ∀ p ∈ polyEdgeSet2D Q,
      |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 ∧ (Q[0]'h0M).1 ≤ p.1 ∧ p.1 ≤ (Q[d]'hd_lt_M).1 := by
    clear * - h0M hd_lt_M hBoundQ hXBoundQ hPolySegEnv
    intro p hp
    rcases Set.mem_iUnion.mp hp with ⟨i, hi_seg⟩
    exact hPolySegEnv Q (Q[0]'h0M).1 (Q[d]'hd_lt_M).1 hBoundQ hXBoundQ _ _
      (List.getElem_mem _) (List.getElem_mem _) p hi_seg

  have hInterQB : ∀ p ∈ polyEdgeSet2D Q ∩ polyEdgeSet2D P_bot,
      ∃ m : ℕ, m < d ∧ ∀ hm1 : m + 1 < Q.length,
        p ∈ segment ℝ (Q[m]'(Nat.lt_of_succ_lt hm1)) (Q[m + 1]'hm1) := by
    clear * - hR₀_pos hd2 hdM h0M hd_lt_M hBoundQ hXBoundQ hGetEq hBotSegProps hBotQuad hBotLen hQEdgeEnv
    rintro p ⟨hpQ, hpB⟩
    obtain ⟨hp1_abs, hp2_abs, hp_lo, hp_hi⟩ := hQEdgeEnv p hpQ
    rcases Set.mem_iUnion.mp hpB with ⟨⟨rv, hrv⟩, hr_seg⟩
    dsimp only at hr_seg
    have hrv_k5 : rv < d + 5 := hBotLen ▸ hrv
    have hPr := hBotSegProps P_bot Q d hBotQuad (by omega) hd_lt_M h0M hBoundQ hXBoundQ rv hrv p hr_seg
    rcases rv with _ | _ | _ | _ | r4
    · exfalso; linarith [(hPr.1 rfl).1, (abs_lt.mp hp1_abs).1]
    · exfalso; linarith [(hPr.2.1 rfl).1, (abs_lt.mp hp2_abs).1]
    · exfalso; linarith [(hPr.2.2.1 rfl).1, (abs_lt.mp hp1_abs).2]
    · have hp_eq : p = Q[d]'hd_lt_M := (hPr.2.2.2.1 rfl).2.2.2.1 hp_hi
      clear hPr
      refine ⟨d - 1, by omega, fun hm1 => ?_⟩
      rw [hp_eq, hGetEq Q d (d - 1 + 1) hd_lt_M hm1 (by omega)]
      exact right_mem_segment ℝ _ _
    · by_cases hr_in : r4 + 4 < d + 4
      · have hs := (hPr.2.2.2.2.1 (by clear hPr; omega) hr_in).2.2.2.2
        clear hPr
        refine ⟨d + 3 - (r4 + 4), by omega, fun hm1 => ?_⟩
        rwa [hGetEq Q (d + 4 - (r4 + 4)) (d + 3 - (r4 + 4) + 1) _ hm1 (by omega)] at hs
      · have hrk4 : r4 + 1 + 1 + 1 + 1 = d + 4 := by clear hPr; omega
        have hp_eq : p = Q[0]'h0M := (hPr.2.2.2.2.2 hrk4).2.2.2.1 hp_lo
        clear hPr
        refine ⟨0, by omega, fun hm1 => ?_⟩
        rw [hp_eq]
        exact left_mem_segment ℝ _ _

  have hInterQT : ∀ p ∈ polyEdgeSet2D Q ∩ polyEdgeSet2D P_top,
      ∃ m : ℕ, d ≤ m ∧ m < Q.length ∧ ∀ hm : m < Q.length,
        p ∈ segment ℝ (Q[m]'hm) (Q[(m + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm))) := by
    clear * - hR₀_pos hd2 hdM h0M hd_lt_M hGetEq hTopSegProps hTopLen hQEdgeEnv
    rintro p ⟨hpQ, hpT⟩
    obtain ⟨hp1_abs, hp2_abs, hp_lo, hp_hi⟩ := hQEdgeEnv p hpQ
    rcases Set.mem_iUnion.mp hpT with ⟨⟨rv, hrv⟩, hr_seg⟩
    dsimp only at hr_seg
    have hrv_k5 : rv < Q.length - d + 5 := hTopLen ▸ hrv
    have hPr := hTopSegProps rv hrv p hr_seg
    rcases rv with _ | _ | _ | _ | r4
    · exfalso; linarith [(hPr.1 rfl).1, (abs_lt.mp hp1_abs).2]
    · exfalso; linarith [(hPr.2.1 rfl).1, (abs_lt.mp hp2_abs).2]
    · exfalso; linarith [(hPr.2.2.1 rfl).1, (abs_lt.mp hp1_abs).1]
    · have hp_eq : p = Q[0]'h0M := (hPr.2.2.2.1 rfl).2.2.2.1 hp_lo
      clear hPr
      refine ⟨Q.length - 1, by omega, by omega, fun hm => ?_⟩
      have hMod : (Q.length - 1 + 1) % Q.length = 0 := by
        rw [show Q.length - 1 + 1 = Q.length from by omega, Nat.mod_self]
      rw [hp_eq, hGetEq Q 0 ((Q.length - 1 + 1) % Q.length) h0M
        (Nat.mod_lt _ (Nat.zero_lt_of_lt hm)) hMod.symm]
      exact right_mem_segment ℝ _ _
    · by_cases hr_in : r4 + 4 < Q.length - d + 4
      · have hs := (hPr.2.2.2.2.1 (by clear hPr; omega) hr_in).2.2.2.2
        clear hPr
        exact ⟨Q.length + 3 - (r4 + 4), by omega, by omega, fun _ => hs⟩
      · have hrk4 : r4 + 1 + 1 + 1 + 1 = Q.length - d + 4 := by clear hPr; omega
        have hp_eq : p = Q[d]'hd_lt_M := (hPr.2.2.2.2.2 hrk4).2.2.2.1 hp_hi
        clear hPr
        refine ⟨d, le_rfl, hd_lt_M, fun _ => ?_⟩
        rw [hp_eq]
        exact left_mem_segment ℝ _ _

  have hInterBT : ∀ p ∈ polyEdgeSet2D P_bot ∩ polyEdgeSet2D P_top,
      ∀ (h0 : 0 < Q.length) (hd : d < Q.length),
        p ∈ segment ℝ (-R₀, (0 : ℝ)) (Q[0]'h0) ∨ p ∈ segment ℝ (Q[d]'hd) (R₀, (0 : ℝ)) := by
    clear * - hR₀_pos hd2 hdM h0M hd_lt_M hSimpQ hBoundQ hXBoundQ hGetEq hQuadEdge hBotSegProps hTopSegProps hBotQuad hBotLen hTopLen
    rintro p ⟨hpB, hpT⟩ h0 hd
    rcases Set.mem_iUnion.mp hpB with ⟨⟨rv₁, hrv₁⟩, hr₁_seg⟩
    rcases Set.mem_iUnion.mp hpT with ⟨⟨rv₂, hrv₂⟩, hr₂_seg⟩
    dsimp only at hr₁_seg hr₂_seg
    have hrv₁_k5 : rv₁ < d + 5 := hBotLen ▸ hrv₁
    have hrv₂_k5 : rv₂ < Q.length - d + 5 := hTopLen ▸ hrv₂
    have hB1 := hBotSegProps P_bot Q d hBotQuad (by omega) hd_lt_M h0M hBoundQ hXBoundQ rv₁ hrv₁ p hr₁_seg
    have hT2 := hTopSegProps rv₂ hrv₂ p hr₂_seg
    have hE_B := hQuadEdge P_bot (-R₀, 0) (-R₀, -R₀) (R₀, -R₀) (R₀, 0) Q d
      hBotQuad (by omega) hd_lt_M h0M rv₁ hrv₁
    by_cases hb3 : rv₁ = 3
    · obtain ⟨hc, hn⟩ := hE_B.2.2.2.1 hb3
      rw [hc, hn, segment_symm] at hr₁_seg
      exact Or.inr hr₁_seg
    · by_cases hbk4 : rv₁ = d + 4
      · obtain ⟨hc, hn⟩ := hE_B.2.2.2.2.2 hbk4
        rw [hc, hn, segment_symm] at hr₁_seg
        exact Or.inl hr₁_seg
      · clear hE_B
        by_cases ht3 : rv₂ = 3
        · exact Or.inl (hT2.2.2.2.1 ht3).2.2.2.2
        · by_cases htk4 : rv₂ = Q.length - d + 4
          · exact Or.inr (hT2.2.2.2.2.2 htk4).2.2.2.2
          · by_cases hb_out : rv₁ < 3
            · have ht_out : rv₂ < 3 := by
                by_contra hge3
                have h4_rv2 : 4 ≤ rv₂ := by clear hB1 hT2; omega
                have hlt_rv2 : rv₂ < Q.length - d + 4 := by clear hB1 hT2; omega
                have hT_in := hT2.2.2.2.2.1 h4_rv2 hlt_rv2
                rcases rv₁ with _ | _ | _ | r_bad
                · linarith [(hB1.1 rfl).1, (abs_lt.mp hT_in.1).1]
                · linarith [(hB1.2.1 rfl).1, (abs_lt.mp hT_in.2.1).1]
                · linarith [(hB1.2.2.1 rfl).1, (abs_lt.mp hT_in.1).2]
                · omega
              have hp2_le0 : p.2 ≤ 0 := by
                rcases rv₁ with _ | _ | _ | r_bad
                · exact (hB1.1 rfl).2.2
                · linarith [(hB1.2.1 rfl).1]
                · exact (hB1.2.2.1 rfl).2.2
                · omega
              have hp2_ge0 : 0 ≤ p.2 := by
                rcases rv₂ with _ | _ | _ | r_bad
                · exact (hT2.1 rfl).2.1
                · linarith [(hT2.2.1 rfl).1]
                · exact (hT2.2.2.1 rfl).2.1
                · omega
              have hp2_eq0 : p.2 = 0 := le_antisymm hp2_le0 hp2_ge0
              rcases rv₁ with _ | _ | _ | r_bad
              · have hp_eq : p = (-R₀, (0 : ℝ)) := Prod.ext (hB1.1 rfl).1 hp2_eq0
                rw [hp_eq]; exact Or.inl (left_mem_segment ℝ _ _)
              · exfalso; linarith [(hB1.2.1 rfl).1]
              · have hp_eq : p = (R₀, (0 : ℝ)) := Prod.ext (hB1.2.2.1 rfl).1 hp2_eq0
                rw [hp_eq]; exact Or.inr (right_mem_segment ℝ _ _)
              · omega
            · have h4_rv1 : 4 ≤ rv₁ := by clear hB1 hT2; omega
              have hlt_rv1 : rv₁ < d + 4 := by clear hB1 hT2; omega
              have hB_in := hB1.2.2.2.2.1 h4_rv1 hlt_rv1
              clear hB1
              have ht_ge4 : 4 ≤ rv₂ := by
                by_contra hlt4
                rcases rv₂ with _ | _ | _ | _ | r_bad
                · linarith [(hT2.1 rfl).1, (abs_lt.mp hB_in.1).2]
                · linarith [(hT2.2.1 rfl).1, (abs_lt.mp hB_in.2.1).2]
                · linarith [(hT2.2.2.1 rfl).1, (abs_lt.mp hB_in.1).1]
                · exact ht3 rfl
                · clear hT2 hB_in; omega
              have hlt_rv2 : rv₂ < Q.length - d + 4 := by clear hT2 hB_in; omega
              have hSeg1_raw := hB_in.2.2.2.2
              have hSeg2 : p ∈ segment ℝ (Q[Q.length + 3 - rv₂]'(by clear hT2 hB_in; omega))
                  (Q[(Q.length + 3 - rv₂ + 1) % Q.length]'(Nat.mod_lt _ h0)) :=
                (hT2.2.2.2.2.1 ht_ge4 hlt_rv2).2.2.2.2
              clear hT2 hB_in hpB hpT hr₁_seg hr₂_seg
              have hMod1 : (d + 3 - rv₁ + 1) % Q.length = d + 4 - rv₁ := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              have hSeg1 : p ∈ segment ℝ (Q[d + 3 - rv₁]'(by omega))
                  (Q[(d + 3 - rv₁ + 1) % Q.length]'(Nat.mod_lt _ h0)) := by
                rwa [hGetEq Q (d + 4 - rv₁) ((d + 3 - rv₁ + 1) % Q.length) _
                  (Nat.mod_lt _ h0) hMod1.symm] at hSeg1_raw
              by_cases hAdj1 : (d + 3 - rv₁ + 1) % Q.length = Q.length + 3 - rv₂
              · have hd_eq : (d + 3 - rv₁ + 1) % Q.length = d := by
                  rw [hMod1] at hAdj1 ⊢; omega
                have hMod2 : (d + 3 - rv₁ + 2) % Q.length =
                    (Q.length + 3 - rv₂ + 1) % Q.length := by
                  rw [← hAdj1, Nat.mod_add_mod]
                have hSeg2' : p ∈ segment ℝ (Q[(d + 3 - rv₁ + 1) % Q.length]'(Nat.mod_lt _ h0))
                    (Q[(d + 3 - rv₁ + 2) % Q.length]'(Nat.mod_lt _ h0)) := by
                  rwa [hGetEq Q (Q.length + 3 - rv₂) ((d + 3 - rv₁ + 1) % Q.length) _
                      (Nat.mod_lt _ h0) hAdj1.symm,
                    hGetEq Q ((Q.length + 3 - rv₂ + 1) % Q.length) ((d + 3 - rv₁ + 2) % Q.length) _
                      (Nat.mod_lt _ h0) hMod2.symm] at hSeg2
                have hp_eq : p = Q[(d + 3 - rv₁ + 1) % Q.length]'(Nat.mod_lt _ h0) :=
                  hSimpQ.2.2.1 ⟨d + 3 - rv₁, by omega⟩ ⟨hSeg1, hSeg2'⟩
                rw [hp_eq, hGetEq Q ((d + 3 - rv₁ + 1) % Q.length) d _ hd hd_eq]
                exact Or.inr (left_mem_segment ℝ _ _)
              · by_cases hAdj2 : (Q.length + 3 - rv₂ + 1) % Q.length = d + 3 - rv₁
                · have hm1_0 : d + 3 - rv₁ = 0 := by
                    by_cases hm2_end : Q.length + 3 - rv₂ + 1 < Q.length
                    · rw [Nat.mod_eq_of_lt hm2_end] at hAdj2; omega
                    · have hEqEnd : Q.length + 3 - rv₂ + 1 = Q.length := by omega
                      rw [hEqEnd, Nat.mod_self] at hAdj2; exact hAdj2.symm
                  have hMod2 : (Q.length + 3 - rv₂ + 2) % Q.length =
                      (d + 3 - rv₁ + 1) % Q.length := by
                    rw [← hAdj2, Nat.mod_add_mod]
                  have hSeg1' : p ∈ segment ℝ
                      (Q[(Q.length + 3 - rv₂ + 1) % Q.length]'(Nat.mod_lt _ h0))
                      (Q[(Q.length + 3 - rv₂ + 2) % Q.length]'(Nat.mod_lt _ h0)) := by
                    rwa [hGetEq Q (d + 3 - rv₁) ((Q.length + 3 - rv₂ + 1) % Q.length) _
                        (Nat.mod_lt _ h0) hAdj2.symm,
                      hGetEq Q ((d + 3 - rv₁ + 1) % Q.length) ((Q.length + 3 - rv₂ + 2) % Q.length) _
                        (Nat.mod_lt _ h0) hMod2.symm] at hSeg1
                  have hp_eq : p = Q[(Q.length + 3 - rv₂ + 1) % Q.length]'(Nat.mod_lt _ h0) :=
                    hSimpQ.2.2.1 ⟨Q.length + 3 - rv₂, by omega⟩ ⟨hSeg2, hSeg1'⟩
                  rw [hp_eq, hGetEq Q ((Q.length + 3 - rv₂ + 1) % Q.length) 0 _ h0
                    (hAdj2.trans hm1_0)]
                  exact Or.inl (right_mem_segment ℝ _ _)
                · exfalso
                  exact Set.disjoint_left.mp
                    (hSimpQ.2.2.2 ⟨d + 3 - rv₁, by omega⟩ ⟨Q.length + 3 - rv₂, by omega⟩
                      (by dsimp; omega) hAdj1 hAdj2) hSeg1 hSeg2

  
  have hWRayRange : ∀ (L : List (ℝ × ℝ)) (x : ℝ × ℝ),
      wRay L x = ∑ r ∈ Finset.range L.length,
        (if hr : r < L.length then
          edgeCrossInt (L[r]'hr) (L[(r + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))) x
         else 0) := by
    clear * -
    intro L x
    unfold wRay
    rw [← Fin.sum_univ_def]
    obtain ⟨f_L, hf_L⟩ : ∃ f_L : ℕ → ℤ, ∀ r, f_L r =
        if hr : r < L.length then
          edgeCrossInt (L[r]'hr) (L[(r + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))) x
        else 0 := ⟨_, fun _ => rfl⟩
    have hEqFn : (fun i : Fin L.length =>
        edgeCrossInt (L[i.val]'i.isLt)
          (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x) =
        (fun i : Fin L.length => f_L i.val) := by
      funext i; rw [hf_L]; simp only [i.isLt, ↓reduceDIte]
    rw [hEqFn, Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ => hf_L r

  have hQuadWRay : ∀ (B : List (ℝ × ℝ)) (a₀ a₁ a₂ a₃ : ℝ × ℝ) (L : List (ℝ × ℝ)) (k : ℕ)
      (hB : B = [a₀, a₁, a₂, a₃] ++ (L.take (k + 1)).reverse)
      (hk1 : 1 ≤ k) (hkL : k < L.length) (h0L : 0 < L.length) (x : ℝ × ℝ),
      wRay B x +
        ∑ m ∈ Finset.range k,
          edgeCrossInt (L[m % L.length]'(Nat.mod_lt _ h0L))
            (L[(m + 1) % L.length]'(Nat.mod_lt _ h0L)) x =
        edgeCrossInt a₀ a₁ x + edgeCrossInt a₁ a₂ x + edgeCrossInt a₂ a₃ x +
          edgeCrossInt a₃ (L[k]'hkL) x + edgeCrossInt (L[0]'h0L) a₀ x := by
    clear * - hWind hGetEq hQuadLen hQuadEdge hWRayRange
    intro B a₀ a₁ a₂ a₃ L k hB hk1 hkL h0L x
    have hBLen : B.length = (4 + k) + 1 := by
      rw [hQuadLen B a₀ a₁ a₂ a₃ L k hB hkL]; omega
    obtain ⟨f_B, hf_B⟩ : ∃ f_B : ℕ → ℤ, ∀ r, f_B r =
        if hr : r < B.length then
          edgeCrossInt (B[r]'hr) (B[(r + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))) x
        else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨g_L, hg_L⟩ : ∃ g_L : ℕ → ℤ, ∀ m, g_L m =
        edgeCrossInt (L[m % L.length]'(Nat.mod_lt _ h0L))
          (L[(m + 1) % L.length]'(Nat.mod_lt _ h0L)) x := ⟨_, fun _ => rfl⟩
    have hWB : wRay B x = ∑ r ∈ Finset.range B.length, f_B r := by
      rw [hWRayRange B x]; exact Finset.sum_congr rfl fun r _ => (hf_B r).symm
    have hSumG : (∑ m ∈ Finset.range k,
        edgeCrossInt (L[m % L.length]'(Nat.mod_lt _ h0L))
          (L[(m + 1) % L.length]'(Nat.mod_lt _ h0L)) x) = ∑ m ∈ Finset.range k, g_L m :=
      Finset.sum_congr rfl fun m _ => (hg_L m).symm
    rw [hWB, hSumG, hBLen, Finset.sum_range_succ, Finset.sum_range_add]
    have hF0 : f_B 0 = edgeCrossInt a₀ a₁ x := by
      have hr : 0 < B.length := by omega
      obtain ⟨hc, hn⟩ := (hQuadEdge B a₀ a₁ a₂ a₃ L k hB hk1 hkL h0L 0 hr).1 rfl
      rw [hf_B]; simp only [hr, ↓reduceDIte]; rw [hc, hn]
    have hF1 : f_B 1 = edgeCrossInt a₁ a₂ x := by
      have hr : 1 < B.length := by omega
      obtain ⟨hc, hn⟩ := (hQuadEdge B a₀ a₁ a₂ a₃ L k hB hk1 hkL h0L 1 hr).2.1 rfl
      rw [hf_B]; simp only [hr, ↓reduceDIte]; rw [hc, hn]
    have hF2 : f_B 2 = edgeCrossInt a₂ a₃ x := by
      have hr : 2 < B.length := by omega
      obtain ⟨hc, hn⟩ := (hQuadEdge B a₀ a₁ a₂ a₃ L k hB hk1 hkL h0L 2 hr).2.2.1 rfl
      rw [hf_B]; simp only [hr, ↓reduceDIte]; rw [hc, hn]
    have hF3 : f_B 3 = edgeCrossInt a₃ (L[k]'hkL) x := by
      have hr : 3 < B.length := by omega
      obtain ⟨hc, hn⟩ := (hQuadEdge B a₀ a₁ a₂ a₃ L k hB hk1 hkL h0L 3 hr).2.2.2.1 rfl
      rw [hf_B]; simp only [hr, ↓reduceDIte]; rw [hc, hn]
    have hFk4 : f_B (4 + k) = edgeCrossInt (L[0]'h0L) a₀ x := by
      have hr : 4 + k < B.length := by omega
      obtain ⟨hc, hn⟩ := (hQuadEdge B a₀ a₁ a₂ a₃ L k hB hk1 hkL h0L (4 + k) hr).2.2.2.2.2 (by omega)
      rw [hf_B]; simp only [hr, ↓reduceDIte]; rw [hc, hn]
    have hSum4 : ∑ r ∈ Finset.range 4, f_B r = f_B 0 + f_B 1 + f_B 2 + f_B 3 := by
      simp [Finset.sum_range_succ]
    have hChainEq : ∑ j ∈ Finset.range k, f_B (4 + j) = -(∑ m ∈ Finset.range k, g_L m) := by
      have hTerm : ∀ j ∈ Finset.range k, f_B (4 + j) = - g_L (k - 1 - j) := by
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hr : 4 + j < B.length := by omega
        obtain ⟨hc, hn⟩ := (hQuadEdge B a₀ a₁ a₂ a₃ L k hB hk1 hkL h0L (4 + j) hr).2.2.2.2.1
          (by omega) (by omega)
        rw [hf_B]; simp only [hr, ↓reduceDIte]
        rw [hc, hn, hg_L, hWind.1]
        rw [hGetEq L (k + 3 - (4 + j)) ((k - 1 - j) % L.length) _ (Nat.mod_lt _ h0L)
            (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
          hGetEq L (k + 4 - (4 + j)) ((k - 1 - j + 1) % L.length) _ (Nat.mod_lt _ h0L)
            (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      rw [Finset.sum_congr rfl hTerm, Finset.sum_neg_distrib, Finset.sum_range_reflect]
    rw [hSum4, hF0, hF1, hF2, hF3, hFk4, hChainEq]
    omega

  have hWRaySum : ∀ x : ℝ × ℝ,
      wRay Q x + wRay P_bot x + wRay P_top x = wRay (squareLoop2D R₀) x := by
    clear * - hWind hd2 hdM h0M hd_lt_M hGetEq hSegMem hRdLen hRdGet hRd0 hRdMd hBotQuad hTopQuad hWRayRange hQuadWRay
    intro x
    have hBotW := hQuadWRay P_bot (-R₀, 0) (-R₀, -R₀) (R₀, -R₀) (R₀, 0) Q d
      hBotQuad (by omega) hd_lt_M h0M x
    have hTopW := hQuadWRay P_top (R₀, 0) (R₀, R₀) (-R₀, R₀) (-R₀, 0) R_d (Q.length - d)
      hTopQuad (by omega) (by rw [hRdLen]; omega) (by rw [hRdLen]; exact h0M) x
    rw [hRd0, hRdMd] at hTopW
    obtain ⟨f_Q, hf_Q⟩ : ∃ f_Q : ℕ → ℤ, ∀ r, f_Q r =
        if hr : r < Q.length then
          edgeCrossInt (Q[r]'hr) (Q[(r + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))) x
        else 0 := ⟨_, fun _ => rfl⟩
    have hQW : wRay Q x =
        (∑ m ∈ Finset.range d,
          edgeCrossInt (Q[m % Q.length]'(Nat.mod_lt _ h0M))
            (Q[(m + 1) % Q.length]'(Nat.mod_lt _ h0M)) x) +
        (∑ m ∈ Finset.range (Q.length - d),
          edgeCrossInt (R_d[m % R_d.length]'(Nat.mod_lt _ (by rw [hRdLen]; exact h0M)))
            (R_d[(m + 1) % R_d.length]'(Nat.mod_lt _ (by rw [hRdLen]; exact h0M))) x) := by
      have hWQ_f : wRay Q x = ∑ r ∈ Finset.range Q.length, f_Q r := by
        rw [hWRayRange Q x]; exact Finset.sum_congr rfl fun r _ => (hf_Q r).symm
      have hSplitRange : Finset.range Q.length = Finset.range (d + (Q.length - d)) :=
        congrArg Finset.range (by omega)
      rw [hWQ_f, hSplitRange, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hmd : m < d := Finset.mem_range.mp hm
        have hmQ : m < Q.length := by omega
        rw [hf_Q]; simp only [hmQ, ↓reduceDIte]
        rw [hGetEq Q m (m % Q.length) hmQ (Nat.mod_lt _ h0M) (Nat.mod_eq_of_lt hmQ).symm]
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hmMd : m < Q.length - d := Finset.mem_range.mp hm
        have hdmQ : d + m < Q.length := by omega
        rw [hf_Q]; simp only [hdmQ, ↓reduceDIte]
        rw [hRdGet, hRdGet]
        have hmRd : m % R_d.length = m := Nat.mod_eq_of_lt (by rw [hRdLen]; omega)
        have hm1Rd : (m + 1) % R_d.length = m + 1 := Nat.mod_eq_of_lt (by rw [hRdLen]; omega)
        rw [hGetEq Q (d + m) ((m % R_d.length + d) % Q.length) hdmQ (Nat.mod_lt _ h0M)
            (by rw [hmRd, show m + d = d + m from by omega, Nat.mod_eq_of_lt hdmQ]),
          hGetEq Q ((d + m + 1) % Q.length) (((m + 1) % R_d.length + d) % Q.length)
            (Nat.mod_lt _ (Nat.zero_lt_of_lt hdmQ)) (Nat.mod_lt _ h0M)
            (by rw [hm1Rd]; congr 1; omega)]
    obtain ⟨f_Sq, hf_Sq⟩ : ∃ f_Sq : ℕ → ℤ, ∀ r, f_Sq r =
        if hr : r < (squareLoop2D R₀).length then
          edgeCrossInt ((squareLoop2D R₀)[r]'hr)
            ((squareLoop2D R₀)[(r + 1) % (squareLoop2D R₀).length]'(Nat.mod_lt _
              (Nat.zero_lt_of_lt hr))) x
        else 0 := ⟨_, fun _ => rfl⟩
    have hSqW : wRay (squareLoop2D R₀) x =
        edgeCrossInt (R₀, -R₀) (R₀, R₀) x +
        edgeCrossInt (R₀, R₀) (-R₀, R₀) x +
        edgeCrossInt (-R₀, R₀) (-R₀, -R₀) x +
        edgeCrossInt (-R₀, -R₀) (R₀, -R₀) x := by
      have hWSq_f : wRay (squareLoop2D R₀) x = ∑ r ∈ Finset.range (squareLoop2D R₀).length, f_Sq r := by
        rw [hWRayRange]; exact Finset.sum_congr rfl fun r _ => (hf_Sq r).symm
      have hLenSq : (squareLoop2D R₀).length = 4 := rfl
      rw [hWSq_f, hLenSq]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [hf_Sq 0, hf_Sq 1, hf_Sq 2, hf_Sq 3]
      simp only [squareLoop2D, List.length_cons, List.length_nil]
      rfl
    have hMidE : (R₀, (0 : ℝ)) ∈ segment ℝ (R₀, -R₀) (R₀, R₀) := by
      rw [hSegMem]; exact ⟨1 / 2, by norm_num, by norm_num, by ext <;> simp <;> ring⟩
    have hMidW : (-R₀, (0 : ℝ)) ∈ segment ℝ (-R₀, R₀) (-R₀, -R₀) := by
      rw [hSegMem]; exact ⟨1 / 2, by norm_num, by norm_num, by ext <;> simp <;> ring⟩
    have hWallE := hWind.2.1 (R₀, -R₀) (R₀, R₀) (R₀, 0) x hMidE
    have hWallW := hWind.2.1 (-R₀, R₀) (-R₀, -R₀) (-R₀, 0) x hMidW
    have hBrR := hWind.1 (R₀, 0) (Q[d]'hd_lt_M) x
    have hBrL := hWind.1 (-R₀, 0) (Q[0]'h0M) x
    rw [hQW, hSqW] at *
    linarith

  have hWRayZeroAbove : ∀ (L : List (ℝ × ℝ)) (x : ℝ × ℝ),
      (∀ v ∈ L, x.2 < v.2) → wRay L x = 0 := by
    clear * - hWRayRange
    intro L x hAbove
    rw [hWRayRange L x]
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs with hr
    · have ha : x.2 < (L[r]'hr).2 := hAbove _ (List.getElem_mem _)
      have hb : x.2 < (L[(r + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))).2 :=
        hAbove _ (List.getElem_mem _)
      have hn1 : ¬ ((L[r]'hr).2 ≤ x.2 ∧ x.2 <
          (L[(r + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))).2) :=
        fun ⟨h1, _⟩ => by linarith
      have hn2 : ¬ ((L[(r + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))).2 ≤ x.2 ∧
          x.2 < (L[r]'hr).2) :=
        fun ⟨h1, _⟩ => by linarith
      unfold edgeCrossInt
      simp only [hn1, hn2, ↓reduceIte]
    · rfl

  have hWRayZeroBelow : ∀ (L : List (ℝ × ℝ)) (x : ℝ × ℝ),
      (∀ v ∈ L, v.2 ≤ x.2) → wRay L x = 0 := by
    clear * - hWRayRange
    intro L x hBelow
    rw [hWRayRange L x]
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs with hr
    · have ha : (L[r]'hr).2 ≤ x.2 := hBelow _ (List.getElem_mem _)
      have hb : (L[(r + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))).2 ≤ x.2 :=
        hBelow _ (List.getElem_mem _)
      have hn1 : ¬ ((L[r]'hr).2 ≤ x.2 ∧ x.2 <
          (L[(r + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))).2) :=
        fun ⟨_, h2⟩ => by linarith
      have hn2 : ¬ ((L[(r + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))).2 ≤ x.2 ∧
          x.2 < (L[r]'hr).2) :=
        fun ⟨_, h2⟩ => by linarith
      unfold edgeCrossInt
      simp only [hn1, hn2, ↓reduceIte]
    · rfl

  have hMemBot : ∀ v ∈ P_bot,
      v = (-R₀, 0) ∨ v = (-R₀, -R₀) ∨ v = (R₀, -R₀) ∨ v = (R₀, 0) ∨ v ∈ Q :=
    hQuadMem P_bot (-R₀, 0) (-R₀, -R₀) (R₀, -R₀) (R₀, 0) Q d hBotQuad

  have hMemTop : ∀ v ∈ P_top,
      v = (R₀, 0) ∨ v = (R₀, R₀) ∨ v = (-R₀, R₀) ∨ v = (-R₀, 0) ∨ v ∈ Q := by
    clear * - hQuadMem hTopQuad hRdMem
    intro v hv
    rcases hQuadMem P_top (R₀, 0) (R₀, R₀) (-R₀, R₀) (-R₀, 0) R_d (Q.length - d) hTopQuad v hv with
      rfl | rfl | rfl | rfl | hvR
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hRdMem v hvR))))

  have hPosBot : ∃ x₁ : ℝ × ℝ, x₁ ∉ polyEdgeSet2D P_bot ∧ wRay P_bot x₁ = 1 := by
    clear * - hWind hR₀ hR₀_pos hd2 hdM h0M hd_lt_M hBoundQ hXBoundQ hBotQuad hBotLen hBotSegProps hWRayZeroAbove hMemTop hWRaySum
    refine ⟨(0, -(3 * R₀ / 4)), ?_, ?_⟩
    · intro hx₁
      rcases Set.mem_iUnion.mp hx₁ with ⟨⟨rv, hrv⟩, hr_seg⟩
      dsimp only at hr_seg
      have hrv_k5 : rv < d + 5 := hBotLen ▸ hrv
      have hPr := hBotSegProps P_bot Q d hBotQuad (by omega) hd_lt_M h0M hBoundQ hXBoundQ
        rv hrv (0, -(3 * R₀ / 4)) hr_seg
      rcases rv with _ | _ | _ | _ | r4
      · have h := (hPr.1 rfl).1; dsimp at h; linarith
      · have h := (hPr.2.1 rfl).1; dsimp at h; linarith
      · have h := (hPr.2.2.1 rfl).1; dsimp at h; linarith
      · have h := (abs_lt.mp (hPr.2.2.2.1 rfl).2.2.1).1; dsimp at h; linarith
      · by_cases hr_in : r4 + 4 < d + 4
        · have h := (abs_lt.mp (hPr.2.2.2.2.1 (by clear hPr; omega) hr_in).2.1).1; dsimp at h; linarith
        · have h := (abs_lt.mp (hPr.2.2.2.2.2 (by clear hPr; omega)).2.2.1).1; dsimp at h; linarith
    · have hWQ : wRay Q (0, -(3 * R₀ / 4)) = 0 := hWRayZeroAbove Q _ fun v hv => by
        dsimp; linarith [(abs_lt.mp (hBoundQ v hv).2).1]
      have hWT : wRay P_top (0, -(3 * R₀ / 4)) = 0 := hWRayZeroAbove P_top _ fun v hv => by
        dsimp
        rcases hMemTop v hv with rfl | rfl | rfl | rfl | hvQ
        · dsimp; linarith
        · dsimp; linarith
        · dsimp; linarith
        · dsimp; linarith
        · linarith [(abs_lt.mp (hBoundQ v hvQ).2).1]
      have hWSq : wRay (squareLoop2D R₀) (0, -(3 * R₀ / 4)) = 1 :=
        hWind.2.2.2.2.2 R₀ hR₀_pos _ (by dsimp; rw [abs_zero]; exact hR₀_pos)
          (by dsimp; rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      have hSum := hWRaySum (0, -(3 * R₀ / 4))
      clear * - hWQ hWT hWSq hSum; omega

  have hPosTop : ∃ x₂ : ℝ × ℝ, x₂ ∉ polyEdgeSet2D P_top ∧ wRay P_top x₂ = 1 := by
    clear * - hWind hR₀ hR₀_pos hd2 hdM hBoundQ hTopLen hTopSegProps hWRayZeroBelow hMemBot hWRaySum
    refine ⟨(0, 3 * R₀ / 4), ?_, ?_⟩
    · intro hx₂
      rcases Set.mem_iUnion.mp hx₂ with ⟨⟨rv, hrv⟩, hr_seg⟩
      dsimp only at hr_seg
      have hrv_k5 : rv < Q.length - d + 5 := hTopLen ▸ hrv
      have hPr := hTopSegProps rv hrv (0, 3 * R₀ / 4) hr_seg
      rcases rv with _ | _ | _ | _ | r4
      · have h := (hPr.1 rfl).1; dsimp at h; linarith
      · have h := (hPr.2.1 rfl).1; dsimp at h; linarith
      · have h := (hPr.2.2.1 rfl).1; dsimp at h; linarith
      · have h := (abs_lt.mp (hPr.2.2.2.1 rfl).2.2.1).2; dsimp at h; linarith
      · by_cases hr_in : r4 + 4 < Q.length - d + 4
        · have h := (abs_lt.mp (hPr.2.2.2.2.1 (by clear hPr; omega) hr_in).2.1).2; dsimp at h; linarith
        · have h := (abs_lt.mp (hPr.2.2.2.2.2 (by clear hPr; omega)).2.2.1).2; dsimp at h; linarith
    · have hWQ : wRay Q (0, 3 * R₀ / 4) = 0 := hWRayZeroBelow Q _ fun v hv => by
        dsimp; linarith [(abs_lt.mp (hBoundQ v hv).2).2]
      have hWB : wRay P_bot (0, 3 * R₀ / 4) = 0 := hWRayZeroBelow P_bot _ fun v hv => by
        dsimp
        rcases hMemBot v hv with rfl | rfl | rfl | rfl | hvQ
        · dsimp; linarith
        · dsimp; linarith
        · dsimp; linarith
        · dsimp; linarith
        · linarith [(abs_lt.mp (hBoundQ v hvQ).2).2]
      have hWSq : wRay (squareLoop2D R₀) (0, 3 * R₀ / 4) = 1 :=
        hWind.2.2.2.2.2 R₀ hR₀_pos _ (by dsimp; rw [abs_zero]; exact hR₀_pos)
          (by dsimp; rw [abs_of_pos (by linarith)]; linarith)
      have hSum := hWRaySum (0, 3 * R₀ / 4)
      clear * - hWQ hWB hWSq hSum; omega

  
  have hTriHullBary : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (z : ℝ × ℝ),
      z ∈ triHull2D t ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          α • t.1 + β • t.2.1 + γ • t.2.2 = z := by
    clear * -
    intro ⟨p₁, p₂, p₃⟩ z
    constructor
    · intro hz
      have hSub : ({p₁, p₂, p₃} : Set (ℝ × ℝ)) ⊆
          {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
            α + β + γ = 1 ∧ α • p₁ + β • p₂ + γ • p₃ = q} := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConvS : Convex ℝ {q : ℝ × ℝ | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
          α + β + γ = 1 ∧ α • p₁ + β • p₂ + γ • p₃ = q} := by
        rintro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, rfl⟩
          y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, rfl⟩ a b ha hb hab
        refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
          add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hb hα₂),
          add_nonneg (mul_nonneg ha hβ₁) (mul_nonneg hb hβ₂),
          add_nonneg (mul_nonneg ha hγ₁) (mul_nonneg hb hγ₂),
          by calc (a * α₁ + b * α₂) + (a * β₁ + b * β₂) + (a * γ₁ + b * γ₂)
              = a * (α₁ + β₁ + γ₁) + b * (α₂ + β₂ + γ₂) := by ring
            _ = a * 1 + b * 1 := by rw [hs₁, hs₂]
            _ = 1 := by linarith,
          by ext <;> simp <;> ring⟩
      exact convexHull_min hSub hConvS hz
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hp₁ : p₁ ∈ triHull2D (p₁, p₂, p₃) := subset_convexHull ℝ _ (by simp)
      have hp₂ : p₂ ∈ triHull2D (p₁, p₂, p₃) := subset_convexHull ℝ _ (by simp)
      have hp₃ : p₃ ∈ triHull2D (p₁, p₂, p₃) := subset_convexHull ℝ _ (by simp)
      rcases eq_or_lt_of_le (add_nonneg hβ hγ) with h0 | hpos
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        rw [hα1, hβ0, hγ0]; simpa using hp₁
      · have hne : β + γ ≠ 0 := ne_of_gt hpos
        have hw : (β / (β + γ)) • p₂ + (γ / (β + γ)) • p₃ ∈ triHull2D (p₁, p₂, p₃) :=
          (convex_convexHull ℝ _) hp₂ hp₃
            (div_nonneg hβ (le_of_lt hpos)) (div_nonneg hγ (le_of_lt hpos))
            (by field_simp [hne])
        have hEq : α • p₁ + β • p₂ + γ • p₃ =
            α • p₁ + (β + γ) • ((β / (β + γ)) • p₂ + (γ / (β + γ)) • p₃) := by
          ext <;> { simp; field_simp [hne]; ring }
        rw [hEq]
        exact (convex_convexHull ℝ _) hp₁ hw hα (le_of_lt hpos) (by linarith)

  have hPosBaryInInt : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∀ {α β γ : ℝ}, 0 < α → 0 < β → 0 < γ → α + β + γ = 1 →
        α • t.1 + β • t.2.1 + γ • t.2.2 ∈ triInt2D t := by
    clear * - hSegMem hTriHullBary
    intro ⟨p₁, p₂, p₃⟩ hDet α β γ hα hβ hγ hsum
    dsimp only at hDet ⊢
    obtain ⟨z, hz_def⟩ : ∃ z : ℝ × ℝ, z = α • p₁ + β • p₂ + γ • p₃ := ⟨_, rfl⟩
    rw [← hz_def]
    have hz_hull : z ∈ triHull2D (p₁, p₂, p₃) :=
      (hTriHullBary (p₁, p₂, p₃) z).mpr
        ⟨α, β, γ, le_of_lt hα, le_of_lt hβ, le_of_lt hγ, hsum, hz_def.symm⟩
    refine ⟨hz_hull, ?_⟩
    rintro ((hz12 | hz23) | hz31)
    · dsimp only at hz12
      obtain ⟨θ, _, _, hz_eq⟩ := (hSegMem p₁ p₂ z).mp hz12
      have hId1 : det2D (p₂ - p₁) (z - p₁) = γ * det2D (p₂ - p₁) (p₃ - p₁) := by
        rw [hz_def]; dsimp [det2D]; have hα' : α = 1 - β - γ := by linarith
        simp [hα']; ring
      have hId0 : det2D (p₂ - p₁) (z - p₁) = 0 := by
        rw [← hz_eq]; dsimp [det2D]; ring
      linarith [mul_pos hγ hDet]
    · dsimp only at hz23
      obtain ⟨θ, _, _, hz_eq⟩ := (hSegMem p₂ p₃ z).mp hz23
      have hId1 : det2D (p₃ - p₂) (z - p₂) = α * det2D (p₂ - p₁) (p₃ - p₁) := by
        rw [hz_def]; dsimp [det2D]; have hβ' : β = 1 - α - γ := by linarith
        simp [hβ']; ring
      have hId0 : det2D (p₃ - p₂) (z - p₂) = 0 := by
        rw [← hz_eq]; dsimp [det2D]; ring
      linarith [mul_pos hα hDet]
    · dsimp only at hz31
      obtain ⟨θ, _, _, hz_eq⟩ := (hSegMem p₃ p₁ z).mp hz31
      have hId1 : det2D (z - p₁) (p₃ - p₁) = β * det2D (p₂ - p₁) (p₃ - p₁) := by
        rw [hz_def]; dsimp [det2D]; have hα' : α = 1 - β - γ := by linarith
        simp [hα']; ring
      have hId0 : det2D (z - p₁) (p₃ - p₁) = 0 := by
        rw [← hz_eq]; dsimp [det2D]; ring
      linarith [mul_pos hβ hDet]

  have hStrictSqInt : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      t.1 ∈ closedSquare2 R₀ → t.2.1 ∈ closedSquare2 R₀ → t.2.2 ∈ closedSquare2 R₀ →
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∀ {α β γ : ℝ}, 0 < α → 0 < β → 0 < γ → α + β + γ = 1 →
        |(α • t.1 + β • t.2.1 + γ • t.2.2).1| < R₀ ∧
        |(α • t.1 + β • t.2.1 + γ • t.2.2).2| < R₀ := by
    clear * -
    intro ⟨p₁, p₂, p₃⟩ hp₁ hp₂ hp₃ hDet α β γ hα hβ hγ hsum
    have hCoord : ∀ (c₁ c₂ c₃ : ℝ), |c₁| ≤ R₀ → |c₂| ≤ R₀ → |c₃| ≤ R₀ →
        ¬ (c₁ = c₂ ∧ c₁ = c₃) → |α * c₁ + β * c₂ + γ * c₃| < R₀ := by
      intro c₁ c₂ c₃ hc₁ hc₂ hc₃ hNotAllEq
      rcases abs_le.mp hc₁ with ⟨hl₁, hu₁⟩
      rcases abs_le.mp hc₂ with ⟨hl₂, hu₂⟩
      rcases abs_le.mp hc₃ with ⟨hl₃, hu₃⟩
      rw [abs_lt]
      constructor
      · have hle : -R₀ ≤ α * c₁ + β * c₂ + γ * c₃ := by
          calc -R₀ = (α + β + γ) * (-R₀) := by rw [hsum, one_mul]
            _ = α * (-R₀) + β * (-R₀) + γ * (-R₀) := by ring
            _ ≤ α * c₁ + β * c₂ + γ * c₃ :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_left hl₁ (le_of_lt hα))
                (mul_le_mul_of_nonneg_left hl₂ (le_of_lt hβ)))
                (mul_le_mul_of_nonneg_left hl₃ (le_of_lt hγ))
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso; apply hNotAllEq
          have hEq0 : α * (c₁ + R₀) + β * (c₂ + R₀) + γ * (c₃ + R₀) = 0 := by
            calc α * (c₁ + R₀) + β * (c₂ + R₀) + γ * (c₃ + R₀)
                = (α * c₁ + β * c₂ + γ * c₃) + (α + β + γ) * R₀ := by ring
              _ = -R₀ + 1 * R₀ := by rw [← heq, hsum]
              _ = 0 := by ring
          have h1 : 0 ≤ α * (c₁ + R₀) := mul_nonneg (le_of_lt hα) (by linarith)
          have h2 : 0 ≤ β * (c₂ + R₀) := mul_nonneg (le_of_lt hβ) (by linarith)
          have h3 : 0 ≤ γ * (c₃ + R₀) := mul_nonneg (le_of_lt hγ) (by linarith)
          have hc1_eq : c₁ = -R₀ := by
            by_contra hne
            have hpos : 0 < c₁ + R₀ := lt_of_le_of_ne (by linarith) (Ne.symm fun h0 => hne (by linarith))
            linarith [mul_pos hα hpos]
          have hc2_eq : c₂ = -R₀ := by
            by_contra hne
            have hpos : 0 < c₂ + R₀ := lt_of_le_of_ne (by linarith) (Ne.symm fun h0 => hne (by linarith))
            linarith [mul_pos hβ hpos]
          have hc3_eq : c₃ = -R₀ := by
            by_contra hne
            have hpos : 0 < c₃ + R₀ := lt_of_le_of_ne (by linarith) (Ne.symm fun h0 => hne (by linarith))
            linarith [mul_pos hγ hpos]
          exact ⟨by linarith, by linarith⟩
      · have hle : α * c₁ + β * c₂ + γ * c₃ ≤ R₀ := by
          calc α * c₁ + β * c₂ + γ * c₃
              ≤ α * R₀ + β * R₀ + γ * R₀ :=
                add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu₁ (le_of_lt hα))
                  (mul_le_mul_of_nonneg_left hu₂ (le_of_lt hβ)))
                  (mul_le_mul_of_nonneg_left hu₃ (le_of_lt hγ))
            _ = (α + β + γ) * R₀ := by ring
            _ = R₀ := by rw [hsum, one_mul]
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso; apply hNotAllEq
          have hEq0 : α * (R₀ - c₁) + β * (R₀ - c₂) + γ * (R₀ - c₃) = 0 := by
            calc α * (R₀ - c₁) + β * (R₀ - c₂) + γ * (R₀ - c₃)
                = (α + β + γ) * R₀ - (α * c₁ + β * c₂ + γ * c₃) := by ring
              _ = 1 * R₀ - R₀ := by rw [hsum, heq]
              _ = 0 := by ring
          have h1 : 0 ≤ α * (R₀ - c₁) := mul_nonneg (le_of_lt hα) (by linarith)
          have h2 : 0 ≤ β * (R₀ - c₂) := mul_nonneg (le_of_lt hβ) (by linarith)
          have h3 : 0 ≤ γ * (R₀ - c₃) := mul_nonneg (le_of_lt hγ) (by linarith)
          have hc1_eq : c₁ = R₀ := by
            by_contra hne
            have hpos : 0 < R₀ - c₁ := lt_of_le_of_ne (by linarith) (Ne.symm fun h0 => hne (by linarith))
            linarith [mul_pos hα hpos]
          have hc2_eq : c₂ = R₀ := by
            by_contra hne
            have hpos : 0 < R₀ - c₂ := lt_of_le_of_ne (by linarith) (Ne.symm fun h0 => hne (by linarith))
            linarith [mul_pos hβ hpos]
          have hc3_eq : c₃ = R₀ := by
            by_contra hne
            have hpos : 0 < R₀ - c₃ := lt_of_le_of_ne (by linarith) (Ne.symm fun h0 => hne (by linarith))
            linarith [mul_pos hγ hpos]
          exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_⟩
    · simpa using hCoord p₁.1 p₂.1 p₃.1 hp₁.1 hp₂.1 hp₃.1 fun ⟨h12, h13⟩ => by
        dsimp [det2D] at hDet; rw [← h12, ← h13] at hDet; linarith
    · simpa using hCoord p₁.2 p₂.2 p₃.2 hp₁.2 hp₂.2 hp₃.2 fun ⟨h12, h13⟩ => by
        dsimp [det2D] at hDet; rw [← h12, ← h13] at hDet; linarith

  have hSetEq3 : ∀ {a b c x y z : ℝ × ℝ},
      a ≠ b → b ≠ c → c ≠ a →
      a ∈ ({x, y, z} : Set (ℝ × ℝ)) → b ∈ ({x, y, z} : Set (ℝ × ℝ)) →
      c ∈ ({x, y, z} : Set (ℝ × ℝ)) →
      ∀ w ∈ ({x, y, z} : Set (ℝ × ℝ)), w ∈ ({a, b, c} : Set (ℝ × ℝ)) := by
    clear * -
    rintro a b c x y z hab hbc hca (rfl | rfl | rfl) (hb | hb | hb) (hc | hc | hc) w (rfl | rfl | rfl)
    all_goals
      try exact absurd hb.symm hab
      try exact absurd hc hca
      try exact absurd (hb.trans hc.symm) hbc
      try exact Or.inl rfl
      try (subst hb; exact Or.inr (Or.inl rfl))
      try (subst hc; exact Or.inr (Or.inr rfl))

  have hRegionTri : ∀ (P : List (ℝ × ℝ)),
      IsSimplePoly2D P →
      (∃ x₀ : ℝ × ℝ, x₀ ∉ polyEdgeSet2D P ∧ wRay P x₀ = 1) →
      ∃ tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        PolyTriangulationData P 1 tris ∧
        (∀ t ∈ tris, Disjoint (triInt2D t) (polyEdgeSet2D P)) := by
    clear * - hPoly2D hSetEq3
    intro P hSimpP ⟨x₀, hx₀_out, hx₀_w⟩
    obtain ⟨ε, tris, hPT, _hNe, hConf, _hVertIn, hUnsplit⟩ := hPoly2D.1 P hSimpP
    have hε1 : ε = 1 := by
      have h0ε := (hPT.2.2.2.2.1 x₀ hx₀_out).2
      omega
    subst hε1
    refine ⟨tris, hPT, fun t ht => ?_⟩
    rw [Set.disjoint_left]
    intro z hz_int hz_edge
    rcases Set.mem_iUnion.mp hz_edge with ⟨i, hi_seg⟩
    obtain ⟨t', ht', hSegInT'⟩ := hUnsplit i
    have hz_edges' : z ∈ triEdges2D t' := by
      rcases hSegInT' with hEq | hEq | hEq
      · rw [hEq] at hi_seg; exact Or.inl (Or.inl hi_seg)
      · rw [hEq] at hi_seg; exact Or.inl (Or.inr hi_seg)
      · rw [hEq] at hi_seg; exact Or.inr hi_seg
    have hz_hull' : z ∈ triHull2D t' := by
      have hEdgeSub : ∀ a b : ℝ × ℝ,
          a ∈ ({t'.1, t'.2.1, t'.2.2} : Set (ℝ × ℝ)) →
          b ∈ ({t'.1, t'.2.1, t'.2.2} : Set (ℝ × ℝ)) →
          segment ℝ a b ⊆ triHull2D t' := by
        intro a b ha hb
        rw [← convexHull_pair]
        exact convexHull_mono (by rintro w (rfl | rfl) <;> assumption)
      rcases hz_edges' with (hz12 | hz23) | hz31
      · exact hEdgeSub _ _ (by simp) (by simp) hz12
      · exact hEdgeSub _ _ (by simp) (by simp) hz23
      · exact hEdgeSub _ _ (by simp) (by simp) hz31
    have hz_inter : z ∈ convexHull ℝ
        (({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ∩ {t'.1, t'.2.1, t'.2.2}) := by
      rw [← hConf t ht t' ht']
      exact ⟨hz_int.1, hz_hull'⟩
    have hDetT : 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
      simpa only [Int.cast_one, one_mul] using (hPT.2.1 t ht).2.2.2
    have hNe12 : t.1 ≠ t.2.1 := fun h => by rw [h] at hDetT; dsimp [det2D] at hDetT; linarith
    have hNe23 : t.2.1 ≠ t.2.2 := fun h => by rw [h] at hDetT; dsimp [det2D] at hDetT; linarith
    have hNe31 : t.2.2 ≠ t.1 := fun h => by rw [h] at hDetT; dsimp [det2D] at hDetT; linarith
    by_cases h1 : t.1 ∈ ({t'.1, t'.2.1, t'.2.2} : Set (ℝ × ℝ))
    · by_cases h2 : t.2.1 ∈ ({t'.1, t'.2.1, t'.2.2} : Set (ℝ × ℝ))
      · by_cases h3 : t.2.2 ∈ ({t'.1, t'.2.1, t'.2.2} : Set (ℝ × ℝ))
        · have hAllInT := hSetEq3 hNe12 hNe23 hNe31 h1 h2 h3
          have hPairSub : ∀ u v : ℝ × ℝ,
              u ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
              v ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
              u ≠ v → segment ℝ u v ⊆ triEdges2D t := by
            rintro u v (rfl | rfl | rfl) (rfl | rfl | rfl) huv
            · exact absurd rfl huv
            · exact fun x hx => Or.inl (Or.inl hx)
            · rw [segment_symm]; exact fun x hx => Or.inr hx
            · rw [segment_symm]; exact fun x hx => Or.inl (Or.inl hx)
            · exact absurd rfl huv
            · exact fun x hx => Or.inl (Or.inr hx)
            · exact fun x hx => Or.inr hx
            · rw [segment_symm]; exact fun x hx => Or.inl (Or.inr hx)
            · exact absurd rfl huv
          have hDetT' : 0 < det2D (t'.2.1 - t'.1) (t'.2.2 - t'.1) := by
            simpa only [Int.cast_one, one_mul] using (hPT.2.1 t' ht').2.2.2
          have hNe12' : t'.1 ≠ t'.2.1 := fun h => by rw [h] at hDetT'; dsimp [det2D] at hDetT'; linarith
          have hNe23' : t'.2.1 ≠ t'.2.2 := fun h => by rw [h] at hDetT'; dsimp [det2D] at hDetT'; linarith
          have hNe31' : t'.2.2 ≠ t'.1 := fun h => by rw [h] at hDetT'; dsimp [det2D] at hDetT'; linarith
          apply hz_int.2
          rcases hz_edges' with (hz12 | hz23) | hz31
          · exact hPairSub _ _ (hAllInT _ (by simp)) (hAllInT _ (by simp)) hNe12' hz12
          · exact hPairSub _ _ (hAllInT _ (by simp)) (hAllInT _ (by simp)) hNe23' hz23
          · exact hPairSub _ _ (hAllInT _ (by simp)) (hAllInT _ (by simp)) hNe31' hz31
        · apply hz_int.2; left; left
          rw [← convexHull_pair]
          refine convexHull_mono ?_ hz_inter
          rintro w ⟨hw, hw'⟩
          rcases hw with rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hw' h3
      · apply hz_int.2; right
        rw [← convexHull_pair]
        refine convexHull_mono ?_ hz_inter
        rintro w ⟨hw, hw'⟩
        rcases hw with rfl | rfl | rfl
        · simp
        · exact absurd hw' h2
        · simp
    · apply hz_int.2; left; right
      rw [← convexHull_pair]
      refine convexHull_mono ?_ hz_inter
      rintro w ⟨hw, hw'⟩
      rcases hw with rfl | rfl | rfl
      · exact absurd hw' h1
      · simp
      · simp

  obtain ⟨tris_in, hPT_in, hDisjInt_in⟩ := hRegionTri Q hSimpQ hPosQ
  obtain ⟨tris_bot, hPT_bot, hDisjInt_bot⟩ := hRegionTri P_bot hSimpBot hPosBot
  obtain ⟨tris_top, hPT_top, hDisjInt_top⟩ := hRegionTri P_top hSimpTop hPosTop

  have hInSqQ : ∀ v ∈ Q, v ∈ closedSquare2 R₀ := by
    clear * - hR₀_pos hBoundQ
    intro v hv
    obtain ⟨h1, h2⟩ := hBoundQ v hv
    exact ⟨abs_le.mpr ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩,
      abs_le.mpr ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩⟩

  have hInSqBot : ∀ v ∈ P_bot, v ∈ closedSquare2 R₀ := by
    clear * - hR₀_pos hMemBot hInSqQ
    intro v hv
    rcases hMemBot v hv with rfl | rfl | rfl | rfl | hvQ
    · exact ⟨by dsimp; rw [abs_neg, abs_of_pos hR₀_pos], by dsimp; rw [abs_zero]; linarith⟩
    · exact ⟨by dsimp; rw [abs_neg, abs_of_pos hR₀_pos], by dsimp; rw [abs_neg, abs_of_pos hR₀_pos]⟩
    · exact ⟨by dsimp; rw [abs_of_pos hR₀_pos], by dsimp; rw [abs_neg, abs_of_pos hR₀_pos]⟩
    · exact ⟨by dsimp; rw [abs_of_pos hR₀_pos], by dsimp; rw [abs_zero]; linarith⟩
    · exact hInSqQ v hvQ

  have hInSqTop : ∀ v ∈ P_top, v ∈ closedSquare2 R₀ := by
    clear * - hR₀_pos hMemTop hInSqQ
    intro v hv
    rcases hMemTop v hv with rfl | rfl | rfl | rfl | hvQ
    · exact ⟨by dsimp; rw [abs_of_pos hR₀_pos], by dsimp; rw [abs_zero]; linarith⟩
    · exact ⟨by dsimp; rw [abs_of_pos hR₀_pos], by dsimp; rw [abs_of_pos hR₀_pos]⟩
    · exact ⟨by dsimp; rw [abs_neg, abs_of_pos hR₀_pos], by dsimp; rw [abs_of_pos hR₀_pos]⟩
    · exact ⟨by dsimp; rw [abs_neg, abs_of_pos hR₀_pos], by dsimp; rw [abs_zero]; linarith⟩
    · exact hInSqQ v hvQ

  have hConvSq : Convex ℝ (closedSquare2 R₀) := by
    clear * - hCvxLo hCvxHi
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
    rcases abs_le.mp hx1 with ⟨hx1a, hx1b⟩
    rcases abs_le.mp hx2 with ⟨hx2a, hx2b⟩
    rcases abs_le.mp hy1 with ⟨hy1a, hy1b⟩
    rcases abs_le.mp hy2 with ⟨hy2a, hy2b⟩
    have ha_eq : a = 1 - b := by linarith
    have hb_le1 : b ≤ 1 := by linarith
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ha_eq]
      exact hCvxLo hb hb_le1 hx1a hy1a
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ha_eq]
      exact hCvxHi hb hb_le1 hx1b hy1b
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ha_eq]
      exact hCvxLo hb hb_le1 hx2a hy2a
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ha_eq]
      exact hCvxHi hb hb_le1 hx2b hy2b

  have hClosedPolyEdge : ∀ L : List (ℝ × ℝ), IsClosed (polyEdgeSet2D L) := by
    clear * -
    intro L
    refine isClosed_iUnion_of_finite fun i => ?_
    rw [← convexHull_pair]
    exact Set.Finite.isClosed_convexHull ℝ ((Set.finite_singleton _).insert _)

  have hClosedRegion : ∀ tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      IsClosed (⋃ t ∈ tris, triHull2D t) := by
    clear * -
    intro tris
    exact tris.finite_toSet.isClosed_biUnion fun t _ =>
      Set.Finite.isClosed_convexHull ℝ (((Set.finite_singleton t.2.2).insert t.2.1).insert t.1)

  have hCov : (⋃ t ∈ tris_in, triHull2D t) ∪ (⋃ t ∈ tris_bot, triHull2D t) ∪
      (⋃ t ∈ tris_top, triHull2D t) = closedSquare2 R₀ := by
    clear * - hWind hR₀_pos hPT_in hPT_bot hPT_top hInSqQ hInSqBot hInSqTop hConvSq hClosedRegion hWRaySum
    apply Set.Subset.antisymm
    · rintro p ((hp | hp) | hp)
      · rcases Set.mem_iUnion₂.mp hp with ⟨t, ht, hpt⟩
        obtain ⟨h1, h2, h3, _⟩ := hPT_in.2.1 t ht
        refine convexHull_min ?_ hConvSq hpt
        rintro v (rfl | rfl | rfl) <;> exact hInSqQ _ ‹_›
      · rcases Set.mem_iUnion₂.mp hp with ⟨t, ht, hpt⟩
        obtain ⟨h1, h2, h3, _⟩ := hPT_bot.2.1 t ht
        refine convexHull_min ?_ hConvSq hpt
        rintro v (rfl | rfl | rfl) <;> exact hInSqBot _ ‹_›
      · rcases Set.mem_iUnion₂.mp hp with ⟨t, ht, hpt⟩
        obtain ⟨h1, h2, h3, _⟩ := hPT_top.2.1 t ht
        refine convexHull_min ?_ hConvSq hpt
        rintro v (rfl | rfl | rfl) <;> exact hInSqTop _ ‹_›
    · have hOpenInU : {x : ℝ × ℝ | |x.1| < R₀ ∧ |x.2| < R₀} ⊆
          (⋃ t ∈ tris_in, triHull2D t) ∪ (⋃ t ∈ tris_bot, triHull2D t) ∪
            (⋃ t ∈ tris_top, triHull2D t) := by
        rintro x ⟨hx1, hx2⟩
        by_cases heQ : x ∈ polyEdgeSet2D Q
        · exact Or.inl (Or.inl (hPT_in.2.2.2.1 heQ))
        · by_cases heB : x ∈ polyEdgeSet2D P_bot
          · exact Or.inl (Or.inr (hPT_bot.2.2.2.1 heB))
          · by_cases heT : x ∈ polyEdgeSet2D P_top
            · exact Or.inr (hPT_top.2.2.2.1 heT)
            · have hSum := hWRaySum x
              rw [hWind.2.2.2.2.2 R₀ hR₀_pos x hx1 hx2] at hSum
              have h01Q := hPT_in.2.2.2.2.2 rfl x
              have h01B := hPT_bot.2.2.2.2.2 rfl x
              have h01T := hPT_top.2.2.2.2.2 rfl x
              have hOne : wRay Q x = 1 ∨ wRay P_bot x = 1 ∨ wRay P_top x = 1 := by
                clear * - hSum h01Q h01B h01T; omega
              rcases hOne with h1 | h1 | h1
              · exact Or.inl (Or.inl ((hPT_in.2.2.2.2.1 x heQ).1.mpr h1))
              · exact Or.inl (Or.inr ((hPT_bot.2.2.2.2.1 x heB).1.mpr h1))
              · exact Or.inr ((hPT_top.2.2.2.2.1 x heT).1.mpr h1)
      have hClosedU : IsClosed ((⋃ t ∈ tris_in, triHull2D t) ∪
          (⋃ t ∈ tris_bot, triHull2D t) ∪ (⋃ t ∈ tris_top, triHull2D t)) :=
        ((hClosedRegion tris_in).union (hClosedRegion tris_bot)).union (hClosedRegion tris_top)
      have hSqSubClos : closedSquare2 R₀ ⊆ closure {x : ℝ × ℝ | |x.1| < R₀ ∧ |x.2| < R₀} := by
        clear * - hR₀_pos
        intro p ⟨hp1, hp2⟩
        rw [Metric.mem_closure_iff]
        intro ε hε
        let δ : ℝ := min (1 / 2) (ε / (2 * R₀))
        have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
        have hδ_le12 : δ ≤ 1 / 2 := min_le_left _ _
        have hδ_le_eps : δ ≤ ε / (2 * R₀) := min_le_right _ _
        have h1δ_nn : 0 ≤ 1 - δ := by linarith
        refine ⟨((1 - δ) * p.1, (1 - δ) * p.2), ⟨?_, ?_⟩, ?_⟩
        · dsimp; rw [abs_mul, abs_of_nonneg h1δ_nn]
          calc (1 - δ) * |p.1| ≤ (1 - δ) * R₀ := mul_le_mul_of_nonneg_left hp1 h1δ_nn
            _ < 1 * R₀ := by linarith [mul_pos hδ_pos hR₀_pos]
            _ = R₀ := one_mul R₀
        · dsimp; rw [abs_mul, abs_of_nonneg h1δ_nn]
          calc (1 - δ) * |p.2| ≤ (1 - δ) * R₀ := mul_le_mul_of_nonneg_left hp2 h1δ_nn
            _ < 1 * R₀ := by linarith [mul_pos hδ_pos hR₀_pos]
            _ = R₀ := one_mul R₀
        · rw [dist_eq_norm, Prod.norm_def]
          have hBoundCoord : ∀ c : ℝ, |c| ≤ R₀ → |c - (1 - δ) * c| < ε := by
            intro c hc
            have hEq : c - (1 - δ) * c = δ * c := by ring
            rw [hEq, abs_mul, abs_of_pos hδ_pos]
            calc δ * |c| ≤ δ * R₀ := mul_le_mul_of_nonneg_left hc (le_of_lt hδ_pos)
              _ ≤ (ε / (2 * R₀)) * R₀ := mul_le_mul_of_nonneg_right hδ_le_eps (le_of_lt hR₀_pos)
              _ = ε / 2 := by field_simp [ne_of_gt hR₀_pos]
              _ < ε := by linarith
          simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
          exact max_lt (hBoundCoord p.1 hp1) (hBoundCoord p.2 hp2)
      exact hSqSubClos.trans (closure_minimal hOpenInU hClosedU)

  have hNoIntOverlap : ∀ (Pa Pb Pc : List (ℝ × ℝ))
      (tris_a tris_b : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsSimplePoly2D Pa →
      (∀ v ∈ Pb, v ∈ closedSquare2 R₀) →
      PolyTriangulationData Pa 1 tris_a →
      PolyTriangulationData Pb 1 tris_b →
      (∀ t ∈ tris_b, Disjoint (triInt2D t) (polyEdgeSet2D Pb)) →
      (∀ x : ℝ × ℝ, wRay Pc x = 0 ∨ wRay Pc x = 1) →
      (∀ x : ℝ × ℝ, wRay Pa x + wRay Pb x + wRay Pc x = wRay (squareLoop2D R₀) x) →
      ∀ z ∈ (⋃ t ∈ tris_a, triHull2D t) ∩ (⋃ t ∈ tris_b, triHull2D t),
        z ∈ polyEdgeSet2D Pa := by
    clear * - hWind hR₀_pos hClosedPolyEdge hTriHullBary hPosBaryInInt hStrictSqInt
    intro Pa Pb Pc tris_a tris_b hSimpA hInSqB hPTa hPTb hDisjB h01C hSum3 z ⟨hzA, hzB⟩
    by_contra hz_not_A
    have hwA_z : wRay Pa z = 1 := (hPTa.2.2.2.2.1 z hz_not_A).1.mp hzA
    have hOpenCompl : IsOpen (polyEdgeSet2D Pa)ᶜ := (hClosedPolyEdge Pa).isOpen_compl
    obtain ⟨r₀, hr₀_pos, hBallSub⟩ := Metric.isOpen_iff.mp hOpenCompl z hz_not_A
    have hDisjBall : Disjoint (Metric.ball z r₀) (polyEdgeSet2D Pa) :=
      Set.disjoint_left.mpr fun w hw => hBallSub hw
    have hwA_ball : ∀ w ∈ Metric.ball z r₀, wRay Pa w = 1 := fun w hw => by
      rw [hWind.2.2.1 Pa hSimpA.1 (Metric.ball z r₀) (convex_ball z r₀).isPreconnected
        hDisjBall w hw z (Metric.mem_ball_self hr₀_pos), hwA_z]
    rcases Set.mem_iUnion₂.mp hzB with ⟨t₀, ht₀, hzt₀⟩
    obtain ⟨ht₀_1, ht₀_2, ht₀_3, hDet_t₀_raw⟩ := hPTb.2.1 t₀ ht₀
    have hDet_t₀ : 0 < det2D (t₀.2.1 - t₀.1) (t₀.2.2 - t₀.1) := by
      simpa only [Int.cast_one, one_mul] using hDet_t₀_raw
    obtain ⟨α_z, β_z, γ_z, hα_z, hβ_z, hγ_z, hsum_z, hz_eq⟩ := (hTriHullBary t₀ z).mp hzt₀
    let m₀ : ℝ × ℝ := (1 / 3 : ℝ) • t₀.1 + (1 / 3 : ℝ) • t₀.2.1 + (1 / 3 : ℝ) • t₀.2.2
    let lam : ℝ := min (1 / 2) (r₀ / (2 * (‖m₀ - z‖ + 1)))
    have hDenPos : 0 < 2 * (‖m₀ - z‖ + 1) := by linarith [norm_nonneg (m₀ - z)]
    have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hr₀_pos hDenPos)
    have hlam_le12 : lam ≤ 1 / 2 := min_le_left _ _
    have hlam_le_r : lam ≤ r₀ / (2 * (‖m₀ - z‖ + 1)) := min_le_right _ _
    have h1lam_pos : 0 < 1 - lam := by linarith
    let α_y : ℝ := (1 - lam) * α_z + lam / 3
    let β_y : ℝ := (1 - lam) * β_z + lam / 3
    let γ_y : ℝ := (1 - lam) * γ_z + lam / 3
    have hα_y : 0 < α_y := add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt h1lam_pos) hα_z) (by linarith)
    have hβ_y : 0 < β_y := add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt h1lam_pos) hβ_z) (by linarith)
    have hγ_y : 0 < γ_y := add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt h1lam_pos) hγ_z) (by linarith)
    have hsum_y : α_y + β_y + γ_y = 1 := by
      calc α_y + β_y + γ_y = (1 - lam) * (α_z + β_z + γ_z) + lam := by
            dsimp [α_y, β_y, γ_y]; ring
        _ = (1 - lam) * 1 + lam := by rw [hsum_z]
        _ = 1 := by ring
    let y₀ : ℝ × ℝ := α_y • t₀.1 + β_y • t₀.2.1 + γ_y • t₀.2.2
    have hy₀_diff : y₀ - z = lam • (m₀ - z) := by
      dsimp [y₀, m₀, α_y, β_y, γ_y]
      rw [← hz_eq]
      ext <;> simp <;> ring
    have hy₀_ball : y₀ ∈ Metric.ball z r₀ := by
      rw [Metric.mem_ball, dist_eq_norm, hy₀_diff, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
      calc lam * ‖m₀ - z‖ < lam * (‖m₀ - z‖ + 1) := by linarith
        _ ≤ (r₀ / (2 * (‖m₀ - z‖ + 1))) * (‖m₀ - z‖ + 1) :=
          mul_le_mul_of_nonneg_right hlam_le_r (by linarith [norm_nonneg (m₀ - z)])
        _ = r₀ / 2 := by field_simp [ne_of_gt (show 0 < ‖m₀ - z‖ + 1 from by linarith [norm_nonneg (m₀ - z)])]
        _ < r₀ := by linarith
    have hy₀_int : y₀ ∈ triInt2D t₀ :=
      hPosBaryInInt t₀ hDet_t₀ hα_y hβ_y hγ_y hsum_y
    have hy₀_not_B : y₀ ∉ polyEdgeSet2D Pb :=
      Set.disjoint_left.mp (hDisjB t₀ ht₀) hy₀_int
    have hy₀_Db : y₀ ∈ ⋃ t ∈ tris_b, triHull2D t :=
      Set.mem_iUnion₂.mpr ⟨t₀, ht₀, hy₀_int.1⟩
    have hwA_y : wRay Pa y₀ = 1 := hwA_ball y₀ hy₀_ball
    have hwB_y : wRay Pb y₀ = 1 := (hPTb.2.2.2.2.1 y₀ hy₀_not_B).1.mp hy₀_Db
    have hwC_y := h01C y₀
    obtain ⟨hy₀_1, hy₀_2⟩ := hStrictSqInt t₀ (hInSqB _ ht₀_1) (hInSqB _ ht₀_2)
      (hInSqB _ ht₀_3) hDet_t₀ hα_y hβ_y hγ_y hsum_y
    have hwSq_y : wRay (squareLoop2D R₀) y₀ = 1 :=
      hWind.2.2.2.2.2 R₀ hR₀_pos y₀ hy₀_1 hy₀_2
    have hSum_y := hSum3 y₀
    omega

  
  have hInnerBoxBound : ∀ p ∈ ⋃ t ∈ tris_in, triHull2D t, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 := by
    clear * - hCvxAbsLt hPT_in hBoundQ
    have hConvOpenBox : Convex ℝ {q : ℝ × ℝ | |q.1| < R₀ / 2 ∧ |q.2| < R₀ / 2} := by
      clear * - hCvxAbsLt
      rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
      have ha_eq : a = 1 - b := by linarith
      refine ⟨?_, ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ha_eq]
        exact hCvxAbsLt hb (by linarith) hx1 hy1
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ha_eq]
        exact hCvxAbsLt hb (by linarith) hx2 hy2
    intro p hp
    rcases Set.mem_iUnion₂.mp hp with ⟨t, ht, hpt⟩
    obtain ⟨h1, h2, h3, _⟩ := hPT_in.2.1 t ht
    refine convexHull_min ?_ hConvOpenBox hpt
    rintro v (rfl | rfl | rfl) <;> exact hBoundQ _ ‹_›

  have hConvExp : ∀ (c₁ c₂ M_bd : ℝ) (A B : ℝ × ℝ),
      Convex ℝ {q : ℝ × ℝ | c₁ * q.1 + c₂ * q.2 ≤ M_bd ∧
        (c₁ * q.1 + c₂ * q.2 = M_bd → q ∈ segment ℝ A B)} := by
    clear * -
    intro c₁ c₂ M_bd A B x ⟨hx_le, hx_eq⟩ y ⟨hy_le, hy_eq⟩ a b ha hb hab
    have hLin : c₁ * (a • x + b • y).1 + c₂ * (a • x + b • y).2 =
        a * (c₁ * x.1 + c₂ * x.2) + b * (c₁ * y.1 + c₂ * y.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hLe : c₁ * (a • x + b • y).1 + c₂ * (a • x + b • y).2 ≤ M_bd := by
      rw [hLin]
      calc a * (c₁ * x.1 + c₂ * x.2) + b * (c₁ * y.1 + c₂ * y.2)
          ≤ a * M_bd + b * M_bd := add_le_add (mul_le_mul_of_nonneg_left hx_le ha)
            (mul_le_mul_of_nonneg_left hy_le hb)
        _ = (a + b) * M_bd := by ring
        _ = M_bd := by rw [hab, one_mul]
    refine ⟨hLe, fun hEqM => ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1] at hEqM ⊢
      simp only [zero_smul, zero_add, one_smul] at hEqM ⊢
      exact hy_eq hEqM
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        rw [ha1] at hEqM ⊢
        simp only [one_smul, zero_smul, add_zero] at hEqM ⊢
        exact hx_eq hEqM
      · rw [hLin] at hEqM
        have hGap0 : a * (M_bd - (c₁ * x.1 + c₂ * x.2)) +
            b * (M_bd - (c₁ * y.1 + c₂ * y.2)) = 0 := by
          calc a * (M_bd - (c₁ * x.1 + c₂ * x.2)) + b * (M_bd - (c₁ * y.1 + c₂ * y.2))
              = (a + b) * M_bd - (a * (c₁ * x.1 + c₂ * x.2) + b * (c₁ * y.1 + c₂ * y.2)) := by ring
            _ = 1 * M_bd - M_bd := by rw [hab, hEqM]
            _ = 0 := by ring
        have h1 : 0 ≤ a * (M_bd - (c₁ * x.1 + c₂ * x.2)) := mul_nonneg ha (by linarith)
        have h2 : 0 ≤ b * (M_bd - (c₁ * y.1 + c₂ * y.2)) := mul_nonneg hb (by linarith)
        have hxM : c₁ * x.1 + c₂ * x.2 = M_bd := by
          by_contra hne
          have hpos : 0 < M_bd - (c₁ * x.1 + c₂ * x.2) :=
            lt_of_le_of_ne (by linarith) (Ne.symm fun h0 => hne (by linarith))
          linarith [mul_pos ha_pos hpos]
        have hyM : c₁ * y.1 + c₂ * y.2 = M_bd := by
          by_contra hne
          have hpos : 0 < M_bd - (c₁ * y.1 + c₂ * y.2) :=
            lt_of_le_of_ne (by linarith) (Ne.symm fun h0 => hne (by linarith))
          linarith [mul_pos hb_pos hpos]
        have hxSeg := hx_eq hxM
        have hySeg := hy_eq hyM
        rw [← convexHull_pair] at hxSeg hySeg ⊢
        exact (convex_convexHull ℝ _) hxSeg hySeg ha hb hab

  have hConvHalfYLe : Convex ℝ {q : ℝ × ℝ | q.2 ≤ R₀ / 2} := by
    clear * -
    intro x hx y hy a b ha hb hab
    change a * x.2 + b * y.2 ≤ R₀ / 2
    calc a * x.2 + b * y.2
        ≤ a * (R₀ / 2) + b * (R₀ / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * (R₀ / 2) := by ring
      _ = R₀ / 2 := by rw [hab, one_mul]

  have hConvHalfYGe : Convex ℝ {q : ℝ × ℝ | -(R₀ / 2) ≤ q.2} := by
    clear * -
    intro x hx y hy a b ha hb hab
    change -(R₀ / 2) ≤ a * x.2 + b * y.2
    calc -(R₀ / 2) = (a + b) * (-(R₀ / 2)) := by rw [hab, one_mul]
      _ = a * (-(R₀ / 2)) + b * (-(R₀ / 2)) := by ring
      _ ≤ a * x.2 + b * y.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

  have hBdryBot : ∀ p ∈ closedSquare2 R₀, |p.1| = R₀ ∨ |p.2| = R₀ →
      p ∈ ⋃ t ∈ tris_bot, triHull2D t →
      p ∈ segment ℝ (-R₀, (0 : ℝ)) (-R₀, -R₀) ∨
      p ∈ segment ℝ (-R₀, -R₀) (R₀, -R₀) ∨
      p ∈ segment ℝ (R₀, -R₀) (R₀, (0 : ℝ)) := by
    clear * - hR₀ hBoundQ hMemBot hPT_bot hConvHalfYLe hConvExp
    intro p _hpSq hpBdry hpBot
    rcases Set.mem_iUnion₂.mp hpBot with ⟨t, ht, hpt⟩
    obtain ⟨h1, h2, h3, _⟩ := hPT_bot.2.1 t ht
    have hSubVerts : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆ {v | v ∈ P_bot} := by
      rintro v (rfl | rfl | rfl) <;> assumption
    have hpYLe : p.2 ≤ R₀ / 2 := by
      refine convexHull_min (hSubVerts.trans ?_) hConvHalfYLe hpt
      intro v hv
      rcases hMemBot v hv with rfl | rfl | rfl | rfl | hvQ
      · change (0 : ℝ) ≤ R₀ / 2; linarith
      · change -R₀ ≤ R₀ / 2; linarith
      · change -R₀ ≤ R₀ / 2; linarith
      · change (0 : ℝ) ≤ R₀ / 2; linarith
      · exact le_of_lt (abs_lt.mp (hBoundQ v hvQ).2).2
    have hpW : (-1 : ℝ) * p.1 + 0 * p.2 ≤ R₀ ∧
        ((-1 : ℝ) * p.1 + 0 * p.2 = R₀ → p ∈ segment ℝ (-R₀, (0 : ℝ)) (-R₀, -R₀)) := by
      refine convexHull_min (hSubVerts.trans ?_) (hConvExp (-1) 0 R₀ (-R₀, 0) (-R₀, -R₀)) hpt
      intro v hv
      rcases hMemBot v hv with rfl | rfl | rfl | rfl | hvQ
      · exact ⟨by dsimp; linarith, fun _ => left_mem_segment ℝ _ _⟩
      · exact ⟨by dsimp; linarith, fun _ => right_mem_segment ℝ _ _⟩
      · exact ⟨by dsimp; linarith, fun h => by dsimp at h; linarith⟩
      · exact ⟨by dsimp; linarith, fun h => by dsimp at h; linarith⟩
      · have hv1 := (abs_lt.mp (hBoundQ v hvQ).1).1
        exact ⟨by linarith, fun h => by linarith⟩
    have hpS : (0 : ℝ) * p.1 + (-1) * p.2 ≤ R₀ ∧
        ((0 : ℝ) * p.1 + (-1) * p.2 = R₀ → p ∈ segment ℝ (-R₀, -R₀) (R₀, -R₀)) := by
      refine convexHull_min (hSubVerts.trans ?_) (hConvExp 0 (-1) R₀ (-R₀, -R₀) (R₀, -R₀)) hpt
      intro v hv
      rcases hMemBot v hv with rfl | rfl | rfl | rfl | hvQ
      · exact ⟨by dsimp; linarith, fun h => by dsimp at h; linarith⟩
      · exact ⟨by dsimp; linarith, fun _ => left_mem_segment ℝ _ _⟩
      · exact ⟨by dsimp; linarith, fun _ => right_mem_segment ℝ _ _⟩
      · exact ⟨by dsimp; linarith, fun h => by dsimp at h; linarith⟩
      · have hv2 := (abs_lt.mp (hBoundQ v hvQ).2).1
        exact ⟨by linarith, fun h => by linarith⟩
    have hpE : (1 : ℝ) * p.1 + 0 * p.2 ≤ R₀ ∧
        ((1 : ℝ) * p.1 + 0 * p.2 = R₀ → p ∈ segment ℝ (R₀, -R₀) (R₀, (0 : ℝ))) := by
      refine convexHull_min (hSubVerts.trans ?_) (hConvExp 1 0 R₀ (R₀, -R₀) (R₀, 0)) hpt
      intro v hv
      rcases hMemBot v hv with rfl | rfl | rfl | rfl | hvQ
      · exact ⟨by dsimp; linarith, fun h => by dsimp at h; linarith⟩
      · exact ⟨by dsimp; linarith, fun h => by dsimp at h; linarith⟩
      · exact ⟨by dsimp; linarith, fun _ => left_mem_segment ℝ _ _⟩
      · exact ⟨by dsimp; linarith, fun _ => right_mem_segment ℝ _ _⟩
      · have hv1 := (abs_lt.mp (hBoundQ v hvQ).1).2
        exact ⟨by linarith, fun h => by linarith⟩
    rcases hpBdry with hp1_abs | hp2_abs
    · rcases eq_or_eq_neg_of_abs_eq hp1_abs with hp1_pos | hp1_neg
      · exact Or.inr (Or.inr (hpE.2 (by linarith)))
      · exact Or.inl (hpW.2 (by linarith))
    · rcases eq_or_eq_neg_of_abs_eq hp2_abs with hp2_pos | hp2_neg
      · exfalso; linarith
      · exact Or.inr (Or.inl (hpS.2 (by linarith)))

  have hBdryTop : ∀ p ∈ closedSquare2 R₀, |p.1| = R₀ ∨ |p.2| = R₀ →
      p ∈ ⋃ t ∈ tris_top, triHull2D t →
      p ∈ segment ℝ (R₀, (0 : ℝ)) (R₀, R₀) ∨
      p ∈ segment ℝ (R₀, R₀) (-R₀, R₀) ∨
      p ∈ segment ℝ (-R₀, R₀) (-R₀, (0 : ℝ)) := by
    clear * - hR₀ hBoundQ hMemTop hPT_top hConvHalfYGe hConvExp
    intro p _hpSq hpBdry hpTop
    rcases Set.mem_iUnion₂.mp hpTop with ⟨t, ht, hpt⟩
    obtain ⟨h1, h2, h3, _⟩ := hPT_top.2.1 t ht
    have hSubVerts : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆ {v | v ∈ P_top} := by
      rintro v (rfl | rfl | rfl) <;> assumption
    have hpYGe : -(R₀ / 2) ≤ p.2 := by
      refine convexHull_min (hSubVerts.trans ?_) hConvHalfYGe hpt
      intro v hv
      rcases hMemTop v hv with rfl | rfl | rfl | rfl | hvQ
      · change -(R₀ / 2) ≤ (0 : ℝ); linarith
      · change -(R₀ / 2) ≤ R₀; linarith
      · change -(R₀ / 2) ≤ R₀; linarith
      · change -(R₀ / 2) ≤ (0 : ℝ); linarith
      · exact le_of_lt (abs_lt.mp (hBoundQ v hvQ).2).1
    have hpE : (1 : ℝ) * p.1 + 0 * p.2 ≤ R₀ ∧
        ((1 : ℝ) * p.1 + 0 * p.2 = R₀ → p ∈ segment ℝ (R₀, (0 : ℝ)) (R₀, R₀)) := by
      refine convexHull_min (hSubVerts.trans ?_) (hConvExp 1 0 R₀ (R₀, 0) (R₀, R₀)) hpt
      intro v hv
      rcases hMemTop v hv with rfl | rfl | rfl | rfl | hvQ
      · exact ⟨by dsimp; linarith, fun _ => left_mem_segment ℝ _ _⟩
      · exact ⟨by dsimp; linarith, fun _ => right_mem_segment ℝ _ _⟩
      · exact ⟨by dsimp; linarith, fun h => by dsimp at h; linarith⟩
      · exact ⟨by dsimp; linarith, fun h => by dsimp at h; linarith⟩
      · have hv1 := (abs_lt.mp (hBoundQ v hvQ).1).2
        exact ⟨by linarith, fun h => by linarith⟩
    have hpN : (0 : ℝ) * p.1 + 1 * p.2 ≤ R₀ ∧
        ((0 : ℝ) * p.1 + 1 * p.2 = R₀ → p ∈ segment ℝ (R₀, R₀) (-R₀, R₀)) := by
      refine convexHull_min (hSubVerts.trans ?_) (hConvExp 0 1 R₀ (R₀, R₀) (-R₀, R₀)) hpt
      intro v hv
      rcases hMemTop v hv with rfl | rfl | rfl | rfl | hvQ
      · exact ⟨by dsimp; linarith, fun h => by dsimp at h; linarith⟩
      · exact ⟨by dsimp; linarith, fun _ => left_mem_segment ℝ _ _⟩
      · exact ⟨by dsimp; linarith, fun _ => right_mem_segment ℝ _ _⟩
      · exact ⟨by dsimp; linarith, fun h => by dsimp at h; linarith⟩
      · have hv2 := (abs_lt.mp (hBoundQ v hvQ).2).2
        exact ⟨by linarith, fun h => by linarith⟩
    have hpW : (-1 : ℝ) * p.1 + 0 * p.2 ≤ R₀ ∧
        ((-1 : ℝ) * p.1 + 0 * p.2 = R₀ → p ∈ segment ℝ (-R₀, R₀) (-R₀, (0 : ℝ))) := by
      refine convexHull_min (hSubVerts.trans ?_) (hConvExp (-1) 0 R₀ (-R₀, R₀) (-R₀, 0)) hpt
      intro v hv
      rcases hMemTop v hv with rfl | rfl | rfl | rfl | hvQ
      · exact ⟨by dsimp; linarith, fun h => by dsimp at h; linarith⟩
      · exact ⟨by dsimp; linarith, fun h => by dsimp at h; linarith⟩
      · exact ⟨by dsimp; linarith, fun _ => left_mem_segment ℝ _ _⟩
      · exact ⟨by dsimp; linarith, fun _ => right_mem_segment ℝ _ _⟩
      · have hv1 := (abs_lt.mp (hBoundQ v hvQ).1).1
        exact ⟨by linarith, fun h => by linarith⟩
    rcases hpBdry with hp1_abs | hp2_abs
    · rcases eq_or_eq_neg_of_abs_eq hp1_abs with hp1_pos | hp1_neg
      · exact Or.inl (hpE.2 (by linarith))
      · exact Or.inr (Or.inr (hpW.2 (by linarith)))
    · rcases eq_or_eq_neg_of_abs_eq hp2_abs with hp2_pos | hp2_neg
      · exact Or.inr (Or.inl (hpN.2 (by linarith)))
      · exfalso; linarith

  refine ⟨tris_in, tris_bot, tris_top, ?_⟩
  have hSumBQT : ∀ x : ℝ × ℝ, wRay P_bot x + wRay Q x + wRay P_top x = wRay (squareLoop2D R₀) x := by
    clear * - hWRaySum; intro x; linarith [hWRaySum x]
  have hSumQTB : ∀ x : ℝ × ℝ, wRay Q x + wRay P_top x + wRay P_bot x = wRay (squareLoop2D R₀) x := by
    clear * - hWRaySum; intro x; linarith [hWRaySum x]
  have hSumTQB : ∀ x : ℝ × ℝ, wRay P_top x + wRay Q x + wRay P_bot x = wRay (squareLoop2D R₀) x := by
    clear * - hWRaySum; intro x; linarith [hWRaySum x]
  have hSumBTQ : ∀ x : ℝ × ℝ, wRay P_bot x + wRay P_top x + wRay Q x = wRay (squareLoop2D R₀) x := by
    clear * - hWRaySum; intro x; linarith [hWRaySum x]
  have hSumTBQ : ∀ x : ℝ × ℝ, wRay P_top x + wRay P_bot x + wRay Q x = wRay (squareLoop2D R₀) x := by
    clear * - hWRaySum; intro x; linarith [hWRaySum x]
  unfold IsThreeRegionBridgePartition2D
  dsimp only
  rw [← hPbot_def, ← hPtop_def]
  refine ⟨hSimpQ, hSimpBot, hSimpTop, hPT_in, hPT_bot, hPT_top, hCov, hInnerBoxBound,
    ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hpQ : p ∈ polyEdgeSet2D Q :=
      hNoIntOverlap Q P_bot P_top tris_in tris_bot hSimpQ hInSqBot hPT_in hPT_bot hDisjInt_bot
        (hPT_top.2.2.2.2.2 rfl) hWRaySum p hp
    have hpB : p ∈ polyEdgeSet2D P_bot :=
      hNoIntOverlap P_bot Q P_top tris_bot tris_in hSimpBot hInSqQ hPT_bot hPT_in hDisjInt_in
        (hPT_top.2.2.2.2.2 rfl) hSumBQT p ⟨hp.2, hp.1⟩
    exact ⟨hpQ, hpB, hInterQB p ⟨hpQ, hpB⟩⟩
  · intro p hp
    have hpQ : p ∈ polyEdgeSet2D Q :=
      hNoIntOverlap Q P_top P_bot tris_in tris_top hSimpQ hInSqTop hPT_in hPT_top hDisjInt_top
        (hPT_bot.2.2.2.2.2 rfl) hSumQTB p hp
    have hpT : p ∈ polyEdgeSet2D P_top :=
      hNoIntOverlap P_top Q P_bot tris_top tris_in hSimpTop hInSqQ hPT_top hPT_in hDisjInt_in
        (hPT_bot.2.2.2.2.2 rfl) hSumTQB p ⟨hp.2, hp.1⟩
    exact ⟨hpQ, hpT, hInterQT p ⟨hpQ, hpT⟩⟩
  · intro p hp
    have hpB : p ∈ polyEdgeSet2D P_bot :=
      hNoIntOverlap P_bot P_top Q tris_bot tris_top hSimpBot hInSqTop hPT_bot hPT_top hDisjInt_top
        (hPT_in.2.2.2.2.2 rfl) hSumBTQ p hp
    have hpT : p ∈ polyEdgeSet2D P_top :=
      hNoIntOverlap P_top P_bot Q tris_top tris_bot hSimpTop hInSqBot hPT_top hPT_bot hDisjInt_bot
        (hPT_in.2.2.2.2.2 rfl) hSumTBQ p ⟨hp.2, hp.1⟩
    exact ⟨hpB, hpT, hInterBT p ⟨hpB, hpT⟩⟩
  · intro p hpSq hpBdry
    exact ⟨hBdryBot p hpSq hpBdry, hBdryTop p hpSq hpBdry⟩


theorem paired_three_region_square_homeo_2d (hPoly2D : RelPolyHomeo2DSpec)
    (R₀ : ℝ) (d : ℕ) (Q₁ Q₂ : List (ℝ × ℝ))
    (tris_in₁ tris_bot₁ tris_top₁ tris_in₂ tris_bot₂ tris_top₂ :
      List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (hR₀ : 2 < R₀) (hd2 : 2 ≤ d) (hdM : d + 2 ≤ Q₁.length)
    (hLen : Q₁.length = Q₂.length)
    (hPart₁ : IsThreeRegionBridgePartition2D R₀ d Q₁ tris_in₁ tris_bot₁ tris_top₁)
    (hPart₂ : IsThreeRegionBridgePartition2D R₀ d Q₂ tris_in₂ tris_bot₂ tris_top₂) :
    ∃ (dom2D tgt2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (φ_ext φ_ext_inv : ℝ × ℝ → ℝ × ℝ),
      dom2D ≠ [] ∧
      dom2D.length = tgt2D.length ∧
      (∀ t ∈ dom2D, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) ∧
      (∀ u ∈ tgt2D, 0 < det2D (u.2.1 - u.1) (u.2.2 - u.1)) ∧
      List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) dom2D ∧
      List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂)) tgt2D ∧
      (⋃ t ∈ dom2D, triHull2D t) = closedSquare2 R₀ ∧
      (⋃ u ∈ tgt2D, triHull2D u) = closedSquare2 R₀ ∧
      (∀ k : Fin dom2D.length, ∀ hk : k.val < tgt2D.length,
        let d_t := dom2D[k.val]'k.isLt
        let u_t := tgt2D[k.val]'hk
        ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
          φ_ext (α • d_t.1 + β • d_t.2.1 + γ • d_t.2.2) =
            α • u_t.1 + β • u_t.2.1 + γ • u_t.2.2 ∧
          φ_ext_inv (α • u_t.1 + β • u_t.2.1 + γ • u_t.2.2) =
            α • d_t.1 + β • d_t.2.1 + γ • d_t.2.2) ∧
      (∀ p : ℝ × ℝ, φ_ext_inv (φ_ext p) = p) ∧
      (∀ q : ℝ × ℝ, φ_ext (φ_ext_inv q) = q) ∧
      (∀ p : ℝ × ℝ, R₀ ≤ |p.1| ∨ R₀ ≤ |p.2| → φ_ext p = p ∧ φ_ext_inv p = p) ∧
      φ_ext '' polyEdgeSet2D Q₁ = polyEdgeSet2D Q₂ :=
by
  classical
  have hGetCongr : ∀ {α : Type} (L : List α) {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    intro α L i j hi hj hij
    subst hij
    rfl

  have hThreeHeadMem : ∀ {a₁ a₂ a₃ u v w : ℝ × ℝ},
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
      a₁ ∈ ({u, v, w} : Set (ℝ × ℝ)) →
      a₂ ∈ ({u, v, w} : Set (ℝ × ℝ)) →
      a₃ ∈ ({u, v, w} : Set (ℝ × ℝ)) →
      u ∈ ({a₁, a₂, a₃} : Set (ℝ × ℝ)) := by
    intro a₁ a₂ a₃ u v w h12 h13 h23 hm1 hm2 hm3
    by_contra hnu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnu hm1 hm2 hm3
    rcases hnu with ⟨hu1, hu2, hu3⟩
    rcases hm1 with h1 | h1 | h1
    · exact hu1 h1.symm
    · rcases hm2 with h2 | h2 | h2
      · exact hu2 h2.symm
      · exact h12 (h1.trans h2.symm)
      · rcases hm3 with h3 | h3 | h3
        · exact hu3 h3.symm
        · exact h13 (h1.trans h3.symm)
        · exact h23 (h2.trans h3.symm)
    · rcases hm2 with h2 | h2 | h2
      · exact hu2 h2.symm
      · rcases hm3 with h3 | h3 | h3
        · exact hu3 h3.symm
        · exact h23 (h2.trans h3.symm)
        · exact h13 (h1.trans h3.symm)
      · exact h12 (h1.trans h2.symm)

  have hSegSubTriEdges : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) {a b : ℝ × ℝ},
      a ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
      b ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
      segment ℝ a b ⊆ triEdges2D t := by
    intro t a b ha hb x hx
    unfold triEdges2D
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · rw [segment_same] at hx; rw [hx]; exact Or.inl (Or.inl (left_mem_segment ℝ _ _))
    · exact Or.inl (Or.inl hx)
    · rw [segment_symm] at hx; exact Or.inr hx
    · rw [segment_symm] at hx; exact Or.inl (Or.inl hx)
    · rw [segment_same] at hx; rw [hx]; exact Or.inl (Or.inr (left_mem_segment ℝ _ _))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
    · rw [segment_symm] at hx; exact Or.inl (Or.inr hx)
    · rw [segment_same] at hx; rw [hx]; exact Or.inr (left_mem_segment ℝ _ _)

  have hDisjIntEdge : ∀ (P : List (ℝ × ℝ)) (K : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      (∀ t ∈ K, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) →
      (∀ d₁ ∈ K, ∀ d₂ ∈ K,
        triHull2D d₁ ∩ triHull2D d₂ =
          convexHull ℝ (({d₁.1, d₁.2.1, d₁.2.2} : Set (ℝ × ℝ)) ∩ {d₂.1, d₂.2.1, d₂.2.2})) →
      (∀ i : Fin P.length, ∃ d₀ ∈ K,
        segment ℝ (P[i.val]'i.isLt)
          (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
          ({segment ℝ d₀.1 d₀.2.1, segment ℝ d₀.2.1 d₀.2.2, segment ℝ d₀.2.2 d₀.1} :
            Set (Set (ℝ × ℝ)))) →
      ∀ t ∈ K, Disjoint (triInt2D t) (polyEdgeSet2D P) := by
    intro P K hDet hConf hEdges t ht
    rw [Set.disjoint_left]
    intro z hzInt hzEdge
    rcases hzInt with ⟨hzHullT, hzNotEdgesT⟩
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hzEdge
    rcases hzEdge with ⟨i, hzSeg⟩
    obtain ⟨d₀, hd₀, hSegMem⟩ := hEdges i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hSegMem
    have hzHullD : z ∈ triHull2D d₀ := by
      unfold triHull2D
      rcases hSegMem with hEq | hEq | hEq <;>
        { rw [hEq] at hzSeg
          exact segment_subset_convexHull (by simp) (by simp) hzSeg }
    have hzInter : z ∈ convexHull ℝ
        (({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ∩ {d₀.1, d₀.2.1, d₀.2.2}) := by
      rw [← hConf t ht d₀ hd₀]
      exact ⟨hzHullT, hzHullD⟩
    have hpos : 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := hDet t ht
    have h12 : t.1 ≠ t.2.1 := by
      intro h; rw [h, sub_self] at hpos; simp [det2D] at hpos
    have h13 : t.1 ≠ t.2.2 := by
      intro h; rw [h, sub_self] at hpos; simp [det2D] at hpos
    have h23 : t.2.1 ≠ t.2.2 := by
      intro h; rw [h] at hpos; unfold det2D at hpos; linarith
    let V_d₀ : Set (ℝ × ℝ) := {d₀.1, d₀.2.1, d₀.2.2}
    let V_t : Set (ℝ × ℝ) := {t.1, t.2.1, t.2.2}
    by_cases hm1 : t.1 ∈ V_d₀
    · by_cases hm2 : t.2.1 ∈ V_d₀
      · by_cases hm3 : t.2.2 ∈ V_d₀
        · have hd1 : d₀.1 ∈ V_t := hThreeHeadMem h12 h13 h23 hm1 hm2 hm3
          have hPerm2 : V_d₀ = {d₀.2.1, d₀.2.2, d₀.1} := by
            ext x; simp [V_d₀]; tauto
          have hd2 : d₀.2.1 ∈ V_t :=
            hThreeHeadMem h12 h13 h23 (hPerm2 ▸ hm1) (hPerm2 ▸ hm2) (hPerm2 ▸ hm3)
          have hPerm3 : V_d₀ = {d₀.2.2, d₀.1, d₀.2.1} := by
            ext x; simp [V_d₀]; tauto
          have hd3 : d₀.2.2 ∈ V_t :=
            hThreeHeadMem h12 h13 h23 (hPerm3 ▸ hm1) (hPerm3 ▸ hm2) (hPerm3 ▸ hm3)
          rcases hSegMem with hEq | hEq | hEq
          · rw [hEq] at hzSeg; exact hzNotEdgesT (hSegSubTriEdges t hd1 hd2 hzSeg)
          · rw [hEq] at hzSeg; exact hzNotEdgesT (hSegSubTriEdges t hd2 hd3 hzSeg)
          · rw [hEq] at hzSeg; exact hzNotEdgesT (hSegSubTriEdges t hd3 hd1 hzSeg)
        · have hSub : V_t ∩ V_d₀ ⊆ {t.1, t.2.1} := by
            intro x hx
            rcases hx.1 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hx.2 hm3
          have hzP : z ∈ segment ℝ t.1 t.2.1 := by
            rw [← convexHull_pair]; exact convexHull_mono hSub hzInter
          exact hzNotEdgesT (hSegSubTriEdges t (by simp) (by simp) hzP)
      · have hSub : V_t ∩ V_d₀ ⊆ {t.1, t.2.2} := by
          intro x hx
          rcases hx.1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hx.2 hm2
          · exact Or.inr rfl
        have hzP : z ∈ segment ℝ t.1 t.2.2 := by
          rw [← convexHull_pair]; exact convexHull_mono hSub hzInter
        exact hzNotEdgesT (hSegSubTriEdges t (by simp) (by simp) hzP)
    · have hSub : V_t ∩ V_d₀ ⊆ {t.2.1, t.2.2} := by
        intro x hx
        rcases hx.1 with rfl | rfl | rfl
        · exact absurd hx.2 hm1
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hzP : z ∈ segment ℝ t.2.1 t.2.2 := by
        rw [← convexHull_pair]; exact convexHull_mono hSub hzInter
      exact hzNotEdgesT (hSegSubTriEdges t (by simp) (by simp) hzP)

  have hMeshAppend : ∀ (Q : List (ℝ × ℝ))
      (tris_in tris_bot tris_top K_in K_bot K_top :
        List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsThreeRegionBridgePartition2D R₀ d Q tris_in tris_bot tris_top →
      K_in ≠ [] →
      (∀ t ∈ K_in, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) →
      (∀ t ∈ K_bot, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) →
      (∀ t ∈ K_top, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) →
      List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) K_in →
      List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) K_bot →
      List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) K_top →
      (⋃ t ∈ K_in, triHull2D t) = (⋃ t ∈ tris_in, triHull2D t) →
      (⋃ t ∈ K_bot, triHull2D t) = (⋃ t ∈ tris_bot, triHull2D t) →
      (⋃ t ∈ K_top, triHull2D t) = (⋃ t ∈ tris_top, triHull2D t) →
      (∀ d₁ ∈ K_in, ∀ d₂ ∈ K_in,
        triHull2D d₁ ∩ triHull2D d₂ =
          convexHull ℝ (({d₁.1, d₁.2.1, d₁.2.2} : Set (ℝ × ℝ)) ∩ {d₂.1, d₂.2.1, d₂.2.2})) →
      (∀ i : Fin Q.length, ∃ d₀ ∈ K_in,
        segment ℝ (Q[i.val]'i.isLt)
          (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
          ({segment ℝ d₀.1 d₀.2.1, segment ℝ d₀.2.1 d₀.2.2, segment ℝ d₀.2.2 d₀.1} :
            Set (Set (ℝ × ℝ)))) →
      (∀ d₁ ∈ K_bot, ∀ d₂ ∈ K_bot,
        triHull2D d₁ ∩ triHull2D d₂ =
          convexHull ℝ (({d₁.1, d₁.2.1, d₁.2.2} : Set (ℝ × ℝ)) ∩ {d₂.1, d₂.2.1, d₂.2.2})) →
      (∀ i : Fin (mkBridgeBot2D R₀ Q d).length, ∃ d₀ ∈ K_bot,
        segment ℝ ((mkBridgeBot2D R₀ Q d)[i.val]'i.isLt)
          ((mkBridgeBot2D R₀ Q d)[(i.val + 1) % (mkBridgeBot2D R₀ Q d).length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt i.isLt))) ∈
          ({segment ℝ d₀.1 d₀.2.1, segment ℝ d₀.2.1 d₀.2.2, segment ℝ d₀.2.2 d₀.1} :
            Set (Set (ℝ × ℝ)))) →
      let K_all := K_in ++ K_bot ++ K_top
      K_all ≠ [] ∧
      (∀ t ∈ K_all, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) ∧
      List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) K_all ∧
      (⋃ t ∈ K_all, triHull2D t) = closedSquare2 R₀ := by
    intro Q tris_in tris_bot tris_top K_in K_bot K_top hPart hNeIn
      hDetIn hDetBot hDetTop hPWIn hPWBot hPWTop hCarIn hCarBot hCarTop
      hConfIn hEdgesIn hConfBot hEdgesBot
    obtain ⟨_, _, _, _, _, _, hCovSq, _, hInterIB, hInterIT, hInterBT, _⟩ := hPart
    have hDisjInQ := hDisjIntEdge Q K_in hDetIn hConfIn hEdgesIn
    have hDisjBotP := hDisjIntEdge (mkBridgeBot2D R₀ Q d) K_bot hDetBot hConfBot hEdgesBot
    have hMemCar : ∀ {K : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))} {t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)}
        {z : ℝ × ℝ}, t ∈ K → z ∈ triInt2D t → z ∈ ⋃ s ∈ K, triHull2D s := by
      intro K t z ht hz
      exact Set.mem_biUnion ht hz.1
    have hPW_IB : List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂))
        (K_in ++ K_bot) := by
      rw [List.pairwise_append]
      refine ⟨hPWIn, hPWBot, fun t₁ ht₁ t₂ ht₂ => ?_⟩
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      have hz_in : z ∈ ⋃ s ∈ tris_in, triHull2D s := hCarIn ▸ hMemCar ht₁ hz₁
      have hz_bot : z ∈ ⋃ s ∈ tris_bot, triHull2D s := hCarBot ▸ hMemCar ht₂ hz₂
      have hzQ : z ∈ polyEdgeSet2D Q := (hInterIB z ⟨hz_in, hz_bot⟩).1
      exact Set.disjoint_left.mp (hDisjInQ t₁ ht₁) hz₁ hzQ
    have hPW_All : List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂))
        (K_in ++ K_bot ++ K_top) := by
      rw [List.pairwise_append]
      refine ⟨hPW_IB, hPWTop, fun t₁ ht₁ t₂ ht₂ => ?_⟩
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      have hz_top : z ∈ ⋃ s ∈ tris_top, triHull2D s := hCarTop ▸ hMemCar ht₂ hz₂
      rcases List.mem_append.mp ht₁ with htIn | htBot
      · have hz_in : z ∈ ⋃ s ∈ tris_in, triHull2D s := hCarIn ▸ hMemCar htIn hz₁
        have hzQ : z ∈ polyEdgeSet2D Q := (hInterIT z ⟨hz_in, hz_top⟩).1
        exact Set.disjoint_left.mp (hDisjInQ t₁ htIn) hz₁ hzQ
      · have hz_bot : z ∈ ⋃ s ∈ tris_bot, triHull2D s := hCarBot ▸ hMemCar htBot hz₁
        have hzP : z ∈ polyEdgeSet2D (mkBridgeBot2D R₀ Q d) :=
          (hInterBT z ⟨hz_bot, hz_top⟩).1
        exact Set.disjoint_left.mp (hDisjBotP t₁ htBot) hz₁ hzP
    refine ⟨List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hNeIn _) _,
      ?_, hPW_All, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with htIB | htTop
      · rcases List.mem_append.mp htIB with htIn | htBot
        · exact hDetIn t htIn
        · exact hDetBot t htBot
      · exact hDetTop t htTop
    · have hUnionEq : (⋃ t ∈ K_in ++ K_bot ++ K_top, triHull2D t) =
          (⋃ t ∈ K_in, triHull2D t) ∪ (⋃ t ∈ K_bot, triHull2D t) ∪ (⋃ t ∈ K_top, triHull2D t) := by
        ext p
        simp only [Set.mem_iUnion, Set.mem_union, List.mem_append]
        constructor
        · rintro ⟨t, (htIn | htBot) | htTop, hp⟩
          · exact Or.inl (Or.inl ⟨t, htIn, hp⟩)
          · exact Or.inl (Or.inr ⟨t, htBot, hp⟩)
          · exact Or.inr ⟨t, htTop, hp⟩
        · rintro ((⟨t, htIn, hp⟩ | ⟨t, htBot, hp⟩) | ⟨t, htTop, hp⟩)
          · exact ⟨t, Or.inl (Or.inl htIn), hp⟩
          · exact ⟨t, Or.inl (Or.inr htBot), hp⟩
          · exact ⟨t, Or.inr htTop, hp⟩
      rw [hUnionEq, hCarIn, hCarBot, hCarTop]
      exact hCovSq

  have hBotProps : ∀ (Q : List (ℝ × ℝ)), d + 2 ≤ Q.length →
      let P := mkBridgeBot2D R₀ Q d
      P.length = d + 5 ∧
      (∀ (h0 : 0 < P.length) (h1 : 1 < P.length) (h2 : 2 < P.length) (h3 : 3 < P.length),
        P[0]'h0 = (-R₀, 0) ∧ P[1]'h1 = (-R₀, -R₀) ∧
        P[2]'h2 = (R₀, -R₀) ∧ P[3]'h3 = (R₀, 0)) ∧
      (∀ (k : ℕ) (hk4 : 4 ≤ k) (hk : k < P.length) (hq : d + 4 - k < Q.length),
        P[k]'hk = Q[d + 4 - k]'hq) := by
    intro Q hQLen
    dsimp only
    have hpre : ([(-R₀, (0 : ℝ)), (-R₀, -R₀), (R₀, -R₀), (R₀, 0)] : List (ℝ × ℝ)).length = 4 := rfl
    have hLenTake : (Q.take (d + 1)).length = d + 1 := by
      rw [List.length_take]; omega
    have hLenP : (mkBridgeBot2D R₀ Q d).length = d + 5 := by
      unfold mkBridgeBot2D
      rw [List.length_append, hpre, List.length_reverse, hLenTake]
      omega
    refine ⟨hLenP, ?_, ?_⟩
    · intro h0 h1 h2 h3
      unfold mkBridgeBot2D at h0 h1 h2 h3 ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left (by rw [hpre]; decide)]; rfl
      · rw [List.getElem_append_left (by rw [hpre]; decide)]; rfl
      · rw [List.getElem_append_left (by rw [hpre]; decide)]; rfl
      · rw [List.getElem_append_left (by rw [hpre]; decide)]; rfl
    · intro k hk4 hk hq
      unfold mkBridgeBot2D at hk ⊢
      rw [List.getElem_append_right (by rw [hpre]; exact hk4)]
      rw [List.getElem_reverse, List.getElem_take]
      refine hGetCongr Q _ hq ?_
      rw [hpre, hLenTake]
      omega

  have hTopProps : ∀ (Q : List (ℝ × ℝ)), d + 2 ≤ Q.length →
      let P := mkBridgeTop2D R₀ Q d
      P.length = Q.length - d + 5 ∧
      (∀ (h0 : 0 < P.length) (h1 : 1 < P.length) (h2 : 2 < P.length) (h3 : 3 < P.length),
        P[0]'h0 = (R₀, 0) ∧ P[1]'h1 = (R₀, R₀) ∧
        P[2]'h2 = (-R₀, R₀) ∧ P[3]'h3 = (-R₀, 0)) ∧
      (∀ (k : ℕ) (hk4 : 4 ≤ k) (hk : k < P.length) (hM0 : 0 < Q.length),
        P[k]'hk = Q[(Q.length + 4 - k) % Q.length]'(Nat.mod_lt _ hM0)) := by
    intro Q hQLen
    dsimp only
    have hpre : ([(R₀, (0 : ℝ)), (R₀, R₀), (-R₀, R₀), (-R₀, 0)] : List (ℝ × ℝ)).length = 4 := rfl
    let ch := Q.drop d ++ Q.take 1
    have hLenDrop : (Q.drop d).length = Q.length - d := List.length_drop
    have hLenTake1 : (Q.take 1).length = 1 := by
      rw [List.length_take]; omega
    have hLenCh : ch.length = Q.length - d + 1 := by
      dsimp only [ch]; rw [List.length_append, hLenDrop, hLenTake1]
    have hChGet : ∀ (j : ℕ) (hj : j < ch.length) (hM0 : 0 < Q.length),
        ch[j]'hj = Q[(d + j) % Q.length]'(Nat.mod_lt _ hM0) := by
      intro j hj hM0
      by_cases hj_lt : j < (Q.drop d).length
      · dsimp only [ch] at hj ⊢
        rw [List.getElem_append_left hj_lt, List.getElem_drop]
        refine hGetCongr Q _ _ ?_
        have hdj : d + j < Q.length := by omega
        exact (Nat.mod_eq_of_lt hdj).symm
      · have hj_lt' : j < Q.length - d + 1 := hLenCh ▸ hj
        dsimp only [ch] at hj ⊢
        have hge : (Q.drop d).length ≤ j := Nat.le_of_not_lt hj_lt
        rw [List.getElem_append_right hge, List.getElem_take]
        refine hGetCongr Q _ _ ?_
        have hj_eq : j = Q.length - d := by omega
        have hdj_eq : d + j = Q.length := by omega
        rw [hdj_eq, Nat.mod_self]
        omega
    have hLenP : (mkBridgeTop2D R₀ Q d).length = Q.length - d + 5 := by
      unfold mkBridgeTop2D
      change ([((R₀ : ℝ), (0 : ℝ)), (R₀, R₀), (-R₀, R₀), (-R₀, 0)] ++ ch.reverse).length = _
      rw [List.length_append, hpre, List.length_reverse, hLenCh]
      omega
    refine ⟨hLenP, ?_, ?_⟩
    · intro h0 h1 h2 h3
      unfold mkBridgeTop2D at h0 h1 h2 h3 ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left (by rw [hpre]; decide)]; rfl
      · rw [List.getElem_append_left (by rw [hpre]; decide)]; rfl
      · rw [List.getElem_append_left (by rw [hpre]; decide)]; rfl
      · rw [List.getElem_append_left (by rw [hpre]; decide)]; rfl
    · intro k hk4 hk hM0
      have hk_ch : ch.length - 1 - (k - 4) < ch.length := by omega
      have hStep : (mkBridgeTop2D R₀ Q d)[k]'hk = ch[ch.length - 1 - (k - 4)]'hk_ch := by
        unfold mkBridgeTop2D at hk ⊢
        change ([((R₀ : ℝ), (0 : ℝ)), (R₀, R₀), (-R₀, R₀), (-R₀, 0)] ++ ch.reverse)[k]'hk = _
        rw [List.getElem_append_right (by rw [hpre]; exact hk4), List.getElem_reverse]
        exact hGetCongr ch _ _ (by rw [hpre])
      rw [hStep, hChGet _ hk_ch hM0]
      refine hGetCongr Q _ _ ?_
      congr 1
      omega

  have hEvalSegFwd : ∀ {P₁ P₂ : List (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ × ℝ},
      (∀ i : Fin P₁.length, ∀ hi₂ : i.val < P₂.length,
        ∀ hj₂ : (i.val + 1) % P₁.length < P₂.length,
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          φ ((1 - α) • (P₁[i.val]'i.isLt) +
              α • (P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
            (1 - α) • (P₂[i.val]'hi₂) + α • (P₂[(i.val + 1) % P₁.length]'hj₂)) →
      ∀ (k : ℕ) (hk₁ : k < P₁.length) (hk₂ : k < P₂.length)
        (hj₂ : (k + 1) % P₁.length < P₂.length) {a₁ b₁ a₂ b₂ : ℝ × ℝ},
        P₁[k]'hk₁ = a₁ →
        P₁[(k + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁)) = b₁ →
        P₂[k]'hk₂ = a₂ →
        P₂[(k + 1) % P₁.length]'hj₂ = b₂ →
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          φ ((1 - α) • a₁ + α • b₁) = (1 - α) • a₂ + α • b₂ := by
    intro P₁ P₂ φ hEdge k hk₁ hk₂ hj₂ a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ α hα
    rw [← ha₁, ← hb₁, ← ha₂, ← hb₂]
    exact hEdge ⟨k, hk₁⟩ hk₂ hj₂ α hα

  have hEvalSegRev : ∀ {P₁ P₂ : List (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ × ℝ},
      (∀ i : Fin P₁.length, ∀ hi₂ : i.val < P₂.length,
        ∀ hj₂ : (i.val + 1) % P₁.length < P₂.length,
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          φ ((1 - α) • (P₁[i.val]'i.isLt) +
              α • (P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
            (1 - α) • (P₂[i.val]'hi₂) + α • (P₂[(i.val + 1) % P₁.length]'hj₂)) →
      ∀ (k : ℕ) (hk₁ : k < P₁.length) (hk₂ : k < P₂.length)
        (hj₂ : (k + 1) % P₁.length < P₂.length) {a₁ b₁ a₂ b₂ : ℝ × ℝ},
        P₁[k]'hk₁ = b₁ →
        P₁[(k + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁)) = a₁ →
        P₂[k]'hk₂ = b₂ →
        P₂[(k + 1) % P₁.length]'hj₂ = a₂ →
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          φ ((1 - α) • a₁ + α • b₁) = (1 - α) • a₂ + α • b₂ := by
    intro P₁ P₂ φ hEdge k hk₁ hk₂ hj₂ a₁ b₁ a₂ b₂ hb₁ ha₁ hb₂ ha₂ α hα
    have h1α : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hSwap₁ : (1 - α) • a₁ + α • b₁ = (1 - (1 - α)) • b₁ + (1 - α) • a₁ := by
      rw [sub_sub_cancel, add_comm]
    have hSwap₂ : (1 - (1 - α)) • b₂ + (1 - α) • a₂ = (1 - α) • a₂ + α • b₂ := by
      rw [sub_sub_cancel, add_comm]
    rw [hSwap₁, hEvalSegFwd hEdge k hk₁ hk₂ hj₂ hb₁ ha₁ hb₂ ha₂ (1 - α) h1α, hSwap₂]

  have hPasteOneWay : ∀ (R_a R_b : List (ℝ × ℝ))
      (t_in t_bot t_top : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (f_in f_bot f_top : ℝ × ℝ → ℝ × ℝ),
      d + 2 ≤ R_a.length →
      R_a.length = R_b.length →
      IsThreeRegionBridgePartition2D R₀ d R_a t_in t_bot t_top →
      (∀ i : Fin R_a.length, ∀ hi₂ : i.val < R_b.length,
        ∀ hj₂ : (i.val + 1) % R_a.length < R_b.length,
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          f_in ((1 - α) • (R_a[i.val]'i.isLt) +
              α • (R_a[(i.val + 1) % R_a.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
            (1 - α) • (R_b[i.val]'hi₂) + α • (R_b[(i.val + 1) % R_a.length]'hj₂)) →
      (let P₁ := mkBridgeBot2D R₀ R_a d
       let P₂ := mkBridgeBot2D R₀ R_b d
       ∀ i : Fin P₁.length, ∀ hi₂ : i.val < P₂.length,
        ∀ hj₂ : (i.val + 1) % P₁.length < P₂.length,
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          f_bot ((1 - α) • (P₁[i.val]'i.isLt) +
              α • (P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
            (1 - α) • (P₂[i.val]'hi₂) + α • (P₂[(i.val + 1) % P₁.length]'hj₂)) →
      (let P₁ := mkBridgeTop2D R₀ R_a d
       let P₂ := mkBridgeTop2D R₀ R_b d
       ∀ i : Fin P₁.length, ∀ hi₂ : i.val < P₂.length,
        ∀ hj₂ : (i.val + 1) % P₁.length < P₂.length,
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          f_top ((1 - α) • (P₁[i.val]'i.isLt) +
              α • (P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
            (1 - α) • (P₂[i.val]'hi₂) + α • (P₂[(i.val + 1) % P₁.length]'hj₂)) →
      ∃ f_paste : ℝ × ℝ → ℝ × ℝ,
        Set.EqOn f_paste f_in (⋃ t ∈ t_in, triHull2D t) ∧
        Set.EqOn f_paste f_bot (⋃ t ∈ t_bot, triHull2D t) ∧
        Set.EqOn f_paste f_top (⋃ t ∈ t_top, triHull2D t) ∧
        (∀ p : ℝ × ℝ, p ∉ closedSquare2 R₀ → f_paste p = p) ∧
        (∀ p : ℝ × ℝ, R₀ ≤ |p.1| ∨ R₀ ≤ |p.2| → f_paste p = p) ∧
        f_paste '' polyEdgeSet2D R_a = polyEdgeSet2D R_b := by
    intro R_a R_b t_in t_bot t_top f_in f_bot f_top hdMa hLenAB hPartA hEdgeIn hEdgeBot hEdgeTop
    have hdMb : d + 2 ≤ R_b.length := hLenAB ▸ hdMa
    have hMa0 : 0 < R_a.length := by omega
    have hMb0 : 0 < R_b.length := by omega
    have hda : d < R_a.length := by omega
    have hdb : d < R_b.length := by omega
    obtain ⟨_, _, _, hPT_inA, _, _, hCovSqA, hBoundInA, hInterIB, hInterIT, hInterBT, hOuterBdry⟩ :=
      hPartA
    obtain ⟨hLenBotA, hOutBotA, hRevBotA⟩ := hBotProps R_a hdMa
    obtain ⟨hLenBotB, hOutBotB, hRevBotB⟩ := hBotProps R_b hdMb
    obtain ⟨hLenTopA, hOutTopA, hRevTopA⟩ := hTopProps R_a hdMa
    obtain ⟨hLenTopB, hOutTopB, hRevTopB⟩ := hTopProps R_b hdMb

    let D_in : Set (ℝ × ℝ) := ⋃ t ∈ t_in, triHull2D t
    let D_bot : Set (ℝ × ℝ) := ⋃ t ∈ t_bot, triHull2D t
    let D_top : Set (ℝ × ℝ) := ⋃ t ∈ t_top, triHull2D t

    have hAgreeIB : ∀ p ∈ D_in ∩ D_bot, f_in p = f_bot p := by
      intro p hp
      obtain ⟨_, _, m, hmd, hmSeg⟩ := hInterIB p hp
      have hm1a : m + 1 < R_a.length := by omega
      have hma : m < R_a.length := by omega
      have hm1b : m + 1 < R_b.length := by omega
      have hmb : m < R_b.length := by omega
      have hp_seg := hmSeg hm1a
      rw [segment_eq_image] at hp_seg
      rcases hp_seg with ⟨α, hα, rfl⟩
      have hModM : (m + 1) % R_a.length = m + 1 := Nat.mod_eq_of_lt hm1a
      have hValIn : f_in ((1 - α) • (R_a[m]'hma) + α • (R_a[m + 1]'hm1a)) =
          (1 - α) • (R_b[m]'hmb) + α • (R_b[m + 1]'hm1b) :=
        hEvalSegFwd hEdgeIn m hma hmb (by rw [hModM]; exact hm1b)
          rfl (hGetCongr R_a _ _ hModM) rfl (hGetCongr R_b _ _ hModM) α hα
      let k : ℕ := d + 3 - m
      have hk4 : 4 ≤ k := by dsimp only [k]; omega
      have hkA : k < (mkBridgeBot2D R₀ R_a d).length := by rw [hLenBotA]; dsimp only [k]; omega
      have hkB : k < (mkBridgeBot2D R₀ R_b d).length := by rw [hLenBotB]; dsimp only [k]; omega
      have hk1A : k + 1 < (mkBridgeBot2D R₀ R_a d).length := by rw [hLenBotA]; dsimp only [k]; omega
      have hk1B : (k + 1) % (mkBridgeBot2D R₀ R_a d).length < (mkBridgeBot2D R₀ R_b d).length := by
        rw [Nat.mod_eq_of_lt hk1A, hLenBotB]; dsimp only [k]; omega
      have hk_eqA : (mkBridgeBot2D R₀ R_a d)[k]'hkA = R_a[m + 1]'hm1a := by
        rw [hRevBotA k hk4 hkA (by omega)]; exact hGetCongr R_a _ _ (by dsimp [k]; omega)
      have hk1_eqA : (mkBridgeBot2D R₀ R_a d)[(k + 1) % (mkBridgeBot2D R₀ R_a d).length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt hkA)) = R_a[m]'hma := by
        have hEqIdx : (mkBridgeBot2D R₀ R_a d)[(k + 1) % (mkBridgeBot2D R₀ R_a d).length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt hkA)) = (mkBridgeBot2D R₀ R_a d)[k + 1]'hk1A :=
          hGetCongr _ _ _ (Nat.mod_eq_of_lt hk1A)
        rw [hEqIdx, hRevBotA (k + 1) (by omega) hk1A (by omega)]
        exact hGetCongr R_a _ _ (by dsimp [k]; omega)
      have hk_eqB : (mkBridgeBot2D R₀ R_b d)[k]'hkB = R_b[m + 1]'hm1b := by
        rw [hRevBotB k hk4 hkB (by omega)]; exact hGetCongr R_b _ _ (by dsimp [k]; omega)
      have hk1_eqB : (mkBridgeBot2D R₀ R_b d)[(k + 1) % (mkBridgeBot2D R₀ R_a d).length]'hk1B =
          R_b[m]'hmb := by
        have hk1B' : k + 1 < (mkBridgeBot2D R₀ R_b d).length := by rw [hLenBotB]; dsimp [k]; omega
        have hEqIdx : (mkBridgeBot2D R₀ R_b d)[(k + 1) % (mkBridgeBot2D R₀ R_a d).length]'hk1B =
            (mkBridgeBot2D R₀ R_b d)[k + 1]'hk1B' :=
          hGetCongr _ _ _ (Nat.mod_eq_of_lt hk1A)
        rw [hEqIdx, hRevBotB (k + 1) (by omega) hk1B' (by omega)]
        exact hGetCongr R_b _ _ (by dsimp [k]; omega)
      have hValBot : f_bot ((1 - α) • (R_a[m]'hma) + α • (R_a[m + 1]'hm1a)) =
          (1 - α) • (R_b[m]'hmb) + α • (R_b[m + 1]'hm1b) :=
        hEvalSegRev hEdgeBot k hkA hkB hk1B hk_eqA hk1_eqA hk_eqB hk1_eqB α hα
      exact hValIn.trans hValBot.symm

    have hAgreeIT : ∀ p ∈ D_in ∩ D_top, f_in p = f_top p := by
      intro p hp
      obtain ⟨_, _, m, hdm, hma, hmSeg⟩ := hInterIT p hp
      have hmb : m < R_b.length := by omega
      have hm1a_mod : (m + 1) % R_a.length < R_a.length := Nat.mod_lt _ hMa0
      have hm1b_mod : (m + 1) % R_a.length < R_b.length := by omega
      have hp_seg := hmSeg hma
      rw [segment_eq_image] at hp_seg
      rcases hp_seg with ⟨α, hα, rfl⟩
      have hValIn : f_in ((1 - α) • (R_a[m]'hma) + α • (R_a[(m + 1) % R_a.length]'hm1a_mod)) =
          (1 - α) • (R_b[m]'hmb) + α • (R_b[(m + 1) % R_a.length]'hm1b_mod) :=
        hEvalSegFwd hEdgeIn m hma hmb hm1b_mod rfl rfl rfl rfl α hα
      let k : ℕ := R_a.length + 3 - m
      have hk4 : 4 ≤ k := by dsimp only [k]; omega
      have hkA : k < (mkBridgeTop2D R₀ R_a d).length := by rw [hLenTopA]; dsimp only [k]; omega
      have hkB : k < (mkBridgeTop2D R₀ R_b d).length := by rw [hLenTopB, ← hLenAB]; dsimp only [k]; omega
      have hk1A : k + 1 < (mkBridgeTop2D R₀ R_a d).length := by rw [hLenTopA]; dsimp only [k]; omega
      have hk1B' : k + 1 < (mkBridgeTop2D R₀ R_b d).length := by
        rw [hLenTopB, ← hLenAB]; dsimp only [k]; omega
      have hk1B : (k + 1) % (mkBridgeTop2D R₀ R_a d).length < (mkBridgeTop2D R₀ R_b d).length := by
        rw [Nat.mod_eq_of_lt hk1A]; exact hk1B'
      have hk_eqA : (mkBridgeTop2D R₀ R_a d)[k]'hkA = R_a[(m + 1) % R_a.length]'hm1a_mod := by
        rw [hRevTopA k hk4 hkA hMa0]
        refine hGetCongr R_a _ _ ?_
        congr 1; dsimp [k]; omega
      have hk1_eqA : (mkBridgeTop2D R₀ R_a d)[(k + 1) % (mkBridgeTop2D R₀ R_a d).length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt hkA)) = R_a[m]'hma := by
        have hEqIdx : (mkBridgeTop2D R₀ R_a d)[(k + 1) % (mkBridgeTop2D R₀ R_a d).length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt hkA)) = (mkBridgeTop2D R₀ R_a d)[k + 1]'hk1A :=
          hGetCongr _ _ _ (Nat.mod_eq_of_lt hk1A)
        rw [hEqIdx, hRevTopA (k + 1) (by omega) hk1A hMa0]
        refine hGetCongr R_a _ _ ?_
        have hSub : R_a.length + 4 - (k + 1) = m := by dsimp [k]; omega
        rw [hSub, Nat.mod_eq_of_lt hma]
      have hk_eqB : (mkBridgeTop2D R₀ R_b d)[k]'hkB = R_b[(m + 1) % R_a.length]'hm1b_mod := by
        rw [hRevTopB k hk4 hkB hMb0]
        refine hGetCongr R_b _ _ ?_
        rw [← hLenAB]
        congr 1; dsimp [k]; omega
      have hk1_eqB : (mkBridgeTop2D R₀ R_b d)[(k + 1) % (mkBridgeTop2D R₀ R_a d).length]'hk1B =
          R_b[m]'hmb := by
        have hEqIdx : (mkBridgeTop2D R₀ R_b d)[(k + 1) % (mkBridgeTop2D R₀ R_a d).length]'hk1B =
            (mkBridgeTop2D R₀ R_b d)[k + 1]'hk1B' :=
          hGetCongr _ _ _ (Nat.mod_eq_of_lt hk1A)
        rw [hEqIdx, hRevTopB (k + 1) (by omega) hk1B' hMb0]
        refine hGetCongr R_b _ _ ?_
        have hSub : R_b.length + 4 - (k + 1) = m := by rw [← hLenAB]; dsimp [k]; omega
        rw [hSub, Nat.mod_eq_of_lt hmb]
      have hValTop : f_top ((1 - α) • (R_a[m]'hma) + α • (R_a[(m + 1) % R_a.length]'hm1a_mod)) =
          (1 - α) • (R_b[m]'hmb) + α • (R_b[(m + 1) % R_a.length]'hm1b_mod) :=
        hEvalSegRev hEdgeTop k hkA hkB hk1B hk_eqA hk1_eqA hk_eqB hk1_eqB α hα
      exact hValIn.trans hValTop.symm

    have hAgreeBT : ∀ p ∈ D_bot ∩ D_top, f_bot p = f_top p := by
      intro p hp
      have hBridges := (hInterBT p hp).2.2 hMa0 hda
      have h0BA : 0 < (mkBridgeBot2D R₀ R_a d).length := by rw [hLenBotA]; omega
      have h1BA : 1 < (mkBridgeBot2D R₀ R_a d).length := by rw [hLenBotA]; omega
      have h2BA : 2 < (mkBridgeBot2D R₀ R_a d).length := by rw [hLenBotA]; omega
      have h3BA : 3 < (mkBridgeBot2D R₀ R_a d).length := by rw [hLenBotA]; omega
      have h4BA : 4 < (mkBridgeBot2D R₀ R_a d).length := by rw [hLenBotA]; omega
      have h0BB : 0 < (mkBridgeBot2D R₀ R_b d).length := by rw [hLenBotB]; omega
      have h1BB : 1 < (mkBridgeBot2D R₀ R_b d).length := by rw [hLenBotB]; omega
      have h2BB : 2 < (mkBridgeBot2D R₀ R_b d).length := by rw [hLenBotB]; omega
      have h3BB : 3 < (mkBridgeBot2D R₀ R_b d).length := by rw [hLenBotB]; omega
      have h4BB : 4 < (mkBridgeBot2D R₀ R_b d).length := by rw [hLenBotB]; omega
      have h0TA : 0 < (mkBridgeTop2D R₀ R_a d).length := by rw [hLenTopA]; omega
      have h1TA : 1 < (mkBridgeTop2D R₀ R_a d).length := by rw [hLenTopA]; omega
      have h2TA : 2 < (mkBridgeTop2D R₀ R_a d).length := by rw [hLenTopA]; omega
      have h3TA : 3 < (mkBridgeTop2D R₀ R_a d).length := by rw [hLenTopA]; omega
      have h4TA : 4 < (mkBridgeTop2D R₀ R_a d).length := by rw [hLenTopA]; omega
      have h0TB : 0 < (mkBridgeTop2D R₀ R_b d).length := by rw [hLenTopB]; omega
      have h1TB : 1 < (mkBridgeTop2D R₀ R_b d).length := by rw [hLenTopB]; omega
      have h2TB : 2 < (mkBridgeTop2D R₀ R_b d).length := by rw [hLenTopB]; omega
      have h3TB : 3 < (mkBridgeTop2D R₀ R_b d).length := by rw [hLenTopB]; omega
      have h4TB : 4 < (mkBridgeTop2D R₀ R_b d).length := by rw [hLenTopB]; omega
      obtain ⟨hBA0, _, _, hBA3⟩ := hOutBotA h0BA h1BA h2BA h3BA
      obtain ⟨hBB0, _, _, hBB3⟩ := hOutBotB h0BB h1BB h2BB h3BB
      obtain ⟨hTA0, _, _, hTA3⟩ := hOutTopA h0TA h1TA h2TA h3TA
      obtain ⟨hTB0, _, _, hTB3⟩ := hOutTopB h0TB h1TB h2TB h3TB
      rcases hBridges with hpL | hpR
      · rw [segment_eq_image] at hpL
        rcases hpL with ⟨α, hα, rfl⟩
        have hMod3T : (3 + 1) % (mkBridgeTop2D R₀ R_a d).length = 4 := Nat.mod_eq_of_lt h4TA
        have hTA4 : (mkBridgeTop2D R₀ R_a d)[4]'h4TA = R_a[0]'hMa0 := by
          rw [hRevTopA 4 (by omega) h4TA hMa0]
          exact hGetCongr R_a _ _ (by simp [Nat.mod_self])
        have hTB4 : (mkBridgeTop2D R₀ R_b d)[4]'h4TB = R_b[0]'hMb0 := by
          rw [hRevTopB 4 (by omega) h4TB hMb0]
          exact hGetCongr R_b _ _ (by simp [Nat.mod_self])
        have hValTop : f_top ((1 - α) • (-R₀, (0 : ℝ)) + α • (R_a[0]'hMa0)) =
            (1 - α) • (-R₀, (0 : ℝ)) + α • (R_b[0]'hMb0) :=
          hEvalSegFwd hEdgeTop 3 h3TA h3TB (by rw [hMod3T]; exact h4TB) hTA3
            ((hGetCongr _ _ h4TA hMod3T).trans hTA4) hTB3
            ((hGetCongr _ _ h4TB hMod3T).trans hTB4) α hα
        have hd4A : d + 4 < (mkBridgeBot2D R₀ R_a d).length := by rw [hLenBotA]; omega
        have hd4B : d + 4 < (mkBridgeBot2D R₀ R_b d).length := by rw [hLenBotB]; omega
        have hModLastB : (d + 4 + 1) % (mkBridgeBot2D R₀ R_a d).length = 0 := by
          rw [hLenBotA]; exact Nat.mod_self (d + 5)
        have hBAd4 : (mkBridgeBot2D R₀ R_a d)[d + 4]'hd4A = R_a[0]'hMa0 := by
          rw [hRevBotA (d + 4) (by omega) hd4A (by omega)]
          exact hGetCongr R_a _ _ (by omega)
        have hBBd4 : (mkBridgeBot2D R₀ R_b d)[d + 4]'hd4B = R_b[0]'hMb0 := by
          rw [hRevBotB (d + 4) (by omega) hd4B (by omega)]
          exact hGetCongr R_b _ _ (by omega)
        have hValBot : f_bot ((1 - α) • (-R₀, (0 : ℝ)) + α • (R_a[0]'hMa0)) =
            (1 - α) • (-R₀, (0 : ℝ)) + α • (R_b[0]'hMb0) :=
          hEvalSegRev hEdgeBot (d + 4) hd4A hd4B (by rw [hModLastB]; exact h0BB) hBAd4
            ((hGetCongr _ _ h0BA hModLastB).trans hBA0) hBBd4
            ((hGetCongr _ _ h0BB hModLastB).trans hBB0) α hα
        exact hValBot.trans hValTop.symm
      · rw [segment_eq_image] at hpR
        rcases hpR with ⟨α, hα, rfl⟩
        let kLast : ℕ := R_a.length - d + 4
        have hkLA : kLast < (mkBridgeTop2D R₀ R_a d).length := by rw [hLenTopA]; dsimp [kLast]; omega
        have hkLB : kLast < (mkBridgeTop2D R₀ R_b d).length := by
          rw [hLenTopB, ← hLenAB]; dsimp [kLast]; omega
        have hModLastT : (kLast + 1) % (mkBridgeTop2D R₀ R_a d).length = 0 := by
          rw [hLenTopA]
          exact Nat.mod_self _
        have hTAkL : (mkBridgeTop2D R₀ R_a d)[kLast]'hkLA = R_a[d]'hda := by
          rw [hRevTopA kLast (by dsimp [kLast]; omega) hkLA hMa0]
          refine hGetCongr R_a _ _ ?_
          have hSub : R_a.length + 4 - kLast = d := by dsimp [kLast]; omega
          rw [hSub, Nat.mod_eq_of_lt hda]
        have hTBkL : (mkBridgeTop2D R₀ R_b d)[kLast]'hkLB = R_b[d]'hdb := by
          rw [hRevTopB kLast (by dsimp [kLast]; omega) hkLB hMb0]
          refine hGetCongr R_b _ _ ?_
          have hSub : R_b.length + 4 - kLast = d := by rw [← hLenAB]; dsimp [kLast]; omega
          rw [hSub, Nat.mod_eq_of_lt hdb]
        have hValTop : f_top ((1 - α) • (R_a[d]'hda) + α • (R₀, 0)) =
            (1 - α) • (R_b[d]'hdb) + α • (R₀, 0) :=
          hEvalSegFwd hEdgeTop kLast hkLA hkLB (by rw [hModLastT]; exact h0TB) hTAkL
            ((hGetCongr _ _ h0TA hModLastT).trans hTA0) hTBkL
            ((hGetCongr _ _ h0TB hModLastT).trans hTB0) α hα
        have hMod3B : (3 + 1) % (mkBridgeBot2D R₀ R_a d).length = 4 := Nat.mod_eq_of_lt h4BA
        have hBA4 : (mkBridgeBot2D R₀ R_a d)[4]'h4BA = R_a[d]'hda := by
          rw [hRevBotA 4 (by omega) h4BA (by omega)]
          exact hGetCongr R_a _ _ (by omega)
        have hBB4 : (mkBridgeBot2D R₀ R_b d)[4]'h4BB = R_b[d]'hdb := by
          rw [hRevBotB 4 (by omega) h4BB (by omega)]
          exact hGetCongr R_b _ _ (by omega)
        have hValBot : f_bot ((1 - α) • (R_a[d]'hda) + α • (R₀, 0)) =
            (1 - α) • (R_b[d]'hdb) + α • (R₀, 0) :=
          hEvalSegRev hEdgeBot 3 h3BA h3BB (by rw [hMod3B]; exact h4BB) hBA3
            ((hGetCongr _ _ h4BA hMod3B).trans hBA4) hBB3
            ((hGetCongr _ _ h4BB hMod3B).trans hBB4) α hα
        exact hValBot.trans hValTop.symm

    let f_paste : ℝ × ℝ → ℝ × ℝ := fun p =>
      if p ∈ D_in then f_in p
      else if p ∈ D_bot then f_bot p
      else if p ∈ D_top then f_top p
      else p

    have hEqIn : Set.EqOn f_paste f_in D_in := by
      intro p hp; dsimp only [f_paste]; simp only [hp, ↓reduceIte]
    have hEqBot : Set.EqOn f_paste f_bot D_bot := by
      intro p hp
      dsimp only [f_paste]
      by_cases hIn : p ∈ D_in
      · simp only [hIn, ↓reduceIte]; exact hAgreeIB p ⟨hIn, hp⟩
      · simp only [hIn, hp, ↓reduceIte]
    have hEqTop : Set.EqOn f_paste f_top D_top := by
      intro p hp
      dsimp only [f_paste]
      by_cases hIn : p ∈ D_in
      · simp only [hIn, ↓reduceIte]; exact hAgreeIT p ⟨hIn, hp⟩
      · by_cases hBot : p ∈ D_bot
        · simp only [hIn, hBot, ↓reduceIte]; exact hAgreeBT p ⟨hBot, hp⟩
        · simp only [hIn, hBot, hp, ↓reduceIte]

    have hOutCompl : ∀ p : ℝ × ℝ, p ∉ closedSquare2 R₀ → f_paste p = p := by
      intro p hpNotSq
      have hNotUnion : p ∉ D_in ∪ D_bot ∪ D_top := by rwa [hCovSqA]
      have hni : p ∉ D_in := fun h => hNotUnion (Or.inl (Or.inl h))
      have hnb : p ∉ D_bot := fun h => hNotUnion (Or.inl (Or.inr h))
      have hnt : p ∉ D_top := fun h => hNotUnion (Or.inr h)
      dsimp only [f_paste]
      simp only [hni, hnb, hnt, ↓reduceIte]

    have hOutPerim : ∀ p : ℝ × ℝ, R₀ ≤ |p.1| ∨ R₀ ≤ |p.2| → f_paste p = p := by
      intro p hpOut
      by_cases hpSq : p ∈ closedSquare2 R₀
      · have hBdryEq : |p.1| = R₀ ∨ |p.2| = R₀ := by
          rcases hpOut with h1 | h2
          · exact Or.inl (le_antisymm hpSq.1 h1)
          · exact Or.inr (le_antisymm hpSq.2 h2)
        have hNotIn : p ∉ D_in := by
          intro hIn
          obtain ⟨hb1, hb2⟩ := hBoundInA p hIn
          rcases hpOut with h1 | h2 <;> linarith
        have hpRegions : p ∈ D_in ∪ D_bot ∪ D_top := by rwa [hCovSqA]
        obtain ⟨hBdryBot, hBdryTop⟩ := hOuterBdry p hpSq hBdryEq
        have h0BA : 0 < (mkBridgeBot2D R₀ R_a d).length := by rw [hLenBotA]; omega
        have h1BA : 1 < (mkBridgeBot2D R₀ R_a d).length := by rw [hLenBotA]; omega
        have h2BA : 2 < (mkBridgeBot2D R₀ R_a d).length := by rw [hLenBotA]; omega
        have h3BA : 3 < (mkBridgeBot2D R₀ R_a d).length := by rw [hLenBotA]; omega
        have h0BB : 0 < (mkBridgeBot2D R₀ R_b d).length := by rw [hLenBotB]; omega
        have h1BB : 1 < (mkBridgeBot2D R₀ R_b d).length := by rw [hLenBotB]; omega
        have h2BB : 2 < (mkBridgeBot2D R₀ R_b d).length := by rw [hLenBotB]; omega
        have h3BB : 3 < (mkBridgeBot2D R₀ R_b d).length := by rw [hLenBotB]; omega
        have h0TA : 0 < (mkBridgeTop2D R₀ R_a d).length := by rw [hLenTopA]; omega
        have h1TA : 1 < (mkBridgeTop2D R₀ R_a d).length := by rw [hLenTopA]; omega
        have h2TA : 2 < (mkBridgeTop2D R₀ R_a d).length := by rw [hLenTopA]; omega
        have h3TA : 3 < (mkBridgeTop2D R₀ R_a d).length := by rw [hLenTopA]; omega
        have h0TB : 0 < (mkBridgeTop2D R₀ R_b d).length := by rw [hLenTopB]; omega
        have h1TB : 1 < (mkBridgeTop2D R₀ R_b d).length := by rw [hLenTopB]; omega
        have h2TB : 2 < (mkBridgeTop2D R₀ R_b d).length := by rw [hLenTopB]; omega
        have h3TB : 3 < (mkBridgeTop2D R₀ R_b d).length := by rw [hLenTopB]; omega
        obtain ⟨hBA0, hBA1, hBA2, hBA3⟩ := hOutBotA h0BA h1BA h2BA h3BA
        obtain ⟨hBB0, hBB1, hBB2, hBB3⟩ := hOutBotB h0BB h1BB h2BB h3BB
        obtain ⟨hTA0, hTA1, hTA2, hTA3⟩ := hOutTopA h0TA h1TA h2TA h3TA
        obtain ⟨hTB0, hTB1, hTB2, hTB3⟩ := hOutTopB h0TB h1TB h2TB h3TB
        rcases hpRegions with (hIn | hBot) | hTop
        · exact absurd hIn hNotIn
        · rw [hEqBot hBot]
          rcases hBdryBot hBot with hs | hs | hs
          · rw [segment_eq_image] at hs; rcases hs with ⟨α, hα, rfl⟩
            have hm : (0 + 1) % (mkBridgeBot2D R₀ R_a d).length = 1 := Nat.mod_eq_of_lt h1BA
            exact hEvalSegFwd hEdgeBot 0 h0BA h0BB (by rw [hm]; exact h1BB) hBA0
              ((hGetCongr _ _ h1BA hm).trans hBA1) hBB0 ((hGetCongr _ _ h1BB hm).trans hBB1) α hα
          · rw [segment_eq_image] at hs; rcases hs with ⟨α, hα, rfl⟩
            have hm : (1 + 1) % (mkBridgeBot2D R₀ R_a d).length = 2 := Nat.mod_eq_of_lt h2BA
            exact hEvalSegFwd hEdgeBot 1 h1BA h1BB (by rw [hm]; exact h2BB) hBA1
              ((hGetCongr _ _ h2BA hm).trans hBA2) hBB1 ((hGetCongr _ _ h2BB hm).trans hBB2) α hα
          · rw [segment_eq_image] at hs; rcases hs with ⟨α, hα, rfl⟩
            have hm : (2 + 1) % (mkBridgeBot2D R₀ R_a d).length = 3 := Nat.mod_eq_of_lt h3BA
            exact hEvalSegFwd hEdgeBot 2 h2BA h2BB (by rw [hm]; exact h3BB) hBA2
              ((hGetCongr _ _ h3BA hm).trans hBA3) hBB2 ((hGetCongr _ _ h3BB hm).trans hBB3) α hα
        · rw [hEqTop hTop]
          rcases hBdryTop hTop with hs | hs | hs
          · rw [segment_eq_image] at hs; rcases hs with ⟨α, hα, rfl⟩
            have hm : (0 + 1) % (mkBridgeTop2D R₀ R_a d).length = 1 := Nat.mod_eq_of_lt h1TA
            exact hEvalSegFwd hEdgeTop 0 h0TA h0TB (by rw [hm]; exact h1TB) hTA0
              ((hGetCongr _ _ h1TA hm).trans hTA1) hTB0 ((hGetCongr _ _ h1TB hm).trans hTB1) α hα
          · rw [segment_eq_image] at hs; rcases hs with ⟨α, hα, rfl⟩
            have hm : (1 + 1) % (mkBridgeTop2D R₀ R_a d).length = 2 := Nat.mod_eq_of_lt h2TA
            exact hEvalSegFwd hEdgeTop 1 h1TA h1TB (by rw [hm]; exact h2TB) hTA1
              ((hGetCongr _ _ h2TA hm).trans hTA2) hTB1 ((hGetCongr _ _ h2TB hm).trans hTB2) α hα
          · rw [segment_eq_image] at hs; rcases hs with ⟨α, hα, rfl⟩
            have hm : (2 + 1) % (mkBridgeTop2D R₀ R_a d).length = 3 := Nat.mod_eq_of_lt h3TA
            exact hEvalSegFwd hEdgeTop 2 h2TA h2TB (by rw [hm]; exact h3TB) hTA2
              ((hGetCongr _ _ h3TA hm).trans hTA3) hTB2 ((hGetCongr _ _ h3TB hm).trans hTB3) α hα
      · exact hOutCompl p hpSq

    have hImgPoly : f_paste '' polyEdgeSet2D R_a = polyEdgeSet2D R_b := by
      have hSubEdge : polyEdgeSet2D R_a ⊆ D_in := hPT_inA.2.2.2.1
      ext q
      constructor
      · rintro ⟨p, hpEdge, rfl⟩
        have hpEq : f_paste p = f_in p := hEqIn (hSubEdge hpEdge)
        rw [hpEq]
        simp only [polyEdgeSet2D, Set.mem_iUnion] at hpEdge ⊢
        rcases hpEdge with ⟨i, hpSeg⟩
        rw [segment_eq_image] at hpSeg
        rcases hpSeg with ⟨α, hα, rfl⟩
        have hiB : i.val < R_b.length := by omega
        have hjB : (i.val + 1) % R_a.length < R_b.length := by
          rw [← hLenAB]; exact Nat.mod_lt _ hMa0
        rw [hEdgeIn i hiB hjB α hα]
        refine ⟨⟨i.val, hiB⟩, ?_⟩
        rw [segment_eq_image]
        refine ⟨α, hα, ?_⟩
        have hIdx : R_b[(i.val + 1) % R_b.length]'(Nat.mod_lt _ hMb0) =
            R_b[(i.val + 1) % R_a.length]'hjB :=
          hGetCongr R_b _ _ (congrArg ((i.val + 1) % ·) hLenAB.symm)
        rw [hIdx]
      · intro hqEdge
        simp only [polyEdgeSet2D, Set.mem_iUnion] at hqEdge
        rcases hqEdge with ⟨i, hqSeg⟩
        rw [segment_eq_image] at hqSeg
        rcases hqSeg with ⟨α, hα, rfl⟩
        have hiA : i.val < R_a.length := by omega
        let iA : Fin R_a.length := ⟨i.val, hiA⟩
        let p : ℝ × ℝ :=
          (1 - α) • (R_a[iA.val]'iA.isLt) +
            α • (R_a[(iA.val + 1) % R_a.length]'(Nat.mod_lt _ hMa0))
        have hpEdge : p ∈ polyEdgeSet2D R_a := by
          simp only [polyEdgeSet2D, Set.mem_iUnion]
          refine ⟨iA, ?_⟩
          rw [segment_eq_image]
          exact ⟨α, hα, rfl⟩
        refine ⟨p, hpEdge, ?_⟩
        rw [hEqIn (hSubEdge hpEdge)]
        have hjB : (iA.val + 1) % R_a.length < R_b.length := by
          rw [← hLenAB]; exact Nat.mod_lt _ hMa0
        rw [hEdgeIn iA i.isLt hjB α hα]
        have hIdx : R_b[(iA.val + 1) % R_a.length]'hjB =
            R_b[(i.val + 1) % R_b.length]'(Nat.mod_lt _ hMb0) :=
          hGetCongr R_b _ _ (by dsimp [iA]; rw [hLenAB])
        rw [hIdx]

    exact ⟨f_paste, hEqIn, hEqBot, hEqTop, hOutCompl, hOutPerim, hImgPoly⟩

  let P_bot₁ := mkBridgeBot2D R₀ Q₁ d
  let P_bot₂ := mkBridgeBot2D R₀ Q₂ d
  let P_top₁ := mkBridgeTop2D R₀ Q₁ d
  let P_top₂ := mkBridgeTop2D R₀ Q₂ d
  have hLenBot : P_bot₁.length = P_bot₂.length := by
    simp [P_bot₁, P_bot₂, mkBridgeBot2D, hLen]
  have hLenTop : P_top₁.length = P_top₂.length := by
    simp [P_top₁, P_top₂, mkBridgeTop2D, hLen]

  obtain ⟨dom_in, tgt_in, φ_in, ψ_in, hNe_in, hLen_in, hDetD_in, hDetT_in,
      hPWD_in, hPWT_in, hConfD_in, hConfT_in, _, _, hEdgesD_in, hEdgesT_in,
      hCarD_in, hCarT_in, _, _, hMapsD_in, hMapsT_in, hLeft_in, hRight_in,
      hBary_in, hEdge_in⟩ :=
    hPoly2D.2 Q₁ Q₂ tris_in₁ tris_in₂ hPart₁.1 hPart₂.1 hLen
      hPart₁.2.2.2.1 hPart₂.2.2.2.1

  obtain ⟨dom_bot, tgt_bot, φ_bot, ψ_bot, _, hLen_bot, hDetD_bot, hDetT_bot,
      hPWD_bot, hPWT_bot, hConfD_bot, hConfT_bot, _, _, hEdgesD_bot, hEdgesT_bot,
      hCarD_bot, hCarT_bot, _, _, hMapsD_bot, hMapsT_bot, hLeft_bot, hRight_bot,
      hBary_bot, hEdge_bot⟩ :=
    hPoly2D.2 P_bot₁ P_bot₂ tris_bot₁ tris_bot₂ hPart₁.2.1 hPart₂.2.1 hLenBot
      hPart₁.2.2.2.2.1 hPart₂.2.2.2.2.1

  obtain ⟨dom_top, tgt_top, φ_top, ψ_top, _, hLen_top, hDetD_top, hDetT_top,
      hPWD_top, hPWT_top, _, _, _, _, _, _,
      hCarD_top, hCarT_top, _, _, hMapsD_top, hMapsT_top, hLeft_top, hRight_top,
      hBary_top, hEdge_top⟩ :=
    hPoly2D.2 P_top₁ P_top₂ tris_top₁ tris_top₂ hPart₁.2.2.1 hPart₂.2.2.1 hLenTop
      hPart₁.2.2.2.2.2.1 hPart₂.2.2.2.2.2.1

  have hNeT_in : tgt_in ≠ [] := by
    intro hNil
    apply hNe_in
    cases dom_in with
    | nil => rfl
    | cons _ _ => simp [hNil] at hLen_in

  let dom2D := dom_in ++ dom_bot ++ dom_top
  let tgt2D := tgt_in ++ tgt_bot ++ tgt_top
  have hLenDT : dom2D.length = tgt2D.length := by
    simp only [dom2D, tgt2D, List.length_append, hLen_in, hLen_bot, hLen_top]

  obtain ⟨hDomNe, hDomDet, hDomPW, hDomCov⟩ :=
    hMeshAppend Q₁ tris_in₁ tris_bot₁ tris_top₁ dom_in dom_bot dom_top hPart₁ hNe_in
      hDetD_in hDetD_bot hDetD_top hPWD_in hPWD_bot hPWD_top
      hCarD_in hCarD_bot hCarD_top hConfD_in hEdgesD_in hConfD_bot hEdgesD_bot

  obtain ⟨_, hTgtDet, hTgtPW, hTgtCov⟩ :=
    hMeshAppend Q₂ tris_in₂ tris_bot₂ tris_top₂ tgt_in tgt_bot tgt_top hPart₂ hNeT_in
      hDetT_in hDetT_bot hDetT_top hPWT_in hPWT_bot hPWT_top
      hCarT_in hCarT_bot hCarT_top hConfT_in hEdgesT_in hConfT_bot hEdgesT_bot

  have hInvEdge : ∀ {A₁ A₂ : List (ℝ × ℝ)} {X₁ : Set (ℝ × ℝ)} {φ ψ : ℝ × ℝ → ℝ × ℝ},
      A₁.length = A₂.length →
      polyEdgeSet2D A₁ ⊆ X₁ →
      (∀ p ∈ X₁, ψ (φ p) = p) →
      (∀ i : Fin A₁.length, ∀ hi₂ : i.val < A₂.length,
        ∀ hj₂ : (i.val + 1) % A₁.length < A₂.length,
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          φ ((1 - α) • (A₁[i.val]'i.isLt) +
              α • (A₁[(i.val + 1) % A₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
            (1 - α) • (A₂[i.val]'hi₂) + α • (A₂[(i.val + 1) % A₁.length]'hj₂)) →
      ∀ i : Fin A₂.length, ∀ hi₁ : i.val < A₁.length,
        ∀ hj₁ : (i.val + 1) % A₂.length < A₁.length,
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          ψ ((1 - α) • (A₂[i.val]'i.isLt) +
              α • (A₂[(i.val + 1) % A₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
            (1 - α) • (A₁[i.val]'hi₁) + α • (A₁[(i.val + 1) % A₂.length]'hj₁) := by
    intro A₁ A₂ X₁ φ ψ hLenA hSubA hLeftA hEdgeA i hi₁ hj₁ α hα
    let i₁ : Fin A₁.length := ⟨i.val, hi₁⟩
    have hj₁_mod : (i₁.val + 1) % A₁.length < A₁.length :=
      Nat.mod_lt _ (Nat.zero_lt_of_lt hi₁)
    have hj₂_mod : (i₁.val + 1) % A₁.length < A₂.length := by
      rw [← hLenA]; exact hj₁_mod
    let p₁ : ℝ × ℝ := (1 - α) • (A₁[i₁.val]'i₁.isLt) + α • (A₁[(i₁.val + 1) % A₁.length]'hj₁_mod)
    have hp₁_edge : p₁ ∈ polyEdgeSet2D A₁ := by
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      refine ⟨i₁, ?_⟩
      rw [segment_eq_image]
      exact ⟨α, hα, rfl⟩
    have hφ_eq : φ p₁ =
        (1 - α) • (A₂[i.val]'i.isLt) +
          α • (A₂[(i.val + 1) % A₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
      dsimp only [p₁]
      rw [hEdgeA i₁ i.isLt hj₂_mod α hα]
      have hIdx : A₂[(i₁.val + 1) % A₁.length]'hj₂_mod =
          A₂[(i.val + 1) % A₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
        hGetCongr A₂ _ _ (by dsimp [i₁]; rw [hLenA])
      rw [hIdx]
    rw [← hφ_eq, hLeftA p₁ (hSubA hp₁_edge)]
    dsimp only [p₁, i₁]
    have hIdx₁ : A₁[(i.val + 1) % A₁.length]'hj₁_mod = A₁[(i.val + 1) % A₂.length]'hj₁ :=
      hGetCongr A₁ _ _ (by rw [hLenA])
    rw [hIdx₁]

  have hEdge_in_inv := hInvEdge hLen
    (hCarD_in.symm ▸ hPart₁.2.2.2.1.2.2.2.1) hLeft_in hEdge_in
  have hEdge_bot_inv := hInvEdge hLenBot
    (hCarD_bot.symm ▸ hPart₁.2.2.2.2.1.2.2.2.1) hLeft_bot hEdge_bot
  have hEdge_top_inv := hInvEdge hLenTop
    (hCarD_top.symm ▸ hPart₁.2.2.2.2.2.1.2.2.2.1) hLeft_top hEdge_top

  obtain ⟨φ_ext, hEq1_in, hEq1_bot, hEq1_top, hCompl₁, hOut₁, hImgPoly⟩ :=
    hPasteOneWay Q₁ Q₂ tris_in₁ tris_bot₁ tris_top₁ φ_in φ_bot φ_top
      hdM hLen hPart₁ hEdge_in hEdge_bot hEdge_top

  obtain ⟨φ_ext_inv, hEq2_in, hEq2_bot, hEq2_top, hCompl₂, hOut₂, _⟩ :=
    hPasteOneWay Q₂ Q₁ tris_in₂ tris_bot₂ tris_top₂ ψ_in ψ_bot ψ_top
      (by rw [← hLen]; exact hdM) hLen.symm hPart₂ hEdge_in_inv hEdge_bot_inv hEdge_top_inv

  have hLeftGlobal : ∀ p : ℝ × ℝ, φ_ext_inv (φ_ext p) = p := by
    intro p
    by_cases hpSq : p ∈ closedSquare2 R₀
    · have hpU : p ∈ (⋃ t ∈ tris_in₁, triHull2D t) ∪ (⋃ t ∈ tris_bot₁, triHull2D t) ∪
          (⋃ t ∈ tris_top₁, triHull2D t) := by
        rwa [hPart₁.2.2.2.2.2.2.1]
      rcases hpU with (hpIn | hpBot) | hpTop
      · have hpD : p ∈ ⋃ t ∈ dom_in, triHull2D t := hCarD_in.symm ▸ hpIn
        have hqT : φ_in p ∈ ⋃ u ∈ tgt_in, triHull2D u := hMapsD_in hpD
        rw [hEq1_in hpIn, hEq2_in (hCarT_in ▸ hqT), hLeft_in p hpD]
      · have hpD : p ∈ ⋃ t ∈ dom_bot, triHull2D t := hCarD_bot.symm ▸ hpBot
        have hqT : φ_bot p ∈ ⋃ u ∈ tgt_bot, triHull2D u := hMapsD_bot hpD
        rw [hEq1_bot hpBot, hEq2_bot (hCarT_bot ▸ hqT), hLeft_bot p hpD]
      · have hpD : p ∈ ⋃ t ∈ dom_top, triHull2D t := hCarD_top.symm ▸ hpTop
        have hqT : φ_top p ∈ ⋃ u ∈ tgt_top, triHull2D u := hMapsD_top hpD
        rw [hEq1_top hpTop, hEq2_top (hCarT_top ▸ hqT), hLeft_top p hpD]
    · rw [hCompl₁ p hpSq, hCompl₂ p hpSq]

  have hRightGlobal : ∀ q : ℝ × ℝ, φ_ext (φ_ext_inv q) = q := by
    intro q
    by_cases hqSq : q ∈ closedSquare2 R₀
    · have hqU : q ∈ (⋃ u ∈ tris_in₂, triHull2D u) ∪ (⋃ u ∈ tris_bot₂, triHull2D u) ∪
          (⋃ u ∈ tris_top₂, triHull2D u) := by
        rwa [hPart₂.2.2.2.2.2.2.1]
      rcases hqU with (hqIn | hqBot) | hqTop
      · have hqT : q ∈ ⋃ u ∈ tgt_in, triHull2D u := hCarT_in.symm ▸ hqIn
        have hpD : ψ_in q ∈ ⋃ t ∈ dom_in, triHull2D t := hMapsT_in hqT
        rw [hEq2_in hqIn, hEq1_in (hCarD_in ▸ hpD), hRight_in q hqT]
      · have hqT : q ∈ ⋃ u ∈ tgt_bot, triHull2D u := hCarT_bot.symm ▸ hqBot
        have hpD : ψ_bot q ∈ ⋃ t ∈ dom_bot, triHull2D t := hMapsT_bot hqT
        rw [hEq2_bot hqBot, hEq1_bot (hCarD_bot ▸ hpD), hRight_bot q hqT]
      · have hqT : q ∈ ⋃ u ∈ tgt_top, triHull2D u := hCarT_top.symm ▸ hqTop
        have hpD : ψ_top q ∈ ⋃ t ∈ dom_top, triHull2D t := hMapsT_top hqT
        rw [hEq2_top hqTop, hEq1_top (hCarD_top ▸ hpD), hRight_top q hqT]
    · rw [hCompl₂ q hqSq, hCompl₁ q hqSq]

  have hBaryMemHull : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) {α β γ : ℝ},
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • t.1 + β • t.2.1 + γ • t.2.2 ∈ triHull2D t := by
    intro t α β γ hα hβ hγ hsum
    unfold triHull2D
    have hv1 : t.1 ∈ convexHull ℝ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have hv2 : t.2.1 ∈ convexHull ℝ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have hv3 : t.2.2 ∈ convexHull ℝ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    rcases eq_or_lt_of_le (add_nonneg hβ hγ) with hs0 | hs_pos
    · have hβ0 : β = 0 := by linarith
      have hγ0 : γ = 0 := by linarith
      have hα1 : α = 1 := by linarith
      rw [hα1, hβ0, hγ0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      exact hv1
    · let s : ℝ := β + γ
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hq : (β / s) • t.2.1 + (γ / s) • t.2.2 ∈
          convexHull ℝ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) :=
        convex_convexHull ℝ _ hv2 hv3 (div_nonneg hβ (le_of_lt hs_pos))
          (div_nonneg hγ (le_of_lt hs_pos)) (by dsimp [s]; rw [← add_div, div_self hs_ne])
      have hp : α • t.1 + s • ((β / s) • t.2.1 + (γ / s) • t.2.2) ∈
          convexHull ℝ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) :=
        convex_convexHull ℝ _ hv1 hq hα (le_of_lt hs_pos) (by dsimp [s]; linarith)
      have hRew : α • t.1 + s • ((β / s) • t.2.1 + (γ / s) • t.2.2) =
          α • t.1 + β • t.2.1 + γ • t.2.2 := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne,
          mul_div_cancel₀ _ hs_ne, ← add_assoc]
      rwa [hRew] at hp

  have hlen_ibD : (dom_in ++ dom_bot).length = dom_in.length + dom_bot.length := List.length_append
  have hlen_ibT : (tgt_in ++ tgt_bot).length = tgt_in.length + tgt_bot.length := List.length_append

  have hBaryAll : ∀ k : Fin dom2D.length, ∀ hk : k.val < tgt2D.length,
      let d_t := dom2D[k.val]'k.isLt
      let u_t := tgt2D[k.val]'hk
      ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        φ_ext (α • d_t.1 + β • d_t.2.1 + γ • d_t.2.2) =
          α • u_t.1 + β • u_t.2.1 + γ • u_t.2.2 ∧
        φ_ext_inv (α • u_t.1 + β • u_t.2.1 + γ • u_t.2.2) =
          α • d_t.1 + β • d_t.2.1 + γ • d_t.2.2 := by
    intro k hk d_t u_t α β γ hα hβ hγ hsum
    have hFwd : φ_ext (α • d_t.1 + β • d_t.2.1 + γ • d_t.2.2) =
        α • u_t.1 + β • u_t.2.1 + γ • u_t.2.2 := by
      have hk_len : k.val < dom_in.length + dom_bot.length + dom_top.length := by
        simpa only [dom2D, List.length_append] using k.isLt
      by_cases h1 : k.val < dom_in.length
      · have h1T : k.val < tgt_in.length := by omega
        have h1IB : k.val < (dom_in ++ dom_bot).length := by omega
        have h1IB_T : k.val < (tgt_in ++ tgt_bot).length := by omega
        have hd_eq : d_t = dom_in[k.val]'h1 := by
          dsimp only [d_t, dom2D]
          rw [List.getElem_append_left h1IB, List.getElem_append_left h1]
        have hu_eq : u_t = tgt_in[k.val]'h1T := by
          dsimp only [u_t, tgt2D]
          rw [List.getElem_append_left h1IB_T, List.getElem_append_left h1T]
        have hpMem : α • d_t.1 + β • d_t.2.1 + γ • d_t.2.2 ∈ ⋃ t ∈ tris_in₁, triHull2D t := by
          rw [← hCarD_in]
          exact Set.mem_biUnion (hd_eq ▸ List.getElem_mem h1) (hBaryMemHull d_t hα hβ hγ hsum)
        rw [hEq1_in hpMem, hd_eq, hu_eq]
        exact (hBary_in ⟨k.val, h1⟩ h1T).2.2.2 α β γ hα hβ hγ hsum
      · by_cases h2 : k.val < dom_in.length + dom_bot.length
        · have hge1 : dom_in.length ≤ k.val := Nat.le_of_not_lt h1
          have hge1T : tgt_in.length ≤ k.val := by omega
          have h1IB : k.val < (dom_in ++ dom_bot).length := by omega
          have h1IB_T : k.val < (tgt_in ++ tgt_bot).length := by omega
          let j : ℕ := k.val - dom_in.length
          have hjD : j < dom_bot.length := by dsimp [j]; omega
          have hjT : j < tgt_bot.length := by omega
          have hd_eq : d_t = dom_bot[j]'hjD := by
            dsimp only [d_t, dom2D]
            rw [List.getElem_append_left h1IB, List.getElem_append_right hge1]
          have hu_eq : u_t = tgt_bot[j]'hjT := by
            dsimp only [u_t, tgt2D]
            rw [List.getElem_append_left h1IB_T, List.getElem_append_right hge1T]
            exact hGetCongr tgt_bot _ _ (by dsimp [j]; omega)
          have hpMem : α • d_t.1 + β • d_t.2.1 + γ • d_t.2.2 ∈ ⋃ t ∈ tris_bot₁, triHull2D t := by
            rw [← hCarD_bot]
            exact Set.mem_biUnion (hd_eq ▸ List.getElem_mem hjD) (hBaryMemHull d_t hα hβ hγ hsum)
          rw [hEq1_bot hpMem, hd_eq, hu_eq]
          exact (hBary_bot ⟨j, hjD⟩ hjT).2.2.2 α β γ hα hβ hγ hsum
        · have hge2 : (dom_in ++ dom_bot).length ≤ k.val := by omega
          have hge2T : (tgt_in ++ tgt_bot).length ≤ k.val := by omega
          let j : ℕ := k.val - (dom_in.length + dom_bot.length)
          have hjD : j < dom_top.length := by dsimp [j]; omega
          have hjT : j < tgt_top.length := by omega
          have hd_eq : d_t = dom_top[j]'hjD := by
            dsimp only [d_t, dom2D]
            rw [List.getElem_append_right hge2]
            exact hGetCongr dom_top _ _ (by dsimp [j]; omega)
          have hu_eq : u_t = tgt_top[j]'hjT := by
            dsimp only [u_t, tgt2D]
            rw [List.getElem_append_right hge2T]
            exact hGetCongr tgt_top _ _ (by dsimp [j]; omega)
          have hpMem : α • d_t.1 + β • d_t.2.1 + γ • d_t.2.2 ∈ ⋃ t ∈ tris_top₁, triHull2D t := by
            rw [← hCarD_top]
            exact Set.mem_biUnion (hd_eq ▸ List.getElem_mem hjD) (hBaryMemHull d_t hα hβ hγ hsum)
          rw [hEq1_top hpMem, hd_eq, hu_eq]
          exact (hBary_top ⟨j, hjD⟩ hjT).2.2.2 α β γ hα hβ hγ hsum
    refine ⟨hFwd, ?_⟩
    rw [← hFwd, hLeftGlobal]

  exact ⟨dom2D, tgt2D, φ_ext, φ_ext_inv, hDomNe, hLenDT, hDomDet, hTgtDet,
    hDomPW, hTgtPW, hDomCov, hTgtCov, hBaryAll, hLeftGlobal, hRightGlobal,
    fun p hp => ⟨hOut₁ p hp, hOut₂ p hp⟩, hImgPoly⟩


theorem centered_three_slab_tet_partition : (∀ (T S : Tet3), 0 < tetDet T →
      (∀ x : R3, x ∈ polyCellSet (tetCell T) ↔
        ∃ w₀ w₁ w₂ w₃ : ℝ,
          0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧
          w₀ + w₁ + w₂ + w₃ = 1 ∧
          x = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2) ∧
      (∀ w₀ w₁ w₂ w₃ : ℝ, w₀ + w₁ + w₂ + w₃ = 1 →
        tetAffineMap T S (w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2) =
          w₀ • S.1 + w₁ • S.2.1 + w₂ • S.2.2.1 + w₃ • S.2.2.2)) ∧
    ∀ (R₀ : ℝ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      0 < R₀ →
      tris ≠ [] →
      (∀ t ∈ tris, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) →
      List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) tris →
      (⋃ t ∈ tris, triHull2D t) = closedSquare2 R₀ →
      (∀ T ∈ nebBuildBox3DTets R₀ tris, 0 < tetDet T) ∧
      IsPolyCellPartition (box3D R₀ (-2) 2) ((nebBuildBox3DTets R₀ tris).map tetCell) :=
by
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hAddApp : ∀ (a b : R3) (i : Fin 3), (a + b) i = a i + b i := fun _ _ _ => rfl
  have hSubApp : ∀ (a b : R3) (i : Fin 3), (a - b) i = a i - b i := fun _ _ _ => rfl
  have hSmulApp : ∀ (r : ℝ) (a : R3) (i : Fin 3), (r • a) i = r * a i := fun _ _ _ => rfl
  have hExtR3 : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2; ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hInnerEq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring

  have hTetBaryAll : ∀ (T S : Tet3), 0 < tetDet T →
      (∀ x : R3, x ∈ polyCellSet (tetCell T) ↔
        0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x) ∧
      (∀ x : R3, x ∈ interior (polyCellSet (tetCell T)) ↔
        0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x) ∧
      (interior (polyCellSet (tetCell T))).Nonempty ∧
      (∀ (b₀ b₁ b₂ b₃ : ℝ), b₀ + b₁ + b₂ + b₃ = 1 →
        let x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
        tetBary0 T x = b₀ ∧ tetBary1 T x = b₁ ∧ tetBary2 T x = b₂ ∧ tetBary3 T x = b₃ ∧
        tetAffineMap T S x = b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2.1 + b₃ • S.2.2.2) ∧
      (∀ x : R3,
        x = tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
            tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2) := by
    intro T S hDT
    have hDT_ne : tetDet T ≠ 0 := ne_of_gt hDT
    have hVecCramer : ∀ (e₁ e₂ e₃ u : R3),
        inner ℝ (crossR3 e₂ e₃) u • e₁ +
        inner ℝ (crossR3 e₃ e₁) u • e₂ +
        inner ℝ (crossR3 e₁ e₂) u • e₃ = det3Vec e₁ e₂ e₃ • u := by
      intro e₁ e₂ e₃ u
      refine hExtR3 ?_ ?_ ?_ <;>
        { rw [hInnerEq, hInnerEq, hInnerEq]
          dsimp only [crossR3, det3Vec]
          simp only [hAddApp, hSmulApp, hMk0, hMk1, hMk2]
          ring }
    have hCramer11 : ∀ e₁ e₂ e₃ : R3, inner ℝ (crossR3 e₂ e₃) e₁ = det3Vec e₁ e₂ e₃ := by
      intro e₁ e₂ e₃; rw [hInnerEq]; dsimp only [crossR3, det3Vec]; rw [hMk0, hMk1, hMk2]; ring
    have hCramer12 : ∀ e₂ e₃ : R3, inner ℝ (crossR3 e₂ e₃) e₂ = 0 := by
      intro e₂ e₃; rw [hInnerEq]; dsimp only [crossR3]; rw [hMk0, hMk1, hMk2]; ring
    have hCramer13 : ∀ e₂ e₃ : R3, inner ℝ (crossR3 e₂ e₃) e₃ = 0 := by
      intro e₂ e₃; rw [hInnerEq]; dsimp only [crossR3]; rw [hMk0, hMk1, hMk2]; ring
    have hCramer22 : ∀ e₁ e₂ e₃ : R3, inner ℝ (crossR3 e₃ e₁) e₂ = det3Vec e₁ e₂ e₃ := by
      intro e₁ e₂ e₃; rw [hInnerEq]; dsimp only [crossR3, det3Vec]; rw [hMk0, hMk1, hMk2]; ring
    have hCramer33 : ∀ e₁ e₂ e₃ : R3, inner ℝ (crossR3 e₁ e₂) e₃ = det3Vec e₁ e₂ e₃ := by
      intro e₁ e₂ e₃; rw [hInnerEq]; dsimp only [crossR3, det3Vec]; rw [hMk0, hMk1, hMk2]; ring
    have hRecon : ∀ x : R3,
        x = tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
            tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 := by
      intro x
      have hc := hVecCramer (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) (x - T.1)
      have hc_div : (tetDet T)⁻¹ • (det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) • (x - T.1)) =
          x - T.1 := by
        change (tetDet T)⁻¹ • (tetDet T • (x - T.1)) = x - T.1
        exact inv_smul_smul₀ hDT_ne (x - T.1)
      rw [← hc] at hc_div
      have hCoord : ∀ i : Fin 3,
          x i = (tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
                 tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2) i := by
        intro i
        have hi := congrArg (fun v : R3 => v i) hc_div
        dsimp only [tetBary0, tetBary1, tetBary2, tetBary3,
          tetNormal1, tetNormal2, tetNormal3] at hi ⊢
        simp only [hAddApp, hSubApp, hSmulApp] at hi ⊢
        linarith [hi, show
          (1 - inner ℝ (crossR3 (T.2.2.1 - T.1) (T.2.2.2 - T.1)) (x - T.1) / tetDet T -
               inner ℝ (crossR3 (T.2.2.2 - T.1) (T.2.1 - T.1)) (x - T.1) / tetDet T -
               inner ℝ (crossR3 (T.2.1 - T.1) (T.2.2.1 - T.1)) (x - T.1) / tetDet T) * T.1 i +
          inner ℝ (crossR3 (T.2.2.1 - T.1) (T.2.2.2 - T.1)) (x - T.1) / tetDet T * T.2.1 i +
          inner ℝ (crossR3 (T.2.2.2 - T.1) (T.2.1 - T.1)) (x - T.1) / tetDet T * T.2.2.1 i +
          inner ℝ (crossR3 (T.2.1 - T.1) (T.2.2.1 - T.1)) (x - T.1) / tetDet T * T.2.2.2 i =
          T.1 i + (tetDet T)⁻¹ *
            (inner ℝ (crossR3 (T.2.2.1 - T.1) (T.2.2.2 - T.1)) (x - T.1) * (T.2.1 i - T.1 i) +
             inner ℝ (crossR3 (T.2.2.2 - T.1) (T.2.1 - T.1)) (x - T.1) * (T.2.2.1 i - T.1 i) +
             inner ℝ (crossR3 (T.2.1 - T.1) (T.2.2.1 - T.1)) (x - T.1) * (T.2.2.2 i - T.1 i))
          by ring]
      exact hExtR3 (hCoord 0) (hCoord 1) (hCoord 2)
    have hUniqueAff : ∀ (b₀ b₁ b₂ b₃ : ℝ), b₀ + b₁ + b₂ + b₃ = 1 →
        let x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
        tetBary0 T x = b₀ ∧ tetBary1 T x = b₁ ∧ tetBary2 T x = b₂ ∧ tetBary3 T x = b₃ ∧
        tetAffineMap T S x = b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2.1 + b₃ • S.2.2.2 := by
      intro b₀ b₁ b₂ b₃ hsum x
      have hx_sub : x - T.1 = b₁ • (T.2.1 - T.1) + b₂ • (T.2.2.1 - T.1) + b₃ • (T.2.2.2 - T.1) := by
        have hb₀ : b₀ = 1 - b₁ - b₂ - b₃ := by linarith
        refine hExtR3 ?_ ?_ ?_ <;>
          { dsimp only [x]; rw [hb₀]; simp only [hAddApp, hSubApp, hSmulApp]; ring }
      have hb1 : tetBary1 T x = b₁ := by
        dsimp only [tetBary1, tetNormal1, tetDet]
        rw [hx_sub, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right,
          hCramer11, hCramer12, hCramer13]
        simp only [mul_zero, add_zero]
        exact mul_div_cancel_right₀ b₁ hDT_ne
      have hb2 : tetBary2 T x = b₂ := by
        dsimp only [tetBary2, tetNormal2, tetDet]
        rw [hx_sub, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right,
          hCramer13, hCramer22, hCramer12]
        simp only [mul_zero, zero_add, add_zero]
        exact mul_div_cancel_right₀ b₂ hDT_ne
      have hb3 : tetBary3 T x = b₃ := by
        dsimp only [tetBary3, tetNormal3, tetDet]
        rw [hx_sub, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right,
          hCramer12, hCramer13, hCramer33]
        simp only [mul_zero, zero_add]
        exact mul_div_cancel_right₀ b₃ hDT_ne
      have hb0 : tetBary0 T x = b₀ := by
        dsimp only [tetBary0]; rw [hb1, hb2, hb3]; linarith
      have hAff : tetAffineMap T S x = b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2.1 + b₃ • S.2.2.2 := by
        have hEval : tetAffineMap T S x = S.1 + tetLinearPart T S (x - T.1) := by
          change tetLinearPart T S x + (S.1 - tetLinearPart T S T.1) =
            S.1 + tetLinearPart T S (x - T.1)
          rw [LinearMap.map_sub]
          abel
        have hLin : tetLinearPart T S (x - T.1) =
            tetBary1 T x • (S.2.1 - S.1) + tetBary2 T x • (S.2.2.1 - S.1) +
            tetBary3 T x • (S.2.2.2 - S.1) := rfl
        rw [hEval, hLin, hb1, hb2, hb3]
        have hb₀ : b₀ = 1 - b₁ - b₂ - b₃ := by linarith
        refine hExtR3 ?_ ?_ ?_ <;>
          { rw [hb₀]; simp only [hAddApp, hSubApp, hSmulApp]; ring }
      exact ⟨hb0, hb1, hb2, hb3, hAff⟩
    have hCellIff : ∀ x : R3, x ∈ polyCellSet (tetCell T) ↔
        0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x := by
      intro x
      simp only [polyCellSet, tetCell, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, inner_neg_left]
      have h1 : (-inner ℝ (tetNormal1 T) x ≤ -inner ℝ (tetNormal1 T) T.1) ↔ 0 ≤ tetBary1 T x := by
        dsimp only [tetBary1]
        rw [le_div_iff₀ hDT, zero_mul, inner_sub_right]
        constructor <;> intro h <;> linarith
      have h2 : (-inner ℝ (tetNormal2 T) x ≤ -inner ℝ (tetNormal2 T) T.1) ↔ 0 ≤ tetBary2 T x := by
        dsimp only [tetBary2]
        rw [le_div_iff₀ hDT, zero_mul, inner_sub_right]
        constructor <;> intro h <;> linarith
      have h3 : (-inner ℝ (tetNormal3 T) x ≤ -inner ℝ (tetNormal3 T) T.1) ↔ 0 ≤ tetBary3 T x := by
        dsimp only [tetBary3]
        rw [le_div_iff₀ hDT, zero_mul, inner_sub_right]
        constructor <;> intro h <;> linarith
      have h0 : (inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T) ↔
          0 ≤ tetBary0 T x := by
        have hsum_in : inner ℝ (tetNormal0 T) x - inner ℝ (tetNormal0 T) T.1 =
            (tetBary1 T x + tetBary2 T x + tetBary3 T x) * tetDet T := by
          rw [← inner_sub_right]
          dsimp only [tetNormal0, tetBary1, tetBary2, tetBary3]
          rw [inner_add_left, inner_add_left]
          field_simp [hDT_ne]
        dsimp only [tetBary0]
        constructor
        · intro h
          have hle : (tetBary1 T x + tetBary2 T x + tetBary3 T x) * tetDet T ≤ 1 * tetDet T := by
            linarith
          have hle1 : tetBary1 T x + tetBary2 T x + tetBary3 T x ≤ 1 :=
            le_of_mul_le_mul_right hle hDT
          linarith
        · intro h
          have hle1 : tetBary1 T x + tetBary2 T x + tetBary3 T x ≤ 1 := by linarith
          have hle : (tetBary1 T x + tetBary2 T x + tetBary3 T x) * tetDet T ≤ 1 * tetDet T :=
            mul_le_mul_of_nonneg_right hle1 (le_of_lt hDT)
          linarith
      rw [h1, h2, h3, h0]
      tauto
    have hCont1 : Continuous (tetBary1 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const (tetDet T)
    have hCont2 : Continuous (tetBary2 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const (tetDet T)
    have hCont3 : Continuous (tetBary3 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const (tetDet T)
    have hCont0 : Continuous (tetBary0 T) :=
      (((continuous_const.sub hCont1).sub hCont2).sub hCont3)
    let O_T : Set R3 :=
      {x : R3 | 0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x}
    have hOpen_O : IsOpen O_T :=
      (isOpen_lt continuous_const hCont0).inter
        ((isOpen_lt continuous_const hCont1).inter
          ((isOpen_lt continuous_const hCont2).inter (isOpen_lt continuous_const hCont3)))
    have hSub_O : O_T ⊆ polyCellSet (tetCell T) := by
      intro x ⟨h0, h1, h2, h3⟩
      exact (hCellIff x).mpr ⟨le_of_lt h0, le_of_lt h1, le_of_lt h2, le_of_lt h3⟩
    have hO_sub_int : O_T ⊆ interior (polyCellSet (tetCell T)) :=
      interior_maximal hSub_O hOpen_O
    let c_T : R3 := (1 / 4 : ℝ) • T.1 + (1 / 4 : ℝ) • T.2.1 +
      (1 / 4 : ℝ) • T.2.2.1 + (1 / 4 : ℝ) • T.2.2.2
    have hc_bary := hUniqueAff (1 / 4) (1 / 4) (1 / 4) (1 / 4) (by norm_num)
    have hc_in_O : c_T ∈ O_T := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hc_bary.1]; norm_num
      · rw [hc_bary.2.1]; norm_num
      · rw [hc_bary.2.2.1]; norm_num
      · rw [hc_bary.2.2.2.1]; norm_num
    have hNonempty : (interior (polyCellSet (tetCell T))).Nonempty :=
      ⟨c_T, hO_sub_int hc_in_O⟩
    have hIntIff : ∀ x : R3, x ∈ interior (polyCellSet (tetCell T)) ↔
        0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x := by
      intro x
      constructor
      · intro hx
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        have hPert : ∀ V : R3, ∃ δ : ℝ, 0 < δ ∧ x + δ • (c_T - V) ∈ polyCellSet (tetCell T) := by
          intro V
          let denom : ℝ := ‖c_T - V‖ + 1
          have hden_pos : 0 < denom := by dsimp only [denom]; linarith [norm_nonneg (c_T - V)]
          let δ : ℝ := (ε / 2) / denom
          have hδ_pos : 0 < δ := div_pos (by linarith) hden_pos
          refine ⟨δ, hδ_pos, interior_subset (hBall ?_)⟩
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hδ_pos)]
          have hle : δ * ‖c_T - V‖ ≤ ε / 2 := by
            dsimp only [δ]
            rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
            dsimp only [denom]
            nlinarith [norm_nonneg (c_T - V)]
          linarith
        have hx_rec := hRecon x
        have h0_pos : 0 < tetBary0 T x := by
          obtain ⟨δ, hδ, hmem⟩ := hPert T.1
          have hEq : x + δ • (c_T - T.1) =
              (tetBary0 T x - (3 / 4 : ℝ) * δ) • T.1 +
              (tetBary1 T x + (1 / 4 : ℝ) * δ) • T.2.1 +
              (tetBary2 T x + (1 / 4 : ℝ) * δ) • T.2.2.1 +
              (tetBary3 T x + (1 / 4 : ℝ) * δ) • T.2.2.2 := by
            refine hExtR3 ?_ ?_ ?_ <;>
              { conv_lhs => rw [hx_rec]
                dsimp only [c_T]
                simp only [hAddApp, hSubApp, hSmulApp]
                ring }
          have hSum : (tetBary0 T x - (3 / 4 : ℝ) * δ) + (tetBary1 T x + (1 / 4 : ℝ) * δ) +
              (tetBary2 T x + (1 / 4 : ℝ) * δ) + (tetBary3 T x + (1 / 4 : ℝ) * δ) = 1 := by
            dsimp only [tetBary0]; ring
          have hb := (hUniqueAff _ _ _ _ hSum).1
          rw [← hEq] at hb
          have hnn := ((hCellIff _).mp hmem).1
          linarith
        have h1_pos : 0 < tetBary1 T x := by
          obtain ⟨δ, hδ, hmem⟩ := hPert T.2.1
          have hEq : x + δ • (c_T - T.2.1) =
              (tetBary0 T x + (1 / 4 : ℝ) * δ) • T.1 +
              (tetBary1 T x - (3 / 4 : ℝ) * δ) • T.2.1 +
              (tetBary2 T x + (1 / 4 : ℝ) * δ) • T.2.2.1 +
              (tetBary3 T x + (1 / 4 : ℝ) * δ) • T.2.2.2 := by
            refine hExtR3 ?_ ?_ ?_ <;>
              { conv_lhs => rw [hx_rec]
                dsimp only [c_T]
                simp only [hAddApp, hSubApp, hSmulApp]
                ring }
          have hSum : (tetBary0 T x + (1 / 4 : ℝ) * δ) + (tetBary1 T x - (3 / 4 : ℝ) * δ) +
              (tetBary2 T x + (1 / 4 : ℝ) * δ) + (tetBary3 T x + (1 / 4 : ℝ) * δ) = 1 := by
            dsimp only [tetBary0]; ring
          have hb := (hUniqueAff _ _ _ _ hSum).2.1
          rw [← hEq] at hb
          have hnn := ((hCellIff _).mp hmem).2.1
          linarith
        have h2_pos : 0 < tetBary2 T x := by
          obtain ⟨δ, hδ, hmem⟩ := hPert T.2.2.1
          have hEq : x + δ • (c_T - T.2.2.1) =
              (tetBary0 T x + (1 / 4 : ℝ) * δ) • T.1 +
              (tetBary1 T x + (1 / 4 : ℝ) * δ) • T.2.1 +
              (tetBary2 T x - (3 / 4 : ℝ) * δ) • T.2.2.1 +
              (tetBary3 T x + (1 / 4 : ℝ) * δ) • T.2.2.2 := by
            refine hExtR3 ?_ ?_ ?_ <;>
              { conv_lhs => rw [hx_rec]
                dsimp only [c_T]
                simp only [hAddApp, hSubApp, hSmulApp]
                ring }
          have hSum : (tetBary0 T x + (1 / 4 : ℝ) * δ) + (tetBary1 T x + (1 / 4 : ℝ) * δ) +
              (tetBary2 T x - (3 / 4 : ℝ) * δ) + (tetBary3 T x + (1 / 4 : ℝ) * δ) = 1 := by
            dsimp only [tetBary0]; ring
          have hb := (hUniqueAff _ _ _ _ hSum).2.2.1
          rw [← hEq] at hb
          have hnn := ((hCellIff _).mp hmem).2.2.1
          linarith
        have h3_pos : 0 < tetBary3 T x := by
          obtain ⟨δ, hδ, hmem⟩ := hPert T.2.2.2
          have hEq : x + δ • (c_T - T.2.2.2) =
              (tetBary0 T x + (1 / 4 : ℝ) * δ) • T.1 +
              (tetBary1 T x + (1 / 4 : ℝ) * δ) • T.2.1 +
              (tetBary2 T x + (1 / 4 : ℝ) * δ) • T.2.2.1 +
              (tetBary3 T x - (3 / 4 : ℝ) * δ) • T.2.2.2 := by
            refine hExtR3 ?_ ?_ ?_ <;>
              { conv_lhs => rw [hx_rec]
                dsimp only [c_T]
                simp only [hAddApp, hSubApp, hSmulApp]
                ring }
          have hSum : (tetBary0 T x + (1 / 4 : ℝ) * δ) + (tetBary1 T x + (1 / 4 : ℝ) * δ) +
              (tetBary2 T x + (1 / 4 : ℝ) * δ) + (tetBary3 T x - (3 / 4 : ℝ) * δ) = 1 := by
            dsimp only [tetBary0]; ring
          have hb := (hUniqueAff _ _ _ _ hSum).2.2.2.1
          rw [← hEq] at hb
          have hnn := ((hCellIff _).mp hmem).2.2.2
          linarith
        exact ⟨h0_pos, h1_pos, h2_pos, h3_pos⟩
      · intro hx
        exact hO_sub_int hx
    exact ⟨hCellIff, hIntIff, hNonempty, hUniqueAff, hRecon⟩

  have hTri2DBary : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      (∀ p ∈ triHull2D t,
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          p = α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2) ∧
      (∀ α₀ α₁ α₂ β₀ β₁ β₂ : ℝ,
        α₀ + α₁ + α₂ = 1 → β₀ + β₁ + β₂ = 1 →
        α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2 = β₀ • t.1 + β₁ • t.2.1 + β₂ • t.2.2 →
        α₀ = β₀ ∧ α₁ = β₁ ∧ α₂ = β₂) ∧
      (∀ α₀ α₁ α₂ : ℝ,
        0 < α₀ → 0 < α₁ → 0 < α₂ → α₀ + α₁ + α₂ = 1 →
        let p := α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2
        p ∈ triInt2D t ∧
        ∀ R₀ : ℝ, 0 < R₀ →
          t.1 ∈ closedSquare2 R₀ → t.2.1 ∈ closedSquare2 R₀ → t.2.2 ∈ closedSquare2 R₀ →
          |p.1| < R₀ ∧ |p.2| < R₀) := by
    intro t hDet2
    have hDet2_ne : det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 := ne_of_gt hDet2
    have hHull : ∀ p ∈ triHull2D t,
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          p = α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2 := by
      let S_t : Set (ℝ × ℝ) := {p | ∃ α₀ α₁ α₂ : ℝ,
        0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
        p = α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2}
      have hSub : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆ S_t := by
        intro q hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨1, 0, 0, le_of_lt zero_lt_one, le_refl 0, le_refl 0, by ring, by simp only [one_smul, zero_smul, add_zero]⟩
        · exact ⟨0, 1, 0, le_refl 0, le_of_lt zero_lt_one, le_refl 0, by ring, by simp only [one_smul, zero_smul, zero_add, add_zero]⟩
        · exact ⟨0, 0, 1, le_refl 0, le_refl 0, le_of_lt zero_lt_one, by ring, by simp only [one_smul, zero_smul, zero_add]⟩
      have hConv : Convex ℝ S_t := by
        intro p hp q hq r s hr hs hrs
        rcases hp with ⟨α₀, α₁, α₂, hα0, hα1, hα2, hαs, rfl⟩
        rcases hq with ⟨β₀, β₁, β₂, hβ0, hβ1, hβ2, hβs, rfl⟩
        refine ⟨r * α₀ + s * β₀, r * α₁ + s * β₁, r * α₂ + s * β₂,
          add_nonneg (mul_nonneg hr hα0) (mul_nonneg hs hβ0),
          add_nonneg (mul_nonneg hr hα1) (mul_nonneg hs hβ1),
          add_nonneg (mul_nonneg hr hα2) (mul_nonneg hs hβ2),
          by nlinarith, ?_⟩
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      exact fun p hp => convexHull_min hSub hConv hp
    have hUniq : ∀ α₀ α₁ α₂ β₀ β₁ β₂ : ℝ,
        α₀ + α₁ + α₂ = 1 → β₀ + β₁ + β₂ = 1 →
        α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2 = β₀ • t.1 + β₁ • t.2.1 + β₂ • t.2.2 →
        α₀ = β₀ ∧ α₁ = β₁ ∧ α₂ = β₂ := by
      intro α₀ α₁ α₂ β₀ β₁ β₂ hαs hβs hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      have hd1 : (α₁ - β₁) * det2D (t.2.1 - t.1) (t.2.2 - t.1) = 0 := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
        have hα0 : α₀ = 1 - α₁ - α₂ := by linarith
        have hβ0 : β₀ = 1 - β₁ - β₂ := by linarith
        rw [hα0, hβ0] at h1 h2
        linear_combination (t.2.2.2 - t.1.2) * h1 - (t.2.2.1 - t.1.1) * h2
      have hd2 : (α₂ - β₂) * det2D (t.2.1 - t.1) (t.2.2 - t.1) = 0 := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
        have hα0 : α₀ = 1 - α₁ - α₂ := by linarith
        have hβ0 : β₀ = 1 - β₁ - β₂ := by linarith
        rw [hα0, hβ0] at h1 h2
        linear_combination (t.2.1.1 - t.1.1) * h2 - (t.2.1.2 - t.1.2) * h1
      have he1 : α₁ - β₁ = 0 := (mul_eq_zero.mp hd1).resolve_right hDet2_ne
      have he2 : α₂ - β₂ = 0 := (mul_eq_zero.mp hd2).resolve_right hDet2_ne
      exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨hHull, hUniq, ?_⟩
    intro α₀ α₁ α₂ hα0 hα1 hα2 hαs p
    have hp_hull : p ∈ triHull2D t := by
      have ha : t.1 ∈ triHull2D t := subset_convexHull ℝ _ (Or.inl rfl)
      have hb : t.2.1 ∈ triHull2D t := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
      have hc : t.2.2 ∈ triHull2D t := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
      let s := α₁ + α₂
      have hs_pos : 0 < s := by dsimp only [s]; linarith
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      let q := (α₁ / s) • t.2.1 + (α₂ / s) • t.2.2
      have hq : q ∈ triHull2D t :=
        (convex_convexHull ℝ _) hb hc (div_nonneg (le_of_lt hα1) (le_of_lt hs_pos))
          (div_nonneg (le_of_lt hα2) (le_of_lt hs_pos))
          (by dsimp only [s]; field_simp [hs_ne])
      have hpq : α₀ • t.1 + s • q ∈ triHull2D t :=
        (convex_convexHull ℝ _) ha hq (le_of_lt hα0) (le_of_lt hs_pos)
          (by dsimp only [s]; linarith)
      have hp_eq : α₀ • t.1 + s • q = p := by
        dsimp only [p, q]
        ext <;> { simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]; field_simp [hs_ne]; ring }
      rwa [← hp_eq]
    have hp_not_ed : p ∉ triEdges2D t := by
      rintro ((hseg | hseg) | hseg)
      · rw [segment_eq_image] at hseg
        rcases hseg with ⟨θ, ⟨hθ0, hθ1⟩, hθeq⟩
        have hEq : α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2 =
            (1 - θ) • t.1 + θ • t.2.1 + (0 : ℝ) • t.2.2 := by
          dsimp only [p] at hθeq; rw [← hθeq]; simp only [zero_smul, add_zero]
        have hu := (hUniq α₀ α₁ α₂ (1 - θ) θ 0 hαs (by ring) hEq).2.2
        linarith
      · rw [segment_eq_image] at hseg
        rcases hseg with ⟨θ, ⟨hθ0, hθ1⟩, hθeq⟩
        have hEq : α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2 =
            (0 : ℝ) • t.1 + (1 - θ) • t.2.1 + θ • t.2.2 := by
          dsimp only [p] at hθeq; rw [← hθeq]; simp only [zero_smul, zero_add]
        have hu := (hUniq α₀ α₁ α₂ 0 (1 - θ) θ hαs (by ring) hEq).1
        linarith
      · rw [segment_eq_image] at hseg
        rcases hseg with ⟨θ, ⟨hθ0, hθ1⟩, hθeq⟩
        have hEq : α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2 =
            θ • t.1 + (0 : ℝ) • t.2.1 + (1 - θ) • t.2.2 := by
          dsimp only [p] at hθeq; rw [← hθeq]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have hu := (hUniq α₀ α₁ α₂ θ 0 (1 - θ) hαs (by ring) hEq).2.1
        linarith
    refine ⟨⟨hp_hull, hp_not_ed⟩, ?_⟩
    intro R₀ _hR₀ ht1 ht2 ht3
    obtain ⟨ha1, ha2⟩ := ht1
    obtain ⟨hb1, hb2⟩ := ht2
    obtain ⟨hc1, hc2⟩ := ht3
    rcases abs_le.mp ha1 with ⟨ha1_lo, ha1_hi⟩
    rcases abs_le.mp ha2 with ⟨ha2_lo, ha2_hi⟩
    rcases abs_le.mp hb1 with ⟨hb1_lo, hb1_hi⟩
    rcases abs_le.mp hb2 with ⟨hb2_lo, hb2_hi⟩
    rcases abs_le.mp hc1 with ⟨hc1_lo, hc1_hi⟩
    rcases abs_le.mp hc2 with ⟨hc2_lo, hc2_hi⟩
    have hp1 : p.1 = α₀ * t.1.1 + α₁ * t.2.1.1 + α₂ * t.2.2.1 := by
      dsimp only [p]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have hp2 : p.2 = α₀ * t.1.2 + α₁ * t.2.1.2 + α₂ * t.2.2.2 := by
      dsimp only [p]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    refine ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
    · by_contra hle
      have heq_a : t.1.1 = -R₀ := by nlinarith
      have heq_b : t.2.1.1 = -R₀ := by nlinarith
      have heq_c : t.2.2.1 = -R₀ := by nlinarith
      have h0 : det2D (t.2.1 - t.1) (t.2.2 - t.1) = 0 := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
        rw [heq_a, heq_b, heq_c]; ring
      linarith
    · by_contra hge
      have heq_a : t.1.1 = R₀ := by nlinarith
      have heq_b : t.2.1.1 = R₀ := by nlinarith
      have heq_c : t.2.2.1 = R₀ := by nlinarith
      have h0 : det2D (t.2.1 - t.1) (t.2.2 - t.1) = 0 := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
        rw [heq_a, heq_b, heq_c]; ring
      linarith
    · by_contra hle
      have heq_a : t.1.2 = -R₀ := by nlinarith
      have heq_b : t.2.1.2 = -R₀ := by nlinarith
      have heq_c : t.2.2.2 = -R₀ := by nlinarith
      have h0 : det2D (t.2.1 - t.1) (t.2.2 - t.1) = 0 := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
        rw [heq_a, heq_b, heq_c]; ring
      linarith
    · by_contra hge
      have heq_a : t.1.2 = R₀ := by nlinarith
      have heq_b : t.2.1.2 = R₀ := by nlinarith
      have heq_c : t.2.2.2 = R₀ := by nlinarith
      have h0 : det2D (t.2.1 - t.1) (t.2.2 - t.1) = 0 := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
        rw [heq_a, heq_b, heq_c]; ring
      linarith

  have hConj1 : ∀ (T S : Tet3), 0 < tetDet T →
      (∀ x : R3, x ∈ polyCellSet (tetCell T) ↔
        ∃ w₀ w₁ w₂ w₃ : ℝ,
          0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧
          w₀ + w₁ + w₂ + w₃ = 1 ∧
          x = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2) ∧
      (∀ w₀ w₁ w₂ w₃ : ℝ, w₀ + w₁ + w₂ + w₃ = 1 →
        tetAffineMap T S (w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2) =
          w₀ • S.1 + w₁ • S.2.1 + w₂ • S.2.2.1 + w₃ • S.2.2.2) := by
    intro T S hDT
    obtain ⟨hCellIff, _, _, hUniqueAff, hRecon⟩ := hTetBaryAll T S hDT
    refine ⟨fun x => ⟨?_, ?_⟩, fun w₀ w₁ w₂ w₃ hwsum => (hUniqueAff w₀ w₁ w₂ w₃ hwsum).2.2.2.2⟩
    · intro hx
      obtain ⟨h0, h1, h2, h3⟩ := (hCellIff x).mp hx
      exact ⟨tetBary0 T x, tetBary1 T x, tetBary2 T x, tetBary3 T x,
        h0, h1, h2, h3, by dsimp [tetBary0]; ring, hRecon x⟩
    · rintro ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hwsum, rfl⟩
      obtain ⟨hb0, hb1, hb2, hb3, _⟩ := hUniqueAff w₀ w₁ w₂ w₃ hwsum
      exact (hCellIff _).mpr ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hIntBary : ∀ (T : Tet3), 0 < tetDet T → ∀ x : R3,
      x ∈ interior (polyCellSet (tetCell T)) →
      ∃ w₀ w₁ w₂ w₃ : ℝ,
        0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧
        w₀ + w₁ + w₂ + w₃ = 1 ∧
        x = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2 := by
    intro T hDT x hx
    obtain ⟨_, hIntIff, _, _, hRecon⟩ := hTetBaryAll T T hDT
    obtain ⟨h0, h1, h2, h3⟩ := (hIntIff x).mp hx
    exact ⟨tetBary0 T x, tetBary1 T x, tetBary2 T x, tetBary3 T x,
      h0, h1, h2, h3, by dsimp [tetBary0]; ring, hRecon x⟩
  refine ⟨hConj1, ?_⟩
  intro R₀ tris hR₀ _hTrisNe hDet2D hDisj hCov
  have hR₀_ne : R₀ ≠ 0 := ne_of_gt hR₀
  have hTriVertsInSq : ∀ t ∈ tris,
      t.1 ∈ closedSquare2 R₀ ∧ t.2.1 ∈ closedSquare2 R₀ ∧ t.2.2 ∈ closedSquare2 R₀ := by
    intro t ht
    have hMem : ∀ q ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)), q ∈ closedSquare2 R₀ := by
      intro q hq
      rw [← hCov]
      exact Set.mem_iUnion₂.mpr ⟨t, ht, subset_convexHull ℝ _ hq⟩
    exact ⟨hMem t.1 (Or.inl rfl), hMem t.2.1 (Or.inr (Or.inl rfl)), hMem t.2.2 (Or.inr (Or.inr rfl))⟩
  have hBoxConv4 : ∀ {z_a z_b : ℝ} {V₀ V₁ V₂ V₃ : R3} {w₀ w₁ w₂ w₃ : ℝ},
      V₀ ∈ box3D R₀ z_a z_b → V₁ ∈ box3D R₀ z_a z_b →
      V₂ ∈ box3D R₀ z_a z_b → V₃ ∈ box3D R₀ z_a z_b →
      0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₀ + w₁ + w₂ + w₃ = 1 →
      w₀ • V₀ + w₁ • V₁ + w₂ • V₂ + w₃ • V₃ ∈ box3D R₀ z_a z_b := by
    intro z_a z_b V₀ V₁ V₂ V₃ w₀ w₁ w₂ w₃ hV0 hV1 hV2 hV3 hw0 hw1 hw2 hw3 hws
    have hConv1D : ∀ {a b v₀ v₁ v₂ v₃ : ℝ},
        a ≤ v₀ → v₀ ≤ b → a ≤ v₁ → v₁ ≤ b → a ≤ v₂ → v₂ ≤ b → a ≤ v₃ → v₃ ≤ b →
        a ≤ w₀ * v₀ + w₁ * v₁ + w₂ * v₂ + w₃ * v₃ ∧
        w₀ * v₀ + w₁ * v₁ + w₂ * v₂ + w₃ * v₃ ≤ b := by
      intro a b v₀ v₁ v₂ v₃ ha0 hb0 ha1 hb1 ha2 hb2 ha3 hb3
      refine ⟨?_, ?_⟩
      · have p0 := mul_nonneg hw0 (sub_nonneg.mpr ha0)
        have p1 := mul_nonneg hw1 (sub_nonneg.mpr ha1)
        have p2 := mul_nonneg hw2 (sub_nonneg.mpr ha2)
        have p3 := mul_nonneg hw3 (sub_nonneg.mpr ha3)
        linear_combination p0 + p1 + p2 + p3 - a * hws
      · have p0 := mul_nonneg hw0 (sub_nonneg.mpr hb0)
        have p1 := mul_nonneg hw1 (sub_nonneg.mpr hb1)
        have p2 := mul_nonneg hw2 (sub_nonneg.mpr hb2)
        have p3 := mul_nonneg hw3 (sub_nonneg.mpr hb3)
        linear_combination p0 + p1 + p2 + p3 + b * hws
    rcases hV0 with ⟨h00, h01, h0a, h0b⟩
    rcases hV1 with ⟨h10, h11, h1a, h1b⟩
    rcases hV2 with ⟨h20, h21, h2a, h2b⟩
    rcases hV3 with ⟨h30, h31, h3a, h3b⟩
    rcases abs_le.mp h00 with ⟨h00l, h00u⟩; rcases abs_le.mp h01 with ⟨h01l, h01u⟩
    rcases abs_le.mp h10 with ⟨h10l, h10u⟩; rcases abs_le.mp h11 with ⟨h11l, h11u⟩
    rcases abs_le.mp h20 with ⟨h20l, h20u⟩; rcases abs_le.mp h21 with ⟨h21l, h21u⟩
    rcases abs_le.mp h30 with ⟨h30l, h30u⟩; rcases abs_le.mp h31 with ⟨h31l, h31u⟩
    have c0 := hConv1D h00l h00u h10l h10u h20l h20u h30l h30u
    have c1 := hConv1D h01l h01u h11l h11u h21l h21u h31l h31u
    have c2 := hConv1D h0a h0b h1a h1b h2a h2b h3a h3b
    refine ⟨abs_le.mpr ?_, abs_le.mpr ?_, ?_, ?_⟩
    · simp only [hAddApp, hSmulApp]; exact c0
    · simp only [hAddApp, hSmulApp]; exact c1
    · simp only [hAddApp, hSmulApp]; exact c2.1
    · simp only [hAddApp, hSmulApp]; exact c2.2
  have hTetSubBox : ∀ {z_a z_b : ℝ} {T : Tet3},
      0 < tetDet T →
      T.1 ∈ box3D R₀ z_a z_b → T.2.1 ∈ box3D R₀ z_a z_b →
      T.2.2.1 ∈ box3D R₀ z_a z_b → T.2.2.2 ∈ box3D R₀ z_a z_b →
      ∀ x ∈ polyCellSet (tetCell T), x ∈ box3D R₀ z_a z_b := by
    intro z_a z_b T hDT hV0 hV1 hV2 hV3 x hx
    obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hws, rfl⟩ := ((hConj1 T T hDT).1 x).mp hx
    exact hBoxConv4 hV0 hV1 hV2 hV3 hw0 hw1 hw2 hw3 hws
  have hLiftInBox : ∀ {z z_a z_b : ℝ} {p : ℝ × ℝ},
      p ∈ closedSquare2 R₀ → z_a ≤ z → z ≤ z_b → liftPt2D z p ∈ box3D R₀ z_a z_b := by
    intro z z_a z_b p hp hza hzb
    exact ⟨hp.1, hp.2, hza, hzb⟩
  have hTriDisjIdx : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ < tris.length) (hk₂ : k₂ < tris.length),
      k₁ ≠ k₂ → Disjoint (triInt2D (tris[k₁]'hk₁)) (triInt2D (tris[k₂]'hk₂)) := by
    intro k₁ k₂ hk₁ hk₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hDisj) k₁ k₂ hk₁ hk₂ hlt
    · exact ((List.pairwise_iff_getElem.mp hDisj) k₂ k₁ hk₂ hk₁ hgt).symm

  
  
  
  let L_mid := tris.flatMap nebMidPrismTets
  have hMidSlab : (∀ T ∈ L_mid, 0 < tetDet T) ∧
      IsPolyCellPartition (box3D R₀ (-1 / 2) (1 / 2)) (L_mid.map tetCell) := by
    have hPrismDet : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        ∀ T ∈ nebMidPrismTets t, tetDet T = det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
      intro t T hT
      simp only [nebMidPrismTets, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with h | h | h <;>
        { rw [h]
          dsimp only [tetDet, det3Vec, liftPt2D, det2D, Prod.fst_sub, Prod.snd_sub]
          simp only [hSubApp, hMk0, hMk1, hMk2]
          ring }
    have hMidDet : ∀ T ∈ L_mid, 0 < tetDet T := by
      intro T hT
      rcases List.mem_flatMap.mp hT with ⟨t, ht, hTm⟩
      rw [hPrismDet t T hTm]
      exact hDet2D t ht
    have hMidLen : ∀ M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        (M.flatMap nebMidPrismTets).length = 3 * M.length := by
      intro M
      induction M with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
        dsimp only [nebMidPrismTets]
        simp only [List.length_cons, List.length_nil]
        omega
    have hMidGetKM : ∀ (M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (k : ℕ) (hk : k < M.length)
        (m : ℕ) (hm : m < 3),
        (M.flatMap nebMidPrismTets)[3 * k + m]'(by rw [hMidLen]; omega) =
          (nebMidPrismTets (M[k]'hk))[m]'(by dsimp [nebMidPrismTets]; omega) := by
      intro M
      induction M with
      | nil => intro k hk; exact (Nat.not_lt_zero k hk).elim
      | cons t ts ih =>
        intro k hk m hm
        cases k with
        | zero =>
          simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
          rw [List.getElem_append_left (by dsimp [nebMidPrismTets]; omega)]
        | succ k' =>
          have hk' : k' < ts.length := by simp only [List.length_cons] at hk; omega
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          have hge : (nebMidPrismTets t).length ≤ 3 * (k' + 1) + m := by
            dsimp only [nebMidPrismTets]; simp only [List.length_cons, List.length_nil]; omega
          rw [List.getElem_append_right hge]
          have hCongr : (ts.flatMap nebMidPrismTets)[3 * (k' + 1) + m - (nebMidPrismTets t).length]'(by
              rw [hMidLen]; dsimp [nebMidPrismTets]; omega) =
            (ts.flatMap nebMidPrismTets)[3 * k' + m]'(by rw [hMidLen]; omega) := by
            congr 1; dsimp only [nebMidPrismTets]; simp only [List.length_cons, List.length_nil]; omega
          rw [hCongr, ih k' hk' m hm]
    have hMidIntProp : ∀ (k : ℕ) (hk : k < tris.length) (m : ℕ) (hm : m < 3) (x : R3),
        x ∈ interior (polyCellSet (tetCell
          ((nebMidPrismTets (tris[k]'hk))[m]'(by dsimp [nebMidPrismTets]; omega)))) →
        ∃ α₀ α₁ α₂ : ℝ,
          0 < α₀ ∧ 0 < α₁ ∧ 0 < α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          (x 0, x 1) = α₀ • (tris[k]'hk).1 + α₁ • (tris[k]'hk).2.1 + α₂ • (tris[k]'hk).2.2 ∧
          (x 0, x 1) ∈ triInt2D (tris[k]'hk) ∧
          (if m = 0 then x 2 + 1 / 2 < α₂
           else if m = 1 then α₂ < x 2 + 1 / 2 ∧ x 2 + 1 / 2 < α₁ + α₂
           else α₁ + α₂ < x 2 + 1 / 2) := by
      intro k hk m hm x hx
      let t := tris[k]'hk
      have ht_mem : t ∈ tris := List.getElem_mem hk
      let T := (nebMidPrismTets t)[m]'(by dsimp [nebMidPrismTets]; omega)
      have hDT : 0 < tetDet T := by
        rw [hPrismDet t T (List.getElem_mem _)]
        exact hDet2D t ht_mem
      obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hws, hx_eq⟩ := hIntBary T hDT x hx
      have hTriInt := (hTri2DBary t (hDet2D t ht_mem)).2.2
      rcases m with _ | _ | _ | _
      · dsimp only [T, nebMidPrismTets, List.getElem_cons_zero] at hx_eq
        have hxy : (x 0, x 1) = w₀ • t.1 + w₁ • t.2.1 + (w₂ + w₃) • t.2.2 := by
          have h0 := congrArg (fun v : R3 => v 0) hx_eq
          have h1 := congrArg (fun v : R3 => v 1) hx_eq
          simp only [liftPt2D, hAddApp, hSmulApp, hMk0, hMk1] at h0 h1
          ext <;> simp only [h0, h1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have hz : x 2 = (w₀ + w₁ + w₂) * (-1 / 2) + w₃ * (1 / 2) := by
          have h2 := congrArg (fun v : R3 => v 2) hx_eq
          simp only [liftPt2D, hAddApp, hSmulApp, hMk2] at h2; linarith
        refine ⟨w₀, w₁, w₂ + w₃, hw0, hw1, by linarith, by linarith, hxy, ?_, ?_⟩
        · rw [hxy]; exact (hTriInt w₀ w₁ (w₂ + w₃) hw0 hw1 (by linarith) (by linarith)).1
        · simp only [↓reduceIte]; linarith
      · dsimp only [T, nebMidPrismTets, List.getElem_cons_succ, List.getElem_cons_zero] at hx_eq
        have hxy : (x 0, x 1) = w₀ • t.1 + (w₁ + w₃) • t.2.1 + w₂ • t.2.2 := by
          have h0 := congrArg (fun v : R3 => v 0) hx_eq
          have h1 := congrArg (fun v : R3 => v 1) hx_eq
          simp only [liftPt2D, hAddApp, hSmulApp, hMk0, hMk1] at h0 h1
          ext <;> simp only [h0, h1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have hz : x 2 = (w₀ + w₁) * (-1 / 2) + (w₂ + w₃) * (1 / 2) := by
          have h2 := congrArg (fun v : R3 => v 2) hx_eq
          simp only [liftPt2D, hAddApp, hSmulApp, hMk2] at h2; linarith
        refine ⟨w₀, w₁ + w₃, w₂, hw0, by linarith, hw2, by linarith, hxy, ?_, ?_⟩
        · rw [hxy]; exact (hTriInt w₀ (w₁ + w₃) w₂ hw0 (by linarith) hw2 (by linarith)).1
        · simp only [Nat.one_ne_zero, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
      · dsimp only [T, nebMidPrismTets, List.getElem_cons_succ, List.getElem_cons_zero] at hx_eq
        have hxy : (x 0, x 1) = (w₀ + w₁) • t.1 + w₂ • t.2.1 + w₃ • t.2.2 := by
          have h0 := congrArg (fun v : R3 => v 0) hx_eq
          have h1 := congrArg (fun v : R3 => v 1) hx_eq
          simp only [liftPt2D, hAddApp, hSmulApp, hMk0, hMk1] at h0 h1
          ext <;> simp only [h0, h1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have hz : x 2 = w₀ * (-1 / 2) + (w₁ + w₂ + w₃) * (1 / 2) := by
          have h2 := congrArg (fun v : R3 => v 2) hx_eq
          simp only [liftPt2D, hAddApp, hSmulApp, hMk2] at h2; linarith
        refine ⟨w₀ + w₁, w₂, w₃, by linarith, hw2, hw3, by linarith, hxy, ?_, ?_⟩
        · rw [hxy]; exact (hTriInt (w₀ + w₁) w₂ w₃ (by linarith) hw2 hw3 (by linarith)).1
        · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]; linarith
      · omega
    refine ⟨hMidDet, ?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨T, hT, rfl⟩
      exact (hTetBaryAll T T (hMidDet T hT)).2.2.1
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hi_len : i.val < 3 * tris.length := by
        have := i.isLt; simp only [List.length_map, L_mid, hMidLen] at this; exact this
      have hj_len : j.val < 3 * tris.length := by
        have := j.isLt; simp only [List.length_map, L_mid, hMidLen] at this; exact this
      let k₁ := i.val / 3; let m₁ := i.val % 3
      let k₂ := j.val / 3; let m₂ := j.val % 3
      have hk₁ : k₁ < tris.length := by dsimp [k₁]; omega
      have hm₁ : m₁ < 3 := Nat.mod_lt _ (by omega)
      have hk₂ : k₂ < tris.length := by dsimp [k₂]; omega
      have hm₂ : m₂ < 3 := Nat.mod_lt _ (by omega)
      have hGet₁ : (L_mid.map tetCell)[i] =
          tetCell ((nebMidPrismTets (tris[k₁]'hk₁))[m₁]'(by dsimp [nebMidPrismTets]; omega)) := by
        change (L_mid.map tetCell)[i.val]'i.isLt = _
        rw [List.getElem_map]
        congr 1
        have hidx : L_mid[i.val]'(by simp only [L_mid, hMidLen]; omega) =
            (tris.flatMap nebMidPrismTets)[3 * k₁ + m₁]'(by rw [hMidLen]; omega) := by
          congr 1; dsimp [k₁, m₁]; omega
        rw [hidx, hMidGetKM tris k₁ hk₁ m₁ hm₁]
      have hGet₂ : (L_mid.map tetCell)[j] =
          tetCell ((nebMidPrismTets (tris[k₂]'hk₂))[m₂]'(by dsimp [nebMidPrismTets]; omega)) := by
        change (L_mid.map tetCell)[j.val]'j.isLt = _
        rw [List.getElem_map]
        congr 1
        have hidx : L_mid[j.val]'(by simp only [L_mid, hMidLen]; omega) =
            (tris.flatMap nebMidPrismTets)[3 * k₂ + m₂]'(by rw [hMidLen]; omega) := by
          congr 1; dsimp [k₂, m₂]; omega
        rw [hidx, hMidGetKM tris k₂ hk₂ m₂ hm₂]
      rw [hGet₁] at hxi
      rw [hGet₂] at hxj
      obtain ⟨α₀, α₁, α₂, hα0, hα1, hα2, hαs, hxy₁, hint₁, hz₁⟩ := hMidIntProp k₁ hk₁ m₁ hm₁ x hxi
      obtain ⟨β₀, β₁, β₂, _, _, _, hβs, hxy₂, hint₂, hz₂⟩ := hMidIntProp k₂ hk₂ m₂ hm₂ x hxj
      by_cases hk_eq : k₁ = k₂
      · have htri_eq : tris[k₂]'hk₂ = tris[k₁]'hk₁ := by congr 1; exact hk_eq.symm
        rw [htri_eq] at hxy₂
        have hm_ne : m₁ ≠ m₂ := by
          intro hmeq
          apply hij; apply Fin.ext
          dsimp [k₁, m₁, k₂, m₂] at hk_eq hmeq ⊢; omega
        have hUniq := (hTri2DBary (tris[k₁]'hk₁) (hDet2D _ (List.getElem_mem hk₁))).2.1
          α₀ α₁ α₂ β₀ β₁ β₂ hαs hβs (hxy₁.symm.trans hxy₂)
        rcases hUniq with ⟨_, hα1_eq, hα2_eq⟩
        rw [← hα1_eq, ← hα2_eq] at hz₂
        split_ifs at hz₁ hz₂
        all_goals try omega
        all_goals linarith
      · exact Set.disjoint_left.mp (hTriDisjIdx hk₁ hk₂ hk_eq) hint₁ hint₂
    · ext x
      constructor
      · rintro ⟨hx0, hx1, hx2a, hx2b⟩
        have hxy_sq : (x 0, x 1) ∈ closedSquare2 R₀ := ⟨hx0, hx1⟩
        rw [← hCov, Set.mem_iUnion₂] at hxy_sq
        rcases hxy_sq with ⟨t, ht, hxy_hull⟩
        obtain ⟨α₀, α₁, α₂, hα0, hα1, hα2, hαs, hxy_eq⟩ :=
          (hTri2DBary t (hDet2D t ht)).1 (x 0, x 1) hxy_hull
        have hx0_eq : x 0 = α₀ * t.1.1 + α₁ * t.2.1.1 + α₂ * t.2.2.1 := by
          have := congrArg Prod.fst hxy_eq
          simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using this
        have hx1_eq : x 1 = α₀ * t.1.2 + α₁ * t.2.1.2 + α₂ * t.2.2.2 := by
          have := congrArg Prod.snd hxy_eq
          simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using this
        let lam := x 2 + 1 / 2
        have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
        have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith
        have hα0_eq : α₀ = 1 - α₁ - α₂ := by linarith
        by_cases hc1 : lam ≤ α₂
        · let T : Tet3 := (liftPt2D (-1 / 2) t.1, liftPt2D (-1 / 2) t.2.1,
            liftPt2D (-1 / 2) t.2.2, liftPt2D (1 / 2) t.2.2)
          have hT_mem : T ∈ L_mid := List.mem_flatMap.mpr ⟨t, ht, List.mem_cons.mpr (Or.inl rfl)⟩
          refine ⟨tetCell T, List.mem_map_of_mem hT_mem,
            ((hConj1 T T (hMidDet T hT_mem)).1 x).mpr
              ⟨α₀, α₁, α₂ - lam, lam, hα0, hα1, by linarith, hlam0, by linarith, ?_⟩⟩
          refine hExtR3 ?_ ?_ ?_
          · dsimp only [T, liftPt2D, lam]; simp only [hAddApp, hSmulApp, hMk0]; rw [hx0_eq]; ring
          · dsimp only [T, liftPt2D, lam]; simp only [hAddApp, hSmulApp, hMk1]; rw [hx1_eq]; ring
          · dsimp only [T, liftPt2D, lam]; simp only [hAddApp, hSmulApp, hMk2]; rw [hα0_eq]; ring
        · by_cases hc2 : lam ≤ α₁ + α₂
          · let T : Tet3 := (liftPt2D (-1 / 2) t.1, liftPt2D (-1 / 2) t.2.1,
              liftPt2D (1 / 2) t.2.2, liftPt2D (1 / 2) t.2.1)
            have hT_mem : T ∈ L_mid := List.mem_flatMap.mpr ⟨t, ht,
              List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))⟩
            refine ⟨tetCell T, List.mem_map_of_mem hT_mem,
              ((hConj1 T T (hMidDet T hT_mem)).1 x).mpr
                ⟨α₀, α₁ + α₂ - lam, α₂, lam - α₂, hα0, by linarith, hα2, by linarith,
                  by linarith, ?_⟩⟩
            refine hExtR3 ?_ ?_ ?_
            · dsimp only [T, liftPt2D, lam]; simp only [hAddApp, hSmulApp, hMk0]; rw [hx0_eq]; ring
            · dsimp only [T, liftPt2D, lam]; simp only [hAddApp, hSmulApp, hMk1]; rw [hx1_eq]; ring
            · dsimp only [T, liftPt2D, lam]; simp only [hAddApp, hSmulApp, hMk2]; rw [hα0_eq]; ring
          · let T : Tet3 := (liftPt2D (-1 / 2) t.1, liftPt2D (1 / 2) t.1,
              liftPt2D (1 / 2) t.2.1, liftPt2D (1 / 2) t.2.2)
            have hT_mem : T ∈ L_mid := List.mem_flatMap.mpr ⟨t, ht,
              List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))⟩
            refine ⟨tetCell T, List.mem_map_of_mem hT_mem,
              ((hConj1 T T (hMidDet T hT_mem)).1 x).mpr
                ⟨1 - lam, lam - α₁ - α₂, α₁, α₂, by linarith, by linarith, hα1, hα2,
                  by linarith, ?_⟩⟩
            refine hExtR3 ?_ ?_ ?_
            · dsimp only [T, liftPt2D, lam]; simp only [hAddApp, hSmulApp, hMk0]; rw [hx0_eq, hα0_eq]; ring
            · dsimp only [T, liftPt2D, lam]; simp only [hAddApp, hSmulApp, hMk1]; rw [hx1_eq, hα0_eq]; ring
            · dsimp only [T, liftPt2D, lam]; simp only [hAddApp, hSmulApp, hMk2]; ring
      · rintro ⟨H, hH, hxH⟩
        rcases List.mem_map.mp hH with ⟨T, hT, hHT⟩
        rw [← hHT] at hxH
        have hDT := hMidDet T hT
        rcases List.mem_flatMap.mp hT with ⟨t, ht, hTm⟩
        obtain ⟨ht1, ht2, ht3⟩ := hTriVertsInSq t ht
        have hNegHalfLe : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
        have ha0 := hLiftInBox ht1 (le_refl _) hNegHalfLe
        have hb0 := hLiftInBox ht2 (le_refl _) hNegHalfLe
        have hc0 := hLiftInBox ht3 (le_refl _) hNegHalfLe
        have ha1 := hLiftInBox ht1 hNegHalfLe (le_refl _)
        have hb1 := hLiftInBox ht2 hNegHalfLe (le_refl _)
        have hc1 := hLiftInBox ht3 hNegHalfLe (le_refl _)
        simp only [nebMidPrismTets, List.mem_cons, List.not_mem_nil, or_false] at hTm
        rcases hTm with h | h | h
        · rw [h] at hDT hxH; exact hTetSubBox hDT ha0 hb0 hc0 hc1 x hxH
        · rw [h] at hDT hxH; exact hTetSubBox hDT ha0 hb0 hc1 hb1 x hxH
        · rw [h] at hDT hxH; exact hTetSubBox hDT ha0 ha1 hb1 hc1 x hxH
  have hMidDet := hMidSlab.1
  have hMidPart := hMidSlab.2

  
  
  
  let L_top := nebTopSlabTets R₀ tris
  have hTopSlab : (∀ T ∈ L_top, 0 < tetDet T) ∧
      IsPolyCellPartition (box3D R₀ (1 / 2) 2) (L_top.map tetCell) := by
    let c_top : R3 := BraidClosure.mkR3 0 0 1
    have hR0_sq : 0 < R₀ ^ 2 := sq_pos_of_pos hR₀
    have hOuterDet : ∀ T ∈ nebTopOuter10Tets R₀, 0 < tetDet T := by
      intro T hT
      simp only [nebTopOuter10Tets, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with h | h | h | h | h | h | h | h | h | h
      · rw [h]; dsimp only [tetDet, det3Vec]; simp only [hSubApp, hMk0, hMk1, hMk2]; nlinarith
      · rw [h]; dsimp only [tetDet, det3Vec]; simp only [hSubApp, hMk0, hMk1, hMk2]; nlinarith
      · rw [h]; dsimp only [tetDet, det3Vec]; simp only [hSubApp, hMk0, hMk1, hMk2]; nlinarith
      · rw [h]; dsimp only [tetDet, det3Vec]; simp only [hSubApp, hMk0, hMk1, hMk2]; nlinarith
      · rw [h]; dsimp only [tetDet, det3Vec]; simp only [hSubApp, hMk0, hMk1, hMk2]; nlinarith
      · rw [h]; dsimp only [tetDet, det3Vec]; simp only [hSubApp, hMk0, hMk1, hMk2]; nlinarith
      · rw [h]; dsimp only [tetDet, det3Vec]; simp only [hSubApp, hMk0, hMk1, hMk2]; nlinarith
      · rw [h]; dsimp only [tetDet, det3Vec]; simp only [hSubApp, hMk0, hMk1, hMk2]; nlinarith
      · rw [h]; dsimp only [tetDet, det3Vec]; simp only [hSubApp, hMk0, hMk1, hMk2]; nlinarith
      · rw [h]; dsimp only [tetDet, det3Vec]; simp only [hSubApp, hMk0, hMk1, hMk2]; nlinarith
    have hBaseConeDet : ∀ t ∈ tris,
        0 < tetDet (c_top, liftPt2D (1 / 2) t.1, liftPt2D (1 / 2) t.2.2, liftPt2D (1 / 2) t.2.1) := by
      intro t ht
      have heq : tetDet (c_top, liftPt2D (1 / 2) t.1, liftPt2D (1 / 2) t.2.2,
          liftPt2D (1 / 2) t.2.1) = (1 / 2 : ℝ) * det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
        dsimp only [c_top, tetDet, det3Vec, liftPt2D, det2D, Prod.fst_sub, Prod.snd_sub]
        simp only [hSubApp, hMk0, hMk1, hMk2]
        ring
      rw [heq]
      linarith [hDet2D t ht]
    have hTopDet : ∀ T ∈ L_top, 0 < tetDet T := by
      intro T hT
      rcases List.mem_append.mp hT with hBase | hOut
      · rcases List.mem_map.mp hBase with ⟨t, ht, hEq⟩
        rw [← hEq]; exact hBaseConeDet t ht
      · exact hOuterDet T hOut

    let μ_top : R3 → ℝ := fun x =>
      max (max (|x 0| / R₀) (|x 1| / R₀)) (max (x 2 - 1) (2 * (1 - x 2)))
    have hμ_nonneg : ∀ x : R3, 0 ≤ μ_top x := by
      intro x
      exact le_trans (div_nonneg (abs_nonneg _) (le_of_lt hR₀))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    have hμ_zero_iff : ∀ x : R3, μ_top x = 0 ↔ x = c_top := by
      intro x
      constructor
      · intro h0
        have hle00 : |x 0| / R₀ ≤ 0 :=
          le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_of_eq h0)
        have hle01 : |x 1| / R₀ ≤ 0 :=
          le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_of_eq h0)
        have hlez1 : x 2 - 1 ≤ 0 :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_eq h0)
        have hlez2 : 2 * (1 - x 2) ≤ 0 :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_eq h0)
        have hx0_le : |x 0| ≤ 0 := by rwa [div_le_iff₀ hR₀, zero_mul] at hle00
        have hx1_le : |x 1| ≤ 0 := by rwa [div_le_iff₀ hR₀, zero_mul] at hle01
        have hx0 : x 0 = 0 := abs_eq_zero.mp (le_antisymm hx0_le (abs_nonneg _))
        have hx1 : x 1 = 0 := abs_eq_zero.mp (le_antisymm hx1_le (abs_nonneg _))
        have hx2 : x 2 = 1 := by linarith
        exact hExtR3 hx0 hx1 hx2
      · intro hx; rw [hx]
        dsimp only [μ_top, c_top]
        rw [hMk0, hMk1, hMk2]
        norm_num
    have hμ_le_one_iff : ∀ x : R3, μ_top x ≤ 1 ↔ x ∈ box3D R₀ (1 / 2) 2 := by
      intro x
      dsimp only [μ_top, box3D]
      rw [Set.mem_setOf_eq, max_le_iff, max_le_iff, max_le_iff, div_le_iff₀ hR₀, div_le_iff₀ hR₀, one_mul]
      constructor
      · rintro ⟨⟨h0, h1⟩, ⟨hz1, hz2⟩⟩
        exact ⟨h0, h1, by linarith, by linarith⟩
      · rintro ⟨h0, h1, hza, hzb⟩
        exact ⟨⟨h0, h1⟩, ⟨by linarith, by linarith⟩⟩
    have hμ_homog : ∀ (u : R3) (s : ℝ), 0 ≤ s →
        μ_top (c_top + s • u) = s * μ_top (c_top + u) := by
      intro u s hs
      dsimp only [μ_top, c_top]
      simp only [hAddApp, hSmulApp, hMk0, hMk1, hMk2, zero_add]
      rw [abs_mul, abs_mul, abs_of_nonneg hs, mul_div_assoc, mul_div_assoc,
        show 1 + s * u 2 - 1 = s * (1 + u 2 - 1) by ring,
        show 2 * (1 - (1 + s * u 2)) = s * (2 * (1 - (1 + u 2))) by ring,
        ← mul_max_of_nonneg _ _ hs, ← mul_max_of_nonneg _ _ hs, ← mul_max_of_nonneg _ _ hs]
    have hμ_one_faces : ∀ b : R3, μ_top b = 1 →
        b ∈ box3D R₀ (1 / 2) 2 ∧
        (b 2 = 1 / 2 ∨ b 2 = 2 ∨ b 1 = -R₀ ∨ b 1 = R₀ ∨ b 0 = -R₀ ∨ b 0 = R₀) := by
      intro b hb
      have hBox : b ∈ box3D R₀ (1 / 2) 2 := (hμ_le_one_iff b).mp (le_of_eq hb)
      refine ⟨hBox, ?_⟩
      dsimp only [μ_top] at hb
      rcases max_choice (max (|b 0| / R₀) (|b 1| / R₀)) (max (b 2 - 1) (2 * (1 - b 2))) with hxy | hz
      · rw [hxy] at hb
        rcases max_choice (|b 0| / R₀) (|b 1| / R₀) with h0 | h1
        · rw [h0, div_eq_iff hR₀_ne, one_mul] at hb
          rcases (abs_eq (le_of_lt hR₀)).mp hb with hb0 | hb0
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb0))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb0))))
        · rw [h1, div_eq_iff hR₀_ne, one_mul] at hb
          rcases (abs_eq (le_of_lt hR₀)).mp hb with hb1 | hb1
          · exact Or.inr (Or.inr (Or.inr (Or.inl hb1)))
          · exact Or.inr (Or.inr (Or.inl hb1))
      · rw [hz] at hb
        rcases max_choice (b 2 - 1) (2 * (1 - b 2)) with hz1 | hz2
        · rw [hz1] at hb; exact Or.inr (Or.inl (by linarith))
        · rw [hz2] at hb; exact Or.inl (by linarith)
    have hμ_strict_one : ∀ b : R3,
        ((b 2 = 1 / 2 ∧ |b 0| < R₀ ∧ |b 1| < R₀) ∨
         (b 2 = 2 ∧ |b 0| < R₀ ∧ |b 1| < R₀) ∨
         (|b 1| = R₀ ∧ |b 0| < R₀ ∧ 1 / 2 < b 2 ∧ b 2 < 2) ∨
         (|b 0| = R₀ ∧ |b 1| < R₀ ∧ 1 / 2 < b 2 ∧ b 2 < 2)) →
        μ_top b = 1 := by
      intro b hCond
      dsimp only [μ_top]
      rcases hCond with ⟨hz, h0, h1⟩ | ⟨hz, h0, h1⟩ | ⟨h1, h0, hza, hzb⟩ | ⟨h0, h1, hza, hzb⟩
      · have hd0 : |b 0| / R₀ < 1 := (div_lt_one hR₀).mpr h0
        have hd1 : |b 1| / R₀ < 1 := (div_lt_one hR₀).mpr h1
        rw [hz]
        have hmr : max ((1 / 2 : ℝ) - 1) (2 * (1 - 1 / 2)) = 1 := by norm_num
        rw [hmr]
        exact max_eq_right (max_le (le_of_lt hd0) (le_of_lt hd1))
      · have hd0 : |b 0| / R₀ < 1 := (div_lt_one hR₀).mpr h0
        have hd1 : |b 1| / R₀ < 1 := (div_lt_one hR₀).mpr h1
        rw [hz]
        have hmr : max ((2 : ℝ) - 1) (2 * (1 - 2)) = 1 := by norm_num
        rw [hmr]
        exact max_eq_right (max_le (le_of_lt hd0) (le_of_lt hd1))
      · have hd0 : |b 0| / R₀ < 1 := (div_lt_one hR₀).mpr h0
        have hd1 : |b 1| / R₀ = 1 := by rw [h1, div_self hR₀_ne]
        rw [hd1, max_eq_right (le_of_lt hd0)]
        exact max_eq_left (max_le (by linarith) (by linarith))
      · have hd0 : |b 0| / R₀ = 1 := by rw [h0, div_self hR₀_ne]
        have hd1 : |b 1| / R₀ < 1 := (div_lt_one hR₀).mpr h1
        rw [hd0, max_eq_left (le_of_lt hd1)]
        exact max_eq_left (max_le (by linarith) (by linarith))

    have hRectCover : ∀ (Q₀₀ Q₁₀ Q₁₁ Q₀₁ b x : R3) (s ξ ζ : ℝ),
        0 ≤ s → s ≤ 1 → 0 ≤ ξ → ξ ≤ 1 → 0 ≤ ζ → ζ ≤ 1 →
        Q₀₀ + Q₁₁ = Q₁₀ + Q₀₁ →
        b = Q₀₀ + ξ • (Q₁₀ - Q₀₀) + ζ • (Q₀₁ - Q₀₀) →
        x = (1 - s) • c_top + s • b →
        (c_top, Q₀₀, Q₁₀, Q₁₁) ∈ nebTopOuter10Tets R₀ →
        (c_top, Q₀₀, Q₁₁, Q₀₁) ∈ nebTopOuter10Tets R₀ →
        ∃ H ∈ L_top.map tetCell, x ∈ polyCellSet H := by
      intro Q₀₀ Q₁₀ Q₁₁ Q₀₁ b x s ξ ζ hs0 hs1 hξ0 hξ1 hζ0 hζ1 hPar hb hx hMemA hMemB
      have hPar0 := congrArg (fun v : R3 => v 0) hPar
      have hPar1 := congrArg (fun v : R3 => v 1) hPar
      have hPar2 := congrArg (fun v : R3 => v 2) hPar
      simp only [hAddApp] at hPar0 hPar1 hPar2
      have hq0 : Q₁₁ 0 = Q₁₀ 0 + Q₀₁ 0 - Q₀₀ 0 := by linarith
      have hq1 : Q₁₁ 1 = Q₁₀ 1 + Q₀₁ 1 - Q₀₀ 1 := by linarith
      have hq2 : Q₁₁ 2 = Q₁₀ 2 + Q₀₁ 2 - Q₀₀ 2 := by linarith
      by_cases hle : ζ ≤ ξ
      · let T : Tet3 := (c_top, Q₀₀, Q₁₀, Q₁₁)
        have hT_top : T ∈ L_top := List.mem_append_right _ hMemA
        refine ⟨tetCell T, List.mem_map_of_mem hT_top,
          ((hConj1 T T (hTopDet T hT_top)).1 x).mpr
            ⟨1 - s, s * (1 - ξ), s * (ξ - ζ), s * ζ,
              by linarith, mul_nonneg hs0 (by linarith), mul_nonneg hs0 (by linarith), mul_nonneg hs0 hζ0, by ring, ?_⟩⟩
        rw [hx, hb]
        refine hExtR3 ?_ ?_ ?_
        · dsimp only [T]; simp only [hAddApp, hSubApp, hSmulApp]; rw [hq0]; ring
        · dsimp only [T]; simp only [hAddApp, hSubApp, hSmulApp]; rw [hq1]; ring
        · dsimp only [T]; simp only [hAddApp, hSubApp, hSmulApp]; rw [hq2]; ring
      · let T : Tet3 := (c_top, Q₀₀, Q₁₁, Q₀₁)
        have hT_top : T ∈ L_top := List.mem_append_right _ hMemB
        refine ⟨tetCell T, List.mem_map_of_mem hT_top,
          ((hConj1 T T (hTopDet T hT_top)).1 x).mpr
            ⟨1 - s, s * (1 - ζ), s * ξ, s * (ζ - ξ),
              by linarith, mul_nonneg hs0 (by linarith), mul_nonneg hs0 hξ0, mul_nonneg hs0 (by linarith), by ring, ?_⟩⟩
        rw [hx, hb]
        refine hExtR3 ?_ ?_ ?_
        · dsimp only [T]; simp only [hAddApp, hSubApp, hSmulApp]; rw [hq0]; ring
        · dsimp only [T]; simp only [hAddApp, hSubApp, hSmulApp]; rw [hq1]; ring
        · dsimp only [T]; simp only [hAddApp, hSubApp, hSmulApp]; rw [hq2]; ring

    let OuterSig : ℕ → R3 → Prop := fun k b =>
      if k = 0 then b 2 = 2 ∧ |b 0| < R₀ ∧ |b 1| < R₀ ∧ b 1 < b 0
      else if k = 1 then b 2 = 2 ∧ |b 0| < R₀ ∧ |b 1| < R₀ ∧ b 0 < b 1
      else if k = 2 then b 1 = -R₀ ∧ |b 0| < R₀ ∧ 1 / 2 < b 2 ∧ b 2 < 2 ∧ 2 * R₀ * (2 * b 2 - 1) < 3 * (b 0 + R₀)
      else if k = 3 then b 1 = -R₀ ∧ |b 0| < R₀ ∧ 1 / 2 < b 2 ∧ b 2 < 2 ∧ 3 * (b 0 + R₀) < 2 * R₀ * (2 * b 2 - 1)
      else if k = 4 then b 1 = R₀ ∧ |b 0| < R₀ ∧ 1 / 2 < b 2 ∧ b 2 < 2 ∧ 2 * R₀ * (2 * b 2 - 1) < 3 * (R₀ - b 0)
      else if k = 5 then b 1 = R₀ ∧ |b 0| < R₀ ∧ 1 / 2 < b 2 ∧ b 2 < 2 ∧ 3 * (R₀ - b 0) < 2 * R₀ * (2 * b 2 - 1)
      else if k = 6 then b 0 = -R₀ ∧ |b 1| < R₀ ∧ 1 / 2 < b 2 ∧ b 2 < 2 ∧ 2 * R₀ * (2 * b 2 - 1) < 3 * (R₀ - b 1)
      else if k = 7 then b 0 = -R₀ ∧ |b 1| < R₀ ∧ 1 / 2 < b 2 ∧ b 2 < 2 ∧ 3 * (R₀ - b 1) < 2 * R₀ * (2 * b 2 - 1)
      else if k = 8 then b 0 = R₀ ∧ |b 1| < R₀ ∧ 1 / 2 < b 2 ∧ b 2 < 2 ∧ 2 * R₀ * (2 * b 2 - 1) < 3 * (b 1 + R₀)
      else if k = 9 then b 0 = R₀ ∧ |b 1| < R₀ ∧ 1 / 2 < b 2 ∧ b 2 < 2 ∧ 3 * (b 1 + R₀) < 2 * R₀ * (2 * b 2 - 1)
      else False

    have hOuterLen : (nebTopOuter10Tets R₀).length = 10 := rfl
    have hTopSlabLen : L_top.length = tris.length + 10 := by
      dsimp only [L_top, nebTopSlabTets]; rw [List.length_append, List.length_map, hOuterLen]

    have hBaryAbsLt : ∀ {c : ℝ}, -1 < c → c < 1 → |c * R₀| < R₀ := by
      intro c hc1 hc2
      have hc : |c| < 1 := abs_lt.mpr ⟨hc1, hc2⟩
      rw [abs_mul, abs_of_pos hR₀]
      nlinarith

    have hOutMem : ∀ (k : ℕ) (hk : k < 10) (T : Tet3),
        T = (nebTopOuter10Tets R₀)[k]'(by rwa [hOuterLen]) → T ∈ nebTopOuter10Tets R₀ := by
      intro k hk T hT
      rw [hT]
      exact List.getElem_mem _

    have hComb3 : ∀ (β₁ β₂ β₃ x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : ℝ) (b : R3),
        b = β₁ • BraidClosure.mkR3 x₁ y₁ z₁ + β₂ • BraidClosure.mkR3 x₂ y₂ z₂ + β₃ • BraidClosure.mkR3 x₃ y₃ z₃ →
        b 0 = β₁ * x₁ + β₂ * x₂ + β₃ * x₃ ∧
        b 1 = β₁ * y₁ + β₂ * y₂ + β₃ * y₃ ∧
        b 2 = β₁ * z₁ + β₂ * z₂ + β₃ * z₃ := by
      intro β₁ β₂ β₃ x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ b hb
      rw [hb]
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hAddApp, hSmulApp, hMk0, hMk1, hMk2]

    have hOuterIntSig : ∀ (k : ℕ) (hk : k < 10) (β₁ β₂ β₃ : ℝ) (b : R3),
        0 < β₁ → 0 < β₂ → 0 < β₃ → β₁ + β₂ + β₃ = 1 →
        b = β₁ • ((nebTopOuter10Tets R₀)[k]'(by rwa [hOuterLen])).2.1 +
            β₂ • ((nebTopOuter10Tets R₀)[k]'(by rwa [hOuterLen])).2.2.1 +
            β₃ • ((nebTopOuter10Tets R₀)[k]'(by rwa [hOuterLen])).2.2.2 →
        μ_top b = 1 ∧ OuterSig k b := by
      intro k hk β₁ β₂ β₃ b hβ1 hβ2 hβ3 hβs hb_def
      have hβ1R : 0 < β₁ * R₀ := mul_pos hβ1 hR₀
      have hβ2R : 0 < β₂ * R₀ := mul_pos hβ2 hR₀
      have hβ3R : 0 < β₃ * R₀ := mul_pos hβ3 hR₀
      have hβ1_eq : β₁ = 1 - β₂ - β₃ := by linarith
      have hAbsR : |R₀| = R₀ := abs_of_pos hR₀
      have hAbsNegR : |-R₀| = R₀ := by rw [abs_neg, hAbsR]
      by_cases hk0 : k = 0
      · subst hk0
        have hTk : (nebTopOuter10Tets R₀)[0]'(by rwa [hOuterLen]) =
            (c_top, BraidClosure.mkR3 (-R₀) (-R₀) 2, BraidClosure.mkR3 R₀ (-R₀) 2, BraidClosure.mkR3 R₀ R₀ 2) := rfl
        rw [hTk] at hb_def
        obtain ⟨c0, c1, c2⟩ := hComb3 β₁ β₂ β₃ (-R₀) (-R₀) 2 R₀ (-R₀) 2 R₀ R₀ 2 b hb_def
        have hb0 : b 0 = (β₂ + β₃ - β₁) * R₀ := by rw [c0]; ring
        have hb1 : b 1 = (β₃ - β₁ - β₂) * R₀ := by rw [c1]; ring
        have hb2 : b 2 = 2 := by linarith
        have h0 : |b 0| < R₀ := by rw [hb0]; exact hBaryAbsLt (by linarith) (by linarith)
        have h1 : |b 1| < R₀ := by rw [hb1]; exact hBaryAbsLt (by linarith) (by linarith)
        refine ⟨hμ_strict_one b (Or.inr (Or.inl ⟨hb2, h0, h1⟩)), ?_⟩
        dsimp only [OuterSig]; simp only [↓reduceIte]
        exact ⟨hb2, h0, h1, by rw [hb0, hb1]; linear_combination 2 * hβ2R⟩
      · by_cases hk1 : k = 1
        · subst hk1
          have hTk : (nebTopOuter10Tets R₀)[1]'(by rwa [hOuterLen]) =
              (c_top, BraidClosure.mkR3 (-R₀) (-R₀) 2, BraidClosure.mkR3 R₀ R₀ 2, BraidClosure.mkR3 (-R₀) R₀ 2) := rfl
          rw [hTk] at hb_def
          obtain ⟨c0, c1, c2⟩ := hComb3 β₁ β₂ β₃ (-R₀) (-R₀) 2 R₀ R₀ 2 (-R₀) R₀ 2 b hb_def
          have hb0 : b 0 = (β₂ - β₁ - β₃) * R₀ := by rw [c0]; ring
          have hb1 : b 1 = (β₂ + β₃ - β₁) * R₀ := by rw [c1]; ring
          have hb2 : b 2 = 2 := by linarith
          have h0 : |b 0| < R₀ := by rw [hb0]; exact hBaryAbsLt (by linarith) (by linarith)
          have h1 : |b 1| < R₀ := by rw [hb1]; exact hBaryAbsLt (by linarith) (by linarith)
          refine ⟨hμ_strict_one b (Or.inr (Or.inl ⟨hb2, h0, h1⟩)), ?_⟩
          dsimp only [OuterSig]; simp only [Nat.one_ne_zero, ↓reduceIte]
          exact ⟨hb2, h0, h1, by rw [hb0, hb1]; linear_combination 2 * hβ3R⟩
        · by_cases hk2 : k = 2
          · subst hk2
            have hTk : (nebTopOuter10Tets R₀)[2]'(by rwa [hOuterLen]) =
                (c_top, BraidClosure.mkR3 (-R₀) (-R₀) (1 / 2), BraidClosure.mkR3 R₀ (-R₀) (1 / 2), BraidClosure.mkR3 R₀ (-R₀) 2) := rfl
            rw [hTk] at hb_def
            obtain ⟨c0, c1, c2⟩ := hComb3 β₁ β₂ β₃ (-R₀) (-R₀) (1 / 2) R₀ (-R₀) (1 / 2) R₀ (-R₀) 2 b hb_def
            have hb0 : b 0 = (β₂ + β₃ - β₁) * R₀ := by rw [c0]; ring
            have hb1 : b 1 = -R₀ := by rw [c1, hβ1_eq]; ring
            have hb2 : b 2 = 1 / 2 + (3 / 2 : ℝ) * β₃ := by linarith
            have h0 : |b 0| < R₀ := by rw [hb0]; exact hBaryAbsLt (by linarith) (by linarith)
            refine ⟨hμ_strict_one b (Or.inr (Or.inr (Or.inl ⟨by rw [hb1, hAbsNegR], h0, by linarith, by linarith⟩))), ?_⟩
            dsimp only [OuterSig]; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
            exact ⟨hb1, h0, by linarith, by linarith, by rw [hb0, hb2, hβ1_eq]; linear_combination 6 * hβ2R⟩
          · by_cases hk3 : k = 3
            · subst hk3
              have hTk : (nebTopOuter10Tets R₀)[3]'(by rwa [hOuterLen]) =
                  (c_top, BraidClosure.mkR3 (-R₀) (-R₀) (1 / 2), BraidClosure.mkR3 R₀ (-R₀) 2, BraidClosure.mkR3 (-R₀) (-R₀) 2) := rfl
              rw [hTk] at hb_def
              obtain ⟨c0, c1, c2⟩ := hComb3 β₁ β₂ β₃ (-R₀) (-R₀) (1 / 2) R₀ (-R₀) 2 (-R₀) (-R₀) 2 b hb_def
              have hb0 : b 0 = (β₂ - β₁ - β₃) * R₀ := by rw [c0]; ring
              have hb1 : b 1 = -R₀ := by rw [c1, hβ1_eq]; ring
              have hb2 : b 2 = 1 / 2 + (3 / 2 : ℝ) * (β₂ + β₃) := by linarith
              have h0 : |b 0| < R₀ := by rw [hb0]; exact hBaryAbsLt (by linarith) (by linarith)
              refine ⟨hμ_strict_one b (Or.inr (Or.inr (Or.inl ⟨by rw [hb1, hAbsNegR], h0, by linarith, by linarith⟩))), ?_⟩
              dsimp only [OuterSig]; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
              exact ⟨hb1, h0, by linarith, by linarith, by rw [hb0, hb2, hβ1_eq]; linear_combination 6 * hβ3R⟩
            · by_cases hk4 : k = 4
              · subst hk4
                have hTk : (nebTopOuter10Tets R₀)[4]'(by rwa [hOuterLen]) =
                    (c_top, BraidClosure.mkR3 R₀ R₀ (1 / 2), BraidClosure.mkR3 (-R₀) R₀ (1 / 2), BraidClosure.mkR3 (-R₀) R₀ 2) := rfl
                rw [hTk] at hb_def
                obtain ⟨c0, c1, c2⟩ := hComb3 β₁ β₂ β₃ R₀ R₀ (1 / 2) (-R₀) R₀ (1 / 2) (-R₀) R₀ 2 b hb_def
                have hb0 : b 0 = (β₁ - β₂ - β₃) * R₀ := by rw [c0]; ring
                have hb1 : b 1 = R₀ := by rw [c1, hβ1_eq]; ring
                have hb2 : b 2 = 1 / 2 + (3 / 2 : ℝ) * β₃ := by linarith
                have h0 : |b 0| < R₀ := by rw [hb0]; exact hBaryAbsLt (by linarith) (by linarith)
                refine ⟨hμ_strict_one b (Or.inr (Or.inr (Or.inl ⟨by rw [hb1, hAbsR], h0, by linarith, by linarith⟩))), ?_⟩
                dsimp only [OuterSig]; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
                exact ⟨hb1, h0, by linarith, by linarith, by rw [hb0, hb2, hβ1_eq]; linear_combination 6 * hβ2R⟩
              · by_cases hk5 : k = 5
                · subst hk5
                  have hTk : (nebTopOuter10Tets R₀)[5]'(by rwa [hOuterLen]) =
                      (c_top, BraidClosure.mkR3 R₀ R₀ (1 / 2), BraidClosure.mkR3 (-R₀) R₀ 2, BraidClosure.mkR3 R₀ R₀ 2) := rfl
                  rw [hTk] at hb_def
                  obtain ⟨c0, c1, c2⟩ := hComb3 β₁ β₂ β₃ R₀ R₀ (1 / 2) (-R₀) R₀ 2 R₀ R₀ 2 b hb_def
                  have hb0 : b 0 = (β₁ + β₃ - β₂) * R₀ := by rw [c0]; ring
                  have hb1 : b 1 = R₀ := by rw [c1, hβ1_eq]; ring
                  have hb2 : b 2 = 1 / 2 + (3 / 2 : ℝ) * (β₂ + β₃) := by linarith
                  have h0 : |b 0| < R₀ := by rw [hb0]; exact hBaryAbsLt (by linarith) (by linarith)
                  refine ⟨hμ_strict_one b (Or.inr (Or.inr (Or.inl ⟨by rw [hb1, hAbsR], h0, by linarith, by linarith⟩))), ?_⟩
                  dsimp only [OuterSig]; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
                  exact ⟨hb1, h0, by linarith, by linarith, by rw [hb0, hb2, hβ1_eq]; linear_combination 6 * hβ3R⟩
                · by_cases hk6 : k = 6
                  · subst hk6
                    have hTk : (nebTopOuter10Tets R₀)[6]'(by rwa [hOuterLen]) =
                        (c_top, BraidClosure.mkR3 (-R₀) R₀ (1 / 2), BraidClosure.mkR3 (-R₀) (-R₀) (1 / 2), BraidClosure.mkR3 (-R₀) (-R₀) 2) := rfl
                    rw [hTk] at hb_def
                    obtain ⟨c0, c1, c2⟩ := hComb3 β₁ β₂ β₃ (-R₀) R₀ (1 / 2) (-R₀) (-R₀) (1 / 2) (-R₀) (-R₀) 2 b hb_def
                    have hb0 : b 0 = -R₀ := by rw [c0, hβ1_eq]; ring
                    have hb1 : b 1 = (β₁ - β₂ - β₃) * R₀ := by rw [c1]; ring
                    have hb2 : b 2 = 1 / 2 + (3 / 2 : ℝ) * β₃ := by linarith
                    have h1 : |b 1| < R₀ := by rw [hb1]; exact hBaryAbsLt (by linarith) (by linarith)
                    refine ⟨hμ_strict_one b (Or.inr (Or.inr (Or.inr ⟨by rw [hb0, hAbsNegR], h1, by linarith, by linarith⟩))), ?_⟩
                    dsimp only [OuterSig]; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
                    exact ⟨hb0, h1, by linarith, by linarith, by rw [hb1, hb2, hβ1_eq]; linear_combination 6 * hβ2R⟩
                  · by_cases hk7 : k = 7
                    · subst hk7
                      have hTk : (nebTopOuter10Tets R₀)[7]'(by rwa [hOuterLen]) =
                          (c_top, BraidClosure.mkR3 (-R₀) R₀ (1 / 2), BraidClosure.mkR3 (-R₀) (-R₀) 2, BraidClosure.mkR3 (-R₀) R₀ 2) := rfl
                      rw [hTk] at hb_def
                      obtain ⟨c0, c1, c2⟩ := hComb3 β₁ β₂ β₃ (-R₀) R₀ (1 / 2) (-R₀) (-R₀) 2 (-R₀) R₀ 2 b hb_def
                      have hb0 : b 0 = -R₀ := by rw [c0, hβ1_eq]; ring
                      have hb1 : b 1 = (β₁ + β₃ - β₂) * R₀ := by rw [c1]; ring
                      have hb2 : b 2 = 1 / 2 + (3 / 2 : ℝ) * (β₂ + β₃) := by linarith
                      have h1 : |b 1| < R₀ := by rw [hb1]; exact hBaryAbsLt (by linarith) (by linarith)
                      refine ⟨hμ_strict_one b (Or.inr (Or.inr (Or.inr ⟨by rw [hb0, hAbsNegR], h1, by linarith, by linarith⟩))), ?_⟩
                      dsimp only [OuterSig]; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
                      exact ⟨hb0, h1, by linarith, by linarith, by rw [hb1, hb2, hβ1_eq]; linear_combination 6 * hβ3R⟩
                    · by_cases hk8 : k = 8
                      · subst hk8
                        have hTk : (nebTopOuter10Tets R₀)[8]'(by rwa [hOuterLen]) =
                            (c_top, BraidClosure.mkR3 R₀ (-R₀) (1 / 2), BraidClosure.mkR3 R₀ R₀ (1 / 2), BraidClosure.mkR3 R₀ R₀ 2) := rfl
                        rw [hTk] at hb_def
                        obtain ⟨c0, c1, c2⟩ := hComb3 β₁ β₂ β₃ R₀ (-R₀) (1 / 2) R₀ R₀ (1 / 2) R₀ R₀ 2 b hb_def
                        have hb0 : b 0 = R₀ := by rw [c0, hβ1_eq]; ring
                        have hb1 : b 1 = (β₂ + β₃ - β₁) * R₀ := by rw [c1]; ring
                        have hb2 : b 2 = 1 / 2 + (3 / 2 : ℝ) * β₃ := by linarith
                        have h1 : |b 1| < R₀ := by rw [hb1]; exact hBaryAbsLt (by linarith) (by linarith)
                        refine ⟨hμ_strict_one b (Or.inr (Or.inr (Or.inr ⟨by rw [hb0, hAbsR], h1, by linarith, by linarith⟩))), ?_⟩
                        dsimp only [OuterSig]; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
                        exact ⟨hb0, h1, by linarith, by linarith, by rw [hb1, hb2, hβ1_eq]; linear_combination 6 * hβ2R⟩
                      · have hk9 : k = 9 := by omega
                        subst hk9
                        have hTk : (nebTopOuter10Tets R₀)[9]'(by rwa [hOuterLen]) =
                            (c_top, BraidClosure.mkR3 R₀ (-R₀) (1 / 2), BraidClosure.mkR3 R₀ R₀ 2, BraidClosure.mkR3 R₀ (-R₀) 2) := rfl
                        rw [hTk] at hb_def
                        obtain ⟨c0, c1, c2⟩ := hComb3 β₁ β₂ β₃ R₀ (-R₀) (1 / 2) R₀ R₀ 2 R₀ (-R₀) 2 b hb_def
                        have hb0 : b 0 = R₀ := by rw [c0, hβ1_eq]; ring
                        have hb1 : b 1 = (β₂ - β₁ - β₃) * R₀ := by rw [c1]; ring
                        have hb2 : b 2 = 1 / 2 + (3 / 2 : ℝ) * (β₂ + β₃) := by linarith
                        have h1 : |b 1| < R₀ := by rw [hb1]; exact hBaryAbsLt (by linarith) (by linarith)
                        refine ⟨hμ_strict_one b (Or.inr (Or.inr (Or.inr ⟨by rw [hb0, hAbsR], h1, by linarith, by linarith⟩))), ?_⟩
                        dsimp only [OuterSig]; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
                        exact ⟨hb0, h1, by linarith, by linarith, by rw [hb1, hb2, hβ1_eq]; linear_combination 6 * hβ3R⟩

    have hOutZGe : ∀ {k : ℕ} {b : R3}, OuterSig k b → 1 / 2 < b 2 := by
      intro k b hs
      dsimp only [OuterSig] at hs
      split_ifs at hs <;> linarith

    have hOutGe2 : ∀ {k : ℕ} {b : R3}, 2 ≤ k → OuterSig k b → b 2 < 2 := by
      intro k b hk2 hs
      dsimp only [OuterSig] at hs
      split_ifs at hs <;> try omega
      all_goals linarith

    have hOutGe4 : ∀ {k : ℕ} {b : R3}, 4 ≤ k → OuterSig k b → -R₀ < b 1 := by
      intro k b hk4 hs
      dsimp only [OuterSig] at hs
      split_ifs at hs <;> try omega
      · linarith [hs.1]
      · linarith [hs.1]
      · exact (abs_lt.mp hs.2.1).1
      · exact (abs_lt.mp hs.2.1).1
      · exact (abs_lt.mp hs.2.1).1
      · exact (abs_lt.mp hs.2.1).1

    have hOutGe6 : ∀ {k : ℕ} {b : R3}, 6 ≤ k → OuterSig k b → b 1 < R₀ := by
      intro k b hk6 hs
      dsimp only [OuterSig] at hs
      split_ifs at hs <;> try omega
      · exact (abs_lt.mp hs.2.1).2
      · exact (abs_lt.mp hs.2.1).2
      · exact (abs_lt.mp hs.2.1).2
      · exact (abs_lt.mp hs.2.1).2

    have hOutGe8 : ∀ {k : ℕ} {b : R3}, 8 ≤ k → OuterSig k b → b 0 = R₀ := by
      intro k b hk8 hs
      dsimp only [OuterSig] at hs
      split_ifs at hs <;> try omega
      · exact hs.1
      · exact hs.1

    have hOuterSigLt : ∀ {k₁ k₂ : ℕ} {b : R3},
        k₁ < k₂ → k₂ < 10 → OuterSig k₁ b → OuterSig k₂ b → False := by
      intro k₁ k₂ b hlt hk2 hs1 hs2
      by_cases h0 : k₁ = 0
      · rw [h0] at hs1 hlt
        dsimp only [OuterSig] at hs1; simp only [↓reduceIte] at hs1
        by_cases h1 : k₂ = 1
        · rw [h1] at hs2
          dsimp only [OuterSig] at hs2; simp only [Nat.one_ne_zero, ↓reduceIte] at hs2
          linarith
        · linarith [hs1.1, hOutGe2 (by omega) hs2]
      · by_cases h1 : k₁ = 1
        · rw [h1] at hs1 hlt
          dsimp only [OuterSig] at hs1; simp only [Nat.one_ne_zero, ↓reduceIte] at hs1
          linarith [hs1.1, hOutGe2 (by omega) hs2]
        · by_cases h2 : k₁ = 2
          · rw [h2] at hs1 hlt
            dsimp only [OuterSig] at hs1; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at hs1
            by_cases h3 : k₂ = 3
            · rw [h3] at hs2
              dsimp only [OuterSig] at hs2; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at hs2
              linarith
            · linarith [hs1.1, hOutGe4 (by omega) hs2]
          · by_cases h3 : k₁ = 3
            · rw [h3] at hs1 hlt
              dsimp only [OuterSig] at hs1; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at hs1
              linarith [hs1.1, hOutGe4 (by omega) hs2]
            · by_cases h4 : k₁ = 4
              · rw [h4] at hs1 hlt
                dsimp only [OuterSig] at hs1; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at hs1
                by_cases h5 : k₂ = 5
                · rw [h5] at hs2
                  dsimp only [OuterSig] at hs2; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at hs2
                  linarith
                · linarith [hs1.1, hOutGe6 (by omega) hs2]
              · by_cases h5 : k₁ = 5
                · rw [h5] at hs1 hlt
                  dsimp only [OuterSig] at hs1; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at hs1
                  linarith [hs1.1, hOutGe6 (by omega) hs2]
                · by_cases h6 : k₁ = 6
                  · rw [h6] at hs1 hlt
                    dsimp only [OuterSig] at hs1; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at hs1
                    by_cases h7 : k₂ = 7
                    · rw [h7] at hs2
                      dsimp only [OuterSig] at hs2; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at hs2
                      linarith
                    · linarith [hs1.1, hOutGe8 (by omega) hs2]
                  · by_cases h7 : k₁ = 7
                    · rw [h7] at hs1 hlt
                      dsimp only [OuterSig] at hs1; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at hs1
                      linarith [hs1.1, hOutGe8 (by omega) hs2]
                    · have hk1_8 : k₁ = 8 := by omega
                      have hk2_9 : k₂ = 9 := by omega
                      rw [hk1_8] at hs1
                      rw [hk2_9] at hs2
                      dsimp only [OuterSig] at hs1 hs2
                      simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at hs1 hs2
                      linarith

    have hOuterSigDisj : ∀ {k₁ k₂ : ℕ} {b : R3},
        k₁ < 10 → k₂ < 10 → k₁ ≠ k₂ → OuterSig k₁ b → OuterSig k₂ b → False := by
      intro k₁ k₂ b hk1 hk2 hne hs1 hs2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hOuterSigLt hlt hk2 hs1 hs2
      · exact hOuterSigLt hgt hk1 hs2 hs1

    have hTopGetBase : ∀ (j : ℕ) (hj : j < L_top.length) (hjb : j < tris.length),
        L_top[j]'hj = (c_top, liftPt2D (1 / 2) (tris[j]'hjb).1,
          liftPt2D (1 / 2) (tris[j]'hjb).2.2, liftPt2D (1 / 2) (tris[j]'hjb).2.1) := by
      intro j hj hjb
      have hj' : j < (nebTopSlabTets R₀ tris).length := hj
      change (nebTopSlabTets R₀ tris)[j]'hj' = _
      dsimp only [nebTopSlabTets] at hj' ⊢
      rw [List.getElem_append_left (by simp only [List.length_map]; exact hjb), List.getElem_map]

    have hTopGetOuter : ∀ (j : ℕ) (hj : j < L_top.length) (hjb : ¬ j < tris.length),
        L_top[j]'hj = (nebTopOuter10Tets R₀)[j - tris.length]'(by rw [hOuterLen]; rw [hTopSlabLen] at hj; omega) := by
      intro j hj hjb
      have hj' : j < (nebTopSlabTets R₀ tris).length := hj
      change (nebTopSlabTets R₀ tris)[j]'hj' = _
      dsimp only [nebTopSlabTets] at hj' ⊢
      rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
      congr 1; simp only [List.length_map]

    have hOuterFirst : ∀ (k : ℕ) (hk : k < 10),
        ((nebTopOuter10Tets R₀)[k]'(by rwa [hOuterLen])).1 = c_top := by
      intro k hk
      by_cases h0 : k = 0; · subst h0; rfl
      by_cases h1 : k = 1; · subst h1; rfl
      by_cases h2 : k = 2; · subst h2; rfl
      by_cases h3 : k = 3; · subst h3; rfl
      by_cases h4 : k = 4; · subst h4; rfl
      by_cases h5 : k = 5; · subst h5; rfl
      by_cases h6 : k = 6; · subst h6; rfl
      by_cases h7 : k = 7; · subst h7; rfl
      by_cases h8 : k = 8; · subst h8; rfl
      have h9 : k = 9 := by omega
      subst h9; rfl

    have hTopIntProp : ∀ (j : ℕ) (hj : j < L_top.length) (x : R3),
        x ∈ interior (polyCellSet (tetCell (L_top[j]'hj))) →
        0 < μ_top x ∧
        let b := c_top + (μ_top x)⁻¹ • (x - c_top)
        if hjb : j < tris.length then
          b 2 = 1 / 2 ∧ (b 0, b 1) ∈ triInt2D (tris[j]'hjb)
        else
          OuterSig (j - tris.length) b := by
      intro j hj x hx
      let T := L_top[j]'hj
      have hDT : 0 < tetDet T := hTopDet T (List.getElem_mem hj)
      obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hws, hx_eq⟩ := hIntBary T hDT x hx
      have hT1 : T.1 = c_top := by
        dsimp only [T]
        by_cases hjb : j < tris.length
        · rw [hTopGetBase j hj hjb]
        · rw [hTopGetOuter j hj hjb]
          exact hOuterFirst (j - tris.length) (by rw [hTopSlabLen] at hj; omega)
      let s := w₁ + w₂ + w₃
      have hs_pos : 0 < s := by dsimp [s]; linarith
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      let β₁ := w₁ / s; let β₂ := w₂ / s; let β₃ := w₃ / s
      have hβ1 : 0 < β₁ := div_pos hw1 hs_pos
      have hβ2 : 0 < β₂ := div_pos hw2 hs_pos
      have hβ3 : 0 < β₃ := div_pos hw3 hs_pos
      have hβs : β₁ + β₂ + β₃ = 1 := by dsimp [β₁, β₂, β₃, s]; field_simp [hs_ne]
      let b_loc := β₁ • T.2.1 + β₂ • T.2.2.1 + β₃ • T.2.2.2
      have hx_ray : x = c_top + s • (b_loc - c_top) := by
        have hw0_eq : w₀ = 1 - s := by dsimp [s]; linarith
        refine hExtR3 ?_ ?_ ?_ <;>
          { conv_lhs => rw [hx_eq]
            rw [hT1, hw0_eq]
            dsimp only [b_loc, β₁, β₂, β₃]
            simp only [hAddApp, hSubApp, hSmulApp]
            field_simp [hs_ne]
            ring }
      by_cases hjb : j < tris.length
      · have hT_eq : T = (c_top, liftPt2D (1 / 2) (tris[j]'hjb).1,
            liftPt2D (1 / 2) (tris[j]'hjb).2.2, liftPt2D (1 / 2) (tris[j]'hjb).2.1) :=
          hTopGetBase j hj hjb
        let t := tris[j]'hjb
        have ht_mem : t ∈ tris := List.getElem_mem hjb
        obtain ⟨ht1, ht2, ht3⟩ := hTriVertsInSq t ht_mem
        have hb_xy : (b_loc 0, b_loc 1) = β₁ • t.1 + β₃ • t.2.1 + β₂ • t.2.2 := by
          dsimp only [b_loc]; rw [hT_eq]
          ext <;> { simp only [liftPt2D, hAddApp, hSmulApp, hMk0, hMk1,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring }
        have hb_z : b_loc 2 = 1 / 2 := by
          dsimp only [b_loc]; rw [hT_eq]
          simp only [liftPt2D, hAddApp, hSmulApp, hMk2]; linarith
        obtain ⟨hb_int, hb_sq⟩ :=
          (hTri2DBary t (hDet2D t ht_mem)).2.2 β₁ β₃ β₂ hβ1 hβ3 hβ2 (by linarith)
        obtain ⟨hb0_lt, hb1_lt⟩ := hb_sq R₀ hR₀ ht1 ht2 ht3
        rw [← hb_xy] at hb_int hb0_lt hb1_lt
        have hμ_b : μ_top b_loc = 1 := hμ_strict_one b_loc (Or.inl ⟨hb_z, hb0_lt, hb1_lt⟩)
        have hμ_x : μ_top x = s := by
          rw [hx_ray, hμ_homog (b_loc - c_top) s (le_of_lt hs_pos), add_sub_cancel, hμ_b, mul_one]
        have hb_eq : c_top + (μ_top x)⁻¹ • (x - c_top) = b_loc := by
          rw [hμ_x, hx_ray, add_sub_cancel_left, inv_smul_smul₀ hs_ne, add_sub_cancel]
        refine ⟨by linarith, ?_⟩
        simp only [hjb, ↓reduceDIte, hb_eq]
        exact ⟨hb_z, hb_int⟩
      · have hk : j - tris.length < 10 := by rw [hTopSlabLen] at hj; omega
        have hT_eq : T = (nebTopOuter10Tets R₀)[j - tris.length]'(by rwa [hOuterLen]) :=
          hTopGetOuter j hj hjb
        have hbloc_eq : b_loc = β₁ • ((nebTopOuter10Tets R₀)[j - tris.length]'(by rwa [hOuterLen])).2.1 +
            β₂ • ((nebTopOuter10Tets R₀)[j - tris.length]'(by rwa [hOuterLen])).2.2.1 +
            β₃ • ((nebTopOuter10Tets R₀)[j - tris.length]'(by rwa [hOuterLen])).2.2.2 := by
          dsimp only [b_loc]; rw [hT_eq]
        obtain ⟨hμ_b, hSig⟩ := hOuterIntSig (j - tris.length) hk β₁ β₂ β₃ b_loc hβ1 hβ2 hβ3 hβs hbloc_eq
        have hμ_x : μ_top x = s := by
          rw [hx_ray, hμ_homog (b_loc - c_top) s (le_of_lt hs_pos), add_sub_cancel, hμ_b, mul_one]
        have hb_eq : c_top + (μ_top x)⁻¹ • (x - c_top) = b_loc := by
          rw [hμ_x, hx_ray, add_sub_cancel_left, inv_smul_smul₀ hs_ne, add_sub_cancel]
        refine ⟨by linarith, ?_⟩
        simp only [hjb, ↓reduceDIte, hb_eq]
        exact hSig

    refine ⟨hTopDet, ?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨T, hT, rfl⟩
      exact (hTetBaryAll T T (hTopDet T hT)).2.2.1
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hi_len : i.val < L_top.length := by simpa only [List.length_map] using i.isLt
      have hj_len : j.val < L_top.length := by simpa only [List.length_map] using j.isLt
      have hGet₁ : (L_top.map tetCell)[i] = tetCell (L_top[i.val]'hi_len) := by
        change (L_top.map tetCell)[i.val]'i.isLt = _; rw [List.getElem_map]
      have hGet₂ : (L_top.map tetCell)[j] = tetCell (L_top[j.val]'hj_len) := by
        change (L_top.map tetCell)[j.val]'j.isLt = _; rw [List.getElem_map]
      rw [hGet₁] at hxi
      rw [hGet₂] at hxj
      obtain ⟨_, hProp₁⟩ := hTopIntProp i.val hi_len x hxi
      obtain ⟨_, hProp₂⟩ := hTopIntProp j.val hj_len x hxj
      let b := c_top + (μ_top x)⁻¹ • (x - c_top)
      change (if hjb : i.val < tris.length then _ else _) at hProp₁
      change (if hjb : j.val < tris.length then _ else _) at hProp₂
      have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases hi_b : i.val < tris.length
      · simp only [hi_b, ↓reduceDIte] at hProp₁
        by_cases hj_b : j.val < tris.length
        · simp only [hj_b, ↓reduceDIte] at hProp₂
          exact Set.disjoint_left.mp (hTriDisjIdx hi_b hj_b hij_val) hProp₁.2 hProp₂.2
        · simp only [hj_b, ↓reduceDIte] at hProp₂
          linarith [hProp₁.1, hOutZGe hProp₂]
      · simp only [hi_b, ↓reduceDIte] at hProp₁
        have hk₁ : i.val - tris.length < 10 := by rw [hTopSlabLen] at hi_len; omega
        by_cases hj_b : j.val < tris.length
        · simp only [hj_b, ↓reduceDIte] at hProp₂
          linarith [hProp₂.1, hOutZGe hProp₁]
        · simp only [hj_b, ↓reduceDIte] at hProp₂
          have hk₂ : j.val - tris.length < 10 := by rw [hTopSlabLen] at hj_len; omega
          exact hOuterSigDisj hk₁ hk₂ (by omega) hProp₁ hProp₂
    · ext x
      constructor
      · intro hx
        let s := μ_top x
        have hs0 : 0 ≤ s := hμ_nonneg x
        have hs1 : s ≤ 1 := (hμ_le_one_iff x).mpr hx
        rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
        · have hx_ctop : x = c_top := (hμ_zero_iff x).mp hs_zero.symm
          let T₀ : Tet3 := (c_top, BraidClosure.mkR3 (-R₀) (-R₀) 2,
            BraidClosure.mkR3 R₀ (-R₀) 2, BraidClosure.mkR3 R₀ R₀ 2)
          have hT₀_mem : T₀ ∈ L_top :=
            List.mem_append_right _ (hOutMem 0 (by omega) T₀ rfl)
          refine ⟨tetCell T₀, List.mem_map_of_mem hT₀_mem,
            ((hConj1 T₀ T₀ (hTopDet T₀ hT₀_mem)).1 x).mpr
              ⟨1, 0, 0, 0, le_of_lt zero_lt_one, le_refl 0, le_refl 0, le_refl 0, by ring, ?_⟩⟩
          rw [hx_ctop]; dsimp only [T₀]; simp only [one_smul, zero_smul, add_zero]
        · have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          let b : R3 := c_top + s⁻¹ • (x - c_top)
          have hx_comb : x = (1 - s) • c_top + s • b := by
            dsimp only [b]
            refine hExtR3 ?_ ?_ ?_ <;>
              { simp only [hAddApp, hSubApp, hSmulApp]; field_simp [hs_ne]; ring }
          have hμ_b : μ_top b = 1 := by
            dsimp only [b]
            rw [hμ_homog (x - c_top) s⁻¹ (inv_nonneg.mpr (le_of_lt hs_pos)), add_sub_cancel]
            exact inv_mul_cancel₀ hs_ne
          obtain ⟨hb_box, hb_face⟩ := hμ_one_faces b hμ_b
          obtain ⟨hb0_abs, hb1_abs, hb2_lo, hb2_hi⟩ := hb_box
          rcases abs_le.mp hb0_abs with ⟨hb0_lo, hb0_hi⟩
          rcases abs_le.mp hb1_abs with ⟨hb1_lo, hb1_hi⟩
          let ζ_z := (b 2 - 1 / 2) / (3 / 2 : ℝ)
          have hζz0 : 0 ≤ ζ_z := div_nonneg (by linarith) (by norm_num)
          have hζz1 : ζ_z ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith)
          have hTwoR0_pos : 0 < 2 * R₀ := by linarith
          rcases hb_face with hb2_half | hb2_two | hb1_neg | hb1_pos | hb0_neg | hb0_pos
          · 
            have hxy_sq : (b 0, b 1) ∈ closedSquare2 R₀ := ⟨hb0_abs, hb1_abs⟩
            rw [← hCov, Set.mem_iUnion₂] at hxy_sq
            rcases hxy_sq with ⟨t, ht, hxy_hull⟩
            obtain ⟨γ₀, γ₁, γ₂, hγ0, hγ1, hγ2, hγs, hxy_eq⟩ :=
              (hTri2DBary t (hDet2D t ht)).1 (b 0, b 1) hxy_hull
            have hb0_eq : b 0 = γ₀ * t.1.1 + γ₁ * t.2.1.1 + γ₂ * t.2.2.1 := by
              have := congrArg Prod.fst hxy_eq
              simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using this
            have hb1_eq : b 1 = γ₀ * t.1.2 + γ₁ * t.2.1.2 + γ₂ * t.2.2.2 := by
              have := congrArg Prod.snd hxy_eq
              simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using this
            let T : Tet3 :=
              (c_top, liftPt2D (1 / 2) t.1, liftPt2D (1 / 2) t.2.2, liftPt2D (1 / 2) t.2.1)
            have hT_mem : T ∈ L_top := List.mem_append_left _ (List.mem_map_of_mem ht)
            have hs0_le : 0 ≤ s := le_of_lt hs_pos
            refine ⟨tetCell T, List.mem_map_of_mem hT_mem,
              ((hConj1 T T (hTopDet T hT_mem)).1 x).mpr
                ⟨1 - s, s * γ₀, s * γ₂, s * γ₁,
                  by linarith, mul_nonneg hs0_le hγ0, mul_nonneg hs0_le hγ2, mul_nonneg hs0_le hγ1,
                  by linear_combination s * hγs, ?_⟩⟩
            rw [hx_comb]
            refine hExtR3 ?_ ?_ ?_
            · dsimp only [T, c_top, liftPt2D]; simp only [hAddApp, hSmulApp, hMk0]; rw [hb0_eq]; ring
            · dsimp only [T, c_top, liftPt2D]; simp only [hAddApp, hSmulApp, hMk1]; rw [hb1_eq]; ring
            · dsimp only [T, c_top, liftPt2D]; simp only [hAddApp, hSmulApp, hMk2]; rw [hb2_half]
              linear_combination -((1 / 2 : ℝ) * s) * hγs
          · 
            let ξ := (b 0 + R₀) / (2 * R₀)
            let ζ := (b 1 + R₀) / (2 * R₀)
            refine hRectCover
              (BraidClosure.mkR3 (-R₀) (-R₀) 2) (BraidClosure.mkR3 R₀ (-R₀) 2)
              (BraidClosure.mkR3 R₀ R₀ 2) (BraidClosure.mkR3 (-R₀) R₀ 2)
              b x s ξ ζ (le_of_lt hs_pos) hs1
              (div_nonneg (by linarith) (le_of_lt hTwoR0_pos))
              ((div_le_one hTwoR0_pos).mpr (by linarith))
              (div_nonneg (by linarith) (le_of_lt hTwoR0_pos))
              ((div_le_one hTwoR0_pos).mpr (by linarith))
              (hExtR3 (by simp only [hAddApp, hMk0]; ring) (by simp only [hAddApp, hMk1]) (by simp only [hAddApp, hMk2]))
              (hExtR3 (by dsimp only [ξ, ζ]; simp only [hAddApp, hSubApp, hSmulApp, hMk0]; field_simp [hR₀_ne]; ring)
                      (by dsimp only [ξ, ζ]; simp only [hAddApp, hSubApp, hSmulApp, hMk1]; field_simp [hR₀_ne]; ring)
                      (by dsimp only [ξ, ζ]; simp only [hAddApp, hSubApp, hSmulApp, hMk2]; linarith))
              hx_comb (hOutMem 0 (by omega) _ rfl) (hOutMem 1 (by omega) _ rfl)
          · 
            let ξ := (b 0 + R₀) / (2 * R₀)
            refine hRectCover
              (BraidClosure.mkR3 (-R₀) (-R₀) (1 / 2)) (BraidClosure.mkR3 R₀ (-R₀) (1 / 2))
              (BraidClosure.mkR3 R₀ (-R₀) 2) (BraidClosure.mkR3 (-R₀) (-R₀) 2)
              b x s ξ ζ_z (le_of_lt hs_pos) hs1
              (div_nonneg (by linarith) (le_of_lt hTwoR0_pos))
              ((div_le_one hTwoR0_pos).mpr (by linarith))
              hζz0 hζz1
              (hExtR3 (by simp only [hAddApp, hMk0]; ring) (by simp only [hAddApp, hMk1]) (by simp only [hAddApp, hMk2]))
              (hExtR3 (by dsimp only [ξ, ζ_z]; simp only [hAddApp, hSubApp, hSmulApp, hMk0]; field_simp [hR₀_ne]; ring)
                      (by dsimp only [ξ, ζ_z]; simp only [hAddApp, hSubApp, hSmulApp, hMk1]; linarith)
                      (by dsimp only [ξ, ζ_z]; simp only [hAddApp, hSubApp, hSmulApp, hMk2]; ring))
              hx_comb (hOutMem 2 (by omega) _ rfl) (hOutMem 3 (by omega) _ rfl)
          · 
            let ξ := (R₀ - b 0) / (2 * R₀)
            refine hRectCover
              (BraidClosure.mkR3 R₀ R₀ (1 / 2)) (BraidClosure.mkR3 (-R₀) R₀ (1 / 2))
              (BraidClosure.mkR3 (-R₀) R₀ 2) (BraidClosure.mkR3 R₀ R₀ 2)
              b x s ξ ζ_z (le_of_lt hs_pos) hs1
              (div_nonneg (by linarith) (le_of_lt hTwoR0_pos))
              ((div_le_one hTwoR0_pos).mpr (by linarith))
              hζz0 hζz1
              (hExtR3 (by simp only [hAddApp, hMk0]; ring) (by simp only [hAddApp, hMk1]) (by simp only [hAddApp, hMk2]))
              (hExtR3 (by dsimp only [ξ, ζ_z]; simp only [hAddApp, hSubApp, hSmulApp, hMk0]; field_simp [hR₀_ne]; ring)
                      (by dsimp only [ξ, ζ_z]; simp only [hAddApp, hSubApp, hSmulApp, hMk1]; linarith)
                      (by dsimp only [ξ, ζ_z]; simp only [hAddApp, hSubApp, hSmulApp, hMk2]; ring))
              hx_comb (hOutMem 4 (by omega) _ rfl) (hOutMem 5 (by omega) _ rfl)
          · 
            let ξ := (R₀ - b 1) / (2 * R₀)
            refine hRectCover
              (BraidClosure.mkR3 (-R₀) R₀ (1 / 2)) (BraidClosure.mkR3 (-R₀) (-R₀) (1 / 2))
              (BraidClosure.mkR3 (-R₀) (-R₀) 2) (BraidClosure.mkR3 (-R₀) R₀ 2)
              b x s ξ ζ_z (le_of_lt hs_pos) hs1
              (div_nonneg (by linarith) (le_of_lt hTwoR0_pos))
              ((div_le_one hTwoR0_pos).mpr (by linarith))
              hζz0 hζz1
              (hExtR3 (by simp only [hAddApp, hMk0]) (by simp only [hAddApp, hMk1]; ring) (by simp only [hAddApp, hMk2]))
              (hExtR3 (by dsimp only [ξ, ζ_z]; simp only [hAddApp, hSubApp, hSmulApp, hMk0]; linarith)
                      (by dsimp only [ξ, ζ_z]; simp only [hAddApp, hSubApp, hSmulApp, hMk1]; field_simp [hR₀_ne]; ring)
                      (by dsimp only [ξ, ζ_z]; simp only [hAddApp, hSubApp, hSmulApp, hMk2]; ring))
              hx_comb (hOutMem 6 (by omega) _ rfl) (hOutMem 7 (by omega) _ rfl)
          · 
            let ξ := (b 1 + R₀) / (2 * R₀)
            refine hRectCover
              (BraidClosure.mkR3 R₀ (-R₀) (1 / 2)) (BraidClosure.mkR3 R₀ R₀ (1 / 2))
              (BraidClosure.mkR3 R₀ R₀ 2) (BraidClosure.mkR3 R₀ (-R₀) 2)
              b x s ξ ζ_z (le_of_lt hs_pos) hs1
              (div_nonneg (by linarith) (le_of_lt hTwoR0_pos))
              ((div_le_one hTwoR0_pos).mpr (by linarith))
              hζz0 hζz1
              (hExtR3 (by simp only [hAddApp, hMk0]) (by simp only [hAddApp, hMk1]; ring) (by simp only [hAddApp, hMk2]))
              (hExtR3 (by dsimp only [ξ, ζ_z]; simp only [hAddApp, hSubApp, hSmulApp, hMk0]; linarith)
                      (by dsimp only [ξ, ζ_z]; simp only [hAddApp, hSubApp, hSmulApp, hMk1]; field_simp [hR₀_ne]; ring)
                      (by dsimp only [ξ, ζ_z]; simp only [hAddApp, hSubApp, hSmulApp, hMk2]; ring))
              hx_comb (hOutMem 8 (by omega) _ rfl) (hOutMem 9 (by omega) _ rfl)
      · rintro ⟨H, hH, hxH⟩
        rcases List.mem_map.mp hH with ⟨T, hT, hHT⟩
        rw [← hHT] at hxH
        have hDT := hTopDet T hT
        have hc_in : c_top ∈ box3D R₀ (1 / 2) 2 := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only [c_top]; rw [hMk0, abs_zero]; exact le_of_lt hR₀
          · dsimp only [c_top]; rw [hMk1, abs_zero]; exact le_of_lt hR₀
          · dsimp only [c_top]; rw [hMk2]; norm_num
          · dsimp only [c_top]; rw [hMk2]; norm_num
        have h12_le_2 : (1 / 2 : ℝ) ≤ 2 := by norm_num
        have hCorIn : ∀ (sx sy : ℝ) (z : ℝ),
            (sx = R₀ ∨ sx = -R₀) → (sy = R₀ ∨ sy = -R₀) → 1 / 2 ≤ z → z ≤ 2 →
            BraidClosure.mkR3 sx sy z ∈ box3D R₀ (1 / 2) 2 := by
          intro sx sy z hsx hsy hza hzb
          refine ⟨?_, ?_, hza, hzb⟩
          · rw [hMk0]; rcases hsx with h | h <;> rw [h] <;> simp only [abs_neg, abs_of_pos hR₀, le_refl]
          · rw [hMk1]; rcases hsy with h | h <;> rw [h] <;> simp only [abs_neg, abs_of_pos hR₀, le_refl]
        have hc_mm_lo := hCorIn (-R₀) (-R₀) (1 / 2) (Or.inr rfl) (Or.inr rfl) (le_refl _) h12_le_2
        have hc_pm_lo := hCorIn R₀ (-R₀) (1 / 2) (Or.inl rfl) (Or.inr rfl) (le_refl _) h12_le_2
        have hc_pp_lo := hCorIn R₀ R₀ (1 / 2) (Or.inl rfl) (Or.inl rfl) (le_refl _) h12_le_2
        have hc_mp_lo := hCorIn (-R₀) R₀ (1 / 2) (Or.inr rfl) (Or.inl rfl) (le_refl _) h12_le_2
        have hc_mm_hi := hCorIn (-R₀) (-R₀) 2 (Or.inr rfl) (Or.inr rfl) h12_le_2 (le_refl _)
        have hc_pm_hi := hCorIn R₀ (-R₀) 2 (Or.inl rfl) (Or.inr rfl) h12_le_2 (le_refl _)
        have hc_pp_hi := hCorIn R₀ R₀ 2 (Or.inl rfl) (Or.inl rfl) h12_le_2 (le_refl _)
        have hc_mp_hi := hCorIn (-R₀) R₀ 2 (Or.inr rfl) (Or.inl rfl) h12_le_2 (le_refl _)
        rcases List.mem_append.mp hT with hBase | hOut
        · rcases List.mem_map.mp hBase with ⟨t, ht, hEq⟩
          rw [← hEq] at hDT hxH
          obtain ⟨ht1, ht2, ht3⟩ := hTriVertsInSq t ht
          exact hTetSubBox hDT hc_in
            (hLiftInBox ht1 (le_refl _) h12_le_2)
            (hLiftInBox ht3 (le_refl _) h12_le_2)
            (hLiftInBox ht2 (le_refl _) h12_le_2) x hxH
        · simp only [nebTopOuter10Tets, List.mem_cons, List.not_mem_nil, or_false] at hOut
          rcases hOut with h | h | h | h | h | h | h | h | h | h
          · rw [h] at hDT hxH; exact hTetSubBox hDT hc_in hc_mm_hi hc_pm_hi hc_pp_hi x hxH
          · rw [h] at hDT hxH; exact hTetSubBox hDT hc_in hc_mm_hi hc_pp_hi hc_mp_hi x hxH
          · rw [h] at hDT hxH; exact hTetSubBox hDT hc_in hc_mm_lo hc_pm_lo hc_pm_hi x hxH
          · rw [h] at hDT hxH; exact hTetSubBox hDT hc_in hc_mm_lo hc_pm_hi hc_mm_hi x hxH
          · rw [h] at hDT hxH; exact hTetSubBox hDT hc_in hc_pp_lo hc_mp_lo hc_mp_hi x hxH
          · rw [h] at hDT hxH; exact hTetSubBox hDT hc_in hc_pp_lo hc_mp_hi hc_pp_hi x hxH
          · rw [h] at hDT hxH; exact hTetSubBox hDT hc_in hc_mp_lo hc_mm_lo hc_mm_hi x hxH
          · rw [h] at hDT hxH; exact hTetSubBox hDT hc_in hc_mp_lo hc_mm_hi hc_mp_hi x hxH
          · rw [h] at hDT hxH; exact hTetSubBox hDT hc_in hc_pm_lo hc_pp_lo hc_pp_hi x hxH
          · rw [h] at hDT hxH; exact hTetSubBox hDT hc_in hc_pm_lo hc_pp_hi hc_pm_hi x hxH
  have hTopDet := hTopSlab.1
  have hTopPart := hTopSlab.2

  
  
  
  let rz : R3 → R3 := fun u => BraidClosure.mkR3 (u 0) (u 1) (-u 2)
  have hrz_inv : ∀ u : R3, rz (rz u) = u := by
    intro u; exact hExtR3 rfl rfl (by dsimp [rz]; rw [hMk2, hMk2, neg_neg])
  have hrz_add : ∀ u v : R3, rz (u + v) = rz u + rz v := by
    intro u v; refine hExtR3 ?_ ?_ ?_ <;> { simp only [rz, hAddApp, hMk0, hMk1, hMk2]; try ring }
  have hrz_smul : ∀ (r : ℝ) (u : R3), rz (r • u) = r • rz u := by
    intro r u; refine hExtR3 ?_ ?_ ?_ <;> { simp only [rz, hSmulApp, hMk0, hMk1, hMk2]; try ring }
  have hrz_cont : Continuous rz := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [rz, BraidClosure.mkR3]
    · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
    · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).neg
  let rzHomeo : R3 ≃ₜ R3 := {
    toFun := rz
    invFun := rz
    left_inv := hrz_inv
    right_inv := hrz_inv
    continuous_toFun := hrz_cont
    continuous_invFun := hrz_cont
  }
  have hReflDet : ∀ U : Tet3, tetDet (nebReflTet3 U) = tetDet U := by
    intro U
    dsimp only [nebReflTet3, tetDet, det3Vec]
    simp only [hSubApp, hMk0, hMk1, hMk2]
    ring
  let L_bot := L_top.map nebReflTet3
  have hBotDet : ∀ T ∈ L_bot, 0 < tetDet T := by
    intro T hT
    rcases List.mem_map.mp hT with ⟨U, hU, rfl⟩
    rw [hReflDet U]
    exact hTopDet U hU
  have hReflCell : ∀ U : Tet3, 0 < tetDet U →
      polyCellSet (tetCell (nebReflTet3 U)) = rzHomeo ⁻¹' polyCellSet (tetCell U) := by
    intro U hDU
    have hDR : 0 < tetDet (nebReflTet3 U) := by rwa [hReflDet U]
    ext x
    change x ∈ polyCellSet (tetCell (nebReflTet3 U)) ↔ rz x ∈ polyCellSet (tetCell U)
    rw [(hConj1 (nebReflTet3 U) (nebReflTet3 U) hDR).1 x, (hConj1 U U hDU).1 (rz x)]
    constructor
    · rintro ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hws, hx⟩
      refine ⟨w₀, w₁, w₃, w₂, hw0, hw1, hw3, hw2, by linarith, ?_⟩
      have hrzx := congrArg rz hx
      dsimp only [nebReflTet3] at hrzx
      change rz x = rz (w₀ • rz U.1 + w₁ • rz U.2.1 + w₂ • rz U.2.2.2 + w₃ • rz U.2.2.1) at hrzx
      rw [hrz_add, hrz_add, hrz_add, hrz_smul, hrz_smul, hrz_smul, hrz_smul,
        hrz_inv, hrz_inv, hrz_inv, hrz_inv] at hrzx
      rw [hrzx]; abel
    · rintro ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hws, hrzx⟩
      refine ⟨w₀, w₁, w₃, w₂, hw0, hw1, hw3, hw2, by linarith, ?_⟩
      have hx := congrArg rz hrzx
      rw [hrz_inv, hrz_add, hrz_add, hrz_add, hrz_smul, hrz_smul, hrz_smul, hrz_smul] at hx
      dsimp only [nebReflTet3]
      change x = w₀ • rz U.1 + w₁ • rz U.2.1 + w₃ • rz U.2.2.2 + w₂ • rz U.2.2.1
      rw [hx]; abel
  have hBotPart : IsPolyCellPartition (box3D R₀ (-2) (-1 / 2)) (L_bot.map tetCell) := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨T, hT, rfl⟩
      exact (hTetBaryAll T T (hBotDet T hT)).2.2.1
    · intro i j hij
      have hi_len : i.val < L_top.length := by simpa only [L_bot, List.length_map] using i.isLt
      have hj_len : j.val < L_top.length := by simpa only [L_bot, List.length_map] using j.isLt
      let i' : Fin (L_top.map tetCell).length := ⟨i.val, by simp only [List.length_map]; exact hi_len⟩
      let j' : Fin (L_top.map tetCell).length := ⟨j.val, by simp only [List.length_map]; exact hj_len⟩
      have hij' : i' ≠ j' := fun h => hij (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
      have hGetBot₁ : (L_bot.map tetCell)[i] = tetCell (nebReflTet3 (L_top[i.val]'hi_len)) := by
        change ((L_top.map nebReflTet3).map tetCell)[i.val]'i.isLt = _
        rw [List.getElem_map, List.getElem_map]
      have hGetBot₂ : (L_bot.map tetCell)[j] = tetCell (nebReflTet3 (L_top[j.val]'hj_len)) := by
        change ((L_top.map nebReflTet3).map tetCell)[j.val]'j.isLt = _
        rw [List.getElem_map, List.getElem_map]
      have hGetTop₁ : (L_top.map tetCell)[i'] = tetCell (L_top[i.val]'hi_len) := by
        change (L_top.map tetCell)[i.val]'i'.isLt = _; rw [List.getElem_map]
      have hGetTop₂ : (L_top.map tetCell)[j'] = tetCell (L_top[j.val]'hj_len) := by
        change (L_top.map tetCell)[j.val]'j'.isLt = _; rw [List.getElem_map]
      rw [hGetBot₁, hGetBot₂,
        hReflCell _ (hTopDet _ (List.getElem_mem hi_len)),
        hReflCell _ (hTopDet _ (List.getElem_mem hj_len)),
        ← rzHomeo.preimage_interior, ← rzHomeo.preimage_interior,
        ← hGetTop₁, ← hGetTop₂]
      exact Disjoint.preimage rzHomeo (hTopPart.2.1 i' j' hij')
    · ext x
      have hx_box : x ∈ box3D R₀ (-2) (-1 / 2) ↔ rz x ∈ box3D R₀ (1 / 2) 2 := by
        change (|x 0| ≤ R₀ ∧ |x 1| ≤ R₀ ∧ -2 ≤ x 2 ∧ x 2 ≤ -1 / 2) ↔
          (|(rz x) 0| ≤ R₀ ∧ |(rz x) 1| ≤ R₀ ∧ 1 / 2 ≤ (rz x) 2 ∧ (rz x) 2 ≤ 2)
        dsimp only [rz]
        rw [hMk0, hMk1, hMk2]
        constructor <;> rintro ⟨h0, h1, ha, hb⟩ <;> exact ⟨h0, h1, by linarith, by linarith⟩
      rw [hx_box, hTopPart.2.2]
      simp only [Set.mem_setOf_eq, L_bot, List.mem_map]
      constructor
      · rintro ⟨_, ⟨U, hU, rfl⟩, hrzU⟩
        refine ⟨tetCell (nebReflTet3 U), ⟨nebReflTet3 U, ⟨U, hU, rfl⟩, rfl⟩, ?_⟩
        rw [hReflCell U (hTopDet U hU)]
        exact hrzU
      · rintro ⟨_, ⟨_, ⟨U, hU, rfl⟩, rfl⟩, hxU⟩
        rw [hReflCell U (hTopDet U hU)] at hxU
        exact ⟨tetCell U, ⟨U, hU, rfl⟩, hxU⟩

  have hSepZ : ∀ (c : ℝ) (S₁ S₂ : Set R3),
      (∀ x ∈ S₁, x 2 ≤ c) → (∀ x ∈ S₂, c ≤ x 2) →
      Disjoint (interior S₁) (interior S₂) := by
    intro c S₁ S₂ h1 h2
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hc_le : c ≤ x 2 := h2 x (interior_subset hx₂)
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₁
    let v : R3 := BraidClosure.mkR3 0 0 (ε / 2)
    have hv_norm : ‖v‖ < ε := by
      have hsq : ‖v‖ ^ 2 = ∑ i : Fin 3, ‖v.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) v
      rw [Fin.sum_univ_three] at hsq
      have hv0 : ‖v.ofLp 0‖ ^ 2 = 0 := by change |v 0| ^ 2 = 0; rw [hMk0]; norm_num
      have hv1 : ‖v.ofLp 1‖ ^ 2 = 0 := by change |v 1| ^ 2 = 0; rw [hMk1]; norm_num
      have hv2 : ‖v.ofLp 2‖ ^ 2 = (ε / 2) ^ 2 := by
        change |v 2| ^ 2 = _; rw [hMk2, sq_abs]
      rw [hv0, hv1, hv2] at hsq
      nlinarith [norm_nonneg v]
    have hxv_mem : x + v ∈ S₁ := by
      apply interior_subset
      apply hBall
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hv_norm
    have hxv_le : (x + v) 2 ≤ c := h1 (x + v) hxv_mem
    have hv2_eq : (x + v) 2 = x 2 + ε / 2 := by
      rw [hAddApp]
      dsimp only [v]
      rw [hMk2]
    linarith

  have hAppendPart : ∀ {X₁ X₂ : Set R3} {C₁ C₂ : List PolyCell3},
      IsPolyCellPartition X₁ C₁ →
      IsPolyCellPartition X₂ C₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (C₁ ++ C₂) := by
    intro X₁ X₂ C₁ C₂ hP1 hP2 hDisjInt
    have hSub1 : ∀ H ∈ C₁, interior (polyCellSet H) ⊆ interior X₁ := by
      intro H hH
      apply interior_mono
      intro x hx
      rw [hP1.2.2]
      exact ⟨H, hH, hx⟩
    have hSub2 : ∀ H ∈ C₂, interior (polyCellSet H) ⊆ interior X₂ := by
      intro H hH
      apply interior_mono
      intro x hx
      rw [hP2.2.2]
      exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP1.1 H h1
      · exact hP2.1 H h2
    · intro i j hij
      have hi_all : i.val < C₁.length + C₂.length := by simpa only [List.length_append] using i.isLt
      have hj_all : j.val < C₁.length + C₂.length := by simpa only [List.length_append] using j.isLt
      by_cases hi : i.val < C₁.length
      · have hGetI : (C₁ ++ C₂)[i] = C₁[i.val]'hi := by
          change (C₁ ++ C₂)[i.val]'i.isLt = _; exact List.getElem_append_left hi
        by_cases hj : j.val < C₁.length
        · have hGetJ : (C₁ ++ C₂)[j] = C₁[j.val]'hj := by
            change (C₁ ++ C₂)[j.val]'j.isLt = _; exact List.getElem_append_left hj
          rw [hGetI, hGetJ]
          exact hP1.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩
            (fun h => hij (Fin.ext (by have hv := congrArg Fin.val h; exact hv)))
        · have hGetJ : (C₁ ++ C₂)[j] = C₂[j.val - C₁.length]'(by omega) := by
            change (C₁ ++ C₂)[j.val]'j.isLt = _; exact List.getElem_append_right (by omega)
          rw [hGetI, hGetJ]
          exact Disjoint.mono (hSub1 _ (List.getElem_mem hi))
            (hSub2 _ (List.getElem_mem _)) hDisjInt
      · have hGetI : (C₁ ++ C₂)[i] = C₂[i.val - C₁.length]'(by omega) := by
          change (C₁ ++ C₂)[i.val]'i.isLt = _; exact List.getElem_append_right (by omega)
        by_cases hj : j.val < C₁.length
        · have hGetJ : (C₁ ++ C₂)[j] = C₁[j.val]'hj := by
            change (C₁ ++ C₂)[j.val]'j.isLt = _; exact List.getElem_append_left hj
          rw [hGetI, hGetJ]
          exact Disjoint.mono (hSub2 _ (List.getElem_mem _))
            (hSub1 _ (List.getElem_mem hj)) hDisjInt.symm
        · have hGetJ : (C₁ ++ C₂)[j] = C₂[j.val - C₁.length]'(by omega) := by
            change (C₁ ++ C₂)[j.val]'j.isLt = _; exact List.getElem_append_right (by omega)
          rw [hGetI, hGetJ]
          exact hP2.2.1 ⟨i.val - C₁.length, by omega⟩ ⟨j.val - C₁.length, by omega⟩
            (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    · ext x
      simp only [Set.mem_union, hP1.2.2, hP2.2.2, Set.mem_setOf_eq, List.mem_append,
        or_and_right, exists_or]

  have hAllDet : ∀ T ∈ nebBuildBox3DTets R₀ tris, 0 < tetDet T := by
    intro T hT
    dsimp only [nebBuildBox3DTets] at hT
    rcases List.mem_append.mp hT with hMT | hB
    · rcases List.mem_append.mp hMT with hM | hTop
      · exact hMidDet T hM
      · exact hTopDet T hTop
    · exact hBotDet T hB

  have hMidTopPart : IsPolyCellPartition (box3D R₀ (-1 / 2) 2)
      (L_mid.map tetCell ++ L_top.map tetCell) := by
    have hP := hAppendPart hMidPart hTopPart
      (hSepZ (1 / 2) _ _ (fun x hx => hx.2.2.2) (fun x hx => hx.2.2.1))
    have hBoxEq : box3D R₀ (-1 / 2) (1 / 2) ∪ box3D R₀ (1 / 2) 2 = box3D R₀ (-1 / 2) 2 := by
      ext x
      simp only [box3D, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro (⟨h0, h1, ha, hb⟩ | ⟨h0, h1, ha, hb⟩) <;>
          exact ⟨h0, h1, by linarith, by linarith⟩
      · rintro ⟨h0, h1, ha, hb⟩
        rcases le_total (x 2) (1 / 2) with hle | hge
        · exact Or.inl ⟨h0, h1, ha, hle⟩
        · exact Or.inr ⟨h0, h1, hge, hb⟩
    rwa [hBoxEq] at hP

  have hFullPart : IsPolyCellPartition (box3D R₀ (-2) 2)
      ((nebBuildBox3DTets R₀ tris).map tetCell) := by
    have hP := hAppendPart hMidTopPart hBotPart
      (hSepZ (-1 / 2) (box3D R₀ (-2) (-1 / 2)) (box3D R₀ (-1 / 2) 2)
        (fun x hx => hx.2.2.2) (fun x hx => hx.2.2.1)).symm
    have hBoxEq : box3D R₀ (-1 / 2) 2 ∪ box3D R₀ (-2) (-1 / 2) = box3D R₀ (-2) 2 := by
      ext x
      simp only [box3D, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro (⟨h0, h1, ha, hb⟩ | ⟨h0, h1, ha, hb⟩) <;>
          exact ⟨h0, h1, by linarith, by linarith⟩
      · rintro ⟨h0, h1, ha, hb⟩
        rcases le_total (-1 / 2) (x 2) with hge | hle
        · exact Or.inl ⟨h0, h1, hge, hb⟩
        · exact Or.inr ⟨h0, h1, ha, hle⟩
    have hListEq : (L_mid.map tetCell ++ L_top.map tetCell) ++ L_bot.map tetCell =
        (nebBuildBox3DTets R₀ tris).map tetCell := by
      dsimp only [nebBuildBox3DTets, L_mid, L_top, L_bot]
      rw [List.map_append, List.map_append]
    rwa [hBoxEq, hListEq] at hP

  exact ⟨hAllDet, hFullPart⟩

