import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08
import Submission.ConwayDiagram.OneHandle.Part26

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem annulus_collar_winding_coherence_and_calibration : ∀ (_hCut : CutSurfByPlanesProp)
      (c_cut c₁ : ℝ) (p : ℝ × ℝ) (r₀ : ℝ)
      (h_tilde h_tilde_inv g_col : R3 → R3)
      (K_core domTris_col : List AnnTri3)
      (C_bot C_top : List R3)
      (hPos_bot : 0 < C_bot.length) (hPos_top : 0 < C_top.length),
      0 < c_cut →
      c_cut < c₁ →
      0 < r₀ →
      Continuous h_tilde →
      ContinuousOn h_tilde_inv (h_tilde '' Set.univ) →
      (∀ x : R3, h_tilde_inv (h_tilde x) = x) →
      K_core ≠ [] →
      IsOrientedTriSurf2 K_core →
      annSurfCarrier K_core ⊆
        h_tilde '' {u : R3 | |u 0| ≤ c_cut ∧ r₀ / 2 < max (|u 1 - p.1|) (|u 2 - p.2|)} →
      IsPAOnTriSurf domTris_col
        {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ c_cut ≤ |x 0|} g_col →
      Set.InjOn g_col {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ c_cut ≤ |x 0|} →
      (∀ x ∈ sqTubeDom c₁ p r₀, c_cut ≤ |x 0| →
        g_col x ∈ h_tilde '' {u : R3 | u 0 = x 0 ∧
          |u 1 - x 1| < r₀ / 2 ∧ |u 2 - x 2| < r₀ / 2}) →
      IsBdryCycleDecomposition K_core C_bot C_top →
      {y : R3 | ∃ e ∈ cycleDirEdges C_bot, y ∈ segment ℝ e.1 e.2} =
        g_col '' {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ x 0 = -c_cut} →
      {y : R3 | ∃ e ∈ cycleDirEdges C_top, y ∈ segment ℝ e.1 e.2} =
        g_col '' {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ x 0 = c_cut} →
      ∃ (s_bot s_top : ℤ → ℝ) (ε_bot ε_top : ℝ) (s_col_brks : List ℝ),
        (ε_bot = 1 ∨ ε_bot = -1) ∧
        (ε_top = 1 ∨ ε_top = -1) ∧
        ε_bot + ε_top = 0 ∧
        (∀ m₁ m₂ : ℤ, m₁ < m₂ → 0 < ε_bot * (s_bot m₂ - s_bot m₁)) ∧
        (∀ m : ℤ, s_bot (m + (C_bot.length : ℤ)) = s_bot m + 8 * r₀ * ε_bot) ∧
        (∀ m : ℤ,
          g_col (sqTubePerimPt (-c_cut) p r₀ (s_bot m)) = cycGet C_bot hPos_bot m ∧
          (fun s => g_col (sqTubePerimPt (-c_cut) p r₀ s)) ''
            Set.Icc (min (s_bot m) (s_bot (m + 1))) (max (s_bot m) (s_bot (m + 1))) =
              segment ℝ (cycGet C_bot hPos_bot m) (cycGet C_bot hPos_bot (m + 1))) ∧
        (∀ m₁ m₂ : ℤ, m₁ < m₂ → 0 < ε_top * (s_top m₂ - s_top m₁)) ∧
        (∀ m : ℤ, s_top (m + (C_top.length : ℤ)) = s_top m + 8 * r₀ * ε_top) ∧
        (∀ m : ℤ,
          g_col (sqTubePerimPt c_cut p r₀ (s_top m)) = cycGet C_top hPos_top m ∧
          (fun s => g_col (sqTubePerimPt c_cut p r₀ s)) ''
            Set.Icc (min (s_top m) (s_top (m + 1))) (max (s_top m) (s_top (m + 1))) =
              segment ℝ (cycGet C_top hPos_top m) (cycGet C_top hPos_top (m + 1))) ∧
        2 ≤ s_col_brks.length ∧
        List.IsChain (· < ·) s_col_brks ∧
        (∀ h0 : 0 < s_col_brks.length, s_col_brks[0]'h0 = 0) ∧
        (∀ hL : s_col_brks.length - 1 < s_col_brks.length,
          s_col_brks[s_col_brks.length - 1]'hL = 16 * r₀) ∧
        (∀ r : Fin (s_col_brks.length - 1),
          let a := s_col_brks[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _))
          let b := s_col_brks[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt)
          ∀ x₀ : ℝ, |x₀| = c_cut → ∀ lam ∈ Set.Icc (0 : ℝ) 1,
            g_col (sqTubePerimPt x₀ p r₀ ((1 - lam) * a + lam * b)) =
              (1 - lam) • g_col (sqTubePerimPt x₀ p r₀ a) +
                lam • g_col (sqTubePerimPt x₀ p r₀ b)) :=
by
  classical
  intro _hCut c_cut c₁ p r₀ h_tilde h_tilde_inv g_col K_core domTris_col C_bot C_top
    hPos_bot hPos_top hc_pos hc_lt hr₀_pos _hCont_ht hCont_inv hLeft_ht
    _hKne hOri_K hSub_K hPA_col hInj_col hCol_collar hDecomp hCyc_bot hCyc_top

  obtain ⟨s_col_brks, hBrk2, hBrkChain, hBrk0, hBrkL, hBrkAff⟩ :=
    collar_rim_pa_breakpoints_on_double_period c_cut c₁ p r₀ g_col domTris_col
      hc_pos hc_lt hr₀_pos hPA_col

  have hPeriodicCont : ∀ {α : Type} [TopologicalSpace α] {P : ℝ} {g : ℝ → α},
      0 < P → (∀ s : ℝ, g (s + P) = g s) → ContinuousOn g (Set.Icc 0 P) → Continuous g := by
    intro α _ P g hP hPer hOn
    have hPerInt : ∀ (k : ℤ) (s : ℝ), g (s + (k : ℝ) * P) = g s := by
      intro k
      induction k using Int.induction_on with
      | zero => intro s; simp
      | succ k ih =>
        intro s; push_cast
        have h1 : s + ((k : ℝ) + 1) * P = (s + (k : ℝ) * P) + P := by ring
        have ih_s := ih s; push_cast at ih_s
        rw [h1, hPer]; exact ih_s
      | pred k ih =>
        intro s; push_cast
        have h2 : (s + (-(k : ℝ) - 1) * P) + P = s + (-(k : ℝ)) * P := by ring
        calc g (s + (-(k : ℝ) - 1) * P)
            = g ((s + (-(k : ℝ) - 1) * P) + P) := (hPer _).symm
          _ = g (s + (-(k : ℝ)) * P) := by rw [h2]
          _ = g (s + ((-(k : ℤ) : ℤ) : ℝ) * P) := by push_cast; rfl
          _ = g s := ih s
    have hOn2 : ContinuousOn g (Set.Icc P (2 * P)) := by
      have hShift : ContinuousOn (fun s : ℝ => g (s - P)) (Set.Icc P (2 * P)) :=
        hOn.comp (continuous_id.sub continuous_const).continuousOn
          (fun s ⟨hs1, hs2⟩ => ⟨by linarith, by linarith⟩)
      refine hShift.congr (fun s _ => ?_)
      have hEq := hPer (s - P); rwa [sub_add_cancel] at hEq
    have hUnionEq : Set.Icc (0 : ℝ) (2 * P) = Set.Icc 0 P ∪ Set.Icc P (2 * P) := by
      ext s; simp only [Set.mem_Icc, Set.mem_union]
      exact ⟨fun ⟨h0, h2⟩ => (le_total s P).elim (fun h => Or.inl ⟨h0, h⟩) (fun h => Or.inr ⟨h, h2⟩),
        fun h => h.elim (fun ⟨h0, h1⟩ => ⟨by linarith, by linarith⟩)
          (fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩)⟩
    have hOn02 : ContinuousOn g (Set.Icc 0 (2 * P)) := by
      rw [hUnionEq]; exact hOn.union_of_isClosed hOn2 isClosed_Icc isClosed_Icc
    rw [continuous_iff_continuousAt]
    intro s₀
    let m : ℤ := Int.floor (s₀ / P) - 1
    have hfl_lo : (Int.floor (s₀ / P) : ℝ) * P ≤ s₀ :=
      (le_div_iff₀ hP).mp (Int.floor_le (s₀ / P))
    have hfl_hi : s₀ < ((Int.floor (s₀ / P) : ℝ) + 1) * P :=
      (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (s₀ / P))
    have hm_cast : (m : ℝ) = (Int.floor (s₀ / P) : ℝ) - 1 := by dsimp [m]; push_cast; ring
    have hs₀_gt : (m : ℝ) * P < s₀ := by rw [hm_cast]; linarith
    have hs₀_lt : s₀ < ((m : ℝ) + 2) * P := by rw [hm_cast]; linarith
    have hOnM : ContinuousOn g (Set.Icc ((m : ℝ) * P) (((m : ℝ) + 2) * P)) := by
      have hShift : ContinuousOn (fun s : ℝ => g (s - (m : ℝ) * P))
          (Set.Icc ((m : ℝ) * P) (((m : ℝ) + 2) * P)) :=
        hOn02.comp (continuous_id.sub continuous_const).continuousOn
          (fun s ⟨hs1, hs2⟩ => ⟨by linarith, by linarith⟩)
      refine hShift.congr (fun s _ => ?_)
      have hEq := hPerInt m (s - (m : ℝ) * P); rwa [sub_add_cancel] at hEq
    exact hOnM.continuousAt (Icc_mem_nhds hs₀_gt hs₀_lt)

  have hPerimPt0 : ∀ x₀ : ℝ, ∀ s : ℝ, (sqTubePerimPt x₀ p r₀ s) 0 = x₀ := fun _ _ => rfl
  have hPerimPt1 : ∀ x₀ : ℝ, ∀ s : ℝ,
      (sqTubePerimPt x₀ p r₀ s) 1 = p.1 + (sqPerimParam r₀ s).1 := fun _ _ => rfl
  have hPerimPt2 : ∀ x₀ : ℝ, ∀ s : ℝ,
      (sqTubePerimPt x₀ p r₀ s) 2 = p.2 + (sqPerimParam r₀ s).2 := fun _ _ => rfl

  have hSqPerim_eval : ∀ {r s : ℝ}, 0 < r → 0 ≤ s → s < 8 * r →
      sqPerimParam r s =
        if s < 2 * r then (r, -r + s)
        else if s < 4 * r then (3 * r - s, r)
        else if s < 6 * r then (-r, 5 * r - s)
        else (-7 * r + s, -r) := by
    intro r s hr hs0 hs8
    have hr_not_le : ¬ r ≤ 0 := not_le.mpr hr
    have h8r_pos : 0 < 8 * r := by linarith
    have hfl : Int.floor (s / (8 * r)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simpa using div_nonneg hs0 (le_of_lt h8r_pos),
        by simpa using (div_lt_one h8r_pos).mpr hs8⟩
    unfold sqPerimParam
    rw [if_neg hr_not_le]; dsimp only; rw [hfl]; simp

  have hSqPerim_max : ∀ {r : ℝ} (s : ℝ), 0 < r →
      max (|(sqPerimParam r s).1|) (|(sqPerimParam r s).2|) = r := by
    intro r s hr
    have hr_not_le : ¬ r ≤ 0 := not_le.mpr hr
    have h8r_pos : 0 < 8 * r := by linarith
    unfold sqPerimParam
    rw [if_neg hr_not_le]; dsimp only
    set u : ℝ := s - 8 * r * (Int.floor (s / (8 * r)) : ℝ)
    have hu_lo : 0 ≤ u := by
      have h1 : (Int.floor (s / (8 * r)) : ℝ) * (8 * r) ≤ s :=
        (le_div_iff₀ h8r_pos).mp (Int.floor_le (s / (8 * r)))
      dsimp only [u]; linarith
    have hu_hi : u < 8 * r := by
      have h1 : s < ((Int.floor (s / (8 * r)) : ℝ) + 1) * (8 * r) :=
        (div_lt_iff₀ h8r_pos).mp (Int.lt_floor_add_one (s / (8 * r)))
      dsimp only [u]; linarith
    split_ifs with h2 h4 h6
    · dsimp only; rw [abs_of_pos hr]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · dsimp only; rw [abs_of_pos hr]; exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
    · dsimp only; rw [abs_neg, abs_of_pos hr]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · dsimp only; rw [abs_neg, abs_of_pos hr]; exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)

  have hPerimPt_mem_dom : ∀ {c : ℝ} {x₀ : ℝ} (s : ℝ),
      |x₀| ≤ c → sqTubePerimPt x₀ p r₀ s ∈ sqTubeDom c p r₀ := by
    intro c x₀ s hx₀
    refine ⟨hx₀, ?_⟩
    rw [hPerimPt1, hPerimPt2, add_sub_cancel_left, add_sub_cancel_left]
    exact hSqPerim_max s hr₀_pos

  have hSqPerim_period : ∀ {r : ℝ} (s : ℝ), 0 < r →
      sqPerimParam r (s + 8 * r) = sqPerimParam r s := by
    intro r s hr
    have hr_not_le : ¬ r ≤ 0 := not_le.mpr hr
    have h8r_ne : (8 * r : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hdiv : (s + 8 * r) / (8 * r) = s / (8 * r) + 1 := by field_simp [h8r_ne]
    unfold sqPerimParam
    rw [if_neg hr_not_le, if_neg hr_not_le]; dsimp only
    rw [hdiv, Int.floor_add_one]; push_cast
    have hsub : s + 8 * r - 8 * r * ((Int.floor (s / (8 * r)) : ℝ) + 1) =
        s - 8 * r * (Int.floor (s / (8 * r)) : ℝ) := by ring
    rw [hsub]

  have hSqPerim_period_int : ∀ {r : ℝ}, 0 < r → ∀ (k : ℤ) (s : ℝ),
      sqPerimParam r (s + 8 * r * (k : ℝ)) = sqPerimParam r s := by
    intro r hr k
    induction k using Int.induction_on with
    | zero => intro s; simp
    | succ k ih =>
      intro s; push_cast
      have h1 : s + 8 * r * ((k : ℝ) + 1) = (s + 8 * r * (k : ℝ)) + 8 * r := by ring
      have ih_s := ih s; push_cast at ih_s
      rw [h1, hSqPerim_period _ hr, ih_s]
    | pred k ih =>
      intro s; push_cast
      have h2 : (s + 8 * r * (-(k : ℝ) - 1)) + 8 * r = s + 8 * r * (-(k : ℝ)) := by ring
      calc sqPerimParam r (s + 8 * r * (-(k : ℝ) - 1))
          = sqPerimParam r ((s + 8 * r * (-(k : ℝ) - 1)) + 8 * r) := (hSqPerim_period _ hr).symm
        _ = sqPerimParam r (s + 8 * r * (-(k : ℝ))) := by rw [h2]
        _ = sqPerimParam r (s + 8 * r * ((-(k : ℤ) : ℤ) : ℝ)) := by push_cast; rfl
        _ = sqPerimParam r s := ih s

  have hSqPerim_coord : ∀ {r w₁ w₂ : ℝ}, 0 < r → max (|w₁|) (|w₂|) = r →
      0 ≤ (sqPerimCoord w₁ w₂).2 ∧ (sqPerimCoord w₁ w₂).2 < 8 * r ∧
      sqPerimParam r (sqPerimCoord w₁ w₂).2 = (w₁, w₂) := by
    intro r w₁ w₂ hr hmax
    have hr_ne : r ≠ 0 := ne_of_gt hr
    rcases max_le_iff.mp (le_of_eq hmax) with ⟨hw₁_abs, hw₂_abs⟩
    rcases abs_le.mp hw₁_abs with ⟨hw₁_lo, hw₁_hi⟩
    rcases abs_le.mp hw₂_abs with ⟨hw₂_lo, hw₂_hi⟩
    unfold sqPerimCoord; dsimp only; rw [hmax, if_neg hr_ne]
    split_ifs with hB1 hB2 hB3
    · rcases hB1 with ⟨rfl, hw₂_lt⟩
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hSqPerim_eval hr (by linarith) (by linarith), if_pos (by linarith)]
      ext <;> dsimp <;> ring
    · rcases hB2 with ⟨rfl, hw₁_gt⟩
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hSqPerim_eval hr (by linarith) (by linarith), if_neg (by linarith), if_pos (by linarith)]
      ext <;> dsimp <;> ring
    · rcases hB3 with ⟨hw₁_eq, hw₂_gt⟩
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hSqPerim_eval hr (by linarith) (by linarith),
        if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
      ext <;> dsimp <;> linarith
    · have hw₂_eq : w₂ = -r := by
        rcases max_choice (|w₁|) (|w₂|) with hm1 | hm2
        · rw [hm1] at hmax
          rcases (abs_eq (le_of_lt hr)).mp hmax with h1p | h1n
          · exfalso
            rcases lt_or_eq_of_le hw₂_hi with hlt | heq
            · exact hB1 ⟨h1p, hlt⟩
            · exact hB2 ⟨heq, by linarith⟩
          · have hnot : ¬ (-r < w₂) := fun hgt => hB3 ⟨h1n, hgt⟩
            linarith
        · rw [hm2] at hmax
          rcases (abs_eq (le_of_lt hr)).mp hmax with h2p | h2n
          · exfalso
            rcases lt_or_eq_of_le hw₁_lo with hlt | heq
            · exact hB2 ⟨h2p, hlt⟩
            · exact hB3 ⟨heq.symm, by linarith⟩
          · exact h2n
      have hw₁_lt : w₁ < r := by
        rcases lt_or_eq_of_le hw₁_hi with hlt | heq
        · exact hlt
        · exfalso; exact hB1 ⟨heq, by linarith⟩
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hSqPerim_eval hr (by linarith) (by linarith),
        if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
      ext <;> dsimp <;> linarith

  have hSqPerim_leftInv : ∀ {r u : ℝ}, 0 < r → 0 ≤ u → u < 8 * r →
      (sqPerimCoord (sqPerimParam r u).1 (sqPerimParam r u).2).2 = u := by
    intro r u hr hu0 hu8
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hmax := hSqPerim_max u hr
    rw [hSqPerim_eval hr hu0 hu8] at hmax ⊢
    by_cases h2 : u < 2 * r
    · rw [if_pos h2] at hmax ⊢
      unfold sqPerimCoord; dsimp only; rw [hmax, if_neg hr_ne, if_pos ⟨rfl, by linarith⟩]; ring
    · by_cases h4 : u < 4 * r
      · rw [if_neg h2, if_pos h4] at hmax ⊢
        unfold sqPerimCoord; dsimp only
        rw [hmax, if_neg hr_ne, if_neg (fun h => by linarith [h.2]),
          if_pos ⟨rfl, by linarith⟩]; ring
      · by_cases h6 : u < 6 * r
        · rw [if_neg h2, if_neg h4, if_pos h6] at hmax ⊢
          unfold sqPerimCoord; dsimp only
          rw [hmax, if_neg hr_ne, if_neg (fun h => by linarith [h.1]),
            if_neg (fun h => by linarith [h.2]), if_pos ⟨rfl, by linarith⟩]; ring
        · rw [if_neg h2, if_neg h4, if_neg h6] at hmax ⊢
          unfold sqPerimCoord; dsimp only
          rw [hmax, if_neg hr_ne, if_neg (fun h => by linarith [h.1]),
            if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.2])]; ring

  have hSqPerim_eq_iff : ∀ {r : ℝ}, 0 < r → ∀ s₁ s₂ : ℝ,
      sqPerimParam r s₁ = sqPerimParam r s₂ ↔ ∃ k : ℤ, s₁ - s₂ = 8 * r * (k : ℝ) := by
    intro r hr s₁ s₂
    have h8r : 0 < 8 * r := by linarith
    constructor
    · intro hEq
      let k₁ : ℤ := Int.floor (s₁ / (8 * r))
      let k₂ : ℤ := Int.floor (s₂ / (8 * r))
      let u₁ : ℝ := s₁ - 8 * r * (k₁ : ℝ)
      let u₂ : ℝ := s₂ - 8 * r * (k₂ : ℝ)
      have hu₁_0 : 0 ≤ u₁ := by
        have := (le_div_iff₀ h8r).mp (Int.floor_le (s₁ / (8 * r)))
        dsimp [u₁, k₁]; linarith
      have hu₁_8 : u₁ < 8 * r := by
        have := (div_lt_iff₀ h8r).mp (Int.lt_floor_add_one (s₁ / (8 * r)))
        dsimp [u₁, k₁]; linarith
      have hu₂_0 : 0 ≤ u₂ := by
        have := (le_div_iff₀ h8r).mp (Int.floor_le (s₂ / (8 * r)))
        dsimp [u₂, k₂]; linarith
      have hu₂_8 : u₂ < 8 * r := by
        have := (div_lt_iff₀ h8r).mp (Int.lt_floor_add_one (s₂ / (8 * r)))
        dsimp [u₂, k₂]; linarith
      have hp₁ : sqPerimParam r s₁ = sqPerimParam r u₁ := by
        have hs₁ : s₁ = u₁ + 8 * r * (k₁ : ℝ) := by dsimp [u₁]; ring
        rw [hs₁, hSqPerim_period_int hr k₁ u₁]
      have hp₂ : sqPerimParam r s₂ = sqPerimParam r u₂ := by
        have hs₂ : s₂ = u₂ + 8 * r * (k₂ : ℝ) := by dsimp [u₂]; ring
        rw [hs₂, hSqPerim_period_int hr k₂ u₂]
      have hu_eq : u₁ = u₂ := by
        calc u₁ = (sqPerimCoord (sqPerimParam r u₁).1 (sqPerimParam r u₁).2).2 :=
              (hSqPerim_leftInv hr hu₁_0 hu₁_8).symm
          _ = (sqPerimCoord (sqPerimParam r u₂).1 (sqPerimParam r u₂).2).2 := by
              rw [← hp₁, hEq, hp₂]
          _ = u₂ := hSqPerim_leftInv hr hu₂_0 hu₂_8
      refine ⟨k₁ - k₂, ?_⟩
      push_cast; dsimp [u₁, u₂] at hu_eq; linarith
    · rintro ⟨k, hk⟩
      have hs₁ : s₁ = s₂ + 8 * r * (k : ℝ) := by linarith
      rw [hs₁, hSqPerim_period_int hr k s₂]

  have hCont_sqPerim : ∀ {r : ℝ}, 0 < r → Continuous (sqPerimParam r) := by
    intro r hr
    refine hPeriodicCont (by linarith : 0 < 8 * r) (fun s => hSqPerim_period s hr) ?_
    have hOn02 : ContinuousOn (sqPerimParam r) (Set.Icc 0 (2 * r)) := by
      have hC02 : Continuous (fun s : ℝ => (r, -r + s)) :=
        continuous_const.prodMk (continuous_const.add continuous_id)
      refine hC02.continuousOn.congr ?_
      intro s ⟨hs0, hs2⟩
      rcases lt_or_eq_of_le hs2 with hlt | rfl
      · rw [hSqPerim_eval hr hs0 (by linarith), if_pos hlt]
      · rw [hSqPerim_eval hr hs0 (by linarith), if_neg (lt_irrefl _), if_pos (by linarith)]
        ext <;> dsimp <;> ring
    have hOn24 : ContinuousOn (sqPerimParam r) (Set.Icc (2 * r) (4 * r)) := by
      have hC24 : Continuous (fun s : ℝ => (3 * r - s, r)) :=
        (continuous_const.sub continuous_id).prodMk continuous_const
      refine hC24.continuousOn.congr ?_
      intro s ⟨hs2, hs4⟩
      rcases lt_or_eq_of_le hs4 with hlt | rfl
      · rw [hSqPerim_eval hr (by linarith) (by linarith), if_neg (by linarith), if_pos hlt]
      · rw [hSqPerim_eval hr (by linarith) (by linarith),
          if_neg (by linarith), if_neg (lt_irrefl _), if_pos (by linarith)]
        ext <;> dsimp <;> ring
    have hOn46 : ContinuousOn (sqPerimParam r) (Set.Icc (4 * r) (6 * r)) := by
      have hC46 : Continuous (fun s : ℝ => (-r, 5 * r - s)) :=
        continuous_const.prodMk (continuous_const.sub continuous_id)
      refine hC46.continuousOn.congr ?_
      intro s ⟨hs4, hs6⟩
      rcases lt_or_eq_of_le hs6 with hlt | rfl
      · rw [hSqPerim_eval hr (by linarith) (by linarith),
          if_neg (by linarith), if_neg (by linarith), if_pos hlt]
      · rw [hSqPerim_eval hr (by linarith) (by linarith),
          if_neg (by linarith), if_neg (by linarith), if_neg (lt_irrefl _)]
        ext <;> dsimp <;> ring
    have hOn68 : ContinuousOn (sqPerimParam r) (Set.Icc (6 * r) (8 * r)) := by
      have hC68 : Continuous (fun s : ℝ => (-7 * r + s, -r)) :=
        (continuous_const.add continuous_id).prodMk continuous_const
      refine hC68.continuousOn.congr ?_
      intro s ⟨hs6, hs8⟩
      rcases lt_or_eq_of_le hs8 with hlt | rfl
      · rw [hSqPerim_eval hr (by linarith) hlt,
          if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
      · have hp : sqPerimParam r (8 * r) = sqPerimParam r 0 := by
          simpa using hSqPerim_period (0 : ℝ) hr
        rw [hp, hSqPerim_eval hr le_rfl (by linarith), if_pos (by linarith)]
        ext <;> dsimp <;> ring
    have hU1 : Set.Icc (0 : ℝ) (4 * r) = Set.Icc 0 (2 * r) ∪ Set.Icc (2 * r) (4 * r) := by
      ext s; simp only [Set.mem_Icc, Set.mem_union]
      exact ⟨fun ⟨h0, h4⟩ => (le_total s (2 * r)).elim (fun h => Or.inl ⟨h0, h⟩) (fun h => Or.inr ⟨h, h4⟩),
        fun h => h.elim (fun ⟨h0, h2⟩ => ⟨h0, by linarith⟩) (fun ⟨h2, h4⟩ => ⟨by linarith, h4⟩)⟩
    have hU2 : Set.Icc (0 : ℝ) (6 * r) = Set.Icc 0 (4 * r) ∪ Set.Icc (4 * r) (6 * r) := by
      ext s; simp only [Set.mem_Icc, Set.mem_union]
      exact ⟨fun ⟨h0, h6⟩ => (le_total s (4 * r)).elim (fun h => Or.inl ⟨h0, h⟩) (fun h => Or.inr ⟨h, h6⟩),
        fun h => h.elim (fun ⟨h0, h4⟩ => ⟨h0, by linarith⟩) (fun ⟨h4, h6⟩ => ⟨by linarith, h6⟩)⟩
    have hU3 : Set.Icc (0 : ℝ) (8 * r) = Set.Icc 0 (6 * r) ∪ Set.Icc (6 * r) (8 * r) := by
      ext s; simp only [Set.mem_Icc, Set.mem_union]
      exact ⟨fun ⟨h0, h8⟩ => (le_total s (6 * r)).elim (fun h => Or.inl ⟨h0, h⟩) (fun h => Or.inr ⟨h, h8⟩),
        fun h => h.elim (fun ⟨h0, h6⟩ => ⟨h0, by linarith⟩) (fun ⟨h6, h8⟩ => ⟨by linarith, h8⟩)⟩
    rw [hU3]
    refine ContinuousOn.union_of_isClosed ?_ hOn68 isClosed_Icc isClosed_Icc
    rw [hU2]
    refine ContinuousOn.union_of_isClosed ?_ hOn46 isClosed_Icc isClosed_Icc
    rw [hU1]
    exact ContinuousOn.union_of_isClosed hOn02 hOn24 isClosed_Icc isClosed_Icc

  have hCont_perimPt : ∀ x₀ : ℝ, Continuous (fun s : ℝ => sqTubePerimPt x₀ p r₀ s) := by
    intro x₀
    have hC := hCont_sqPerim hr₀_pos
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => ?_)
    fin_cases j <;> dsimp [sqTubePerimPt, BraidClosure.mkR3]
    · exact continuous_const
    · exact continuous_const.add (continuous_fst.comp hC)
    · exact continuous_const.add (continuous_snd.comp hC)

  let D_col : Set R3 := {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ c_cut ≤ |x 0|}
  let β_bot : ℝ → R3 := fun s => g_col (sqTubePerimPt (-c_cut) p r₀ s)
  let β_top : ℝ → R3 := fun s => g_col (sqTubePerimPt c_cut p r₀ s)

  have hCont_gcol : ContinuousOn g_col D_col := hPA_col.2.2.1
  have hPerim_in_Dcol : ∀ {x₀ : ℝ}, |x₀| = c_cut → ∀ s : ℝ,
      sqTubePerimPt x₀ p r₀ s ∈ D_col := by
    intro x₀ hx₀ s
    exact ⟨hPerimPt_mem_dom s (by rw [hx₀]; exact le_of_lt hc_lt),
      by rw [hPerimPt0, hx₀]⟩

  have hCont_βbot : Continuous β_bot :=
    hCont_gcol.comp_continuous (hCont_perimPt (-c_cut))
      (hPerim_in_Dcol (by rw [abs_neg, abs_of_pos hc_pos]))
  have hCont_βtop : Continuous β_top :=
    hCont_gcol.comp_continuous (hCont_perimPt c_cut)
      (hPerim_in_Dcol (abs_of_pos hc_pos))

  have hβbot_period : ∀ s : ℝ, β_bot (s + 8 * r₀) = β_bot s := by
    intro s; dsimp [β_bot]
    congr 1; ext j; fin_cases j <;>
      simp [sqTubePerimPt, BraidClosure.mkR3, hSqPerim_period s hr₀_pos]
  have hβtop_period : ∀ s : ℝ, β_top (s + 8 * r₀) = β_top s := by
    intro s; dsimp [β_top]
    congr 1; ext j; fin_cases j <;>
      simp [sqTubePerimPt, BraidClosure.mkR3, hSqPerim_period s hr₀_pos]

  have hβbot_eq_iff : ∀ s₁ s₂ : ℝ,
      β_bot s₁ = β_bot s₂ ↔ ∃ k : ℤ, s₁ - s₂ = 8 * r₀ * (k : ℝ) := by
    intro s₁ s₂
    rw [← hSqPerim_eq_iff hr₀_pos s₁ s₂]
    constructor
    · intro hEq
      have hPt := hInj_col (hPerim_in_Dcol (by rw [abs_neg, abs_of_pos hc_pos]) s₁)
        (hPerim_in_Dcol (by rw [abs_neg, abs_of_pos hc_pos]) s₂) hEq
      have h1 := congrArg (fun z : R3 => z 1 - p.1) hPt
      have h2 := congrArg (fun z : R3 => z 2 - p.2) hPt
      simp only [hPerimPt1, hPerimPt2, add_sub_cancel_left] at h1 h2
      exact Prod.ext h1 h2
    · intro hP
      dsimp [β_bot]; congr 1
      ext j; fin_cases j <;> simp [sqTubePerimPt, BraidClosure.mkR3, hP]

  have hβtop_eq_iff : ∀ s₁ s₂ : ℝ,
      β_top s₁ = β_top s₂ ↔ ∃ k : ℤ, s₁ - s₂ = 8 * r₀ * (k : ℝ) := by
    intro s₁ s₂
    rw [← hSqPerim_eq_iff hr₀_pos s₁ s₂]
    constructor
    · intro hEq
      have hPt := hInj_col (hPerim_in_Dcol (abs_of_pos hc_pos) s₁)
        (hPerim_in_Dcol (abs_of_pos hc_pos) s₂) hEq
      have h1 := congrArg (fun z : R3 => z 1 - p.1) hPt
      have h2 := congrArg (fun z : R3 => z 2 - p.2) hPt
      simp only [hPerimPt1, hPerimPt2, add_sub_cancel_left] at h1 h2
      exact Prod.ext h1 h2
    · intro hP
      dsimp [β_top]; congr 1
      ext j; fin_cases j <;> simp [sqTubePerimPt, BraidClosure.mkR3, hP]

  have hRimSet_range : ∀ {x₀ : ℝ}, |x₀| = c_cut →
      {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ x 0 = x₀} =
        Set.range (fun s => sqTubePerimPt x₀ p r₀ s) := by
    intro x₀ hx₀
    ext x; constructor
    · rintro ⟨⟨_, hxr⟩, hx0⟩
      obtain ⟨_, _, hsp⟩ := hSqPerim_coord hr₀_pos hxr
      refine ⟨(sqPerimCoord (x 1 - p.1) (x 2 - p.2)).2, ?_⟩
      ext j; fin_cases j
      · exact hx0.symm
      · change (sqTubePerimPt x₀ p r₀ (sqPerimCoord (x 1 - p.1) (x 2 - p.2)).2) 1 = x 1
        rw [hPerimPt1, hsp]; ring
      · change (sqTubePerimPt x₀ p r₀ (sqPerimCoord (x 1 - p.1) (x 2 - p.2)).2) 2 = x 2
        rw [hPerimPt2, hsp]; ring
    · rintro ⟨s, rfl⟩
      exact ⟨hPerimPt_mem_dom s (by rw [hx₀]; exact le_of_lt hc_lt), rfl⟩

  have hRange_βbot :
      {y : R3 | ∃ e ∈ cycleDirEdges C_bot, y ∈ segment ℝ e.1 e.2} = Set.range β_bot := by
    rw [hCyc_bot, hRimSet_range (by rw [abs_neg, abs_of_pos hc_pos])]
    ext y; simp only [Set.mem_image, Set.mem_range, β_bot]
    exact ⟨fun ⟨_, ⟨s, rfl⟩, hy⟩ => ⟨s, hy⟩, fun ⟨s, hy⟩ => ⟨_, ⟨s, rfl⟩, hy⟩⟩

  have hRange_βtop :
      {y : R3 | ∃ e ∈ cycleDirEdges C_top, y ∈ segment ℝ e.1 e.2} = Set.range β_top := by
    rw [hCyc_top, hRimSet_range (abs_of_pos hc_pos)]
    ext y; simp only [Set.mem_image, Set.mem_range, β_top]
    exact ⟨fun ⟨_, ⟨s, rfl⟩, hy⟩ => ⟨s, hy⟩, fun ⟨s, hy⟩ => ⟨_, ⟨s, rfl⟩, hy⟩⟩

  have hHullInter : ∀ {t : AnnTri3}, t ∈ K_core →
      ∀ {X Y : Set R3}, X ⊆ ({t.1, t.2.1, t.2.2} : Set R3) →
      Y ⊆ ({t.1, t.2.1, t.2.2} : Set R3) →
      convexHull ℝ X ∩ convexHull ℝ Y = convexHull ℝ (X ∩ Y) := by
    intro t ht X Y hX hY
    let V : Finset R3 := {t.1, t.2.1, t.2.2}
    have hVCoe : (V : Set R3) = {t.1, t.2.1, t.2.2} := by ext z; simp [V]
    have hAff3 : AffineIndependent ℝ ![t.1, t.2.1, t.2.2] :=
      affineIndependent_iff_not_collinear_set.mpr (hOri_K.2.2.1 t ht)
    let idx : ↥V → Fin 3 := fun x =>
      if x.1 = t.1 then 0 else if x.1 = t.2.1 then 1 else 2
    have hComp : (![t.1, t.2.1, t.2.2] ∘ idx) = (Subtype.val : ↥V → R3) := by
      funext ⟨x, hx⟩
      dsimp only [Function.comp_apply, idx]
      split_ifs with h1 h2
      · exact h1.symm
      · exact h2.symm
      · have hxSet : x ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by rwa [← hVCoe]
        rcases hxSet with rfl | rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h2
        · rfl
    have hInj : Function.Injective idx := by
      intro u v huv
      have hval : (![t.1, t.2.1, t.2.2] ∘ idx) u = (![t.1, t.2.1, t.2.2] ∘ idx) v :=
        congrArg ![t.1, t.2.1, t.2.2] huv
      rw [hComp] at hval; exact Subtype.ext hval
    have hAffV : AffineIndependent ℝ ((↑) : V → R3) := by
      have hEmb := hAff3.comp_embedding ⟨idx, hInj⟩
      change AffineIndependent ℝ (![t.1, t.2.1, t.2.2] ∘ idx) at hEmb
      rwa [hComp] at hEmb
    let FX : Finset R3 := V.filter (fun z => decide (z ∈ X))
    let FY : Finset R3 := V.filter (fun z => decide (z ∈ Y))
    have hFX : (FX : Set R3) = X := by
      ext z; simp only [FX, Finset.coe_filter, decide_eq_true_eq, Set.mem_setOf_eq]
      exact ⟨fun h => h.2, fun hz => ⟨by rw [← Finset.mem_coe, hVCoe]; exact hX hz, hz⟩⟩
    have hFY : (FY : Set R3) = Y := by
      ext z; simp only [FY, Finset.coe_filter, decide_eq_true_eq, Set.mem_setOf_eq]
      exact ⟨fun h => h.2, fun hz => ⟨by rw [← Finset.mem_coe, hVCoe]; exact hY hz, hz⟩⟩
    have hFX_sub : FX ⊆ V := Finset.filter_subset _ V
    have hFY_sub : FY ⊆ V := Finset.filter_subset _ V
    have hInter := (hAffV.convexHull_inter hFX_sub hFY_sub).symm
    rwa [hFX, hFY] at hInter

  have hEdgeTriSub : ∀ {e : R3 × R3}, e ∈ annDirEdges K_core →
      ∃ t ∈ K_core, ({e.1, e.2} : Set R3) ⊆ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro e he
    unfold annDirEdges at he
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;>
      exact ⟨t, ht, fun z hz => by simp at hz ⊢; tauto⟩

  have hEdgeSegInter : ∀ {e₁ e₂ : R3 × R3},
      e₁ ∈ annDirEdges K_core → e₂ ∈ annDirEdges K_core →
      segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 =
        convexHull ℝ (({e₁.1, e₁.2} : Set R3) ∩ {e₂.1, e₂.2}) := by
    intro e₁ e₂ he₁ he₂
    obtain ⟨t₁, ht₁, hS₁⟩ := hEdgeTriSub he₁
    obtain ⟨t₂, ht₂, hS₂⟩ := hEdgeTriSub he₂
    rw [← convexHull_pair e₁.1 e₁.2, ← convexHull_pair e₂.1 e₂.2]
    apply Set.Subset.antisymm
    · intro y ⟨hy₁, hy₂⟩
      have hyT₁ : y ∈ annTriSet t₁ := convexHull_mono hS₁ hy₁
      have hyT₂ : y ∈ annTriSet t₂ := convexHull_mono hS₂ hy₂
      have hyW : y ∈ convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
        rw [← hOri_K.2.2.2.1 t₁ ht₁ t₂ ht₂]
        exact ⟨hyT₁, hyT₂⟩
      have hy1 : y ∈ convexHull ℝ ({e₁.1, e₁.2} : Set R3) ∩
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := ⟨hy₁, hyW⟩
      rw [hHullInter ht₁ hS₁ Set.inter_subset_left] at hy1
      have hSub1 : ({e₁.1, e₁.2} : Set R3) ∩ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) ⊆
          ({e₁.1, e₁.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} := fun _ hz => ⟨hz.1, hz.2.2⟩
      have hy1' : y ∈ convexHull ℝ (({e₁.1, e₁.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) :=
        convexHull_mono hSub1 hy1
      have hy2 : y ∈ convexHull ℝ (({e₁.1, e₁.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) ∩
          convexHull ℝ ({e₂.1, e₂.2} : Set R3) := ⟨hy1', hy₂⟩
      rw [hHullInter ht₂ Set.inter_subset_right hS₂] at hy2
      have hSub2 : (({e₁.1, e₁.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) ∩ {e₂.1, e₂.2} ⊆
          ({e₁.1, e₁.2} : Set R3) ∩ {e₂.1, e₂.2} := fun _ hz => ⟨hz.1.1, hz.2⟩
      exact convexHull_mono hSub2 hy2
    · intro y hy
      exact ⟨convexHull_mono Set.inter_subset_left hy,
        convexHull_mono Set.inter_subset_right hy⟩

  obtain ⟨h3_bot, h3_top, hNodup_bot, hNodup_top, _, hPerm_bdry⟩ := id hDecomp

  have hCycEdgeInDir : ∀ {e : R3 × R3},
      (e ∈ cycleDirEdges C_bot ∨ e ∈ cycleDirEdges C_top) → e ∈ annDirEdges K_core := by
    intro e he
    have heB : e ∈ annBdryEdges K_core :=
      hPerm_bdry.mem_iff.mpr (List.mem_append.mpr he)
    unfold annBdryEdges at heB
    exact (List.mem_filter.mp heB).1

  obtain ⟨s_bot, ε_bot, hε_bot, hMono_bot, hPer_bot, hCal_bot⟩ :=
    periodic_curve_simple_poly_calibration (8 * r₀) β_bot C_bot hPos_bot
      (by linarith : 0 < 8 * r₀) h3_bot hNodup_bot hCont_βbot hβbot_period hβbot_eq_iff hRange_βbot
      (fun e₁ he₁ e₂ he₂ => hEdgeSegInter (hCycEdgeInDir (Or.inl he₁)) (hCycEdgeInDir (Or.inl he₂)))

  obtain ⟨s_top, ε_top, hε_top, hMono_top, hPer_top, hCal_top⟩ :=
    periodic_curve_simple_poly_calibration (8 * r₀) β_top C_top hPos_top
      (by linarith : 0 < 8 * r₀) h3_top hNodup_top hCont_βtop hβtop_period hβtop_eq_iff hRange_βtop
      (fun e₁ he₁ e₂ he₂ => hEdgeSegInter (hCycEdgeInDir (Or.inr he₁)) (hCycEdgeInDir (Or.inr he₂)))

  have hCompact_tri : ∀ t : AnnTri3, IsCompact (annTriSet t) := by
    intro t
    let B : Set (ℝ × ℝ × ℝ) :=
      Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    let Δ : Set (ℝ × ℝ × ℝ) := B ∩ {w | w.1 + w.2.1 + w.2.2 = 1}
    let ψ : ℝ × ℝ × ℝ → R3 := fun w => w.1 • t.1 + w.2.1 • t.2.1 + w.2.2 • t.2.2
    have hCompB : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hClosedB : IsClosed B := isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
    have hClosedSum : IsClosed {w : ℝ × ℝ × ℝ | w.1 + w.2.1 + w.2.2 = 1} :=
      isClosed_eq
        ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
          (continuous_snd.comp continuous_snd))
        continuous_const
    have hCompΔ : IsCompact Δ :=
      IsCompact.of_isClosed_subset hCompB (hClosedB.inter hClosedSum) Set.inter_subset_left
    have hContψ : Continuous ψ :=
      ((continuous_fst.smul continuous_const).add
        ((continuous_fst.comp continuous_snd).smul continuous_const)).add
        ((continuous_snd.comp continuous_snd).smul continuous_const)
    have hCombIcc : ∀ {x y a b : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        0 ≤ a → 0 ≤ b → a + b = 1 → a * x + b * y ∈ Set.Icc (0 : ℝ) 1 := by
      rintro x y a b ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ ha hb hab
      refine ⟨add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0), ?_⟩
      calc a * x + b * y ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
        _ = 1 := by linarith
    have hEq : annTriSet t = ψ '' Δ := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ ?_
        · intro z hz
          rcases hz with rfl | rfl | rfl
          · refine ⟨(1, 0, 0), ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, by norm_num⟩, ?_⟩
            simp [ψ]
          · refine ⟨(0, 1, 0), ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩, by norm_num⟩, ?_⟩
            simp [ψ]
          · refine ⟨(0, 0, 1), ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩, by norm_num⟩, ?_⟩
            simp [ψ]
        · rintro _ ⟨w, ⟨⟨hw1, hw2, hw3⟩, hsum⟩, rfl⟩ _ ⟨w', ⟨⟨hw1', hw2', hw3'⟩, hsum'⟩, rfl⟩ a b ha hb hab
          refine ⟨(a * w.1 + b * w'.1, a * w.2.1 + b * w'.2.1, a * w.2.2 + b * w'.2.2),
            ⟨⟨hCombIcc hw1 hw1' ha hb hab, hCombIcc hw2 hw2' ha hb hab, hCombIcc hw3 hw3' ha hb hab⟩, ?_⟩, ?_⟩
          · change (a * w.1 + b * w'.1) + (a * w.2.1 + b * w'.2.1) + (a * w.2.2 + b * w'.2.2) = 1
            have h1 : w.1 + w.2.1 + w.2.2 = 1 := hsum
            have h2 : w'.1 + w'.2.1 + w'.2.2 = 1 := hsum'
            calc (a * w.1 + b * w'.1) + (a * w.2.1 + b * w'.2.1) + (a * w.2.2 + b * w'.2.2)
                = a * (w.1 + w.2.1 + w.2.2) + b * (w'.1 + w'.2.1 + w'.2.2) := by ring
              _ = 1 := by rw [h1, h2]; linarith
          · dsimp only [ψ]
            simp only [add_smul, mul_smul, smul_add]
            abel
      · rintro _ ⟨w, ⟨⟨hw1, hw2, hw3⟩, hsum⟩, rfl⟩
        have hsum' : w.1 + w.2.1 + w.2.2 = 1 := hsum
        have ht1 : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
        have ht2 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
        have ht3 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
        have hConv : Convex ℝ (annTriSet t) := convex_convexHull ℝ _
        rcases eq_or_lt_of_le hw1.2 with hw1_eq | hw1_lt
        · have hw2_0 : w.2.1 = 0 := by linarith [hw2.1, hw3.1]
          have hw3_0 : w.2.2 = 0 := by linarith [hw2.1, hw3.1]
          dsimp only [ψ]
          rw [hw1_eq, hw2_0, hw3_0]
          simpa using ht1
        · let s : ℝ := 1 - w.1
          have hs_pos : 0 < s := by dsimp [s]; linarith
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          have h23_sum : w.2.1 / s + w.2.2 / s = 1 := by
            rw [← add_div, div_eq_iff hs_ne]; dsimp [s]; linarith
          have h23_mem : (w.2.1 / s) • t.2.1 + (w.2.2 / s) • t.2.2 ∈ annTriSet t :=
            hConv ht2 ht3 (div_nonneg hw2.1 (le_of_lt hs_pos))
              (div_nonneg hw3.1 (le_of_lt hs_pos)) h23_sum
          have h123_mem : w.1 • t.1 + s • ((w.2.1 / s) • t.2.1 + (w.2.2 / s) • t.2.2) ∈ annTriSet t :=
            hConv ht1 h23_mem hw1.1 (le_of_lt hs_pos) (by dsimp [s]; ring)
          have hEqPt : w.1 • t.1 + s • ((w.2.1 / s) • t.2.1 + (w.2.2 / s) • t.2.2) = ψ w := by
            dsimp only [ψ]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne,
              ← add_assoc]
          rwa [← hEqPt]
    rw [hEq]
    exact hCompΔ.image hContψ

  have hCompact_list : ∀ L : List AnnTri3, IsCompact (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
      have hEmp : annSurfCarrier [] = ∅ := by
        ext y; simp [annSurfCarrier]
      rw [hEmp]
      exact isCompact_empty
    | cons hd tl ih =>
      have hUn : annSurfCarrier (hd :: tl) = annTriSet hd ∪ annSurfCarrier tl := by
        ext y; simp [annSurfCarrier]
      rw [hUn]
      exact (hCompact_tri hd).union ih

  obtain ⟨θ, ⟨δ, hδ_pos, hθ_osc⟩, hθ_drift⟩ :=
    square_collar_angle_oscillation_and_drift
      c_cut c₁ p r₀ h_tilde h_tilde_inv g_col (annSurfCarrier K_core)
      hc_pos hc_lt hr₀_pos hCont_inv hLeft_ht (hCompact_list K_core) hSub_K hCol_collar

  have hε_sum : ε_bot + ε_top = 0 :=
    oriented_tri_surf_cmod1_stokes_winding_cancel
      K_core C_bot C_top hPos_bot hPos_top (8 * r₀) δ β_bot β_top
      s_bot s_top ε_bot ε_top θ
      hOri_K hDecomp (by linarith : 0 < 8 * r₀) hδ_pos
      hCont_βbot hCont_βtop
      (fun s₁ s₂ hEq => (hβbot_eq_iff s₁ s₂).mp hEq)
      (fun s₁ s₂ hEq => (hβtop_eq_iff s₁ s₂).mp hEq)
      hε_bot hε_top
      hMono_bot hPer_bot hCal_bot
      hMono_top hPer_top hCal_top
      hθ_osc
      (fun t => hθ_drift (-c_cut) (by rw [abs_neg, abs_of_pos hc_pos]) t)
      (fun t => hθ_drift c_cut (abs_of_pos hc_pos) t)

  exact ⟨s_bot, s_top, ε_bot, ε_top, s_col_brks,
    hε_bot, hε_top, hε_sum,
    hMono_bot, hPer_bot, hCal_bot,
    hMono_top, hPer_top, hCal_top,
    hBrk2, hBrkChain, hBrk0, hBrkL, hBrkAff⟩


theorem oriented_tri_surf_comb_lift_and_bary_geom (K : List AnnTri3) (C_bot C_top : List R3)
    (hPos_bot : 0 < C_bot.length) (hPos_top : 0 < C_top.length)
    (γs : List (List R3)) (m_bot m_top : Fin γs.length → ℤ)
    (hKne : K ≠ [])
    (hOri : IsOrientedTriSurf2 K)
    (hConn3D : ∀ u ∈ annSurfVerts K, ∀ w ∈ annSurfVerts K,
      Relation.ReflTransGen
        (fun x y => (x, y) ∈ annDirEdges K ∨ (y, x) ∈ annDirEdges K) u w)
    (hBdryDecomp : IsBdryCycleDecomposition K C_bot C_top)
    (hLen2 : 2 ≤ γs.length)
    (hArcs3D : ∀ i : Fin γs.length,
      IsChordlessSpanningArc K
        {y : R3 | ∃ e ∈ cycleDirEdges C_bot, y ∈ segment ℝ e.1 e.2}
        {y : R3 | ∃ e ∈ cycleDirEdges C_top, y ∈ segment ℝ e.1 e.2}
        (γs[i.val]'i.isLt))
    (hDisj3D : ∀ i j : Fin γs.length, i ≠ j →
      Disjoint (polyChain3D (γs[i.val]'i.isLt)) (polyChain3D (γs[j.val]'j.isLt)))
    (hMono_bot : StrictMono m_bot)
    (hWrap_bot : ∀ (h0 : 0 < γs.length) (hL : γs.length - 1 < γs.length),
      m_bot ⟨γs.length - 1, hL⟩ < m_bot ⟨0, h0⟩ + (C_bot.length : ℤ))
    (hMono_top : StrictMono m_top)
    (hWrap_top : ∀ (h0 : 0 < γs.length) (hL : γs.length - 1 < γs.length),
      m_top ⟨γs.length - 1, hL⟩ < m_top ⟨0, h0⟩ + (C_top.length : ℤ))
    (hEnd_bot : ∀ i : Fin γs.length, ∀ h0 : 0 < (γs[i.val]'i.isLt).length,
      (γs[i.val]'i.isLt)[0]'h0 = cycGet C_bot hPos_bot (m_bot i))
    (hEnd_top : ∀ i : Fin γs.length, ∀ hL : (γs[i.val]'i.isLt).length - 1 < (γs[i.val]'i.isLt).length,
      (γs[i.val]'i.isLt)[(γs[i.val]'i.isLt).length - 1]'hL =
        cycGet C_top.reverse (Nat.lt_of_lt_of_eq hPos_top C_top.length_reverse.symm) (m_top i)) :
    ∃ (n_V : ℕ) (pos_V : Fin n_V → R3) (tris_K : List (CombTri n_V))
      (c_bot c_top : List (Fin n_V)) (hBot : 0 < c_bot.length) (hTop : 0 < c_top.length)
      (αs : List (List (Fin n_V))) (hLen_α : αs.length = γs.length),
      let m_bot' : Fin αs.length → ℤ := fun j => m_bot ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hLen_α⟩
      let m_top' : Fin αs.length → ℤ := fun j => m_top ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hLen_α⟩
      let geom : (Fin n_V → ℝ) → R3 := fun w => ∑ v : Fin n_V, w v • pos_V v
      Function.Injective pos_V ∧
      c_bot.map pos_V = C_bot ∧
      c_top.map pos_V = C_top ∧
      αs.map (List.map pos_V) = γs ∧
      combNegTwoChi n_V tris_K = annNegTwoChi K ∧
      (∀ u v : Fin n_V,
        Relation.ReflTransGen
          (fun x y => (x, y) ∈ combDirEdges tris_K ∨ (y, x) ∈ combDirEdges tris_K) u v) ∧
      IsMultiArcCombInput n_V tris_K c_bot c_top hBot hTop αs m_bot' m_top' ∧
      (∀ s : Finset (Fin n_V),
        geom '' simplexCarrier n_V s = convexHull ℝ (pos_V '' (s : Set (Fin n_V)))) ∧
      geom '' surf2Carrier n_V (tris_K.map combTriFinset) = annSurfCarrier K ∧
      Set.InjOn geom (surf2Carrier n_V (tris_K.map combTriFinset)) ∧
      (∀ y ∈ annBdryCarrier K, ∃ e ∈ combBdryEdges tris_K,
        y ∈ segment ℝ (pos_V e.1) (pos_V e.2)) ∧
      (∀ f₁ ∈ tris_K.map combTriFinset, ∀ f₂ ∈ tris_K.map combTriFinset,
        (geom '' simplexCarrier n_V f₁) ∩ (geom '' simplexCarrier n_V f₂) =
          geom '' simplexCarrier n_V (f₁ ∩ f₂)) ∧
      (∀ f ∈ tris_K.map combTriFinset, ∀ e ∈ combDirEdges tris_K,
        (geom '' simplexCarrier n_V f) ∩ segment ℝ (pos_V e.1) (pos_V e.2) =
          geom '' simplexCarrier n_V (f ∩ {e.1, e.2})) :=
by
  have hMapId : ∀ {α : Type} {f : α → α} {l : List α},
      (∀ x ∈ l, f x = x) → l.map f = l := by
    intro α f l h
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

  have hCbot_mem_bdry : ∀ x ∈ C_bot, ∃ e ∈ annBdryEdges K, e.1 = x := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨r, hr, rfl⟩
    let e : R3 × R3 :=
      (C_bot[r]'hr, C_bot[(r + 1) % C_bot.length]'(Nat.mod_lt _ hPos_bot))
    have he_cyc : e ∈ cycleDirEdges C_bot :=
      List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_finRange _, rfl⟩
    have he_bdry : e ∈ annBdryEdges K :=
      hBdryDecomp.2.2.2.2.2.mem_iff.mpr (List.mem_append_left _ he_cyc)
    exact ⟨e, he_bdry, rfl⟩

  have hCtop_mem_bdry : ∀ x ∈ C_top, ∃ e ∈ annBdryEdges K, e.1 = x := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨r, hr, rfl⟩
    let e : R3 × R3 :=
      (C_top[r]'hr, C_top[(r + 1) % C_top.length]'(Nat.mod_lt _ hPos_top))
    have he_cyc : e ∈ cycleDirEdges C_top :=
      List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_finRange _, rfl⟩
    have he_bdry : e ∈ annBdryEdges K :=
      hBdryDecomp.2.2.2.2.2.mem_iff.mpr (List.mem_append_right _ he_cyc)
    exact ⟨e, he_bdry, rfl⟩

  
  
  
  
  have hLift : ∃ (n_V : ℕ) (pos_V : Fin n_V → R3) (idxOf : R3 → Fin n_V)
      (tris_K : List (CombTri n_V))
      (c_bot c_top : List (Fin n_V)) (hBot : 0 < c_bot.length) (hTop : 0 < c_top.length)
      (αs : List (List (Fin n_V))) (hLen_α : αs.length = γs.length),
      n_V = (annSurfVerts K).length ∧
      0 < n_V ∧
      Function.Injective pos_V ∧
      (∀ u : Fin n_V, pos_V u ∈ annSurfVerts K) ∧
      (∀ x ∈ annSurfVerts K, pos_V (idxOf x) = x) ∧
      tris_K.length = K.length ∧
      tris_K.map (fun τ => (pos_V τ.1, pos_V τ.2.1, pos_V τ.2.2)) = K ∧
      (∀ v : Fin n_V, ∃ τ ∈ tris_K, v ∈ combTriFinset τ) ∧
      c_bot.map pos_V = C_bot ∧
      c_top.map pos_V = C_top ∧
      αs.map (List.map pos_V) = γs := by
    let L_flat : List R3 := K.flatMap fun t => [t.1, t.2.1, t.2.2]
    let V_K : List R3 := annSurfVerts K
    have hVK_nodup : V_K.Nodup := @List.nodup_dedup R3 (Classical.decEq R3) L_flat
    have hVK_mem : ∀ x : R3, x ∈ V_K ↔ x ∈ L_flat :=
      fun x => @List.mem_dedup R3 (Classical.decEq R3) x L_flat
    let n_V : ℕ := V_K.length
    have hn_pos : 0 < n_V := by
      obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil K hKne
      have hmem : t₀.1 ∈ V_K :=
        (hVK_mem t₀.1).mpr (List.mem_flatMap.mpr ⟨t₀, ht₀, by simp⟩)
      exact List.length_pos_of_mem hmem
    let pos_V : Fin n_V → R3 := fun u => V_K[u.val]'u.isLt
    have hInj_pos : Function.Injective pos_V := by
      intro u₁ u₂ hEq
      exact Fin.ext ((hVK_nodup.getElem_inj_iff (hi := u₁.isLt) (hj := u₂.isLt)).mp hEq)
    have hPos_mem_V : ∀ u : Fin n_V, pos_V u ∈ V_K :=
      fun u => List.getElem_mem u.isLt
    have hSurj_V : ∀ x ∈ V_K, ∃ u : Fin n_V, pos_V u = x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨⟨i, hi⟩, rfl⟩
    let idxOf : R3 → Fin n_V := fun x =>
      @dite (Fin n_V) (∃ u : Fin n_V, pos_V u = x) (Classical.propDecidable _)
        (fun h => Classical.choose h) (fun _ => ⟨0, hn_pos⟩)
    have hRightInv_ex : ∀ {x : R3}, (∃ u : Fin n_V, pos_V u = x) → pos_V (idxOf x) = x := by
      intro x hx
      dsimp only [idxOf]
      split_ifs
      exact Classical.choose_spec hx
    have hRightInv : ∀ x ∈ V_K, pos_V (idxOf x) = x :=
      fun x hx => hRightInv_ex (hSurj_V x hx)
    have hLeftInv : ∀ u : Fin n_V, idxOf (pos_V u) = u :=
      fun u => hInj_pos (hRightInv_ex ⟨u, rfl⟩)
    let tris_K : List (CombTri n_V) :=
      K.map fun t => (idxOf t.1, idxOf t.2.1, idxOf t.2.2)
    let c_bot : List (Fin n_V) := C_bot.map idxOf
    let c_top : List (Fin n_V) := C_top.map idxOf
    let αs : List (List (Fin n_V)) := γs.map (List.map idxOf)
    have hBot : 0 < c_bot.length := by
      dsimp only [c_bot]; rw [List.length_map]; exact hPos_bot
    have hTop : 0 < c_top.length := by
      dsimp only [c_top]; rw [List.length_map]; exact hPos_top
    have hLen_α : αs.length = γs.length := List.length_map _
    have hTriVert_mem : ∀ t ∈ K, t.1 ∈ V_K ∧ t.2.1 ∈ V_K ∧ t.2.2 ∈ V_K := by
      intro t ht
      exact ⟨(hVK_mem t.1).mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩),
             (hVK_mem t.2.1).mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩),
             (hVK_mem t.2.2).mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)⟩
    have hTris_map : tris_K.map (fun τ => (pos_V τ.1, pos_V τ.2.1, pos_V τ.2.2)) = K := by
      dsimp only [tris_K]
      rw [List.map_map]
      refine hMapId ?_
      intro t ht
      rcases hTriVert_mem t ht with ⟨h1, h2, h3⟩
      exact Prod.ext (hRightInv t.1 h1)
        (Prod.ext (hRightInv t.2.1 h2) (hRightInv t.2.2 h3))
    have hVertCov : ∀ v : Fin n_V, ∃ τ ∈ tris_K, v ∈ combTriFinset τ := by
      intro v
      have hvL : pos_V v ∈ L_flat := (hVK_mem (pos_V v)).mp (hPos_mem_V v)
      rcases List.mem_flatMap.mp hvL with ⟨t, ht, hv_t⟩
      refine ⟨(idxOf t.1, idxOf t.2.1, idxOf t.2.2), List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_t
      simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hv_t with hEq | hEq | hEq
      · left; rw [← hEq, hLeftInv]
      · right; left; rw [← hEq, hLeftInv]
      · right; right; rw [← hEq, hLeftInv]
    have hDirEdge_mem_V : ∀ e ∈ annDirEdges K, e.1 ∈ V_K ∧ e.2 ∈ V_K := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨t, ht, he_t⟩
      rcases hTriVert_mem t ht with ⟨h1, h2, h3⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
      rcases he_t with rfl | rfl | rfl
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h3⟩
      · exact ⟨h3, h1⟩
    have hMap_bot : c_bot.map pos_V = C_bot := by
      dsimp only [c_bot]; rw [List.map_map]
      refine hMapId ?_
      intro x hx
      rcases hCbot_mem_bdry x hx with ⟨e, he_bdry, rfl⟩
      exact hRightInv e.1 (hDirEdge_mem_V e (List.mem_of_mem_filter he_bdry)).1
    have hMap_top : c_top.map pos_V = C_top := by
      dsimp only [c_top]; rw [List.map_map]
      refine hMapId ?_
      intro x hx
      rcases hCtop_mem_bdry x hx with ⟨e, he_bdry, rfl⟩
      exact hRightInv e.1 (hDirEdge_mem_V e (List.mem_of_mem_filter he_bdry)).1
    have hMap_αs : αs.map (List.map pos_V) = γs := by
      dsimp only [αs]; rw [List.map_map]
      refine hMapId ?_
      intro γ hγ
      rcases List.mem_iff_getElem.mp hγ with ⟨i, hi, rfl⟩
      dsimp only [Function.comp_apply]; rw [List.map_map]
      refine hMapId ?_
      intro x hx
      exact hRightInv x ((hArcs3D ⟨i, hi⟩).2.2.1 x hx)
    exact ⟨n_V, pos_V, idxOf, tris_K, c_bot, c_top, hBot, hTop, αs, hLen_α,
      rfl, hn_pos, hInj_pos, hPos_mem_V, hRightInv, List.length_map _,
      hTris_map, hVertCov, hMap_bot, hMap_top, hMap_αs⟩

  obtain ⟨n_V, pos_V, idxOf, tris_K, c_bot, c_top, hBot, hTop, αs, hLen_α,
    hn_eq, hn_pos, hInj_pos, hPos_mem_V, hRightInv, hTris_len,
    hTris_map, hVertCov, hMap_bot, hMap_top, hMap_αs⟩ := hLift

  
  
  
  let F_edge : Fin n_V × Fin n_V → R3 × R3 := Prod.map pos_V pos_V
  have hInj_edge : Function.Injective F_edge := hInj_pos.prodMap hInj_pos
  have hDir_map : (combDirEdges tris_K).map F_edge = annDirEdges K := by
    rw [← hTris_map]
    simp [combDirEdges, annDirEdges, List.flatMap_map, List.map_flatMap, F_edge, Prod.map]
  have hMem_dir : ∀ a b : Fin n_V,
      (a, b) ∈ combDirEdges tris_K ↔ (pos_V a, pos_V b) ∈ annDirEdges K := by
    intro a b
    constructor
    · intro h
      rw [← hDir_map]
      exact List.mem_map.mpr ⟨(a, b), h, rfl⟩
    · intro h
      rw [← hDir_map] at h
      rcases List.mem_map.mp h with ⟨e, he, hEq⟩
      have hEq' : e = (a, b) := hInj_edge hEq
      exact hEq' ▸ he
  have hBdry_map : (combBdryEdges tris_K).map F_edge = annBdryEdges K := by
    unfold combBdryEdges annBdryEdges
    rw [← hDir_map, List.filter_map]
    congr 1
    apply List.filter_congr
    intro e _
    dsimp only [Function.comp_apply, F_edge, Prod.map]
    rw [hDir_map]
    exact (@decide_eq_decide _ _ _ (Classical.propDecidable _)).mpr
      ⟨fun h1 h2 => h1 ((hMem_dir e.2 e.1).mpr h2),
       fun h1 h2 => h1 ((hMem_dir e.2 e.1).mp h2)⟩
  have hChi_eq : combNegTwoChi n_V tris_K = annNegTwoChi K := by
    unfold combNegTwoChi annNegTwoChi
    have hL_bdry : (combBdryEdges tris_K).length = (annBdryEdges K).length := by
      simpa using congrArg List.length hBdry_map
    rw [hTris_len, hL_bdry, hn_eq]
  have hBdry_sub : ∀ y ∈ annBdryCarrier K, ∃ e ∈ combBdryEdges tris_K,
      y ∈ segment ℝ (pos_V e.1) (pos_V e.2) := by
    rintro y ⟨e₃, he₃, hy_seg⟩
    rw [← hBdry_map] at he₃
    rcases List.mem_map.mp he₃ with ⟨e, he, rfl⟩
    exact ⟨e, he, hy_seg⟩
  have hLink_map : ∀ v : Fin n_V,
      (combLinkArrows tris_K v).map F_edge = annLinkArrows K (pos_V v) := by
    intro v
    rw [← hTris_map]
    unfold combLinkArrows annLinkArrows
    rw [List.filterMap_map, List.map_filterMap]
    apply List.filterMap_congr
    intro τ _
    dsimp only [Function.comp_apply]
    by_cases h1 : v = τ.1
    · subst h1
      simp [F_edge, Prod.map]
    · have h1' : pos_V v ≠ pos_V τ.1 := fun h => h1 (hInj_pos h)
      by_cases h2 : v = τ.2.1
      · subst h2
        simp [h1, h1', F_edge, Prod.map]
      · have h2' : pos_V v ≠ pos_V τ.2.1 := fun h => h2 (hInj_pos h)
        by_cases h3 : v = τ.2.2
        · subst h3
          simp [h1, h1', h2, h2', F_edge, Prod.map]
        · have h3' : pos_V v ≠ pos_V τ.2.2 := fun h => h3 (hInj_pos h)
          simp [h1, h1', h2, h2', h3, h3']

  have hCycEdge_map : ∀ (L : List (Fin n_V)) (M : List R3), L.map pos_V = M →
      (cycEdgeList L).map F_edge = cycleDirEdges M := by
    rintro L _ rfl
    unfold cycEdgeList cycleDirEdges
    refine List.ext_getElem (by simp) ?_
    intro r hr1 hr2
    simp [F_edge, Prod.map]
  have hLinEdge_map : ∀ (L : List (Fin n_V)) (M : List R3), L.map pos_V = M →
      ((List.finRange (L.length - 1)).map fun i =>
        (L[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
         L[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))).map F_edge =
      (List.finRange (M.length - 1)).map fun i =>
        (M[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
         M[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) := by
    rintro L _ rfl
    refine List.ext_getElem (by simp) ?_
    intro r hr1 hr2
    simp [F_edge, Prod.map]

  have hTris_ne : tris_K ≠ [] := by
    intro hNil
    rw [hNil, List.length_nil] at hTris_len
    exact hKne (List.eq_nil_of_length_eq_zero hTris_len.symm)
  have hTris_nodup : tris_K.Nodup := by
    have hNod : (tris_K.map (fun τ => (pos_V τ.1, pos_V τ.2.1, pos_V τ.2.2))).Nodup := by
      rw [hTris_map]
      exact hOri.1
    exact List.Nodup.of_map _ hNod
  have hDir_nodup : (combDirEdges tris_K).Nodup := by
    have hNod : ((combDirEdges tris_K).map F_edge).Nodup := by
      rw [hDir_map]
      exact hOri.2.1
    exact List.Nodup.of_map _ hNod
  have hTri_distinct : ∀ τ ∈ tris_K, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := by
    intro τ hτ
    let t : AnnTri3 := (pos_V τ.1, pos_V τ.2.1, pos_V τ.2.2)
    have ht : t ∈ K := by
      rw [← hTris_map]
      exact List.mem_map.mpr ⟨τ, hτ, rfl⟩
    have hNotCol : ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := hOri.2.2.1 t ht
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      apply hNotCol
      refine (collinear_pair ℝ t.1 t.2.2).subset ?_
      intro z hz
      simp only [t, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · left; rfl
      · left; exact congrArg pos_V hEq.symm
      · right; rfl
    · intro hEq
      apply hNotCol
      refine (collinear_pair ℝ t.1 t.2.1).subset ?_
      intro z hz
      simp only [t, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · left; rfl
      · right; rfl
      · right; exact congrArg pos_V hEq.symm
    · intro hEq
      apply hNotCol
      refine (collinear_pair ℝ t.1 t.2.1).subset ?_
      intro z hz
      simp only [t, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · left; rfl
      · right; rfl
      · left; exact congrArg pos_V hEq
  have hTri_card3 : ∀ τ ∈ tris_K, (combTriFinset τ).card = 3 := by
    intro τ hτ
    rcases hTri_distinct τ hτ with ⟨h12, h23, h31⟩
    have hNot1 : τ.1 ∉ ({τ.2.1, τ.2.2} : Finset (Fin n_V)) := by
      simp [h12, h31.symm]
    have hNot2 : τ.2.1 ∉ ({τ.2.2} : Finset (Fin n_V)) := by
      simp [h23]
    dsimp only [combTriFinset]
    rw [Finset.card_insert_of_notMem hNot1, Finset.card_insert_of_notMem hNot2,
      Finset.card_singleton]

  have hCombFans : ∀ v : Fin n_V, IsValidCombFan (combLinkArrows tris_K v) v := by
    intro v
    obtain ⟨us_R3, hUs_nodup, hv_notMem, hBranches⟩ :=
      hOri.2.2.2.2 (pos_V v) (hPos_mem_V v)
    have hArr_mem_V : ∀ p ∈ annLinkArrows K (pos_V v),
        p.1 ∈ annSurfVerts K ∧ p.2 ∈ annSurfVerts K := by
      intro p hp
      rw [← hLink_map v] at hp
      rcases List.mem_map.mp hp with ⟨e, _, rfl⟩
      exact ⟨hPos_mem_V e.1, hPos_mem_V e.2⟩
    rcases hBranches with ⟨hLen3, hPerm3⟩ | ⟨hLen2, hPerm2⟩
    · have hUs_in_V : ∀ x ∈ us_R3, x ∈ annSurfVerts K := by
        intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨r, hr, rfl⟩
        let p : R3 × R3 :=
          (us_R3[r]'hr, us_R3[(r + 1) % us_R3.length]'(Nat.mod_lt _ (by omega)))
        have hp : p ∈ annLinkArrows K (pos_V v) :=
          hPerm3.mem_iff.mpr (List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_finRange _, rfl⟩)
        exact (hArr_mem_V p hp).1
      let us : List (Fin n_V) := us_R3.map idxOf
      have hUs_map : us.map pos_V = us_R3 := by
        dsimp only [us]; rw [List.map_map]
        exact hMapId (fun x hx => hRightInv x (hUs_in_V x hx))
      have hUs_len : us.length = us_R3.length := List.length_map _
      refine ⟨us, ?_, ?_, Or.inl ⟨by omega, ?_⟩⟩
      · exact List.Nodup.of_map pos_V (hUs_map.symm ▸ hUs_nodup)
      · intro hv_us
        exact hv_notMem (hUs_map ▸ List.mem_map_of_mem hv_us)
      · apply (List.map_perm_map_iff hInj_edge).mp
        rw [hLink_map v]
        have hEqRhs := hCycEdge_map us us_R3 hUs_map
        unfold cycEdgeList cycleDirEdges at hEqRhs
        rw [hEqRhs]
        exact hPerm3
    · have hUs_in_V : ∀ x ∈ us_R3, x ∈ annSurfVerts K := by
        intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨r, hr, rfl⟩
        by_cases hr_lt : r < us_R3.length - 1
        · let p : R3 × R3 :=
            (us_R3[r]'(by omega), us_R3[r + 1]'(by omega))
          have hp : p ∈ annLinkArrows K (pos_V v) :=
            hPerm2.mem_iff.mpr (List.mem_map.mpr ⟨⟨r, hr_lt⟩, List.mem_finRange _, rfl⟩)
          exact (hArr_mem_V p hp).1
        · let idx : Fin (us_R3.length - 1) := ⟨us_R3.length - 2, by omega⟩
          let p : R3 × R3 :=
            (us_R3[idx.val]'(by omega), us_R3[idx.val + 1]'(by omega))
          have hp : p ∈ annLinkArrows K (pos_V v) :=
            hPerm2.mem_iff.mpr (List.mem_map.mpr ⟨idx, List.mem_finRange _, rfl⟩)
          have hSnd : p.2 = us_R3[r]'hr := by
            dsimp only [p, idx]; congr 1; omega
          rw [← hSnd]
          exact (hArr_mem_V p hp).2
      let us : List (Fin n_V) := us_R3.map idxOf
      have hUs_map : us.map pos_V = us_R3 := by
        dsimp only [us]; rw [List.map_map]
        exact hMapId (fun x hx => hRightInv x (hUs_in_V x hx))
      have hUs_len : us.length = us_R3.length := List.length_map _
      refine ⟨us, ?_, ?_, Or.inr ⟨by omega, ?_⟩⟩
      · exact List.Nodup.of_map pos_V (hUs_map.symm ▸ hUs_nodup)
      · intro hv_us
        exact hv_notMem (hUs_map ▸ List.mem_map_of_mem hv_us)
      · apply (List.map_perm_map_iff hInj_edge).mp
        rw [hLink_map v, hLinEdge_map us us_R3 hUs_map]
        exact hPerm2

  have hNoOppArrows : ∀ a b c : Fin n_V,
      (b, c) ∈ combLinkArrows tris_K a → (c, b) ∉ combLinkArrows tris_K a := by
    intro a b c hbc hcb
    obtain ⟨us, hUs_nod, _, hFan⟩ := hCombFans a
    rcases hFan with ⟨hLen3, hPerm3⟩ | ⟨hLen2, hPerm2⟩
    · have hbc' := hPerm3.mem_iff.mp hbc
      have hcb' := hPerm3.mem_iff.mp hcb
      rcases List.mem_map.mp hbc' with ⟨i, _, hEq1⟩
      rcases List.mem_map.mp hcb' with ⟨j, _, hEq2⟩
      have hib : us[i.val]'i.isLt = b := (Prod.mk.inj hEq1).1
      have hic : us[(i.val + 1) % us.length]'(Nat.mod_lt _ (by omega)) = c :=
        (Prod.mk.inj hEq1).2
      have hjc : us[j.val]'j.isLt = c := (Prod.mk.inj hEq2).1
      have hjb : us[(j.val + 1) % us.length]'(Nat.mod_lt _ (by omega)) = b :=
        (Prod.mk.inj hEq2).2
      have hij1 : (i.val + 1) % us.length = j.val :=
        (hUs_nod.getElem_inj_iff (hi := Nat.mod_lt _ (by omega)) (hj := j.isLt)).mp
          (hic.trans hjc.symm)
      have hji1 : (j.val + 1) % us.length = i.val :=
        (hUs_nod.getElem_inj_iff (hi := Nat.mod_lt _ (by omega)) (hj := i.isLt)).mp
          (hjb.trans hib.symm)
      have hi_lt : i.val < us.length := i.isLt
      have hj_lt : j.val < us.length := j.isLt
      by_cases hi1 : i.val + 1 < us.length
      · rw [Nat.mod_eq_of_lt hi1] at hij1
        by_cases hj1 : j.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hj1] at hji1
          omega
        · have hj_eq : j.val + 1 = us.length := by omega
          rw [hj_eq, Nat.mod_self] at hji1
          omega
      · have hi_eq : i.val + 1 = us.length := by omega
        rw [hi_eq, Nat.mod_self] at hij1
        have hj0 : j.val = 0 := hij1.symm
        rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hji1
        omega
    · have hbc' := hPerm2.mem_iff.mp hbc
      have hcb' := hPerm2.mem_iff.mp hcb
      rcases List.mem_map.mp hbc' with ⟨i, _, hEq1⟩
      rcases List.mem_map.mp hcb' with ⟨j, _, hEq2⟩
      have hib : us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) = b :=
        (Prod.mk.inj hEq1).1
      have hic : us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) = c :=
        (Prod.mk.inj hEq1).2
      have hjc : us[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)) = c :=
        (Prod.mk.inj hEq2).1
      have hjb : us[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt) = b :=
        (Prod.mk.inj hEq2).2
      have hij1 : i.val + 1 = j.val :=
        (hUs_nod.getElem_inj_iff (hi := Nat.add_lt_of_lt_sub i.isLt)
          (hj := Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))).mp (hic.trans hjc.symm)
      have hji1 : j.val + 1 = i.val :=
        (hUs_nod.getElem_inj_iff (hi := Nat.add_lt_of_lt_sub j.isLt)
          (hj := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))).mp (hjb.trans hib.symm)
      omega

  have hNoSharedDirEdge : ∀ σ₁ ∈ tris_K, ∀ σ₂ ∈ tris_K, σ₁ ≠ σ₂ →
      ∀ e : Fin n_V × Fin n_V,
        e ∈ [(σ₁.1, σ₁.2.1), (σ₁.2.1, σ₁.2.2), (σ₁.2.2, σ₁.1)] →
        e ∉ [(σ₂.1, σ₂.2.1), (σ₂.2.1, σ₂.2.2), (σ₂.2.2, σ₂.1)] := by
    intro σ₁ hσ₁ σ₂ hσ₂ hNe e he₁ he₂
    have hPair := (List.nodup_flatMap.mp hDir_nodup).2
    rcases List.mem_iff_getElem.mp hσ₁ with ⟨r₁, hr₁, rfl⟩
    rcases List.mem_iff_getElem.mp hσ₂ with ⟨r₂, hr₂, rfl⟩
    have hr_ne : r₁ ≠ r₂ := fun h => hNe (by subst h; rfl)
    rcases Nat.lt_or_gt_of_ne hr_ne with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hPair r₁ r₂ hr₁ hr₂ hlt) he₁ he₂
    · exact (List.pairwise_iff_getElem.mp hPair r₂ r₁ hr₂ hr₁ hgt) he₂ he₁

  have hFinset_nodup : (tris_K.map combTriFinset).Nodup := by
    refine (List.nodup_map_iff_inj_on hTris_nodup).mpr ?_
    rintro ⟨a, b, c⟩ h₁ ⟨x, y, z⟩ h₂ hEqFin
    rcases hTri_distinct (a, b, c) h₁ with ⟨hab, hbc, hca⟩
    rcases hTri_distinct (x, y, z) h₂ with ⟨hxy, hyz, hzx⟩
    dsimp only at hab hbc hca hxy hyz hzx
    have hx : x ∈ combTriFinset (a, b, c) := by
      rw [hEqFin]; simp [combTriFinset]
    have hy : y ∈ combTriFinset (a, b, c) := by
      rw [hEqFin]; simp [combTriFinset]
    have hz : z ∈ combTriFinset (a, b, c) := by
      rw [hEqFin]; simp [combTriFinset]
    simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    have h_abc_arr : (b, c) ∈ combLinkArrows tris_K a :=
      List.mem_filterMap.mpr ⟨(a, b, c), h₁, by simp⟩
    rcases hx with hxa | hxb | hxc <;> subst x <;>
      rcases hy with hya | hyb | hyc <;> subst y <;>
      rcases hz with hza | hzb | hzc <;> subst z <;>
      try contradiction
    · rfl
    · exfalso
      refine hNoOppArrows a b c h_abc_arr ?_
      exact List.mem_filterMap.mpr ⟨(a, c, b), h₂, by simp⟩
    · exfalso
      refine hNoOppArrows a b c h_abc_arr ?_
      exact List.mem_filterMap.mpr ⟨(b, a, c), h₂, by simp [hab]⟩
    · exfalso
      have hNe : (a, b, c) ≠ (b, c, a) := fun h => hab (Prod.mk.inj h).1
      exact hNoSharedDirEdge (a, b, c) h₁ (b, c, a) h₂ hNe (a, b) (by simp) (by simp)
    · exfalso
      have hNe : (a, b, c) ≠ (c, a, b) := fun h => hca.symm (Prod.mk.inj h).1
      exact hNoSharedDirEdge (a, b, c) h₁ (c, a, b) h₂ hNe (a, b) (by simp) (by simp)
    · exfalso
      refine hNoOppArrows a b c h_abc_arr ?_
      exact List.mem_filterMap.mpr ⟨(c, b, a), h₂, by simp [hca.symm, hab]⟩

  have hConn_K : ∀ u v : Fin n_V,
      Relation.ReflTransGen
        (fun x y => (x, y) ∈ combDirEdges tris_K ∨ (y, x) ∈ combDirEdges tris_K) u v := by
    let R_3D : R3 → R3 → Prop :=
      fun x y => (x, y) ∈ annDirEdges K ∨ (y, x) ∈ annDirEdges K
    let R_comb : Fin n_V → Fin n_V → Prop :=
      fun x y => (x, y) ∈ combDirEdges tris_K ∨ (y, x) ∈ combDirEdges tris_K
    have hPullWalk : ∀ (u : Fin n_V) (y : R3),
        Relation.ReflTransGen R_3D (pos_V u) y →
        ∃ b : Fin n_V, pos_V b = y ∧ Relation.ReflTransGen R_comb u b := by
      intro u y hWalk
      induction hWalk with
      | refl => exact ⟨u, rfl, Relation.ReflTransGen.refl⟩
      | @tail x z _ hStep ih =>
        obtain ⟨a, rfl, hWalk_ua⟩ := ih
        rcases hStep with hFwd | hRev
        · rw [← hDir_map] at hFwd
          rcases List.mem_map.mp hFwd with ⟨⟨α, β⟩, hEdge, hEq⟩
          have hα : α = a := hInj_pos (Prod.mk.inj hEq).1
          have hβ : pos_V β = z := (Prod.mk.inj hEq).2
          subst hα
          exact ⟨β, hβ, Relation.ReflTransGen.tail hWalk_ua (Or.inl hEdge)⟩
        · rw [← hDir_map] at hRev
          rcases List.mem_map.mp hRev with ⟨⟨α, β⟩, hEdge, hEq⟩
          have hα : pos_V α = z := (Prod.mk.inj hEq).1
          have hβ : β = a := hInj_pos (Prod.mk.inj hEq).2
          subst hβ
          exact ⟨α, hα, Relation.ReflTransGen.tail hWalk_ua (Or.inr hEdge)⟩
    intro u v
    obtain ⟨b, hb_eq, hb_walk⟩ :=
      hPullWalk u (pos_V v) (hConn3D (pos_V u) (hPos_mem_V u) (pos_V v) (hPos_mem_V v))
    exact (hInj_pos hb_eq) ▸ hb_walk

  
  
  
  let m_bot' : Fin αs.length → ℤ :=
    fun j => m_bot ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hLen_α⟩
  let m_top' : Fin αs.length → ℤ :=
    fun j => m_top ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hLen_α⟩

  have hLen_cbot : c_bot.length = C_bot.length := by
    simpa using congrArg List.length hMap_bot
  have hLen_ctop : c_top.length = C_top.length := by
    simpa using congrArg List.length hMap_top
  have hCbot_nodup : c_bot.Nodup :=
    List.Nodup.of_map pos_V (hMap_bot.symm ▸ hBdryDecomp.2.2.1)
  have hCtop_nodup : c_top.Nodup :=
    List.Nodup.of_map pos_V (hMap_top.symm ▸ hBdryDecomp.2.2.2.1)
  have hCbot_ctop_disj : ∀ x ∈ c_bot, x ∉ c_top := by
    intro x hx_bot hx_top
    exact hBdryDecomp.2.2.2.2.1 (pos_V x)
      (hMap_bot ▸ List.mem_map_of_mem hx_bot)
      (hMap_top ▸ List.mem_map_of_mem hx_top)
  have hBdry_perm : (combBdryEdges tris_K).Perm (cycEdgeList c_bot ++ cycEdgeList c_top) := by
    apply (List.map_perm_map_iff hInj_edge).mp
    rw [hBdry_map, List.map_append,
      hCycEdge_map c_bot C_bot hMap_bot, hCycEdge_map c_top C_top hMap_top]
    exact hBdryDecomp.2.2.2.2.2

  have hGet_αs : ∀ (j : ℕ) (hj1 : j < αs.length) (hj2 : j < γs.length),
      (αs[j]'hj1).map pos_V = γs[j]'hj2 := by
    have hAux : ∀ (As : List (List (Fin n_V))) (Gs : List (List R3)),
        As.map (List.map pos_V) = Gs →
        ∀ (j : ℕ) (hj1 : j < As.length) (hj2 : j < Gs.length),
          (As[j]'hj1).map pos_V = Gs[j]'hj2 := by
      rintro As _ rfl j hj1 hj2
      simp
    exact hAux αs γs hMap_αs

  have hGet_elem_map : ∀ {A : List (Fin n_V)} {G : List R3},
      A.map pos_V = G →
      ∀ (r : ℕ) (hrA : r < A.length) (hrG : r < G.length),
        pos_V (A[r]'hrA) = G[r]'hrG := by
    rintro A _ rfl r hrA hrG
    simp

  have hArcProps : ∀ j : Fin αs.length,
      let α := αs[j.val]'j.isLt
      2 ≤ α.length ∧
      α.Nodup ∧
      (∀ i : Fin (α.length - 1),
        let a := α[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))
        let b := α[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)
        (a, b) ∈ combDirEdges tris_K ∧ (b, a) ∈ combDirEdges tris_K) ∧
      (∀ k₁ k₂ : Fin α.length, k₁.val + 2 ≤ k₂.val →
        (α[k₁.val]'k₁.isLt, α[k₂.val]'k₂.isLt) ∉ combDirEdges tris_K ∧
        (α[k₂.val]'k₂.isLt, α[k₁.val]'k₁.isLt) ∉ combDirEdges tris_K) ∧
      (∀ k : Fin α.length, 0 < k.val → k.val + 1 < α.length →
        α[k.val]'k.isLt ∉ c_bot ∧ α[k.val]'k.isLt ∉ c_top) := by
    intro j
    dsimp only
    let j_γ : Fin γs.length := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hLen_α⟩
    have hMap_j : (αs[j.val]'j.isLt).map pos_V = γs[j_γ.val]'j_γ.isLt :=
      hGet_αs j.val j.isLt j_γ.isLt
    have hLen_j : (αs[j.val]'j.isLt).length = (γs[j_γ.val]'j_γ.isLt).length := by
      simpa using congrArg List.length hMap_j
    have hArc_j := hArcs3D j_γ
    have hγ2 : 2 ≤ (γs[j_γ.val]'j_γ.isLt).length := hArc_j.1
    refine ⟨by omega, List.Nodup.of_map pos_V (hMap_j.symm ▸ hArc_j.2.1), ?_, ?_, ?_⟩
    · intro i
      have hi_lt : i.val < (αs[j.val]'j.isLt).length - 1 := i.isLt
      let i_γ : Fin ((γs[j_γ.val]'j_γ.isLt).length - 1) := ⟨i.val, by omega⟩
      have ha := hGet_elem_map hMap_j i.val
        (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))
        (Nat.lt_of_lt_of_le i_γ.isLt (Nat.sub_le _ _))
      have hb := hGet_elem_map hMap_j (i.val + 1)
        (Nat.add_lt_of_lt_sub i.isLt)
        (Nat.add_lt_of_lt_sub i_γ.isLt)
      rcases hArc_j.2.2.2.1 i_γ with ⟨h3d_ab, h3d_ba⟩
      exact ⟨(hMem_dir _ _).mpr (by rwa [ha, hb]),
             (hMem_dir _ _).mpr (by rwa [ha, hb])⟩
    · intro k₁ k₂ hk12
      have hk1_lt : k₁.val < (αs[j.val]'j.isLt).length := k₁.isLt
      have hk2_lt : k₂.val < (αs[j.val]'j.isLt).length := k₂.isLt
      let k₁' : Fin (γs[j_γ.val]'j_γ.isLt).length := ⟨k₁.val, by omega⟩
      let k₂' : Fin (γs[j_γ.val]'j_γ.isLt).length := ⟨k₂.val, by omega⟩
      have hk1_eq := hGet_elem_map hMap_j k₁.val k₁.isLt k₁'.isLt
      have hk2_eq := hGet_elem_map hMap_j k₂.val k₂.isLt k₂'.isLt
      rcases hArc_j.2.2.2.2.1 k₁' k₂' hk12 with ⟨hNot1, hNot2⟩
      exact ⟨fun h => hNot1 (by rw [← hk1_eq, ← hk2_eq]; exact (hMem_dir _ _).mp h),
             fun h => hNot2 (by rw [← hk1_eq, ← hk2_eq]; exact (hMem_dir _ _).mp h)⟩
    · intro k hk0 hk1
      have hk_lt : k.val < (αs[j.val]'j.isLt).length := k.isLt
      let k' : Fin (γs[j_γ.val]'j_γ.isLt).length := ⟨k.val, by omega⟩
      have hk_eq := hGet_elem_map hMap_j k.val k.isLt k'.isLt
      have hNotBdry : pos_V ((αs[j.val]'j.isLt)[k.val]'k.isLt) ∉ annBdryCarrier K := by
        rw [hk_eq]
        exact hArc_j.2.2.2.2.2.2.2 k' hk0 (by dsimp only [k']; omega)
      refine ⟨?_, ?_⟩
      · intro hInBot
        have hxBot : pos_V ((αs[j.val]'j.isLt)[k.val]'k.isLt) ∈ C_bot :=
          hMap_bot ▸ List.mem_map_of_mem hInBot
        rcases hCbot_mem_bdry _ hxBot with ⟨e, he_bdry, he1⟩
        exact hNotBdry ⟨e, he_bdry, he1 ▸ left_mem_segment ℝ e.1 e.2⟩
      · intro hInTop
        have hxTop : pos_V ((αs[j.val]'j.isLt)[k.val]'k.isLt) ∈ C_top :=
          hMap_top ▸ List.mem_map_of_mem hInTop
        rcases hCtop_mem_bdry _ hxTop with ⟨e, he_bdry, he1⟩
        exact hNotBdry ⟨e, he_bdry, he1 ▸ left_mem_segment ℝ e.1 e.2⟩

  have hMem_polyChain3D : ∀ (L : List R3), 2 ≤ L.length → ∀ x ∈ L, x ∈ polyChain3D L := by
    intro L hL2 x hx
    rcases List.mem_iff_getElem.mp hx with ⟨r, hr, rfl⟩
    by_cases hr_lt : r < L.length - 1
    · exact ⟨⟨r, hr_lt⟩, left_mem_segment ℝ _ _⟩
    · let idx : Fin (L.length - 1) := ⟨L.length - 2, by omega⟩
      have hEqElem : L[idx.val + 1]'(Nat.add_lt_of_lt_sub idx.isLt) = L[r]'hr := by
        congr 1; dsimp only [idx]; omega
      refine ⟨idx, ?_⟩
      rw [hEqElem]
      exact right_mem_segment ℝ _ _

  have hArcDisj : ∀ i j : Fin αs.length, i ≠ j →
      ∀ u ∈ αs[i.val]'i.isLt, u ∉ αs[j.val]'j.isLt := by
    intro i j hij u hui huj
    let i_γ : Fin γs.length := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hLen_α⟩
    let j_γ : Fin γs.length := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hLen_α⟩
    have hij_γ : i_γ ≠ j_γ := by
      intro h
      have hv : i_γ.val = j_γ.val := congrArg Fin.val h
      exact hij (Fin.ext hv)
    have hui_γ : pos_V u ∈ γs[i_γ.val]'i_γ.isLt :=
      (hGet_αs i.val i.isLt i_γ.isLt) ▸ List.mem_map_of_mem hui
    have huj_γ : pos_V u ∈ γs[j_γ.val]'j_γ.isLt :=
      (hGet_αs j.val j.isLt j_γ.isLt) ▸ List.mem_map_of_mem huj
    exact Set.disjoint_left.mp (hDisj3D i_γ j_γ hij_γ)
      (hMem_polyChain3D _ (hArcs3D i_γ).1 _ hui_γ)
      (hMem_polyChain3D _ (hArcs3D j_γ).1 _ huj_γ)

  have hMono_bot' : StrictMono m_bot' :=
    fun a b hab => hMono_bot (show (⟨a.val, _⟩ : Fin γs.length) < ⟨b.val, _⟩ from hab)
  have hMono_top' : StrictMono m_top' :=
    fun a b hab => hMono_top (show (⟨a.val, _⟩ : Fin γs.length) < ⟨b.val, _⟩ from hab)
  have hWrap_bot' : ∀ (h0 : 0 < αs.length) (hL : αs.length - 1 < αs.length),
      m_bot' ⟨αs.length - 1, hL⟩ < m_bot' ⟨0, h0⟩ + (c_bot.length : ℤ) := by
    intro h0 hL
    dsimp only [m_bot']
    rw [hLen_cbot]
    have h0' : 0 < γs.length := by omega
    have hL' : γs.length - 1 < γs.length := by omega
    have hEqIdx : (⟨αs.length - 1, Nat.lt_of_lt_of_eq hL hLen_α⟩ : Fin γs.length) =
        ⟨γs.length - 1, hL'⟩ := by ext; dsimp; omega
    rw [hEqIdx]
    exact hWrap_bot h0' hL'
  have hWrap_top' : ∀ (h0 : 0 < αs.length) (hL : αs.length - 1 < αs.length),
      m_top' ⟨αs.length - 1, hL⟩ < m_top' ⟨0, h0⟩ + (c_top.length : ℤ) := by
    intro h0 hL
    dsimp only [m_top']
    rw [hLen_ctop]
    have h0' : 0 < γs.length := by omega
    have hL' : γs.length - 1 < γs.length := by omega
    have hEqIdx : (⟨αs.length - 1, Nat.lt_of_lt_of_eq hL hLen_α⟩ : Fin γs.length) =
        ⟨γs.length - 1, hL'⟩ := by ext; dsimp; omega
    rw [hEqIdx]
    exact hWrap_top h0' hL'

  have hCycGet_map : ∀ (L : List (Fin n_V)) (M : List R3)
      (hL : 0 < L.length) (hM : 0 < M.length),
      L.map pos_V = M → ∀ m : ℤ, pos_V (cycGet L hL m) = cycGet M hM m := by
    rintro L _ hL hM rfl m
    simp [cycGet]
  have hEnd_bot' : ∀ j : Fin αs.length, ∀ h0 : 0 < (αs[j.val]'j.isLt).length,
      (αs[j.val]'j.isLt)[0]'h0 = cycGet c_bot hBot (m_bot' j) := by
    intro j h0
    apply hInj_pos
    let j_γ : Fin γs.length := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hLen_α⟩
    have hMap_j : (αs[j.val]'j.isLt).map pos_V = γs[j_γ.val]'j_γ.isLt :=
      hGet_αs j.val j.isLt j_γ.isLt
    have hLen_eq : (αs[j.val]'j.isLt).length = (γs[j_γ.val]'j_γ.isLt).length := by
      simpa using congrArg List.length hMap_j
    have h0_γ : 0 < (γs[j_γ.val]'j_γ.isLt).length := by omega
    rw [hGet_elem_map hMap_j 0 h0 h0_γ, hEnd_bot j_γ h0_γ,
      hCycGet_map c_bot C_bot hBot hPos_bot hMap_bot (m_bot' j)]
  have hEnd_top' : ∀ j : Fin αs.length,
      ∀ hL : (αs[j.val]'j.isLt).length - 1 < (αs[j.val]'j.isLt).length,
      (αs[j.val]'j.isLt)[(αs[j.val]'j.isLt).length - 1]'hL =
        cycGet c_top.reverse (Nat.lt_of_lt_of_eq hTop c_top.length_reverse.symm) (m_top' j) := by
    intro j hL
    apply hInj_pos
    let j_γ : Fin γs.length := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hLen_α⟩
    have hMap_j : (αs[j.val]'j.isLt).map pos_V = γs[j_γ.val]'j_γ.isLt :=
      hGet_αs j.val j.isLt j_γ.isLt
    have hLen_eq : (αs[j.val]'j.isLt).length = (γs[j_γ.val]'j_γ.isLt).length := by
      simpa using congrArg List.length hMap_j
    have hL_γ : (γs[j_γ.val]'j_γ.isLt).length - 1 < (γs[j_γ.val]'j_γ.isLt).length := by
      omega
    have hLhs : pos_V ((αs[j.val]'j.isLt)[(αs[j.val]'j.isLt).length - 1]'hL) =
        (γs[j_γ.val]'j_γ.isLt)[(γs[j_γ.val]'j_γ.isLt).length - 1]'hL_γ := by
      have h := hGet_elem_map hMap_j ((αs[j.val]'j.isLt).length - 1) hL (by omega)
      simpa [hLen_eq] using h
    have hMap_top_rev : c_top.reverse.map pos_V = C_top.reverse := by
      rw [List.map_reverse, hMap_top]
    rw [hLhs, hEnd_top j_γ hL_γ,
      hCycGet_map c_top.reverse C_top.reverse
        (Nat.lt_of_lt_of_eq hTop c_top.length_reverse.symm)
        (Nat.lt_of_lt_of_eq hPos_top C_top.length_reverse.symm)
        hMap_top_rev (m_top' j)]

  have hComb : IsMultiArcCombInput n_V tris_K c_bot c_top hBot hTop αs m_bot' m_top' :=
    ⟨hn_pos, hTris_ne, hTris_nodup, hFinset_nodup, hTri_card3, hDir_nodup,
     fun v => ⟨hVertCov v, hCombFans v⟩,
     by linarith [hBdryDecomp.1], by linarith [hBdryDecomp.2.1],
     hCbot_nodup, hCtop_nodup, hCbot_ctop_disj, hBdry_perm,
     by omega, hArcProps, hArcDisj,
     hMono_bot', hWrap_bot', hMono_top', hWrap_top', hEnd_bot', hEnd_top'⟩

  
  
  
  let geom : (Fin n_V → ℝ) → R3 := fun w => ∑ v : Fin n_V, w v • pos_V v

  have hSimplex_mono : ∀ {s₁ s₂ : Finset (Fin n_V)},
      s₁ ⊆ s₂ → simplexCarrier n_V s₁ ⊆ simplexCarrier n_V s₂ := by
    intro s₁ s₂ hsub w ⟨hw0, hw1, hws⟩
    exact ⟨hw0, hw1, fun i hi => hws i (fun hi1 => hi (hsub hi1))⟩

  have hSimplexHull : ∀ s : Finset (Fin n_V),
      geom '' simplexCarrier n_V s = convexHull ℝ (pos_V '' (s : Set (Fin n_V))) := by
    intro s
    apply Set.Subset.antisymm
    · rintro y ⟨w, ⟨hw0, hw1, hws⟩, rfl⟩
      have hw_sum_s : ∑ i ∈ s, w i = 1 := by
        rw [← hw1]
        exact Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hws i hi)
      have hgeom_s : geom w = ∑ i ∈ s, w i • pos_V i := by
        dsimp only [geom]
        symm
        refine Finset.sum_subset (Finset.subset_univ s) ?_
        intro i _ hi
        rw [hws i hi, zero_smul]
      rw [hgeom_s]
      refine (convex_convexHull ℝ (pos_V '' (s : Set (Fin n_V)))).sum_mem
        (fun i _ => hw0 i) hw_sum_s ?_
      intro i hi
      exact subset_convexHull ℝ (pos_V '' (s : Set (Fin n_V))) ⟨i, hi, rfl⟩
    · refine convexHull_min ?_ ?_
      · rintro y ⟨i₀, hi₀, rfl⟩
        let w₀ : Fin n_V → ℝ := fun i => if i = i₀ then 1 else 0
        refine ⟨w₀, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro i
          dsimp only [w₀]
          split_ifs <;> norm_num
        · dsimp only [w₀]
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro b _ hb; simp [hb]
          · intro hAbs; exact False.elim (hAbs (Finset.mem_univ i₀))
        · intro i hi
          dsimp only [w₀]
          have hne : i ≠ i₀ := fun h => hi (h ▸ hi₀)
          simp [hne]
        · dsimp only [geom, w₀]
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro b _ hb; simp [hb]
          · intro hAbs; exact False.elim (hAbs (Finset.mem_univ i₀))
      · rintro x₁ ⟨w₁, ⟨hw₁0, hw₁1, hw₁s⟩, rfl⟩ x₂ ⟨w₂, ⟨hw₂0, hw₂1, hw₂s⟩, rfl⟩ a b ha hb hab
        let w : Fin n_V → ℝ := fun i => a * w₁ i + b * w₂ i
        refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro i
          exact add_nonneg (mul_nonneg ha (hw₁0 i)) (mul_nonneg hb (hw₂0 i))
        · dsimp only [w]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw₁1, hw₂1]
          linarith
        · intro i hi
          dsimp only [w]
          rw [hw₁s i hi, hw₂s i hi]
          ring
        · dsimp only [geom, w]
          simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

  have hTriVertSet_eq : ∀ τ : CombTri n_V,
      pos_V '' (combTriFinset τ : Set (Fin n_V)) =
        ({pos_V τ.1, pos_V τ.2.1, pos_V τ.2.2} : Set R3) := by
    intro τ
    ext y
    simp [combTriFinset]

  have hCarrier_eq : geom '' surf2Carrier n_V (tris_K.map combTriFinset) = annSurfCarrier K := by
    ext y
    constructor
    · rintro ⟨w, ⟨f, hf, hw⟩, rfl⟩
      rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
      have hy_hull : geom w ∈ annTriSet (pos_V τ.1, pos_V τ.2.1, pos_V τ.2.2) := by
        unfold annTriSet
        rw [← hTriVertSet_eq τ, ← hSimplexHull (combTriFinset τ)]
        exact ⟨w, hw, rfl⟩
      refine ⟨(pos_V τ.1, pos_V τ.2.1, pos_V τ.2.2), ?_, hy_hull⟩
      rw [← hTris_map]
      exact List.mem_map.mpr ⟨τ, hτ, rfl⟩
    · rintro ⟨t, ht, hy_t⟩
      rw [← hTris_map] at ht
      rcases List.mem_map.mp ht with ⟨τ, hτ, rfl⟩
      have hy_img : y ∈ geom '' simplexCarrier n_V (combTriFinset τ) := by
        rw [hSimplexHull (combTriFinset τ), hTriVertSet_eq τ]
        exact hy_t
      rcases hy_img with ⟨w, hw, rfl⟩
      exact ⟨w, ⟨combTriFinset τ, List.mem_map.mpr ⟨τ, hτ, rfl⟩, hw⟩, rfl⟩

  have hInj_single : ∀ τ ∈ tris_K,
      Set.InjOn geom (simplexCarrier n_V (combTriFinset τ)) := by
    rintro ⟨i₀, i₁, i₂⟩ hτ u ⟨_, hu1, hus⟩ v ⟨_, hv1, hvs⟩ hEq
    rcases hTri_distinct (i₀, i₁, i₂) hτ with ⟨h01, h12, h20⟩
    dsimp only at h01 h12 h20
    have ht_mem : (pos_V i₀, pos_V i₁, pos_V i₂) ∈ K := by
      rw [← hTris_map]
      exact List.mem_map.mpr ⟨(i₀, i₁, i₂), hτ, rfl⟩
    have hNotCol : ¬ Collinear ℝ ({pos_V i₀, pos_V i₁, pos_V i₂} : Set R3) :=
      hOri.2.2.1 (pos_V i₀, pos_V i₁, pos_V i₂) ht_mem
    have hAff : AffineIndependent ℝ ![pos_V i₀, pos_V i₁, pos_V i₂] :=
      affineIndependent_iff_not_collinear_set.mpr hNotCol
    have hNot0 : i₀ ∉ ({i₁, i₂} : Finset (Fin n_V)) := by simp [h01, h20.symm]
    have hNot1 : i₁ ∉ ({i₂} : Finset (Fin n_V)) := by simp [h12]
    have hSum_u : u i₀ + u i₁ + u i₂ = 1 := by
      have hSub : ∑ i ∈ combTriFinset (i₀, i₁, i₂), u i = 1 := by
        rw [← hu1]
        exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hus i hi)
      dsimp only [combTriFinset] at hSub
      rw [Finset.sum_insert hNot0, Finset.sum_insert hNot1, Finset.sum_singleton] at hSub
      linarith
    have hSum_v : v i₀ + v i₁ + v i₂ = 1 := by
      have hSub : ∑ i ∈ combTriFinset (i₀, i₁, i₂), v i = 1 := by
        rw [← hv1]
        exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hvs i hi)
      dsimp only [combTriFinset] at hSub
      rw [Finset.sum_insert hNot0, Finset.sum_insert hNot1, Finset.sum_singleton] at hSub
      linarith
    have hGeom_u : geom u = u i₀ • pos_V i₀ + u i₁ • pos_V i₁ + u i₂ • pos_V i₂ := by
      have hSub : geom u = ∑ i ∈ combTriFinset (i₀, i₁, i₂), u i • pos_V i := by
        dsimp only [geom]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro i _ hi
        rw [hus i hi, zero_smul]
      dsimp only [combTriFinset] at hSub
      rw [Finset.sum_insert hNot0, Finset.sum_insert hNot1, Finset.sum_singleton] at hSub
      rw [hSub, add_assoc]
    have hGeom_v : geom v = v i₀ • pos_V i₀ + v i₁ • pos_V i₁ + v i₂ • pos_V i₂ := by
      have hSub : geom v = ∑ i ∈ combTriFinset (i₀, i₁, i₂), v i • pos_V i := by
        dsimp only [geom]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro i _ hi
        rw [hvs i hi, zero_smul]
      dsimp only [combTriFinset] at hSub
      rw [Finset.sum_insert hNot0, Finset.sum_insert hNot1, Finset.sum_singleton] at hSub
      rw [hSub, add_assoc]
    let δ : Fin 3 → ℝ := ![u i₀ - v i₀, u i₁ - v i₁, u i₂ - v i₂]
    have hδ_sum : ∑ k : Fin 3, δ k = 0 := by
      rw [Fin.sum_univ_three]
      change (u i₀ - v i₀) + (u i₁ - v i₁) + (u i₂ - v i₂) = 0
      linarith
    have hδ_vec : ∑ k : Fin 3, δ k • (![pos_V i₀, pos_V i₁, pos_V i₂] k) = 0 := by
      rw [Fin.sum_univ_three]
      change (u i₀ - v i₀) • pos_V i₀ + (u i₁ - v i₁) • pos_V i₁ +
          (u i₂ - v i₂) • pos_V i₂ = 0
      have hEq3 : u i₀ • pos_V i₀ + u i₁ • pos_V i₁ + u i₂ • pos_V i₂ =
          v i₀ • pos_V i₀ + v i₁ • pos_V i₁ + v i₂ • pos_V i₂ := by
        rw [← hGeom_u, ← hGeom_v, hEq]
      simp only [sub_smul]
      calc (u i₀ • pos_V i₀ - v i₀ • pos_V i₀) + (u i₁ • pos_V i₁ - v i₁ • pos_V i₁) +
             (u i₂ • pos_V i₂ - v i₂ • pos_V i₂)
          = (u i₀ • pos_V i₀ + u i₁ • pos_V i₁ + u i₂ • pos_V i₂) -
            (v i₀ • pos_V i₀ + v i₁ • pos_V i₁ + v i₂ • pos_V i₂) := by abel
        _ = 0 := sub_eq_zero.mpr hEq3
    have hδ0 : ∀ k ∈ (Finset.univ : Finset (Fin 3)), δ k = 0 :=
      affineIndependent_iff.mp hAff Finset.univ δ hδ_sum hδ_vec
    have hEq0 : u i₀ = v i₀ := sub_eq_zero.mp (hδ0 0 (Finset.mem_univ _))
    have hEq1 : u i₁ = v i₁ := sub_eq_zero.mp (hδ0 1 (Finset.mem_univ _))
    have hEq2 : u i₂ = v i₂ := sub_eq_zero.mp (hδ0 2 (Finset.mem_univ _))
    funext i
    by_cases hi : i ∈ combTriFinset (i₀, i₁, i₂)
    · simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact hEq0
      · exact hEq1
      · exact hEq2
    · rw [hus i hi, hvs i hi]

  have hInter_tri : ∀ f₁ ∈ tris_K.map combTriFinset, ∀ f₂ ∈ tris_K.map combTriFinset,
      (geom '' simplexCarrier n_V f₁) ∩ (geom '' simplexCarrier n_V f₂) =
        geom '' simplexCarrier n_V (f₁ ∩ f₂) := by
    intro f₁ hf₁ f₂ hf₂
    rcases List.mem_map.mp hf₁ with ⟨τ₁, hτ₁, rfl⟩
    rcases List.mem_map.mp hf₂ with ⟨τ₂, hτ₂, rfl⟩
    let t₁ : AnnTri3 := (pos_V τ₁.1, pos_V τ₁.2.1, pos_V τ₁.2.2)
    let t₂ : AnnTri3 := (pos_V τ₂.1, pos_V τ₂.2.1, pos_V τ₂.2.2)
    have ht₁ : t₁ ∈ K := by
      rw [← hTris_map]
      exact List.mem_map.mpr ⟨τ₁, hτ₁, rfl⟩
    have ht₂ : t₂ ∈ K := by
      rw [← hTris_map]
      exact List.mem_map.mpr ⟨τ₂, hτ₂, rfl⟩
    rw [hSimplexHull (combTriFinset τ₁), hSimplexHull (combTriFinset τ₂),
      hTriVertSet_eq τ₁, hTriVertSet_eq τ₂]
    change annTriSet t₁ ∩ annTriSet t₂ = _
    rw [hOri.2.2.2.1 t₁ ht₁ t₂ ht₂]
    dsimp only [t₁, t₂]
    rw [← hTriVertSet_eq τ₁, ← hTriVertSet_eq τ₂, ← Set.image_inter hInj_pos,
      ← Finset.coe_inter, ← hSimplexHull (combTriFinset τ₁ ∩ combTriFinset τ₂)]

  have hInj_geom : Set.InjOn geom (surf2Carrier n_V (tris_K.map combTriFinset)) := by
    rintro w₁ ⟨f₁, hf₁, hw₁⟩ w₂ ⟨f₂, hf₂, hw₂⟩ hEq
    have hy_inter : geom w₁ ∈ geom '' simplexCarrier n_V (f₁ ∩ f₂) := by
      rw [← hInter_tri f₁ hf₁ f₂ hf₂]
      exact ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hEq.symm⟩⟩
    rcases hy_inter with ⟨w₀, hw₀, hw₀_eq⟩
    rcases List.mem_map.mp hf₁ with ⟨τ₁, hτ₁, rfl⟩
    rcases List.mem_map.mp hf₂ with ⟨τ₂, hτ₂, rfl⟩
    have hw₁_eq : w₁ = w₀ :=
      hInj_single τ₁ hτ₁ hw₁ (hSimplex_mono Finset.inter_subset_left hw₀) hw₀_eq.symm
    have hw₂_eq : w₀ = w₂ :=
      hInj_single τ₂ hτ₂ (hSimplex_mono Finset.inter_subset_right hw₀) hw₂ (hw₀_eq.trans hEq)
    exact hw₁_eq.trans hw₂_eq

  have hInter_seg : ∀ f ∈ tris_K.map combTriFinset, ∀ e ∈ combDirEdges tris_K,
      (geom '' simplexCarrier n_V f) ∩ segment ℝ (pos_V e.1) (pos_V e.2) =
        geom '' simplexCarrier n_V (f ∩ {e.1, e.2}) := by
    intro f hf e he
    have hPair_eq : geom '' simplexCarrier n_V {e.1, e.2} =
        segment ℝ (pos_V e.1) (pos_V e.2) := by
      rw [hSimplexHull {e.1, e.2}]
      simp [Set.image_insert_eq, convexHull_pair]
    apply Set.Subset.antisymm
    · rintro y ⟨hy_f, hy_seg⟩
      rw [← hPair_eq] at hy_seg
      rcases hy_seg with ⟨w₂, hw₂, rfl⟩
      rcases List.mem_flatMap.mp he with ⟨τ₂, hτ₂, he_τ₂⟩
      let f₂ : Finset (Fin n_V) := combTriFinset τ₂
      have hf₂ : f₂ ∈ tris_K.map combTriFinset := List.mem_map.mpr ⟨τ₂, hτ₂, rfl⟩
      have hSub_e : ({e.1, e.2} : Finset (Fin n_V)) ⊆ f₂ := by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_τ₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        dsimp only [f₂, combTriFinset]
        rcases he_τ₂ with rfl | rfl | rfl <;> rcases hz with rfl | rfl <;> simp
      have hw₂_f₂ : w₂ ∈ simplexCarrier n_V f₂ := hSimplex_mono hSub_e hw₂
      have hy_inter : geom w₂ ∈ geom '' simplexCarrier n_V (f ∩ f₂) := by
        rw [← hInter_tri f hf f₂ hf₂]
        exact ⟨hy_f, ⟨w₂, hw₂_f₂, rfl⟩⟩
      rcases hy_inter with ⟨w₁, hw₁, hw₁_eq⟩
      have hw₁_f₂ : w₁ ∈ simplexCarrier n_V f₂ :=
        hSimplex_mono Finset.inter_subset_right hw₁
      have hw_eq : w₁ = w₂ := hInj_single τ₂ hτ₂ hw₁_f₂ hw₂_f₂ hw₁_eq
      refine ⟨w₁, ⟨hw₁.1, hw₁.2.1, ?_⟩, hw₁_eq⟩
      intro i hi
      by_cases hi_f : i ∈ f
      · have hi_not_pair : i ∉ ({e.1, e.2} : Finset (Fin n_V)) :=
          fun hp => hi (Finset.mem_inter.mpr ⟨hi_f, hp⟩)
        rw [hw_eq]
        exact hw₂.2.2 i hi_not_pair
      · exact hw₁.2.2 i (fun hif => hi_f (Finset.mem_inter.mp hif).1)
    · rintro y ⟨w, hw, rfl⟩
      refine ⟨⟨w, hSimplex_mono Finset.inter_subset_left hw, rfl⟩, ?_⟩
      rw [← hPair_eq]
      exact ⟨w, hSimplex_mono Finset.inter_subset_right hw, rfl⟩

  exact ⟨n_V, pos_V, tris_K, c_bot, c_top, hBot, hTop, αs, hLen_α,
    hInj_pos, hMap_bot, hMap_top, hMap_αs, hChi_eq, hConn_K, hComb,
    hSimplexHull, hCarrier_eq, hInj_geom, hBdry_sub, hInter_tri, hInter_seg⟩


theorem multi_arc_fan_sector_split_and_twin_edges (n_V : ℕ) (tris_K : List (CombTri n_V))
    (c_bot c_top : List (Fin n_V)) (hBot : 0 < c_bot.length) (hTop : 0 < c_top.length)
    (αs : List (List (Fin n_V))) (m_bot m_top : Fin αs.length → ℤ)
    (hComb : IsMultiArcCombInput n_V tris_K c_bot c_top hBot hTop αs m_bot m_top) :
    ∃ (fan_R fan_L : Fin αs.length → ℕ → List (Fin n_V)),
      let n_slit : ℕ := n_V + (msSlitVerts αs).length
      let F_slit : List (Finset (Fin n_slit)) := msSlitFinsetTris tris_K αs fan_L
      let π : Fin n_slit → Fin n_V := msPi αs
      let cyc_slit : Fin αs.length → List (Fin n_slit) :=
        msStripCycSlit c_bot c_top hBot hTop αs m_bot m_top
      IsMultiArcFanSplit n_V tris_K c_bot c_top hBot hTop αs m_bot m_top fan_R fan_L ∧
      (∀ i : Fin αs.length,
        4 ≤ (msBaseStripCyc c_bot c_top hBot hTop αs m_bot m_top i).length ∧
        (msBaseStripCyc c_bot c_top hBot hTop αs m_bot m_top i).Nodup ∧
        (cyc_slit i).map π = msBaseStripCyc c_bot c_top hBot hTop αs m_bot m_top i ∧
        (cyc_slit i).Nodup) ∧
      (∀ (u : Fin n_slit) (j : Fin αs.length),
        π u ∈ αs[j.val]'j.isLt →
        (u ∈ cyc_slit j ∨
          u ∈ cyc_slit ⟨(j.val + αs.length - 1) % αs.length,
            Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩)) ∧
      (∀ (u₁ u₂ : Fin n_slit), u₁ ≠ u₂ → π u₁ = π u₂ →
        ∃ j : Fin αs.length,
          let j_prev : Fin αs.length :=
            ⟨(j.val + αs.length - 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
          π u₁ ∈ αs[j.val]'j.isLt ∧
          ((u₁ ∈ cyc_slit j ∧ u₂ ∈ cyc_slit j_prev) ∨
           (u₂ ∈ cyc_slit j ∧ u₁ ∈ cyc_slit j_prev))) ∧
      (∀ u : Fin n_slit, (π u ∈ c_bot ∨ π u ∈ c_top) →
        ∃ i : Fin αs.length, u ∈ cyc_slit i) ∧
      (∀ f₁ ∈ F_slit, ∀ f₂ ∈ F_slit,
        (f₁.image π ∩ f₂.image π).card = 2 →
        (f₁ ∩ f₂).card < 2 →
        ∃ (j : Fin αs.length) (k : Fin ((αs[j.val]'j.isLt).length - 1)),
          f₁.image π ∩ f₂.image π =
            {(αs[j.val]'j.isLt)[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
             (αs[j.val]'j.isLt)[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)}) :=
by
  
  have h_get_eq : ∀ {α : Type} {L : List α} {i j : ℕ} {hi : i < L.length} {hj : j < L.length},
      i = j → L[i]'hi = L[j]'hj := by
    rintro _ _ _ _ _ _ rfl; rfl
  
  have h_coe_map : ∀ {β : Type} (l : List ℕ) (f : ℤ → β),
      ((l : List ℤ)).map f = l.map (fun r : ℕ => f (r : ℤ)) := by
    intro β l f
    induction l with
    | nil => simp
    | cons hd tl ih => simp at ih ⊢; exact ih
  
  have h_prev_nxt : ∀ {N j : ℕ}, 2 ≤ N → j < N → ((j + N - 1) % N + 1) % N = j := by
    intro N j hN2 hj
    by_cases hj0 : j = 0
    · have hip : (j + N - 1) % N = N - 1 := by
        rw [hj0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hip, show N - 1 + 1 = N from by omega, Nat.mod_self, hj0]
    · have hip : (j + N - 1) % N = j - 1 := by
        rw [show j + N - 1 = (j - 1) + N from by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hip, show j - 1 + 1 = j from by omega]
      exact Nat.mod_eq_of_lt hj
  
  have h_lin_split : ∀ (us : List (Fin n_V)) (v : Fin n_V) (p : ℕ)
      (_hnd : us.Nodup) (_hv : v ∉ us) (hp0 : 0 < p) (hp1 : p + 1 < us.length),
      let A := us.take (p + 1)
      let B := us.drop p
      ∃ (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length),
        A.Nodup ∧ v ∉ A ∧ B.Nodup ∧ v ∉ B ∧
        combLinFanArrows A ++ combLinFanArrows B = combLinFanArrows us ∧
        A[0]'(Nat.lt_of_lt_of_le (by omega) hA2) = us[0]'(by omega) ∧
        A[A.length - 1]'(by omega) = us[p]'(by omega) ∧
        B[0]'(Nat.lt_of_lt_of_le (by omega) hB2) = us[p]'(by omega) ∧
        B[B.length - 1]'(by omega) = us[us.length - 1]'(by omega) ∧
        (∀ u : Fin n_V, u ∈ A → u ∈ B → u = us[p]'(by omega)) := by
    intro us v p hnd hv hp0 hp1 A B
    have hA_len : A.length = p + 1 := by simp [A]; omega
    have hB_len : B.length = us.length - p := by simp [B]
    refine ⟨by omega, by omega, (List.take_sublist _ _).nodup hnd,
      fun hm => hv ((List.take_sublist _ _).subset hm),
      (List.drop_sublist _ _).nodup hnd,
      fun hm => hv ((List.drop_sublist _ _).subset hm), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply List.ext_getElem
      · simp [combLinFanArrows, hA_len, hB_len]; omega
      · intro i hi1 hi2
        have hlenA_arr : (combLinFanArrows A).length = p := by
          simp [combLinFanArrows, hA_len]
        have hi2' : i < us.length - 1 := by simpa [combLinFanArrows] using hi2
        rw [List.getElem_append]
        split_ifs with hlt
        · have hlt' : i < p := by omega
          simp only [combLinFanArrows, List.getElem_map, List.getElem_finRange]
          dsimp only [Fin.cast, A]
          simp only [List.getElem_take]
        · have hge' : p ≤ i := by omega
          simp only [hlenA_arr]
          simp only [combLinFanArrows, List.getElem_map, List.getElem_finRange]
          dsimp only [Fin.cast, B]
          simp only [List.getElem_drop]
          exact Prod.ext (h_get_eq (by omega)) (h_get_eq (by omega))
    · simp [A]
    · simp only [hA_len, Nat.add_sub_cancel, A, List.getElem_take]
    · simp [B]
    · simp only [hB_len, B, List.getElem_drop]
      exact h_get_eq (by omega)
    · intro u huA huB
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem huA
      obtain ⟨b, hb, heq⟩ := List.getElem_of_mem huB
      simp only [A, List.getElem_take] at heq ⊢
      simp only [B, List.getElem_drop] at heq
      have hidx : p + b = a := (hnd.getElem_inj_iff).mp heq
      have hap : a = p := by omega
      subst hap; rfl
  
  have h_cyc_rot : ∀ (us : List (Fin n_V)) (v : Fin n_V) (i₀ : ℕ)
      (_hnd : us.Nodup) (_hv : v ∉ us) (hlen : 3 ≤ us.length) (hi₀ : i₀ < us.length),
      let us' := us.drop i₀ ++ us.take i₀
      ∃ hlen' : us'.length = us.length,
        us'.Nodup ∧ v ∉ us' ∧
        us'[0]'(by omega) = us[i₀]'hi₀ ∧
        (cycEdgeList us').Perm (cycEdgeList us) := by
    intro us v i₀ hnd hv hlen hi₀ us'
    have hperm : us'.Perm us :=
      List.perm_append_comm.trans (by rw [List.take_append_drop])
    have hlen' : us'.length = us.length := hperm.length_eq
    have hget : ∀ r (hr : r < us.length),
        us'[r]'(by omega) = us[(r + i₀) % us.length]'(Nat.mod_lt _ (by omega)) := by
      intro r hr
      dsimp only [us']
      rw [List.getElem_append]
      split_ifs with hlt
      · rw [List.length_drop] at hlt
        rw [List.getElem_drop]
        exact h_get_eq (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      · rw [List.length_drop] at hlt
        rw [List.getElem_take]
        have hsum : r + i₀ = (r - (us.length - i₀)) + us.length := by omega
        have hmod : (r + i₀) % us.length = r - (us.length - i₀) := by
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact h_get_eq (by rw [List.length_drop]; exact hmod.symm)
    have hrot_eq : cycEdgeList us' =
        (cycEdgeList us).drop i₀ ++ (cycEdgeList us).take i₀ := by
      apply List.ext_getElem
      · simp [cycEdgeList, hlen']; omega
      · intro r hr1 hr2
        simp only [cycEdgeList, List.length_map, List.length_finRange, hlen'] at hr1
        have hget_rhs : ((cycEdgeList us).drop i₀ ++ (cycEdgeList us).take i₀)[r]'hr2 =
            (cycEdgeList us)[(r + i₀) % us.length]'(by simp [cycEdgeList]; exact Nat.mod_lt _ (by omega)) := by
          rw [List.getElem_append]
          split_ifs with hlt
          · simp only [cycEdgeList, List.length_drop, List.length_map, List.length_finRange] at hlt
            rw [List.getElem_drop]
            exact h_get_eq (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          · simp only [cycEdgeList, List.length_drop, List.length_map, List.length_finRange] at hlt
            rw [List.getElem_take]
            have hsum : r + i₀ = (r - (us.length - i₀)) + us.length := by omega
            have hmod : (r + i₀) % us.length = r - (us.length - i₀) := by
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            exact h_get_eq (by
              simp only [List.length_drop, cycEdgeList, List.length_map, List.length_finRange]
              exact hmod.symm)
        rw [hget_rhs]
        simp only [cycEdgeList, List.getElem_map, List.getElem_finRange]
        dsimp only [Fin.cast]
        refine Prod.ext (by rw [hget r hr1]) ?_
        have hr_nxt : (r + 1) % us'.length < us.length := by
          rw [hlen']; exact Nat.mod_lt _ (by omega)
        rw [hget ((r + 1) % us'.length) hr_nxt]
        have hmod2 : ((r + 1) % us'.length + i₀) % us.length =
            ((r + i₀) % us.length + 1) % us.length := by
          rw [hlen']
          calc ((r + 1) % us.length + i₀) % us.length
              = (r + 1 + i₀) % us.length := Nat.mod_add_mod _ _ _
            _ = (r + i₀ + 1) % us.length := by ring_nf
            _ = ((r + i₀) % us.length + 1) % us.length := (Nat.mod_add_mod _ _ _).symm
        exact h_get_eq hmod2
    refine ⟨hlen', hperm.nodup_iff.mpr hnd, fun hm => hv (hperm.mem_iff.mp hm), ?_, ?_⟩
    · rw [hget 0 (by omega)]
      exact h_get_eq (by simp [Nat.mod_eq_of_lt hi₀])
    · rw [hrot_eq]
      exact List.perm_append_comm.trans (by rw [List.take_append_drop])
  
  have h_cyc_split : ∀ (us' : List (Fin n_V)) (v : Fin n_V) (p : ℕ)
      (_hnd : us'.Nodup) (_hv : v ∉ us') (hlen : 3 ≤ us'.length) (hp0 : 0 < p) (hp1 : p < us'.length),
      let A := us'.take (p + 1)
      let B := us'.drop p ++ [us'[0]'(by omega)]
      ∃ (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length),
        A.Nodup ∧ v ∉ A ∧ B.Nodup ∧ v ∉ B ∧
        combLinFanArrows A ++ combLinFanArrows B = cycEdgeList us' ∧
        A[0]'(by omega) = us'[0]'(by omega) ∧
        A[A.length - 1]'(by omega) = us'[p]'hp1 ∧
        B[0]'(by omega) = us'[p]'hp1 ∧
        B[B.length - 1]'(by omega) = us'[0]'(by omega) ∧
        (∀ u : Fin n_V, u ∈ A → u ∈ B →
          u = us'[0]'(by omega) ∨ u = us'[p]'hp1) := by
    intro us' v p hnd hv hlen hp0 hp1 A B
    have hA_len : A.length = p + 1 := by simp [A]; omega
    have hB_len : B.length = us'.length - p + 1 := by simp [B]
    have hB_nd : B.Nodup := by
      dsimp only [B]
      rw [List.nodup_append']
      refine ⟨(List.drop_sublist _ _).nodup hnd, List.nodup_singleton _, ?_⟩
      intro x hx hx0
      rw [List.mem_singleton] at hx0
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_drop] at hx0
      have := (hnd.getElem_inj_iff).mp hx0
      omega
    have hvB : v ∉ B := by
      intro hm
      simp only [B, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact hv ((List.drop_sublist _ _).subset hm)
      · exact hv (List.getElem_mem _)
    refine ⟨by omega, by omega, (List.take_sublist _ _).nodup hnd,
      fun hm => hv ((List.take_sublist _ _).subset hm), hB_nd, hvB, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply List.ext_getElem
      · simp [combLinFanArrows, cycEdgeList, hA_len, hB_len]; omega
      · intro i hi1 hi2
        have hi2' : i < us'.length := by simpa [cycEdgeList] using hi2
        have hlenA_arr : (combLinFanArrows A).length = p := by
          simp [combLinFanArrows, hA_len]
        rw [List.getElem_append]
        split_ifs with hlt
        · have hlt' : i < p := by omega
          simp only [combLinFanArrows, cycEdgeList, List.getElem_map, List.getElem_finRange]
          dsimp only [Fin.cast, A]
          simp only [List.getElem_take]
          exact Prod.ext rfl (h_get_eq (Nat.mod_eq_of_lt (by omega)).symm)
        · have hge' : p ≤ i := by omega
          simp only [hlenA_arr]
          simp only [combLinFanArrows, cycEdgeList, List.getElem_map, List.getElem_finRange]
          dsimp only [Fin.cast]
          have hi_fst : B[i - p]'(by omega) = us'[i]'hi2' := by
            dsimp only [B]
            rw [List.getElem_append_left (by simp; omega), List.getElem_drop]
            exact h_get_eq (by omega)
          refine Prod.ext hi_fst ?_
          dsimp only [B]
          by_cases hlast : i + 1 < us'.length
          · rw [List.getElem_append_left (by simp; omega), List.getElem_drop]
            exact h_get_eq (by rw [Nat.mod_eq_of_lt hlast]; omega)
          · have hi_eq : i + 1 = us'.length := by omega
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_drop, List.getElem_singleton]
            exact h_get_eq (by rw [hi_eq, Nat.mod_self])
    · simp [A]
    · simp only [hA_len, Nat.add_sub_cancel, A, List.getElem_take]
    · dsimp only [B]
      rw [List.getElem_append_left (by simp; omega), List.getElem_drop]
      exact h_get_eq (Nat.add_zero p)
    · dsimp only [B]
      rw [List.getElem_append_right (by simp)]
      simp
    · intro u huA huB
      simp only [B, List.mem_append, List.mem_singleton] at huB
      rcases huB with hu_drop | rfl
      · right
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem huA
        obtain ⟨b, hb, heq⟩ := List.getElem_of_mem hu_drop
        simp only [A, List.getElem_take] at heq ⊢
        simp only [List.getElem_drop] at heq
        have hidx : p + b = a := (hnd.getElem_inj_iff).mp heq
        have hap : a = p := by omega
        subst hap; rfl
      · left; rfl
  
  have h_cycGet_step : ∀ (L : List (Fin n_V)) (hL : 0 < L.length) (m : ℤ),
      (cycGet L hL m, cycGet L hL (m + 1)) ∈ cycEdgeList L := by
    intro L hL m
    set M := L.length
    have h0 : 0 ≤ m % (M : ℤ) := Int.emod_nonneg m (by omega)
    have h1 : m % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos m (by omega)
    set q := (m % (M : ℤ)).toNat
    have hqM : q < M := by omega
    have hqZ : (q : ℤ) = m % (M : ℤ) := by omega
    have hmod1 : (m + 1) % (M : ℤ) = ((q : ℤ) + 1) % (M : ℤ) := by
      rw [Int.add_emod m 1, Int.add_emod (q : ℤ) 1, hqZ, Int.emod_emod]
    have htoNat1 : ((m + 1) % (M : ℤ)).toNat = (q + 1) % M := by
      rw [hmod1]
      by_cases hq1 : q + 1 < M
      · rw [Int.emod_eq_of_lt (by omega) (by omega), Nat.mod_eq_of_lt hq1]
        omega
      · have hq_eq : q + 1 = M := by omega
        have hZ_eq : (q : ℤ) + 1 = (M : ℤ) := by omega
        rw [hZ_eq, Int.emod_self, hq_eq, Nat.mod_self]
        rfl
    unfold cycEdgeList
    rw [List.mem_map]
    refine ⟨⟨q, hqM⟩, List.mem_finRange _, ?_⟩
    dsimp only [cycGet]
    exact Prod.ext rfl (h_get_eq htoNat1.symm)
  have h_cycGet_rev : ∀ (L : List (Fin n_V)) (hL : 0 < L.length)
      (hRev : 0 < L.reverse.length) (m : ℤ),
      cycGet L.reverse hRev m = cycGet L hL (-1 - m) := by
    intro L hL hRev m
    set M := L.length
    have hlen_rev : L.reverse.length = M := L.length_reverse
    have h0 : 0 ≤ m % (M : ℤ) := Int.emod_nonneg m (by omega)
    have h1 : m % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos m (by omega)
    set q := (m % (M : ℤ)).toNat
    have hqM : q < M := by omega
    have hqZ : (q : ℤ) = m % (M : ℤ) := by omega
    set p : ℕ := M - 1 - q
    have hmod_neg : (-1 - m) % (M : ℤ) = (p : ℤ) := by
      have hs1 : (-1 - m) % (M : ℤ) = (-1 - m % (M : ℤ)) % (M : ℤ) := by
        rw [Int.sub_emod (-1) m, Int.sub_emod (-1) (m % (M : ℤ)), Int.emod_emod]
      have hs2 : -1 - m % (M : ℤ) = (p : ℤ) + (-1) * (M : ℤ) := by omega
      rw [hs1, hs2, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    dsimp only [cycGet]
    simp only [hlen_rev]
    rw [List.getElem_reverse]
    exact h_get_eq (by rw [hmod_neg]; omega)
  have h_cycGet_add_len : ∀ (L : List (Fin n_V)) (hL : 0 < L.length) (m : ℤ),
      cycGet L hL (m + (L.length : ℤ)) = cycGet L hL m := by
    intro L hL m
    dsimp only [cycGet]
    exact h_get_eq (by rw [Int.add_emod_right])
  have h_cycGet_inj : ∀ (L : List (Fin n_V)) (hL : 0 < L.length), L.Nodup →
      ∀ a b : ℤ, -(L.length : ℤ) < a - b → a - b < (L.length : ℤ) →
      cycGet L hL a = cycGet L hL b → a = b := by
    intro L hL hnd a b hlo hhi heq
    dsimp only [cycGet] at heq
    have hidx : (a % (L.length : ℤ)).toNat = (b % (L.length : ℤ)).toNat :=
      (hnd.getElem_inj_iff).mp heq
    have ha0 : 0 ≤ a % (L.length : ℤ) := Int.emod_nonneg a (by omega)
    have hb0 : 0 ≤ b % (L.length : ℤ) := Int.emod_nonneg b (by omega)
    have hmod : a % (L.length : ℤ) = b % (L.length : ℤ) := by omega
    have hsub : (a - b) % (L.length : ℤ) = 0 :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
    by_cases hnonneg : 0 ≤ a - b
    · rw [Int.emod_eq_of_lt hnonneg hhi] at hsub; omega
    · have hsub2 : ((a - b) + (L.length : ℤ)) % (L.length : ℤ) = 0 := by
        rw [Int.add_emod_right, hsub]
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at hsub2
      omega
  
  rcases hComb with ⟨hn_V, _htris_ne, _htris_nd, _htris_fin_nd, hCard3, _hDir_nd,
    hValidFan, _hBot3, _hTop3, hBot_nd, hTop_nd, hBotTop_disj, hBdryPerm, hαs_len2,
    hArcProps, hArcDisj, hm_bot_mono, hm_bot_wrap, hm_top_mono, hm_top_wrap,
    hArc_bot, hArc_top⟩
  
  have h_tri_ne : ∀ τ ∈ tris_K, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := by
    intro τ hτ
    have h3 := hCard3 τ hτ
    unfold combTriFinset at h3
    refine ⟨?_, ?_, ?_⟩ <;> intro heq
    · rw [heq, Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)] at h3
      have := Finset.card_insert_le τ.2.1 ({τ.2.2} : Finset (Fin n_V))
      rw [Finset.card_singleton] at this; omega
    · rw [heq, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at h3
      have := Finset.card_insert_le τ.1 ({τ.2.2} : Finset (Fin n_V))
      rw [Finset.card_singleton] at this; omega
    · rw [← heq, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))] at h3
      have := Finset.card_insert_le τ.2.1 ({τ.2.2} : Finset (Fin n_V))
      rw [Finset.card_singleton] at this; omega
  have h_dir_out : ∀ v x : Fin n_V,
      (v, x) ∈ combDirEdges tris_K ↔ ∃ y, (x, y) ∈ combLinkArrows tris_K v := by
    intro v x
    unfold combDirEdges combLinkArrows
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, hcase⟩
      obtain ⟨hne12, hne23, hne31⟩ := h_tri_ne t ht
      rcases hcase with h | h | h
      · injection h with hv hx
        exact ⟨t.2.2, t, ht, by rw [if_pos hv, hx]⟩
      · injection h with hv hx
        have hv1 : v ≠ t.1 := by rw [hv]; exact hne12.symm
        exact ⟨t.1, t, ht, by rw [if_neg hv1, if_pos hv, hx]⟩
      · injection h with hv hx
        have hv1 : v ≠ t.1 := by rw [hv]; exact hne31
        have hv2 : v ≠ t.2.1 := by rw [hv]; exact hne23.symm
        exact ⟨t.2.1, t, ht, by rw [if_neg hv1, if_neg hv2, if_pos hv, hx]⟩
    · rintro ⟨y, t, ht, hopt⟩
      by_cases hv1 : v = t.1
      · rw [if_pos hv1] at hopt
        injection hopt with hp; injection hp with hx _
        exact ⟨t, ht, Or.inl (Prod.ext hv1 hx.symm)⟩
      · by_cases hv2 : v = t.2.1
        · rw [if_neg hv1, if_pos hv2] at hopt
          injection hopt with hp; injection hp with hx _
          exact ⟨t, ht, Or.inr (Or.inl (Prod.ext hv2 hx.symm))⟩
        · by_cases hv3 : v = t.2.2
          · rw [if_neg hv1, if_neg hv2, if_pos hv3] at hopt
            injection hopt with hp; injection hp with hx _
            exact ⟨t, ht, Or.inr (Or.inr (Prod.ext hv3 hx.symm))⟩
          · rw [if_neg hv1, if_neg hv2, if_neg hv3] at hopt
            cases hopt
  have h_dir_in : ∀ v x : Fin n_V,
      (x, v) ∈ combDirEdges tris_K ↔ ∃ y, (y, x) ∈ combLinkArrows tris_K v := by
    intro v x
    unfold combDirEdges combLinkArrows
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, hcase⟩
      obtain ⟨hne12, hne23, hne31⟩ := h_tri_ne t ht
      rcases hcase with h | h | h
      · injection h with hx hv
        have hv1 : v ≠ t.1 := by rw [hv]; exact hne12.symm
        exact ⟨t.2.2, t, ht, by rw [if_neg hv1, if_pos hv, hx]⟩
      · injection h with hx hv
        have hv1 : v ≠ t.1 := by rw [hv]; exact hne31
        have hv2 : v ≠ t.2.1 := by rw [hv]; exact hne23.symm
        exact ⟨t.1, t, ht, by rw [if_neg hv1, if_neg hv2, if_pos hv, hx]⟩
      · injection h with hx hv
        exact ⟨t.2.1, t, ht, by rw [if_pos hv, hx]⟩
    · rintro ⟨y, t, ht, hopt⟩
      by_cases hv1 : v = t.1
      · rw [if_pos hv1] at hopt
        injection hopt with hp; injection hp with _ hx
        exact ⟨t, ht, Or.inr (Or.inr (Prod.ext hx.symm hv1))⟩
      · by_cases hv2 : v = t.2.1
        · rw [if_neg hv1, if_pos hv2] at hopt
          injection hopt with hp; injection hp with _ hx
          exact ⟨t, ht, Or.inl (Prod.ext hx.symm hv2)⟩
        · by_cases hv3 : v = t.2.2
          · rw [if_neg hv1, if_neg hv2, if_pos hv3] at hopt
            injection hopt with hp; injection hp with _ hx
            exact ⟨t, ht, Or.inr (Or.inl (Prod.ext hx.symm hv3))⟩
          · rw [if_neg hv1, if_neg hv2, if_neg hv3] at hopt
            cases hopt
  
  have h_cyc_no_bdry : ∀ (v x : Fin n_V) (us : List (Fin n_V)),
      3 ≤ us.length → (combLinkArrows tris_K v).Perm (cycEdgeList us) →
      (v, x) ∉ combBdryEdges tris_K := by
    intro v x us hlen hperm hbdry
    unfold combBdryEdges at hbdry
    simp only [List.mem_filter, decide_eq_true_eq] at hbdry
    obtain ⟨hout, hnin⟩ := hbdry
    obtain ⟨y, hy⟩ := (h_dir_out v x).mp hout
    have hy' : (x, y) ∈ cycEdgeList us := hperm.mem_iff.mp hy
    unfold cycEdgeList at hy'
    rw [List.mem_map] at hy'
    obtain ⟨i, _, hpair⟩ := hy'
    have hx : us[i.val]'i.isLt = x := congrArg Prod.fst hpair
    set ip : ℕ := (i.val + us.length - 1) % us.length
    have hip_lt : ip < us.length := Nat.mod_lt _ (by omega)
    have hip_nxt : (ip + 1) % us.length = i.val := h_prev_nxt (by omega) i.isLt
    have hin_cyc : (us[ip]'hip_lt, x) ∈ cycEdgeList us := by
      unfold cycEdgeList
      rw [List.mem_map]
      refine ⟨⟨ip, hip_lt⟩, List.mem_finRange _, ?_⟩
      exact Prod.ext rfl (by simp only [hip_nxt, hx])
    have hin_link : (us[ip]'hip_lt, x) ∈ combLinkArrows tris_K v := hperm.mem_iff.mpr hin_cyc
    exact hnin ((h_dir_in v x).mpr ⟨us[ip]'hip_lt, hin_link⟩)
  have h_lin_bdry : ∀ (v : Fin n_V) (us : List (Fin n_V))
      (_hnd : us.Nodup) (hlen : 2 ≤ us.length),
      (combLinkArrows tris_K v).Perm (combLinFanArrows us) →
      (v, us[0]'(by omega)) ∈ combBdryEdges tris_K ∧
      (∀ x, (v, x) ∈ combBdryEdges tris_K → us[0]'(by omega) = x) ∧
      (∀ x, (x, v) ∈ combBdryEdges tris_K → us[us.length - 1]'(by omega) = x) ∧
      (∀ x, (v, x) ∈ combDirEdges tris_K → (x, v) ∈ combDirEdges tris_K →
        ∃ p : ℕ, ∃ hp : p < us.length, 0 < p ∧ p + 1 < us.length ∧ us[p]'hp = x) := by
    intro v us hnd hlen hperm
    have hout_iff : ∀ x, (v, x) ∈ combDirEdges tris_K ↔
        ∃ i : ℕ, ∃ hi : i + 1 < us.length, us[i]'(by omega) = x := by
      intro x
      rw [h_dir_out]
      constructor
      · rintro ⟨y, hy⟩
        have hy' := hperm.mem_iff.mp hy
        unfold combLinFanArrows at hy'
        rw [List.mem_map] at hy'
        obtain ⟨i, _, hp⟩ := hy'
        exact ⟨i.val, by have := i.isLt; omega, congrArg Prod.fst hp⟩
      · rintro ⟨i, hi, rfl⟩
        refine ⟨us[i + 1]'hi, hperm.mem_iff.mpr ?_⟩
        unfold combLinFanArrows
        rw [List.mem_map]
        exact ⟨⟨i, by omega⟩, List.mem_finRange _, rfl⟩
    have hin_iff : ∀ x, (x, v) ∈ combDirEdges tris_K ↔
        ∃ p : ℕ, ∃ hp : p < us.length, 0 < p ∧ us[p]'hp = x := by
      intro x
      rw [h_dir_in]
      constructor
      · rintro ⟨y, hy⟩
        have hy' := hperm.mem_iff.mp hy
        unfold combLinFanArrows at hy'
        rw [List.mem_map] at hy'
        obtain ⟨i, _, hp⟩ := hy'
        exact ⟨i.val + 1, by have := i.isLt; omega, by omega, congrArg Prod.snd hp⟩
      · rintro ⟨p, hp, hp0, rfl⟩
        refine ⟨us[p - 1]'(by omega), hperm.mem_iff.mpr ?_⟩
        unfold combLinFanArrows
        rw [List.mem_map]
        refine ⟨⟨p - 1, by omega⟩, List.mem_finRange _, ?_⟩
        exact Prod.ext rfl (h_get_eq (by dsimp; omega))
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold combBdryEdges
      simp only [List.mem_filter, decide_eq_true_eq]
      refine ⟨(hout_iff _).mpr ⟨0, by omega, rfl⟩, ?_⟩
      rw [hin_iff]
      rintro ⟨p, hp, hp0, heq⟩
      have := (hnd.getElem_inj_iff).mp heq
      omega
    · intro x hbdry
      unfold combBdryEdges at hbdry
      simp only [List.mem_filter, decide_eq_true_eq] at hbdry
      obtain ⟨i, hi, rfl⟩ := (hout_iff x).mp hbdry.1
      by_cases hi0 : i = 0
      · subst hi0; rfl
      · exfalso; exact hbdry.2 ((hin_iff _).mpr ⟨i, by omega, by omega, rfl⟩)
    · intro x hbdry
      unfold combBdryEdges at hbdry
      simp only [List.mem_filter, decide_eq_true_eq] at hbdry
      obtain ⟨p, hp, hp0, rfl⟩ := (hin_iff x).mp hbdry.1
      by_cases hp1 : p + 1 < us.length
      · exfalso; exact hbdry.2 ((hout_iff _).mpr ⟨p, hp1, rfl⟩)
      · exact h_get_eq (by omega)
    · intro x hout hin
      obtain ⟨i, hi, rfl⟩ := (hout_iff x).mp hout
      obtain ⟨p, hp, hp0, heq⟩ := (hin_iff _).mp hin
      have hip : p = i := (hnd.getElem_inj_iff).mp heq
      subst hip
      exact ⟨p, hp, hp0, hi, rfl⟩
  
  let hRev_top : 0 < c_top.reverse.length :=
    Nat.lt_of_lt_of_eq hTop c_top.length_reverse.symm
  have hPointwise : ∀ (j : Fin αs.length) (k : ℕ),
      ∃ (fR fL : List (Fin n_V)),
        ∀ (hk : k < (αs[j.val]'j.isLt).length),
          let α := αs[j.val]'j.isLt
          let v := α[k]'hk
          ∃ (hR2 : 2 ≤ fR.length) (hL2 : 2 ≤ fL.length),
            fR.Nodup ∧ v ∉ fR ∧ fL.Nodup ∧ v ∉ fL ∧
            (combLinkArrows tris_K v).Perm (combLinFanArrows fR ++ combLinFanArrows fL) ∧
            fR[0]'(by omega) =
              (if hk0 : k = 0 then cycGet c_bot hBot (m_bot j + 1)
               else α[k - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk)) ∧
            fR[fR.length - 1]'(by omega) =
              (if hk1 : k + 1 < α.length then α[k + 1]'hk1
               else cycGet c_top.reverse hRev_top (m_top j + 1)) ∧
            fL[0]'(by omega) =
              (if hk1 : k + 1 < α.length then α[k + 1]'hk1
               else cycGet c_top.reverse hRev_top (m_top j - 1)) ∧
            fL[fL.length - 1]'(by omega) =
              (if hk0 : k = 0 then cycGet c_bot hBot (m_bot j - 1)
               else α[k - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk)) ∧
            (∀ u : Fin n_V, u ∈ fR → u ∈ fL →
              (∃ _ : 0 < k, u = α[k - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk)) ∨
              (∃ hk1 : k + 1 < α.length, u = α[k + 1]'hk1)) := by
    intro j k
    by_cases hk : k < (αs[j.val]'j.isLt).length
    · obtain ⟨hα_len2, hα_nd, hα_consec, _hα_no_chord, hα_int⟩ := hArcProps j
      set α := αs[j.val]'j.isLt
      have hα_raw : (αs[j.val]'j.isLt).length = α.length := rfl
      set v := α[k]'hk
      obtain ⟨_, us, hus_nd, hv_us, hFanOr⟩ := hValidFan v
      change (3 ≤ us.length ∧ (combLinkArrows tris_K v).Perm (cycEdgeList us)) ∨
             (2 ≤ us.length ∧ (combLinkArrows tris_K v).Perm (combLinFanArrows us)) at hFanOr
      by_cases hk0 : k = 0
      · 
        have hk1 : k + 1 < α.length := by omega
        have hv_bot : v = cycGet c_bot hBot (m_bot j) := by
          have hb0 := hArc_bot j (by omega)
          dsimp only [v]
          rw [← hb0]
          exact h_get_eq hk0
        have hbdry_out : (v, cycGet c_bot hBot (m_bot j + 1)) ∈ combBdryEdges tris_K := by
          rw [hv_bot]
          exact hBdryPerm.mem_iff.mpr (List.mem_append_left _ (h_cycGet_step c_bot hBot (m_bot j)))
        have hbdry_in : (cycGet c_bot hBot (m_bot j - 1), v) ∈ combBdryEdges tris_K := by
          rw [hv_bot]
          have hstep := h_cycGet_step c_bot hBot (m_bot j - 1)
          rw [show m_bot j - 1 + 1 = m_bot j from by omega] at hstep
          exact hBdryPerm.mem_iff.mpr (List.mem_append_left _ hstep)
        rcases hFanOr with ⟨h3, hperm_cyc⟩ | ⟨h2, hperm_lin⟩
        · exfalso; exact h_cyc_no_bdry v _ us h3 hperm_cyc hbdry_out
        · obtain ⟨_, hus0, husL, hus_int⟩ := h_lin_bdry v us hus_nd h2 hperm_lin
          have hdir0 := hα_consec ⟨0, by omega⟩
          dsimp only at hdir0
          have hv_eq0 : α[0]'(by omega) = v := h_get_eq hk0.symm
          have h1_eq : α[0 + 1]'(by omega) = α[k + 1]'hk1 := h_get_eq (by omega)
          rw [hv_eq0, h1_eq] at hdir0
          obtain ⟨p, hp, hp0, hp1, hus_p⟩ := hus_int (α[k + 1]'hk1) hdir0.1 hdir0.2
          obtain ⟨hA2, hB2, hAnd, hvA, hBnd, hvB, hcat, hA0, hAL, hB0, hBL, hinter⟩ :=
            h_lin_split us v p hus_nd hv_us hp0 hp1
          refine ⟨us.take (p + 1), us.drop p, fun _ => ⟨hA2, hB2, hAnd, hvA, hBnd, hvB, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
          · rw [hcat]; exact hperm_lin
          · simp only [hk0, ↓reduceDIte]; rw [hA0, hus0 _ hbdry_out]
          · simp only [hk1, ↓reduceDIte]; rw [hAL, hus_p]
          · simp only [hk1, ↓reduceDIte]; rw [hB0, hus_p]
          · simp only [hk0, ↓reduceDIte]; rw [hBL, husL _ hbdry_in]
          · intro u huA huB
            exact Or.inr ⟨hk1, by rw [hinter u huA huB, hus_p]⟩
      · by_cases hk1 : k + 1 < α.length
        · 
          have hk_pos : 0 < k := by omega
          obtain ⟨hv_nbot, hv_ntop⟩ := hα_int ⟨k, hk⟩ hk_pos hk1
          change v ∉ c_bot at hv_nbot
          change v ∉ c_top at hv_ntop
          rcases hFanOr with ⟨h3, hperm_cyc⟩ | ⟨h2, hperm_lin⟩
          · have hprev := hα_consec ⟨k - 1, by omega⟩
            dsimp only at hprev
            have hprev_eq : α[k - 1 + 1]'(by omega) = v := h_get_eq (by omega)
            rw [hprev_eq] at hprev
            have hnext := hα_consec ⟨k, by omega⟩
            dsimp only at hnext
            obtain ⟨y_prev, hy_prev⟩ := (h_dir_out v (α[k - 1]'(by omega))).mp hprev.2
            have hmem_prev : (α[k - 1]'(by omega), y_prev) ∈ cycEdgeList us :=
              hperm_cyc.mem_iff.mp hy_prev
            unfold cycEdgeList at hmem_prev
            rw [List.mem_map] at hmem_prev
            obtain ⟨i₀, _, hi₀_eq⟩ := hmem_prev
            have hus_i₀ : us[i₀.val]'i₀.isLt = α[k - 1]'(by omega) := congrArg Prod.fst hi₀_eq
            obtain ⟨hlen', hus'_nd, hv_us', hus'_0, hperm_rot⟩ :=
              h_cyc_rot us v i₀.val hus_nd hv_us h3 i₀.isLt
            set us' := us.drop i₀.val ++ us.take i₀.val
            have hperm' : (combLinkArrows tris_K v).Perm (cycEdgeList us') :=
              hperm_cyc.trans hperm_rot.symm
            obtain ⟨y_next, hy_next⟩ := (h_dir_out v (α[k + 1]'hk1)).mp hnext.1
            have hmem_next : (α[k + 1]'hk1, y_next) ∈ cycEdgeList us' :=
              hperm'.mem_iff.mp hy_next
            unfold cycEdgeList at hmem_next
            rw [List.mem_map] at hmem_next
            obtain ⟨p, _, hp_eq⟩ := hmem_next
            have hus'_p : us'[p.val]'p.isLt = α[k + 1]'hk1 := congrArg Prod.fst hp_eq
            have hp_pos : 0 < p.val := by
              by_contra hp0
              have hp_z : p.val = 0 := by omega
              have heq_ends : α[k - 1]'(by omega) = α[k + 1]'hk1 := by
                rw [← hus_i₀, ← hus'_0, ← hus'_p]
                exact h_get_eq hp_z.symm
              have := (hα_nd.getElem_inj_iff).mp heq_ends
              omega
            obtain ⟨hA2, hB2, hAnd, hvA, hBnd, hvB, hcat, hA0, hAL, hB0, hBL, hinter⟩ :=
              h_cyc_split us' v p.val hus'_nd hv_us' (by omega) hp_pos p.isLt
            refine ⟨us'.take (p.val + 1), us'.drop p.val ++ [us'[0]'(by omega)],
              fun _ => ⟨hA2, hB2, hAnd, hvA, hBnd, hvB, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
            · rw [hcat]; exact hperm'
            · simp only [hk0, ↓reduceDIte]; rw [hA0, hus'_0, hus_i₀]
            · simp only [hk1, ↓reduceDIte]; rw [hAL, hus'_p]
            · simp only [hk1, ↓reduceDIte]; rw [hB0, hus'_p]
            · simp only [hk0, ↓reduceDIte]; rw [hBL, hus'_0, hus_i₀]
            · intro u huA huB
              rcases hinter u huA huB with hu0 | hup
              · exact Or.inl ⟨hk_pos, by rw [hu0, hus'_0, hus_i₀]⟩
              · exact Or.inr ⟨hk1, by rw [hup, hus'_p]⟩
          · exfalso
            obtain ⟨hbdry0, _, _, _⟩ := h_lin_bdry v us hus_nd h2 hperm_lin
            have hmem_cyc := hBdryPerm.mem_iff.mp hbdry0
            rw [List.mem_append] at hmem_cyc
            rcases hmem_cyc with hmb | hmt
            · unfold cycEdgeList at hmb
              rw [List.mem_map] at hmb
              obtain ⟨q, _, hq⟩ := hmb
              have hv_q : c_bot[q.val]'q.isLt = v := congrArg Prod.fst hq
              exact hv_nbot (hv_q ▸ List.getElem_mem _)
            · unfold cycEdgeList at hmt
              rw [List.mem_map] at hmt
              obtain ⟨q, _, hq⟩ := hmt
              have hv_q : c_top[q.val]'q.isLt = v := congrArg Prod.fst hq
              exact hv_ntop (hv_q ▸ List.getElem_mem _)
        · 
          have hk_last : k = α.length - 1 := by omega
          have hk_pos : 0 < k := by omega
          have hv_top : v = cycGet c_top.reverse hRev_top (m_top j) := by
            have htL := hArc_top j (by omega)
            dsimp only [v]
            rw [← htL]
            exact h_get_eq hk_last
          have hbdry_out : (v, cycGet c_top.reverse hRev_top (m_top j - 1)) ∈ combBdryEdges tris_K := by
            rw [hv_top, h_cycGet_rev c_top hTop hRev_top (m_top j),
              h_cycGet_rev c_top hTop hRev_top (m_top j - 1),
              show -1 - (m_top j - 1) = (-1 - m_top j) + 1 from by omega]
            exact hBdryPerm.mem_iff.mpr (List.mem_append_right _ (h_cycGet_step c_top hTop (-1 - m_top j)))
          have hbdry_in : (cycGet c_top.reverse hRev_top (m_top j + 1), v) ∈ combBdryEdges tris_K := by
            rw [hv_top, h_cycGet_rev c_top hTop hRev_top (m_top j + 1),
              h_cycGet_rev c_top hTop hRev_top (m_top j),
              show -1 - m_top j = (-1 - (m_top j + 1)) + 1 from by omega]
            exact hBdryPerm.mem_iff.mpr (List.mem_append_right _ (h_cycGet_step c_top hTop (-1 - (m_top j + 1))))
          rcases hFanOr with ⟨h3, hperm_cyc⟩ | ⟨h2, hperm_lin⟩
          · exfalso; exact h_cyc_no_bdry v _ us h3 hperm_cyc hbdry_out
          · obtain ⟨_, hus0, husL, hus_int⟩ := h_lin_bdry v us hus_nd h2 hperm_lin
            have hprev := hα_consec ⟨k - 1, by omega⟩
            dsimp only at hprev
            have hprev_eq : α[k - 1 + 1]'(by omega) = v := h_get_eq (by omega)
            rw [hprev_eq] at hprev
            obtain ⟨p, hp, hp0, hp1, hus_p⟩ := hus_int (α[k - 1]'(by omega)) hprev.2 hprev.1
            obtain ⟨hA2, hB2, hAnd, hvA, hBnd, hvB, hcat, hA0, hAL, hB0, hBL, hinter⟩ :=
              h_lin_split us v p hus_nd hv_us hp0 hp1
            refine ⟨us.drop p, us.take (p + 1), fun _ => ⟨hB2, hA2, hBnd, hvB, hAnd, hvA, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
            · exact hperm_lin.trans (hcat.symm ▸ List.perm_append_comm)
            · simp only [hk0, ↓reduceDIte]; rw [hB0, hus_p]
            · simp only [hk1, ↓reduceDIte]; rw [hBL, husL _ hbdry_in]
            · simp only [hk1, ↓reduceDIte]; rw [hA0, hus0 _ hbdry_out]
            · simp only [hk0, ↓reduceDIte]; rw [hAL, hus_p]
            · intro u huR huL
              exact Or.inl ⟨hk_pos, by rw [hinter u huL huR, hus_p]⟩
    · refine ⟨[], [], fun hk' => False.elim (hk hk')⟩
  let fan_R : Fin αs.length → ℕ → List (Fin n_V) :=
    fun j k => Classical.choose (hPointwise j k)
  let fan_L : Fin αs.length → ℕ → List (Fin n_V) :=
    fun j k => Classical.choose (Classical.choose_spec (hPointwise j k))
  have hFanSplit : IsMultiArcFanSplit n_V tris_K c_bot c_top hBot hTop αs m_bot m_top fan_R fan_L :=
    fun j k => Classical.choose_spec (Classical.choose_spec (hPointwise j k.val)) k.isLt
  
  have h0N : 0 < αs.length := by omega
  have hLN : αs.length - 1 < αs.length := by omega
  have h_strip_gaps : ∀ i : Fin αs.length,
      let i_nxt : Fin αs.length := ⟨(i.val + 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      let m_lo_bot : ℤ := m_bot i
      let m_hi_bot : ℤ :=
        if i.val + 1 < αs.length then m_bot i_nxt
        else m_bot ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (c_bot.length : ℤ)
      let m_lo_top : ℤ := m_top i
      let m_hi_top : ℤ :=
        if i.val + 1 < αs.length then m_top i_nxt
        else m_top ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (c_top.length : ℤ)
      i ≠ i_nxt ∧
      1 ≤ m_hi_bot - m_lo_bot ∧ m_hi_bot - m_lo_bot < (c_bot.length : ℤ) ∧
      cycGet c_bot hBot m_hi_bot =
        (αs[i_nxt.val]'i_nxt.isLt)[0]'(by have := (hArcProps i_nxt).1; omega) ∧
      1 ≤ m_hi_top - m_lo_top ∧ m_hi_top - m_lo_top < (c_top.length : ℤ) ∧
      cycGet c_top.reverse hRev_top m_hi_top =
        (αs[i_nxt.val]'i_nxt.isLt)[(αs[i_nxt.val]'i_nxt.isLt).length - 1]'(by
          have := (hArcProps i_nxt).1; omega) := by
    intro i i_nxt m_lo_bot m_hi_bot m_lo_top m_hi_top
    have hi_ne : i ≠ i_nxt := by
      intro heq
      have hval : i.val = (i.val + 1) % αs.length := congrArg Fin.val heq
      by_cases hi1 : i.val + 1 < αs.length
      · rw [Nat.mod_eq_of_lt hi1] at hval; omega
      · rw [show i.val + 1 = αs.length from by omega, Nat.mod_self] at hval; omega
    have hbot : 1 ≤ m_hi_bot - m_lo_bot ∧ m_hi_bot - m_lo_bot < (c_bot.length : ℤ) ∧
        cycGet c_bot hBot m_hi_bot =
          (αs[i_nxt.val]'i_nxt.isLt)[0]'(by have := (hArcProps i_nxt).1; omega) := by
      by_cases hi1 : i.val + 1 < αs.length
      · have hm_hi : m_hi_bot = m_bot i_nxt := if_pos hi1
        have hinxt_val : i_nxt.val = i.val + 1 := Nat.mod_eq_of_lt hi1
        have hilt : i < i_nxt := Fin.lt_def.mpr (by omega)
        have hle1 : i_nxt ≤ ⟨αs.length - 1, hLN⟩ := Fin.le_def.mpr (by dsimp; omega)
        have hle0 : (⟨0, h0N⟩ : Fin αs.length) ≤ i := Fin.le_def.mpr (Nat.zero_le _)
        have hlt_m := hm_bot_mono hilt
        have hle_m1 := hm_bot_mono.monotone hle1
        have hle_m0 := hm_bot_mono.monotone hle0
        have hwrap := hm_bot_wrap h0N hLN
        refine ⟨by omega, by omega, ?_⟩
        rw [hm_hi, ← hArc_bot i_nxt (by have := (hArcProps i_nxt).1; omega)]
      · have hm_hi : m_hi_bot = m_bot ⟨0, h0N⟩ + (c_bot.length : ℤ) := if_neg hi1
        have hi_eq : i = ⟨αs.length - 1, hLN⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
        have hinxt_eq : i_nxt = ⟨0, h0N⟩ :=
          Fin.ext (by dsimp [i_nxt]; rw [show i.val + 1 = αs.length from by have := i.isLt; omega, Nat.mod_self])
        have h0_lt : (⟨0, h0N⟩ : Fin αs.length) < i := Fin.lt_def.mpr (by dsimp; have := i.isLt; omega)
        have hlt_m := hm_bot_mono h0_lt
        have hwrap := hm_bot_wrap h0N hLN
        rw [← hi_eq] at hwrap
        refine ⟨by omega, by omega, ?_⟩
        rw [hm_hi, h_cycGet_add_len c_bot hBot (m_bot ⟨0, h0N⟩), ← hinxt_eq,
          ← hArc_bot i_nxt (by have := (hArcProps i_nxt).1; omega)]
    have htop : 1 ≤ m_hi_top - m_lo_top ∧ m_hi_top - m_lo_top < (c_top.length : ℤ) ∧
        cycGet c_top.reverse hRev_top m_hi_top =
          (αs[i_nxt.val]'i_nxt.isLt)[(αs[i_nxt.val]'i_nxt.isLt).length - 1]'(by
            have := (hArcProps i_nxt).1; omega) := by
      by_cases hi1 : i.val + 1 < αs.length
      · have hm_hi : m_hi_top = m_top i_nxt := if_pos hi1
        have hinxt_val : i_nxt.val = i.val + 1 := Nat.mod_eq_of_lt hi1
        have hilt : i < i_nxt := Fin.lt_def.mpr (by omega)
        have hle1 : i_nxt ≤ ⟨αs.length - 1, hLN⟩ := Fin.le_def.mpr (by dsimp; omega)
        have hle0 : (⟨0, h0N⟩ : Fin αs.length) ≤ i := Fin.le_def.mpr (Nat.zero_le _)
        have hlt_m := hm_top_mono hilt
        have hle_m1 := hm_top_mono.monotone hle1
        have hle_m0 := hm_top_mono.monotone hle0
        have hwrap := hm_top_wrap h0N hLN
        refine ⟨by omega, by omega, ?_⟩
        rw [hm_hi, ← hArc_top i_nxt (by have := (hArcProps i_nxt).1; omega)]
      · have hm_hi : m_hi_top = m_top ⟨0, h0N⟩ + (c_top.length : ℤ) := if_neg hi1
        have hi_eq : i = ⟨αs.length - 1, hLN⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
        have hinxt_eq : i_nxt = ⟨0, h0N⟩ :=
          Fin.ext (by dsimp [i_nxt]; rw [show i.val + 1 = αs.length from by have := i.isLt; omega, Nat.mod_self])
        have h0_lt : (⟨0, h0N⟩ : Fin αs.length) < i := Fin.lt_def.mpr (by dsimp; have := i.isLt; omega)
        have hlt_m := hm_top_mono h0_lt
        have hwrap := hm_top_wrap h0N hLN
        rw [← hi_eq] at hwrap
        refine ⟨by omega, by omega, ?_⟩
        have hlen_rev : c_top.reverse.length = c_top.length := List.length_reverse
        rw [hm_hi, ← hlen_rev, h_cycGet_add_len c_top.reverse hRev_top (m_top ⟨0, h0N⟩),
          ← hinxt_eq, ← hArc_top i_nxt (by have := (hArcProps i_nxt).1; omega)]
    exact ⟨hi_ne, hbot.1, hbot.2.1, hbot.2.2, htop.1, htop.2.1, htop.2.2⟩
  have hBaseStrip : ∀ i : Fin αs.length,
      4 ≤ (msBaseStripCyc c_bot c_top hBot hTop αs m_bot m_top i).length ∧
      (msBaseStripCyc c_bot c_top hBot hTop αs m_bot m_top i).Nodup := by
    intro i
    have hgaps := h_strip_gaps i
    dsimp only at hgaps
    obtain ⟨hi_ne, hd_bot1, hd_bot_lt, hhi_bot_eq, hd_top1, hd_top_lt, _hhi_top_eq⟩ := hgaps
    unfold msBaseStripCyc
    dsimp only
    rw [h_coe_map, h_coe_map]
    set i_nxt : Fin αs.length := ⟨(i.val + 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    obtain ⟨hαL_len2, hαL_nd, _, _, hαL_int⟩ := hArcProps i
    obtain ⟨hαR_len2, hαR_nd, _, _, hαR_int⟩ := hArcProps i_nxt
    set α_L := αs[i.val]'i.isLt
    set α_R := αs[i_nxt.val]'i_nxt.isLt
    have hαL_raw : (αs[i.val]'i.isLt).length = α_L.length := rfl
    have hαR_raw : (αs[i_nxt.val]'i_nxt.isLt).length = α_R.length := rfl
    set m_lo_bot : ℤ := m_bot i
    set m_hi_bot : ℤ :=
      if i.val + 1 < αs.length then m_bot i_nxt
      else m_bot ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (c_bot.length : ℤ)
    set m_lo_top : ℤ := m_top i
    set m_hi_top : ℤ :=
      if i.val + 1 < αs.length then m_top i_nxt
      else m_top ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (c_top.length : ℤ)
    set B₁ := α_R.dropLast
    set B₂ := (List.range (m_hi_top - m_lo_top).toNat).map
      (fun r : ℕ => cycGet c_top.reverse hRev_top (m_hi_top - (r : ℤ)))
    set B₃ := α_L.reverse.dropLast
    set B₄ := (List.range (m_hi_bot - m_lo_bot).toNat).map
      (fun r : ℕ => cycGet c_bot hBot (m_lo_bot + (r : ℤ)))
    have hlen4 : 4 ≤ (B₁ ++ B₂ ++ B₃ ++ B₄).length := by
      simp only [List.length_append, B₁, B₂, B₃, B₄, List.length_dropLast, List.length_map,
        List.length_range, List.length_reverse]
      omega
    have hB1_nd : B₁.Nodup := (List.dropLast_sublist _).nodup hαR_nd
    have hB3_nd : B₃.Nodup := (List.dropLast_sublist _).nodup (List.nodup_reverse.mpr hαL_nd)
    have hB2_nd : B₂.Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro r₁ hr₁ r₂ hr₂ heq
      rw [List.mem_range] at hr₁ hr₂
      have hlen_rev : c_top.reverse.length = c_top.length := List.length_reverse
      have hinj := h_cycGet_inj c_top.reverse hRev_top (List.nodup_reverse.mpr hTop_nd)
        (m_hi_top - (r₁ : ℤ)) (m_hi_top - (r₂ : ℤ)) (by omega) (by omega) heq
      omega
    have hB4_nd : B₄.Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro r₁ hr₁ r₂ hr₂ heq
      rw [List.mem_range] at hr₁ hr₂
      have hinj := h_cycGet_inj c_bot hBot hBot_nd
        (m_lo_bot + (r₁ : ℤ)) (m_lo_bot + (r₂ : ℤ)) (by omega) (by omega) heq
      omega
    have hmem_B1 : ∀ x ∈ B₁, x ∈ α_R ∧ ∃ k : ℕ, ∃ hk : k + 1 < α_R.length, α_R[k]'(by omega) = x := by
      intro x hx
      refine ⟨(List.dropLast_sublist _).subset hx, ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hget := List.getElem_dropLast hk
      rw [List.length_dropLast] at hk
      exact ⟨k, by omega, hget.symm⟩
    have hmem_B3 : ∀ x ∈ B₃, x ∈ α_L ∧ ∃ k : ℕ, ∃ hk : k < α_L.length, 0 < k ∧ α_L[k]'hk = x := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
      have hr' : r < α_L.length - 1 := by simpa [B₃] using hr
      have hget : B₃[r]'hr = α_L[α_L.length - 1 - r]'(by omega) := by
        simp only [B₃, List.getElem_dropLast, List.getElem_reverse]
      rw [hget]
      exact ⟨List.getElem_mem _, α_L.length - 1 - r, by omega, by omega, rfl⟩
    have hmem_B2_top : ∀ x ∈ B₂, x ∈ c_top := by
      intro x hx
      simp only [B₂, List.mem_map] at hx
      obtain ⟨r, _, rfl⟩ := hx
      exact List.mem_reverse.mp (List.getElem_mem _)
    have hmem_B4_bot : ∀ x ∈ B₄, x ∈ c_bot := by
      intro x hx
      simp only [B₄, List.mem_map] at hx
      obtain ⟨r, _, rfl⟩ := hx
      exact List.getElem_mem _
    refine ⟨hlen4, ?_⟩
    rw [List.nodup_append']
    refine ⟨?_, hB4_nd, ?_⟩
    · rw [List.nodup_append']
      refine ⟨?_, hB3_nd, ?_⟩
      · rw [List.nodup_append']
        refine ⟨hB1_nd, hB2_nd, ?_⟩
        intro x hx1 hx2
        obtain ⟨_, k, hk1, rfl⟩ := hmem_B1 x hx1
        have hx_top := hmem_B2_top _ hx2
        by_cases hk0 : k = 0
        · subst hk0
          have hx_bot : α_R[0]'(by omega) ∈ c_bot := by
            rw [hArc_bot i_nxt (by omega)]; exact List.getElem_mem _
          exact hBotTop_disj _ hx_bot hx_top
        · exact (hαR_int ⟨k, by change k < α_R.length; omega⟩ (by dsimp; omega) (by dsimp; exact hk1)).2 hx_top
      · intro x hx12 hx3
        obtain ⟨hxL, k, hk, hk0, hxk⟩ := hmem_B3 x hx3
        rw [List.mem_append] at hx12
        rcases hx12 with hx1 | hx2
        · exact hArcDisj i i_nxt hi_ne x hxL (hmem_B1 x hx1).1
        · have hx_top := hmem_B2_top x hx2
          by_cases hk1 : k + 1 < α_L.length
          · rw [← hxk] at hx_top
            exact (hαL_int ⟨k, hk⟩ hk0 hk1).2 hx_top
          · have hk_last : k = α_L.length - 1 := by omega
            have hx_lo : x = cycGet c_top.reverse hRev_top m_lo_top := by
              rw [← hxk, ← hArc_top i (by omega)]
              exact h_get_eq hk_last
            simp only [B₂, List.mem_map] at hx2
            obtain ⟨r, hr, hr_eq⟩ := hx2
            rw [List.mem_range] at hr
            rw [hx_lo] at hr_eq
            have hlen_rev : c_top.reverse.length = c_top.length := List.length_reverse
            have hinj := h_cycGet_inj c_top.reverse hRev_top (List.nodup_reverse.mpr hTop_nd)
              (m_hi_top - (r : ℤ)) m_lo_top (by omega) (by omega) hr_eq
            omega
    · intro x hx123 hx4
      have hx_bot := hmem_B4_bot x hx4
      simp only [List.mem_append] at hx123
      rcases hx123 with (hx1 | hx2) | hx3
      · obtain ⟨_, k, hk1, hxk⟩ := hmem_B1 x hx1
        by_cases hk0 : k = 0
        · have hx_hi : x = cycGet c_bot hBot m_hi_bot := by
            rw [← hxk, hhi_bot_eq]
            exact h_get_eq hk0
          simp only [B₄, List.mem_map] at hx4
          obtain ⟨r, hr, hr_eq⟩ := hx4
          rw [List.mem_range] at hr
          rw [hx_hi] at hr_eq
          have hinj := h_cycGet_inj c_bot hBot hBot_nd
            (m_lo_bot + (r : ℤ)) m_hi_bot (by omega) (by omega) hr_eq
          omega
        · rw [← hxk] at hx_bot
          exact (hαR_int ⟨k, by change k < α_R.length; omega⟩ (by dsimp; omega) (by dsimp; exact hk1)).1 hx_bot
      · exact hBotTop_disj x hx_bot (hmem_B2_top x hx2)
      · obtain ⟨_, k, hk, hk0, rfl⟩ := hmem_B3 x hx3
        by_cases hk1 : k + 1 < α_L.length
        · exact (hαL_int ⟨k, hk⟩ hk0 hk1).1 hx_bot
        · have hk_last : k = α_L.length - 1 := by omega
          have hx_top : α_L[k]'hk ∈ c_top := by
            have ht := hArc_top i (by omega)
            have heq : α_L[k]'hk = cycGet c_top.reverse hRev_top (m_top i) := by
              rw [← ht]; exact h_get_eq hk_last
            rw [heq]
            exact List.mem_reverse.mp (List.getElem_mem _)
          exact hBotTop_disj _ hx_bot hx_top
  
  have h_cov_bot : ∀ v ∈ c_bot, ∃ (i : Fin αs.length) (r : ℕ),
      let i_nxt : Fin αs.length := ⟨(i.val + 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      let m_lo_bot : ℤ := m_bot i
      let m_hi_bot : ℤ :=
        if i.val + 1 < αs.length then m_bot i_nxt
        else m_bot ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (c_bot.length : ℤ)
      r < (m_hi_bot - m_lo_bot).toNat ∧
      cycGet c_bot hBot (m_lo_bot + (r : ℤ)) = v := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hv
    set M : ℤ := (c_bot.length : ℤ)
    set m₀ : ℤ := m_bot ⟨0, h0N⟩
    set m_star : ℤ := m₀ + ((q : ℤ) - m₀) % M
    have hrem0 : 0 ≤ ((q : ℤ) - m₀) % M := Int.emod_nonneg _ (by omega)
    have hrem1 : ((q : ℤ) - m₀) % M < M := Int.emod_lt_of_pos _ (by omega)
    have hm_cyc : cycGet c_bot hBot m_star = c_bot[q]'hq := by
      have hmod : m_star % M = (q : ℤ) := by
        calc m_star % M
            = (m₀ % M + (((q : ℤ) - m₀) % M) % M) % M := Int.add_emod _ _ _
          _ = (m₀ % M + ((q : ℤ) - m₀) % M) % M := by rw [Int.emod_emod]
          _ = (m₀ + ((q : ℤ) - m₀)) % M := (Int.add_emod _ _ _).symm
          _ = (q : ℤ) % M := by ring_nf
          _ = (q : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      dsimp only [cycGet]
      exact h_get_eq (by change (m_star % M).toNat = q; rw [hmod]; omega)
    let S : Finset (Fin αs.length) := Finset.univ.filter (fun j => m_bot j ≤ m_star)
    have h0S : (⟨0, h0N⟩ : Fin αs.length) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    set i : Fin αs.length := S.max' ⟨⟨0, h0N⟩, h0S⟩
    have hiS : i ∈ S := Finset.max'_mem S ⟨⟨0, h0N⟩, h0S⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
    let i_nxt : Fin αs.length := ⟨(i.val + 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    let m_hi_bot : ℤ :=
      if i.val + 1 < αs.length then m_bot i_nxt
      else m_bot ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (c_bot.length : ℤ)
    have hlt_hi : m_star < m_hi_bot := by
      by_cases hi1 : i.val + 1 < αs.length
      · change m_star < if i.val + 1 < αs.length then m_bot i_nxt else _
        rw [if_pos hi1]
        by_contra hge
        push_neg at hge
        have hinxtS : i_nxt ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hge]
        have hle_max : i_nxt ≤ i := Finset.le_max' S i_nxt hinxtS
        have hinxt_val : i_nxt.val = i.val + 1 := Nat.mod_eq_of_lt hi1
        have := Fin.le_def.mp hle_max
        omega
      · change m_star < if i.val + 1 < αs.length then m_bot i_nxt else _
        rw [if_neg hi1]
        change m_star < m₀ + M
        omega
    set r : ℕ := (m_star - m_bot i).toNat
    refine ⟨i, r, ?_, ?_⟩
    · dsimp only [m_hi_bot, i_nxt] at hlt_hi
      omega
    · rw [show m_bot i + (r : ℤ) = m_star from by omega, hm_cyc]
  have h_cov_top : ∀ v ∈ c_top, ∃ (i : Fin αs.length) (r : ℕ),
      let i_nxt : Fin αs.length := ⟨(i.val + 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      let m_lo_top : ℤ := m_top i
      let m_hi_top : ℤ :=
        if i.val + 1 < αs.length then m_top i_nxt
        else m_top ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (c_top.length : ℤ)
      r < (m_hi_top - m_lo_top).toNat ∧
      cycGet c_top.reverse hRev_top (m_hi_top - (r : ℤ)) = v := by
    intro v hv
    have hv_rev : v ∈ c_top.reverse := List.mem_reverse.mpr hv
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hv_rev
    have hlen_rev : c_top.reverse.length = c_top.length := List.length_reverse
    set M : ℤ := (c_top.length : ℤ)
    set m₀ : ℤ := m_top ⟨0, h0N⟩
    set m_star : ℤ := (m₀ + 1) + ((q : ℤ) - (m₀ + 1)) % M
    have hrem0 : 0 ≤ ((q : ℤ) - (m₀ + 1)) % M := Int.emod_nonneg _ (by omega)
    have hrem1 : ((q : ℤ) - (m₀ + 1)) % M < M := Int.emod_lt_of_pos _ (by omega)
    have hm_cyc : cycGet c_top.reverse hRev_top m_star = (c_top.reverse)[q]'hq := by
      have hmod : m_star % M = (q : ℤ) := by
        calc m_star % M
            = ((m₀ + 1) % M + (((q : ℤ) - (m₀ + 1)) % M) % M) % M := Int.add_emod _ _ _
          _ = ((m₀ + 1) % M + ((q : ℤ) - (m₀ + 1)) % M) % M := by rw [Int.emod_emod]
          _ = ((m₀ + 1) + ((q : ℤ) - (m₀ + 1))) % M := (Int.add_emod _ _ _).symm
          _ = (q : ℤ) % M := by ring_nf
          _ = (q : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      dsimp only [cycGet]
      exact h_get_eq
        (by simp only [hlen_rev]; change (m_star % M).toNat = q; rw [hmod]; omega)
    let S : Finset (Fin αs.length) := Finset.univ.filter (fun j => m_top j < m_star)
    have h0S : (⟨0, h0N⟩ : Fin αs.length) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    set i : Fin αs.length := S.max' ⟨⟨0, h0N⟩, h0S⟩
    have hiS : i ∈ S := Finset.max'_mem S ⟨⟨0, h0N⟩, h0S⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
    let i_nxt : Fin αs.length := ⟨(i.val + 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    let m_hi_top : ℤ :=
      if i.val + 1 < αs.length then m_top i_nxt
      else m_top ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (c_top.length : ℤ)
    have hle_hi : m_star ≤ m_hi_top := by
      by_cases hi1 : i.val + 1 < αs.length
      · change m_star ≤ if i.val + 1 < αs.length then m_top i_nxt else _
        rw [if_pos hi1]
        by_contra hgt
        push_neg at hgt
        have hinxtS : i_nxt ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hgt]
        have hle_max : i_nxt ≤ i := Finset.le_max' S i_nxt hinxtS
        have hinxt_val : i_nxt.val = i.val + 1 := Nat.mod_eq_of_lt hi1
        have := Fin.le_def.mp hle_max
        omega
      · change m_star ≤ if i.val + 1 < αs.length then m_top i_nxt else _
        rw [if_neg hi1]
        change m_star ≤ m₀ + M
        omega
    dsimp only [m_hi_top, i_nxt, M] at hle_hi ⊢
    set hi_val : ℤ :=
      if i.val + 1 < αs.length then
        m_top ⟨(i.val + 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      else m_top ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (c_top.length : ℤ)
    refine ⟨i, (hi_val - m_star).toNat, by omega, ?_⟩
    rw [show hi_val - (((hi_val - m_star).toNat : ℕ) : ℤ) = m_star from by omega, hm_cyc]
  
  let sv := msSlitVerts αs
  let M_cl := sv.length
  let n_slit : ℕ := n_V + M_cl
  let π : Fin n_slit → Fin n_V := msPi αs
  let cyc_slit : Fin αs.length → List (Fin n_slit) :=
    msStripCycSlit c_bot c_top hBot hTop αs m_bot m_top
  have h_pi_cast : ∀ v : Fin n_V, π (Fin.castAdd M_cl v) = v := by
    intro v
    dsimp only [π, msPi, Fin.castAdd, Fin.castLE]
    rw [dif_pos v.isLt]
  have h_pi_clone : ∀ v : Fin n_V, π (msCloneL αs v) = v := by
    intro v
    unfold msCloneL
    dsimp only
    split
    · next s hfind =>
      have hs_eq := List.find?_some hfind
      rw [decide_eq_true_eq] at hs_eq
      dsimp only [π, msPi, Fin.natAdd]
      rw [dif_neg (by omega)]
      simpa [Nat.add_sub_cancel_left] using hs_eq
    · exact h_pi_cast v
  have h_map_clone : ∀ L : List (Fin n_V), (L.map (msCloneL αs)).map π = L := by
    intro L
    induction L with
    | nil => rfl
    | cons hd tl ih => simp only [List.map_cons, h_pi_clone, ih]
  have h_map_cast : ∀ L : List (Fin n_V), (L.map (Fin.castAdd M_cl)).map π = L := by
    intro L
    induction L with
    | nil => rfl
    | cons hd tl ih => simp only [List.map_cons, h_pi_cast, ih]
  have hStripMap : ∀ i : Fin αs.length,
      (cyc_slit i).map π = msBaseStripCyc c_bot c_top hBot hTop αs m_bot m_top i := by
    intro i
    have hgaps_i := h_strip_gaps i
    dsimp only at hgaps_i
    obtain ⟨_, _, _, _, hd_top1, _, _⟩ := hgaps_i
    have h_pi_cast' : ∀ v : Fin n_V, π (Fin.castAdd (msSlitVerts αs).length v) = v := h_pi_cast
    have h_map_cast' : ∀ L : List (Fin n_V),
        (L.map (Fin.castAdd (msSlitVerts αs).length)).map π = L := h_map_cast
    set m_lo_top : ℤ := m_top i
    set m_hi_top : ℤ :=
      if i.val + 1 < αs.length then
        m_top ⟨(i.val + 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      else m_top ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (c_top.length : ℤ)
    set d_top : ℕ := (m_hi_top - m_lo_top).toNat
    have hb_top_eq :
        [cycGet c_top.reverse hRev_top m_hi_top] ++
          (List.range (d_top - 1)).map
            (fun r : ℕ => cycGet c_top.reverse hRev_top (m_hi_top - ((r + 1 : ℕ) : ℤ))) =
        (List.range d_top).map
          (fun r : ℕ => cycGet c_top.reverse hRev_top (m_hi_top - (r : ℤ))) := by
      have hd_succ : d_top = (d_top - 1) + 1 := by omega
      conv_rhs => rw [hd_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.cast_zero, sub_zero, Function.comp_def, Nat.succ_eq_add_one,
        List.singleton_append]
    unfold cyc_slit msStripCycSlit msBaseStripCyc
    dsimp only
    rw [h_coe_map, h_coe_map, h_coe_map]
    simp only [List.map_append, h_map_clone, h_map_cast', List.map_cons, List.map_nil,
      List.map_map, Function.comp_def, h_pi_clone, h_pi_cast']
    rw [List.append_assoc ((αs[(i.val + 1) % αs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).dropLast),
      hb_top_eq]
  have h_sv_unpack : ∀ s : Fin sv.length,
      ∃ (j : Fin αs.length) (k : Fin (αs[j.val]'j.isLt).length),
        sv[s.val]'s.isLt = (j, k.val, (αs[j.val]'j.isLt)[k.val]'k.isLt) := by
    intro s
    have hmem : sv[s.val]'s.isLt ∈ sv := List.getElem_mem _
    unfold sv msSlitVerts at hmem
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hmem
    obtain ⟨j, k, heq⟩ := hmem
    exact ⟨j, k, heq.symm⟩
  have h_sv_inj : ∀ s₁ s₂ : Fin sv.length,
      (sv[s₁.val]'s₁.isLt).2.2 = (sv[s₂.val]'s₂.isLt).2.2 → s₁ = s₂ := by
    have hmap_eq : sv.map (fun q => q.2.2) =
        (List.finRange αs.length).flatMap (fun j => αs[j.val]'j.isLt) := by
      unfold sv msSlitVerts
      rw [List.map_flatMap]
      congr 1; funext j
      apply List.ext_getElem
      · simp
      · intro r hr1 hr2
        simp
    have hnd_map : (sv.map (fun q => q.2.2)).Nodup := by
      rw [hmap_eq, List.nodup_flatMap]
      refine ⟨fun j _ => (hArcProps j).2.1, ?_⟩
      exact (List.nodup_finRange αs.length).pairwise_of_forall_ne
        (fun i _ j _ hij a ha => hArcDisj i j hij a ha)
    intro s₁ s₂ heq
    apply Fin.ext
    have heq' : (sv.map (fun q => q.2.2))[s₁.val]'(by simp) =
        (sv.map (fun q => q.2.2))[s₂.val]'(by simp) := by
      simpa using heq
    exact (hnd_map.getElem_inj_iff).mp heq'
  have h_clone_of_sv : ∀ s : Fin sv.length,
      msCloneL αs (sv[s.val]'s.isLt).2.2 = Fin.natAdd n_V s := by
    intro s
    unfold msCloneL
    dsimp only
    split
    · next t hfind =>
      have ht_eq := List.find?_some hfind
      rw [decide_eq_true_eq] at ht_eq
      rw [h_sv_inj t s ht_eq]
    · next hnone =>
      exfalso
      have hf := List.find?_eq_none.mp hnone s (List.mem_finRange s)
      simp at hf
      exact hf rfl
  have h_fiber : ∀ u : Fin n_slit,
      (u.val < n_V ∧ u = Fin.castAdd M_cl (π u)) ∨
      (n_V ≤ u.val ∧ u = msCloneL αs (π u) ∧
        ∃ j : Fin αs.length, π u ∈ αs[j.val]'j.isLt) := by
    intro u
    by_cases hu : u.val < n_V
    · left
      refine ⟨hu, Fin.ext ?_⟩
      dsimp only [π, msPi, Fin.castAdd, Fin.castLE]
      rw [dif_pos hu]
    · right
      set s : Fin sv.length := ⟨u.val - n_V, by have := u.isLt; omega⟩
      have hpi_eq : π u = (sv[s.val]'s.isLt).2.2 := by
        dsimp only [π, msPi, s]
        rw [dif_neg hu]
      obtain ⟨j, k, hsk⟩ := h_sv_unpack s
      have hmem_j : π u ∈ αs[j.val]'j.isLt := by
        rw [hpi_eq, hsk]; exact List.getElem_mem _
      refine ⟨by omega, ?_, j, hmem_j⟩
      rw [hpi_eq, h_clone_of_sv s]
      exact Fin.ext (by dsimp [Fin.natAdd, s]; omega)
  have h_arc_place : ∀ (j : Fin αs.length) (v : Fin n_V),
      v ∈ αs[j.val]'j.isLt →
      let j_prev : Fin αs.length :=
        ⟨(j.val + αs.length - 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
      Fin.castAdd M_cl v ∈ cyc_slit j ∧ msCloneL αs v ∈ cyc_slit j_prev := by
    intro j v hv j_prev
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    constructor
    · 
      have hgaps_j := h_strip_gaps j
      dsimp only at hgaps_j
      obtain ⟨_, hd_bot1, _, _, _, _, _⟩ := hgaps_j
      unfold cyc_slit msStripCycSlit
      dsimp only
      rw [h_coe_map]
      by_cases hk0 : k = 0
      · 
        rw [List.mem_append]; right
        rw [List.mem_map]
        refine ⟨(0 : ℕ), List.mem_range.mpr (by omega), ?_⟩
        simp only [Nat.cast_zero, add_zero]
        apply congrArg (Fin.castAdd M_cl)
        rw [← hArc_bot j (by omega)]
        exact h_get_eq hk0.symm
      · 
        rw [List.mem_append]; left
        rw [List.mem_append]; right
        rw [List.mem_map]
        refine ⟨(αs[j.val]'j.isLt)[k]'hk, ?_, rfl⟩
        set α_L := αs[j.val]'j.isLt
        set r : ℕ := α_L.length - 1 - k
        have hr : r < α_L.reverse.dropLast.length := by simp [r]; omega
        have hget : (α_L.reverse.dropLast)[r]'hr = α_L[k]'hk := by
          rw [List.getElem_dropLast, List.getElem_reverse]
          exact h_get_eq (by omega)
        exact hget ▸ List.getElem_mem hr
    · 
      have hj_nxt_val : (j_prev.val + 1) % αs.length = j.val :=
        h_prev_nxt hαs_len2 j.isLt
      have hj_nxt : (⟨(j_prev.val + 1) % αs.length,
          Nat.mod_lt _ (Nat.zero_lt_of_lt j_prev.isLt)⟩ : Fin αs.length) = j :=
        Fin.ext hj_nxt_val
      have hα_eq : αs[(j_prev.val + 1) % αs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_prev.isLt)) =
          αs[j.val]'j.isLt := h_get_eq hj_nxt_val
      have hgaps_p := h_strip_gaps j_prev
      dsimp only at hgaps_p
      obtain ⟨_, _, _, _, _, _, hhi_top_eq⟩ := hgaps_p
      unfold cyc_slit msStripCycSlit
      dsimp only
      by_cases hk1 : k + 1 < (αs[j.val]'j.isLt).length
      · 
        simp only [List.append_assoc, List.mem_append]
        left
        rw [hα_eq, List.mem_map]
        refine ⟨(αs[j.val]'j.isLt)[k]'hk, ?_, rfl⟩
        have hk_dl : k < (αs[j.val]'j.isLt).dropLast.length := by simp; omega
        have hget : ((αs[j.val]'j.isLt).dropLast)[k]'hk_dl = (αs[j.val]'j.isLt)[k]'hk :=
          List.getElem_dropLast hk_dl
        exact hget ▸ List.getElem_mem hk_dl
      · 
        have hk_last : k = (αs[j.val]'j.isLt).length - 1 := by omega
        simp only [List.append_assoc, List.mem_append, List.mem_cons]
        right; left; left
        apply congrArg (msCloneL αs)
        rw [hhi_top_eq]
        have hlast_eq : (αs[(j_prev.val + 1) % αs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_prev.isLt)))[
            (αs[(j_prev.val + 1) % αs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_prev.isLt))).length - 1]'(by
              have h2 := (hArcProps ⟨(j_prev.val + 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j_prev.isLt)⟩).1
              dsimp only at h2
              omega) =
            (αs[j.val]'j.isLt)[(αs[j.val]'j.isLt).length - 1]'(by omega) := by
          exact congrArg (fun q : Fin αs.length =>
            (αs[q.val]'q.isLt)[(αs[q.val]'q.isLt).length - 1]'(by have := (hArcProps q).1; omega)) hj_nxt
        rw [hlast_eq]
        exact h_get_eq hk_last
  
  let F_slit : List (Finset (Fin n_slit)) := msSlitFinsetTris tris_K αs fan_L
  have h_pi_corner : ∀ (v : Fin n_V) (arr : Fin n_V × Fin n_V),
      π (msCorner αs fan_L v arr) = v := by
    intro v arr
    unfold msCorner
    dsimp only
    split
    · next s hfind =>
      have hs_eq := List.find?_some hfind
      rw [decide_eq_true_eq] at hs_eq
      dsimp only [π, msPi, Fin.natAdd]
      rw [dif_neg (by omega)]
      simpa [Nat.add_sub_cancel_left] using hs_eq.1
    · exact h_pi_cast v
  have h_tri_corner : ∀ τ ∈ tris_K, ∀ v w : Fin n_V,
      v ∈ combTriFinset τ → w ∈ combTriFinset τ → v ≠ w →
      ∃ arr ∈ combLinkArrows tris_K v,
        msCorner αs fan_L v arr ∈
          ({msCorner αs fan_L τ.1 (τ.2.1, τ.2.2),
            msCorner αs fan_L τ.2.1 (τ.2.2, τ.1),
            msCorner αs fan_L τ.2.2 (τ.1, τ.2.1)} : Finset (Fin n_slit)) ∧
        (arr.1 = w ∨ arr.2 = w) := by
    intro τ hτ v w hv hw hvw
    obtain ⟨hne12, hne23, hne31⟩ := h_tri_ne τ hτ
    simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv hw
    rcases hv with rfl | rfl | rfl
    · refine ⟨(τ.2.1, τ.2.2), ?_, Finset.mem_insert_self _ _, ?_⟩
      · unfold combLinkArrows; rw [List.mem_filterMap]
        exact ⟨τ, hτ, by rw [if_pos rfl]⟩
      · rcases hw with rfl | rfl | rfl
        · exact False.elim (hvw rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
    · refine ⟨(τ.2.2, τ.1), ?_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
      · unfold combLinkArrows; rw [List.mem_filterMap]
        exact ⟨τ, hτ, by rw [if_neg hne12.symm, if_pos rfl]⟩
      · rcases hw with rfl | rfl | rfl
        · exact Or.inr rfl
        · exact False.elim (hvw rfl)
        · exact Or.inl rfl
    · refine ⟨(τ.1, τ.2.1), ?_,
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
      · unfold combLinkArrows; rw [List.mem_filterMap]
        exact ⟨τ, hτ, by rw [if_neg hne31, if_neg hne23.symm, if_pos rfl]⟩
      · rcases hw with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hvw rfl)
  have h_corner_agree : ∀ (v w : Fin n_V),
      (¬ ∃ (j : Fin αs.length) (k : Fin ((αs[j.val]'j.isLt).length - 1)),
        ({v, w} : Finset (Fin n_V)) =
          {(αs[j.val]'j.isLt)[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
           (αs[j.val]'j.isLt)[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)}) →
      ∀ arr₁ ∈ combLinkArrows tris_K v, ∀ arr₂ ∈ combLinkArrows tris_K v,
        (arr₁.1 = w ∨ arr₁.2 = w) → (arr₂.1 = w ∨ arr₂.2 = w) →
        msCorner αs fan_L v arr₁ = msCorner αs fan_L v arr₂ := by
    intro v w h_not_slit arr₁ harr₁ arr₂ harr₂ hw₁ hw₂
    have h_arr_mem : ∀ (L : List (Fin n_V)) (a : Fin n_V × Fin n_V),
        a ∈ combLinFanArrows L → (a.1 = w ∨ a.2 = w) → w ∈ L := by
      intro L a ha hwa
      unfold combLinFanArrows at ha
      rw [List.mem_map] at ha
      obtain ⟨r, _, hr⟩ := ha
      rcases hwa with rfl | rfl
      · exact (congrArg Prod.fst hr) ▸ List.getElem_mem _
      · exact (congrArg Prod.snd hr) ▸ List.getElem_mem _
    have h_one_dir : ∀ (s : Fin sv.length), (sv[s.val]'s.isLt).2.2 = v →
        ∀ a b : Fin n_V × Fin n_V, b ∈ combLinkArrows tris_K v →
        (a.1 = w ∨ a.2 = w) → (b.1 = w ∨ b.2 = w) →
        a ∈ combLinFanArrows (fan_L (sv[s.val]'s.isLt).1 (sv[s.val]'s.isLt).2.1) →
        b ∈ combLinFanArrows (fan_L (sv[s.val]'s.isLt).1 (sv[s.val]'s.isLt).2.1) := by
      intro s hqv a b hb_link hwa hwb haL
      by_contra hb_notL
      obtain ⟨j, k, hsk⟩ := h_sv_unpack s
      rw [hsk] at hqv haL hb_notL
      dsimp only at hqv haL hb_notL
      obtain ⟨_, _, _, _, _, _, hperm_jk, _, _, _, _, hinter_jk⟩ := hFanSplit j k
      rw [hqv] at hperm_jk
      have hb_union := hperm_jk.mem_iff.mp hb_link
      rw [List.mem_append] at hb_union
      have hbR : b ∈ combLinFanArrows (fan_R j k.val) := hb_union.resolve_right hb_notL
      have hwR : w ∈ fan_R j k.val := h_arr_mem _ b hbR hwb
      have hwL : w ∈ fan_L j k.val := h_arr_mem _ a haL hwa
      rcases hinter_jk w hwR hwL with ⟨hk0, hwk_prev⟩ | ⟨hk1, hwk_nxt⟩
      · apply h_not_slit
        refine ⟨j, ⟨k.val - 1, by have := k.isLt; omega⟩, ?_⟩
        rw [Finset.pair_comm v w, hwk_prev, ← hqv]
        dsimp only
        congr 1; congr 1
        exact h_get_eq (by omega)
      · apply h_not_slit
        refine ⟨j, ⟨k.val, by omega⟩, ?_⟩
        rw [hwk_nxt, ← hqv]
    suffices hpred :
        (fun s : Fin sv.length =>
          let q := sv[s.val]'s.isLt
          decide (q.2.2 = v ∧ arr₁ ∈ combLinFanArrows (fan_L q.1 q.2.1))) =
        (fun s : Fin sv.length =>
          let q := sv[s.val]'s.isLt
          decide (q.2.2 = v ∧ arr₂ ∈ combLinFanArrows (fan_L q.1 q.2.1))) by
      unfold msCorner; dsimp only; rw [hpred]
    funext s
    dsimp only
    simp only [decide_eq_decide]
    exact ⟨fun ⟨hqv, h1⟩ => ⟨hqv, h_one_dir s hqv arr₁ arr₂ harr₂ hw₁ hw₂ h1⟩,
           fun ⟨hqv, h2⟩ => ⟨hqv, h_one_dir s hqv arr₂ arr₁ harr₁ hw₂ hw₁ h2⟩⟩
  
  refine ⟨fan_R, fan_L, hFanSplit, ?_, ?_, ?_, ?_, ?_⟩
  · 
    intro i
    obtain ⟨hlen4, hnd_base⟩ := hBaseStrip i
    have hmap_i := hStripMap i
    exact ⟨hlen4, hnd_base, hmap_i, List.Nodup.of_map π (hmap_i.symm ▸ hnd_base)⟩
  · 
    intro u j hv
    obtain ⟨hc, hcl⟩ := h_arc_place j (π u) hv
    rcases h_fiber u with ⟨_, hu_eq⟩ | ⟨_, hu_eq, _⟩
    · rw [hu_eq]; exact Or.inl hc
    · rw [hu_eq]; exact Or.inr hcl
  · 
    intro u₁ u₂ hne hpi
    change π u₁ = π u₂ at hpi
    rcases h_fiber u₁ with ⟨hu1, heq1⟩ | ⟨hu1, heq1, j, hj⟩
    · rcases h_fiber u₂ with ⟨_, heq2⟩ | ⟨_, heq2, j, hj⟩
      · exfalso; apply hne; rw [heq1, heq2, hpi]
      · rw [← hpi] at heq2 hj
        obtain ⟨hc, hcl⟩ := h_arc_place j (π u₁) hj
        exact ⟨j, hj, Or.inl ⟨heq1 ▸ hc, heq2 ▸ hcl⟩⟩
    · rcases h_fiber u₂ with ⟨_, heq2⟩ | ⟨_, heq2, _⟩
      · rw [← hpi] at heq2
        obtain ⟨hc, hcl⟩ := h_arc_place j (π u₁) hj
        exact ⟨j, hj, Or.inr ⟨heq2 ▸ hc, heq1 ▸ hcl⟩⟩
      · exfalso; apply hne; rw [heq1, heq2, hpi]
  · 
    intro u hbdry
    change π u ∈ c_bot ∨ π u ∈ c_top at hbdry
    rcases h_fiber u with ⟨_, hu_eq⟩ | ⟨_, hu_eq, j, hj⟩
    · rcases hbdry with hbot | htop
      · obtain ⟨i, r, hr, hget⟩ := h_cov_bot (π u) hbot
        refine ⟨i, ?_⟩
        rw [hu_eq]
        unfold msStripCycSlit
        dsimp only
        rw [h_coe_map, List.mem_append]; right
        rw [List.mem_map]
        exact ⟨r, List.mem_range.mpr hr, congrArg (Fin.castAdd M_cl) hget⟩
      · obtain ⟨i, r, hr, hget⟩ := h_cov_top (π u) htop
        by_cases hr0 : r = 0
        · subst hr0
          simp only [Nat.cast_zero, sub_zero] at hget
          let i_nxt : Fin αs.length :=
            ⟨(i.val + 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
          obtain ⟨_, _, _, _, _, _, hhi_top_eq⟩ := h_strip_gaps i
          have hmem_nxt : π u ∈ αs[i_nxt.val]'i_nxt.isLt := by
            rw [← hget, hhi_top_eq]; exact List.getElem_mem _
          exact ⟨i_nxt, hu_eq ▸ (h_arc_place i_nxt (π u) hmem_nxt).1⟩
        · refine ⟨i, ?_⟩
          rw [hu_eq]
          unfold msStripCycSlit
          dsimp only
          simp only [List.append_assoc, List.mem_append]
          right; right; left
          rw [List.mem_map]
          refine ⟨r - 1, List.mem_range.mpr (by omega), ?_⟩
          rw [show ((r - 1 + 1 : ℕ) : ℤ) = (r : ℤ) from by omega]
          exact congrArg (Fin.castAdd M_cl) hget
    · exact ⟨⟨(j.val + αs.length - 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩,
        hu_eq ▸ (h_arc_place j (π u) hj).2⟩
  · 
    intro f₁ hf₁ f₂ hf₂ hcard2 hlt2
    by_contra h_not_slit
    obtain ⟨x, y, hxy, hinter_eq⟩ := Finset.card_eq_two.mp hcard2
    have h_not_xy : ¬ ∃ (j : Fin αs.length) (k : Fin ((αs[j.val]'j.isLt).length - 1)),
        ({x, y} : Finset (Fin n_V)) =
          {(αs[j.val]'j.isLt)[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
           (αs[j.val]'j.isLt)[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)} := by
      rw [← hinter_eq]; exact h_not_slit
    have h_not_yx : ¬ ∃ (j : Fin αs.length) (k : Fin ((αs[j.val]'j.isLt).length - 1)),
        ({y, x} : Finset (Fin n_V)) =
          {(αs[j.val]'j.isLt)[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
           (αs[j.val]'j.isLt)[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)} := by
      rw [Finset.pair_comm y x]; exact h_not_xy
    unfold msSlitFinsetTris at hf₁ hf₂
    rw [List.mem_map] at hf₁ hf₂
    obtain ⟨τ₁, hτ₁, rfl⟩ := hf₁
    obtain ⟨τ₂, hτ₂, rfl⟩ := hf₂
    have himg1 : ({msCorner αs fan_L τ₁.1 (τ₁.2.1, τ₁.2.2),
        msCorner αs fan_L τ₁.2.1 (τ₁.2.2, τ₁.1),
        msCorner αs fan_L τ₁.2.2 (τ₁.1, τ₁.2.1)} : Finset (Fin n_slit)).image π =
        combTriFinset τ₁ := by
      simp only [Finset.image_insert, Finset.image_singleton, h_pi_corner, combTriFinset]
    have himg2 : ({msCorner αs fan_L τ₂.1 (τ₂.2.1, τ₂.2.2),
        msCorner αs fan_L τ₂.2.1 (τ₂.2.2, τ₂.1),
        msCorner αs fan_L τ₂.2.2 (τ₂.1, τ₂.2.1)} : Finset (Fin n_slit)).image π =
        combTriFinset τ₂ := by
      simp only [Finset.image_insert, Finset.image_singleton, h_pi_corner, combTriFinset]
    rw [himg1, himg2] at hinter_eq
    have hx_mem : x ∈ combTriFinset τ₁ ∩ combTriFinset τ₂ := by
      rw [hinter_eq]; exact Finset.mem_insert_self _ _
    have hy_mem : y ∈ combTriFinset τ₁ ∩ combTriFinset τ₂ := by
      rw [hinter_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [Finset.mem_inter] at hx_mem hy_mem
    obtain ⟨a1x, ha1x, hmem1x, hw1x⟩ := h_tri_corner τ₁ hτ₁ x y hx_mem.1 hy_mem.1 hxy
    obtain ⟨a2x, ha2x, hmem2x, hw2x⟩ := h_tri_corner τ₂ hτ₂ x y hx_mem.2 hy_mem.2 hxy
    have heq_x := h_corner_agree x y h_not_xy a1x ha1x a2x ha2x hw1x hw2x
    set ux := msCorner αs fan_L x a1x
    have hux_inter : ux ∈ ({msCorner αs fan_L τ₁.1 (τ₁.2.1, τ₁.2.2),
        msCorner αs fan_L τ₁.2.1 (τ₁.2.2, τ₁.1),
        msCorner αs fan_L τ₁.2.2 (τ₁.1, τ₁.2.1)} : Finset (Fin n_slit)) ∩
        {msCorner αs fan_L τ₂.1 (τ₂.2.1, τ₂.2.2),
         msCorner αs fan_L τ₂.2.1 (τ₂.2.2, τ₂.1),
         msCorner αs fan_L τ₂.2.2 (τ₂.1, τ₂.2.1)} :=
      Finset.mem_inter.mpr ⟨hmem1x, heq_x ▸ hmem2x⟩
    obtain ⟨a1y, ha1y, hmem1y, hw1y⟩ := h_tri_corner τ₁ hτ₁ y x hy_mem.1 hx_mem.1 hxy.symm
    obtain ⟨a2y, ha2y, hmem2y, hw2y⟩ := h_tri_corner τ₂ hτ₂ y x hy_mem.2 hx_mem.2 hxy.symm
    have heq_y := h_corner_agree y x h_not_yx a1y ha1y a2y ha2y hw1y hw2y
    set uy := msCorner αs fan_L y a1y
    have huy_inter : uy ∈ ({msCorner αs fan_L τ₁.1 (τ₁.2.1, τ₁.2.2),
        msCorner αs fan_L τ₁.2.1 (τ₁.2.2, τ₁.1),
        msCorner αs fan_L τ₁.2.2 (τ₁.1, τ₁.2.1)} : Finset (Fin n_slit)) ∩
        {msCorner αs fan_L τ₂.1 (τ₂.2.1, τ₂.2.2),
         msCorner αs fan_L τ₂.2.1 (τ₂.2.2, τ₂.1),
         msCorner αs fan_L τ₂.2.2 (τ₂.1, τ₂.2.1)} :=
      Finset.mem_inter.mpr ⟨hmem1y, heq_y ▸ hmem2y⟩
    have hux_ne_uy : ux ≠ uy := by
      intro huv
      apply hxy
      calc x = π ux := (h_pi_corner x a1x).symm
        _ = π uy := congrArg π huv
        _ = y := h_pi_corner y a1y
    have hsub : ({ux, uy} : Finset (Fin n_slit)) ⊆ _ :=
      Finset.insert_subset_iff.mpr ⟨hux_inter, Finset.singleton_subset_iff.mpr huy_inter⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_pair hux_ne_uy] at hcard_le
    exact Nat.lt_irrefl 2 (Nat.lt_of_le_of_lt hcard_le hlt2)


theorem ori_comb_surf2_finset_links_bdry_and_euler (M : ℕ) (T : List (CombTri M))
    (hT_ne : T ≠ [])
    (hMap_nodup : (T.map combTriFinset).Nodup)
    (hCard3 : ∀ t ∈ T, (combTriFinset t).card = 3)
    (hDir_nodup : (combDirEdges T).Nodup)
    (hFans : ∀ v : Fin M,
      (∃ t ∈ T, v ∈ combTriFinset t) ∧ IsValidCombFan (combLinkArrows T v) v) :
    let F : List (Finset (Fin M)) := T.map combTriFinset
    F ≠ [] ∧
    F.Nodup ∧
    (∀ f ∈ F, f.card = 3) ∧
    surf2Verts M F = Finset.univ ∧
    (∀ e ∈ surf2Edges M F,
      (F.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (F.filter (fun f => decide (e ⊆ f))).length = 2) ∧
    (∀ a b : Fin M,
      ({a, b} : Finset (Fin M)) ∈ surf2BdryEdges M F ↔
        (a, b) ∈ combBdryEdges T ∨ (b, a) ∈ combBdryEdges T) ∧
    (∀ e ∈ surf2BdryEdges M F, ∃ d ∈ combBdryEdges T, e = {d.1, d.2}) ∧
    (∀ v ∈ surf2Verts M F,
      let lkEdges := (F.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges M F, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges M F, v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
    2 * (((surf2Verts M F).card : ℤ) - ((surf2Edges M F).card : ℤ) + (F.length : ℤ)) =
      2 * (M : ℤ) - (T.length : ℤ) - ((combBdryEdges T).length : ℤ) :=
by
  let F : List (Finset (Fin M)) := T.map combTriFinset
  have hF_ne : F ≠ [] := fun h => hT_ne (List.map_eq_nil_iff.mp h)
  have hF_nodup : F.Nodup := hMap_nodup
  have hT_nodup : T.Nodup := List.Nodup.of_map combTriFinset hMap_nodup
  have hF_card3 : ∀ f ∈ F, f.card = 3 := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
    exact hCard3 t ht
  have hVerts : surf2Verts M F = Finset.univ := by
    ext v
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨t, ht, hvt⟩ := (hFans v).1
    exact ⟨combTriFinset t, List.mem_map.mpr ⟨t, ht, rfl⟩, hvt⟩
  have hCard3Dist : ∀ t : CombTri M,
      (combTriFinset t).card = 3 → t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t hc
    change ({t.1, t.2.1, t.2.2} : Finset (Fin M)).card = 3 at hc
    refine ⟨?_, ?_, ?_⟩
    · intro h
      rw [h, Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)] at hc
      have hle := Finset.card_insert_le t.2.1 ({t.2.2} : Finset (Fin M))
      rw [Finset.card_singleton] at hle
      omega
    · intro h
      rw [h, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at hc
      have hle := Finset.card_insert_le t.1 ({t.2.2} : Finset (Fin M))
      rw [Finset.card_singleton] at hle
      omega
    · intro h
      rw [h, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))] at hc
      have hle := Finset.card_insert_le t.2.1 ({t.1} : Finset (Fin M))
      rw [Finset.card_singleton] at hle
      omega
  have hTriDist : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 :=
    fun t ht => hCard3Dist t (hCard3 t ht)
  let triDir : CombTri M → List (Fin M × Fin M) :=
    fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
  have hDirNe : ∀ d ∈ combDirEdges T, d.1 ≠ d.2 := by
    intro d hd
    rcases List.mem_flatMap.mp hd with ⟨t, ht, hdt⟩
    obtain ⟨h12, h23, h31⟩ := hTriDist t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdt
    rcases hdt with rfl | rfl | rfl
    · exact h12
    · exact h23
    · exact h31
  have hMemCombBdry : ∀ d : Fin M × Fin M,
      d ∈ combBdryEdges T ↔ d ∈ combDirEdges T ∧ (d.2, d.1) ∉ combDirEdges T := by
    intro d
    simp [combBdryEdges]
  have hTriPairIff : ∀ t ∈ T, ∀ a b : Fin M, a ≠ b →
      (({a, b} : Finset (Fin M)) ⊆ combTriFinset t ↔
        (a, b) ∈ triDir t ∨ (b, a) ∈ triDir t) := by
    intro t _ a b hab
    constructor
    · intro hsub
      have ha : a ∈ combTriFinset t := hsub (Finset.mem_insert_self a {b})
      have hb : b ∈ combTriFinset t :=
        hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · left; simp [triDir]
      · right; simp [triDir]
      · right; simp [triDir]
      · exact absurd rfl hab
      · left; simp [triDir]
      · left; simp [triDir]
      · right; simp [triDir]
      · exact absurd rfl hab
    · intro hdir
      simp only [triDir, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hdir
      rcases hdir with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        · intro x hx
          simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> tauto
  have hTriNotBoth : ∀ t ∈ T, ∀ a b : Fin M,
      ¬ ((a, b) ∈ triDir t ∧ (b, a) ∈ triDir t) := by
    intro t ht a b ⟨h1, h2⟩
    obtain ⟨h12, h23, h31⟩ := hTriDist t ht
    simp only [triDir, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact h12 hB
    · exact h31 hB.symm
    · exact h23 hA
    · exact h31 hA
    · exact h23 hB
    · exact h12 hB.symm
    · exact h23 hB.symm
    · exact h12 hA
    · exact h31 hA.symm
  have hUniqueTriOfDir : ∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ d : Fin M × Fin M,
      d ∈ triDir t₁ → d ∈ triDir t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ d hd₁ hd₂
    have hPairDisj := (List.nodup_flatMap.mp hDir_nodup).2
    rcases List.mem_iff_getElem.mp ht₁ with ⟨idx₁, hidx₁, rfl⟩
    rcases List.mem_iff_getElem.mp ht₂ with ⟨idx₂, hidx₂, rfl⟩
    by_cases hEqIdx : idx₁ = idx₂
    · subst hEqIdx; rfl
    · exfalso
      rcases Nat.lt_or_gt_of_ne hEqIdx with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hPairDisj idx₁ idx₂ hidx₁ hidx₂ hlt) hd₁ hd₂
      · exact (List.pairwise_iff_getElem.mp hPairDisj idx₂ idx₁ hidx₂ hidx₁ hgt) hd₂ hd₁
  have hMultLen : ∀ e : Finset (Fin M),
      (F.filter (fun f => decide (e ⊆ f))).length =
        ((T.filter (fun t => decide (e ⊆ combTriFinset t))).toFinset).card := by
    intro e
    have hfm : F.filter (fun f => decide (e ⊆ f)) =
        (T.filter (fun t => decide (e ⊆ combTriFinset t))).map combTriFinset :=
      List.filter_map
    rw [hfm, List.length_map, ← List.toFinset_card_of_nodup (hT_nodup.filter _)]
  have hCase00 : ∀ a b : Fin M, a ≠ b →
      (a, b) ∉ combDirEdges T → (b, a) ∉ combDirEdges T →
      ¬ ∃ f ∈ F, ({a, b} : Finset (Fin M)) ⊆ f := by
    rintro a b hab h1 h2 ⟨f, hf, hsub⟩
    rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
    rcases (hTriPairIff t ht a b hab).mp hsub with hab_t | hba_t
    · exact h1 (List.mem_flatMap.mpr ⟨t, ht, hab_t⟩)
    · exact h2 (List.mem_flatMap.mpr ⟨t, ht, hba_t⟩)
  have hCase10 : ∀ a b : Fin M, a ≠ b →
      (a, b) ∈ combDirEdges T → (b, a) ∉ combDirEdges T →
      (∃ f ∈ F, ({a, b} : Finset (Fin M)) ⊆ f) ∧
      (F.filter (fun f => decide (({a, b} : Finset (Fin M)) ⊆ f))).length = 1 := by
    intro a b hab h1 h2
    rcases List.mem_flatMap.mp h1 with ⟨t₁, ht₁, hab_t₁⟩
    have hsub₁ : ({a, b} : Finset (Fin M)) ⊆ combTriFinset t₁ :=
      (hTriPairIff t₁ ht₁ a b hab).mpr (Or.inl hab_t₁)
    refine ⟨⟨combTriFinset t₁, List.mem_map.mpr ⟨t₁, ht₁, rfl⟩, hsub₁⟩, ?_⟩
    rw [hMultLen]
    have hEqSet : (T.filter (fun t => decide (({a, b} : Finset (Fin M)) ⊆ combTriFinset t))).toFinset =
        {t₁} := by
      ext t
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hsub⟩
        rcases (hTriPairIff t ht a b hab).mp hsub with hab_t | hba_t
        · exact hUniqueTriOfDir t ht t₁ ht₁ (a, b) hab_t hab_t₁
        · exact False.elim (h2 (List.mem_flatMap.mpr ⟨t, ht, hba_t⟩))
      · rintro rfl
        exact ⟨ht₁, hsub₁⟩
    rw [hEqSet, Finset.card_singleton]
  have hCase01 : ∀ a b : Fin M, a ≠ b →
      (a, b) ∉ combDirEdges T → (b, a) ∈ combDirEdges T →
      (∃ f ∈ F, ({a, b} : Finset (Fin M)) ⊆ f) ∧
      (F.filter (fun f => decide (({a, b} : Finset (Fin M)) ⊆ f))).length = 1 := by
    intro a b hab h1 h2
    rw [Finset.pair_comm a b]
    exact hCase10 b a hab.symm h2 h1
  have hCase11 : ∀ a b : Fin M, a ≠ b →
      (a, b) ∈ combDirEdges T → (b, a) ∈ combDirEdges T →
      (F.filter (fun f => decide (({a, b} : Finset (Fin M)) ⊆ f))).length = 2 := by
    intro a b hab h1 h2
    rcases List.mem_flatMap.mp h1 with ⟨t₁, ht₁, hab_t₁⟩
    rcases List.mem_flatMap.mp h2 with ⟨t₂, ht₂, hba_t₂⟩
    have ht12 : t₁ ≠ t₂ := by
      rintro rfl
      exact hTriNotBoth t₁ ht₁ a b ⟨hab_t₁, hba_t₂⟩
    have hsub₁ : ({a, b} : Finset (Fin M)) ⊆ combTriFinset t₁ :=
      (hTriPairIff t₁ ht₁ a b hab).mpr (Or.inl hab_t₁)
    have hsub₂ : ({a, b} : Finset (Fin M)) ⊆ combTriFinset t₂ :=
      (hTriPairIff t₂ ht₂ a b hab).mpr (Or.inr hba_t₂)
    rw [hMultLen]
    have hEqSet : (T.filter (fun t => decide (({a, b} : Finset (Fin M)) ⊆ combTriFinset t))).toFinset =
        {t₁, t₂} := by
      ext t
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hsub⟩
        rcases (hTriPairIff t ht a b hab).mp hsub with hab_t | hba_t
        · left; exact hUniqueTriOfDir t ht t₁ ht₁ (a, b) hab_t hab_t₁
        · right; exact hUniqueTriOfDir t ht t₂ ht₂ (b, a) hba_t hba_t₂
      · rintro (rfl | rfl)
        · exact ⟨ht₁, hsub₁⟩
        · exact ⟨ht₂, hsub₂⟩
    rw [hEqSet, Finset.card_pair ht12]
  have hMult : ∀ e ∈ surf2Edges M F,
      (F.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (F.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨he_card2, hex⟩
    rcases Finset.card_eq_two.mp he_card2 with ⟨a, b, hab, rfl⟩
    by_cases h1 : (a, b) ∈ combDirEdges T <;> by_cases h2 : (b, a) ∈ combDirEdges T
    · right; exact hCase11 a b hab h1 h2
    · left; exact (hCase10 a b hab h1 h2).2
    · left; exact (hCase01 a b hab h1 h2).2
    · exact False.elim (hCase00 a b hab h1 h2 hex)
  have hBdryIff : ∀ a b : Fin M,
      ({a, b} : Finset (Fin M)) ∈ surf2BdryEdges M F ↔
        (a, b) ∈ combBdryEdges T ∨ (b, a) ∈ combBdryEdges T := by
    intro a b
    by_cases hab : a = b
    · subst hab
      constructor
      · intro hmem
        have hc2 : (({a, a} : Finset (Fin M))).card = 2 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2.1
        rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self a), Finset.card_singleton] at hc2
        omega
      · rintro (hb | hb)
        · exact absurd rfl (hDirNe (a, a) ((hMemCombBdry (a, a)).mp hb).1)
        · exact absurd rfl (hDirNe (a, a) ((hMemCombBdry (a, a)).mp hb).1)
    · simp only [surf2BdryEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.card_pair hab, hMemCombBdry]
      by_cases h1 : (a, b) ∈ combDirEdges T <;> by_cases h2 : (b, a) ∈ combDirEdges T
      · have hm2 := hCase11 a b hab h1 h2
        simp [h1, h2, hm2]
      · obtain ⟨hex, hm1⟩ := hCase10 a b hab h1 h2
        simp [h1, h2, hex, hm1]
      · obtain ⟨hex, hm1⟩ := hCase01 a b hab h1 h2
        simp [h1, h2, hex, hm1]
      · have hno := hCase00 a b hab h1 h2
        simp [h1, h2, hno]
  have hBdryEx : ∀ e ∈ surf2BdryEdges M F, ∃ d ∈ combBdryEdges T, e = {d.1, d.2} := by
    intro e he
    have he_card2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
    rcases Finset.card_eq_two.mp he_card2 with ⟨a, b, _, rfl⟩
    rcases (hBdryIff a b).mp he with hab_b | hba_b
    · exact ⟨(a, b), hab_b, rfl⟩
    · exact ⟨(b, a), hba_b, Finset.pair_comm a b⟩
  have hBdryCard : (surf2BdryEdges M F).card = (combBdryEdges T).length := by
    let B_dir := (combBdryEdges T).toFinset
    let φ : Fin M × Fin M → Finset (Fin M) := fun d => {d.1, d.2}
    have hB_nodup : (combBdryEdges T).Nodup := hDir_nodup.filter _
    have hImg : B_dir.image φ = surf2BdryEdges M F := by
      ext e
      simp only [B_dir, φ, Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨d, hd, rfl⟩
        exact (hBdryIff d.1 d.2).mpr (Or.inl hd)
      · intro he
        obtain ⟨d, hd, rfl⟩ := hBdryEx e he
        exact ⟨d, hd, rfl⟩
    have hInj : Set.InjOn φ (B_dir : Set (Fin M × Fin M)) := by
      intro d₁ hd₁ d₂ hd₂ hEq
      have hd₁_b : d₁ ∈ combBdryEdges T := List.mem_toFinset.mp hd₁
      have hd₂_b : d₂ ∈ combBdryEdges T := List.mem_toFinset.mp hd₂
      obtain ⟨hd₁_dir, hd₁_nrev⟩ := (hMemCombBdry d₁).mp hd₁_b
      obtain ⟨hd₂_dir, _⟩ := (hMemCombBdry d₂).mp hd₂_b
      have hne₂ : d₂.1 ≠ d₂.2 := hDirNe d₂ hd₂_dir
      have hm1 : d₂.1 ∈ ({d₁.1, d₁.2} : Finset (Fin M)) := by
        rw [show ({d₁.1, d₁.2} : Finset (Fin M)) = φ d₁ from rfl, hEq]
        exact Finset.mem_insert_self d₂.1 {d₂.2}
      have hm2 : d₂.2 ∈ ({d₁.1, d₁.2} : Finset (Fin M)) := by
        rw [show ({d₁.1, d₁.2} : Finset (Fin M)) = φ d₁ from rfl, hEq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d₂.2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h21 | h21 <;> rcases hm2 with h22 | h22
      · exact False.elim (hne₂ (h21.trans h22.symm))
      · exact Prod.ext h21.symm h22.symm
      · exfalso
        have hswap : (d₁.2, d₁.1) = d₂ := Prod.ext h21.symm h22.symm
        rw [hswap] at hd₁_nrev
        exact hd₁_nrev hd₂_dir
      · exact False.elim (hne₂ (h21.trans h22.symm))
    rw [← hImg, Finset.card_image_of_injOn hInj, List.toFinset_card_of_nodup hB_nodup]
  have hLkEq : ∀ (v : Fin M) (L : List (CombTri M)),
      (∀ t ∈ L, (combTriFinset t).card = 3) →
      (((L.map combTriFinset).filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})) =
        (combLinkArrows L v).map (fun p => ({p.1, p.2} : Finset (Fin M))) := by
    intro v L
    let arrowFn : CombTri M → Option (Fin M × Fin M) := fun t =>
      if v = t.1 then some (t.2.1, t.2.2)
      else if v = t.2.1 then some (t.2.2, t.1)
      else if v = t.2.2 then some (t.1, t.2.1)
      else none
    induction L with
    | nil =>
      intro _
      rfl
    | cons t ts ih =>
      intro hC3
      obtain ⟨h12, h23, h31⟩ := hCard3Dist t (hC3 t (List.mem_cons.mpr (Or.inl rfl)))
      have ih_ts := ih (fun t' ht' => hC3 t' (List.mem_cons.mpr (Or.inr ht')))
      by_cases hv1 : v = t.1
      · subst hv1
        have hmem : t.1 ∈ combTriFinset t := by simp [combTriFinset]
        have hdec : decide (t.1 ∈ combTriFinset t) = true := decide_eq_true hmem
        have hf : arrowFn t = some (t.2.1, t.2.2) := by simp [arrowFn]
        have hsdiff : combTriFinset t \ {t.1} = ({t.2.1, t.2.2} : Finset (Fin M)) := by
          ext x
          simp only [combTriFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact absurd rfl hne
            · left; rfl
            · right; rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), h12.symm⟩
            · exact ⟨Or.inr (Or.inr rfl), h31⟩
        simp only [List.map_cons, List.filter_cons, hdec, ↓reduceIte]
        rw [show combLinkArrows (t :: ts) t.1 = (t :: ts).filterMap arrowFn from rfl,
          List.filterMap_cons_some hf, List.map_cons, hsdiff, ih_ts]
        rfl
      · by_cases hv2 : v = t.2.1
        · subst hv2
          have hmem : t.2.1 ∈ combTriFinset t := by simp [combTriFinset]
          have hdec : decide (t.2.1 ∈ combTriFinset t) = true := decide_eq_true hmem
          have hf : arrowFn t = some (t.2.2, t.1) := by simp [arrowFn, hv1]
          have hsdiff : combTriFinset t \ {t.2.1} = ({t.2.2, t.1} : Finset (Fin M)) := by
            ext x
            simp only [combTriFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hne⟩
              · right; rfl
              · exact absurd rfl hne
              · left; rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr rfl), h23.symm⟩
              · exact ⟨Or.inl rfl, h12⟩
          simp only [List.map_cons, List.filter_cons, hdec, ↓reduceIte]
          rw [show combLinkArrows (t :: ts) t.2.1 = (t :: ts).filterMap arrowFn from rfl,
            List.filterMap_cons_some hf, List.map_cons, hsdiff, ih_ts]
          rfl
        · by_cases hv3 : v = t.2.2
          · subst hv3
            have hmem : t.2.2 ∈ combTriFinset t := by simp [combTriFinset]
            have hdec : decide (t.2.2 ∈ combTriFinset t) = true := decide_eq_true hmem
            have hf : arrowFn t = some (t.1, t.2.1) := by simp [arrowFn, hv1, hv2]
            have hsdiff : combTriFinset t \ {t.2.2} = ({t.1, t.2.1} : Finset (Fin M)) := by
              ext x
              simp only [combTriFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, hne⟩
                · left; rfl
                · right; rfl
                · exact absurd rfl hne
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, h31.symm⟩
                · exact ⟨Or.inr (Or.inl rfl), h23⟩
            simp only [List.map_cons, List.filter_cons, hdec, ↓reduceIte]
            rw [show combLinkArrows (t :: ts) t.2.2 = (t :: ts).filterMap arrowFn from rfl,
              List.filterMap_cons_some hf, List.map_cons, hsdiff, ih_ts]
            rfl
          · have hnmem : v ∉ combTriFinset t := by
              simp [combTriFinset, hv1, hv2, hv3]
            have hdec : decide (v ∈ combTriFinset t) = false := decide_eq_false hnmem
            have hf : arrowFn t = none := by simp [arrowFn, hv1, hv2, hv3]
            simp only [List.map_cons, List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte]
            rw [show combLinkArrows (t :: ts) v = (t :: ts).filterMap arrowFn from rfl,
              List.filterMap_cons_none hf]
            exact ih_ts
  have hOutIff : ∀ v w : Fin M,
      (v, w) ∈ combDirEdges T ↔ ∃ q : Fin M, (w, q) ∈ combLinkArrows T v := by
    intro v w
    constructor
    · intro h
      rcases List.mem_flatMap.mp h with ⟨t, ht, hmem⟩
      obtain ⟨h12, h23, h31⟩ := hTriDist t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨t.2.2, by simp only [combLinkArrows, List.mem_filterMap]; exact ⟨t, ht, by simp⟩⟩
      · exact ⟨t.1, by simp only [combLinkArrows, List.mem_filterMap]; exact ⟨t, ht, by simp [h12.symm]⟩⟩
      · exact ⟨t.2.1, by simp only [combLinkArrows, List.mem_filterMap]; exact ⟨t, ht, by simp [h31, h23.symm]⟩⟩
    · rintro ⟨q, hq⟩
      simp only [combLinkArrows, List.mem_filterMap] at hq
      rcases hq with ⟨t, ht, hif⟩
      by_cases hv1 : v = t.1
      · subst hv1
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hif
        rcases hif with ⟨rfl, rfl⟩
        exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
      · by_cases hv2 : v = t.2.1
        · subst hv2
          simp only [hv1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hif
          rcases hif with ⟨rfl, rfl⟩
          exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
        · by_cases hv3 : v = t.2.2
          · subst hv3
            simp only [hv1, hv2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hif
            rcases hif with ⟨rfl, rfl⟩
            exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
          · simp only [hv1, hv2, hv3, ↓reduceIte] at hif
            cases hif
  have hInIff : ∀ v w : Fin M,
      (w, v) ∈ combDirEdges T ↔ ∃ p : Fin M, (p, w) ∈ combLinkArrows T v := by
    intro v w
    constructor
    · intro h
      rcases List.mem_flatMap.mp h with ⟨t, ht, hmem⟩
      obtain ⟨h12, h23, h31⟩ := hTriDist t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨t.2.2, by simp only [combLinkArrows, List.mem_filterMap]; exact ⟨t, ht, by simp [h12.symm]⟩⟩
      · exact ⟨t.1, by simp only [combLinkArrows, List.mem_filterMap]; exact ⟨t, ht, by simp [h31, h23.symm]⟩⟩
      · exact ⟨t.2.1, by simp only [combLinkArrows, List.mem_filterMap]; exact ⟨t, ht, by simp⟩⟩
    · rintro ⟨p, hp⟩
      simp only [combLinkArrows, List.mem_filterMap] at hp
      rcases hp with ⟨t, ht, hif⟩
      by_cases hv1 : v = t.1
      · subst hv1
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hif
        rcases hif with ⟨rfl, rfl⟩
        exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
      · by_cases hv2 : v = t.2.1
        · subst hv2
          simp only [hv1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hif
          rcases hif with ⟨rfl, rfl⟩
          exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
        · by_cases hv3 : v = t.2.2
          · subst hv3
            simp only [hv1, hv2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hif
            rcases hif with ⟨rfl, rfl⟩
            exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
          · simp only [hv1, hv2, hv3, ↓reduceIte] at hif
            cases hif
  have hVertBdryIff : ∀ v : Fin M,
      (∃ e ∈ surf2BdryEdges M F, v ∈ e) ↔
        ∃ w : Fin M, (v, w) ∈ combBdryEdges T ∨ (w, v) ∈ combBdryEdges T := by
    intro v
    constructor
    · rintro ⟨e, he, hve⟩
      have he_card2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
      rcases Finset.card_eq_two.mp he_card2 with ⟨a, b, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with rfl | rfl
      · exact ⟨b, (hBdryIff v b).mp he⟩
      · rw [Finset.pair_comm a v] at he
        exact ⟨a, (hBdryIff v a).mp he⟩
    · rintro ⟨w, hvw⟩
      exact ⟨{v, w}, (hBdryIff v w).mpr hvw, Finset.mem_insert_self v {w}⟩
  have hConnOfChain : ∀ (lkVerts : Finset (Fin M)) (lkEdges : List (Finset (Fin M)))
      (us : List (Fin M)),
      2 ≤ us.length →
      (∀ u : Fin M, u ∈ lkVerts ↔ u ∈ us) →
      (∀ (k : ℕ) (hk1 : k + 1 < us.length),
        ({us[k]'(Nat.lt_of_succ_lt hk1), us[k + 1]'hk1} : Finset (Fin M)) ∈ lkEdges) →
      IsSimpleGraphConn lkVerts lkEdges := by
    intro lkVerts lkEdges us hLen2 hMemV hAdj
    let R_lk : Fin M → Fin M → Prop := fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c
    have hSym : ∀ {a b : Fin M}, Relation.ReflTransGen R_lk a b → Relation.ReflTransGen R_lk b a := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨c, hc, h1, h2⟩
        exact (Relation.ReflTransGen.single ⟨c, hc, h2, h1⟩).trans ih
    have hPos : 0 < us.length := by omega
    have hPath : ∀ (k : ℕ) (hk : k < us.length),
        Relation.ReflTransGen R_lk (us[0]'hPos) (us[k]'hk) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk1
        refine Relation.ReflTransGen.tail (ih (Nat.lt_of_succ_lt hk1)) ?_
        exact ⟨{us[k]'(Nat.lt_of_succ_lt hk1), us[k + 1]'hk1}, hAdj k hk1,
          Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    refine ⟨⟨us[0]'hPos, (hMemV _).mpr (List.getElem_mem hPos)⟩, ?_⟩
    intro u hu w hw
    rcases List.mem_iff_getElem.mp ((hMemV u).mp hu) with ⟨ku, hku, rfl⟩
    rcases List.mem_iff_getElem.mp ((hMemV w).mp hw) with ⟨kw, hkw, rfl⟩
    exact (hSym (hPath ku hku)).trans (hPath kw hkw)
  have hLinks : ∀ v ∈ surf2Verts M F,
      let lkEdges := (F.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges M F, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges M F, v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v _
    let lkEdges := (F.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    have hLk_eq : lkEdges =
        (combLinkArrows T v).map (fun p => ({p.1, p.2} : Finset (Fin M))) :=
      hLkEq v T hCard3
    obtain ⟨us, hNodup, _, hBranches⟩ := (hFans v).2
    let L : ℕ := us.length
    have hGetEq : ∀ (a b : ℕ) (ha : a < us.length) (hb : b < us.length),
        a = b → us[a]'ha = us[b]'hb := by
      intro a b _ _ hab
      subst hab
      rfl
    rcases hBranches with ⟨hL3, hPermCyc⟩ | ⟨hL2, hPermLin⟩
    · let g_cyc : Fin L → Finset (Fin M) := fun i =>
        {us[i.val]'i.isLt, us[(i.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}
      let mCyc := (List.finRange L).map fun i =>
        (us[i.val]'i.isLt, us[(i.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
      let mEdges : List (Finset (Fin M)) := (List.finRange L).map g_cyc
      have hPermE : lkEdges.Perm mEdges := by
        rw [hLk_eq]
        have h1 := hPermCyc.map (fun p : Fin M × Fin M => ({p.1, p.2} : Finset (Fin M)))
        rw [List.map_map] at h1
        exact h1
      have hPredSucc : ∀ (k : ℕ), k < L → ((k + L - 1) % L + 1) % L = k := by
        intro k hk
        by_cases hk0 : k = 0
        · subst hk0
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
            show L - 1 + 1 = L from by omega, Nat.mod_self]
        · have h1 : k + L - 1 = (k - 1) + L := by omega
          have hm1 : (k - 1) % L = k - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, Nat.add_mod_right, hm1,
            show k - 1 + 1 = k from by omega, Nat.mod_eq_of_lt hk]
      have hNotBdry : ¬ ∃ e ∈ surf2BdryEdges M F, v ∈ e := by
        rw [hVertBdryIff v]
        rintro ⟨w, hvw_b | hwv_b⟩
        · obtain ⟨hvw_d, hwv_nd⟩ := (hMemCombBdry (v, w)).mp hvw_b
          rcases (hOutIff v w).mp hvw_d with ⟨q, hwq⟩
          have hwq_m : (w, q) ∈ mCyc := hPermCyc.mem_iff.mp hwq
          rcases List.mem_map.mp hwq_m with ⟨i, _, hEq⟩
          have hw_us : w ∈ us := by
            rcases Prod.mk.inj hEq with ⟨hw_eq, _⟩
            rw [← hw_eq]
            exact List.getElem_mem i.isLt
          rcases List.mem_iff_getElem.mp hw_us with ⟨k, hk, rfl⟩
          let j : Fin L := ⟨(k + L - 1) % L, Nat.mod_lt _ (by omega)⟩
          have hj_mem : (us[j.val]'j.isLt, us[k]'hk) ∈ mCyc :=
            List.mem_map.mpr ⟨j, List.mem_finRange j, Prod.ext rfl (hGetEq _ _ _ _ (hPredSucc k hk))⟩
          exact hwv_nd ((hInIff v (us[k]'hk)).mpr ⟨us[j.val]'j.isLt, hPermCyc.symm.mem_iff.mp hj_mem⟩)
        · obtain ⟨hwv_d, hvw_nd⟩ := (hMemCombBdry (w, v)).mp hwv_b
          rcases (hInIff v w).mp hwv_d with ⟨p, hpw⟩
          have hpw_m : (p, w) ∈ mCyc := hPermCyc.mem_iff.mp hpw
          rcases List.mem_map.mp hpw_m with ⟨i, _, hEq⟩
          have hw_us : w ∈ us := by
            rcases Prod.mk.inj hEq with ⟨_, hw_eq⟩
            rw [← hw_eq]
            exact List.getElem_mem _
          rcases List.mem_iff_getElem.mp hw_us with ⟨k, hk, rfl⟩
          let i₀ : Fin L := ⟨k, hk⟩
          have hi_mem : (us[k]'hk, us[(k + 1) % L]'(Nat.mod_lt _ (by omega))) ∈ mCyc :=
            List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩
          exact hvw_nd ((hOutIff v (us[k]'hk)).mpr
            ⟨us[(k + 1) % L]'(Nat.mod_lt _ (by omega)), hPermCyc.symm.mem_iff.mp hi_mem⟩)
      have hMemVerts : ∀ u : Fin M, u ∈ lkVerts ↔ u ∈ us := by
        intro u
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s, hs, hus⟩
          have hs_m : s ∈ mEdges := hPermE.mem_iff.mp hs
          rcases List.mem_map.mp hs_m with ⟨i, _, rfl⟩
          simp only [g_cyc, Finset.mem_insert, Finset.mem_singleton] at hus
          rcases hus with rfl | rfl <;> exact List.getElem_mem _
        · intro hu
          rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
          let i₀ : Fin L := ⟨k, hk⟩
          exact ⟨g_cyc i₀, hPermE.symm.mem_iff.mp (List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩),
            Finset.mem_insert_self _ _⟩
      have hChainAdj : ∀ (k : ℕ) (hk1 : k + 1 < L),
          ({us[k]'(Nat.lt_of_succ_lt hk1), us[k + 1]'hk1} : Finset (Fin M)) ∈ lkEdges := by
        intro k hk1
        let i₀ : Fin L := ⟨k, Nat.lt_of_succ_lt hk1⟩
        have hEqG : g_cyc i₀ = {us[k]'(Nat.lt_of_succ_lt hk1), us[k + 1]'hk1} := by
          dsimp only [g_cyc, i₀]
          rw [hGetEq _ _ _ _ (Nat.mod_eq_of_lt hk1)]
        rw [← hEqG]
        exact hPermE.symm.mem_iff.mp (List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩)
      have hConn : IsSimpleGraphConn lkVerts lkEdges :=
        hConnOfChain lkVerts lkEdges us (by omega) hMemVerts hChainAdj
      have hDeg2 : ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro u hu
        rcases List.mem_iff_getElem.mp ((hMemVerts u).mp hu) with ⟨rv, hrv, rfl⟩
        let r : Fin L := ⟨rv, hrv⟩
        rw [(hPermE.filter (fun s => decide (us[rv]'hrv ∈ s))).length_eq]
        have hfm : mEdges.filter (fun s => decide (us[rv]'hrv ∈ s)) =
            ((List.finRange L).filter (fun i => decide (us[rv]'hrv ∈ g_cyc i))).map g_cyc :=
          List.filter_map
        rw [hfm, List.length_map,
          ← List.toFinset_card_of_nodup ((List.nodup_finRange L).filter _)]
        let i₁ : Fin L := r
        let i₂ : Fin L := ⟨(rv + L - 1) % L, Nat.mod_lt _ (by omega)⟩
        have hi12 : i₁ ≠ i₂ := by
          intro hEq
          have hv_eq : rv = (rv + L - 1) % L := congrArg Fin.val hEq
          by_cases h0 : rv = 0
          · subst h0
            rw [Nat.mod_eq_of_lt (by omega : 0 + L - 1 < L)] at hv_eq
            omega
          · rw [show rv + L - 1 = (rv - 1) + L from by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hv_eq
            omega
        have hSet : ((List.finRange L).filter (fun i => decide (us[rv]'hrv ∈ g_cyc i))).toFinset =
            {i₁, i₂} := by
          ext i
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq, g_cyc, Finset.mem_insert, Finset.mem_singleton,
            hNodup.getElem_inj_iff]
          constructor
          · rintro (hEq1 | hEq2)
            · left; exact Fin.ext hEq1.symm
            · right
              apply Fin.ext
              dsimp only [i₂]
              rw [hEq2]
              by_cases hi1 : i.val + 1 < L
              · rw [Nat.mod_eq_of_lt hi1, show i.val + 1 + L - 1 = i.val + L from by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
              · have hi_last : i.val = L - 1 := by omega
                rw [show i.val + 1 = L from by omega, Nat.mod_self,
                  Nat.mod_eq_of_lt (by omega : 0 + L - 1 < L)]
                omega
          · rintro (rfl | rfl)
            · left; rfl
            · right
              dsimp only [i₂]
              exact (hPredSucc rv hrv).symm
        rw [hSet, Finset.card_pair hi12]
      exact ⟨hConn, fun hB => False.elim (hNotBdry hB), fun _ => hDeg2⟩
    · let g_lin : Fin (L - 1) → Finset (Fin M) := fun i =>
        {us[i.val]'(by omega), us[i.val + 1]'(by omega)}
      let mLin := (List.finRange (L - 1)).map fun i =>
        (us[i.val]'(by omega), us[i.val + 1]'(by omega))
      let mEdges : List (Finset (Fin M)) := (List.finRange (L - 1)).map g_lin
      have hPermE : lkEdges.Perm mEdges := by
        rw [hLk_eq]
        have h1 := hPermLin.map (fun p : Fin M × Fin M => ({p.1, p.2} : Finset (Fin M)))
        rw [List.map_map] at h1
        exact h1
      have hHasBdry : ∃ e ∈ surf2BdryEdges M F, v ∈ e := by
        rw [hVertBdryIff v]
        let u₀ : Fin M := us[0]'(by omega)
        refine ⟨u₀, Or.inl ((hMemCombBdry (v, u₀)).mpr ⟨?_, ?_⟩)⟩
        · rw [hOutIff v u₀]
          let idx0 : Fin (L - 1) := ⟨0, by omega⟩
          have hm0 : (u₀, us[1]'(by omega)) ∈ mLin :=
            List.mem_map.mpr ⟨idx0, List.mem_finRange idx0, rfl⟩
          exact ⟨us[1]'(by omega), hPermLin.symm.mem_iff.mp hm0⟩
        · rw [hInIff v u₀]
          rintro ⟨p, hp⟩
          have hp_m : (p, u₀) ∈ mLin := hPermLin.mem_iff.mp hp
          rcases List.mem_map.mp hp_m with ⟨i, _, hEq⟩
          rcases Prod.mk.inj hEq with ⟨_, hu0_eq⟩
          have hIdxEq : i.val + 1 = 0 := (hNodup.getElem_inj_iff).mp hu0_eq
          omega
      have hMemVerts : ∀ u : Fin M, u ∈ lkVerts ↔ u ∈ us := by
        intro u
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s, hs, hus⟩
          have hs_m : s ∈ mEdges := hPermE.mem_iff.mp hs
          rcases List.mem_map.mp hs_m with ⟨i, _, rfl⟩
          simp only [g_lin, Finset.mem_insert, Finset.mem_singleton] at hus
          rcases hus with rfl | rfl <;> exact List.getElem_mem _
        · intro hu
          rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
          by_cases hk_lt : k < L - 1
          · let i₀ : Fin (L - 1) := ⟨k, hk_lt⟩
            exact ⟨g_lin i₀,
              hPermE.symm.mem_iff.mp (List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩),
              Finset.mem_insert_self _ _⟩
          · have hk_eq : k = L - 1 := by omega
            let i_last : Fin (L - 1) := ⟨L - 2, by omega⟩
            refine ⟨g_lin i_last,
              hPermE.symm.mem_iff.mp (List.mem_map.mpr ⟨i_last, List.mem_finRange i_last, rfl⟩), ?_⟩
            dsimp only [g_lin, i_last]
            apply Finset.mem_insert_of_mem
            rw [Finset.mem_singleton]
            exact (hGetEq _ _ _ _ (by omega)).symm
      have hChainAdj : ∀ (k : ℕ) (hk1 : k + 1 < L),
          ({us[k]'(Nat.lt_of_succ_lt hk1), us[k + 1]'hk1} : Finset (Fin M)) ∈ lkEdges := by
        intro k hk1
        let i₀ : Fin (L - 1) := ⟨k, by omega⟩
        exact hPermE.symm.mem_iff.mp (List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩)
      have hConn : IsSimpleGraphConn lkVerts lkEdges :=
        hConnOfChain lkVerts lkEdges us hL2 hMemVerts hChainAdj
      have hDegAt : ∀ (rv : ℕ) (hrv : rv < L),
          (lkEdges.filter (fun s => decide (us[rv]'hrv ∈ s))).length =
            if rv = 0 ∨ rv = L - 1 then 1 else 2 := by
        intro rv hrv
        rw [(hPermE.filter (fun s => decide (us[rv]'hrv ∈ s))).length_eq]
        have hfm : mEdges.filter (fun s => decide (us[rv]'hrv ∈ s)) =
            ((List.finRange (L - 1)).filter (fun i => decide (us[rv]'hrv ∈ g_lin i))).map g_lin :=
          List.filter_map
        rw [hfm, List.length_map,
          ← List.toFinset_card_of_nodup ((List.nodup_finRange (L - 1)).filter _)]
        by_cases h0 : rv = 0
        · subst h0
          simp only [true_or, ↓reduceIte]
          let j₀ : Fin (L - 1) := ⟨0, by omega⟩
          have hSet : ((List.finRange (L - 1)).filter
              (fun i => decide (us[0]'hrv ∈ g_lin i))).toFinset = {j₀} := by
            ext i
            simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq, g_lin, Finset.mem_insert, Finset.mem_singleton,
              hNodup.getElem_inj_iff, Fin.ext_iff, j₀]
            omega
          rw [hSet, Finset.card_singleton]
        · by_cases hLast : rv = L - 1
          · rw [show (if rv = 0 ∨ rv = L - 1 then 1 else 2) = 1 from by simp [hLast]]
            let j_last : Fin (L - 1) := ⟨L - 2, by omega⟩
            have hSet : ((List.finRange (L - 1)).filter
                (fun i => decide (us[rv]'hrv ∈ g_lin i))).toFinset = {j_last} := by
              ext i
              have hi_lt : i.val < L - 1 := i.isLt
              simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                decide_eq_true_eq, g_lin, Finset.mem_insert, Finset.mem_singleton,
                hNodup.getElem_inj_iff, Fin.ext_iff, j_last]
              omega
            rw [hSet, Finset.card_singleton]
          · simp only [h0, hLast, or_self, ↓reduceIte]
            let j₁ : Fin (L - 1) := ⟨rv, by omega⟩
            let j₂ : Fin (L - 1) := ⟨rv - 1, by omega⟩
            have hj12 : j₁ ≠ j₂ := by
              intro hEq
              have hv : rv = rv - 1 := congrArg Fin.val hEq
              omega
            have hSet : ((List.finRange (L - 1)).filter
                (fun i => decide (us[rv]'hrv ∈ g_lin i))).toFinset = {j₁, j₂} := by
              ext i
              simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                decide_eq_true_eq, g_lin, Finset.mem_insert, Finset.mem_singleton,
                hNodup.getElem_inj_iff, Fin.ext_iff, j₁, j₂]
              omega
            rw [hSet, Finset.card_pair hj12]
      have hDeg1Card :
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 := by
        let u_start : Fin M := us[0]'(by omega)
        let u_end : Fin M := us[L - 1]'(by omega)
        have hne_end : u_start ≠ u_end := by
          intro hEq
          have hIdx : 0 = L - 1 := (hNodup.getElem_inj_iff).mp hEq
          omega
        have hEqEnds :
            lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
              {u_start, u_end} := by
          ext u
          simp only [Finset.mem_filter, hMemVerts, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hu_us, hdeg1⟩
            rcases List.mem_iff_getElem.mp hu_us with ⟨rv, hrv, rfl⟩
            rw [hDegAt rv hrv] at hdeg1
            by_cases hEnd : rv = 0 ∨ rv = L - 1
            · rcases hEnd with rfl | hL_eq
              · left; rfl
              · right
                exact hGetEq _ _ _ _ hL_eq
            · simp [hEnd] at hdeg1
          · rintro (rfl | rfl)
            · refine ⟨List.getElem_mem _, ?_⟩
              simpa using hDegAt 0 (by omega)
            · refine ⟨List.getElem_mem _, ?_⟩
              simpa using hDegAt (L - 1) (by omega)
        rw [hEqEnds, Finset.card_pair hne_end]
      have hDeg12 : ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro u hu
        rcases List.mem_iff_getElem.mp ((hMemVerts u).mp hu) with ⟨rv, hrv, rfl⟩
        rw [hDegAt rv hrv]
        split_ifs with hEnd
        · left; rfl
        · right; rfl
      exact ⟨hConn, fun _ => ⟨hDeg1Card, hDeg12⟩, fun hNB => False.elim (hNB hHasBdry)⟩
  have hDoubleCount : 3 * F.length + (surf2BdryEdges M F).card = 2 * (surf2Edges M F).card := by
    let S_F := F.toFinset
    let E := surf2Edges M F
    let B := surf2BdryEdges M F
    let totInc : ℕ := ∑ f ∈ S_F, ∑ e ∈ E, if e ⊆ f then 1 else 0
    have hRow : totInc = 3 * F.length := by
      have hInner : ∀ f ∈ S_F, (∑ e ∈ E, if e ⊆ f then (1 : ℕ) else 0) = 3 := by
        intro f hf
        have hf_F : f ∈ F := List.mem_toFinset.mp hf
        have hf_c3 : f.card = 3 := hF_card3 f hf_F
        rw [Finset.sum_boole, Nat.cast_id]
        have hEqPow : E.filter (fun e => e ⊆ f) = f.powersetCard 2 := by
          ext e
          simp only [E, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hc2, _⟩, hsub⟩
            exact ⟨hsub, hc2⟩
          · rintro ⟨hsub, hc2⟩
            exact ⟨⟨hc2, f, hf_F, hsub⟩, hsub⟩
        rw [hEqPow, Finset.card_powersetCard, hf_c3]
        rfl
      dsimp only [totInc]
      rw [Finset.sum_congr rfl hInner, Finset.sum_const, smul_eq_mul,
        List.toFinset_card_of_nodup hF_nodup, Nat.mul_comm]
    have hCol : totInc + B.card = 2 * E.card := by
      have hSwap : totInc = ∑ e ∈ E, ∑ f ∈ S_F, if e ⊆ f then (1 : ℕ) else 0 :=
        Finset.sum_comm
      have hColTerm : ∀ e ∈ E,
          (∑ f ∈ S_F, if e ⊆ f then (1 : ℕ) else 0) =
            (F.filter (fun f => decide (e ⊆ f))).length := by
        intro e _
        rw [Finset.sum_boole, Nat.cast_id, ← List.toFinset_card_of_nodup (hF_nodup.filter _)]
        congr 1
        ext f
        simp [S_F]
      have hB_sum : B.card =
          ∑ e ∈ E, if (F.filter (fun f => decide (e ⊆ f))).length = 1 then (1 : ℕ) else 0 := by
        dsimp only [B, surf2BdryEdges]
        rw [Finset.sum_boole, Nat.cast_id]
      rw [hSwap, Finset.sum_congr rfl hColTerm, hB_sum, ← Finset.sum_add_distrib]
      have hEach2 : ∀ e ∈ E,
          (F.filter (fun f => decide (e ⊆ f))).length +
            (if (F.filter (fun f => decide (e ⊆ f))).length = 1 then 1 else 0) = 2 := by
        intro e he
        rcases hMult e he with hm1 | hm2
        · simp [hm1]
        · simp [hm2]
      rw [Finset.sum_congr rfl hEach2, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    dsimp only [B, E] at hCol
    omega
  have hEuler :
      2 * (((surf2Verts M F).card : ℤ) - ((surf2Edges M F).card : ℤ) + (F.length : ℤ)) =
        2 * (M : ℤ) - (T.length : ℤ) - ((combBdryEdges T).length : ℤ) := by
    have hCardV : (surf2Verts M F).card = M := by
      rw [hVerts, Finset.card_univ, Fintype.card_fin]
    have hLenF : F.length = T.length := List.length_map combTriFinset
    rw [hLenF, hBdryCard] at hDoubleCount
    rw [hCardV, hLenF]
    omega
  exact ⟨hF_ne, hF_nodup, hF_card3, hVerts, hMult, hBdryIff, hBdryEx, hLinks, hEuler⟩


theorem ms_slit_comb_tris_valid_fans_and_bdry (n_V : ℕ) (tris_K : List (CombTri n_V))
    (c_bot c_top : List (Fin n_V)) (hBot : 0 < c_bot.length) (hTop : 0 < c_top.length)
    (αs : List (List (Fin n_V))) (m_bot m_top : Fin αs.length → ℤ)
    (fan_R fan_L : Fin αs.length → ℕ → List (Fin n_V))
    (hComb : IsMultiArcCombInput n_V tris_K c_bot c_top hBot hTop αs m_bot m_top)
    (hFan : IsMultiArcFanSplit n_V tris_K c_bot c_top hBot hTop αs m_bot m_top fan_R fan_L) :
    let n_slit : ℕ := n_V + (msSlitVerts αs).length
    let T_slit : List (CombTri n_slit) := msSlitCombTris tris_K αs fan_L
    let π : Fin n_slit → Fin n_V := msPi αs
    T_slit ≠ [] ∧
    (T_slit.map combTriFinset).Nodup ∧
    (∀ t ∈ T_slit, (combTriFinset t).card = 3) ∧
    (T_slit.map combTriFinset).map (fun f => f.image π) = tris_K.map combTriFinset ∧
    (combDirEdges T_slit).Nodup ∧
    (∀ v : Fin n_slit,
      (∃ t ∈ T_slit, v ∈ combTriFinset t) ∧ IsValidCombFan (combLinkArrows T_slit v) v) ∧
    (combBdryEdges T_slit).Perm (msModelBdryEdges c_bot c_top αs) ∧
    (∀ u : Fin n_slit,
      ((∃ j : Fin αs.length, π u ∈ αs[j.val]'j.isLt) ∨ π u ∈ c_bot) →
      ∃ b : Fin n_slit, (u, b) ∈ msModelBdryEdges c_bot c_top αs) ∧
    (∀ u : Fin n_slit,
      ¬ (∃ j : Fin αs.length, π u ∈ αs[j.val]'j.isLt) →
      ∀ u' : Fin n_slit, π u' = π u → u' = u) :=
by
  let sv := msSlitVerts αs
  let M_cl : ℕ := sv.length
  let n_slit : ℕ := n_V + M_cl
  let T_slit : List (CombTri n_slit) := msSlitCombTris tris_K αs fan_L
  let π : Fin n_slit → Fin n_V := msPi αs
  let hRev_top : 0 < c_top.reverse.length :=
    Nat.lt_of_lt_of_eq hTop c_top.length_reverse.symm
  rcases hComb with ⟨_hn_V, htris_ne, _htris_nodup, htris_map_nodup, htris_card3,
    hdir_nodup, hfans_K, _hc_bot_len3, _hc_top_len3, hc_bot_nodup, hc_top_nodup,
    hc_disj, hbdry_perm, _hαs_len2, hαs_props, hαs_disj,
    _hm_bot_mono, _hm_bot_wrap, _hm_top_mono, _hm_top_wrap, hEnd_bot, hEnd_top⟩

  
  
  
  have hGetCongr : ∀ {α : Type} (xs : List α) {p q : ℕ}
      (hp : p < xs.length) (hq : q < xs.length), p = q → xs[p]'hp = xs[q]'hq := by
    rintro _ _ _ _ _ _ rfl
    rfl

  have hFinRangeMapGet : ∀ {α : Type} (N : ℕ) (f : Fin N → α) (k : ℕ)
      (hk : k < ((List.finRange N).map f).length) (hkN : k < N),
      ((List.finRange N).map f)[k]'hk = f ⟨k, hkN⟩ := by
    intro α N f k hk hkN
    rw [List.getElem_map, List.getElem_finRange]
    rfl

  have hπ_castAdd : ∀ v : Fin n_V, π (Fin.castAdd M_cl v) = v := by
    intro v
    dsimp only [π, msPi]
    have hv_lt : (Fin.castAdd M_cl v).val < n_V := by rw [Fin.val_castAdd]; exact v.isLt
    rw [dif_pos hv_lt]
    exact Fin.ext (Fin.val_castAdd M_cl v)

  have hπ_natAdd : ∀ s : Fin M_cl, π (Fin.natAdd n_V s) = (sv[s.val]'s.isLt).2.2 := by
    intro s
    dsimp only [π, msPi]
    have hs_nlt : ¬ (Fin.natAdd n_V s).val < n_V := by rw [Fin.val_natAdd]; omega
    rw [dif_neg hs_nlt]
    have hidx : (Fin.natAdd n_V s).val - n_V = s.val := by rw [Fin.val_natAdd]; omega
    exact congrArg (fun q : Fin αs.length × ℕ × Fin n_V => q.2.2)
      (hGetCongr (msSlitVerts αs) _ _ hidx)

  have hπ_cloneL : ∀ v : Fin n_V, π (msCloneL αs v) = v := by
    intro v
    dsimp only [msCloneL]
    cases hfind : (List.finRange sv.length).find? (fun s => decide ((sv[s.val]'s.isLt).2.2 = v)) with
    | none => exact hπ_castAdd v
    | some s =>
      have hs_eq := List.find?_some hfind
      rw [decide_eq_true_eq] at hs_eq
      exact (hπ_natAdd s).trans hs_eq

  have hπ_corner : ∀ (v : Fin n_V) (arr : Fin n_V × Fin n_V),
      π (msCorner αs fan_L v arr) = v := by
    intro v arr
    dsimp only [msCorner]
    cases hfind : (List.finRange sv.length).find? (fun s =>
        let q := sv[s.val]'s.isLt
        decide (q.2.2 = v ∧ arr ∈ combLinFanArrows (fan_L q.1 q.2.1))) with
    | none => exact hπ_castAdd v
    | some s =>
      have hs_dec := List.find?_some hfind
      dsimp only at hs_dec
      rw [decide_eq_true_eq] at hs_dec
      exact (hπ_natAdd s).trans hs_dec.1

  have hCastAdd_inj : ∀ {x y : Fin n_V}, Fin.castAdd M_cl x = Fin.castAdd M_cl y → x = y := by
    intro x y hEq
    have := congrArg π hEq
    rwa [hπ_castAdd, hπ_castAdd] at this

  have hCloneL_inj : ∀ {x y : Fin n_V}, msCloneL αs x = msCloneL αs y → x = y := by
    intro x y hEq
    have := congrArg π hEq
    rwa [hπ_cloneL, hπ_cloneL] at this

  have hT_ne : T_slit ≠ [] := by
    dsimp only [T_slit, msSlitCombTris]
    rwa [ne_eq, List.map_eq_nil_iff]

  have hT_map_img :
      (T_slit.map combTriFinset).map (fun f => f.image π) = tris_K.map combTriFinset := by
    dsimp only [T_slit, msSlitCombTris]
    rw [List.map_map, List.map_map]
    refine List.map_congr_left ?_
    intro τ _
    dsimp only [Function.comp_apply, combTriFinset]
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton,
        hπ_corner, hπ_corner, hπ_corner]

  have hT_card3 : ∀ t ∈ T_slit, (combTriFinset t).card = 3 := by
    intro t ht
    dsimp only [T_slit, msSlitCombTris] at ht
    rcases List.mem_map.mp ht with ⟨τ, hτ, rfl⟩
    have hImgEq : (combTriFinset
        (msCorner αs fan_L τ.1 (τ.2.1, τ.2.2),
         msCorner αs fan_L τ.2.1 (τ.2.2, τ.1),
         msCorner αs fan_L τ.2.2 (τ.1, τ.2.1))).image π = combTriFinset τ := by
      dsimp only [combTriFinset]
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton,
          hπ_corner, hπ_corner, hπ_corner]
    have hle3 : (combTriFinset
        (msCorner αs fan_L τ.1 (τ.2.1, τ.2.2),
         msCorner αs fan_L τ.2.1 (τ.2.2, τ.1),
         msCorner αs fan_L τ.2.2 (τ.1, τ.2.1))).card ≤ 3 := by
      dsimp only [combTriFinset]
      calc ({msCorner αs fan_L τ.1 (τ.2.1, τ.2.2),
             msCorner αs fan_L τ.2.1 (τ.2.2, τ.1),
             msCorner αs fan_L τ.2.2 (τ.1, τ.2.1)} : Finset (Fin n_slit)).card
          ≤ ({msCorner αs fan_L τ.2.1 (τ.2.2, τ.1),
              msCorner αs fan_L τ.2.2 (τ.1, τ.2.1)} : Finset (Fin n_slit)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({msCorner αs fan_L τ.2.2 (τ.1, τ.2.1)} : Finset (Fin n_slit)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by rw [Finset.card_singleton]
    have hge3 : 3 ≤ (combTriFinset
        (msCorner αs fan_L τ.1 (τ.2.1, τ.2.2),
         msCorner αs fan_L τ.2.1 (τ.2.2, τ.1),
         msCorner αs fan_L τ.2.2 (τ.1, τ.2.1))).card := by
      calc 3 = (combTriFinset τ).card := (htris_card3 τ hτ).symm
        _ = ((combTriFinset _).image π).card := by rw [hImgEq]
        _ ≤ (combTriFinset _).card := Finset.card_image_le
    omega

  have hT_map_nodup : (T_slit.map combTriFinset).Nodup := by
    refine List.Nodup.of_map (fun f => f.image π) ?_
    rwa [hT_map_img]

  have hDir_nodup : (combDirEdges T_slit).Nodup := by
    have hDir_map : (combDirEdges T_slit).map (fun e => (π e.1, π e.2)) = combDirEdges tris_K := by
      dsimp only [T_slit, msSlitCombTris, combDirEdges]
      rw [List.flatMap_map, List.map_flatMap]
      refine congrArg (List.flatMap · tris_K) ?_
      funext τ
      simp only [List.map_cons, List.map_nil, hπ_corner]
    refine List.Nodup.of_map (fun e => (π e.1, π e.2)) ?_
    rwa [hDir_map]

  have hsv_map_eq : sv.map (fun q => q.2.2) =
      (List.finRange αs.length).flatMap (fun j => αs[j.val]'j.isLt) := by
    dsimp only [sv, msSlitVerts]
    rw [List.map_flatMap]
    refine congrArg (List.flatMap · (List.finRange αs.length)) ?_
    funext j
    apply List.ext_getElem
    · simp
    · intro r hr1 hr2
      simp

  have hsv_nodup : (sv.map (fun q => q.2.2)).Nodup := by
    rw [hsv_map_eq, List.nodup_flatMap]
    refine ⟨fun j _ => (hαs_props j).2.1, ?_⟩
    exact (List.nodup_finRange αs.length).imp (fun {i j} hij u hu_i hu_j =>
      hαs_disj i j hij u hu_i hu_j)

  have hsv_uniq : ∀ (s₁ s₂ : Fin M_cl),
      (sv[s₁.val]'s₁.isLt).2.2 = (sv[s₂.val]'s₂.isLt).2.2 → s₁ = s₂ := by
    intro s₁ s₂ hEq
    have h1 : (sv.map (fun q => q.2.2))[s₁.val]'(by simp [M_cl]) =
              (sv.map (fun q => q.2.2))[s₂.val]'(by simp [M_cl]) := by
      simpa using hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hsv_nodup).mp h1)

  have hsv_entry : ∀ s : Fin M_cl,
      ∃ (j : Fin αs.length) (k : Fin (αs[j.val]'j.isLt).length),
        sv[s.val]'s.isLt = (j, k.val, (αs[j.val]'j.isLt)[k.val]'k.isLt) := by
    intro s
    have hmem : sv[s.val]'s.isLt ∈ sv := List.getElem_mem s.isLt
    dsimp only [sv, msSlitVerts] at hmem
    rcases List.mem_flatMap.mp hmem with ⟨j, _, hm⟩
    rcases List.mem_map.mp hm with ⟨k, _, hEq⟩
    exact ⟨j, k, hEq.symm⟩

  have hsv_ex_of_arc : ∀ (j : Fin αs.length) (k : Fin (αs[j.val]'j.isLt).length),
      ∃ s : Fin M_cl, sv[s.val]'s.isLt = (j, k.val, (αs[j.val]'j.isLt)[k.val]'k.isLt) := by
    intro j k
    have hmem : (j, k.val, (αs[j.val]'j.isLt)[k.val]'k.isLt) ∈ sv := by
      dsimp only [sv, msSlitVerts]
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
        List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩
    rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, hEq⟩
    exact ⟨⟨idx, hidx⟩, hEq⟩

  have hUnsplit_cloneL : ∀ (x : Fin n_V),
      ¬ (∃ j : Fin αs.length, x ∈ αs[j.val]'j.isLt) →
      msCloneL αs x = Fin.castAdd M_cl x := by
    intro x hNo
    dsimp only [msCloneL]
    have hnone : (List.finRange sv.length).find?
        (fun s => decide ((sv[s.val]'s.isLt).2.2 = x)) = none := by
      rw [List.find?_eq_none]
      intro s _ hdec
      have hs_eq : (sv[s.val]'s.isLt).2.2 = x := of_decide_eq_true hdec
      obtain ⟨j, k, hq⟩ := hsv_entry s
      rw [hq] at hs_eq
      exact hNo ⟨j, hs_eq ▸ List.getElem_mem k.isLt⟩
    rw [hnone]

  have hUnsplit_corner : ∀ (x : Fin n_V) (arr : Fin n_V × Fin n_V),
      ¬ (∃ j : Fin αs.length, x ∈ αs[j.val]'j.isLt) →
      msCorner αs fan_L x arr = Fin.castAdd M_cl x := by
    intro x arr hNo
    dsimp only [msCorner]
    have hnone : (List.finRange sv.length).find? (fun s =>
        let q := sv[s.val]'s.isLt
        decide (q.2.2 = x ∧ arr ∈ combLinFanArrows (fan_L q.1 q.2.1))) = none := by
      rw [List.find?_eq_none]
      intro s _ hdec
      have hs_eq : (sv[s.val]'s.isLt).2.2 = x := (of_decide_eq_true hdec).1
      obtain ⟨j, k, hq⟩ := hsv_entry s
      rw [hq] at hs_eq
      exact hNo ⟨j, hs_eq ▸ List.getElem_mem k.isLt⟩
    rw [hnone]

  have hUnsplit_fib : ∀ (w : Fin n_slit),
      ¬ (∃ j : Fin αs.length, π w ∈ αs[j.val]'j.isLt) →
      w = Fin.castAdd M_cl (π w) := by
    intro w hNo
    by_cases hw : w.val < n_V
    · apply Fin.ext
      rw [Fin.val_castAdd]
      dsimp only [π, msPi]
      rw [dif_pos hw]
    · exfalso
      let s : Fin M_cl := ⟨w.val - n_V, by have := w.isLt; omega⟩
      have hπw : π w = (sv[s.val]'s.isLt).2.2 := by
        dsimp only [π, msPi]
        rw [dif_neg hw]
      obtain ⟨j, k, hq⟩ := hsv_entry s
      rw [hπw, hq] at hNo
      exact hNo ⟨j, List.getElem_mem k.isLt⟩

  have hFiber_uniq : ∀ u : Fin n_slit,
      ¬ (∃ j : Fin αs.length, π u ∈ αs[j.val]'j.isLt) →
      ∀ u' : Fin n_slit, π u' = π u → u' = u := by
    intro u hNo u' hEq
    have hNo' : ¬ (∃ j : Fin αs.length, π u' ∈ αs[j.val]'j.isLt) := by rwa [hEq]
    rw [hUnsplit_fib u' hNo', hUnsplit_fib u hNo, hEq]

  have hSplit_props : ∀ (j : Fin αs.length) (k : Fin (αs[j.val]'j.isLt).length),
      let v := (αs[j.val]'j.isLt)[k.val]'k.isLt
      n_V ≤ (msCloneL αs v).val ∧
      (∀ u : Fin n_slit, π u = v → u = Fin.castAdd M_cl v ∨ u = msCloneL αs v) ∧
      (∀ arr : Fin n_V × Fin n_V,
        msCorner αs fan_L v arr =
          if arr ∈ combLinFanArrows (fan_L j k.val) then msCloneL αs v
          else Fin.castAdd M_cl v) := by
    intro j k v
    obtain ⟨s₀, hs₀⟩ := hsv_ex_of_arc j k
    have hs₀_v : (sv[s₀.val]'s₀.isLt).2.2 = v := by rw [hs₀]
    have hClone_eq : msCloneL αs v = Fin.natAdd n_V s₀ := by
      dsimp only [msCloneL]
      cases hfind : (List.finRange sv.length).find?
          (fun s => decide ((sv[s.val]'s.isLt).2.2 = v)) with
      | none =>
        exfalso
        have h := List.find?_eq_none.mp hfind s₀ (List.mem_finRange s₀)
        exact h (decide_eq_true hs₀_v)
      | some s =>
        have hs_v := List.find?_some hfind
        rw [decide_eq_true_eq] at hs_v
        have hss₀ : s = s₀ := hsv_uniq s s₀ (hs_v.trans hs₀_v.symm)
        rw [hss₀]
    refine ⟨?_, ?_, ?_⟩
    · rw [hClone_eq, Fin.val_natAdd]
      omega
    · intro u hu
      by_cases hlt : u.val < n_V
      · left
        apply Fin.ext
        rw [Fin.val_castAdd, ← hu]
        dsimp only [π, msPi]
        rw [dif_pos hlt]
      · right
        let s : Fin M_cl := ⟨u.val - n_V, by have := u.isLt; omega⟩
        have hu_nat : u = Fin.natAdd n_V s := by
          apply Fin.ext
          rw [Fin.val_natAdd]
          dsimp only [s]
          omega
        have hs_v : (sv[s.val]'s.isLt).2.2 = v := by
          rw [← hu]
          dsimp only [π, msPi]
          rw [dif_neg hlt]
        have hss₀ : s = s₀ := hsv_uniq s s₀ (hs_v.trans hs₀_v.symm)
        rw [hu_nat, hss₀, hClone_eq]
    · intro arr
      by_cases hArr : arr ∈ combLinFanArrows (fan_L j k.val)
      · rw [if_pos hArr, hClone_eq]
        dsimp only [msCorner]
        cases hfind : (List.finRange sv.length).find? (fun s =>
            let q := sv[s.val]'s.isLt
            decide (q.2.2 = v ∧ arr ∈ combLinFanArrows (fan_L q.1 q.2.1))) with
        | none =>
          exfalso
          have h := List.find?_eq_none.mp hfind s₀ (List.mem_finRange s₀)
          apply h
          rw [hs₀]
          exact decide_eq_true ⟨rfl, hArr⟩
        | some s =>
          have hs_dec := List.find?_some hfind
          dsimp only at hs_dec
          rw [decide_eq_true_eq] at hs_dec
          rw [hsv_uniq s s₀ (hs_dec.1.trans hs₀_v.symm)]
      · rw [if_neg hArr]
        dsimp only [msCorner]
        cases hfind : (List.finRange sv.length).find? (fun s =>
            let q := sv[s.val]'s.isLt
            decide (q.2.2 = v ∧ arr ∈ combLinFanArrows (fan_L q.1 q.2.1))) with
        | none => rfl
        | some s =>
          exfalso
          have hpr := List.find?_some hfind
          dsimp only at hpr
          rw [decide_eq_true_eq] at hpr
          have hss₀ : s = s₀ := hsv_uniq s s₀ (hpr.1.trans hs₀_v.symm)
          have hArr' := hpr.2
          rw [hss₀, hs₀] at hArr'
          exact hArr hArr'

  
  
  
  have hTriDist : ∀ {M : ℕ} (t : CombTri M),
      (combTriFinset t).card = 3 → t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro M t h3
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      have hsub : combTriFinset t ⊆ ({t.2.1, t.2.2} : Finset (Fin M)) := by
        intro x hx
        simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl hEq
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [h3, Finset.card_singleton] at hle
      omega
    · intro hEq
      have hsub : combTriFinset t ⊆ ({t.1, t.2.2} : Finset (Fin M)) := by
        intro x hx
        simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hEq
        · exact Or.inr rfl
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [h3, Finset.card_singleton] at hle
      omega
    · intro hEq
      have hsub : combTriFinset t ⊆ ({t.1, t.2.1} : Finset (Fin M)) := by
        intro x hx
        simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl hEq
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [h3, Finset.card_singleton] at hle
      omega

  have hLinkSubDir : ∀ {M : ℕ} (T : List (CombTri M)) (v : Fin M),
      ((combLinkArrows T v).map (fun p => (v, p.1))).Sublist (combDirEdges T) := by
    intro M T v
    induction T with
    | nil => exact List.Sublist.slnil
    | cons t T' ih =>
      unfold combLinkArrows combDirEdges at ih ⊢
      rw [List.filterMap_cons, List.flatMap_cons,
          List.cons_append, List.cons_append, List.cons_append, List.nil_append]
      by_cases h1 : v = t.1
      · rw [if_pos h1]
        dsimp only
        rw [List.map_cons, show (v, t.2.1) = (t.1, t.2.1) from Prod.ext h1 rfl]
        exact List.Sublist.cons₂ (t.1, t.2.1)
          (List.Sublist.cons _ (List.Sublist.cons _ ih))
      · by_cases h2 : v = t.2.1
        · rw [if_neg h1, if_pos h2]
          dsimp only
          rw [List.map_cons, show (v, t.2.2) = (t.2.1, t.2.2) from Prod.ext h2 rfl]
          exact List.Sublist.cons _
            (List.Sublist.cons₂ (t.2.1, t.2.2) (List.Sublist.cons _ ih))
        · by_cases h3 : v = t.2.2
          · rw [if_neg h1, if_neg h2, if_pos h3]
            dsimp only
            rw [List.map_cons, show (v, t.1) = (t.2.2, t.1) from Prod.ext h3 rfl]
            exact List.Sublist.cons _
              (List.Sublist.cons _ (List.Sublist.cons₂ (t.2.2, t.1) ih))
          · rw [if_neg h1, if_neg h2, if_neg h3]
            dsimp only
            exact List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ ih))

  have hLinkNodup : ∀ {M : ℕ} {T : List (CombTri M)},
      (combDirEdges T).Nodup → ∀ v : Fin M, (combLinkArrows T v).Nodup := by
    intro M T hNd v
    exact List.Nodup.of_map (fun p => (v, p.1)) (hNd.sublist (hLinkSubDir T v))

  have hIncOfLinkMem : ∀ {M : ℕ} {T : List (CombTri M)} {v : Fin M} {p : Fin M × Fin M},
      p ∈ combLinkArrows T v → ∃ t ∈ T, v ∈ combTriFinset t := by
    intro M T v p hp
    dsimp only [combLinkArrows] at hp
    rcases List.mem_filterMap.mp hp with ⟨t, ht, hopt⟩
    refine ⟨t, ht, ?_⟩
    dsimp only [combTriFinset]
    by_cases h1 : v = t.1
    · simp [h1]
    · by_cases h2 : v = t.2.1
      · simp [h2]
      · by_cases h3 : v = t.2.2
        · simp [h3]
        · simp [h1, h2, h3] at hopt

  have hLinkTriIff : ∀ {M : ℕ} {T : List (CombTri M)},
      (∀ t ∈ T, (combTriFinset t).card = 3) →
      ∀ (v x y : Fin M),
        (x, y) ∈ combLinkArrows T v ↔
          ∃ t ∈ T, t = (v, x, y) ∨ t = (y, v, x) ∨ t = (x, y, v) := by
    intro M T hCard3 v x y
    dsimp only [combLinkArrows]
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, hopt⟩
      refine ⟨t, ht, ?_⟩
      rcases t with ⟨a, b, c⟩
      by_cases h1 : v = a
      · rw [if_pos h1] at hopt
        injection hopt with hpair
        injection hpair with hx hy
        dsimp only at hx hy
        exact Or.inl (by rw [h1, hx, hy])
      · by_cases h2 : v = b
        · rw [if_neg h1, if_pos h2] at hopt
          injection hopt with hpair
          injection hpair with hx hy
          dsimp only at hx hy
          exact Or.inr (Or.inl (by rw [h2, hx, hy]))
        · by_cases h3 : v = c
          · rw [if_neg h1, if_neg h2, if_pos h3] at hopt
            injection hopt with hpair
            injection hpair with hx hy
            dsimp only at hx hy
            exact Or.inr (Or.inr (by rw [h3, hx, hy]))
          · rw [if_neg h1, if_neg h2, if_neg h3] at hopt
            cases hopt
    · rintro ⟨t, ht, hcases⟩
      have hdist := hTriDist t (hCard3 t ht)
      refine ⟨t, ht, ?_⟩
      rcases hcases with rfl | rfl | rfl
      · rw [if_pos rfl]
      · rw [if_neg hdist.1.symm, if_pos rfl]
      · rw [if_neg hdist.2.2, if_neg hdist.2.1.symm, if_pos rfl]

  have hLinkRot : ∀ {M : ℕ} {T : List (CombTri M)},
      (∀ t ∈ T, (combTriFinset t).card = 3) →
      ∀ {v x y : Fin M},
        (x, y) ∈ combLinkArrows T v →
        (y, v) ∈ combLinkArrows T x ∧ (v, x) ∈ combLinkArrows T y := by
    intro M T hCard3 v x y hxy
    rcases (hLinkTriIff hCard3 v x y).mp hxy with ⟨t, ht, hcases⟩
    constructor
    · rw [hLinkTriIff hCard3 x y v]
      refine ⟨t, ht, ?_⟩
      rcases hcases with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    · rw [hLinkTriIff hCard3 y v x]
      refine ⟨t, ht, ?_⟩
      rcases hcases with rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)

  have hDirOutIff : ∀ {M : ℕ} {T : List (CombTri M)},
      (∀ t ∈ T, (combTriFinset t).card = 3) →
      ∀ (a b : Fin M), (a, b) ∈ combDirEdges T ↔ ∃ c : Fin M, (b, c) ∈ combLinkArrows T a := by
    intro M T hCard3 a b
    dsimp only [combDirEdges]
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hm⟩
      rcases t with ⟨x, y, z⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨z, (hLinkTriIff hCard3 a b z).mpr ⟨(a, b, z), ht, Or.inl rfl⟩⟩
      · exact ⟨x, (hLinkTriIff hCard3 a b x).mpr ⟨(x, a, b), ht, Or.inr (Or.inl rfl)⟩⟩
      · exact ⟨y, (hLinkTriIff hCard3 a b y).mpr ⟨(b, y, a), ht, Or.inr (Or.inr rfl)⟩⟩
    · rintro ⟨c, hbc⟩
      rcases (hLinkTriIff hCard3 a b c).mp hbc with ⟨t, ht, rfl | rfl | rfl⟩
      · exact ⟨(a, b, c), ht, by simp⟩
      · exact ⟨(c, a, b), ht, by simp⟩
      · exact ⟨(b, c, a), ht, by simp⟩

  have hDirInIff : ∀ {M : ℕ} {T : List (CombTri M)},
      (∀ t ∈ T, (combTriFinset t).card = 3) →
      ∀ (a b : Fin M), (b, a) ∈ combDirEdges T ↔ ∃ c : Fin M, (c, b) ∈ combLinkArrows T a := by
    intro M T hCard3 a b
    rw [hDirOutIff hCard3 b a]
    constructor
    · rintro ⟨c, hac⟩
      exact ⟨c, (hLinkRot hCard3 hac).1⟩
    · rintro ⟨c, hcb⟩
      exact ⟨c, (hLinkRot hCard3 hcb).2⟩

  have hBdryOutIff : ∀ {M : ℕ} {T : List (CombTri M)},
      (∀ t ∈ T, (combTriFinset t).card = 3) →
      ∀ (a b : Fin M),
        (a, b) ∈ combBdryEdges T ↔
          (∃ c : Fin M, (b, c) ∈ combLinkArrows T a) ∧
          ¬ (∃ c : Fin M, (c, b) ∈ combLinkArrows T a) := by
    intro M T hCard3 a b
    dsimp only [combBdryEdges]
    rw [List.mem_filter, decide_eq_true_eq, hDirOutIff hCard3 a b, hDirInIff hCard3 a b]

  have hModPredSucc : ∀ (L i : ℕ), 0 < L → i < L → ((i + L - 1) % L + 1) % L = i := by
    intro L i hL hi
    by_cases hi0 : i = 0
    · subst hi0
      have hm : (0 + L - 1) % L = L - 1 := by
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm, show L - 1 + 1 = L from by omega, Nat.mod_self]
    · have hm : (i + L - 1) % L = i - 1 := by
        rw [show i + L - 1 = (i - 1) + L from by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm, show i - 1 + 1 = i from by omega, Nat.mod_eq_of_lt hi]

  have hCycFanNoBdry : ∀ {M : ℕ} {T : List (CombTri M)},
      (∀ t ∈ T, (combTriFinset t).card = 3) →
      ∀ (a : Fin M) (B : List (Fin M)),
        3 ≤ B.length →
        (combLinkArrows T a).Perm (cycEdgeList B) →
        ∀ b : Fin M, (a, b) ∉ combBdryEdges T := by
    intro M T hCard3 a B h3 hPerm b hMem
    rcases (hBdryOutIff hCard3 a b).mp hMem with ⟨⟨c₁, hc₁⟩, hNoIn⟩
    have hc₁' : (b, c₁) ∈ cycEdgeList B := hPerm.mem_iff.mp hc₁
    dsimp only [cycEdgeList] at hc₁'
    rcases List.mem_map.mp hc₁' with ⟨i, _, hEq⟩
    have hb_eq : B[i.val]'i.isLt = b := congrArg Prod.fst hEq
    have hPosL : 0 < B.length := by omega
    let j : Fin B.length := ⟨(i.val + B.length - 1) % B.length, Nat.mod_lt _ hPosL⟩
    have hj_nxt : (j.val + 1) % B.length = i.val := hModPredSucc B.length i.val hPosL i.isLt
    have hInCyc : (B[j.val]'j.isLt, b) ∈ cycEdgeList B := by
      dsimp only [cycEdgeList]
      refine List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩
      apply Prod.ext
      · rfl
      · dsimp only
        rw [← hb_eq]
        exact hGetCongr B _ _ hj_nxt
    exact hNoIn ⟨B[j.val]'j.isLt, hPerm.symm.mem_iff.mp hInCyc⟩

  have hLinFanBdryIff : ∀ {M : ℕ} {T : List (CombTri M)},
      (∀ t ∈ T, (combTriFinset t).card = 3) →
      ∀ (a : Fin M) (B : List (Fin M)) (h2 : 2 ≤ B.length),
        B.Nodup →
        (combLinkArrows T a).Perm (combLinFanArrows B) →
        ∀ b : Fin M, (a, b) ∈ combBdryEdges T ↔ b = B[0]'(by omega) := by
    intro M T hCard3 a B h2 hB_nd hPerm b
    rw [hBdryOutIff hCard3 a b]
    constructor
    · rintro ⟨⟨c₁, hc₁⟩, hNoIn⟩
      have hc₁' : (b, c₁) ∈ combLinFanArrows B := hPerm.mem_iff.mp hc₁
      dsimp only [combLinFanArrows] at hc₁'
      rcases List.mem_map.mp hc₁' with ⟨i, _, hEq⟩
      have hb_eq : B[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) = b :=
        congrArg Prod.fst hEq
      by_cases hi0 : i.val = 0
      · rw [← hb_eq]
        exact hGetCongr B _ _ hi0
      · exfalso
        let j : Fin (B.length - 1) := ⟨i.val - 1, by omega⟩
        have hj1 : j.val + 1 = i.val := by dsimp [j]; omega
        have hInLin : (B[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)), b) ∈
            combLinFanArrows B := by
          dsimp only [combLinFanArrows]
          refine List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩
          apply Prod.ext
          · rfl
          · dsimp only
            rw [← hb_eq]
            exact hGetCongr B _ _ hj1
        exact hNoIn ⟨_, hPerm.symm.mem_iff.mp hInLin⟩
    · rintro rfl
      refine ⟨⟨B[1]'(by omega), hPerm.symm.mem_iff.mp ?_⟩, ?_⟩
      · dsimp only [combLinFanArrows]
        exact List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
      · rintro ⟨c, hc⟩
        have hc' : (c, B[0]'(by omega)) ∈ combLinFanArrows B := hPerm.mem_iff.mp hc
        dsimp only [combLinFanArrows] at hc'
        rcases List.mem_map.mp hc' with ⟨j, _, hEq⟩
        have hEq2 : B[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt) = B[0]'(by omega) :=
          congrArg Prod.snd hEq
        have hIdxEq := (List.Nodup.getElem_inj_iff hB_nd).mp hEq2
        omega

  have hMemLinArrows : ∀ {M : ℕ} {B : List (Fin M)} {p : Fin M × Fin M},
      p ∈ combLinFanArrows B → p.1 ∈ B ∧ p.2 ∈ B := by
    intro M B p hp
    dsimp only [combLinFanArrows] at hp
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact ⟨List.getElem_mem _, List.getElem_mem _⟩

  
  
  
  let Φ : Fin n_V → Fin n_V × Fin n_V → Fin n_slit × Fin n_slit :=
    fun v arr => (msCorner αs fan_L arr.1 (arr.2, v), msCorner αs fan_L arr.2 (v, arr.1))

  have hLinkFilterMap : ∀ (L : List (CombTri n_V)),
      (∀ τ ∈ L, (combTriFinset τ).card = 3) →
      ∀ u : Fin n_slit,
        combLinkArrows (msSlitCombTris L αs fan_L) u =
          ((combLinkArrows L (π u)).filter
            (fun arr => decide (u = msCorner αs fan_L (π u) arr))).map (Φ (π u)) := by
    intro L hL_card u
    induction L with
    | nil => rfl
    | cons τ L' ih =>
      have hτ_dist := hTriDist τ (hL_card τ (List.mem_cons.mpr (Or.inl rfl)))
      have ih' := ih (fun σ hσ => hL_card σ (List.mem_cons.mpr (Or.inr hσ)))
      have hc₁ : π (msCorner αs fan_L τ.1 (τ.2.1, τ.2.2)) = τ.1 :=
        hπ_corner τ.1 (τ.2.1, τ.2.2)
      have hc₂ : π (msCorner αs fan_L τ.2.1 (τ.2.2, τ.1)) = τ.2.1 :=
        hπ_corner τ.2.1 (τ.2.2, τ.1)
      have hc₃ : π (msCorner αs fan_L τ.2.2 (τ.1, τ.2.1)) = τ.2.2 :=
        hπ_corner τ.2.2 (τ.1, τ.2.1)
      unfold msSlitCombTris combLinkArrows at ih' ⊢
      rw [List.map_cons, List.filterMap_cons, List.filterMap_cons]
      dsimp only
      by_cases hv1 : π u = τ.1
      · have hu2 : u ≠ msCorner αs fan_L τ.2.1 (τ.2.2, τ.1) :=
          fun h => hτ_dist.1 (hv1.symm.trans ((congrArg π h).trans hc₂))
        have hu3 : u ≠ msCorner αs fan_L τ.2.2 (τ.1, τ.2.1) :=
          fun h => hτ_dist.2.2.symm (hv1.symm.trans ((congrArg π h).trans hc₃))
        by_cases hu1 : u = msCorner αs fan_L τ.1 (τ.2.1, τ.2.2)
        · rw [if_pos hu1, if_pos hv1]
          dsimp only
          rw [List.filter_cons_of_pos (by rw [hv1]; exact decide_eq_true hu1),
              List.map_cons, ih']
          dsimp only [Φ]
          rw [hv1]
        · rw [if_neg hu1, if_neg hu2, if_neg hu3, if_pos hv1]
          dsimp only
          rw [List.filter_cons_of_neg (by rw [hv1, decide_eq_true_eq]; exact hu1), ih']
      · have hu1 : u ≠ msCorner αs fan_L τ.1 (τ.2.1, τ.2.2) :=
          fun h => hv1 ((congrArg π h).trans hc₁)
        by_cases hv2 : π u = τ.2.1
        · have hu3 : u ≠ msCorner αs fan_L τ.2.2 (τ.1, τ.2.1) :=
            fun h => hτ_dist.2.1 (hv2.symm.trans ((congrArg π h).trans hc₃))
          by_cases hu2 : u = msCorner αs fan_L τ.2.1 (τ.2.2, τ.1)
          · rw [if_neg hu1, if_pos hu2, if_neg hv1, if_pos hv2]
            dsimp only
            rw [List.filter_cons_of_pos (by rw [hv2]; exact decide_eq_true hu2),
                List.map_cons, ih']
            dsimp only [Φ]
            rw [hv2]
          · rw [if_neg hu1, if_neg hu2, if_neg hu3, if_neg hv1, if_pos hv2]
            dsimp only
            rw [List.filter_cons_of_neg (by rw [hv2, decide_eq_true_eq]; exact hu2), ih']
        · have hu2 : u ≠ msCorner αs fan_L τ.2.1 (τ.2.2, τ.1) :=
            fun h => hv2 ((congrArg π h).trans hc₂)
          by_cases hv3 : π u = τ.2.2
          · by_cases hu3 : u = msCorner αs fan_L τ.2.2 (τ.1, τ.2.1)
            · rw [if_neg hu1, if_neg hu2, if_pos hu3, if_neg hv1, if_neg hv2, if_pos hv3]
              dsimp only
              rw [List.filter_cons_of_pos (by rw [hv3]; exact decide_eq_true hu3),
                  List.map_cons, ih']
              dsimp only [Φ]
              rw [hv3]
            · rw [if_neg hu1, if_neg hu2, if_neg hu3, if_neg hv1, if_neg hv2, if_pos hv3]
              dsimp only
              rw [List.filter_cons_of_neg (by rw [hv3, decide_eq_true_eq]; exact hu3), ih']
          · have hu3 : u ≠ msCorner αs fan_L τ.2.2 (τ.1, τ.2.1) :=
              fun h => hv3 ((congrArg π h).trans hc₃)
            rw [if_neg hu1, if_neg hu2, if_neg hu3, if_neg hv1, if_neg hv2, if_neg hv3]
            exact ih'

  let IsArcAdj : Fin n_V → Fin n_V → Prop := fun v x =>
    ∃ (j : Fin αs.length) (k : Fin (αs[j.val]'j.isLt).length),
      (αs[j.val]'j.isLt)[k.val]'k.isLt = x ∧
      ((∃ _ : 0 < k.val, v = (αs[j.val]'j.isLt)[k.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)) ∨
       (∃ hk1 : k.val + 1 < (αs[j.val]'j.isLt).length, v = (αs[j.val]'j.isLt)[k.val + 1]'hk1))

  have hCorner_cons : ∀ {v x : Fin n_V} {arr₁ arr₂ : Fin n_V × Fin n_V},
      ¬ IsArcAdj v x →
      arr₁ ∈ combLinkArrows tris_K x →
      arr₂ ∈ combLinkArrows tris_K x →
      (arr₁.1 = v ∨ arr₁.2 = v) →
      (arr₂.1 = v ∨ arr₂.2 = v) →
      msCorner αs fan_L x arr₁ = msCorner αs fan_L x arr₂ := by
    intro v x arr₁ arr₂ hNotAdj h₁ h₂ hv₁ hv₂
    have hOneWay : ∀ {a b : Fin n_V × Fin n_V},
        a ∈ combLinkArrows tris_K x →
        b ∈ combLinkArrows tris_K x →
        (a.1 = v ∨ a.2 = v) →
        (b.1 = v ∨ b.2 = v) →
        ∀ s : Fin M_cl,
          let q := sv[s.val]'s.isLt
          q.2.2 = x →
          a ∈ combLinFanArrows (fan_L q.1 q.2.1) →
          b ∈ combLinFanArrows (fan_L q.1 q.2.1) := by
      intro a b ha hb hva hvb s q hqx ha_L
      by_contra hb_notL
      obtain ⟨j, k, hq_eq⟩ := hsv_entry s
      have hq_val : q = (j, k.val, (αs[j.val]'j.isLt)[k.val]'k.isLt) := hq_eq
      have hxk : (αs[j.val]'j.isLt)[k.val]'k.isLt = x := by
        simpa [hq_val] using hqx
      have ha_L' : a ∈ combLinFanArrows (fan_L j k.val) := by
        simpa [hq_val] using ha_L
      have hb_notL' : b ∉ combLinFanArrows (fan_L j k.val) := by
        simpa [hq_val] using hb_notL
      obtain ⟨_hR2, _hL2, _hfR_nd, _hv_fR, _hfL_nd, _hv_fL, hPerm_jk, _, _, _, _, hExcl⟩ :=
        hFan j k
      have hv_in_L : v ∈ fan_L j k.val := by
        rcases hMemLinArrows ha_L' with ⟨ha1, ha2⟩
        rcases hva with rfl | rfl <;> assumption
      have hb_in_x : b ∈ combLinkArrows tris_K ((αs[j.val]'j.isLt)[k.val]'k.isLt) := by
        rwa [hxk]
      have hb_R : b ∈ combLinFanArrows (fan_R j k.val) := by
        rcases List.mem_append.mp (hPerm_jk.mem_iff.mp hb_in_x) with hR | hL
        · exact hR
        · exact False.elim (hb_notL' hL)
      have hv_in_R : v ∈ fan_R j k.val := by
        rcases hMemLinArrows hb_R with ⟨hb1, hb2⟩
        rcases hvb with rfl | rfl <;> assumption
      exact hNotAdj ⟨j, k, hxk, hExcl v hv_in_R hv_in_L⟩
    dsimp only [msCorner]
    have hPredEq :
        (fun s : Fin sv.length =>
          let q := sv[s.val]'s.isLt
          decide (q.2.2 = x ∧ arr₁ ∈ combLinFanArrows (fan_L q.1 q.2.1))) =
        (fun s : Fin sv.length =>
          let q := sv[s.val]'s.isLt
          decide (q.2.2 = x ∧ arr₂ ∈ combLinFanArrows (fan_L q.1 q.2.1))) := by
      funext s
      dsimp only
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨hqx, h₁L⟩
        exact ⟨hqx, hOneWay h₁ h₂ hv₁ hv₂ s hqx h₁L⟩
      · rintro ⟨hqx, h₂L⟩
        exact ⟨hqx, hOneWay h₂ h₁ hv₂ hv₁ s hqx h₂L⟩
    rw [hPredEq]

  have hBuild_cyc : ∀ (u : Fin n_slit) (B : List (Fin n_V)),
      3 ≤ B.length →
      B.Nodup →
      π u ∉ B →
      (combLinkArrows T_slit u).Perm ((cycEdgeList B).map (Φ (π u))) →
      (∀ e ∈ cycEdgeList B, e ∈ combLinkArrows tris_K (π u)) →
      (∀ r : Fin B.length, ¬ IsArcAdj (π u) (B[r.val]'r.isLt)) →
      (∃ t ∈ T_slit, u ∈ combTriFinset t) ∧
      IsValidCombFan (combLinkArrows T_slit u) u ∧
      (∀ b : Fin n_slit, (u, b) ∉ combBdryEdges T_slit) := by
    intro u B h3 hB_nd hv_not hPerm_u hSub_K hNoAdj
    let v := π u
    let L := B.length
    have hL_pos : 0 < L := by omega
    let B_til : List (Fin n_slit) :=
      (List.finRange L).map (fun r =>
        msCorner αs fan_L (B[r.val]'r.isLt)
          (B[(r.val + 1) % L]'(Nat.mod_lt _ hL_pos), v))
    have hLen_til : B_til.length = L := by
      dsimp only [B_til]
      rw [List.length_map, List.length_finRange]
    have hMap_til : B_til.map π = B := by
      apply List.ext_getElem
      · rw [List.length_map, hLen_til]
      · intro r hr1 hr2
        simp only [B_til, List.getElem_map, List.getElem_finRange]
        exact hπ_corner _ _
    have hNd_til : B_til.Nodup := by
      refine List.Nodup.of_map π ?_
      rwa [hMap_til]
    have hu_not_til : u ∉ B_til := by
      intro hu_in
      exact hv_not (hMap_til ▸ List.mem_map_of_mem hu_in)
    have hBtil_get' : ∀ (k : ℕ) (hk : k < B_til.length) (k' : ℕ) (hk' : k' < L),
        k = k' →
        B_til[k]'hk = msCorner αs fan_L (B[k']'hk')
          (B[(k' + 1) % L]'(Nat.mod_lt _ hL_pos), v) := by
      rintro k hk _ hk' rfl
      exact hFinRangeMapGet L _ k hk hk'
    have hCyc_eq : (cycEdgeList B).map (Φ v) = cycEdgeList B_til := by
      apply List.ext_getElem
      · simp [cycEdgeList, hLen_til, L]
      · intro i hi1 hi2
        have hiL : i < L := by simpa [cycEdgeList, L] using hi1
        let i1 : ℕ := (i + 1) % L
        have hi1L : i1 < L := Nat.mod_lt _ hL_pos
        let i2 : ℕ := (i1 + 1) % L
        have hi2L : i2 < L := Nat.mod_lt _ hL_pos
        unfold cycEdgeList at hi1 hi2 ⊢
        rw [List.getElem_map,
            hFinRangeMapGet B.length _ i _ hiL,
            hFinRangeMapGet B_til.length _ i hi2 (by omega)]
        dsimp only [Φ]
        apply Prod.ext
        · exact (hBtil_get' i _ i hiL rfl).symm
        · dsimp only
          rw [hBtil_get' ((i + 1) % B_til.length) _ i1 hi1L (by rw [hLen_til])]
          have he₁ : (B[i]'hiL, B[i1]'hi1L) ∈ cycEdgeList B := by
            dsimp only [cycEdgeList]
            exact List.mem_map.mpr ⟨⟨i, hiL⟩, List.mem_finRange _, rfl⟩
          have he₂ : (B[i1]'hi1L, B[i2]'hi2L) ∈ cycEdgeList B := by
            dsimp only [cycEdgeList]
            exact List.mem_map.mpr ⟨⟨i1, hi1L⟩, List.mem_finRange _, rfl⟩
          have harr₁ : (v, B[i]'hiL) ∈ combLinkArrows tris_K (B[i1]'hi1L) :=
            (hLinkRot htris_card3 (hSub_K _ he₁)).2
          have harr₂ : (B[i2]'hi2L, v) ∈ combLinkArrows tris_K (B[i1]'hi1L) :=
            (hLinkRot htris_card3 (hSub_K _ he₂)).1
          exact hCorner_cons (hNoAdj ⟨i1, hi1L⟩) harr₁ harr₂ (Or.inl rfl) (Or.inr rfl)
    have hPerm_til : (combLinkArrows T_slit u).Perm (cycEdgeList B_til) := by
      rwa [hCyc_eq] at hPerm_u
    have h3_til : 3 ≤ B_til.length := by omega
    have hPosLink : 0 < (combLinkArrows T_slit u).length := by
      rw [hPerm_til.length_eq]
      dsimp only [cycEdgeList]
      rw [List.length_map, List.length_finRange]
      omega
    refine ⟨hIncOfLinkMem (List.getElem_mem hPosLink),
      ⟨B_til, hNd_til, hu_not_til, Or.inl ⟨h3_til, hPerm_til⟩⟩,
      hCycFanNoBdry hT_card3 u B_til h3_til hPerm_til⟩

  have hBuild_lin : ∀ (u : Fin n_slit) (B : List (Fin n_V)) (h2 : 2 ≤ B.length),
      B.Nodup →
      π u ∉ B →
      (combLinkArrows T_slit u).Perm ((combLinFanArrows B).map (Φ (π u))) →
      (∀ e ∈ combLinFanArrows B, e ∈ combLinkArrows tris_K (π u)) →
      (∀ r : ℕ, 0 < r → ∀ hr1 : r + 1 < B.length, ¬ IsArcAdj (π u) (B[r]'(Nat.lt_of_succ_lt hr1))) →
      (∃ t ∈ T_slit, u ∈ combTriFinset t) ∧
      IsValidCombFan (combLinkArrows T_slit u) u ∧
      (∀ b : Fin n_slit,
        (u, b) ∈ combBdryEdges T_slit ↔
          b = msCorner αs fan_L (B[0]'(by omega)) (B[1]'(by omega), π u)) := by
    intro u B h2 hB_nd hv_not hPerm_u hSub_K hNoAdj
    let v := π u
    let L := B.length
    let B_til : List (Fin n_slit) :=
      (List.finRange L).map (fun r =>
        if hr : r.val + 1 < L then
          msCorner αs fan_L (B[r.val]'r.isLt) (B[r.val + 1]'hr, v)
        else
          msCorner αs fan_L (B[r.val]'r.isLt) (v, B[r.val - 1]'(by omega)))
    have hLen_til : B_til.length = L := by
      dsimp only [B_til]
      rw [List.length_map, List.length_finRange]
    have hMap_til : B_til.map π = B := by
      apply List.ext_getElem
      · rw [List.length_map, hLen_til]
      · intro r hr1 hr2
        simp only [B_til, List.getElem_map, List.getElem_finRange]
        split_ifs <;> exact hπ_corner _ _
    have hNd_til : B_til.Nodup := by
      refine List.Nodup.of_map π ?_
      rwa [hMap_til]
    have hu_not_til : u ∉ B_til := by
      intro hu_in
      exact hv_not (hMap_til ▸ List.mem_map_of_mem hu_in)
    have hBtil_get : ∀ (k : ℕ) (hk : k < B_til.length) (hkL : k < L),
        B_til[k]'hk =
          if hr : k + 1 < L then
            msCorner αs fan_L (B[k]'hkL) (B[k + 1]'hr, v)
          else
            msCorner αs fan_L (B[k]'hkL) (v, B[k - 1]'(by omega)) := by
      intro k hk hkL
      exact hFinRangeMapGet L _ k hk hkL
    have hLin_eq : (combLinFanArrows B).map (Φ v) = combLinFanArrows B_til := by
      apply List.ext_getElem
      · simp [combLinFanArrows, hLen_til, L]
      · intro i hi1 hi2
        have hi_sub : i < L - 1 := by simpa [combLinFanArrows, L] using hi1
        have hi0 : i < L := by omega
        have hi1_lt : i + 1 < L := by omega
        unfold combLinFanArrows at hi1 hi2 ⊢
        rw [List.getElem_map,
            hFinRangeMapGet (B.length - 1) _ i _ hi_sub,
            hFinRangeMapGet (B_til.length - 1) _ i hi2 (by omega)]
        dsimp only [Φ]
        apply Prod.ext
        · dsimp only
          rw [hBtil_get i _ hi0, dif_pos hi1_lt]
        · dsimp only
          rw [hBtil_get (i + 1) _ hi1_lt]
          by_cases hi2_lt : (i + 1) + 1 < L
          · rw [dif_pos hi2_lt]
            have he₁ : (B[i]'hi0, B[i + 1]'hi1_lt) ∈ combLinFanArrows B := by
              dsimp only [combLinFanArrows]
              exact List.mem_map.mpr ⟨⟨i, hi_sub⟩, List.mem_finRange _, rfl⟩
            have he₂ : (B[i + 1]'hi1_lt, B[(i + 1) + 1]'hi2_lt) ∈ combLinFanArrows B := by
              dsimp only [combLinFanArrows]
              exact List.mem_map.mpr ⟨⟨i + 1, by omega⟩, List.mem_finRange _, rfl⟩
            have harr₁ : (v, B[i]'hi0) ∈ combLinkArrows tris_K (B[i + 1]'hi1_lt) :=
              (hLinkRot htris_card3 (hSub_K _ he₁)).2
            have harr₂ : (B[(i + 1) + 1]'hi2_lt, v) ∈ combLinkArrows tris_K (B[i + 1]'hi1_lt) :=
              (hLinkRot htris_card3 (hSub_K _ he₂)).1
            exact hCorner_cons (hNoAdj (i + 1) (Nat.zero_lt_succ i) hi2_lt)
              harr₁ harr₂ (Or.inl rfl) (Or.inr rfl)
          · rw [dif_neg hi2_lt]
            exact congrArg (fun x => msCorner αs fan_L (B[i + 1]'hi1_lt) (v, x))
              (hGetCongr B _ _ (by omega))
    have hPerm_til : (combLinkArrows T_slit u).Perm (combLinFanArrows B_til) := by
      rwa [hLin_eq] at hPerm_u
    have h2_til : 2 ≤ B_til.length := by omega
    have hHead_til : B_til[0]'(by omega) =
        msCorner αs fan_L (B[0]'(by omega)) (B[1]'(by omega), v) := by
      rw [hBtil_get 0 _ (by omega), dif_pos (by omega : 0 + 1 < L)]
    have hPosLink : 0 < (combLinkArrows T_slit u).length := by
      rw [hPerm_til.length_eq]
      dsimp only [combLinFanArrows]
      rw [List.length_map, List.length_finRange]
      omega
    refine ⟨hIncOfLinkMem (List.getElem_mem hPosLink),
      ⟨B_til, hNd_til, hu_not_til, Or.inr ⟨h2_til, hPerm_til⟩⟩, ?_⟩
    intro b
    rw [hLinFanBdryIff hT_card3 u B_til h2_til hNd_til hPerm_til b, hHead_til]

  have hBT_unsplit : ∀ (v : Fin n_V),
      ¬ (∃ j : Fin αs.length, v ∈ αs[j.val]'j.isLt) →
      let u := Fin.castAdd M_cl v
      (∃ t ∈ T_slit, u ∈ combTriFinset t) ∧
      IsValidCombFan (combLinkArrows T_slit u) u ∧
      ((∃ us : List (Fin n_V), us.Nodup ∧ v ∉ us ∧ 3 ≤ us.length ∧
          (combLinkArrows tris_K v).Perm (cycEdgeList us) ∧
          ∀ b : Fin n_slit, (u, b) ∉ combBdryEdges T_slit) ∨
       (∃ (us : List (Fin n_V)) (h2 : 2 ≤ us.length), us.Nodup ∧ v ∉ us ∧
          (combLinkArrows tris_K v).Perm (combLinFanArrows us) ∧
          ∀ b : Fin n_slit, (u, b) ∈ combBdryEdges T_slit ↔
            b = msCorner αs fan_L (us[0]'(by omega)) (us[1]'(by omega), v))) := by
    intro v hNo u
    have hπu : π u = v := hπ_castAdd v
    have hLink_u : combLinkArrows T_slit u = (combLinkArrows tris_K v).map (Φ v) := by
      rw [hLinkFilterMap tris_K htris_card3 u, hπu]
      have hFiltId : (combLinkArrows tris_K v).filter
          (fun arr => decide (u = msCorner αs fan_L v arr)) = combLinkArrows tris_K v := by
        rw [List.filter_eq_self]
        intro arr _
        rw [hUnsplit_corner v arr hNo]
        exact decide_eq_true rfl
      rw [hFiltId]
    have hNoAdj_all : ∀ x : Fin n_V, ¬ IsArcAdj v x := by
      intro x ⟨j, k, _, hcases⟩
      rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hNo ⟨j, List.getElem_mem _⟩
      · exact hNo ⟨j, List.getElem_mem _⟩
    obtain ⟨us, hus_nd, hv_not, hCycOrLin⟩ := (hfans_K v).2
    rcases hCycOrLin with ⟨h3, hPerm_cyc⟩ | ⟨h2, hPerm_lin⟩
    · have hPerm_u : (combLinkArrows T_slit u).Perm ((cycEdgeList us).map (Φ (π u))) := by
        rw [hLink_u, hπu]
        exact hPerm_cyc.map (Φ v)
      have hSub_K : ∀ e ∈ cycEdgeList us, e ∈ combLinkArrows tris_K (π u) := by
        rw [hπu]
        exact fun e he => hPerm_cyc.symm.mem_iff.mp he
      obtain ⟨hInc_u, hFan_u, hBdry_u⟩ := hBuild_cyc u us h3 hus_nd (by rwa [hπu])
        hPerm_u hSub_K (fun r => by rw [hπu]; exact hNoAdj_all _)
      exact ⟨hInc_u, hFan_u, Or.inl ⟨us, hus_nd, hv_not, h3, hPerm_cyc, hBdry_u⟩⟩
    · have hPerm_u : (combLinkArrows T_slit u).Perm ((combLinFanArrows us).map (Φ (π u))) := by
        rw [hLink_u, hπu]
        exact hPerm_lin.map (Φ v)
      have hSub_K : ∀ e ∈ combLinFanArrows us, e ∈ combLinkArrows tris_K (π u) := by
        rw [hπu]
        exact fun e he => hPerm_lin.symm.mem_iff.mp he
      obtain ⟨hInc_u, hFan_u, hBdry_u⟩ := hBuild_lin u us h2 hus_nd (by rwa [hπu])
        hPerm_u hSub_K (fun r _ hr1 => by rw [hπu]; exact hNoAdj_all _)
      rw [hπu] at hBdry_u
      exact ⟨hInc_u, hFan_u, Or.inr ⟨us, h2, hus_nd, hv_not, hPerm_lin, hBdry_u⟩⟩

  have hBT_split : ∀ (j : Fin αs.length) (k : Fin (αs[j.val]'j.isLt).length),
      let v := (αs[j.val]'j.isLt)[k.val]'k.isLt
      let fR := fan_R j k.val
      let fL := fan_L j k.val
      let u_R := Fin.castAdd M_cl v
      let u_L := msCloneL αs v
      ∃ (hR2 : 2 ≤ fR.length) (hL2 : 2 ≤ fL.length),
        ((∃ t ∈ T_slit, u_R ∈ combTriFinset t) ∧ IsValidCombFan (combLinkArrows T_slit u_R) u_R) ∧
        ((∃ t ∈ T_slit, u_L ∈ combTriFinset t) ∧ IsValidCombFan (combLinkArrows T_slit u_L) u_L) ∧
        (∀ b : Fin n_slit, (u_R, b) ∈ combBdryEdges T_slit ↔
          b = msCorner αs fan_L (fR[0]'(by omega)) (fR[1]'(by omega), v)) ∧
        (∀ b : Fin n_slit, (u_L, b) ∈ combBdryEdges T_slit ↔
          b = msCorner αs fan_L (fL[0]'(by omega)) (fL[1]'(by omega), v)) := by
    intro j k v fR fL u_R u_L
    let α := αs[j.val]'j.isLt
    obtain ⟨hClone_ge, _, hCorner_v⟩ := hSplit_props j k
    have hNe_RL : u_L ≠ u_R := by
      intro hEq
      have hval := congrArg Fin.val hEq
      dsimp only [u_R, u_L, v] at hval
      rw [Fin.val_castAdd] at hval
      have := v.isLt
      dsimp only [v] at this
      omega
    obtain ⟨hR2, hL2, hfR_nd, hv_fR, hfL_nd, hv_fL, hPerm_jk,
      hfR0, hfR_last, hfL0, hfL_last, _⟩ := hFan j k
    have hNd_RL : (combLinFanArrows fR ++ combLinFanArrows fL).Nodup :=
      hPerm_jk.nodup_iff.mp (hLinkNodup hdir_nodup v)
    have hDisj_RL : ∀ arr ∈ combLinFanArrows fR, arr ∉ combLinFanArrows fL :=
      fun arr hR hL => (List.nodup_append.mp hNd_RL).2.2 arr hR arr hL rfl
    have hπR : π u_R = v := hπ_castAdd v
    have hπL : π u_L = v := hπ_cloneL v
    have hPerm_uR : (combLinkArrows T_slit u_R).Perm ((combLinFanArrows fR).map (Φ (π u_R))) := by
      rw [hLinkFilterMap tris_K htris_card3 u_R, hπR]
      have hFiltEq :
          ((combLinFanArrows fR ++ combLinFanArrows fL).filter
            (fun arr => decide (u_R = msCorner αs fan_L v arr))) = combLinFanArrows fR := by
        rw [List.filter_append]
        have hF1 : (combLinFanArrows fR).filter
            (fun arr => decide (u_R = msCorner αs fan_L v arr)) = combLinFanArrows fR := by
          rw [List.filter_eq_self]
          intro arr harr
          rw [hCorner_v arr, if_neg (hDisj_RL arr harr)]
          exact decide_eq_true rfl
        have hF2 : (combLinFanArrows fL).filter
            (fun arr => decide (u_R = msCorner αs fan_L v arr)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro arr harr
          rw [hCorner_v arr, if_pos harr, decide_eq_true_eq]
          exact hNe_RL.symm
        rw [hF1, hF2, List.append_nil]
      rw [← hFiltEq]
      exact (hPerm_jk.filter _).map (Φ v)
    have hPerm_uL : (combLinkArrows T_slit u_L).Perm ((combLinFanArrows fL).map (Φ (π u_L))) := by
      rw [hLinkFilterMap tris_K htris_card3 u_L, hπL]
      have hFiltEq :
          ((combLinFanArrows fR ++ combLinFanArrows fL).filter
            (fun arr => decide (u_L = msCorner αs fan_L v arr))) = combLinFanArrows fL := by
        rw [List.filter_append]
        have hF1 : (combLinFanArrows fR).filter
            (fun arr => decide (u_L = msCorner αs fan_L v arr)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro arr harr
          rw [hCorner_v arr, if_neg (hDisj_RL arr harr), decide_eq_true_eq]
          exact hNe_RL
        have hF2 : (combLinFanArrows fL).filter
            (fun arr => decide (u_L = msCorner αs fan_L v arr)) = combLinFanArrows fL := by
          rw [List.filter_eq_self]
          intro arr harr
          rw [hCorner_v arr, if_pos harr]
          exact decide_eq_true rfl
        rw [hF1, hF2, List.nil_append]
      rw [← hFiltEq]
      exact (hPerm_jk.filter _).map (Φ v)
    have hNoAdj_fR : ∀ r : ℕ, 0 < r → ∀ hr1 : r + 1 < fR.length,
        ¬ IsArcAdj v (fR[r]'(Nat.lt_of_succ_lt hr1)) := by
      intro r hr0 hr1 ⟨j', k', hk'_eq, hcases⟩
      have hv_j : v ∈ αs[j.val]'j.isLt := List.getElem_mem k.isLt
      have hv_j' : v ∈ αs[j'.val]'j'.isLt := by
        rcases hcases with ⟨_, hveq⟩ | ⟨_, hveq⟩ <;> exact hveq ▸ List.getElem_mem _
      have hjj' : j' = j := by
        by_contra hne
        exact hαs_disj j' j hne v hv_j' hv_j
      subst j'
      have hα_nd : α.Nodup := (hαs_props j).2.1
      have hk_lt : k.val < α.length := k.isLt
      have hk'_lt : k'.val < α.length := k'.isLt
      rcases hcases with ⟨hk'0, hveq⟩ | ⟨hk'1, hveq⟩
      · have hIdx : k.val = k'.val - 1 :=
          (List.Nodup.getElem_inj_iff hα_nd).mp hveq
        have hk1 : k.val + 1 < α.length := by omega
        have hk'_val : k'.val = k.val + 1 := by omega
        have hBr : fR[r]'(Nat.lt_of_succ_lt hr1) = α[k.val + 1]'hk1 := by
          rw [← hk'_eq]; exact hGetCongr α _ _ hk'_val
        have hLast : fR[fR.length - 1]'(by omega) = α[k.val + 1]'hk1 := by
          rw [hfR_last, dif_pos hk1]
        have hr_eq : r = fR.length - 1 :=
          (List.Nodup.getElem_inj_iff hfR_nd).mp (hBr.trans hLast.symm)
        omega
      · have hIdx : k.val = k'.val + 1 :=
          (List.Nodup.getElem_inj_iff hα_nd).mp hveq
        have hk0 : ¬ (k.val = 0) := by omega
        have hk'_val : k'.val = k.val - 1 := by omega
        have hBr : fR[r]'(Nat.lt_of_succ_lt hr1) =
            α[k.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt) := by
          rw [← hk'_eq]; exact hGetCongr α _ _ hk'_val
        have hFirst : fR[0]'(by omega) =
            α[k.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt) := by
          rw [hfR0, dif_neg hk0]
        have hr_eq : r = 0 :=
          (List.Nodup.getElem_inj_iff hfR_nd).mp (hBr.trans hFirst.symm)
        omega
    have hNoAdj_fL : ∀ r : ℕ, 0 < r → ∀ hr1 : r + 1 < fL.length,
        ¬ IsArcAdj v (fL[r]'(Nat.lt_of_succ_lt hr1)) := by
      intro r hr0 hr1 ⟨j', k', hk'_eq, hcases⟩
      have hv_j : v ∈ αs[j.val]'j.isLt := List.getElem_mem k.isLt
      have hv_j' : v ∈ αs[j'.val]'j'.isLt := by
        rcases hcases with ⟨_, hveq⟩ | ⟨_, hveq⟩ <;> exact hveq ▸ List.getElem_mem _
      have hjj' : j' = j := by
        by_contra hne
        exact hαs_disj j' j hne v hv_j' hv_j
      subst j'
      have hα_nd : α.Nodup := (hαs_props j).2.1
      have hk_lt : k.val < α.length := k.isLt
      have hk'_lt : k'.val < α.length := k'.isLt
      rcases hcases with ⟨hk'0, hveq⟩ | ⟨hk'1, hveq⟩
      · have hIdx : k.val = k'.val - 1 :=
          (List.Nodup.getElem_inj_iff hα_nd).mp hveq
        have hk1 : k.val + 1 < α.length := by omega
        have hk'_val : k'.val = k.val + 1 := by omega
        have hBr : fL[r]'(Nat.lt_of_succ_lt hr1) = α[k.val + 1]'hk1 := by
          rw [← hk'_eq]; exact hGetCongr α _ _ hk'_val
        have hFirst : fL[0]'(by omega) = α[k.val + 1]'hk1 := by
          rw [hfL0, dif_pos hk1]
        have hr_eq : r = 0 :=
          (List.Nodup.getElem_inj_iff hfL_nd).mp (hBr.trans hFirst.symm)
        omega
      · have hIdx : k.val = k'.val + 1 :=
          (List.Nodup.getElem_inj_iff hα_nd).mp hveq
        have hk0 : ¬ (k.val = 0) := by omega
        have hk'_val : k'.val = k.val - 1 := by omega
        have hBr : fL[r]'(Nat.lt_of_succ_lt hr1) =
            α[k.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt) := by
          rw [← hk'_eq]; exact hGetCongr α _ _ hk'_val
        have hLast : fL[fL.length - 1]'(by omega) =
            α[k.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt) := by
          rw [hfL_last, dif_neg hk0]
        have hr_eq : r = fL.length - 1 :=
          (List.Nodup.getElem_inj_iff hfL_nd).mp (hBr.trans hLast.symm)
        omega
    have hSub_fR : ∀ e ∈ combLinFanArrows fR, e ∈ combLinkArrows tris_K (π u_R) := by
      rw [hπR]
      exact fun e he => hPerm_jk.symm.mem_iff.mp (List.mem_append_left _ he)
    have hSub_fL : ∀ e ∈ combLinFanArrows fL, e ∈ combLinkArrows tris_K (π u_L) := by
      rw [hπL]
      exact fun e he => hPerm_jk.symm.mem_iff.mp (List.mem_append_right _ he)
    obtain ⟨hInc_R, hFan_R, hBdry_R⟩ := hBuild_lin u_R fR hR2 hfR_nd (by rwa [hπR])
      hPerm_uR hSub_fR (by rw [hπR]; exact hNoAdj_fR)
    obtain ⟨hInc_L, hFan_L, hBdry_L⟩ := hBuild_lin u_L fL hL2 hfL_nd (by rwa [hπL])
      hPerm_uL hSub_fL (by rw [hπL]; exact hNoAdj_fL)
    rw [hπR] at hBdry_R
    rw [hπL] at hBdry_L
    exact ⟨hR2, hL2, ⟨hInc_R, hFan_R⟩, ⟨hInc_L, hFan_L⟩, hBdry_R, hBdry_L⟩

  have hFans_slit : ∀ u : Fin n_slit,
      (∃ t ∈ T_slit, u ∈ combTriFinset t) ∧ IsValidCombFan (combLinkArrows T_slit u) u := by
    intro u
    by_cases hArc : ∃ j : Fin αs.length, π u ∈ αs[j.val]'j.isLt
    · rcases hArc with ⟨j, hj⟩
      rcases List.mem_iff_getElem.mp hj with ⟨kv, hkv_lt, hkv_eq⟩
      let k : Fin (αs[j.val]'j.isLt).length := ⟨kv, hkv_lt⟩
      obtain ⟨_, _, hR_fan, hL_fan, _, _⟩ := hBT_split j k
      rcases (hSplit_props j k).2.1 u hkv_eq.symm with rfl | rfl
      · exact hR_fan
      · exact hL_fan
    · rw [hUnsplit_fib u hArc]
      exact ⟨(hBT_unsplit (π u) hArc).1, (hBT_unsplit (π u) hArc).2.1⟩

  
  
  
  have hModSuccInj : ∀ (M a b : ℕ), a < M → b < M → (a + 1) % M = (b + 1) % M → a = b := by
    intro M a b ha hb hEq
    by_cases ha1 : a + 1 < M <;> by_cases hb1 : b + 1 < M
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hEq; omega
    · have hbM : b + 1 = M := by omega
      rw [Nat.mod_eq_of_lt ha1, hbM, Nat.mod_self] at hEq; omega
    · have haM : a + 1 = M := by omega
      rw [haM, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hEq; omega
    · omega

  have hCyc_fst : ∀ (L : List (Fin n_V)), (cycEdgeList L).map Prod.fst = L := by
    intro L
    apply List.ext_getElem
    · simp [cycEdgeList]
    · intro i hi1 hi2
      simp [cycEdgeList]

  have hCyc_mem_both : ∀ {L : List (Fin n_V)} {x y : Fin n_V},
      (x, y) ∈ cycEdgeList L → x ∈ L ∧ y ∈ L := by
    intro L x y hxy
    dsimp only [cycEdgeList] at hxy
    rcases List.mem_map.mp hxy with ⟨i, _, hEq⟩
    have hx : L[i.val]'i.isLt = x := congrArg Prod.fst hEq
    have hy : L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = y :=
      congrArg Prod.snd hEq
    exact ⟨hx ▸ List.getElem_mem _, hy ▸ List.getElem_mem _⟩

  have hCyc_out_ex : ∀ {L : List (Fin n_V)}, ∀ x ∈ L, ∃ y : Fin n_V, (x, y) ∈ cycEdgeList L := by
    intro L x hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    refine ⟨L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)), ?_⟩
    dsimp only [cycEdgeList]
    exact List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩

  have hCyc_out_uniq : ∀ {L : List (Fin n_V)}, L.Nodup →
      ∀ {x y₁ y₂ : Fin n_V}, (x, y₁) ∈ cycEdgeList L → (x, y₂) ∈ cycEdgeList L → y₁ = y₂ := by
    intro L hNd x y₁ y₂ h₁ h₂
    dsimp only [cycEdgeList] at h₁ h₂
    rcases List.mem_map.mp h₁ with ⟨i₁, _, heq₁⟩
    rcases List.mem_map.mp h₂ with ⟨i₂, _, heq₂⟩
    have hxEq : L[i₁.val]'i₁.isLt = L[i₂.val]'i₂.isLt :=
      (congrArg Prod.fst heq₁).trans (congrArg Prod.fst heq₂).symm
    have hiEq : i₁.val = i₂.val := (List.Nodup.getElem_inj_iff hNd).mp hxEq
    have hPairEq : (L[i₁.val]'i₁.isLt, L[(i₁.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt))) =
        (L[i₂.val]'i₂.isLt, L[(i₂.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt))) := by
      have : i₁ = i₂ := Fin.ext hiEq
      rw [this]
    exact (congrArg Prod.snd heq₁).symm.trans ((congrArg Prod.snd hPairEq).trans (congrArg Prod.snd heq₂))

  have hCyc_in_uniq : ∀ {L : List (Fin n_V)}, L.Nodup →
      ∀ {x₁ x₂ y : Fin n_V}, (x₁, y) ∈ cycEdgeList L → (x₂, y) ∈ cycEdgeList L → x₁ = x₂ := by
    intro L hNd x₁ x₂ y h₁ h₂
    dsimp only [cycEdgeList] at h₁ h₂
    rcases List.mem_map.mp h₁ with ⟨i₁, _, heq₁⟩
    rcases List.mem_map.mp h₂ with ⟨i₂, _, heq₂⟩
    have hyEq : L[(i₁.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) =
        L[(i₂.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) :=
      (congrArg Prod.snd heq₁).trans (congrArg Prod.snd heq₂).symm
    have hModEq := (List.Nodup.getElem_inj_iff hNd).mp hyEq
    have hiEq : i₁ = i₂ := Fin.ext (hModSuccInj L.length i₁.val i₂.val i₁.isLt i₂.isLt hModEq)
    have hx₁ : L[i₁.val]'i₁.isLt = x₁ := congrArg Prod.fst heq₁
    have hx₂ : L[i₂.val]'i₂.isLt = x₂ := congrArg Prod.fst heq₂
    rw [← hx₁, ← hx₂, hiEq]

  have hCycGet_mem : ∀ (L : List (Fin n_V)) (hL : 0 < L.length) (m : ℤ),
      cycGet L hL m ∈ L := by
    intro L hL m
    dsimp only [cycGet]
    exact List.getElem_mem _

  have hCycGet_step : ∀ (L : List (Fin n_V)) (hL : 0 < L.length) (m : ℤ),
      (cycGet L hL m, cycGet L hL (m + 1)) ∈ cycEdgeList L := by
    intro L hL m
    let M : ℕ := L.length
    have hM_zpos : (0 : ℤ) < (M : ℤ) := by omega
    let q : ℕ := (m % (M : ℤ)).toNat
    have hq_nonneg : 0 ≤ m % (M : ℤ) := Int.emod_nonneg m (ne_of_gt hM_zpos)
    have hq_lt_z : m % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos m hM_zpos
    have hq_z : (q : ℤ) = m % (M : ℤ) := Int.toNat_of_nonneg hq_nonneg
    have hq_lt : q < M := by omega
    have hm_decomp : m + 1 = ((q : ℤ) + 1) + (m / (M : ℤ)) * (M : ℤ) := by
      have hdiv := Int.emod_add_mul_ediv m (M : ℤ)
      linarith
    have hmod_step : (m + 1) % (M : ℤ) = ((q : ℤ) + 1) % (M : ℤ) := by
      rw [hm_decomp, Int.add_mul_emod_self_right]
    have htoNat_step : ((m + 1) % (M : ℤ)).toNat = (q + 1) % M := by
      rw [hmod_step]
      by_cases hq1 : q + 1 < M
      · rw [Int.emod_eq_of_lt (by omega) (by omega), Nat.mod_eq_of_lt hq1]
        omega
      · have hqM : q + 1 = M := by omega
        have hqM_z : (q : ℤ) + 1 = (M : ℤ) := by omega
        rw [hqM_z, Int.emod_self, hqM, Nat.mod_self]
        rfl
    dsimp only [cycEdgeList, cycGet]
    refine List.mem_map.mpr ⟨⟨q, hq_lt⟩, List.mem_finRange _, ?_⟩
    apply Prod.ext
    · rfl
    · dsimp only
      exact hGetCongr L _ _ htoNat_step.symm

  have hCycGet_rev_top : ∀ m : ℤ,
      cycGet c_top.reverse hRev_top m = cycGet c_top hTop (-1 - m) := by
    intro m
    let M : ℕ := c_top.length
    have hLenRev : c_top.reverse.length = M := c_top.length_reverse
    have hM_zpos : (0 : ℤ) < (M : ℤ) := by omega
    let q : ℕ := (m % (M : ℤ)).toNat
    have hq_nonneg : 0 ≤ m % (M : ℤ) := Int.emod_nonneg m (ne_of_gt hM_zpos)
    have hq_lt_z : m % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos m hM_zpos
    have hq_z : (q : ℤ) = m % (M : ℤ) := Int.toNat_of_nonneg hq_nonneg
    have hq_lt : q < M := by omega
    have hneg_decomp : -1 - m = ((M - 1 - q : ℕ) : ℤ) + (-(m / (M : ℤ)) - 1) * (M : ℤ) := by
      have hdiv := Int.emod_add_mul_ediv m (M : ℤ)
      have hsub : ((M - 1 - q : ℕ) : ℤ) = (M : ℤ) - 1 - (q : ℤ) := by omega
      rw [hsub]
      linarith
    have hneg_mod : (-1 - m) % (M : ℤ) = ((M - 1 - q : ℕ) : ℤ) := by
      rw [hneg_decomp, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hneg_toNat : ((-1 - m) % (M : ℤ)).toNat = M - 1 - q := by
      rw [hneg_mod]
      omega
    dsimp only [cycGet]
    have hq_eq : (m % (c_top.reverse.length : ℤ)).toNat = q := by
      dsimp only [q]
      rw [hLenRev]
    rw [List.getElem_reverse]
    exact hGetCongr c_top _ _
      (by change c_top.length - 1 - (m % (c_top.reverse.length : ℤ)).toNat =
            ((-1 - m) % (M : ℤ)).toNat
          rw [hq_eq, hneg_toNat])

  have hCycGet_top_dec : ∀ m : ℤ,
      (cycGet c_top.reverse hRev_top m, cycGet c_top.reverse hRev_top (m - 1)) ∈
        cycEdgeList c_top := by
    intro m
    rw [hCycGet_rev_top m, hCycGet_rev_top (m - 1),
        show -1 - (m - 1) = (-1 - m) + 1 from by ring]
    exact hCycGet_step c_top hTop (-1 - m)

  have hEnd_bot_eq : ∀ (j : Fin αs.length) (k : Fin (αs[j.val]'j.isLt).length),
      k.val = 0 → (αs[j.val]'j.isLt)[k.val]'k.isLt = cycGet c_bot hBot (m_bot j) := by
    intro j k hk0
    have h2 := (hαs_props j).1
    rw [← hEnd_bot j (by omega)]
    exact hGetCongr (αs[j.val]'j.isLt) _ _ hk0

  have hEnd_top_eq : ∀ (j : Fin αs.length) (k : Fin (αs[j.val]'j.isLt).length),
      k.val = (αs[j.val]'j.isLt).length - 1 →
      (αs[j.val]'j.isLt)[k.val]'k.isLt = cycGet c_top.reverse hRev_top (m_top j) := by
    intro j k hk_last
    have h2 := (hαs_props j).1
    rw [← hEnd_top j (by omega)]
    exact hGetCongr (αs[j.val]'j.isLt) _ _ hk_last

  have hArc_bot_iff : ∀ (j : Fin αs.length) (k : Fin (αs[j.val]'j.isLt).length),
      (αs[j.val]'j.isLt)[k.val]'k.isLt ∈ c_bot ↔ k.val = 0 := by
    intro j k
    let α := αs[j.val]'j.isLt
    have hα2 : 2 ≤ α.length := (hαs_props j).1
    have hk_lt : k.val < α.length := k.isLt
    constructor
    · intro hMemBot
      by_contra hk0
      by_cases hk1 : k.val + 1 < α.length
      · exact ((hαs_props j).2.2.2.2 k (by omega) hk1).1 hMemBot
      · have hk_last : k.val = α.length - 1 := by omega
        have hEqTop : α[k.val]'k.isLt = cycGet c_top.reverse hRev_top (m_top j) :=
          hEnd_top_eq j k hk_last
        have hInTop : α[k.val]'k.isLt ∈ c_top :=
          List.mem_reverse.mp (hEqTop ▸ hCycGet_mem c_top.reverse hRev_top (m_top j))
        exact hc_disj _ hMemBot hInTop
    · intro hk0
      have hEqBot : α[k.val]'k.isLt = cycGet c_bot hBot (m_bot j) :=
        hEnd_bot_eq j k hk0
      exact hEqBot ▸ hCycGet_mem c_bot hBot (m_bot j)

  have hArc_top_iff : ∀ (j : Fin αs.length) (k : Fin (αs[j.val]'j.isLt).length),
      (αs[j.val]'j.isLt)[k.val]'k.isLt ∈ c_top ↔ ¬ (k.val + 1 < (αs[j.val]'j.isLt).length) := by
    intro j k
    let α := αs[j.val]'j.isLt
    have hα2 : 2 ≤ α.length := (hαs_props j).1
    have hk_lt : k.val < α.length := k.isLt
    constructor
    · intro hMemTop hk1
      by_cases hk0 : k.val = 0
      · have hInBot : α[k.val]'k.isLt ∈ c_bot := (hArc_bot_iff j k).mpr hk0
        exact hc_disj _ hInBot hMemTop
      · exact ((hαs_props j).2.2.2.2 k (by omega) hk1).2 hMemTop
    · intro hNotLt
      dsimp only [α] at hα2 hk_lt
      have hk_last : k.val = (αs[j.val]'j.isLt).length - 1 := by omega
      have hEqTop : α[k.val]'k.isLt = cycGet c_top.reverse hRev_top (m_top j) :=
        hEnd_top_eq j k hk_last
      exact List.mem_reverse.mp (hEqTop ▸ hCycGet_mem c_top.reverse hRev_top (m_top j))

  let B₁ : List (Fin n_slit × Fin n_slit) :=
    (List.finRange αs.length).flatMap (fun j =>
      (combLinFanArrows (αs[j.val]'j.isLt)).map (fun e => (msCloneL αs e.1, msCloneL αs e.2)))
  let B₂ : List (Fin n_slit × Fin n_slit) :=
    (cycEdgeList c_top).map (fun e => (msCloneL αs e.1, Fin.castAdd M_cl e.2))
  let B₃ : List (Fin n_slit × Fin n_slit) :=
    (List.finRange αs.length).flatMap (fun j =>
      (combLinFanArrows (αs[j.val]'j.isLt)).map (fun e => (Fin.castAdd M_cl e.2, Fin.castAdd M_cl e.1)))
  let B₄ : List (Fin n_slit × Fin n_slit) :=
    (cycEdgeList c_bot).map (fun e => (Fin.castAdd M_cl e.1, msCloneL αs e.2))

  have hB₁_fst_props : ∀ x ∈ B₁.map Prod.fst,
      n_V ≤ x.val ∧ (∃ j : Fin αs.length, π x ∈ αs[j.val]'j.isLt) ∧ π x ∉ c_top := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    dsimp only [B₁] at hp
    rcases List.mem_flatMap.mp hp with ⟨j, _, hm⟩
    rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
    dsimp only [combLinFanArrows] at he
    rcases List.mem_map.mp he with ⟨r, _, rfl⟩
    let k : Fin (αs[j.val]'j.isLt).length :=
      ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _)⟩
    have hπx : π (msCloneL αs ((αs[j.val]'j.isLt)[k.val]'k.isLt)) =
        (αs[j.val]'j.isLt)[k.val]'k.isLt := hπ_cloneL _
    refine ⟨(hSplit_props j k).1, ⟨j, ?_⟩, ?_⟩
    · rw [hπx]; exact List.getElem_mem k.isLt
    · rw [hπx, hArc_top_iff j k]
      have hk1 : k.val + 1 < (αs[j.val]'j.isLt).length := Nat.add_lt_of_lt_sub r.isLt
      exact not_not.mpr hk1

  have hB₂_fst_props : ∀ x ∈ B₂.map Prod.fst,
      π x ∈ c_top ∧ ((∃ j : Fin αs.length, π x ∈ αs[j.val]'j.isLt) → n_V ≤ x.val) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    dsimp only [B₂] at hp
    rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
    have he1 : e.1 ∈ c_top := (hCyc_mem_both he).1
    have hπx : π (msCloneL αs e.1) = e.1 := hπ_cloneL e.1
    refine ⟨by dsimp only; rwa [hπx], ?_⟩
    rintro ⟨j, hj⟩
    rw [hπx] at hj
    rcases List.mem_iff_getElem.mp hj with ⟨kv, hkv_lt, hkv_eq⟩
    have hge := (hSplit_props j ⟨kv, hkv_lt⟩).1
    dsimp only at hge
    rwa [hkv_eq] at hge

  have hB₃_fst_props : ∀ x ∈ B₃.map Prod.fst,
      x.val < n_V ∧ (∃ j : Fin αs.length, π x ∈ αs[j.val]'j.isLt) ∧ π x ∉ c_bot := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    dsimp only [B₃] at hp
    rcases List.mem_flatMap.mp hp with ⟨j, _, hm⟩
    rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
    dsimp only [combLinFanArrows] at he
    rcases List.mem_map.mp he with ⟨r, _, rfl⟩
    let k : Fin (αs[j.val]'j.isLt).length := ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩
    have hπx : π (Fin.castAdd M_cl ((αs[j.val]'j.isLt)[k.val]'k.isLt)) =
        (αs[j.val]'j.isLt)[k.val]'k.isLt := hπ_castAdd _
    refine ⟨by rw [Fin.val_castAdd]; exact ((αs[j.val]'j.isLt)[k.val]'k.isLt).isLt,
      ⟨j, ?_⟩, ?_⟩
    · rw [hπx]; exact List.getElem_mem k.isLt
    · rw [hπx, hArc_bot_iff j k]
      dsimp [k]; omega

  have hB₄_fst_props : ∀ x ∈ B₄.map Prod.fst, x.val < n_V ∧ π x ∈ c_bot := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    dsimp only [B₄] at hp
    rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
    exact ⟨by rw [Fin.val_castAdd]; exact e.1.isLt,
      (hπ_castAdd e.1).symm ▸ (hCyc_mem_both he).1⟩

  have hB₁_fst_nd : (B₁.map Prod.fst).Nodup := by
    refine List.Nodup.of_map π ?_
    have hMapEq : (B₁.map Prod.fst).map π =
        (List.finRange αs.length).flatMap
          (fun j => (combLinFanArrows (αs[j.val]'j.isLt)).map Prod.fst) := by
      dsimp only [B₁]
      rw [List.map_flatMap, List.map_flatMap]
      refine congrArg (List.flatMap · (List.finRange αs.length)) ?_
      funext j
      rw [List.map_map, List.map_map]
      refine List.map_congr_left ?_
      intro e _
      exact hπ_cloneL e.1
    rw [hMapEq, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro j _
      let α := αs[j.val]'j.isLt
      have hα_nd : α.Nodup := (hαs_props j).2.1
      dsimp only [combLinFanArrows]
      rw [List.map_map, List.nodup_map_iff_inj_on (List.nodup_finRange _)]
      intro r₁ _ r₂ _ heq
      dsimp only [Function.comp_apply] at heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hα_nd).mp heq)
    · refine (List.nodup_finRange αs.length).imp (fun {i j} hij u hu_i hu_j => ?_)
      rcases List.mem_map.mp hu_i with ⟨p₁, hp₁, rfl⟩
      rcases List.mem_map.mp hu_j with ⟨p₂, hp₂, hEq⟩
      exact hαs_disj i j hij p₁.1 (hMemLinArrows hp₁).1 (hEq ▸ (hMemLinArrows hp₂).1)

  have hB₂_fst_nd : (B₂.map Prod.fst).Nodup := by
    refine List.Nodup.of_map π ?_
    have hMapEq : (B₂.map Prod.fst).map π = c_top := by
      dsimp only [B₂]
      rw [List.map_map, List.map_map]
      have : (cycEdgeList c_top).map ((π ∘ Prod.fst) ∘ fun e => (msCloneL αs e.1, Fin.castAdd M_cl e.2)) =
          (cycEdgeList c_top).map Prod.fst := by
        refine List.map_congr_left ?_
        intro e _
        exact hπ_cloneL e.1
      rw [this, hCyc_fst]
    rwa [hMapEq]

  have hB₃_fst_nd : (B₃.map Prod.fst).Nodup := by
    refine List.Nodup.of_map π ?_
    have hMapEq : (B₃.map Prod.fst).map π =
        (List.finRange αs.length).flatMap
          (fun j => (combLinFanArrows (αs[j.val]'j.isLt)).map Prod.snd) := by
      dsimp only [B₃]
      rw [List.map_flatMap, List.map_flatMap]
      refine congrArg (List.flatMap · (List.finRange αs.length)) ?_
      funext j
      rw [List.map_map, List.map_map]
      refine List.map_congr_left ?_
      intro e _
      exact hπ_castAdd e.2
    rw [hMapEq, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro j _
      let α := αs[j.val]'j.isLt
      have hα_nd : α.Nodup := (hαs_props j).2.1
      dsimp only [combLinFanArrows]
      rw [List.map_map, List.nodup_map_iff_inj_on (List.nodup_finRange _)]
      intro r₁ _ r₂ _ heq
      dsimp only [Function.comp_apply] at heq
      have h1 := (List.Nodup.getElem_inj_iff hα_nd).mp heq
      exact Fin.ext (by omega)
    · refine (List.nodup_finRange αs.length).imp (fun {i j} hij u hu_i hu_j => ?_)
      rcases List.mem_map.mp hu_i with ⟨p₁, hp₁, rfl⟩
      rcases List.mem_map.mp hu_j with ⟨p₂, hp₂, hEq⟩
      exact hαs_disj i j hij p₁.2 (hMemLinArrows hp₁).2 (hEq ▸ (hMemLinArrows hp₂).2)

  have hB₄_fst_nd : (B₄.map Prod.fst).Nodup := by
    refine List.Nodup.of_map π ?_
    have hMapEq : (B₄.map Prod.fst).map π = c_bot := by
      dsimp only [B₄]
      rw [List.map_map, List.map_map]
      have : (cycEdgeList c_bot).map ((π ∘ Prod.fst) ∘ fun e => (Fin.castAdd M_cl e.1, msCloneL αs e.2)) =
          (cycEdgeList c_bot).map Prod.fst := by
        refine List.map_congr_left ?_
        intro e _
        exact hπ_castAdd e.1
      rw [this, hCyc_fst]
    rwa [hMapEq]

  have hModel_nodup : (msModelBdryEdges c_bot c_top αs).Nodup := by
    refine List.Nodup.of_map Prod.fst ?_
    change (((B₁ ++ B₂ ++ B₃) ++ B₄).map Prod.fst).Nodup
    simp only [List.map_append]
    have h12 : (B₁.map Prod.fst ++ B₂.map Prod.fst).Nodup :=
      List.nodup_append'.mpr ⟨hB₁_fst_nd, hB₂_fst_nd, fun x hx1 hx2 =>
        (hB₁_fst_props x hx1).2.2 (hB₂_fst_props x hx2).1⟩
    have h123 : ((B₁.map Prod.fst ++ B₂.map Prod.fst) ++ B₃.map Prod.fst).Nodup :=
      List.nodup_append'.mpr ⟨h12, hB₃_fst_nd, fun x hx12 hx3 => by
        obtain ⟨hx_lt, hx_arc, _⟩ := hB₃_fst_props x hx3
        rcases List.mem_append.mp hx12 with hx1 | hx2
        · have := (hB₁_fst_props x hx1).1; omega
        · have := (hB₂_fst_props x hx2).2 hx_arc; omega⟩
    exact List.nodup_append'.mpr ⟨h123, hB₄_fst_nd, fun x hx123 hx4 => by
      obtain ⟨hx_lt, hx_bot⟩ := hB₄_fst_props x hx4
      rcases List.mem_append.mp hx123 with hx12 | hx3
      · rcases List.mem_append.mp hx12 with hx1 | hx2
        · have := (hB₁_fst_props x hx1).1; omega
        · exact hc_disj (π x) hx_bot (hB₂_fst_props x hx2).1
      · exact (hB₃_fst_props x hx3).2.2 hx_bot⟩

  have hBM_mem_iff : ∀ (a b : Fin n_slit),
      (a, b) ∈ msModelBdryEdges c_bot c_top αs ↔
        (a, b) ∈ B₁ ∨ (a, b) ∈ B₂ ∨ (a, b) ∈ B₃ ∨ (a, b) ∈ B₄ := by
    intro a b
    change (a, b) ∈ ((B₁ ++ B₂) ++ B₃) ++ B₄ ↔ _
    simp only [List.mem_append, or_assoc]

  have hBM_unsplit : ∀ (v : Fin n_V),
      ¬ (∃ j : Fin αs.length, v ∈ αs[j.val]'j.isLt) →
      (v ∉ c_bot ∧ v ∉ c_top →
        ∀ b : Fin n_slit, (Fin.castAdd M_cl v, b) ∉ msModelBdryEdges c_bot c_top αs) ∧
      (∀ w : Fin n_V, (v, w) ∈ cycEdgeList c_top →
        ∀ b : Fin n_slit, (Fin.castAdd M_cl v, b) ∈ msModelBdryEdges c_bot c_top αs ↔
          b = Fin.castAdd M_cl w) ∧
      (∀ w : Fin n_V, (v, w) ∈ cycEdgeList c_bot →
        ∀ b : Fin n_slit, (Fin.castAdd M_cl v, b) ∈ msModelBdryEdges c_bot c_top αs ↔
          b = msCloneL αs w) := by
    intro v hNo
    let a := Fin.castAdd M_cl v
    have hπa : π a = v := hπ_castAdd v
    have ha_clone : msCloneL αs v = a := hUnsplit_cloneL v hNo
    have hNotB1 : ∀ b : Fin n_slit, (a, b) ∉ B₁ := fun b h =>
      hNo (hπa ▸ (hB₁_fst_props a (List.mem_map_of_mem h)).2.1)
    have hNotB3 : ∀ b : Fin n_slit, (a, b) ∉ B₃ := fun b h =>
      hNo (hπa ▸ (hB₃_fst_props a (List.mem_map_of_mem h)).2.1)
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hv_nbot, hv_ntop⟩ b hMem
      rcases (hBM_mem_iff a b).mp hMem with h1 | h2 | h3 | h4
      · exact hNotB1 b h1
      · exact hv_ntop (hπa ▸ (hB₂_fst_props a (List.mem_map_of_mem h2)).1)
      · exact hNotB3 b h3
      · exact hv_nbot (hπa ▸ (hB₄_fst_props a (List.mem_map_of_mem h4)).2)
    · intro w hvw_top b
      have hv_top : v ∈ c_top := (hCyc_mem_both hvw_top).1
      have hv_nbot : v ∉ c_bot := fun hb => hc_disj v hb hv_top
      rw [hBM_mem_iff]
      constructor
      · rintro (h1 | h2 | h3 | h4)
        · exact False.elim (hNotB1 b h1)
        · dsimp only [B₂] at h2
          rcases List.mem_map.mp h2 with ⟨e, he, hEq⟩
          have he1 : e.1 = v := hCloneL_inj ((congrArg Prod.fst hEq).trans ha_clone.symm)
          have he2 : e.2 = w := hCyc_out_uniq hc_top_nodup (by rwa [← he1] at hvw_top) he |> Eq.symm
          exact (congrArg Prod.snd hEq).symm.trans (by rw [he2])
        · exact False.elim (hNotB3 b h3)
        · exact False.elim (hv_nbot (hπa ▸ (hB₄_fst_props a (List.mem_map_of_mem h4)).2))
      · rintro rfl
        right; left
        dsimp only [B₂]
        exact List.mem_map.mpr ⟨(v, w), hvw_top, by rw [ha_clone]⟩
    · intro w hvw_bot b
      have hv_bot : v ∈ c_bot := (hCyc_mem_both hvw_bot).1
      have hv_ntop : v ∉ c_top := hc_disj v hv_bot
      rw [hBM_mem_iff]
      constructor
      · rintro (h1 | h2 | h3 | h4)
        · exact False.elim (hNotB1 b h1)
        · exact False.elim (hv_ntop (hπa ▸ (hB₂_fst_props a (List.mem_map_of_mem h2)).1))
        · exact False.elim (hNotB3 b h3)
        · dsimp only [B₄] at h4
          rcases List.mem_map.mp h4 with ⟨e, he, hEq⟩
          have he1 : e.1 = v := hCastAdd_inj (congrArg Prod.fst hEq)
          have he2 : e.2 = w := (hCyc_out_uniq hc_bot_nodup (by rwa [← he1] at hvw_bot) he).symm
          exact (congrArg Prod.snd hEq).symm.trans (by rw [he2])
      · rintro rfl
        right; right; right
        dsimp only [B₄]
        exact List.mem_map.mpr ⟨(v, w), hvw_bot, rfl⟩

  have hBM_split : ∀ (j : Fin αs.length) (k : Fin (αs[j.val]'j.isLt).length),
      let α := αs[j.val]'j.isLt
      let v := α[k.val]'k.isLt
      (∀ b : Fin n_slit,
        (Fin.castAdd M_cl v, b) ∈ msModelBdryEdges c_bot c_top αs ↔
          b = (if hk0 : k.val = 0 then msCloneL αs (cycGet c_bot hBot (m_bot j + 1))
               else Fin.castAdd M_cl (α[k.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)))) ∧
      (∀ b : Fin n_slit,
        (msCloneL αs v, b) ∈ msModelBdryEdges c_bot c_top αs ↔
          b = (if hk1 : k.val + 1 < α.length then msCloneL αs (α[k.val + 1]'hk1)
               else Fin.castAdd M_cl (cycGet c_top.reverse hRev_top (m_top j - 1)))) := by
    intro j k α v
    have hα2 : 2 ≤ α.length := (hαs_props j).1
    have hα_nd : α.Nodup := (hαs_props j).2.1
    have hk_lt : k.val < α.length := k.isLt
    have hv_arc : ∃ j' : Fin αs.length, v ∈ αs[j'.val]'j'.isLt := ⟨j, List.getElem_mem k.isLt⟩
    let u_R := Fin.castAdd M_cl v
    let u_L := msCloneL αs v
    have huR_lt : u_R.val < n_V := by rw [Fin.val_castAdd]; exact v.isLt
    have huL_ge : n_V ≤ u_L.val := (hSplit_props j k).1
    refine ⟨?_, ?_⟩
    · intro b
      have hNotB1 : (u_R, b) ∉ B₁ := fun h => by
        have := (hB₁_fst_props u_R (List.mem_map_of_mem h)).1; omega
      have hNotB2 : (u_R, b) ∉ B₂ := fun h => by
        have := (hB₂_fst_props u_R (List.mem_map_of_mem h)).2 (by rwa [hπ_castAdd]); omega
      by_cases hk0 : k.val = 0
      · rw [dif_pos hk0, hBM_mem_iff]
        have hv_eq_bot : v = cycGet c_bot hBot (m_bot j) := hEnd_bot_eq j k hk0
        have hEdgeBot : (v, cycGet c_bot hBot (m_bot j + 1)) ∈ cycEdgeList c_bot := by
          rw [hv_eq_bot]; exact hCycGet_step c_bot hBot (m_bot j)
        have hNotB3 : (u_R, b) ∉ B₃ := fun h =>
          (hB₃_fst_props u_R (List.mem_map_of_mem h)).2.2
            (by rw [hπ_castAdd]; exact (hArc_bot_iff j k).mpr hk0)
        constructor
        · rintro (h1 | h2 | h3 | h4)
          · exact False.elim (hNotB1 h1)
          · exact False.elim (hNotB2 h2)
          · exact False.elim (hNotB3 h3)
          · dsimp only [B₄] at h4
            rcases List.mem_map.mp h4 with ⟨e, he, hEq⟩
            have he1 : e.1 = v := hCastAdd_inj (congrArg Prod.fst hEq)
            have he2 : e.2 = cycGet c_bot hBot (m_bot j + 1) :=
              (hCyc_out_uniq hc_bot_nodup (by rwa [← he1] at hEdgeBot) he).symm
            exact (congrArg Prod.snd hEq).symm.trans (by rw [he2])
        · rintro rfl
          right; right; right
          dsimp only [B₄]
          exact List.mem_map.mpr ⟨(v, cycGet c_bot hBot (m_bot j + 1)), hEdgeBot, rfl⟩
      · rw [dif_neg hk0, hBM_mem_iff]
        have hv_nbot : v ∉ c_bot := fun hb => hk0 ((hArc_bot_iff j k).mp hb)
        have hNotB4 : (u_R, b) ∉ B₄ := fun h =>
          hv_nbot (hπ_castAdd v ▸ (hB₄_fst_props u_R (List.mem_map_of_mem h)).2)
        constructor
        · rintro (h1 | h2 | h3 | h4)
          · exact False.elim (hNotB1 h1)
          · exact False.elim (hNotB2 h2)
          · dsimp only [B₃] at h3
            rcases List.mem_flatMap.mp h3 with ⟨j', _, hm⟩
            rcases List.mem_map.mp hm with ⟨e, he, hEq⟩
            dsimp only [combLinFanArrows] at he
            rcases List.mem_map.mp he with ⟨r, _, rfl⟩
            have he2_v : (αs[j'.val]'j'.isLt)[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt) = v :=
              hCastAdd_inj (congrArg Prod.fst hEq)
            have hjj' : j' = j := by
              by_contra hne
              exact hαs_disj j' j hne v (he2_v ▸ List.getElem_mem _) (List.getElem_mem k.isLt)
            subst j'
            have hr1 : r.val + 1 = k.val := (List.Nodup.getElem_inj_iff hα_nd).mp he2_v
            have hr_eq : r.val = k.val - 1 := by omega
            dsimp only at hEq
            exact (congrArg Prod.snd hEq).symm.trans
              (congrArg (Fin.castAdd M_cl) (hGetCongr α _ _ hr_eq))
          · exact False.elim (hNotB4 h4)
        · rintro rfl
          right; right; left
          dsimp only [B₃]
          let r : Fin (α.length - 1) := ⟨k.val - 1, by omega⟩
          refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨
            (α[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _)),
             α[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt)),
            List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩, ?_⟩⟩
          apply Prod.ext
          · exact congrArg (Fin.castAdd M_cl) (hGetCongr α _ _ (by dsimp [r]; omega))
          · rfl
    · intro b
      have hNotB3 : (u_L, b) ∉ B₃ := fun h => by
        have := (hB₃_fst_props u_L (List.mem_map_of_mem h)).1; omega
      have hNotB4 : (u_L, b) ∉ B₄ := fun h => by
        have := (hB₄_fst_props u_L (List.mem_map_of_mem h)).1; omega
      by_cases hk1 : k.val + 1 < α.length
      · rw [dif_pos hk1, hBM_mem_iff]
        have hv_ntop : v ∉ c_top := fun ht => (hArc_top_iff j k).mp ht hk1
        have hNotB2 : (u_L, b) ∉ B₂ := fun h =>
          hv_ntop (hπ_cloneL v ▸ (hB₂_fst_props u_L (List.mem_map_of_mem h)).1)
        constructor
        · rintro (h1 | h2 | h3 | h4)
          · dsimp only [B₁] at h1
            rcases List.mem_flatMap.mp h1 with ⟨j', _, hm⟩
            rcases List.mem_map.mp hm with ⟨e, he, hEq⟩
            dsimp only [combLinFanArrows] at he
            rcases List.mem_map.mp he with ⟨r, _, rfl⟩
            have he1_v : (αs[j'.val]'j'.isLt)[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _)) = v :=
              hCloneL_inj (congrArg Prod.fst hEq)
            have hjj' : j' = j := by
              by_contra hne
              exact hαs_disj j' j hne v (he1_v ▸ List.getElem_mem _) (List.getElem_mem k.isLt)
            subst j'
            have hr_eq : r.val = k.val := (List.Nodup.getElem_inj_iff hα_nd).mp he1_v
            have hr1_lt : r.val + 1 < α.length := Nat.add_lt_of_lt_sub r.isLt
            dsimp only at hEq
            exact (congrArg Prod.snd hEq).symm.trans
              (congrArg (msCloneL αs) (hGetCongr α _ _ (by omega)))
          · exact False.elim (hNotB2 h2)
          · exact False.elim (hNotB3 h3)
          · exact False.elim (hNotB4 h4)
        · rintro rfl
          left
          dsimp only [B₁]
          let r : Fin (α.length - 1) := ⟨k.val, by omega⟩
          exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨
            (α[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _)),
             α[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt)),
            List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩, rfl⟩⟩
      · rw [dif_neg hk1, hBM_mem_iff]
        have hv_top : v ∈ c_top := (hArc_top_iff j k).mpr hk1
        have hNotB1 : (u_L, b) ∉ B₁ := fun h =>
          (hB₁_fst_props u_L (List.mem_map_of_mem h)).2.2 (by rwa [hπ_cloneL])
        have hv_eq_top : v = cycGet c_top.reverse hRev_top (m_top j) := by
          dsimp only [α] at hk1 hk_lt hα2
          exact hEnd_top_eq j k (by omega)
        have hEdgeTop : (v, cycGet c_top.reverse hRev_top (m_top j - 1)) ∈ cycEdgeList c_top := by
          rw [hv_eq_top]; exact hCycGet_top_dec (m_top j)
        constructor
        · rintro (h1 | h2 | h3 | h4)
          · exact False.elim (hNotB1 h1)
          · dsimp only [B₂] at h2
            rcases List.mem_map.mp h2 with ⟨e, he, hEq⟩
            have he1 : e.1 = v := hCloneL_inj (congrArg Prod.fst hEq)
            have he2 : e.2 = cycGet c_top.reverse hRev_top (m_top j - 1) :=
              (hCyc_out_uniq hc_top_nodup (by rwa [← he1] at hEdgeTop) he).symm
            exact (congrArg Prod.snd hEq).symm.trans (by rw [he2])
          · exact False.elim (hNotB3 h3)
          · exact False.elim (hNotB4 h4)
        · rintro rfl
          right; left
          dsimp only [B₂]
          exact List.mem_map.mpr ⟨(v, cycGet c_top.reverse hRev_top (m_top j - 1)), hEdgeTop, rfl⟩

  have hOut_model : ∀ u : Fin n_slit,
      ((∃ j : Fin αs.length, π u ∈ αs[j.val]'j.isLt) ∨ π u ∈ c_bot) →
      ∃ b : Fin n_slit, (u, b) ∈ msModelBdryEdges c_bot c_top αs := by
    intro u hCond
    by_cases hArc : ∃ j : Fin αs.length, π u ∈ αs[j.val]'j.isLt
    · rcases hArc with ⟨j, hj⟩
      rcases List.mem_iff_getElem.mp hj with ⟨kv, hkv_lt, hkv_eq⟩
      let k : Fin (αs[j.val]'j.isLt).length := ⟨kv, hkv_lt⟩
      obtain ⟨hR_iff, hL_iff⟩ := hBM_split j k
      rcases (hSplit_props j k).2.1 u hkv_eq.symm with rfl | rfl
      · exact ⟨_, (hR_iff _).mpr rfl⟩
      · exact ⟨_, (hL_iff _).mpr rfl⟩
    · rcases hCond with hArc' | hBot_u
      · exact False.elim (hArc hArc')
      · obtain ⟨w, hvw⟩ := hCyc_out_ex (π u) hBot_u
        rw [hUnsplit_fib u hArc]
        exact ⟨msCloneL αs w, ((hBM_unsplit (π u) hArc).2.2 w hvw _).mpr rfl⟩

  
  
  
  have hEval_top : ∀ {v w y : Fin n_V},
      (v, w) ∈ cycEdgeList c_top →
      msCorner αs fan_L w (y, v) = Fin.castAdd M_cl w := by
    intro v w y hvw
    have hv_top : v ∈ c_top := (hCyc_mem_both hvw).1
    have hw_top : w ∈ c_top := (hCyc_mem_both hvw).2
    by_cases hArc_w : ∃ j' : Fin αs.length, w ∈ αs[j'.val]'j'.isLt
    · rcases hArc_w with ⟨j', hj'⟩
      rcases List.mem_iff_getElem.mp hj' with ⟨kv', hkv'_lt, hkv'_eq⟩
      let k' : Fin (αs[j'.val]'j'.isLt).length := ⟨kv', hkv'_lt⟩
      let α' := αs[j'.val]'j'.isLt
      have hα'2 : 2 ≤ α'.length := (hαs_props j').1
      have hw_k' : α'[k'.val]'k'.isLt = w := hkv'_eq
      have hNotLt : ¬ (k'.val + 1 < α'.length) :=
        (hArc_top_iff j' k').mp (hw_k'.symm ▸ hw_top)
      have hk'_lt : k'.val < α'.length := k'.isLt
      have hk'_last : k'.val = α'.length - 1 := by omega
      have hw_cyc : w = cycGet c_top.reverse hRev_top (m_top j') := by
        rw [← hw_k']
        exact hEnd_top_eq j' k' hk'_last
      have hInTop' : (cycGet c_top.reverse hRev_top (m_top j' + 1), w) ∈ cycEdgeList c_top := by
        rw [hw_cyc]
        have h := hCycGet_top_dec (m_top j' + 1)
        rwa [show m_top j' + 1 - 1 = m_top j' from by ring] at h
      have hv_eq : v = cycGet c_top.reverse hRev_top (m_top j' + 1) :=
        hCyc_in_uniq hc_top_nodup hvw hInTop'
      obtain ⟨hR2', _hL2', _, _, _, _, _, _, hfR_last', _, _, hExcl'⟩ := hFan j' k'
      have hv_fR : v ∈ fan_R j' k'.val := by
        have hLastEq : (fan_R j' k'.val)[(fan_R j' k'.val).length - 1]'(by omega) = v := by
          rw [hfR_last', dif_neg hNotLt, hv_eq]
        exact hLastEq ▸ List.getElem_mem _
      have hNotArrL : (y, v) ∉ combLinFanArrows (fan_L j' k'.val) := by
        intro hInL
        have hv_fL : v ∈ fan_L j' k'.val := (hMemLinArrows hInL).2
        rcases hExcl' v hv_fR hv_fL with ⟨_, hv_prev⟩ | ⟨hk1, _⟩
        · let k_prev : Fin α'.length := ⟨k'.val - 1, by omega⟩
          have hv_not_top : α'[k_prev.val]'k_prev.isLt ∉ c_top := by
            rw [hArc_top_iff j' k_prev]
            dsimp [k_prev]; omega
          exact hv_not_top (hv_prev ▸ hv_top)
        · exact hNotLt hk1
      have hCor := (hSplit_props j' k').2.2 (y, v)
      rw [if_neg hNotArrL, hw_k'] at hCor
      exact hCor
    · exact hUnsplit_corner w (y, v) hArc_w

  have hEval_bot : ∀ {v w y : Fin n_V},
      (v, w) ∈ cycEdgeList c_bot →
      (w, y) ∈ combLinkArrows tris_K v →
      msCorner αs fan_L w (y, v) = msCloneL αs w := by
    intro v w y hvw hwy_link
    have hv_bot : v ∈ c_bot := (hCyc_mem_both hvw).1
    have hw_bot : w ∈ c_bot := (hCyc_mem_both hvw).2
    have hyv_link : (y, v) ∈ combLinkArrows tris_K w := (hLinkRot htris_card3 hwy_link).1
    by_cases hArc_w : ∃ j' : Fin αs.length, w ∈ αs[j'.val]'j'.isLt
    · rcases hArc_w with ⟨j', hj'⟩
      rcases List.mem_iff_getElem.mp hj' with ⟨kv', hkv'_lt, hkv'_eq⟩
      let k' : Fin (αs[j'.val]'j'.isLt).length := ⟨kv', hkv'_lt⟩
      let α' := αs[j'.val]'j'.isLt
      have hα'2 : 2 ≤ α'.length := (hαs_props j').1
      have hw_k' : α'[k'.val]'k'.isLt = w := hkv'_eq
      have hk'0 : k'.val = 0 := (hArc_bot_iff j' k').mp (hw_k'.symm ▸ hw_bot)
      have hw_cyc : w = cycGet c_bot hBot (m_bot j') := by
        rw [← hw_k']
        exact hEnd_bot_eq j' k' hk'0
      have hInBot' : (cycGet c_bot hBot (m_bot j' - 1), w) ∈ cycEdgeList c_bot := by
        rw [hw_cyc]
        have h := hCycGet_step c_bot hBot (m_bot j' - 1)
        rwa [show m_bot j' - 1 + 1 = m_bot j' from by ring] at h
      have hv_eq : v = cycGet c_bot hBot (m_bot j' - 1) :=
        hCyc_in_uniq hc_bot_nodup hvw hInBot'
      obtain ⟨_hR2', hL2', _, _, _, _, hPerm_w, _, _, _, hfL_last', hExcl'⟩ := hFan j' k'
      have hv_fL : v ∈ fan_L j' k'.val := by
        have hLastEq : (fan_L j' k'.val)[(fan_L j' k'.val).length - 1]'(by omega) = v := by
          rw [hfL_last', dif_pos hk'0, hv_eq]
        exact hLastEq ▸ List.getElem_mem _
      have hv_not_fR : v ∉ fan_R j' k'.val := by
        intro hv_fR
        rcases hExcl' v hv_fR hv_fL with ⟨hpos, _⟩ | ⟨hk1, hv_nxt⟩
        · omega
        · let k_nxt : Fin α'.length := ⟨k'.val + 1, hk1⟩
          have hv_not_bot : α'[k_nxt.val]'k_nxt.isLt ∉ c_bot := by
            rw [hArc_bot_iff j' k_nxt]
            dsimp [k_nxt]; omega
          exact hv_not_bot (hv_nxt ▸ hv_bot)
      have hNotArrR : (y, v) ∉ combLinFanArrows (fan_R j' k'.val) :=
        fun hInR => hv_not_fR (hMemLinArrows hInR).2
      have hInArrL : (y, v) ∈ combLinFanArrows (fan_L j' k'.val) := by
        have hyv' : (y, v) ∈ combLinkArrows tris_K (α'[k'.val]'k'.isLt) := by rwa [hw_k']
        rcases List.mem_append.mp (hPerm_w.mem_iff.mp hyv') with hR | hL
        · exact False.elim (hNotArrR hR)
        · exact hL
      have hCor := (hSplit_props j' k').2.2 (y, v)
      rw [if_pos hInArrL, hw_k'] at hCor
      exact hCor
    · rw [hUnsplit_corner w (y, v) hArc_w, hUnsplit_cloneL w hArc_w]

  have hSec_eval : ∀ (j : Fin αs.length) (k : Fin (αs[j.val]'j.isLt).length),
      let α := αs[j.val]'j.isLt
      let v := α[k.val]'k.isLt
      let fR := fan_R j k.val
      let fL := fan_L j k.val
      ∀ (hR2 : 2 ≤ fR.length) (hL2 : 2 ≤ fL.length),
        msCorner αs fan_L (fR[0]'(by omega)) (fR[1]'(by omega), v) =
          (if hk0 : k.val = 0 then msCloneL αs (cycGet c_bot hBot (m_bot j + 1))
           else Fin.castAdd M_cl (α[k.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt))) ∧
        msCorner αs fan_L (fL[0]'(by omega)) (fL[1]'(by omega), v) =
          (if hk1 : k.val + 1 < α.length then msCloneL αs (α[k.val + 1]'hk1)
           else Fin.castAdd M_cl (cycGet c_top.reverse hRev_top (m_top j - 1))) := by
    intro j k α v fR fL hR2 hL2
    have hα2 : 2 ≤ α.length := (hαs_props j).1
    have hk_lt : k.val < α.length := k.isLt
    obtain ⟨_, _, _, _, _, _, hPerm_jk, hfR0, _, hfL0, _, _⟩ := hFan j k
    have hfR01_link : (fR[0]'(by omega), fR[1]'(by omega)) ∈ combLinkArrows tris_K v := by
      refine hPerm_jk.symm.mem_iff.mp (List.mem_append_left _ ?_)
      dsimp only [combLinFanArrows]
      exact List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
    have hfL01_link : (fL[0]'(by omega), fL[1]'(by omega)) ∈ combLinkArrows tris_K v := by
      refine hPerm_jk.symm.mem_iff.mp (List.mem_append_right _ ?_)
      dsimp only [combLinFanArrows]
      exact List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
    refine ⟨?_, ?_⟩
    · by_cases hk0 : k.val = 0
      · rw [dif_pos hk0]
        have hfR0_eq : fR[0]'(by omega) = cycGet c_bot hBot (m_bot j + 1) := by
          rw [hfR0, dif_pos hk0]
        have hv_eq : v = cycGet c_bot hBot (m_bot j) := hEnd_bot_eq j k hk0
        have hEdgeBot : (v, fR[0]'(by omega)) ∈ cycEdgeList c_bot := by
          rw [hv_eq, hfR0_eq]; exact hCycGet_step c_bot hBot (m_bot j)
        rw [hEval_bot hEdgeBot hfR01_link, hfR0_eq]
      · rw [dif_neg hk0]
        let k_prev : Fin α.length := ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
        have hfR0_eq : fR[0]'(by omega) = α[k_prev.val]'k_prev.isLt := by
          rw [hfR0, dif_neg hk0]
        obtain ⟨_, hL2_p, _, _, hfL_p_nd, _, _, _, _, hfL0_p, _, _⟩ := hFan j k_prev
        have hk_prev1 : k_prev.val + 1 < α.length := by dsimp [k_prev]; omega
        have hfL0_p_eq : (fan_L j k_prev.val)[0]'(by omega) = v := by
          rw [hfL0_p, dif_pos hk_prev1]
          exact hGetCongr α _ _ (by dsimp [k_prev]; omega)
        have hNotInL_p : (fR[1]'(by omega), v) ∉ combLinFanArrows (fan_L j k_prev.val) := by
          intro hIn
          dsimp only [combLinFanArrows] at hIn
          rcases List.mem_map.mp hIn with ⟨r, _, hEq⟩
          have hSnd : (fan_L j k_prev.val)[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt) =
              (fan_L j k_prev.val)[0]'(by omega) :=
            (congrArg Prod.snd hEq).trans hfL0_p_eq.symm
          have := (List.Nodup.getElem_inj_iff hfL_p_nd).mp hSnd
          omega
        rw [hfR0_eq, (hSplit_props j k_prev).2.2 (fR[1]'(by omega), v), if_neg hNotInL_p]
    · by_cases hk1 : k.val + 1 < α.length
      · rw [dif_pos hk1]
        let k_nxt : Fin α.length := ⟨k.val + 1, hk1⟩
        have hfL0_eq : fL[0]'(by omega) = α[k_nxt.val]'k_nxt.isLt := by
          rw [hfL0, dif_pos hk1]
        have hRot_nxt : (fL[1]'(by omega), v) ∈ combLinkArrows tris_K (α[k_nxt.val]'k_nxt.isLt) := by
          rw [← hfL0_eq]
          exact (hLinkRot htris_card3 hfL01_link).1
        obtain ⟨hR2_n, _, hfR_n_nd, _, _, _, hPerm_n, hfR0_n, _, _, _, _⟩ := hFan j k_nxt
        have hk_nxt0 : ¬ (k_nxt.val = 0) := by dsimp [k_nxt]; omega
        have hfR0_n_eq : (fan_R j k_nxt.val)[0]'(by omega) = v := by
          rw [hfR0_n, dif_neg hk_nxt0]
          rfl
        have hNotInR_n : (fL[1]'(by omega), v) ∉ combLinFanArrows (fan_R j k_nxt.val) := by
          intro hIn
          dsimp only [combLinFanArrows] at hIn
          rcases List.mem_map.mp hIn with ⟨r, _, hEq⟩
          have hSnd : (fan_R j k_nxt.val)[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt) =
              (fan_R j k_nxt.val)[0]'(by omega) :=
            (congrArg Prod.snd hEq).trans hfR0_n_eq.symm
          have := (List.Nodup.getElem_inj_iff hfR_n_nd).mp hSnd
          omega
        have hInL_n : (fL[1]'(by omega), v) ∈ combLinFanArrows (fan_L j k_nxt.val) := by
          rcases List.mem_append.mp (hPerm_n.mem_iff.mp hRot_nxt) with hR | hL
          · exact False.elim (hNotInR_n hR)
          · exact hL
        rw [hfL0_eq, (hSplit_props j k_nxt).2.2 (fL[1]'(by omega), v), if_pos hInL_n]
      · rw [dif_neg hk1]
        have hfL0_eq : fL[0]'(by omega) = cycGet c_top.reverse hRev_top (m_top j - 1) := by
          rw [hfL0, dif_neg hk1]
        have hv_eq : v = cycGet c_top.reverse hRev_top (m_top j) := by
          dsimp only [α] at hk1 hk_lt hα2
          exact hEnd_top_eq j k (by omega)
        have hEdgeTop : (v, fL[0]'(by omega)) ∈ cycEdgeList c_top := by
          rw [hv_eq, hfL0_eq]; exact hCycGet_top_dec (m_top j)
        rw [hEval_top hEdgeTop, hfL0_eq]

  have hPerm_model : (combBdryEdges T_slit).Perm (msModelBdryEdges c_bot c_top αs) := by
    refine (List.perm_ext_iff_of_nodup (hDir_nodup.filter _) hModel_nodup).mpr ?_
    rintro ⟨a, b⟩
    change (a, b) ∈ combBdryEdges T_slit ↔ (a, b) ∈ msModelBdryEdges c_bot c_top αs
    by_cases hArc : ∃ j : Fin αs.length, π a ∈ αs[j.val]'j.isLt
    · rcases hArc with ⟨j, hj⟩
      rcases List.mem_iff_getElem.mp hj with ⟨kv, hkv_lt, hkv_eq⟩
      let k : Fin (αs[j.val]'j.isLt).length := ⟨kv, hkv_lt⟩
      obtain ⟨hR2, hL2, _, _, hBT_R, hBT_L⟩ := hBT_split j k
      obtain ⟨hBM_R, hBM_L⟩ := hBM_split j k
      obtain ⟨hEv_R, hEv_L⟩ := hSec_eval j k hR2 hL2
      rcases (hSplit_props j k).2.1 a hkv_eq.symm with rfl | rfl
      · rw [hBT_R b, hEv_R, hBM_R b]
      · rw [hBT_L b, hEv_L, hBM_L b]
    · have ha_eq : a = Fin.castAdd M_cl (π a) := hUnsplit_fib a hArc
      rw [ha_eq]
      let v := π a
      obtain ⟨hBM_none, hBM_top, hBM_bot⟩ := hBM_unsplit v hArc
      rcases (hBT_unsplit v hArc).2.2 with
        ⟨us, _hus_nd, _hv_not, h3, hPerm_cyc, hBT_none⟩ |
        ⟨us, h2, hus_nd, _hv_not, hPerm_lin, hBT_lin⟩
      · have hNoBdryK := hCycFanNoBdry htris_card3 v us h3 hPerm_cyc
        have hv_nbot : v ∉ c_bot := by
          intro hvb
          obtain ⟨w, hvw⟩ := hCyc_out_ex v hvb
          exact hNoBdryK w (hbdry_perm.symm.mem_iff.mp (List.mem_append_left _ hvw))
        have hv_ntop : v ∉ c_top := by
          intro hvt
          obtain ⟨w, hvw⟩ := hCyc_out_ex v hvt
          exact hNoBdryK w (hbdry_perm.symm.mem_iff.mp (List.mem_append_right _ hvw))
        exact iff_of_false (hBT_none b) (hBM_none ⟨hv_nbot, hv_ntop⟩ b)
      · have hv_bdry : (v, us[0]'(by omega)) ∈ combBdryEdges tris_K :=
          (hLinFanBdryIff htris_card3 v us h2 hus_nd hPerm_lin (us[0]'(by omega))).mpr rfl
        have hus01_link : (us[0]'(by omega), us[1]'(by omega)) ∈ combLinkArrows tris_K v := by
          refine hPerm_lin.symm.mem_iff.mp ?_
          dsimp only [combLinFanArrows]
          exact List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
        rcases List.mem_append.mp (hbdry_perm.mem_iff.mp hv_bdry) with hInBot | hInTop
        · rw [hBT_lin b, hEval_bot hInBot hus01_link, hBM_bot (us[0]'(by omega)) hInBot b]
        · rw [hBT_lin b, hEval_top hInTop, hBM_top (us[0]'(by omega)) hInTop b]

  exact ⟨hT_ne, hT_map_nodup, hT_card3, hT_map_img, hDir_nodup,
    hFans_slit, hPerm_model, hOut_model, hFiber_uniq⟩

