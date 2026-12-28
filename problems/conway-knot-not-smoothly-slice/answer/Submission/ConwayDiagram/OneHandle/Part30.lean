import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part28
import Submission.ConwayDiagram.OneHandle.Part29

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem multi_arc_winding_slit_annulus_strip_param (_hDisk : CombDisk2SquareParamProp)
    (_hCut : CutSurfByPlanesProp)
    (c_cut c₁ : ℝ) (p : ℝ × ℝ) (r₀ : ℝ)
    (h_tilde h_tilde_inv g_col : R3 → R3)
    (K_core domTris_col : List AnnTri3)
    (s_cuts : List ℝ) (γs : List (List R3))
    (hc_pos : 0 < c_cut) (hc_lt : c_cut < c₁) (hr₀_pos : 0 < r₀)
    (hCont_ht : Continuous h_tilde)
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hKne : K_core ≠ [])
    (hOri_K : IsOrientedTriSurf2 K_core)
    (hConn_K : IsPreconnected (annSurfCarrier K_core))
    (hChi_K : annNegTwoChi K_core = 0)
    (hSub_K : annSurfCarrier K_core ⊆
      h_tilde '' {u : R3 | |u 0| ≤ c_cut ∧ r₀ / 2 < max (|u 1 - p.1|) (|u 2 - p.2|)})
    (hPA_col : IsPAOnTriSurf domTris_col
      {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ c_cut ≤ |x 0|} g_col)
    (hInj_col : Set.InjOn g_col {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ c_cut ≤ |x 0|})
    (hCol_collar : ∀ x ∈ sqTubeDom c₁ p r₀, c_cut ≤ |x 0| →
      g_col x ∈ h_tilde '' {u : R3 | u 0 = x 0 ∧
        |u 1 - x 1| < r₀ / 2 ∧ |u 2 - x 2| < r₀ / 2})
    (hBdry_K : annBdryCarrier K_core =
      g_col '' {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ |x 0| = c_cut})
    (hLen2 : 2 ≤ s_cuts.length)
    (hLen_eq : γs.length = s_cuts.length)
    (hSorted : List.IsChain (· < ·) s_cuts)
    (hValid_s : ∀ s ∈ s_cuts,
      0 < s ∧ s < 8 * r₀ ∧ s ≠ 2 * r₀ ∧ s ≠ 4 * r₀ ∧ s ≠ 6 * r₀)
    (hArcs : ∀ i : Fin s_cuts.length, ∀ hi : i.val < γs.length,
      IsChordlessSpanningArc K_core
        (g_col '' {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ x 0 = -c_cut})
        (g_col '' {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ x 0 = c_cut})
        (γs[i.val]'hi) ∧
      (∀ h0 : 0 < (γs[i.val]'hi).length,
        (γs[i.val]'hi)[0]'h0 = g_col (sqTubePerimPt (-c_cut) p r₀ (s_cuts[i.val]'i.isLt))) ∧
      (∀ hL : (γs[i.val]'hi).length - 1 < (γs[i.val]'hi).length,
        (γs[i.val]'hi)[(γs[i.val]'hi).length - 1]'hL =
          g_col (sqTubePerimPt c_cut p r₀ (s_cuts[i.val]'i.isLt))))
    (hDisj_arcs : ∀ i j : Fin γs.length, i ≠ j →
      Disjoint (polyChain3D (γs[i.val]'i.isLt)) (polyChain3D (γs[j.val]'j.isLt))) :
    ∃ (domTris : List AnnTri3) (f : R3 → R3),
      IsPAOnTriSurf domTris (sqTubeDom c₁ p r₀) f ∧
      Set.InjOn f (sqTubeDom c₁ p r₀) ∧
      f '' sqTubeDom c₁ p r₀ =
        annSurfCarrier K_core ∪
          g_col '' {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ c_cut ≤ |x 0|} ∧
      (∀ x ∈ sqTubeDom c₁ p r₀, c_cut ≤ |x 0| → f x = g_col x) ∧
      (∀ x ∈ sqTubeDom c₁ p r₀, |x 0| ≤ c_cut → f x ∈ annSurfCarrier K_core) ∧
      (∀ i : Fin s_cuts.length, ∀ hi : i.val < γs.length, ∀ x₀ ∈ Set.Icc (-c_cut) c_cut,
        f (sqTubePerimPt x₀ p r₀ (s_cuts[i.val]'i.isLt)) ∈ polyChain3D (γs[i.val]'hi)) ∧
      (∀ i : Fin s_cuts.length, ∀ hi : i.val < γs.length,
        let i_nxt : Fin s_cuts.length :=
          ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        let s_lo : ℝ := s_cuts[i.val]'i.isLt
        let s_hi : ℝ :=
          if i.val + 1 < s_cuts.length then s_cuts[i_nxt.val]'i_nxt.isLt
          else s_cuts[0]'(Nat.zero_lt_of_lt i.isLt) + 8 * r₀
        let γ_L := γs[i.val]'hi
        let γ_R := γs[i_nxt.val]'(by omega)
        ∀ x ∈ sqTubeStripDom c_cut p r₀ s_lo s_hi,
          f x ∈ polyChain3D γ_L ∪ polyChain3D γ_R ∨
          ∃ α : ℝ → R3,
            ContinuousOn α (Set.Icc (0 : ℝ) 1) ∧
            α 0 = g_col (sqTubePerimPt c_cut p r₀ ((s_lo + s_hi) / 2)) ∧
            α 1 = f x ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              α t ∈ annSurfCarrier K_core \
                ⋃ j : Fin γs.length, polyChain3D (γs[j.val]'j.isLt)) :=
by
  classical
  have hInj_ht : Function.Injective h_tilde := Function.LeftInverse.injective hLeft_ht
  have hCont_coord : ∀ j : Fin 3, Continuous (fun x : R3 => x j) :=
    fun j => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j
  have hc₁_pos : 0 < c₁ := lt_trans hc_pos hc_lt
  have hN_pos : 0 < s_cuts.length := by omega
  have hγ_len2 : 2 ≤ γs.length := by omega
  have hγ_pos : 0 < γs.length := by omega
  have hConvIcc : ∀ {c d x y lam : ℝ},
      x ∈ Set.Icc c d → y ∈ Set.Icc c d → lam ∈ Set.Icc (0 : ℝ) 1 →
      (1 - lam) * x + lam * y ∈ Set.Icc c d := by
    rintro c d x y lam ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ⟨hl0, hl1⟩
    have hl1' : 0 ≤ 1 - lam := sub_nonneg.mpr hl1
    refine ⟨?_, ?_⟩
    · calc c = (1 - lam) * c + lam * c := by ring
        _ ≤ (1 - lam) * x + lam * y :=
          add_le_add (mul_le_mul_of_nonneg_left hx1 hl1') (mul_le_mul_of_nonneg_left hy1 hl0)
    · calc (1 - lam) * x + lam * y
          ≤ (1 - lam) * d + lam * d :=
            add_le_add (mul_le_mul_of_nonneg_left hx2 hl1') (mul_le_mul_of_nonneg_left hy2 hl0)
        _ = d := by ring

  
  
  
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
  let R_bot : Set R3 := {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ x 0 = -c_cut}
  let R_top : Set R3 := {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ x 0 = c_cut}
  let B_bot : Set R3 := g_col '' R_bot
  let B_top : Set R3 := g_col '' R_top
  let β_bot : ℝ → R3 := fun s => g_col (sqTubePerimPt (-c_cut) p r₀ s)
  let β_top : ℝ → R3 := fun s => g_col (sqTubePerimPt c_cut p r₀ s)
  let cycSet : List R3 → Set R3 := fun C =>
    {y : R3 | ∃ e ∈ cycleDirEdges C, y ∈ segment ℝ e.1 e.2}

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

  have hRimSet_eq : ∀ {x₀ : ℝ}, |x₀| = c_cut →
      {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ x 0 = x₀} =
        (fun s => sqTubePerimPt x₀ p r₀ s) '' Set.Icc 0 (8 * r₀) := by
    intro x₀ hx₀
    ext x; constructor
    · rintro ⟨⟨_, hxr⟩, hx0⟩
      obtain ⟨hs0, hs8, hsp⟩ := hSqPerim_coord hr₀_pos hxr
      refine ⟨(sqPerimCoord (x 1 - p.1) (x 2 - p.2)).2, ⟨hs0, le_of_lt hs8⟩, ?_⟩
      ext j; fin_cases j
      · exact hx0.symm
      · change (sqTubePerimPt x₀ p r₀ (sqPerimCoord (x 1 - p.1) (x 2 - p.2)).2) 1 = x 1
        rw [hPerimPt1, hsp]; ring
      · change (sqTubePerimPt x₀ p r₀ (sqPerimCoord (x 1 - p.1) (x 2 - p.2)).2) 2 = x 2
        rw [hPerimPt2, hsp]; ring
    · rintro ⟨s, _, rfl⟩
      exact ⟨hPerimPt_mem_dom s (by rw [hx₀]; exact le_of_lt hc_lt), rfl⟩

  have hBbot_img : B_bot = β_bot '' Set.Icc 0 (8 * r₀) := by
    dsimp [B_bot, R_bot, β_bot]
    rw [hRimSet_eq (by rw [abs_neg, abs_of_pos hc_pos]), Set.image_image]
  have hBtop_img : B_top = β_top '' Set.Icc 0 (8 * r₀) := by
    dsimp [B_top, R_top, β_top]
    rw [hRimSet_eq (abs_of_pos hc_pos), Set.image_image]

  have hCl_bot : IsClosed B_bot := by
    rw [hBbot_img]; exact (isCompact_Icc.image hCont_βbot).isClosed
  have hCl_top : IsClosed B_top := by
    rw [hBtop_img]; exact (isCompact_Icc.image hCont_βtop).isClosed
  have hNe_bot : B_bot.Nonempty := by
    rw [hBbot_img]; exact ⟨β_bot 0, Set.mem_image_of_mem _ ⟨le_rfl, by linarith⟩⟩
  have hNe_top : B_top.Nonempty := by
    rw [hBtop_img]; exact ⟨β_top 0, Set.mem_image_of_mem _ ⟨le_rfl, by linarith⟩⟩
  have hPre_bot : IsPreconnected B_bot := by
    rw [hBbot_img]; exact (convex_Icc 0 (8 * r₀)).isPreconnected.image β_bot hCont_βbot.continuousOn
  have hPre_top : IsPreconnected B_top := by
    rw [hBtop_img]; exact (convex_Icc 0 (8 * r₀)).isPreconnected.image β_top hCont_βtop.continuousOn
  have hDisj_BT : Disjoint B_bot B_top := by
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    have hx₁_col : x₁ ∈ D_col := ⟨hx₁.1, by rw [hx₁.2, abs_neg, abs_of_pos hc_pos]⟩
    have hx₂_col : x₂ ∈ D_col := ⟨hx₂.1, by rw [hx₂.2, abs_of_pos hc_pos]⟩
    have hx_eq : x₁ = x₂ := hInj_col hx₁_col hx₂_col hEq.symm
    have h0 : x₁ 0 = x₂ 0 := congrArg (fun z : R3 => z 0) hx_eq
    rw [hx₁.2, hx₂.2] at h0
    linarith
  have hBdry_union : annBdryCarrier K_core = B_bot ∪ B_top := by
    rw [hBdry_K, ← Set.image_union]
    congr 1; ext x
    simp only [R_bot, R_top, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hx, habs⟩
      rcases (abs_eq (le_of_lt hc_pos)).mp habs with hp | hn
      · exact Or.inr ⟨hx, hp⟩
      · exact Or.inl ⟨hx, hn⟩
    · rintro (⟨hx, hn⟩ | ⟨hx, hp⟩)
      · exact ⟨hx, by rw [hn, abs_neg, abs_of_pos hc_pos]⟩
      · exact ⟨hx, by rw [hp, abs_of_pos hc_pos]⟩

  obtain ⟨hSkel_core, C₀_raw, C₁_raw, hDecomp_raw⟩ :=
    tri_surf_two_bdry_cycles_and_skel_conn K_core B_bot B_top
      hKne hOri_K hConn_K hCl_bot hCl_top hNe_bot hNe_top hPre_bot hPre_top hDisj_BT hBdry_union

  have hClosedDichotomy : ∀ {S F₁ F₂ : Set R3},
      IsPreconnected S → IsClosed F₁ → IsClosed F₂ → Disjoint F₁ F₂ →
      S ⊆ F₁ ∪ F₂ → S.Nonempty → S ⊆ F₁ ∨ S ⊆ F₂ := by
    intro S F₁ F₂ hPreS hCl₁ hCl₂ hDisjF hSubF ⟨y₀, hy₀⟩
    have hSide : ∀ {G₁ G₂ : Set R3},
        IsClosed G₁ → IsClosed G₂ → Disjoint G₁ G₂ → S ⊆ G₁ ∪ G₂ →
        y₀ ∈ G₁ → S ⊆ G₁ := by
      intro G₁ G₂ hG₁ hG₂ hDG hSG hyG₁ x hxS
      by_contra hxNot
      have hSubO : S ⊆ G₂ᶜ ∪ G₁ᶜ := fun z _ =>
        by_cases (fun hz : z ∈ G₁ => Or.inl (Set.disjoint_left.mp hDG hz)) Or.inr
      obtain ⟨z, hzS, hz2, hz1⟩ :=
        hPreS G₂ᶜ G₁ᶜ hG₂.isOpen_compl hG₁.isOpen_compl hSubO
          ⟨y₀, hy₀, Set.disjoint_left.mp hDG hyG₁⟩ ⟨x, hxS, hxNot⟩
      exact (hSG hzS).elim hz1 hz2
    rcases hSubF hy₀ with hy₁ | hy₂
    · exact Or.inl (hSide hCl₁ hCl₂ hDisjF hSubF hy₁)
    · exact Or.inr (hSide hCl₂ hCl₁ hDisjF.symm
        (fun z hz => (hSubF hz).symm) hy₂)

  have hCycSetProps : ∀ C : List R3, 0 < C.length →
      (cycSet C).Nonempty ∧ IsPreconnected (cycSet C) := by
    intro C hPos
    let vC : ℕ → R3 := fun r => C[r % C.length]'(Nat.mod_lt _ hPos)
    let P : ℕ → Set R3 := fun k => {y : R3 | ∃ r < k, y ∈ segment ℝ (vC r) (vC (r + 1))}
    have hP_pre : ∀ k : ℕ, 1 ≤ k → IsPreconnected (P k) := by
      intro k
      induction k with
      | zero => intro hk; omega
      | succ k ihk =>
        intro _
        by_cases hk0 : k = 0
        · subst hk0
          have hP1 : P 1 = segment ℝ (vC 0) (vC 1) := by
            ext y; simp [P, Nat.lt_one_iff]
          rw [hP1]; exact (convex_segment _ _).isPreconnected
        · have hStep : P (k + 1) = P k ∪ segment ℝ (vC k) (vC (k + 1)) := by
            ext y; simp only [P, Set.mem_setOf_eq, Set.mem_union]
            exact ⟨fun ⟨r, hr, hy⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hr).elim
              (fun h => Or.inl ⟨r, h, hy⟩) (fun h => Or.inr (h ▸ hy)),
              fun h => h.elim (fun ⟨r, hr, hy⟩ => ⟨r, Nat.lt_succ_of_lt hr, hy⟩)
                (fun hy => ⟨k, Nat.lt_succ_self k, hy⟩)⟩
          rw [hStep]
          refine (ihk (by omega)).union (vC k) ⟨k - 1, by omega, ?_⟩
            (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected
          rw [show k - 1 + 1 = k by omega]; exact right_mem_segment ℝ _ _
    have hvC_lt : ∀ (r : ℕ) (hr : r < C.length), vC r = C[r]'hr := by
      intro r hr; dsimp [vC]; simp [Nat.mod_eq_of_lt hr]
    have hPm_eq : P C.length = cycSet C := by
      ext y; simp only [P, cycSet, cycleDirEdges, List.mem_map, List.mem_finRange,
        true_and, Set.mem_setOf_eq]
      exact ⟨fun ⟨r, hr, hy⟩ => ⟨(C[r]'hr, C[(r + 1) % C.length]'(Nat.mod_lt _ hPos)),
          ⟨⟨r, hr⟩, rfl⟩, by rwa [← hvC_lt r hr]⟩,
        fun ⟨_, ⟨⟨r, hr⟩, rfl⟩, hy⟩ => ⟨r, hr, by rwa [hvC_lt r hr]⟩⟩
    refine ⟨?_, by rw [← hPm_eq]; exact hP_pre C.length (by omega)⟩
    exact ⟨C[0]'hPos, (C[0]'hPos, C[1 % C.length]'(Nat.mod_lt _ hPos)),
      List.mem_map.mpr ⟨⟨0, hPos⟩, List.mem_finRange _, rfl⟩, left_mem_segment ℝ _ _⟩

  have hDecompSwap : ∀ {K : List AnnTri3} {A B : List R3},
      IsBdryCycleDecomposition K A B → IsBdryCycleDecomposition K B A := by
    rintro K A B ⟨h3A, h3B, hNA, hNB, hDisjAB, hPerm⟩
    exact ⟨h3B, h3A, hNB, hNA, fun x hxB hxA => hDisjAB x hxA hxB,
      hPerm.trans List.perm_append_comm⟩

  have hMatchCycles : ∃ C_bot_0 C_top_0 : List R3,
      IsBdryCycleDecomposition K_core C_bot_0 C_top_0 ∧
      cycSet C_bot_0 = B_bot ∧ cycSet C_top_0 = B_top := by
    have hPos0 : 0 < C₀_raw.length := by linarith [hDecomp_raw.1]
    have hPos1 : 0 < C₁_raw.length := by linarith [hDecomp_raw.2.1]
    have hUn : cycSet C₀_raw ∪ cycSet C₁_raw = B_bot ∪ B_top := by
      rw [← hBdry_union]
      ext y; simp only [cycSet, annBdryCarrier, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro (⟨e, he, hy⟩ | ⟨e, he, hy⟩)
        · exact ⟨e, hDecomp_raw.2.2.2.2.2.mem_iff.mpr (List.mem_append_left _ he), hy⟩
        · exact ⟨e, hDecomp_raw.2.2.2.2.2.mem_iff.mpr (List.mem_append_right _ he), hy⟩
      · rintro ⟨e, heB, hy⟩
        rcases List.mem_append.mp (hDecomp_raw.2.2.2.2.2.mem_iff.mp heB) with he0 | he1
        · exact Or.inl ⟨e, he0, hy⟩
        · exact Or.inr ⟨e, he1, hy⟩
    obtain ⟨hNe0, hPre0⟩ := hCycSetProps C₀_raw hPos0
    obtain ⟨hNe1, hPre1⟩ := hCycSetProps C₁_raw hPos1
    have hDic0 := hClosedDichotomy hPre0 hCl_bot hCl_top hDisj_BT
      (fun y hy => hUn ▸ Or.inl hy) hNe0
    have hDic1 := hClosedDichotomy hPre1 hCl_bot hCl_top hDisj_BT
      (fun y hy => hUn ▸ Or.inr hy) hNe1
    have hEqFromSub : ∀ {S₀ S₁ : Set R3},
        S₀ ∪ S₁ = B_bot ∪ B_top → S₀ ⊆ B_bot → S₁ ⊆ B_top → S₀ = B_bot ∧ S₁ = B_top := by
      intro S₀ S₁ hU h0 h1
      refine ⟨Set.Subset.antisymm h0 (fun y hy => ?_), Set.Subset.antisymm h1 (fun y hy => ?_)⟩
      · have hyU : y ∈ S₀ ∪ S₁ := hU.symm ▸ Or.inl hy
        exact hyU.elim id (fun hy1 => False.elim (Set.disjoint_left.mp hDisj_BT hy (h1 hy1)))
      · have hyU : y ∈ S₀ ∪ S₁ := hU.symm ▸ Or.inr hy
        exact hyU.elim (fun hy0 => False.elim (Set.disjoint_left.mp hDisj_BT (h0 hy0) hy)) id
    rcases hDic0 with h0_bot | h0_top <;> rcases hDic1 with h1_bot | h1_top
    · exfalso
      obtain ⟨y, hy⟩ := hNe_top
      have hyU : y ∈ cycSet C₀_raw ∪ cycSet C₁_raw := hUn.symm ▸ Or.inr hy
      have hyB : y ∈ B_bot := hyU.elim (fun h => h0_bot h) (fun h => h1_bot h)
      exact Set.disjoint_left.mp hDisj_BT hyB hy
    · obtain ⟨heq0, heq1⟩ := hEqFromSub hUn h0_bot h1_top
      exact ⟨C₀_raw, C₁_raw, hDecomp_raw, heq0, heq1⟩
    · obtain ⟨heq1, heq0⟩ := hEqFromSub ((Set.union_comm _ _).trans hUn) h1_bot h0_top
      exact ⟨C₁_raw, C₀_raw, hDecompSwap hDecomp_raw, heq1, heq0⟩
    · exfalso
      obtain ⟨y, hy⟩ := hNe_bot
      have hyU : y ∈ cycSet C₀_raw ∪ cycSet C₁_raw := hUn.symm ▸ Or.inl hy
      have hyT : y ∈ B_top := hyU.elim (fun h => h0_top h) (fun h => h1_top h)
      exact Set.disjoint_left.mp hDisj_BT hy hyT

  obtain ⟨C_bot_0, C_top_0, hDecomp_0, hCycBot_0, hCycTop_0⟩ := hMatchCycles
  have hPos_bot0 : 0 < C_bot_0.length := by linarith [hDecomp_0.1]
  have hPos_top0 : 0 < C_top_0.length := by linarith [hDecomp_0.2.1]
  clear hRimSet_eq hBbot_img hBtop_img hCl_bot hCl_top hNe_bot hNe_top hPre_bot hPre_top
    hDecomp_raw hClosedDichotomy hCycSetProps hDecompSwap
  clear C₀_raw C₁_raw

  
  
  
  obtain ⟨s_bot_0, s_top_0, ε_bot, ε_top, s_col_brks,
      hε_bot, hε_top, hε_sum,
      hMono_bot0, hPer_bot0, hCal_bot0,
      hMono_top0, hPer_top0, hCal_top0,
      hBrk2, hBrkChain, hBrk0, hBrkL, hBrkAff⟩ :=
    annulus_collar_winding_coherence_and_calibration
      _hCut c_cut c₁ p r₀ h_tilde h_tilde_inv g_col K_core domTris_col
      C_bot_0 C_top_0 hPos_bot0 hPos_top0
      hc_pos hc_lt hr₀_pos hCont_ht hCont_inv hLeft_ht
      hKne hOri_K hSub_K hPA_col hInj_col hCol_collar
      hDecomp_0 hCycBot_0 hCycTop_0

  have hCycGet_rev : ∀ {α : Type} (L : List α) (hPos : 0 < L.length)
      (hRev : 0 < L.reverse.length) (m : ℤ),
      cycGet L.reverse hRev m = cycGet L hPos (-1 - m) := by
    intro α L hPos hRev m
    dsimp only [cycGet]
    rw [List.getElem_reverse]
    congr 1
    simp only [List.length_reverse]
    let n : ℕ := L.length
    have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hPos
    have hr0 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (ne_of_gt hn_pos)
    have hr1 : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m hn_pos
    have hdiv : (n : ℤ) * (m / (n : ℤ)) + m % (n : ℤ) = m := Int.mul_ediv_add_emod m (n : ℤ)
    have hrew : -1 - m = ((n : ℤ) - 1 - m % (n : ℤ)) + (-(m / (n : ℤ)) - 1) * (n : ℤ) := by
      linarith
    have hmod : (-1 - m) % (n : ℤ) = (n : ℤ) - 1 - m % (n : ℤ) := by
      rw [hrew, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    change n - 1 - (m % (n : ℤ)).toNat = ((-1 - m) % (n : ℤ)).toNat
    rw [hmod]; omega

  have hCycGet_add_len : ∀ {α : Type} (L : List α) (hPos : 0 < L.length) (m : ℤ),
      cycGet L hPos (m + (L.length : ℤ)) = cycGet L hPos m := by
    intro α L hPos m
    have hidx : ((m + (L.length : ℤ)) % (L.length : ℤ)).toNat = (m % (L.length : ℤ)).toNat := by
      have hrew : m + (L.length : ℤ) = m + 1 * (L.length : ℤ) := by ring
      rw [hrew, Int.add_mul_emod_self_right]
    simp only [cycGet, hidx]

  have hCycSet_eq_iUnion : ∀ (L : List R3) (hPos : 0 < L.length),
      cycSet L = ⋃ m : ℤ, segment ℝ (cycGet L hPos m) (cycGet L hPos (m + 1)) := by
    intro L hPos
    ext y; simp only [cycSet, cycleDirEdges, List.mem_map, List.mem_finRange,
      true_and, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hy⟩
      refine ⟨(i.val : ℤ), ?_⟩
      have hidx1 : ((i.val : ℤ) % (L.length : ℤ)).toNat = i.val := by
        have hm : (i.val : ℤ) % (L.length : ℤ) = (i.val : ℤ) :=
          Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)
        rw [hm, Int.toNat_natCast]
      have h1 : cycGet L hPos (i.val : ℤ) = L[i.val]'i.isLt := by
        simp only [cycGet, hidx1]
      have hidx2 : (((i.val : ℤ) + 1) % (L.length : ℤ)).toNat = (i.val + 1) % L.length := by
        have hm : ((i.val : ℤ) + 1) % (L.length : ℤ) = (((i.val + 1) % L.length : ℕ) : ℤ) := by
          exact_mod_cast (Int.natCast_emod (i.val + 1) L.length).symm
        rw [hm, Int.toNat_natCast]
      have h2 : cycGet L hPos ((i.val : ℤ) + 1) =
          L[(i.val + 1) % L.length]'(Nat.mod_lt _ hPos) := by
        simp only [cycGet, hidx2]
      rwa [h1, h2]
    · rintro ⟨m, hy⟩
      have hn : (0 : ℤ) < (L.length : ℤ) := by exact_mod_cast hPos
      let r : ℕ := (m % (L.length : ℤ)).toNat
      have hr0 : 0 ≤ m % (L.length : ℤ) := Int.emod_nonneg m (ne_of_gt hn)
      have hr1 : m % (L.length : ℤ) < (L.length : ℤ) := Int.emod_lt_of_pos m hn
      have hr_lt : r < L.length := by omega
      refine ⟨(L[r]'hr_lt, L[(r + 1) % L.length]'(Nat.mod_lt _ hPos)), ⟨⟨r, hr_lt⟩, rfl⟩, ?_⟩
      have h1 : cycGet L hPos m = L[r]'hr_lt := rfl
      have hidx2 : ((m + 1) % (L.length : ℤ)).toNat = (r + 1) % L.length := by
        have hdiv : (L.length : ℤ) * (m / (L.length : ℤ)) + (r : ℤ) = m := by
          have := Int.mul_ediv_add_emod m (L.length : ℤ)
          have hr_eq : (r : ℤ) = m % (L.length : ℤ) := Int.toNat_of_nonneg hr0
          linarith
        have hrew : m + 1 = ((r : ℤ) + 1) + (m / (L.length : ℤ)) * (L.length : ℤ) := by linarith
        have hm : (m + 1) % (L.length : ℤ) = (((r + 1) % L.length : ℕ) : ℤ) := by
          rw [hrew, Int.add_mul_emod_self_right]
          exact_mod_cast (Int.natCast_emod (r + 1) L.length).symm
        rw [hm, Int.toNat_natCast]
      have h2 : cycGet L hPos (m + 1) = L[(r + 1) % L.length]'(Nat.mod_lt _ hPos) := by
        simp only [cycGet, hidx2]
      rwa [← h1, ← h2]

  have hCycSet_rev : ∀ (L : List R3), 0 < L.length → cycSet L.reverse = cycSet L := by
    intro L hPos
    have hRev : 0 < L.reverse.length := by simpa using hPos
    rw [hCycSet_eq_iUnion L.reverse hRev, hCycSet_eq_iUnion L hPos]
    ext y; simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨m, hy⟩
      rw [hCycGet_rev L hPos hRev m, hCycGet_rev L hPos hRev (m + 1),
        show -1 - (m + 1) = -2 - m by ring, show -1 - m = (-2 - m) + 1 by ring,
        segment_symm ℝ] at hy
      exact ⟨-2 - m, hy⟩
    · rintro ⟨k, hy⟩
      refine ⟨-2 - k, ?_⟩
      rw [hCycGet_rev L hPos hRev (-2 - k), hCycGet_rev L hPos hRev (-2 - k + 1),
        show -1 - (-2 - k) = k + 1 by ring, show -1 - (-2 - k + 1) = k by ring,
        segment_symm ℝ]
      exact hy

  have hNormalized : ∃ (K_norm : List AnnTri3) (C_b C_t : List R3)
      (hPos_b : 0 < C_b.length) (hPos_t : 0 < C_t.length) (sb st_rev : ℤ → ℝ),
      K_norm ≠ [] ∧
      IsOrientedTriSurf2 K_norm ∧
      annSurfCarrier K_norm = annSurfCarrier K_core ∧
      annBdryCarrier K_norm = annBdryCarrier K_core ∧
      annNegTwoChi K_norm = 0 ∧
      (∀ u ∈ annSurfVerts K_norm, ∀ w ∈ annSurfVerts K_norm,
        Relation.ReflTransGen
          (fun x y => (x, y) ∈ annDirEdges K_norm ∨ (y, x) ∈ annDirEdges K_norm) u w) ∧
      IsBdryCycleDecomposition K_norm C_b C_t ∧
      cycSet C_b = B_bot ∧
      cycSet C_t = B_top ∧
      (∀ i : Fin s_cuts.length, ∀ hi : i.val < γs.length,
        IsChordlessSpanningArc K_norm B_bot B_top (γs[i.val]'hi)) ∧
      StrictMono sb ∧
      (∀ m : ℤ, sb (m + (C_b.length : ℤ)) = sb m + 8 * r₀) ∧
      (∀ m : ℤ,
        β_bot (sb m) = cycGet C_b hPos_b m ∧
        β_bot '' Set.Icc (sb m) (sb (m + 1)) =
          segment ℝ (cycGet C_b hPos_b m) (cycGet C_b hPos_b (m + 1))) ∧
      StrictMono st_rev ∧
      (∀ m : ℤ, st_rev (m + (C_t.length : ℤ)) = st_rev m + 8 * r₀) ∧
      (∀ m : ℤ,
        let hRev_t : 0 < C_t.reverse.length :=
          Nat.lt_of_lt_of_eq hPos_t C_t.length_reverse.symm
        β_top (st_rev m) = cycGet C_t.reverse hRev_t m ∧
        β_top '' Set.Icc (st_rev m) (st_rev (m + 1)) =
          segment ℝ (cycGet C_t.reverse hRev_t m) (cycGet C_t.reverse hRev_t (m + 1))) := by
    rcases hε_bot with hεb_pos | hεb_neg
    · have hεt_neg : ε_top = -1 := by linarith
      let st_rev : ℤ → ℝ := fun m => s_top_0 (-1 - m)
      have hSb_mono : StrictMono s_bot_0 := by
        intro m₁ m₂ hlt
        have h := hMono_bot0 m₁ m₂ hlt
        rw [hεb_pos, one_mul] at h; linarith
      have hSt_mono : StrictMono st_rev := by
        intro m₁ m₂ hlt
        have h := hMono_top0 (-1 - m₂) (-1 - m₁) (by omega)
        rw [hεt_neg] at h; dsimp [st_rev]; linarith
      refine ⟨K_core, C_bot_0, C_top_0, hPos_bot0, hPos_top0, s_bot_0, st_rev,
        hKne, hOri_K, rfl, rfl, hChi_K, hSkel_core, hDecomp_0, hCycBot_0, hCycTop_0,
        fun i hi => (hArcs i hi).1, hSb_mono,
        fun m => by simpa [hεb_pos] using hPer_bot0 m,
        fun m => ?_,
        hSt_mono,
        fun m => ?_,
        fun m => ?_⟩
      · obtain ⟨hpt, hseg⟩ := hCal_bot0 m
        have hlt : s_bot_0 m ≤ s_bot_0 (m + 1) := le_of_lt (hSb_mono (by omega))
        rw [min_eq_left hlt, max_eq_right hlt] at hseg
        exact ⟨hpt, hseg⟩
      · dsimp [st_rev]
        have h := hPer_top0 (-1 - m - (C_top_0.length : ℤ))
        rw [show -1 - m - (C_top_0.length : ℤ) + (C_top_0.length : ℤ) = -1 - m by ring,
          hεt_neg] at h
        rw [show -1 - (m + (C_top_0.length : ℤ)) = -1 - m - (C_top_0.length : ℤ) by ring]
        linarith
      · intro hRev_t
        obtain ⟨hpt, hseg⟩ := hCal_top0 (-2 - m)
        obtain ⟨hpt1, _⟩ := hCal_top0 (-1 - m)
        have hstep : (-2 - m : ℤ) + 1 = -1 - m := by ring
        rw [hstep] at hseg
        have hle : st_rev m ≤ st_rev (m + 1) := le_of_lt (hSt_mono (by omega))
        have hmin : min (s_top_0 (-2 - m)) (s_top_0 (-1 - m)) = st_rev m := by
          dsimp [st_rev] at hle ⊢
          rw [show -1 - (m + 1) = -2 - m by ring] at hle
          exact min_eq_right hle
        have hmax : max (s_top_0 (-2 - m)) (s_top_0 (-1 - m)) = st_rev (m + 1) := by
          dsimp [st_rev] at hle ⊢
          rw [show -1 - (m + 1) = -2 - m by ring] at hle ⊢
          exact max_eq_left hle
        rw [hmin, hmax] at hseg
        refine ⟨?_, ?_⟩
        · dsimp [st_rev, β_top]
          rw [hpt1, hCycGet_rev C_top_0 hPos_top0 hRev_t m]
        · rw [hseg, hCycGet_rev C_top_0 hPos_top0 hRev_t m,
            hCycGet_rev C_top_0 hPos_top0 hRev_t (m + 1),
            show -1 - (m + 1) = -2 - m by ring, segment_symm ℝ]
    · have hεt_pos : ε_top = 1 := by linarith
      obtain ⟨hKne', hOri', hCar', hBdry', hChi', hSkel', hDecomp'⟩ :=
        tri_surf_swap23_reverses_bdry_cycles K_core C_bot_0 C_top_0
          hKne hOri_K hSkel_core hDecomp_0
      let K_sw := K_core.map (fun t => (t.1, t.2.2, t.2.1))
      have hPos_b' : 0 < C_bot_0.reverse.length := by simpa using hPos_bot0
      have hPos_t' : 0 < C_top_0.reverse.length := by simpa using hPos_top0
      let sb : ℤ → ℝ := fun m => s_bot_0 (-1 - m)
      have hSb_mono : StrictMono sb := by
        intro m₁ m₂ hlt
        have h := hMono_bot0 (-1 - m₂) (-1 - m₁) (by omega)
        rw [hεb_neg] at h; dsimp [sb]; linarith
      have hSt_mono : StrictMono s_top_0 := by
        intro m₁ m₂ hlt
        have h := hMono_top0 m₁ m₂ hlt
        rw [hεt_pos, one_mul] at h; linarith
      have hVerts_sw : ∀ v : R3, v ∈ annSurfVerts K_sw ↔ v ∈ annSurfVerts K_core := by
        intro v; unfold annSurfVerts; simp only [K_sw, List.mem_dedup, List.mem_flatMap,
          List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, hv⟩ => ⟨t, ht, by tauto⟩,
          fun ⟨t, ht, hv⟩ => ⟨(t.1, t.2.2, t.2.1), ⟨t, ht, rfl⟩, by tauto⟩⟩
      have hDir_sw : ∀ x y : R3, (x, y) ∈ annDirEdges K_sw ↔ (y, x) ∈ annDirEdges K_core := by
        intro x y; unfold annDirEdges; simp only [K_sw, List.mem_flatMap, List.mem_map,
          List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, h⟩ => ⟨t, ht, by tauto⟩,
          fun ⟨t, ht, h⟩ => ⟨(t.1, t.2.2, t.2.1), ⟨t, ht, rfl⟩, by tauto⟩⟩
      have hArcs_sw : ∀ i : Fin s_cuts.length, ∀ hi : i.val < γs.length,
          IsChordlessSpanningArc K_sw B_bot B_top (γs[i.val]'hi) := by
        intro i hi
        rcases (hArcs i hi).1 with ⟨hL, hN, hV, hE, hCh, hB0, hBL, hInt⟩
        refine ⟨hL, hN, fun v hv => (hVerts_sw v).mpr (hV v hv),
          fun k => ?_, fun a b hab => ?_, hB0, hBL,
          fun k hk0 hk1 => by rw [hBdry']; exact hInt k hk0 hk1⟩
        · obtain ⟨h1, h2⟩ := hE k
          exact ⟨(hDir_sw _ _).mpr h2, (hDir_sw _ _).mpr h1⟩
        · obtain ⟨h1, h2⟩ := hCh a b hab
          exact ⟨fun h => h2 ((hDir_sw _ _).mp h), fun h => h1 ((hDir_sw _ _).mp h)⟩
      refine ⟨K_sw, C_bot_0.reverse, C_top_0.reverse, hPos_b', hPos_t', sb, s_top_0,
        hKne', hOri', hCar', hBdry', hChi'.trans hChi_K, hSkel', hDecomp',
        (hCycSet_rev C_bot_0 hPos_bot0).trans hCycBot_0,
        (hCycSet_rev C_top_0 hPos_top0).trans hCycTop_0,
        hArcs_sw, hSb_mono,
        fun m => ?_,
        fun m => ?_,
        hSt_mono,
        fun m => by simpa [hεt_pos] using hPer_top0 m,
        fun m => ?_⟩
      · dsimp [sb]; simp only [List.length_reverse]
        have h := hPer_bot0 (-1 - m - (C_bot_0.length : ℤ))
        rw [show -1 - m - (C_bot_0.length : ℤ) + (C_bot_0.length : ℤ) = -1 - m by ring,
          hεb_neg] at h
        rw [show -1 - (m + (C_bot_0.length : ℤ)) = -1 - m - (C_bot_0.length : ℤ) by ring]
        linarith
      · obtain ⟨hpt, hseg⟩ := hCal_bot0 (-2 - m)
        obtain ⟨hpt1, _⟩ := hCal_bot0 (-1 - m)
        have hstep : (-2 - m : ℤ) + 1 = -1 - m := by ring
        rw [hstep] at hseg
        have hle : sb m ≤ sb (m + 1) := le_of_lt (hSb_mono (by omega))
        have hmin : min (s_bot_0 (-2 - m)) (s_bot_0 (-1 - m)) = sb m := by
          dsimp [sb] at hle ⊢
          rw [show -1 - (m + 1) = -2 - m by ring] at hle
          exact min_eq_right hle
        have hmax : max (s_bot_0 (-2 - m)) (s_bot_0 (-1 - m)) = sb (m + 1) := by
          dsimp [sb] at hle ⊢
          rw [show -1 - (m + 1) = -2 - m by ring] at hle ⊢
          exact max_eq_left hle
        rw [hmin, hmax] at hseg
        refine ⟨?_, ?_⟩
        · dsimp [sb, β_bot]; rw [hpt1, hCycGet_rev C_bot_0 hPos_bot0 hPos_b' m]
        · rw [hseg, hCycGet_rev C_bot_0 hPos_bot0 hPos_b' m,
            hCycGet_rev C_bot_0 hPos_bot0 hPos_b' (m + 1),
            show -1 - (m + 1) = -2 - m by ring, segment_symm ℝ]
      · intro hRev_t
        obtain ⟨hpt, hseg⟩ := hCal_top0 m
        have hle : s_top_0 m ≤ s_top_0 (m + 1) := le_of_lt (hSt_mono (by omega))
        rw [min_eq_left hle, max_eq_right hle] at hseg
        have hCycRevRev : ∀ k : ℤ, cycGet C_top_0.reverse.reverse hRev_t k = cycGet C_top_0 hPos_top0 k := by
          intro k; dsimp [cycGet]; simp [List.reverse_reverse]
        rw [hCycRevRev m, hCycRevRev (m + 1)]
        exact ⟨hpt, hseg⟩

  obtain ⟨K_norm, C_b, C_t, hPos_b, hPos_t, sb, st_rev,
      hKnorm_ne, hOri_norm, hCar_norm, hBdry_norm, hChi_norm, hSkel_norm,
      hDecomp_norm, hCyc_b, hCyc_t, hArcs_norm,
      hSb_mono, hSb_per, hSb_cal, hSt_mono, hSt_per, hSt_cal⟩ := hNormalized
  clear hDecomp_0 hCycBot_0 hCycTop_0
    hCal_bot0 hCal_top0 hMono_bot0 hPer_bot0 hMono_top0 hPer_top0
    hε_sum hε_bot hε_top
    hCycSet_rev hCycSet_eq_iUnion hCycGet_rev hSkel_core
  clear hPos_bot0 hPos_top0 s_bot_0 s_top_0 ε_bot ε_top
  clear C_bot_0 C_top_0
  let hRev_t : 0 < C_t.reverse.length := Nat.lt_of_lt_of_eq hPos_t C_t.length_reverse.symm

  
  
  
  have hHullInter : ∀ {t : AnnTri3}, t ∈ K_norm →
      ∀ {X Y : Set R3}, X ⊆ ({t.1, t.2.1, t.2.2} : Set R3) →
      Y ⊆ ({t.1, t.2.1, t.2.2} : Set R3) →
      convexHull ℝ X ∩ convexHull ℝ Y = convexHull ℝ (X ∩ Y) := by
    intro t ht X Y hX hY
    let V : Finset R3 := {t.1, t.2.1, t.2.2}
    have hVCoe : (V : Set R3) = {t.1, t.2.1, t.2.2} := by ext z; simp [V]
    have hAff3 : AffineIndependent ℝ ![t.1, t.2.1, t.2.2] :=
      affineIndependent_iff_not_collinear_set.mpr (hOri_norm.2.2.1 t ht)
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

  have hEdgeTriSub : ∀ {e : R3 × R3}, e ∈ annDirEdges K_norm →
      ∃ t ∈ K_norm, ({e.1, e.2} : Set R3) ⊆ ({t.1, t.2.1, t.2.2} : Set R3) ∧ e.1 ≠ e.2 := by
    intro e he
    unfold annDirEdges at he
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp he
    have hNC := hOri_norm.2.2.1 t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · refine ⟨t, ht, fun z hz => by simp at hz ⊢; tauto, fun h => hNC ?_⟩
      dsimp only at h
      have hS : ({t.1, t.2.1, t.2.2} : Set R3) = {t.2.1, t.2.2} := by
        ext z; simp [h]
      rw [hS]; exact collinear_pair ℝ _ _
    · refine ⟨t, ht, fun z hz => by simp at hz ⊢; tauto, fun h => hNC ?_⟩
      dsimp only at h
      have hS : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by
        ext z; simp [h]
      rw [hS]; exact collinear_pair ℝ _ _
    · refine ⟨t, ht, fun z hz => by simp at hz ⊢; tauto, fun h => hNC ?_⟩
      dsimp only at h
      have hS : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by
        ext z; simp [h]; exact or_comm
      rw [hS]; exact collinear_pair ℝ _ _

  have hEdgeSegInter : ∀ {e₁ e₂ : R3 × R3},
      e₁ ∈ annDirEdges K_norm → e₂ ∈ annDirEdges K_norm →
      segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 =
        convexHull ℝ (({e₁.1, e₁.2} : Set R3) ∩ {e₂.1, e₂.2}) := by
    intro e₁ e₂ he₁ he₂
    obtain ⟨t₁, ht₁, hS₁, _⟩ := hEdgeTriSub he₁
    obtain ⟨t₂, ht₂, hS₂, _⟩ := hEdgeTriSub he₂
    rw [← convexHull_pair e₁.1 e₁.2, ← convexHull_pair e₂.1 e₂.2]
    apply Set.Subset.antisymm
    · intro y ⟨hy₁, hy₂⟩
      have hyT₁ : y ∈ annTriSet t₁ := convexHull_mono hS₁ hy₁
      have hyT₂ : y ∈ annTriSet t₂ := convexHull_mono hS₂ hy₂
      have hyW : y ∈ convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
        rw [← hOri_norm.2.2.2.1 t₁ ht₁ t₂ ht₂]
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

  have hVertOnEdge : ∀ {v : R3} {e : R3 × R3},
      v ∈ annSurfVerts K_norm → e ∈ annDirEdges K_norm →
      v ∈ segment ℝ e.1 e.2 → v = e.1 ∨ v = e.2 := by
    intro v e hv he hv_seg
    unfold annSurfVerts at hv
    simp only [List.mem_dedup, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
    obtain ⟨t₁, ht₁, hv_t₁⟩ := hv
    obtain ⟨t₂, ht₂, hS₂, _⟩ := hEdgeTriSub he
    have hv_sub₁ : ({v} : Set R3) ⊆ {t₁.1, t₁.2.1, t₁.2.2} := by
      intro z hz; rw [Set.mem_singleton_iff.mp hz]; simpa using hv_t₁
    have hv_T₁ : v ∈ annTriSet t₁ := subset_convexHull ℝ _ (hv_sub₁ rfl)
    rw [← convexHull_pair e.1 e.2] at hv_seg
    have hv_T₂ : v ∈ annTriSet t₂ := convexHull_mono hS₂ hv_seg
    have hvW : v ∈ convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
      rw [← hOri_norm.2.2.2.1 t₁ ht₁ t₂ ht₂]
      exact ⟨hv_T₁, hv_T₂⟩
    have hv1 : v ∈ convexHull ℝ ({v} : Set R3) ∩
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) :=
      ⟨subset_convexHull ℝ _ rfl, hvW⟩
    rw [hHullInter ht₁ hv_sub₁ Set.inter_subset_left] at hv1
    have hv_in_t₂ : v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
      by_contra hn
      have hEmp : ({v} : Set R3) ∩ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]; rintro ⟨rfl, _, h2⟩; exact hn h2
      rw [hEmp, convexHull_empty] at hv1; exact hv1
    have hv_sub₂ : ({v} : Set R3) ⊆ {t₂.1, t₂.2.1, t₂.2.2} :=
      fun z hz => (Set.mem_singleton_iff.mp hz).symm ▸ hv_in_t₂
    have hv2 : v ∈ convexHull ℝ ({v} : Set R3) ∩ convexHull ℝ ({e.1, e.2} : Set R3) :=
      ⟨subset_convexHull ℝ _ rfl, hv_seg⟩
    rw [hHullInter ht₂ hv_sub₂ hS₂] at hv2
    by_contra hn
    have hEmp : ({v} : Set R3) ∩ {e.1, e.2} = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
        Set.mem_empty_iff_false, iff_false, not_and]; rintro rfl h; exact hn h
    rw [hEmp, convexHull_empty] at hv2; exact hv2

  have hCycEdgeInDir : ∀ {e : R3 × R3},
      (e ∈ cycleDirEdges C_b ∨ e ∈ cycleDirEdges C_t) → e ∈ annBdryEdges K_norm ∧ e ∈ annDirEdges K_norm := by
    intro e he
    have heB : e ∈ annBdryEdges K_norm :=
      hDecomp_norm.2.2.2.2.2.mem_iff.mpr (List.mem_append.mpr he)
    unfold annBdryEdges at heB
    exact ⟨heB, (List.mem_filter.mp heB).1⟩

  have hArcBdryInter : ∀ (j : Fin γs.length),
      let γ := γs[j.val]'j.isLt
      have hL2 : 2 ≤ γ.length := (hArcs_norm ⟨j.val, by omega⟩ j.isLt).1
      polyChain3D γ ∩ B_bot = {γ[0]'(by omega)} ∧
      polyChain3D γ ∩ B_top = {γ[γ.length - 1]'(by omega)} ∧
      γ[0]'(by omega) ∈ C_b ∧
      γ[γ.length - 1]'(by omega) ∈ C_t.reverse := by
    intro j γ hL2
    have hArc := hArcs_norm ⟨j.val, by omega⟩ j.isLt
    rcases hArc with ⟨_, _, hV_γ, hE_γ, _, h0_bot, hL_top, hInt_γ⟩
    have h0_pos : 0 < γ.length := by omega
    have hL_lt : γ.length - 1 < γ.length := by omega
    have hv0_B : γ[0]'h0_pos ∈ B_bot := h0_bot h0_pos
    have hvL_T : γ[γ.length - 1]'hL_lt ∈ B_top := hL_top hL_lt
    have hv0_C : γ[0]'h0_pos ∈ C_b := by
      have hv0_cyc : γ[0]'h0_pos ∈ cycSet C_b := hCyc_b.symm ▸ hv0_B
      rcases hv0_cyc with ⟨e, he, hmem⟩
      have heD := (hCycEdgeInDir (Or.inl he)).2
      unfold cycleDirEdges at he
      rcases List.mem_map.mp he with ⟨r, _, rfl⟩
      rcases hVertOnEdge (hV_γ _ (List.getElem_mem _)) heD hmem with h1 | h2
      · rw [h1]; exact List.getElem_mem _
      · rw [h2]; exact List.getElem_mem _
    have hvL_C : γ[γ.length - 1]'hL_lt ∈ C_t.reverse := by
      rw [List.mem_reverse]
      have hvL_cyc : γ[γ.length - 1]'hL_lt ∈ cycSet C_t := hCyc_t.symm ▸ hvL_T
      rcases hvL_cyc with ⟨e, he, hmem⟩
      have heD := (hCycEdgeInDir (Or.inr he)).2
      unfold cycleDirEdges at he
      rcases List.mem_map.mp he with ⟨r, _, rfl⟩
      rcases hVertOnEdge (hV_γ _ (List.getElem_mem _)) heD hmem with h1 | h2
      · rw [h1]; exact List.getElem_mem _
      · rw [h2]; exact List.getElem_mem _
    have hv0_chain : γ[0]'h0_pos ∈ polyChain3D γ :=
      ⟨⟨0, by omega⟩, left_mem_segment ℝ _ _⟩
    have hvL_chain : γ[γ.length - 1]'hL_lt ∈ polyChain3D γ := by
      refine ⟨⟨γ.length - 2, by omega⟩, ?_⟩
      have hidx : γ.length - 2 + 1 = γ.length - 1 := by omega
      simpa only [hidx] using right_mem_segment ℝ
        (γ[γ.length - 2]'(by omega)) (γ[γ.length - 1]'hL_lt)
    have hVertInBdry : ∀ (k : ℕ) (hk : k < γ.length),
        (γ[k]'hk ∈ B_bot → k = 0) ∧ (γ[k]'hk ∈ B_top → k = γ.length - 1) := by
      intro k hk
      have hNotMid : 0 < k → k + 1 < γ.length → γ[k]'hk ∉ annBdryCarrier K_norm :=
        hInt_γ ⟨k, hk⟩
      have hSubBdry : B_bot ⊆ annBdryCarrier K_norm ∧ B_top ⊆ annBdryCarrier K_norm := by
        rw [hBdry_norm, hBdry_union]
        exact ⟨Set.subset_union_left, Set.subset_union_right⟩
      refine ⟨fun hB => ?_, fun hT => ?_⟩
      · by_cases hk0 : k = 0
        · exact hk0
        · by_cases hkL : k = γ.length - 1
          · exfalso
            have hT' : γ[k]'hk ∈ B_top := by simpa [hkL] using hvL_T
            exact Set.disjoint_left.mp hDisj_BT hB hT'
          · exfalso
            exact hNotMid (by omega) (by omega) (hSubBdry.1 hB)
      · by_cases hkL : k = γ.length - 1
        · exact hkL
        · by_cases hk0 : k = 0
          · exfalso
            have hB' : γ[k]'hk ∈ B_bot := by simpa [hk0] using hv0_B
            exact Set.disjoint_left.mp hDisj_BT hB' hT
          · exfalso
            exact hNotMid (by omega) (by omega) (hSubBdry.2 hT)
    refine ⟨Set.Subset.antisymm ?_ (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact ⟨hv0_chain, hv0_B⟩),
      Set.Subset.antisymm ?_ (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact ⟨hvL_chain, hvL_T⟩),
      hv0_C, hvL_C⟩
    · rintro y ⟨⟨r, hy_seg⟩, hy_B⟩
      rcases (hCyc_b.symm ▸ hy_B : y ∈ cycSet C_b) with ⟨e, he, hy_e⟩
      obtain ⟨heB, heD⟩ := hCycEdgeInDir (Or.inl he)
      have he_in_B : e.1 ∈ B_bot ∧ e.2 ∈ B_bot :=
        ⟨hCyc_b ▸ ⟨e, he, left_mem_segment ℝ _ _⟩, hCyc_b ▸ ⟨e, he, right_mem_segment ℝ _ _⟩⟩
      have hy_int : y ∈ segment ℝ (γ[r.val]'(by omega)) (γ[r.val + 1]'(by omega)) ∩ segment ℝ e.1 e.2 :=
        ⟨hy_seg, hy_e⟩
      rw [hEdgeSegInter (hE_γ r).1 heD] at hy_int
      have hSub0 : (({γ[r.val]'(by omega), γ[r.val + 1]'(by omega)} : Set R3) ∩ {e.1, e.2}) ⊆
          {γ[0]'h0_pos} := by
        intro z ⟨hz1, hz2⟩
        have hzB : z ∈ B_bot := by rcases hz2 with rfl | rfl <;> [exact he_in_B.1; exact he_in_B.2]
        rcases hz1 with rfl | rfl
        · have hr0 := (hVertInBdry r.val (by omega)).1 hzB
          simp [hr0]
        · exfalso
          have hr1 := (hVertInBdry (r.val + 1) (by omega)).1 hzB
          omega
      have hy_hull := convexHull_mono hSub0 hy_int
      rwa [convexHull_singleton] at hy_hull
    · rintro y ⟨⟨r, hy_seg⟩, hy_T⟩
      rcases (hCyc_t.symm ▸ hy_T : y ∈ cycSet C_t) with ⟨e, he, hy_e⟩
      obtain ⟨heB, heD⟩ := hCycEdgeInDir (Or.inr he)
      have he_in_T : e.1 ∈ B_top ∧ e.2 ∈ B_top :=
        ⟨hCyc_t ▸ ⟨e, he, left_mem_segment ℝ _ _⟩, hCyc_t ▸ ⟨e, he, right_mem_segment ℝ _ _⟩⟩
      have hy_int : y ∈ segment ℝ (γ[r.val]'(by omega)) (γ[r.val + 1]'(by omega)) ∩ segment ℝ e.1 e.2 :=
        ⟨hy_seg, hy_e⟩
      rw [hEdgeSegInter (hE_γ r).1 heD] at hy_int
      have hSubL : (({γ[r.val]'(by omega), γ[r.val + 1]'(by omega)} : Set R3) ∩ {e.1, e.2}) ⊆
          {γ[γ.length - 1]'hL_lt} := by
        intro z ⟨hz1, hz2⟩
        have hzT : z ∈ B_top := by rcases hz2 with rfl | rfl <;> [exact he_in_T.1; exact he_in_T.2]
        rcases hz1 with rfl | rfl
        · exfalso
          have hrL := (hVertInBdry r.val (by omega)).2 hzT
          have := r.isLt; omega
        · have hrL := (hVertInBdry (r.val + 1) (by omega)).2 hzT
          simp [hrL]
      have hy_hull := convexHull_mono hSubL hy_int
      rwa [convexHull_singleton] at hy_hull

  have hSb_shift_int : ∀ (q : ℤ) (m : ℤ),
      sb (m + q * (C_b.length : ℤ)) = sb m + 8 * r₀ * (q : ℝ) ∧
      cycGet C_b hPos_b (m + q * (C_b.length : ℤ)) = cycGet C_b hPos_b m := by
    intro q
    induction q using Int.induction_on with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      have h1 : m + ((k : ℤ) + 1) * (C_b.length : ℤ) =
          (m + (k : ℤ) * (C_b.length : ℤ)) + (C_b.length : ℤ) := by ring
      rw [h1, hSb_per, (ih m).1, hCycGet_add_len C_b hPos_b, (ih m).2]
      refine ⟨?_, rfl⟩; push_cast; ring
    | pred k ih =>
      intro m
      have h1 : (m + (-(k : ℤ) - 1) * (C_b.length : ℤ)) + (C_b.length : ℤ) =
          m + (-(k : ℤ)) * (C_b.length : ℤ) := by ring
      have hper := hSb_per (m + (-(k : ℤ) - 1) * (C_b.length : ℤ))
      have hcyc := hCycGet_add_len C_b hPos_b (m + (-(k : ℤ) - 1) * (C_b.length : ℤ))
      rw [h1, (ih m).1] at hper
      rw [h1, (ih m).2] at hcyc
      refine ⟨?_, hcyc.symm⟩; push_cast at hper ⊢; linarith

  have hSt_shift_int : ∀ (q : ℤ) (m : ℤ),
      st_rev (m + q * (C_t.length : ℤ)) = st_rev m + 8 * r₀ * (q : ℝ) ∧
      cycGet C_t.reverse hRev_t (m + q * (C_t.length : ℤ)) = cycGet C_t.reverse hRev_t m := by
    intro q
    induction q using Int.induction_on with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      have h1 : m + ((k : ℤ) + 1) * (C_t.length : ℤ) =
          (m + (k : ℤ) * (C_t.length : ℤ)) + (C_t.length : ℤ) := by ring
      have h1' : m + ((k : ℤ) + 1) * (C_t.length : ℤ) =
          (m + (k : ℤ) * (C_t.length : ℤ)) + (C_t.reverse.length : ℤ) := by simp [h1]
      rw [h1, hSt_per, (ih m).1]
      refine ⟨by push_cast; ring, ?_⟩
      rw [← h1, h1', hCycGet_add_len C_t.reverse hRev_t, (ih m).2]
    | pred k ih =>
      intro m
      have h1 : (m + (-(k : ℤ) - 1) * (C_t.length : ℤ)) + (C_t.length : ℤ) =
          m + (-(k : ℤ)) * (C_t.length : ℤ) := by ring
      have hper := hSt_per (m + (-(k : ℤ) - 1) * (C_t.length : ℤ))
      have hcyc := hCycGet_add_len C_t.reverse hRev_t (m + (-(k : ℤ) - 1) * (C_t.length : ℤ))
      simp only [List.length_reverse] at hcyc
      rw [h1, (ih m).1] at hper
      rw [h1, (ih m).2] at hcyc
      exact ⟨by push_cast at hper ⊢; linarith, hcyc.symm⟩

  have hEx_mbot : ∀ i : Fin γs.length, ∃ m : ℤ,
      sb m = s_cuts[i.val]'(by omega) ∧
      ∀ h0 : 0 < (γs[i.val]'i.isLt).length,
        (γs[i.val]'i.isLt)[0]'h0 = cycGet C_b hPos_b m := by
    intro i
    have hi_s : i.val < s_cuts.length := by omega
    have hL2 : 2 ≤ (γs[i.val]'i.isLt).length := (hArcs_norm ⟨i.val, hi_s⟩ i.isLt).1
    have h0_pos : 0 < (γs[i.val]'i.isLt).length := by omega
    have hv0_in : (γs[i.val]'i.isLt)[0]'h0_pos ∈ C_b := (hArcBdryInter i).2.2.1
    obtain ⟨r, hr, hCr⟩ := List.mem_iff_getElem.mp hv0_in
    have hCyc_r : cycGet C_b hPos_b (r : ℤ) = (γs[i.val]'i.isLt)[0]'h0_pos := by
      dsimp [cycGet]
      have hm : (r : ℤ) % (C_b.length : ℤ) = (r : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr)
      rw [← hCr]; congr 1; rw [hm]; omega
    have hEq_β : β_bot (s_cuts[i.val]'hi_s) = β_bot (sb (r : ℤ)) := by
      calc β_bot (s_cuts[i.val]'hi_s)
          = (γs[i.val]'i.isLt)[0]'h0_pos := ((hArcs ⟨i.val, hi_s⟩ i.isLt).2.1 h0_pos).symm
        _ = cycGet C_b hPos_b (r : ℤ) := hCyc_r.symm
        _ = β_bot (sb (r : ℤ)) := ((hSb_cal (r : ℤ)).1).symm
    obtain ⟨q, hq⟩ := (hβbot_eq_iff _ _).mp hEq_β
    refine ⟨(r : ℤ) + q * (C_b.length : ℤ), ?_, ?_⟩
    · rw [(hSb_shift_int q (r : ℤ)).1]; linarith
    · intro h0'; rw [(hSb_shift_int q (r : ℤ)).2, hCyc_r]

  have hEx_mtop : ∀ i : Fin γs.length, ∃ m : ℤ,
      st_rev m = s_cuts[i.val]'(by omega) ∧
      ∀ hL : (γs[i.val]'i.isLt).length - 1 < (γs[i.val]'i.isLt).length,
        (γs[i.val]'i.isLt)[(γs[i.val]'i.isLt).length - 1]'hL =
          cycGet C_t.reverse hRev_t m := by
    intro i
    have hi_s : i.val < s_cuts.length := by omega
    have hL2 : 2 ≤ (γs[i.val]'i.isLt).length := (hArcs_norm ⟨i.val, hi_s⟩ i.isLt).1
    have hL_lt : (γs[i.val]'i.isLt).length - 1 < (γs[i.val]'i.isLt).length := by omega
    have hvL_in : (γs[i.val]'i.isLt)[(γs[i.val]'i.isLt).length - 1]'hL_lt ∈ C_t.reverse :=
      (hArcBdryInter i).2.2.2
    obtain ⟨r, hr, hCr⟩ := List.mem_iff_getElem.mp hvL_in
    have hCyc_r : cycGet C_t.reverse hRev_t (r : ℤ) =
        (γs[i.val]'i.isLt)[(γs[i.val]'i.isLt).length - 1]'hL_lt := by
      dsimp [cycGet]
      have hm : (r : ℤ) % (C_t.reverse.length : ℤ) = (r : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr)
      rw [← hCr]; congr 1; rw [hm]; omega
    have hEq_β : β_top (s_cuts[i.val]'hi_s) = β_top (st_rev (r : ℤ)) := by
      calc β_top (s_cuts[i.val]'hi_s)
          = (γs[i.val]'i.isLt)[(γs[i.val]'i.isLt).length - 1]'hL_lt :=
              ((hArcs ⟨i.val, hi_s⟩ i.isLt).2.2 hL_lt).symm
        _ = cycGet C_t.reverse hRev_t (r : ℤ) := hCyc_r.symm
        _ = β_top (st_rev (r : ℤ)) := ((hSt_cal (r : ℤ)).1).symm
    obtain ⟨q, hq⟩ := (hβtop_eq_iff _ _).mp hEq_β
    refine ⟨(r : ℤ) + q * (C_t.length : ℤ), ?_, ?_⟩
    · rw [(hSt_shift_int q (r : ℤ)).1]; linarith
    · intro hL'; rw [(hSt_shift_int q (r : ℤ)).2, hCyc_r]

  obtain ⟨m_bot, hm_bot_spec⟩ : ∃ m_bot : Fin γs.length → ℤ, ∀ i : Fin γs.length,
      sb (m_bot i) = s_cuts[i.val]'(by omega) ∧
      ∀ h0 : 0 < (γs[i.val]'i.isLt).length,
        (γs[i.val]'i.isLt)[0]'h0 = cycGet C_b hPos_b (m_bot i) :=
    ⟨fun i => Classical.choose (hEx_mbot i), fun i => Classical.choose_spec (hEx_mbot i)⟩
  obtain ⟨m_top, hm_top_spec⟩ : ∃ m_top : Fin γs.length → ℤ, ∀ i : Fin γs.length,
      st_rev (m_top i) = s_cuts[i.val]'(by omega) ∧
      ∀ hL : (γs[i.val]'i.isLt).length - 1 < (γs[i.val]'i.isLt).length,
        (γs[i.val]'i.isLt)[(γs[i.val]'i.isLt).length - 1]'hL =
          cycGet C_t.reverse hRev_t (m_top i) :=
    ⟨fun i => Classical.choose (hEx_mtop i), fun i => Classical.choose_spec (hEx_mtop i)⟩

  have hScuts_lt : ∀ (i j : ℕ) (hi : i < s_cuts.length) (hj : j < s_cuts.length),
      i < j → s_cuts[i]'hi < s_cuts[j]'hj :=
    List.pairwise_iff_getElem.mp (List.IsChain.pairwise hSorted)

  have hMono_mbot : StrictMono m_bot := by
    intro i j hij
    refine hSb_mono.lt_iff_lt.mp ?_
    rw [(hm_bot_spec i).1, (hm_bot_spec j).1]
    exact hScuts_lt i.val j.val (by omega) (by omega) hij
  have hWrap_mbot : ∀ (h0 : 0 < γs.length) (hL : γs.length - 1 < γs.length),
      m_bot ⟨γs.length - 1, hL⟩ < m_bot ⟨0, h0⟩ + (C_b.length : ℤ) := by
    intro h0 hL
    refine hSb_mono.lt_iff_lt.mp ?_
    rw [hSb_per, (hm_bot_spec ⟨γs.length - 1, hL⟩).1, (hm_bot_spec ⟨0, h0⟩).1]
    have hs0 := (hValid_s _ (List.getElem_mem (show 0 < s_cuts.length by omega))).1
    have hsL := (hValid_s _ (List.getElem_mem (show γs.length - 1 < s_cuts.length by omega))).2.1
    linarith
  have hMono_mtop : StrictMono m_top := by
    intro i j hij
    refine hSt_mono.lt_iff_lt.mp ?_
    rw [(hm_top_spec i).1, (hm_top_spec j).1]
    exact hScuts_lt i.val j.val (by omega) (by omega) hij
  have hWrap_mtop : ∀ (h0 : 0 < γs.length) (hL : γs.length - 1 < γs.length),
      m_top ⟨γs.length - 1, hL⟩ < m_top ⟨0, h0⟩ + (C_t.length : ℤ) := by
    intro h0 hL
    refine hSt_mono.lt_iff_lt.mp ?_
    rw [hSt_per, (hm_top_spec ⟨γs.length - 1, hL⟩).1, (hm_top_spec ⟨0, h0⟩).1]
    have hs0 := (hValid_s _ (List.getElem_mem (show 0 < s_cuts.length by omega))).1
    have hsL := (hValid_s _ (List.getElem_mem (show γs.length - 1 < s_cuts.length by omega))).2.1
    linarith

  obtain ⟨n_st, tris_st, cyc_st, pos_st, hStrips, hUnion_strips, hInter_strips⟩ :=
    multi_arc_annulus_zero_cloning_disk_strips
      K_norm C_b C_t hPos_b hPos_t γs m_bot m_top
      hKnorm_ne hOri_norm hChi_norm hSkel_norm hDecomp_norm hγ_len2
      (fun i => by
        rw [show {y : R3 | ∃ e ∈ cycleDirEdges C_b, y ∈ segment ℝ e.1 e.2} = B_bot from hCyc_b,
            show {y : R3 | ∃ e ∈ cycleDirEdges C_t, y ∈ segment ℝ e.1 e.2} = B_top from hCyc_t]
        exact hArcs_norm ⟨i.val, by omega⟩ i.isLt)
      hDisj_arcs
      hMono_mbot hWrap_mbot hMono_mtop hWrap_mtop
      (fun i h0 => (hm_bot_spec i).2 h0)
      (fun i hL => (hm_top_spec i).2 hL)
  clear hHullInter hEdgeTriSub hVertOnEdge hCycEdgeInDir hCycGet_add_len
    hSb_shift_int hSt_shift_int hEx_mbot hEx_mtop
    hMono_mbot hWrap_mbot hMono_mtop hWrap_mtop
    hKnorm_ne hOri_norm hChi_norm hSkel_norm hDecomp_norm hCyc_b hCyc_t

  
  
  
  let arcEval : List R3 → ℝ → R3 := fun γ t =>
    if h : γ.length ≤ 1 then 0
    else
      let M : ℕ := γ.length - 1
      let s : ℝ := max 0 (min (M : ℝ) ((M : ℝ) * t))
      let k : ℕ := min (M - 1) (Int.floor s).toNat
      let α : ℝ := s - (k : ℝ)
      (1 - α) • (γ[k]'(by omega)) + α • (γ[k + 1]'(by omega))

  have hArcEval_seg : ∀ (γ : List R3), 2 ≤ γ.length →
      let M : ℕ := γ.length - 1
      ∀ (r : Fin M) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 →
        arcEval γ (((r.val : ℝ) + lam) / (M : ℝ)) =
          (1 - lam) • (γ[r.val]'(by omega)) + lam • (γ[r.val + 1]'(by omega)) := by
    intro γ hL2 M r lam ⟨hlam0, hlam1⟩
    have hnot1 : ¬ γ.length ≤ 1 := by omega
    have hM_pos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hr_le : (r.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast r.isLt
    have hs_mul : (M : ℝ) * (((r.val : ℝ) + lam) / (M : ℝ)) = (r.val : ℝ) + lam :=
      mul_div_cancel₀ _ hM_ne
    have hs_clamp : max 0 (min (M : ℝ) ((r.val : ℝ) + lam)) = (r.val : ℝ) + lam := by
      rw [min_eq_right (by linarith), max_eq_right (by positivity)]
    dsimp only [arcEval]
    rw [dif_neg hnot1]
    change (let s : ℝ := max 0 (min (M : ℝ) ((M : ℝ) * (((r.val : ℝ) + lam) / (M : ℝ))))
      let k : ℕ := min (M - 1) (Int.floor s).toNat
      let α : ℝ := s - (k : ℝ)
      (1 - α) • (γ[k]'(by omega)) + α • (γ[k + 1]'(by omega))) = _
    simp only [hs_mul, hs_clamp]
    rcases lt_or_eq_of_le hlam1 with hlt1 | rfl
    · have hfl : Int.floor ((r.val : ℝ) + lam) = (r.val : ℤ) := by
        rw [Int.floor_eq_iff]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hk : min (M - 1) (Int.floor ((r.val : ℝ) + lam)).toNat = r.val := by
        rw [hfl, Int.toNat_natCast]; exact min_eq_right (by have := r.isLt; omega)
      simp only [hk, add_sub_cancel_left]
    · have hfl : Int.floor ((r.val : ℝ) + 1) = ((r.val + 1 : ℕ) : ℤ) := by
        have hcast : (r.val : ℝ) + 1 = ((r.val + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, Int.floor_natCast]
      by_cases hr1 : r.val + 1 < M
      · have hk : min (M - 1) (Int.floor ((r.val : ℝ) + 1)).toNat = r.val + 1 := by
          rw [hfl, Int.toNat_natCast]; exact min_eq_right (by omega)
        simp only [hk]; push_cast; simp
      · have hr_eq : r.val = M - 1 := by have := r.isLt; omega
        have hk : min (M - 1) (Int.floor ((r.val : ℝ) + 1)).toNat = r.val := by
          rw [hfl, Int.toNat_natCast, hr_eq]; exact min_eq_left (by omega)
        simp only [hk]; simp

  have hArcEval_ends : ∀ (γ : List R3) (hL2 : 2 ≤ γ.length),
      arcEval γ 0 = γ[0]'(by omega) ∧ arcEval γ 1 = γ[γ.length - 1]'(by omega) := by
    intro γ hL2
    let M : ℕ := γ.length - 1
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (show 0 < M by omega))
    refine ⟨?_, ?_⟩
    · have h0 := hArcEval_seg γ hL2 ⟨0, by omega⟩ 0 ⟨le_rfl, zero_le_one⟩
      simpa using h0
    · have h1 := hArcEval_seg γ hL2 ⟨M - 1, by omega⟩ 1 ⟨zero_le_one, le_rfl⟩
      have harg : (((M - 1 : ℕ) : ℝ) + 1) / (M : ℝ) = 1 := by
        have hnum : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
          exact_mod_cast (show M - 1 + 1 = M by omega)
        rw [hnum, div_self hM_ne]
      have hidx : M - 1 + 1 = γ.length - 1 := by omega
      rw [harg] at h1
      simpa [hidx] using h1

  have hArcEval_props : ∀ (j : Fin γs.length),
      let γ := γs[j.val]'j.isLt
      have hL2 : 2 ≤ γ.length := (hArcs_norm ⟨j.val, by omega⟩ j.isLt).1
      let M : ℕ := γ.length - 1
      ContinuousOn (arcEval γ) (Set.Icc (0 : ℝ) 1) ∧
      Set.InjOn (arcEval γ) (Set.Icc (0 : ℝ) 1) ∧
      (∀ r : Fin M,
        arcEval γ '' Set.Icc ((r.val : ℝ) / (M : ℝ)) (((r.val + 1 : ℕ) : ℝ) / (M : ℝ)) =
          segment ℝ (γ[r.val]'(by omega)) (γ[r.val + 1]'(by omega))) ∧
      arcEval γ '' Set.Icc (0 : ℝ) 1 = polyChain3D γ ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, arcEval γ t ∉ B_bot ∪ B_top) := by
    intro j γ hL2 M
    have hArc := hArcs_norm ⟨j.val, by omega⟩ j.isLt
    rcases hArc with ⟨_, hNodup_γ, _, hE_γ, _, _, _, _⟩
    have hM_pos_nat : 0 < M := by omega
    have hM_pos : 0 < (M : ℝ) := by exact_mod_cast hM_pos_nat
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hOnSeg : ∀ r : Fin M, ∀ t ∈ Set.Icc ((r.val : ℝ) / (M : ℝ)) (((r.val + 1 : ℕ) : ℝ) / (M : ℝ)),
        let lam : ℝ := (M : ℝ) * t - (r.val : ℝ)
        lam ∈ Set.Icc (0 : ℝ) 1 ∧
        arcEval γ t = (1 - lam) • (γ[r.val]'(by omega)) + lam • (γ[r.val + 1]'(by omega)) := by
      intro r t ⟨ht0, ht1⟩ lam
      have h1 : (r.val : ℝ) ≤ (M : ℝ) * t := by
        have := mul_le_mul_of_nonneg_left ht0 (le_of_lt hM_pos)
        rwa [mul_div_cancel₀ _ hM_ne] at this
      have h2 : (M : ℝ) * t ≤ (r.val : ℝ) + 1 := by
        have := mul_le_mul_of_nonneg_left ht1 (le_of_lt hM_pos)
        rw [mul_div_cancel₀ _ hM_ne] at this
        push_cast at this; exact this
      have hlam : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [lam]; linarith, by dsimp [lam]; linarith⟩
      refine ⟨hlam, ?_⟩
      have ht_eq : t = ((r.val : ℝ) + lam) / (M : ℝ) := by dsimp [lam]; field_simp [hM_ne]; ring
      rw [ht_eq]; exact hArcEval_seg γ hL2 r lam hlam
    have hContSeg : ∀ r : Fin M,
        ContinuousOn (arcEval γ) (Set.Icc ((r.val : ℝ) / (M : ℝ)) (((r.val + 1 : ℕ) : ℝ) / (M : ℝ))) := by
      intro r
      have hAffC : Continuous (fun t : ℝ =>
          (1 - ((M : ℝ) * t - (r.val : ℝ))) • (γ[r.val]'(by omega)) +
          ((M : ℝ) * t - (r.val : ℝ)) • (γ[r.val + 1]'(by omega))) :=
        ((continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const)).smul
          continuous_const).add
          (((continuous_const.mul continuous_id).sub continuous_const).smul continuous_const)
      exact hAffC.continuousOn.congr (fun t ht => (hOnSeg r t ht).2)
    have hContPref : ∀ (k : ℕ), 1 ≤ k → k ≤ M →
        ContinuousOn (arcEval γ) (Set.Icc 0 ((k : ℝ) / (M : ℝ))) := by
      intro k
      induction k with
      | zero => intro hk; omega
      | succ m ihm =>
        intro _ hmM
        by_cases hm0 : m = 0
        · subst hm0; simpa using hContSeg ⟨0, hM_pos_nat⟩
        · have hU : Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) / (M : ℝ)) =
              Set.Icc 0 ((m : ℝ) / (M : ℝ)) ∪
                Set.Icc ((m : ℝ) / (M : ℝ)) (((m + 1 : ℕ) : ℝ) / (M : ℝ)) := by
            ext t; simp only [Set.mem_Icc, Set.mem_union]
            have hle_m : (0 : ℝ) ≤ (m : ℝ) / (M : ℝ) := by positivity
            have hle_m1 : (m : ℝ) / (M : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (M : ℝ) :=
              div_le_div_of_nonneg_right (by push_cast; linarith) (le_of_lt hM_pos)
            exact ⟨fun ⟨h0, h2⟩ => (le_total t ((m : ℝ) / (M : ℝ))).elim
              (fun h => Or.inl ⟨h0, h⟩) (fun h => Or.inr ⟨h, h2⟩),
              fun h => h.elim (fun ⟨h0, h1⟩ => ⟨h0, le_trans h1 hle_m1⟩)
                (fun ⟨h1, h2⟩ => ⟨le_trans hle_m h1, h2⟩)⟩
          rw [hU]
          exact (ihm (by omega) (by omega)).union_of_isClosed
            (hContSeg ⟨m, hmM⟩) isClosed_Icc isClosed_Icc
    have hCont01 : ContinuousOn (arcEval γ) (Set.Icc (0 : ℝ) 1) := by
      have h1 := hContPref M hM_pos_nat le_rfl
      rwa [div_self hM_ne] at h1
    have hSegImg : ∀ r : Fin M,
        arcEval γ '' Set.Icc ((r.val : ℝ) / (M : ℝ)) (((r.val + 1 : ℕ) : ℝ) / (M : ℝ)) =
          segment ℝ (γ[r.val]'(by omega)) (γ[r.val + 1]'(by omega)) := by
      intro r
      apply Set.Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨hlam, hEq⟩ := hOnSeg r t ht
        rw [hEq]
        exact ⟨1 - ((M : ℝ) * t - (r.val : ℝ)), (M : ℝ) * t - (r.val : ℝ),
          by linarith [hlam.2], hlam.1, by ring, rfl⟩
      · rintro y ⟨a, b, ha, hb, hab, rfl⟩
        have hb_Icc : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
        let t : ℝ := ((r.val : ℝ) + b) / (M : ℝ)
        have ht : t ∈ Set.Icc ((r.val : ℝ) / (M : ℝ)) (((r.val + 1 : ℕ) : ℝ) / (M : ℝ)) :=
          ⟨div_le_div_of_nonneg_right (by linarith) (le_of_lt hM_pos),
           div_le_div_of_nonneg_right (by push_cast; linarith) (le_of_lt hM_pos)⟩
        refine ⟨t, ht, ?_⟩
        rw [hArcEval_seg γ hL2 r b hb_Icc, show 1 - b = a by linarith]
    have hDecompT : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ r : Fin M, t ∈ Set.Icc ((r.val : ℝ) / (M : ℝ)) (((r.val + 1 : ℕ) : ℝ) / (M : ℝ)) := by
      intro t ⟨ht0, ht1⟩
      let s : ℝ := (M : ℝ) * t
      have hs0 : 0 ≤ s := mul_nonneg (le_of_lt hM_pos) ht0
      have hsM : s ≤ (M : ℝ) := mul_le_of_le_one_right (le_of_lt hM_pos) ht1
      let k : ℕ := min (M - 1) (Int.floor s).toNat
      have hk_lt : k < M := by omega
      have hfl0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
      have hfl_eq : ((Int.floor s).toNat : ℝ) = (Int.floor s : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl0
      refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
      · dsimp only
        rw [div_le_iff₀ hM_pos]
        dsimp [k]
        by_cases hle : (Int.floor s).toNat ≤ M - 1
        · rw [min_eq_right hle, hfl_eq]
          have hfl_le : (Int.floor s : ℝ) ≤ (M : ℝ) * t := Int.floor_le s
          linarith
        · rw [min_eq_left (by omega)]
          have hgeM : M ≤ (Int.floor s).toNat := by omega
          have hgeR : (M : ℝ) ≤ (Int.floor s : ℝ) := by
            rw [← hfl_eq]; exact_mod_cast hgeM
          have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
          have hfl_le : (Int.floor s : ℝ) ≤ (M : ℝ) * t := Int.floor_le s
          linarith
      · dsimp only
        rw [le_div_iff₀ hM_pos]
        dsimp [k]
        by_cases hle : (Int.floor s).toNat < M
        · have hmin : min (M - 1) (Int.floor s).toNat = (Int.floor s).toNat :=
            min_eq_right (by omega)
          rw [hmin]; push_cast; rw [hfl_eq]
          have hfl_lt : (M : ℝ) * t < (Int.floor s : ℝ) + 1 := Int.lt_floor_add_one s
          linarith
        · have hmin : min (M - 1) (Int.floor s).toNat = M - 1 := min_eq_left (by omega)
          rw [hmin]
          have h1 : (M - 1 + 1 : ℕ) = M := by omega
          rw [show ((M - 1 + 1 : ℕ) : ℝ) = (M : ℝ) by exact_mod_cast h1]
          dsimp [s] at hsM; linarith
    have hChainImg : arcEval γ '' Set.Icc (0 : ℝ) 1 = polyChain3D γ := by
      apply Set.Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨r, htr⟩ := hDecompT t ht
        exact ⟨r, hSegImg r ▸ Set.mem_image_of_mem _ htr⟩
      · rintro y ⟨r, hy_seg⟩
        rw [← hSegImg r] at hy_seg
        rcases hy_seg with ⟨t, htr, rfl⟩
        refine ⟨t, ⟨?_, ?_⟩, rfl⟩
        · exact le_trans (by positivity) htr.1
        · exact le_trans htr.2 ((div_le_one hM_pos).mpr (by exact_mod_cast r.isLt))
    have hInj01 : Set.InjOn (arcEval γ) (Set.Icc (0 : ℝ) 1) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      obtain ⟨r₁, htr₁⟩ := hDecompT t₁ ht₁
      obtain ⟨r₂, htr₂⟩ := hDecompT t₂ ht₂
      obtain ⟨hlam₁, heq₁⟩ := hOnSeg r₁ t₁ htr₁
      obtain ⟨hlam₂, heq₂⟩ := hOnSeg r₂ t₂ htr₂
      set lam₁ : ℝ := (M : ℝ) * t₁ - (r₁.val : ℝ)
      set lam₂ : ℝ := (M : ℝ) * t₂ - (r₂.val : ℝ)
      have ht₁_val : t₁ = ((r₁.val : ℝ) + lam₁) / (M : ℝ) := by
        dsimp [lam₁]; field_simp [hM_ne]; ring
      have ht₂_val : t₂ = ((r₂.val : ℝ) + lam₂) / (M : ℝ) := by
        dsimp [lam₂]; field_simp [hM_ne]; ring
      have hy_int : arcEval γ t₁ ∈
          segment ℝ (γ[r₁.val]'(by omega)) (γ[r₁.val + 1]'(by omega)) ∩
          segment ℝ (γ[r₂.val]'(by omega)) (γ[r₂.val + 1]'(by omega)) :=
        ⟨hSegImg r₁ ▸ Set.mem_image_of_mem _ htr₁,
         hEq ▸ hSegImg r₂ ▸ Set.mem_image_of_mem _ htr₂⟩
      rw [hEdgeSegInter (hE_γ r₁).1 (hE_γ r₂).1] at hy_int
      have hGetInj : ∀ (a b : ℕ) (ha : a < γ.length) (hb : b < γ.length),
          γ[a]'ha = γ[b]'hb → a = b := fun a b ha hb h =>
        (List.Nodup.getElem_inj_iff hNodup_γ).mp h
      have hSegInj : ∀ (r : Fin M) {μ₁ μ₂ : ℝ},
          (1 - μ₁) • (γ[r.val]'(by omega)) + μ₁ • (γ[r.val + 1]'(by omega)) =
          (1 - μ₂) • (γ[r.val]'(by omega)) + μ₂ • (γ[r.val + 1]'(by omega)) → μ₁ = μ₂ := by
        intro r μ₁ μ₂ h
        have hne_v : γ[r.val + 1]'(by omega) - γ[r.val]'(by omega) ≠ 0 :=
          sub_ne_zero.mpr (fun heq => by
            have := hGetInj (r.val + 1) r.val (by omega) (by omega) heq; omega)
        have hdiff : (μ₁ - μ₂) • (γ[r.val + 1]'(by omega) - γ[r.val]'(by omega)) = 0 := by
          calc (μ₁ - μ₂) • (γ[r.val + 1]'(by omega) - γ[r.val]'(by omega))
              = ((1 - μ₁) • (γ[r.val]'(by omega)) + μ₁ • (γ[r.val + 1]'(by omega))) -
                ((1 - μ₂) • (γ[r.val]'(by omega)) + μ₂ • (γ[r.val + 1]'(by omega))) := by
                  simp only [smul_sub, sub_smul, one_smul]; abel
            _ = 0 := sub_eq_zero.mpr h
        exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hne_v)
      by_cases hr_eq : r₁ = r₂
      · subst hr_eq
        rw [heq₁, heq₂] at hEq
        rw [ht₁_val, ht₂_val, hSegInj r₁ hEq]
      · have hr1_0 : r₁.val < γ.length := Nat.lt_of_lt_of_le r₁.isLt (Nat.sub_le _ _)
        have hr1_1 : r₁.val + 1 < γ.length := Nat.add_lt_of_lt_sub r₁.isLt
        have hr2_0 : r₂.val < γ.length := Nat.lt_of_lt_of_le r₂.isLt (Nat.sub_le _ _)
        have hr2_1 : r₂.val + 1 < γ.length := Nat.add_lt_of_lt_sub r₂.isLt
        by_cases hr12 : r₁.val + 1 = r₂.val
        · have hSetInt : (({γ[r₁.val]'hr1_0, γ[r₁.val + 1]'hr1_1} : Set R3) ∩
              {γ[r₂.val]'hr2_0, γ[r₂.val + 1]'hr2_1}) ⊆ {γ[r₁.val + 1]'hr1_1} := by
            intro z ⟨hz1, hz2⟩
            rcases hz1 with rfl | rfl
            · exfalso
              rcases hz2 with h | h
              · have := hGetInj r₁.val r₂.val hr1_0 hr2_0 h; omega
              · have := hGetInj r₁.val (r₂.val + 1) hr1_0 hr2_1 h; omega
            · rfl
          have hy_eq : arcEval γ t₁ = γ[r₁.val + 1]'hr1_1 := by
            have := convexHull_mono hSetInt hy_int
            rwa [convexHull_singleton, Set.mem_singleton_iff] at this
          have hμ₁ : lam₁ = 1 := hSegInj r₁ (by rw [← heq₁, hy_eq]; simp)
          have hμ₂ : lam₂ = 0 := hSegInj r₂ (by
            rw [← heq₂, ← hEq, hy_eq]; simp [hr12])
          rw [ht₁_val, ht₂_val, hμ₁, hμ₂, ← hr12]; push_cast; ring
        · by_cases hr21 : r₂.val + 1 = r₁.val
          · have hSetInt : (({γ[r₁.val]'hr1_0, γ[r₁.val + 1]'hr1_1} : Set R3) ∩
                {γ[r₂.val]'hr2_0, γ[r₂.val + 1]'hr2_1}) ⊆ {γ[r₂.val + 1]'hr2_1} := by
              intro z ⟨hz1, hz2⟩
              rcases hz2 with rfl | rfl
              · exfalso
                rcases hz1 with h | h
                · have := hGetInj r₂.val r₁.val hr2_0 hr1_0 h; omega
                · have := hGetInj r₂.val (r₁.val + 1) hr2_0 hr1_1 h; omega
              · rfl
            have hy_eq : arcEval γ t₁ = γ[r₂.val + 1]'hr2_1 := by
              have := convexHull_mono hSetInt hy_int
              rwa [convexHull_singleton, Set.mem_singleton_iff] at this
            have hμ₁ : lam₁ = 0 := hSegInj r₁ (by rw [← heq₁, hy_eq]; simp [hr21])
            have hμ₂ : lam₂ = 1 := hSegInj r₂ (by rw [← heq₂, ← hEq, hy_eq]; simp)
            rw [ht₁_val, ht₂_val, hμ₁, hμ₂, ← hr21]; push_cast; ring
          · exfalso
            have hEmp : (({γ[r₁.val]'hr1_0, γ[r₁.val + 1]'hr1_1} : Set R3) ∩
                {γ[r₂.val]'hr2_0, γ[r₂.val + 1]'hr2_1}) = ∅ := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                Set.mem_empty_iff_false, iff_false, not_and]
              rintro (rfl | rfl) (h | h)
              · exact hr_eq (Fin.ext (hGetInj _ _ hr1_0 hr2_0 h))
              · exact hr21 (hGetInj _ _ hr1_0 hr2_1 h).symm
              · exact hr12 (hGetInj _ _ hr1_1 hr2_0 h)
              · have := hGetInj _ _ hr1_1 hr2_1 h
                exact hr_eq (Fin.ext (by omega))
            rw [hEmp, convexHull_empty] at hy_int; exact hy_int
    refine ⟨hCont01, hInj01, hSegImg, hChainImg, ?_⟩
    intro t ⟨ht0, ht1⟩ hInBT
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht0, le_of_lt ht1⟩
    have hy_ch : arcEval γ t ∈ polyChain3D γ := hChainImg ▸ Set.mem_image_of_mem _ ht_Icc
    obtain ⟨hIntB, hIntT, _, _⟩ := hArcBdryInter j
    obtain ⟨hEnd0, hEnd1⟩ := hArcEval_ends γ hL2
    rcases hInBT with hB | hT
    · have hy0 : arcEval γ t = γ[0]'(by omega) := by
        have : arcEval γ t ∈ polyChain3D γ ∩ B_bot := ⟨hy_ch, hB⟩
        rwa [hIntB, Set.mem_singleton_iff] at this
      have ht_eq0 : t = 0 := hInj01 ht_Icc ⟨le_rfl, zero_le_one⟩ (hy0.trans hEnd0.symm)
      linarith
    · have hy1 : arcEval γ t = γ[γ.length - 1]'(by omega) := by
        have : arcEval γ t ∈ polyChain3D γ ∩ B_top := ⟨hy_ch, hT⟩
        rwa [hIntT, Set.mem_singleton_iff] at this
      have ht_eq1 : t = 1 := hInj01 ht_Icc ⟨zero_le_one, le_rfl⟩ (hy1.trans hEnd1.symm)
      linarith

  have hEx_arcEval : ∃ f_ae : List R3 → ℝ → R3,
      (∀ (γ : List R3), 2 ≤ γ.length →
        let M : ℕ := γ.length - 1
        ∀ (r : Fin M) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 →
          f_ae γ (((r.val : ℝ) + lam) / (M : ℝ)) =
            (1 - lam) • (γ[r.val]'(by omega)) + lam • (γ[r.val + 1]'(by omega))) ∧
      (∀ (γ : List R3) (hL2 : 2 ≤ γ.length),
        f_ae γ 0 = γ[0]'(by omega) ∧ f_ae γ 1 = γ[γ.length - 1]'(by omega)) ∧
      (∀ (j : Fin γs.length),
        let γ := γs[j.val]'j.isLt
        have hL2 : 2 ≤ γ.length := (hArcs_norm ⟨j.val, by omega⟩ j.isLt).1
        let M : ℕ := γ.length - 1
        ContinuousOn (f_ae γ) (Set.Icc (0 : ℝ) 1) ∧
        Set.InjOn (f_ae γ) (Set.Icc (0 : ℝ) 1) ∧
        (∀ r : Fin M,
          f_ae γ '' Set.Icc ((r.val : ℝ) / (M : ℝ)) (((r.val + 1 : ℕ) : ℝ) / (M : ℝ)) =
            segment ℝ (γ[r.val]'(by omega)) (γ[r.val + 1]'(by omega))) ∧
        f_ae γ '' Set.Icc (0 : ℝ) 1 = polyChain3D γ ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, f_ae γ t ∉ B_bot ∪ B_top)) :=
    ⟨arcEval, hArcEval_seg, hArcEval_ends, hArcEval_props⟩
  clear hArcEval_props hArcEval_ends hArcEval_seg
  clear arcEval hEdgeSegInter hArcBdryInter
  obtain ⟨arcEval, hArcEval_seg, hArcEval_ends, hArcEval_props⟩ := hEx_arcEval

  have hAffSub : ∀ {g : ℝ → R3} {a b : ℝ}, a < b →
      (∀ lam ∈ Set.Icc (0 : ℝ) 1,
        g ((1 - lam) * a + lam * b) = (1 - lam) • g a + lam • g b) →
      ∀ {x y : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b →
      ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 →
        g ((1 - lam) * x + lam * y) = (1 - lam) • g x + lam • g y := by
    intro g a b hab hAff x y hx hy lam hlam
    have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    let μx : ℝ := (x - a) / (b - a)
    let μy : ℝ := (y - a) / (b - a)
    have hμx : μx ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hx.1]) (by linarith),
       (div_le_one (by linarith)).mpr (by linarith [hx.2])⟩
    have hμy : μy ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hy.1]) (by linarith),
       (div_le_one (by linarith)).mpr (by linarith [hy.2])⟩
    have hx_eq : x = (1 - μx) * a + μx * b := by dsimp [μx]; field_simp [hne]; ring
    have hy_eq : y = (1 - μy) * a + μy * b := by dsimp [μy]; field_simp [hne]; ring
    let μ : ℝ := (1 - lam) * μx + lam * μy
    have hμ : μ ∈ Set.Icc (0 : ℝ) 1 := hConvIcc hμx hμy hlam
    have hcomb : (1 - lam) * x + lam * y = (1 - μ) * a + μ * b := by
      rw [hx_eq, hy_eq]; dsimp [μ]; ring
    rw [hcomb, hAff μ hμ, hx_eq, hAff μx hμx, hy_eq, hAff μy hμy]
    have hc1 : 1 - μ = (1 - lam) * (1 - μx) + lam * (1 - μy) := by dsimp only [μ]; ring
    rw [hc1]; dsimp only [μ]; simp only [add_smul, mul_smul, smul_add]; abel

  have hFilterBrks : ∀ {s_lo s_hi : ℝ},
      0 < s_lo → s_lo < s_hi → s_hi < 16 * r₀ →
      let F := s_col_brks.filter (fun b => decide (s_lo < b ∧ b < s_hi))
      let S_fwd := [s_lo] ++ F ++ [s_hi]
      let S_rev := [s_hi] ++ F.reverse ++ [s_lo]
      List.Pairwise (· < ·) S_fwd ∧
      List.Pairwise (· > ·) S_rev ∧
      (∀ q : Fin (S_fwd.length - 1),
        let x := S_fwd[q.val]'(Nat.lt_of_lt_of_le q.isLt (Nat.sub_le _ _))
        let y := S_fwd[q.val + 1]'(Nat.add_lt_of_lt_sub q.isLt)
        ∃ p_idx : Fin (s_col_brks.length - 1),
          s_col_brks[p_idx.val]'(Nat.lt_of_lt_of_le p_idx.isLt (Nat.sub_le _ _)) ≤ x ∧
          y ≤ s_col_brks[p_idx.val + 1]'(Nat.add_lt_of_lt_sub p_idx.isLt)) ∧
      (∀ q : Fin (S_rev.length - 1),
        let x := S_rev[q.val]'(Nat.lt_of_lt_of_le q.isLt (Nat.sub_le _ _))
        let y := S_rev[q.val + 1]'(Nat.add_lt_of_lt_sub q.isLt)
        ∃ p_idx : Fin (s_col_brks.length - 1),
          s_col_brks[p_idx.val]'(Nat.lt_of_lt_of_le p_idx.isLt (Nat.sub_le _ _)) ≤ y ∧
          x ≤ s_col_brks[p_idx.val + 1]'(Nat.add_lt_of_lt_sub p_idx.isLt)) := by
    intro s_lo s_hi hlo_pos hlohi hhi_lt F S_fwd S_rev
    have hPairB : List.Pairwise (· < ·) s_col_brks := List.IsChain.pairwise hBrkChain
    have hPairF : List.Pairwise (· < ·) F := hPairB.filter _
    have hMemF : ∀ b ∈ F, s_lo < b ∧ b < s_hi := by
      intro b hb; simpa [F] using (List.mem_filter.mp hb).2
    have hPairFwd : List.Pairwise (· < ·) S_fwd := by
      change List.Pairwise (· < ·) (s_lo :: (F ++ [s_hi]))
      rw [List.pairwise_cons, List.pairwise_append]
      refine ⟨fun b hb => ?_, hPairF, List.pairwise_singleton _ _,
        fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact (hMemF a ha).2⟩
      rcases List.mem_append.mp hb with hbF | hbS
      · exact (hMemF b hbF).1
      · rw [List.mem_singleton.mp hbS]; exact hlohi
    have hSrev_eq : S_rev = S_fwd.reverse := by
      dsimp [S_rev, S_fwd]; simp [List.reverse_append]
    have hPairRev : List.Pairwise (· > ·) S_rev := by
      rw [hSrev_eq, List.pairwise_reverse]; exact hPairFwd
    have hNoBetween : ∀ q : Fin (S_fwd.length - 1),
        let x := S_fwd[q.val]'(Nat.lt_of_lt_of_le q.isLt (Nat.sub_le _ _))
        let y := S_fwd[q.val + 1]'(Nat.add_lt_of_lt_sub q.isLt)
        s_lo ≤ x ∧ x < y ∧ y ≤ s_hi ∧ ∀ b ∈ s_col_brks, ¬ (x < b ∧ b < y) := by
      intro q x y
      have hq0 : q.val < S_fwd.length := Nat.lt_of_lt_of_le q.isLt (Nat.sub_le _ _)
      have hq1 : q.val + 1 < S_fwd.length := Nat.add_lt_of_lt_sub q.isLt
      have hGetLt := List.pairwise_iff_getElem.mp hPairFwd
      have hxy : x < y := hGetLt q.val (q.val + 1) hq0 hq1 (Nat.lt_succ_self _)
      have h0_lt : 0 < S_fwd.length := by dsimp [S_fwd]; simp
      have h0_eq : S_fwd[0]'h0_lt = s_lo := rfl
      have hL_eq : S_fwd[S_fwd.length - 1]'(by omega) = s_hi := by
        change ((s_lo :: F) ++ [s_hi])[((s_lo :: F) ++ [s_hi]).length - 1]'(by simp) = s_hi
        rw [List.getElem_append_right (by simp)]
        simp
      have hx_ge : s_lo ≤ x := by
        rcases Nat.eq_zero_or_pos q.val with h0 | hpos
        · dsimp [x]; simp [h0, h0_eq]
        · exact le_of_lt (h0_eq ▸ hGetLt 0 q.val h0_lt hq0 hpos)
      have hy_le : y ≤ s_hi := by
        rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hq1) with hlt | heq
        · exact le_of_lt (hL_eq ▸ hGetLt (q.val + 1) (S_fwd.length - 1) hq1 (by omega) hlt)
        · dsimp [y]; simp [heq, hL_eq]
      refine ⟨hx_ge, hxy, hy_le, ?_⟩
      intro b hb ⟨hxb, hby⟩
      have hbF : b ∈ F := List.mem_filter.mpr ⟨hb, decide_eq_true ⟨by linarith, by linarith⟩⟩
      have hbS : b ∈ S_fwd := by dsimp [S_fwd]; simp [hbF]
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hbS
      rcases le_or_gt m q.val with hm_le | hm_gt
      · rcases eq_or_lt_of_le hm_le with rfl | hm_lt
        · exact lt_irrefl x hxb
        · exact absurd (hGetLt m q.val hm hq0 hm_lt) (not_lt_of_gt hxb)
      · have hm_ge1 : q.val + 1 ≤ m := by omega
        rcases eq_or_lt_of_le hm_ge1 with rfl | hm_gt1
        · exact lt_irrefl y hby
        · exact absurd (hGetLt (q.val + 1) m hq1 hm hm_gt1) (not_lt_of_gt hby)
    have hFindBox : ∀ x y : ℝ,
        s_lo ≤ x → x < y → y ≤ s_hi → (∀ b ∈ s_col_brks, ¬ (x < b ∧ b < y)) →
        ∃ p_idx : Fin (s_col_brks.length - 1),
          s_col_brks[p_idx.val]'(Nat.lt_of_lt_of_le p_idx.isLt (Nat.sub_le _ _)) ≤ x ∧
          y ≤ s_col_brks[p_idx.val + 1]'(Nat.add_lt_of_lt_sub p_idx.isLt) := by
      intro x y hx_lo _ hy_hi hNoB
      have hB_pos : 0 < s_col_brks.length := by omega
      let S_idx : Finset (Fin s_col_brks.length) :=
        Finset.univ.filter (fun k : Fin s_col_brks.length => s_col_brks[k.val]'k.isLt ≤ x)
      have h0_mem : (⟨0, hB_pos⟩ : Fin s_col_brks.length) ∈ S_idx :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hBrk0 hB_pos]; linarith⟩
      let p₀ : Fin s_col_brks.length := S_idx.max' ⟨⟨0, hB_pos⟩, h0_mem⟩
      have hp₀_le : s_col_brks[p₀.val]'p₀.isLt ≤ x :=
        (Finset.mem_filter.mp (Finset.max'_mem S_idx _)).2
      have hp₀_lt_sub : p₀.val < s_col_brks.length - 1 := by
        have hne_last : p₀.val ≠ s_col_brks.length - 1 := by
          intro heq
          have hval : s_col_brks[p₀.val]'p₀.isLt = 16 * r₀ := by
            simpa [heq] using hBrkL (by omega)
          linarith
        have := p₀.isLt; omega
      have hp₁_gt : x < s_col_brks[p₀.val + 1]'(Nat.add_lt_of_lt_sub hp₀_lt_sub) := by
        by_contra hnot
        let p₁ : Fin s_col_brks.length := ⟨p₀.val + 1, Nat.add_lt_of_lt_sub hp₀_lt_sub⟩
        have hle_max := Finset.le_max' S_idx p₁
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot⟩)
        change p₀.val + 1 ≤ p₀.val at hle_max; omega
      have hy_le_p1 : y ≤ s_col_brks[p₀.val + 1]'(Nat.add_lt_of_lt_sub hp₀_lt_sub) := by
        by_contra hnot
        exact hNoB _ (List.getElem_mem _) ⟨hp₁_gt, not_le.mp hnot⟩
      exact ⟨⟨p₀.val, hp₀_lt_sub⟩, hp₀_le, hy_le_p1⟩
    refine ⟨hPairFwd, hPairRev, fun q => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hNoBetween q
      exact hFindBox _ _ h1 h2 h3 h4
    · have hlen_eq : S_rev.length = S_fwd.length := by rw [hSrev_eq, List.length_reverse]
      have hq_lt : q.val < S_fwd.length - 1 := by have := q.isLt; omega
      have hlen_ge2 : 2 ≤ S_fwd.length := by dsimp [S_fwd]; simp
      let q' : Fin (S_fwd.length - 1) := ⟨S_fwd.length - 2 - q.val, by omega⟩
      obtain ⟨h1, h2, h3, h4⟩ := hNoBetween q'
      obtain ⟨p_idx, hp1, hp2⟩ := hFindBox _ _ h1 h2 h3 h4
      refine ⟨p_idx, ?_, ?_⟩
      · convert hp1 using 1; simp only [hSrev_eq, List.getElem_reverse]; congr 1; dsimp [q']; omega
      · convert hp2 using 1; simp only [hSrev_eq, List.getElem_reverse]; congr 1; dsimp [q']; omega

  have hGlueSorted : ∀ {A B : List ℝ} (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length),
      List.Pairwise (· < ·) A → List.Pairwise (· < ·) B →
      A[A.length - 1]'(by omega) = B[0]'(by omega) →
      let G := A.dropLast ++ B
      2 ≤ G.length ∧
      List.Pairwise (· < ·) G ∧
      (∀ h0 : 0 < G.length, G[0]'h0 = A[0]'(by omega)) ∧
      (∀ hL : G.length - 1 < G.length, G[G.length - 1]'hL = B[B.length - 1]'(by omega)) ∧
      (∀ q : Fin (G.length - 1),
        let x := G[q.val]'(Nat.lt_of_lt_of_le q.isLt (Nat.sub_le _ _))
        let y := G[q.val + 1]'(Nat.add_lt_of_lt_sub q.isLt)
        (∃ r : Fin (A.length - 1),
          x = A[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _)) ∧
          y = A[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt)) ∨
        (∃ r : Fin (B.length - 1),
          x = B[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _)) ∧
          y = B[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt))) := by
    intro A B hA2 hB2 hPA hPB hJoin G
    have hGetA := List.pairwise_iff_getElem.mp hPA
    have hGetB := List.pairwise_iff_getElem.mp hPB
    have hLenDL : A.dropLast.length = A.length - 1 := List.length_dropLast
    have hLenApp : (A.dropLast ++ B).length = A.length - 1 + B.length := by
      rw [List.length_append, hLenDL]
    have hLenG : G.length = A.length - 1 + B.length := hLenApp
    have hG2 : 2 ≤ G.length := by omega
    have hPG : List.Pairwise (· < ·) G := by
      dsimp [G]; rw [List.pairwise_append]
      refine ⟨hPA.sublist (List.dropLast_sublist A), hPB, ?_⟩
      intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
      have hi_lt : i < A.length - 1 := hLenDL ▸ hi
      have hx_eq : A.dropLast[i]'hi = A[i]'(by omega) := List.getElem_dropLast hi
      have h1 := hGetA i (A.length - 1) (by omega) (by omega) hi_lt
      have h2 : B[0]'(by omega) ≤ B[j]'hj := by
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · exact le_rfl
        · exact le_of_lt (hGetB 0 j (by omega) hj hpos)
      rw [hx_eq]; linarith
    refine ⟨hG2, hPG, ?_, ?_, ?_⟩
    · intro h0
      dsimp only [G]
      rw [List.getElem_append_left (by omega), List.getElem_dropLast (by omega)]
    · intro hL
      dsimp only [G]
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    · intro q x y
      have hq_lt : q.val < G.length - 1 := q.isLt
      by_cases hq : q.val < A.length - 1
      · left; refine ⟨⟨q.val, hq⟩, ?_, ?_⟩
        · dsimp only [x, G]
          rw [List.getElem_append_left (by omega), List.getElem_dropLast (by omega)]
        · dsimp only [y, G]
          by_cases hq1 : q.val + 1 < A.length - 1
          · rw [List.getElem_append_left (by omega), List.getElem_dropLast (by omega)]
          · rw [List.getElem_append_right (by omega)]
            have hsub : q.val + 1 - A.dropLast.length = 0 := by omega
            have hq1_eq : q.val + 1 = A.length - 1 := by omega
            simp only [hsub]; simp only [hq1_eq]; exact hJoin.symm
      · right
        have hr : q.val - (A.length - 1) < B.length - 1 := by omega
        refine ⟨⟨q.val - (A.length - 1), hr⟩, ?_, ?_⟩
        · dsimp only [x, G]
          rw [List.getElem_append_right (by omega)]; congr 1; omega
        · dsimp only [y, G]
          rw [List.getElem_append_right (by omega)]; congr 1; omega

  
  
  
  have hEx_aligned : ∀ i : Fin s_cuts.length,
      let i_γ : Fin γs.length := ⟨i.val, by omega⟩
      let i_nxt : Fin s_cuts.length := ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ hN_pos⟩
      let i_nxt_γ : Fin γs.length := ⟨(i.val + 1) % γs.length, Nat.mod_lt _ hγ_pos⟩
      let s_lo : ℝ := s_cuts[i.val]'i.isLt
      let s_hi : ℝ :=
        if i.val + 1 < s_cuts.length then s_cuts[i_nxt.val]'i_nxt.isLt
        else s_cuts[0]'hN_pos + 8 * r₀
      let γ_L := γs[i_γ.val]'i_γ.isLt
      let γ_R := γs[i_nxt_γ.val]'i_nxt_γ.isLt
      let geom_i : (Fin (n_st i_γ) → ℝ) → R3 :=
        fun w => ∑ v : Fin (n_st i_γ), w v • pos_st i_γ v
      ∃ (sqTris_i : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Ψ_i : ℝ × ℝ → R3),
        (∀ T ∈ sqTris_i, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
        closedSquare2 1 = {q : ℝ × ℝ | ∃ T ∈ sqTris_i, q ∈ triHull2D T} ∧
        ContinuousOn Ψ_i (closedSquare2 1) ∧
        Set.InjOn Ψ_i (closedSquare2 1) ∧
        Ψ_i '' closedSquare2 1 = geom_i '' surf2Carrier (n_st i_γ) (tris_st i_γ) ∧
        (∀ T ∈ sqTris_i, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] R3, Set.EqOn Ψ_i A (triHull2D T)) ∧
        (∀ q ∈ closedSquare2 1,
          Ψ_i q ∈ geom_i '' surf2BdryCarrier (n_st i_γ) (tris_st i_γ) ↔
            max (|q.1|) (|q.2|) = 1) ∧
        (∀ q₂ ∈ Set.Icc (-1 : ℝ) 1,
          Ψ_i (1, q₂) = arcEval γ_R ((1 + q₂) / 2) ∧
          Ψ_i (-1, q₂) = arcEval γ_L ((1 + q₂) / 2)) ∧
        (∀ q₁ ∈ Set.Icc (-1 : ℝ) 1,
          let s := ((1 - q₁) / 2) * s_lo + ((1 + q₁) / 2) * s_hi
          Ψ_i (q₁, -1) = β_bot s ∧ Ψ_i (q₁, 1) = β_top s) := by
    intro i i_γ i_nxt i_nxt_γ s_lo s_hi γ_L γ_R geom_i
    have hinxt_val_eq : i_nxt_γ.val = i_nxt.val := by
      dsimp [i_nxt_γ, i_nxt]; rw [hLen_eq]
    have hi_ne_nxt : i_γ ≠ i_nxt_γ := by
      intro hEq
      have hv : i.val = (i.val + 1) % γs.length := congrArg Fin.val hEq
      by_cases hlt : i.val + 1 < γs.length
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have heq : i.val + 1 = γs.length := by have := i.isLt; omega
        rw [heq, Nat.mod_self] at hv; omega

    have hslo_pos : 0 < s_lo := (hValid_s _ (List.getElem_mem i.isLt)).1
    have hslo_lt8 : s_lo < 8 * r₀ := (hValid_s _ (List.getElem_mem i.isLt)).2.1
    have hshi_bounds : s_lo < s_hi ∧ s_hi - s_lo < 8 * r₀ ∧ s_hi < 16 * r₀ := by
      dsimp only [s_hi]
      by_cases hlt : i.val + 1 < s_cuts.length
      · rw [if_pos hlt]
        have hmod : i_nxt.val = i.val + 1 := Nat.mod_eq_of_lt hlt
        have hlt_s : s_lo < s_cuts[i_nxt.val]'i_nxt.isLt := by
          simpa [hmod] using hScuts_lt i.val (i.val + 1) i.isLt hlt (Nat.lt_succ_self _)
        have hhi8 := (hValid_s _ (List.getElem_mem i_nxt.isLt)).2.1
        exact ⟨hlt_s, by linarith, by linarith⟩
      · rw [if_neg hlt]
        have hi_pos : 0 < i.val := by have := i.isLt; omega
        have h0_lt_i : s_cuts[0]'hN_pos < s_lo := hScuts_lt 0 i.val hN_pos i.isLt hi_pos
        have h0_pos := (hValid_s _ (List.getElem_mem hN_pos)).1
        have h0_lt8 := (hValid_s _ (List.getElem_mem hN_pos)).2.1
        exact ⟨by linarith, by linarith, by linarith⟩
    obtain ⟨hlohi, hdiff_lt8, hshi_lt16⟩ := hshi_bounds
    have hdiff_pos : 0 < s_hi - s_lo := sub_pos.mpr hlohi
    have hdiff_ne : s_hi - s_lo ≠ 0 := ne_of_gt hdiff_pos

    let m_lo_bot : ℤ := m_bot i_γ
    let m_hi_bot : ℤ :=
      if i_γ.val + 1 < γs.length then m_bot i_nxt_γ
      else m_bot ⟨0, hγ_pos⟩ + (C_b.length : ℤ)
    let m_lo_top : ℤ := m_top i_γ
    let m_hi_top : ℤ :=
      if i_γ.val + 1 < γs.length then m_top i_nxt_γ
      else m_top ⟨0, hγ_pos⟩ + (C_t.length : ℤ)

    have hSb_lo : sb m_lo_bot = s_lo := (hm_bot_spec i_γ).1
    have hSb_hi : sb m_hi_bot = s_hi := by
      dsimp only [m_hi_bot, s_hi, i_γ]
      simp only [hLen_eq]
      split_ifs with hlt
      · exact (hm_bot_spec i_nxt_γ).1.trans (by congr 1)
      · rw [hSb_per, (hm_bot_spec ⟨0, hγ_pos⟩).1]
    have hSt_lo : st_rev m_lo_top = s_lo := (hm_top_spec i_γ).1
    have hSt_hi : st_rev m_hi_top = s_hi := by
      dsimp only [m_hi_top, s_hi, i_γ]
      simp only [hLen_eq]
      split_ifs with hlt
      · exact (hm_top_spec i_nxt_γ).1.trans (by congr 1)
      · rw [hSt_per, (hm_top_spec ⟨0, hγ_pos⟩).1]

    have hm_bot_lt : m_lo_bot < m_hi_bot := by
      refine hSb_mono.lt_iff_lt.mp ?_; rw [hSb_lo, hSb_hi]; exact hlohi
    have hm_top_lt : m_lo_top < m_hi_top := by
      refine hSt_mono.lt_iff_lt.mp ?_; rw [hSt_lo, hSt_hi]; exact hlohi

    have hLL2 : 2 ≤ γ_L.length := (hArcs_norm i i_γ.isLt).1
    have hLR2 : 2 ≤ γ_R.length := (hArcs_norm ⟨i_nxt_γ.val, by omega⟩ i_nxt_γ.isLt).1
    obtain ⟨hCont_aL, hInj_aL, hSeg_aL, hImg_aL, hInt_aL⟩ := hArcEval_props i_γ
    obtain ⟨hCont_aR, hInj_aR, hSeg_aR, hImg_aR, hInt_aR⟩ := hArcEval_props i_nxt_γ
    obtain ⟨hEnd_aL0, hEnd_aL1⟩ := hArcEval_ends γ_L hLL2
    obtain ⟨hEnd_aR0, hEnd_aR1⟩ := hArcEval_ends γ_R hLR2

    have hγi_pos : 0 < (γs[i.val]'i_γ.isLt).length :=
      Nat.lt_of_lt_of_le (by decide : 0 < 2) hLL2
    have hγi_sub : (γs[i.val]'i_γ.isLt).length - 1 < (γs[i.val]'i_γ.isLt).length :=
      Nat.sub_lt hγi_pos (by decide)
    have hinxt_lt_γ : i_nxt.val < γs.length := by
      rw [← hinxt_val_eq]; exact i_nxt_γ.isLt
    have heq_γR : γs[i_nxt.val]'hinxt_lt_γ = γ_R := by
      dsimp [γ_R]; congr 1; exact hinxt_val_eq.symm
    have hγinxt_pos : 0 < (γs[i_nxt.val]'hinxt_lt_γ).length := by
      rw [heq_γR]; omega
    have hγinxt_sub : (γs[i_nxt.val]'hinxt_lt_γ).length - 1 < (γs[i_nxt.val]'hinxt_lt_γ).length := by
      rw [heq_γR]; omega

    have hγL_0 : γ_L[0]'(by omega) = β_bot s_lo :=
      (hArcs i i_γ.isLt).2.1 hγi_pos
    have hγL_1 : γ_L[γ_L.length - 1]'(by omega) = β_top s_lo :=
      (hArcs i i_γ.isLt).2.2 hγi_sub
    have hγR_0 : γ_R[0]'(by omega) = β_bot s_hi := by
      have hraw := (hArcs i_nxt hinxt_lt_γ).2.1 hγinxt_pos
      simp only [heq_γR] at hraw
      rw [hraw]; dsimp only [s_hi]
      split_ifs with hlt
      · rfl
      · have hinxt0 : i_nxt.val = 0 := by
          dsimp [i_nxt]; rw [show i.val + 1 = s_cuts.length by have := i.isLt; omega, Nat.mod_self]
        simp only [hinxt0]; exact (hβbot_period _).symm
    have hγR_1 : γ_R[γ_R.length - 1]'(by omega) = β_top s_hi := by
      have hraw := (hArcs i_nxt hinxt_lt_γ).2.2 hγinxt_sub
      simp only [heq_γR] at hraw
      rw [hraw]; dsimp only [s_hi]
      split_ifs with hlt
      · rfl
      · have hinxt0 : i_nxt.val = 0 := by
          dsimp [i_nxt]; rw [show i.val + 1 = s_cuts.length by have := i.isLt; omega, Nat.mod_self]
        simp only [hinxt0]; exact (hβtop_period _).symm

    let β_p : ℝ → R3 := fun u =>
      let w : ℝ := u - 8 * (Int.floor (u / 8) : ℝ)
      if w < 2 then arcEval γ_R (w / 2)
      else if w < 4 then β_top (s_hi - ((w - 2) / 2) * (s_hi - s_lo))
      else if w < 6 then arcEval γ_L ((6 - w) / 2)
      else β_bot (s_lo + ((w - 6) / 2) * (s_hi - s_lo))

    have hβ_per : ∀ u : ℝ, β_p (u + 8) = β_p u := by
      intro u
      have hdiv : (u + 8) / 8 = u / 8 + 1 := by ring
      dsimp only [β_p]
      rw [hdiv, Int.floor_add_one]; push_cast
      have hsub : u + 8 - 8 * ((Int.floor (u / 8) : ℝ) + 1) =
          u - 8 * (Int.floor (u / 8) : ℝ) := by ring
      rw [hsub]

    have hβ_Ico : ∀ u : ℝ, 0 ≤ u → u < 8 →
        β_p u =
          if u < 2 then arcEval γ_R (u / 2)
          else if u < 4 then β_top (s_hi - ((u - 2) / 2) * (s_hi - s_lo))
          else if u < 6 then arcEval γ_L ((6 - u) / 2)
          else β_bot (s_lo + ((u - 6) / 2) * (s_hi - s_lo)) := by
      intro u hu0 hu8
      have hfl : Int.floor (u / 8) = 0 := by
        rw [Int.floor_eq_iff]; exact ⟨by linarith, by linarith⟩
      dsimp only [β_p]; rw [hfl]; simp

    have hβ_02 : ∀ u ∈ Set.Icc (0 : ℝ) 2, β_p u = arcEval γ_R (u / 2) := by
      intro u ⟨hu0, hu2⟩
      rcases lt_or_eq_of_le hu2 with hlt | rfl
      · rw [hβ_Ico u hu0 (by linarith), if_pos hlt]
      · rw [hβ_Ico 2 (by norm_num) (by norm_num), if_neg (lt_irrefl _), if_pos (by norm_num)]
        norm_num; rw [hEnd_aR1, hγR_1]

    have hβ_24 : ∀ u ∈ Set.Icc (2 : ℝ) 4,
        β_p u = β_top (s_hi - ((u - 2) / 2) * (s_hi - s_lo)) := by
      intro u ⟨hu2, hu4⟩
      rcases lt_or_eq_of_le hu4 with hlt | rfl
      · rw [hβ_Ico u (by linarith) (by linarith), if_neg (by linarith), if_pos hlt]
      · rw [hβ_Ico 4 (by norm_num) (by norm_num),
          if_neg (by norm_num), if_neg (lt_irrefl _), if_pos (by norm_num)]
        rw [show (6 - (4 : ℝ)) / 2 = 1 by ring,
            show s_hi - (((4 : ℝ) - 2) / 2) * (s_hi - s_lo) = s_lo by ring,
            hEnd_aL1, hγL_1]

    have hβ_46 : ∀ u ∈ Set.Icc (4 : ℝ) 6, β_p u = arcEval γ_L ((6 - u) / 2) := by
      intro u ⟨hu4, hu6⟩
      rcases lt_or_eq_of_le hu6 with hlt | rfl
      · rw [hβ_Ico u (by linarith) (by linarith),
          if_neg (by linarith), if_neg (by linarith), if_pos hlt]
      · rw [hβ_Ico 6 (by norm_num) (by norm_num),
          if_neg (by norm_num), if_neg (by norm_num), if_neg (lt_irrefl _)]
        norm_num; rw [hEnd_aL0, hγL_0]

    have hβ_68 : ∀ u ∈ Set.Icc (6 : ℝ) 8,
        β_p u = β_bot (s_lo + ((u - 6) / 2) * (s_hi - s_lo)) := by
      intro u ⟨hu6, hu8⟩
      rcases lt_or_eq_of_le hu8 with hlt | rfl
      · rw [hβ_Ico u (by linarith) hlt,
          if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
      · have hp : β_p 8 = β_p 0 := by simpa using hβ_per 0
        rw [hp, hβ_02 0 ⟨le_rfl, by norm_num⟩,
            show (0 : ℝ) / 2 = 0 by ring,
            show s_lo + (((8 : ℝ) - 6) / 2) * (s_hi - s_lo) = s_hi by ring,
            hEnd_aR0, hγR_0]

    have hCont_βp : Continuous β_p := by
      refine hPeriodicCont (by norm_num : (0 : ℝ) < 8) hβ_per ?_
      have hC02 : ContinuousOn β_p (Set.Icc 0 2) := by
        have hS02 : ContinuousOn (fun u : ℝ => arcEval γ_R (u / 2)) (Set.Icc 0 2) :=
          hCont_aR.comp (continuous_id.div_const 2).continuousOn
            (fun u ⟨h0, h2⟩ => ⟨by linarith, by linarith⟩)
        exact hS02.congr (fun u hu => hβ_02 u hu)
      have hC24 : ContinuousOn β_p (Set.Icc 2 4) :=
        (hCont_βtop.comp (continuous_const.sub
          (((continuous_id.sub continuous_const).div_const 2).mul continuous_const))).continuousOn.congr
          (fun u hu => hβ_24 u hu)
      have hC46 : ContinuousOn β_p (Set.Icc 4 6) := by
        have hS46 : ContinuousOn (fun u : ℝ => arcEval γ_L ((6 - u) / 2)) (Set.Icc 4 6) :=
          hCont_aL.comp ((continuous_const.sub continuous_id).div_const 2).continuousOn
            (fun u ⟨h4, h6⟩ => ⟨by linarith, by linarith⟩)
        exact hS46.congr (fun u hu => hβ_46 u hu)
      have hC68 : ContinuousOn β_p (Set.Icc 6 8) :=
        (hCont_βbot.comp (continuous_const.add
          (((continuous_id.sub continuous_const).div_const 2).mul continuous_const))).continuousOn.congr
          (fun u hu => hβ_68 u hu)
      have hU1 : Set.Icc (0 : ℝ) 4 = Set.Icc 0 2 ∪ Set.Icc 2 4 := by
        ext u; simp only [Set.mem_Icc, Set.mem_union]
        exact ⟨fun ⟨h0, h4⟩ => (le_total u 2).elim (fun h => Or.inl ⟨h0, h⟩) (fun h => Or.inr ⟨h, h4⟩),
          fun h => h.elim (fun ⟨h0, h2⟩ => ⟨h0, by linarith⟩) (fun ⟨h2, h4⟩ => ⟨by linarith, h4⟩)⟩
      have hU2 : Set.Icc (0 : ℝ) 6 = Set.Icc 0 4 ∪ Set.Icc 4 6 := by
        ext u; simp only [Set.mem_Icc, Set.mem_union]
        exact ⟨fun ⟨h0, h6⟩ => (le_total u 4).elim (fun h => Or.inl ⟨h0, h⟩) (fun h => Or.inr ⟨h, h6⟩),
          fun h => h.elim (fun ⟨h0, h4⟩ => ⟨h0, by linarith⟩) (fun ⟨h4, h6⟩ => ⟨by linarith, h6⟩)⟩
      have hU3 : Set.Icc (0 : ℝ) 8 = Set.Icc 0 6 ∪ Set.Icc 6 8 := by
        ext u; simp only [Set.mem_Icc, Set.mem_union]
        exact ⟨fun ⟨h0, h8⟩ => (le_total u 6).elim (fun h => Or.inl ⟨h0, h⟩) (fun h => Or.inr ⟨h, h8⟩),
          fun h => h.elim (fun ⟨h0, h6⟩ => ⟨h0, by linarith⟩) (fun ⟨h6, h8⟩ => ⟨by linarith, h8⟩)⟩
      rw [hU3]
      refine ContinuousOn.union_of_isClosed ?_ hC68 isClosed_Icc isClosed_Icc
      rw [hU2]
      refine ContinuousOn.union_of_isClosed ?_ hC46 isClosed_Icc isClosed_Icc
      rw [hU1]
      exact ContinuousOn.union_of_isClosed hC02 hC24 isClosed_Icc isClosed_Icc

    have hNoPer8r : ∀ {a b : ℝ}, |a - b| < 8 * r₀ → (∃ k : ℤ, a - b = 8 * r₀ * (k : ℝ)) → a = b := by
      rintro a b hab ⟨k, hk⟩
      have hk_abs : |(k : ℝ)| < 1 := by
        have h1 : |8 * r₀ * (k : ℝ)| < 8 * r₀ * 1 := by rwa [← hk, mul_one]
        rw [abs_mul, abs_of_pos (by linarith : 0 < 8 * r₀)] at h1
        exact lt_of_mul_lt_mul_left h1 (by linarith)
      have hk0 : k = 0 := by
        rcases abs_lt.mp hk_abs with ⟨hlo, hhi⟩
        have hlo' : (-1 : ℤ) < k := by exact_mod_cast hlo
        have hhi' : k < (1 : ℤ) := by exact_mod_cast hhi
        omega
      rw [hk0] at hk; push_cast at hk; linarith

    have hInj_Ico8 : Set.InjOn β_p (Set.Ico (0 : ℝ) 8) := by
      have hCrossArcCol : ∀ {j_a : Fin γs.length} {t s : ℝ},
          t ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc s_lo s_hi →
          ((arcEval (γs[j_a.val]'j_a.isLt) t = β_top s →
              t = 1 ∧ (s = s_lo ∧ j_a = i_γ ∨ s = s_hi ∧ j_a = i_nxt_γ)) ∧
           (arcEval (γs[j_a.val]'j_a.isLt) t = β_bot s →
              t = 0 ∧ (s = s_lo ∧ j_a = i_γ ∨ s = s_hi ∧ j_a = i_nxt_γ))) := by
        intro j_a t s ht hs
        let γ := γs[j_a.val]'j_a.isLt
        have hL2 : 2 ≤ γ.length := (hArcs_norm ⟨j_a.val, by omega⟩ j_a.isLt).1
        have hγja_pos : 0 < (γs[j_a.val]'j_a.isLt).length :=
          Nat.lt_of_lt_of_le (by decide : 0 < 2) hL2
        have hγja_sub : (γs[j_a.val]'j_a.isLt).length - 1 < (γs[j_a.val]'j_a.isLt).length :=
          Nat.sub_lt hγja_pos (by decide)
        obtain ⟨_, hInj_a, _, hImg_a, hInt_a⟩ := hArcEval_props j_a
        obtain ⟨hE0, hE1⟩ := hArcEval_ends γ hL2
        have hja_in : (j_a = i_γ ∨ j_a = i_nxt_γ) →
            (j_a = i_γ ∧ (γ[0]'(by omega) = β_bot s_lo ∧ γ[γ.length - 1]'(by omega) = β_top s_lo)) ∨
            (j_a = i_nxt_γ ∧ (γ[0]'(by omega) = β_bot s_hi ∧ γ[γ.length - 1]'(by omega) = β_top s_hi)) := by
          rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, hγL_0, hγL_1⟩
          · exact Or.inr ⟨rfl, hγR_0, hγR_1⟩
        have hs_match : ∀ {s_j : ℝ}, 0 < s_j → s_j < 8 * r₀ →
            (∃ k : ℤ, s - s_j = 8 * r₀ * (k : ℝ)) → s = s_j ∨ s = s_j + 8 * r₀ := by
          rintro s_j hsj0 hsj8 ⟨k, hk⟩
          have hk01 : k = 0 ∨ k = 1 := by
            have hlo : -8 * r₀ < s - s_j := by linarith [hs.1]
            have hhi : s - s_j < 16 * r₀ := by linarith [hs.2]
            rw [hk] at hlo hhi
            have hk_gt : (-1 : ℝ) < (k : ℝ) :=
              lt_of_mul_lt_mul_left
                (by linarith only [hlo] : (8 * r₀) * (-1 : ℝ) < 8 * r₀ * (k : ℝ))
                (by linarith only [hr₀_pos])
            have hk_lt : (k : ℝ) < 2 :=
              lt_of_mul_lt_mul_left
                (by linarith only [hhi] : 8 * r₀ * (k : ℝ) < (8 * r₀) * 2)
                (by linarith only [hr₀_pos])
            have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
            have h2 : k < (2 : ℤ) := by exact_mod_cast hk_lt
            omega
          rcases hk01 with rfl | rfl
          · exact Or.inl (by push_cast at hk; linarith)
          · exact Or.inr (by push_cast at hk; linarith)
        have hCheckS : (∃ k : ℤ, s - s_cuts[j_a.val]'(by omega) = 8 * r₀ * (k : ℝ)) →
            (s = s_lo ∧ j_a = i_γ) ∨ (s = s_hi ∧ j_a = i_nxt_γ) := by
          intro hPerEq
          have hsj_b := hValid_s _ (List.getElem_mem (show j_a.val < s_cuts.length by omega))
          rcases hs_match hsj_b.1 hsj_b.2.1 hPerEq with hs_eq | hs_eq8
          · by_cases hlt_i : j_a.val < i.val
            · exfalso; have := hScuts_lt j_a.val i.val (by omega) i.isLt hlt_i; linarith [hs.1]
            · by_cases heq_i : j_a.val = i.val
              · have hja_eq : j_a = i_γ := Fin.ext heq_i
                exact Or.inl ⟨by linarith [hs.1, hScuts_lt, heq_i,
                  show s_cuts[j_a.val]'(by omega) = s_lo by simp [s_lo, heq_i]], hja_eq⟩
              · have hgt_i : i.val + 1 ≤ j_a.val := by omega
                have hlt_len : i.val + 1 < s_cuts.length := by have := j_a.isLt; omega
                have hshi_eq : s_hi = s_cuts[i.val + 1]'hlt_len := by
                  dsimp [s_hi, i_nxt]; rw [if_pos hlt_len]; simp [Nat.mod_eq_of_lt hlt_len]
                rcases eq_or_lt_of_le hgt_i with heq1 | hgt1
                · refine Or.inr ⟨by rw [hs_eq, hshi_eq]; simp [heq1], Fin.ext ?_⟩
                  dsimp [i_nxt_γ]; rw [← heq1, Nat.mod_eq_of_lt (by omega)]
                · exfalso
                  have := hScuts_lt (i.val + 1) j_a.val hlt_len (by omega) hgt1
                  linarith [hs.2]
          · by_cases hlt_len : i.val + 1 < s_cuts.length
            · exfalso
              have hshi_lt8 : s_hi < 8 * r₀ := by
                dsimp [s_hi]; rw [if_pos hlt_len]
                exact (hValid_s _ (List.getElem_mem i_nxt.isLt)).2.1
              linarith [hs.2, hsj_b.1]
            · have hshi_eq : s_hi = s_cuts[0]'hN_pos + 8 * r₀ := by
                dsimp [s_hi]; rw [if_neg hlt_len]
              have hinxt0 : i_nxt_γ = ⟨0, hγ_pos⟩ := by
                apply Fin.ext; dsimp [i_nxt_γ]
                rw [show i.val + 1 = γs.length by have := i.isLt; omega, Nat.mod_self]
              by_cases hj0 : j_a.val = 0
              · refine Or.inr ⟨by rw [hs_eq8, hshi_eq]; simp [hj0],
                  (Fin.ext hj0).trans hinxt0.symm⟩
              · exfalso
                have := hScuts_lt 0 j_a.val hN_pos (by omega) (by omega)
                linarith [hs.2]
        refine ⟨fun hEqT => ?_, fun hEqB => ?_⟩
        · have hyT : arcEval γ t ∈ B_top :=
            hEqT ▸ ⟨sqTubePerimPt c_cut p r₀ s,
              ⟨hPerimPt_mem_dom s (by rw [abs_of_pos hc_pos]; exact le_of_lt hc_lt), rfl⟩, rfl⟩
          have ht_end : t = 0 ∨ t = 1 := by
            by_contra hmid
            exact hInt_a t ⟨lt_of_le_of_ne ht.1 (Ne.symm fun h => hmid (Or.inl h)),
              lt_of_le_of_ne ht.2 (fun h => hmid (Or.inr h))⟩ (Or.inr hyT)
          rcases ht_end with rfl | rfl
          · exfalso
            have hyB : arcEval γ 0 ∈ B_bot := by
              rw [hE0]; exact (hArcs_norm ⟨j_a.val, by omega⟩ j_a.isLt).2.2.2.2.2.1 hγja_pos
            exact Set.disjoint_left.mp hDisj_BT hyB hyT
          · refine ⟨rfl, hCheckS ((hβtop_eq_iff _ _).mp ?_)⟩
            rw [← hEqT, hE1]
            exact (hArcs ⟨j_a.val, by omega⟩ j_a.isLt).2.2 hγja_sub
        · have hyB : arcEval γ t ∈ B_bot :=
            hEqB ▸ ⟨sqTubePerimPt (-c_cut) p r₀ s,
              ⟨hPerimPt_mem_dom s (by rw [abs_neg, abs_of_pos hc_pos]; exact le_of_lt hc_lt), rfl⟩, rfl⟩
          have ht_end : t = 0 ∨ t = 1 := by
            by_contra hmid
            exact hInt_a t ⟨lt_of_le_of_ne ht.1 (Ne.symm fun h => hmid (Or.inl h)),
              lt_of_le_of_ne ht.2 (fun h => hmid (Or.inr h))⟩ (Or.inl hyB)
          rcases ht_end with rfl | rfl
          · refine ⟨rfl, hCheckS ((hβbot_eq_iff _ _).mp ?_)⟩
            rw [← hEqB, hE0]
            exact (hArcs ⟨j_a.val, by omega⟩ j_a.isLt).2.1 hγja_pos
          · exfalso
            have hyT : arcEval γ 1 ∈ B_top := by
              rw [hE1]; exact (hArcs_norm ⟨j_a.val, by omega⟩ j_a.isLt).2.2.2.2.2.2.1 hγja_sub
            exact Set.disjoint_left.mp hDisj_BT hyB hyT

      have hSymmInj : ∀ {u₁ u₂ : ℝ},
          u₁ ∈ Set.Ico (0 : ℝ) 8 → u₂ ∈ Set.Ico (0 : ℝ) 8 → u₁ ≤ u₂ → β_p u₁ = β_p u₂ → u₁ = u₂ := by
        have hs_24_mem : ∀ {u : ℝ}, 2 ≤ u → u ≤ 4 →
            s_hi - ((u - 2) / 2) * (s_hi - s_lo) ∈ Set.Icc s_lo s_hi := by
          intro u hu2 hu4
          have h1 : (1 - (u - 2) / 2) * s_hi + ((u - 2) / 2) * s_lo ∈ Set.Icc s_lo s_hi :=
            hConvIcc ⟨le_of_lt hlohi, le_rfl⟩ ⟨le_rfl, le_of_lt hlohi⟩
              ⟨by linarith only [hu2], by linarith only [hu4]⟩
          convert h1 using 1; ring
        have hs_68_mem : ∀ {u : ℝ}, 6 ≤ u → u ≤ 8 →
            s_lo + ((u - 6) / 2) * (s_hi - s_lo) ∈ Set.Icc s_lo s_hi := by
          intro u hu6 hu8
          have h1 : (1 - (u - 6) / 2) * s_lo + ((u - 6) / 2) * s_hi ∈ Set.Icc s_lo s_hi :=
            hConvIcc ⟨le_rfl, le_of_lt hlohi⟩ ⟨le_of_lt hlohi, le_rfl⟩
              ⟨by linarith only [hu6], by linarith only [hu8]⟩
          convert h1 using 1; ring
        intro u₁ u₂ ⟨hu₁0, hu₁8⟩ ⟨hu₂0, hu₂8⟩ hle hEq
        by_cases h1_2 : u₁ < 2
        · rw [hβ_02 u₁ ⟨hu₁0, le_of_lt h1_2⟩] at hEq
          have ht₁ : u₁ / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          by_cases h2_2 : u₂ < 2
          · rw [hβ_02 u₂ ⟨hu₂0, le_of_lt h2_2⟩] at hEq
            have := hInj_aR ht₁ ⟨by linarith, by linarith⟩ hEq; linarith
          · by_cases h2_4 : u₂ < 4
            · rw [hβ_24 u₂ ⟨not_lt.mp h2_2, le_of_lt h2_4⟩] at hEq
              set s₂ := s_hi - ((u₂ - 2) / 2) * (s_hi - s_lo)
              have hs₂ : s₂ ∈ Set.Icc s_lo s_hi := hs_24_mem (not_lt.mp h2_2) (le_of_lt h2_4)
              obtain ⟨ht_eq1, _⟩ := (hCrossArcCol ht₁ hs₂).1 hEq
              linarith
            · by_cases h2_6 : u₂ < 6
              · exfalso
                rw [hβ_46 u₂ ⟨not_lt.mp h2_4, le_of_lt h2_6⟩] at hEq
                have hyR : arcEval γ_R (u₁ / 2) ∈ polyChain3D γ_R :=
                  hImg_aR ▸ Set.mem_image_of_mem _ ht₁
                have hyL : arcEval γ_L ((6 - u₂) / 2) ∈ polyChain3D γ_L :=
                  hImg_aL ▸ Set.mem_image_of_mem _ ⟨by linarith, by linarith⟩
                exact Set.disjoint_left.mp (hDisj_arcs i_nxt_γ i_γ hi_ne_nxt.symm) hyR (hEq ▸ hyL)
              · exfalso
                rw [hβ_68 u₂ ⟨not_lt.mp h2_6, le_of_lt hu₂8⟩] at hEq
                set s₂ := s_lo + ((u₂ - 6) / 2) * (s_hi - s_lo)
                have hs₂ : s₂ ∈ Set.Icc s_lo s_hi := hs_68_mem (not_lt.mp h2_6) (le_of_lt hu₂8)
                obtain ⟨_, hcases⟩ := (hCrossArcCol ht₁ hs₂).2 hEq
                rcases hcases with ⟨_, hja⟩ | ⟨hs_hi, _⟩
                · exact hi_ne_nxt hja.symm
                · have : (u₂ - 6) / 2 = 1 := by
                    have : ((u₂ - 6) / 2) * (s_hi - s_lo) = 1 * (s_hi - s_lo) := by
                      dsimp [s₂] at hs_hi; linarith
                    exact mul_right_cancel₀ hdiff_ne this
                  linarith
        · by_cases h1_4 : u₁ < 4
          · rw [hβ_24 u₁ ⟨not_lt.mp h1_2, le_of_lt h1_4⟩] at hEq
            set s₁ := s_hi - ((u₁ - 2) / 2) * (s_hi - s_lo)
            have hs₁ : s₁ ∈ Set.Icc s_lo s_hi := hs_24_mem (not_lt.mp h1_2) (le_of_lt h1_4)
            by_cases h2_4 : u₂ < 4
            · rw [hβ_24 u₂ ⟨by linarith, le_of_lt h2_4⟩] at hEq
              set s₂ := s_hi - ((u₂ - 2) / 2) * (s_hi - s_lo)
              have hs₂ : s₂ ∈ Set.Icc s_lo s_hi := hs_24_mem (by linarith) (le_of_lt h2_4)
              have hs_eq : s₁ = s₂ := hNoPer8r
                (abs_lt.mpr ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩)
                ((hβtop_eq_iff s₁ s₂).mp hEq)
              have : (u₁ - 2) / 2 = (u₂ - 2) / 2 := by
                refine mul_right_cancel₀ hdiff_ne ?_
                dsimp [s₁, s₂] at hs_eq; linarith
              linarith
            · by_cases h2_6 : u₂ < 6
              · exfalso
                rw [hβ_46 u₂ ⟨not_lt.mp h2_4, le_of_lt h2_6⟩] at hEq
                have ht₂ : (6 - u₂) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
                obtain ⟨ht_eq1, hcases⟩ := (hCrossArcCol ht₂ hs₁).1 hEq.symm
                have hu₂_eq4 : u₂ = 4 := by linarith
                rcases hcases with ⟨hs_lo, _⟩ | ⟨_, hja⟩
                · have : (u₁ - 2) / 2 = 1 := by
                    refine mul_right_cancel₀ hdiff_ne ?_
                    dsimp [s₁] at hs_lo; linarith
                  linarith
                · exact hi_ne_nxt hja
              · exfalso
                rw [hβ_68 u₂ ⟨not_lt.mp h2_6, le_of_lt hu₂8⟩] at hEq
                have hyT : β_top s₁ ∈ B_top :=
                  ⟨sqTubePerimPt c_cut p r₀ s₁,
                    ⟨hPerimPt_mem_dom s₁ (by rw [abs_of_pos hc_pos]; exact le_of_lt hc_lt), rfl⟩, rfl⟩
                set s₂ := s_lo + ((u₂ - 6) / 2) * (s_hi - s_lo)
                have hyB : β_bot s₂ ∈ B_bot :=
                  ⟨sqTubePerimPt (-c_cut) p r₀ s₂,
                    ⟨hPerimPt_mem_dom s₂ (by rw [abs_neg, abs_of_pos hc_pos]; exact le_of_lt hc_lt), rfl⟩, rfl⟩
                exact Set.disjoint_left.mp hDisj_BT (hEq ▸ hyB) hyT
          · by_cases h1_6 : u₁ < 6
            · rw [hβ_46 u₁ ⟨not_lt.mp h1_4, le_of_lt h1_6⟩] at hEq
              have ht₁ : (6 - u₁) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
              by_cases h2_6 : u₂ < 6
              · rw [hβ_46 u₂ ⟨by linarith, le_of_lt h2_6⟩] at hEq
                have := hInj_aL ht₁ ⟨by linarith, by linarith⟩ hEq; linarith
              · exfalso
                rw [hβ_68 u₂ ⟨not_lt.mp h2_6, le_of_lt hu₂8⟩] at hEq
                set s₂ := s_lo + ((u₂ - 6) / 2) * (s_hi - s_lo)
                have hs₂ : s₂ ∈ Set.Icc s_lo s_hi := hs_68_mem (not_lt.mp h2_6) (le_of_lt hu₂8)
                obtain ⟨ht_eq0, _⟩ := (hCrossArcCol ht₁ hs₂).2 hEq
                linarith
            · rw [hβ_68 u₁ ⟨not_lt.mp h1_6, le_of_lt hu₁8⟩,
                  hβ_68 u₂ ⟨by linarith, le_of_lt hu₂8⟩] at hEq
              set s₁ := s_lo + ((u₁ - 6) / 2) * (s_hi - s_lo)
              set s₂ := s_lo + ((u₂ - 6) / 2) * (s_hi - s_lo)
              have hs₁ : s₁ ∈ Set.Icc s_lo s_hi := hs_68_mem (not_lt.mp h1_6) (le_of_lt hu₁8)
              have hs₂ : s₂ ∈ Set.Icc s_lo s_hi := hs_68_mem (by linarith) (le_of_lt hu₂8)
              have hs_eq : s₁ = s₂ := hNoPer8r
                (abs_lt.mpr ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩)
                ((hβbot_eq_iff s₁ s₂).mp hEq)
              have : (u₁ - 6) / 2 = (u₂ - 6) / 2 := by
                refine mul_right_cancel₀ hdiff_ne ?_
                dsimp [s₁, s₂] at hs_eq; linarith
              linarith
      intro u₁ hu₁ u₂ hu₂ hEq
      rcases le_total u₁ u₂ with h12 | h21
      · exact hSymmInj hu₁ hu₂ h12 hEq
      · exact (hSymmInj hu₂ hu₁ h21 hEq.symm).symm

    have hβ_per_int : ∀ (k : ℤ) (u : ℝ), β_p (u + 8 * (k : ℝ)) = β_p u := by
      intro k
      induction k using Int.induction_on with
      | zero => intro u; simp
      | succ k ih =>
        intro u; push_cast
        have ih_u := ih u; push_cast at ih_u
        rw [show u + 8 * ((k : ℝ) + 1) = (u + 8 * (k : ℝ)) + 8 by ring, hβ_per, ih_u]
      | pred k ih =>
        intro u; push_cast
        have h2 : (u + 8 * (-(k : ℝ) - 1)) + 8 = u + 8 * (-(k : ℝ)) := by ring
        calc β_p (u + 8 * (-(k : ℝ) - 1))
            = β_p ((u + 8 * (-(k : ℝ) - 1)) + 8) := (hβ_per _).symm
          _ = β_p (u + 8 * (-(k : ℝ))) := by rw [h2]
          _ = β_p (u + 8 * ((-(k : ℤ) : ℤ) : ℝ)) := by push_cast; rfl
          _ = β_p u := ih u

    have hβ_eq_iff : ∀ u₁ u₂ : ℝ, β_p u₁ = β_p u₂ ↔ ∃ k : ℤ, u₁ - u₂ = 8 * (k : ℝ) := by
      intro u₁ u₂
      constructor
      · intro hEq
        let k₁ : ℤ := Int.floor (u₁ / 8)
        let k₂ : ℤ := Int.floor (u₂ / 8)
        let w₁ : ℝ := u₁ - 8 * (k₁ : ℝ)
        let w₂ : ℝ := u₂ - 8 * (k₂ : ℝ)
        have hw₁ : w₁ ∈ Set.Ico (0 : ℝ) 8 :=
          ⟨by have := Int.floor_le (u₁ / 8); dsimp [w₁, k₁]; linarith,
           by have := Int.lt_floor_add_one (u₁ / 8); dsimp [w₁, k₁]; linarith⟩
        have hw₂ : w₂ ∈ Set.Ico (0 : ℝ) 8 :=
          ⟨by have := Int.floor_le (u₂ / 8); dsimp [w₂, k₂]; linarith,
           by have := Int.lt_floor_add_one (u₂ / 8); dsimp [w₂, k₂]; linarith⟩
        have hp₁ : β_p u₁ = β_p w₁ := by
          rw [show u₁ = w₁ + 8 * (k₁ : ℝ) by dsimp [w₁]; ring, hβ_per_int]
        have hp₂ : β_p u₂ = β_p w₂ := by
          rw [show u₂ = w₂ + 8 * (k₂ : ℝ) by dsimp [w₂]; ring, hβ_per_int]
        have hw_eq : w₁ = w₂ := hInj_Ico8 hw₁ hw₂ (hp₁.symm.trans (hEq.trans hp₂))
        exact ⟨k₁ - k₂, by push_cast; dsimp [w₁, w₂] at hw_eq; linarith⟩
      · rintro ⟨k, hk⟩
        rw [show u₁ = u₂ + 8 * (k : ℝ) by linarith, hβ_per_int]

    have hEx_βp : ∃ f_bp : ℝ → R3,
        (∀ u : ℝ, f_bp (u + 8) = f_bp u) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 2, f_bp u = arcEval γ_R (u / 2)) ∧
        (∀ u ∈ Set.Icc (2 : ℝ) 4, f_bp u = β_top (s_hi - ((u - 2) / 2) * (s_hi - s_lo))) ∧
        (∀ u ∈ Set.Icc (4 : ℝ) 6, f_bp u = arcEval γ_L ((6 - u) / 2)) ∧
        (∀ u ∈ Set.Icc (6 : ℝ) 8, f_bp u = β_bot (s_lo + ((u - 6) / 2) * (s_hi - s_lo))) ∧
        Continuous f_bp ∧
        (∀ u₁ u₂ : ℝ, f_bp u₁ = f_bp u₂ ↔ ∃ k : ℤ, u₁ - u₂ = 8 * (k : ℝ)) :=
      ⟨β_p, hβ_per, hβ_02, hβ_24, hβ_46, hβ_68, hCont_βp, hβ_eq_iff⟩
    clear hβ_eq_iff hβ_per_int hInj_Ico8 hNoPer8r hCont_βp hβ_68 hβ_46 hβ_24 hβ_02 hβ_Ico hβ_per
    clear β_p
    obtain ⟨β_p, hβ_per, hβ_02, hβ_24, hβ_46, hβ_68, hCont_βp, hβ_eq_iff⟩ := hEx_βp

    obtain ⟨hDisk_i, hWalk_i, hInj_geom_i, hMapCyc_i, hBdryConf_i, _⟩ := hStrips i_γ
    let cyc_i := cyc_st i_γ
    let a₁ : ℕ := γ_R.length - 1
    let a₂ : ℕ := (m_hi_top - m_lo_top).toNat
    let a₃ : ℕ := γ_L.length - 1
    let a₄ : ℕ := (m_hi_bot - m_lo_bot).toNat
    have ha₁_pos : 1 ≤ a₁ := by dsimp [a₁]; omega
    have ha₂_pos : 1 ≤ a₂ := by dsimp [a₂]; omega
    have ha₃_pos : 1 ≤ a₃ := by dsimp [a₃]; omega
    have ha₄_pos : 1 ≤ a₄ := by dsimp [a₄]; omega
    have ha₂_int : (a₂ : ℤ) = m_hi_top - m_lo_top := Int.toNat_of_nonneg (by omega)
    have ha₄_int : (a₄ : ℤ) = m_hi_bot - m_lo_bot := Int.toNat_of_nonneg (by omega)

    let B_top_walk : List R3 :=
      (List.range a₂).map (fun r => cycGet C_t.reverse hRev_t (m_hi_top - (r : ℤ)))
    let B_bot_walk : List R3 :=
      (List.range a₄).map (fun r => cycGet C_b hPos_b (m_lo_bot + (r : ℤ)))
    have hMapCyc_eq : cyc_i.map (pos_st i_γ) =
        γ_R.dropLast ++ B_top_walk ++ γ_L.reverse.dropLast ++ B_bot_walk := hMapCyc_i

    have hFlatEqMap : ∀ (L : List ℕ),
        L.flatMap (fun a : ℕ => [(a : ℤ)]) = L.map (fun a : ℕ => (a : ℤ)) := by
      intro L
      induction L with
      | nil => rfl
      | cons hd tl ih => exact congrArg (List.cons (hd : ℤ)) ih
    have hBtop_eq : B_top_walk =
        (List.range a₂).map (fun r : ℕ => cycGet C_t.reverse hRev_t (m_hi_top - (r : ℤ))) := by
      dsimp [B_top_walk]; rw [hFlatEqMap, List.map_map]; rfl
    have hBbot_eq : B_bot_walk =
        (List.range a₄).map (fun r : ℕ => cycGet C_b hPos_b (m_lo_bot + (r : ℤ))) := by
      dsimp [B_bot_walk]; rw [hFlatEqMap, List.map_map]; rfl

    have hCyc_len : cyc_i.length = a₁ + a₂ + a₃ + a₄ := by
      have hlen := congrArg List.length hMapCyc_eq
      rw [hBtop_eq, hBbot_eq] at hlen
      simp only [List.length_map, List.length_append, List.length_dropLast,
        List.length_reverse, List.length_range] at hlen
      exact hlen

    let u_v : Fin (cyc_i.length + 1) → ℝ := fun k =>
      if k.val ≤ a₁ then
        2 * (k.val : ℝ) / (a₁ : ℝ)
      else if k.val ≤ a₁ + a₂ then
        let r : ℕ := k.val - a₁
        2 + 2 * (s_hi - st_rev (m_hi_top - (r : ℤ))) / (s_hi - s_lo)
      else if k.val ≤ a₁ + a₂ + a₃ then
        let r : ℕ := k.val - (a₁ + a₂)
        4 + 2 * (r : ℝ) / (a₃ : ℝ)
      else
        let r : ℕ := k.val - (a₁ + a₂ + a₃)
        6 + 2 * (sb (m_lo_bot + (r : ℤ)) - s_lo) / (s_hi - s_lo)

    have hu_v_b1 : ∀ k : Fin (cyc_i.length + 1), k.val ≤ a₁ →
        u_v k = 2 * (k.val : ℝ) / (a₁ : ℝ) := fun k hk => if_pos hk
    have hu_v_b2 : ∀ k : Fin (cyc_i.length + 1), a₁ ≤ k.val → k.val ≤ a₁ + a₂ →
        u_v k = 2 + 2 * (s_hi - st_rev (m_hi_top - ((k.val - a₁ : ℕ) : ℤ))) / (s_hi - s_lo) := by
      intro k hk1 hk2
      dsimp only [u_v]
      by_cases heq : k.val ≤ a₁
      · have hk_eq : k.val = a₁ := le_antisymm heq hk1
        rw [if_pos heq]; simp only [hk_eq, Nat.sub_self, Nat.cast_zero, sub_zero, hSt_hi, sub_self]
        have ha1_ne : (a₁ : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast ha₁_pos)
        field_simp [ha1_ne]; ring
      · rw [if_neg heq, if_pos hk2]
    have hu_v_b3 : ∀ k : Fin (cyc_i.length + 1), a₁ + a₂ ≤ k.val → k.val ≤ a₁ + a₂ + a₃ →
        u_v k = 4 + 2 * ((k.val - (a₁ + a₂) : ℕ) : ℝ) / (a₃ : ℝ) := by
      intro k hk2 hk3
      dsimp only [u_v]
      rw [if_neg (by omega)]
      by_cases heq : k.val ≤ a₁ + a₂
      · have hk_eq : k.val = a₁ + a₂ := le_antisymm heq hk2
        rw [if_pos heq]
        have hsub1 : k.val - a₁ = a₂ := by omega
        have hsub0 : k.val - (a₁ + a₂) = 0 := by omega
        have hm_eq : m_hi_top - (a₂ : ℤ) = m_lo_top := by omega
        simp only [hsub1, hsub0, hm_eq, hSt_lo, Nat.cast_zero]
        field_simp [hdiff_ne]; ring
      · rw [if_neg heq, if_pos hk3]
    have hu_v_b4 : ∀ k : Fin (cyc_i.length + 1), a₁ + a₂ + a₃ ≤ k.val →
        u_v k = 6 + 2 * (sb (m_lo_bot + ((k.val - (a₁ + a₂ + a₃) : ℕ) : ℤ)) - s_lo) / (s_hi - s_lo) := by
      intro k hk3
      dsimp only [u_v]
      rw [if_neg (by omega), if_neg (by omega)]
      by_cases heq : k.val ≤ a₁ + a₂ + a₃
      · have hk_eq : k.val = a₁ + a₂ + a₃ := le_antisymm heq hk3
        rw [if_pos heq]
        have hsub : k.val - (a₁ + a₂) = a₃ := by omega
        have hsub0 : k.val - (a₁ + a₂ + a₃) = 0 := by omega
        have ha3_ne : (a₃ : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast ha₃_pos)
        simp only [hsub, hsub0, Nat.cast_zero, add_zero, hSb_lo, sub_self]
        field_simp [ha3_ne]; ring
      · rw [if_neg heq]

    have hu_v0 : u_v ⟨0, Nat.zero_lt_succ _⟩ = 0 := by
      rw [hu_v_b1 _ (Nat.zero_le _)]; simp
    have hu_vM : u_v ⟨cyc_i.length, Nat.lt_succ_self _⟩ = 8 := by
      rw [hu_v_b4 _ (by dsimp only; omega)]
      have hsub : cyc_i.length - (a₁ + a₂ + a₃) = a₄ := by omega
      have hm_eq : m_lo_bot + (a₄ : ℤ) = m_hi_bot := by omega
      simp only [hsub, hm_eq, hSb_hi]
      field_simp [hdiff_ne]; ring

    have hu_v_step : ∀ m : ℕ, (hm : m + 1 < cyc_i.length + 1) →
        u_v ⟨m, by omega⟩ < u_v ⟨m + 1, hm⟩ := by
      intro m hm
      have hm_lt : m < a₁ + a₂ + a₃ + a₄ := by omega
      by_cases h1 : m < a₁
      · rw [hu_v_b1 _ (by dsimp only; omega), hu_v_b1 _ (by dsimp only; omega)]
        have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by exact_mod_cast ha₁_pos
        exact div_lt_div_of_pos_right (by push_cast; linarith) ha1_pos
      · by_cases h2 : m < a₁ + a₂
        · rw [hu_v_b2 _ (by dsimp only; omega) (by dsimp only; omega),
              hu_v_b2 _ (by dsimp only; omega) (by dsimp only; omega)]
          have hsub : m + 1 - a₁ = (m - a₁) + 1 := by omega
          have hst : st_rev (m_hi_top - (((m - a₁) + 1 : ℕ) : ℤ)) <
              st_rev (m_hi_top - ((m - a₁ : ℕ) : ℤ)) :=
            hSt_mono (by omega)
          rw [hsub]
          have hnum : 2 * (s_hi - st_rev (m_hi_top - ((m - a₁ : ℕ) : ℤ))) <
              2 * (s_hi - st_rev (m_hi_top - (((m - a₁) + 1 : ℕ) : ℤ))) := by linarith
          linarith [div_lt_div_of_pos_right hnum hdiff_pos]
        · by_cases h3 : m < a₁ + a₂ + a₃
          · rw [hu_v_b3 _ (by dsimp only; omega) (by dsimp only; omega),
                hu_v_b3 _ (by dsimp only; omega) (by dsimp only; omega)]
            have hsub : m + 1 - (a₁ + a₂) = (m - (a₁ + a₂)) + 1 := by omega
            have ha3_pos : (0 : ℝ) < (a₃ : ℝ) := by exact_mod_cast ha₃_pos
            rw [hsub]
            linarith [div_lt_div_of_pos_right
              (show 2 * ((m - (a₁ + a₂) : ℕ) : ℝ) < 2 * (((m - (a₁ + a₂)) + 1 : ℕ) : ℝ) by push_cast; linarith)
              ha3_pos]
          · rw [hu_v_b4 _ (by dsimp only; omega), hu_v_b4 _ (by dsimp only; omega)]
            have hsub : m + 1 - (a₁ + a₂ + a₃) = (m - (a₁ + a₂ + a₃)) + 1 := by omega
            have hsb : sb (m_lo_bot + ((m - (a₁ + a₂ + a₃) : ℕ) : ℤ)) <
                sb (m_lo_bot + (((m - (a₁ + a₂ + a₃)) + 1 : ℕ) : ℤ)) :=
              hSb_mono (by omega)
            rw [hsub]
            have hnum : 2 * (sb (m_lo_bot + ((m - (a₁ + a₂ + a₃) : ℕ) : ℤ)) - s_lo) <
                2 * (sb (m_lo_bot + (((m - (a₁ + a₂ + a₃)) + 1 : ℕ) : ℤ)) - s_lo) := by linarith
            linarith [div_lt_div_of_pos_right hnum hdiff_pos]

    have hMono_uv : StrictMono u_v := by
      have hNat : ∀ a d : ℕ, (hd : a + d < cyc_i.length + 1) → 0 < d →
          u_v ⟨a, by omega⟩ < u_v ⟨a + d, hd⟩ := by
        intro a d
        induction d with
        | zero => intro _ h; omega
        | succ d ih =>
          intro hd _
          by_cases hd0 : d = 0
          · subst hd0; simpa using hu_v_step a hd
          · exact lt_trans (ih (by omega) (by omega))
              (by simpa [Nat.add_assoc] using hu_v_step (a + d) (by omega))
      intro j₁ j₂ hlt
      have hd : j₁.val + (j₂.val - j₁.val) = j₂.val := by have : j₁.val < j₂.val := hlt; omega
      have h := hNat j₁.val (j₂.val - j₁.val) (by rw [hd]; exact j₂.isLt)
        (by have : j₁.val < j₂.val := hlt; omega)
      convert h using 2; exact Fin.ext hd.symm

    have hPosCyc_get : ∀ (k : ℕ) (hk : k < cyc_i.length),
        pos_st i_γ (cyc_i[k]'hk) =
          if hk1 : k < a₁ then γ_R[k]'(by dsimp [a₁] at hk1; omega)
          else if hk2 : k < a₁ + a₂ then
            cycGet C_t.reverse hRev_t (m_hi_top - ((k - a₁ : ℕ) : ℤ))
          else if hk3 : k < a₁ + a₂ + a₃ then
            γ_L[a₃ - (k - (a₁ + a₂))]'(by dsimp [a₃] at hk3 ⊢; omega)
          else
            cycGet C_b hPos_b (m_lo_bot + ((k - (a₁ + a₂ + a₃) : ℕ) : ℤ)) := by
      intro k hk
      have hget : pos_st i_γ (cyc_i[k]'hk) = (cyc_i.map (pos_st i_γ))[k]'(by simp [hk]) :=
        (List.getElem_map _).symm
      rw [hget]
      simp only [hMapCyc_eq]
      have hL1 : γ_R.dropLast.length = a₁ := List.length_dropLast
      have hL2 : (γ_R.dropLast ++ B_top_walk).length = a₁ + a₂ := by
        rw [List.length_append, hL1, hBtop_eq]; simp
      have hL3 : (γ_R.dropLast ++ B_top_walk ++ γ_L.reverse.dropLast).length = a₁ + a₂ + a₃ := by
        rw [List.length_append, hL2, List.length_dropLast, List.length_reverse]
      split_ifs with hk1 hk2 hk3
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_left (by omega), List.getElem_dropLast (by omega)]
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_right (by omega)]
        simp only [hBtop_eq, hL1, List.getElem_map, List.getElem_range]
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
            List.getElem_dropLast (by simp [hL2]; dsimp [a₃] at hk3; omega),
            List.getElem_reverse]
        have hidx : γ_L.length - 1 - (k - (γ_R.dropLast ++ B_top_walk).length) =
            a₃ - (k - (a₁ + a₂)) := by rw [hL2]
        simp only [List.length_reverse, hidx]
      · rw [List.getElem_append_right (by omega)]
        simp only [hBbot_eq, hL3, List.getElem_map, List.getElem_range]

    have hEdgeCal_uv : ∀ k : Fin cyc_i.length,
        let a := pos_st i_γ (cyc_i[k.val]'k.isLt)
        let b := pos_st i_γ (cyc_i[(k.val + 1) % cyc_i.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
        β_p (u_v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) = a ∧
        β_p '' Set.Icc (u_v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
          (u_v ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) = segment ℝ a b := by
      intro k a b
      have hk_len : k.val < a₁ + a₂ + a₃ + a₄ := hCyc_len ▸ k.isLt
      have hNext_b : b =
          if hk1 : k.val + 1 < a₁ then γ_R[k.val + 1]'(by dsimp [a₁] at hk1; omega)
          else if hk2 : k.val + 1 < a₁ + a₂ then
            cycGet C_t.reverse hRev_t (m_hi_top - ((k.val + 1 - a₁ : ℕ) : ℤ))
          else if hk3 : k.val + 1 < a₁ + a₂ + a₃ then
            γ_L[a₃ - (k.val + 1 - (a₁ + a₂))]'(by dsimp [a₃] at hk3 ⊢; omega)
          else if hk4 : k.val + 1 < a₁ + a₂ + a₃ + a₄ then
            cycGet C_b hPos_b (m_lo_bot + ((k.val + 1 - (a₁ + a₂ + a₃) : ℕ) : ℤ))
          else γ_R[0]'(by omega) := by
        dsimp [b]
        by_cases hlast : k.val + 1 < cyc_i.length
        · have hmod : (k.val + 1) % cyc_i.length = k.val + 1 := Nat.mod_eq_of_lt hlast
          have hpos_eq : pos_st i_γ (cyc_i[(k.val + 1) % cyc_i.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
              pos_st i_γ (cyc_i[k.val + 1]'hlast) := by simp only [hmod]
          rw [hpos_eq, hPosCyc_get (k.val + 1) hlast]
          have h4_true : k.val + 1 < a₁ + a₂ + a₃ + a₄ := hCyc_len ▸ hlast
          split_ifs with h1 h2 h3
          · rfl
          · rfl
          · rfl
          · rfl
        · have heqL : k.val + 1 = cyc_i.length := by have := k.isLt; omega
          have hmod0 : (k.val + 1) % cyc_i.length = 0 := by rw [heqL, Nat.mod_self]
          have hpos_eq : pos_st i_γ (cyc_i[(k.val + 1) % cyc_i.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
              pos_st i_γ (cyc_i[0]'(Nat.zero_lt_of_lt k.isLt)) := by simp only [hmod0]
          rw [hpos_eq, hPosCyc_get 0 (Nat.zero_lt_of_lt k.isLt), dif_pos (show 0 < a₁ by omega)]
          rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have ha_eq := hPosCyc_get k.val k.isLt
      change β_p (u_v ⟨k.val, _⟩) = a ∧ _
      by_cases hk1 : k.val < a₁
      · have ha' : a = γ_R[k.val]'(by dsimp [a₁] at hk1; omega) := by
          dsimp [a]; rw [ha_eq, dif_pos hk1]
        have hb' : b = γ_R[k.val + 1]'(by dsimp [a₁] at hk1; omega) := by
          rw [hNext_b]
          by_cases hk1' : k.val + 1 < a₁
          · rw [dif_pos hk1']
          · have heq1 : k.val + 1 = a₁ := by omega
            rw [dif_neg hk1', dif_pos (by omega)]
            simp only [heq1, Nat.sub_self, Nat.cast_zero, sub_zero]
            have htop_hi : cycGet C_t.reverse hRev_t m_hi_top = γ_R[a₁]'(by dsimp [a₁]; omega) := by
              rw [← (hSt_cal m_hi_top).1, hSt_hi, ← hγR_1]
            exact htop_hi
        have hu0 : u_v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = 2 * (k.val : ℝ) / (a₁ : ℝ) :=
          hu_v_b1 _ (by dsimp only; omega)
        have hu1 : u_v ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ = 2 * ((k.val + 1 : ℕ) : ℝ) / (a₁ : ℝ) :=
          hu_v_b1 _ (by dsimp only; omega)
        have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by exact_mod_cast ha₁_pos
        have ha1_ne : (a₁ : ℝ) ≠ 0 := ne_of_gt ha1_pos
        rw [hu0, hu1, ha', hb']
        have hSubIcc : Set.Icc (2 * (k.val : ℝ) / (a₁ : ℝ)) (2 * ((k.val + 1 : ℕ) : ℝ) / (a₁ : ℝ)) ⊆
            Set.Icc (0 : ℝ) 2 := by
          intro u ⟨h0, h1⟩
          refine ⟨le_trans (by positivity) h0, le_trans h1 ?_⟩
          rw [div_le_iff₀ ha1_pos]; have : (k.val + 1 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast hk1
          push_cast; linarith
        refine ⟨?_, ?_⟩
        · rw [hβ_02 _ (hSubIcc ⟨le_rfl, div_le_div_of_nonneg_right (by push_cast; linarith) (le_of_lt ha1_pos)⟩)]
          have harg : (2 * (k.val : ℝ) / (a₁ : ℝ)) / 2 = ((k.val : ℝ) + 0) / (a₁ : ℝ) := by ring
          rw [harg, hArcEval_seg γ_R hLR2 ⟨k.val, hk1⟩ 0 ⟨le_rfl, zero_le_one⟩]; simp
        · rw [← hSeg_aR ⟨k.val, hk1⟩]
          apply Set.Subset.antisymm
          · rintro _ ⟨u, hu, rfl⟩
            rw [hβ_02 u (hSubIcc hu)]
            dsimp only [a₁, γ_R] at hu ⊢
            rw [mul_div_assoc, mul_div_assoc] at hu
            exact ⟨u / 2, ⟨by linarith only [hu.1], by linarith only [hu.2]⟩, rfl⟩
          · rintro _ ⟨t, ht, rfl⟩
            have hu_mem : 2 * t ∈ Set.Icc (2 * (k.val : ℝ) / (a₁ : ℝ)) (2 * ((k.val + 1 : ℕ) : ℝ) / (a₁ : ℝ)) := by
              dsimp only [a₁, γ_R] at ht ⊢
              rw [mul_div_assoc, mul_div_assoc]
              exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
            refine ⟨2 * t, hu_mem, ?_⟩
            rw [hβ_02 (2 * t) (hSubIcc hu_mem), mul_div_cancel_left₀ _ two_ne_zero]
      · by_cases hk2 : k.val < a₁ + a₂
        · let r : ℕ := k.val - a₁
          have ha' : a = cycGet C_t.reverse hRev_t (m_hi_top - (r : ℤ)) := by
            dsimp [a, r]; rw [ha_eq, dif_neg hk1, dif_pos hk2]
          have hb' : b = cycGet C_t.reverse hRev_t (m_hi_top - (r : ℤ) - 1) := by
            rw [hNext_b, dif_neg (by omega)]
            by_cases hk2' : k.val + 1 < a₁ + a₂
            · rw [dif_pos hk2']
              have hsub : k.val + 1 - a₁ = r + 1 := by dsimp [r]; omega
              rw [hsub]; push_cast; ring_nf
            · have heq2 : k.val + 1 = a₁ + a₂ := by omega
              rw [dif_neg hk2', dif_pos (by omega)]
              have hsub0 : k.val + 1 - (a₁ + a₂) = 0 := by omega
              have hm_eq : m_hi_top - (r : ℤ) - 1 = m_lo_top := by dsimp [r]; omega
              simp only [hsub0, Nat.sub_zero, hm_eq]
              exact (hm_top_spec i_γ).2 hγi_sub
          let s_a : ℝ := st_rev (m_hi_top - (r : ℤ))
          let s_b : ℝ := st_rev (m_hi_top - (r : ℤ) - 1)
          have hsa_le_hi : s_a ≤ s_hi := by
            rw [← hSt_hi]; exact hSt_mono.monotone (by omega)
          have hlo_le_sb : s_lo ≤ s_b := by
            rw [← hSt_lo]; exact hSt_mono.monotone (by dsimp [r]; omega)
          have hsb_lt_sa : s_b < s_a := hSt_mono (by omega)
          have hu0 : u_v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = 2 + 2 * (s_hi - s_a) / (s_hi - s_lo) :=
            hu_v_b2 _ (by dsimp only; omega) (by dsimp only; omega)
          have hu1 : u_v ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ = 2 + 2 * (s_hi - s_b) / (s_hi - s_lo) := by
            rw [hu_v_b2 _ (by dsimp only; omega) (by dsimp only; omega)]
            have hsub : k.val + 1 - a₁ = r + 1 := by dsimp [r]; omega
            rw [hsub]; dsimp [s_b]; push_cast; ring_nf
          have hSub24 : Set.Icc (2 + 2 * (s_hi - s_a) / (s_hi - s_lo))
              (2 + 2 * (s_hi - s_b) / (s_hi - s_lo)) ⊆ Set.Icc (2 : ℝ) 4 := by
            intro u ⟨h0, h1⟩
            have hdiv0 : 0 ≤ 2 * (s_hi - s_a) / (s_hi - s_lo) :=
              div_nonneg (by linarith) (le_of_lt hdiff_pos)
            have hdiv2 : 2 * (s_hi - s_b) / (s_hi - s_lo) ≤ 2 := by
              rw [div_le_iff₀ hdiff_pos]; linarith
            exact ⟨by linarith, by linarith⟩
          rw [hu0, hu1, ha', hb']
          refine ⟨?_, ?_⟩
          · rw [hβ_24 _ (hSub24 ⟨le_rfl, add_le_add_right (div_le_div_of_nonneg_right (by linarith) (le_of_lt hdiff_pos)) 2⟩)]
            have harg : s_hi - (((2 + 2 * (s_hi - s_a) / (s_hi - s_lo)) - 2) / 2) * (s_hi - s_lo) = s_a := by
              field_simp [hdiff_ne]; ring
            rw [harg]; exact (hSt_cal (m_hi_top - (r : ℤ))).1
          · have hCalSeg := (hSt_cal (m_hi_top - (r : ℤ) - 1)).2
            rw [show m_hi_top - (r : ℤ) - 1 + 1 = m_hi_top - (r : ℤ) by ring,
                segment_symm ℝ] at hCalSeg
            rw [← hCalSeg]
            apply Set.Subset.antisymm
            · rintro _ ⟨u, hu, rfl⟩
              rw [hβ_24 u (hSub24 hu)]
              refine ⟨s_hi - ((u - 2) / 2) * (s_hi - s_lo), ⟨?_, ?_⟩, rfl⟩
              · have := (le_div_iff₀ hdiff_pos).mp (show u - 2 ≤ 2 * (s_hi - s_b) / (s_hi - s_lo) by linarith [hu.2])
                linarith
              · have := (div_le_iff₀ hdiff_pos).mp (show 2 * (s_hi - s_a) / (s_hi - s_lo) ≤ u - 2 by linarith [hu.1])
                linarith
            · rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
              let u : ℝ := 2 + 2 * (s_hi - s) / (s_hi - s_lo)
              have hu_mem : u ∈ Set.Icc (2 + 2 * (s_hi - s_a) / (s_hi - s_lo))
                  (2 + 2 * (s_hi - s_b) / (s_hi - s_lo)) :=
                ⟨add_le_add_right (div_le_div_of_nonneg_right (by linarith) (le_of_lt hdiff_pos)) 2,
                 add_le_add_right (div_le_div_of_nonneg_right (by linarith) (le_of_lt hdiff_pos)) 2⟩
              refine ⟨u, hu_mem, ?_⟩
              rw [hβ_24 u (hSub24 hu_mem)]
              congr 1; dsimp [u]; field_simp [hdiff_ne]; ring
        · by_cases hk3 : k.val < a₁ + a₂ + a₃
          · let r : ℕ := k.val - (a₁ + a₂)
            have hr_lt : r < a₃ := by dsimp [r]; omega
            let r' : ℕ := a₃ - 1 - r
            have hr'_lt : r' < a₃ := by dsimp [r']; omega
            have ha' : a = γ_L[r' + 1]'(by dsimp [a₃] at hr'_lt; omega) := by
              dsimp [a, r, r']; rw [ha_eq, dif_neg hk1, dif_neg hk2, dif_pos hk3]
              congr 1; omega
            have hb' : b = γ_L[r']'(by dsimp [a₃] at hr'_lt; omega) := by
              rw [hNext_b, dif_neg (by omega), dif_neg (by omega)]
              by_cases hk3' : k.val + 1 < a₁ + a₂ + a₃
              · rw [dif_pos hk3']; congr 1; dsimp [r, r']; omega
              · have heq3 : k.val + 1 = a₁ + a₂ + a₃ := by omega
                rw [dif_neg hk3', dif_pos (by omega)]
                have hsub0 : k.val + 1 - (a₁ + a₂ + a₃) = 0 := by omega
                have hr'0 : r' = 0 := by dsimp [r', r]; omega
                simp only [hsub0, Nat.cast_zero, add_zero, hr'0]
                exact ((hm_bot_spec i_γ).2 hγi_pos).symm
            have ha3_pos : (0 : ℝ) < (a₃ : ℝ) := by exact_mod_cast ha₃_pos
            have ha3_ne : (a₃ : ℝ) ≠ 0 := ne_of_gt ha3_pos
            have hu0 : u_v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = 4 + 2 * (r : ℝ) / (a₃ : ℝ) :=
              hu_v_b3 _ (by dsimp only; omega) (by dsimp only; omega)
            have hu1 : u_v ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ = 4 + 2 * ((r + 1 : ℕ) : ℝ) / (a₃ : ℝ) := by
              rw [hu_v_b3 _ (by dsimp only; omega) (by dsimp only; omega)]
              have hsub : k.val + 1 - (a₁ + a₂) = r + 1 := by dsimp [r]; omega
              rw [hsub]
            have hSub46 : Set.Icc (4 + 2 * (r : ℝ) / (a₃ : ℝ)) (4 + 2 * ((r + 1 : ℕ) : ℝ) / (a₃ : ℝ)) ⊆
                Set.Icc (4 : ℝ) 6 := by
              intro u ⟨h0, h1⟩
              have hdiv0 : 0 ≤ 2 * (r : ℝ) / (a₃ : ℝ) := by positivity
              have hdiv2 : 2 * ((r + 1 : ℕ) : ℝ) / (a₃ : ℝ) ≤ 2 := by
                rw [div_le_iff₀ ha3_pos]
                have : ((r + 1 : ℕ) : ℝ) ≤ (a₃ : ℝ) := by exact_mod_cast hr_lt
                linarith
              exact ⟨by linarith, by linarith⟩
            have hr_sum : (r : ℝ) + (r' : ℝ) + 1 = (a₃ : ℝ) := by
              have : r + r' + 1 = a₃ := by dsimp [r']; omega
              exact_mod_cast this
            rw [hu0, hu1, ha', hb']
            refine ⟨?_, ?_⟩
            · rw [hβ_46 _ (hSub46 ⟨le_rfl, add_le_add_right (div_le_div_of_nonneg_right (by push_cast; linarith) (le_of_lt ha3_pos)) 4⟩)]
              have harg : (6 - (4 + 2 * (r : ℝ) / (a₃ : ℝ))) / 2 = ((r' : ℝ) + 1) / (a₃ : ℝ) := by
                field_simp [ha3_ne]; rw [← hr_sum]; ring
              rw [harg, hArcEval_seg γ_L hLL2 ⟨r', hr'_lt⟩ 1 ⟨zero_le_one, le_rfl⟩]; simp
            · rw [segment_symm ℝ, ← hSeg_aL ⟨r', hr'_lt⟩]
              apply Set.Subset.antisymm
              · rintro _ ⟨u, hu, rfl⟩
                rw [hβ_46 u (hSub46 hu)]
                refine ⟨(6 - u) / 2, ⟨?_, ?_⟩, rfl⟩
                · have h1 := (le_div_iff₀ ha3_pos).mp
                    (show u - 4 ≤ (2 * ((r + 1 : ℕ) : ℝ)) / (a₃ : ℝ) by linarith [hu.2])
                  change (r' : ℝ) / (a₃ : ℝ) ≤ (6 - u) / 2
                  rw [div_le_iff₀ ha3_pos]; push_cast at h1; linarith
                · have h0 := (div_le_iff₀ ha3_pos).mp
                    (show (2 * (r : ℝ)) / (a₃ : ℝ) ≤ u - 4 by linarith [hu.1])
                  change (6 - u) / 2 ≤ ((r' + 1 : ℕ) : ℝ) / (a₃ : ℝ)
                  rw [le_div_iff₀ ha3_pos]; push_cast; linarith
              · rintro _ ⟨t, ht, rfl⟩
                let u : ℝ := 6 - 2 * t
                have hu_mem : u ∈ Set.Icc (4 + 2 * (r : ℝ) / (a₃ : ℝ))
                    (4 + 2 * ((r + 1 : ℕ) : ℝ) / (a₃ : ℝ)) := by
                  have ht_lo : (r' : ℝ) / (a₃ : ℝ) ≤ t := ht.1
                  have ht_hi : t ≤ ((r' + 1 : ℕ) : ℝ) / (a₃ : ℝ) := ht.2
                  have ht0 := (div_le_iff₀ ha3_pos).mp ht_lo
                  have ht1 := (le_div_iff₀ ha3_pos).mp ht_hi
                  push_cast at ht1
                  refine ⟨?_, ?_⟩
                  · have : 2 * (r : ℝ) / (a₃ : ℝ) ≤ 2 - 2 * t := by
                      rw [div_le_iff₀ ha3_pos]; linarith
                    dsimp [u]; linarith
                  · have : 2 - 2 * t ≤ 2 * ((r + 1 : ℕ) : ℝ) / (a₃ : ℝ) := by
                      rw [le_div_iff₀ ha3_pos]; push_cast; linarith
                    dsimp [u]; linarith
                refine ⟨u, hu_mem, ?_⟩
                rw [hβ_46 u (hSub46 hu_mem)]
                congr 1; dsimp [u]; ring
          · let r : ℕ := k.val - (a₁ + a₂ + a₃)
            have ha' : a = cycGet C_b hPos_b (m_lo_bot + (r : ℤ)) := by
              dsimp [a, r]; rw [ha_eq, dif_neg hk1, dif_neg hk2, dif_neg hk3]
            have hb' : b = cycGet C_b hPos_b (m_lo_bot + (r : ℤ) + 1) := by
              rw [hNext_b, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
              by_cases hk4' : k.val + 1 < a₁ + a₂ + a₃ + a₄
              · rw [dif_pos hk4']
                have hsub : k.val + 1 - (a₁ + a₂ + a₃) = r + 1 := by dsimp [r]; omega
                rw [hsub]; push_cast; ring_nf
              · rw [dif_neg hk4']
                have hm_eq : m_lo_bot + (r : ℤ) + 1 = m_hi_bot := by dsimp [r]; omega
                rw [hm_eq, ← (hSb_cal m_hi_bot).1, hSb_hi, hγR_0]
            let s_a : ℝ := sb (m_lo_bot + (r : ℤ))
            let s_b : ℝ := sb (m_lo_bot + (r : ℤ) + 1)
            have hlo_le_sa : s_lo ≤ s_a := by
              rw [← hSb_lo]; exact hSb_mono.monotone (by omega)
            have hsb_le_hi : s_b ≤ s_hi := by
              rw [← hSb_hi]; exact hSb_mono.monotone (by dsimp [r]; omega)
            have hsa_lt_sb : s_a < s_b := hSb_mono (by omega)
            have hu0 : u_v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = 6 + 2 * (s_a - s_lo) / (s_hi - s_lo) :=
              hu_v_b4 _ (by dsimp only; omega)
            have hu1 : u_v ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ = 6 + 2 * (s_b - s_lo) / (s_hi - s_lo) := by
              rw [hu_v_b4 _ (by dsimp only; omega)]
              have hsub : k.val + 1 - (a₁ + a₂ + a₃) = r + 1 := by dsimp [r]; omega
              rw [hsub]; dsimp [s_b]; push_cast; ring_nf
            have hSub68 : Set.Icc (6 + 2 * (s_a - s_lo) / (s_hi - s_lo))
                (6 + 2 * (s_b - s_lo) / (s_hi - s_lo)) ⊆ Set.Icc (6 : ℝ) 8 := by
              intro u ⟨h0, h1⟩
              have hdiv0 : 0 ≤ 2 * (s_a - s_lo) / (s_hi - s_lo) :=
                div_nonneg (by linarith) (le_of_lt hdiff_pos)
              have hdiv2 : 2 * (s_b - s_lo) / (s_hi - s_lo) ≤ 2 := by
                rw [div_le_iff₀ hdiff_pos]; linarith
              exact ⟨by linarith, by linarith⟩
            rw [hu0, hu1, ha', hb']
            refine ⟨?_, ?_⟩
            · rw [hβ_68 _ (hSub68 ⟨le_rfl, add_le_add_right (div_le_div_of_nonneg_right (by linarith) (le_of_lt hdiff_pos)) 6⟩)]
              have harg : s_lo + (((6 + 2 * (s_a - s_lo) / (s_hi - s_lo)) - 6) / 2) * (s_hi - s_lo) = s_a := by
                field_simp [hdiff_ne]; ring
              rw [harg]; exact (hSb_cal (m_lo_bot + (r : ℤ))).1
            · rw [← (hSb_cal (m_lo_bot + (r : ℤ))).2]
              apply Set.Subset.antisymm
              · rintro _ ⟨u, hu, rfl⟩
                rw [hβ_68 u (hSub68 hu)]
                refine ⟨s_lo + ((u - 6) / 2) * (s_hi - s_lo), ⟨?_, ?_⟩, rfl⟩
                · have := (div_le_iff₀ hdiff_pos).mp (show 2 * (s_a - s_lo) / (s_hi - s_lo) ≤ u - 6 by linarith [hu.1])
                  linarith
                · have := (le_div_iff₀ hdiff_pos).mp (show u - 6 ≤ 2 * (s_b - s_lo) / (s_hi - s_lo) by linarith [hu.2])
                  linarith
              · rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
                let u : ℝ := 6 + 2 * (s - s_lo) / (s_hi - s_lo)
                have hu_mem : u ∈ Set.Icc (6 + 2 * (s_a - s_lo) / (s_hi - s_lo))
                    (6 + 2 * (s_b - s_lo) / (s_hi - s_lo)) :=
                  ⟨add_le_add_right (div_le_div_of_nonneg_right (by linarith) (le_of_lt hdiff_pos)) 6,
                   add_le_add_right (div_le_div_of_nonneg_right (by linarith) (le_of_lt hdiff_pos)) 6⟩
                refine ⟨u, hu_mem, ?_⟩
                rw [hβ_68 u (hSub68 hu_mem)]
                congr 1; dsimp [u]; field_simp [hdiff_ne]; ring

    have hEx_uv : ∃ f_uv : Fin (cyc_i.length + 1) → ℝ,
        StrictMono f_uv ∧
        f_uv ⟨0, Nat.zero_lt_succ _⟩ = 0 ∧
        f_uv ⟨cyc_i.length, Nat.lt_succ_self _⟩ = 8 ∧
        (∀ k : Fin cyc_i.length,
          let a := pos_st i_γ (cyc_i[k.val]'k.isLt)
          let b := pos_st i_γ (cyc_i[(k.val + 1) % cyc_i.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
          β_p (f_uv ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) = a ∧
          β_p '' Set.Icc (f_uv ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
            (f_uv ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) = segment ℝ a b) :=
      ⟨u_v, hMono_uv, hu_v0, hu_vM, hEdgeCal_uv⟩
    clear hEdgeCal_uv hPosCyc_get hMono_uv hu_v_step hu_vM hu_v0 hu_v_b4 hu_v_b3 hu_v_b2 hu_v_b1
    clear u_v hCyc_len hBbot_eq hBtop_eq hFlatEqMap hMapCyc_eq hMapCyc_i
    clear B_bot_walk B_top_walk
    obtain ⟨u_v, hMono_uv, hu_v0, hu_vM, hEdgeCal_uv⟩ := hEx_uv

    
    obtain ⟨hPFwd, hPRev, hBoxFwd, hBoxRev⟩ := hFilterBrks hslo_pos hlohi hshi_lt16
    let F_mid := s_col_brks.filter (fun b => decide (s_lo < b ∧ b < s_hi))
    let S_fwd := [s_lo] ++ F_mid ++ [s_hi]
    let S_rev := [s_hi] ++ F_mid.reverse ++ [s_lo]
    have hPFwd' : List.Pairwise (· < ·) S_fwd := hPFwd
    have hPRev' : List.Pairwise (· > ·) S_rev := hPRev

    let P₁ : List ℝ := (List.range (a₁ + 1)).map (fun r : ℕ => 2 * (r : ℝ) / (a₁ : ℝ))
    let P₂ : List ℝ := S_rev.map (fun b => 2 + 2 * (s_hi - b) / (s_hi - s_lo))
    let P₃ : List ℝ := (List.range (a₃ + 1)).map (fun r : ℕ => 4 + 2 * (r : ℝ) / (a₃ : ℝ))
    let P₄ : List ℝ := S_fwd.map (fun b => 6 + 2 * (b - s_lo) / (s_hi - s_lo))

    have ha1_pos_r : (0 : ℝ) < (a₁ : ℝ) := by exact_mod_cast ha₁_pos
    have ha3_pos_r : (0 : ℝ) < (a₃ : ℝ) := by exact_mod_cast ha₃_pos
    have ha1_ne : (a₁ : ℝ) ≠ 0 := ne_of_gt ha1_pos_r
    have ha3_ne : (a₃ : ℝ) ≠ 0 := ne_of_gt ha3_pos_r
    have hP1_len : 2 ≤ P₁.length := by dsimp [P₁]; simp; omega
    have hP2_len : 2 ≤ P₂.length := by dsimp [P₂, S_rev]; simp
    have hP3_len : 2 ≤ P₃.length := by dsimp [P₃]; simp; omega
    have hP4_len : 2 ≤ P₄.length := by dsimp [P₄, S_fwd]; simp

    have hP1_pair : List.Pairwise (· < ·) P₁ := by
      rw [List.pairwise_iff_getElem]
      intro x y hx hy hxy
      simp only [P₁, List.getElem_map, List.getElem_range]
      have hxy_r : (x : ℝ) < (y : ℝ) := by exact_mod_cast hxy
      exact div_lt_div_of_pos_right (by linarith) ha1_pos_r
    have hP2_pair : List.Pairwise (· < ·) P₂ := by
      rw [List.pairwise_map]
      refine hPRev'.imp ?_
      intro x y hgt
      have : 2 * (s_hi - x) < 2 * (s_hi - y) := by linarith
      linarith [div_lt_div_of_pos_right this hdiff_pos]
    have hP3_pair : List.Pairwise (· < ·) P₃ := by
      rw [List.pairwise_iff_getElem]
      intro x y hx hy hxy
      simp only [P₃, List.getElem_map, List.getElem_range]
      have hxy_r : (x : ℝ) < (y : ℝ) := by exact_mod_cast hxy
      linarith [div_lt_div_of_pos_right (show 2 * (x : ℝ) < 2 * (y : ℝ) by linarith) ha3_pos_r]
    have hP4_pair : List.Pairwise (· < ·) P₄ := by
      rw [List.pairwise_map]
      refine hPFwd'.imp ?_
      intro x y hlt
      have : 2 * (x - s_lo) < 2 * (y - s_lo) := by linarith
      linarith [div_lt_div_of_pos_right this hdiff_pos]

    have hP1_0 : P₁[0]'(by omega) = 0 := by simp [P₁]
    have hP1_L : P₁[P₁.length - 1]'(by omega) = 2 := by
      simp only [P₁, List.length_map, List.length_range, Nat.add_sub_cancel,
        List.getElem_map, List.getElem_range]
      field_simp [ha1_ne]
    have hP2_0 : P₂[0]'(by omega) = 2 := by dsimp [P₂, S_rev]; simp
    have hP2_L : P₂[P₂.length - 1]'(by omega) = 4 := by
      have hLastS : S_rev[S_rev.length - 1]'(by dsimp [S_rev]; simp) = s_lo := by
        change ((s_hi :: F_mid.reverse) ++ [s_lo])[((s_hi :: F_mid.reverse) ++ [s_lo]).length - 1]'(by simp) = s_lo
        rw [List.getElem_append_right (by simp)]; simp
      simp only [P₂, List.length_map, List.getElem_map, hLastS]
      field_simp [hdiff_ne]; ring
    have hP3_0 : P₃[0]'(by omega) = 4 := by simp [P₃]
    have hP3_L : P₃[P₃.length - 1]'(by omega) = 6 := by
      simp only [P₃, List.length_map, List.length_range, Nat.add_sub_cancel,
        List.getElem_map, List.getElem_range]
      field_simp [ha3_ne]; ring
    have hP4_0 : P₄[0]'(by omega) = 6 := by dsimp [P₄, S_fwd]; simp
    have hP4_L : P₄[P₄.length - 1]'(by omega) = 8 := by
      have hLastS : S_fwd[S_fwd.length - 1]'(by dsimp [S_fwd]; simp) = s_hi := by
        change ((s_lo :: F_mid) ++ [s_hi])[((s_lo :: F_mid) ++ [s_hi]).length - 1]'(by simp) = s_hi
        rw [List.getElem_append_right (by simp)]; simp
      simp only [P₄, List.length_map, List.getElem_map, hLastS]
      field_simp [hdiff_ne]; ring

    obtain ⟨hG34_2, hG34_P, hG34_0, hG34_L, hG34_adj⟩ :=
      hGlueSorted hP3_len hP4_len hP3_pair hP4_pair (hP3_L.trans hP4_0.symm)
    let G₃₄ := P₃.dropLast ++ P₄
    obtain ⟨hG234_2, hG234_P, hG234_0, hG234_L, hG234_adj⟩ :=
      hGlueSorted hP2_len hG34_2 hP2_pair hG34_P
        (hP2_L.trans ((hG34_0 (by omega)).trans hP3_0).symm)
    let G₂₃₄ := P₂.dropLast ++ G₃₄
    obtain ⟨hu_aff2, hu_affP, hu_aff0_raw, hu_affL_raw, hu_aff_adj⟩ :=
      hGlueSorted hP1_len hG234_2 hP1_pair hG234_P
        (hP1_L.trans ((hG234_0 (by omega)).trans hP2_0).symm)
    let u_aff := P₁.dropLast ++ G₂₃₄

    have hu_aff_aff : ∀ q : Fin (u_aff.length - 1),
        let a := u_aff[q.val]'(Nat.lt_of_lt_of_le q.isLt (Nat.sub_le _ _))
        let b := u_aff[q.val + 1]'(Nat.add_lt_of_lt_sub q.isLt)
        ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          β_p ((1 - lam) * a + lam * b) = (1 - lam) • β_p a + lam • β_p b := by
      intro q a b lam hlam
      rcases hu_aff_adj q with ⟨r₁, ha, hb⟩ | ⟨q₂, ha, hb⟩
      · have hr₁_lt : r₁.val < a₁ := by dsimp [P₁] at r₁; have := r₁.isLt; simp at this; omega
        have ha_val : a = 2 * (r₁.val : ℝ) / (a₁ : ℝ) := by
          dsimp only [a, u_aff, G₂₃₄, G₃₄]; rw [ha]; simp [P₁]
        have hb_val : b = 2 * ((r₁.val + 1 : ℕ) : ℝ) / (a₁ : ℝ) := by
          dsimp only [b, u_aff, G₂₃₄, G₃₄]; rw [hb]; simp [P₁]
        have ha_02 : a ∈ Set.Icc (0 : ℝ) 2 := by
          rw [ha_val]; refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ (by exact_mod_cast ha₁_pos)]
          have : (r₁.val : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast le_of_lt hr₁_lt
          linarith
        have hb_02 : b ∈ Set.Icc (0 : ℝ) 2 := by
          rw [hb_val]; refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ (by exact_mod_cast ha₁_pos)]
          have : ((r₁.val + 1 : ℕ) : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast hr₁_lt
          linarith
        have hcomb_02 : (1 - lam) * a + lam * b ∈ Set.Icc (0 : ℝ) 2 :=
          hConvIcc ha_02 hb_02 hlam
        rw [hβ_02 _ hcomb_02, hβ_02 a ha_02, hβ_02 b hb_02, ha_val, hb_val]
        have harg_m : ((1 - lam) * (2 * (r₁.val : ℝ) / (a₁ : ℝ)) +
            lam * (2 * ((r₁.val + 1 : ℕ) : ℝ) / (a₁ : ℝ))) / 2 =
            ((r₁.val : ℝ) + lam) / (a₁ : ℝ) := by push_cast; field_simp [ha1_ne]; ring
        have harg_a : (2 * (r₁.val : ℝ) / (a₁ : ℝ)) / 2 = ((r₁.val : ℝ) + 0) / (a₁ : ℝ) := by ring
        have harg_b : (2 * ((r₁.val + 1 : ℕ) : ℝ) / (a₁ : ℝ)) / 2 = ((r₁.val : ℝ) + 1) / (a₁ : ℝ) := by
          push_cast; ring
        rw [harg_m, harg_a, harg_b,
            hArcEval_seg γ_R hLR2 ⟨r₁.val, hr₁_lt⟩ lam hlam,
            hArcEval_seg γ_R hLR2 ⟨r₁.val, hr₁_lt⟩ 0 ⟨le_rfl, zero_le_one⟩,
            hArcEval_seg γ_R hLR2 ⟨r₁.val, hr₁_lt⟩ 1 ⟨zero_le_one, le_rfl⟩]
        simp
      · rcases hG234_adj q₂ with ⟨r₂, ha2, hb2⟩ | ⟨q₃, ha3, hb3⟩
        · have hr₂_lt : r₂.val < S_rev.length - 1 := by
            have := r₂.isLt; simp [P₂] at this; exact this
          let x_s := S_rev[r₂.val]'(by omega)
          let y_s := S_rev[r₂.val + 1]'(by omega)
          have ha_val : a = 2 + 2 * (s_hi - x_s) / (s_hi - s_lo) := by
            dsimp only [a, u_aff, G₂₃₄, G₃₄]; rw [ha, ha2]; simp [P₂, x_s]
          have hb_val : b = 2 + 2 * (s_hi - y_s) / (s_hi - s_lo) := by
            dsimp only [b, u_aff, G₂₃₄, G₃₄]; rw [hb, hb2]; simp [P₂, y_s]
          obtain ⟨p_idx, hp_lo, hp_hi⟩ := hBoxRev ⟨r₂.val, hr₂_lt⟩
          have hp_idx_lt : p_idx.val < s_col_brks.length - 1 := p_idx.isLt
          change s_col_brks[p_idx.val]'(by omega) ≤ y_s at hp_lo
          change x_s ≤ s_col_brks[p_idx.val + 1]'(by omega) at hp_hi
          have hxy_gt : y_s < x_s :=
            (List.pairwise_iff_getElem.mp hPRev') r₂.val (r₂.val + 1) (by omega) (by omega) (Nat.lt_succ_self _)
          have hx_in_s : x_s ≤ s_hi ∧ s_lo ≤ y_s := by
            have h0_s : S_rev[0]'(by dsimp [S_rev]; simp) = s_hi := rfl
            have hL_s : S_rev[S_rev.length - 1]'(by dsimp [S_rev]; simp) = s_lo := by
              change ((s_hi :: F_mid.reverse) ++ [s_lo])[((s_hi :: F_mid.reverse) ++ [s_lo]).length - 1]'(by simp) = s_lo
              rw [List.getElem_append_right (by simp)]; simp
            have hGetGt := List.pairwise_iff_getElem.mp hPRev'
            refine ⟨?_, ?_⟩
            · rcases Nat.eq_zero_or_pos r₂.val with h0 | hpos
              · have hx0 : x_s = s_hi := by dsimp only [x_s]; simp only [h0]; exact h0_s
                rw [hx0]
              · exact le_of_lt (h0_s ▸ hGetGt 0 r₂.val (by dsimp [S_rev]; simp) (by omega) hpos)
            · rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt (show r₂.val + 1 < S_rev.length by omega)) with hlt | heq
              · exact le_of_lt (hL_s ▸ hGetGt (r₂.val + 1) (S_rev.length - 1) (by omega) (by omega) hlt)
              · have hyL : y_s = s_lo := by dsimp only [y_s]; simp only [heq]; exact hL_s
                rw [hyL]
          have ha_24 : a ∈ Set.Icc (2 : ℝ) 4 := by
            rw [ha_val]
            exact ⟨by linarith [div_nonneg (show 0 ≤ 2 * (s_hi - x_s) by linarith) (le_of_lt hdiff_pos)],
              by linarith [(div_le_iff₀ hdiff_pos).mpr (show 2 * (s_hi - x_s) ≤ 2 * (s_hi - s_lo) by linarith)]⟩
          have hb_24 : b ∈ Set.Icc (2 : ℝ) 4 := by
            rw [hb_val]
            exact ⟨by linarith [div_nonneg (show 0 ≤ 2 * (s_hi - y_s) by linarith) (le_of_lt hdiff_pos)],
              by linarith [(div_le_iff₀ hdiff_pos).mpr (show 2 * (s_hi - y_s) ≤ 2 * (s_hi - s_lo) by linarith)]⟩
          have hcomb_24 : (1 - lam) * a + lam * b ∈ Set.Icc (2 : ℝ) 4 :=
            hConvIcc ha_24 hb_24 hlam
          rw [hβ_24 _ hcomb_24, hβ_24 a ha_24, hβ_24 b hb_24, ha_val, hb_val]
          have harg_a : s_hi - (((2 + 2 * (s_hi - x_s) / (s_hi - s_lo)) - 2) / 2) * (s_hi - s_lo) = x_s := by
            field_simp [hdiff_ne]; ring
          have harg_b : s_hi - (((2 + 2 * (s_hi - y_s) / (s_hi - s_lo)) - 2) / 2) * (s_hi - s_lo) = y_s := by
            field_simp [hdiff_ne]; ring
          have harg_m : s_hi - ((((1 - lam) * (2 + 2 * (s_hi - x_s) / (s_hi - s_lo)) +
              lam * (2 + 2 * (s_hi - y_s) / (s_hi - s_lo))) - 2) / 2) * (s_hi - s_lo) =
              (1 - lam) * x_s + lam * y_s := by
            field_simp [hdiff_ne]; ring
          rw [harg_a, harg_b, harg_m]
          have hp_lt : s_col_brks[p_idx.val]'(by omega) < s_col_brks[p_idx.val + 1]'(by omega) :=
            (List.pairwise_iff_getElem.mp (List.IsChain.pairwise hBrkChain))
              p_idx.val (p_idx.val + 1) (by omega) (by omega) (Nat.lt_succ_self _)
          exact hAffSub hp_lt (fun μ hμ => hBrkAff p_idx c_cut (abs_of_pos hc_pos) μ hμ)
            ⟨by linarith, hp_hi⟩ ⟨hp_lo, by linarith⟩ hlam
        · rcases hG34_adj q₃ with ⟨r₃, ha4, hb4⟩ | ⟨r₄, ha4, hb4⟩
          · have hr₃_lt : r₃.val < a₃ := by dsimp [P₃] at r₃; have := r₃.isLt; simp at this; omega
            have ha_val : a = 4 + 2 * (r₃.val : ℝ) / (a₃ : ℝ) := by
              dsimp only [a, u_aff, G₂₃₄, G₃₄]; rw [ha, ha3, ha4]; simp [P₃]
            have hb_val : b = 4 + 2 * ((r₃.val + 1 : ℕ) : ℝ) / (a₃ : ℝ) := by
              dsimp only [b, u_aff, G₂₃₄, G₃₄]; rw [hb, hb3, hb4]; simp [P₃]
            have ha_46 : a ∈ Set.Icc (4 : ℝ) 6 := by
              rw [ha_val]; refine ⟨by linarith [show 0 ≤ 2 * (r₃.val : ℝ) / (a₃ : ℝ) by positivity], ?_⟩
              have : 2 * (r₃.val : ℝ) / (a₃ : ℝ) ≤ 2 := by
                rw [div_le_iff₀ (by exact_mod_cast ha₃_pos)]
                have : (r₃.val : ℝ) ≤ (a₃ : ℝ) := by exact_mod_cast le_of_lt hr₃_lt
                linarith
              linarith
            have hb_46 : b ∈ Set.Icc (4 : ℝ) 6 := by
              rw [hb_val]; refine ⟨by linarith [show 0 ≤ 2 * ((r₃.val + 1 : ℕ) : ℝ) / (a₃ : ℝ) by positivity], ?_⟩
              have : 2 * ((r₃.val + 1 : ℕ) : ℝ) / (a₃ : ℝ) ≤ 2 := by
                rw [div_le_iff₀ (by exact_mod_cast ha₃_pos)]
                have : ((r₃.val + 1 : ℕ) : ℝ) ≤ (a₃ : ℝ) := by exact_mod_cast hr₃_lt
                linarith
              linarith
            have hcomb_46 : (1 - lam) * a + lam * b ∈ Set.Icc (4 : ℝ) 6 :=
              hConvIcc ha_46 hb_46 hlam
            rw [hβ_46 _ hcomb_46, hβ_46 a ha_46, hβ_46 b hb_46, ha_val, hb_val]
            let r' : ℕ := a₃ - 1 - r₃.val
            have hr'_lt : r' < a₃ := by dsimp [r']; omega
            have hr_sum : (r₃.val : ℝ) + (r' : ℝ) + 1 = (a₃ : ℝ) := by
              have : r₃.val + r' + 1 = a₃ := by dsimp [r']; omega
              exact_mod_cast this
            have harg_a : (6 - (4 + 2 * (r₃.val : ℝ) / (a₃ : ℝ))) / 2 = ((r' : ℝ) + 1) / (a₃ : ℝ) := by
              field_simp [ha3_ne]; rw [← hr_sum]; ring
            have harg_b : (6 - (4 + 2 * ((r₃.val + 1 : ℕ) : ℝ) / (a₃ : ℝ))) / 2 =
                ((r' : ℝ) + 0) / (a₃ : ℝ) := by
              push_cast; field_simp [ha3_ne]; rw [← hr_sum]; ring
            have harg_m : (6 - ((1 - lam) * (4 + 2 * (r₃.val : ℝ) / (a₃ : ℝ)) +
                lam * (4 + 2 * ((r₃.val + 1 : ℕ) : ℝ) / (a₃ : ℝ)))) / 2 =
                ((r' : ℝ) + (1 - lam)) / (a₃ : ℝ) := by
              push_cast; field_simp [ha3_ne]; rw [← hr_sum]; ring
            rw [harg_a, harg_b, harg_m,
                hArcEval_seg γ_L hLL2 ⟨r', hr'_lt⟩ (1 - lam) ⟨by linarith [hlam.2], by linarith [hlam.1]⟩,
                hArcEval_seg γ_L hLL2 ⟨r', hr'_lt⟩ 1 ⟨zero_le_one, le_rfl⟩,
                hArcEval_seg γ_L hLL2 ⟨r', hr'_lt⟩ 0 ⟨le_rfl, zero_le_one⟩]
            simp only [sub_sub_cancel, sub_self, sub_zero, zero_smul, one_smul, zero_add, add_zero]
            exact add_comm _ _
          · have hr₄_lt : r₄.val < S_fwd.length - 1 := by
              have := r₄.isLt; simp [P₄] at this; exact this
            let x_s := S_fwd[r₄.val]'(by omega)
            let y_s := S_fwd[r₄.val + 1]'(by omega)
            have ha_val : a = 6 + 2 * (x_s - s_lo) / (s_hi - s_lo) := by
              dsimp only [a, u_aff, G₂₃₄, G₃₄]; rw [ha, ha3, ha4]; simp [P₄, x_s]
            have hb_val : b = 6 + 2 * (y_s - s_lo) / (s_hi - s_lo) := by
              dsimp only [b, u_aff, G₂₃₄, G₃₄]; rw [hb, hb3, hb4]; simp [P₄, y_s]
            obtain ⟨p_idx, hp_lo, hp_hi⟩ := hBoxFwd ⟨r₄.val, hr₄_lt⟩
            have hp_idx_lt : p_idx.val < s_col_brks.length - 1 := p_idx.isLt
            change s_col_brks[p_idx.val]'(by omega) ≤ x_s at hp_lo
            change y_s ≤ s_col_brks[p_idx.val + 1]'(by omega) at hp_hi
            have hxy_lt : x_s < y_s :=
              (List.pairwise_iff_getElem.mp hPFwd') r₄.val (r₄.val + 1) (by omega) (by omega) (Nat.lt_succ_self _)
            have hx_in_s : s_lo ≤ x_s ∧ y_s ≤ s_hi := by
              have h0_s : S_fwd[0]'(by dsimp [S_fwd]; simp) = s_lo := rfl
              have hL_s : S_fwd[S_fwd.length - 1]'(by dsimp [S_fwd]; simp) = s_hi := by
                change ((s_lo :: F_mid) ++ [s_hi])[((s_lo :: F_mid) ++ [s_hi]).length - 1]'(by simp) = s_hi
                rw [List.getElem_append_right (by simp)]; simp
              have hGetLt := List.pairwise_iff_getElem.mp hPFwd'
              refine ⟨?_, ?_⟩
              · rcases Nat.eq_zero_or_pos r₄.val with h0 | hpos
                · have hx0 : x_s = s_lo := by dsimp only [x_s]; simp only [h0]; exact h0_s
                  rw [hx0]
                · exact le_of_lt (h0_s ▸ hGetLt 0 r₄.val (by dsimp [S_fwd]; simp) (by omega) hpos)
              · rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt (show r₄.val + 1 < S_fwd.length by omega)) with hlt | heq
                · exact le_of_lt (hL_s ▸ hGetLt (r₄.val + 1) (S_fwd.length - 1) (by omega) (by omega) hlt)
                · have hyL : y_s = s_hi := by dsimp only [y_s]; simp only [heq]; exact hL_s
                  rw [hyL]
            have ha_68 : a ∈ Set.Icc (6 : ℝ) 8 := by
              rw [ha_val]
              exact ⟨by linarith [div_nonneg (show 0 ≤ 2 * (x_s - s_lo) by linarith) (le_of_lt hdiff_pos)],
                by linarith [(div_le_iff₀ hdiff_pos).mpr (show 2 * (x_s - s_lo) ≤ 2 * (s_hi - s_lo) by linarith)]⟩
            have hb_68 : b ∈ Set.Icc (6 : ℝ) 8 := by
              rw [hb_val]
              exact ⟨by linarith [div_nonneg (show 0 ≤ 2 * (y_s - s_lo) by linarith) (le_of_lt hdiff_pos)],
                by linarith [(div_le_iff₀ hdiff_pos).mpr (show 2 * (y_s - s_lo) ≤ 2 * (s_hi - s_lo) by linarith)]⟩
            have hcomb_68 : (1 - lam) * a + lam * b ∈ Set.Icc (6 : ℝ) 8 :=
              hConvIcc ha_68 hb_68 hlam
            rw [hβ_68 _ hcomb_68, hβ_68 a ha_68, hβ_68 b hb_68, ha_val, hb_val]
            have harg_a : s_lo + (((6 + 2 * (x_s - s_lo) / (s_hi - s_lo)) - 6) / 2) * (s_hi - s_lo) = x_s := by
              field_simp [hdiff_ne]; ring
            have harg_b : s_lo + (((6 + 2 * (y_s - s_lo) / (s_hi - s_lo)) - 6) / 2) * (s_hi - s_lo) = y_s := by
              field_simp [hdiff_ne]; ring
            have harg_m : s_lo + ((((1 - lam) * (6 + 2 * (x_s - s_lo) / (s_hi - s_lo)) +
                lam * (6 + 2 * (y_s - s_lo) / (s_hi - s_lo))) - 6) / 2) * (s_hi - s_lo) =
                (1 - lam) * x_s + lam * y_s := by
              field_simp [hdiff_ne]; ring
            rw [harg_a, harg_b, harg_m]
            have hp_lt : s_col_brks[p_idx.val]'(by omega) < s_col_brks[p_idx.val + 1]'(by omega) :=
              (List.pairwise_iff_getElem.mp (List.IsChain.pairwise hBrkChain))
                p_idx.val (p_idx.val + 1) (by omega) (by omega) (Nat.lt_succ_self _)
            exact hAffSub hp_lt
              (fun μ hμ => hBrkAff p_idx (-c_cut) (by rw [abs_neg]; exact abs_of_pos hc_pos) μ hμ)
              ⟨hp_lo, by linarith⟩ ⟨by linarith, hp_hi⟩ hlam

    obtain ⟨sqTris_i, Ψ_i, hDet_i, hCov_i, hCont_Ψi, hInj_Ψi, hImg_Ψi, hAff_Ψi, hBdry_Ψi, hPerim_Ψi⟩ :=
      comb_disk2_aligned_square_param _hDisk _hCut (n_st i_γ) (tris_st i_γ) cyc_i (pos_st i_γ)
        β_p u_v u_aff hDisk_i hWalk_i hInj_geom_i hCont_βp hβ_per hβ_eq_iff
        hMono_uv hu_v0 hu_vM hEdgeCal_uv hu_aff2 hu_affP.isChain
        (fun h0 => (hu_aff0_raw h0).trans hP1_0)
        (fun hL => (hu_affL_raw hL).trans ((hG234_L (by omega)).trans ((hG34_L (by omega)).trans hP4_L)))
        hu_aff_aff

    refine ⟨sqTris_i, Ψ_i, hDet_i, hCov_i, hCont_Ψi, hInj_Ψi, hImg_Ψi, hAff_Ψi, hBdry_Ψi,
      fun q₂ ⟨hq₂_lo, hq₂_hi⟩ => ⟨?_, ?_⟩,
      fun q₁ ⟨hq₁_lo, hq₁_hi⟩ => ⟨?_, ?_⟩⟩
    · have hp : sqPerimParam 1 (1 + q₂) = (1, q₂) := by
        rcases lt_or_eq_of_le hq₂_hi with hlt | rfl
        · rw [hSqPerim_eval zero_lt_one (by linarith) (by linarith), if_pos (by linarith)]
          ext <;> dsimp <;> ring
        · norm_num
          rw [hSqPerim_eval zero_lt_one (by norm_num) (by norm_num),
            if_neg (by norm_num), if_pos (by norm_num)]
          ext <;> dsimp <;> ring
      rw [← hp, hPerim_Ψi (1 + q₂) ⟨by linarith, by linarith⟩,
          hβ_02 (1 + q₂) ⟨by linarith, by linarith⟩]
    · have hp : sqPerimParam 1 (5 - q₂) = (-1, q₂) := by
        rcases lt_or_eq_of_le hq₂_lo with hlt | rfl
        · rw [hSqPerim_eval zero_lt_one (by linarith) (by linarith),
            if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
          ext <;> dsimp <;> ring
        · norm_num
          rw [hSqPerim_eval zero_lt_one (by norm_num) (by norm_num),
            if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
          ext <;> dsimp <;> ring
      rw [← hp, hPerim_Ψi (5 - q₂) ⟨by linarith, by linarith⟩,
          hβ_46 (5 - q₂) ⟨by linarith, by linarith⟩]
      congr 1; ring
    · have hp : sqPerimParam 1 (7 + q₁) = (q₁, -1) := by
        rcases lt_or_eq_of_le hq₁_hi with hlt | rfl
        · rw [hSqPerim_eval zero_lt_one (by linarith) (by linarith),
            if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
          ext <;> dsimp <;> ring
        · norm_num
          have h80 : sqPerimParam 1 8 = sqPerimParam 1 0 := by
            simpa using hSqPerim_period (0 : ℝ) zero_lt_one
          rw [h80, hSqPerim_eval zero_lt_one le_rfl (by norm_num), if_pos (by norm_num)]
          ext <;> dsimp <;> ring
      rw [← hp, hPerim_Ψi (7 + q₁) ⟨by linarith, by linarith⟩,
          hβ_68 (7 + q₁) ⟨by linarith, by linarith⟩]
      congr 1; ring
    · have hp : sqPerimParam 1 (3 - q₁) = (q₁, 1) := by
        rcases lt_or_eq_of_le hq₁_lo with hlt | rfl
        · rw [hSqPerim_eval zero_lt_one (by linarith) (by linarith),
            if_neg (by linarith), if_pos (by linarith)]
          ext <;> dsimp <;> ring
        · norm_num
          rw [hSqPerim_eval zero_lt_one (by norm_num) (by norm_num),
            if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
          ext <;> dsimp <;> ring
      rw [← hp, hPerim_Ψi (3 - q₁) ⟨by linarith, by linarith⟩,
          hβ_24 (3 - q₁) ⟨by linarith, by linarith⟩]
      congr 1; ring

  
  
  
  obtain ⟨sqTris_al, Ψ_al, hAl_spec⟩ :
      ∃ (sqTris_al : Fin s_cuts.length → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Ψ_al : Fin s_cuts.length → ℝ × ℝ → R3),
      ∀ i : Fin s_cuts.length,
        let i_γ : Fin γs.length := ⟨i.val, by omega⟩
        let i_nxt : Fin s_cuts.length := ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ hN_pos⟩
        let i_nxt_γ : Fin γs.length := ⟨(i.val + 1) % γs.length, Nat.mod_lt _ hγ_pos⟩
        let s_lo : ℝ := s_cuts[i.val]'i.isLt
        let s_hi : ℝ :=
          if i.val + 1 < s_cuts.length then s_cuts[i_nxt.val]'i_nxt.isLt
          else s_cuts[0]'hN_pos + 8 * r₀
        let γ_L := γs[i_γ.val]'i_γ.isLt
        let γ_R := γs[i_nxt_γ.val]'i_nxt_γ.isLt
        let geom_i : (Fin (n_st i_γ) → ℝ) → R3 :=
          fun w => ∑ v : Fin (n_st i_γ), w v • pos_st i_γ v
        (∀ T ∈ sqTris_al i, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
        closedSquare2 1 = {q : ℝ × ℝ | ∃ T ∈ sqTris_al i, q ∈ triHull2D T} ∧
        ContinuousOn (Ψ_al i) (closedSquare2 1) ∧
        Set.InjOn (Ψ_al i) (closedSquare2 1) ∧
        Ψ_al i '' closedSquare2 1 = geom_i '' surf2Carrier (n_st i_γ) (tris_st i_γ) ∧
        (∀ T ∈ sqTris_al i, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] R3, Set.EqOn (Ψ_al i) A (triHull2D T)) ∧
        (∀ q ∈ closedSquare2 1,
          Ψ_al i q ∈ geom_i '' surf2BdryCarrier (n_st i_γ) (tris_st i_γ) ↔
            max (|q.1|) (|q.2|) = 1) ∧
        (∀ q₂ ∈ Set.Icc (-1 : ℝ) 1,
          Ψ_al i (1, q₂) = arcEval γ_R ((1 + q₂) / 2) ∧
          Ψ_al i (-1, q₂) = arcEval γ_L ((1 + q₂) / 2)) ∧
        (∀ q₁ ∈ Set.Icc (-1 : ℝ) 1,
          let s := ((1 - q₁) / 2) * s_lo + ((1 + q₁) / 2) * s_hi
          Ψ_al i (q₁, -1) = β_bot s ∧ Ψ_al i (q₁, 1) = β_top s) :=
    ⟨fun i => Classical.choose (hEx_aligned i),
     fun i => Classical.choose (Classical.choose_spec (hEx_aligned i)),
     fun i => Classical.choose_spec (Classical.choose_spec (hEx_aligned i))⟩
  clear hEx_aligned hAffSub hFilterBrks hGlueSorted
    hBrkAff hBrkL hBrk0 hBrkChain hBrk2
    hSb_cal hSb_per hSb_mono hSt_cal hSt_per hSt_mono
    hm_bot_spec hm_top_spec
  clear sb st_rev

  have hMemSq1_iff : ∀ q : ℝ × ℝ, q ∈ closedSquare2 1 ↔ |q.1| ≤ 1 ∧ |q.2| ≤ 1 := by
    intro q; simp [closedSquare2]

  have hΨ_in_core : ∀ (i : Fin s_cuts.length) {q : ℝ × ℝ},
      q ∈ closedSquare2 1 → Ψ_al i q ∈ annSurfCarrier K_core := by
    intro i q hq
    let i_γ : Fin γs.length := ⟨i.val, by omega⟩
    have hmem : Ψ_al i q ∈ (fun w => ∑ v : Fin (n_st i_γ), w v • pos_st i_γ v) ''
        surf2Carrier (n_st i_γ) (tris_st i_γ) := by
      rw [← (hAl_spec i).2.2.2.2.1]; exact Set.mem_image_of_mem _ hq
    rw [← hCar_norm, ← hUnion_strips]
    exact Set.mem_iUnion.mpr ⟨i_γ, hmem⟩

  have hΨ_side_preimage : ∀ (i : Fin s_cuts.length),
      let i_γ : Fin γs.length := ⟨i.val, by omega⟩
      let i_nxt_γ : Fin γs.length := ⟨(i.val + 1) % γs.length, Nat.mod_lt _ hγ_pos⟩
      ∀ {q : ℝ × ℝ}, q ∈ closedSquare2 1 →
        (Ψ_al i q ∈ polyChain3D (γs[i_nxt_γ.val]'i_nxt_γ.isLt) → q.1 = 1) ∧
        (Ψ_al i q ∈ polyChain3D (γs[i_γ.val]'i_γ.isLt) → q.1 = -1) := by
    intro i i_γ i_nxt_γ q hq
    obtain ⟨_, _, _, hInj_i, _, _, _, hSides_i, _⟩ := hAl_spec i
    refine ⟨fun hR => ?_, fun hL => ?_⟩
    · rw [← (hArcEval_props i_nxt_γ).2.2.2.1] at hR
      rcases hR with ⟨t, ⟨ht0, ht1⟩, hEq_t⟩
      let z : ℝ := 2 * t - 1
      have hz : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
      have h1z_sq : ((1 : ℝ), z) ∈ closedSquare2 1 :=
        (hMemSq1_iff _).mpr ⟨by norm_num, abs_le.mpr hz⟩
      have hΨ_1z : Ψ_al i (1, z) = arcEval (γs[i_nxt_γ.val]'i_nxt_γ.isLt) t := by
        rw [(hSides_i z hz).1]; congr 1; dsimp [z]; ring
      have hq_eq : q = (1, z) := hInj_i hq h1z_sq (hEq_t.symm.trans hΨ_1z.symm)
      exact congrArg Prod.fst hq_eq
    · rw [← (hArcEval_props i_γ).2.2.2.1] at hL
      rcases hL with ⟨t, ⟨ht0, ht1⟩, hEq_t⟩
      let z : ℝ := 2 * t - 1
      have hz : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
      have hm1z_sq : ((-1 : ℝ), z) ∈ closedSquare2 1 :=
        (hMemSq1_iff _).mpr ⟨by norm_num, abs_le.mpr hz⟩
      have hΨ_m1z : Ψ_al i (-1, z) = arcEval (γs[i_γ.val]'i_γ.isLt) t := by
        rw [(hSides_i z hz).2]; congr 1; dsimp [z]; ring
      have hq_eq : q = (-1, z) := hInj_i hq hm1z_sq (hEq_t.symm.trans hΨ_m1z.symm)
      exact congrArg Prod.fst hq_eq

  have hSeam_s6 : ∀ i : Fin s_cuts.length,
      let i_nxt : Fin s_cuts.length := ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ hN_pos⟩
      let s_lo : ℝ := s_cuts[i.val]'i.isLt
      let s_hi : ℝ :=
        if i.val + 1 < s_cuts.length then s_cuts[i_nxt.val]'i_nxt.isLt
        else s_cuts[0]'hN_pos + 8 * r₀
      (∀ q₁ ∈ Set.Icc (-1 : ℝ) 1,
        let s := ((1 - q₁) / 2) * s_lo + ((1 + q₁) / 2) * s_hi
        Ψ_al i (q₁, -1) = g_col (sqTubePerimPt (-c_cut) p r₀ s) ∧
        Ψ_al i (q₁, 1) = g_col (sqTubePerimPt c_cut p r₀ s)) ∧
      (∀ q₂ ∈ Set.Icc (-1 : ℝ) 1, Ψ_al i (1, q₂) = Ψ_al i_nxt (-1, q₂)) := by
    intro i i_nxt s_lo s_hi
    refine ⟨fun q₁ hq₁ => (hAl_spec i).2.2.2.2.2.2.2.2 q₁ hq₁, fun q₂ hq₂ => ?_⟩
    rw [((hAl_spec i).2.2.2.2.2.2.2.1 q₂ hq₂).1,
        ((hAl_spec i_nxt).2.2.2.2.2.2.2.1 q₂ hq₂).2]
    have hγ_eq : γs[(i.val + 1) % γs.length]'(Nat.mod_lt _ hγ_pos) =
        γs[i_nxt.val]'(by omega) := by
      simp only [i_nxt, hLen_eq]
    rw [hγ_eq]

  have hDisjStrictCol : ∀ x ∈ sqTubeDom c₁ p r₀, c_cut < |x 0| →
      ∀ i : Fin s_cuts.length, ∀ q ∈ closedSquare2 1, g_col x ≠ Ψ_al i q := by
    intro x hx hgt i q hq hEq
    rcases hCol_collar x hx (le_of_lt hgt) with ⟨u, ⟨hu0, _⟩, hgu⟩
    rcases hSub_K (hΨ_in_core i hq) with ⟨u', ⟨hu'0, _⟩, hΨu'⟩
    have hu_eq : u = u' := hInj_ht (hgu.trans (hEq.trans hΨu'.symm))
    rw [← hu_eq, hu0] at hu'0
    linarith

  have hDisjRimInt : ∀ x ∈ sqTubeDom c₁ p r₀, |x 0| = c_cut →
      ∀ i : Fin s_cuts.length, ∀ q ∈ closedSquare2 1, |q.2| < 1 → g_col x ≠ Ψ_al i q := by
    intro x hx hx0 i q hq hq2_lt hEq
    let i_γ : Fin γs.length := ⟨i.val, by omega⟩
    let i_nxt_γ : Fin γs.length := ⟨(i.val + 1) % γs.length, Nat.mod_lt _ hγ_pos⟩
    have hy_bdry : Ψ_al i q ∈ annBdryCarrier K_norm := by
      rw [hBdry_norm, hBdry_K, ← hEq]
      exact ⟨x, ⟨hx, hx0⟩, rfl⟩
    obtain ⟨_, _, _, _, hImg_i, _, hBdry_iff_i, hSides_i, _⟩ := hAl_spec i
    have hy_in_strip : Ψ_al i q ∈
        (fun w => ∑ v : Fin (n_st i_γ), w v • pos_st i_γ v) ''
          surf2Carrier (n_st i_γ) (tris_st i_γ) := by
      rw [← hImg_i]; exact Set.mem_image_of_mem _ hq
    have hy_strip_bdry := (hStrips i_γ).2.2.2.2.1 ⟨hy_in_strip, hy_bdry⟩
    have hmax1 : max (|q.1|) (|q.2|) = 1 := (hBdry_iff_i q hq).mp hy_strip_bdry
    have hq1_abs : |q.1| = 1 := by
      rcases max_choice (|q.1|) (|q.2|) with hm1 | hm2
      · rwa [hm1] at hmax1
      · rw [hm2] at hmax1; exfalso; linarith
    have ht_Ioo : (1 + q.2) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
      rcases abs_lt.mp hq2_lt with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    have hq2_Icc : q.2 ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨le_of_lt (abs_lt.mp hq2_lt).1, le_of_lt (abs_lt.mp hq2_lt).2⟩
    have hy_BT : Ψ_al i q ∈ B_bot ∪ B_top := by
      rwa [hBdry_norm, hBdry_union] at hy_bdry
    rcases (abs_eq zero_le_one).mp hq1_abs with hq1_pos | hq1_neg
    · have hq_eta : q = (1, q.2) := Prod.ext hq1_pos rfl
      rw [hq_eta, (hSides_i q.2 hq2_Icc).1] at hy_BT
      exact (hArcEval_props i_nxt_γ).2.2.2.2 ((1 + q.2) / 2) ht_Ioo hy_BT
    · have hq_eta : q = (-1, q.2) := Prod.ext hq1_neg rfl
      rw [hq_eta, (hSides_i q.2 hq2_Icc).2] at hy_BT
      exact (hArcEval_props i_γ).2.2.2.2 ((1 + q.2) / 2) ht_Ioo hy_BT

  have hCrossStrips_s6 : ∀ i j : Fin s_cuts.length, i ≠ j →
      let i_nxt : Fin s_cuts.length := ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ hN_pos⟩
      let j_nxt : Fin s_cuts.length := ⟨(j.val + 1) % s_cuts.length, Nat.mod_lt _ hN_pos⟩
      ∀ q ∈ closedSquare2 1, ∀ q' ∈ closedSquare2 1,
        Ψ_al i q = Ψ_al j q' →
        (q.1 = 1 ∧ j = i_nxt ∧ q' = (-1, q.2)) ∨
        (q.1 = -1 ∧ i = j_nxt ∧ q' = (1, q.2)) := by
    intro i j hij i_nxt j_nxt q hq q' hq' hEq
    let i_γ : Fin γs.length := ⟨i.val, by omega⟩
    let j_γ : Fin γs.length := ⟨j.val, by omega⟩
    let i_nxt_γ : Fin γs.length := ⟨(i.val + 1) % γs.length, Nat.mod_lt _ hγ_pos⟩
    let j_nxt_γ : Fin γs.length := ⟨(j.val + 1) % γs.length, Nat.mod_lt _ hγ_pos⟩
    have hij_γ : i_γ ≠ j_γ :=
      fun h => hij (Fin.ext (congrArg (fun z : Fin γs.length => z.val) h))
    have hNextInj : i_nxt_γ ≠ j_nxt_γ := by
      intro h
      have hv : (i.val + 1) % γs.length = (j.val + 1) % γs.length :=
        congrArg (fun z : Fin γs.length => z.val) h
      have hi_lt : i.val < γs.length := by omega
      have hj_lt : j.val < γs.length := by omega
      by_cases h1 : i.val + 1 < γs.length <;> by_cases h2 : j.val + 1 < γs.length
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
        exact hij (Fin.ext (by omega))
      · rw [Nat.mod_eq_of_lt h1, show j.val + 1 = γs.length by omega, Nat.mod_self] at hv; omega
      · rw [show i.val + 1 = γs.length by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
      · exact hij (Fin.ext (by omega))
    have hy_i : Ψ_al i q ∈
        (fun w => ∑ v : Fin (n_st i_γ), w v • pos_st i_γ v) ''
          surf2Carrier (n_st i_γ) (tris_st i_γ) := by
      rw [← (hAl_spec i).2.2.2.2.1]; exact Set.mem_image_of_mem _ hq
    have hy_j : Ψ_al i q ∈
        (fun w => ∑ v : Fin (n_st j_γ), w v • pos_st j_γ v) ''
          surf2Carrier (n_st j_γ) (tris_st j_γ) := by
      rw [hEq, ← (hAl_spec j).2.2.2.2.1]; exact Set.mem_image_of_mem _ hq'
    obtain ⟨hy_in_i, hy_in_j⟩ := hInter_strips i_γ j_γ hij_γ ⟨hy_i, hy_j⟩
    have hq2_Icc : q.2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ((hMemSq1_iff q).mp hq).2
    rcases hy_in_i with hy_iL | hy_iR <;> rcases hy_in_j with hy_jL | hy_jR
    · exfalso
      exact Set.disjoint_left.mp (hDisj_arcs i_γ j_γ hij_γ) hy_iL hy_jL
    · have hj_nxt_eq : i_γ = j_nxt_γ := by
        by_contra hne; exact Set.disjoint_left.mp (hDisj_arcs i_γ j_nxt_γ hne) hy_iL hy_jR
      have hi_eq_jnxt : i = j_nxt := by
        apply Fin.ext
        have hv : i.val = (j.val + 1) % γs.length :=
          congrArg (fun z : Fin γs.length => z.val) hj_nxt_eq
        dsimp only [j_nxt]; rwa [hLen_eq] at hv
      have hq1 : q.1 = -1 := (hΨ_side_preimage i hq).2 hy_iL
      have hq_eta : q = (-1, q.2) := Prod.ext hq1 rfl
      have h1q2_sq : ((1 : ℝ), q.2) ∈ closedSquare2 1 :=
        (hMemSq1_iff _).mpr ⟨by norm_num, abs_le.mpr hq2_Icc⟩
      have hSeam_j : Ψ_al j (1, q.2) = Ψ_al j_nxt (-1, q.2) := (hSeam_s6 j).2 q.2 hq2_Icc
      have hSeamEq : Ψ_al j (1, q.2) = Ψ_al j q' := by
        rw [hSeam_j, ← hi_eq_jnxt, ← hq_eta, hEq]
      have hq'_eq : q' = (1, q.2) := ((hAl_spec j).2.2.2.1 h1q2_sq hq' hSeamEq).symm
      exact Or.inr ⟨hq1, hi_eq_jnxt, hq'_eq⟩
    · have hi_nxt_eq : i_nxt_γ = j_γ := by
        by_contra hne; exact Set.disjoint_left.mp (hDisj_arcs i_nxt_γ j_γ hne) hy_iR hy_jL
      have hj_eq_inxt : j = i_nxt := by
        apply Fin.ext
        have hv : j.val = (i.val + 1) % γs.length :=
          congrArg (fun z : Fin γs.length => z.val) hi_nxt_eq.symm
        dsimp only [i_nxt]; rwa [hLen_eq] at hv
      have hq1 : q.1 = 1 := (hΨ_side_preimage i hq).1 hy_iR
      have hq_eta : q = (1, q.2) := Prod.ext hq1 rfl
      have hm1q2_sq : ((-1 : ℝ), q.2) ∈ closedSquare2 1 :=
        (hMemSq1_iff _).mpr ⟨by norm_num, abs_le.mpr hq2_Icc⟩
      have hSeam_i : Ψ_al i (1, q.2) = Ψ_al i_nxt (-1, q.2) := (hSeam_s6 i).2 q.2 hq2_Icc
      have hSeamEq : Ψ_al j (-1, q.2) = Ψ_al j q' := by
        rw [hj_eq_inxt, ← hSeam_i, ← hq_eta, hEq, hj_eq_inxt]
      have hq'_eq : q' = (-1, q.2) := ((hAl_spec j).2.2.2.1 hm1q2_sq hq' hSeamEq).symm
      exact Or.inl ⟨hq1, hj_eq_inxt, hq'_eq⟩
    · exfalso
      exact Set.disjoint_left.mp (hDisj_arcs i_nxt_γ j_nxt_γ hNextInj) hy_iR hy_jR

  obtain ⟨domTris, f, hPA_f, hInj_f, hCol_f, hStripEval_f⟩ :=
    square_tube_strip_collar_pa_synthesis
      _hCut c_cut c₁ p r₀ g_col domTris_col s_cuts sqTris_al Ψ_al
      hc_pos hc_lt hr₀_pos hPA_col hInj_col hLen2 hSorted hValid_s
      (fun i => by
        obtain ⟨h1, h2, h3, h4, _, h6, _, _, _⟩ := hAl_spec i
        exact ⟨h1, h2, h3, h4, h6⟩)
      hSeam_s6 hDisjStrictCol hDisjRimInt hCrossStrips_s6

  
  have hFindStrip : ∀ x ∈ sqTubeDom c₁ p r₀, |x 0| ≤ c_cut →
      ∃ (i : Fin s_cuts.length) (s_star : ℝ),
        let i_nxt : Fin s_cuts.length := ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ hN_pos⟩
        let s_lo : ℝ := s_cuts[i.val]'i.isLt
        let s_hi : ℝ :=
          if i.val + 1 < s_cuts.length then s_cuts[i_nxt.val]'i_nxt.isLt
          else s_cuts[0]'hN_pos + 8 * r₀
        s_star ∈ Set.Icc s_lo s_hi ∧ x = sqTubePerimPt (x 0) p r₀ s_star := by
    intro x ⟨_, hxr⟩ _
    obtain ⟨hsx0, hsx8, hsx_param⟩ := hSqPerim_coord hr₀_pos hxr
    let s_x : ℝ := (sqPerimCoord (x 1 - p.1) (x 2 - p.2)).2
    have hx_eq_sx : x = sqTubePerimPt (x 0) p r₀ s_x := by
      ext j; fin_cases j
      · rfl
      · change x 1 = (sqTubePerimPt (x 0) p r₀ s_x) 1
        rw [hPerimPt1, hsx_param]; ring
      · change x 2 = (sqTubePerimPt (x 0) p r₀ s_x) 2
        rw [hPerimPt2, hsx_param]; ring
    let i0 : Fin s_cuts.length := ⟨0, hN_pos⟩
    let iL : Fin s_cuts.length := ⟨s_cuts.length - 1, by omega⟩
    have hiL_not_lt : ¬ (iL.val + 1 < s_cuts.length) := by dsimp [iL]; omega
    have hs0_pos := (hValid_s _ (List.getElem_mem i0.isLt)).1
    have hsL_lt8 := (hValid_s _ (List.getElem_mem iL.isLt)).2.1
    by_cases hlt0 : s_x < s_cuts[0]'hN_pos
    · refine ⟨iL, s_x + 8 * r₀, ?_, ?_⟩
      · dsimp only; rw [if_neg hiL_not_lt]; exact ⟨by linarith, by linarith⟩
      · nth_rw 1 [hx_eq_sx]
        ext j; fin_cases j <;> simp [sqTubePerimPt, BraidClosure.mkR3, hSqPerim_period s_x hr₀_pos]
    · by_cases hgeL : s_cuts[iL.val]'iL.isLt ≤ s_x
      · refine ⟨iL, s_x, ?_, hx_eq_sx⟩
        dsimp only; rw [if_neg hiL_not_lt]; exact ⟨hgeL, by linarith⟩
      · let S_fin : Finset (Fin s_cuts.length) :=
          Finset.univ.filter (fun j : Fin s_cuts.length => s_cuts[j.val]'j.isLt ≤ s_x)
        have hS_ne : S_fin.Nonempty :=
          ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hlt0⟩⟩
        let i_star : Fin s_cuts.length := S_fin.max' hS_ne
        have hi_le : s_cuts[i_star.val]'i_star.isLt ≤ s_x :=
          (Finset.mem_filter.mp (Finset.max'_mem S_fin hS_ne)).2
        have hi_lt_N : i_star.val + 1 < s_cuts.length := by
          have hneL : i_star ≠ iL := fun hEq => hgeL (hEq ▸ hi_le)
          have hval_ne : i_star.val ≠ s_cuts.length - 1 := fun hv => hneL (Fin.ext hv)
          have := i_star.isLt; omega
        let i_nxt : Fin s_cuts.length := ⟨(i_star.val + 1) % s_cuts.length, Nat.mod_lt _ hN_pos⟩
        have hinxt_val : i_nxt.val = i_star.val + 1 := Nat.mod_eq_of_lt hi_lt_N
        have hsx_lt_nxt : s_x < s_cuts[i_nxt.val]'i_nxt.isLt := by
          by_contra hge_nxt
          have hle_max := Finset.le_max' S_fin i_nxt
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge_nxt⟩)
          change i_nxt.val ≤ i_star.val at hle_max; omega
        refine ⟨i_star, s_x, ?_, hx_eq_sx⟩
        dsimp only; rw [if_pos hi_lt_N]; exact ⟨hi_le, le_of_lt hsx_lt_nxt⟩

  have hShi_gt_slo : ∀ i : Fin s_cuts.length,
      let i_nxt : Fin s_cuts.length := ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ hN_pos⟩
      let s_lo : ℝ := s_cuts[i.val]'i.isLt
      let s_hi : ℝ :=
        if i.val + 1 < s_cuts.length then s_cuts[i_nxt.val]'i_nxt.isLt
        else s_cuts[0]'hN_pos + 8 * r₀
      s_lo < s_hi := by
    intro i i_nxt s_lo s_hi
    dsimp only [s_hi]
    split_ifs with hlt
    · have hmod : i_nxt.val = i.val + 1 := Nat.mod_eq_of_lt hlt
      simpa [hmod] using hScuts_lt i.val (i.val + 1) i.isLt hlt (Nat.lt_succ_self _)
    · have hs0 := (hValid_s _ (List.getElem_mem hN_pos)).1
      have hsi := (hValid_s _ (List.getElem_mem i.isLt)).2.1
      linarith

  have hCore_f : ∀ x ∈ sqTubeDom c₁ p r₀, |x 0| ≤ c_cut → f x ∈ annSurfCarrier K_core := by
    intro x hx hle_cut
    obtain ⟨i, s_star, hs_Icc, hx_eq⟩ := hFindStrip x hx hle_cut
    let i_nxt : Fin s_cuts.length := ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ hN_pos⟩
    let s_lo : ℝ := s_cuts[i.val]'i.isLt
    let s_hi : ℝ :=
      if i.val + 1 < s_cuts.length then s_cuts[i_nxt.val]'i_nxt.isLt
      else s_cuts[0]'hN_pos + 8 * r₀
    have hlohi : s_lo < s_hi := hShi_gt_slo i
    have hx0_Icc : x 0 ∈ Set.Icc (-c_cut) c_cut := abs_le.mp hle_cut
    have hf_eq := hStripEval_f i (x 0) hx0_Icc s_star hs_Icc
    rw [← hx_eq] at hf_eq
    rw [hf_eq]
    refine hΨ_in_core i ((hMemSq1_iff _).mpr ⟨?_, ?_⟩)
    · rw [abs_le]
      exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith [hs_Icc.1]),
             (div_le_iff₀ (by linarith)).mpr (by linarith [hs_Icc.2])⟩
    · rw [abs_div, abs_of_pos hc_pos, div_le_one hc_pos]; exact hle_cut

  refine ⟨domTris, f, hPA_f, hInj_f, ?_, hCol_f, hCore_f, ?_, ?_⟩
  · 
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rcases le_total c_cut (|x 0|) with hge | hle
      · exact Or.inr ⟨x, ⟨hx, hge⟩, (hCol_f x hx hge).symm⟩
      · exact Or.inl (hCore_f x hx hle)
    · rintro y (hy_core | ⟨x, ⟨hx, hge⟩, rfl⟩)
      · rw [← hCar_norm, ← hUnion_strips] at hy_core
        obtain ⟨i_γ, hy_i⟩ := Set.mem_iUnion.mp hy_core
        let i : Fin s_cuts.length := ⟨i_γ.val, by omega⟩
        rw [← (hAl_spec i).2.2.2.2.1] at hy_i
        rcases hy_i with ⟨q, hq, rfl⟩
        obtain ⟨hq1_abs, hq2_abs⟩ := (hMemSq1_iff q).mp hq
        rcases abs_le.mp hq1_abs with ⟨hq1_lo, hq1_hi⟩
        rcases abs_le.mp hq2_abs with ⟨hq2_lo, hq2_hi⟩
        let i_nxt : Fin s_cuts.length := ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ hN_pos⟩
        let s_lo : ℝ := s_cuts[i.val]'i.isLt
        let s_hi : ℝ :=
          if i.val + 1 < s_cuts.length then s_cuts[i_nxt.val]'i_nxt.isLt
          else s_cuts[0]'hN_pos + 8 * r₀
        have hlohi : s_lo < s_hi := hShi_gt_slo i
        have hdiff_ne : s_hi - s_lo ≠ 0 := ne_of_gt (sub_pos.mpr hlohi)
        let x₀ : ℝ := c_cut * q.2
        let s : ℝ := ((1 - q.1) / 2) * s_lo + ((1 + q.1) / 2) * s_hi
        have hx₀_Icc : x₀ ∈ Set.Icc (-c_cut) c_cut :=
          ⟨by
            have h1 := mul_le_mul_of_nonneg_left hq2_lo (le_of_lt hc_pos)
            dsimp only [x₀]; linarith only [h1],
           mul_le_of_le_one_right (le_of_lt hc_pos) hq2_hi⟩
        have hs_Icc : s ∈ Set.Icc s_lo s_hi := by
          have h1 : (1 - (1 + q.1) / 2) * s_lo + ((1 + q.1) / 2) * s_hi ∈ Set.Icc s_lo s_hi :=
            hConvIcc ⟨le_rfl, le_of_lt hlohi⟩ ⟨le_of_lt hlohi, le_rfl⟩
              ⟨by linarith only [hq1_lo], by linarith only [hq1_hi]⟩
          convert h1 using 1; dsimp only [s]; ring
        refine ⟨sqTubePerimPt x₀ p r₀ s,
          hPerimPt_mem_dom s (le_trans (abs_le.mpr hx₀_Icc) (le_of_lt hc_lt)), ?_⟩
        rw [hStripEval_f i x₀ hx₀_Icc s hs_Icc]
        congr 1; ext
        · change (2 * (((1 - q.1) / 2) * s_lo + ((1 + q.1) / 2) * s_hi) - (s_lo + s_hi)) /
            (s_hi - s_lo) = q.1
          field_simp [hdiff_ne]; ring
        · change (c_cut * q.2) / c_cut = q.2
          exact mul_div_cancel_left₀ _ (ne_of_gt hc_pos)
      · exact ⟨x, hx, hCol_f x hx hge⟩
  · 
    intro i hi x₀ hx₀
    let i_nxt : Fin s_cuts.length := ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ hN_pos⟩
    let s_lo : ℝ := s_cuts[i.val]'i.isLt
    let s_hi : ℝ :=
      if i.val + 1 < s_cuts.length then s_cuts[i_nxt.val]'i_nxt.isLt
      else s_cuts[0]'hN_pos + 8 * r₀
    have hlohi : s_lo < s_hi := hShi_gt_slo i
    have hdiff_ne : s_hi - s_lo ≠ 0 := ne_of_gt (sub_pos.mpr hlohi)
    have hq2_Icc : x₀ / c_cut ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨(le_div_iff₀ hc_pos).mpr (by linarith [hx₀.1]),
       (div_le_one hc_pos).mpr hx₀.2⟩
    rw [hStripEval_f i x₀ hx₀ s_lo ⟨le_rfl, le_of_lt hlohi⟩]
    have hq1 : (2 * s_lo - (s_lo + s_hi)) / (s_hi - s_lo) = -1 := by
      field_simp [hdiff_ne]; ring
    rw [hq1, ((hAl_spec i).2.2.2.2.2.2.2.1 (x₀ / c_cut) hq2_Icc).2,
        ← (hArcEval_props ⟨i.val, hi⟩).2.2.2.1]
    exact Set.mem_image_of_mem _ ⟨by linarith [hq2_Icc.1], by linarith [hq2_Icc.2]⟩
  · 
    rintro i hi i_nxt s_lo s_hi γ_L γ_R x ⟨x₀, hx₀, s, hs, rfl⟩
    let i_γ : Fin γs.length := ⟨i.val, hi⟩
    let i_nxt_γ : Fin γs.length := ⟨(i.val + 1) % γs.length, Nat.mod_lt _ hγ_pos⟩
    have hγR_eq : γs[i_nxt_γ.val]'i_nxt_γ.isLt = γ_R := by
      simp only [γ_R, i_nxt_γ, i_nxt, hLen_eq]
    have hlohi : s_lo < s_hi := hShi_gt_slo i
    have hdiff_pos : 0 < s_hi - s_lo := sub_pos.mpr hlohi
    have hdiff_ne : s_hi - s_lo ≠ 0 := ne_of_gt hdiff_pos
    let q₁ : ℝ := (2 * s - (s_lo + s_hi)) / (s_hi - s_lo)
    let q₂ : ℝ := x₀ / c_cut
    have hq₂_Icc : q₂ ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨(le_div_iff₀ hc_pos).mpr (by linarith [hx₀.1]),
       (div_le_one hc_pos).mpr hx₀.2⟩
    have hf_val : f (sqTubePerimPt x₀ p r₀ s) = Ψ_al i (q₁, q₂) :=
      hStripEval_f i x₀ hx₀ s hs
    obtain ⟨_, _, hCont_Ψi, _, _, _, _, hSides_i, hEnds_i⟩ := hAl_spec i
    rcases eq_or_lt_of_le hs.1 with hs_eq_lo | hgt_lo
    · left; left
      rw [hf_val]
      have hq1_m1 : q₁ = -1 := by
        dsimp only [q₁]; rw [← hs_eq_lo]; field_simp [hdiff_ne]; ring
      rw [hq1_m1, (hSides_i q₂ hq₂_Icc).2, ← (hArcEval_props i_γ).2.2.2.1]
      exact Set.mem_image_of_mem _ ⟨by linarith [hq₂_Icc.1], by linarith [hq₂_Icc.2]⟩
    · rcases eq_or_lt_of_le hs.2 with hs_eq_hi | hlt_hi
      · left; right
        rw [hf_val]
        have hq1_p1 : q₁ = 1 := by
          dsimp only [q₁]; rw [hs_eq_hi]; field_simp [hdiff_ne]; ring
        rw [hq1_p1, (hSides_i q₂ hq₂_Icc).1, ← hγR_eq, ← (hArcEval_props i_nxt_γ).2.2.2.1]
        exact Set.mem_image_of_mem _ ⟨by linarith [hq₂_Icc.1], by linarith [hq₂_Icc.2]⟩
      · right
        have hq₁_abs : |q₁| < 1 := abs_lt.mpr
          ⟨(lt_div_iff₀ hdiff_pos).mpr (by linarith),
           (div_lt_iff₀ hdiff_pos).mpr (by linarith)⟩
        let w : ℝ → ℝ × ℝ := fun t => (t * q₁, (1 - t) + t * q₂)
        let α : ℝ → R3 := fun t => Ψ_al i (w t)
        have hw_Cont : Continuous w :=
          (continuous_id.mul continuous_const).prodMk
            ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const))
        have hw_Maps : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            w t ∈ closedSquare2 1 ∧ |(w t).1| < 1 := by
          intro t ⟨ht0, ht1⟩
          have hw1 : |t * q₁| < 1 := by
            rw [abs_mul, abs_of_nonneg ht0]
            exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht1) hq₁_abs
          have hw2 : |(1 - t) + t * q₂| ≤ 1 := by
            have hw2_Icc : (1 - t) * 1 + t * q₂ ∈ Set.Icc (-1 : ℝ) 1 :=
              hConvIcc ⟨by norm_num, le_rfl⟩ hq₂_Icc ⟨ht0, ht1⟩
            rw [mul_one] at hw2_Icc
            exact abs_le.mpr hw2_Icc
          exact ⟨(hMemSq1_iff _).mpr ⟨le_of_lt hw1, hw2⟩, hw1⟩
        refine ⟨α, hCont_Ψi.comp hw_Cont.continuousOn (fun t ht => (hw_Maps t ht).1), ?_, ?_, ?_⟩
        · change Ψ_al i (0 * q₁, (1 - 0) + 0 * q₂) = β_top ((s_lo + s_hi) / 2)
          have h01 : Ψ_al i (0, 1) = β_top (((1 - (0 : ℝ)) / 2) * s_lo + ((1 + (0 : ℝ)) / 2) * s_hi) :=
            (hEnds_i 0 ⟨by norm_num, by norm_num⟩).2
          have harg1 : ((0 : ℝ) * q₁, (1 - (0 : ℝ)) + 0 * q₂) = (0, 1) := by ext <;> ring
          have harg2 : ((1 - (0 : ℝ)) / 2) * s_lo + ((1 + (0 : ℝ)) / 2) * s_hi = (s_lo + s_hi) / 2 := by ring
          rw [harg1, h01, harg2]
        · change Ψ_al i (1 * q₁, (1 - 1) + 1 * q₂) = f (sqTubePerimPt x₀ p r₀ s)
          have harg1 : ((1 : ℝ) * q₁, (1 - (1 : ℝ)) + 1 * q₂) = (q₁, q₂) := by ext <;> ring
          rw [harg1, hf_val]
        · intro t ht
          obtain ⟨hwt_sq, hwt1_lt⟩ := hw_Maps t ht
          refine ⟨hΨ_in_core i hwt_sq, ?_⟩
          rw [Set.mem_iUnion]
          rintro ⟨j, hy_j⟩
          by_cases hj_L : j = i_γ
          · subst hj_L
            have h1 := (hΨ_side_preimage i hwt_sq).2 hy_j
            rw [h1, abs_neg, abs_one] at hwt1_lt; exact lt_irrefl 1 hwt1_lt
          · by_cases hj_R : j = i_nxt_γ
            · subst hj_R
              have h1 := (hΨ_side_preimage i hwt_sq).1 hy_j
              rw [h1, abs_one] at hwt1_lt; exact lt_irrefl 1 hwt1_lt
            · have hy_strip : Ψ_al i (w t) ∈
                  (fun v_w => ∑ v : Fin (n_st i_γ), v_w v • pos_st i_γ v) ''
                    surf2Carrier (n_st i_γ) (tris_st i_γ) := by
                rw [← (hAl_spec i).2.2.2.2.1]; exact Set.mem_image_of_mem _ hwt_sq
              exact Set.disjoint_left.mp
                ((hStrips i_γ).2.2.2.2.2 j hj_L hj_R) hy_strip hy_j


theorem sq_tube_cyl_tri_surf_zero_chi_and_seed (_hCut : CutSurfByPlanesProp)
    (_hPush : InjAffineTriSurfPushProp)
    (_hFrameChi : PlanarSquareFrameZeroChiProp) :
    SqTubeCylZeroChiProp ∧
    (∀ (c_cut c₁ : ℝ) (p : ℝ × ℝ) (r₀ : ℝ),
      0 < c_cut → c_cut < c₁ → 0 < r₀ →
      ∃ T_col₀ : List AnnTri3,
        IsOrientedTriSurf2 T_col₀ ∧
        annSurfCarrier T_col₀ =
          {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ c_cut ≤ |x 0|}) :=
by
  have hMk0 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]
  have hExtR3 : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hInnerMk : ∀ (a b c : ℝ) (u : R3),
      inner ℝ (BraidClosure.mkR3 a b c) u = a * u 0 + b * u 1 + c * u 2 := by
    intro a b c u
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3, mul_comm]
  let mkAff3 (a₀ a₁ a₂ : R3) (c₀ c₁ c₂ : ℝ) : R3 →ᵃ[ℝ] R3 :=
    ({ toFun := fun u : R3 =>
         BraidClosure.mkR3 (inner ℝ a₀ u) (inner ℝ a₁ u) (inner ℝ a₂ u)
       map_add' := fun u v => by
         ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right]
       map_smul' := fun r u => by
         ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_smul_right] }
      : R3 →ₗ[ℝ] R3).toAffineMap +
    AffineMap.const ℝ R3 (BraidClosure.mkR3 c₀ c₁ c₂)
  have hMkAff3 : ∀ (a₀ a₁ a₂ : R3) (c₀ c₁ c₂ : ℝ) (u : R3),
      mkAff3 a₀ a₁ a₂ c₀ c₁ c₂ u =
        BraidClosure.mkR3 (inner ℝ a₀ u + c₀) (inner ℝ a₁ u + c₁) (inner ℝ a₂ u + c₂) := by
    intro a₀ a₁ a₂ c₀ c₁ c₂ u
    ext i; fin_cases i <;> simp [mkAff3, BraidClosure.mkR3]

  constructor
  · 
    intro x_lo x_hi p r₀ T_cyl hx_lt hr₀ hOri_cyl hCar_cyl hBdry_cyl
    let flare1D : ℝ → ℝ → ℝ := fun d v => max (v - d) (min (2 * v) (v + d))
    let flare1DInv : ℝ → ℝ → ℝ := fun d w => min (w + d) (max (w / 2) (w - d))
    have hFlare_hi : ∀ {d v : ℝ}, 0 ≤ d → d ≤ v → flare1D d v = v + d := by
      intro d v hd hdv
      dsimp only [flare1D]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    have hFlare_mid : ∀ {d v : ℝ}, v ≤ d → -d ≤ v → flare1D d v = 2 * v := by
      intro d v hvd hndv
      dsimp only [flare1D]
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    have hFlare_lo : ∀ {d v : ℝ}, 0 ≤ d → v ≤ -d → flare1D d v = v - d := by
      intro d v hd hvnd
      dsimp only [flare1D]
      rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    have hFlareInv_hi : ∀ {d w : ℝ}, 0 ≤ d → 2 * d ≤ w → flare1DInv d w = w - d := by
      intro d w hd h2dw
      dsimp only [flare1DInv]
      rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    have hFlareInv_mid : ∀ {d w : ℝ}, w ≤ 2 * d → -2 * d ≤ w → flare1DInv d w = w / 2 := by
      intro d w hw2d hn2dw
      dsimp only [flare1DInv]
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    have hFlareInv_lo : ∀ {d w : ℝ}, 0 ≤ d → w ≤ -2 * d → flare1DInv d w = w + d := by
      intro d w hd hwn2d
      dsimp only [flare1DInv]
      rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    have hFlare_leftInv : ∀ {d : ℝ} (v : ℝ), 0 ≤ d → flare1DInv d (flare1D d v) = v := by
      intro d v hd
      rcases le_total d v with hdv | hvd
      · rw [hFlare_hi hd hdv, hFlareInv_hi hd (by linarith)]; ring
      · rcases le_total (-d) v with hndv | hvnd
        · rw [hFlare_mid hvd hndv, hFlareInv_mid (by linarith) (by linarith)]; ring
        · rw [hFlare_lo hd hvnd, hFlareInv_lo hd (by linarith)]; ring
    have hFlare_rightInv : ∀ {d : ℝ} (w : ℝ), 0 ≤ d → flare1D d (flare1DInv d w) = w := by
      intro d w hd
      rcases le_total (2 * d) w with h2dw | hw2d
      · rw [hFlareInv_hi hd h2dw, hFlare_hi hd (by linarith)]; ring
      · rcases le_total (-2 * d) w with hn2dw | hwn2d
        · rw [hFlareInv_mid hw2d hn2dw, hFlare_mid (by linarith) (by linarith)]; ring
        · rw [hFlareInv_lo hd hwn2d, hFlare_lo hd (by linarith)]; ring
    have hFlare_abs : ∀ {d : ℝ} (v : ℝ), 0 ≤ d →
        |flare1D d v| = min (2 * |v|) (|v| + d) := by
      intro d v hd
      rcases le_total 0 v with hv0 | hv0
      · rw [abs_of_nonneg hv0]
        rcases le_total d v with hdv | hvd
        · rw [hFlare_hi hd hdv, abs_of_nonneg (by linarith), min_eq_right (by linarith)]
        · rw [hFlare_mid hvd (by linarith), abs_of_nonneg (by linarith), min_eq_left (by linarith)]
      · rw [abs_of_nonpos hv0]
        rcases le_total (-d) v with hndv | hvnd
        · rw [hFlare_mid (by linarith) hndv, abs_of_nonpos (by linarith), min_eq_left (by linarith)]
          ring
        · rw [hFlare_lo hd hvnd, abs_of_nonpos (by linarith), min_eq_right (by linarith)]
          ring
    have hFlareInv_abs : ∀ {d : ℝ} (w : ℝ), 0 ≤ d →
        |flare1DInv d w| = max (|w| / 2) (|w| - d) := by
      intro d w hd
      rcases le_total 0 w with hw0 | hw0
      · rw [abs_of_nonneg hw0]
        rcases le_total (2 * d) w with h2dw | hw2d
        · rw [hFlareInv_hi hd h2dw, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
        · rw [hFlareInv_mid hw2d (by linarith), abs_of_nonneg (by linarith), max_eq_left (by linarith)]
      · rw [abs_of_nonpos hw0]
        rcases le_total (-2 * d) w with hn2dw | hwn2d
        · rw [hFlareInv_mid (by linarith) hn2dw, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
          ring
        · rw [hFlareInv_lo hd hwn2d, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
          ring
    have hFlare_max : ∀ {d v₁ v₂ : ℝ}, 0 ≤ d → d ≤ 1 →
        max (|v₁|) (|v₂|) = 1 → max (|flare1D d v₁|) (|flare1D d v₂|) = 1 + d := by
      intro d v₁ v₂ hd hd1 hmax
      have hv1 : |v₁| ≤ 1 := hmax ▸ le_max_left _ _
      have hv2 : |v₂| ≤ 1 := hmax ▸ le_max_right _ _
      rw [hFlare_abs v₁ hd, hFlare_abs v₂ hd]
      apply le_antisymm
      · exact max_le (le_trans (min_le_right _ _) (by linarith))
          (le_trans (min_le_right _ _) (by linarith))
      · rcases max_choice (|v₁|) (|v₂|) with h1 | h2
        · have hv1_eq : |v₁| = 1 := h1.symm.trans hmax
          rw [hv1_eq, min_eq_right (show 1 + d ≤ 2 * 1 by linarith)]
          exact le_max_left _ _
        · have hv2_eq : |v₂| = 1 := h2.symm.trans hmax
          rw [hv2_eq, min_eq_right (show 1 + d ≤ 2 * 1 by linarith)]
          exact le_max_right _ _
    have hFlareInv_max : ∀ {d w₁ w₂ : ℝ}, 0 ≤ d → d ≤ 1 →
        max (|w₁|) (|w₂|) = 1 + d → max (|flare1DInv d w₁|) (|flare1DInv d w₂|) = 1 := by
      intro d w₁ w₂ hd hd1 hmax
      have hw1 : |w₁| ≤ 1 + d := hmax ▸ le_max_left _ _
      have hw2 : |w₂| ≤ 1 + d := hmax ▸ le_max_right _ _
      rw [hFlareInv_abs w₁ hd, hFlareInv_abs w₂ hd]
      apply le_antisymm
      · exact max_le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith))
      · rcases max_choice (|w₁|) (|w₂|) with h1 | h2
        · have hw1_eq : |w₁| = 1 + d := h1.symm.trans hmax
          rw [hw1_eq]
          exact le_trans (by linarith [le_max_right ((1 + d) / 2) (1 + d - d)]) (le_max_left _ _)
        · have hw2_eq : |w₂| = 1 + d := h2.symm.trans hmax
          rw [hw2_eq]
          exact le_trans (by linarith [le_max_right ((1 + d) / 2) (1 + d - d)]) (le_max_right _ _)

    let dx : ℝ := x_hi - x_lo
    have hdx : 0 < dx := sub_pos.mpr hx_lt
    have hdx_ne : dx ≠ 0 := ne_of_gt hdx
    have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀
    let Cyl : Set R3 :=
      {u : R3 | x_lo ≤ u 0 ∧ u 0 ≤ x_hi ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀}
    let Bdr : Set R3 :=
      {u : R3 | (u 0 = x_lo ∨ u 0 = x_hi) ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀}
    let F : R3 → R3 := fun u =>
      let d := (u 0 - x_lo) / dx
      BraidClosure.mkR3 (2 + flare1D d ((u 1 - p.1) / r₀)) 0 (flare1D d ((u 2 - p.2) / r₀))
    let F_inv : R3 → R3 := fun w =>
      let d := max (|w 0 - 2|) (|w 2|) - 1
      BraidClosure.mkR3 (x_lo + d * dx)
        (p.1 + r₀ * flare1DInv d (w 0 - 2)) (p.2 + r₀ * flare1DInv d (w 2))

    have hRescaleMax : ∀ a b : ℝ, max (|a / r₀|) (|b / r₀|) = r₀⁻¹ * max (|a|) (|b|) := by
      intro a b
      rw [mul_max_of_nonneg (|a|) (|b|) (inv_nonneg.mpr (le_of_lt hr₀))]
      have hdiv : ∀ t : ℝ, |t / r₀| = r₀⁻¹ * |t| := by
        intro t
        rw [abs_div, abs_of_pos hr₀, div_eq_inv_mul]
      rw [hdiv, hdiv]

    have hF_cyl : ∀ u ∈ Cyl,
        F u ∈ planarFrame 0 1 2 ∧
        max (|(F u) 0 - 2|) (|(F u) 2|) = 1 + (u 0 - x_lo) / dx ∧
        F_inv (F u) = u := by
      rintro u ⟨hu_lo, hu_hi, humax⟩
      let d := (u 0 - x_lo) / dx
      have hd0 : 0 ≤ d := div_nonneg (sub_nonneg.mpr hu_lo) (le_of_lt hdx)
      have hd1 : d ≤ 1 := (div_le_one hdx).mpr (by dsimp [dx]; linarith)
      have hv_max : max (|(u 1 - p.1) / r₀|) (|(u 2 - p.2) / r₀|) = 1 := by
        rw [hRescaleMax, humax, inv_mul_cancel₀ hr₀_ne]
      have hFu0 : (F u) 0 - 2 = flare1D d ((u 1 - p.1) / r₀) := by
        dsimp only [F]; rw [hMk0]; ring
      have hFu1 : (F u) 1 = 0 := by dsimp only [F]; rw [hMk1]
      have hFu2 : (F u) 2 = flare1D d ((u 2 - p.2) / r₀) := by dsimp only [F]; rw [hMk2]
      have hFmax : max (|(F u) 0 - 2|) (|(F u) 2|) = 1 + d := by
        rw [hFu0, hFu2]
        exact hFlare_max hd0 hd1 hv_max
      refine ⟨⟨by linarith, by linarith, hFu1⟩, hFmax, ?_⟩
      have hd_rec : max (|(F u) 0 - 2|) (|(F u) 2|) - 1 = d := by linarith
      refine hExtR3 ?_ ?_ ?_
      · dsimp only [F_inv]; rw [hMk0, hd_rec]
        dsimp only [d, dx]; field_simp; ring
      · dsimp only [F_inv]; rw [hMk1, hd_rec, hFu0, hFlare_leftInv _ hd0]
        field_simp; ring
      · dsimp only [F_inv]; rw [hMk2, hd_rec, hFu2, hFlare_leftInv _ hd0]
        field_simp; ring

    have hFinv_frame : ∀ w ∈ planarFrame 0 1 2,
        F_inv w ∈ Cyl ∧
        (F_inv w) 0 = x_lo + (max (|w 0 - 2|) (|w 2|) - 1) * dx ∧
        F (F_inv w) = w := by
      rintro w ⟨hw_lo, hw_hi, hw1⟩
      let d := max (|w 0 - 2|) (|w 2|) - 1
      have hd0 : 0 ≤ d := by dsimp [d]; linarith
      have hd1 : d ≤ 1 := by dsimp [d]; linarith
      have hw_max : max (|w 0 - 2|) (|w 2|) = 1 + d := by dsimp [d]; ring
      let u := F_inv w
      have hu0 : u 0 = x_lo + d * dx := by dsimp only [u, F_inv]; rw [hMk0]
      have hu1 : u 1 = p.1 + r₀ * flare1DInv d (w 0 - 2) := by dsimp only [u, F_inv]; rw [hMk1]
      have hu2 : u 2 = p.2 + r₀ * flare1DInv d (w 2) := by dsimp only [u, F_inv]; rw [hMk2]
      have hu_lo : x_lo ≤ u 0 := by rw [hu0]; nlinarith
      have hu_hi : u 0 ≤ x_hi := by rw [hu0]; dsimp only [dx]; nlinarith
      have humax : max (|u 1 - p.1|) (|u 2 - p.2|) = r₀ := by
        rw [hu1, hu2]
        have h1 : |p.1 + r₀ * flare1DInv d (w 0 - 2) - p.1| =
            r₀ * |flare1DInv d (w 0 - 2)| := by
          rw [add_sub_cancel_left, abs_mul, abs_of_pos hr₀]
        have h2 : |p.2 + r₀ * flare1DInv d (w 2) - p.2| =
            r₀ * |flare1DInv d (w 2)| := by
          rw [add_sub_cancel_left, abs_mul, abs_of_pos hr₀]
        rw [h1, h2, ← mul_max_of_nonneg _ _ (le_of_lt hr₀), hFlareInv_max hd0 hd1 hw_max, mul_one]
      have hd_u : (u 0 - x_lo) / dx = d := by
        rw [hu0]; field_simp; ring
      have hv1_u : (u 1 - p.1) / r₀ = flare1DInv d (w 0 - 2) := by
        rw [hu1]; field_simp; ring
      have hv2_u : (u 2 - p.2) / r₀ = flare1DInv d (w 2) := by
        rw [hu2]; field_simp; ring
      refine ⟨⟨hu_lo, hu_hi, humax⟩, hu0, hExtR3 ?_ ?_ ?_⟩
      · dsimp only [F]; rw [hMk0, hd_u, hv1_u, hFlare_rightInv _ hd0]; ring
      · dsimp only [F]; rw [hMk1]; exact hw1.symm
      · dsimp only [F]; rw [hMk2, hd_u, hv2_u, hFlare_rightInv _ hd0]

    have hInj_F : Set.InjOn F Cyl := by
      intro u₁ hu₁ u₂ hu₂ hEq
      calc u₁ = F_inv (F u₁) := (hF_cyl u₁ hu₁).2.2.symm
        _ = F_inv (F u₂) := by rw [hEq]
        _ = u₂ := (hF_cyl u₂ hu₂).2.2

    have hImg_Cyl : F '' Cyl = planarFrame 0 1 2 := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact (hF_cyl u hu).1
      · intro hw
        exact ⟨F_inv w, (hFinv_frame w hw).1, (hFinv_frame w hw).2.2⟩

    have hImg_Bdr : F '' Bdr = planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 := by
      ext w
      constructor
      · rintro ⟨u, ⟨hu_ends, humax⟩, rfl⟩
        have hu_cyl : u ∈ Cyl := by
          rcases hu_ends with h0 | h0 <;> exact ⟨by linarith, by linarith, humax⟩
        obtain ⟨hFu_fr, hFu_max, _⟩ := hF_cyl u hu_cyl
        rcases hu_ends with h0 | h0
        · left
          refine ⟨?_, hFu_fr.2.2⟩
          rw [hFu_max, h0, sub_self, zero_div, add_zero]
        · right
          refine ⟨?_, hFu_fr.2.2⟩
          rw [hFu_max, h0]
          dsimp only [dx]
          rw [div_self hdx_ne]
          norm_num
      · intro hw
        rcases hw with ⟨hw_m1, hw1⟩ | ⟨hw_m2, hw1⟩
        · have hw_fr : w ∈ planarFrame 0 1 2 := ⟨by linarith, by linarith, hw1⟩
          obtain ⟨hu_cyl, hu0, hF_eq⟩ := hFinv_frame w hw_fr
          refine ⟨F_inv w, ⟨Or.inl ?_, hu_cyl.2.2⟩, hF_eq⟩
          rw [hu0, hw_m1]; ring
        · have hw_fr : w ∈ planarFrame 0 1 2 := ⟨by linarith, by linarith, hw1⟩
          obtain ⟨hu_cyl, hu0, hF_eq⟩ := hFinv_frame w hw_fr
          refine ⟨F_inv w, ⟨Or.inr ?_, hu_cyl.2.2⟩, hF_eq⟩
          rw [hu0, hw_m2]; dsimp only [dx]; ring

    let P1m : R3 × ℝ := (BraidClosure.mkR3 (-r₀) dx 0, dx * p.1 - r₀ * x_lo)
    let P1p : R3 × ℝ := (BraidClosure.mkR3 r₀ dx 0, dx * p.1 + r₀ * x_lo)
    let P2m : R3 × ℝ := (BraidClosure.mkR3 (-r₀) 0 dx, dx * p.2 - r₀ * x_lo)
    let P2p : R3 × ℝ := (BraidClosure.mkR3 r₀ 0 dx, dx * p.2 + r₀ * x_lo)
    let fourPlanes : List (R3 × ℝ) := [P1m, P1p, P2m, P2p]

    obtain ⟨_, hOri_cut, hCar_cut, hBdry_cut, hChi_cut, _, hSign_cut⟩ :=
      _hCut fourPlanes T_cyl hOri_cyl
    let T_cut := cutSurfByPlanes fourPlanes T_cyl
    have hCar_cut_eq : annSurfCarrier T_cut = Cyl := hCar_cut.trans hCar_cyl
    have hBdry_cut_eq : annBdryCarrier T_cut = Bdr := hBdry_cut.trans hBdry_cyl

    have hCoordBranch : ∀ (S : Set R3) (j : Fin 3) (pj : ℝ),
        (∀ u ∈ S, x_lo ≤ u 0) →
        ((∀ u ∈ S, -r₀ * u 0 + dx * u j ≤ dx * pj - r₀ * x_lo) ∨
         (∀ u ∈ S, dx * pj - r₀ * x_lo ≤ -r₀ * u 0 + dx * u j)) →
        ((∀ u ∈ S, r₀ * u 0 + dx * u j ≤ dx * pj + r₀ * x_lo) ∨
         (∀ u ∈ S, dx * pj + r₀ * x_lo ≤ r₀ * u 0 + dx * u j)) →
        ∃ (c₀ cj cc : ℝ), ∀ u ∈ S,
          flare1D ((u 0 - x_lo) / dx) ((u j - pj) / r₀) = c₀ * u 0 + cj * u j + cc := by
      intro S j pj hS_lo hSm hSp
      have hrdx : 0 < r₀ * dx := mul_pos hr₀ hdx
      rcases hSm with hm_le | hm_ge
      · rcases hSp with hp_le | hp_ge
        · refine ⟨-dx⁻¹, r₀⁻¹, -r₀⁻¹ * pj + dx⁻¹ * x_lo, fun u hu => ?_⟩
          have hd0 : 0 ≤ (u 0 - x_lo) / dx := div_nonneg (sub_nonneg.mpr (hS_lo u hu)) (le_of_lt hdx)
          have hnum : (u j - pj) * dx + (u 0 - x_lo) * r₀ ≤ 0 := by linarith [hp_le u hu]
          have hdiv : ((u j - pj) * dx + (u 0 - x_lo) * r₀) / (r₀ * dx) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hrdx)
          have hid : ((u j - pj) * dx + (u 0 - x_lo) * r₀) / (r₀ * dx) =
              (u j - pj) / r₀ + (u 0 - x_lo) / dx := by field_simp
          have hle_nd : (u j - pj) / r₀ ≤ -((u 0 - x_lo) / dx) := by linarith
          rw [hFlare_lo hd0 hle_nd]
          field_simp
          ring
        · refine ⟨0, 2 * r₀⁻¹, -2 * r₀⁻¹ * pj, fun u hu => ?_⟩
          have hle_d : (u j - pj) / r₀ ≤ (u 0 - x_lo) / dx := by
            rw [div_le_div_iff₀ hr₀ hdx]
            linarith [hm_le u hu]
          have hnum : 0 ≤ (u j - pj) * dx + (u 0 - x_lo) * r₀ := by linarith [hp_ge u hu]
          have hdiv : 0 ≤ ((u j - pj) * dx + (u 0 - x_lo) * r₀) / (r₀ * dx) :=
            div_nonneg hnum (le_of_lt hrdx)
          have hid : ((u j - pj) * dx + (u 0 - x_lo) * r₀) / (r₀ * dx) =
              (u j - pj) / r₀ + (u 0 - x_lo) / dx := by field_simp
          have hge_nd : -((u 0 - x_lo) / dx) ≤ (u j - pj) / r₀ := by linarith
          rw [hFlare_mid hle_d hge_nd]
          field_simp
          ring
      · refine ⟨dx⁻¹, r₀⁻¹, -r₀⁻¹ * pj - dx⁻¹ * x_lo, fun u hu => ?_⟩
        have hd0 : 0 ≤ (u 0 - x_lo) / dx := div_nonneg (sub_nonneg.mpr (hS_lo u hu)) (le_of_lt hdx)
        have hge_d : (u 0 - x_lo) / dx ≤ (u j - pj) / r₀ := by
          rw [div_le_div_iff₀ hdx hr₀]
          linarith [hm_ge u hu]
        rw [hFlare_hi hd0 hge_d]
        field_simp
        ring

    have hTriAff : ∀ t' ∈ T_cut, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn F A (annTriSet t') := by
      intro t' ht'
      have hSubCyl : ∀ u ∈ annTriSet t', x_lo ≤ u 0 := by
        intro u hu
        have hu_car : u ∈ annSurfCarrier T_cut := ⟨t', ht', hu⟩
        rw [hCar_cut_eq] at hu_car
        exact hu_car.1
      have hS1m := hSign_cut t' ht' P1m (by simp [fourPlanes])
      have hS1p := hSign_cut t' ht' P1p (by simp [fourPlanes])
      have hS2m := hSign_cut t' ht' P2m (by simp [fourPlanes])
      have hS2p := hSign_cut t' ht' P2p (by simp [fourPlanes])
      simp only [P1m, P1p, P2m, P2p, hInnerMk, zero_mul, add_zero] at hS1m hS1p hS2m hS2p
      obtain ⟨b0, b1, bc, hb⟩ := hCoordBranch (annTriSet t') 1 p.1 hSubCyl hS1m hS1p
      obtain ⟨d0, d2, dc, hd⟩ := hCoordBranch (annTriSet t') 2 p.2 hSubCyl hS2m hS2p
      refine ⟨mkAff3 (BraidClosure.mkR3 b0 b1 0) 0 (BraidClosure.mkR3 d0 0 d2)
        (2 + bc) 0 dc, fun u hu => ?_⟩
      rw [hMkAff3]
      simp only [F, hInnerMk, inner_zero_left, zero_mul, add_zero]
      rw [hb u hu, hd u hu]
      refine hExtR3 ?_ ?_ ?_
      · simp [BraidClosure.mkR3]; ring
      · simp [BraidClosure.mkR3]
      · simp [BraidClosure.mkR3]

    have hInj_cut : Set.InjOn F (annSurfCarrier T_cut) := by
      rw [hCar_cut_eq]
      exact hInj_F

    obtain ⟨hOri_fr, hCar_fr, hBdry_fr, hChi_fr⟩ :=
      _hPush.2 T_cut F hOri_cut hInj_cut hTriAff
    let T_frame := T_cut.map (fun t => (F t.1, F t.2.1, F t.2.2))
    have hCar_fr_eq : annSurfCarrier T_frame = planarFrame 0 1 2 := by
      rw [hCar_fr, hCar_cut_eq, hImg_Cyl]
    have hBdry_fr_eq : annBdryCarrier T_frame = planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 := by
      rw [hBdry_fr, hBdry_cut_eq, hImg_Bdr]
    have hChi_zero : annNegTwoChi T_frame = 0 :=
      _hFrameChi 0 1 2 T_frame zero_lt_one one_lt_two hOri_fr hCar_fr_eq hBdry_fr_eq
    exact hChi_cut.symm.trans (hChi_fr.symm.trans hChi_zero)

  · 
    have hMemSurfVerts : ∀ (K : List AnnTri3) (v : R3),
        v ∈ annSurfVerts K ↔ ∃ t ∈ K, v ∈ ([t.1, t.2.1, t.2.2] : List R3) := by
      intro K v
      unfold annSurfVerts
      rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]

    have hBary3_iff : ∀ (p₀ p₁ p₂ y : R3),
        y ∈ annTriSet (p₀, p₁, p₂) ↔
          ∃ a₀ a₁ a₂ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₀ + a₁ + a₂ = 1 ∧
            y = a₀ • p₀ + a₁ • p₁ + a₂ • p₂ := by
      intro p₀ p₁ p₂ y
      constructor
      · intro hy
        let B : Set R3 := {z : R3 | ∃ a₀ a₁ a₂ : ℝ,
          0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₀ + a₁ + a₂ = 1 ∧ z = a₀ • p₀ + a₁ • p₁ + a₂ • p₂}
        have hSub : ({p₀, p₁, p₂} : Set R3) ⊆ B := by
          intro z hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
          · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
          · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
        have hConv : Convex ℝ B := by
          intro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, hx_eq⟩
            z ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, hz_eq⟩ α β hα hβ hαβ
          refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂,
            add_nonneg (mul_nonneg hα ha₀) (mul_nonneg hβ hb₀),
            add_nonneg (mul_nonneg hα ha₁) (mul_nonneg hβ hb₁),
            add_nonneg (mul_nonneg hα ha₂) (mul_nonneg hβ hb₂),
            by linear_combination α * hsum_a + β * hsum_b + hαβ, ?_⟩
          rw [hx_eq, hz_eq]
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        exact convexHull_min hSub hConv hy
      · rintro ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, rfl⟩
        unfold annTriSet
        dsimp only
        have hp₀ : p₀ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have hp₁ : p₁ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have hp₂ : p₂ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have hConv := convex_convexHull ℝ ({p₀, p₁, p₂} : Set R3)
        by_cases hs : a₁ + a₂ = 0
        · have ha1_z : a₁ = 0 := by linarith
          have ha2_z : a₂ = 0 := by linarith
          have ha0_1 : a₀ = 1 := by linarith
          rw [ha0_1, ha1_z, ha2_z]
          simpa using hp₀
        · have hs_pos : 0 < a₁ + a₂ := lt_of_le_of_ne (add_nonneg ha₁ ha₂) (Ne.symm hs)
          let q : R3 := (a₁ / (a₁ + a₂)) • p₁ + (a₂ / (a₁ + a₂)) • p₂
          have hq : q ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
            hConv hp₁ hp₂ (div_nonneg ha₁ (le_of_lt hs_pos)) (div_nonneg ha₂ (le_of_lt hs_pos))
              (by field_simp)
          have hy_mem : a₀ • p₀ + (a₁ + a₂) • q ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
            hConv hp₀ hq ha₀ (le_of_lt hs_pos) (by linarith)
          have hEq : a₀ • p₀ + (a₁ + a₂) • q = a₀ • p₀ + a₁ • p₁ + a₂ • p₂ := by
            dsimp only [q]
            ext i
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp
            ring
          rwa [hEq] at hy_mem

    have hBary3_support : ∀ {S : Set R3} {p₀ p₁ p₂ y : R3} {a₀ a₁ a₂ : ℝ},
        0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a₂ → a₀ + a₁ + a₂ = 1 →
        y = a₀ • p₀ + a₁ • p₁ + a₂ • p₂ →
        (a₀ ≠ 0 → p₀ ∈ S) → (a₁ ≠ 0 → p₁ ∈ S) → (a₂ ≠ 0 → p₂ ∈ S) →
        y ∈ convexHull ℝ S := by
      intro S p₀ p₁ p₂ y a₀ a₁ a₂ ha₀ ha₁ ha₂ hsum hy hs₀ hs₁ hs₂
      have hS_ne : S.Nonempty := by
        by_cases h0 : a₀ = 0
        · by_cases h1 : a₁ = 0
          · have h2 : a₂ ≠ 0 := by linarith
            exact ⟨p₂, hs₂ h2⟩
          · exact ⟨p₁, hs₁ h1⟩
        · exact ⟨p₀, hs₀ h0⟩
      obtain ⟨q, hq⟩ := hS_ne
      let p₀' : R3 := if a₀ = 0 then q else p₀
      let p₁' : R3 := if a₁ = 0 then q else p₁
      let p₂' : R3 := if a₂ = 0 then q else p₂
      have hy' : y = a₀ • p₀' + a₁ • p₁' + a₂ • p₂' := by
        rw [hy]
        congr 1
        · congr 1
          · dsimp only [p₀']; split_ifs with h0 <;> simp [h0]
          · dsimp only [p₁']; split_ifs with h1 <;> simp [h1]
        · dsimp only [p₂']; split_ifs with h2 <;> simp [h2]
      have hy_tri : y ∈ annTriSet (p₀', p₁', p₂') :=
        (hBary3_iff p₀' p₁' p₂' y).mpr ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, hy'⟩
      refine convexHull_mono ?_ hy_tri
      intro z hz
      rcases hz with rfl | rfl | rfl
      · dsimp only [p₀']; split_ifs with h0; exact hq; exact hs₀ h0
      · dsimp only [p₁']; split_ifs with h1; exact hq; exact hs₁ h1
      · dsimp only [p₂']; split_ifs with h2; exact hq; exact hs₂ h2

    
    let ιZ : ℤ × ℤ × ℤ → R3 := fun q => BraidClosure.mkR3 (q.1 : ℝ) (q.2.1 : ℝ) (q.2.2 : ℝ)
    let ιTri : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → AnnTri3 :=
      fun t => (ιZ t.1, ιZ t.2.1, ιZ t.2.2)
    have hInj_ιZ : Function.Injective ιZ := by
      intro p₁ p₂ hEq
      have h0 : (p₁.1 : ℝ) = (p₂.1 : ℝ) := by
        simpa only [ιZ, hMk0] using congrArg (fun v : R3 => v 0) hEq
      have h1 : (p₁.2.1 : ℝ) = (p₂.2.1 : ℝ) := by
        simpa only [ιZ, hMk1] using congrArg (fun v : R3 => v 1) hEq
      have h2 : (p₁.2.2 : ℝ) = (p₂.2.2 : ℝ) := by
        simpa only [ιZ, hMk2] using congrArg (fun v : R3 => v 2) hEq
      exact Prod.ext (Int.cast_injective h0)
        (Prod.ext (Int.cast_injective h1) (Int.cast_injective h2))
    have hInj_ιTri : Function.Injective ιTri := by
      intro t₁ t₂ hEq
      exact Prod.ext (hInj_ιZ (congrArg Prod.fst hEq))
        (Prod.ext (hInj_ιZ (congrArg (fun x => x.2.1) hEq))
                  (hInj_ιZ (congrArg (fun x => x.2.2) hEq)))
    let ιEdge : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → R3 × R3 := fun e => (ιZ e.1, ιZ e.2)
    have hInj_ιEdge : Function.Injective ιEdge := by
      intro e₁ e₂ hEq
      exact Prod.ext (hInj_ιZ (congrArg Prod.fst hEq)) (hInj_ιZ (congrArg Prod.snd hEq))

    let dotZ : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℤ :=
      fun w p => w.1 * p.1 + w.2.1 * p.2.1 + w.2.2 * p.2.2
    let subZ : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) :=
      fun a b => (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
    let crossZ : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) :=
      fun u v => (u.2.1 * v.2.2 - u.2.2 * v.2.1,
                  u.2.2 * v.1 - u.1 * v.2.2,
                  u.1 * v.2.1 - u.2.1 * v.1)
    let unitSqCylTrisZ : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
      [((-1, 1, -1), (-1, 1, 1), (1, 1, 1)),
       ((-1, 1, -1), (1, 1, 1), (1, 1, -1)),
       ((-1, 1, 1), (-1, -1, 1), (1, -1, 1)),
       ((-1, 1, 1), (1, -1, 1), (1, 1, 1)),
       ((-1, -1, 1), (-1, -1, -1), (1, -1, -1)),
       ((-1, -1, 1), (1, -1, -1), (1, -1, 1)),
       ((-1, -1, -1), (-1, 1, -1), (1, 1, -1)),
       ((-1, -1, -1), (1, 1, -1), (1, -1, -1))]
    let dirEdgesZ : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) →
        List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
      fun K => K.flatMap fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
    let sepPt1 : List (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℤ → (ℤ × ℤ × ℤ) → Bool :=
      fun V₂ w β p => if p ∈ V₂ then decide (dotZ w p = β) else decide (dotZ w p < β)
    let sepPt2 : List (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℤ → (ℤ × ℤ × ℤ) → Bool :=
      fun V₁ w β q => if q ∈ V₁ then decide (dotZ w q = β) else decide (β < dotZ w q)
    let validSepZ : ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) →
        ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → ((ℤ × ℤ × ℤ) × ℤ) → Bool :=
      fun t₁ t₂ wb =>
        let V₁ : List (ℤ × ℤ × ℤ) := [t₁.1, t₁.2.1, t₁.2.2]
        let V₂ : List (ℤ × ℤ × ℤ) := [t₂.1, t₂.2.1, t₂.2.2]
        sepPt1 V₂ wb.1 wb.2 t₁.1 && sepPt1 V₂ wb.1 wb.2 t₁.2.1 && sepPt1 V₂ wb.1 wb.2 t₁.2.2 &&
        sepPt2 V₁ wb.1 wb.2 t₂.1 && sepPt2 V₁ wb.1 wb.2 t₂.2.1 && sepPt2 V₁ wb.1 wb.2 t₂.2.2
    let baseSepZ : List ((ℤ × ℤ × ℤ) × ℤ) :=
      [((1, 0, -1), 0), ((0, -1, 0), 0), ((0, -1, 1), 0),
       ((-1, -2, 2), 1), ((-1, -1, 2), 0), ((-1, -1, 2), 1)]
    let rotSepZ : List ((ℤ × ℤ × ℤ) × ℤ) :=
      baseSepZ.flatMap fun wb =>
        let w := wb.1; let b := wb.2
        [(w, b),
         ((w.1, -w.2.2, w.2.1), b),
         ((w.1, -w.2.1, -w.2.2), b),
         ((w.1, w.2.2, -w.2.1), b)]
    let sepBankZ : List ((ℤ × ℤ × ℤ) × ℤ) :=
      rotSepZ ++ rotSepZ.map (fun wb => ((-wb.1.1, -wb.1.2.1, -wb.1.2.2), -wb.2))
    let vertsZ : List (ℤ × ℤ × ℤ) :=
      [(-1, 1, -1), (-1, 1, 1), (-1, -1, 1), (-1, -1, -1),
       (1, 1, -1), (1, 1, 1), (1, -1, 1), (1, -1, -1)]
    let fanChainZ : (ℤ × ℤ × ℤ) → List (ℤ × ℤ × ℤ) := fun q =>
      if q = (-1, 1, -1) then [(-1, 1, 1), (1, 1, 1), (1, 1, -1), (-1, -1, -1)]
      else if q = (-1, 1, 1) then [(-1, -1, 1), (1, -1, 1), (1, 1, 1), (-1, 1, -1)]
      else if q = (-1, -1, 1) then [(-1, -1, -1), (1, -1, -1), (1, -1, 1), (-1, 1, 1)]
      else if q = (-1, -1, -1) then [(-1, 1, -1), (1, 1, -1), (1, -1, -1), (-1, -1, 1)]
      else if q = (1, 1, -1) then [(1, -1, -1), (-1, -1, -1), (-1, 1, -1), (1, 1, 1)]
      else if q = (1, 1, 1) then [(1, 1, -1), (-1, 1, -1), (-1, 1, 1), (1, -1, 1)]
      else if q = (1, -1, 1) then [(1, 1, 1), (-1, 1, 1), (-1, -1, 1), (1, -1, -1)]
      else [(1, -1, 1), (-1, -1, 1), (-1, -1, -1), (1, 1, -1)]
    let adjPairs4 : List (ℤ × ℤ × ℤ) → List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))
      | [a, b, c, d] => [(a, b), (b, c), (c, d)]
      | _ => []
    let linkArrowsZ : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) →
        (ℤ × ℤ × ℤ) → List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
      fun K v => K.filterMap fun t =>
        if v = t.1 then some (t.2.1, t.2.2)
        else if v = t.2.1 then some (t.2.2, t.1)
        else if v = t.2.2 then some (t.1, t.2.1)
        else none

    have hZ_nodup : unitSqCylTrisZ.Nodup := by decide
    have hZ_edges_nodup : (dirEdgesZ unitSqCylTrisZ).Nodup := by decide
    have hZ_cross_b : unitSqCylTrisZ.all
        (fun t => decide (crossZ (subZ t.2.1 t.1) (subZ t.2.2 t.1) ≠ (0, 0, 0))) = true := by
      decide
    have hZ_cross : ∀ t ∈ unitSqCylTrisZ,
        crossZ (subZ t.2.1 t.1) (subZ t.2.2 t.1) ≠ (0, 0, 0) := by
      intro t ht
      exact of_decide_eq_true (List.all_eq_true.mp hZ_cross_b t ht)
    have hZ_in_verts_b : unitSqCylTrisZ.all
        (fun t => decide (t.1 ∈ vertsZ ∧ t.2.1 ∈ vertsZ ∧ t.2.2 ∈ vertsZ)) = true := by
      decide
    have hZ_in_verts : ∀ t ∈ unitSqCylTrisZ,
        t.1 ∈ vertsZ ∧ t.2.1 ∈ vertsZ ∧ t.2.2 ∈ vertsZ := by
      intro t ht
      exact of_decide_eq_true (List.all_eq_true.mp hZ_in_verts_b t ht)
    have hZ_coords_b : vertsZ.all (fun q =>
        decide ((q.1 = -1 ∨ q.1 = 1) ∧ (q.2.1 = -1 ∨ q.2.1 = 1) ∧ (q.2.2 = -1 ∨ q.2.2 = 1))) =
        true := by
      decide
    have hZ_coords : ∀ q ∈ vertsZ,
        (q.1 = -1 ∨ q.1 = 1) ∧ (q.2.1 = -1 ∨ q.2.1 = 1) ∧ (q.2.2 = -1 ∨ q.2.2 = 1) := by
      intro q hq
      exact of_decide_eq_true (List.all_eq_true.mp hZ_coords_b q hq)
    have hZ_walls_b : unitSqCylTrisZ.all (fun t =>
        decide ((t.1.2.1 = 1 ∧ t.2.1.2.1 = 1 ∧ t.2.2.2.1 = 1) ∨
                (t.1.2.1 = -1 ∧ t.2.1.2.1 = -1 ∧ t.2.2.2.1 = -1) ∨
                (t.1.2.2 = 1 ∧ t.2.1.2.2 = 1 ∧ t.2.2.2.2 = 1) ∨
                (t.1.2.2 = -1 ∧ t.2.1.2.2 = -1 ∧ t.2.2.2.2 = -1))) = true := by
      decide
    have hZ_walls : ∀ t ∈ unitSqCylTrisZ,
        (t.1.2.1 = 1 ∧ t.2.1.2.1 = 1 ∧ t.2.2.2.1 = 1) ∨
        (t.1.2.1 = -1 ∧ t.2.1.2.1 = -1 ∧ t.2.2.2.1 = -1) ∨
        (t.1.2.2 = 1 ∧ t.2.1.2.2 = 1 ∧ t.2.2.2.2 = 1) ∨
        (t.1.2.2 = -1 ∧ t.2.1.2.2 = -1 ∧ t.2.2.2.2 = -1) := by
      intro t ht
      exact of_decide_eq_true (List.all_eq_true.mp hZ_walls_b t ht)
    have hZ_sep_b : unitSqCylTrisZ.all (fun t₁ =>
        unitSqCylTrisZ.all (fun t₂ =>
          decide (t₁ = t₂) || sepBankZ.any (fun wb => validSepZ t₁ t₂ wb))) = true := by
      decide
    have hZ_sep : ∀ t₁ ∈ unitSqCylTrisZ, ∀ t₂ ∈ unitSqCylTrisZ,
        t₁ = t₂ ∨ ∃ wb ∈ sepBankZ, validSepZ t₁ t₂ wb = true := by
      intro t₁ ht₁ t₂ ht₂
      have h12 := List.all_eq_true.mp (List.all_eq_true.mp hZ_sep_b t₁ ht₁) t₂ ht₂
      rw [Bool.or_eq_true] at h12
      rcases h12 with heq | hany
      · exact Or.inl (of_decide_eq_true heq)
      · exact Or.inr (List.any_eq_true.mp hany)
    have hZ_fans_b : vertsZ.all (fun q =>
        let fc := fanChainZ q
        let lk := linkArrowsZ unitSqCylTrisZ q
        let adj := adjPairs4 fc
        decide fc.Nodup &&
        decide (q ∉ fc) &&
        decide (fc.length = 4) &&
        decide lk.Nodup &&
        decide adj.Nodup &&
        lk.all (fun e => decide (e ∈ adj)) &&
        adj.all (fun e => decide (e ∈ lk))) = true := by
      decide
    have hZ_fans : ∀ q ∈ vertsZ,
        (fanChainZ q).Nodup ∧
        q ∉ fanChainZ q ∧
        (fanChainZ q).length = 4 ∧
        (linkArrowsZ unitSqCylTrisZ q).Nodup ∧
        (adjPairs4 (fanChainZ q)).Nodup ∧
        (∀ e ∈ linkArrowsZ unitSqCylTrisZ q, e ∈ adjPairs4 (fanChainZ q)) ∧
        (∀ e ∈ adjPairs4 (fanChainZ q), e ∈ linkArrowsZ unitSqCylTrisZ q) := by
      intro q hq
      have h := List.all_eq_true.mp hZ_fans_b q hq
      dsimp only at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

    let unitSqCylTris : List AnnTri3 := unitSqCylTrisZ.map ιTri

    have hUnit_ori : IsOrientedTriSurf2 unitSqCylTris := by
      refine ⟨hZ_nodup.map hInj_ιTri, ?_, ?_, ?_, ?_⟩
      · 
        have hEqEdges : annDirEdges unitSqCylTris = (dirEdgesZ unitSqCylTrisZ).map ιEdge := by
          dsimp only [annDirEdges, unitSqCylTris, dirEdgesZ, ιTri, ιEdge]
          rw [List.flatMap_map, List.map_flatMap]
          rfl
        rw [hEqEdges]
        exact hZ_edges_nodup.map hInj_ιEdge
      · 
        intro t ht
        rcases List.mem_map.mp ht with ⟨tz, htz, rfl⟩
        intro hColl
        have hmem_a : ιZ tz.1 ∈ ({ιZ tz.1, ιZ tz.2.1, ιZ tz.2.2} : Set R3) := by simp
        rw [collinear_iff_of_mem hmem_a] at hColl
        obtain ⟨v, hv⟩ := hColl
        obtain ⟨r₁, hr₁⟩ := hv (ιZ tz.2.1) (by simp)
        obtain ⟨r₂, hr₂⟩ := hv (ιZ tz.2.2) (by simp)
        have hb0 : (tz.2.1.1 : ℝ) - (tz.1.1 : ℝ) = r₁ * v 0 := by
          have := congrArg (fun x : R3 => x 0) hr₁
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ιZ, hMk0] at this
          linarith
        have hb1 : (tz.2.1.2.1 : ℝ) - (tz.1.2.1 : ℝ) = r₁ * v 1 := by
          have := congrArg (fun x : R3 => x 1) hr₁
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ιZ, hMk1] at this
          linarith
        have hb2 : (tz.2.1.2.2 : ℝ) - (tz.1.2.2 : ℝ) = r₁ * v 2 := by
          have := congrArg (fun x : R3 => x 2) hr₁
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ιZ, hMk2] at this
          linarith
        have hc0 : (tz.2.2.1 : ℝ) - (tz.1.1 : ℝ) = r₂ * v 0 := by
          have := congrArg (fun x : R3 => x 0) hr₂
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ιZ, hMk0] at this
          linarith
        have hc1 : (tz.2.2.2.1 : ℝ) - (tz.1.2.1 : ℝ) = r₂ * v 1 := by
          have := congrArg (fun x : R3 => x 1) hr₂
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ιZ, hMk1] at this
          linarith
        have hc2 : (tz.2.2.2.2 : ℝ) - (tz.1.2.2 : ℝ) = r₂ * v 2 := by
          have := congrArg (fun x : R3 => x 2) hr₂
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ιZ, hMk2] at this
          linarith
        let cr := crossZ (subZ tz.2.1 tz.1) (subZ tz.2.2 tz.1)
        have hcr0 : (cr.1 : ℝ) = 0 := by
          dsimp only [cr, crossZ, subZ]; push_cast
          calc ((tz.2.1.2.1 : ℝ) - tz.1.2.1) * ((tz.2.2.2.2 : ℝ) - tz.1.2.2) -
               ((tz.2.1.2.2 : ℝ) - tz.1.2.2) * ((tz.2.2.2.1 : ℝ) - tz.1.2.1)
              = (r₁ * v 1) * (r₂ * v 2) - (r₁ * v 2) * (r₂ * v 1) := by rw [hb1, hb2, hc1, hc2]
            _ = 0 := by ring
        have hcr1 : (cr.2.1 : ℝ) = 0 := by
          dsimp only [cr, crossZ, subZ]; push_cast
          calc ((tz.2.1.2.2 : ℝ) - tz.1.2.2) * ((tz.2.2.1 : ℝ) - tz.1.1) -
               ((tz.2.1.1 : ℝ) - tz.1.1) * ((tz.2.2.2.2 : ℝ) - tz.1.2.2)
              = (r₁ * v 2) * (r₂ * v 0) - (r₁ * v 0) * (r₂ * v 2) := by rw [hb0, hb2, hc0, hc2]
            _ = 0 := by ring
        have hcr2 : (cr.2.2 : ℝ) = 0 := by
          dsimp only [cr, crossZ, subZ]; push_cast
          calc ((tz.2.1.1 : ℝ) - tz.1.1) * ((tz.2.2.2.1 : ℝ) - tz.1.2.1) -
               ((tz.2.1.2.1 : ℝ) - tz.1.2.1) * ((tz.2.2.1 : ℝ) - tz.1.1)
              = (r₁ * v 0) * (r₂ * v 1) - (r₁ * v 1) * (r₂ * v 0) := by rw [hb0, hb1, hc0, hc1]
            _ = 0 := by ring
        have hcr_eq : cr = (0, 0, 0) := Prod.ext (by exact_mod_cast hcr0)
          (Prod.ext (by exact_mod_cast hcr1) (by exact_mod_cast hcr2))
        exact hZ_cross tz htz hcr_eq
      · 
        intro t₁ ht₁ t₂ ht₂
        apply Set.Subset.antisymm
        · rcases List.mem_map.mp ht₁ with ⟨tz₁, htz₁, rfl⟩
          rcases List.mem_map.mp ht₂ with ⟨tz₂, htz₂, rfl⟩
          rcases hZ_sep tz₁ htz₁ tz₂ htz₂ with rfl | ⟨⟨w, β⟩, _, hSep⟩
          · simp [annTriSet]
          · intro y ⟨hy₁, hy₂⟩
            simp only [validSepZ, Bool.and_eq_true] at hSep
            rcases hSep with ⟨⟨⟨⟨⟨hs10, hs11⟩, hs12⟩, hs20⟩, hs21⟩, hs22⟩
            let ell : R3 → ℝ := fun x => (w.1 : ℝ) * x 0 + (w.2.1 : ℝ) * x 1 + (w.2.2 : ℝ) * x 2
            have hell_ιZ : ∀ q : ℤ × ℤ × ℤ, ell (ιZ q) = (dotZ w q : ℝ) := by
              intro q
              dsimp only [ell, ιZ, dotZ]
              rw [hMk0, hMk1, hMk2]
              push_cast
              ring
            have hell_bary : ∀ (x₀ x₁ x₂ : R3) (c₀ c₁ c₂ : ℝ),
                ell (c₀ • x₀ + c₁ • x₁ + c₂ • x₂) =
                  c₀ * ell x₀ + c₁ * ell x₁ + c₂ * ell x₂ := by
              intro x₀ x₁ x₂ c₀ c₁ c₂
              dsimp only [ell]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            have hSep1_le : ∀ {V₂ : List (ℤ × ℤ × ℤ)} {p : ℤ × ℤ × ℤ},
                sepPt1 V₂ w β p = true →
                ell (ιZ p) ≤ (β : ℝ) ∧ (ell (ιZ p) = (β : ℝ) → p ∈ V₂) := by
              intro V₂ p hs
              rw [hell_ιZ]
              dsimp only [sepPt1] at hs
              by_cases hp : p ∈ V₂
              · rw [ite_eq_left hp, decide_eq_true_eq] at hs
                exact ⟨by exact_mod_cast le_of_eq hs, fun _ => hp⟩
              · rw [ite_eq_right hp, decide_eq_true_eq] at hs
                refine ⟨by exact_mod_cast le_of_lt hs, fun hEq => ?_⟩
                have hEqZ : dotZ w p = β := by exact_mod_cast hEq
                omega
            have hSep2_ge : ∀ {V₁ : List (ℤ × ℤ × ℤ)} {q : ℤ × ℤ × ℤ},
                sepPt2 V₁ w β q = true → (β : ℝ) ≤ ell (ιZ q) := by
              intro V₁ q hs
              rw [hell_ιZ]
              dsimp only [sepPt2] at hs
              by_cases hq : q ∈ V₁
              · rw [ite_eq_left hq, decide_eq_true_eq] at hs
                exact_mod_cast le_of_eq hs.symm
              · rw [ite_eq_right hq, decide_eq_true_eq] at hs
                exact_mod_cast le_of_lt hs
            obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, hy_a⟩ :=
              (hBary3_iff _ _ _ y).mp hy₁
            obtain ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, hy_b⟩ :=
              (hBary3_iff _ _ _ y).mp hy₂
            dsimp only [ιTri] at hy_a hy_b ⊢
            have hp0 := hSep1_le hs10
            have hp1 := hSep1_le hs11
            have hp2 := hSep1_le hs12
            have hq0 := hSep2_ge hs20
            have hq1 := hSep2_ge hs21
            have hq2 := hSep2_ge hs22
            have hell_ge : (β : ℝ) ≤ ell y := by
              calc (β : ℝ) = (b₀ + b₁ + b₂) * (β : ℝ) := by rw [hsum_b, one_mul]
                _ = b₀ * (β : ℝ) + b₁ * (β : ℝ) + b₂ * (β : ℝ) := by ring
                _ ≤ b₀ * ell (ιZ tz₂.1) + b₁ * ell (ιZ tz₂.2.1) + b₂ * ell (ιZ tz₂.2.2) :=
                    add_le_add
                      (add_le_add (mul_le_mul_of_nonneg_left hq0 hb₀)
                        (mul_le_mul_of_nonneg_left hq1 hb₁))
                      (mul_le_mul_of_nonneg_left hq2 hb₂)
                _ = ell y := by rw [hy_b, hell_bary]
            have hell_y_a : ell y =
                a₀ * ell (ιZ tz₁.1) + a₁ * ell (ιZ tz₁.2.1) + a₂ * ell (ιZ tz₁.2.2) := by
              rw [hy_a, hell_bary]
            have ha_sum_β : a₀ * (β : ℝ) + a₁ * (β : ℝ) + a₂ * (β : ℝ) = (β : ℝ) := by
              calc a₀ * (β : ℝ) + a₁ * (β : ℝ) + a₂ * (β : ℝ)
                  = (a₀ + a₁ + a₂) * (β : ℝ) := by ring
                _ = (β : ℝ) := by rw [hsum_a, one_mul]
            have ha0_le : a₀ * ell (ιZ tz₁.1) ≤ a₀ * (β : ℝ) :=
              mul_le_mul_of_nonneg_left hp0.1 ha₀
            have ha1_le : a₁ * ell (ιZ tz₁.2.1) ≤ a₁ * (β : ℝ) :=
              mul_le_mul_of_nonneg_left hp1.1 ha₁
            have ha2_le : a₂ * ell (ιZ tz₁.2.2) ≤ a₂ * (β : ℝ) :=
              mul_le_mul_of_nonneg_left hp2.1 ha₂
            have hMemInter : ∀ {p : ℤ × ℤ × ℤ},
                p ∈ ([tz₁.1, tz₁.2.1, tz₁.2.2] : List (ℤ × ℤ × ℤ)) →
                p ∈ ([tz₂.1, tz₂.2.1, tz₂.2.2] : List (ℤ × ℤ × ℤ)) →
                ιZ p ∈ ({ιZ tz₁.1, ιZ tz₁.2.1, ιZ tz₁.2.2} : Set R3) ∩
                  {ιZ tz₂.1, ιZ tz₂.2.1, ιZ tz₂.2.2} := by
              intro p hp_in1 hp_in2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_in1 hp_in2
              refine ⟨?_, ?_⟩
              · rcases hp_in1 with rfl | rfl | rfl <;> simp
              · rcases hp_in2 with rfl | rfl | rfl <;> simp
            refine hBary3_support ha₀ ha₁ ha₂ hsum_a hy_a (fun hne0 => ?_)
              (fun hne1 => ?_) (fun hne2 => ?_)
            · have hpos0 : 0 < a₀ := lt_of_le_of_ne ha₀ (Ne.symm hne0)
              have hEq0 : ell (ιZ tz₁.1) = (β : ℝ) := by
                rcases lt_or_eq_of_le hp0.1 with hlt | heq
                · exfalso
                  linarith [mul_lt_mul_of_pos_left hlt hpos0]
                · exact heq
              exact hMemInter (by simp) (hp0.2 hEq0)
            · have hpos1 : 0 < a₁ := lt_of_le_of_ne ha₁ (Ne.symm hne1)
              have hEq1 : ell (ιZ tz₁.2.1) = (β : ℝ) := by
                rcases lt_or_eq_of_le hp1.1 with hlt | heq
                · exfalso
                  linarith [mul_lt_mul_of_pos_left hlt hpos1]
                · exact heq
              exact hMemInter (by simp) (hp1.2 hEq1)
            · have hpos2 : 0 < a₂ := lt_of_le_of_ne ha₂ (Ne.symm hne2)
              have hEq2 : ell (ιZ tz₁.2.2) = (β : ℝ) := by
                rcases lt_or_eq_of_le hp2.1 with hlt | heq
                · exfalso
                  linarith [mul_lt_mul_of_pos_left hlt hpos2]
                · exact heq
              exact hMemInter (by simp) (hp2.2 hEq2)
        · exact Set.subset_inter
            (convexHull_mono Set.inter_subset_left)
            (convexHull_mono Set.inter_subset_right)
      · 
        intro v hv
        rcases (hMemSurfVerts unitSqCylTris v).mp hv with ⟨t, ht, hv_in⟩
        rcases List.mem_map.mp ht with ⟨tz, htz, rfl⟩
        obtain ⟨htz1, htz2, htz3⟩ := hZ_in_verts tz htz
        have hq_ex : ∃ q ∈ vertsZ, v = ιZ q := by
          simp only [ιTri, List.mem_cons, List.not_mem_nil, or_false] at hv_in
          rcases hv_in with rfl | rfl | rfl
          · exact ⟨tz.1, htz1, rfl⟩
          · exact ⟨tz.2.1, htz2, rfl⟩
          · exact ⟨tz.2.2, htz3, rfl⟩
        rcases hq_ex with ⟨q, hq_mem, rfl⟩
        have hLink_map : annLinkArrows unitSqCylTris (ιZ q) =
            (linkArrowsZ unitSqCylTrisZ q).map ιEdge := by
          dsimp only [annLinkArrows, unitSqCylTris, linkArrowsZ]
          rw [List.filterMap_map, List.map_filterMap]
          refine List.filterMap_congr fun tz _ => ?_
          dsimp only [ιTri, ιEdge, Function.comp_apply]
          by_cases h1 : q = tz.1
          · rw [ite_eq_left (@decide_eq_true (ιZ q = ιZ tz.1) (Classical.propDecidable _) (congrArg ιZ h1)),
                ite_eq_left h1]
            rfl
          · have hn1 : ¬ (@decide (ιZ q = ιZ tz.1) (Classical.propDecidable _) = true) :=
              Bool.eq_false_iff.mp (@decide_eq_false _ (Classical.propDecidable _)
                (fun h => h1 (hInj_ιZ h)))
            rw [ite_eq_right hn1, ite_eq_right h1]
            by_cases h2 : q = tz.2.1
            · rw [ite_eq_left (@decide_eq_true (ιZ q = ιZ tz.2.1) (Classical.propDecidable _) (congrArg ιZ h2)),
                  ite_eq_left h2]
              rfl
            · have hn2 : ¬ (@decide (ιZ q = ιZ tz.2.1) (Classical.propDecidable _) = true) :=
                Bool.eq_false_iff.mp (@decide_eq_false _ (Classical.propDecidable _)
                  (fun h => h2 (hInj_ιZ h)))
              rw [ite_eq_right hn2, ite_eq_right h2]
              by_cases h3 : q = tz.2.2
              · rw [ite_eq_left (@decide_eq_true (ιZ q = ιZ tz.2.2) (Classical.propDecidable _) (congrArg ιZ h3)),
                    ite_eq_left h3]
                rfl
              · have hn3 : ¬ (@decide (ιZ q = ιZ tz.2.2) (Classical.propDecidable _) = true) :=
                  Bool.eq_false_iff.mp (@decide_eq_false _ (Classical.propDecidable _)
                    (fun h => h3 (hInj_ιZ h)))
                rw [ite_eq_right hn3, ite_eq_right h3]
                rfl
        obtain ⟨hq_nd, hq_not_mem, hq_len, hLk_nd, hAdj_nd, hSub1, hSub2⟩ := hZ_fans q hq_mem
        have hPermZ : (linkArrowsZ unitSqCylTrisZ q).Perm (adjPairs4 (fanChainZ q)) :=
          (List.perm_ext_iff_of_nodup hLk_nd hAdj_nd).mpr fun e => ⟨hSub1 e, hSub2 e⟩
        have hPermR3 : ((linkArrowsZ unitSqCylTrisZ q).map ιEdge).Perm
            ((adjPairs4 (fanChainZ q)).map ιEdge) := hPermZ.map ιEdge
        set Lz := fanChainZ q
        rcases Lz with _ | ⟨u₀, _ | ⟨u₁, _ | ⟨u₂, _ | ⟨u₃, _ | _⟩⟩⟩⟩ <;>
          try (simp at hq_len)
        refine ⟨[u₀, u₁, u₂, u₃].map ιZ, hq_nd.map hInj_ιZ, ?_, Or.inr ⟨by simp, ?_⟩⟩
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨q', hq', hEq⟩
          exact hq_not_mem (hInj_ιZ hEq ▸ hq')
        · rw [hLink_map]
          exact hPermR3

    have hUnit_car : annSurfCarrier unitSqCylTris =
        {z : R3 | |z 0| ≤ 1 ∧ max (|z 1|) (|z 2|) = 1} := by
      ext z
      constructor
      · rintro ⟨t, ht, hz⟩
        rcases List.mem_map.mp ht with ⟨tz, htz, rfl⟩
        obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, hz_eq⟩ :=
          (hBary3_iff (ιZ tz.1) (ιZ tz.2.1) (ιZ tz.2.2) z).mp hz
        obtain ⟨hv1, hv2, hv3⟩ := hZ_in_verts tz htz
        have hc1 := hZ_coords tz.1 hv1
        have hc2 := hZ_coords tz.2.1 hv2
        have hc3 := hZ_coords tz.2.2 hv3
        have hCoordBound : ∀ {m₁ m₂ m₃ : ℤ},
            (m₁ = -1 ∨ m₁ = 1) → (m₂ = -1 ∨ m₂ = 1) → (m₃ = -1 ∨ m₃ = 1) →
            |a₀ * (m₁ : ℝ) + a₁ * (m₂ : ℝ) + a₂ * (m₃ : ℝ)| ≤ 1 := by
          intro m₁ m₂ m₃ hm₁ hm₂ hm₃
          have hb1 : -1 ≤ (m₁ : ℝ) ∧ (m₁ : ℝ) ≤ 1 := by
            rcases hm₁ with rfl | rfl <;> norm_num
          have hb2 : -1 ≤ (m₂ : ℝ) ∧ (m₂ : ℝ) ≤ 1 := by
            rcases hm₂ with rfl | rfl <;> norm_num
          have hb3 : -1 ≤ (m₃ : ℝ) ∧ (m₃ : ℝ) ≤ 1 := by
            rcases hm₃ with rfl | rfl <;> norm_num
          exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        have hz0 : z 0 = a₀ * (tz.1.1 : ℝ) + a₁ * (tz.2.1.1 : ℝ) + a₂ * (tz.2.2.1 : ℝ) := by
          rw [hz_eq]; simp [ιZ, hMk0]
        have hz1 : z 1 = a₀ * (tz.1.2.1 : ℝ) + a₁ * (tz.2.1.2.1 : ℝ) + a₂ * (tz.2.2.2.1 : ℝ) := by
          rw [hz_eq]; simp [ιZ, hMk1]
        have hz2 : z 2 = a₀ * (tz.1.2.2 : ℝ) + a₁ * (tz.2.1.2.2 : ℝ) + a₂ * (tz.2.2.2.2 : ℝ) := by
          rw [hz_eq]; simp [ιZ, hMk2]
        have habs0 : |z 0| ≤ 1 := hz0 ▸ hCoordBound hc1.1 hc2.1 hc3.1
        have habs1 : |z 1| ≤ 1 := hz1 ▸ hCoordBound hc1.2.1 hc2.2.1 hc3.2.1
        have habs2 : |z 2| ≤ 1 := hz2 ▸ hCoordBound hc1.2.2 hc2.2.2 hc3.2.2
        refine ⟨habs0, le_antisymm (max_le habs1 habs2) ?_⟩
        rcases hZ_walls tz htz with hw | hw | hw | hw
        · have hz1_eq : z 1 = 1 := by rw [hz1, hw.1, hw.2.1, hw.2.2]; push_cast; linarith
          rw [hz1_eq, abs_one]; exact le_max_left _ _
        · have hz1_eq : z 1 = -1 := by rw [hz1, hw.1, hw.2.1, hw.2.2]; push_cast; linarith
          rw [hz1_eq]; norm_num
        · have hz2_eq : z 2 = 1 := by rw [hz2, hw.1, hw.2.1, hw.2.2]; push_cast; linarith
          rw [hz2_eq, abs_one]; exact le_max_right _ _
        · have hz2_eq : z 2 = -1 := by rw [hz2, hw.1, hw.2.1, hw.2.2]; push_cast; linarith
          rw [hz2_eq]; norm_num
      · rintro ⟨hz0, hzmax⟩
        have hz1_abs : |z 1| ≤ 1 := hzmax ▸ le_max_left _ _
        have hz2_abs : |z 2| ≤ 1 := hzmax ▸ le_max_right _ _
        rcases abs_le.mp hz0 with ⟨hz0_lo, hz0_hi⟩
        rcases abs_le.mp hz1_abs with ⟨hz1_lo, hz1_hi⟩
        rcases abs_le.mp hz2_abs with ⟨hz2_lo, hz2_hi⟩
        have hWall : (z 1 = 1 ∨ z 1 = -1) ∨ (z 2 = 1 ∨ z 2 = -1) := by
          rcases max_choice (|z 1|) (|z 2|) with hm1 | hm2
          · left; exact eq_or_eq_neg_of_abs_eq (hm1.symm.trans hzmax)
          · right; exact eq_or_eq_neg_of_abs_eq (hm2.symm.trans hzmax)
        have hMemTri : ∀ (tz : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)),
            tz ∈ unitSqCylTrisZ →
            ∀ (a₀ a₁ a₂ : ℝ), 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a₂ → a₀ + a₁ + a₂ = 1 →
            z = a₀ • ιZ tz.1 + a₁ • ιZ tz.2.1 + a₂ • ιZ tz.2.2 →
            z ∈ annSurfCarrier unitSqCylTris := by
          intro tz htz a₀ a₁ a₂ ha₀ ha₁ ha₂ hsum hz_eq
          exact ⟨ιTri tz, List.mem_map.mpr ⟨tz, htz, rfl⟩,
            (hBary3_iff _ _ _ z).mpr ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, hz_eq⟩⟩
        rcases hWall with (hz1_pos | hz1_neg) | (hz2_pos | hz2_neg)
        · 
          rcases le_total (z 0) (z 2) with hle | hge
          · refine hMemTri ((-1, 1, -1), (-1, 1, 1), (1, 1, 1)) (by simp [unitSqCylTrisZ])
              ((1 - z 2) / 2) ((z 2 - z 0) / 2) ((1 + z 0) / 2)
              (by linarith) (by linarith) (by linarith) (by ring) ?_
            refine hExtR3 ?_ ?_ ?_ <;> simp [ιZ, BraidClosure.mkR3] <;> linarith
          · refine hMemTri ((-1, 1, -1), (1, 1, 1), (1, 1, -1)) (by simp [unitSqCylTrisZ])
              ((1 - z 0) / 2) ((1 + z 2) / 2) ((z 0 - z 2) / 2)
              (by linarith) (by linarith) (by linarith) (by ring) ?_
            refine hExtR3 ?_ ?_ ?_ <;> simp [ιZ, BraidClosure.mkR3] <;> linarith
        · 
          rcases le_total (z 0) (-z 2) with hle | hge
          · refine hMemTri ((-1, -1, 1), (-1, -1, -1), (1, -1, -1)) (by simp [unitSqCylTrisZ])
              ((1 + z 2) / 2) ((-z 2 - z 0) / 2) ((1 + z 0) / 2)
              (by linarith) (by linarith) (by linarith) (by ring) ?_
            refine hExtR3 ?_ ?_ ?_ <;> simp [ιZ, BraidClosure.mkR3] <;> linarith
          · refine hMemTri ((-1, -1, 1), (1, -1, -1), (1, -1, 1)) (by simp [unitSqCylTrisZ])
              ((1 - z 0) / 2) ((1 - z 2) / 2) ((z 0 + z 2) / 2)
              (by linarith) (by linarith) (by linarith) (by ring) ?_
            refine hExtR3 ?_ ?_ ?_ <;> simp [ιZ, BraidClosure.mkR3] <;> linarith
        · 
          rcases le_total (z 0) (-z 1) with hle | hge
          · refine hMemTri ((-1, 1, 1), (-1, -1, 1), (1, -1, 1)) (by simp [unitSqCylTrisZ])
              ((1 + z 1) / 2) ((-z 1 - z 0) / 2) ((1 + z 0) / 2)
              (by linarith) (by linarith) (by linarith) (by ring) ?_
            refine hExtR3 ?_ ?_ ?_ <;> simp [ιZ, BraidClosure.mkR3] <;> linarith
          · refine hMemTri ((-1, 1, 1), (1, -1, 1), (1, 1, 1)) (by simp [unitSqCylTrisZ])
              ((1 - z 0) / 2) ((1 - z 1) / 2) ((z 0 + z 1) / 2)
              (by linarith) (by linarith) (by linarith) (by ring) ?_
            refine hExtR3 ?_ ?_ ?_ <;> simp [ιZ, BraidClosure.mkR3] <;> linarith
        · 
          rcases le_total (z 0) (z 1) with hle | hge
          · refine hMemTri ((-1, -1, -1), (-1, 1, -1), (1, 1, -1)) (by simp [unitSqCylTrisZ])
              ((1 - z 1) / 2) ((z 1 - z 0) / 2) ((1 + z 0) / 2)
              (by linarith) (by linarith) (by linarith) (by ring) ?_
            refine hExtR3 ?_ ?_ ?_ <;> simp [ιZ, BraidClosure.mkR3] <;> linarith
          · refine hMemTri ((-1, -1, -1), (1, 1, -1), (1, -1, -1)) (by simp [unitSqCylTrisZ])
              ((1 - z 0) / 2) ((1 + z 1) / 2) ((z 0 - z 1) / 2)
              (by linarith) (by linarith) (by linarith) (by ring) ?_
            refine hExtR3 ?_ ?_ ?_ <;> simp [ιZ, BraidClosure.mkR3] <;> linarith

    
    have hAppendDisj : ∀ {S₁ S₂ : List AnnTri3},
        IsOrientedTriSurf2 S₁ →
        IsOrientedTriSurf2 S₂ →
        Disjoint (annSurfCarrier S₁) (annSurfCarrier S₂) →
        IsOrientedTriSurf2 (S₁ ++ S₂) ∧
        annSurfCarrier (S₁ ++ S₂) = annSurfCarrier S₁ ∪ annSurfCarrier S₂ := by
      intro S₁ S₂ hO₁ hO₂ hDisj
      have hVertInCar : ∀ {S : List AnnTri3} {t : AnnTri3}, t ∈ S →
          t.1 ∈ annSurfCarrier S ∧ t.2.1 ∈ annSurfCarrier S ∧ t.2.2 ∈ annSurfCarrier S := by
        intro S t ht
        exact ⟨⟨t, ht, subset_convexHull ℝ _ (by simp)⟩,
               ⟨t, ht, subset_convexHull ℝ _ (by simp)⟩,
               ⟨t, ht, subset_convexHull ℝ _ (by simp)⟩⟩
      have hEdgeInCar : ∀ {S : List AnnTri3} {e : R3 × R3}, e ∈ annDirEdges S →
          e.1 ∈ annSurfCarrier S := by
        intro S e he
        unfold annDirEdges at he
        rcases List.mem_flatMap.mp he with ⟨t, ht, he_in⟩
        obtain ⟨h1, h2, h3⟩ := hVertInCar ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
        rcases he_in with rfl | rfl | rfl <;> assumption
      have hLinkNil : ∀ {S : List AnnTri3} {v : R3},
          v ∉ annSurfCarrier S → annLinkArrows S v = [] := by
        intro S v hnot
        unfold annLinkArrows
        rw [List.filterMap_eq_nil_iff]
        intro t ht
        obtain ⟨h1, h2, h3⟩ := hVertInCar ht
        have hn1 : ¬ (@decide (v = t.1) (Classical.propDecidable _) = true) :=
          Bool.eq_false_iff.mp (@decide_eq_false _ (Classical.propDecidable _)
            (fun hEq => hnot (hEq ▸ h1)))
        have hn2 : ¬ (@decide (v = t.2.1) (Classical.propDecidable _) = true) :=
          Bool.eq_false_iff.mp (@decide_eq_false _ (Classical.propDecidable _)
            (fun hEq => hnot (hEq ▸ h2)))
        have hn3 : ¬ (@decide (v = t.2.2) (Classical.propDecidable _) = true) :=
          Bool.eq_false_iff.mp (@decide_eq_false _ (Classical.propDecidable _)
            (fun hEq => hnot (hEq ▸ h3)))
        rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · exact List.nodup_append.mpr ⟨hO₁.1, hO₂.1, fun t₁ ht₁ t₂ ht₂ hEq =>
          Set.disjoint_left.mp hDisj (hVertInCar ht₁).1 (hEq ▸ (hVertInCar ht₂).1)⟩
      · have hDirEq : annDirEdges (S₁ ++ S₂) = annDirEdges S₁ ++ annDirEdges S₂ := by
          unfold annDirEdges; exact List.flatMap_append
        rw [hDirEq]
        exact List.nodup_append.mpr ⟨hO₁.2.1, hO₂.2.1, fun e₁ he₁ e₂ he₂ hEq =>
          Set.disjoint_left.mp hDisj (hEdgeInCar he₁) (hEq ▸ hEdgeInCar he₂)⟩
      · intro t ht
        rcases List.mem_append.mp ht with ht₁ | ht₂
        · exact hO₁.2.2.1 t ht₁
        · exact hO₂.2.2.1 t ht₂
      · intro t₁ ht₁ t₂ ht₂
        rcases List.mem_append.mp ht₁ with ht₁_1 | ht₁_2 <;>
          rcases List.mem_append.mp ht₂ with ht₂_1 | ht₂_2
        · exact hO₁.2.2.2.1 t₁ ht₁_1 t₂ ht₂_1
        · have hEmpty1 : annTriSet t₁ ∩ annTriSet t₂ = ∅ := by
            ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hy₁, hy₂⟩
            exact Set.disjoint_left.mp hDisj ⟨t₁, ht₁_1, hy₁⟩ ⟨t₂, ht₂_2, hy₂⟩
          have hEmpty2 : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} = ∅ := by
            ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hy₁, hy₂⟩
            have hc₁ : y ∈ annSurfCarrier S₁ := by
              rcases hy₁ with rfl | rfl | rfl
              · exact (hVertInCar ht₁_1).1
              · exact (hVertInCar ht₁_1).2.1
              · exact (hVertInCar ht₁_1).2.2
            have hc₂ : y ∈ annSurfCarrier S₂ := by
              rcases hy₂ with rfl | rfl | rfl
              · exact (hVertInCar ht₂_2).1
              · exact (hVertInCar ht₂_2).2.1
              · exact (hVertInCar ht₂_2).2.2
            exact Set.disjoint_left.mp hDisj hc₁ hc₂
          rw [hEmpty1, hEmpty2, convexHull_empty]
        · have hEmpty1 : annTriSet t₁ ∩ annTriSet t₂ = ∅ := by
            ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hy₁, hy₂⟩
            exact Set.disjoint_left.mp hDisj ⟨t₂, ht₂_1, hy₂⟩ ⟨t₁, ht₁_2, hy₁⟩
          have hEmpty2 : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} = ∅ := by
            ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hy₁, hy₂⟩
            have hc₁ : y ∈ annSurfCarrier S₂ := by
              rcases hy₁ with rfl | rfl | rfl
              · exact (hVertInCar ht₁_2).1
              · exact (hVertInCar ht₁_2).2.1
              · exact (hVertInCar ht₁_2).2.2
            have hc₂ : y ∈ annSurfCarrier S₁ := by
              rcases hy₂ with rfl | rfl | rfl
              · exact (hVertInCar ht₂_1).1
              · exact (hVertInCar ht₂_1).2.1
              · exact (hVertInCar ht₂_1).2.2
            exact Set.disjoint_left.mp hDisj hc₂ hc₁
          rw [hEmpty1, hEmpty2, convexHull_empty]
        · exact hO₂.2.2.2.1 t₁ ht₁_2 t₂ ht₂_2
      · intro v hv
        have hLkApp : annLinkArrows (S₁ ++ S₂) v = annLinkArrows S₁ v ++ annLinkArrows S₂ v := by
          unfold annLinkArrows; exact List.filterMap_append
        rw [hLkApp]
        rcases (hMemSurfVerts (S₁ ++ S₂) v).mp hv with ⟨t, ht, hv_in⟩
        rcases List.mem_append.mp ht with ht₁ | ht₂
        · have hv_car₁ : v ∈ annSurfCarrier S₁ := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_in
            rcases hv_in with rfl | rfl | rfl
            · exact (hVertInCar ht₁).1
            · exact (hVertInCar ht₁).2.1
            · exact (hVertInCar ht₁).2.2
          have hv_not₂ : v ∉ annSurfCarrier S₂ := Set.disjoint_left.mp hDisj hv_car₁
          rw [hLinkNil hv_not₂, List.append_nil]
          exact hO₁.2.2.2.2 v ((hMemSurfVerts S₁ v).mpr ⟨t, ht₁, hv_in⟩)
        · have hv_car₂ : v ∈ annSurfCarrier S₂ := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_in
            rcases hv_in with rfl | rfl | rfl
            · exact (hVertInCar ht₂).1
            · exact (hVertInCar ht₂).2.1
            · exact (hVertInCar ht₂).2.2
          have hv_not₁ : v ∉ annSurfCarrier S₁ := Set.disjoint_right.mp hDisj hv_car₂
          rw [hLinkNil hv_not₁, List.nil_append]
          exact hO₂.2.2.2.2 v ((hMemSurfVerts S₂ v).mpr ⟨t, ht₂, hv_in⟩)
      · ext y
        simp only [annSurfCarrier, Set.mem_ofPred_eq, Set.mem_union, List.mem_append]
        constructor
        · rintro ⟨t, ht₁ | ht₂, hy⟩
          · exact Or.inl ⟨t, ht₁, hy⟩
          · exact Or.inr ⟨t, ht₂, hy⟩
        · rintro (⟨t, ht₁, hy⟩ | ⟨t, ht₂, hy⟩)
          · exact ⟨t, Or.inl ht₁, hy⟩
          · exact ⟨t, Or.inr ht₂, hy⟩

    
    intro c_cut c₁ p r₀ hc_pos hcc₁ hr₀
    let m_x : ℝ := (c₁ + c_cut) / 2
    let h_x : ℝ := (c₁ - c_cut) / 2
    have hhx_pos : 0 < h_x := by dsimp [h_x]; linarith
    have hhx_ne : h_x ≠ 0 := ne_of_gt hhx_pos
    have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀

    let mkBandAff (c_x : ℝ) : R3 →ᵃ[ℝ] R3 :=
      mkAff3 (BraidClosure.mkR3 h_x 0 0) (BraidClosure.mkR3 0 r₀ 0)
        (BraidClosure.mkR3 0 0 r₀) c_x p.1 p.2
    have hBandEval : ∀ (c_x : ℝ) (z : R3),
        mkBandAff c_x z =
          BraidClosure.mkR3 (h_x * z 0 + c_x) (r₀ * z 1 + p.1) (r₀ * z 2 + p.2) := by
      intro c_x z
      dsimp only [mkBandAff]
      rw [hMkAff3, hInnerMk, hInnerMk, hInnerMk]
      simp only [zero_mul, add_zero, zero_add]
    have hBandInj : ∀ c_x : ℝ, Function.Injective (mkBandAff c_x) := by
      intro c_x z₁ z₂ hEq
      rw [hBandEval, hBandEval] at hEq
      have h0 : h_x * z₁ 0 + c_x = h_x * z₂ 0 + c_x := by
        simpa only [hMk0] using congrArg (fun v : R3 => v 0) hEq
      have h1 : r₀ * z₁ 1 + p.1 = r₀ * z₂ 1 + p.1 := by
        simpa only [hMk1] using congrArg (fun v : R3 => v 1) hEq
      have h2 : r₀ * z₁ 2 + p.2 = r₀ * z₂ 2 + p.2 := by
        simpa only [hMk2] using congrArg (fun v : R3 => v 2) hEq
      exact hExtR3
        (mul_left_cancel₀ hhx_ne (by linarith))
        (mul_left_cancel₀ hr₀_ne (by linarith))
        (mul_left_cancel₀ hr₀_ne (by linarith))
    have hBandImg : ∀ c_x : ℝ,
        (mkBandAff c_x) '' annSurfCarrier unitSqCylTris =
          {x : R3 | c_x - h_x ≤ x 0 ∧ x 0 ≤ c_x + h_x ∧
            max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
      intro c_x
      rw [hUnit_car]
      ext x
      constructor
      · rintro ⟨z, ⟨hz0, hzmax⟩, rfl⟩
        rw [hBandEval]
        rcases abs_le.mp hz0 with ⟨hz0_lo, hz0_hi⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hMk0]; nlinarith
        · rw [hMk0]; nlinarith
        · rw [hMk1, hMk2]
          have h1 : |r₀ * z 1 + p.1 - p.1| = r₀ * |z 1| := by
            rw [add_sub_cancel_right, abs_mul, abs_of_pos hr₀]
          have h2 : |r₀ * z 2 + p.2 - p.2| = r₀ * |z 2| := by
            rw [add_sub_cancel_right, abs_mul, abs_of_pos hr₀]
          rw [h1, h2, ← mul_max_of_nonneg _ _ (le_of_lt hr₀), hzmax, mul_one]
      · rintro ⟨hx_lo, hx_hi, hxmax⟩
        let z : R3 :=
          BraidClosure.mkR3 ((x 0 - c_x) / h_x) ((x 1 - p.1) / r₀) ((x 2 - p.2) / r₀)
        refine ⟨z, ⟨?_, ?_⟩, ?_⟩
        · dsimp only [z]; rw [hMk0, abs_le]
          exact ⟨(le_div_iff₀ hhx_pos).mpr (by linarith), (div_le_one hhx_pos).mpr (by linarith)⟩
        · dsimp only [z]; rw [hMk1, hMk2]
          have hdiv : ∀ t : ℝ, |t / r₀| = r₀⁻¹ * |t| := by
            intro t; rw [abs_div, abs_of_pos hr₀, div_eq_inv_mul]
          rw [hdiv, hdiv, ← mul_max_of_nonneg _ _ (inv_nonneg.mpr (le_of_lt hr₀)),
            hxmax, inv_mul_cancel₀ hr₀_ne]
        · rw [hBandEval]
          dsimp only [z]
          rw [hMk0, hMk1, hMk2]
          refine hExtR3 ?_ ?_ ?_
          · rw [hMk0]; field_simp; ring
          · rw [hMk1]; field_simp; ring
          · rw [hMk2]; field_simp; ring

    obtain ⟨hOri_bot, hCar_bot, _, _⟩ :=
      _hPush.2 unitSqCylTris (mkBandAff (-m_x)) hUnit_ori (hBandInj (-m_x)).injOn
        (fun _ _ => ⟨mkBandAff (-m_x), Set.eqOn_refl _ _⟩)
    obtain ⟨hOri_top, hCar_top, _, _⟩ :=
      _hPush.2 unitSqCylTris (mkBandAff m_x) hUnit_ori (hBandInj m_x).injOn
        (fun _ _ => ⟨mkBandAff m_x, Set.eqOn_refl _ _⟩)
    let S_bot := unitSqCylTris.map
      (fun t => (mkBandAff (-m_x) t.1, mkBandAff (-m_x) t.2.1, mkBandAff (-m_x) t.2.2))
    let S_top := unitSqCylTris.map
      (fun t => (mkBandAff m_x t.1, mkBandAff m_x t.2.1, mkBandAff m_x t.2.2))

    have hCar_bot_eq : annSurfCarrier S_bot =
        {x : R3 | -c₁ ≤ x 0 ∧ x 0 ≤ -c_cut ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
      rw [hCar_bot, hBandImg (-m_x)]
      have h1 : -m_x - h_x = -c₁ := by dsimp [m_x, h_x]; ring
      have h2 : -m_x + h_x = -c_cut := by dsimp [m_x, h_x]; ring
      rw [h1, h2]
    have hCar_top_eq : annSurfCarrier S_top =
        {x : R3 | c_cut ≤ x 0 ∧ x 0 ≤ c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
      rw [hCar_top, hBandImg m_x]
      have h1 : m_x - h_x = c_cut := by dsimp [m_x, h_x]; ring
      have h2 : m_x + h_x = c₁ := by dsimp [m_x, h_x]; ring
      rw [h1, h2]
    have hDisj_bands : Disjoint (annSurfCarrier S_bot) (annSurfCarrier S_top) := by
      rw [hCar_bot_eq, hCar_top_eq, Set.disjoint_left]
      rintro x ⟨_, hx_le, _⟩ ⟨hx_ge, _, _⟩
      linarith

    obtain ⟨hOri_col, hCar_col⟩ := hAppendDisj hOri_bot hOri_top hDisj_bands
    refine ⟨S_bot ++ S_top, hOri_col, ?_⟩
    rw [hCar_col, hCar_bot_eq, hCar_top_eq]
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, sqTubeDom]
    constructor
    · rintro (⟨hx_lo, hx_hi, hxmax⟩ | ⟨hx_lo, hx_hi, hxmax⟩)
      · exact ⟨⟨abs_le.mpr ⟨hx_lo, by linarith⟩, hxmax⟩, le_abs.mpr (Or.inr (by linarith))⟩
      · exact ⟨⟨abs_le.mpr ⟨by linarith, hx_hi⟩, hxmax⟩, le_abs.mpr (Or.inl hx_lo)⟩
    · rintro ⟨⟨hx_c1, hxmax⟩, hx_cut⟩
      rcases abs_le.mp hx_c1 with ⟨hx_lo, hx_hi⟩
      rcases le_abs.mp hx_cut with hge | hle
      · exact Or.inr ⟨hge, hx_hi, hxmax⟩
      · exact Or.inl ⟨hx_lo, by linarith, hxmax⟩

