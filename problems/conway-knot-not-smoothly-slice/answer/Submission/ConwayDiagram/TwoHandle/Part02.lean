import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.TwoHandle.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem bounded_cylinder_pinch_isotopy : ∀ (η : ℝ), η ∈ Set.Ioo (0 : ℝ) (1 / 2) →
    ∀ (h h_inv g_2 g_2_inv F_2 : R3 → R3),
      Continuous h →
      Continuous h_inv →
      (∀ x : R3, h_inv (h x) = x) →
      (∀ y : R3, h (h_inv y) = y) →
      Continuous g_2 →
      Continuous g_2_inv →
      (∀ u : R3, g_2_inv (g_2 u) = u) →
      (∀ w : R3, g_2 (g_2_inv w) = w) →
      (∀ u : R3, 1 - 3 * η / 4 ≤ max (|u 0|) (|u 1|) → g_2 u = u) →
      (∀ u : R3, |(g_2 u) 2 - u 2| ≤ 6) →
      (∀ u ∈ twoHandleBox 1 1, h (psiVert (g_2_inv u)) = F_2 u) →
      IsPiecewiseAffineMapOn (twoHandleBox 1 1) F_2 →
      ∃ (h' h'_inv : R3 → R3) (E : ℝ × R3 → R3),
        Continuous h' ∧
        Continuous h'_inv ∧
        (∀ x : R3, h'_inv (h' x) = x) ∧
        (∀ y : R3, h' (h'_inv y) = y) ∧
        (∀ x : R3, x ∉ twoHandleOpen (1 - η / 2) 2 → h' x = h x) ∧
        IsPiecewiseAffineMapOn (twoHandleBox 1 1) h' ∧
        Continuous E ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => E (s, x))) ∧
        (∀ x : R3, E (0, x) = h x) ∧
        (∀ x : R3, E (1, x) = h' x) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : R3, x ∉ twoHandleOpen (1 - η / 2) 2 → E (s, x) = h x) :=
by
  classical
  intro η hη h h_inv g_2 g_2_inv F_2
    hCont_h hCont_hinv hLeft_h hRight_h
    hCont_g2 hCont_g2_inv hLeft_g2 hRight_g2
    hCollar_g2 hDrift_g2 hCore_F2 hPA_F2
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2

  let c₁ : ℝ := 1 - 3 * η / 4
  let c₂ : ℝ := 1 - η / 2
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith
  have hc₁_lt_c₂ : c₁ < c₂ := by dsimp [c₁, c₂]; linarith
  have hc₂_lt1 : c₂ < 1 := by dsimp [c₂]; linarith

  
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hFin0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hFin1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hFin2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_mkR3 : ∀ {α : Type} [TopologicalSpace α] (f₀ f₁ f₂ : α → ℝ),
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun a : α => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
    intro α _ f₀ f₁ f₂ hc0 hc1 hc2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact hc0
    · exact hc1
    · exact hc2
  have hContOn_mkR3 : ∀ {α : Type} [TopologicalSpace α] {S : Set α} (f₀ f₁ f₂ : α → ℝ),
      ContinuousOn f₀ S → ContinuousOn f₁ S → ContinuousOn f₂ S →
      ContinuousOn (fun a : α => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) S := by
    intro α _ S f₀ f₁ f₂ hc0 hc1 hc2
    rw [continuousOn_iff_continuous_domRestrict] at hc0 hc1 hc2 ⊢
    exact hCont_mkR3 _ _ _ hc0 hc1 hc2

  have hCoord_le_norm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
    intro u i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hle i; have h0 : 0 ≤ |u i| := abs_nonneg _; nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  have hCompactInv : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
      (K : Set X), IsCompact K → ∀ (f : X → Y), ContinuousOn f K → Set.InjOn f K →
      ∀ g : Y → X, (∀ x ∈ K, g (f x) = x) → ContinuousOn g (f '' K) := by
    intro X Y _ _ _ K hComp f hCont hInj g hLeft
    have : CompactSpace K := isCompact_iff_compactSpace.mp hComp
    let e : K ≃ (f '' K) := hInj.bijOn_image.equiv
    have hCont_e : Continuous e :=
      Continuous.subtype_mk (hCont.comp_continuous continuous_subtype_val (fun x => x.2)) _
    let eh : K ≃ₜ (f '' K) := hCont_e.homeoOfEquivCompactToT2
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (f '' K).domRestrict g = fun y : (f '' K) => (eh.symm y).1 := by
      ext y
      have hy : eh (eh.symm y) = y := eh.apply_symm_apply y
      have hfy : f (eh.symm y).1 = y.1 := congrArg Subtype.val hy
      change g y.1 = (eh.symm y).1
      rw [← hfy, hLeft (eh.symm y).1 (eh.symm y).2]
    rw [hEq]
    exact continuous_subtype_val.comp eh.continuous_invFun

  
  have hTau1_odd : ∀ t : ℝ, tau1 (-t) = -tau1 t := by
    intro t
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hpos : 0 ≤ -t := by linarith
      have hnot : ¬ (0 ≤ t) := by linarith
      simp [tau1, hpos, hnot]
    · simp [tau1, tau1Pos]
    · have hpos : 0 ≤ t := by linarith
      have hnot : ¬ (0 ≤ -t) := by linarith
      simp [tau1, hpos, hnot]

  have hTau1_id : ∀ t : ℝ, |t| ≤ 1 → tau1 t = t := by
    intro t ht
    rcases abs_le.mp ht with ⟨hlo, hhi⟩
    by_cases h0 : 0 ≤ t
    · simp [tau1, tau1Pos, h0, hhi]
    · have hneg : -t ≤ 1 := by linarith
      simp [tau1, tau1Pos, h0, hneg]

  have hTau1_nat : ∀ n : ℕ, 1 ≤ n → tau1 (n : ℝ) = 2 - (1 / 2 : ℝ) ^ (n - 1) := by
    intro n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    by_cases hn1 : n = 1
    · subst hn1; norm_num [tau1, tau1Pos]
    · have hgt1 : ¬ ((n : ℝ) ≤ 1) := by exact_mod_cast (show ¬ (n ≤ 1) by omega)
      simp only [tau1, hn0, ↓reduceIte, tau1Pos, hgt1]
      have hfl : Int.floor (n : ℝ) = (n : ℤ) := Int.floor_natCast n
      have hto : (Int.floor (n : ℝ)).toNat = n := by rw [hfl]; exact Int.toNat_natCast n
      rw [hto]
      ring

  have hTau1_unit : ∀ z : ℤ,
      tau1 (z : ℝ) < tau1 ((z + 1 : ℤ) : ℝ) ∧
      ∀ t ∈ Set.Icc (z : ℝ) ((z + 1 : ℤ) : ℝ),
        tau1 t = tau1 (z : ℝ) + (tau1 ((z + 1 : ℤ) : ℝ) - tau1 (z : ℝ)) * (t - (z : ℝ)) := by
    have hPosUnit : ∀ n : ℕ, 1 ≤ n →
        tau1 (n : ℝ) < tau1 ((n + 1 : ℕ) : ℝ) ∧
        ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
          tau1 t = tau1 (n : ℝ) + (tau1 ((n + 1 : ℕ) : ℝ) - tau1 (n : ℝ)) * (t - (n : ℝ)) := by
      intro n hn
      have hv0 := hTau1_nat n hn
      have hv1 := hTau1_nat (n + 1) (by omega)
      have hpow : (1 / 2 : ℝ) ^ (n - 1) = 2 * (1 / 2 : ℝ) ^ n := by
        cases n with
        | zero => omega
        | succ m => simp [pow_succ]; ring
      have hdiff : tau1 ((n + 1 : ℕ) : ℝ) - tau1 (n : ℝ) = (1 / 2 : ℝ) ^ n := by
        rw [hv1, hv0, Nat.add_sub_cancel, hpow]; ring
      have hpos_pow : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
      refine ⟨by linarith, ?_⟩
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hgt_n
      · ring
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt_n1
        · push_cast; ring
        · have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have ht_gt1 : ¬ (t ≤ 1) := by linarith
          have ht_nonneg : 0 ≤ t := by linarith
          have hfl : Int.floor t = (n : ℤ) := by
            rw [Int.floor_eq_iff]
            exact ⟨le_of_lt hgt_n, by simpa [Nat.cast_add, Nat.cast_one] using hlt_n1⟩
          have hto : (Int.floor t).toNat = n := by rw [hfl]; exact Int.toNat_natCast n
          have ht_val : tau1 t = 2 - (1 / 2 : ℝ) ^ (n - 1) * (1 - (t - (n : ℝ)) / 2) := by
            simp only [tau1, ht_nonneg, ↓reduceIte, tau1Pos, ht_gt1, hto]
          rw [ht_val, hdiff, hv0, hpow]
          ring
    intro z
    by_cases hz1 : 1 ≤ z
    · let n : ℕ := z.toNat
      have hn1 : 1 ≤ n := by dsimp [n]; omega
      have hzn : (z : ℝ) = (n : ℝ) := by
        dsimp [n]; exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
      have hz1n : ((z + 1 : ℤ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [hzn, hz1n]
      exact hPosUnit n hn1
    · by_cases hz0 : z = 0
      · subst hz0
        refine ⟨by norm_num [hTau1_id 0 (by norm_num), hTau1_id 1 (by norm_num)], ?_⟩
        intro t ht
        have ht_abs : |t| ≤ 1 :=
          abs_le.mpr ⟨by norm_num at ht; linarith [ht.1], by norm_num at ht; linarith [ht.2]⟩
        rw [hTau1_id t ht_abs, show ((0 : ℤ) : ℝ) = 0 by norm_num,
            show ((0 + 1 : ℤ) : ℝ) = 1 by norm_num,
            hTau1_id 0 (by norm_num), hTau1_id 1 (by norm_num)]
        ring
      · by_cases hzm1 : z = -1
        · subst hzm1
          refine ⟨by norm_num [hTau1_id (-1) (by norm_num), hTau1_id 0 (by norm_num)], ?_⟩
          intro t ht
          have ht_abs : |t| ≤ 1 :=
            abs_le.mpr ⟨by norm_num at ht; linarith [ht.1], by norm_num at ht; linarith [ht.2]⟩
          rw [hTau1_id t ht_abs, show ((-1 : ℤ) : ℝ) = -1 by norm_num,
              show ((-1 + 1 : ℤ) : ℝ) = 0 by norm_num,
              hTau1_id (-1) (by norm_num), hTau1_id 0 (by norm_num)]
          ring
        · let n : ℕ := (-z - 1).toNat
          have hn1 : 1 ≤ n := by dsimp [n]; omega
          have h_neg_z1 : -((z + 1 : ℤ) : ℝ) = (n : ℝ) := by
            have : -(z + 1) = (n : ℤ) := by dsimp [n]; omega
            exact_mod_cast this
          have h_neg_z : -(z : ℝ) = ((n + 1 : ℕ) : ℝ) := by
            have : -z = ((n + 1 : ℕ) : ℤ) := by dsimp [n]; push_cast; omega
            exact_mod_cast this
          obtain ⟨hlt_n, hAff_n⟩ := hPosUnit n hn1
          have hv_z : tau1 (z : ℝ) = -tau1 ((n + 1 : ℕ) : ℝ) := by
            rw [← h_neg_z, hTau1_odd, neg_neg]
          have hv_z1 : tau1 ((z + 1 : ℤ) : ℝ) = -tau1 (n : ℝ) := by
            rw [← h_neg_z1, hTau1_odd, neg_neg]
          refine ⟨by linarith, ?_⟩
          intro t ht
          have hnt_mem : -t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
            rw [← h_neg_z1, ← h_neg_z]
            exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
          have hnt_eq := hAff_n (-t) hnt_mem
          have ht_eq : tau1 t = -tau1 (-t) := by rw [hTau1_odd]; ring
          rw [ht_eq, hnt_eq, hv_z, hv_z1, ← h_neg_z1]
          push_cast
          ring

  have hCont_tau1 : Continuous tau1 := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let z₀ : ℤ := Int.floor t₀
    let I_L : Set ℝ := Set.Icc ((z₀ - 1 : ℤ) : ℝ) (z₀ : ℝ)
    let I_R : Set ℝ := Set.Icc (z₀ : ℝ) ((z₀ + 1 : ℤ) : ℝ)
    have hCL : ContinuousOn tau1 I_L := by
      have hC_aff : Continuous (fun t : ℝ =>
          tau1 ((z₀ - 1 : ℤ) : ℝ) +
            (tau1 (z₀ : ℝ) - tau1 ((z₀ - 1 : ℤ) : ℝ)) * (t - ((z₀ - 1 : ℤ) : ℝ))) :=
        continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
      refine hC_aff.continuousOn.congr (fun t ht => ?_)
      have h1 : (((z₀ - 1 : ℤ) + 1 : ℤ) : ℝ) = (z₀ : ℝ) := by push_cast; ring
      have hAff := (hTau1_unit (z₀ - 1)).2 t (by rwa [h1])
      rwa [h1] at hAff
    have hCR : ContinuousOn tau1 I_R := by
      have hC_aff : Continuous (fun t : ℝ =>
          tau1 (z₀ : ℝ) + (tau1 ((z₀ + 1 : ℤ) : ℝ) - tau1 (z₀ : ℝ)) * (t - (z₀ : ℝ))) :=
        continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
      exact hC_aff.continuousOn.congr (fun t ht => (hTau1_unit z₀).2 t ht)
    have hCU : ContinuousOn tau1 (I_L ∪ I_R) :=
      hCL.union_of_isClosed hCR isClosed_Icc isClosed_Icc
    have hUnionEq : I_L ∪ I_R = Set.Icc ((z₀ - 1 : ℤ) : ℝ) ((z₀ + 1 : ℤ) : ℝ) := by
      ext t; simp only [I_L, I_R, Set.mem_union, Set.mem_Icc]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, le_trans h2 (by push_cast; linarith)⟩
        · exact ⟨le_trans (by push_cast; linarith) h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases le_total t (z₀ : ℝ) with hle | hge
        · exact Or.inl ⟨h1, hle⟩
        · exact Or.inr ⟨hge, h2⟩
    rw [hUnionEq] at hCU
    refine hCU.continuousAt (Icc_mem_nhds ?_ ?_)
    · have := Int.floor_le t₀; push_cast; linarith
    · have := Int.lt_floor_add_one t₀; push_cast; linarith

  have hMono_tau1 : StrictMono tau1 := by
    have hIntMono : ∀ (z : ℤ) (d : ℕ), tau1 (z : ℝ) ≤ tau1 ((z + (d : ℤ) : ℤ) : ℝ) := by
      intro z d
      induction d with
      | zero => simp
      | succ k ih =>
        have hstep := (hTau1_unit (z + (k : ℤ))).1
        have hcast : ((z + (k : ℤ) + 1 : ℤ) : ℝ) = ((z + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [hcast] at hstep
        exact le_trans ih (le_of_lt hstep)
    intro a b hab
    let za : ℤ := Int.floor a
    let zb : ℤ := Int.floor b
    have ha_lt1 : a < ((za + 1 : ℤ) : ℝ) := by
      dsimp [za]; push_cast; exact Int.lt_floor_add_one a
    have hb_lt1 : b < ((zb + 1 : ℤ) : ℝ) := by
      dsimp [zb]; push_cast; exact Int.lt_floor_add_one b
    have ha_mem : a ∈ Set.Icc (za : ℝ) ((za + 1 : ℤ) : ℝ) :=
      ⟨Int.floor_le a, le_of_lt ha_lt1⟩
    have hb_mem : b ∈ Set.Icc (zb : ℝ) ((zb + 1 : ℤ) : ℝ) :=
      ⟨Int.floor_le b, le_of_lt hb_lt1⟩
    have hzab : za ≤ zb := Int.floor_mono (le_of_lt hab)
    obtain ⟨hza_lt, hza_aff⟩ := hTau1_unit za
    obtain ⟨hzb_lt, hzb_aff⟩ := hTau1_unit zb
    rcases eq_or_lt_of_le hzab with hEq | hLt
    · rw [← hEq] at hb_mem
      rw [hza_aff a ha_mem, hza_aff b hb_mem]
      have hpos : 0 < tau1 ((za + 1 : ℤ) : ℝ) - tau1 (za : ℝ) := sub_pos.mpr hza_lt
      nlinarith
    · have ha_lt_za1 : tau1 a < tau1 ((za + 1 : ℤ) : ℝ) := by
        rw [hza_aff a ha_mem]
        have hpos : 0 < tau1 ((za + 1 : ℤ) : ℝ) - tau1 (za : ℝ) := sub_pos.mpr hza_lt
        have hsub : a - (za : ℝ) < 1 := by push_cast at ha_lt1; linarith
        nlinarith
      let d : ℕ := (zb - (za + 1)).toNat
      have hd_eq : (za + 1 : ℤ) + (d : ℤ) = zb := by dsimp [d]; omega
      have hmid : tau1 ((za + 1 : ℤ) : ℝ) ≤ tau1 (zb : ℝ) := by
        simpa [hd_eq] using hIntMono (za + 1) d
      have hzb_le_b : tau1 (zb : ℝ) ≤ tau1 b := by
        rw [hzb_aff b hb_mem]
        have hpos : 0 ≤ tau1 ((zb + 1 : ℤ) : ℝ) - tau1 (zb : ℝ) := le_of_lt (sub_pos.mpr hzb_lt)
        have hsub : 0 ≤ b - (zb : ℝ) := sub_nonneg.mpr hb_mem.1
        nlinarith
      exact lt_of_lt_of_le ha_lt_za1 (le_trans hmid hzb_le_b)

  have hTau1_abs_lt2 : ∀ t : ℝ, |tau1 t| < 2 := by
    intro t
    let N : ℕ := (Int.floor |t|).toNat + 1
    have hN1 : 1 ≤ N := by dsimp [N]; omega
    have hfl_nonneg : 0 ≤ Int.floor |t| := Int.floor_nonneg.mpr (abs_nonneg t)
    have hN_gt : |t| < (N : ℝ) := by
      have h1 := Int.lt_floor_add_one |t|
      have h2 : ((Int.floor |t|).toNat : ℝ) = (Int.floor |t| : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
      dsimp [N]; push_cast; linarith
    rcases abs_lt.mp hN_gt with ⟨ht_lo, ht_hi⟩
    have hvN : tau1 (N : ℝ) = 2 - (1 / 2 : ℝ) ^ (N - 1) := hTau1_nat N hN1
    have hpow_pos : 0 < (1 / 2 : ℝ) ^ (N - 1) := pow_pos (by norm_num) _
    have hhi : tau1 t < 2 := lt_trans (hMono_tau1 ht_hi) (by linarith)
    have hlo : -2 < tau1 t := by
      have hmN : tau1 (-(N : ℝ)) = -(2 - (1 / 2 : ℝ) ^ (N - 1)) := by
        rw [hTau1_odd, hvN]
      linarith [hMono_tau1 ht_lo]
    exact abs_lt.mpr ⟨hlo, hhi⟩

  have hRange_tau1 : Set.range tau1 = Set.Ioo (-2 : ℝ) 2 := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact abs_lt.mp (hTau1_abs_lt2 t)
    · intro hy
      have hy_abs : |y| < 2 := abs_lt.mpr hy
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hy_abs) (by norm_num : (1 / 2 : ℝ) < 1)
      let N : ℕ := k + 1
      have hN1 : 1 ≤ N := by dsimp [N]; omega
      have hvN : tau1 (N : ℝ) = 2 - (1 / 2 : ℝ) ^ k := by
        simpa [N] using hTau1_nat N hN1
      have hvmN : tau1 (-(N : ℝ)) = -(2 - (1 / 2 : ℝ) ^ k) := by rw [hTau1_odd, hvN]
      have hy_mem : y ∈ Set.Icc (tau1 (-(N : ℝ))) (tau1 (N : ℝ)) := by
        rw [hvmN, hvN]
        exact ⟨by linarith [(abs_lt.mp (by linarith [abs_nonneg y] : |y| < 2 - (1 / 2 : ℝ) ^ k)).1],
               by linarith [(abs_lt.mp (by linarith [abs_nonneg y] : |y| < 2 - (1 / 2 : ℝ) ^ k)).2]⟩
      have hle_N : -(N : ℝ) ≤ (N : ℝ) := by
        have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith
      obtain ⟨t, _, hty⟩ :=
        intermediate_value_Icc hle_N hCont_tau1.continuousOn hy_mem
      exact ⟨t, hty⟩

  obtain ⟨tau1Inv, hLeft_tau1, hRight_tau1, hContOn_tau1Inv⟩ :
      ∃ tau1Inv : ℝ → ℝ,
        (∀ t : ℝ, tau1Inv (tau1 t) = t) ∧
        (∀ y ∈ Set.Ioo (-2 : ℝ) 2, tau1 (tau1Inv y) = y) ∧
        ContinuousOn tau1Inv (Set.Ioo (-2 : ℝ) 2) := by
    let tau1Inv : ℝ → ℝ := fun y =>
      if h : y ∈ Set.range tau1 then Classical.choose h else 0
    have hLeft_tau1 : ∀ t : ℝ, tau1Inv (tau1 t) = t := by
      intro t
      have hm : tau1 t ∈ Set.range tau1 := ⟨t, rfl⟩
      dsimp [tau1Inv]
      rw [dif_pos hm]
      exact hMono_tau1.injective (Classical.choose_spec hm)
    have hRight_tau1 : ∀ y ∈ Set.Ioo (-2 : ℝ) 2, tau1 (tau1Inv y) = y := by
      intro y hy
      have hm : y ∈ Set.range tau1 := by rwa [hRange_tau1]
      dsimp [tau1Inv]
      rw [dif_pos hm]
      exact Classical.choose_spec hm
    have hContOn_tau1Inv : ContinuousOn tau1Inv (Set.Ioo (-2 : ℝ) 2) := by
      intro y₀ hy₀
      have hy₀_abs : |y₀| < 2 := abs_lt.mpr hy₀
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hy₀_abs) (by norm_num : (1 / 2 : ℝ) < 1)
      let N : ℕ := k + 1
      have hvN : tau1 (N : ℝ) = 2 - (1 / 2 : ℝ) ^ k := by
        simpa [N] using hTau1_nat N (by dsimp [N]; omega)
      have hvmN : tau1 (-(N : ℝ)) = -tau1 (N : ℝ) := hTau1_odd (N : ℝ)
      let K_N : Set ℝ := Set.Icc (-(N : ℝ)) (N : ℝ)
      have hContImg : ContinuousOn tau1Inv (tau1 '' K_N) :=
        hCompactInv K_N isCompact_Icc tau1 hCont_tau1.continuousOn
          hMono_tau1.injective.injOn tau1Inv (fun t _ => hLeft_tau1 t)
      have hSub_Ioo : Set.Ioo (-tau1 (N : ℝ)) (tau1 (N : ℝ)) ⊆ tau1 '' K_N := by
        intro y hy
        have hle_N : -(N : ℝ) ≤ (N : ℝ) := by
          have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith
        apply intermediate_value_Icc hle_N hCont_tau1.continuousOn
        rw [hvmN]
        exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hy₀_in : y₀ ∈ Set.Ioo (-tau1 (N : ℝ)) (tau1 (N : ℝ)) := by
        rw [hvN]
        rcases abs_lt.mp (show |y₀| < 2 - (1 / 2 : ℝ) ^ k by linarith) with ⟨h1, h2⟩
        exact ⟨by linarith, h2⟩
      have hContAt : ContinuousAt tau1Inv y₀ :=
        (hContImg.mono hSub_Ioo).continuousAt (Ioo_mem_nhds hy₀_in.1 hy₀_in.2)
      exact hContAt.continuousWithinAt
    exact ⟨tau1Inv, hLeft_tau1, hRight_tau1, hContOn_tau1Inv⟩

  let psiVertInv : R3 → R3 := fun x =>
    BraidClosure.mkR3 (x 0) (x 1) (tau1Inv (x 2))
  have hCont_psiVert : Continuous psiVert :=
    hCont_mkR3 (fun u : R3 => u 0) (fun u : R3 => u 1) (fun u : R3 => tau1 (u 2))
      (hCont_coord 0) (hCont_coord 1) (hCont_tau1.comp (hCont_coord 2))
  have hPsiVert_0 : ∀ u : R3, (psiVert u) 0 = u 0 := fun _ => rfl
  have hPsiVert_1 : ∀ u : R3, (psiVert u) 1 = u 1 := fun _ => rfl
  have hPsiVert_lt2 : ∀ u : R3, |(psiVert u) 2| < 2 := fun u => hTau1_abs_lt2 (u 2)
  have hPsiVert_id : ∀ u : R3, |u 2| ≤ 1 → psiVert u = u := by
    intro u hu
    ext i
    fin_cases i <;> simp only [hFin0, hFin1, hFin2, psiVert, hMk0, hMk1, hMk2, hTau1_id (u 2) hu]
  have hLeft_psiVert : ∀ u : R3, psiVertInv (psiVert u) = u := by
    intro u; ext i
    fin_cases i <;> simp only [hFin0, hFin1, hFin2, psiVert, psiVertInv, hMk0, hMk1, hMk2, hLeft_tau1]
  have hRight_psiVert : ∀ x : R3, |x 2| < 2 → psiVert (psiVertInv x) = x := by
    intro x hx; ext i
    fin_cases i <;> simp only [hFin0, hFin1, hFin2, psiVert, psiVertInv, hMk0, hMk1, hMk2,
      hRight_tau1 (x 2) (abs_lt.mp hx)]
  have hContOn_psiVertInv : ContinuousOn psiVertInv {x : R3 | |x 2| < 2} := by
    refine hContOn_mkR3 (fun x : R3 => x 0) (fun x : R3 => x 1) (fun x : R3 => tau1Inv (x 2))
      (hCont_coord 0).continuousOn (hCont_coord 1).continuousOn ?_
    exact hContOn_tau1Inv.comp (hCont_coord 2).continuousOn (fun x hx => abs_lt.mp hx)

  
  have hCollar_g2_inv : ∀ w : R3, c₁ ≤ max (|w 0|) (|w 1|) → g_2_inv w = w := by
    intro w hw
    have h1 : g_2 w = w := hCollar_g2 w hw
    calc g_2_inv w = g_2_inv (g_2 w) := by rw [h1]
      _ = w := hLeft_g2 w
  have hPres_g2 : ∀ u : R3, max (|u 0|) (|u 1|) < c₁ → max (|(g_2 u) 0|) (|(g_2 u) 1|) < c₁ := by
    intro u hlt
    by_contra hge
    have hEq : g_2_inv (g_2 u) = g_2 u := hCollar_g2_inv (g_2 u) (not_lt.mp hge)
    rw [hLeft_g2 u] at hEq
    rw [← hEq] at hge
    exact hge hlt
  have hPres_g2_inv : ∀ w : R3, max (|w 0|) (|w 1|) < c₁ →
      max (|(g_2_inv w) 0|) (|(g_2_inv w) 1|) < c₁ := by
    intro w hlt
    by_contra hge
    have hEq : g_2 (g_2_inv w) = g_2_inv w := hCollar_g2 (g_2_inv w) (not_lt.mp hge)
    rw [hRight_g2 w] at hEq
    rw [← hEq] at hge
    exact hge hlt
  have hDrift_g2_inv : ∀ w : R3, |(g_2_inv w) 2 - w 2| ≤ 6 := by
    intro w
    have hd := hDrift_g2 (g_2_inv w)
    rw [hRight_g2 w, abs_sub_comm] at hd
    exact hd

  let pl3_pos : ℝ → ℝ → ℝ → ℝ → ℝ := fun α β γ t =>
    let u := max t 0
    (β / α) * min u α +
      ((γ - β) / (γ - α)) * min (max (u - α) 0) (γ - α) +
      max (u - γ) 0
  let pl3 : ℝ → ℝ → ℝ → ℝ → ℝ := fun α β γ t =>
    pl3_pos α β γ t - pl3_pos α β γ (-t)

  have hPl3Pos_nonpos : ∀ α β γ t : ℝ, 0 < α → α < γ → t ≤ 0 → pl3_pos α β γ t = 0 := by
    intro α β γ t hα hαγ ht
    dsimp only [pl3_pos]
    rw [max_eq_right ht, min_eq_left (le_of_lt hα), max_eq_right (by linarith),
        min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  have hPl3Pos_seg1 : ∀ α β γ t : ℝ, 0 < α → α < γ → 0 ≤ t → t ≤ α →
      pl3_pos α β γ t = (β / α) * t := by
    intro α β γ t _ hαγ ht0 htα
    dsimp only [pl3_pos]
    rw [max_eq_left ht0, min_eq_left htα, max_eq_right (by linarith),
        min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  have hPl3Pos_seg2 : ∀ α β γ t : ℝ, 0 < α → α < γ → α ≤ t → t ≤ γ →
      pl3_pos α β γ t = β + ((γ - β) / (γ - α)) * (t - α) := by
    intro α β γ t hα _ htα htγ
    dsimp only [pl3_pos]
    rw [max_eq_left (by linarith), min_eq_right htα, div_mul_cancel₀ β (ne_of_gt hα),
        max_eq_left (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  have hPl3Pos_seg3 : ∀ α β γ t : ℝ, 0 < α → α < γ → γ ≤ t →
      pl3_pos α β γ t = t := by
    intro α β γ t hα hαγ htγ
    dsimp only [pl3_pos]
    rw [max_eq_left (by linarith), min_eq_right (by linarith), div_mul_cancel₀ β (ne_of_gt hα),
        max_eq_left (by linarith), min_eq_right (by linarith),
        div_mul_cancel₀ (γ - β) (by linarith), max_eq_left (by linarith)]
    ring
  have hPl3Pos_nonneg : ∀ α β γ t : ℝ, 0 < α → 0 < β → α < γ → β < γ →
      0 ≤ pl3_pos α β γ t := by
    intro α β γ t hα hβ hαγ hβγ
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [hPl3Pos_nonpos α β γ t hα hαγ ht0]
    · rcases le_or_gt t α with htα | htα
      · rw [hPl3Pos_seg1 α β γ t hα hαγ (le_of_lt ht0) htα]; positivity
      · rcases le_or_gt t γ with htγ | htγ
        · rw [hPl3Pos_seg2 α β γ t hα hαγ (le_of_lt htα) htγ]
          have hd : 0 ≤ (γ - β) / (γ - α) := div_nonneg (by linarith) (by linarith)
          exact add_nonneg (le_of_lt hβ) (mul_nonneg hd (by linarith))
        · rw [hPl3Pos_seg3 α β γ t hα hαγ (le_of_lt htγ)]; linarith
  have hPl3Pos_inv : ∀ α β γ t : ℝ, 0 < α → 0 < β → α < γ → β < γ → 0 ≤ t →
      pl3_pos β α γ (pl3_pos α β γ t) = t := by
    intro α β γ t hα hβ hαγ hβγ ht0
    rcases le_or_gt t α with htα | htα
    · rw [hPl3Pos_seg1 α β γ t hα hαγ ht0 htα]
      have hv0 : 0 ≤ (β / α) * t := mul_nonneg (div_nonneg (le_of_lt hβ) (le_of_lt hα)) ht0
      have hvβ : (β / α) * t ≤ β := by
        calc (β / α) * t ≤ (β / α) * α :=
              mul_le_mul_of_nonneg_left htα (div_nonneg (le_of_lt hβ) (le_of_lt hα))
          _ = β := div_mul_cancel₀ β (ne_of_gt hα)
      rw [hPl3Pos_seg1 β α γ ((β / α) * t) hβ hβγ hv0 hvβ]
      field_simp [ne_of_gt hα, ne_of_gt hβ]
    · rcases le_or_gt t γ with htγ | htγ
      · rw [hPl3Pos_seg2 α β γ t hα hαγ (le_of_lt htα) htγ]
        let v := β + ((γ - β) / (γ - α)) * (t - α)
        have hd : 0 ≤ (γ - β) / (γ - α) := div_nonneg (by linarith) (by linarith)
        have hvβ : β ≤ v := by dsimp [v]; linarith [mul_nonneg hd (show 0 ≤ t - α by linarith)]
        have hvγ : v ≤ γ := by
          dsimp [v]
          have hm : ((γ - β) / (γ - α)) * (t - α) ≤ ((γ - β) / (γ - α)) * (γ - α) :=
            mul_le_mul_of_nonneg_left (by linarith) hd
          rw [div_mul_cancel₀ (γ - β) (by linarith)] at hm
          linarith
        rw [hPl3Pos_seg2 β α γ v hβ hβγ hvβ hvγ]
        dsimp [v]
        have h1 : γ - α ≠ 0 := by linarith
        have h2 : γ - β ≠ 0 := by linarith
        field_simp [h1, h2]
        ring
      · rw [hPl3Pos_seg3 α β γ t hα hαγ (le_of_lt htγ),
            hPl3Pos_seg3 β α γ t hβ hβγ (le_of_lt htγ)]

  have hPl3_odd : ∀ α β γ t : ℝ, pl3 α β γ (-t) = -pl3 α β γ t := by
    intro α β γ t; dsimp only [pl3]; rw [neg_neg]; ring
  have hPl3_nonneg_eq : ∀ α β γ t : ℝ, 0 < α → α < γ → 0 ≤ t →
      pl3 α β γ t = pl3_pos α β γ t := by
    intro α β γ t hα hαγ ht
    dsimp only [pl3]
    rw [hPl3Pos_nonpos α β γ (-t) hα hαγ (by linarith), sub_zero]
  have hPl3_abs : ∀ α β γ t : ℝ, 0 < α → 0 < β → α < γ → β < γ →
      |pl3 α β γ t| = pl3_pos α β γ |t| := by
    intro α β γ t hα hβ hαγ hβγ
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht, hPl3_nonneg_eq α β γ t hα hαγ ht,
          abs_of_nonneg (hPl3Pos_nonneg α β γ t hα hβ hαγ hβγ)]
    · have hnt : 0 ≤ -t := by linarith
      rw [show pl3 α β γ t = -pl3 α β γ (-t) by linarith [hPl3_odd α β γ t],
          abs_neg, abs_of_neg (not_le.mp ht), hPl3_nonneg_eq α β γ (-t) hα hαγ hnt,
          abs_of_nonneg (hPl3Pos_nonneg α β γ (-t) hα hβ hαγ hβγ)]
  have hPl3_inv : ∀ α β γ t : ℝ, 0 < α → 0 < β → α < γ → β < γ →
      pl3 β α γ (pl3 α β γ t) = t := by
    intro α β γ t hα hβ hαγ hβγ
    by_cases ht : 0 ≤ t
    · rw [hPl3_nonneg_eq α β γ t hα hαγ ht,
          hPl3_nonneg_eq β α γ (pl3_pos α β γ t) hβ hβγ (hPl3Pos_nonneg α β γ t hα hβ hαγ hβγ),
          hPl3Pos_inv α β γ t hα hβ hαγ hβγ ht]
    · have hnt : 0 ≤ -t := by linarith
      have h1 : pl3 α β γ t = -pl3 α β γ (-t) := by linarith [hPl3_odd α β γ t]
      rw [h1, hPl3_odd β α γ (pl3 α β γ (-t)),
          hPl3_nonneg_eq α β γ (-t) hα hαγ hnt,
          hPl3_nonneg_eq β α γ _ hβ hβγ (hPl3Pos_nonneg α β γ (-t) hα hβ hαγ hβγ),
          hPl3Pos_inv α β γ (-t) hα hβ hαγ hβγ hnt, neg_neg]
  have hPl3_id : ∀ α γ t : ℝ, 0 < α → α < γ → pl3 α α γ t = t := by
    intro α γ t hα hαγ
    have hPosId : ∀ u : ℝ, 0 ≤ u → pl3_pos α α γ u = u := by
      intro u hu
      rcases le_or_gt u α with huα | huα
      · rw [hPl3Pos_seg1 α α γ u hα hαγ hu huα, div_self (ne_of_gt hα), one_mul]
      · rcases le_or_gt u γ with huγ | huγ
        · rw [hPl3Pos_seg2 α α γ u hα hαγ (le_of_lt huα) huγ, div_self (by linarith)]; ring
        · exact hPl3Pos_seg3 α α γ u hα hαγ (le_of_lt huγ)
    by_cases ht : 0 ≤ t
    · rw [hPl3_nonneg_eq α α γ t hα hαγ ht, hPosId t ht]
    · calc pl3 α α γ t = -pl3 α α γ (-t) := by linarith [hPl3_odd α α γ t]
        _ = -(-t) := by rw [hPl3_nonneg_eq α α γ (-t) hα hαγ (by linarith), hPosId (-t) (by linarith)]
        _ = t := neg_neg t
  have hPl3_lt_first : ∀ α β γ t : ℝ, 0 < α → 0 < β → α < γ → β < γ →
      (|pl3 α β γ t| < β ↔ |t| < α) := by
    intro α β γ t hα hβ hαγ hβγ
    rw [hPl3_abs α β γ t hα hβ hαγ hβγ]
    constructor
    · intro hlt
      by_contra hge
      have hge' : α ≤ |t| := not_lt.mp hge
      rcases le_or_gt |t| γ with htγ | htγ
      · rw [hPl3Pos_seg2 α β γ |t| hα hαγ hge' htγ] at hlt
        have hd : 0 ≤ (γ - β) / (γ - α) := div_nonneg (by linarith) (by linarith)
        linarith [mul_nonneg hd (show 0 ≤ |t| - α by linarith)]
      · rw [hPl3Pos_seg3 α β γ |t| hα hαγ (le_of_lt htγ)] at hlt
        linarith
    · intro hlt
      rw [hPl3Pos_seg1 α β γ |t| hα hαγ (abs_nonneg t) (le_of_lt hlt)]
      calc (β / α) * |t| < (β / α) * α := mul_lt_mul_of_pos_left hlt (div_pos hβ hα)
        _ = β := div_mul_cancel₀ β (ne_of_gt hα)
  have hPl3_lt_second : ∀ α β γ t : ℝ, 0 < α → 0 < β → α < γ → β < γ →
      (|pl3 α β γ t| < γ ↔ |t| < γ) := by
    intro α β γ t hα hβ hαγ hβγ
    rw [hPl3_abs α β γ t hα hβ hαγ hβγ]
    constructor
    · intro hlt
      by_contra hge
      rw [hPl3Pos_seg3 α β γ |t| hα hαγ (not_lt.mp hge)] at hlt
      exact hge hlt
    · intro hlt
      rcases le_or_gt |t| α with htα | htα
      · rw [hPl3Pos_seg1 α β γ |t| hα hαγ (abs_nonneg t) htα]
        have hm : (β / α) * |t| ≤ β := by
          calc (β / α) * |t| ≤ (β / α) * α :=
                mul_le_mul_of_nonneg_left htα (div_nonneg (le_of_lt hβ) (le_of_lt hα))
            _ = β := div_mul_cancel₀ β (ne_of_gt hα)
        linarith
      · rw [hPl3Pos_seg2 α β γ |t| hα hαγ (le_of_lt htα) (le_of_lt hlt)]
        have hd : 0 < (γ - β) / (γ - α) := div_pos (by linarith) (by linarith)
        have hm : ((γ - β) / (γ - α)) * (|t| - α) < ((γ - β) / (γ - α)) * (γ - α) :=
          mul_lt_mul_of_pos_left (by linarith) hd
        rw [div_mul_cancel₀ (γ - β) (by linarith)] at hm
        linarith

  
  let sq_pos : ℝ → ℝ := fun t => min (max t 0) 8 + (1 - (1 + max 0 (t - 8))⁻¹)
  let sq : ℝ → ℝ := fun t => sq_pos t - sq_pos (-t)
  let sq_inv_pos : ℝ → ℝ := fun s => min (max s 0) 8 + ((9 - max s 8)⁻¹ - 1)
  let sq_inv : ℝ → ℝ := fun s => sq_inv_pos s - sq_inv_pos (-s)

  have hSqPos_nonpos : ∀ t : ℝ, t ≤ 0 → sq_pos t = 0 := by
    intro t ht
    dsimp only [sq_pos]
    rw [max_eq_right ht, min_eq_left (by norm_num), max_eq_left (show t - 8 ≤ 0 by linarith)]
    norm_num
  have hSqPos_mid : ∀ t : ℝ, 0 ≤ t → t ≤ 8 → sq_pos t = t := by
    intro t ht0 ht8
    dsimp only [sq_pos]
    rw [max_eq_left ht0, min_eq_left ht8, max_eq_left (show t - 8 ≤ 0 by linarith)]
    norm_num
  have hSqPos_hi : ∀ t : ℝ, 8 ≤ t → sq_pos t = 9 - (t - 7)⁻¹ := by
    intro t ht8
    dsimp only [sq_pos]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ t), min_eq_right ht8,
        max_eq_right (show (0 : ℝ) ≤ t - 8 by linarith),
        show 1 + (t - 8) = t - 7 by ring]
    ring
  have hSq_odd : ∀ t : ℝ, sq (-t) = -sq t := by
    intro t; dsimp only [sq]; rw [neg_neg]; ring
  have hSq_nonneg_eq : ∀ t : ℝ, 0 ≤ t → sq t = sq_pos t := by
    intro t ht; dsimp only [sq]; rw [hSqPos_nonpos (-t) (by linarith), sub_zero]
  have hSq_id : ∀ t : ℝ, |t| ≤ 8 → sq t = t := by
    intro t ht
    rcases abs_le.mp ht with ⟨hlo, hhi⟩
    by_cases ht0 : 0 ≤ t
    · rw [hSq_nonneg_eq t ht0, hSqPos_mid t ht0 hhi]
    · calc sq t = -sq (-t) := by linarith [hSq_odd t]
        _ = -(-t) := by rw [hSq_nonneg_eq (-t) (by linarith), hSqPos_mid (-t) (by linarith) (by linarith)]
        _ = t := neg_neg t
  have hSq_lt9 : ∀ t : ℝ, |sq t| < 9 := by
    have hNonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ sq u ∧ sq u < 9 := by
      intro u hu
      rw [hSq_nonneg_eq u hu]
      rcases le_or_gt u 8 with hle | hgt
      · rw [hSqPos_mid u hu hle]; exact ⟨hu, by linarith⟩
      · rw [hSqPos_hi u (le_of_lt hgt)]
        have hpos : 0 < (u - 7)⁻¹ := inv_pos.mpr (by linarith)
        have hlt1 : (u - 7)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        exact ⟨by linarith, by linarith⟩
    intro t
    by_cases ht0 : 0 ≤ t
    · obtain ⟨h0, h9⟩ := hNonneg t ht0
      exact abs_lt.mpr ⟨by linarith, h9⟩
    · obtain ⟨h0, h9⟩ := hNonneg (-t) (by linarith)
      rw [show sq t = -sq (-t) by linarith [hSq_odd t], abs_neg, abs_of_nonneg h0]
      exact h9

  have hSqInvPos_nonpos : ∀ s : ℝ, s ≤ 0 → sq_inv_pos s = 0 := by
    intro s hs
    dsimp only [sq_inv_pos]
    rw [max_eq_right hs, min_eq_left (by norm_num), max_eq_right (show s ≤ 8 by linarith)]
    norm_num
  have hSqInvPos_mid : ∀ s : ℝ, 0 ≤ s → s ≤ 8 → sq_inv_pos s = s := by
    intro s hs0 hs8
    dsimp only [sq_inv_pos]
    rw [max_eq_left hs0, min_eq_left hs8, max_eq_right hs8]
    norm_num
  have hSqInvPos_hi : ∀ s : ℝ, 8 ≤ s → sq_inv_pos s = 7 + (9 - s)⁻¹ := by
    intro s hs8
    dsimp only [sq_inv_pos]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ s), min_eq_right hs8, max_eq_left hs8]
    ring
  have hSqInv_odd : ∀ s : ℝ, sq_inv (-s) = -sq_inv s := by
    intro s; dsimp only [sq_inv]; rw [neg_neg]; ring
  have hSqInv_nonneg_eq : ∀ s : ℝ, 0 ≤ s → sq_inv s = sq_inv_pos s := by
    intro s hs; dsimp only [sq_inv]; rw [hSqInvPos_nonpos (-s) (by linarith), sub_zero]
  have hSqInv_id : ∀ s : ℝ, |s| ≤ 8 → sq_inv s = s := by
    intro s hs
    rcases abs_le.mp hs with ⟨hlo, hhi⟩
    by_cases hs0 : 0 ≤ s
    · rw [hSqInv_nonneg_eq s hs0, hSqInvPos_mid s hs0 hhi]
    · calc sq_inv s = -sq_inv (-s) := by linarith [hSqInv_odd s]
        _ = -(-s) := by rw [hSqInv_nonneg_eq (-s) (by linarith), hSqInvPos_mid (-s) (by linarith) (by linarith)]
        _ = s := neg_neg s
  have hSq_left : ∀ t : ℝ, sq_inv (sq t) = t := by
    have hPos : ∀ u : ℝ, 0 ≤ u → sq_inv (sq u) = u := by
      intro u hu
      rcases le_or_gt u 8 with hle | hgt
      · have habs : |u| ≤ 8 := abs_le.mpr ⟨by linarith, hle⟩
        rw [hSq_id u habs, hSqInv_id u habs]
      · have hsq_eq : sq u = 9 - (u - 7)⁻¹ := by
          rw [hSq_nonneg_eq u hu, hSqPos_hi u (le_of_lt hgt)]
        have hlt1 : (u - 7)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        have hsq_ge8 : 8 ≤ sq u := by rw [hsq_eq]; linarith
        rw [hSqInv_nonneg_eq (sq u) (by linarith), hSqInvPos_hi (sq u) hsq_ge8,
            hsq_eq, sub_sub_cancel, inv_inv]
        ring
    intro t
    by_cases ht0 : 0 ≤ t
    · exact hPos t ht0
    · calc sq_inv (sq t) = sq_inv (-sq (-t)) := by rw [hSq_odd, neg_neg]
        _ = -sq_inv (sq (-t)) := hSqInv_odd (sq (-t))
        _ = -(-t) := by rw [hPos (-t) (by linarith)]
        _ = t := neg_neg t
  have hSq_right : ∀ s : ℝ, |s| < 9 → sq (sq_inv s) = s := by
    have hPos : ∀ u : ℝ, 0 ≤ u → u < 9 → sq (sq_inv u) = u := by
      intro u hu0 hu9
      rcases le_or_gt u 8 with hle | hgt
      · have habs : |u| ≤ 8 := abs_le.mpr ⟨by linarith, hle⟩
        rw [hSqInv_id u habs, hSq_id u habs]
      · have hinv_eq : sq_inv u = 7 + (9 - u)⁻¹ := by
          rw [hSqInv_nonneg_eq u hu0, hSqInvPos_hi u (le_of_lt hgt)]
        have hgt1 : 1 < (9 - u)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
        have hinv_ge8 : 8 ≤ sq_inv u := by rw [hinv_eq]; linarith
        rw [hSq_nonneg_eq (sq_inv u) (by linarith), hSqPos_hi (sq_inv u) hinv_ge8,
            hinv_eq, show 7 + (9 - u)⁻¹ - 7 = (9 - u)⁻¹ by ring, inv_inv]
        ring
    intro s hs
    rcases abs_lt.mp hs with ⟨hlo, hhi⟩
    by_cases hs0 : 0 ≤ s
    · exact hPos s hs0 hhi
    · calc sq (sq_inv s) = sq (-sq_inv (-s)) := by rw [hSqInv_odd, neg_neg]
        _ = -sq (sq_inv (-s)) := hSq_odd (sq_inv (-s))
        _ = -(-s) := by rw [hPos (-s) (by linarith) (by linarith)]
        _ = s := neg_neg s
  have hSqInv_abs : ∀ s : ℝ, |s| < 9 → |sq_inv s| = sq_inv |s| := by
    have hNonneg : ∀ u : ℝ, 0 ≤ u → u < 9 → 0 ≤ sq_inv u := by
      intro u hu0 hu9
      rw [hSqInv_nonneg_eq u hu0]
      rcases le_or_gt u 8 with hle | hgt
      · rw [hSqInvPos_mid u hu0 hle]; exact hu0
      · rw [hSqInvPos_hi u (le_of_lt hgt)]
        have hpos : 0 < (9 - u)⁻¹ := inv_pos.mpr (by linarith)
        linarith
    intro s hs
    by_cases hs0 : 0 ≤ s
    · rw [abs_of_nonneg hs0, abs_of_nonneg (hNonneg s hs0 (abs_lt.mp hs).2)]
    · have hns0 : 0 ≤ -s := by linarith
      have hns9 : -s < 9 := by linarith [(abs_lt.mp hs).1]
      rw [abs_of_neg (not_le.mp hs0),
          show sq_inv s = -sq_inv (-s) by linarith [hSqInv_odd s],
          abs_neg, abs_of_nonneg (hNonneg (-s) hns0 hns9)]

  have hCont_den_sq : Continuous (fun r : ℝ => 1 + max 0 (r - 8)) :=
    continuous_const.add (continuous_const.max (continuous_id.sub continuous_const))
  have hDen_sq_ne : ∀ r : ℝ, 1 + max 0 (r - 8) ≠ 0 :=
    fun r => ne_of_gt (by linarith [le_max_left (0 : ℝ) (r - 8)])
  have hCont_sq_pos : Continuous sq_pos :=
    ((continuous_id.max continuous_const).min continuous_const).add
      (continuous_const.sub (hCont_den_sq.inv₀ hDen_sq_ne))
  have hCont_sq : Continuous sq :=
    hCont_sq_pos.sub (hCont_sq_pos.comp continuous_neg)

  have hContOn_sq_inv_pos : ContinuousOn sq_inv_pos {s : ℝ | s < 9} := by
    have h1 : Continuous (fun s : ℝ => min (max s 0) 8) :=
      (continuous_id.max continuous_const).min continuous_const
    have h2 : Continuous (fun s : ℝ => 9 - max s 8) :=
      continuous_const.sub (continuous_id.max continuous_const)
    exact h1.continuousOn.add
      ((h2.continuousOn.inv₀ (fun s hs => ne_of_gt (sub_pos.mpr (max_lt hs (by norm_num))))).sub
        continuousOn_const)
  have hSub_pos9 : {s : ℝ | |s| < 9} ⊆ {s : ℝ | s < 9} :=
    fun s hs => show s < 9 from (abs_lt.mp (show |s| < 9 from hs)).2
  have hMaps_neg9 : Set.MapsTo Neg.neg {s : ℝ | |s| < 9} {s : ℝ | s < 9} :=
    fun s hs => show -s < 9 by linarith [(abs_lt.mp (show |s| < 9 from hs)).1]
  have hContOn_sq_inv : ContinuousOn sq_inv {s : ℝ | |s| < 9} :=
    (hContOn_sq_inv_pos.mono hSub_pos9).sub
      (hContOn_sq_inv_pos.comp continuous_neg.continuousOn hMaps_neg9)

  
  let w_of : ℝ → ℝ := fun r => c₁ / (1 + max 0 (r - 8))
  have hw_pos : ∀ r : ℝ, 0 < w_of r := by
    intro r; dsimp [w_of]; exact div_pos hc₁_pos (by linarith [le_max_left (0 : ℝ) (r - 8)])
  have hw_le_c₁ : ∀ r : ℝ, w_of r ≤ c₁ := by
    intro r; dsimp [w_of]
    exact div_le_self (le_of_lt hc₁_pos) (by linarith [le_max_left (0 : ℝ) (r - 8)])
  have hw_lt_c₂ : ∀ r : ℝ, w_of r < c₂ :=
    fun r => lt_of_le_of_lt (hw_le_c₁ r) hc₁_lt_c₂
  have hCont_w : Continuous w_of := continuous_const.div hCont_den_sq hDen_sq_ne

  have hw_sq_inv : ∀ s : ℝ, |s| < 9 → w_of |sq_inv s| = c₁ * min 1 (9 - |s|) := by
    intro s hs
    rw [hSqInv_abs s hs]
    set u := |s|
    have hu0 : 0 ≤ u := abs_nonneg s
    have hu9 : u < 9 := hs
    rcases le_or_gt u 8 with hle | hgt
    · rw [hSqInv_nonneg_eq u hu0, hSqInvPos_mid u hu0 hle, min_eq_left (by linarith), mul_one]
      dsimp only [w_of]
      rw [max_eq_left (by linarith), add_zero, div_one]
    · rw [hSqInv_nonneg_eq u hu0, hSqInvPos_hi u (le_of_lt hgt), min_eq_right (by linarith)]
      have hgt1 : 1 < (9 - u)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
      dsimp only [w_of]
      have hmax : max 0 (7 + (9 - u)⁻¹ - 8) = (9 - u)⁻¹ - 1 :=
        (max_eq_right (by linarith)).trans (by ring)
      rw [hmax, show 1 + ((9 - u)⁻¹ - 1) = (9 - u)⁻¹ by ring, div_inv_eq_mul]

  let σ_pinch : R3 → R3 := fun u =>
    let w := w_of |u 2|
    BraidClosure.mkR3 (pl3 c₁ w c₂ (u 0)) (pl3 c₁ w c₂ (u 1)) (sq (u 2))
  let σ_pinch_inv : R3 → R3 := fun z =>
    let w := w_of |sq_inv (z 2)|
    BraidClosure.mkR3 (pl3 w c₁ c₂ (z 0)) (pl3 w c₁ c₂ (z 1)) (sq_inv (z 2))

  have hCont_σ : Continuous σ_pinch := by
    have hCw : Continuous (fun u : R3 => w_of |u 2|) := hCont_w.comp (hCont_coord 2).abs
    have hCpl : ∀ (i : Fin 3), Continuous (fun u : R3 => pl3 c₁ (w_of |u 2|) c₂ (u i)) := by
      intro i
      have hCpos : ∀ (g : R3 → ℝ), Continuous g →
          Continuous (fun u : R3 => pl3_pos c₁ (w_of |u 2|) c₂ (g u)) := by
        intro g hg
        let cu : R3 → ℝ := fun u => max (g u) 0
        have hCu : Continuous cu := hg.max continuous_const
        exact (((hCw.div_const c₁).mul (hCu.min continuous_const)).add
          (((continuous_const.sub hCw).div_const (c₂ - c₁)).mul
            (((hCu.sub continuous_const).max continuous_const).min continuous_const))).add
          ((hCu.sub continuous_const).max continuous_const)
      exact (hCpos (fun u => u i) (hCont_coord i)).sub
        (hCpos (fun u => -(u i)) (hCont_coord i).neg)
    exact hCont_mkR3 _ _ _ (hCpl 0) (hCpl 1) (hCont_sq.comp (hCont_coord 2))

  let V_z9 : Set R3 := {z : R3 | |z 2| < 9}
  have hOpen_Vz9 : IsOpen V_z9 := isOpen_lt (hCont_coord 2).abs continuous_const
  have hContOn_σinv : ContinuousOn σ_pinch_inv V_z9 := by
    let σ_from_t : ℝ × R3 → R3 := fun p =>
      let w := w_of |p.1|
      BraidClosure.mkR3 (pl3 w c₁ c₂ (p.2 0)) (pl3 w c₁ c₂ (p.2 1)) p.1
    have hCont_from_t : Continuous σ_from_t := by
      have hCw : Continuous (fun p : ℝ × R3 => w_of |p.1|) := hCont_w.comp continuous_fst.abs
      have hCpl : ∀ (i : Fin 3), Continuous (fun p : ℝ × R3 => pl3 (w_of |p.1|) c₁ c₂ (p.2 i)) := by
        intro i
        have hCpos : ∀ (g : ℝ × R3 → ℝ), Continuous g →
            Continuous (fun p : ℝ × R3 => pl3_pos (w_of |p.1|) c₁ c₂ (g p)) := by
          intro g hg
          let cv : ℝ × R3 → ℝ := fun p => max (g p) 0
          have hCv : Continuous cv := hg.max continuous_const
          have h1 : Continuous (fun p : ℝ × R3 => (c₁ / w_of |p.1|) * min (cv p) (w_of |p.1|)) :=
            (continuous_const.div hCw (fun p => ne_of_gt (hw_pos |p.1|))).mul (hCv.min hCw)
          have h2 : Continuous (fun p : ℝ × R3 => ((c₂ - c₁) / (c₂ - w_of |p.1|)) *
              min (max (cv p - w_of |p.1|) 0) (c₂ - w_of |p.1|)) :=
            (continuous_const.div (continuous_const.sub hCw)
              (fun p => ne_of_gt (show 0 < c₂ - w_of |p.1| by linarith [hw_lt_c₂ |p.1|]))).mul
              (((hCv.sub hCw).max continuous_const).min (continuous_const.sub hCw))
          exact (h1.add h2).add ((hCv.sub continuous_const).max continuous_const)
        exact (hCpos (fun p => p.2 i) ((hCont_coord i).comp continuous_snd)).sub
          (hCpos (fun p => -(p.2 i)) ((hCont_coord i).comp continuous_snd).neg)
      exact hCont_mkR3 _ _ _ (hCpl 0) (hCpl 1) continuous_fst
    have hCu2 : ContinuousOn (fun z : R3 => sq_inv (z 2)) V_z9 :=
      hContOn_sq_inv.comp (hCont_coord 2).continuousOn (fun _ hz => hz)
    exact (hCont_from_t.comp_continuousOn (hCu2.prodMk continuousOn_id)).congr (fun _ _ => rfl)

  have hσ_id_le8 : ∀ u : R3, |u 2| ≤ 8 → σ_pinch u = u := by
    intro u hle
    have hw_eq : w_of |u 2| = c₁ := by
      dsimp only [w_of]; rw [max_eq_left (by linarith), add_zero, div_one]
    ext i
    fin_cases i <;> simp only [hFin0, hFin1, hFin2, σ_pinch, hMk0, hMk1, hMk2]
    · rw [hw_eq, hPl3_id c₁ c₂ (u 0) hc₁_pos hc₁_lt_c₂]
    · rw [hw_eq, hPl3_id c₁ c₂ (u 1) hc₁_pos hc₁_lt_c₂]
    · exact hSq_id (u 2) hle

  have hσinv_id_le8 : ∀ z : R3, |z 2| ≤ 8 → σ_pinch_inv z = z := by
    intro z hle
    have hsqi : sq_inv (z 2) = z 2 := hSqInv_id (z 2) hle
    have hw_eq : w_of |sq_inv (z 2)| = c₁ := by
      rw [hsqi]; dsimp only [w_of]; rw [max_eq_left (by linarith), add_zero, div_one]
    ext i
    fin_cases i <;> simp only [hFin0, hFin1, hFin2, σ_pinch_inv, hMk0, hMk1, hMk2]
    · rw [hw_eq, hPl3_id c₁ c₂ (z 0) hc₁_pos hc₁_lt_c₂]
    · rw [hw_eq, hPl3_id c₁ c₂ (z 1) hc₁_pos hc₁_lt_c₂]
    · exact hsqi

  have hσ_z2_lt9 : ∀ u : R3, |(σ_pinch u) 2| < 9 := fun u => hSq_lt9 (u 2)

  have hσ_left : ∀ u : R3, σ_pinch_inv (σ_pinch u) = u := by
    intro u
    have hz2 : sq_inv ((σ_pinch u) 2) = u 2 := hSq_left (u 2)
    ext i
    fin_cases i <;> simp only [hFin0, hFin1, hFin2, σ_pinch_inv, hMk0, hMk1, hMk2]
    · rw [hz2]
      exact hPl3_inv c₁ (w_of |u 2|) c₂ (u 0) hc₁_pos (hw_pos _) hc₁_lt_c₂ (hw_lt_c₂ _)
    · rw [hz2]
      exact hPl3_inv c₁ (w_of |u 2|) c₂ (u 1) hc₁_pos (hw_pos _) hc₁_lt_c₂ (hw_lt_c₂ _)
    · exact hz2

  have hσ_right : ∀ z : R3, |z 2| < 9 → σ_pinch (σ_pinch_inv z) = z := by
    intro z hz
    have hu2 : (σ_pinch_inv z) 2 = sq_inv (z 2) := rfl
    ext i
    fin_cases i <;> simp only [hFin0, hFin1, hFin2, σ_pinch, hMk0, hMk1, hMk2]
    · rw [hu2]
      exact hPl3_inv (w_of |sq_inv (z 2)|) c₁ c₂ (z 0) (hw_pos _) hc₁_pos (hw_lt_c₂ _) hc₁_lt_c₂
    · rw [hu2]
      exact hPl3_inv (w_of |sq_inv (z 2)|) c₁ c₂ (z 1) (hw_pos _) hc₁_pos (hw_lt_c₂ _) hc₁_lt_c₂
    · rw [hu2]
      exact hSq_right (z 2) hz

  
  let U_box : Set R3 := twoHandleOpen c₂ 9
  have hOpen_Ubox : IsOpen U_box :=
    (isOpen_lt (hCont_coord 0).abs continuous_const).inter
      ((isOpen_lt (hCont_coord 1).abs continuous_const).inter
        (isOpen_lt (hCont_coord 2).abs continuous_const))

  let pinchConj : (R3 → R3) → R3 → R3 := fun f z =>
    if z ∈ U_box then σ_pinch (f (σ_pinch_inv z)) else z

  have hPinchProps : ∀ (f : R3 → R3),
      Continuous f →
      (∀ u : R3, c₁ ≤ max (|u 0|) (|u 1|) → f u = u) →
      (∀ u : R3, max (|u 0|) (|u 1|) < c₁ → max (|(f u) 0|) (|(f u) 1|) < c₁) →
      (∀ u : R3, |(f u) 2 - u 2| ≤ 6) →
      Set.MapsTo (pinchConj f) U_box U_box ∧
      (∀ z : R3, c₁ * min 1 (9 - |z 2|) ≤ max (|z 0|) (|z 1|) → pinchConj f z = z) ∧
      Continuous (pinchConj f) := by
    intro f hCf hColf hPresf hDriftf
    have hInv_lat : ∀ z ∈ U_box, |(σ_pinch_inv z) 0| < c₂ ∧ |(σ_pinch_inv z) 1| < c₂ := by
      intro z ⟨hz0, hz1, _⟩
      exact ⟨(hPl3_lt_second (w_of |sq_inv (z 2)|) c₁ c₂ (z 0)
               (hw_pos _) hc₁_pos (hw_lt_c₂ _) hc₁_lt_c₂).mpr hz0,
             (hPl3_lt_second (w_of |sq_inv (z 2)|) c₁ c₂ (z 1)
               (hw_pos _) hc₁_pos (hw_lt_c₂ _) hc₁_lt_c₂).mpr hz1⟩
    have hMaps_U : Set.MapsTo (pinchConj f) U_box U_box := by
      intro z hz
      dsimp only [pinchConj]
      simp only [hz, ↓reduceIte]
      obtain ⟨hu0_c2, hu1_c2⟩ := hInv_lat z hz
      set u := σ_pinch_inv z
      have hfu_lat : |(f u) 0| < c₂ ∧ |(f u) 1| < c₂ := by
        rcases lt_or_ge (max (|u 0|) (|u 1|)) c₁ with hlt | hge
        · have hp := hPresf u hlt
          exact ⟨lt_trans (lt_of_le_of_lt (le_max_left _ _) hp) hc₁_lt_c₂,
                 lt_trans (lt_of_le_of_lt (le_max_right _ _) hp) hc₁_lt_c₂⟩
        · rw [hColf u hge]; exact ⟨hu0_c2, hu1_c2⟩
      exact ⟨(hPl3_lt_second c₁ (w_of |(f u) 2|) c₂ ((f u) 0)
               hc₁_pos (hw_pos _) hc₁_lt_c₂ (hw_lt_c₂ _)).mpr hfu_lat.1,
             (hPl3_lt_second c₁ (w_of |(f u) 2|) c₂ ((f u) 1)
               hc₁_pos (hw_pos _) hc₁_lt_c₂ (hw_lt_c₂ _)).mpr hfu_lat.2,
             hσ_z2_lt9 (f u)⟩
    have hSeam : ∀ z : R3, c₁ * min 1 (9 - |z 2|) ≤ max (|z 0|) (|z 1|) → pinchConj f z = z := by
      intro z hge
      by_cases hz : z ∈ U_box
      · dsimp only [pinchConj]
        simp only [hz, ↓reduceIte]
        have hw_eq := hw_sq_inv (z 2) hz.2.2
        have hnot_lt : ¬ (max (|(σ_pinch_inv z) 0|) (|(σ_pinch_inv z) 1|) < c₁) := by
          intro hlt
          have h0 : |z 0| < w_of |sq_inv (z 2)| :=
            (hPl3_lt_first (w_of |sq_inv (z 2)|) c₁ c₂ (z 0)
              (hw_pos _) hc₁_pos (hw_lt_c₂ _) hc₁_lt_c₂).mp (lt_of_le_of_lt (le_max_left _ _) hlt)
          have h1 : |z 1| < w_of |sq_inv (z 2)| :=
            (hPl3_lt_first (w_of |sq_inv (z 2)|) c₁ c₂ (z 1)
              (hw_pos _) hc₁_pos (hw_lt_c₂ _) hc₁_lt_c₂).mp (lt_of_le_of_lt (le_max_right _ _) hlt)
          have hm : max (|z 0|) (|z 1|) < w_of |sq_inv (z 2)| := max_lt h0 h1
          rw [hw_eq] at hm
          linarith
        rw [hColf (σ_pinch_inv z) (not_lt.mp hnot_lt), hσ_right z hz.2.2]
      · dsimp only [pinchConj]; simp only [hz, ↓reduceIte]
    refine ⟨hMaps_U, hSeam, ?_⟩
    rw [continuous_iff_continuousAt]
    intro z_star
    by_cases hCase1 : c₁ * min 1 (9 - |z_star 2|) < max (|z_star 0|) (|z_star 1|)
    · have hOpen1 : IsOpen {z : R3 | c₁ * min 1 (9 - |z 2|) < max (|z 0|) (|z 1|)} :=
        isOpen_lt
          (continuous_const.mul (continuous_const.min (continuous_const.sub (hCont_coord 2).abs)))
          ((hCont_coord 0).abs.max (hCont_coord 1).abs)
      refine continuousAt_id.congr ?_
      filter_upwards [hOpen1.mem_nhds hCase1] with z hz
      exact (hSeam z (le_of_lt hz)).symm
    · by_cases hCase2 : 9 < |z_star 2|
      · have hOpen2 : IsOpen {z : R3 | 9 < |z 2|} := isOpen_lt continuous_const (hCont_coord 2).abs
        refine continuousAt_id.congr ?_
        filter_upwards [hOpen2.mem_nhds hCase2] with z hz
        have hnot : z ∉ U_box := fun h => not_lt_of_ge (le_of_lt hz) h.2.2
        dsimp only [pinchConj]; simp only [hnot, ↓reduceIte, id_eq]
      · by_cases hCase3 : |z_star 2| < 9
        · have hlat_le : max (|z_star 0|) (|z_star 1|) ≤ c₁ * min 1 (9 - |z_star 2|) :=
            not_lt.mp hCase1
          have hlat_lt_c2 : max (|z_star 0|) (|z_star 1|) < c₂ := by
            have hmin1 : min (1 : ℝ) (9 - |z_star 2|) ≤ 1 := min_le_left _ _
            have hm : c₁ * min 1 (9 - |z_star 2|) ≤ c₁ := by nlinarith [hc₁_pos]
            linarith
          have hz_in : z_star ∈ U_box :=
            ⟨lt_of_le_of_lt (le_max_left _ _) hlat_lt_c2,
             lt_of_le_of_lt (le_max_right _ _) hlat_lt_c2,
             hCase3⟩
          have hContAt_comp : ContinuousAt (fun z => σ_pinch (f (σ_pinch_inv z))) z_star :=
            hCont_σ.continuousAt.comp
              (hCf.continuousAt.comp (hContOn_σinv.continuousAt (hOpen_Vz9.mem_nhds hCase3)))
          refine hContAt_comp.congr ?_
          filter_upwards [hOpen_Ubox.mem_nhds hz_in] with z hz
          dsimp only [pinchConj]; simp only [hz, ↓reduceIte]
        · have hz2_abs_star : |z_star 2| = 9 :=
            le_antisymm (not_lt.mp hCase2) (not_lt.mp hCase3)
          have hle_seam : max (|z_star 0|) (|z_star 1|) ≤ c₁ * min 1 (9 - |z_star 2|) :=
            not_lt.mp hCase1
          rw [hz2_abs_star, sub_self, min_eq_right zero_le_one, mul_zero] at hle_seam
          have hz0_star : z_star 0 = 0 :=
            abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) hle_seam) (abs_nonneg _))
          have hz1_star : z_star 1 = 0 :=
            abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) hle_seam) (abs_nonneg _))
          have hz_not_U : z_star ∉ U_box := fun h => ne_of_lt h.2.2 hz2_abs_star
          have hVal_star : pinchConj f z_star = z_star := by
            dsimp only [pinchConj]; simp only [hz_not_U, ↓reduceIte]
          rw [Metric.continuousAt_iff]
          intro ε hε
          let ε₁ : ℝ := ε / 3
          have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; linarith
          let K_big : ℝ := 3 / ε₁ + 7
          have hK_pos : 0 < K_big := by
            dsimp [K_big]
            have : 0 < 3 / ε₁ := div_pos (by norm_num) hε₁_pos
            linarith
          let δ : ℝ := min (1 / 4) (min ε₁ (1 / K_big))
          have hδ_pos : 0 < δ :=
            lt_min (by norm_num) (lt_min hε₁_pos (div_pos zero_lt_one hK_pos))
          have hδ_le_qtr : δ ≤ 1 / 4 := min_le_left _ _
          have hδ_le_e1 : δ ≤ ε₁ := le_trans (min_le_right _ _) (min_le_left _ _)
          have hδ_le_K : δ ≤ 1 / K_big := le_trans (min_le_right _ _) (min_le_right _ _)
          refine ⟨δ, hδ_pos, ?_⟩
          intro z hz_dist
          rw [hVal_star]
          by_cases hId_z : pinchConj f z = z
          · rw [hId_z]
            exact lt_of_lt_of_le hz_dist (by dsimp [ε₁] at hδ_le_e1; linarith)
          · have hz_U : z ∈ U_box := by
              by_contra hnU
              apply hId_z; dsimp only [pinchConj]; simp only [hnU, ↓reduceIte]
            have hz_lt_seam : max (|z 0|) (|z 1|) < c₁ * min 1 (9 - |z 2|) := by
              by_contra hge
              exact hId_z (hSeam z (not_lt.mp hge))
            have hz2_dist : |z 2 - z_star 2| < δ := by
              have h1 : |z 2 - z_star 2| ≤ ‖z - z_star‖ := hCoord_le_norm (z - z_star) 2
              rw [← dist_eq_norm] at h1
              exact lt_of_le_of_lt h1 hz_dist
            let τ_gap : ℝ := 9 - |z 2|
            have hτ_pos : 0 < τ_gap := sub_pos.mpr hz_U.2.2
            have hτ_lt_δ : τ_gap < δ := by
              have h1 : |z_star 2| - |z 2| ≤ |z_star 2 - z 2| :=
                abs_sub_abs_le_abs_sub (z_star 2) (z 2)
              rw [hz2_abs_star, abs_sub_comm] at h1
              dsimp [τ_gap]; linarith
            have hK_lt_inv : K_big < τ_gap⁻¹ := by
              have hτ_lt_K : τ_gap < 1 / K_big := lt_of_lt_of_le hτ_lt_δ hδ_le_K
              have hmul : τ_gap * K_big < 1 := (lt_div_iff₀ hK_pos).mp hτ_lt_K
              rw [← one_div]
              exact (lt_div_iff₀ hτ_pos).mpr (by linarith)
            let R_den : ℝ := τ_gap⁻¹ - 6
            have h3e_pos : 0 < 3 / ε₁ := div_pos (by norm_num) hε₁_pos
            have hR_gt : 3 / ε₁ + 1 < R_den := by
              dsimp [R_den, K_big] at hK_lt_inv ⊢; linarith
            have hR_pos : 0 < R_den := by linarith
            have hInvR_le : 1 / R_den ≤ ε₁ := by
              have h1 : 3 < R_den * ε₁ := (div_lt_iff₀ hε₁_pos).mp (by linarith : 3 / ε₁ < R_den)
              have h2 : 1 / R_den < ε₁ / 3 := by
                rw [div_lt_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 3)]
                linarith
              linarith
            let u := σ_pinch_inv z
            have hu_lt_c1 : max (|u 0|) (|u 1|) < c₁ := by
              have hw_eq := hw_sq_inv (z 2) hz_U.2.2
              have h0 : |u 0| < c₁ :=
                (hPl3_lt_first (w_of |sq_inv (z 2)|) c₁ c₂ (z 0)
                  (hw_pos _) hc₁_pos (hw_lt_c₂ _) hc₁_lt_c₂).mpr
                  (lt_of_le_of_lt (le_max_left _ _) (by rwa [hw_eq]))
              have h1 : |u 1| < c₁ :=
                (hPl3_lt_first (w_of |sq_inv (z 2)|) c₁ c₂ (z 1)
                  (hw_pos _) hc₁_pos (hw_lt_c₂ _) hc₁_lt_c₂).mpr
                  (lt_of_le_of_lt (le_max_right _ _) (by rwa [hw_eq]))
              exact max_lt h0 h1
            let u' := f u
            have hu'_lt_c1 : max (|u' 0|) (|u' 1|) < c₁ := hPresf u hu_lt_c1
            have hd_u2 : |u' 2 - u 2| ≤ 6 := hDriftf u
            let y := pinchConj f z
            have hy_eq : y = σ_pinch u' := by
              dsimp only [y, pinchConj]; simp only [hz_U, ↓reduceIte]; rfl
            have hτ_gt7 : 7 < τ_gap⁻¹ := by dsimp [K_big] at hK_lt_inv; linarith
            have hDen_u' : R_den ≤ 1 + max 0 (|u' 2| - 8) ∧ |y 2 - z_star 2| ≤ 1 / R_den := by
              rcases eq_or_eq_neg_of_abs_eq hz2_abs_star with hz_pos | hz_neg
              · rw [hz_pos] at hz2_dist ⊢
                have hz2_gt8 : 8 < z 2 := by linarith [(abs_lt.mp hz2_dist).1, hδ_le_qtr]
                have hτ_eq : τ_gap = 9 - z 2 := by dsimp [τ_gap]; rw [abs_of_pos (by linarith)]
                have hu2_eq : u 2 = 7 + τ_gap⁻¹ := by
                  change sq_inv (z 2) = 7 + τ_gap⁻¹
                  rw [hSqInv_nonneg_eq (z 2) (by linarith),
                      hSqInvPos_hi (z 2) (le_of_lt hz2_gt8), ← hτ_eq]
                have hu'2_ge : 1 + τ_gap⁻¹ ≤ u' 2 := by
                  linarith [(abs_le.mp hd_u2).1, hu2_eq]
                have hu'2_gt8 : 8 < u' 2 := by linarith
                have h1max : 1 + max 0 (|u' 2| - 8) = u' 2 - 7 := by
                  rw [abs_of_pos (by linarith), max_eq_right (by linarith)]; ring
                have hR_le : R_den ≤ u' 2 - 7 := by dsimp [R_den]; linarith
                have hy2_eq : y 2 = 9 - (u' 2 - 7)⁻¹ := by
                  rw [hy_eq]
                  change sq (u' 2) = _
                  rw [hSq_nonneg_eq (u' 2) (by linarith), hSqPos_hi (u' 2) (le_of_lt hu'2_gt8)]
                refine ⟨by linarith, ?_⟩
                rw [hy2_eq, show 9 - (u' 2 - 7)⁻¹ - 9 = -(u' 2 - 7)⁻¹ by ring,
                    abs_neg, abs_of_pos (inv_pos.mpr (by linarith)), ← one_div]
                exact one_div_le_one_div_of_le hR_pos hR_le
              · rw [hz_neg] at hz2_dist ⊢
                have hz2_lt_m8 : z 2 < -8 := by linarith [(abs_lt.mp hz2_dist).2, hδ_le_qtr]
                have hτ_eq : τ_gap = 9 - (-z 2) := by dsimp [τ_gap]; rw [abs_of_neg (by linarith)]
                have hu2_eq : u 2 = -(7 + τ_gap⁻¹) := by
                  change sq_inv (z 2) = _
                  calc sq_inv (z 2) = -sq_inv (-z 2) := by linarith [hSqInv_odd (z 2)]
                    _ = -(7 + τ_gap⁻¹) := by
                      rw [hSqInv_nonneg_eq (-z 2) (by linarith),
                          hSqInvPos_hi (-z 2) (by linarith), ← hτ_eq]
                have hu'2_le : u' 2 ≤ -(1 + τ_gap⁻¹) := by
                  linarith [(abs_le.mp hd_u2).2, hu2_eq]
                have hu'2_lt_m8 : u' 2 < -8 := by linarith
                have h1max : 1 + max 0 (|u' 2| - 8) = -u' 2 - 7 := by
                  rw [abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
                have hR_le : R_den ≤ -u' 2 - 7 := by dsimp [R_den]; linarith
                have hy2_eq : y 2 = -9 + (-u' 2 - 7)⁻¹ := by
                  rw [hy_eq]
                  change sq (u' 2) = _
                  calc sq (u' 2) = -sq (-u' 2) := by linarith [hSq_odd (u' 2)]
                    _ = -9 + (-u' 2 - 7)⁻¹ := by
                      rw [hSq_nonneg_eq (-u' 2) (by linarith),
                          hSqPos_hi (-u' 2) (by linarith)]
                      ring
                refine ⟨by linarith, ?_⟩
                rw [hy2_eq, show -9 + (-u' 2 - 7)⁻¹ - (-9) = (-u' 2 - 7)⁻¹ by ring,
                    abs_of_pos (inv_pos.mpr (by linarith)), ← one_div]
                exact one_div_le_one_div_of_le hR_pos hR_le
            obtain ⟨hDen_ge, hy2_le⟩ := hDen_u'
            have hw_u'_le : w_of |u' 2| ≤ 1 / R_den := by
              dsimp only [w_of]
              calc c₁ / (1 + max 0 (|u' 2| - 8))
                  ≤ 1 / (1 + max 0 (|u' 2| - 8)) :=
                    div_le_div_of_nonneg_right (le_of_lt (lt_trans hc₁_lt_c₂ hc₂_lt1)) (by linarith)
                _ ≤ 1 / R_den := one_div_le_one_div_of_le hR_pos hDen_ge
            have hy0_bound : |y 0 - z_star 0| ≤ ε₁ := by
              rw [hz0_star, sub_zero, hy_eq]
              have hlt : |(σ_pinch u') 0| < w_of |u' 2| :=
                (hPl3_lt_first c₁ (w_of |u' 2|) c₂ (u' 0)
                  hc₁_pos (hw_pos _) hc₁_lt_c₂ (hw_lt_c₂ _)).mpr
                  (lt_of_le_of_lt (le_max_left _ _) hu'_lt_c1)
              linarith
            have hy1_bound : |y 1 - z_star 1| ≤ ε₁ := by
              rw [hz1_star, sub_zero, hy_eq]
              have hlt : |(σ_pinch u') 1| < w_of |u' 2| :=
                (hPl3_lt_first c₁ (w_of |u' 2|) c₂ (u' 1)
                  hc₁_pos (hw_pos _) hc₁_lt_c₂ (hw_lt_c₂ _)).mpr
                  (lt_of_le_of_lt (le_max_right _ _) hu'_lt_c1)
              linarith
            have hy2_bound : |y 2 - z_star 2| ≤ ε₁ := le_trans hy2_le hInvR_le
            have hNorm_y : ‖y - z_star‖ ≤ 2 * ε₁ := by
              refine hNorm_le_two_sup (y - z_star) ε₁ (le_of_lt hε₁_pos) (fun i => ?_)
              fin_cases i
              · exact hy0_bound
              · exact hy1_bound
              · exact hy2_bound
            rw [dist_eq_norm]
            dsimp [ε₁] at hNorm_y
            linarith

  obtain ⟨hMaps_G, _, hCont_G⟩ :=
    hPinchProps g_2 hCont_g2 hCollar_g2 hPres_g2 hDrift_g2
  obtain ⟨hMaps_Ginv, _, hCont_Ginv⟩ :=
    hPinchProps g_2_inv hCont_g2_inv hCollar_g2_inv hPres_g2_inv hDrift_g2_inv

  let G : R3 → R3 := pinchConj g_2
  let G_inv : R3 → R3 := pinchConj g_2_inv

  have hLeft_G : ∀ z : R3, G_inv (G z) = z := by
    intro z
    by_cases hz : z ∈ U_box
    · have hGz : G z ∈ U_box := hMaps_G hz
      have hG_eq : G z = σ_pinch (g_2 (σ_pinch_inv z)) := by
        dsimp only [G, pinchConj]; simp only [hz, ↓reduceIte]
      have hGinv_eq : G_inv (G z) = σ_pinch (g_2_inv (σ_pinch_inv (G z))) := by
        dsimp only [G_inv, pinchConj]; simp only [hGz, ↓reduceIte]
      rw [hGinv_eq, hG_eq, hσ_left, hLeft_g2, hσ_right z hz.2.2]
    · dsimp only [G, G_inv, pinchConj]; simp only [hz, ↓reduceIte]

  have hRight_G : ∀ z : R3, G (G_inv z) = z := by
    intro z
    by_cases hz : z ∈ U_box
    · have hGz : G_inv z ∈ U_box := hMaps_Ginv hz
      have hGinv_eq : G_inv z = σ_pinch (g_2_inv (σ_pinch_inv z)) := by
        dsimp only [G_inv, pinchConj]; simp only [hz, ↓reduceIte]
      have hG_eq : G (G_inv z) = σ_pinch (g_2 (σ_pinch_inv (G_inv z))) := by
        dsimp only [G, pinchConj]; simp only [hGz, ↓reduceIte]
      rw [hG_eq, hGinv_eq, hσ_left, hRight_g2, hσ_right z hz.2.2]
    · dsimp only [G, G_inv, pinchConj]; simp only [hz, ↓reduceIte]

  have hOut_G : ∀ z : R3, z ∉ U_box → G z = z ∧ G_inv z = z := by
    intro z hz
    dsimp only [G, G_inv, pinchConj]; simp only [hz, ↓reduceIte, and_self]

  have hCore_Ginv : ∀ z ∈ twoHandleBox 1 1, G_inv z = g_2_inv z := by
    intro z ⟨hz0, hz1, hz2⟩
    by_cases hlt_c2 : max (|z 0|) (|z 1|) < c₂
    · have hz_U : z ∈ U_box :=
        ⟨lt_of_le_of_lt (le_max_left _ _) hlt_c2,
         lt_of_le_of_lt (le_max_right _ _) hlt_c2,
         lt_of_le_of_lt hz2 (by norm_num)⟩
      dsimp only [G_inv, pinchConj]
      simp only [hz_U, ↓reduceIte]
      rw [hσinv_id_le8 z (le_trans hz2 (by norm_num))]
      have hd := hDrift_g2_inv z
      have hgz2 : |(g_2_inv z) 2| ≤ 8 := by
        have h1 : |(g_2_inv z) 2| - |z 2| ≤ |(g_2_inv z) 2 - z 2| :=
          abs_sub_abs_le_abs_sub ((g_2_inv z) 2) (z 2)
        linarith
      exact hσ_id_le8 (g_2_inv z) hgz2
    · have hz_not_U : z ∉ U_box := fun h => hlt_c2 (max_lt h.1 h.2.1)
      rw [(hOut_G z hz_not_U).2]
      exact (hCollar_g2_inv z (le_trans (le_of_lt hc₁_lt_c₂) (not_lt.mp hlt_c2))).symm

  
  let W_slab : Set R3 := {x : R3 | |x 2| < 2}
  have hOpen_Wslab : IsOpen W_slab := isOpen_lt (hCont_coord 2).abs continuous_const

  let K_b : Set R3 := twoHandleBox c₂ 9
  have hClosed_Kb : IsClosed K_b :=
    (isClosed_le (hCont_coord 0).abs continuous_const).inter
      ((isClosed_le (hCont_coord 1).abs continuous_const).inter
        (isClosed_le (hCont_coord 2).abs continuous_const))
  have hCompact_Kb : IsCompact K_b := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 18) hClosed_Kb ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : ‖z‖ ≤ 2 * 9 := by
      refine hNorm_le_two_sup z 9 (by norm_num) (fun i => ?_)
      fin_cases i
      · exact le_trans hz.1 (by linarith)
      · exact le_trans hz.2.1 (by linarith)
      · exact hz.2.2
    linarith

  have hMaps_Kb_G : Set.MapsTo G K_b K_b := by
    intro z hz
    by_cases hU : z ∈ U_box
    · have hGU := hMaps_G hU
      exact ⟨le_of_lt hGU.1, le_of_lt hGU.2.1, le_of_lt hGU.2.2⟩
    · rw [(hOut_G z hU).1]; exact hz

  have hMaps_Kb_Ginv : Set.MapsTo G_inv K_b K_b := by
    intro z hz
    by_cases hU : z ∈ U_box
    · have hGU := hMaps_Ginv hU
      exact ⟨le_of_lt hGU.1, le_of_lt hGU.2.1, le_of_lt hGU.2.2⟩
    · rw [(hOut_G z hU).2]; exact hz

  let K_img : Set R3 := psiVert '' K_b
  let U_img : Set R3 := psiVert '' U_box
  have hClosed_Kimg : IsClosed K_img := (hCompact_Kb.image hCont_psiVert).isClosed
  have hUimg_eq : U_img = W_slab ∩ psiVertInv ⁻¹' U_box := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hPsiVert_lt2 z, by rw [Set.mem_preimage, hLeft_psiVert]; exact hz⟩
    · rintro ⟨hx_slab, hx_pre⟩
      exact ⟨psiVertInv x, hx_pre, hRight_psiVert x hx_slab⟩
  have hOpen_Uimg : IsOpen U_img := by
    rw [hUimg_eq]
    exact hContOn_psiVertInv.isOpen_inter_preimage hOpen_Wslab hOpen_Ubox
  have hUimg_sub_Kimg : U_img ⊆ K_img :=
    Set.image_mono (fun _ hz => ⟨le_of_lt hz.1, le_of_lt hz.2.1, le_of_lt hz.2.2⟩)
  have hUimg_sub_open : U_img ⊆ twoHandleOpen c₂ 2 := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨by rw [hPsiVert_0]; exact hz.1, by rw [hPsiVert_1]; exact hz.2.1, hPsiVert_lt2 z⟩

  let G_hat : R3 → R3 := fun x =>
    if x ∈ K_img then psiVert (G (psiVertInv x)) else x
  let G_hat_inv : R3 → R3 := fun x =>
    if x ∈ K_img then psiVert (G_inv (psiVertInv x)) else x

  have hGhat_mem : ∀ x ∈ K_img, G_hat x ∈ K_img ∧ G_hat_inv x ∈ K_img := by
    rintro _ ⟨z, hz, rfl⟩
    have hm : psiVert z ∈ K_img := ⟨z, hz, rfl⟩
    dsimp only [G_hat, G_hat_inv]
    simp only [hm, ↓reduceIte, hLeft_psiVert]
    exact ⟨⟨G z, hMaps_Kb_G hz, rfl⟩, ⟨G_inv z, hMaps_Kb_Ginv hz, rfl⟩⟩

  have hLeft_Ghat : ∀ x : R3, G_hat_inv (G_hat x) = x := by
    intro x
    by_cases hx : x ∈ K_img
    · have hGx : G_hat x ∈ K_img := (hGhat_mem x hx).1
      rcases hx with ⟨z, hz, rfl⟩
      have hm : psiVert z ∈ K_img := ⟨z, hz, rfl⟩
      have h1 : G_hat (psiVert z) = psiVert (G z) := by
        dsimp only [G_hat]; simp only [hm, ↓reduceIte, hLeft_psiVert]
      have h2 : G_hat_inv (G_hat (psiVert z)) = psiVert (G_inv (psiVertInv (G_hat (psiVert z)))) := by
        dsimp only [G_hat_inv]; simp only [hGx, ↓reduceIte]
      rw [h2, h1, hLeft_psiVert, hLeft_G]
    · dsimp only [G_hat, G_hat_inv]; simp only [hx, ↓reduceIte]

  have hRight_Ghat : ∀ x : R3, G_hat (G_hat_inv x) = x := by
    intro x
    by_cases hx : x ∈ K_img
    · have hGx : G_hat_inv x ∈ K_img := (hGhat_mem x hx).2
      rcases hx with ⟨z, hz, rfl⟩
      have hm : psiVert z ∈ K_img := ⟨z, hz, rfl⟩
      have h1 : G_hat_inv (psiVert z) = psiVert (G_inv z) := by
        dsimp only [G_hat_inv]; simp only [hm, ↓reduceIte, hLeft_psiVert]
      have h2 : G_hat (G_hat_inv (psiVert z)) = psiVert (G (psiVertInv (G_hat_inv (psiVert z)))) := by
        dsimp only [G_hat]; simp only [hGx, ↓reduceIte]
      rw [h2, h1, hLeft_psiVert, hRight_G]
    · dsimp only [G_hat, G_hat_inv]; simp only [hx, ↓reduceIte]

  have hOut_Uimg : ∀ x ∈ U_imgᶜ, G_hat x = x ∧ G_hat_inv x = x := by
    intro x hx_not
    by_cases hx : x ∈ K_img
    · rcases hx with ⟨z, hz, rfl⟩
      have hz_not_U : z ∉ U_box := fun hzU => hx_not ⟨z, hzU, rfl⟩
      have hm : psiVert z ∈ K_img := ⟨z, hz, rfl⟩
      dsimp only [G_hat, G_hat_inv]
      simp only [hm, ↓reduceIte, hLeft_psiVert, (hOut_G z hz_not_U).1, (hOut_G z hz_not_U).2, and_self]
    · dsimp only [G_hat, G_hat_inv]; simp only [hx, ↓reduceIte, and_self]

  have hUniv_cover : (Set.univ : Set R3) = K_img ∪ U_imgᶜ := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, true_iff]
    by_cases hx : x ∈ U_img
    · exact Or.inl (hUimg_sub_Kimg hx)
    · exact Or.inr hx

  have hKimg_sub_Wslab : K_img ⊆ W_slab := by
    rintro _ ⟨z, _, rfl⟩
    exact hPsiVert_lt2 z

  have hCont_Ghat : Continuous G_hat := by
    rw [← continuousOn_univ, hUniv_cover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hClosed_Kimg (isClosed_compl_iff.mpr hOpen_Uimg)
    · refine ((hCont_psiVert.comp hCont_G).comp_continuousOn
        (hContOn_psiVertInv.mono hKimg_sub_Wslab)).congr ?_
      intro x hx; dsimp only [G_hat, G, Function.comp]; simp only [hx, ↓reduceIte]
    · exact continuous_id.continuousOn.congr (fun x hx => (hOut_Uimg x hx).1)

  have hCont_Ghat_inv : Continuous G_hat_inv := by
    rw [← continuousOn_univ, hUniv_cover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hClosed_Kimg (isClosed_compl_iff.mpr hOpen_Uimg)
    · refine ((hCont_psiVert.comp hCont_Ginv).comp_continuousOn
        (hContOn_psiVertInv.mono hKimg_sub_Wslab)).congr ?_
      intro x hx; dsimp only [G_hat_inv, G_inv, Function.comp]; simp only [hx, ↓reduceIte]
    · exact continuous_id.continuousOn.congr (fun x hx => (hOut_Uimg x hx).2)

  have hOut_Ghat_inv : ∀ x : R3, x ∉ twoHandleOpen c₂ 2 → G_hat_inv x = x :=
    fun x hx => (hOut_Uimg x (fun hU => hx (hUimg_sub_open hU))).2

  have hCore_Ghat_inv : ∀ u ∈ twoHandleBox 1 1, G_hat_inv u = psiVert (G_inv u) := by
    intro u ⟨hu0, hu1, hu2⟩
    have hΨu : psiVert u = u := hPsiVert_id u hu2
    have hΨiu : psiVertInv u = u := by
      calc psiVertInv u = psiVertInv (psiVert u) := by rw [hΨu]
        _ = u := hLeft_psiVert u
    by_cases hle : |u 0| ≤ c₂ ∧ |u 1| ≤ c₂
    · have hu_Kb : u ∈ K_b := ⟨hle.1, hle.2, le_trans hu2 (by norm_num)⟩
      have hu_Kimg : u ∈ K_img := ⟨u, hu_Kb, hΨu⟩
      dsimp only [G_hat_inv]
      simp only [hu_Kimg, ↓reduceIte, hΨiu]
    · have hu_not_Kimg : u ∉ K_img := by
        rintro ⟨z, hz, hEq⟩
        have h0 : |u 0| = |z 0| := by rw [← hEq, hPsiVert_0]
        have h1 : |u 1| = |z 1| := by rw [← hEq, hPsiVert_1]
        exact hle ⟨h0 ▸ hz.1, h1 ▸ hz.2.1⟩
      have hu_not_U : u ∉ U_box := fun hU => hle ⟨le_of_lt hU.1, le_of_lt hU.2.1⟩
      dsimp only [G_hat_inv]
      simp only [hu_not_Kimg, ↓reduceIte]
      rw [(hOut_G u hu_not_U).2, hΨu]

  have hBound_Ghat_inv : ∀ x : R3, ‖G_hat_inv x - x‖ ≤ 8 := by
    intro x
    have hNorm_Kimg : ∀ v ∈ K_img, ‖v‖ ≤ 4 := by
      rintro _ ⟨z, hz, rfl⟩
      have hle2 : ‖psiVert z‖ ≤ 2 * 2 := by
        refine hNorm_le_two_sup (psiVert z) 2 (by norm_num) (fun i => ?_)
        fin_cases i
        · change |(psiVert z) 0| ≤ 2; rw [hPsiVert_0]; linarith [hz.1, hc₂_lt1]
        · change |(psiVert z) 1| ≤ 2; rw [hPsiVert_1]; linarith [hz.2.1, hc₂_lt1]
        · exact le_of_lt (hPsiVert_lt2 z)
      linarith
    by_cases hx : x ∈ K_img
    · have h1 := hNorm_Kimg (G_hat_inv x) (hGhat_mem x hx).2
      have h2 := hNorm_Kimg x hx
      calc ‖G_hat_inv x - x‖ ≤ ‖G_hat_inv x‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ 8 := by linarith
    · dsimp only [G_hat_inv]
      simp only [hx, ↓reduceIte, sub_self, norm_zero]
      norm_num

  let Ψ_le1 : ℝ × R3 → R3 := fun p =>
    if p.1 ≤ 0 then p.2 else p.1 • G_hat_inv (p.1⁻¹ • p.2)
  have hCont_Ψle1 : Continuous Ψ_le1 := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s₀, x₀⟩
    rcases lt_trichotomy s₀ 0 with hs_neg | rfl | hs_pos
    · refine ContinuousAt.congr continuousAt_snd ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hs_neg] with p hp
      change p.2 = Ψ_le1 p
      simp [Ψ_le1, le_of_lt hp]
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hΨ0 : Ψ_le1 (0, x₀) = x₀ := by simp [Ψ_le1]
      rw [hΨ0]
      let δ_s : ℝ := ε / 17
      refine ⟨min δ_s (ε / 2), lt_min (by positivity) (by linarith), ?_⟩
      rintro ⟨s, x⟩ hp
      rw [Prod.dist_eq] at hp
      have hs_dist : dist s 0 < δ_s :=
        lt_of_le_of_lt (le_max_left (dist s 0) (dist x x₀)) (lt_of_lt_of_le hp (min_le_left _ _))
      have hx_dist : ‖x - x₀‖ < ε / 2 := by
        simpa [dist_eq_norm] using
          lt_of_le_of_lt (le_max_right (dist s 0) (dist x x₀)) (lt_of_lt_of_le hp (min_le_right _ _))
      rw [Real.dist_eq, sub_zero] at hs_dist
      by_cases hs0 : s ≤ 0
      · change dist (if s ≤ 0 then x else s • G_hat_inv (s⁻¹ • x)) x₀ < ε
        simp only [hs0, ↓reduceIte, dist_eq_norm]; linarith
      · have hs0' : 0 < s := not_le.mp hs0
        change dist (if s ≤ 0 then x else s • G_hat_inv (s⁻¹ • x)) x₀ < ε
        simp only [hs0, ↓reduceIte, dist_eq_norm]
        have hdiff : s • G_hat_inv (s⁻¹ • x) - x = s • (G_hat_inv (s⁻¹ • x) - s⁻¹ • x) := by
          rw [smul_sub, smul_inv_smul₀ (ne_of_gt hs0')]
        have hnorm_diff : ‖s • G_hat_inv (s⁻¹ • x) - x‖ ≤ 8 * s := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hs0')]
          nlinarith [hBound_Ghat_inv (s⁻¹ • x)]
        have hs_lt : s < ε / 17 := lt_of_le_of_lt (le_abs_self s) hs_dist
        calc ‖s • G_hat_inv (s⁻¹ • x) - x₀‖
            ≤ ‖s • G_hat_inv (s⁻¹ • x) - x‖ + ‖x - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ x _
          _ < ε / 2 + ε / 2 := by linarith
          _ = ε := by ring
    · let f_mid : ℝ × R3 → R3 := fun p => p.1 • G_hat_inv (p.1⁻¹ • p.2)
      have hContAt_mid : ContinuousAt f_mid (s₀, x₀) :=
        continuousAt_fst.smul (hCont_Ghat_inv.continuousAt.comp
          ((continuousAt_fst.inv₀ (ne_of_gt hs_pos)).smul continuousAt_snd))
      refine hContAt_mid.congr ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hs_pos] with p hp
      change p.1 • G_hat_inv (p.1⁻¹ • p.2) = if p.1 ≤ 0 then p.2 else p.1 • G_hat_inv (p.1⁻¹ • p.2)
      simp only [not_le.mpr hp, ↓reduceIte]

  let Ψ_alex : ℝ × R3 → R3 := fun p =>
    if p.1 ≤ 0 then p.2
    else if 1 ≤ p.1 then G_hat_inv p.2
    else p.1 • G_hat_inv (p.1⁻¹ • p.2)

  have hCont_Ψalex : Continuous Ψ_alex := by
    rw [← continuousOn_univ]
    have hUniv : (Set.univ : Set (ℝ × R3)) =
        {p | p.1 ≤ (1 : ℝ)} ∪ {p | (1 : ℝ) ≤ p.1} := by
      ext p; simp only [Set.mem_univ, Set.mem_union, Set.mem_setOf_eq, true_iff]
      exact le_total p.1 1
    rw [hUniv]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le continuous_fst continuous_const)
      (isClosed_le continuous_const continuous_fst)
    · refine hCont_Ψle1.continuousOn.congr (fun p hp => ?_)
      change p.1 ≤ 1 at hp
      by_cases h0 : p.1 ≤ 0
      · simp [Ψ_alex, Ψ_le1, h0]
      · rcases lt_or_eq_of_le hp with hlt | heq
        · simp [Ψ_alex, Ψ_le1, h0, not_le.mpr hlt]
        · simp [Ψ_alex, Ψ_le1, heq]
    · refine (hCont_Ghat_inv.comp continuous_snd).continuousOn.congr (fun p hp => ?_)
      change 1 ≤ p.1 at hp
      have hn0 : ¬ (p.1 ≤ 0) := by linarith
      simp [Ψ_alex, hn0, hp]

  have hInj_Ghat_inv : Function.Injective G_hat_inv :=
    Function.LeftInverse.injective hRight_Ghat

  
  let h' : R3 → R3 := fun x => h (G_hat_inv x)
  let h'_inv : R3 → R3 := fun y => G_hat (h_inv y)
  let E : ℝ × R3 → R3 := fun p => h (Ψ_alex p)

  have hEqOn_box : Set.EqOn h' F_2 (twoHandleBox 1 1) := by
    intro u hu
    dsimp only [h']
    rw [hCore_Ghat_inv u hu, hCore_Ginv u hu]
    exact hCore_F2 u hu

  have hPA_h' : IsPiecewiseAffineMapOn (twoHandleBox 1 1) h' := by
    obtain ⟨hCF2_box, cells, hPart, hAff⟩ := hPA_F2
    refine ⟨hCF2_box.congr hEqOn_box, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hA⟩ := hAff H hH
    exact ⟨A, (hEqOn_box.mono (fun x hx => by rw [hPart.2.2]; exact ⟨H, hH, hx⟩)).trans hA⟩

  refine ⟨h', h'_inv, E,
    hCont_h.comp hCont_Ghat_inv,
    hCont_Ghat.comp hCont_hinv,
    fun x => by dsimp only [h', h'_inv]; rw [hLeft_h, hRight_Ghat],
    fun y => by dsimp only [h', h'_inv]; rw [hLeft_Ghat, hRight_h],
    fun x hx => by dsimp only [h']; rw [hOut_Ghat_inv x hx],
    hPA_h',
    hCont_h.comp hCont_Ψalex,
    ?_, ?_, ?_, ?_⟩
  · intro s _ x₁ x₂ hEq
    have hΨeq : Ψ_alex (s, x₁) = Ψ_alex (s, x₂) := (Function.LeftInverse.injective hLeft_h) hEq
    by_cases hs0 : s ≤ 0
    · simpa [Ψ_alex, hs0] using hΨeq
    · by_cases hs1 : 1 ≤ s
      · simp only [Ψ_alex, hs0, hs1, ↓reduceIte] at hΨeq
        exact hInj_Ghat_inv hΨeq
      · have hs0' : 0 < s := not_le.mp hs0
        simp only [Ψ_alex, hs0, hs1, ↓reduceIte] at hΨeq
        have hGeq : G_hat_inv (s⁻¹ • x₁) = G_hat_inv (s⁻¹ • x₂) :=
          smul_right_injective R3 (ne_of_gt hs0') hΨeq
        exact smul_right_injective R3 (inv_ne_zero (ne_of_gt hs0')) (hInj_Ghat_inv hGeq)
  · intro x; simp [E, Ψ_alex]
  · intro x
    have h10 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp [E, h', Ψ_alex, h10]
  · intro s _ x hx
    dsimp only [E]
    by_cases hs0 : s ≤ 0
    · simp [Ψ_alex, hs0]
    · by_cases hs1 : 1 ≤ s
      · simp [Ψ_alex, hs0, hs1, hOut_Ghat_inv x hx]
      · have hs0' : 0 < s := not_le.mp hs0
        have hs1' : s < 1 := not_le.mp hs1
        have hsinv_out : s⁻¹ • x ∉ twoHandleOpen c₂ 2 := by
          rintro ⟨h0, h1, h2⟩
          apply hx
          have hs_inv_gt1 : 1 < s⁻¹ := (one_lt_inv₀ hs0').mpr hs1'
          have hScale_ge : ∀ i : Fin 3, |x i| ≤ |(s⁻¹ • x) i| := by
            intro i
            change |x i| ≤ |s⁻¹ * x i|
            rw [abs_mul, abs_inv, abs_of_pos hs0']
            nlinarith [abs_nonneg (x i)]
          exact ⟨lt_of_le_of_lt (hScale_ge 0) h0,
                 lt_of_le_of_lt (hScale_ge 1) h1,
                 lt_of_le_of_lt (hScale_ge 2) h2⟩
        simp only [Ψ_alex, hs0, hs1, ↓reduceIte,
          hOut_Ghat_inv (s⁻¹ • x) hsinv_out, smul_inv_smul₀ (ne_of_gt hs0')]


theorem two_handle_pl_straightening : ∀ (η : ℝ), η ∈ Set.Ioo (0 : ℝ) (1 / 2) →
    ∀ (h h_inv : R3 → R3),
      Continuous h →
      Continuous h_inv →
      (∀ x : R3, h_inv (h x) = x) →
      (∀ y : R3, h (h_inv y) = y) →
      IsPiecewiseAffineMapOn (twoHandleRimCollar η 2) h →
      ∃ (h' h'_inv : R3 → R3) (E : ℝ × R3 → R3),
        Continuous h' ∧
        Continuous h'_inv ∧
        (∀ x : R3, h'_inv (h' x) = x) ∧
        (∀ y : R3, h' (h'_inv y) = y) ∧
        (∀ x : R3, x ∉ twoHandleOpen (1 - η / 2) 2 → h' x = h x) ∧
        IsPiecewiseAffineMapOn (twoHandleBox 1 1) h' ∧
        Continuous E ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => E (s, x))) ∧
        (∀ x : R3, E (0, x) = h x) ∧
        (∀ x : R3, E (1, x) = h' x) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : R3, x ∉ twoHandleOpen (1 - η / 2) 2 → E (s, x) = h x) :=
by
  classical
  intro η hη h h_inv hCont_h hCont_hinv hLeft_h hRight_h hPA_h
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2

  let c_in : ℝ := 1 - 13 * η / 16
  let c_η : ℝ := 1 - 3 * η / 4
  let c_mid : ℝ := 1 - 5 * η / 8
  have hc_in_gt : 1 - η < c_in := by dsimp [c_in]; linarith
  have hc_in_pos : 0 < c_in := by linarith
  have hc_in_lt_η : c_in < c_η := by dsimp [c_in, c_η]; linarith
  have hc_η_lt_mid : c_η < c_mid := by dsimp [c_η, c_mid]; linarith
  have hc_mid_lt1 : c_mid < 1 := by dsimp [c_mid]; linarith
  have hc_η_pos : 0 < c_η := by linarith
  have hc_mid_pos : 0 < c_mid := by linarith

  
  
  
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hFin0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hFin1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hFin2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_mkR3 : ∀ {α : Type} [TopologicalSpace α] (f₀ f₁ f₂ : α → ℝ),
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun a : α => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
    intro α _ f₀ f₁ f₂ hc0 hc1 hc2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact hc0
    · exact hc1
    · exact hc2
  have hContOn_mkR3 : ∀ {α : Type} [TopologicalSpace α] {S : Set α} (f₀ f₁ f₂ : α → ℝ),
      ContinuousOn f₀ S → ContinuousOn f₁ S → ContinuousOn f₂ S →
      ContinuousOn (fun a : α => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) S := by
    intro α _ S f₀ f₁ f₂ hc0 hc1 hc2
    rw [continuousOn_iff_continuous_domRestrict] at hc0 hc1 hc2 ⊢
    exact hCont_mkR3 _ _ _ hc0 hc1 hc2

  have hCoord_le_norm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
    intro u i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hle i; have h0 : 0 ≤ |u i| := abs_nonneg _; nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  have hCompactBij : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
      (K : Set X), IsCompact K → ∀ (f : X → Y), ContinuousOn f K → Set.InjOn f K →
      IsCompact (f '' K) ∧
      (∀ g : Y → X, (∀ x ∈ K, g (f x) = x) → ContinuousOn g (f '' K)) ∧
      (∀ O : Set X, O ⊆ K → IsOpen (f '' O) →
        ∀ U : Set X, IsOpen U → U ⊆ O → IsOpen (f '' U)) := by
    intro X Y _ _ _ K hComp f hCont hInj
    have hCompL : IsCompact (f '' K) := hComp.image_of_continuousOn hCont
    have : CompactSpace K := isCompact_iff_compactSpace.mp hComp
    let e : K ≃ (f '' K) := hInj.bijOn_image.equiv
    have hCont_e : Continuous e :=
      Continuous.subtype_mk (hCont.comp_continuous continuous_subtype_val (fun x => x.2)) _
    let eh : K ≃ₜ (f '' K) := hCont_e.homeoOfEquivCompactToT2
    refine ⟨hCompL, ?_, ?_⟩
    · intro g hLeft
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : (f '' K).domRestrict g = fun y : (f '' K) => (eh.symm y).1 := by
        ext y
        have hy : eh (eh.symm y) = y := eh.apply_symm_apply y
        have hfy : f (eh.symm y).1 = y.1 := congrArg Subtype.val hy
        change g y.1 = (eh.symm y).1
        rw [← hfy, hLeft (eh.symm y).1 (eh.symm y).2]
      rw [hEq]
      exact continuous_subtype_val.comp eh.continuous_invFun
    · intro O hOK hOpen_fO U hOpenU hUO
      let U' : Set K := {x : K | x.1 ∈ U}
      have hOpenImg : IsOpen (eh '' U') := eh.isOpenMap U' (hOpenU.preimage continuous_subtype_val)
      rw [isOpen_induced_iff] at hOpenImg
      obtain ⟨V, hOpenV, hV⟩ := hOpenImg
      have hEq : f '' U = (f '' O) ∩ V := by
        ext y
        constructor
        · rintro ⟨x, hxU, rfl⟩
          have hxK : x ∈ K := hOK (hUO hxU)
          have hmemImg : (⟨f x, ⟨x, hxK, rfl⟩⟩ : f '' K) ∈ eh '' U' := ⟨⟨x, hxK⟩, hxU, rfl⟩
          rw [← hV] at hmemImg
          exact ⟨⟨x, hUO hxU, rfl⟩, hmemImg⟩
        · rintro ⟨⟨x, hxO, rfl⟩, hyV⟩
          have hxK : x ∈ K := hOK hxO
          have hmemImg : (⟨f x, ⟨x, hxK, rfl⟩⟩ : f '' K) ∈ Subtype.val ⁻¹' V := hyV
          rw [hV] at hmemImg
          rcases hmemImg with ⟨⟨x', hx'K⟩, hx'U, hEqSub⟩
          have hxx' : x' = x := hInj hx'K hxK (congrArg Subtype.val hEqSub)
          exact ⟨x, hxx' ▸ hx'U, rfl⟩
      rw [hEq]
      exact hOpen_fO.inter hOpenV

  let homeo_h : R3 ≃ₜ R3 := {
    toFun := h
    invFun := h_inv
    left_inv := hLeft_h
    right_inv := hRight_h
    continuous_toFun := hCont_h
    continuous_invFun := hCont_hinv
  }
  have hInj_h : Function.Injective h := homeo_h.injective

  have hCoercive_h : ∀ R : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : R3, M ≤ ‖x‖ → R ≤ ‖h x‖ := by
    intro R
    let R0 : ℝ := max R 0
    have hCompImg : IsCompact (h_inv '' Metric.closedBall (0 : R3) R0) :=
      (isCompact_closedBall (0 : R3) R0).image hCont_hinv
    obtain ⟨C, hC_pos, hC_le⟩ := hCompImg.isBounded.exists_pos_norm_le
    refine ⟨C + 1, by linarith, ?_⟩
    intro x hx
    by_contra hlt
    push_neg at hlt
    have hx_ball : h x ∈ Metric.closedBall (0 : R3) R0 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (le_of_lt hlt) (le_max_left R 0)
    have hleC : ‖h_inv (h x)‖ ≤ C := hC_le _ (Set.mem_image_of_mem h_inv hx_ball)
    rw [hLeft_h x] at hleC
    linarith

  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| < B} := by ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x M (le_max_right B 0) (fun i => le_trans (hx i) (le_max_left B 0))

  have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedBox3, Set.mem_setOf_eq]
    have hInner : ∀ (c₀ c₁ c₂ : ℝ),
        inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) x = c₀ * x 0 + c₁ * x 1 + c₂ * x 2 := by
      intro c₀ c₁ c₂
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x 0 * c₀ + x 1 * c₁ + x 2 * c₂ = c₀ * x 0 + c₁ * x 1 + c₂ * x 2
      ring
    simp only [hInner]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> simp only [hFin0, hFin1, hFin2] <;> exact ⟨by linarith, by linarith⟩
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hClosedBox : ∀ a b : R3, IsClosed (closedBox3 a b) := by
    intro a b
    have hEq : closedBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i ≤ x i} ∩ {x : R3 | x i ≤ b i}) := by
      ext x; simp [closedBox3]
    rw [hEq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hCont_coord i)).inter
        (isClosed_le (hCont_coord i) continuous_const)
  have hOpenBox : ∀ a b : R3, IsOpen (openBox3 a b) := by
    intro a b
    have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
      ext x; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter
        (isOpen_lt (hCont_coord i) continuous_const)
  have hCompactBox : ∀ a b : R3, IsCompact (closedBox3 a b) := by
    intro a b
    let B : ℝ := max (max (|a 0|) (|b 0|)) (max (max (|a 1|) (|b 1|)) (max (|a 2|) (|b 2|)))
    refine IsCompact.of_isClosed_subset (hCompactCube B) (hClosedBox a b) ?_
    intro x hx i
    fin_cases i <;> simp only [hFin0, hFin1, hFin2]
    · have hi := hx 0
      have h1 : |a 0| ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : |b 0| ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
      exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1, hi.1], by linarith [(abs_le.mp h2).2, hi.2]⟩
    · have hi := hx 1
      have h1 : |a 1| ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      have h2 : |b 1| ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1, hi.1], by linarith [(abs_le.mp h2).2, hi.2]⟩
    · have hi := hx 2
      have h1 : |a 2| ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have h2 : |b 2| ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1, hi.1], by linarith [(abs_le.mp h2).2, hi.2]⟩

  have hIntBox : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      interior (closedBox3 a b) = openBox3 a b ∧ (openBox3 a b).Nonempty := by
    intro a b hab
    refine ⟨?_, ?_⟩
    · apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        intro i
        let v : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i then ε / 4 else 0)
        have hv_norm : ‖v‖ < ε := by
          have hv_le : ‖v‖ ≤ 2 * (ε / 4) := by
            refine hNorm_le_two_sup v (ε / 4) (by linarith) (fun j => ?_)
            change |if j = i then ε / 4 else 0| ≤ ε / 4
            split_ifs
            · rw [abs_of_pos (by linarith)]
            · rw [abs_zero]; linarith
          linarith
        have h_plus : x + v ∈ closedBox3 a b :=
          interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm))
        have h_minus : x - v ∈ closedBox3 a b :=
          interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm))
        have hvi : v i = ε / 4 := by change (if i = i then ε / 4 else 0) = ε / 4; simp
        have h1 : a i ≤ (x - v) i := (h_minus i).1
        have h2 : (x + v) i ≤ b i := (h_plus i).2
        change a i ≤ x i - v i at h1; change x i + v i ≤ b i at h2
        rw [hvi] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · exact interior_maximal (fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩) (hOpenBox a b)
    · refine ⟨(1 / 2 : ℝ) • (a + b), fun i => ?_⟩
      have hi := hab i
      change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
      exact ⟨by linarith, by linarith⟩

  have hBoxListPart : ∀ {α : Type} (L : List α) (lo hi : α → R3),
      L.Nodup →
      (∀ a ∈ L, ∀ i : Fin 3, lo a i < hi a i) →
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (openBox3 (lo a) (hi a)) (openBox3 (lo b) (hi b))) →
      IsPolyCellPartition {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)}
        (L.map (fun a => boxPolyCell (lo a) (hi a))) := by
    intro α L lo hi hNodup hLt hDisj
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨a, ha, rfl⟩
      rw [hBoxCellSet]
      obtain ⟨hIntEq, hNe⟩ := hIntBox (lo a) (hi a) (hLt a ha)
      rwa [hIntEq]
    · intro i j hij
      have hiL : i.val < L.length := by simpa using i.isLt
      have hjL : j.val < L.length := by simpa using j.isLt
      change Disjoint (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[i.val]'i.isLt)))
        (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map, hBoxCellSet, hBoxCellSet]
      rw [(hIntBox _ _ (hLt _ (List.getElem_mem hiL))).1,
          (hIntBox _ _ (hLt _ (List.getElem_mem hjL))).1]
      refine hDisj _ (List.getElem_mem hiL) _ (List.getElem_mem hjL) ?_
      intro hEq
      exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hEq))
    · ext x
      simp only [Set.mem_setOf_eq, List.mem_map]
      constructor
      · rintro ⟨a, ha, hx⟩
        exact ⟨boxPolyCell (lo a) (hi a), ⟨a, ha, rfl⟩, by rwa [hBoxCellSet]⟩
      · rintro ⟨H, ⟨a, ha, rfl⟩, hx⟩
        exact ⟨a, ha, by rwa [← hBoxCellSet]⟩

  have hBoxListPA : ∀ {α : Type} (L : List α) (lo hi : α → R3) (F : R3 → R3),
      L.Nodup →
      (∀ a ∈ L, ∀ i : Fin 3, lo a i < hi a i) →
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (openBox3 (lo a) (hi a)) (openBox3 (lo b) (hi b))) →
      (∀ a ∈ L, IsPiecewiseAffineMapOn (closedBox3 (lo a) (hi a)) F) →
      IsPiecewiseAffineMapOn {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)} F := by
    intro α L lo hi F hNodup hLt hDisj hPA
    suffices hStrong :
        IsClosed {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)} ∧
        ContinuousOn F {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)} ∧
        ∃ cells : List PolyCell3,
          IsPolyCellPartition {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)} cells ∧
          (∀ H ∈ cells, ∃ a ∈ L, polyCellSet H ⊆ closedBox3 (lo a) (hi a)) ∧
          (∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn F A (polyCellSet H)) by
      rcases hStrong with ⟨_, hCont, cells, hPartL, _, hAff⟩
      exact ⟨hCont, cells, hPartL, hAff⟩
    induction L with
    | nil =>
      have hEqEmpty : {x : R3 | ∃ a ∈ ([] : List α), x ∈ closedBox3 (lo a) (hi a)} = ∅ := by
        ext x; simp
      rw [hEqEmpty]
      refine ⟨isClosed_empty, continuousOn_empty F, [], ⟨by simp, fun i => Fin.elim0 i, by ext x; simp⟩, by simp, by simp⟩
    | cons a as ih =>
      rcases List.nodup_cons.mp hNodup with ⟨ha_not_mem, has_nodup⟩
      obtain ⟨hCl_as, hCont_as, cells_as, hPart_as, hSub_as, hAff_as⟩ :=
        ih has_nodup (fun b hb => hLt b (List.mem_cons_of_mem a hb))
          (fun b hb c hc => hDisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))
          (fun b hb => hPA b (List.mem_cons_of_mem a hb))
      obtain ⟨hCont_a, cells_a, hPart_a, hAff_a⟩ := hPA a List.mem_cons_self
      have hSub_a : ∀ H ∈ cells_a, polyCellSet H ⊆ closedBox3 (lo a) (hi a) := by
        intro H hH x hx; rw [hPart_a.2.2]; exact ⟨H, hH, hx⟩
      have hSetUnion : {x : R3 | ∃ b ∈ a :: as, x ∈ closedBox3 (lo b) (hi b)} =
          closedBox3 (lo a) (hi a) ∪ {x : R3 | ∃ b ∈ as, x ∈ closedBox3 (lo b) (hi b)} := by
        ext x; simp [List.mem_cons, or_and_right, exists_or]
      rw [hSetUnion]
      have hCl_a : IsClosed (closedBox3 (lo a) (hi a)) := hClosedBox (lo a) (hi a)
      refine ⟨hCl_a.union hCl_as, hCont_a.union_of_isClosed hCont_as hCl_a hCl_as,
        cells_a ++ cells_as, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro H hH
        rcases List.mem_append.mp hH with h1 | h2
        · exact hPart_a.1 H h1
        · exact hPart_as.1 H h2
      · intro i j hij
        by_cases hi : i.val < cells_a.length <;> by_cases hj : j.val < cells_a.length
        · change Disjoint (interior (polyCellSet ((cells_a ++ cells_as)[i.val]'i.isLt)))
            (interior (polyCellSet ((cells_a ++ cells_as)[j.val]'j.isLt)))
          rw [List.getElem_append_left hi, List.getElem_append_left hj]
          exact hPart_a.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
        · change Disjoint (interior (polyCellSet ((cells_a ++ cells_as)[i.val]'i.isLt)))
            (interior (polyCellSet ((cells_a ++ cells_as)[j.val]'j.isLt)))
          rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
          obtain ⟨b, hb, hSub_b⟩ := hSub_as _ (List.getElem_mem _)
          have hab_ne : a ≠ b := fun hEq => ha_not_mem (hEq ▸ hb)
          have hDisjOpen := hDisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hab_ne
          rw [← (hIntBox _ _ (hLt a List.mem_cons_self)).1,
              ← (hIntBox _ _ (hLt b (List.mem_cons_of_mem a hb))).1] at hDisjOpen
          exact hDisjOpen.mono (interior_mono (hSub_a _ (List.getElem_mem _))) (interior_mono hSub_b)
        · change Disjoint (interior (polyCellSet ((cells_a ++ cells_as)[i.val]'i.isLt)))
            (interior (polyCellSet ((cells_a ++ cells_as)[j.val]'j.isLt)))
          rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
          obtain ⟨b, hb, hSub_b⟩ := hSub_as _ (List.getElem_mem _)
          have hba_ne : b ≠ a := fun hEq => ha_not_mem (hEq ▸ hb)
          have hDisjOpen := hDisj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hba_ne
          rw [← (hIntBox _ _ (hLt b (List.mem_cons_of_mem a hb))).1,
              ← (hIntBox _ _ (hLt a List.mem_cons_self)).1] at hDisjOpen
          exact hDisjOpen.mono (interior_mono hSub_b) (interior_mono (hSub_a _ (List.getElem_mem _)))
        · change Disjoint (interior (polyCellSet ((cells_a ++ cells_as)[i.val]'i.isLt)))
            (interior (polyCellSet ((cells_a ++ cells_as)[j.val]'j.isLt)))
          have hi2 : i.val - cells_a.length < cells_as.length := by
            have := i.isLt; simp only [List.length_append] at this; omega
          have hj2 : j.val - cells_a.length < cells_as.length := by
            have := j.isLt; simp only [List.length_append] at this; omega
          rw [List.getElem_append_right (Nat.le_of_not_lt hi),
              List.getElem_append_right (Nat.le_of_not_lt hj)]
          refine hPart_as.2.1 ⟨i.val - cells_a.length, hi2⟩ ⟨j.val - cells_a.length, hj2⟩ ?_
          intro h; have hval : i.val - cells_a.length = j.val - cells_a.length := Fin.mk.inj h
          exact hij (Fin.ext (by omega))
      · ext x
        simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append, hPart_a.2.2, hPart_as.2.2]
        constructor
        · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
          · exact ⟨H, Or.inl hH, hx⟩
          · exact ⟨H, Or.inr hH, hx⟩
        · rintro ⟨H, hH | hH, hx⟩
          · exact Or.inl ⟨H, hH, hx⟩
          · exact Or.inr ⟨H, hH, hx⟩
      · intro H hH
        rcases List.mem_append.mp hH with h1 | h2
        · exact ⟨a, List.mem_cons_self, hSub_a H h1⟩
        · obtain ⟨b, hb, hSub_b⟩ := hSub_as H h2
          exact ⟨b, List.mem_cons_of_mem a hb, hSub_b⟩
      · intro H hH
        rcases List.mem_append.mp hH with h1 | h2
        · exact hAff_a H h1
        · exact hAff_as H h2

  have hPA_congr : ∀ {X : Set R3} {F G : R3 → R3},
      IsPiecewiseAffineMapOn X G → Set.EqOn F G X → IsPiecewiseAffineMapOn X F := by
    rintro X F G ⟨hCont, cells, hPart, hAff⟩ hEq
    refine ⟨hCont.congr hEq, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hA⟩ := hAff H hH
    refine ⟨A, (hEq.mono ?_).trans hA⟩
    intro x hx; rw [hPart.2.2]; exact ⟨H, hH, hx⟩

  let diagLin (s : R3) : R3 →ₗ[ℝ] R3 :=
    { toFun := fun u => WithLp.toLp 2 (fun i : Fin 3 => s i * u i)
      map_add' := fun u v => by ext i; change s i * (u i + v i) = s i * u i + s i * v i; ring
      map_smul' := fun r u => by ext i; change s i * (r * u i) = r * (s i * u i); ring }
  let diagAffFwd (s c : R3) : R3 →ᵃ[ℝ] R3 :=
    (diagLin s).toAffineMap + AffineMap.const ℝ R3 c
  let diagAffInv (s c : R3) : R3 →ᵃ[ℝ] R3 :=
    let sInv : R3 := WithLp.toLp 2 (fun i : Fin 3 => (s i)⁻¹)
    (diagLin sInv).toAffineMap + AffineMap.const ℝ R3 (- diagLin sInv c)
  have hDiag_apply : ∀ s c u i, diagAffFwd s c u i = s i * u i + c i := by
    intro s c u i; rfl
  have hDiag_left : ∀ s c : R3, (∀ i : Fin 3, 0 < s i) →
      ∀ u : R3, diagAffInv s c (diagAffFwd s c u) = u := by
    intro s c hs u; ext i
    change (s i)⁻¹ * (s i * u i + c i) - (s i)⁻¹ * c i = u i
    have hne : s i ≠ 0 := ne_of_gt (hs i)
    field_simp [hne]; ring
  have hDiag_right : ∀ s c : R3, (∀ i : Fin 3, 0 < s i) →
      ∀ x : R3, diagAffFwd s c (diagAffInv s c x) = x := by
    intro s c hs x; ext i
    change s i * ((s i)⁻¹ * x i - (s i)⁻¹ * c i) + c i = x i
    have hne : s i ≠ 0 := ne_of_gt (hs i)
    field_simp [hne]; ring

  have hSingleBoxPart : ∀ lo hi : R3, (∀ i : Fin 3, lo i < hi i) →
      IsPolyCellPartition (closedBox3 lo hi) [boxPolyCell lo hi] := by
    intro lo hi hLt
    have hPart1 := hBoxListPart [()] (fun _ => lo) (fun _ => hi) (by decide)
      (fun _ _ => hLt) (fun _ _ _ _ hne => absurd rfl hne)
    simpa using hPart1

  have hDiagBoxPA : ∀ (lo hi s c : R3) (Y : Set R3) (G F : R3 → R3),
      (∀ i : Fin 3, lo i < hi i) →
      (∀ i : Fin 3, 0 < s i) →
      diagAffFwd s c '' closedBox3 lo hi ⊆ Y →
      IsPiecewiseAffineMapOn Y G →
      Set.EqOn F (G ∘ diagAffFwd s c) (closedBox3 lo hi) →
      IsPiecewiseAffineMapOn (closedBox3 lo hi) F := by
    intro lo hi s c Y G F hLt hs hSub hPAG hEq
    have hComp : ((G ∘ diagAffFwd s c) ∘ diagAffInv s c) = G := by
      funext y; simp [Function.comp, hDiag_right s c hs y]
    have hPA_img : IsPiecewiseAffineMapOn (diagAffInv s c '' Y) (G ∘ diagAffFwd s c) := by
      apply poly_cell_partition_restriction_and_pullback.2 Y (diagAffInv s c) (diagAffFwd s c)
        (G ∘ diagAffFwd s c) (hDiag_right s c hs) (hDiag_left s c hs)
      rwa [hComp]
    have hPA_comp : IsPiecewiseAffineMapOn (closedBox3 lo hi) (G ∘ diagAffFwd s c) := by
      refine poly_cell_partition_restriction_and_pullback.1 (closedBox3 lo hi)
        (diagAffInv s c '' Y) [boxPolyCell lo hi] (G ∘ diagAffFwd s c)
        (hSingleBoxPart lo hi hLt) ?_ hPA_img
      intro u hu
      exact ⟨diagAffFwd s c u, hSub (Set.mem_image_of_mem _ hu), hDiag_left s c hs u⟩
    exact hPA_congr hPA_comp hEq

  have hBoxConvex : ∀ a b : R3, Convex ℝ (closedBox3 a b) := by
    intro a b x hx y hy α β hα hβ hαβ i
    have hxi := hx i; have hyi := hy i
    change a i ≤ α * x i + β * y i ∧ α * x i + β * y i ≤ b i
    constructor
    · calc a i = (α + β) * a i := by rw [hαβ, one_mul]
        _ = α * a i + β * a i := by ring
        _ ≤ α * x i + β * y i :=
          add_le_add (mul_le_mul_of_nonneg_left hxi.1 hα) (mul_le_mul_of_nonneg_left hyi.1 hβ)
    · calc α * x i + β * y i
          ≤ α * b i + β * b i :=
            add_le_add (mul_le_mul_of_nonneg_left hxi.2 hα) (mul_le_mul_of_nonneg_left hyi.2 hβ)
        _ = (α + β) * b i := by ring
        _ = b i := by rw [hαβ, one_mul]

  have hOpenBoxConvex : ∀ a b : R3, Convex ℝ (openBox3 a b) := by
    intro a b x hx y hy α β hα hβ hαβ i
    have hxi := hx i; have hyi := hy i
    change a i < α * x i + β * y i ∧ α * x i + β * y i < b i
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      subst hβ1; simp [hyi.1, hyi.2]
    · constructor
      · calc a i = (α + β) * a i := by rw [hαβ, one_mul]
          _ = α * a i + β * a i := by ring
          _ < α * x i + β * y i :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi.1 hα_pos)
              (mul_le_mul_of_nonneg_left (le_of_lt hyi.1) hβ)
      · calc α * x i + β * y i
            < α * b i + β * b i :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi.2 hα_pos)
                (mul_le_mul_of_nonneg_left (le_of_lt hyi.2) hβ)
          _ = (α + β) * b i := by ring
          _ = b i := by rw [hαβ, one_mul]

  have hConvAbsLt : ∀ (a b R α β : ℝ), |a| < R → |b| < R → 0 < α → 0 ≤ β → α + β = 1 →
      |α * a + β * b| < R := by
    intro a b R α β ha hb hα hβ hαβ
    rcases abs_lt.mp ha with ⟨ha1, ha2⟩
    rcases abs_lt.mp hb with ⟨hb1, hb2⟩
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

  
  
  
  have hTau1_odd : ∀ t : ℝ, tau1 (-t) = -tau1 t := by
    intro t
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hpos : 0 ≤ -t := by linarith
      have hnot : ¬ (0 ≤ t) := by linarith
      simp [tau1, hpos, hnot]
    · simp [tau1, tau1Pos]
    · have hpos : 0 ≤ t := by linarith
      have hnot : ¬ (0 ≤ -t) := by linarith
      simp [tau1, hpos, hnot]

  have hTau1_id : ∀ t : ℝ, |t| ≤ 1 → tau1 t = t := by
    intro t ht
    rcases abs_le.mp ht with ⟨hlo, hhi⟩
    by_cases h0 : 0 ≤ t
    · simp [tau1, tau1Pos, h0, hhi]
    · have hneg : -t ≤ 1 := by linarith
      simp [tau1, tau1Pos, h0, hneg]

  have hTau1_nat : ∀ n : ℕ, 1 ≤ n → tau1 (n : ℝ) = 2 - (1 / 2 : ℝ) ^ (n - 1) := by
    intro n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    by_cases hn1 : n = 1
    · subst hn1; norm_num [tau1, tau1Pos]
    · have hgt1 : ¬ ((n : ℝ) ≤ 1) := by exact_mod_cast (show ¬ (n ≤ 1) by omega)
      simp only [tau1, hn0, ↓reduceIte, tau1Pos, hgt1]
      have hfl : Int.floor (n : ℝ) = (n : ℤ) := Int.floor_natCast n
      have hto : (Int.floor (n : ℝ)).toNat = n := by rw [hfl]; exact Int.toNat_natCast n
      rw [hto]
      ring

  have hTau1_unit : ∀ z : ℤ,
      tau1 (z : ℝ) < tau1 ((z + 1 : ℤ) : ℝ) ∧
      ∀ t ∈ Set.Icc (z : ℝ) ((z + 1 : ℤ) : ℝ),
        tau1 t = tau1 (z : ℝ) + (tau1 ((z + 1 : ℤ) : ℝ) - tau1 (z : ℝ)) * (t - (z : ℝ)) := by
    have hPosUnit : ∀ n : ℕ, 1 ≤ n →
        tau1 (n : ℝ) < tau1 ((n + 1 : ℕ) : ℝ) ∧
        ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
          tau1 t = tau1 (n : ℝ) + (tau1 ((n + 1 : ℕ) : ℝ) - tau1 (n : ℝ)) * (t - (n : ℝ)) := by
      intro n hn
      have hv0 := hTau1_nat n hn
      have hv1 := hTau1_nat (n + 1) (by omega)
      have hpow : (1 / 2 : ℝ) ^ (n - 1) = 2 * (1 / 2 : ℝ) ^ n := by
        cases n with
        | zero => omega
        | succ m => simp [pow_succ]; ring
      have hdiff : tau1 ((n + 1 : ℕ) : ℝ) - tau1 (n : ℝ) = (1 / 2 : ℝ) ^ n := by
        rw [hv1, hv0, Nat.add_sub_cancel, hpow]; ring
      have hpos_pow : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
      refine ⟨by linarith, ?_⟩
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hgt_n
      · ring
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt_n1
        · push_cast; ring
        · have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have ht_gt1 : ¬ (t ≤ 1) := by linarith
          have ht_nonneg : 0 ≤ t := by linarith
          have hfl : Int.floor t = (n : ℤ) := by
            rw [Int.floor_eq_iff]
            exact ⟨le_of_lt hgt_n, by simpa [Nat.cast_add, Nat.cast_one] using hlt_n1⟩
          have hto : (Int.floor t).toNat = n := by rw [hfl]; exact Int.toNat_natCast n
          have ht_val : tau1 t = 2 - (1 / 2 : ℝ) ^ (n - 1) * (1 - (t - (n : ℝ)) / 2) := by
            simp only [tau1, ht_nonneg, ↓reduceIte, tau1Pos, ht_gt1, hto]
          rw [ht_val, hdiff, hv0, hpow]
          ring
    intro z
    by_cases hz1 : 1 ≤ z
    · let n : ℕ := z.toNat
      have hn1 : 1 ≤ n := by dsimp [n]; omega
      have hzn : (z : ℝ) = (n : ℝ) := by
        dsimp [n]; exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
      have hz1n : ((z + 1 : ℤ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [hzn, hz1n]
      exact hPosUnit n hn1
    · by_cases hz0 : z = 0
      · subst hz0
        refine ⟨by norm_num [hTau1_id 0 (by norm_num), hTau1_id 1 (by norm_num)], ?_⟩
        intro t ht
        have ht_abs : |t| ≤ 1 :=
          abs_le.mpr ⟨by norm_num at ht; linarith [ht.1], by norm_num at ht; linarith [ht.2]⟩
        rw [hTau1_id t ht_abs, show ((0 : ℤ) : ℝ) = 0 by norm_num,
            show ((0 + 1 : ℤ) : ℝ) = 1 by norm_num,
            hTau1_id 0 (by norm_num), hTau1_id 1 (by norm_num)]
        ring
      · by_cases hzm1 : z = -1
        · subst hzm1
          refine ⟨by norm_num [hTau1_id (-1) (by norm_num), hTau1_id 0 (by norm_num)], ?_⟩
          intro t ht
          have ht_abs : |t| ≤ 1 :=
            abs_le.mpr ⟨by norm_num at ht; linarith [ht.1], by norm_num at ht; linarith [ht.2]⟩
          rw [hTau1_id t ht_abs, show ((-1 : ℤ) : ℝ) = -1 by norm_num,
              show ((-1 + 1 : ℤ) : ℝ) = 0 by norm_num,
              hTau1_id (-1) (by norm_num), hTau1_id 0 (by norm_num)]
          ring
        · let n : ℕ := (-z - 1).toNat
          have hn1 : 1 ≤ n := by dsimp [n]; omega
          have h_neg_z1 : -((z + 1 : ℤ) : ℝ) = (n : ℝ) := by
            have : -(z + 1) = (n : ℤ) := by dsimp [n]; omega
            exact_mod_cast this
          have h_neg_z : -(z : ℝ) = ((n + 1 : ℕ) : ℝ) := by
            have : -z = ((n + 1 : ℕ) : ℤ) := by dsimp [n]; push_cast; omega
            exact_mod_cast this
          obtain ⟨hlt_n, hAff_n⟩ := hPosUnit n hn1
          have hv_z : tau1 (z : ℝ) = -tau1 ((n + 1 : ℕ) : ℝ) := by
            rw [← h_neg_z, hTau1_odd, neg_neg]
          have hv_z1 : tau1 ((z + 1 : ℤ) : ℝ) = -tau1 (n : ℝ) := by
            rw [← h_neg_z1, hTau1_odd, neg_neg]
          refine ⟨by linarith, ?_⟩
          intro t ht
          have hnt_mem : -t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
            rw [← h_neg_z1, ← h_neg_z]
            exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
          have hnt_eq := hAff_n (-t) hnt_mem
          have ht_eq : tau1 t = -tau1 (-t) := by rw [hTau1_odd]; ring
          rw [ht_eq, hnt_eq, hv_z, hv_z1, ← h_neg_z1]
          push_cast
          ring

  have hCont_tau1 : Continuous tau1 := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let z₀ : ℤ := Int.floor t₀
    let I_L : Set ℝ := Set.Icc ((z₀ - 1 : ℤ) : ℝ) (z₀ : ℝ)
    let I_R : Set ℝ := Set.Icc (z₀ : ℝ) ((z₀ + 1 : ℤ) : ℝ)
    have hCL : ContinuousOn tau1 I_L := by
      have hC_aff : Continuous (fun t : ℝ =>
          tau1 ((z₀ - 1 : ℤ) : ℝ) +
            (tau1 (z₀ : ℝ) - tau1 ((z₀ - 1 : ℤ) : ℝ)) * (t - ((z₀ - 1 : ℤ) : ℝ))) :=
        continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
      refine hC_aff.continuousOn.congr (fun t ht => ?_)
      have h1 : (((z₀ - 1 : ℤ) + 1 : ℤ) : ℝ) = (z₀ : ℝ) := by push_cast; ring
      have hAff := (hTau1_unit (z₀ - 1)).2 t (by rwa [h1])
      rwa [h1] at hAff
    have hCR : ContinuousOn tau1 I_R := by
      have hC_aff : Continuous (fun t : ℝ =>
          tau1 (z₀ : ℝ) + (tau1 ((z₀ + 1 : ℤ) : ℝ) - tau1 (z₀ : ℝ)) * (t - (z₀ : ℝ))) :=
        continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
      exact hC_aff.continuousOn.congr (fun t ht => (hTau1_unit z₀).2 t ht)
    have hCU : ContinuousOn tau1 (I_L ∪ I_R) :=
      hCL.union_of_isClosed hCR isClosed_Icc isClosed_Icc
    have hUnionEq : I_L ∪ I_R = Set.Icc ((z₀ - 1 : ℤ) : ℝ) ((z₀ + 1 : ℤ) : ℝ) := by
      ext t; simp only [I_L, I_R, Set.mem_union, Set.mem_Icc]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, le_trans h2 (by push_cast; linarith)⟩
        · exact ⟨le_trans (by push_cast; linarith) h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases le_total t (z₀ : ℝ) with hle | hge
        · exact Or.inl ⟨h1, hle⟩
        · exact Or.inr ⟨hge, h2⟩
    rw [hUnionEq] at hCU
    refine hCU.continuousAt (Icc_mem_nhds ?_ ?_)
    · have := Int.floor_le t₀; push_cast; linarith
    · have := Int.lt_floor_add_one t₀; push_cast; linarith

  have hMono_tau1 : StrictMono tau1 := by
    have hIntMono : ∀ (z : ℤ) (d : ℕ), tau1 (z : ℝ) ≤ tau1 ((z + (d : ℤ) : ℤ) : ℝ) := by
      intro z d
      induction d with
      | zero => simp
      | succ k ih =>
        have hstep := (hTau1_unit (z + (k : ℤ))).1
        have hcast : ((z + (k : ℤ) + 1 : ℤ) : ℝ) = ((z + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [hcast] at hstep
        exact le_trans ih (le_of_lt hstep)
    intro a b hab
    let za : ℤ := Int.floor a
    let zb : ℤ := Int.floor b
    have ha_lt1 : a < ((za + 1 : ℤ) : ℝ) := by
      dsimp [za]; push_cast; exact Int.lt_floor_add_one a
    have hb_lt1 : b < ((zb + 1 : ℤ) : ℝ) := by
      dsimp [zb]; push_cast; exact Int.lt_floor_add_one b
    have ha_mem : a ∈ Set.Icc (za : ℝ) ((za + 1 : ℤ) : ℝ) :=
      ⟨Int.floor_le a, le_of_lt ha_lt1⟩
    have hb_mem : b ∈ Set.Icc (zb : ℝ) ((zb + 1 : ℤ) : ℝ) :=
      ⟨Int.floor_le b, le_of_lt hb_lt1⟩
    have hzab : za ≤ zb := Int.floor_mono (le_of_lt hab)
    obtain ⟨hza_lt, hza_aff⟩ := hTau1_unit za
    obtain ⟨hzb_lt, hzb_aff⟩ := hTau1_unit zb
    rcases eq_or_lt_of_le hzab with hEq | hLt
    · rw [← hEq] at hb_mem
      rw [hza_aff a ha_mem, hza_aff b hb_mem]
      have hpos : 0 < tau1 ((za + 1 : ℤ) : ℝ) - tau1 (za : ℝ) := sub_pos.mpr hza_lt
      nlinarith
    · have ha_lt_za1 : tau1 a < tau1 ((za + 1 : ℤ) : ℝ) := by
        rw [hza_aff a ha_mem]
        have hpos : 0 < tau1 ((za + 1 : ℤ) : ℝ) - tau1 (za : ℝ) := sub_pos.mpr hza_lt
        have h1 : (za + 1 : ℤ) = za + 1 := rfl
        have hsub : a - (za : ℝ) < 1 := by push_cast at ha_lt1; linarith
        nlinarith
      let d : ℕ := (zb - (za + 1)).toNat
      have hd_eq : (za + 1 : ℤ) + (d : ℤ) = zb := by dsimp [d]; omega
      have hmid : tau1 ((za + 1 : ℤ) : ℝ) ≤ tau1 (zb : ℝ) := by
        simpa [hd_eq] using hIntMono (za + 1) d
      have hzb_le_b : tau1 (zb : ℝ) ≤ tau1 b := by
        rw [hzb_aff b hb_mem]
        have hpos : 0 ≤ tau1 ((zb + 1 : ℤ) : ℝ) - tau1 (zb : ℝ) := le_of_lt (sub_pos.mpr hzb_lt)
        have hsub : 0 ≤ b - (zb : ℝ) := sub_nonneg.mpr hb_mem.1
        nlinarith
      exact lt_of_lt_of_le ha_lt_za1 (le_trans hmid hzb_le_b)

  have hTau1_abs_lt2 : ∀ t : ℝ, |tau1 t| < 2 := by
    intro t
    let N : ℕ := (Int.floor |t|).toNat + 1
    have hN1 : 1 ≤ N := by dsimp [N]; omega
    have hfl_nonneg : 0 ≤ Int.floor |t| := Int.floor_nonneg.mpr (abs_nonneg t)
    have hN_gt : |t| < (N : ℝ) := by
      have h1 := Int.lt_floor_add_one |t|
      have h2 : ((Int.floor |t|).toNat : ℝ) = (Int.floor |t| : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
      dsimp [N]; push_cast; linarith
    rcases abs_lt.mp hN_gt with ⟨ht_lo, ht_hi⟩
    have hvN : tau1 (N : ℝ) = 2 - (1 / 2 : ℝ) ^ (N - 1) := hTau1_nat N hN1
    have hpow_pos : 0 < (1 / 2 : ℝ) ^ (N - 1) := pow_pos (by norm_num) _
    have hhi : tau1 t < 2 := lt_trans (hMono_tau1 ht_hi) (by linarith)
    have hlo : -2 < tau1 t := by
      have hmN : tau1 (-(N : ℝ)) = -(2 - (1 / 2 : ℝ) ^ (N - 1)) := by
        rw [hTau1_odd, hvN]
      linarith [hMono_tau1 ht_lo]
    exact abs_lt.mpr ⟨hlo, hhi⟩

  have hRange_tau1 : Set.range tau1 = Set.Ioo (-2 : ℝ) 2 := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact abs_lt.mp (hTau1_abs_lt2 t)
    · intro hy
      have hy_abs : |y| < 2 := abs_lt.mpr hy
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hy_abs) (by norm_num : (1 / 2 : ℝ) < 1)
      let N : ℕ := k + 1
      have hN1 : 1 ≤ N := by dsimp [N]; omega
      have hvN : tau1 (N : ℝ) = 2 - (1 / 2 : ℝ) ^ k := by
        simpa [N] using hTau1_nat N hN1
      have hvmN : tau1 (-(N : ℝ)) = -(2 - (1 / 2 : ℝ) ^ k) := by rw [hTau1_odd, hvN]
      have hy_mem : y ∈ Set.Icc (tau1 (-(N : ℝ))) (tau1 (N : ℝ)) := by
        rw [hvmN, hvN]
        exact ⟨by linarith [(abs_lt.mp (by linarith [abs_nonneg y] : |y| < 2 - (1 / 2 : ℝ) ^ k)).1],
               by linarith [(abs_lt.mp (by linarith [abs_nonneg y] : |y| < 2 - (1 / 2 : ℝ) ^ k)).2]⟩
      have hle_N : -(N : ℝ) ≤ (N : ℝ) := by
        have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith
      obtain ⟨t, _, hty⟩ :=
        intermediate_value_Icc hle_N hCont_tau1.continuousOn hy_mem
      exact ⟨t, hty⟩

  obtain ⟨tau1Inv, hLeft_tau1, hRight_tau1, hContOn_tau1Inv⟩ :
      ∃ tau1Inv : ℝ → ℝ,
        (∀ t : ℝ, tau1Inv (tau1 t) = t) ∧
        (∀ y ∈ Set.Ioo (-2 : ℝ) 2, tau1 (tau1Inv y) = y) ∧
        ContinuousOn tau1Inv (Set.Ioo (-2 : ℝ) 2) := by
    let tau1Inv : ℝ → ℝ := fun y =>
      if h : y ∈ Set.range tau1 then Classical.choose h else 0
    have hLeft_tau1 : ∀ t : ℝ, tau1Inv (tau1 t) = t := by
      intro t
      have hm : tau1 t ∈ Set.range tau1 := ⟨t, rfl⟩
      dsimp [tau1Inv]
      rw [dif_pos hm]
      exact hMono_tau1.injective (Classical.choose_spec hm)
    have hRight_tau1 : ∀ y ∈ Set.Ioo (-2 : ℝ) 2, tau1 (tau1Inv y) = y := by
      intro y hy
      have hm : y ∈ Set.range tau1 := by rwa [hRange_tau1]
      dsimp [tau1Inv]
      rw [dif_pos hm]
      exact Classical.choose_spec hm
    have hContOn_tau1Inv : ContinuousOn tau1Inv (Set.Ioo (-2 : ℝ) 2) := by
      intro y₀ hy₀
      have hy₀_abs : |y₀| < 2 := abs_lt.mpr hy₀
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hy₀_abs) (by norm_num : (1 / 2 : ℝ) < 1)
      let N : ℕ := k + 1
      have hvN : tau1 (N : ℝ) = 2 - (1 / 2 : ℝ) ^ k := by
        simpa [N] using hTau1_nat N (by dsimp [N]; omega)
      have hvmN : tau1 (-(N : ℝ)) = -tau1 (N : ℝ) := hTau1_odd (N : ℝ)
      let K_N : Set ℝ := Set.Icc (-(N : ℝ)) (N : ℝ)
      have hContImg : ContinuousOn tau1Inv (tau1 '' K_N) :=
        (hCompactBij K_N isCompact_Icc tau1 hCont_tau1.continuousOn
          hMono_tau1.injective.injOn).2.1 tau1Inv (fun t _ => hLeft_tau1 t)
      have hSub_Ioo : Set.Ioo (-tau1 (N : ℝ)) (tau1 (N : ℝ)) ⊆ tau1 '' K_N := by
        intro y hy
        have hle_N : -(N : ℝ) ≤ (N : ℝ) := by
          have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith
        apply intermediate_value_Icc hle_N hCont_tau1.continuousOn
        rw [hvmN]
        exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hy₀_in : y₀ ∈ Set.Ioo (-tau1 (N : ℝ)) (tau1 (N : ℝ)) := by
        rw [hvN]
        rcases abs_lt.mp (show |y₀| < 2 - (1 / 2 : ℝ) ^ k by linarith) with ⟨h1, h2⟩
        exact ⟨by linarith, h2⟩
      have hContAt : ContinuousAt tau1Inv y₀ :=
        (hContImg.mono hSub_Ioo).continuousAt (Ioo_mem_nhds hy₀_in.1 hy₀_in.2)
      exact hContAt.continuousWithinAt
    exact ⟨tau1Inv, hLeft_tau1, hRight_tau1, hContOn_tau1Inv⟩

  let psiVertInv : R3 → R3 := fun x =>
    BraidClosure.mkR3 (x 0) (x 1) (tau1Inv (x 2))
  have hCont_psiVert : Continuous psiVert :=
    hCont_mkR3 (fun u : R3 => u 0) (fun u : R3 => u 1) (fun u : R3 => tau1 (u 2))
      (hCont_coord 0) (hCont_coord 1) (hCont_tau1.comp (hCont_coord 2))
  have hPsiVert_id : ∀ u : R3, |u 2| ≤ 1 → psiVert u = u := by
    intro u hu
    ext i
    fin_cases i <;> simp only [hFin0, hFin1, hFin2, psiVert, hMk0, hMk1, hMk2, hTau1_id (u 2) hu]
  have hPsiVert_lt2 : ∀ u : R3, |(psiVert u) 2| < 2 := by
    intro u; exact hTau1_abs_lt2 (u 2)
  have hLeft_psiVert : ∀ u : R3, psiVertInv (psiVert u) = u := by
    intro u; ext i
    fin_cases i <;> simp only [hFin0, hFin1, hFin2, psiVert, psiVertInv, hMk0, hMk1, hMk2, hLeft_tau1]
  have hRight_psiVert : ∀ x : R3, |x 2| < 2 → psiVert (psiVertInv x) = x := by
    intro x hx; ext i
    fin_cases i <;> simp only [hFin0, hFin1, hFin2, psiVert, psiVertInv, hMk0, hMk1, hMk2, hRight_tau1 (x 2) (abs_lt.mp hx)]
  have hContOn_psiVertInv : ContinuousOn psiVertInv {x : R3 | |x 2| < 2} := by
    refine hContOn_mkR3 (fun x : R3 => x 0) (fun x : R3 => x 1) (fun x : R3 => tau1Inv (x 2))
      (hCont_coord 0).continuousOn (hCont_coord 1).continuousOn ?_
    exact hContOn_tau1Inv.comp (hCont_coord 2).continuousOn (fun x hx => abs_lt.mp hx)

  let h_tilde : R3 → R3 := fun u => h (psiVert u)
  let h_tilde_inv : R3 → R3 := fun y => psiVertInv (h_inv y)
  let U_slab2 : Set R3 := {y : R3 | |(h_inv y) 2| < 2}
  have hOpen_Uslab2 : IsOpen U_slab2 :=
    isOpen_lt ((hCont_coord 2).comp hCont_hinv).abs continuous_const
  have hCont_htilde : Continuous h_tilde := hCont_h.comp hCont_psiVert
  have hContOn_htinv : ContinuousOn h_tilde_inv U_slab2 :=
    hContOn_psiVertInv.comp hCont_hinv.continuousOn (fun y hy => hy)
  have hMem_htilde : ∀ u : R3, h_tilde u ∈ U_slab2 := by
    intro u
    change |(h_inv (h (psiVert u))) 2| < 2
    rw [hLeft_h]
    exact hPsiVert_lt2 u
  have hLeft_htilde : ∀ u : R3, h_tilde_inv (h_tilde u) = u := by
    intro u; dsimp [h_tilde, h_tilde_inv]; rw [hLeft_h, hLeft_psiVert]
  have hRight_htilde : ∀ y ∈ U_slab2, h_tilde (h_tilde_inv y) = y := by
    intro y hy; dsimp [h_tilde, h_tilde_inv]; rw [hRight_psiVert (h_inv y) hy, hRight_h]
  have hInj_htilde : Function.Injective h_tilde :=
    Function.LeftInverse.injective hLeft_htilde
  have hOpen_htilde : ∀ V : Set R3, IsOpen V → IsOpen (h_tilde '' V) := by
    intro V hOpenV
    have hEq : h_tilde '' V = U_slab2 ∩ h_tilde_inv ⁻¹' V := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hMem_htilde u, by simpa [hLeft_htilde u] using hu⟩
      · rintro ⟨hyU, hyV⟩
        exact ⟨h_tilde_inv y, hyV, hRight_htilde y hyU⟩
    rw [hEq]
    exact hContOn_htinv.isOpen_inter_preimage hOpen_Uslab2 hOpenV

  
  
  
  let y_m_lo : ℤ → ℝ := fun m => tau1 ((4 * m - 1 : ℤ) : ℝ)
  let y_m_0 : ℤ → ℝ := fun m => tau1 ((4 * m : ℤ) : ℝ)
  let y_m_hi : ℤ → ℝ := fun m => tau1 ((4 * m + 1 : ℤ) : ℝ)
  let tauTilde : ℤ → ℝ → ℝ := fun m t =>
    if t < -1 then y_m_lo m + (t + 1)
    else if 1 < t then y_m_hi m + (t - 1)
    else tau1 (4 * (m : ℝ) + t)
  let tauTildeInv : ℤ → ℝ → ℝ := fun m s =>
    if s < y_m_lo m then -1 + (s - y_m_lo m)
    else if s < y_m_0 m then -1 + (s - y_m_lo m) / (y_m_0 m - y_m_lo m)
    else if s ≤ y_m_hi m then (s - y_m_0 m) / (y_m_hi m - y_m_0 m)
    else 1 + (s - y_m_hi m)

  have hTauTilde_props : ∀ m : ℤ,
      y_m_lo m < y_m_0 m ∧ y_m_0 m < y_m_hi m ∧
      Continuous (tauTilde m) ∧ Continuous (tauTildeInv m) ∧
      (∀ t : ℝ, tauTildeInv m (tauTilde m t) = t) ∧
      (∀ s : ℝ, tauTilde m (tauTildeInv m s) = s) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, tauTilde m t = tau1 (4 * (m : ℝ) + t)) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 0,
        tauTilde m t = (y_m_0 m - y_m_lo m) * t + y_m_0 m) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        tauTilde m t = (y_m_hi m - y_m_0 m) * t + y_m_0 m) := by
    intro m
    have hlt_lo0 : y_m_lo m < y_m_0 m := by
      simpa [y_m_lo, y_m_0] using (hTau1_unit (4 * m - 1)).1
    have hlt_0hi : y_m_0 m < y_m_hi m := by
      simpa [y_m_0, y_m_hi] using (hTau1_unit (4 * m)).1
    have hd1_pos : 0 < y_m_0 m - y_m_lo m := sub_pos.mpr hlt_lo0
    have hd2_pos : 0 < y_m_hi m - y_m_0 m := sub_pos.mpr hlt_0hi
    have hd1_ne : y_m_0 m - y_m_lo m ≠ 0 := ne_of_gt hd1_pos
    have hd2_ne : y_m_hi m - y_m_0 m ≠ 0 := ne_of_gt hd2_pos
    have hMid_Icc : ∀ t ∈ Set.Icc (-1 : ℝ) 1, tauTilde m t = tau1 (4 * (m : ℝ) + t) := by
      intro t ht
      have h1 : ¬ (t < -1) := not_lt.mpr ht.1
      have h2 : ¬ (1 < t) := not_lt.mpr ht.2
      simp [tauTilde, h1, h2]
    have hAff_neg : ∀ t ∈ Set.Icc (-1 : ℝ) 0,
        tauTilde m t = (y_m_0 m - y_m_lo m) * t + y_m_0 m := by
      intro t ht
      rw [hMid_Icc t ⟨ht.1, by linarith [ht.2]⟩]
      have hmem : 4 * (m : ℝ) + t ∈ Set.Icc ((4 * m - 1 : ℤ) : ℝ) (((4 * m - 1 : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hEq := (hTau1_unit (4 * m - 1)).2 (4 * (m : ℝ) + t) hmem
      have hz1 : (((4 * m - 1 : ℤ) + 1 : ℤ) : ℝ) = ((4 * m : ℤ) : ℝ) := by push_cast; ring
      rw [hz1] at hEq
      dsimp [y_m_lo, y_m_0]
      rw [hEq]
      push_cast; ring
    have hAff_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        tauTilde m t = (y_m_hi m - y_m_0 m) * t + y_m_0 m := by
      intro t ht
      rw [hMid_Icc t ⟨by linarith [ht.1], ht.2⟩]
      have hmem : 4 * (m : ℝ) + t ∈ Set.Icc ((4 * m : ℤ) : ℝ) ((4 * m + 1 : ℤ) : ℝ) := by
        push_cast; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hEq := (hTau1_unit (4 * m)).2 (4 * (m : ℝ) + t) hmem
      dsimp [y_m_0, y_m_hi]
      rw [hEq]
      push_cast; ring
    have hCont_fwd : Continuous (tauTilde m) := by
      rw [← continuousOn_univ]
      have hU : (Set.univ : Set ℝ) = Set.Iic (-1) ∪ (Set.Icc (-1) 1 ∪ Set.Ici 1) := by
        ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, true_iff]
        rcases lt_or_ge t (-1) with h1 | h1
        · exact Or.inl (le_of_lt h1)
        · rcases le_or_gt t 1 with h2 | h2
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr (le_of_lt h2))
      rw [hU]
      refine ContinuousOn.union_of_isClosed ?_
        (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici)
        isClosed_Iic (isClosed_Icc.union isClosed_Ici)
      · have hC_lo : Continuous (fun t : ℝ => y_m_lo m + (t + 1)) :=
          continuous_const.add (continuous_id.add continuous_const)
        refine hC_lo.continuousOn.congr (fun t ht => ?_)
        rcases lt_or_eq_of_le (Set.mem_Iic.mp ht) with hlt | rfl
        · simp [tauTilde, hlt]
        · rw [hAff_neg (-1) ⟨le_rfl, by norm_num⟩]; ring
      · exact (hCont_tau1.comp (continuous_const.add continuous_id)).continuousOn.congr hMid_Icc
      · have hC_hi : Continuous (fun t : ℝ => y_m_hi m + (t - 1)) :=
          continuous_const.add (continuous_id.sub continuous_const)
        refine hC_hi.continuousOn.congr (fun t ht => ?_)
        rcases lt_or_eq_of_le (Set.mem_Ici.mp ht) with hlt | rfl
        · have hnot : ¬ (t < -1) := by linarith
          simp [tauTilde, hnot, hlt]
        · rw [hAff_pos 1 ⟨by norm_num, le_rfl⟩]; ring
    have hCont_inv : Continuous (tauTildeInv m) := by
      rw [← continuousOn_univ]
      have hU : (Set.univ : Set ℝ) =
          Set.Iic (y_m_lo m) ∪ (Set.Icc (y_m_lo m) (y_m_0 m) ∪
            (Set.Icc (y_m_0 m) (y_m_hi m) ∪ Set.Ici (y_m_hi m))) := by
        ext s; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, true_iff]
        rcases le_total s (y_m_lo m) with h1 | h1
        · exact Or.inl h1
        · rcases le_total s (y_m_0 m) with h2 | h2
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · rcases le_total s (y_m_hi m) with h3 | h3
            · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
            · exact Or.inr (Or.inr (Or.inr h3))
      rw [hU]
      refine ContinuousOn.union_of_isClosed ?_
        (ContinuousOn.union_of_isClosed ?_
          (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici)
          isClosed_Icc (isClosed_Icc.union isClosed_Ici))
        isClosed_Iic (isClosed_Icc.union (isClosed_Icc.union isClosed_Ici))
      · have hC1 : Continuous (fun s : ℝ => (-1 : ℝ) + (s - y_m_lo m)) :=
          continuous_const.add (continuous_id.sub continuous_const)
        refine hC1.continuousOn.congr (fun s hs => ?_)
        rcases lt_or_eq_of_le (Set.mem_Iic.mp hs) with hlt | rfl
        · simp [tauTildeInv, hlt]
        · simp [tauTildeInv, hlt_lo0]
      · have hC2 : Continuous (fun s : ℝ => (-1 : ℝ) + (s - y_m_lo m) / (y_m_0 m - y_m_lo m)) :=
          continuous_const.add ((continuous_id.sub continuous_const).div_const _)
        refine hC2.continuousOn.congr (fun s hs => ?_)
        have hn1 : ¬ (s < y_m_lo m) := not_lt.mpr hs.1
        rcases lt_or_eq_of_le hs.2 with hlt | rfl
        · simp [tauTildeInv, hn1, hlt]
        · have hn2 : ¬ (y_m_0 m < y_m_0 m) := lt_irrefl _
          have hle3 : y_m_0 m ≤ y_m_hi m := le_of_lt hlt_0hi
          simp only [tauTildeInv, hn1, hn2, hle3, ↓reduceIte]
          field_simp [hd1_ne, hd2_ne]; ring
      · have hC3 : Continuous (fun s : ℝ => (s - y_m_0 m) / (y_m_hi m - y_m_0 m)) :=
          (continuous_id.sub continuous_const).div_const _
        refine hC3.continuousOn.congr (fun s hs => ?_)
        have hn1 : ¬ (s < y_m_lo m) := by linarith [hs.1]
        have hn2 : ¬ (s < y_m_0 m) := not_lt.mpr hs.1
        simp [tauTildeInv, hn1, hn2, hs.2]
      · have hC4 : Continuous (fun s : ℝ => (1 : ℝ) + (s - y_m_hi m)) :=
          continuous_const.add (continuous_id.sub continuous_const)
        refine hC4.continuousOn.congr (fun s hs => ?_)
        rcases lt_or_eq_of_le (Set.mem_Ici.mp hs) with hlt | rfl
        · have hn1 : ¬ (s < y_m_lo m) := by linarith
          have hn2 : ¬ (s < y_m_0 m) := by linarith
          have hn3 : ¬ (s ≤ y_m_hi m) := not_le.mpr hlt
          simp [tauTildeInv, hn1, hn2, hn3]
        · have hn1 : ¬ (y_m_hi m < y_m_lo m) := by linarith
          have hn2 : ¬ (y_m_hi m < y_m_0 m) := by linarith
          simp only [tauTildeInv, hn1, hn2, le_rfl, ↓reduceIte]
          field_simp [hd2_ne]; ring
    have hL : ∀ t : ℝ, tauTildeInv m (tauTilde m t) = t := by
      intro t
      by_cases ht1 : t < -1
      · have hs : tauTilde m t = y_m_lo m + (t + 1) := by simp [tauTilde, ht1]
        have hslt : tauTilde m t < y_m_lo m := by linarith
        dsimp [tauTildeInv]; rw [if_pos hslt, hs]; ring
      · by_cases ht0 : t < 0
        · have hs : tauTilde m t = (y_m_0 m - y_m_lo m) * t + y_m_0 m :=
            hAff_neg t ⟨not_lt.mp ht1, le_of_lt ht0⟩
          have hs_ge : ¬ (tauTilde m t < y_m_lo m) := by
            rw [hs]; push_neg; nlinarith [not_lt.mp ht1]
          have hs_lt0 : tauTilde m t < y_m_0 m := by rw [hs]; nlinarith
          dsimp [tauTildeInv]; rw [if_neg hs_ge, if_pos hs_lt0, hs]; field_simp [hd1_ne]; ring
        · by_cases ht_hi : t ≤ 1
          · have hs : tauTilde m t = (y_m_hi m - y_m_0 m) * t + y_m_0 m :=
              hAff_pos t ⟨not_lt.mp ht0, ht_hi⟩
            have hs_ge0 : y_m_0 m ≤ tauTilde m t := by rw [hs]; nlinarith [not_lt.mp ht0]
            have hs_le : tauTilde m t ≤ y_m_hi m := by rw [hs]; nlinarith
            have hn1 : ¬ (tauTilde m t < y_m_lo m) := by linarith
            have hn2 : ¬ (tauTilde m t < y_m_0 m) := not_lt.mpr hs_ge0
            dsimp [tauTildeInv]; rw [if_neg hn1, if_neg hn2, if_pos hs_le, hs]; field_simp [hd2_ne]; ring
          · have hgt1 : 1 < t := not_le.mp ht_hi
            have hs : tauTilde m t = y_m_hi m + (t - 1) := by simp [tauTilde, ht1, hgt1]
            have hn1 : ¬ (tauTilde m t < y_m_lo m) := by linarith
            have hn2 : ¬ (tauTilde m t < y_m_0 m) := by linarith
            have hn3 : ¬ (tauTilde m t ≤ y_m_hi m) := by linarith
            dsimp [tauTildeInv]; rw [if_neg hn1, if_neg hn2, if_neg hn3, hs]; ring
    have hR : ∀ s : ℝ, tauTilde m (tauTildeInv m s) = s := by
      intro s
      by_cases hs1 : s < y_m_lo m
      · have ht : tauTildeInv m s = -1 + (s - y_m_lo m) := by simp [tauTildeInv, hs1]
        have htlt : tauTildeInv m s < -1 := by linarith
        dsimp [tauTilde]; rw [if_pos htlt, ht]; ring
      · by_cases hs2 : s < y_m_0 m
        · have ht : tauTildeInv m s = -1 + (s - y_m_lo m) / (y_m_0 m - y_m_lo m) := by
            simp [tauTildeInv, hs1, hs2]
          have ht_mem : tauTildeInv m s ∈ Set.Icc (-1 : ℝ) 0 := by
            rw [ht]
            have hdiv_ge : 0 ≤ (s - y_m_lo m) / (y_m_0 m - y_m_lo m) :=
              div_nonneg (by linarith [not_lt.mp hs1]) (le_of_lt hd1_pos)
            have hdiv_le : (s - y_m_lo m) / (y_m_0 m - y_m_lo m) ≤ 1 :=
              le_of_lt ((div_lt_one hd1_pos).mpr (by linarith))
            exact ⟨by linarith, by linarith⟩
          rw [hAff_neg _ ht_mem, ht]; field_simp [hd1_ne]; ring
        · by_cases hs3 : s ≤ y_m_hi m
          · have ht : tauTildeInv m s = (s - y_m_0 m) / (y_m_hi m - y_m_0 m) := by
              simp [tauTildeInv, hs1, hs2, hs3]
            have ht_mem : tauTildeInv m s ∈ Set.Icc (0 : ℝ) 1 := by
              rw [ht]
              exact ⟨div_nonneg (by linarith [not_lt.mp hs2]) (le_of_lt hd2_pos),
                     (div_le_one hd2_pos).mpr (by linarith)⟩
            rw [hAff_pos _ ht_mem, ht]; field_simp [hd2_ne]; ring
          · have hgt : y_m_hi m < s := not_le.mp hs3
            have ht : tauTildeInv m s = 1 + (s - y_m_hi m) := by simp [tauTildeInv, hs1, hs2, hs3]
            have hn1 : ¬ (tauTildeInv m s < -1) := by linarith
            have hgt1 : 1 < tauTildeInv m s := by linarith
            dsimp [tauTilde]; rw [if_neg hn1, if_pos hgt1, ht]; ring
    exact ⟨hlt_lo0, hlt_0hi, hCont_fwd, hCont_inv, hL, hR, hMid_Icc, hAff_neg, hAff_pos⟩

  let f_m : ℤ → R3 → R3 := fun m v =>
    h (BraidClosure.mkR3 (v 0) (v 1) (tauTilde m (v 2)))
  let f_m_inv : ℤ → R3 → R3 := fun m y =>
    BraidClosure.mkR3 ((h_inv y) 0) ((h_inv y) 1) (tauTildeInv m ((h_inv y) 2))

  have hf_m_props : ∀ m : ℤ,
      Continuous (f_m m) ∧ Continuous (f_m_inv m) ∧
      (∀ v : R3, f_m_inv m (f_m m v) = v) ∧
      (∀ y : R3, f_m m (f_m_inv m y) = y) ∧
      IsPiecewiseAffineMapOn (twoHandleRimCollar η 1) (f_m m) := by
    intro m
    obtain ⟨hlt1, hlt2, hC_tt, hC_tti, hL_tt, hR_tt, hMid_tt, hAff_n, hAff_p⟩ := hTauTilde_props m
    have hCf : Continuous (f_m m) :=
      hCont_h.comp (hCont_mkR3 (fun v : R3 => v 0) (fun v : R3 => v 1) (fun v : R3 => tauTilde m (v 2))
        (hCont_coord 0) (hCont_coord 1) (hC_tt.comp (hCont_coord 2)))
    have hCfi : Continuous (f_m_inv m) :=
      hCont_mkR3 (fun y : R3 => (h_inv y) 0) (fun y : R3 => (h_inv y) 1) (fun y : R3 => tauTildeInv m ((h_inv y) 2))
        ((hCont_coord 0).comp hCont_hinv) ((hCont_coord 1).comp hCont_hinv)
        (hC_tti.comp ((hCont_coord 2).comp hCont_hinv))
    have hLf : ∀ v : R3, f_m_inv m (f_m m v) = v := by
      intro v; dsimp [f_m, f_m_inv]; rw [hLeft_h]
      ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, hMk0, hMk1, hMk2, hL_tt]
    have hRf : ∀ y : R3, f_m m (f_m_inv m y) = y := by
      intro y; dsimp [f_m, f_m_inv]
      have hmk : BraidClosure.mkR3 ((f_m_inv m y) 0) ((f_m_inv m y) 1) (tauTilde m ((f_m_inv m y) 2)) = h_inv y := by
        ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, f_m_inv, hMk0, hMk1, hMk2, hR_tt]
      rw [hmk, hRight_h]
    refine ⟨hCf, hCfi, hLf, hRf, ?_⟩
    let c₀ : ℝ := 1 - η
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith
    have hc₀_lt1 : c₀ < 1 := by dsimp [c₀]; linarith
    let rimLo2D : Fin 4 → ℝ × ℝ := fun k =>
      match k.val with
      | 0 => (c₀, -1)
      | 1 => (-1, -1)
      | 2 => (-c₀, c₀)
      | _ + 3 => (-c₀, -1)
    let rimHi2D : Fin 4 → ℝ × ℝ := fun k =>
      match k.val with
      | 0 => (1, 1)
      | 1 => (-c₀, 1)
      | 2 => (c₀, 1)
      | _ + 3 => (c₀, -c₀)
    let L8 : List (Fin 4 × Bool) :=
      (List.finRange 4).flatMap (fun k => [false, true].map (fun b => (k, b)))
    let lo8 : Fin 4 × Bool → R3 := fun kb =>
      BraidClosure.mkR3 (rimLo2D kb.1).1 (rimLo2D kb.1).2 (if kb.2 then 0 else -1)
    let hi8 : Fin 4 × Bool → R3 := fun kb =>
      BraidClosure.mkR3 (rimHi2D kb.1).1 (rimHi2D kb.1).2 (if kb.2 then 1 else 0)
    have hNodup8 : L8.Nodup := by decide
    have hLt8 : ∀ kb ∈ L8, ∀ i : Fin 3, lo8 kb i < hi8 kb i := by
      rintro ⟨k, b⟩ _ i
      fin_cases k <;> cases b <;> fin_cases i <;>
        simp only [hFin0, hFin1, hFin2, lo8, hi8, rimLo2D, rimHi2D, hMk0, hMk1, hMk2, ↓reduceIte, Bool.false_eq_true] <;> linarith
    have hDisj8 : ∀ a ∈ L8, ∀ b ∈ L8, a ≠ b →
        Disjoint (openBox3 (lo8 a) (hi8 a)) (openBox3 (lo8 b) (hi8 b)) := by
      rintro ⟨k₁, b₁⟩ _ ⟨k₂, b₂⟩ _ hne
      rw [Set.disjoint_left]; intro v hv₁ hv₂
      by_cases hb : b₁ = b₂
      · subst hb
        have hk : k₁ ≠ k₂ := fun hk => hne (Prod.ext hk rfl)
        have h10 := hv₁ 0; have h11 := hv₁ 1; have h20 := hv₂ 0; have h21 := hv₂ 1
        fin_cases k₁ <;> fin_cases k₂ <;>
          (try exact absurd rfl hk) <;>
          simp only [lo8, hi8, rimLo2D, rimHi2D, hMk0, hMk1] at h10 h11 h20 h21 <;> linarith
      · have h12 := hv₁ 2; have h22 := hv₂ 2
        cases b₁ <;> cases b₂ <;> (try exact absurd rfl hb) <;>
          simp only [lo8, hi8, hMk2, ↓reduceIte, Bool.false_eq_true] at h12 h22 <;> linarith
    have hPA8_each : ∀ kb ∈ L8, IsPiecewiseAffineMapOn (closedBox3 (lo8 kb) (hi8 kb)) (f_m m) := by
      rintro ⟨k, b⟩ hkb
      let slp : ℝ := if b then y_m_hi m - y_m_0 m else y_m_0 m - y_m_lo m
      have hslp_pos : 0 < slp := by cases b <;> simp [slp] <;> linarith
      let s_vec : R3 := BraidClosure.mkR3 1 1 slp
      let c_vec : R3 := BraidClosure.mkR3 0 0 (y_m_0 m)
      have hs_pos : ∀ i : Fin 3, 0 < s_vec i := by
        intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, s_vec, hMk0, hMk1, hMk2] <;> [norm_num; norm_num; exact hslp_pos]
      refine hDiagBoxPA (lo8 (k, b)) (hi8 (k, b)) s_vec c_vec (twoHandleRimCollar η 2) h (f_m m)
        (hLt8 (k, b) hkb) hs_pos ?_ hPA_h ?_
      · rintro _ ⟨v, hv, rfl⟩
        have hv0 := hv 0; have hv1 := hv 1; have hv2 := hv 2
        have hrim2D : 1 - η ≤ max (|v 0|) (|v 1|) ∧ max (|v 0|) (|v 1|) ≤ 1 := by
          fin_cases k <;> simp only [lo8, hi8, rimLo2D, rimHi2D, hMk0, hMk1] at hv0 hv1
          · exact ⟨le_trans hv0.1 (le_trans (le_abs_self _) (le_max_left _ _)),
              max_le (abs_le.mpr ⟨by linarith, hv0.2⟩) (abs_le.mpr hv1)⟩
          · exact ⟨le_trans (by linarith) (le_trans (neg_le_abs _) (le_max_left _ _)),
              max_le (abs_le.mpr ⟨hv0.1, by linarith⟩) (abs_le.mpr hv1)⟩
          · exact ⟨le_trans hv1.1 (le_trans (le_abs_self _) (le_max_right _ _)),
              max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, hv1.2⟩)⟩
          · exact ⟨le_trans (by linarith) (le_trans (neg_le_abs _) (le_max_right _ _)),
              max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨hv1.1, by linarith⟩)⟩
        have hd0 : (diagAffFwd s_vec c_vec v) 0 = v 0 := by simp only [hDiag_apply, s_vec, c_vec, hMk0]; ring
        have hd1 : (diagAffFwd s_vec c_vec v) 1 = v 1 := by simp only [hDiag_apply, s_vec, c_vec, hMk1]; ring
        have hd2 : (diagAffFwd s_vec c_vec v) 2 = tauTilde m (v 2) := by
          change slp * v 2 + y_m_0 m = tauTilde m (v 2)
          cases b
          · simp only [lo8, hi8, hMk2, Bool.false_eq_true, ↓reduceIte] at hv2
            exact (hAff_n (v 2) hv2).symm
          · simp only [lo8, hi8, hMk2, ↓reduceIte] at hv2
            exact (hAff_p (v 2) hv2).symm
        have hv2_Icc : v 2 ∈ Set.Icc (-1 : ℝ) 1 := by
          cases b <;> simp only [lo8, hi8, hMk2, Bool.false_eq_true, ↓reduceIte] at hv2 <;> exact ⟨by linarith, by linarith⟩
        have hd2_le2 : |(diagAffFwd s_vec c_vec v) 2| ≤ 2 := by
          rw [hd2, hMid_tt (v 2) hv2_Icc]
          exact le_of_lt (hTau1_abs_lt2 _)
        exact ⟨by rw [hd0, hd1]; exact hrim2D.1, by rw [hd0, hd1]; exact hrim2D.2, hd2_le2⟩
      · intro v hv
        dsimp [f_m, Function.comp]
        congr 1
        ext i
        fin_cases i <;> simp only [hFin0, hFin1, hFin2, hDiag_apply, s_vec, c_vec, hMk0, hMk1, hMk2]
        · ring
        · ring
        · have hv2 := hv 2
          cases b
          · simp only [lo8, hi8, hMk2, Bool.false_eq_true, ↓reduceIte, slp] at hv2 ⊢; exact hAff_n (v 2) hv2
          · simp only [lo8, hi8, hMk2, ↓reduceIte, slp] at hv2 ⊢; exact hAff_p (v 2) hv2
    have hPA_union := hBoxListPA L8 lo8 hi8 (f_m m) hNodup8 hLt8 hDisj8 hPA8_each
    have hSetEq8 : {v : R3 | ∃ kb ∈ L8, v ∈ closedBox3 (lo8 kb) (hi8 kb)} = twoHandleRimCollar η 1 := by
      ext v
      simp only [Set.mem_setOf_eq, L8, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map, List.mem_cons, List.not_mem_nil, or_false, twoHandleRimCollar]
      constructor
      · rintro ⟨⟨k, b⟩, ⟨k', b', hb', hkb_eq⟩, hv⟩
        cases hkb_eq
        have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
        have hv2_le1 : |v 2| ≤ 1 := by
          cases b <;> simp only [lo8, hi8, hMk2, Bool.false_eq_true, ↓reduceIte] at h2 <;>
            exact abs_le.mpr ⟨by linarith, by linarith⟩
        fin_cases k <;> simp only [lo8, hi8, rimLo2D, rimHi2D, hMk0, hMk1] at h0 h1 <;>
          dsimp only [c₀] at h0 h1
        · exact ⟨le_trans h0.1 (le_trans (le_abs_self _) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨by linarith, h0.2⟩) (abs_le.mpr h1), hv2_le1⟩
        · exact ⟨le_trans (by linarith) (le_trans (neg_le_abs _) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨h0.1, by linarith⟩) (abs_le.mpr h1), hv2_le1⟩
        · exact ⟨le_trans h1.1 (le_trans (le_abs_self _) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, h1.2⟩), hv2_le1⟩
        · exact ⟨le_trans (by linarith) (le_trans (neg_le_abs _) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h1.1, by linarith⟩), hv2_le1⟩
      · rintro ⟨hM_lo, hM_hi, hv2⟩
        have hv0_abs : |v 0| ≤ 1 := le_trans (le_max_left _ _) hM_hi
        have hv1_abs : |v 1| ≤ 1 := le_trans (le_max_right _ _) hM_hi
        rcases abs_le.mp hv0_abs with ⟨hv0_lo, hv0_hi⟩
        rcases abs_le.mp hv1_abs with ⟨hv1_lo, hv1_hi⟩
        rcases abs_le.mp hv2 with ⟨hv2_lo, hv2_hi⟩
        obtain ⟨b_sel, hb_mem, hv2_box⟩ : ∃ b_sel : Bool,
            (b_sel = false ∨ b_sel = true) ∧
            ((if b_sel then 0 else -1) ≤ v 2 ∧ v 2 ≤ (if b_sel then 1 else 0)) := by
          by_cases h02 : 0 ≤ v 2
          · exact ⟨true, Or.inr rfl, h02, hv2_hi⟩
          · exact ⟨false, Or.inl rfl, hv2_lo, le_of_not_ge h02⟩
        by_cases hE : c₀ ≤ v 0
        · refine ⟨(⟨0, by decide⟩, b_sel), ⟨⟨0, by decide⟩, b_sel, hb_mem, rfl⟩, fun i => ?_⟩
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo8, hi8, rimLo2D, rimHi2D, hMk0, hMk1, hMk2]
          · exact ⟨hE, hv0_hi⟩
          · exact ⟨hv1_lo, hv1_hi⟩
          · exact hv2_box
        · by_cases hW : v 0 ≤ -c₀
          · refine ⟨(⟨1, by decide⟩, b_sel), ⟨⟨1, by decide⟩, b_sel, hb_mem, rfl⟩, fun i => ?_⟩
            fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo8, hi8, rimLo2D, rimHi2D, hMk0, hMk1, hMk2]
            · exact ⟨hv0_lo, hW⟩
            · exact ⟨hv1_lo, hv1_hi⟩
            · exact hv2_box
          · have hv1_big : c₀ ≤ |v 1| := by
              rcases le_max_iff.mp hM_lo with h0 | h1
              · exfalso; have : |v 0| < c₀ := abs_lt.mpr ⟨by linarith, by linarith⟩; linarith
              · exact h1
            rcases le_abs.mp hv1_big with hN | hS
            · refine ⟨(⟨2, by decide⟩, b_sel), ⟨⟨2, by decide⟩, b_sel, hb_mem, rfl⟩, fun i => ?_⟩
              fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo8, hi8, rimLo2D, rimHi2D, hMk0, hMk1, hMk2]
              · exact ⟨by linarith, by linarith⟩
              · exact ⟨hN, hv1_hi⟩
              · exact hv2_box
            · refine ⟨(⟨3, by decide⟩, b_sel), ⟨⟨3, by decide⟩, b_sel, hb_mem, rfl⟩, fun i => ?_⟩
              fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo8, hi8, rimLo2D, rimHi2D, hMk0, hMk1, hMk2]
              · exact ⟨by linarith, by linarith⟩
              · exact ⟨hv1_lo, by linarith⟩
              · exact hv2_box
    rwa [hSetEq8] at hPA_union

  let hDehn_ex : ∀ m : ℤ, ∃ Φ : R3 → R3,
      IsPiecewiseAffineMapOn (twoHandleBox c_mid (1 / 4)) Φ ∧
      Set.InjOn Φ (twoHandleBox c_mid (1 / 4)) ∧
      IsOpen (Φ '' twoHandleOpen c_mid (1 / 4)) ∧
      (∀ u ∈ twoHandleBox c_mid (1 / 4), c_in ≤ max (|u 0|) (|u 1|) → Φ u = f_m m u) ∧
      (∀ u ∈ twoHandleBox c_in (1 / 4), max (|u 0|) (|u 1|) < c_in →
        f_m_inv m (Φ u) ∈ twoHandleOpen c_in (3 / 4)) := fun m =>
    slab_collar_pl_dehn_disk η hη (f_m m) (f_m_inv m)
      (hf_m_props m).1 (hf_m_props m).2.1 (hf_m_props m).2.2.1 (hf_m_props m).2.2.2.1
      (hf_m_props m).2.2.2.2
  let Φ_loc : ℤ → R3 → R3 := fun m => Classical.choose (hDehn_ex m)
  have hΦ_loc_spec : ∀ m : ℤ,
      IsPiecewiseAffineMapOn (twoHandleBox c_mid (1 / 4)) (Φ_loc m) ∧
      Set.InjOn (Φ_loc m) (twoHandleBox c_mid (1 / 4)) ∧
      IsOpen (Φ_loc m '' twoHandleOpen c_mid (1 / 4)) ∧
      (∀ u ∈ twoHandleBox c_mid (1 / 4), c_in ≤ max (|u 0|) (|u 1|) → Φ_loc m u = f_m m u) ∧
      (∀ u ∈ twoHandleBox c_in (1 / 4), max (|u 0|) (|u 1|) < c_in →
        f_m_inv m (Φ_loc m u) ∈ twoHandleOpen c_in (3 / 4)) :=
    fun m => Classical.choose_spec (hDehn_ex m)

  let shiftDown : ℤ → R3 → R3 := fun m u =>
    BraidClosure.mkR3 (u 0) (u 1) (u 2 - 4 * (m : ℝ))
  let shiftUp : ℤ → R3 → R3 := fun m v =>
    BraidClosure.mkR3 (v 0) (v 1) (v 2 + 4 * (m : ℝ))
  let Φ_m_raw : ℤ → R3 → R3 := fun m u => Φ_loc m (shiftDown m u)
  let B_dehn : ℤ → Set R3 := fun m =>
    closedBox3 (BraidClosure.mkR3 (-c_mid) (-c_mid) (4 * (m : ℝ) - 1 / 4))
               (BraidClosure.mkR3 c_mid c_mid (4 * (m : ℝ) + 1 / 4))
  let O_dehn : ℤ → Set R3 := fun m =>
    openBox3 (BraidClosure.mkR3 (-c_mid) (-c_mid) (4 * (m : ℝ) - 1 / 4))
             (BraidClosure.mkR3 c_mid c_mid (4 * (m : ℝ) + 1 / 4))

  have hΦ_m_props_raw : ∀ m : ℤ,
      IsPiecewiseAffineMapOn (B_dehn m) (Φ_m_raw m) ∧
      Set.InjOn (Φ_m_raw m) (B_dehn m) ∧
      (∀ U : Set R3, IsOpen U → U ⊆ O_dehn m → IsOpen (Φ_m_raw m '' U)) ∧
      (∀ u ∈ B_dehn m, c_in ≤ max (|u 0|) (|u 1|) → Φ_m_raw m u = h_tilde u) ∧
      (∀ u ∈ B_dehn m, max (|u 0|) (|u 1|) < c_in →
        Φ_m_raw m u ∈ U_slab2 ∧
        max (|(h_tilde_inv (Φ_m_raw m u)) 0|) (|(h_tilde_inv (Φ_m_raw m u)) 1|) < c_in ∧
        |(h_tilde_inv (Φ_m_raw m u)) 2 - 4 * (m : ℝ)| < 3 / 4) := by
    intro m
    obtain ⟨hPA_loc, hInj_loc, hOpen_loc, hCol_loc, hCore_loc⟩ := hΦ_loc_spec m
    have hMapB : ∀ u ∈ B_dehn m, shiftDown m u ∈ twoHandleBox c_mid (1 / 4) := by
      intro u hu
      have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
      simp only [B_dehn, hMk0, hMk1, hMk2] at h0 h1 h2
      change |(shiftDown m u) 0| ≤ c_mid ∧ |(shiftDown m u) 1| ≤ c_mid ∧ |(shiftDown m u) 2| ≤ 1 / 4
      simp only [shiftDown, hMk0, hMk1, hMk2]
      exact ⟨abs_le.mpr h0, abs_le.mpr h1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hPA_m : IsPiecewiseAffineMapOn (B_dehn m) (Φ_m_raw m) := by
      let s1 : R3 := BraidClosure.mkR3 1 1 1
      let c_sh : R3 := BraidClosure.mkR3 0 0 (-4 * (m : ℝ))
      refine hDiagBoxPA _ _ s1 c_sh (twoHandleBox c_mid (1 / 4)) (Φ_loc m) (Φ_m_raw m)
        (by intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, hMk0, hMk1, hMk2] <;> linarith)
        (by intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, s1, hMk0, hMk1, hMk2] <;> norm_num)
        ?_ hPA_loc ?_
      · rintro _ ⟨u, hu, rfl⟩
        have heq : diagAffFwd s1 c_sh u = shiftDown m u := by
          ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, hDiag_apply, s1, c_sh, shiftDown, hMk0, hMk1, hMk2] <;> ring
        rw [heq]; exact hMapB u hu
      · intro u _
        dsimp [Φ_m_raw, Function.comp]
        congr 1; ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, hDiag_apply, s1, c_sh, shiftDown, hMk0, hMk1, hMk2] <;> ring
    have hInj_m : Set.InjOn (Φ_m_raw m) (B_dehn m) := by
      intro u₁ hu₁ u₂ hu₂ hEq
      have hsh := hInj_loc (hMapB u₁ hu₁) (hMapB u₂ hu₂) hEq
      have h0 : u₁ 0 = u₂ 0 := by simpa only [shiftDown, hMk0] using congrArg (fun x : R3 => x 0) hsh
      have h1 : u₁ 1 = u₂ 1 := by simpa only [shiftDown, hMk1] using congrArg (fun x : R3 => x 1) hsh
      have h2' : u₁ 2 - 4 * (m : ℝ) = u₂ 2 - 4 * (m : ℝ) := by
        simpa only [shiftDown, hMk2] using congrArg (fun x : R3 => x 2) hsh
      ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
      · exact h0
      · exact h1
      · linarith
    have hImgO_eq : Φ_m_raw m '' O_dehn m = Φ_loc m '' twoHandleOpen c_mid (1 / 4) := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
        simp only [O_dehn, hMk0, hMk1, hMk2] at h0 h1 h2
        exact ⟨shiftDown m u, ⟨abs_lt.mpr h0, abs_lt.mpr h1,
          by simp only [shiftDown, hMk2]; exact abs_lt.mpr ⟨by linarith, by linarith⟩⟩, rfl⟩
      · rintro ⟨v, ⟨hv0, hv1, hv2⟩, rfl⟩
        refine ⟨shiftUp m v, ?_, ?_⟩
        · intro i
          rcases abs_lt.mp hv0 with ⟨h0a, h0b⟩
          rcases abs_lt.mp hv1 with ⟨h1a, h1b⟩
          rcases abs_lt.mp hv2 with ⟨h2a, h2b⟩
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, O_dehn, shiftUp, hMk0, hMk1, hMk2] <;>
            exact ⟨by linarith, by linarith⟩
        · dsimp [Φ_m_raw]
          congr 1; ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, shiftDown, shiftUp, hMk0, hMk1, hMk2] <;> ring
    have hOpen_sub : ∀ U : Set R3, IsOpen U → U ⊆ O_dehn m → IsOpen (Φ_m_raw m '' U) := by
      intro U hOU hUO
      have hO_sub_B : O_dehn m ⊆ B_dehn m := fun u hu i => ⟨le_of_lt (hu i).1, le_of_lt (hu i).2⟩
      exact (hCompactBij (B_dehn m) (hCompactBox _ _) (Φ_m_raw m) hPA_m.1 hInj_m).2.2
        (O_dehn m) hO_sub_B (hImgO_eq.symm ▸ hOpen_loc) U hOU hUO
    have hCol_m : ∀ u ∈ B_dehn m, c_in ≤ max (|u 0|) (|u 1|) → Φ_m_raw m u = h_tilde u := by
      intro u hu hmax
      dsimp [Φ_m_raw]
      have hmax' : c_in ≤ max (|(shiftDown m u) 0|) (|(shiftDown m u) 1|) := hmax
      rw [hCol_loc (shiftDown m u) (hMapB u hu) hmax']
      dsimp [f_m, h_tilde, psiVert]
      congr 1
      have hu2 := hu 2; simp only [B_dehn, hMk2] at hu2
      have hIcc : (shiftDown m u) 2 ∈ Set.Icc (-1 : ℝ) 1 := by
        simp only [shiftDown, hMk2]; exact ⟨by linarith, by linarith⟩
      rw [(hTauTilde_props m).2.2.2.2.2.2.1 _ hIcc]
      ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, shiftDown, hMk0, hMk1, hMk2] <;> ring
    have hCore_m : ∀ u ∈ B_dehn m, max (|u 0|) (|u 1|) < c_in →
        Φ_m_raw m u ∈ U_slab2 ∧
        max (|(h_tilde_inv (Φ_m_raw m u)) 0|) (|(h_tilde_inv (Φ_m_raw m u)) 1|) < c_in ∧
        |(h_tilde_inv (Φ_m_raw m u)) 2 - 4 * (m : ℝ)| < 3 / 4 := by
      intro u hu hmax
      have hu_in : shiftDown m u ∈ twoHandleBox c_in (1 / 4) := by
        have h2 := hu 2; simp only [B_dehn, hMk2] at h2
        exact ⟨le_trans (le_max_left _ _) (le_of_lt hmax),
               le_trans (le_max_right _ _) (le_of_lt hmax),
               by simp only [shiftDown, hMk2, abs_le]; exact ⟨by linarith, by linarith⟩⟩
      let v : R3 := f_m_inv m (Φ_m_raw m u)
      have hv_open : v ∈ twoHandleOpen c_in (3 / 4) := hCore_loc (shiftDown m u) hu_in hmax
      have hv_eq : Φ_m_raw m u = f_m m v := ((hf_m_props m).2.2.2.1 (Φ_m_raw m u)).symm
      have hv2_Icc : v 2 ∈ Set.Icc (-1 : ℝ) 1 := by
        rcases abs_lt.mp hv_open.2.2 with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      have hfm_ht : f_m m v = h_tilde (shiftUp m v) := by
        dsimp [f_m, h_tilde, psiVert]
        congr 1; ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, shiftUp, hMk0, hMk1, hMk2]
        rw [(hTauTilde_props m).2.2.2.2.2.2.1 (v 2) hv2_Icc]; ring
      rw [hv_eq, hfm_ht]
      refine ⟨hMem_htilde (shiftUp m v), ?_, ?_⟩
      · rw [hLeft_htilde]
        exact max_lt hv_open.1 hv_open.2.1
      · rw [hLeft_htilde]
        simp only [shiftUp, hMk2, add_sub_cancel_right]
        exact hv_open.2.2
    exact ⟨hPA_m, hInj_m, hOpen_sub, hCol_m, hCore_m⟩

  obtain ⟨Φ_m, hΦ_m_props⟩ : ∃ Φ_m : ℤ → R3 → R3, ∀ m : ℤ,
      IsPiecewiseAffineMapOn (B_dehn m) (Φ_m m) ∧
      Set.InjOn (Φ_m m) (B_dehn m) ∧
      (∀ U : Set R3, IsOpen U → U ⊆ O_dehn m → IsOpen (Φ_m m '' U)) ∧
      (∀ u ∈ B_dehn m, c_in ≤ max (|u 0|) (|u 1|) → Φ_m m u = h_tilde u) ∧
      (∀ u ∈ B_dehn m, max (|u 0|) (|u 1|) < c_in →
        Φ_m m u ∈ U_slab2 ∧
        max (|(h_tilde_inv (Φ_m m u)) 0|) (|(h_tilde_inv (Φ_m m u)) 1|) < c_in ∧
        |(h_tilde_inv (Φ_m m u)) 2 - 4 * (m : ℝ)| < 3 / 4) :=
    ⟨Φ_m_raw, hΦ_m_props_raw⟩
  clear hΦ_m_props_raw Φ_m_raw shiftUp shiftDown hΦ_loc_spec Φ_loc hDehn_ex
    hf_m_props f_m_inv f_m hTauTilde_props tauTildeInv tauTilde y_m_hi y_m_0 y_m_lo

  have hΦ_m_in_cyl : ∀ m : ℤ, ∀ u ∈ B_dehn m, max (|u 0|) (|u 1|) < c_η →
      Φ_m m u ∈ U_slab2 ∧
      max (|(h_tilde_inv (Φ_m m u)) 0|) (|(h_tilde_inv (Φ_m m u)) 1|) < c_η ∧
      |(h_tilde_inv (Φ_m m u)) 2 - 4 * (m : ℝ)| < 3 / 4 := by
    intro m u hu hmax
    by_cases hlt_in : max (|u 0|) (|u 1|) < c_in
    · obtain ⟨hU, h1, h2⟩ := (hΦ_m_props m).2.2.2.2 u hu hlt_in
      exact ⟨hU, lt_trans h1 hc_in_lt_η, h2⟩
    · rw [(hΦ_m_props m).2.2.2.1 u hu (not_lt.mp hlt_in)]
      refine ⟨hMem_htilde u, ?_, ?_⟩
      · rwa [hLeft_htilde]
      · rw [hLeft_htilde]
        have hu2 := hu 2; simp only [B_dehn, hMk2] at hu2
        exact abs_lt.mpr ⟨by linarith, by linarith⟩

  
  
  
  let kappa : ℝ → ℝ := fun t =>
    if t < -(15 / 16 : ℝ) then -c_in + η * (t + 15 / 16)
    else if (15 / 16 : ℝ) < t then c_in + η * (t - 15 / 16)
    else (16 * c_in / 15) * t
  let kappaInv : ℝ → ℝ := fun y =>
    if y < -c_in then -(15 / 16 : ℝ) + (y + c_in) / η
    else if c_in < y then (15 / 16 : ℝ) + (y - c_in) / η
    else (15 / (16 * c_in)) * y

  have hKappa_props :
      Continuous kappa ∧ Continuous kappaInv ∧
      (∀ t : ℝ, kappaInv (kappa t) = t) ∧
      (∀ y : ℝ, kappa (kappaInv y) = y) ∧
      StrictMono kappa ∧
      (∀ t : ℝ, kappa (-t) = -kappa t) ∧
      kappa 0 = 0 ∧ kappa (15 / 16) = c_in ∧ kappa 1 = c_η ∧ kappa (9 / 8) = c_mid ∧
      (∀ r : ℝ, 0 ≤ r → ∀ t : ℝ,
        (|kappa t| ≤ kappa r ↔ |t| ≤ r) ∧
        (|kappa t| < kappa r ↔ |t| < r) ∧
        (|kappa t| = kappa r ↔ |t| = r)) := by
    have hη_ne : η ≠ 0 := ne_of_gt hη_pos
    have hcin_ne : c_in ≠ 0 := ne_of_gt hc_in_pos
    have h16cin_pos : 0 < 16 * c_in := by linarith
    have h16cin_ne : 16 * c_in ≠ 0 := ne_of_gt h16cin_pos
    have hK_lo : ∀ t ≤ -(15 / 16 : ℝ), kappa t = -c_in + η * (t + 15 / 16) := by
      intro t ht
      rcases lt_or_eq_of_le ht with hlt | rfl
      · simp [kappa, hlt]
      · have hn1 : ¬ (-(15 / 16 : ℝ) < -(15 / 16 : ℝ)) := lt_irrefl _
        have hn2 : ¬ ((15 / 16 : ℝ) < -(15 / 16 : ℝ)) := by norm_num
        simp only [kappa, hn1, hn2, ↓reduceIte]; ring
    have hK_mid : ∀ t ∈ Set.Icc (-(15 / 16 : ℝ)) (15 / 16), kappa t = (16 * c_in / 15) * t := by
      intro t ht
      have hn1 : ¬ (t < -(15 / 16 : ℝ)) := not_lt.mpr ht.1
      have hn2 : ¬ ((15 / 16 : ℝ) < t) := not_lt.mpr ht.2
      simp [kappa, hn1, hn2]
    have hK_hi : ∀ t : ℝ, 15 / 16 ≤ t → kappa t = c_in + η * (t - 15 / 16) := by
      intro t ht
      rcases lt_or_eq_of_le ht with hlt | rfl
      · have hn1 : ¬ (t < -(15 / 16 : ℝ)) := by linarith
        simp [kappa, hn1, hlt]
      · rw [hK_mid (15 / 16) ⟨by norm_num, le_rfl⟩]; ring
    have hCk : Continuous kappa := by
      rw [← continuousOn_univ]
      have hU : (Set.univ : Set ℝ) =
          Set.Iic (-(15 / 16 : ℝ)) ∪ (Set.Icc (-(15 / 16 : ℝ)) (15 / 16) ∪ Set.Ici (15 / 16)) := by
        ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, true_iff]
        rcases le_total t (-(15 / 16 : ℝ)) with h1 | h1
        · exact Or.inl h1
        · rcases le_total t (15 / 16) with h2 | h2
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr h2)
      rw [hU]
      refine ContinuousOn.union_of_isClosed
        ((continuous_const.add (continuous_const.mul (continuous_id.add continuous_const))).continuousOn.congr hK_lo)
        (ContinuousOn.union_of_isClosed
          ((continuous_const.mul continuous_id).continuousOn.congr hK_mid)
          ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.congr hK_hi)
          isClosed_Icc isClosed_Ici)
        isClosed_Iic (isClosed_Icc.union isClosed_Ici)
    have hCki : Continuous kappaInv := by
      rw [← continuousOn_univ]
      have hU : (Set.univ : Set ℝ) =
          Set.Iic (-c_in) ∪ (Set.Icc (-c_in) c_in ∪ Set.Ici c_in) := by
        ext y; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, true_iff]
        rcases le_total y (-c_in) with h1 | h1
        · exact Or.inl h1
        · rcases le_total y c_in with h2 | h2
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr h2)
      rw [hU]
      refine ContinuousOn.union_of_isClosed ?_
        (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici)
        isClosed_Iic (isClosed_Icc.union isClosed_Ici)
      · have hC1 : Continuous (fun y : ℝ => -(15 / 16 : ℝ) + (y + c_in) / η) :=
          continuous_const.add ((continuous_id.add continuous_const).div_const _)
        refine hC1.continuousOn.congr (fun y hy => ?_)
        rcases lt_or_eq_of_le (Set.mem_Iic.mp hy) with hlt | rfl
        · simp [kappaInv, hlt]
        · have hn1 : ¬ (-c_in < -c_in) := lt_irrefl _
          have hn2 : ¬ (c_in < -c_in) := by linarith
          simp only [kappaInv, hn1, hn2, ↓reduceIte]; field_simp [hcin_ne, hη_ne]; ring
      · have hC2 : Continuous (fun y : ℝ => (15 / (16 * c_in)) * y) :=
          continuous_const.mul continuous_id
        refine hC2.continuousOn.congr (fun y hy => ?_)
        have hn1 : ¬ (y < -c_in) := not_lt.mpr hy.1
        have hn2 : ¬ (c_in < y) := not_lt.mpr hy.2
        simp [kappaInv, hn1, hn2]
      · have hC3 : Continuous (fun y : ℝ => (15 / 16 : ℝ) + (y - c_in) / η) :=
          continuous_const.add ((continuous_id.sub continuous_const).div_const _)
        refine hC3.continuousOn.congr (fun y hy => ?_)
        rcases lt_or_eq_of_le (Set.mem_Ici.mp hy) with hlt | rfl
        · have hn1 : ¬ (y < -c_in) := by linarith
          simp [kappaInv, hn1, hlt]
        · have hn1 : ¬ (c_in < -c_in) := by linarith
          have hn2 : ¬ (c_in < c_in) := lt_irrefl _
          simp only [kappaInv, hn1, hn2, ↓reduceIte]; field_simp [hcin_ne, hη_ne]; ring
    have hL : ∀ t : ℝ, kappaInv (kappa t) = t := by
      intro t
      by_cases ht1 : t < -(15 / 16 : ℝ)
      · have hy : kappa t = -c_in + η * (t + 15 / 16) := by simp [kappa, ht1]
        have hylt : kappa t < -c_in := by rw [hy]; nlinarith
        simp only [kappaInv, hylt, ↓reduceIte]; rw [hy]; field_simp [hη_ne]; ring
      · by_cases ht2 : (15 / 16 : ℝ) < t
        · have hy : kappa t = c_in + η * (t - 15 / 16) := by simp [kappa, ht1, ht2]
          have hygt : c_in < kappa t := by rw [hy]; nlinarith
          have hyn1 : ¬ (kappa t < -c_in) := by linarith
          simp only [kappaInv, hyn1, hygt, ↓reduceIte]; rw [hy]; field_simp [hη_ne]; ring
        · have hy : kappa t = (16 * c_in / 15) * t := by simp [kappa, ht1, ht2]
          have hyn1 : ¬ (kappa t < -c_in) := by rw [hy]; push_neg; nlinarith [not_lt.mp ht1]
          have hyn2 : ¬ (c_in < kappa t) := by rw [hy]; push_neg; nlinarith [not_lt.mp ht2]
          simp only [kappaInv, hyn1, hyn2, ↓reduceIte]; rw [hy]; field_simp [hcin_ne]
    have hR : ∀ y : ℝ, kappa (kappaInv y) = y := by
      intro y
      by_cases hy1 : y < -c_in
      · have ht : kappaInv y = -(15 / 16 : ℝ) + (y + c_in) / η := by simp [kappaInv, hy1]
        have htlt : kappaInv y < -(15 / 16 : ℝ) := by
          rw [ht]; linarith [div_neg_of_neg_of_pos (by linarith : y + c_in < 0) hη_pos]
        simp only [kappa, htlt, ↓reduceIte]; rw [ht]; field_simp [hη_ne]; ring
      · by_cases hy2 : c_in < y
        · have ht : kappaInv y = (15 / 16 : ℝ) + (y - c_in) / η := by simp [kappaInv, hy1, hy2]
          have htgt : (15 / 16 : ℝ) < kappaInv y := by
            rw [ht]; linarith [div_pos (by linarith : 0 < y - c_in) hη_pos]
          have htn1 : ¬ (kappaInv y < -(15 / 16 : ℝ)) := by linarith
          simp only [kappa, htn1, htgt, ↓reduceIte]; rw [ht]; field_simp [hη_ne]; ring
        · have ht : kappaInv y = (15 / (16 * c_in)) * y := by simp [kappaInv, hy1, hy2]
          have ht_Icc : kappaInv y ∈ Set.Icc (-(15 / 16 : ℝ)) (15 / 16) := by
            rw [ht]
            have hpos_f : 0 < 15 / (16 * c_in) := div_pos (by norm_num) h16cin_pos
            constructor
            · calc -(15 / 16 : ℝ) = (15 / (16 * c_in)) * (-c_in) := by field_simp [hcin_ne]
                _ ≤ (15 / (16 * c_in)) * y := mul_le_mul_of_nonneg_left (not_lt.mp hy1) (le_of_lt hpos_f)
            · calc (15 / (16 * c_in)) * y ≤ (15 / (16 * c_in)) * c_in :=
                  mul_le_mul_of_nonneg_left (not_lt.mp hy2) (le_of_lt hpos_f)
                _ = 15 / 16 := by field_simp [hcin_ne]
          rw [hK_mid _ ht_Icc, ht]; field_simp [hcin_ne]
    have hMono : StrictMono kappa := by
      have hLoLt : ∀ a b : ℝ, a < b → b ≤ -(15 / 16 : ℝ) → kappa a < kappa b := by
        intro a b hab hb; rw [hK_lo a (by linarith), hK_lo b hb]; nlinarith
      have hMidLt : ∀ a b : ℝ, a < b → -(15 / 16 : ℝ) ≤ a → b ≤ 15 / 16 → kappa a < kappa b := by
        intro a b hab ha hb; rw [hK_mid a ⟨ha, by linarith⟩, hK_mid b ⟨by linarith, hb⟩]; nlinarith
      have hHiLt : ∀ a b : ℝ, a < b → (15 / 16 : ℝ) ≤ a → kappa a < kappa b := by
        intro a b hab ha; rw [hK_hi a ha, hK_hi b (by linarith)]; nlinarith
      intro a b hab
      by_cases hb1 : b ≤ -(15 / 16 : ℝ)
      · exact hLoLt a b hab hb1
      · push_neg at hb1
        by_cases ha1 : a < -(15 / 16 : ℝ)
        · have h1 : kappa a < kappa (-(15 / 16 : ℝ)) := hLoLt a (-(15 / 16 : ℝ)) ha1 le_rfl
          by_cases hb2 : b ≤ 15 / 16
          · exact lt_trans h1 (hMidLt (-(15 / 16 : ℝ)) b hb1 le_rfl hb2)
          · push_neg at hb2
            exact lt_trans h1 (lt_trans (hMidLt (-(15 / 16 : ℝ)) (15 / 16) (by norm_num) le_rfl le_rfl)
              (hHiLt (15 / 16) b hb2 le_rfl))
        · push_neg at ha1
          by_cases hb2 : b ≤ 15 / 16
          · exact hMidLt a b hab ha1 hb2
          · push_neg at hb2
            by_cases ha2 : a < 15 / 16
            · exact lt_trans (hMidLt a (15 / 16) ha2 ha1 le_rfl) (hHiLt (15 / 16) b hb2 le_rfl)
            · exact hHiLt a b hab (not_lt.mp ha2)
    have hOdd : ∀ t : ℝ, kappa (-t) = -kappa t := by
      intro t
      by_cases ht1 : t < -(15 / 16 : ℝ)
      · have hgt : (15 / 16 : ℝ) < -t := by linarith
        have hn : ¬ (-t < -(15 / 16 : ℝ)) := by linarith
        simp only [kappa, ht1, hn, hgt, ↓reduceIte]; ring
      · by_cases ht2 : (15 / 16 : ℝ) < t
        · have hlt : -t < -(15 / 16 : ℝ) := by linarith
          simp only [kappa, ht1, ht2, hlt, ↓reduceIte]; ring
        · have hn1 : ¬ (-t < -(15 / 16 : ℝ)) := by linarith [not_lt.mp ht2]
          have hn2 : ¬ ((15 / 16 : ℝ) < -t) := by linarith [not_lt.mp ht1]
          simp only [kappa, ht1, ht2, hn1, hn2, ↓reduceIte]; ring
    have hk0 : kappa 0 = 0 := by rw [hK_mid 0 ⟨by norm_num, by norm_num⟩]; ring
    have hk15 : kappa (15 / 16) = c_in := by rw [hK_hi (15 / 16) le_rfl]; ring
    have hk1 : kappa 1 = c_η := by rw [hK_hi 1 (by norm_num)]; dsimp [c_in, c_η]; ring
    have hk98 : kappa (9 / 8) = c_mid := by rw [hK_hi (9 / 8) (by norm_num)]; dsimp [c_in, c_mid]; ring
    have hAbs_eq : ∀ t : ℝ, |kappa t| = kappa |t| := by
      intro t
      rcases le_or_gt 0 t with h0 | hneg
      · have hk_nonneg : 0 ≤ kappa t := by rw [← hk0]; exact hMono.monotone h0
        rw [abs_of_nonneg h0, abs_of_nonneg hk_nonneg]
      · have hpos : 0 ≤ -t := by linarith
        have hk_neg : kappa t < 0 := by rw [← hk0]; exact hMono hneg
        rw [abs_of_neg hneg, abs_of_neg hk_neg, hOdd]
    refine ⟨hCk, hCki, hL, hR, hMono, hOdd, hk0, hk15, hk1, hk98, ?_⟩
    intro r _ t
    rw [hAbs_eq]
    exact ⟨hMono.le_iff_le, hMono.lt_iff_lt, hMono.injective.eq_iff⟩

  obtain ⟨hCk, hCki, hLk, hRk, hMono_k, hOdd_k, hk0, hk15, hk1, hk98, hAbs_k⟩ := hKappa_props
  have hAbs_kappa : ∀ t : ℝ, |kappa t| = kappa |t| := by
    intro t
    rcases le_or_gt 0 t with h0 | hneg
    · rw [abs_of_nonneg h0, abs_of_nonneg (by rw [← hk0]; exact hMono_k.monotone h0)]
    · rw [abs_of_neg hneg, abs_of_neg (by rw [← hk0]; exact hMono_k hneg), hOdd_k]

  let K_m : ℤ → R3 → R3 := fun m z =>
    BraidClosure.mkR3 (kappa (z 0)) (kappa (z 1)) ((4 * (m : ℝ) + 2) + (15 / 8 : ℝ) * z 2)
  let K_m_inv : ℤ → R3 → R3 := fun m u =>
    BraidClosure.mkR3 (kappaInv (u 0)) (kappaInv (u 1)) ((8 / 15 : ℝ) * (u 2 - (4 * (m : ℝ) + 2)))

  have hKm_props : ∀ m : ℤ,
      Continuous (K_m m) ∧ Continuous (K_m_inv m) ∧
      (∀ z : R3, K_m_inv m (K_m m z) = z) ∧
      (∀ u : R3, K_m m (K_m_inv m u) = u) ∧
      (∀ U : Set R3, IsOpen U → IsOpen (K_m m '' U)) := by
    intro m
    have hC1 : Continuous (K_m m) :=
      hCont_mkR3 _ _ _ (hCk.comp (hCont_coord 0)) (hCk.comp (hCont_coord 1))
        (continuous_const.add (continuous_const.mul (hCont_coord 2)))
    have hC2 : Continuous (K_m_inv m) :=
      hCont_mkR3 _ _ _ (hCki.comp (hCont_coord 0)) (hCki.comp (hCont_coord 1))
        (continuous_const.mul ((hCont_coord 2).sub continuous_const))
    have hL : ∀ z : R3, K_m_inv m (K_m m z) = z := by
      intro z; ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, K_m, K_m_inv, hMk0, hMk1, hMk2, hLk] <;> ring
    have hR : ∀ u : R3, K_m m (K_m_inv m u) = u := by
      intro u; ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, K_m, K_m_inv, hMk0, hMk1, hMk2, hRk] <;> ring
    let eh : R3 ≃ₜ R3 := {
      toFun := K_m m, invFun := K_m_inv m,
      left_inv := hL, right_inv := hR,
      continuous_toFun := hC1, continuous_invFun := hC2
    }
    exact ⟨hC1, hC2, hL, hR, fun U hOU => eh.isOpenMap U hOU⟩

  let b_bi : ℤ → R3 → R3 := fun m z =>
    if z 2 ≤ -(15 / 16 : ℝ) then Φ_m m (K_m m z)
    else if (15 / 16 : ℝ) ≤ z 2 then Φ_m (m + 1) (K_m m z)
    else h_tilde (K_m m z)

  have hb_bi_lat : ∀ m : ℤ, ∀ z ∈ closedCube3 (9 / 8),
      15 / 16 ≤ max (|z 0|) (|z 1|) → b_bi m z = h_tilde (K_m m z) := by
    intro m z hz hmax
    have hmax_k : c_in ≤ max (|(K_m m z) 0|) (|(K_m m z) 1|) := by
      change c_in ≤ max (|kappa (z 0)|) (|kappa (z 1)|)
      rw [hAbs_kappa, hAbs_kappa, ← hk15]
      rcases le_max_iff.mp hmax with h0 | h1
      · exact le_trans (hMono_k.monotone h0) (le_max_left _ _)
      · exact le_trans (hMono_k.monotone h1) (le_max_right _ _)
    have hz0_mid : |(K_m m z) 0| ≤ c_mid := by
      change |kappa (z 0)| ≤ c_mid; rw [hAbs_kappa, ← hk98]; exact hMono_k.monotone (hz 0)
    have hz1_mid : |(K_m m z) 1| ≤ c_mid := by
      change |kappa (z 1)| ≤ c_mid; rw [hAbs_kappa, ← hk98]; exact hMono_k.monotone (hz 1)
    rcases abs_le.mp hz0_mid with ⟨h0a, h0b⟩
    rcases abs_le.mp hz1_mid with ⟨h1a, h1b⟩
    rcases abs_le.mp (hz 2) with ⟨h2a, h2b⟩
    by_cases hz2_lo : z 2 ≤ -(15 / 16 : ℝ)
    · simp only [b_bi, hz2_lo, ↓reduceIte]
      refine (hΦ_m_props m).2.2.2.1 (K_m m z) ?_ hmax_k
      intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, B_dehn, K_m, hMk0, hMk1, hMk2]
      · exact ⟨h0a, h0b⟩
      · exact ⟨h1a, h1b⟩
      · exact ⟨by linarith, by linarith⟩
    · by_cases hz2_hi : (15 / 16 : ℝ) ≤ z 2
      · simp only [b_bi, hz2_lo, hz2_hi, ↓reduceIte]
        refine (hΦ_m_props (m + 1)).2.2.2.1 (K_m m z) ?_ hmax_k
        intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, B_dehn, K_m, hMk0, hMk1, hMk2]
        · exact ⟨h0a, h0b⟩
        · exact ⟨h1a, h1b⟩
        · push_cast; exact ⟨by linarith, by linarith⟩
      · simp [b_bi, hz2_lo, hz2_hi]

  let C_bi : Set R3 := closedCube3 (9 / 8) \ openCube3 (15 / 16)
  let O_bi : Set R3 := openCube3 (9 / 8) \ closedCube3 (15 / 16)

  have hb_bi_PA : ∀ m : ℤ,
      IsPiecewiseAffineMapOn C_bi (b_bi m) ∧
      IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 1) (b_bi m) := by
    intro m
    let pLat : Fin 4 → ℝ := fun k =>
      match k.val with | 0 => -(9 / 8) | 1 => -(15 / 16) | 2 => 15 / 16 | _ + 3 => 9 / 8
    let pVert : Fin 7 → ℝ := fun k =>
      match k.val with
      | 0 => -(9 / 8) | 1 => -(15 / 16) | 2 => -(8 / 15)
      | 3 => 0 | 4 => 8 / 15 | 5 => 15 / 16 | _ + 6 => 9 / 8
    have hpLat_mono : StrictMono pLat := by
      intro i j hij; fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> dsimp [pLat] <;> norm_num
    have hpVert_mono : StrictMono pVert := by
      intro i j hij; fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> dsimp [pVert] <;> norm_num
    let isShell50 : Fin 3 × Fin 3 × Fin 6 → Bool := fun p =>
      !(p.1.val == 1 && p.2.1.val == 1 && decide (1 ≤ p.2.2.val) && decide (p.2.2.val ≤ 4))
    let L50 : List (Fin 3 × Fin 3 × Fin 6) :=
      ((List.finRange 3).flatMap (fun a =>
        (List.finRange 3).flatMap (fun b =>
          (List.finRange 6).map (fun c => (a, b, c))))).filter isShell50
    let lo50 : Fin 3 × Fin 3 × Fin 6 → R3 := fun p =>
      BraidClosure.mkR3 (pLat p.1.castSucc) (pLat p.2.1.castSucc) (pVert p.2.2.castSucc)
    let hi50 : Fin 3 × Fin 3 × Fin 6 → R3 := fun p =>
      BraidClosure.mkR3 (pLat p.1.succ) (pLat p.2.1.succ) (pVert p.2.2.succ)
    have hNodup50 : L50.Nodup := by decide
    have hLt50 : ∀ p ∈ L50, ∀ i : Fin 3, lo50 p i < hi50 p i := by
      rintro ⟨a, b, c⟩ _ i
      fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo50, hi50, hMk0, hMk1, hMk2]
      · exact hpLat_mono Fin.castSucc_lt_succ
      · exact hpLat_mono Fin.castSucc_lt_succ
      · exact hpVert_mono Fin.castSucc_lt_succ
    have hDisj1D_lat : ∀ a₁ a₂ : Fin 3, a₁ ≠ a₂ →
        Disjoint (Set.Ioo (pLat a₁.castSucc) (pLat a₁.succ))
                 (Set.Ioo (pLat a₂.castSucc) (pLat a₂.succ)) := by
      intro a₁ a₂ hne; rw [Set.disjoint_left]; intro t ht1 ht2
      rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
      · have hle : a₁.succ ≤ a₂.castSucc := hlt
        linarith [hpLat_mono.monotone hle, ht1.2, ht2.1]
      · exact hne rfl
      · have hle : a₂.succ ≤ a₁.castSucc := hgt
        linarith [hpLat_mono.monotone hle, ht2.2, ht1.1]
    have hDisj1D_vert : ∀ c₁ c₂ : Fin 6, c₁ ≠ c₂ →
        Disjoint (Set.Ioo (pVert c₁.castSucc) (pVert c₁.succ))
                 (Set.Ioo (pVert c₂.castSucc) (pVert c₂.succ)) := by
      intro c₁ c₂ hne; rw [Set.disjoint_left]; intro t ht1 ht2
      rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
      · have hle : c₁.succ ≤ c₂.castSucc := hlt
        linarith [hpVert_mono.monotone hle, ht1.2, ht2.1]
      · exact hne rfl
      · have hle : c₂.succ ≤ c₁.castSucc := hgt
        linarith [hpVert_mono.monotone hle, ht2.2, ht1.1]
    have hDisj50 : ∀ p₁ ∈ L50, ∀ p₂ ∈ L50, p₁ ≠ p₂ →
        Disjoint (openBox3 (lo50 p₁) (hi50 p₁)) (openBox3 (lo50 p₂) (hi50 p₂)) := by
      rintro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ hne
      rw [Set.disjoint_left]; intro z hz₁ hz₂
      by_cases ha : a₁ = a₂
      · by_cases hb : b₁ = b₂
        · have hc : c₁ ≠ c₂ := fun hc => hne (by subst ha hb hc; rfl)
          exact Set.disjoint_left.mp (hDisj1D_vert c₁ c₂ hc) (hz₁ 2) (hz₂ 2)
        · exact Set.disjoint_left.mp (hDisj1D_lat b₁ b₂ hb) (hz₁ 1) (hz₂ 1)
      · exact Set.disjoint_left.mp (hDisj1D_lat a₁ a₂ ha) (hz₁ 0) (hz₂ 0)
    let slpK : Fin 3 → ℝ := fun a =>
      match a.val with | 1 => 16 * c_in / 15 | 0 => η | _ + 2 => η
    let cstK : Fin 3 → ℝ := fun a =>
      match a.val with
      | 0 => -c_in + (15 / 16 : ℝ) * η
      | 1 => 0
      | _ + 2 => c_in - (15 / 16 : ℝ) * η
    have hslpK_pos : ∀ a : Fin 3, 0 < slpK a := by
      intro a; fin_cases a <;> dsimp [slpK] <;> linarith
    have hKappa_aff : ∀ (a : Fin 3) (t : ℝ),
        pLat a.castSucc ≤ t → t ≤ pLat a.succ → kappa t = slpK a * t + cstK a := by
      intro a t hlo hhi
      fin_cases a <;> dsimp [pLat, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at hlo hhi
      · rcases lt_or_eq_of_le hhi with hlt | rfl
        · dsimp [kappa, slpK, cstK]; rw [if_pos hlt]; ring
        · have hn1 : ¬ (-(15 / 16 : ℝ) < -(15 / 16 : ℝ)) := lt_irrefl _
          have hn2 : ¬ ((15 / 16 : ℝ) < -(15 / 16 : ℝ)) := by norm_num
          dsimp [kappa, slpK, cstK]; rw [if_neg hn1, if_neg hn2]; ring
      · have hn1 : ¬ (t < -(15 / 16 : ℝ)) := not_lt.mpr hlo
        have hn2 : ¬ ((15 / 16 : ℝ) < t) := not_lt.mpr hhi
        dsimp [kappa, slpK, cstK]; rw [if_neg hn1, if_neg hn2]; ring
      · rcases lt_or_eq_of_le hlo with hlt | rfl
        · have hn1 : ¬ (t < -(15 / 16 : ℝ)) := by linarith
          dsimp [kappa, slpK, cstK]; rw [if_neg hn1, if_pos hlt]; ring
        · have hn1 : ¬ ((15 / 16 : ℝ) < -(15 / 16 : ℝ)) := by norm_num
          have hn2 : ¬ ((15 / 16 : ℝ) < (15 / 16 : ℝ)) := lt_irrefl _
          dsimp [kappa, slpK, cstK]; rw [if_neg hn1, if_neg hn2]; ring
    have hInCube98 : ∀ p ∈ L50, ∀ z ∈ closedBox3 (lo50 p) (hi50 p), z ∈ closedCube3 (9 / 8) := by
      rintro ⟨a, b, c⟩ _ z hz i
      have h0 : pLat 0 ≤ pLat a.castSucc ∧ pLat a.succ ≤ pLat 3 :=
        ⟨hpLat_mono.monotone (Fin.zero_le _), hpLat_mono.monotone (Fin.le_last _)⟩
      have h1 : pLat 0 ≤ pLat b.castSucc ∧ pLat b.succ ≤ pLat 3 :=
        ⟨hpLat_mono.monotone (Fin.zero_le _), hpLat_mono.monotone (Fin.le_last _)⟩
      have h2 : pVert 0 ≤ pVert c.castSucc ∧ pVert c.succ ≤ pVert 6 :=
        ⟨hpVert_mono.monotone (Fin.zero_le _), hpVert_mono.monotone (Fin.le_last _)⟩
      have hz0 := hz 0; have hz1 := hz 1; have hz2 := hz 2
      simp only [lo50, hi50, hMk0, hMk1, hMk2] at hz0 hz1 hz2
      rw [show pLat 0 = -(9 / 8) from rfl, show pLat 3 = 9 / 8 from rfl] at h0 h1
      rw [show pVert 0 = -(9 / 8) from rfl, show pVert 6 = 9 / 8 from rfl] at h2
      fin_cases i <;> simp only [hFin0, hFin1, hFin2] <;>
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hPA50_each : ∀ p ∈ L50, IsPiecewiseAffineMapOn (closedBox3 (lo50 p) (hi50 p)) (b_bi m) := by
      rintro ⟨a, b, c⟩ hp
      have hp_filt : isShell50 (a, b, c) = true := (List.mem_filter.mp hp).2
      by_cases hc0 : c.val = 0
      · have hc_eq : c = ⟨0, by decide⟩ := Fin.ext hc0
        subst hc_eq
        let s_v : R3 := BraidClosure.mkR3 (slpK a) (slpK b) (15 / 8)
        let c_v : R3 := BraidClosure.mkR3 (cstK a) (cstK b) (4 * (m : ℝ) + 2)
        refine hDiagBoxPA _ _ s_v c_v (B_dehn m) (Φ_m m) (b_bi m) (hLt50 _ hp)
          (fun i => by fin_cases i <;> simp only [hFin0, hFin1, hFin2, s_v, hMk0, hMk1, hMk2] <;> [exact hslpK_pos a; exact hslpK_pos b; norm_num]) ?_
          (hΦ_m_props m).1 ?_
        · rintro _ ⟨z, hz, rfl⟩
          have hz_cube := hInCube98 _ hp z hz
          have hEqK : diagAffFwd s_v c_v z = K_m m z := by
            ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, hDiag_apply, s_v, c_v, K_m, hMk0, hMk1, hMk2]
            · exact (hKappa_aff a (z 0) (hz 0).1 (hz 0).2).symm
            · exact (hKappa_aff b (z 1) (hz 1).1 (hz 1).2).symm
            · ring
          rw [hEqK]
          have hz2 := hz 2
          dsimp [lo50, hi50, pVert, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at hz2
          rw [hMk2, hMk2] at hz2
          have hk0_le : |(K_m m z) 0| ≤ c_mid := by
            change |kappa (z 0)| ≤ c_mid; rw [hAbs_kappa, ← hk98]; exact hMono_k.monotone (hz_cube 0)
          have hk1_le : |(K_m m z) 1| ≤ c_mid := by
            change |kappa (z 1)| ≤ c_mid; rw [hAbs_kappa, ← hk98]; exact hMono_k.monotone (hz_cube 1)
          intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, B_dehn, K_m, hMk0, hMk1, hMk2]
          · exact abs_le.mp hk0_le
          · exact abs_le.mp hk1_le
          · exact ⟨by linarith, by linarith⟩
        · intro z hz
          have hz2 := (hz 2).2
          dsimp [hi50, pVert, Fin.succ] at hz2
          rw [hMk2] at hz2
          dsimp [b_bi, Function.comp]
          rw [if_pos hz2]
          congr 1; ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, hDiag_apply, s_v, c_v, K_m, hMk0, hMk1, hMk2]
          · exact hKappa_aff a (z 0) (hz 0).1 (hz 0).2
          · exact hKappa_aff b (z 1) (hz 1).1 (hz 1).2
          · ring
      · by_cases hc5 : c.val = 5
        · have hc_eq : c = ⟨5, by decide⟩ := Fin.ext hc5
          subst hc_eq
          let s_v : R3 := BraidClosure.mkR3 (slpK a) (slpK b) (15 / 8)
          let c_v : R3 := BraidClosure.mkR3 (cstK a) (cstK b) (4 * (m : ℝ) + 2)
          refine hDiagBoxPA _ _ s_v c_v (B_dehn (m + 1)) (Φ_m (m + 1)) (b_bi m) (hLt50 _ hp)
            (fun i => by fin_cases i <;> simp only [hFin0, hFin1, hFin2, s_v, hMk0, hMk1, hMk2] <;> [exact hslpK_pos a; exact hslpK_pos b; norm_num]) ?_
            (hΦ_m_props (m + 1)).1 ?_
          · rintro _ ⟨z, hz, rfl⟩
            have hz_cube := hInCube98 _ hp z hz
            have hEqK : diagAffFwd s_v c_v z = K_m m z := by
              ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, hDiag_apply, s_v, c_v, K_m, hMk0, hMk1, hMk2]
              · exact (hKappa_aff a (z 0) (hz 0).1 (hz 0).2).symm
              · exact (hKappa_aff b (z 1) (hz 1).1 (hz 1).2).symm
              · ring
            rw [hEqK]
            have hz2 := hz 2
            dsimp [lo50, hi50, pVert, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at hz2
            rw [hMk2, hMk2] at hz2
            have hk0_le : |(K_m m z) 0| ≤ c_mid := by
              change |kappa (z 0)| ≤ c_mid; rw [hAbs_kappa, ← hk98]; exact hMono_k.monotone (hz_cube 0)
            have hk1_le : |(K_m m z) 1| ≤ c_mid := by
              change |kappa (z 1)| ≤ c_mid; rw [hAbs_kappa, ← hk98]; exact hMono_k.monotone (hz_cube 1)
            intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, B_dehn, K_m, hMk0, hMk1, hMk2]
            · exact abs_le.mp hk0_le
            · exact abs_le.mp hk1_le
            · push_cast; exact ⟨by linarith, by linarith⟩
          · intro z hz
            have hz2 := (hz 2).1
            dsimp [lo50, pVert, Fin.castSucc, Fin.castAdd, Fin.castLE] at hz2
            rw [hMk2] at hz2
            have hn_lo : ¬ (z 2 ≤ -(15 / 16 : ℝ)) := by linarith
            dsimp [b_bi, Function.comp]
            rw [if_neg hn_lo, if_pos hz2]
            congr 1; ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, hDiag_apply, s_v, c_v, K_m, hMk0, hMk1, hMk2]
            · exact hKappa_aff a (z 0) (hz 0).1 (hz 0).2
            · exact hKappa_aff b (z 1) (hz 1).1 (hz 1).2
            · ring
        · have hc_mid : 1 ≤ c.val ∧ c.val ≤ 4 := by have := c.isLt; omega
          have hab_lat : a.val ≠ 1 ∨ b.val ≠ 1 := by
            by_contra hab
            push_neg at hab
            simp [isShell50, hab.1, hab.2, hc_mid.1, hc_mid.2] at hp_filt
          let z_int : ℤ := 4 * m + (c.val : ℤ) - 1
          obtain ⟨hz_lt, hz_aff⟩ := hTau1_unit z_int
          let Δτ : ℝ := tau1 ((z_int + 1 : ℤ) : ℝ) - tau1 (z_int : ℝ)
          have hΔ_pos : 0 < Δτ := sub_pos.mpr hz_lt
          let s_v : R3 := BraidClosure.mkR3 (slpK a) (slpK b) ((15 / 8 : ℝ) * Δτ)
          let c_v : R3 := BraidClosure.mkR3 (cstK a) (cstK b)
            (tau1 (z_int : ℝ) + Δτ * ((4 * (m : ℝ) + 2) - (z_int : ℝ)))
          have hu2_in_unit : ∀ z ∈ closedBox3 (lo50 (a, b, c)) (hi50 (a, b, c)),
              (K_m m z) 2 ∈ Set.Icc (z_int : ℝ) ((z_int + 1 : ℤ) : ℝ) := by
            intro z hz
            have hz2 := hz 2
            change (4 * (m : ℝ) + 2) + (15 / 8 : ℝ) * z 2 ∈ Set.Icc (z_int : ℝ) ((z_int + 1 : ℤ) : ℝ)
            fin_cases c
            · exact absurd rfl hc0
            · dsimp [lo50, hi50, pVert, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, z_int] at hz2 ⊢
              rw [hMk2, hMk2] at hz2; push_cast; exact ⟨by linarith, by linarith⟩
            · dsimp [lo50, hi50, pVert, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, z_int] at hz2 ⊢
              rw [hMk2, hMk2] at hz2; push_cast; exact ⟨by linarith, by linarith⟩
            · dsimp [lo50, hi50, pVert, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, z_int] at hz2 ⊢
              rw [hMk2, hMk2] at hz2; push_cast; exact ⟨by linarith, by linarith⟩
            · dsimp [lo50, hi50, pVert, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, z_int] at hz2 ⊢
              rw [hMk2, hMk2] at hz2; push_cast; exact ⟨by linarith, by linarith⟩
            · exact absurd rfl hc5
          have hLatBox : ∀ z ∈ closedBox3 (lo50 (a, b, c)) (hi50 (a, b, c)),
              15 / 16 ≤ max (|z 0|) (|z 1|) := by
            intro z hz
            rcases hab_lat with ha1 | hb1
            · have hz0 := hz 0
              fin_cases a
              · dsimp [lo50, hi50, pLat, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at hz0
                rw [hMk0, hMk0] at hz0
                exact le_trans (by linarith [neg_le_abs (z 0)]) (le_max_left _ _)
              · exact absurd rfl ha1
              · dsimp [lo50, hi50, pLat, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at hz0
                rw [hMk0, hMk0] at hz0
                exact le_trans (le_trans hz0.1 (le_abs_self _)) (le_max_left _ _)
            · have hz1 := hz 1
              fin_cases b
              · dsimp [lo50, hi50, pLat, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at hz1
                rw [hMk1, hMk1] at hz1
                exact le_trans (by linarith [neg_le_abs (z 1)]) (le_max_right _ _)
              · exact absurd rfl hb1
              · dsimp [lo50, hi50, pLat, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at hz1
                rw [hMk1, hMk1] at hz1
                exact le_trans (le_trans hz1.1 (le_abs_self _)) (le_max_right _ _)
          have hDiagEqPsi : ∀ z ∈ closedBox3 (lo50 (a, b, c)) (hi50 (a, b, c)),
              diagAffFwd s_v c_v z = psiVert (K_m m z) := by
            intro z hz
            have htau_eq := hz_aff ((K_m m z) 2) (hu2_in_unit z hz)
            ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, hDiag_apply, s_v, c_v, psiVert, K_m, hMk0, hMk1, hMk2]
            · exact (hKappa_aff a (z 0) (hz 0).1 (hz 0).2).symm
            · exact (hKappa_aff b (z 1) (hz 1).1 (hz 1).2).symm
            · simp only [K_m, hMk2] at htau_eq; rw [htau_eq]; dsimp [Δτ]; ring
          refine hDiagBoxPA _ _ s_v c_v (twoHandleRimCollar η 2) h (b_bi m) (hLt50 _ hp)
            (fun i => by fin_cases i <;> simp only [hFin0, hFin1, hFin2, s_v, hMk0, hMk1, hMk2] <;> [exact hslpK_pos a; exact hslpK_pos b; nlinarith]) ?_
            hPA_h ?_
          · rintro _ ⟨z, hz, rfl⟩
            rw [hDiagEqPsi z hz]
            have hz_cube := hInCube98 _ hp z hz
            have hlat := hLatBox z hz
            have hmax_lo : c_in ≤ max (|(K_m m z) 0|) (|(K_m m z) 1|) := by
              change c_in ≤ max (|kappa (z 0)|) (|kappa (z 1)|)
              rw [hAbs_kappa, hAbs_kappa, ← hk15]
              rcases le_max_iff.mp hlat with h0 | h1
              · exact le_trans (hMono_k.monotone h0) (le_max_left _ _)
              · exact le_trans (hMono_k.monotone h1) (le_max_right _ _)
            have hk0_hi : |(K_m m z) 0| ≤ c_mid := by
              change |kappa (z 0)| ≤ c_mid; rw [hAbs_kappa, ← hk98]; exact hMono_k.monotone (hz_cube 0)
            have hk1_hi : |(K_m m z) 1| ≤ c_mid := by
              change |kappa (z 1)| ≤ c_mid; rw [hAbs_kappa, ← hk98]; exact hMono_k.monotone (hz_cube 1)
            refine ⟨?_, ?_, le_of_lt (hPsiVert_lt2 (K_m m z))⟩
            · simp only [psiVert, hMk0, hMk1]; linarith
            · simp only [psiVert, hMk0, hMk1]; exact max_le (by linarith) (by linarith)
          · intro z hz
            rw [hb_bi_lat m z (hInCube98 _ hp z hz) (hLatBox z hz)]
            dsimp [h_tilde, Function.comp]
            rw [hDiagEqPsi z hz]
    have hPA_Cbi_raw := hBoxListPA L50 lo50 hi50 (b_bi m) hNodup50 hLt50 hDisj50 hPA50_each
    have hFindLat : ∀ t : ℝ, |t| ≤ 9 / 8 → ∃ a : Fin 3,
        pLat a.castSucc ≤ t ∧ t ≤ pLat a.succ ∧ (15 / 16 ≤ |t| → a.val ≠ 1) := by
      intro t ht
      rcases abs_le.mp ht with ⟨hlo, hhi⟩
      by_cases h1 : t ≤ -(15 / 16 : ℝ)
      · exact ⟨⟨0, by decide⟩, by simp [pLat]; linarith, by simp [pLat]; linarith, fun _ => by decide⟩
      · by_cases h2 : (15 / 16 : ℝ) ≤ t
        · exact ⟨⟨2, by decide⟩, by simp [pLat]; linarith, by simp [pLat]; linarith, fun _ => by decide⟩
        · refine ⟨⟨1, by decide⟩, by simp [pLat]; linarith, by simp [pLat]; linarith, fun habs => ?_⟩
          exfalso; have : |t| < 15 / 16 := abs_lt.mpr ⟨by linarith, by linarith⟩; linarith
    have hFindVert : ∀ t : ℝ, |t| ≤ 9 / 8 → ∃ c : Fin 6,
        pVert c.castSucc ≤ t ∧ t ≤ pVert c.succ ∧
        (15 / 16 ≤ |t| → c.val = 0 ∨ c.val = 5) := by
      intro t ht
      rcases abs_le.mp ht with ⟨hlo, hhi⟩
      by_cases h0 : t ≤ -(15 / 16 : ℝ)
      · exact ⟨⟨0, by decide⟩, by simp [pVert]; linarith, by simp [pVert]; linarith, fun _ => Or.inl rfl⟩
      · by_cases h5 : (15 / 16 : ℝ) ≤ t
        · exact ⟨⟨5, by decide⟩, by simp [pVert]; linarith, by simp [pVert]; linarith, fun _ => Or.inr rfl⟩
        · have habs_lt : |t| < 15 / 16 := abs_lt.mpr ⟨by linarith, by linarith⟩
          by_cases h1 : t ≤ -(8 / 15 : ℝ)
          · exact ⟨⟨1, by decide⟩, by simp [pVert]; linarith, by simp [pVert]; linarith, fun h => by linarith⟩
          · by_cases h2 : t ≤ 0
            · exact ⟨⟨2, by decide⟩, by simp [pVert]; linarith, by simp [pVert]; linarith, fun h => by linarith⟩
            · by_cases h3 : t ≤ 8 / 15
              · exact ⟨⟨3, by decide⟩, by simp [pVert]; linarith, by simp [pVert]; linarith, fun h => by linarith⟩
              · exact ⟨⟨4, by decide⟩, by simp [pVert]; linarith, by simp [pVert]; linarith, fun h => by linarith⟩
    have hSetEq50 : {z : R3 | ∃ p ∈ L50, z ∈ closedBox3 (lo50 p) (hi50 p)} = C_bi := by
      ext z
      constructor
      · rintro ⟨⟨a, b, c⟩, hp, hz⟩
        refine ⟨hInCube98 _ hp z hz, fun ho => ?_⟩
        have hp_filt : isShell50 (a, b, c) = true := (List.mem_filter.mp hp).2
        have h0 := ho 0; have h1 := ho 1; have h2 := ho 2
        have ha1 : a.val = 1 := by
          have hz0 := hz 0
          fin_cases a
          · dsimp [lo50, hi50, pLat, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at hz0
            rw [hMk0, hMk0] at hz0
            exfalso; linarith [(abs_lt.mp h0).1]
          · rfl
          · dsimp [lo50, hi50, pLat, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at hz0
            rw [hMk0, hMk0] at hz0
            exfalso; linarith [(abs_lt.mp h0).2]
        have hb1 : b.val = 1 := by
          have hz1 := hz 1
          fin_cases b
          · dsimp [lo50, hi50, pLat, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at hz1
            rw [hMk1, hMk1] at hz1
            exfalso; linarith [(abs_lt.mp h1).1]
          · rfl
          · dsimp [lo50, hi50, pLat, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at hz1
            rw [hMk1, hMk1] at hz1
            exfalso; linarith [(abs_lt.mp h1).2]
        have hc_mid : 1 ≤ c.val ∧ c.val ≤ 4 := by
          have hz2 := hz 2
          fin_cases c <;>
            (dsimp [lo50, hi50, pVert, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at hz2;
             rw [hMk2, hMk2] at hz2)
          · exfalso; linarith [(abs_lt.mp h2).1]
          · decide
          · decide
          · decide
          · decide
          · exfalso; linarith [(abs_lt.mp h2).2]
        simp [isShell50, ha1, hb1, hc_mid.1, hc_mid.2] at hp_filt
      · rintro ⟨hzc, hzno⟩
        obtain ⟨a, ha_lo, ha_hi, ha_big⟩ := hFindLat (z 0) (hzc 0)
        obtain ⟨b, hb_lo, hb_hi, hb_big⟩ := hFindLat (z 1) (hzc 1)
        obtain ⟨c, hc_lo, hc_hi, hc_big⟩ := hFindVert (z 2) (hzc 2)
        have hshell : isShell50 (a, b, c) = true := by
          by_contra hfalse
          simp only [Bool.not_eq_true, isShell50, Bool.not_eq_false', Bool.and_eq_true,
            beq_iff_eq, decide_eq_true_eq] at hfalse
          rcases hfalse with ⟨⟨⟨ha1, hb1⟩, hc1⟩, hc4⟩
          apply hzno
          intro i
          fin_cases i <;> simp only [hFin0, hFin1, hFin2]
          · by_contra hge; exact ha_big (not_lt.mp hge) ha1
          · by_contra hge; exact hb_big (not_lt.mp hge) hb1
          · by_contra hge
            rcases hc_big (not_lt.mp hge) with hc0 | hc5 <;> omega
        have hp_mem : (a, b, c) ∈ L50 := by
          rw [List.mem_filter]
          refine ⟨?_, hshell⟩
          simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
          exact ⟨a, b, c, rfl⟩
        refine ⟨(a, b, c), hp_mem, fun i => ?_⟩
        fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo50, hi50, hMk0, hMk1, hMk2]
        · exact ⟨ha_lo, ha_hi⟩
        · exact ⟨hb_lo, hb_hi⟩
        · exact ⟨hc_lo, hc_hi⟩
    rw [hSetEq50] at hPA_Cbi_raw
    refine ⟨hPA_Cbi_raw, ?_⟩
    
    let loC6 : Fin 6 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 1 (-9 / 8) (-9 / 8)
      | 1 => BraidClosure.mkR3 (-9 / 8) (-9 / 8) (-9 / 8)
      | 2 => BraidClosure.mkR3 (-1) 1 (-9 / 8)
      | 3 => BraidClosure.mkR3 (-1) (-9 / 8) (-9 / 8)
      | 4 => BraidClosure.mkR3 (-1) (-1) 1
      | _ + 5 => BraidClosure.mkR3 (-1) (-1) (-9 / 8)
    let hiC6 : Fin 6 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 (9 / 8) (9 / 8) (9 / 8)
      | 1 => BraidClosure.mkR3 (-1) (9 / 8) (9 / 8)
      | 2 => BraidClosure.mkR3 1 (9 / 8) (9 / 8)
      | 3 => BraidClosure.mkR3 1 (-1) (9 / 8)
      | 4 => BraidClosure.mkR3 1 1 (9 / 8)
      | _ + 5 => BraidClosure.mkR3 1 1 (-1)
    have hPartC6 := hBoxListPart (List.finRange 6) loC6 hiC6 (List.nodup_finRange 6)
      (by intro k _ i; fin_cases k <;> fin_cases i <;> simp only [hFin0, hFin1, hFin2, loC6, hiC6, hMk0, hMk1, hMk2] <;> norm_num)
      (by
        intro k₁ _ k₂ _ hne; rw [Set.disjoint_left]; intro z hz₁ hz₂
        have h10 := hz₁ 0; have h11 := hz₁ 1; have h12 := hz₁ 2
        have h20 := hz₂ 0; have h21 := hz₂ 1; have h22 := hz₂ 2
        fin_cases k₁ <;> fin_cases k₂ <;> (try exact absurd rfl hne) <;>
          simp only [loC6, hiC6, hMk0, hMk1, hMk2] at h10 h11 h12 h20 h21 h22 <;> linarith)
    have hSetC6 : {z : R3 | ∃ k ∈ List.finRange 6, z ∈ closedBox3 (loC6 k) (hiC6 k)} =
        closedCube3 (9 / 8) \ openCube3 1 := by
      ext z
      simp only [Set.mem_setOf_eq, List.mem_finRange, true_and, Set.mem_diff, closedCube3, openCube3]
      constructor
      · rintro ⟨k, hk⟩
        have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
        fin_cases k <;> simp only [loC6, hiC6, hMk0, hMk1, hMk2] at h0 h1 h2
        · refine ⟨fun i => ?_, fun ho => by linarith [(abs_lt.mp (ho 0)).2]⟩
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, abs_le] <;> exact ⟨by linarith, by linarith⟩
        · refine ⟨fun i => ?_, fun ho => by linarith [(abs_lt.mp (ho 0)).1]⟩
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, abs_le] <;> exact ⟨by linarith, by linarith⟩
        · refine ⟨fun i => ?_, fun ho => by linarith [(abs_lt.mp (ho 1)).2]⟩
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, abs_le] <;> exact ⟨by linarith, by linarith⟩
        · refine ⟨fun i => ?_, fun ho => by linarith [(abs_lt.mp (ho 1)).1]⟩
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, abs_le] <;> exact ⟨by linarith, by linarith⟩
        · refine ⟨fun i => ?_, fun ho => by linarith [(abs_lt.mp (ho 2)).2]⟩
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, abs_le] <;> exact ⟨by linarith, by linarith⟩
        · refine ⟨fun i => ?_, fun ho => by linarith [(abs_lt.mp (ho 2)).1]⟩
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, abs_le] <;> exact ⟨by linarith, by linarith⟩
      · rintro ⟨hc, hno⟩
        rcases abs_le.mp (hc 0) with ⟨h0a, h0b⟩
        rcases abs_le.mp (hc 1) with ⟨h1a, h1b⟩
        rcases abs_le.mp (hc 2) with ⟨h2a, h2b⟩
        by_cases hE : 1 ≤ z 0
        · refine ⟨⟨0, by decide⟩, fun i => ?_⟩
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, loC6, hiC6, hMk0, hMk1, hMk2] <;> exact ⟨by linarith, by linarith⟩
        · by_cases hW : z 0 ≤ -1
          · refine ⟨⟨1, by decide⟩, fun i => ?_⟩
            fin_cases i <;> simp only [hFin0, hFin1, hFin2, loC6, hiC6, hMk0, hMk1, hMk2] <;> exact ⟨by linarith, by linarith⟩
          · by_cases hN : 1 ≤ z 1
            · refine ⟨⟨2, by decide⟩, fun i => ?_⟩
              fin_cases i <;> simp only [hFin0, hFin1, hFin2, loC6, hiC6, hMk0, hMk1, hMk2] <;> exact ⟨by linarith, by linarith⟩
            · by_cases hS : z 1 ≤ -1
              · refine ⟨⟨3, by decide⟩, fun i => ?_⟩
                fin_cases i <;> simp only [hFin0, hFin1, hFin2, loC6, hiC6, hMk0, hMk1, hMk2] <;> exact ⟨by linarith, by linarith⟩
              · have hz2_big : 1 ≤ |z 2| := by
                  by_contra hlt2; apply hno; intro i
                  fin_cases i <;> simp only [hFin0, hFin1, hFin2]
                  · exact abs_lt.mpr ⟨by linarith, by linarith⟩
                  · exact abs_lt.mpr ⟨by linarith, by linarith⟩
                  · exact not_le.mp hlt2
                rcases le_abs.mp hz2_big with hT | hB
                · refine ⟨⟨4, by decide⟩, fun i => ?_⟩
                  fin_cases i <;> simp only [hFin0, hFin1, hFin2, loC6, hiC6, hMk0, hMk1, hMk2] <;> exact ⟨by linarith, by linarith⟩
                · refine ⟨⟨5, by decide⟩, fun i => ?_⟩
                  fin_cases i <;> simp only [hFin0, hFin1, hFin2, loC6, hiC6, hMk0, hMk1, hMk2] <;> exact ⟨by linarith, by linarith⟩
    rw [hSetC6] at hPartC6
    refine poly_cell_partition_restriction_and_pullback.1 _ C_bi _ (b_bi m) hPartC6 ?_ hPA_Cbi_raw
    intro z hz
    exact ⟨hz.1, fun ho => hz.2 (fun i => lt_trans (ho i) (by norm_num))⟩

  have hb_bi_tag : ∀ m : ℤ, ∀ z ∈ C_bi,
      b_bi m z ∈ U_slab2 ∧
      (15 / 16 ≤ max (|z 0|) (|z 1|) →
        h_tilde_inv (b_bi m z) = K_m m z ∧
        c_in ≤ max (|(h_tilde_inv (b_bi m z)) 0|) (|(h_tilde_inv (b_bi m z)) 1|)) ∧
      (max (|z 0|) (|z 1|) < 15 / 16 → z 2 ≤ -(15 / 16 : ℝ) →
        K_m m z ∈ B_dehn m ∧
        max (|(h_tilde_inv (b_bi m z)) 0|) (|(h_tilde_inv (b_bi m z)) 1|) < c_in ∧
        |(h_tilde_inv (b_bi m z)) 2 - 4 * (m : ℝ)| < 3 / 4) ∧
      (max (|z 0|) (|z 1|) < 15 / 16 → (15 / 16 : ℝ) ≤ z 2 →
        K_m m z ∈ B_dehn (m + 1) ∧
        max (|(h_tilde_inv (b_bi m z)) 0|) (|(h_tilde_inv (b_bi m z)) 1|) < c_in ∧
        |(h_tilde_inv (b_bi m z)) 2 - 4 * ((m + 1 : ℤ) : ℝ)| < 3 / 4) := by
    intro m z hz
    have hzc := hz.1
    have hk0_mid : |(K_m m z) 0| ≤ c_mid := by
      change |kappa (z 0)| ≤ c_mid; rw [hAbs_kappa, ← hk98]; exact hMono_k.monotone (hzc 0)
    have hk1_mid : |(K_m m z) 1| ≤ c_mid := by
      change |kappa (z 1)| ≤ c_mid; rw [hAbs_kappa, ← hk98]; exact hMono_k.monotone (hzc 1)
    by_cases hlat : 15 / 16 ≤ max (|z 0|) (|z 1|)
    · have hb_eq := hb_bi_lat m z hzc hlat
      have hmax_k : c_in ≤ max (|(K_m m z) 0|) (|(K_m m z) 1|) := by
        change c_in ≤ max (|kappa (z 0)|) (|kappa (z 1)|)
        rw [hAbs_kappa, hAbs_kappa, ← hk15]
        rcases le_max_iff.mp hlat with h0 | h1
        · exact le_trans (hMono_k.monotone h0) (le_max_left _ _)
        · exact le_trans (hMono_k.monotone h1) (le_max_right _ _)
      refine ⟨hb_eq ▸ hMem_htilde (K_m m z),
        fun _ => ⟨by rw [hb_eq, hLeft_htilde], by rwa [hb_eq, hLeft_htilde]⟩,
        fun hlt => absurd hlat (not_le.mpr hlt),
        fun hlt => absurd hlat (not_le.mpr hlt)⟩
    · push_neg at hlat
      have hmax_k_lt : max (|(K_m m z) 0|) (|(K_m m z) 1|) < c_in := by
        change max (|kappa (z 0)|) (|kappa (z 1)|) < c_in
        rw [hAbs_kappa, hAbs_kappa, ← hk15]
        exact max_lt (hMono_k (lt_of_le_of_lt (le_max_left _ _) hlat))
                     (hMono_k (lt_of_le_of_lt (le_max_right _ _) hlat))
      have hz2_big : 15 / 16 ≤ |z 2| := by
        by_contra hlt2; apply hz.2; intro i
        fin_cases i <;> simp only [hFin0, hFin1, hFin2]
        · exact lt_of_le_of_lt (le_max_left _ _) hlat
        · exact lt_of_le_of_lt (le_max_right _ _) hlat
        · exact not_le.mp hlt2
      rcases abs_le.mp (hzc 2) with ⟨hz2_lo98, hz2_hi98⟩
      rcases le_abs.mp hz2_big with hz2_pos | hz2_neg
      · have hn_lo : ¬ (z 2 ≤ -(15 / 16 : ℝ)) := by linarith
        have hKm_in : K_m m z ∈ B_dehn (m + 1) := by
          intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, B_dehn, K_m, hMk0, hMk1, hMk2]
          · exact abs_le.mp hk0_mid
          · exact abs_le.mp hk1_mid
          · push_cast; exact ⟨by linarith, by linarith⟩
        have hb_eq : b_bi m z = Φ_m (m + 1) (K_m m z) := by simp [b_bi, hn_lo, hz2_pos]
        obtain ⟨hU, h1, h2⟩ := (hΦ_m_props (m + 1)).2.2.2.2 (K_m m z) hKm_in hmax_k_lt
        refine ⟨hb_eq ▸ hU, fun hge => absurd hge (not_le.mpr hlat),
          fun _ hle => absurd hle hn_lo,
          fun _ _ => ⟨hKm_in, hb_eq ▸ h1, hb_eq ▸ h2⟩⟩
      · have hz2_le : z 2 ≤ -(15 / 16 : ℝ) := by linarith
        have hn_hi : ¬ ((15 / 16 : ℝ) ≤ z 2) := by linarith
        have hKm_in : K_m m z ∈ B_dehn m := by
          intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, B_dehn, K_m, hMk0, hMk1, hMk2]
          · exact abs_le.mp hk0_mid
          · exact abs_le.mp hk1_mid
          · exact ⟨by linarith, by linarith⟩
        have hb_eq : b_bi m z = Φ_m m (K_m m z) := by simp [b_bi, hz2_le]
        obtain ⟨hU, h1, h2⟩ := (hΦ_m_props m).2.2.2.2 (K_m m z) hKm_in hmax_k_lt
        refine ⟨hb_eq ▸ hU, fun hge => absurd hge (not_le.mpr hlat),
          fun _ _ => ⟨hKm_in, hb_eq ▸ h1, hb_eq ▸ h2⟩,
          fun _ hge => absurd hge hn_hi⟩

  have hb_bi_inj : ∀ m : ℤ, Set.InjOn (b_bi m) C_bi := by
    intro m z₁ hz₁ z₂ hz₂ hEq
    obtain ⟨_, hL₁, hB₁, hT₁⟩ := hb_bi_tag m z₁ hz₁
    obtain ⟨_, hL₂, hB₂, hT₂⟩ := hb_bi_tag m z₂ hz₂
    have hK_inj : Function.Injective (K_m m) := Function.LeftInverse.injective (hKm_props m).2.2.1
    by_cases hlat₁ : 15 / 16 ≤ max (|z₁ 0|) (|z₁ 1|)
    · obtain ⟨hinv₁, hge₁⟩ := hL₁ hlat₁
      by_cases hlat₂ : 15 / 16 ≤ max (|z₂ 0|) (|z₂ 1|)
      · obtain ⟨hinv₂, _⟩ := hL₂ hlat₂
        apply hK_inj; rw [← hinv₁, ← hinv₂, hEq]
      · exfalso; push_neg at hlat₂
        by_cases hlo₂ : z₂ 2 ≤ -(15 / 16 : ℝ)
        · have := (hB₂ hlat₂ hlo₂).2.1; rw [← hEq] at this; linarith
        · have hz2_hi : (15 / 16 : ℝ) ≤ z₂ 2 := by
            by_contra hlt; apply hz₂.2; intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
            · exact lt_of_le_of_lt (le_max_left _ _) hlat₂
            · exact lt_of_le_of_lt (le_max_right _ _) hlat₂
            · exact abs_lt.mpr ⟨by linarith, by linarith⟩
          have := (hT₂ hlat₂ hz2_hi).2.1; rw [← hEq] at this; linarith
    · push_neg at hlat₁
      by_cases hlat₂ : 15 / 16 ≤ max (|z₂ 0|) (|z₂ 1|)
      · exfalso
        obtain ⟨_, hge₂⟩ := hL₂ hlat₂
        by_cases hlo₁ : z₁ 2 ≤ -(15 / 16 : ℝ)
        · have := (hB₁ hlat₁ hlo₁).2.1; rw [hEq] at this; linarith
        · have hz1_hi : (15 / 16 : ℝ) ≤ z₁ 2 := by
            by_contra hlt; apply hz₁.2; intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
            · exact lt_of_le_of_lt (le_max_left _ _) hlat₁
            · exact lt_of_le_of_lt (le_max_right _ _) hlat₁
            · exact abs_lt.mpr ⟨by linarith, by linarith⟩
          have := (hT₁ hlat₁ hz1_hi).2.1; rw [hEq] at this; linarith
      · push_neg at hlat₂
        have hz1_cases : z₁ 2 ≤ -(15 / 16 : ℝ) ∨ (15 / 16 : ℝ) ≤ z₁ 2 := by
          by_contra hnor; push_neg at hnor; apply hz₁.2; intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
          · exact lt_of_le_of_lt (le_max_left _ _) hlat₁
          · exact lt_of_le_of_lt (le_max_right _ _) hlat₁
          · exact abs_lt.mpr hnor
        have hz2_cases : z₂ 2 ≤ -(15 / 16 : ℝ) ∨ (15 / 16 : ℝ) ≤ z₂ 2 := by
          by_contra hnor; push_neg at hnor; apply hz₂.2; intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
          · exact lt_of_le_of_lt (le_max_left _ _) hlat₂
          · exact lt_of_le_of_lt (le_max_right _ _) hlat₂
          · exact abs_lt.mpr hnor
        rcases hz1_cases with hlo₁ | hhi₁ <;> rcases hz2_cases with hlo₂ | hhi₂
        · obtain ⟨hKm₁, _⟩ := hB₁ hlat₁ hlo₁
          obtain ⟨hKm₂, _⟩ := hB₂ hlat₂ hlo₂
          simp only [b_bi, hlo₁, hlo₂, ↓reduceIte] at hEq
          exact hK_inj ((hΦ_m_props m).2.1 hKm₁ hKm₂ hEq)
        · exfalso
          have hw₁ := (abs_lt.mp (hB₁ hlat₁ hlo₁).2.2).2
          have hw₂ := (abs_lt.mp (hT₂ hlat₂ hhi₂).2.2).1
          rw [hEq] at hw₁; push_cast at hw₂; linarith
        · exfalso
          have hw₁ := (abs_lt.mp (hT₁ hlat₁ hhi₁).2.2).1
          have hw₂ := (abs_lt.mp (hB₂ hlat₂ hlo₂).2.2).2
          rw [hEq] at hw₁; push_cast at hw₁; linarith
        · obtain ⟨hKm₁, _⟩ := hT₁ hlat₁ hhi₁
          obtain ⟨hKm₂, _⟩ := hT₂ hlat₂ hhi₂
          have hn₁ : ¬ (z₁ 2 ≤ -(15 / 16 : ℝ)) := by linarith
          have hn₂ : ¬ (z₂ 2 ≤ -(15 / 16 : ℝ)) := by linarith
          simp only [b_bi, hn₁, hn₂, hhi₁, hhi₂, ↓reduceIte] at hEq
          exact hK_inj ((hΦ_m_props (m + 1)).2.1 hKm₁ hKm₂ hEq)

  have hb_bi_open : ∀ m : ℤ, IsOpen (b_bi m '' O_bi) := by
    intro m
    let U_bot : Set R3 := {z ∈ openCube3 (9 / 8) | z 2 < -(15 / 16 : ℝ)}
    let U_top : Set R3 := {z ∈ openCube3 (9 / 8) | (15 / 16 : ℝ) < z 2}
    let U_lat : Set R3 := {z ∈ openCube3 (9 / 8) | (15 / 16 : ℝ) < max (|z 0|) (|z 1|)}
    have hO_eq : O_bi = U_bot ∪ U_top ∪ U_lat := by
      ext z
      simp only [O_bi, U_bot, U_top, U_lat, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hzc, hzno⟩
        by_cases hlat : (15 / 16 : ℝ) < max (|z 0|) (|z 1|)
        · exact Or.inr ⟨hzc, hlat⟩
        · have hz2_gt : (15 / 16 : ℝ) < |z 2| := by
            by_contra hle; apply hzno; intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
            · exact le_trans (le_max_left _ _) (not_lt.mp hlat)
            · exact le_trans (le_max_right _ _) (not_lt.mp hlat)
            · exact not_lt.mp hle
          rcases lt_abs.mp hz2_gt with hpos | hneg
          · exact Or.inl (Or.inr ⟨hzc, hpos⟩)
          · exact Or.inl (Or.inl ⟨hzc, by linarith⟩)
      · rintro ((⟨hzc, hbot⟩ | ⟨hzc, htop⟩) | ⟨hzc, hlat⟩)
        · exact ⟨hzc, fun hc => by linarith [(abs_le.mp (hc 2)).1]⟩
        · exact ⟨hzc, fun hc => by linarith [(abs_le.mp (hc 2)).2]⟩
        · exact ⟨hzc, fun hc => by linarith [max_le (hc 0) (hc 1)]⟩
    have hOpen_bot : IsOpen (b_bi m '' U_bot) := by
      have hEq : b_bi m '' U_bot = Φ_m m '' (K_m m '' U_bot) := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩
          have hle : z 2 ≤ -(15 / 16 : ℝ) := le_of_lt hz.2
          simp only [b_bi, hle, ↓reduceIte]
          exact ⟨K_m m z, ⟨z, hz, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          have hle : z 2 ≤ -(15 / 16 : ℝ) := le_of_lt hz.2
          exact ⟨z, hz, by simp [b_bi, hle]⟩
      rw [hEq]
      refine (hΦ_m_props m).2.2.1 (K_m m '' U_bot)
        ((hKm_props m).2.2.2.2 U_bot ((hOpenCube (9 / 8)).inter (isOpen_lt (hCont_coord 2) continuous_const))) ?_
      rintro _ ⟨z, ⟨hzc, hz2⟩, rfl⟩ i
      have hk0 : |kappa (z 0)| < c_mid := by rw [hAbs_kappa, ← hk98]; exact hMono_k (hzc 0)
      have hk1 : |kappa (z 1)| < c_mid := by rw [hAbs_kappa, ← hk98]; exact hMono_k (hzc 1)
      rcases abs_lt.mp (hzc 2) with ⟨hz2_lo, _⟩
      fin_cases i <;> simp only [hFin0, hFin1, hFin2, O_dehn, K_m, hMk0, hMk1, hMk2]
      · exact abs_lt.mp hk0
      · exact abs_lt.mp hk1
      · exact ⟨by linarith, by linarith⟩
    have hOpen_top : IsOpen (b_bi m '' U_top) := by
      have hEq : b_bi m '' U_top = Φ_m (m + 1) '' (K_m m '' U_top) := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩
          have hge : (15 / 16 : ℝ) ≤ z 2 := le_of_lt hz.2
          have hnlo : ¬ (z 2 ≤ -(15 / 16 : ℝ)) := by linarith
          simp only [b_bi, hnlo, hge, ↓reduceIte]
          exact ⟨K_m m z, ⟨z, hz, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          have hge : (15 / 16 : ℝ) ≤ z 2 := le_of_lt hz.2
          have hnlo : ¬ (z 2 ≤ -(15 / 16 : ℝ)) := by linarith
          exact ⟨z, hz, by simp [b_bi, hnlo, hge]⟩
      rw [hEq]
      refine (hΦ_m_props (m + 1)).2.2.1 (K_m m '' U_top)
        ((hKm_props m).2.2.2.2 U_top ((hOpenCube (9 / 8)).inter (isOpen_lt continuous_const (hCont_coord 2)))) ?_
      rintro _ ⟨z, ⟨hzc, hz2⟩, rfl⟩ i
      have hk0 : |kappa (z 0)| < c_mid := by rw [hAbs_kappa, ← hk98]; exact hMono_k (hzc 0)
      have hk1 : |kappa (z 1)| < c_mid := by rw [hAbs_kappa, ← hk98]; exact hMono_k (hzc 1)
      rcases abs_lt.mp (hzc 2) with ⟨_, hz2_hi⟩
      fin_cases i <;> simp only [hFin0, hFin1, hFin2, O_dehn, K_m, hMk0, hMk1, hMk2]
      · exact abs_lt.mp hk0
      · exact abs_lt.mp hk1
      · push_cast; exact ⟨by linarith, by linarith⟩
    have hOpen_lat : IsOpen (b_bi m '' U_lat) := by
      have hEq : b_bi m '' U_lat = h_tilde '' (K_m m '' U_lat) := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩
          have hzc : z ∈ closedCube3 (9 / 8) := fun i => le_of_lt (hz.1 i)
          rw [hb_bi_lat m z hzc (le_of_lt hz.2)]
          exact ⟨K_m m z, ⟨z, hz, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          have hzc : z ∈ closedCube3 (9 / 8) := fun i => le_of_lt (hz.1 i)
          exact ⟨z, hz, hb_bi_lat m z hzc (le_of_lt hz.2)⟩
      rw [hEq]
      exact hOpen_htilde _ ((hKm_props m).2.2.2.2 U_lat
        ((hOpenCube (9 / 8)).inter (isOpen_lt continuous_const ((hCont_coord 0).abs.max (hCont_coord 1).abs))))
    rw [hO_eq, Set.image_union, Set.image_union]
    exact (hOpen_bot.union hOpen_top).union hOpen_lat

  have hb_bi_bdry_bounds : ∀ m : ℤ, ∀ z ∈ plCubeBdry 1,
      b_bi m z ∈ U_slab2 ∧
      max (|(h_tilde_inv (b_bi m z)) 0|) (|(h_tilde_inv (b_bi m z)) 1|) ≤ c_η ∧
      4 * (m : ℝ) - 3 / 4 < (h_tilde_inv (b_bi m z)) 2 ∧
      (h_tilde_inv (b_bi m z)) 2 < 4 * (m : ℝ) + 19 / 4 := by
    intro m z hz
    have hz_Cbi : z ∈ C_bi := ⟨fun i => le_trans (hz.1 i) (by norm_num),
      fun ho => hz.2 (fun i => lt_trans (ho i) (by norm_num))⟩
    obtain ⟨hU, hL, hB, hT⟩ := hb_bi_tag m z hz_Cbi
    by_cases hlat : 15 / 16 ≤ max (|z 0|) (|z 1|)
    · obtain ⟨hinv, _⟩ := hL hlat
      rw [hinv]
      have hk0 : |kappa (z 0)| ≤ c_η := by rw [hAbs_kappa, ← hk1]; exact hMono_k.monotone (hz.1 0)
      have hk1 : |kappa (z 1)| ≤ c_η := by rw [hAbs_kappa, ← hk1]; exact hMono_k.monotone (hz.1 1)
      rcases abs_le.mp (hz.1 2) with ⟨hz2_lo, hz2_hi⟩
      exact ⟨hU, max_le hk0 hk1,
        by simp only [K_m, hMk2]; linarith,
        by simp only [K_m, hMk2]; linarith⟩
    · push_neg at hlat
      have hz2_eq : |z 2| = 1 := by
        apply le_antisymm (hz.1 2)
        by_contra hlt; apply hz.2; intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
        · exact lt_trans (lt_of_le_of_lt (le_max_left _ _) hlat) (by norm_num)
        · exact lt_trans (lt_of_le_of_lt (le_max_right _ _) hlat) (by norm_num)
        · exact not_le.mp hlt
      rcases eq_or_eq_neg_of_abs_eq hz2_eq with hz2_pos | hz2_neg
      · obtain ⟨_, hm_lt, hw2⟩ := hT hlat (by linarith)
        rcases abs_lt.mp hw2 with ⟨hw_lo, hw_hi⟩
        push_cast at hw_lo hw_hi
        exact ⟨hU, le_of_lt (lt_trans hm_lt hc_in_lt_η), by linarith, by linarith⟩
      · obtain ⟨_, hm_lt, hw2⟩ := hB hlat (by linarith)
        rcases abs_lt.mp hw2 with ⟨hw_lo, hw_hi⟩
        exact ⟨hU, le_of_lt (lt_trans hm_lt hc_in_lt_η), by linarith, by linarith⟩

  have hb_bi_ray : ∀ m : ℤ, ∃ γ : ℝ → R3,
      Continuous γ ∧
      (∀ t : ℝ, 0 ≤ t → γ t ∉ b_bi m '' plCubeBdry 1) ∧
      γ 0 ∈ b_bi m '' (openCube3 (9 / 8) \ closedCube3 1) ∧
      ∀ R : ℝ, ∃ t : ℝ, 0 ≤ t ∧ R ≤ ‖γ t‖ := by
    intro m
    let γ : ℝ → R3 := fun t =>
      h_tilde (BraidClosure.mkR3 (kappa (17 / 16) + t) 0 (4 * (m : ℝ) + 2))
    refine ⟨γ, ?_, ?_, ?_, ?_⟩
    · exact hCont_htilde.comp (hCont_mkR3 _ _ _ (continuous_const.add continuous_id)
        continuous_const continuous_const)
    · rintro t ht ⟨z, hz, hEq⟩
      have hbd := hb_bi_bdry_bounds m z hz
      have hinv : h_tilde_inv (γ t) = BraidClosure.mkR3 (kappa (17 / 16) + t) 0 (4 * (m : ℝ) + 2) :=
        hLeft_htilde _
      have h0_eq : (h_tilde_inv (b_bi m z)) 0 = kappa (17 / 16) + t := by
        rw [hEq, hinv]; exact hMk0 _ _ _
      have hk_gt : c_η < kappa (17 / 16) := by rw [← hk1]; exact hMono_k (by norm_num)
      have hle_η : |(h_tilde_inv (b_bi m z)) 0| ≤ c_η := le_trans (le_max_left _ _) hbd.2.1
      have : kappa (17 / 16) + t ≤ |(h_tilde_inv (b_bi m z)) 0| := by
        rw [h0_eq]; exact le_abs_self _
      linarith
    · let z₀ : R3 := BraidClosure.mkR3 (17 / 16) 0 0
      have hz₀_open : z₀ ∈ openCube3 (9 / 8) := by
        intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, z₀, hMk0, hMk1, hMk2] <;> norm_num
      have hz₀_not1 : z₀ ∉ closedCube3 1 := by
        intro hc; have h0 := hc 0; simp only [z₀, hMk0] at h0; norm_num at h0
      refine ⟨z₀, ⟨hz₀_open, hz₀_not1⟩, ?_⟩
      have hz₀_c98 : z₀ ∈ closedCube3 (9 / 8) := fun i => le_of_lt (hz₀_open i)
      have hz₀_lat : (15 / 16 : ℝ) ≤ max (|z₀ 0|) (|z₀ 1|) := by
        simp only [z₀, hMk0, hMk1]; norm_num
      rw [hb_bi_lat m z₀ hz₀_c98 hz₀_lat]
      dsimp [γ, h_tilde]
      congr 2; ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, K_m, z₀, hMk0, hMk1, hMk2, hk0] <;> ring
    · intro R
      obtain ⟨M, hM0, hCoerc⟩ := hCoercive_h R
      let t : ℝ := max 0 (M + 1 - kappa (17 / 16))
      refine ⟨t, le_max_left _ _, ?_⟩
      apply hCoerc
      have hge : M + 1 ≤ kappa (17 / 16) + t := by dsimp [t]; linarith [le_max_right 0 (M + 1 - kappa (17 / 16))]
      have h0 : |(psiVert (BraidClosure.mkR3 (kappa (17 / 16) + t) 0 (4 * (m : ℝ) + 2))) 0| ≤
          ‖psiVert (BraidClosure.mkR3 (kappa (17 / 16) + t) 0 (4 * (m : ℝ) + 2))‖ :=
        hCoord_le_norm _ 0
      have h0_val : (psiVert (BraidClosure.mkR3 (kappa (17 / 16) + t) 0 (4 * (m : ℝ) + 2))) 0 =
          kappa (17 / 16) + t := rfl
      rw [h0_val] at h0
      linarith [le_abs_self (kappa (17 / 16) + t)]

  let hRegion_ex : ∀ m : ℤ, ∃ (W_ball : Set R3) (cells_B : List PolyCell3),
      IsCompact W_ball ∧
      IsPolyCellPartition W_ball cells_B ∧
      W_ball \ interior W_ball = b_bi m '' plCubeBdry 1 ∧
      b_bi m '' (openCube3 1 \ closedCube3 (15 / 16)) ⊆ interior W_ball ∧
      Disjoint W_ball (b_bi m '' (openCube3 (9 / 8) \ closedCube3 1)) ∧
      (∀ E : Set R3, IsPreconnected E → Disjoint E (b_bi m '' plCubeBdry 1) →
        (∀ R : ℝ, ∃ y ∈ E, R ≤ ‖y‖) → Disjoint E W_ball) := fun m =>
    bicollared_poly_sphere_enclosed_region (b_bi m)
      (hb_bi_PA m).1 (hb_bi_inj m) (hb_bi_open m) (hb_bi_ray m)

  let W_m_raw : ℤ → Set R3 := fun m => Classical.choose (hRegion_ex m)
  let cells_Bm_raw : ℤ → List PolyCell3 := fun m => Classical.choose (Classical.choose_spec (hRegion_ex m))
  have hW_m_spec_raw : ∀ m : ℤ,
      IsCompact (W_m_raw m) ∧
      IsPolyCellPartition (W_m_raw m) (cells_Bm_raw m) ∧
      W_m_raw m \ interior (W_m_raw m) = b_bi m '' plCubeBdry 1 ∧
      b_bi m '' (openCube3 1 \ closedCube3 (15 / 16)) ⊆ interior (W_m_raw m) ∧
      Disjoint (W_m_raw m) (b_bi m '' (openCube3 (9 / 8) \ closedCube3 1)) ∧
      (∀ E : Set R3, IsPreconnected E → Disjoint E (b_bi m '' plCubeBdry 1) →
        (∀ R : ℝ, ∃ y ∈ E, R ≤ ‖y‖) → Disjoint E (W_m_raw m)) :=
    fun m => Classical.choose_spec (Classical.choose_spec (hRegion_ex m))

  have hBdry1_sub_Cbi : plCubeBdry 1 ⊆ C_bi :=
    fun z hz => ⟨fun i => le_trans (hz.1 i) (by norm_num),
      fun ho => hz.2 (fun i => lt_trans (ho i) (by norm_num))⟩
  let hFill_ex : ∀ m : ℤ, ∃ G_cube : R3 → R3,
      IsPiecewiseAffineMapOn (closedCube3 1) G_cube ∧
      Set.InjOn G_cube (closedCube3 1) ∧
      G_cube '' closedCube3 1 = W_m_raw m ∧
      (∀ x ∈ plCubeBdry 1, G_cube x = b_bi m x) := fun m =>
    alexander_pl_schoenflies_ball_fill (W_m_raw m) (cells_Bm_raw m) (b_bi m)
      (hW_m_spec_raw m).1 (hW_m_spec_raw m).2.1 (hb_bi_PA m).2
      ((hb_bi_inj m).mono hBdry1_sub_Cbi)
      (hW_m_spec_raw m).2.2.1.symm
  let G_cube_raw : ℤ → R3 → R3 := fun m => Classical.choose (hFill_ex m)
  have hG_cube_spec_raw : ∀ m : ℤ,
      IsPiecewiseAffineMapOn (closedCube3 1) (G_cube_raw m) ∧
      Set.InjOn (G_cube_raw m) (closedCube3 1) ∧
      G_cube_raw m '' closedCube3 1 = W_m_raw m ∧
      (∀ x ∈ plCubeBdry 1, G_cube_raw m x = b_bi m x) :=
    fun m => Classical.choose_spec (hFill_ex m)

  obtain ⟨W_m, cells_Bm, G_cube, hW_m_spec, hG_cube_spec⟩ :
      ∃ (W_m : ℤ → Set R3) (cells_Bm : ℤ → List PolyCell3) (G_cube : ℤ → R3 → R3),
        (∀ m : ℤ,
          IsCompact (W_m m) ∧
          IsPolyCellPartition (W_m m) (cells_Bm m) ∧
          W_m m \ interior (W_m m) = b_bi m '' plCubeBdry 1 ∧
          b_bi m '' (openCube3 1 \ closedCube3 (15 / 16)) ⊆ interior (W_m m) ∧
          Disjoint (W_m m) (b_bi m '' (openCube3 (9 / 8) \ closedCube3 1)) ∧
          (∀ E : Set R3, IsPreconnected E → Disjoint E (b_bi m '' plCubeBdry 1) →
            (∀ R : ℝ, ∃ y ∈ E, R ≤ ‖y‖) → Disjoint E (W_m m))) ∧
        (∀ m : ℤ,
          IsPiecewiseAffineMapOn (closedCube3 1) (G_cube m) ∧
          Set.InjOn (G_cube m) (closedCube3 1) ∧
          G_cube m '' closedCube3 1 = W_m m ∧
          (∀ x ∈ plCubeBdry 1, G_cube m x = b_bi m x)) :=
    ⟨W_m_raw, cells_Bm_raw, G_cube_raw, hW_m_spec_raw, hG_cube_spec_raw⟩
  clear hG_cube_spec_raw G_cube_raw hFill_ex hBdry1_sub_Cbi
    hW_m_spec_raw cells_Bm_raw W_m_raw hRegion_ex
    hb_bi_ray hb_bi_open O_bi hb_bi_inj hb_bi_PA
  have hG_open_eq : ∀ m : ℤ, G_cube m '' openCube3 1 = interior (W_m m) := by
    intro m
    obtain ⟨_, hInjG, hImgG, hBdryG⟩ := hG_cube_spec m
    have hBdryW := (hW_m_spec m).2.2.1
    have hSub1 : openCube3 1 ⊆ closedCube3 1 := fun z hz i => le_of_lt (hz i)
    ext y
    constructor
    · rintro ⟨z, hz_open, rfl⟩
      have hyW : G_cube m z ∈ W_m m := by rw [← hImgG]; exact ⟨z, hSub1 hz_open, rfl⟩
      by_contra hn_int
      have hyB : G_cube m z ∈ b_bi m '' plCubeBdry 1 := by rw [← hBdryW]; exact ⟨hyW, hn_int⟩
      rcases hyB with ⟨z', hz'_bdry, hEqB⟩
      rw [← hBdryG z' hz'_bdry] at hEqB
      have hzz' : z = z' := hInjG (hSub1 hz_open) hz'_bdry.1 hEqB.symm
      exact hz'_bdry.2 (hzz' ▸ hz_open)
    · intro hy_int
      have hyW : y ∈ W_m m := interior_subset hy_int
      rw [← hImgG] at hyW
      rcases hyW with ⟨z, hzc, rfl⟩
      by_cases hzo : z ∈ openCube3 1
      · exact ⟨z, hzo, rfl⟩
      · exfalso
        have hz_bdry : z ∈ plCubeBdry 1 := ⟨hzc, hzo⟩
        have hy_diff : G_cube m z ∈ W_m m \ interior (W_m m) := by
          rw [hBdryW, hBdryG z hz_bdry]; exact ⟨z, hz_bdry, rfl⟩
        exact hy_diff.2 hy_int

  have hW_m_bounds : ∀ m : ℤ,
      (∀ y ∈ W_m m,
        y ∈ U_slab2 ∧
        max (|(h_tilde_inv y) 0|) (|(h_tilde_inv y) 1|) ≤ c_η ∧
        4 * (m : ℝ) - 3 / 4 < (h_tilde_inv y) 2 ∧
        (h_tilde_inv y) 2 < 4 * (m : ℝ) + 19 / 4) ∧
      (∀ y ∈ interior (W_m m),
        max (|(h_tilde_inv y) 0|) (|(h_tilde_inv y) 1|) < c_η) := by
    intro m
    have hDisjHalf : ∀ (i : Fin 3) (sgn c_cut : ℝ), (sgn = 1 ∨ sgn = -1) →
        (∀ z ∈ plCubeBdry 1, sgn * (h_inv (b_bi m z)) i < c_cut) →
        ∀ y ∈ W_m m, sgn * (h_inv y) i < c_cut := by
      intro i sgn c_cut hsgn hBdryLt y hyW
      let H_set : Set R3 := {x : R3 | c_cut ≤ sgn * x i}
      have hConv : Convex ℝ H_set := by
        intro x₁ hx₁ x₂ hx₂ α β hα hβ hαβ
        change c_cut ≤ sgn * (α * x₁ i + β * x₂ i)
        calc c_cut = (α + β) * c_cut := by rw [hαβ, one_mul]
          _ = α * c_cut + β * c_cut := by ring
          _ ≤ α * (sgn * x₁ i) + β * (sgn * x₂ i) :=
            add_le_add (mul_le_mul_of_nonneg_left hx₁ hα) (mul_le_mul_of_nonneg_left hx₂ hβ)
          _ = sgn * (α * x₁ i + β * x₂ i) := by ring
      have hPre : IsPreconnected (h '' H_set) := hConv.isPreconnected.image h hCont_h.continuousOn
      have hDisjB : Disjoint (h '' H_set) (b_bi m '' plCubeBdry 1) := by
        rw [Set.disjoint_left]
        rintro _ ⟨x, hxH, rfl⟩ ⟨z, hzB, hEq⟩
        have hx_eq : x = h_inv (b_bi m z) := by rw [hEq, hLeft_h]
        have hlt := hBdryLt z hzB
        rw [← hx_eq] at hlt
        exact not_lt.mpr hxH hlt
      have hUnbd : ∀ R : ℝ, ∃ y' ∈ h '' H_set, R ≤ ‖y'‖ := by
        intro R
        obtain ⟨M, hM0, hCoerc⟩ := hCoercive_h R
        let L : ℝ := max (|c_cut| + 1) (M + 1)
        let x_far : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i then sgn * L else 0)
        have hx_xi : x_far i = sgn * L := by change (if i = i then sgn * L else 0) = sgn * L; simp
        have hx_H : x_far ∈ H_set := by
          change c_cut ≤ sgn * x_far i
          rw [hx_xi]
          have hsgn2 : sgn * (sgn * L) = L := by rcases hsgn with rfl | rfl <;> ring
          rw [hsgn2]
          exact le_trans (le_trans (le_abs_self c_cut) (by linarith)) (le_max_left _ _)
        have hx_norm : M ≤ ‖x_far‖ := by
          have h1 : |x_far i| ≤ ‖x_far‖ := hCoord_le_norm x_far i
          rw [hx_xi, abs_mul] at h1
          have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          rw [hsgn_abs, one_mul] at h1
          have hL_pos : 0 ≤ L := le_trans (by linarith) (le_max_right (|c_cut| + 1) (M + 1))
          rw [abs_of_nonneg hL_pos] at h1
          exact le_trans (le_trans (by linarith) (le_max_right _ _)) h1
        exact ⟨h x_far, ⟨x_far, hx_H, rfl⟩, hCoerc x_far hx_norm⟩
      have hDisjW := (hW_m_spec m).2.2.2.2.2 (h '' H_set) hPre hDisjB hUnbd
      by_contra hge
      have hx_H : h_inv y ∈ H_set := not_lt.mp hge
      exact Set.disjoint_left.mp hDisjW ⟨h_inv y, hx_H, hRight_h y⟩ hyW
    have hDisjHalfOpen : ∀ (i : Fin 3) (sgn c_cut : ℝ), (sgn = 1 ∨ sgn = -1) →
        (∀ z ∈ plCubeBdry 1, sgn * (h_inv (b_bi m z)) i ≤ c_cut) →
        ∀ y ∈ W_m m, sgn * (h_inv y) i ≤ c_cut := by
      intro i sgn c_cut hsgn hBdryLe y hyW
      by_contra hgt
      push_neg at hgt
      let mid : ℝ := (c_cut + sgn * (h_inv y) i) / 2
      have hlt : sgn * (h_inv y) i < mid :=
        hDisjHalf i sgn mid hsgn (fun z hz => lt_of_le_of_lt (hBdryLe z hz) (by dsimp [mid]; linarith)) y hyW
      dsimp [mid] at hlt; linarith
    have hBdryCoord : ∀ z ∈ plCubeBdry 1,
        |(h_inv (b_bi m z)) 0| ≤ c_η ∧
        |(h_inv (b_bi m z)) 1| ≤ c_η ∧
        tau1 (4 * (m : ℝ) - 3 / 4) < (h_inv (b_bi m z)) 2 ∧
        (h_inv (b_bi m z)) 2 < tau1 (4 * (m : ℝ) + 19 / 4) := by
      intro z hz
      obtain ⟨hU, hmax, hw_lo, hw_hi⟩ := hb_bi_bdry_bounds m z hz
      have hpsi : psiVert (h_tilde_inv (b_bi m z)) = h_inv (b_bi m z) :=
        hRight_psiVert (h_inv (b_bi m z)) hU
      have h0 : (h_inv (b_bi m z)) 0 = (h_tilde_inv (b_bi m z)) 0 := by
        rw [← hpsi]; simp [psiVert, BraidClosure.mkR3]
      have h1 : (h_inv (b_bi m z)) 1 = (h_tilde_inv (b_bi m z)) 1 := by
        rw [← hpsi]; simp [psiVert, BraidClosure.mkR3]
      have h2 : (h_inv (b_bi m z)) 2 = tau1 ((h_tilde_inv (b_bi m z)) 2) := by
        rw [← hpsi]; simp [psiVert, BraidClosure.mkR3]
      exact ⟨h0 ▸ le_trans (le_max_left _ _) hmax,
             h1 ▸ le_trans (le_max_right _ _) hmax,
             h2 ▸ hMono_tau1 hw_lo,
             h2 ▸ hMono_tau1 hw_hi⟩
    have hAllW : ∀ y ∈ W_m m,
        y ∈ U_slab2 ∧
        max (|(h_tilde_inv y) 0|) (|(h_tilde_inv y) 1|) ≤ c_η ∧
        4 * (m : ℝ) - 3 / 4 < (h_tilde_inv y) 2 ∧
        (h_tilde_inv y) 2 < 4 * (m : ℝ) + 19 / 4 := by
      intro y hyW
      have hx0_pos : (h_inv y) 0 ≤ c_η := by
        simpa using hDisjHalfOpen 0 1 c_η (Or.inl rfl)
          (fun z hz => by linarith [(abs_le.mp (hBdryCoord z hz).1).2]) y hyW
      have hx0_neg : -(h_inv y) 0 ≤ c_η := by
        simpa using hDisjHalfOpen 0 (-1) c_η (Or.inr rfl)
          (fun z hz => by linarith [(abs_le.mp (hBdryCoord z hz).1).1]) y hyW
      have hx1_pos : (h_inv y) 1 ≤ c_η := by
        simpa using hDisjHalfOpen 1 1 c_η (Or.inl rfl)
          (fun z hz => by linarith [(abs_le.mp (hBdryCoord z hz).2.1).2]) y hyW
      have hx1_neg : -(h_inv y) 1 ≤ c_η := by
        simpa using hDisjHalfOpen 1 (-1) c_η (Or.inr rfl)
          (fun z hz => by linarith [(abs_le.mp (hBdryCoord z hz).2.1).1]) y hyW
      have hx2_hi : (h_inv y) 2 < tau1 (4 * (m : ℝ) + 19 / 4) := by
        simpa using hDisjHalf 2 1 (tau1 (4 * (m : ℝ) + 19 / 4)) (Or.inl rfl)
          (fun z hz => by simpa using (hBdryCoord z hz).2.2.2) y hyW
      have hx2_lo' : -(h_inv y) 2 < -tau1 (4 * (m : ℝ) - 3 / 4) := by
        simpa using hDisjHalf 2 (-1) (-tau1 (4 * (m : ℝ) - 3 / 4)) (Or.inr rfl)
          (fun z hz => by linarith [(hBdryCoord z hz).2.2.1]) y hyW
      have hx2_lo : tau1 (4 * (m : ℝ) - 3 / 4) < (h_inv y) 2 := by linarith
      have hyU : y ∈ U_slab2 := by
        change |(h_inv y) 2| < 2
        have hlo2 : -2 < tau1 (4 * (m : ℝ) - 3 / 4) := (abs_lt.mp (hTau1_abs_lt2 _)).1
        have hhi2 : tau1 (4 * (m : ℝ) + 19 / 4) < 2 := (abs_lt.mp (hTau1_abs_lt2 _)).2
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have htau_inv_eq : (h_tilde_inv y) 2 = tau1Inv ((h_inv y) 2) := by
        simp [h_tilde_inv, psiVertInv, BraidClosure.mkR3]
      have hw2_lo : 4 * (m : ℝ) - 3 / 4 < (h_tilde_inv y) 2 := by
        by_contra hle; push_neg at hle
        have := hMono_tau1.monotone hle
        rw [htau_inv_eq, hRight_tau1 _ (abs_lt.mp hyU)] at this
        linarith
      have hw2_hi : (h_tilde_inv y) 2 < 4 * (m : ℝ) + 19 / 4 := by
        by_contra hge; push_neg at hge
        have := hMono_tau1.monotone hge
        rw [htau_inv_eq, hRight_tau1 _ (abs_lt.mp hyU)] at this
        linarith
      refine ⟨hyU, ?_, hw2_lo, hw2_hi⟩
      simp only [h_tilde_inv, psiVertInv, hMk0, hMk1]
      exact max_le (abs_le.mpr ⟨by linarith, hx0_pos⟩) (abs_le.mpr ⟨by linarith, hx1_pos⟩)
    refine ⟨hAllW, ?_⟩
    intro y hy_int
    have hOpenImg : IsOpen (h_inv '' interior (W_m m)) :=
      homeo_h.symm.isOpenMap _ isOpen_interior
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpenImg (h_inv y) ⟨y, hy_int, rfl⟩
    have hCoordStrict : ∀ idx : Fin 3,
        (∀ w ∈ W_m m, |(h_inv w) idx| ≤ c_η) → |(h_inv y) idx| < c_η := by
      intro idx hLeW
      let v : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = idx then ε / 4 else 0)
      have hv_norm : ‖v‖ < ε := by
        have hv_le : ‖v‖ ≤ 2 * (ε / 4) := by
          refine hNorm_le_two_sup v (ε / 4) (by linarith) (fun j => ?_)
          change |if j = idx then ε / 4 else 0| ≤ ε / 4
          split_ifs
          · rw [abs_of_pos (by linarith)]
          · rw [abs_zero]; linarith
        linarith
      have hp_mem : h_inv y + v ∈ h_inv '' interior (W_m m) :=
        hBall (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm)
      have hm_mem : h_inv y - v ∈ h_inv '' interior (W_m m) :=
        hBall (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm)
      rcases hp_mem with ⟨yp, hyp_int, hyp_eq⟩
      rcases hm_mem with ⟨ym, hym_int, hym_eq⟩
      have hp_le := hLeW yp (interior_subset hyp_int)
      have hm_le := hLeW ym (interior_subset hym_int)
      have hvi : v idx = ε / 4 := by change (if idx = idx then ε / 4 else 0) = ε / 4; simp
      have heqp : (h_inv yp) idx = (h_inv y) idx + ε / 4 := by
        rw [hyp_eq]; change (h_inv y) idx + v idx = _; rw [hvi]
      have heqm : (h_inv ym) idx = (h_inv y) idx - ε / 4 := by
        rw [hym_eq]; change (h_inv y) idx - v idx = _; rw [hvi]
      exact abs_lt.mpr ⟨by linarith [(abs_le.mp hm_le).1], by linarith [(abs_le.mp hp_le).2]⟩
    have h0_lt : |(h_inv y) 0| < c_η := hCoordStrict 0 (fun w hw => by
      have := (hAllW w hw).2.1; simp only [h_tilde_inv, psiVertInv, hMk0, hMk1] at this
      exact le_trans (le_max_left _ _) this)
    have h1_lt : |(h_inv y) 1| < c_η := hCoordStrict 1 (fun w hw => by
      have := (hAllW w hw).2.1; simp only [h_tilde_inv, psiVertInv, hMk0, hMk1] at this
      exact le_trans (le_max_right _ _) this)
    simp only [h_tilde_inv, psiVertInv, hMk0, hMk1]
    exact max_lt h0_lt h1_lt


  
  
  
  let F_2_raw : R3 → R3 := fun u =>
    if c_η ≤ max (|u 0|) (|u 1|) then h_tilde u
    else
      let m : ℤ := Int.floor ((u 2 + 1 / 8) / 4)
      if u 2 ≤ 4 * (m : ℝ) + 1 / 8 then Φ_m m u
      else G_cube m (K_m_inv m u)

  let C_out : Set R3 := {u : R3 | c_η ≤ max (|u 0|) (|u 1|)}
  let C_in_cyl : Set R3 := {u : R3 | max (|u 0|) (|u 1|) < c_η}
  let D_m : ℤ → Set R3 := fun m =>
    closedBox3 (BraidClosure.mkR3 (-c_η) (-c_η) (4 * (m : ℝ) - 1 / 8))
               (BraidClosure.mkR3 c_η c_η (4 * (m : ℝ) + 1 / 8))
  let S_fill : ℤ → Set R3 := fun m =>
    closedBox3 (BraidClosure.mkR3 (-c_η) (-c_η) (4 * (m : ℝ) + 1 / 8))
               (BraidClosure.mkR3 c_η c_η (4 * ((m + 1 : ℤ) : ℝ) - 1 / 8))

  have hDm_sub_Bdehn : ∀ m : ℤ, D_m m ⊆ B_dehn m := by
    intro m u hu i
    have hi := hu i
    fin_cases i <;> simp only [hFin0, hFin1, hFin2, D_m, B_dehn, hMk0, hMk1, hMk2] at hi ⊢ <;>
      exact ⟨by linarith, by linarith⟩

  have hKmInv_Sfill : ∀ m : ℤ, ∀ u ∈ S_fill m, K_m_inv m u ∈ closedCube3 1 := by
    intro m u hu i
    have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
    simp only [S_fill, hMk0, hMk1, hMk2] at h0 h1 h2
    push_cast at h2
    fin_cases i <;> simp only [hFin0, hFin1, hFin2, K_m_inv, hMk0, hMk1, hMk2]
    · have hk : |kappa (kappaInv (u 0))| ≤ kappa 1 := by rw [hRk, hk1]; exact abs_le.mpr h0
      exact ((hAbs_k 1 (by norm_num) _).1).mp hk
    · have hk : |kappa (kappaInv (u 1))| ≤ kappa 1 := by rw [hRk, hk1]; exact abs_le.mpr h1
      exact ((hAbs_k 1 (by norm_num) _).1).mp hk
    · exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hKmInv_Sopen : ∀ m : ℤ, ∀ u : R3,
      max (|u 0|) (|u 1|) < c_η →
      4 * (m : ℝ) + 1 / 8 < u 2 → u 2 < 4 * ((m + 1 : ℤ) : ℝ) - 1 / 8 →
      K_m_inv m u ∈ openCube3 1 := by
    intro m u hmax hlo hhi i
    push_cast at hhi
    fin_cases i <;> simp only [hFin0, hFin1, hFin2, K_m_inv, hMk0, hMk1, hMk2]
    · have hk : |kappa (kappaInv (u 0))| < kappa 1 := by
        rw [hRk, hk1]; exact lt_of_le_of_lt (le_max_left _ _) hmax
      exact ((hAbs_k 1 (by norm_num) _).2.1).mp hk
    · have hk : |kappa (kappaInv (u 1))| < kappa 1 := by
        rw [hRk, hk1]; exact lt_of_le_of_lt (le_max_right _ _) hmax
      exact ((hAbs_k 1 (by norm_num) _).2.1).mp hk
    · exact abs_lt.mpr ⟨by linarith, by linarith⟩

  have hF2_in_branch_raw : ∀ u : R3, max (|u 0|) (|u 1|) < c_η →
      let m : ℤ := Int.floor ((u 2 + 1 / 8) / 4)
      (u 2 ≤ 4 * (m : ℝ) + 1 / 8 → F_2_raw u = Φ_m m u) ∧
      (4 * (m : ℝ) + 1 / 8 < u 2 → F_2_raw u = G_cube m (K_m_inv m u)) := by
    intro u hu
    have hn_lat : ¬ (c_η ≤ max (|u 0|) (|u 1|)) := not_le.mpr hu
    refine ⟨fun hle => ?_, fun hgt => ?_⟩
    · dsimp only [F_2_raw]; rw [if_neg hn_lat, if_pos hle]
    · dsimp only [F_2_raw]; rw [if_neg hn_lat, if_neg (not_le.mpr hgt)]

  have hF2_on_Cout_raw : Set.EqOn F_2_raw h_tilde C_out := by
    intro u hu; dsimp [F_2_raw]; simp [show c_η ≤ max (|u 0|) (|u 1|) from hu]

  have hF2_on_Dm_raw : ∀ m : ℤ, Set.EqOn F_2_raw (Φ_m m) (D_m m) := by
    intro m u hu
    by_cases hlat : c_η ≤ max (|u 0|) (|u 1|)
    · dsimp [F_2_raw]; simp only [hlat, ↓reduceIte]
      exact ((hΦ_m_props m).2.2.2.1 u (hDm_sub_Bdehn m hu) (le_trans (le_of_lt hc_in_lt_η) hlat)).symm
    · have hu2 := hu 2; simp only [D_m, hMk2] at hu2
      have hfl : Int.floor ((u 2 + 1 / 8) / 4) = m := by
        rw [Int.floor_eq_iff]; exact ⟨by linarith, by linarith⟩
      dsimp only [F_2_raw]; rw [if_neg hlat, hfl, if_pos hu2.2]

  have hF2_on_Sfill_raw : ∀ m : ℤ, Set.EqOn F_2_raw (fun u => G_cube m (K_m_inv m u)) (S_fill m) := by
    intro m u hu
    have hz_c1 : K_m_inv m u ∈ closedCube3 1 := hKmInv_Sfill m u hu
    by_cases hlat : c_η ≤ max (|u 0|) (|u 1|)
    · have h0 := hu 0; have h1 := hu 1
      simp only [S_fill, hMk0, hMk1] at h0 h1
      have hu_max_le : max (|u 0|) (|u 1|) ≤ c_η :=
        max_le (abs_le.mpr h0) (abs_le.mpr h1)
      have hu_max_eq : max (|u 0|) (|u 1|) = c_η := le_antisymm hu_max_le hlat
      have hz_max_eq : max (|(K_m_inv m u) 0|) (|(K_m_inv m u) 1|) = 1 := by
        rcases max_choice (|u 0|) (|u 1|) with h0' | h1'
        · rw [h0'] at hu_max_eq
          have hz0 : |(K_m_inv m u) 0| = 1 := by
            simp only [K_m_inv, hMk0]
            exact ((hAbs_k 1 (by norm_num) _).2.2).mp (by rw [hRk, hk1, hu_max_eq])
          exact le_antisymm (max_le (hz_c1 0) (hz_c1 1)) (hz0 ▸ le_max_left _ _)
        · rw [h1'] at hu_max_eq
          have hz1 : |(K_m_inv m u) 1| = 1 := by
            simp only [K_m_inv, hMk1]
            exact ((hAbs_k 1 (by norm_num) _).2.2).mp (by rw [hRk, hk1, hu_max_eq])
          exact le_antisymm (max_le (hz_c1 0) (hz_c1 1)) (hz1 ▸ le_max_right _ _)
      have hz_bdry : K_m_inv m u ∈ plCubeBdry 1 := ⟨hz_c1, fun ho => by
        linarith [max_lt (ho 0) (ho 1)]⟩
      have hz_c98 : K_m_inv m u ∈ closedCube3 (9 / 8) := fun i => le_trans (hz_c1 i) (by norm_num)
      dsimp only [F_2_raw]; rw [if_pos hlat]
      rw [(hG_cube_spec m).2.2.2 _ hz_bdry,
          hb_bi_lat m _ hz_c98 (by linarith), (hKm_props m).2.2.2.1 u]
    · have hu2 := hu 2; simp only [S_fill, hMk2] at hu2
      rcases eq_or_lt_of_le hu2.1 with hbot | hgt_bot
      · have hfl : Int.floor ((u 2 + 1 / 8) / 4) = m := by
          rw [← hbot, Int.floor_eq_iff]; exact ⟨by linarith, by linarith⟩
        have hz2_eq : (K_m_inv m u) 2 = -1 := by
          simp only [K_m_inv, hMk2, ← hbot]; ring
        have hz_bdry : K_m_inv m u ∈ plCubeBdry 1 :=
          ⟨hz_c1, fun ho => by linarith [(abs_lt.mp (ho 2)).1]⟩
        dsimp only [F_2_raw]; rw [if_neg hlat, hfl, if_pos (le_of_eq hbot.symm)]
        rw [(hG_cube_spec m).2.2.2 _ hz_bdry]
        dsimp only [b_bi]
        rw [if_pos (by linarith : (K_m_inv m u) 2 ≤ -(15 / 16 : ℝ)), (hKm_props m).2.2.2.1 u]
      · rcases eq_or_lt_of_le hu2.2 with htop | hlt_top
        · have hfl : Int.floor ((u 2 + 1 / 8) / 4) = m + 1 := by
            rw [htop, Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
          have hz2_eq : (K_m_inv m u) 2 = 1 := by
            simp only [K_m_inv, hMk2, htop]; push_cast; ring
          have hz_bdry : K_m_inv m u ∈ plCubeBdry 1 :=
            ⟨hz_c1, fun ho => by linarith [(abs_lt.mp (ho 2)).2]⟩
          have hu2_le : u 2 ≤ 4 * ((m + 1 : ℤ) : ℝ) + 1 / 8 := by rw [htop]; linarith
          dsimp only [F_2_raw]; rw [if_neg hlat, hfl, if_pos hu2_le]
          rw [(hG_cube_spec m).2.2.2 _ hz_bdry]
          dsimp only [b_bi]
          rw [if_neg (by linarith : ¬ ((K_m_inv m u) 2 ≤ -(15 / 16 : ℝ))),
              if_pos (by linarith : (15 / 16 : ℝ) ≤ (K_m_inv m u) 2),
              (hKm_props m).2.2.2.1 u]
        · have hfl : Int.floor ((u 2 + 1 / 8) / 4) = m := by
            rw [Int.floor_eq_iff]; push_cast at hlt_top; exact ⟨by linarith, by linarith⟩
          have hn_le : ¬ (u 2 ≤ 4 * (m : ℝ) + 1 / 8) := not_le.mpr hgt_bot
          dsimp only [F_2_raw]; rw [if_neg hlat, hfl, if_neg hn_le]

  obtain ⟨F_2, hF2_in_branch, hF2_on_Cout, hF2_on_Dm, hF2_on_Sfill⟩ :
      ∃ F_2 : R3 → R3,
        (∀ u : R3, max (|u 0|) (|u 1|) < c_η →
          let m : ℤ := Int.floor ((u 2 + 1 / 8) / 4)
          (u 2 ≤ 4 * (m : ℝ) + 1 / 8 → F_2 u = Φ_m m u) ∧
          (4 * (m : ℝ) + 1 / 8 < u 2 → F_2 u = G_cube m (K_m_inv m u))) ∧
        Set.EqOn F_2 h_tilde C_out ∧
        (∀ m : ℤ, Set.EqOn F_2 (Φ_m m) (D_m m)) ∧
        (∀ m : ℤ, Set.EqOn F_2 (fun u => G_cube m (K_m_inv m u)) (S_fill m)) :=
    ⟨F_2_raw, hF2_in_branch_raw, hF2_on_Cout_raw, hF2_on_Dm_raw, hF2_on_Sfill_raw⟩
  clear hF2_on_Sfill_raw hF2_on_Dm_raw hF2_on_Cout_raw hF2_in_branch_raw F_2_raw hb_bi_bdry_bounds

  have hCont_F2 : Continuous F_2 := by
    rw [continuous_iff_continuousAt]
    intro u₀
    let m₀ : ℤ := Int.floor ((u₀ 2 + 1 / 8) / 4)
    have hCl0 : IsClosed C_out := isClosed_le continuous_const ((hCont_coord 0).abs.max (hCont_coord 1).abs)
    have hC0 : ContinuousOn F_2 C_out := hCont_htilde.continuousOn.congr hF2_on_Cout
    have hCD : ∀ m : ℤ, ContinuousOn F_2 (D_m m) := fun m =>
      ((hΦ_m_props m).1.1.mono (hDm_sub_Bdehn m)).congr (hF2_on_Dm m)
    have hCS : ∀ m : ℤ, ContinuousOn F_2 (S_fill m) := fun m =>
      ((hG_cube_spec m).1.1.comp (hKm_props m).2.1.continuousOn (hKmInv_Sfill m)).congr (hF2_on_Sfill m)
    let K_5 : Set R3 := C_out ∪ (S_fill (m₀ - 1) ∪ (D_m m₀ ∪ (S_fill m₀ ∪ D_m (m₀ + 1))))
    have hCont5 : ContinuousOn F_2 K_5 :=
      hC0.union_of_isClosed
        ((hCS (m₀ - 1)).union_of_isClosed
          ((hCD m₀).union_of_isClosed
            ((hCS m₀).union_of_isClosed (hCD (m₀ + 1)) (hClosedBox _ _) (hClosedBox _ _))
            (hClosedBox _ _) ((hClosedBox _ _).union (hClosedBox _ _)))
          (hClosedBox _ _) ((hClosedBox _ _).union ((hClosedBox _ _).union (hClosedBox _ _))))
        hCl0 ((hClosedBox _ _).union ((hClosedBox _ _).union ((hClosedBox _ _).union (hClosedBox _ _))))
    let V_open : Set R3 := {u : R3 | 4 * ((m₀ - 1 : ℤ) : ℝ) + 1 / 8 < u 2 ∧ u 2 < 4 * ((m₀ + 1 : ℤ) : ℝ) + 1 / 8}
    have hOpenV : IsOpen V_open :=
      (isOpen_lt continuous_const (hCont_coord 2)).inter (isOpen_lt (hCont_coord 2) continuous_const)
    have hu₀_V : u₀ ∈ V_open := by
      have h1 := Int.floor_le ((u₀ 2 + 1 / 8) / 4)
      have h2 := Int.lt_floor_add_one ((u₀ 2 + 1 / 8) / 4)
      change 4 * ((m₀ - 1 : ℤ) : ℝ) + 1 / 8 < u₀ 2 ∧ u₀ 2 < 4 * ((m₀ + 1 : ℤ) : ℝ) + 1 / 8
      push_cast; exact ⟨by linarith, by linarith⟩
    have hSub : V_open ⊆ K_5 := by
      intro u ⟨hlo, hhi⟩
      by_cases hlat : c_η ≤ max (|u 0|) (|u 1|)
      · exact Or.inl hlat
      · push_neg at hlat
        rcases abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hlat) with ⟨h0a, h0b⟩
        rcases abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hlat) with ⟨h1a, h1b⟩
        by_cases hs1 : u 2 ≤ 4 * (m₀ : ℝ) - 1 / 8
        · refine Or.inr (Or.inl (fun i => ?_))
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, S_fill, hMk0, hMk1, hMk2]
          · exact ⟨by linarith, by linarith⟩
          · exact ⟨by linarith, by linarith⟩
          · push_cast at hlo ⊢; exact ⟨by linarith, by linarith⟩
        · by_cases hd1 : u 2 ≤ 4 * (m₀ : ℝ) + 1 / 8
          · refine Or.inr (Or.inr (Or.inl (fun i => ?_)))
            fin_cases i <;> simp only [hFin0, hFin1, hFin2, D_m, hMk0, hMk1, hMk2]
            · exact ⟨by linarith, by linarith⟩
            · exact ⟨by linarith, by linarith⟩
            · exact ⟨by linarith, hd1⟩
          · by_cases hs2 : u 2 ≤ 4 * ((m₀ + 1 : ℤ) : ℝ) - 1 / 8
            · refine Or.inr (Or.inr (Or.inr (Or.inl (fun i => ?_))))
              fin_cases i <;> simp only [hFin0, hFin1, hFin2, S_fill, hMk0, hMk1, hMk2]
              · exact ⟨by linarith, by linarith⟩
              · exact ⟨by linarith, by linarith⟩
              · exact ⟨by linarith, hs2⟩
            · refine Or.inr (Or.inr (Or.inr (Or.inr (fun i => ?_))))
              fin_cases i <;> simp only [hFin0, hFin1, hFin2, D_m, hMk0, hMk1, hMk2]
              · exact ⟨by linarith, by linarith⟩
              · exact ⟨by linarith, by linarith⟩
              · exact ⟨by linarith, le_of_lt hhi⟩
    exact (hCont5.mono hSub).continuousAt (hOpenV.mem_nhds hu₀_V)

  
  let T_m : ℤ → Set R3 := fun m =>
    {u : R3 | max (|u 0|) (|u 1|) < c_η ∧ 4 * (m : ℝ) - 1 / 8 ≤ u 2 ∧ u 2 ≤ 4 * (m : ℝ) + 1 / 8}
  let T_m_lo : ℤ → Set R3 := fun m =>
    {u : R3 | max (|u 0|) (|u 1|) < c_η ∧ 4 * (m : ℝ) - 1 / 8 ≤ u 2 ∧ u 2 < 4 * (m : ℝ) + 1 / 8}
  let T_m_hi : ℤ → Set R3 := fun m =>
    {u : R3 | max (|u 0|) (|u 1|) < c_η ∧ 4 * (m : ℝ) - 1 / 8 < u 2 ∧ u 2 ≤ 4 * (m : ℝ) + 1 / 8}

  have hDisj_Tlo_Wm : ∀ m : ℤ, Φ_m m '' T_m_lo m ⊆ (W_m m)ᶜ := by
    intro m
    have hConv : Convex ℝ (T_m_lo m) := by
      intro x hx y hy α β hα hβ hαβ
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        subst hβ1; rw [zero_smul, one_smul, zero_add]; exact hy
      · have h0 : |α * x 0 + β * y 0| < c_η :=
          hConvAbsLt _ _ c_η α β (lt_of_le_of_lt (le_max_left _ _) hx.1)
            (lt_of_le_of_lt (le_max_left _ _) hy.1) hα_pos hβ hαβ
        have h1 : |α * x 1 + β * y 1| < c_η :=
          hConvAbsLt _ _ c_η α β (lt_of_le_of_lt (le_max_right _ _) hx.1)
            (lt_of_le_of_lt (le_max_right _ _) hy.1) hα_pos hβ hαβ
        refine ⟨max_lt h0 h1, ?_, ?_⟩
        · change 4 * (m : ℝ) - 1 / 8 ≤ α * x 2 + β * y 2
          calc 4 * (m : ℝ) - 1 / 8 = (α + β) * (4 * (m : ℝ) - 1 / 8) := by rw [hαβ, one_mul]
            _ ≤ α * x 2 + β * y 2 := by nlinarith [hx.2.1, hy.2.1]
        · change α * x 2 + β * y 2 < 4 * (m : ℝ) + 1 / 8
          calc α * x 2 + β * y 2 < α * (4 * (m : ℝ) + 1 / 8) + β * (4 * (m : ℝ) + 1 / 8) :=
                add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2.2 hα_pos)
                  (mul_le_mul_of_nonneg_left (le_of_lt hy.2.2) hβ)
            _ = (α + β) * (4 * (m : ℝ) + 1 / 8) := by ring
            _ = 4 * (m : ℝ) + 1 / 8 := by rw [hαβ, one_mul]
    have hSubB : T_m_lo m ⊆ B_dehn m := by
      intro u hu i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, B_dehn, hMk0, hMk1, hMk2]
      · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_left _ _) (lt_trans hu.1 hc_η_lt_mid)))
      · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_right _ _) (lt_trans hu.1 hc_η_lt_mid)))
      · exact ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩
    have hPre : IsPreconnected (Φ_m m '' T_m_lo m) :=
      hConv.isPreconnected.image _ ((hΦ_m_props m).1.1.mono hSubB)
    have hSubUnion : Φ_m m '' T_m_lo m ⊆ (W_m m)ᶜ ∪ interior (W_m m) := by
      rintro _ ⟨u, hu, rfl⟩
      by_cases hInW : Φ_m m u ∈ W_m m
      · by_cases hInInt : Φ_m m u ∈ interior (W_m m)
        · exact Or.inr hInInt
        · exfalso
          have hInB : Φ_m m u ∈ b_bi m '' plCubeBdry 1 := by
            rw [← (hW_m_spec m).2.2.1]; exact ⟨hInW, hInInt⟩
          rcases hInB with ⟨z, hz, hEq⟩
          have hw_u := hΦ_m_in_cyl m u (hSubB hu) hu.1
          by_cases hlat_z : max (|z 0|) (|z 1|) = 1
          · have hz_lat15 : (15 / 16 : ℝ) ≤ max (|z 0|) (|z 1|) := by linarith
            have hb_eq := hb_bi_lat m z (fun i => le_trans (hz.1 i) (by norm_num)) hz_lat15
            have hw_z : max (|(h_tilde_inv (b_bi m z)) 0|) (|(h_tilde_inv (b_bi m z)) 1|) = c_η := by
              rw [hb_eq, hLeft_htilde]
              simp only [K_m, hMk0, hMk1, hAbs_kappa]
              rcases max_choice (|z 0|) (|z 1|) with h0 | h1
              · rw [h0] at hlat_z; rw [hlat_z, hk1, max_eq_left (by rw [← hk1]; exact hMono_k.monotone (hz.1 1))]
              · rw [h1] at hlat_z; rw [hlat_z, hk1, max_eq_right (by rw [← hk1]; exact hMono_k.monotone (hz.1 0))]
            rw [hEq] at hw_z; linarith [hw_u.2.1]
          · have hlat_lt1 : max (|z 0|) (|z 1|) < 1 := lt_of_le_of_ne (max_le (hz.1 0) (hz.1 1)) hlat_z
            have hz2_abs : |z 2| = 1 := by
              apply le_antisymm (hz.1 2)
              by_contra hlt; apply hz.2; intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
              · exact lt_of_le_of_lt (le_max_left _ _) hlat_lt1
              · exact lt_of_le_of_lt (le_max_right _ _) hlat_lt1
              · exact not_le.mp hlt
            rcases eq_or_eq_neg_of_abs_eq hz2_abs with hz2_pos | hz2_neg
            · by_cases hz_lat15 : (15 / 16 : ℝ) ≤ max (|z 0|) (|z 1|)
              · have hb_eq := hb_bi_lat m z (fun i => le_trans (hz.1 i) (by norm_num)) hz_lat15
                have hw2 : (h_tilde_inv (b_bi m z)) 2 = 4 * (m : ℝ) + 31 / 8 := by
                  rw [hb_eq, hLeft_htilde]; simp only [K_m, hMk2, hz2_pos]; ring
                rw [hEq] at hw2; linarith [(abs_lt.mp hw_u.2.2).2]
              · push_neg at hz_lat15
                have hz_Cbi : z ∈ C_bi := ⟨fun i => le_trans (hz.1 i) (by norm_num),
                  fun ho => by linarith [(abs_lt.mp (ho 2)).2]⟩
                have hw2 := (abs_lt.mp ((hb_bi_tag m z hz_Cbi).2.2.2 hz_lat15 (by linarith)).2.2).1
                rw [hEq] at hw2; push_cast at hw2; linarith [(abs_lt.mp hw_u.2.2).2]
            · have hz2_le : z 2 ≤ -(15 / 16 : ℝ) := by linarith
              have hb_eq : b_bi m z = Φ_m m (K_m m z) := by simp [b_bi, hz2_le]
              have hKm_B : K_m m z ∈ B_dehn m := by
                intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, B_dehn, K_m, hMk0, hMk1, hMk2]
                · exact abs_le.mp (le_trans (by rw [hAbs_kappa, ← hk1]; exact hMono_k.monotone (hz.1 0)) (le_of_lt hc_η_lt_mid))
                · exact abs_le.mp (le_trans (by rw [hAbs_kappa, ← hk1]; exact hMono_k.monotone (hz.1 1)) (le_of_lt hc_η_lt_mid))
                · rw [hz2_neg]; exact ⟨by linarith, by linarith⟩
              have hu_eq : K_m m z = u := (hΦ_m_props m).2.1 hKm_B (hSubB hu) (hb_eq ▸ hEq)
              have hu2_eq : (K_m m z) 2 = 4 * (m : ℝ) + 1 / 8 := by
                simp only [K_m, hMk2, hz2_neg]; ring
              rw [hu_eq] at hu2_eq; linarith [hu.2.2]
      · exact Or.inl hInW
    let z_test : R3 := BraidClosure.mkR3 0 0 (-(17 / 16 : ℝ))
    have hu_test : K_m m z_test ∈ T_m_lo m := by
      refine ⟨by simp only [K_m, z_test, hMk0, hMk1, hk0, abs_zero, max_self]; exact hc_η_pos, ?_, ?_⟩
      · simp only [K_m, z_test, hMk2]; linarith
      · simp only [K_m, z_test, hMk2]; linarith
    have hy_notW : Φ_m m (K_m m z_test) ∈ (W_m m)ᶜ := by
      have hb_eq : Φ_m m (K_m m z_test) = b_bi m z_test := by
        dsimp [b_bi]; rw [if_pos (by simp only [z_test, hMk2]; norm_num)]
      rw [hb_eq]
      intro hInW
      refine Set.disjoint_left.mp (hW_m_spec m).2.2.2.2.1 hInW ⟨z_test, ⟨?_, ?_⟩, rfl⟩
      · intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, z_test, hMk0, hMk1, hMk2] <;> norm_num
      · intro hc; have := hc 2; simp only [z_test, hMk2] at this; norm_num at this
    exact hPre.subset_left_of_subset_union (isOpen_compl_iff.mpr (hW_m_spec m).1.isClosed)
      isOpen_interior
      (Set.disjoint_left.mpr fun _ h1 h2 => h1 (interior_subset h2))
      hSubUnion ⟨Φ_m m (K_m m z_test), ⟨K_m m z_test, hu_test, rfl⟩, hy_notW⟩

  have hDisj_Thi_Wm : ∀ m : ℤ, Φ_m (m + 1) '' T_m_hi (m + 1) ⊆ (W_m m)ᶜ := by
    intro m
    have hConv : Convex ℝ (T_m_hi (m + 1)) := by
      intro x hx y hy α β hα hβ hαβ
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        subst hβ1; rw [zero_smul, one_smul, zero_add]; exact hy
      · have h0 : |α * x 0 + β * y 0| < c_η :=
          hConvAbsLt _ _ c_η α β (lt_of_le_of_lt (le_max_left _ _) hx.1)
            (lt_of_le_of_lt (le_max_left _ _) hy.1) hα_pos hβ hαβ
        have h1 : |α * x 1 + β * y 1| < c_η :=
          hConvAbsLt _ _ c_η α β (lt_of_le_of_lt (le_max_right _ _) hx.1)
            (lt_of_le_of_lt (le_max_right _ _) hy.1) hα_pos hβ hαβ
        refine ⟨max_lt h0 h1, ?_, ?_⟩
        · change 4 * ((m + 1 : ℤ) : ℝ) - 1 / 8 < α * x 2 + β * y 2
          calc 4 * ((m + 1 : ℤ) : ℝ) - 1 / 8 = (α + β) * (4 * ((m + 1 : ℤ) : ℝ) - 1 / 8) := by rw [hαβ, one_mul]
            _ = α * (4 * ((m + 1 : ℤ) : ℝ) - 1 / 8) + β * (4 * ((m + 1 : ℤ) : ℝ) - 1 / 8) := by ring
            _ < α * x 2 + β * y 2 :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2.1 hα_pos)
                (mul_le_mul_of_nonneg_left (le_of_lt hy.2.1) hβ)
        · change α * x 2 + β * y 2 ≤ 4 * ((m + 1 : ℤ) : ℝ) + 1 / 8
          calc α * x 2 + β * y 2 ≤ (α + β) * (4 * ((m + 1 : ℤ) : ℝ) + 1 / 8) := by nlinarith [hx.2.2, hy.2.2]
            _ = 4 * ((m + 1 : ℤ) : ℝ) + 1 / 8 := by rw [hαβ, one_mul]
    have hSubB : T_m_hi (m + 1) ⊆ B_dehn (m + 1) := by
      intro u hu i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, B_dehn, hMk0, hMk1, hMk2]
      · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_left _ _) (lt_trans hu.1 hc_η_lt_mid)))
      · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_right _ _) (lt_trans hu.1 hc_η_lt_mid)))
      · exact ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩
    have hPre : IsPreconnected (Φ_m (m + 1) '' T_m_hi (m + 1)) :=
      hConv.isPreconnected.image _ ((hΦ_m_props (m + 1)).1.1.mono hSubB)
    have hSubUnion : Φ_m (m + 1) '' T_m_hi (m + 1) ⊆ (W_m m)ᶜ ∪ interior (W_m m) := by
      rintro _ ⟨u, hu, rfl⟩
      by_cases hInW : Φ_m (m + 1) u ∈ W_m m
      · by_cases hInInt : Φ_m (m + 1) u ∈ interior (W_m m)
        · exact Or.inr hInInt
        · exfalso
          have hInB : Φ_m (m + 1) u ∈ b_bi m '' plCubeBdry 1 := by
            rw [← (hW_m_spec m).2.2.1]; exact ⟨hInW, hInInt⟩
          rcases hInB with ⟨z, hz, hEq⟩
          have hw_u := hΦ_m_in_cyl (m + 1) u (hSubB hu) hu.1
          by_cases hlat_z : max (|z 0|) (|z 1|) = 1
          · have hz_lat15 : (15 / 16 : ℝ) ≤ max (|z 0|) (|z 1|) := by linarith
            have hb_eq := hb_bi_lat m z (fun i => le_trans (hz.1 i) (by norm_num)) hz_lat15
            have hw_z : max (|(h_tilde_inv (b_bi m z)) 0|) (|(h_tilde_inv (b_bi m z)) 1|) = c_η := by
              rw [hb_eq, hLeft_htilde]
              simp only [K_m, hMk0, hMk1, hAbs_kappa]
              rcases max_choice (|z 0|) (|z 1|) with h0 | h1
              · rw [h0] at hlat_z; rw [hlat_z, hk1, max_eq_left (by rw [← hk1]; exact hMono_k.monotone (hz.1 1))]
              · rw [h1] at hlat_z; rw [hlat_z, hk1, max_eq_right (by rw [← hk1]; exact hMono_k.monotone (hz.1 0))]
            rw [hEq] at hw_z; linarith [hw_u.2.1]
          · have hlat_lt1 : max (|z 0|) (|z 1|) < 1 := lt_of_le_of_ne (max_le (hz.1 0) (hz.1 1)) hlat_z
            have hz2_abs : |z 2| = 1 := by
              apply le_antisymm (hz.1 2)
              by_contra hlt; apply hz.2; intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
              · exact lt_of_le_of_lt (le_max_left _ _) hlat_lt1
              · exact lt_of_le_of_lt (le_max_right _ _) hlat_lt1
              · exact not_le.mp hlt
            rcases eq_or_eq_neg_of_abs_eq hz2_abs with hz2_pos | hz2_neg
            · have hn_lo : ¬ (z 2 ≤ -(15 / 16 : ℝ)) := by linarith
              have hz2_ge : (15 / 16 : ℝ) ≤ z 2 := by linarith
              have hb_eq : b_bi m z = Φ_m (m + 1) (K_m m z) := by simp [b_bi, hn_lo, hz2_ge]
              have hKm_B : K_m m z ∈ B_dehn (m + 1) := by
                intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, B_dehn, K_m, hMk0, hMk1, hMk2]
                · exact abs_le.mp (le_trans (by rw [hAbs_kappa, ← hk1]; exact hMono_k.monotone (hz.1 0)) (le_of_lt hc_η_lt_mid))
                · exact abs_le.mp (le_trans (by rw [hAbs_kappa, ← hk1]; exact hMono_k.monotone (hz.1 1)) (le_of_lt hc_η_lt_mid))
                · rw [hz2_pos]; push_cast; exact ⟨by linarith, by linarith⟩
              have hu_eq : K_m m z = u := (hΦ_m_props (m + 1)).2.1 hKm_B (hSubB hu) (hb_eq ▸ hEq)
              have hu2_eq : (K_m m z) 2 = 4 * ((m + 1 : ℤ) : ℝ) - 1 / 8 := by
                simp only [K_m, hMk2, hz2_pos]; push_cast; ring
              rw [hu_eq] at hu2_eq; linarith [hu.2.1]
            · by_cases hz_lat15 : (15 / 16 : ℝ) ≤ max (|z 0|) (|z 1|)
              · have hb_eq := hb_bi_lat m z (fun i => le_trans (hz.1 i) (by norm_num)) hz_lat15
                have hw2 : (h_tilde_inv (b_bi m z)) 2 = 4 * (m : ℝ) + 1 / 8 := by
                  rw [hb_eq, hLeft_htilde]; simp only [K_m, hMk2, hz2_neg]; ring
                have hw_lo := (abs_lt.mp hw_u.2.2).1
                rw [hEq] at hw2; push_cast at hw_lo; linarith
              · push_neg at hz_lat15
                have hz_Cbi : z ∈ C_bi := ⟨fun i => le_trans (hz.1 i) (by norm_num),
                  fun ho => by linarith [(abs_lt.mp (ho 2)).1]⟩
                have hw2 := (abs_lt.mp ((hb_bi_tag m z hz_Cbi).2.2.1 hz_lat15 (by linarith)).2.2).2
                have hw_lo := (abs_lt.mp hw_u.2.2).1
                rw [hEq] at hw2; push_cast at hw_lo; linarith
      · exact Or.inl hInW
    let z_test : R3 := BraidClosure.mkR3 0 0 (17 / 16 : ℝ)
    have hu_test : K_m m z_test ∈ T_m_hi (m + 1) := by
      refine ⟨by simp only [K_m, z_test, hMk0, hMk1, hk0, abs_zero, max_self]; exact hc_η_pos, ?_, ?_⟩
      · simp only [K_m, z_test, hMk2]; push_cast; linarith
      · simp only [K_m, z_test, hMk2]; push_cast; linarith
    have hy_notW : Φ_m (m + 1) (K_m m z_test) ∈ (W_m m)ᶜ := by
      have hb_eq : Φ_m (m + 1) (K_m m z_test) = b_bi m z_test := by
        dsimp [b_bi]; rw [if_neg (by simp only [z_test, hMk2]; norm_num), if_pos (by simp only [z_test, hMk2]; norm_num)]
      rw [hb_eq]
      intro hInW
      refine Set.disjoint_left.mp (hW_m_spec m).2.2.2.2.1 hInW ⟨z_test, ⟨?_, ?_⟩, rfl⟩
      · intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, z_test, hMk0, hMk1, hMk2] <;> norm_num
      · intro hc; have := hc 2; simp only [z_test, hMk2] at this; norm_num at this
    exact hPre.subset_left_of_subset_union (isOpen_compl_iff.mpr (hW_m_spec m).1.isClosed)
      isOpen_interior
      (Set.disjoint_left.mpr fun _ h1 h2 => h1 (interior_subset h2))
      hSubUnion ⟨Φ_m (m + 1) (K_m m z_test), ⟨K_m m z_test, hu_test, rfl⟩, hy_notW⟩

  have hDisj_Tm_intW : ∀ m₁ m₂ : ℤ, Disjoint (Φ_m m₁ '' T_m m₁) (interior (W_m m₂)) := by
    intro m₁ m₂
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hy_int
    by_cases hm_eq : m₁ = m₂
    · subst hm_eq
      rcases lt_or_eq_of_le hu.2.2 with hlt | hEq
      · exact hDisj_Tlo_Wm m₁ ⟨u, ⟨hu.1, hu.2.1, hlt⟩, rfl⟩ (interior_subset hy_int)
      · have hz2 : (K_m_inv m₁ u) 2 = -1 := by simp only [K_m_inv, hMk2, hEq]; ring
        have hz_c1 : K_m_inv m₁ u ∈ closedCube3 1 := by
          intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
          · simp only [K_m_inv, hMk0]
            exact le_of_lt (((hAbs_k 1 (by norm_num) _).2.1).mp (by rw [hRk, hk1]; exact lt_of_le_of_lt (le_max_left _ _) hu.1))
          · simp only [K_m_inv, hMk1]
            exact le_of_lt (((hAbs_k 1 (by norm_num) _).2.1).mp (by rw [hRk, hk1]; exact lt_of_le_of_lt (le_max_right _ _) hu.1))
          · rw [hz2]; norm_num
        have hz_bdry : K_m_inv m₁ u ∈ plCubeBdry 1 := ⟨hz_c1, fun ho => by linarith [(abs_lt.mp (ho 2)).1]⟩
        have hb_eq : b_bi m₁ (K_m_inv m₁ u) = Φ_m m₁ u := by
          dsimp [b_bi]; rw [if_pos (by linarith : (K_m_inv m₁ u) 2 ≤ -(15 / 16 : ℝ)), (hKm_props m₁).2.2.2.1 u]
        have hy_diff : Φ_m m₁ u ∈ W_m m₁ \ interior (W_m m₁) := by
          rw [(hW_m_spec m₁).2.2.1, ← hb_eq]; exact ⟨_, hz_bdry, rfl⟩
        exact hy_diff.2 hy_int
    · by_cases hm_succ : m₁ = m₂ + 1
      · subst hm_succ
        rcases lt_or_eq_of_le hu.2.1 with hgt | hEq
        · exact hDisj_Thi_Wm m₂ ⟨u, ⟨hu.1, hgt, hu.2.2⟩, rfl⟩ (interior_subset hy_int)
        · have hz2 : (K_m_inv m₂ u) 2 = 1 := by simp only [K_m_inv, hMk2, ← hEq]; push_cast; ring
          have hz_c1 : K_m_inv m₂ u ∈ closedCube3 1 := by
            intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
            · simp only [K_m_inv, hMk0]
              exact le_of_lt (((hAbs_k 1 (by norm_num) _).2.1).mp (by rw [hRk, hk1]; exact lt_of_le_of_lt (le_max_left _ _) hu.1))
            · simp only [K_m_inv, hMk1]
              exact le_of_lt (((hAbs_k 1 (by norm_num) _).2.1).mp (by rw [hRk, hk1]; exact lt_of_le_of_lt (le_max_right _ _) hu.1))
            · rw [hz2]; norm_num
          have hz_bdry : K_m_inv m₂ u ∈ plCubeBdry 1 := ⟨hz_c1, fun ho => by linarith [(abs_lt.mp (ho 2)).2]⟩
          have hb_eq : b_bi m₂ (K_m_inv m₂ u) = Φ_m (m₂ + 1) u := by
            dsimp [b_bi]
            rw [if_neg (by linarith : ¬ ((K_m_inv m₂ u) 2 ≤ -(15 / 16 : ℝ))),
                if_pos (by linarith : (15 / 16 : ℝ) ≤ (K_m_inv m₂ u) 2),
                (hKm_props m₂).2.2.2.1 u]
          have hy_diff : Φ_m (m₂ + 1) u ∈ W_m m₂ \ interior (W_m m₂) := by
            rw [(hW_m_spec m₂).2.2.1, ← hb_eq]; exact ⟨_, hz_bdry, rfl⟩
          exact hy_diff.2 hy_int
      · have hu_B : u ∈ B_dehn m₁ := by
          intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, B_dehn, hMk0, hMk1, hMk2]
          · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_left _ _) (lt_trans hu.1 hc_η_lt_mid)))
          · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_right _ _) (lt_trans hu.1 hc_η_lt_mid)))
          · exact ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩
        have hw1 := (hΦ_m_in_cyl m₁ u hu_B hu.1).2.2
        have hw2 := (hW_m_bounds m₂).1 _ (interior_subset hy_int)
        rcases abs_lt.mp hw1 with ⟨h1a, h1b⟩
        have hm_cases : m₁ ≤ m₂ - 1 ∨ m₂ + 2 ≤ m₁ := by omega
        rcases hm_cases with hle | hge
        · have : (m₁ : ℝ) ≤ (m₂ : ℝ) - 1 := by exact_mod_cast hle
          linarith [hw2.2.2.1]
        · have : (m₂ : ℝ) + 2 ≤ (m₁ : ℝ) := by exact_mod_cast hge
          linarith [hw2.2.2.2]

  have hDisj_intW_succ : ∀ m : ℤ, Disjoint (interior (W_m m)) (W_m (m + 1)) := by
    intro m
    have hOpen1_conv : Convex ℝ (openCube3 1) := by
      have hEq : openCube3 1 = openBox3 (BraidClosure.mkR3 (-1) (-1) (-1)) (BraidClosure.mkR3 1 1 1) := by
        ext z; simp only [openCube3, openBox3, Set.mem_setOf_eq]
        refine forall_congr' fun i => ?_; fin_cases i <;> simp only [hFin0, hFin1, hFin2, hMk0, hMk1, hMk2, abs_lt]
      rw [hEq]; exact hOpenBoxConvex _ _
    have hPre : IsPreconnected (interior (W_m m)) := by
      rw [← hG_open_eq m]
      exact hOpen1_conv.isPreconnected.image _
        ((hG_cube_spec m).1.1.mono (fun z hz i => le_of_lt (hz i)))
    have hSubUnion : interior (W_m m) ⊆ (W_m (m + 1))ᶜ ∪ interior (W_m (m + 1)) := by
      intro y hy_int
      by_cases hyW1 : y ∈ W_m (m + 1)
      · by_cases hyInt1 : y ∈ interior (W_m (m + 1))
        · exact Or.inr hyInt1
        · exfalso
          have hyB1 : y ∈ b_bi (m + 1) '' plCubeBdry 1 := by
            rw [← (hW_m_spec (m + 1)).2.2.1]; exact ⟨hyW1, hyInt1⟩
          rcases hyB1 with ⟨z, hz, hEq⟩
          have hw_y_lt := (hW_m_bounds m).2 y hy_int
          have hw_y_hi := ((hW_m_bounds m).1 y (interior_subset hy_int)).2.2.2
          by_cases hlat_z : max (|z 0|) (|z 1|) = 1
          · have hb_eq := hb_bi_lat (m + 1) z (fun i => le_trans (hz.1 i) (by norm_num)) (by linarith)
            have hw_z : max (|(h_tilde_inv (b_bi (m + 1) z)) 0|) (|(h_tilde_inv (b_bi (m + 1) z)) 1|) = c_η := by
              rw [hb_eq, hLeft_htilde]
              simp only [K_m, hMk0, hMk1, hAbs_kappa]
              rcases max_choice (|z 0|) (|z 1|) with h0 | h1
              · rw [h0] at hlat_z; rw [hlat_z, hk1, max_eq_left (by rw [← hk1]; exact hMono_k.monotone (hz.1 1))]
              · rw [h1] at hlat_z; rw [hlat_z, hk1, max_eq_right (by rw [← hk1]; exact hMono_k.monotone (hz.1 0))]
            rw [hEq] at hw_z; linarith
          · have hlat_lt1 : max (|z 0|) (|z 1|) < 1 := lt_of_le_of_ne (max_le (hz.1 0) (hz.1 1)) hlat_z
            have hz2_abs : |z 2| = 1 := by
              apply le_antisymm (hz.1 2)
              by_contra hlt; apply hz.2; intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2]
              · exact lt_of_le_of_lt (le_max_left _ _) hlat_lt1
              · exact lt_of_le_of_lt (le_max_right _ _) hlat_lt1
              · exact not_le.mp hlt
            rcases eq_or_eq_neg_of_abs_eq hz2_abs with hz2_pos | hz2_neg
            · by_cases hz_lat15 : (15 / 16 : ℝ) ≤ max (|z 0|) (|z 1|)
              · have hb_eq := hb_bi_lat (m + 1) z (fun i => le_trans (hz.1 i) (by norm_num)) hz_lat15
                have hw2 : (h_tilde_inv (b_bi (m + 1) z)) 2 = 4 * ((m + 1 : ℤ) : ℝ) + 31 / 8 := by
                  rw [hb_eq, hLeft_htilde]; simp only [K_m, hMk2, hz2_pos]; ring
                rw [hEq] at hw2; push_cast at hw2; linarith
              · push_neg at hz_lat15
                have hz_Cbi : z ∈ C_bi := ⟨fun i => le_trans (hz.1 i) (by norm_num),
                  fun ho => by linarith [(abs_lt.mp (ho 2)).2]⟩
                have hw2 := (abs_lt.mp ((hb_bi_tag (m + 1) z hz_Cbi).2.2.2 hz_lat15 (by linarith)).2.2).1
                rw [hEq] at hw2; push_cast at hw2; linarith
            · have hb_eq : b_bi (m + 1) z = Φ_m (m + 1) (K_m (m + 1) z) := by
                simp [b_bi, show z 2 ≤ -(15 / 16 : ℝ) by linarith]
              have hKm_Thi : K_m (m + 1) z ∈ T_m_hi (m + 1) := by
                refine ⟨?_, ?_, ?_⟩
                · change max (|kappa (z 0)|) (|kappa (z 1)|) < c_η
                  rw [hAbs_kappa, hAbs_kappa, ← hk1]
                  exact max_lt (hMono_k (lt_of_le_of_lt (le_max_left _ _) hlat_lt1))
                               (hMono_k (lt_of_le_of_lt (le_max_right _ _) hlat_lt1))
                · simp only [K_m, hMk2, hz2_neg]; linarith
                · simp only [K_m, hMk2, hz2_neg]; linarith
              have hy_notW : y ∈ (W_m m)ᶜ := by
                rw [← hEq, hb_eq]
                exact hDisj_Thi_Wm m ⟨K_m (m + 1) z, hKm_Thi, rfl⟩
              exact hy_notW (interior_subset hy_int)
      · exact Or.inl hyW1
    let z_in : R3 := BraidClosure.mkR3 0 0 (-(31 / 32 : ℝ))
    have hy_in_int : b_bi m z_in ∈ interior (W_m m) := by
      apply (hW_m_spec m).2.2.2.1
      refine ⟨z_in, ⟨?_, ?_⟩, rfl⟩
      · intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, z_in, hMk0, hMk1, hMk2] <;> norm_num
      · intro hc; have := hc 2; simp only [z_in, hMk2] at this; norm_num at this
    have hy_in_notW1 : b_bi m z_in ∈ (W_m (m + 1))ᶜ := by
      intro hInW1
      have hz_Cbi : z_in ∈ C_bi := ⟨by intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, z_in, hMk0, hMk1, hMk2] <;> norm_num,
        fun ho => by have := ho 2; simp only [z_in, hMk2] at this; norm_num at this⟩
      have hw_lo1 := ((hW_m_bounds (m + 1)).1 _ hInW1).2.2.1
      have hw_hi0 := (abs_lt.mp ((hb_bi_tag m z_in hz_Cbi).2.2.1
        (by simp only [z_in, hMk0, hMk1, abs_zero, max_self]; norm_num)
        (by simp only [z_in, hMk2]; norm_num)).2.2).2
      push_cast at hw_lo1; linarith
    have hSubCompl : interior (W_m m) ⊆ (W_m (m + 1))ᶜ :=
      hPre.subset_left_of_subset_union (isOpen_compl_iff.mpr (hW_m_spec (m + 1)).1.isClosed)
        isOpen_interior
        (Set.disjoint_left.mpr fun _ h1 h2 => h1 (interior_subset h2))
        hSubUnion ⟨b_bi m z_in, hy_in_int, hy_in_notW1⟩
    exact Set.disjoint_left.mpr hSubCompl

  have hDisj_intW_pair : ∀ m₁ m₂ : ℤ, m₁ ≠ m₂ → Disjoint (interior (W_m m₁)) (interior (W_m m₂)) := by
    intro m₁ m₂ hne
    have hwlog : ∀ a b : ℤ, a < b → Disjoint (interior (W_m a)) (interior (W_m b)) := by
      intro a b hab
      by_cases h1 : b = a + 1
      · subst h1; exact (hDisj_intW_succ a).mono_right interior_subset
      · have hge2 : a + 2 ≤ b := by omega
        rw [Set.disjoint_left]
        intro y hya hyb
        have h1_hi := ((hW_m_bounds a).1 y (interior_subset hya)).2.2.2
        have h2_lo := ((hW_m_bounds b).1 y (interior_subset hyb)).2.2.1
        have hcast : (a : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hge2
        linarith
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact hwlog m₁ m₂ hlt
    · exact absurd rfl hne
    · exact (hwlog m₂ m₁ hgt).symm

  have hF2_in_cyl_props : ∀ u ∈ C_in_cyl,
      F_2 u ∈ U_slab2 ∧ max (|(h_tilde_inv (F_2 u)) 0|) (|(h_tilde_inv (F_2 u)) 1|) < c_η := by
    intro u hu
    let m : ℤ := Int.floor ((u 2 + 1 / 8) / 4)
    have hm_lo : 4 * (m : ℝ) - 1 / 8 ≤ u 2 := by
      have := Int.floor_le ((u 2 + 1 / 8) / 4); dsimp [m]; linarith
    have hm_hi : u 2 < 4 * ((m + 1 : ℤ) : ℝ) - 1 / 8 := by
      have := Int.lt_floor_add_one ((u 2 + 1 / 8) / 4); dsimp [m]; push_cast; linarith
    by_cases hle : u 2 ≤ 4 * (m : ℝ) + 1 / 8
    · have hEq : F_2 u = Φ_m m u := (hF2_in_branch u hu).1 hle
      have hu_Dm : u ∈ D_m m := by
        intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, D_m, hMk0, hMk1, hMk2]
        · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hu))
        · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hu))
        · exact ⟨hm_lo, hle⟩
      obtain ⟨hU, hlt_η, _⟩ := hΦ_m_in_cyl m u (hDm_sub_Bdehn m hu_Dm) hu
      exact ⟨hEq ▸ hU, hEq ▸ hlt_η⟩
    · push_neg at hle
      have hEq : F_2 u = G_cube m (K_m_inv m u) := (hF2_in_branch u hu).2 hle
      have hy_int : F_2 u ∈ interior (W_m m) := by
        rw [hEq, ← hG_open_eq m]
        exact ⟨K_m_inv m u, hKmInv_Sopen m u hu hle hm_hi, rfl⟩
      exact ⟨((hW_m_bounds m).1 _ (interior_subset hy_int)).1, (hW_m_bounds m).2 _ hy_int⟩

  have hInj_F2 : Function.Injective F_2 := by
    intro u₁ u₂ hEq
    by_cases hlat₁ : c_η ≤ max (|u₁ 0|) (|u₁ 1|)
    · have hF₁ : F_2 u₁ = h_tilde u₁ := hF2_on_Cout hlat₁
      by_cases hlat₂ : c_η ≤ max (|u₂ 0|) (|u₂ 1|)
      · rw [hF₁, hF2_on_Cout hlat₂] at hEq; exact hInj_htilde hEq
      · exfalso
        have hlt₂ := (hF2_in_cyl_props u₂ (not_le.mp hlat₂)).2
        rw [← hEq, hF₁, hLeft_htilde] at hlt₂
        linarith
    · by_cases hlat₂ : c_η ≤ max (|u₂ 0|) (|u₂ 1|)
      · exfalso
        have hlt₁ := (hF2_in_cyl_props u₁ (not_le.mp hlat₁)).2
        rw [hEq, hF2_on_Cout hlat₂, hLeft_htilde] at hlt₁
        linarith
      · have hu₁ : max (|u₁ 0|) (|u₁ 1|) < c_η := not_le.mp hlat₁
        have hu₂ : max (|u₂ 0|) (|u₂ 1|) < c_η := not_le.mp hlat₂
        let m₁ : ℤ := Int.floor ((u₁ 2 + 1 / 8) / 4)
        let m₂ : ℤ := Int.floor ((u₂ 2 + 1 / 8) / 4)
        have hm₁_lo : 4 * (m₁ : ℝ) - 1 / 8 ≤ u₁ 2 := by
          have := Int.floor_le ((u₁ 2 + 1 / 8) / 4); dsimp [m₁]; linarith
        have hm₁_hi : u₁ 2 < 4 * ((m₁ + 1 : ℤ) : ℝ) - 1 / 8 := by
          have := Int.lt_floor_add_one ((u₁ 2 + 1 / 8) / 4); dsimp [m₁]; push_cast; linarith
        have hm₂_lo : 4 * (m₂ : ℝ) - 1 / 8 ≤ u₂ 2 := by
          have := Int.floor_le ((u₂ 2 + 1 / 8) / 4); dsimp [m₂]; linarith
        have hm₂_hi : u₂ 2 < 4 * ((m₂ + 1 : ℤ) : ℝ) - 1 / 8 := by
          have := Int.lt_floor_add_one ((u₂ 2 + 1 / 8) / 4); dsimp [m₂]; push_cast; linarith
        by_cases hd₁ : u₁ 2 ≤ 4 * (m₁ : ℝ) + 1 / 8 <;> by_cases hd₂ : u₂ 2 ≤ 4 * (m₂ : ℝ) + 1 / 8
        · have hF₁ : F_2 u₁ = Φ_m m₁ u₁ := (hF2_in_branch u₁ hu₁).1 hd₁
          have hF₂ : F_2 u₂ = Φ_m m₂ u₂ := (hF2_in_branch u₂ hu₂).1 hd₂
          rw [hF₁, hF₂] at hEq
          have hu₁_Dm : u₁ ∈ D_m m₁ := fun i => by
            fin_cases i <;> simp only [hFin0, hFin1, hFin2, D_m, hMk0, hMk1, hMk2]
            · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hu₁))
            · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hu₁))
            · exact ⟨hm₁_lo, hd₁⟩
          have hu₂_Dm : u₂ ∈ D_m m₂ := fun i => by
            fin_cases i <;> simp only [hFin0, hFin1, hFin2, D_m, hMk0, hMk1, hMk2]
            · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hu₂))
            · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hu₂))
            · exact ⟨hm₂_lo, hd₂⟩
          have hm_eq : m₁ = m₂ := by
            by_contra hne
            have hw₁ := (abs_lt.mp (hΦ_m_in_cyl m₁ u₁ (hDm_sub_Bdehn m₁ hu₁_Dm) hu₁).2.2)
            have hw₂ := (abs_lt.mp (hΦ_m_in_cyl m₂ u₂ (hDm_sub_Bdehn m₂ hu₂_Dm) hu₂).2.2)
            rw [hEq] at hw₁
            have hdiff : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
              have hz : (1 : ℤ) ≤ |m₁ - m₂| := Int.one_le_abs (sub_ne_zero.mpr hne)
              exact_mod_cast hz
            rcases le_abs.mp hdiff with h1 | h2 <;> linarith [hw₁.1, hw₁.2, hw₂.1, hw₂.2]
          rw [← hm_eq] at hEq hu₂_Dm
          exact (hΦ_m_props m₁).2.1 (hDm_sub_Bdehn m₁ hu₁_Dm) (hDm_sub_Bdehn m₁ hu₂_Dm) hEq
        · exfalso
          have hF₁ : F_2 u₁ = Φ_m m₁ u₁ := (hF2_in_branch u₁ hu₁).1 hd₁
          have hF₂ : F_2 u₂ = G_cube m₂ (K_m_inv m₂ u₂) := (hF2_in_branch u₂ hu₂).2 (not_le.mp hd₂)
          have hy₂_int : F_2 u₂ ∈ interior (W_m m₂) := by
            rw [hF₂, ← hG_open_eq m₂]
            exact ⟨_, hKmInv_Sopen m₂ u₂ hu₂ (not_le.mp hd₂) hm₂_hi, rfl⟩
          exact Set.disjoint_left.mp (hDisj_Tm_intW m₁ m₂) ⟨u₁, ⟨hu₁, hm₁_lo, hd₁⟩, hF₁.symm⟩ (hEq ▸ hy₂_int)
        · exfalso
          have hF₁ : F_2 u₁ = G_cube m₁ (K_m_inv m₁ u₁) := (hF2_in_branch u₁ hu₁).2 (not_le.mp hd₁)
          have hF₂ : F_2 u₂ = Φ_m m₂ u₂ := (hF2_in_branch u₂ hu₂).1 hd₂
          have hy₁_int : F_2 u₁ ∈ interior (W_m m₁) := by
            rw [hF₁, ← hG_open_eq m₁]
            exact ⟨_, hKmInv_Sopen m₁ u₁ hu₁ (not_le.mp hd₁) hm₁_hi, rfl⟩
          exact Set.disjoint_left.mp (hDisj_Tm_intW m₂ m₁) ⟨u₂, ⟨hu₂, hm₂_lo, hd₂⟩, hF₂.symm⟩ (hEq.symm ▸ hy₁_int)
        · have hF₁ : F_2 u₁ = G_cube m₁ (K_m_inv m₁ u₁) := (hF2_in_branch u₁ hu₁).2 (not_le.mp hd₁)
          have hF₂ : F_2 u₂ = G_cube m₂ (K_m_inv m₂ u₂) := (hF2_in_branch u₂ hu₂).2 (not_le.mp hd₂)
          have hz₁_o := hKmInv_Sopen m₁ u₁ hu₁ (not_le.mp hd₁) hm₁_hi
          have hz₂_o := hKmInv_Sopen m₂ u₂ hu₂ (not_le.mp hd₂) hm₂_hi
          have hy₁_int : F_2 u₁ ∈ interior (W_m m₁) := by rw [hF₁, ← hG_open_eq m₁]; exact ⟨_, hz₁_o, rfl⟩
          have hy₂_int : F_2 u₂ ∈ interior (W_m m₂) := by rw [hF₂, ← hG_open_eq m₂]; exact ⟨_, hz₂_o, rfl⟩
          have hm_eq : m₁ = m₂ := by
            by_contra hne
            exact Set.disjoint_left.mp (hDisj_intW_pair m₁ m₂ hne) hy₁_int (hEq ▸ hy₂_int)
          rw [hF₁, hF₂, ← hm_eq] at hEq
          rw [← hm_eq] at hz₂_o
          have hz_eq := (hG_cube_spec m₁).2.1
            (fun i => le_of_lt (hz₁_o i)) (fun i => le_of_lt (hz₂_o i)) hEq
          calc u₁ = K_m m₁ (K_m_inv m₁ u₁) := ((hKm_props m₁).2.2.2.1 u₁).symm
            _ = K_m m₁ (K_m_inv m₁ u₂) := by rw [hz_eq]
            _ = u₂ := (hKm_props m₁).2.2.2.1 u₂

  
  let U_in : Set R3 := h_tilde '' C_in_cyl
  have hOpen_Uin : IsOpen U_in :=
    hOpen_htilde _ (isOpen_lt ((hCont_coord 0).abs.max (hCont_coord 1).abs) continuous_const)
  have hPre_Uin : IsPreconnected U_in := by
    have hConv_Cin : Convex ℝ C_in_cyl := by
      intro x hx y hy α β hα hβ hαβ
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        subst hβ1; rw [zero_smul, one_smul, zero_add]; exact hy
      · exact max_lt
          (hConvAbsLt _ _ c_η α β (lt_of_le_of_lt (le_max_left _ _) hx)
            (lt_of_le_of_lt (le_max_left _ _) hy) hα_pos hβ hαβ)
          (hConvAbsLt _ _ c_η α β (lt_of_le_of_lt (le_max_right _ _) hx)
            (lt_of_le_of_lt (le_max_right _ _) hy) hα_pos hβ hαβ)
    exact hConv_Cin.isPreconnected.image h_tilde hCont_htilde.continuousOn

  let O_cov : Set R3 := F_2 '' C_in_cyl
  have hOcov_sub_Uin : O_cov ⊆ U_in := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hU, hlt⟩ := hF2_in_cyl_props u hu
    exact ⟨h_tilde_inv (F_2 u), hlt, hRight_htilde _ hU⟩

  have hOpen_Ocov : IsOpen O_cov := by
    let O_slab : ℤ → Set R3 := fun m =>
      openBox3 (BraidClosure.mkR3 (-c_η) (-c_η) (4 * (m : ℝ) - 31 / 128))
               (BraidClosure.mkR3 c_η c_η (4 * (m : ℝ) + 31 / 128))
    have hOcov_eq : O_cov = ⋃ m : ℤ, (interior (W_m m) ∪ Φ_m m '' O_slab m) := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨u, hu, rfl⟩
        let m : ℤ := Int.floor ((u 2 + 1 / 8) / 4)
        have hm_lo : 4 * (m : ℝ) - 1 / 8 ≤ u 2 := by
          have := Int.floor_le ((u 2 + 1 / 8) / 4); dsimp [m]; linarith
        have hm_hi : u 2 < 4 * ((m + 1 : ℤ) : ℝ) - 1 / 8 := by
          have := Int.lt_floor_add_one ((u 2 + 1 / 8) / 4); dsimp [m]; push_cast; linarith
        by_cases hd : u 2 ≤ 4 * (m : ℝ) + 1 / 8
        · refine ⟨m, Or.inr ⟨u, ?_, ((hF2_in_branch u hu).1 hd).symm⟩⟩
          intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, O_slab, hMk0, hMk1, hMk2]
          · exact abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hu)
          · exact abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hu)
          · exact ⟨by linarith, by linarith⟩
        · refine ⟨m, Or.inl ?_⟩
          have hF : F_2 u = G_cube m (K_m_inv m u) := (hF2_in_branch u hu).2 (not_le.mp hd)
          rw [hF, ← hG_open_eq m]
          exact ⟨_, hKmInv_Sopen m u hu (not_le.mp hd) hm_hi, rfl⟩
      · rintro ⟨m, hy_int | ⟨u, hu_os, rfl⟩⟩
        · rw [← hG_open_eq m] at hy_int
          rcases hy_int with ⟨z, hz_o, rfl⟩
          have hu_in : K_m m z ∈ C_in_cyl := by
            change max (|kappa (z 0)|) (|kappa (z 1)|) < c_η
            rw [hAbs_kappa, hAbs_kappa, ← hk1]
            exact max_lt (hMono_k (hz_o 0)) (hMono_k (hz_o 1))
          have hu_S : K_m m z ∈ S_fill m := by
            rcases abs_lt.mp (hz_o 2) with ⟨hz2a, hz2b⟩
            intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, S_fill, K_m, hMk0, hMk1, hMk2]
            · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hu_in))
            · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hu_in))
            · push_cast; exact ⟨by linarith, by linarith⟩
          refine ⟨K_m m z, hu_in, ?_⟩
          rw [hF2_on_Sfill m hu_S]; dsimp only; rw [(hKm_props m).2.2.1 z]
        · have hu0 := hu_os 0; have hu1 := hu_os 1; have hu2 := hu_os 2
          simp only [O_slab, hMk0, hMk1, hMk2] at hu0 hu1 hu2
          have hu_in : u ∈ C_in_cyl := max_lt (abs_lt.mpr hu0) (abs_lt.mpr hu1)
          by_cases hlo : u 2 < 4 * (m : ℝ) - 1 / 8
          · let z' : R3 := K_m_inv (m - 1) u
            have hz'2 : (15 / 16 : ℝ) < z' 2 ∧ z' 2 < 1 := by
              simp only [z', K_m_inv, hMk2]; push_cast; exact ⟨by linarith, by linarith⟩
            have hz'_open : z' ∈ openCube3 1 \ closedCube3 (15 / 16) := by
              refine ⟨fun i => ?_, fun hc => by linarith [(abs_le.mp (hc 2)).2]⟩
              fin_cases i <;> simp only [hFin0, hFin1, hFin2, z', K_m_inv, hMk0, hMk1]
              · exact ((hAbs_k 1 (by norm_num) _).2.1).mp (by rw [hRk, hk1]; exact abs_lt.mpr hu0)
              · exact ((hAbs_k 1 (by norm_num) _).2.1).mp (by rw [hRk, hk1]; exact abs_lt.mpr hu1)
              · exact abs_lt.mpr ⟨by linarith [hz'2.1], hz'2.2⟩
            have hb_eq : b_bi (m - 1) z' = Φ_m m u := by
              have h1 : (m - 1 : ℤ) + 1 = m := by omega
              dsimp [b_bi]
              rw [if_neg (by linarith [hz'2.1] : ¬ (z' 2 ≤ -(15 / 16 : ℝ))),
                  if_pos (le_of_lt hz'2.1), h1, (hKm_props (m - 1)).2.2.2.1 u]
            have hy_int : Φ_m m u ∈ interior (W_m (m - 1)) := by
              rw [← hb_eq]; exact (hW_m_spec (m - 1)).2.2.2.1 ⟨z', hz'_open, rfl⟩
            rw [← hG_open_eq (m - 1)] at hy_int
            rcases hy_int with ⟨z'', hz''_o, hEqG⟩
            have hu''_in : K_m (m - 1) z'' ∈ C_in_cyl := by
              change max (|kappa (z'' 0)|) (|kappa (z'' 1)|) < c_η
              rw [hAbs_kappa, hAbs_kappa, ← hk1]
              exact max_lt (hMono_k (hz''_o 0)) (hMono_k (hz''_o 1))
            have hu''_S : K_m (m - 1) z'' ∈ S_fill (m - 1) := by
              rcases abs_lt.mp (hz''_o 2) with ⟨ha, hb⟩
              intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, S_fill, K_m, hMk0, hMk1, hMk2]
              · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hu''_in))
              · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hu''_in))
              · push_cast; exact ⟨by linarith, by linarith⟩
            refine ⟨K_m (m - 1) z'', hu''_in, ?_⟩
            rw [hF2_on_Sfill (m - 1) hu''_S]; dsimp only; rw [(hKm_props (m - 1)).2.2.1 z'', hEqG]
          · by_cases hhi : 4 * (m : ℝ) + 1 / 8 < u 2
            · let z' : R3 := K_m_inv m u
              have hz'2 : -1 < z' 2 ∧ z' 2 < -(15 / 16 : ℝ) := by
                simp only [z', K_m_inv, hMk2]; exact ⟨by linarith, by linarith⟩
              have hz'_open : z' ∈ openCube3 1 \ closedCube3 (15 / 16) := by
                refine ⟨fun i => ?_, fun hc => by linarith [(abs_le.mp (hc 2)).1]⟩
                fin_cases i <;> simp only [hFin0, hFin1, hFin2, z', K_m_inv, hMk0, hMk1]
                · exact ((hAbs_k 1 (by norm_num) _).2.1).mp (by rw [hRk, hk1]; exact abs_lt.mpr hu0)
                · exact ((hAbs_k 1 (by norm_num) _).2.1).mp (by rw [hRk, hk1]; exact abs_lt.mpr hu1)
                · exact abs_lt.mpr ⟨hz'2.1, by linarith [hz'2.2]⟩
              have hb_eq : b_bi m z' = Φ_m m u := by
                dsimp [b_bi]
                rw [if_pos (le_of_lt hz'2.2), (hKm_props m).2.2.2.1 u]
              have hy_int : Φ_m m u ∈ interior (W_m m) := by
                rw [← hb_eq]; exact (hW_m_spec m).2.2.2.1 ⟨z', hz'_open, rfl⟩
              rw [← hG_open_eq m] at hy_int
              rcases hy_int with ⟨z'', hz''_o, hEqG⟩
              have hu''_in : K_m m z'' ∈ C_in_cyl := by
                change max (|kappa (z'' 0)|) (|kappa (z'' 1)|) < c_η
                rw [hAbs_kappa, hAbs_kappa, ← hk1]
                exact max_lt (hMono_k (hz''_o 0)) (hMono_k (hz''_o 1))
              have hu''_S : K_m m z'' ∈ S_fill m := by
                rcases abs_lt.mp (hz''_o 2) with ⟨ha, hb⟩
                intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, S_fill, K_m, hMk0, hMk1, hMk2]
                · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hu''_in))
                · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hu''_in))
                · push_cast; exact ⟨by linarith, by linarith⟩
              refine ⟨K_m m z'', hu''_in, ?_⟩
              rw [hF2_on_Sfill m hu''_S]; dsimp only; rw [(hKm_props m).2.2.1 z'', hEqG]
            · have hu_Dm : u ∈ D_m m := fun i => by
                fin_cases i <;> simp only [hFin0, hFin1, hFin2, D_m, hMk0, hMk1, hMk2]
                · exact ⟨le_of_lt hu0.1, le_of_lt hu0.2⟩
                · exact ⟨le_of_lt hu1.1, le_of_lt hu1.2⟩
                · exact ⟨not_lt.mp hlo, not_lt.mp hhi⟩
              exact ⟨u, hu_in, hF2_on_Dm m hu_Dm⟩
    rw [hOcov_eq]
    refine isOpen_iUnion fun m => isOpen_interior.union ((hΦ_m_props m).2.2.1 (O_slab m) (hOpenBox _ _) ?_)
    intro u hu i
    have hi := hu i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, O_slab, O_dehn, hMk0, hMk1, hMk2] at hi ⊢ <;>
      exact ⟨by linarith, by linarith⟩
  let K_loc_img : ℤ → Set R3 := fun M₀ =>
    W_m (M₀ - 1) ∪ (Φ_m M₀ '' D_m M₀ ∪ (W_m M₀ ∪ (Φ_m (M₀ + 1) '' D_m (M₀ + 1) ∪ W_m (M₀ + 1))))

  have hComp_Kloc : ∀ M₀ : ℤ, IsCompact (K_loc_img M₀) := by
    intro M₀
    have hCD : ∀ m : ℤ, IsCompact (Φ_m m '' D_m m) := fun m =>
      (hCompactBox _ _).image_of_continuousOn ((hΦ_m_props m).1.1.mono (hDm_sub_Bdehn m))
    exact (hW_m_spec (M₀ - 1)).1.union
      ((hCD M₀).union ((hW_m_spec M₀).1.union ((hCD (M₀ + 1)).union (hW_m_spec (M₀ + 1)).1)))

  have hLoc_inter_eq : ∀ M₀ : ℤ,
      let U_loc : Set R3 := h_tilde '' {w ∈ C_in_cyl | 4 * (M₀ : ℝ) - 1 < w 2 ∧ w 2 < 4 * (M₀ : ℝ) + 5}
      U_loc ∩ O_cov = U_loc ∩ K_loc_img M₀ := by
    intro M₀ U_loc
    ext y
    constructor
    · rintro ⟨⟨w, ⟨hw_in, hw_lo, hw_hi⟩, hw_eq⟩, ⟨u, hu_in, rfl⟩⟩
      refine ⟨⟨w, ⟨hw_in, hw_lo, hw_hi⟩, hw_eq⟩, ?_⟩
      have hw_inv : h_tilde_inv (F_2 u) = w := by rw [← hw_eq, hLeft_htilde]
      let m : ℤ := Int.floor ((u 2 + 1 / 8) / 4)
      have hm_lo : 4 * (m : ℝ) - 1 / 8 ≤ u 2 := by
        have := Int.floor_le ((u 2 + 1 / 8) / 4); dsimp [m]; linarith
      have hm_hi : u 2 < 4 * ((m + 1 : ℤ) : ℝ) - 1 / 8 := by
        have := Int.lt_floor_add_one ((u 2 + 1 / 8) / 4); dsimp [m]; push_cast; linarith
      by_cases hd : u 2 ≤ 4 * (m : ℝ) + 1 / 8
      · have hF : F_2 u = Φ_m m u := (hF2_in_branch u hu_in).1 hd
        have hu_Dm : u ∈ D_m m := fun i => by
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, D_m, hMk0, hMk1, hMk2]
          · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hu_in))
          · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hu_in))
          · exact ⟨hm_lo, hd⟩
        have hw_bd := (abs_lt.mp (hΦ_m_in_cyl m u (hDm_sub_Bdehn m hu_Dm) hu_in).2.2)
        rw [← hF, hw_inv] at hw_bd
        have hm_range : (M₀ : ℝ) - 7 / 16 < (m : ℝ) ∧ (m : ℝ) < (M₀ : ℝ) + 23 / 16 :=
          ⟨by linarith, by linarith⟩
        have hm_int : M₀ ≤ m ∧ m ≤ M₀ + 1 := by
          constructor
          · by_contra hlt; have : (m : ℝ) ≤ (M₀ : ℝ) - 1 := by exact_mod_cast (show m ≤ M₀ - 1 by omega)
            linarith
          · by_contra hgt; have : (M₀ : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (show M₀ + 2 ≤ m by omega)
            linarith
        have hm_cases : m = M₀ ∨ m = M₀ + 1 := by omega
        rcases hm_cases with hm_eq | hm_eq
        · rw [hm_eq] at hF hu_Dm
          exact Or.inr (Or.inl (hF ▸ ⟨u, hu_Dm, rfl⟩))
        · rw [hm_eq] at hF hu_Dm
          exact Or.inr (Or.inr (Or.inr (Or.inl (hF ▸ ⟨u, hu_Dm, rfl⟩))))
      · have hF : F_2 u = G_cube m (K_m_inv m u) := (hF2_in_branch u hu_in).2 (not_le.mp hd)
        have hyW : F_2 u ∈ W_m m := by
          rw [hF, ← (hG_cube_spec m).2.2.1]
          exact ⟨_, fun i => le_of_lt (hKmInv_Sopen m u hu_in (not_le.mp hd) hm_hi i), rfl⟩
        have hw_bd := (hW_m_bounds m).1 _ hyW
        rw [hw_inv] at hw_bd
        have hm_range : (M₀ : ℝ) - 23 / 16 < (m : ℝ) ∧ (m : ℝ) < (M₀ : ℝ) + 23 / 16 :=
          ⟨by linarith [hw_bd.2.2.2], by linarith [hw_bd.2.2.1]⟩
        have hm_int : M₀ - 1 ≤ m ∧ m ≤ M₀ + 1 := by
          constructor
          · by_contra hlt; have : (m : ℝ) ≤ (M₀ : ℝ) - 2 := by exact_mod_cast (show m ≤ M₀ - 2 by omega)
            linarith
          · by_contra hgt; have : (M₀ : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (show M₀ + 2 ≤ m by omega)
            linarith
        have hm_cases : m = M₀ - 1 ∨ m = M₀ ∨ m = M₀ + 1 := by omega
        rcases hm_cases with hm_eq | hm_eq | hm_eq
        · rw [hm_eq] at hyW; exact Or.inl hyW
        · rw [hm_eq] at hyW; exact Or.inr (Or.inr (Or.inl hyW))
        · rw [hm_eq] at hyW; exact Or.inr (Or.inr (Or.inr (Or.inr hyW)))
    · rintro ⟨hy_loc, hyK⟩
      refine ⟨hy_loc, ?_⟩
      rcases hy_loc with ⟨w, ⟨hw_in, _, _⟩, rfl⟩
      have hw_lt : max (|(h_tilde_inv (h_tilde w)) 0|) (|(h_tilde_inv (h_tilde w)) 1|) < c_η := by
        rwa [hLeft_htilde]
      have hFromW : ∀ m : ℤ, h_tilde w ∈ W_m m → h_tilde w ∈ O_cov := by
        intro m hyWm
        rw [← (hG_cube_spec m).2.2.1] at hyWm
        rcases hyWm with ⟨z, hz_c1, hz_eq⟩
        let u := K_m m z
        have hu_S : u ∈ S_fill m := by
          intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, u, K_m, S_fill, hMk0, hMk1, hMk2]
          · exact abs_le.mp (by rw [hAbs_kappa, ← hk1]; exact hMono_k.monotone (hz_c1 0))
          · exact abs_le.mp (by rw [hAbs_kappa, ← hk1]; exact hMono_k.monotone (hz_c1 1))
          · rcases abs_le.mp (hz_c1 2) with ⟨ha, hb⟩; push_cast; exact ⟨by linarith, by linarith⟩
        have hFu : F_2 u = h_tilde w := by
          rw [hF2_on_Sfill m hu_S]; dsimp only [u]; rw [(hKm_props m).2.2.1 z, hz_eq]
        have hu_in : u ∈ C_in_cyl := by
          by_contra hge
          change ¬ (max (|u 0|) (|u 1|) < c_η) at hge
          have hFu' : F_2 u = h_tilde u := hF2_on_Cout (not_lt.mp hge)
          rw [← hFu, hFu', hLeft_htilde] at hw_lt
          exact hge hw_lt
        exact ⟨u, hu_in, hFu⟩
      have hFromD : ∀ m : ℤ, h_tilde w ∈ Φ_m m '' D_m m → h_tilde w ∈ O_cov := by
        rintro m ⟨u, hu_Dm, hu_eq⟩
        have hFu : F_2 u = h_tilde w := (hF2_on_Dm m hu_Dm).trans hu_eq
        have hu_in : u ∈ C_in_cyl := by
          by_contra hge
          change ¬ (max (|u 0|) (|u 1|) < c_η) at hge
          have hFu' : F_2 u = h_tilde u := hF2_on_Cout (not_lt.mp hge)
          rw [← hFu, hFu', hLeft_htilde] at hw_lt
          exact hge hw_lt
        exact ⟨u, hu_in, hFu⟩
      rcases hyK with h1 | h2 | h3 | h4 | h5
      · exact hFromW (M₀ - 1) h1
      · exact hFromD M₀ h2
      · exact hFromW M₀ h3
      · exact hFromD (M₀ + 1) h4
      · exact hFromW (M₀ + 1) h5

  have hOpen_Uin_diff : IsOpen (U_in \ O_cov) := by
    rw [isOpen_iff_mem_nhds]
    rintro y₀ ⟨⟨w₀, hw₀_in, rfl⟩, hy₀_not⟩
    let M₀ : ℤ := Int.floor (w₀ 2 / 4)
    let U_loc : Set R3 := h_tilde '' {w ∈ C_in_cyl | 4 * (M₀ : ℝ) - 1 < w 2 ∧ w 2 < 4 * (M₀ : ℝ) + 5}
    have hOpen_Uloc : IsOpen U_loc :=
      hOpen_htilde _ ((isOpen_lt ((hCont_coord 0).abs.max (hCont_coord 1).abs) continuous_const).inter
        ((isOpen_lt continuous_const (hCont_coord 2)).inter (isOpen_lt (hCont_coord 2) continuous_const)))
    have hy₀_Uloc : h_tilde w₀ ∈ U_loc := by
      refine ⟨w₀, ⟨hw₀_in, ?_, ?_⟩, rfl⟩
      · have := Int.floor_le (w₀ 2 / 4); dsimp [M₀]; linarith
      · have := Int.lt_floor_add_one (w₀ 2 / 4); dsimp [M₀]; linarith
    have hOpen_diff : IsOpen (U_loc \ K_loc_img M₀) := hOpen_Uloc.sdiff (hComp_Kloc M₀).isClosed
    have hy₀_notK : h_tilde w₀ ∉ K_loc_img M₀ := by
      intro hK
      have hInInter : h_tilde w₀ ∈ U_loc ∩ K_loc_img M₀ := ⟨hy₀_Uloc, hK⟩
      rw [← hLoc_inter_eq M₀] at hInInter
      exact hy₀_not hInInter.2
    refine Filter.mem_of_superset (hOpen_diff.mem_nhds ⟨hy₀_Uloc, hy₀_notK⟩) ?_
    rintro y ⟨hy_loc, hy_nK⟩
    refine ⟨?_, fun hy_cov => hy_nK ((hLoc_inter_eq M₀ ▸ ⟨hy_loc, hy_cov⟩ : y ∈ U_loc ∩ K_loc_img M₀).2)⟩
    rcases hy_loc with ⟨w, ⟨hw_in, _, _⟩, rfl⟩
    exact ⟨w, hw_in, rfl⟩

  have hOcov_eq_Uin : O_cov = U_in := by
    apply Set.Subset.antisymm hOcov_sub_Uin
    have h0_in : (0 : R3) ∈ C_in_cyl := by simp [C_in_cyl, hc_η_pos]
    have hNonempty : (U_in ∩ O_cov).Nonempty := ⟨F_2 0, hOcov_sub_Uin ⟨0, h0_in, rfl⟩, ⟨0, h0_in, rfl⟩⟩
    exact hPre_Uin.subset_left_of_subset_union hOpen_Ocov hOpen_Uin_diff
      (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1)
      (fun y hy => by by_cases hc : y ∈ O_cov; exact Or.inl hc; exact Or.inr ⟨hy, hc⟩)
      hNonempty

  have hRange_F2 : Set.range F_2 = U_slab2 := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      by_cases hlat : c_η ≤ max (|u 0|) (|u 1|)
      · rw [hF2_on_Cout hlat]; exact hMem_htilde u
      · exact (hF2_in_cyl_props u (not_le.mp hlat)).1
    · intro hyU
      let w : R3 := h_tilde_inv y
      by_cases hlat : c_η ≤ max (|w 0|) (|w 1|)
      · exact ⟨w, (hF2_on_Cout hlat).trans (hRight_htilde y hyU)⟩
      · have hy_Uin : y ∈ U_in := ⟨w, not_le.mp hlat, hRight_htilde y hyU⟩
        rw [← hOcov_eq_Uin] at hy_Uin
        rcases hy_Uin with ⟨u, _, rfl⟩
        exact ⟨u, rfl⟩

  let F_2_inv_raw : R3 → R3 := fun y =>
    if h : y ∈ Set.range F_2 then Classical.choose h else 0
  have hLeft_F2_raw : ∀ u : R3, F_2_inv_raw (F_2 u) = u := by
    intro u
    have hm : F_2 u ∈ Set.range F_2 := ⟨u, rfl⟩
    dsimp [F_2_inv_raw]; rw [dif_pos hm]
    exact hInj_F2 (Classical.choose_spec hm)
  have hRight_F2_raw : ∀ y ∈ U_slab2, F_2 (F_2_inv_raw y) = y := by
    intro y hy
    have hm : y ∈ Set.range F_2 := by rwa [hRange_F2]
    dsimp [F_2_inv_raw]; rw [dif_pos hm]
    exact Classical.choose_spec hm

  have hContOn_F2inv_raw : ContinuousOn F_2_inv_raw U_slab2 := by
    intro y₀ hy₀
    let w₀ : R3 := h_tilde_inv y₀
    let M₀ : ℤ := Int.floor (w₀ 2 / 4)
    have hCont_W : ∀ m : ℤ, ContinuousOn F_2_inv_raw (W_m m) := by
      intro m
      have hImgS : F_2 '' S_fill m = W_m m := by
        rw [(hF2_on_Sfill m).image_eq, ← (hG_cube_spec m).2.2.1]
        ext y; constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨K_m_inv m u, hKmInv_Sfill m u hu, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          refine ⟨K_m m z, ?_, by simp [(hKm_props m).2.2.1 z]⟩
          intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, S_fill, K_m, hMk0, hMk1, hMk2]
          · exact abs_le.mp (by rw [hAbs_kappa, ← hk1]; exact hMono_k.monotone (hz 0))
          · exact abs_le.mp (by rw [hAbs_kappa, ← hk1]; exact hMono_k.monotone (hz 1))
          · rcases abs_le.mp (hz 2) with ⟨ha, hb⟩; push_cast; exact ⟨by linarith, by linarith⟩
      rw [← hImgS]
      exact (hCompactBij (S_fill m) (hCompactBox _ _) F_2 hCont_F2.continuousOn
        hInj_F2.injOn).2.1 F_2_inv_raw (fun u _ => hLeft_F2_raw u)
    have hCont_D : ∀ m : ℤ, ContinuousOn F_2_inv_raw (Φ_m m '' D_m m) := by
      intro m
      have hImgD : F_2 '' D_m m = Φ_m m '' D_m m := (hF2_on_Dm m).image_eq
      rw [← hImgD]
      exact (hCompactBij (D_m m) (hCompactBox _ _) F_2 hCont_F2.continuousOn
        hInj_F2.injOn).2.1 F_2_inv_raw (fun u _ => hLeft_F2_raw u)
    have hCD_cl : ∀ m : ℤ, IsClosed (Φ_m m '' D_m m) := fun m =>
      ((hCompactBox _ _).image_of_continuousOn ((hΦ_m_props m).1.1.mono (hDm_sub_Bdehn m))).isClosed
    have hCW_cl : ∀ m : ℤ, IsClosed (W_m m) := fun m => (hW_m_spec m).1.isClosed
    have hCont_Kloc : ContinuousOn F_2_inv_raw (K_loc_img M₀) :=
      (hCont_W (M₀ - 1)).union_of_isClosed
        ((hCont_D M₀).union_of_isClosed
          ((hCont_W M₀).union_of_isClosed
            ((hCont_D (M₀ + 1)).union_of_isClosed (hCont_W (M₀ + 1)) (hCD_cl _) (hCW_cl _))
            (hCW_cl _) ((hCD_cl _).union (hCW_cl _)))
          (hCD_cl _) ((hCW_cl _).union ((hCD_cl _).union (hCW_cl _))))
        (hCW_cl _) ((hCD_cl _).union ((hCW_cl _).union ((hCD_cl _).union (hCW_cl _))))
    let b_max : ℝ := max (|tau1 (4 * (M₀ : ℝ) - 1)|) (|tau1 (4 * (M₀ : ℝ) + 5)|)
    have hb_lt2 : b_max < 2 := max_lt (hTau1_abs_lt2 _) (hTau1_abs_lt2 _)
    let Z_out : Set R3 :=
      {y : R3 | c_η ≤ max (|(h_inv y) 0|) (|(h_inv y) 1|) ∧ |(h_inv y) 2| ≤ b_max}
    have hClosed_Zout : IsClosed Z_out :=
      (isClosed_le continuous_const (((hCont_coord 0).comp hCont_hinv).abs.max ((hCont_coord 1).comp hCont_hinv).abs)).inter
        (isClosed_le ((hCont_coord 2).comp hCont_hinv).abs continuous_const)
    have hZout_sub_U : Z_out ⊆ U_slab2 := fun y hy => lt_of_le_of_lt hy.2 hb_lt2
    have hCont_Zout : ContinuousOn F_2_inv_raw Z_out := by
      refine (hContOn_htinv.mono hZout_sub_U).congr (fun y hy => ?_)
      have hyU : y ∈ U_slab2 := hZout_sub_U hy
      have hlat : c_η ≤ max (|(h_tilde_inv y) 0|) (|(h_tilde_inv y) 1|) := by
        simpa only [h_tilde_inv, psiVertInv, hMk0, hMk1] using hy.1
      have hFy : F_2 (h_tilde_inv y) = y := (hF2_on_Cout hlat).trans (hRight_htilde y hyU)
      calc F_2_inv_raw y = F_2_inv_raw (F_2 (h_tilde_inv y)) := by rw [hFy]
        _ = h_tilde_inv y := hLeft_F2_raw _
    have hCont_All : ContinuousOn F_2_inv_raw (K_loc_img M₀ ∪ Z_out) :=
      hCont_Kloc.union_of_isClosed hCont_Zout (hComp_Kloc M₀).isClosed hClosed_Zout
    let V_nbd : Set R3 := h_tilde '' {w : R3 | 4 * (M₀ : ℝ) - 1 < w 2 ∧ w 2 < 4 * (M₀ : ℝ) + 5}
    have hOpen_Vnbd : IsOpen V_nbd :=
      hOpen_htilde _ ((isOpen_lt continuous_const (hCont_coord 2)).inter (isOpen_lt (hCont_coord 2) continuous_const))
    have hy₀_Vnbd : y₀ ∈ V_nbd := by
      refine ⟨w₀, ⟨?_, ?_⟩, hRight_htilde y₀ hy₀⟩
      · have := Int.floor_le (w₀ 2 / 4); dsimp [M₀]; linarith
      · have := Int.lt_floor_add_one (w₀ 2 / 4); dsimp [M₀]; linarith
    have hSub_All : V_nbd ⊆ K_loc_img M₀ ∪ Z_out := by
      rintro _ ⟨w, ⟨hw_lo, hw_hi⟩, rfl⟩
      by_cases hlat : c_η ≤ max (|w 0|) (|w 1|)
      · right
        have hinv_eq : h_inv (h_tilde w) = psiVert w := hLeft_h _
        change c_η ≤ max (|(h_inv (h_tilde w)) 0|) (|(h_inv (h_tilde w)) 1|) ∧ |(h_inv (h_tilde w)) 2| ≤ b_max
        rw [hinv_eq]
        refine ⟨by simpa only [psiVert, hMk0, hMk1] using hlat, ?_⟩
        simp only [psiVert, hMk2]
        have htau_lo : tau1 (4 * (M₀ : ℝ) - 1) < tau1 (w 2) := hMono_tau1 hw_lo
        have htau_hi : tau1 (w 2) < tau1 (4 * (M₀ : ℝ) + 5) := hMono_tau1 hw_hi
        have hb1 : |tau1 (4 * (M₀ : ℝ) - 1)| ≤ b_max := le_max_left _ _
        have hb2 : |tau1 (4 * (M₀ : ℝ) + 5)| ≤ b_max := le_max_right _ _
        exact abs_le.mpr ⟨by linarith [(abs_le.mp hb1).1], by linarith [(abs_le.mp hb2).2]⟩
      · left
        have hw_in : w ∈ C_in_cyl := not_le.mp hlat
        have hy_Uloc : h_tilde w ∈ h_tilde '' {w' ∈ C_in_cyl | 4 * (M₀ : ℝ) - 1 < w' 2 ∧ w' 2 < 4 * (M₀ : ℝ) + 5} :=
          ⟨w, ⟨hw_in, hw_lo, hw_hi⟩, rfl⟩
        have hy_Uin : h_tilde w ∈ U_in := ⟨w, hw_in, rfl⟩
        rw [← hOcov_eq_Uin] at hy_Uin
        exact ((hLoc_inter_eq M₀).subset ⟨hy_Uloc, hy_Uin⟩).2
    exact ((hCont_All.mono hSub_All).continuousAt (hOpen_Vnbd.mem_nhds hy₀_Vnbd)).continuousWithinAt

  obtain ⟨F_2_inv, hLeft_F2, hRight_F2, hContOn_F2inv⟩ :
      ∃ F_2_inv : R3 → R3,
        (∀ u : R3, F_2_inv (F_2 u) = u) ∧
        (∀ y ∈ U_slab2, F_2 (F_2_inv y) = y) ∧
        ContinuousOn F_2_inv U_slab2 :=
    ⟨F_2_inv_raw, hLeft_F2_raw, hRight_F2_raw, hContOn_F2inv_raw⟩
  clear hContOn_F2inv_raw hRight_F2_raw hLeft_F2_raw F_2_inv_raw
    hOcov_eq_Uin hOpen_Uin_diff hLoc_inter_eq hComp_Kloc K_loc_img
    hOpen_Ocov hOcov_sub_Uin O_cov hPre_Uin hOpen_Uin U_in
    hInj_F2 hF2_in_cyl_props
    hDisj_intW_pair hDisj_intW_succ hDisj_Tm_intW hDisj_Thi_Wm hDisj_Tlo_Wm T_m_hi T_m_lo T_m
    hb_bi_tag C_bi

  
  let g_2 : R3 → R3 := fun u => F_2_inv (h_tilde u)
  let g_2_inv : R3 → R3 := fun w => h_tilde_inv (F_2 w)
  have hMem_F2 : ∀ w : R3, F_2 w ∈ U_slab2 := fun w => hRange_F2 ▸ ⟨w, rfl⟩
  have hCont_g2 : Continuous g_2 := hContOn_F2inv.comp_continuous hCont_htilde hMem_htilde
  have hCont_g2inv : Continuous g_2_inv := hContOn_htinv.comp_continuous hCont_F2 hMem_F2
  have hLeft_g2 : ∀ u : R3, g_2_inv (g_2 u) = u := by
    intro u; dsimp [g_2, g_2_inv]; rw [hRight_F2 _ (hMem_htilde u), hLeft_htilde]
  have hRight_g2 : ∀ w : R3, g_2 (g_2_inv w) = w := by
    intro w; dsimp [g_2, g_2_inv]; rw [hRight_htilde _ (hMem_F2 w), hLeft_F2]
  have hCollar_g2 : ∀ u : R3, c_η ≤ max (|u 0|) (|u 1|) → g_2 u = u := by
    intro u hlat; dsimp [g_2]; rw [← hF2_on_Cout hlat, hLeft_F2]

  have hDrift_g2 : ∀ u : R3, |(g_2 u) 2 - u 2| ≤ 6 := by
    intro u
    let w : R3 := g_2 u
    have hu_eq : u = h_tilde_inv (F_2 w) := (hLeft_g2 u).symm
    change |w 2 - u 2| ≤ 6
    rw [hu_eq]
    by_cases hlat : c_η ≤ max (|w 0|) (|w 1|)
    · rw [hF2_on_Cout hlat, hLeft_htilde]; norm_num
    · have hw_in : max (|w 0|) (|w 1|) < c_η := not_le.mp hlat
      let m : ℤ := Int.floor ((w 2 + 1 / 8) / 4)
      have hm_lo : 4 * (m : ℝ) - 1 / 8 ≤ w 2 := by
        have := Int.floor_le ((w 2 + 1 / 8) / 4); dsimp [m]; linarith
      have hm_hi : w 2 < 4 * ((m + 1 : ℤ) : ℝ) - 1 / 8 := by
        have := Int.lt_floor_add_one ((w 2 + 1 / 8) / 4); dsimp [m]; push_cast; linarith
      by_cases hd : w 2 ≤ 4 * (m : ℝ) + 1 / 8
      · have hFw : F_2 w = Φ_m m w := (hF2_in_branch w hw_in).1 hd
        have hw_Dm : w ∈ D_m m := fun i => by
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, D_m, hMk0, hMk1, hMk2]
          · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hw_in))
          · exact abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hw_in))
          · exact ⟨hm_lo, hd⟩
        have hw_bd := (abs_lt.mp (hΦ_m_in_cyl m w (hDm_sub_Bdehn m hw_Dm) hw_in).2.2)
        rw [hFw]
        exact abs_le.mpr ⟨by linarith [hw_bd.1, hw_bd.2], by linarith [hw_bd.1, hw_bd.2]⟩
      · have hFw : F_2 w = G_cube m (K_m_inv m w) := (hF2_in_branch w hw_in).2 (not_le.mp hd)
        have hyW : F_2 w ∈ W_m m := by
          rw [hFw, ← (hG_cube_spec m).2.2.1]
          exact ⟨_, fun i => le_of_lt (hKmInv_Sopen m w hw_in (not_le.mp hd) hm_hi i), rfl⟩
        have hw_bd := (hW_m_bounds m).1 _ hyW
        push_cast at hm_hi
        exact abs_le.mpr ⟨by linarith [hw_bd.2.2.1, hw_bd.2.2.2], by linarith [hw_bd.2.2.1, hw_bd.2.2.2]⟩

  have hPA_F2_core : IsPiecewiseAffineMapOn (twoHandleBox 1 1) F_2 := by
    let qLat : Fin 4 → ℝ := fun k =>
      match k.val with | 0 => -c_η | 1 => -c_in | 2 => c_in | _ + 3 => c_η
    have hqLat_mono : StrictMono qLat := by
      intro i j hij; fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> dsimp [qLat] <;> linarith
    have hDisjQ : ∀ a₁ a₂ : Fin 3, a₁ ≠ a₂ →
        Disjoint (Set.Ioo (qLat a₁.castSucc) (qLat a₁.succ))
                 (Set.Ioo (qLat a₂.castSucc) (qLat a₂.succ)) := by
      intro a₁ a₂ hne; rw [Set.disjoint_left]; intro t ht1 ht2
      rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
      · have hle : a₁.succ ≤ a₂.castSucc := hlt
        linarith [hqLat_mono.monotone hle, ht1.2, ht2.1]
      · exact hne rfl
      · have hle : a₂.succ ≤ a₁.castSucc := hgt
        linarith [hqLat_mono.monotone hle, ht2.2, ht1.1]
    
    let mkFin3 : ℕ → Fin 3 := fun x => ⟨min x 2, by omega⟩
    let L23 : List (ℕ × ℕ × ℕ) :=
      [(0, 0, 0), (0, 1, 0), (0, 2, 0), (0, 3, 0), (1, 0, 0)] ++
      ((List.range 3).flatMap (fun a => (List.range 3).map (fun b => (2, a, b)))) ++
      ((List.range 3).flatMap (fun a => (List.range 3).map (fun b => (3, a, b))))
    let lo23 : ℕ × ℕ × ℕ → R3 := fun idx =>
      match idx.1, idx.2.1, idx.2.2 with
      | 0, 0, _ => BraidClosure.mkR3 c_η (-1) (-1)
      | 0, 1, _ => BraidClosure.mkR3 (-1) (-1) (-1)
      | 0, 2, _ => BraidClosure.mkR3 (-c_η) c_η (-1)
      | 0, _ + 3, _ => BraidClosure.mkR3 (-c_η) (-1) (-1)
      | 1, _, _ => BraidClosure.mkR3 (-c_η) (-c_η) (-1 / 8)
      | 2, a, b =>
          BraidClosure.mkR3 (qLat (mkFin3 a).castSucc) (qLat (mkFin3 b).castSucc) (1 / 8)
      | _ + 3, a, b =>
          BraidClosure.mkR3 (qLat (mkFin3 a).castSucc) (qLat (mkFin3 b).castSucc) (-1)
    let hi23 : ℕ × ℕ × ℕ → R3 := fun idx =>
      match idx.1, idx.2.1, idx.2.2 with
      | 0, 0, _ => BraidClosure.mkR3 1 1 1
      | 0, 1, _ => BraidClosure.mkR3 (-c_η) 1 1
      | 0, 2, _ => BraidClosure.mkR3 c_η 1 1
      | 0, _ + 3, _ => BraidClosure.mkR3 c_η (-c_η) 1
      | 1, _, _ => BraidClosure.mkR3 c_η c_η (1 / 8)
      | 2, a, b =>
          BraidClosure.mkR3 (qLat (mkFin3 a).succ) (qLat (mkFin3 b).succ) 1
      | _ + 3, a, b =>
          BraidClosure.mkR3 (qLat (mkFin3 a).succ) (qLat (mkFin3 b).succ) (-1 / 8)
    have hNodup23 : L23.Nodup := by decide
    have hMemL23_iff : ∀ idx, idx ∈ L23 ↔
        (idx.1 = 0 ∧ idx.2.1 < 4 ∧ idx.2.2 = 0) ∨
        (idx = (1, 0, 0)) ∨
        (idx.1 = 2 ∧ idx.2.1 < 3 ∧ idx.2.2 < 3) ∨
        (idx.1 = 3 ∧ idx.2.1 < 3 ∧ idx.2.2 < 3) := by
      rintro ⟨t, a, b⟩
      simp only [L23, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
      constructor
      · rintro (((h0 | h1 | h2 | h3 | h4) | ⟨a', ha', b', hb', rfl, rfl, rfl⟩) | ⟨a', ha', b', hb', rfl, rfl, rfl⟩)
        · rcases h0 with ⟨rfl, rfl, rfl⟩; exact Or.inl ⟨rfl, by omega, rfl⟩
        · rcases h1 with ⟨rfl, rfl, rfl⟩; exact Or.inl ⟨rfl, by omega, rfl⟩
        · rcases h2 with ⟨rfl, rfl, rfl⟩; exact Or.inl ⟨rfl, by omega, rfl⟩
        · rcases h3 with ⟨rfl, rfl, rfl⟩; exact Or.inl ⟨rfl, by omega, rfl⟩
        · rcases h4 with ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, ha', hb'⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, ha', hb'⟩))
      · rintro (⟨rfl, ha, rfl⟩ | h1 | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩)
        · left; left; interval_cases a <;> simp
        · rcases h1 with ⟨rfl, rfl, rfl⟩
          left; left; simp
        · left; right; exact ⟨a, ha, b, hb, rfl, rfl, rfl⟩
        · right; exact ⟨a, ha, b, hb, rfl, rfl, rfl⟩
    have hLt23 : ∀ idx ∈ L23, ∀ i : Fin 3, lo23 idx i < hi23 idx i := by
      rintro ⟨t, a, b⟩ hmem i
      rcases (hMemL23_iff (t, a, b)).mp hmem with ⟨rfl, ha, rfl⟩ | h1 | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩
      · interval_cases a <;> fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo23, hi23, hMk0, hMk1, hMk2] <;> linarith
      · rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
        fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo23, hi23, hMk0, hMk1, hMk2] <;> linarith
      · fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo23, hi23, hMk0, hMk1, hMk2]
        · exact hqLat_mono Fin.castSucc_lt_succ
        · exact hqLat_mono Fin.castSucc_lt_succ
        · norm_num
      · fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo23, hi23, hMk0, hMk1, hMk2]
        · exact hqLat_mono Fin.castSucc_lt_succ
        · exact hqLat_mono Fin.castSucc_lt_succ
        · norm_num
    have hInnerBounds : ∀ t ∈ ({1, 2, 3} : Set ℕ), ∀ a < 3, ∀ b < 3,
        (t = 1 → a = 0 ∧ b = 0) →
        ∀ u ∈ openBox3 (lo23 (t, a, b)) (hi23 (t, a, b)),
          |u 0| < c_η ∧ |u 1| < c_η := by
      intro t ht a ha b hb _ u hu
      have h0 := hu 0; have h1 := hu 1
      have ha_lo : -c_η ≤ qLat (mkFin3 a).castSucc := hqLat_mono.monotone (Fin.zero_le _)
      have ha_hi : qLat (mkFin3 a).succ ≤ c_η := hqLat_mono.monotone (Fin.le_last _)
      have hb_lo : -c_η ≤ qLat (mkFin3 b).castSucc := hqLat_mono.monotone (Fin.zero_le _)
      have hb_hi : qLat (mkFin3 b).succ ≤ c_η := hqLat_mono.monotone (Fin.le_last _)
      rcases ht with rfl | rfl | rfl
      · simp only [lo23, hi23, hMk0, hMk1] at h0 h1
        exact ⟨abs_lt.mpr h0, abs_lt.mpr h1⟩
      · simp only [lo23, hi23, hMk0, hMk1] at h0 h1
        exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      · simp only [lo23, hi23, hMk0, hMk1] at h0 h1
        exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    have hRimOuter : ∀ a < 4, ∀ u ∈ openBox3 (lo23 (0, a, 0)) (hi23 (0, a, 0)),
        c_η < max (|u 0|) (|u 1|) := by
      intro a ha u hu
      have h0 := hu 0; have h1 := hu 1
      interval_cases a <;> simp only [lo23, hi23, hMk0, hMk1] at h0 h1
      · exact lt_of_lt_of_le (lt_of_lt_of_le h0.1 (le_abs_self _)) (le_max_left _ _)
      · exact lt_of_lt_of_le (by linarith [neg_le_abs (u 0)]) (le_max_left _ _)
      · exact lt_of_lt_of_le (lt_of_lt_of_le h1.1 (le_abs_self _)) (le_max_right _ _)
      · exact lt_of_lt_of_le (by linarith [neg_le_abs (u 1)]) (le_max_right _ _)
    have ha0_rim : ∀ a b, (0, a, b) ∈ L23 → a < 4 ∧ b = 0 := by
      intro a b hm
      rcases (hMemL23_iff (0, a, b)).mp hm with ⟨_, h1, h2⟩ | h | ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨h1, h2⟩
      · nomatch h
      · nomatch h
      · nomatch h
    have hDisj23 : ∀ p₁ ∈ L23, ∀ p₂ ∈ L23, p₁ ≠ p₂ →
        Disjoint (openBox3 (lo23 p₁) (hi23 p₁)) (openBox3 (lo23 p₂) (hi23 p₂)) := by
      rintro ⟨t₁, a₁, b₁⟩ hm₁ ⟨t₂, a₂, b₂⟩ hm₂ hne
      rw [Set.disjoint_left]; intro u hu₁ hu₂
      by_cases ht10 : t₁ = 0
      · subst ht10
        rcases ha0_rim a₁ b₁ hm₁ with ⟨ha₁, rfl⟩
        have hout₁ := hRimOuter a₁ ha₁ u hu₁
        by_cases ht20 : t₂ = 0
        · subst ht20
          rcases ha0_rim a₂ b₂ hm₂ with ⟨ha₂, rfl⟩
          have ha_ne : a₁ ≠ a₂ := fun h => hne (by subst h; rfl)
          have h10 := hu₁ 0; have h11 := hu₁ 1; have h20 := hu₂ 0; have h21 := hu₂ 1
          interval_cases a₁ <;> interval_cases a₂ <;>
            (try exact absurd rfl ha_ne) <;>
            simp only [lo23, hi23, hMk0, hMk1] at h10 h11 h20 h21 <;> linarith
        · rcases (hMemL23_iff (t₂, a₂, b₂)).mp hm₂ with ⟨h, _⟩ | h1 | ⟨rfl, ha₂, hb₂⟩ | ⟨rfl, ha₂, hb₂⟩
          · exact ht20 h
          · rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
            have hin := hInnerBounds 1 (by simp) 0 (by omega) 0 (by omega) (fun _ => ⟨rfl, rfl⟩) u hu₂
            linarith [max_lt hin.1 hin.2]
          · have hin := hInnerBounds 2 (by simp) a₂ ha₂ b₂ hb₂ (by intro h; omega) u hu₂
            linarith [max_lt hin.1 hin.2]
          · have hin := hInnerBounds 3 (by simp) a₂ ha₂ b₂ hb₂ (by intro h; omega) u hu₂
            linarith [max_lt hin.1 hin.2]
      · by_cases ht20 : t₂ = 0
        · subst ht20
          rcases ha0_rim a₂ b₂ hm₂ with ⟨ha₂, rfl⟩
          have hout₂ := hRimOuter a₂ ha₂ u hu₂
          rcases (hMemL23_iff (t₁, a₁, b₁)).mp hm₁ with ⟨h, _⟩ | h1 | ⟨rfl, ha₁, hb₁⟩ | ⟨rfl, ha₁, hb₁⟩
          · exact ht10 h
          · rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
            have hin := hInnerBounds 1 (by simp) 0 (by omega) 0 (by omega) (fun _ => ⟨rfl, rfl⟩) u hu₁
            linarith [max_lt hin.1 hin.2]
          · have hin := hInnerBounds 2 (by simp) a₁ ha₁ b₁ hb₁ (by intro h; omega) u hu₁
            linarith [max_lt hin.1 hin.2]
          · have hin := hInnerBounds 3 (by simp) a₁ ha₁ b₁ hb₁ (by intro h; omega) u hu₁
            linarith [max_lt hin.1 hin.2]
        · 
          have h1_cases : (t₁ = 1 ∧ a₁ = 0 ∧ b₁ = 0) ∨ (t₁ = 2 ∧ a₁ < 3 ∧ b₁ < 3) ∨ (t₁ = 3 ∧ a₁ < 3 ∧ b₁ < 3) := by
            rcases (hMemL23_iff (t₁, a₁, b₁)).mp hm₁ with ⟨h, _⟩ | h1 | h2 | h3
            · exact absurd h ht10
            · rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3)
          have h2_cases : (t₂ = 1 ∧ a₂ = 0 ∧ b₂ = 0) ∨ (t₂ = 2 ∧ a₂ < 3 ∧ b₂ < 3) ∨ (t₂ = 3 ∧ a₂ < 3 ∧ b₂ < 3) := by
            rcases (hMemL23_iff (t₂, a₂, b₂)).mp hm₂ with ⟨h, _⟩ | h1 | h2 | h3
            · exact absurd h ht20
            · rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3)
          by_cases ht_eq : t₁ = t₂
          · subst ht_eq
            rcases h1_cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, ha₁, hb₁⟩ | ⟨rfl, ha₁, hb₁⟩
            · rcases h2_cases with ⟨_, rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hne rfl; omega; omega]
            · rcases h2_cases with ⟨h, _⟩ | ⟨_, ha₂, hb₂⟩ | ⟨h, _⟩
              · omega
              · by_cases ha : a₁ = a₂
                · have hb : mkFin3 b₁ ≠ mkFin3 b₂ := by
                    intro h; have : min b₁ 2 = min b₂ 2 := Fin.mk.inj h
                    have : b₁ = b₂ := by omega
                    exact hne (by subst ha this; rfl)
                  have u1_1 := hu₁ 1; have u2_1 := hu₂ 1
                  simp only [lo23, hi23, hMk1] at u1_1 u2_1
                  exact Set.disjoint_left.mp (hDisjQ (mkFin3 b₁) (mkFin3 b₂) hb) u1_1 u2_1
                · have ha_fin : mkFin3 a₁ ≠ mkFin3 a₂ := by
                    intro h; have : min a₁ 2 = min a₂ 2 := Fin.mk.inj h; omega
                  have u1_0 := hu₁ 0; have u2_0 := hu₂ 0
                  simp only [lo23, hi23, hMk0] at u1_0 u2_0
                  exact Set.disjoint_left.mp (hDisjQ (mkFin3 a₁) (mkFin3 a₂) ha_fin) u1_0 u2_0
              · omega
            · rcases h2_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ha₂, hb₂⟩
              · omega
              · omega
              · by_cases ha : a₁ = a₂
                · have hb : mkFin3 b₁ ≠ mkFin3 b₂ := by
                    intro h; have : min b₁ 2 = min b₂ 2 := Fin.mk.inj h
                    have : b₁ = b₂ := by omega
                    exact hne (by subst ha this; rfl)
                  have u1_1 := hu₁ 1; have u2_1 := hu₂ 1
                  simp only [lo23, hi23, hMk1] at u1_1 u2_1
                  exact Set.disjoint_left.mp (hDisjQ (mkFin3 b₁) (mkFin3 b₂) hb) u1_1 u2_1
                · have ha_fin : mkFin3 a₁ ≠ mkFin3 a₂ := by
                    intro h; have : min a₁ 2 = min a₂ 2 := Fin.mk.inj h; omega
                  have u1_0 := hu₁ 0; have u2_0 := hu₂ 0
                  simp only [lo23, hi23, hMk0] at u1_0 u2_0
                  exact Set.disjoint_left.mp (hDisjQ (mkFin3 a₁) (mkFin3 a₂) ha_fin) u1_0 u2_0
          · 
            have u1_2 := hu₁ 2; have u2_2 := hu₂ 2
            rcases h1_cases with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
              rcases h2_cases with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
              [exact ht_eq rfl;
               (simp only [lo23, hi23, hMk2] at u1_2 u2_2; linarith);
               (simp only [lo23, hi23, hMk2] at u1_2 u2_2; linarith);
               (simp only [lo23, hi23, hMk2] at u1_2 u2_2; linarith);
               exact ht_eq rfl;
               (simp only [lo23, hi23, hMk2] at u1_2 u2_2; linarith);
               (simp only [lo23, hi23, hMk2] at u1_2 u2_2; linarith);
               (simp only [lo23, hi23, hMk2] at u1_2 u2_2; linarith);
               exact ht_eq rfl]
    let slpKI : Fin 3 → ℝ := fun a =>
      match a.val with | 1 => 15 / (16 * c_in) | 0 => η⁻¹ | _ + 2 => η⁻¹
    let cstKI : Fin 3 → ℝ := fun a =>
      match a.val with
      | 0 => -(15 / 16 : ℝ) + c_in / η
      | 1 => 0
      | _ + 2 => (15 / 16 : ℝ) - c_in / η
    have hslpKI_pos : ∀ a : Fin 3, 0 < slpKI a := by
      intro a; fin_cases a <;> dsimp [slpKI]
      · exact inv_pos.mpr hη_pos
      · exact div_pos (by norm_num) (by linarith)
      · exact inv_pos.mpr hη_pos
    have hKappaInv_aff : ∀ (a : Fin 3) (y : ℝ),
        qLat a.castSucc ≤ y → y ≤ qLat a.succ → kappaInv y = slpKI a * y + cstKI a := by
      have hη_ne : η ≠ 0 := ne_of_gt hη_pos
      have hcin_ne : c_in ≠ 0 := ne_of_gt hc_in_pos
      intro a y hlo hhi
      fin_cases a <;> dsimp [qLat, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at hlo hhi
      · rcases lt_or_eq_of_le hhi with hlt | rfl
        · dsimp [kappaInv, slpKI, cstKI]; rw [if_pos hlt]; field_simp [hη_ne]; (try ring)
        · have hn1 : ¬ (-c_in < -c_in) := lt_irrefl _
          have hn2 : ¬ (c_in < -c_in) := by linarith
          dsimp [kappaInv, slpKI, cstKI]; rw [if_neg hn1, if_neg hn2]; field_simp [hcin_ne, hη_ne]; (try ring)
      · have hn1 : ¬ (y < -c_in) := not_lt.mpr hlo
        have hn2 : ¬ (c_in < y) := not_lt.mpr hhi
        dsimp [kappaInv, slpKI, cstKI]; rw [if_neg hn1, if_neg hn2]; ring
      · rcases lt_or_eq_of_le hlo with hlt | rfl
        · have hn1 : ¬ (y < -c_in) := by linarith
          dsimp [kappaInv, slpKI, cstKI]; rw [if_neg hn1, if_pos hlt]; field_simp [hη_ne]; (try ring)
        · have hn1 : ¬ (c_in < -c_in) := by linarith
          have hn2 : ¬ (c_in < c_in) := lt_irrefl _
          dsimp [kappaInv, slpKI, cstKI]; rw [if_neg hn1, if_neg hn2]; field_simp [hcin_ne, hη_ne]; (try ring)
    have hPA23_each : ∀ idx ∈ L23, IsPiecewiseAffineMapOn (closedBox3 (lo23 idx) (hi23 idx)) F_2 := by
      rintro ⟨t, a, b⟩ hmem
      rcases (hMemL23_iff (t, a, b)).mp hmem with ⟨rfl, ha, rfl⟩ | h1 | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩
      · 
        let s1 : R3 := BraidClosure.mkR3 1 1 1
        let c0 : R3 := BraidClosure.mkR3 0 0 0
        refine hDiagBoxPA _ _ s1 c0 (twoHandleRimCollar η 2) h F_2 (hLt23 _ hmem)
          (fun i => by fin_cases i <;> simp only [hFin0, hFin1, hFin2, s1, hMk0, hMk1, hMk2] <;> norm_num) ?_ hPA_h ?_
        · rintro _ ⟨u, hu, rfl⟩
          have hid : diagAffFwd s1 c0 u = u := by
            ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, hDiag_apply, s1, c0, hMk0, hMk1, hMk2] <;> ring
          rw [hid]
          have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
          interval_cases a <;> simp only [lo23, hi23, hMk0, hMk1, hMk2] at h0 h1 h2
          · exact ⟨le_trans (le_of_lt (by dsimp [c_η]; linarith : 1 - η < c_η))
              (le_trans h0.1 (le_trans (le_abs_self _) (le_max_left _ _))),
              max_le (abs_le.mpr ⟨by linarith, h0.2⟩) (abs_le.mpr h1), abs_le.mpr ⟨by linarith, by linarith⟩⟩
          · exact ⟨le_trans (le_of_lt (by dsimp [c_η]; linarith : 1 - η < c_η))
              (le_trans (by linarith) (le_trans (neg_le_abs _) (le_max_left _ _))),
              max_le (abs_le.mpr ⟨h0.1, by linarith⟩) (abs_le.mpr h1), abs_le.mpr ⟨by linarith, by linarith⟩⟩
          · exact ⟨le_trans (le_of_lt (by dsimp [c_η]; linarith : 1 - η < c_η))
              (le_trans h1.1 (le_trans (le_abs_self _) (le_max_right _ _))),
              max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, h1.2⟩),
              abs_le.mpr ⟨by linarith, by linarith⟩⟩
          · exact ⟨le_trans (le_of_lt (by dsimp [c_η]; linarith : 1 - η < c_η))
              (le_trans (by linarith) (le_trans (neg_le_abs _) (le_max_right _ _))),
              max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h1.1, by linarith⟩),
              abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · intro u hu
          have hid : diagAffFwd s1 c0 u = u := by
            ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, hDiag_apply, s1, c0, hMk0, hMk1, hMk2] <;> ring
          have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
          have hlat_u : c_η ≤ max (|u 0|) (|u 1|) ∧ |u 2| ≤ 1 := by
            interval_cases a <;> simp only [lo23, hi23, hMk0, hMk1, hMk2] at h0 h1 h2
            · exact ⟨le_trans h0.1 (le_trans (le_abs_self _) (le_max_left _ _)), abs_le.mpr h2⟩
            · exact ⟨le_trans (by linarith) (le_trans (neg_le_abs _) (le_max_left _ _)), abs_le.mpr h2⟩
            · exact ⟨le_trans h1.1 (le_trans (le_abs_self _) (le_max_right _ _)), abs_le.mpr h2⟩
            · exact ⟨le_trans (by linarith) (le_trans (neg_le_abs _) (le_max_right _ _)), abs_le.mpr h2⟩
          rw [hF2_on_Cout hlat_u.1]
          dsimp [h_tilde, Function.comp]
          rw [hPsiVert_id u hlat_u.2, hid]
      · 
        rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
        have hEqBox : closedBox3 (lo23 (1, 0, 0)) (hi23 (1, 0, 0)) = D_m 0 := by
          ext u; simp only [closedBox3, Set.mem_setOf_eq]
          refine forall_congr' fun i => ?_
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo23, hi23, D_m, hMk0, hMk1, hMk2] <;>
            exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
        rw [hEqBox]
        refine hPA_congr ?_ (hF2_on_Dm 0)
        exact poly_cell_partition_restriction_and_pullback.1 (D_m 0) (B_dehn 0) _ (Φ_m 0)
          (hSingleBoxPart _ _ (by intro i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, hMk0, hMk1, hMk2] <;> linarith))
          (hDm_sub_Bdehn 0) (hΦ_m_props 0).1
      · 
        let af : Fin 3 := mkFin3 a
        let bf : Fin 3 := mkFin3 b
        let s_v : R3 := BraidClosure.mkR3 (slpKI af) (slpKI bf) (8 / 15)
        let c_v : R3 := BraidClosure.mkR3 (cstKI af) (cstKI bf) (-16 / 15)
        have hSubS0 : closedBox3 (lo23 (2, a, b)) (hi23 (2, a, b)) ⊆ S_fill 0 := by
          intro u hu i
          have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
          simp only [lo23, hi23, hMk0, hMk1, hMk2] at h0 h1 h2
          have ha_lo : -c_η ≤ qLat af.castSucc := hqLat_mono.monotone (Fin.zero_le _)
          have ha_hi : qLat af.succ ≤ c_η := hqLat_mono.monotone (Fin.le_last _)
          have hb_lo : -c_η ≤ qLat bf.castSucc := hqLat_mono.monotone (Fin.zero_le _)
          have hb_hi : qLat bf.succ ≤ c_η := hqLat_mono.monotone (Fin.le_last _)
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, S_fill, hMk0, hMk1, hMk2]
          · exact ⟨by linarith, by linarith⟩
          · exact ⟨by linarith, by linarith⟩
          · push_cast; exact ⟨by linarith, by linarith⟩
        have hDiagEqK0 : ∀ u ∈ closedBox3 (lo23 (2, a, b)) (hi23 (2, a, b)),
            diagAffFwd s_v c_v u = K_m_inv 0 u := by
          intro u hu
          have h0 := hu 0; have h1 := hu 1
          simp only [lo23, hi23, hMk0, hMk1] at h0 h1
          ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, hDiag_apply, s_v, c_v, K_m_inv, hMk0, hMk1, hMk2]
          · exact (hKappaInv_aff af (u 0) h0.1 h0.2).symm
          · exact (hKappaInv_aff bf (u 1) h1.1 h1.2).symm
          · push_cast; ring
        refine hDiagBoxPA _ _ s_v c_v (closedCube3 1) (G_cube 0) F_2 (hLt23 _ hmem)
          (fun i => by fin_cases i <;> simp only [hFin0, hFin1, hFin2, s_v, hMk0, hMk1, hMk2] <;> [exact hslpKI_pos af; exact hslpKI_pos bf; norm_num]) ?_
          (hG_cube_spec 0).1 ?_
        · rintro _ ⟨u, hu, rfl⟩
          rw [hDiagEqK0 u hu]
          exact hKmInv_Sfill 0 u (hSubS0 hu)
        · intro u hu
          rw [hF2_on_Sfill 0 (hSubS0 hu)]
          dsimp [Function.comp]
          rw [hDiagEqK0 u hu]
      · 
        let af : Fin 3 := mkFin3 a
        let bf : Fin 3 := mkFin3 b
        let s_v : R3 := BraidClosure.mkR3 (slpKI af) (slpKI bf) (8 / 15)
        let c_v : R3 := BraidClosure.mkR3 (cstKI af) (cstKI bf) (16 / 15)
        have hSubSm1 : closedBox3 (lo23 (3, a, b)) (hi23 (3, a, b)) ⊆ S_fill (-1) := by
          intro u hu i
          have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
          simp only [lo23, hi23, hMk0, hMk1, hMk2] at h0 h1 h2
          have ha_lo : -c_η ≤ qLat af.castSucc := hqLat_mono.monotone (Fin.zero_le _)
          have ha_hi : qLat af.succ ≤ c_η := hqLat_mono.monotone (Fin.le_last _)
          have hb_lo : -c_η ≤ qLat bf.castSucc := hqLat_mono.monotone (Fin.zero_le _)
          have hb_hi : qLat bf.succ ≤ c_η := hqLat_mono.monotone (Fin.le_last _)
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, S_fill, hMk0, hMk1, hMk2]
          · exact ⟨by linarith, by linarith⟩
          · exact ⟨by linarith, by linarith⟩
          · push_cast; exact ⟨by linarith, by linarith⟩
        have hDiagEqKm1 : ∀ u ∈ closedBox3 (lo23 (3, a, b)) (hi23 (3, a, b)),
            diagAffFwd s_v c_v u = K_m_inv (-1) u := by
          intro u hu
          have h0 := hu 0; have h1 := hu 1
          simp only [lo23, hi23, hMk0, hMk1] at h0 h1
          ext i; fin_cases i <;> simp only [hFin0, hFin1, hFin2, hDiag_apply, s_v, c_v, K_m_inv, hMk0, hMk1, hMk2]
          · exact (hKappaInv_aff af (u 0) h0.1 h0.2).symm
          · exact (hKappaInv_aff bf (u 1) h1.1 h1.2).symm
          · push_cast; ring
        refine hDiagBoxPA _ _ s_v c_v (closedCube3 1) (G_cube (-1)) F_2 (hLt23 _ hmem)
          (fun i => by fin_cases i <;> simp only [hFin0, hFin1, hFin2, s_v, hMk0, hMk1, hMk2] <;> [exact hslpKI_pos af; exact hslpKI_pos bf; norm_num]) ?_
          (hG_cube_spec (-1)).1 ?_
        · rintro _ ⟨u, hu, rfl⟩
          rw [hDiagEqKm1 u hu]
          exact hKmInv_Sfill (-1) u (hSubSm1 hu)
        · intro u hu
          rw [hF2_on_Sfill (-1) (hSubSm1 hu)]
          dsimp [Function.comp]
          rw [hDiagEqKm1 u hu]
    have hPA23_raw := hBoxListPA L23 lo23 hi23 F_2 hNodup23 hLt23 hDisj23 hPA23_each
    have hFindQ : ∀ t : ℝ, |t| ≤ c_η → ∃ a < 3,
        qLat (mkFin3 a).castSucc ≤ t ∧ t ≤ qLat (mkFin3 a).succ := by
      have hm0 : mkFin3 0 = 0 := by decide
      have hm1 : mkFin3 1 = 1 := by decide
      have hm2 : mkFin3 2 = 2 := by decide
      intro t ht
      rcases abs_le.mp ht with ⟨hlo, hhi⟩
      by_cases h1 : t ≤ -c_in
      · exact ⟨0, by omega, by rw [hm0]; exact hlo, by rw [hm0]; exact h1⟩
      · by_cases h2 : c_in ≤ t
        · exact ⟨2, by omega, by rw [hm2]; exact h2, by rw [hm2]; exact hhi⟩
        · exact ⟨1, by omega, by rw [hm1]; exact le_of_not_ge h1, by rw [hm1]; exact le_of_not_ge h2⟩
    have hSetEq23 : {u : R3 | ∃ idx ∈ L23, u ∈ closedBox3 (lo23 idx) (hi23 idx)} = twoHandleBox 1 1 := by
      ext u
      constructor
      · rintro ⟨⟨t, a, b⟩, hmem, hu⟩
        have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
        rcases (hMemL23_iff (t, a, b)).mp hmem with ⟨rfl, ha, rfl⟩ | h_mid | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩
        · interval_cases a <;> simp only [lo23, hi23, hMk0, hMk1, hMk2] at h0 h1 h2 <;>
            exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
                   abs_le.mpr ⟨by linarith, by linarith⟩,
                   abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · rcases Prod.mk.inj h_mid with ⟨rfl, h1'⟩; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
          simp only [lo23, hi23, hMk0, hMk1, hMk2] at h0 h1 h2
          exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
                 abs_le.mpr ⟨by linarith, by linarith⟩,
                 abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · have ha_lo : -c_η ≤ qLat (mkFin3 a).castSucc := hqLat_mono.monotone (Fin.zero_le _)
          have ha_hi : qLat (mkFin3 a).succ ≤ c_η := hqLat_mono.monotone (Fin.le_last _)
          have hb_lo : -c_η ≤ qLat (mkFin3 b).castSucc := hqLat_mono.monotone (Fin.zero_le _)
          have hb_hi : qLat (mkFin3 b).succ ≤ c_η := hqLat_mono.monotone (Fin.le_last _)
          simp only [lo23, hi23, hMk0, hMk1, hMk2] at h0 h1 h2
          exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
                 abs_le.mpr ⟨by linarith, by linarith⟩,
                 abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · have ha_lo : -c_η ≤ qLat (mkFin3 a).castSucc := hqLat_mono.monotone (Fin.zero_le _)
          have ha_hi : qLat (mkFin3 a).succ ≤ c_η := hqLat_mono.monotone (Fin.le_last _)
          have hb_lo : -c_η ≤ qLat (mkFin3 b).castSucc := hqLat_mono.monotone (Fin.zero_le _)
          have hb_hi : qLat (mkFin3 b).succ ≤ c_η := hqLat_mono.monotone (Fin.le_last _)
          simp only [lo23, hi23, hMk0, hMk1, hMk2] at h0 h1 h2
          exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
                 abs_le.mpr ⟨by linarith, by linarith⟩,
                 abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rintro ⟨hu0, hu1, hu2⟩
        rcases abs_le.mp hu0 with ⟨h0a, h0b⟩
        rcases abs_le.mp hu1 with ⟨h1a, h1b⟩
        rcases abs_le.mp hu2 with ⟨h2a, h2b⟩
        by_cases hE : c_η ≤ u 0
        · refine ⟨(0, 0, 0), (hMemL23_iff _).mpr (Or.inl ⟨rfl, by decide, rfl⟩), fun i => ?_⟩
          fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo23, hi23, hMk0, hMk1, hMk2] <;> exact ⟨by linarith, by linarith⟩
        · by_cases hW : u 0 ≤ -c_η
          · refine ⟨(0, 1, 0), (hMemL23_iff _).mpr (Or.inl ⟨rfl, by decide, rfl⟩), fun i => ?_⟩
            fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo23, hi23, hMk0, hMk1, hMk2] <;> exact ⟨by linarith, by linarith⟩
          · by_cases hN : c_η ≤ u 1
            · refine ⟨(0, 2, 0), (hMemL23_iff _).mpr (Or.inl ⟨rfl, by decide, rfl⟩), fun i => ?_⟩
              fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo23, hi23, hMk0, hMk1, hMk2] <;> exact ⟨by linarith, by linarith⟩
            · by_cases hS : u 1 ≤ -c_η
              · refine ⟨(0, 3, 0), (hMemL23_iff _).mpr (Or.inl ⟨rfl, by decide, rfl⟩), fun i => ?_⟩
                fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo23, hi23, hMk0, hMk1, hMk2] <;> exact ⟨by linarith, by linarith⟩
              · have hu0_η : |u 0| ≤ c_η := abs_le.mpr ⟨by linarith, by linarith⟩
                have hu1_η : |u 1| ≤ c_η := abs_le.mpr ⟨by linarith, by linarith⟩
                obtain ⟨a, ha, ha_lo, ha_hi⟩ := hFindQ (u 0) hu0_η
                obtain ⟨b, hb, hb_lo, hb_hi⟩ := hFindQ (u 1) hu1_η
                by_cases hz_lo : u 2 ≤ -(1 / 8 : ℝ)
                · refine ⟨(3, a, b), (hMemL23_iff _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, ha, hb⟩))), fun i => ?_⟩
                  fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo23, hi23, hMk0, hMk1, hMk2]
                  · exact ⟨ha_lo, ha_hi⟩
                  · exact ⟨hb_lo, hb_hi⟩
                  · exact ⟨h2a, by linarith⟩
                · by_cases hz_hi : (1 / 8 : ℝ) ≤ u 2
                  · refine ⟨(2, a, b), (hMemL23_iff _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, ha, hb⟩))), fun i => ?_⟩
                    fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo23, hi23, hMk0, hMk1, hMk2]
                    · exact ⟨ha_lo, ha_hi⟩
                    · exact ⟨hb_lo, hb_hi⟩
                    · exact ⟨hz_hi, h2b⟩
                  · refine ⟨(1, 0, 0), (hMemL23_iff _).mpr (Or.inr (Or.inl rfl)), fun i => ?_⟩
                    fin_cases i <;> simp only [hFin0, hFin1, hFin2, lo23, hi23, hMk0, hMk1, hMk2]
                    · exact abs_le.mp hu0_η
                    · exact abs_le.mp hu1_η
                    · exact ⟨by linarith, by linarith⟩
    rwa [hSetEq23] at hPA23_raw

  exact bounded_cylinder_pinch_isotopy η hη h h_inv g_2 g_2_inv F_2
    hCont_h hCont_hinv hLeft_h hRight_h
    hCont_g2 hCont_g2inv hLeft_g2 hRight_g2 hCollar_g2 hDrift_g2
    (fun u _ => hRight_htilde (F_2 u) (hMem_F2 u))
    hPA_F2_core


theorem pl_schoenflies_collar_extension : ∀ (η : ℝ), η ∈ Set.Ioo (0 : ℝ) (1 / 2) →
    ∀ (h h_inv : R3 → R3),
      Continuous h →
      Continuous h_inv →
      (∀ x : R3, h_inv (h x) = x) →
      (∀ y : R3, h (h_inv y) = y) →
      IsPiecewiseAffineMapOn (closedCube3 1 \ openCube3 (1 - η)) h →
      ∃ F F_inv : R3 → R3,
        IsPLHomeoOn (closedCube3 (1 - η / 2)) (h '' closedCube3 (1 - η / 2)) F F_inv ∧
        ∀ x ∈ plCubeBdry (1 - η / 2), F x = h x :=
by
  classical
  intro η hη h h_inv hCont hCont_inv hLeft hRight hPA_col

  
  let r' : ℝ := 1 - η / 2
  have hr'_gt : 3 / 4 < r' := by dsimp [r']; linarith [hη.2]
  have hr'_lt1 : r' < 1 := by dsimp [r']; linarith [hη.1]
  have hr'_pos : 0 < r' := by linarith
  have hr'_ne : r' ≠ 0 := ne_of_gt hr'_pos
  have h1η_lt_r' : 1 - η < r' := by dsimp [r']; linarith [hη.1]

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCoord_le_norm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
    intro u i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hle i; have h0 : 0 ≤ |u i| := abs_nonneg _; nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith
  have hNormMkR3 : ∀ a b c : ℝ, ‖BraidClosure.mkR3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    intro a b c
    have hsq : ‖BraidClosure.mkR3 a b c‖ ^ 2 =
        ∑ i : Fin 3, ‖(BraidClosure.mkR3 a b c).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (BraidClosure.mkR3 a b c)
    rw [Fin.sum_univ_three] at hsq
    simpa [BraidClosure.mkR3, Real.norm_eq_abs, sq_abs, add_assoc] using hsq
  have hInnerMkR3 : ∀ (a b c : ℝ) (d : R3),
      inner ℝ (BraidClosure.mkR3 a b c) d = a * d 0 + b * d 1 + c * d 2 := by
    intro a b c d
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change d 0 * a + d 1 * b + d 2 * c = a * d 0 + b * d 1 + c * d 2
    ring

  have hOpenCube : ∀ R : ℝ, IsOpen (openCube3 R) := by
    intro R
    have hEq : openCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| < R} := by ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube : ∀ R : ℝ, IsClosed (closedCube3 R) := by
    intro R
    have hEq : closedCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| ≤ R} := by ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ R : ℝ, IsCompact (closedCube3 R) := by
    intro R
    let M : ℝ := max R 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube R) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x M (le_max_right R 0) (fun i => le_trans (hx i) (le_max_left R 0))
  have hZeroInOpenCube : ∀ R : ℝ, 0 < R → (0 : R3) ∈ openCube3 R := by
    intro R hR i
    change |(0 : ℝ)| < R
    simpa using hR
  have hConvClosedCube1 : Convex ℝ (closedCube3 1) := by
    intro x hx y hy a b ha hb hab i
    have hcoord : (a • x + b • y) i = a * x i + b * y i := rfl
    rw [hcoord]
    calc |a * x i + b * y i|
        ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
      _ = 1 := by linarith
  have hConvOpenCube1 : Convex ℝ (openCube3 1) := by
    intro x hx y hy a b ha hb hab i
    have hcoord : (a • x + b • y) i = a * x i + b * y i := rfl
    rw [hcoord]
    have htri : |a * x i + b * y i| ≤ a * |x i| + b * |y i| := by
      calc |a * x i + b * y i|
          ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    rcases lt_or_eq_of_le ha with ha_pos | ha_zero
    · have h1 : a * |x i| < a * 1 := mul_lt_mul_of_pos_left (hx i) ha_pos
      have h2 : b * |y i| ≤ b * 1 := mul_le_mul_of_nonneg_left (le_of_lt (hy i)) hb
      linarith
    · subst ha_zero
      have hb1 : b = 1 := by linarith
      subst hb1
      have hhy : |y i| < 1 := hy i
      linarith
  have hPreconnOpenCube1 : IsPreconnected (openCube3 1) := hConvOpenCube1.isPreconnected

  have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedBox3, Set.mem_ofPred_eq, hInnerMkR3]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> dsimp <;> constructor <;> linarith
    · intro hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hClosedBox : ∀ a b : R3, IsClosed (closedBox3 a b) := by
    intro a b
    have hEq : closedBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i ≤ x i} ∩ {x : R3 | x i ≤ b i}) := by
      ext x; simp [closedBox3]
    rw [hEq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hCont_coord i)).inter
        (isClosed_le (hCont_coord i) continuous_const)
  have hOpenBox : ∀ a b : R3, IsOpen (openBox3 a b) := by
    intro a b
    have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
      ext x; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter
        (isOpen_lt (hCont_coord i) continuous_const)
  have hIntBox : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      interior (closedBox3 a b) = openBox3 a b ∧ (openBox3 a b).Nonempty := by
    intro a b hab
    refine ⟨?_, ?_⟩
    · apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        intro i
        let v : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i then ε / 4 else 0)
        have hv_norm : ‖v‖ < ε := by
          have hv_le : ‖v‖ ≤ 2 * (ε / 4) := by
            refine hNorm_le_two_sup v (ε / 4) (by linarith) (fun j => ?_)
            change |if j = i then ε / 4 else 0| ≤ ε / 4
            split_ifs
            · rw [abs_of_pos (by linarith)]
            · rw [abs_zero]; linarith
          linarith
        have h_plus : x + v ∈ closedBox3 a b :=
          interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm))
        have h_minus : x - v ∈ closedBox3 a b :=
          interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm))
        have hvi : v i = ε / 4 := by change (if i = i then ε / 4 else 0) = ε / 4; simp
        have h1 : a i ≤ (x - v) i := (h_minus i).1
        have h2 : (x + v) i ≤ b i := (h_plus i).2
        change a i ≤ x i - v i at h1; change x i + v i ≤ b i at h2
        rw [hvi] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · exact interior_maximal (fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩) (hOpenBox a b)
    · refine ⟨(1 / 2 : ℝ) • (a + b), fun i => ?_⟩
      have hi := hab i
      change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
      exact ⟨by linarith, by linarith⟩
  have hIntCube : ∀ R : ℝ, 0 < R → interior (closedCube3 R) = openCube3 R := by
    intro R hR
    let negR : R3 := BraidClosure.mkR3 (-R) (-R) (-R)
    let posR : R3 := BraidClosure.mkR3 R R R
    have hEqC : closedCube3 R = closedBox3 negR posR := by
      ext x; simp only [closedCube3, closedBox3, Set.mem_ofPred_eq]
      refine forall_congr' fun i => ?_
      fin_cases i <;> simp [negR, posR, BraidClosure.mkR3, abs_le]
    have hEqO : openCube3 R = openBox3 negR posR := by
      ext x; simp only [openCube3, openBox3, Set.mem_ofPred_eq]
      refine forall_congr' fun i => ?_
      fin_cases i <;> simp [negR, posR, BraidClosure.mkR3, abs_lt]
    rw [hEqC, hEqO]
    refine (hIntBox negR posR ?_).1
    intro i; fin_cases i <;> simp [negR, posR, BraidClosure.mkR3] <;> linarith
  have hClosureOpenCube1 : closure (openCube3 1) = closedCube3 1 := by
    have hInt1 : interior (closedCube3 1) = openCube3 1 := hIntCube 1 zero_lt_one
    have hNe : (interior (closedCube3 1)).Nonempty :=
      ⟨0, by rw [hInt1]; exact hZeroInOpenCube 1 zero_lt_one⟩
    calc closure (openCube3 1)
        = closure (interior (closedCube3 1)) := by rw [hInt1]
      _ = closure (closedCube3 1) :=
          hConvClosedCube1.closure_interior_eq_closure_of_nonempty_interior hNe
      _ = closedCube3 1 := (hClosedCube 1).closure_eq
  have hPreconnComplCube1 : IsPreconnected ((closedCube3 1)ᶜ) := by
    let H0p : Set R3 := {x | 1 < x 0}
    let H1p : Set R3 := {x | 1 < x 1}
    let H0m : Set R3 := {x | x 0 < -1}
    let H1m : Set R3 := {x | x 1 < -1}
    let H2p : Set R3 := {x | 1 < x 2}
    let H2m : Set R3 := {x | x 2 < -1}
    have hHalfPos : ∀ i : Fin 3, IsPreconnected {x : R3 | 1 < x i} := by
      intro i
      refine Convex.isPreconnected (fun x hx y hy a b ha hb hab => ?_)
      change 1 < a * x i + b * y i
      change 1 < x i at hx; change 1 < y i at hy
      rcases lt_or_eq_of_le ha with ha_pos | rfl
      · have h1 : a * 1 < a * x i := mul_lt_mul_of_pos_left hx ha_pos
        have h2 : b * 1 ≤ b * y i := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
        linarith
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
    have hHalfNeg : ∀ i : Fin 3, IsPreconnected {x : R3 | x i < -1} := by
      intro i
      refine Convex.isPreconnected (fun x hx y hy a b ha hb hab => ?_)
      change a * x i + b * y i < -1
      change x i < -1 at hx; change y i < -1 at hy
      rcases lt_or_eq_of_le ha with ha_pos | rfl
      · have h1 : a * x i < a * (-1) := mul_lt_mul_of_pos_left hx ha_pos
        have h2 : b * y i ≤ b * (-1) := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
        linarith
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
    have hU1 : IsPreconnected (H0p ∪ H1p) :=
      (hHalfPos 0).union (BraidClosure.mkR3 2 2 0)
        (by simp [H0p, BraidClosure.mkR3]) (by simp [H1p, BraidClosure.mkR3]) (hHalfPos 1)
    have hU2 : IsPreconnected ((H0p ∪ H1p) ∪ H0m) :=
      hU1.union (BraidClosure.mkR3 (-2) 2 0)
        (Or.inr (by simp [H1p, BraidClosure.mkR3]))
        (by simp [H0m, BraidClosure.mkR3]) (hHalfNeg 0)
    have hU3 : IsPreconnected (((H0p ∪ H1p) ∪ H0m) ∪ H1m) :=
      hU2.union (BraidClosure.mkR3 (-2) (-2) 0)
        (Or.inr (by simp [H0m, BraidClosure.mkR3]))
        (by simp [H1m, BraidClosure.mkR3]) (hHalfNeg 1)
    have hU4 : IsPreconnected ((((H0p ∪ H1p) ∪ H0m) ∪ H1m) ∪ H2p) :=
      hU3.union (BraidClosure.mkR3 2 0 2)
        (Or.inl (Or.inl (Or.inl (by simp [H0p, BraidClosure.mkR3]))))
        (by simp [H2p, BraidClosure.mkR3]) (hHalfPos 2)
    have hU5 : IsPreconnected (((((H0p ∪ H1p) ∪ H0m) ∪ H1m) ∪ H2p) ∪ H2m) :=
      hU4.union (BraidClosure.mkR3 2 0 (-2))
        (Or.inl (Or.inl (Or.inl (Or.inl (by simp [H0p, BraidClosure.mkR3])))))
        (by simp [H2m, BraidClosure.mkR3]) (hHalfNeg 2)
    have hEqCompl : (closedCube3 1)ᶜ = (((((H0p ∪ H1p) ∪ H0m) ∪ H1m) ∪ H2p) ∪ H2m) := by
      ext x
      simp only [Set.mem_compl_iff, closedCube3, Set.mem_ofPred_eq, not_forall, not_le,
        H0p, H1p, H0m, H1m, H2p, H2m, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        rw [lt_abs] at hi
        fin_cases i
        · rcases hi with hpos | hneg
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hpos))))
          · change 1 < -x 0 at hneg
            exact Or.inl (Or.inl (Or.inl (Or.inr (by linarith))))
        · rcases hi with hpos | hneg
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hpos))))
          · change 1 < -x 1 at hneg
            exact Or.inl (Or.inl (Or.inr (by linarith)))
        · rcases hi with hpos | hneg
          · exact Or.inl (Or.inr hpos)
          · change 1 < -x 2 at hneg
            exact Or.inr (by linarith)
      · intro hx
        rcases hx with ((((h0p | h1p) | h0m) | h1m) | h2p) | h2m
        · exact ⟨0, lt_of_lt_of_le h0p (le_abs_self _)⟩
        · exact ⟨1, lt_of_lt_of_le h1p (le_abs_self _)⟩
        · exact ⟨0, lt_of_lt_of_le (by linarith) (neg_le_abs _)⟩
        · exact ⟨1, lt_of_lt_of_le (by linarith) (neg_le_abs _)⟩
        · exact ⟨2, lt_of_lt_of_le h2p (le_abs_self _)⟩
        · exact ⟨2, lt_of_lt_of_le (by linarith) (neg_le_abs _)⟩
    rw [hEqCompl]
    exact hU5

  let hHomeo : R3 ≃ₜ R3 := {
    toFun := h
    invFun := h_inv
    left_inv := hLeft
    right_inv := hRight
    continuous_toFun := hCont
    continuous_invFun := hCont_inv
  }
  have hInj_h : Function.Injective h := hHomeo.injective
  let W_ball : Set R3 := h '' closedCube3 r'
  have hComp_W : IsCompact W_ball := (hCompactCube r').image hCont
  have hClosed_W : IsClosed W_ball := hComp_W.isClosed
  have hInt_W : interior W_ball = h '' openCube3 r' := by
    calc interior (h '' closedCube3 r')
        = h '' interior (closedCube3 r') := (hHomeo.image_interior (closedCube3 r')).symm
      _ = h '' openCube3 r' := by rw [hIntCube r' hr'_pos]
  have hNonemptyIntW : (interior W_ball).Nonempty :=
    ⟨h 0, by rw [hInt_W]; exact Set.mem_image_of_mem h (hZeroInOpenCube r' hr'_pos)⟩
  have hBdry_W_r' : W_ball \ interior W_ball = h '' plCubeBdry r' := by
    dsimp only [W_ball, plCubeBdry]
    rw [hInt_W, ← Set.image_sdiff hInj_h]

  
  have hPA_congr : ∀ {X : Set R3} {F G : R3 → R3},
      Set.EqOn F G X → IsPiecewiseAffineMapOn X G → IsPiecewiseAffineMapOn X F := by
    intro X F G hEq ⟨hContG, cells, hP, hA⟩
    refine ⟨hContG.congr hEq, cells, hP, fun H hH => ?_⟩
    obtain ⟨A, hEqA⟩ := hA H hH
    exact ⟨A, (hEq.mono (fun x hx => by rw [hP.2.2]; exact ⟨H, hH, hx⟩)).trans hEqA⟩
  have hSingleBoxPart : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      IsPolyCellPartition (closedBox3 a b) [boxPolyCell a b] := by
    intro a b hab
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rw [List.mem_singleton.mp hH, hBoxCellSet]
      obtain ⟨hIntEq, hNe⟩ := hIntBox a b hab
      rwa [hIntEq]
    · intro i j hij
      have hi1 : i.val < 1 := i.isLt
      have hj1 : j.val < 1 := j.isLt
      exact absurd (Fin.ext (by omega : i.val = j.val)) hij
    · ext x
      simp [hBoxCellSet]
  have hBoxListPA : ∀ {α : Type} (L : List α) (lo hi : α → R3) (F : R3 → R3),
      L.Nodup →
      (∀ a ∈ L, ∀ i : Fin 3, lo a i < hi a i) →
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (openBox3 (lo a) (hi a)) (openBox3 (lo b) (hi b))) →
      (∀ a ∈ L, IsPiecewiseAffineMapOn (closedBox3 (lo a) (hi a)) F) →
      IsPiecewiseAffineMapOn {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)} F := by
    intro α L lo hi F hNodup hLt hDisj hPA
    suffices hStrong :
        IsClosed {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)} ∧
        ContinuousOn F {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)} ∧
        ∃ cells : List PolyCell3,
          IsPolyCellPartition {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)} cells ∧
          (∀ H ∈ cells, ∃ a ∈ L, polyCellSet H ⊆ closedBox3 (lo a) (hi a)) ∧
          (∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn F A (polyCellSet H)) by
      rcases hStrong with ⟨_, hContF, cells, hPartL, _, hAff⟩
      exact ⟨hContF, cells, hPartL, hAff⟩
    induction L with
    | nil =>
      have hEqEmpty : {x : R3 | ∃ a ∈ ([] : List α), x ∈ closedBox3 (lo a) (hi a)} = ∅ := by
        ext x; simp
      rw [hEqEmpty]
      refine ⟨isClosed_empty, continuousOn_empty F, [],
        ⟨by simp, fun i => Fin.elim0 i, by ext x; simp⟩, by simp, by simp⟩
    | cons a as ih =>
      rcases List.nodup_cons.mp hNodup with ⟨ha_not_mem, has_nodup⟩
      obtain ⟨hCl_as, hCont_as, cells_as, hPart_as, hSub_as, hAff_as⟩ :=
        ih has_nodup (fun b hb => hLt b (List.mem_cons_of_mem a hb))
          (fun b hb c hc => hDisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))
          (fun b hb => hPA b (List.mem_cons_of_mem a hb))
      obtain ⟨hCont_a, cells_a, hPart_a, hAff_a⟩ := hPA a List.mem_cons_self
      have hSub_a : ∀ H ∈ cells_a, polyCellSet H ⊆ closedBox3 (lo a) (hi a) := by
        intro H hH x hx; rw [hPart_a.2.2]; exact ⟨H, hH, hx⟩
      have hSetUnion : {x : R3 | ∃ b ∈ a :: as, x ∈ closedBox3 (lo b) (hi b)} =
          closedBox3 (lo a) (hi a) ∪ {x : R3 | ∃ b ∈ as, x ∈ closedBox3 (lo b) (hi b)} := by
        ext x; simp [List.mem_cons, or_and_right, exists_or]
      rw [hSetUnion]
      have hCl_a : IsClosed (closedBox3 (lo a) (hi a)) := hClosedBox (lo a) (hi a)
      refine ⟨hCl_a.union hCl_as, hCont_a.union_of_isClosed hCont_as hCl_a hCl_as,
        cells_a ++ cells_as, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro H hH
        rcases List.mem_append.mp hH with h1 | h2
        · exact hPart_a.1 H h1
        · exact hPart_as.1 H h2
      · intro i j hij
        by_cases hi : i.val < cells_a.length <;> by_cases hj : j.val < cells_a.length
        · change Disjoint (interior (polyCellSet ((cells_a ++ cells_as)[i.val]'i.isLt)))
            (interior (polyCellSet ((cells_a ++ cells_as)[j.val]'j.isLt)))
          rw [List.getElem_append_left hi, List.getElem_append_left hj]
          exact hPart_a.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun hEq => hij (Fin.ext (Fin.mk.inj hEq)))
        · change Disjoint (interior (polyCellSet ((cells_a ++ cells_as)[i.val]'i.isLt)))
            (interior (polyCellSet ((cells_a ++ cells_as)[j.val]'j.isLt)))
          rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
          obtain ⟨b, hb, hSub_b⟩ := hSub_as _ (List.getElem_mem _)
          have hab_ne : a ≠ b := fun hEq => ha_not_mem (hEq ▸ hb)
          have hDisjOpen := hDisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hab_ne
          rw [← (hIntBox _ _ (hLt a List.mem_cons_self)).1,
              ← (hIntBox _ _ (hLt b (List.mem_cons_of_mem a hb))).1] at hDisjOpen
          exact hDisjOpen.mono (interior_mono (hSub_a _ (List.getElem_mem _))) (interior_mono hSub_b)
        · change Disjoint (interior (polyCellSet ((cells_a ++ cells_as)[i.val]'i.isLt)))
            (interior (polyCellSet ((cells_a ++ cells_as)[j.val]'j.isLt)))
          rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
          obtain ⟨b, hb, hSub_b⟩ := hSub_as _ (List.getElem_mem _)
          have hba_ne : b ≠ a := fun hEq => ha_not_mem (hEq ▸ hb)
          have hDisjOpen := hDisj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hba_ne
          rw [← (hIntBox _ _ (hLt b (List.mem_cons_of_mem a hb))).1,
              ← (hIntBox _ _ (hLt a List.mem_cons_self)).1] at hDisjOpen
          exact hDisjOpen.mono (interior_mono hSub_b) (interior_mono (hSub_a _ (List.getElem_mem _)))
        · change Disjoint (interior (polyCellSet ((cells_a ++ cells_as)[i.val]'i.isLt)))
            (interior (polyCellSet ((cells_a ++ cells_as)[j.val]'j.isLt)))
          have hi2 : i.val - cells_a.length < cells_as.length := by
            have := i.isLt; simp only [List.length_append] at this; omega
          have hj2 : j.val - cells_a.length < cells_as.length := by
            have := j.isLt; simp only [List.length_append] at this; omega
          rw [List.getElem_append_right (Nat.le_of_not_lt hi),
              List.getElem_append_right (Nat.le_of_not_lt hj)]
          refine hPart_as.2.1 ⟨i.val - cells_a.length, hi2⟩ ⟨j.val - cells_a.length, hj2⟩ ?_
          intro hEq; have hval : i.val - cells_a.length = j.val - cells_a.length := Fin.mk.inj hEq
          exact hij (Fin.ext (by omega))
      · ext x
        simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hPart_a.2.2, hPart_as.2.2]
        constructor
        · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
          · exact ⟨H, Or.inl hH, hx⟩
          · exact ⟨H, Or.inr hH, hx⟩
        · rintro ⟨H, hH | hH, hx⟩
          · exact Or.inl ⟨H, hH, hx⟩
          · exact Or.inr ⟨H, hH, hx⟩
      · intro H hH
        rcases List.mem_append.mp hH with h1 | h2
        · exact ⟨a, List.mem_cons_self, hSub_a H h1⟩
        · obtain ⟨b, hb, hSub_b⟩ := hSub_as H h2
          exact ⟨b, List.mem_cons_of_mem a hb, hSub_b⟩
      · intro H hH
        rcases List.mem_append.mp hH with h1 | h2
        · exact hAff_a H h1
        · exact hAff_as H h2

  
  let τ : ℝ → ℝ := fun t =>
    if t < -1 then 4 * η * t + (4 * η - r')
    else if t ≤ 1 then r' * t
    else 4 * η * t + (r' - 4 * η)
  let Φ_sq : R3 → R3 := fun u => BraidClosure.mkR3 (τ (u 0)) (τ (u 1)) (τ (u 2))
  let b_collar : R3 → R3 := fun u => h (Φ_sq u)

  have hΦ_on_cube1 : ∀ u ∈ closedCube3 1, Φ_sq u = r' • u := by
    intro u hu
    ext i
    have hi := abs_le.mp (hu i)
    have hnt : ¬ (u i < -1) := by linarith [hi.1]
    have hτi : τ (u i) = r' * u i := by simp [τ, hnt, hi.2]
    fin_cases i <;> simpa [Φ_sq, BraidClosure.mkR3] using hτi
  have hb_bdry : ∀ u ∈ plCubeBdry 1, b_collar u = h (r' • u) := by
    intro u hu
    dsimp only [b_collar]
    rw [hΦ_on_cube1 u hu.1]

  have hScaleBdryFwd : ∀ u ∈ plCubeBdry 1, r' • u ∈ plCubeBdry r' := by
    rintro u ⟨hu_cl, hu_nop⟩
    refine ⟨fun i => ?_, fun h_op => hu_nop (fun i => ?_)⟩
    · change |r' * u i| ≤ r'
      rw [abs_mul, abs_of_pos hr'_pos]
      nlinarith [hu_cl i]
    · have hi : |r' * u i| < r' := h_op i
      rw [abs_mul, abs_of_pos hr'_pos] at hi
      exact (mul_lt_iff_lt_one_right hr'_pos).mp hi
  have hScaleBdryInv : ∀ x ∈ plCubeBdry r', (r')⁻¹ • x ∈ plCubeBdry 1 := by
    rintro x ⟨hx_cl, hx_nop⟩
    have hinv_pos : 0 < (r')⁻¹ := inv_pos.mpr hr'_pos
    refine ⟨fun i => ?_, fun h_op => hx_nop (fun i => ?_)⟩
    · change |(r')⁻¹ * x i| ≤ 1
      rw [abs_mul, abs_of_pos hinv_pos, inv_mul_le_iff₀ hr'_pos, mul_one]
      exact hx_cl i
    · have hi : |(r')⁻¹ * x i| < 1 := h_op i
      rw [abs_mul, abs_of_pos hinv_pos, inv_mul_lt_iff₀ hr'_pos, mul_one] at hi
      exact hi
  have hInj_bcol : Set.InjOn b_collar (plCubeBdry 1) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    rw [hb_bdry u₁ hu₁, hb_bdry u₂ hu₂] at hEq
    exact smul_right_injective R3 hr'_ne (hInj_h hEq)
  have hb_img_bdry : b_collar '' plCubeBdry 1 = W_ball \ interior W_ball := by
    rw [hBdry_W_r']
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hb_bdry u hu]
      exact Set.mem_image_of_mem h (hScaleBdryFwd u hu)
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(r')⁻¹ • x, hScaleBdryInv x hx, ?_⟩
      rw [hb_bdry _ (hScaleBdryInv x hx), smul_inv_smul₀ hr'_ne]

  let ivLo : Fin 3 → ℝ := fun k =>
    if k.val = 0 then -(9 / 8) else if k.val = 1 then -1 else 1
  let ivHi : Fin 3 → ℝ := fun k =>
    if k.val = 0 then -1 else if k.val = 1 then 1 else 9 / 8
  let ivSlope : Fin 3 → ℝ := fun k =>
    if k.val = 1 then r' else 4 * η
  let ivConst : Fin 3 → ℝ := fun k =>
    if k.val = 0 then 4 * η - r' else if k.val = 1 then 0 else r' - 4 * η
  have hIvLt : ∀ k : Fin 3, ivLo k < ivHi k := by
    intro k; fin_cases k <;> dsimp [ivLo, ivHi] <;> norm_num
  have hIvSlopePos : ∀ k : Fin 3, 0 < ivSlope k := by
    intro k; fin_cases k <;> dsimp [ivSlope] <;> linarith [hη.1, hr'_pos]
  have hTauOnIv : ∀ (k : Fin 3) (t : ℝ), ivLo k ≤ t → t ≤ ivHi k →
      τ t = ivSlope k * t + ivConst k := by
    intro k t hlo hhi
    fin_cases k <;> dsimp [ivLo, ivHi, ivSlope, ivConst] at hlo hhi ⊢
    · by_cases ht : t < -1
      · simp [τ, ht]
      · have hteq : t = -1 := by linarith
        rw [hteq]; dsimp [τ]; norm_num; ring
    · have hnt : ¬ (t < -1) := by linarith
      simp [τ, hnt, hhi]
    · have hnt : ¬ (t < -1) := by linarith
      by_cases ht1 : t ≤ 1
      · have hteq : t = 1 := by linarith
        rw [hteq]; dsimp [τ]; norm_num
      · simp [τ, hnt, ht1]
  have hIvOpenDisj : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → ∀ t : ℝ,
      ¬ ((ivLo k₁ < t ∧ t < ivHi k₁) ∧ (ivLo k₂ < t ∧ t < ivHi k₂)) := by
    intro k₁ k₂ hne t ⟨h1, h2⟩
    fin_cases k₁ <;> fin_cases k₂ <;> simp [ivLo, ivHi] at hne h1 h2 <;> linarith

  let idxAt : (Fin 3 × Fin 3 × Fin 3) → Fin 3 → Fin 3 := fun a i =>
    if i.val = 0 then a.1 else if i.val = 1 then a.2.1 else a.2.2
  have hIdxAt_inj : ∀ a b : Fin 3 × Fin 3 × Fin 3,
      (∀ i : Fin 3, idxAt a i = idxAt b i) → a = b := by
    rintro ⟨a₀, a₁, a₂⟩ ⟨b₀, b₁, b₂⟩ hEq
    have h0 := hEq 0; have h1 := hEq 1; have h2 := hEq 2
    dsimp [idxAt] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  let boxLo : (Fin 3 × Fin 3 × Fin 3) → R3 := fun a =>
    WithLp.toLp 2 (fun i : Fin 3 => ivLo (idxAt a i))
  let boxHi : (Fin 3 × Fin 3 × Fin 3) → R3 := fun a =>
    WithLp.toLp 2 (fun i : Fin 3 => ivHi (idxAt a i))
  let diagLin (s : Fin 3 → ℝ) : R3 →ₗ[ℝ] R3 := {
    toFun := fun u => WithLp.toLp 2 (fun i : Fin 3 => s i * u i)
    map_add' := fun u v => by ext i; change s i * (u i + v i) = s i * u i + s i * v i; ring
    map_smul' := fun c u => by ext i; change s i * (c * u i) = c * (s i * u i); ring
  }
  let diagAffFwd (a : Fin 3 × Fin 3 × Fin 3) : R3 →ᵃ[ℝ] R3 :=
    (diagLin (fun i => ivSlope (idxAt a i))).toAffineMap +
      AffineMap.const ℝ R3 (WithLp.toLp 2 (fun i : Fin 3 => ivConst (idxAt a i)))
  let diagAffInv (a : Fin 3 × Fin 3 × Fin 3) : R3 →ᵃ[ℝ] R3 :=
    (diagLin (fun i => (ivSlope (idxAt a i))⁻¹)).toAffineMap +
      AffineMap.const ℝ R3
        (WithLp.toLp 2 (fun i : Fin 3 => -((ivSlope (idxAt a i))⁻¹ * ivConst (idxAt a i))))
  have hDiagFwd_apply : ∀ a u i,
      diagAffFwd a u i = ivSlope (idxAt a i) * u i + ivConst (idxAt a i) :=
    fun _ _ _ => rfl
  have hDiagInv_apply : ∀ a x i,
      diagAffInv a x i = (ivSlope (idxAt a i))⁻¹ * (x i - ivConst (idxAt a i)) := by
    intro a x i
    change (ivSlope (idxAt a i))⁻¹ * x i + -((ivSlope (idxAt a i))⁻¹ * ivConst (idxAt a i)) =
      (ivSlope (idxAt a i))⁻¹ * (x i - ivConst (idxAt a i))
    ring
  have hDiagLeft : ∀ a u, diagAffInv a (diagAffFwd a u) = u := by
    intro a u; ext i
    rw [hDiagInv_apply, hDiagFwd_apply]
    have hne : ivSlope (idxAt a i) ≠ 0 := ne_of_gt (hIvSlopePos (idxAt a i))
    field_simp [hne]; ring
  have hDiagRight : ∀ a x, diagAffFwd a (diagAffInv a x) = x := by
    intro a x; ext i
    rw [hDiagFwd_apply, hDiagInv_apply]
    have hne : ivSlope (idxAt a i) ≠ 0 := ne_of_gt (hIvSlopePos (idxAt a i))
    field_simp [hne]; ring

  let allIdx3 : List (Fin 3 × Fin 3 × Fin 3) :=
    (List.finRange 3).flatMap (fun k₀ =>
      (List.finRange 3).flatMap (fun k₁ =>
        (List.finRange 3).map (fun k₂ => (k₀, k₁, k₂))))
  let midIdx : Fin 3 × Fin 3 × Fin 3 := (1, 1, 1)
  let L26 : List (Fin 3 × Fin 3 × Fin 3) :=
    (allIdx3.filter (fun a => decide (a ≠ midIdx))).dedup
  have hMemAllIdx3 : ∀ a : Fin 3 × Fin 3 × Fin 3, a ∈ allIdx3 := by
    rintro ⟨k₀, k₁, k₂⟩
    fin_cases k₀ <;> fin_cases k₁ <;> fin_cases k₂ <;> decide
  have hMemL26 : ∀ a : Fin 3 × Fin 3 × Fin 3, a ∈ L26 ↔ a ≠ midIdx := by
    intro a
    rw [List.mem_dedup, List.mem_filter]
    simp [hMemAllIdx3 a]
  have hCollarCover26 :
      {u : R3 | ∃ a ∈ L26, u ∈ closedBox3 (boxLo a) (boxHi a)} =
        closedCube3 (9 / 8) \ openCube3 1 := by
    ext u
    simp only [Set.mem_ofPred_eq, hMemL26, Set.mem_sdiff, closedCube3, openCube3]
    constructor
    · rintro ⟨a, hne_mid, hu_box⟩
      refine ⟨fun i => ?_, fun h_open => hne_mid ?_⟩
      · have hui := hu_box i
        change ivLo (idxAt a i) ≤ u i ∧ u i ≤ ivHi (idxAt a i) at hui
        generalize hk : idxAt a i = k
        rw [hk] at hui
        fin_cases k <;> dsimp [ivLo, ivHi] at hui <;>
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      · refine hIdxAt_inj a midIdx (fun i => ?_)
        have hui := hu_box i
        have hoi := abs_lt.mp (h_open i)
        change ivLo (idxAt a i) ≤ u i ∧ u i ≤ ivHi (idxAt a i) at hui
        have hmid_i : idxAt midIdx i = 1 := by fin_cases i <;> rfl
        rw [hmid_i]
        generalize hk : idxAt a i = k
        rw [hk] at hui
        fin_cases k <;> dsimp [ivLo, ivHi] at hui
        · exfalso; linarith
        · rfl
        · exfalso; linarith
    · rintro ⟨hu_cl, hu_nop⟩
      let kOf : Fin 3 → Fin 3 := fun i =>
        if u i ≤ -1 then 0 else if 1 ≤ u i then 2 else 1
      let a : Fin 3 × Fin 3 × Fin 3 := (kOf 0, kOf 1, kOf 2)
      have hIdx_a : ∀ i : Fin 3, idxAt a i = kOf i := by intro i; fin_cases i <;> rfl
      refine ⟨a, fun hEq => hu_nop (fun i => ?_), fun i => ?_⟩
      · have hk1 : kOf i = 1 := by
          have := congrArg (fun b => idxAt b i) hEq
          rw [hIdx_a i] at this
          simpa [midIdx, idxAt] using (by fin_cases i <;> exact this)
        dsimp [kOf] at hk1
        by_cases hle : u i ≤ -1
        · simp [hle] at hk1
        · by_cases hge : 1 ≤ u i
          · simp [hle, hge] at hk1
          · exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · change ivLo (idxAt a i) ≤ u i ∧ u i ≤ ivHi (idxAt a i)
        rw [hIdx_a i]
        rcases abs_le.mp (hu_cl i) with ⟨hlo98, hhi98⟩
        dsimp [kOf]
        by_cases hle : u i ≤ -1
        · simp [hle, ivLo, ivHi]; linarith
        · by_cases hge : 1 ≤ u i
          · simp [hle, hge, ivLo, ivHi]; linarith
          · simp [hle, hge, ivLo, ivHi]; exact ⟨by linarith, by linarith⟩

  have hPA_bcol : IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 1) b_collar := by
    rw [← hCollarCover26]
    refine hBoxListPA L26 boxLo boxHi b_collar (List.nodup_dedup _)
      (fun a _ i => hIvLt (idxAt a i))
      (fun a _ b _ hne => ?_)
      (fun a ha => ?_)
    · rw [Set.disjoint_left]
      intro u hua hub
      apply hne
      refine hIdxAt_inj a b (fun i => ?_)
      by_contra hik
      exact hIvOpenDisj (idxAt a i) (idxAt b i) hik (u i) ⟨hua i, hub i⟩
    · have hne_mid : a ≠ midIdx := (hMemL26 a).mp ha
      let imgLo : R3 := diagAffFwd a (boxLo a)
      let imgHi : R3 := diagAffFwd a (boxHi a)
      have hImgLt : ∀ i : Fin 3, imgLo i < imgHi i := by
        intro i
        dsimp [imgLo, imgHi]
        rw [hDiagFwd_apply, hDiagFwd_apply]
        have hlt_i : boxLo a i < boxHi a i := hIvLt (idxAt a i)
        have hmul_lt := mul_lt_mul_of_pos_left hlt_i (hIvSlopePos (idxAt a i))
        linarith
      have hImgBoxEq : diagAffInv a '' closedBox3 imgLo imgHi = closedBox3 (boxLo a) (boxHi a) := by
        ext u
        constructor
        · rintro ⟨x, hx, rfl⟩ i
          have hxi := hx i
          dsimp [imgLo, imgHi] at hxi
          rw [hDiagFwd_apply, hDiagFwd_apply] at hxi
          rw [hDiagInv_apply]
          have hs_pos := hIvSlopePos (idxAt a i)
          exact ⟨(le_inv_mul_iff₀ hs_pos).mpr (by linarith [hxi.1]),
                 (inv_mul_le_iff₀ hs_pos).mpr (by linarith [hxi.2])⟩
        · intro hu
          refine ⟨diagAffFwd a u, fun i => ?_, hDiagLeft a u⟩
          have hui := hu i
          dsimp [imgLo, imgHi]
          rw [hDiagFwd_apply, hDiagFwd_apply, hDiagFwd_apply]
          have hs_nonneg := le_of_lt (hIvSlopePos (idxAt a i))
          have hm1 := mul_le_mul_of_nonneg_left hui.1 hs_nonneg
          have hm2 := mul_le_mul_of_nonneg_left hui.2 hs_nonneg
          exact ⟨by linarith, by linarith⟩
      have hImgSubCol : closedBox3 imgLo imgHi ⊆ closedCube3 1 \ openCube3 (1 - η) := by
        intro x hx
        refine ⟨fun i => ?_, fun h_op => hne_mid ?_⟩
        · have hxi := hx i
          dsimp [imgLo, imgHi] at hxi
          rw [hDiagFwd_apply, hDiagFwd_apply] at hxi
          change ivSlope (idxAt a i) * ivLo (idxAt a i) + ivConst (idxAt a i) ≤ x i ∧
            x i ≤ ivSlope (idxAt a i) * ivHi (idxAt a i) + ivConst (idxAt a i) at hxi
          generalize hk : idxAt a i = k
          rw [hk] at hxi
          fin_cases k <;> dsimp [ivLo, ivHi, ivSlope, ivConst, r'] at hxi <;>
            exact abs_le.mpr ⟨by linarith [hη.1, hη.2], by linarith [hη.1, hη.2]⟩
        · refine hIdxAt_inj a midIdx (fun i => ?_)
          have hxi := hx i
          have hoi := abs_lt.mp (h_op i)
          dsimp [imgLo, imgHi] at hxi
          rw [hDiagFwd_apply, hDiagFwd_apply] at hxi
          change ivSlope (idxAt a i) * ivLo (idxAt a i) + ivConst (idxAt a i) ≤ x i ∧
            x i ≤ ivSlope (idxAt a i) * ivHi (idxAt a i) + ivConst (idxAt a i) at hxi
          have hmid_i : idxAt midIdx i = 1 := by fin_cases i <;> rfl
          rw [hmid_i]
          generalize hk : idxAt a i = k
          rw [hk] at hxi
          fin_cases k <;> dsimp [ivLo, ivHi, ivSlope, ivConst, r'] at hxi
          · exfalso; linarith [hη.1]
          · rfl
          · exfalso; linarith [hη.1]
      have hPA_img : IsPiecewiseAffineMapOn (closedBox3 imgLo imgHi) h :=
        poly_cell_partition_restriction_and_pullback.1 _ _ [boxPolyCell imgLo imgHi] h
          (hSingleBoxPart imgLo imgHi hImgLt) hImgSubCol hPA_col
      have hPA_pull : IsPiecewiseAffineMapOn (closedBox3 (boxLo a) (boxHi a)) (h ∘ diagAffFwd a) := by
        rw [← hImgBoxEq]
        refine poly_cell_partition_restriction_and_pullback.2 (closedBox3 imgLo imgHi)
          (diagAffInv a) (diagAffFwd a) (h ∘ diagAffFwd a) (hDiagRight a) (hDiagLeft a) ?_
        have hComp : (h ∘ diagAffFwd a) ∘ diagAffInv a = h := by
          funext x; simp [Function.comp, hDiagRight a x]
        rwa [hComp]
      refine hPA_congr (fun u hu => ?_) hPA_pull
      dsimp only [b_collar, Function.comp]
      congr 1
      ext i
      have hui := hu i
      have hτ_eq := hTauOnIv (idxAt a i) (u i) hui.1 hui.2
      rw [hDiagFwd_apply]
      fin_cases i <;> simpa [Φ_sq, BraidClosure.mkR3, idxAt] using hτ_eq

  
  obtain ⟨hCompPL, hCollarSpec⟩ := collar_boundary_triangulation_and_cone_matching
  obtain ⟨⟨K₀, hSphere_K₀, hCarrier_K₀⟩, hConeMatch⟩ :=
    hCollarSpec b_collar hPA_bcol hInj_bcol

  let L_verts : List R3 := K₀.flatMap surfTriVertList
  let diffPairs : List R3 := L_verts.flatMap (fun u => L_verts.map (fun v => u - v))
  let rootBound : R3 → ℝ := fun d =>
    if d 2 ≠ 0 then (|d 0| + |d 1|) / |d 2| + 1
    else if d 1 ≠ 0 then |d 0| / |d 1| + 1
    else 1
  have hRootNonneg : ∀ x ∈ diffPairs.map rootBound, (0 : ℝ) ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨d, _, rfl⟩
    dsimp only [rootBound]
    by_cases h2 : d 2 = 0
    · simp only [h2, ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases h1 : d 1 = 0
      · simp only [h1, not_true_eq_false, ↓reduceIte]; norm_num
      · simp only [h1, not_false_eq_true, ↓reduceIte]
        have hdiv : 0 ≤ |d 0| / |d 1| := div_nonneg (abs_nonneg _) (abs_nonneg _)
        linarith
    · simp only [ne_eq, h2, not_false_eq_true, ↓reduceIte]
      have hdiv : 0 ≤ (|d 0| + |d 1|) / |d 2| :=
        div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
      linarith
  let T_star : ℝ := 1 + (diffPairs.map rootBound).sum
  have hSumNonneg : 0 ≤ (diffPairs.map rootBound).sum := List.sum_nonneg hRootNonneg
  have hT_ge1 : 1 ≤ T_star := by dsimp [T_star]; linarith
  have hT_pos : 0 < T_star := by linarith
  let p_star : R3 := BraidClosure.mkR3 1 T_star (T_star ^ 2)
  have hp_norm_sq : ‖p_star‖ ^ 2 = 1 + T_star ^ 2 + (T_star ^ 2) ^ 2 := by
    simpa [p_star] using hNormMkR3 1 T_star (T_star ^ 2)
  have hp_norm_pos : 0 < ‖p_star‖ := by
    have hpos_sq : 0 < ‖p_star‖ ^ 2 := by rw [hp_norm_sq]; positivity
    rcases lt_or_eq_of_le (norm_nonneg p_star) with hlt | heq
    · exact hlt
    · exfalso; rw [← heq] at hpos_sq; norm_num at hpos_sq
  have hp_norm_ne : ‖p_star‖ ≠ 0 := ne_of_gt hp_norm_pos
  let e_dir : R3 := ‖p_star‖⁻¹ • p_star
  have hGen_K₀ : IsGenericHeightDir K₀ e_dir := by
    refine ⟨?_, ?_⟩
    · dsimp [e_dir]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_norm_pos, inv_mul_cancel₀ hp_norm_ne]
    · intro u hu v hv hInnerEq
      let d : R3 := u - v
      have hd_mem : d ∈ diffPairs :=
        List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
      have hd_le_sum : rootBound d ≤ (diffPairs.map rootBound).sum :=
        List.single_le_sum hRootNonneg (rootBound d) (List.mem_map_of_mem hd_mem)
      have hd_lt_T : rootBound d < T_star := by dsimp [T_star]; linarith
      have hInnerZero : inner ℝ e_dir d = 0 := by
        dsimp [d]
        rw [inner_sub_right, hInnerEq, sub_self]
      have hp_orth : 1 * d 0 + T_star * d 1 + T_star ^ 2 * d 2 = 0 := by
        dsimp [e_dir] at hInnerZero
        rw [inner_smul_left] at hInnerZero
        simp only [RCLike.conj_to_real, mul_eq_zero, inv_eq_zero, hp_norm_ne, false_or] at hInnerZero
        rwa [hInnerMkR3] at hInnerZero
      have hd2_zero : d 2 = 0 := by
        by_contra hd2_ne
        have hd2_pos : 0 < |d 2| := abs_pos.mpr hd2_ne
        have hrb : (|d 0| + |d 1|) / |d 2| + 1 < T_star := by
          simpa [rootBound, hd2_ne] using hd_lt_T
        have hmul1 : |d 0| + |d 1| + |d 2| < T_star * |d 2| := by
          have h1 : (|d 0| + |d 1|) / |d 2| < T_star - 1 := by linarith
          have h2 : |d 0| + |d 1| < (T_star - 1) * |d 2| := (div_lt_iff₀ hd2_pos).mp h1
          linarith
        have hmul2 : T_star * |d 0| + T_star * |d 1| + T_star * |d 2| < T_star ^ 2 * |d 2| := by
          have := mul_lt_mul_of_pos_left hmul1 hT_pos
          nlinarith
        have htri : T_star ^ 2 * |d 2| ≤ |d 0| + T_star * |d 1| := by
          have hEq2 : T_star ^ 2 * d 2 = -(d 0 + T_star * d 1) := by linarith [hp_orth]
          have hT2_pos : 0 < T_star ^ 2 := sq_pos_of_pos hT_pos
          calc T_star ^ 2 * |d 2|
              = |T_star ^ 2| * |d 2| := by rw [abs_of_pos hT2_pos]
            _ = |T_star ^ 2 * d 2| := (abs_mul _ _).symm
            _ = |-(d 0 + T_star * d 1)| := by rw [hEq2]
            _ = |d 0 + T_star * d 1| := abs_neg _
            _ ≤ |d 0| + |T_star * d 1| := abs_add_le _ _
            _ = |d 0| + T_star * |d 1| := by rw [abs_mul, abs_of_pos hT_pos]
        have hle_T0 : |d 0| ≤ T_star * |d 0| := by nlinarith [abs_nonneg (d 0), hT_ge1]
        have hpos_Td2 : 0 < T_star * |d 2| := mul_pos hT_pos hd2_pos
        linarith
      have hd1_zero : d 1 = 0 := by
        by_contra hd1_ne
        have hd1_pos : 0 < |d 1| := abs_pos.mpr hd1_ne
        have hrb : |d 0| / |d 1| + 1 < T_star := by
          simpa [rootBound, hd2_zero, hd1_ne] using hd_lt_T
        have hmul1 : |d 0| + |d 1| < T_star * |d 1| := by
          have h1 : |d 0| / |d 1| < T_star - 1 := by linarith
          have h2 : |d 0| < (T_star - 1) * |d 1| := (div_lt_iff₀ hd1_pos).mp h1
          linarith
        have hEq1 : T_star * d 1 = -d 0 := by rw [hd2_zero] at hp_orth; linarith
        have habs1 : T_star * |d 1| = |d 0| := by
          calc T_star * |d 1| = |T_star * d 1| := by rw [abs_mul, abs_of_pos hT_pos]
            _ = |-d 0| := by rw [hEq1]
            _ = |d 0| := abs_neg _
        linarith
      have hd0_zero : d 0 = 0 := by rw [hd2_zero, hd1_zero] at hp_orth; linarith
      ext i
      have hdi : d i = 0 := by fin_cases i <;> assumption
      change u i = v i
      change u i - v i = 0 at hdi
      linarith

  
  have hSurfAppend : ∀ A B : List (R3 × R3 × R3),
      surfCarrier (A ++ B) = surfCarrier A ∪ surfCarrier B := by
    intro A B
    ext x
    simp [surfCarrier, List.mem_append, or_and_right, exists_or]
  have hGlobalPLSymm : ∀ {Φ Φ_inv : R3 → R3},
      IsGlobalPLHomeoR3 Φ Φ_inv → IsGlobalPLHomeoR3 Φ_inv Φ := by
    rintro Φ Φ_inv ⟨hC, hCi, hL, hR, hPA⟩
    exact ⟨hCi, hC, hR, hL, fun R hRpos => ⟨(hPA R hRpos).2, (hPA R hRpos).1⟩⟩
  have hGlobalBallProps : ∀ (G G_inv : R3 → R3) (S : Set R3),
      IsGlobalPLHomeoR3 G G_inv →
      G '' S = plCubeBdry 1 →
      let B := G_inv '' closedCube3 1
      IsCompact B ∧
      IsClosed B ∧
      interior B = G_inv '' openCube3 1 ∧
      G_inv 0 ∈ interior B ∧
      closure (interior B) = B ∧
      B \ interior B = S ∧
      IsPreconnected (interior B) ∧
      IsPreconnected (Bᶜ) := by
    intro G G_inv S hPL hImgS
    let gHomeo : R3 ≃ₜ R3 := {
      toFun := G_inv
      invFun := G
      left_inv := hPL.2.2.2.1
      right_inv := hPL.2.2.1
      continuous_toFun := hPL.2.1
      continuous_invFun := hPL.1
    }
    have hInj_Ginv : Function.Injective G_inv := Function.LeftInverse.injective hPL.2.2.2.1
    have hCompB : IsCompact (G_inv '' closedCube3 1) := (hCompactCube 1).image hPL.2.1
    have hIntB : interior (G_inv '' closedCube3 1) = G_inv '' openCube3 1 := by
      calc interior (G_inv '' closedCube3 1)
          = gHomeo '' interior (closedCube3 1) := (gHomeo.image_interior (closedCube3 1)).symm
        _ = G_inv '' openCube3 1 := by rw [hIntCube 1 zero_lt_one]; rfl
    have hClosIntB : closure (interior (G_inv '' closedCube3 1)) = G_inv '' closedCube3 1 := by
      calc closure (interior (G_inv '' closedCube3 1))
          = closure (gHomeo '' openCube3 1) := by rw [hIntB]; rfl
        _ = gHomeo '' closure (openCube3 1) := (gHomeo.image_closure (openCube3 1)).symm
        _ = G_inv '' closedCube3 1 := by rw [hClosureOpenCube1]; rfl
    have hBdryB : (G_inv '' closedCube3 1) \ interior (G_inv '' closedCube3 1) = S := by
      rw [hIntB, ← Set.image_sdiff hInj_Ginv]
      change G_inv '' plCubeBdry 1 = S
      rw [← hImgS, Set.image_image]
      simp [hPL.2.2.1]
    have hComplB : (G_inv '' closedCube3 1)ᶜ = G_inv '' (closedCube3 1)ᶜ :=
      (gHomeo.image_compl (closedCube3 1)).symm
    refine ⟨hCompB, hCompB.isClosed, hIntB, ?_, hClosIntB, hBdryB, ?_, ?_⟩
    · rw [hIntB]; exact Set.mem_image_of_mem G_inv (hZeroInOpenCube 1 zero_lt_one)
    · rw [hIntB]; exact hPreconnOpenCube1.image G_inv hPL.2.1.continuousOn
    · rw [hComplB]; exact hPreconnComplCube1.image G_inv hPL.2.1.continuousOn

  
  let wfRel : WellFounded (fun K₁ K₂ : List (R3 × R3 × R3) =>
      Prod.Lex (· < ·) (· < ·) (sphereComplexity K₁ e_dir) (sphereComplexity K₂ e_dir)) :=
    InvImage.wf (fun K => sphereComplexity K e_dir)
      (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  have hStraightenAll : ∀ K : List (R3 × R3 × R3),
      IsPoly2Sphere K →
      IsGenericHeightDir K e_dir →
      ∃ Ψ Ψ_inv : R3 → R3,
        IsGlobalPLHomeoR3 Ψ Ψ_inv ∧
        Ψ '' surfCarrier K = plCubeBdry 1 := by
    intro K
    refine @WellFounded.induction _ _ wfRel
      (fun K => IsPoly2Sphere K → IsGenericHeightDir K e_dir →
        ∃ Ψ Ψ_inv : R3 → R3, IsGlobalPLHomeoR3 Ψ Ψ_inv ∧ Ψ '' surfCarrier K = plCubeBdry 1)
      K ?_
    intro K ih hSphere hGen
    by_cases hZero : sphereSaddleMult K e_dir = 0
    · exact zero_saddle_sphere_global_pl_straightening K e_dir hSphere hGen hZero
    · have hPos : 0 < sphereSaddleMult K e_dir := Nat.pos_of_ne_zero hZero
      obtain ⟨U₁_plus, U₂_plus, U₁_trim, U₂_trim, D_elev, D_dep, V_γ_hi, V_γ_lo,
        Φ₁, Φ₁_inv, Φ₂, Φ₂_inv, q₀,
        hSph₁, hGen₁, hLex₁, hSph₂, hGen₂, hLex₂,
        hK_split₁, hK_split₂,
        hSph_p1_t2, hSph_p1_dep, hSimp_lo, hInt_p1_t2, hInt_p1_dep, hInt_dep_t2,
        hNe_p1, hPre_p1, hPre_t2, hNe_dep, hPre_dep,
        hSph_p2_t1, hSph_p2_elev, hSimp_hi, hInt_p2_t1, hInt_p2_elev, hInt_elev_t1,
        hNe_p2, hPre_p2, hPre_t1, hNe_elev, hPre_elev,
        hPL_Φ₁, hImg_Φ₁, hPL_Φ₂, hImg_Φ₂, hNormGuard⟩ :=
        saddle_level_innermost_cycle_ear_surgery K e_dir hSphere hGen hPos
      obtain ⟨Ψ₁, Ψ₁_inv, hPL_Ψ₁, hImg_Ψ₁⟩ := ih (U₁_trim ++ D_elev) hLex₁ hSph₁ hGen₁
      obtain ⟨Ψ₂, Ψ₂_inv, hPL_Ψ₂, hImg_Ψ₂⟩ := ih (U₂_trim ++ D_dep) hLex₂ hSph₂ hGen₂
      let Ψ_cap₁ : R3 → R3 := Ψ₁ ∘ Φ₁_inv
      let Ψ_cap₁_inv : R3 → R3 := Φ₁ ∘ Ψ₁_inv
      have hPL_cap₁ : IsGlobalPLHomeoR3 Ψ_cap₁ Ψ_cap₁_inv :=
        hCompPL Φ₁_inv Φ₁ Ψ₁ Ψ₁_inv (hGlobalPLSymm hPL_Φ₁) hPL_Ψ₁
      have hImg_cap₁ : Ψ_cap₁ '' surfCarrier (U₁_plus ++ D_dep) = plCubeBdry 1 := by
        have hPre₁ : Φ₁_inv '' surfCarrier (U₁_plus ++ D_dep) = surfCarrier (U₁_trim ++ D_elev) := by
          rw [← hImg_Φ₁]
          ext x
          constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            rwa [hPL_Φ₁.2.2.1 z]
          · intro hx
            exact ⟨Φ₁ x, Set.mem_image_of_mem Φ₁ hx, hPL_Φ₁.2.2.1 x⟩
        calc Ψ_cap₁ '' surfCarrier (U₁_plus ++ D_dep)
            = Ψ₁ '' (Φ₁_inv '' surfCarrier (U₁_plus ++ D_dep)) := Set.image_comp Ψ₁ Φ₁_inv _
          _ = Ψ₁ '' surfCarrier (U₁_trim ++ D_elev) := by rw [hPre₁]
          _ = plCubeBdry 1 := hImg_Ψ₁
      let Ψ_cap₂ : R3 → R3 := Ψ₂ ∘ Φ₂_inv
      let Ψ_cap₂_inv : R3 → R3 := Φ₂ ∘ Ψ₂_inv
      have hPL_cap₂ : IsGlobalPLHomeoR3 Ψ_cap₂ Ψ_cap₂_inv :=
        hCompPL Φ₂_inv Φ₂ Ψ₂ Ψ₂_inv (hGlobalPLSymm hPL_Φ₂) hPL_Ψ₂
      have hImg_cap₂ : Ψ_cap₂ '' surfCarrier (U₂_plus ++ D_elev) = plCubeBdry 1 := by
        have hPre₂ : Φ₂_inv '' surfCarrier (U₂_plus ++ D_elev) = surfCarrier (U₂_trim ++ D_dep) := by
          rw [← hImg_Φ₂]
          ext x
          constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            rwa [hPL_Φ₂.2.2.1 z]
          · intro hx
            exact ⟨Φ₂ x, Set.mem_image_of_mem Φ₂ hx, hPL_Φ₂.2.2.1 x⟩
        calc Ψ_cap₂ '' surfCarrier (U₂_plus ++ D_elev)
            = Ψ₂ '' (Φ₂_inv '' surfCarrier (U₂_plus ++ D_elev)) := Set.image_comp Ψ₂ Φ₂_inv _
          _ = Ψ₂ '' surfCarrier (U₂_trim ++ D_dep) := by rw [hPre₂]
          _ = plCubeBdry 1 := hImg_Ψ₂

      let B₁ : Set R3 := Ψ_cap₁_inv '' closedCube3 1
      let B₂ : Set R3 := Ψ_cap₂_inv '' closedCube3 1
      obtain ⟨hComp_B₁, hClosed_B₁, _, hp_B₁, _, hBdry_B₁, _, _⟩ :=
        hGlobalBallProps Ψ_cap₁ Ψ_cap₁_inv (surfCarrier (U₁_plus ++ D_dep)) hPL_cap₁ hImg_cap₁
      obtain ⟨hComp_B₂, hClosed_B₂, _, _, _, hBdry_B₂, _, _⟩ :=
        hGlobalBallProps Ψ_cap₂ Ψ_cap₂_inv (surfCarrier (U₂_plus ++ D_elev)) hPL_cap₂ hImg_cap₂

      let U₂_open : Set R3 := surfCarrier U₂_trim \ plEdgeUnion V_γ_lo
      let U₁_open : Set R3 := surfCarrier U₁_trim \ plEdgeUnion V_γ_hi
      have hCov_U₂ : U₂_open ⊆ interior B₁ ∪ B₁ᶜ := by
        intro x hx
        by_cases hxB₁ : x ∈ B₁
        · left
          by_contra hx_nint
          have hx_bdry : x ∈ B₁ \ interior B₁ := ⟨hxB₁, hx_nint⟩
          rw [hBdry_B₁, hSurfAppend] at hx_bdry
          rcases hx_bdry with hx_p1 | hx_dep
          · exact hx.2 (by rw [← hInt_p1_t2]; exact ⟨hx_p1, hx.1⟩)
          · exact hx.2 (by rw [← hInt_dep_t2]; exact ⟨hx_dep, hx.1⟩)
        · exact Or.inr hxB₁
      have hCov_U₁ : U₁_open ⊆ interior B₂ ∪ B₂ᶜ := by
        intro x hx
        by_cases hxB₂ : x ∈ B₂
        · left
          by_contra hx_nint
          have hx_bdry : x ∈ B₂ \ interior B₂ := ⟨hxB₂, hx_nint⟩
          rw [hBdry_B₂, hSurfAppend] at hx_bdry
          rcases hx_bdry with hx_p2 | hx_elev
          · exact hx.2 (by rw [← hInt_p2_t1]; exact ⟨hx_p2, hx.1⟩)
          · exact hx.2 (by rw [← hInt_elev_t1]; exact ⟨hx_elev, hx.1⟩)
        · exact Or.inr hxB₂

      have hOutsideChoice : U₂_open ⊆ B₁ᶜ ∨ U₁_open ⊆ B₂ᶜ := by
        by_contra hNeither
        rcases not_or.mp hNeither with ⟨hNot₁, hNot₂⟩
        rw [Set.not_subset] at hNot₁ hNot₂
        rcases hNot₁ with ⟨w₂, hw₂_open, hw₂_ncompl⟩
        rcases hNot₂ with ⟨w₁, hw₁_open, hw₁_ncompl⟩
        have hw₂_int : w₂ ∈ interior B₁ := by
          rcases hCov_U₂ hw₂_open with h_in | h_out
          · exact h_in
          · exact absurd h_out hw₂_ncompl
        have hw₁_int : w₁ ∈ interior B₂ := by
          rcases hCov_U₁ hw₁_open with h_in | h_out
          · exact h_in
          · exact absurd h_out hw₁_ncompl
        have hDisj₁ : Disjoint (interior B₁) (B₁ᶜ) :=
          Set.disjoint_left.mpr (fun _ hx hc => hc (interior_subset hx))
        have hDisj₂ : Disjoint (interior B₂) (B₂ᶜ) :=
          Set.disjoint_left.mpr (fun _ hx hc => hc (interior_subset hx))
        have hU₂_in_B₁ : U₂_open ⊆ interior B₁ :=
          hPre_t2.subset_left_of_subset_union isOpen_interior hClosed_B₁.isOpen_compl
            hDisj₁ hCov_U₂ ⟨w₂, hw₂_open, hw₂_int⟩
        have hU₁_in_B₂ : U₁_open ⊆ interior B₂ :=
          hPre_t1.subset_left_of_subset_union isOpen_interior hClosed_B₂.isOpen_compl
            hDisj₂ hCov_U₁ ⟨w₁, hw₁_open, hw₁_int⟩
        let M : Set R3 := B₁ ∪ B₂
        have hComp_M : IsCompact M := hComp_B₁.union hComp_B₂
        have hp_intM : Ψ_cap₁_inv 0 ∈ interior M :=
          interior_mono Set.subset_union_left hp_B₁
        have hNe_M : M.Nonempty := ⟨Ψ_cap₁_inv 0, interior_subset hp_intM⟩
        obtain ⟨y_max, hy_max_M, hMax⟩ :=
          hComp_M.exists_isMaxOn hNe_M ((continuous_id.sub continuous_const).norm.continuousOn)
        have hMax' : ∀ z ∈ M, ‖z - q₀‖ ≤ ‖y_max - q₀‖ := isMaxOn_iff.mp hMax
        have hy_max_pos : 0 < ‖y_max - q₀‖ := by
          obtain ⟨ε, hε, hBall_p⟩ := Metric.isOpen_iff.mp isOpen_interior (Ψ_cap₁_inv 0) hp_intM
          by_cases hp_eq : Ψ_cap₁_inv 0 = q₀
          · let p' : R3 := Ψ_cap₁_inv 0 + BraidClosure.mkR3 (ε / 2) 0 0
            have hv_norm : ‖BraidClosure.mkR3 (ε / 2) 0 0‖ = ε / 2 := by
              have hsq := hNormMkR3 (ε / 2) 0 0
              have hnn : 0 ≤ ‖BraidClosure.mkR3 (ε / 2) 0 0‖ := norm_nonneg _
              have hsq' : ‖BraidClosure.mkR3 (ε / 2) 0 0‖ ^ 2 = (ε / 2) ^ 2 := by linarith
              nlinarith
            have hp'_mem : p' ∈ M := by
              apply interior_subset
              apply hBall_p
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]
              linarith
            have hp'_ne : p' ≠ q₀ := by
              intro hEq'
              have h0_coord : (p' - Ψ_cap₁_inv 0) 0 = ε / 2 := by
                simp [p', BraidClosure.mkR3]
              rw [hEq', hp_eq, sub_self] at h0_coord
              change (0 : ℝ) = ε / 2 at h0_coord
              linarith
            exact lt_of_lt_of_le (norm_sub_pos_iff.mpr hp'_ne) (hMax' p' hp'_mem)
          · exact lt_of_lt_of_le (norm_sub_pos_iff.mpr hp_eq)
              (hMax' (Ψ_cap₁_inv 0) (interior_subset hp_intM))
        have hy_max_ne_q₀ : y_max ≠ q₀ := norm_sub_pos_iff.mp hy_max_pos
        have hy_max_not_intM : y_max ∉ interior M := by
          intro hy_int
          obtain ⟨ε', hε', hBall_y⟩ := Metric.isOpen_iff.mp isOpen_interior y_max hy_int
          let v : R3 := y_max - q₀
          have hv_pos : 0 < ‖v‖ := hy_max_pos
          have hv_ne : ‖v‖ ≠ 0 := ne_of_gt hv_pos
          let t : ℝ := ε' / (2 * ‖v‖)
          have ht_pos : 0 < t := div_pos hε' (by linarith)
          let y' : R3 := y_max + t • v
          have hy'_mem : y' ∈ M := by
            apply interior_subset
            apply hBall_y
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos ht_pos]
            have hmul : t * ‖v‖ = ε' / 2 := by dsimp [t]; field_simp [hv_ne]
            linarith
          have hy'_norm : ‖y' - q₀‖ = (1 + t) * ‖v‖ := by
            have hsub : y' - q₀ = (1 + t) • v := by
              dsimp [y', v]; rw [add_smul, one_smul]; abel
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
          have hle := hMax' y' hy'_mem
          change ‖y' - q₀‖ ≤ ‖v‖ at hle
          rw [hy'_norm] at hle
          nlinarith
        have hy_not_intB₁ : y_max ∉ interior B₁ :=
          fun h1 => hy_max_not_intM (interior_mono Set.subset_union_left h1)
        have hy_not_intB₂ : y_max ∉ interior B₂ :=
          fun h2 => hy_max_not_intM (interior_mono Set.subset_union_right h2)
        have hy_not_open : y_max ∉ U₁_open ∪ U₂_open := by
          rintro (h1 | h2)
          · exact hy_not_intB₂ (hU₁_in_B₂ h1)
          · exact hy_not_intB₁ (hU₂_in_B₁ h2)
        have hy_in_guard : y_max ∈ (surfCarrier K \ (U₁_open ∪ U₂_open)) ∪
            surfCarrier D_elev ∪ surfCarrier D_dep := by
          rcases hy_max_M with hB1 | hB2
          · have hbdry1 : y_max ∈ B₁ \ interior B₁ := ⟨hB1, hy_not_intB₁⟩
            rw [hBdry_B₁, hSurfAppend] at hbdry1
            rcases hbdry1 with hp1 | hdep
            · refine Or.inl (Or.inl ⟨?_, hy_not_open⟩)
              rw [hK_split₁]; exact Or.inl hp1
            · exact Or.inr hdep
          · have hbdry2 : y_max ∈ B₂ \ interior B₂ := ⟨hB2, hy_not_intB₂⟩
            rw [hBdry_B₂, hSurfAppend] at hbdry2
            rcases hbdry2 with hp2 | helev
            · refine Or.inl (Or.inl ⟨?_, hy_not_open⟩)
              rw [hK_split₂]; exact Or.inl hp2
            · exact Or.inl (Or.inr helev)
        rcases hNormGuard y_max hy_in_guard with hEq_q | ⟨z, hz_open, hlt_norm⟩
        · exact hy_max_ne_q₀ hEq_q
        · have hz_M : z ∈ M := by
            rcases hz_open with hz1 | hz2
            · exact Or.inr (interior_subset (hU₁_in_B₂ hz1))
            · exact Or.inl (interior_subset (hU₂_in_B₁ hz2))
          linarith [hMax' z hz_M]

      rcases hOutsideChoice with hExt₂ | hExt₁
      · obtain ⟨Θ, Θ_inv, hPL_Θ, hImg_Θ⟩ :=
          ball_disk_replacement_global_pl_push U₁_plus U₂_trim D_dep V_γ_lo Ψ_cap₁ Ψ_cap₁_inv
            hSph_p1_t2 hSph_p1_dep hSimp_lo hInt_p1_t2 hInt_p1_dep hInt_dep_t2
            hNe_p1 hPre_p1 hNe_dep hPre_dep hPL_cap₁ hImg_cap₁ hExt₂
        refine ⟨Ψ₂ ∘ Θ, Θ_inv ∘ Ψ₂_inv, hCompPL Θ Θ_inv Ψ₂ Ψ₂_inv hPL_Θ hPL_Ψ₂, ?_⟩
        rw [Set.image_comp, show surfCarrier K = surfCarrier (U₁_plus ++ U₂_trim) by
          rw [hSurfAppend, hK_split₁], hImg_Θ,
          show surfCarrier (D_dep ++ U₂_trim) = surfCarrier (U₂_trim ++ D_dep) by
            rw [hSurfAppend, hSurfAppend, Set.union_comm], hImg_Ψ₂]
      · obtain ⟨Θ, Θ_inv, hPL_Θ, hImg_Θ⟩ :=
          ball_disk_replacement_global_pl_push U₂_plus U₁_trim D_elev V_γ_hi Ψ_cap₂ Ψ_cap₂_inv
            hSph_p2_t1 hSph_p2_elev hSimp_hi hInt_p2_t1 hInt_p2_elev hInt_elev_t1
            hNe_p2 hPre_p2 hNe_elev hPre_elev hPL_cap₂ hImg_cap₂ hExt₁
        refine ⟨Ψ₁ ∘ Θ, Θ_inv ∘ Ψ₁_inv, hCompPL Θ Θ_inv Ψ₁ Ψ₁_inv hPL_Θ hPL_Ψ₁, ?_⟩
        rw [Set.image_comp, show surfCarrier K = surfCarrier (U₂_plus ++ U₁_trim) by
          rw [hSurfAppend, hK_split₂], hImg_Θ,
          show surfCarrier (D_elev ++ U₁_trim) = surfCarrier (U₁_trim ++ D_elev) by
            rw [hSurfAppend, hSurfAppend, Set.union_comm], hImg_Ψ₁]

  
  obtain ⟨Ψ, Ψ_inv, hPL_Ψ, hImg_Ψ_K₀⟩ := hStraightenAll K₀ hSphere_K₀ hGen_K₀
  have hImg_Ψ0 : Ψ '' (b_collar '' plCubeBdry 1) = plCubeBdry 1 := by
    rwa [← hCarrier_K₀]
  let B_S : Set R3 := Ψ_inv '' closedCube3 1
  obtain ⟨hComp_BS, hClosed_BS, _, _, hClosInt_BS, hBdry_BS, hPre_intBS, hPre_BSc⟩ :=
    hGlobalBallProps Ψ Ψ_inv (b_collar '' plCubeBdry 1) hPL_Ψ hImg_Ψ0
  have hSameBdry : B_S \ interior B_S = W_ball \ interior W_ball :=
    hBdry_BS.trans hb_img_bdry

  have hW_sub_BS : W_ball ⊆ B_S := by
    let U₁ : Set R3 := interior W_ball ∩ B_Sᶜ
    let U₂ : Set R3 := W_ballᶜ ∩ B_Sᶜ
    have hOpen_U₁ : IsOpen U₁ := isOpen_interior.inter hClosed_BS.isOpen_compl
    have hOpen_U₂ : IsOpen U₂ := hClosed_W.isOpen_compl.inter hClosed_BS.isOpen_compl
    have hDisj_U : Disjoint U₁ U₂ :=
      Set.disjoint_left.mpr (fun _ hz₁ hz₂ => hz₂.1 (interior_subset hz₁.1))
    have hCov_U : B_Sᶜ ⊆ U₁ ∪ U₂ := by
      intro z hz_nBS
      by_cases hzW : z ∈ W_ball
      · left
        refine ⟨?_, hz_nBS⟩
        by_contra hz_nintW
        have hz_bdry : z ∈ W_ball \ interior W_ball := ⟨hzW, hz_nintW⟩
        rw [← hSameBdry] at hz_bdry
        exact hz_nBS hz_bdry.1
      · exact Or.inr ⟨hzW, hz_nBS⟩
    obtain ⟨R_max, hR_max⟩ := (hComp_W.union hComp_BS).isBounded.exists_norm_le
    let z_far : R3 := BraidClosure.mkR3 (max R_max 0 + 1) 0 0
    have hz_far_gt : R_max < ‖z_far‖ := by
      have h0 : |z_far 0| ≤ ‖z_far‖ := hCoord_le_norm z_far 0
      have hz0 : z_far 0 = max R_max 0 + 1 := rfl
      rw [hz0, abs_of_pos (by linarith [le_max_right R_max 0])] at h0
      linarith [le_max_left R_max 0]
    have hz_far_nW : z_far ∉ W_ball :=
      fun hw => not_le_of_gt hz_far_gt (hR_max z_far (Or.inl hw))
    have hz_far_nBS : z_far ∈ B_Sᶜ :=
      fun hbs => not_le_of_gt hz_far_gt (hR_max z_far (Or.inr hbs))
    have hBSc_sub_U₂ : B_Sᶜ ⊆ U₂ :=
      hPre_BSc.subset_right_of_subset_union hOpen_U₁ hOpen_U₂ hDisj_U hCov_U
        ⟨z_far, hz_far_nBS, hz_far_nW, hz_far_nBS⟩
    intro z hzW
    by_contra hz_nBS
    exact (hBSc_sub_U₂ hz_nBS).1 hzW

  have hBS_sub_W : B_S ⊆ W_ball := by
    have hIntSub : interior W_ball ⊆ interior B_S := interior_mono hW_sub_BS
    let V₁ : Set R3 := interior W_ball
    let V₂ : Set R3 := W_ballᶜ ∩ interior B_S
    have hOpen_V₁ : IsOpen V₁ := isOpen_interior
    have hOpen_V₂ : IsOpen V₂ := hClosed_W.isOpen_compl.inter isOpen_interior
    have hDisj_V : Disjoint V₁ V₂ :=
      Set.disjoint_left.mpr (fun _ hz₁ hz₂ => hz₂.1 (interior_subset hz₁))
    have hCov_V : interior B_S ⊆ V₁ ∪ V₂ := by
      intro z hz_intBS
      by_cases hzW : z ∈ W_ball
      · left
        by_contra hz_nintW
        have hz_bdry : z ∈ W_ball \ interior W_ball := ⟨hzW, hz_nintW⟩
        rw [← hSameBdry] at hz_bdry
        exact hz_bdry.2 hz_intBS
      · exact Or.inr ⟨hzW, hz_intBS⟩
    obtain ⟨w₀, hw₀⟩ := hNonemptyIntW
    have hIntBS_sub_V₁ : interior B_S ⊆ V₁ :=
      hPre_intBS.subset_left_of_subset_union hOpen_V₁ hOpen_V₂ hDisj_V hCov_V
        ⟨w₀, hIntSub hw₀, hw₀⟩
    dsimp only [B_S]
    rw [← hClosInt_BS]
    exact closure_minimal (Set.Subset.trans hIntBS_sub_V₁ interior_subset) hClosed_W

  have hBS_eq_W : Ψ_inv '' closedCube3 1 = W_ball :=
    Set.Subset.antisymm hBS_sub_W hW_sub_BS

  
  obtain ⟨G_cube, hPA_G, hInj_G, hImg_G0, hBdry_G⟩ :=
    hConeMatch Ψ Ψ_inv hPL_Ψ hImg_Ψ0
  have hImg_G : G_cube '' closedCube3 1 = W_ball := hImg_G0.trans hBS_eq_W

  let F : R3 → R3 := fun x => G_cube ((r')⁻¹ • x)
  have hF_bdry : ∀ x ∈ plCubeBdry r', F x = h x := by
    intro x hx
    have hu_bdry : (r')⁻¹ • x ∈ plCubeBdry 1 := hScaleBdryInv x hx
    dsimp only [F]
    rw [hBdry_G _ hu_bdry, hb_bdry _ hu_bdry, smul_inv_smul₀ hr'_ne]

  let scaleFwd : R3 →ᵃ[ℝ] R3 := (r' • (LinearMap.id : R3 →ₗ[ℝ] R3)).toAffineMap
  let scaleInv : R3 →ᵃ[ℝ] R3 := ((r')⁻¹ • (LinearMap.id : R3 →ₗ[ℝ] R3)).toAffineMap
  have hScaleLeft : ∀ u : R3, scaleInv (scaleFwd u) = u :=
    fun u => inv_smul_smul₀ hr'_ne u
  have hScaleRight : ∀ x : R3, scaleFwd (scaleInv x) = x :=
    fun x => smul_inv_smul₀ hr'_ne x
  have hScaleImgCube : scaleFwd '' closedCube3 1 = closedCube3 r' := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩ i
      change |r' * u i| ≤ r'
      rw [abs_mul, abs_of_pos hr'_pos]
      nlinarith [hu i]
    · intro hx
      refine ⟨scaleInv x, fun i => ?_, hScaleRight x⟩
      change |(r')⁻¹ * x i| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr hr'_pos), inv_mul_le_iff₀ hr'_pos, mul_one]
      exact hx i
  have hPA_F : IsPiecewiseAffineMapOn (closedCube3 r') F := by
    rw [← hScaleImgCube]
    refine poly_cell_partition_restriction_and_pullback.2 (closedCube3 1)
      scaleFwd scaleInv F hScaleLeft hScaleRight ?_
    have hComp : F ∘ scaleFwd = G_cube := by
      funext u; dsimp [F, scaleFwd]; rw [inv_smul_smul₀ hr'_ne]
    rwa [hComp]
  have hInj_F : Set.InjOn F (closedCube3 r') := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hu₁ : scaleInv x₁ ∈ closedCube3 1 := by
      rw [← hScaleImgCube] at hx₁
      rcases hx₁ with ⟨u, hu, rfl⟩
      rwa [hScaleLeft]
    have hu₂ : scaleInv x₂ ∈ closedCube3 1 := by
      rw [← hScaleImgCube] at hx₂
      rcases hx₂ with ⟨u, hu, rfl⟩
      rwa [hScaleLeft]
    have hSu_eq : scaleInv x₁ = scaleInv x₂ := hInj_G hu₁ hu₂ hEq
    calc x₁ = scaleFwd (scaleInv x₁) := (hScaleRight x₁).symm
      _ = scaleFwd (scaleInv x₂) := by rw [hSu_eq]
      _ = x₂ := hScaleRight x₂
  have hImg_F : F '' closedCube3 r' = W_ball := by
    rw [← hScaleImgCube, ← Set.image_comp]
    have hComp : F ∘ scaleFwd = G_cube := by
      funext u; dsimp [F, scaleFwd]; rw [inv_smul_smul₀ hr'_ne]
    rw [hComp, hImg_G]

  let F_inv : R3 → R3 := fun y =>
    if hy : ∃ x ∈ closedCube3 r', F x = y then Classical.choose hy else 0
  have hMaps_F : Set.MapsTo F (closedCube3 r') W_ball := by
    intro x hx; rw [← hImg_F]; exact Set.mem_image_of_mem F hx
  have hFinv_spec : ∀ y ∈ W_ball, F_inv y ∈ closedCube3 r' ∧ F (F_inv y) = y := by
    intro y hy
    have hex : ∃ x ∈ closedCube3 r', F x = y := by rwa [← hImg_F] at hy
    dsimp only [F_inv]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hMaps_Finv : Set.MapsTo F_inv W_ball (closedCube3 r') :=
    fun y hy => (hFinv_spec y hy).1
  have hRight_Finv : ∀ y ∈ W_ball, F (F_inv y) = y :=
    fun y hy => (hFinv_spec y hy).2
  have hLeft_Finv : ∀ x ∈ closedCube3 r', F_inv (F x) = x := by
    intro x hx
    obtain ⟨hmem, hFEq⟩ := hFinv_spec (F x) (hMaps_F hx)
    exact hInj_F hmem hx hFEq

  obtain ⟨cells_X, hPart_X, hAff_X⟩ := hPA_F.2
  have hSubCell_X : ∀ i : Fin cells_X.length, polyCellSet cells_X[i] ⊆ closedCube3 r' := by
    intro i x hx
    rw [hPart_X.2.2]
    exact ⟨cells_X[i], List.getElem_mem _, hx⟩
  have hClosedPolyCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hUniv : polyCellSet [] = Set.univ := by ext y; simp [polyCellSet]
      rw [hUniv]; exact isClosed_univ
    | cons p ps ih =>
      have hCons : polyCellSet (p :: ps) = {y : R3 | inner ℝ p.1 y ≤ p.2} ∩ polyCellSet ps := by
        ext y; simp [polyCellSet]
      rw [hCons]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hCellInvData : ∀ i : Fin cells_X.length,
      ∃ (H' : PolyCell3) (A_inv : R3 →ᵃ[ℝ] R3),
        polyCellSet H' = F '' polyCellSet cells_X[i] ∧
        interior (polyCellSet H') = F '' interior (polyCellSet cells_X[i]) ∧
        Set.EqOn F_inv A_inv (polyCellSet H') := by
    intro i
    let P_i : Set R3 := polyCellSet cells_X[i]
    have hPi_sub : P_i ⊆ closedCube3 r' := hSubCell_X i
    obtain ⟨A_i, hEq_Ai⟩ := hAff_X cells_X[i] (List.getElem_mem _)
    have hAi_apply : ∀ x : R3, A_i x = A_i.linear x + A_i 0 := by
      intro x; simpa [vadd_eq_add] using A_i.map_vadd 0 x
    have hInjLin : Function.Injective A_i.linear := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      change A_i.linear v = 0 at hv
      by_contra hv_ne
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have hv_norm_ne : ‖v‖ ≠ 0 := ne_of_gt hv_pos
      obtain ⟨x₀, hx₀_int⟩ := hPart_X.1 cells_X[i] (List.getElem_mem _)
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
      let t : ℝ := ε / (2 * ‖v‖)
      have ht_pos : 0 < t := div_pos hε (by linarith)
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hx₀_Pi : x₀ ∈ P_i := interior_subset hx₀_int
      have hxt_Pi : x₀ + t • v ∈ P_i := by
        apply interior_subset
        apply hBall
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos ht_pos]
        have hmul : t * ‖v‖ = ε / 2 := by dsimp [t]; field_simp [hv_norm_ne]
        linarith
      have hFEq : F (x₀ + t • v) = F x₀ := by
        calc F (x₀ + t • v)
            = A_i (x₀ + t • v) := hEq_Ai hxt_Pi
          _ = A_i.linear (x₀ + t • v) + A_i 0 := hAi_apply _
          _ = A_i.linear x₀ + t • A_i.linear v + A_i 0 := by rw [map_add, map_smul]
          _ = A_i.linear x₀ + A_i 0 := by rw [hv, smul_zero, add_zero]
          _ = A_i x₀ := (hAi_apply x₀).symm
          _ = F x₀ := (hEq_Ai hx₀_Pi).symm
      have hx_eq : x₀ + t • v = x₀ := hInj_F (hPi_sub hxt_Pi) (hPi_sub hx₀_Pi) hFEq
      have htv_zero : t • v = 0 := by
        calc t • v = (x₀ + t • v) - x₀ := (add_sub_cancel_left x₀ (t • v)).symm
          _ = x₀ - x₀ := by rw [hx_eq]
          _ = 0 := sub_self x₀
      rcases smul_eq_zero.mp htv_zero with ht0 | hv0
      · exact ht_ne ht0
      · exact hv_ne hv0
    let e_i : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo A_i.linear hInjLin
    have he_apply : ∀ u : R3, e_i u = A_i.linear u :=
      fun u => congrFun (LinearEquiv.coe_ofInjectiveEndo A_i.linear hInjLin) u
    let L_inv : R3 →ₗ[ℝ] R3 := e_i.symm.toLinearMap
    let c_inv : R3 := -e_i.symm (A_i 0)
    let A_inv : R3 →ᵃ[ℝ] R3 := L_inv.toAffineMap + AffineMap.const ℝ R3 c_inv
    have hAinv_apply : ∀ y : R3, A_inv y = L_inv y + c_inv := fun _ => rfl
    have hA_left : ∀ x : R3, A_inv (A_i x) = x := by
      intro x
      rw [hAinv_apply, hAi_apply, ← he_apply x]
      dsimp [L_inv, c_inv]
      rw [map_add, e_i.symm_apply_apply]
      abel
    have hA_right : ∀ y : R3, A_i (A_inv y) = y := by
      intro y
      rw [hAi_apply, hAinv_apply, ← he_apply (L_inv y + c_inv)]
      dsimp [L_inv, c_inv]
      rw [map_add, map_neg, e_i.apply_symm_apply, e_i.apply_symm_apply]
      abel
    let homeo_i : R3 ≃ₜ R3 := {
      toFun := A_i
      invFun := A_inv
      left_inv := hA_left
      right_inv := hA_right
      continuous_toFun := A_i.continuous_of_finiteDimensional
      continuous_invFun := A_inv.continuous_of_finiteDimensional
    }
    let H' : PolyCell3 :=
      cells_X[i].map (fun p : R3 × ℝ =>
        (LinearMap.adjoint L_inv p.1, p.2 - inner ℝ p.1 c_inv))
    have hImgEq_F : A_i '' P_i = F '' P_i := Set.image_congr hEq_Ai.symm
    have hImgIntEq_F : A_i '' interior P_i = F '' interior P_i :=
      Set.image_congr (hEq_Ai.mono interior_subset).symm
    have hSet_H' : polyCellSet H' = F '' P_i := by
      rw [← hImgEq_F]
      ext y
      simp only [polyCellSet, H', List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        Set.mem_ofPred_eq]
      have hEquiv : (∀ p ∈ cells_X[i],
          inner ℝ (LinearMap.adjoint L_inv p.1) y ≤ p.2 - inner ℝ p.1 c_inv) ↔
          A_inv y ∈ P_i := by
        refine forall₂_congr (fun p _ => ?_)
        rw [LinearMap.adjoint_inner_left, hAinv_apply, inner_add_right]
        exact ⟨fun h => by linarith, fun h => by linarith⟩
      rw [hEquiv]
      constructor
      · intro hmem
        exact ⟨A_inv y, hmem, hA_right y⟩
      · rintro ⟨x, hx, rfl⟩
        rwa [hA_left x]
    have hInt_H' : interior (polyCellSet H') = F '' interior P_i := by
      rw [hSet_H', ← hImgEq_F, ← hImgIntEq_F]
      exact (homeo_i.image_interior P_i).symm
    refine ⟨H', A_inv, hSet_H', hInt_H', ?_⟩
    intro y hy
    rw [hSet_H'] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [hLeft_Finv x (hPi_sub hx), hEq_Ai hx, hA_left x]

  choose H'_of A_inv_of hCellInv_spec using hCellInvData
  let cells_Y : List PolyCell3 := (List.finRange cells_X.length).map H'_of
  have hPart_Y : IsPolyCellPartition W_ball cells_Y := by
    refine ⟨?_, ?_, ?_⟩
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨i, _, rfl⟩
      rw [(hCellInv_spec i).2.1]
      exact (hPart_X.1 cells_X[i] (List.getElem_mem _)).image F
    · intro a b hab
      have ha_lt : a.val < cells_X.length := by simpa [cells_Y] using a.isLt
      have hb_lt : b.val < cells_X.length := by simpa [cells_Y] using b.isLt
      let ia : Fin cells_X.length := ⟨a.val, ha_lt⟩
      let ib : Fin cells_X.length := ⟨b.val, hb_lt⟩
      have hiab : ia ≠ ib := fun hEq => hab (Fin.ext (Fin.mk.inj hEq))
      change Disjoint (interior (polyCellSet (cells_Y[a.val]'a.isLt)))
        (interior (polyCellSet (cells_Y[b.val]'b.isLt)))
      have hGet_a : cells_Y[a.val]'a.isLt = H'_of ia := by simp [cells_Y, ia]
      have hGet_b : cells_Y[b.val]'b.isLt = H'_of ib := by simp [cells_Y, ib]
      rw [hGet_a, hGet_b, (hCellInv_spec ia).2.1, (hCellInv_spec ib).2.1, Set.disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hFEq⟩
      have hx_eq : x₁ = x₂ :=
        hInj_F (hSubCell_X ia (interior_subset hx₁))
          (hSubCell_X ib (interior_subset hx₂)) hFEq.symm
      rw [hx_eq] at hx₁
      exact Set.disjoint_left.mp (hPart_X.2.1 ia ib hiab) hx₁ hx₂
    · rw [← hImg_F]
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, cells_Y, List.mem_map, List.mem_finRange,
        true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hPart_X.2.2] at hx
        rcases hx with ⟨H, hH_mem, hx_H⟩
        obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hH_mem
        let ik : Fin cells_X.length := ⟨k, hk_lt⟩
        refine ⟨H'_of ik, ⟨ik, rfl⟩, ?_⟩
        rw [(hCellInv_spec ik).1]
        exact Set.mem_image_of_mem F hx_H
      · rintro ⟨_, ⟨i, rfl⟩, hy_H'⟩
        rw [(hCellInv_spec i).1] at hy_H'
        rcases hy_H' with ⟨x, hx_i, rfl⟩
        exact ⟨x, hSubCell_X i hx_i, rfl⟩

  have hAff_Y : ∀ H' ∈ cells_Y, ∃ A_inv : R3 →ᵃ[ℝ] R3, Set.EqOn F_inv A_inv (polyCellSet H') := by
    intro H' hH'
    rcases List.mem_map.mp hH' with ⟨i, _, rfl⟩
    exact ⟨A_inv_of i, (hCellInv_spec i).2.2⟩
  have hContCellList : ∀ L : List PolyCell3,
      (∀ H' ∈ L, ContinuousOn F_inv (polyCellSet H')) →
      IsClosed {y : R3 | ∃ H' ∈ L, y ∈ polyCellSet H'} ∧
      ContinuousOn F_inv {y : R3 | ∃ H' ∈ L, y ∈ polyCellSet H'} := by
    intro L hContL
    induction L with
    | nil =>
      have hEmpty : {y : R3 | ∃ H' ∈ ([] : List PolyCell3), y ∈ polyCellSet H'} = ∅ := by
        ext y; simp
      rw [hEmpty]
      exact ⟨isClosed_empty, continuousOn_empty F_inv⟩
    | cons H₀ Hs ih =>
      obtain ⟨hCl_Hs, hCont_Hs⟩ := ih (fun H' hH' => hContL H' (List.mem_cons_of_mem H₀ hH'))
      have hSetEq : {y : R3 | ∃ H' ∈ H₀ :: Hs, y ∈ polyCellSet H'} =
          polyCellSet H₀ ∪ {y : R3 | ∃ H' ∈ Hs, y ∈ polyCellSet H'} := by
        ext y; simp [List.mem_cons, or_and_right, exists_or]
      rw [hSetEq]
      have hCl_0 : IsClosed (polyCellSet H₀) := hClosedPolyCell H₀
      exact ⟨hCl_0.union hCl_Hs,
        (hContL H₀ List.mem_cons_self).union_of_isClosed hCont_Hs hCl_0 hCl_Hs⟩
  have hCont_Finv : ContinuousOn F_inv W_ball := by
    rw [hPart_Y.2.2]
    refine (hContCellList cells_Y (fun H' hH' => ?_)).2
    obtain ⟨A_inv, hEqA⟩ := hAff_Y H' hH'
    exact A_inv.continuous_of_finiteDimensional.continuousOn.congr hEqA
  have hPA_Finv : IsPiecewiseAffineMapOn W_ball F_inv :=
    ⟨hCont_Finv, cells_Y, hPart_Y, hAff_Y⟩

  exact ⟨F, F_inv, ⟨hPA_F, hPA_Finv, hMaps_F, hMaps_Finv, hLeft_Finv, hRight_Finv⟩, hF_bdry⟩

