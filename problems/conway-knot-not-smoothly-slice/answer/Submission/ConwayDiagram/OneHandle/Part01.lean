import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem one_handle_dyadic_reparam_and_pinched_squeeze : ∀ (η : ℝ), η ∈ Set.Ioo (0 : ℝ) (1 / 2) →
    ∀ (h h_inv : R3 → R3),
      Continuous h →
      Continuous h_inv →
      (∀ x : R3, h_inv (h x) = x) →
      (∀ y : R3, h (h_inv y) = y) →
      IsPiecewiseAffineMapOn (oneHandleEndCollar η 2) h →
      ∃ (Ψ_rad Ψ_rad_inv : R3 → R3),
        Continuous Ψ_rad ∧
        ContinuousOn Ψ_rad_inv {w : R3 | |w 1| < 2 ∧ |w 2| < 2} ∧
        Ψ_rad '' Set.univ = {w : R3 | |w 1| < 2 ∧ |w 2| < 2} ∧
        (∀ x : R3, |(Ψ_rad x) 1| < 2 ∧ |(Ψ_rad x) 2| < 2 ∧ (Ψ_rad x) 0 = x 0) ∧
        (∀ x : R3, Ψ_rad_inv (Ψ_rad x) = x) ∧
        (∀ w : R3, |w 1| < 2 → |w 2| < 2 → Ψ_rad (Ψ_rad_inv w) = w) ∧
        (∀ x : R3, |x 1| ≤ 1 → |x 2| ≤ 1 → Ψ_rad x = x) ∧
        (∀ N : ℕ, 1 ≤ N →
          IsPiecewiseAffineMapOn
            {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)}
            (h ∘ Ψ_rad)) ∧
        (∀ (F₁ F₁_inv : R3 → R3) (C_bd : ℝ),
          0 ≤ C_bd →
          ContinuousOn F₁ (oneHandleSlab 1) →
          ContinuousOn F₁_inv ((h ∘ Ψ_rad) '' oneHandleSlab 1) →
          Set.MapsTo F₁ (oneHandleSlab 1) ((h ∘ Ψ_rad) '' oneHandleSlab 1) →
          Set.MapsTo F₁_inv ((h ∘ Ψ_rad) '' oneHandleSlab 1) (oneHandleSlab 1) →
          (∀ x ∈ oneHandleSlab 1, F₁_inv (F₁ x) = x) →
          (∀ y ∈ (h ∘ Ψ_rad) '' oneHandleSlab 1, F₁ (F₁_inv y) = y) →
          (∀ x ∈ oneHandleSlab 1, 1 - (3 / 4 : ℝ) * η ≤ |x 0| → F₁ x = h (Ψ_rad x)) →
          IsPiecewiseAffineMapOn (oneHandleBox 1 1) F₁ →
          (∀ x ∈ oneHandleSlab 1, ∀ i : Fin 3, |F₁_inv (h (Ψ_rad x)) i - x i| ≤ C_bd) →
          ∃ (h' h'_inv : R3 → R3) (E : ℝ × R3 → R3),
            Continuous h' ∧
            Continuous h'_inv ∧
            (∀ x : R3, h'_inv (h' x) = x) ∧
            (∀ y : R3, h' (h'_inv y) = y) ∧
            (∀ x : R3, x ∉ oneHandleOpen (1 - η / 2) 2 → h' x = h x) ∧
            IsPiecewiseAffineMapOn (oneHandleBox 1 1) h' ∧
            Continuous E ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => E (s, x))) ∧
            (∀ x : R3, E (0, x) = h x) ∧
            (∀ x : R3, E (1, x) = h' x) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1,
              ∀ x : R3, x ∉ oneHandleOpen (1 - η / 2) 2 → E (s, x) = h x)) :=
by
  classical
  intro η hη h h_inv hCont_h hCont_hinv hLeft_h hRight_h hPA_collar

  have hStepA :
      ∃ (Ψ_rad Ψ_rad_inv : R3 → R3),
        Continuous Ψ_rad ∧
        ContinuousOn Ψ_rad_inv {w : R3 | |w 1| < 2 ∧ |w 2| < 2} ∧
        Ψ_rad '' Set.univ = {w : R3 | |w 1| < 2 ∧ |w 2| < 2} ∧
        (∀ x : R3, |(Ψ_rad x) 1| < 2 ∧ |(Ψ_rad x) 2| < 2 ∧ (Ψ_rad x) 0 = x 0) ∧
        (∀ x : R3, Ψ_rad_inv (Ψ_rad x) = x) ∧
        (∀ w : R3, |w 1| < 2 → |w 2| < 2 → Ψ_rad (Ψ_rad_inv w) = w) ∧
        (∀ x : R3, |x 1| ≤ 1 → |x 2| ≤ 1 → Ψ_rad x = x) ∧
        (∀ N : ℕ, 1 ≤ N →
          IsPiecewiseAffineMapOn
            {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)}
            (h ∘ Ψ_rad)) := by
    let A_dyad : ℕ → ℝ → ℝ := fun k t =>
      (2 - (1 / 2 : ℝ) ^ (k - 1)) + (t - (k : ℝ)) * (1 / 2 : ℝ) ^ k
    let w_dyad : ℕ → ℝ := fun k => 2 - (1 / 2 : ℝ) ^ (k - 1)
    have hw_succ : ∀ m : ℕ, w_dyad (m + 1) = 2 - (1 / 2 : ℝ) ^ m :=
      fun m => by simp [w_dyad]
    let B_dyad : ℕ → ℝ → ℝ := fun k w => (k : ℝ) + 2 - (2 - w) * (2 : ℝ) ^ k
    let tau_pos : ℝ → ℝ := fun t =>
      if t ≤ 1 then t
      else
        let m : ℕ := (Int.floor t).toNat
        A_dyad m t
    let tau : ℝ → ℝ := fun t =>
      if 0 ≤ t then tau_pos t else - tau_pos (-t)
    let tau_inv_pos : ℝ → ℝ := fun w =>
      if w ≤ 1 then w
      else if hw2 : w < 2 then
        let hEx : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < 2 - w :=
          exists_pow_lt_of_lt_one (by linarith) (by norm_num)
        B_dyad (Nat.find hEx) w
      else 0
    let tau_inv : ℝ → ℝ := fun w =>
      if 0 ≤ w then tau_inv_pos w else - tau_inv_pos (-w)

    have hTau_odd : ∀ t : ℝ, tau (-t) = - tau t := by
      intro t
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · have h1 : 0 ≤ -t := by linarith
        have h2 : ¬ (0 ≤ t) := not_le.mpr hlt
        simp [tau, h1, h2]
      · simp [tau, tau_pos]
      · have h1 : ¬ (0 ≤ -t) := by linarith
        have h2 : 0 ≤ t := le_of_lt hgt
        simp [tau, h1, h2]

    have hTau_id : ∀ t : ℝ, |t| ≤ 1 → tau t = t := by
      intro t ht
      rcases abs_le.mp ht with ⟨hlo, hhi⟩
      by_cases h0 : 0 ≤ t
      · simp [tau, tau_pos, h0, hhi]
      · have h2 : -t ≤ 1 := by linarith
        simp [tau, tau_pos, h0, h2]

    have hTau_pos_unit : ∀ (k : ℕ), 1 ≤ k →
        ∀ t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), tau t = A_dyad k t := by
      intro k hk t ⟨ht_lo, ht_hi⟩
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have ht0 : 0 ≤ t := by linarith
      have htau_eq : tau t = tau_pos t := by simp [tau, ht0]
      rw [htau_eq]
      rcases eq_or_lt_of_le (le_trans hk_r ht_lo) with heq1 | hgt1
      · have ht1 : t = 1 := heq1.symm
        have hk1_r : (k : ℝ) = 1 := le_antisymm (by linarith) hk_r
        have hk1 : k = 1 := by exact_mod_cast hk1_r
        subst ht1 hk1
        simp [tau_pos, A_dyad]
        norm_num
      · rcases lt_or_eq_of_le ht_hi with hlt_hi | rfl
        · have hfl : Int.floor t = (k : ℤ) :=
            Int.floor_eq_iff.mpr ⟨ht_lo, by push_cast; exact hlt_hi⟩
          have hm : (Int.floor t).toNat = k := by rw [hfl]; exact Int.toNat_natCast k
          dsimp only [tau_pos]
          simp only [not_le.mpr hgt1, ↓reduceIte, hm]
        · have hcast : (k : ℝ) + 1 = (((k + 1 : ℕ) : ℤ) : ℝ) := by push_cast; ring
          have hfl : Int.floor ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℤ) := by
            rw [hcast, Int.floor_intCast]
          have hm : (Int.floor ((k : ℝ) + 1)).toNat = k + 1 := by
            rw [hfl]; exact Int.toNat_natCast (k + 1)
          have hk_pow : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega]
            rw [pow_succ]
          dsimp only [tau_pos, A_dyad]
          simp only [not_le.mpr hgt1, ↓reduceIte, hm, Nat.add_sub_cancel]
          push_cast
          rw [hk_pow]
          ring

    have hTau_unit_aff : ∀ k : ℤ, ∃ c s : ℝ,
        0 < s ∧ ∀ t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), tau t = c + s * t := by
      intro k
      by_cases hk1 : 1 ≤ k
      · let n : ℕ := k.toNat
        have hn1 : 1 ≤ n := by omega
        have hn_z : (n : ℤ) = k := Int.toNat_of_nonneg (by omega)
        have hn_r : (n : ℝ) = (k : ℝ) := by exact_mod_cast hn_z
        refine ⟨(2 - (1 / 2 : ℝ) ^ (n - 1)) - (n : ℝ) * (1 / 2 : ℝ) ^ n,
          (1 / 2 : ℝ) ^ n, by positivity, ?_⟩
        intro t ht
        rw [← hn_r] at ht
        rw [hTau_pos_unit n hn1 t ht]
        dsimp only [A_dyad]
        ring
      · by_cases hk0 : k = 0
        · subst hk0
          refine ⟨0, 1, zero_lt_one, fun t ht => ?_⟩
          push_cast at ht
          rw [hTau_id t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
          ring
        · by_cases hkm1 : k = -1
          · subst hkm1
            refine ⟨0, 1, zero_lt_one, fun t ht => ?_⟩
            push_cast at ht
            rw [hTau_id t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
            ring
          · have hkle : k ≤ -2 := by omega
            let n : ℕ := (-k - 1).toNat
            have hn1 : 1 ≤ n := by omega
            have hn_z : (n : ℤ) = -k - 1 := Int.toNat_of_nonneg (by omega)
            have hk_r : (k : ℝ) = -(n : ℝ) - 1 := by
              have hz : k = -(n : ℤ) - 1 := by omega
              exact_mod_cast hz
            refine ⟨-((2 - (1 / 2 : ℝ) ^ (n - 1)) - (n : ℝ) * (1 / 2 : ℝ) ^ n),
              (1 / 2 : ℝ) ^ n, by positivity, ?_⟩
            intro t ht
            rw [hk_r] at ht
            have hnt : -t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
            have h1 := hTau_pos_unit n hn1 (-t) hnt
            have hodd := hTau_odd t
            dsimp only [A_dyad] at h1
            linarith

    have hCont_tau : Continuous tau := by
      rw [continuous_iff_continuousAt]
      intro t₀
      let k : ℤ := Int.floor t₀
      obtain ⟨c₁, s₁, _, hAff₁⟩ := hTau_unit_aff (k - 1)
      obtain ⟨c₂, s₂, _, hAff₂⟩ := hTau_unit_aff k
      have hC₁ : ContinuousOn tau (Set.Icc ((k - 1 : ℤ) : ℝ) (k : ℝ)) := by
        have hLin₁ : Continuous (fun t : ℝ => c₁ + s₁ * t) :=
          continuous_const.add (continuous_const.mul continuous_id)
        refine hLin₁.continuousOn.congr ?_
        intro t ht
        exact hAff₁ t ⟨ht.1, by push_cast at ht ⊢; linarith [ht.2]⟩
      have hC₂ : ContinuousOn tau (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
        have hLin₂ : Continuous (fun t : ℝ => c₂ + s₂ * t) :=
          continuous_const.add (continuous_const.mul continuous_id)
        exact hLin₂.continuousOn.congr hAff₂
      have hUnion : Set.Icc ((k - 1 : ℤ) : ℝ) (k : ℝ) ∪ Set.Icc (k : ℝ) ((k : ℝ) + 1) =
          Set.Icc ((k - 1 : ℤ) : ℝ) ((k : ℝ) + 1) :=
        Set.Icc_union_Icc_eq_Icc (by push_cast; linarith) (by linarith)
      have hC_both : ContinuousOn tau (Set.Icc ((k - 1 : ℤ) : ℝ) ((k : ℝ) + 1)) := by
        rw [← hUnion]
        exact hC₁.union_of_isClosed hC₂ isClosed_Icc isClosed_Icc
      refine hC_both.continuousAt (Icc_mem_nhds ?_ ?_)
      · have := Int.floor_le t₀; push_cast; linarith
      · exact Int.lt_floor_add_one t₀

    have hTau_gt1 : ∀ t : ℝ, 1 < t → 1 ≤ tau t ∧ tau t < 2 := by
      intro t ht
      have hfl1 : (1 : ℤ) ≤ Int.floor t := Int.le_floor.mpr (by norm_num; linarith)
      let k : ℕ := (Int.floor t).toNat
      have hk1 : 1 ≤ k := by omega
      have hk_z : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg (by omega)
      have hk_r : (k : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hk_z
      have ht_lo : (k : ℝ) ≤ t := by rw [hk_r]; exact Int.floor_le t
      have ht_hi : t < (k : ℝ) + 1 := by rw [hk_r]; exact Int.lt_floor_add_one t
      rw [hTau_pos_unit k hk1 t ⟨ht_lo, le_of_lt ht_hi⟩]
      dsimp only [A_dyad]
      have hk_pow : (1 / 2 : ℝ) ^ (k - 1) = 2 * (1 / 2 : ℝ) ^ k := by
        have h1 : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          rw [pow_succ]
        linarith
      have hp_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      have hp_le : (1 / 2 : ℝ) ^ (k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      refine ⟨?_, ?_⟩
      · have hnonneg : 0 ≤ (t - (k : ℝ)) * (1 / 2 : ℝ) ^ k :=
          mul_nonneg (by linarith) (le_of_lt hp_pos)
        linarith
      · rw [hk_pow]
        have hpos_rem : 0 < (2 - (t - (k : ℝ))) * (1 / 2 : ℝ) ^ k :=
          mul_pos (by linarith) hp_pos
        linarith

    have hTau_lt2 : ∀ t : ℝ, |tau t| < 2 := by
      intro t
      by_cases hle : |t| ≤ 1
      · rw [hTau_id t hle]; linarith
      · rw [not_le] at hle
        rcases lt_abs.mp hle with ht1 | htm1
        · obtain ⟨h1, h2⟩ := hTau_gt1 t ht1
          rw [abs_of_nonneg (by linarith)]
          exact h2
        · obtain ⟨h1, h2⟩ := hTau_gt1 (-t) (by linarith)
          have hodd := hTau_odd t
          rw [show tau t = - tau (-t) by linarith, abs_neg, abs_of_nonneg (by linarith)]
          exact h2

    have hTauInv_odd : ∀ w : ℝ, tau_inv (-w) = - tau_inv w := by
      intro w
      rcases lt_trichotomy w 0 with hlt | rfl | hgt
      · have h1 : 0 ≤ -w := by linarith
        have h2 : ¬ (0 ≤ w) := not_le.mpr hlt
        simp [tau_inv, h1, h2]
      · simp [tau_inv, tau_inv_pos]
      · have h1 : ¬ (0 ≤ -w) := by linarith
        have h2 : 0 ≤ w := le_of_lt hgt
        simp [tau_inv, h1, h2]

    have hTauInv_id : ∀ w : ℝ, |w| ≤ 1 → tau_inv w = w := by
      intro w hw
      rcases abs_le.mp hw with ⟨hlo, hhi⟩
      by_cases h0 : 0 ≤ w
      · simp [tau_inv, tau_inv_pos, h0, hhi]
      · have h2 : -w ≤ 1 := by linarith
        simp [tau_inv, tau_inv_pos, h0, h2]

    have hBA_id : ∀ (k : ℕ), 1 ≤ k →
        (∀ t : ℝ, B_dyad k (A_dyad k t) = t) ∧ (∀ w : ℝ, A_dyad k (B_dyad k w) = w) := by
      intro k hk
      have h12 : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      have h21 : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [mul_comm, h12]
      have hk_pow : (1 / 2 : ℝ) ^ (k - 1) = 2 * (1 / 2 : ℝ) ^ k := by
        have h1 : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          rw [pow_succ]
        linarith
      refine ⟨fun t => ?_, fun w => ?_⟩
      · dsimp only [B_dyad, A_dyad]
        rw [hk_pow]
        calc (k : ℝ) + 2 - (2 - ((2 - 2 * (1 / 2 : ℝ) ^ k) + (t - (k : ℝ)) * (1 / 2 : ℝ) ^ k)) * (2 : ℝ) ^ k
            = (k : ℝ) + 2 - (2 - t + (k : ℝ)) * ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) := by ring
          _ = t := by rw [h12]; ring
      · dsimp only [A_dyad, B_dyad]
        rw [hk_pow]
        calc (2 - 2 * (1 / 2 : ℝ) ^ k) + ((k : ℝ) + 2 - (2 - w) * (2 : ℝ) ^ k - (k : ℝ)) * (1 / 2 : ℝ) ^ k
            = 2 - (2 - w) * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by ring
          _ = w := by rw [h21]; ring

    have hTauInv_dyad : ∀ (k : ℕ), 1 ≤ k →
        ∀ w ∈ Set.Icc (w_dyad k) (w_dyad (k + 1)), tau_inv w = B_dyad k w := by
      intro k hk w ⟨hw_lo, hw_hi⟩
      have hwk_ge1 : 1 ≤ w_dyad k := by
        dsimp only [w_dyad]
        have : (1 / 2 : ℝ) ^ (k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hwk1_lt2 : w_dyad (k + 1) < 2 := by
        rw [hw_succ k]
        have : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
        linarith
      have hw0 : 0 ≤ w := by linarith
      have hw_lt2 : w < 2 := lt_of_le_of_lt hw_hi hwk1_lt2
      have hti_eq : tau_inv w = tau_inv_pos w := by simp [tau_inv, hw0]
      rw [hti_eq]
      rcases eq_or_lt_of_le (le_trans hwk_ge1 hw_lo) with heq1 | hgt1
      · have hw1 : w = 1 := heq1.symm
        subst hw1
        have hk1 : k = 1 := by
          by_contra hne
          have hk2 : 1 ≤ k - 1 := by omega
          have hp : (1 / 2 : ℝ) ^ (k - 1) ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hk2
          dsimp only [w_dyad] at hw_lo
          linarith
        subst hk1
        simp [tau_inv_pos, B_dyad]; norm_num
      · have hEx : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < 2 - w :=
          exists_pow_lt_of_lt_one (by linarith) (by norm_num)
        rcases lt_or_eq_of_le hw_hi with hlt_hi | rfl
        · have hlt_k : (1 / 2 : ℝ) ^ k < 2 - w := by
            rw [hw_succ k] at hlt_hi; linarith
          have hle_k1 : 2 - w ≤ (1 / 2 : ℝ) ^ (k - 1) := by
            dsimp only [w_dyad] at hw_lo; linarith
          have hm_le : Nat.find hEx ≤ k := Nat.find_min' hEx hlt_k
          have hm_ge : k ≤ Nat.find hEx := by
            by_contra hlt_m
            have hm_le1 : Nat.find hEx ≤ k - 1 := by omega
            have hp : (1 / 2 : ℝ) ^ (k - 1) ≤ (1 / 2 : ℝ) ^ (Nat.find hEx) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_le1
            have hspec : (1 / 2 : ℝ) ^ (Nat.find hEx) < 2 - w := Nat.find_spec hEx
            linarith
          have hm_eq : Nat.find hEx = k := le_antisymm hm_le hm_ge
          dsimp only [tau_inv_pos]
          simp only [not_le.mpr hgt1, hw_lt2, ↓reduceIte, ↓reduceDIte, hm_eq]
        · have hsub_eq : 2 - w_dyad (k + 1) = (1 / 2 : ℝ) ^ k := by
            rw [hw_succ k]; ring
          have hlt_k1 : (1 / 2 : ℝ) ^ (k + 1) < 2 - w_dyad (k + 1) := by
            rw [hsub_eq, pow_succ]
            have : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
            linarith
          have hm_le : Nat.find hEx ≤ k + 1 := Nat.find_min' hEx hlt_k1
          have hm_ge : k + 1 ≤ Nat.find hEx := by
            by_contra hlt_m
            have hm_lek : Nat.find hEx ≤ k := by omega
            have hp : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (Nat.find hEx) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_lek
            have hspec : (1 / 2 : ℝ) ^ (Nat.find hEx) < 2 - w_dyad (k + 1) := Nat.find_spec hEx
            linarith
          have hm_eq : Nat.find hEx = k + 1 := le_antisymm hm_le hm_ge
          have h12 : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
          dsimp only [tau_inv_pos]
          simp only [not_le.mpr hgt1, hw_lt2, ↓reduceIte, ↓reduceDIte, hm_eq]
          dsimp only [B_dyad]
          rw [hsub_eq, pow_succ]
          push_cast
          calc (k : ℝ) + 1 + 2 - (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ k * 2)
              = (k : ℝ) + 1 + 2 - ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) * 2 := by ring
            _ = (k : ℝ) + 2 - (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [h12]; ring

    have hLeft_tau : ∀ t : ℝ, tau_inv (tau t) = t := by
      intro t
      have hgt1 : ∀ u : ℝ, 1 < u → tau_inv (tau u) = u := by
        intro u hu
        have hfl1 : (1 : ℤ) ≤ Int.floor u := Int.le_floor.mpr (by norm_num; linarith)
        let k : ℕ := (Int.floor u).toNat
        have hk1 : 1 ≤ k := by omega
        have hk_r : (k : ℝ) = (Int.floor u : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ Int.floor u)
        have hu_mem : u ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
          ⟨by rw [hk_r]; exact Int.floor_le u, le_of_lt (by rw [hk_r]; exact Int.lt_floor_add_one u)⟩
        rw [hTau_pos_unit k hk1 u hu_mem]
        have hA_mem : A_dyad k u ∈ Set.Icc (w_dyad k) (w_dyad (k + 1)) := by
          rw [hw_succ k]
          dsimp only [A_dyad, w_dyad]
          have hp_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
          have hk_pow : (1 / 2 : ℝ) ^ (k - 1) = 2 * (1 / 2 : ℝ) ^ k := by
            have h1 : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega]
              rw [pow_succ]
            linarith
          refine ⟨?_, ?_⟩
          · have : 0 ≤ (u - (k : ℝ)) * (1 / 2 : ℝ) ^ k := mul_nonneg (by linarith [hu_mem.1]) (le_of_lt hp_pos)
            linarith
          · have : (u - (k : ℝ)) * (1 / 2 : ℝ) ^ k ≤ 1 * (1 / 2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right (by linarith [hu_mem.2]) (le_of_lt hp_pos)
            linarith
        rw [hTauInv_dyad k hk1 (A_dyad k u) hA_mem, (hBA_id k hk1).1 u]
      by_cases hle : |t| ≤ 1
      · rw [hTau_id t hle, hTauInv_id t hle]
      · rw [not_le] at hle
        rcases lt_abs.mp hle with ht1 | htm1
        · exact hgt1 t ht1
        · have h1 : tau t = - tau (-t) := by linarith [hTau_odd t]
          rw [h1, hTauInv_odd (tau (-t)), hgt1 (-t) (by linarith), neg_neg]

    have hRight_tau : ∀ w : ℝ, |w| < 2 → tau (tau_inv w) = w := by
      intro w hw
      have hgt1 : ∀ v : ℝ, 1 < v → v < 2 → tau (tau_inv v) = v := by
        intro v hv1 hv2
        have hEx : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < 2 - v :=
          exists_pow_lt_of_lt_one (by linarith) (by norm_num)
        let k : ℕ := Nat.find hEx
        have hspec : (1 / 2 : ℝ) ^ k < 2 - v := Nat.find_spec hEx
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have hk_eq : k = 0 := by omega
          rw [hk_eq, pow_zero] at hspec
          linarith
        have hprev : 2 - v ≤ (1 / 2 : ℝ) ^ (k - 1) := by
          by_contra hlt
          exact Nat.find_min hEx (by omega : k - 1 < k) (not_le.mp hlt)
        have hv_mem : v ∈ Set.Icc (w_dyad k) (w_dyad (k + 1)) := by
          rw [hw_succ k]; dsimp only [w_dyad]
          exact ⟨by linarith, by linarith⟩
        rw [hTauInv_dyad k hk1 v hv_mem]
        have hB_mem : B_dyad k v ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
          dsimp only [B_dyad]
          have h12 : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
          have hq_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have hk_pow : (1 / 2 : ℝ) ^ (k - 1) = 2 * (1 / 2 : ℝ) ^ k := by
            have h1 : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega]
              rw [pow_succ]
            linarith
          refine ⟨?_, ?_⟩
          · have hm : (2 - v) * (2 : ℝ) ^ k ≤ (2 * (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hq_pos)
            have hprod : (2 * (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ k = 2 := by
              calc (2 * (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ k = 2 * ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) := by ring
                _ = 2 := by rw [h12]; ring
            linarith
          · have hm : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k ≤ (2 - v) * (2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right (le_of_lt hspec) (le_of_lt hq_pos)
            linarith
        rw [hTau_pos_unit k hk1 (B_dyad k v) hB_mem, (hBA_id k hk1).2 v]
      by_cases hle : |w| ≤ 1
      · rw [hTauInv_id w hle, hTau_id w hle]
      · rw [not_le] at hle
        rcases abs_lt.mp hw with ⟨hw_lo, hw_hi⟩
        rcases lt_abs.mp hle with hw1 | hwm1
        · exact hgt1 w hw1 hw_hi
        · have h1 : tau_inv w = - tau_inv (-w) := by linarith [hTauInv_odd w]
          rw [h1, hTau_odd (tau_inv (-w)), hgt1 (-w) (by linarith) (by linarith), neg_neg]

    have hContIcc_tau_inv : ∀ M : ℕ, ContinuousOn tau_inv (Set.Icc (-1 : ℝ) (w_dyad (M + 1))) := by
      intro M
      induction M with
      | zero =>
        have hw1 : w_dyad 1 = 1 := by simp [w_dyad]; norm_num
        rw [hw1]
        exact continuous_id.continuousOn.congr (fun w hw => hTauInv_id w (abs_le.mpr hw))
      | succ M ih =>
        have hle1 : (-1 : ℝ) ≤ w_dyad (M + 1) := by
          rw [hw_succ M]
          have : (1 / 2 : ℝ) ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        have hle2 : w_dyad (M + 1) ≤ w_dyad (M + 2) := by
          rw [hw_succ M, hw_succ (M + 1)]
          have : (1 / 2 : ℝ) ^ (M + 1) ≤ (1 / 2 : ℝ) ^ M :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith
        rw [← Set.Icc_union_Icc_eq_Icc hle1 hle2]
        have hCB : ContinuousOn tau_inv (Set.Icc (w_dyad (M + 1)) (w_dyad (M + 2))) := by
          have hLinB : Continuous (B_dyad (M + 1)) :=
            continuous_const.sub ((continuous_const.sub continuous_id).mul continuous_const)
          refine hLinB.continuousOn.congr ?_
          intro w hw
          exact hTauInv_dyad (M + 1) (by omega) w hw
        exact ih.union_of_isClosed hCB isClosed_Icc isClosed_Icc

    have hContOn_tau_inv : ContinuousOn tau_inv (Set.Ioo (-2 : ℝ) 2) := by
      rw [isOpen_Ioo.continuousOn_iff]
      intro w₀ ⟨hw_lo, hw_hi⟩
      have hPos : ∀ v₀ : ℝ, -1 < v₀ → v₀ < 2 → ContinuousAt tau_inv v₀ := by
        intro v₀ hv_lo hv_hi
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < 2 - v₀) (by norm_num : (1 / 2 : ℝ) < 1)
        refine (hContIcc_tau_inv n).continuousAt (Icc_mem_nhds hv_lo ?_)
        rw [hw_succ n]
        linarith
      by_cases hgt : -1 < w₀
      · exact hPos w₀ hgt hw_hi
      · have hnw_lo : -1 < -w₀ := by linarith
        have hnw_hi : -w₀ < 2 := by linarith
        have hC_neg : ContinuousAt (fun w => - tau_inv (-w)) w₀ :=
          ((hPos (-w₀) hnw_lo hnw_hi).comp continuous_neg.continuousAt).neg
        refine hC_neg.congr (Filter.Eventually.of_forall fun w => ?_)
        dsimp only
        linarith [hTauInv_odd w]

    let Ψ_rad : R3 → R3 := fun x => BraidClosure.mkR3 (x 0) (tau (x 1)) (tau (x 2))
    let Ψ_rad_inv : R3 → R3 := fun w => BraidClosure.mkR3 (w 0) (tau_inv (w 1)) (tau_inv (w 2))
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

    have hCont_Ψ : Continuous Ψ_rad := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact hCont_coord 0
      · exact hCont_tau.comp (hCont_coord 1)
      · exact hCont_tau.comp (hCont_coord 2)

    let W_tube : Set R3 := {w : R3 | |w 1| < 2 ∧ |w 2| < 2}
    have hContOn_Ψinv : ContinuousOn Ψ_rad_inv W_tube := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      fin_cases i
      · exact (hCont_coord 0).continuousOn
      · exact hContOn_tau_inv.comp (hCont_coord 1).continuousOn (fun w hw => abs_lt.mp hw.1)
      · exact hContOn_tau_inv.comp (hCont_coord 2).continuousOn (fun w hw => abs_lt.mp hw.2)

    have hCoord_Ψ : ∀ x : R3, |(Ψ_rad x) 1| < 2 ∧ |(Ψ_rad x) 2| < 2 ∧ (Ψ_rad x) 0 = x 0 :=
      fun x => ⟨hTau_lt2 (x 1), hTau_lt2 (x 2), rfl⟩

    have hLeft_Ψ : ∀ x : R3, Ψ_rad_inv (Ψ_rad x) = x := by
      intro x; ext i; fin_cases i <;> simp [Ψ_rad, Ψ_rad_inv, BraidClosure.mkR3, hLeft_tau]

    have hRight_Ψ : ∀ w : R3, |w 1| < 2 → |w 2| < 2 → Ψ_rad (Ψ_rad_inv w) = w := by
      intro w hw1 hw2; ext i; fin_cases i <;> simp [Ψ_rad, Ψ_rad_inv, BraidClosure.mkR3]
      · exact hRight_tau (w 1) hw1
      · exact hRight_tau (w 2) hw2

    have hId_Ψ : ∀ x : R3, |x 1| ≤ 1 → |x 2| ≤ 1 → Ψ_rad x = x := by
      intro x hx1 hx2; ext i; fin_cases i <;> simp [Ψ_rad, BraidClosure.mkR3]
      · exact hTau_id (x 1) hx1
      · exact hTau_id (x 2) hx2

    have hRange_Ψ : Ψ_rad '' Set.univ = W_tube := by
      ext w
      constructor
      · rintro ⟨x, _, rfl⟩
        exact ⟨(hCoord_Ψ x).1, (hCoord_Ψ x).2.1⟩
      · rintro ⟨hw1, hw2⟩
        exact ⟨Ψ_rad_inv w, Set.mem_univ _, hRight_Ψ w hw1 hw2⟩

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

    have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
      intro a b
      ext x
      simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, closedBox3, Set.mem_ofPred_eq]
      have hInner : ∀ (c₀ c₁ c₂ : ℝ),
          inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) x = c₀ * x 0 + c₁ * x 1 + c₂ * x 2 := by
        intro c₀ c₁ c₂
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        change x 0 * c₀ + x 1 * c₁ + x 2 * c₂ = c₀ * x 0 + c₁ * x 1 + c₂ * x 2
        ring
      simp only [hInner]
      constructor
      · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
        fin_cases i <;> dsimp <;> constructor <;> linarith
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

    have hSingleBoxPart : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
        IsPolyCellPartition (closedBox3 a b) [boxPolyCell a b] := by
      intro a b hab
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_singleton.mp hH with rfl
        rw [hBoxCellSet, (hIntBox a b hab).1]
        exact (hIntBox a b hab).2
      · intro i j hij
        have hi_lt : i.val < 1 := i.isLt
        have hj_lt : j.val < 1 := j.isLt
        exact False.elim (hij (Fin.ext (by omega)))
      · ext x; simp [hBoxCellSet]

    have hPA_congr : ∀ {X : Set R3} {f g : R3 → R3},
        Set.EqOn g f X → IsPiecewiseAffineMapOn X f → IsPiecewiseAffineMapOn X g := by
      intro X f g hEq ⟨hCont, cells, hPart, hAff⟩
      refine ⟨hCont.congr hEq, cells, hPart, fun H hH => ?_⟩
      obtain ⟨A, hA⟩ := hAff H hH
      exact ⟨A, (hEq.mono (fun x hx => by rw [hPart.2.2]; exact ⟨H, hH, hx⟩)).trans hA⟩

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

    let diagLin (s₁ s₂ : ℝ) : R3 →ₗ[ℝ] R3 :=
      { toFun := fun u => BraidClosure.mkR3 (u 0) (s₁ * u 1) (s₂ * u 2)
        map_add' := fun u v => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        map_smul' := fun r u => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
    let diagAffFwd (c₁ c₂ s₁ s₂ : ℝ) : R3 →ᵃ[ℝ] R3 :=
      (diagLin s₁ s₂).toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 0 c₁ c₂)
    let diagAffInv (c₁ c₂ s₁ s₂ : ℝ) : R3 →ᵃ[ℝ] R3 :=
      (diagLin s₁⁻¹ s₂⁻¹).toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 0 (- s₁⁻¹ * c₁) (- s₂⁻¹ * c₂))
    have hDiag_left : ∀ c₁ c₂ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ →
        ∀ u : R3, diagAffInv c₁ c₂ s₁ s₂ (diagAffFwd c₁ c₂ s₁ s₂ u) = u := by
      intro c₁ c₂ s₁ s₂ hs₁ hs₂ u
      have h1 : s₁ ≠ 0 := ne_of_gt hs₁
      have h2 : s₂ ≠ 0 := ne_of_gt hs₂
      ext i; fin_cases i
      · change u 0 + 0 + 0 = u 0; ring
      · change s₁⁻¹ * (s₁ * u 1 + c₁) + (- s₁⁻¹ * c₁) = u 1; field_simp [h1]; ring
      · change s₂⁻¹ * (s₂ * u 2 + c₂) + (- s₂⁻¹ * c₂) = u 2; field_simp [h2]; ring
    have hDiag_right : ∀ c₁ c₂ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ →
        ∀ w : R3, diagAffFwd c₁ c₂ s₁ s₂ (diagAffInv c₁ c₂ s₁ s₂ w) = w := by
      intro c₁ c₂ s₁ s₂ hs₁ hs₂ w
      have h1 : s₁ ≠ 0 := ne_of_gt hs₁
      have h2 : s₂ ≠ 0 := ne_of_gt hs₂
      ext i; fin_cases i
      · change (w 0 + 0) + 0 = w 0; ring
      · change s₁ * (s₁⁻¹ * w 1 + (- s₁⁻¹ * c₁)) + c₁ = w 1; field_simp [h1]; ring
      · change s₂ * (s₂⁻¹ * w 2 + (- s₂⁻¹ * c₂)) + c₂ = w 2; field_simp [h2]; ring

    have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      induction H with
      | nil =>
        have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [hEq]; exact isClosed_univ
      | cons p ps ih =>
        have hEq : polyCellSet (p :: ps) =
            {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
          ext x; simp [polyCellSet]
        rw [hEq]
        have hCont_in : Continuous (fun x : R3 => inner ℝ p.1 x) := by
          have hFun : (fun x : R3 => inner ℝ p.1 x) =
              (fun x : R3 => x 0 * p.1 0 + x 1 * p.1 1 + x 2 * p.1 2) := by
            funext x; rw [PiLp.inner_apply, Fin.sum_univ_three]; rfl
          rw [hFun]
          exact (((hCont_coord 0).mul continuous_const).add
            ((hCont_coord 1).mul continuous_const)).add ((hCont_coord 2).mul continuous_const)
        exact (isClosed_le hCont_in continuous_const).inter ih

    have hIntUnionEmpty : ∀ {S₁ S₂ : Set R3},
        IsClosed S₁ → interior S₁ = ∅ → interior S₂ = ∅ → interior (S₁ ∪ S₂) = ∅ := by
      intro S₁ S₂ hCl₁ hInt₁ hInt₂
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      let V : Set R3 := interior (S₁ ∪ S₂) \ S₁
      have hOpenV : IsOpen V := isOpen_interior.sdiff hCl₁
      by_cases hxS₁ : x ∈ S₁
      · by_cases hVne : V.Nonempty
        · obtain ⟨y, hy_int, hy_not1⟩ := hVne
          have hy_in2 : y ∈ interior S₂ :=
            mem_interior.mpr ⟨V, fun z ⟨hz_int, hz_n1⟩ =>
              (interior_subset hz_int).resolve_left hz_n1, hOpenV, ⟨hy_int, hy_not1⟩⟩
          rw [hInt₂] at hy_in2; exact hy_in2
        · rw [Set.not_nonempty_iff_eq_empty] at hVne
          have hSub : interior (S₁ ∪ S₂) ⊆ S₁ := fun z hz => by
            by_contra hzn; exact Set.eq_empty_iff_forall_notMem.mp hVne z ⟨hz, hzn⟩
          have hx1 : x ∈ interior S₁ := mem_interior.mpr ⟨interior (S₁ ∪ S₂), hSub, isOpen_interior, hx⟩
          rw [hInt₁] at hx1; exact hx1
      · have hx_in2 : x ∈ interior S₂ :=
          mem_interior.mpr ⟨V, fun z ⟨hz_int, hz_n1⟩ =>
            (interior_subset hz_int).resolve_left hz_n1, hOpenV, ⟨hx, hxS₁⟩⟩
        rw [hInt₂] at hx_in2; exact hx_in2

    have hBoxSubClosureOpen : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
        closedBox3 a b ⊆ closure (openBox3 a b) := by
      intro a b hab x hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      let c : R3 := (1 / 2 : ℝ) • (a + b)
      let D : ℝ := 2 * (‖x - c‖ + 1)
      have hD_pos : 0 < D := by dsimp [D]; linarith [norm_nonneg (x - c)]
      let t : ℝ := min (1 / 2) (ε / D)
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hD_pos)
      have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_le_div : t ≤ ε / D := min_le_right _ _
      let y : R3 := (1 - t) • x + t • c
      refine ⟨y, ?_, ?_⟩
      · intro i
        have hxi := hx i
        have hci := hab i
        change a i < (1 - t) * x i + t * ((1 / 2 : ℝ) * (a i + b i)) ∧
          (1 - t) * x i + t * ((1 / 2 : ℝ) * (a i + b i)) < b i
        exact ⟨by nlinarith, by nlinarith⟩
      · have hsub : x - y = t • (x - c) := by
          ext i; change x i - ((1 - t) * x i + t * c i) = t * (x i - c i); ring
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hmul : t * D ≤ ε := (le_div_iff₀ hD_pos).mp ht_le_div
        dsimp [D] at hmul
        nlinarith [norm_nonneg (x - c)]

    have hCellUnionClosed : ∀ {α : Type} (L : List α) (f_cell : α → PolyCell3),
        IsClosed {x : R3 | ∃ a ∈ L, x ∈ polyCellSet (f_cell a)} := by
      intro α L f_cell
      induction L with
      | nil =>
        have hEq : {x : R3 | ∃ a ∈ ([] : List α), x ∈ polyCellSet (f_cell a)} = ∅ := by
          ext x; simp
        rw [hEq]; exact isClosed_empty
      | cons a as ih =>
        have hEq : {x : R3 | ∃ b ∈ a :: as, x ∈ polyCellSet (f_cell b)} =
            polyCellSet (f_cell a) ∪ {x : R3 | ∃ b ∈ as, x ∈ polyCellSet (f_cell b)} := by
          ext x; simp [List.mem_cons, or_and_right, exists_or]
        rw [hEq]
        exact (hClosedCell (f_cell a)).union ih

    have hCellUnionIntEmpty : ∀ {α : Type} (L : List α) (f_cell : α → PolyCell3),
        (∀ a ∈ L, interior (polyCellSet (f_cell a)) = ∅) →
        interior {x : R3 | ∃ a ∈ L, x ∈ polyCellSet (f_cell a)} = ∅ := by
      intro α L f_cell hEmpty
      induction L with
      | nil =>
        have hEq : {x : R3 | ∃ a ∈ ([] : List α), x ∈ polyCellSet (f_cell a)} = ∅ := by
          ext x; simp
        rw [hEq]; exact interior_empty
      | cons a as ih =>
        have hEq : {x : R3 | ∃ b ∈ a :: as, x ∈ polyCellSet (f_cell b)} =
            polyCellSet (f_cell a) ∪ {x : R3 | ∃ b ∈ as, x ∈ polyCellSet (f_cell b)} := by
          ext x; simp [List.mem_cons, or_and_right, exists_or]
        rw [hEq]
        exact hIntUnionEmpty (hClosedCell (f_cell a)) (hEmpty a List.mem_cons_self)
          (ih (fun b hb => hEmpty b (List.mem_cons_of_mem a hb)))

    let pullDiag (c₁ c₂ s₁ s₂ : ℝ) (p : R3 × ℝ) : R3 × ℝ :=
      (BraidClosure.mkR3 (p.1 0) (s₁ * p.1 1) (s₂ * p.1 2), p.2 - p.1 1 * c₁ - p.1 2 * c₂)
    have hPullDiag_iff : ∀ (c₁ c₂ s₁ s₂ : ℝ) (p : R3 × ℝ) (x : R3),
        inner ℝ (pullDiag c₁ c₂ s₁ s₂ p).1 x ≤ (pullDiag c₁ c₂ s₁ s₂ p).2 ↔
          inner ℝ p.1 (diagAffFwd c₁ c₂ s₁ s₂ x) ≤ p.2 := by
      intro c₁ c₂ s₁ s₂ p x
      dsimp only [pullDiag]
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      change x 0 * p.1 0 + x 1 * (s₁ * p.1 1) + x 2 * (s₂ * p.1 2) ≤ p.2 - p.1 1 * c₁ - p.1 2 * c₂ ↔
        (x 0 + 0) * p.1 0 + (s₁ * x 1 + c₁) * p.1 1 + (s₂ * x 2 + c₂) * p.1 2 ≤ p.2
      constructor <;> intro h <;> linarith

    have hBoxDiagPullPA : ∀ (a_lo b_hi : R3) (c₁ c₂ s₁ s₂ : ℝ) (Y : Set R3) (F : R3 → R3),
        (∀ i : Fin 3, a_lo i < b_hi i) →
        0 < s₁ → 0 < s₂ →
        (diagAffFwd c₁ c₂ s₁ s₂) '' closedBox3 a_lo b_hi ⊆ Y →
        IsPiecewiseAffineMapOn Y F →
        IsPiecewiseAffineMapOn (closedBox3 a_lo b_hi) (F ∘ diagAffFwd c₁ c₂ s₁ s₂) := by
      intro a_lo b_hi c₁ c₂ s₁ s₂ Y F hab hs₁ hs₂ hSubY ⟨hContF, cells_Y, hPartY, hAffY⟩
      let A := diagAffFwd c₁ c₂ s₁ s₂
      let A_inv := diagAffInv c₁ c₂ s₁ s₂
      let H_box : PolyCell3 → PolyCell3 := fun H =>
        boxPolyCell a_lo b_hi ++ H.map (pullDiag c₁ c₂ s₁ s₂)
      have hHbox_set : ∀ H : PolyCell3,
          polyCellSet (H_box H) = closedBox3 a_lo b_hi ∩ A ⁻¹' polyCellSet H := by
        intro H
        ext x
        simp only [H_box, polyCellSet, List.mem_append, List.mem_map, Set.mem_inter_iff,
          Set.mem_preimage, Set.mem_ofPred_eq]
        constructor
        · intro hAll
          refine ⟨?_, ?_⟩
          · rw [← hBoxCellSet a_lo b_hi]
            exact fun p hp => hAll p (Or.inl hp)
          · intro p hp
            exact (hPullDiag_iff c₁ c₂ s₁ s₂ p x).mp (hAll _ (Or.inr ⟨p, hp, rfl⟩))
        · rintro ⟨hxB, hxH⟩ p hp
          rcases hp with hp1 | ⟨q, hq, rfl⟩
          · rw [← hBoxCellSet a_lo b_hi] at hxB
            exact hxB p hp1
          · exact (hPullDiag_iff c₁ c₂ s₁ s₂ q x).mpr (hxH q hq)
      have hIntPush : ∀ H : PolyCell3, ∀ x ∈ interior (polyCellSet (H_box H)),
          A x ∈ interior (polyCellSet H) := by
        intro H x hx
        let V : Set R3 := A_inv ⁻¹' interior (polyCellSet (H_box H))
        have hOpenV : IsOpen V := isOpen_interior.preimage A_inv.continuous_of_finiteDimensional
        have hxV : A x ∈ V := by
          change A_inv (A x) ∈ interior (polyCellSet (H_box H))
          rwa [hDiag_left c₁ c₂ s₁ s₂ hs₁ hs₂ x]
        refine mem_interior.mpr ⟨V, ?_, hOpenV, hxV⟩
        intro y hy
        have hy_in : A_inv y ∈ closedBox3 a_lo b_hi ∩ A ⁻¹' polyCellSet H := by
          rw [← hHbox_set H]
          exact interior_subset hy
        have hy_mem : A (A_inv y) ∈ polyCellSet H := hy_in.2
        rwa [hDiag_right c₁ c₂ s₁ s₂ hs₁ hs₂ y] at hy_mem
      let isGood : Fin cells_Y.length → Bool := fun k =>
        @decide ((interior (polyCellSet (H_box (cells_Y[k.val]'k.isLt)))).Nonempty)
          (Classical.propDecidable _)
      let good_idx : List (Fin cells_Y.length) := (List.finRange cells_Y.length).filter (fun k => isGood k)
      let bad_idx : List (Fin cells_Y.length) := (List.finRange cells_Y.length).filter (fun k => !isGood k)
      have hNodup_good : good_idx.Nodup := (List.nodup_finRange _).filter _
      let cells_B : List PolyCell3 := good_idx.map (fun k => H_box (cells_Y[k.val]'k.isLt))
      have hCont_FA : ContinuousOn (F ∘ A) (closedBox3 a_lo b_hi) :=
        hContF.comp A.continuous_of_finiteDimensional.continuousOn (fun x hx => hSubY ⟨x, hx, rfl⟩)
      refine ⟨hCont_FA, cells_B, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro Q hQ
        rcases List.mem_map.mp hQ with ⟨k, hk, rfl⟩
        have hk_good : isGood k = true := (List.mem_filter.mp hk).2
        simpa only [isGood, decide_eq_true_eq] using hk_good
      · intro i j hij
        have hiG : i.val < good_idx.length := by simpa [cells_B] using i.isLt
        have hjG : j.val < good_idx.length := by simpa [cells_B] using j.isLt
        let k₁ := good_idx[i.val]'hiG
        let k₂ := good_idx[j.val]'hjG
        have hkne : k₁ ≠ k₂ := fun hEq =>
          hij (Fin.ext ((List.Nodup.getElem_inj_iff hNodup_good).mp hEq))
        have hDisjY := hPartY.2.1 k₁ k₂ hkne
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        have hx₁' : x ∈ interior (polyCellSet (H_box (cells_Y[k₁.val]'k₁.isLt))) := by
          simpa [cells_B, k₁] using hx₁
        have hx₂' : x ∈ interior (polyCellSet (H_box (cells_Y[k₂.val]'k₂.isLt))) := by
          simpa [cells_B, k₂] using hx₂
        exact Set.disjoint_left.mp hDisjY (hIntPush _ x hx₁') (hIntPush _ x hx₂')
      · apply Set.Subset.antisymm
        · let f_k : Fin cells_Y.length → PolyCell3 := fun k => H_box (cells_Y[k.val]'k.isLt)
          let W_good : Set R3 := {x : R3 | ∃ k ∈ good_idx, x ∈ polyCellSet (f_k k)}
          let W_bad : Set R3 := {x : R3 | ∃ k ∈ bad_idx, x ∈ polyCellSet (f_k k)}
          have hWgood_eq : W_good = {x : R3 | ∃ Q ∈ cells_B, x ∈ polyCellSet Q} := by
            ext x; simp [W_good, cells_B, f_k]
          rw [← hWgood_eq]
          have hCl_good : IsClosed W_good := hCellUnionClosed good_idx f_k
          have hInt_bad : interior W_bad = ∅ := by
            refine hCellUnionIntEmpty bad_idx f_k (fun k hk => ?_)
            have hk_bad : (!isGood k) = true := (List.mem_filter.mp hk).2
            have hk_false : isGood k = false := by simpa using hk_bad
            have hnot_ne : ¬ (interior (polyCellSet (f_k k))).Nonempty := by
              simpa [isGood, f_k] using hk_false
            exact Set.not_nonempty_iff_eq_empty.mp hnot_ne
          have hB_cover : closedBox3 a_lo b_hi ⊆ W_good ∪ W_bad := by
            intro x hxB
            have hAx : A x ∈ Y := hSubY ⟨x, hxB, rfl⟩
            rw [hPartY.2.2] at hAx
            rcases hAx with ⟨H, hH, hxH⟩
            obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hH
            let kf : Fin cells_Y.length := k
            have hx_fk : x ∈ polyCellSet (f_k kf) := by
              change x ∈ polyCellSet (H_box (cells_Y[kf.val]'kf.isLt))
              rw [hHbox_set]; exact ⟨hxB, hxH⟩
            cases hgk : isGood kf
            · right; exact ⟨kf, List.mem_filter.mpr ⟨List.mem_finRange kf, by simp [hgk]⟩, hx_fk⟩
            · left; exact ⟨kf, List.mem_filter.mpr ⟨List.mem_finRange kf, hgk⟩, hx_fk⟩
          have hOpen_in_good : openBox3 a_lo b_hi ⊆ W_good := by
            intro u hu
            by_contra hu_not
            let V_u : Set R3 := openBox3 a_lo b_hi \ W_good
            have hOpen_Vu : IsOpen V_u := (hOpenBox a_lo b_hi).sdiff hCl_good
            have hSub_bad : V_u ⊆ W_bad := by
              intro z ⟨hz_open, hz_not_g⟩
              have hzB : z ∈ closedBox3 a_lo b_hi :=
                fun i => ⟨le_of_lt (hz_open i).1, le_of_lt (hz_open i).2⟩
              exact (hB_cover hzB).resolve_left hz_not_g
            have hu_int : u ∈ interior W_bad := mem_interior.mpr ⟨V_u, hSub_bad, hOpen_Vu, ⟨hu, hu_not⟩⟩
            rw [hInt_bad] at hu_int
            exact hu_int
          exact Set.Subset.trans (hBoxSubClosureOpen a_lo b_hi hab)
            (closure_minimal hOpen_in_good hCl_good)
        · rintro x ⟨Q, hQ, hxQ⟩
          rcases List.mem_map.mp hQ with ⟨k, _, rfl⟩
          rw [hHbox_set] at hxQ
          exact hxQ.1
      · intro Q hQ
        rcases List.mem_map.mp hQ with ⟨k, _, rfl⟩
        obtain ⟨M_Y, hMY⟩ := hAffY (cells_Y[k.val]'k.isLt) (List.getElem_mem _)
        refine ⟨M_Y.comp A, ?_⟩
        intro x hxQ
        rw [hHbox_set] at hxQ
        exact hMY hxQ.2

    have hPA_N : ∀ N : ℕ, 1 ≤ N →
        IsPiecewiseAffineMapOn
          {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)}
          (h ∘ Ψ_rad) := by
      intro N hN
      let kRange : List ℤ := (List.range (2 * N)).map (fun j : ℕ => (j : ℤ) - (N : ℤ))
      have hkRange_iff : ∀ k : ℤ, k ∈ kRange ↔ -(N : ℤ) ≤ k ∧ k ≤ (N : ℤ) - 1 := by
        intro k
        rw [List.mem_map]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hj_lt : j < 2 * N := List.mem_range.mp hj
          omega
        · rintro ⟨hlo, hhi⟩
          exact ⟨(k + (N : ℤ)).toNat, List.mem_range.mpr (by omega), by omega⟩
      let L_idx : List (Bool × ℤ × ℤ) :=
        (([false, true] : List Bool).flatMap (fun sg =>
          kRange.flatMap (fun k₁ => kRange.map (fun k₂ => (sg, k₁, k₂))))).dedup
      let lo : Bool × ℤ × ℤ → R3 := fun idx =>
        BraidClosure.mkR3 (if idx.1 then 1 - η else -1) (idx.2.1 : ℝ) (idx.2.2 : ℝ)
      let hi : Bool × ℤ × ℤ → R3 := fun idx =>
        BraidClosure.mkR3 (if idx.1 then 1 else -(1 - η)) ((idx.2.1 : ℝ) + 1) ((idx.2.2 : ℝ) + 1)
      have hLt_idx : ∀ idx : Bool × ℤ × ℤ, ∀ i : Fin 3, lo idx i < hi idx i := by
        rintro ⟨sg, k₁, k₂⟩ i
        cases sg <;> fin_cases i <;> simp [lo, hi, BraidClosure.mkR3] <;> linarith [hη.1, hη.2]
      have hDisj_idx : ∀ a ∈ L_idx, ∀ b ∈ L_idx, a ≠ b →
          Disjoint (openBox3 (lo a) (hi a)) (openBox3 (lo b) (hi b)) := by
        rintro ⟨sg₁, k₁, k₂⟩ _ ⟨sg₂, m₁, m₂⟩ _ hne
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        apply hne
        have hsg : sg₁ = sg₂ := by
          have h1 := hx₁ 0; have h2 := hx₂ 0
          cases sg₁ <;> cases sg₂
          · rfl
          · simp [lo, hi, BraidClosure.mkR3] at h1 h2; linarith [hη.2]
          · simp [lo, hi, BraidClosure.mkR3] at h1 h2; linarith [hη.2]
          · rfl
        have hk1_eq : k₁ = m₁ := by
          have h1 := hx₁ 1; have h2 := hx₂ 1
          simp only [lo, hi, BraidClosure.mkR3] at h1 h2
          change (k₁ : ℝ) < x 1 ∧ x 1 < (k₁ : ℝ) + 1 at h1
          change (m₁ : ℝ) < x 1 ∧ x 1 < (m₁ : ℝ) + 1 at h2
          have hlt1 : k₁ < m₁ + 1 := by exact_mod_cast (by linarith : (k₁ : ℝ) < (m₁ : ℝ) + 1)
          have hlt2 : m₁ < k₁ + 1 := by exact_mod_cast (by linarith : (m₁ : ℝ) < (k₁ : ℝ) + 1)
          omega
        have hk2_eq : k₂ = m₂ := by
          have h1 := hx₁ 2; have h2 := hx₂ 2
          simp only [lo, hi, BraidClosure.mkR3] at h1 h2
          change (k₂ : ℝ) < x 2 ∧ x 2 < (k₂ : ℝ) + 1 at h1
          change (m₂ : ℝ) < x 2 ∧ x 2 < (m₂ : ℝ) + 1 at h2
          have hlt1 : k₂ < m₂ + 1 := by exact_mod_cast (by linarith : (k₂ : ℝ) < (m₂ : ℝ) + 1)
          have hlt2 : m₂ < k₂ + 1 := by exact_mod_cast (by linarith : (m₂ : ℝ) < (k₂ : ℝ) + 1)
          omega
        rw [hsg, hk1_eq, hk2_eq]
      have hPA_box : ∀ idx ∈ L_idx, IsPiecewiseAffineMapOn (closedBox3 (lo idx) (hi idx)) (h ∘ Ψ_rad) := by
        rintro ⟨sg, k₁, k₂⟩ _
        obtain ⟨c₁, s₁, hs₁, hAff₁⟩ := hTau_unit_aff k₁
        obtain ⟨c₂, s₂, hs₂, hAff₂⟩ := hTau_unit_aff k₂
        let A := diagAffFwd c₁ c₂ s₁ s₂
        have hEqA : Set.EqOn Ψ_rad A (closedBox3 (lo (sg, k₁, k₂)) (hi (sg, k₁, k₂))) := by
          intro x hx
          have hx1 : x 1 ∈ Set.Icc (k₁ : ℝ) ((k₁ : ℝ) + 1) := hx 1
          have hx2 : x 2 ∈ Set.Icc (k₂ : ℝ) ((k₂ : ℝ) + 1) := hx 2
          ext i; fin_cases i
          · change x 0 = x 0 + 0; ring
          · change tau (x 1) = s₁ * x 1 + c₁; rw [hAff₁ (x 1) hx1]; ring
          · change tau (x 2) = s₂ * x 2 + c₂; rw [hAff₂ (x 2) hx2]; ring
        have hSub_col : A '' closedBox3 (lo (sg, k₁, k₂)) (hi (sg, k₁, k₂)) ⊆ oneHandleEndCollar η 2 := by
          rintro w ⟨x, hx, rfl⟩
          rw [← hEqA hx]
          have h0 := hx 0
          have h0_col : 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 := by
            cases sg <;> simp [lo, hi, BraidClosure.mkR3] at h0
            · exact ⟨le_trans (by linarith) (neg_le_abs (x 0)), abs_le.mpr ⟨h0.1, by linarith [hη.2]⟩⟩
            · exact ⟨le_trans (by linarith [h0.1]) (le_abs_self (x 0)), abs_le.mpr ⟨by linarith [hη.2], h0.2⟩⟩
          exact ⟨h0_col.1, h0_col.2, le_of_lt (hTau_lt2 (x 1)), le_of_lt (hTau_lt2 (x 2))⟩
        have hPA_hA : IsPiecewiseAffineMapOn (closedBox3 (lo (sg, k₁, k₂)) (hi (sg, k₁, k₂))) (h ∘ A) :=
          hBoxDiagPullPA _ _ c₁ c₂ s₁ s₂ (oneHandleEndCollar η 2) h
            (hLt_idx (sg, k₁, k₂)) hs₁ hs₂ hSub_col hPA_collar
        exact hPA_congr (fun x hx => by simp [Function.comp, hEqA hx]) hPA_hA
      have hPA_union := hBoxListPA L_idx lo hi (h ∘ Ψ_rad) (List.nodup_dedup _)
        (fun a _ => hLt_idx a) hDisj_idx hPA_box
      have hSetEq : {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} =
          {x : R3 | ∃ idx ∈ L_idx, x ∈ closedBox3 (lo idx) (hi idx)} := by
        ext x
        constructor
        · rintro ⟨h0_lo, h0_hi, h1_abs, h2_abs⟩
          have hClamp : ∀ t : ℝ, |t| ≤ (N : ℝ) →
              ∃ k ∈ kRange, (k : ℝ) ≤ t ∧ t ≤ (k : ℝ) + 1 := by
            intro t ht
            rcases abs_le.mp ht with ⟨ht_lo, ht_hi⟩
            let k : ℤ := min (Int.floor t) ((N : ℤ) - 1)
            have hfl_ge : -(N : ℤ) ≤ Int.floor t :=
              Int.le_floor.mpr (by push_cast; exact ht_lo)
            have hk_mem : k ∈ kRange := (hkRange_iff k).mpr ⟨le_min hfl_ge (by omega), min_le_right _ _⟩
            have hk_le_fl : k ≤ Int.floor t := min_le_left _ _
            have hk_le_t : (k : ℝ) ≤ t :=
              le_trans (by exact_mod_cast hk_le_fl) (Int.floor_le t)
            have ht_le_k1 : t ≤ (k : ℝ) + 1 := by
              rcases le_total (Int.floor t) ((N : ℤ) - 1) with hle | hge
              · have hk_eq : k = Int.floor t := min_eq_left hle
                rw [hk_eq]
                exact le_of_lt (Int.lt_floor_add_one t)
              · have hk_eq : k = (N : ℤ) - 1 := min_eq_right hge
                rw [hk_eq]; push_cast; linarith
            exact ⟨k, hk_mem, hk_le_t, ht_le_k1⟩
          obtain ⟨k₁, hk₁_mem, hx1_lo, hx1_hi⟩ := hClamp (x 1) h1_abs
          obtain ⟨k₂, hk₂_mem, hx2_lo, hx2_hi⟩ := hClamp (x 2) h2_abs
          rcases abs_le.mp h0_hi with ⟨hx0_lo, hx0_hi⟩
          rcases le_abs.mp h0_lo with hx0_pos | hx0_neg
          · refine ⟨(true, k₁, k₂), ?_, ?_⟩
            · rw [List.mem_dedup]
              simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
              exact ⟨true, Or.inr rfl, k₁, hk₁_mem, k₂, hk₂_mem, rfl⟩
            · intro i; fin_cases i <;> simp [lo, hi, BraidClosure.mkR3]
              · exact ⟨by linarith, hx0_hi⟩
              · exact ⟨hx1_lo, hx1_hi⟩
              · exact ⟨hx2_lo, hx2_hi⟩
          · refine ⟨(false, k₁, k₂), ?_, ?_⟩
            · rw [List.mem_dedup]
              simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
              exact ⟨false, Or.inl rfl, k₁, hk₁_mem, k₂, hk₂_mem, rfl⟩
            · intro i; fin_cases i <;> simp [lo, hi, BraidClosure.mkR3]
              · exact ⟨hx0_lo, by linarith⟩
              · exact ⟨hx1_lo, hx1_hi⟩
              · exact ⟨hx2_lo, hx2_hi⟩
        · rintro ⟨⟨sg, k₁, k₂⟩, hmem, hx⟩
          rw [List.mem_dedup] at hmem
          simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
            Prod.mk.injEq] at hmem
          rcases hmem with ⟨sg', _, k₁', hk₁_mem, k₂', hk₂_mem, rfl, rfl, rfl⟩
          obtain ⟨hk₁_lo, hk₁_hi⟩ := (hkRange_iff k₁').mp hk₁_mem
          obtain ⟨hk₂_lo, hk₂_hi⟩ := (hkRange_iff k₂').mp hk₂_mem
          have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
          simp only [lo, hi, BraidClosure.mkR3] at h1 h2
          change (k₁' : ℝ) ≤ x 1 ∧ x 1 ≤ (k₁' : ℝ) + 1 at h1
          change (k₂' : ℝ) ≤ x 2 ∧ x 2 ≤ (k₂' : ℝ) + 1 at h2
          have hk1_lo_r : -(N : ℝ) ≤ (k₁' : ℝ) := by exact_mod_cast hk₁_lo
          have hk1_hi_r : (k₁' : ℝ) + 1 ≤ (N : ℝ) := by
            have : k₁' + 1 ≤ (N : ℤ) := by omega
            exact_mod_cast this
          have hk2_lo_r : -(N : ℝ) ≤ (k₂' : ℝ) := by exact_mod_cast hk₂_lo
          have hk2_hi_r : (k₂' : ℝ) + 1 ≤ (N : ℝ) := by
            have : k₂' + 1 ≤ (N : ℤ) := by omega
            exact_mod_cast this
          have h0_col : 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 := by
            cases sg' <;> simp [lo, hi, BraidClosure.mkR3] at h0
            · exact ⟨le_trans (by linarith) (neg_le_abs (x 0)), abs_le.mpr ⟨h0.1, by linarith [hη.2]⟩⟩
            · exact ⟨le_trans (by linarith [h0.1]) (le_abs_self (x 0)), abs_le.mpr ⟨by linarith [hη.2], h0.2⟩⟩
          exact ⟨h0_col.1, h0_col.2,
            abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩,
            abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
      rwa [hSetEq]

    exact ⟨Ψ_rad, Ψ_rad_inv, hCont_Ψ, hContOn_Ψinv, hRange_Ψ, hCoord_Ψ,
      hLeft_Ψ, hRight_Ψ, hId_Ψ, hPA_N⟩

  obtain ⟨Ψ_rad, Ψ_rad_inv, hCont_Ψ, hContOn_Ψinv, hRange_Ψ, hCoord_Ψ,
      hLeft_Ψ, hRight_Ψ, hId_Ψ, hPA_N⟩ := hStepA

  refine ⟨Ψ_rad, Ψ_rad_inv, hCont_Ψ, hContOn_Ψinv, hRange_Ψ, hCoord_Ψ,
      hLeft_Ψ, hRight_Ψ, hId_Ψ, hPA_N, ?_⟩

  intro F₁ F₁_inv C_bd hC_bd hCont_F₁ hCont_F₁_inv hMaps_F₁ hMaps_F₁_inv
    hLeft_F₁ hRight_F₁ hEnd_F₁ hPA_F₁ hDrift_F₁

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

  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  let c₂ : ℝ := 1 - η / 2
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith [hη.2]
  have hc₁_lt_c₂ : c₁ < c₂ := by dsimp [c₁, c₂]; linarith [hη.1]
  have hc₂_lt1 : c₂ < 1 := by dsimp [c₂]; linarith [hη.1]
  have hc₂_pos : 0 < c₂ := lt_trans hc₁_pos hc₁_lt_c₂

  let a : ℝ := (Nat.ceil C_bd : ℝ) + 2
  let b : ℝ := a + 1
  have ha_ge_Cbd : C_bd + 2 ≤ a := by
    dsimp [a]; linarith [Nat.le_ceil C_bd]
  have ha_ge2 : 2 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have hb_gt1 : 1 < b := by dsimp [b]; linarith

  
  let W_tube : Set R3 := {w : R3 | |w 1| < 2 ∧ |w 2| < 2}
  let g₁ : R3 → R3 := fun x => F₁_inv (h (Ψ_rad x))
  let g₁_inv : R3 → R3 := fun z => Ψ_rad_inv (h_inv (F₁ z))

  have hCont_g₁ : ContinuousOn g₁ (oneHandleSlab 1) :=
    hCont_F₁_inv.comp (hCont_h.comp hCont_Ψ).continuousOn (Set.mapsTo_image (h ∘ Ψ_rad) _)
  have hMaps_g₁ : Set.MapsTo g₁ (oneHandleSlab 1) (oneHandleSlab 1) :=
    fun x hx => hMaps_F₁_inv ⟨x, hx, rfl⟩
  have hSlab_F₁_pre : ∀ z ∈ oneHandleSlab 1,
      h_inv (F₁ z) ∈ W_tube ∧ g₁_inv z ∈ oneHandleSlab 1 ∧ h (Ψ_rad (g₁_inv z)) = F₁ z := by
    intro z hz
    rcases hMaps_F₁ hz with ⟨u, hu, hEq⟩
    have hEq' : h (Ψ_rad u) = F₁ z := hEq
    have hinv_eq : h_inv (F₁ z) = Ψ_rad u := by
      rw [← hEq', hLeft_h (Ψ_rad u)]
    have hg_eq : g₁_inv z = u := by
      dsimp only [g₁_inv]
      rw [hinv_eq, hLeft_Ψ u]
    exact ⟨by rw [hinv_eq]; exact ⟨(hCoord_Ψ u).1, (hCoord_Ψ u).2.1⟩,
      by rwa [hg_eq],
      by rw [hg_eq]; exact hEq'⟩
  have hCont_g₁_inv : ContinuousOn g₁_inv (oneHandleSlab 1) :=
    hContOn_Ψinv.comp (hCont_hinv.comp_continuousOn hCont_F₁)
      (fun z hz => (hSlab_F₁_pre z hz).1)
  have hMaps_g₁_inv : Set.MapsTo g₁_inv (oneHandleSlab 1) (oneHandleSlab 1) :=
    fun z hz => (hSlab_F₁_pre z hz).2.1
  have hRight_g₁ : ∀ z ∈ oneHandleSlab 1, g₁ (g₁_inv z) = z := by
    intro z hz
    dsimp only [g₁]
    rw [(hSlab_F₁_pre z hz).2.2, hLeft_F₁ z hz]
  have hLeft_g₁ : ∀ x ∈ oneHandleSlab 1, g₁_inv (g₁ x) = x := by
    intro x hx
    have hF : F₁ (g₁ x) = h (Ψ_rad x) := hRight_F₁ (h (Ψ_rad x)) ⟨x, hx, rfl⟩
    dsimp only [g₁_inv]
    rw [hF, hLeft_h, hLeft_Ψ]
  have hEnd_g₁ : ∀ x ∈ oneHandleSlab 1, c₁ ≤ |x 0| → g₁ x = x := by
    intro x hx hc
    dsimp only [g₁]
    rw [← hEnd_F₁ x hx hc, hLeft_F₁ x hx]
  have hEnd_g₁_inv : ∀ z ∈ oneHandleSlab 1, c₁ ≤ |z 0| → g₁_inv z = z := by
    intro z hz hc
    calc g₁_inv z = g₁_inv (g₁ z) := by rw [hEnd_g₁ z hz hc]
      _ = z := hLeft_g₁ z hz
  have hPres_g₁ : ∀ x ∈ oneHandleSlab 1, |x 0| < c₁ → |(g₁ x) 0| < c₁ := by
    intro x hx hlt
    by_contra hge
    have hg_eq : g₁_inv (g₁ x) = g₁ x := hEnd_g₁_inv (g₁ x) (hMaps_g₁ hx) (not_lt.mp hge)
    rw [hLeft_g₁ x hx] at hg_eq
    rw [hg_eq] at hlt
    exact hge hlt
  have hPres_g₁_inv : ∀ z ∈ oneHandleSlab 1, |z 0| < c₁ → |(g₁_inv z) 0| < c₁ := by
    intro z hz hlt
    by_contra hge
    have hg_eq : g₁ (g₁_inv z) = g₁_inv z := hEnd_g₁ (g₁_inv z) (hMaps_g₁_inv hz) (not_lt.mp hge)
    rw [hRight_g₁ z hz] at hg_eq
    rw [hg_eq] at hlt
    exact hge hlt
  have hDrift_g₁_inv : ∀ z ∈ oneHandleSlab 1, ∀ i : Fin 3, |(g₁_inv z) i - z i| ≤ C_bd := by
    intro z hz i
    have hx := hMaps_g₁_inv hz
    have h1 := hDrift_F₁ (g₁_inv z) hx i
    change |g₁ (g₁_inv z) i - (g₁_inv z) i| ≤ C_bd at h1
    rw [hRight_g₁ z hz, abs_sub_comm] at h1
    exact h1

  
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
      · rw [hPl3Pos_seg1 α β γ t hα hαγ (le_of_lt ht0) htα]
        positivity
      · rcases le_or_gt t γ with htγ | htγ
        · rw [hPl3Pos_seg2 α β γ t hα hαγ (le_of_lt htα) htγ]
          have hd : 0 ≤ (γ - β) / (γ - α) := div_nonneg (by linarith) (by linarith)
          exact add_nonneg (le_of_lt hβ) (mul_nonneg hd (by linarith))
        · rw [hPl3Pos_seg3 α β γ t hα hαγ (le_of_lt htγ)]
          linarith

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
        have hvβ : β ≤ v := by
          dsimp [v]; linarith [mul_nonneg hd (show 0 ≤ t - α by linarith)]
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

  have hPl3_odd : ∀ α β γ t : ℝ, pl3 α β γ (-t) = - pl3 α β γ t := by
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
      rw [show pl3 α β γ t = - pl3 α β γ (-t) by linarith [hPl3_odd α β γ t],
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
      have h1 : pl3 α β γ t = - pl3 α β γ (-t) := by linarith [hPl3_odd α β γ t]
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
    · calc pl3 α α γ t = - pl3 α α γ (-t) := by linarith [hPl3_odd α α γ t]
        _ = - (-t) := by rw [hPl3_nonneg_eq α α γ (-t) hα hαγ (by linarith), hPosId (-t) (by linarith)]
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
        have hm : 0 ≤ ((γ - β) / (γ - α)) * (|t| - α) := mul_nonneg hd (by linarith)
        linarith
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

  
  let r_xy : R3 → ℝ := fun x => max (|x 1|) (|x 2|)
  have hCont_rxy : Continuous r_xy := (hCont_coord 1).abs.max (hCont_coord 2).abs
  have hrxy_nonneg : ∀ x : R3, 0 ≤ r_xy x :=
    fun x => le_trans (abs_nonneg _) (le_max_left _ _)

  let w_of : ℝ → ℝ := fun r => c₁ / (1 + max 0 (r - a))
  have hw_pos : ∀ r : ℝ, 0 < w_of r := by
    intro r; dsimp [w_of]; exact div_pos hc₁_pos (by linarith [le_max_left (0 : ℝ) (r - a)])
  have hw_le_c₁ : ∀ r : ℝ, w_of r ≤ c₁ := by
    intro r; dsimp [w_of]
    exact div_le_self (le_of_lt hc₁_pos) (by linarith [le_max_left (0 : ℝ) (r - a)])
  have hw_lt_c₂ : ∀ r : ℝ, w_of r < c₂ :=
    fun r => lt_of_le_of_lt (hw_le_c₁ r) hc₁_lt_c₂

  let q_of : ℝ → ℝ := fun r => (b - (1 + max 0 (r - a))⁻¹) / max r a
  let r_of : ℝ → ℝ := fun s => a - 1 + (b - max s a)⁻¹
  let q_inv_of : ℝ → ℝ := fun s => r_of s / max s a

  let σ_pinch : R3 → R3 := fun x =>
    let r := r_xy x
    BraidClosure.mkR3 (pl3 c₁ (w_of r) c₂ (x 0)) (q_of r * x 1) (q_of r * x 2)
  let σ_pinch_inv : R3 → R3 := fun z =>
    let s := r_xy z
    BraidClosure.mkR3 (pl3 (w_of (r_of s)) c₁ c₂ (z 0)) (q_inv_of s * z 1) (q_inv_of s * z 2)

  have hCont_den1 : Continuous (fun r : ℝ => 1 + max 0 (r - a)) :=
    continuous_const.add (continuous_const.max (continuous_id.sub continuous_const))

  have hCont_w : Continuous w_of :=
    continuous_const.div hCont_den1
      (fun r => ne_of_gt (show 0 < 1 + max 0 (r - a) by linarith [le_max_left (0 : ℝ) (r - a)]))

  have hCont_q : Continuous q_of :=
    (continuous_const.sub
      (hCont_den1.inv₀
        (fun r => ne_of_gt (show 0 < 1 + max 0 (r - a) by linarith [le_max_left (0 : ℝ) (r - a)])))).div
      (continuous_id.max continuous_const)
      (fun r => ne_of_gt (lt_of_lt_of_le ha_pos (le_max_right r a)))

  have hCont_σ : Continuous σ_pinch := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    have hCw : Continuous (fun x : R3 => w_of (r_xy x)) := hCont_w.comp hCont_rxy
    have hCq : Continuous (fun x : R3 => q_of (r_xy x)) := hCont_q.comp hCont_rxy
    have hCpos : ∀ sgn : ℝ, Continuous (fun x : R3 => pl3_pos c₁ (w_of (r_xy x)) c₂ (sgn * x 0)) := by
      intro sgn
      let cu : R3 → ℝ := fun x => max (sgn * x 0) 0
      have hCu : Continuous cu := (continuous_const.mul (hCont_coord 0)).max continuous_const
      exact (((hCw.div_const c₁).mul (hCu.min continuous_const)).add
        (((continuous_const.sub hCw).div_const (c₂ - c₁)).mul
          (((hCu.sub continuous_const).max continuous_const).min continuous_const))).add
        ((hCu.sub continuous_const).max continuous_const)
    fin_cases i
    · exact ((hCpos 1).congr (fun x => by simp)).sub ((hCpos (-1)).congr (fun x => by simp))
    · exact hCq.mul (hCont_coord 1)
    · exact hCq.mul (hCont_coord 2)

  let V_rad : Set R3 := {z : R3 | r_xy z < b}
  have hContOn_σinv : ContinuousOn σ_pinch_inv V_rad := by
    let σ_from_r : ℝ × R3 → R3 := fun p =>
      let r := p.1
      let z := p.2
      let q_i := r / max (r_xy z) a
      BraidClosure.mkR3 (pl3 (w_of r) c₁ c₂ (z 0)) (q_i * z 1) (q_i * z 2)
    have hCont_from_r : Continuous σ_from_r := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      have hCw : Continuous (fun p : ℝ × R3 => w_of p.1) := hCont_w.comp continuous_fst
      have hCmax : Continuous (fun p : ℝ × R3 => max (r_xy p.2) a) :=
        (hCont_rxy.comp continuous_snd).max continuous_const
      have hCqi : Continuous (fun p : ℝ × R3 => p.1 / max (r_xy p.2) a) :=
        continuous_fst.div hCmax
          (fun p => ne_of_gt (lt_of_lt_of_le ha_pos (le_max_right (r_xy p.2) a)))
      have hCpos : ∀ sgn : ℝ, Continuous (fun p : ℝ × R3 =>
          pl3_pos (w_of p.1) c₁ c₂ (sgn * p.2 0)) := by
        intro sgn
        let cv : ℝ × R3 → ℝ := fun p => max (sgn * p.2 0) 0
        have hCv : Continuous cv :=
          (continuous_const.mul ((hCont_coord 0).comp continuous_snd)).max continuous_const
        have h1 : Continuous (fun p : ℝ × R3 => (c₁ / w_of p.1) * min (cv p) (w_of p.1)) :=
          (continuous_const.div hCw (fun p => ne_of_gt (hw_pos p.1))).mul (hCv.min hCw)
        have h2 : Continuous (fun p : ℝ × R3 => ((c₂ - c₁) / (c₂ - w_of p.1)) *
            min (max (cv p - w_of p.1) 0) (c₂ - w_of p.1)) :=
          (continuous_const.div (continuous_const.sub hCw)
            (fun p => ne_of_gt (show 0 < c₂ - w_of p.1 by linarith [hw_lt_c₂ p.1]))).mul
            (((hCv.sub hCw).max continuous_const).min (continuous_const.sub hCw))
        exact (h1.add h2).add ((hCv.sub continuous_const).max continuous_const)
      fin_cases i
      · exact ((hCpos 1).congr (fun p => by simp)).sub ((hCpos (-1)).congr (fun p => by simp))
      · exact hCqi.mul ((hCont_coord 1).comp continuous_snd)
      · exact hCqi.mul ((hCont_coord 2).comp continuous_snd)
    have hDen_cont : Continuous (fun z : R3 => b - max (r_xy z) a) :=
      continuous_const.sub (hCont_rxy.max continuous_const)
    have hDen_ne : ∀ z ∈ V_rad, b - max (r_xy z) a ≠ 0 := by
      intro z hz
      have hlt : max (r_xy z) a < b := max_lt hz (by dsimp [b]; linarith)
      linarith
    have hCr : ContinuousOn (fun z : R3 => r_of (r_xy z)) V_rad :=
      continuousOn_const.add (hDen_cont.continuousOn.inv₀ hDen_ne)
    exact (hCont_from_r.comp_continuousOn (hCr.prodMk continuousOn_id)).congr (fun z _ => rfl)

  have hq_pos : ∀ r : ℝ, 0 < q_of r := by
    intro r
    dsimp only [q_of]
    have h1 : 1 ≤ 1 + max 0 (r - a) := by linarith [le_max_left (0 : ℝ) (r - a)]
    have hinv_le : (1 + max 0 (r - a))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    exact div_pos (by dsimp [b]; linarith) (lt_of_lt_of_le ha_pos (le_max_right r a))

  have hqi_pos : ∀ s : ℝ, s < b → 0 < q_inv_of s := by
    intro s hs
    dsimp only [q_inv_of, r_of]
    have hmax_lt : max s a < b := max_lt hs (by dsimp [b]; linarith)
    have hinv_pos : 0 < (b - max s a)⁻¹ := inv_pos.mpr (by linarith)
    exact div_pos (by linarith) (lt_of_lt_of_le ha_pos (le_max_right s a))

  have hσ_id_le_a : ∀ x : R3, r_xy x ≤ a → σ_pinch x = x := by
    intro x hle
    have hw_eq : w_of (r_xy x) = c₁ := by
      dsimp only [w_of]; rw [max_eq_left (by linarith), add_zero, div_one]
    have hq_eq : q_of (r_xy x) = 1 := by
      dsimp only [q_of, b]; rw [max_eq_left (by linarith), add_zero, inv_one, max_eq_right hle]
      ring_nf; exact div_self (ne_of_gt ha_pos)
    ext i; fin_cases i <;> simp [σ_pinch, BraidClosure.mkR3]
    · rw [hw_eq, hPl3_id c₁ c₂ (x 0) hc₁_pos hc₁_lt_c₂]
    · rw [hq_eq, one_mul]
    · rw [hq_eq, one_mul]

  have hσinv_id_le_a : ∀ z : R3, r_xy z ≤ a → σ_pinch_inv z = z := by
    intro z hle
    have hr_eq : r_of (r_xy z) = a := by
      dsimp only [r_of, b]; rw [max_eq_right hle]; ring_nf
    have hw_eq : w_of (r_of (r_xy z)) = c₁ := by
      rw [hr_eq]; dsimp only [w_of]; rw [sub_self, max_self, add_zero, div_one]
    have hqi_eq : q_inv_of (r_xy z) = 1 := by
      dsimp only [q_inv_of]; rw [hr_eq, max_eq_right hle, div_self (ne_of_gt ha_pos)]
    ext i; fin_cases i <;> simp [σ_pinch_inv, BraidClosure.mkR3]
    · rw [hw_eq, hPl3_id c₁ c₂ (z 0) hc₁_pos hc₁_lt_c₂]
    · rw [hqi_eq, one_mul]
    · rw [hqi_eq, one_mul]

  have hσ_rxy_lt_b : ∀ x : R3, r_xy (σ_pinch x) < b := by
    intro x
    let r := r_xy x
    have hscale : r_xy (σ_pinch x) = q_of r * r := by
      dsimp only [σ_pinch, r_xy, BraidClosure.mkR3]
      change max (|q_of r * x 1|) (|q_of r * x 2|) = q_of r * r
      rw [abs_mul, abs_mul, abs_of_pos (hq_pos r), ← mul_max_of_nonneg _ _ (le_of_lt (hq_pos r))]
    rw [hscale]
    rcases le_or_gt r a with hle | hgt
    · have hq1 : q_of r = 1 := by
        dsimp only [q_of, b]; rw [max_eq_left (by linarith), add_zero, inv_one, max_eq_right hle]
        ring_nf; exact div_self (ne_of_gt ha_pos)
      rw [hq1, one_mul]; dsimp [b]; linarith
    · dsimp only [q_of]
      rw [max_eq_right (by linarith : 0 ≤ r - a), max_eq_left (le_of_lt hgt),
          div_mul_cancel₀ _ (by linarith)]
      have hpos_inv : 0 < (1 + (r - a))⁻¹ := inv_pos.mpr (by linarith)
      linarith

  have hσ_left : ∀ x : R3, σ_pinch_inv (σ_pinch x) = x := by
    intro x
    let r := r_xy x
    rcases le_or_gt r a with hle | hgt
    · rw [hσ_id_le_a x hle, hσinv_id_le_a x hle]
    · have hs_eq : r_xy (σ_pinch x) = b - (1 + (r - a))⁻¹ := by
        dsimp only [σ_pinch, r_xy, BraidClosure.mkR3]
        change max (|q_of r * x 1|) (|q_of r * x 2|) = b - (1 + (r - a))⁻¹
        rw [abs_mul, abs_mul, abs_of_pos (hq_pos r), ← mul_max_of_nonneg _ _ (le_of_lt (hq_pos r))]
        change q_of r * r = b - (1 + (r - a))⁻¹
        dsimp only [q_of]
        rw [max_eq_right (by linarith), max_eq_left (le_of_lt hgt), div_mul_cancel₀ _ (by linarith)]
      set s := r_xy (σ_pinch x)
      have hinv_lt1 : (1 + (r - a))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hs_gt_a : a < s := by rw [hs_eq]; dsimp [b]; linarith
      have hr_of_s : r_of s = r := by
        dsimp only [r_of]
        rw [max_eq_left (le_of_lt hs_gt_a), hs_eq, sub_sub_cancel, inv_inv]
        ring
      have hprod_q : q_inv_of s * q_of r = 1 := by
        dsimp only [q_inv_of, q_of]
        rw [hr_of_s, max_eq_left (le_of_lt hs_gt_a), max_eq_right (by linarith : 0 ≤ r - a),
            max_eq_left (le_of_lt hgt), ← hs_eq]
        field_simp [ne_of_gt (by linarith : 0 < s), ne_of_gt (by linarith : 0 < r)]
      ext i; fin_cases i
      · change pl3 (w_of (r_of s)) c₁ c₂ (pl3 c₁ (w_of r) c₂ (x 0)) = x 0
        rw [hr_of_s]
        exact hPl3_inv c₁ (w_of r) c₂ (x 0) hc₁_pos (hw_pos r) hc₁_lt_c₂ (hw_lt_c₂ r)
      · change q_inv_of s * (q_of r * x 1) = x 1
        rw [← mul_assoc, hprod_q, one_mul]
      · change q_inv_of s * (q_of r * x 2) = x 2
        rw [← mul_assoc, hprod_q, one_mul]

  have hσ_right : ∀ z : R3, r_xy z < b → σ_pinch (σ_pinch_inv z) = z := by
    intro z hz
    let s := r_xy z
    rcases le_or_gt s a with hle | hgt
    · rw [hσinv_id_le_a z hle, hσ_id_le_a z hle]
    · set r := r_of s
      have hbs_pos : 0 < b - s := by linarith
      have hbs_lt1 : b - s < 1 := by dsimp [b]; linarith
      have hr_eq : r = a - 1 + (b - s)⁻¹ := by
        dsimp only [r, r_of]; rw [max_eq_left (le_of_lt hgt)]
      have hr_gt_a : a < r := by
        rw [hr_eq]; linarith [one_lt_inv₀ hbs_pos |>.mpr hbs_lt1]
      have hrxy_inv : r_xy (σ_pinch_inv z) = r := by
        dsimp only [σ_pinch_inv, r_xy, BraidClosure.mkR3]
        change max (|q_inv_of s * z 1|) (|q_inv_of s * z 2|) = r
        rw [abs_mul, abs_mul, abs_of_pos (hqi_pos s hz),
            ← mul_max_of_nonneg _ _ (le_of_lt (hqi_pos s hz))]
        change q_inv_of s * s = r
        dsimp only [q_inv_of]
        rw [max_eq_left (le_of_lt hgt), div_mul_cancel₀ _ (by linarith)]
      have hq_r : q_of r = s / r := by
        dsimp only [q_of]
        rw [max_eq_right (by linarith : 0 ≤ r - a), max_eq_left (le_of_lt hr_gt_a)]
        have h1ra : 1 + (r - a) = (b - s)⁻¹ := by rw [hr_eq]; ring
        rw [h1ra, inv_inv, sub_sub_cancel]
      have hprod_q : q_of r * q_inv_of s = 1 := by
        rw [hq_r]; dsimp only [q_inv_of]; rw [max_eq_left (le_of_lt hgt)]
        change (s / r) * (r / s) = 1
        field_simp [ne_of_gt (by linarith : 0 < r), ne_of_gt (by linarith : 0 < s)]
      ext i; fin_cases i
      · change pl3 c₁ (w_of (r_xy (σ_pinch_inv z))) c₂ (pl3 (w_of r) c₁ c₂ (z 0)) = z 0
        rw [hrxy_inv]
        exact hPl3_inv (w_of r) c₁ c₂ (z 0) (hw_pos r) hc₁_pos (hw_lt_c₂ r) hc₁_lt_c₂
      · change q_of (r_xy (σ_pinch_inv z)) * (q_inv_of s * z 1) = z 1
        rw [hrxy_inv, ← mul_assoc, hprod_q, one_mul]
      · change q_of (r_xy (σ_pinch_inv z)) * (q_inv_of s * z 2) = z 2
        rw [hrxy_inv, ← mul_assoc, hprod_q, one_mul]

  have hw_r_of : ∀ s : ℝ, s < b → w_of (r_of s) = c₁ * min 1 (b - s) := by
    intro s hs
    rcases le_or_gt s a with hle | hgt
    · have hr_eq : r_of s = a := by dsimp [r_of, b]; rw [max_eq_right hle]; ring_nf
      rw [hr_eq, min_eq_left (by dsimp [b]; linarith), mul_one]
      dsimp [w_of]; rw [sub_self, max_self, add_zero, div_one]
    · have hbs_pos : 0 < b - s := by linarith
      have hbs_lt1 : b - s < 1 := by dsimp [b]; linarith
      have hr_eq : r_of s = a - 1 + (b - s)⁻¹ := by dsimp [r_of]; rw [max_eq_left (le_of_lt hgt)]
      have h1_lt : 1 < (b - s)⁻¹ := (one_lt_inv₀ hbs_pos).mpr hbs_lt1
      rw [min_eq_right (le_of_lt hbs_lt1), hr_eq]
      dsimp only [w_of]
      have hmax : max 0 (a - 1 + (b - s)⁻¹ - a) = (b - s)⁻¹ - 1 :=
        (max_eq_right (show 0 ≤ a - 1 + (b - s)⁻¹ - a by linarith)).trans (by ring)
      rw [hmax, show 1 + ((b - s)⁻¹ - 1) = (b - s)⁻¹ by ring, div_inv_eq_mul]

  
  let U_box : Set R3 := {z : R3 | |z 0| < c₂ ∧ r_xy z < b}
  have hOpen_Ubox : IsOpen U_box :=
    (isOpen_lt (hCont_coord 0).abs continuous_const).inter (isOpen_lt hCont_rxy continuous_const)

  let pinchConj : (R3 → R3) → R3 → R3 := fun f z =>
    if z ∈ U_box then σ_pinch (f (σ_pinch_inv z)) else z

  have hPinchProps : ∀ (f : R3 → R3),
      ContinuousOn f (oneHandleSlab 1) →
      Set.MapsTo f (oneHandleSlab 1) (oneHandleSlab 1) →
      (∀ x ∈ oneHandleSlab 1, c₁ ≤ |x 0| → f x = x) →
      (∀ x ∈ oneHandleSlab 1, |x 0| < c₁ → |(f x) 0| < c₁) →
      (∀ x ∈ oneHandleSlab 1, ∀ i : Fin 3, |(f x) i - x i| ≤ C_bd) →
      Set.MapsTo (pinchConj f) U_box U_box ∧
      (∀ z : R3, c₁ * min 1 (b - r_xy z) ≤ |z 0| → pinchConj f z = z) ∧
      Continuous (pinchConj f) := by
    intro f hCf hMf hEndf hPresf hDriftf
    have hInv_u0 : ∀ z ∈ U_box, |(σ_pinch_inv z) 0| < c₂ ∧ σ_pinch_inv z ∈ oneHandleSlab 1 := by
      intro z ⟨hz0, hzb⟩
      let w := w_of (r_of (r_xy z))
      have hlt : |(σ_pinch_inv z) 0| < c₂ :=
        (hPl3_lt_second w c₁ c₂ (z 0) (hw_pos _) hc₁_pos (hw_lt_c₂ _) hc₁_lt_c₂).mpr hz0
      exact ⟨hlt, le_of_lt (lt_trans hlt hc₂_lt1)⟩
    have hMaps_U : Set.MapsTo (pinchConj f) U_box U_box := by
      intro z hz
      dsimp only [pinchConj]
      simp only [hz, ↓reduceIte]
      obtain ⟨hu0_c2, hu_slab⟩ := hInv_u0 z hz
      set u := σ_pinch_inv z
      have hfu0 : |(f u) 0| < c₂ := by
        rcases lt_or_ge |u 0| c₁ with hlt | hge
        · exact lt_trans (hPresf u hu_slab hlt) hc₁_lt_c₂
        · rw [hEndf u hu_slab hge]; exact hu0_c2
      refine ⟨?_, hσ_rxy_lt_b (f u)⟩
      change |pl3 c₁ (w_of (r_xy (f u))) c₂ ((f u) 0)| < c₂
      exact (hPl3_lt_second c₁ (w_of _) c₂ ((f u) 0) hc₁_pos (hw_pos _) hc₁_lt_c₂ (hw_lt_c₂ _)).mpr hfu0
    have hSeam : ∀ z : R3, c₁ * min 1 (b - r_xy z) ≤ |z 0| → pinchConj f z = z := by
      intro z hge
      by_cases hz : z ∈ U_box
      · dsimp only [pinchConj]
        simp only [hz, ↓reduceIte]
        obtain ⟨_, hu_slab⟩ := hInv_u0 z hz
        have hw_eq := hw_r_of (r_xy z) hz.2
        have hnot_lt : ¬ (|(σ_pinch_inv z) 0| < c₁) := by
          intro hlt
          have h1 : |z 0| < w_of (r_of (r_xy z)) :=
            (hPl3_lt_first (w_of (r_of (r_xy z))) c₁ c₂ (z 0)
              (hw_pos _) hc₁_pos (hw_lt_c₂ _) hc₁_lt_c₂).mp hlt
          rw [hw_eq] at h1
          linarith
        rw [hEndf (σ_pinch_inv z) hu_slab (not_lt.mp hnot_lt), hσ_right z hz.2]
      · dsimp only [pinchConj]; simp only [hz, ↓reduceIte]
    refine ⟨hMaps_U, hSeam, ?_⟩
    rw [continuous_iff_continuousAt]
    intro z_star
    by_cases hCase1 : c₁ * min 1 (b - r_xy z_star) < |z_star 0|
    · have hOpen1 : IsOpen {z : R3 | c₁ * min 1 (b - r_xy z) < |z 0|} :=
        isOpen_lt (continuous_const.mul (continuous_const.min (continuous_const.sub hCont_rxy)))
          (hCont_coord 0).abs
      refine continuousAt_id.congr ?_
      filter_upwards [hOpen1.mem_nhds hCase1] with z hz
      exact (hSeam z (le_of_lt hz)).symm
    · by_cases hCase2 : b < r_xy z_star
      · have hOpen2 : IsOpen {z : R3 | b < r_xy z} := isOpen_lt continuous_const hCont_rxy
        refine continuousAt_id.congr ?_
        filter_upwards [hOpen2.mem_nhds hCase2] with z hz
        have hnot : z ∉ U_box := fun h => not_lt_of_ge (le_of_lt hz) h.2
        dsimp only [pinchConj]; simp only [hnot, ↓reduceIte, id_eq]
      · by_cases hCase3 : r_xy z_star < b
        · have hz0_le : |z_star 0| ≤ c₁ * min 1 (b - r_xy z_star) := not_lt.mp hCase1
          have hz0_lt_c2 : |z_star 0| < c₂ := by
            have hmin1 : min (1 : ℝ) (b - r_xy z_star) ≤ 1 := min_le_left _ _
            have hm : c₁ * min 1 (b - r_xy z_star) ≤ c₁ := by nlinarith [hc₁_pos]
            linarith
          have hz_in : z_star ∈ U_box := ⟨hz0_lt_c2, hCase3⟩
          have hOpen_Vrad : IsOpen V_rad := isOpen_lt hCont_rxy continuous_const
          have hContAt_inv : ContinuousAt σ_pinch_inv z_star :=
            hContOn_σinv.continuousAt (hOpen_Vrad.mem_nhds hCase3)
          obtain ⟨hu0_c2, _⟩ := hInv_u0 z_star hz_in
          have hSlab_nhds : oneHandleSlab 1 ∈ nhds (σ_pinch_inv z_star) := by
            refine Filter.mem_of_superset
              ((isOpen_lt (hCont_coord 0).abs continuous_const).mem_nhds
                (lt_trans hu0_c2 hc₂_lt1)) ?_
            intro u hu
            change |u 0| ≤ 1
            exact le_of_lt hu
          have hContAt_f : ContinuousAt f (σ_pinch_inv z_star) :=
            hCf.continuousAt hSlab_nhds
          have hContAt_comp : ContinuousAt (fun z => σ_pinch (f (σ_pinch_inv z))) z_star :=
            hCont_σ.continuousAt.comp (hContAt_f.comp hContAt_inv)
          refine hContAt_comp.congr ?_
          filter_upwards [hOpen_Ubox.mem_nhds hz_in] with z hz
          dsimp only [pinchConj]; simp only [hz, ↓reduceIte]
        · have hr_star : r_xy z_star = b := le_antisymm (not_lt.mp hCase2) (not_lt.mp hCase3)
          have hz0_star : z_star 0 = 0 := by
            have hle : |z_star 0| ≤ c₁ * min 1 (b - r_xy z_star) := not_lt.mp hCase1
            rw [hr_star, sub_self, min_eq_right zero_le_one, mul_zero] at hle
            exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
          have hz_not_U : z_star ∉ U_box := fun h => ne_of_lt h.2 hr_star
          have hVal_star : pinchConj f z_star = z_star := by
            dsimp only [pinchConj]; simp only [hz_not_U, ↓reduceIte]
          rw [Metric.continuousAt_iff]
          intro ε hε
          let ε₁ : ℝ := ε / 3
          have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; linarith
          let M_num : ℝ := 2 * (a + 2) * C_bd + 1
          have hM_ge1 : 1 ≤ M_num := by
            dsimp [M_num]
            have : 0 ≤ 2 * (a + 2) * C_bd := mul_nonneg (by linarith) hC_bd
            linarith
          let K_big : ℝ := (4 * M_num) / ε₁ + C_bd + 1
          have hK_pos : 0 < K_big := by
            dsimp [K_big]
            have : 0 < (4 * M_num) / ε₁ := div_pos (by linarith) hε₁_pos
            linarith
          let δ : ℝ := min (1 / 4) (min (ε₁ / 4) (1 / K_big))
          have hδ_pos : 0 < δ :=
            lt_min (by norm_num) (lt_min (by linarith) (div_pos zero_lt_one hK_pos))
          have hδ_le_qtr : δ ≤ 1 / 4 := min_le_left _ _
          have hδ_le_e4 : δ ≤ ε₁ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
          have hδ_le_K : δ ≤ 1 / K_big := le_trans (min_le_right _ _) (min_le_right _ _)
          refine ⟨δ, hδ_pos, ?_⟩
          intro z hz_dist
          rw [hVal_star]
          by_cases hId_z : pinchConj f z = z
          · rw [hId_z]
            exact lt_of_lt_of_le hz_dist (by dsimp [ε₁] at hδ_le_e4; linarith)
          · have hz_U : z ∈ U_box := by
              by_contra hnU
              apply hId_z; dsimp only [pinchConj]; simp only [hnU, ↓reduceIte]
            have hz0_lt_seam : |z 0| < c₁ * min 1 (b - r_xy z) := by
              by_contra hge
              exact hId_z (hSeam z (not_lt.mp hge))
            have hcoord_z : ∀ i : Fin 3, |z i - z_star i| < δ := by
              intro i
              have h1 : |z i - z_star i| ≤ ‖z - z_star‖ := hCoord_le_norm (z - z_star) i
              rw [← dist_eq_norm] at h1
              exact lt_of_le_of_lt h1 hz_dist
            set s := r_xy z
            have hs_lt_b : s < b := hz_U.2
            have hb_lt_sδ : b < s + δ := by
              have h1 : |z_star 1| < |z 1| + δ := by
                have := hcoord_z 1; rw [abs_sub_comm] at this
                linarith [abs_sub_abs_le_abs_sub (z_star 1) (z 1)]
              have h2 : |z_star 2| < |z 2| + δ := by
                have := hcoord_z 2; rw [abs_sub_comm] at this
                linarith [abs_sub_abs_le_abs_sub (z_star 2) (z 2)]
              have hm1 : |z 1| ≤ s := le_max_left _ _
              have hm2 : |z 2| ≤ s := le_max_right _ _
              have hmax : max (|z_star 1|) (|z_star 2|) < s + δ :=
                max_lt (by linarith) (by linarith)
              change r_xy z_star < s + δ at hmax
              rwa [hr_star] at hmax
            have hs_gt_a : a < s := by dsimp [b] at hb_lt_sδ; linarith
            have hs_pos : 0 < s := lt_trans ha_pos hs_gt_a
            let τ_gap : ℝ := b - s
            have hτ_pos : 0 < τ_gap := by dsimp [τ_gap]; linarith
            have hτ_lt_δ : τ_gap < δ := by dsimp [τ_gap]; linarith
            have hK_lt_inv : K_big < τ_gap⁻¹ := by
              have hτ_lt_K : τ_gap < 1 / K_big := lt_of_lt_of_le hτ_lt_δ hδ_le_K
              have hmul : τ_gap * K_big < 1 := (lt_div_iff₀ hK_pos).mp hτ_lt_K
              rw [← one_div]
              exact (lt_div_iff₀ hτ_pos).mpr (by linarith)
            let R_den : ℝ := τ_gap⁻¹ - C_bd
            have hR_gt : (4 * M_num) / ε₁ + 1 < R_den := by
              dsimp [R_den, K_big] at hK_lt_inv ⊢; linarith
            have hR_gt1 : 1 < R_den := by
              have : 0 < (4 * M_num) / ε₁ := div_pos (by linarith) hε₁_pos
              linarith
            have hR_pos : 0 < R_den := lt_trans zero_lt_one hR_gt1
            have hInvR_lt : 1 / R_den < ε₁ / 4 := by
              rw [div_lt_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 4)]
              have h1 : 4 * M_num < R_den * ε₁ :=
                (div_lt_iff₀ hε₁_pos).mp (by linarith : (4 * M_num) / ε₁ < R_den)
              nlinarith [hM_ge1, hε₁_pos]
            have hMR_lt : M_num / R_den < ε₁ / 4 := by
              rw [div_lt_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 4)]
              have h1 : 4 * M_num < R_den * ε₁ :=
                (div_lt_iff₀ hε₁_pos).mp (by linarith : (4 * M_num) / ε₁ < R_den)
              linarith
            let u := σ_pinch_inv z
            obtain ⟨_, hu_slab⟩ := hInv_u0 z hz_U
            have hu0_lt_c1 : |u 0| < c₁ := by
              have hw_eq := hw_r_of s hs_lt_b
              change |pl3 (w_of (r_of s)) c₁ c₂ (z 0)| < c₁
              exact (hPl3_lt_first (w_of (r_of s)) c₁ c₂ (z 0)
                (hw_pos _) hc₁_pos (hw_lt_c₂ _) hc₁_lt_c₂).mpr (by rwa [hw_eq])
            let r := r_of s
            have hr_formula : r = a - 1 + τ_gap⁻¹ := by
              dsimp only [r, r_of, τ_gap]; rw [max_eq_left (le_of_lt hs_gt_a)]
            have hqi_eq : q_inv_of s = r / s := by
              dsimp only [q_inv_of]; rw [max_eq_left (le_of_lt hs_gt_a)]
            have hu1_eq : u 1 = (r / s) * z 1 := by
              change q_inv_of s * z 1 = (r / s) * z 1; rw [hqi_eq]
            have hu2_eq : u 2 = (r / s) * z 2 := by
              change q_inv_of s * z 2 = (r / s) * z 2; rw [hqi_eq]
            have hrxy_u : r_xy u = r := by
              dsimp only [r_xy]
              rw [hu1_eq, hu2_eq, abs_mul, abs_mul,
                  abs_of_pos (div_pos (by rw [hr_formula]; linarith [inv_pos.mpr hτ_pos]) hs_pos),
                  ← mul_max_of_nonneg _ _ (le_of_lt (div_pos (by rw [hr_formula]; linarith [inv_pos.mpr hτ_pos]) hs_pos))]
              change (r / s) * s = r
              exact div_mul_cancel₀ r (ne_of_gt hs_pos)
            let u' := f u
            have hu'0_lt_c1 : |u' 0| < c₁ := hPresf u hu_slab hu0_lt_c1
            let r' := r_xy u'
            have herr_r : |r - r'| ≤ C_bd := by
              have hd1 := hDriftf u hu_slab 1
              have hd2 := hDriftf u hu_slab 2
              have hle1 : |u' 1| ≤ r + C_bd := by
                have h_u1 : |u 1| ≤ r := by rw [← hrxy_u]; exact le_max_left _ _
                linarith [abs_sub_abs_le_abs_sub (u' 1) (u 1)]
              have hle2 : |u' 2| ≤ r + C_bd := by
                have h_u2 : |u 2| ≤ r := by rw [← hrxy_u]; exact le_max_right _ _
                linarith [abs_sub_abs_le_abs_sub (u' 2) (u 2)]
              have hle1' : |u 1| ≤ r' + C_bd := by
                have h_u1' : |u' 1| ≤ r' := le_max_left _ _
                rw [abs_sub_comm] at hd1
                linarith [abs_sub_abs_le_abs_sub (u 1) (u' 1)]
              have hle2' : |u 2| ≤ r' + C_bd := by
                have h_u2' : |u' 2| ≤ r' := le_max_right _ _
                rw [abs_sub_comm] at hd2
                linarith [abs_sub_abs_le_abs_sub (u 2) (u' 2)]
              have hr'_le : r' ≤ r + C_bd := max_le hle1 hle2
              have hr_le : r ≤ r' + C_bd := by
                rw [← hrxy_u]; exact max_le hle1' hle2'
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            have h1ra_ge : R_den ≤ 1 + (r' - a) := by
              have hlo := (abs_le.mp herr_r).2
              dsimp [R_den]; rw [hr_formula] at hlo; linarith
            have hr'_gt_a : a < r' := by linarith
            have hr'_ge_R : R_den ≤ r' := by linarith [ha_ge2]
            have hr'_pos : 0 < r' := lt_of_lt_of_le hR_pos hr'_ge_R
            let y := pinchConj f z
            have hy_eq : y = σ_pinch u' := by
              dsimp only [y, pinchConj]; simp only [hz_U, ↓reduceIte]; rfl
            have hy0_bound : |y 0 - z_star 0| ≤ ε₁ := by
              rw [hz0_star, sub_zero, hy_eq]
              have hy0_lt_w : |(σ_pinch u') 0| < w_of r' :=
                (hPl3_lt_first c₁ (w_of r') c₂ (u' 0) hc₁_pos (hw_pos r') hc₁_lt_c₂ (hw_lt_c₂ r')).mpr hu'0_lt_c1
              have hw_eq' : w_of r' = c₁ / (1 + (r' - a)) := by
                dsimp only [w_of]; rw [max_eq_right (by linarith : 0 ≤ r' - a)]
              have hw_lt : w_of r' ≤ 1 / R_den := by
                rw [hw_eq']
                calc c₁ / (1 + (r' - a)) ≤ 1 / (1 + (r' - a)) :=
                      div_le_div_of_nonneg_right (le_of_lt (lt_trans hc₁_lt_c₂ hc₂_lt1)) (by linarith)
                  _ ≤ 1 / R_den := one_div_le_one_div_of_le hR_pos h1ra_ge
              linarith
            let s' : ℝ := b - (1 + (r' - a))⁻¹
            have hs'_pos : 0 < s' := by
              dsimp [s', b]
              have : (1 + (r' - a))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
              linarith
            have hs'_lt_a2 : s' ≤ a + 2 := by
              dsimp [s', b]
              have : 0 ≤ (1 + (r' - a))⁻¹ := inv_nonneg.mpr (by linarith)
              linarith
            have hq_r' : q_of r' = s' / r' := by
              dsimp only [q_of, s']
              rw [max_eq_right (by linarith : 0 ≤ r' - a), max_eq_left (le_of_lt hr'_gt_a)]
            have hTrans_bound : ∀ k : Fin 3, (k = 1 ∨ k = 2) → |y k - z_star k| ≤ ε₁ := by
              intro k hk
              have huk_eq : u k = (r / s) * z k := by
                rcases hk with rfl | rfl
                · exact hu1_eq
                · exact hu2_eq
              have hyk_eq : y k = (s' / r') * u' k := by
                rw [hy_eq]
                rcases hk with rfl | rfl <;>
                  (change q_of r' * u' _ = _; rw [hq_r'])
              have hzk_le_s : |z k| ≤ s := by
                rcases hk with rfl | rfl
                · exact le_max_left _ _
                · exact le_max_right _ _
              have hzks_le1 : |z k / s| ≤ 1 := by
                rw [abs_div, abs_of_pos hs_pos]
                exact (div_le_one hs_pos).mpr hzk_le_s
              have hTele : y k - z k =
                  (s' / r') * (u' k - u k) +
                  ((s' * (r - r')) / r') * (z k / s) +
                  (s' - s) * (z k / s) := by
                rw [hyk_eq, huk_eq]
                have hr'_ne : r' ≠ 0 := ne_of_gt hr'_pos
                have hs_ne : s ≠ 0 := ne_of_gt hs_pos
                field_simp [hr'_ne, hs_ne]
                ring
              have hs'r'_le : s' / r' ≤ (a + 2) / R_den := by
                calc s' / r' ≤ (a + 2) / r' := div_le_div_of_nonneg_right hs'_lt_a2 (le_of_lt hr'_pos)
                  _ ≤ (a + 2) / R_den := div_le_div_of_nonneg_left (by linarith) hR_pos hr'_ge_R
              have hT1 : |(s' / r') * (u' k - u k)| ≤ ((a + 2) * C_bd) / R_den := by
                rw [abs_mul, abs_of_pos (div_pos hs'_pos hr'_pos)]
                calc (s' / r') * |u' k - u k|
                    ≤ ((a + 2) / R_den) * C_bd :=
                      mul_le_mul hs'r'_le (hDriftf u hu_slab k) (abs_nonneg _) (by positivity)
                  _ = ((a + 2) * C_bd) / R_den := by ring
              have hT2 : |((s' * (r - r')) / r') * (z k / s)| ≤ ((a + 2) * C_bd) / R_den := by
                rw [show (s' * (r - r')) / r' = (s' / r') * (r - r') by ring,
                    abs_mul, abs_mul, abs_of_pos (div_pos hs'_pos hr'_pos)]
                calc (s' / r') * |r - r'| * |z k / s|
                    ≤ ((a + 2) / R_den) * C_bd * 1 := by
                      refine mul_le_mul (mul_le_mul hs'r'_le herr_r (abs_nonneg _) (by positivity))
                        hzks_le1 (abs_nonneg _) ?_
                      exact mul_nonneg (by positivity) hC_bd
                  _ = ((a + 2) * C_bd) / R_den := by ring
              have hbs'_le : b - s' ≤ 1 / R_den := by
                have hbs' : b - s' = 1 / (1 + (r' - a)) := by
                  dsimp [s']; rw [one_div]; ring
                rw [hbs']
                exact one_div_le_one_div_of_le hR_pos h1ra_ge
              have hss'_le : |s' - s| ≤ δ + 1 / R_den := by
                have h1 : s' - s = τ_gap - (b - s') := by dsimp [τ_gap]; ring
                have h0_bs' : 0 ≤ b - s' := by
                  dsimp [s']
                  have : 0 ≤ (1 + (r' - a))⁻¹ := inv_nonneg.mpr (by linarith)
                  linarith
                rw [h1, abs_le]
                exact ⟨by linarith, by linarith⟩
              have hT3 : |(s' - s) * (z k / s)| ≤ δ + 1 / R_den := by
                rw [abs_mul]
                calc |s' - s| * |z k / s| ≤ (δ + 1 / R_den) * 1 :=
                      mul_le_mul hss'_le hzks_le1 (abs_nonneg _) (by positivity)
                  _ = δ + 1 / R_den := mul_one _
              have hyz_le : |y k - z k| ≤ M_num / R_den + δ := by
                rw [hTele]
                have htri1 := abs_add_le
                  ((s' / r') * (u' k - u k) + ((s' * (r - r')) / r') * (z k / s))
                  ((s' - s) * (z k / s))
                have htri2 := abs_add_le
                  ((s' / r') * (u' k - u k))
                  (((s' * (r - r')) / r') * (z k / s))
                have hsum : ((a + 2) * C_bd) / R_den + ((a + 2) * C_bd) / R_den + (δ + 1 / R_den) =
                    M_num / R_den + δ := by dsimp [M_num]; ring
                linarith
              have hyz_star : |y k - z_star k| ≤ |y k - z k| + |z k - z_star k| := by
                simpa only [sub_add_sub_cancel] using abs_add_le (y k - z k) (z k - z_star k)
              have hk_dist := hcoord_z k
              linarith
            have hNorm_y : ‖y - z_star‖ ≤ 2 * ε₁ := by
              refine hNorm_le_two_sup (y - z_star) ε₁ (le_of_lt hε₁_pos) (fun i => ?_)
              fin_cases i
              · exact hy0_bound
              · exact hTrans_bound 1 (Or.inl rfl)
              · exact hTrans_bound 2 (Or.inr rfl)
            rw [dist_eq_norm]
            dsimp [ε₁] at hNorm_y
            linarith

  obtain ⟨hMaps_G, _, hCont_G⟩ :=
    hPinchProps g₁ hCont_g₁ hMaps_g₁ hEnd_g₁ hPres_g₁ hDrift_F₁
  obtain ⟨hMaps_Ginv, _, hCont_Ginv⟩ :=
    hPinchProps g₁_inv hCont_g₁_inv hMaps_g₁_inv hEnd_g₁_inv hPres_g₁_inv hDrift_g₁_inv

  let G : R3 → R3 := pinchConj g₁
  let G_inv : R3 → R3 := pinchConj g₁_inv

  have hLeft_G : ∀ z : R3, G_inv (G z) = z := by
    intro z
    by_cases hz : z ∈ U_box
    · have hGz : G z ∈ U_box := hMaps_G hz
      have hu_slab : σ_pinch_inv z ∈ oneHandleSlab 1 := by
        have hlt := (hPl3_lt_second (w_of (r_of (r_xy z))) c₁ c₂ (z 0)
          (hw_pos _) hc₁_pos (hw_lt_c₂ _) hc₁_lt_c₂).mpr hz.1
        exact le_of_lt (lt_trans hlt hc₂_lt1)
      have hG_eq : G z = σ_pinch (g₁ (σ_pinch_inv z)) := by
        dsimp only [G, pinchConj]; simp only [hz, ↓reduceIte]
      have hGinv_eq : G_inv (G z) = σ_pinch (g₁_inv (σ_pinch_inv (G z))) := by
        dsimp only [G_inv, pinchConj]; simp only [hGz, ↓reduceIte]
      rw [hGinv_eq, hG_eq, hσ_left, hLeft_g₁ _ hu_slab, hσ_right z hz.2]
    · dsimp only [G, G_inv, pinchConj]
      simp only [hz, ↓reduceIte]

  have hRight_G : ∀ z : R3, G (G_inv z) = z := by
    intro z
    by_cases hz : z ∈ U_box
    · have hGz : G_inv z ∈ U_box := hMaps_Ginv hz
      have hu_slab : σ_pinch_inv z ∈ oneHandleSlab 1 := by
        have hlt := (hPl3_lt_second (w_of (r_of (r_xy z))) c₁ c₂ (z 0)
          (hw_pos _) hc₁_pos (hw_lt_c₂ _) hc₁_lt_c₂).mpr hz.1
        exact le_of_lt (lt_trans hlt hc₂_lt1)
      have hGinv_eq : G_inv z = σ_pinch (g₁_inv (σ_pinch_inv z)) := by
        dsimp only [G_inv, pinchConj]; simp only [hz, ↓reduceIte]
      have hG_eq : G (G_inv z) = σ_pinch (g₁ (σ_pinch_inv (G_inv z))) := by
        dsimp only [G, pinchConj]; simp only [hGz, ↓reduceIte]
      rw [hG_eq, hGinv_eq, hσ_left, hRight_g₁ _ hu_slab, hσ_right z hz.2]
    · dsimp only [G, G_inv, pinchConj]
      simp only [hz, ↓reduceIte]

  have hOut_G : ∀ z : R3, z ∉ U_box → G z = z ∧ G_inv z = z := by
    intro z hz
    dsimp only [G, G_inv, pinchConj]
    simp only [hz, ↓reduceIte, and_self]

  have hCore_Ginv : ∀ z ∈ oneHandleBox 1 1, G_inv z = g₁_inv z := by
    intro z ⟨hz0, hz1, hz2⟩
    have hr_z : r_xy z ≤ 1 := max_le hz1 hz2
    by_cases hlt_c2 : |z 0| < c₂
    · have hz_U : z ∈ U_box := ⟨hlt_c2, lt_of_le_of_lt hr_z hb_gt1⟩
      dsimp only [G_inv, pinchConj]
      simp only [hz_U, ↓reduceIte]
      rw [hσinv_id_le_a z (by linarith)]
      have h_rxy_g : r_xy (g₁_inv z) ≤ a := by
        have hd1 := hDrift_g₁_inv z hz0 1
        have hd2 := hDrift_g₁_inv z hz0 2
        have h1 : |(g₁_inv z) 1| ≤ a := by
          linarith [abs_sub_abs_le_abs_sub ((g₁_inv z) 1) (z 1)]
        have h2 : |(g₁_inv z) 2| ≤ a := by
          linarith [abs_sub_abs_le_abs_sub ((g₁_inv z) 2) (z 2)]
        exact max_le h1 h2
      exact hσ_id_le_a (g₁_inv z) h_rxy_g
    · have hz_not_U : z ∉ U_box := fun h => hlt_c2 h.1
      rw [(hOut_G z hz_not_U).2]
      exact (hEnd_g₁_inv z hz0 (le_trans (le_of_lt hc₁_lt_c₂) (not_lt.mp hlt_c2))).symm

  
  let K_b : Set R3 := {z : R3 | |z 0| ≤ c₂ ∧ |z 1| ≤ b ∧ |z 2| ≤ b}
  have hClosed_Kb : IsClosed K_b :=
    (isClosed_le (hCont_coord 0).abs continuous_const).inter
      ((isClosed_le (hCont_coord 1).abs continuous_const).inter
        (isClosed_le (hCont_coord 2).abs continuous_const))
  have hCompact_Kb : IsCompact K_b := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * b)) hClosed_Kb ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    refine hNorm_le_two_sup z b (by linarith) (fun i => ?_)
    fin_cases i
    · exact le_trans hz.1 (by linarith)
    · exact hz.2.1
    · exact hz.2.2

  have hUb_eq : U_box = {z : R3 | |z 0| < c₂ ∧ |z 1| < b ∧ |z 2| < b} := by
    ext z; simp only [U_box, r_xy, max_lt_iff, Set.mem_ofPred_eq]

  have hMaps_Kb_G : Set.MapsTo G K_b K_b := by
    intro z hz
    by_cases hU : z ∈ U_box
    · have hGU := hMaps_G hU
      rw [hUb_eq] at hGU
      exact ⟨le_of_lt hGU.1, le_of_lt hGU.2.1, le_of_lt hGU.2.2⟩
    · rw [(hOut_G z hU).1]; exact hz

  have hMaps_Kb_Ginv : Set.MapsTo G_inv K_b K_b := by
    intro z hz
    by_cases hU : z ∈ U_box
    · have hGU := hMaps_Ginv hU
      rw [hUb_eq] at hGU
      exact ⟨le_of_lt hGU.1, le_of_lt hGU.2.1, le_of_lt hGU.2.2⟩
    · rw [(hOut_G z hU).2]; exact hz

  let K_img : Set R3 := Ψ_rad '' K_b
  let U_img : Set R3 := Ψ_rad '' U_box
  have hClosed_Kimg : IsClosed K_img := (hCompact_Kb.image hCont_Ψ).isClosed
  have hOpen_Wtube : IsOpen W_tube :=
    (isOpen_lt (hCont_coord 1).abs continuous_const).inter
      (isOpen_lt (hCont_coord 2).abs continuous_const)
  have hUimg_eq : U_img = W_tube ∩ Ψ_rad_inv ⁻¹' U_box := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨(hCoord_Ψ z).1, (hCoord_Ψ z).2.1⟩, by rw [Set.mem_preimage, hLeft_Ψ]; exact hz⟩
    · rintro ⟨hw_tube, hw_pre⟩
      exact ⟨Ψ_rad_inv w, hw_pre, hRight_Ψ w hw_tube.1 hw_tube.2⟩
  have hOpen_Uimg : IsOpen U_img := by
    rw [hUimg_eq]
    exact hContOn_Ψinv.isOpen_inter_preimage hOpen_Wtube hOpen_Ubox
  have hUimg_sub_Kimg : U_img ⊆ K_img := by
    refine Set.image_mono (fun z hz => ?_)
    rw [hUb_eq] at hz
    exact ⟨le_of_lt hz.1, le_of_lt hz.2.1, le_of_lt hz.2.2⟩
  have hUimg_sub_open : U_img ⊆ oneHandleOpen c₂ 2 := by
    rintro w ⟨z, hz, rfl⟩
    exact ⟨by rw [(hCoord_Ψ z).2.2]; exact hz.1, (hCoord_Ψ z).1, (hCoord_Ψ z).2.1⟩

  let G_hat : R3 → R3 := fun w =>
    if w ∈ K_img then Ψ_rad (G (Ψ_rad_inv w)) else w
  let G_hat_inv : R3 → R3 := fun w =>
    if w ∈ K_img then Ψ_rad (G_inv (Ψ_rad_inv w)) else w

  have hGhat_mem : ∀ w ∈ K_img, G_hat w ∈ K_img ∧ G_hat_inv w ∈ K_img := by
    rintro w ⟨z, hz, rfl⟩
    have hm : Ψ_rad z ∈ K_img := ⟨z, hz, rfl⟩
    dsimp only [G_hat, G_hat_inv]
    simp only [hm, ↓reduceIte, hLeft_Ψ]
    exact ⟨⟨G z, hMaps_Kb_G hz, rfl⟩, ⟨G_inv z, hMaps_Kb_Ginv hz, rfl⟩⟩

  have hLeft_Ghat : ∀ w : R3, G_hat_inv (G_hat w) = w := by
    intro w
    by_cases hw : w ∈ K_img
    · have hGw : G_hat w ∈ K_img := (hGhat_mem w hw).1
      rcases hw with ⟨z, hz, rfl⟩
      have hm : Ψ_rad z ∈ K_img := ⟨z, hz, rfl⟩
      have h1 : G_hat (Ψ_rad z) = Ψ_rad (G z) := by
        dsimp only [G_hat]; simp only [hm, ↓reduceIte, hLeft_Ψ]
      have h2 : G_hat_inv (G_hat (Ψ_rad z)) = Ψ_rad (G_inv (Ψ_rad_inv (G_hat (Ψ_rad z)))) := by
        dsimp only [G_hat_inv]; simp only [hGw, ↓reduceIte]
      rw [h2, h1, hLeft_Ψ, hLeft_G]
    · dsimp only [G_hat, G_hat_inv]; simp only [hw, ↓reduceIte]

  have hRight_Ghat : ∀ w : R3, G_hat (G_hat_inv w) = w := by
    intro w
    by_cases hw : w ∈ K_img
    · have hGw : G_hat_inv w ∈ K_img := (hGhat_mem w hw).2
      rcases hw with ⟨z, hz, rfl⟩
      have hm : Ψ_rad z ∈ K_img := ⟨z, hz, rfl⟩
      have h1 : G_hat_inv (Ψ_rad z) = Ψ_rad (G_inv z) := by
        dsimp only [G_hat_inv]; simp only [hm, ↓reduceIte, hLeft_Ψ]
      have h2 : G_hat (G_hat_inv (Ψ_rad z)) = Ψ_rad (G (Ψ_rad_inv (G_hat_inv (Ψ_rad z)))) := by
        dsimp only [G_hat]; simp only [hGw, ↓reduceIte]
      rw [h2, h1, hLeft_Ψ, hRight_G]
    · dsimp only [G_hat, G_hat_inv]; simp only [hw, ↓reduceIte]

  have hOut_Uimg : ∀ w ∈ U_imgᶜ, G_hat w = w ∧ G_hat_inv w = w := by
    intro w hw_not
    by_cases hw : w ∈ K_img
    · rcases hw with ⟨z, hz, rfl⟩
      have hz_not_U : z ∉ U_box := fun hzU => hw_not ⟨z, hzU, rfl⟩
      have hm : Ψ_rad z ∈ K_img := ⟨z, hz, rfl⟩
      dsimp only [G_hat, G_hat_inv]
      simp only [hm, ↓reduceIte, hLeft_Ψ, (hOut_G z hz_not_U).1, (hOut_G z hz_not_U).2, and_self]
    · dsimp only [G_hat, G_hat_inv]; simp only [hw, ↓reduceIte, and_self]

  have hUniv_cover : (Set.univ : Set R3) = K_img ∪ U_imgᶜ := by
    ext w
    simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, true_iff]
    by_cases hw : w ∈ U_img
    · exact Or.inl (hUimg_sub_Kimg hw)
    · exact Or.inr hw

  have hKimg_sub_Wtube : K_img ⊆ W_tube := by
    rintro w ⟨z, _, rfl⟩
    exact ⟨(hCoord_Ψ z).1, (hCoord_Ψ z).2.1⟩

  have hCont_Ghat : Continuous G_hat := by
    rw [← continuousOn_univ, hUniv_cover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hClosed_Kimg (isClosed_compl_iff.mpr hOpen_Uimg)
    · refine ((hCont_Ψ.comp hCont_G).comp_continuousOn (hContOn_Ψinv.mono hKimg_sub_Wtube)).congr ?_
      intro w hw; dsimp only [G_hat, G, Function.comp]; simp only [hw, ↓reduceIte]
    · exact continuous_id.continuousOn.congr (fun w hw => (hOut_Uimg w hw).1)

  have hCont_Ghat_inv : Continuous G_hat_inv := by
    rw [← continuousOn_univ, hUniv_cover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hClosed_Kimg (isClosed_compl_iff.mpr hOpen_Uimg)
    · refine ((hCont_Ψ.comp hCont_Ginv).comp_continuousOn (hContOn_Ψinv.mono hKimg_sub_Wtube)).congr ?_
      intro w hw; dsimp only [G_hat_inv, G_inv, Function.comp]; simp only [hw, ↓reduceIte]
    · exact continuous_id.continuousOn.congr (fun w hw => (hOut_Uimg w hw).2)

  have hOut_Ghat_inv : ∀ w : R3, w ∉ oneHandleOpen c₂ 2 → G_hat_inv w = w :=
    fun w hw => (hOut_Uimg w (fun hU => hw (hUimg_sub_open hU))).2

  have hCore_Ghat_inv : ∀ w ∈ oneHandleBox 1 1, G_hat_inv w = Ψ_rad (G_inv w) := by
    intro w ⟨hw0, hw1, hw2⟩
    have hΨw : Ψ_rad w = w := hId_Ψ w hw1 hw2
    have hΨiw : Ψ_rad_inv w = w := by
      calc Ψ_rad_inv w = Ψ_rad_inv (Ψ_rad w) := by rw [hΨw]
        _ = w := hLeft_Ψ w
    by_cases hle : |w 0| ≤ c₂
    · have hw_Kb : w ∈ K_b := ⟨hle, le_trans hw1 (le_of_lt hb_gt1), le_trans hw2 (le_of_lt hb_gt1)⟩
      have hw_Kimg : w ∈ K_img := ⟨w, hw_Kb, hΨw⟩
      dsimp only [G_hat_inv]
      simp only [hw_Kimg, ↓reduceIte, hΨiw]
    · have hw_not_Kimg : w ∉ K_img := by
        rintro ⟨z, hz, hEq⟩
        have h0 : |w 0| = |z 0| := by rw [← hEq, (hCoord_Ψ z).2.2]
        exact hle (h0 ▸ hz.1)
      have hw_not_U : w ∉ U_box := fun hU => hle (le_of_lt hU.1)
      dsimp only [G_hat_inv]
      simp only [hw_not_Kimg, ↓reduceIte]
      rw [(hOut_G w hw_not_U).2, hΨw]

  have hBound_Ghat_inv : ∀ w : R3, ‖G_hat_inv w - w‖ ≤ 8 := by
    intro w
    have hNorm_Kimg : ∀ u ∈ K_img, ‖u‖ ≤ 4 := by
      rintro u ⟨z, hz, rfl⟩
      have hle2 : ‖Ψ_rad z‖ ≤ 2 * 2 := by
        refine hNorm_le_two_sup (Ψ_rad z) 2 (by norm_num) (fun i => ?_)
        fin_cases i
        · change |(Ψ_rad z) 0| ≤ 2
          rw [(hCoord_Ψ z).2.2]; linarith [hz.1, hc₂_lt1]
        · exact le_of_lt (hCoord_Ψ z).1
        · exact le_of_lt (hCoord_Ψ z).2.1
      linarith
    by_cases hw : w ∈ K_img
    · have h1 := hNorm_Kimg (G_hat_inv w) (hGhat_mem w hw).2
      have h2 := hNorm_Kimg w hw
      calc ‖G_hat_inv w - w‖ ≤ ‖G_hat_inv w‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ 8 := by linarith
    · dsimp only [G_hat_inv]
      simp only [hw, ↓reduceIte, sub_self, norm_zero]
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
      ext p; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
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

  have hEqOn_box : Set.EqOn h' F₁ (oneHandleBox 1 1) := by
    intro w hw
    dsimp only [h']
    rw [hCore_Ghat_inv w hw, hCore_Ginv w hw]
    exact (hSlab_F₁_pre w hw.1).2.2

  have hPA_h' : IsPiecewiseAffineMapOn (oneHandleBox 1 1) h' := by
    obtain ⟨hCF₁_box, cells, hPart, hAff⟩ := hPA_F₁
    refine ⟨hCF₁_box.congr hEqOn_box, cells, hPart, fun H hH => ?_⟩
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
        have hsinv_out : s⁻¹ • x ∉ oneHandleOpen c₂ 2 := by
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


theorem square_tube_core_adapted_chamber_partition (_hTK : PAOrientedToolkitProp)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv Φ_init : R3 → R3)
    (Y_m : Set R3) (cells_Ym : List PolyCell3)
    (p : ℝ × ℝ) (r₀ δ_r B_box : ℝ)
    (hCont_ht : Continuous h_tilde)
    (hOpen_ht : IsOpen (h_tilde '' Set.univ))
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hB_box : |p.1| + |p.2| + r₀ + 2 * δ_r + 1 ≤ B_box)
    (hPA_pos : IsPiecewiseAffineMapOn
      (closedBox3 (BraidClosure.mkR3 (1 - η) (-B_box) (-B_box))
        (BraidClosure.mkR3 1 B_box B_box)) h_tilde)
    (hPA_neg : IsPiecewiseAffineMapOn
      (closedBox3 (BraidClosure.mkR3 (-1) (-B_box) (-B_box))
        (BraidClosure.mkR3 (-(1 - η)) B_box B_box)) h_tilde)
    (hComp_Y : IsCompact Y_m)
    (hPart_Y : IsPolyCellPartition Y_m cells_Ym)
    (hSub_Y : Y_m ⊆ h_tilde '' Set.univ)
    (hδ_pos : 0 < δ_r)
    (hr₀_ge : 4 * δ_r ≤ r₀)
    (hRing_in_Y :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      h_tilde '' {x : R3 | |x 0| ≤ c₁ + 2 * δ_x ∧
        r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r} ⊆ interior Y_m)
    (hGPA_Φ : ∀ i : Fin 3, IsGlobalPA (fun z => Φ_init z i))
    (hGPA_ρ : IsGlobalPA (fun z => max (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|)))
    (hΦ_col :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      ∀ x : R3, c₁ - 3 * δ_x ≤ |x 0| → |x 0| ≤ c₁ + 2 * δ_x →
        r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) →
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r →
        Φ_init (h_tilde x) = x)
    (hΦ_err :
      let δ_x : ℝ := η / 16
      ∀ z ∈ Y_m, ∀ i : Fin 3, |Φ_init z i - h_tilde_inv z i| < min (δ_x / 64) (δ_r / 64)) :
    ∃ (σ_pos σ_neg R_box : ℝ) (planes : List (R3 × ℝ))
      (sigs_amb sigs_int : List (List Bool)),
      IsAdaptedCoreTubeArrangement h_tilde h_tilde_inv Φ_init Y_m
        (1 - (3 / 4 : ℝ) * η) (η / 16) p r₀ δ_r
        σ_pos σ_neg R_box planes sigs_amb sigs_int :=
by
  classical
  have _ := hOpen_ht
  have _ := hCont_inv
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  let δ_x : ℝ := η / 16
  let c_slice : ℝ := c₁ - (9 / 4 : ℝ) * δ_x
  let ρ_init : R3 → ℝ := fun z => max (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|)
  let W_amb : Set R3 := {z : R3 | z ∈ Y_m ∧
    |Φ_init z 0| ≤ c_slice + (1 / 8 : ℝ) * δ_x ∧
    |ρ_init z - r₀| ≤ (3 / 4 : ℝ) * δ_r}
  have hδx_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hr₀_pos : 0 < r₀ := by linarith
  have hc_slice_pos : 0 < c_slice := by dsimp [c_slice, c₁, δ_x]; linarith
  have hB_box_pos : 1 < B_box := by linarith [abs_nonneg p.1, abs_nonneg p.2]
  have hInj_ht : Function.Injective h_tilde := Function.LeftInverse.injective hLeft_ht
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hNormSq : ∀ w : R3, ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 := by
    intro w
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]

  have hInnerMk : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  have hAffAdd : ∀ (A : R3 →ᵃ[ℝ] R3) (x v : R3), A (x + v) = A.linear v + A x := by
    intro A x v
    simpa [vadd_eq_add, add_comm] using A.map_vadd x v

  
  have hClosed_cell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons q qs ih =>
      have hEq : polyCellSet (q :: qs) = {x : R3 | inner ℝ q.1 x ≤ q.2} ∩ polyCellSet qs := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (Continuous.inner continuous_const continuous_id) continuous_const).inter ih

  have hClosed_union : ∀ L : List PolyCell3, IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEq]; exact isClosed_empty
    | cons H₀ Hs ih =>
      have hEq : {x : R3 | ∃ H ∈ H₀ :: Hs, x ∈ polyCellSet H} =
          polyCellSet H₀ ∪ {x : R3 | ∃ H ∈ Hs, x ∈ polyCellSet H} := by
        ext x; simp [List.mem_cons, or_and_right, exists_or]
      rw [hEq]; exact (hClosed_cell H₀).union ih

  have hOpen_inter_int : ∀ (L : List PolyCell3) (W : Set R3),
      IsOpen W → W.Nonempty → W ⊆ {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} →
      ∃ H ∈ L, (W ∩ interior (polyCellSet H)).Nonempty := by
    intro L
    induction L with
    | nil =>
      intro W _ ⟨x, hx⟩ hSub
      rcases hSub hx with ⟨_, hH, _⟩
      cases hH
    | cons H₀ Hs ih =>
      intro W hOpen_W hNe_W hSub
      by_cases hSub_Hs : W ⊆ {x : R3 | ∃ H ∈ Hs, x ∈ polyCellSet H}
      · obtain ⟨H, hH, hNe⟩ := ih W hOpen_W hNe_W hSub_Hs
        exact ⟨H, List.mem_cons_of_mem _ hH, hNe⟩
      · rw [Set.not_subset] at hSub_Hs
        obtain ⟨x₀, hx₀W, hx₀_not⟩ := hSub_Hs
        let W' : Set R3 := W \ {x : R3 | ∃ H ∈ Hs, x ∈ polyCellSet H}
        have hOpen_W' : IsOpen W' := hOpen_W.sdiff (hClosed_union Hs)
        have hW'_sub : W' ⊆ polyCellSet H₀ := by
          intro x ⟨hxW, hx_not⟩
          rcases hSub hxW with ⟨H, hH_mem, hxH⟩
          rcases List.mem_cons.mp hH_mem with rfl | hH_tail
          · exact hxH
          · exact False.elim (hx_not ⟨H, hH_tail, hxH⟩)
        have hx₀_int : x₀ ∈ interior (polyCellSet H₀) :=
          interior_maximal hW'_sub hOpen_W' ⟨hx₀W, hx₀_not⟩
        exact ⟨H₀, List.mem_cons_self, ⟨x₀, hx₀W, hx₀_int⟩⟩

  
  have hCollarOri : ∀ (lo hi : R3),
      (∀ i : Fin 3, lo i < hi i) →
      IsPiecewiseAffineMapOn (closedBox3 lo hi) h_tilde →
      ∃ σ_ori : ℝ, (σ_ori = 1 ∨ σ_ori = -1) ∧
        ∀ (U : Set R3) (z₀ : R3) (B : R3 →ᵃ[ℝ] R3),
          IsOpen U → z₀ ∈ U → B z₀ ∈ openBox3 lo hi →
          (∀ z ∈ U, h_tilde (B z) = z) →
          0 < σ_ori * LinearMap.det B.linear := by
    intro lo hi hlt hPA
    let D : Set R3 := closedBox3 lo hi
    let O : Set R3 := openBox3 lo hi
    have hOpen_O : IsOpen O := by
      have hEq : O = ⋂ i : Fin 3, ({x : R3 | lo i < x i} ∩ {x : R3 | x i < hi i}) := by
        ext x; simp [O, openBox3]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (hCont_coord i)).inter
          (isOpen_lt (hCont_coord i) continuous_const)
    have hO_sub_D : O ⊆ D := fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩
    have hInt_D : interior D = O := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ε, hε_pos, hBall_int⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        have hBall : Metric.ball x ε ⊆ D := hBall_int.trans interior_subset
        intro i
        fin_cases i
        · change lo 0 < x 0 ∧ x 0 < hi 0
          let v : R3 := BraidClosure.mkR3 (ε / 2) 0 0
          have hv_norm : ‖v‖ < ε := by
            have hsq : ‖v‖ ^ 2 = (ε / 2) ^ 2 := by rw [hNormSq]; simp [v, BraidClosure.mkR3]
            have hn0 : 0 ≤ ‖v‖ := norm_nonneg v
            nlinarith
          have hp : x + v ∈ D := hBall (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm)
          have hm : x - v ∈ D := hBall (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm)
          have hp0 := (hp 0).2; have hm0 := (hm 0).1
          simp [v, BraidClosure.mkR3] at hp0 hm0
          exact ⟨by linarith, by linarith⟩
        · change lo 1 < x 1 ∧ x 1 < hi 1
          let v : R3 := BraidClosure.mkR3 0 (ε / 2) 0
          have hv_norm : ‖v‖ < ε := by
            have hsq : ‖v‖ ^ 2 = (ε / 2) ^ 2 := by rw [hNormSq]; simp [v, BraidClosure.mkR3]
            have hn0 : 0 ≤ ‖v‖ := norm_nonneg v
            nlinarith
          have hp : x + v ∈ D := hBall (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm)
          have hm : x - v ∈ D := hBall (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm)
          have hp1 := (hp 1).2; have hm1 := (hm 1).1
          simp [v, BraidClosure.mkR3] at hp1 hm1
          exact ⟨by linarith, by linarith⟩
        · change lo 2 < x 2 ∧ x 2 < hi 2
          let v : R3 := BraidClosure.mkR3 0 0 (ε / 2)
          have hv_norm : ‖v‖ < ε := by
            have hsq : ‖v‖ ^ 2 = (ε / 2) ^ 2 := by rw [hNormSq]; simp [v, BraidClosure.mkR3]
            have hn0 : 0 ≤ ‖v‖ := norm_nonneg v
            nlinarith
          have hp : x + v ∈ D := hBall (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm)
          have hm : x - v ∈ D := hBall (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm)
          have hp2 := (hp 2).2; have hm2 := (hm 2).1
          simp [v, BraidClosure.mkR3] at hp2 hm2
          exact ⟨by linarith, by linarith⟩
      · exact interior_maximal hO_sub_D hOpen_O
    have hConv_O : Convex ℝ O := by
      intro x hx y hy α β hα hβ hαβ i
      have hxi := hx i; have hyi := hy i
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        simp [hβ1, hyi.1, hyi.2]
      · have hLo : lo i < α * x i + β * y i := by
          calc lo i = (α + β) * lo i := by rw [hαβ, one_mul]
            _ = α * lo i + β * lo i := by ring
            _ < α * x i + β * y i :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi.1 hα_pos)
                (mul_le_mul_of_nonneg_left (le_of_lt hyi.1) hβ)
        have hHi : α * x i + β * y i < hi i := by
          calc α * x i + β * y i
              < α * hi i + β * hi i :=
                add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi.2 hα_pos)
                  (mul_le_mul_of_nonneg_left (le_of_lt hyi.2) hβ)
            _ = (α + β) * hi i := by ring
            _ = hi i := by rw [hαβ, one_mul]
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using ⟨hLo, hHi⟩
    have hPreconn_intD : IsPreconnected (interior D) := by
      rw [hInt_D]; exact hConv_O.isPreconnected
    let m_box : R3 := (1 / 2 : ℝ) • (lo + hi)
    have hm_in_O : m_box ∈ O := by
      intro i
      have hi_lt := hlt i
      change lo i < (1 / 2 : ℝ) * (lo i + hi i) ∧ (1 / 2 : ℝ) * (lo i + hi i) < hi i
      exact ⟨by linarith, by linarith⟩
    obtain ⟨_, cells, ⟨hCells_int, _, hCells_eq⟩, hCells_aff⟩ := id hPA
    have hm_in_D : m_box ∈ closedBox3 lo hi := hO_sub_D hm_in_O
    rw [hCells_eq] at hm_in_D
    rcases hm_in_D with ⟨H₀, hH₀, _⟩
    obtain ⟨x₀, hx₀_int⟩ := hCells_int H₀ hH₀
    have hCell_sub_D : polyCellSet H₀ ⊆ D := by
      intro x hx; change x ∈ closedBox3 lo hi; rw [hCells_eq]; exact ⟨H₀, hH₀, hx⟩
    obtain ⟨r_b, hrb_pos, hBall_H₀⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
    have hBall_intD : Metric.ball x₀ r_b ⊆ interior D :=
      hBall_H₀.trans (interior_mono hCell_sub_D)
    obtain ⟨A₀, hEq_A₀⟩ := hCells_aff H₀ hH₀
    have hBall_sub_H₀ : Metric.ball x₀ r_b ⊆ polyCellSet H₀ :=
      hBall_H₀.trans interior_subset
    have hEq_ball0 : Set.EqOn h_tilde A₀ (Metric.ball x₀ r_b) :=
      hEq_A₀.mono hBall_sub_H₀
    have hInj_A0 : Function.Injective A₀.linear := by
      intro u w huw
      by_contra hne
      have hv_ne : u - w ≠ 0 := sub_ne_zero.mpr hne
      have hv_pos : 0 < ‖u - w‖ := norm_pos_iff.mpr hv_ne
      let t : ℝ := r_b / (2 * ‖u - w‖)
      have ht_pos : 0 < t := div_pos hrb_pos (by linarith)
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hLin0 : A₀.linear (u - w) = 0 := by rw [map_sub, huw, sub_self]
      have hx₀_mem : x₀ ∈ Metric.ball x₀ r_b := Metric.mem_ball_self hrb_pos
      have hxt_mem : x₀ + t • (u - w) ∈ Metric.ball x₀ r_b := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hv_ne_r : ‖u - w‖ ≠ 0 := ne_of_gt hv_pos
        have hcalc : t * ‖u - w‖ = r_b / 2 := by dsimp [t]; field_simp [hv_ne_r]
        linarith
      have hht_eq : h_tilde (x₀ + t • (u - w)) = h_tilde x₀ := by
        rw [hEq_ball0 hxt_mem, hEq_ball0 hx₀_mem, hAffAdd, map_smul, hLin0, smul_zero, zero_add]
      have hpt_eq : x₀ + t • (u - w) = x₀ := hInj_ht hht_eq
      have hsmul0 : t • (u - w) = 0 := add_left_cancel (hpt_eq.trans (add_zero x₀).symm)
      rcases smul_eq_zero.mp hsmul0 with ht0 | hv0
      · exact ht_ne ht0
      · exact hv_ne hv0
    have hDet_A0_ne : LinearMap.det A₀.linear ≠ 0 := by
      have hker : LinearMap.ker A₀.linear = ⊥ := LinearMap.ker_eq_bot.mpr hInj_A0
      have hunit : IsUnit A₀.linear := (LinearMap.isUnit_iff_ker_eq_bot A₀.linear).mpr hker
      exact (LinearMap.isUnit_det A₀.linear hunit).ne_zero
    let σ_ori : ℝ := if 0 < LinearMap.det A₀.linear then 1 else -1
    have hσ_ori : σ_ori = 1 ∨ σ_ori = -1 := by
      dsimp [σ_ori]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hDet_A0_pos : 0 < σ_ori * LinearMap.det A₀.linear := by
      dsimp [σ_ori]
      split_ifs with hpos
      · linarith
      · have hlt_det : LinearMap.det A₀.linear < 0 := lt_of_le_of_ne (not_lt.mp hpos) hDet_A0_ne
        linarith
    have hOri_D : HasOrientedPAOn σ_ori D h_tilde :=
      _hTK.2.2.2.1 σ_ori D h_tilde hσ_ori hPA hInj_ht.injOn hPreconn_intD
        ⟨x₀, r_b, hrb_pos, hBall_intD, A₀, hDet_A0_pos, hEq_ball0⟩
    obtain ⟨_, cells_ori, ⟨_, _, hCells_ori_eq⟩, hCells_ori_aff⟩ := hOri_D
    refine ⟨σ_ori, hσ_ori, ?_⟩
    intro U z₀ B hOpen_U hz₀U hBz₀_O hInv_U
    let W : Set R3 := (h_tilde ⁻¹' U) ∩ O
    have hOpen_W : IsOpen W := (hOpen_U.preimage hCont_ht).inter hOpen_O
    have hBz₀_W : B z₀ ∈ W := ⟨by change h_tilde (B z₀) ∈ U; rw [hInv_U z₀ hz₀U]; exact hz₀U, hBz₀_O⟩
    have hW_sub : W ⊆ {x : R3 | ∃ H ∈ cells_ori, x ∈ polyCellSet H} := by
      rw [← hCells_ori_eq]
      exact fun x hx => hO_sub_D hx.2
    obtain ⟨H_star, hH_star, x_star, hx_starW, hx_star_int⟩ :=
      hOpen_inter_int cells_ori W hOpen_W ⟨B z₀, hBz₀_W⟩ hW_sub
    obtain ⟨A_star, hDet_Astar, hEq_Astar⟩ := hCells_ori_aff H_star hH_star
    obtain ⟨r₁, hr₁_pos, hBall_star⟩ :=
      Metric.isOpen_iff.mp (hOpen_W.inter isOpen_interior) x_star ⟨hx_starW, hx_star_int⟩
    have hBA_ball : ∀ x ∈ Metric.ball x_star r₁, B (A_star x) = x := by
      intro x hx_ball
      obtain ⟨hxW, hx_intH⟩ := hBall_star hx_ball
      have hht_U : h_tilde x ∈ U := hxW.1
      have hBx : B (h_tilde x) = x := hInj_ht (hInv_U (h_tilde x) hht_U)
      rwa [hEq_Astar (interior_subset hx_intH)] at hBx
    have hComp_id : B.linear.comp A_star.linear = LinearMap.id := by
      apply LinearMap.ext; intro v
      let t : ℝ := r₁ / (2 * (‖v‖ + 1))
      have hdenom_pos : 0 < ‖v‖ + 1 := by linarith [norm_nonneg v]
      have ht_pos : 0 < t := div_pos hr₁_pos (by linarith)
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hx_mem0 : x_star ∈ Metric.ball x_star r₁ := Metric.mem_ball_self hr₁_pos
      have hx_mem1 : x_star + t • v ∈ Metric.ball x_star r₁ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hle : t * ‖v‖ ≤ t * (‖v‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht_pos)
        have hdenom_ne : ‖v‖ + 1 ≠ 0 := ne_of_gt hdenom_pos
        have heq : t * (‖v‖ + 1) = r₁ / 2 := by dsimp [t]; field_simp [hdenom_ne]
        linarith
      have hBA0 : B (A_star x_star) = x_star := hBA_ball x_star hx_mem0
      have hBA1 : B (A_star (x_star + t • v)) = x_star + t • v := hBA_ball _ hx_mem1
      have hsmul_eq : t • B.linear (A_star.linear v) = t • v := by
        have hcalc : x_star + t • B.linear (A_star.linear v) = x_star + t • v := by
          calc x_star + t • B.linear (A_star.linear v)
              = B.linear (t • A_star.linear v) + B (A_star x_star) := by
                  rw [map_smul, hBA0, add_comm]
            _ = B (A_star x_star + t • A_star.linear v) := (hAffAdd B (A_star x_star) _).symm
            _ = B (A_star (x_star + t • v)) := by
                  rw [← map_smul, add_comm (A_star x_star), ← hAffAdd A_star x_star]
            _ = x_star + t • v := hBA1
        exact add_left_cancel hcalc
      have hinv := congrArg (t⁻¹ • ·) hsmul_eq
      simpa [LinearMap.comp_apply, smul_smul, ht_ne] using hinv
    have hDet_prod : LinearMap.det B.linear * LinearMap.det A_star.linear = 1 := by
      rw [← LinearMap.det_comp, hComp_id, LinearMap.det_id]
    have hσ_sq : σ_ori * σ_ori = 1 := by rcases hσ_ori with h | h <;> rw [h] <;> ring
    have hProd_pos : (σ_ori * LinearMap.det B.linear) * (σ_ori * LinearMap.det A_star.linear) = 1 := by
      calc (σ_ori * LinearMap.det B.linear) * (σ_ori * LinearMap.det A_star.linear)
          = (σ_ori * σ_ori) * (LinearMap.det B.linear * LinearMap.det A_star.linear) := by ring
        _ = 1 := by rw [hσ_sq, hDet_prod, one_mul]
    nlinarith

  let lo_pos : R3 := BraidClosure.mkR3 (1 - η) (-B_box) (-B_box)
  let hi_pos : R3 := BraidClosure.mkR3 1 B_box B_box
  let lo_neg : R3 := BraidClosure.mkR3 (-1) (-B_box) (-B_box)
  let hi_neg : R3 := BraidClosure.mkR3 (-(1 - η)) B_box B_box
  have hlt_pos : ∀ i : Fin 3, lo_pos i < hi_pos i := by
    intro i; fin_cases i <;> simp [lo_pos, hi_pos, BraidClosure.mkR3] <;> linarith
  have hlt_neg : ∀ i : Fin 3, lo_neg i < hi_neg i := by
    intro i; fin_cases i <;> simp [lo_neg, hi_neg, BraidClosure.mkR3] <;> linarith
  obtain ⟨σ_pos, hσ_pos, hDet_pos⟩ := hCollarOri lo_pos hi_pos hlt_pos hPA_pos
  obtain ⟨σ_neg, hσ_neg, hDet_neg⟩ := hCollarOri lo_neg hi_neg hlt_neg hPA_neg

  
  have hNe_Y : Y_m.Nonempty := by
    let x_ring : R3 := BraidClosure.mkR3 0 (p.1 + r₀) p.2
    have hmem : h_tilde x_ring ∈ interior Y_m := by
      apply hRing_in_Y
      refine ⟨x_ring, ⟨?_, ?_, ?_⟩, rfl⟩
      · change |(0 : ℝ)| ≤ c₁ + 2 * δ_x
        rw [abs_zero]; dsimp [c₁, δ_x]; linarith
      · change r₀ - 2 * δ_r ≤ max (|p.1 + r₀ - p.1|) (|p.2 - p.2|)
        rw [add_sub_cancel_left, sub_self, abs_zero, abs_of_pos hr₀_pos, max_eq_left (le_of_lt hr₀_pos)]
        linarith
      · change max (|p.1 + r₀ - p.1|) (|p.2 - p.2|) ≤ r₀ + 2 * δ_r
        rw [add_sub_cancel_left, sub_self, abs_zero, abs_of_pos hr₀_pos, max_eq_left (le_of_lt hr₀_pos)]
        linarith
    exact ⟨h_tilde x_ring, interior_subset hmem⟩

  obtain ⟨z_max, _, hz_max⟩ := hComp_Y.exists_isMaxOn hNe_Y continuous_norm.continuousOn
  have hz_max_le : ∀ z ∈ Y_m, ‖z‖ ≤ ‖z_max‖ := isMaxOn_iff.mp hz_max
  let R_box : ℝ := ‖z_max‖ + 1
  have hR_pos : 0 < R_box := by dsimp [R_box]; linarith [norm_nonneg z_max]
  have hYm_cube : Y_m ⊆ openCube3 R_box := by
    intro z hz i
    have hcoord : |z i| ≤ ‖z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    have hle := hz_max_le z hz
    dsimp [R_box]; linarith
  have hWamb_cube : W_amb ⊆ openCube3 R_box := fun z hz => hYm_cube hz.1

  have hRho_err : ∀ z ∈ Y_m,
      |ρ_init z - max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|)| < δ_r / 64 := by
    intro z hzY
    have hd1 : |Φ_init z 1 - h_tilde_inv z 1| < δ_r / 64 :=
      lt_of_lt_of_le (hΦ_err z hzY 1) (min_le_right _ _)
    have hd2 : |Φ_init z 2 - h_tilde_inv z 2| < δ_r / 64 :=
      lt_of_lt_of_le (hΦ_err z hzY 2) (min_le_right _ _)
    have ha1 : |(|Φ_init z 1 - p.1| - |h_tilde_inv z 1 - p.1|)| < δ_r / 64 := by
      refine lt_of_le_of_lt ?_ hd1
      calc |(|Φ_init z 1 - p.1| - |h_tilde_inv z 1 - p.1|)|
          ≤ |(Φ_init z 1 - p.1) - (h_tilde_inv z 1 - p.1)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |Φ_init z 1 - h_tilde_inv z 1| := by ring_nf
    have ha2 : |(|Φ_init z 2 - p.2| - |h_tilde_inv z 2 - p.2|)| < δ_r / 64 := by
      refine lt_of_le_of_lt ?_ hd2
      calc |(|Φ_init z 2 - p.2| - |h_tilde_inv z 2 - p.2|)|
          ≤ |(Φ_init z 2 - p.2) - (h_tilde_inv z 2 - p.2)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |Φ_init z 2 - h_tilde_inv z 2| := by ring_nf
    rcases abs_lt.mp ha1 with ⟨h1lo, h1hi⟩
    rcases abs_lt.mp ha2 with ⟨h2lo, h2hi⟩
    dsimp only [ρ_init]; rw [abs_lt]; refine ⟨?_, ?_⟩
    · have hm_le : max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|) <
          max (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|) + δ_r / 64 :=
        max_lt (by linarith [le_max_left (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|)])
               (by linarith [le_max_right (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|)])
      linarith
    · have hm_hi : max (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|) <
          max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|) + δ_r / 64 :=
        max_lt (by linarith [le_max_left (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|)])
               (by linarith [le_max_right (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|)])
      linarith

  have hWamb_intY : W_amb ⊆ interior Y_m := by
    rintro z ⟨hzY, hz0_le, hzρ_le⟩
    rcases hSub_Y hzY with ⟨x, _, rfl⟩
    have hx_inv : h_tilde_inv (h_tilde x) = x := hLeft_ht x
    have hd0 : |Φ_init (h_tilde x) 0 - x 0| < δ_x / 64 := by
      have h := lt_of_lt_of_le (hΦ_err (h_tilde x) hzY 0) (min_le_left _ _)
      rwa [hx_inv] at h
    have hdρ : |ρ_init (h_tilde x) - max (|x 1 - p.1|) (|x 2 - p.2|)| < δ_r / 64 := by
      have h := hRho_err (h_tilde x) hzY
      rwa [hx_inv] at h
    have hx0_bound : |x 0| ≤ c₁ + 2 * δ_x := by
      have htri : |x 0| ≤ |Φ_init (h_tilde x) 0| + |Φ_init (h_tilde x) 0 - x 0| := by
        calc |x 0| = |Φ_init (h_tilde x) 0 - (Φ_init (h_tilde x) 0 - x 0)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      dsimp [c_slice, c₁, δ_x] at hz0_le hd0 ⊢; linarith
    rcases abs_le.mp hzρ_le with ⟨hρ_lo, hρ_hi⟩
    rcases abs_lt.mp hdρ with ⟨hdρ_lo, hdρ_hi⟩
    apply hRing_in_Y
    exact ⟨x, ⟨hx0_bound, by linarith, by linarith⟩, rfl⟩

  have hCol_z : ∀ z ∈ W_amb, c_slice - (1 / 4 : ℝ) * δ_x ≤ |Φ_init z 0| →
      Φ_init z = h_tilde_inv z ∧ h_tilde (h_tilde_inv z) = z := by
    rintro z ⟨hzY, hz0_le, hzρ_le⟩ hz0_ge
    rcases hSub_Y hzY with ⟨x, _, rfl⟩
    have hx_inv : h_tilde_inv (h_tilde x) = x := hLeft_ht x
    have hd0 : |Φ_init (h_tilde x) 0 - x 0| < δ_x / 64 := by
      have h := lt_of_lt_of_le (hΦ_err (h_tilde x) hzY 0) (min_le_left _ _)
      rwa [hx_inv] at h
    have hdρ : |ρ_init (h_tilde x) - max (|x 1 - p.1|) (|x 2 - p.2|)| < δ_r / 64 := by
      have h := hRho_err (h_tilde x) hzY
      rwa [hx_inv] at h
    have hx0_lo : c₁ - 3 * δ_x ≤ |x 0| := by
      have htri : |Φ_init (h_tilde x) 0| ≤ |x 0| + |Φ_init (h_tilde x) 0 - x 0| := by
        calc |Φ_init (h_tilde x) 0| = |x 0 + (Φ_init (h_tilde x) 0 - x 0)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      dsimp [c_slice, c₁, δ_x] at hz0_ge hd0 ⊢; linarith
    have hx0_hi : |x 0| ≤ c₁ + 2 * δ_x := by
      have htri : |x 0| ≤ |Φ_init (h_tilde x) 0| + |Φ_init (h_tilde x) 0 - x 0| := by
        calc |x 0| = |Φ_init (h_tilde x) 0 - (Φ_init (h_tilde x) 0 - x 0)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      dsimp [c_slice, c₁, δ_x] at hz0_le hd0 ⊢; linarith
    rcases abs_le.mp hzρ_le with ⟨hρ_lo, hρ_hi⟩
    rcases abs_lt.mp hdρ with ⟨hdρ_lo, hdρ_hi⟩
    have hΦx : Φ_init (h_tilde x) = x :=
      hΦ_col x hx0_lo hx0_hi (by linarith) (by linarith)
    rw [hx_inv, hΦx]
    exact ⟨rfl, rfl⟩

  have hCol_x : ∀ x : R3, |x 0| ≤ c_slice + (1 / 8 : ℝ) * δ_x →
      |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ (3 / 4 : ℝ) * δ_r →
      c_slice - (1 / 4 : ℝ) * δ_x ≤ |x 0| →
      h_tilde x ∈ W_amb ∧ Φ_init (h_tilde x) = x := by
    intro x hx0_hi hxm_le hx0_lo
    rcases abs_le.mp hxm_le with ⟨hm_lo, hm_hi⟩
    have hx0_lo' : c₁ - 3 * δ_x ≤ |x 0| := by dsimp [c_slice, c₁, δ_x] at hx0_lo ⊢; linarith
    have hx0_hi' : |x 0| ≤ c₁ + 2 * δ_x := by dsimp [c_slice, c₁, δ_x] at hx0_hi ⊢; linarith
    have hzY : h_tilde x ∈ Y_m :=
      interior_subset (hRing_in_Y ⟨x, ⟨hx0_hi', by linarith, by linarith⟩, rfl⟩)
    have hΦx : Φ_init (h_tilde x) = x :=
      hΦ_col x hx0_lo' hx0_hi' (by linarith) (by linarith)
    refine ⟨⟨hzY, ?_, ?_⟩, hΦx⟩
    · rw [hΦx]; exact hx0_hi
    · dsimp [ρ_init]; rw [hΦx]; exact hxm_le

  have hLat_bound : ∀ z ∈ W_amb, |Φ_init z 1| < B_box ∧ |Φ_init z 2| < B_box := by
    rintro z ⟨_, _, hzρ_le⟩
    have hρ_hi : ρ_init z ≤ r₀ + (3 / 4 : ℝ) * δ_r := by linarith [(abs_le.mp hzρ_le).2]
    have hd1 : |Φ_init z 1 - p.1| ≤ ρ_init z := le_max_left _ _
    have hd2 : |Φ_init z 2 - p.2| ≤ ρ_init z := le_max_right _ _
    have htri1 : |Φ_init z 1| ≤ |Φ_init z 1 - p.1| + |p.1| := by
      calc |Φ_init z 1| = |(Φ_init z 1 - p.1) + p.1| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have htri2 : |Φ_init z 2| ≤ |Φ_init z 2 - p.2| + |p.2| := by
      calc |Φ_init z 2| = |(Φ_init z 2 - p.2) + p.2| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    exact ⟨by linarith [abs_nonneg p.2], by linarith [abs_nonneg p.1]⟩

  have hBox_pos : ∀ z ∈ W_amb, c_slice - (1 / 4 : ℝ) * δ_x ≤ Φ_init z 0 →
      Φ_init z ∈ openBox3 lo_pos hi_pos := by
    intro z hzW hz0_ge i
    obtain ⟨hb1, hb2⟩ := hLat_bound z hzW
    rcases abs_lt.mp hb1 with ⟨h1lo, h1hi⟩
    rcases abs_lt.mp hb2 with ⟨h2lo, h2hi⟩
    have hz0_hi : Φ_init z 0 ≤ c_slice + (1 / 8 : ℝ) * δ_x :=
      le_trans (le_abs_self _) hzW.2.1
    fin_cases i
    · change lo_pos 0 < Φ_init z 0 ∧ Φ_init z 0 < hi_pos 0
      simp only [lo_pos, hi_pos, BraidClosure.mkR3]
      exact ⟨by dsimp [c_slice, c₁, δ_x] at hz0_ge ⊢; linarith,
             by dsimp [c_slice, c₁, δ_x] at hz0_hi ⊢; linarith⟩
    · simpa [lo_pos, hi_pos, BraidClosure.mkR3] using ⟨h1lo, h1hi⟩
    · simpa [lo_pos, hi_pos, BraidClosure.mkR3] using ⟨h2lo, h2hi⟩

  have hBox_neg : ∀ z ∈ W_amb, Φ_init z 0 ≤ -(c_slice - (1 / 4 : ℝ) * δ_x) →
      Φ_init z ∈ openBox3 lo_neg hi_neg := by
    intro z hzW hz0_le i
    obtain ⟨hb1, hb2⟩ := hLat_bound z hzW
    rcases abs_lt.mp hb1 with ⟨h1lo, h1hi⟩
    rcases abs_lt.mp hb2 with ⟨h2lo, h2hi⟩
    have hz0_lo : -(c_slice + (1 / 8 : ℝ) * δ_x) ≤ Φ_init z 0 :=
      (abs_le.mp hzW.2.1).1
    fin_cases i
    · change lo_neg 0 < Φ_init z 0 ∧ Φ_init z 0 < hi_neg 0
      simp only [lo_neg, hi_neg, BraidClosure.mkR3]
      exact ⟨by dsimp [c_slice, c₁, δ_x] at hz0_lo ⊢; linarith,
             by dsimp [c_slice, c₁, δ_x] at hz0_le ⊢; linarith⟩
    · simpa [lo_neg, hi_neg, BraidClosure.mkR3] using ⟨h1lo, h1hi⟩
    · simpa [lo_neg, hi_neg, BraidClosure.mkR3] using ⟨h2lo, h2hi⟩

  let G_amb : Set R3 := {w : R3 | w ∈ interior Y_m ∧ w ∈ openCube3 R_box ∧
    |Φ_init w 0| < c_slice + (1 / 8 : ℝ) * δ_x ∧ |ρ_init w - r₀| < (3 / 4 : ℝ) * δ_r}
  let G_int : Set R3 := {w : R3 | w ∈ interior Y_m ∧ w ∈ openCube3 R_box ∧
    |Φ_init w 0| < c_slice ∧ |ρ_init w - r₀| < (1 / 2 : ℝ) * δ_r}

  have hSlice_clos : ∀ z ∈ Y_m, |Φ_init z 0| ≤ c_slice → |ρ_init z - r₀| < (1 / 2 : ℝ) * δ_r →
      z ∈ closure G_int := by
    intro z hzY hz0_le hzρ_lt
    have hzW : z ∈ W_amb := ⟨hzY, by linarith, by linarith⟩
    rcases lt_or_eq_of_le hz0_le with hz0_lt | hz0_eq
    · exact subset_closure ⟨hWamb_intY hzW, hWamb_cube hzW, hz0_lt, hzρ_lt⟩
    · obtain ⟨hΦ_eq_inv, hht_inv⟩ := hCol_z z hzW (by linarith)
      let x : R3 := h_tilde_inv z
      have hzx : h_tilde x = z := hht_inv
      have hΦz : Φ_init z = x := hΦ_eq_inv
      have hx0_abs : |x 0| = c_slice := by rwa [← hΦz]
      have hxm_eq : max (|x 1 - p.1|) (|x 2 - p.2|) = ρ_init z := by
        dsimp [ρ_init]; rw [hΦz]
      rw [Metric.mem_closure_iff]
      intro ε hε_pos
      obtain ⟨δ_c, hδc_pos, hCont_at⟩ :=
        Metric.continuousAt_iff.mp hCont_ht.continuousAt ε hε_pos
      let s : ℝ := min (δ_x / 8) (δ_c / 2)
      have hs_pos : 0 < s := lt_min (by linarith) (by linarith)
      have hs_le_dx : s ≤ δ_x / 8 := min_le_left _ _
      have hs_lt_dc : s < δ_c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hs_lt_cs : s < c_slice := by
        dsimp [c_slice, c₁, δ_x] at hs_le_dx ⊢; linarith
      let x' : R3 := BraidClosure.mkR3 (if 0 ≤ x 0 then x 0 - s else x 0 + s) (x 1) (x 2)
      have hx'1 : x' 1 = x 1 := rfl
      have hx'2 : x' 2 = x 2 := rfl
      have hx'0_diff : |x' 0 - x 0| = s := by
        change |(if 0 ≤ x 0 then x 0 - s else x 0 + s) - x 0| = s
        split_ifs
        · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs_pos]
        · rw [add_sub_cancel_left, abs_of_pos hs_pos]
      have hdist_x' : dist x' x < δ_c := by
        rw [dist_eq_norm]
        have hsq : ‖x' - x‖ ^ 2 = s ^ 2 := by
          rw [hNormSq]
          have h0 : (x' - x) 0 = x' 0 - x 0 := rfl
          have h1 : (x' - x) 1 = 0 := by change x' 1 - x 1 = 0; rw [hx'1, sub_self]
          have h2 : (x' - x) 2 = 0 := by change x' 2 - x 2 = 0; rw [hx'2, sub_self]
          rw [h0, h1, h2, ← sq_abs (x' 0 - x 0), hx'0_diff]
          ring
        have hn0 : 0 ≤ ‖x' - x‖ := norm_nonneg _
        nlinarith
      have hx'0_abs : |x' 0| = c_slice - s := by
        change |if 0 ≤ x 0 then x 0 - s else x 0 + s| = c_slice - s
        split_ifs with hx0_nn
        · have hx0_val : x 0 = c_slice := by rwa [abs_of_nonneg hx0_nn] at hx0_abs
          rw [hx0_val, abs_of_pos (by linarith)]
        · have hx0_neg : x 0 < 0 := not_le.mp hx0_nn
          have hx0_val : x 0 = -c_slice := by
            have h := hx0_abs; rw [abs_of_neg hx0_neg] at h; linarith
          rw [hx0_val, abs_of_neg (by linarith)]
          ring
      have hx'm_eq : max (|x' 1 - p.1|) (|x' 2 - p.2|) = ρ_init z := by
        rw [hx'1, hx'2, hxm_eq]
      obtain ⟨hw_W, hΦ_w⟩ := hCol_x x'
        (by rw [hx'0_abs]; linarith)
        (by rw [hx'm_eq]; linarith)
        (by rw [hx'0_abs]; linarith)
      refine ⟨h_tilde x', ⟨hWamb_intY hw_W, hWamb_cube hw_W, ?_, ?_⟩, ?_⟩
      · rw [hΦ_w, hx'0_abs]; linarith
      · dsimp [ρ_init]; rw [hΦ_w, hx'm_eq]; exact hzρ_lt
      · rw [dist_comm, ← hzx]; exact hCont_at hdist_x'

  
  obtain ⟨hCont_Φ0, cells_0, ⟨_, _, hUniv_0⟩, hAff_0⟩ := hGPA_Φ 0
  obtain ⟨hCont_Φ1, cells_1, ⟨_, _, hUniv_1⟩, hAff_1⟩ := hGPA_Φ 1
  obtain ⟨hCont_Φ2, cells_2, ⟨_, _, hUniv_2⟩, hAff_2⟩ := hGPA_Φ 2
  obtain ⟨hCont_ρ, cells_ρ, ⟨_, _, hUniv_ρ⟩, hAff_ρ⟩ := hGPA_ρ

  let wd_0 : PolyCell3 → R3 × ℝ := fun H =>
    if h : H ∈ cells_0 then
      (Classical.choose (hAff_0 H h), Classical.choose (Classical.choose_spec (hAff_0 H h)))
    else (0, 0)
  let wd_1 : PolyCell3 → R3 × ℝ := fun H =>
    if h : H ∈ cells_1 then
      (Classical.choose (hAff_1 H h), Classical.choose (Classical.choose_spec (hAff_1 H h)))
    else (0, 0)
  let wd_2 : PolyCell3 → R3 × ℝ := fun H =>
    if h : H ∈ cells_2 then
      (Classical.choose (hAff_2 H h), Classical.choose (Classical.choose_spec (hAff_2 H h)))
    else (0, 0)
  let wd_ρ : PolyCell3 → R3 × ℝ := fun H =>
    if h : H ∈ cells_ρ then
      (Classical.choose (hAff_ρ H h), Classical.choose (Classical.choose_spec (hAff_ρ H h)))
    else (0, 0)

  have hEq_0 : ∀ H ∈ cells_0, ∀ z ∈ polyCellSet H, Φ_init z 0 = inner ℝ (wd_0 H).1 z + (wd_0 H).2 := by
    intro H hH z hz; dsimp only [wd_0]; simp only [hH, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hAff_0 H hH)) z hz
  have hEq_1 : ∀ H ∈ cells_1, ∀ z ∈ polyCellSet H, Φ_init z 1 = inner ℝ (wd_1 H).1 z + (wd_1 H).2 := by
    intro H hH z hz; dsimp only [wd_1]; simp only [hH, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hAff_1 H hH)) z hz
  have hEq_2 : ∀ H ∈ cells_2, ∀ z ∈ polyCellSet H, Φ_init z 2 = inner ℝ (wd_2 H).1 z + (wd_2 H).2 := by
    intro H hH z hz; dsimp only [wd_2]; simp only [hH, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hAff_2 H hH)) z hz
  have hEq_ρ : ∀ H ∈ cells_ρ, ∀ z ∈ polyCellSet H, ρ_init z = inner ℝ (wd_ρ H).1 z + (wd_ρ H).2 := by
    intro H hH z hz; dsimp only [wd_ρ]; simp only [hH, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hAff_ρ H hH)) z hz

  let planes_cells : List (R3 × ℝ) :=
    cells_Ym.flatten ++ cells_0.flatten ++ cells_1.flatten ++ cells_2.flatten ++ cells_ρ.flatten
  let L_x : List ℝ :=
    [c_slice + (1 / 8 : ℝ) * δ_x, -(c_slice + (1 / 8 : ℝ) * δ_x),
     c_slice, -c_slice,
     c_slice - (1 / 4 : ℝ) * δ_x, -(c_slice - (1 / 4 : ℝ) * δ_x)]
  let planes_x : List (R3 × ℝ) :=
    cells_0.flatMap (fun H => L_x.map (fun t => ((wd_0 H).1, t - (wd_0 H).2)))
  let L_r : List ℝ :=
    [r₀ - (3 / 4 : ℝ) * δ_r, r₀ + (3 / 4 : ℝ) * δ_r,
     r₀ - (1 / 2 : ℝ) * δ_r, r₀ + (1 / 2 : ℝ) * δ_r]
  let planes_r : List (R3 × ℝ) :=
    cells_ρ.flatMap (fun H => L_r.map (fun s => ((wd_ρ H).1, s - (wd_ρ H).2)))
  let planes_miter : List (R3 × ℝ) :=
    cells_1.flatMap (fun H₁ =>
      cells_2.flatMap (fun H₂ =>
        [((wd_1 H₁).1 - (wd_2 H₂).1, (p.1 - p.2) - ((wd_1 H₁).2 - (wd_2 H₂).2)),
         ((wd_1 H₁).1 + (wd_2 H₂).1, (p.1 + p.2) - ((wd_1 H₁).2 + (wd_2 H₂).2))]))
  let rawPlanes : List (R3 × ℝ) :=
    planes_cells ++ planes_x ++ planes_r ++ planes_miter
  let planes : List (R3 × ℝ) :=
    rawPlanes.filter (fun q => decide (q.1 ≠ 0))
  let ch := pullbackSignChamber R_box planes

  have hPlanes_nz : ∀ q ∈ planes, q.1 ≠ 0 := by
    intro q hq
    simp only [planes, List.mem_filter, decide_eq_true_eq] at hq
    exact hq.2

  have hAllBool : ∀ n : ℕ,
      (allBoolLists n).Nodup ∧ ∀ σ : List Bool, σ ∈ allBoolLists n ↔ σ.length = n := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [allBoolLists], ?_⟩
      intro σ; simp [allBoolLists, List.length_eq_zero_iff]
    | succ k ih =>
      obtain ⟨hNd, hMem⟩ := ih
      refine ⟨?_, ?_⟩
      · dsimp [allBoolLists]
        refine List.Nodup.append
          (hNd.map (fun _ _ h => (List.cons.inj h).2))
          (hNd.map (fun _ _ h => (List.cons.inj h).2)) ?_
        intro l hl1 hl2
        rcases List.mem_map.mp hl1 with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hl2 with ⟨_, _, hEq⟩
        cases hEq
      · intro σ
        cases σ with
        | nil => simp [allBoolLists]
        | cons b bs => cases b <;> simp [allBoolLists, hMem]

  have hRaw_dichot : ∀ q ∈ rawPlanes, ∀ σ : List Bool, σ.length = planes.length →
      (∀ z ∈ polyCellSet (ch σ), inner ℝ q.1 z ≤ q.2) ∨
      (∀ z ∈ polyCellSet (ch σ), q.2 ≤ inner ℝ q.1 z) := by
    intro q hq σ hlen
    by_cases hq0 : q.1 = 0
    · rcases le_total 0 q.2 with hpos | hneg
      · exact Or.inl (fun z _ => by rw [hq0, inner_zero_left]; exact hpos)
      · exact Or.inr (fun z _ => by rw [hq0, inner_zero_left]; exact hneg)
    · have hq_in : q ∈ planes := by
        simp only [planes, List.mem_filter, decide_eq_true_eq]
        exact ⟨hq, hq0⟩
      obtain ⟨k, hk, hqk⟩ := List.mem_iff_getElem.mp hq_in
      let zL := List.zipWith (fun r (b : Bool) => if b then r else (-r.1, -r.2)) planes σ
      have hk_zL : k < zL.length := by simp [zL, hlen, hk]
      have hk_σ : k < σ.length := hlen.symm ▸ hk
      have hzL_mem : zL[k]'hk_zL ∈ ch σ :=
        List.mem_append_right _ (List.getElem_mem hk_zL)
      have hzL_eq : zL[k]'hk_zL = (if σ[k]'hk_σ then q else (-q.1, -q.2)) := by
        simp [zL, List.getElem_zipWith, hqk]
      rw [hzL_eq] at hzL_mem
      cases hb : σ[k]'hk_σ
      · rw [hb] at hzL_mem
        right; intro z hz
        have hle := hz (-q.1, -q.2) hzL_mem
        dsimp at hle; rw [inner_neg_left] at hle; linarith
      · rw [hb] at hzL_mem
        left; intro z hz
        exact hz q hzL_mem

  have hRefine : ∀ (σ : List Bool) (V : Set R3) (cells : List PolyCell3),
      σ.length = planes.length →
      IsOpen V →
      (V ∩ interior (polyCellSet (ch σ))).Nonempty →
      V ⊆ {z : R3 | ∃ H ∈ cells, z ∈ polyCellSet H} →
      (∀ H ∈ cells, ∀ q ∈ H, q ∈ rawPlanes) →
      ∃ H ∈ cells, polyCellSet (ch σ) ⊆ polyCellSet H := by
    intro σ V cells hlen hOpen_V hNe_V hSub_V hInRaw
    let W : Set R3 := V ∩ interior (polyCellSet (ch σ))
    have hOpen_W : IsOpen W := hOpen_V.inter isOpen_interior
    have hSub_W : W ⊆ {z : R3 | ∃ H ∈ cells, z ∈ polyCellSet H} := fun z hz => hSub_V hz.1
    obtain ⟨H, hH, z_star, hz_starW, hz_starH⟩ := hOpen_inter_int cells W hOpen_W hNe_V hSub_W
    refine ⟨H, hH, ?_⟩
    intro z hz q hq
    rcases hRaw_dichot q (hInRaw H hH q hq) σ hlen with hle | hge
    · exact hle z hz
    · by_cases hq0 : q.1 = 0
      · have h0_le : 0 ≤ q.2 := by
          have h := interior_subset hz_starH q hq
          rwa [hq0, inner_zero_left] at h
        rw [hq0, inner_zero_left]; exact h0_le
      · exfalso
        have hq_norm_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr hq0
        have hq_inner_pos : 0 < inner ℝ q.1 q.1 := by
          rcases lt_or_eq_of_le (real_inner_self_nonneg (x := q.1)) with hpos | hzero
          · exact hpos
          · exact absurd (inner_self_eq_zero.mp hzero.symm) hq0
        obtain ⟨ε, hε_pos, hBall⟩ :=
          Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_interior) z_star ⟨hz_starW.2, hz_starH⟩
        let t : ℝ := ε / (2 * ‖q.1‖)
        have ht_pos : 0 < t := div_pos hε_pos (by linarith)
        have hz'_ball : z_star + t • q.1 ∈ Metric.ball z_star ε := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hqn_ne : ‖q.1‖ ≠ 0 := ne_of_gt hq_norm_pos
          have heq : t * ‖q.1‖ = ε / 2 := by dsimp [t]; field_simp [hqn_ne]
          linarith
        have hz'_H : z_star + t • q.1 ∈ polyCellSet H := interior_subset (hBall hz'_ball).2
        have hle_z' : inner ℝ q.1 (z_star + t • q.1) ≤ q.2 := hz'_H q hq
        rw [inner_add_right, inner_smul_right] at hle_z'
        have hge_zs : q.2 ≤ inner ℝ q.1 z_star := hge z_star (interior_subset hz_starW.2)
        have htq_pos : 0 < t * inner ℝ q.1 q.1 := mul_pos ht_pos hq_inner_pos
        linarith

  have hCube_planes_mem : ∀ x ∈ openCube3 R_box, ∀ q ∈ pullbackCubePlanes R_box, inner ℝ q.1 x ≤ q.2 := by
    intro x hx q hq
    rcases abs_lt.mp (hx 0) with ⟨hx0a, hx0b⟩
    rcases abs_lt.mp (hx 1) with ⟨hx1a, hx1b⟩
    rcases abs_lt.mp (hx 2) with ⟨hx2a, hx2b⟩
    simp only [pullbackCubePlanes, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      { dsimp; rw [hInnerMk]; linarith }

  have hCover_G : ∀ G : Set R3, IsOpen G → G ⊆ openCube3 R_box →
      closure G ⊆ {w : R3 | ∃ σ ∈ allBoolLists planes.length,
        (G ∩ interior (polyCellSet (ch σ))).Nonempty ∧ w ∈ polyCellSet (ch σ)} := by
    intro G hOpen_G hG_cube
    let L_G : List (List Bool) :=
      (allBoolLists planes.length).filter (fun σ =>
        decide ((G ∩ interior (polyCellSet (ch σ))).Nonempty))
    let K_G : Set R3 := {w : R3 | ∃ H ∈ L_G.map ch, w ∈ polyCellSet H}
    have hKG_eq : K_G = {w : R3 | ∃ σ ∈ allBoolLists planes.length,
        (G ∩ interior (polyCellSet (ch σ))).Nonempty ∧ w ∈ polyCellSet (ch σ)} := by
      ext w; simp only [K_G, L_G, Set.mem_ofPred_eq, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨σ, ⟨hσ_all, hσ_ne⟩, rfl⟩, hw⟩
        exact ⟨σ, hσ_all, hσ_ne, hw⟩
      · rintro ⟨σ, hσ_all, hσ_ne, hw⟩
        exact ⟨ch σ, ⟨σ, ⟨hσ_all, hσ_ne⟩, rfl⟩, hw⟩
    rw [← hKG_eq]
    have hClosed_KG : IsClosed K_G := hClosed_union (L_G.map ch)
    refine closure_minimal ?_ hClosed_KG
    by_contra hNotSub
    rw [Set.not_subset] at hNotSub
    obtain ⟨w₀, hw₀G, hw₀_not⟩ := hNotSub
    let W : Set R3 := G \ K_G
    have hOpen_W : IsOpen W := hOpen_G.sdiff hClosed_KG
    have hW_sub_all : W ⊆ {x : R3 | ∃ H ∈ (allBoolLists planes.length).map ch, x ∈ polyCellSet H} := by
      intro x hxW
      let σ_x : List Bool :=
        planes.map (fun q => decide (inner ℝ q.1 x ≤ q.2))
      have hσx_len : σ_x.length = planes.length := List.length_map _
      have hσx_mem : σ_x ∈ allBoolLists planes.length := (hAllBool planes.length).2 σ_x |>.mpr hσx_len
      refine ⟨ch σ_x, List.mem_map.mpr ⟨σ_x, hσx_mem, rfl⟩, ?_⟩
      intro r hr
      rcases List.mem_append.mp hr with hr_cube | hr_zip
      · exact hCube_planes_mem x (hG_cube hxW.1) r hr_cube
      · obtain ⟨k, hk, hrk⟩ := List.mem_iff_getElem.mp hr_zip
        have hk_p : k < planes.length := by
          simp only [List.length_zipWith, hσx_len, min_self] at hk; exact hk
        have hrk' : (if decide (inner ℝ (planes[k]'hk_p).1 x ≤ (planes[k]'hk_p).2)
            then planes[k]'hk_p
            else (-(planes[k]'hk_p).1, -(planes[k]'hk_p).2)) = r := by
          simpa [σ_x, List.getElem_zipWith] using hrk
        rw [← hrk']
        by_cases hle : inner ℝ (planes[k]'hk_p).1 x ≤ (planes[k]'hk_p).2
        · simp [hle]
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [inner_neg_left]; linarith
    obtain ⟨H_star, hH_star, x_star, hx_starW, hx_star_int⟩ :=
      hOpen_inter_int ((allBoolLists planes.length).map ch) W hOpen_W ⟨w₀, hw₀G, hw₀_not⟩ hW_sub_all
    rcases List.mem_map.mp hH_star with ⟨σ_star, hσ_star_all, rfl⟩
    have hx_star_LG : σ_star ∈ L_G := by
      refine List.mem_filter.mpr ⟨hσ_star_all, decide_eq_true ⟨x_star, hx_starW.1, hx_star_int⟩⟩
    have hx_star_KG : x_star ∈ K_G :=
      ⟨ch σ_star, List.mem_map.mpr ⟨σ_star, hx_star_LG, rfl⟩, interior_subset hx_star_int⟩
    exact hx_starW.2 hx_star_KG

  
  have hYm_in_raw : ∀ H ∈ cells_Ym, ∀ q ∈ H, q ∈ rawPlanes := by
    intro H hH q hq
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_flatten.mpr ⟨H, hH, hq⟩)))))))
  have h0_in_raw : ∀ H ∈ cells_0, ∀ q ∈ H, q ∈ rawPlanes := by
    intro H hH q hq
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatten.mpr ⟨H, hH, hq⟩)))))))
  have h1_in_raw : ∀ H ∈ cells_1, ∀ q ∈ H, q ∈ rawPlanes := by
    intro H hH q hq
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatten.mpr ⟨H, hH, hq⟩))))))
  have h2_in_raw : ∀ H ∈ cells_2, ∀ q ∈ H, q ∈ rawPlanes := by
    intro H hH q hq
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨H, hH, hq⟩)))))
  have hρ_in_raw : ∀ H ∈ cells_ρ, ∀ q ∈ H, q ∈ rawPlanes := by
    intro H hH q hq
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatten.mpr ⟨H, hH, hq⟩))))

  let mkAff3 : R3 → ℝ → R3 → ℝ → R3 → ℝ → (R3 →ᵃ[ℝ] R3) :=
    fun w₀ d₀ w₁ d₁ w₂ d₂ => {
      toFun := fun z => BraidClosure.mkR3 (inner ℝ w₀ z + d₀) (inner ℝ w₁ z + d₁) (inner ℝ w₂ z + d₂)
      linear := {
        toFun := fun v => BraidClosure.mkR3 (inner ℝ w₀ v) (inner ℝ w₁ v) (inner ℝ w₂ v)
        map_add' := fun u v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right]
        map_smul' := fun r v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_smul_right]
      }
      map_vadd' := fun z v => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right] <;> ring
    }
  let mkAff1 : R3 → ℝ → (R3 →ᵃ[ℝ] ℝ) :=
    fun w d => {
      toFun := fun z => inner ℝ w z + d
      linear := (innerSL ℝ w).toLinearMap
      map_vadd' := fun z v => by simp [inner_add_right]; ring
    }

  have hFullChamberProps : ∀ σ : List Bool,
      σ.length = planes.length →
      (interior (polyCellSet (ch σ))).Nonempty →
      (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_init B (polyCellSet (ch σ))) ∧
      (∃ r_aff : R3 →ᵃ[ℝ] ℝ, Set.EqOn ρ_init r_aff (polyCellSet (ch σ))) ∧
      (∀ t ∈ L_x,
        (∀ z ∈ polyCellSet (ch σ), Φ_init z 0 ≤ t) ∨
        (∀ z ∈ polyCellSet (ch σ), t ≤ Φ_init z 0)) ∧
      (∀ s ∈ L_r,
        (∀ z ∈ polyCellSet (ch σ), ρ_init z ≤ s) ∨
        (∀ z ∈ polyCellSet (ch σ), s ≤ ρ_init z)) ∧
      ((∀ z ∈ polyCellSet (ch σ), Φ_init z 1 - p.1 ≤ Φ_init z 2 - p.2) ∨
       (∀ z ∈ polyCellSet (ch σ), Φ_init z 2 - p.2 ≤ Φ_init z 1 - p.1)) ∧
      ((∀ z ∈ polyCellSet (ch σ), Φ_init z 1 - p.1 ≤ -(Φ_init z 2 - p.2)) ∨
       (∀ z ∈ polyCellSet (ch σ), -(Φ_init z 2 - p.2) ≤ Φ_init z 1 - p.1)) := by
    intro σ hlen hNe_int
    have hNe_univ : (Set.univ ∩ interior (polyCellSet (ch σ))).Nonempty := by
      rwa [Set.univ_inter]
    obtain ⟨H₀, hH₀, hSub₀⟩ := hRefine σ Set.univ cells_0 hlen isOpen_univ hNe_univ
      (by rw [← hUniv_0]) h0_in_raw
    obtain ⟨H₁, hH₁, hSub₁⟩ := hRefine σ Set.univ cells_1 hlen isOpen_univ hNe_univ
      (by rw [← hUniv_1]) h1_in_raw
    obtain ⟨H₂, hH₂, hSub₂⟩ := hRefine σ Set.univ cells_2 hlen isOpen_univ hNe_univ
      (by rw [← hUniv_2]) h2_in_raw
    obtain ⟨Hρ, hHρ, hSubρ⟩ := hRefine σ Set.univ cells_ρ hlen isOpen_univ hNe_univ
      (by rw [← hUniv_ρ]) hρ_in_raw
    refine ⟨⟨mkAff3 (wd_0 H₀).1 (wd_0 H₀).2 (wd_1 H₁).1 (wd_1 H₁).2 (wd_2 H₂).1 (wd_2 H₂).2, ?_⟩,
            ⟨mkAff1 (wd_ρ Hρ).1 (wd_ρ Hρ).2, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro z hz
      ext i; fin_cases i
      · exact hEq_0 H₀ hH₀ z (hSub₀ hz)
      · exact hEq_1 H₁ hH₁ z (hSub₁ hz)
      · exact hEq_2 H₂ hH₂ z (hSub₂ hz)
    · intro z hz
      exact hEq_ρ Hρ hHρ z (hSubρ hz)
    · intro t ht
      have hq_raw : ((wd_0 H₀).1, t - (wd_0 H₀).2) ∈ rawPlanes :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨H₀, hH₀, List.mem_map.mpr ⟨t, ht, rfl⟩⟩)))
      rcases hRaw_dichot _ hq_raw σ hlen with hle | hge
      · left; intro z hz; have h := hle z hz; dsimp at h
        rw [hEq_0 H₀ hH₀ z (hSub₀ hz)]; linarith
      · right; intro z hz; have h := hge z hz; dsimp at h
        rw [hEq_0 H₀ hH₀ z (hSub₀ hz)]; linarith
    · intro s hs
      have hq_raw : ((wd_ρ Hρ).1, s - (wd_ρ Hρ).2) ∈ rawPlanes :=
        List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨Hρ, hHρ, List.mem_map.mpr ⟨s, hs, rfl⟩⟩))
      rcases hRaw_dichot _ hq_raw σ hlen with hle | hge
      · left; intro z hz; have h := hle z hz; dsimp at h
        rw [hEq_ρ Hρ hHρ z (hSubρ hz)]; linarith
      · right; intro z hz; have h := hge z hz; dsimp at h
        rw [hEq_ρ Hρ hHρ z (hSubρ hz)]; linarith
    · have hq_raw : ((wd_1 H₁).1 - (wd_2 H₂).1, (p.1 - p.2) - ((wd_1 H₁).2 - (wd_2 H₂).2)) ∈ rawPlanes :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨H₁, hH₁,
          List.mem_flatMap.mpr ⟨H₂, hH₂, by simp⟩⟩)
      rcases hRaw_dichot _ hq_raw σ hlen with hle | hge
      · left; intro z hz
        have h := hle z hz; dsimp at h; rw [inner_sub_left] at h
        rw [hEq_1 H₁ hH₁ z (hSub₁ hz), hEq_2 H₂ hH₂ z (hSub₂ hz)]; linarith
      · right; intro z hz
        have h := hge z hz; dsimp at h; rw [inner_sub_left] at h
        rw [hEq_1 H₁ hH₁ z (hSub₁ hz), hEq_2 H₂ hH₂ z (hSub₂ hz)]; linarith
    · have hq_raw : ((wd_1 H₁).1 + (wd_2 H₂).1, (p.1 + p.2) - ((wd_1 H₁).2 + (wd_2 H₂).2)) ∈ rawPlanes :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨H₁, hH₁,
          List.mem_flatMap.mpr ⟨H₂, hH₂, by simp⟩⟩)
      rcases hRaw_dichot _ hq_raw σ hlen with hle | hge
      · left; intro z hz
        have h := hle z hz; dsimp at h; rw [inner_add_left] at h
        rw [hEq_1 H₁ hH₁ z (hSub₁ hz), hEq_2 H₂ hH₂ z (hSub₂ hz)]; linarith
      · right; intro z hz
        have h := hge z hz; dsimp at h; rw [inner_add_left] at h
        rw [hEq_1 H₁ hH₁ z (hSub₁ hz), hEq_2 H₂ hH₂ z (hSub₂ hz)]; linarith

  let sigs_amb : List (List Bool) :=
    (allBoolLists planes.length).filter (fun σ =>
      decide ((interior (polyCellSet (ch σ))).Nonempty ∧ polyCellSet (ch σ) ⊆ W_amb))
  let sigs_int : List (List Bool) :=
    sigs_amb.filter (fun σ =>
      decide (∀ z ∈ polyCellSet (ch σ),
        |Φ_init z 0| ≤ c_slice ∧ |ρ_init z - r₀| ≤ (1 / 2 : ℝ) * δ_r))

  have hNodup_amb : sigs_amb.Nodup := (hAllBool planes.length).1.filter _
  have hNodup_int : sigs_int.Nodup := hNodup_amb.filter _
  have hSigs_amb_iff : ∀ σ : List Bool, σ ∈ sigs_amb ↔
      σ.length = planes.length ∧
      (interior (polyCellSet (ch σ))).Nonempty ∧
      polyCellSet (ch σ) ⊆ W_amb := by
    intro σ
    simp only [sigs_amb, List.mem_filter, (hAllBool planes.length).2 σ, decide_eq_true_eq]

  
  have hOpen_cube : IsOpen (openCube3 R_box) := by
    have hEq : openCube3 R_box = ⋂ i : Fin 3, {x : R3 | |x i| < R_box} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hOpen_Gamb : IsOpen G_amb :=
    isOpen_interior.inter (hOpen_cube.inter
      ((isOpen_lt hCont_Φ0.abs continuous_const).inter
        (isOpen_lt (hCont_ρ.sub continuous_const).abs continuous_const)))
  have hOpen_Gint : IsOpen G_int :=
    isOpen_interior.inter (hOpen_cube.inter
      ((isOpen_lt hCont_Φ0.abs continuous_const).inter
        (isOpen_lt (hCont_ρ.sub continuous_const).abs continuous_const)))

  have hGamb_to_amb : ∀ σ ∈ allBoolLists planes.length,
      (G_amb ∩ interior (polyCellSet (ch σ))).Nonempty → σ ∈ sigs_amb := by
    intro σ hσ_all ⟨z_s, ⟨hzs_intY, _, hzs_x, hzs_ρ⟩, hzs_ch⟩
    have hlen : σ.length = planes.length := (hAllBool planes.length).2 σ |>.mp hσ_all
    have hNe_int : (interior (polyCellSet (ch σ))).Nonempty := ⟨z_s, hzs_ch⟩
    obtain ⟨_, _, hDx, hDr, _, _⟩ := hFullChamberProps σ hlen hNe_int
    obtain ⟨H_Y, hHY, hSub_HY⟩ := hRefine σ (interior Y_m) cells_Ym hlen isOpen_interior
      ⟨z_s, hzs_intY, hzs_ch⟩ (interior_subset.trans (by rw [hPart_Y.2.2])) hYm_in_raw
    have hSub_Ym : polyCellSet (ch σ) ⊆ Y_m := by
      intro z hz; rw [hPart_Y.2.2]; exact ⟨H_Y, hHY, hSub_HY hz⟩
    have hzs_mem : z_s ∈ polyCellSet (ch σ) := interior_subset hzs_ch
    rcases abs_lt.mp hzs_x with ⟨hx_lo, hx_hi⟩
    rcases abs_lt.mp hzs_ρ with ⟨hρ_lo, hρ_hi⟩
    have hCh_x_hi : ∀ z ∈ polyCellSet (ch σ), Φ_init z 0 ≤ c_slice + (1 / 8 : ℝ) * δ_x := by
      rcases hDx (c_slice + (1 / 8 : ℝ) * δ_x) (by simp [L_x]) with h1 | h2
      · exact h1
      · exfalso; linarith [h2 z_s hzs_mem]
    have hCh_x_lo : ∀ z ∈ polyCellSet (ch σ), -(c_slice + (1 / 8 : ℝ) * δ_x) ≤ Φ_init z 0 := by
      rcases hDx (-(c_slice + (1 / 8 : ℝ) * δ_x)) (by simp [L_x]) with h1 | h2
      · exfalso; linarith [h1 z_s hzs_mem]
      · exact h2
    have hCh_r_lo : ∀ z ∈ polyCellSet (ch σ), r₀ - (3 / 4 : ℝ) * δ_r ≤ ρ_init z := by
      rcases hDr (r₀ - (3 / 4 : ℝ) * δ_r) (by simp [L_r]) with h1 | h2
      · exfalso; linarith [h1 z_s hzs_mem]
      · exact h2
    have hCh_r_hi : ∀ z ∈ polyCellSet (ch σ), ρ_init z ≤ r₀ + (3 / 4 : ℝ) * δ_r := by
      rcases hDr (r₀ + (3 / 4 : ℝ) * δ_r) (by simp [L_r]) with h1 | h2
      · exact h1
      · exfalso; linarith [h2 z_s hzs_mem]
    refine (hSigs_amb_iff σ).mpr ⟨hlen, hNe_int, ?_⟩
    intro z hz
    exact ⟨hSub_Ym hz, abs_le.mpr ⟨hCh_x_lo z hz, hCh_x_hi z hz⟩,
      abs_le.mpr ⟨by linarith [hCh_r_lo z hz], by linarith [hCh_r_hi z hz]⟩⟩

  have hGint_to_int : ∀ σ ∈ allBoolLists planes.length,
      (G_int ∩ interior (polyCellSet (ch σ))).Nonempty → σ ∈ sigs_int := by
    intro σ hσ_all ⟨z_s, ⟨hzs_intY, hzs_cube, hzs_x, hzs_ρ⟩, hzs_ch⟩
    have hzs_Gamb : z_s ∈ G_amb := ⟨hzs_intY, hzs_cube, by linarith, by linarith⟩
    have hσ_amb : σ ∈ sigs_amb := hGamb_to_amb σ hσ_all ⟨z_s, hzs_Gamb, hzs_ch⟩
    have hlen : σ.length = planes.length := ((hSigs_amb_iff σ).mp hσ_amb).1
    obtain ⟨_, _, hDx, hDr, _, _⟩ := hFullChamberProps σ hlen ⟨z_s, hzs_ch⟩
    have hzs_mem : z_s ∈ polyCellSet (ch σ) := interior_subset hzs_ch
    rcases abs_lt.mp hzs_x with ⟨hx_lo, hx_hi⟩
    rcases abs_lt.mp hzs_ρ with ⟨hρ_lo, hρ_hi⟩
    have hCh_x_hi : ∀ z ∈ polyCellSet (ch σ), Φ_init z 0 ≤ c_slice := by
      rcases hDx c_slice (by simp [L_x]) with h1 | h2
      · exact h1
      · exfalso; linarith [h2 z_s hzs_mem]
    have hCh_x_lo : ∀ z ∈ polyCellSet (ch σ), -c_slice ≤ Φ_init z 0 := by
      rcases hDx (-c_slice) (by simp [L_x]) with h1 | h2
      · exfalso; linarith [h1 z_s hzs_mem]
      · exact h2
    have hCh_r_lo : ∀ z ∈ polyCellSet (ch σ), r₀ - (1 / 2 : ℝ) * δ_r ≤ ρ_init z := by
      rcases hDr (r₀ - (1 / 2 : ℝ) * δ_r) (by simp [L_r]) with h1 | h2
      · exfalso; linarith [h1 z_s hzs_mem]
      · exact h2
    have hCh_r_hi : ∀ z ∈ polyCellSet (ch σ), ρ_init z ≤ r₀ + (1 / 2 : ℝ) * δ_r := by
      rcases hDr (r₀ + (1 / 2 : ℝ) * δ_r) (by simp [L_r]) with h1 | h2
      · exact h1
      · exfalso; linarith [h2 z_s hzs_mem]
    refine List.mem_filter.mpr ⟨hσ_amb, decide_eq_true ?_⟩
    intro z hz
    exact ⟨abs_le.mpr ⟨hCh_x_lo z hz, hCh_x_hi z hz⟩,
      abs_le.mpr ⟨by linarith [hCh_r_lo z hz], by linarith [hCh_r_hi z hz]⟩⟩

  
  refine ⟨σ_pos, σ_neg, R_box, planes, sigs_amb, sigs_int, ?_⟩
  refine ⟨hR_pos, hWamb_cube, hσ_pos, hσ_neg, hPlanes_nz, hNodup_amb, hNodup_int,
    fun σ hσ => (List.mem_filter.mp hσ).1, hSigs_amb_iff, ?_, hCol_z, hCol_x, ?_⟩
  · 
    intro z hzY hz0_le hzρ_lt
    change |Φ_init z 0| ≤ c_slice at hz0_le
    change |ρ_init z - r₀| < (1 / 2 : ℝ) * δ_r at hzρ_lt
    refine ⟨?_, ?_⟩
    · have hz_clos : z ∈ closure G_int := hSlice_clos z hzY hz0_le hzρ_lt
      obtain ⟨σ, hσ_all, hσ_ne, hz_ch⟩ :=
        hCover_G G_int hOpen_Gint (fun w hw => hw.2.1) hz_clos
      exact ⟨σ, hGint_to_int σ hσ_all hσ_ne, hz_ch⟩
    · have hzW : z ∈ W_amb := ⟨hzY, by linarith, by linarith⟩
      have hz_Gamb : z ∈ G_amb := ⟨hWamb_intY hzW, hWamb_cube hzW, by linarith, by linarith⟩
      obtain ⟨ρ, hρ_pos, hBall⟩ := Metric.isOpen_iff.mp hOpen_Gamb z hz_Gamb
      refine ⟨ρ, hρ_pos, ?_⟩
      intro w hw_ball
      have hw_clos : w ∈ closure G_amb := subset_closure (hBall hw_ball)
      obtain ⟨σ, hσ_all, hσ_ne, hw_ch⟩ :=
        hCover_G G_amb hOpen_Gamb (fun u hu => hu.2.1) hw_clos
      exact ⟨σ, hGamb_to_amb σ hσ_all hσ_ne, hw_ch⟩
  · 
    intro σ hσ_amb
    obtain ⟨hlen, hNe_int, hSub_W⟩ := (hSigs_amb_iff σ).mp hσ_amb
    obtain ⟨⟨B, hEq_B⟩, ⟨r_aff, hEq_r⟩, hDx, hDr, hMiter1, hMiter2⟩ :=
      hFullChamberProps σ hlen hNe_int
    obtain ⟨z₀, hz₀_int⟩ := hNe_int
    let U_σ : Set R3 := interior (polyCellSet (ch σ))
    have hz₀_ch : z₀ ∈ polyCellSet (ch σ) := interior_subset hz₀_int
    have hz₀_W : z₀ ∈ W_amb := hSub_W hz₀_ch
    refine ⟨⟨B, hEq_B, ?_, ?_⟩, ⟨r_aff, hEq_r⟩,
      hDx c_slice (by simp [L_x]),
      hDx (-c_slice) (by simp [L_x]),
      hDx (c_slice - (1 / 4 : ℝ) * δ_x) (by simp [L_x]),
      hDx (-(c_slice - (1 / 4 : ℝ) * δ_x)) (by simp [L_x]),
      hDr (r₀ - (1 / 2 : ℝ) * δ_r) (by simp [L_r]),
      hDr (r₀ + (1 / 2 : ℝ) * δ_r) (by simp [L_r]),
      hMiter1, hMiter2, ?_⟩
    · intro hPos_ch
      have hBz₀_box : B z₀ ∈ openBox3 lo_pos hi_pos := by
        rw [← hEq_B hz₀_ch]
        exact hBox_pos z₀ hz₀_W (hPos_ch z₀ hz₀_ch)
      have hInv_U : ∀ z ∈ U_σ, h_tilde (B z) = z := by
        intro z hzU
        have hz_ch : z ∈ polyCellSet (ch σ) := interior_subset hzU
        have hz_abs : c_slice - (1 / 4 : ℝ) * δ_x ≤ |Φ_init z 0| :=
          le_trans (hPos_ch z hz_ch) (le_abs_self _)
        obtain ⟨hΦ_inv, hht_inv⟩ := hCol_z z (hSub_W hz_ch) hz_abs
        rw [← hEq_B hz_ch, hΦ_inv]
        exact hht_inv
      exact hDet_pos U_σ z₀ B isOpen_interior hz₀_int hBz₀_box hInv_U
    · intro hNeg_ch
      have hBz₀_box : B z₀ ∈ openBox3 lo_neg hi_neg := by
        rw [← hEq_B hz₀_ch]
        exact hBox_neg z₀ hz₀_W (hNeg_ch z₀ hz₀_ch)
      have hInv_U : ∀ z ∈ U_σ, h_tilde (B z) = z := by
        intro z hzU
        have hz_ch : z ∈ polyCellSet (ch σ) := interior_subset hzU
        have hz_abs : c_slice - (1 / 4 : ℝ) * δ_x ≤ |Φ_init z 0| := by
          have h1 : Φ_init z 0 ≤ -(c_slice - (1 / 4 : ℝ) * δ_x) := hNeg_ch z hz_ch
          have h2 := neg_le_abs (Φ_init z 0)
          linarith
        obtain ⟨hΦ_inv, hht_inv⟩ := hCol_z z (hSub_W hz_ch) hz_abs
        rw [← hEq_B hz_ch, hΦ_inv]
        exact hht_inv
      exact hDet_neg U_σ z₀ B isOpen_interior hz₀_int hBz₀_box hInv_U
    · simp only [sigs_int, List.mem_filter, hσ_amb, true_and, decide_eq_true_eq]
      rfl


theorem core_tube_active_stars_simplicial_and_wall_iff (hStar : SlicePolygonStarProp)
    (h_tilde h_tilde_inv Φ_init : R3 → R3)
    (Y_m : Set R3)
    (c₁ δ_x : ℝ) (p : ℝ × ℝ) (r₀ δ_r : ℝ)
    (σ_pos σ_neg R_box : ℝ) (planes : List (R3 × ℝ))
    (sigs_amb sigs_int : List (List Bool))
    (c_rad : ℝ)
    (hCont_ht : Continuous h_tilde)
    (hGPA_Φ : ∀ i : Fin 3, IsGlobalPA (fun z => Φ_init z i))
    (hδx_pos : 0 < δ_x)
    (hc_slice_pos : 0 < c₁ - (9 / 4 : ℝ) * δ_x)
    (hδ_pos : 0 < δ_r)
    (hr₀_ge : 4 * δ_r ≤ r₀)
    (hArr : IsAdaptedCoreTubeArrangement h_tilde h_tilde_inv Φ_init Y_m
      c₁ δ_x p r₀ δ_r σ_pos σ_neg R_box planes sigs_amb sigs_int)
    (hc_rad : c_rad ∈ Set.Ioo (r₀ - (1 / 8 : ℝ) * δ_r) (r₀ + (1 / 8 : ℝ) * δ_r))
    (hAvoid : ∀ v ∈ pullbackArrVerts R_box planes,
      max (|Φ_init v 1 - p.1|) (|Φ_init v 2 - p.2|) ≠ c_rad) :
    ∃ stars : List (List Bool × R3 × List R3),
      IsActiveCoreTubeStarBundle Φ_init Y_m (c₁ - (9 / 4 : ℝ) * δ_x) p
        c_rad R_box planes sigs_int stars :=
by
  classical
  let _ := hGPA_Φ
  let _ := hr₀_ge
  let c_slice : ℝ := c₁ - (9 / 4 : ℝ) * δ_x
  let ρ_init : R3 → ℝ := fun z => max (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|)
  let ch : List Bool → PolyCell3 := pullbackSignChamber R_box planes
  let W_amb : Set R3 := {z : R3 | z ∈ Y_m ∧
    |Φ_init z 0| ≤ c_slice + (1 / 8 : ℝ) * δ_x ∧
    |ρ_init z - r₀| ≤ (3 / 4 : ℝ) * δ_r}
  obtain ⟨hR_box, hW_cube, _hσ_pos, _hσ_neg, hPlanes_ne, _hNodup_amb, hNodup_int,
      hInt_sub_amb, hAmb_iff, hCover, hCol_z, hCol_x, hPerAmb⟩ := hArr

  have hc_rad_half : |c_rad - r₀| < (1 / 2 : ℝ) * δ_r := by
    rw [abs_lt]
    exact ⟨by linarith [hc_rad.1], by linarith [hc_rad.2]⟩
  have hc_rad_34 : |c_rad - r₀| ≤ (3 / 4 : ℝ) * δ_r := by
    linarith [le_of_lt hc_rad_half]

  have hMidTri : ∀ a b c : R3, (1 / 2 : ℝ) • (b + c) ∈ annTriSet (a, b, c) := by
    intro a b c
    rw [smul_add]
    exact (convex_convexHull ℝ ({a, b, c} : Set R3))
      (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))
      (by norm_num) (by norm_num) (by norm_num)

  
  
  
  have hRiesz : ∀ (r_aff : R3 →ᵃ[ℝ] ℝ) (z : R3),
      r_aff z = inner ℝ (coreAffGrad r_aff) z + r_aff 0 := by
    intro r_aff z
    have hz : z = z 0 • BraidClosure.mkR3 1 0 0 + z 1 • BraidClosure.mkR3 0 1 0 +
        z 2 • BraidClosure.mkR3 0 0 1 := by
      ext i
      fin_cases i <;> simp [BraidClosure.mkR3]
    have hlin : r_aff.linear z = inner ℝ (coreAffGrad r_aff) z := by
      conv_lhs => rw [hz]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
      simp only [coreAffGrad, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three, Fin.isValue,
        ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, one_ne_zero, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    have hvsub : r_aff.linear (z -ᵥ (0 : R3)) = r_aff z -ᵥ r_aff 0 :=
      AffineMap.linear_apply_vsub r_aff z 0
    change r_aff.linear (z - 0) = r_aff z - r_aff 0 at hvsub
    rw [sub_zero] at hvsub
    linarith

  have hAffAdd : ∀ (B : R3 →ᵃ[ℝ] R3) (x u : R3) (i : Fin 3),
      B (x + u) i = B x i + (B.linear u) i := by
    intro B x u i
    have hv : B.linear ((x + u) -ᵥ x) = B (x + u) -ᵥ B x :=
      AffineMap.linear_apply_vsub B (x + u) x
    change B.linear ((x + u) - x) = B (x + u) - B x at hv
    rw [add_sub_cancel_left] at hv
    have hi : (B (x + u) - B x) i = (B.linear u) i := by rw [← hv]
    change B (x + u) i - B x i = (B.linear u) i at hi
    linarith

  have hDetRow0 : ∀ (L : R3 →ₗ[ℝ] R3), (∀ w : R3, (L w) 0 = 0) → LinearMap.det L = 0 := by
    intro L h0
    let b_std : Module.Basis (Fin 3) ℝ R3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have hrepr0 : ∀ v : R3, (b_std.repr v) 0 = v 0 := by
      intro v
      have hv : v = v 0 • b_std 0 + v 1 • b_std 1 + v 2 • b_std 2 := by
        ext i
        fin_cases i <;> simp [b_std, EuclideanSpace.basisFun_apply]
      conv_lhs => rw [hv]
      simp [map_add, map_smul]
    rw [← LinearMap.det_toMatrix b_std L, Matrix.det_fin_three]
    have hm0 : ∀ j : Fin 3, LinearMap.toMatrix b_std b_std L 0 j = 0 := by
      intro j
      rw [LinearMap.toMatrix_apply, hrepr0]
      exact h0 (b_std j)
    simp [hm0 0, hm0 1, hm0 2]

  have hDetNeg1 : ∀ a b d : R3, det3Vec (-a) b d = -det3Vec a b d := by
    intro a b d; simp [det3Vec]; ring
  have hDetNeg2 : ∀ a b d : R3, det3Vec a (-b) d = -det3Vec a b d := by
    intro a b d; simp [det3Vec]; ring
  have hDetNeg3 : ∀ a b d : R3, det3Vec a b (-d) = -det3Vec a b d := by
    intro a b d; simp [det3Vec]; ring

  have hSolveNeg1 : ∀ p₁ p₂ p₃ : R3 × ℝ,
      pullbackSolve3 (-p₁.1, -p₁.2) p₂ p₃ = pullbackSolve3 p₁ p₂ p₃ := by
    intro p₁ p₂ p₃
    ext i
    fin_cases i <;> simp [pullbackSolve3, hDetNeg1, crossR3, BraidClosure.mkR3,
      div_neg, neg_div] <;> ring
  have hSolveNeg2 : ∀ p₁ p₂ p₃ : R3 × ℝ,
      pullbackSolve3 p₁ (-p₂.1, -p₂.2) p₃ = pullbackSolve3 p₁ p₂ p₃ := by
    intro p₁ p₂ p₃
    ext i
    fin_cases i <;> simp [pullbackSolve3, hDetNeg2, crossR3, BraidClosure.mkR3,
      div_neg, neg_div] <;> ring
  have hSolveNeg3 : ∀ p₁ p₂ p₃ : R3 × ℝ,
      pullbackSolve3 p₁ p₂ (-p₃.1, -p₃.2) = pullbackSolve3 p₁ p₂ p₃ := by
    intro p₁ p₂ p₃
    ext i
    fin_cases i <;> simp [pullbackSolve3, hDetNeg3, crossR3, BraidClosure.mkR3,
      div_neg, neg_div] <;> ring

  have hCubeNeZero : ∀ q ∈ pullbackCubePlanes R_box, q.1 ≠ 0 := by
    intro q hq hzero
    simp only [pullbackCubePlanes, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · have h := congrArg (fun v : R3 => v 0) hzero; simp [BraidClosure.mkR3] at h
    · have h := congrArg (fun v : R3 => v 0) hzero; simp [BraidClosure.mkR3] at h
    · have h := congrArg (fun v : R3 => v 1) hzero; simp [BraidClosure.mkR3] at h
    · have h := congrArg (fun v : R3 => v 1) hzero; simp [BraidClosure.mkR3] at h
    · have h := congrArg (fun v : R3 => v 2) hzero; simp [BraidClosure.mkR3] at h
    · have h := congrArg (fun v : R3 => v 2) hzero; simp [BraidClosure.mkR3] at h

  have hCubeStrict : ∀ x ∈ openCube3 R_box, ∀ q ∈ pullbackCubePlanes R_box,
      inner ℝ q.1 x < q.2 := by
    intro x hx q hq
    have hx0 := abs_lt.mp (hx 0)
    have hx1 := abs_lt.mp (hx 1)
    have hx2 := abs_lt.mp (hx 2)
    simp only [pullbackCubePlanes, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [PiLp.inner_apply, Fin.sum_univ_three, BraidClosure.mkR3, Fin.isValue,
        ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, one_ne_zero, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one, RCLike.inner_apply, conj_trivial] <;>
      linarith

  have hOpenSubClosed : openCube3 R_box ⊆ closedCube3 R_box :=
    fun _ hx i => le_of_lt (hx i)

  have hChNeZero : ∀ (σ : List Bool), ∀ q ∈ ch σ, q.1 ≠ 0 := by
    intro σ q hq
    rcases List.mem_append.mp hq with hcube | hzip
    · exact hCubeNeZero q hcube
    · rcases List.mem_iff_getElem.mp hzip with ⟨i, hi, rfl⟩
      rw [List.getElem_zipWith]
      have hi_p : i < planes.length := by rw [List.length_zipWith] at hi; omega
      have hp_ne : (planes[i]'hi_p).1 ≠ 0 := hPlanes_ne _ (List.getElem_mem hi_p)
      cases σ[i]'(by rw [List.length_zipWith] at hi; omega)
      · exact neg_ne_zero.mpr hp_ne
      · exact hp_ne

  have hChToAllP : ∀ (σ : List Bool), ∀ q ∈ ch σ,
      ∃ q₀ ∈ pullbackCubePlanes R_box ++ planes, q = q₀ ∨ q = (-q₀.1, -q₀.2) := by
    intro σ q hq
    rcases List.mem_append.mp hq with hcube | hzip
    · exact ⟨q, List.mem_append_left _ hcube, Or.inl rfl⟩
    · rcases List.mem_iff_getElem.mp hzip with ⟨i, hi, rfl⟩
      rw [List.getElem_zipWith]
      have hi_p : i < planes.length := by rw [List.length_zipWith] at hi; omega
      refine ⟨planes[i]'hi_p, List.mem_append_right _ (List.getElem_mem hi_p), ?_⟩
      cases σ[i]'(by rw [List.length_zipWith] at hi; omega)
      · exact Or.inr rfl
      · exact Or.inl rfl

  have hSolveMemVerts : ∀ p₁ p₂ p₃ : R3 × ℝ,
      (∃ q₁ ∈ pullbackCubePlanes R_box ++ planes, p₁ = q₁ ∨ p₁ = (-q₁.1, -q₁.2)) →
      (∃ q₂ ∈ pullbackCubePlanes R_box ++ planes, p₂ = q₂ ∨ p₂ = (-q₂.1, -q₂.2)) →
      (∃ q₃ ∈ pullbackCubePlanes R_box ++ planes, p₃ = q₃ ∨ p₃ = (-q₃.1, -q₃.2)) →
      det3Vec p₁.1 p₂.1 p₃.1 ≠ 0 →
      pullbackSolve3 p₁ p₂ p₃ ∈ pullbackArrVerts R_box planes := by
    rintro p₁ p₂ p₃ ⟨q₁, hq₁, hp₁⟩ ⟨q₂, hq₂, hp₂⟩ ⟨q₃, hq₃, hp₃⟩ hDet
    have hDet_q : det3Vec q₁.1 q₂.1 q₃.1 ≠ 0 := by
      intro h0
      apply hDet
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> rcases hp₃ with rfl | rfl <;>
        simp [hDetNeg1, hDetNeg2, hDetNeg3, h0]
    have hEq_s : pullbackSolve3 p₁ p₂ p₃ = pullbackSolve3 q₁ q₂ q₃ := by
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> rcases hp₃ with rfl | rfl <;>
        simp [hSolveNeg1, hSolveNeg2, hSolveNeg3]
    rw [hEq_s]
    unfold pullbackArrVerts
    refine List.mem_flatMap.mpr ⟨q₁, hq₁, List.mem_flatMap.mpr ⟨q₂, hq₂, ?_⟩⟩
    refine List.mem_filterMap.mpr ⟨q₃, hq₃, ?_⟩
    simp [hDet_q]

  have hCellInt : ∀ H : PolyCell3, (∀ q ∈ H, q.1 ≠ 0) →
      interior (polyCellSet H) = {x : R3 | ∀ q ∈ H, inner ℝ q.1 x < q.2} := by
    intro H hH_ne
    have hOpenStrict : IsOpen {x : R3 | ∀ q ∈ H, inner ℝ q.1 x < q.2} := by
      induction H with
      | nil =>
          convert isOpen_univ
          ext x
          simp
      | cons q qs ih =>
          have hEq : {x : R3 | ∀ p ∈ q :: qs, inner ℝ p.1 x < p.2} =
              {x : R3 | inner ℝ q.1 x < q.2} ∩ {x : R3 | ∀ p ∈ qs, inner ℝ p.1 x < p.2} := by
            ext x
            simp [List.mem_cons]
          rw [hEq]
          exact IsOpen.inter
            (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
            (ih (fun p hp => hH_ne p (List.mem_cons_of_mem q hp)))
    apply Set.Subset.antisymm
    · intro x hx q hq
      obtain ⟨ε, hε_pos, hBall⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
      have hq_norm : 0 < ‖q.1‖ := norm_pos_iff.mpr (hH_ne q hq)
      let t : ℝ := ε / (2 * ‖q.1‖)
      have ht_pos : 0 < t := div_pos hε_pos (by linarith)
      let z : R3 := x + t • q.1
      have hz_ball : z ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z - x = t • q.1 := by dsimp [z]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        have hmul : (ε / (2 * ‖q.1‖)) * ‖q.1‖ = ε / 2 := by
          field_simp [ne_of_gt hq_norm]
        dsimp [t]
        rw [hmul]
        linarith
      have hz_cell : z ∈ polyCellSet H := interior_subset (hBall hz_ball)
      have hz_le : inner ℝ q.1 z ≤ q.2 := hz_cell q hq
      have hz_inner : inner ℝ q.1 z = inner ℝ q.1 x + t * ‖q.1‖ ^ 2 := by
        dsimp [z]
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hpos_add : 0 < t * ‖q.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hq_norm)
      linarith
    · exact interior_maximal (fun x hx q hq => le_of_lt (hx q hq)) hOpenStrict

  have hChSignAlt : ∀ σ₁ σ₂ : List Bool,
      σ₁.length = planes.length → σ₂.length = planes.length →
      ∀ q ∈ ch σ₁, q ∈ ch σ₂ ∨ (-q.1, -q.2) ∈ ch σ₂ := by
    intro σ₁ σ₂ hlen₁ hlen₂ q hq
    rcases List.mem_append.mp hq with hcube | hzip
    · exact Or.inl (List.mem_append_left _ hcube)
    · rcases List.mem_iff_getElem.mp hzip with ⟨i, hi, rfl⟩
      rw [List.getElem_zipWith]
      have hi_p : i < planes.length := by rw [List.length_zipWith] at hi; omega
      have hi₂ : i < (List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2))
          planes σ₂).length := by
        rw [List.length_zipWith, hlen₂]; exact Nat.lt_min.mpr ⟨hi_p, hi_p⟩
      have hmem₂ : (if σ₂[i]'(by omega) then planes[i]'hi_p
          else (-(planes[i]'hi_p).1, -(planes[i]'hi_p).2)) ∈ ch σ₂ := by
        have h := List.mem_append_right (pullbackCubePlanes R_box) (List.getElem_mem hi₂)
        rwa [List.getElem_zipWith] at h
      cases h1 : σ₁[i]'(by omega) <;> cases h2 : σ₂[i]'(by omega)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hmem₂ ⊢
        exact Or.inl hmem₂
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, neg_neg, Prod.mk.eta] at hmem₂ ⊢
        exact Or.inr hmem₂
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hmem₂ ⊢
        exact Or.inr hmem₂
      · simp only [h2, ↓reduceIte] at hmem₂ ⊢
        exact Or.inl hmem₂

  have hChSep : ∀ σ₁ σ₂ : List Bool,
      σ₁.length = planes.length → σ₂.length = planes.length → σ₁ ≠ σ₂ →
      ∀ x : R3, x ∈ interior (polyCellSet (ch σ₁)) → x ∈ polyCellSet (ch σ₂) → False := by
    intro σ₁ σ₂ hlen₁ hlen₂ hne x hx₁ hx₂
    have hex_i : ∃ (i : ℕ) (hi₁ : i < σ₁.length) (hi₂ : i < σ₂.length),
        σ₁[i]'hi₁ ≠ σ₂[i]'hi₂ := by
      by_contra hall
      push Not at hall
      exact hne (List.ext_getElem (hlen₁.trans hlen₂.symm) hall)
    rcases hex_i with ⟨i, hi₁, hi₂, hdiff⟩
    have hi_p : i < planes.length := by omega
    have hz₁_len : i < (List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2))
        planes σ₁).length := by rw [List.length_zipWith]; omega
    have hz₂_len : i < (List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2))
        planes σ₂).length := by rw [List.length_zipWith]; omega
    have hmem₁ : (if σ₁[i]'hi₁ then planes[i]'hi_p
        else (-(planes[i]'hi_p).1, -(planes[i]'hi_p).2)) ∈ ch σ₁ := by
      have h := List.mem_append_right (pullbackCubePlanes R_box) (List.getElem_mem hz₁_len)
      rwa [List.getElem_zipWith] at h
    have hmem₂ : (if σ₂[i]'hi₂ then planes[i]'hi_p
        else (-(planes[i]'hi_p).1, -(planes[i]'hi_p).2)) ∈ ch σ₂ := by
      have h := List.mem_append_right (pullbackCubePlanes R_box) (List.getElem_mem hz₂_len)
      rwa [List.getElem_zipWith] at h
    rw [hCellInt (ch σ₁) (hChNeZero σ₁)] at hx₁
    have hlt₁ := hx₁ _ hmem₁
    have hle₂ := hx₂ _ hmem₂
    cases hb₁ : σ₁[i]'hi₁ <;> cases hb₂ : σ₂[i]'hi₂
    · exact hdiff (hb₁.trans hb₂.symm)
    · simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte, inner_neg_left] at hlt₁ hle₂
      linarith
    · simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte, inner_neg_left] at hlt₁ hle₂
      linarith
    · exact hdiff (hb₁.trans hb₂.symm)

  
  
  
  
  have hStep1 : ∃ stars : List (List Bool × R3 × List R3),
      (stars.map Prod.fst).Nodup ∧
      (∀ σ : List Bool, σ ∈ stars.map Prod.fst ↔
        σ ∈ sigs_int ∧ {z : R3 | z ∈ polyCellSet (ch σ) ∧ ρ_init z = c_rad}.Nonempty) ∧
      (∀ s ∈ stars,
        |Φ_init s.2.1 0| < c_slice ∧
        (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_init B (polyCellSet (ch s.1))) ∧
        ((∀ z ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2), Φ_init z 1 - p.1 = c_rad) ∨
         (∀ z ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2), Φ_init z 1 - p.1 = -c_rad) ∨
         (∀ z ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2), Φ_init z 2 - p.2 = c_rad) ∨
         (∀ z ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2), Φ_init z 2 - p.2 = -c_rad)) ∧
        (∃ r_aff : R3 →ᵃ[ℝ] ℝ,
          Set.EqOn ρ_init r_aff (polyCellSet (ch s.1)) ∧
          IsSlicePolygonStar (ch s.1) (coreAffGrad r_aff) (c_rad - r_aff 0) 1 s.2.1 s.2.2)) ∧
      annSurfCarrier (starsTriList stars) =
        {z : R3 | z ∈ Y_m ∧ |Φ_init z 0| ≤ c_slice ∧ ρ_init z = c_rad} := by
    let sigs_act : List (List Bool) :=
      sigs_int.filter fun σ =>
        @decide ({z : R3 | z ∈ polyCellSet (ch σ) ∧ ρ_init z = c_rad}.Nonempty)
          (Classical.propDecidable _)
    have hNodup_act : sigs_act.Nodup := hNodup_int.filter _
    have hMem_act : ∀ σ : List Bool, σ ∈ sigs_act ↔
        σ ∈ sigs_int ∧ {z : R3 | z ∈ polyCellSet (ch σ) ∧ ρ_init z = c_rad}.Nonempty := by
      intro σ
      simp [sigs_act]
    have hPerAct : ∀ σ ∈ sigs_act, ∃ bqs : R3 × List R3,
        |Φ_init bqs.1 0| < c_slice ∧
        (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_init B (polyCellSet (ch σ))) ∧
        ((∀ z ∈ annSurfCarrier (pullbackStarTris bqs.1 bqs.2), Φ_init z 1 - p.1 = c_rad) ∨
         (∀ z ∈ annSurfCarrier (pullbackStarTris bqs.1 bqs.2), Φ_init z 1 - p.1 = -c_rad) ∨
         (∀ z ∈ annSurfCarrier (pullbackStarTris bqs.1 bqs.2), Φ_init z 2 - p.2 = c_rad) ∨
         (∀ z ∈ annSurfCarrier (pullbackStarTris bqs.1 bqs.2), Φ_init z 2 - p.2 = -c_rad)) ∧
        (∃ r_aff : R3 →ᵃ[ℝ] ℝ,
          Set.EqOn ρ_init r_aff (polyCellSet (ch σ)) ∧
          IsSlicePolygonStar (ch σ) (coreAffGrad r_aff) (c_rad - r_aff 0) 1 bqs.1 bqs.2) := by
      intro σ hσ_act
      obtain ⟨hσ_int, z₀, hz₀_cell, hz₀_rad⟩ := (hMem_act σ).mp hσ_act
      have hσ_amb : σ ∈ sigs_amb := hInt_sub_amb σ hσ_int
      obtain ⟨_hlen_σ, hInt_ne, hSub_W⟩ := (hAmb_iff σ).mp hσ_amb
      have hSub_closed : polyCellSet (ch σ) ⊆ closedCube3 R_box :=
        Set.Subset.trans hSub_W (Set.Subset.trans hW_cube hOpenSubClosed)
      obtain ⟨⟨B_σ, hEq_B, hDet_pos, hDet_neg⟩, ⟨r_aff, hEq_r⟩,
          _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, hDiag1, hDiag2, hInt_char⟩ := hPerAmb σ hσ_amb
      have hSlice_ne : {y : R3 | y ∈ polyCellSet (ch σ) ∧
          inner ℝ (coreAffGrad r_aff) y = c_rad - r_aff 0}.Nonempty := by
        refine ⟨z₀, hz₀_cell, ?_⟩
        have hr_eq : r_aff z₀ = c_rad := (hEq_r hz₀_cell).symm.trans hz₀_rad
        linarith [hRiesz r_aff z₀]
      have hGen_σ : ∀ p₁ ∈ ch σ, ∀ p₂ ∈ ch σ, ∀ p₃ ∈ ch σ,
          det3Vec p₁.1 p₂.1 p₃.1 ≠ 0 →
          pullbackSolve3 p₁ p₂ p₃ ∈ polyCellSet (ch σ) →
          inner ℝ (coreAffGrad r_aff) (pullbackSolve3 p₁ p₂ p₃) ≠ c_rad - r_aff 0 := by
        intro p₁ hp₁ p₂ hp₂ p₃ hp₃ hDet hv_cell hEq_in
        let v := pullbackSolve3 p₁ p₂ p₃
        have hv_vert : v ∈ pullbackArrVerts R_box planes :=
          hSolveMemVerts p₁ p₂ p₃ (hChToAllP σ p₁ hp₁) (hChToAllP σ p₂ hp₂)
            (hChToAllP σ p₃ hp₃) hDet
        have hv_rad : ρ_init v = c_rad := by
          have hrv : ρ_init v = r_aff v := hEq_r hv_cell
          rw [hrv, hRiesz r_aff v]
          linarith
        exact hAvoid v hv_vert hv_rad
      obtain ⟨b_σ, qs_σ, hStar_σ⟩ :=
        hStar R_box (ch σ) (coreAffGrad r_aff) (c_rad - r_aff 0) 1
          hR_box hSub_closed hInt_ne (hChNeZero σ) (Or.inl rfl) hSlice_ne hGen_σ
      have hb_int : b_σ ∈ interior (polyCellSet (ch σ)) := hStar_σ.2.2.1
      have hb_cell : b_σ ∈ polyCellSet (ch σ) := interior_subset hb_int
      have hBound_int : ∀ z ∈ polyCellSet (ch σ),
          |Φ_init z 0| ≤ c_slice ∧ |ρ_init z - r₀| ≤ (1 / 2 : ℝ) * δ_r :=
        (hInt_char).mp hσ_int
      
      have hb_lt : |Φ_init b_σ 0| < c_slice := by
        rcases lt_or_eq_of_le (hBound_int b_σ hb_cell).1 with hlt | heq
        · exact hlt
        · exfalso
          obtain ⟨ε, hε_pos, hBall_b⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hb_int)
          have hBb_abs : |B_σ b_σ 0| = c_slice := by rwa [← hEq_B hb_cell]
          have hLin0 : ∀ w : R3, (B_σ.linear w) 0 = 0 := by
            intro w
            let t : ℝ := ε / (2 * (‖w‖ + 1))
            have hden_pos : 0 < 2 * (‖w‖ + 1) := by linarith [norm_nonneg w]
            have ht_pos : 0 < t := div_pos hε_pos hden_pos
            have hw_ball_p : b_σ + t • w ∈ Metric.ball b_σ ε := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_eq_abs, abs_of_pos ht_pos]
              have hle : t * ‖w‖ ≤ t * (‖w‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht_pos)
              have hmul : t * (‖w‖ + 1) = ε / 2 := by
                dsimp [t]
                field_simp [ne_of_gt (by linarith [norm_nonneg w] : (0 : ℝ) < ‖w‖ + 1)]
              linarith
            have hw_ball_m : b_σ + (-t) • w ∈ Metric.ball b_σ ε := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
              have hle : t * ‖w‖ ≤ t * (‖w‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht_pos)
              have hmul : t * (‖w‖ + 1) = ε / 2 := by
                dsimp [t]
                field_simp [ne_of_gt (by linarith [norm_nonneg w] : (0 : ℝ) < ‖w‖ + 1)]
              linarith
            have hc_p : b_σ + t • w ∈ polyCellSet (ch σ) := interior_subset (hBall_b hw_ball_p)
            have hc_m : b_σ + (-t) • w ∈ polyCellSet (ch σ) := interior_subset (hBall_b hw_ball_m)
            have hle_p : |B_σ b_σ 0 + t * (B_σ.linear w) 0| ≤ c_slice := by
              have h1 := (hBound_int _ hc_p).1
              rw [hEq_B hc_p, hAffAdd B_σ b_σ (t • w) 0, map_smul] at h1
              simpa [smul_eq_mul] using h1
            have hle_m : |B_σ b_σ 0 - t * (B_σ.linear w) 0| ≤ c_slice := by
              have h1 := (hBound_int _ hc_m).1
              rw [hEq_B hc_m, hAffAdd B_σ b_σ ((-t) • w) 0, map_smul] at h1
              have h2 : |B_σ b_σ 0 + (-t) * (B_σ.linear w) 0| ≤ c_slice := by
                simpa [smul_eq_mul] using h1
              rwa [show B_σ b_σ 0 + (-t) * (B_σ.linear w) 0 =
                B_σ b_σ 0 - t * (B_σ.linear w) 0 by ring] at h2
            have hp_b := abs_le.mp hle_p
            have hm_b := abs_le.mp hle_m
            have hc_pos_sl : 0 < c_slice := hc_slice_pos
            have htw0 : t * (B_σ.linear w) 0 = 0 := by
              rcases (abs_eq (le_of_lt hc_pos_sl)).mp hBb_abs with hpos | hneg
              · linarith [hp_b.2, hm_b.2]
              · linarith [hp_b.1, hm_b.1]
            exact (mul_eq_zero.mp htw0).resolve_left (ne_of_gt ht_pos)
          have hDet0 : LinearMap.det B_σ.linear = 0 := hDetRow0 B_σ.linear hLin0
          have hConst0 : ∀ z ∈ polyCellSet (ch σ), Φ_init z 0 = B_σ b_σ 0 := by
            intro z hz
            rw [hEq_B hz]
            have hz_eq : z = b_σ + (z - b_σ) := by abel
            conv_lhs => rw [hz_eq]
            rw [hAffAdd B_σ b_σ (z - b_σ) 0, hLin0 (z - b_σ), add_zero]
          rcases (abs_eq (le_of_lt hc_slice_pos)).mp hBb_abs with hpos | hneg
          · have hpos_det := hDet_pos (fun z hz => by rw [hConst0 z hz, hpos]; linarith)
            rw [hDet0, mul_zero] at hpos_det
            exact lt_irrefl 0 hpos_det
          · have hneg_det := hDet_neg (fun z hz => by rw [hConst0 z hz, hneg]; linarith)
            rw [hDet0, mul_zero] at hneg_det
            exact lt_irrefl 0 hneg_det
      
      have hCar_eq : {y : R3 | y ∈ polyCellSet (ch σ) ∧
          inner ℝ (coreAffGrad r_aff) y = c_rad - r_aff 0} =
          annSurfCarrier (pullbackStarTris b_σ qs_σ) := hStar_σ.2.2.2.2.2.1
      have hSide4 :
          (∀ z ∈ annSurfCarrier (pullbackStarTris b_σ qs_σ), Φ_init z 1 - p.1 = c_rad) ∨
          (∀ z ∈ annSurfCarrier (pullbackStarTris b_σ qs_σ), Φ_init z 1 - p.1 = -c_rad) ∨
          (∀ z ∈ annSurfCarrier (pullbackStarTris b_σ qs_σ), Φ_init z 2 - p.2 = c_rad) ∨
          (∀ z ∈ annSurfCarrier (pullbackStarTris b_σ qs_σ), Φ_init z 2 - p.2 = -c_rad) := by
        have hz_rad_on : ∀ z ∈ annSurfCarrier (pullbackStarTris b_σ qs_σ),
            z ∈ polyCellSet (ch σ) ∧
            max (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|) = c_rad := by
          intro z hz
          rw [← hCar_eq] at hz
          refine ⟨hz.1, ?_⟩
          have hrz : max (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|) = r_aff z := hEq_r hz.1
          rw [hrz, hRiesz r_aff z]
          linarith [hz.2]
        rcases hDiag1 with hd1_le | hd1_ge <;> rcases hDiag2 with hd2_le | hd2_ge
        · 
          refine Or.inr (Or.inl (fun z hz => ?_))
          obtain ⟨hz_c, hz_m⟩ := hz_rad_on z hz
          have h1 := hd1_le z hz_c
          have h2 := hd2_le z hz_c
          have habs2 : |Φ_init z 2 - p.2| ≤ -(Φ_init z 1 - p.1) :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hu1_nonpos : Φ_init z 1 - p.1 ≤ 0 := by
            linarith [abs_nonneg (Φ_init z 2 - p.2)]
          rw [abs_of_nonpos hu1_nonpos, max_eq_left habs2] at hz_m
          linarith
        · 
          refine Or.inr (Or.inr (Or.inl (fun z hz => ?_)))
          obtain ⟨hz_c, hz_m⟩ := hz_rad_on z hz
          have h1 := hd1_le z hz_c
          have h2 := hd2_ge z hz_c
          have habs1 : |Φ_init z 1 - p.1| ≤ Φ_init z 2 - p.2 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hu2_nonneg : 0 ≤ Φ_init z 2 - p.2 :=
            le_trans (abs_nonneg _) habs1
          rw [abs_of_nonneg hu2_nonneg, max_eq_right habs1] at hz_m
          exact hz_m
        · 
          refine Or.inr (Or.inr (Or.inr (fun z hz => ?_)))
          obtain ⟨hz_c, hz_m⟩ := hz_rad_on z hz
          have h1 := hd1_ge z hz_c
          have h2 := hd2_le z hz_c
          have habs1 : |Φ_init z 1 - p.1| ≤ -(Φ_init z 2 - p.2) :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hu2_nonpos : Φ_init z 2 - p.2 ≤ 0 := by
            linarith [abs_nonneg (Φ_init z 1 - p.1)]
          rw [abs_of_nonpos hu2_nonpos, max_eq_right habs1] at hz_m
          linarith
        · 
          refine Or.inl (fun z hz => ?_)
          obtain ⟨hz_c, hz_m⟩ := hz_rad_on z hz
          have h1 := hd1_ge z hz_c
          have h2 := hd2_ge z hz_c
          have habs2 : |Φ_init z 2 - p.2| ≤ Φ_init z 1 - p.1 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hu1_nonneg : 0 ≤ Φ_init z 1 - p.1 :=
            le_trans (abs_nonneg _) habs2
          rw [abs_of_nonneg hu1_nonneg, max_eq_left habs2] at hz_m
          exact hz_m
      exact ⟨(b_σ, qs_σ), hb_lt, ⟨B_σ, hEq_B⟩, hSide4, r_aff, hEq_r, hStar_σ⟩
    let stars : List (List Bool × R3 × List R3) :=
      sigs_act.attach.map fun u => (u.1, Classical.choose (hPerAct u.1 u.2))
    have hMap_fst : stars.map Prod.fst = sigs_act := by
      dsimp [stars]
      simp
    have hConj3_loc : ∀ s ∈ stars,
        |Φ_init s.2.1 0| < c_slice ∧
        (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_init B (polyCellSet (ch s.1))) ∧
        ((∀ z ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2), Φ_init z 1 - p.1 = c_rad) ∨
         (∀ z ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2), Φ_init z 1 - p.1 = -c_rad) ∨
         (∀ z ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2), Φ_init z 2 - p.2 = c_rad) ∨
         (∀ z ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2), Φ_init z 2 - p.2 = -c_rad)) ∧
        (∃ r_aff : R3 →ᵃ[ℝ] ℝ,
          Set.EqOn ρ_init r_aff (polyCellSet (ch s.1)) ∧
          IsSlicePolygonStar (ch s.1) (coreAffGrad r_aff) (c_rad - r_aff 0) 1 s.2.1 s.2.2) := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨u, _, rfl⟩
      exact Classical.choose_spec (hPerAct u.1 u.2)
    refine ⟨stars, ?_, ?_, hConj3_loc, ?_⟩
    · rw [hMap_fst]; exact hNodup_act
    · intro σ; rw [hMap_fst]; exact hMem_act σ
    · ext z
      constructor
      · rintro ⟨t, ht_all, hzt⟩
        rcases List.mem_flatMap.mp ht_all with ⟨s, hs, ht_s⟩
        have hs_fst : s.1 ∈ sigs_act := by
          rw [← hMap_fst]
          exact List.mem_map_of_mem hs
        have hs_int : s.1 ∈ sigs_int := ((hMem_act s.1).mp hs_fst).1
        have hs_amb : s.1 ∈ sigs_amb := hInt_sub_amb s.1 hs_int
        have hSub_W : polyCellSet (ch s.1) ⊆ W_amb := ((hAmb_iff s.1).mp hs_amb).2.2
        have hInt_bound := ((hPerAmb s.1 hs_amb).2.2.2.2.2.2.2.2.2.2).mp hs_int
        obtain ⟨_, _, _, r_aff, hEq_r, hStar_s⟩ := hConj3_loc s hs
        have hz_car : z ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) := ⟨t, ht_s, hzt⟩
        rw [← hStar_s.2.2.2.2.2.1] at hz_car
        refine ⟨(hSub_W hz_car.1).1, (hInt_bound z hz_car.1).1, ?_⟩
        rw [hEq_r hz_car.1, hRiesz r_aff z]
        linarith [hz_car.2]
      · rintro ⟨hzY, hz0, hz_rad⟩
        have hz_half : |ρ_init z - r₀| < (1 / 2 : ℝ) * δ_r := by
          rwa [hz_rad]
        obtain ⟨σ, hσ_int, hz_cell⟩ := (hCover z hzY hz0 hz_half).1
        have hσ_act : σ ∈ sigs_act := (hMem_act σ).mpr ⟨hσ_int, ⟨z, hz_cell, hz_rad⟩⟩
        have hσ_fst : σ ∈ stars.map Prod.fst := by rwa [hMap_fst]
        rcases List.mem_map.mp hσ_fst with ⟨s, hs, hs_fst⟩
        obtain ⟨_, _, _, r_aff, hEq_r, hStar_s⟩ := hConj3_loc s hs
        rw [hs_fst] at hEq_r hStar_s
        have hz_in_P : z ∈ {y : R3 | y ∈ polyCellSet (ch σ) ∧
            inner ℝ (coreAffGrad r_aff) y = c_rad - r_aff 0} := by
          refine ⟨hz_cell, ?_⟩
          have hr_z : r_aff z = c_rad := (hEq_r hz_cell).symm.trans hz_rad
          linarith [hRiesz r_aff z]
        rw [hStar_s.2.2.2.2.2.1] at hz_in_P
        rcases hz_in_P with ⟨t, ht_s, hzt⟩
        exact ⟨t, List.mem_flatMap.mpr ⟨s, hs, ht_s⟩, hzt⟩

  obtain ⟨stars, hConj1, hConj2, hConj3, hConj4⟩ := hStep1
  let K_all : List AnnTri3 := starsTriList stars

  
  
  
  
  have hStars_nd : stars.Nodup := List.Nodup.of_map Prod.fst hConj1
  have hStars_fst_inj : ∀ s₁ ∈ stars, ∀ s₂ ∈ stars, s₁.1 = s₂.1 → s₁ = s₂ :=
    (List.nodup_map_iff_inj_on hStars_nd).mp hConj1

  have hStarAmb : ∀ s ∈ stars, s.1 ∈ sigs_int ∧ s.1 ∈ sigs_amb ∧ s.1.length = planes.length := by
    intro s hs
    have hs_int : s.1 ∈ sigs_int := ((hConj2 s.1).mp (List.mem_map_of_mem hs)).1
    have hs_amb : s.1 ∈ sigs_amb := hInt_sub_amb s.1 hs_int
    exact ⟨hs_int, hs_amb, ((hAmb_iff s.1).mp hs_amb).1⟩

  have hStarSliceEq : ∀ s ∈ stars,
      annSurfCarrier (pullbackStarTris s.2.1 s.2.2) =
        {z : R3 | z ∈ polyCellSet (ch s.1) ∧ ρ_init z = c_rad} ∧
      Convex ℝ (annSurfCarrier (pullbackStarTris s.2.1 s.2.2)) := by
    intro s hs
    obtain ⟨_, _, _, r_aff, hEq_r, hStar_s⟩ := hConj3 s hs
    have hEq_car : annSurfCarrier (pullbackStarTris s.2.1 s.2.2) =
        {y : R3 | y ∈ polyCellSet (ch s.1) ∧ inner ℝ (coreAffGrad r_aff) y = c_rad - r_aff 0} :=
      hStar_s.2.2.2.2.2.1.symm
    refine ⟨?_, ?_⟩
    · rw [hEq_car]
      ext z
      constructor
      · rintro ⟨hz_c, hz_in⟩
        refine ⟨hz_c, ?_⟩
        rw [hEq_r hz_c, hRiesz r_aff z]
        linarith
      · rintro ⟨hz_c, hz_r⟩
        refine ⟨hz_c, ?_⟩
        have hr : r_aff z = c_rad := (hEq_r hz_c).symm.trans hz_r
        linarith [hRiesz r_aff z]
    · rw [hEq_car]
      intro x hx y hy a b ha hb hab
      refine ⟨?_, ?_⟩
      · intro q hq
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        calc a * inner ℝ q.1 x + b * inner ℝ q.1 y
            ≤ a * q.2 + b * q.2 :=
              add_le_add (mul_le_mul_of_nonneg_left (hx.1 q hq) ha)
                (mul_le_mul_of_nonneg_left (hy.1 q hq) hb)
          _ = (a + b) * q.2 := by ring
          _ = q.2 := by rw [hab, one_mul]
      · rw [inner_add_right, inner_smul_right, inner_smul_right, hx.2, hy.2]
        calc a * (c_rad - r_aff 0) + b * (c_rad - r_aff 0)
            = (a + b) * (c_rad - r_aff 0) := by ring
          _ = c_rad - r_aff 0 := by rw [hab, one_mul]

  
  have hConj9 : ∀ s₁ ∈ stars, ∀ s₂ ∈ stars, s₁.2.1 = s₂.2.1 → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ hEq_b
    obtain ⟨_, _, _, _, _, hStar₁⟩ := hConj3 s₁ hs₁
    obtain ⟨_, _, _, _, _, hStar₂⟩ := hConj3 s₂ hs₂
    have hb₁ : s₁.2.1 ∈ interior (polyCellSet (ch s₁.1)) := hStar₁.2.2.1
    have hb₂ : s₁.2.1 ∈ polyCellSet (ch s₂.1) := by
      rw [hEq_b]; exact interior_subset hStar₂.2.2.1
    by_contra hne_s
    have hne_fst : s₁.1 ≠ s₂.1 := fun heq => hne_s (hStars_fst_inj s₁ hs₁ s₂ hs₂ heq)
    exact hChSep s₁.1 s₂.1 (hStarAmb s₁ hs₁).2.2 (hStarAmb s₂ hs₂).2.2 hne_fst s₁.2.1 hb₁ hb₂

  
  have hConj10 : ∀ s₁ ∈ stars, ∀ s₂ ∈ stars, ∀ q ∈ s₂.2.2, s₁.2.1 ≠ q := by
    intro s₁ hs₁ s₂ hs₂ q hq hEq
    obtain ⟨_, _, _, _, _, hStar₁⟩ := hConj3 s₁ hs₁
    obtain ⟨_, _, _, _, _, hStar₂⟩ := hConj3 s₂ hs₂
    have hb₁ : s₁.2.1 ∈ interior (polyCellSet (ch s₁.1)) := hStar₁.2.2.1
    obtain ⟨hq_P, _, p₁, hp₁, _, _, hp₁_eq, _⟩ := hStar₂.2.2.2.2.1 q hq
    have hq_cell : s₁.2.1 ∈ polyCellSet (ch s₂.1) := by rw [hEq]; exact hq_P.1
    have heq_fst : s₁.1 = s₂.1 := by
      by_contra hne_fst
      exact hChSep s₁.1 s₂.1 (hStarAmb s₁ hs₁).2.2 (hStarAmb s₂ hs₂).2.2 hne_fst s₁.2.1 hb₁ hq_cell
    rw [heq_fst, hEq, hCellInt (ch s₂.1) (hChNeZero s₂.1)] at hb₁
    linarith [hb₁ p₁ hp₁]

  
  have hConj7 : ∀ t ∈ K_all, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro t ht
    rcases List.mem_flatMap.mp ht with ⟨s, hs, ht_s⟩
    obtain ⟨_, _, _, _, _, hStar_s⟩ := hConj3 s hs
    exact hStar_s.2.2.2.2.2.2.2.2.2.2.1 t ht_s

  
  have hConj5 : K_all.Nodup := by
    dsimp [K_all, starsTriList]
    rw [List.nodup_flatMap]
    refine ⟨fun s hs => ?_, hStars_nd.pairwise_of_forall_ne fun s₁ hs₁ s₂ hs₂ hne => ?_⟩
    · obtain ⟨_, _, _, _, _, hStar_s⟩ := hConj3 s hs
      exact hStar_s.2.2.2.2.2.2.2.2.1
    · change List.Disjoint _ _
      rw [List.disjoint_left]
      intro t ht₁ ht₂
      rcases List.mem_map.mp ht₁ with ⟨_, _, hEq₁⟩
      rcases List.mem_map.mp ht₂ with ⟨_, _, hEq₂⟩
      have hb_eq : s₁.2.1 = s₂.2.1 :=
        (Prod.mk.inj hEq₁).1.trans (Prod.mk.inj hEq₂).1.symm
      exact hne (hConj9 s₁ hs₁ s₂ hs₂ hb_eq)

  
  have hPerturbTwo : ∀ (H : PolyCell3) (y x₁ x₂ : R3),
      (∀ q ∈ H, inner ℝ q.1 y < q.2 ∨
        (inner ℝ q.1 y = q.2 ∧ inner ℝ q.1 x₁ = q.2 ∧ inner ℝ q.1 x₂ = q.2)) →
      ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
        (1 - δ) • y + δ • x₁ ∈ polyCellSet H ∧
        (1 - δ) • y + δ • x₂ ∈ polyCellSet H := by
    clear * -
    intro H y x₁ x₂ hH
    have hAll : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
        (1 - δ) • y + δ • x₁ ∈ polyCellSet H ∧
        (1 - δ) • y + δ • x₂ ∈ polyCellSet H := by
      induction H with
      | nil =>
          exact ⟨1, zero_lt_one, fun _ _ => ⟨by simp [polyCellSet], by simp [polyCellSet]⟩⟩
      | cons q qs ih =>
          obtain ⟨δ_qs, hδ_qs, hSub_qs⟩ :=
            ih (fun r hr => hH r (List.mem_cons_of_mem q hr))
          rcases hH q List.mem_cons_self with hlt | ⟨heq_y, heq₁, heq₂⟩
          · let gap : ℝ := q.2 - inner ℝ q.1 y
            have hgap : 0 < gap := sub_pos.mpr hlt
            let a₁ : ℝ := |inner ℝ q.1 (x₁ - y)|
            let a₂ : ℝ := |inner ℝ q.1 (x₂ - y)|
            let M : ℝ := max a₁ a₂ + 1
            have ha₁_nn : 0 ≤ a₁ := abs_nonneg _
            have ha₁_le : a₁ ≤ max a₁ a₂ := le_max_left a₁ a₂
            have ha₂_le : a₂ ≤ max a₁ a₂ := le_max_right a₁ a₂
            have hM : 0 < M := by dsimp [M]; linarith
            refine ⟨min δ_qs (gap / M), lt_min hδ_qs (div_pos hgap hM), fun δ hδ => ?_⟩
            have hδ_pos : 0 < δ := hδ.1
            have hδ_lt_qs : δ < δ_qs := lt_of_lt_of_le hδ.2 (min_le_left _ _)
            have hδ_lt_gm : δ < gap / M := lt_of_lt_of_le hδ.2 (min_le_right _ _)
            have hδM : δ * M < gap := (lt_div_iff₀ hM).mp hδ_lt_gm
            obtain ⟨hm₁, hm₂⟩ := hSub_qs δ ⟨hδ_pos, hδ_lt_qs⟩
            have hStep : ∀ (x : R3), |inner ℝ q.1 (x - y)| ≤ M - 1 →
                inner ℝ q.1 ((1 - δ) • y + δ • x) ≤ q.2 := by
              intro x hx_le
              have hcomb : (1 - δ) • y + δ • x = y + δ • (x - y) := by
                clear * -; ext idx; simp; ring
              rw [hcomb, inner_add_right, inner_smul_right]
              have hle1 : inner ℝ q.1 (x - y) ≤ |inner ℝ q.1 (x - y)| := le_abs_self _
              have hle2 : δ * inner ℝ q.1 (x - y) ≤ δ * M :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ_pos)
              dsimp [gap] at hδM
              linarith
            refine ⟨fun r hr => ?_, fun r hr => ?_⟩
            · rcases List.mem_cons.mp hr with rfl | hr_qs
              · exact hStep x₁ (by dsimp [M, a₁] at ha₁_le ⊢; linarith)
              · exact hm₁ r hr_qs
            · rcases List.mem_cons.mp hr with rfl | hr_qs
              · exact hStep x₂ (by dsimp [M, a₂] at ha₂_le ⊢; linarith)
              · exact hm₂ r hr_qs
          · refine ⟨δ_qs, hδ_qs, fun δ hδ => ?_⟩
            obtain ⟨hm₁, hm₂⟩ := hSub_qs δ hδ
            refine ⟨fun r hr => ?_, fun r hr => ?_⟩
            · rcases List.mem_cons.mp hr with rfl | hr_qs
              · rw [inner_add_right, inner_smul_right, inner_smul_right, heq_y, heq₁]
                linarith [show (1 - δ) * r.2 + δ * r.2 = r.2 by ring]
              · exact hm₁ r hr_qs
            · rcases List.mem_cons.mp hr with rfl | hr_qs
              · rw [inner_add_right, inner_smul_right, inner_smul_right, heq_y, heq₂]
                linarith [show (1 - δ) * r.2 + δ * r.2 = r.2 by ring]
              · exact hm₂ r hr_qs
    obtain ⟨δ₀, hδ₀, hAll₀⟩ := hAll
    let δ : ℝ := min (1 / 2) (δ₀ / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hδ_lt0 : δ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact ⟨δ, ⟨hδ_pos, hδ_lt1⟩, hAll₀ δ ⟨hδ_pos, hδ_lt0⟩⟩

  
  have hMidExtTransfer : ∀ s₀ ∈ stars, ∀ q ∈ s₀.2.2, ∀ s ∈ stars,
      q ∈ polyCellSet (ch s.1) →
      q ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) ∧
      ∀ x₁ ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2),
      ∀ x₂ ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2),
        q = (1 / 2 : ℝ) • (x₁ + x₂) → x₁ = x₂ := by
    intro s₀ hs₀ q hq_s₀ s hs hq_cell_s
    obtain ⟨_, _, _, r_aff₀, _, hStar₀⟩ := hConj3 s₀ hs₀
    have hq_P₀_raw := (hStar₀.2.2.2.2.1 q hq_s₀).1
    have hq_car₀ : q ∈ annSurfCarrier (pullbackStarTris s₀.2.1 s₀.2.2) := by
      rwa [← hStar₀.2.2.2.2.2.1]
    have hq_rad : ρ_init q = c_rad := by
      rw [(hStarSliceEq s₀ hs₀).1] at hq_car₀
      exact hq_car₀.2
    have hq_car_s : q ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) := by
      rw [(hStarSliceEq s hs).1]
      exact ⟨hq_cell_s, hq_rad⟩
    refine ⟨hq_car_s, fun x₁ hx₁ x₂ hx₂ hq_mid => ?_⟩
    have hx₁_cell : x₁ ∈ polyCellSet (ch s.1) := by
      rw [(hStarSliceEq s hs).1] at hx₁; exact hx₁.1
    have hx₂_cell : x₂ ∈ polyCellSet (ch s.1) := by
      rw [(hStarSliceEq s hs).1] at hx₂; exact hx₂.1
    have hHyp : ∀ r ∈ ch s₀.1, inner ℝ r.1 q < r.2 ∨
        (inner ℝ r.1 q = r.2 ∧ inner ℝ r.1 x₁ = r.2 ∧ inner ℝ r.1 x₂ = r.2) := by
      intro r hr
      rcases lt_or_eq_of_le (hq_P₀_raw.1 r hr) with hlt | heq
      · exact Or.inl hlt
      · right
        have hmid_in : inner ℝ r.1 q = (1 / 2 : ℝ) * (inner ℝ r.1 x₁ + inner ℝ r.1 x₂) := by
          rw [hq_mid, inner_smul_right, inner_add_right]
        rcases hChSignAlt s₀.1 s.1 (hStarAmb s₀ hs₀).2.2 (hStarAmb s hs).2.2 r hr with hr_p | hr_m
        · have h1 := hx₁_cell r hr_p
          have h2 := hx₂_cell r hr_p
          exact ⟨heq, by linarith, by linarith⟩
        · have h1 := hx₁_cell (-r.1, -r.2) hr_m
          have h2 := hx₂_cell (-r.1, -r.2) hr_m
          simp only [inner_neg_left] at h1 h2
          exact ⟨heq, by linarith, by linarith⟩
    obtain ⟨δ, hδ, hz₁_cell₀, hz₂_cell₀⟩ := hPerturbTwo (ch s₀.1) q x₁ x₂ hHyp
    let z₁ : R3 := (1 - δ) • q + δ • x₁
    let z₂ : R3 := (1 - δ) • q + δ • x₂
    have hConv_s := (hStarSliceEq s hs).2
    have hz₁_Ps : z₁ ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) :=
      hConv_s hq_car_s hx₁ (by linarith [hδ.2]) (le_of_lt hδ.1) (by ring)
    have hz₂_Ps : z₂ ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) :=
      hConv_s hq_car_s hx₂ (by linarith [hδ.2]) (le_of_lt hδ.1) (by ring)
    have hz₁_rad : ρ_init z₁ = c_rad := by rw [(hStarSliceEq s hs).1] at hz₁_Ps; exact hz₁_Ps.2
    have hz₂_rad : ρ_init z₂ = c_rad := by rw [(hStarSliceEq s hs).1] at hz₂_Ps; exact hz₂_Ps.2
    have hz₁_P₀ : z₁ ∈ {y : R3 | y ∈ polyCellSet (ch s₀.1) ∧
        inner ℝ (coreAffGrad r_aff₀) y = c_rad - r_aff₀ 0} := by
      rw [hStar₀.2.2.2.2.2.1, (hStarSliceEq s₀ hs₀).1]
      exact ⟨hz₁_cell₀, hz₁_rad⟩
    have hz₂_P₀ : z₂ ∈ {y : R3 | y ∈ polyCellSet (ch s₀.1) ∧
        inner ℝ (coreAffGrad r_aff₀) y = c_rad - r_aff₀ 0} := by
      rw [hStar₀.2.2.2.2.2.1, (hStarSliceEq s₀ hs₀).1]
      exact ⟨hz₂_cell₀, hz₂_rad⟩
    have hz_mid : q = (1 / 2 : ℝ) • (z₁ + z₂) := by
      dsimp only [z₁, z₂]
      clear * - hq_mid
      rw [hq_mid]
      ext idx; simp; ring
    have hz_eq : z₁ = z₂ := (hStar₀.2.2.2.2.1 q hq_s₀).2.1 z₁ hz₁_P₀ z₂ hz₂_P₀ hz_mid
    have hsub_z : δ • (x₁ - x₂) = 0 := by
      calc δ • (x₁ - x₂) = z₁ - z₂ := by dsimp only [z₁, z₂]; clear * -; ext idx; simp; ring
        _ = 0 := sub_eq_zero.mpr hz_eq
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub_z).resolve_left (ne_of_gt hδ.1))

  
  have hEndExt : ∀ (P_set : Set R3) (v u_a u_b : R3) (α : ℝ),
      Convex ℝ P_set →
      (∀ x₁ ∈ P_set, ∀ x₂ ∈ P_set, v = (1 / 2 : ℝ) • (x₁ + x₂) → x₁ = x₂) →
      u_a ∈ P_set → u_b ∈ P_set → u_a ≠ u_b →
      α ∈ Set.Icc (0 : ℝ) 1 →
      v = (1 - α) • u_a + α • u_b →
      α = 0 ∨ α = 1 := by
    clear * -
    intro P_set v u_a u_b α hConv hMid u_a_in u_b_in hne hα hv_eq
    rcases eq_or_lt_of_le hα.1 with h0 | hgt0
    · exact Or.inl h0.symm
    · rcases eq_or_lt_of_le hα.2 with h1 | hlt1
      · exact Or.inr h1
      · exfalso
        let η : ℝ := min α (1 - α) / 2
        have hη_pos : 0 < η := div_pos (lt_min hgt0 (by linarith)) (by norm_num)
        have hη_le1 : η ≤ α / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have hη_le2 : η ≤ (1 - α) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        let x₁ : R3 := (1 - (α + η)) • u_a + (α + η) • u_b
        let x₂ : R3 := (1 - (α - η)) • u_a + (α - η) • u_b
        have hx₁_in : x₁ ∈ P_set := hConv u_a_in u_b_in (by linarith) (by linarith) (by ring)
        have hx₂_in : x₂ ∈ P_set := hConv u_a_in u_b_in (by linarith) (by linarith) (by ring)
        have hv_mid : v = (1 / 2 : ℝ) • (x₁ + x₂) := by
          rw [hv_eq]; dsimp only [x₁, x₂]; clear * -; ext idx; simp; ring
        have hx_eq : x₁ = x₂ := hMid x₁ hx₁_in x₂ hx₂_in hv_mid
        have hdiff : (2 * η) • (u_b - u_a) = 0 := by
          calc (2 * η) • (u_b - u_a) = x₁ - x₂ := by dsimp only [x₁, x₂]; clear * -; ext idx; simp; ring
            _ = 0 := sub_eq_zero.mpr hx_eq
        have hub_eq : u_b = u_a :=
          sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (by linarith))
        exact hne hub_eq.symm

  
  have hTriBary : ∀ t : AnnTri3, ∀ y : R3,
      y ∈ annTriSet t ↔
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          y = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := by
    clear * -
    intro t
    let B : Set R3 := {y : R3 | ∃ w₀ w₁ w₂ : ℝ,
      0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        y = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2}
    have hSub_verts : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ B := by
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    have hConv_B : Convex ℝ B := by
      rintro x ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, rfl⟩
        z ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvsum, rfl⟩ a b ha hb hab
      refine ⟨a * u₀ + b * v₀, a * u₁ + b * v₁, a * u₂ + b * v₂,
        add_nonneg (mul_nonneg ha hu₀) (mul_nonneg hb hv₀),
        add_nonneg (mul_nonneg ha hu₁) (mul_nonneg hb hv₁),
        add_nonneg (mul_nonneg ha hu₂) (mul_nonneg hb hv₂),
        by calc (a * u₀ + b * v₀) + (a * u₁ + b * v₁) + (a * u₂ + b * v₂)
            = a * (u₀ + u₁ + u₂) + b * (v₀ + v₁ + v₂) := by ring
          _ = 1 := by rw [husum, hvsum]; linarith,
        by clear * -; ext idx; simp; ring⟩
    have hSub_left : annTriSet t ⊆ B := convexHull_min hSub_verts hConv_B
    have hSub_right : B ⊆ annTriSet t := by
      rintro y ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, rfl⟩
      have ht0 : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have ht1 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have ht2 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have hConv_T : Convex ℝ (annTriSet t) := convex_convexHull ℝ _
      rcases eq_or_lt_of_le (add_nonneg hw₁ hw₂) with hzero | hpos
      · have hw₁0 : w₁ = 0 := by linarith
        have hw₂0 : w₂ = 0 := by linarith
        have hw₀1 : w₀ = 1 := by linarith
        rw [hw₀1, hw₁0, hw₂0]
        simpa using ht0
      · let s : ℝ := w₁ + w₂
        have hs_ne : s ≠ 0 := ne_of_gt hpos
        have hq : (w₁ / s) • t.2.1 + (w₂ / s) • t.2.2 ∈ annTriSet t :=
          hConv_T ht1 ht2 (div_nonneg hw₁ (le_of_lt hpos)) (div_nonneg hw₂ (le_of_lt hpos))
            (by dsimp [s]; field_simp [hs_ne])
        have hy_T : w₀ • t.1 + s • ((w₁ / s) • t.2.1 + (w₂ / s) • t.2.2) ∈ annTriSet t :=
          hConv_T ht0 hq hw₀ (le_of_lt hpos) (by dsimp [s]; linarith)
        have hEq_y : w₀ • t.1 + s • ((w₁ / s) • t.2.1 + (w₂ / s) • t.2.2) =
            w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne,
            mul_div_cancel₀ _ hs_ne, add_assoc]
        rwa [hEq_y] at hy_T
    intro y
    exact ⟨fun hy => hSub_left hy, fun hy => hSub_right hy⟩

  have hTriVertsDist : ∀ t ∈ K_all, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
    intro t ht
    have hnc := hConj7 t ht
    refine ⟨fun h12 => hnc ?_, fun h23 => hnc ?_, fun h13 => hnc ?_⟩
    · rw [h12, Set.insert_eq_of_mem (by simp)]; exact collinear_pair ℝ _ _
    · rw [h23, show ({t.1, t.2.2, t.2.2} : Set R3) = {t.1, t.2.2} by ext; simp]
      exact collinear_pair ℝ _ _
    · rw [h13, show ({t.2.2, t.2.1, t.2.2} : Set R3) = {t.2.1, t.2.2} by ext; simp [or_comm]]
      exact collinear_pair ℝ _ _

  
  have hConj11 : ∀ s ∈ stars, ∀ q : R3,
      (∃ s₀ ∈ stars, q ∈ s₀.2.2) → q ∈ polyCellSet (ch s.1) → q ∈ s.2.2 := by
    clear hPerAmb hCover hAmb_iff hCol_z hCol_x
    rintro s hs q ⟨s₀, hs₀, hq_s₀⟩ hq_cell
    obtain ⟨hq_Ps, hMid_s⟩ := hMidExtTransfer s₀ hs₀ q hq_s₀ s hs hq_cell
    rcases hq_Ps with ⟨t, ht_s, hqt⟩
    have ht_all : t ∈ K_all := List.mem_flatMap.mpr ⟨s, hs, ht_s⟩
    obtain ⟨hne12, hne23, hne13⟩ := hTriVertsDist t ht_all
    have hTri_sub : annTriSet t ⊆ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) :=
      fun z hz => ⟨t, ht_s, hz⟩
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, hq_bary⟩ := (hTriBary t q).mp hqt
    have hNo01 : ¬ (0 < w₀ ∧ 0 < w₁) := by
      rintro ⟨hp₀, hp₁⟩
      let η : ℝ := min w₀ w₁ / 2
      have hη_pos : 0 < η := div_pos (lt_min hp₀ hp₁) (by norm_num)
      have hη0 : η ≤ w₀ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hη1 : η ≤ w₁ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      let x₁ : R3 := (w₀ + η) • t.1 + (w₁ - η) • t.2.1 + w₂ • t.2.2
      let x₂ : R3 := (w₀ - η) • t.1 + (w₁ + η) • t.2.1 + w₂ • t.2.2
      have hx₁ : x₁ ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) :=
        hTri_sub ((hTriBary t x₁).mpr ⟨w₀ + η, w₁ - η, w₂, by linarith, by linarith, hw₂, by linarith, rfl⟩)
      have hx₂ : x₂ ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) :=
        hTri_sub ((hTriBary t x₂).mpr ⟨w₀ - η, w₁ + η, w₂, by linarith, by linarith, hw₂, by linarith, rfl⟩)
      have hmid : q = (1 / 2 : ℝ) • (x₁ + x₂) := by
        rw [hq_bary]; dsimp only [x₁, x₂]; clear * -; ext idx; simp; ring
      have hEq := hMid_s x₁ hx₁ x₂ hx₂ hmid
      have hdiff : (2 * η) • (t.1 - t.2.1) = 0 := by
        calc (2 * η) • (t.1 - t.2.1) = x₁ - x₂ := by dsimp only [x₁, x₂]; clear * -; ext idx; simp; ring
          _ = 0 := sub_eq_zero.mpr hEq
      exact hne12 (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (by linarith)))
    have hNo02 : ¬ (0 < w₀ ∧ 0 < w₂) := by
      rintro ⟨hp₀, hp₂⟩
      let η : ℝ := min w₀ w₂ / 2
      have hη_pos : 0 < η := div_pos (lt_min hp₀ hp₂) (by norm_num)
      have hη0 : η ≤ w₀ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hη2 : η ≤ w₂ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      let x₁ : R3 := (w₀ + η) • t.1 + w₁ • t.2.1 + (w₂ - η) • t.2.2
      let x₂ : R3 := (w₀ - η) • t.1 + w₁ • t.2.1 + (w₂ + η) • t.2.2
      have hx₁ : x₁ ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) :=
        hTri_sub ((hTriBary t x₁).mpr ⟨w₀ + η, w₁, w₂ - η, by linarith, hw₁, by linarith, by linarith, rfl⟩)
      have hx₂ : x₂ ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) :=
        hTri_sub ((hTriBary t x₂).mpr ⟨w₀ - η, w₁, w₂ + η, by linarith, hw₁, by linarith, by linarith, rfl⟩)
      have hmid : q = (1 / 2 : ℝ) • (x₁ + x₂) := by
        rw [hq_bary]; dsimp only [x₁, x₂]; clear * -; ext idx; simp; ring
      have hEq := hMid_s x₁ hx₁ x₂ hx₂ hmid
      have hdiff : (2 * η) • (t.1 - t.2.2) = 0 := by
        calc (2 * η) • (t.1 - t.2.2) = x₁ - x₂ := by dsimp only [x₁, x₂]; clear * -; ext idx; simp; ring
          _ = 0 := sub_eq_zero.mpr hEq
      exact hne13 (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (by linarith)))
    have hNo12 : ¬ (0 < w₁ ∧ 0 < w₂) := by
      rintro ⟨hp₁, hp₂⟩
      let η : ℝ := min w₁ w₂ / 2
      have hη_pos : 0 < η := div_pos (lt_min hp₁ hp₂) (by norm_num)
      have hη1 : η ≤ w₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hη2 : η ≤ w₂ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      let x₁ : R3 := w₀ • t.1 + (w₁ + η) • t.2.1 + (w₂ - η) • t.2.2
      let x₂ : R3 := w₀ • t.1 + (w₁ - η) • t.2.1 + (w₂ + η) • t.2.2
      have hx₁ : x₁ ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) :=
        hTri_sub ((hTriBary t x₁).mpr ⟨w₀, w₁ + η, w₂ - η, hw₀, by linarith, by linarith, by linarith, rfl⟩)
      have hx₂ : x₂ ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) :=
        hTri_sub ((hTriBary t x₂).mpr ⟨w₀, w₁ - η, w₂ + η, hw₀, by linarith, by linarith, by linarith, rfl⟩)
      have hmid : q = (1 / 2 : ℝ) • (x₁ + x₂) := by
        rw [hq_bary]; dsimp only [x₁, x₂]; clear * -; ext idx; simp; ring
      have hEq := hMid_s x₁ hx₁ x₂ hx₂ hmid
      have hdiff : (2 * η) • (t.2.1 - t.2.2) = 0 := by
        calc (2 * η) • (t.2.1 - t.2.2) = x₁ - x₂ := by dsimp only [x₁, x₂]; clear * -; ext idx; simp; ring
          _ = 0 := sub_eq_zero.mpr hEq
      exact hne23 (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (by linarith)))
    rcases List.mem_map.mp ht_s with ⟨j, _, ht_eq⟩
    have hNotCent : q ≠ t.1 := by
      rw [← ht_eq]
      exact fun hEq => hConj10 s hs s₀ hs₀ q hq_s₀ hEq.symm
    have hw₀_zero : w₀ = 0 := by
      rcases eq_or_lt_of_le hw₀ with h0 | hp₀
      · exact h0.symm
      · exfalso
        have hw₁0 : w₁ = 0 := by
          rcases eq_or_lt_of_le hw₁ with h1 | hp₁
          · exact h1.symm
          · exact False.elim (hNo01 ⟨hp₀, hp₁⟩)
        have hw₂0 : w₂ = 0 := by
          rcases eq_or_lt_of_le hw₂ with h2 | hp₂
          · exact h2.symm
          · exact False.elim (hNo02 ⟨hp₀, hp₂⟩)
        have hw₀1 : w₀ = 1 := by linarith
        rw [hw₀1, hw₁0, hw₂0] at hq_bary
        simp only [one_smul, zero_smul, add_zero] at hq_bary
        exact hNotCent hq_bary
    rcases eq_or_lt_of_le hw₁ with hw₁0 | hp₁
    · have hw₂1 : w₂ = 1 := by linarith
      rw [hw₀_zero, ← hw₁0, hw₂1] at hq_bary
      simp only [zero_smul, one_smul, zero_add] at hq_bary
      rw [hq_bary, ← ht_eq]
      exact List.getElem_mem _
    · have hw₂0 : w₂ = 0 := by
        rcases eq_or_lt_of_le hw₂ with h2 | hp₂
        · exact h2.symm
        · exact False.elim (hNo12 ⟨hp₁, hp₂⟩)
      have hw₁1 : w₁ = 1 := by linarith
      rw [hw₀_zero, hw₁1, hw₂0] at hq_bary
      simp only [zero_smul, one_smul, zero_add, add_zero] at hq_bary
      rw [hq_bary, ← ht_eq]
      exact List.getElem_mem _

  
  have hConj8 : ∀ t₁ ∈ K_all, ∀ t₂ ∈ K_all,
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    clear hPerAmb hCover hAmb_iff hCol_z hCol_x
    intro t₁ ht₁ t₂ ht₂
    apply Set.Subset.antisymm
    · intro y ⟨hy₁, hy₂⟩
      rcases List.mem_flatMap.mp ht₁ with ⟨s₁, hs₁, ht₁_s⟩
      rcases List.mem_flatMap.mp ht₂ with ⟨s₂, hs₂, ht₂_s⟩
      by_cases hs_eq : s₁ = s₂
      · subst hs_eq
        obtain ⟨_, _, _, _, _, hStar₁⟩ := hConj3 s₁ hs₁
        rw [← hStar₁.2.2.2.2.2.2.2.2.2.2.2.2 t₁ ht₁_s t₂ ht₂_s]
        exact ⟨hy₁, hy₂⟩
      · have hne_fst : s₁.1 ≠ s₂.1 := fun heq => hs_eq (hStars_fst_inj s₁ hs₁ s₂ hs₂ heq)
        obtain ⟨_, _, _, r_aff₁, hEq_r₁, hStar₁⟩ := hConj3 s₁ hs₁
        obtain ⟨_, _, _, r_aff₂, hEq_r₂, hStar₂⟩ := hConj3 s₂ hs₂
        have hy_Ps₁ : y ∈ annSurfCarrier (pullbackStarTris s₁.2.1 s₁.2.2) := ⟨t₁, ht₁_s, hy₁⟩
        have hy_Ps₂ : y ∈ annSurfCarrier (pullbackStarTris s₂.2.1 s₂.2.2) := ⟨t₂, ht₂_s, hy₂⟩
        have hy_c₁ : y ∈ polyCellSet (ch s₁.1) := by
          rw [(hStarSliceEq s₁ hs₁).1] at hy_Ps₁; exact hy_Ps₁.1
        have hy_c₂ : y ∈ polyCellSet (ch s₂.1) := by
          rw [(hStarSliceEq s₂ hs₂).1] at hy_Ps₂; exact hy_Ps₂.1
        
        have hZeroApex : ∀ (sa sb : List Bool × R3 × List R3) (hsa : sa ∈ stars) (hsb : sb ∈ stars),
            sa.1 ≠ sb.1 → ∀ t_a ∈ pullbackStarTris sa.2.1 sa.2.2,
            y ∈ annTriSet t_a → y ∈ polyCellSet (ch sb.1) →
            ∃ α ∈ Set.Icc (0 : ℝ) 1, y = (1 - α) • t_a.2.1 + α • t_a.2.2 := by
          intro sa sb hsa hsb hne_ab t_a hta hy_ta hy_cb
          obtain ⟨_, _, _, _, _, hStara⟩ := hConj3 sa hsa
          rcases List.mem_map.mp hta with ⟨ja, _, hta_eq⟩
          obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, hy_b⟩ := (hTriBary t_a y).mp hy_ta
          have hba_int : t_a.1 ∈ interior (polyCellSet (ch sa.1)) := by
            rw [← hta_eq]; exact hStara.2.2.1
          have hqa_c : t_a.2.1 ∈ polyCellSet (ch sa.1) := by
            have hm : t_a.2.1 ∈ sa.2.2 := by rw [← hta_eq]; exact List.getElem_mem _
            exact (hStara.2.2.2.2.1 _ hm).1.1
          have hqb_c : t_a.2.2 ∈ polyCellSet (ch sa.1) := by
            have hm : t_a.2.2 ∈ sa.2.2 := by rw [← hta_eq]; exact List.getElem_mem _
            exact (hStara.2.2.2.2.1 _ hm).1.1
          have hw₀_zero : w₀ = 0 := by
            rcases eq_or_lt_of_le hw₀ with h0 | hp₀
            · exact h0.symm
            · exfalso
              have hy_int : y ∈ interior (polyCellSet (ch sa.1)) := by
                rw [hCellInt (ch sa.1) (hChNeZero sa.1)] at hba_int ⊢
                intro r hr
                rw [hy_b, inner_add_right, inner_add_right, inner_smul_right,
                  inner_smul_right, inner_smul_right]
                have hlt0 : w₀ * inner ℝ r.1 t_a.1 < w₀ * r.2 :=
                  mul_lt_mul_of_pos_left (hba_int r hr) hp₀
                have hle1 : w₁ * inner ℝ r.1 t_a.2.1 ≤ w₁ * r.2 :=
                  mul_le_mul_of_nonneg_left (hqa_c r hr) hw₁
                have hle2 : w₂ * inner ℝ r.1 t_a.2.2 ≤ w₂ * r.2 :=
                  mul_le_mul_of_nonneg_left (hqb_c r hr) hw₂
                calc w₀ * inner ℝ r.1 t_a.1 + w₁ * inner ℝ r.1 t_a.2.1 +
                      w₂ * inner ℝ r.1 t_a.2.2
                    < w₀ * r.2 + w₁ * r.2 + w₂ * r.2 := by linarith
                  _ = (w₀ + w₁ + w₂) * r.2 := by ring
                  _ = r.2 := by rw [hwsum, one_mul]
              exact hChSep sa.1 sb.1 (hStarAmb sa hsa).2.2 (hStarAmb sb hsb).2.2 hne_ab y hy_int hy_cb
          refine ⟨w₂, ⟨hw₂, by linarith⟩, ?_⟩
          have hw₁_eq : w₁ = 1 - w₂ := by linarith
          rw [hw₀_zero, hw₁_eq] at hy_b
          simpa using hy_b
        obtain ⟨α₁, hα₁, hy_seg₁⟩ := hZeroApex s₁ s₂ hs₁ hs₂ hne_fst t₁ ht₁_s hy₁ hy_c₂
        obtain ⟨α₂, hα₂, hy_seg₂⟩ := hZeroApex s₂ s₁ hs₂ hs₁ hne_fst.symm t₂ ht₂_s hy₂ hy_c₁
        rcases List.mem_map.mp ht₁_s with ⟨j₁, _, ht₁_eq⟩
        rcases List.mem_map.mp ht₂_s with ⟨j₂, _, ht₂_eq⟩
        let q₁a := t₁.2.1
        let q₁b := t₁.2.2
        let q₂a := t₂.2.1
        let q₂b := t₂.2.2
        have hq₁a_mem : q₁a ∈ s₁.2.2 := by dsimp [q₁a]; rw [← ht₁_eq]; exact List.getElem_mem _
        have hq₁b_mem : q₁b ∈ s₁.2.2 := by dsimp [q₁b]; rw [← ht₁_eq]; exact List.getElem_mem _
        have hq₂a_mem : q₂a ∈ s₂.2.2 := by dsimp [q₂a]; rw [← ht₂_eq]; exact List.getElem_mem _
        have hq₂b_mem : q₂b ∈ s₂.2.2 := by dsimp [q₂b]; rw [← ht₂_eq]; exact List.getElem_mem _
        have hq₁_ne : q₁a ≠ q₁b := (hTriVertsDist t₁ ht₁).2.1
        have hq₂_ne : q₂a ≠ q₂b := (hTriVertsDist t₂ ht₂).2.1
        have hq₁a_P₁ : q₁a ∈ annSurfCarrier (pullbackStarTris s₁.2.1 s₁.2.2) :=
          ⟨t₁, ht₁_s, subset_convexHull ℝ _ (by simp [q₁a])⟩
        have hq₁b_P₁ : q₁b ∈ annSurfCarrier (pullbackStarTris s₁.2.1 s₁.2.2) :=
          ⟨t₁, ht₁_s, subset_convexHull ℝ _ (by simp [q₁b])⟩
        have hq₂a_P₂ : q₂a ∈ annSurfCarrier (pullbackStarTris s₂.2.1 s₂.2.2) :=
          ⟨t₂, ht₂_s, subset_convexHull ℝ _ (by simp [q₂a])⟩
        have hq₂b_P₂ : q₂b ∈ annSurfCarrier (pullbackStarTris s₂.2.1 s₂.2.2) :=
          ⟨t₂, ht₂_s, subset_convexHull ℝ _ (by simp [q₂b])⟩
        
        by_cases hEnd₁ : α₁ = 0 ∨ α₁ = 1
        · have hy_v₁ : y ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ y ∈ s₁.2.2 := by
            rcases hEnd₁ with rfl | rfl
            · rw [hy_seg₁]; simp [q₁a, hq₁a_mem]
            · rw [hy_seg₁]; simp [q₁b, hq₁b_mem]
          have hMid₂ := (hMidExtTransfer s₁ hs₁ y hy_v₁.2 s₂ hs₂ hy_c₂).2
          have hEnd₂ := hEndExt _ y q₂a q₂b α₂ (hStarSliceEq s₂ hs₂).2 hMid₂
            hq₂a_P₂ hq₂b_P₂ hq₂_ne hα₂ hy_seg₂
          have hy_v₂ : y ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
            rcases hEnd₂ with rfl | rfl
            · rw [hy_seg₂]; simp
            · rw [hy_seg₂]; simp
          exact subset_convexHull ℝ _ ⟨hy_v₁.1, hy_v₂⟩
        · by_cases hEnd₂ : α₂ = 0 ∨ α₂ = 1
          · have hy_v₂ : y ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ y ∈ s₂.2.2 := by
              rcases hEnd₂ with rfl | rfl
              · rw [hy_seg₂]; simp [q₂a, hq₂a_mem]
              · rw [hy_seg₂]; simp [q₂b, hq₂b_mem]
            have hMid₁ := (hMidExtTransfer s₂ hs₂ y hy_v₂.2 s₁ hs₁ hy_c₁).2
            have hEnd₁' := hEndExt _ y q₁a q₁b α₁ (hStarSliceEq s₁ hs₁).2 hMid₁
              hq₁a_P₁ hq₁b_P₁ hq₁_ne hα₁ hy_seg₁
            exact False.elim (hEnd₁ hEnd₁')
          · 
            push Not at hEnd₁ hEnd₂
            have hα₁_pos : 0 < α₁ := lt_of_le_of_ne hα₁.1 hEnd₁.1.symm
            have hα₁_lt1 : α₁ < 1 := lt_of_le_of_ne hα₁.2 hEnd₁.2
            have hα₂_pos : 0 < α₂ := lt_of_le_of_ne hα₂.1 hEnd₂.1.symm
            have hα₂_lt1 : α₂ < 1 := lt_of_le_of_ne hα₂.2 hEnd₂.2
            let τ : ℝ := min α₂ (1 - α₂) / 2
            have hτ_pos : 0 < τ := div_pos (lt_min hα₂_pos (by linarith)) (by norm_num)
            have hτ_le1 : τ ≤ α₂ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
            have hτ_le2 : τ ≤ (1 - α₂) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
            let z_p : R3 := (1 - (α₂ + τ)) • q₂a + (α₂ + τ) • q₂b
            let z_m : R3 := (1 - (α₂ - τ)) • q₂a + (α₂ - τ) • q₂b
            have hzp_P₂ : z_p ∈ annSurfCarrier (pullbackStarTris s₂.2.1 s₂.2.2) :=
              (hStarSliceEq s₂ hs₂).2 hq₂a_P₂ hq₂b_P₂ (by linarith) (by linarith) (by ring)
            have hzm_P₂ : z_m ∈ annSurfCarrier (pullbackStarTris s₂.2.1 s₂.2.2) :=
              (hStarSliceEq s₂ hs₂).2 hq₂a_P₂ hq₂b_P₂ (by linarith) (by linarith) (by ring)
            have hzp_c₂ : z_p ∈ polyCellSet (ch s₂.1) := by
              rw [(hStarSliceEq s₂ hs₂).1] at hzp_P₂; exact hzp_P₂.1
            have hzm_c₂ : z_m ∈ polyCellSet (ch s₂.1) := by
              rw [(hStarSliceEq s₂ hs₂).1] at hzm_P₂; exact hzm_P₂.1
            have hy_zmid : y = (1 / 2 : ℝ) • (z_p + z_m) := by
              rw [hy_seg₂]; dsimp only [z_p, z_m]; clear * -; ext idx; simp; ring
            have hHyp_s₁ : ∀ r ∈ ch s₁.1, inner ℝ r.1 y < r.2 ∨
                (inner ℝ r.1 y = r.2 ∧ inner ℝ r.1 z_p = r.2 ∧ inner ℝ r.1 z_m = r.2) := by
              intro r hr
              rcases lt_or_eq_of_le (hy_c₁ r hr) with hlt | heq
              · exact Or.inl hlt
              · right
                have hmid_r : inner ℝ r.1 y = (1 / 2 : ℝ) * (inner ℝ r.1 z_p + inner ℝ r.1 z_m) := by
                  rw [hy_zmid, inner_smul_right, inner_add_right]
                rcases hChSignAlt s₁.1 s₂.1 (hStarAmb s₁ hs₁).2.2 (hStarAmb s₂ hs₂).2.2 r hr with hr_p | hr_m
                · have h1 := hzp_c₂ r hr_p
                  have h2 := hzm_c₂ r hr_p
                  exact ⟨heq, by linarith, by linarith⟩
                · have h1 := hzp_c₂ (-r.1, -r.2) hr_m
                  have h2 := hzm_c₂ (-r.1, -r.2) hr_m
                  simp only [inner_neg_left] at h1 h2
                  exact ⟨heq, by linarith, by linarith⟩
            obtain ⟨δ, hδ, hw_c₁, _⟩ := hPerturbTwo (ch s₁.1) y z_p z_m hHyp_s₁
            let w_p : R3 := (1 - δ) • y + δ • z_p
            have hwp_P₂ : w_p ∈ annSurfCarrier (pullbackStarTris s₂.2.1 s₂.2.2) :=
              (hStarSliceEq s₂ hs₂).2 hy_Ps₂ hzp_P₂ (by linarith [hδ.2]) (le_of_lt hδ.1) (by ring)
            have hwp_rad : ρ_init w_p = c_rad := by
              rw [(hStarSliceEq s₂ hs₂).1] at hwp_P₂; exact hwp_P₂.2
            have hwp_P₁ : w_p ∈ annSurfCarrier (pullbackStarTris s₁.2.1 s₁.2.2) := by
              rw [(hStarSliceEq s₁ hs₁).1]; exact ⟨hw_c₁, hwp_rad⟩
            
            obtain ⟨p_fac, hp_fac_in, _, hp_fac_iff⟩ := hStar₁.2.2.2.2.2.2.2.1 j₁
            have hqa_eq1 : s₁.2.2[j₁.val]'j₁.isLt = q₁a := by
              dsimp [q₁a]; exact congrArg (fun x => x.2.1) ht₁_eq
            have hqb_eq1 : s₁.2.2[(j₁.val + 1) % s₁.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt)) = q₁b := by
              dsimp [q₁b]; exact congrArg (fun x => x.2.2) ht₁_eq
            rw [hqa_eq1, hqb_eq1, hStar₁.2.2.2.2.2.1] at hp_fac_iff
            have hy_in_seg₁ : y ∈ segment ℝ q₁a q₁b :=
              ⟨1 - α₁, α₁, by linarith, hα₁.1, by ring, hy_seg₁.symm⟩
            have hy_fac_eq : inner ℝ p_fac.1 y = p_fac.2 :=
              (hp_fac_iff y hy_Ps₁).mpr hy_in_seg₁
            have hzp_fac_eq : inner ℝ p_fac.1 z_p = p_fac.2 := by
              rcases hHyp_s₁ p_fac hp_fac_in with hlt | htrip
              · linarith
              · exact htrip.2.1
            have hwp_fac_eq : inner ℝ p_fac.1 w_p = p_fac.2 := by
              dsimp [w_p]
              rw [inner_add_right, inner_smul_right, inner_smul_right, hy_fac_eq, hzp_fac_eq]
              ring
            have hwp_seg₁ : w_p ∈ segment ℝ q₁a q₁b :=
              (hp_fac_iff w_p hwp_P₁).mp hwp_fac_eq
            rcases hwp_seg₁ with ⟨a_w, b_w, _, _, hab_w, hwp_ab⟩
            have ha_w_eq : a_w = 1 - b_w := by linarith
            rw [ha_w_eq] at hwp_ab
            
            have hwp_diff : w_p - y = (δ * τ) • (q₂b - q₂a) := by
              dsimp only [w_p, z_p]
              rw [hy_seg₂]
              clear * -; ext idx; simp; ring
            have hwp_diff' : w_p - y = (b_w - α₁) • (q₁b - q₁a) := by
              rw [← hwp_ab, hy_seg₁]
              clear * -; ext idx; simp; ring
            have hδτ_ne : δ * τ ≠ 0 := ne_of_gt (mul_pos hδ.1 hτ_pos)
            let lam : ℝ := (b_w - α₁) / (δ * τ)
            have hdir_eq : q₂b - q₂a = lam • (q₁b - q₁a) := by
              have h1 : (δ * τ) • (q₂b - q₂a) = (b_w - α₁) • (q₁b - q₁a) :=
                hwp_diff.symm.trans hwp_diff'
              calc q₂b - q₂a = (δ * τ)⁻¹ • ((δ * τ) • (q₂b - q₂a)) := by
                    rw [inv_smul_smul₀ hδτ_ne]
                _ = (δ * τ)⁻¹ • ((b_w - α₁) • (q₁b - q₁a)) := by rw [h1]
                _ = lam • (q₁b - q₁a) := by dsimp [lam]; rw [smul_smul, inv_mul_eq_div]
            let t_a : ℝ := α₁ - α₂ * lam
            let t_b : ℝ := t_a + lam
            have hq₂a_line : q₂a = (1 - t_a) • q₁a + t_a • q₁b := by
              have hy_diff : q₂a = y - α₂ • (q₂b - q₂a) := by
                rw [hy_seg₂]; clear * -; ext idx; simp; ring
              rw [hy_diff, hdir_eq, hy_seg₁]
              dsimp only [t_a]
              clear * -; ext idx; simp; ring
            have hq₂b_line : q₂b = (1 - t_b) • q₁a + t_b • q₁b := by
              calc q₂b = q₂a + (q₂b - q₂a) := by abel
                _ = ((1 - t_a) • q₁a + t_a • q₁b) + lam • (q₁b - q₁a) := by
                    rw [hdir_eq, hq₂a_line]
                _ = (1 - t_b) • q₁a + t_b • q₁b := by
                    dsimp only [t_b]; clear * -; ext idx; simp; ring
            have hconv_t : (1 - α₂) * t_a + α₂ * t_b = α₁ := by
              dsimp [t_a, t_b]; ring
            have hta_out : t_a ≤ 0 ∨ 1 ≤ t_a := by
              by_contra hmid_ta
              push Not at hmid_ta
              have hq₂a_P₁ : q₂a ∈ annSurfCarrier (pullbackStarTris s₁.2.1 s₁.2.2) := by
                rw [hq₂a_line]
                exact (hStarSliceEq s₁ hs₁).2 hq₁a_P₁ hq₁b_P₁ (by linarith) (by linarith) (by ring)
              have hq₂a_c₁ : q₂a ∈ polyCellSet (ch s₁.1) := by
                rw [(hStarSliceEq s₁ hs₁).1] at hq₂a_P₁; exact hq₂a_P₁.1
              have hMid_q₂a := (hMidExtTransfer s₂ hs₂ q₂a hq₂a_mem s₁ hs₁ hq₂a_c₁).2
              rcases hEndExt _ q₂a q₁a q₁b t_a (hStarSliceEq s₁ hs₁).2 hMid_q₂a
                hq₁a_P₁ hq₁b_P₁ hq₁_ne ⟨by linarith, by linarith⟩ hq₂a_line with h0 | h1 <;> linarith
            have htb_out : t_b ≤ 0 ∨ 1 ≤ t_b := by
              by_contra hmid_tb
              push Not at hmid_tb
              have hq₂b_P₁ : q₂b ∈ annSurfCarrier (pullbackStarTris s₁.2.1 s₁.2.2) := by
                rw [hq₂b_line]
                exact (hStarSliceEq s₁ hs₁).2 hq₁a_P₁ hq₁b_P₁ (by linarith) (by linarith) (by ring)
              have hq₂b_c₁ : q₂b ∈ polyCellSet (ch s₁.1) := by
                rw [(hStarSliceEq s₁ hs₁).1] at hq₂b_P₁; exact hq₂b_P₁.1
              have hMid_q₂b := (hMidExtTransfer s₂ hs₂ q₂b hq₂b_mem s₁ hs₁ hq₂b_c₁).2
              rcases hEndExt _ q₂b q₁a q₁b t_b (hStarSliceEq s₁ hs₁).2 hMid_q₂b
                hq₁a_P₁ hq₁b_P₁ hq₁_ne ⟨by linarith, by linarith⟩ hq₂b_line with h0 | h1 <;> linarith
            have hVertMatch : q₁a ∈ ({q₂a, q₂b} : Set R3) ∧ q₁b ∈ ({q₂a, q₂b} : Set R3) := by
              rcases hta_out with hta_le0 | hta_ge1 <;> rcases htb_out with htb_le0 | htb_ge1
              · exfalso
                have h1 : (1 - α₂) * t_a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hta_le0
                have h2 : α₂ * t_b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) htb_le0
                linarith
              · 
                have hdiff_pos : 0 < t_b - t_a := by linarith
                have hdiff_ne : t_b - t_a ≠ 0 := ne_of_gt hdiff_pos
                let s_a : ℝ := -t_a / (t_b - t_a)
                have hsa_0 : 0 ≤ s_a := div_nonneg (by linarith) (le_of_lt hdiff_pos)
                have hsa_lt1 : s_a < 1 := (div_lt_one hdiff_pos).mpr (by linarith)
                have hq₁a_comb : q₁a = (1 - s_a) • q₂a + s_a • q₂b := by
                  rw [hq₂a_line, hq₂b_line]
                  have hc1 : (1 - s_a) * (1 - t_a) + s_a * (1 - t_b) = 1 := by
                    dsimp [s_a]; field_simp [hdiff_ne]; ring
                  have hc2 : (1 - s_a) * t_a + s_a * t_b = 0 := by
                    dsimp [s_a]; field_simp [hdiff_ne]; ring
                  calc q₁a = ((1 - s_a) * (1 - t_a) + s_a * (1 - t_b)) • q₁a +
                        ((1 - s_a) * t_a + s_a * t_b) • q₁b := by rw [hc1, hc2]; simp
                    _ = (1 - s_a) • ((1 - t_a) • q₁a + t_a • q₁b) +
                        s_a • ((1 - t_b) • q₁a + t_b • q₁b) := by
                        clear * -; ext idx; simp; ring
                have hq₁a_P₂ : q₁a ∈ annSurfCarrier (pullbackStarTris s₂.2.1 s₂.2.2) := by
                  rw [hq₁a_comb]
                  exact (hStarSliceEq s₂ hs₂).2 hq₂a_P₂ hq₂b_P₂ (by linarith) hsa_0 (by ring)
                have hq₁a_c₂ : q₁a ∈ polyCellSet (ch s₂.1) := by
                  rw [(hStarSliceEq s₂ hs₂).1] at hq₁a_P₂; exact hq₁a_P₂.1
                have hMid_q₁a := (hMidExtTransfer s₁ hs₁ q₁a hq₁a_mem s₂ hs₂ hq₁a_c₂).2
                have hsa_eq0 : s_a = 0 := by
                  rcases hEndExt _ q₁a q₂a q₂b s_a (hStarSliceEq s₂ hs₂).2 hMid_q₁a
                    hq₂a_P₂ hq₂b_P₂ hq₂_ne ⟨hsa_0, le_of_lt hsa_lt1⟩ hq₁a_comb with h0 | h1
                  · exact h0
                  · linarith
                let s_b : ℝ := (1 - t_a) / (t_b - t_a)
                have hsb_pos : 0 < s_b := div_pos (by linarith) hdiff_pos
                have hsb_le1 : s_b ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
                have hq₁b_comb : q₁b = (1 - s_b) • q₂a + s_b • q₂b := by
                  rw [hq₂a_line, hq₂b_line]
                  have hc1 : (1 - s_b) * (1 - t_a) + s_b * (1 - t_b) = 0 := by
                    dsimp [s_b]; field_simp [hdiff_ne]; ring
                  have hc2 : (1 - s_b) * t_a + s_b * t_b = 1 := by
                    dsimp [s_b]; field_simp [hdiff_ne]; ring
                  calc q₁b = ((1 - s_b) * (1 - t_a) + s_b * (1 - t_b)) • q₁a +
                        ((1 - s_b) * t_a + s_b * t_b) • q₁b := by rw [hc1, hc2]; simp
                    _ = (1 - s_b) • ((1 - t_a) • q₁a + t_a • q₁b) +
                        s_b • ((1 - t_b) • q₁a + t_b • q₁b) := by
                        clear * -; ext idx; simp; ring
                have hq₁b_P₂ : q₁b ∈ annSurfCarrier (pullbackStarTris s₂.2.1 s₂.2.2) := by
                  rw [hq₁b_comb]
                  exact (hStarSliceEq s₂ hs₂).2 hq₂a_P₂ hq₂b_P₂ (by linarith) (le_of_lt hsb_pos) (by ring)
                have hq₁b_c₂ : q₁b ∈ polyCellSet (ch s₂.1) := by
                  rw [(hStarSliceEq s₂ hs₂).1] at hq₁b_P₂; exact hq₁b_P₂.1
                have hMid_q₁b := (hMidExtTransfer s₁ hs₁ q₁b hq₁b_mem s₂ hs₂ hq₁b_c₂).2
                have hsb_eq1 : s_b = 1 := by
                  rcases hEndExt _ q₁b q₂a q₂b s_b (hStarSliceEq s₂ hs₂).2 hMid_q₁b
                    hq₂a_P₂ hq₂b_P₂ hq₂_ne ⟨le_of_lt hsb_pos, hsb_le1⟩ hq₁b_comb with h0 | h1
                  · linarith
                  · exact h1
                rw [hsa_eq0] at hq₁a_comb
                rw [hsb_eq1] at hq₁b_comb
                simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at hq₁a_comb hq₁b_comb
                exact ⟨by simp [hq₁a_comb], by simp [hq₁b_comb]⟩
              · 
                have hdiff_pos : 0 < t_a - t_b := by linarith
                have hdiff_ne : t_a - t_b ≠ 0 := ne_of_gt hdiff_pos
                let s_a : ℝ := t_a / (t_a - t_b)
                have hsa_pos : 0 < s_a := div_pos (by linarith) hdiff_pos
                have hsa_le1 : s_a ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
                have hq₁a_comb : q₁a = (1 - s_a) • q₂a + s_a • q₂b := by
                  rw [hq₂a_line, hq₂b_line]
                  have hc1 : (1 - s_a) * (1 - t_a) + s_a * (1 - t_b) = 1 := by
                    dsimp [s_a]; field_simp [hdiff_ne]; ring
                  have hc2 : (1 - s_a) * t_a + s_a * t_b = 0 := by
                    dsimp [s_a]; field_simp [hdiff_ne]; ring
                  calc q₁a = ((1 - s_a) * (1 - t_a) + s_a * (1 - t_b)) • q₁a +
                        ((1 - s_a) * t_a + s_a * t_b) • q₁b := by rw [hc1, hc2]; simp
                    _ = (1 - s_a) • ((1 - t_a) • q₁a + t_a • q₁b) +
                        s_a • ((1 - t_b) • q₁a + t_b • q₁b) := by
                        clear * -; ext idx; simp; ring
                have hq₁a_P₂ : q₁a ∈ annSurfCarrier (pullbackStarTris s₂.2.1 s₂.2.2) := by
                  rw [hq₁a_comb]
                  exact (hStarSliceEq s₂ hs₂).2 hq₂a_P₂ hq₂b_P₂ (by linarith) (le_of_lt hsa_pos) (by ring)
                have hq₁a_c₂ : q₁a ∈ polyCellSet (ch s₂.1) := by
                  rw [(hStarSliceEq s₂ hs₂).1] at hq₁a_P₂; exact hq₁a_P₂.1
                have hMid_q₁a := (hMidExtTransfer s₁ hs₁ q₁a hq₁a_mem s₂ hs₂ hq₁a_c₂).2
                have hsa_eq1 : s_a = 1 := by
                  rcases hEndExt _ q₁a q₂a q₂b s_a (hStarSliceEq s₂ hs₂).2 hMid_q₁a
                    hq₂a_P₂ hq₂b_P₂ hq₂_ne ⟨le_of_lt hsa_pos, hsa_le1⟩ hq₁a_comb with h0 | h1
                  · linarith
                  · exact h1
                let s_b : ℝ := (t_a - 1) / (t_a - t_b)
                have hsb_0 : 0 ≤ s_b := div_nonneg (by linarith) (le_of_lt hdiff_pos)
                have hsb_lt1 : s_b < 1 := (div_lt_one hdiff_pos).mpr (by linarith)
                have hq₁b_comb : q₁b = (1 - s_b) • q₂a + s_b • q₂b := by
                  rw [hq₂a_line, hq₂b_line]
                  have hc1 : (1 - s_b) * (1 - t_a) + s_b * (1 - t_b) = 0 := by
                    dsimp [s_b]; field_simp [hdiff_ne]; ring
                  have hc2 : (1 - s_b) * t_a + s_b * t_b = 1 := by
                    dsimp [s_b]; field_simp [hdiff_ne]; ring
                  calc q₁b = ((1 - s_b) * (1 - t_a) + s_b * (1 - t_b)) • q₁a +
                        ((1 - s_b) * t_a + s_b * t_b) • q₁b := by rw [hc1, hc2]; simp
                    _ = (1 - s_b) • ((1 - t_a) • q₁a + t_a • q₁b) +
                        s_b • ((1 - t_b) • q₁a + t_b • q₁b) := by
                        clear * -; ext idx; simp; ring
                have hq₁b_P₂ : q₁b ∈ annSurfCarrier (pullbackStarTris s₂.2.1 s₂.2.2) := by
                  rw [hq₁b_comb]
                  exact (hStarSliceEq s₂ hs₂).2 hq₂a_P₂ hq₂b_P₂ (by linarith) hsb_0 (by ring)
                have hq₁b_c₂ : q₁b ∈ polyCellSet (ch s₂.1) := by
                  rw [(hStarSliceEq s₂ hs₂).1] at hq₁b_P₂; exact hq₁b_P₂.1
                have hMid_q₁b := (hMidExtTransfer s₁ hs₁ q₁b hq₁b_mem s₂ hs₂ hq₁b_c₂).2
                have hsb_eq0 : s_b = 0 := by
                  rcases hEndExt _ q₁b q₂a q₂b s_b (hStarSliceEq s₂ hs₂).2 hMid_q₁b
                    hq₂a_P₂ hq₂b_P₂ hq₂_ne ⟨hsb_0, le_of_lt hsb_lt1⟩ hq₁b_comb with h0 | h1
                  · exact h0
                  · linarith
                rw [hsa_eq1] at hq₁a_comb
                rw [hsb_eq0] at hq₁b_comb
                simp only [sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero] at hq₁a_comb hq₁b_comb
                exact ⟨by simp [hq₁a_comb], by simp [hq₁b_comb]⟩
              · exfalso
                have h1 : 1 - α₂ ≤ (1 - α₂) * t_a :=
                  le_mul_of_one_le_right (by linarith) hta_ge1
                have h2 : α₂ ≤ α₂ * t_b :=
                  le_mul_of_one_le_right (by linarith) htb_ge1
                linarith
            have hq₁a_in_inter : q₁a ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩
                ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
              refine ⟨by simp [q₁a], ?_⟩
              rcases hVertMatch.1 with h | h <;> simp [q₂a, q₂b] at h ⊢ <;> simp [h]
            have hq₁b_in_inter : q₁b ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩
                ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
              refine ⟨by simp [q₁b], ?_⟩
              rcases hVertMatch.2 with h | h <;> simp [q₂a, q₂b] at h ⊢ <;> simp [h]
            rw [hy_seg₁]
            exact (convex_convexHull ℝ _)
              (subset_convexHull ℝ _ hq₁a_in_inter)
              (subset_convexHull ℝ _ hq₁b_in_inter)
              (by linarith) hα₁.1 (by ring)
    · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right)

  
  
  
  
  
  have hDetCross : ∀ a b d : R3, det3Vec a b d = inner ℝ (crossR3 a b) d := by
    intro a b d
    simp [det3Vec, crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three]
    ring

  have hCrossTripleR : ∀ a b d : R3,
      crossR3 a (crossR3 b d) = (inner ℝ a d) • b - (inner ℝ a b) • d := by
    intro a b d
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

  have hCrossTripleL : ∀ a b d : R3,
      crossR3 (crossR3 a b) d = (inner ℝ a d) • b - (inner ℝ b d) • a := by
    intro a b d
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

  have hParallelOfCross0 : ∀ a w : R3, a ≠ 0 → crossR3 a w = 0 →
      w = (inner ℝ a w / inner ℝ a a) • a := by
    clear * - hCrossTripleR
    intro a w ha hcr
    have h1 := hCrossTripleR a a w
    rw [hcr, crossR3] at h1
    have hzero : BraidClosure.mkR3 (a 1 * (0 : R3) 2 - a 2 * (0 : R3) 1)
        (a 2 * (0 : R3) 0 - a 0 * (0 : R3) 2) (a 0 * (0 : R3) 1 - a 1 * (0 : R3) 0) = 0 := by
      ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    rw [hzero] at h1
    have h2 : (inner ℝ a a) • w = (inner ℝ a w) • a := (sub_eq_zero.mp h1.symm).symm
    have haa_ne : inner ℝ a a ≠ 0 := ne_of_gt (real_inner_self_pos.mpr ha)
    calc w = (inner ℝ a a)⁻¹ • ((inner ℝ a a) • w) := by rw [inv_smul_smul₀ haa_ne]
      _ = (inner ℝ a a)⁻¹ • ((inner ℝ a w) • a) := by rw [h2]
      _ = (inner ℝ a w / inner ℝ a a) • a := by rw [smul_smul, inv_mul_eq_div]

  have hCramer : ∀ a b d x : R3,
      (det3Vec a b d) • x =
        (inner ℝ a x) • crossR3 b d + (inner ℝ b x) • crossR3 d a + (inner ℝ d x) • crossR3 a b := by
    intro a b d x
    ext i
    fin_cases i <;> simp [det3Vec, crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

  have hWallOrth : ∀ a g : R3, inner ℝ a (crossR3 a (crossR3 g a)) = 0 := by
    intro a g
    simp [crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three]
    ring

  have hWallNorm : ∀ a g : R3,
      inner ℝ g (crossR3 a (crossR3 g a)) = ‖crossR3 a g‖ ^ 2 := by
    intro a g
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three,
      Real.norm_eq_abs, sq_abs]
    ring

  have hDetMidStep : ∀ q_a q_b b u : R3, ∀ s : ℝ,
      det3Vec (q_a - b) (((1 / 2 : ℝ) • (q_a + q_b) + s • u) - b) (q_b - b) =
        s * inner ℝ (crossR3 (q_b - q_a) u) (b - (1 / 2 : ℝ) • (q_a + q_b)) := by
    intro q_a q_b b u s
    simp [det3Vec, crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three]
    ring

  
  have hClearBall : ∀ (L : List (R3 × ℝ)) (m : R3),
      ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ L, inner ℝ q.1 m ≠ q.2 →
        ∀ x ∈ Metric.ball m δ,
          (inner ℝ q.1 m < q.2 → inner ℝ q.1 x < q.2) ∧
          (q.2 < inner ℝ q.1 m → q.2 < inner ℝ q.1 x) := by
    clear * -
    intro L m
    induction L with
    | nil =>
        refine ⟨1, zero_lt_one, fun _ h => nomatch h⟩
    | cons q qs ih =>
        obtain ⟨δ_qs, hδ_qs, hSub_qs⟩ := ih
        by_cases hact : inner ℝ q.1 m = q.2
        · refine ⟨δ_qs, hδ_qs, fun r hr hne x hx => ?_⟩
          rcases List.mem_cons.mp hr with rfl | hr_qs
          · exact False.elim (hne hact)
          · exact hSub_qs r hr_qs hne x hx
        · let gap : ℝ := |inner ℝ q.1 m - q.2|
          have hgap : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hact)
          let M : ℝ := ‖q.1‖ + 1
          have hM : 0 < M := by linarith [norm_nonneg q.1]
          refine ⟨min δ_qs (gap / M), lt_min hδ_qs (div_pos hgap hM), fun r hr hne x hx => ?_⟩
          have hx_qs : x ∈ Metric.ball m δ_qs :=
            Metric.ball_subset_ball (min_le_left _ _) hx
          rcases List.mem_cons.mp hr with rfl | hr_qs
          · have hdist : dist x m < gap / M :=
              lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)
            rw [dist_eq_norm] at hdist
            have hcs : |inner ℝ r.1 x - inner ℝ r.1 m| ≤ ‖r.1‖ * ‖x - m‖ := by
              rw [← inner_sub_right]
              exact abs_real_inner_le_norm r.1 (x - m)
            have hprod : ‖r.1‖ * ‖x - m‖ < gap := by
              have h1 : ‖r.1‖ * ‖x - m‖ ≤ M * ‖x - m‖ :=
                mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
              have h2 : M * ‖x - m‖ < gap := by
                have h := (lt_div_iff₀ hM).mp hdist
                linarith
              linarith
            have habs_diff := abs_lt.mp (lt_of_le_of_lt hcs hprod)
            refine ⟨fun hlt => ?_, fun hgt => ?_⟩
            · have hg_eq : gap = r.2 - inner ℝ r.1 m := by
                dsimp [gap]; rw [abs_of_neg (by linarith)]; ring
              linarith
            · have hg_eq : gap = inner ℝ r.1 m - r.2 := by
                dsimp [gap]; exact abs_of_pos (by linarith)
              linarith
          · exact hSub_qs r hr_qs hne x hx_qs

  
  have hEdgeMaster : ∀ s₁ ∈ stars, ∀ j₁ : Fin s₁.2.2.length,
      let q_a := s₁.2.2[j₁.val]'j₁.isLt
      let q_b := s₁.2.2[(j₁.val + 1) % s₁.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
      let m := (1 / 2 : ℝ) • (q_a + q_b)
      ∃ (σ_plus : List Bool) (ρ_s : ℝ),
        0 < ρ_s ∧
        (σ_plus ∈ sigs_amb ∧ σ_plus ≠ s₁.1) ∧
        m ∈ polyCellSet (ch σ_plus) ∧
        Metric.ball m ρ_s ⊆ polyCellSet (ch s₁.1) ∪ polyCellSet (ch σ_plus) ∧
        (∀ σ' ∈ sigs_amb, σ' ≠ s₁.1 → m ∈ polyCellSet (ch σ') → σ' = σ_plus) ∧
        (∀ s₂ ∈ stars, s₂.1 = σ_plus →
          (s₂.2.1, q_a, q_b) ∉ pullbackStarTris s₂.2.1 s₂.2.2 ∧
          (s₂.2.1, q_b, q_a) ∈ pullbackStarTris s₂.2.1 s₂.2.2) := by
    clear hCol_z hCol_x
    rintro ⟨σ₁, b₁, qs₁⟩ hs₁
    dsimp only
    intro j₁
    let q_a := qs₁[j₁.val]'j₁.isLt
    let q_b := qs₁[(j₁.val + 1) % qs₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
    let v_e := q_b - q_a
    let m := (1 / 2 : ℝ) • (q_a + q_b)
    obtain ⟨hσ₁_int, hσ₁_amb, hσ₁_len⟩ := hStarAmb (σ₁, b₁, qs₁) hs₁
    obtain ⟨_, _, _, r_aff₁, hEq_r₁, hStar₁⟩ := hConj3 (σ₁, b₁, qs₁) hs₁
    dsimp only at hσ₁_int hσ₁_amb hσ₁_len hEq_r₁ hStar₁
    let g₁ := coreAffGrad r_aff₁
    let d₁ := c_rad - r_aff₁ 0
    have hk₁_ge3 : 3 ≤ qs₁.length := hStar₁.1
    have hqs₁_nd : qs₁.Nodup := hStar₁.2.1
    have hb₁_int : b₁ ∈ interior (polyCellSet (ch σ₁)) := hStar₁.2.2.1
    have hqa_mem : q_a ∈ qs₁ := List.getElem_mem _
    have hqb_mem : q_b ∈ qs₁ := List.getElem_mem _
    have hqa_ne_qb : q_a ≠ q_b := by
      intro hEq
      have hidx_eq : j₁.val = (j₁.val + 1) % qs₁.length := (hqs₁_nd.getElem_inj_iff).mp hEq
      by_cases hlt : j₁.val + 1 < qs₁.length
      · rw [Nat.mod_eq_of_lt hlt] at hidx_eq; omega
      · have hsum : j₁.val + 1 = qs₁.length := by have := j₁.isLt; omega
        rw [hsum, Nat.mod_self] at hidx_eq; omega
    have hve_ne : v_e ≠ 0 := sub_ne_zero.mpr hqa_ne_qb.symm
    have hqa_P₁_raw := (hStar₁.2.2.2.2.1 q_a hqa_mem).1
    have hqb_P₁_raw := (hStar₁.2.2.2.2.1 q_b hqb_mem).1
    have hg₁_ve : inner ℝ g₁ v_e = 0 := by
      dsimp only [v_e]; rw [inner_sub_right, hqb_P₁_raw.2, hqa_P₁_raw.2, sub_self]
    have hm_P₁ : m ∈ annSurfCarrier (pullbackStarTris b₁ qs₁) :=
      ⟨(b₁, q_a, q_b), List.mem_map_of_mem (List.mem_finRange j₁), hMidTri b₁ q_a q_b⟩
    have hm_P₁_raw : m ∈ {y : R3 | y ∈ polyCellSet (ch σ₁) ∧ inner ℝ g₁ y = d₁} := by
      rwa [hStar₁.2.2.2.2.2.1]
    have hm_c₁ : m ∈ polyCellSet (ch σ₁) := hm_P₁_raw.1
    have hm_rad : ρ_init m = c_rad := by
      rw [(hStarSliceEq (σ₁, b₁, qs₁) hs₁).1] at hm_P₁; exact hm_P₁.2
    have hm_W : m ∈ W_amb := ((hAmb_iff σ₁).mp hσ₁_amb).2.2 hm_c₁
    have hm_cube : m ∈ openCube3 R_box := hW_cube hm_W
    
    obtain ⟨p₀, hp₀_in, hp₀_cr, hp₀_iff⟩ := hStar₁.2.2.2.2.2.2.2.1 j₁
    have hp₀_ne : p₀.1 ≠ 0 := hChNeZero σ₁ p₀ hp₀_in
    have hp₀_qa : inner ℝ p₀.1 q_a = p₀.2 :=
      (hp₀_iff q_a hqa_P₁_raw).mpr (left_mem_segment ℝ q_a q_b)
    have hp₀_qb : inner ℝ p₀.1 q_b = p₀.2 :=
      (hp₀_iff q_b hqb_P₁_raw).mpr (right_mem_segment ℝ q_a q_b)
    have hp₀_m : inner ℝ p₀.1 m = p₀.2 := by
      dsimp only [m]; rw [inner_smul_right, inner_add_right, hp₀_qa, hp₀_qb]; ring
    have hp₀_ve : inner ℝ p₀.1 v_e = 0 := by
      dsimp only [v_e]; rw [inner_sub_right, hp₀_qb, hp₀_qa, sub_self]
    have hp₀_b₁ : inner ℝ p₀.1 b₁ < p₀.2 := by
      have hb₁_s := hb₁_int
      rw [hCellInt (ch σ₁) (hChNeZero σ₁)] at hb₁_s
      exact hb₁_s p₀ hp₀_in
    
    have hp₀_idx : ∃ i₀ : ℕ, ∃ hi₀ : i₀ < planes.length,
        inner ℝ (planes[i₀]'hi₀).1 m = (planes[i₀]'hi₀).2 ∧
        p₀ = (if σ₁[i₀]'(by omega) then planes[i₀]'hi₀
          else (-(planes[i₀]'hi₀).1, -(planes[i₀]'hi₀).2)) := by
      rcases List.mem_append.mp hp₀_in with hcube | hzip
      · exfalso; linarith [hCubeStrict m hm_cube p₀ hcube]
      · rcases List.mem_iff_getElem.mp hzip with ⟨i₀, hi₀_z, hp₀_eq⟩
        rw [List.getElem_zipWith] at hp₀_eq
        have hi₀ : i₀ < planes.length := by rw [List.length_zipWith] at hi₀_z; omega
        refine ⟨i₀, hi₀, ?_, hp₀_eq.symm⟩
        rw [← hp₀_eq] at hp₀_m
        cases hb₀ : σ₁[i₀]'(by omega)
        · simp only [hb₀, Bool.false_eq_true, ↓reduceIte, inner_neg_left] at hp₀_m; linarith
        · simp only [hb₀, ↓reduceIte] at hp₀_m; exact hp₀_m
    obtain ⟨i₀, hi₀, hi₀_act, hp₀_at_i₀⟩ := hp₀_idx
    
    have hActPar : ∀ (i : ℕ) (hi : i < planes.length),
        inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2 →
        ∃ lam : ℝ, 0 < lam ∧
          (let q_sig := if σ₁[i]'(by omega) then planes[i]'hi
            else (-(planes[i]'hi).1, -(planes[i]'hi).2)
           q_sig.1 = lam • p₀.1 ∧ q_sig.2 = lam * p₀.2) := by
      intro i hi hq_m
      let q := planes[i]'hi
      have hq_in_planes : q ∈ planes := List.getElem_mem hi
      have hq_ne : q.1 ≠ 0 := hPlanes_ne q hq_in_planes
      have hi_z : i < (List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2))
          planes σ₁).length := by rw [List.length_zipWith]; omega
      let q_sig : R3 × ℝ := if σ₁[i]'(by omega) then q else (-q.1, -q.2)
      have hqsig_in : q_sig ∈ ch σ₁ := by
        have h := List.mem_append_right (pullbackCubePlanes R_box) (List.getElem_mem hi_z)
        rwa [List.getElem_zipWith] at h
      have hq_qa_qb : inner ℝ q.1 q_a = q.2 ∧ inner ℝ q.1 q_b = q.2 := by
        have h1 := hqa_P₁_raw.1 q_sig hqsig_in
        have h2 := hqb_P₁_raw.1 q_sig hqsig_in
        have hm_half : inner ℝ q.1 m = (1 / 2 : ℝ) * (inner ℝ q.1 q_a + inner ℝ q.1 q_b) := by
          dsimp only [m]; rw [inner_smul_right, inner_add_right]
        dsimp only [q_sig] at h1 h2
        cases hbi : σ₁[i]'(by omega)
        · simp only [hbi, Bool.false_eq_true, ↓reduceIte, inner_neg_left] at h1 h2
          exact ⟨by linarith, by linarith⟩
        · simp only [hbi, ↓reduceIte] at h1 h2
          exact ⟨by linarith, by linarith⟩
      have hq_ve : inner ℝ q.1 v_e = 0 := by
        dsimp only [v_e]; rw [inner_sub_right, hq_qa_qb.2, hq_qa_qb.1, sub_self]
      
      have hcr_zero : crossR3 p₀.1 q.1 = 0 := by
        by_contra hcr_ne
        let w_cr := crossR3 p₀.1 q.1
        have hw_ve_cr : crossR3 w_cr v_e = 0 := by
          dsimp only [w_cr]
          rw [hCrossTripleL, hp₀_ve, hq_ve, zero_smul, zero_smul, sub_zero]
        have hve_par := hParallelOfCross0 w_cr v_e hcr_ne hw_ve_cr
        let κ_e : ℝ := inner ℝ w_cr v_e / inner ℝ w_cr w_cr
        have hve_eq : v_e = κ_e • w_cr := hve_par
        have hκ_ne : κ_e ≠ 0 := by
          intro h0; rw [h0, zero_smul] at hve_eq; exact hve_ne hve_eq
        obtain ⟨_, _, r₁, hr₁_in, r₂, hr₂_in, hr_det, hr₁_qa, hr₂_qa⟩ :=
          hStar₁.2.2.2.2.1 q_a hqa_mem
        have hrs_ex : ∃ r_s ∈ ch σ₁, inner ℝ r_s.1 q_a = r_s.2 ∧ inner ℝ r_s.1 v_e ≠ 0 := by
          by_cases h1 : inner ℝ r₁.1 v_e ≠ 0
          · exact ⟨r₁, hr₁_in, hr₁_qa, h1⟩
          · push Not at h1
            refine ⟨r₂, hr₂_in, hr₂_qa, fun h2 => ?_⟩
            have hc := hCramer r₁.1 r₂.1 g₁ v_e
            rw [h1, h2, hg₁_ve, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hc
            exact hr_det ((smul_eq_zero.mp hc).resolve_right hve_ne)
        obtain ⟨r_s, hrs_in, hrs_qa, hrs_ve⟩ := hrs_ex
        have hw_rs_ne : inner ℝ w_cr r_s.1 ≠ 0 := by
          intro h0
          have h0' : inner ℝ r_s.1 w_cr = 0 := (real_inner_comm w_cr r_s.1).trans h0
          rw [hve_eq, inner_smul_right, h0', mul_zero] at hrs_ve
          exact hrs_ve rfl
        have hDet_pqr : det3Vec p₀.1 q.1 r_s.1 ≠ 0 := by
          rw [hDetCross]; exact hw_rs_ne
        have hqa_solve : q_a = pullbackSolve3 p₀ q r_s := by
          have hc := hCramer p₀.1 q.1 r_s.1 q_a
          rw [hp₀_qa, hq_qa_qb.1, hrs_qa] at hc
          let D := det3Vec p₀.1 q.1 r_s.1
          calc q_a = D⁻¹ • (D • q_a) := by rw [inv_smul_smul₀ hDet_pqr]
            _ = D⁻¹ • (p₀.2 • crossR3 q.1 r_s.1 + q.2 • crossR3 r_s.1 p₀.1 +
                  r_s.2 • crossR3 p₀.1 q.1) := by rw [hc]
            _ = pullbackSolve3 p₀ q r_s := by
                simp only [pullbackSolve3, smul_add, smul_smul, inv_mul_eq_div]
                rfl
        have hqa_vert : q_a ∈ pullbackArrVerts R_box planes := by
          rw [hqa_solve]
          exact hSolveMemVerts p₀ q r_s (hChToAllP σ₁ p₀ hp₀_in)
            ⟨q, List.mem_append_right _ hq_in_planes, Or.inl rfl⟩
            (hChToAllP σ₁ r_s hrs_in) hDet_pqr
        have hqa_rad : ρ_init q_a = c_rad := by
          have hqa_P₁ : q_a ∈ annSurfCarrier (pullbackStarTris b₁ qs₁) := by
            rw [← hStar₁.2.2.2.2.2.1]; exact hqa_P₁_raw
          rw [(hStarSliceEq (σ₁, b₁, qs₁) hs₁).1] at hqa_P₁
          exact hqa_P₁.2
        exact hAvoid q_a hqa_vert hqa_rad
      
      have hcr_qsig : crossR3 p₀.1 q_sig.1 = 0 := by
        dsimp only [q_sig]
        cases hbi : σ₁[i]'(by omega)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          ext coord
          have hc0 := congrArg (fun v : R3 => v coord) hcr_zero
          fin_cases coord <;> simp [crossR3, BraidClosure.mkR3] at hc0 ⊢ <;> linarith
        · simp only [↓reduceIte]; exact hcr_zero
      let lam : ℝ := inner ℝ p₀.1 q_sig.1 / inner ℝ p₀.1 p₀.1
      have hqsig1 : q_sig.1 = lam • p₀.1 := hParallelOfCross0 p₀.1 q_sig.1 hp₀_ne hcr_qsig
      have hqsig_m : inner ℝ q_sig.1 m = q_sig.2 := by
        dsimp only [q_sig]
        cases hbi : σ₁[i]'(by omega)
        · simp only [Bool.false_eq_true, ↓reduceIte, inner_neg_left]; linarith [hq_m]
        · simp only [↓reduceIte]; exact hq_m
      have hqsig2 : q_sig.2 = lam * p₀.2 := by
        rw [← hqsig_m, hqsig1, inner_smul_left, RCLike.conj_to_real, hp₀_m]
      have hqsig_b₁ : inner ℝ q_sig.1 b₁ < q_sig.2 := by
        have hb₁_s := hb₁_int
        rw [hCellInt (ch σ₁) (hChNeZero σ₁)] at hb₁_s
        exact hb₁_s q_sig hqsig_in
      rw [hqsig1, hqsig2, inner_smul_left, RCLike.conj_to_real] at hqsig_b₁
      have hlam_pos : 0 < lam := by
        by_contra hle
        push Not at hle
        have hnonneg : 0 ≤ lam * (inner ℝ p₀.1 b₁ - p₀.2) :=
          mul_nonneg_of_nonpos_of_nonpos hle (by linarith)
        linarith
      exact ⟨lam, hlam_pos, hqsig1, hqsig2⟩
    
    let σ_plus : List Bool :=
      List.zipWith
        (fun q (b : Bool) =>
          if @decide (inner ℝ q.1 m = q.2) (Classical.propDecidable _) then !b else b)
        planes σ₁
    have hσp_len : σ_plus.length = planes.length := by
      dsimp only [σ_plus]; rw [List.length_zipWith, hσ₁_len, min_self]
    have hσp_ne : σ_plus ≠ σ₁ := by
      intro hEq
      have hget := congrArg (fun L : List Bool => L[i₀]?) hEq
      have hi₀_1 : i₀ < σ₁.length := by omega
      have hi₀_p : i₀ < σ_plus.length := by omega
      rw [List.getElem?_eq_getElem hi₀_p, List.getElem?_eq_getElem hi₀_1, Option.some.injEq] at hget
      dsimp only [σ_plus] at hget
      rw [List.getElem_zipWith] at hget
      simp only [hi₀_act, decide_true, ↓reduceIte] at hget
      cases σ₁[i₀]'hi₀_1 <;> simp at hget
    
    let r_cube : ℝ := min (R_box - |m 0|) (min (R_box - |m 1|) (R_box - |m 2|))
    have hr_cube : 0 < r_cube :=
      lt_min (sub_pos.mpr (hm_cube 0))
        (lt_min (sub_pos.mpr (hm_cube 1)) (sub_pos.mpr (hm_cube 2)))
    have hr_cube_le : ∀ coord : Fin 3, r_cube ≤ R_box - |m coord| := by
      intro coord
      fin_cases coord
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    obtain ⟨δ_pl, hδ_pl, hClear_pl⟩ := hClearBall planes m
    let ρ_s : ℝ := min r_cube δ_pl
    have hρ_s : 0 < ρ_s := lt_min hr_cube hδ_pl
    have hBall_cube : ∀ x ∈ Metric.ball m ρ_s, x ∈ openCube3 R_box := by
      intro x hx coord
      have hdist : ‖x - m‖ < r_cube := by
        rw [← dist_eq_norm]
        exact lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _)
      have hcoord_diff : |x coord - m coord| ≤ ‖x - m‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - m) coord
      have htri : |x coord| ≤ |m coord| + |x coord - m coord| := by
        calc |x coord| = |m coord + (x coord - m coord)| := by ring_nf
          _ ≤ |m coord| + |x coord - m coord| := abs_add_le _ _
      have hrc := hr_cube_le coord
      linarith
    
    have hInactStrict : ∀ (i : ℕ) (hi : i < planes.length),
        inner ℝ (planes[i]'hi).1 m ≠ (planes[i]'hi).2 →
        ∀ x ∈ Metric.ball m ρ_s,
          let q_sig := if σ₁[i]'(by omega) then planes[i]'hi
            else (-(planes[i]'hi).1, -(planes[i]'hi).2)
          inner ℝ q_sig.1 x < q_sig.2 := by
      intro i hi hne x hx
      dsimp only
      have hx_pl : x ∈ Metric.ball m δ_pl :=
        Metric.ball_subset_ball (min_le_right _ _) hx
      have hcl := hClear_pl (planes[i]'hi) (List.getElem_mem hi) hne x hx_pl
      have hi_z : i < (List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2))
          planes σ₁).length := by rw [List.length_zipWith]; omega
      have hmem₁ : (if σ₁[i]'(by omega) then planes[i]'hi
          else (-(planes[i]'hi).1, -(planes[i]'hi).2)) ∈ ch σ₁ := by
        have h := List.mem_append_right (pullbackCubePlanes R_box) (List.getElem_mem hi_z)
        rwa [List.getElem_zipWith] at h
      have hm_le := hm_c₁ _ hmem₁
      cases hb : σ₁[i]'(by omega)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, inner_neg_left] at hm_le ⊢
        have hgt : (planes[i]'hi).2 < inner ℝ (planes[i]'hi).1 m :=
          lt_of_le_of_ne (by linarith) hne.symm
        linarith [hcl.2 hgt]
      · simp only [hb, ↓reduceIte] at hm_le ⊢
        exact hcl.1 (lt_of_le_of_ne hm_le hne)
    have hBall_σ₁ : ∀ x ∈ Metric.ball m ρ_s,
        inner ℝ p₀.1 x ≤ p₀.2 → x ∈ polyCellSet (ch σ₁) := by
      intro x hx hle_p₀ q hq
      rcases List.mem_append.mp hq with hcube | hzip
      · exact le_of_lt (hCubeStrict x (hBall_cube x hx) q hcube)
      · rcases List.mem_iff_getElem.mp hzip with ⟨i, hi_z, rfl⟩
        rw [List.getElem_zipWith]
        have hi : i < planes.length := by rw [List.length_zipWith] at hi_z; omega
        by_cases hact : inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2
        · obtain ⟨lam, hlam_pos, hq1, hq2⟩ := hActPar i hi hact
          rw [hq1, hq2, inner_smul_left, RCLike.conj_to_real]
          exact mul_le_mul_of_nonneg_left hle_p₀ (le_of_lt hlam_pos)
        · exact le_of_lt (hInactStrict i hi hact x hx)
    have hBall_σp : ∀ x ∈ Metric.ball m ρ_s,
        p₀.2 ≤ inner ℝ p₀.1 x → x ∈ polyCellSet (ch σ_plus) := by
      intro x hx hge_p₀ q hq
      rcases List.mem_append.mp hq with hcube | hzip
      · exact le_of_lt (hCubeStrict x (hBall_cube x hx) q hcube)
      · rcases List.mem_iff_getElem.mp hzip with ⟨i, hi_z, rfl⟩
        rw [List.getElem_zipWith]
        have hi : i < planes.length := by rw [List.length_zipWith] at hi_z; omega
        have hσp_i : σ_plus[i]'(by omega) =
            (if @decide (inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2)
              (Classical.propDecidable _) then !(σ₁[i]'(by omega)) else σ₁[i]'(by omega)) := by
          dsimp [σ_plus]; rw [List.getElem_zipWith]
        rw [hσp_i]
        by_cases hact : inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2
        · simp only [hact, decide_true, ↓reduceIte]
          obtain ⟨lam, hlam_pos, hq1, hq2⟩ := hActPar i hi hact
          have hneg : (if !(σ₁[i]'(by omega)) then planes[i]'hi
              else (-(planes[i]'hi).1, -(planes[i]'hi).2)) =
              (-(if σ₁[i]'(by omega) then planes[i]'hi
                else (-(planes[i]'hi).1, -(planes[i]'hi).2)).1,
               -(if σ₁[i]'(by omega) then planes[i]'hi
                else (-(planes[i]'hi).1, -(planes[i]'hi).2)).2) := by
            cases σ₁[i]'(by omega) <;> simp
          rw [hneg, inner_neg_left, hq1, hq2, inner_smul_left, RCLike.conj_to_real]
          have hle_neg : lam * p₀.2 ≤ lam * inner ℝ p₀.1 x :=
            mul_le_mul_of_nonneg_left hge_p₀ (le_of_lt hlam_pos)
          linarith
        · simp only [hact, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact le_of_lt (hInactStrict i hi hact x hx)
    have hBall_int_p : ∀ x ∈ Metric.ball m ρ_s,
        p₀.2 < inner ℝ p₀.1 x → x ∈ interior (polyCellSet (ch σ_plus)) := by
      intro x hx hgt_p₀
      rw [hCellInt (ch σ_plus) (hChNeZero σ_plus)]
      intro q hq
      rcases List.mem_append.mp hq with hcube | hzip
      · exact hCubeStrict x (hBall_cube x hx) q hcube
      · rcases List.mem_iff_getElem.mp hzip with ⟨i, hi_z, rfl⟩
        rw [List.getElem_zipWith]
        have hi : i < planes.length := by rw [List.length_zipWith] at hi_z; omega
        have hσp_i : σ_plus[i]'(by omega) =
            (if @decide (inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2)
              (Classical.propDecidable _) then !(σ₁[i]'(by omega)) else σ₁[i]'(by omega)) := by
          dsimp [σ_plus]; rw [List.getElem_zipWith]
        rw [hσp_i]
        by_cases hact : inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2
        · simp only [hact, decide_true, ↓reduceIte]
          obtain ⟨lam, hlam_pos, hq1, hq2⟩ := hActPar i hi hact
          have hneg : (if !(σ₁[i]'(by omega)) then planes[i]'hi
              else (-(planes[i]'hi).1, -(planes[i]'hi).2)) =
              (-(if σ₁[i]'(by omega) then planes[i]'hi
                else (-(planes[i]'hi).1, -(planes[i]'hi).2)).1,
               -(if σ₁[i]'(by omega) then planes[i]'hi
                else (-(planes[i]'hi).1, -(planes[i]'hi).2)).2) := by
            cases σ₁[i]'(by omega) <;> simp
          rw [hneg, inner_neg_left, hq1, hq2, inner_smul_left, RCLike.conj_to_real]
          have hlt_pos : lam * p₀.2 < lam * inner ℝ p₀.1 x :=
            mul_lt_mul_of_pos_left hgt_p₀ hlam_pos
          linarith
        · simp only [hact, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact hInactStrict i hi hact x hx
    have hm_σp : m ∈ polyCellSet (ch σ_plus) :=
      hBall_σp m (Metric.mem_ball_self hρ_s) (le_of_eq hp₀_m.symm)
    have hBall_union : Metric.ball m ρ_s ⊆ polyCellSet (ch σ₁) ∪ polyCellSet (ch σ_plus) := by
      intro x hx
      rcases le_total (inner ℝ p₀.1 x) p₀.2 with hle | hge
      · exact Or.inl (hBall_σ₁ x hx hle)
      · exact Or.inr (hBall_σp x hx hge)
    
    have hm_bound0 : |Φ_init m 0| ≤ c_slice :=
      (((hPerAmb σ₁ hσ₁_amb).2.2.2.2.2.2.2.2.2.2).mp hσ₁_int m hm_c₁).1
    have hm_half_r : |ρ_init m - r₀| < (1 / 2 : ℝ) * δ_r := by rwa [hm_rad]
    obtain ⟨ρ_arr, hρ_arr, hBall_arr⟩ := (hCover m hm_W.1 hm_bound0 hm_half_r).2
    have hσp_amb : σ_plus ∈ sigs_amb := by
      have hp₀_norm : 0 < ‖p₀.1‖ := norm_pos_iff.mpr hp₀_ne
      let t_arr : ℝ := min ρ_s ρ_arr / (2 * ‖p₀.1‖)
      have ht_arr : 0 < t_arr := div_pos (lt_min hρ_s hρ_arr) (by linarith)
      let x_arr : R3 := m + t_arr • p₀.1
      have hdist_arr : dist x_arr m = min ρ_s ρ_arr / 2 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_arr]
        dsimp [t_arr]
        field_simp [ne_of_gt hp₀_norm]
      have hx_in_s : x_arr ∈ Metric.ball m ρ_s := by
        rw [Metric.mem_ball, hdist_arr]
        exact lt_of_lt_of_le (half_lt_self (lt_min hρ_s hρ_arr)) (min_le_left _ _)
      have hx_in_arr : x_arr ∈ Metric.ball m ρ_arr := by
        rw [Metric.mem_ball, hdist_arr]
        exact lt_of_lt_of_le (half_lt_self (lt_min hρ_s hρ_arr)) (min_le_right _ _)
      have hx_gt : p₀.2 < inner ℝ p₀.1 x_arr := by
        change p₀.2 < inner ℝ p₀.1 (m + t_arr • p₀.1)
        rw [inner_add_right, hp₀_m, inner_smul_right, real_inner_self_eq_norm_sq]
        have hpos : 0 < t_arr * ‖p₀.1‖ ^ 2 := mul_pos ht_arr (sq_pos_of_pos hp₀_norm)
        linarith
      have hx_int_p : x_arr ∈ interior (polyCellSet (ch σ_plus)) :=
        hBall_int_p x_arr hx_in_s hx_gt
      obtain ⟨σ', hσ'_amb, hx_c'⟩ := hBall_arr hx_in_arr
      have hσ'_len : σ'.length = planes.length := ((hAmb_iff σ').mp hσ'_amb).1
      have hEq_σ : σ_plus = σ' := by
        by_contra hne
        exact hChSep σ_plus σ' hσp_len hσ'_len hne x_arr hx_int_p hx_c'
      rwa [hEq_σ]
    
    have hUniq_p : ∀ σ' ∈ sigs_amb, σ' ≠ σ₁ → m ∈ polyCellSet (ch σ') → σ' = σ_plus := by
      intro σ' hσ'_amb hσ'_ne hm_c'
      obtain ⟨hσ'_len, ⟨z', hz'_int⟩, _⟩ := (hAmb_iff σ').mp hσ'_amb
      rw [hCellInt (ch σ') (hChNeZero σ')] at hz'_int
      have hInact_eq : ∀ (i : ℕ) (hi : i < planes.length),
          inner ℝ (planes[i]'hi).1 m ≠ (planes[i]'hi).2 →
          σ'[i]'(by omega) = σ₁[i]'(by omega) := by
        intro i hi hne_m
        by_contra hdiff_b
        have hi_z1 : i < (List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2))
            planes σ₁).length := by rw [List.length_zipWith]; omega
        have hi_z' : i < (List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2))
            planes σ').length := by rw [List.length_zipWith]; omega
        have hm₁_le := hm_c₁ _ (by
          have h := List.mem_append_right (pullbackCubePlanes R_box) (List.getElem_mem hi_z1)
          rwa [List.getElem_zipWith] at h)
        have hm'_le := hm_c' _ (by
          have h := List.mem_append_right (pullbackCubePlanes R_box) (List.getElem_mem hi_z')
          rwa [List.getElem_zipWith] at h)
        cases hb' : σ'[i]'(by omega) <;> cases hb₁ : σ₁[i]'(by omega)
        · exact hdiff_b (hb'.trans hb₁.symm)
        · simp only [hb', hb₁, Bool.false_eq_true, ↓reduceIte, inner_neg_left] at hm₁_le hm'_le
          exact hne_m (by linarith)
        · simp only [hb', hb₁, Bool.false_eq_true, ↓reduceIte, inner_neg_left] at hm₁_le hm'_le
          exact hne_m (by linarith)
        · exact hdiff_b (hb'.trans hb₁.symm)
      
      have hz'_gt_p₀ : p₀.2 < inner ℝ p₀.1 z' := by
        have hex_diff : ∃ (i₁ : ℕ) (hi₁ : i₁ < planes.length),
            σ'[i₁]'(by omega) ≠ σ₁[i₁]'(by omega) := by
          by_contra hall_eq
          push Not at hall_eq
          exact hσ'_ne (List.ext_getElem (hσ'_len.trans hσ₁_len.symm)
            (fun i hi_a _ => hall_eq i (by omega)))
        rcases hex_diff with ⟨i₁, hi₁, hdiff₁⟩
        have hact₁ : inner ℝ (planes[i₁]'hi₁).1 m = (planes[i₁]'hi₁).2 := by
          by_contra hnact
          exact hdiff₁ (hInact_eq i₁ hi₁ hnact)
        obtain ⟨lam₁, hlam₁_pos, hq1₁, hq2₁⟩ := hActPar i₁ hi₁ hact₁
        have hi₁_z' : i₁ < (List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2))
            planes σ').length := by rw [List.length_zipWith]; omega
        have hz'_i₁ := hz'_int _ (by
          have h := List.mem_append_right (pullbackCubePlanes R_box) (List.getElem_mem hi₁_z')
          rwa [List.getElem_zipWith] at h)
        have hb'_neg : σ'[i₁]'(by omega) = !(σ₁[i₁]'(by omega)) := by
          revert hdiff₁
          generalize σ'[i₁]'(by omega) = ba, σ₁[i₁]'(by omega) = bb
          cases ba <;> cases bb <;> decide
        rw [hb'_neg] at hz'_i₁
        have hneg_eq : (if !(σ₁[i₁]'(by omega)) then planes[i₁]'hi₁
            else (-(planes[i₁]'hi₁).1, -(planes[i₁]'hi₁).2)) =
            (-(if σ₁[i₁]'(by omega) then planes[i₁]'hi₁
              else (-(planes[i₁]'hi₁).1, -(planes[i₁]'hi₁).2)).1,
             -(if σ₁[i₁]'(by omega) then planes[i₁]'hi₁
              else (-(planes[i₁]'hi₁).1, -(planes[i₁]'hi₁).2)).2) := by
          cases σ₁[i₁]'(by omega) <;> simp
        rw [hneg_eq, inner_neg_left, hq1₁, hq2₁, inner_smul_left, RCLike.conj_to_real] at hz'_i₁
        by_contra hle_z'
        push Not at hle_z'
        have hmul_le : lam₁ * inner ℝ p₀.1 z' ≤ lam₁ * p₀.2 :=
          mul_le_mul_of_nonneg_left hle_z' (le_of_lt hlam₁_pos)
        linarith
      
      refine List.ext_getElem (hσ'_len.trans hσp_len.symm) fun i hi_a hi_b => ?_
      have hi : i < planes.length := by omega
      have hσp_i : σ_plus[i]'hi_b =
          (if @decide (inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2)
            (Classical.propDecidable _) then !(σ₁[i]'(by omega)) else σ₁[i]'(by omega)) := by
        dsimp [σ_plus]; rw [List.getElem_zipWith]
      rw [hσp_i]
      by_cases hact : inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2
      · simp only [hact, decide_true, ↓reduceIte]
        by_contra hnot_flip
        have hsame : σ'[i]'hi_a = σ₁[i]'(by omega) := by
          revert hnot_flip
          generalize σ'[i]'hi_a = ba, σ₁[i]'(by omega) = bb
          cases ba <;> cases bb <;> decide
        obtain ⟨lam, hlam_pos, hq1, hq2⟩ := hActPar i hi hact
        have hi_z' : i < (List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2))
            planes σ').length := by rw [List.length_zipWith]; omega
        have hz'_i := hz'_int _ (by
          have h := List.mem_append_right (pullbackCubePlanes R_box) (List.getElem_mem hi_z')
          rwa [List.getElem_zipWith] at h)
        rw [hsame, hq1, hq2, inner_smul_left, RCLike.conj_to_real] at hz'_i
        have hmul_gt : lam * p₀.2 < lam * inner ℝ p₀.1 z' :=
          mul_lt_mul_of_pos_left hz'_gt_p₀ hlam_pos
        linarith
      · simp only [hact, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hInact_eq i hi hact
    
    have hOppTris : ∀ s₂ ∈ stars, s₂.1 = σ_plus →
        (s₂.2.1, q_a, q_b) ∉ pullbackStarTris s₂.2.1 s₂.2.2 ∧
        (s₂.2.1, q_b, q_a) ∈ pullbackStarTris s₂.2.1 s₂.2.2 := by
      rintro ⟨σ₂, b₂, qs₂⟩ hs₂ hs₂_eq
      dsimp only at hs₂_eq ⊢
      obtain ⟨_, _, _, r_aff₂, hEq_r₂, hStar₂⟩ := hConj3 (σ₂, b₂, qs₂) hs₂
      dsimp only at hEq_r₂ hStar₂
      let g₂ := coreAffGrad r_aff₂
      let d₂ := c_rad - r_aff₂ 0
      have hb₂_int : b₂ ∈ interior (polyCellSet (ch σ_plus)) := by
        rw [← hs₂_eq]; exact hStar₂.2.2.1
      have hp₀_b₂ : p₀.2 < inner ℝ p₀.1 b₂ := by
        rw [hCellInt (ch σ_plus) (hChNeZero σ_plus)] at hb₂_int
        have hi₀_zp : i₀ < (List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2))
            planes σ_plus).length := by rw [List.length_zipWith]; omega
        have hmem_p : (-p₀.1, -p₀.2) ∈ ch σ_plus := by
          have h := List.mem_append_right (pullbackCubePlanes R_box) (List.getElem_mem hi₀_zp)
          rw [List.getElem_zipWith] at h
          have hσp_i₀ : σ_plus[i₀]'(by omega) = !(σ₁[i₀]'(by omega)) := by
            dsimp only [σ_plus]; rw [List.getElem_zipWith]; simp [hi₀_act]
          rw [hσp_i₀] at h
          have hneg_p₀ : (-p₀.1, -p₀.2) =
              (if !(σ₁[i₀]'(by omega)) then planes[i₀]'hi₀
               else (-(planes[i₀]'hi₀).1, -(planes[i₀]'hi₀).2)) := by
            rw [hp₀_at_i₀]
            cases σ₁[i₀]'(by omega) <;> simp
          rwa [← hneg_p₀] at h
        have hlt := hb₂_int (-p₀.1, -p₀.2) hmem_p
        simp only [inner_neg_left] at hlt
        linarith
      
      let u_wall : R3 := crossR3 p₀.1 (crossR3 g₁ p₀.1)
      have hp₀_uwall : inner ℝ p₀.1 u_wall = 0 := hWallOrth p₀.1 g₁
      have hg₁_uwall : 0 < inner ℝ g₁ u_wall := by
        rw [hWallNorm]
        exact sq_pos_of_pos (norm_pos_iff.mpr hp₀_cr)
      have huwall_ne : u_wall ≠ 0 := by
        intro h0; rw [h0, inner_zero_right] at hg₁_uwall; exact lt_irrefl 0 hg₁_uwall
      have huwall_norm : 0 < ‖u_wall‖ := norm_pos_iff.mpr huwall_ne
      let s_step : ℝ := ρ_s / (2 * ‖u_wall‖)
      have hs_step : 0 < s_step := div_pos hρ_s (by linarith)
      let w_pos : R3 := m + s_step • u_wall
      have hw_ball : w_pos ∈ Metric.ball m ρ_s := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos hs_step]
        have hmul : s_step * ‖u_wall‖ = ρ_s / 2 := by
          dsimp only [s_step]; field_simp [ne_of_gt huwall_norm]
        linarith
      have hp₀_wpos : inner ℝ p₀.1 w_pos = p₀.2 := by
        change inner ℝ p₀.1 (m + s_step • u_wall) = p₀.2
        rw [inner_add_right, hp₀_m, inner_smul_right, hp₀_uwall, mul_zero, add_zero]
      have hw_c₁ : w_pos ∈ polyCellSet (ch σ₁) := hBall_σ₁ w_pos hw_ball (le_of_eq hp₀_wpos)
      have hw_cp : w_pos ∈ polyCellSet (ch σ_plus) := hBall_σp w_pos hw_ball (le_of_eq hp₀_wpos.symm)
      have hw_gt₁ : d₁ < inner ℝ g₁ w_pos := by
        change d₁ < inner ℝ g₁ (m + s_step • u_wall)
        rw [inner_add_right, hm_P₁_raw.2, inner_smul_right]
        have hpos : 0 < s_step * inner ℝ g₁ u_wall := mul_pos hs_step hg₁_uwall
        linarith
      have hw_gt₂ : d₂ < inner ℝ g₂ w_pos := by
        have hw_c₂ : w_pos ∈ polyCellSet (ch σ₂) := by rwa [hs₂_eq]
        have hr₂_eq : r_aff₂ w_pos = r_aff₁ w_pos :=
          (hEq_r₂ hw_c₂).symm.trans (hEq_r₁ hw_c₁)
        rw [hRiesz r_aff₂ w_pos, hRiesz r_aff₁ w_pos] at hr₂_eq
        dsimp only [d₁, d₂] at hw_gt₁ ⊢
        linarith
      
      have hNotSame : (b₂, q_a, q_b) ∉ pullbackStarTris b₂ qs₂ := by
        intro hSame
        have ht₁_mem : (b₁, q_a, q_b) ∈ pullbackStarTris b₁ qs₁ :=
          List.mem_map_of_mem (List.mem_finRange j₁)
        have hdet₁ : 0 < det3Vec (q_a - b₁) (w_pos - b₁) (q_b - b₁) := by
          have h := hStar₁.2.2.2.2.2.2.2.2.2.2.2.1 (b₁, q_a, q_b) ht₁_mem w_pos hw_gt₁
          linarith
        have hdet₂ : 0 < det3Vec (q_a - b₂) (w_pos - b₂) (q_b - b₂) := by
          have h := hStar₂.2.2.2.2.2.2.2.2.2.2.2.1 (b₂, q_a, q_b) hSame w_pos hw_gt₂
          linarith
        have hprod_pos : 0 < det3Vec (q_a - b₁) (w_pos - b₁) (q_b - b₁) *
            det3Vec (q_a - b₂) (w_pos - b₂) (q_b - b₂) := mul_pos hdet₁ hdet₂
        have hcr_vu : crossR3 p₀.1 (crossR3 v_e u_wall) = 0 := by
          rw [hCrossTripleR, hp₀_uwall, hp₀_ve, zero_smul, zero_smul, sub_zero]
        let κ_w : ℝ := inner ℝ p₀.1 (crossR3 v_e u_wall) / inner ℝ p₀.1 p₀.1
        have hvu_par : crossR3 v_e u_wall = κ_w • p₀.1 :=
          hParallelOfCross0 p₀.1 (crossR3 v_e u_wall) hp₀_ne hcr_vu
        have hd₁_eq : det3Vec (q_a - b₁) (w_pos - b₁) (q_b - b₁) =
            (s_step * κ_w) * (inner ℝ p₀.1 b₁ - p₀.2) := by
          dsimp only [w_pos]
          rw [show m = (1 / 2 : ℝ) • (q_a + q_b) from rfl, hDetMidStep,
            show q_b - q_a = v_e from rfl, show (1 / 2 : ℝ) • (q_a + q_b) = m from rfl,
            hvu_par, inner_smul_left, RCLike.conj_to_real, inner_sub_right, hp₀_m]
          ring
        have hd₂_eq : det3Vec (q_a - b₂) (w_pos - b₂) (q_b - b₂) =
            (s_step * κ_w) * (inner ℝ p₀.1 b₂ - p₀.2) := by
          dsimp only [w_pos]
          rw [show m = (1 / 2 : ℝ) • (q_a + q_b) from rfl, hDetMidStep,
            show q_b - q_a = v_e from rfl, show (1 / 2 : ℝ) • (q_a + q_b) = m from rfl,
            hvu_par, inner_smul_left, RCLike.conj_to_real, inner_sub_right, hp₀_m]
          ring
        rw [hd₁_eq, hd₂_eq] at hprod_pos
        have hprod_eq : ((s_step * κ_w) * (inner ℝ p₀.1 b₁ - p₀.2)) *
            ((s_step * κ_w) * (inner ℝ p₀.1 b₂ - p₀.2)) =
            (s_step * κ_w) ^ 2 * ((inner ℝ p₀.1 b₁ - p₀.2) * (inner ℝ p₀.1 b₂ - p₀.2)) := by ring
        rw [hprod_eq] at hprod_pos
        have hsq_nn : 0 ≤ (s_step * κ_w) ^ 2 := sq_nonneg _
        have hfactors_neg : (inner ℝ p₀.1 b₁ - p₀.2) * (inner ℝ p₀.1 b₂ - p₀.2) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) (by linarith)
        have hprod_np : (s_step * κ_w) ^ 2 *
            ((inner ℝ p₀.1 b₁ - p₀.2) * (inner ℝ p₀.1 b₂ - p₀.2)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hsq_nn (le_of_lt hfactors_neg)
        linarith
      
      refine ⟨hNotSame, ?_⟩
      have hm_P₂ : m ∈ annSurfCarrier (pullbackStarTris b₂ qs₂) := by
        rw [(hStarSliceEq (σ₂, b₂, qs₂) hs₂).1]
        dsimp only
        rw [hs₂_eq]
        exact ⟨hm_σp, hm_rad⟩
      rcases hm_P₂ with ⟨t₂, ht₂_s, hmt₂⟩
      rcases List.mem_map.mp ht₂_s with ⟨j₂, _, ht₂_eq⟩
      let u_a := t₂.2.1
      let u_b := t₂.2.2
      have hb₂_eq_t₂ : t₂.1 = b₂ := (Prod.mk.inj ht₂_eq).1.symm
      have hua_mem : u_a ∈ qs₂ := by dsimp only [u_a]; rw [← ht₂_eq]; exact List.getElem_mem _
      have hub_mem : u_b ∈ qs₂ := by dsimp only [u_b]; rw [← ht₂_eq]; exact List.getElem_mem _
      let t₁ : AnnTri3 := (b₁, q_a, q_b)
      have ht₁_all : t₁ ∈ K_all :=
        List.mem_flatMap.mpr ⟨(σ₁, b₁, qs₁), hs₁, List.mem_map_of_mem (List.mem_finRange j₁)⟩
      have ht₂_all : t₂ ∈ K_all := List.mem_flatMap.mpr ⟨(σ₂, b₂, qs₂), hs₂, ht₂_s⟩
      have hmt₁ : m ∈ annTriSet t₁ := hMidTri b₁ q_a q_b
      have hm_inter : m ∈ convexHull ℝ
          (({b₁, q_a, q_b} : Set R3) ∩ ({b₂, u_a, u_b} : Set R3)) := by
        have h := hConj8 t₁ ht₁_all t₂ ht₂_all
        have h2 : m ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hmt₁, hmt₂⟩
        rw [h] at h2
        simpa [t₁, hb₂_eq_t₂, u_a, u_b] using h2
      have hs₁_ne_s₂ : (σ₁, b₁, qs₁) ≠ (σ₂, b₂, qs₂) :=
        fun heq => hσp_ne (hs₂_eq.symm.trans (Prod.mk.inj heq).1.symm)
      have hb₁_ne_b₂ : b₁ ≠ b₂ := fun hb => hs₁_ne_s₂ (hConj9 (σ₁, b₁, qs₁) hs₁ (σ₂, b₂, qs₂) hs₂ hb)
      have hb₁_not_V₂ : b₁ ∉ ({b₂, u_a, u_b} : Set R3) := by
        rintro (h | h | h)
        · exact hb₁_ne_b₂ h
        · exact hConj10 (σ₁, b₁, qs₁) hs₁ (σ₂, b₂, qs₂) hs₂ u_a hua_mem h
        · exact hConj10 (σ₁, b₁, qs₁) hs₁ (σ₂, b₂, qs₂) hs₂ u_b hub_mem h
      have hqa_ne_b₂ : q_a ≠ b₂ := fun h => hConj10 (σ₂, b₂, qs₂) hs₂ (σ₁, b₁, qs₁) hs₁ q_a hqa_mem h.symm
      have hqb_ne_b₂ : q_b ≠ b₂ := fun h => hConj10 (σ₂, b₂, qs₂) hs₂ (σ₁, b₁, qs₁) hs₁ q_b hqb_mem h.symm
      have hqa_in_u : q_a = u_a ∨ q_a = u_b := by
        by_contra hnot
        push Not at hnot
        have hSub : ({b₁, q_a, q_b} : Set R3) ∩ ({b₂, u_a, u_b} : Set R3) ⊆ {q_b} := by
          rintro x ⟨hx₁, hx₂⟩
          rcases hx₁ with rfl | rfl | rfl
          · exact False.elim (hb₁_not_V₂ hx₂)
          · rcases hx₂ with h | h | h
            · exact False.elim (hqa_ne_b₂ h)
            · exact False.elim (hnot.1 h)
            · exact False.elim (hnot.2 h)
          · rfl
        have hm_single : m ∈ convexHull ℝ ({q_b} : Set R3) :=
          convexHull_mono hSub hm_inter
        rw [convexHull_singleton, Set.mem_singleton_iff] at hm_single
        have hdiff : (1 / 2 : ℝ) • (q_a - q_b) = 0 := by
          calc (1 / 2 : ℝ) • (q_a - q_b) = m - q_b := by dsimp only [m]; clear * -; ext idx; simp; ring
            _ = 0 := sub_eq_zero.mpr hm_single
        exact hqa_ne_qb (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (by norm_num)))
      have hqb_in_u : q_b = u_a ∨ q_b = u_b := by
        by_contra hnot
        push Not at hnot
        have hSub : ({b₁, q_a, q_b} : Set R3) ∩ ({b₂, u_a, u_b} : Set R3) ⊆ {q_a} := by
          rintro x ⟨hx₁, hx₂⟩
          rcases hx₁ with rfl | rfl | rfl
          · exact False.elim (hb₁_not_V₂ hx₂)
          · rfl
          · rcases hx₂ with h | h | h
            · exact False.elim (hqb_ne_b₂ h)
            · exact False.elim (hnot.1 h)
            · exact False.elim (hnot.2 h)
        have hm_single : m ∈ convexHull ℝ ({q_a} : Set R3) :=
          convexHull_mono hSub hm_inter
        rw [convexHull_singleton, Set.mem_singleton_iff] at hm_single
        have hdiff : (1 / 2 : ℝ) • (q_b - q_a) = 0 := by
          calc (1 / 2 : ℝ) • (q_b - q_a) = m - q_a := by dsimp only [m]; clear * -; ext idx; simp; ring
            _ = 0 := sub_eq_zero.mpr hm_single
        exact hqa_ne_qb.symm (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (by norm_num)))
      rcases hqa_in_u with hqa_ua | hqa_ub
      · rcases hqb_in_u with hqb_ua | hqb_ub
        · exact False.elim (hqa_ne_qb (hqa_ua.trans hqb_ua.symm))
        · exfalso
          have ht₂_same : t₂ = (b₂, q_a, q_b) :=
            Prod.ext hb₂_eq_t₂ (Prod.ext hqa_ua.symm hqb_ub.symm)
          rw [ht₂_same] at ht₂_s
          exact hNotSame ht₂_s
      · rcases hqb_in_u with hqb_ua | hqb_ub
        · have ht₂_opp : t₂ = (b₂, q_b, q_a) :=
            Prod.ext hb₂_eq_t₂ (Prod.ext hqb_ua.symm hqa_ub.symm)
          rwa [← ht₂_opp]
        · exact False.elim (hqa_ne_qb (hqa_ub.trans hqb_ub.symm))
    exact ⟨σ_plus, ρ_s, hρ_s, ⟨hσp_amb, hσp_ne⟩, hm_σp, hBall_union, hUniq_p, hOppTris⟩

  
  have hConj6 : (annDirEdges K_all).Nodup := by
    clear hPerAmb hCover hAmb_iff hCol_z hCol_x
    have hEq_flat : annDirEdges K_all =
        stars.flatMap (fun s => annDirEdges (pullbackStarTris s.2.1 s.2.2)) := by
      dsimp [K_all, starsTriList, annDirEdges]
      rw [List.flatMap_assoc]
    rw [hEq_flat, List.nodup_flatMap]
    refine ⟨fun s hs => ?_, hStars_nd.pairwise_of_forall_ne fun s₁ hs₁ s₂ hs₂ hne_s => ?_⟩
    · obtain ⟨_, _, _, _, _, hStar_s⟩ := hConj3 s hs
      exact hStar_s.2.2.2.2.2.2.2.2.2.1
    · change List.Disjoint _ _
      rw [List.disjoint_left]
      intro e he₁ he₂
      rcases List.mem_flatMap.mp he₁ with ⟨t₁, ht₁_s, he_t₁⟩
      rcases List.mem_flatMap.mp he₂ with ⟨t₂, ht₂_s, he_t₂⟩
      rcases List.mem_map.mp ht₁_s with ⟨j₁, _, rfl⟩
      rcases List.mem_map.mp ht₂_s with ⟨j₂, _, rfl⟩
      let q_a := s₁.2.2[j₁.val]'j₁.isLt
      let q_b := s₁.2.2[(j₁.val + 1) % s₁.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
      let u_a := s₂.2.2[j₂.val]'j₂.isLt
      let u_b := s₂.2.2[(j₂.val + 1) % s₂.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₂.isLt))
      have hqa_mem : q_a ∈ s₁.2.2 := List.getElem_mem _
      have hqb_mem : q_b ∈ s₁.2.2 := List.getElem_mem _
      have hua_mem : u_a ∈ s₂.2.2 := List.getElem_mem _
      have hub_mem : u_b ∈ s₂.2.2 := List.getElem_mem _
      have hb_ne : s₁.2.1 ≠ s₂.2.1 := fun hb => hne_s (hConj9 s₁ hs₁ s₂ hs₂ hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t₁ he_t₂
      have he_eq_q : e = (q_a, q_b) ∧ e = (u_a, u_b) := by
        rcases he_t₁ with rfl | hq_e | rfl
        · exfalso
          rcases he_t₂ with h | h | h
          · exact hb_ne (Prod.mk.inj h).1
          · exact hConj10 s₁ hs₁ s₂ hs₂ u_a hua_mem (Prod.mk.inj h).1
          · exact hConj10 s₁ hs₁ s₂ hs₂ u_b hub_mem (Prod.mk.inj h).1
        · refine ⟨hq_e, ?_⟩
          rcases he_t₂ with h | hu_e | h
          · exfalso
            exact hConj10 s₂ hs₂ s₁ hs₁ q_a hqa_mem (Prod.mk.inj (hq_e.symm.trans h)).1.symm
          · exact hu_e
          · exfalso
            exact hConj10 s₂ hs₂ s₁ hs₁ q_b hqb_mem (Prod.mk.inj (hq_e.symm.trans h)).2.symm
        · exfalso
          rcases he_t₂ with h | h | h
          · exact hConj10 s₁ hs₁ s₂ hs₂ u_a hua_mem (Prod.mk.inj h).2
          · exact hConj10 s₁ hs₁ s₂ hs₂ u_b hub_mem (Prod.mk.inj h).2
          · exact hb_ne (Prod.mk.inj h).2
      have hpair_eq : (q_a, q_b) = (u_a, u_b) := he_eq_q.1.symm.trans he_eq_q.2
      have hua_eq : u_a = q_a := (Prod.mk.inj hpair_eq).1.symm
      have hub_eq : u_b = q_b := (Prod.mk.inj hpair_eq).2.symm
      have ht₂_same : (s₂.2.1, q_a, q_b) ∈ pullbackStarTris s₂.2.1 s₂.2.2 := by
        have h : (s₂.2.1, u_a, u_b) ∈ pullbackStarTris s₂.2.1 s₂.2.2 := ht₂_s
        rwa [hua_eq, hub_eq] at h
      let m := (1 / 2 : ℝ) • (q_a + q_b)
      have hm_P₂ : m ∈ annSurfCarrier (pullbackStarTris s₂.2.1 s₂.2.2) :=
        ⟨(s₂.2.1, q_a, q_b), ht₂_same, hMidTri s₂.2.1 q_a q_b⟩
      have hm_c₂ : m ∈ polyCellSet (ch s₂.1) := by
        rw [(hStarSliceEq s₂ hs₂).1] at hm_P₂; exact hm_P₂.1
      have hne_fst : s₂.1 ≠ s₁.1 := fun heq => hne_s (hStars_fst_inj s₁ hs₁ s₂ hs₂ heq.symm)
      obtain ⟨σ_plus, _, _, _, _, _, hUniq_p, hOpp_p⟩ := hEdgeMaster s₁ hs₁ j₁
      have hs₂_plus : s₂.1 = σ_plus :=
        hUniq_p s₂.1 (hStarAmb s₂ hs₂).2.1 hne_fst hm_c₂
      exact (hOpp_p s₂ hs₂ hs₂_plus).1 ht₂_same

  
  have hConj12 : ∀ s ∈ stars, ∀ j : Fin s.2.2.length,
      let q_a := s.2.2[j.val]'j.isLt
      let q_b := s.2.2[(j.val + 1) % s.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      let m := (1 / 2 : ℝ) • (q_a + q_b)
      ((q_b, q_a) ∈ annDirEdges K_all ↔ |Φ_init m 0| < c_slice) := by
    intro s₁ hs₁ j₁
    dsimp only
    let q_a := s₁.2.2[j₁.val]'j₁.isLt
    let q_b := s₁.2.2[(j₁.val + 1) % s₁.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
    let m := (1 / 2 : ℝ) • (q_a + q_b)
    obtain ⟨σ_plus, ρ_s, hρ_s, ⟨hσp_amb, hσp_ne⟩, hm_σp, hBall_union, hUniq_p, hOpp_p⟩ :=
      hEdgeMaster s₁ hs₁ j₁
    obtain ⟨hσ₁_int, hσ₁_amb, _⟩ := hStarAmb s₁ hs₁
    obtain ⟨_, _, _, _, _, hStar₁⟩ := hConj3 s₁ hs₁
    have hqa_mem : q_a ∈ s₁.2.2 := List.getElem_mem _
    have hqb_mem : q_b ∈ s₁.2.2 := List.getElem_mem _
    have hm_P₁ : m ∈ annSurfCarrier (pullbackStarTris s₁.2.1 s₁.2.2) :=
      ⟨(s₁.2.1, q_a, q_b), List.mem_map_of_mem (List.mem_finRange j₁), hMidTri s₁.2.1 q_a q_b⟩
    have hm_c₁ : m ∈ polyCellSet (ch s₁.1) := by
      rw [(hStarSliceEq s₁ hs₁).1] at hm_P₁; exact hm_P₁.1
    have hm_rad : ρ_init m = c_rad := by
      rw [(hStarSliceEq s₁ hs₁).1] at hm_P₁; exact hm_P₁.2
    constructor
    · 
      intro he_opp
      rcases List.mem_flatMap.mp he_opp with ⟨t₂, ht₂_all, he_in_t₂⟩
      rcases List.mem_flatMap.mp ht₂_all with ⟨s₂, hs₂, ht₂_s⟩
      rcases List.mem_map.mp ht₂_s with ⟨j₂, _, rfl⟩
      let u_a := s₂.2.2[j₂.val]'j₂.isLt
      let u_b := s₂.2.2[(j₂.val + 1) % s₂.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₂.isLt))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in_t₂
      have hu_eq : (q_b, q_a) = (u_a, u_b) := by
        rcases he_in_t₂ with h | h | h
        · exfalso; exact hConj10 s₂ hs₂ s₁ hs₁ q_b hqb_mem (Prod.mk.inj h).1.symm
        · exact h
        · exfalso; exact hConj10 s₂ hs₂ s₁ hs₁ q_a hqa_mem (Prod.mk.inj h).2.symm
      have hua_eq : u_a = q_b := (Prod.mk.inj hu_eq).1.symm
      have hub_eq : u_b = q_a := (Prod.mk.inj hu_eq).2.symm
      have hs₂_ne_s₁ : s₂ ≠ s₁ := by
        intro hs_eq
        subst hs_eq
        have hk3 : 3 ≤ s₂.2.2.length := hStar₁.1
        have hnd : s₂.2.2.Nodup := hStar₁.2.1
        have hij1 : j₂.val = (j₁.val + 1) % s₂.2.2.length := (hnd.getElem_inj_iff).mp hua_eq
        have hij2 : (j₂.val + 1) % s₂.2.2.length = j₁.val := (hnd.getElem_inj_iff).mp hub_eq
        by_cases h1 : j₁.val + 1 < s₂.2.2.length
        · rw [Nat.mod_eq_of_lt h1] at hij1
          by_cases h2 : j₂.val + 1 < s₂.2.2.length
          · rw [Nat.mod_eq_of_lt h2] at hij2; omega
          · have hsum2 : j₂.val + 1 = s₂.2.2.length := by have := j₂.isLt; omega
            rw [hsum2, Nat.mod_self] at hij2; omega
        · have hsum1 : j₁.val + 1 = s₂.2.2.length := by have := j₁.isLt; omega
          rw [hsum1, Nat.mod_self] at hij1
          have h2 : j₂.val + 1 < s₂.2.2.length := by omega
          rw [Nat.mod_eq_of_lt h2] at hij2; omega
      have hne_fst : s₂.1 ≠ s₁.1 := fun heq => hs₂_ne_s₁ (hStars_fst_inj s₂ hs₂ s₁ hs₁ heq)
      have hm_t₂ : m ∈ annTriSet (s₂.2.1, u_a, u_b) := by
        rw [hua_eq, hub_eq]
        have hcomm : (1 / 2 : ℝ) • (q_a + q_b) = (1 / 2 : ℝ) • (q_b + q_a) := by rw [add_comm]
        dsimp only [m]
        rw [hcomm]
        exact hMidTri s₂.2.1 q_b q_a
      have hm_P₂ : m ∈ annSurfCarrier (pullbackStarTris s₂.2.1 s₂.2.2) := ⟨_, ht₂_s, hm_t₂⟩
      have hm_c₂ : m ∈ polyCellSet (ch s₂.1) := by
        rw [(hStarSliceEq s₂ hs₂).1] at hm_P₂; exact hm_P₂.1
      have hs₂_plus : s₂.1 = σ_plus := hUniq_p s₂.1 (hStarAmb s₂ hs₂).2.1 hne_fst hm_c₂
      have hσp_int : σ_plus ∈ sigs_int := by rw [← hs₂_plus]; exact (hStarAmb s₂ hs₂).1
      have hBall_le : ∀ w ∈ Metric.ball m ρ_s, |Φ_init w 0| ≤ c_slice := by
        intro w hw
        rcases hBall_union hw with hw₁ | hwp
        · exact (((hPerAmb s₁.1 hσ₁_amb).2.2.2.2.2.2.2.2.2.2).mp hσ₁_int w hw₁).1
        · exact (((hPerAmb σ_plus hσp_amb).2.2.2.2.2.2.2.2.2.2).mp hσp_int w hwp).1
      rcases lt_or_eq_of_le (hBall_le m (Metric.mem_ball_self hρ_s)) with hlt | heq
      · exact hlt
      · exfalso
        have hm_W : m ∈ W_amb := ((hAmb_iff s₁.1).mp hσ₁_amb).2.2 hm_c₁
        obtain ⟨hΦ_inv, hht_inv⟩ := hCol_z m hm_W (by rw [heq]; dsimp only [c_slice]; linarith)
        let x_m : R3 := Φ_init m
        have hht_xm : h_tilde x_m = m := by dsimp [x_m]; rwa [hΦ_inv]
        have hxm0_abs : |x_m 0| = c_slice := heq
        have hxm_rad : max (|x_m 1 - p.1|) (|x_m 2 - p.2|) = c_rad := hm_rad
        obtain ⟨δ_ht, hδ_ht, hCont_ball⟩ :=
          Metric.continuous_iff.mp hCont_ht x_m ρ_s hρ_s
        let t : ℝ := min ((1 / 16 : ℝ) * δ_x) ((1 / 2 : ℝ) * δ_ht)
        have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
        have ht_le_x : t ≤ (1 / 16 : ℝ) * δ_x := min_le_left _ _
        have ht_lt_ht : t < δ_ht :=
          lt_of_le_of_lt (min_le_right _ _) (by linarith)
        let ε_end : ℝ := if 0 ≤ x_m 0 then 1 else -1
        have hε_cases : ε_end = 1 ∨ ε_end = -1 := by
          dsimp [ε_end]; split_ifs <;> simp
        let x_t : R3 := BraidClosure.mkR3 (x_m 0 + ε_end * t) (x_m 1) (x_m 2)
        have hxt0_abs : |x_t 0| = c_slice + t := by
          have hxt0 : x_t 0 = x_m 0 + ε_end * t := by simp [x_t, BraidClosure.mkR3]
          rw [hxt0]
          by_cases h0_nn : 0 ≤ x_m 0
          · have hxm0 : x_m 0 = c_slice := (abs_of_nonneg h0_nn).symm.trans hxm0_abs
            have hε1 : ε_end = 1 := by simp [ε_end, h0_nn]
            rw [hxm0, hε1, one_mul, abs_of_pos (by linarith)]
          · have hxm0 : x_m 0 = -c_slice := by
              have h := (abs_of_neg (lt_of_not_ge h0_nn)).symm.trans hxm0_abs
              linarith
            have hεm1 : ε_end = -1 := by simp [ε_end, h0_nn]
            rw [hxm0, hεm1]
            have hneg_eq : -c_slice + (-1 : ℝ) * t = -(c_slice + t) := by ring
            rw [hneg_eq, abs_neg, abs_of_pos (by linarith)]
        have hdist_xt : dist x_t x_m = t := by
          rw [dist_eq_norm]
          have hsq : ‖x_t - x_m‖ ^ 2 = ∑ i : Fin 3, ‖(x_t - x_m).ofLp i‖ ^ 2 :=
            PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (x_t - x_m)
          rw [Fin.sum_univ_three] at hsq
          have h0 : (x_t - x_m).ofLp 0 = ε_end * t := by simp [x_t, BraidClosure.mkR3]
          have h1 : (x_t - x_m).ofLp 1 = 0 := by simp [x_t, BraidClosure.mkR3]
          have h2 : (x_t - x_m).ofLp 2 = 0 := by simp [x_t, BraidClosure.mkR3]
          rw [h0, h1, h2] at hsq
          simp only [Real.norm_eq_abs, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, add_zero] at hsq
          have hε2 : ε_end ^ 2 = 1 := by rcases hε_cases with h | h <;> rw [h] <;> norm_num
          have hsq_eq : ‖x_t - x_m‖ ^ 2 = t ^ 2 := by nlinarith
          have hnn : 0 ≤ ‖x_t - x_m‖ := norm_nonneg _
          nlinarith
        have hht_xt_ball : h_tilde x_t ∈ Metric.ball m ρ_s := by
          rw [Metric.mem_ball, ← hht_xm]
          exact hCont_ball x_t (by rw [hdist_xt]; exact ht_lt_ht)
        have hxt_le_slice : |Φ_init (h_tilde x_t) 0| ≤ c_slice := hBall_le _ hht_xt_ball
        have hxt_rad : max (|x_t 1 - p.1|) (|x_t 2 - p.2|) = c_rad := by
          have h1 : x_t 1 = x_m 1 := by simp [x_t, BraidClosure.mkR3]
          have h2 : x_t 2 = x_m 2 := by simp [x_t, BraidClosure.mkR3]
          rw [h1, h2, hxm_rad]
        have hΦ_xt : Φ_init (h_tilde x_t) = x_t :=
          (hCol_x x_t (by rw [hxt0_abs]; dsimp only [c_slice]; linarith)
            (by rw [hxt_rad]; exact hc_rad_34)
            (by rw [hxt0_abs]; dsimp only [c_slice]; linarith)).2
        rw [hΦ_xt, hxt0_abs] at hxt_le_slice
        linarith
    · 
      intro hm_lt_raw
      have hm_lt : |(Φ_init m).ofLp 0| < c₁ - (9 / 4 : ℝ) * δ_x := hm_lt_raw
      obtain ⟨hm_gt_neg, hm_lt_pos⟩ := abs_lt.mp hm_lt
      have hm_rad_raw : max |(Φ_init m).ofLp 1 - p.1| |(Φ_init m).ofLp 2 - p.2| = c_rad := hm_rad
      obtain ⟨_, _, hc3, hc4, _, _, hc7, hc8, _, _, hInt_char_p⟩ := hPerAmb σ_plus hσp_amb
      have hz_hi : ∀ z ∈ polyCellSet (ch σ_plus), (Φ_init z).ofLp 0 ≤ c_slice := by
        rcases hc3 with h | h
        · exact h
        · exfalso; linarith [h m hm_σp]
      have hz_lo : ∀ z ∈ polyCellSet (ch σ_plus), -c_slice ≤ (Φ_init z).ofLp 0 := by
        rcases hc4 with h | h
        · exfalso; linarith [h m hm_σp]
        · exact h
      have hr_lo : ∀ z ∈ polyCellSet (ch σ_plus), r₀ - (1 / 2 : ℝ) * δ_r ≤ ρ_init z := by
        rcases hc7 with h | h
        · exfalso
          have h0 : max |(Φ_init m).ofLp 1 - p.1| |(Φ_init m).ofLp 2 - p.2| ≤ r₀ - 1 / 2 * δ_r :=
            h m hm_σp
          linarith [hm_rad_raw, hc_rad.1]
        · exact h
      have hr_hi : ∀ z ∈ polyCellSet (ch σ_plus), ρ_init z ≤ r₀ + (1 / 2 : ℝ) * δ_r := by
        rcases hc8 with h | h
        · exact h
        · exfalso
          have h0 : r₀ + 1 / 2 * δ_r ≤ max |(Φ_init m).ofLp 1 - p.1| |(Φ_init m).ofLp 2 - p.2| :=
            h m hm_σp
          linarith [hm_rad_raw, hc_rad.2]
      have hσp_int : σ_plus ∈ sigs_int :=
        hInt_char_p.mpr fun z hz =>
          ⟨abs_le.mpr ⟨hz_lo z hz, hz_hi z hz⟩,
           abs_le.mpr ⟨by linarith [hr_lo z hz], by linarith [hr_hi z hz]⟩⟩
      have hσp_fst : σ_plus ∈ stars.map Prod.fst :=
        (hConj2 σ_plus).mpr ⟨hσp_int, ⟨m, hm_σp, hm_rad⟩⟩
      rcases List.mem_map.mp hσp_fst with ⟨s₂, hs₂, hs₂_fst⟩
      have ht₂_s : (s₂.2.1, q_b, q_a) ∈ pullbackStarTris s₂.2.1 s₂.2.2 :=
        (hOpp_p s₂ hs₂ hs₂_fst).2
      have ht₂_all : (s₂.2.1, q_b, q_a) ∈ K_all :=
        List.mem_flatMap.mpr ⟨s₂, hs₂, ht₂_s⟩
      show (q_b, q_a) ∈ annDirEdges K_all
      exact List.mem_flatMap.mpr ⟨(s₂.2.1, q_b, q_a), ht₂_all, by simp⟩

  exact ⟨stars, hConj1, hConj2, hConj3, hConj4, hConj5, hConj6, hConj7,
    hConj8, hConj9, hConj10, hConj11, hConj12⟩

