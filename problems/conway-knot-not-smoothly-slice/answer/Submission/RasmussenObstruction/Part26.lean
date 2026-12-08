import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part25

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem extrema_sublevel_surf_transitions (R : ℕ) (X : ℕ → R3 × ℝ)
    (hR : 2 ≤ R)
    (hBdy : ∀ w, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → (X w).2 = 0)
    (v₀ : ℕ) (hv₀ : v₀ < hexPolarNumIntVerts R)
    (hLinkLen : (hexPolarLink R v₀).length = 6)
    (hStarVerts : ∀ T ∈ hexPolarTriangles R, v₀ ∈ [T.1, T.2.1, T.2.2] →
      T.1 ∈ v₀ :: hexPolarLink R v₀ ∧
      T.2.1 ∈ v₀ :: hexPolarLink R v₀ ∧
      T.2.2 ∈ v₀ :: hexPolarLink R v₀)
    (δ_win : ℝ) (hδ_pos : 0 < δ_win) (hδ_lt : δ_win < (X v₀).2)
    (h_sep : ∀ u < hexPolarNumIntVerts R, u ≠ v₀ → δ_win < |(X u).2 - (X v₀).2|)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) δ_win) :
    ((∀ u ∈ hexPolarLink R v₀, (X v₀).2 < (X u).2) →
      rawSliceNumSecond R X ((X v₀).2 + η) = rawSliceNumSecond R X ((X v₀).2 - η) + 1 ∧
      ∃ τ : ℕ → ℕ,
        τ 0 = 0 ∧
        Set.BijOn τ
          (Set.Icc 1 (rawSliceNumSecond R X ((X v₀).2 - η) + 1))
          (Set.Icc 1 (rawSliceNumSecond R X ((X v₀).2 - η) + 1)) ∧
        τ (sublevelCompIdx R X ((X v₀).2 + η) v₀) =
          rawSliceNumSecond R X ((X v₀).2 - η) + 1 ∧
        ∀ w < hexPolarNumVerts R, w ≠ v₀ → (X w).2 < (X v₀).2 - η →
          τ (sublevelCompIdx R X ((X v₀).2 + η) w) =
            sublevelCompIdx R X ((X v₀).2 - η) w) ∧
    ((∀ u ∈ hexPolarLink R v₀, (X u).2 < (X v₀).2) →
      rawSliceNumSecond R X ((X v₀).2 + η) = rawSliceNumSecond R X ((X v₀).2 - η) ∧
      sublevelCompIdx R X ((X v₀).2 - η) ((hexPolarLink R v₀).getD 0 0) ≤
        rawSliceNumSecond R X ((X v₀).2 - η) ∧
      (∀ u ∈ hexPolarLink R v₀,
        sublevelCompIdx R X ((X v₀).2 - η) u =
          sublevelCompIdx R X ((X v₀).2 - η) ((hexPolarLink R v₀).getD 0 0)) ∧
      ∃ τ : ℕ → ℕ,
        τ 0 = 0 ∧
        Set.BijOn τ
          (Set.Icc 1 (rawSliceNumSecond R X ((X v₀).2 - η)))
          (Set.Icc 1 (rawSliceNumSecond R X ((X v₀).2 - η))) ∧
        ∀ w < hexPolarNumVerts R, w ≠ v₀ → (X w).2 < (X v₀).2 - η →
          τ (sublevelCompIdx R X ((X v₀).2 + η) w) =
            sublevelCompIdx R X ((X v₀).2 - η) w) :=
by
  obtain ⟨hη_pos, hη_lt⟩ := hη
  have hIntLeV : hexPolarNumIntVerts R ≤ hexPolarNumVerts R := by
    unfold hexPolarNumIntVerts hexPolarNumVerts
    have hle : R - 1 ≤ R + 1 := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_left (3 * R) hle) 1
  have hv₀_V : v₀ < hexPolarNumVerts R := lt_of_lt_of_le hv₀ hIntLeV
  have hN_ne_v₀ : hexPolarNumIntVerts R ≠ v₀ := ne_of_gt hv₀

  
  have hTriBounds : ∀ T ∈ hexPolarTriangles R,
      T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧ T.2.2 < hexPolarNumVerts R := by
    intro T hT
    have hV19 : 19 ≤ hexPolarNumVerts R := by unfold hexPolarNumVerts; nlinarith
    unfold hexPolarTriangles at hT
    rw [if_neg (by omega)] at hT
    dsimp only at hT
    rw [List.mem_append] at hT
    rcases hT with hFan | hStrips
    · rw [List.mem_map] at hFan
      rcases hFan with ⟨s, hs, rfl⟩
      rw [List.mem_range] at hs
      have hmod : (s + 1) % 6 < 6 := Nat.mod_lt _ (by decide)
      dsimp only
      exact ⟨by omega, by omega, by omega⟩
    · rw [List.mem_flatMap] at hStrips
      rcases hStrips with ⟨j, hj, hT_j⟩
      rw [List.mem_map] at hj
      rcases hj with ⟨d, hd, rfl⟩
      rw [List.mem_range] at hd
      have hdR : d + 2 ≤ R := by omega
      rw [List.mem_flatMap] at hT_j
      rcases hT_j with ⟨s, _, hT_s⟩
      have hsub1 : (d + 2) - 1 = d + 1 := by omega
      have hsub2 : (d + 1) - 1 = d := by omega
      have hinV : ∀ k : ℕ,
          hexPolarRingStart ((d + 2) - 1) + (((d + 2) - 1) * s + k) % (6 * ((d + 2) - 1)) <
            hexPolarNumVerts R := by
        intro k
        rw [hsub1]
        have hmod : ((d + 1) * s + k) % (6 * (d + 1)) < 6 * (d + 1) := Nat.mod_lt _ (by omega)
        unfold hexPolarRingStart hexPolarNumVerts
        rw [if_neg (by omega), hsub2]
        nlinarith
      have houtV : ∀ k : ℕ,
          hexPolarRingStart (d + 2) + ((d + 2) * s + k) % (6 * (d + 2)) <
            hexPolarNumVerts R := by
        intro k
        have hmod : ((d + 2) * s + k) % (6 * (d + 2)) < 6 * (d + 2) := Nat.mod_lt _ (by omega)
        unfold hexPolarRingStart hexPolarNumVerts
        rw [if_neg (by omega), hsub1]
        nlinarith
      rw [List.mem_append] at hT_s
      rcases hT_s with hUp | hDn
      · rw [List.mem_map] at hUp
        rcases hUp with ⟨k, _, rfl⟩
        exact ⟨hinV k, houtV k, houtV (k + 1)⟩
      · rw [List.mem_map] at hDn
        rcases hDn with ⟨k, _, rfl⟩
        exact ⟨hinV k, houtV (k + 1), hinV (k + 1)⟩

  
  have step_symm : ∀ (t : ℝ) {u₁ u₂ : ℕ},
      SublevelStep R X t u₁ u₂ → SublevelStep R X t u₂ u₁ := by
    intro t u₁ u₂ h
    rcases h with ⟨hu₁, hu₂, ht₁, ht₂, T, hT, hm₁, hm₂⟩
    exact ⟨hu₂, hu₁, ht₂, ht₁, T, hT, hm₂, hm₁⟩

  have rtg_symm : ∀ (t : ℝ) {u₁ u₂ : ℕ},
      Relation.ReflTransGen (SublevelStep R X t) u₁ u₂ →
      Relation.ReflTransGen (SublevelStep R X t) u₂ u₁ := by
    intro t u₁ u₂ h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact (Relation.ReflTransGen.single (step_symm t hbc)).trans ih

  have rtg_mono : ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ → ∀ {u₁ u₂ : ℕ},
      Relation.ReflTransGen (SublevelStep R X t₁) u₁ u₂ →
      Relation.ReflTransGen (SublevelStep R X t₂) u₁ u₂ := by
    intro t₁ t₂ hle u₁ u₂ h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        rcases hbc with ⟨ha, hb, hta, htb, T, hT, hma, hmb⟩
        exact ih.tail ⟨ha, hb, lt_of_lt_of_le hta hle, lt_of_lt_of_le htb hle, T, hT, hma, hmb⟩

  have mem_low_iff : ∀ (t : ℝ) (u : ℕ),
      u ∈ sublevelLowVerts R X t ↔ u < hexPolarNumVerts R ∧ (X u).2 < t := by
    intro t u
    unfold sublevelLowVerts
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]

  have mem_reps_iff : ∀ (t : ℝ) (u : ℕ),
      u ∈ sublevelNonRootReps R X t ↔
        u ∈ sublevelLowVerts R X t ∧
        ¬ Relation.ReflTransGen (SublevelStep R X t) u (hexPolarNumIntVerts R) ∧
        (∀ u' ∈ sublevelLowVerts R X t,
          Relation.ReflTransGen (SublevelStep R X t) u u' → u ≤ u') := by
    intro t u
    unfold sublevelNonRootReps
    simp only [List.mem_filter, decide_eq_true_eq]

  have reps_nodup : ∀ (t : ℝ), (sublevelNonRootReps R X t).Nodup := by
    intro t
    unfold sublevelNonRootReps sublevelLowVerts
    exact ((List.pairwise_lt_range.filter _).filter _).imp ne_of_lt

  have comp_le : ∀ (t : ℝ) (u : ℕ), sublevelCompIdx R X t u ≤ rawSliceNumSecond R X t := by
    intro t u
    unfold sublevelCompIdx rawSliceNumSecond
    by_cases hb : @decide (Relation.ReflTransGen (SublevelStep R X t) u (hexPolarNumIntVerts R))
        (Classical.propDecidable _) = true
    · rw [if_pos hb]
      exact Nat.zero_le _
    · rw [if_neg hb]
      dsimp only
      generalize hfind : (List.range (sublevelNonRootReps R X t).length).find?
        (fun idx => @decide (Relation.ReflTransGen (SublevelStep R X t) u
          ((sublevelNonRootReps R X t).getD idx 0)) (Classical.propDecidable _)) = opt
      cases opt with
      | none => exact Nat.zero_le _
      | some idx =>
          dsimp only
          have hmem := List.mem_of_find?_eq_some hfind
          rw [List.mem_range] at hmem
          omega

  have comp_eq_zero_of_root : ∀ (t : ℝ) (u : ℕ),
      Relation.ReflTransGen (SublevelStep R X t) u (hexPolarNumIntVerts R) →
      sublevelCompIdx R X t u = 0 := by
    intro t u hroot
    have hb : @decide (Relation.ReflTransGen (SublevelStep R X t) u (hexPolarNumIntVerts R))
        (Classical.propDecidable _) = true := by
      simp only [decide_eq_true_eq]
      exact hroot
    unfold sublevelCompIdx
    rw [if_pos hb]

  have comp_congr : ∀ (t : ℝ) {u₁ u₂ : ℕ},
      Relation.ReflTransGen (SublevelStep R X t) u₁ u₂ →
      sublevelCompIdx R X t u₁ = sublevelCompIdx R X t u₂ := by
    intro t u₁ u₂ h
    have h_iff : ∀ z : ℕ,
        Relation.ReflTransGen (SublevelStep R X t) u₁ z ↔
        Relation.ReflTransGen (SublevelStep R X t) u₂ z :=
      fun z => ⟨fun h1 => (rtg_symm t h).trans h1, fun h2 => h.trans h2⟩
    have h_dec : ∀ z : ℕ,
        @decide (Relation.ReflTransGen (SublevelStep R X t) u₁ z) (Classical.propDecidable _) =
        @decide (Relation.ReflTransGen (SublevelStep R X t) u₂ z) (Classical.propDecidable _) := by
      intro z
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact h_iff z
    have h_fun : (fun idx => @decide (Relation.ReflTransGen (SublevelStep R X t) u₁
          ((sublevelNonRootReps R X t).getD idx 0)) (Classical.propDecidable _)) =
        (fun idx => @decide (Relation.ReflTransGen (SublevelStep R X t) u₂
          ((sublevelNonRootReps R X t).getD idx 0)) (Classical.propDecidable _)) := by
      funext idx
      exact h_dec _
    unfold sublevelCompIdx
    dsimp only
    rw [h_dec (hexPolarNumIntVerts R), h_fun]

  have comp_getElem_reps : ∀ (t : ℝ) (idx : ℕ) (hidx : idx < (sublevelNonRootReps R X t).length),
      sublevelCompIdx R X t ((sublevelNonRootReps R X t)[idx]'hidx) = idx + 1 := by
    intro t idx hidx
    let r := (sublevelNonRootReps R X t)[idx]'hidx
    have hr_mem : r ∈ sublevelNonRootReps R X t := List.getElem_mem hidx
    obtain ⟨hr_low, hr_nroot, hr_min⟩ := (mem_reps_iff t r).mp hr_mem
    have hb : ¬ (@decide (Relation.ReflTransGen (SublevelStep R X t) r (hexPolarNumIntVerts R))
        (Classical.propDecidable _) = true) := by
      simp only [decide_eq_true_eq]
      exact hr_nroot
    unfold sublevelCompIdx
    rw [if_neg hb]
    dsimp only
    let p : ℕ → Bool := fun j =>
      @decide (Relation.ReflTransGen (SublevelStep R X t) r
        ((sublevelNonRootReps R X t).getD j 0)) (Classical.propDecidable _)
    have hp_idx : p idx = true := by
      dsimp only [p]
      rw [List.getD_eq_getElem (sublevelNonRootReps R X t) 0 hidx]
      simp only [decide_eq_true_eq]
      exact Relation.ReflTransGen.refl
    generalize hfind : (List.range (sublevelNonRootReps R X t).length).find? p = opt
    cases opt with
    | none =>
        exact False.elim ((List.find?_eq_none.mp hfind idx (List.mem_range.mpr hidx)) hp_idx)
    | some j =>
        dsimp only
        have hj : j < (sublevelNonRootReps R X t).length :=
          List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hpj : p j = true := List.find?_some hfind
        dsimp only [p] at hpj
        rw [List.getD_eq_getElem (sublevelNonRootReps R X t) 0 hj] at hpj
        simp only [decide_eq_true_eq] at hpj
        have hj_mem : (sublevelNonRootReps R X t)[j]'hj ∈ sublevelNonRootReps R X t :=
          List.getElem_mem hj
        obtain ⟨hj_low, _, hj_min⟩ := (mem_reps_iff t _).mp hj_mem
        have hle1 : r ≤ (sublevelNonRootReps R X t)[j]'hj := hr_min _ hj_low hpj
        have hle2 : (sublevelNonRootReps R X t)[j]'hj ≤ r := hj_min r hr_low (rtg_symm t hpj)
        have heq_elem : (sublevelNonRootReps R X t)[j]'hj =
            (sublevelNonRootReps R X t)[idx]'hidx := le_antisymm hle2 hle1
        have heq_idx : j = idx := (List.Nodup.getElem_inj_iff (reps_nodup t)).mp heq_elem
        omega

  have exists_rep_of_nonroot : ∀ (t : ℝ) (u : ℕ),
      u ∈ sublevelLowVerts R X t →
      ¬ Relation.ReflTransGen (SublevelStep R X t) u (hexPolarNumIntVerts R) →
      ∃ (idx : ℕ) (hidx : idx < (sublevelNonRootReps R X t).length),
        sublevelCompIdx R X t u = idx + 1 ∧
        Relation.ReflTransGen (SublevelStep R X t) u ((sublevelNonRootReps R X t)[idx]'hidx) := by
    intro t u hu_low hu_nroot
    let F : Finset ℕ := ((sublevelLowVerts R X t).filter (fun z =>
      @decide (Relation.ReflTransGen (SublevelStep R X t) u z) (Classical.propDecidable _))).toFinset
    have huF : u ∈ F := by
      simp only [F, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨hu_low, Relation.ReflTransGen.refl⟩
    let r : ℕ := F.min' ⟨u, huF⟩
    have hrF : r ∈ F := Finset.min'_mem F ⟨u, huF⟩
    have hr_unpack : r ∈ sublevelLowVerts R X t ∧
        Relation.ReflTransGen (SublevelStep R X t) u r := by
      simpa only [F, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] using hrF
    have hr_reps : r ∈ sublevelNonRootReps R X t := by
      rw [mem_reps_iff]
      refine ⟨hr_unpack.1, ?_, ?_⟩
      · intro hr_root
        exact hu_nroot (hr_unpack.2.trans hr_root)
      · intro u' hu'_low hru'
        have hu'F : u' ∈ F := by
          simp only [F, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨hu'_low, hr_unpack.2.trans hru'⟩
        exact Finset.min'_le F u' hu'F
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hr_reps
    refine ⟨idx, hidx, ?_, ?_⟩
    · rw [comp_congr t hr_unpack.2, ← hget]
      exact comp_getElem_reps t idx hidx
    · rw [hget]
      exact hr_unpack.2

  
  have bij_of_mutual_inv : ∀ (A B : ℕ) (f g : ℕ → ℕ),
      Set.MapsTo f (Set.Icc 1 A) (Set.Icc 1 B) →
      Set.MapsTo g (Set.Icc 1 B) (Set.Icc 1 A) →
      (∀ α ∈ Set.Icc 1 A, g (f α) = α) →
      (∀ β ∈ Set.Icc 1 B, f (g β) = β) →
      A = B ∧ Set.BijOn f (Set.Icc 1 B) (Set.Icc 1 B) := by
    intro A B f g hf hg hgf hfg
    have hinj_f : Set.InjOn f (Set.Icc 1 A) := by
      intro x hx y hy hxy
      rw [← hgf x hx, ← hgf y hy, hxy]
    have hinj_g : Set.InjOn g (Set.Icc 1 B) := by
      intro x hx y hy hxy
      rw [← hfg x hx, ← hfg y hy, hxy]
    have hle1 : (Finset.Icc 1 A).card ≤ (Finset.Icc 1 B).card :=
      Finset.card_le_card_of_injOn f
        (by rwa [Finset.coe_Icc, Finset.coe_Icc])
        (by rwa [Finset.coe_Icc])
    have hle2 : (Finset.Icc 1 B).card ≤ (Finset.Icc 1 A).card :=
      Finset.card_le_card_of_injOn g
        (by rwa [Finset.coe_Icc, Finset.coe_Icc])
        (by rwa [Finset.coe_Icc])
    rw [Nat.card_Icc, Nat.card_Icc] at hle1 hle2
    have hAB : A = B := by omega
    subst hAB
    refine ⟨rfl, Set.BijOn.mk hf hinj_f ?_⟩
    intro β hβ
    exact ⟨g β, hg hβ, hfg β hβ⟩

  
  let t_star : ℝ := (X v₀).2
  let t_m : ℝ := t_star - η
  let t_p : ℝ := t_star + η
  have htm_le_tp : t_m ≤ t_p := by dsimp [t_m, t_p]; linarith

  have h_dichot : ∀ u < hexPolarNumVerts R, u ≠ v₀ → (X u).2 < t_m ∨ t_p < (X u).2 := by
    intro u huV hne
    by_cases huN : u < hexPolarNumIntVerts R
    · have hsep := h_sep u huN hne
      rw [lt_abs] at hsep
      rcases hsep with h1 | h2
      · exact Or.inr (by dsimp [t_p, t_star] at *; linarith)
      · exact Or.inl (by dsimp [t_m, t_star] at *; linarith)
    · have hz := hBdy u (by omega) huV
      exact Or.inl (by dsimp [t_m, t_star] at *; linarith)

  have h_low_non_v₀ : ∀ u : ℕ, u ≠ v₀ →
      (u ∈ sublevelLowVerts R X t_p ↔ u ∈ sublevelLowVerts R X t_m) := by
    intro u hne
    rw [mem_low_iff, mem_low_iff]
    constructor
    · rintro ⟨huV, hlt⟩
      rcases h_dichot u huV hne with h1 | h2
      · exact ⟨huV, h1⟩
      · exact False.elim (by linarith)
    · rintro ⟨huV, hlt⟩
      exact ⟨huV, lt_of_lt_of_le hlt htm_le_tp⟩

  have mem_tri_iff : ∀ (u : ℕ) (T : ℕ × ℕ × ℕ),
      u ∈ [T.1, T.2.1, T.2.2] ↔ (u = T.1 ∨ u = T.2.1 ∨ u = T.2.2) := by
    intro u T
    simp only [List.mem_cons, List.not_mem_nil, or_false]

  constructor
  · 
    intro hMin
    have h_step_iso_right : ∀ {a b : ℕ}, SublevelStep R X t_p a b → a = v₀ → b = v₀ := by
      intro a b hab ha
      rcases hab with ⟨_, hbV, _, hbt, T, hT, hma, hmb⟩
      have hv_in : v₀ ∈ [T.1, T.2.1, T.2.2] := by
        rw [mem_tri_iff, ← ha]
        exact hma
      have hStar := hStarVerts T hT hv_in
      have hb_star : b ∈ v₀ :: hexPolarLink R v₀ := by
        rcases hmb with rfl | rfl | rfl
        · exact hStar.1
        · exact hStar.2.1
        · exact hStar.2.2
      rw [List.mem_cons] at hb_star
      rcases hb_star with hb_eq | hb_lk
      · exact hb_eq
      · have hgt : t_star < (X b).2 := hMin b hb_lk
        have hb_ne : b ≠ v₀ := fun heq => by subst heq; dsimp [t_star] at hgt; linarith
        rcases h_dichot b hbV hb_ne with h1 | h2
        · exfalso; dsimp [t_m] at h1; linarith
        · exfalso; linarith

    have h_step_iso : ∀ {a b : ℕ}, SublevelStep R X t_p a b → (a = v₀ ↔ b = v₀) :=
      fun hab => ⟨h_step_iso_right hab, h_step_iso_right (step_symm t_p hab)⟩

    have h_iso : ∀ x y : ℕ,
        Relation.ReflTransGen (SublevelStep R X t_p) x y → (x = v₀ ↔ y = v₀) := by
      intro x y h
      induction h with
      | refl => exact Iff.rfl
      | tail _ hbc ih => exact ih.trans (h_step_iso hbc)

    have h_step_upgrade : ∀ {b c : ℕ}, b ≠ v₀ →
        SublevelStep R X t_p b c → SublevelStep R X t_m b c := by
      intro b c hb hbc
      have hc : c ≠ v₀ := fun heq => hb ((h_step_iso hbc).mpr heq)
      rcases hbc with ⟨hbV, hcV, hbt, hct, T, hT, hmb, hmc⟩
      have hbt_m : (X b).2 < t_m := by
        rcases h_dichot b hbV hb with h1 | h2
        · exact h1
        · exfalso; linarith
      have hct_m : (X c).2 < t_m := by
        rcases h_dichot c hcV hc with h1 | h2
        · exact h1
        · exfalso; linarith
      exact ⟨hbV, hcV, hbt_m, hct_m, T, hT, hmb, hmc⟩

    have h_non_v₀ : ∀ x y : ℕ, x ≠ v₀ →
        (Relation.ReflTransGen (SublevelStep R X t_p) x y ↔
         Relation.ReflTransGen (SublevelStep R X t_m) x y) := by
      intro x y hx
      refine ⟨?_, rtg_mono htm_le_tp⟩
      intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail hab hbc ih =>
          exact ih.tail (h_step_upgrade (fun hb => hx ((h_iso x _ hab).mpr hb)) hbc)

    have hv₀_not_m : v₀ ∉ sublevelNonRootReps R X t_m := by
      intro hmem
      have hlow := ((mem_reps_iff t_m v₀).mp hmem).1
      have hlt := ((mem_low_iff t_m v₀).mp hlow).2
      dsimp [t_m, t_star] at hlt
      linarith

    have hv₀_in_p : v₀ ∈ sublevelNonRootReps R X t_p := by
      rw [mem_reps_iff, mem_low_iff]
      refine ⟨⟨hv₀_V, by dsimp [t_p, t_star]; linarith⟩, ?_, ?_⟩
      · intro hroot
        exact hN_ne_v₀ ((h_iso v₀ (hexPolarNumIntVerts R) hroot).mp rfl)
      · intro u' _ hru'
        have heq : u' = v₀ := (h_iso v₀ u' hru').mp rfl
        omega

    have h_reps_iff : ∀ r : ℕ,
        r ∈ sublevelNonRootReps R X t_p ↔ r = v₀ ∨ r ∈ sublevelNonRootReps R X t_m := by
      intro r
      by_cases hr : r = v₀
      · rw [hr]
        exact ⟨fun _ => Or.inl rfl, fun _ => hv₀_in_p⟩
      · constructor
        · intro hp
          right
          obtain ⟨hlow_p, hnroot_p, hmin_p⟩ := (mem_reps_iff t_p r).mp hp
          rw [mem_reps_iff]
          refine ⟨(h_low_non_v₀ r hr).mp hlow_p, ?_, ?_⟩
          · intro hroot_m
            exact hnroot_p ((h_non_v₀ r (hexPolarNumIntVerts R) hr).mpr hroot_m)
          · intro u' hu'_m hEm
            exact hmin_p u'
              (by
                obtain ⟨hu'V, hu't⟩ := (mem_low_iff t_m u').mp hu'_m
                exact (mem_low_iff t_p u').mpr ⟨hu'V, lt_of_lt_of_le hu't htm_le_tp⟩)
              (rtg_mono htm_le_tp hEm)
        · rintro (rfl | hm)
          · exact False.elim (hr rfl)
          · obtain ⟨hlow_m, hnroot_m, hmin_m⟩ := (mem_reps_iff t_m r).mp hm
            rw [mem_reps_iff]
            refine ⟨(h_low_non_v₀ r hr).mpr hlow_m, ?_, ?_⟩
            · intro hroot_p
              exact hnroot_m ((h_non_v₀ r (hexPolarNumIntVerts R) hr).mp hroot_p)
            · intro u' hu'_p hEp
              have hu'_ne : u' ≠ v₀ := fun heq => hr ((h_iso r u' hEp).mpr heq)
              exact hmin_m u'
                ((h_low_non_v₀ u' hu'_ne).mp hu'_p)
                ((h_non_v₀ r u' hr).mp hEp)

    let q_m : ℕ := rawSliceNumSecond R X t_m
    let q_p : ℕ := rawSliceNumSecond R X t_p
    let τ : ℕ → ℕ := fun α =>
      if 1 ≤ α ∧ α ≤ q_p then
        let r := (sublevelNonRootReps R X t_p).getD (α - 1) 0
        if r = v₀ then q_m + 1 else sublevelCompIdx R X t_m r
      else 0
    let τ_inv : ℕ → ℕ := fun β =>
      if 1 ≤ β ∧ β ≤ q_m then
        sublevelCompIdx R X t_p ((sublevelNonRootReps R X t_m).getD (β - 1) 0)
      else if β = q_m + 1 then
        sublevelCompIdx R X t_p v₀
      else 0

    have hτ0 : τ 0 = 0 := by
      dsimp only [τ]
      rw [if_neg (by omega)]

    obtain ⟨idx₀, hidx₀, hget₀⟩ := List.mem_iff_getElem.mp hv₀_in_p
    have hidx₀_lt : idx₀ < q_p := hidx₀
    have hcomp_v₀ : sublevelCompIdx R X t_p v₀ = idx₀ + 1 := by
      rw [← hget₀]
      exact comp_getElem_reps t_p idx₀ hidx₀

    have hτ_v₀ : τ (sublevelCompIdx R X t_p v₀) = q_m + 1 := by
      rw [hcomp_v₀]
      dsimp only [τ]
      rw [if_pos ⟨by omega, by omega⟩]
      rw [show (idx₀ + 1) - 1 = idx₀ by omega,
          List.getD_eq_getElem _ 0 hidx₀, hget₀, if_pos rfl]

    have hτ_low_p : ∀ z ∈ sublevelLowVerts R X t_p, z ≠ v₀ →
        τ (sublevelCompIdx R X t_p z) = sublevelCompIdx R X t_m z := by
      intro z hz_low hz_ne
      by_cases hroot : Relation.ReflTransGen (SublevelStep R X t_p) z (hexPolarNumIntVerts R)
      · have hroot_m : Relation.ReflTransGen (SublevelStep R X t_m) z (hexPolarNumIntVerts R) :=
          (h_non_v₀ z (hexPolarNumIntVerts R) hz_ne).mp hroot
        rw [comp_eq_zero_of_root t_p z hroot, comp_eq_zero_of_root t_m z hroot_m, hτ0]
      · obtain ⟨idx_p, hidx_p, hcomp_z, hEp_zr⟩ := exists_rep_of_nonroot t_p z hz_low hroot
        let r := (sublevelNonRootReps R X t_p)[idx_p]'hidx_p
        have hr_ne : r ≠ v₀ := fun hr_eq => hz_ne ((h_iso z r hEp_zr).mpr hr_eq)
        have hEm_zr : Relation.ReflTransGen (SublevelStep R X t_m) z r :=
          (h_non_v₀ z r hz_ne).mp hEp_zr
        have hidx_p_lt : idx_p < q_p := hidx_p
        rw [hcomp_z]
        dsimp only [τ]
        rw [if_pos ⟨by omega, by omega⟩]
        rw [show (idx_p + 1) - 1 = idx_p by omega, List.getD_eq_getElem _ 0 hidx_p]
        change (if r = v₀ then q_m + 1 else sublevelCompIdx R X t_m r) = _
        rw [if_neg hr_ne]
        exact (comp_congr t_m hEm_zr).symm

    have h_fwd : ∀ α ∈ Set.Icc 1 q_p, τ α ∈ Set.Icc 1 (q_m + 1) ∧ τ_inv (τ α) = α := by
      rintro α ⟨hα1, hα2⟩
      have hα_idx : α - 1 < (sublevelNonRootReps R X t_p).length := by
        change α - 1 < q_p; omega
      let r := (sublevelNonRootReps R X t_p)[α - 1]'hα_idx
      have hcomp_r : sublevelCompIdx R X t_p r = α := by
        have h := comp_getElem_reps t_p (α - 1) hα_idx
        dsimp only [r]
        omega
      have hτ_eq : τ α = if r = v₀ then q_m + 1 else sublevelCompIdx R X t_m r := by
        dsimp only [τ]
        rw [if_pos ⟨hα1, hα2⟩, List.getD_eq_getElem _ 0 hα_idx]
      by_cases hr : r = v₀
      · rw [if_pos hr] at hτ_eq
        refine ⟨by rw [hτ_eq]; exact ⟨by omega, by omega⟩, ?_⟩
        rw [hτ_eq]
        dsimp only [τ_inv]
        rw [if_neg (by omega), if_pos rfl, ← hr, hcomp_r]
      · rw [if_neg hr] at hτ_eq
        have hr_in_p : r ∈ sublevelNonRootReps R X t_p := List.getElem_mem hα_idx
        have hr_in_m : r ∈ sublevelNonRootReps R X t_m := ((h_reps_iff r).mp hr_in_p).resolve_left hr
        obtain ⟨idx_m, hidx_m, hget_m⟩ := List.mem_iff_getElem.mp hr_in_m
        have hidx_m_lt : idx_m < q_m := hidx_m
        have hcomp_rm : sublevelCompIdx R X t_m r = idx_m + 1 := by
          rw [← hget_m]
          exact comp_getElem_reps t_m idx_m hidx_m
        refine ⟨by rw [hτ_eq, hcomp_rm]; exact ⟨by omega, by omega⟩, ?_⟩
        rw [hτ_eq, hcomp_rm]
        dsimp only [τ_inv]
        rw [if_pos ⟨by omega, by omega⟩, show (idx_m + 1) - 1 = idx_m by omega,
            List.getD_eq_getElem _ 0 hidx_m, hget_m, hcomp_r]

    have h_bwd : ∀ β ∈ Set.Icc 1 (q_m + 1), τ_inv β ∈ Set.Icc 1 q_p ∧ τ (τ_inv β) = β := by
      rintro β ⟨hβ1, hβ2⟩
      by_cases hβ_le : β ≤ q_m
      · have hβ_idx : β - 1 < (sublevelNonRootReps R X t_m).length := by
          change β - 1 < q_m; omega
        let r_m := (sublevelNonRootReps R X t_m)[β - 1]'hβ_idx
        have hrm_in_m : r_m ∈ sublevelNonRootReps R X t_m := List.getElem_mem hβ_idx
        have hrm_ne : r_m ≠ v₀ := fun heq => hv₀_not_m (heq ▸ hrm_in_m)
        have hrm_in_p : r_m ∈ sublevelNonRootReps R X t_p := (h_reps_iff r_m).mpr (Or.inr hrm_in_m)
        obtain ⟨idx_p, hidx_p, hget_p⟩ := List.mem_iff_getElem.mp hrm_in_p
        have hidx_p_lt : idx_p < q_p := hidx_p
        have hcomp_p : sublevelCompIdx R X t_p r_m = idx_p + 1 := by
          rw [← hget_p]
          exact comp_getElem_reps t_p idx_p hidx_p
        have hcomp_m : sublevelCompIdx R X t_m r_m = β := by
          have h := comp_getElem_reps t_m (β - 1) hβ_idx
          dsimp only [r_m]
          omega
        have hτinv_eq : τ_inv β = sublevelCompIdx R X t_p r_m := by
          dsimp only [τ_inv]
          rw [if_pos ⟨hβ1, hβ_le⟩, List.getD_eq_getElem _ 0 hβ_idx]
        have hrm_low_p : r_m ∈ sublevelLowVerts R X t_p := ((mem_reps_iff t_p r_m).mp hrm_in_p).1
        refine ⟨by rw [hτinv_eq, hcomp_p]; exact ⟨by omega, by omega⟩, ?_⟩
        rw [hτinv_eq, hτ_low_p r_m hrm_low_p hrm_ne, hcomp_m]
      · have hβ_eq : β = q_m + 1 := by omega
        subst hβ_eq
        have hτinv_eq : τ_inv (q_m + 1) = sublevelCompIdx R X t_p v₀ := by
          dsimp only [τ_inv]
          rw [if_neg (by omega), if_pos rfl]
        refine ⟨by rw [hτinv_eq, hcomp_v₀]; exact ⟨by omega, by omega⟩, ?_⟩
        rw [hτinv_eq, hτ_v₀]

    obtain ⟨hq_eq, hτ_bij⟩ := bij_of_mutual_inv q_p (q_m + 1) τ τ_inv
      (fun α hα => (h_fwd α hα).1)
      (fun β hβ => (h_bwd β hβ).1)
      (fun α hα => (h_fwd α hα).2)
      (fun β hβ => (h_bwd β hβ).2)

    refine ⟨hq_eq, τ, hτ0, hτ_bij, hτ_v₀, ?_⟩
    intro w hwV hw_ne hw_tm
    have hw_low_p : w ∈ sublevelLowVerts R X t_p :=
      (mem_low_iff t_p w).mpr ⟨hwV, lt_of_lt_of_le hw_tm htm_le_tp⟩
    exact hτ_low_p w hw_low_p hw_ne

  · 
    intro hMax
    let f_star : ℕ × ℕ × ℕ → Option (ℕ × ℕ) := fun t =>
      if t.1 == v₀ then some (t.2.1, t.2.2)
      else if t.2.1 == v₀ then some (t.2.2, t.1)
      else if t.2.2 == v₀ then some (t.1, t.2.1)
      else none
    let pairs : List (ℕ × ℕ) := (hexPolarTriangles R).filterMap f_star

    have h_pair : ∀ p ∈ pairs,
        p.1 < hexPolarNumVerts R ∧ p.2 < hexPolarNumVerts R ∧
        ∃ T ∈ hexPolarTriangles R,
          (v₀ = T.1 ∨ v₀ = T.2.1 ∨ v₀ = T.2.2) ∧
          (p.1 = T.1 ∨ p.1 = T.2.1 ∨ p.1 = T.2.2) ∧
          (p.2 = T.1 ∨ p.2 = T.2.1 ∨ p.2 = T.2.2) := by
      intro p hp
      dsimp only [pairs] at hp
      rw [List.mem_filterMap] at hp
      rcases hp with ⟨T, hT, hfT⟩
      have hTb := hTriBounds T hT
      dsimp only [f_star] at hfT
      by_cases h1 : (T.1 == v₀) = true
      · rw [if_pos h1] at hfT
        injection hfT with heq
        have hv : T.1 = v₀ := by simpa using h1
        rw [← heq]
        exact ⟨hTb.2.1, hTb.2.2, T, hT, Or.inl hv.symm, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
      · rw [if_neg h1] at hfT
        by_cases h2 : (T.2.1 == v₀) = true
        · rw [if_pos h2] at hfT
          injection hfT with heq
          have hv : T.2.1 = v₀ := by simpa using h2
          rw [← heq]
          exact ⟨hTb.2.2, hTb.1, T, hT, Or.inr (Or.inl hv.symm), Or.inr (Or.inr rfl), Or.inl rfl⟩
        · rw [if_neg h2] at hfT
          by_cases h3 : (T.2.2 == v₀) = true
          · rw [if_pos h3] at hfT
            injection hfT with heq
            have hv : T.2.2 = v₀ := by simpa using h3
            rw [← heq]
            exact ⟨hTb.1, hTb.2.1, T, hT, Or.inr (Or.inr hv.symm), Or.inl rfl, Or.inr (Or.inl rfl)⟩
          · rw [if_neg h3] at hfT
            cases hfT

    have h_lk_walk : ∃ p₀ ps, pairs = p₀ :: ps ∧
        hexPolarLink R v₀ = hexPolarLinkWalk pairs pairs.length p₀.1 := by
      cases hpairs : pairs with
      | nil =>
          have h0 : hexPolarLink R v₀ = [] := by
            dsimp only [pairs, f_star] at hpairs
            unfold hexPolarLink
            dsimp only
            rw [hpairs]
          rw [h0] at hLinkLen
          cases hLinkLen
      | cons p₀ ps =>
          refine ⟨p₀, ps, rfl, ?_⟩
          have hpairs' : (hexPolarTriangles R).filterMap f_star = p₀ :: ps := hpairs
          dsimp only [f_star] at hpairs'
          unfold hexPolarLink
          dsimp only
          rw [hpairs']

    obtain ⟨p₀, ps, hpairs, h_lk_eq⟩ := h_lk_walk
    let u₀ : ℕ := (hexPolarLink R v₀).getD 0 0
    have hpairs_len : pairs.length = ps.length + 1 := by rw [hpairs]; rfl
    have hu₀_eq : u₀ = p₀.1 := by
      dsimp only [u₀]
      rw [h_lk_eq, hpairs_len]
      rfl
    have hu₀_mem_lk : u₀ ∈ hexPolarLink R v₀ := by
      rw [hu₀_eq, h_lk_eq, hpairs_len]
      simp only [hexPolarLinkWalk, List.mem_cons, true_or]
    have hp₀_in : p₀ ∈ pairs := by
      rw [hpairs]
      simp only [List.mem_cons, true_or]
    obtain ⟨hp₀_V, _, T₀, hT₀, hv₀_T₀, hp₀_T₀, _⟩ := h_pair p₀ hp₀_in
    have hu₀_V : u₀ < hexPolarNumVerts R := by rwa [hu₀_eq]
    have hu₀_star : (X u₀).2 < t_star := hMax u₀ hu₀_mem_lk
    have hu₀_ne : u₀ ≠ v₀ := fun heq => by rw [heq] at hu₀_star; dsimp [t_star] at hu₀_star; linarith
    have hu₀_tm : (X u₀).2 < t_m := by
      rcases h_dichot u₀ hu₀_V hu₀_ne with h1 | h2
      · exact h1
      · exfalso; dsimp [t_p] at h2; linarith
    have hu₀_low_m : u₀ ∈ sublevelLowVerts R X t_m := (mem_low_iff t_m u₀).mpr ⟨hu₀_V, hu₀_tm⟩
    have hstep_v₀_u₀ : SublevelStep R X t_p v₀ u₀ := by
      refine ⟨hv₀_V, hu₀_V, by dsimp [t_p, t_star]; linarith, lt_of_lt_of_le hu₀_tm htm_le_tp,
        T₀, hT₀, hv₀_T₀, ?_⟩
      rwa [hu₀_eq]

    have h_walk_conn : ∀ (k : ℕ) (cur : ℕ),
        cur < hexPolarNumVerts R →
        (∀ z ∈ hexPolarLinkWalk pairs k cur, (X z).2 < t_star) →
        ∀ u ∈ hexPolarLinkWalk pairs k cur,
          Relation.ReflTransGen (SublevelStep R X t_m) cur u := by
      intro k
      induction k with
      | zero =>
          intro cur _ _ u hu
          cases hu
      | succ k ih =>
          intro cur hcur_V h_lt u hu
          let nxt : ℕ := ((pairs.find? (fun p => p.1 == cur)).map Prod.snd).getD cur
          change ∀ z ∈ cur :: hexPolarLinkWalk pairs k nxt, (X z).2 < t_star at h_lt
          change u ∈ cur :: hexPolarLinkWalk pairs k nxt at hu
          rw [List.mem_cons] at hu
          rcases hu with rfl | hu_tl
          · exact Relation.ReflTransGen.refl
          · have hcur_star : (X cur).2 < t_star := h_lt cur (List.mem_cons.mpr (Or.inl rfl))
            have hcur_ne : cur ≠ v₀ := fun heq => by rw [heq] at hcur_star; dsimp [t_star] at hcur_star; linarith
            have hcur_tm : (X cur).2 < t_m := by
              rcases h_dichot cur hcur_V hcur_ne with h1 | h2
              · exact h1
              · exfalso; dsimp [t_p] at h2; linarith
            have h_lt_tl : ∀ z ∈ hexPolarLinkWalk pairs k nxt, (X z).2 < t_star :=
              fun z hz => h_lt z (List.mem_cons.mpr (Or.inr hz))
            have hnxt_mem : nxt ∈ hexPolarLinkWalk pairs k nxt := by
              cases k with
              | zero => cases hu_tl
              | succ k' => simp only [hexPolarLinkWalk, List.mem_cons, true_or]
            have hnxt_star : (X nxt).2 < t_star := h_lt_tl nxt hnxt_mem
            have hnxt_ne : nxt ≠ v₀ := fun heq => by rw [heq] at hnxt_star; dsimp [t_star] at hnxt_star; linarith
            cases hf : pairs.find? (fun p => p.1 == cur) with
            | none =>
                have hnxt_eq : nxt = cur := by dsimp only [nxt]; rw [hf]; rfl
                rw [hnxt_eq] at h_lt_tl hu_tl
                exact ih cur hcur_V h_lt_tl u hu_tl
            | some p =>
                have hnxt_eq : nxt = p.2 := by dsimp only [nxt]; rw [hf]; rfl
                have hp_in : p ∈ pairs := List.mem_of_find?_eq_some hf
                have hp1_beq := List.find?_some hf
                have hp1_eq : p.1 = cur := by simpa using hp1_beq
                obtain ⟨_, hp2_V, T, hT, _, hp1_T, hp2_T⟩ := h_pair p hp_in
                have hnxt_V : nxt < hexPolarNumVerts R := by rwa [hnxt_eq]
                have hnxt_tm : (X nxt).2 < t_m := by
                  rcases h_dichot nxt hnxt_V hnxt_ne with h1 | h2
                  · exact h1
                  · exfalso; dsimp [t_p] at h2; linarith
                have hstep : SublevelStep R X t_m cur nxt := by
                  refine ⟨hcur_V, hnxt_V, hcur_tm, hnxt_tm, T, hT, ?_, ?_⟩
                  · rwa [← hp1_eq]
                  · rwa [hnxt_eq]
                exact Relation.ReflTransGen.head hstep (ih nxt hnxt_V h_lt_tl u hu_tl)

    have h_lk_conn : ∀ u ∈ hexPolarLink R v₀,
        Relation.ReflTransGen (SublevelStep R X t_m) u u₀ := by
      intro u hu
      have h_u₀_u : Relation.ReflTransGen (SublevelStep R X t_m) u₀ u := by
        rw [hu₀_eq]
        apply h_walk_conn pairs.length p₀.1 hp₀_V
        · intro z hz
          rw [← h_lk_eq] at hz
          exact hMax z hz
        · rwa [← h_lk_eq]
      exact rtg_symm t_m h_u₀_u

    let π : ℕ → ℕ := fun x => if x = v₀ then u₀ else x
    have hπ_N : π (hexPolarNumIntVerts R) = hexPolarNumIntVerts R := by
      dsimp only [π]
      rw [if_neg hN_ne_v₀]

    have h_low_pi : ∀ x : ℕ,
        x ∈ sublevelLowVerts R X t_p ↔ π x ∈ sublevelLowVerts R X t_m := by
      intro x
      by_cases hx : x = v₀
      · rw [hx]
        have hv₀_low_p : v₀ ∈ sublevelLowVerts R X t_p :=
          (mem_low_iff t_p v₀).mpr ⟨hv₀_V, by dsimp [t_p, t_star]; linarith⟩
        have hπ_v₀ : π v₀ = u₀ := by dsimp only [π]; rw [if_pos rfl]
        rw [hπ_v₀]
        exact ⟨fun _ => hu₀_low_m, fun _ => hv₀_low_p⟩
      · have hπ_x : π x = x := by dsimp only [π]; rw [if_neg hx]
        rw [hπ_x]
        exact h_low_non_v₀ x hx

    have h_low_m_sub : ∀ z ∈ sublevelLowVerts R X t_m,
        z ∈ sublevelLowVerts R X t_p ∧ π z = z := by
      intro z hz
      obtain ⟨hzV, hzt⟩ := (mem_low_iff t_m z).mp hz
      have hz_ne : z ≠ v₀ := fun heq => by rw [heq] at hzt; dsimp [t_m, t_star] at hzt; linarith
      refine ⟨(mem_low_iff t_p z).mpr ⟨hzV, lt_of_lt_of_le hzt htm_le_tp⟩, ?_⟩
      dsimp only [π]
      rw [if_neg hz_ne]

    have h_ep_pi : ∀ w : ℕ,
        Relation.ReflTransGen (SublevelStep R X t_p) w (π w) ∧
        Relation.ReflTransGen (SublevelStep R X t_p) (π w) w := by
      intro w
      by_cases hw : w = v₀
      · rw [hw]
        have hπ_v₀ : π v₀ = u₀ := by dsimp only [π]; rw [if_pos rfl]
        rw [hπ_v₀]
        exact ⟨Relation.ReflTransGen.single hstep_v₀_u₀,
          Relation.ReflTransGen.single (step_symm t_p hstep_v₀_u₀)⟩
      · have hπ_w : π w = w := by dsimp only [π]; rw [if_neg hw]
        rw [hπ_w]
        exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

    have h_step_pi : ∀ {a b : ℕ}, SublevelStep R X t_p a b →
        Relation.ReflTransGen (SublevelStep R X t_m) (π a) (π b) := by
      intro a b hab
      rcases hab with ⟨haV, hbV, hat, hbt, T, hT, hma, hmb⟩
      by_cases ha : a = v₀
      · by_cases hb : b = v₀
        · have h1 : π a = u₀ := by dsimp only [π]; rw [if_pos ha]
          have h2 : π b = u₀ := by dsimp only [π]; rw [if_pos hb]
          rw [h1, h2]
        · have hv_in : v₀ ∈ [T.1, T.2.1, T.2.2] := by rw [mem_tri_iff, ← ha]; exact hma
          have hStar := hStarVerts T hT hv_in
          have hb_star : b ∈ v₀ :: hexPolarLink R v₀ := by
            rcases hmb with rfl | rfl | rfl
            · exact hStar.1
            · exact hStar.2.1
            · exact hStar.2.2
          have hb_lk : b ∈ hexPolarLink R v₀ := (List.mem_cons.mp hb_star).resolve_left hb
          have h1 : π a = u₀ := by dsimp only [π]; rw [if_pos ha]
          have h2 : π b = b := by dsimp only [π]; rw [if_neg hb]
          rw [h1, h2]
          exact rtg_symm t_m (h_lk_conn b hb_lk)
      · by_cases hb : b = v₀
        · have hv_in : v₀ ∈ [T.1, T.2.1, T.2.2] := by rw [mem_tri_iff, ← hb]; exact hmb
          have hStar := hStarVerts T hT hv_in
          have ha_star : a ∈ v₀ :: hexPolarLink R v₀ := by
            rcases hma with rfl | rfl | rfl
            · exact hStar.1
            · exact hStar.2.1
            · exact hStar.2.2
          have ha_lk : a ∈ hexPolarLink R v₀ := (List.mem_cons.mp ha_star).resolve_left ha
          have h1 : π a = a := by dsimp only [π]; rw [if_neg ha]
          have h2 : π b = u₀ := by dsimp only [π]; rw [if_pos hb]
          rw [h1, h2]
          exact h_lk_conn a ha_lk
        · have h1 : π a = a := by dsimp only [π]; rw [if_neg ha]
          have h2 : π b = b := by dsimp only [π]; rw [if_neg hb]
          rw [h1, h2]
          have hat_m : (X a).2 < t_m := by
            rcases h_dichot a haV ha with hlt | hgt
            · exact hlt
            · exfalso; linarith
          have hbt_m : (X b).2 < t_m := by
            rcases h_dichot b hbV hb with hlt | hgt
            · exact hlt
            · exfalso; linarith
          exact Relation.ReflTransGen.single ⟨haV, hbV, hat_m, hbt_m, T, hT, hma, hmb⟩

    have h_pi_iff : ∀ x y : ℕ,
        Relation.ReflTransGen (SublevelStep R X t_p) x y ↔
          Relation.ReflTransGen (SublevelStep R X t_m) (π x) (π y) := by
      intro x y
      constructor
      · intro h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hbc ih => exact ih.trans (h_step_pi hbc)
      · intro hm
        exact (h_ep_pi x).1.trans ((rtg_mono htm_le_tp hm).trans (h_ep_pi y).2)

    let q_m : ℕ := rawSliceNumSecond R X t_m
    let q_p : ℕ := rawSliceNumSecond R X t_p
    let τ : ℕ → ℕ := fun α =>
      if 1 ≤ α ∧ α ≤ q_p then
        sublevelCompIdx R X t_m (π ((sublevelNonRootReps R X t_p).getD (α - 1) 0))
      else 0
    let τ_fwd : ℕ → ℕ := fun β =>
      if 1 ≤ β ∧ β ≤ q_m then
        sublevelCompIdx R X t_p ((sublevelNonRootReps R X t_m).getD (β - 1) 0)
      else 0

    have hτ0 : τ 0 = 0 := by
      dsimp only [τ]
      rw [if_neg (by omega)]

    have hτ_eval : ∀ z ∈ sublevelLowVerts R X t_p,
        τ (sublevelCompIdx R X t_p z) = sublevelCompIdx R X t_m (π z) := by
      intro z hz_low
      by_cases hroot : Relation.ReflTransGen (SublevelStep R X t_p) z (hexPolarNumIntVerts R)
      · have hroot_m : Relation.ReflTransGen (SublevelStep R X t_m) (π z) (hexPolarNumIntVerts R) := by
          have h := (h_pi_iff z (hexPolarNumIntVerts R)).mp hroot
          rwa [hπ_N] at h
        rw [comp_eq_zero_of_root t_p z hroot, comp_eq_zero_of_root t_m (π z) hroot_m, hτ0]
      · obtain ⟨idx_p, hidx_p, hcomp_z, hEp_zr⟩ := exists_rep_of_nonroot t_p z hz_low hroot
        have hidx_p_lt : idx_p < q_p := hidx_p
        rw [hcomp_z]
        dsimp only [τ]
        rw [if_pos ⟨by omega, by omega⟩, show (idx_p + 1) - 1 = idx_p by omega,
            List.getD_eq_getElem _ 0 hidx_p]
        have hEm : Relation.ReflTransGen (SublevelStep R X t_m) (π z)
            (π ((sublevelNonRootReps R X t_p)[idx_p]'hidx_p)) :=
          (h_pi_iff z _).mp hEp_zr
        exact (comp_congr t_m hEm).symm

    have h_fwd_max : ∀ α ∈ Set.Icc 1 q_p, τ α ∈ Set.Icc 1 q_m ∧ τ_fwd (τ α) = α := by
      rintro α ⟨hα1, hα2⟩
      have hα_idx : α - 1 < (sublevelNonRootReps R X t_p).length := by
        change α - 1 < q_p; omega
      let r_p := (sublevelNonRootReps R X t_p)[α - 1]'hα_idx
      have hrp_in : r_p ∈ sublevelNonRootReps R X t_p := List.getElem_mem hα_idx
      obtain ⟨hrp_low, hrp_nroot, _⟩ := (mem_reps_iff t_p r_p).mp hrp_in
      have hcomp_rp : sublevelCompIdx R X t_p r_p = α := by
        have h := comp_getElem_reps t_p (α - 1) hα_idx
        dsimp only [r_p]
        omega
      have hπ_low : π r_p ∈ sublevelLowVerts R X t_m := (h_low_pi r_p).mp hrp_low
      have hπ_nroot : ¬ Relation.ReflTransGen (SublevelStep R X t_m) (π r_p) (hexPolarNumIntVerts R) := by
        intro hm
        apply hrp_nroot
        apply (h_pi_iff r_p (hexPolarNumIntVerts R)).mpr
        rwa [hπ_N]
      obtain ⟨idx_m, hidx_m, hcomp_π, hEm_π⟩ := exists_rep_of_nonroot t_m (π r_p) hπ_low hπ_nroot
      have hidx_m_lt : idx_m < q_m := hidx_m
      have hτ_eq : τ α = idx_m + 1 := by
        dsimp only [τ]
        rw [if_pos ⟨hα1, hα2⟩, List.getD_eq_getElem _ 0 hα_idx]
        exact hcomp_π
      let r_m := (sublevelNonRootReps R X t_m)[idx_m]'hidx_m
      have hrm_low : r_m ∈ sublevelLowVerts R X t_m :=
        ((mem_reps_iff t_m r_m).mp (List.getElem_mem hidx_m)).1
      have hπ_rm : π r_m = r_m := (h_low_m_sub r_m hrm_low).2
      have hEp_rp_rm : Relation.ReflTransGen (SublevelStep R X t_p) r_p r_m := by
        apply (h_pi_iff r_p r_m).mpr
        rwa [hπ_rm]
      refine ⟨by rw [hτ_eq]; exact ⟨by omega, by omega⟩, ?_⟩
      rw [hτ_eq]
      dsimp only [τ_fwd]
      rw [if_pos ⟨by omega, by omega⟩, show (idx_m + 1) - 1 = idx_m by omega,
          List.getD_eq_getElem _ 0 hidx_m]
      change sublevelCompIdx R X t_p r_m = α
      rw [← comp_congr t_p hEp_rp_rm, hcomp_rp]

    have h_bwd_max : ∀ β ∈ Set.Icc 1 q_m, τ_fwd β ∈ Set.Icc 1 q_p ∧ τ (τ_fwd β) = β := by
      rintro β ⟨hβ1, hβ2⟩
      have hβ_idx : β - 1 < (sublevelNonRootReps R X t_m).length := by
        change β - 1 < q_m; omega
      let r_m := (sublevelNonRootReps R X t_m)[β - 1]'hβ_idx
      have hrm_in : r_m ∈ sublevelNonRootReps R X t_m := List.getElem_mem hβ_idx
      obtain ⟨hrm_low, hrm_nroot, _⟩ := (mem_reps_iff t_m r_m).mp hrm_in
      obtain ⟨hrm_low_p, hπ_rm⟩ := h_low_m_sub r_m hrm_low
      have hrm_nroot_p : ¬ Relation.ReflTransGen (SublevelStep R X t_p) r_m (hexPolarNumIntVerts R) := by
        intro hp
        apply hrm_nroot
        have h := (h_pi_iff r_m (hexPolarNumIntVerts R)).mp hp
        rwa [hπ_rm, hπ_N] at h
      obtain ⟨idx_p, hidx_p, hcomp_rm_p, _⟩ := exists_rep_of_nonroot t_p r_m hrm_low_p hrm_nroot_p
      have hidx_p_lt : idx_p < q_p := hidx_p
      have hcomp_rm_m : sublevelCompIdx R X t_m r_m = β := by
        have h := comp_getElem_reps t_m (β - 1) hβ_idx
        dsimp only [r_m]
        omega
      have hτfwd_eq : τ_fwd β = sublevelCompIdx R X t_p r_m := by
        dsimp only [τ_fwd]
        rw [if_pos ⟨hβ1, hβ2⟩, List.getD_eq_getElem _ 0 hβ_idx]
      refine ⟨by rw [hτfwd_eq, hcomp_rm_p]; exact ⟨by omega, by omega⟩, ?_⟩
      rw [hτfwd_eq, hτ_eval r_m hrm_low_p, hπ_rm, hcomp_rm_m]

    obtain ⟨hq_eq, hτ_bij⟩ := bij_of_mutual_inv q_p q_m τ τ_fwd
      (fun α hα => (h_fwd_max α hα).1)
      (fun β hβ => (h_bwd_max β hβ).1)
      (fun α hα => (h_fwd_max α hα).2)
      (fun β hβ => (h_bwd_max β hβ).2)

    refine ⟨hq_eq, comp_le t_m u₀, fun u hu => comp_congr t_m (h_lk_conn u hu), τ, hτ0, hτ_bij, ?_⟩
    intro w hwV hw_ne hw_tm
    have hw_low_m : w ∈ sublevelLowVerts R X t_m := (mem_low_iff t_m w).mpr ⟨hwV, hw_tm⟩
    obtain ⟨hw_low_p, hπ_w⟩ := h_low_m_sub w hw_low_m
    rw [hτ_eval w hw_low_p, hπ_w]


theorem critical_slice_embedded_and_star_xy_inj (R : ℕ) (X : ℕ → R3 × ℝ)
    (hR : 2 ≤ R)
    (hBdy : ∀ w, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → (X w).2 = 0)
    (hInj4 : ∀ t₁ ∈ hexPolarTriangles R, ∀ w₁ : ℝ × ℝ × ℝ, IsBarycentric3 w₁ →
      ∀ t₂ ∈ hexPolarTriangles R, ∀ w₂ : ℝ × ℝ × ℝ, IsBarycentric3 w₂ →
        plEvalTri X t₁ w₁ = plEvalTri X t₂ w₂ →
        ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u)
    (v₀ : ℕ) (hv₀ : v₀ < hexPolarNumIntVerts R)
    (hLink : (hexPolarLink R v₀).length = 6 ∧ (hexPolarLink R v₀).Nodup)
    (hStarInj : ∀ t₁ ∈ hexPolarTriangles R, v₀ ∈ [t₁.1, t₁.2.1, t₁.2.2] →
      ∀ w₁ : ℝ × ℝ × ℝ, IsBarycentric3 w₁ →
      ∀ t₂ ∈ hexPolarTriangles R, v₀ ∈ [t₂.1, t₂.2.1, t₂.2.2] →
      ∀ w₂ : ℝ × ℝ × ℝ, IsBarycentric3 w₂ →
        projXY (plEvalTri X t₁ w₁).1 = projXY (plEvalTri X t₂ w₂).1 →
        ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u)
    (hNonStarAvoid : ∀ t ∈ hexPolarTriangles R, v₀ ∉ [t.1, t.2.1, t.2.2] →
      ∀ w : ℝ × ℝ × ℝ, IsBarycentric3 w →
        (plEvalTri X t w).2 = (X v₀).2 →
        projXY (plEvalTri X t w).1 ≠ projXY (X v₀).1)
    (δ_win : ℝ) (hδ_pos : 0 < δ_win) (hδ_lt : δ_win < (X v₀).2)
    (h_sep : ∀ u < hexPolarNumIntVerts R, u ≠ v₀ → δ_win < |(X u).2 - (X v₀).2|) :
    (∀ t_ref : ℝ,
      rawSliceEdgeCycles R X ((X v₀).2) = rawSliceEdgeCycles R X t_ref →
      IsEmbeddedPolygonalLink (rawSlicePolys R X t_ref) →
      (∀ p ∈ activeTransitionPairs R X ((X v₀).2),
        ∃ T ∈ hexPolarTriangles R,
          v₀ ∉ [T.1, T.2.1, T.2.2] ∧
          p.1 ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ∧
          (p.2.2, p.2.1) ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ∧
          (X p.1.1).2 > (X v₀).2 ∧ (X v₀).2 > (X p.1.2).2 ∧
          (X p.2.1).2 > (X v₀).2 ∧ (X v₀).2 > (X p.2.2).2) →
      (∀ cyc ∈ rawSliceEdgeCycles R X ((X v₀).2), ∀ k < cyc.length,
        (cyc.getD k (0, 0), cyc.getD ((k + 1) % cyc.length) (0, 0)) ∈
          activeTransitionPairs R X ((X v₀).2)) →
      IsEmbeddedPolygonalLink (rawSlicePolys R X ((X v₀).2)) ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ P ∈ rawSlicePolys R X ((X v₀).2), ∀ x ∈ plPolyImage P,
          4 * r₀ ≤ dist (projXY x) (projXY (X v₀).1)) ∧
    (∀ r_target : ℝ, 0 < r_target →
      ∃ η_star : ℝ, 0 < η_star ∧
        ∀ η ∈ Set.Ioo (0 : ℝ) (min δ_win η_star), ∀ u ∈ hexPolarLink R v₀,
          dist (projXY (plLevelPt X ((X v₀).2 + η) (u, v₀))) (projXY (X v₀).1) < r_target ∧
          dist (projXY (plLevelPt X ((X v₀).2 - η) (v₀, u))) (projXY (X v₀).1) < r_target) ∧
    (∀ η ∈ Set.Ioo (0 : ℝ) δ_win, ∀ k₀ < 6,
      ((∀ u ∈ hexPolarLink R v₀, (X v₀).2 < (X u).2) →
        let C_star := ((List.range 6).map (fun m =>
          ((hexPolarLink R v₀).getD ((k₀ + 6 - m) % 6) 0, v₀))).map
            (plLevelPt X ((X v₀).2 + η))
        C_star.length = 6 ∧
        ∀ s₁ ∈ Set.Ico (0 : ℝ) (C_star.length : ℝ),
          ∀ s₂ ∈ Set.Ico (0 : ℝ) (C_star.length : ℝ),
            projXY (plCurve C_star s₁) = projXY (plCurve C_star s₂) → s₁ = s₂) ∧
      ((∀ u ∈ hexPolarLink R v₀, (X u).2 < (X v₀).2) →
        let C_star := ((List.range 6).map (fun m =>
          (v₀, (hexPolarLink R v₀).getD ((k₀ + m) % 6) 0))).map
            (plLevelPt X ((X v₀).2 - η))
        C_star.length = 6 ∧
        ∀ s₁ ∈ Set.Ico (0 : ℝ) (C_star.length : ℝ),
          ∀ s₂ ∈ Set.Ico (0 : ℝ) (C_star.length : ℝ),
            projXY (plCurve C_star s₁) = projXY (plCurve C_star s₂) → s₁ = s₂)) :=
by
  
  
  
  let triEdges : ℕ × ℕ × ℕ → List (ℕ × ℕ) := fun T => [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]
  let inRing : ℕ → ℕ → Prop := fun m u => hexPolarRingStart m ≤ u ∧ u < hexPolarRingStart (m + 1)
  let ringV : ℕ → ℕ → ℕ := fun m x => hexPolarRingStart m + x % (6 * m)

  have hRingStep : ∀ m : ℕ, 1 ≤ m → hexPolarRingStart (m + 1) = hexPolarRingStart m + 6 * m := by
    intro m hm
    cases m with
    | zero => omega
    | succ d =>
        unfold hexPolarRingStart
        rw [ite_eq_right_iff.mpr (fun h => by omega), ite_eq_right_iff.mpr (fun h => by omega)]
        simp only [Nat.add_sub_cancel]
        ring

  have hRingMono : ∀ a b : ℕ, a ≤ b → hexPolarRingStart a ≤ hexPolarRingStart b := by
    intro a b hab
    induction b with
    | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; exact le_rfl
    | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have h1 := ih (by omega)
          by_cases hb0 : b = 0
          · subst hb0
            have h01 : hexPolarRingStart 0 ≤ hexPolarRingStart 1 := by decide
            exact le_trans h1 h01
          · rw [hRingStep b (by omega)]
            omega

  have hRingR : hexPolarRingStart R = hexPolarNumIntVerts R := by
    unfold hexPolarRingStart hexPolarNumIntVerts
    rw [if_neg (by omega)]
    ring

  have hRingR1 : hexPolarRingStart (R + 1) = hexPolarNumVerts R := by
    unfold hexPolarRingStart hexPolarNumVerts
    rw [if_neg (by omega)]
    simp only [Nat.add_sub_cancel]

  have hInRingUniq : ∀ m₁ m₂ u : ℕ, inRing m₁ u → inRing m₂ u → m₁ = m₂ := by
    intro m₁ m₂ u h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := hRingMono (m₁ + 1) m₂ (by omega)
      dsimp only [inRing] at h1 h2
      omega
    · have hle := hRingMono (m₂ + 1) m₁ (by omega)
      dsimp only [inRing] at h1 h2
      omega

  have hRingV_in : ∀ m x : ℕ, 1 ≤ m → inRing m (ringV m x) := by
    intro m x hm
    dsimp only [inRing, ringV]
    rw [hRingStep m hm]
    have hmod : x % (6 * m) < 6 * m := Nat.mod_lt _ (by omega)
    omega

  have hRingV_add_ne : ∀ m x d : ℕ, 1 ≤ m → 0 < d → d < 6 * m → ringV m (x + d) ≠ ringV m x := by
    intro m x d hm hd1 hd2 heq
    dsimp only [ringV] at heq
    have hmod_eq : (x + d) % (6 * m) = x % (6 * m) := by omega
    set n := 6 * m
    have hdiv1 := Nat.div_add_mod (x + d) n
    have hdiv2 := Nat.div_add_mod x n
    rw [hmod_eq] at hdiv1
    have hq_eq : n * ((x + d) / n) = n * (x / n) + d := by omega
    by_cases hle : (x + d) / n ≤ x / n
    · have hmul := Nat.mul_le_mul_left n hle
      omega
    · have hle' : x / n + 1 ≤ (x + d) / n := by omega
      have hmul := Nat.mul_le_mul_left n hle'
      have hdist : n * (x / n + 1) = n * (x / n) + n := by ring
      omega

  have hRingV_wrap : ∀ m s : ℕ, 1 ≤ m → ringV m (m * s + m) = ringV m (m * ((s + 1) % 6)) := by
    intro m s hm
    dsimp only [ringV]
    congr 1
    have h1 : m * s + m = m * (s + 1) := by ring
    have h2 : 6 * m = m * 6 := by ring
    rw [h1, h2, Nat.mul_mod_mul_left]
    have hlt : m * ((s + 1) % 6) < m * 6 :=
      Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by decide)) (by omega)
    exact (Nat.mod_eq_of_lt hlt).symm

  have hFan_mem : ∀ s < 6, (0, 1 + s, 1 + (s + 1) % 6) ∈ hexPolarTriangles R := by
    intro s hs
    unfold hexPolarTriangles
    rw [if_neg (by omega)]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)

  have hUp_mem : ∀ j s k : ℕ, 2 ≤ j → j ≤ R → s < 6 → k < j →
      (ringV (j - 1) ((j - 1) * s + k), ringV j (j * s + k), ringV j (j * s + (k + 1))) ∈
        hexPolarTriangles R := by
    intro j s k hj2 hjR hs hk
    unfold hexPolarTriangles
    rw [if_neg (by omega)]
    apply List.mem_append_right
    rw [List.mem_flatMap]
    refine ⟨j, List.mem_map.mpr ⟨j - 2, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨s, List.mem_range.mpr hs, ?_⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

  have hDn_mem : ∀ j s k : ℕ, 2 ≤ j → j ≤ R → s < 6 → k < j - 1 →
      (ringV (j - 1) ((j - 1) * s + k), ringV j (j * s + (k + 1)), ringV (j - 1) ((j - 1) * s + (k + 1))) ∈
        hexPolarTriangles R := by
    intro j s k hj2 hjR hs hk
    unfold hexPolarTriangles
    rw [if_neg (by omega)]
    apply List.mem_append_right
    rw [List.mem_flatMap]
    refine ⟨j, List.mem_map.mpr ⟨j - 2, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨s, List.mem_range.mpr hs, ?_⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

  have hTriCases : ∀ T ∈ hexPolarTriangles R,
      (∃ s < 6, T = (0, 1 + s, 1 + (s + 1) % 6)) ∨
      (∃ j s k, 2 ≤ j ∧ j ≤ R ∧ s < 6 ∧ k < j ∧
        T = (ringV (j - 1) ((j - 1) * s + k), ringV j (j * s + k), ringV j (j * s + (k + 1)))) ∨
      (∃ j s k, 2 ≤ j ∧ j ≤ R ∧ s < 6 ∧ k < j - 1 ∧
        T = (ringV (j - 1) ((j - 1) * s + k), ringV j (j * s + (k + 1)), ringV (j - 1) ((j - 1) * s + (k + 1)))) := by
    intro T hT
    unfold hexPolarTriangles at hT
    rw [if_neg (by omega)] at hT
    dsimp only at hT
    rw [List.mem_append] at hT
    rcases hT with hFan | hStrips
    · rw [List.mem_map] at hFan
      rcases hFan with ⟨s, hs, rfl⟩
      exact Or.inl ⟨s, List.mem_range.mp hs, rfl⟩
    · rw [List.mem_flatMap] at hStrips
      rcases hStrips with ⟨j, hj, hTj⟩
      rw [List.mem_map] at hj
      rcases hj with ⟨d, hd, rfl⟩
      rw [List.mem_range] at hd
      rw [List.mem_flatMap] at hTj
      rcases hTj with ⟨s, hs, hTs⟩
      rw [List.mem_range] at hs
      rw [List.mem_append] at hTs
      rcases hTs with hUp | hDn
      · rw [List.mem_map] at hUp
        rcases hUp with ⟨k, hk, rfl⟩
        exact Or.inr (Or.inl ⟨d + 2, s, k, by omega, by omega, hs, List.mem_range.mp hk, rfl⟩)
      · rw [List.mem_map] at hDn
        rcases hDn with ⟨k, hk, rfl⟩
        exact Or.inr (Or.inr ⟨d + 2, s, k, by omega, by omega, hs, List.mem_range.mp hk, rfl⟩)

  have hTriShape : ∀ T ∈ hexPolarTriangles R,
      T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧ T.2.2 < hexPolarNumVerts R ∧
      List.Nodup [T.1, T.2.1, T.2.2] ∧
      ((∃ j, 1 ≤ j ∧ inRing (j - 1) T.1 ∧ ∃ x, T.2.1 = ringV j x ∧ T.2.2 = ringV j (x + 1)) ∨
       (∃ j, 2 ≤ j ∧ inRing j T.2.1 ∧ ∃ x, T.1 = ringV (j - 1) x ∧ T.2.2 = ringV (j - 1) (x + 1))) := by
    intro T hT
    rcases hTriCases T hT with ⟨s, hs, rfl⟩ | ⟨j, s, k, hj2, hjR, hs, hk, rfl⟩ |
        ⟨j, s, k, hj2, hjR, hs, hk, rfl⟩
    · have h2le : hexPolarRingStart 2 ≤ hexPolarNumVerts R := by
        rw [← hRingR1]; exact hRingMono 2 (R + 1) (by omega)
      have hRS2 : hexPolarRingStart 2 = 7 := by decide
      have hRS1 : hexPolarRingStart 1 = 1 := by decide
      have hRS0 : hexPolarRingStart 0 = 0 := by decide
      have hmod : (s + 1) % 6 < 6 := Nat.mod_lt _ (by decide)
      have hv1_eq : 1 + s = ringV 1 s := by
        dsimp only [ringV]; rw [hRS1, Nat.mod_eq_of_lt (by omega)]
      have hv2_eq : 1 + (s + 1) % 6 = ringV 1 (s + 1) := by
        dsimp only [ringV]; rw [hRS1]
      dsimp only
      refine ⟨by omega, by omega, by omega, ?_, Or.inl ⟨1, le_rfl, ?_, s, hv1_eq, hv2_eq⟩⟩
      · simp; omega
      · dsimp only [inRing]; simp [hRS0, hRS1]
    · have hj_le : hexPolarRingStart (j + 1) ≤ hexPolarNumVerts R := by
        rw [← hRingR1]; exact hRingMono (j + 1) (R + 1) (by omega)
      have h1 : inRing (j - 1) (ringV (j - 1) ((j - 1) * s + k)) := hRingV_in (j - 1) _ (by omega)
      have h2 : inRing j (ringV j (j * s + k)) := hRingV_in j _ (by omega)
      have h3 : inRing j (ringV j (j * s + (k + 1))) := hRingV_in j _ (by omega)
      have hj_mono : hexPolarRingStart j ≤ hexPolarRingStart (j + 1) := hRingMono j (j + 1) (by omega)
      have hsub1 : j - 1 + 1 = j := by omega
      have h1_lt : ringV (j - 1) ((j - 1) * s + k) < hexPolarRingStart j := by
        have := h1.2; rwa [hsub1] at this
      have h23_ne : ringV j (j * s + k) ≠ ringV j (j * s + (k + 1)) := by
        have heq_arg : j * s + (k + 1) = (j * s + k) + 1 := by omega
        rw [heq_arg]
        exact Ne.symm (hRingV_add_ne j (j * s + k) 1 (by omega) (by decide) (by omega))
      dsimp only
      refine ⟨by dsimp [inRing] at h2 h3; omega,
              by dsimp [inRing] at h2; omega,
              by dsimp [inRing] at h3; omega,
              ?_, Or.inl ⟨j, by omega, h1, j * s + k, rfl, congrArg (ringV j) (by omega)⟩⟩
      have h12_ne : ringV (j - 1) ((j - 1) * s + k) ≠ ringV j (j * s + k) := by
        dsimp [inRing] at h2; omega
      have h13_ne : ringV (j - 1) ((j - 1) * s + k) ≠ ringV j (j * s + (k + 1)) := by
        dsimp [inRing] at h3; omega
      simp [h12_ne, h13_ne, h23_ne]
    · have hj_le : hexPolarRingStart (j + 1) ≤ hexPolarNumVerts R := by
        rw [← hRingR1]; exact hRingMono (j + 1) (R + 1) (by omega)
      have h1 : inRing (j - 1) (ringV (j - 1) ((j - 1) * s + k)) := hRingV_in (j - 1) _ (by omega)
      have h2 : inRing j (ringV j (j * s + (k + 1))) := hRingV_in j _ (by omega)
      have h3 : inRing (j - 1) (ringV (j - 1) ((j - 1) * s + (k + 1))) := hRingV_in (j - 1) _ (by omega)
      have hj_mono : hexPolarRingStart j ≤ hexPolarRingStart (j + 1) := hRingMono j (j + 1) (by omega)
      have hsub1 : j - 1 + 1 = j := by omega
      have h1_lt : ringV (j - 1) ((j - 1) * s + k) < hexPolarRingStart j := by
        have := h1.2; rwa [hsub1] at this
      have h3_lt : ringV (j - 1) ((j - 1) * s + (k + 1)) < hexPolarRingStart j := by
        have := h3.2; rwa [hsub1] at this
      have h13_ne : ringV (j - 1) ((j - 1) * s + k) ≠ ringV (j - 1) ((j - 1) * s + (k + 1)) := by
        have heq_arg : (j - 1) * s + (k + 1) = ((j - 1) * s + k) + 1 := by omega
        rw [heq_arg]
        exact Ne.symm (hRingV_add_ne (j - 1) ((j - 1) * s + k) 1 (by omega) (by decide) (by omega))
      dsimp only
      refine ⟨by omega, by dsimp [inRing] at h2; omega, by omega,
              ?_, Or.inr ⟨j, hj2, h2, (j - 1) * s + k, rfl, congrArg (ringV (j - 1)) (by omega)⟩⟩
      have h12_ne : ringV (j - 1) ((j - 1) * s + k) ≠ ringV j (j * s + (k + 1)) := by
        dsimp [inRing] at h2; omega
      have h23_ne : ringV j (j * s + (k + 1)) ≠ ringV (j - 1) ((j - 1) * s + (k + 1)) := by
        dsimp [inRing] at h2; omega
      simp [h12_ne, h13_ne, h23_ne]

  have hTriNd : ∀ T ∈ hexPolarTriangles R, List.Nodup [T.1, T.2.1, T.2.2] :=
    fun T hT => (hTriShape T hT).2.2.2.1

  have hTriEq : ∀ T₁ ∈ hexPolarTriangles R, ∀ T₂ ∈ hexPolarTriangles R,
      (∀ v : ℕ, v ∈ [T₁.1, T₁.2.1, T₁.2.2] ↔ v ∈ [T₂.1, T₂.2.1, T₂.2.2]) → T₁ = T₂ := by
    have hNoSwap : ∀ m x₁ x₂ : ℕ, 1 ≤ m →
        ringV m x₂ = ringV m (x₁ + 1) → ringV m (x₂ + 1) = ringV m x₁ → False := by
      intro m x₁ x₂ hm heq1 heq2
      dsimp only [ringV] at heq1 heq2
      have hm1 : x₂ % (6 * m) = (x₁ + 1) % (6 * m) := by omega
      have hm2 : (x₂ + 1) % (6 * m) = x₁ % (6 * m) := by omega
      have hm3 : (x₁ + 2) % (6 * m) = x₁ % (6 * m) := by
        calc (x₁ + 2) % (6 * m)
            = ((x₁ + 1) + 1) % (6 * m) := rfl
          _ = ((x₁ + 1) % (6 * m) + 1 % (6 * m)) % (6 * m) := Nat.add_mod _ _ _
          _ = (x₂ % (6 * m) + 1 % (6 * m)) % (6 * m) := by rw [hm1]
          _ = (x₂ + 1) % (6 * m) := (Nat.add_mod _ _ _).symm
          _ = x₁ % (6 * m) := hm2
      exact hRingV_add_ne m x₁ 2 hm (by decide) (by omega) (by dsimp only [ringV]; omega)
    have hTypeCross : ∀ (T₁ T₂ : ℕ × ℕ × ℕ) (j₁ j₂ x₁ x₂ : ℕ),
        1 ≤ j₁ → 2 ≤ j₂ →
        inRing (j₁ - 1) T₁.1 → T₁.2.1 = ringV j₁ x₁ → T₁.2.2 = ringV j₁ (x₁ + 1) →
        inRing j₂ T₂.2.1 → T₂.1 = ringV (j₂ - 1) x₂ → T₂.2.2 = ringV (j₂ - 1) (x₂ + 1) →
        (∀ v : ℕ, v ∈ [T₁.1, T₁.2.1, T₁.2.2] ↔ v ∈ [T₂.1, T₂.2.1, T₂.2.2]) → False := by
      intro T₁ T₂ j₁ j₂ x₁ x₂ hj₁ hj₂ hr1 h1b h1c hr2 h2a h2c hiff
      have hne_bc : T₁.2.1 ≠ T₁.2.2 := by
        rw [h1b, h1c]; exact Ne.symm (hRingV_add_ne j₁ x₁ 1 hj₁ (by decide) (by omega))
      have hb_in : T₁.2.1 ∈ [T₂.1, T₂.2.1, T₂.2.2] := (hiff T₁.2.1).mp (by simp)
      have hc_in : T₁.2.2 ∈ [T₂.1, T₂.2.1, T₂.2.2] := (hiff T₁.2.2).mp (by simp)
      have ha_in : T₁.1 ∈ [T₂.1, T₂.2.1, T₂.2.2] := (hiff T₁.1).mp (by simp)
      have hb_r : inRing j₁ T₁.2.1 := h1b ▸ hRingV_in j₁ x₁ hj₁
      have hc_r : inRing j₁ T₁.2.2 := h1c ▸ hRingV_in j₁ (x₁ + 1) hj₁
      have h2a_r : inRing (j₂ - 1) T₂.1 := h2a ▸ hRingV_in (j₂ - 1) x₂ (by omega)
      have h2c_r : inRing (j₂ - 1) T₂.2.2 := h2c ▸ hRingV_in (j₂ - 1) (x₂ + 1) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_in hc_in ha_in
      have hj_eq : j₁ = j₂ - 1 := by
        rcases hb_in with hb1 | hb2 | hb3
        · exact hInRingUniq j₁ (j₂ - 1) T₁.2.1 hb_r (hb1 ▸ h2a_r)
        · rcases hc_in with hc1 | hc2 | hc3
          · exact hInRingUniq j₁ (j₂ - 1) T₁.2.2 hc_r (hc1 ▸ h2a_r)
          · exact False.elim (hne_bc (hb2.trans hc2.symm))
          · exact hInRingUniq j₁ (j₂ - 1) T₁.2.2 hc_r (hc3 ▸ h2c_r)
        · exact hInRingUniq j₁ (j₂ - 1) T₁.2.1 hb_r (hb3 ▸ h2c_r)
      rcases ha_in with ha1 | ha2 | ha3
      · have := hInRingUniq (j₁ - 1) (j₂ - 1) T₁.1 hr1 (ha1 ▸ h2a_r); omega
      · have := hInRingUniq (j₁ - 1) j₂ T₁.1 hr1 (ha2 ▸ hr2); omega
      · have := hInRingUniq (j₁ - 1) (j₂ - 1) T₁.1 hr1 (ha3 ▸ h2c_r); omega
    intro T₁ hT₁ T₂ hT₂ hiff
    rcases (hTriShape T₁ hT₁).2.2.2.2 with
        ⟨j₁, hj₁, hr₁, x₁, h1b, h1c⟩ | ⟨j₁, hj₁, hr₁, x₁, h1a, h1c⟩ <;>
      rcases (hTriShape T₂ hT₂).2.2.2.2 with
        ⟨j₂, hj₂, hr₂, x₂, h2b, h2c⟩ | ⟨j₂, hj₂, hr₂, x₂, h2a, h2c⟩
    · have hne1 : T₁.2.1 ≠ T₁.2.2 := by
        rw [h1b, h1c]; exact Ne.symm (hRingV_add_ne j₁ x₁ 1 hj₁ (by decide) (by omega))
      have hb_r : inRing j₁ T₁.2.1 := h1b ▸ hRingV_in j₁ x₁ hj₁
      have hc_r : inRing j₁ T₁.2.2 := h1c ▸ hRingV_in j₁ (x₁ + 1) hj₁
      have h2b_r : inRing j₂ T₂.2.1 := h2b ▸ hRingV_in j₂ x₂ hj₂
      have h2c_r : inRing j₂ T₂.2.2 := h2c ▸ hRingV_in j₂ (x₂ + 1) hj₂
      have hb_in : T₁.2.1 ∈ [T₂.1, T₂.2.1, T₂.2.2] := (hiff T₁.2.1).mp (by simp)
      have hc_in : T₁.2.2 ∈ [T₂.1, T₂.2.1, T₂.2.2] := (hiff T₁.2.2).mp (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_in hc_in
      have hj_eq : j₁ = j₂ := by
        rcases hb_in with hb1 | hb2 | hb3
        · rcases hc_in with hc1 | hc2 | hc3
          · exact False.elim (hne1 (hb1.trans hc1.symm))
          · exact hInRingUniq j₁ j₂ T₁.2.2 hc_r (hc2 ▸ h2b_r)
          · exact hInRingUniq j₁ j₂ T₁.2.2 hc_r (hc3 ▸ h2c_r)
        · exact hInRingUniq j₁ j₂ T₁.2.1 hb_r (hb2 ▸ h2b_r)
        · exact hInRingUniq j₁ j₂ T₁.2.1 hb_r (hb3 ▸ h2c_r)
      subst hj_eq
      have ha_eq : T₂.1 = T₁.1 := by
        have h_in := (hiff T₂.1).mpr (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h_in
        rcases h_in with h | h | h
        · exact h
        · have := hInRingUniq (j₁ - 1) j₁ T₂.1 hr₂ (h ▸ hb_r); omega
        · have := hInRingUniq (j₁ - 1) j₁ T₂.1 hr₂ (h ▸ hc_r); omega
      have hne2 : T₂.2.1 ≠ T₂.2.2 := by
        rw [h2b, h2c]; exact Ne.symm (hRingV_add_ne j₁ x₂ 1 hj₁ (by decide) (by omega))
      have h2b_in := (hiff T₂.2.1).mpr (by simp)
      have h2c_in := (hiff T₂.2.2).mpr (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2b_in h2c_in
      have h2b_ne_a : T₂.2.1 ≠ T₁.1 := fun h => by
        have := hInRingUniq j₁ (j₁ - 1) T₂.2.1 h2b_r (h ▸ hr₁); omega
      have h2c_ne_a : T₂.2.2 ≠ T₁.1 := fun h => by
        have := hInRingUniq j₁ (j₁ - 1) T₂.2.2 h2c_r (h ▸ hr₁); omega
      rcases h2b_in with h | h | h
      · exact False.elim (h2b_ne_a h)
      · rcases h2c_in with hc | hc | hc
        · exact False.elim (h2c_ne_a hc)
        · exact False.elim (hne2 (h.trans hc.symm))
        · exact Prod.ext ha_eq.symm (Prod.ext h.symm hc.symm)
      · rcases h2c_in with hc | hc | hc
        · exact False.elim (h2c_ne_a hc)
        · rw [h2b, h1c] at h
          rw [h2c, h1b] at hc
          exact False.elim (hNoSwap j₁ x₁ x₂ hj₁ h hc)
        · exact False.elim (hne2 (h.trans hc.symm))
    · exact False.elim (hTypeCross T₁ T₂ j₁ j₂ x₁ x₂ hj₁ hj₂ hr₁ h1b h1c hr₂ h2a h2c hiff)
    · exact False.elim (hTypeCross T₂ T₁ j₂ j₁ x₂ x₁ hj₂ hj₁ hr₂ h2b h2c hr₁ h1a h1c
        (fun v => (hiff v).symm))
    · have hne1 : T₁.1 ≠ T₁.2.2 := by
        rw [h1a, h1c]; exact Ne.symm (hRingV_add_ne (j₁ - 1) x₁ 1 (by omega) (by decide) (by omega))
      have ha_r : inRing (j₁ - 1) T₁.1 := h1a ▸ hRingV_in (j₁ - 1) x₁ (by omega)
      have hc_r : inRing (j₁ - 1) T₁.2.2 := h1c ▸ hRingV_in (j₁ - 1) (x₁ + 1) (by omega)
      have h2a_r : inRing (j₂ - 1) T₂.1 := h2a ▸ hRingV_in (j₂ - 1) x₂ (by omega)
      have h2c_r : inRing (j₂ - 1) T₂.2.2 := h2c ▸ hRingV_in (j₂ - 1) (x₂ + 1) (by omega)
      have ha_in := (hiff T₁.1).mp (by simp)
      have hc_in := (hiff T₁.2.2).mp (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_in hc_in
      have hj_eq : j₁ = j₂ := by
        have hsub_eq : j₁ - 1 = j₂ - 1 := by
          rcases ha_in with ha1 | ha2 | ha3
          · exact hInRingUniq (j₁ - 1) (j₂ - 1) T₁.1 ha_r (ha1 ▸ h2a_r)
          · rcases hc_in with hc1 | hc2 | hc3
            · exact hInRingUniq (j₁ - 1) (j₂ - 1) T₁.2.2 hc_r (hc1 ▸ h2a_r)
            · exact False.elim (hne1 (ha2.trans hc2.symm))
            · exact hInRingUniq (j₁ - 1) (j₂ - 1) T₁.2.2 hc_r (hc3 ▸ h2c_r)
          · exact hInRingUniq (j₁ - 1) (j₂ - 1) T₁.1 ha_r (ha3 ▸ h2c_r)
        omega
      subst hj_eq
      have hb_eq : T₂.2.1 = T₁.2.1 := by
        have h_in := (hiff T₂.2.1).mpr (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h_in
        rcases h_in with h | h | h
        · have := hInRingUniq j₁ (j₁ - 1) T₂.2.1 hr₂ (h ▸ ha_r); omega
        · exact h
        · have := hInRingUniq j₁ (j₁ - 1) T₂.2.1 hr₂ (h ▸ hc_r); omega
      have hne2 : T₂.1 ≠ T₂.2.2 := by
        rw [h2a, h2c]; exact Ne.symm (hRingV_add_ne (j₁ - 1) x₂ 1 (by omega) (by decide) (by omega))
      have h2a_in := (hiff T₂.1).mpr (by simp)
      have h2c_in := (hiff T₂.2.2).mpr (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2a_in h2c_in
      have h2a_ne_b : T₂.1 ≠ T₁.2.1 := fun h => by
        have := hInRingUniq (j₁ - 1) j₁ T₂.1 h2a_r (h ▸ hr₁); omega
      have h2c_ne_b : T₂.2.2 ≠ T₁.2.1 := fun h => by
        have := hInRingUniq (j₁ - 1) j₁ T₂.2.2 h2c_r (h ▸ hr₁); omega
      rcases h2a_in with h | h | h
      · rcases h2c_in with hc | hc | hc
        · exact False.elim (hne2 (h.trans hc.symm))
        · exact False.elim (h2c_ne_b hc)
        · exact Prod.ext h.symm (Prod.ext hb_eq.symm hc.symm)
      · exact False.elim (h2a_ne_b h)
      · rcases h2c_in with hc | hc | hc
        · rw [h2a, h1c] at h
          rw [h2c, h1a] at hc
          exact False.elim (hNoSwap (j₁ - 1) x₁ x₂ (by omega) h hc)
        · exact False.elim (h2c_ne_b hc)
        · exact False.elim (hne2 (h.trans hc.symm))

  have hTwinDart : ∀ T ∈ hexPolarTriangles R, ∀ e ∈ triEdges T,
      ¬ (hexPolarNumIntVerts R ≤ e.1 ∧ hexPolarNumIntVerts R ≤ e.2) →
      ∃ T' ∈ hexPolarTriangles R, (e.2, e.1) ∈ triEdges T' := by
    intro T hT e he hNotBdy
    dsimp only [triEdges] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases hTriCases T hT with ⟨s, hs, rfl⟩ | ⟨j, s, k, hj2, hjR, hs, hk, rfl⟩ |
        ⟨j, s, k, hj2, hjR, hs, hk, rfl⟩
    · rcases he with rfl | rfl | rfl
      · refine ⟨(0, 1 + (s + 5) % 6, 1 + ((s + 5) % 6 + 1) % 6),
          hFan_mem ((s + 5) % 6) (Nat.mod_lt _ (by decide)), ?_⟩
        have hmod : ((s + 5) % 6 + 1) % 6 = s := by omega
        dsimp only [triEdges]; rw [hmod]; simp
      · have hdn := hDn_mem 2 s 0 (by decide) hR hs (by decide)
        have hRS1 : hexPolarRingStart 1 = 1 := by decide
        have hv1 : ringV 1 ((2 - 1) * s + 0) = 1 + s := by
          dsimp only [ringV]; rw [hRS1]; omega
        have hv2 : ringV 1 ((2 - 1) * s + (0 + 1)) = 1 + (s + 1) % 6 := by
          dsimp only [ringV]; rw [hRS1]; congr 1; omega
        refine ⟨_, hdn, ?_⟩
        dsimp only [triEdges]; rw [hv1, hv2]; simp
      · refine ⟨(0, 1 + (s + 1) % 6, 1 + ((s + 1) % 6 + 1) % 6),
          hFan_mem ((s + 1) % 6) (Nat.mod_lt _ (by decide)), ?_⟩
        dsimp only [triEdges]; simp
    · rcases he with rfl | rfl | rfl
      · by_cases hk0 : k = 0
        · subst hk0
          let s' := (s + 5) % 6
          have hs' : s' < 6 := Nat.mod_lt _ (by decide)
          have hmod_s : (s' + 1) % 6 = s := by dsimp [s']; omega
          have hup := hUp_mem j s' (j - 1) hj2 hjR hs' (by omega)
          have hj_add : j * s' + (j - 1 + 1) = j * s' + j := by omega
          have hw_out : ringV j (j * s' + (j - 1 + 1)) = ringV j (j * s + 0) := by
            rw [hj_add, hRingV_wrap j s' (by omega), hmod_s]; simp
          have hw_in : ringV (j - 1) ((j - 1) * s' + (j - 1)) = ringV (j - 1) ((j - 1) * s + 0) := by
            rw [hRingV_wrap (j - 1) s' (by omega), hmod_s]; simp
          refine ⟨_, hup, ?_⟩
          dsimp only [triEdges]; rw [hw_out, hw_in]; simp
        · have hdn := hDn_mem j s (k - 1) hj2 hjR hs (by omega)
          have hk_sub : k - 1 + 1 = k := by omega
          refine ⟨_, hdn, ?_⟩
          dsimp only [triEdges]; rw [hk_sub]; simp
      · by_cases hj_eq : j = R
        · subst hj_eq
          exfalso; apply hNotBdy
          rw [← hRingR]
          exact ⟨by dsimp [ringV]; omega, by dsimp [ringV]; omega⟩
        · have hdn := hDn_mem (j + 1) s k (by omega) (by omega) hs (by omega)
          have hj_sub : (j + 1) - 1 = j := by omega
          refine ⟨_, hdn, ?_⟩
          dsimp only [triEdges]; rw [hj_sub]; simp
      · by_cases hk_lt : k + 1 < j
        · refine ⟨_, hDn_mem j s k hj2 hjR hs (by omega), ?_⟩
          dsimp only [triEdges]; simp
        · have hk_eq : k = j - 1 := by omega
          subst hk_eq
          let s' := (s + 1) % 6
          have hup := hUp_mem j s' 0 hj2 hjR (Nat.mod_lt _ (by decide)) (by omega)
          have hj_add : j * s + (j - 1 + 1) = j * s + j := by omega
          have hw_in : ringV (j - 1) ((j - 1) * s' + 0) = ringV (j - 1) ((j - 1) * s + (j - 1)) := by
            dsimp only [s']; simp [← hRingV_wrap (j - 1) s (by omega)]
          have hw_out : ringV j (j * s' + 0) = ringV j (j * s + (j - 1 + 1)) := by
            rw [hj_add]; dsimp only [s']; simp [← hRingV_wrap j s (by omega)]
          refine ⟨_, hup, ?_⟩
          dsimp only [triEdges]; rw [hw_in, hw_out]; simp
    · rcases he with rfl | rfl | rfl
      · refine ⟨_, hUp_mem j s k hj2 hjR hs (by omega), ?_⟩
        dsimp only [triEdges]; simp
      · refine ⟨_, hUp_mem j s (k + 1) hj2 hjR hs (by omega), ?_⟩
        dsimp only [triEdges]; simp
      · by_cases hj_eq2 : j = 2
        · subst hj_eq2
          have hk0 : k = 0 := by omega
          subst hk0
          have hRS1 : hexPolarRingStart 1 = 1 := by decide
          have hv1 : ringV 1 ((2 - 1) * s + 0) = 1 + s := by
            dsimp only [ringV]; rw [hRS1]; omega
          have hv2 : ringV 1 ((2 - 1) * s + (0 + 1)) = 1 + (s + 1) % 6 := by
            dsimp only [ringV]; rw [hRS1]; congr 1; omega
          refine ⟨_, hFan_mem s hs, ?_⟩
          dsimp only [triEdges]; rw [hv1, hv2]; simp
        · have hup := hUp_mem (j - 1) s k (by omega) (by omega) hs hk
          refine ⟨_, hup, ?_⟩
          dsimp only [triEdges]; simp

  have hExistsPermCons : ∀ {α : Type} (A B : List α),
      A.Nodup → (∀ x ∈ A, x ∈ B) → B.length = A.length + 1 →
      ∃ q : α, List.Perm B (q :: A) := by
    intro α A
    induction A with
    | nil =>
        intro B _ _ hlen
        cases B with
        | nil => simp at hlen
        | cons q tl =>
            cases tl with
            | nil => exact ⟨q, List.Perm.refl _⟩
            | cons _ _ => simp at hlen
    | cons a A' ih =>
        intro B hNd hSub hlen
        obtain ⟨ha_not_mem, hNd'⟩ := List.nodup_cons.mp hNd
        obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem (hSub a List.mem_cons_self)
        have hSub' : ∀ x ∈ A', x ∈ B₁ ++ B₂ := by
          intro x hx
          have hne : x ≠ a := fun h => ha_not_mem (h ▸ hx)
          have hmem := hSub x (List.mem_cons_of_mem a hx)
          rw [List.mem_append, List.mem_cons] at hmem
          rcases hmem with h1 | rfl | h2
          · exact List.mem_append_left _ h1
          · exact False.elim (hne rfl)
          · exact List.mem_append_right _ h2
        have hlen' : (B₁ ++ B₂).length = A'.length + 1 := by
          simp only [List.length_append, List.length_cons] at hlen ⊢
          omega
        obtain ⟨q, hPerm'⟩ := ih (B₁ ++ B₂) hNd' hSub' hlen'
        refine ⟨q, ?_⟩
        exact List.perm_middle.trans ((hPerm'.cons a).trans (List.Perm.swap q a A'))

  have hLinkTri : ∀ k < 6,
      let u₁ := (hexPolarLink R v₀).getD k 0
      let u₂ := (hexPolarLink R v₀).getD ((k + 1) % 6) 0
      (v₀, u₁, u₂) ∈ hexPolarTriangles R ∨
      (u₂, v₀, u₁) ∈ hexPolarTriangles R ∨
      (u₁, u₂, v₀) ∈ hexPolarTriangles R := by
    let lk := hexPolarLink R v₀
    let f_pair : ℕ × ℕ × ℕ → Option (ℕ × ℕ) := fun t =>
      if t.1 == v₀ then some (t.2.1, t.2.2)
      else if t.2.1 == v₀ then some (t.2.2, t.1)
      else if t.2.2 == v₀ then some (t.1, t.2.1)
      else none
    let pairs := (hexPolarTriangles R).filterMap f_pair
    have hPairTri : ∀ a b : ℕ, (a, b) ∈ pairs →
        (v₀, a, b) ∈ hexPolarTriangles R ∨
        (b, v₀, a) ∈ hexPolarTriangles R ∨
        (a, b, v₀) ∈ hexPolarTriangles R := by
      intro a b hmem
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨⟨x, y, z⟩, ht, hf⟩
      dsimp only [f_pair] at hf
      by_cases hx : (x == v₀) = true
      · rw [hx] at hf; simp at hf
        have hx' : x = v₀ := beq_iff_eq.mp hx
        rcases hf with ⟨rfl, rfl⟩; subst hx'; exact Or.inl ht
      · have hxF : (x == v₀) = false := Bool.eq_false_iff.mpr hx
        rw [hxF] at hf
        by_cases hy : (y == v₀) = true
        · rw [hy] at hf; simp at hf
          have hy' : y = v₀ := beq_iff_eq.mp hy
          rcases hf with ⟨rfl, rfl⟩; subst hy'; exact Or.inr (Or.inl ht)
        · have hyF : (y == v₀) = false := Bool.eq_false_iff.mpr hy
          rw [hyF] at hf
          by_cases hz : (z == v₀) = true
          · rw [hz] at hf; simp at hf
            have hz' : z = v₀ := beq_iff_eq.mp hz
            rcases hf with ⟨rfl, rfl⟩; subst hz'; exact Or.inr (Or.inr ht)
          · have hzF : (z == v₀) = false := Bool.eq_false_iff.mpr hz
            rw [hzF] at hf; simp at hf
    have hInToPair : ∀ T ∈ hexPolarTriangles R, ∀ u : ℕ,
        (u, v₀) ∈ triEdges T → ∃ y : ℕ, (y, u) ∈ pairs := by
      intro ⟨x, y, z⟩ hT u he
      have hnd := hTriNd (x, y, z) hT
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      dsimp only [triEdges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨z, List.mem_filterMap.mpr ⟨(u, v₀, z), hT, ?_⟩⟩
        dsimp only [f_pair]
        have h1 : (u == v₀) = false := beq_false_of_ne hnd.1.1
        rw [h1]; simp
      · refine ⟨x, List.mem_filterMap.mpr ⟨(x, u, v₀), hT, ?_⟩⟩
        dsimp only [f_pair]
        have h1 : (x == v₀) = false := beq_false_of_ne hnd.1.2
        have h2 : (u == v₀) = false := beq_false_of_ne hnd.2.1
        rw [h1, h2]; simp
      · refine ⟨y, List.mem_filterMap.mpr ⟨(v₀, y, u), hT, ?_⟩⟩
        dsimp only [f_pair]; simp
    have hOutToPair : ∀ T ∈ hexPolarTriangles R, ∀ u : ℕ,
        (v₀, u) ∈ triEdges T → ∃ z : ℕ, (u, z) ∈ pairs := by
      intro ⟨x, y, z⟩ hT u he
      have hnd := hTriNd (x, y, z) hT
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      dsimp only [triEdges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨z, List.mem_filterMap.mpr ⟨(v₀, u, z), hT, ?_⟩⟩
        dsimp only [f_pair]; simp
      · refine ⟨x, List.mem_filterMap.mpr ⟨(x, v₀, u), hT, ?_⟩⟩
        dsimp only [f_pair]
        have h1 : (x == v₀) = false := beq_false_of_ne hnd.1.1
        rw [h1]; simp
      · refine ⟨y, List.mem_filterMap.mpr ⟨(u, y, v₀), hT, ?_⟩⟩
        dsimp only [f_pair]
        have h1 : (u == v₀) = false := beq_false_of_ne hnd.1.2
        have h2 : (y == v₀) = false := beq_false_of_ne hnd.2.1
        rw [h1, h2]; simp
    have hWalkLen : ∀ (ps : List (ℕ × ℕ)) (m cur : ℕ), (hexPolarLinkWalk ps m cur).length = m := by
      intro ps m
      induction m with
      | zero => intro _; rfl
      | succ m ih => intro cur; simp [hexPolarLinkWalk, ih]
    have hWalkStep : ∀ (ps : List (ℕ × ℕ)) (m k cur : ℕ), k + 1 < m →
        let W := hexPolarLinkWalk ps m cur
        W.getD (k + 1) 0 = ((ps.find? (fun p => p.1 == W.getD k 0)).map Prod.snd).getD (W.getD k 0) := by
      intro ps m
      induction m with
      | zero => intro k _ hk; omega
      | succ m ih =>
          intro k cur hk
          cases k with
          | zero =>
              cases m with
              | zero => omega
              | succ m' => simp [hexPolarLinkWalk]
          | succ k' =>
              have hk' : k' + 1 < m := by omega
              simpa [hexPolarLinkWalk] using ih k' _ hk'
    have hWalkMatch : ∀ (ps : List (ℕ × ℕ)) (L : List ℕ),
        L = (match ps with | [] => [] | p0 :: _ => hexPolarLinkWalk ps ps.length p0.1) →
        L.length = 6 →
        ps.length = 6 ∧ L = hexPolarLinkWalk ps 6 (L.getD 0 0) := by
      intro ps L hL hlen
      cases ps with
      | nil => rw [hL] at hlen; simp at hlen
      | cons p0 rest =>
          dsimp only at hL
          have hlen6 : (p0 :: rest).length = 6 := by
            rw [hL, hWalkLen] at hlen; exact hlen
          have h0_eq : L.getD 0 0 = p0.1 := by
            rw [hL, hlen6]; rfl
          exact ⟨hlen6, by rw [h0_eq, hL, hlen6]⟩
    have hPairsLen : pairs.length = 6 ∧ lk = hexPolarLinkWalk pairs 6 (lk.getD 0 0) :=
      hWalkMatch pairs lk rfl hLink.1
    have hLkInj : ∀ i < 6, ∀ j < 6, lk.getD i 0 = lk.getD j 0 → i = j := by
      intro i hi j hj heq
      have hi' : i < lk.length := by rw [hLink.1]; exact hi
      have hj' : j < lk.length := by rw [hLink.1]; exact hj
      rw [List.getD_eq_getElem lk 0 hi', List.getD_eq_getElem lk 0 hj'] at heq
      exact (List.Nodup.getElem_inj_iff hLink.2).mp heq
    have hFirst5 : ∀ k < 5, (lk.getD k 0, lk.getD (k + 1) 0) ∈ pairs := by
      intro k hk
      have hstep := hWalkStep pairs 6 k (lk.getD 0 0) (by omega)
      dsimp only at hstep
      rw [← hPairsLen.2] at hstep
      have hne : lk.getD (k + 1) 0 ≠ lk.getD k 0 :=
        fun h => by have := hLkInj (k + 1) (by omega) k (by omega) h; omega
      cases hfind : pairs.find? (fun p => p.1 == lk.getD k 0) with
      | none =>
          rw [hfind] at hstep; simp at hstep; exact False.elim (hne hstep)
      | some q =>
          rw [hfind] at hstep; simp at hstep
          have hq_mem : q ∈ pairs := List.mem_of_find?_eq_some hfind
          have hq_fst : q.1 = lk.getD k 0 :=
            beq_iff_eq.mp (@List.find?_some _ (fun p : ℕ × ℕ => p.1 == lk.getD k 0) q pairs hfind)
          have hq_eq : q = (lk.getD k 0, lk.getD (k + 1) 0) := Prod.ext hq_fst hstep.symm
          rwa [← hq_eq]
    let L₅ : List (ℕ × ℕ) := (List.range 5).map (fun k => (lk.getD k 0, lk.getD (k + 1) 0))
    have hL₅_nd : L₅.Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb heq
      rw [List.mem_range] at ha hb
      exact hLkInj a (by omega) b (by omega) (congrArg Prod.fst heq)
    have hL₅_sub : ∀ p ∈ L₅, p ∈ pairs := by
      intro p hp
      rw [List.mem_map] at hp
      rcases hp with ⟨k, hk, rfl⟩
      exact hFirst5 k (List.mem_range.mp hk)
    have hPairsLen_eq : pairs.length = L₅.length + 1 := by
      rw [hPairsLen.1]; simp [L₅]
    obtain ⟨q₅, hPermPairs⟩ := hExistsPermCons L₅ pairs hL₅_nd hL₅_sub hPairsLen_eq
    have hq5_snd : q₅.2 = lk.getD 0 0 := by
      have hp0_tri := hPairTri (lk.getD 0 0) (lk.getD 1 0) (hFirst5 0 (by decide))
      have hex_T : ∃ T ∈ hexPolarTriangles R, (v₀, lk.getD 0 0) ∈ triEdges T := by
        rcases hp0_tri with h | h | h
        · exact ⟨_, h, by dsimp [triEdges]; simp⟩
        · exact ⟨_, h, by dsimp [triEdges]; simp⟩
        · exact ⟨_, h, by dsimp [triEdges]; simp⟩
      obtain ⟨T₀, hT₀, he₀⟩ := hex_T
      obtain ⟨T', hT', he'⟩ := hTwinDart T₀ hT₀ (v₀, lk.getD 0 0) he₀ (by dsimp; omega)
      obtain ⟨y, hy_mem⟩ := hInToPair T' hT' (lk.getD 0 0) he'
      have hy_in : (y, lk.getD 0 0) ∈ q₅ :: L₅ := (hPermPairs.mem_iff).mp hy_mem
      simp only [List.mem_cons, L₅, List.mem_map, List.mem_range] at hy_in
      rcases hy_in with heq | ⟨k, hk, heq⟩
      · exact (congrArg Prod.snd heq).symm
      · have hk0 := hLkInj (k + 1) (by omega) 0 (by decide) (congrArg Prod.snd heq)
        omega
    have hq5_fst : q₅.1 = lk.getD 5 0 := by
      have hp4_tri := hPairTri (lk.getD 4 0) (lk.getD 5 0) (hFirst5 4 (by decide))
      have hex_T : ∃ T ∈ hexPolarTriangles R, (lk.getD 5 0, v₀) ∈ triEdges T := by
        rcases hp4_tri with h | h | h
        · exact ⟨_, h, by dsimp [triEdges]; simp⟩
        · exact ⟨_, h, by dsimp [triEdges]; simp⟩
        · exact ⟨_, h, by dsimp [triEdges]; simp⟩
      obtain ⟨T₄, hT₄, he₄⟩ := hex_T
      obtain ⟨T'', hT'', he''⟩ := hTwinDart T₄ hT₄ (lk.getD 5 0, v₀) he₄ (by dsimp; omega)
      obtain ⟨z, hz_mem⟩ := hOutToPair T'' hT'' (lk.getD 5 0) he''
      have hz_in : (lk.getD 5 0, z) ∈ q₅ :: L₅ := (hPermPairs.mem_iff).mp hz_mem
      simp only [List.mem_cons, L₅, List.mem_map, List.mem_range] at hz_in
      rcases hz_in with heq | ⟨k, hk, heq⟩
      · exact (congrArg Prod.fst heq).symm
      · have hk5 := hLkInj k (by omega) 5 (by decide) (congrArg Prod.fst heq)
        omega
    have hPair5 : (lk.getD 5 0, lk.getD 0 0) ∈ pairs := by
      have hq5_eq : q₅ = (lk.getD 5 0, lk.getD 0 0) := Prod.ext hq5_fst hq5_snd
      exact hq5_eq ▸ (hPermPairs.mem_iff).mpr List.mem_cons_self
    intro k hk
    by_cases hk5 : k < 5
    · have hmod : (k + 1) % 6 = k + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      exact hPairTri _ _ (hFirst5 k hk5)
    · have hk_eq : k = 5 := by omega
      subst hk_eq
      exact hPairTri _ _ hPair5

  have hLinkVerts : ∀ u ∈ hexPolarLink R v₀, u < hexPolarNumVerts R ∧ u ≠ v₀ := by
    intro u hu
    rw [List.mem_iff_getElem] at hu
    rcases hu with ⟨k, hk_len, rfl⟩
    have hk6 : k < 6 := by rwa [hLink.1] at hk_len
    have hget : (hexPolarLink R v₀).getD k 0 = (hexPolarLink R v₀)[k]'hk_len :=
      List.getD_eq_getElem _ 0 hk_len
    have htri := hLinkTri k hk6
    dsimp only at htri
    rw [hget] at htri
    rcases htri with h | h | h
    · obtain ⟨_, hb, _, hnd, _⟩ := hTriShape _ h
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      exact ⟨hb, Ne.symm hnd.1.1⟩
    · obtain ⟨_, _, hc, hnd, _⟩ := hTriShape _ h
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      exact ⟨hc, Ne.symm hnd.2.1⟩
    · obtain ⟨ha, _, _, hnd, _⟩ := hTriShape _ h
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      exact ⟨ha, hnd.1.2⟩

  
  
  
  let t_star : ℝ := (X v₀).2
  let p_star : ℝ × ℝ := projXY (X v₀).1

  have hProjLin : ∀ (a b : ℝ) (x y : R3),
      projXY (a • x + b • y) = a • projXY x + b • projXY y := by
    intro a b x y
    unfold projXY
    ext <;> simp

  have hDistProjLe : ∀ x y : R3, dist (projXY x) (projXY y) ≤ ‖x - y‖ := by
    intro x y
    unfold projXY
    rw [Prod.dist_eq]
    apply max_le
    · rw [Real.dist_eq]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    · rw [Real.dist_eq]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1

  have hCurveDecomp : ∀ (P : List R3) (hP : 0 < P.length) (s : ℝ),
      s ∈ Set.Ico (0 : ℝ) (P.length : ℝ) →
      ∃ (k : ℕ) (hk : k < P.length) (β : ℝ),
        β ∈ Set.Ico (0 : ℝ) 1 ∧
        s = (k : ℝ) + β ∧
        plCurve P s = (1 - β) • (P[k]'hk) +
          β • (P[(k + 1) % P.length]'(Nat.mod_lt _ hP)) := by
    intro P hP s hs
    have hP_ne : P.length ≠ 0 := Nat.ne_of_gt hP
    have hn_pos : (0 : ℝ) < (P.length : ℝ) := Nat.cast_pos.mpr hP
    have hdiv_mem : s / (P.length : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 (le_of_lt hn_pos), (div_lt_one hn_pos).mpr hs.2⟩
    have hfl0 : Int.floor (s / (P.length : ℝ)) = 0 := Int.floor_eq_zero_iff.mpr hdiv_mem
    let k : ℕ := (Int.floor s).toNat
    have hfl_nn : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
    have hk_int : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hfl_nn
    have hk_real : (k : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hk_int
    have hfl_lt : Int.floor s < (P.length : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hs.2)
    have hk_lt : k < P.length := by omega
    let β : ℝ := s - (k : ℝ)
    have hβ_nn : 0 ≤ β := by dsimp [β]; rw [hk_real]; have := Int.floor_le s; linarith
    have hβ_lt1 : β < 1 := by dsimp [β]; rw [hk_real]; have := Int.lt_floor_add_one s; linarith
    refine ⟨k, hk_lt, β, ⟨hβ_nn, hβ_lt1⟩, by dsimp [β]; ring, ?_⟩
    unfold plCurve
    rw [dif_neg hP_ne]
    dsimp only
    simp only [hfl0, Int.cast_zero, mul_zero, sub_zero]
    have hmod_k : k % P.length = k := Nat.mod_eq_of_lt hk_lt
    congr 2
    simp [k, hmod_k]

  have hCurveAtNat : ∀ (P : List R3) (m : ℕ) (hm : m < P.length),
      plCurve P (m : ℝ) = P[m]'hm := by
    intro P m hm
    have hP : 0 < P.length := Nat.zero_lt_of_lt hm
    have hs : (m : ℝ) ∈ Set.Ico (0 : ℝ) (P.length : ℝ) :=
      ⟨Nat.cast_nonneg m, Nat.cast_lt.mpr hm⟩
    obtain ⟨k, hk, β, ⟨hβ0, hβ1⟩, hseq, hceq⟩ := hCurveDecomp P hP (m : ℝ) hs
    have hkm : k = m := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.add_one_le_iff.mpr hlt)
        linarith
      · have hle : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.add_one_le_iff.mpr hgt)
        linarith
    subst hkm
    have hβ_zero : β = 0 := by linarith
    rw [hceq, hβ_zero]
    simp

  let e_T : ℕ × ℕ × ℕ → ℕ → ℝ × ℝ × ℝ := fun T u =>
    (if u = T.1 then 1 else 0, if u = T.2.1 then 1 else 0, if u = T.2.2 then 1 else 0)

  have hBaryConv : ∀ (w₁ w₂ : ℝ × ℝ × ℝ) (a b : ℝ),
      IsBarycentric3 w₁ → IsBarycentric3 w₂ → 0 ≤ a → 0 ≤ b → a + b = 1 →
      IsBarycentric3 (a • w₁ + b • w₂) := by
    intro w₁ w₂ a b hw₁ hw₂ ha hb hab
    unfold IsBarycentric3 at hw₁ hw₂ ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

  have hEvalLin : ∀ (T : ℕ × ℕ × ℕ) (w₁ w₂ : ℝ × ℝ × ℝ) (a b : ℝ),
      plEvalTri X T (a • w₁ + b • w₂) = a • plEvalTri X T w₁ + b • plEvalTri X T w₂ := by
    intro T w₁ w₂ a b
    unfold plEvalTri
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      add_smul, mul_smul, smul_add]
    abel

  have hWeightLin : ∀ (T : ℕ × ℕ × ℕ) (w₁ w₂ : ℝ × ℝ × ℝ) (a b : ℝ) (v : ℕ),
      plTriWeight T (a • w₁ + b • w₂) v =
        a * plTriWeight T w₁ v + b * plTriWeight T w₂ v := by
    intro T w₁ w₂ a b v
    unfold plTriWeight
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    split_ifs <;> ring

  have he_T_props : ∀ (T : ℕ × ℕ × ℕ) (u : ℕ),
      List.Nodup [T.1, T.2.1, T.2.2] → u ∈ [T.1, T.2.1, T.2.2] →
      IsBarycentric3 (e_T T u) ∧
      plEvalTri X T (e_T T u) = X u ∧
      (∀ v : ℕ, plTriWeight T (e_T T u) v = if v = u then 1 else 0) := by
    intro ⟨x, y, z⟩ u hnd hu
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd hu
    rcases hu with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · unfold IsBarycentric3; dsimp [e_T]; simp [hnd.1.1, hnd.1.2]
      · unfold plEvalTri; dsimp [e_T]; simp [hnd.1.1, hnd.1.2]
      · intro v; unfold plTriWeight; dsimp [e_T]
        by_cases hv : v = u
        · subst hv; simp [hnd.1.1, hnd.1.2]
        · simp [hv, hnd.1.1, hnd.1.2]
    · refine ⟨?_, ?_, ?_⟩
      · unfold IsBarycentric3; dsimp [e_T]; simp [Ne.symm hnd.1.1, hnd.2.1]
      · unfold plEvalTri; dsimp [e_T]; simp [Ne.symm hnd.1.1, hnd.2.1]
      · intro v; unfold plTriWeight; dsimp [e_T]
        by_cases hv : v = u
        · subst hv; simp [Ne.symm hnd.1.1, hnd.2.1]
        · simp [hv, Ne.symm hnd.1.1, hnd.2.1]
    · refine ⟨?_, ?_, ?_⟩
      · unfold IsBarycentric3; dsimp [e_T]; simp [Ne.symm hnd.1.2, Ne.symm hnd.2.1]
      · unfold plEvalTri; dsimp [e_T]; simp [Ne.symm hnd.1.2, Ne.symm hnd.2.1]
      · intro v; unfold plTriWeight; dsimp [e_T]
        by_cases hv : v = u
        · subst hv; simp [Ne.symm hnd.1.2, Ne.symm hnd.2.1]
        · simp [hv, Ne.symm hnd.1.2, Ne.symm hnd.2.1]

  let α_edge : ℕ × ℕ → ℝ := fun e => (t_star - (X e.2).2) / ((X e.1).2 - (X e.2).2)
  let w_edge : ℕ × ℕ × ℕ → ℕ × ℕ → ℝ × ℝ × ℝ := fun T e =>
    α_edge e • e_T T e.1 + (1 - α_edge e) • e_T T e.2
  let w_seg : ℕ × ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℝ → ℝ × ℝ × ℝ := fun T e e' β =>
    (1 - β) • w_edge T e + β • w_edge T e'

  have hw_edge_props : ∀ (T : ℕ × ℕ × ℕ) (e : ℕ × ℕ),
      List.Nodup [T.1, T.2.1, T.2.2] →
      e.1 ∈ [T.1, T.2.1, T.2.2] → e.2 ∈ [T.1, T.2.1, T.2.2] →
      (X e.1).2 > t_star → t_star > (X e.2).2 →
      0 < α_edge e ∧ α_edge e < 1 ∧
      IsBarycentric3 (w_edge T e) ∧
      plEvalTri X T (w_edge T e) = (plLevelPt X t_star e, t_star) ∧
      (∀ v : ℕ, plTriWeight T (w_edge T e) v =
        α_edge e * (if v = e.1 then 1 else 0) + (1 - α_edge e) * (if v = e.2 then 1 else 0)) := by
    intro T e hnd he1 he2 hgt hlt
    have hden_pos : 0 < (X e.1).2 - (X e.2).2 := by linarith
    have hα0 : 0 < α_edge e := div_pos (by linarith) hden_pos
    have hα1 : α_edge e < 1 := (div_lt_one hden_pos).mpr (by linarith)
    obtain ⟨hb1, hev1, hwt1⟩ := he_T_props T e.1 hnd he1
    obtain ⟨hb2, hev2, hwt2⟩ := he_T_props T e.2 hnd he2
    refine ⟨hα0, hα1,
      hBaryConv _ _ _ _ hb1 hb2 (le_of_lt hα0) (by linarith) (by ring), ?_, ?_⟩
    · dsimp only [w_edge]
      rw [hEvalLin, hev1, hev2]
      apply Prod.ext
      · rfl
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        dsimp only [α_edge]
        field_simp [ne_of_gt hden_pos]
        ring
    · intro v
      dsimp only [w_edge]
      rw [hWeightLin, hwt1, hwt2]

  have hw_seg_props : ∀ (T : ℕ × ℕ × ℕ) (e e' : ℕ × ℕ) (β : ℝ),
      List.Nodup [T.1, T.2.1, T.2.2] →
      e.1 ∈ [T.1, T.2.1, T.2.2] → e.2 ∈ [T.1, T.2.1, T.2.2] →
      e'.1 ∈ [T.1, T.2.1, T.2.2] → e'.2 ∈ [T.1, T.2.1, T.2.2] →
      (X e.1).2 > t_star → t_star > (X e.2).2 →
      (X e'.1).2 > t_star → t_star > (X e'.2).2 →
      β ∈ Set.Icc (0 : ℝ) 1 →
      IsBarycentric3 (w_seg T e e' β) ∧
      plEvalTri X T (w_seg T e e' β) =
        ((1 - β) • plLevelPt X t_star e + β • plLevelPt X t_star e', t_star) ∧
      (∀ v : ℕ, plTriWeight T (w_seg T e e' β) v =
        (1 - β) * (α_edge e * (if v = e.1 then 1 else 0) +
                   (1 - α_edge e) * (if v = e.2 then 1 else 0)) +
        β * (α_edge e' * (if v = e'.1 then 1 else 0) +
             (1 - α_edge e') * (if v = e'.2 then 1 else 0))) := by
    intro T e e' β hnd he1 he2 he'1 he'2 hg1 hl1 hg2 hl2 hβ
    obtain ⟨_, _, hb_e, hev_e, hwt_e⟩ := hw_edge_props T e hnd he1 he2 hg1 hl1
    obtain ⟨_, _, hb_e', hev_e', hwt_e'⟩ := hw_edge_props T e' hnd he'1 he'2 hg2 hl2
    refine ⟨hBaryConv _ _ _ _ hb_e hb_e' (by linarith [hβ.2]) hβ.1 (by ring), ?_, ?_⟩
    · dsimp only [w_seg]
      rw [hEvalLin, hev_e, hev_e']
      apply Prod.ext
      · rfl
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    · intro v
      dsimp only [w_seg]
      rw [hWeightLin, hwt_e, hwt_e']

  have hEdgeMemVerts : ∀ (T : ℕ × ℕ × ℕ) (d : ℕ × ℕ),
      d ∈ triEdges T → d.1 ∈ [T.1, T.2.1, T.2.2] ∧ d.2 ∈ [T.1, T.2.1, T.2.2] := by
    intro ⟨a, b, c⟩ d hd
    dsimp only [triEdges] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp

  
  have hLinkSep : ∀ u ∈ hexPolarLink R v₀, δ_win < |(X u).2 - t_star| := by
    intro u hu
    obtain ⟨hu_V, hu_ne⟩ := hLinkVerts u hu
    by_cases hu_int : u < hexPolarNumIntVerts R
    · exact h_sep u hu_int hu_ne
    · have hz : (X u).2 = 0 := hBdy u (by omega) hu_V
      rw [hz, zero_sub, abs_neg, abs_of_pos (by dsimp [t_star]; linarith)]
      exact hδ_lt

  refine ⟨?_, ?_, ?_⟩

  
  
  
  · intro t_ref hCycsEq hRefEmb hPairs hCycStep
    let cycs := rawSliceEdgeCycles R X t_star
    let P_star := rawSlicePolys R X t_star
    let P_ref := rawSlicePolys R X t_ref

    have hPref_eq : P_ref = cycs.map (fun cyc => cyc.map (plLevelPt X t_ref)) := by
      dsimp only [P_ref, rawSlicePolys, cycs]; rw [← hCycsEq]

    have hCycsLenPos : 1 ≤ cycs.length := by
      have h1 := hRefEmb.1
      change 1 ≤ P_ref.length at h1
      rwa [hPref_eq, List.length_map] at h1

    have hCycLen3 : ∀ i : Fin cycs.length, 3 ≤ (cycs[i.val]'i.isLt).length := by
      intro i
      have hi_ref : i.val < P_ref.length := by rw [hPref_eq, List.length_map]; exact i.isLt
      have hQ_mem : P_ref[i.val]'hi_ref ∈ P_ref := List.getElem_mem hi_ref
      have hSimple := (hRefEmb.2.1 _ hQ_mem).1
      have hQ_eq : P_ref[i.val]'hi_ref = (cycs[i.val]'i.isLt).map (plLevelPt X t_ref) := by
        simp [hPref_eq]
      rwa [hQ_eq, List.length_map] at hSimple

    have hCycUnique : ∀ (i₁ i₂ : Fin cycs.length)
        (k₁ : ℕ) (hk₁ : k₁ < (cycs[i₁.val]'i₁.isLt).length)
        (k₂ : ℕ) (hk₂ : k₂ < (cycs[i₂.val]'i₂.isLt).length),
        (cycs[i₁.val]'i₁.isLt)[k₁]'hk₁ = (cycs[i₂.val]'i₂.isLt)[k₂]'hk₂ →
        i₁ = i₂ ∧ k₁ = k₂ := by
      intro i₁ i₂ k₁ hk₁ k₂ hk₂ hedge
      have hi₁_ref : i₁.val < P_ref.length := by rw [hPref_eq, List.length_map]; exact i₁.isLt
      have hi₂_ref : i₂.val < P_ref.length := by rw [hPref_eq, List.length_map]; exact i₂.isLt
      let Q₁ := P_ref[i₁.val]'hi₁_ref
      let Q₂ := P_ref[i₂.val]'hi₂_ref
      have hQ₁_eq : Q₁ = (cycs[i₁.val]'i₁.isLt).map (plLevelPt X t_ref) := by simp [Q₁, hPref_eq]
      have hQ₂_eq : Q₂ = (cycs[i₂.val]'i₂.isLt).map (plLevelPt X t_ref) := by simp [Q₂, hPref_eq]
      have hk₁_Q : k₁ < Q₁.length := by rw [hQ₁_eq, List.length_map]; exact hk₁
      have hk₂_Q : k₂ < Q₂.length := by rw [hQ₂_eq, List.length_map]; exact hk₂
      have hcur_eq : plCurve Q₁ (k₁ : ℝ) = plCurve Q₂ (k₂ : ℝ) := by
        rw [hCurveAtNat Q₁ k₁ hk₁_Q, hCurveAtNat Q₂ k₂ hk₂_Q]
        simp only [hQ₁_eq, hQ₂_eq, List.getElem_map, hedge]
      have hs₁_mem : (k₁ : ℝ) ∈ Set.Ico (0 : ℝ) (Q₁.length : ℝ) :=
        ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr hk₁_Q⟩
      have hs₂_mem : (k₂ : ℝ) ∈ Set.Ico (0 : ℝ) (Q₂.length : ℝ) :=
        ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr hk₂_Q⟩
      have hi_eq : i₁ = i₂ := by
        by_contra hne
        have hne_ref : (⟨i₁.val, hi₁_ref⟩ : Fin P_ref.length) ≠ ⟨i₂.val, hi₂_ref⟩ := by
          intro h
          have hv : (⟨i₁.val, hi₁_ref⟩ : Fin P_ref.length).val =
              (⟨i₂.val, hi₂_ref⟩ : Fin P_ref.length).val := congrArg Fin.val h
          exact hne (Fin.ext hv)
        have hdisj := hRefEmb.2.2 ⟨i₁.val, hi₁_ref⟩ ⟨i₂.val, hi₂_ref⟩ hne_ref
        exact Set.disjoint_left.mp hdisj ⟨(k₁ : ℝ), hs₁_mem, rfl⟩ ⟨(k₂ : ℝ), hs₂_mem, hcur_eq.symm⟩
      subst hi_eq
      have hSimple₁ := (hRefEmb.2.1 Q₁ (List.getElem_mem hi₁_ref)).2
      have hcast_eq : (k₁ : ℝ) = (k₂ : ℝ) := hSimple₁ (k₁ : ℝ) hs₁_mem (k₂ : ℝ) hs₂_mem hcur_eq
      exact ⟨rfl, Nat.cast_injective hcast_eq⟩

    have hTriCrossUniq : ∀ (T : ℕ × ℕ × ℕ) (d₁ d₂ : ℕ × ℕ),
        d₁ ∈ triEdges T → d₂ ∈ triEdges T →
        (((X d₁.1).2 > t_star ∧ t_star > (X d₁.2).2 ∧ (X d₂.1).2 > t_star ∧ t_star > (X d₂.2).2) ∨
         ((X d₁.2).2 > t_star ∧ t_star > (X d₁.1).2 ∧ (X d₂.2).2 > t_star ∧ t_star > (X d₂.1).2)) →
        d₁ = d₂ := by
      intro ⟨a, b, c⟩ d₁ d₂ hd₁ hd₂ hcross
      dsimp only [triEdges] at hd₁ hd₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd₁ hd₂
      rcases hd₁ with rfl | rfl | rfl <;> rcases hd₂ with rfl | rfl | rfl <;>
        rcases hcross with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        first | rfl | (exfalso; dsimp at h1 h2 h3 h4; linarith)

    have hSegAnatomy : ∀ (T : ℕ × ℕ × ℕ) (e e' : ℕ × ℕ),
        List.Nodup [T.1, T.2.1, T.2.2] →
        e ∈ triEdges T → (e'.2, e'.1) ∈ triEdges T →
        (X e.1).2 > t_star → t_star > (X e.2).2 →
        (X e'.1).2 > t_star → t_star > (X e'.2).2 →
        ∃ (z : ℕ) (γ : ℝ),
          0 < γ ∧
          z ≠ e.1 ∧ z ≠ e.2 ∧ e.1 ≠ e.2 ∧
          (∀ v : ℕ, v ∈ [T.1, T.2.1, T.2.2] ↔ (v = e.1 ∨ v = e.2 ∨ v = z)) ∧
          (∀ v : ℕ, 0 < plTriWeight T (w_seg T e e' 0) v ↔ (v = e.1 ∨ v = e.2)) ∧
          (∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ v : ℕ,
            0 < plTriWeight T (w_seg T e e' β) v ↔ v ∈ [T.1, T.2.1, T.2.2]) ∧
          (∀ β ∈ Set.Ico (0 : ℝ) 1, plTriWeight T (w_seg T e e' β) z = β * γ) := by
      intro ⟨a, b, c⟩ e e' hnd he he' hg1 hl1 hg2 hl2
      have he_m := hEdgeMemVerts (a, b, c) e he
      have he'_rev := hEdgeMemVerts (a, b, c) (e'.2, e'.1) he'
      obtain ⟨hα0, hα1, _⟩ := hw_edge_props (a, b, c) e hnd he_m.1 he_m.2 hg1 hl1
      obtain ⟨hα'0, hα'1, _⟩ := hw_edge_props (a, b, c) e' hnd he'_rev.2 he'_rev.1 hg2 hl2
      have hwt_all : ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ v : ℕ,
          plTriWeight (a, b, c) (w_seg (a, b, c) e e' β) v =
            (1 - β) * (α_edge e * (if v = e.1 then 1 else 0) +
                       (1 - α_edge e) * (if v = e.2 then 1 else 0)) +
            β * (α_edge e' * (if v = e'.1 then 1 else 0) +
                 (1 - α_edge e') * (if v = e'.2 then 1 else 0)) :=
        fun β hβ => (hw_seg_props (a, b, c) e e' β hnd he_m.1 he_m.2 he'_rev.2 he'_rev.1 hg1 hl1 hg2 hl2 hβ).2.2
      have hCaseHelper : ∀ (z : ℕ),
          z ≠ e.1 → z ≠ e.2 → e.1 ≠ e.2 →
          (∀ v : ℕ, v ∈ [a, b, c] ↔ (v = e.1 ∨ v = e.2 ∨ v = z)) →
          (e' = (z, e.2) ∨ e' = (e.1, z)) →
          ∃ (z₀ : ℕ) (γ : ℝ),
            0 < γ ∧ z₀ ≠ e.1 ∧ z₀ ≠ e.2 ∧ e.1 ≠ e.2 ∧
            (∀ v : ℕ, v ∈ [a, b, c] ↔ (v = e.1 ∨ v = e.2 ∨ v = z₀)) ∧
            (∀ v : ℕ, 0 < plTriWeight (a, b, c) (w_seg (a, b, c) e e' 0) v ↔ (v = e.1 ∨ v = e.2)) ∧
            (∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ v : ℕ,
              0 < plTriWeight (a, b, c) (w_seg (a, b, c) e e' β) v ↔ v ∈ [a, b, c]) ∧
            (∀ β ∈ Set.Ico (0 : ℝ) 1, plTriWeight (a, b, c) (w_seg (a, b, c) e e' β) z₀ = β * γ) := by
        intro z hze1 hze2 he12 hv_iff he'_cases
        have hwt0 : ∀ v : ℕ, 0 < plTriWeight (a, b, c) (w_seg (a, b, c) e e' 0) v ↔ (v = e.1 ∨ v = e.2) := by
          intro v
          rw [hwt_all 0 ⟨le_rfl, zero_le_one⟩ v]
          by_cases hv1 : v = e.1
          · subst hv1; simp [he12, hα0]
          · by_cases hv2 : v = e.2
            · subst hv2; simp [hv1]; linarith
            · simp [hv1, hv2]
        rcases he'_cases with he'_eq | he'_eq
        · rcases Prod.mk.inj he'_eq with ⟨he'1, he'2⟩
          refine ⟨z, α_edge e', hα'0, hze1, hze2, he12, hv_iff, hwt0, ?_, ?_⟩
          · intro β hβ v
            rw [hv_iff, hwt_all β ⟨le_of_lt hβ.1, le_of_lt hβ.2⟩ v, he'1, he'2]
            by_cases hv1 : v = e.1
            · subst hv1
              have hpos : 0 < (1 - β) * α_edge e := mul_pos (by linarith [hβ.2]) hα0
              simp [he12, Ne.symm hze1, hpos]
            · by_cases hv2 : v = e.2
              · subst hv2
                have hpos : 0 < (1 - β) * (1 - α_edge e) + β * (1 - α_edge e') :=
                  add_pos (mul_pos (by linarith [hβ.2]) (by linarith))
                          (mul_pos hβ.1 (by linarith))
                simp [hv1, Ne.symm hze2, hpos]
              · by_cases hvz : v = z
                · subst hvz
                  have hpos : 0 < β * α_edge e' := mul_pos hβ.1 hα'0
                  simp [hze1, hze2, hpos]
                · simp [hv1, hv2, hvz]
          · intro β hβ
            rw [hwt_all β ⟨hβ.1, le_of_lt hβ.2⟩ z, he'1, he'2]
            simp [hze1, hze2]
        · rcases Prod.mk.inj he'_eq with ⟨he'1, he'2⟩
          refine ⟨z, 1 - α_edge e', by linarith, hze1, hze2, he12, hv_iff, hwt0, ?_, ?_⟩
          · intro β hβ v
            rw [hv_iff, hwt_all β ⟨le_of_lt hβ.1, le_of_lt hβ.2⟩ v, he'1, he'2]
            by_cases hv1 : v = e.1
            · subst hv1
              have hpos : 0 < (1 - β) * α_edge e + β * α_edge e' :=
                add_pos (mul_pos (by linarith [hβ.2]) hα0) (mul_pos hβ.1 hα'0)
              simp [he12, Ne.symm hze1, hpos]
            · by_cases hv2 : v = e.2
              · subst hv2
                have hpos : 0 < (1 - β) * (1 - α_edge e) :=
                  mul_pos (by linarith [hβ.2]) (by linarith)
                simp [hv1, Ne.symm hze2, hpos]
              · by_cases hvz : v = z
                · subst hvz
                  have hpos : 0 < β * (1 - α_edge e') := mul_pos hβ.1 (by linarith)
                  simp [hze1, hze2, hpos]
                · simp [hv1, hv2, hvz]
          · intro β hβ
            rw [hwt_all β ⟨hβ.1, le_of_lt hβ.2⟩ z, he'1, he'2]
            simp [hze1, hze2]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      dsimp only [triEdges] at he he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
      rcases he with rfl | rfl | rfl <;> rcases he' with he'1 | he'2 | he'3
      · exfalso; have := congrArg Prod.fst he'1; dsimp at this hg1 hl2; rw [this] at hl2; linarith
      · exact hCaseHelper c (Ne.symm hnd.1.2) (Ne.symm hnd.2.1) hnd.1.1
          (fun v => by simp)
          (Or.inl (Prod.ext (congrArg Prod.snd he'2) (congrArg Prod.fst he'2)))
      · exact hCaseHelper c (Ne.symm hnd.1.2) (Ne.symm hnd.2.1) hnd.1.1
          (fun v => by simp)
          (Or.inr (Prod.ext (congrArg Prod.snd he'3) (congrArg Prod.fst he'3)))
      · exact hCaseHelper a hnd.1.1 hnd.1.2 hnd.2.1
          (fun v => by simp; tauto)
          (Or.inr (Prod.ext (congrArg Prod.snd he'1) (congrArg Prod.fst he'1)))
      · exfalso; have := congrArg Prod.fst he'2; dsimp at this hg1 hl2; rw [this] at hl2; linarith
      · exact hCaseHelper a hnd.1.1 hnd.1.2 hnd.2.1
          (fun v => by simp; tauto)
          (Or.inl (Prod.ext (congrArg Prod.snd he'3) (congrArg Prod.fst he'3)))
      · exact hCaseHelper b hnd.2.1 (Ne.symm hnd.1.1) (Ne.symm hnd.1.2)
          (fun v => by simp; tauto)
          (Or.inl (Prod.ext (congrArg Prod.snd he'1) (congrArg Prod.fst he'1)))
      · exact hCaseHelper b hnd.2.1 (Ne.symm hnd.1.1) (Ne.symm hnd.1.2)
          (fun v => by simp; tauto)
          (Or.inr (Prod.ext (congrArg Prod.snd he'2) (congrArg Prod.fst he'2)))
      · exfalso; have := congrArg Prod.fst he'3; dsimp at this hg1 hl2; rw [this] at hl2; linarith

    have hSegInj : ∀ (T₁ T₂ : ℕ × ℕ × ℕ) (e₁ e'₁ e₂ e'₂ : ℕ × ℕ) (β₁ β₂ : ℝ),
        T₁ ∈ hexPolarTriangles R → T₂ ∈ hexPolarTriangles R →
        e₁ ∈ triEdges T₁ → (e'₁.2, e'₁.1) ∈ triEdges T₁ →
        (X e₁.1).2 > t_star → t_star > (X e₁.2).2 →
        (X e'₁.1).2 > t_star → t_star > (X e'₁.2).2 →
        e₂ ∈ triEdges T₂ → (e'₂.2, e'₂.1) ∈ triEdges T₂ →
        (X e₂.1).2 > t_star → t_star > (X e₂.2).2 →
        (X e'₂.1).2 > t_star → t_star > (X e'₂.2).2 →
        β₁ ∈ Set.Ico (0 : ℝ) 1 → β₂ ∈ Set.Ico (0 : ℝ) 1 →
        (1 - β₁) • plLevelPt X t_star e₁ + β₁ • plLevelPt X t_star e'₁ =
          (1 - β₂) • plLevelPt X t_star e₂ + β₂ • plLevelPt X t_star e'₂ →
        e₁ = e₂ ∧ β₁ = β₂ := by
      intro T₁ T₂ e₁ e'₁ e₂ e'₂ β₁ β₂ hT₁ hT₂ he₁ he'₁ hg1 hl1 hg'1 hl'1
        he₂ he'₂ hg2 hl2 hg'2 hl'2 hβ₁ hβ₂ hpt_eq
      have hnd₁ := hTriNd T₁ hT₁
      have hnd₂ := hTriNd T₂ hT₂
      have hm1 := hEdgeMemVerts T₁ e₁ he₁
      have hm'1 := hEdgeMemVerts T₁ (e'₁.2, e'₁.1) he'₁
      have hm2 := hEdgeMemVerts T₂ e₂ he₂
      have hm'2 := hEdgeMemVerts T₂ (e'₂.2, e'₂.1) he'₂
      obtain ⟨hb₁, hev₁, _⟩ := hw_seg_props T₁ e₁ e'₁ β₁ hnd₁ hm1.1 hm1.2 hm'1.2 hm'1.1
        hg1 hl1 hg'1 hl'1 ⟨hβ₁.1, le_of_lt hβ₁.2⟩
      obtain ⟨hb₂, hev₂, _⟩ := hw_seg_props T₂ e₂ e'₂ β₂ hnd₂ hm2.1 hm2.2 hm'2.2 hm'2.1
        hg2 hl2 hg'2 hl'2 ⟨hβ₂.1, le_of_lt hβ₂.2⟩
      have heval_eq : plEvalTri X T₁ (w_seg T₁ e₁ e'₁ β₁) = plEvalTri X T₂ (w_seg T₂ e₂ e'₂ β₂) := by
        rw [hev₁, hev₂, hpt_eq]
      have hW := hInj4 T₁ hT₁ _ hb₁ T₂ hT₂ _ hb₂ heval_eq
      obtain ⟨z₁, γ₁, hγ₁, hze1_1, hze2_1, he12_1, hv_iff₁, hwt0_1, hwtI_1, hwtz_1⟩ :=
        hSegAnatomy T₁ e₁ e'₁ hnd₁ he₁ he'₁ hg1 hl1 hg'1 hl'1
      obtain ⟨z₂, γ₂, hγ₂, hze1_2, hze2_2, he12_2, hv_iff₂, hwt0_2, hwtI_2, _⟩ :=
        hSegAnatomy T₂ e₂ e'₂ hnd₂ he₂ he'₂ hg2 hl2 hg'2 hl'2
      rcases eq_or_lt_of_le hβ₁.1 with hβ₁0 | hβ₁_pos <;>
        rcases eq_or_lt_of_le hβ₂.1 with hβ₂0 | hβ₂_pos
      · subst hβ₁0 hβ₂0
        have hsupp : ∀ v : ℕ, (v = e₁.1 ∨ v = e₁.2) ↔ (v = e₂.1 ∨ v = e₂.2) := by
          intro v; rw [← hwt0_1 v, ← hwt0_2 v, hW v]
        have h1_in := (hsupp e₁.1).mp (Or.inl rfl)
        have h2_in := (hsupp e₁.2).mp (Or.inr rfl)
        have he1_eq : e₁.1 = e₂.1 := by
          rcases h1_in with h | h
          · exact h
          · exfalso; rw [h] at hg1; linarith
        have he2_eq : e₁.2 = e₂.2 := by
          rcases h2_in with h | h
          · exfalso; rw [h] at hl1; linarith
          · exact h
        exact ⟨Prod.ext he1_eq he2_eq, rfl⟩
      · subst hβ₁0
        exfalso
        have hsub : ∀ v : ℕ, v ∈ [T₂.1, T₂.2.1, T₂.2.2] → (v = e₁.1 ∨ v = e₁.2) := by
          intro v hv
          rw [← hwt0_1 v, hW v]
          exact (hwtI_2 β₂ ⟨hβ₂_pos, hβ₂.2⟩ v).mpr hv
        have hc1 := hsub e₂.1 ((hv_iff₂ e₂.1).mpr (Or.inl rfl))
        have hc2 := hsub e₂.2 ((hv_iff₂ e₂.2).mpr (Or.inr (Or.inl rfl)))
        have hc3 := hsub z₂ ((hv_iff₂ z₂).mpr (Or.inr (Or.inr rfl)))
        omega
      · subst hβ₂0
        exfalso
        have hsub : ∀ v : ℕ, v ∈ [T₁.1, T₁.2.1, T₁.2.2] → (v = e₂.1 ∨ v = e₂.2) := by
          intro v hv
          rw [← hwt0_2 v, ← hW v]
          exact (hwtI_1 β₁ ⟨hβ₁_pos, hβ₁.2⟩ v).mpr hv
        have hc1 := hsub e₁.1 ((hv_iff₁ e₁.1).mpr (Or.inl rfl))
        have hc2 := hsub e₁.2 ((hv_iff₁ e₁.2).mpr (Or.inr (Or.inl rfl)))
        have hc3 := hsub z₁ ((hv_iff₁ z₁).mpr (Or.inr (Or.inr rfl)))
        omega
      · have hT_iff : ∀ v : ℕ, v ∈ [T₁.1, T₁.2.1, T₁.2.2] ↔ v ∈ [T₂.1, T₂.2.1, T₂.2.2] := by
          intro v
          rw [← hwtI_1 β₁ ⟨hβ₁_pos, hβ₁.2⟩ v, ← hwtI_2 β₂ ⟨hβ₂_pos, hβ₂.2⟩ v, hW v]
        have hTeq : T₁ = T₂ := hTriEq T₁ hT₁ T₂ hT₂ hT_iff
        subst hTeq
        have he_eq : e₁ = e₂ :=
          hTriCrossUniq T₁ e₁ e₂ he₁ he₂ (Or.inl ⟨hg1, hl1, hg2, hl2⟩)
        have he'_rev_eq : (e'₁.2, e'₁.1) = (e'₂.2, e'₂.1) :=
          hTriCrossUniq T₁ (e'₁.2, e'₁.1) (e'₂.2, e'₂.1) he'₁ he'₂ (Or.inr ⟨hg'1, hl'1, hg'2, hl'2⟩)
        have he'_eq : e'₁ = e'₂ :=
          Prod.ext (congrArg Prod.snd he'_rev_eq) (congrArg Prod.fst he'_rev_eq)
        subst he_eq he'_eq
        have hz_eq := hW z₁
        rw [hwtz_1 β₁ hβ₁, hwtz_1 β₂ hβ₂] at hz_eq
        exact ⟨rfl, mul_right_cancel₀ (ne_of_gt hγ₁) hz_eq⟩

    have hPstar_len : P_star.length = cycs.length := by
      dsimp only [P_star, rawSlicePolys, cycs]; exact List.length_map _

    have hJointInj : ∀ (i₁ i₂ : Fin P_star.length) (s₁ s₂ : ℝ),
        s₁ ∈ Set.Ico (0 : ℝ) ((P_star[i₁.val]'i₁.isLt).length : ℝ) →
        s₂ ∈ Set.Ico (0 : ℝ) ((P_star[i₂.val]'i₂.isLt).length : ℝ) →
        plCurve (P_star[i₁.val]'i₁.isLt) s₁ = plCurve (P_star[i₂.val]'i₂.isLt) s₂ →
        i₁ = i₂ ∧ s₁ = s₂ := by
      intro i₁ i₂ s₁ s₂ hs₁ hs₂ hcur_eq
      have hi₁_c : i₁.val < cycs.length := by have := i₁.isLt; omega
      have hi₂_c : i₂.val < cycs.length := by have := i₂.isLt; omega
      let cyc₁ := cycs[i₁.val]'hi₁_c
      let cyc₂ := cycs[i₂.val]'hi₂_c
      have hP₁_eq : P_star[i₁.val]'i₁.isLt = cyc₁.map (plLevelPt X t_star) := by
        simp [P_star, rawSlicePolys, cycs, cyc₁]
      have hP₂_eq : P_star[i₂.val]'i₂.isLt = cyc₂.map (plLevelPt X t_star) := by
        simp [P_star, rawSlicePolys, cycs, cyc₂]
      have h3_1 : 3 ≤ cyc₁.length := hCycLen3 ⟨i₁.val, hi₁_c⟩
      have h3_2 : 3 ≤ cyc₂.length := hCycLen3 ⟨i₂.val, hi₂_c⟩
      have hlen1_pos : 0 < (P_star[i₁.val]'i₁.isLt).length := by
        rw [hP₁_eq, List.length_map]; omega
      have hlen2_pos : 0 < (P_star[i₂.val]'i₂.isLt).length := by
        rw [hP₂_eq, List.length_map]; omega
      obtain ⟨k₁, hk₁_P, β₁, hβ₁, hs₁_eq, hcur₁⟩ :=
        hCurveDecomp _ hlen1_pos s₁ hs₁
      obtain ⟨k₂, hk₂_P, β₂, hβ₂, hs₂_eq, hcur₂⟩ :=
        hCurveDecomp _ hlen2_pos s₂ hs₂
      have hk₁ : k₁ < cyc₁.length := by rwa [hP₁_eq, List.length_map] at hk₁_P
      have hk₂ : k₂ < cyc₂.length := by rwa [hP₂_eq, List.length_map] at hk₂_P
      have hk'₁ : (k₁ + 1) % cyc₁.length < cyc₁.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁)
      have hk'₂ : (k₂ + 1) % cyc₂.length < cyc₂.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂)
      let e₁ := cyc₁[k₁]'hk₁
      let e'₁ := cyc₁[(k₁ + 1) % cyc₁.length]'hk'₁
      let e₂ := cyc₂[k₂]'hk₂
      let e'₂ := cyc₂[(k₂ + 1) % cyc₂.length]'hk'₂
      have hp₁_mem : (e₁, e'₁) ∈ activeTransitionPairs R X t_star := by
        have h := hCycStep cyc₁ (List.getElem_mem hi₁_c) k₁ hk₁
        rwa [List.getD_eq_getElem _ (0, 0) hk₁, List.getD_eq_getElem _ (0, 0) hk'₁] at h
      have hp₂_mem : (e₂, e'₂) ∈ activeTransitionPairs R X t_star := by
        have h := hCycStep cyc₂ (List.getElem_mem hi₂_c) k₂ hk₂
        rwa [List.getD_eq_getElem _ (0, 0) hk₂, List.getD_eq_getElem _ (0, 0) hk'₂] at h
      obtain ⟨T₁, hT₁, _, he₁_in, he'₁_in, hg1, hl1, hg'1, hl'1⟩ := hPairs _ hp₁_mem
      obtain ⟨T₂, hT₂, _, he₂_in, he'₂_in, hg2, hl2, hg'2, hl'2⟩ := hPairs _ hp₂_mem
      have hseg_eq : (1 - β₁) • plLevelPt X t_star e₁ + β₁ • plLevelPt X t_star e'₁ =
          (1 - β₂) • plLevelPt X t_star e₂ + β₂ • plLevelPt X t_star e'₂ := by
        rw [hcur₁, hcur₂] at hcur_eq
        simpa [hP₁_eq, hP₂_eq, e₁, e'₁, e₂, e'₂] using hcur_eq
      obtain ⟨he_eq, hβ_eq⟩ := hSegInj T₁ T₂ e₁ e'₁ e₂ e'₂ β₁ β₂
        hT₁ hT₂ he₁_in he'₁_in hg1 hl1 hg'1 hl'1 he₂_in he'₂_in hg2 hl2 hg'2 hl'2 hβ₁ hβ₂ hseg_eq
      obtain ⟨hi_c_eq, hk_eq⟩ := hCycUnique ⟨i₁.val, hi₁_c⟩ ⟨i₂.val, hi₂_c⟩ k₁ hk₁ k₂ hk₂ he_eq
      have hi_val_eq : (⟨i₁.val, hi₁_c⟩ : Fin cycs.length).val =
          (⟨i₂.val, hi₂_c⟩ : Fin cycs.length).val := congrArg Fin.val hi_c_eq
      have hi_eq : i₁ = i₂ := Fin.ext hi_val_eq
      rw [hs₁_eq, hs₂_eq, hk_eq, hβ_eq]
      exact ⟨hi_eq, rfl⟩

    have hEmb_star : IsEmbeddedPolygonalLink P_star := by
      refine ⟨by omega, ?_, ?_⟩
      · intro P hP
        rw [List.mem_iff_getElem] at hP
        rcases hP with ⟨i, hi, rfl⟩
        have hi_c : i < cycs.length := by omega
        refine ⟨?_, ?_⟩
        · have h3 : 3 ≤ (cycs[i]'hi_c).length := hCycLen3 ⟨i, hi_c⟩
          have hlen_eq : (P_star[i]'hi).length = (cycs[i]'hi_c).length := by
            simp [P_star, rawSlicePolys, cycs]
          omega
        · intro s₁ hs₁ s₂ hs₂ hcur
          exact (hJointInj ⟨i, hi⟩ ⟨i, hi⟩ s₁ s₂ hs₁ hs₂ hcur).2
      · intro i j hij
        rw [Set.disjoint_left]
        rintro x ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
        exact hij (hJointInj i j s₁ s₂ hs₁ hs₂ heq.symm).1

    
    have hListSegClear : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ)),
        (∀ seg ∈ L, ∀ q ∈ segment ℝ seg.1 seg.2, q ≠ p_star) →
        ∃ d : ℝ, 0 < d ∧ ∀ seg ∈ L, ∀ q ∈ segment ℝ seg.1 seg.2, d ≤ dist q p_star := by
      intro L
      induction L with
      | nil =>
          intro _
          exact ⟨1, zero_lt_one, fun _ h => False.elim (List.not_mem_nil h)⟩
      | cons hd tl ih =>
          intro hAvoid
          have hSegCompact : IsCompact (segment ℝ hd.1 hd.2) := by
            rw [segment_eq_image ℝ hd.1 hd.2]
            exact isCompact_Icc.image
              (((continuous_const.sub continuous_id).smul continuous_const).add
                (continuous_id.smul continuous_const))
          have hSegNe : (segment ℝ hd.1 hd.2).Nonempty :=
            ⟨hd.1, left_mem_segment ℝ hd.1 hd.2⟩
          have hDistCont : ContinuousOn (fun q : ℝ × ℝ => dist q p_star) (segment ℝ hd.1 hd.2) :=
            (continuous_id.dist continuous_const).continuousOn
          obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hSegCompact.exists_isMinOn hSegNe hDistCont
          rw [isMinOn_iff] at hq₀_min
          have hd₁_pos : 0 < dist q₀ p_star :=
            dist_pos.mpr (hAvoid hd List.mem_cons_self q₀ hq₀_mem)
          obtain ⟨d₂, hd₂_pos, hd₂_le⟩ :=
            ih (fun seg hseg => hAvoid seg (List.mem_cons_of_mem _ hseg))
          refine ⟨min (dist q₀ p_star) d₂, lt_min hd₁_pos hd₂_pos, ?_⟩
          intro seg hseg q hq
          rw [List.mem_cons] at hseg
          rcases hseg with rfl | htl
          · exact le_trans (min_le_left _ _) (hq₀_min q hq)
          · exact le_trans (min_le_right _ _) (hd₂_le seg htl q hq)

    let segs2D : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
      cycs.flatMap (fun cyc =>
        (List.range cyc.length).map (fun k =>
          (projXY (plLevelPt X t_star (cyc.getD k (0, 0))),
           projXY (plLevelPt X t_star (cyc.getD ((k + 1) % cyc.length) (0, 0))))))

    have hSegsAvoid : ∀ seg ∈ segs2D, ∀ q ∈ segment ℝ seg.1 seg.2, q ≠ p_star := by
      intro seg hseg q hq
      dsimp only [segs2D] at hseg
      rw [List.mem_flatMap] at hseg
      rcases hseg with ⟨cyc, hcyc, hseg_c⟩
      rw [List.mem_map] at hseg_c
      rcases hseg_c with ⟨k, hk_r, rfl⟩
      have hk : k < cyc.length := List.mem_range.mp hk_r
      let e_k := cyc.getD k (0, 0)
      let e'_k := cyc.getD ((k + 1) % cyc.length) (0, 0)
      obtain ⟨T, hT, hv₀_not, he_in, he'_in, hg1, hl1, hg2, hl2⟩ :=
        hPairs (e_k, e'_k) (hCycStep cyc hcyc k hk)
      have hm1 := hEdgeMemVerts T e_k he_in
      have hm2 := hEdgeMemVerts T (e'_k.2, e'_k.1) he'_in
      rw [segment_eq_image ℝ] at hq
      rcases hq with ⟨β, hβ, rfl⟩
      obtain ⟨hbary, heval, _⟩ := hw_seg_props T e_k e'_k β (hTriNd T hT)
        hm1.1 hm1.2 hm2.2 hm2.1 hg1 hl1 hg2 hl2 hβ
      have hproj_eq : (1 - β) • projXY (plLevelPt X t_star e_k) +
          β • projXY (plLevelPt X t_star e'_k) =
          projXY (plEvalTri X T (w_seg T e_k e'_k β)).1 := by
        rw [heval, ← hProjLin]
      dsimp only
      change (1 - β) • projXY (plLevelPt X t_star e_k) +
        β • projXY (plLevelPt X t_star e'_k) ≠ p_star
      rw [hproj_eq]
      have hsnd_eq : (plEvalTri X T (w_seg T e_k e'_k β)).2 = t_star := by
        rw [heval]
      exact hNonStarAvoid T hT hv₀_not (w_seg T e_k e'_k β) hbary hsnd_eq

    obtain ⟨d_min, hd_min_pos, hd_min_le⟩ := hListSegClear segs2D hSegsAvoid
    refine ⟨hEmb_star, d_min / 4, by linarith, ?_⟩
    intro P hP x hx
    dsimp only [P_star, rawSlicePolys] at hP
    rw [List.mem_map] at hP
    rcases hP with ⟨cyc, hcyc, rfl⟩
    rcases hx with ⟨s, hs, rfl⟩
    have hlen_pos : 0 < (cyc.map (plLevelPt X t_star)).length := by
      have : (0 : ℝ) < ((cyc.map (plLevelPt X t_star)).length : ℝ) := lt_of_le_of_lt hs.1 hs.2
      exact Nat.cast_pos.mp this
    obtain ⟨k, hk_map, β, hβ, _, hcur_eq⟩ := hCurveDecomp _ hlen_pos s hs
    have hk : k < cyc.length := by rwa [List.length_map] at hk_map
    have hk' : (k + 1) % cyc.length < cyc.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk)
    let seg : (ℝ × ℝ) × (ℝ × ℝ) :=
      (projXY (plLevelPt X t_star (cyc.getD k (0, 0))),
       projXY (plLevelPt X t_star (cyc.getD ((k + 1) % cyc.length) (0, 0))))
    have hseg_mem : seg ∈ segs2D := by
      dsimp only [segs2D]
      rw [List.mem_flatMap]
      exact ⟨cyc, hcyc, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩
    have hproj_mem : projXY (plCurve (cyc.map (plLevelPt X t_star)) s) ∈ segment ℝ seg.1 seg.2 := by
      rw [segment_eq_image ℝ]
      refine ⟨β, ⟨hβ.1, le_of_lt hβ.2⟩, ?_⟩
      rw [hcur_eq, hProjLin]
      simp only [seg, List.length_map, List.getElem_map,
        List.getD_eq_getElem cyc (0, 0) hk, List.getD_eq_getElem cyc (0, 0) hk']
    have hle := hd_min_le seg hseg_mem _ hproj_mem
    linarith

  
  
  
  · intro r_target hr_target
    let lk := hexPolarLink R v₀
    let M_star : ℝ := (lk.map (fun u => ‖(X u).1 - (X v₀).1‖)).foldr max 1
    have hM_ge1 : 1 ≤ M_star := by
      dsimp only [M_star]
      suffices ∀ L : List ℝ, 1 ≤ L.foldr max 1 from this _
      intro L
      induction L with
      | nil => exact le_rfl
      | cons hd tl ih => exact le_trans ih (le_max_right hd _)
    have hM_pos : 0 < M_star := lt_of_lt_of_le zero_lt_one hM_ge1
    have hM_le : ∀ u ∈ lk, ‖(X u).1 - (X v₀).1‖ ≤ M_star := by
      intro u hu
      dsimp only [M_star]
      suffices ∀ L : List ℕ, u ∈ L →
          ‖(X u).1 - (X v₀).1‖ ≤ (L.map (fun w => ‖(X w).1 - (X v₀).1‖)).foldr max 1 from this lk hu
      intro L hmem
      induction L with
      | nil => cases hmem
      | cons hd tl ih =>
          rw [List.mem_cons] at hmem
          rcases hmem with rfl | htl
          · exact le_max_left _ _
          · exact le_trans (ih htl) (le_max_right _ _)
    let η_star : ℝ := δ_win * r_target / M_star
    have hη_star_pos : 0 < η_star := div_pos (mul_pos hδ_pos hr_target) hM_pos
    refine ⟨η_star, hη_star_pos, ?_⟩
    intro η hη u hu
    have hη_pos : 0 < η := hη.1
    have hη_lt : η < η_star := lt_of_lt_of_le hη.2 (min_le_right _ _)
    have hSep : δ_win < |(X u).2 - t_star| := hLinkSep u hu
    have hAbsPos : 0 < |(X u).2 - t_star| := lt_trans hδ_pos hSep
    have hDen2 : t_star - (X u).2 ≠ 0 :=
      sub_ne_zero.mpr (fun h => by rw [← h, sub_self, abs_zero] at hAbsPos; linarith)
    have hSpokeBound : (η / |(X u).2 - t_star|) * ‖(X u).1 - (X v₀).1‖ < r_target := by
      have h1 : η / |(X u).2 - t_star| ≤ η / δ_win :=
        div_le_div_of_nonneg_left (le_of_lt hη_pos) hδ_pos (le_of_lt hSep)
      have h2 : (η / |(X u).2 - t_star|) * ‖(X u).1 - (X v₀).1‖ ≤ (η / δ_win) * M_star :=
        mul_le_mul h1 (hM_le u hu) (norm_nonneg _) (div_nonneg (le_of_lt hη_pos) (le_of_lt hδ_pos))
      have h3 : η * M_star < δ_win * r_target := by
        have hmul := mul_lt_mul_of_pos_right hη_lt hM_pos
        dsimp only [η_star] at hmul
        rwa [div_mul_cancel₀ _ (ne_of_gt hM_pos)] at hmul
      have h4 : (η / δ_win) * M_star * δ_win = η * M_star := by
        field_simp [ne_of_gt hδ_pos]
      have h5 : (η / δ_win) * M_star < r_target := by nlinarith
      exact lt_of_le_of_lt h2 h5
    have hDiffPlus : plLevelPt X (t_star + η) (u, v₀) - (X v₀).1 =
        (η / ((X u).2 - t_star)) • ((X u).1 - (X v₀).1) := by
      unfold plLevelPt
      dsimp only [t_star]
      have hsub : (X v₀).2 + η - (X v₀).2 = η := by ring
      rw [hsub]
      simp only [sub_smul, one_smul, smul_sub]
      abel
    have hDiffMinus : plLevelPt X (t_star - η) (v₀, u) - (X v₀).1 =
        (η / (t_star - (X u).2)) • ((X u).1 - (X v₀).1) := by
      unfold plLevelPt
      dsimp only [t_star]
      set α : ℝ := ((X v₀).2 - η - (X u).2) / ((X v₀).2 - (X u).2)
      have hDen2' : (X v₀).2 - (X u).2 ≠ 0 := hDen2
      have h1sub : 1 - α = η / ((X v₀).2 - (X u).2) := by
        dsimp only [α]
        field_simp [hDen2']
        ring
      calc (α • (X v₀).1 + (1 - α) • (X u).1) - (X v₀).1
          = (1 - α) • ((X u).1 - (X v₀).1) := by
              simp only [sub_smul, one_smul, smul_sub]; abel
        _ = (η / ((X v₀).2 - (X u).2)) • ((X u).1 - (X v₀).1) := by rw [h1sub]
    refine ⟨?_, ?_⟩
    · apply lt_of_le_of_lt (hDistProjLe _ _)
      rw [hDiffPlus, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hη_pos]
      exact hSpokeBound
    · apply lt_of_le_of_lt (hDistProjLe _ _)
      rw [hDiffMinus, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hη_pos, abs_sub_comm]
      exact hSpokeBound

  
  
  
  · intro η hη k₀ hk₀
    let lk := hexPolarLink R v₀
    let γ : ℕ → ℝ := fun u => η / |(X u).2 - t_star|
    have hγ_bounds : ∀ u ∈ lk, 0 < γ u ∧ γ u < 1 := by
      intro u hu
      have hSep := hLinkSep u hu
      have hAbsPos : 0 < |(X u).2 - t_star| := lt_trans hδ_pos hSep
      exact ⟨div_pos hη.1 hAbsPos, (div_lt_one hAbsPos).mpr (lt_trans hη.2 hSep)⟩

    have hLkGetMem : ∀ r < 6, lk.getD r 0 ∈ lk := by
      intro r hr
      have hr_len : r < lk.length := by rw [hLink.1]; exact hr
      rw [List.getD_eq_getElem lk 0 hr_len]
      exact List.getElem_mem hr_len

    have hLkGetInj : ∀ r₁ < 6, ∀ r₂ < 6, lk.getD r₁ 0 = lk.getD r₂ 0 → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < lk.length := by rw [hLink.1]; exact hr₁
      have h2 : r₂ < lk.length := by rw [hLink.1]; exact hr₂
      rw [List.getD_eq_getElem lk 0 h1, List.getD_eq_getElem lk 0 h2] at heq
      exact (List.Nodup.getElem_inj_iff hLink.2).mp heq

    have hSpokePolyInj : ∀ (a : ℕ → ℕ) (C : List R3),
        C.length = 6 →
        (∀ m < 6, a m ∈ lk) →
        (∀ m₁ < 6, ∀ m₂ < 6, a m₁ = a m₂ → m₁ = m₂) →
        (∀ m < 6, ∃ T ∈ hexPolarTriangles R,
          v₀ ∈ [T.1, T.2.1, T.2.2] ∧
          a m ∈ [T.1, T.2.1, T.2.2] ∧
          a ((m + 1) % 6) ∈ [T.1, T.2.1, T.2.2]) →
        (∀ m (hm : m < C.length),
          C[m]'hm = γ (a m) • (X (a m)).1 + (1 - γ (a m)) • (X v₀).1) →
        ∀ s₁ ∈ Set.Ico (0 : ℝ) (C.length : ℝ),
        ∀ s₂ ∈ Set.Ico (0 : ℝ) (C.length : ℝ),
          projXY (plCurve C s₁) = projXY (plCurve C s₂) → s₁ = s₂ := by
      intro a C hClen ha_mem ha_inj ha_tri hC_vert s₁ hs₁ s₂ hs₂ hxy
      have hC_pos : 0 < C.length := by omega
      obtain ⟨m₁, hm₁_C, lam₁, hlam₁, hs₁_eq, hcur₁⟩ := hCurveDecomp C hC_pos s₁ hs₁
      obtain ⟨m₂, hm₂_C, lam₂, hlam₂, hs₂_eq, hcur₂⟩ := hCurveDecomp C hC_pos s₂ hs₂
      have hm₁ : m₁ < 6 := by omega
      have hm₂ : m₂ < 6 := by omega
      obtain ⟨T₁, hT₁, hv₀_1, ham₁_1, ham'₁_1⟩ := ha_tri m₁ hm₁
      obtain ⟨T₂, hT₂, hv₀_2, ham₂_2, ham'₂_2⟩ := ha_tri m₂ hm₂
      let w_ray : ℕ × ℕ × ℕ → ℕ → ℝ × ℝ × ℝ := fun T u =>
        γ u • e_T T u + (1 - γ u) • e_T T v₀
      let w_star : ℕ × ℕ × ℕ → ℕ → ℝ → ℝ × ℝ × ℝ := fun T m lam =>
        (1 - lam) • w_ray T (a m) + lam • w_ray T (a ((m + 1) % 6))
      have hw_star_props : ∀ (T : ℕ × ℕ × ℕ) (m : ℕ) (hm : m < 6) (lam : ℝ),
          T ∈ hexPolarTriangles R →
          v₀ ∈ [T.1, T.2.1, T.2.2] →
          a m ∈ [T.1, T.2.1, T.2.2] →
          a ((m + 1) % 6) ∈ [T.1, T.2.1, T.2.2] →
          lam ∈ Set.Ico (0 : ℝ) 1 →
          IsBarycentric3 (w_star T m lam) ∧
          (plEvalTri X T (w_star T m lam)).1 =
            (1 - lam) • (C[m]'(by omega)) + lam • (C[(m + 1) % C.length]'(Nat.mod_lt _ hC_pos)) ∧
          (∀ n < 6, plTriWeight T (w_star T m lam) (a n) =
            (1 - lam) * (γ (a m) * (if n = m then 1 else 0)) +
            lam * (γ (a ((m + 1) % 6)) * (if n = (m + 1) % 6 then 1 else 0))) := by
        intro T m hm lam hT hv₀_T ham_T ham'_T hlam
        have hnd := hTriNd T hT
        have hm' : (m + 1) % 6 < 6 := Nat.mod_lt _ (by decide)
        obtain ⟨hγm0, hγm1⟩ := hγ_bounds (a m) (ha_mem m hm)
        obtain ⟨hγm'0, hγm'1⟩ := hγ_bounds (a ((m + 1) % 6)) (ha_mem _ hm')
        obtain ⟨hb_v0, hev_v0, hwt_v0⟩ := he_T_props T v₀ hnd hv₀_T
        obtain ⟨hb_m, hev_m, hwt_m⟩ := he_T_props T (a m) hnd ham_T
        obtain ⟨hb_m', hev_m', hwt_m'⟩ := he_T_props T (a ((m + 1) % 6)) hnd ham'_T
        have hb_ray1 : IsBarycentric3 (w_ray T (a m)) :=
          hBaryConv _ _ _ _ hb_m hb_v0 (le_of_lt hγm0) (by linarith) (by ring)
        have hb_ray2 : IsBarycentric3 (w_ray T (a ((m + 1) % 6))) :=
          hBaryConv _ _ _ _ hb_m' hb_v0 (le_of_lt hγm'0) (by linarith) (by ring)
        refine ⟨hBaryConv _ _ _ _ hb_ray1 hb_ray2 (by linarith [hlam.2]) hlam.1 (by ring), ?_, ?_⟩
        · dsimp only [w_star, w_ray]
          rw [hEvalLin, hEvalLin, hEvalLin, hev_m, hev_v0, hev_m']
          have hm_C : m < C.length := by omega
          have hm'_C : (m + 1) % C.length < C.length := Nat.mod_lt _ hC_pos
          have hmod_eq : (m + 1) % C.length = (m + 1) % 6 := by rw [hClen]
          have hv1 := hC_vert m hm_C
          have hv2 := hC_vert ((m + 1) % C.length) hm'_C
          rw [hv1, hv2, hmod_eq]
          simp only [Prod.fst_add, Prod.smul_fst]
        · intro n hn
          have han_ne : a n ≠ v₀ := (hLinkVerts (a n) (ha_mem n hn)).2
          have hiff_m : a n = a m ↔ n = m :=
            ⟨fun h => ha_inj n hn m hm h, fun h => h ▸ rfl⟩
          have hiff_m' : a n = a ((m + 1) % 6) ↔ n = (m + 1) % 6 :=
            ⟨fun h => ha_inj n hn ((m + 1) % 6) hm' h, fun h => h ▸ rfl⟩
          dsimp only [w_star, w_ray]
          rw [hWeightLin, hWeightLin, hWeightLin, hwt_m, hwt_v0, hwt_m']
          simp only [han_ne, ↓reduceIte, mul_zero, add_zero, hiff_m, hiff_m']
      obtain ⟨hb₁, hev₁, hwt₁⟩ := hw_star_props T₁ m₁ hm₁ lam₁ hT₁ hv₀_1 ham₁_1 ham'₁_1 hlam₁
      obtain ⟨hb₂, hev₂, hwt₂⟩ := hw_star_props T₂ m₂ hm₂ lam₂ hT₂ hv₀_2 ham₂_2 ham'₂_2 hlam₂
      have hxy_eval : projXY (plEvalTri X T₁ (w_star T₁ m₁ lam₁)).1 =
          projXY (plEvalTri X T₂ (w_star T₂ m₂ lam₂)).1 := by
        rw [hev₁, hev₂, ← hcur₁, ← hcur₂]
        exact hxy
      have hW := hStarInj T₁ hT₁ hv₀_1 _ hb₁ T₂ hT₂ hv₀_2 _ hb₂ hxy_eval
      have hm₁_in : m₁ = m₂ ∨ m₁ = (m₂ + 1) % 6 := by
        have hw1 := hW (a m₁)
        rw [hwt₁ m₁ hm₁, hwt₂ m₁ hm₁] at hw1
        have hne_next1 : m₁ ≠ (m₁ + 1) % 6 := by omega
        simp only [↓reduceIte, hne_next1, mul_one, mul_zero, add_zero] at hw1
        have hpos1 : 0 < (1 - lam₁) * γ (a m₁) :=
          mul_pos (by linarith [hlam₁.2]) (hγ_bounds (a m₁) (ha_mem m₁ hm₁)).1
        by_contra hnot
        push_neg at hnot
        simp only [hnot.1, hnot.2, ↓reduceIte, mul_zero, add_zero] at hw1
        linarith
      have hm₂_in : m₂ = m₁ ∨ m₂ = (m₁ + 1) % 6 := by
        have hw2 := hW (a m₂)
        rw [hwt₁ m₂ hm₂, hwt₂ m₂ hm₂] at hw2
        have hne_next2 : m₂ ≠ (m₂ + 1) % 6 := by omega
        simp only [↓reduceIte, hne_next2, mul_one, mul_zero, add_zero] at hw2
        have hpos2 : 0 < (1 - lam₂) * γ (a m₂) :=
          mul_pos (by linarith [hlam₂.2]) (hγ_bounds (a m₂) (ha_mem m₂ hm₂)).1
        by_contra hnot
        push_neg at hnot
        simp only [hnot.1, hnot.2, ↓reduceIte, mul_zero, add_zero] at hw2
        linarith
      have hm_eq : m₁ = m₂ := by omega
      subst hm_eq
      have hm'₁ : (m₁ + 1) % 6 < 6 := Nat.mod_lt _ (by decide)
      have hw_next := hW (a ((m₁ + 1) % 6))
      rw [hwt₁ ((m₁ + 1) % 6) hm'₁, hwt₂ ((m₁ + 1) % 6) hm'₁] at hw_next
      have hne_next : (m₁ + 1) % 6 ≠ m₁ := by omega
      simp only [hne_next, ↓reduceIte, mul_zero, zero_add, mul_one] at hw_next
      have hlam_eq : lam₁ = lam₂ :=
        mul_right_cancel₀ (ne_of_gt (hγ_bounds _ (ha_mem _ hm'₁)).1) hw_next
      rw [hs₁_eq, hs₂_eq, hlam_eq]

    refine ⟨?_, ?_⟩
    · 
      intro hMin
      let a : ℕ → ℕ := fun m => lk.getD ((k₀ + 6 - m) % 6) 0
      let C_star : List R3 := ((List.range 6).map (fun m => (a m, v₀))).map (plLevelPt X (t_star + η))
      have hClen : C_star.length = 6 := by simp [C_star]
      have ha_mem : ∀ m < 6, a m ∈ lk :=
        fun m _ => hLkGetMem ((k₀ + 6 - m) % 6) (Nat.mod_lt _ (by decide))
      have ha_inj : ∀ m₁ < 6, ∀ m₂ < 6, a m₁ = a m₂ → m₁ = m₂ := by
        intro m₁ hm₁ m₂ hm₂ heq
        have hmod := hLkGetInj _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) heq
        omega
      have ha_tri : ∀ m < 6, ∃ T ∈ hexPolarTriangles R,
          v₀ ∈ [T.1, T.2.1, T.2.2] ∧ a m ∈ [T.1, T.2.1, T.2.2] ∧ a ((m + 1) % 6) ∈ [T.1, T.2.1, T.2.2] := by
        intro m hm
        let r := (k₀ + 6 - (m + 1) % 6) % 6
        have hr : r < 6 := Nat.mod_lt _ (by decide)
        have hr_next : (r + 1) % 6 = (k₀ + 6 - m) % 6 := by dsimp [r]; omega
        have htri := hLinkTri r hr
        dsimp only at htri
        change (v₀, lk.getD r 0, lk.getD ((r + 1) % 6) 0) ∈ hexPolarTriangles R ∨
               (lk.getD ((r + 1) % 6) 0, v₀, lk.getD r 0) ∈ hexPolarTriangles R ∨
               (lk.getD r 0, lk.getD ((r + 1) % 6) 0, v₀) ∈ hexPolarTriangles R at htri
        rw [hr_next] at htri
        rcases htri with h | h | h
        · exact ⟨_, h, by simp, by simp [a], by simp [a, r]⟩
        · exact ⟨_, h, by simp, by simp [a], by simp [a, r]⟩
        · exact ⟨_, h, by simp, by simp [a], by simp [a, r]⟩
      have hC_vert : ∀ m (hm : m < C_star.length),
          C_star[m]'hm = γ (a m) • (X (a m)).1 + (1 - γ (a m)) • (X v₀).1 := by
        intro m hm
        have hm6 : m < 6 := by rwa [hClen] at hm
        have hget : C_star[m]'hm = plLevelPt X (t_star + η) (a m, v₀) := by simp [C_star]
        rw [hget]
        unfold plLevelPt
        dsimp only [γ, t_star]
        have hpos : 0 < (X (a m)).2 - (X v₀).2 := by
          have := hMin (a m) (ha_mem m hm6); linarith
        have hnum : (X v₀).2 + η - (X v₀).2 = η := by ring
        rw [hnum, abs_of_pos hpos]
      exact ⟨hClen, hSpokePolyInj a C_star hClen ha_mem ha_inj ha_tri hC_vert⟩

    · 
      intro hMax
      let a : ℕ → ℕ := fun m => lk.getD ((k₀ + m) % 6) 0
      let C_star : List R3 := ((List.range 6).map (fun m => (v₀, a m))).map (plLevelPt X (t_star - η))
      have hClen : C_star.length = 6 := by simp [C_star]
      have ha_mem : ∀ m < 6, a m ∈ lk :=
        fun m _ => hLkGetMem ((k₀ + m) % 6) (Nat.mod_lt _ (by decide))
      have ha_inj : ∀ m₁ < 6, ∀ m₂ < 6, a m₁ = a m₂ → m₁ = m₂ := by
        intro m₁ hm₁ m₂ hm₂ heq
        have hmod := hLkGetInj _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) heq
        omega
      have ha_tri : ∀ m < 6, ∃ T ∈ hexPolarTriangles R,
          v₀ ∈ [T.1, T.2.1, T.2.2] ∧ a m ∈ [T.1, T.2.1, T.2.2] ∧ a ((m + 1) % 6) ∈ [T.1, T.2.1, T.2.2] := by
        intro m hm
        let r := (k₀ + m) % 6
        have hr : r < 6 := Nat.mod_lt _ (by decide)
        have hr_next : (r + 1) % 6 = (k₀ + (m + 1) % 6) % 6 := by dsimp [r]; omega
        have htri := hLinkTri r hr
        dsimp only at htri
        change (v₀, lk.getD r 0, lk.getD ((r + 1) % 6) 0) ∈ hexPolarTriangles R ∨
               (lk.getD ((r + 1) % 6) 0, v₀, lk.getD r 0) ∈ hexPolarTriangles R ∨
               (lk.getD r 0, lk.getD ((r + 1) % 6) 0, v₀) ∈ hexPolarTriangles R at htri
        rw [hr_next] at htri
        rcases htri with h | h | h
        · exact ⟨_, h, by simp, by simp [a, r], by simp [a]⟩
        · exact ⟨_, h, by simp, by simp [a, r], by simp [a]⟩
        · exact ⟨_, h, by simp, by simp [a, r], by simp [a]⟩
      have hC_vert : ∀ m (hm : m < C_star.length),
          C_star[m]'hm = γ (a m) • (X (a m)).1 + (1 - γ (a m)) • (X v₀).1 := by
        intro m hm
        have hm6 : m < 6 := by rwa [hClen] at hm
        have hget : C_star[m]'hm = plLevelPt X (t_star - η) (v₀, a m) := by simp [C_star]
        rw [hget]
        unfold plLevelPt
        dsimp only [γ, t_star]
        have hpos : 0 < (X v₀).2 - (X (a m)).2 := by
          have := hMax (a m) (ha_mem m hm6); linarith
        have habs : |(X (a m)).2 - (X v₀).2| = (X v₀).2 - (X (a m)).2 := by
          rw [abs_sub_comm, abs_of_pos hpos]
        rw [habs]
        have hα_eq : ((X v₀).2 - η - (X (a m)).2) / ((X v₀).2 - (X (a m)).2) =
            1 - η / ((X v₀).2 - (X (a m)).2) := by
          field_simp [ne_of_gt hpos]
          ring
        have h1sub : 1 - (1 - η / ((X v₀).2 - (X (a m)).2)) = η / ((X v₀).2 - (X (a m)).2) := by ring
        rw [hα_eq, h1sub, add_comm]
      exact ⟨hClen, hSpokePolyInj a C_star hClen ha_mem ha_inj ha_tri hC_vert⟩


theorem critical_extrema_birth_death_transition (D : PlanarDiagram) (R : ℕ) (X : ℕ → R3 × ℝ)
    (hPL : IsLocallyFlatPLSliceDisk D R X)
    (hDirNd : (hexPolarDirEdges R).Nodup)
    (hDirRev : ∀ e ∈ hexPolarDirEdges R,
      (hexPolarNumIntVerts R ≤ e.1 ∧ hexPolarNumIntVerts R ≤ e.2) ∨
      (e.2, e.1) ∈ hexPolarDirEdges R)
    (hDesc : ∀ u : ℕ, 0 < u → u < hexPolarNumVerts R →
      ∃ u' < u, ∃ T ∈ hexPolarTriangles R,
        u ∈ [T.1, T.2.1, T.2.2] ∧ u' ∈ [T.1, T.2.1, T.2.2])
    (hLink : ∀ v < hexPolarNumIntVerts R,
      (hexPolarLink R v).length = 6 ∧ (hexPolarLink R v).Nodup)
    (hRegSlice : ∀ t : ℝ, 0 < t →
      (∀ v < hexPolarNumIntVerts R, t ≠ (X v).2) →
      (∃ v < hexPolarNumIntVerts R, t < (X v).2) →
      IsEmbeddedPolygonalLink (rawSlicePolys R X t) ∧
        IsValidSurfLabeling
          (rawSlicePolys R X t) (rawSliceSurfComps R X t) (rawSliceNumSecond R X t))
    (hExtValid : ∀ (polys : List (List R3)) (scs : List ℕ) (q : ℕ),
      IsRegularPolygonalLink polys →
      IsValidSurfLabeling polys scs q →
      IsValidCheckerboardLink (extractCheckerboardLink polys scs q))
    (hPertUncond : ∀ polys : List (List R3),
      IsEmbeddedPolygonalLink polys →
      ∃ δ_pert : ℝ, 0 < δ_pert ∧
        (∀ polys' : List (List R3),
          polys'.length = polys.length →
          (∀ c < polys.length, (polys'.getD c []).length = (polys.getD c []).length) →
          (∀ c < polys.length, ∀ k < (polys.getD c []).length,
            ‖(polys'.getD c []).getD k 0 - (polys.getD c []).getD k 0‖ < δ_pert) →
          IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic polys polys') ∧
        (∀ ε > 0, ∃ polys_reg : List (List R3),
          polys_reg.length = polys.length ∧
          (∀ c < polys.length, (polys_reg.getD c []).length = (polys.getD c []).length) ∧
          (∀ c < polys.length, ∀ k < (polys.getD c []).length,
            ‖(polys_reg.getD c []).getD k 0 - (polys.getD c []).getD k 0‖ < ε) ∧
          IsRegularPolygonalLink polys_reg ∧ PLLinkIsotopic polys polys_reg))
    (v₀ : ℕ) (hv₀ : v₀ < hexPolarNumIntVerts R)
    (hc : plSignChanges R X v₀ = 0)
    (h_hi : ∃ v_hi < hexPolarNumIntVerts R, (X v₀).2 < (X v_hi).2)
    (δ_win : ℝ) (hδ_pos : 0 < δ_win) (hδ_lt : δ_win < (X v₀).2)
    (h_sep : ∀ u < hexPolarNumIntVerts R, u ≠ v₀ → δ_win < |(X u).2 - (X v₀).2|) :
    ∃ η ∈ Set.Ioo (0 : ℝ) δ_win,
      ∃ (P_m P_p : List (List R3)) (scs_m scs_p : List ℕ),
        IsRegularPolygonalLink P_m ∧
        IsRegularPolygonalLink P_p ∧
        IsValidSurfLabeling P_m scs_m (rawSliceNumSecond R X ((X v₀).2 - η)) ∧
        IsValidSurfLabeling P_p scs_p (rawSliceNumSecond R X ((X v₀).2 + η)) ∧
        PermutedLinkEquiv
          (rawSlicePolys R X ((X v₀).2 - η))
          (rawSliceSurfComps R X ((X v₀).2 - η))
          (rawSliceNumSecond R X ((X v₀).2 - η))
          P_m scs_m (rawSliceNumSecond R X ((X v₀).2 - η)) ∧
        PermutedLinkEquiv
          (rawSlicePolys R X ((X v₀).2 + η))
          (rawSliceSurfComps R X ((X v₀).2 + η))
          (rawSliceNumSecond R X ((X v₀).2 + η))
          P_p scs_p (rawSliceNumSecond R X ((X v₀).2 + η)) ∧
        CheckerboardMovie
          (extractCheckerboardLink P_m scs_m (rawSliceNumSecond R X ((X v₀).2 - η)))
          (extractCheckerboardLink P_p scs_p (rawSliceNumSecond R X ((X v₀).2 + η)))
          ((1 : ℤ) - ((plSignChanges R X v₀ : ℤ) / 2)) :=
by
  rcases hPL.1 with ⟨hR, _hSingle, hBdy, _hIntPos, _hIntDist, hInj4, hStar, _η₀, _hη₀_pos, _hη₀_lt, _hCollar⟩
  have hTriBounds : ∀ T ∈ hexPolarTriangles R,
      T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧ T.2.2 < hexPolarNumVerts R := by
    intro T hT
    have hV19 : 19 ≤ hexPolarNumVerts R := by unfold hexPolarNumVerts; nlinarith
    unfold hexPolarTriangles at hT
    rw [if_neg (by omega)] at hT
    dsimp only at hT
    rw [List.mem_append] at hT
    rcases hT with hFan | hStrips
    · rw [List.mem_map] at hFan
      rcases hFan with ⟨s, hs, rfl⟩
      rw [List.mem_range] at hs
      have hmod : (s + 1) % 6 < 6 := Nat.mod_lt _ (by decide)
      dsimp only
      exact ⟨by omega, by omega, by omega⟩
    · rw [List.mem_flatMap] at hStrips
      rcases hStrips with ⟨j, hj, hT_j⟩
      rw [List.mem_map] at hj
      rcases hj with ⟨d, hd, rfl⟩
      rw [List.mem_range] at hd
      have hdR : d + 2 ≤ R := by omega
      rw [List.mem_flatMap] at hT_j
      rcases hT_j with ⟨s, _, hT_s⟩
      have hsub1 : (d + 2) - 1 = d + 1 := by omega
      have hsub2 : (d + 1) - 1 = d := by omega
      have hinV : ∀ k : ℕ,
          hexPolarRingStart ((d + 2) - 1) + (((d + 2) - 1) * s + k) % (6 * ((d + 2) - 1)) <
            hexPolarNumVerts R := by
        intro k
        rw [hsub1]
        have hmod : ((d + 1) * s + k) % (6 * (d + 1)) < 6 * (d + 1) := Nat.mod_lt _ (by omega)
        unfold hexPolarRingStart hexPolarNumVerts
        rw [if_neg (by omega), hsub2]
        nlinarith
      have houtV : ∀ k : ℕ,
          hexPolarRingStart (d + 2) + ((d + 2) * s + k) % (6 * (d + 2)) <
            hexPolarNumVerts R := by
        intro k
        have hmod : ((d + 2) * s + k) % (6 * (d + 2)) < 6 * (d + 2) := Nat.mod_lt _ (by omega)
        unfold hexPolarRingStart hexPolarNumVerts
        rw [if_neg (by omega), hsub1]
        nlinarith
      rw [List.mem_append] at hT_s
      rcases hT_s with hUp | hDn
      · rw [List.mem_map] at hUp
        rcases hUp with ⟨k, _, rfl⟩
        exact ⟨hinV k, houtV k, houtV (k + 1)⟩
      · rw [List.mem_map] at hDn
        rcases hDn with ⟨k, _, rfl⟩
        exact ⟨hinV k, houtV (k + 1), hinV (k + 1)⟩
  have hLink0 : (hexPolarLink R v₀).length = 6 ∧ (hexPolarLink R v₀).Nodup := hLink v₀ hv₀
  obtain ⟨_hStarDet, hStarInj, hNonStarAvoid⟩ := hStar v₀ hv₀ (by omega)
  obtain ⟨hStarVerts, hPairsStar, hCycsStar, hDichot⟩ :=
    extrema_star_dichotomy_and_edge_cycles R X hR hBdy hDirNd hDirRev v₀ hv₀ hLink0 hc
      δ_win hδ_pos hδ_lt h_sep
  obtain ⟨hCritEmb, hStarRad, hStarXYInj⟩ :=
    critical_slice_embedded_and_star_xy_inj R X hR hBdy hInj4 v₀ hv₀ hLink0 hStarInj hNonStarAvoid
      δ_win hδ_pos hδ_lt h_sep

  have hDeg1 : (1 : ℤ) - ((plSignChanges R X v₀ : ℤ) / 2) = 1 := by
    rw [hc]
    norm_num

  
  have elem_symm : ∀ {A B : List (List R3)}, ElementaryLinkStep A B → ElementaryLinkStep B A := by
    intro A B h
    rcases h with ⟨hEmbA, hEmbB, hlen, i, hOther, hCase⟩
    refine ⟨hEmbB, hEmbA, hlen.symm, ⟨i.val, hlen ▸ i.isLt⟩, ?_, ?_⟩
    · intro j hj
      have hjA : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := by
        intro heq
        have hval : j.val = i.val := congrArg (fun x : Fin A.length => x.val) heq
        exact hj (Fin.ext hval)
      exact (hOther ⟨j.val, hlen.symm ▸ j.isLt⟩ hjA).symm
    · dsimp only at hCase ⊢
      rcases hCase with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl h4))

  have iso_symm : ∀ {A B : List (List R3)}, PLLinkIsotopic A B → PLLinkIsotopic B A := by
    intro A B h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (elem_symm hbc)) ih

  have emb_ofFn_perm : ∀ (L : List (List R3)) (σ : Equiv.Perm (Fin L.length)),
      IsEmbeddedPolygonalLink L →
      IsEmbeddedPolygonalLink (List.ofFn (fun k : Fin L.length => L[(σ k).val]'(σ k).isLt)) := by
    intro L σ hEmb
    rcases hEmb with ⟨h1, hSimple, hDisj⟩
    refine ⟨by simp [h1], ?_, ?_⟩
    · intro P hP
      rw [List.mem_iff_getElem] at hP
      rcases hP with ⟨k, hk, rfl⟩
      simp only [List.getElem_ofFn]
      exact hSimple _ (List.getElem_mem _)
    · intro i j hij
      have hi : i.val < L.length := by simpa using i.isLt
      have hj : j.val < L.length := by simpa using j.isLt
      let iL : Fin L.length := σ ⟨i.val, hi⟩
      let jL : Fin L.length := σ ⟨j.val, hj⟩
      have hijL : iL ≠ jL := by
        intro heq
        have hv : i.val = j.val := congrArg (fun x : Fin L.length => x.val) (σ.injective heq)
        exact hij (Fin.ext hv)
      simpa [iL, jL] using hDisj iL jL hijL

  
  let t_star : ℝ := (X v₀).2
  let p_xy : ℝ × ℝ := projXY (X v₀).1

  have hWindowRegSlice : ∀ t : ℝ, |t - t_star| < δ_win → t ≠ t_star →
      IsEmbeddedPolygonalLink (rawSlicePolys R X t) ∧
        IsValidSurfLabeling (rawSlicePolys R X t) (rawSliceSurfComps R X t)
          (rawSliceNumSecond R X t) := by
    intro t h_abs h_ne0
    rw [abs_lt] at h_abs
    have ht_pos : 0 < t := by dsimp [t_star] at h_abs; linarith
    have ht_ne : ∀ v < hexPolarNumIntVerts R, t ≠ (X v).2 := by
      intro v hv heq
      by_cases hv_eq : v = v₀
      · subst hv_eq; exact h_ne0 heq
      · have hsep := h_sep v hv hv_eq
        have habs_v : |(X v).2 - t_star| < δ_win := by
          dsimp [t_star]
          rw [← heq]
          rw [abs_lt]
          exact h_abs
        dsimp [t_star] at habs_v
        linarith
    have ht_hi : ∃ v < hexPolarNumIntVerts R, t < (X v).2 := by
      rcases h_hi with ⟨v_hi, hv_hi, hlt_hi⟩
      have hne_hi : v_hi ≠ v₀ := fun h => by subst h; linarith
      have hsep_hi := h_sep v_hi hv_hi hne_hi
      have hdiff_hi : δ_win < (X v_hi).2 - t_star := by
        dsimp [t_star] at hlt_hi ⊢
        rwa [abs_of_pos (by linarith)] at hsep_hi
      exact ⟨v_hi, hv_hi, by linarith⟩
    exact hRegSlice t ht_pos ht_ne ht_hi

  
  have hRefExists : ∃ t_ref : ℝ,
      rawSliceEdgeCycles R X t_star = rawSliceEdgeCycles R X t_ref ∧
      IsEmbeddedPolygonalLink (rawSlicePolys R X t_ref) := by
    have h_half_mem : δ_win / 2 ∈ Set.Ioo (0 : ℝ) δ_win := ⟨by linarith, by linarith⟩
    rcases hDichot with ⟨_hMin, hMinCycs⟩ | ⟨_hMax, hMaxCycs⟩
    · refine ⟨t_star - δ_win / 2, (hMinCycs (δ_win / 2) h_half_mem).1.symm, ?_⟩
      apply (hWindowRegSlice (t_star - δ_win / 2) ?_ (by linarith)).1
      rw [abs_lt]
      constructor <;> linarith
    · refine ⟨t_star + δ_win / 2, (hMaxCycs (δ_win / 2) h_half_mem).1.symm, ?_⟩
      apply (hWindowRegSlice (t_star + δ_win / 2) ?_ (by linarith)).1
      rw [abs_lt]
      constructor <;> linarith

  obtain ⟨t_ref, hRefCycs, hRefEmb⟩ := hRefExists
  obtain ⟨hEmb_star, r₀, hr₀, hClear_star⟩ :=
    hCritEmb t_ref hRefCycs hRefEmb hPairsStar hCycsStar

  let cycs_ext := rawSliceEdgeCycles R X t_star
  let M := cycs_ext.length
  let P_star := rawSlicePolys R X t_star
  have hP_star_len : P_star.length = M := by
    dsimp [P_star, rawSlicePolys, cycs_ext, M]
    exact List.length_map _

  obtain ⟨δ_pert_star, hδ_pert_star_pos, hBall_star, _⟩ := hPertUncond P_star hEmb_star
  obtain ⟨η_star, hη_star_pos, hStarIn_η⟩ := hStarRad (r₀ / 2) (by linarith)

  
  let edgeSlope : ℕ × ℕ → R3 :=
    fun e => ((1 : ℝ) / ((X e.1).2 - (X e.2).2)) • ((X e.1).1 - (X e.2).1)
  have hLevelNorm : ∀ (u₁ u₂ : ℝ) (e : ℕ × ℕ),
      ‖plLevelPt X u₁ e - plLevelPt X u₂ e‖ = |u₁ - u₂| * ‖edgeSlope e‖ := by
    intro u₁ u₂ e
    have hDiff : plLevelPt X u₁ e - plLevelPt X u₂ e = (u₁ - u₂) • edgeSlope e := by
      unfold plLevelPt
      dsimp only [edgeSlope]
      set D_e : ℝ := (X e.1).2 - (X e.2).2
      set A : R3 := (X e.1).1
      set B : R3 := (X e.2).1
      set α₁ : ℝ := (u₁ - (X e.2).2) / D_e
      set α₂ : ℝ := (u₂ - (X e.2).2) / D_e
      have hα : α₁ - α₂ = (u₁ - u₂) * ((1 : ℝ) / D_e) := by
        dsimp only [α₁, α₂]; simp only [div_eq_mul_inv]; ring
      calc (α₁ • A + (1 - α₁) • B) - (α₂ • A + (1 - α₂) • B)
          = (α₁ - α₂) • (A - B) := by simp only [sub_smul, smul_sub, one_smul]; abel
        _ = ((u₁ - u₂) * ((1 : ℝ) / D_e)) • (A - B) := by rw [hα]
        _ = (u₁ - u₂) • (((1 : ℝ) / D_e) • (A - B)) := mul_smul _ _ _
    rw [hDiff, norm_smul, Real.norm_eq_abs]

  let allEdges : List (ℕ × ℕ) := cycs_ext.flatMap id
  let M_lip : ℝ := (allEdges.map (fun e => ‖edgeSlope e‖)).foldr max 1
  have hM_ge1 : 1 ≤ M_lip := by
    dsimp only [M_lip]
    suffices ∀ L : List ℝ, 1 ≤ L.foldr max 1 from this _
    intro L
    induction L with
    | nil => exact le_rfl
    | cons hd tl ih => exact le_trans ih (le_max_right hd _)
  have hM_pos : 0 < M_lip := lt_of_lt_of_le zero_lt_one hM_ge1
  have hSlope_le : ∀ e ∈ allEdges, ‖edgeSlope e‖ ≤ M_lip := by
    intro e he
    dsimp only [M_lip]
    suffices ∀ L : List (ℕ × ℕ), e ∈ L →
        ‖edgeSlope e‖ ≤ (L.map (fun x => ‖edgeSlope x‖)).foldr max 1 from this allEdges he
    intro L hmem
    induction L with
    | nil => cases hmem
    | cons hd tl ih =>
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htl
        · exact le_max_left _ _
        · exact le_trans (ih htl) (le_max_right _ _)

  
  let η_bound : ℝ :=
    min δ_win (min (min (δ_pert_star / (2 * M_lip)) (r₀ / M_lip)) η_star)
  have hη_bound_pos : 0 < η_bound := by
    refine lt_min hδ_pos (lt_min (lt_min ?_ ?_) hη_star_pos)
    · exact div_pos hδ_pert_star_pos (by linarith)
    · exact div_pos hr₀ hM_pos
  let η : ℝ := η_bound / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hη_lt_bound : η < η_bound := by dsimp [η]; linarith
  have hη_lt_win : η < δ_win := lt_of_lt_of_le hη_lt_bound (min_le_left _ _)
  have hη_mem : η ∈ Set.Ioo (0 : ℝ) δ_win := ⟨hη_pos, hη_lt_win⟩
  have hη_lt_star : η < η_star :=
    lt_of_lt_of_le hη_lt_bound (le_trans (min_le_right _ _) (min_le_right _ _))
  have hη_mem_star : η ∈ Set.Ioo (0 : ℝ) (min δ_win η_star) :=
    ⟨hη_pos, lt_min hη_lt_win hη_lt_star⟩
  have hη_lip_pert : η * M_lip < δ_pert_star / 2 := by
    have hlt : η < δ_pert_star / (2 * M_lip) :=
      lt_of_lt_of_le hη_lt_bound
        (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hmul := mul_lt_mul_of_pos_right hlt hM_pos
    have hsimp : (δ_pert_star / (2 * M_lip)) * M_lip = δ_pert_star / 2 := by
      field_simp [ne_of_gt hM_pos]
    linarith
  have hη_lip_r0 : η * M_lip < r₀ := by
    have hlt : η < r₀ / M_lip :=
      lt_of_lt_of_le hη_lt_bound
        (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hmul := mul_lt_mul_of_pos_right hlt hM_pos
    rwa [div_mul_cancel₀ r₀ (ne_of_gt hM_pos)] at hmul

  let t_m : ℝ := t_star - η
  let t_p : ℝ := t_star + η
  let q_m : ℕ := rawSliceNumSecond R X t_m
  let q_p : ℕ := rawSliceNumSecond R X t_p

  have hRegSlice_m :=
    hWindowRegSlice t_m (by dsimp [t_m]; rw [abs_lt]; constructor <;> linarith) (by dsimp [t_m]; linarith)
  have hRegSlice_p :=
    hWindowRegSlice t_p (by dsimp [t_p]; rw [abs_lt]; constructor <;> linarith) (by dsimp [t_p]; linarith)

  
  let P_ext_at : ℝ → List (List R3) := fun t => cycs_ext.map (fun cyc => cyc.map (plLevelPt X t))
  have hP_ext_star : P_ext_at t_star = P_star := rfl
  have hP_ext_len : ∀ t : ℝ, (P_ext_at t).length = M := fun _ => List.length_map _
  have hP_ext_comp : ∀ (t : ℝ) (c : ℕ) (hc : c < M),
      (P_ext_at t).getD c [] = (cycs_ext[c]'hc).map (plLevelPt X t) := by
    intro t c hc
    dsimp only [P_ext_at]
    have hc_map : c < (cycs_ext.map (fun cyc => cyc.map (plLevelPt X t))).length := by
      rw [List.length_map]; exact hc
    rw [List.getD_eq_getElem _ [] hc_map, List.getElem_map]
  have hP_ext_comp_len : ∀ (t : ℝ) (c : ℕ), c < P_star.length →
      ((P_ext_at t).getD c []).length = (P_star.getD c []).length := by
    intro t c hc₀
    have hc : c < M := by rwa [hP_star_len] at hc₀
    rw [← hP_ext_star, hP_ext_comp t c hc, hP_ext_comp t_star c hc, List.length_map, List.length_map]
  have hP_ext_vert_dist : ∀ (t : ℝ) (c : ℕ), c < P_star.length →
      ∀ k < (P_star.getD c []).length,
        ‖((P_ext_at t).getD c []).getD k 0 - (P_star.getD c []).getD k 0‖ ≤ |t - t_star| * M_lip := by
    intro t c hc₀ k hk₀
    have hc : c < M := by rwa [hP_star_len] at hc₀
    have hk : k < (cycs_ext[c]'hc).length := by
      rwa [← hP_ext_star, hP_ext_comp t_star c hc, List.length_map] at hk₀
    have hv1 : ((P_ext_at t).getD c []).getD k 0 = plLevelPt X t ((cycs_ext[c]'hc)[k]'hk) := by
      rw [hP_ext_comp t c hc]
      have hk_map : k < ((cycs_ext[c]'hc).map (plLevelPt X t)).length := by rw [List.length_map]; exact hk
      rw [List.getD_eq_getElem _ 0 hk_map, List.getElem_map]
    have hv2 : (P_star.getD c []).getD k 0 = plLevelPt X t_star ((cycs_ext[c]'hc)[k]'hk) := by
      rw [← hP_ext_star, hP_ext_comp t_star c hc]
      have hk_map : k < ((cycs_ext[c]'hc).map (plLevelPt X t_star)).length := by rw [List.length_map]; exact hk
      rw [List.getD_eq_getElem _ 0 hk_map, List.getElem_map]
    rw [hv1, hv2, hLevelNorm]
    have he_mem : (cycs_ext[c]'hc)[k]'hk ∈ allEdges :=
      List.mem_flatMap.mpr ⟨cycs_ext[c]'hc, List.getElem_mem hc, List.getElem_mem hk⟩
    exact mul_le_mul_of_nonneg_left (hSlope_le _ he_mem) (abs_nonneg _)

  have hP_ext_ball : ∀ t : ℝ, |t - t_star| ≤ η →
      IsEmbeddedPolygonalLink (P_ext_at t) ∧ PLLinkIsotopic P_star (P_ext_at t) := by
    intro t h_abs
    refine hBall_star (P_ext_at t) ((hP_ext_len t).trans hP_star_len.symm)
      (fun c hc => hP_ext_comp_len t c hc) ?_
    intro c hc k hk
    have h1 := hP_ext_vert_dist t c hc k hk
    have h2 : |t - t_star| * M_lip ≤ η * M_lip := mul_le_mul_of_nonneg_right h_abs (le_of_lt hM_pos)
    linarith

  
  have dist_projXY_le_norm : ∀ u v : R3, dist (projXY u) (projXY v) ≤ ‖u - v‖ := by
    intro u v
    unfold projXY
    rw [Prod.dist_eq]
    apply max_le
    · rw [Real.dist_eq]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0
    · rw [Real.dist_eq]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 1

  have plCurve_diff_lt : ∀ (U V : List R3) (B : ℝ),
      0 < B → U.length = V.length → 0 < V.length →
      (∀ k < V.length, ‖U.getD k 0 - V.getD k 0‖ < B) →
      ∀ s : ℝ, ‖plCurve U s - plCurve V s‖ < B := by
    intro U V B hB hUV hVpos hVert s
    have hUne : U.length ≠ 0 := by omega
    have hVne : V.length ≠ 0 := by omega
    have hCurveGetD : ∀ (W : List R3) (hW : W.length ≠ 0),
        plCurve W s =
          let n : ℕ := W.length
          let s' : ℝ := s - (n : ℝ) * Int.floor (s / (n : ℝ))
          let k : ℕ := (Int.floor s').toNat
          let α : ℝ := s' - k
          (1 - α) • W.getD (k % n) 0 + α • W.getD ((k + 1) % n) 0 := by
      intro W hW
      unfold plCurve
      rw [dif_neg hW]
      dsimp only
      have hk1 : (Int.floor (s - (W.length : ℝ) * Int.floor (s / (W.length : ℝ)))).toNat % W.length < W.length :=
        Nat.mod_lt _ (Nat.pos_of_ne_zero hW)
      have hk2 : ((Int.floor (s - (W.length : ℝ) * Int.floor (s / (W.length : ℝ)))).toNat + 1) % W.length < W.length :=
        Nat.mod_lt _ (Nat.pos_of_ne_zero hW)
      rw [List.getD_eq_getElem W 0 hk1, List.getD_eq_getElem W 0 hk2]
    rw [hCurveGetD U hUne, hCurveGetD V hVne]
    dsimp only
    rw [hUV]
    set n : ℕ := V.length
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hVpos
    set s' : ℝ := s - (n : ℝ) * (Int.floor (s / (n : ℝ)) : ℝ)
    set k : ℕ := (Int.floor s').toNat
    set α : ℝ := s' - (k : ℝ)
    have hs'_nonneg : 0 ≤ s' := by
      dsimp only [s']
      have hfl : (Int.floor (s / (n : ℝ)) : ℝ) ≤ s / (n : ℝ) := Int.floor_le _
      have hmul : (n : ℝ) * (Int.floor (s / (n : ℝ)) : ℝ) ≤ (n : ℝ) * (s / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hfl (le_of_lt hn_pos)
      rw [mul_div_cancel₀ s (ne_of_gt hn_pos)] at hmul
      linarith
    have hk_eq : (k : ℝ) = (Int.floor s' : ℝ) := by
      dsimp only [k]
      have hnn : 0 ≤ Int.floor s' := Int.floor_nonneg.mpr hs'_nonneg
      exact_mod_cast Int.toNat_of_nonneg hnn
    have hα_nonneg : 0 ≤ α := by
      dsimp only [α]; rw [hk_eq]; have := Int.floor_le s'; linarith
    have hα_lt1 : α < 1 := by
      dsimp only [α]; rw [hk_eq]; have := Int.lt_floor_add_one s'; linarith
    set d0 : R3 := U.getD (k % n) 0 - V.getD (k % n) 0
    set d1 : R3 := U.getD ((k + 1) % n) 0 - V.getD ((k + 1) % n) 0
    have hd0 : ‖d0‖ < B := hVert (k % n) (Nat.mod_lt _ hVpos)
    have hd1 : ‖d1‖ < B := hVert ((k + 1) % n) (Nat.mod_lt _ hVpos)
    have hSub : ((1 - α) • U.getD (k % n) 0 + α • U.getD ((k + 1) % n) 0) -
        ((1 - α) • V.getD (k % n) 0 + α • V.getD ((k + 1) % n) 0) =
        (1 - α) • d0 + α • d1 := by
      dsimp only [d0, d1]; simp only [smul_sub]; abel
    rw [hSub]
    have htri : ‖(1 - α) • d0 + α • d1‖ ≤ ‖(1 - α) • d0‖ + ‖α • d1‖ := norm_add_le _ _
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith), abs_of_nonneg hα_nonneg] at htri
    nlinarith

  
  have insert_to_end_perm : ∀ (m idx : ℕ), idx ≤ m →
      ∃ σ_m : Equiv.Perm (Fin (m + 1)),
        (∀ i : Fin (m + 1),
          (i.val < idx → (σ_m i).val = i.val) ∧
          (idx ≤ i.val → i.val < m → (σ_m i).val = i.val + 1) ∧
          (i.val = m → (σ_m i).val = idx)) := by
    intro m idx hidx
    let f : Fin (m + 1) → Fin (m + 1) := fun i =>
      if i.val < idx then ⟨i.val, i.isLt⟩
      else if hlt : i.val < m then ⟨i.val + 1, by omega⟩
      else ⟨idx, by omega⟩
    let g : Fin (m + 1) → Fin (m + 1) := fun j =>
      if j.val < idx then ⟨j.val, j.isLt⟩
      else if j.val = idx then ⟨m, by omega⟩
      else ⟨j.val - 1, by omega⟩
    have hfg : Function.LeftInverse g f := by
      intro i
      apply Fin.ext
      by_cases h1 : i.val < idx
      · have hf1 : (f i).val = i.val := by dsimp only [f]; rw [if_pos h1]
        dsimp only [g]
        rw [if_pos (by omega)]
        exact hf1
      · by_cases h2 : i.val < m
        · have hf2 : (f i).val = i.val + 1 := by dsimp only [f]; rw [if_neg h1, dif_pos h2]
          dsimp only [g]
          rw [if_neg (by omega), if_neg (by omega)]
          simp only [hf2]
          omega
        · have hi_eq : i.val = m := by omega
          have hf3 : (f i).val = idx := by dsimp only [f]; rw [if_neg h1, dif_neg h2]
          dsimp only [g]
          rw [if_neg (by omega), if_pos hf3]
          exact hi_eq.symm
    have hgf : Function.RightInverse g f := by
      intro j
      apply Fin.ext
      by_cases h1 : j.val < idx
      · have hg1 : (g j).val = j.val := by dsimp only [g]; rw [if_pos h1]
        dsimp only [f]
        rw [if_pos (by omega)]
        exact hg1
      · by_cases h2 : j.val = idx
        · have hg2 : (g j).val = m := by dsimp only [g]; rw [if_neg h1, if_pos h2]
          dsimp only [f]
          rw [if_neg (by omega), dif_neg (by omega)]
          exact h2.symm
        · have hg3 : (g j).val = j.val - 1 := by dsimp only [g]; rw [if_neg h1, if_neg h2]
          dsimp only [f]
          rw [if_neg (by omega), dif_pos (by omega)]
          simp only [hg3]
          omega
    refine ⟨⟨f, g, hfg, hgf⟩, ?_⟩
    intro i
    refine ⟨?_, ?_, ?_⟩
    · intro h1; change (f i).val = i.val; dsimp only [f]; rw [if_pos h1]
    · intro h1 h2; change (f i).val = i.val + 1; dsimp only [f]; rw [if_neg (by omega), dif_pos h2]
    · intro h1; change (f i).val = idx; dsimp only [f]; rw [if_neg (by omega), dif_neg (by omega)]

  have getD_insert_mid : ∀ {α : Type} (xs : List α) (y d : α) (idx : ℕ),
      idx ≤ xs.length →
      (xs.take idx ++ [y] ++ xs.drop idx).length = xs.length + 1 ∧
      (∀ k < idx, (xs.take idx ++ [y] ++ xs.drop idx).getD k d = xs.getD k d) ∧
      (xs.take idx ++ [y] ++ xs.drop idx).getD idx d = y ∧
      (∀ k, idx ≤ k → k < xs.length →
        (xs.take idx ++ [y] ++ xs.drop idx).getD (k + 1) d = xs.getD k d) := by
    intro α xs y d idx hidx
    have htake_len : (xs.take idx).length = idx := List.length_take_of_le hidx
    have hdrop_len : (xs.drop idx).length = xs.length - idx := List.length_drop
    have htot_len : (xs.take idx ++ [y] ++ xs.drop idx).length = xs.length + 1 := by
      simp [List.length_append, htake_len, hdrop_len]
      omega
    refine ⟨htot_len, ?_, ?_, ?_⟩
    · intro k hk
      have hk_xs : k < xs.length := lt_of_lt_of_le hk hidx
      have hk_t : k < (xs.take idx).length := by omega
      have hk_t1 : k < (xs.take idx ++ [y]).length := by simp [htake_len]; omega
      have hk_tot : k < (xs.take idx ++ [y] ++ xs.drop idx).length := by omega
      rw [List.getD_eq_getElem _ d hk_tot, List.getD_eq_getElem xs d hk_xs,
          List.getElem_append_left hk_t1, List.getElem_append_left hk_t, List.getElem_take]
    · have h_t1 : idx < (xs.take idx ++ [y]).length := by simp [htake_len]
      have h_tot : idx < (xs.take idx ++ [y] ++ xs.drop idx).length := by omega
      rw [List.getD_eq_getElem _ d h_tot, List.getElem_append_left h_t1,
          List.getElem_append_right (by rw [htake_len])]
      simp [htake_len]
    · intro k hk1 hk2
      have h_ge : (xs.take idx ++ [y]).length ≤ k + 1 := by simp [htake_len]; omega
      have h_tot : k + 1 < (xs.take idx ++ [y] ++ xs.drop idx).length := by omega
      rw [List.getD_eq_getElem _ d h_tot, List.getD_eq_getElem xs d hk2,
          List.getElem_append_right h_ge]
      have hsub : k + 1 - (xs.take idx ++ [y]).length = k - idx := by simp [htake_len]
      have h_in_drop : k - idx < (xs.drop idx).length := by omega
      have hcongr : (xs.drop idx)[k + 1 - (xs.take idx ++ [y]).length]'(by omega) =
          (xs.drop idx)[k - idx]'h_in_drop := by congr 1
      rw [hcongr, List.getElem_drop]
      congr 1
      omega

  
  let surfLabel : ℝ → List (ℕ × ℕ) → ℕ := fun t cyc =>
    match cyc with
    | [] => 0
    | e :: _ => sublevelCompIdx R X t e.2

  have hSublevelTrans :=
    extrema_sublevel_surf_transitions R X hR hBdy v₀ hv₀ hLink0.1 hStarVerts
      δ_win hδ_pos hδ_lt h_sep η hη_mem

  have hExtCycHeadLow : ∀ cyc ∈ cycs_ext,
      ∃ e tl, cyc = e :: tl ∧ e.2 < hexPolarNumVerts R ∧ e.2 ≠ v₀ ∧ (X e.2).2 < t_m := by
    intro cyc hcyc
    have hP_in : cyc.map (plLevelPt X t_star) ∈ P_star := List.mem_map_of_mem hcyc
    have hSimple := hEmb_star.2.1 _ hP_in
    have hlen3 : 3 ≤ cyc.length := by
      have := hSimple.1; rwa [List.length_map] at this
    cases cyc with
    | nil => simp at hlen3
    | cons e tl =>
        have hp_in := hCycsStar (e :: tl) hcyc 0 (by simp)
        simp only [List.getD_cons_zero] at hp_in
        obtain ⟨T, hT, hv₀_not, he_in, _, _, he2_lt, _, _⟩ := hPairsStar _ hp_in
        have hTb := hTriBounds T hT
        have he2_mem : e.2 ∈ [T.1, T.2.1, T.2.2] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in ⊢
          rcases he_in with heq | heq | heq
          · have := congrArg Prod.snd heq; simp at this; exact Or.inr (Or.inl this)
          · have := congrArg Prod.snd heq; simp at this; exact Or.inr (Or.inr this)
          · have := congrArg Prod.snd heq; simp at this; exact Or.inl this
        have he2_V : e.2 < hexPolarNumVerts R := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he2_mem
          rcases he2_mem with h1 | h2 | h3
          · rw [h1]; exact hTb.1
          · rw [h2]; exact hTb.2.1
          · rw [h3]; exact hTb.2.2
        have he2_ne : e.2 ≠ v₀ := fun heq => hv₀_not (heq ▸ he2_mem)
        have he2_tm : (X e.2).2 < t_m := by
          by_cases hint : e.2 < hexPolarNumIntVerts R
          · have hsep_e := h_sep e.2 hint he2_ne
            have hlt : δ_win < t_star - (X e.2).2 := by
              dsimp [t_star] at he2_lt ⊢
              rw [abs_of_neg (by linarith)] at hsep_e
              linarith
            dsimp [t_m]
            linarith
          · have hz := hBdy e.2 (by omega) he2_V
            dsimp [t_m, t_star]
            linarith
        exact ⟨e, tl, rfl, he2_V, he2_ne, he2_tm⟩

  
  have hStage34 : ∀ (t_inact t_act : ℝ) (idx_star : ℕ) (cyc_star : List (ℕ × ℕ)),
      |t_inact - t_star| ≤ η →
      |t_act - t_star| ≤ η →
      rawSliceEdgeCycles R X t_inact = cycs_ext →
      idx_star ≤ M →
      rawSliceEdgeCycles R X t_act =
        cycs_ext.take idx_star ++ [cyc_star] ++ cycs_ext.drop idx_star →
      IsEmbeddedPolygonalLink (rawSlicePolys R X t_act) →
      let C_star := cyc_star.map (plLevelPt X t_act)
      3 ≤ C_star.length →
      (∀ s₁ ∈ Set.Ico (0 : ℝ) (C_star.length : ℝ),
        ∀ s₂ ∈ Set.Ico (0 : ℝ) (C_star.length : ℝ),
          projXY (plCurve C_star s₁) = projXY (plCurve C_star s₂) → s₁ = s₂) →
      (∀ q ∈ C_star, dist (projXY q) p_xy < r₀ / 2) →
      ∃ (P_ext_reg : List (List R3)) (σ_act : Equiv.Perm (Fin (rawSlicePolys R X t_act).length)),
        P_ext_reg.length = M ∧
        IsRegularPolygonalLink P_ext_reg ∧
        IsRegularPolygonalLink (P_ext_reg ++ [C_star]) ∧
        PLLinkIsotopic (rawSlicePolys R X t_inact) P_ext_reg ∧
        PLLinkIsotopic
          (List.ofFn (fun i : Fin (rawSlicePolys R X t_act).length =>
            (rawSlicePolys R X t_act)[(σ_act i).val]'(σ_act i).isLt))
          (P_ext_reg ++ [C_star]) ∧
        (∀ τ : ℕ → ℕ,
          List.ofFn (fun i : Fin (rawSlicePolys R X t_act).length =>
            τ ((rawSliceSurfComps R X t_act).getD (σ_act i).val 0)) =
            (cycs_ext.map (fun cyc => τ (surfLabel t_act cyc))) ++ [τ (surfLabel t_act cyc_star)]) ∧
        (∀ (scs_ext : List ℕ) (α q_base q_aug : ℕ),
          scs_ext.length = P_ext_reg.length →
          ∃ cR : Bool,
            extractCheckerboardLink (P_ext_reg ++ [C_star]) (scs_ext ++ [α]) q_aug =
              { extractCheckerboardLink P_ext_reg scs_ext q_base with
                numFree := (extractCheckerboardLink P_ext_reg scs_ext q_base).numFree + 1
                freeRightColor := (extractCheckerboardLink P_ext_reg scs_ext q_base).freeRightColor ++ [cR]
                numSecondComps := q_aug
                freeSurfComp := (extractCheckerboardLink P_ext_reg scs_ext q_base).freeSurfComp ++ [α] }) := by
    intro t_inact t_act idx_star cyc_star h_inact_abs h_act_abs hCycs_inact hIdx hCycs_act
      hEmb_raw_act C_star hC_len hC_xy hC_in
    obtain ⟨hEmb_inact_ext, hIso_star_inact⟩ := hP_ext_ball t_inact h_inact_abs
    obtain ⟨hEmb_act_ext, _hIso_star_act⟩ := hP_ext_ball t_act h_act_abs

    have hPolys_inact : rawSlicePolys R X t_inact = P_ext_at t_inact := by
      dsimp [rawSlicePolys, P_ext_at]; rw [hCycs_inact]
    have hPolys_act : rawSlicePolys R X t_act =
        (P_ext_at t_act).take idx_star ++ [C_star] ++ (P_ext_at t_act).drop idx_star := by
      dsimp [rawSlicePolys, P_ext_at, C_star]
      rw [hCycs_act, List.map_append, List.map_append, List.map_take, List.map_drop, List.map_singleton]
    have hIdx_P : idx_star ≤ (P_ext_at t_act).length := by rw [hP_ext_len]; exact hIdx
    obtain ⟨hRawActLen0, hGet_lt, hGet_eq, hGet_gt⟩ :=
      getD_insert_mid (P_ext_at t_act) C_star [] idx_star hIdx_P
    have hRawActLen : (rawSlicePolys R X t_act).length = M + 1 := by
      rw [hPolys_act, hRawActLen0, hP_ext_len]

    obtain ⟨σ_M, hσ_M⟩ := insert_to_end_perm M idx_star hIdx
    let σ_act : Equiv.Perm (Fin (rawSlicePolys R X t_act).length) :=
      (finCongr hRawActLen).trans (σ_M.trans (finCongr hRawActLen).symm)
    let Q_aug : List (List R3) := P_ext_at t_act ++ [C_star]

    have hOfFn_act : List.ofFn (fun i : Fin (rawSlicePolys R X t_act).length =>
        (rawSlicePolys R X t_act)[(σ_act i).val]'(σ_act i).isLt) = Q_aug := by
      have hQ_len : Q_aug.length = M + 1 := by simp [Q_aug, hP_ext_len]
      apply List.ext_getElem (by simp [hRawActLen, hQ_len])
      intro k hk₁ hk₂
      simp only [List.getElem_ofFn]
      have hk_M1 : k < M + 1 := by omega
      have hσ_val : (σ_act ⟨k, by omega⟩).val = (σ_M ⟨k, hk_M1⟩).val := by simp [σ_act]
      have h_lhs_getD : (rawSlicePolys R X t_act)[(σ_act ⟨k, by omega⟩).val]'
          (σ_act ⟨k, by omega⟩).isLt =
          (rawSlicePolys R X t_act).getD (σ_M ⟨k, hk_M1⟩).val [] := by
        rw [List.getD_eq_getElem _ [] (by rw [hRawActLen]; exact (σ_M ⟨k, hk_M1⟩).isLt)]
        congr 1
      rw [h_lhs_getD, hPolys_act]
      obtain ⟨hc1, hc2, hc3⟩ := hσ_M ⟨k, hk_M1⟩
      dsimp only at hc1 hc2 hc3
      by_cases hlt_idx : k < idx_star
      · rw [hc1 hlt_idx, hGet_lt k hlt_idx]
        have hk_ext : k < (P_ext_at t_act).length := by rw [hP_ext_len]; omega
        rw [List.getD_eq_getElem _ [] hk_ext]
        dsimp [Q_aug]
        rw [List.getElem_append_left hk_ext]
      · by_cases hlt_M : k < M
        · rw [hc2 (by omega) hlt_M, hGet_gt k (by omega) (by rw [hP_ext_len]; exact hlt_M)]
          have hk_ext : k < (P_ext_at t_act).length := by rw [hP_ext_len]; exact hlt_M
          rw [List.getD_eq_getElem _ [] hk_ext]
          dsimp [Q_aug]
          rw [List.getElem_append_left hk_ext]
        · have hk_eq_M : k = M := by omega
          subst hk_eq_M
          rw [hc3 rfl, hGet_eq]
          dsimp [Q_aug]
          rw [List.getElem_append_right (by rw [hP_ext_len])]
          simp [hP_ext_len]

    have hEmb_aug : IsEmbeddedPolygonalLink Q_aug := by
      rw [← hOfFn_act]
      exact emb_ofFn_perm (rawSlicePolys R X t_act) σ_act hEmb_raw_act

    obtain ⟨δ_2, hδ_2_pos, hBall_aug, _⟩ := hPertUncond Q_aug hEmb_aug
    let ε : ℝ := min (δ_pert_star / 2) (min δ_2 r₀)
    have hε_pos : 0 < ε :=
      lt_min (by linarith) (lt_min hδ_2_pos hr₀)
    have hε_le_pert : ε ≤ δ_pert_star / 2 := min_le_left _ _
    have hε_le_δ2 : ε ≤ δ_2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_le_r0 : ε ≤ r₀ := le_trans (min_le_right _ _) (min_le_right _ _)

    obtain ⟨_, _, _, hRegActFn⟩ := hPertUncond (P_ext_at t_act) hEmb_act_ext
    obtain ⟨P_ext_reg, hRegLen0, hRegCompLen0, hRegDist, hRegLink, _⟩ :=
      hRegActFn ε hε_pos
    have hRegLen : P_ext_reg.length = M := hRegLen0.trans (hP_ext_len t_act)

    
    have hRegCompLen_star : ∀ c < P_star.length,
        (P_ext_reg.getD c []).length = (P_star.getD c []).length := by
      intro c hc
      have hc_act : c < (P_ext_at t_act).length := by rw [hP_ext_len]; rwa [hP_star_len] at hc
      exact (hRegCompLen0 c hc_act).trans (hP_ext_comp_len t_act c hc)

    have hRegDist_star : ∀ c < P_star.length, ∀ k < (P_star.getD c []).length,
        ‖(P_ext_reg.getD c []).getD k 0 - (P_star.getD c []).getD k 0‖ <
          ε + η * M_lip := by
      intro c hc k hk
      have hc_act : c < (P_ext_at t_act).length := by rw [hP_ext_len]; rwa [hP_star_len] at hc
      have hk_act : k < ((P_ext_at t_act).getD c []).length := by
        rwa [hP_ext_comp_len t_act c hc]
      have hd1 := hRegDist c hc_act k hk_act
      have hd2 := hP_ext_vert_dist t_act c hc k hk
      have hd2' : ‖((P_ext_at t_act).getD c []).getD k 0 - (P_star.getD c []).getD k 0‖ ≤
          η * M_lip :=
        le_trans hd2 (mul_le_mul_of_nonneg_right h_act_abs (le_of_lt hM_pos))
      have htri : ‖(P_ext_reg.getD c []).getD k 0 - (P_star.getD c []).getD k 0‖ ≤
          ‖(P_ext_reg.getD c []).getD k 0 - ((P_ext_at t_act).getD c []).getD k 0‖ +
            ‖((P_ext_at t_act).getD c []).getD k 0 - (P_star.getD c []).getD k 0‖ := by
        simpa using norm_sub_le_norm_sub_add_norm_sub
          ((P_ext_reg.getD c []).getD k 0)
          (((P_ext_at t_act).getD c []).getD k 0)
          ((P_star.getD c []).getD k 0)
      linarith

    have hIso_star_reg : PLLinkIsotopic P_star P_ext_reg := by
      refine (hBall_star P_ext_reg (hRegLen.trans hP_star_len.symm) hRegCompLen_star ?_).2
      intro c hc k hk
      have hd := hRegDist_star c hc k hk
      linarith

    have hIso_inact_reg : PLLinkIsotopic (rawSlicePolys R X t_inact) P_ext_reg := by
      rw [hPolys_inact]
      exact Relation.ReflTransGen.trans (iso_symm hIso_star_inact) hIso_star_reg

    
    have hIso_aug_reg : PLLinkIsotopic Q_aug (P_ext_reg ++ [C_star]) := by
      have hQ_len : Q_aug.length = M + 1 := by simp [Q_aug, hP_ext_len]
      have hAug_len : (P_ext_reg ++ [C_star]).length = Q_aug.length := by
        simp [Q_aug, hRegLen, hP_ext_len]
      have hGetD_Q : ∀ c < M, Q_aug.getD c [] = (P_ext_at t_act).getD c [] := by
        intro c hc
        have hc1 : c < (P_ext_at t_act).length := by rw [hP_ext_len]; exact hc
        have hc2 : c < Q_aug.length := by omega
        rw [List.getD_eq_getElem _ [] hc2, List.getD_eq_getElem _ [] hc1]
        exact List.getElem_append_left hc1
      have hGetD_R : ∀ c < M, (P_ext_reg ++ [C_star]).getD c [] = P_ext_reg.getD c [] := by
        intro c hc
        have hc1 : c < P_ext_reg.length := by omega
        have hc2 : c < (P_ext_reg ++ [C_star]).length := by simp [hRegLen]; omega
        rw [List.getD_eq_getElem _ [] hc2, List.getD_eq_getElem _ [] hc1]
        exact List.getElem_append_left hc1
      have hGetD_QM : Q_aug.getD M [] = C_star := by
        have hM_lt : M < Q_aug.length := by omega
        rw [List.getD_eq_getElem _ [] hM_lt]
        dsimp [Q_aug]
        rw [List.getElem_append_right (by rw [hP_ext_len])]
        simp [hP_ext_len]
      have hGetD_RM : (P_ext_reg ++ [C_star]).getD M [] = C_star := by
        have hM_lt : M < (P_ext_reg ++ [C_star]).length := by simp [hRegLen]
        rw [List.getD_eq_getElem _ [] hM_lt, List.getElem_append_right (by rw [hRegLen])]
        simp [hRegLen]
      refine (hBall_aug (P_ext_reg ++ [C_star]) hAug_len ?_ ?_).2
      · intro c hc
        by_cases hlt : c < M
        · rw [hGetD_R c hlt, hGetD_Q c hlt]
          exact hRegCompLen0 c (by rw [hP_ext_len]; exact hlt)
        · have hcM : c = M := by omega
          subst hcM
          rw [hGetD_RM, hGetD_QM]
      · intro c hc k hk
        by_cases hlt : c < M
        · rw [hGetD_R c hlt, hGetD_Q c hlt]
          rw [hGetD_Q c hlt] at hk
          have hd := hRegDist c (by rw [hP_ext_len]; exact hlt) k hk
          linarith
        · have hcM : c = M := by omega
          subst hcM
          rw [hGetD_RM, hGetD_QM, sub_self, norm_zero]
          exact hδ_2_pos

    
    have hExtOut_reg : ∀ P ∈ P_ext_reg, ∀ x ∈ plPolyImage P, r₀ ≤ dist (projXY x) p_xy := by
      intro P hP x hx
      rw [List.mem_iff_getElem] at hP
      rcases hP with ⟨c, hc_reg, rfl⟩
      have hc_M : c < M := by omega
      have hc_star : c < P_star.length := by omega
      let P₀ := P_star[c]'hc_star
      have hP₀_in : P₀ ∈ P_star := List.getElem_mem hc_star
      have hP_getD : P_ext_reg.getD c [] = P_ext_reg[c]'hc_reg := List.getD_eq_getElem _ [] hc_reg
      have hP₀_getD : P_star.getD c [] = P₀ := List.getD_eq_getElem _ [] hc_star
      have hLen_eq : (P_ext_reg[c]'hc_reg).length = P₀.length := by
        rw [← hP_getD, ← hP₀_getD]
        exact hRegCompLen_star c hc_star
      have hP₀_pos : 0 < P₀.length := by
        have h3 := (hEmb_star.2.1 P₀ hP₀_in).1
        omega
      rcases hx with ⟨s, hs, rfl⟩
      have hs₀ : s ∈ Set.Ico (0 : ℝ) (P₀.length : ℝ) := by rwa [← hLen_eq]
      let x₀ := plCurve P₀ s
      have hx₀_in : x₀ ∈ plPolyImage P₀ := ⟨s, hs₀, rfl⟩
      have hClear₀ : 4 * r₀ ≤ dist (projXY x₀) p_xy := hClear_star P₀ hP₀_in x₀ hx₀_in
      have hCurveDist : ‖plCurve (P_ext_reg[c]'hc_reg) s - x₀‖ < 2 * r₀ := by
        apply plCurve_diff_lt (P_ext_reg[c]'hc_reg) P₀ (2 * r₀) (by linarith) hLen_eq hP₀_pos _ s
        intro k hk
        rw [← hP_getD, ← hP₀_getD]
        rw [← hP₀_getD] at hk
        have hd := hRegDist_star c hc_star k hk
        linarith
      have hProjDist : dist (projXY x₀) (projXY (plCurve (P_ext_reg[c]'hc_reg) s)) < 2 * r₀ := by
        rw [dist_comm]
        exact lt_of_le_of_lt (dist_projXY_le_norm _ _) hCurveDist
      have hTri : dist (projXY x₀) p_xy ≤
          dist (projXY x₀) (projXY (plCurve (P_ext_reg[c]'hc_reg) s)) +
            dist (projXY (plCurve (P_ext_reg[c]'hc_reg) s)) p_xy := dist_triangle _ _ _
      linarith

    
    obtain ⟨hReg_aug, hExtract_aug⟩ :=
      isolated_free_circle_extraction P_ext_reg C_star p_xy r₀ hRegLink hC_len hC_xy hr₀
        hExtOut_reg hC_in

    
    have hSurfPerm : ∀ τ : ℕ → ℕ,
        List.ofFn (fun i : Fin (rawSlicePolys R X t_act).length =>
          τ ((rawSliceSurfComps R X t_act).getD (σ_act i).val 0)) =
          (cycs_ext.map (fun cyc => τ (surfLabel t_act cyc))) ++ [τ (surfLabel t_act cyc_star)] := by
      intro τ
      let scs_base := cycs_ext.map (surfLabel t_act)
      have hScs_base_len : scs_base.length = M := List.length_map _
      let scs_mapped := cycs_ext.map (fun cyc => τ (surfLabel t_act cyc))
      have hScs_mapped_len : scs_mapped.length = M := List.length_map _
      have hScs_act : rawSliceSurfComps R X t_act =
          scs_base.take idx_star ++ [surfLabel t_act cyc_star] ++ scs_base.drop idx_star := by
        have hRawSurfEq : rawSliceSurfComps R X t_act =
            (rawSliceEdgeCycles R X t_act).map (surfLabel t_act) := by
          unfold rawSliceSurfComps
          apply List.map_congr_left
          intro c _
          cases c <;> rfl
        dsimp only [scs_base]
        rw [hRawSurfEq, hCycs_act, List.map_append, List.map_append, List.map_take, List.map_drop,
            List.map_singleton]
      have hIdx_scs : idx_star ≤ scs_base.length := by rw [hScs_base_len]; exact hIdx
      obtain ⟨_, hS_lt, hS_eq, hS_gt⟩ :=
        getD_insert_mid scs_base (surfLabel t_act cyc_star) 0 idx_star hIdx_scs
      change List.ofFn _ = scs_mapped ++ [τ (surfLabel t_act cyc_star)]
      apply List.ext_getElem (by simp [hRawActLen, hScs_mapped_len])
      intro k hk₁ hk₂
      simp only [List.getElem_ofFn]
      have hk_M1 : k < M + 1 := by simpa [hScs_mapped_len] using hk₂
      have hk_raw : k < (rawSlicePolys R X t_act).length := by rw [hRawActLen]; exact hk_M1
      have hσ_val : (σ_act ⟨k, hk_raw⟩).val = (σ_M ⟨k, hk_M1⟩).val := by simp [σ_act]
      rw [hσ_val, hScs_act]
      obtain ⟨hc1, hc2, hc3⟩ := hσ_M ⟨k, hk_M1⟩
      dsimp only at hc1 hc2 hc3
      by_cases hlt_idx : k < idx_star
      · rw [hc1 hlt_idx, hS_lt k hlt_idx]
        have hk_M : k < M := lt_of_lt_of_le hlt_idx hIdx
        have hk_sb : k < scs_base.length := by rw [hScs_base_len]; exact hk_M
        have hk_sm : k < scs_mapped.length := by rw [hScs_mapped_len]; exact hk_M
        rw [List.getD_eq_getElem _ 0 hk_sb, List.getElem_append_left hk_sm]
        simp only [scs_base, scs_mapped, List.getElem_map]
      · by_cases hlt_M : k < M
        · have hk_sb : k < scs_base.length := by rw [hScs_base_len]; exact hlt_M
          have hk_sm : k < scs_mapped.length := by rw [hScs_mapped_len]; exact hlt_M
          rw [hc2 (by omega) hlt_M, hS_gt k (by omega) hk_sb,
              List.getD_eq_getElem _ 0 hk_sb, List.getElem_append_left hk_sm]
          simp only [scs_base, scs_mapped, List.getElem_map]
        · have hk_eq_M : k = M := by omega
          subst hk_eq_M
          rw [hc3 rfl, hS_eq, List.getElem_append_right (by rw [hScs_mapped_len])]
          simp [hScs_mapped_len]

    exact ⟨P_ext_reg, σ_act, hRegLen, hRegLink, hReg_aug, hIso_inact_reg,
      hOfFn_act.symm ▸ hIso_aug_reg, hSurfPerm, hExtract_aug⟩

  
  rcases hDichot with ⟨hMinLk, hMinCycs⟩ | ⟨hMaxLk, hMaxCycs⟩
  · 
    obtain ⟨hCycs_m, idx_star, cyc_star, k₀, hIdx, hk₀, hCycStar_eq, hCycs_p⟩ :=
      hMinCycs η hη_mem
    change rawSliceEdgeCycles R X t_m = cycs_ext at hCycs_m
    change idx_star ≤ M at hIdx
    change rawSliceEdgeCycles R X t_p =
      cycs_ext.take idx_star ++ [cyc_star] ++ cycs_ext.drop idx_star at hCycs_p
    obtain ⟨hq_p_eq, τ, hτ_0, hτ_bij, hτ_v₀, hτ_low⟩ := hSublevelTrans.1 hMinLk
    change q_p = q_m + 1 at hq_p_eq
    change Set.BijOn τ (Set.Icc 1 (q_m + 1)) (Set.Icc 1 (q_m + 1)) at hτ_bij
    change τ (sublevelCompIdx R X t_p v₀) = q_m + 1 at hτ_v₀
    let C_star : List R3 := cyc_star.map (plLevelPt X t_p)
    obtain ⟨hC_len6, hC_xy⟩ := by
      have h := (hStarXYInj η hη_mem k₀ hk₀).1 hMinLk
      dsimp only at h
      rwa [← hCycStar_eq] at h
    change C_star.length = 6 at hC_len6
    have hC_in : ∀ q ∈ C_star, dist (projXY q) p_xy < r₀ / 2 := by
      intro q hq
      dsimp only [C_star] at hq
      rw [hCycStar_eq, List.mem_map] at hq
      rcases hq with ⟨e, he, rfl⟩
      rw [List.mem_map] at he
      rcases he with ⟨m, hm, rfl⟩
      have hidx_lt : (k₀ + 6 - m) % 6 < (hexPolarLink R v₀).length := by
        rw [hLink0.1]; exact Nat.mod_lt _ (by decide)
      have hu_mem : (hexPolarLink R v₀).getD ((k₀ + 6 - m) % 6) 0 ∈ hexPolarLink R v₀ := by
        rw [List.getD_eq_getElem _ 0 hidx_lt]
        exact List.getElem_mem hidx_lt
      exact (hStarIn_η η hη_mem_star _ hu_mem).1

    obtain ⟨P_ext_reg, σ_p, hRegLen, hReg_m, hReg_p, hIso_m, hIso_p, hSurfPerm_p, hExtract⟩ :=
      hStage34 t_m t_p idx_star cyc_star
        (by dsimp [t_m]; rw [abs_le]; constructor <;> linarith)
        (by dsimp [t_p]; rw [abs_le]; constructor <;> linarith)
        hCycs_m hIdx hCycs_p hRegSlice_p.1 (by rw [hC_len6]; decide) hC_xy hC_in

    let P_m := P_ext_reg
    let scs_m := rawSliceSurfComps R X t_m
    let P_p := P_ext_reg ++ [C_star]
    let scs_p := scs_m ++ [q_m + 1]

    have hRawM_len : (rawSlicePolys R X t_m).length = M := by
      dsimp only [rawSlicePolys]; rw [hCycs_m, List.length_map]
    have hSurf_m : IsValidSurfLabeling P_m scs_m q_m := by
      rcases hRegSlice_m.2 with ⟨hlen, hle, hsurj⟩
      exact ⟨hlen.trans (hRawM_len.trans hRegLen.symm), hle, hsurj⟩
    have hSurf_p : IsValidSurfLabeling P_p scs_p q_p := by
      refine ⟨by dsimp only [P_p, scs_p]; rw [List.length_append, List.length_append, hSurf_m.1]; rfl, ?_, ?_⟩
      · intro α hα
        rw [hq_p_eq]
        dsimp only [scs_p] at hα
        simp only [List.mem_append, List.mem_singleton] at hα
        rcases hα with hα_m | rfl
        · exact le_trans (hSurf_m.2.1 α hα_m) (Nat.le_succ _)
        · exact le_rfl
      · intro α hα
        rw [hq_p_eq] at hα
        dsimp only [scs_p]
        simp only [List.mem_append, List.mem_singleton]
        by_cases hlt : α ≤ q_m
        · exact Or.inl (hSurf_m.2.2 α hlt)
        · exact Or.inr (by omega)

    have hEquiv_m : PermutedLinkEquiv
        (rawSlicePolys R X t_m) scs_m q_m P_m scs_m q_m := by
      refine ⟨rfl, Equiv.refl _, id, rfl, Set.bijOn_id _, ?_, ?_⟩
      · have heq : List.ofFn (fun i : Fin (rawSlicePolys R X t_m).length =>
            (rawSlicePolys R X t_m)[(Equiv.refl _ i).val]'(Equiv.refl _ i).isLt) =
            rawSlicePolys R X t_m := by
          apply List.ext_getElem (by simp)
          intro k _ _; simp
        rwa [heq]
      · have hScsM_len : scs_m.length = (rawSlicePolys R X t_m).length := hRegSlice_m.2.1
        apply List.ext_getElem (by simp [hScsM_len])
        intro k hk₁ _
        simp only [List.getElem_ofFn, Equiv.refl_apply, id_eq]
        exact (List.getD_eq_getElem scs_m 0 hk₁).symm

    have hEquiv_p : PermutedLinkEquiv
        (rawSlicePolys R X t_p) (rawSliceSurfComps R X t_p) q_p P_p scs_p q_p := by
      have hτ_bij_p : Set.BijOn τ (Set.Icc 1 q_p) (Set.Icc 1 q_p) := by
        rwa [hq_p_eq]
      refine ⟨rfl, σ_p, τ, hτ_0, hτ_bij_p, hIso_p, ?_⟩
      rw [hSurfPerm_p τ]
      have hMapEq : cycs_ext.map (fun cyc => τ (surfLabel t_p cyc)) = scs_m := by
        dsimp only [scs_m, rawSliceSurfComps]
        rw [hCycs_m]
        apply List.map_congr_left
        intro cyc hcyc
        obtain ⟨e, tl, rfl, heV, heNe, heTm⟩ := hExtCycHeadLow cyc hcyc
        dsimp only [surfLabel]
        exact hτ_low e.2 heV heNe heTm
      have hStarEq : τ (surfLabel t_p cyc_star) = q_m + 1 := by
        have hRange6 : List.range 6 = 0 :: [1, 2, 3, 4, 5] := by decide
        rw [hCycStar_eq, hRange6, List.map_cons]
        dsimp only [surfLabel]
        exact hτ_v₀
      rw [hMapEq, hStarEq]

    obtain ⟨cR, hExtEq⟩ := hExtract scs_m (q_m + 1) q_m q_p hSurf_m.1
    let L_m := extractCheckerboardLink P_m scs_m q_m
    let L_p := extractCheckerboardLink P_p scs_p q_p
    have hVal_m : IsValidCheckerboardLink L_m := hExtValid P_m scs_m q_m hReg_m hSurf_m
    have hVal_p : IsValidCheckerboardLink L_p := hExtValid P_p scs_p q_p hReg_p hSurf_p
    have hLm_ns : L_m.numSecondComps = q_m := by unfold L_m extractCheckerboardLink; rfl
    have hBirthEq : L_p =
        { L_m with
          numFree := L_m.numFree + 1
          freeRightColor := L_m.freeRightColor ++ [cR]
          numSecondComps := L_m.numSecondComps + 1
          freeSurfComp := L_m.freeSurfComp ++ [L_m.numSecondComps + 1] } := by
      change extractCheckerboardLink (P_ext_reg ++ [C_star]) (scs_m ++ [q_m + 1]) q_p = _
      rw [hExtEq]
      dsimp only
      change ({ L_m with
        numFree := L_m.numFree + 1
        freeRightColor := L_m.freeRightColor ++ [cR]
        numSecondComps := q_p
        freeSurfComp := L_m.freeSurfComp ++ [q_m + 1] } : CheckerboardLink) = _
      rw [hq_p_eq, ← hLm_ns]
    have hStep : ElementaryMovieStep L_m L_p 1 := by
      rw [hBirthEq]
      exact ElementaryMovieStep.morseBirth L_m cR
    have hMov : CheckerboardMovie L_m L_p 1 := by
      simpa using CheckerboardMovie.step L_m L_p L_p 1 0 hVal_m hVal_p hStep
        (CheckerboardMovie.refl L_p hVal_p)

    refine ⟨η, hη_mem, P_m, P_p, scs_m, scs_p, hReg_m, hReg_p,
      hSurf_m, hSurf_p, hEquiv_m, hEquiv_p, ?_⟩
    rwa [hDeg1]

  · 
    obtain ⟨hCycs_p, idx_star, cyc_star, k₀, hIdx, hk₀, hCycStar_eq, hCycs_m⟩ :=
      hMaxCycs η hη_mem
    change rawSliceEdgeCycles R X t_p = cycs_ext at hCycs_p
    change idx_star ≤ M at hIdx
    change rawSliceEdgeCycles R X t_m =
      cycs_ext.take idx_star ++ [cyc_star] ++ cycs_ext.drop idx_star at hCycs_m
    obtain ⟨hq_eq, hα_le, hα_lk, τ, hτ_0, hτ_bij, hτ_low⟩ := hSublevelTrans.2 hMaxLk
    let α_star : ℕ := sublevelCompIdx R X t_m ((hexPolarLink R v₀).getD 0 0)
    change q_p = q_m at hq_eq
    change α_star ≤ q_m at hα_le
    change Set.BijOn τ (Set.Icc 1 q_m) (Set.Icc 1 q_m) at hτ_bij
    let C_star : List R3 := cyc_star.map (plLevelPt X t_m)
    obtain ⟨hC_len6, hC_xy⟩ := by
      have h := (hStarXYInj η hη_mem k₀ hk₀).2 hMaxLk
      dsimp only at h
      rwa [← hCycStar_eq] at h
    change C_star.length = 6 at hC_len6
    have hC_in : ∀ q ∈ C_star, dist (projXY q) p_xy < r₀ / 2 := by
      intro q hq
      dsimp only [C_star] at hq
      rw [hCycStar_eq, List.mem_map] at hq
      rcases hq with ⟨e, he, rfl⟩
      rw [List.mem_map] at he
      rcases he with ⟨m, hm, rfl⟩
      have hidx_lt : (k₀ + m) % 6 < (hexPolarLink R v₀).length := by
        rw [hLink0.1]; exact Nat.mod_lt _ (by decide)
      have hu_mem : (hexPolarLink R v₀).getD ((k₀ + m) % 6) 0 ∈ hexPolarLink R v₀ := by
        rw [List.getD_eq_getElem _ 0 hidx_lt]
        exact List.getElem_mem hidx_lt
      exact (hStarIn_η η hη_mem_star _ hu_mem).2

    obtain ⟨P_ext_reg, σ_m, hRegLen, hReg_p, hReg_m, hIso_p, hIso_m, hSurfPerm_m, hExtract⟩ :=
      hStage34 t_p t_m idx_star cyc_star
        (by dsimp [t_p]; rw [abs_le]; constructor <;> linarith)
        (by dsimp [t_m]; rw [abs_le]; constructor <;> linarith)
        hCycs_p hIdx hCycs_m hRegSlice_m.1 (by rw [hC_len6]; decide) hC_xy hC_in

    let scs_ext : List ℕ := cycs_ext.map (surfLabel t_m)
    let P_p := P_ext_reg
    let scs_p := scs_ext
    let P_m := P_ext_reg ++ [C_star]
    let scs_m := scs_ext ++ [α_star]

    have hScs_ext_eq : scs_ext = (rawSliceSurfComps R X t_p).map τ := by
      dsimp only [scs_ext, rawSliceSurfComps]
      rw [hCycs_p, List.map_map]
      apply List.map_congr_left
      intro cyc hcyc
      obtain ⟨e, tl, rfl, heV, heNe, heTm⟩ := hExtCycHeadLow cyc hcyc
      dsimp only [Function.comp, surfLabel]
      exact (hτ_low e.2 heV heNe heTm).symm

    have hRawP_len : (rawSlicePolys R X t_p).length = M := by
      dsimp only [rawSlicePolys]; rw [hCycs_p, List.length_map]

    have hScs_ext_len : scs_ext.length = M := List.length_map _

    have hSurf_p : IsValidSurfLabeling P_p scs_p q_p := by
      rcases hRegSlice_p.2 with ⟨hlen_raw, hle_raw, hsurj_raw⟩
      change ∀ α ∈ rawSliceSurfComps R X t_p, α ≤ q_p at hle_raw
      change ∀ α ≤ q_p, α ∈ rawSliceSurfComps R X t_p at hsurj_raw
      refine ⟨by dsimp only [scs_p, P_p]; rw [hScs_ext_len, hRegLen], ?_, ?_⟩
      · intro β hβ
        dsimp only [scs_p] at hβ
        rw [hScs_ext_eq, List.mem_map] at hβ
        rcases hβ with ⟨γ, hγ_in, rfl⟩
        have hγ_le : γ ≤ q_m := by rw [← hq_eq]; exact hle_raw γ hγ_in
        by_cases hγ0 : γ = 0
        · subst hγ0; rw [hτ_0]; exact Nat.zero_le _
        · have hτγ_mem := hτ_bij.mapsTo ⟨by omega, hγ_le⟩
          rw [hq_eq]
          exact hτγ_mem.2
      · intro β hβ
        dsimp only [scs_p]
        rw [hScs_ext_eq, List.mem_map]
        have hβ_m : β ≤ q_m := by rwa [← hq_eq]
        by_cases hβ0 : β = 0
        · subst hβ0
          exact ⟨0, hsurj_raw 0 (Nat.zero_le _), hτ_0⟩
        · obtain ⟨γ, hγ_mem, hτγ⟩ := hτ_bij.surjOn ⟨by omega, hβ_m⟩
          exact ⟨γ, hsurj_raw γ (by rw [hq_eq]; exact hγ_mem.2), hτγ⟩

    have hSurf_m : IsValidSurfLabeling P_m scs_m q_m := by
      refine ⟨by dsimp only [P_m, scs_m]; simp [hScs_ext_len, hRegLen], ?_, ?_⟩
      · intro β hβ
        dsimp only [scs_m] at hβ
        simp only [List.mem_append, List.mem_singleton] at hβ
        rcases hβ with hβ_ext | rfl
        · rw [← hq_eq]; exact hSurf_p.2.1 β hβ_ext
        · exact hα_le
      · intro β hβ
        dsimp only [scs_m]
        simp only [List.mem_append, List.mem_singleton]
        exact Or.inl (hSurf_p.2.2 β (by rwa [hq_eq]))

    have hEquiv_p : PermutedLinkEquiv
        (rawSlicePolys R X t_p) (rawSliceSurfComps R X t_p) q_p P_p scs_p q_p := by
      have hτ_bij_p : Set.BijOn τ (Set.Icc 1 q_p) (Set.Icc 1 q_p) := by
        rwa [hq_eq]
      refine ⟨rfl, Equiv.refl _, τ, hτ_0, hτ_bij_p, ?_, ?_⟩
      · have heq : List.ofFn (fun i : Fin (rawSlicePolys R X t_p).length =>
            (rawSlicePolys R X t_p)[(Equiv.refl _ i).val]'(Equiv.refl _ i).isLt) =
            rawSlicePolys R X t_p := by
          apply List.ext_getElem (by simp)
          intro k _ _; simp
        rwa [heq]
      · dsimp only [scs_p]
        rw [hScs_ext_eq]
        apply List.ext_getElem (by simp [hRegSlice_p.2.1])
        intro k hk₁ _
        rw [List.length_map] at hk₁
        simp only [List.getElem_map, List.getElem_ofFn, Equiv.refl_apply]
        rw [List.getD_eq_getElem _ 0 hk₁]

    have hEquiv_m : PermutedLinkEquiv
        (rawSlicePolys R X t_m) (rawSliceSurfComps R X t_m) q_m P_m scs_m q_m := by
      refine ⟨rfl, σ_m, id, rfl, Set.bijOn_id _, hIso_m, ?_⟩
      rw [hSurfPerm_m id]
      have hStarEq : surfLabel t_m cyc_star = α_star := by
        have hRange6 : List.range 6 = 0 :: [1, 2, 3, 4, 5] := by decide
        rw [hCycStar_eq, hRange6, List.map_cons]
        dsimp only [surfLabel]
        have hk₀_mod : (k₀ + 0) % 6 = k₀ := Nat.mod_eq_of_lt (by omega)
        rw [hk₀_mod]
        have hk₀_len : k₀ < (hexPolarLink R v₀).length := by rw [hLink0.1]; exact hk₀
        have hu_mem : (hexPolarLink R v₀).getD k₀ 0 ∈ hexPolarLink R v₀ := by
          rw [List.getD_eq_getElem _ 0 hk₀_len]
          exact List.getElem_mem hk₀_len
        exact hα_lk _ hu_mem
      dsimp only [id_eq]
      rw [hStarEq]

    obtain ⟨cR, hExtEq⟩ := hExtract scs_ext α_star q_p q_m (hScs_ext_len.trans hRegLen.symm)
    let L_p := extractCheckerboardLink P_p scs_p q_p
    let L_m := extractCheckerboardLink P_m scs_m q_m
    have hVal_p : IsValidCheckerboardLink L_p := hExtValid P_p scs_p q_p hReg_p hSurf_p
    have hVal_m : IsValidCheckerboardLink L_m := hExtValid P_m scs_m q_m hReg_m hSurf_m
    have hLp_ns : L_p.numSecondComps = q_p := by unfold L_p extractCheckerboardLink; rfl
    have hLm_eq : L_m =
        { L_p with
          numFree := L_p.numFree + 1
          freeRightColor := L_p.freeRightColor ++ [cR]
          numSecondComps := q_m
          freeSurfComp := L_p.freeSurfComp ++ [α_star] } := hExtEq

    have hVal_p_copy := hVal_p
    rcases hVal_p_copy with ⟨hCrOrFree, _hCC_len, hFRC_len, _hPSC_len, hFSC_len, _, _, _, _, _, _, hSurfAll⟩

    have hf : 1 ≤ L_m.numFree := by rw [hLm_eq]; dsimp; omega
    have hNonEmpty : 1 ≤ L_m.crossings.length ∨ 2 ≤ L_m.numFree := by
      rw [hLm_eq]
      dsimp only
      rcases hCrOrFree with ⟨_, hf1⟩ | ⟨hWF, _⟩
      · exact Or.inr (by omega)
      · left
        by_contra h0
        have hnil : L_p.crossings = [] := List.eq_nil_of_length_eq_zero (by omega)
        unfold IsWellFormedDiagram isWellFormedDiagramBool at hWF
        rw [hnil] at hWF
        cases hWF
    have hSubFree : L_m.numFree - 1 = L_p.numFree := by rw [hLm_eq]; rfl
    have hTake_FSC : (L_p.freeSurfComp ++ [α_star]).take L_p.numFree = L_p.freeSurfComp := by
      rw [← hFSC_len]
      exact List.take_left
    have hTake_FRC : (L_p.freeRightColor ++ [cR]).take L_p.numFree = L_p.freeRightColor := by
      rw [← hFRC_len]
      exact List.take_left
    have hKeep : L_m.freeSurfComp.getD (L_m.numFree - 1) 0 ∈
        L_m.portSurfComp ++ L_m.freeSurfComp.take (L_m.numFree - 1) := by
      rw [hSubFree, hLm_eq]
      dsimp only
      rw [hTake_FSC]
      have hGetLast : (L_p.freeSurfComp ++ [α_star]).getD L_p.numFree 0 = α_star := by
        rw [← hFSC_len]
        have hlt : L_p.freeSurfComp.length < (L_p.freeSurfComp ++ [α_star]).length := by simp
        rw [List.getD_eq_getElem _ 0 hlt, List.getElem_append_right le_rfl]
        simp
      rw [hGetLast]
      exact hSurfAll α_star (by rw [hLp_ns, hq_eq]; exact hα_le)

    have hqm_eq_lp : q_m = L_p.numSecondComps := by rw [hLp_ns, hq_eq]
    have hDeathTarget :
        { L_m with
          numFree := L_m.numFree - 1
          freeRightColor := L_m.freeRightColor.take (L_m.numFree - 1)
          freeSurfComp := L_m.freeSurfComp.take (L_m.numFree - 1) } = L_p := by
      rw [hSubFree, hLm_eq]
      dsimp only
      rw [hTake_FRC, hTake_FSC, hqm_eq_lp]

    have hStep : ElementaryMovieStep L_m L_p 1 := by
      rw [← hDeathTarget]
      exact ElementaryMovieStep.morseDeath L_m hf hNonEmpty hKeep
    have hMov : CheckerboardMovie L_m L_p 1 := by
      simpa using CheckerboardMovie.step L_m L_p L_p 1 0 hVal_m hVal_p hStep
        (CheckerboardMovie.refl L_p hVal_p)

    refine ⟨η, hη_mem, P_m, P_p, scs_m, scs_p, hReg_m, hReg_p,
      hSurf_m, hSurf_p, hEquiv_m, hEquiv_p, ?_⟩
    rwa [hDeg1]


theorem saddle_link_runs_and_star_transitions (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ : ℕ) (δ_win : ℝ)
    (hBdy : ∀ w, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → (X w).2 = 0)
    (hTriV : ∀ T ∈ hexPolarTriangles R,
      T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧
      T.2.2 < hexPolarNumVerts R ∧ List.Nodup [T.1, T.2.1, T.2.2])
    (hDirNd : (hexPolarDirEdges R).Nodup)
    (hv₀ : v₀ < hexPolarNumIntVerts R)
    (hLink6 : (hexPolarLink R v₀).length = 6 ∧ (hexPolarLink R v₀).Nodup)
    (hLinkTri : ∀ m < 6,
      triMemStar R v₀ ((hexPolarLink R v₀).getD m 0) ((hexPolarLink R v₀).getD ((m + 1) % 6) 0))
    (hc : plSignChanges R X v₀ = 4 ∨ plSignChanges R X v₀ = 6)
    (hδ_pos : 0 < δ_win) (hδ_lt : δ_win < (X v₀).2)
    (h_sep : ∀ u < hexPolarNumIntVerts R, u ≠ v₀ → δ_win < |(X u).2 - (X v₀).2|) :
    let k := plSignChanges R X v₀ / 2
    let tStar := (X v₀).2
    let t₀_m := tStar - δ_win / 2
    let t₀_p := tStar + δ_win / 2
    ∃ (hk : k = 2 ∨ k = 3)
      (bdyEdges : Fin (2 * k) → ℕ × ℕ)
      (lowRuns highRuns : Fin k → List ℕ),
      2 * k = plSignChanges R X v₀ ∧
      Function.Injective bdyEdges ∧
      (∀ s : Fin (2 * k),
        (bdyEdges s).1 < hexPolarNumVerts R ∧ (bdyEdges s).2 < hexPolarNumVerts R ∧
        (bdyEdges s).1 ≠ v₀ ∧ (bdyEdges s).2 ≠ v₀ ∧
        tStar + δ_win < (X (bdyEdges s).1).2 ∧ (X (bdyEdges s).2).2 < tStar - δ_win) ∧
      (∀ j : Fin k,
        1 ≤ (lowRuns j).length ∧ 1 ≤ (highRuns j).length ∧
        (k = 3 → (lowRuns j).length = 1 ∧ (highRuns j).length = 1) ∧
        (∀ u ∈ lowRuns j,
          u ∈ hexPolarLink R v₀ ∧ u < hexPolarNumVerts R ∧ u ≠ v₀ ∧ (X u).2 < tStar - δ_win) ∧
        (∀ w ∈ highRuns j,
          w ∈ hexPolarLink R v₀ ∧ w < hexPolarNumVerts R ∧ w ≠ v₀ ∧ tStar + δ_win < (X w).2)) ∧
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
        List.Disjoint (lowRuns j₁) (lowRuns j₂) ∧ List.Disjoint (highRuns j₁) (highRuns j₂)) ∧
      (∀ j : Fin k,
        let eIn := bdyEdges ⟨2 * j.val, by omega⟩
        let eOut := bdyEdges ⟨2 * j.val + 1, by omega⟩
        let jNext : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
        let eInNext := bdyEdges ⟨2 * jNext.val, by omega⟩
        (lowRuns j).Nodup ∧ (highRuns j).Nodup ∧
        (lowRuns j).getD 0 0 = eIn.2 ∧
        (lowRuns j).getD ((lowRuns j).length - 1) 0 = eOut.2 ∧
        (highRuns j).getD 0 0 = eOut.1 ∧
        (highRuns j).getD ((highRuns j).length - 1) 0 = eInNext.1 ∧
        triMemStar R v₀ eIn.1 ((lowRuns j).getD 0 0) ∧
        triMemStar R v₀ ((lowRuns j).getD ((lowRuns j).length - 1) 0) eOut.1 ∧
        triMemStar R v₀ ((highRuns j).getD ((highRuns j).length - 1) 0) eInNext.2 ∧
        (∀ r : ℕ, r + 1 < (lowRuns j).length →
          triMemStar R v₀ ((lowRuns j).getD r 0) ((lowRuns j).getD (r + 1) 0)) ∧
        (∀ r : ℕ, r + 1 < (highRuns j).length →
          triMemStar R v₀ ((highRuns j).getD r 0) ((highRuns j).getD (r + 1) 0))) ∧
      (∀ T ∈ hexPolarTriangles R, v₀ ∈ [T.1, T.2.1, T.2.2] →
        ∀ u ∈ [T.1, T.2.1, T.2.2], u ≠ v₀ → u ∈ hexPolarLink R v₀) ∧
      (∀ u ∈ hexPolarLink R v₀,
        ((X u).2 < tStar → ∃ j : Fin k, u ∈ lowRuns j) ∧
        (tStar < (X u).2 → ∃ j : Fin k, u ∈ highRuns j)) ∧
      (∀ T ∈ hexPolarTriangles R, ∀ e ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)],
        v₀ ∉ [e.1, e.2] → tStar < (X e.1).2 → (X e.2).2 < tStar →
        (v₀ ∈ [T.1, T.2.1, T.2.2] ↔ ∃ j : Fin k, e = bdyEdges ⟨2 * j.val, by omega⟩)) ∧
      (∀ T ∈ hexPolarTriangles R, v₀ ∉ [T.1, T.2.1, T.2.2] →
        ∀ j : Fin k,
          ((bdyEdges ⟨2 * j.val + 1, by omega⟩).2, (bdyEdges ⟨2 * j.val + 1, by omega⟩).1) ∉
            [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]) ∧
      (∀ e ∈ activeMeshEdges R X t₀_m,
        v₀ ∈ [e.1, e.2] ↔ ∃ j : Fin k, ∃ u ∈ lowRuns j, e = (v₀, u)) ∧
      (∀ j : Fin k, ∀ u ∈ lowRuns j, (v₀, u) ∈ activeMeshEdges R X t₀_m) ∧
      (∀ j : Fin k,
        nextActiveEdge R X t₀_m (bdyEdges ⟨2 * j.val, by omega⟩) =
          (v₀, (lowRuns j).getD 0 0) ∧
        (∀ r : ℕ, r + 1 < (lowRuns j).length →
          nextActiveEdge R X t₀_m (v₀, (lowRuns j).getD r 0) =
            (v₀, (lowRuns j).getD (r + 1) 0)) ∧
        nextActiveEdge R X t₀_m (v₀, (lowRuns j).getD ((lowRuns j).length - 1) 0) =
          bdyEdges ⟨2 * j.val + 1, by omega⟩) ∧
      (∀ e ∈ activeMeshEdges R X t₀_p,
        v₀ ∈ [e.1, e.2] ↔ ∃ j_hi : Fin k, ∃ w ∈ highRuns j_hi, e = (w, v₀)) ∧
      (∀ j_hi : Fin k, ∀ w ∈ highRuns j_hi, (w, v₀) ∈ activeMeshEdges R X t₀_p) ∧
      (∀ j_in : Fin k,
        let j_hi : Fin k := ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
        let hrRev := (highRuns j_hi).reverse
        nextActiveEdge R X t₀_p (bdyEdges ⟨2 * j_in.val, by omega⟩) =
          (hrRev.getD 0 0, v₀) ∧
        (∀ r : ℕ, r + 1 < hrRev.length →
          nextActiveEdge R X t₀_p (hrRev.getD r 0, v₀) =
            (hrRev.getD (r + 1) 0, v₀)) ∧
        nextActiveEdge R X t₀_p (hrRev.getD (hrRev.length - 1) 0, v₀) =
          bdyEdges ⟨2 * j_hi.val + 1, by omega⟩) :=
by
  intro k tStar t₀_m t₀_p
  let lk := hexPolarLink R v₀
  let triEdges : ℕ × ℕ × ℕ → List (ℕ × ℕ) := fun T => [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]

  have cdec_true : ∀ {P : Prop} {inst : Decidable P}, P → @decide P inst = true :=
    fun {_} {inst} h => @decide_eq_true _ inst h
  have cdec_false : ∀ {P : Prop} {inst : Decidable P}, ¬ P → @decide P inst = false :=
    fun {_} {inst} h => @decide_eq_false _ inst h

  have nodup_map_inj : ∀ {α β : Type} (xs : List α) (f : α → β),
      xs.Nodup → (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) → (xs.map f).Nodup := by
    intro α β xs f hnd hinj
    induction xs with
    | nil => exact List.nodup_nil
    | cons x rest ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2 (fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb]))⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨y, hy, hfy⟩
        have hyx : y = x := hinj y (by simp [hy]) x (by simp) hfy
        exact hnd.1 (hyx ▸ hy)

  
  
  
  have hLkV : ∀ m < 6, lk.getD m 0 < hexPolarNumVerts R ∧ lk.getD m 0 ≠ v₀ := by
    intro m hm
    have htri := hLinkTri m hm
    unfold triMemStar at htri
    rcases htri with h1 | h2 | h3
    · obtain ⟨_, hu1, _, hnd⟩ := hTriV _ h1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      exact ⟨hu1, fun heq => hnd.1 (Or.inl heq.symm)⟩
    · obtain ⟨hu1, _, _, hnd⟩ := hTriV _ h2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      exact ⟨hu1, fun heq => hnd.1 (Or.inr heq)⟩
    · obtain ⟨_, _, hu1, hnd⟩ := hTriV _ h3
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      exact ⟨hu1, fun heq => hnd.2.1 heq.symm⟩

  have hLkMem : ∀ m < 6, lk.getD m 0 ∈ lk := by
    intro m hm
    have hm_len : m < lk.length := by rw [hLink6.1]; exact hm
    rw [List.getD_eq_getElem lk 0 hm_len]
    exact List.getElem_mem hm_len

  have hFlatTriProps : ∀ ts : List (ℕ × ℕ × ℕ),
      (ts.flatMap triEdges).Nodup →
      ts.Nodup ∧ (∀ T₁ ∈ ts, ∀ T₂ ∈ ts, ∀ e ∈ triEdges T₁, e ∈ triEdges T₂ → T₁ = T₂) := by
    intro ts
    induction ts with
    | nil =>
        intro _
        exact ⟨List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons T rest ih =>
        intro hnd
        rw [List.flatMap_cons, List.nodup_append] at hnd
        obtain ⟨_, hndRest, hdisj⟩ := hnd
        obtain ⟨hRestNd, hRestOwn⟩ := ih hndRest
        refine ⟨List.nodup_cons.mpr ⟨?_, hRestNd⟩, ?_⟩
        · intro hT_in
          have he1 : (T.1, T.2.1) ∈ triEdges T := by simp [triEdges]
          have he2 : (T.1, T.2.1) ∈ rest.flatMap triEdges :=
            List.mem_flatMap.mpr ⟨T, hT_in, he1⟩
          exact hdisj _ he1 _ he2 rfl
        · intro T₁ hT₁ T₂ hT₂ e he₁ he₂
          simp only [List.mem_cons] at hT₁ hT₂
          rcases hT₁ with rfl | h₁ <;> rcases hT₂ with rfl | h₂
          · rfl
          · exact False.elim (hdisj e he₁ e (List.mem_flatMap.mpr ⟨T₂, h₂, he₂⟩) rfl)
          · exact False.elim (hdisj e he₂ e (List.mem_flatMap.mpr ⟨T₁, h₁, he₁⟩) rfl)
          · exact hRestOwn T₁ h₁ T₂ h₂ e he₁ he₂

  have hDirNd' : ((hexPolarTriangles R).flatMap triEdges).Nodup := hDirNd
  obtain ⟨hTrisNd, hEdgeOwn⟩ := hFlatTriProps (hexPolarTriangles R) hDirNd'

  have hLinkTriWitness : ∀ m < 6,
      ∃ T ∈ hexPolarTriangles R,
        (T = (v₀, lk.getD m 0, lk.getD ((m + 1) % 6) 0) ∨
         T = (lk.getD m 0, lk.getD ((m + 1) % 6) 0, v₀) ∨
         T = (lk.getD ((m + 1) % 6) 0, v₀, lk.getD m 0)) := by
    intro m hm
    rcases hLinkTri m hm with h1 | h2 | h3
    · exact ⟨_, h1, Or.inl rfl⟩
    · exact ⟨_, h2, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, h3, Or.inr (Or.inr rfl)⟩

  have hStarUniqueOwner : ∀ m < 6, ∀ T ∈ hexPolarTriangles R,
      (lk.getD m 0, lk.getD ((m + 1) % 6) 0) ∈ triEdges T →
      v₀ ∈ [T.1, T.2.1, T.2.2] := by
    intro m hm T hT he
    obtain ⟨T_m, hTm, hcases⟩ := hLinkTriWitness m hm
    have he_m : (lk.getD m 0, lk.getD ((m + 1) % 6) 0) ∈ triEdges T_m := by
      rcases hcases with rfl | rfl | rfl <;> simp [triEdges]
    have hv₀_m : v₀ ∈ [T_m.1, T_m.2.1, T_m.2.2] := by
      rcases hcases with rfl | rfl | rfl <;> simp
    have hEq : T = T_m := hEdgeOwn T hT T_m hTm _ he he_m
    rwa [hEq]

  have hStarChar : ∀ T ∈ hexPolarTriangles R, v₀ ∈ [T.1, T.2.1, T.2.2] →
      ∃ m < 6,
        T = (v₀, lk.getD m 0, lk.getD ((m + 1) % 6) 0) ∨
        T = (lk.getD m 0, lk.getD ((m + 1) % 6) 0, v₀) ∨
        T = (lk.getD ((m + 1) % 6) 0, v₀, lk.getD m 0) := by
    let f_star : ℕ × ℕ × ℕ → Option (ℕ × ℕ) := fun t =>
      if t.1 == v₀ then some (t.2.1, t.2.2)
      else if t.2.1 == v₀ then some (t.2.2, t.1)
      else if t.2.2 == v₀ then some (t.1, t.2.1)
      else none
    let pairs := (hexPolarTriangles R).filterMap f_star
    let starTris := (hexPolarTriangles R).filter (fun t => decide (v₀ ∈ [t.1, t.2.1, t.2.2]))
    have hWalkLen : ∀ (ps : List (ℕ × ℕ)) (n cur : ℕ), (hexPolarLinkWalk ps n cur).length = n := by
      intro ps n
      induction n with
      | zero => intro _; rfl
      | succ n ih => intro cur; simp [hexPolarLinkWalk, ih]
    have hPairsLen : pairs.length = 6 := by
      have hlen6 : (hexPolarLink R v₀).length = 6 := hLink6.1
      unfold hexPolarLink at hlen6
      change (match pairs with | [] => [] | p0 :: _ => hexPolarLinkWalk pairs pairs.length p0.1).length = 6 at hlen6
      cases hp : pairs with
      | nil => simp [hp] at hlen6
      | cons p0 rest =>
          rw [hp] at hlen6
          simpa [hWalkLen] using hlen6
    have hf_isSome : ∀ t : ℕ × ℕ × ℕ, (f_star t).isSome = decide (v₀ ∈ [t.1, t.2.1, t.2.2]) := by
      intro t
      dsimp only [f_star]
      by_cases h1 : t.1 = v₀
      · simp [h1]
      · have hb1 : (t.1 == v₀) = false := beq_eq_false_iff_ne.mpr h1
        rw [hb1]
        by_cases h2 : t.2.1 = v₀
        · simp [h2]
        · have hb2 : (t.2.1 == v₀) = false := beq_eq_false_iff_ne.mpr h2
          rw [hb2]
          by_cases h3 : t.2.2 = v₀
          · simp [h3]
          · have hb3 : (t.2.2 == v₀) = false := beq_eq_false_iff_ne.mpr h3
            simp [hb3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
    have hFilterMapLen : ∀ ts : List (ℕ × ℕ × ℕ),
        (ts.filterMap f_star).length = (ts.filter (fun t => decide (v₀ ∈ [t.1, t.2.1, t.2.2]))).length := by
      intro ts
      induction ts with
      | nil => rfl
      | cons t rest ih =>
          rw [List.filterMap_cons, List.filter_cons, ← hf_isSome t]
          cases f_star t <;> simp [ih]
    have hStarLen : starTris.length = 6 := (hFilterMapLen (hexPolarTriangles R)).symm.trans hPairsLen
    let T_fn : ℕ → ℕ × ℕ × ℕ := fun m =>
      if hm : m < 6 then Classical.choose (hLinkTriWitness m hm) else (0, 0, 0)
    have hT_fn_spec : ∀ m (hm : m < 6),
        T_fn m ∈ hexPolarTriangles R ∧
        (T_fn m = (v₀, lk.getD m 0, lk.getD ((m + 1) % 6) 0) ∨
         T_fn m = (lk.getD m 0, lk.getD ((m + 1) % 6) 0, v₀) ∨
         T_fn m = (lk.getD ((m + 1) % 6) 0, v₀, lk.getD m 0)) := by
      intro m hm
      dsimp only [T_fn]
      rw [dif_pos hm]
      exact Classical.choose_spec (hLinkTriWitness m hm)
    have hf_T_fn : ∀ m < 6, f_star (T_fn m) = some (lk.getD m 0, lk.getD ((m + 1) % 6) 0) := by
      intro m hm
      have hu1_ne : (lk.getD m 0 == v₀) = false := beq_eq_false_iff_ne.mpr (hLkV m hm).2
      have hu2_ne : (lk.getD ((m + 1) % 6) 0 == v₀) = false :=
        beq_eq_false_iff_ne.mpr (hLkV ((m + 1) % 6) (by omega)).2
      rcases (hT_fn_spec m hm).2 with h1 | h2 | h3
      · rw [h1]; dsimp [f_star]; rw [beq_self_eq_true]; rfl
      · rw [h2]; dsimp [f_star]; rw [hu1_ne, hu2_ne, beq_self_eq_true]; rfl
      · rw [h3]; dsimp [f_star]; rw [hu2_ne, beq_self_eq_true]; rfl
    let candTris := (List.range 6).map T_fn
    have hCandNd : candTris.Nodup := by
      refine nodup_map_inj (List.range 6) T_fn List.nodup_range ?_
      intro m₁ hm₁ m₂ hm₂ heq
      rw [List.mem_range] at hm₁ hm₂
      have hf_eq : f_star (T_fn m₁) = f_star (T_fn m₂) := congrArg f_star heq
      rw [hf_T_fn m₁ hm₁, hf_T_fn m₂ hm₂] at hf_eq
      have hget_eq : lk.getD m₁ 0 = lk.getD m₂ 0 := (Prod.mk.inj (Option.some.inj hf_eq)).1
      have hm₁_l : m₁ < lk.length := by rw [hLink6.1]; exact hm₁
      have hm₂_l : m₂ < lk.length := by rw [hLink6.1]; exact hm₂
      rw [List.getD_eq_getElem lk 0 hm₁_l, List.getD_eq_getElem lk 0 hm₂_l] at hget_eq
      exact (hLink6.2.getElem_inj_iff).mp hget_eq
    have hCandSub : ∀ T ∈ candTris, T ∈ starTris := by
      intro T hT
      rw [List.mem_map] at hT
      rcases hT with ⟨m, hm, rfl⟩
      rw [List.mem_range] at hm
      obtain ⟨hmem_tris, hcases⟩ := hT_fn_spec m hm
      have hv₀_in : v₀ ∈ [(T_fn m).1, (T_fn m).2.1, (T_fn m).2.2] := by
        rcases hcases with h1 | h2 | h3
        · rw [h1]; simp
        · rw [h2]; simp
        · rw [h3]; simp
      exact List.mem_filter.mpr ⟨hmem_tris, decide_eq_true hv₀_in⟩
    have hPerm : candTris.Perm starTris :=
      (hCandNd.subperm hCandSub).perm_of_length_le (by simp [candTris, hStarLen])
    intro T hT hv₀T
    have hT_star : T ∈ starTris := List.mem_filter.mpr ⟨hT, decide_eq_true hv₀T⟩
    have hT_cand : T ∈ candTris := hPerm.mem_iff.mpr hT_star
    rw [List.mem_map] at hT_cand
    rcases hT_cand with ⟨m, hm, rfl⟩
    rw [List.mem_range] at hm
    exact ⟨m, hm, (hT_fn_spec m hm).2⟩

  have hStarInLk : ∀ T ∈ hexPolarTriangles R, v₀ ∈ [T.1, T.2.1, T.2.2] →
      ∀ u ∈ [T.1, T.2.1, T.2.2], u ≠ v₀ → u ∈ lk := by
    intro T hT hv₀T u huT hne
    obtain ⟨m, hm, hcases⟩ := hStarChar T hT hv₀T
    have hm1 : (m + 1) % 6 < 6 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at huT
      rcases huT with rfl | rfl | rfl
      · exact False.elim (hne rfl)
      · exact hLkMem m hm
      · exact hLkMem ((m + 1) % 6) hm1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at huT
      rcases huT with rfl | rfl | rfl
      · exact hLkMem m hm
      · exact hLkMem ((m + 1) % 6) hm1
      · exact False.elim (hne rfl)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at huT
      rcases huT with rfl | rfl | rfl
      · exact hLkMem ((m + 1) % 6) hm1
      · exact False.elim (hne rfl)
      · exact hLkMem m hm

  have hStarFreeEdge : ∀ T ∈ hexPolarTriangles R, v₀ ∈ [T.1, T.2.1, T.2.2] →
      ∀ e ∈ triEdges T, v₀ ∉ [e.1, e.2] →
        ∃ m < 6, e = (lk.getD m 0, lk.getD ((m + 1) % 6) 0) := by
    intro T hT hv₀T e he hv₀_not
    obtain ⟨m, hm, hcases⟩ := hStarChar T hT hv₀T
    refine ⟨m, hm, ?_⟩
    rcases hcases with rfl | rfl | rfl
    · simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact False.elim (hv₀_not (by simp))
      · rfl
      · exact False.elim (hv₀_not (by simp))
    · simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · rfl
      · exact False.elim (hv₀_not (by simp))
      · exact False.elim (hv₀_not (by simp))
    · simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact False.elim (hv₀_not (by simp))
      · exact False.elim (hv₀_not (by simp))
      · rfl

  
  
  
  have hGap : ∀ u < hexPolarNumVerts R, u ≠ v₀ →
      (X u).2 < tStar - δ_win ∨ tStar + δ_win < (X u).2 := by
    intro u hu hne
    by_cases hu_int : u < hexPolarNumIntVerts R
    · have h := h_sep u hu_int hne
      rcases lt_abs.mp h with h1 | h2
      · right; linarith
      · left; linarith
    · left
      have h0 := hBdy u (by omega) hu
      linarith

  let b_raw : ℕ → Bool := fun n =>
    @decide (tStar < (X (lk.getD (n % 6) 0)).2) (Classical.propDecidable _)

  have hb_raw_true : ∀ n : ℕ,
      (b_raw n = true ↔ tStar < (X (lk.getD (n % 6) 0)).2) ∧
      (b_raw n = true ↔ tStar + δ_win < (X (lk.getD (n % 6) 0)).2) := by
    intro n
    obtain ⟨hv_lt, hv_ne⟩ := hLkV (n % 6) (by omega)
    have hgap := hGap (lk.getD (n % 6) 0) hv_lt hv_ne
    have h_iff1 : b_raw n = true ↔ tStar < (X (lk.getD (n % 6) 0)).2 :=
      ⟨fun h => of_decide_eq_true h, fun h => cdec_true h⟩
    refine ⟨h_iff1, h_iff1.trans ?_⟩
    exact ⟨fun h => by rcases hgap with hlo | hhi <;> linarith, fun h => by linarith⟩

  have hb_raw_false : ∀ n : ℕ,
      (b_raw n = false ↔ (X (lk.getD (n % 6) 0)).2 < tStar) ∧
      (b_raw n = false ↔ (X (lk.getD (n % 6) 0)).2 < tStar - δ_win) := by
    intro n
    obtain ⟨hv_lt, hv_ne⟩ := hLkV (n % 6) (by omega)
    have hgap := hGap (lk.getD (n % 6) 0) hv_lt hv_ne
    have h_iff0 : b_raw n = false ↔ ¬ (tStar < (X (lk.getD (n % 6) 0)).2) :=
      ⟨fun h => of_decide_eq_false h, fun h => cdec_false h⟩
    refine ⟨h_iff0.trans ?_, h_iff0.trans ?_⟩
    · exact ⟨fun h => by rcases hgap with hlo | hhi <;> linarith, fun h => by linarith⟩
    · exact ⟨fun h => by rcases hgap with hlo | hhi <;> linarith, fun h => by linarith⟩

  have hBool6 : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool,
      let b : ℕ → Bool := fun m =>
        match m % 6 with
        | 0 => b₀ | 1 => b₁ | 2 => b₂ | 3 => b₃ | 4 => b₄ | _ => b₅
      let chg := ((List.range 6).filter (fun m => b m != b ((m + 1) % 6))).length
      (chg = 6 → ∃ m₀ < 6, ∀ r < 6, b ((m₀ + r) % 6) = decide (r % 2 = 1)) ∧
      (chg = 4 → ∃ m₀ < 6, ∃ da₀ < 3, ∃ dl₀ < 3, ∃ da₁ < 3,
        da₀ + dl₀ + da₁ < 3 ∧
        let a₀ := da₀ + 1; let l₀ := dl₀ + 1; let a₁ := da₁ + 1
        ∀ r < 6, b ((m₀ + r) % 6) = decide ((a₀ ≤ r ∧ r < a₀ + l₀) ∨ a₀ + l₀ + a₁ ≤ r)) := by
    intro b₀ b₁ b₂ b₃ b₄ b₅
    cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> cases b₅ <;> decide

  let b_fn : ℕ → Bool := fun m =>
    match m % 6 with
    | 0 => b_raw 0 | 1 => b_raw 1 | 2 => b_raw 2
    | 3 => b_raw 3 | 4 => b_raw 4 | _ => b_raw 5

  have hb_fn_eq : ∀ n : ℕ, b_fn n = b_raw n := by
    intro n
    dsimp only [b_fn, b_raw]
    have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rcases hmod with h | h | h | h | h | h <;> simp [h]

  have hFilterCongr : ∀ {α : Type} (xs : List α) (p q : α → Bool),
      (∀ x ∈ xs, p x = q x) → xs.filter p = xs.filter q := by
    intro α xs p q h
    induction xs with
    | nil => rfl
    | cons x rest ih =>
        simp only [List.filter_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

  have hChgEq : ((List.range 6).filter (fun m => b_fn m != b_fn ((m + 1) % 6))).length =
      plSignChanges R X v₀ := by
    unfold plSignChanges
    change _ = ((List.range lk.length).filter (fun m =>
      let b1 := @decide (tStar < (X (lk.getD m 0)).2) (Classical.propDecidable _)
      let b2 := @decide (tStar < (X (lk.getD ((m + 1) % lk.length) 0)).2) (Classical.propDecidable _)
      b1 != b2)).length
    rw [hLink6.1]
    apply congrArg List.length
    apply hFilterCongr
    intro m hm
    rw [List.mem_range] at hm
    rw [hb_fn_eq m, hb_fn_eq ((m + 1) % 6)]
    dsimp only [b_raw]
    have hm_mod : m % 6 = m := Nat.mod_eq_of_lt hm
    have hm1_mod : ((m + 1) % 6) % 6 = (m + 1) % 6 := Nat.mod_eq_of_lt (by omega)
    rw [hm_mod, hm1_mod]

  have hBoolSpec := hBool6 (b_raw 0) (b_raw 1) (b_raw 2) (b_raw 3) (b_raw 4) (b_raw 5)
  change (_ = 6 → _) ∧ (_ = 4 → _) at hBoolSpec

  have hRunsPart :
      ∃ (hk : k = 2 ∨ k = 3)
        (bdyEdges : Fin (2 * k) → ℕ × ℕ)
        (lowRuns highRuns : Fin k → List ℕ),
        2 * k = plSignChanges R X v₀ ∧
        Function.Injective bdyEdges ∧
        (∀ s : Fin (2 * k),
          (bdyEdges s).1 < hexPolarNumVerts R ∧ (bdyEdges s).2 < hexPolarNumVerts R ∧
          (bdyEdges s).1 ≠ v₀ ∧ (bdyEdges s).2 ≠ v₀ ∧
          tStar + δ_win < (X (bdyEdges s).1).2 ∧ (X (bdyEdges s).2).2 < tStar - δ_win) ∧
        (∀ j : Fin k,
          1 ≤ (lowRuns j).length ∧ 1 ≤ (highRuns j).length ∧
          (k = 3 → (lowRuns j).length = 1 ∧ (highRuns j).length = 1) ∧
          (∀ u ∈ lowRuns j,
            u ∈ lk ∧ u < hexPolarNumVerts R ∧ u ≠ v₀ ∧ (X u).2 < tStar - δ_win) ∧
          (∀ w ∈ highRuns j,
            w ∈ lk ∧ w < hexPolarNumVerts R ∧ w ≠ v₀ ∧ tStar + δ_win < (X w).2)) ∧
        (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
          List.Disjoint (lowRuns j₁) (lowRuns j₂) ∧ List.Disjoint (highRuns j₁) (highRuns j₂)) ∧
        (∀ j : Fin k,
          let eIn := bdyEdges ⟨2 * j.val, by omega⟩
          let eOut := bdyEdges ⟨2 * j.val + 1, by omega⟩
          let jNext : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
          let eInNext := bdyEdges ⟨2 * jNext.val, by omega⟩
          (lowRuns j).Nodup ∧ (highRuns j).Nodup ∧
          (lowRuns j).getD 0 0 = eIn.2 ∧
          (lowRuns j).getD ((lowRuns j).length - 1) 0 = eOut.2 ∧
          (highRuns j).getD 0 0 = eOut.1 ∧
          (highRuns j).getD ((highRuns j).length - 1) 0 = eInNext.1 ∧
          triMemStar R v₀ eIn.1 ((lowRuns j).getD 0 0) ∧
          triMemStar R v₀ ((lowRuns j).getD ((lowRuns j).length - 1) 0) eOut.1 ∧
          triMemStar R v₀ ((highRuns j).getD ((highRuns j).length - 1) 0) eInNext.2 ∧
          (∀ r : ℕ, r + 1 < (lowRuns j).length →
            triMemStar R v₀ ((lowRuns j).getD r 0) ((lowRuns j).getD (r + 1) 0)) ∧
          (∀ r : ℕ, r + 1 < (highRuns j).length →
            triMemStar R v₀ ((highRuns j).getD r 0) ((highRuns j).getD (r + 1) 0))) ∧
        (∀ u ∈ lk,
          ((X u).2 < tStar → ∃ j : Fin k, u ∈ lowRuns j) ∧
          (tStar < (X u).2 → ∃ j : Fin k, u ∈ highRuns j)) ∧
        (∀ m < 6,
          tStar < (X (lk.getD m 0)).2 → (X (lk.getD ((m + 1) % 6) 0)).2 < tStar →
          ∃ j : Fin k, (lk.getD m 0, lk.getD ((m + 1) % 6) 0) = bdyEdges ⟨2 * j.val, by omega⟩) ∧
        (∀ j : Fin k,
          ∃ m < 6, bdyEdges ⟨2 * j.val, by omega⟩ = (lk.getD m 0, lk.getD ((m + 1) % 6) 0)) ∧
        (∀ j : Fin k,
          ∃ m < 6,
            ((bdyEdges ⟨2 * j.val + 1, by omega⟩).2, (bdyEdges ⟨2 * j.val + 1, by omega⟩).1) =
              (lk.getD m 0, lk.getD ((m + 1) % 6) 0)) := by
    have hRotHelpers : ∀ m₀ < 6,
        let w : ℕ → ℕ := fun r => lk.getD ((m₀ + r) % 6) 0
        (∀ r : ℕ, w r ∈ lk ∧ w r < hexPolarNumVerts R ∧ w r ≠ v₀) ∧
        (∀ r₁ < 6, ∀ r₂ < 6, w r₁ = w r₂ → r₁ = r₂) ∧
        (∀ u ∈ lk, ∃ r < 6, u = w r) ∧
        (∀ r < 6, triMemStar R v₀ (w r) (w ((r + 1) % 6))) ∧
        (∀ r : ℕ, (b_raw (m₀ + r) = true ↔ tStar < (X (w r)).2) ∧
                  (b_raw (m₀ + r) = true ↔ tStar + δ_win < (X (w r)).2) ∧
                  (b_raw (m₀ + r) = false ↔ (X (w r)).2 < tStar) ∧
                  (b_raw (m₀ + r) = false ↔ (X (w r)).2 < tStar - δ_win)) := by
      intro m₀ hm₀ w
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro r
        have hm : (m₀ + r) % 6 < 6 := by omega
        exact ⟨hLkMem _ hm, (hLkV _ hm).1, (hLkV _ hm).2⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 : (m₀ + r₁) % 6 < lk.length := by rw [hLink6.1]; omega
        have h2 : (m₀ + r₂) % 6 < lk.length := by rw [hLink6.1]; omega
        dsimp only [w] at heq
        rw [List.getD_eq_getElem lk 0 h1, List.getD_eq_getElem lk 0 h2] at heq
        have hmod_eq : (m₀ + r₁) % 6 = (m₀ + r₂) % 6 := (hLink6.2.getElem_inj_iff).mp heq
        omega
      · intro u hu
        rw [List.mem_iff_getElem] at hu
        rcases hu with ⟨m, hm_len, rfl⟩
        have hm : m < 6 := by rw [← hLink6.1]; exact hm_len
        let r := (m + 6 - m₀) % 6
        refine ⟨r, by omega, ?_⟩
        have hmod : (m₀ + r) % 6 = m := by dsimp [r]; omega
        dsimp only [w]
        rw [hmod, List.getD_eq_getElem lk 0 hm_len]
      · intro r hr
        let m := (m₀ + r) % 6
        have hm : m < 6 := by omega
        have hm1 : (m + 1) % 6 = (m₀ + ((r + 1) % 6)) % 6 := by dsimp [m]; omega
        have htr := hLinkTri m hm
        rw [hm1] at htr
        exact htr
      · intro r
        exact ⟨(hb_raw_true (m₀ + r)).1, (hb_raw_true (m₀ + r)).2,
               (hb_raw_false (m₀ + r)).1, (hb_raw_false (m₀ + r)).2⟩

    rcases hc with hc4 | hc6
    · 
      
      
      have hk2 : k = 2 := by dsimp [k]; omega
      obtain ⟨m₀, hm₀, da₀, hda₀, dl₀, hdl₀, da₁, hda₁, hsum_lt, hb_pat⟩ :=
        hBoolSpec.2 (hChgEq.trans hc4)
      obtain ⟨hw_mem_lt, hw_inj, hw_surj, hw_star, hw_b⟩ := hRotHelpers m₀ hm₀
      let w : ℕ → ℕ := fun r => lk.getD ((m₀ + r) % 6) 0
      let a₀ := da₀ + 1
      let l₀ := dl₀ + 1
      let a₁ := da₁ + 1
      let l₁ := 6 - (a₀ + l₀ + a₁)
      have hcomp : 1 ≤ a₀ ∧ 1 ≤ l₀ ∧ 1 ≤ a₁ ∧ 1 ≤ l₁ ∧ a₀ + l₀ + a₁ + l₁ = 6 := by
        dsimp [a₀, l₀, a₁, l₁]; omega
      have hb_r : ∀ r < 6, b_raw (m₀ + r) =
          decide ((a₀ ≤ r ∧ r < a₀ + l₀) ∨ a₀ + l₀ + a₁ ≤ r) := by
        intro r hr
        have h := hb_pat r hr
        change b_fn ((m₀ + r) % 6) = _ at h
        rw [hb_fn_eq ((m₀ + r) % 6)] at h
        have hmod : ((m₀ + r) % 6) % 6 = (m₀ + r) % 6 := Nat.mod_eq_of_lt (by omega)
        dsimp only [b_raw] at h ⊢
        rwa [hmod] at h

      have hShiftRun : ∀ (off len : ℕ), 1 ≤ len → off + len ≤ 6 →
          let R_run := (List.range len).map (fun r => w (off + r))
          R_run.length = len ∧
          R_run.Nodup ∧
          (∀ r < len, R_run.getD r 0 = w (off + r)) ∧
          (∀ r : ℕ, r + 1 < R_run.length →
            triMemStar R v₀ (R_run.getD r 0) (R_run.getD (r + 1) 0)) := by
        intro off len _ hbd R_run
        have hlen_eq : R_run.length = len := by simp [R_run]
        have hget : ∀ r < len, R_run.getD r 0 = w (off + r) := by
          intro r hr
          have hr_m : r < R_run.length := by rw [hlen_eq]; exact hr
          rw [List.getD_eq_getElem R_run 0 hr_m]
          simp [R_run]
        refine ⟨hlen_eq, ?_, hget, ?_⟩
        · refine nodup_map_inj (List.range len) (fun r => w (off + r)) List.nodup_range ?_
          intro r₁ hr₁ r₂ hr₂ heq
          rw [List.mem_range] at hr₁ hr₂
          have h12 := hw_inj (off + r₁) (by omega) (off + r₂) (by omega) heq
          omega
        · intro r hr1
          rw [hlen_eq] at hr1
          rw [hget r (by omega), hget (r + 1) hr1]
          have hmod : (off + r + 1) % 6 = off + (r + 1) := by omega
          have hst := hw_star (off + r) (by omega)
          rwa [hmod] at hst

      let bdyEdges : Fin (2 * k) → ℕ × ℕ := fun s =>
        match s.val with
        | 0 => (w 5, w 0)
        | 1 => (w a₀, w (a₀ - 1))
        | 2 => (w (a₀ + l₀ - 1), w (a₀ + l₀))
        | _ => (w (a₀ + l₀ + a₁), w (a₀ + l₀ + a₁ - 1))
      let lowRuns : Fin k → List ℕ := fun j =>
        if j.val = 0 then (List.range a₀).map (fun r => w (0 + r))
        else (List.range a₁).map (fun r => w (a₀ + l₀ + r))
      let highRuns : Fin k → List ℕ := fun j =>
        if j.val = 0 then (List.range l₀).map (fun r => w (a₀ + r))
        else (List.range l₁).map (fun r => w (a₀ + l₀ + a₁ + r))

      have hw_hi_of : ∀ r < 6, ((a₀ ≤ r ∧ r < a₀ + l₀) ∨ a₀ + l₀ + a₁ ≤ r) →
          tStar + δ_win < (X (w r)).2 := by
        intro r hr hcond
        exact (hw_b r).2.1.mp ((hb_r r hr).trans (decide_eq_true hcond))
      have hw_lo_of : ∀ r < 6, ¬ ((a₀ ≤ r ∧ r < a₀ + l₀) ∨ a₀ + l₀ + a₁ ≤ r) →
          (X (w r)).2 < tStar - δ_win := by
        intro r hr hcond
        exact (hw_b r).2.2.2.mp ((hb_r r hr).trans (decide_eq_false hcond))

      refine ⟨Or.inl hk2, bdyEdges, lowRuns, highRuns, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · 
        intro s₁ s₂ heq
        have hs₁ : s₁.val = 0 ∨ s₁.val = 1 ∨ s₁.val = 2 ∨ s₁.val = 3 := by omega
        have hs₂ : s₂.val = 0 ∨ s₂.val = 1 ∨ s₂.val = 2 ∨ s₂.val = 3 := by omega
        rcases hs₁ with h1 | h1 | h1 | h1 <;> rcases hs₂ with h2 | h2 | h2 | h2
        · exact Fin.ext (by omega)
        · dsimp only [bdyEdges] at heq; rw [h1, h2] at heq
          have := hw_inj 5 (by omega) a₀ (by omega) (congrArg Prod.fst heq); omega
        · dsimp only [bdyEdges] at heq; rw [h1, h2] at heq
          have := hw_inj 5 (by omega) (a₀ + l₀ - 1) (by omega) (congrArg Prod.fst heq); omega
        · dsimp only [bdyEdges] at heq; rw [h1, h2] at heq
          have := hw_inj 0 (by omega) (a₀ + l₀ + a₁ - 1) (by omega) (congrArg Prod.snd heq); omega
        · dsimp only [bdyEdges] at heq; rw [h1, h2] at heq
          have := hw_inj a₀ (by omega) 5 (by omega) (congrArg Prod.fst heq); omega
        · exact Fin.ext (by omega)
        · dsimp only [bdyEdges] at heq; rw [h1, h2] at heq
          have := hw_inj (a₀ - 1) (by omega) (a₀ + l₀) (by omega) (congrArg Prod.snd heq); omega
        · dsimp only [bdyEdges] at heq; rw [h1, h2] at heq
          have := hw_inj a₀ (by omega) (a₀ + l₀ + a₁) (by omega) (congrArg Prod.fst heq); omega
        · dsimp only [bdyEdges] at heq; rw [h1, h2] at heq
          have := hw_inj (a₀ + l₀ - 1) (by omega) 5 (by omega) (congrArg Prod.fst heq); omega
        · dsimp only [bdyEdges] at heq; rw [h1, h2] at heq
          have := hw_inj (a₀ + l₀) (by omega) (a₀ - 1) (by omega) (congrArg Prod.snd heq); omega
        · exact Fin.ext (by omega)
        · dsimp only [bdyEdges] at heq; rw [h1, h2] at heq
          have := hw_inj (a₀ + l₀ - 1) (by omega) (a₀ + l₀ + a₁) (by omega) (congrArg Prod.fst heq); omega
        · dsimp only [bdyEdges] at heq; rw [h1, h2] at heq
          have := hw_inj (a₀ + l₀ + a₁ - 1) (by omega) 0 (by omega) (congrArg Prod.snd heq); omega
        · dsimp only [bdyEdges] at heq; rw [h1, h2] at heq
          have := hw_inj (a₀ + l₀ + a₁) (by omega) a₀ (by omega) (congrArg Prod.fst heq); omega
        · dsimp only [bdyEdges] at heq; rw [h1, h2] at heq
          have := hw_inj (a₀ + l₀ + a₁) (by omega) (a₀ + l₀ - 1) (by omega) (congrArg Prod.fst heq); omega
        · exact Fin.ext (by omega)
      · 
        intro s
        have hs : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 := by omega
        rcases hs with h | h | h | h <;> dsimp only [bdyEdges] <;> rw [h]
        · exact ⟨(hw_mem_lt 5).2.1, (hw_mem_lt 0).2.1, (hw_mem_lt 5).2.2, (hw_mem_lt 0).2.2,
                 hw_hi_of 5 (by omega) (by omega), hw_lo_of 0 (by omega) (by omega)⟩
        · exact ⟨(hw_mem_lt a₀).2.1, (hw_mem_lt (a₀ - 1)).2.1,
                 (hw_mem_lt a₀).2.2, (hw_mem_lt (a₀ - 1)).2.2,
                 hw_hi_of a₀ (by omega) (by omega), hw_lo_of (a₀ - 1) (by omega) (by omega)⟩
        · exact ⟨(hw_mem_lt (a₀ + l₀ - 1)).2.1, (hw_mem_lt (a₀ + l₀)).2.1,
                 (hw_mem_lt (a₀ + l₀ - 1)).2.2, (hw_mem_lt (a₀ + l₀)).2.2,
                 hw_hi_of (a₀ + l₀ - 1) (by omega) (by omega),
                 hw_lo_of (a₀ + l₀) (by omega) (by omega)⟩
        · exact ⟨(hw_mem_lt (a₀ + l₀ + a₁)).2.1, (hw_mem_lt (a₀ + l₀ + a₁ - 1)).2.1,
                 (hw_mem_lt (a₀ + l₀ + a₁)).2.2, (hw_mem_lt (a₀ + l₀ + a₁ - 1)).2.2,
                 hw_hi_of (a₀ + l₀ + a₁) (by omega) (by omega),
                 hw_lo_of (a₀ + l₀ + a₁ - 1) (by omega) (by omega)⟩
      · 
        intro j
        have hj : j.val = 0 ∨ j.val = 1 := by omega
        rcases hj with hj0 | hj1
        · dsimp only [lowRuns, highRuns]; rw [if_pos hj0, if_pos hj0]
          refine ⟨by simp; omega, by simp; omega, fun hk3 => by omega, ?_, ?_⟩
          · intro u hu
            rw [List.mem_map] at hu
            rcases hu with ⟨r, hr, rfl⟩
            rw [List.mem_range] at hr
            exact ⟨(hw_mem_lt (0 + r)).1, (hw_mem_lt (0 + r)).2.1, (hw_mem_lt (0 + r)).2.2,
                   hw_lo_of (0 + r) (by omega) (by omega)⟩
          · intro x hx
            rw [List.mem_map] at hx
            rcases hx with ⟨r, hr, rfl⟩
            rw [List.mem_range] at hr
            exact ⟨(hw_mem_lt (a₀ + r)).1, (hw_mem_lt (a₀ + r)).2.1, (hw_mem_lt (a₀ + r)).2.2,
                   hw_hi_of (a₀ + r) (by omega) (by omega)⟩
        · dsimp only [lowRuns, highRuns]
          rw [if_neg (by omega : j.val ≠ 0), if_neg (by omega : j.val ≠ 0)]
          refine ⟨by simp; omega, by simp; omega, fun hk3 => by omega, ?_, ?_⟩
          · intro u hu
            rw [List.mem_map] at hu
            rcases hu with ⟨r, hr, rfl⟩
            rw [List.mem_range] at hr
            exact ⟨(hw_mem_lt (a₀ + l₀ + r)).1, (hw_mem_lt (a₀ + l₀ + r)).2.1,
                   (hw_mem_lt (a₀ + l₀ + r)).2.2, hw_lo_of (a₀ + l₀ + r) (by omega) (by omega)⟩
          · intro x hx
            rw [List.mem_map] at hx
            rcases hx with ⟨r, hr, rfl⟩
            rw [List.mem_range] at hr
            exact ⟨(hw_mem_lt (a₀ + l₀ + a₁ + r)).1, (hw_mem_lt (a₀ + l₀ + a₁ + r)).2.1,
                   (hw_mem_lt (a₀ + l₀ + a₁ + r)).2.2,
                   hw_hi_of (a₀ + l₀ + a₁ + r) (by omega) (by omega)⟩
      · 
        intro j₁ j₂ hne
        have hj₁ : j₁.val = 0 ∨ j₁.val = 1 := by omega
        have hj₂ : j₂.val = 0 ∨ j₂.val = 1 := by omega
        rcases hj₁ with h1 | h1 <;> rcases hj₂ with h2 | h2
        · exact False.elim (hne (Fin.ext (by omega)))
        · constructor
          · intro x hx₁ hx₂
            dsimp only [lowRuns] at hx₁ hx₂
            rw [if_pos h1, List.mem_map] at hx₁
            rw [if_neg (by omega : j₂.val ≠ 0), List.mem_map] at hx₂
            rcases hx₁ with ⟨r₁, hr₁, rfl⟩
            rcases hx₂ with ⟨r₂, hr₂, heq⟩
            rw [List.mem_range] at hr₁ hr₂
            have := hw_inj (0 + r₁) (by omega) (a₀ + l₀ + r₂) (by omega) heq.symm; omega
          · intro x hx₁ hx₂
            dsimp only [highRuns] at hx₁ hx₂
            rw [if_pos h1, List.mem_map] at hx₁
            rw [if_neg (by omega : j₂.val ≠ 0), List.mem_map] at hx₂
            rcases hx₁ with ⟨r₁, hr₁, rfl⟩
            rcases hx₂ with ⟨r₂, hr₂, heq⟩
            rw [List.mem_range] at hr₁ hr₂
            have := hw_inj (a₀ + r₁) (by omega) (a₀ + l₀ + a₁ + r₂) (by omega) heq.symm; omega
        · constructor
          · intro x hx₁ hx₂
            dsimp only [lowRuns] at hx₁ hx₂
            rw [if_neg (by omega : j₁.val ≠ 0), List.mem_map] at hx₁
            rw [if_pos h2, List.mem_map] at hx₂
            rcases hx₁ with ⟨r₁, hr₁, rfl⟩
            rcases hx₂ with ⟨r₂, hr₂, heq⟩
            rw [List.mem_range] at hr₁ hr₂
            have := hw_inj (a₀ + l₀ + r₁) (by omega) (0 + r₂) (by omega) heq.symm; omega
          · intro x hx₁ hx₂
            dsimp only [highRuns] at hx₁ hx₂
            rw [if_neg (by omega : j₁.val ≠ 0), List.mem_map] at hx₁
            rw [if_pos h2, List.mem_map] at hx₂
            rcases hx₁ with ⟨r₁, hr₁, rfl⟩
            rcases hx₂ with ⟨r₂, hr₂, heq⟩
            rw [List.mem_range] at hr₁ hr₂
            have := hw_inj (a₀ + l₀ + a₁ + r₁) (by omega) (a₀ + r₂) (by omega) heq.symm; omega
        · exact False.elim (hne (Fin.ext (by omega)))
      · 
        intro j
        dsimp only
        have hj : j.val = 0 ∨ j.val = 1 := by omega
        rcases hj with hj0 | hj1
        · obtain ⟨hLoLen, hLoNd, hLoGet, hLoStar⟩ := hShiftRun 0 a₀ hcomp.1 (by omega)
          obtain ⟨hHiLen, hHiNd, hHiGet, hHiStar⟩ := hShiftRun a₀ l₀ hcomp.2.1 (by omega)
          have hjn : (j.val + 1) % k = 1 := by rw [hj0, hk2]
          have heIn : bdyEdges ⟨2 * j.val, by omega⟩ = (w 5, w 0) := by
            dsimp [bdyEdges]; rw [hj0]; rfl
          have heOut : bdyEdges ⟨2 * j.val + 1, by omega⟩ = (w a₀, w (a₀ - 1)) := by
            dsimp [bdyEdges]; rw [hj0]; rfl
          have heInNext : bdyEdges ⟨2 * ((j.val + 1) % k), by omega⟩ = (w (a₀ + l₀ - 1), w (a₀ + l₀)) := by
            dsimp [bdyEdges]; rw [hjn]; rfl
          have hLoEq : lowRuns j = (List.range a₀).map (fun r => w (0 + r)) := if_pos hj0
          have hHiEq : highRuns j = (List.range l₀).map (fun r => w (a₀ + r)) := if_pos hj0
          rw [hLoEq, hHiEq, heIn, heOut, heInNext, hLoLen, hHiLen]
          have hgLo0 : ((List.range a₀).map (fun r => w (0 + r))).getD 0 0 = w 0 :=
            (hLoGet 0 (by omega)).trans (congrArg w (by omega))
          have hgLoL : ((List.range a₀).map (fun r => w (0 + r))).getD (a₀ - 1) 0 = w (a₀ - 1) :=
            (hLoGet (a₀ - 1) (by omega)).trans (congrArg w (by omega))
          have hgHi0 : ((List.range l₀).map (fun r => w (a₀ + r))).getD 0 0 = w a₀ :=
            (hHiGet 0 (by omega)).trans (congrArg w (by omega))
          have hgHiL : ((List.range l₀).map (fun r => w (a₀ + r))).getD (l₀ - 1) 0 = w (a₀ + l₀ - 1) :=
            (hHiGet (l₀ - 1) (by omega)).trans (congrArg w (by omega))
          rw [hgLo0, hgLoL, hgHi0, hgHiL]
          refine ⟨hLoNd, hHiNd, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · exact hw_star 5 (by omega)
          · have hmod : (a₀ - 1 + 1) % 6 = a₀ := by omega
            have hst := hw_star (a₀ - 1) (by omega)
            rwa [hmod] at hst
          · have hmod : (a₀ + l₀ - 1 + 1) % 6 = a₀ + l₀ := by omega
            have hst := hw_star (a₀ + l₀ - 1) (by omega)
            rwa [hmod] at hst
          · intro r hr; exact hLoStar r (by rwa [hLoLen])
          · intro r hr; exact hHiStar r (by rwa [hHiLen])
        · obtain ⟨hLoLen, hLoNd, hLoGet, hLoStar⟩ := hShiftRun (a₀ + l₀) a₁ hcomp.2.2.1 (by omega)
          obtain ⟨hHiLen, hHiNd, hHiGet, hHiStar⟩ := hShiftRun (a₀ + l₀ + a₁) l₁ hcomp.2.2.2.1 (by omega)
          have hjn : (j.val + 1) % k = 0 := by rw [hj1, hk2]
          have heIn : bdyEdges ⟨2 * j.val, by omega⟩ = (w (a₀ + l₀ - 1), w (a₀ + l₀)) := by
            dsimp [bdyEdges]; rw [hj1]; rfl
          have heOut : bdyEdges ⟨2 * j.val + 1, by omega⟩ = (w (a₀ + l₀ + a₁), w (a₀ + l₀ + a₁ - 1)) := by
            dsimp [bdyEdges]; rw [hj1]; rfl
          have heInNext : bdyEdges ⟨2 * ((j.val + 1) % k), by omega⟩ = (w 5, w 0) := by
            dsimp [bdyEdges]; rw [hjn]; rfl
          have hLoEq : lowRuns j = (List.range a₁).map (fun r => w (a₀ + l₀ + r)) :=
            if_neg (by omega : j.val ≠ 0)
          have hHiEq : highRuns j = (List.range l₁).map (fun r => w (a₀ + l₀ + a₁ + r)) :=
            if_neg (by omega : j.val ≠ 0)
          rw [hLoEq, hHiEq, heIn, heOut, heInNext, hLoLen, hHiLen]
          have hgLo0 : ((List.range a₁).map (fun r => w (a₀ + l₀ + r))).getD 0 0 = w (a₀ + l₀) :=
            (hLoGet 0 (by omega)).trans (congrArg w (by omega))
          have hgLoL : ((List.range a₁).map (fun r => w (a₀ + l₀ + r))).getD (a₁ - 1) 0 =
              w (a₀ + l₀ + a₁ - 1) :=
            (hLoGet (a₁ - 1) (by omega)).trans (congrArg w (by omega))
          have hgHi0 : ((List.range l₁).map (fun r => w (a₀ + l₀ + a₁ + r))).getD 0 0 =
              w (a₀ + l₀ + a₁) :=
            (hHiGet 0 (by omega)).trans (congrArg w (by omega))
          have hgHiL : ((List.range l₁).map (fun r => w (a₀ + l₀ + a₁ + r))).getD (l₁ - 1) 0 = w 5 :=
            (hHiGet (l₁ - 1) (by omega)).trans (congrArg w (by omega))
          rw [hgLo0, hgLoL, hgHi0, hgHiL]
          refine ⟨hLoNd, hHiNd, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · have hmod : (a₀ + l₀ - 1 + 1) % 6 = a₀ + l₀ := by omega
            have hst := hw_star (a₀ + l₀ - 1) (by omega)
            rwa [hmod] at hst
          · have hmod : (a₀ + l₀ + a₁ - 1 + 1) % 6 = a₀ + l₀ + a₁ := by omega
            have hst := hw_star (a₀ + l₀ + a₁ - 1) (by omega)
            rwa [hmod] at hst
          · exact hw_star 5 (by omega)
          · intro r hr; exact hLoStar r (by rwa [hLoLen])
          · intro r hr; exact hHiStar r (by rwa [hHiLen])
      · 
        intro u hu
        obtain ⟨r, hr, rfl⟩ := hw_surj u hu
        constructor
        · intro hlo
          have hbf : b_raw (m₀ + r) = false := (hw_b r).2.2.1.mpr hlo
          rw [hb_r r hr] at hbf
          have hnot := of_decide_eq_false hbf
          by_cases hr0 : r < a₀
          · refine ⟨⟨0, by omega⟩, ?_⟩
            dsimp only [lowRuns]; rw [if_pos rfl, List.mem_map]
            exact ⟨r, List.mem_range.mpr hr0, congrArg w (by omega)⟩
          · refine ⟨⟨1, by omega⟩, ?_⟩
            dsimp only [lowRuns]; rw [if_neg (by decide : (1 : ℕ) ≠ 0), List.mem_map]
            exact ⟨r - (a₀ + l₀), List.mem_range.mpr (by omega), congrArg w (by omega)⟩
        · intro hhi
          have hbt : b_raw (m₀ + r) = true := (hw_b r).1.mpr hhi
          rw [hb_r r hr] at hbt
          have hyes := of_decide_eq_true hbt
          rcases hyes with hmid | htop
          · refine ⟨⟨0, by omega⟩, ?_⟩
            dsimp only [highRuns]; rw [if_pos rfl, List.mem_map]
            exact ⟨r - a₀, List.mem_range.mpr (by omega), congrArg w (by omega)⟩
          · refine ⟨⟨1, by omega⟩, ?_⟩
            dsimp only [highRuns]; rw [if_neg (by decide : (1 : ℕ) ≠ 0), List.mem_map]
            exact ⟨r - (a₀ + l₀ + a₁), List.mem_range.mpr (by omega), congrArg w (by omega)⟩
      · 
        intro m hm h1 h2
        let r := (m + 6 - m₀) % 6
        have hr : r < 6 := by omega
        have hmr : (m₀ + r) % 6 = m := by dsimp [r]; omega
        have hmr1 : (m₀ + ((r + 1) % 6)) % 6 = (m + 1) % 6 := by dsimp [r]; omega
        have hwr : w r = lk.getD m 0 := by dsimp [w]; rw [hmr]
        have hwr1 : w ((r + 1) % 6) = lk.getD ((m + 1) % 6) 0 := by dsimp [w]; rw [hmr1]
        rw [← hwr] at h1
        rw [← hwr1] at h2
        have hbt : decide ((a₀ ≤ r ∧ r < a₀ + l₀) ∨ a₀ + l₀ + a₁ ≤ r) = true :=
          (hb_r r hr).symm.trans ((hw_b r).1.mpr h1)
        have hbf : decide ((a₀ ≤ (r + 1) % 6 ∧ (r + 1) % 6 < a₀ + l₀) ∨
            a₀ + l₀ + a₁ ≤ (r + 1) % 6) = false :=
          (hb_r ((r + 1) % 6) (by omega)).symm.trans ((hw_b ((r + 1) % 6)).2.2.1.mpr h2)
        have hyes := of_decide_eq_true hbt
        have hno := of_decide_eq_false hbf
        have hr_cases : r = 5 ∨ r = a₀ + l₀ - 1 := by omega
        rcases hr_cases with hr5 | hrmid
        · refine ⟨⟨0, by omega⟩, ?_⟩
          rw [← hwr, ← hwr1, hr5]
          rfl
        · refine ⟨⟨1, by omega⟩, ?_⟩
          have hr1_eq : (r + 1) % 6 = a₀ + l₀ := by omega
          rw [← hwr, ← hwr1, hr1_eq, hrmid]
          rfl
      · 
        intro j
        have hj : j.val = 0 ∨ j.val = 1 := by omega
        rcases hj with hj0 | hj1
        · refine ⟨(m₀ + 5) % 6, by omega, ?_⟩
          have hm1 : ((m₀ + 5) % 6 + 1) % 6 = (m₀ + 0) % 6 := by omega
          dsimp only [bdyEdges, w]; rw [hj0, hm1]; rfl
        · refine ⟨(m₀ + (a₀ + l₀ - 1)) % 6, by omega, ?_⟩
          have hm1 : ((m₀ + (a₀ + l₀ - 1)) % 6 + 1) % 6 = (m₀ + (a₀ + l₀)) % 6 := by omega
          dsimp only [bdyEdges, w]; rw [hj1, hm1]; rfl
      · 
        intro j
        have hj : j.val = 0 ∨ j.val = 1 := by omega
        rcases hj with hj0 | hj1
        · refine ⟨(m₀ + (a₀ - 1)) % 6, by omega, ?_⟩
          have hm1 : ((m₀ + (a₀ - 1)) % 6 + 1) % 6 = (m₀ + a₀) % 6 := by omega
          dsimp only [bdyEdges, w]; rw [hj0, hm1]; rfl
        · refine ⟨(m₀ + (a₀ + l₀ + a₁ - 1)) % 6, by omega, ?_⟩
          have hm1 : ((m₀ + (a₀ + l₀ + a₁ - 1)) % 6 + 1) % 6 = (m₀ + (a₀ + l₀ + a₁)) % 6 := by omega
          dsimp only [bdyEdges, w]; rw [hj1, hm1]; rfl

    · 
      
      
      have hk3 : k = 3 := by dsimp [k]; omega
      obtain ⟨m₀, hm₀, hb_pat⟩ := hBoolSpec.1 (hChgEq.trans hc6)
      obtain ⟨hw_mem_lt, hw_inj, hw_surj, hw_star, hw_b⟩ := hRotHelpers m₀ hm₀
      let w : ℕ → ℕ := fun r => lk.getD ((m₀ + r) % 6) 0
      have hb_r : ∀ r < 6, b_raw (m₀ + r) = decide (r % 2 = 1) := by
        intro r hr
        have h := hb_pat r hr
        change b_fn ((m₀ + r) % 6) = _ at h
        rw [hb_fn_eq ((m₀ + r) % 6)] at h
        have hmod : ((m₀ + r) % 6) % 6 = (m₀ + r) % 6 := Nat.mod_eq_of_lt (by omega)
        dsimp only [b_raw] at h ⊢
        rwa [hmod] at h

      have hw_hi_odd : ∀ r < 6, r % 2 = 1 → tStar + δ_win < (X (w r)).2 := by
        intro r hr hodd
        exact (hw_b r).2.1.mp ((hb_r r hr).trans (decide_eq_true hodd))
      have hw_lo_even : ∀ r < 6, r % 2 = 0 → (X (w r)).2 < tStar - δ_win := by
        intro r hr heven
        exact (hw_b r).2.2.2.mp ((hb_r r hr).trans (decide_eq_false (by omega)))

      let bdyEdges : Fin (2 * k) → ℕ × ℕ := fun s =>
        let j := s.val / 2
        if s.val % 2 = 0 then (w ((2 * j + 5) % 6), w (2 * j))
        else (w (2 * j + 1), w (2 * j))
      let lowRuns : Fin k → List ℕ := fun j => [w (2 * j.val)]
      let highRuns : Fin k → List ℕ := fun j => [w (2 * j.val + 1)]

      refine ⟨Or.inr hk3, bdyEdges, lowRuns, highRuns, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · 
        intro s₁ s₂ heq
        have hsnd : (bdyEdges s₁).2 = (bdyEdges s₂).2 := congrArg Prod.snd heq
        have h2eq : ∀ s : Fin (2 * k), (bdyEdges s).2 = w (2 * (s.val / 2)) := by
          intro s; dsimp [bdyEdges]; split_ifs <;> rfl
        rw [h2eq s₁, h2eq s₂] at hsnd
        have hj_eq2 := hw_inj (2 * (s₁.val / 2)) (by omega) (2 * (s₂.val / 2)) (by omega) hsnd
        have hj_eq : s₁.val / 2 = s₂.val / 2 := by omega
        by_cases hmod : s₁.val % 2 = s₂.val % 2
        · exact Fin.ext (by omega)
        · exfalso
          have hfst : (bdyEdges s₁).1 = (bdyEdges s₂).1 := congrArg Prod.fst heq
          dsimp only [bdyEdges] at hfst
          rw [hj_eq] at hfst
          by_cases hm1 : s₁.val % 2 = 0
          · have hm2 : s₂.val % 2 ≠ 0 := by omega
            rw [if_pos hm1, if_neg hm2] at hfst
            have := hw_inj ((2 * (s₂.val / 2) + 5) % 6) (by omega)
              (2 * (s₂.val / 2) + 1) (by omega) hfst
            omega
          · have hm2 : s₂.val % 2 = 0 := by omega
            rw [if_neg hm1, if_pos hm2] at hfst
            have := hw_inj (2 * (s₂.val / 2) + 1) (by omega)
              ((2 * (s₂.val / 2) + 5) % 6) (by omega) hfst
            omega
      · 
        intro s
        dsimp only [bdyEdges]
        split_ifs with hmod
        · exact ⟨(hw_mem_lt _).2.1, (hw_mem_lt _).2.1, (hw_mem_lt _).2.2, (hw_mem_lt _).2.2,
                 hw_hi_odd ((2 * (s.val / 2) + 5) % 6) (by omega) (by omega),
                 hw_lo_even (2 * (s.val / 2)) (by omega) (by omega)⟩
        · exact ⟨(hw_mem_lt _).2.1, (hw_mem_lt _).2.1, (hw_mem_lt _).2.2, (hw_mem_lt _).2.2,
                 hw_hi_odd (2 * (s.val / 2) + 1) (by omega) (by omega),
                 hw_lo_even (2 * (s.val / 2)) (by omega) (by omega)⟩
      · 
        intro j
        refine ⟨by simp [lowRuns], by simp [highRuns], fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
        · intro u hu
          simp only [lowRuns, List.mem_singleton] at hu
          subst hu
          exact ⟨(hw_mem_lt _).1, (hw_mem_lt _).2.1, (hw_mem_lt _).2.2,
                 hw_lo_even (2 * j.val) (by omega) (by omega)⟩
        · intro x hx
          simp only [highRuns, List.mem_singleton] at hx
          subst hx
          exact ⟨(hw_mem_lt _).1, (hw_mem_lt _).2.1, (hw_mem_lt _).2.2,
                 hw_hi_odd (2 * j.val + 1) (by omega) (by omega)⟩
      · 
        intro j₁ j₂ hne
        constructor
        · intro x hx₁ hx₂
          simp only [lowRuns, List.mem_singleton] at hx₁ hx₂
          have := hw_inj (2 * j₁.val) (by omega) (2 * j₂.val) (by omega) (hx₁.symm.trans hx₂)
          exact hne (Fin.ext (by omega))
        · intro x hx₁ hx₂
          simp only [highRuns, List.mem_singleton] at hx₁ hx₂
          have := hw_inj (2 * j₁.val + 1) (by omega) (2 * j₂.val + 1) (by omega) (hx₁.symm.trans hx₂)
          exact hne (Fin.ext (by omega))
      · 
        have hmod_cyc3 : ∀ n < 3,
            (2 * ((n + 1) % k) + 5) % 6 = 2 * n + 1 ∧
            (2 * n + 1 + 1) % 6 = 2 * ((n + 1) % k) := by
          intro n hn
          rw [hk3]
          omega
        intro j
        have hj_lt3 : j.val < 3 := by omega
        dsimp only
        dsimp only [lowRuns, highRuns]
        have heIn : bdyEdges ⟨2 * j.val, by omega⟩ = (w ((2 * j.val + 5) % 6), w (2 * j.val)) := by
          dsimp [bdyEdges]
          have hdiv : (2 * j.val) / 2 = j.val := by omega
          have hmod : (2 * j.val) % 2 = 0 := by omega
          rw [hdiv, if_pos hmod]
        have heOut : bdyEdges ⟨2 * j.val + 1, by omega⟩ = (w (2 * j.val + 1), w (2 * j.val)) := by
          dsimp [bdyEdges]
          have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
          have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
          rw [hdiv, if_neg hmod]
        have hlt_2k : 2 * ((j.val + 1) % k) < 2 * k := by
          have := Nat.mod_lt (j.val + 1) (by omega : 0 < k)
          omega
        have heInNext : bdyEdges ⟨2 * ((j.val + 1) % k), hlt_2k⟩ =
            (w (2 * j.val + 1), w (2 * ((j.val + 1) % k))) := by
          dsimp [bdyEdges]
          have hdiv : (2 * ((j.val + 1) % k)) / 2 = (j.val + 1) % k := by omega
          have hmod : (2 * ((j.val + 1) % k)) % 2 = 0 := by omega
          rw [hdiv, if_pos hmod, (hmod_cyc3 j.val hj_lt3).1]
        rw [heIn, heOut, heInNext]
        refine ⟨List.nodup_singleton _, List.nodup_singleton _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · have hmod : ((2 * j.val + 5) % 6 + 1) % 6 = 2 * j.val := by omega
          have hst := hw_star ((2 * j.val + 5) % 6) (by omega)
          rwa [hmod] at hst
        · have hmod : (2 * j.val + 1) % 6 = 2 * j.val + 1 := by omega
          have hst := hw_star (2 * j.val) (by omega)
          rwa [hmod] at hst
        · have hst := hw_star (2 * j.val + 1) (by omega)
          rwa [(hmod_cyc3 j.val hj_lt3).2] at hst
        · intro r hr; simp at hr
        · intro r hr; simp at hr
      · 
        intro u hu
        obtain ⟨r, hr, rfl⟩ := hw_surj u hu
        constructor
        · intro hlo
          have hbf : b_raw (m₀ + r) = false := (hw_b r).2.2.1.mpr hlo
          rw [hb_r r hr] at hbf
          have hnot := of_decide_eq_false hbf
          have heven : r % 2 = 0 := by omega
          refine ⟨⟨r / 2, by omega⟩, ?_⟩
          simp only [lowRuns, List.mem_singleton]
          exact congrArg w (by omega)
        · intro hhi
          have hbt : b_raw (m₀ + r) = true := (hw_b r).1.mpr hhi
          rw [hb_r r hr] at hbt
          have hodd : r % 2 = 1 := of_decide_eq_true hbt
          refine ⟨⟨r / 2, by omega⟩, ?_⟩
          simp only [highRuns, List.mem_singleton]
          exact congrArg w (by omega)
      · 
        intro m hm h1 _
        let r := (m + 6 - m₀) % 6
        have hr : r < 6 := by omega
        have hmr : (m₀ + r) % 6 = m := by dsimp [r]; omega
        have hmr1 : (m₀ + ((r + 1) % 6)) % 6 = (m + 1) % 6 := by dsimp [r]; omega
        have hwr : w r = lk.getD m 0 := by dsimp [w]; rw [hmr]
        have hwr1 : w ((r + 1) % 6) = lk.getD ((m + 1) % 6) 0 := by dsimp [w]; rw [hmr1]
        rw [← hwr] at h1
        have hbt : decide (r % 2 = 1) = true := (hb_r r hr).symm.trans ((hw_b r).1.mpr h1)
        have hodd : r % 2 = 1 := of_decide_eq_true hbt
        let j_idx := ((r + 1) % 6) / 2
        refine ⟨⟨j_idx, by omega⟩, ?_⟩
        dsimp only [bdyEdges]
        have hdiv : (2 * j_idx) / 2 = j_idx := by omega
        have hmod : (2 * j_idx) % 2 = 0 := by omega
        have hr_eq1 : (2 * j_idx + 5) % 6 = r := by dsimp [j_idx]; omega
        have hr_eq2 : 2 * j_idx = (r + 1) % 6 := by dsimp [j_idx]; omega
        rw [hdiv, if_pos hmod, hr_eq1, hr_eq2, hwr, hwr1]
      · 
        intro j
        let r := (2 * j.val + 5) % 6
        refine ⟨(m₀ + r) % 6, by omega, ?_⟩
        dsimp only [bdyEdges, w]
        have hdiv : (2 * j.val) / 2 = j.val := by omega
        have hmod : (2 * j.val) % 2 = 0 := by omega
        have hm1 : ((m₀ + r) % 6 + 1) % 6 = (m₀ + 2 * j.val) % 6 := by dsimp [r]; omega
        rw [hdiv, if_pos hmod, hm1]
      · 
        intro j
        refine ⟨(m₀ + 2 * j.val) % 6, by omega, ?_⟩
        dsimp only [bdyEdges, w]
        have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
        have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
        have hm1 : ((m₀ + 2 * j.val) % 6 + 1) % 6 = (m₀ + (2 * j.val + 1)) % 6 := by omega
        rw [hdiv, if_neg hmod, hm1]

  obtain ⟨hk, bdyEdges, lowRuns, highRuns, h2k, hBdyInj, hBdyProps, hRunsBounds,
    hRunsDisj, hRunsStar, hLkInRuns, hB1, hB2_in, hB2_out⟩ := hRunsPart

  
  
  
  have hDedupMem : ∀ (xs : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ dedupNatPairs xs ↔ e ∈ xs := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x rest ih =>
        intro e
        dsimp only [dedupNatPairs]
        split_ifs with hc_mem
        · have hx_rest : x ∈ rest := (ih x).mp (List.contains_iff_mem.mp hc_mem)
          rw [ih e, List.mem_cons]
          exact ⟨fun h => Or.inr h, fun h => by rcases h with rfl | h' <;> assumption⟩
        · rw [List.mem_cons, List.mem_cons, ih e]

  have hActMemIff : ∀ (t : ℝ) (e : ℕ × ℕ),
      e ∈ activeMeshEdges R X t ↔ ∃ e₂, (e, e₂) ∈ activeTransitionPairs R X t := by
    intro t e
    unfold activeMeshEdges
    rw [(List.mergeSort_perm _ lexNatPairLe).mem_iff, hDedupMem, List.mem_map]
    exact ⟨fun ⟨⟨a, b⟩, hp, hab⟩ => ⟨b, by subst hab; exact hp⟩,
           fun ⟨e₂, hp⟩ => ⟨(e, e₂), hp, rfl⟩⟩

  let g_act : ℝ → (ℕ × ℕ × ℕ) → Option ((ℕ × ℕ) × (ℕ × ℕ)) := fun t T =>
    let eds : List (ℕ × ℕ) := [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]
    let eIn := eds.find? (fun e =>
      @decide ((X e.1).2 > t ∧ t > (X e.2).2) (Classical.propDecidable _))
    let eOut := eds.find? (fun e =>
      @decide ((X e.1).2 < t ∧ t < (X e.2).2) (Classical.propDecidable _))
    match eIn, eOut with
    | some (x, y), some (z, w) => some ((x, y), (w, z))
    | _, _ => none

  have find_some_mem_prop : ∀ {α : Type} (xs : List α) (p : α → Bool) (a : α),
      xs.find? p = some a → a ∈ xs ∧ p a = true := by
    intro α xs p a
    induction xs with
    | nil => intro h; cases h
    | cons x rest ih =>
        intro h
        dsimp only [List.find?] at h
        cases hpx : p x
        · rw [hpx] at h
          obtain ⟨hm, hp⟩ := ih h
          exact ⟨List.mem_cons_of_mem x hm, hp⟩
        · rw [hpx] at h
          have hxa : x = a := Option.some.inj h
          subst hxa
          exact ⟨by simp, hpx⟩

  have hg_act_fst : ∀ (t : ℝ) (T : ℕ × ℕ × ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)),
      g_act t T = some p →
      p.1 ∈ triEdges T ∧ ((X p.1.1).2 > t ∧ t > (X p.1.2).2) := by
    intro t T p hg
    dsimp only [g_act] at hg
    set eIn := (triEdges T).find? (fun e =>
      @decide ((X e.1).2 > t ∧ t > (X e.2).2) (Classical.propDecidable _)) with heIn_def
    set eOut := (triEdges T).find? (fun e =>
      @decide ((X e.1).2 < t ∧ t < (X e.2).2) (Classical.propDecidable _)) with heOut_def
    cases h1 : eIn with
    | none => rw [h1] at hg; cases hg
    | some xy =>
        cases h2 : eOut with
        | none => rw [h1, h2] at hg; cases hg
        | some zw =>
            rw [h1, h2] at hg
            rcases xy with ⟨x, y⟩
            rcases zw with ⟨z, w⟩
            have hp_eq : ((x, y), (w, z)) = p := Option.some.inj hg
            subst hp_eq
            obtain ⟨hmem, hsome⟩ := find_some_mem_prop (triEdges T) _ (x, y) h1
            exact ⟨hmem, @of_decide_eq_true _ (Classical.propDecidable _) hsome⟩

  have hActFstNd : ∀ t : ℝ, ((activeTransitionPairs R X t).map Prod.fst).Nodup := by
    intro t
    have hAux : ∀ ts : List (ℕ × ℕ × ℕ), (ts.flatMap triEdges).Nodup →
        ((ts.filterMap (g_act t)).map Prod.fst).Nodup ∧
        (∀ p ∈ ts.filterMap (g_act t), p.1 ∈ ts.flatMap triEdges) := by
      intro ts
      induction ts with
      | nil => intro _; exact ⟨List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h)⟩
      | cons T rest ih =>
          intro hnd
          rw [List.flatMap_cons, List.nodup_append] at hnd
          obtain ⟨_, hndRest, hdisj⟩ := hnd
          obtain ⟨ih_nd, ih_mem⟩ := ih hndRest
          refine ⟨?_, ?_⟩
          · rw [List.filterMap_cons]
            cases hg : g_act t T with
            | none => exact ih_nd
            | some p =>
                rw [List.map_cons, List.nodup_cons]
                refine ⟨?_, ih_nd⟩
                intro hmem
                rw [List.mem_map] at hmem
                rcases hmem with ⟨q, hq, hqp⟩
                have hp_T : p.1 ∈ triEdges T := (hg_act_fst t T p hg).1
                have hq_rest : p.1 ∈ rest.flatMap triEdges := hqp ▸ ih_mem q hq
                exact hdisj p.1 hp_T p.1 hq_rest rfl
          · intro p hp
            rw [List.mem_filterMap] at hp
            rcases hp with ⟨T', hT', hg'⟩
            rw [List.flatMap_cons, List.mem_append]
            simp only [List.mem_cons] at hT'
            rcases hT' with hEq | hrest
            · subst hEq
              exact Or.inl (hg_act_fst t T' p hg').1
            · exact Or.inr (ih_mem p (List.mem_filterMap.mpr ⟨T', hrest, hg'⟩))
    exact (hAux (hexPolarTriangles R) hDirNd').1

  have hTransEval : ∀ (t : ℝ) (e₁ e₂ : ℕ × ℕ),
      (e₁, e₂) ∈ activeTransitionPairs R X t →
      e₁ ∈ activeMeshEdges R X t ∧ nextActiveEdge R X t e₁ = e₂ := by
    intro t e₁ e₂ hmem
    refine ⟨(hActMemIff t e₁).mpr ⟨e₂, hmem⟩, ?_⟩
    unfold nextActiveEdge
    cases hfind : (activeTransitionPairs R X t).find? (fun p => p.1 == e₁) with
    | none =>
        have hfalse := List.find?_eq_none.mp hfind (e₁, e₂) hmem
        simp at hfalse
    | some p' =>
        obtain ⟨hp'_mem, hp'_beq⟩ :=
          find_some_mem_prop (activeTransitionPairs R X t) (fun p => p.1 == e₁) p' hfind
        have hp'_eq1 : p'.1 = e₁ := beq_iff_eq.mp hp'_beq
        have hp'_eq : p' = (e₁, e₂) :=
          List.inj_on_of_nodup_map (hActFstNd t) hp'_mem hmem hp'_eq1
        rw [hp'_eq]
        rfl

  have hTriShift : ∀ {x y z : ℕ}, triMemStar R x y z → triMemStar R y z x := by
    intro x y z h
    unfold triMemStar at h ⊢
    tauto

  have hTriHHL : ∀ (t : ℝ) (x y z : ℕ),
      triMemStar R x y z →
      t < (X x).2 → t < (X y).2 → (X z).2 < t →
      ((y, z), (x, z)) ∈ activeTransitionPairs R X t := by
    intro t x y z hTri hx hy hz
    let pIn : ℕ × ℕ → Bool := fun e =>
      @decide ((X e.1).2 > t ∧ t > (X e.2).2) (Classical.propDecidable _)
    let pOut : ℕ × ℕ → Bool := fun e =>
      @decide ((X e.1).2 < t ∧ t < (X e.2).2) (Classical.propDecidable _)
    have hi_xy : pIn (x, y) = false := cdec_false (fun ⟨h1, h2⟩ => by linarith)
    have hi_yz : pIn (y, z) = true := cdec_true ⟨hy, hz⟩
    have hi_zx : pIn (z, x) = false := cdec_false (fun ⟨h1, h2⟩ => by linarith)
    have ho_xy : pOut (x, y) = false := cdec_false (fun ⟨h1, h2⟩ => by linarith)
    have ho_yz : pOut (y, z) = false := cdec_false (fun ⟨h1, h2⟩ => by linarith)
    have ho_zx : pOut (z, x) = true := cdec_true ⟨hz, hx⟩
    unfold activeTransitionPairs
    rw [List.mem_filterMap]
    rcases hTri with h1 | h2 | h3
    · refine ⟨(x, y, z), h1, ?_⟩
      change (match [(x, y), (y, z), (z, x)].find? pIn,
                    [(x, y), (y, z), (z, x)].find? pOut with
              | some (a, b), some (c, d) => some ((a, b), (d, c))
              | _, _ => none) = some ((y, z), (x, z))
      simp [List.find?, hi_xy, hi_yz, ho_xy, ho_yz, ho_zx]
    · refine ⟨(y, z, x), h2, ?_⟩
      change (match [(y, z), (z, x), (x, y)].find? pIn,
                    [(y, z), (z, x), (x, y)].find? pOut with
              | some (a, b), some (c, d) => some ((a, b), (d, c))
              | _, _ => none) = some ((y, z), (x, z))
      simp [List.find?, hi_yz, ho_yz, ho_zx]
    · refine ⟨(z, x, y), h3, ?_⟩
      change (match [(z, x), (x, y), (y, z)].find? pIn,
                    [(z, x), (x, y), (y, z)].find? pOut with
              | some (a, b), some (c, d) => some ((a, b), (d, c))
              | _, _ => none) = some ((y, z), (x, z))
      simp [List.find?, hi_zx, hi_xy, hi_yz, ho_zx]

  have hTriHLL : ∀ (t : ℝ) (x y z : ℕ),
      triMemStar R x y z →
      t < (X x).2 → (X y).2 < t → (X z).2 < t →
      ((x, y), (x, z)) ∈ activeTransitionPairs R X t := by
    intro t x y z hTri hx hy hz
    let pIn : ℕ × ℕ → Bool := fun e =>
      @decide ((X e.1).2 > t ∧ t > (X e.2).2) (Classical.propDecidable _)
    let pOut : ℕ × ℕ → Bool := fun e =>
      @decide ((X e.1).2 < t ∧ t < (X e.2).2) (Classical.propDecidable _)
    have hi_xy : pIn (x, y) = true := cdec_true ⟨hx, hy⟩
    have hi_yz : pIn (y, z) = false := cdec_false (fun ⟨h1, h2⟩ => by linarith)
    have hi_zx : pIn (z, x) = false := cdec_false (fun ⟨h1, h2⟩ => by linarith)
    have ho_xy : pOut (x, y) = false := cdec_false (fun ⟨h1, h2⟩ => by linarith)
    have ho_yz : pOut (y, z) = false := cdec_false (fun ⟨h1, h2⟩ => by linarith)
    have ho_zx : pOut (z, x) = true := cdec_true ⟨hz, hx⟩
    unfold activeTransitionPairs
    rw [List.mem_filterMap]
    rcases hTri with h1 | h2 | h3
    · refine ⟨(x, y, z), h1, ?_⟩
      change (match [(x, y), (y, z), (z, x)].find? pIn,
                    [(x, y), (y, z), (z, x)].find? pOut with
              | some (a, b), some (c, d) => some ((a, b), (d, c))
              | _, _ => none) = some ((x, y), (x, z))
      simp [List.find?, hi_xy, ho_xy, ho_yz, ho_zx]
    · refine ⟨(y, z, x), h2, ?_⟩
      change (match [(y, z), (z, x), (x, y)].find? pIn,
                    [(y, z), (z, x), (x, y)].find? pOut with
              | some (a, b), some (c, d) => some ((a, b), (d, c))
              | _, _ => none) = some ((x, y), (x, z))
      simp [List.find?, hi_yz, hi_zx, hi_xy, ho_yz, ho_zx]
    · refine ⟨(z, x, y), h3, ?_⟩
      change (match [(z, x), (x, y), (y, z)].find? pIn,
                    [(z, x), (x, y), (y, z)].find? pOut with
              | some (a, b), some (c, d) => some ((a, b), (d, c))
              | _, _ => none) = some ((x, y), (x, z))
      simp [List.find?, hi_zx, hi_xy, ho_zx]

  have hEdgeVertsInTri : ∀ (T : ℕ × ℕ × ℕ) (e : ℕ × ℕ),
      e ∈ triEdges T → e.1 ∈ [T.1, T.2.1, T.2.2] ∧ e.2 ∈ [T.1, T.2.1, T.2.2] := by
    intro T e he
    simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp

  
  have ht₀_m_bounds : tStar - δ_win < t₀_m ∧ t₀_m < tStar ∧ t₀_m < tStar + δ_win := by
    dsimp [t₀_m]; exact ⟨by linarith, by linarith, by linarith⟩

  have hLowGetHt : ∀ (j : Fin k) (idx : ℕ), idx < (lowRuns j).length →
      (X ((lowRuns j).getD idx 0)).2 < t₀_m := by
    intro j idx hidx
    have hmem : (lowRuns j).getD idx 0 ∈ lowRuns j := by
      rw [List.getD_eq_getElem (lowRuns j) 0 hidx]
      exact List.getElem_mem hidx
    have hlt := ((hRunsBounds j).2.2.2.1 _ hmem).2.2.2
    linarith [ht₀_m_bounds.1]

  have hStarWalk_m : ∀ j : Fin k,
      nextActiveEdge R X t₀_m (bdyEdges ⟨2 * j.val, by omega⟩) =
        (v₀, (lowRuns j).getD 0 0) ∧
      (∀ r : ℕ, r + 1 < (lowRuns j).length →
        (v₀, (lowRuns j).getD r 0) ∈ activeMeshEdges R X t₀_m ∧
        nextActiveEdge R X t₀_m (v₀, (lowRuns j).getD r 0) =
          (v₀, (lowRuns j).getD (r + 1) 0)) ∧
      ((v₀, (lowRuns j).getD ((lowRuns j).length - 1) 0) ∈ activeMeshEdges R X t₀_m ∧
       nextActiveEdge R X t₀_m (v₀, (lowRuns j).getD ((lowRuns j).length - 1) 0) =
         bdyEdges ⟨2 * j.val + 1, by omega⟩) := by
    intro j
    have hL_ge1 : 1 ≤ (lowRuns j).length := (hRunsBounds j).1
    rcases hRunsStar j with ⟨_, _, hLo0, hLoLast, _, _, hTriIn, hTriOut, _, hTriStep, _⟩
    let eIn := bdyEdges ⟨2 * j.val, by omega⟩
    let eOut := bdyEdges ⟨2 * j.val + 1, by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · have hp : ((eIn.1, (lowRuns j).getD 0 0), (v₀, (lowRuns j).getD 0 0)) ∈
          activeTransitionPairs R X t₀_m :=
        hTriHHL t₀_m v₀ eIn.1 ((lowRuns j).getD 0 0) hTriIn
          ht₀_m_bounds.2.1
          (by have := (hBdyProps ⟨2 * j.val, by omega⟩).2.2.2.2.1; linarith [ht₀_m_bounds.2.2])
          (hLowGetHt j 0 (by omega))
      have heIn_eq : (eIn.1, (lowRuns j).getD 0 0) = eIn := Prod.ext rfl hLo0
      rw [heIn_eq] at hp
      exact (hTransEval t₀_m eIn _ hp).2
    · intro r hr1
      have hp : ((v₀, (lowRuns j).getD r 0), (v₀, (lowRuns j).getD (r + 1) 0)) ∈
          activeTransitionPairs R X t₀_m :=
        hTriHLL t₀_m v₀ ((lowRuns j).getD r 0) ((lowRuns j).getD (r + 1) 0) (hTriStep r hr1)
          ht₀_m_bounds.2.1 (hLowGetHt j r (by omega)) (hLowGetHt j (r + 1) hr1)
      exact hTransEval t₀_m _ _ hp
    · have hp : ((v₀, (lowRuns j).getD ((lowRuns j).length - 1) 0),
          (eOut.1, (lowRuns j).getD ((lowRuns j).length - 1) 0)) ∈
          activeTransitionPairs R X t₀_m :=
        hTriHHL t₀_m eOut.1 v₀ ((lowRuns j).getD ((lowRuns j).length - 1) 0)
          (hTriShift (hTriShift hTriOut))
          (by have := (hBdyProps ⟨2 * j.val + 1, by omega⟩).2.2.2.2.1; linarith [ht₀_m_bounds.2.2])
          ht₀_m_bounds.2.1
          (hLowGetHt j ((lowRuns j).length - 1) (by omega))
      have heOut_eq : (eOut.1, (lowRuns j).getD ((lowRuns j).length - 1) 0) = eOut :=
        Prod.ext rfl hLoLast
      rw [heOut_eq] at hp
      exact hTransEval t₀_m _ eOut hp

  have hC11 : ∀ e ∈ activeMeshEdges R X t₀_m,
      v₀ ∈ [e.1, e.2] ↔ ∃ j : Fin k, ∃ u ∈ lowRuns j, e = (v₀, u) := by
    intro e he
    constructor
    · intro hv₀_e
      obtain ⟨e₂, hp⟩ := (hActMemIff t₀_m e).mp he
      rw [activeTransitionPairs, List.mem_filterMap] at hp
      rcases hp with ⟨T, hT, hg⟩
      obtain ⟨he_tri, he1_gt, he2_lt⟩ := hg_act_fst t₀_m T (e, e₂) hg
      obtain ⟨he1_in, he2_in⟩ := hEdgeVertsInTri T e he_tri
      have he2_ne : e.2 ≠ v₀ := by
        intro heq; rw [heq] at he2_lt; linarith [ht₀_m_bounds.2.1]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv₀_e
      have he1_eq : e.1 = v₀ := by
        rcases hv₀_e with h1 | h2
        · exact h1.symm
        · exact False.elim (he2_ne h2.symm)
      have hv₀_inT : v₀ ∈ [T.1, T.2.1, T.2.2] := he1_eq ▸ he1_in
      have he2_lk : e.2 ∈ lk := hStarInLk T hT hv₀_inT e.2 he2_in he2_ne
      obtain ⟨j, hj⟩ := (hLkInRuns e.2 he2_lk).1 (by linarith [ht₀_m_bounds.2.1])
      exact ⟨j, e.2, hj, Prod.ext he1_eq rfl⟩
    · rintro ⟨j, u, _, rfl⟩
      simp

  have hC12 : ∀ j : Fin k, ∀ u ∈ lowRuns j, (v₀, u) ∈ activeMeshEdges R X t₀_m := by
    intro j u hu
    rw [List.mem_iff_getElem] at hu
    rcases hu with ⟨idx, hidx, rfl⟩
    rw [← List.getD_eq_getElem (lowRuns j) 0 hidx]
    by_cases hlt : idx + 1 < (lowRuns j).length
    · exact ((hStarWalk_m j).2.1 idx hlt).1
    · have hlast : idx = (lowRuns j).length - 1 := by omega
      rw [hlast]
      exact (hStarWalk_m j).2.2.1

  have hC13 : ∀ j : Fin k,
      nextActiveEdge R X t₀_m (bdyEdges ⟨2 * j.val, by omega⟩) =
        (v₀, (lowRuns j).getD 0 0) ∧
      (∀ r : ℕ, r + 1 < (lowRuns j).length →
        nextActiveEdge R X t₀_m (v₀, (lowRuns j).getD r 0) =
          (v₀, (lowRuns j).getD (r + 1) 0)) ∧
      nextActiveEdge R X t₀_m (v₀, (lowRuns j).getD ((lowRuns j).length - 1) 0) =
        bdyEdges ⟨2 * j.val + 1, by omega⟩ := by
    intro j
    exact ⟨(hStarWalk_m j).1, fun r hr => ((hStarWalk_m j).2.1 r hr).2, (hStarWalk_m j).2.2.2⟩

  
  have ht₀_p_bounds : tStar - δ_win < t₀_p ∧ tStar < t₀_p ∧ t₀_p < tStar + δ_win := by
    dsimp [t₀_p]; exact ⟨by linarith, by linarith, by linarith⟩

  have hHighGetHt : ∀ (j : Fin k) (idx : ℕ), idx < (highRuns j).length →
      t₀_p < (X ((highRuns j).getD idx 0)).2 := by
    intro j idx hidx
    have hmem : (highRuns j).getD idx 0 ∈ highRuns j := by
      rw [List.getD_eq_getElem (highRuns j) 0 hidx]
      exact List.getElem_mem hidx
    have hgt := ((hRunsBounds j).2.2.2.2 _ hmem).2.2.2
    linarith [ht₀_p_bounds.2.2]

  have hGetDRev : ∀ (xs : List ℕ) (idx : ℕ), idx < xs.length →
      xs.reverse.getD idx 0 = xs.getD (xs.length - 1 - idx) 0 := by
    intro xs idx hidx
    have hrev : idx < xs.reverse.length := by rw [List.length_reverse]; exact hidx
    have hsub : xs.length - 1 - idx < xs.length := by omega
    rw [List.getD_eq_getElem xs.reverse 0 hrev, List.getD_eq_getElem xs 0 hsub, List.getElem_reverse]

  have hModPredSucc : ∀ n < k,
      (((n + k - 1) % k) + 1) % k = n ∧ (((n + 1) % k) + k - 1) % k = n := by
    intro n hn
    rcases hk with hk2 | hk3
    · rw [hk2] at hn ⊢; omega
    · rw [hk3] at hn ⊢; omega

  have hStarWalk_p : ∀ j_in : Fin k,
      let j_hi : Fin k := ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      let hrRev := (highRuns j_hi).reverse
      nextActiveEdge R X t₀_p (bdyEdges ⟨2 * j_in.val, by omega⟩) =
        (hrRev.getD 0 0, v₀) ∧
      (∀ r : ℕ, r + 1 < hrRev.length →
        (hrRev.getD r 0, v₀) ∈ activeMeshEdges R X t₀_p ∧
        nextActiveEdge R X t₀_p (hrRev.getD r 0, v₀) =
          (hrRev.getD (r + 1) 0, v₀)) ∧
      ((hrRev.getD (hrRev.length - 1) 0, v₀) ∈ activeMeshEdges R X t₀_p ∧
       nextActiveEdge R X t₀_p (hrRev.getD (hrRev.length - 1) 0, v₀) =
         bdyEdges ⟨2 * j_hi.val + 1, by omega⟩) := by
    intro j_in j_hi hrRev
    have hL_ge1 : 1 ≤ (highRuns j_hi).length := (hRunsBounds j_hi).2.1
    have hRevLen : hrRev.length = (highRuns j_hi).length := List.length_reverse
    have hRunStar_hi := hRunsStar j_hi
    dsimp only at hRunStar_hi
    rcases hRunStar_hi with ⟨_, _, _, hLoLast, hHi0, hHiLast, _, hTriOut, hTriInNext, _, hTriHiStep⟩
    have hlt_2k_hi : 2 * ((j_hi.val + 1) % k) < 2 * k := by
      have := Nat.mod_lt (j_hi.val + 1) (by omega : 0 < k)
      omega
    have hbdy_in_eq : bdyEdges ⟨2 * ((j_hi.val + 1) % k), hlt_2k_hi⟩ =
        bdyEdges ⟨2 * j_in.val, by omega⟩ := by
      apply congrArg bdyEdges
      apply Fin.ext
      dsimp [j_hi]
      rw [(hModPredSucc j_in.val j_in.isLt).1]
    rw [hbdy_in_eq] at hHiLast hTriInNext
    let e_in := bdyEdges ⟨2 * j_in.val, by omega⟩
    let eOut := bdyEdges ⟨2 * j_hi.val + 1, by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · have hrev0 : hrRev.getD 0 0 = (highRuns j_hi).getD ((highRuns j_hi).length - 1) 0 := by
        simpa using hGetDRev (highRuns j_hi) 0 (by omega)
      rw [hrev0]
      have hp : ((e_in.1, e_in.2), (e_in.1, v₀)) ∈ activeTransitionPairs R X t₀_p := by
        have htr' : triMemStar R e_in.1 e_in.2 v₀ := by
          rw [hHiLast] at hTriInNext
          exact hTriShift hTriInNext
        exact hTriHLL t₀_p e_in.1 e_in.2 v₀ htr'
          (by have := (hBdyProps ⟨2 * j_in.val, by omega⟩).2.2.2.2.1; linarith [ht₀_p_bounds.2.2])
          (by have := (hBdyProps ⟨2 * j_in.val, by omega⟩).2.2.2.2.2; linarith [ht₀_p_bounds.1])
          ht₀_p_bounds.2.1
      rw [hHiLast]
      exact (hTransEval t₀_p e_in (e_in.1, v₀) hp).2
    · intro r hr1
      rw [hRevLen] at hr1
      let s := (highRuns j_hi).length - 2 - r
      have hs1 : s + 1 = (highRuns j_hi).length - 1 - r := by dsimp [s]; omega
      have hs_lt : s + 1 < (highRuns j_hi).length := by omega
      have hrev_r : hrRev.getD r 0 = (highRuns j_hi).getD (s + 1) 0 := by
        rw [hGetDRev (highRuns j_hi) r (by omega), hs1]
      have hrev_r1 : hrRev.getD (r + 1) 0 = (highRuns j_hi).getD s 0 := by
        rw [hGetDRev (highRuns j_hi) (r + 1) hr1]
        exact congrArg (fun idx => (highRuns j_hi).getD idx 0) (by dsimp [s]; omega)
      rw [hrev_r, hrev_r1]
      have hp : (((highRuns j_hi).getD (s + 1) 0, v₀), ((highRuns j_hi).getD s 0, v₀)) ∈
          activeTransitionPairs R X t₀_p :=
        hTriHHL t₀_p ((highRuns j_hi).getD s 0) ((highRuns j_hi).getD (s + 1) 0) v₀
          (hTriShift (hTriHiStep s hs_lt))
          (hHighGetHt j_hi s (by omega))
          (hHighGetHt j_hi (s + 1) hs_lt)
          ht₀_p_bounds.2.1
      exact hTransEval t₀_p _ _ hp
    · have hrevL : hrRev.getD (hrRev.length - 1) 0 = (highRuns j_hi).getD 0 0 := by
        rw [hRevLen, hGetDRev (highRuns j_hi) ((highRuns j_hi).length - 1) (by omega)]
        exact congrArg (fun idx => (highRuns j_hi).getD idx 0) (by omega)
      rw [hrevL, hHi0]
      have htr' : triMemStar R eOut.1 v₀ eOut.2 := by
        rw [hLoLast] at hTriOut
        exact hTriShift (hTriShift hTriOut)
      have hp : ((eOut.1, v₀), (eOut.1, eOut.2)) ∈ activeTransitionPairs R X t₀_p :=
        hTriHLL t₀_p eOut.1 v₀ eOut.2 htr'
          (by have := (hBdyProps ⟨2 * j_hi.val + 1, by omega⟩).2.2.2.2.1; linarith [ht₀_p_bounds.2.2])
          ht₀_p_bounds.2.1
          (by have := (hBdyProps ⟨2 * j_hi.val + 1, by omega⟩).2.2.2.2.2; linarith [ht₀_p_bounds.1])
      exact hTransEval t₀_p (eOut.1, v₀) eOut hp

  have hC14 : ∀ e ∈ activeMeshEdges R X t₀_p,
      v₀ ∈ [e.1, e.2] ↔ ∃ j_hi : Fin k, ∃ w ∈ highRuns j_hi, e = (w, v₀) := by
    intro e he
    constructor
    · intro hv₀_e
      obtain ⟨e₂, hp⟩ := (hActMemIff t₀_p e).mp he
      rw [activeTransitionPairs, List.mem_filterMap] at hp
      rcases hp with ⟨T, hT, hg⟩
      obtain ⟨he_tri, he1_gt, he2_lt⟩ := hg_act_fst t₀_p T (e, e₂) hg
      obtain ⟨he1_in, he2_in⟩ := hEdgeVertsInTri T e he_tri
      have he1_ne : e.1 ≠ v₀ := by
        intro heq; rw [heq] at he1_gt; linarith [ht₀_p_bounds.2.1]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv₀_e
      have he2_eq : e.2 = v₀ := by
        rcases hv₀_e with h1 | h2
        · exact False.elim (he1_ne h1.symm)
        · exact h2.symm
      have hv₀_inT : v₀ ∈ [T.1, T.2.1, T.2.2] := he2_eq ▸ he2_in
      have he1_lk : e.1 ∈ lk := hStarInLk T hT hv₀_inT e.1 he1_in he1_ne
      obtain ⟨j_hi, hj_hi⟩ := (hLkInRuns e.1 he1_lk).2 (by linarith [ht₀_p_bounds.2.1])
      exact ⟨j_hi, e.1, hj_hi, Prod.ext rfl he2_eq⟩
    · rintro ⟨j_hi, w, _, rfl⟩
      simp

  have hC15 : ∀ j_hi : Fin k, ∀ w ∈ highRuns j_hi, (w, v₀) ∈ activeMeshEdges R X t₀_p := by
    intro j_hi w hw
    let j_in : Fin k := ⟨(j_hi.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hj_hi_eq : (⟨(j_in.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j_hi := by
      apply Fin.ext
      dsimp [j_in]
      exact (hModPredSucc j_hi.val j_hi.isLt).2
    have hw_rev : w ∈ (highRuns j_hi).reverse := List.mem_reverse.mpr hw
    rw [List.mem_iff_getElem] at hw_rev
    rcases hw_rev with ⟨idx, hidx, rfl⟩
    rw [← List.getD_eq_getElem (highRuns j_hi).reverse 0 hidx]
    have hWalk_mid := (hStarWalk_p j_in).2.1
    have hWalk_end := (hStarWalk_p j_in).2.2.1
    rw [hj_hi_eq] at hWalk_mid hWalk_end
    by_cases hlt : idx + 1 < (highRuns j_hi).reverse.length
    · exact (hWalk_mid idx hlt).1
    · have hlast : idx = (highRuns j_hi).reverse.length - 1 := by omega
      rw [hlast]
      exact hWalk_end

  have hC16 : ∀ j_in : Fin k,
      let j_hi : Fin k := ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      let hrRev := (highRuns j_hi).reverse
      nextActiveEdge R X t₀_p (bdyEdges ⟨2 * j_in.val, by omega⟩) =
        (hrRev.getD 0 0, v₀) ∧
      (∀ r : ℕ, r + 1 < hrRev.length →
        nextActiveEdge R X t₀_p (hrRev.getD r 0, v₀) =
          (hrRev.getD (r + 1) 0, v₀)) ∧
      nextActiveEdge R X t₀_p (hrRev.getD (hrRev.length - 1) 0, v₀) =
        bdyEdges ⟨2 * j_hi.val + 1, by omega⟩ := by
    intro j_in
    exact ⟨(hStarWalk_p j_in).1, fun r hr => ((hStarWalk_p j_in).2.1 r hr).2, (hStarWalk_p j_in).2.2.2⟩

  
  
  
  have hC9 : ∀ T ∈ hexPolarTriangles R, ∀ e ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)],
      v₀ ∉ [e.1, e.2] → tStar < (X e.1).2 → (X e.2).2 < tStar →
      (v₀ ∈ [T.1, T.2.1, T.2.2] ↔ ∃ j : Fin k, e = bdyEdges ⟨2 * j.val, by omega⟩) := by
    intro T hT e he hv₀_not h1 h2
    constructor
    · intro hv₀T
      obtain ⟨m, hm, rfl⟩ := hStarFreeEdge T hT hv₀T e he hv₀_not
      exact hB1 m hm h1 h2
    · rintro ⟨j, rfl⟩
      obtain ⟨m, hm, heq⟩ := hB2_in j
      rw [heq] at he
      exact hStarUniqueOwner m hm T hT he

  have hC10 : ∀ T ∈ hexPolarTriangles R, v₀ ∉ [T.1, T.2.1, T.2.2] →
      ∀ j : Fin k,
        ((bdyEdges ⟨2 * j.val + 1, by omega⟩).2, (bdyEdges ⟨2 * j.val + 1, by omega⟩).1) ∉
          [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] := by
    intro T hT hv₀_notT j hmem
    obtain ⟨m, hm, heq⟩ := hB2_out j
    rw [heq] at hmem
    exact hv₀_notT (hStarUniqueOwner m hm T hT hmem)

  exact ⟨hk, bdyEdges, lowRuns, highRuns, h2k, hBdyInj, hBdyProps, hRunsBounds,
    hRunsDisj, hRunsStar, hStarInLk, hLkInRuns, hC9, hC10,
    hC11, hC12, hC13, hC14, hC15, hC16⟩


theorem regular_slice_bijection_and_orbit_alignment (R : ℕ) (X : ℕ → R3 × ℝ) (t : ℝ)
    (ht : 0 < t)
    (hBdy : ∀ w, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → (X w).2 = 0)
    (hTriV : ∀ T ∈ hexPolarTriangles R,
      T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧
      T.2.2 < hexPolarNumVerts R ∧ List.Nodup [T.1, T.2.1, T.2.2])
    (hDirNd : (hexPolarDirEdges R).Nodup)
    (hDirRev : ∀ e ∈ hexPolarDirEdges R,
      (hexPolarNumIntVerts R ≤ e.1 ∧ hexPolarNumIntVerts R ≤ e.2) ∨
      (e.2, e.1) ∈ hexPolarDirEdges R)
    (hReg : ∀ v < hexPolarNumIntVerts R, t ≠ (X v).2) :
    let eds := activeMeshEdges R X t
    let nxt := nextActiveEdge R X t
    let cycs := rawSliceEdgeCycles R X t
    (eds.Nodup ∧
      (∀ e : ℕ × ℕ, e ∈ eds ↔ e ∈ hexPolarDirEdges R ∧ (X e.1).2 > t ∧ t > (X e.2).2) ∧
      (∀ e ∈ eds,
        nxt e ∈ eds ∧
        (e, nxt e) ∈ activeTransitionPairs R X t ∧
        sublevelCompIdx R X t e.2 = sublevelCompIdx R X t (nxt e).2) ∧
      (∀ e₁ ∈ eds, ∀ e₂ ∈ eds, nxt e₁ = nxt e₂ → e₁ = e₂) ∧
      (∀ C ∈ cycs,
        1 ≤ C.length ∧ C.Nodup ∧ (∀ e ∈ C, e ∈ eds) ∧
        (∀ idx < C.length, C.getD ((idx + 1) % C.length) (0, 0) = nxt (C.getD idx (0, 0))) ∧
        (∀ e ∈ C, sublevelCompIdx R X t e.2 = sublevelCompIdx R X t (C.getD 0 (0, 0)).2)) ∧
      (∀ i₁ < cycs.length, ∀ i₂ < cycs.length, i₁ ≠ i₂ →
        List.Disjoint (cycs.getD i₁ []) (cycs.getD i₂ [])) ∧
      (∀ e ∈ eds, ∃ C ∈ cycs, e ∈ C)) ∧
    (∀ cycs_mod : List (List (ℕ × ℕ)),
      (∀ C' ∈ cycs_mod,
        1 ≤ C'.length ∧ C'.Nodup ∧ (∀ e ∈ C', e ∈ eds) ∧
        (∀ idx < C'.length, C'.getD ((idx + 1) % C'.length) (0, 0) = nxt (C'.getD idx (0, 0)))) →
      (∀ i₁ < cycs_mod.length, ∀ i₂ < cycs_mod.length, i₁ ≠ i₂ →
        List.Disjoint (cycs_mod.getD i₁ []) (cycs_mod.getD i₂ [])) →
      (∀ e ∈ eds, ∃ C' ∈ cycs_mod, e ∈ C') →
      ∃ (σ : Equiv.Perm (Fin cycs.length)) (hlen : cycs.length = cycs_mod.length),
        ∀ i : Fin cycs.length,
          ∃ A B : List (ℕ × ℕ),
            cycs[(σ i).val]'(σ i).isLt = A ++ B ∧
            cycs_mod[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen) = B ++ A) :=
by
  dsimp only
  set eds := activeMeshEdges R X t
  set nxt := nextActiveEdge R X t
  set cycs := rawSliceEdgeCycles R X t
  set pairs := activeTransitionPairs R X t

  have cdec_true : ∀ {P : Prop}, P → @decide P (Classical.propDecidable _) = true :=
    fun h => @decide_eq_true _ (Classical.propDecidable _) h
  have cdec_false : ∀ {P : Prop}, ¬ P → @decide P (Classical.propDecidable _) = false :=
    fun h => @decide_eq_false _ (Classical.propDecidable _) h
  have cdec_iff : ∀ {P : Prop}, @decide P (Classical.propDecidable _) = true ↔ P := by
    intro P
    constructor
    · intro h
      by_contra hnot
      have hf := cdec_false hnot
      rw [h] at hf
      cases hf
    · exact cdec_true

  have hVertSplit : ∀ u < hexPolarNumVerts R, (X u).2 < t ∨ t < (X u).2 := by
    intro u hu
    by_cases hint : u < hexPolarNumIntVerts R
    · exact lt_or_gt_of_ne (hReg u hint).symm
    · left
      have h0 : (X u).2 = 0 := hBdy u (Nat.le_of_not_lt hint) hu
      linarith

  have hHiInt : ∀ u < hexPolarNumVerts R, t < (X u).2 → u < hexPolarNumIntVerts R := by
    intro u hu hgt
    by_contra hnot
    have h0 : (X u).2 = 0 := hBdy u (Nat.le_of_not_lt hnot) hu
    linarith

  have hDirVerts : ∀ e ∈ hexPolarDirEdges R,
      e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R := by
    intro e he
    unfold hexPolarDirEdges at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨T, hT, heT⟩
    rcases hTriV T hT with ⟨h1, h2, h3, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at heT
    rcases heT with rfl | rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h3⟩
    · exact ⟨h3, h1⟩

  let f_ed : ℕ × ℕ × ℕ → List (ℕ × ℕ) :=
    fun T => [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]
  let pIn : ℕ × ℕ → Bool :=
    fun e => @decide ((X e.1).2 > t ∧ t > (X e.2).2) (Classical.propDecidable _)
  let pOut : ℕ × ℕ → Bool :=
    fun e => @decide ((X e.1).2 < t ∧ t < (X e.2).2) (Classical.propDecidable _)
  let triPair : ℕ × ℕ × ℕ → Option ((ℕ × ℕ) × (ℕ × ℕ)) :=
    fun T =>
      let edsT : List (ℕ × ℕ) := [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]
      let eIn := edsT.find? (fun e =>
        @decide ((X e.1).2 > t ∧ t > (X e.2).2) (Classical.propDecidable _))
      let eOut := edsT.find? (fun e =>
        @decide ((X e.1).2 < t ∧ t < (X e.2).2) (Classical.propDecidable _))
      match eIn, eOut with
      | some (x, y), some (z, w) => some ((x, y), (w, z))
      | _, _ => none

  have h_in_tt : ∀ {u v : ℕ}, t < (X u).2 → (X v).2 < t → pIn (u, v) = true :=
    fun hu hv => cdec_true ⟨hu, hv⟩
  have h_in_f1 : ∀ {u v : ℕ}, (X u).2 < t → pIn (u, v) = false :=
    fun hu => cdec_false (fun h => by linarith [h.1])
  have h_in_f2 : ∀ {u v : ℕ}, t < (X v).2 → pIn (u, v) = false :=
    fun hv => cdec_false (fun h => by linarith [h.2])
  have h_out_tt : ∀ {u v : ℕ}, (X u).2 < t → t < (X v).2 → pOut (u, v) = true :=
    fun hu hv => cdec_true ⟨hu, hv⟩
  have h_out_f1 : ∀ {u v : ℕ}, t < (X u).2 → pOut (u, v) = false :=
    fun hu => cdec_false (fun h => by linarith [h.1])
  have h_out_f2 : ∀ {u v : ℕ}, (X v).2 < t → pOut (u, v) = false :=
    fun hv => cdec_false (fun h => by linarith [h.2])

  have hTriPairEq : ∀ T : ℕ × ℕ × ℕ,
      triPair T = match (f_ed T).find? pIn, (f_ed T).find? pOut with
        | some (x, y), some (z, w) => some ((x, y), (w, z))
        | _, _ => none := fun _ => rfl

  have hTriFilter : ∀ ts : List (ℕ × ℕ × ℕ),
      (∀ T ∈ ts, T ∈ hexPolarTriangles R) →
      (ts.filterMap triPair).map Prod.fst = (ts.flatMap f_ed).filter pIn ∧
      (ts.filterMap triPair).map Prod.snd = ((ts.flatMap f_ed).filter pOut).map Prod.swap := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons T rest ih =>
        have hT : T ∈ hexPolarTriangles R := hts T List.mem_cons_self
        have hrest : ∀ T' ∈ rest, T' ∈ hexPolarTriangles R :=
          fun T' hmem => hts T' (List.mem_cons_of_mem _ hmem)
        obtain ⟨ih1, ih2⟩ := ih hrest
        rcases hTriV T hT with ⟨haV, hbV, hcV, _⟩
        rcases T with ⟨a, b, c⟩
        dsimp only at haV hbV hcV
        have h_one :
            (([ (a, b, c) ].filterMap triPair).map Prod.fst = (f_ed (a, b, c)).filter pIn) ∧
            (([ (a, b, c) ].filterMap triPair).map Prod.snd =
              ((f_ed (a, b, c)).filter pOut).map Prod.swap) := by
          rcases hVertSplit a haV with ha | ha <;>
          rcases hVertSplit b hbV with hb | hb <;>
          rcases hVertSplit c hcV with hc | hc <;>
          · constructor <;>
            simp only [List.filterMap_cons, List.filterMap_nil, hTriPairEq, f_ed,
              h_in_tt, h_in_f1, h_in_f2, h_out_tt, h_out_f1, h_out_f2, ha, hb, hc,
              List.find?, List.filter, List.map, Prod.swap]
        have hcons_eq : ((a, b, c) :: rest) = [(a, b, c)] ++ rest := rfl
        rw [hcons_eq, List.filterMap_append, List.map_append, List.map_append,
            List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.filter_append, List.filter_append, List.map_append,
            h_one.1, h_one.2, ih1, ih2]
        exact ⟨rfl, rfl⟩

  obtain ⟨hPairsFst, hPairsSnd⟩ := hTriFilter (hexPolarTriangles R) (fun _ h => h)
  change pairs.map Prod.fst = (hexPolarDirEdges R).filter pIn at hPairsFst
  change pairs.map Prod.snd = ((hexPolarDirEdges R).filter pOut).map Prod.swap at hPairsSnd

  have hFstNd : (pairs.map Prod.fst).Nodup := by
    rw [hPairsFst]
    exact hDirNd.filter pIn

  have hSndNd : (pairs.map Prod.snd).Nodup := by
    rw [hPairsSnd]
    exact (hDirNd.filter pOut).map Prod.swap_injective

  have hMemFst : ∀ e : ℕ × ℕ,
      e ∈ pairs.map Prod.fst ↔ e ∈ hexPolarDirEdges R ∧ (X e.1).2 > t ∧ t > (X e.2).2 := by
    intro e
    rw [hPairsFst, List.mem_filter]
    exact and_congr_right (fun _ => cdec_iff)

  have hRevActive : ∀ e : ℕ × ℕ,
      (X e.1).2 > t ∧ t > (X e.2).2 →
      (e ∈ hexPolarDirEdges R ↔ (e.2, e.1) ∈ hexPolarDirEdges R) := by
    intro ⟨u, v⟩ ⟨hu_gt, _⟩
    dsimp only at hu_gt ⊢
    constructor
    · intro huv
      have huV : u < hexPolarNumVerts R := (hDirVerts (u, v) huv).1
      have huInt : u < hexPolarNumIntVerts R := hHiInt u huV hu_gt
      rcases hDirRev (u, v) huv with ⟨hge, _⟩ | hrev
      · omega
      · exact hrev
    · intro hvu
      have huV : u < hexPolarNumVerts R := (hDirVerts (v, u) hvu).2
      have huInt : u < hexPolarNumIntVerts R := hHiInt u huV hu_gt
      rcases hDirRev (v, u) hvu with ⟨_, hge⟩ | hrev
      · omega
      · exact hrev

  have hMemSnd : ∀ e : ℕ × ℕ, e ∈ pairs.map Prod.snd ↔ e ∈ pairs.map Prod.fst := by
    intro ⟨u, v⟩
    rw [hPairsSnd, List.mem_map]
    simp only [List.mem_filter]
    constructor
    · rintro ⟨⟨z, w⟩, ⟨hzw_dir, hzw_out⟩, hswap⟩
      dsimp only [Prod.swap] at hswap
      injection hswap with hw hz
      rw [hw, hz] at hzw_dir hzw_out
      have hout : (X v).2 < t ∧ t < (X u).2 := cdec_iff.mp hzw_out
      have huv_in : (X u).2 > t ∧ t > (X v).2 := ⟨hout.2, hout.1⟩
      have huv_dir : (u, v) ∈ hexPolarDirEdges R := (hRevActive (u, v) huv_in).mpr hzw_dir
      exact (hMemFst (u, v)).mpr ⟨huv_dir, huv_in⟩
    · intro hmem
      obtain ⟨huv_dir, huv_in⟩ := (hMemFst (u, v)).mp hmem
      have hvu_dir : (v, u) ∈ hexPolarDirEdges R := (hRevActive (u, v) huv_in).mp huv_dir
      have hvu_out : pOut (v, u) = true := cdec_true ⟨huv_in.2, huv_in.1⟩
      exact ⟨(v, u), ⟨hvu_dir, hvu_out⟩, rfl⟩

  have hDedupId : ∀ L : List (ℕ × ℕ), L.Nodup → dedupNatPairs L = L := by
    intro L hnd
    induction L with
    | nil => rfl
    | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        rcases hnd with ⟨hx_not, hxs_nd⟩
        unfold dedupNatPairs
        rw [ih hxs_nd]
        dsimp only
        have hc : xs.contains x = false := by
          cases hmem : xs.contains x
          · rfl
          · exfalso
            exact hx_not (List.contains_iff_mem.mp hmem)
        rw [hc]
        rfl

  have hEdsPerm : eds.Perm (pairs.map Prod.fst) := by
    dsimp only [eds, activeMeshEdges]
    change ((dedupNatPairs (pairs.map Prod.fst)).mergeSort lexNatPairLe).Perm (pairs.map Prod.fst)
    rw [hDedupId (pairs.map Prod.fst) hFstNd]
    exact List.mergeSort_perm _ _

  have hEdsNd : eds.Nodup := hEdsPerm.nodup_iff.mpr hFstNd

  have hEdsMem : ∀ e : ℕ × ℕ,
      e ∈ eds ↔ e ∈ hexPolarDirEdges R ∧ (X e.1).2 > t ∧ t > (X e.2).2 :=
    fun e => hEdsPerm.mem_iff.trans (hMemFst e)

  have hPairSubStep : ∀ p ∈ pairs, SublevelStep R X t p.1.2 p.2.2 := by
    intro p hp
    dsimp only [pairs, activeTransitionPairs] at hp
    rw [List.mem_filterMap] at hp
    rcases hp with ⟨T, hT, htp⟩
    rcases hTriV T hT with ⟨hT1, hT2, hT3, _⟩
    cases heIn : [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)].find?
      (fun e => @decide ((X e.1).2 > t ∧ t > (X e.2).2) (Classical.propDecidable _)) with
    | none => rw [heIn] at htp; cases htp
    | some xy =>
        rcases xy with ⟨x, y⟩
        cases heOut : [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)].find?
          (fun e => @decide ((X e.1).2 < t ∧ t < (X e.2).2) (Classical.propDecidable _)) with
        | none => rw [heIn, heOut] at htp; cases htp
        | some zw =>
            rcases zw with ⟨z, w⟩
            rw [heIn, heOut] at htp
            injection htp with hp_eq
            subst hp_eq
            have hxy_mem := List.mem_of_find?_eq_some heIn
            have hxy_raw := List.find?_some heIn
            dsimp only at hxy_raw
            have hxy_ok : (X x).2 > t ∧ t > (X y).2 := cdec_iff.mp hxy_raw
            have hzw_mem := List.mem_of_find?_eq_some heOut
            have hzw_raw := List.find?_some heOut
            dsimp only at hzw_raw
            have hzw_ok : (X z).2 < t ∧ t < (X w).2 := cdec_iff.mp hzw_raw
            have hy_tri : y < hexPolarNumVerts R ∧ (y = T.1 ∨ y = T.2.1 ∨ y = T.2.2) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy_mem
              rcases hxy_mem with h1 | h2 | h3
              · injection h1 with _ hy; subst hy; exact ⟨hT2, Or.inr (Or.inl rfl)⟩
              · injection h2 with _ hy; subst hy; exact ⟨hT3, Or.inr (Or.inr rfl)⟩
              · injection h3 with _ hy; subst hy; exact ⟨hT1, Or.inl rfl⟩
            have hz_tri : z < hexPolarNumVerts R ∧ (z = T.1 ∨ z = T.2.1 ∨ z = T.2.2) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hzw_mem
              rcases hzw_mem with h1 | h2 | h3
              · injection h1 with hz _; subst hz; exact ⟨hT1, Or.inl rfl⟩
              · injection h2 with hz _; subst hz; exact ⟨hT2, Or.inr (Or.inl rfl)⟩
              · injection h3 with hz _; subst hz; exact ⟨hT3, Or.inr (Or.inr rfl)⟩
            exact ⟨hy_tri.1, hz_tri.1, hxy_ok.2, hzw_ok.1, T, hT, hy_tri.2, hz_tri.2⟩

  have hSubSymm : ∀ {a b : ℕ}, SublevelStep R X t a b → SublevelStep R X t b a := by
    rintro a b ⟨ha, hb, hXa, hXb, T, hT, haT, hbT⟩
    exact ⟨hb, ha, hXb, hXa, T, hT, hbT, haT⟩

  have hRTGSymm : ∀ {a b : ℕ},
      Relation.ReflTransGen (SublevelStep R X t) a b →
      Relation.ReflTransGen (SublevelStep R X t) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hSubSymm hbc)).trans ih

  have hCompStep : ∀ {u₁ u₂ : ℕ},
      SublevelStep R X t u₁ u₂ → sublevelCompIdx R X t u₁ = sublevelCompIdx R X t u₂ := by
    intro u₁ u₂ hstep
    have h12 : Relation.ReflTransGen (SublevelStep R X t) u₁ u₂ :=
      Relation.ReflTransGen.single hstep
    have h21 : Relation.ReflTransGen (SublevelStep R X t) u₂ u₁ := hRTGSymm h12
    have hDecEq : ∀ z : ℕ,
        @decide (Relation.ReflTransGen (SublevelStep R X t) u₁ z) (Classical.propDecidable _) =
          @decide (Relation.ReflTransGen (SublevelStep R X t) u₂ z) (Classical.propDecidable _) := by
      intro z
      by_cases h1 : Relation.ReflTransGen (SublevelStep R X t) u₁ z
      · rw [cdec_true h1, cdec_true (h21.trans h1)]
      · rw [cdec_false h1, cdec_false (fun h2 => h1 (h12.trans h2))]
    unfold sublevelCompIdx
    simp only [hDecEq]

  have hNxtStep : ∀ e ∈ eds,
      nxt e ∈ eds ∧
      (e, nxt e) ∈ pairs ∧
      sublevelCompIdx R X t e.2 = sublevelCompIdx R X t (nxt e).2 := by
    intro e he
    have he_fst : e ∈ pairs.map Prod.fst := hEdsPerm.mem_iff.mp he
    obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := List.mem_map.mp he_fst
    cases hfind : pairs.find? (fun p => p.1 == e) with
    | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hfind p₀ hp₀_mem
        simp [hp₀_eq] at hnone
    | some q =>
        have hq_mem : q ∈ pairs := List.mem_of_find?_eq_some hfind
        have hq_fst : q.1 = e := by
          have hs := List.find?_some hfind
          simpa using hs
        have hnxt_eq : nxt e = q.2 := by
          dsimp only [nxt, nextActiveEdge]
          change (((pairs.find? (fun p => p.1 == e)).map Prod.snd).getD e) = q.2
          rw [hfind]
          rfl
        have hp_mem : (e, nxt e) ∈ pairs := by
          rw [hnxt_eq, ← hq_fst]
          exact hq_mem
        have hnxt_snd : nxt e ∈ pairs.map Prod.snd := by
          rw [hnxt_eq]
          exact List.mem_map_of_mem hq_mem
        have hnxt_eds : nxt e ∈ eds :=
          hEdsPerm.mem_iff.mpr ((hMemSnd (nxt e)).mp hnxt_snd)
        exact ⟨hnxt_eds, hp_mem, hCompStep (hPairSubStep (e, nxt e) hp_mem)⟩

  have hMapInj : ∀ {α β : Type} {f : α → β} {L : List α},
      (L.map f).Nodup → ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b := by
    intro α β f L hnd
    induction L with
    | nil => intro a ha; cases ha
    | cons x xs ih =>
        rw [List.map_cons, List.nodup_cons] at hnd
        rcases hnd with ⟨hfx_not, hxs_nd⟩
        intro a ha b hb hfab
        simp only [List.mem_cons] at ha hb
        rcases ha with rfl | ha_xs <;> rcases hb with rfl | hb_xs
        · rfl
        · exfalso; rw [hfab] at hfx_not; exact hfx_not (List.mem_map_of_mem hb_xs)
        · exfalso; rw [← hfab] at hfx_not; exact hfx_not (List.mem_map_of_mem ha_xs)
        · exact ih hxs_nd a ha_xs b hb_xs hfab

  have hNxtInj : ∀ e₁ ∈ eds, ∀ e₂ ∈ eds, nxt e₁ = nxt e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    have hp₁ : (e₁, nxt e₁) ∈ pairs := (hNxtStep e₁ he₁).2.1
    have hp₂ : (e₂, nxt e₂) ∈ pairs := (hNxtStep e₂ he₂).2.1
    have hq_eq : (e₁, nxt e₁) = (e₂, nxt e₂) :=
      hMapInj hSndNd (e₁, nxt e₁) hp₁ (e₂, nxt e₂) hp₂ heq
    injection hq_eq with he12 _

  let fSurf : ℕ × ℕ → ℕ := fun e => sublevelCompIdx R X t e.2
  have hfInv : ∀ e ∈ eds, fSurf e = fSurf (nxt e) := fun e he => (hNxtStep e he).2.2
  have hNxtMaps : ∀ e ∈ eds, nxt e ∈ eds := fun e he => (hNxtStep e he).1
  have hNxtSucc : ∀ (m : ℕ) (x : ℕ × ℕ), nxt ((nxt^[m]) x) = (nxt^[m + 1]) x :=
    fun m x => (Function.iterate_succ_apply' nxt m x).symm

  have hIterMem : ∀ (m : ℕ), ∀ e ∈ eds, (nxt^[m]) e ∈ eds := by
    intro m
    induction m with
    | zero => intro e he; exact he
    | succ m ih =>
        intro e he
        rw [Function.iterate_succ_apply']
        exact hNxtMaps _ (ih e he)

  have hIterF : ∀ (m : ℕ), ∀ e ∈ eds, fSurf ((nxt^[m]) e) = fSurf e := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
        intro e he
        rw [Function.iterate_succ_apply', ← hfInv _ (hIterMem m e he), ih e he]

  have hIterInj : ∀ (m : ℕ), ∀ x ∈ eds, ∀ y ∈ eds,
      (nxt^[m]) x = (nxt^[m]) y → x = y := by
    intro m
    induction m with
    | zero => intro x _ y _ h; exact h
    | succ m ih =>
        intro x hx y hy h
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
        exact hNxtInj x hx y hy (ih (nxt x) (hNxtMaps x hx) (nxt y) (hNxtMaps y hy) h)

  let M := eds.length

  have hTraceProps : ∀ e ∈ eds,
      let cyc := traceEdgeCycle nxt e M e
      1 ≤ cyc.length ∧
      cyc.Nodup ∧
      cyc.getD 0 (0, 0) = e ∧
      e ∈ cyc ∧
      (∀ y ∈ cyc, y ∈ eds ∧ fSurf y = fSurf (cyc.getD 0 (0, 0))) ∧
      (∀ idx < cyc.length, cyc.getD ((idx + 1) % cyc.length) (0, 0) = nxt (cyc.getD idx (0, 0))) ∧
      (∀ rem : List (ℕ × ℕ),
        (∀ z ∈ rem, z ∈ eds) →
        e ∈ rem →
        (∀ z ∈ rem, nxt z ∈ rem) →
        (∀ y ∈ cyc, y ∈ rem) ∧ (∀ z ∈ rem, z ∈ cyc ↔ nxt z ∈ cyc)) := by
    intro e he
    have hMapsFinset : ∀ k ∈ Finset.range (M + 1), (nxt^[k]) e ∈ eds.toFinset := by
      intro k _
      exact List.mem_toFinset.mpr (hIterMem k e he)
    have hCardLt : eds.toFinset.card < (Finset.range (M + 1)).card := by
      rw [List.toFinset_card_of_nodup hEdsNd, Finset.card_range]
      omega
    obtain ⟨a, ha_mem, b, hb_mem, hab_ne, hab_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hCardLt hMapsFinset
    rw [Finset.mem_range] at ha_mem hb_mem
    have hExPerBounded : ∃ d : ℕ, 1 ≤ d ∧ d ≤ M ∧ (nxt^[d]) e = e := by
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · refine ⟨b - a, by omega, by omega, ?_⟩
        have hb_split : b = a + (b - a) := by omega
        rw [hb_split, Function.iterate_add_apply] at hab_eq
        exact hIterInj a ((nxt^[b - a]) e) (hIterMem (b - a) e he) e he hab_eq.symm
      · refine ⟨a - b, by omega, by omega, ?_⟩
        have ha_split : a = b + (a - b) := by omega
        rw [ha_split, Function.iterate_add_apply] at hab_eq
        exact hIterInj b ((nxt^[a - b]) e) (hIterMem (a - b) e he) e he hab_eq
    rcases hExPerBounded with ⟨d₀, hd₀_ge1, hd₀_leM, hd₀_per⟩
    let P_per : ℕ → Prop := fun m => 1 ≤ m ∧ (nxt^[m]) e = e
    have hExPer : ∃ m : ℕ, P_per m := ⟨d₀, hd₀_ge1, hd₀_per⟩
    let p : ℕ := @Nat.find P_per (Classical.decPred P_per) hExPer
    obtain ⟨hp_ge1, hp_per⟩ : 1 ≤ p ∧ (nxt^[p]) e = e :=
      @Nat.find_spec P_per (Classical.decPred P_per) hExPer
    have hp_le_d₀ : p ≤ d₀ :=
      @Nat.find_min' P_per (Classical.decPred P_per) hExPer d₀ ⟨hd₀_ge1, hd₀_per⟩
    have hp_leM : p ≤ M := le_trans hp_le_d₀ hd₀_leM
    have hp_min : ∀ m : ℕ, 1 ≤ m → m < p → (nxt^[m]) e ≠ e := by
      intro m hm1 hmlt hper
      exact @Nat.find_min P_per (Classical.decPred P_per) hExPer m hmlt ⟨hm1, hper⟩

    have hTraceBack : ∀ d : ℕ, d < p → ∀ fuel : ℕ, d + 1 ≤ fuel →
        traceEdgeCycle nxt e fuel ((nxt^[p - 1 - d]) e) =
          (List.range (d + 1)).map (fun m => (nxt^[p - 1 - d + m]) e) := by
      intro d
      induction d with
      | zero =>
          intro _ fuel hfuel
          cases fuel with
          | zero => omega
          | succ fuel' =>
              have hstep_end : ((nxt ((nxt^[p - 1 - 0]) e)) == e) = true := by
                apply beq_iff_eq.mpr
                have hp_pred : (p - 1 - 0) + 1 = p := by omega
                rw [hNxtSucc, hp_pred, hp_per]
              unfold traceEdgeCycle
              dsimp only
              rw [hstep_end]
              simp
      | succ d ih =>
          intro hd1 fuel hfuel
          cases fuel with
          | zero => omega
          | succ fuel' =>
              set r := p - 1 - (d + 1)
              have hr_succ : r + 1 = p - 1 - d := by omega
              have hcur'_eq : nxt ((nxt^[r]) e) = (nxt^[p - 1 - d]) e := by
                rw [hNxtSucc, hr_succ]
              have hcur'_ne : (nxt^[p - 1 - d]) e ≠ e :=
                hp_min (p - 1 - d) (by omega) (by omega)
              have hbeq_false : ((nxt ((nxt^[r]) e)) == e) = false := by
                rw [hcur'_eq]
                exact beq_eq_false_iff_ne.mpr hcur'_ne
              unfold traceEdgeCycle
              dsimp only
              rw [hbeq_false]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hcur'_eq, ih (by omega) fuel' (by omega)]
              conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
              congr 1
              apply List.map_congr_left
              intro m _
              dsimp only [Function.comp]
              have hidx : p - 1 - d + m = r + (m + 1) := by omega
              rw [hidx]

    have hCycEq : traceEdgeCycle nxt e M e = (List.range p).map (fun m => (nxt^[m]) e) := by
      have h := hTraceBack (p - 1) (by omega) M (by omega)
      have h0 : p - 1 - (p - 1) = 0 := by omega
      have h1 : p - 1 + 1 = p := by omega
      rw [h0, h1] at h
      simpa using h

    set cyc := traceEdgeCycle nxt e M e
    have hLen : cyc.length = p := by simp [cyc, hCycEq]
    have hGetD : ∀ idx < p, cyc.getD idx (0, 0) = (nxt^[idx]) e := by
      intro idx hidx
      have hidx_c : idx < cyc.length := by omega
      rw [List.getD_eq_getElem cyc (0, 0) hidx_c]
      simp [cyc, hCycEq]
    have hGetD0 : cyc.getD 0 (0, 0) = e := by
      rw [hGetD 0 (by omega)]
      rfl
    have he_mem_cyc : e ∈ cyc := by
      rw [hCycEq, List.mem_map]
      exact ⟨0, List.mem_range.mpr (by omega), rfl⟩
    have hCycNd : cyc.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      dsimp only at hij
      have hi_p : i < p := by omega
      have hj_p : j < p := by omega
      have hgi : cyc[i]'hi = (nxt^[i]) e := by simp [cyc, hCycEq]
      have hgj : cyc[j]'hj = (nxt^[j]) e := by simp [cyc, hCycEq]
      rw [hgi, hgj] at hij
      by_contra hne
      have hval_ne : i ≠ j := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hj_split : j = i + (j - i) := by omega
        rw [hj_split, Function.iterate_add_apply] at hij
        have hper := hIterInj i ((nxt^[j - i]) e) (hIterMem (j - i) e he) e he hij.symm
        exact hp_min (j - i) (by omega) (by omega) hper
      · have hi_split : i = j + (i - j) := by omega
        rw [hi_split, Function.iterate_add_apply] at hij
        have hper := hIterInj j ((nxt^[i - j]) e) (hIterMem (i - j) e he) e he hij
        exact hp_min (i - j) (by omega) (by omega) hper

    refine ⟨by omega, hCycNd, hGetD0, he_mem_cyc, ?_, ?_, ?_⟩
    · intro y hy
      rw [hCycEq, List.mem_map] at hy
      rcases hy with ⟨m, _, rfl⟩
      exact ⟨hIterMem m e he, by rw [hGetD0, hIterF m e he]⟩
    · intro idx hidx
      rw [hLen] at hidx ⊢
      have hmod_lt : (idx + 1) % p < p := Nat.mod_lt _ (by omega)
      rw [hGetD ((idx + 1) % p) hmod_lt, hGetD idx hidx]
      by_cases hlt_p : idx + 1 < p
      · rw [Nat.mod_eq_of_lt hlt_p, Function.iterate_succ_apply']
      · have heq_p : idx + 1 = p := by omega
        rw [heq_p, Nat.mod_self]
        change e = nxt ((nxt^[idx]) e)
        rw [hNxtSucc, heq_p, hp_per]
    · intro rem hSub he_rem hRemMaps
      have hIterRem : ∀ m : ℕ, (nxt^[m]) e ∈ rem := by
        intro m
        induction m with
        | zero => exact he_rem
        | succ m ih => rw [Function.iterate_succ_apply']; exact hRemMaps _ ih
      refine ⟨?_, ?_⟩
      · intro y hy
        rw [hCycEq, List.mem_map] at hy
        rcases hy with ⟨m, _, rfl⟩
        exact hIterRem m
      · intro z hz_rem
        constructor
        · intro hz_cyc
          rw [hCycEq, List.mem_map] at hz_cyc ⊢
          rcases hz_cyc with ⟨m, hm_r, rfl⟩
          rw [List.mem_range] at hm_r
          by_cases hm1 : m + 1 < p
          · exact ⟨m + 1, List.mem_range.mpr hm1, Function.iterate_succ_apply' nxt m e⟩
          · have hmp : m + 1 = p := by omega
            refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
            change e = nxt ((nxt^[m]) e)
            rw [hNxtSucc, hmp, hp_per]
        · intro hnz_cyc
          rw [hCycEq, List.mem_map] at hnz_cyc ⊢
          rcases hnz_cyc with ⟨m, hm_r, hnz_eq⟩
          rw [List.mem_range] at hm_r
          by_cases hm0 : m = 0
          · subst hm0
            change e = nxt z at hnz_eq
            have hpred_nxt : nxt ((nxt^[p - 1]) e) = e := by
              have hp1 : p - 1 + 1 = p := by omega
              rw [hNxtSucc, hp1, hp_per]
            have hz_eq : (nxt^[p - 1]) e = z :=
              hNxtInj ((nxt^[p - 1]) e) (hIterMem (p - 1) e he) z (hSub z hz_rem)
                (hpred_nxt.trans hnz_eq)
            exact ⟨p - 1, List.mem_range.mpr (by omega), hz_eq⟩
          · have hm_succ : (m - 1) + 1 = m := by omega
            have hpred_nxt : nxt ((nxt^[m - 1]) e) = (nxt^[m]) e := by
              rw [hNxtSucc, hm_succ]
            have hz_eq : (nxt^[m - 1]) e = z :=
              hNxtInj ((nxt^[m - 1]) e) (hIterMem (m - 1) e he) z (hSub z hz_rem)
                (hpred_nxt.trans hnz_eq)
            exact ⟨m - 1, List.mem_range.mpr (by omega), hz_eq⟩

  have hCollectAux : ∀ (fuel : ℕ) (rem : List (ℕ × ℕ)),
      (∀ z ∈ rem, z ∈ eds) →
      rem.Nodup →
      rem.length ≤ fuel →
      (∀ z ∈ rem, nxt z ∈ rem) →
      let L := collectEdgeCyclesAux nxt M fuel rem
      (∀ C ∈ L,
        (∀ y ∈ C, y ∈ rem) ∧
        1 ≤ C.length ∧ C.Nodup ∧ (∀ y ∈ C, y ∈ eds) ∧
        (∀ idx < C.length, C.getD ((idx + 1) % C.length) (0, 0) = nxt (C.getD idx (0, 0))) ∧
        (∀ y ∈ C, fSurf y = fSurf (C.getD 0 (0, 0)))) ∧
      List.Pairwise List.Disjoint L ∧
      (∀ x ∈ rem, ∃ C ∈ L, x ∈ C) := by
    intro fuel
    induction fuel with
    | zero =>
        intro rem _ _ hlen _
        have hnil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        simp [collectEdgeCyclesAux]
    | succ fuel ih =>
        intro rem hSub hRemNd hLenLe hRemMaps
        cases rem with
        | nil => simp [collectEdgeCyclesAux]
        | cons e rest =>
            have he_eds : e ∈ eds := hSub e List.mem_cons_self
            obtain ⟨hC_len, hC_nd, _, he_in_C, hC_eds_f, hC_step, hC_rem_fn⟩ := hTraceProps e he_eds
            obtain ⟨hC_in_rem, hC_bi⟩ :=
              hC_rem_fn (e :: rest) hSub List.mem_cons_self hRemMaps
            set cyc := traceEdgeCycle nxt e M e
            let pred : (ℕ × ℕ) → Bool := fun x => !cyc.contains x
            set rem' := (e :: rest).filter pred
            have hpred_iff : ∀ x, pred x = true ↔ x ∉ cyc := by
              intro x
              dsimp only [pred]
              rw [Bool.not_eq_true']
              constructor
              · intro hf hx
                rw [List.contains_iff_mem.mpr hx] at hf
                cases hf
              · intro hx
                cases hc : cyc.contains x
                · rfl
                · exfalso; exact hx (List.contains_iff_mem.mp hc)
            have hpred_e : ¬ (pred e = true) := by
              rw [hpred_iff]
              exact fun h => h he_in_C
            have hrem'_eq : rem' = rest.filter pred := List.filter_cons_of_neg hpred_e
            have hrem'_len : rem'.length ≤ fuel := by
              rw [hrem'_eq]
              have hle1 : (rest.filter pred).length ≤ rest.length := List.length_filter_le pred rest
              simp only [List.length_cons] at hLenLe
              omega
            have hrem'_sub_rem : ∀ z ∈ rem', z ∈ e :: rest ∧ z ∉ cyc := by
              intro z hz
              rw [List.mem_filter] at hz
              exact ⟨hz.1, (hpred_iff z).mp hz.2⟩
            have hrem'_sub_eds : ∀ z ∈ rem', z ∈ eds :=
              fun z hz => hSub z (hrem'_sub_rem z hz).1
            have hrem'_nd : rem'.Nodup := hRemNd.filter pred
            have hrem'_maps : ∀ z ∈ rem', nxt z ∈ rem' := by
              intro z hz
              obtain ⟨hz_in, hz_not⟩ := hrem'_sub_rem z hz
              have hnz_in : nxt z ∈ e :: rest := hRemMaps z hz_in
              have hnz_not : nxt z ∉ cyc := fun h => hz_not ((hC_bi z hz_in).mpr h)
              exact List.mem_filter.mpr ⟨hnz_in, (hpred_iff (nxt z)).mpr hnz_not⟩
            obtain ⟨ih_props, ih_pair, ih_cov⟩ :=
              ih rem' hrem'_sub_eds hrem'_nd hrem'_len hrem'_maps
            change (∀ C ∈ cyc :: collectEdgeCyclesAux nxt M fuel rem', _) ∧
              List.Pairwise List.Disjoint (cyc :: collectEdgeCyclesAux nxt M fuel rem') ∧
              (∀ x ∈ e :: rest, ∃ C ∈ cyc :: collectEdgeCyclesAux nxt M fuel rem', x ∈ C)
            refine ⟨?_, ?_, ?_⟩
            · intro C hC
              simp only [List.mem_cons] at hC
              rcases hC with rfl | hC_rest
              · exact ⟨hC_in_rem, hC_len, hC_nd,
                  fun y hy => (hC_eds_f y hy).1,
                  hC_step,
                  fun y hy => (hC_eds_f y hy).2⟩
              · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih_props C hC_rest
                exact ⟨fun y hy => (hrem'_sub_rem y (h1 y hy)).1, h2, h3, h4, h5, h6⟩
            · rw [List.pairwise_cons]
              refine ⟨?_, ih_pair⟩
              intro C' hC'
              rw [List.disjoint_left]
              intro y hy_cyc hy_C'
              have hy_rem' : y ∈ rem' := (ih_props C' hC').1 y hy_C'
              exact (hrem'_sub_rem y hy_rem').2 hy_cyc
            · intro x hx
              by_cases hx_cyc : x ∈ cyc
              · exact ⟨cyc, List.mem_cons_self, hx_cyc⟩
              · have hx_rem' : x ∈ rem' :=
                  List.mem_filter.mpr ⟨hx, (hpred_iff x).mpr hx_cyc⟩
                obtain ⟨C', hC'_mem, hx_C'⟩ := ih_cov x hx_rem'
                exact ⟨C', List.mem_cons_of_mem _ hC'_mem, hx_C'⟩

  obtain ⟨hCycsAll, hCycsPair, hCycsCov⟩ :=
    hCollectAux M eds (fun _ h => h) hEdsNd le_rfl hNxtMaps
  change (∀ C ∈ cycs, _) at hCycsAll
  change List.Pairwise List.Disjoint cycs at hCycsPair
  change (∀ x ∈ eds, ∃ C ∈ cycs, x ∈ C) at hCycsCov

  have hCycsProps : ∀ C ∈ cycs,
      1 ≤ C.length ∧ C.Nodup ∧ (∀ e ∈ C, e ∈ eds) ∧
      (∀ idx < C.length, C.getD ((idx + 1) % C.length) (0, 0) = nxt (C.getD idx (0, 0))) ∧
      (∀ e ∈ C, sublevelCompIdx R X t e.2 = sublevelCompIdx R X t (C.getD 0 (0, 0)).2) :=
    fun C hC => (hCycsAll C hC).2

  have hCycsDisj : ∀ i₁ < cycs.length, ∀ i₂ < cycs.length, i₁ ≠ i₂ →
      List.Disjoint (cycs.getD i₁ []) (cycs.getD i₂ []) := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [List.getD_eq_getElem cycs [] hi₁, List.getD_eq_getElem cycs [] hi₂]
    rw [List.pairwise_iff_getElem] at hCycsPair
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hCycsPair i₁ i₂ hi₁ hi₂ hlt
    · exact (hCycsPair i₂ i₁ hi₂ hi₁ hgt).symm

  have hWalkIter : ∀ (C : List (ℕ × ℕ)),
      1 ≤ C.length →
      (∀ idx < C.length, C.getD ((idx + 1) % C.length) (0, 0) = nxt (C.getD idx (0, 0))) →
      ∀ i₀ < C.length, ∀ r : ℕ,
        C.getD ((i₀ + r) % C.length) (0, 0) = (nxt^[r]) (C.getD i₀ (0, 0)) := by
    intro C hCLen hCStep i₀ hi₀ r
    induction r with
    | zero =>
        rw [Nat.add_zero, Nat.mod_eq_of_lt hi₀]
        rfl
    | succ r ih =>
        have hidx_lt : (i₀ + r) % C.length < C.length := Nat.mod_lt _ (by omega)
        have hmod_step : (i₀ + (r + 1)) % C.length = ((i₀ + r) % C.length + 1) % C.length := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        rw [hmod_step, hCStep _ hidx_lt, ih, hNxtSucc]

  have hWalkSub : ∀ (U V : List (ℕ × ℕ)),
      1 ≤ U.length →
      (∀ idx < U.length, U.getD ((idx + 1) % U.length) (0, 0) = nxt (U.getD idx (0, 0))) →
      1 ≤ V.length →
      (∀ idx < V.length, V.getD ((idx + 1) % V.length) (0, 0) = nxt (V.getD idx (0, 0))) →
      ∀ x, x ∈ U → x ∈ V → ∀ y ∈ U, y ∈ V := by
    intro U V hULen hUStep hVLen hVStep x hxU hxV y hyU
    obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp hxU
    obtain ⟨j₀, hj₀, hV_j₀⟩ := List.mem_iff_getElem.mp hxV
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hyU
    let r := U.length - i₀ + k
    have hi₀_r : (i₀ + r) % U.length = k := by
      have hsum : i₀ + r = k + U.length := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    have hU_k : U[k]'hk = (nxt^[r]) (U[i₀]'hi₀) := by
      rw [← List.getD_eq_getElem U (0, 0) hk, ← List.getD_eq_getElem U (0, 0) hi₀,
          ← hi₀_r]
      exact hWalkIter U hULen hUStep i₀ hi₀ r
    have hj_mod : (j₀ + r) % V.length < V.length := Nat.mod_lt _ (by omega)
    have hV_r : V[(j₀ + r) % V.length]'hj_mod = (nxt^[r]) (U[i₀]'hi₀) := by
      rw [← List.getD_eq_getElem V (0, 0) hj_mod,
          hWalkIter V hVLen hVStep j₀ hj₀ r,
          List.getD_eq_getElem V (0, 0) hj₀, hV_j₀]
    rw [hU_k, ← hV_r]
    exact List.getElem_mem hj_mod

  have hWalkSplit : ∀ (C₁ C₂ : List (ℕ × ℕ)),
      1 ≤ C₁.length → C₁.Nodup →
      (∀ idx < C₁.length, C₁.getD ((idx + 1) % C₁.length) (0, 0) = nxt (C₁.getD idx (0, 0))) →
      1 ≤ C₂.length → C₂.Nodup →
      (∀ idx < C₂.length, C₂.getD ((idx + 1) % C₂.length) (0, 0) = nxt (C₂.getD idx (0, 0))) →
      ∀ x, x ∈ C₁ → x ∈ C₂ →
      ∃ A B : List (ℕ × ℕ), C₁ = A ++ B ∧ C₂ = B ++ A := by
    intro C₁ C₂ hL₁ hNd₁ hStep₁ hL₂ hNd₂ hStep₂ x hx₁ hx₂
    have hSub₁₂ : ∀ y ∈ C₁, y ∈ C₂ := hWalkSub C₁ C₂ hL₁ hStep₁ hL₂ hStep₂ x hx₁ hx₂
    have hSub₂₁ : ∀ y ∈ C₂, y ∈ C₁ := hWalkSub C₂ C₁ hL₂ hStep₂ hL₁ hStep₁ x hx₂ hx₁
    have hLe₁₂ : C₁.length ≤ C₂.length := (hNd₁.subperm hSub₁₂).length_le
    have hLe₂₁ : C₂.length ≤ C₁.length := (hNd₂.subperm hSub₂₁).length_le
    have hLenEq : C₁.length = C₂.length := le_antisymm hLe₁₂ hLe₂₁
    set L := C₁.length
    obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp hx₁
    obtain ⟨j₀, hj₀_C₂, hC₂_j₀⟩ := List.mem_iff_getElem.mp hx₂
    have hj₀ : j₀ < L := Nat.lt_of_lt_of_eq hj₀_C₂ hLenEq.symm
    let d := (i₀ + L - j₀) % L
    have hd_lt : d < L := Nat.mod_lt _ (by omega)
    let A := C₁.take d
    let B := C₁.drop d
    refine ⟨A, B, (List.take_append_drop d C₁).symm, ?_⟩
    apply Eq.symm
    apply List.ext_getElem
    · simp only [A, B, List.length_append, List.length_drop, List.length_take]
      omega
    · intro m hm₁ hm₂
      have hm_L : m < L := Nat.lt_of_lt_of_eq hm₂ hLenEq.symm
      have hB_len : B.length = L - d := List.length_drop
      have hBA_m : (B ++ A)[m]'hm₁ = C₁.getD ((d + m) % L) (0, 0) := by
        by_cases hm_lo : m < B.length
        · rw [List.getElem_append_left hm_lo]
          have hdm_lt : d + m < C₁.length := by omega
          have hdm_mod : (d + m) % L = d + m := Nat.mod_eq_of_lt hdm_lt
          rw [hdm_mod, List.getD_eq_getElem C₁ (0, 0) hdm_lt]
          simp [B]
        · have hm_ge : B.length ≤ m := Nat.le_of_not_lt hm_lo
          rw [List.getElem_append_right hm_ge]
          have hsub_lt : m - (L - d) < C₁.length := by omega
          have hdm_mod : (d + m) % L = m - (L - d) := by
            have hsum : d + m = (m - (L - d)) + L := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
          rw [hdm_mod, List.getD_eq_getElem C₁ (0, 0) hsub_lt]
          simp [A, hB_len]
      rw [hBA_m]
      let r := L - j₀ + m
      have hj₀_r : (j₀ + r) % C₂.length = m := by
        have hsum : j₀ + r = m + L := by omega
        rw [← hLenEq, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hm_L]
      have hi₀_r : (i₀ + r) % L = (d + m) % L := by
        have hsum : i₀ + r = (i₀ + L - j₀) + m := by omega
        dsimp only [d]
        rw [hsum, Nat.mod_add_mod]
      rw [← hi₀_r, hWalkIter C₁ hL₁ hStep₁ i₀ hi₀ r,
          List.getD_eq_getElem C₁ (0, 0) hi₀, ← hC₂_j₀,
          ← List.getD_eq_getElem C₂ (0, 0) hj₀_C₂,
          ← hWalkIter C₂ hL₂ hStep₂ j₀ hj₀_C₂ r,
          hj₀_r, List.getD_eq_getElem C₂ (0, 0) hm₂]

  refine ⟨⟨hEdsNd, hEdsMem, hNxtStep, hNxtInj, hCycsProps, hCycsDisj, hCycsCov⟩, ?_⟩
  intro cycs_mod hModCyc hModDisj hModCov

  have hDisjFin₁ : ∀ (k₁ k₂ : Fin cycs.length) (z : ℕ × ℕ),
      z ∈ cycs[k₁.val]'k₁.isLt → z ∈ cycs[k₂.val]'k₂.isLt → k₁ = k₂ := by
    intro k₁ k₂ z hz₁ hz₂
    by_contra hne
    have hv_ne : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
    have hdisj := hCycsDisj k₁.val k₁.isLt k₂.val k₂.isLt hv_ne
    rw [List.getD_eq_getElem cycs [] k₁.isLt, List.getD_eq_getElem cycs [] k₂.isLt] at hdisj
    exact List.disjoint_left.mp hdisj hz₁ hz₂

  have hDisjFin₂ : ∀ (i₁ i₂ : Fin cycs_mod.length) (z : ℕ × ℕ),
      z ∈ cycs_mod[i₁.val]'i₁.isLt → z ∈ cycs_mod[i₂.val]'i₂.isLt → i₁ = i₂ := by
    intro i₁ i₂ z hz₁ hz₂
    by_contra hne
    have hv_ne : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
    have hdisj := hModDisj i₁.val i₁.isLt i₂.val i₂.isLt hv_ne
    rw [List.getD_eq_getElem cycs_mod [] i₁.isLt, List.getD_eq_getElem cycs_mod [] i₂.isLt] at hdisj
    exact List.disjoint_left.mp hdisj hz₁ hz₂

  have hMod0Pos : ∀ i : Fin cycs_mod.length, 0 < (cycs_mod[i.val]'i.isLt).length := by
    intro i
    have h1 := (hModCyc (cycs_mod[i.val]'i.isLt) (List.getElem_mem i.isLt)).1
    omega

  have hHostEx : ∀ i : Fin cycs_mod.length,
      ∃ k : Fin cycs.length,
        (cycs_mod[i.val]'i.isLt)[0]'(hMod0Pos i) ∈ cycs[k.val]'k.isLt := by
    intro i
    let C' := cycs_mod[i.val]'i.isLt
    have hC'_mem : C' ∈ cycs_mod := List.getElem_mem i.isLt
    let x := C'[0]'(hMod0Pos i)
    have hx_eds : x ∈ eds := (hModCyc C' hC'_mem).2.2.1 x (List.getElem_mem (hMod0Pos i))
    obtain ⟨C, hC_mem, hx_C⟩ := hCycsCov x hx_eds
    obtain ⟨kv, hkv, rfl⟩ := List.mem_iff_getElem.mp hC_mem
    exact ⟨⟨kv, hkv⟩, hx_C⟩

  let φ : Fin cycs_mod.length → Fin cycs.length := fun i => Classical.choose (hHostEx i)
  have hφ_mem : ∀ i : Fin cycs_mod.length,
      (cycs_mod[i.val]'i.isLt)[0]'(hMod0Pos i) ∈ cycs[(φ i).val]'(φ i).isLt :=
    fun i => Classical.choose_spec (hHostEx i)

  have hφ_inj : Function.Injective φ := by
    intro i₁ i₂ hφ_eq
    let k := φ i₂
    let C₁ := cycs[k.val]'k.isLt
    let C₂ := cycs_mod[i₂.val]'i₂.isLt
    have hC₁_p := hCycsProps C₁ (List.getElem_mem k.isLt)
    have hC₂_p := hModCyc C₂ (List.getElem_mem i₂.isLt)
    let x₂ := C₂[0]'(hMod0Pos i₂)
    have hx₂_C₂ : x₂ ∈ C₂ := List.getElem_mem (hMod0Pos i₂)
    have hx₂_C₁ : x₂ ∈ C₁ := hφ_mem i₂
    have hSub₁₂ : ∀ y ∈ C₁, y ∈ C₂ :=
      hWalkSub C₁ C₂ hC₁_p.1 hC₁_p.2.2.2.1 hC₂_p.1 hC₂_p.2.2.2 x₂ hx₂_C₁ hx₂_C₂
    let x₁ := (cycs_mod[i₁.val]'i₁.isLt)[0]'(hMod0Pos i₁)
    have hx₁_C₁ : x₁ ∈ C₁ := by
      have hm := hφ_mem i₁
      rw [hφ_eq] at hm
      exact hm
    have hx₁_C₂ : x₁ ∈ C₂ := hSub₁₂ x₁ hx₁_C₁
    exact hDisjFin₂ i₁ i₂ x₁ (List.getElem_mem (hMod0Pos i₁)) hx₁_C₂

  have hφ_surj : Function.Surjective φ := by
    intro k
    let C₁ := cycs[k.val]'k.isLt
    have hC₁_p := hCycsProps C₁ (List.getElem_mem k.isLt)
    have h0_C₁ : 0 < C₁.length := by omega
    let y := C₁[0]'h0_C₁
    have hy_C₁ : y ∈ C₁ := List.getElem_mem h0_C₁
    have hy_eds : y ∈ eds := hC₁_p.2.2.1 y hy_C₁
    obtain ⟨C', hC'_mem, hy_C'⟩ := hModCov y hy_eds
    obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hC'_mem
    let i : Fin cycs_mod.length := ⟨iv, hiv⟩
    let C₂ := cycs_mod[i.val]'i.isLt
    have hC₂_p := hModCyc C₂ (List.getElem_mem i.isLt)
    have hSub₂₁ : ∀ z ∈ C₂, z ∈ C₁ :=
      hWalkSub C₂ C₁ hC₂_p.1 hC₂_p.2.2.2 hC₁_p.1 hC₁_p.2.2.2.1 y hy_C' hy_C₁
    let x_i := C₂[0]'(hMod0Pos i)
    have hxi_C₁ : x_i ∈ C₁ := hSub₂₁ x_i (List.getElem_mem (hMod0Pos i))
    exact ⟨i, hDisjFin₁ (φ i) k x_i (hφ_mem i) hxi_C₁⟩

  let e_bij : Fin cycs_mod.length ≃ Fin cycs.length :=
    Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hlen : cycs.length = cycs_mod.length := by
    have hcard := Fintype.card_congr e_bij
    simpa only [Fintype.card_fin] using hcard.symm

  let σ : Equiv.Perm (Fin cycs.length) := (finCongr hlen).trans e_bij
  refine ⟨σ, hlen, ?_⟩
  intro i
  let i' : Fin cycs_mod.length := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen⟩
  have hσ_eq : σ i = φ i' := rfl
  let C₁ := cycs[(σ i).val]'(σ i).isLt
  let C₂ := cycs_mod[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
  have hC₁_p := hCycsProps C₁ (List.getElem_mem (σ i).isLt)
  have hC₂_p := hModCyc C₂ (List.getElem_mem (Nat.lt_of_lt_of_eq i.isLt hlen))
  let x₀ := (cycs_mod[i'.val]'i'.isLt)[0]'(hMod0Pos i')
  have hx₀_C₁ : x₀ ∈ C₁ := by
    have hm := hφ_mem i'
    dsimp only [C₁]
    simp only [hσ_eq]
    exact hm
  have hx₀_C₂ : x₀ ∈ C₂ := List.getElem_mem (hMod0Pos i')
  exact hWalkSplit C₁ C₂ hC₁_p.1 hC₁_p.2.1 hC₁_p.2.2.2.1
    hC₂_p.1 hC₂_p.2.1 hC₂_p.2.2.2 x₀ hx₀_C₁ hx₀_C₂

