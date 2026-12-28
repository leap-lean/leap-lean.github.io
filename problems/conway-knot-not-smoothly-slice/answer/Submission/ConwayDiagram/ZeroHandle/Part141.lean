import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part140

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2ep_split_bary_lid_carrier_bij : ∀ (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
      (V_S : Finset (Fin M.n)) (u_hat : Fin M.n) (b : Bool),
      (∀ t ∈ M.tets, (zhTetFinset t).card = 4) →
      (∀ t ∈ M.tets, ¬ (zhTetFinset t ⊆ V_S)) →
      u_hat ∈ V_S →
      let lidT := cut2epSphLidTris M c₁ h_ext V_S u_hat b
      Set.InjOn (cut2epSplitBaryIncl M V_S) (surf2Carrier (cut2epSdCard M) lidT) ∧
      cut2epSplitBaryIncl M V_S '' surf2Carrier (cut2epSdCard M) lidT =
        {z : Fin M.n → ℝ | ∃ t ∈ M.tets, u_hat ∈ zhTetFinset t ∧
          (if b then ∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y
           else ∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁) ∧
          z ∈ zhSimplexCarrier M.n (zhTetFinset t) ∧
          (∑ v ∈ V_S, z v) = 1 / 2 ∧
          ∀ v ∈ V_S, z v ≤ z u_hat} :=
by
  classical
  intro M c₁ h_ext V_S u_hat b hCard4 hNo4 hu lidT
  let pPt : Finset (Fin M.n) → Fin M.n → ℝ := cut2epSplitBaryPt M V_S
  let sOf : Fin (cut2epSdCard M) → Finset (Fin M.n) :=
    fun j => ((cut2epSdEquiv M).symm j).1
  let sideCond : Fin M.n × Fin M.n × Fin M.n × Fin M.n → Prop :=
    fun t =>
      if b then ∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y
      else ∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁

  have hCard3 : ∀ {a b c : Fin M.n}, a ≠ b → a ≠ c → b ≠ c →
      ({a, b, c} : Finset (Fin M.n)).card = 3 := by
    intro a b c hab hac hbc
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

  have hSum2 : ∀ {a b : Fin M.n} (g : Fin M.n → ℝ), a ≠ b →
      (∑ v ∈ ({a, b} : Finset (Fin M.n)), g v) = g a + g b := by
    intro a b g hab
    rw [Finset.sum_pair hab]

  have hSum3 : ∀ {m : ℕ} {a b c : Fin m} (g : Fin m → ℝ),
      a ≠ b → a ≠ c → b ≠ c →
      (∑ v ∈ ({a, b, c} : Finset (Fin m)), g v) = g a + g b + g c := by
    intro m a b c g hab hac hbc
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]

  have hSum4 : ∀ {a b c d : Fin M.n} (g : Fin M.n → ℝ),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (∑ v ∈ ({a, b, c, d} : Finset (Fin M.n)), g v) = g a + g b + g c + g d := by
    intro a b c d g hab hac had hbc hbd hcd
    rw [Finset.sum_insert (by simp [hab, hac, had]), hSum3 g hbc hbd hcd]
    ring

  have hInclApply : ∀ (γ : Fin (cut2epSdCard M) → ℝ) (i : Fin M.n),
      cut2epSplitBaryIncl M V_S γ i =
        ∑ j : Fin (cut2epSdCard M), γ j * pPt (sOf j) i := by
    intro γ i
    change Fintype.linearCombination ℝ (fun j => pPt (sOf j)) γ i = _
    rw [Fintype.linearCombination_apply, Finset.sum_apply]
    rfl

  have hMemSd : ∀ {t : Fin M.n × Fin M.n × Fin M.n × Fin M.n} {s : Finset (Fin M.n)},
      t ∈ M.tets → s.Nonempty → s ⊆ zhTetFinset t → s ∈ cut2epSdSimps M := by
    intro t s ht hne hsub
    rw [cut2epSdSimps, Finset.mem_biUnion]
    exact ⟨t, List.mem_toFinset.mpr ht,
      Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_powerset.mpr hsub⟩⟩

  have hLidUnpack : ∀ {f : Finset (Fin (cut2epSdCard M))}, f ∈ lidT →
      ∃ t ∈ M.tets, u_hat ∈ zhTetFinset t ∧ sideCond t ∧
        ∃ w ∈ zhTetFinset t \ V_S, ∃ x ∈ zhTetFinset t \ {u_hat, w},
          ∃ (h1 : ({u_hat, w} : Finset (Fin M.n)) ∈ cut2epSdSimps M)
            (h2 : ({u_hat, w, x} : Finset (Fin M.n)) ∈ cut2epSdSimps M)
            (h3 : zhTetFinset t ∈ cut2epSdSimps M),
            f = {cut2epSdEquiv M ⟨{u_hat, w}, h1⟩,
                 cut2epSdEquiv M ⟨{u_hat, w, x}, h2⟩,
                 cut2epSdEquiv M ⟨zhTetFinset t, h3⟩} := by
    intro f hf
    dsimp only [lidT, cut2epSphLidTris] at hf
    simp only [List.mem_dedup, List.mem_flatMap, List.mem_filter, List.mem_filterMap,
      List.mem_finRange, true_and, decide_eq_true_eq] at hf
    rcases hf with ⟨t, ⟨ht, huT, hSide⟩, w, hw, x, hx, hOpt⟩
    split_ifs at hOpt with h1 h2 h3
    refine ⟨t, ht, huT, hSide, w, hw, x, hx, h1, h2, h3, ?_⟩
    exact (Option.some.inj hOpt).symm

  have hLidPack : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (w x : Fin M.n)
      (ht : t ∈ M.tets) (huT : u_hat ∈ zhTetFinset t) (hSide : sideCond t)
      (hw : w ∈ zhTetFinset t \ V_S) (hx : x ∈ zhTetFinset t \ {u_hat, w})
      (h1 : ({u_hat, w} : Finset (Fin M.n)) ∈ cut2epSdSimps M)
      (h2 : ({u_hat, w, x} : Finset (Fin M.n)) ∈ cut2epSdSimps M)
      (h3 : zhTetFinset t ∈ cut2epSdSimps M),
      ({cut2epSdEquiv M ⟨{u_hat, w}, h1⟩,
        cut2epSdEquiv M ⟨{u_hat, w, x}, h2⟩,
        cut2epSdEquiv M ⟨zhTetFinset t, h3⟩} : Finset (Fin (cut2epSdCard M))) ∈ lidT := by
    intro t w x ht huT hSide hw hx h1 h2 h3
    dsimp only [lidT, cut2epSphLidTris]
    simp only [List.mem_dedup, List.mem_flatMap, List.mem_filter, List.mem_filterMap,
      List.mem_finRange, true_and, decide_eq_true_eq]
    refine ⟨t, ⟨ht, huT, hSide⟩, w, hw, x, hx, ?_⟩
    rw [dif_pos h1, dif_pos h2, dif_pos h3]

  have hExtractY : ∀ {t : Fin M.n × Fin M.n × Fin M.n × Fin M.n} {w x : Fin M.n},
      t ∈ M.tets → u_hat ∈ zhTetFinset t →
      w ∈ zhTetFinset t \ V_S → x ∈ zhTetFinset t \ {u_hat, w} →
      ∃ y : Fin M.n,
        zhTetFinset t \ {u_hat, w, x} = {y} ∧
        zhTetFinset t = {u_hat, w, x, y} ∧
        u_hat ≠ w ∧ u_hat ≠ x ∧ u_hat ≠ y ∧ w ≠ x ∧ w ≠ y ∧ x ≠ y ∧ w ∉ V_S := by
    intro t w x ht huT hw hx
    have hwT : w ∈ zhTetFinset t := (Finset.mem_sdiff.mp hw).1
    have hwV : w ∉ V_S := (Finset.mem_sdiff.mp hw).2
    have hxT : x ∈ zhTetFinset t := (Finset.mem_sdiff.mp hx).1
    have hx_not : x ∉ ({u_hat, w} : Finset (Fin M.n)) := (Finset.mem_sdiff.mp hx).2
    have huw : u_hat ≠ w := fun h => hwV (h ▸ hu)
    have hux : u_hat ≠ x := fun h => hx_not (by simp [h])
    have hwx : w ≠ x := fun h => hx_not (by simp [h])
    have huwx_sub : ({u_hat, w, x} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact huT
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hwT
        · rw [Finset.mem_singleton.mp hq]; exact hxT
    have hsdiff_card : (zhTetFinset t \ {u_hat, w, x}).card = 1 := by
      rw [Finset.card_sdiff_of_subset huwx_sub, hCard4 t ht, hCard3 huw hux hwx]
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hy_mem : y ∈ zhTetFinset t \ {u_hat, w, x} := by
      rw [hy_eq]; exact Finset.mem_singleton_self y
    have hyT : y ∈ zhTetFinset t := (Finset.mem_sdiff.mp hy_mem).1
    have hy_not : y ∉ ({u_hat, w, x} : Finset (Fin M.n)) := (Finset.mem_sdiff.mp hy_mem).2
    have huy : u_hat ≠ y := fun h => hy_not (by simp [h])
    have hwy : w ≠ y := fun h => hy_not (by simp [h])
    have hxy : x ≠ y := fun h => hy_not (by simp [h])
    refine ⟨y, hy_eq, ?_, huw, hux, huy, hwx, hwy, hxy, hwV⟩
    ext q
    constructor
    · intro hq
      by_cases hq3 : q ∈ ({u_hat, w, x} : Finset (Fin M.n))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hq3 ⊢
        tauto
      · have hqy : q ∈ zhTetFinset t \ {u_hat, w, x} := Finset.mem_sdiff.mpr ⟨hq, hq3⟩
        rw [hy_eq, Finset.mem_singleton] at hqy
        simp [hqy]
    · intro hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact huT
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hwT
        · rcases Finset.mem_insert.mp hq with rfl | hq
          · exact hxT
          · rw [Finset.mem_singleton.mp hq]; exact hyT

  have hMixedPt : ∀ (s A B : Finset (Fin M.n)),
      s ∩ V_S = A → s \ V_S = B → A.Nonempty → B.Nonempty →
      ∀ i : Fin M.n,
        pPt s i =
          (1 / 2 : ℝ) * (if i ∈ A then (1 : ℝ) / (A.card : ℝ) else 0) +
          (1 / 2 : ℝ) * (if i ∈ B then (1 : ℝ) / (B.card : ℝ) else 0) := by
    intro s A B hA hB hAne hBne i
    have hcond : (s ∩ V_S).Nonempty ∧ (s \ V_S).Nonempty := ⟨hA ▸ hAne, hB ▸ hBne⟩
    dsimp only [pPt, cut2epSplitBaryPt]
    rw [if_pos hcond, hA, hB]
    simp [simpBarycenter]

  have hPtZeroOut : ∀ (s : Finset (Fin M.n)) (i : Fin M.n), i ∉ s → pPt s i = 0 := by
    intro s i hi
    have hi1 : i ∉ s ∩ V_S := fun h => hi (Finset.mem_inter.mp h).1
    have hi2 : i ∉ s \ V_S := fun h => hi (Finset.mem_sdiff.mp h).1
    dsimp only [pPt, cut2epSplitBaryPt]
    split_ifs
    · simp [simpBarycenter, hi1, hi2]
    · simp [simpBarycenter, hi]

  have hFlagEval : ∀ (w x y : Fin M.n),
      u_hat ≠ w → u_hat ≠ x → u_hat ≠ y → w ≠ x → w ≠ y → x ≠ y → w ∉ V_S →
      ∀ (lam₁ lam₂ lam₃ : ℝ), 0 ≤ lam₁ → 0 ≤ lam₂ → 0 ≤ lam₃ → lam₁ + lam₂ + lam₃ = 1 →
      ∀ (T : Finset (Fin M.n)), T = {u_hat, w, x, y} →
      ∀ (M_T : ℕ), M_T = max (T ∩ V_S).card (T \ V_S).card →
      ∀ (z' : Fin M.n → ℝ),
        (∀ i : Fin M.n, z' i = lam₁ * pPt {u_hat, w} i + lam₂ * pPt {u_hat, w, x} i + lam₃ * pPt T i) →
        (∀ i : Fin M.n, i ∉ T → z' i = 0) ∧
        1 ≤ M_T ∧
        z' y = lam₃ / (2 * (M_T : ℝ)) ∧
        z' x - z' y = lam₂ / 4 ∧
        ((x ∈ V_S → z' u_hat ≤ z' w ∧ z' u_hat - z' x = lam₁ / 2) ∧
         (x ∉ V_S → z' w ≤ z' u_hat ∧ z' w - z' x = lam₁ / 2)) ∧
        z' u_hat + z' w + z' x + z' y = 1 ∧
        (∑ v ∈ T ∩ V_S, z' v) = 1 / 2 := by
    intro w x y huw hux huy hwx hwy hxy hwV lam₁ lam₂ lam₃ hlam₁ hlam₂ hlam₃ hlamsum
      T₀ hT_def M_T₀ hMT_def z' hz'_def
    subst hT_def
    subst hMT_def
    let s₁ : Finset (Fin M.n) := {u_hat, w}
    let s₂ : Finset (Fin M.n) := {u_hat, w, x}
    let T : Finset (Fin M.n) := {u_hat, w, x, y}
    let M_T : ℕ := max (T ∩ V_S).card (T \ V_S).card
    have hz'_out : ∀ i : Fin M.n, i ∉ T → z' i = 0 := by
      intro i hi
      have hi1 : i ∉ s₁ := fun h => hi (by
        rcases Finset.mem_insert.mp h with rfl | h
        · simp [T]
        · rw [Finset.mem_singleton.mp h]; simp [T])
      have hi2 : i ∉ s₂ := fun h => hi (by
        rcases Finset.mem_insert.mp h with rfl | h
        · simp [T]
        · rcases Finset.mem_insert.mp h with rfl | h
          · simp [T]
          · rw [Finset.mem_singleton.mp h]; simp [T])
      rw [hz'_def i]
      simp [s₁, s₂, T, hPtZeroOut s₁ i hi1, hPtZeroOut s₂ i hi2, hPtZeroOut T i hi]
    have hs1_in : s₁ ∩ V_S = {u_hat} := by
      ext q; simp only [s₁, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hqV⟩
        · rfl
        · exact absurd hqV hwV
      · rintro rfl; exact ⟨Or.inl rfl, hu⟩
    have hs1_out : s₁ \ V_S = {w} := by
      ext q; simp only [s₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hqV⟩
        · exact absurd hu hqV
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hwV⟩
    have hp1 : pPt s₁ u_hat = 1 / 2 ∧ pPt s₁ w = 1 / 2 ∧ pPt s₁ x = 0 ∧ pPt s₁ y = 0 := by
      have h := hMixedPt s₁ {u_hat} {w} hs1_in hs1_out (Finset.singleton_nonempty _)
        (Finset.singleton_nonempty _)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h u_hat]; simp [huw]
      · rw [h w]; simp [huw.symm]
      · rw [h x]; simp [hux.symm, hwx.symm]
      · rw [h y]; simp [huy.symm, hwy.symm]
    refine ⟨hz'_out, ?_⟩
    by_cases hxV : x ∈ V_S
    · have hs2_in : s₂ ∩ V_S = {u_hat, x} := by
        ext q; simp only [s₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hqV⟩
          · exact Or.inl rfl
          · exact absurd hqV hwV
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hu⟩
          · exact ⟨Or.inr (Or.inr rfl), hxV⟩
      have hs2_out : s₂ \ V_S = {w} := by
        ext q; simp only [s₂, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hqV⟩
          · exact absurd hu hqV
          · rfl
          · exact absurd hxV hqV
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hwV⟩
      have hp2 : pPt s₂ u_hat = 1 / 4 ∧ pPt s₂ w = 1 / 2 ∧ pPt s₂ x = 1 / 4 ∧ pPt s₂ y = 0 := by
        have h := hMixedPt s₂ {u_hat, x} {w} hs2_in hs2_out ⟨u_hat, by simp⟩ ⟨w, by simp⟩
        have hc2 : ({u_hat, x} : Finset (Fin M.n)).card = 2 := Finset.card_pair hux
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [h u_hat, hc2]; simp [huw]; norm_num
        · rw [h w, hc2]; simp [huw.symm, hwx]
        · rw [h x, hc2]; simp [hwx.symm]; norm_num
        · rw [h y, hc2]; simp [huy.symm, hwy.symm, hxy.symm]
      by_cases hyV : y ∈ V_S
      · have hT_in : T ∩ V_S = {u_hat, x, y} := by
          ext q; simp only [T, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
            · exact Or.inl rfl
            · exact absurd hqV hwV
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inl rfl, hu⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hxV⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hyV⟩
        have hT_out : T \ V_S = {w} := by
          ext q; simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
            · exact absurd hu hqV
            · rfl
            · exact absurd hxV hqV
            · exact absurd hyV hqV
          · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hwV⟩
        have hc3 : ({u_hat, x, y} : Finset (Fin M.n)).card = 3 := hCard3 hux huy hxy
        have hMT : M_T = 3 := by
          dsimp only [M_T]; rw [hT_in, hT_out, hc3, Finset.card_singleton]; decide
        have hpT : pPt T u_hat = 1 / 6 ∧ pPt T w = 1 / 2 ∧ pPt T x = 1 / 6 ∧ pPt T y = 1 / 6 := by
          have h := hMixedPt T {u_hat, x, y} {w} hT_in hT_out ⟨u_hat, by simp⟩ ⟨w, by simp⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [h u_hat, hc3]; simp [huw]; norm_num
          · rw [h w, hc3]; simp [huw.symm, hwx, hwy]
          · rw [h x, hc3]; simp [hwx.symm]; norm_num
          · rw [h y, hc3]; simp [hwy.symm]; norm_num
        have hzu : z' u_hat = lam₁ / 2 + lam₂ / 4 + lam₃ / 6 := by
          rw [hz'_def u_hat, hp1.1, hp2.1, hpT.1]; ring
        have hzw : z' w = lam₁ / 2 + lam₂ / 2 + lam₃ / 2 := by
          rw [hz'_def w, hp1.2.1, hp2.2.1, hpT.2.1]; ring
        have hzx : z' x = lam₂ / 4 + lam₃ / 6 := by
          rw [hz'_def x, hp1.2.2.1, hp2.2.2.1, hpT.2.2.1]; ring
        have hzy : z' y = lam₃ / 6 := by
          rw [hz'_def y, hp1.2.2.2, hp2.2.2.2, hpT.2.2.2]; ring
        refine ⟨by change 1 ≤ M_T; rw [hMT]; decide, ?_, by linarith, ⟨fun _ => ⟨by linarith, by linarith⟩,
            fun hnx => absurd hxV hnx⟩, by linarith, ?_⟩
        · change z' y = lam₃ / (2 * (M_T : ℝ))
          rw [hzy, hMT]; norm_num
        · rw [hT_in, hSum3 z' hux huy hxy]; linarith
      · have hT_in : T ∩ V_S = {u_hat, x} := by
          ext q; simp only [T, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
            · exact Or.inl rfl
            · exact absurd hqV hwV
            · exact Or.inr rfl
            · exact absurd hqV hyV
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hu⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hxV⟩
        have hT_out : T \ V_S = {w, y} := by
          ext q; simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
            · exact absurd hu hqV
            · exact Or.inl rfl
            · exact absurd hxV hqV
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hwV⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hyV⟩
        have hc_in : ({u_hat, x} : Finset (Fin M.n)).card = 2 := Finset.card_pair hux
        have hc_out : ({w, y} : Finset (Fin M.n)).card = 2 := Finset.card_pair hwy
        have hMT : M_T = 2 := by
          dsimp only [M_T]; rw [hT_in, hT_out, hc_in, hc_out]; decide
        have hpT : pPt T u_hat = 1 / 4 ∧ pPt T w = 1 / 4 ∧ pPt T x = 1 / 4 ∧ pPt T y = 1 / 4 := by
          have h := hMixedPt T {u_hat, x} {w, y} hT_in hT_out ⟨u_hat, by simp⟩ ⟨w, by simp⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [h u_hat, hc_in, hc_out]; simp [huw, huy]; norm_num
          · rw [h w, hc_in, hc_out]; simp [huw.symm, hwx]; norm_num
          · rw [h x, hc_in, hc_out]; simp [hwx.symm, hxy]; norm_num
          · rw [h y, hc_in, hc_out]; simp [huy.symm, hxy.symm]; norm_num
        have hzu : z' u_hat = lam₁ / 2 + lam₂ / 4 + lam₃ / 4 := by
          rw [hz'_def u_hat, hp1.1, hp2.1, hpT.1]; ring
        have hzw : z' w = lam₁ / 2 + lam₂ / 2 + lam₃ / 4 := by
          rw [hz'_def w, hp1.2.1, hp2.2.1, hpT.2.1]; ring
        have hzx : z' x = lam₂ / 4 + lam₃ / 4 := by
          rw [hz'_def x, hp1.2.2.1, hp2.2.2.1, hpT.2.2.1]; ring
        have hzy : z' y = lam₃ / 4 := by
          rw [hz'_def y, hp1.2.2.2, hp2.2.2.2, hpT.2.2.2]; ring
        refine ⟨by change 1 ≤ M_T; rw [hMT]; decide, ?_, by linarith, ⟨fun _ => ⟨by linarith, by linarith⟩,
            fun hnx => absurd hxV hnx⟩, by linarith, ?_⟩
        · change z' y = lam₃ / (2 * (M_T : ℝ))
          rw [hzy, hMT]; norm_num
        · rw [hT_in, hSum2 z' hux]; linarith
    · have hs2_in : s₂ ∩ V_S = {u_hat} := by
        ext q; simp only [s₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hqV⟩
          · rfl
          · exact absurd hqV hwV
          · exact absurd hqV hxV
        · rintro rfl; exact ⟨Or.inl rfl, hu⟩
      have hs2_out : s₂ \ V_S = {w, x} := by
        ext q; simp only [s₂, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hqV⟩
          · exact absurd hu hqV
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hwV⟩
          · exact ⟨Or.inr (Or.inr rfl), hxV⟩
      have hp2 : pPt s₂ u_hat = 1 / 2 ∧ pPt s₂ w = 1 / 4 ∧ pPt s₂ x = 1 / 4 ∧ pPt s₂ y = 0 := by
        have h := hMixedPt s₂ {u_hat} {w, x} hs2_in hs2_out ⟨u_hat, by simp⟩ ⟨w, by simp⟩
        have hc2 : ({w, x} : Finset (Fin M.n)).card = 2 := Finset.card_pair hwx
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [h u_hat, hc2]; simp [huw, hux]
        · rw [h w, hc2]; simp [huw.symm]; norm_num
        · rw [h x, hc2]; simp [hux.symm]; norm_num
        · rw [h y, hc2]; simp [huy.symm, hwy.symm, hxy.symm]
      by_cases hyV : y ∈ V_S
      · have hT_in : T ∩ V_S = {u_hat, y} := by
          ext q; simp only [T, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
            · exact Or.inl rfl
            · exact absurd hqV hwV
            · exact absurd hqV hxV
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hu⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hyV⟩
        have hT_out : T \ V_S = {w, x} := by
          ext q; simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
            · exact absurd hu hqV
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hyV hqV
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hwV⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hxV⟩
        have hc_in : ({u_hat, y} : Finset (Fin M.n)).card = 2 := Finset.card_pair huy
        have hc_out : ({w, x} : Finset (Fin M.n)).card = 2 := Finset.card_pair hwx
        have hMT : M_T = 2 := by
          dsimp only [M_T]; rw [hT_in, hT_out, hc_in, hc_out]; decide
        have hpT : pPt T u_hat = 1 / 4 ∧ pPt T w = 1 / 4 ∧ pPt T x = 1 / 4 ∧ pPt T y = 1 / 4 := by
          have h := hMixedPt T {u_hat, y} {w, x} hT_in hT_out ⟨u_hat, by simp⟩ ⟨w, by simp⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [h u_hat, hc_in, hc_out]; simp [huw, hux]; norm_num
          · rw [h w, hc_in, hc_out]; simp [huw.symm, hwy]; norm_num
          · rw [h x, hc_in, hc_out]; simp [hux.symm, hxy]; norm_num
          · rw [h y, hc_in, hc_out]; simp [hwy.symm, hxy.symm]; norm_num
        have hzu : z' u_hat = lam₁ / 2 + lam₂ / 2 + lam₃ / 4 := by
          rw [hz'_def u_hat, hp1.1, hp2.1, hpT.1]; ring
        have hzw : z' w = lam₁ / 2 + lam₂ / 4 + lam₃ / 4 := by
          rw [hz'_def w, hp1.2.1, hp2.2.1, hpT.2.1]; ring
        have hzx : z' x = lam₂ / 4 + lam₃ / 4 := by
          rw [hz'_def x, hp1.2.2.1, hp2.2.2.1, hpT.2.2.1]; ring
        have hzy : z' y = lam₃ / 4 := by
          rw [hz'_def y, hp1.2.2.2, hp2.2.2.2, hpT.2.2.2]; ring
        refine ⟨by change 1 ≤ M_T; rw [hMT]; decide, ?_, by linarith, ⟨fun hx' => absurd hx' hxV,
            fun _ => ⟨by linarith, by linarith⟩⟩, by linarith, ?_⟩
        · change z' y = lam₃ / (2 * (M_T : ℝ))
          rw [hzy, hMT]; norm_num
        · rw [hT_in, hSum2 z' huy]; linarith
      · have hT_in : T ∩ V_S = {u_hat} := by
          ext q; simp only [T, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
            · rfl
            · exact absurd hqV hwV
            · exact absurd hqV hxV
            · exact absurd hqV hyV
          · rintro rfl; exact ⟨Or.inl rfl, hu⟩
        have hT_out : T \ V_S = {w, x, y} := by
          ext q; simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
            · exact absurd hu hqV
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hwV⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hxV⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hyV⟩
        have hc3 : ({w, x, y} : Finset (Fin M.n)).card = 3 := hCard3 hwx hwy hxy
        have hMT : M_T = 3 := by
          dsimp only [M_T]; rw [hT_in, hT_out, Finset.card_singleton, hc3]; decide
        have hpT : pPt T u_hat = 1 / 2 ∧ pPt T w = 1 / 6 ∧ pPt T x = 1 / 6 ∧ pPt T y = 1 / 6 := by
          have h := hMixedPt T {u_hat} {w, x, y} hT_in hT_out ⟨u_hat, by simp⟩ ⟨w, by simp⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [h u_hat, hc3]; simp [huw, hux, huy]
          · rw [h w, hc3]; simp [huw.symm]; norm_num
          · rw [h x, hc3]; simp [hux.symm]; norm_num
          · rw [h y, hc3]; simp [huy.symm]; norm_num
        have hzu : z' u_hat = lam₁ / 2 + lam₂ / 2 + lam₃ / 2 := by
          rw [hz'_def u_hat, hp1.1, hp2.1, hpT.1]; ring
        have hzw : z' w = lam₁ / 2 + lam₂ / 4 + lam₃ / 6 := by
          rw [hz'_def w, hp1.2.1, hp2.2.1, hpT.2.1]; ring
        have hzx : z' x = lam₂ / 4 + lam₃ / 6 := by
          rw [hz'_def x, hp1.2.2.1, hp2.2.2.1, hpT.2.2.1]; ring
        have hzy : z' y = lam₃ / 6 := by
          rw [hz'_def y, hp1.2.2.2, hp2.2.2.2, hpT.2.2.2]; ring
        refine ⟨by change 1 ≤ M_T; rw [hMT]; decide, ?_, by linarith, ⟨fun hx' => absurd hx' hxV,
            fun _ => ⟨by linarith, by linarith⟩⟩, by linarith, ?_⟩
        · change z' y = lam₃ / (2 * (M_T : ℝ))
          rw [hzy, hMT]; norm_num
        · rw [hT_in, Finset.sum_singleton]; linarith

  have hTriCarrier : ∀ (s₁ s₂ s₃ : Finset (Fin M.n))
      (h1 : s₁ ∈ cut2epSdSimps M) (h2 : s₂ ∈ cut2epSdSimps M) (h3 : s₃ ∈ cut2epSdSimps M),
      s₁.card = 2 → s₂.card = 3 → s₃.card = 4 →
      let j₁ := cut2epSdEquiv M ⟨s₁, h1⟩
      let j₂ := cut2epSdEquiv M ⟨s₂, h2⟩
      let j₃ := cut2epSdEquiv M ⟨s₃, h3⟩
      let f : Finset (Fin (cut2epSdCard M)) := {j₁, j₂, j₃}
      j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
      (∀ γ ∈ simplexCarrier (cut2epSdCard M) f,
        0 ≤ γ j₁ ∧ 0 ≤ γ j₂ ∧ 0 ≤ γ j₃ ∧ γ j₁ + γ j₂ + γ j₃ = 1 ∧
        ∀ i : Fin M.n,
          cut2epSplitBaryIncl M V_S γ i =
            γ j₁ * pPt s₁ i + γ j₂ * pPt s₂ i + γ j₃ * pPt s₃ i) := by
    intro s₁ s₂ s₃ h1 h2 h3 hc1 hc2 hc3 j₁ j₂ j₃ f
    have hsOf1 : sOf j₁ = s₁ := by simp [sOf, j₁]
    have hsOf2 : sOf j₂ = s₂ := by simp [sOf, j₂]
    have hsOf3 : sOf j₃ = s₃ := by simp [sOf, j₃]
    have hj12 : j₁ ≠ j₂ := by
      intro h; have := congrArg (fun j => (sOf j).card) h
      rw [hsOf1, hsOf2, hc1, hc2] at this; omega
    have hj13 : j₁ ≠ j₃ := by
      intro h; have := congrArg (fun j => (sOf j).card) h
      rw [hsOf1, hsOf3, hc1, hc3] at this; omega
    have hj23 : j₂ ≠ j₃ := by
      intro h; have := congrArg (fun j => (sOf j).card) h
      rw [hsOf2, hsOf3, hc2, hc3] at this; omega
    refine ⟨hj12, hj13, hj23, ?_⟩
    intro γ hγ
    rcases hγ with ⟨hγ_nn, hγ_sum, hγ_supp⟩
    have hsum_f : (∑ j ∈ f, γ j) = 1 := by
      rw [← hγ_sum]
      refine Finset.sum_subset (Finset.subset_univ f) ?_
      intro j _ hjf
      exact hγ_supp j hjf
    rw [hSum3 γ hj12 hj13 hj23] at hsum_f
    refine ⟨hγ_nn j₁, hγ_nn j₂, hγ_nn j₃, hsum_f, ?_⟩
    intro i
    rw [hInclApply γ i]
    have hsub : (∑ j : Fin (cut2epSdCard M), γ j * pPt (sOf j) i) =
        ∑ j ∈ f, γ j * pPt (sOf j) i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ f) ?_
      intro j _ hjf
      rw [hγ_supp j hjf, zero_mul]
    rw [hsub, hSum3 (fun j => γ j * pPt (sOf j) i) hj12 hj13 hj23, hsOf1, hsOf2, hsOf3]

  
  let outMax : Finset (Fin M.n) → (Fin M.n → ℝ) → ℝ :=
    fun s z =>
      if hc : (Finset.univ \ s).Nonempty then max (0 : ℝ) ((Finset.univ \ s).sup' hc z)
      else 0
  let Φ : (Fin M.n → ℝ) → Fin (cut2epSdCard M) → ℝ :=
    fun z j =>
      if h : u_hat ∈ sOf j ∧ (sOf j \ V_S).Nonempty then
        2 * ((max (sOf j ∩ V_S).card (sOf j \ V_S).card : ℕ) : ℝ) *
          max (0 : ℝ) ((sOf j).inf' ⟨u_hat, h.1⟩ z - outMax (sOf j) z)
      else 0

  have hOutNonneg : ∀ (s : Finset (Fin M.n)) (z : Fin M.n → ℝ), 0 ≤ outMax s z := by
    intro s z
    dsimp only [outMax]
    split_ifs
    · exact le_max_left 0 _
    · exact le_rfl

  have hLeOut : ∀ (s : Finset (Fin M.n)) (z : Fin M.n → ℝ) (q : Fin M.n),
      q ∉ s → z q ≤ outMax s z := by
    intro s z q hqs
    have hq_mem : q ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqs⟩
    have hc : (Finset.univ \ s).Nonempty := ⟨q, hq_mem⟩
    dsimp only [outMax]
    rw [dif_pos hc]
    exact le_trans (Finset.le_sup' z hq_mem) (le_max_right 0 _)

  have hOutLe : ∀ (s : Finset (Fin M.n)) (z : Fin M.n → ℝ) (B : ℝ),
      0 ≤ B → (∀ q : Fin M.n, q ∉ s → z q ≤ B) → outMax s z ≤ B := by
    intro s z B hB hqB
    dsimp only [outMax]
    split_ifs with hc
    · refine max_le hB (Finset.sup'_le hc z ?_)
      intro q hq
      exact hqB q (Finset.mem_sdiff.mp hq).2
    · exact hB

  have hPhiInv : ∀ γ ∈ surf2Carrier (cut2epSdCard M) lidT,
      Φ (cut2epSplitBaryIncl M V_S γ) = γ := by
    rintro γ ⟨f, hf_lid, hγ⟩
    obtain ⟨t, ht, huT, _hSide, w, hw, x, hx, h1, h2, h3, rfl⟩ := hLidUnpack hf_lid
    obtain ⟨y, _hy_eq, hT_eq, huw, hux, huy, hwx, hwy, hxy, hwV⟩ := hExtractY ht huT hw hx
    let s₁ : Finset (Fin M.n) := {u_hat, w}
    let s₂ : Finset (Fin M.n) := {u_hat, w, x}
    let T : Finset (Fin M.n) := {u_hat, w, x, y}
    have hc1 : s₁.card = 2 := Finset.card_pair huw
    have hc2 : s₂.card = 3 := hCard3 huw hux hwx
    have hc3 : (zhTetFinset t).card = 4 := hCard4 t ht
    obtain ⟨hj12, hj13, hj23, hCarrierExp⟩ := hTriCarrier s₁ s₂ (zhTetFinset t) h1 h2 h3 hc1 hc2 hc3
    obtain ⟨hlam₁, hlam₂, hlam₃, hlamsum, hz_exp⟩ := hCarrierExp γ hγ
    let j₁ := cut2epSdEquiv M ⟨s₁, h1⟩
    let j₂ := cut2epSdEquiv M ⟨s₂, h2⟩
    let j₃ := cut2epSdEquiv M ⟨zhTetFinset t, h3⟩
    let z := cut2epSplitBaryIncl M V_S γ
    let M_T : ℕ := max (T ∩ V_S).card (T \ V_S).card
    have hz_def : ∀ i : Fin M.n, z i = γ j₁ * pPt s₁ i + γ j₂ * pPt s₂ i + γ j₃ * pPt T i := by
      intro i
      have hpT_eq : pPt (zhTetFinset t) i = pPt T i := by rw [hT_eq]
      change cut2epSplitBaryIncl M V_S γ i = _
      rw [hz_exp i, hpT_eq]
    obtain ⟨hz_out, hMT_pos, hzy, hzxy, hz_ord, _hz_sum4, _hz_sumVS⟩ :=
      hFlagEval w x y huw hux huy hwx hwy hxy hwV (γ j₁) (γ j₂) (γ j₃) hlam₁ hlam₂ hlam₃ hlamsum
        T rfl M_T rfl z hz_def
    have hMT_rpos : (0 : ℝ) < 2 * (M_T : ℝ) := by
      have : (0 : ℝ) < (M_T : ℝ) := Nat.cast_pos.mpr hMT_pos
      linarith
    have hzy_nn : 0 ≤ z y := by
      rw [hzy]; exact div_nonneg hlam₃ (le_of_lt hMT_rpos)
    have hzyx : z y ≤ z x := by linarith
    have hzx_min : z x ≤ min (z u_hat) (z w) ∧
        min (z u_hat) (z w) - z x = γ j₁ / 2 := by
      by_cases hxV : x ∈ V_S
      · obtain ⟨huw_le, hdiff⟩ := hz_ord.1 hxV
        rw [min_eq_left huw_le]
        exact ⟨by linarith, hdiff⟩
      · obtain ⟨hwu_le, hdiff⟩ := hz_ord.2 hxV
        rw [min_eq_right hwu_le]
        exact ⟨by linarith, hdiff⟩
    have hzx_u : z x ≤ z u_hat := le_trans hzx_min.1 (min_le_left _ _)
    have hzx_w : z x ≤ z w := le_trans hzx_min.1 (min_le_right _ _)
    ext j
    change Φ z j = γ j
    by_cases hj1 : j = j₁
    · subst hj1
      have hs : sOf j₁ = s₁ := by simp [sOf, j₁]
      have hguard : u_hat ∈ sOf j₁ ∧ (sOf j₁ \ V_S).Nonempty := by
        rw [hs]; exact ⟨by simp [s₁], ⟨w, Finset.mem_sdiff.mpr ⟨by simp [s₁], hwV⟩⟩⟩
      dsimp only [Φ]
      rw [dif_pos hguard]
      have hcard_in : (s₁ ∩ V_S).card = 1 := by
        have : s₁ ∩ V_S = {u_hat} := by
          ext q; simp only [s₁, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hq, hqV⟩ => hq.elim id (fun h => absurd (h ▸ hqV) hwV),
            fun h => ⟨Or.inl h, h ▸ hu⟩⟩
        rw [this, Finset.card_singleton]
      have hcard_out : (s₁ \ V_S).card = 1 := by
        have : s₁ \ V_S = {w} := by
          ext q; simp only [s₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hq, hqV⟩ => hq.elim (fun h => absurd (h ▸ hu) hqV) id,
            fun h => ⟨Or.inr h, h ▸ hwV⟩⟩
        rw [this, Finset.card_singleton]
      have hinf : (sOf j₁).inf' ⟨u_hat, hguard.1⟩ z = min (z u_hat) (z w) := by
        apply le_antisymm
        · exact le_min
            (Finset.inf'_le z (by rw [hs]; simp [s₁]))
            (Finset.inf'_le z (by rw [hs]; simp [s₁]))
        · refine Finset.le_inf' _ _ fun q hq => ?_
          rw [hs] at hq
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact min_le_left _ _
          · rw [Finset.mem_singleton.mp hq]; exact min_le_right _ _
      have hout : outMax (sOf j₁) z = z x := by
        rw [hs]
        apply le_antisymm
        · refine hOutLe s₁ z (z x) (by linarith) fun q hq => ?_
          by_cases hqT : q ∈ T
          · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hqT
            rcases hqT with rfl | rfl | rfl | rfl
            · exact absurd (by simp [s₁]) hq
            · exact absurd (by simp [s₁]) hq
            · exact le_rfl
            · exact hzyx
          · rw [hz_out q hqT]; linarith
        · exact hLeOut s₁ z x (by simp [s₁, hux.symm, hwx.symm])
      rw [hinf, hout, hs, hcard_in, hcard_out, hzx_min.2]
      norm_num
      rw [max_eq_right (by linarith)]
      ring
    · by_cases hj2 : j = j₂
      · subst hj2
        have hs : sOf j₂ = s₂ := by simp [sOf, j₂]
        have hguard : u_hat ∈ sOf j₂ ∧ (sOf j₂ \ V_S).Nonempty := by
          rw [hs]; exact ⟨by simp [s₂], ⟨w, Finset.mem_sdiff.mpr ⟨by simp [s₂], hwV⟩⟩⟩
        dsimp only [Φ]
        rw [dif_pos hguard]
        have hmax2 : max (s₂ ∩ V_S).card (s₂ \ V_S).card = 2 := by
          have hsum_c : (s₂ ∩ V_S).card + (s₂ \ V_S).card = 3 := by
            rw [Finset.card_inter_add_card_sdiff, hc2]
          have hc_in_pos : 1 ≤ (s₂ ∩ V_S).card :=
            Finset.card_pos.mpr ⟨u_hat, Finset.mem_inter.mpr ⟨by simp [s₂], hu⟩⟩
          have hc_out_pos : 1 ≤ (s₂ \ V_S).card :=
            Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr ⟨by simp [s₂], hwV⟩⟩
          omega
        have hinf : (sOf j₂).inf' ⟨u_hat, hguard.1⟩ z = z x := by
          apply le_antisymm
          · exact Finset.inf'_le z (by rw [hs]; simp [s₂])
          · refine Finset.le_inf' _ _ fun q hq => ?_
            rw [hs] at hq
            rcases Finset.mem_insert.mp hq with rfl | hq
            · exact hzx_u
            · rcases Finset.mem_insert.mp hq with rfl | hq
              · exact hzx_w
              · rw [Finset.mem_singleton.mp hq]
        have hout : outMax (sOf j₂) z = z y := by
          rw [hs]
          apply le_antisymm
          · refine hOutLe s₂ z (z y) hzy_nn fun q hq => ?_
            by_cases hqT : q ∈ T
            · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hqT
              rcases hqT with rfl | rfl | rfl | rfl
              · exact absurd (by simp [s₂]) hq
              · exact absurd (by simp [s₂]) hq
              · exact absurd (by simp [s₂]) hq
              · exact le_rfl
            · rw [hz_out q hqT]; exact hzy_nn
          · exact hLeOut s₂ z y (by simp [s₂, huy.symm, hwy.symm, hxy.symm])
        rw [hinf, hout, hs, hmax2, hzxy, max_eq_right (by linarith)]
        ring
      · by_cases hj3 : j = j₃
        · subst hj3
          have hs : sOf j₃ = T := by simp [sOf, j₃, hT_eq, T]
          have hguard : u_hat ∈ sOf j₃ ∧ (sOf j₃ \ V_S).Nonempty := by
            rw [hs]; exact ⟨by simp [T], ⟨w, Finset.mem_sdiff.mpr ⟨by simp [T], hwV⟩⟩⟩
          dsimp only [Φ]
          rw [dif_pos hguard]
          have hinf : (sOf j₃).inf' ⟨u_hat, hguard.1⟩ z = z y := by
            apply le_antisymm
            · exact Finset.inf'_le z (by rw [hs]; simp [T])
            · refine Finset.le_inf' _ _ fun q hq => ?_
              rw [hs] at hq
              rcases Finset.mem_insert.mp hq with rfl | hq
              · linarith
              · rcases Finset.mem_insert.mp hq with rfl | hq
                · linarith
                · rcases Finset.mem_insert.mp hq with rfl | hq
                  · exact hzyx
                  · rw [Finset.mem_singleton.mp hq]
          have hout : outMax (sOf j₃) z = 0 := by
            rw [hs]
            apply le_antisymm
            · refine hOutLe T z 0 le_rfl fun q hq => ?_
              rw [hz_out q hq]
            · exact hOutNonneg T z
          rw [hinf, hout, hs, sub_zero, hzy, max_eq_right (div_nonneg hlam₃ (le_of_lt hMT_rpos))]
          change 2 * (M_T : ℝ) * (γ j₃ / (2 * (M_T : ℝ))) = γ j₃
          field_simp [ne_of_gt hMT_rpos]
        · have hγ_zero : γ j = 0 := hγ.2.2 j (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hj1, hj2, hj3⟩)
          rw [hγ_zero]
          have hs_ne1 : sOf j ≠ s₁ := by
            intro hEq
            apply hj1
            have hsub : (cut2epSdEquiv M).symm j = ⟨s₁, h1⟩ := Subtype.ext hEq
            exact (cut2epSdEquiv M).symm_apply_eq.mp hsub
          have hs_ne2 : sOf j ≠ s₂ := by
            intro hEq
            apply hj2
            have hsub : (cut2epSdEquiv M).symm j = ⟨s₂, h2⟩ := Subtype.ext hEq
            exact (cut2epSdEquiv M).symm_apply_eq.mp hsub
          have hs_ne3 : sOf j ≠ T := by
            intro hEq
            apply hj3
            have hsub : (cut2epSdEquiv M).symm j = ⟨zhTetFinset t, h3⟩ :=
              Subtype.ext (hEq.trans hT_eq.symm)
            exact (cut2epSdEquiv M).symm_apply_eq.mp hsub
          dsimp only [Φ]
          by_cases hguard : u_hat ∈ sOf j ∧ (sOf j \ V_S).Nonempty
          · rw [dif_pos hguard]
            have hle : (sOf j).inf' ⟨u_hat, hguard.1⟩ z ≤ outMax (sOf j) z := by
              by_cases hsubT : sOf j ⊆ T
              · by_cases hw_in : w ∈ sOf j
                · by_cases hx_in : x ∈ sOf j
                  · exfalso
                    by_cases hy_in : y ∈ sOf j
                    · apply hs_ne3
                      apply Finset.Subset.antisymm hsubT
                      intro q hq
                      rcases Finset.mem_insert.mp hq with rfl | hq
                      · exact hguard.1
                      · rcases Finset.mem_insert.mp hq with rfl | hq
                        · exact hw_in
                        · rcases Finset.mem_insert.mp hq with rfl | hq
                          · exact hx_in
                          · rw [Finset.mem_singleton.mp hq]; exact hy_in
                    · apply hs_ne2
                      ext q
                      constructor
                      · intro hq
                        have hqT := hsubT hq
                        simp only [T, s₂, Finset.mem_insert, Finset.mem_singleton] at hqT ⊢
                        rcases hqT with rfl | rfl | rfl | rfl
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inl rfl)
                        · exact Or.inr (Or.inr rfl)
                        · exact absurd hq hy_in
                      · intro hq
                        rcases Finset.mem_insert.mp hq with rfl | hq
                        · exact hguard.1
                        · rcases Finset.mem_insert.mp hq with rfl | hq
                          · exact hw_in
                          · rw [Finset.mem_singleton.mp hq]; exact hx_in
                  · have hy_in : y ∈ sOf j := by
                      by_contra hy_not_in
                      apply hs_ne1
                      ext q
                      constructor
                      · intro hq
                        have hqT := hsubT hq
                        simp only [T, s₁, Finset.mem_insert, Finset.mem_singleton] at hqT ⊢
                        rcases hqT with rfl | rfl | rfl | rfl
                        · exact Or.inl rfl
                        · exact Or.inr rfl
                        · exact absurd hq hx_in
                        · exact absurd hq hy_not_in
                      · intro hq
                        rcases Finset.mem_insert.mp hq with rfl | hq
                        · exact hguard.1
                        · rw [Finset.mem_singleton.mp hq]; exact hw_in
                    exact le_trans (Finset.inf'_le z hy_in)
                      (le_trans hzyx (hLeOut (sOf j) z x hx_in))
                · obtain ⟨qw, hqw⟩ := hguard.2
                  have hqw_in : qw ∈ sOf j := (Finset.mem_sdiff.mp hqw).1
                  have hqw_notV : qw ∉ V_S := (Finset.mem_sdiff.mp hqw).2
                  have hqw_T : qw ∈ T := hsubT hqw_in
                  have hqw_le : z qw ≤ z w := by
                    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hqw_T
                    rcases hqw_T with rfl | rfl | rfl | rfl
                    · exact absurd hu hqw_notV
                    · exact absurd hqw_in hw_in
                    · exact hzx_w
                    · exact le_trans hzyx hzx_w
                  exact le_trans (Finset.inf'_le z hqw_in)
                    (le_trans hqw_le (hLeOut (sOf j) z w hw_in))
              · obtain ⟨q0, hq0_in, hq0_out⟩ := Finset.not_subset.mp hsubT
                have hz0 : z q0 = 0 := hz_out q0 hq0_out
                exact le_trans (Finset.inf'_le z hq0_in)
                  (hz0.symm ▸ hOutNonneg (sOf j) z)
            have hmax0 : max (0 : ℝ) ((sOf j).inf' ⟨u_hat, hguard.1⟩ z - outMax (sOf j) z) = 0 :=
              max_eq_left (by linarith)
            rw [hmax0, mul_zero]
          · rw [dif_neg hguard]

  have hInjOn : Set.InjOn (cut2epSplitBaryIncl M V_S) (surf2Carrier (cut2epSdCard M) lidT) := by
    intro α hα β hβ hEq
    calc α = Φ (cut2epSplitBaryIncl M V_S α) := (hPhiInv α hα).symm
      _ = Φ (cut2epSplitBaryIncl M V_S β) := by rw [hEq]
      _ = β := hPhiInv β hβ

  refine ⟨hInjOn, Set.Subset.antisymm ?_ ?_⟩
  · 
    rintro z ⟨γ, ⟨f, hf_lid, hγ⟩, hγz⟩
    obtain ⟨t, ht, huT, hSide, w, hw, x, hx, h1, h2, h3, rfl⟩ := hLidUnpack hf_lid
    obtain ⟨y, _hy_eq, hT_eq, huw, hux, huy, hwx, hwy, hxy, hwV⟩ := hExtractY ht huT hw hx
    let s₁ : Finset (Fin M.n) := {u_hat, w}
    let s₂ : Finset (Fin M.n) := {u_hat, w, x}
    let T : Finset (Fin M.n) := {u_hat, w, x, y}
    obtain ⟨_hj12, _hj13, _hj23, hCarrierExp⟩ :=
      hTriCarrier s₁ s₂ (zhTetFinset t) h1 h2 h3
        (Finset.card_pair huw) (hCard3 huw hux hwx) (hCard4 t ht)
    obtain ⟨hlam₁, hlam₂, hlam₃, hlamsum, hz_exp⟩ := hCarrierExp γ hγ
    let j₁ := cut2epSdEquiv M ⟨s₁, h1⟩
    let j₂ := cut2epSdEquiv M ⟨s₂, h2⟩
    let j₃ := cut2epSdEquiv M ⟨zhTetFinset t, h3⟩
    let M_T : ℕ := max (T ∩ V_S).card (T \ V_S).card
    have hz_def : ∀ i : Fin M.n, z i = γ j₁ * pPt s₁ i + γ j₂ * pPt s₂ i + γ j₃ * pPt T i := by
      intro i
      have hpT_eq : pPt (zhTetFinset t) i = pPt T i := by rw [hT_eq]
      rw [← hγz, hz_exp i, hpT_eq]
    obtain ⟨hz_out, hMT_pos, hzy, hzxy, hz_ord, hz_sum4, hz_sumVS⟩ :=
      hFlagEval w x y huw hux huy hwx hwy hxy hwV (γ j₁) (γ j₂) (γ j₃) hlam₁ hlam₂ hlam₃ hlamsum
        T rfl M_T rfl z hz_def
    have hMT_rpos : (0 : ℝ) < 2 * (M_T : ℝ) := by
      have : (0 : ℝ) < (M_T : ℝ) := Nat.cast_pos.mpr hMT_pos
      linarith
    have hzy_nn : 0 ≤ z y := by rw [hzy]; exact div_nonneg hlam₃ (le_of_lt hMT_rpos)
    have hzyx : z y ≤ z x := by linarith
    have hzx_nn : 0 ≤ z x := by linarith
    have hzx_min : z x ≤ min (z u_hat) (z w) := by
      by_cases hxV : x ∈ V_S
      · obtain ⟨huw_le, hdiff⟩ := hz_ord.1 hxV
        rw [min_eq_left huw_le]; linarith
      · obtain ⟨hwu_le, hdiff⟩ := hz_ord.2 hxV
        rw [min_eq_right hwu_le]; linarith
    have hzu_nn : 0 ≤ z u_hat := le_trans hzx_nn (le_trans hzx_min (min_le_left _ _))
    have hzw_nn : 0 ≤ z w := le_trans hzx_nn (le_trans hzx_min (min_le_right _ _))
    refine ⟨t, ht, huT, hSide, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro i
        by_cases hiT : i ∈ T
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hiT
          rcases hiT with hi | hi | hi | hi
          · rw [hi]; exact hzu_nn
          · rw [hi]; exact hzw_nn
          · rw [hi]; exact hzx_nn
          · rw [hi]; exact hzy_nn
        · rw [hz_out i hiT]
      · have hsum_univ : (∑ i : Fin M.n, z i) = ∑ i ∈ T, z i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ T) fun i _ hiT => hz_out i hiT
        rw [hsum_univ, hSum4 z huw hux huy hwx hwy hxy, hz_sum4]
      · intro i hi
        rw [hT_eq] at hi
        exact hz_out i hi
    · rw [← hz_sumVS]
      symm
      refine Finset.sum_subset Finset.inter_subset_right fun v hvVS hvNot => ?_
      have hvNotT : v ∉ T := fun hvT => hvNot (Finset.mem_inter.mpr ⟨hvT, hvVS⟩)
      exact hz_out v hvNotT
    · intro v hvVS
      by_cases hvT : v ∈ T
      · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hvT
        rcases hvT with hv | hv | hv | hv
        · rw [hv]
        · exact absurd (hv ▸ hvVS) hwV
        · rw [hv]; exact le_trans hzx_min (min_le_left _ _)
        · rw [hv]; exact le_trans hzyx (le_trans hzx_min (min_le_left _ _))
      · rw [hz_out v hvT]; exact hzu_nn
  · 
    rintro z ⟨t, ht, huT, hSide, ⟨hz_nn, hz_sum, hz_supp⟩, hz_half, hz_dom⟩
    have hsum_T : (∑ i ∈ zhTetFinset t, z i) = 1 := by
      rw [← hz_sum]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hiT => hz_supp i hiT
    have hsum_in : (∑ v ∈ zhTetFinset t ∩ V_S, z v) = 1 / 2 := by
      rw [← hz_half]
      refine Finset.sum_subset Finset.inter_subset_right fun v hvVS hvNot => ?_
      exact hz_supp v (fun hvT => hvNot (Finset.mem_inter.mpr ⟨hvT, hvVS⟩))
    have hsum_out : (∑ q ∈ zhTetFinset t \ V_S, z q) = 1 / 2 := by
      have hpart := Finset.sum_inter_add_sum_sdiff (zhTetFinset t) V_S z
      linarith
    have hOutNe : (zhTetFinset t \ V_S).Nonempty := by
      rw [Finset.sdiff_nonempty]
      exact hNo4 t ht
    obtain ⟨w, hw, hw_max⟩ := Finset.exists_max_image (zhTetFinset t \ V_S) z hOutNe
    have hwT : w ∈ zhTetFinset t := (Finset.mem_sdiff.mp hw).1
    have hwV : w ∉ V_S := (Finset.mem_sdiff.mp hw).2
    have huw : u_hat ≠ w := fun h => hwV (h ▸ hu)
    have huw_sub : ({u_hat, w} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact huT
      · rw [Finset.mem_singleton.mp hq]; exact hwT
    have hRemNe : (zhTetFinset t \ {u_hat, w}).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff_of_subset huw_sub, hCard4 t ht, Finset.card_pair huw]
      omega
    obtain ⟨x, hx, hx_max⟩ := Finset.exists_max_image (zhTetFinset t \ {u_hat, w}) z hRemNe
    obtain ⟨y, _hy_eq, hT_eq, _, hux, huy, hwx, hwy, hxy, _⟩ := hExtractY ht huT hw hx
    let T : Finset (Fin M.n) := {u_hat, w, x, y}
    change zhTetFinset t = T at hT_eq
    rw [hT_eq] at hsum_T hsum_in hsum_out hw_max hx_max
    have hy_rem : y ∈ T \ {u_hat, w} :=
      Finset.mem_sdiff.mpr ⟨by simp [T], by simp [huy.symm, hwy.symm]⟩
    have hzyx : z y ≤ z x := hx_max y hy_rem
    have hzy_nn : 0 ≤ z y := hz_nn y
    have hz_sum4 : z u_hat + z w + z x + z y = 1 := by
      rw [← hSum4 z huw hux huy hwx hwy hxy]
      exact hsum_T
    let M_T : ℕ := max (T ∩ V_S).card (T \ V_S).card
    let lam₁ : ℝ := 2 * (min (z u_hat) (z w) - z x)
    let lam₂ : ℝ := 4 * (z x - z y)
    let lam₃ : ℝ := 2 * (M_T : ℝ) * z y
    have hWeights : 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ 0 ≤ lam₃ ∧ lam₁ + lam₂ + lam₃ = 1 ∧
        (x ∈ V_S → z u_hat ≤ z w) ∧ (x ∉ V_S → z w ≤ z u_hat) := by
      have hlam₂ : 0 ≤ lam₂ := by change 0 ≤ 4 * (z x - z y); linarith
      have hlam₃ : 0 ≤ lam₃ :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg M_T)) hzy_nn
      by_cases hxV : x ∈ V_S
      · have hzx_u : z x ≤ z u_hat := hz_dom x hxV
        by_cases hyV : y ∈ V_S
        · have hTin : T ∩ V_S = {u_hat, x, y} := by
            ext q; simp only [T, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
              · exact Or.inl rfl
              · exact absurd hqV hwV
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inl rfl, hu⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hxV⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hyV⟩
          have hTout : T \ V_S = {w} := by
            ext q; simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
              · exact absurd hu hqV
              · rfl
              · exact absurd hxV hqV
              · exact absurd hyV hqV
            · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hwV⟩
          have hMT : M_T = 3 := by
            dsimp only [M_T]
            rw [hTin, hTout, hCard3 hux huy hxy, Finset.card_singleton]
            decide
          rw [hTin, hSum3 z hux huy hxy] at hsum_in
          rw [hTout, Finset.sum_singleton] at hsum_out
          have huw_le : z u_hat ≤ z w := by linarith [hz_nn x, hzy_nn]
          have hlam₁_eq : lam₁ = 2 * (z u_hat - z x) := by
            dsimp only [lam₁]; rw [min_eq_left huw_le]
          have hlam₃_eq : lam₃ = 6 * z y := by dsimp only [lam₃]; rw [hMT]; norm_num
          exact ⟨by linarith, hlam₂, hlam₃, by change lam₁ + 4 * (z x - z y) + lam₃ = 1; linarith,
            fun _ => huw_le, fun hnx => absurd hxV hnx⟩
        · have hTin : T ∩ V_S = {u_hat, x} := by
            ext q; simp only [T, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
              · exact Or.inl rfl
              · exact absurd hqV hwV
              · exact Or.inr rfl
              · exact absurd hqV hyV
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hu⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hxV⟩
          have hTout : T \ V_S = {w, y} := by
            ext q; simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
              · exact absurd hu hqV
              · exact Or.inl rfl
              · exact absurd hxV hqV
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), hwV⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hyV⟩
          have hMT : M_T = 2 := by
            dsimp only [M_T]
            rw [hTin, hTout, Finset.card_pair hux, Finset.card_pair hwy]
            decide
          rw [hTin, hSum2 z hux] at hsum_in
          rw [hTout, hSum2 z hwy] at hsum_out
          have huw_le : z u_hat ≤ z w := by linarith
          have hlam₁_eq : lam₁ = 2 * (z u_hat - z x) := by
            dsimp only [lam₁]; rw [min_eq_left huw_le]
          have hlam₃_eq : lam₃ = 4 * z y := by dsimp only [lam₃]; rw [hMT]; norm_num
          exact ⟨by linarith, hlam₂, hlam₃, by change lam₁ + 4 * (z x - z y) + lam₃ = 1; linarith,
            fun _ => huw_le, fun hnx => absurd hxV hnx⟩
      · have hxT : x ∈ T := by simp [T]
        have hzx_w : z x ≤ z w := hw_max x (Finset.mem_sdiff.mpr ⟨hxT, hxV⟩)
        by_cases hyV : y ∈ V_S
        · have hTin : T ∩ V_S = {u_hat, y} := by
            ext q; simp only [T, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
              · exact Or.inl rfl
              · exact absurd hqV hwV
              · exact absurd hqV hxV
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hu⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hyV⟩
          have hTout : T \ V_S = {w, x} := by
            ext q; simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
              · exact absurd hu hqV
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hyV hqV
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), hwV⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hxV⟩
          have hMT : M_T = 2 := by
            dsimp only [M_T]
            rw [hTin, hTout, Finset.card_pair huy, Finset.card_pair hwx]
            decide
          rw [hTin, hSum2 z huy] at hsum_in
          rw [hTout, hSum2 z hwx] at hsum_out
          have hwu_le : z w ≤ z u_hat := by linarith
          have hlam₁_eq : lam₁ = 2 * (z w - z x) := by
            dsimp only [lam₁]; rw [min_eq_right hwu_le]
          have hlam₃_eq : lam₃ = 4 * z y := by dsimp only [lam₃]; rw [hMT]; norm_num
          exact ⟨by linarith, hlam₂, hlam₃, by change lam₁ + 4 * (z x - z y) + lam₃ = 1; linarith,
            fun hx' => absurd hx' hxV, fun _ => hwu_le⟩
        · have hTin : T ∩ V_S = {u_hat} := by
            ext q; simp only [T, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
              · rfl
              · exact absurd hqV hwV
              · exact absurd hqV hxV
              · exact absurd hqV hyV
            · rintro rfl; exact ⟨Or.inl rfl, hu⟩
          have hTout : T \ V_S = {w, x, y} := by
            ext q; simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
              · exact absurd hu hqV
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), hwV⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hxV⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hyV⟩
          have hMT : M_T = 3 := by
            dsimp only [M_T]
            rw [hTin, hTout, Finset.card_singleton, hCard3 hwx hwy hxy]
            decide
          rw [hTin, Finset.sum_singleton] at hsum_in
          rw [hTout, hSum3 z hwx hwy hxy] at hsum_out
          have hwu_le : z w ≤ z u_hat := by linarith [hz_nn x, hzy_nn]
          have hlam₁_eq : lam₁ = 2 * (z w - z x) := by
            dsimp only [lam₁]; rw [min_eq_right hwu_le]
          have hlam₃_eq : lam₃ = 6 * z y := by dsimp only [lam₃]; rw [hMT]; norm_num
          exact ⟨by linarith, hlam₂, hlam₃, by change lam₁ + 4 * (z x - z y) + lam₃ = 1; linarith,
            fun hx' => absurd hx' hxV, fun _ => hwu_le⟩
    obtain ⟨hlam₁, hlam₂, hlam₃, hlamsum, hOrd_in, hOrd_out⟩ := hWeights
    let s₁ : Finset (Fin M.n) := {u_hat, w}
    let s₂ : Finset (Fin M.n) := {u_hat, w, x}
    have h1 : s₁ ∈ cut2epSdSimps M := hMemSd ht ⟨u_hat, by simp [s₁]⟩ huw_sub
    have h2 : s₂ ∈ cut2epSdSimps M := hMemSd ht ⟨u_hat, by simp [s₂]⟩ (by
      intro q hq; rw [hT_eq]
      simp only [s₂, T, Finset.mem_insert, Finset.mem_singleton] at hq ⊢; tauto)
    have h3 : zhTetFinset t ∈ cut2epSdSimps M := hMemSd ht ⟨u_hat, huT⟩ Finset.Subset.rfl
    let j₁ := cut2epSdEquiv M ⟨s₁, h1⟩
    let j₂ := cut2epSdEquiv M ⟨s₂, h2⟩
    let j₃ := cut2epSdEquiv M ⟨zhTetFinset t, h3⟩
    let f : Finset (Fin (cut2epSdCard M)) := {j₁, j₂, j₃}
    have hf_lid : f ∈ lidT := hLidPack t w x ht huT hSide hw hx h1 h2 h3
    obtain ⟨hj12, hj13, hj23, hCarrierExp⟩ :=
      hTriCarrier s₁ s₂ (zhTetFinset t) h1 h2 h3
        (Finset.card_pair huw) (hCard3 huw hux hwx) (hCard4 t ht)
    let α : Fin (cut2epSdCard M) → ℝ :=
      fun j => if j = j₁ then lam₁ else if j = j₂ then lam₂ else if j = j₃ then lam₃ else 0
    have hα_j1 : α j₁ = lam₁ := by dsimp only [α]; rw [if_pos rfl]
    have hα_j2 : α j₂ = lam₂ := by
      dsimp only [α]
      rw [if_neg (show j₂ ≠ j₁ from hj12.symm), if_pos rfl]
    have hα_j3 : α j₃ = lam₃ := by
      dsimp only [α]
      rw [if_neg (show j₃ ≠ j₁ from hj13.symm), if_neg (show j₃ ≠ j₂ from hj23.symm), if_pos rfl]
    have hα_carr : α ∈ simplexCarrier (cut2epSdCard M) f := by
      refine ⟨?_, ?_, ?_⟩
      · intro j; dsimp only [α]; split_ifs <;> linarith
      · have hsub : (∑ j : Fin (cut2epSdCard M), α j) = ∑ j ∈ f, α j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ f) fun j _ hjf => ?_
          simp only [f, Finset.mem_insert, Finset.mem_singleton, not_or] at hjf
          simp [α, hjf.1, hjf.2.1, hjf.2.2]
        rw [hsub, hSum3 α hj12 hj13 hj23, hα_j1, hα_j2, hα_j3, hlamsum]
      · intro j hjf
        simp only [f, Finset.mem_insert, Finset.mem_singleton, not_or] at hjf
        simp [α, hjf.1, hjf.2.1, hjf.2.2]
    refine ⟨α, ⟨f, hf_lid, hα_carr⟩, ?_⟩
    obtain ⟨_, _, _, _, hα_incl⟩ := hCarrierExp α hα_carr
    let z' := cut2epSplitBaryIncl M V_S α
    have hz'_def : ∀ i : Fin M.n, z' i = lam₁ * pPt s₁ i + lam₂ * pPt s₂ i + lam₃ * pPt T i := by
      intro i
      change cut2epSplitBaryIncl M V_S α i = _
      rw [hα_incl i, hα_j1, hα_j2, hα_j3, hT_eq]
    obtain ⟨hz'_out, hMT_pos, hz'_y, hz'_xy, hz'_ord, hz'_sum4, _⟩ :=
      hFlagEval w x y huw hux huy hwx hwy hxy hwV lam₁ lam₂ lam₃ hlam₁ hlam₂ hlam₃ hlamsum
        T rfl M_T rfl z' hz'_def
    have hMT_ne : (2 : ℝ) * (M_T : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (M_T : ℝ) := Nat.cast_pos.mpr hMT_pos
      linarith
    have hy_match : z' y = z y := by
      rw [hz'_y]
      dsimp only [lam₃]
      field_simp [hMT_ne]
    have hx_match : z' x = z x := by
      have : z' x - z' y = (4 * (z x - z y)) / 4 := hz'_xy
      linarith [hy_match]
    have huw_match : z' u_hat = z u_hat ∧ z' w = z w := by
      by_cases hxV : x ∈ V_S
      · have huw_le := hOrd_in hxV
        have hdiff : z' u_hat - z' x = 2 * (min (z u_hat) (z w) - z x) / 2 := (hz'_ord.1 hxV).2
        rw [min_eq_left huw_le] at hdiff
        have hu_eq : z' u_hat = z u_hat := by linarith [hx_match]
        exact ⟨hu_eq, by linarith [hz'_sum4, hz_sum4, hu_eq, hx_match, hy_match]⟩
      · have hwu_le := hOrd_out hxV
        have hdiff : z' w - z' x = 2 * (min (z u_hat) (z w) - z x) / 2 := (hz'_ord.2 hxV).2
        rw [min_eq_right hwu_le] at hdiff
        have hw_eq : z' w = z w := by linarith [hx_match]
        exact ⟨by linarith [hz'_sum4, hz_sum4, hw_eq, hx_match, hy_match], hw_eq⟩
    ext i
    change z' i = z i
    by_cases hiT : i ∈ T
    · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hiT
      rcases hiT with rfl | rfl | rfl | rfl
      · exact huw_match.1
      · exact huw_match.2
      · exact hx_match
      · exact hy_match
    · rw [hz'_out i hiT, hz_supp i (hT_eq.symm ▸ hiT)]


theorem cut2ep_sphere_hemi_and_lid_comb_disk : (∀ S : PBTCCombSurf2,
      IsPBTCClosedOrientSurf2 S → IsPreconnected S.carrier → pecsSurfEuler S ≤ 2) →
    ∀ (W₁₁ M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (r₃ c₁ δ : ℝ)
      (h_ext : Fin M₂_ext.n → ℝ)
      (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph₂ : (j : Fin m_sph) → Fin (S_sph j).n → Fin M₂_ext.n),
      IsFC1CombMan3 M₂_ext →
      IsCut2EPPostExcisionSpheres W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ →
      ∀ j : Fin m_sph,
        ∃ (usOf : Fin (S_sph j).n → List (Fin (S_sph j).n))
          (tChainOf : Fin (S_sph j).n → Fin (S_sph j).n → Bool →
            List (Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n))
          (wChainOf : Fin (S_sph j).n → Fin (S_sph j).n → Bool → List (Fin M₂_ext.n))
          (cycLidOf : Fin (S_sph j).n → Bool → List (Fin (cut2epSdCard M₂_ext))),
          IsCut2EPSphereLidSpec M₂_ext c₁ h_ext (S_sph j) (ι_sph₂ j)
            usOf tChainOf wChainOf cycLidOf :=
by
  intro _hEuler W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ hFC1 hSph j
  obtain ⟨hSphere, hInj, hInt, _hh_eq, hNo4, hEdgeFull, hTriFull, hTwoSided, hTetNear⟩ :=
    hSph.1 j
  have hClosedOri : IsPBTCClosedOrientSurf2 (S_sph j) := hSphere.1
  have hPureSide :
      ∀ t ∈ M₂_ext.tets, (zhTetFinset t ∩ Finset.univ.image (ι_sph₂ j)).Nonempty →
        (∀ w ∈ zhTetFinset t \ Finset.univ.image (ι_sph₂ j), h_ext w < c₁) ∨
        (∀ w ∈ zhTetFinset t \ Finset.univ.image (ι_sph₂ j), c₁ < h_ext w) :=
    fun t ht hne => (hTetNear t ht hne).2.2.1
  obtain ⟨usOf, husOf⟩ :=
    cut2ep_surf2_cyclic_vertex_fan (S_sph j) hClosedOri
  obtain ⟨tChainOf, wChainOf, hChains⟩ :=
    cut2ep_sphere_edge_link_chains M₂_ext c₁ h_ext (S_sph j) (ι_sph₂ j)
      hFC1 hClosedOri hInj hInt hNo4 hTriFull hTwoSided hPureSide
  obtain ⟨cycLidOf, hDiskAndCyc⟩ :=
    cut2ep_sphere_lid_disk_and_rim_cycle cut2ad_coherent_closed_surf_even_and_le_two
      M₂_ext c₁ h_ext (S_sph j) (ι_sph₂ j) usOf tChainOf wChainOf
      hFC1 hClosedOri hInj hInt hNo4 hEdgeFull hTriFull hTwoSided hPureSide hChains husOf
  refine ⟨usOf, tChainOf, wChainOf, cycLidOf, hChains, husOf, ?_⟩
  intro u b
  obtain ⟨hDisk, hCyc, hMapEq⟩ := hDiskAndCyc u b
  obtain ⟨hInjBary, hImgBary⟩ :=
    cut2ep_split_bary_lid_carrier_bij M₂_ext c₁ h_ext
      (Finset.univ.image (ι_sph₂ j)) (ι_sph₂ j u) b
      hFC1.2.2.1 hNo4 (Finset.mem_image_of_mem _ (Finset.mem_univ u))
  exact ⟨hDisk, hCyc, hMapEq, hInjBary, hImgBary⟩


theorem cut2sb_sq_cone_and_dual_star_homeo : ((∀ {n : ℕ} (v₀ : Fin n → ℝ) (f : ℝ → (Fin n → ℝ)),
        Continuous f →
        (∀ t : ℝ, f (t + 1) = f t) →
        ContinuousOn (cut2sbSqBdryMap f) cut2sbSqBdrySet ∧
        ContinuousOn (cut2sbSqRadCone v₀ f) (closedSquare2 1) ∧
        (∀ t : ℝ, cut2sbSqBdryMap f (sqPerimParam 1 (8 * t)) = f t) ∧
        (∀ y ∈ cut2sbSqBdrySet, cut2sbSqRadCone v₀ f y = cut2sbSqBdryMap f y) ∧
        (Set.InjOn f (Set.Ico (0 : ℝ) 1) →
          Set.BijOn (cut2sbSqBdryMap f) cut2sbSqBdrySet (f '' Set.Icc (0 : ℝ) 1))) ∧
     (∀ g_bdry : ℝ × ℝ → ℝ × ℝ,
        ContinuousOn g_bdry cut2sbSqBdrySet →
        Set.BijOn g_bdry cut2sbSqBdrySet cut2sbSqBdrySet →
        ContinuousOn (cut2sbAlexSqCone g_bdry) (closedSquare2 1) ∧
        Set.BijOn (cut2sbAlexSqCone g_bdry) (closedSquare2 1) (closedSquare2 1) ∧
        ∀ y ∈ cut2sbSqBdrySet, cut2sbAlexSqCone g_bdry y = g_bdry y)) ∧
    (∀ (S : PBTCCombSurf2) (usOf : Fin S.n → List (Fin S.n)),
      IsPBTCClosedOrientSurf2 S →
      (∀ u : Fin S.n,
        let us := usOf u
        3 ≤ us.length ∧
        us.Nodup ∧
        u ∉ us ∧
        (∀ k : Fin us.length,
          let v₀ := us[k.val]'k.isLt
          let v₁ := us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          ∃! f : Fin S.n × Fin S.n × Fin S.n,
            f ∈ S.tris ∧ pbtcTriFinset f = {u, v₀, v₁} ∧ pbtcTriHasDirEdge f u v₀ = true) ∧
        (∀ f ∈ S.tris, u ∈ pbtcTriFinset f →
          ∃ k : Fin us.length,
            pbtcTriFinset f = {u, us[k.val]'k.isLt,
              us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))})) →
      IsCut2SBDualStarSpec S usOf) :=
by
  classical
  have hr_eq_norm : ∀ y : ℝ × ℝ, max (|y.1|) (|y.2|) = ‖y‖ := by
    intro y
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hBdry_iff_norm : ∀ y : ℝ × ℝ, y ∈ cut2sbSqBdrySet ↔ ‖y‖ = 1 := by
    intro y
    simp only [cut2sbSqBdrySet, Set.mem_setOf_eq, hr_eq_norm]
  have hSq_iff_norm : ∀ y : ℝ × ℝ, y ∈ closedSquare2 1 ↔ ‖y‖ ≤ 1 := by
    intro y
    simp only [closedSquare2, Set.mem_setOf_eq, ← hr_eq_norm, max_le_iff]
  have hUnit_mem_bdry : ∀ y : ℝ × ℝ, ‖y‖ ≠ 0 → ‖y‖⁻¹ • y ∈ cut2sbSqBdrySet := by
    intro y hy
    have hpos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    rw [hBdry_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hy]
  let τ : ℝ × ℝ → ℝ := fun y => (sqPerimCoord y.1 y.2).2 / 8
  have hParam_coord : ∀ t : ℝ,
      sqPerimParam 1 (8 * t) ∈ cut2sbSqBdrySet ∧
      τ (sqPerimParam 1 (8 * t)) = t - (Int.floor t : ℝ) := by
    intro t
    have hdiv : (8 * t) / (8 * (1 : ℝ)) = t := by ring
    have hnotle : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    let u : ℝ := 8 * t - 8 * (1 : ℝ) * (Int.floor t : ℝ)
    have hu_eq : u = 8 * (t - (Int.floor t : ℝ)) := by dsimp only [u]; ring
    have hu_lo : 0 ≤ u := by
      have := Int.floor_le t
      linarith
    have hu_hi : u < 8 := by
      have := Int.lt_floor_add_one t
      linarith
    dsimp only [sqPerimParam]
    rw [if_neg hnotle, hdiv]
    change (if u < 2 * 1 then ((1 : ℝ), -1 + u)
      else if u < 4 * 1 then (3 * 1 - u, 1)
      else if u < 6 * 1 then (-1, 5 * 1 - u)
      else (-7 * 1 + u, -1)) ∈ cut2sbSqBdrySet ∧
      τ (if u < 2 * 1 then ((1 : ℝ), -1 + u)
      else if u < 4 * 1 then (3 * 1 - u, 1)
      else if u < 6 * 1 then (-1, 5 * 1 - u)
      else (-7 * 1 + u, -1)) = t - (Int.floor t : ℝ)
    by_cases h2 : u < 2 * 1
    · rw [if_pos h2]
      have hbdry : ((1 : ℝ), -1 + u) ∈ cut2sbSqBdrySet := by
        change max (|(1 : ℝ)|) (|-1 + u|) = 1
        rw [abs_of_pos one_pos, max_eq_left_iff, abs_le]
        exact ⟨by linarith, by linarith⟩
      refine ⟨hbdry, ?_⟩
      dsimp only [τ, sqPerimCoord]
      have hr1 : max (|(1 : ℝ)|) (|-1 + u|) = 1 := hbdry
      rw [hr1, if_neg one_ne_zero, if_pos ⟨rfl, by linarith⟩]
      linarith
    · rw [if_neg h2]
      by_cases h4 : u < 4 * 1
      · rw [if_pos h4]
        have hbdry : (3 * 1 - u, (1 : ℝ)) ∈ cut2sbSqBdrySet := by
          change max (|3 * 1 - u|) (|(1 : ℝ)|) = 1
          rw [abs_of_pos one_pos, max_eq_right_iff, abs_le]
          exact ⟨by linarith, by linarith⟩
        refine ⟨hbdry, ?_⟩
        dsimp only [τ, sqPerimCoord]
        have hr1 : max (|3 * 1 - u|) (|(1 : ℝ)|) = 1 := hbdry
        rw [hr1, if_neg one_ne_zero, if_neg (by intro h; linarith [h.2]),
          if_pos ⟨rfl, by linarith⟩]
        linarith
      · rw [if_neg h4]
        by_cases h6 : u < 6 * 1
        · rw [if_pos h6]
          have hbdry : ((-1 : ℝ), 5 * 1 - u) ∈ cut2sbSqBdrySet := by
            change max (|(-1 : ℝ)|) (|5 * 1 - u|) = 1
            have habs1 : |(-1 : ℝ)| = 1 := by norm_num
            rw [habs1, max_eq_left_iff, abs_le]
            exact ⟨by linarith, by linarith⟩
          refine ⟨hbdry, ?_⟩
          dsimp only [τ, sqPerimCoord]
          have hr1 : max (|(-1 : ℝ)|) (|5 * 1 - u|) = 1 := hbdry
          rw [hr1, if_neg one_ne_zero, if_neg (by intro h; linarith [h.1]),
            if_neg (by intro h; linarith [h.2]), if_pos ⟨by norm_num, by linarith⟩]
          linarith
        · rw [if_neg h6]
          have hbdry : (-7 * 1 + u, (-1 : ℝ)) ∈ cut2sbSqBdrySet := by
            change max (|-7 * 1 + u|) (|(-1 : ℝ)|) = 1
            have habs1 : |(-1 : ℝ)| = 1 := by norm_num
            rw [habs1, max_eq_right_iff, abs_le]
            exact ⟨by linarith, by linarith⟩
          refine ⟨hbdry, ?_⟩
          dsimp only [τ, sqPerimCoord]
          have hr1 : max (|-7 * 1 + u|) (|(-1 : ℝ)|) = 1 := hbdry
          rw [hr1, if_neg one_ne_zero, if_neg (by intro h; linarith [h.1]),
            if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.2])]
          linarith
  have hCoord_param : ∀ y ∈ cut2sbSqBdrySet,
      τ y ∈ Set.Ico (0 : ℝ) 1 ∧ sqPerimParam 1 (8 * τ y) = y := by
    intro y hy
    have hr1 : max (|y.1|) (|y.2|) = 1 := hy
    have hy1_abs : |y.1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hr1)
    have hy2_abs : |y.2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hr1)
    obtain ⟨hy1_lo, hy1_hi⟩ := abs_le.mp hy1_abs
    obtain ⟨hy2_lo, hy2_hi⟩ := abs_le.mp hy2_abs
    have hnotle : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    dsimp only [τ, sqPerimCoord]
    rw [hr1, if_neg one_ne_zero]
    by_cases hc1 : y.1 = 1 ∧ y.2 < 1
    · rw [if_pos hc1]
      have ht_lo : 0 ≤ (1 + y.2) / 8 := by linarith
      have ht_hi : (1 + y.2) / 8 < 1 := by linarith
      have hfl : Int.floor ((1 + y.2) / 8) = 0 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; exact ht_lo, by norm_num; exact ht_hi⟩
      refine ⟨⟨ht_lo, ht_hi⟩, ?_⟩
      dsimp only [sqPerimParam]
      rw [if_neg hnotle]
      have hdiv : 8 * ((1 + y.2) / 8) / (8 * 1) = (1 + y.2) / 8 := by ring
      rw [hdiv, hfl]
      have hu : 8 * ((1 + y.2) / 8) - 8 * 1 * ((0 : ℤ) : ℝ) = 1 + y.2 := by ring
      rw [hu, if_pos (by linarith [hc1.2])]
      ext <;> dsimp <;> linarith [hc1.1]
    · rw [if_neg hc1]
      by_cases hc2 : y.2 = 1 ∧ -1 < y.1
      · rw [if_pos hc2]
        have ht_lo : 0 ≤ (3 * 1 - y.1) / 8 := by linarith
        have ht_hi : (3 * 1 - y.1) / 8 < 1 := by linarith
        have hfl : Int.floor ((3 * 1 - y.1) / 8) = 0 :=
          Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        refine ⟨⟨ht_lo, ht_hi⟩, ?_⟩
        dsimp only [sqPerimParam]
        rw [if_neg hnotle]
        have hdiv : 8 * ((3 * 1 - y.1) / 8) / (8 * 1) = (3 * 1 - y.1) / 8 := by ring
        rw [hdiv, hfl]
        have hu : 8 * ((3 * 1 - y.1) / 8) - 8 * 1 * ((0 : ℤ) : ℝ) = 3 - y.1 := by ring
        rw [hu, if_neg (by linarith), if_pos (by linarith [hc2.2])]
        ext <;> dsimp <;> linarith [hc2.1]
      · rw [if_neg hc2]
        by_cases hc3 : y.1 = -1 ∧ -1 < y.2
        · rw [if_pos hc3]
          have ht_lo : 0 ≤ (5 * 1 - y.2) / 8 := by linarith
          have ht_hi : (5 * 1 - y.2) / 8 < 1 := by linarith
          have hfl : Int.floor ((5 * 1 - y.2) / 8) = 0 :=
            Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
          refine ⟨⟨ht_lo, ht_hi⟩, ?_⟩
          dsimp only [sqPerimParam]
          rw [if_neg hnotle]
          have hdiv : 8 * ((5 * 1 - y.2) / 8) / (8 * 1) = (5 * 1 - y.2) / 8 := by ring
          rw [hdiv, hfl]
          have hu : 8 * ((5 * 1 - y.2) / 8) - 8 * 1 * ((0 : ℤ) : ℝ) = 5 - y.2 := by ring
          rw [hu, if_neg (by linarith), if_neg (by linarith), if_pos (by linarith [hc3.2])]
          ext <;> dsimp <;> linarith [hc3.1]
        · rw [if_neg hc3]
          have hc4 : y.2 = -1 ∧ y.1 < 1 := by
            rcases max_choice (|y.1|) (|y.2|) with hm1 | hm2
            · rw [hm1] at hr1
              rcases eq_or_eq_neg_of_abs_eq hr1 with hy1 | hy1
              · exfalso
                have hy2_eq1 : y.2 = 1 := by
                  by_contra hne
                  exact hc1 ⟨hy1, lt_of_le_of_ne hy2_hi hne⟩
                exact hc2 ⟨hy2_eq1, by linarith⟩
              · have hy2_eqm1 : y.2 = -1 := by
                  by_contra hne
                  exact hc3 ⟨hy1, lt_of_le_of_ne hy2_lo (Ne.symm hne)⟩
                exact ⟨hy2_eqm1, by linarith⟩
            · rw [hm2] at hr1
              rcases eq_or_eq_neg_of_abs_eq hr1 with hy2 | hy2
              · exfalso
                have hy1_eqm1 : y.1 = -1 := by
                  by_contra hne
                  exact hc2 ⟨hy2, lt_of_le_of_ne hy1_lo (Ne.symm hne)⟩
                exact hc3 ⟨hy1_eqm1, by linarith⟩
              · refine ⟨hy2, ?_⟩
                by_contra hnotlt
                have hy1_eq1 : y.1 = 1 := by linarith
                exact hc1 ⟨hy1_eq1, by linarith⟩
          have ht_lo : 0 ≤ (7 * 1 + y.1) / 8 := by linarith
          have ht_hi : (7 * 1 + y.1) / 8 < 1 := by linarith [hc4.2]
          have hfl : Int.floor ((7 * 1 + y.1) / 8) = 0 :=
            Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
          refine ⟨⟨ht_lo, ht_hi⟩, ?_⟩
          dsimp only [sqPerimParam]
          rw [if_neg hnotle]
          have hdiv : 8 * ((7 * 1 + y.1) / 8) / (8 * 1) = (7 * 1 + y.1) / 8 := by ring
          rw [hdiv, hfl]
          have hu : 8 * ((7 * 1 + y.1) / 8) - 8 * 1 * ((0 : ℤ) : ℝ) = 7 + y.1 := by ring
          rw [hu, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
          ext <;> dsimp <;> linarith [hc4.1]
  have hBij_τ : Set.BijOn τ cut2sbSqBdrySet (Set.Ico (0 : ℝ) 1) := by
    refine ⟨fun y hy => (hCoord_param y hy).1, ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ hEq
      calc y₁ = sqPerimParam 1 (8 * τ y₁) := ((hCoord_param y₁ hy₁).2).symm
        _ = sqPerimParam 1 (8 * τ y₂) := by rw [hEq]
        _ = y₂ := (hCoord_param y₂ hy₂).2
    · intro t ht
      refine ⟨sqPerimParam 1 (8 * t), (hParam_coord t).1, ?_⟩
      rw [(hParam_coord t).2]
      have hfl : Int.floor t = 0 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; exact ht.1, by norm_num; exact ht.2⟩
      rw [hfl]
      ring
  have hSqEngine : ∀ {n : ℕ} (v₀ : Fin n → ℝ) (f : ℝ → (Fin n → ℝ)),
      Continuous f →
      (∀ t : ℝ, f (t + 1) = f t) →
      ContinuousOn (cut2sbSqBdryMap f) cut2sbSqBdrySet ∧
      ContinuousOn (cut2sbSqRadCone v₀ f) (closedSquare2 1) ∧
      (∀ t : ℝ, sqPerimParam 1 (8 * t) ∈ cut2sbSqBdrySet) ∧
      (∀ t : ℝ, cut2sbSqBdryMap f (sqPerimParam 1 (8 * t)) = f t) ∧
      (∀ y ∈ cut2sbSqBdrySet, cut2sbSqRadCone v₀ f y = cut2sbSqBdryMap f y) ∧
      (Set.InjOn f (Set.Ico (0 : ℝ) 1) →
        Set.BijOn (cut2sbSqBdryMap f) cut2sbSqBdrySet (f '' Set.Icc (0 : ℝ) 1)) := by
    intro n v₀ f hCont hPer
    have hPerInt : ∀ (m : ℤ) (x : ℝ), f (x + (m : ℝ)) = f x := by
      intro m
      induction m using Int.induction_on with
      | zero => intro x; simp
      | succ k ih =>
          intro x
          calc f (x + (((k : ℤ) + 1 : ℤ) : ℝ))
              = f ((x + (k : ℝ)) + 1) := by push_cast; ring_nf
            _ = f (x + (k : ℝ)) := hPer _
            _ = f x := ih x
      | pred k ih =>
          intro x
          let z : ℤ := -(k : ℤ)
          have hstep : x + (((z - 1 : ℤ)) : ℝ) + 1 = x + (z : ℝ) := by
            push_cast; ring
          calc f (x + (((-(k : ℤ)) - 1 : ℤ) : ℝ))
              = f ((x + (((z - 1 : ℤ)) : ℝ)) + 1) := (hPer _).symm
            _ = f (x + (z : ℝ)) := by rw [hstep]
            _ = f x := ih x
    have hf10 : f 1 = f 0 := by
      have := hPer 0
      simpa using this
    have hEval : ∀ t : ℝ, cut2sbSqBdryMap f (sqPerimParam 1 (8 * t)) = f t := by
      intro t
      change f (τ (sqPerimParam 1 (8 * t))) = f t
      rw [(hParam_coord t).2]
      calc f (t - (Int.floor t : ℝ))
          = f ((t - (Int.floor t : ℝ)) + (Int.floor t : ℝ)) := (hPerInt (Int.floor t) _).symm
        _ = f t := by ring_nf
    have hContBdry : ContinuousOn (cut2sbSqBdryMap f) cut2sbSqBdrySet := by
      let E_side : Set (ℝ × ℝ) := {y | y.1 = 1 ∧ |y.2| ≤ 1}
      let N_side : Set (ℝ × ℝ) := {y | |y.1| ≤ 1 ∧ y.2 = 1}
      let W_side : Set (ℝ × ℝ) := {y | y.1 = -1 ∧ |y.2| ≤ 1}
      let S_side : Set (ℝ × ℝ) := {y | |y.1| ≤ 1 ∧ y.2 = -1}
      have hClE : IsClosed E_side :=
        (isClosed_eq continuous_fst continuous_const).inter
          (isClosed_le continuous_snd.abs continuous_const)
      have hClN : IsClosed N_side :=
        (isClosed_le continuous_fst.abs continuous_const).inter
          (isClosed_eq continuous_snd continuous_const)
      have hClW : IsClosed W_side :=
        (isClosed_eq continuous_fst continuous_const).inter
          (isClosed_le continuous_snd.abs continuous_const)
      have hClS : IsClosed S_side :=
        (isClosed_le continuous_fst.abs continuous_const).inter
          (isClosed_eq continuous_snd continuous_const)
      have hEqE : Set.EqOn (cut2sbSqBdryMap f) (fun y : ℝ × ℝ => f ((1 + y.2) / 8)) E_side := by
        rintro y ⟨hy1, hy2⟩
        have hr1 : max (|y.1|) (|y.2|) = 1 := by
          rw [hy1, abs_of_pos one_pos, max_eq_left_iff]; exact hy2
        dsimp only [cut2sbSqBdryMap, sqPerimCoord]
        rw [hr1, if_neg one_ne_zero]
        by_cases hlt : y.2 < 1
        · rw [if_pos ⟨hy1, hlt⟩]
        · have hy2_eq : y.2 = 1 := le_antisymm (abs_le.mp hy2).2 (not_lt.mp hlt)
          rw [if_neg (by intro h; linarith [h.2]), if_pos ⟨hy2_eq, by linarith⟩]
          congr 1; linarith
      have hEqN : Set.EqOn (cut2sbSqBdryMap f) (fun y : ℝ × ℝ => f ((3 - y.1) / 8)) N_side := by
        rintro y ⟨hy1, hy2⟩
        have hr1 : max (|y.1|) (|y.2|) = 1 := by
          rw [hy2, abs_of_pos one_pos, max_eq_right_iff]; exact hy1
        dsimp only [cut2sbSqBdryMap, sqPerimCoord]
        rw [hr1, if_neg one_ne_zero, if_neg (by intro h; linarith [h.2])]
        by_cases hgt : -1 < y.1
        · rw [if_pos ⟨hy2, hgt⟩]; congr 1; ring
        · have hy1_eq : y.1 = -1 := le_antisymm (not_lt.mp hgt) (abs_le.mp hy1).1
          rw [if_neg (by intro h; linarith [h.2]), if_pos ⟨hy1_eq, by linarith⟩]
          congr 1; linarith
      have hEqW : Set.EqOn (cut2sbSqBdryMap f) (fun y : ℝ × ℝ => f ((5 - y.2) / 8)) W_side := by
        rintro y ⟨hy1, hy2⟩
        have hr1 : max (|y.1|) (|y.2|) = 1 := by
          have habs : |y.1| = 1 := by rw [hy1]; norm_num
          rw [habs, max_eq_left_iff]; exact hy2
        dsimp only [cut2sbSqBdryMap, sqPerimCoord]
        rw [hr1, if_neg one_ne_zero, if_neg (by intro h; linarith [h.1]),
          if_neg (by intro h; linarith [h.2])]
        by_cases hgt : -1 < y.2
        · rw [if_pos ⟨hy1, hgt⟩]; congr 1; ring
        · have hy2_eq : y.2 = -1 := le_antisymm (not_lt.mp hgt) (abs_le.mp hy2).1
          rw [if_neg (by intro h; linarith [h.2])]
          congr 1; linarith
      have hEqS : Set.EqOn (cut2sbSqBdryMap f) (fun y : ℝ × ℝ => f ((7 + y.1) / 8)) S_side := by
        rintro y ⟨hy1, hy2⟩
        have hr1 : max (|y.1|) (|y.2|) = 1 := by
          have habs : |y.2| = 1 := by rw [hy2]; norm_num
          rw [habs, max_eq_right_iff]; exact hy1
        dsimp only [cut2sbSqBdryMap, sqPerimCoord]
        rw [hr1, if_neg one_ne_zero]
        by_cases hy1_eq1 : y.1 = 1
        · rw [if_pos ⟨hy1_eq1, by linarith⟩]
          have h0 : (1 + y.2) / 8 = 0 := by linarith
          have h1 : (7 + y.1) / 8 = 1 := by linarith
          rw [h0, h1, hf10]
        · have hy1_lt1 : y.1 < 1 := lt_of_le_of_ne (abs_le.mp hy1).2 hy1_eq1
          rw [if_neg (by intro h; exact hy1_eq1 h.1),
            if_neg (by intro h; linarith [h.1]),
            if_neg (by intro h; linarith [h.2])]
          congr 1; ring
      have hContE : ContinuousOn (cut2sbSqBdryMap f) E_side :=
        ((hCont.comp ((continuous_const.add continuous_snd).div_const 8)).continuousOn).congr hEqE
      have hContN : ContinuousOn (cut2sbSqBdryMap f) N_side :=
        ((hCont.comp ((continuous_const.sub continuous_fst).div_const 8)).continuousOn).congr hEqN
      have hContW : ContinuousOn (cut2sbSqBdryMap f) W_side :=
        ((hCont.comp ((continuous_const.sub continuous_snd).div_const 8)).continuousOn).congr hEqW
      have hContS : ContinuousOn (cut2sbSqBdryMap f) S_side :=
        ((hCont.comp ((continuous_const.add continuous_fst).div_const 8)).continuousOn).congr hEqS
      have hUnion : cut2sbSqBdrySet = (E_side ∪ N_side) ∪ (W_side ∪ S_side) := by
        ext y
        simp only [cut2sbSqBdrySet, E_side, N_side, W_side, S_side, Set.mem_setOf_eq, Set.mem_union]
        constructor
        · intro hr1
          have hy1 : |y.1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hr1)
          have hy2 : |y.2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hr1)
          rcases max_choice (|y.1|) (|y.2|) with hm1 | hm2
          · rw [hm1] at hr1
            rcases eq_or_eq_neg_of_abs_eq hr1 with h | h
            · exact Or.inl (Or.inl ⟨h, hy2⟩)
            · exact Or.inr (Or.inl ⟨h, hy2⟩)
          · rw [hm2] at hr1
            rcases eq_or_eq_neg_of_abs_eq hr1 with h | h
            · exact Or.inl (Or.inr ⟨hy1, h⟩)
            · exact Or.inr (Or.inr ⟨hy1, h⟩)
        · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
          · rw [h1, abs_of_pos one_pos, max_eq_left_iff]; exact h2
          · rw [h2, abs_of_pos one_pos, max_eq_right_iff]; exact h1
          · have habs : |y.1| = 1 := by rw [h1]; norm_num
            rw [habs, max_eq_left_iff]; exact h2
          · have habs : |y.2| = 1 := by rw [h2]; norm_num
            rw [habs, max_eq_right_iff]; exact h1
      rw [hUnion]
      exact (hContE.union_of_isClosed hContN hClE hClN).union_of_isClosed
        (hContW.union_of_isClosed hContS hClW hClS) (hClE.union hClN) (hClW.union hClS)
    have hConeBdry : ∀ y ∈ cut2sbSqBdrySet, cut2sbSqRadCone v₀ f y = cut2sbSqBdryMap f y := by
      intro y hy
      have hr1 : max (|y.1|) (|y.2|) = 1 := hy
      dsimp only [cut2sbSqRadCone]
      rw [hr1, if_neg one_ne_zero, inv_one, one_smul, sub_self, zero_smul, one_smul, zero_add]
    have hContCone : ContinuousOn (cut2sbSqRadCone v₀ f) (closedSquare2 1) := by
      suffices hGlob : Continuous (cut2sbSqRadCone v₀ f) from hGlob.continuousOn
      rw [continuous_iff_continuousAt]
      obtain ⟨M, hM⟩ := (isCompact_Icc.image ((hCont.sub continuous_const).norm)).bddAbove
      let C : ℝ := max M 0
      have hC_nonneg : 0 ≤ C := le_max_right M 0
      have hBoundBdry : ∀ z ∈ cut2sbSqBdrySet, ‖cut2sbSqBdryMap f z - v₀‖ ≤ C := by
        intro z hz
        have ht_mem : τ z ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(hCoord_param z hz).1.1, le_of_lt (hCoord_param z hz).1.2⟩
        have hleM : ‖f (τ z) - v₀‖ ≤ M := hM ⟨τ z, ht_mem, rfl⟩
        exact le_trans hleM (le_max_left M 0)
      intro y₀
      by_cases hy₀ : y₀ = 0
      · subst hy₀
        have hCone0 : cut2sbSqRadCone v₀ f 0 = v₀ := by
          dsimp only [cut2sbSqRadCone]
          rw [hr_eq_norm, norm_zero, if_pos rfl]
        rw [ContinuousAt, hCone0, tendsto_iff_norm_sub_tendsto_zero]
        have hTendC : Filter.Tendsto (fun y : ℝ × ℝ => C * ‖y‖) (nhds 0) (nhds 0) := by
          have hTend : Filter.Tendsto (fun y : ℝ × ℝ => C * ‖y‖) (nhds 0) (nhds (C * ‖(0 : ℝ × ℝ)‖)) :=
            (continuous_const.mul continuous_norm).continuousAt
          simpa using hTend
        refine squeeze_zero (fun y => norm_nonneg _) (fun y => ?_) hTendC
        · dsimp only [cut2sbSqRadCone]
          rw [hr_eq_norm]
          by_cases hy : ‖y‖ = 0
          · rw [if_pos hy, sub_self, norm_zero, hy, mul_zero]
          · rw [if_neg hy]
            have hvec : (1 - ‖y‖) • v₀ + ‖y‖ • cut2sbSqBdryMap f (‖y‖⁻¹ • y) - v₀ =
                ‖y‖ • (cut2sbSqBdryMap f (‖y‖⁻¹ • y) - v₀) := by
              rw [sub_smul, one_smul, smul_sub]
              abel
            rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y), mul_comm]
            exact mul_le_mul_of_nonneg_right (hBoundBdry _ (hUnit_mem_bdry y hy)) (norm_nonneg y)
      · let U : Set (ℝ × ℝ) := {y | ‖y‖ ≠ 0}
        have hOpenU : IsOpen U := isOpen_ne_fun continuous_norm continuous_const
        have hy₀U : y₀ ∈ U := norm_ne_zero_iff.mpr hy₀
        let proj : ℝ × ℝ → ℝ × ℝ := fun y => ‖y‖⁻¹ • y
        have hContProj : ContinuousOn proj U :=
          (continuous_norm.continuousOn.inv₀ (fun y hy => hy)).smul continuousOn_id
        have hMapsProj : Set.MapsTo proj U cut2sbSqBdrySet := fun y hy => hUnit_mem_bdry y hy
        let F_nz : ℝ × ℝ → (Fin n → ℝ) :=
          fun y => (1 - ‖y‖) • v₀ + ‖y‖ • cut2sbSqBdryMap f (proj y)
        have hContFnz : ContinuousOn F_nz U :=
          ((continuousOn_const.sub continuous_norm.continuousOn).smul continuousOn_const).add
            (continuous_norm.continuousOn.smul (hContBdry.comp hContProj hMapsProj))
        have hEqU : Set.EqOn (cut2sbSqRadCone v₀ f) F_nz U := by
          intro y hy
          dsimp only [F_nz, proj, cut2sbSqRadCone]
          rw [hr_eq_norm, if_neg hy]
        exact (hContFnz.congr hEqU).continuousAt (hOpenU.mem_nhds hy₀U)
    have hBijBdry : Set.InjOn f (Set.Ico (0 : ℝ) 1) →
        Set.BijOn (cut2sbSqBdryMap f) cut2sbSqBdrySet (f '' Set.Icc (0 : ℝ) 1) := by
      intro hInj
      have hBij1 : Set.BijOn (f ∘ τ) cut2sbSqBdrySet (f '' Set.Ico (0 : ℝ) 1) :=
        Set.BijOn.comp hInj.bijOn_image hBij_τ
      have hImgEq : f '' Set.Ico (0 : ℝ) 1 = f '' Set.Icc (0 : ℝ) 1 := by
        ext w
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          rcases lt_or_eq_of_le ht.2 with hlt | rfl
          · exact ⟨t, ⟨ht.1, hlt⟩, rfl⟩
          · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, hf10.symm⟩
      rw [← hImgEq]
      exact hBij1
    exact ⟨hContBdry, hContCone, fun t => (hParam_coord t).1, hEval, hConeBdry, hBijBdry⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n v₀ f hCont hPer
    obtain ⟨hc1, hc2, _, hc4, hc5, hc6⟩ := hSqEngine v₀ f hCont hPer
    exact ⟨hc1, hc2, hc4, hc5, hc6⟩
  · intro g_bdry hContG hBijG
    let G : ℝ × ℝ → ℝ × ℝ := cut2sbAlexSqCone g_bdry
    have hGBdry : ∀ y ∈ cut2sbSqBdrySet, G y = g_bdry y := by
      intro y hy
      have hr1 : max (|y.1|) (|y.2|) = 1 := hy
      dsimp only [G, cut2sbAlexSqCone]
      rw [hr1, if_neg one_ne_zero, inv_one, one_smul, one_smul]
    have hGNorm : ∀ y : ℝ × ℝ, ‖G y‖ = ‖y‖ := by
      intro y
      dsimp only [G, cut2sbAlexSqCone]
      rw [hr_eq_norm]
      by_cases hy : ‖y‖ = 0
      · rw [if_pos hy, hy]; exact norm_zero
      · rw [if_neg hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)]
        have hgz : g_bdry (‖y‖⁻¹ • y) ∈ cut2sbSqBdrySet := hBijG.mapsTo (hUnit_mem_bdry y hy)
        rw [(hBdry_iff_norm _).mp hgz, mul_one]
    have hContAlex : ContinuousOn G (closedSquare2 1) := by
      suffices hGlob : Continuous G from hGlob.continuousOn
      rw [continuous_iff_continuousAt]
      intro y₀
      by_cases hy₀ : y₀ = 0
      · subst hy₀
        have hG0 : G 0 = 0 := by
          dsimp only [G, cut2sbAlexSqCone]
          rw [hr_eq_norm, norm_zero, if_pos rfl]
          rfl
        rw [ContinuousAt, hG0, tendsto_iff_norm_sub_tendsto_zero]
        have hEqNorm : (fun y : ℝ × ℝ => ‖G y - 0‖) = (fun y : ℝ × ℝ => ‖y‖) := by
          ext y; rw [sub_zero, hGNorm]
        rw [hEqNorm]
        have hTend : Filter.Tendsto (fun y : ℝ × ℝ => ‖y‖) (nhds 0) (nhds ‖(0 : ℝ × ℝ)‖) :=
          continuous_norm.continuousAt
        simpa using hTend
      · let U : Set (ℝ × ℝ) := {y | ‖y‖ ≠ 0}
        have hOpenU : IsOpen U := isOpen_ne_fun continuous_norm continuous_const
        have hy₀U : y₀ ∈ U := norm_ne_zero_iff.mpr hy₀
        let proj : ℝ × ℝ → ℝ × ℝ := fun y => ‖y‖⁻¹ • y
        have hContProj : ContinuousOn proj U :=
          (continuous_norm.continuousOn.inv₀ (fun y hy => hy)).smul continuousOn_id
        have hMapsProj : Set.MapsTo proj U cut2sbSqBdrySet := fun y hy => hUnit_mem_bdry y hy
        have hContGnz : ContinuousOn (fun y : ℝ × ℝ => ‖y‖ • g_bdry (proj y)) U :=
          continuous_norm.continuousOn.smul (hContG.comp hContProj hMapsProj)
        have hEqU : Set.EqOn G (fun y : ℝ × ℝ => ‖y‖ • g_bdry (proj y)) U := by
          intro y hy
          dsimp only [G, cut2sbAlexSqCone, proj]
          rw [hr_eq_norm, if_neg hy]
        exact (hContGnz.congr hEqU).continuousAt (hOpenU.mem_nhds hy₀U)
    have hBijAlex : Set.BijOn G (closedSquare2 1) (closedSquare2 1) := by
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        rw [hSq_iff_norm, hGNorm]
        exact (hSq_iff_norm y).mp hy
      · intro y₁ _ y₂ _ hEq
        have hr_eq : ‖y₁‖ = ‖y₂‖ := by rw [← hGNorm y₁, hEq, hGNorm y₂]
        by_cases hr0 : ‖y₁‖ = 0
        · have hy₁0 : y₁ = 0 := norm_eq_zero.mp hr0
          have hy₂0 : y₂ = 0 := norm_eq_zero.mp (hr_eq.symm.trans hr0)
          rw [hy₁0, hy₂0]
        · have hr2_ne : ‖y₂‖ ≠ 0 := hr_eq ▸ hr0
          have hEqG : ‖y₁‖ • g_bdry (‖y₁‖⁻¹ • y₁) = ‖y₁‖ • g_bdry (‖y₂‖⁻¹ • y₂) := by
            have h1 : G y₁ = ‖y₁‖ • g_bdry (‖y₁‖⁻¹ • y₁) := by
              dsimp only [G, cut2sbAlexSqCone]; rw [hr_eq_norm, if_neg hr0]
            have h2 : G y₂ = ‖y₁‖ • g_bdry (‖y₂‖⁻¹ • y₂) := by
              dsimp only [G, cut2sbAlexSqCone]; rw [hr_eq_norm, if_neg hr2_ne, ← hr_eq]
            rw [← h1, ← h2, hEq]
          have hg_eq : g_bdry (‖y₁‖⁻¹ • y₁) = g_bdry (‖y₂‖⁻¹ • y₂) := by
            calc g_bdry (‖y₁‖⁻¹ • y₁)
                = ‖y₁‖⁻¹ • (‖y₁‖ • g_bdry (‖y₁‖⁻¹ • y₁)) := by
                    rw [smul_smul, inv_mul_cancel₀ hr0, one_smul]
              _ = ‖y₁‖⁻¹ • (‖y₁‖ • g_bdry (‖y₂‖⁻¹ • y₂)) := by rw [hEqG]
              _ = g_bdry (‖y₂‖⁻¹ • y₂) := by
                    rw [smul_smul, inv_mul_cancel₀ hr0, one_smul]
          have hproj_eq : ‖y₁‖⁻¹ • y₁ = ‖y₂‖⁻¹ • y₂ :=
            hBijG.injOn (hUnit_mem_bdry y₁ hr0) (hUnit_mem_bdry y₂ hr2_ne) hg_eq
          calc y₁ = ‖y₁‖ • (‖y₁‖⁻¹ • y₁) := by rw [smul_smul, mul_inv_cancel₀ hr0, one_smul]
            _ = ‖y₂‖ • (‖y₂‖⁻¹ • y₂) := by rw [hproj_eq, hr_eq]
            _ = y₂ := by rw [smul_smul, mul_inv_cancel₀ hr2_ne, one_smul]
      · intro w hw
        have hr_le : ‖w‖ ≤ 1 := (hSq_iff_norm w).mp hw
        by_cases hr0 : ‖w‖ = 0
        · have hw0 : w = 0 := norm_eq_zero.mp hr0
          refine ⟨0, (hSq_iff_norm 0).mpr (by simp), ?_⟩
          rw [hw0]
          dsimp only [G, cut2sbAlexSqCone]
          rw [hr_eq_norm, norm_zero, if_pos rfl]
          rfl
        · obtain ⟨z, hz_bdry, hgz⟩ := hBijG.surjOn (hUnit_mem_bdry w hr0)
          have hz_norm : ‖z‖ = 1 := (hBdry_iff_norm z).mp hz_bdry
          let y : ℝ × ℝ := ‖w‖ • z
          have hy_norm : ‖y‖ = ‖w‖ := by
            dsimp only [y]
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w), hz_norm, mul_one]
          refine ⟨y, (hSq_iff_norm y).mpr (hy_norm.trans_le hr_le), ?_⟩
          dsimp only [G, cut2sbAlexSqCone]
          rw [hr_eq_norm, hy_norm, if_neg hr0]
          have hy_proj : ‖w‖⁻¹ • y = z := by
            dsimp only [y]
            rw [smul_smul, inv_mul_cancel₀ hr0, one_smul]
          rw [hy_proj, hgz, smul_smul, mul_inv_cancel₀ hr0, one_smul]
    exact ⟨hContAlex, hBijAlex, hGBdry⟩
  · have hFlatPair_len : ∀ {α β : Type} (a b : α → β) (xs : List α),
        (xs.flatMap (fun x => [a x, b x])).length = 2 * xs.length := by
      intro α β a b xs
      induction xs with
      | nil => rfl
      | cons x xs' ih =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
          omega
    have hFlatPair_get : ∀ {α β : Type} (a b : α → β) (xs : List α) (i : ℕ) (hi : i < xs.length),
        (xs.flatMap (fun x => [a x, b x]))[2 * i]'(by have := hFlatPair_len a b xs; omega) = a (xs[i]'hi) ∧
        (xs.flatMap (fun x => [a x, b x]))[2 * i + 1]'(by have := hFlatPair_len a b xs; omega) = b (xs[i]'hi) := by
      intro α β a b xs
      induction xs with
      | nil => intro i hi; exact absurd hi (Nat.not_lt_zero i)
      | cons x xs' ih =>
          intro i hi
          cases i with
          | zero => simp [List.flatMap_cons]
          | succ j =>
              have hj : j < xs'.length := Nat.lt_of_succ_lt_succ hi
              obtain ⟨ih0, ih1⟩ := ih j hj
              simp only [List.flatMap_cons, List.cons_append, List.nil_append]
              refine ⟨?_, ?_⟩
              · have hidx : 2 * (j + 1) = (2 * j) + 1 + 1 := by omega
                simpa only [hidx, List.getElem_cons_succ] using ih0
              · have hidx : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by omega
                simpa only [hidx, List.getElem_cons_succ] using ih1
    have hVecLoop_per : ∀ {n : ℕ} (pts : List (Fin n → ℝ)) (t : ℝ),
        cut2sbVecLoop pts (t + 1) = cut2sbVecLoop pts t := by
      intro n pts t
      have hfrac : t + 1 - (Int.floor (t + 1) : ℝ) = t - (Int.floor t : ℝ) := by
        rw [Int.floor_add_one]
        push_cast
        ring
      unfold cut2sbVecLoop
      simp only [hfrac]
    have hVecLoop_per_int : ∀ {n : ℕ} (pts : List (Fin n → ℝ)) (z : ℤ) (t : ℝ),
        cut2sbVecLoop pts (t + (z : ℝ)) = cut2sbVecLoop pts t := by
      intro n pts z
      induction z using Int.induction_on with
      | zero => intro t; simp
      | succ k ih =>
          intro t
          calc cut2sbVecLoop pts (t + (((k : ℤ) + 1 : ℤ) : ℝ))
              = cut2sbVecLoop pts ((t + (k : ℝ)) + 1) := by congr 1; push_cast; ring
            _ = cut2sbVecLoop pts (t + (k : ℝ)) := hVecLoop_per pts _
            _ = cut2sbVecLoop pts t := ih t
      | pred k ih =>
          intro t
          let z : ℤ := -(k : ℤ)
          have hstep : t + (((z - 1 : ℤ)) : ℝ) + 1 = t + (z : ℝ) := by
            push_cast; ring
          calc cut2sbVecLoop pts (t + (((-(k : ℤ)) - 1 : ℤ) : ℝ))
              = cut2sbVecLoop pts ((t + (((z - 1 : ℤ)) : ℝ)) + 1) := (hVecLoop_per pts _).symm
            _ = cut2sbVecLoop pts (t + (z : ℝ)) := by rw [hstep]
            _ = cut2sbVecLoop pts t := ih t
    have hVecLoop_seg : ∀ {n : ℕ} (pts : List (Fin n → ℝ)) (hM : 0 < pts.length)
        (m : ℕ) (hm : m < pts.length) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1),
        cut2sbVecLoop pts (((m : ℝ) + α) / (pts.length : ℝ)) =
          (1 - α) • (pts[m]'hm) + α • (pts[(m + 1) % pts.length]'(Nat.mod_lt _ hM)) := by
      intro n pts hM m hm α ⟨hα0, hα1⟩
      have hM_ne : pts.length ≠ 0 := Nat.ne_of_gt hM
      have hM_rpos : (0 : ℝ) < (pts.length : ℝ) := Nat.cast_pos.mpr hM
      have hM_rne : (pts.length : ℝ) ≠ 0 := ne_of_gt hM_rpos
      have hm_le : (m : ℝ) + 1 ≤ (pts.length : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hm)
      rcases lt_or_eq_of_le hα1 with hα_lt | rfl
      · have ht0 : 0 ≤ ((m : ℝ) + α) / (pts.length : ℝ) :=
          div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) (le_of_lt hM_rpos)
        have ht1 : ((m : ℝ) + α) / (pts.length : ℝ) < 1 := (div_lt_one hM_rpos).mpr (by linarith)
        have hfl_t : Int.floor (((m : ℝ) + α) / (pts.length : ℝ)) = 0 :=
          Int.floor_eq_iff.mpr ⟨by norm_num; exact ht0, by norm_num; exact ht1⟩
        have hs_eq : (pts.length : ℝ) *
            (((m : ℝ) + α) / (pts.length : ℝ) - (Int.floor (((m : ℝ) + α) / (pts.length : ℝ)) : ℝ)) =
            (m : ℝ) + α := by
          rw [hfl_t]
          simp only [Int.cast_zero, sub_zero]
          exact mul_div_cancel₀ _ hM_rne
        have hfl_s : Int.floor ((m : ℝ) + α) = (m : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have htoNat : (Int.floor ((m : ℝ) + α)).toNat = m := by
          rw [hfl_s, Int.toNat_natCast]
        have hk_eq : min (pts.length - 1) (Int.floor ((m : ℝ) + α)).toNat = m := by
          rw [htoNat]
          exact Nat.min_eq_right (Nat.le_sub_one_of_lt hm)
        simp only [cut2sbVecLoop, hM_ne, ↓reduceDIte, hs_eq, hk_eq]
        have hα_sub : (m : ℝ) + α - (m : ℝ) = α := by ring
        simp only [hα_sub]
      · by_cases hm1_lt : m + 1 < pts.length
        · have hm1_r : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
          have ht0 : 0 ≤ ((m : ℝ) + 1) / (pts.length : ℝ) :=
            div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) (le_of_lt hM_rpos)
          have ht1 : ((m : ℝ) + 1) / (pts.length : ℝ) < 1 := by
            rw [hm1_r]
            exact (div_lt_one hM_rpos).mpr (Nat.cast_lt.mpr hm1_lt)
          have hfl_t : Int.floor (((m : ℝ) + 1) / (pts.length : ℝ)) = 0 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; exact ht0, by norm_num; exact ht1⟩
          have hs_eq : (pts.length : ℝ) *
              (((m : ℝ) + 1) / (pts.length : ℝ) - (Int.floor (((m : ℝ) + 1) / (pts.length : ℝ)) : ℝ)) =
              ((m + 1 : ℕ) : ℝ) := by
            rw [hfl_t, hm1_r]
            simp only [Int.cast_zero, sub_zero]
            exact mul_div_cancel₀ _ hM_rne
          have hfl_s : Int.floor (((m + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℤ) := Int.floor_natCast (m + 1)
          have htoNat : (Int.floor (((m + 1 : ℕ) : ℝ))).toNat = m + 1 := by
            rw [hfl_s, Int.toNat_natCast]
          have hk_eq : min (pts.length - 1) (Int.floor (((m + 1 : ℕ) : ℝ))).toNat = m + 1 := by
            rw [htoNat]
            exact Nat.min_eq_right (Nat.le_sub_one_of_lt hm1_lt)
          have hmod : (m + 1) % pts.length = m + 1 := Nat.mod_eq_of_lt hm1_lt
          simp only [cut2sbVecLoop, hM_ne, ↓reduceDIte, hs_eq, hk_eq, sub_self, sub_zero,
            one_smul, zero_smul, add_zero, zero_add]
          congr 1
          exact hmod.symm
        · have hm1_eq : m + 1 = pts.length := by omega
          have hm1_r : (m : ℝ) + 1 = (pts.length : ℝ) := by exact_mod_cast hm1_eq
          have ht_eq : ((m : ℝ) + 1) / (pts.length : ℝ) = 1 := by rw [hm1_r, div_self hM_rne]
          have hmod : (m + 1) % pts.length = 0 := by rw [hm1_eq, Nat.mod_self]
          simp only [cut2sbVecLoop, hM_ne, ↓reduceDIte, ht_eq, Int.floor_one, Int.cast_one, sub_self,
            mul_zero, Int.floor_zero, Int.toNat_zero, Nat.min_zero, Nat.cast_zero, sub_zero,
            one_smul, zero_smul, add_zero, zero_add]
          congr 1
          exact hmod.symm
    have hVecLoop_cont : ∀ {n : ℕ} (pts : List (Fin n → ℝ)), 0 < pts.length →
        Continuous (cut2sbVecLoop pts) := by
      intro n pts hM
      let M : ℕ := pts.length
      have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hM_rne : (M : ℝ) ≠ 0 := ne_of_gt hM_rpos
      let I_of : Fin M → Set ℝ := fun m =>
        Set.Icc ((m.val : ℝ) / (M : ℝ)) (((m.val : ℝ) + 1) / (M : ℝ))
      have hUnion_Icc : (⋃ m : Fin M, I_of m) = Set.Icc (0 : ℝ) 1 := by
        ext t
        simp only [Set.mem_iUnion, I_of, Set.mem_Icc]
        constructor
        · rintro ⟨m, hlo, hhi⟩
          refine ⟨le_trans (div_nonneg (Nat.cast_nonneg m.val) (le_of_lt hM_rpos)) hlo, ?_⟩
          have hm_le : (m.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt m.isLt)
          exact le_trans hhi ((div_le_one hM_rpos).mpr hm_le)
        · rintro ⟨ht0, ht1⟩
          rcases eq_or_lt_of_le ht1 with rfl | ht_lt
          · refine ⟨⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩, ?_, ?_⟩
            · have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.sub_le M 1)
              exact (div_le_one hM_rpos).mpr this
            · have : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hM)
              rw [this, div_self hM_rne]
          · let s : ℝ := (M : ℝ) * t
            have hs0 : 0 ≤ s := mul_nonneg (le_of_lt hM_rpos) ht0
            have hsM : s < (M : ℝ) := by dsimp [s]; nlinarith
            let m_nat : ℕ := (Int.floor s).toNat
            have hfl_nn : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
            have hm_z : (m_nat : ℤ) = Int.floor s := Int.toNat_of_nonneg hfl_nn
            have hm_r : (m_nat : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hm_z
            have hm_le_s : (m_nat : ℝ) ≤ s := by rw [hm_r]; exact Int.floor_le s
            have hs_lt_m1 : s < (m_nat : ℝ) + 1 := by rw [hm_r]; exact Int.lt_floor_add_one s
            have hm_lt : m_nat < M := by
              have : (m_nat : ℝ) < (M : ℝ) := lt_of_le_of_lt hm_le_s hsM
              exact Nat.cast_lt.mp this
            refine ⟨⟨m_nat, hm_lt⟩, ?_, ?_⟩
            · rw [div_le_iff₀ hM_rpos, mul_comm]; exact hm_le_s
            · rw [le_div_iff₀ hM_rpos, mul_comm]; exact le_of_lt hs_lt_m1
      have hCont_Icc01 : ContinuousOn (cut2sbVecLoop pts) (Set.Icc (0 : ℝ) 1) := by
        rw [← hUnion_Icc]
        refine (locallyFinite_of_finite I_of).continuousOn_iUnion (fun m => isClosed_Icc) (fun m => ?_)
        let aff_m : ℝ → (Fin n → ℝ) := fun t =>
          (1 - ((M : ℝ) * t - (m.val : ℝ))) • (pts[m.val]'m.isLt) +
            ((M : ℝ) * t - (m.val : ℝ)) • (pts[(m.val + 1) % M]'(Nat.mod_lt _ hM))
        have hCont_aff : Continuous aff_m :=
          ((continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const)).smul
            continuous_const).add
            (((continuous_const.mul continuous_id).sub continuous_const).smul continuous_const)
        refine hCont_aff.continuousOn.congr (fun t ht => ?_)
        obtain ⟨hlo, hhi⟩ := ht
        let α : ℝ := (M : ℝ) * t - (m.val : ℝ)
        have hα0 : 0 ≤ α := by
          have := (div_le_iff₀ hM_rpos).mp hlo
          dsimp only [α]; linarith
        have hα1 : α ≤ 1 := by
          have := (le_div_iff₀ hM_rpos).mp hhi
          dsimp only [α]; linarith
        have ht_eq : t = ((m.val : ℝ) + α) / (M : ℝ) := by
          dsimp only [α]; field_simp [hM_rne]; ring
        have hL_eq : cut2sbVecLoop pts t =
            (1 - α) • (pts[m.val]'m.isLt) +
              α • (pts[(m.val + 1) % M]'(Nat.mod_lt _ hM)) := by
          conv_lhs => rw [ht_eq]
          exact hVecLoop_seg pts hM m.val m.isLt α ⟨hα0, hα1⟩
        rw [hL_eq]
      have hCont_Icc12 : ContinuousOn (cut2sbVecLoop pts) (Set.Icc (1 : ℝ) 2) := by
        have hSub : ContinuousOn (fun t : ℝ => cut2sbVecLoop pts (t - 1)) (Set.Icc (1 : ℝ) 2) :=
          hCont_Icc01.comp (continuous_id.sub continuous_const).continuousOn
            (fun t ⟨ht1, ht2⟩ => ⟨by linarith, by linarith⟩)
        refine hSub.congr (fun t _ => ?_)
        calc cut2sbVecLoop pts t
            = cut2sbVecLoop pts ((t - 1) + 1) := by congr 1; ring
          _ = cut2sbVecLoop pts (t - 1) := hVecLoop_per pts (t - 1)
      have hUnion02 : Set.Icc (0 : ℝ) 2 = Set.Icc (0 : ℝ) 1 ∪ Set.Icc (1 : ℝ) 2 := by
        ext t
        simp only [Set.mem_Icc, Set.mem_union]
        constructor
        · intro ⟨h0, h2⟩
          by_cases h1 : t ≤ 1
          · exact Or.inl ⟨h0, h1⟩
          · exact Or.inr ⟨le_of_not_ge h1, h2⟩
        · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
      have hCont_Icc02 : ContinuousOn (cut2sbVecLoop pts) (Set.Icc (0 : ℝ) 2) := by
        rw [hUnion02]
        exact hCont_Icc01.union_of_isClosed hCont_Icc12 isClosed_Icc isClosed_Icc
      rw [continuous_iff_continuousAt]
      intro t₀
      let z : ℤ := Int.floor (t₀ - 1 / 2)
      have hz_le : (z : ℝ) ≤ t₀ - 1 / 2 := Int.floor_le (t₀ - 1 / 2)
      have hz_gt : t₀ - 1 / 2 < (z : ℝ) + 1 := Int.lt_floor_add_one (t₀ - 1 / 2)
      let V : Set ℝ := Set.Ioo (z : ℝ) ((z : ℝ) + 2)
      have ht₀_V : t₀ ∈ V := ⟨by linarith, by linarith⟩
      have hCont_shift : ContinuousOn (fun t : ℝ => cut2sbVecLoop pts (t - (z : ℝ))) V :=
        hCont_Icc02.comp (continuous_id.sub continuous_const).continuousOn
          (fun t ⟨hlo, hhi⟩ => ⟨by linarith, by linarith⟩)
      have hEqV : Set.EqOn (cut2sbVecLoop pts) (fun t : ℝ => cut2sbVecLoop pts (t - (z : ℝ))) V := by
        intro t _
        dsimp only
        calc cut2sbVecLoop pts t
            = cut2sbVecLoop pts ((t - (z : ℝ)) + (z : ℝ)) := by congr 1; ring
          _ = cut2sbVecLoop pts (t - (z : ℝ)) := hVecLoop_per_int pts z _
      exact (hCont_shift.congr hEqV).continuousAt (isOpen_Ioo.mem_nhds ht₀_V)
    intro S usOf hSurf hUs
    obtain ⟨hTris_ne, _, hCard3, hVertInTri, _⟩ := hSurf
    obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil S.tris hTris_ne
    have hSn3 : 3 ≤ S.n := by
      have hc := hCard3 f₀ hf₀
      have hle := Finset.card_le_univ (pbtcTriFinset f₀)
      simp only [Fintype.card_fin] at hle
      omega
    have hUniv_ne : (Finset.univ : Finset (Fin S.n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hErase_ne : ∀ u : Fin S.n, ((Finset.univ : Finset (Fin S.n)).erase u).Nonempty := by
      intro u
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hCarrier_union : S.carrier = ⋃ u : Fin S.n, cut2sbDualStar S u := by
      ext q
      simp only [Set.mem_iUnion, cut2sbDualStar, Set.mem_setOf_eq]
      constructor
      · intro hq
        obtain ⟨u, _, hmax⟩ := Finset.exists_max_image Finset.univ q hUniv_ne
        exact ⟨u, hq, fun v => hmax v (Finset.mem_univ v)⟩
      · rintro ⟨u, hq, _⟩
        exact hq
    have hComp_carr : IsCompact S.carrier := by
      let box : Set (Fin S.n → ℝ) := Set.univ.pi (fun _ : Fin S.n => Set.Icc (0 : ℝ) 1)
      have hComp_box : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
      have hComp_simp : ∀ s : Finset (Fin S.n), IsCompact (zhSimplexCarrier S.n s) := by
        intro s
        have hCl : IsClosed (zhSimplexCarrier S.n s) := by
          have hEq : zhSimplexCarrier S.n s =
              (⋂ i : Fin S.n, {w : Fin S.n → ℝ | 0 ≤ w i}) ∩
              ({w : Fin S.n → ℝ | ∑ i : Fin S.n, w i = 1} ∩
                (⋂ i : Fin S.n, ⋂ (_ : i ∉ s), {w : Fin S.n → ℝ | w i = 0})) := by
            ext w; simp [zhSimplexCarrier]
          rw [hEq]
          exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
            ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
              continuous_const).inter
              (isClosed_iInter fun i => isClosed_iInter fun _ =>
                isClosed_eq (continuous_apply i) continuous_const))
        refine IsCompact.of_isClosed_subset hComp_box hCl ?_
        intro w ⟨hw0, hwsum, _⟩ i _
        exact ⟨hw0 i, (Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)).trans_eq hwsum⟩
      have hEq : S.carrier = ⋃ f ∈ S.tris.toFinset, zhSimplexCarrier S.n (pbtcTriFinset f) := by
        ext w; simp [PBTCCombSurf2.carrier]
      rw [hEq]
      exact S.tris.toFinset.isCompact_biUnion (fun f _ => hComp_simp (pbtcTriFinset f))
    refine ⟨hCarrier_union, fun u => ?_⟩
    have hne : ((Finset.univ : Finset (Fin S.n)).erase u).Nonempty := hErase_ne u
    let S_other : Finset (Fin S.n) := (Finset.univ : Finset (Fin S.n)).erase u
    have hRho_eq : ∀ q : Fin S.n → ℝ,
        cut2sbDualRho S u q = 1 - q u + S_other.sup' hne (fun v => q v) :=
      fun q => dif_pos hne
    have hComp_star : IsCompact (cut2sbDualStar S u) := by
      have hEq : cut2sbDualStar S u = S.carrier ∩ (⋂ v : Fin S.n, {q : Fin S.n → ℝ | q v ≤ q u}) := by
        ext q; simp [cut2sbDualStar]
      rw [hEq]
      exact hComp_carr.inter_right
        (isClosed_iInter fun v => isClosed_le (continuous_apply v) (continuous_apply u))
    have hCont_rho : Continuous (cut2sbDualRho S u) := by
      have hfn : cut2sbDualRho S u =
          fun q : Fin S.n → ℝ => (1 - q u) + S_other.sup' hne (fun v => q v) := funext hRho_eq
      rw [hfn]
      exact (continuous_const.sub (continuous_apply u)).add
        (Continuous.finset_sup'_apply hne fun v _ => continuous_apply v)
    have hSup_scale : ∀ (c : ℝ) (g : Fin S.n → ℝ), 0 ≤ c →
        S_other.sup' hne (fun v => c * g v) = c * S_other.sup' hne g := by
      intro c g hc
      apply le_antisymm
      · exact Finset.sup'_le hne _ (fun v hv =>
          mul_le_mul_of_nonneg_left (Finset.le_sup' g hv) hc)
      · obtain ⟨v₀, hv₀, hsup⟩ := Finset.exists_mem_eq_sup' hne g
        rw [hsup]
        exact Finset.le_sup' (fun v => c * g v) hv₀
    let e_u : Fin S.n → ℝ := Pi.single u (1 : ℝ)
    have hSum_eu : ∑ i : Fin S.n, e_u i = 1 := by
      rw [Finset.sum_eq_single u]
      · simp [e_u]
      · intro b _ hb; simp [e_u, hb]
      · intro h_abs; exact absurd (Finset.mem_univ u) h_abs
    have hStar_pos : ∀ q ∈ cut2sbDualStar S u, 0 < q u := by
      intro q ⟨⟨f, _, hw0, hwsum, _⟩, hle⟩
      by_contra hnotpos
      have hzero : ∀ i : Fin S.n, q i = 0 :=
        fun i => le_antisymm ((hle i).trans (not_lt.mp hnotpos)) (hw0 i)
      have hsum0 : ∑ i : Fin S.n, q i = 0 := Finset.sum_eq_zero (fun i _ => hzero i)
      linarith
    have hRho_char : ∀ q ∈ cut2sbDualStar S u,
        cut2sbDualRho S u q ∈ Set.Icc (0 : ℝ) 1 ∧
        (cut2sbDualRho S u q = 0 ↔ q = Pi.single u 1) ∧
        (cut2sbDualRho S u q = 1 ↔ q ∈ cut2sbDualBdry S u) := by
      intro q hq
      rcases hq with ⟨⟨f, hf_mem, hw0, hwsum, hw_supp⟩, hle⟩
      have hqu_le1 : q u ≤ 1 :=
        (Finset.single_le_sum (fun i _ => hw0 i) (Finset.mem_univ u)).trans_eq hwsum
      obtain ⟨v₀, hv₀⟩ := hErase_ne u
      have hM_nn : 0 ≤ S_other.sup' hne (fun v => q v) :=
        le_trans (hw0 v₀) (Finset.le_sup' (fun v => q v) hv₀)
      have hM_le : S_other.sup' hne (fun v => q v) ≤ q u :=
        Finset.sup'_le hne _ (fun v _ => hle v)
      rw [hRho_eq q]
      refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
      · constructor
        · intro h0
          have hqu1 : q u = 1 := by linarith
          have hM0 : S_other.sup' hne (fun v => q v) = 0 := by linarith
          ext v
          by_cases hvu : v = u
          · subst hvu; simp [hqu1]
          · have hv_mem : v ∈ S_other := Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
            have hqv_le : q v ≤ 0 := (Finset.le_sup' (fun x => q x) hv_mem).trans_eq hM0
            have hsingle0 : (Pi.single u (1 : ℝ) : Fin S.n → ℝ) v = 0 := by
              simp [hvu]
            rw [hsingle0]
            exact le_antisymm hqv_le (hw0 v)
        · rintro rfl
          have hM0 : S_other.sup' hne (fun v => (Pi.single u (1 : ℝ) : Fin S.n → ℝ) v) = 0 := by
            apply le_antisymm
            · exact Finset.sup'_le hne _ (fun v hv => by
                have hne_vu : v ≠ u := (Finset.mem_erase.mp hv).1
                simp [hne_vu])
            · have hv₀_ne : v₀ ≠ u := (Finset.mem_erase.mp hv₀).1
              have h0v : (Pi.single u (1 : ℝ) : Fin S.n → ℝ) v₀ = 0 := by
                simp [hv₀_ne]
              calc (0 : ℝ) = (Pi.single u (1 : ℝ) : Fin S.n → ℝ) v₀ := h0v.symm
                _ ≤ _ := Finset.le_sup' (fun v => (Pi.single u (1 : ℝ) : Fin S.n → ℝ) v) hv₀
          simp [hM0]
      · constructor
        · intro h1
          have hMeq : S_other.sup' hne (fun v => q v) = q u := by linarith
          obtain ⟨v, hv_mem, hv_eq⟩ := Finset.exists_mem_eq_sup' hne (fun x => q x)
          exact ⟨⟨⟨f, hf_mem, hw0, hwsum, hw_supp⟩, hle⟩,
            v, (Finset.mem_erase.mp hv_mem).1, hv_eq.symm.trans hMeq⟩
        · rintro ⟨_, v, hvu, hqv⟩
          have hv_mem : v ∈ S_other := Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
          have hge : q u ≤ S_other.sup' hne (fun x => q x) := by
            rw [← hqv]
            exact Finset.le_sup' (fun x => q x) hv_mem
          linarith
    have hRay_out : ∀ q ∈ cut2sbDualStar S u, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        cut2sbDualRho S u q ≤ r →
        e_u + r⁻¹ • (q - e_u) ∈ cut2sbDualStar S u ∧
        cut2sbDualRho S u (e_u + r⁻¹ • (q - e_u)) = r⁻¹ * cut2sbDualRho S u q := by
      intro q hq r ⟨hr_pos, hr_le1⟩ hrho_le
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hrinv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
      have hqu_pos : 0 < q u := hStar_pos q hq
      rcases hq with ⟨⟨f, hf_mem, hw0, hwsum, hw_supp⟩, hle⟩
      have hu_in_f : u ∈ pbtcTriFinset f := by
        by_contra hnot
        linarith [hw_supp u hnot]
      obtain ⟨v₀, hv₀⟩ := hErase_ne u
      have hM_nn : 0 ≤ S_other.sup' hne (fun v => q v) :=
        le_trans (hw0 v₀) (Finset.le_sup' (fun v => q v) hv₀)
      rw [hRho_eq q] at hrho_le
      let q' : Fin S.n → ℝ := e_u + r⁻¹ • (q - e_u)
      have hq'_u : q' u = 1 - r⁻¹ * (1 - q u) := by
        dsimp [q', e_u]; simp; ring
      have hq'_other : ∀ v : Fin S.n, v ≠ u → q' v = r⁻¹ * q v := by
        intro v hvu
        dsimp [q', e_u]
        simp [Pi.single_eq_of_ne hvu]
      have hq'_star : q' ∈ cut2sbDualStar S u := by
        refine ⟨⟨f, hf_mem, ?_, ?_, ?_⟩, ?_⟩
        · intro i
          by_cases hiu : i = u
          · subst hiu
            rw [hq'_u]
            have h1 : 1 - q i ≤ r := by linarith
            have h2 : r⁻¹ * (1 - q i) ≤ r⁻¹ * r :=
              mul_le_mul_of_nonneg_left h1 (le_of_lt hrinv_pos)
            rw [inv_mul_cancel₀ hr_ne] at h2
            linarith
          · rw [hq'_other i hiu]
            exact mul_nonneg (le_of_lt hrinv_pos) (hw0 i)
        · have hsum_eq : ∑ i : Fin S.n, q' i =
              (∑ i : Fin S.n, e_u i) + r⁻¹ * ((∑ i : Fin S.n, q i) - (∑ i : Fin S.n, e_u i)) := by
            simp only [q', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
              Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
          rw [hsum_eq, hSum_eu, hwsum]
          ring
        · intro i hi_not
          have hiu : i ≠ u := fun h => hi_not (h ▸ hu_in_f)
          rw [hq'_other i hiu, hw_supp i hi_not, mul_zero]
        · intro v
          by_cases hvu : v = u
          · subst hvu; exact le_rfl
          · rw [hq'_u, hq'_other v hvu]
            have hv_mem : v ∈ S_other := Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
            have hqv_le : q v ≤ S_other.sup' hne (fun x => q x) :=
              Finset.le_sup' (fun x => q x) hv_mem
            have hsum_le : (1 - q u) + q v ≤ r := by linarith
            have hmul_le : r⁻¹ * ((1 - q u) + q v) ≤ r⁻¹ * r :=
              mul_le_mul_of_nonneg_left hsum_le (le_of_lt hrinv_pos)
            rw [inv_mul_cancel₀ hr_ne] at hmul_le
            linarith
      refine ⟨hq'_star, ?_⟩
      rw [hRho_eq q', hRho_eq q, hq'_u]
      have hsup_eq : S_other.sup' hne (fun v => q' v) = r⁻¹ * S_other.sup' hne (fun v => q v) := by
        have hcongr : S_other.sup' hne (fun v => q' v) = S_other.sup' hne (fun v => r⁻¹ * q v) :=
          Finset.sup'_congr hne rfl (fun v hv => hq'_other v (Finset.mem_erase.mp hv).1)
        rw [hcongr, hSup_scale r⁻¹ q (le_of_lt hrinv_pos)]
      rw [hsup_eq]
      ring
    have hRay_in : ∀ p ∈ cut2sbDualBdry S u, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        (1 - r) • e_u + r • p ∈ cut2sbDualStar S u ∧
        cut2sbDualRho S u ((1 - r) • e_u + r • p) = r := by
      intro p hp r ⟨hr0, hr1⟩
      have hrho_p : cut2sbDualRho S u p = 1 := (hRho_char p hp.1).2.2.mpr hp
      rw [hRho_eq p] at hrho_p
      have hpu_pos : 0 < p u := hStar_pos p hp.1
      rcases hp.1 with ⟨⟨f, hf_mem, hw0, hwsum, hw_supp⟩, hle⟩
      have hu_in_f : u ∈ pbtcTriFinset f := by
        by_contra hnot
        linarith [hw_supp u hnot]
      let q : Fin S.n → ℝ := (1 - r) • e_u + r • p
      have hq_u : q u = (1 - r) + r * p u := by dsimp [q, e_u]; simp
      have hq_other : ∀ v : Fin S.n, v ≠ u → q v = r * p v := by
        intro v hvu; dsimp [q, e_u]; simp [Pi.single_eq_of_ne hvu]
      have hq_star : q ∈ cut2sbDualStar S u := by
        refine ⟨⟨f, hf_mem, ?_, ?_, ?_⟩, ?_⟩
        · intro i
          dsimp [q]
          refine add_nonneg (mul_nonneg (by linarith) ?_) (mul_nonneg hr0 (hw0 i))
          by_cases hiu : i = u
          · subst hiu; simp [e_u]
          · simp [e_u, Pi.single_eq_of_ne hiu]
        · have hsum_eq : ∑ i : Fin S.n, q i =
              (1 - r) * (∑ i : Fin S.n, e_u i) + r * (∑ i : Fin S.n, p i) := by
            simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hsum_eq, hSum_eu, hwsum]
          ring
        · intro i hi_not
          have hiu : i ≠ u := fun h => hi_not (h ▸ hu_in_f)
          rw [hq_other i hiu, hw_supp i hi_not, mul_zero]
        · intro v
          by_cases hvu : v = u
          · subst hvu; exact le_rfl
          · rw [hq_u, hq_other v hvu]
            have h1 : r * p v ≤ r * p u := mul_le_mul_of_nonneg_left (hle v) hr0
            linarith
      refine ⟨hq_star, ?_⟩
      rw [hRho_eq q, hq_u]
      have hsup_eq : S_other.sup' hne (fun v => q v) = r * S_other.sup' hne (fun v => p v) := by
        have hcongr : S_other.sup' hne (fun v => q v) = S_other.sup' hne (fun v => r * p v) :=
          Finset.sup'_congr hne rfl (fun v hv => hq_other v (Finset.mem_erase.mp hv).1)
        rw [hcongr, hSup_scale r p hr0]
      have hsup_p : S_other.sup' hne (fun v => p v) = p u := by linarith [hrho_p]
      rw [hsup_eq, hsup_p]
      ring
    let us : List (Fin S.n) := usOf u
    let d : ℕ := us.length
    obtain ⟨hd3_raw, hNodup, hu_not, hExU, hCovU⟩ := hUs u
    have hd3 : 3 ≤ d := hd3_raw
    have hd_pos : 0 < d := by omega
    let pts : List (Fin S.n → ℝ) := cut2sbDualPerimPts S u us
    let L : ℝ → (Fin S.n → ℝ) := cut2sbDualPerimLoop S u us
    have hPts_len : pts.length = 2 * d := by
      dsimp only [pts, cut2sbDualPerimPts]
      have hlen := hFlatPair_len
        (fun k : Fin us.length => simpBarycenter S.n
          {u, us[(k.val + us.length - 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)),
            us[k.val]'k.isLt})
        (fun k : Fin us.length => simpBarycenter S.n {u, us[k.val]'k.isLt})
        (List.finRange us.length)
      rw [List.length_finRange] at hlen
      exact hlen
    have hPts_pos : 0 < pts.length := by rw [hPts_len]; omega
    let C_of : Fin d → (Fin S.n → ℝ) := fun k =>
      simpBarycenter S.n
        {u, us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos), us[k.val]'k.isLt}
    let E_of : Fin d → (Fin S.n → ℝ) := fun k =>
      simpBarycenter S.n {u, us[k.val]'k.isLt}
    have hPts_even_odd : ∀ k : Fin d,
        pts[2 * k.val]'(by rw [hPts_len]; omega) = C_of k ∧
        pts[2 * k.val + 1]'(by rw [hPts_len]; omega) = E_of k := by
      intro k
      have hki : k.val < (List.finRange us.length).length := by rw [List.length_finRange]; exact k.isLt
      have hfg := hFlatPair_get
        (fun x : Fin us.length => simpBarycenter S.n
          {u, us[(x.val + us.length - 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)),
            us[x.val]'x.isLt})
        (fun x : Fin us.length => simpBarycenter S.n {u, us[x.val]'x.isLt})
        (List.finRange us.length) k.val hki
      have hfin : (List.finRange us.length)[k.val]'hki = k := by
        ext; simp [List.getElem_finRange]
      rw [hfin] at hfg
      exact hfg
    have hIdx_arith : ∀ k : Fin d,
        let kp := (k.val + d - 1) % d
        let kn := (k.val + 1) % d
        (kp + 1) % d = k.val ∧
        (kn + d - 1) % d = k.val ∧
        kp ≠ k.val ∧
        kn ≠ k.val ∧
        kp ≠ kn ∧
        (2 * k.val + 2) % (2 * d) = 2 * kn := by
      intro k
      have hk_lt_d : k.val < d := k.isLt
      dsimp only
      by_cases hk0 : k.val = 0
      · have hkp : (k.val + d - 1) % d = d - 1 := by
          rw [hk0, Nat.zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        have hkn : (k.val + 1) % d = 1 := by
          rw [hk0, Nat.zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        have hkp1 : (d - 1 + 1) % d = 0 := by
          have : d - 1 + 1 = d := by omega
          rw [this, Nat.mod_self]
        have hknp : (1 + d - 1) % d = 0 := by
          have : 1 + d - 1 = d := by omega
          rw [this, Nat.mod_self]
        have h2 : (2 * k.val + 2) % (2 * d) = 2 := by
          rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
        rw [hkp, hkn, hkp1, hknp, h2, hk0]
        exact ⟨rfl, rfl, by omega, by omega, by omega, rfl⟩
      · by_cases hk_last : k.val + 1 = d
        · have hkp : (k.val + d - 1) % d = d - 2 := by
            have : k.val + d - 1 = (d - 2) + d := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hkn : (k.val + 1) % d = 0 := by rw [hk_last, Nat.mod_self]
          have hkp1 : (d - 2 + 1) % d = k.val := by
            have : d - 2 + 1 = k.val := by omega
            rw [this, Nat.mod_eq_of_lt k.isLt]
          have hknp : (0 + d - 1) % d = k.val := by
            have : 0 + d - 1 = k.val := by omega
            rw [this, Nat.mod_eq_of_lt k.isLt]
          have h2 : (2 * k.val + 2) % (2 * d) = 0 := by
            have : 2 * k.val + 2 = 2 * d := by omega
            rw [this, Nat.mod_self]
          rw [hkp, hkn, hkp1, hknp, h2]
          exact ⟨rfl, rfl, by omega, by omega, by omega, rfl⟩
        · have hk_lt : k.val + 1 < d := by omega
          have hkp : (k.val + d - 1) % d = k.val - 1 := by
            have : k.val + d - 1 = (k.val - 1) + d := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hkn : (k.val + 1) % d = k.val + 1 := Nat.mod_eq_of_lt hk_lt
          have hkp1 : (k.val - 1 + 1) % d = k.val := by
            have : k.val - 1 + 1 = k.val := by omega
            rw [this, Nat.mod_eq_of_lt k.isLt]
          have hknp : (k.val + 1 + d - 1) % d = k.val := by
            have : k.val + 1 + d - 1 = k.val + d := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          have h2 : (2 * k.val + 2) % (2 * d) = 2 * (k.val + 1) :=
            Nat.mod_eq_of_lt (by omega)
          rw [hkp, hkn, hkp1, hknp, h2]
          exact ⟨rfl, rfl, by omega, by omega, by omega, rfl⟩
    have hVerts_distinct : ∀ k : Fin d,
        let v_prev := us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos)
        let v_cur := us[k.val]'k.isLt
        let v_next := us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos)
        u ≠ v_prev ∧ u ≠ v_cur ∧ u ≠ v_next ∧
        v_prev ≠ v_cur ∧ v_cur ≠ v_next ∧ v_prev ≠ v_next := by
      intro k
      obtain ⟨_, _, hkp_ne, hkn_ne, hkpn_ne, _⟩ := hIdx_arith k
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        have hmem : us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos) ∈ usOf u := List.getElem_mem _
        rw [← h] at hmem; exact hu_not hmem
      · intro h
        have hmem : us[k.val]'k.isLt ∈ usOf u := List.getElem_mem _
        rw [← h] at hmem; exact hu_not hmem
      · intro h
        have hmem : us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos) ∈ usOf u := List.getElem_mem _
        rw [← h] at hmem; exact hu_not hmem
      · intro h; exact hkp_ne ((hNodup.getElem_inj_iff).mp h)
      · intro h; exact hkn_ne ((hNodup.getElem_inj_iff).mp h).symm
      · intro h; exact hkpn_ne ((hNodup.getElem_inj_iff).mp h)
    have hCard3_set : ∀ {a b c : Fin S.n}, a ≠ b → a ≠ c → b ≠ c →
        ({a, b, c} : Finset (Fin S.n)).card = 3 := by
      intro a b c hab hac hbc
      have ha_not : a ∉ ({b, c} : Finset (Fin S.n)) := by simp [hab, hac]
      have hb_not : b ∉ ({c} : Finset (Fin S.n)) := by simp [hbc]
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not,
        Finset.card_singleton]
    have hCard2_set : ∀ {a b : Fin S.n}, a ≠ b → ({a, b} : Finset (Fin S.n)).card = 2 := by
      intro a b hab
      exact Finset.card_pair hab
    have hPts_odd_next : ∀ k : Fin d,
        pts[(2 * k.val + 1 + 1) % pts.length]'(Nat.mod_lt _ hPts_pos) =
          simpBarycenter S.n
            {u, us[k.val]'k.isLt, us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos)} := by
      intro k
      obtain ⟨_, hknp, _, _, _, h2mod⟩ := hIdx_arith k
      let kn : Fin d := ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩
      have hidx_eq : (2 * k.val + 1 + 1) % pts.length = 2 * kn.val := by
        rw [hPts_len]
        simpa only [Nat.add_assoc] using h2mod
      have hget : pts[(2 * k.val + 1 + 1) % pts.length]'(Nat.mod_lt _ hPts_pos) = C_of kn := by
        have hev := (hPts_even_odd kn).1
        convert hev using 2
      rw [hget]
      dsimp only [C_of, kn]
      have hprev_eq : us[((k.val + 1) % d + d - 1) % d]'(Nat.mod_lt _ hd_pos) = us[k.val]'k.isLt := by
        congr 1
      rw [hprev_eq]
    let q_even : Fin d → ℝ → (Fin S.n → ℝ) := fun k α => (1 - α) • C_of k + α • E_of k
    let q_odd : Fin d → ℝ → (Fin S.n → ℝ) := fun k α =>
      (1 - α) • E_of k +
        α • simpBarycenter S.n {u, us[k.val]'k.isLt, us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos)}
    have hCoords_even : ∀ (k : Fin d) (α : ℝ),
        let v_prev := us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos)
        let v_cur := us[k.val]'k.isLt
        q_even k α u = (2 + α) / 6 ∧
        q_even k α v_cur = (2 + α) / 6 ∧
        q_even k α v_prev = (1 - α) / 3 ∧
        ∀ w : Fin S.n, w ∉ ({u, v_prev, v_cur} : Finset (Fin S.n)) → q_even k α w = 0 := by
      intro k α v_prev v_cur
      obtain ⟨huvp, huvc, _, hvpc, _, _⟩ := hVerts_distinct k
      have hc3 : ({u, v_prev, v_cur} : Finset (Fin S.n)).card = 3 := hCard3_set huvp huvc hvpc
      have hc2 : ({u, v_cur} : Finset (Fin S.n)).card = 2 := hCard2_set huvc
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [q_even, C_of, E_of, simpBarycenter, v_prev, v_cur]
        rw [hc3, hc2]
        simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte]
        norm_num; ring
      · dsimp [q_even, C_of, E_of, simpBarycenter, v_prev, v_cur]
        rw [hc3, hc2]
        simp only [Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte]
        norm_num; ring
      · dsimp [q_even, C_of, E_of, simpBarycenter, v_prev, v_cur]
        rw [hc3, hc2]
        have hnot2 : v_prev ∉ ({u, v_cur} : Finset (Fin S.n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨huvp.symm, hvpc⟩
        have hin3 : v_prev ∈ ({u, v_prev, v_cur} : Finset (Fin S.n)) := by simp
        rw [if_pos hin3, if_neg hnot2]
        norm_num; ring
      · intro w hw
        have hw_not2 : w ∉ ({u, v_cur} : Finset (Fin S.n)) := fun h =>
          hw (by simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)
        dsimp [q_even, C_of, E_of, simpBarycenter]
        rw [if_neg hw, if_neg hw_not2]
        ring
    have hCoords_odd : ∀ (k : Fin d) (α : ℝ),
        let v_prev := us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos)
        let v_cur := us[k.val]'k.isLt
        let v_next := us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos)
        q_odd k α u = (3 - α) / 6 ∧
        q_odd k α v_cur = (3 - α) / 6 ∧
        q_odd k α v_next = α / 3 ∧
        q_odd k α v_prev = 0 ∧
        ∀ w : Fin S.n, w ∉ ({u, v_cur, v_next} : Finset (Fin S.n)) → q_odd k α w = 0 := by
      intro k α v_prev v_cur v_next
      obtain ⟨huvp, huvc, huvn, hvpc, hvcn, hvpn⟩ := hVerts_distinct k
      have hc3 : ({u, v_cur, v_next} : Finset (Fin S.n)).card = 3 := hCard3_set huvc huvn hvcn
      have hc2 : ({u, v_cur} : Finset (Fin S.n)).card = 2 := hCard2_set huvc
      have hother : ∀ w : Fin S.n, w ∉ ({u, v_cur, v_next} : Finset (Fin S.n)) → q_odd k α w = 0 := by
        intro w hw
        have hw_not2 : w ∉ ({u, v_cur} : Finset (Fin S.n)) := fun h =>
          hw (by simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)
        dsimp [q_odd, E_of, simpBarycenter]
        rw [if_neg hw_not2, if_neg hw]
        ring
      refine ⟨?_, ?_, ?_, ?_, hother⟩
      · dsimp [q_odd, E_of, simpBarycenter, v_cur, v_next]
        rw [hc2, hc3]
        simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte]
        norm_num; ring
      · dsimp [q_odd, E_of, simpBarycenter, v_cur, v_next]
        rw [hc2, hc3]
        have hin2 : v_cur ∈ ({u, v_cur} : Finset (Fin S.n)) := by simp
        have hin3 : v_cur ∈ ({u, v_cur, v_next} : Finset (Fin S.n)) := by simp
        rw [if_pos hin2, if_pos hin3]
        norm_num; ring
      · dsimp [q_odd, E_of, simpBarycenter, v_cur, v_next]
        rw [hc2, hc3]
        have hnot2 : v_next ∉ ({u, v_cur} : Finset (Fin S.n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨huvn.symm, hvcn.symm⟩
        have hin3 : v_next ∈ ({u, v_cur, v_next} : Finset (Fin S.n)) := by simp
        rw [if_neg hnot2, if_pos hin3]
        norm_num; ring
      · apply hother v_prev
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨huvp.symm, hvpc, hvpn⟩
    have hLoop_cont : Continuous L := hVecLoop_cont pts hPts_pos
    have hLoop_per : ∀ t : ℝ, L (t + 1) = L t := hVecLoop_per pts
    have hDecomp_Ico : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ∃ (k : Fin d) (b_odd : Bool) (α : ℝ),
          α ∈ Set.Ico (0 : ℝ) 1 ∧
          t = (((2 * k.val + if b_odd then 1 else 0 : ℕ) : ℝ) + α) / ((2 * d : ℕ) : ℝ) ∧
          L t = (if b_odd then q_odd k α else q_even k α) := by
      intro t ⟨ht0, ht1⟩
      let M : ℕ := 2 * d
      have hM_nat_pos : 0 < M := by dsimp only [M]; omega
      have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM_nat_pos
      let s : ℝ := (M : ℝ) * t
      have hs0 : 0 ≤ s := mul_nonneg (le_of_lt hM_pos) ht0
      have hsM : s < (M : ℝ) := by dsimp [s]; nlinarith
      let m : ℕ := (Int.floor s).toNat
      have hm_z : (m : ℤ) = Int.floor s := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hs0)
      have hm_r : (m : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hm_z
      let α : ℝ := s - (m : ℝ)
      have hα0 : 0 ≤ α := by dsimp [α]; rw [hm_r]; linarith [Int.floor_le s]
      have hα1 : α < 1 := by dsimp [α]; rw [hm_r]; linarith [Int.lt_floor_add_one s]
      have hm_lt : m < 2 * d := by
        have : (m : ℝ) < ((2 * d : ℕ) : ℝ) := by linarith
        exact Nat.cast_lt.mp this
      let k : Fin d := ⟨m / 2, by omega⟩
      let b_odd : Bool := decide (m % 2 = 1)
      have hm_eq : m = 2 * k.val + if b_odd then 1 else 0 := by
        by_cases hmod : m % 2 = 1
        · simp only [b_odd, hmod, decide_true, ↓reduceIte]; dsimp [k]; omega
        · simp only [b_odd, hmod, decide_false, Bool.false_eq_true, ↓reduceIte]; dsimp [k]; omega
      have ht_eq : t = (((2 * k.val + if b_odd then 1 else 0 : ℕ) : ℝ) + α) / ((2 * d : ℕ) : ℝ) := by
        rw [← hm_eq]
        dsimp [α, s, M]
        have hne_M : ((2 * d : ℕ) : ℝ) ≠ 0 := ne_of_gt hM_pos
        field_simp [hne_M]
        ring
      refine ⟨k, b_odd, α, ⟨hα0, hα1⟩, ht_eq, ?_⟩
      have ht_pts : t = ((m : ℝ) + α) / (pts.length : ℝ) := by rw [hPts_len, hm_eq]; exact ht_eq
      have hseg := hVecLoop_seg pts hPts_pos m (by rw [hPts_len]; exact hm_lt) α ⟨hα0, le_of_lt hα1⟩
      dsimp only [L, cut2sbDualPerimLoop]
      rw [ht_pts, hseg]
      cases hb_case : b_odd
      · rw [hb_case] at hm_eq
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hm_eq ⊢
        have hk_lt_d : k.val < d := k.isLt
        have hm1_mod : (m + 1) % pts.length = 2 * k.val + 1 := by
          rw [hm_eq, hPts_len]; exact Nat.mod_eq_of_lt (by omega)
        have hev := (hPts_even_odd k).1
        have hod := (hPts_even_odd k).2
        dsimp only [q_even]
        congr 2
        · convert hev using 2
        · convert hod using 2
      · rw [hb_case] at hm_eq
        simp only [↓reduceIte] at hm_eq ⊢
        have hod := (hPts_even_odd k).2
        have hnxt := hPts_odd_next k
        dsimp only [q_odd]
        congr 2
        · convert hod using 2
        · rw [← hnxt]
          congr 1
          rw [hm_eq]
    have hLoop_inj : Set.InjOn L (Set.Ico (0 : ℝ) 1) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      obtain ⟨k₁, b₁, α₁, ⟨hα₁0, hα₁1⟩, ht₁_eq, hL₁⟩ := hDecomp_Ico t₁ ht₁
      obtain ⟨k₂, b₂, α₂, ⟨hα₂0, hα₂1⟩, ht₂_eq, hL₂⟩ := hDecomp_Ico t₂ ht₂
      let q := L t₁
      have hq₁ : q = if b₁ then q_odd k₁ α₁ else q_even k₁ α₁ := hL₁
      have hq₂ : q = if b₂ then q_odd k₂ α₂ else q_even k₂ α₂ := hEq.trans hL₂
      by_cases hqu13 : q u = 1 / 3
      · have hb₁ : b₁ = false ∧ α₁ = 0 := by
          cases b₁
          · simp only [Bool.false_eq_true, ↓reduceIte] at hq₁
            have hqu := (hCoords_even k₁ α₁).1
            rw [← hq₁, hqu13] at hqu
            exact ⟨rfl, by linarith⟩
          · exfalso
            simp only [↓reduceIte] at hq₁
            have hqu := (hCoords_odd k₁ α₁).1
            rw [← hq₁, hqu13] at hqu
            linarith
        have hb₂ : b₂ = false ∧ α₂ = 0 := by
          cases b₂
          · simp only [Bool.false_eq_true, ↓reduceIte] at hq₂
            have hqu := (hCoords_even k₂ α₂).1
            rw [← hq₂, hqu13] at hqu
            exact ⟨rfl, by linarith⟩
          · exfalso
            simp only [↓reduceIte] at hq₂
            have hqu := (hCoords_odd k₂ α₂).1
            rw [← hq₂, hqu13] at hqu
            linarith
        rcases hb₁ with ⟨rfl, rfl⟩
        rcases hb₂ with ⟨rfl, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hq₁ hq₂ ht₁_eq ht₂_eq
        let vp₁ := us[(k₁.val + d - 1) % d]'(Nat.mod_lt _ hd_pos)
        let vc₁ := us[k₁.val]'k₁.isLt
        let vp₂ := us[(k₂.val + d - 1) % d]'(Nat.mod_lt _ hd_pos)
        let vc₂ := us[k₂.val]'k₂.isLt
        have hc₁_mem : vc₁ ∈ ({u, vp₂, vc₂} : Finset (Fin S.n)) := by
          by_contra hnot
          have h1 : q vc₁ = 1 / 3 := by rw [hq₁, (hCoords_even k₁ 0).2.1]; norm_num
          have h2 : q vc₁ = 0 := by rw [hq₂, (hCoords_even k₂ 0).2.2.2 vc₁ hnot]
          linarith
        have hp₁_mem : vp₁ ∈ ({u, vp₂, vc₂} : Finset (Fin S.n)) := by
          by_contra hnot
          have h1 : q vp₁ = 1 / 3 := by rw [hq₁, (hCoords_even k₁ 0).2.2.1]; norm_num
          have h2 : q vp₁ = 0 := by rw [hq₂, (hCoords_even k₂ 0).2.2.2 vp₁ hnot]
          linarith
        obtain ⟨huvp₁, huvc₁, _, hvpc₁, _, _⟩ := hVerts_distinct k₁
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁_mem hp₁_mem
        have hc₁_cases : vc₁ = vp₂ ∨ vc₁ = vc₂ := by
          rcases hc₁_mem with h | h | h
          · exact absurd h.symm huvc₁
          · exact Or.inl h
          · exact Or.inr h
        have hp₁_cases : vp₁ = vp₂ ∨ vp₁ = vc₂ := by
          rcases hp₁_mem with h | h | h
          · exact absurd h.symm huvp₁
          · exact Or.inl h
          · exact Or.inr h
        have hk_eq : k₁ = k₂ := by
          rcases hc₁_cases with hc_vp | hc_vc
          · exfalso
            rcases hp₁_cases with hp_vp | hp_vc
            · exact hvpc₁ (hp_vp.trans hc_vp.symm)
            · have hk1_idx : k₁.val = (k₂.val + d - 1) % d := (hNodup.getElem_inj_iff).mp hc_vp
              have hkp1_idx : (k₁.val + d - 1) % d = k₂.val := (hNodup.getElem_inj_iff).mp hp_vc
              obtain ⟨hkp2_succ, _, _, _, _, _⟩ := hIdx_arith k₂
              obtain ⟨_, _, _, _, hkpn1_ne, _⟩ := hIdx_arith k₁
              have hkn1_eq : (k₁.val + 1) % d = (k₁.val + d - 1) % d := by
                rw [hk1_idx, hkp2_succ, ← hk1_idx, hkp1_idx]
              exact hkpn1_ne hkn1_eq.symm
          · ext
            exact (hNodup.getElem_inj_iff).mp hc_vc
        rw [ht₁_eq, ht₂_eq, hk_eq]
      · have hUnique_max : ∀ (k : Fin d) (b : Bool) (α : ℝ),
            α ∈ Set.Ico (0 : ℝ) 1 →
            (if b then q_odd k α else q_even k α) u ≠ 1 / 3 →
            ∀ v : Fin S.n, v ≠ u →
              ((if b then q_odd k α else q_even k α) v =
                (if b then q_odd k α else q_even k α) u ↔ v = us[k.val]'k.isLt) := by
          intro k b α ⟨hα0, hα1⟩ hne13 v hvu
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hne13 ⊢
            obtain ⟨hqu, hqvc, hqvp, hq0⟩ := hCoords_even k α
            have hα_pos : 0 < α := by
              rcases eq_or_lt_of_le hα0 with rfl | hpos
              · exfalso; apply hne13; rw [hqu]; norm_num
              · exact hpos
            constructor
            · intro hv_eq
              by_cases hvc : v = us[k.val]'k.isLt
              · exact hvc
              · exfalso
                by_cases hvp : v = us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos)
                · rw [hvp, hqvp, hqu] at hv_eq
                  linarith
                · have hnot : v ∉ ({u, us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos),
                      us[k.val]'k.isLt} : Finset (Fin S.n)) := by simp [hvu, hvp, hvc]
                  rw [hq0 v hnot, hqu] at hv_eq
                  linarith
            · rintro rfl; rw [hqvc, hqu]
          · simp only [↓reduceIte] at hne13 ⊢
            obtain ⟨hqu, hqvc, hqvn, _, hq0⟩ := hCoords_odd k α
            constructor
            · intro hv_eq
              by_cases hvc : v = us[k.val]'k.isLt
              · exact hvc
              · exfalso
                by_cases hvn : v = us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos)
                · rw [hvn, hqvn, hqu] at hv_eq
                  linarith
                · have hnot : v ∉ ({u, us[k.val]'k.isLt,
                      us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos)} : Finset (Fin S.n)) := by
                    simp [hvu, hvc, hvn]
                  rw [hq0 v hnot, hqu] at hv_eq
                  linarith
            · rintro rfl; rw [hqvc, hqu]
        have hm₁ := hUnique_max k₁ b₁ α₁ ⟨hα₁0, hα₁1⟩ (hq₁ ▸ hqu13)
        have hm₂ := hUnique_max k₂ b₂ α₂ ⟨hα₂0, hα₂1⟩ (hq₂ ▸ hqu13)
        have hvc₁_ne_u : us[k₁.val]'k₁.isLt ≠ u := (hVerts_distinct k₁).2.1.symm
        have hvc₁_eq_qu : q (us[k₁.val]'k₁.isLt) = q u := by
          rw [hq₁]
          exact (hm₁ (us[k₁.val]'k₁.isLt) hvc₁_ne_u).mpr rfl
        have hvc₁_eq_vc₂ : us[k₁.val]'k₁.isLt = us[k₂.val]'k₂.isLt := by
          apply (hm₂ (us[k₁.val]'k₁.isLt) hvc₁_ne_u).mp
          rw [← hq₂]
          exact hvc₁_eq_qu
        have hk_eq : k₁ = k₂ := by
          ext
          exact (hNodup.getElem_inj_iff).mp hvc₁_eq_vc₂
        subst hk_eq
        let vp := us[(k₁.val + d - 1) % d]'(Nat.mod_lt _ hd_pos)
        have hb_α_eq : b₁ = b₂ ∧ α₁ = α₂ := by
          cases b₁ <;> cases b₂
          · simp only [Bool.false_eq_true, ↓reduceIte] at hq₁ hq₂
            have h1 : q u = (2 + α₁) / 6 := by rw [hq₁, (hCoords_even k₁ α₁).1]
            have h2 : q u = (2 + α₂) / 6 := by rw [hq₂, (hCoords_even k₁ α₂).1]
            exact ⟨rfl, by linarith⟩
          · exfalso
            simp only [Bool.false_eq_true, ↓reduceIte] at hq₁ hq₂
            have h1 : q vp = (1 - α₁) / 3 := by rw [hq₁, (hCoords_even k₁ α₁).2.2.1]
            have h2 : q vp = 0 := by rw [hq₂, (hCoords_odd k₁ α₂).2.2.2.1]
            linarith
          · exfalso
            simp only [Bool.false_eq_true, ↓reduceIte] at hq₁ hq₂
            have h1 : q vp = 0 := by rw [hq₁, (hCoords_odd k₁ α₁).2.2.2.1]
            have h2 : q vp = (1 - α₂) / 3 := by rw [hq₂, (hCoords_even k₁ α₂).2.2.1]
            linarith
          · simp only [↓reduceIte] at hq₁ hq₂
            have h1 : q u = (3 - α₁) / 6 := by rw [hq₁, (hCoords_odd k₁ α₁).1]
            have h2 : q u = (3 - α₂) / 6 := by rw [hq₂, (hCoords_odd k₁ α₂).1]
            exact ⟨rfl, by linarith⟩
        rw [ht₁_eq, ht₂_eq, hb_α_eq.1, hb_α_eq.2]
    have hSum3 : ∀ {a b c : Fin S.n} (w : Fin S.n → ℝ),
        a ≠ b → a ≠ c → b ≠ c →
        (∀ i : Fin S.n, i ∉ ({a, b, c} : Finset (Fin S.n)) → w i = 0) →
        (∑ i : Fin S.n, w i) = w a + w b + w c := by
      intro a b c w hab hac hbc hsupp
      have hsub : (∑ i : Fin S.n, w i) = ∑ i ∈ ({a, b, c} : Finset (Fin S.n)), w i :=
        (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hsupp i hi)).symm
      rw [hsub, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton]
      ring
    have hLoop_img : L '' Set.Icc (0 : ℝ) 1 = cut2sbDualBdry S u := by
      apply Set.Subset.antisymm
      · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have ht_ico_ex : ∃ t' ∈ Set.Ico (0 : ℝ) 1, L t = L t' := by
          rcases lt_or_eq_of_le ht1 with hlt | rfl
          · exact ⟨t, ⟨ht0, hlt⟩, rfl⟩
          · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
            simpa using hLoop_per 0
        obtain ⟨t', ht', hLt_eq⟩ := ht_ico_ex
        rw [hLt_eq]
        obtain ⟨k, b_odd, α, ⟨hα0, hα1⟩, _, hLt'⟩ := hDecomp_Ico t' ht'
        rw [hLt']
        obtain ⟨huvp, huvc, huvn, hvpc, hvcn, _⟩ := hVerts_distinct k
        obtain ⟨hkp_succ, _, _, _, _, _⟩ := hIdx_arith k
        cases b_odd
        · simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hqu, hqvc, hqvp, hq0⟩ := hCoords_even k α
          let kp : Fin d := ⟨(k.val + d - 1) % d, Nat.mod_lt _ hd_pos⟩
          obtain ⟨f, hf_mem, hf_fin, _⟩ := (hExU kp).exists
          have hk_eq : us[(kp.val + 1) % d]'(Nat.mod_lt _ hd_pos) = us[k.val]'k.isLt := by
            dsimp only [kp]; congr 1
          rw [hk_eq] at hf_fin
          refine ⟨⟨⟨f, hf_mem, ?_, ?_, ?_⟩, ?_⟩, us[k.val]'k.isLt, huvc.symm, hqvc.trans hqu.symm⟩
          · intro i
            by_cases hiu : i = u
            · rw [hiu, hqu]; linarith
            · by_cases hip : i = us[kp.val]'kp.isLt
              · rw [hip]; dsimp only [kp]; rw [hqvp]; linarith
              · by_cases hic : i = us[k.val]'k.isLt
                · rw [hic, hqvc]; linarith
                · rw [hq0 i (by dsimp only [kp] at hip; simp [hiu, hip, hic])]
          · rw [hSum3 (q_even k α) huvp huvc hvpc hq0, hqu, hqvp, hqvc]
            ring
          · intro i hi
            rw [hf_fin] at hi
            exact hq0 i hi
          · intro v
            by_cases hvu : v = u
            · rw [hvu]
            · by_cases hvp : v = us[kp.val]'kp.isLt
              · rw [hvp]; dsimp only [kp]; rw [hqvp, hqu]; linarith
              · by_cases hvc : v = us[k.val]'k.isLt
                · rw [hvc, hqvc, hqu]
                · rw [hq0 v (by dsimp only [kp] at hvp; simp [hvu, hvp, hvc]), hqu]; linarith
        · simp only [↓reduceIte]
          obtain ⟨hqu, hqvc, hqvn, _, hq0⟩ := hCoords_odd k α
          obtain ⟨f, hf_mem, hf_fin, _⟩ := (hExU k).exists
          refine ⟨⟨⟨f, hf_mem, ?_, ?_, ?_⟩, ?_⟩, us[k.val]'k.isLt, huvc.symm, hqvc.trans hqu.symm⟩
          · intro i
            by_cases hiu : i = u
            · rw [hiu, hqu]; linarith
            · by_cases hic : i = us[k.val]'k.isLt
              · rw [hic, hqvc]; linarith
              · by_cases hin : i = us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos)
                · rw [hin, hqvn]; linarith
                · rw [hq0 i (by simp [hiu, hic, hin])]
          · rw [hSum3 (q_odd k α) huvc huvn hvcn hq0, hqu, hqvc, hqvn]
            ring
          · intro i hi
            rw [hf_fin] at hi
            exact hq0 i hi
          · intro v
            by_cases hvu : v = u
            · rw [hvu]
            · by_cases hvc : v = us[k.val]'k.isLt
              · rw [hvc, hqvc, hqu]
              · by_cases hvn : v = us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos)
                · rw [hvn, hqvn, hqu]; linarith
                · rw [hq0 v (by simp [hvu, hvc, hvn]), hqu]; linarith
      · intro q hq_bdry
        have hqu_pos : 0 < q u := hStar_pos q hq_bdry.1
        rcases hq_bdry with ⟨⟨⟨f, hf_mem, hw0, hwsum, hw_supp⟩, hle⟩, v_star, hv_ne_u, hv_eq_qu⟩
        have hu_in_f : u ∈ pbtcTriFinset f := by
          by_contra hnot
          linarith [hw_supp u hnot]
        obtain ⟨j, hj_fin⟩ := hCovU f hf_mem hu_in_f
        have hj_lt_d : j.val < d := j.isLt
        let v₀ := us[j.val]'j.isLt
        let v₁ := us[(j.val + 1) % d]'(Nat.mod_lt _ hd_pos)
        obtain ⟨_, huv₀, huv₁, _, hv₀₁, _⟩ := hVerts_distinct j
        have hsupp_j : ∀ i : Fin S.n, i ∉ ({u, v₀, v₁} : Finset (Fin S.n)) → q i = 0 :=
          fun i hi => hw_supp i (hj_fin ▸ hi)
        have hsum_j : q u + q v₀ + q v₁ = 1 := by
          rw [← hSum3 q huv₀ huv₁ hv₀₁ hsupp_j, hwsum]
        have hv_in_f : v_star ∈ ({u, v₀, v₁} : Finset (Fin S.n)) := by
          rw [← hj_fin]
          by_contra hnot
          linarith [hw_supp v_star hnot]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in_f
        have hPts_rpos : (0 : ℝ) < (pts.length : ℝ) := Nat.cast_pos.mpr hPts_pos
        rcases hv_in_f with rfl | rfl | rfl
        · exact absurd rfl hv_ne_u
        · let α : ℝ := 3 * q v₁
          have hα0 : 0 ≤ α := by dsimp only [α]; linarith [hw0 v₁]
          have hα1 : α ≤ 1 := by dsimp only [α]; linarith [hle v₁, hsum_j, hv_eq_qu]
          let m : ℕ := 2 * j.val + 1
          have hm : m < pts.length := by rw [hPts_len]; dsimp only [m]; omega
          let t : ℝ := ((m : ℝ) + α) / (pts.length : ℝ)
          have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) (le_of_lt hPts_rpos), ?_⟩
            have hm_le : (m : ℝ) + 1 ≤ (pts.length : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hm)
            exact (div_le_one hPts_rpos).mpr (by linarith)
          refine ⟨t, ht_mem, ?_⟩
          dsimp only [L, cut2sbDualPerimLoop, t]
          rw [hVecLoop_seg pts hPts_pos m hm α ⟨hα0, hα1⟩]
          have hseg_eq : (1 - α) • (pts[m]'hm) +
              α • (pts[(m + 1) % pts.length]'(Nat.mod_lt _ hPts_pos)) = q_odd j α := by
            dsimp only [m, q_odd]
            rw [(hPts_even_odd j).2, hPts_odd_next j]
          rw [hseg_eq]
          obtain ⟨hqo_u, hqo_c, hqo_n, _, hqo_0⟩ := hCoords_odd j α
          ext w
          by_cases hwu : w = u
          · rw [hwu, hqo_u]; dsimp only [α]; linarith
          · by_cases hw0_eq : w = v₀
            · rw [hw0_eq, hqo_c]; dsimp only [α]; linarith
            · by_cases hw1_eq : w = v₁
              · rw [hw1_eq, hqo_n]; dsimp only [α]; ring
              · have hnot : w ∉ ({u, us[j.val]'j.isLt,
                    us[(j.val + 1) % d]'(Nat.mod_lt _ hd_pos)} : Finset (Fin S.n)) := by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨hwu, hw0_eq, hw1_eq⟩
                rw [hqo_0 w hnot, hsupp_j w (by simp [hwu, hw0_eq, hw1_eq])]
        · let k : Fin d := ⟨(j.val + 1) % d, Nat.mod_lt _ hd_pos⟩
          have hk_lt_d : k.val < d := k.isLt
          have hkp_eq_j : (k.val + d - 1) % d = j.val := (hIdx_arith j).2.1
          have hvk_eq : us[k.val]'k.isLt = v₁ := rfl
          have hvkp_eq : us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos) = v₀ := by
            dsimp only [v₀]; congr 1
          let α : ℝ := 1 - 3 * q v₀
          have hα0 : 0 ≤ α := by dsimp only [α]; linarith [hle v₀, hsum_j, hv_eq_qu]
          have hα1 : α ≤ 1 := by dsimp only [α]; linarith [hw0 v₀]
          let m : ℕ := 2 * k.val
          have hm : m < pts.length := by rw [hPts_len]; dsimp only [m]; omega
          let t : ℝ := ((m : ℝ) + α) / (pts.length : ℝ)
          have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) (le_of_lt hPts_rpos), ?_⟩
            have hm_le : (m : ℝ) + 1 ≤ (pts.length : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hm)
            exact (div_le_one hPts_rpos).mpr (by linarith)
          refine ⟨t, ht_mem, ?_⟩
          dsimp only [L, cut2sbDualPerimLoop, t]
          rw [hVecLoop_seg pts hPts_pos m hm α ⟨hα0, hα1⟩]
          have hm1_mod : (m + 1) % pts.length = 2 * k.val + 1 := by
            rw [hPts_len]; dsimp only [m]; exact Nat.mod_eq_of_lt (by omega)
          have hseg_eq : (1 - α) • (pts[m]'hm) +
              α • (pts[(m + 1) % pts.length]'(Nat.mod_lt _ hPts_pos)) = q_even k α := by
            dsimp only [m, q_even]
            congr 2
            · exact (hPts_even_odd k).1
            · convert (hPts_even_odd k).2 using 2
          rw [hseg_eq]
          obtain ⟨hqe_u, hqe_c, hqe_p, hqe_0⟩ := hCoords_even k α
          rw [hvk_eq] at hqe_c
          rw [hvkp_eq] at hqe_p
          ext w
          by_cases hwu : w = u
          · rw [hwu, hqe_u]; dsimp only [α]; linarith
          · by_cases hw0_eq : w = v₀
            · rw [hw0_eq, hqe_p]; dsimp only [α]; ring
            · by_cases hw1_eq : w = v₁
              · rw [hw1_eq, hqe_c]; dsimp only [α]; linarith
              · have hnot : w ∉ ({u, us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos),
                    us[k.val]'k.isLt} : Finset (Fin S.n)) := by
                  rw [hvkp_eq, hvk_eq]
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨hwu, hw0_eq, hw1_eq⟩
                rw [hqe_0 w hnot, hsupp_j w (by simp [hwu, hw0_eq, hw1_eq])]
    obtain ⟨_, hSqMapCont, hPerimMem, hPerimEq, hConeEqBdry, hBdryMapBijImp⟩ :=
      hSqEngine e_u L hLoop_cont hLoop_per
    let Ω : ℝ × ℝ → (Fin S.n → ℝ) := cut2sbDualSqMap S u us
    have hBij_bdry_map : Set.BijOn (cut2sbSqBdryMap L) cut2sbSqBdrySet (cut2sbDualBdry S u) := by
      rw [← hLoop_img]
      exact hBdryMapBijImp hLoop_inj
    have hBij_Ω_bdry : Set.BijOn Ω cut2sbSqBdrySet (cut2sbDualBdry S u) :=
      hBij_bdry_map.congr (fun y hy => (hConeEqBdry y hy).symm)
    have hΩ_perim : ∀ t : ℝ, Ω (sqPerimParam 1 (8 * t)) = L t := by
      intro t
      change cut2sbSqRadCone e_u L (sqPerimParam 1 (8 * t)) = L t
      rw [hConeEqBdry _ (hPerimMem t), hPerimEq t]
    have hL0_bdry : L 0 ∈ cut2sbDualBdry S u := by
      rw [← hLoop_img]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hΩ_star_and_rho : ∀ y ∈ closedSquare2 1,
        Ω y ∈ cut2sbDualStar S u ∧ cut2sbDualRho S u (Ω y) = max (|y.1|) (|y.2|) := by
      intro y hy
      have hr_le1 : ‖y‖ ≤ 1 := (hSq_iff_norm y).mp hy
      change cut2sbSqRadCone e_u L y ∈ cut2sbDualStar S u ∧
        cut2sbDualRho S u (cut2sbSqRadCone e_u L y) = max (|y.1|) (|y.2|)
      dsimp only [cut2sbSqRadCone]
      rw [hr_eq_norm y]
      by_cases hy0 : ‖y‖ = 0
      · rw [if_pos hy0]
        have he_eq : e_u = (1 - (0 : ℝ)) • e_u + (0 : ℝ) • L 0 := by simp
        have hray0 := hRay_in (L 0) hL0_bdry 0 ⟨le_rfl, zero_le_one⟩
        rw [← he_eq] at hray0
        exact ⟨hray0.1, hray0.2.trans hy0.symm⟩
      · rw [if_neg hy0]
        have hp_bdry : cut2sbSqBdryMap L (‖y‖⁻¹ • y) ∈ cut2sbDualBdry S u :=
          hBij_bdry_map.mapsTo (hUnit_mem_bdry y hy0)
        exact hRay_in _ hp_bdry ‖y‖ ⟨norm_nonneg y, hr_le1⟩
    have hBij_Ω_sq : Set.BijOn Ω (closedSquare2 1) (cut2sbDualStar S u) := by
      refine ⟨fun y hy => (hΩ_star_and_rho y hy).1, ?_, ?_⟩
      · intro y₁ hy₁ y₂ hy₂ hEq
        have hr_eq : ‖y₁‖ = ‖y₂‖ := by
          rw [← hr_eq_norm y₁, ← (hΩ_star_and_rho y₁ hy₁).2, hEq,
            (hΩ_star_and_rho y₂ hy₂).2, hr_eq_norm y₂]
        by_cases hr0 : ‖y₁‖ = 0
        · have hy₁0 : y₁ = 0 := norm_eq_zero.mp hr0
          have hy₂0 : y₂ = 0 := norm_eq_zero.mp (hr_eq.symm.trans hr0)
          rw [hy₁0, hy₂0]
        · have hr2_ne : ‖y₂‖ ≠ 0 := hr_eq ▸ hr0
          have hEqCone : (1 - ‖y₁‖) • e_u + ‖y₁‖ • cut2sbSqBdryMap L (‖y₁‖⁻¹ • y₁) =
              (1 - ‖y₁‖) • e_u + ‖y₁‖ • cut2sbSqBdryMap L (‖y₂‖⁻¹ • y₂) := by
            have h1 : Ω y₁ = (1 - ‖y₁‖) • e_u + ‖y₁‖ • cut2sbSqBdryMap L (‖y₁‖⁻¹ • y₁) := by
              dsimp only [Ω, cut2sbDualSqMap, cut2sbSqRadCone]; rw [hr_eq_norm, if_neg hr0]
            have h2 : Ω y₂ = (1 - ‖y₁‖) • e_u + ‖y₁‖ • cut2sbSqBdryMap L (‖y₂‖⁻¹ • y₂) := by
              dsimp only [Ω, cut2sbDualSqMap, cut2sbSqRadCone]; rw [hr_eq_norm, if_neg hr2_ne, ← hr_eq]
            rw [← h1, ← h2, hEq]
          have hSmulEq := add_left_cancel hEqCone
          have hMapEq : cut2sbSqBdryMap L (‖y₁‖⁻¹ • y₁) = cut2sbSqBdryMap L (‖y₂‖⁻¹ • y₂) := by
            calc cut2sbSqBdryMap L (‖y₁‖⁻¹ • y₁)
                = ‖y₁‖⁻¹ • (‖y₁‖ • cut2sbSqBdryMap L (‖y₁‖⁻¹ • y₁)) := by
                    rw [smul_smul, inv_mul_cancel₀ hr0, one_smul]
              _ = ‖y₁‖⁻¹ • (‖y₁‖ • cut2sbSqBdryMap L (‖y₂‖⁻¹ • y₂)) := by rw [hSmulEq]
              _ = cut2sbSqBdryMap L (‖y₂‖⁻¹ • y₂) := by
                    rw [smul_smul, inv_mul_cancel₀ hr0, one_smul]
          have hproj_eq : ‖y₁‖⁻¹ • y₁ = ‖y₂‖⁻¹ • y₂ :=
            hBij_bdry_map.injOn (hUnit_mem_bdry y₁ hr0) (hUnit_mem_bdry y₂ hr2_ne) hMapEq
          calc y₁ = ‖y₁‖ • (‖y₁‖⁻¹ • y₁) := by rw [smul_smul, mul_inv_cancel₀ hr0, one_smul]
            _ = ‖y₂‖ • (‖y₂‖⁻¹ • y₂) := by rw [hproj_eq, hr_eq]
            _ = y₂ := by rw [smul_smul, mul_inv_cancel₀ hr2_ne, one_smul]
      · intro q hq
        let r : ℝ := cut2sbDualRho S u q
        obtain ⟨hr0, hr1⟩ := (hRho_char q hq).1
        by_cases hr_ne : r = 0
        · have hqe : q = e_u := (hRho_char q hq).2.1.mp hr_ne
          refine ⟨0, (hSq_iff_norm 0).mpr (by simp), ?_⟩
          dsimp only [Ω, cut2sbDualSqMap, cut2sbSqRadCone]
          rw [hr_eq_norm, norm_zero, if_pos rfl, hqe]
        · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_ne)
          obtain ⟨hp_star, hp_rho⟩ := hRay_out q hq r ⟨hr_pos, hr1⟩ le_rfl
          have hp_rho1 : cut2sbDualRho S u (e_u + r⁻¹ • (q - e_u)) = 1 := by
            rw [hp_rho]
            exact inv_mul_cancel₀ hr_ne
          have hp_bdry : e_u + r⁻¹ • (q - e_u) ∈ cut2sbDualBdry S u :=
            (hRho_char _ hp_star).2.2.mp hp_rho1
          obtain ⟨z, hz_bdry, hLz⟩ := hBij_bdry_map.surjOn hp_bdry
          have hz_norm : ‖z‖ = 1 := (hBdry_iff_norm z).mp hz_bdry
          let y : ℝ × ℝ := r • z
          have hy_norm : ‖y‖ = r := by
            dsimp only [y]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hz_norm, mul_one]
          refine ⟨y, (hSq_iff_norm y).mpr (hy_norm.trans_le hr1), ?_⟩
          dsimp only [Ω, cut2sbDualSqMap, cut2sbSqRadCone]
          rw [hr_eq_norm, hy_norm, if_neg hr_ne]
          have hy_proj : r⁻¹ • y = z := by
            dsimp only [y]
            rw [smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
          rw [hy_proj, hLz]
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          have hmul : r * (r⁻¹ * (q i - e_u i)) = q i - e_u i := by
            rw [← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
          linarith
    exact ⟨hComp_star, hCont_rho, hRho_char, hRay_out, hSqMapCont, hBij_Ω_sq,
      hBij_Ω_bdry, hΩ_perim, fun y hy => (hΩ_star_and_rho y hy).2⟩


theorem cut2sbw_interp_and_edge_rim_fan_comb : Cut2SBWInterpAndRimListSpec ∧
    ∀ (W₁₁ M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (r₃ c₁ δ : ℝ)
      (h_ext : Fin M₂_ext.n → ℝ)
      (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph₂ : (j : Fin m_sph) → Fin (S_sph j).n → Fin M₂_ext.n)
      (j : Fin m_sph)
      (usOf : Fin (S_sph j).n → List (Fin (S_sph j).n))
      (tChainOf : Fin (S_sph j).n → Fin (S_sph j).n → Bool →
        List (Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n))
      (wChainOf : Fin (S_sph j).n → Fin (S_sph j).n → Bool → List (Fin M₂_ext.n))
      (cycLidOf : Fin (S_sph j).n → Bool → List (Fin (cut2epSdCard M₂_ext))),
      IsFC1CombMan3 M₂_ext →
      IsCut2EPPostExcisionSpheres W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ →
      IsCut2EPSphereLidSpec M₂_ext c₁ h_ext (S_sph j) (ι_sph₂ j)
        usOf tChainOf wChainOf cycLidOf →
      Cut2SBWFanRimSpec M₂_ext c₁ h_ext (S_sph j) (ι_sph₂ j) usOf tChainOf wChainOf :=
by
  have hGetEq : ∀ {α : Type} (l : List α) (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      i = j → l[i]'hi = l[j]'hj := by
    intro _ _ _ _ _ _ h
    subst h
    rfl

  
  have hRimIdx : ∀ {n : ℕ} (u_hat v_hat : Fin n)
      (tChain : List (Fin n × Fin n × Fin n × Fin n))
      (wChain : List (Fin n))
      (hw1 : 1 ≤ wChain.length)
      (htLen : tChain.length = wChain.length + 1),
      let m := wChain.length
      let rim := cut2epEdgeRimSimps u_hat v_hat tChain wChain
      ∃ hLen : rim.length = 2 * m + 1,
        (∀ a : ℕ, ∀ ha : a ≤ m,
          rim[2 * a]'(by dsimp only [m] at ha hLen; omega) =
            zhTetFinset (tChain[a]'(by dsimp only [m] at ha; omega))) ∧
        (∀ a : ℕ, ∀ ha : a < m,
          rim[2 * a + 1]'(by dsimp only [m] at ha hLen; omega) =
            ({u_hat, v_hat, wChain[a]'ha} : Finset (Fin n))) := by
    intro n u_hat v_hat tChain wChain hw1 htLen
    rcases tChain with _ | ⟨t_first, t_rest⟩
    · simp at htLen
    rcases wChain with _ | ⟨w_first, w_rest⟩
    · simp at hw1
    dsimp only
    let tC := t_first :: t_rest
    let wC := w_first :: w_rest
    let m := wC.length
    have hm_def : m = wC.length := rfl
    have htC_def : tC.length = wC.length + 1 := htLen
    have hm1 : 1 ≤ m := hw1
    have htC_len : tC.length = m + 1 := htLen
    let init : List (Finset (Fin n)) := [zhTetFinset t_first, {u_hat, v_hat, w_first}]
    let g : ℕ → List (Finset (Fin n)) := fun k =>
      if hk : k + 1 < wC.length ∧ k + 1 < tC.length then
        [zhTetFinset (tC[k + 1]'hk.2), {u_hat, v_hat, wC[k + 1]'hk.1}]
      else []
    let mid : List (Finset (Fin n)) := (List.range (wC.length - 1)).flatMap g
    let tail : List (Finset (Fin n)) :=
      if hL : 0 < tC.length then
        [zhTetFinset (tC[tC.length - 1]'(Nat.sub_lt hL Nat.zero_lt_one))]
      else []
    have hRimDef : cut2epEdgeRimSimps u_hat v_hat tC wC = (init ++ mid) ++ tail := rfl
    have htC_pos : 0 < tC.length := by omega
    have hTailEq : tail = [zhTetFinset (tC[tC.length - 1]'(Nat.sub_lt htC_pos Nat.zero_lt_one))] := by
      dsimp only [tail]
      simp only [htC_pos, ↓reduceDIte]
    have hMidInd : ∀ r : ℕ, ∀ hr : r ≤ m - 1,
        let M_r := (List.range r).flatMap g
        M_r.length = 2 * r ∧
        ∀ b : ℕ, ∀ hb : b < r,
          ∀ (he : 2 * b < M_r.length) (ho : 2 * b + 1 < M_r.length),
            M_r[2 * b]'he = zhTetFinset (tC[b + 1]'(by omega)) ∧
            M_r[2 * b + 1]'ho = ({u_hat, v_hat, wC[b + 1]'(by omega)} : Finset (Fin n)) := by
      intro r
      induction r with
      | zero =>
        intro _
        refine ⟨by simp, fun b hb => absurd hb (Nat.not_lt_zero b)⟩
      | succ r ih =>
        intro hr1
        obtain ⟨hLen_r, hIdx_r⟩ := ih (by omega)
        have hMr1 : (List.range (r + 1)).flatMap g = (List.range r).flatMap g ++ g r := by
          simp [List.range_succ, List.flatMap_append]
        have hkr : r + 1 < wC.length ∧ r + 1 < tC.length := by omega
        have hgr : g r = [zhTetFinset (tC[r + 1]'hkr.2), {u_hat, v_hat, wC[r + 1]'hkr.1}] := by
          dsimp only [g]
          simp only [hkr, and_self, ↓reduceDIte]
        have hLen_r1 : ((List.range (r + 1)).flatMap g).length = 2 * (r + 1) := by
          rw [hMr1, List.length_append, hLen_r, hgr]
          simp
          omega
        refine ⟨hLen_r1, fun b hb he ho => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hblt | hbeq
        · have he_sub : 2 * b < ((List.range r).flatMap g).length := by omega
          have ho_sub : 2 * b + 1 < ((List.range r).flatMap g).length := by omega
          obtain ⟨hE_ih, hO_ih⟩ := hIdx_r b hblt he_sub ho_sub
          constructor
          · calc ((List.range (r + 1)).flatMap g)[2 * b]'he
                = ((List.range r).flatMap g ++ g r)[2 * b]'(by rw [← hMr1]; exact he) := by
                    simp only [hMr1]
              _ = ((List.range r).flatMap g)[2 * b]'he_sub :=
                    List.getElem_append_left he_sub
              _ = zhTetFinset (tC[b + 1]'(by omega)) := hE_ih
          · calc ((List.range (r + 1)).flatMap g)[2 * b + 1]'ho
                = ((List.range r).flatMap g ++ g r)[2 * b + 1]'(by rw [← hMr1]; exact ho) := by
                    simp only [hMr1]
              _ = ((List.range r).flatMap g)[2 * b + 1]'ho_sub :=
                    List.getElem_append_left ho_sub
              _ = ({u_hat, v_hat, wC[b + 1]'(by omega)} : Finset (Fin n)) := hO_ih
        · subst hbeq
          have hge_e : ((List.range b).flatMap g).length ≤ 2 * b := by omega
          have hge_o : ((List.range b).flatMap g).length ≤ 2 * b + 1 := by omega
          constructor
          · calc ((List.range (b + 1)).flatMap g)[2 * b]'he
                = ((List.range b).flatMap g ++ g b)[2 * b]'(by rw [← hMr1]; exact he) := by
                    simp only [hMr1]
              _ = (g b)[2 * b - ((List.range b).flatMap g).length]'(by
                    rw [hgr, hLen_r]; simp) :=
                    List.getElem_append_right hge_e
              _ = (g b)[0]'(by rw [hgr]; simp) :=
                    hGetEq (g b) _ 0 _ _ (by omega)
              _ = zhTetFinset (tC[b + 1]'(by omega)) := by
                    simp only [hgr, List.getElem_cons_zero]
          · calc ((List.range (b + 1)).flatMap g)[2 * b + 1]'ho
                = ((List.range b).flatMap g ++ g b)[2 * b + 1]'(by rw [← hMr1]; exact ho) := by
                    simp only [hMr1]
              _ = (g b)[2 * b + 1 - ((List.range b).flatMap g).length]'(by
                    rw [hgr, hLen_r]; simp) :=
                    List.getElem_append_right hge_o
              _ = (g b)[1]'(by rw [hgr]; simp) :=
                    hGetEq (g b) _ 1 _ _ (by omega)
              _ = ({u_hat, v_hat, wC[b + 1]'(by omega)} : Finset (Fin n)) := by
                    simp only [hgr, List.getElem_cons_succ, List.getElem_cons_zero]
    obtain ⟨hMidLen0, hMidIdx⟩ := hMidInd (m - 1) le_rfl
    have hMidLen : mid.length = 2 * (m - 1) := hMidLen0
    have hInitLen : init.length = 2 := rfl
    have hInitMidLen : (init ++ mid).length = 2 * m := by
      rw [List.length_append, hInitLen, hMidLen]
      omega
    have hRimLen : (cut2epEdgeRimSimps u_hat v_hat tC wC).length = 2 * m + 1 := by
      rw [hRimDef, List.length_append, hInitMidLen, hTailEq]
      simp
    refine ⟨hRimLen, ?_, ?_⟩
    · intro a ha
      have ha_m : a ≤ m := ha
      by_cases ha0 : a = 0
      · subst ha0
        have hlt1 : 0 < (init ++ mid).length := by omega
        have hlt2 : 0 < init.length := by omega
        calc (cut2epEdgeRimSimps u_hat v_hat tC wC)[0]'(by omega)
            = ((init ++ mid) ++ tail)[0]'(by rw [← hRimDef]; omega) := by simp only [hRimDef]
          _ = (init ++ mid)[0]'hlt1 := List.getElem_append_left hlt1
          _ = init[0]'hlt2 := List.getElem_append_left hlt2
          _ = zhTetFinset (tC[0]'(by omega)) := rfl
      · by_cases ham : a < m
        · have hlt1 : 2 * a < (init ++ mid).length := by omega
          have hge2 : init.length ≤ 2 * a := by omega
          have hb_lt : a - 1 < m - 1 := by omega
          have he_mid : 2 * (a - 1) < ((List.range (m - 1)).flatMap g).length := by omega
          have ho_mid : 2 * (a - 1) + 1 < ((List.range (m - 1)).flatMap g).length := by omega
          have hMidEv : mid[2 * (a - 1)]'he_mid = zhTetFinset (tC[(a - 1) + 1]'(by omega)) :=
            (hMidIdx (a - 1) hb_lt he_mid ho_mid).1
          calc (cut2epEdgeRimSimps u_hat v_hat tC wC)[2 * a]'(by omega)
              = ((init ++ mid) ++ tail)[2 * a]'(by rw [← hRimDef]; omega) := by simp only [hRimDef]
            _ = (init ++ mid)[2 * a]'hlt1 := List.getElem_append_left hlt1
            _ = mid[2 * a - init.length]'(by omega) := List.getElem_append_right hge2
            _ = mid[2 * (a - 1)]'he_mid := hGetEq mid _ _ _ _ (by omega)
            _ = zhTetFinset (tC[(a - 1) + 1]'(by omega)) := hMidEv
            _ = zhTetFinset (tC[a]'(by omega)) :=
                  congrArg zhTetFinset (hGetEq tC _ _ _ _ (by omega))
        · have ha_eq : a = m := by omega
          subst ha_eq
          have hge1 : (init ++ mid).length ≤ 2 * m := by omega
          have hTailLen : tail.length = 1 := by rw [hTailEq]; simp
          calc (cut2epEdgeRimSimps u_hat v_hat tC wC)[2 * m]'(by omega)
              = ((init ++ mid) ++ tail)[2 * m]'(by rw [← hRimDef]; omega) := by simp only [hRimDef]
            _ = tail[2 * m - (init ++ mid).length]'(by omega) :=
                  List.getElem_append_right hge1
            _ = tail[0]'(by omega) := hGetEq tail _ 0 _ _ (by omega)
            _ = zhTetFinset (tC[tC.length - 1]'(Nat.sub_lt htC_pos Nat.zero_lt_one)) := by
                  simp only [hTailEq, List.getElem_cons_zero]
            _ = zhTetFinset (tC[m]'(by omega)) :=
                  congrArg zhTetFinset (hGetEq tC _ _ _ _ (by omega))
    · intro a ha
      have ha_m : a < m := ha
      by_cases ha0 : a = 0
      · subst ha0
        have hlt1 : 1 < (init ++ mid).length := by omega
        have hlt2 : 1 < init.length := by omega
        calc (cut2epEdgeRimSimps u_hat v_hat tC wC)[1]'(by omega)
            = ((init ++ mid) ++ tail)[1]'(by rw [← hRimDef]; omega) := by simp only [hRimDef]
          _ = (init ++ mid)[1]'hlt1 := List.getElem_append_left hlt1
          _ = init[1]'hlt2 := List.getElem_append_left hlt2
          _ = ({u_hat, v_hat, wC[0]'ha} : Finset (Fin n)) := rfl
      · have hlt1 : 2 * a + 1 < (init ++ mid).length := by omega
        have hge2 : init.length ≤ 2 * a + 1 := by omega
        have hb_lt : a - 1 < m - 1 := by omega
        have he_mid : 2 * (a - 1) < ((List.range (m - 1)).flatMap g).length := by omega
        have ho_mid : 2 * (a - 1) + 1 < ((List.range (m - 1)).flatMap g).length := by omega
        have hMidOd : mid[2 * (a - 1) + 1]'ho_mid =
            ({u_hat, v_hat, wC[(a - 1) + 1]'(by omega)} : Finset (Fin n)) :=
          (hMidIdx (a - 1) hb_lt he_mid ho_mid).2
        have hwEq : wC[(a - 1) + 1]'(by omega) = wC[a]'ha :=
          hGetEq wC _ _ _ _ (by omega)
        calc (cut2epEdgeRimSimps u_hat v_hat tC wC)[2 * a + 1]'(by omega)
            = ((init ++ mid) ++ tail)[2 * a + 1]'(by rw [← hRimDef]; omega) := by simp only [hRimDef]
          _ = (init ++ mid)[2 * a + 1]'hlt1 := List.getElem_append_left hlt1
          _ = mid[2 * a + 1 - init.length]'(by omega) := List.getElem_append_right hge2
          _ = mid[2 * (a - 1) + 1]'ho_mid := hGetEq mid _ _ _ _ (by omega)
          _ = ({u_hat, v_hat, wC[(a - 1) + 1]'(by omega)} : Finset (Fin n)) := hMidOd
          _ = ({u_hat, v_hat, wC[a]'ha} : Finset (Fin n)) := by rw [hwEq]

  constructor
  · 
    refine ⟨?_, ?_, ?_⟩
    · 
      intro N_dim n pts hn1 hn
      have hnot_le1 : ¬ pts.length ≤ 1 := by omega
      have hnsub : pts.length - 1 = n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      let sFn : ℝ → ℝ := fun u => max 0 (min (n : ℝ) ((n : ℝ) * u))
      have hEval : ∀ u : ℝ,
          let s := sFn u
          let k := min (n - 1) (Int.floor s).toNat
          ∀ (hk : k < pts.length) (hk1 : k + 1 < pts.length),
            cut2sbInterpChain pts u =
              (1 - (s - (k : ℝ))) • (pts[k]'hk) + (s - (k : ℝ)) • (pts[k + 1]'hk1) := by
        intro u s k hk hk1
        unfold cut2sbInterpChain
        simp only [hnot_le1, ↓reduceDIte]
        have hs_eq : max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * u)) = s := by
          dsimp only [s, sFn]
          rw [hnsub]
        have hk_eq : min (pts.length - 1 - 1)
            (Int.floor (max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * u)))).toNat = k := by
          dsimp only [k]
          rw [hs_eq, hnsub]
        have hpt0 : pts[min (pts.length - 1 - 1)
            (Int.floor (max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * u)))).toNat]'(by omega) =
            pts[k]'hk := hGetEq pts _ _ _ _ hk_eq
        have hpt1 : pts[min (pts.length - 1 - 1)
            (Int.floor (max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * u)))).toNat + 1]'(by omega) =
            pts[k + 1]'hk1 := hGetEq pts _ _ _ _ (by omega)
        rw [hpt0, hpt1, hk_eq, hs_eq]

      let cl : ℝ → ℝ := fun u => max 0 (min 1 u)
      have hcl_mem : ∀ u : ℝ, cl u ∈ Set.Icc (0 : ℝ) 1 := by
        intro u
        exact ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 u)⟩
      have hs_clamp : ∀ u : ℝ, sFn (cl u) = sFn u := by
        intro u
        dsimp only [sFn, cl]
        rcases le_total u 0 with hu0 | hu0
        · have hmin1 : min 1 u = u := min_eq_right (by linarith)
          have hmax0 : max 0 u = 0 := max_eq_left hu0
          have hnu : (n : ℝ) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hn_pos) hu0
          have hmin_n : min (n : ℝ) ((n : ℝ) * u) = (n : ℝ) * u := min_eq_right (by linarith)
          rw [hmin1, hmax0, mul_zero, min_eq_right (le_of_lt hn_pos), max_self, hmin_n,
            max_eq_left hnu]
        · rcases le_total u 1 with hu1 | hu1
          · rw [min_eq_right hu1, max_eq_right hu0]
          · have hmin1 : min 1 u = 1 := min_eq_left hu1
            have hmax0 : max (0 : ℝ) 1 = 1 := by norm_num
            have hnu : (n : ℝ) ≤ (n : ℝ) * u := le_mul_of_one_le_right (le_of_lt hn_pos) hu1
            rw [hmin1, hmax0, mul_one, min_self, min_eq_left hnu]
      have hClamp : ∀ u : ℝ, cut2sbInterpChain pts u = cut2sbInterpChain pts (cl u) := by
        intro u
        let s1 := sFn u
        let k1 := min (n - 1) (Int.floor s1).toNat
        have hk1_lt : k1 < pts.length := by dsimp only [k1]; omega
        have hk1_lt1 : k1 + 1 < pts.length := by dsimp only [k1]; omega
        rw [hEval u hk1_lt hk1_lt1]
        let s2 := sFn (cl u)
        let k2 := min (n - 1) (Int.floor s2).toNat
        have hs12 : s2 = s1 := hs_clamp u
        have hk12 : k2 = k1 := by dsimp only [k1, k2]; rw [hs12]
        have hk2_lt : k2 < pts.length := by omega
        have hk2_lt1 : k2 + 1 < pts.length := by omega
        rw [hEval (cl u) hk2_lt hk2_lt1]
        have hp0 : pts[min (n - 1) (Int.floor (sFn u)).toNat]'hk1_lt =
            pts[min (n - 1) (Int.floor (sFn (cl u))).toNat]'hk2_lt :=
          hGetEq pts _ _ _ _ hk12.symm
        have hp1 : pts[min (n - 1) (Int.floor (sFn u)).toNat + 1]'hk1_lt1 =
            pts[min (n - 1) (Int.floor (sFn (cl u))).toNat + 1]'hk2_lt1 :=
          hGetEq pts _ _ _ _ (congrArg (· + 1) hk12.symm)
        rw [hp0, hp1]
        conv_lhs => rw [← hs_clamp u]

      have hSub : ∀ (j : Fin n) (β : ℝ), β ∈ Set.Icc (0 : ℝ) 1 →
          cut2sbInterpChain pts (((j.val : ℝ) + β) / (n : ℝ)) =
            (1 - β) • (pts[j.val]'(by have := j.isLt; omega)) +
              β • (pts[j.val + 1]'(by have := j.isLt; omega)) := by
        intro j β ⟨hβ0, hβ1⟩
        let u := ((j.val : ℝ) + β) / (n : ℝ)
        have hj_lt : j.val < n := j.isLt
        have hj_rle : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj_lt
        have hj_nonneg : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
        have hnu : (n : ℝ) * u = (j.val : ℝ) + β := mul_div_cancel₀ _ hn_ne
        have hs_val : sFn u = (j.val : ℝ) + β := by
          dsimp only [sFn]
          rw [hnu, min_eq_right (by linarith), max_eq_right (by linarith)]
        rcases lt_or_eq_of_le hβ1 with hβ_lt | rfl
        · have hfl : Int.floor (sFn u) = (j.val : ℤ) := by
            rw [hs_val, Int.floor_eq_iff]
            push_cast
            exact ⟨by linarith, by linarith⟩
          have hk_val : min (n - 1) (Int.floor (sFn u)).toNat = j.val := by
            rw [hfl, Int.toNat_natCast]
            exact Nat.min_eq_right (by omega)
          have hk_lt : min (n - 1) (Int.floor (sFn u)).toNat < pts.length := by omega
          have hk1_lt : min (n - 1) (Int.floor (sFn u)).toNat + 1 < pts.length := by omega
          rw [hEval u hk_lt hk1_lt]
          have hp0 : pts[min (n - 1) (Int.floor (sFn u)).toNat]'hk_lt =
              pts[j.val]'(by omega) := hGetEq pts _ _ _ _ hk_val
          have hp1 : pts[min (n - 1) (Int.floor (sFn u)).toNat + 1]'hk1_lt =
              pts[j.val + 1]'(by omega) := hGetEq pts _ _ _ _ (by omega)
          rw [hp0, hp1, hk_val, hs_val]
          have hsub : (j.val : ℝ) + β - (j.val : ℝ) = β := by ring
          rw [hsub]
        · by_cases hj1 : j.val + 1 < n
          · have hs_int : sFn u = (((j.val + 1 : ℕ) : ℤ) : ℝ) := by
              rw [hs_val]
              push_cast
              ring
            have hfl : Int.floor (sFn u) = ((j.val + 1 : ℕ) : ℤ) := by
              rw [hs_int, Int.floor_intCast]
            have hk_val : min (n - 1) (Int.floor (sFn u)).toNat = j.val + 1 := by
              rw [hfl, Int.toNat_natCast]
              exact Nat.min_eq_right (by omega)
            have hk_lt : min (n - 1) (Int.floor (sFn u)).toNat < pts.length := by omega
            have hk1_lt : min (n - 1) (Int.floor (sFn u)).toNat + 1 < pts.length := by omega
            rw [hEval u hk_lt hk1_lt]
            have hp0 : pts[min (n - 1) (Int.floor (sFn u)).toNat]'hk_lt =
                pts[j.val + 1]'(by omega) := hGetEq pts _ _ _ _ hk_val
            have hp1 : pts[min (n - 1) (Int.floor (sFn u)).toNat + 1]'hk1_lt =
                pts[j.val + 2]'(by omega) := hGetEq pts _ _ _ _ (by omega)
            rw [hp0, hp1, hk_val, hs_val]
            have hα0 : (j.val : ℝ) + 1 - ((j.val + 1 : ℕ) : ℝ) = 0 := by
              push_cast
              ring
            rw [hα0]
            simp
          · have hj_eq : j.val = n - 1 := by omega
            have hs_int : sFn u = ((n : ℤ) : ℝ) := by
              rw [hs_val, hj_eq, Nat.cast_sub hn1]
              push_cast
              ring
            have hfl : Int.floor (sFn u) = (n : ℤ) := by
              rw [hs_int, Int.floor_intCast]
            have hk_val : min (n - 1) (Int.floor (sFn u)).toNat = j.val := by
              rw [hfl, Int.toNat_natCast, hj_eq]
              exact Nat.min_eq_left (by omega)
            have hk_lt : min (n - 1) (Int.floor (sFn u)).toNat < pts.length := by omega
            have hk1_lt : min (n - 1) (Int.floor (sFn u)).toNat + 1 < pts.length := by omega
            rw [hEval u hk_lt hk1_lt]
            have hp0 : pts[min (n - 1) (Int.floor (sFn u)).toNat]'hk_lt =
                pts[j.val]'(by omega) := hGetEq pts _ _ _ _ hk_val
            have hp1 : pts[min (n - 1) (Int.floor (sFn u)).toNat + 1]'hk1_lt =
                pts[j.val + 1]'(by omega) := hGetEq pts _ _ _ _ (by omega)
            rw [hp0, hp1, hk_val, hs_val]
            have hα1 : (j.val : ℝ) + 1 - (j.val : ℝ) = 1 := by ring
            rw [hα1]

      have hAt0 : cut2sbInterpChain pts 0 = pts[0]'(by omega) := by
        have h0 := hSub ⟨0, hn1⟩ 0 ⟨le_rfl, by norm_num⟩
        have hu0 : (((0 : ℕ) : ℝ) + 0) / (n : ℝ) = 0 := by simp
        rw [hu0] at h0
        simpa using h0

      have hAt1 : cut2sbInterpChain pts 1 = pts[n]'(by omega) := by
        have h1 := hSub ⟨n - 1, by omega⟩ 1 ⟨by norm_num, le_rfl⟩
        have hu1 : (((n - 1 : ℕ) : ℝ) + 1) / (n : ℝ) = 1 := by
          rw [Nat.cast_sub hn1, Nat.cast_one, sub_add_cancel, div_self hn_ne]
        rw [hu1] at h1
        have hp_n : pts[(n - 1) + 1]'(by omega) = pts[n]'(by omega) :=
          hGetEq pts _ _ _ _ (by omega)
        rw [sub_self, zero_smul, zero_add, one_smul] at h1
        exact h1.trans hp_n

      let I : Fin n → Set ℝ := fun j =>
        Set.Icc ((j.val : ℝ) / (n : ℝ)) (((j.val : ℝ) + 1) / (n : ℝ))
      have hCov : Set.Icc (0 : ℝ) 1 = ⋃ j : Fin n, I j := by
        ext u
        simp only [Set.mem_Icc, Set.mem_iUnion, I]
        constructor
        · rintro ⟨hu0, hu1⟩
          rcases lt_or_eq_of_le hu1 with hlt1 | rfl
          · have hnu0 : 0 ≤ (n : ℝ) * u := mul_nonneg (le_of_lt hn_pos) hu0
            have hnu_lt : (n : ℝ) * u < (n : ℝ) := by
              calc (n : ℝ) * u < (n : ℝ) * 1 := mul_lt_mul_of_pos_left hlt1 hn_pos
                _ = (n : ℝ) := mul_one _
            let z := Int.floor ((n : ℝ) * u)
            have hz0 : 0 ≤ z := Int.floor_nonneg.mpr hnu0
            let m_idx := z.toNat
            have hm_cast : (m_idx : ℝ) = (z : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg hz0
            have hm_le_nu : (m_idx : ℝ) ≤ (n : ℝ) * u := by
              rw [hm_cast]
              exact Int.floor_le _
            have hnu_lt_m1 : (n : ℝ) * u < (m_idx : ℝ) + 1 := by
              rw [hm_cast]
              exact Int.lt_floor_add_one _
            have hm_lt_n : m_idx < n := by
              have hr : (m_idx : ℝ) < (n : ℝ) := lt_of_le_of_lt hm_le_nu hnu_lt
              exact_mod_cast hr
            refine ⟨⟨m_idx, hm_lt_n⟩, ?_, ?_⟩
            · exact (div_le_iff₀ hn_pos).mpr (by linarith)
            · exact (le_div_iff₀ hn_pos).mpr (by linarith)
          · refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
            · rw [div_le_one hn_pos]
              have hle : (n - 1 : ℕ) ≤ n := Nat.sub_le n 1
              exact_mod_cast hle
            · rw [Nat.cast_sub hn1, Nat.cast_one, sub_add_cancel, div_self hn_ne]
        · rintro ⟨j, hlo, hhi⟩
          have hj0 : (0 : ℝ) ≤ (j.val : ℝ) / (n : ℝ) :=
            div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
          have hj1 : ((j.val : ℝ) + 1) / (n : ℝ) ≤ 1 := by
            rw [div_le_iff₀ hn_pos, one_mul]
            exact_mod_cast j.isLt
          exact ⟨le_trans hj0 hlo, le_trans hhi hj1⟩

      have hCont_Ij : ∀ j : Fin n, ContinuousOn (cut2sbInterpChain pts) (I j) := by
        intro j
        let f_j : ℝ → (Fin N_dim → ℝ) := fun u =>
          (1 - ((n : ℝ) * u - (j.val : ℝ))) • (pts[j.val]'(by have := j.isLt; omega)) +
            ((n : ℝ) * u - (j.val : ℝ)) • (pts[j.val + 1]'(by have := j.isLt; omega))
        have hf_cont : Continuous f_j := by
          have hlin : Continuous (fun u : ℝ => (n : ℝ) * u - (j.val : ℝ)) :=
            (continuous_const.mul continuous_id).sub continuous_const
          exact ((continuous_const.sub hlin).smul continuous_const).add
            (hlin.smul continuous_const)
        refine hf_cont.continuousOn.congr fun u hu => ?_
        rcases hu with ⟨hlo, hhi⟩
        have hnu_lo : (j.val : ℝ) ≤ (n : ℝ) * u := by
          have := (div_le_iff₀ hn_pos).mp hlo
          linarith
        have hnu_hi : (n : ℝ) * u ≤ (j.val : ℝ) + 1 := by
          have := (le_div_iff₀ hn_pos).mp hhi
          linarith
        let β := (n : ℝ) * u - (j.val : ℝ)
        have hβ : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [β]; linarith, by dsimp only [β]; linarith⟩
        have hu_eq : ((j.val : ℝ) + β) / (n : ℝ) = u := by
          dsimp only [β]
          rw [add_sub_cancel, mul_div_cancel_left₀ u hn_ne]
        calc cut2sbInterpChain pts u
            = cut2sbInterpChain pts (((j.val : ℝ) + β) / (n : ℝ)) := by rw [hu_eq]
          _ = f_j u := hSub j β hβ

      have hCont_Icc : ContinuousOn (cut2sbInterpChain pts) (Set.Icc (0 : ℝ) 1) := by
        rw [hCov]
        exact LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite I)
          (fun _ => isClosed_Icc) hCont_Ij

      have hCont_cl : Continuous cl :=
        continuous_const.max (continuous_const.min continuous_id)
      have hCont : Continuous (cut2sbInterpChain pts) := by
        have hEqComp : cut2sbInterpChain pts = (cut2sbInterpChain pts) ∘ cl := by
          funext u
          exact hClamp u
        rw [hEqComp]
        exact hCont_Icc.comp_continuous hCont_cl hcl_mem

      have hBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖cut2sbInterpChain pts u‖ ≤ C := by
        have hne_Icc : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
        obtain ⟨u_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne_Icc
          (continuous_norm.comp hCont).continuousOn
        have hmax' : ∀ v ∈ Set.Icc (0 : ℝ) 1,
            ‖cut2sbInterpChain pts v‖ ≤ ‖cut2sbInterpChain pts u_max‖ :=
          isMaxOn_iff.mp hmax
        refine ⟨‖cut2sbInterpChain pts u_max‖, norm_nonneg _, fun u => ?_⟩
        rw [hClamp u]
        exact hmax' (cl u) (hcl_mem u)

      have hImg : cut2sbInterpChain pts '' Set.Icc (0 : ℝ) 1 =
          ⋃ j : Fin n,
            segment ℝ (pts[j.val]'(by have := j.isLt; omega))
                      (pts[j.val + 1]'(by have := j.isLt; omega)) := by
        rw [hCov, Set.image_iUnion]
        refine Set.iUnion_congr fun j => ?_
        rw [segment_eq_image ℝ]
        ext y
        constructor
        · rintro ⟨u, ⟨hlo, hhi⟩, rfl⟩
          have hnu_lo : (j.val : ℝ) ≤ (n : ℝ) * u := by
            have := (div_le_iff₀ hn_pos).mp hlo
            linarith
          have hnu_hi : (n : ℝ) * u ≤ (j.val : ℝ) + 1 := by
            have := (le_div_iff₀ hn_pos).mp hhi
            linarith
          let β := (n : ℝ) * u - (j.val : ℝ)
          have hβ : β ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by dsimp only [β]; linarith, by dsimp only [β]; linarith⟩
          have hu_eq : u = ((j.val : ℝ) + β) / (n : ℝ) := by
            dsimp only [β]
            rw [add_sub_cancel, mul_div_cancel_left₀ u hn_ne]
          refine ⟨β, hβ, ?_⟩
          rw [hu_eq, hSub j β hβ]
        · rintro ⟨β, ⟨hβ0, hβ1⟩, rfl⟩
          let u := ((j.val : ℝ) + β) / (n : ℝ)
          have hu_mem : u ∈ I j := by
            dsimp only [I, u]
            exact ⟨div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos),
              div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)⟩
          exact ⟨u, hu_mem, hSub j β ⟨hβ0, hβ1⟩⟩

      exact ⟨hAt0, hAt1, hSub, hCont, hBound, hImg⟩

    · 
      intro n u_hat v_hat tChain wChain hw1 htLen
      dsimp only
      let m := wChain.length
      let rim := cut2epEdgeRimSimps u_hat v_hat tChain wChain
      have hm_def : m = wChain.length := rfl
      obtain ⟨hLen, hEven, hOdd⟩ := hRimIdx u_hat v_hat tChain wChain hw1 htLen
      have hRimLen : rim.length = 2 * m + 1 := hLen
      have hRevGen : ∀ (u' v' : Fin n),
          (∀ x : Fin n, ({u', v', x} : Finset (Fin n)) = {u_hat, v_hat, x}) →
          cut2epEdgeRimSimps u' v' tChain.reverse wChain.reverse = rim.reverse := by
        intro u' v' hPair3
        have hwRev1 : 1 ≤ wChain.reverse.length := by simp [hw1]
        have htRevLen : tChain.reverse.length = wChain.reverse.length + 1 := by simp [htLen]
        obtain ⟨hLenR, hEvenR, hOddR⟩ :=
          hRimIdx u' v' tChain.reverse wChain.reverse hwRev1 htRevLen
        have hLenEq : (cut2epEdgeRimSimps u' v' tChain.reverse wChain.reverse).length =
            rim.reverse.length := by
          rw [hLenR, List.length_reverse, List.length_reverse, hRimLen, hm_def]
        refine List.ext_getElem hLenEq fun i hi1 hi2 => ?_
        have hi_lt : i < 2 * m + 1 := by
          rw [List.length_reverse, hRimLen] at hi2
          exact hi2
        rw [List.getElem_reverse]
        rcases Nat.mod_two_eq_zero_or_one i with h_ev | h_od
        · let a := i / 2
          have hi_eq : i = 2 * a := by omega
          have ha_le : a ≤ m := by omega
          have ha_rev : a ≤ wChain.reverse.length := by simp; omega
          have hma_le : m - a ≤ wChain.length := by omega
          have hLHS : (cut2epEdgeRimSimps u' v' tChain.reverse wChain.reverse)[i]'hi1 =
              zhTetFinset (tChain[m - a]'(by omega)) := by
            calc (cut2epEdgeRimSimps u' v' tChain.reverse wChain.reverse)[i]'hi1
                = (cut2epEdgeRimSimps u' v' tChain.reverse wChain.reverse)[2 * a]'(by omega) :=
                    hGetEq _ _ _ _ _ hi_eq
              _ = zhTetFinset (tChain.reverse[a]'(by simp; omega)) := hEvenR a ha_rev
              _ = zhTetFinset (tChain[tChain.length - 1 - a]'(by omega)) := by
                    rw [List.getElem_reverse]
              _ = zhTetFinset (tChain[m - a]'(by omega)) :=
                    congrArg zhTetFinset (hGetEq tChain _ _ _ _ (by omega))
          have hRHS : rim[rim.length - 1 - i]'(by omega) =
              zhTetFinset (tChain[m - a]'(by omega)) := by
            calc rim[rim.length - 1 - i]'(by omega)
                = rim[2 * (m - a)]'(by omega) := hGetEq rim _ _ _ _ (by omega)
              _ = zhTetFinset (tChain[m - a]'(by omega)) := hEven (m - a) hma_le
          exact hLHS.trans hRHS.symm
        · let a := i / 2
          have hi_eq : i = 2 * a + 1 := by omega
          have ha_lt : a < m := by omega
          have ha_rev : a < wChain.reverse.length := by simp; omega
          have hma_lt : m - 1 - a < wChain.length := by omega
          have hw_eq : wChain[wChain.length - 1 - a]'(by omega) =
              wChain[m - 1 - a]'hma_lt := hGetEq wChain _ _ _ _ (by omega)
          have hLHS : (cut2epEdgeRimSimps u' v' tChain.reverse wChain.reverse)[i]'hi1 =
              ({u_hat, v_hat, wChain[m - 1 - a]'hma_lt} : Finset (Fin n)) := by
            calc (cut2epEdgeRimSimps u' v' tChain.reverse wChain.reverse)[i]'hi1
                = (cut2epEdgeRimSimps u' v' tChain.reverse wChain.reverse)[2 * a + 1]'(by omega) :=
                    hGetEq _ _ _ _ _ hi_eq
              _ = ({u', v', wChain.reverse[a]'ha_rev} : Finset (Fin n)) := hOddR a ha_rev
              _ = ({u_hat, v_hat, wChain.reverse[a]'ha_rev} : Finset (Fin n)) :=
                    hPair3 _
              _ = ({u_hat, v_hat, wChain[m - 1 - a]'hma_lt} : Finset (Fin n)) := by
                    rw [List.getElem_reverse, hw_eq]
          have hRHS : rim[rim.length - 1 - i]'(by omega) =
              ({u_hat, v_hat, wChain[m - 1 - a]'hma_lt} : Finset (Fin n)) := by
            calc rim[rim.length - 1 - i]'(by omega)
                = rim[2 * (m - 1 - a) + 1]'(by omega) := hGetEq rim _ _ _ _ (by omega)
              _ = ({u_hat, v_hat, wChain[m - 1 - a]'hma_lt} : Finset (Fin n)) :=
                    hOdd (m - 1 - a) hma_lt
          exact hLHS.trans hRHS.symm

      have hTakeDrop1 : (rim.reverse.take (m + 1)).reverse = rim.drop m := by
        have hL1 : (rim.reverse.take (m + 1)).reverse.length = m + 1 := by
          simp only [List.length_reverse, List.length_take]
          omega
        have hL2 : (rim.drop m).length = m + 1 := by
          simp only [List.length_drop]
          omega
        refine List.ext_getElem (hL1.trans hL2.symm) fun r hr1 hr2 => ?_
        rw [List.getElem_reverse, List.getElem_take, List.getElem_reverse, List.getElem_drop]
        refine hGetEq rim _ _ _ _ ?_
        have hLT : (rim.reverse.take (m + 1)).length = m + 1 := by
          simp only [List.length_take, List.length_reverse]
          omega
        omega

      have hTakeDrop2 : rim.reverse.drop m = (rim.take (m + 1)).reverse := by
        have hL1 : (rim.reverse.drop m).length = m + 1 := by
          simp only [List.length_drop, List.length_reverse]
          omega
        have hL2 : (rim.take (m + 1)).reverse.length = m + 1 := by
          simp only [List.length_reverse, List.length_take]
          omega
        refine List.ext_getElem (hL1.trans hL2.symm) fun r hr1 hr2 => ?_
        rw [List.getElem_drop, List.getElem_reverse, List.getElem_reverse, List.getElem_take]
        refine hGetEq rim _ _ _ _ ?_
        have hLT : (rim.take (m + 1)).length = m + 1 := by
          simp only [List.length_take]
          omega
        omega

      exact ⟨⟨hLen, hEven, hOdd⟩,
        hRevGen v_hat u_hat (fun x => Finset.insert_comm v_hat u_hat {x}),
        hRevGen u_hat v_hat (fun _ => rfl),
        hTakeDrop1,
        hTakeDrop2⟩

    · 
      intro α _instDec d Ls hd1 hLen2 hGlue
      dsimp only
      let C := (List.finRange d).flatMap (fun k => (Ls k).dropLast)
      let blk : ℕ → List α := fun i => if hi : i < d then (Ls ⟨i, hi⟩).dropLast else []
      let zNext : Fin d → α := fun k =>
        (Ls ⟨(k.val + 1) % d, Nat.mod_lt _ hd1⟩)[0]'(by
          have := hLen2 ⟨(k.val + 1) % d, Nat.mod_lt _ hd1⟩; omega)
      have hBlkApp : ∀ k : Fin d, (Ls k).dropLast ++ [zNext k] = Ls k := by
        intro k
        have hk2 := hLen2 k
        have hne : Ls k ≠ [] := by
          intro hnil
          rw [hnil] at hk2
          simp at hk2
        have hLast : zNext k = (Ls k).getLast hne := by
          dsimp only [zNext]
          rw [List.getLast_eq_getElem]
          exact (hGlue k (by omega) (by have := hLen2 ⟨(k.val + 1) % d, Nat.mod_lt _ hd1⟩; omega)).symm
        rw [hLast]
        exact List.dropLast_append_getLast hne

      have hFinRangeMap : (List.finRange d).map Fin.val = List.range d := by
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        simp
      have hCEq : C = (List.range d).flatMap blk := by
        rw [← hFinRangeMap, List.flatMap_map]
        dsimp only [C]
        refine List.flatMap_congr fun k _ => ?_
        dsimp only [blk]
        simp only [k.isLt, ↓reduceDIte]

      have hPrefInd : ∀ (m : ℕ) (hm : m < d),
          let P := (List.range (m + 1)).flatMap blk
          let zm := zNext ⟨m, hm⟩
          (1 ≤ P.length ∧
            ∀ h0 : 0 < P.length, P[0]'h0 = (Ls ⟨0, hd1⟩)[0]'(by have := hLen2 ⟨0, hd1⟩; omega)) ∧
          ∀ s : Finset α,
            (∃ (r : ℕ) (hr : r < P.length),
              s = ({P[r]'hr, (P ++ [zm])[r + 1]'(by simp; omega)} : Finset α)) ↔
            (∃ (i : ℕ) (hi : i ≤ m) (j : ℕ) (hj : j + 1 < (Ls ⟨i, by omega⟩).length),
              s = ({(Ls ⟨i, by omega⟩)[j]'(Nat.lt_of_succ_lt hj),
                    (Ls ⟨i, by omega⟩)[j + 1]'hj} : Finset α)) := by
        intro m
        induction m with
        | zero =>
          intro hm0
          dsimp only
          have hP0 : (List.range (0 + 1)).flatMap blk = (Ls ⟨0, hd1⟩).dropLast := by
            change (if hi : 0 < d then (Ls ⟨0, hi⟩).dropLast else []) ++ [] = (Ls ⟨0, hd1⟩).dropLast
            rw [List.append_nil]
            split_ifs
            rfl
          have hApp0 : (List.range (0 + 1)).flatMap blk ++ [zNext ⟨0, hm0⟩] = Ls ⟨0, hd1⟩ := by
            rw [hP0]
            exact hBlkApp ⟨0, hd1⟩
          have hL0 : ((List.range (0 + 1)).flatMap blk).length = (Ls ⟨0, hd1⟩).length - 1 := by
            rw [hP0, List.length_dropLast]
          have h2_0 := hLen2 ⟨0, hd1⟩
          refine ⟨⟨by omega, fun h0 => ?_⟩, fun s => ?_⟩
          · calc ((List.range (0 + 1)).flatMap blk)[0]'h0
                = ((Ls ⟨0, hd1⟩).dropLast)[0]'(by rw [← hP0]; exact h0) := by simp only [hP0]
              _ = (Ls ⟨0, hd1⟩)[0]'(by omega) := List.getElem_dropLast _
          · constructor
            · rintro ⟨r, hr, rfl⟩
              have hr_lt : r + 1 < (Ls ⟨0, hd1⟩).length := by omega
              have he0 : ((List.range (0 + 1)).flatMap blk)[r]'hr =
                  (Ls ⟨0, hd1⟩)[r]'(Nat.lt_of_succ_lt hr_lt) := by
                calc ((List.range (0 + 1)).flatMap blk)[r]'hr
                    = ((Ls ⟨0, hd1⟩).dropLast)[r]'(by rw [← hP0]; exact hr) := by simp only [hP0]
                  _ = (Ls ⟨0, hd1⟩)[r]'(Nat.lt_of_succ_lt hr_lt) := List.getElem_dropLast _
              have he1 : (((List.range (0 + 1)).flatMap blk) ++ [zNext ⟨0, hm0⟩])[r + 1]'(by
                  rw [List.length_append, List.length_singleton]; omega) =
                  (Ls ⟨0, hd1⟩)[r + 1]'hr_lt := by
                simp only [hApp0]
              refine ⟨0, le_rfl, r, hr_lt, ?_⟩
              rw [he0, he1]
            · rintro ⟨i, hi, j, hj, rfl⟩
              have hi0 : i = 0 := by omega
              subst hi0
              have hj_P : j < ((List.range (0 + 1)).flatMap blk).length := by omega
              have he0 : ((List.range (0 + 1)).flatMap blk)[j]'hj_P =
                  (Ls ⟨0, hd1⟩)[j]'(Nat.lt_of_succ_lt hj) := by
                calc ((List.range (0 + 1)).flatMap blk)[j]'hj_P
                    = ((Ls ⟨0, hd1⟩).dropLast)[j]'(by rw [← hP0]; exact hj_P) := by simp only [hP0]
                  _ = (Ls ⟨0, hd1⟩)[j]'(Nat.lt_of_succ_lt hj) := List.getElem_dropLast _
              have he1 : (((List.range (0 + 1)).flatMap blk) ++ [zNext ⟨0, hm0⟩])[j + 1]'(by
                  rw [List.length_append, List.length_singleton]; omega) =
                  (Ls ⟨0, hd1⟩)[j + 1]'hj := by
                simp only [hApp0]
              refine ⟨j, hj_P, ?_⟩
              rw [he0, he1]
        | succ m ih =>
          intro hm1
          dsimp only
          have hm_lt : m < d := Nat.lt_of_succ_lt hm1
          obtain ⟨⟨hP_len1, hP_0⟩, hP_iff⟩ := ih hm_lt
          let P_m := (List.range (m + 1)).flatMap blk
          have hPm_eq : P_m.length = ((List.range (m + 1)).flatMap blk).length := rfl
          have hPm_len : 1 ≤ P_m.length := hP_len1
          let k1 : Fin d := ⟨m + 1, hm1⟩
          have hP_m1 : (List.range (m + 1 + 1)).flatMap blk = P_m ++ (Ls k1).dropLast := by
            rw [List.range_succ, List.flatMap_append]
            have hsing : [m + 1].flatMap blk = (Ls k1).dropLast := by
              change (if hi : m + 1 < d then (Ls ⟨m + 1, hi⟩).dropLast else []) ++ [] =
                (Ls k1).dropLast
              rw [List.append_nil]
              split_ifs
              rfl
            rw [hsing]
          have hApp_m1 : (List.range (m + 1 + 1)).flatMap blk ++ [zNext k1] = P_m ++ Ls k1 := by
            rw [hP_m1, List.append_assoc, hBlkApp k1]
          have hk1_len2 := hLen2 k1
          have hzm_eq : zNext ⟨m, hm_lt⟩ = (Ls k1)[0]'(by omega) := by
            have hfin_eq : (⟨(m + 1) % d, Nat.mod_lt _ hd1⟩ : Fin d) = k1 :=
              Fin.ext (Nat.mod_eq_of_lt hm1)
            simp only [zNext, hfin_eq]
          have hLen_m1 : ((List.range (m + 1 + 1)).flatMap blk).length =
              P_m.length + ((Ls k1).length - 1) := by
            rw [hP_m1, List.length_append, List.length_dropLast]
          have hStepLeft : ∀ (r : ℕ) (hr : r < P_m.length),
              (P_m ++ Ls k1)[r + 1]'(by rw [List.length_append]; omega) =
                (P_m ++ [zNext ⟨m, hm_lt⟩])[r + 1]'(by simp; omega) := by
            intro r hr
            by_cases hr1 : r + 1 < P_m.length
            · rw [List.getElem_append_left hr1, List.getElem_append_left hr1]
            · have hr_eq : r + 1 = P_m.length := by omega
              have hge : P_m.length ≤ r + 1 := by omega
              rw [List.getElem_append_right hge, List.getElem_append_right hge]
              have hsub0 : r + 1 - P_m.length = 0 := by omega
              have hL : (Ls k1)[r + 1 - P_m.length]'(by omega) = (Ls k1)[0]'(by omega) :=
                hGetEq (Ls k1) _ 0 _ _ hsub0
              have hR : ([zNext ⟨m, hm_lt⟩] : List α)[r + 1 - P_m.length]'(by simp; omega) =
                  zNext ⟨m, hm_lt⟩ := by simp [hsub0]
              rw [hL, hR, hzm_eq]
          refine ⟨⟨by omega, fun h0 => ?_⟩, fun s => ?_⟩
          · have h0_Pm : 0 < P_m.length := by omega
            calc ((List.range (m + 1 + 1)).flatMap blk)[0]'h0
                = (P_m ++ (Ls k1).dropLast)[0]'(by rw [← hP_m1]; exact h0) := by simp only [hP_m1]
              _ = P_m[0]'h0_Pm := List.getElem_append_left h0_Pm
              _ = (Ls ⟨0, hd1⟩)[0]'(by have := hLen2 ⟨0, hd1⟩; omega) := hP_0 h0_Pm
          · constructor
            · rintro ⟨r, hr, rfl⟩
              by_cases hr_lt : r < P_m.length
              · have he0 : ((List.range (m + 1 + 1)).flatMap blk)[r]'hr = P_m[r]'hr_lt := by
                  calc ((List.range (m + 1 + 1)).flatMap blk)[r]'hr
                      = (P_m ++ (Ls k1).dropLast)[r]'(by rw [← hP_m1]; exact hr) := by
                          simp only [hP_m1]
                    _ = P_m[r]'hr_lt := List.getElem_append_left hr_lt
                have he1 : (((List.range (m + 1 + 1)).flatMap blk) ++ [zNext k1])[r + 1]'(by
                    rw [List.length_append, List.length_singleton]; omega) =
                    (P_m ++ [zNext ⟨m, hm_lt⟩])[r + 1]'(by simp; omega) := by
                  calc (((List.range (m + 1 + 1)).flatMap blk) ++ [zNext k1])[r + 1]'(by
                        rw [List.length_append, List.length_singleton]; omega)
                      = (P_m ++ Ls k1)[r + 1]'(by rw [List.length_append]; omega) := by
                          simp only [hApp_m1]
                    _ = (P_m ++ [zNext ⟨m, hm_lt⟩])[r + 1]'(by simp; omega) := hStepLeft r hr_lt
                rw [he0, he1]
                obtain ⟨i, hi, j, hj, hs_eq⟩ := (hP_iff _).mp ⟨r, hr_lt, rfl⟩
                exact ⟨i, Nat.le_succ_of_le hi, j, hj, hs_eq⟩
              · have hge : P_m.length ≤ r := Nat.le_of_not_lt hr_lt
                let j := r - P_m.length
                have hj_lt : j + 1 < (Ls k1).length := by omega
                have hj_dl : j < (Ls k1).dropLast.length := by
                  rw [List.length_dropLast]; omega
                have he0 : ((List.range (m + 1 + 1)).flatMap blk)[r]'hr =
                    (Ls k1)[j]'(Nat.lt_of_succ_lt hj_lt) := by
                  calc ((List.range (m + 1 + 1)).flatMap blk)[r]'hr
                      = (P_m ++ (Ls k1).dropLast)[r]'(by rw [← hP_m1]; exact hr) := by
                          simp only [hP_m1]
                    _ = ((Ls k1).dropLast)[j]'hj_dl := List.getElem_append_right hge
                    _ = (Ls k1)[j]'(Nat.lt_of_succ_lt hj_lt) := List.getElem_dropLast _
                have he1 : (((List.range (m + 1 + 1)).flatMap blk) ++ [zNext k1])[r + 1]'(by
                    rw [List.length_append, List.length_singleton]; omega) =
                    (Ls k1)[j + 1]'hj_lt := by
                  have hge1 : P_m.length ≤ r + 1 := by omega
                  calc (((List.range (m + 1 + 1)).flatMap blk) ++ [zNext k1])[r + 1]'(by
                        rw [List.length_append, List.length_singleton]; omega)
                      = (P_m ++ Ls k1)[r + 1]'(by rw [List.length_append]; omega) := by
                          simp only [hApp_m1]
                    _ = (Ls k1)[r + 1 - P_m.length]'(by omega) := List.getElem_append_right hge1
                    _ = (Ls k1)[j + 1]'hj_lt := hGetEq (Ls k1) _ _ _ _ (by omega)
                refine ⟨m + 1, le_rfl, j, hj_lt, ?_⟩
                rw [he0, he1]
            · rintro ⟨i, hi, j, hj, rfl⟩
              rcases Nat.lt_or_eq_of_le hi with hi_lt | rfl
              · have hi_le : i ≤ m := Nat.le_of_lt_succ hi_lt
                obtain ⟨r, hr_Pm, hs_eq⟩ := (hP_iff _).mpr ⟨i, hi_le, j, hj, rfl⟩
                have hr_m1 : r < ((List.range (m + 1 + 1)).flatMap blk).length := by omega
                have he0 : ((List.range (m + 1 + 1)).flatMap blk)[r]'hr_m1 = P_m[r]'hr_Pm := by
                  calc ((List.range (m + 1 + 1)).flatMap blk)[r]'hr_m1
                      = (P_m ++ (Ls k1).dropLast)[r]'(by rw [← hP_m1]; exact hr_m1) := by
                          simp only [hP_m1]
                    _ = P_m[r]'hr_Pm := List.getElem_append_left hr_Pm
                have he1 : (((List.range (m + 1 + 1)).flatMap blk) ++ [zNext k1])[r + 1]'(by
                    rw [List.length_append, List.length_singleton]; omega) =
                    (P_m ++ [zNext ⟨m, hm_lt⟩])[r + 1]'(by simp; omega) := by
                  calc (((List.range (m + 1 + 1)).flatMap blk) ++ [zNext k1])[r + 1]'(by
                        rw [List.length_append, List.length_singleton]; omega)
                      = (P_m ++ Ls k1)[r + 1]'(by rw [List.length_append]; omega) := by
                          simp only [hApp_m1]
                    _ = (P_m ++ [zNext ⟨m, hm_lt⟩])[r + 1]'(by simp; omega) := hStepLeft r hr_Pm
                refine ⟨r, hr_m1, ?_⟩
                rw [he0, he1, ← hs_eq]
              · let r := P_m.length + j
                have hr_m1 : r < ((List.range (m + 1 + 1)).flatMap blk).length := by
                  rw [hLen_m1]
                  dsimp only [r, k1]
                  omega
                have hge : P_m.length ≤ r := Nat.le_add_right _ _
                have hj_dl : r - P_m.length < (Ls k1).dropLast.length := by
                  rw [List.length_dropLast]; omega
                have he0 : ((List.range (m + 1 + 1)).flatMap blk)[r]'hr_m1 =
                    (Ls k1)[j]'(Nat.lt_of_succ_lt hj) := by
                  calc ((List.range (m + 1 + 1)).flatMap blk)[r]'hr_m1
                      = (P_m ++ (Ls k1).dropLast)[r]'(by rw [← hP_m1]; exact hr_m1) := by
                          simp only [hP_m1]
                    _ = ((Ls k1).dropLast)[r - P_m.length]'hj_dl := List.getElem_append_right hge
                    _ = (Ls k1)[r - P_m.length]'(by omega) := List.getElem_dropLast _
                    _ = (Ls k1)[j]'(Nat.lt_of_succ_lt hj) := hGetEq (Ls k1) _ _ _ _ (by omega)
                have he1 : (((List.range (m + 1 + 1)).flatMap blk) ++ [zNext k1])[r + 1]'(by
                    rw [List.length_append, List.length_singleton]; omega) =
                    (Ls k1)[j + 1]'hj := by
                  have hge1 : P_m.length ≤ r + 1 := by omega
                  calc (((List.range (m + 1 + 1)).flatMap blk) ++ [zNext k1])[r + 1]'(by
                        rw [List.length_append, List.length_singleton]; omega)
                      = (P_m ++ Ls k1)[r + 1]'(by rw [List.length_append]; omega) := by
                          simp only [hApp_m1]
                    _ = (Ls k1)[r + 1 - P_m.length]'(by omega) := List.getElem_append_right hge1
                    _ = (Ls k1)[j + 1]'hj := hGetEq (Ls k1) _ _ _ _ (by omega)
                refine ⟨r, hr_m1, ?_⟩
                rw [he0, he1]

      have hd_sub : d - 1 < d := by omega
      obtain ⟨⟨hP_len, hP_0⟩, hP_iff⟩ := hPrefInd (d - 1) hd_sub
      have hRange_d : List.range ((d - 1) + 1) = List.range d :=
        congrArg List.range (Nat.sub_add_cancel hd1)
      have hPC_eq : (List.range ((d - 1) + 1)).flatMap blk = C := by
        rw [hRange_d, ← hCEq]
      have hC_pos : 0 < C.length := by rw [← hPC_eq]; exact hP_len
      have hzd_eq : zNext ⟨d - 1, hd_sub⟩ = C[0]'hC_pos := by
        have hC0 : C[0]'hC_pos = (Ls ⟨0, hd1⟩)[0]'(by have := hLen2 ⟨0, hd1⟩; omega) := by
          calc C[0]'hC_pos
              = ((List.range ((d - 1) + 1)).flatMap blk)[0]'(by rw [hPC_eq]; exact hC_pos) := by
                  simp only [hPC_eq]
            _ = (Ls ⟨0, hd1⟩)[0]'(by have := hLen2 ⟨0, hd1⟩; omega) := hP_0 _
        rw [hC0]
        have hmod : (d - 1 + 1) % d = 0 := by rw [Nat.sub_add_cancel hd1, Nat.mod_self]
        have hfin : (⟨(d - 1 + 1) % d, Nat.mod_lt _ hd1⟩ : Fin d) = ⟨0, hd1⟩ := Fin.ext hmod
        simp only [zNext, hfin]
      have hWrap : ∀ (r : ℕ) (hr : r < C.length),
          (C ++ [zNext ⟨d - 1, hd_sub⟩])[r + 1]'(by simp; omega) =
            C[(r + 1) % C.length]'(Nat.mod_lt _ hC_pos) := by
        intro r hr
        by_cases hr1 : r + 1 < C.length
        · rw [List.getElem_append_left hr1]
          exact hGetEq C _ _ _ _ (Nat.mod_eq_of_lt hr1).symm
        · have hr_eq : r + 1 = C.length := by omega
          have hge : C.length ≤ r + 1 := by omega
          have hsub0 : r + 1 - C.length = 0 := by omega
          rw [List.getElem_append_right hge]
          have hR0 : ([zNext ⟨d - 1, hd_sub⟩] : List α)[r + 1 - C.length]'(by simp; omega) =
              zNext ⟨d - 1, hd_sub⟩ := by simp [hsub0]
          rw [hR0, hzd_eq]
          refine hGetEq C 0 ((r + 1) % C.length) hC_pos _ ?_
          rw [hr_eq, Nat.mod_self]

      intro s
      constructor
      · rintro ⟨r, rfl⟩
        have hr_P : r.val < ((List.range ((d - 1) + 1)).flatMap blk).length := by
          rw [hPC_eq]; exact r.isLt
        have he0 : ((List.range ((d - 1) + 1)).flatMap blk)[r.val]'hr_P = C[r.val]'r.isLt := by
          simp only [hPC_eq]
        have he1 : (((List.range ((d - 1) + 1)).flatMap blk) ++ [zNext ⟨d - 1, hd_sub⟩])[r.val + 1]'(by
            rw [List.length_append, List.length_singleton]; omega) =
            C[(r.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) := by
          calc (((List.range ((d - 1) + 1)).flatMap blk) ++ [zNext ⟨d - 1, hd_sub⟩])[r.val + 1]'(by
                rw [List.length_append, List.length_singleton]; omega)
              = (C ++ [zNext ⟨d - 1, hd_sub⟩])[r.val + 1]'(by
                  rw [List.length_append, List.length_singleton]; exact Nat.succ_lt_succ r.isLt) := by
                  simp only [hPC_eq]
            _ = C[(r.val + 1) % C.length]'(Nat.mod_lt _ hC_pos) := hWrap r.val r.isLt
        obtain ⟨i, hi, j, hj, hs_eq⟩ := (hP_iff _).mp ⟨r.val, hr_P, by rw [he0, he1]⟩
        exact ⟨⟨i, by omega⟩, j, hj, hs_eq⟩
      · rintro ⟨k, j, hj, rfl⟩
        obtain ⟨r, hr_P, hs_eq⟩ := (hP_iff _).mpr ⟨k.val, by omega, j, hj, rfl⟩
        have hr_C : r < C.length := by rw [← hPC_eq]; exact hr_P
        have he0 : ((List.range ((d - 1) + 1)).flatMap blk)[r]'hr_P = C[r]'hr_C := by
          simp only [hPC_eq]
        have he1 : (((List.range ((d - 1) + 1)).flatMap blk) ++ [zNext ⟨d - 1, hd_sub⟩])[r + 1]'(by
            rw [List.length_append, List.length_singleton]; omega) =
            C[(r + 1) % C.length]'(Nat.mod_lt _ hC_pos) := by
          calc (((List.range ((d - 1) + 1)).flatMap blk) ++ [zNext ⟨d - 1, hd_sub⟩])[r + 1]'(by
                rw [List.length_append, List.length_singleton]; omega)
              = (C ++ [zNext ⟨d - 1, hd_sub⟩])[r + 1]'(by
                  rw [List.length_append, List.length_singleton]; exact Nat.succ_lt_succ hr_C) := by
                  simp only [hPC_eq]
            _ = C[(r + 1) % C.length]'(Nat.mod_lt _ hC_pos) := hWrap r hr_C
        rw [he0, he1] at hs_eq
        exact ⟨⟨r, hr_C⟩, hs_eq⟩

  · 
    intro W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ j
      usOf tChainOf wChainOf cycLidOf _hFC1 hSph hLid
    let M := M₂_ext
    let S := S_sph j
    let ι_S := ι_sph₂ j
    let V_S : Finset (Fin M.n) := Finset.univ.image ι_S
    have hSurf : IsPBTCClosedOrientSurf2 S := (hSph.1 j).1.1
    have hInj : Function.Injective ι_S := (hSph.1 j).2.1
    have hNoSameDir : ∀ f₁ ∈ S.tris, ∀ f₂ ∈ S.tris, f₁ ≠ f₂ → ∀ a b : Fin S.n,
        ¬ (pbtcTriHasDirEdge f₁ a b = true ∧ pbtcTriHasDirEdge f₂ a b = true) :=
      hSurf.2.2.2.2.2.1
    have hDirUnique : ∀ {f₁ f₂ : Fin S.n × Fin S.n × Fin S.n} {x y : Fin S.n},
        f₁ ∈ S.tris → f₂ ∈ S.tris →
        pbtcTriHasDirEdge f₁ x y = true → pbtcTriHasDirEdge f₂ x y = true → f₁ = f₂ := by
      intro f₁ f₂ x y hf₁ hf₂ hd₁ hd₂
      by_contra hne
      exact hNoSameDir f₁ hf₁ f₂ hf₂ hne x y ⟨hd₁, hd₂⟩

    have hFanIdx : ∀ (u : Fin S.n) (k : Fin (usOf u).length),
        let d := (usOf u).length
        let i_prev := (k.val + d - 1) % d
        let i_cur := k.val
        let i_next := (k.val + 1) % d
        (i_cur ≠ i_prev ∧ i_cur ≠ i_next ∧ i_prev ≠ i_next) ∧
        (i_prev + 1) % d = k.val ∧
        (i_next + d - 1) % d = k.val := by
      intro u k
      let d := (usOf u).length
      have hd3 : 3 ≤ d := (hLid.2.1 u).1
      have hk_lt : k.val < d := k.isLt
      dsimp only
      by_cases hk0 : k.val = 0
      · have hip : (k.val + d - 1) % d = d - 1 := by
          rw [hk0, zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        have hin : (k.val + 1) % d = 1 := by
          rw [hk0, zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hip, hin, hk0]
        refine ⟨⟨by omega, by omega, by omega⟩, ?_, ?_⟩
        · rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        · have h1d : 1 + d - 1 = d := by omega
          rw [h1d, Nat.mod_self]
      · by_cases hk1 : k.val + 1 < d
        · have hkd : k.val + d - 1 = (k.val - 1) + d := by omega
          have hip : (k.val + d - 1) % d = k.val - 1 := by
            rw [hkd, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          have hin : (k.val + 1) % d = k.val + 1 := Nat.mod_eq_of_lt hk1
          rw [hip, hin]
          refine ⟨⟨by omega, by omega, by omega⟩, ?_, ?_⟩
          · rw [Nat.sub_add_cancel (by omega)]
            exact Nat.mod_eq_of_lt hk_lt
          · have hnd : k.val + 1 + d - 1 = k.val + d := by omega
            rw [hnd, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt hk_lt
        · have hk_eq : k.val = d - 1 := by omega
          have hkd : k.val + d - 1 = (d - 2) + d := by omega
          have hip : (k.val + d - 1) % d = d - 2 := by
            rw [hkd, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          have hin : (k.val + 1) % d = 0 := by
            have h1 : k.val + 1 = d := by omega
            rw [h1, Nat.mod_self]
          rw [hip, hin, hk_eq]
          refine ⟨⟨by omega, by omega, by omega⟩, ?_, ?_⟩
          · have h21 : d - 2 + 1 = d - 1 := by omega
            rw [h21]
            exact Nat.mod_eq_of_lt (by omega)
          · rw [zero_add]
            exact Nat.mod_eq_of_lt (by omega)

    have hSectorHalf : ∀ (u : Fin S.n) (b : Bool) (k : Fin (usOf u).length),
        let d := (usOf u).length
        let v_prev := (usOf u)[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        let v_cur := (usOf u)[k.val]'k.isLt
        let v_next := (usOf u)[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        let tC := tChainOf u v_cur b
        let wC := wChainOf u v_cur b
        (u ≠ v_cur ∧ u ≠ v_prev ∧ u ≠ v_next ∧
         v_cur ≠ v_prev ∧ v_cur ≠ v_next ∧ v_prev ≠ v_next) ∧
        IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S u v_cur b tC wC ∧
        Cut2SBWHalfChainHyp M c₁ h_ext V_S (ι_S u) (ι_S v_cur) (ι_S v_prev) (ι_S v_next) b tC wC := by
      intro u b k
      let us := usOf u
      let d := us.length
      obtain ⟨hd3, hNodup, hu_not, hFanTri, _⟩ := hLid.2.1 u
      obtain ⟨⟨hne_cp, hne_cn, hne_pn⟩, hip_mod, _⟩ := hFanIdx u k
      let i_prev := (k.val + d - 1) % d
      let i_next := (k.val + 1) % d
      have hip_lt : i_prev < d := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      have hin_lt : i_next < d := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      let v_prev := us[i_prev]'hip_lt
      let v_cur := us[k.val]'k.isLt
      let v_next := us[i_next]'hin_lt
      have hu_vc : u ≠ v_cur := by
        have hmem : v_cur ∈ usOf u := List.getElem_mem k.isLt
        intro h
        rw [← h] at hmem
        exact hu_not hmem
      have hu_vp : u ≠ v_prev := by
        have hmem : v_prev ∈ usOf u := List.getElem_mem hip_lt
        intro h
        rw [← h] at hmem
        exact hu_not hmem
      have hu_vn : u ≠ v_next := by
        have hmem : v_next ∈ usOf u := List.getElem_mem hin_lt
        intro h
        rw [← h] at hmem
        exact hu_not hmem
      have hvc_vp : v_cur ≠ v_prev := fun h =>
        hne_cp ((List.Nodup.getElem_inj_iff hNodup).mp h)
      have hvc_vn : v_cur ≠ v_next := fun h =>
        hne_cn ((List.Nodup.getElem_inj_iff hNodup).mp h)
      have hvp_vn : v_prev ≠ v_next := fun h =>
        hne_pn ((List.Nodup.getElem_inj_iff hNodup).mp h)

      obtain ⟨f_k, ⟨hfk_mem, hfk_set, hfk_dir⟩, _⟩ := hFanTri k
      have hLink : IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S u v_cur b
          (tChainOf u v_cur b) (wChainOf u v_cur b) :=
        (hLid.1 u v_cur ⟨f_k, hfk_mem, hfk_dir⟩ b).1

      let k_prev : Fin d := ⟨i_prev, hip_lt⟩
      obtain ⟨f_km1, ⟨hfkm1_mem, hfkm1_set, hfkm1_dir⟩, _⟩ := hFanTri k_prev
      have hv1_cur : (usOf u)[(k_prev.val + 1) % (usOf u).length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt k_prev.isLt)) = v_cur :=
        hGetEq (usOf u) _ k.val _ k.isLt hip_mod
      have hfkm1_set' : pbtcTriFinset f_km1 = {u, v_prev, v_cur} := by
        rw [hfkm1_set, hv1_cur]
      have hfkm1_dir_vu : pbtcTriHasDirEdge f_km1 v_cur u = true := by
        rcases f_km1 with ⟨x, y, z⟩
        have hvc_in : v_cur ∈ ({x, y, z} : Finset (Fin S.n)) := by
          change v_cur ∈ pbtcTriFinset (x, y, z)
          rw [hfkm1_set']
          simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvc_in
        have hd_uv : (u = x ∧ v_prev = y) ∨ (u = y ∧ v_prev = z) ∨ (u = z ∧ v_prev = x) :=
          of_decide_eq_true hfkm1_dir
        unfold pbtcTriHasDirEdge
        apply decide_eq_true
        dsimp only
        rcases hd_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hvc_in with h | h | h
          · exact False.elim (hu_vc (h1.trans h.symm))
          · exact False.elim (hvc_vp (h.trans h2.symm))
          · exact Or.inr (Or.inr ⟨h, h1⟩)
        · rcases hvc_in with h | h | h
          · exact Or.inl ⟨h, h1⟩
          · exact False.elim (hu_vc (h1.trans h.symm))
          · exact False.elim (hvc_vp (h.trans h2.symm))
        · rcases hvc_in with h | h | h
          · exact False.elim (hvc_vp (h.trans h2.symm))
          · exact Or.inr (Or.inl ⟨h, h1⟩)
          · exact False.elim (hu_vc (h1.trans h.symm))

      let tC := tChainOf u v_cur b
      let wC := wChainOf u v_cur b
      have ⟨hw1, htLen, _htNodup, hwNodup, hwNotVS, htMemSide, _htExh, ht0Spec, htMidSpec, htLSpec⟩ :=
        hLink

      have hHalf : Cut2SBWHalfChainHyp M c₁ h_ext V_S (ι_S u) (ι_S v_cur) (ι_S v_prev) (ι_S v_next)
          b tC wC := by
        refine ⟨Finset.mem_image_of_mem ι_S (Finset.mem_univ u),
          Finset.mem_image_of_mem ι_S (Finset.mem_univ v_cur),
          Finset.mem_image_of_mem ι_S (Finset.mem_univ v_prev),
          Finset.mem_image_of_mem ι_S (Finset.mem_univ v_next),
          hInj.ne hu_vc, hInj.ne hu_vp, hInj.ne hu_vn,
          hInj.ne hvc_vp, hInj.ne hvc_vn, hInj.ne hvp_vn,
          hw1, htLen, hwNodup, hwNotVS,
          fun t ht => ⟨(htMemSide t ht).1, (htMemSide t ht).2.2⟩,
          ?_, htMidSpec, ?_⟩
        · intro h0 ht0
          obtain ⟨f_prev, hf_prev_mem, hf_prev_dir, htet0⟩ := ht0Spec h0 ht0
          have hf_eq : f_prev = f_km1 :=
            hDirUnique hf_prev_mem hfkm1_mem hf_prev_dir hfkm1_dir_vu
          rw [htet0, hf_eq, hfkm1_set']
          ext z
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨a, rfl | rfl | rfl, rfl⟩ | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr rfl))
          · rintro (rfl | rfl | rfl | rfl)
            · exact Or.inl ⟨u, Or.inl rfl, rfl⟩
            · exact Or.inl ⟨v_cur, Or.inr (Or.inr rfl), rfl⟩
            · exact Or.inl ⟨v_prev, Or.inr (Or.inl rfl), rfl⟩
            · exact Or.inr rfl
        · intro hL htL
          obtain ⟨f_next, hf_next_mem, hf_next_dir, htetL⟩ := htLSpec hL htL
          have hf_eq : f_next = f_k :=
            hDirUnique hf_next_mem hfk_mem hf_next_dir hfk_dir
          rw [htetL, hf_eq, hfk_set]
          ext z
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨a, rfl | rfl | rfl, rfl⟩ | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          · rintro (rfl | rfl | rfl | rfl)
            · exact Or.inl ⟨u, Or.inl rfl, rfl⟩
            · exact Or.inl ⟨v_cur, Or.inr (Or.inl rfl), rfl⟩
            · exact Or.inl ⟨v_next, Or.inr (Or.inr rfl), rfl⟩
            · exact Or.inr rfl

      exact ⟨⟨hu_vc, hu_vp, hu_vn, hvc_vp, hvc_vn, hvp_vn⟩, hLink, hHalf⟩

    have hHalfRev : ∀ {u_hat v_hat y_prev y_next : Fin M.n} {b : Bool}
        {tC : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n)} {wC : List (Fin M.n)},
        Cut2SBWHalfChainHyp M c₁ h_ext V_S u_hat v_hat y_prev y_next b tC wC →
        Cut2SBWHalfChainHyp M c₁ h_ext V_S u_hat v_hat y_next y_prev b tC.reverse wC.reverse := by
      intro u_hat v_hat y_prev y_next b tC wC hH
      obtain ⟨huV, hvV, hypV, hynV, huv, huy_p, huy_n, hvy_p, hvy_n, hyp_yn,
        hw1, htLen, hwNodup, hwNotVS, htMem, ht0, htMid, htL⟩ := hH
      refine ⟨huV, hvV, hynV, hypV, huv, huy_n, huy_p, hvy_n, hvy_p, hyp_yn.symm,
        by simp [hw1], by simp [htLen], List.nodup_reverse.mpr hwNodup,
        fun w hw => hwNotVS w (List.mem_reverse.mp hw),
        fun t ht => htMem t (List.mem_reverse.mp ht), ?_, ?_, ?_⟩
      · intro h0 ht0_r
        rw [List.getElem_reverse, List.getElem_reverse]
        have hw0 : 0 < wC.length := by omega
        have htL_idx : wC.length < tC.length := by omega
        have hEqT : tC[tC.length - 1 - 0]'(by omega) = tC[wC.length]'htL_idx :=
          hGetEq tC _ _ _ _ (by omega)
        have hEqW : wC[wC.length - 1 - 0]'(by omega) =
            wC[wC.length - 1]'(Nat.sub_lt hw0 Nat.zero_lt_one) :=
          hGetEq wC _ _ _ _ (by omega)
        rw [hEqT, hEqW]
        exact htL hw0 htL_idx
      · intro a ha hta
        rw [List.getElem_reverse, List.getElem_reverse, List.getElem_reverse]
        have ha_w : a + 1 < wC.length := by simp at ha; exact ha
        let r := wC.length - 2 - a
        have hr1_w : r + 1 < wC.length := by omega
        have hr1_t : r + 1 < tC.length := by omega
        have hEqT : tC[tC.length - 1 - (a + 1)]'(by omega) = tC[r + 1]'hr1_t :=
          hGetEq tC _ _ _ _ (by omega)
        have hEqWa : wC[wC.length - 1 - a]'(by omega) = wC[r + 1]'hr1_w :=
          hGetEq wC _ _ _ _ (by omega)
        have hEqWa1 : wC[wC.length - 1 - (a + 1)]'(by omega) = wC[r]'(Nat.lt_of_succ_lt hr1_w) :=
          hGetEq wC _ _ _ _ (by omega)
        rw [hEqT, hEqWa, hEqWa1, htMid r hr1_w hr1_t]
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      · intro hL_r htL_r
        rw [List.getElem_reverse, List.getElem_reverse]
        have hw0 : 0 < wC.length := by omega
        have ht0_idx : 0 < tC.length := by omega
        have hEqT : tC[tC.length - 1 - wC.reverse.length]'(by omega) = tC[0]'ht0_idx :=
          hGetEq tC _ _ _ _ (by simp; omega)
        have hEqW : wC[wC.length - 1 - (wC.reverse.length - 1)]'(by omega) = wC[0]'hw0 :=
          hGetEq wC _ _ _ _ (by simp)
        rw [hEqT, hEqW]
        exact ht0 hw0 ht0_idx

    intro u b k
    obtain ⟨hDist6, hLink, hHalf⟩ := hSectorHalf u b k
    let d := (usOf u).length
    let v_prev := (usOf u)[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let v_cur := (usOf u)[k.val]'k.isLt
    let v_next := (usOf u)[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let tC := tChainOf u v_cur b
    let wC := wChainOf u v_cur b
    let m := wC.length
    let rim := cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) tC wC
    let rim_next := cut2epEdgeRimSimps (ι_S u) (ι_S v_next) (tChainOf u v_next b) (wChainOf u v_next b)

    have hUniqueTet : ∀ t ∈ M.tets,
        ({ι_S u, ι_S v_cur, ι_S v_next} : Finset (Fin M.n)) ⊆ zhTetFinset t →
        (if b then ∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y
         else ∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁) →
        ∀ htL : m < tC.length, t = tC[m]'htL := by
      intro t ht_mem hSub3 hSide htL
      have hSub2 : ({ι_S u, ι_S v_cur} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
        intro x hx
        apply hSub3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      have ht_in : t ∈ tC := hLink.2.2.2.2.2.2.1 t ht_mem hSub2 hSide
      rcases List.mem_iff_getElem.mp ht_in with ⟨a, ha_lt, rfl⟩
      have ⟨_, _, _, hynV, _, _, huy_n, _, hvy_n, hyp_yn,
        hw1, htLen, _, hwNotVS, _, ht0, htMid, _⟩ := hHalf
      have hvn_in : ι_S v_next ∈ zhTetFinset (tC[a]'ha_lt) :=
        hSub3 (by simp)
      have hnot_lt : ¬ a < m := by
        intro ha_m
        rcases a with _ | r
        · have hz0 := ht0 (by omega) (by omega)
          rw [hz0] at hvn_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvn_in
          rcases hvn_in with h1 | h2 | h3 | h4
          · exact huy_n h1.symm
          · exact hvy_n h2.symm
          · exact hyp_yn h3.symm
          · exact hwNotVS (wC[0]'(by omega)) (List.getElem_mem _) (h4 ▸ hynV)
        · have hzr := htMid r ha_m ha_lt
          rw [hzr] at hvn_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvn_in
          rcases hvn_in with h1 | h2 | h3 | h4
          · exact huy_n h1.symm
          · exact hvy_n h2.symm
          · exact hwNotVS (wC[r]'(Nat.lt_of_succ_lt ha_m)) (List.getElem_mem _) (h3 ▸ hynV)
          · exact hwNotVS (wC[r + 1]'ha_m) (List.getElem_mem _) (h4 ▸ hynV)
      have htLen_m : tC.length = m + 1 := hLink.2.1
      have ha_eq : a = m := by omega
      exact hGetEq tC a m ha_lt htL ha_eq

    have hSeamEq : ∀ (h2m : 2 * m < rim.length) (h0_next : 0 < rim_next.length),
        rim[2 * m]'h2m = rim_next[0]'h0_next := by
      intro h2m h0_next
      let k_next : Fin d := ⟨(k.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      obtain ⟨_, _, hHalf_next⟩ := hSectorHalf u b k_next
      obtain ⟨_, _, hin_mod⟩ := hFanIdx u k
      have hv_prev_next : (usOf u)[(k_next.val + (usOf u).length - 1) % (usOf u).length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt k_next.isLt)) = v_cur :=
        hGetEq (usOf u) _ k.val _ k.isLt hin_mod
      let tC_next := tChainOf u v_next b
      let wC_next := wChainOf u v_next b
      have hw1_next : 1 ≤ wC_next.length := hHalf_next.2.2.2.2.2.2.2.2.2.2.1
      have htLen_next : tC_next.length = wC_next.length + 1 := hHalf_next.2.2.2.2.2.2.2.2.2.2.2.1
      have ht0_pos_next : 0 < tC_next.length := by omega
      have hw0_pos_next : 0 < wC_next.length := by omega
      let t0_next := tC_next[0]'ht0_pos_next
      have ht0_in_next : t0_next ∈ tC_next := List.getElem_mem ht0_pos_next
      obtain ⟨ht0_mem_M, ht0_side⟩ :=
        hHalf_next.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t0_next ht0_in_next
      have ht0_finset : zhTetFinset t0_next = {ι_S u, ι_S v_next, ι_S v_cur, wC_next[0]'hw0_pos_next} := by
        have hraw := hHalf_next.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hw0_pos_next ht0_pos_next
        rw [hv_prev_next] at hraw
        exact hraw
      have hSub3_next : ({ι_S u, ι_S v_cur, ι_S v_next} : Finset (Fin M.n)) ⊆ zhTetFinset t0_next := by
        rw [ht0_finset]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
      have htLen_cur : tC.length = m + 1 := hLink.2.1
      have hm_lt_tC : m < tC.length := by omega
      have ht0_eq_tCm : t0_next = tC[m]'hm_lt_tC :=
        hUniqueTet t0_next ht0_mem_M hSub3_next ht0_side hm_lt_tC
      obtain ⟨hLen_cur, hEven_cur, _⟩ := hRimIdx (ι_S u) (ι_S v_cur) tC wC hLink.1 hLink.2.1
      obtain ⟨hLen_nxt, hEven_nxt, _⟩ :=
        hRimIdx (ι_S u) (ι_S v_next) tC_next wC_next hw1_next htLen_next
      have hLHS : rim[2 * m]'h2m = zhTetFinset (tC[m]'hm_lt_tC) :=
        hEven_cur m le_rfl
      have hRHS : rim_next[0]'h0_next = zhTetFinset t0_next :=
        hEven_nxt 0 (Nat.zero_le _)
      rw [hLHS, hRHS, ht0_eq_tCm]

    exact ⟨hDist6, hLink, hHalf, hHalfRev hHalf, hSeamEq, hUniqueTet⟩


theorem cut2sbw_eval_wall_half_props_and_cont : Cut2SBWInterpAndRimListSpec →
    Cut2SBWHalfSectorSpec :=
by
  
  have hGetCongr : ∀ {α : Type} (l : List α) {i j : ℕ} (hij : i = j)
      (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj := by
    rintro α l i _ rfl _ _; rfl

  have hGetLastD : ∀ {α : Type} (l : List α) (d : α) (hl : 0 < l.length),
      l.getLastD d = l[l.length - 1]'(Nat.sub_lt hl Nat.zero_lt_one) := by
    intro α l
    induction l with
    | nil => intro _ hl; cases hl
    | cons x xs ih =>
      intro d _
      cases xs with
      | nil => rfl
      | cons y ys =>
        rw [List.getLastD_cons, ih x (by simp)]
        rfl

  intro hSpec M c₁ h_ext V_S u_hat v_hat y_prev y_next b tChain wChain hChain m rim W_next
  obtain ⟨hu_VS, hv_VS, _hyp_VS, hyn_VS,
    huv, _huyp, huyn, _hvyp, hvyn, _hypyn,
    hw1, htLen, hwNodup, hwNotVS, htSide,
    _ht0_eq, hta_eq, htL_eq⟩ := hChain

  have hm_ge1 : 1 ≤ m := hw1
  have hm_pos : 0 < m := by omega
  have htLen_m : tChain.length = m + 1 := htLen
  have hm_real_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hw1
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_real_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_real_pos

  
  let E₂ : Finset (Fin M.n) := {u_hat, v_hat}
  let F₃ : Finset (Fin M.n) := {u_hat, v_hat, y_next}
  have hE₂_card : E₂.card = 2 := Finset.card_pair huv
  have hF₃_card : F₃.card = 3 := by
    dsimp only [F₃]
    rw [Finset.card_insert_of_notMem (by simp [huv, huyn]), Finset.card_pair hvyn]

  have hE₂_sub_VS : E₂ ⊆ V_S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx]; exact hu_VS
    · rw [Finset.mem_singleton.mp hx]; exact hv_VS

  have hF₃_sub_VS : F₃ ⊆ V_S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx]; exact hu_VS
    · rcases Finset.mem_insert.mp hx with hx | hx
      · rw [hx]; exact hv_VS
      · rw [Finset.mem_singleton.mp hx]; exact hyn_VS

  have hSplitSet3_int : ∀ {w₀ : Fin M.n}, w₀ ∉ V_S →
      ({u_hat, v_hat, w₀} : Finset (Fin M.n)) ∩ V_S = E₂ ∧
      ({u_hat, v_hat, w₀} : Finset (Fin M.n)) \ V_S = {w₀} := by
    intro w₀ hw₀
    constructor
    · ext x
      simp only [E₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(hx | hx | hx), hxVS⟩
        · exact Or.inl hx
        · exact Or.inr hx
        · rw [hx] at hxVS; exact False.elim (hw₀ hxVS)
      · rintro (hx | hx)
        · rw [hx]; exact ⟨Or.inl rfl, hu_VS⟩
        · rw [hx]; exact ⟨Or.inr (Or.inl rfl), hv_VS⟩
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(hx | hx | hx), hxNot⟩
        · rw [hx] at hxNot; exact False.elim (hxNot hu_VS)
        · rw [hx] at hxNot; exact False.elim (hxNot hv_VS)
        · exact hx
      · intro hx
        rw [hx]; exact ⟨Or.inr (Or.inr rfl), hw₀⟩

  have hSplitSet4_int : ∀ {w₀ w₁ : Fin M.n}, w₀ ∉ V_S → w₁ ∉ V_S →
      ({u_hat, v_hat, w₀, w₁} : Finset (Fin M.n)) ∩ V_S = E₂ ∧
      ({u_hat, v_hat, w₀, w₁} : Finset (Fin M.n)) \ V_S = {w₀, w₁} := by
    intro w₀ w₁ hw₀ hw₁
    constructor
    · ext x
      simp only [E₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(hx | hx | hx | hx), hxVS⟩
        · exact Or.inl hx
        · exact Or.inr hx
        · rw [hx] at hxVS; exact False.elim (hw₀ hxVS)
        · rw [hx] at hxVS; exact False.elim (hw₁ hxVS)
      · rintro (hx | hx)
        · rw [hx]; exact ⟨Or.inl rfl, hu_VS⟩
        · rw [hx]; exact ⟨Or.inr (Or.inl rfl), hv_VS⟩
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(hx | hx | hx | hx), hxNot⟩
        · rw [hx] at hxNot; exact False.elim (hxNot hu_VS)
        · rw [hx] at hxNot; exact False.elim (hxNot hv_VS)
        · exact Or.inl hx
        · exact Or.inr hx
      · rintro (hx | hx)
        · rw [hx]; exact ⟨Or.inr (Or.inr (Or.inl rfl)), hw₀⟩
        · rw [hx]; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hw₁⟩

  have hSplitSet4_end : ∀ {w₀ : Fin M.n}, w₀ ∉ V_S →
      ({u_hat, v_hat, y_next, w₀} : Finset (Fin M.n)) ∩ V_S = F₃ ∧
      ({u_hat, v_hat, y_next, w₀} : Finset (Fin M.n)) \ V_S = {w₀} := by
    intro w₀ hw₀
    constructor
    · ext x
      simp only [F₃, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(hx | hx | hx | hx), hxVS⟩
        · exact Or.inl hx
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr hx)
        · rw [hx] at hxVS; exact False.elim (hw₀ hxVS)
      · rintro (hx | hx | hx)
        · rw [hx]; exact ⟨Or.inl rfl, hu_VS⟩
        · rw [hx]; exact ⟨Or.inr (Or.inl rfl), hv_VS⟩
        · rw [hx]; exact ⟨Or.inr (Or.inr (Or.inl rfl)), hyn_VS⟩
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(hx | hx | hx | hx), hxNot⟩
        · rw [hx] at hxNot; exact False.elim (hxNot hu_VS)
        · rw [hx] at hxNot; exact False.elim (hxNot hv_VS)
        · rw [hx] at hxNot; exact False.elim (hxNot hyn_VS)
        · exact hx
      · intro hx
        rw [hx]; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hw₀⟩

  
  have hBarySum : ∀ (S T : Finset (Fin M.n)),
      (∑ z ∈ T, simpBarycenter M.n S z) = ((T ∩ S).card : ℝ) / (S.card : ℝ) := by
    intro S T
    unfold simpBarycenter
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one_div]

  have hBaryCarr : ∀ (S : Finset (Fin M.n)), S.Nonempty →
      simpBarycenter M.n S ∈ zhSimplexCarrier M.n S := by
    intro S hS
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
    refine ⟨fun i => ?_, ?_, fun i hi => ite_eq_right_iff.mpr fun h => False.elim (hi h)⟩
    · unfold simpBarycenter
      split_ifs
      · exact div_nonneg zero_le_one (le_of_lt hcard_pos)
      · exact le_rfl
    · rw [hBarySum S Finset.univ, Finset.univ_inter]
      exact div_self (ne_of_gt hcard_pos)

  have hCarrMono : ∀ {S T : Finset (Fin M.n)}, S ⊆ T →
      ∀ {w : Fin M.n → ℝ}, w ∈ zhSimplexCarrier M.n S → w ∈ zhSimplexCarrier M.n T := by
    intro S T hST w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun his => hi (hST his))⟩

  have hCarrConv2 : ∀ (T : Finset (Fin M.n)) {w₁ w₂ : Fin M.n → ℝ} {α β : ℝ},
      w₁ ∈ zhSimplexCarrier M.n T → w₂ ∈ zhSimplexCarrier M.n T →
      0 ≤ α → 0 ≤ β → α + β = 1 →
      α • w₁ + β • w₂ ∈ zhSimplexCarrier M.n T := by
    intro T w₁ w₂ α β hw₁ hw₂ hα hβ hαβ
    refine ⟨fun i => add_nonneg (mul_nonneg hα (hw₁.1 i)) (mul_nonneg hβ (hw₂.1 i)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hw₁.2.1, hw₂.2.1]
      linarith
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁.2.2 i hi, hw₂.2.2 i hi,
        mul_zero, add_zero]

  have hCarrConv3 : ∀ (T : Finset (Fin M.n)) {w₁ w₂ w₃ : Fin M.n → ℝ} {α β γ : ℝ},
      w₁ ∈ zhSimplexCarrier M.n T → w₂ ∈ zhSimplexCarrier M.n T → w₃ ∈ zhSimplexCarrier M.n T →
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • w₁ + β • w₂ + γ • w₃ ∈ zhSimplexCarrier M.n T := by
    intro T w₁ w₂ w₃ α β γ hw₁ hw₂ hw₃ hα hβ hγ hsum
    refine ⟨fun i => add_nonneg (add_nonneg (mul_nonneg hα (hw₁.1 i)) (mul_nonneg hβ (hw₂.1 i)))
      (mul_nonneg hγ (hw₃.1 i)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hw₁.2.1, hw₂.2.1, hw₃.2.1]
      linarith
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hw₁.2.2 i hi, hw₂.2.2 i hi, hw₃.2.2 i hi, mul_zero, add_zero]

  have hSplitParts : ∀ (S A B : Finset (Fin M.n)),
      S ∩ V_S = A → S \ V_S = B → A.Nonempty → B.Nonempty →
      cut2epSplitBaryPt M V_S S =
        (1 / 2 : ℝ) • simpBarycenter M.n A + (1 / 2 : ℝ) • simpBarycenter M.n B ∧
      cut2epSplitBaryPt M V_S S ∈ zhSimplexCarrier M.n S ∧
      (∑ z ∈ V_S, cut2epSplitBaryPt M V_S S z) = 1 / 2 := by
    intro S A B hIn hOut hA hB
    have hEq : cut2epSplitBaryPt M V_S S =
        (1 / 2 : ℝ) • simpBarycenter M.n A + (1 / 2 : ℝ) • simpBarycenter M.n B := by
      unfold cut2epSplitBaryPt
      have hcond : (S ∩ V_S).Nonempty ∧ (S \ V_S).Nonempty := by
        rw [hIn, hOut]; exact ⟨hA, hB⟩
      rw [ite_cond_eq_true _ _ (eq_true hcond), hIn, hOut]
    have hA_sub_S : A ⊆ S := by rw [← hIn]; exact Finset.inter_subset_left
    have hB_sub_S : B ⊆ S := by rw [← hOut]; exact Finset.sdiff_subset
    have hCarr : cut2epSplitBaryPt M V_S S ∈ zhSimplexCarrier M.n S := by
      rw [hEq]
      exact hCarrConv2 S (hCarrMono hA_sub_S (hBaryCarr A hA))
        (hCarrMono hB_sub_S (hBaryCarr B hB)) (by norm_num) (by norm_num) (by norm_num)
    have hVS_inter_A : V_S ∩ A = A := Finset.inter_eq_right.mpr (by rw [← hIn]; exact Finset.inter_subset_right)
    have hVS_inter_B : V_S ∩ B = ∅ := by rw [← hOut]; ext x; simp
    have hA_card_ne : (A.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (Finset.card_pos.mpr hA))
    have hSum : (∑ z ∈ V_S, cut2epSplitBaryPt M V_S S z) = 1 / 2 := by
      rw [hEq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hBarySum A V_S, hVS_inter_A, div_self hA_card_ne,
          hBarySum B V_S, hVS_inter_B, Finset.card_empty, Nat.cast_zero, zero_div]
      ring
    exact ⟨hEq, hCarr, hSum⟩

  
  obtain ⟨hRimLen, hRimEven, hRimOdd⟩ := (hSpec.2.1 u_hat v_hat tChain wChain hw1 htLen).1
  have hRimLen_m : rim.length = 2 * m + 1 := hRimLen

  let rimHalf : List (Finset (Fin M.n)) := rim.drop m
  let b_e : Fin M.n → ℝ := simpBarycenter M.n E₂
  let b_f : Fin M.n → ℝ := simpBarycenter M.n F₃
  let rimVecs : List (Fin M.n → ℝ) := rimHalf.map (cut2epSplitBaryPt M V_S)
  let p_last : Fin M.n → ℝ := rimVecs.getLastD b_f
  let R : (r : ℕ) → r < rim.length → (Fin M.n → ℝ) :=
    fun r hr => cut2epSplitBaryPt M V_S (rim[r]'hr)

  have hR_congr : ∀ {i j : ℕ} (hij : i = j)
      (hi : i < rim.length) (hj : j < rim.length), R i hi = R j hj := by
    rintro i _ rfl _ _; rfl

  have hRimHalfLen : rimHalf.length = m + 1 := by
    dsimp only [rimHalf]
    rw [List.length_drop, hRimLen_m]
    omega
  have hVecsLen : rimVecs.length = m + 1 := by
    dsimp only [rimVecs]
    rw [List.length_map, hRimHalfLen]
  have hVecsGet : ∀ (k : ℕ) (hk : k < rimVecs.length),
      rimVecs[k]'hk = R (m + k) (by omega) := by
    intro k hk
    dsimp only [rimVecs, rimHalf, R]
    rw [List.getElem_map, List.getElem_drop]
  have hp_last : p_last = R (2 * m) (by omega) := by
    dsimp only [p_last]
    have hv_pos : 0 < rimVecs.length := by omega
    have hv_sub : rimVecs.length - 1 < rimVecs.length := Nat.sub_lt hv_pos Nat.zero_lt_one
    rw [hGetLastD rimVecs b_f hv_pos, hVecsGet (rimVecs.length - 1) hv_sub]
    exact hR_congr (by omega) _ _

  obtain ⟨hIC_0_raw, hIC_1_raw, hIC_seg_raw, hIC_cont, ⟨C_ic, hC_nonneg, hIC_bound⟩, hIC_img_raw⟩ :=
    hSpec.1 M.n m rimVecs hw1 hVecsLen
  have hIC_0 : cut2sbInterpChain rimVecs 0 = R m (by omega) := by
    rw [hIC_0_raw, hVecsGet 0 (by omega)]
    exact hR_congr (by omega) _ _
  have hIC_1 : cut2sbInterpChain rimVecs 1 = R (2 * m) (by omega) := by
    rw [hIC_1_raw, hVecsGet m (by omega)]
    exact hR_congr (by omega) _ _
  have hIC_seg : ∀ (j : Fin m) (β : ℝ), β ∈ Set.Icc (0 : ℝ) 1 →
      cut2sbInterpChain rimVecs (((j.val : ℝ) + β) / (m : ℝ)) =
        (1 - β) • R (m + j.val) (by have := j.isLt; omega) +
        β • R (m + j.val + 1) (by have := j.isLt; omega) := by
    intro j β hβ
    rw [hIC_seg_raw j β hβ, hVecsGet j.val (by have := j.isLt; omega),
        hVecsGet (j.val + 1) (by have := j.isLt; omega)]
    rfl
  have hIC_img : cut2sbInterpChain rimVecs '' Set.Icc (0 : ℝ) 1 =
      ⋃ j : Fin m,
        segment ℝ (R (m + j.val) (by have := j.isLt; omega))
                  (R (m + j.val + 1) (by have := j.isLt; omega)) := by
    rw [hIC_img_raw]
    refine Set.iUnion_congr fun j => ?_
    rw [hVecsGet j.val (by have := j.isLt; omega),
        hVecsGet (j.val + 1) (by have := j.isLt; omega)]
    rfl

  
  let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let D_le : Set (ℝ × ℝ) := Q ∩ {p : ℝ × ℝ | p.1 ≤ p.2}
  let D_ge : Set (ℝ × ℝ) := Q ∩ {p : ℝ × ℝ | p.2 ≤ p.1}
  let g_le : ℝ × ℝ → (Fin M.n → ℝ) :=
    fun p => (1 - p.2) • b_e + p.2 • cut2sbInterpChain rimVecs (p.1 / p.2)
  let h_aff : ℝ × ℝ → (Fin M.n → ℝ) :=
    fun p => (1 - p.1) • b_e + (p.1 - p.2) • b_f + p.2 • R (2 * m) (by omega)

  have hW_def : ∀ σ s : ℝ, W_next σ s =
      @ite _ (max σ s ≤ 0) (Classical.propDecidable _) b_e
        (@ite _ (σ ≤ s) (Classical.propDecidable _)
          ((1 - s) • b_e + s • cut2sbInterpChain rimVecs (σ / s))
          ((1 - σ) • b_e + (σ - s) • b_f + s • p_last)) :=
    fun _ _ => rfl

  have hEq_Dle : Set.EqOn (fun p : ℝ × ℝ => W_next p.1 p.2) g_le D_le := by
    intro p hp
    dsimp only
    have hp1_nonneg : 0 ≤ p.1 := hp.1.1.1
    have hp2_nonneg : 0 ≤ p.2 := hp.1.2.1
    have hp_le : p.1 ≤ p.2 := hp.2
    by_cases hp2 : p.2 = 0
    · have hp1 : p.1 = 0 := by linarith
      rw [hW_def, hp1, hp2, ite_cond_eq_true _ _ (eq_true (by simp : max (0 : ℝ) 0 ≤ 0))]
      dsimp only [g_le]
      rw [hp2]
      simp
    · have hp2_pos : 0 < p.2 := lt_of_le_of_ne hp2_nonneg (Ne.symm hp2)
      have hmax : ¬ (max p.1 p.2 ≤ 0) :=
        not_le_of_gt (lt_of_lt_of_le hp2_pos (le_max_right _ _))
      rw [hW_def, ite_cond_eq_false _ _ (eq_false hmax),
          ite_cond_eq_true _ _ (eq_true hp_le)]

  have hEq_Dge : Set.EqOn (fun p : ℝ × ℝ => W_next p.1 p.2) h_aff D_ge := by
    intro p hp
    dsimp only
    have hp1_nonneg : 0 ≤ p.1 := hp.1.1.1
    have hp2_nonneg : 0 ≤ p.2 := hp.1.2.1
    have hp_ge : p.2 ≤ p.1 := hp.2
    by_cases hp1 : p.1 = 0
    · have hp2 : p.2 = 0 := by linarith
      rw [hW_def, hp1, hp2, ite_cond_eq_true _ _ (eq_true (by simp : max (0 : ℝ) 0 ≤ 0))]
      dsimp only [h_aff]
      rw [hp1, hp2]
      simp
    · have hp1_pos : 0 < p.1 := lt_of_le_of_ne hp1_nonneg (Ne.symm hp1)
      have hmax : ¬ (max p.1 p.2 ≤ 0) :=
        not_le_of_gt (lt_of_lt_of_le hp1_pos (le_max_left _ _))
      by_cases hle : p.1 ≤ p.2
      · have heq : p.2 = p.1 := le_antisymm hp_ge hle
        rw [hW_def, ite_cond_eq_false _ _ (eq_false hmax),
            ite_cond_eq_true _ _ (eq_true hle)]
        dsimp only [h_aff]
        rw [heq, div_self hp1, hIC_1, sub_self, zero_smul, add_zero]
      · rw [hW_def, ite_cond_eq_false _ _ (eq_false hmax),
            ite_cond_eq_false _ _ (eq_false hle), hp_last]

  have hEq_Dle' : ∀ σ s : ℝ, (σ, s) ∈ D_le → W_next σ s = g_le (σ, s) :=
    fun σ s h => hEq_Dle h
  have hEq_Dge' : ∀ σ s : ℝ, (σ, s) ∈ D_ge → W_next σ s = h_aff (σ, s) :=
    fun σ s h => hEq_Dge h

  
  have hQ_eq : Q = D_le ∪ D_ge := by
    ext p
    simp only [Q, D_le, D_ge, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hp
      rcases le_total p.1 p.2 with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp

  have hClosed_Q : IsClosed Q := isClosed_Icc.prod isClosed_Icc
  have hClosed_Dle : IsClosed D_le := hClosed_Q.inter (isClosed_le continuous_fst continuous_snd)
  have hClosed_Dge : IsClosed D_ge := hClosed_Q.inter (isClosed_le continuous_snd continuous_fst)

  have hCont_haff : Continuous h_aff :=
    (((continuous_const.sub continuous_fst).smul continuous_const).add
      ((continuous_fst.sub continuous_snd).smul continuous_const)).add
      (continuous_snd.smul continuous_const)

  have hCont_gle : ContinuousOn g_le D_le := by
    intro p₀ hp₀
    have hp₀1_nonneg : 0 ≤ p₀.1 := hp₀.1.1.1
    have hp₀_le : p₀.1 ≤ p₀.2 := hp₀.2
    by_cases hp₀2 : p₀.2 = 0
    · have hp₀1 : p₀.1 = 0 := by linarith
      have hp₀_eq : p₀ = (0, 0) := Prod.ext hp₀1 hp₀2
      rw [hp₀_eq, Metric.continuousWithinAt_iff]
      intro ε hε
      let B : ℝ := C_ic + ‖b_e‖ + 1
      have hB_pos : 0 < B := by dsimp only [B]; linarith [hC_nonneg, norm_nonneg b_e]
      refine ⟨ε / B, div_pos hε hB_pos, ?_⟩
      intro p hp hdist
      have hp2_nonneg : 0 ≤ p.2 := hp.1.2.1
      have hp2_lt : p.2 < ε / B := by
        have hd2 : dist p.2 0 ≤ dist p (0, 0) := by
          rw [Prod.dist_eq]; exact le_max_right _ _
        have hd2_eq : dist p.2 0 = p.2 := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hp2_nonneg]
        linarith
      have hg0 : g_le (0, 0) = b_e := by dsimp only [g_le]; simp
      have hdiff : g_le p - b_e = p.2 • (cut2sbInterpChain rimVecs (p.1 / p.2) - b_e) := by
        ext i
        dsimp only [g_le]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hg0, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hp2_nonneg]
      have hnorm_le : ‖cut2sbInterpChain rimVecs (p.1 / p.2) - b_e‖ ≤ B := by
        have h1 := norm_sub_le (cut2sbInterpChain rimVecs (p.1 / p.2)) b_e
        have h2 := hIC_bound (p.1 / p.2)
        dsimp only [B]
        linarith
      calc p.2 * ‖cut2sbInterpChain rimVecs (p.1 / p.2) - b_e‖
          ≤ p.2 * B := mul_le_mul_of_nonneg_left hnorm_le hp2_nonneg
        _ < (ε / B) * B := mul_lt_mul_of_pos_right hp2_lt hB_pos
        _ = ε := div_mul_cancel₀ ε (ne_of_gt hB_pos)
    · have hComp : ContinuousAt ((cut2sbInterpChain rimVecs) ∘ (fun p : ℝ × ℝ => p.1 / p.2)) p₀ :=
        ContinuousAt.comp hIC_cont.continuousAt (continuousAt_fst.div continuousAt_snd hp₀2)
      have hAt : ContinuousAt g_le p₀ :=
        ((continuousAt_const.sub continuousAt_snd).smul continuousAt_const).add
          (continuousAt_snd.smul hComp)
      exact hAt.continuousWithinAt

  have hConj1 : ContinuousOn (fun p : ℝ × ℝ => W_next p.1 p.2) Q := by
    rw [hQ_eq]
    exact (hCont_gle.congr hEq_Dle).union_of_isClosed
      (hCont_haff.continuousOn.congr hEq_Dge) hClosed_Dle hClosed_Dge

  
  have hConj2 : ∀ σ ∈ Set.Icc (0 : ℝ) 1, W_next σ 0 = (1 - σ) • b_e + σ • b_f := by
    intro σ hσ
    have hmem : (σ, (0 : ℝ)) ∈ D_ge := ⟨⟨hσ, ⟨le_rfl, zero_le_one⟩⟩, hσ.1⟩
    rw [hEq_Dge' σ 0 hmem]
    dsimp only [h_aff]
    simp

  have hConj3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ hm_idx : m < rim.length,
      W_next 0 s = (1 - s) • b_e + s • cut2epSplitBaryPt M V_S (rim[m]'hm_idx) := by
    intro s hs hm_idx
    have hmem : ((0 : ℝ), s) ∈ D_le := ⟨⟨⟨le_rfl, zero_le_one⟩, hs⟩, hs.1⟩
    rw [hEq_Dle' 0 s hmem]
    dsimp only [g_le]
    rw [zero_div, hIC_0]

  have hConj4 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ h2m : 2 * m < rim.length,
      W_next 1 s = (1 - s) • b_f + s • cut2epSplitBaryPt M V_S (rim[2 * m]'h2m) := by
    intro s hs h2m
    have hmem : ((1 : ℝ), s) ∈ D_ge := ⟨⟨⟨zero_le_one, le_rfl⟩, hs⟩, hs.2⟩
    rw [hEq_Dge' 1 s hmem]
    dsimp only [h_aff]
    simp [R]

  have hConj5 : ∀ hLen : rim.length = 2 * m + 1,
      (fun σ => W_next σ 1) '' Set.Icc (0 : ℝ) 1 =
        ⋃ j : Fin m,
          segment ℝ (cut2epSplitBaryPt M V_S (rim[m + j.val]'(by have := j.isLt; omega)))
                    (cut2epSplitBaryPt M V_S (rim[m + j.val + 1]'(by have := j.isLt; omega))) := by
    intro _hLen
    have hEq1 : Set.EqOn (fun σ => W_next σ 1) (cut2sbInterpChain rimVecs) (Set.Icc (0 : ℝ) 1) := by
      intro σ hσ
      have hmem : (σ, (1 : ℝ)) ∈ D_le := ⟨⟨hσ, ⟨zero_le_one, le_rfl⟩⟩, hσ.2⟩
      dsimp only
      rw [hEq_Dle' σ 1 hmem]
      dsimp only [g_le]
      simp
    rw [hEq1.image_eq, hIC_img]

  have hEvalSeg : ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → 0 < s →
      ∀ (j : Fin m) (β : ℝ), β ∈ Set.Icc (0 : ℝ) 1 →
        W_next (s * (((j.val : ℝ) + β) / (m : ℝ))) s =
          (1 - s) • b_e +
          s • ((1 - β) • R (m + j.val) (by have := j.isLt; omega) +
               β • R (m + j.val + 1) (by have := j.isLt; omega)) := by
    intro s hs hs_pos j β hβ
    let u : ℝ := ((j.val : ℝ) + β) / (m : ℝ)
    have hj_lt : (j.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.isLt
    have hu0 : 0 ≤ u := div_nonneg (add_nonneg (Nat.cast_nonneg _) hβ.1) (le_of_lt hm_real_pos)
    have hu1 : u ≤ 1 := (div_le_one hm_real_pos).mpr (by linarith [hβ.2])
    have hmem : (s * u, s) ∈ D_le :=
      ⟨⟨⟨mul_nonneg hs.1 hu0, le_trans (mul_le_of_le_one_right hs.1 hu1) hs.2⟩, hs⟩,
       mul_le_of_le_one_right hs.1 hu1⟩
    rw [hEq_Dle' (s * u) s hmem]
    dsimp only [g_le]
    rw [mul_div_cancel_left₀ u (ne_of_gt hs_pos), hIC_seg j β hβ]

  
  have hw_not_VS : ∀ c : Fin m, wChain[c.val]'c.isLt ∉ V_S :=
    fun c => hwNotVS _ (List.getElem_mem c.isLt)
  have hw_not_E₂ : ∀ c : Fin m, wChain[c.val]'c.isLt ∉ E₂ :=
    fun c hc => hw_not_VS c (hE₂_sub_VS hc)
  have hw_not_F₃ : ∀ c : Fin m, wChain[c.val]'c.isLt ∉ F₃ :=
    fun c hc => hw_not_VS c (hF₃_sub_VS hc)

  have hbe_VS : (∑ z ∈ V_S, b_e z) = 1 := by
    dsimp only [b_e]
    rw [hBarySum E₂ V_S, Finset.inter_eq_right.mpr hE₂_sub_VS, hE₂_card]
    norm_num
  have hbe_u : b_e u_hat = 1 / 2 := by
    dsimp only [b_e, simpBarycenter]
    rw [ite_cond_eq_true _ _ (eq_true (by simp [E₂])), hE₂_card]; norm_num
  have hbe_v : b_e v_hat = 1 / 2 := by
    dsimp only [b_e, simpBarycenter]
    rw [ite_cond_eq_true _ _ (eq_true (by simp [E₂])), hE₂_card]; norm_num
  have hbe_yn : b_e y_next = 0 := by
    dsimp only [b_e, simpBarycenter]
    exact ite_cond_eq_false _ _ (eq_false (by simp [E₂, huyn.symm, hvyn.symm]))
  have hbe_out : ∀ z : Fin M.n, z ≠ u_hat → z ≠ v_hat → b_e z = 0 := by
    intro z hzu hzv
    dsimp only [b_e, simpBarycenter]
    exact ite_cond_eq_false _ _ (eq_false (by simp [E₂, hzu, hzv]))
  have hbe_wc : ∀ c : Fin m, b_e (wChain[c.val]'c.isLt) = 0 := by
    intro c
    dsimp only [b_e, simpBarycenter]
    exact ite_cond_eq_false _ _ (eq_false (hw_not_E₂ c))

  have hbf_VS : (∑ z ∈ V_S, b_f z) = 1 := by
    dsimp only [b_f]
    rw [hBarySum F₃ V_S, Finset.inter_eq_right.mpr hF₃_sub_VS, hF₃_card]
    norm_num
  have hbf_u : b_f u_hat = 1 / 3 := by
    dsimp only [b_f, simpBarycenter]
    rw [ite_cond_eq_true _ _ (eq_true (by simp [F₃])), hF₃_card]; norm_num
  have hbf_v : b_f v_hat = 1 / 3 := by
    dsimp only [b_f, simpBarycenter]
    rw [ite_cond_eq_true _ _ (eq_true (by simp [F₃])), hF₃_card]; norm_num
  have hbf_yn : b_f y_next = 1 / 3 := by
    dsimp only [b_f, simpBarycenter]
    rw [ite_cond_eq_true _ _ (eq_true (by simp [F₃])), hF₃_card]; norm_num
  have hbf_out : ∀ z : Fin M.n, z ≠ u_hat → z ≠ v_hat → z ≠ y_next → b_f z = 0 := by
    intro z hzu hzv hzyn
    dsimp only [b_f, simpBarycenter]
    exact ite_cond_eq_false _ _ (eq_false (by simp [F₃, hzu, hzv, hzyn]))
  have hbf_wc : ∀ c : Fin m, b_f (wChain[c.val]'c.isLt) = 0 := by
    intro c
    dsimp only [b_f, simpBarycenter]
    exact ite_cond_eq_false _ _ (eq_false (hw_not_F₃ c))

  
  have hR_int : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2m : r < 2 * m),
      let hr : r < rim.length := by omega
      R r hr ∈ zhSimplexCarrier M.n (rim[r]'hr) ∧
      (∑ z ∈ V_S, R r hr z) = 1 / 2 ∧
      (∑ c : Fin m, R r hr (wChain[c.val]'c.isLt)) = 1 / 2 ∧
      R r hr u_hat = 1 / 4 ∧
      R r hr v_hat = 1 / 4 ∧
      R r hr y_next = 0 ∧
      (∀ z ∈ V_S, z ≠ u_hat → z ≠ v_hat → R r hr z = 0) ∧
      (∑ c : Fin m, (c.val : ℝ) * R r hr (wChain[c.val]'c.isLt)) = ((r : ℝ) - 1) / 4 := by
    intro r hr1 hr2m hr
    have hMod : r % 2 = 0 ∨ r % 2 = 1 := by omega
    rcases hMod with hr_even | hr_odd
    · 
      let a : ℕ := r / 2
      have hr_eq : r = 2 * a := by omega
      have ha1 : 1 ≤ a := by omega
      have ham : a < m := by omega
      let k : ℕ := a - 1
      have hk_a : k + 1 = a := by omega
      have hk1_w : k + 1 < wChain.length := by omega
      have hk1_t : k + 1 < tChain.length := by omega
      let wk : Fin M.n := wChain[k]'(Nat.lt_of_succ_lt hk1_w)
      let wk1 : Fin M.n := wChain[k + 1]'hk1_w
      have hSimp : rim[r]'hr = ({u_hat, v_hat, wk, wk1} : Finset (Fin M.n)) := by
        calc rim[r]'hr
            = rim[2 * a]'(by omega) := hGetCongr rim hr_eq _ _
          _ = zhTetFinset (tChain[a]'(by omega)) := hRimEven a (le_of_lt ham)
          _ = zhTetFinset (tChain[k + 1]'hk1_t) :=
              congrArg zhTetFinset (hGetCongr tChain hk_a.symm _ _)
          _ = {u_hat, v_hat, wk, wk1} := hta_eq k hk1_w hk1_t
      have hwk_not : wk ∉ V_S := hwNotVS wk (List.getElem_mem _)
      have hwk1_not : wk1 ∉ V_S := hwNotVS wk1 (List.getElem_mem _)
      have hwk_ne : wk ≠ wk1 := by
        intro heq
        have hinj := (hwNodup.getElem_inj_iff (i := k) (hi := Nat.lt_of_succ_lt hk1_w)
          (j := k + 1) (hj := hk1_w)).mp heq
        omega
      let B₂ : Finset (Fin M.n) := {wk, wk1}
      have hB₂_card : B₂.card = 2 := Finset.card_pair hwk_ne
      obtain ⟨hIn0, hOut0⟩ := hSplitSet4_int hwk_not hwk1_not
      have hIn : (rim[r]'hr) ∩ V_S = E₂ := by rw [hSimp]; exact hIn0
      have hOut : (rim[r]'hr) \ V_S = B₂ := by rw [hSimp]; exact hOut0
      obtain ⟨hEq, hCarr, hSumVS⟩ :=
        hSplitParts (rim[r]'hr) E₂ B₂ hIn hOut ⟨u_hat, by simp [E₂]⟩ ⟨wk, by simp [B₂]⟩
      have hB₂_not_VS : ∀ z ∈ V_S, simpBarycenter M.n B₂ z = 0 := by
        intro z hz
        unfold simpBarycenter
        refine ite_cond_eq_false _ _ (eq_false ?_)
        simp only [B₂, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hwk_not (h ▸ hz), fun h => hwk1_not (h ▸ hz)⟩
      have hRu : R r hr u_hat = 1 / 4 := by
        dsimp only [R]
        rw [hEq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
            show simpBarycenter M.n E₂ u_hat = b_e u_hat from rfl, hbe_u, hB₂_not_VS u_hat hu_VS]
        ring
      have hRv : R r hr v_hat = 1 / 4 := by
        dsimp only [R]
        rw [hEq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
            show simpBarycenter M.n E₂ v_hat = b_e v_hat from rfl, hbe_v, hB₂_not_VS v_hat hv_VS]
        ring
      have hR_zero_VS : ∀ z ∈ V_S, z ≠ u_hat → z ≠ v_hat → R r hr z = 0 := by
        intro z hz hzu hzv
        dsimp only [R]
        rw [hEq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
            show simpBarycenter M.n E₂ z = b_e z from rfl, hbe_out z hzu hzv, hB₂_not_VS z hz]
        ring
      have hRyn : R r hr y_next = 0 := hR_zero_VS y_next hyn_VS huyn.symm hvyn.symm
      let c₀ : Fin m := ⟨k, by omega⟩
      let c₁_idx : Fin m := ⟨k + 1, by omega⟩
      have hc01_ne : c₀ ≠ c₁_idx := by
        intro heq; have := congrArg Fin.val heq; dsimp only [c₀, c₁_idx] at this; omega
      have hRc_val : ∀ c : Fin m, R r hr (wChain[c.val]'c.isLt) =
          if c = c₀ ∨ c = c₁_idx then (1 / 4 : ℝ) else 0 := by
        intro c
        dsimp only [R]
        rw [hEq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
            show simpBarycenter M.n E₂ (wChain[c.val]'c.isLt) = b_e (wChain[c.val]'c.isLt) from rfl,
            hbe_wc c, mul_zero, zero_add]
        unfold simpBarycenter
        have hmem_iff : wChain[c.val]'c.isLt ∈ B₂ ↔ (c = c₀ ∨ c = c₁_idx) := by
          simp only [B₂, wk, wk1, Finset.mem_insert, Finset.mem_singleton]
          rw [hwNodup.getElem_inj_iff, hwNodup.getElem_inj_iff]
          simp only [Fin.ext_iff, c₀, c₁_idx]
        by_cases hcc : c = c₀ ∨ c = c₁_idx
        · rw [ite_cond_eq_true _ _ (eq_true (hmem_iff.mpr hcc)),
              ite_cond_eq_true _ _ (eq_true hcc), hB₂_card]; ring
        · rw [ite_cond_eq_false _ _ (eq_false (fun hm => hcc (hmem_iff.mp hm))),
              ite_cond_eq_false _ _ (eq_false hcc)]; ring
      have hSumWC : (∑ c : Fin m, R r hr (wChain[c.val]'c.isLt)) = 1 / 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({c₀, c₁_idx} : Finset (Fin m)))
          (fun c _ hc => by
            rw [hRc_val c, ite_cond_eq_false _ _ (eq_false
              (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hc))])]
        rw [Finset.sum_insert (by simp [hc01_ne]), Finset.sum_singleton,
            hRc_val c₀, ite_cond_eq_true _ _ (eq_true (Or.inl rfl)),
            hRc_val c₁_idx, ite_cond_eq_true _ _ (eq_true (Or.inr rfl))]
        ring
      have hPhi : (∑ c : Fin m, (c.val : ℝ) * R r hr (wChain[c.val]'c.isLt)) = ((r : ℝ) - 1) / 4 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({c₀, c₁_idx} : Finset (Fin m)))
          (fun c _ hc => by
            rw [hRc_val c, ite_cond_eq_false _ _ (eq_false
              (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hc)), mul_zero])]
        rw [Finset.sum_insert (by simp [hc01_ne]), Finset.sum_singleton,
            hRc_val c₀, ite_cond_eq_true _ _ (eq_true (Or.inl rfl)),
            hRc_val c₁_idx, ite_cond_eq_true _ _ (eq_true (Or.inr rfl))]
        have hr_nat : r = 2 * k + 2 := by omega
        have hr_cast : (r : ℝ) = 2 * (k : ℝ) + 2 := by rw [hr_nat]; push_cast; ring
        dsimp only [c₀, c₁_idx]
        rw [hr_cast]
        push_cast
        ring
      exact ⟨hCarr, hSumVS, hSumWC, hRu, hRv, hRyn, hR_zero_VS, hPhi⟩
    · 
      let a : ℕ := r / 2
      have hr_eq : r = 2 * a + 1 := by omega
      have ham : a < m := by omega
      have ha_w : a < wChain.length := ham
      let wa : Fin M.n := wChain[a]'ha_w
      have hSimp : rim[r]'hr = ({u_hat, v_hat, wa} : Finset (Fin M.n)) := by
        calc rim[r]'hr
            = rim[2 * a + 1]'(by omega) := hGetCongr rim hr_eq _ _
          _ = {u_hat, v_hat, wa} := hRimOdd a ha_w
      have hwa_not : wa ∉ V_S := hwNotVS wa (List.getElem_mem _)
      let B₁ : Finset (Fin M.n) := {wa}
      have hB₁_card : B₁.card = 1 := Finset.card_singleton wa
      obtain ⟨hIn0, hOut0⟩ := hSplitSet3_int hwa_not
      have hIn : (rim[r]'hr) ∩ V_S = E₂ := by rw [hSimp]; exact hIn0
      have hOut : (rim[r]'hr) \ V_S = B₁ := by rw [hSimp]; exact hOut0
      obtain ⟨hEq, hCarr, hSumVS⟩ :=
        hSplitParts (rim[r]'hr) E₂ B₁ hIn hOut ⟨u_hat, by simp [E₂]⟩ ⟨wa, by simp [B₁]⟩
      have hB₁_not_VS : ∀ z ∈ V_S, simpBarycenter M.n B₁ z = 0 := by
        intro z hz
        unfold simpBarycenter
        exact ite_cond_eq_false _ _ (eq_false
          (by simp only [B₁, Finset.mem_singleton]; exact fun h => hwa_not (h ▸ hz)))
      have hRu : R r hr u_hat = 1 / 4 := by
        dsimp only [R]
        rw [hEq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
            show simpBarycenter M.n E₂ u_hat = b_e u_hat from rfl, hbe_u, hB₁_not_VS u_hat hu_VS]
        ring
      have hRv : R r hr v_hat = 1 / 4 := by
        dsimp only [R]
        rw [hEq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
            show simpBarycenter M.n E₂ v_hat = b_e v_hat from rfl, hbe_v, hB₁_not_VS v_hat hv_VS]
        ring
      have hR_zero_VS : ∀ z ∈ V_S, z ≠ u_hat → z ≠ v_hat → R r hr z = 0 := by
        intro z hz hzu hzv
        dsimp only [R]
        rw [hEq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
            show simpBarycenter M.n E₂ z = b_e z from rfl, hbe_out z hzu hzv, hB₁_not_VS z hz]
        ring
      have hRyn : R r hr y_next = 0 := hR_zero_VS y_next hyn_VS huyn.symm hvyn.symm
      let c_a : Fin m := ⟨a, ham⟩
      have hRc_val : ∀ c : Fin m, R r hr (wChain[c.val]'c.isLt) =
          if c = c_a then (1 / 2 : ℝ) else 0 := by
        intro c
        dsimp only [R]
        rw [hEq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
            show simpBarycenter M.n E₂ (wChain[c.val]'c.isLt) = b_e (wChain[c.val]'c.isLt) from rfl,
            hbe_wc c, mul_zero, zero_add]
        unfold simpBarycenter
        have hmem_iff : wChain[c.val]'c.isLt ∈ B₁ ↔ c = c_a := by
          simp only [B₁, wa, Finset.mem_singleton]
          rw [hwNodup.getElem_inj_iff]
          simp only [Fin.ext_iff, c_a]
        by_cases hcc : c = c_a
        · rw [ite_cond_eq_true _ _ (eq_true (hmem_iff.mpr hcc)),
              ite_cond_eq_true _ _ (eq_true hcc), hB₁_card]; ring
        · rw [ite_cond_eq_false _ _ (eq_false (fun hm => hcc (hmem_iff.mp hm))),
              ite_cond_eq_false _ _ (eq_false hcc)]; ring
      have hSumWC : (∑ c : Fin m, R r hr (wChain[c.val]'c.isLt)) = 1 / 2 := by
        rw [Finset.sum_eq_single c_a
          (fun c _ hc => by rw [hRc_val c, ite_cond_eq_false _ _ (eq_false hc)])
          (fun h_abs => False.elim (h_abs (Finset.mem_univ c_a)))]
        rw [hRc_val c_a, ite_cond_eq_true _ _ (eq_true rfl)]
      have hPhi : (∑ c : Fin m, (c.val : ℝ) * R r hr (wChain[c.val]'c.isLt)) = ((r : ℝ) - 1) / 4 := by
        rw [Finset.sum_eq_single c_a
          (fun c _ hc => by rw [hRc_val c, ite_cond_eq_false _ _ (eq_false hc), mul_zero])
          (fun h_abs => False.elim (h_abs (Finset.mem_univ c_a)))]
        rw [hRc_val c_a, ite_cond_eq_true _ _ (eq_true rfl)]
        have hr_cast : (r : ℝ) = 2 * (a : ℝ) + 1 := by rw [hr_eq]; push_cast; ring
        dsimp only [c_a]
        rw [hr_cast]
        ring
      exact ⟨hCarr, hSumVS, hSumWC, hRu, hRv, hRyn, hR_zero_VS, hPhi⟩

  
  have hm_lt_t : m < tChain.length := by omega
  have hTetM_eq : zhTetFinset (tChain[m]'hm_lt_t) =
      ({u_hat, v_hat, y_next, wChain[m - 1]'(by omega)} : Finset (Fin M.n)) :=
    htL_eq hm_pos hm_lt_t
  have hRim2m_eq : rim[2 * m]'(by omega) = zhTetFinset (tChain[m]'hm_lt_t) :=
    hRimEven m le_rfl

  have hR_2m :
      R (2 * m) (by omega) ∈ zhSimplexCarrier M.n (zhTetFinset (tChain[m]'hm_lt_t)) ∧
      (∑ z ∈ V_S, R (2 * m) (by omega) z) = 1 / 2 ∧
      (∑ c : Fin m, R (2 * m) (by omega) (wChain[c.val]'c.isLt)) = 1 / 2 ∧
      R (2 * m) (by omega) u_hat = 1 / 6 ∧
      R (2 * m) (by omega) v_hat = 1 / 6 ∧
      R (2 * m) (by omega) y_next = 1 / 6 ∧
      (∀ z ∈ V_S, z ≠ u_hat → z ≠ v_hat → z ≠ y_next → R (2 * m) (by omega) z = 0) := by
    let wL : Fin M.n := wChain[m - 1]'(by omega)
    have hwL_not : wL ∉ V_S := hwNotVS wL (List.getElem_mem _)
    let BL : Finset (Fin M.n) := {wL}
    have hBL_card : BL.card = 1 := Finset.card_singleton wL
    have hSimp : rim[2 * m]'(by omega) = ({u_hat, v_hat, y_next, wL} : Finset (Fin M.n)) := by
      rw [hRim2m_eq, hTetM_eq]
    obtain ⟨hIn0, hOut0⟩ := hSplitSet4_end hwL_not
    have hIn : (rim[2 * m]'(by omega)) ∩ V_S = F₃ := by rw [hSimp]; exact hIn0
    have hOut : (rim[2 * m]'(by omega)) \ V_S = BL := by rw [hSimp]; exact hOut0
    obtain ⟨hEq, hCarr, hSumVS⟩ :=
      hSplitParts (rim[2 * m]'(by omega)) F₃ BL hIn hOut
        ⟨u_hat, by simp [F₃]⟩ ⟨wL, by simp [BL]⟩
    have hCarr_tet : R (2 * m) (by omega) ∈ zhSimplexCarrier M.n (zhTetFinset (tChain[m]'hm_lt_t)) := by
      dsimp only [R]
      rwa [← hRim2m_eq]
    have hBL_not_VS : ∀ z ∈ V_S, simpBarycenter M.n BL z = 0 := by
      intro z hz
      unfold simpBarycenter
      exact ite_cond_eq_false _ _ (eq_false
        (by simp only [BL, Finset.mem_singleton]; exact fun h => hwL_not (h ▸ hz)))
    have hRu : R (2 * m) (by omega) u_hat = 1 / 6 := by
      dsimp only [R]
      rw [hEq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          show simpBarycenter M.n F₃ u_hat = b_f u_hat from rfl, hbf_u, hBL_not_VS u_hat hu_VS]
      ring
    have hRv : R (2 * m) (by omega) v_hat = 1 / 6 := by
      dsimp only [R]
      rw [hEq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          show simpBarycenter M.n F₃ v_hat = b_f v_hat from rfl, hbf_v, hBL_not_VS v_hat hv_VS]
      ring
    have hRyn : R (2 * m) (by omega) y_next = 1 / 6 := by
      dsimp only [R]
      rw [hEq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          show simpBarycenter M.n F₃ y_next = b_f y_next from rfl, hbf_yn, hBL_not_VS y_next hyn_VS]
      ring
    have hR_zero_VS : ∀ z ∈ V_S, z ≠ u_hat → z ≠ v_hat → z ≠ y_next → R (2 * m) (by omega) z = 0 := by
      intro z hz hzu hzv hzyn
      dsimp only [R]
      rw [hEq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          show simpBarycenter M.n F₃ z = b_f z from rfl, hbf_out z hzu hzv hzyn, hBL_not_VS z hz]
      ring
    let cL : Fin m := ⟨m - 1, by omega⟩
    have hRc_val : ∀ c : Fin m, R (2 * m) (by omega) (wChain[c.val]'c.isLt) =
        if c = cL then (1 / 2 : ℝ) else 0 := by
      intro c
      dsimp only [R]
      rw [hEq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          show simpBarycenter M.n F₃ (wChain[c.val]'c.isLt) = b_f (wChain[c.val]'c.isLt) from rfl,
          hbf_wc c, mul_zero, zero_add]
      unfold simpBarycenter
      have hmem_iff : wChain[c.val]'c.isLt ∈ BL ↔ c = cL := by
        simp only [BL, wL, Finset.mem_singleton]
        rw [hwNodup.getElem_inj_iff]
        simp only [Fin.ext_iff, cL]
      by_cases hcc : c = cL
      · rw [ite_cond_eq_true _ _ (eq_true (hmem_iff.mpr hcc)),
            ite_cond_eq_true _ _ (eq_true hcc), hBL_card]; ring
      · rw [ite_cond_eq_false _ _ (eq_false (fun hm => hcc (hmem_iff.mp hm))),
            ite_cond_eq_false _ _ (eq_false hcc)]; ring
    have hSumWC : (∑ c : Fin m, R (2 * m) (by omega) (wChain[c.val]'c.isLt)) = 1 / 2 := by
      rw [Finset.sum_eq_single cL
        (fun c _ hc => by rw [hRc_val c, ite_cond_eq_false _ _ (eq_false hc)])
        (fun h_abs => False.elim (h_abs (Finset.mem_univ cL)))]
      rw [hRc_val cL, ite_cond_eq_true _ _ (eq_true rfl)]
    exact ⟨hCarr_tet, hSumVS, hSumWC, hRu, hRv, hRyn, hR_zero_VS⟩

  
  have hAdjTet : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2m : r < 2 * m),
      let idx := (r + 1) / 2
      let hidx : idx < tChain.length := by omega
      let T := zhTetFinset (tChain[idx]'hidx)
      u_hat ∈ T ∧
      b_e ∈ zhSimplexCarrier M.n T ∧
      R r (by omega) ∈ zhSimplexCarrier M.n T ∧
      R (r + 1) (by omega) ∈ zhSimplexCarrier M.n T := by
    intro r hr1 hr2m idx hidx T
    have hCarr_r : R r (by omega) ∈ zhSimplexCarrier M.n (rim[r]'(by omega)) :=
      (hR_int r hr1 hr2m).1
    have hCarr_r1 : R (r + 1) (by omega) ∈ zhSimplexCarrier M.n (rim[r + 1]'(by omega)) := by
      by_cases hr1_lt : r + 1 < 2 * m
      · exact (hR_int (r + 1) (by omega) hr1_lt).1
      · have hr1_eq : r + 1 = 2 * m := by omega
        rw [hR_congr hr1_eq (by omega) (by omega), hGetCongr rim hr1_eq (by omega) (by omega),
            hRim2m_eq]
        exact hR_2m.1
    have hSub : E₂ ⊆ T ∧ rim[r]'(by omega) ⊆ T ∧ rim[r + 1]'(by omega) ⊆ T := by
      have hMod : r % 2 = 0 ∨ r % 2 = 1 := by omega
      rcases hMod with hr_even | hr_odd
      · let a : ℕ := r / 2
        have hr_eq : r = 2 * a := by omega
        have hidx_eq : idx = a := by dsimp only [idx]; omega
        have ha1 : 1 ≤ a := by omega
        have ham : a < m := by omega
        let k : ℕ := a - 1
        have hk_a : k + 1 = a := by omega
        have hT_eq : T = ({u_hat, v_hat, wChain[k]'(by omega), wChain[k + 1]'(by omega)} :
            Finset (Fin M.n)) := by
          calc T = zhTetFinset (tChain[k + 1]'(by omega)) :=
                congrArg zhTetFinset (hGetCongr tChain (by omega) _ _)
            _ = _ := hta_eq k (by omega) (by omega)
        have hrr : rim[r]'(by omega) = T := by
          calc rim[r]'(by omega) = rim[2 * a]'(by omega) := hGetCongr rim hr_eq _ _
            _ = zhTetFinset (tChain[a]'(by omega)) := hRimEven a (le_of_lt ham)
            _ = T := congrArg zhTetFinset (hGetCongr tChain hidx_eq.symm _ _)
        have hrr1 : rim[r + 1]'(by omega) =
            ({u_hat, v_hat, wChain[k + 1]'(by omega)} : Finset (Fin M.n)) := by
          calc rim[r + 1]'(by omega) = rim[2 * a + 1]'(by omega) := hGetCongr rim (by omega) _ _
            _ = {u_hat, v_hat, wChain[a]'ham} := hRimOdd a ham
            _ = {u_hat, v_hat, wChain[k + 1]'(by omega)} := by
                rw [hGetCongr wChain hk_a.symm _ _]
        refine ⟨?_, by rw [hrr], ?_⟩
        · rw [hT_eq]
          exact Finset.insert_subset_iff.mpr ⟨by simp,
            Finset.singleton_subset_iff.mpr (by simp)⟩
        · rw [hrr1, hT_eq]
          exact Finset.insert_subset_iff.mpr ⟨by simp,
            Finset.insert_subset_iff.mpr ⟨by simp,
              Finset.singleton_subset_iff.mpr (by simp)⟩⟩
      · let a : ℕ := r / 2
        have hr_eq : r = 2 * a + 1 := by omega
        have hidx_eq : idx = a + 1 := by dsimp only [idx]; omega
        have ham : a < m := by omega
        have hrr1 : rim[r + 1]'(by omega) = T := by
          calc rim[r + 1]'(by omega) = rim[2 * (a + 1)]'(by omega) := hGetCongr rim (by omega) _ _
            _ = zhTetFinset (tChain[a + 1]'(by omega)) := hRimEven (a + 1) (by omega)
            _ = T := congrArg zhTetFinset (hGetCongr tChain hidx_eq.symm _ _)
        by_cases ha1_lt : a + 1 < m
        · have hT_eq : T = ({u_hat, v_hat, wChain[a]'ham, wChain[a + 1]'ha1_lt} :
              Finset (Fin M.n)) := by
            calc T = zhTetFinset (tChain[a + 1]'(by omega)) :=
                  congrArg zhTetFinset (hGetCongr tChain hidx_eq _ _)
              _ = _ := hta_eq a ha1_lt (by omega)
          have hrr : rim[r]'(by omega) = ({u_hat, v_hat, wChain[a]'ham} : Finset (Fin M.n)) := by
            calc rim[r]'(by omega) = rim[2 * a + 1]'(by omega) := hGetCongr rim hr_eq _ _
              _ = _ := hRimOdd a ham
          refine ⟨?_, ?_, by rw [hrr1]⟩
          · rw [hT_eq]
            exact Finset.insert_subset_iff.mpr ⟨by simp,
              Finset.singleton_subset_iff.mpr (by simp)⟩
          · rw [hrr, hT_eq]
            exact Finset.insert_subset_iff.mpr ⟨by simp,
              Finset.insert_subset_iff.mpr ⟨by simp,
                Finset.singleton_subset_iff.mpr (by simp)⟩⟩
        · have ha_m1 : a = m - 1 := by omega
          have hT_eq : T = ({u_hat, v_hat, y_next, wChain[m - 1]'(by omega)} : Finset (Fin M.n)) := by
            calc T = zhTetFinset (tChain[m]'hm_lt_t) :=
                  congrArg zhTetFinset (hGetCongr tChain (by omega) _ _)
              _ = _ := hTetM_eq
          have hrr : rim[r]'(by omega) =
              ({u_hat, v_hat, wChain[m - 1]'(by omega)} : Finset (Fin M.n)) := by
            calc rim[r]'(by omega) = rim[2 * a + 1]'(by omega) := hGetCongr rim hr_eq _ _
              _ = {u_hat, v_hat, wChain[a]'ham} := hRimOdd a ham
              _ = {u_hat, v_hat, wChain[m - 1]'(by omega)} := by
                  rw [hGetCongr wChain ha_m1 _ _]
          refine ⟨?_, ?_, by rw [hrr1]⟩
          · rw [hT_eq]
            exact Finset.insert_subset_iff.mpr ⟨by simp,
              Finset.singleton_subset_iff.mpr (by simp)⟩
          · rw [hrr, hT_eq]
            exact Finset.insert_subset_iff.mpr ⟨by simp,
              Finset.insert_subset_iff.mpr ⟨by simp,
                Finset.singleton_subset_iff.mpr (by simp)⟩⟩
    exact ⟨hSub.1 (by simp [E₂]),
      hCarrMono hSub.1 (hBaryCarr E₂ ⟨u_hat, by simp [E₂]⟩),
      hCarrMono hSub.2.1 hCarr_r,
      hCarrMono hSub.2.2 hCarr_r1⟩

  have hTetM_props :
      u_hat ∈ zhTetFinset (tChain[m]'hm_lt_t) ∧
      b_e ∈ zhSimplexCarrier M.n (zhTetFinset (tChain[m]'hm_lt_t)) ∧
      b_f ∈ zhSimplexCarrier M.n (zhTetFinset (tChain[m]'hm_lt_t)) ∧
      R (2 * m - 1) (by omega) ∈ zhSimplexCarrier M.n (zhTetFinset (tChain[m]'hm_lt_t)) ∧
      R (2 * m) (by omega) ∈ zhSimplexCarrier M.n (zhTetFinset (tChain[m]'hm_lt_t)) := by
    have hadj := hAdjTet (2 * m - 1) (by omega) (by omega)
    have hTetEq : zhTetFinset (tChain[(2 * m - 1 + 1) / 2]'(by omega)) =
        zhTetFinset (tChain[m]'hm_lt_t) :=
      congrArg zhTetFinset (hGetCongr tChain (by omega) _ _)
    have hF3_sub : F₃ ⊆ zhTetFinset (tChain[m]'hm_lt_t) := by
      rw [hTetM_eq]
      exact Finset.insert_subset_iff.mpr ⟨by simp,
        Finset.insert_subset_iff.mpr ⟨by simp,
          Finset.singleton_subset_iff.mpr (by simp)⟩⟩
    refine ⟨?_, ?_, hCarrMono hF3_sub (hBaryCarr F₃ ⟨u_hat, by simp [F₃]⟩), ?_, hR_2m.1⟩
    · have h := hadj.1; rwa [hTetEq] at h
    · have h := hadj.2.1; rwa [hTetEq] at h
    · have h := hadj.2.2.1; rwa [hTetEq] at h

  
  refine ⟨hConj1, hConj2, hConj3, hConj4, hConj5, ?_⟩
  intro σ hσ s hs
  let w : Fin M.n → ℝ := W_next σ s
  change w ∈ cut2sbLocalHalfCupSet M c₁ h_ext V_S u_hat b ∧ _

  
  have hRegimes :
      (∃ t ∈ M.tets, u_hat ∈ zhTetFinset t ∧
        (if b then ∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y
         else ∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁) ∧
        w ∈ zhSimplexCarrier M.n (zhTetFinset t)) ∧
      (∑ z ∈ V_S, w z) = 1 - s / 2 ∧
      (∑ c : Fin m, w (wChain[c.val]'c.isLt)) = s / 2 ∧
      w u_hat = w v_hat ∧
      (∀ z ∈ V_S, z ≠ u_hat → z ≠ v_hat → z ≠ y_next → w z = 0) ∧
      (3 * w y_next =
        @ite _ ((m : ℝ) * σ ≤ ((m : ℝ) - 1) * s) (Classical.propDecidable _) 0
          (@ite _ (σ ≤ s) (Classical.propDecidable _)
            (((m : ℝ) * σ - ((m : ℝ) - 1) * s) / 2)
            (σ - s / 2))) ∧
      (((m : ℝ) - 1) * s ≤ (m : ℝ) * σ → ∀ htL : m < tChain.length,
        w ∈ zhSimplexCarrier M.n (zhTetFinset (tChain[m]'htL))) ∧
      (0 < s → (m : ℝ) * σ ≤ ((m : ℝ) - 1) * s →
        4 * (∑ c : Fin m, (c.val : ℝ) * w (wChain[c.val]'c.isLt)) =
          s * ((m : ℝ) - 1) + (m : ℝ) * σ) := by
    rcases le_or_gt s σ with hs_le_σ | hσ_lt_s
    · 
      have hmem : (σ, s) ∈ D_ge := ⟨⟨hσ, hs⟩, hs_le_σ⟩
      have hw_eq : w = (1 - σ) • b_e + (σ - s) • b_f + s • R (2 * m) (by omega) :=
        hEq_Dge' σ s hmem
      have hw_carr_m : w ∈ zhSimplexCarrier M.n (zhTetFinset (tChain[m]'hm_lt_t)) := by
        rw [hw_eq]
        exact hCarrConv3 _ hTetM_props.2.1 hTetM_props.2.2.1 hTetM_props.2.2.2.2
          (by linarith [hσ.2]) (by linarith) hs.1 (by ring)
      have ht_in : tChain[m]'hm_lt_t ∈ tChain := List.getElem_mem hm_lt_t
      have hTetEx : ∃ t ∈ M.tets, u_hat ∈ zhTetFinset t ∧
          (if b then ∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y
           else ∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁) ∧
          w ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
        ⟨tChain[m]'hm_lt_t, (htSide _ ht_in).1, hTetM_props.1, (htSide _ ht_in).2, hw_carr_m⟩
      have hSumVS : (∑ z ∈ V_S, w z) = 1 - s / 2 := by
        rw [hw_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hbe_VS, hbf_VS, hR_2m.2.1]
        ring
      have hSumWC : (∑ c : Fin m, w (wChain[c.val]'c.isLt)) = s / 2 := by
        rw [hw_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
          hbe_wc, hbf_wc, Finset.sum_const_zero, mul_zero, add_zero]
        rw [hR_2m.2.2.1]
        ring
      have huv_eq : w u_hat = w v_hat := by
        rw [hw_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hbe_u, hbe_v, hbf_u, hbf_v, hR_2m.2.2.2.1, hR_2m.2.2.2.2.1]
      have hZeroVS : ∀ z ∈ V_S, z ≠ u_hat → z ≠ v_hat → z ≠ y_next → w z = 0 := by
        intro z hz hzu hzv hzyn
        rw [hw_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hbe_out z hzu hzv, hbf_out z hzu hzv hzyn, hR_2m.2.2.2.2.2.2 z hz hzu hzv hzyn,
          mul_zero, add_zero]
      have h3yn : 3 * w y_next =
          @ite _ ((m : ℝ) * σ ≤ ((m : ℝ) - 1) * s) (Classical.propDecidable _) 0
            (@ite _ (σ ≤ s) (Classical.propDecidable _)
              (((m : ℝ) * σ - ((m : ℝ) - 1) * s) / 2)
              (σ - s / 2)) := by
        have hval : 3 * w y_next = σ - s / 2 := by
          rw [hw_eq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hbe_yn, hbf_yn, hR_2m.2.2.2.2.2.1]
          ring
        rw [hval]
        by_cases h1 : (m : ℝ) * σ ≤ ((m : ℝ) - 1) * s
        · rw [ite_cond_eq_true _ _ (eq_true h1)]
          have hms_le : (m : ℝ) * s ≤ (m : ℝ) * σ :=
            mul_le_mul_of_nonneg_left hs_le_σ (le_of_lt hm_real_pos)
          have hs0 : s = 0 := by linarith [hs.1]
          have h1σ : 1 * σ ≤ (m : ℝ) * σ := mul_le_mul_of_nonneg_right hm_real_ge1 hσ.1
          have hσ0 : σ = 0 := by rw [hs0, mul_zero] at h1; linarith [hσ.1]
          linarith
        · rw [ite_cond_eq_false _ _ (eq_false h1)]
          by_cases h2 : σ ≤ s
          · rw [ite_cond_eq_true _ _ (eq_true h2)]
            have heq : σ = s := le_antisymm h2 hs_le_σ
            rw [heq]; ring
          · rw [ite_cond_eq_false _ _ (eq_false h2)]
      have h610 : 0 < s → (m : ℝ) * σ ≤ ((m : ℝ) - 1) * s →
          4 * (∑ c : Fin m, (c.val : ℝ) * w (wChain[c.val]'c.isLt)) =
            s * ((m : ℝ) - 1) + (m : ℝ) * σ := by
        intro hs_pos hm_le
        have hms_le : (m : ℝ) * s ≤ (m : ℝ) * σ :=
          mul_le_mul_of_nonneg_left hs_le_σ (le_of_lt hm_real_pos)
        linarith
      exact ⟨hTetEx, hSumVS, hSumWC, huv_eq, hZeroVS, h3yn, fun _ _ => hw_carr_m, h610⟩
    · 
      have hs_pos : 0 < s := lt_of_le_of_lt hσ.1 hσ_lt_s
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      rcases lt_or_ge (((m : ℝ) - 1) * s) ((m : ℝ) * σ) with hSeam_lt | hSeam_le
      · 
        let j : Fin m := ⟨m - 1, by omega⟩
        let β : ℝ := ((m : ℝ) * σ - ((m : ℝ) - 1) * s) / s
        have hj_cast : (j.val : ℝ) = (m : ℝ) - 1 := by
          dsimp only [j]; rw [Nat.cast_sub hw1, Nat.cast_one]
        have hβ0 : 0 ≤ β := div_nonneg (by linarith) (le_of_lt hs_pos)
        have hβ1 : β ≤ 1 := by
          have hmσ_le : (m : ℝ) * σ ≤ (m : ℝ) * s :=
            mul_le_mul_of_nonneg_left (le_of_lt hσ_lt_s) (le_of_lt hm_real_pos)
          exact (div_le_one hs_pos).mpr (by linarith)
        have hσ_param : s * (((j.val : ℝ) + β) / (m : ℝ)) = σ := by
          rw [hj_cast]
          dsimp only [β]
          field_simp [hs_ne, hm_real_ne]
          ring
        have hw_eq : w = (1 - s) • b_e +
            s • ((1 - β) • R (2 * m - 1) (by omega) + β • R (2 * m) (by omega)) := by
          dsimp only [w]
          rw [← hσ_param, hEvalSeg s hs hs_pos j β ⟨hβ0, hβ1⟩,
              hR_congr (show m + j.val = 2 * m - 1 by dsimp only [j]; omega) _ _,
              hR_congr (show m + j.val + 1 = 2 * m by dsimp only [j]; omega) _ _]
        have hw_carr_m : w ∈ zhSimplexCarrier M.n (zhTetFinset (tChain[m]'hm_lt_t)) := by
          rw [hw_eq]
          exact hCarrConv2 _ hTetM_props.2.1
            (hCarrConv2 _ hTetM_props.2.2.2.1 hTetM_props.2.2.2.2
              (by linarith) hβ0 (by ring))
            (by linarith [hs.2]) hs.1 (by ring)
        have ht_in : tChain[m]'hm_lt_t ∈ tChain := List.getElem_mem hm_lt_t
        have hTetEx : ∃ t ∈ M.tets, u_hat ∈ zhTetFinset t ∧
            (if b then ∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y
             else ∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁) ∧
            w ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
          ⟨tChain[m]'hm_lt_t, (htSide _ ht_in).1, hTetM_props.1, (htSide _ ht_in).2, hw_carr_m⟩
        have hR_prev := hR_int (2 * m - 1) (by omega) (by omega)
        have hSumVS : (∑ z ∈ V_S, w z) = 1 - s / 2 := by
          rw [hw_eq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hbe_VS, hR_prev.2.1, hR_2m.2.1]
          ring
        have hSumWC : (∑ c : Fin m, w (wChain[c.val]'c.isLt)) = s / 2 := by
          rw [hw_eq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
            hbe_wc, mul_zero, zero_add]
          rw [hR_prev.2.2.1, hR_2m.2.2.1]
          ring
        have huv_eq : w u_hat = w v_hat := by
          rw [hw_eq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hbe_u, hbe_v, hR_prev.2.2.2.1, hR_prev.2.2.2.2.1, hR_2m.2.2.2.1, hR_2m.2.2.2.2.1]
        have hZeroVS : ∀ z ∈ V_S, z ≠ u_hat → z ≠ v_hat → z ≠ y_next → w z = 0 := by
          intro z hz hzu hzv hzyn
          rw [hw_eq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hbe_out z hzu hzv, hR_prev.2.2.2.2.2.2.1 z hz hzu hzv,
            hR_2m.2.2.2.2.2.2 z hz hzu hzv hzyn, mul_zero, add_zero]
        have h3yn : 3 * w y_next =
            @ite _ ((m : ℝ) * σ ≤ ((m : ℝ) - 1) * s) (Classical.propDecidable _) 0
              (@ite _ (σ ≤ s) (Classical.propDecidable _)
                (((m : ℝ) * σ - ((m : ℝ) - 1) * s) / 2)
                (σ - s / 2)) := by
          rw [ite_cond_eq_false _ _ (eq_false (not_le_of_gt hSeam_lt)),
              ite_cond_eq_true _ _ (eq_true (le_of_lt hσ_lt_s)), hw_eq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hbe_yn, hR_prev.2.2.2.2.2.1, hR_2m.2.2.2.2.2.1]
          dsimp only [β]
          field_simp [hs_ne]
          ring
        have h610 : 0 < s → (m : ℝ) * σ ≤ ((m : ℝ) - 1) * s →
            4 * (∑ c : Fin m, (c.val : ℝ) * w (wChain[c.val]'c.isLt)) =
              s * ((m : ℝ) - 1) + (m : ℝ) * σ :=
          fun _ hm_le => False.elim ((not_le_of_gt hSeam_lt) hm_le)
        exact ⟨hTetEx, hSumVS, hSumWC, huv_eq, hZeroVS, h3yn, fun _ _ => hw_carr_m, h610⟩
      · 
        by_cases hm2 : 2 ≤ m
        · 
          let x : ℝ := (m : ℝ) * (σ / s)
          have hx0 : 0 ≤ x :=
            mul_nonneg (le_of_lt hm_real_pos) (div_nonneg hσ.1 (le_of_lt hs_pos))
          have hx_hi : x ≤ (m : ℝ) - 1 := by
            have hs_inv_nonneg : 0 ≤ s⁻¹ := inv_nonneg.mpr (le_of_lt hs_pos)
            calc x = ((m : ℝ) * σ) * s⁻¹ := by dsimp only [x]; ring
              _ ≤ (((m : ℝ) - 1) * s) * s⁻¹ := mul_le_mul_of_nonneg_right hSeam_le hs_inv_nonneg
              _ = (m : ℝ) - 1 := by rw [mul_assoc, mul_inv_cancel₀ hs_ne, mul_one]
          have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub hw1, Nat.cast_one]
          have hm2_cast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
            rw [Nat.cast_sub hm2]; norm_num
          let f_nat : ℕ := (Int.floor x).toNat
          have hf_nonneg : 0 ≤ Int.floor x := Int.floor_nonneg.mpr hx0
          have hf_int : (f_nat : ℤ) = Int.floor x := Int.toNat_of_nonneg hf_nonneg
          have hf_real : (f_nat : ℝ) = (Int.floor x : ℝ) := by exact_mod_cast hf_int
          let j_nat : ℕ := min (m - 2) f_nat
          let j : Fin m := ⟨j_nat, by omega⟩
          let β : ℝ := x - (j_nat : ℝ)
          have hβ0 : 0 ≤ β := by
            have hj_le_f : (j_nat : ℝ) ≤ (f_nat : ℝ) := by exact_mod_cast Nat.min_le_right _ _
            have hf_le_x : (Int.floor x : ℝ) ≤ x := Int.floor_le x
            dsimp only [β]
            linarith
          have hSeamEqProps : x = (m : ℝ) - 1 → j_nat = m - 2 ∧ β = 1 := by
            intro hx_eq
            have hx_int : x = (((m - 1 : ℕ) : ℤ) : ℝ) := by
              rw [Int.cast_natCast, hm1_cast, hx_eq]
            have hfl_eq : Int.floor x = ((m - 1 : ℕ) : ℤ) := by
              rw [hx_int, Int.floor_intCast]
            have hf_eq : f_nat = m - 1 := by omega
            have hj_eq : j_nat = m - 2 := by dsimp only [j_nat]; omega
            refine ⟨hj_eq, ?_⟩
            dsimp only [β]
            rw [hx_eq, hj_eq, hm2_cast]
            ring
          have hβ1 : β ≤ 1 := by
            rcases lt_or_eq_of_le hx_hi with hx_lt | hx_eq
            · have hx_lt_z : x < (((m - 1 : ℕ) : ℤ) : ℝ) := by
                rwa [Int.cast_natCast, hm1_cast]
              have hfl_lt : Int.floor x < ((m - 1 : ℕ) : ℤ) := Int.floor_lt.mpr hx_lt_z
              have hf_le : f_nat ≤ m - 2 := by omega
              have hj_eq : j_nat = f_nat := Nat.min_eq_right hf_le
              have hj_real : (j_nat : ℝ) = (Int.floor x : ℝ) := by rw [hj_eq, hf_real]
              have hlt1 := Int.lt_floor_add_one x
              dsimp only [β]
              linarith
            · exact le_of_eq (hSeamEqProps hx_eq).2
          have hσ_param : s * (((j.val : ℝ) + β) / (m : ℝ)) = σ := by
            have hjb : (j.val : ℝ) + β = x := by dsimp only [j, β]; ring
            rw [hjb]
            dsimp only [x]
            rw [mul_div_cancel_left₀ (σ / s) hm_real_ne, mul_div_cancel₀ σ hs_ne]
          let r₀ : ℕ := m + j_nat
          have hr₀_ge1 : 1 ≤ r₀ := by omega
          have hr₁_lt2m : r₀ + 1 < 2 * m := by dsimp only [r₀, j_nat]; omega
          have hr₀_lt2m : r₀ < 2 * m := by omega
          have hw_eq : w = (1 - s) • b_e +
              s • ((1 - β) • R r₀ (by omega) + β • R (r₀ + 1) (by omega)) :=
            (congrArg (fun z => W_next z s) hσ_param.symm).trans
              (hEvalSeg s hs hs_pos j β ⟨hβ0, hβ1⟩)
          let idx₀ : ℕ := (r₀ + 1) / 2
          have hidx₀_lt : idx₀ < tChain.length := by dsimp only [idx₀]; omega
          have hadj₀ := hAdjTet r₀ hr₀_ge1 hr₀_lt2m
          have hw_carr₀ : w ∈ zhSimplexCarrier M.n (zhTetFinset (tChain[idx₀]'hidx₀_lt)) := by
            rw [hw_eq]
            exact hCarrConv2 _ hadj₀.2.1
              (hCarrConv2 _ hadj₀.2.2.1 hadj₀.2.2.2 (by linarith) hβ0 (by ring))
              (by linarith [hs.2]) hs.1 (by ring)
          have ht₀_in : tChain[idx₀]'hidx₀_lt ∈ tChain := List.getElem_mem hidx₀_lt
          have hTetEx : ∃ t ∈ M.tets, u_hat ∈ zhTetFinset t ∧
              (if b then ∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y
               else ∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁) ∧
              w ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
            ⟨tChain[idx₀]'hidx₀_lt, (htSide _ ht₀_in).1, hadj₀.1, (htSide _ ht₀_in).2, hw_carr₀⟩
          have hRr0 := hR_int r₀ hr₀_ge1 hr₀_lt2m
          have hRr1 := hR_int (r₀ + 1) (by omega) hr₁_lt2m
          have hSumVS : (∑ z ∈ V_S, w z) = 1 - s / 2 := by
            rw [hw_eq]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hbe_VS, hRr0.2.1, hRr1.2.1]
            ring
          have hSumWC : (∑ c : Fin m, w (wChain[c.val]'c.isLt)) = s / 2 := by
            rw [hw_eq]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
              hbe_wc, mul_zero, zero_add]
            rw [hRr0.2.2.1, hRr1.2.2.1]
            ring
          have huv_eq : w u_hat = w v_hat := by
            rw [hw_eq]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hbe_u, hbe_v, hRr0.2.2.2.1, hRr0.2.2.2.2.1, hRr1.2.2.2.1, hRr1.2.2.2.2.1]
          have hZeroVS : ∀ z ∈ V_S, z ≠ u_hat → z ≠ v_hat → z ≠ y_next → w z = 0 := by
            intro z hz hzu hzv _hzyn
            rw [hw_eq]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hbe_out z hzu hzv, hRr0.2.2.2.2.2.2.1 z hz hzu hzv,
              hRr1.2.2.2.2.2.2.1 z hz hzu hzv, mul_zero, add_zero]
          have h3yn : 3 * w y_next =
              @ite _ ((m : ℝ) * σ ≤ ((m : ℝ) - 1) * s) (Classical.propDecidable _) 0
                (@ite _ (σ ≤ s) (Classical.propDecidable _)
                  (((m : ℝ) * σ - ((m : ℝ) - 1) * s) / 2)
                  (σ - s / 2)) := by
            rw [ite_cond_eq_true _ _ (eq_true hSeam_le), hw_eq]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hbe_yn, hRr0.2.2.2.2.2.1, hRr1.2.2.2.2.2.1]
            ring
          have h69 : ((m : ℝ) - 1) * s ≤ (m : ℝ) * σ → ∀ htL : m < tChain.length,
              w ∈ zhSimplexCarrier M.n (zhTetFinset (tChain[m]'htL)) := by
            intro hSeam_ge _htL
            have hm_eq_s : (m : ℝ) * σ = ((m : ℝ) - 1) * s := le_antisymm hSeam_le hSeam_ge
            have hx_eq : x = (m : ℝ) - 1 := by
              dsimp only [x]
              calc (m : ℝ) * (σ / s) = ((m : ℝ) * σ) / s := by ring
                _ = (((m : ℝ) - 1) * s) / s := by rw [hm_eq_s]
                _ = (m : ℝ) - 1 := mul_div_cancel_right₀ _ hs_ne
            obtain ⟨hj_eq, hβ_eq⟩ := hSeamEqProps hx_eq
            have hr1_eq : r₀ + 1 = 2 * m - 1 := by dsimp only [r₀]; omega
            have hw_seam : w = (1 - s) • b_e + s • R (2 * m - 1) (by omega) := by
              rw [hw_eq, hβ_eq, sub_self, zero_smul, one_smul, zero_add,
                  hR_congr hr1_eq _ _]
            rw [hw_seam]
            exact hCarrConv2 _ hTetM_props.2.1 hTetM_props.2.2.2.1
              (by linarith [hs.2]) hs.1 (by ring)
          have h610 : 0 < s → (m : ℝ) * σ ≤ ((m : ℝ) - 1) * s →
              4 * (∑ c : Fin m, (c.val : ℝ) * w (wChain[c.val]'c.isLt)) =
                s * ((m : ℝ) - 1) + (m : ℝ) * σ := by
            intro _hs_pos _hm_le
            have hEach : ∀ c : Fin m,
                (c.val : ℝ) * w (wChain[c.val]'c.isLt) =
                  s * (1 - β) * ((c.val : ℝ) * R r₀ (by omega) (wChain[c.val]'c.isLt)) +
                  s * β * ((c.val : ℝ) * R (r₀ + 1) (by omega) (wChain[c.val]'c.isLt)) := by
              intro c
              rw [hw_eq]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_wc c]
              ring
            simp_rw [hEach]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                hRr0.2.2.2.2.2.2.2, hRr1.2.2.2.2.2.2.2]
            have hr0_cast : (r₀ : ℝ) = (m : ℝ) + (j_nat : ℝ) := by dsimp only [r₀]; push_cast; ring
            have hr1_cast : ((r₀ + 1 : ℕ) : ℝ) = (m : ℝ) + (j_nat : ℝ) + 1 := by
              dsimp only [r₀]; push_cast; ring
            have hsx : s * x = (m : ℝ) * σ := by
              dsimp only [x]
              calc s * ((m : ℝ) * (σ / s)) = (m : ℝ) * (s * (σ / s)) := by ring
                _ = (m : ℝ) * σ := by rw [mul_div_cancel₀ σ hs_ne]
            rw [hr0_cast, hr1_cast]
            dsimp only [β]
            linarith
          exact ⟨hTetEx, hSumVS, hSumWC, huv_eq, hZeroVS, h3yn, h69, h610⟩
        · 
          have hm1_eq : m = 1 := by omega
          have hm1_real : (m : ℝ) = 1 := by rw [hm1_eq]; norm_num
          have hσ0 : σ = 0 := by
            have hle0 : (1 : ℝ) * σ ≤ (1 - 1) * s := by rwa [hm1_real] at hSeam_le
            linarith [hσ.1]
          have hw_eq : w = (1 - s) • b_e + s • R 1 (by omega) := by
            dsimp only [w]
            rw [hσ0, hConj3 s hs (by omega)]
            exact congrArg (fun x => (1 - s) • b_e + s • x) (hR_congr hm1_eq _ _)
          have hR1_carr : R 1 (by omega) ∈ zhSimplexCarrier M.n (zhTetFinset (tChain[m]'hm_lt_t)) := by
            rw [hR_congr (show 1 = 2 * m - 1 by omega) _ _]
            exact hTetM_props.2.2.2.1
          have hw_carr_m : w ∈ zhSimplexCarrier M.n (zhTetFinset (tChain[m]'hm_lt_t)) := by
            rw [hw_eq]
            exact hCarrConv2 _ hTetM_props.2.1 hR1_carr (by linarith [hs.2]) hs.1 (by ring)
          have ht_in : tChain[m]'hm_lt_t ∈ tChain := List.getElem_mem hm_lt_t
          have hTetEx : ∃ t ∈ M.tets, u_hat ∈ zhTetFinset t ∧
              (if b then ∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y
               else ∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁) ∧
              w ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
            ⟨tChain[m]'hm_lt_t, (htSide _ ht_in).1, hTetM_props.1, (htSide _ ht_in).2, hw_carr_m⟩
          have hR1 := hR_int 1 le_rfl (by omega)
          have hSumVS : (∑ z ∈ V_S, w z) = 1 - s / 2 := by
            rw [hw_eq]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hbe_VS, hR1.2.1]
            ring
          have hSumWC : (∑ c : Fin m, w (wChain[c.val]'c.isLt)) = s / 2 := by
            rw [hw_eq]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
              hbe_wc, mul_zero, zero_add]
            rw [hR1.2.2.1]
            ring
          have huv_eq : w u_hat = w v_hat := by
            rw [hw_eq]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hbe_u, hbe_v, hR1.2.2.2.1, hR1.2.2.2.2.1]
          have hZeroVS : ∀ z ∈ V_S, z ≠ u_hat → z ≠ v_hat → z ≠ y_next → w z = 0 := by
            intro z hz hzu hzv _hzyn
            rw [hw_eq]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hbe_out z hzu hzv, hR1.2.2.2.2.2.2.1 z hz hzu hzv, mul_zero, add_zero]
          have h3yn : 3 * w y_next =
              @ite _ ((m : ℝ) * σ ≤ ((m : ℝ) - 1) * s) (Classical.propDecidable _) 0
                (@ite _ (σ ≤ s) (Classical.propDecidable _)
                  (((m : ℝ) * σ - ((m : ℝ) - 1) * s) / 2)
                  (σ - s / 2)) := by
            rw [ite_cond_eq_true _ _ (eq_true hSeam_le), hw_eq]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hbe_yn, hR1.2.2.2.2.2.1]
            ring
          have h610 : 0 < s → (m : ℝ) * σ ≤ ((m : ℝ) - 1) * s →
              4 * (∑ c : Fin m, (c.val : ℝ) * w (wChain[c.val]'c.isLt)) =
                s * ((m : ℝ) - 1) + (m : ℝ) * σ := by
            intro _ _
            have hZeroSum : (∑ c : Fin m, (c.val : ℝ) * w (wChain[c.val]'c.isLt)) = 0 := by
              refine Finset.sum_eq_zero fun c _ => ?_
              have hc0 : (c.val : ℝ) = 0 := by
                have hc_nat : c.val = 0 := by have := c.isLt; omega
                exact_mod_cast hc_nat
              rw [hc0, zero_mul]
            rw [hZeroSum, hm1_real, hσ0]
            ring
          exact ⟨hTetEx, hSumVS, hSumWC, huv_eq, hZeroVS, h3yn, fun _ _ => hw_carr_m, h610⟩

  
  obtain ⟨hTetEx, hSumVS, hSumWC, huv_eq, hZeroVS, h3yn, h69, h610⟩ := hRegimes

  have hSumF3 : (∑ z ∈ F₃, w z) = 1 - s / 2 := by
    rw [Finset.sum_subset hF₃_sub_VS (fun z hz hnot => by
      simp only [F₃, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hZeroVS z hz hnot.1 hnot.2.1 hnot.2.2)]
    exact hSumVS

  have h2u_yn : 2 * w u_hat + w y_next = 1 - s / 2 := by
    dsimp only [F₃] at hSumF3
    rw [Finset.sum_insert (by simp [huv, huyn]),
        Finset.sum_insert (by simp [hvyn]),
        Finset.sum_singleton, ← huv_eq] at hSumF3
    linarith

  have hMaster : 2 * (w u_hat - w y_next) = (1 - s / 2) - 3 * w y_next := by
    linarith [h2u_yn]

  have h3yn_bounds : 3 * w y_next ≤ 1 - s / 2 ∧ (3 * w y_next = 1 - s / 2 ↔ σ = 1) := by
    by_cases h1 : (m : ℝ) * σ ≤ ((m : ℝ) - 1) * s
    · have hval : 3 * w y_next = 0 := by
        rw [h3yn, ite_cond_eq_true _ _ (eq_true h1)]
      refine ⟨by linarith [hs.2, hval], ?_⟩
      constructor
      · intro heq; linarith [hs.2, hval, heq]
      · intro hσ1
        have hle_m1 : ((m : ℝ) - 1) * s ≤ ((m : ℝ) - 1) * 1 :=
          mul_le_mul_of_nonneg_left hs.2 (by linarith)
        rw [hσ1] at h1
        linarith
    · by_cases h2 : σ ≤ s
      · have hval : 3 * w y_next = ((m : ℝ) * σ - ((m : ℝ) - 1) * s) / 2 := by
          rw [h3yn, ite_cond_eq_false _ _ (eq_false h1),
              ite_cond_eq_true _ _ (eq_true h2)]
        have hmσ_le : (m : ℝ) * σ ≤ (m : ℝ) * s :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt hm_real_pos)
        have hle_half : ((m : ℝ) * σ - ((m : ℝ) - 1) * s) / 2 ≤ s / 2 := by linarith
        refine ⟨by linarith [hs.2, hval, hle_half], ?_⟩
        constructor
        · intro heq
          have hs1 : s = 1 := by linarith [hs.2, hval, hle_half, heq]
          have hmσ_eq : (m : ℝ) * σ = (m : ℝ) * 1 := by
            rw [hs1] at hval heq
            linarith
          exact mul_left_cancel₀ hm_real_ne hmσ_eq
        · intro hσ1
          have hs1 : s = 1 := le_antisymm hs.2 (hσ1 ▸ h2)
          rw [hval, hσ1, hs1]
          ring
      · have hval : 3 * w y_next = σ - s / 2 := by
          rw [h3yn, ite_cond_eq_false _ _ (eq_false h1),
              ite_cond_eq_false _ _ (eq_false h2)]
        refine ⟨by linarith [hσ.2, hval], ?_⟩
        rw [hval]
        exact ⟨fun h => by linarith, fun h => by rw [h]⟩

  have hConj68 : w y_next = w u_hat ↔ σ = 1 := by
    rw [← h3yn_bounds.2]
    exact ⟨fun h => by linarith [hMaster, h], fun h => by linarith [hMaster, h]⟩

  obtain ⟨t_wit, ht_mem, hu_in_t, ht_side, hw_carr⟩ := hTetEx
  have hDom_VS : ∀ v ∈ V_S, w v ≤ w u_hat := by
    intro v hv
    by_cases hvu : v = u_hat
    · rw [hvu]
    · by_cases hvv : v = v_hat
      · rw [hvv, huv_eq]
      · by_cases hvyn' : v = y_next
        · rw [hvyn']; linarith [hMaster, h3yn_bounds.1]
        · rw [hZeroVS v hv hvu hvv hvyn']
          exact hw_carr.1 u_hat

  have hConj61 : w ∈ cut2sbLocalHalfCupSet M c₁ h_ext V_S u_hat b :=
    ⟨t_wit, ht_mem, hu_in_t, ht_side, hw_carr, by rw [hSumVS]; linarith [hs.2], hDom_VS⟩

  have hConj66 : cut2sbCupGamma V_S u_hat w = 1 := by
    have hv_erase : v_hat ∈ V_S.erase u_hat := Finset.mem_erase.mpr ⟨huv.symm, hv_VS⟩
    have hne : (V_S.erase u_hat).Nonempty := ⟨v_hat, hv_erase⟩
    unfold cut2sbCupGamma
    rw [dif_pos hne]
    have hsup_eq : (V_S.erase u_hat).sup' hne (fun v => w v) = w u_hat := by
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le hne _ (fun v hv => hDom_VS v (Finset.mem_erase.mp hv).2)
      · rw [huv_eq]
        exact Finset.le_sup' (fun v => w v) hv_erase
    rw [hsup_eq]
    ring

  have hConj611 : 0 < s → ∀ (j : Fin m) (β : ℝ), β ∈ Set.Icc (0 : ℝ) 1 →
      ∀ hLen : rim.length = 2 * m + 1,
        W_next (s * (((j.val : ℝ) + β) / (m : ℝ))) s =
          (1 - s) • simpBarycenter M.n {u_hat, v_hat} +
          s • ((1 - β) • cut2epSplitBaryPt M V_S (rim[m + j.val]'(by have := j.isLt; omega)) +
               β • cut2epSplitBaryPt M V_S (rim[m + j.val + 1]'(by have := j.isLt; omega))) := by
    intro hs_pos j β hβ _hLen
    exact hEvalSeg s hs hs_pos j β hβ

  exact ⟨hConj61, hSumVS, hSumWC, huv_eq, hZeroVS, hConj66, h3yn, hConj68, h69, h610, hConj611⟩

