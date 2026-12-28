import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem coplanar_chain_step_to_direct_subtri : ∀ (polys₁ polys₂ : List (List R3)) (i : Fin polys₁.length)
      (L₁ : List R3) (A B C : R3) (L₂ : List R3) (c₁ k₁ c₂ k₂ : ℕ),
      let a := projXY A
      let b := projXY B
      let c := projXY C
      let T2D := triHull2D (a, b, c)
      let P₁ := polys₁.getD c₁ []
      let P₂ := polys₁.getD c₂ []
      let e₁ := (projXY (P₁.getD k₁ 0), projXY (P₁.getD ((k₁ + 1) % P₁.length) 0))
      let e₂ := (projXY (P₂.getD k₂ 0), projXY (P₂.getD ((k₂ + 1) % P₂.length) 0))
      CommonTriRegular polys₁ polys₂ i L₁ A B C L₂ →
      polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩ T2D = {a} →
      polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩ T2D = {c} →
      (∀ c₀ < polys₁.length, ∀ k₀ < (polys₁.getD c₀ []).length,
        (c₀, k₀) ≠ (i.val, L₁.length) → (c₀, k₀) ≠ (i.val, L₁.length + 1) →
        projXY ((polys₁.getD c₀ []).getD k₀ 0) ∉ T2D) →
      IsNonIncBgEdgeIdx polys₁ i L₁.length c₁ k₁ →
      IsNonIncBgEdgeIdx polys₁ i L₁.length c₂ k₂ →
      (c₁, k₁) ≠ (c₂, k₂) →
      (∀ c₀ k₀, IsNonIncBgEdgeIdx polys₁ i L₁.length c₀ k₀ →
        (polyEdgeSeg2D polys₁ c₀ k₀ ∩ T2D).Nonempty →
        (c₀, k₀) = (c₁, k₁) ∨ (c₀, k₀) = (c₂, k₂)) →
      liftChainLink polys₁ i L₁ A B C L₂ [a, c] = polys₁ ∧
      liftChainLink polys₁ i L₁ A B C L₂ [a, b, c] = polys₂ ∧
      ∀ ch₁ ch₂ : List (ℝ × ℝ),
        Valid2DSubTriStep a b c e₁ e₂ ch₁ ch₂ →
        DirectSubTriStep
          (liftChainLink polys₁ i L₁ A B C L₂ ch₁)
          (liftChainLink polys₁ i L₁ A B C L₂ ch₂) :=
by
  have getElem_eq_getD : ∀ {α : Type} (L : List α) (k : ℕ) (hk : k < L.length) (defVal : α),
      L[k]'hk = L.getD k defVal := by
    intro α L k hk defVal
    simp [List.getD, List.getElem?_eq_getElem hk]

  have projXY_lin : ∀ (α β : ℝ) (u v : R3),
      projXY (α • u + β • v) = α • projXY u + β • projXY v := by
    intro α β u v
    ext <;> simp [projXY]

  have mem_segment_iff_icc : ∀ (u v p : ℝ × ℝ),
      p ∈ segment ℝ u v ↔ ∃ α ∈ Set.Icc (0 : ℝ) 1, (1 - α) • u + α • v = p := by
    intro u v p
    rw [segment_eq_image]
    simp only [Set.mem_image]

  have plCurve_Ico_eq : ∀ (V : List R3) (h : V.length ≠ 0) (t : ℝ),
      t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) →
      plCurve V t =
        (1 - (t - ((Int.floor t).toNat : ℝ))) •
          V.getD ((Int.floor t).toNat % V.length) 0 +
        (t - ((Int.floor t).toNat : ℝ)) •
          V.getD (((Int.floor t).toNat + 1) % V.length) 0 := by
    intro V h t ht
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hfl : Int.floor (t / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht.1 hn_pos.le, (div_lt_one hn_pos).mpr ht.2⟩
    unfold plCurve
    rw [dif_neg h]
    dsimp only
    have hs_eq : t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) = t := by
      rw [hfl]
      simp
    simp only [hs_eq, getElem_eq_getD _ _ _ (0 : R3)]

  have plCurve_decomp : ∀ (V : List R3), 0 < V.length → ∀ (t : ℝ),
      t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) →
      ∃ (kt : ℕ) (α : ℝ),
        kt < V.length ∧
        α ∈ Set.Ico (0 : ℝ) 1 ∧
        t = (kt : ℝ) + α ∧
        projXY (plCurve V t) =
          (1 - α) • projXY (V.getD kt 0) + α • projXY (V.getD ((kt + 1) % V.length) 0) := by
    intro V hV t ht
    have hV_ne : V.length ≠ 0 := Nat.ne_of_gt hV
    have hz0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht.1
    have hz_lt : Int.floor t < (V.length : ℤ) := by
      rw [Int.floor_lt]
      exact ht.2
    let kt : ℕ := (Int.floor t).toNat
    have hkt_z : (kt : ℤ) = Int.floor t := Int.toNat_of_nonneg hz0
    have hkt_lt : kt < V.length := by omega
    have hkt_le : (kt : ℝ) ≤ t := by
      have h1 := Int.floor_le t
      exact_mod_cast (hkt_z.symm ▸ h1)
    have ht_lt : t < (kt : ℝ) + 1 := by
      have h1 := Int.lt_floor_add_one t
      exact_mod_cast (hkt_z.symm ▸ h1)
    let α : ℝ := t - (kt : ℝ)
    have hα_ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
    have hmod : kt % V.length = kt := Nat.mod_eq_of_lt hkt_lt
    refine ⟨kt, α, hkt_lt, hα_ico, by dsimp [α]; ring, ?_⟩
    rw [plCurve_Ico_eq V hV_ne t ht]
    change projXY ((1 - α) • V.getD (kt % V.length) 0 + α • V.getD ((kt + 1) % V.length) 0) = _
    rw [hmod, projXY_lin]

  have plCurve_at_edge : ∀ (V : List R3) (kt : ℕ), kt < V.length → ∀ {α : ℝ},
      α ∈ Set.Ico (0 : ℝ) 1 →
      (kt : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
      projXY (plCurve V ((kt : ℝ) + α)) =
        (1 - α) • projXY (V.getD kt 0) + α • projXY (V.getD ((kt + 1) % V.length) 0) := by
    intro V kt hkt α ⟨hα0, hα1⟩
    have hV_ne : V.length ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hkt)
    have hkt0 : (0 : ℝ) ≤ (kt : ℝ) := Nat.cast_nonneg kt
    have hkt1 : (kt : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast hkt
    have hs_ico : (kt : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
      ⟨by linarith, by linarith⟩
    have hfl : Int.floor ((kt : ℝ) + α) = (kt : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hnat : (Int.floor ((kt : ℝ) + α)).toNat = kt := by
      rw [hfl]
      exact Int.toNat_natCast kt
    have hmod : kt % V.length = kt := Nat.mod_eq_of_lt hkt
    have hsub : (kt : ℝ) + α - (((Int.floor ((kt : ℝ) + α)).toNat : ℕ) : ℝ) = α := by
      rw [hnat]; ring
    refine ⟨hs_ico, ?_⟩
    rw [plCurve_Ico_eq V hV_ne ((kt : ℝ) + α) hs_ico, hsub, hnat, hmod, projXY_lin]

  have nat_add_ico_inj : ∀ (k₁ k₂ : ℕ) {α₁ α₂ : ℝ},
      α₁ ∈ Set.Ico (0 : ℝ) 1 → α₂ ∈ Set.Ico (0 : ℝ) 1 →
      (k₁ : ℝ) + α₁ = (k₂ : ℝ) + α₂ → k₁ = k₂ ∧ α₁ = α₂ := by
    intro k₁ k₂ α₁ α₂ ⟨h10, h11⟩ ⟨h20, h21⟩ heq
    have hk : k₁ = k₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hr : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        linarith
      · have hr : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        linarith
    subst hk
    exact ⟨rfl, by linarith⟩

  have seg_left_eq_zero : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {u w : E} {α : ℝ},
      u ≠ w → (1 - α) • u + α • w = u → α = 0 := by
    intro E _ _ u w α huw heq
    have hdiff : α • (w - u) = 0 := by
      calc α • (w - u)
        _ = ((1 - α) • u + α • w) - u := by simp only [sub_smul, one_smul, smul_sub]; abel
        _ = u - u := by rw [heq]
        _ = 0 := sub_self u
    exact (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr huw.symm)

  have seg_right_eq_one : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {u w : E} {α : ℝ},
      u ≠ w → (1 - α) • u + α • w = w → α = 1 := by
    intro E _ _ u w α huw heq
    have hdiff : (1 - α) • (u - w) = 0 := by
      calc (1 - α) • (u - w)
        _ = ((1 - α) • u + α • w) - w := by simp only [sub_smul, one_smul, smul_sub]; abel
        _ = w - w := by rw [heq]
        _ = 0 := sub_self w
    have h1 : 1 - α = 0 := (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr huw)
    linarith

  have same_seg_inj : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {u w : E} {α₁ α₂ : ℝ},
      w ≠ u → (1 - α₁) • u + α₁ • w = (1 - α₂) • u + α₂ • w → α₁ = α₂ := by
    intro E _ _ u w α₁ α₂ hwu heq
    have hdiff : (α₁ - α₂) • (w - u) = 0 := by
      calc (α₁ - α₂) • (w - u)
        _ = ((1 - α₁) • u + α₁ • w) - ((1 - α₂) • u + α₂ • w) := by
              simp only [sub_smul, one_smul, smul_sub]; abel
        _ = 0 := sub_eq_zero.mpr heq
    have h0 : α₁ - α₂ = 0 := (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hwu)
    linarith

  have pl_simple_and_edge_union_equiv :
      (∀ V : List R3, 3 ≤ V.length → plPolyImage V = plEdgeUnion V) ∧
      (∀ V : List R3, IsSimplePoly V ↔ SegmentSimple V) := by
    have plCurve_3d_decomp : ∀ (V : List R3), 0 < V.length → ∀ (t : ℝ),
        t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) →
        ∃ (kt : ℕ) (α : ℝ),
          kt < V.length ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧ t = (kt : ℝ) + α ∧
          plCurve V t = (1 - α) • V.getD kt 0 + α • V.getD ((kt + 1) % V.length) 0 := by
      intro V hV t ht
      have hV_ne : V.length ≠ 0 := Nat.ne_of_gt hV
      have hz0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht.1
      have hz_lt : Int.floor t < (V.length : ℤ) := Int.floor_lt.mpr ht.2
      let kt : ℕ := (Int.floor t).toNat
      have hkt_z : (kt : ℤ) = Int.floor t := Int.toNat_of_nonneg hz0
      have hkt_lt : kt < V.length := by omega
      have hkt_le : (kt : ℝ) ≤ t := by
        have h1 := Int.floor_le t; exact_mod_cast (hkt_z.symm ▸ h1)
      have ht_lt : t < (kt : ℝ) + 1 := by
        have h1 := Int.lt_floor_add_one t; exact_mod_cast (hkt_z.symm ▸ h1)
      let α : ℝ := t - (kt : ℝ)
      have hα_ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
      refine ⟨kt, α, hkt_lt, hα_ico, by dsimp [α]; ring, ?_⟩
      rw [plCurve_Ico_eq V hV_ne t ht]
      change (1 - α) • V.getD (kt % V.length) 0 + α • V.getD ((kt + 1) % V.length) 0 = _
      rw [Nat.mod_eq_of_lt hkt_lt]
    have plCurve_3d_at : ∀ (V : List R3) (kt : ℕ), kt < V.length → ∀ {α : ℝ},
        α ∈ Set.Ico (0 : ℝ) 1 →
        (kt : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
        plCurve V ((kt : ℝ) + α) =
          (1 - α) • V.getD kt 0 + α • V.getD ((kt + 1) % V.length) 0 := by
      intro V kt hkt α ⟨hα0, hα1⟩
      have hV_ne : V.length ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hkt)
      have hkt0 : (0 : ℝ) ≤ (kt : ℝ) := Nat.cast_nonneg kt
      have hkt1 : (kt : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast hkt
      have hs_ico : (kt : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) := ⟨by linarith, by linarith⟩
      have hfl : Int.floor ((kt : ℝ) + α) = (kt : ℤ) := by
        rw [Int.floor_eq_iff]; exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hnat : (Int.floor ((kt : ℝ) + α)).toNat = kt := by
        rw [hfl]; exact Int.toNat_natCast kt
      have hsub : (kt : ℝ) + α - (((Int.floor ((kt : ℝ) + α)).toNat : ℕ) : ℝ) = α := by
        rw [hnat]; ring
      refine ⟨hs_ico, ?_⟩
      rw [plCurve_Ico_eq V hV_ne ((kt : ℝ) + α) hs_ico, hsub, hnat, Nat.mod_eq_of_lt hkt]
    refine ⟨?_, ?_⟩
    · intro V hV3
      apply Set.Subset.antisymm
      · rintro X ⟨t, ht, rfl⟩
        obtain ⟨kt, α, hkt, hα, _, hpl⟩ := plCurve_3d_decomp V (by omega) t ht
        unfold plEdgeUnion
        rw [Set.mem_iUnion]
        refine ⟨⟨kt, hkt⟩, ?_⟩
        simp only [getElem_eq_getD V _ _ (0 : R3)]
        rw [segment_eq_image]
        exact ⟨α, ⟨hα.1, hα.2.le⟩, hpl.symm⟩
      · intro X hX
        unfold plEdgeUnion at hX
        rcases Set.mem_iUnion.mp hX with ⟨idx, hX_seg⟩
        simp only [getElem_eq_getD V _ _ (0 : R3)] at hX_seg
        rw [segment_eq_image] at hX_seg
        rcases hX_seg with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        by_cases hα_lt : α < 1
        · obtain ⟨ht, hpl⟩ := plCurve_3d_at V idx.val idx.isLt ⟨hα0, hα_lt⟩
          exact ⟨(idx.val : ℝ) + α, ht, hpl⟩
        · have hα_eq1 : α = 1 := by linarith
          subst hα_eq1
          simp only [sub_self, zero_smul, one_smul, zero_add]
          let j := (idx.val + 1) % V.length
          have hj : j < V.length := Nat.mod_lt _ (by omega)
          obtain ⟨ht, hpl⟩ := plCurve_3d_at V j hj ⟨le_rfl, zero_lt_one⟩
          exact ⟨(j : ℝ) + 0, ht, by simpa using hpl⟩
    · intro V
      constructor
      · rintro ⟨hV3, hInj⟩
        let n := V.length
        have hn_def : n = V.length := rfl
        let param : ℕ → ℝ → ℝ := fun k α =>
          if α < 1 then (k : ℝ) + α else (((k + 1) % n : ℕ) : ℝ)
        have hparam : ∀ (k : ℕ), k < n → ∀ {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
            param k α ∈ Set.Ico (0 : ℝ) (n : ℝ) ∧
            plCurve V (param k α) = (1 - α) • V.getD k 0 + α • V.getD ((k + 1) % n) 0 := by
          intro k hk α ⟨hα0, hα1⟩
          dsimp [param]
          split_ifs with hlt
          · exact plCurve_3d_at V k hk ⟨hα0, hlt⟩
          · have hα_eq1 : α = 1 := by linarith
            subst hα_eq1
            have hj : (k + 1) % n < V.length := Nat.mod_lt _ (by omega)
            obtain ⟨ht, hpl⟩ := plCurve_3d_at V ((k + 1) % n) hj ⟨le_rfl, zero_lt_one⟩
            exact ⟨by simpa [hn_def] using ht, by simpa [hn_def] using hpl⟩
        have mod_succ_ne : ∀ k < n, (k + 1) % n ≠ k := by
          intro k hk
          by_cases hlt : k + 1 < n
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · rw [show k + 1 = n by omega, Nat.mod_self]; omega
        have mod_add2_ne : ∀ k < n, ((k + 1) % n + 1) % n ≠ k := by
          intro k hk
          rw [Nat.mod_add_mod]
          by_cases hlt2 : k + 2 < n
          · rw [Nat.mod_eq_of_lt hlt2]; omega
          · by_cases heq2 : k + 2 = n
            · rw [heq2, Nat.mod_self]; omega
            · have hk1 : k + 1 = n := by omega
              have h1_lt : 1 < n := by omega
              have hm1 : (k + 2) % n = 1 := by
                rw [show k + 2 = n + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt h1_lt]
              rw [hm1]; omega
        have mod_succ_inj : ∀ k₁ k₂ : ℕ, k₁ < n → k₂ < n →
            (k₁ + 1) % n = (k₂ + 1) % n → k₁ = k₂ := by
          intro k₁ k₂ hk₁ hk₂ heq
          by_cases h1 : k₁ + 1 < n <;> by_cases h2 : k₂ + 1 < n
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
          · rw [Nat.mod_eq_of_lt h1, show k₂ + 1 = n by omega, Nat.mod_self] at heq; omega
          · rw [show k₁ + 1 = n by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at heq; omega
          · omega
        refine ⟨hV3, ?_, ?_, ?_⟩
        · intro idx
          simp only [getElem_eq_getD V _ _ (0 : R3)]
          intro heq
          obtain ⟨ht0, hpl0⟩ := hparam idx.val idx.isLt (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
          obtain ⟨ht1, hpl1⟩ := hparam idx.val idx.isLt (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
          simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at hpl0 hpl1
          have hp_eq := hInj _ ht0 _ ht1 (hpl0.trans (heq.trans hpl1.symm))
          dsimp [param] at hp_eq
          rw [if_pos (by norm_num : (0 : ℝ) < 1), if_neg (by norm_num : ¬ (1 : ℝ) < 1), add_zero] at hp_eq
          have hnat : idx.val = (idx.val + 1) % n := by exact_mod_cast hp_eq
          exact mod_succ_ne idx.val idx.isLt hnat.symm
        · intro idx X ⟨hX1, hX2⟩
          simp only [getElem_eq_getD V _ _ (0 : R3)] at hX1 hX2 ⊢
          set j := (idx.val + 1) % n
          have hj : j < n := Nat.mod_lt _ (by omega)
          have hj_nxt : (idx.val + 2) % n = (j + 1) % n := by dsimp [j]; rw [Nat.mod_add_mod]
          rw [hj_nxt] at hX2
          rw [segment_eq_image] at hX1 hX2
          rcases hX1 with ⟨α, hα, hX1_eq⟩
          rcases hX2 with ⟨β, hβ, hX2_eq⟩
          obtain ⟨htα, hplα⟩ := hparam idx.val idx.isLt hα
          obtain ⟨htβ, hplβ⟩ := hparam j hj hβ
          have hp_eq : param idx.val α = param j β :=
            hInj _ htα _ htβ (hplα.trans (hX1_eq.trans (hX2_eq.symm.trans hplβ.symm)))
          have hα_not_lt : ¬ (α < 1) := by
            intro hα_lt
            dsimp [param] at hp_eq
            rw [if_pos hα_lt] at hp_eq
            split_ifs at hp_eq with hβ_lt
            · have h_eq := (nat_add_ico_inj idx.val j ⟨hα.1, hα_lt⟩ ⟨hβ.1, hβ_lt⟩ hp_eq).1
              exact mod_succ_ne idx.val idx.isLt h_eq.symm
            · have h_eq := (nat_add_ico_inj idx.val ((j + 1) % n) ⟨hα.1, hα_lt⟩
                ⟨le_rfl, zero_lt_one⟩ (by simpa using hp_eq)).1
              exact mod_add2_ne idx.val idx.isLt h_eq.symm
          have hα1 : α = 1 := by linarith [hα.2]
          subst hα1
          dsimp only at hX1_eq
          simp only [sub_self, zero_smul, one_smul, zero_add] at hX1_eq
          rw [← hX1_eq]
          exact Set.mem_singleton _
        · intro i₁ i₂ hne hn1 hn2
          rw [Set.disjoint_left]
          intro X hX1 hX2
          simp only [getElem_eq_getD V _ _ (0 : R3)] at hX1 hX2
          rw [segment_eq_image] at hX1 hX2
          rcases hX1 with ⟨α, hα, hX1_eq⟩
          rcases hX2 with ⟨β, hβ, hX2_eq⟩
          obtain ⟨htα, hplα⟩ := hparam i₁.val i₁.isLt hα
          obtain ⟨htβ, hplβ⟩ := hparam i₂.val i₂.isLt hβ
          have hp_eq : param i₁.val α = param i₂.val β :=
            hInj _ htα _ htβ (hplα.trans (hX1_eq.trans (hX2_eq.symm.trans hplβ.symm)))
          dsimp [param] at hp_eq
          split_ifs at hp_eq with hα_lt hβ_lt hβ_lt
          · exact hne (nat_add_ico_inj i₁.val i₂.val ⟨hα.1, hα_lt⟩ ⟨hβ.1, hβ_lt⟩ hp_eq).1
          · have h_eq := (nat_add_ico_inj i₁.val ((i₂.val + 1) % n) ⟨hα.1, hα_lt⟩
              ⟨le_rfl, zero_lt_one⟩ (by simpa using hp_eq)).1
            exact hn2 h_eq.symm
          · have h_eq := (nat_add_ico_inj ((i₁.val + 1) % n) i₂.val ⟨le_rfl, zero_lt_one⟩
              ⟨hβ.1, hβ_lt⟩ (by simpa using hp_eq)).1
            exact hn1 h_eq
          · have h_eq : (i₁.val + 1) % n = (i₂.val + 1) % n := by exact_mod_cast hp_eq
            exact hne (mod_succ_inj i₁.val i₂.val i₁.isLt i₂.isLt h_eq)
      · rintro ⟨hV3, hNe, hAdj, hDisj⟩
        refine ⟨hV3, ?_⟩
        intro s hs t ht heq
        obtain ⟨ks, α, hks, hα, rfl, hpls⟩ := plCurve_3d_decomp V (by omega) s hs
        obtain ⟨kt, β, hkt, hβ, rfl, hplt⟩ := plCurve_3d_decomp V (by omega) t ht
        have hXs : plCurve V ((ks : ℝ) + α) ∈
            segment ℝ (V.getD ks 0) (V.getD ((ks + 1) % V.length) 0) := by
          rw [segment_eq_image]; exact ⟨α, ⟨hα.1, hα.2.le⟩, hpls.symm⟩
        have hXt : plCurve V ((ks : ℝ) + α) ∈
            segment ℝ (V.getD kt 0) (V.getD ((kt + 1) % V.length) 0) := by
          rw [heq, segment_eq_image]; exact ⟨β, ⟨hβ.1, hβ.2.le⟩, hplt.symm⟩
        by_cases h_eq_k : ks = kt
        · subst h_eq_k
          have hne_v : V.getD ((ks + 1) % V.length) 0 ≠ V.getD ks 0 := by
            have h := hNe ⟨ks, hks⟩
            simpa only [getElem_eq_getD V _ _ (0 : R3)] using h.symm
          have hαβ : α = β := same_seg_inj hne_v (hpls.symm.trans (heq.trans hplt))
          rw [hαβ]
        · exfalso
          by_cases hadj1 : (ks + 1) % V.length = kt
          · have hsub := hAdj ⟨ks, hks⟩
            simp only [getElem_eq_getD V _ _ (0 : R3)] at hsub
            have hk2 : (ks + 2) % V.length = (kt + 1) % V.length := by
              rw [← hadj1, Nat.mod_add_mod]
            have h_mem : plCurve V ((ks : ℝ) + α) ∈ ({V.getD kt 0} : Set R3) := by
              simpa [hadj1] using hsub ⟨hXs, by simpa [hadj1, hk2] using hXt⟩
            rw [Set.mem_singleton_iff, hpls, ← hadj1] at h_mem
            have hne_v : V.getD ks 0 ≠ V.getD ((ks + 1) % V.length) 0 := by
              simpa only [getElem_eq_getD V _ _ (0 : R3)] using hNe ⟨ks, hks⟩
            have hα1 : α = 1 := seg_right_eq_one hne_v h_mem
            linarith [hα.2]
          · by_cases hadj2 : (kt + 1) % V.length = ks
            · have hsub := hAdj ⟨kt, hkt⟩
              simp only [getElem_eq_getD V _ _ (0 : R3)] at hsub
              have hk2 : (kt + 2) % V.length = (ks + 1) % V.length := by
                rw [← hadj2, Nat.mod_add_mod]
              have h_mem : plCurve V ((ks : ℝ) + α) ∈ ({V.getD ks 0} : Set R3) := by
                simpa [hadj2] using hsub ⟨hXt, by simpa [hadj2, hk2] using hXs⟩
              rw [Set.mem_singleton_iff, heq, hplt, ← hadj2] at h_mem
              have hne_v : V.getD kt 0 ≠ V.getD ((kt + 1) % V.length) 0 := by
                simpa only [getElem_eq_getD V _ _ (0 : R3)] using hNe ⟨kt, hkt⟩
              have hβ1 : β = 1 := seg_right_eq_one hne_v h_mem
              linarith [hβ.2]
            · have h_disj := hDisj ⟨ks, hks⟩ ⟨kt, hkt⟩ h_eq_k hadj1 hadj2
              simp only [getElem_eq_getD V _ _ (0 : R3)] at h_disj
              exact Set.disjoint_left.mp h_disj hXs hXt

  intro polys₁ polys₂ i L₁ A B C L₂ c₁ k₁ c₂ k₂
  intro a b c T2D P₁ P₂ e₁ e₂
  intro hCom hPrev hNext hNoVert hBg₁ hBg₂ hNePair hCover

  rcases hCom with ⟨hReg₁, hReg₂, hm1, hDetABC, ⟨hlen, hOther, hPi₁, hPi₂⟩,
    hInter3D, hDisj3D, hMid0⟩

  let m : ℕ := L₁.length
  have hm_def : m = L₁.length := rfl
  let Φ : (ℝ × ℝ) → R3 := liftBary3D A B C
  let D : ℝ := det2D (b - a) (c - a)
  have hD : D ≠ 0 := hDetABC
  let T3D : Set R3 := convexHull ℝ ({A, B, C} : Set R3)
  let E₁ : Set (ℝ × ℝ) := segment ℝ e₁.1 e₁.2
  let E₂ : Set (ℝ × ℝ) := segment ℝ e₂.1 e₂.2

  have ha_T2D : a ∈ T2D := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
  have hb_T2D : b ∈ T2D := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
  have hc_T2D : c ∈ T2D := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)

  have hb_ne_a : b ≠ a := by
    intro heq
    apply hD
    dsimp [D, det2D]
    rw [heq]
    ring
  have hb_ne_c : b ≠ c := by
    intro heq
    apply hD
    dsimp [D, det2D]
    rw [heq]
    ring

  
  have hb_sum : ∀ p : ℝ × ℝ, bary2DA a b c p + bary2DB a b c p + bary2DC a b c p = 1 := by
    intro p
    unfold bary2DA bary2DB bary2DC
    change det2D (b - p) (c - p) / D + det2D (p - a) (c - a) / D + det2D (b - a) (p - a) / D = 1
    rw [← add_div, ← add_div, div_eq_iff hD]
    dsimp [D, det2D]
    ring

  have hb_comb : ∀ p : ℝ × ℝ,
      bary2DA a b c p • a + bary2DB a b c p • b + bary2DC a b c p • c = p := by
    intro p
    ext <;>
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        bary2DA, bary2DB, bary2DC]
      change _ / D * _ + _ / D * _ + _ / D * _ = _
      field_simp [hD]
      dsimp [D, det2D]
      ring

  have hproj : ∀ p : ℝ × ℝ, projXY (Φ p) = p := by
    intro p
    have hlin : projXY (Φ p) =
        bary2DA a b c p • a + bary2DB a b c p • b + bary2DC a b c p • c := by
      dsimp [Φ, liftBary3D, a, b, c]
      ext <;> simp [projXY]
    rw [hlin, hb_comb]

  have hΦ_inj : Function.Injective Φ := by
    intro p q heq
    simpa [hproj] using congrArg projXY heq

  have hΦa : Φ a = A := by
    have hA : bary2DA a b c a = 1 := by unfold bary2DA; exact div_self hD
    have hB : bary2DB a b c a = 0 := by unfold bary2DB det2D; simp
    have hC : bary2DC a b c a = 0 := by unfold bary2DC det2D; simp
    dsimp [Φ, liftBary3D]
    change bary2DA a b c a • A + bary2DB a b c a • B + bary2DC a b c a • C = A
    rw [hA, hB, hC]
    simp

  have hΦb : Φ b = B := by
    have hA : bary2DA a b c b = 0 := by unfold bary2DA det2D; simp
    have hB : bary2DB a b c b = 1 := by unfold bary2DB; exact div_self hD
    have hC : bary2DC a b c b = 0 := by
      unfold bary2DC
      have hz : det2D (b - a) (b - a) = 0 := by unfold det2D; ring
      rw [hz, zero_div]
    dsimp [Φ, liftBary3D]
    change bary2DA a b c b • A + bary2DB a b c b • B + bary2DC a b c b • C = B
    rw [hA, hB, hC]
    simp

  have hΦc : Φ c = C := by
    have hA : bary2DA a b c c = 0 := by unfold bary2DA det2D; simp
    have hB : bary2DB a b c c = 0 := by
      unfold bary2DB
      have hz : det2D (c - a) (c - a) = 0 := by unfold det2D; ring
      rw [hz, zero_div]
    have hC : bary2DC a b c c = 1 := by unfold bary2DC; exact div_self hD
    dsimp [Φ, liftBary3D]
    change bary2DA a b c c • A + bary2DB a b c c • B + bary2DC a b c c • C = C
    rw [hA, hB, hC]
    simp

  let L_lin : (ℝ × ℝ) →ₗ[ℝ] R3 := {
    toFun := fun v => (det2D v (c - a) / D) • (B - A) + (det2D (b - a) v / D) • (C - A)
    map_add' := fun u v => by
      have h1 : det2D (u + v) (c - a) = det2D u (c - a) + det2D v (c - a) := by
        unfold det2D; simp; ring
      have h2 : det2D (b - a) (u + v) = det2D (b - a) u + det2D (b - a) v := by
        unfold det2D; simp; ring
      rw [h1, h2, add_div, add_div, add_smul, add_smul]
      abel
    map_smul' := fun r v => by
      have h1 : det2D (r • v) (c - a) = r * det2D v (c - a) := by
        unfold det2D; simp; ring
      have h2 : det2D (b - a) (r • v) = r * det2D (b - a) v := by
        unfold det2D; simp; ring
      simp only [h1, h2, RingHom.id_apply, mul_div_assoc, mul_smul, smul_add]
  }
  let Φ_aff : (ℝ × ℝ) →ᵃ[ℝ] R3 :=
    L_lin.toAffineMap + AffineMap.const ℝ (ℝ × ℝ) (A - L_lin a)
  have hΦ_aff : (Φ_aff : (ℝ × ℝ) → R3) = Φ := by
    funext p
    have hα : bary2DA a b c p = 1 - bary2DB a b c p - bary2DC a b c p := by linarith [hb_sum p]
    have hsub : L_lin p + (A - L_lin a) = A + L_lin (p - a) := by
      rw [map_sub]
      abel
    change L_lin p + (A - L_lin a) =
      bary2DA a b c p • A + bary2DB a b c p • B + bary2DC a b c p • C
    rw [hsub, hα]
    change A + ((bary2DB a b c p) • (B - A) + (bary2DC a b c p) • (C - A)) = _
    simp only [sub_smul, one_smul, smul_sub]
    abel

  have lift_segment : ∀ p q : ℝ × ℝ, Φ '' segment ℝ p q = segment ℝ (Φ p) (Φ q) := by
    intro p q
    rw [← hΦ_aff, ← convexHull_pair, ← convexHull_pair, AffineMap.image_convexHull,
        Set.image_insert_eq, Set.image_singleton]

  have lift_triHull : ∀ p0 p1 p2 : ℝ × ℝ,
      Φ '' triHull2D (p0, p1, p2) = convexHull ℝ ({Φ p0, Φ p1, Φ p2} : Set R3) := by
    intro p0 p1 p2
    unfold triHull2D
    dsimp only
    rw [← hΦ_aff, AffineMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq,
        Set.image_singleton]

  have lift_T2D : Φ '' T2D = T3D := by
    dsimp [T2D, T3D]
    rw [lift_triHull, hΦa, hΦb, hΦc]

  have hLift_ac : liftChainLink polys₁ i L₁ A B C L₂ [a, c] = polys₁ := by
    unfold liftChainLink
    change polys₁.set i.val (L₁ ++ ([a, c].map Φ) ++ L₂) = polys₁
    simp only [List.map_cons, List.map_nil, hΦa, hΦc, ← hPi₁, List.set_getElem_self]

  have hLift_abc : liftChainLink polys₁ i L₁ A B C L₂ [a, b, c] = polys₂ := by
    unfold liftChainLink
    change polys₁.set i.val (L₁ ++ ([a, b, c].map Φ) ++ L₂) = polys₂
    simp only [List.map_cons, List.map_nil, hΦa, hΦb, hΦc]
    apply List.ext_getElem (by simp [hlen])
    intro j hj₁ hj₂
    by_cases hji : j = i.val
    · subst hji
      simp [hPi₂]
    · rw [List.getElem_set_ne (Ne.symm hji)]
      exact hOther ⟨j, by simpa using hj₁⟩ (fun heq => hji (congrArg Fin.val heq))

  
  let P_old : List R3 := polys₁[i.val]'i.isLt
  have hlen_old : P_old.length = m + 2 + L₂.length := by
    dsimp [P_old]; rw [hPi₁]; simp [hm_def]; omega
  have hPold_ge3 : 3 ≤ P_old.length := by omega
  have hImgOld_eq_Edge : plPolyImage P_old = plEdgeUnion P_old :=
    pl_simple_and_edge_union_equiv.1 P_old hPold_ge3
  have hSimpOld : SegmentSimple P_old :=
    (pl_simple_and_edge_union_equiv.2 P_old).mp (hReg₁.1.2.1 P_old (List.getElem_mem _))
  have hInter3D_edge : plEdgeUnion P_old ∩ T3D = segment ℝ A C := by
    rw [← hImgOld_eq_Edge]; exact hInter3D

  have hPold_lt : ∀ k : ℕ, (hk : k < m) → P_old.getD k 0 = L₁.getD k 0 := by
    intro k hk
    rw [← getElem_eq_getD P_old k (by omega) 0, ← getElem_eq_getD L₁ k (by omega) 0]
    dsimp [P_old]
    simp only [hPi₁, List.append_assoc, List.getElem_append_left (show k < L₁.length by omega)]
  have hPold_m : P_old.getD m 0 = A := by
    rw [← getElem_eq_getD P_old m (by omega) 0]
    dsimp [P_old]
    have hge : L₁.length ≤ m := by omega
    simp only [hPi₁, List.append_assoc, List.cons_append, List.nil_append,
      List.getElem_append_right hge, show m - L₁.length = 0 by omega, List.getElem_cons_zero]
  have hPold_m1 : P_old.getD (m + 1) 0 = C := by
    rw [← getElem_eq_getD P_old (m + 1) (by omega) 0]
    dsimp [P_old]
    have hge : L₁.length ≤ m + 1 := by omega
    simp only [hPi₁, List.append_assoc, List.cons_append, List.nil_append,
      List.getElem_append_right hge, show m + 1 - L₁.length = 1 by omega,
      List.getElem_cons_succ, List.getElem_cons_zero]
  have hPold_gt : ∀ t : ℕ, t < L₂.length → P_old.getD (m + 2 + t) 0 = L₂.getD t 0 := by
    intro t ht
    rw [← getElem_eq_getD P_old (m + 2 + t) (by omega) 0, ← getElem_eq_getD L₂ t ht 0]
    dsimp [P_old]
    have hge : (L₁ ++ [A, C]).length ≤ m + 2 + t := by simp [hm_def]
    simp only [hPi₁]
    rw [List.getElem_append_right hge]
    congr 1
    simp [hm_def]

  have hEdgeOld_mem : ∀ k₀ : ℕ, k₀ < P_old.length →
      segment ℝ (P_old.getD k₀ 0) (P_old.getD ((k₀ + 1) % P_old.length) 0) ⊆ plEdgeUnion P_old := by
    intro k₀ hk₀ x hx
    unfold plEdgeUnion
    rw [Set.mem_iUnion]
    refine ⟨⟨k₀, hk₀⟩, ?_⟩
    simpa only [getElem_eq_getD P_old _ _ 0] using hx

  have hEdgeOld_m : segment ℝ (P_old.getD m 0) (P_old.getD ((m + 1) % P_old.length) 0) =
      segment ℝ A C := by
    rw [Nat.mod_eq_of_lt (by omega : m + 1 < P_old.length), hPold_m, hPold_m1]

  have old_edge_inter_T2D : ∀ (c₀ k₀ : ℕ),
      c₀ < polys₁.length → k₀ < (polys₁.getD c₀ []).length → (c₀, k₀) ≠ (i.val, m) →
      ∀ {q : ℝ × ℝ}, q ∈ polyEdgeSeg2D polys₁ c₀ k₀ → q ∈ T2D →
      ((c₀, k₀) = (i.val, m - 1) ∧ q = a) ∨
      ((c₀, k₀) = (i.val, m + 1) ∧ q = c) ∨
      ((c₀, k₀) = (c₁, k₁) ∧ q ∈ E₁) ∨
      ((c₀, k₀) = (c₂, k₂) ∧ q ∈ E₂) := by
    intro c₀ k₀ hc₀ hk₀ hne_m q hq_seg hq_T
    by_cases h_prev : (c₀, k₀) = (i.val, m - 1)
    · left
      rcases Prod.mk.inj h_prev with ⟨rfl, rfl⟩
      have hq_mem : q ∈ ({a} : Set (ℝ × ℝ)) := by
        rw [← hPrev]; exact ⟨hq_seg, hq_T⟩
      exact ⟨rfl, Set.mem_singleton_iff.mp hq_mem⟩
    · by_cases h_next : (c₀, k₀) = (i.val, m + 1)
      · right; left
        rcases Prod.mk.inj h_next with ⟨rfl, rfl⟩
        have hq_mem : q ∈ ({c} : Set (ℝ × ℝ)) := by
          rw [← hNext]; exact ⟨hq_seg, hq_T⟩
        exact ⟨rfl, Set.mem_singleton_iff.mp hq_mem⟩
      · right; right
        have hBg : IsNonIncBgEdgeIdx polys₁ i m c₀ k₀ :=
          ⟨hc₀, hk₀, h_prev, hne_m, h_next⟩
        rcases hCover c₀ k₀ hBg ⟨q, hq_seg, hq_T⟩ with heq1 | heq2
        · left
          rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
          exact ⟨rfl, hq_seg⟩
        · right
          rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
          exact ⟨rfl, hq_seg⟩

  have old_open_inter_T2D : ∀ (c₀ k₀ : ℕ) (hc₀ : c₀ < polys₁.length),
      k₀ < (polys₁[c₀]'hc₀).length → (c₀, k₀) ≠ (i.val, m) →
      ∀ {β : ℝ}, β ∈ Set.Ioo (0 : ℝ) 1 →
      projXY (plCurve (polys₁[c₀]'hc₀) ((k₀ : ℝ) + β)) ∈ T2D →
      ((c₀, k₀) = (c₁, k₁) ∧ projXY (plCurve (polys₁[c₀]'hc₀) ((k₀ : ℝ) + β)) ∈ E₁) ∨
      ((c₀, k₀) = (c₂, k₂) ∧ projXY (plCurve (polys₁[c₀]'hc₀) ((k₀ : ℝ) + β)) ∈ E₂) := by
    intro c₀ k₀ hc₀ hk₀ hne_m β hβ hq_T
    have hβ_ico : β ∈ Set.Ico (0 : ℝ) 1 := ⟨hβ.1.le, hβ.2⟩
    obtain ⟨hs_ico, hpl⟩ := plCurve_at_edge (polys₁[c₀]'hc₀) k₀ hk₀ hβ_ico
    set q := projXY (plCurve (polys₁[c₀]'hc₀) ((k₀ : ℝ) + β))
    have hget_c₀ : polys₁.getD c₀ [] = polys₁[c₀]'hc₀ := (getElem_eq_getD polys₁ c₀ hc₀ []).symm
    have hq_seg : q ∈ polyEdgeSeg2D polys₁ c₀ k₀ := by
      unfold polyEdgeSeg2D
      rw [hget_c₀, mem_segment_iff_icc]
      exact ⟨β, ⟨hβ.1.le, hβ.2.le⟩, hpl.symm⟩
    have hq_ne_a : q ≠ a := by
      intro hqa
      have hm_lt : m < (polys₁[i.val]'i.isLt).length := by change m < P_old.length; omega
      have hA_eq : (polys₁[i.val]'i.isLt)[m]'hm_lt = A := by
        rw [getElem_eq_getD _ m hm_lt 0]; exact hPold_m
      have hxy : projXY ((polys₁[i.val]'i.isLt)[m]'hm_lt) =
          projXY (plCurve (polys₁[c₀]'hc₀) ((k₀ : ℝ) + β)) := by
        rw [hA_eq]; exact hqa.symm
      obtain ⟨_, hs_eq⟩ := hReg₁.2.2.1 i ⟨m, hm_lt⟩ ⟨c₀, hc₀⟩ ((k₀ : ℝ) + β) hs_ico hxy
      have hβ0 : β = 0 :=
        (nat_add_ico_inj k₀ m hβ_ico ⟨le_rfl, zero_lt_one⟩ (by simpa using hs_eq)).2
      linarith [hβ.1]
    have hq_ne_c : q ≠ c := by
      intro hqc
      have hm1_lt : m + 1 < (polys₁[i.val]'i.isLt).length := by change m + 1 < P_old.length; omega
      have hC_eq : (polys₁[i.val]'i.isLt)[m + 1]'hm1_lt = C := by
        rw [getElem_eq_getD _ (m + 1) hm1_lt 0]; exact hPold_m1
      have hxy : projXY ((polys₁[i.val]'i.isLt)[m + 1]'hm1_lt) =
          projXY (plCurve (polys₁[c₀]'hc₀) ((k₀ : ℝ) + β)) := by
        rw [hC_eq]; exact hqc.symm
      obtain ⟨_, hs_eq⟩ := hReg₁.2.2.1 i ⟨m + 1, hm1_lt⟩ ⟨c₀, hc₀⟩ ((k₀ : ℝ) + β) hs_ico hxy
      have hβ0 : β = 0 :=
        (nat_add_ico_inj k₀ (m + 1) hβ_ico ⟨le_rfl, zero_lt_one⟩ (by simpa using hs_eq)).2
      linarith [hβ.1]
    have hk₀_getD : k₀ < (polys₁.getD c₀ []).length := by rwa [hget_c₀]
    rcases old_edge_inter_T2D c₀ k₀ hc₀ hk₀_getD hne_m hq_seg hq_T with
      ⟨_, h1⟩ | ⟨_, h2⟩ | h3 | h4
    · exact False.elim (hq_ne_a h1)
    · exact False.elim (hq_ne_c h2)
    · exact Or.inl h3
    · exact Or.inr h4

  
  have chain_indexing : ∀ (ch mid : List (ℝ × ℝ)) (P_new : List R3) (d s : ℕ) (oldK : ℕ → ℕ),
      ch = [a] ++ mid ++ [c] →
      d = mid.length →
      s = d + 1 →
      P_new = L₁ ++ ch.map Φ ++ L₂ →
      (∀ k : ℕ, oldK k = if k < m then k else k - d) →
      ch.length = s + 1 ∧
      P_new.length = m + s + 1 + L₂.length ∧
      P_new.length = P_old.length + d ∧
      ch.getD 0 (0, 0) = a ∧
      ch.getD s (0, 0) = c ∧
      (∀ r : ℕ, 1 ≤ r → r < s → ch.getD r (0, 0) ∈ mid) ∧
      (∀ k : ℕ, k < m → P_new.getD k 0 = L₁.getD k 0) ∧
      (∀ r : ℕ, r ≤ s → P_new.getD (m + r) 0 = Φ (ch.getD r (0, 0))) ∧
      (∀ t : ℕ, t < L₂.length → P_new.getD (m + s + 1 + t) 0 = L₂.getD t 0) ∧
      (∀ k : ℕ, k < P_new.length → (k < m ∨ m + s ≤ k) →
        oldK k < P_old.length ∧ oldK k ≠ m ∧
        P_new.getD k 0 = P_old.getD (oldK k) 0 ∧
        P_new.getD ((k + 1) % P_new.length) 0 = P_old.getD ((oldK k + 1) % P_old.length) 0) ∧
      (∀ k₁ k₂ : ℕ, (k₁ < m ∨ m + s ≤ k₁) → (k₂ < m ∨ m + s ≤ k₂) →
        oldK k₁ = oldK k₂ → k₁ = k₂) ∧
      (∀ k j : ℕ, k < P_new.length → j < P_new.length →
        (k < m ∨ m + s ≤ k) → (j < m ∨ m + s ≤ j) →
        ((k + 1) % P_new.length = j ↔ (oldK k + 1) % P_old.length = oldK j)) := by
    intro ch mid P_new d s oldK hCh hd_def hs_def hPnew_def holdK_def
    have hlen_ch : ch.length = s + 1 := by rw [hCh]; simp [hs_def, hd_def]
    have hlen_new : P_new.length = m + s + 1 + L₂.length := by
      rw [hPnew_def]; simp [hlen_ch, hm_def]; omega
    have hlen_new_old : P_new.length = P_old.length + d := by omega
    have hch_0 : ch.getD 0 (0, 0) = a := by rw [hCh]; simp
    have hch_s : ch.getD s (0, 0) = c := by
      rw [← getElem_eq_getD ch s (by omega) (0, 0)]
      have hge : ([a] ++ mid).length ≤ s := by simp [hs_def, hd_def]
      simp only [hCh]
      rw [List.getElem_append_right hge]
      simp [show s - ([a] ++ mid).length = 0 by simp [hs_def, hd_def]]
    have hch_mid : ∀ r : ℕ, 1 ≤ r → r < s → ch.getD r (0, 0) ∈ mid := by
      intro r hr1 hrs
      rw [← getElem_eq_getD ch r (by omega) (0, 0)]
      have hlt1 : r < ([a] ++ mid).length := by simp [hs_def, hd_def] at hrs ⊢; omega
      have h1 : ch[r]'(by omega) = ([a] ++ mid)[r]'hlt1 := by
        simp only [hCh, List.getElem_append_left hlt1]
      rw [h1]
      have hge : ([a] : List (ℝ × ℝ)).length ≤ r := by simp [hr1]
      rw [List.getElem_append_right hge]
      exact List.getElem_mem _
    have hPnew_lt : ∀ k : ℕ, k < m → P_new.getD k 0 = L₁.getD k 0 := by
      intro k hk
      rw [← getElem_eq_getD P_new k (by omega) 0, ← getElem_eq_getD L₁ k (by omega) 0]
      simp only [hPnew_def, List.append_assoc, List.getElem_append_left (show k < L₁.length by omega)]
    have hPnew_ch : ∀ r : ℕ, r ≤ s → P_new.getD (m + r) 0 = Φ (ch.getD r (0, 0)) := by
      intro r hr
      rw [← getElem_eq_getD P_new (m + r) (by omega) 0, ← getElem_eq_getD ch r (by omega) (0, 0)]
      have hlt1 : m + r < (L₁ ++ ch.map Φ).length := by simp [hm_def, hlen_ch]; omega
      have hge : L₁.length ≤ m + r := by omega
      simp only [hPnew_def]
      rw [List.getElem_append_left hlt1, List.getElem_append_right hge]
      simp [show m + r - L₁.length = r by omega]
    have hPnew_gt : ∀ t : ℕ, t < L₂.length → P_new.getD (m + s + 1 + t) 0 = L₂.getD t 0 := by
      intro t ht
      rw [← getElem_eq_getD P_new (m + s + 1 + t) (by omega) 0, ← getElem_eq_getD L₂ t ht 0]
      have hge : (L₁ ++ ch.map Φ).length ≤ m + s + 1 + t := by simp [hm_def, hlen_ch]; omega
      simp only [hPnew_def]
      rw [List.getElem_append_right hge]
      congr 1
      simp [hm_def, hlen_ch]; omega
    have holdK_inj : ∀ k₁ k₂ : ℕ, (k₁ < m ∨ m + s ≤ k₁) → (k₂ < m ∨ m + s ≤ k₂) →
        oldK k₁ = oldK k₂ → k₁ = k₂ := by
      intro k₁ k₂ h1 h2 heq
      rw [holdK_def k₁, holdK_def k₂] at heq
      split_ifs at heq <;> omega
    have holdK_adj : ∀ k j : ℕ, k < P_new.length → j < P_new.length →
        (k < m ∨ m + s ≤ k) → (j < m ∨ m + s ≤ j) →
        ((k + 1) % P_new.length = j ↔ (oldK k + 1) % P_old.length = oldK j) := by
      intro k j hk hj hko hjo
      rcases hko with hlt | hge
      · have ho : oldK k = k := by rw [holdK_def]; exact if_pos hlt
        by_cases hk1 : k + 1 < m
        · rw [Nat.mod_eq_of_lt (by omega : k + 1 < P_new.length), ho,
              Nat.mod_eq_of_lt (by omega : k + 1 < P_old.length), holdK_def j]
          split_ifs <;> omega
        · have hk_eq : k + 1 = m := by omega
          rw [hk_eq, Nat.mod_eq_of_lt (by omega : m < P_new.length),
              show oldK k + 1 = m by omega, Nat.mod_eq_of_lt (by omega : m < P_old.length), holdK_def j]
          split_ifs <;> omega
      · have ho : oldK k = k - d := by rw [holdK_def]; exact if_neg (by omega)
        by_cases hk1 : k + 1 < P_new.length
        · rw [Nat.mod_eq_of_lt hk1, ho, Nat.mod_eq_of_lt (by omega : k - d + 1 < P_old.length), holdK_def j]
          split_ifs <;> omega
        · have hk_end : k + 1 = P_new.length := by omega
          have ho_end : oldK k + 1 = P_old.length := by omega
          rw [hk_end, ho_end, Nat.mod_self, Nat.mod_self, holdK_def j]
          split_ifs <;> omega
    have holdK_props : ∀ k : ℕ, k < P_new.length → (k < m ∨ m + s ≤ k) →
        oldK k < P_old.length ∧ oldK k ≠ m ∧
        P_new.getD k 0 = P_old.getD (oldK k) 0 ∧
        P_new.getD ((k + 1) % P_new.length) 0 = P_old.getD ((oldK k + 1) % P_old.length) 0 := by
      intro k hk h_or
      have h_lt : oldK k < P_old.length := by rw [holdK_def]; split_ifs <;> omega
      have h_ne : oldK k ≠ m := by rw [holdK_def]; split_ifs <;> omega
      refine ⟨h_lt, h_ne, ?_, ?_⟩
      · rcases h_or with hlt | hge
        · have ho : oldK k = k := by rw [holdK_def]; exact if_pos hlt
          rw [ho, hPnew_lt k hlt, hPold_lt k hlt]
        · have ho : oldK k = k - d := by rw [holdK_def]; exact if_neg (by omega)
          by_cases heq_ms : k = m + s
          · have ho_m1 : oldK k = m + 1 := by omega
            rw [ho_m1, heq_ms, hPnew_ch s (le_refl s), hch_s, hΦc, hPold_m1]
          · let t := k - (m + s + 1)
            have ht : t < L₂.length := by dsimp [t]; omega
            have hk_eq : k = m + s + 1 + t := by dsimp [t]; omega
            have ho_eq : oldK k = m + 2 + t := by dsimp [t]; omega
            rw [ho_eq, hk_eq, hPnew_gt t ht, hPold_gt t ht]
      · rcases h_or with hlt | hge
        · have ho : oldK k = k := by rw [holdK_def]; exact if_pos hlt
          by_cases hk1 : k + 1 < m
          · rw [Nat.mod_eq_of_lt (by omega : k + 1 < P_new.length), ho,
                Nat.mod_eq_of_lt (by omega : k + 1 < P_old.length),
                hPnew_lt (k + 1) hk1, hPold_lt (k + 1) hk1]
          · have hk_eq : k + 1 = m := by omega
            rw [hk_eq, Nat.mod_eq_of_lt (by omega : m < P_new.length),
                ho, hk_eq, Nat.mod_eq_of_lt (by omega : m < P_old.length)]
            have h0 : P_new.getD m 0 = A := by
              have h0' := hPnew_ch 0 (Nat.zero_le s)
              rw [Nat.add_zero, hch_0, hΦa] at h0'
              exact h0'
            rw [h0, hPold_m]
        · have ho : oldK k = k - d := by rw [holdK_def]; exact if_neg (by omega)
          by_cases hk1 : k + 1 < P_new.length
          · let t := k + 1 - (m + s + 1)
            have ht : t < L₂.length := by dsimp [t]; omega
            have hm_new : (k + 1) % P_new.length = m + s + 1 + t := by
              rw [Nat.mod_eq_of_lt hk1]; dsimp [t]; omega
            have hm_old : (oldK k + 1) % P_old.length = m + 2 + t := by
              rw [ho, Nat.mod_eq_of_lt (by omega : k - d + 1 < P_old.length)]; dsimp [t]; omega
            rw [hm_new, hm_old, hPnew_gt t ht, hPold_gt t ht]
          · have hk_end : k + 1 = P_new.length := by omega
            have ho_end : oldK k + 1 = P_old.length := by omega
            rw [hk_end, ho_end, Nat.mod_self, Nat.mod_self,
                hPnew_lt 0 (by omega), hPold_lt 0 (by omega)]
    exact ⟨hlen_ch, hlen_new, hlen_new_old, hch_0, hch_s, hch_mid,
      hPnew_lt, hPnew_ch, hPnew_gt, holdK_props, holdK_inj, holdK_adj⟩

  have lift_valid_chain_regular : ∀ (ch : List (ℝ × ℝ)),
      Valid2DChain a b c e₁ e₂ ch →
      IsRegularPolygonalLink (liftChainLink polys₁ i L₁ A B C L₂ ch) := by
    intro ch ⟨hSimpCh, ⟨mid, hCh, hMid⟩, hChSegs⟩
    let d : ℕ := mid.length
    have hd_def : d = mid.length := rfl
    let s : ℕ := d + 1
    have hs_def : s = d + 1 := rfl
    let U := liftChainLink polys₁ i L₁ A B C L₂ ch
    let P_new := L₁ ++ ch.map Φ ++ L₂
    let oldK : ℕ → ℕ := fun k => if k < m then k else k - d
    obtain ⟨hlen_ch, hlen_new, hlen_new_old, hch_0, hch_s, hch_mid,
      hPnew_lt, hPnew_ch, hPnew_gt, holdK_props, holdK_inj, holdK_adj⟩ :=
      chain_indexing ch mid P_new d s oldK hCh hd_def hs_def rfl (fun _ => rfl)

    have getElem_R3 : ∀ (L : List R3) (k : ℕ) (hk : k < L.length), L[k]'hk = L.getD k 0 :=
      fun L k hk => getElem_eq_getD L k hk 0
    have hU_len : U.length = polys₁.length := List.length_set
    have hU_i : U[i.val]'(by rw [hU_len]; exact i.isLt) = P_new := by
      dsimp [U, liftChainLink, P_new, Φ]; exact List.getElem_set_self _
    have hU_fin_i : ∀ (c : Fin U.length), c.val = i.val → U[c.val]'c.isLt = P_new := by
      rintro ⟨c, hc⟩ hci
      dsimp only at hci
      subst hci
      exact hU_i
    have hP_fin_i : ∀ (c₀ : ℕ) (hc₀ : c₀ < polys₁.length), c₀ = i.val →
        polys₁[c₀]'hc₀ = P_old := by
      rintro _ hc₀ rfl; rfl
    have hU_ne : ∀ (c₀ : ℕ) (hc₀ : c₀ < polys₁.length), c₀ ≠ i.val →
        U[c₀]'(by rw [hU_len]; exact hc₀) = polys₁[c₀]'hc₀ := by
      intro c₀ hc₀ hne
      dsimp [U, liftChainLink]
      exact List.getElem_set_ne (Ne.symm hne) _

    have hMid_props : ∀ v ∈ mid, v ∈ T2D ∧ v ≠ a ∧ v ≠ c ∧ v ∉ E₁ ∧ v ∉ E₂ := by
      intro v hv
      obtain ⟨hvb | hv_int, hv_e1, hv_e2⟩ := hMid v hv
      · subst hvb
        exact ⟨hb_T2D, hb_ne_a, hb_ne_c, hv_e1, hv_e2⟩
      · have hv_T : v ∈ T2D := hv_int.1
        have hv_not_ed : v ∉ triEdges2D (a, b, c) := hv_int.2
        have hva : v ≠ a := by
          rintro rfl
          exact hv_not_ed (Or.inl (Or.inl (left_mem_segment ℝ a b)))
        have hvc : v ≠ c := by
          rintro rfl
          exact hv_not_ed (Or.inl (Or.inr (right_mem_segment ℝ b c)))
        exact ⟨hv_T, hva, hvc, hv_e1, hv_e2⟩

    have hch_in_T2D : ∀ r : ℕ, r ≤ s → ch.getD r (0, 0) ∈ T2D := by
      intro r hr
      by_cases hr0 : r = 0
      · subst hr0; rw [hch_0]; exact ha_T2D
      · by_cases hrs : r = s
        · subst hrs; rw [hch_s]; exact hc_T2D
        · exact (hMid_props _ (hch_mid r (by omega) (by omega))).1

    have hnew_seg_in_T2D : ∀ r : ℕ, r < s →
        segment ℝ (ch.getD r (0, 0)) (ch.getD (r + 1) (0, 0)) ⊆ T2D := by
      intro r hr
      exact (convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))).segment_subset
        (hch_in_T2D r (by omega)) (hch_in_T2D (r + 1) (by omega))

    have hnew_seg_in_T3D : ∀ r : ℕ, r < s →
        segment ℝ (Φ (ch.getD r (0, 0))) (Φ (ch.getD (r + 1) (0, 0))) ⊆ T3D := by
      intro r hr
      rw [← lift_segment, ← lift_T2D]
      exact Set.image_mono (hnew_seg_in_T2D r hr)

    have hCh_ne : ∀ r : ℕ, r < s → ch.getD r (0, 0) ≠ ch.getD (r + 1) (0, 0) := by
      intro r hr
      rw [← getElem_eq_getD ch r (by omega) (0, 0), ← getElem_eq_getD ch (r + 1) (by omega) (0, 0)]
      exact hSimpCh.2.1 r (by omega)

    have hCh_adj : ∀ r : ℕ, r + 1 < s →
        segment ℝ (ch.getD r (0, 0)) (ch.getD (r + 1) (0, 0)) ∩
          segment ℝ (ch.getD (r + 1) (0, 0)) (ch.getD (r + 2) (0, 0)) =
          {ch.getD (r + 1) (0, 0)} := by
      intro r hr
      have h := (hSimpCh.2.2 r (r + 1) (by omega) (by omega)).1 rfl
      simpa only [getElem_eq_getD ch _ _ ((0 : ℝ), (0 : ℝ))] using h

    have hCh_disj : ∀ r₁ r₂ : ℕ, r₁ < s → r₂ < s → r₁ + 1 < r₂ →
        Disjoint
          (segment ℝ (ch.getD r₁ (0, 0)) (ch.getD (r₁ + 1) (0, 0)))
          (segment ℝ (ch.getD r₂ (0, 0)) (ch.getD (r₂ + 1) (0, 0))) := by
      intro r₁ r₂ hr₁ hr₂ hlt
      have h := (hSimpCh.2.2 r₁ r₂ (by omega) (by omega)).2 hlt
      simpa only [getElem_eq_getD ch _ _ ((0 : ℝ), (0 : ℝ))] using h

    have hOld_ne : ∀ k₀ : ℕ, k₀ < P_old.length →
        P_old.getD k₀ 0 ≠ P_old.getD ((k₀ + 1) % P_old.length) 0 := by
      intro k₀ hk₀
      have h := hSimpOld.2.1 ⟨k₀, hk₀⟩
      simpa only [getElem_eq_getD P_old _ _ (0 : R3)] using h

    have hOld_adj : ∀ k₀ : ℕ, k₀ < P_old.length →
        segment ℝ (P_old.getD k₀ 0) (P_old.getD ((k₀ + 1) % P_old.length) 0) ∩
          segment ℝ (P_old.getD ((k₀ + 1) % P_old.length) 0)
            (P_old.getD ((k₀ + 2) % P_old.length) 0) ⊆
          {P_old.getD ((k₀ + 1) % P_old.length) 0} := by
      intro k₀ hk₀
      have h := hSimpOld.2.2.1 ⟨k₀, hk₀⟩
      simpa only [getElem_eq_getD P_old _ _ (0 : R3)] using h

    have hOld_disj : ∀ k₁ k₂ : ℕ, k₁ < P_old.length → k₂ < P_old.length →
        k₁ ≠ k₂ → (k₁ + 1) % P_old.length ≠ k₂ → (k₂ + 1) % P_old.length ≠ k₁ →
        Disjoint
          (segment ℝ (P_old.getD k₁ 0) (P_old.getD ((k₁ + 1) % P_old.length) 0))
          (segment ℝ (P_old.getD k₂ 0) (P_old.getD ((k₂ + 1) % P_old.length) 0)) := by
      intro k₁ k₂ hk₁ hk₂ hne hn1 hn2
      have h := hSimpOld.2.2.2 ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hne hn1 hn2
      simpa only [getElem_eq_getD P_old _ _ (0 : R3)] using h

    
    have hOld_vs_New : ∀ (k r : ℕ), k < P_new.length → (k < m ∨ m + s ≤ k) → r < s →
        (k + 1) % P_new.length ≠ m + r →
        m + r + 1 ≠ k →
        Disjoint
          (segment ℝ (P_old.getD (oldK k) 0) (P_old.getD ((oldK k + 1) % P_old.length) 0))
          (segment ℝ (Φ (ch.getD r (0, 0))) (Φ (ch.getD (r + 1) (0, 0)))) := by
      intro k r hk h_or hr hne1 hne2
      obtain ⟨hk₀_lt, hk₀_ne_m, _, _⟩ := holdK_props k hk h_or
      rw [Set.disjoint_left]
      intro X hX_old hX_new
      have hX_AC : X ∈ segment ℝ A C := by
        rw [← hInter3D_edge]
        exact ⟨hEdgeOld_mem (oldK k) hk₀_lt hX_old, hnew_seg_in_T3D r hr hX_new⟩
      rw [← lift_segment] at hX_new
      rcases hX_new with ⟨x2d, hx2d_sr, rfl⟩
      by_cases hk₀_m1 : oldK k = m - 1
      · have hk_eq : k = m - 1 := by dsimp [oldK] at hk₀_m1; split_ifs at hk₀_m1 <;> omega
        have hm_mod_new : (k + 1) % P_new.length = m := by
          rw [show k + 1 = m by omega]; exact Nat.mod_eq_of_lt (by omega)
        have hr_pos : 1 ≤ r := by omega
        have hm1_mod : (m - 1 + 1) % P_old.length = m := by
          rw [show m - 1 + 1 = m by omega]; exact Nat.mod_eq_of_lt (by omega)
        have hm2_eq : m - 1 + 2 = m + 1 := by omega
        have hX_A : Φ x2d ∈ ({P_old.getD m 0} : Set R3) := by
          have h_in : Φ x2d ∈
              segment ℝ (P_old.getD (m - 1) 0) (P_old.getD ((m - 1 + 1) % P_old.length) 0) ∩
              segment ℝ (P_old.getD ((m - 1 + 1) % P_old.length) 0)
                (P_old.getD ((m - 1 + 2) % P_old.length) 0) := by
            refine ⟨by rwa [← hk₀_m1], ?_⟩
            rw [hm1_mod, hm2_eq, hEdgeOld_m]
            exact hX_AC
          simpa [hm1_mod] using hOld_adj (m - 1) (by omega) h_in
        rw [Set.mem_singleton_iff, hPold_m, ← hΦa] at hX_A
        have hx2d_eq : x2d = ch.getD 0 (0, 0) := by rw [hch_0]; exact hΦ_inj hX_A
        rw [hx2d_eq] at hx2d_sr
        have ha_s0 : ch.getD 0 (0, 0) ∈ segment ℝ (ch.getD 0 (0, 0)) (ch.getD 1 (0, 0)) :=
          left_mem_segment ℝ _ _
        by_cases hr1 : r = 1
        · subst hr1
          have h_mem : ch.getD 0 (0, 0) ∈ ({ch.getD 1 (0, 0)} : Set (ℝ × ℝ)) := by
            rw [← hCh_adj 0 (by omega)]; exact ⟨ha_s0, hx2d_sr⟩
          exact hCh_ne 0 (by omega) (Set.mem_singleton_iff.mp h_mem)
        · exact Set.disjoint_left.mp (hCh_disj 0 r (by omega) hr (by omega)) ha_s0 hx2d_sr
      · by_cases hk₀_mp1 : oldK k = m + 1
        · have hk_eq : k = m + s := by dsimp [oldK] at hk₀_mp1; split_ifs at hk₀_mp1 <;> omega
          have hr_lt : r + 1 < s := by omega
          have hm1_mod : (m + 1) % P_old.length = m + 1 := Nat.mod_eq_of_lt (by omega)
          have hX_C : Φ x2d ∈ ({P_old.getD (m + 1) 0} : Set R3) := by
            have h_in : Φ x2d ∈
                segment ℝ (P_old.getD m 0) (P_old.getD ((m + 1) % P_old.length) 0) ∩
                segment ℝ (P_old.getD ((m + 1) % P_old.length) 0)
                  (P_old.getD ((m + 2) % P_old.length) 0) := by
              refine ⟨by rwa [hEdgeOld_m], ?_⟩
              rw [hm1_mod]
              simpa [hk₀_mp1] using hX_old
            simpa [hm1_mod] using hOld_adj m (by omega) h_in
          rw [Set.mem_singleton_iff, hPold_m1, ← hΦc] at hX_C
          have hx2d_eq : x2d = ch.getD s (0, 0) := by rw [hch_s]; exact hΦ_inj hX_C
          rw [hx2d_eq] at hx2d_sr
          have hc_slast : ch.getD s (0, 0) ∈
              segment ℝ (ch.getD (s - 1) (0, 0)) (ch.getD (s - 1 + 1) (0, 0)) := by
            rw [show s - 1 + 1 = s by omega]
            exact right_mem_segment ℝ _ _
          by_cases hr_adj : r + 1 = s - 1
          · have h_mem : ch.getD s (0, 0) ∈ ({ch.getD (r + 1) (0, 0)} : Set (ℝ × ℝ)) := by
              rw [← hCh_adj r hr_lt]
              refine ⟨hx2d_sr, ?_⟩
              simpa [← hr_adj, show r + 1 + 1 = r + 2 by omega] using hc_slast
            have heq_cs : ch.getD (s - 1) (0, 0) = ch.getD (s - 1 + 1) (0, 0) := by
              rw [show s - 1 + 1 = s by omega, ← hr_adj]
              exact (Set.mem_singleton_iff.mp h_mem).symm
            exact hCh_ne (s - 1) (by omega) heq_cs
          · exact Set.disjoint_left.mp (hCh_disj r (s - 1) hr (by omega) (by omega)) hx2d_sr hc_slast
        · have hn1 : (oldK k + 1) % P_old.length ≠ m := by
            by_cases hlt_len : oldK k + 1 < P_old.length
            · rw [Nat.mod_eq_of_lt hlt_len]; omega
            · rw [show oldK k + 1 = P_old.length by omega, Nat.mod_self]; omega
          have hn2 : (m + 1) % P_old.length ≠ oldK k := by
            rw [Nat.mod_eq_of_lt (by omega : m + 1 < P_old.length)]; omega
          have h_disj := hOld_disj (oldK k) m hk₀_lt (by omega) hk₀_ne_m hn1 hn2
          rw [hEdgeOld_m] at h_disj
          exact Set.disjoint_left.mp h_disj hX_old hX_AC

    have hSimpNew : SegmentSimple P_new := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro idx
        simp only [getElem_eq_getD P_new _ _ (0 : R3)]
        by_cases hnew : m ≤ idx.val ∧ idx.val < m + s
        · let r := idx.val - m
          have hr : r < s := by dsimp [r]; omega
          have hidx : idx.val = m + r := by dsimp [r]; omega
          have hmod1 : (idx.val + 1) % P_new.length = m + (r + 1) := by
            rw [Nat.mod_eq_of_lt (by omega : idx.val + 1 < P_new.length)]; omega
          rw [hmod1, hidx, hPnew_ch r (by omega), hPnew_ch (r + 1) (by omega)]
          exact fun heq => hCh_ne r hr (hΦ_inj heq)
        · have h_or : idx.val < m ∨ m + s ≤ idx.val := by omega
          obtain ⟨hk₀_lt, _, hst, hend⟩ := holdK_props idx.val idx.isLt h_or
          rw [hst, hend]
          exact hOld_ne (oldK idx.val) hk₀_lt
      · intro idx
        simp only [getElem_eq_getD P_new _ _ (0 : R3)]
        set k := idx.val
        have hk : k < P_new.length := idx.isLt
        set j := (k + 1) % P_new.length
        have hj : j < P_new.length := Nat.mod_lt _ (by omega)
        have hj_next : (k + 2) % P_new.length = (j + 1) % P_new.length := by
          dsimp only [j]; rw [Nat.mod_add_mod]
        rw [hj_next]
        by_cases hk_new : m ≤ k ∧ k < m + s
        · let r := k - m
          have hr : r < s := by dsimp [r]; omega
          have hk_eq : k = m + r := by dsimp [r]; omega
          have hj_eq : j = m + (r + 1) := by
            dsimp [j]; rw [Nat.mod_eq_of_lt (by omega : k + 1 < P_new.length)]; omega
          have hseg1 : segment ℝ (P_new.getD k 0) (P_new.getD j 0) =
              segment ℝ (Φ (ch.getD r (0, 0))) (Φ (ch.getD (r + 1) (0, 0))) := by
            rw [hk_eq, hj_eq, hPnew_ch r (by omega), hPnew_ch (r + 1) (by omega)]
          by_cases hr1 : r + 1 < s
          · have hj1_eq : (j + 1) % P_new.length = m + (r + 2) := by
              rw [Nat.mod_eq_of_lt (by omega : j + 1 < P_new.length)]; omega
            have hseg2 : segment ℝ (P_new.getD j 0) (P_new.getD ((j + 1) % P_new.length) 0) =
                segment ℝ (Φ (ch.getD (r + 1) (0, 0))) (Φ (ch.getD (r + 2) (0, 0))) := by
              rw [hj1_eq, hj_eq, hPnew_ch (r + 1) (by omega), hPnew_ch (r + 2) (by omega)]
            rw [hseg1, hseg2, ← lift_segment, ← lift_segment, ← Set.image_inter hΦ_inj,
                hCh_adj r hr1, Set.image_singleton, hj_eq, hPnew_ch (r + 1) (by omega)]
          · have hj_ms : j = m + s := by omega
            have hj_or : j < m ∨ m + s ≤ j := Or.inr (by omega)
            obtain ⟨_, _, hj_st, hj_en⟩ := holdK_props j hj hj_or
            have ho_j : oldK j = m + 1 := by dsimp [oldK]; split_ifs <;> omega
            intro X ⟨hX1, hX2⟩
            rw [hseg1] at hX1
            rw [hj_st, hj_en, ho_j] at hX2
            have hX_AC : X ∈ segment ℝ A C := by
              rw [← hInter3D_edge]
              exact ⟨hEdgeOld_mem (m + 1) (by omega) hX2, hnew_seg_in_T3D r hr hX1⟩
            have hm1_mod : (m + 1) % P_old.length = m + 1 := Nat.mod_eq_of_lt (by omega)
            have hX_C : X ∈ ({P_old.getD (m + 1) 0} : Set R3) := by
              have h_in : X ∈
                  segment ℝ (P_old.getD m 0) (P_old.getD ((m + 1) % P_old.length) 0) ∩
                  segment ℝ (P_old.getD ((m + 1) % P_old.length) 0)
                    (P_old.getD ((m + 2) % P_old.length) 0) := by
                refine ⟨by rwa [hEdgeOld_m], ?_⟩
                rw [hm1_mod]
                exact hX2
              simpa [hm1_mod] using hOld_adj m (by omega) h_in
            rw [hj_ms, hPnew_ch s (le_refl s), hch_s, hΦc, ← hPold_m1]
            exact hX_C
        · have hk_or : k < m ∨ m + s ≤ k := by omega
          obtain ⟨hk₀_lt, _, hk_st, hk_en⟩ := holdK_props k hk hk_or
          by_cases hj_new : m ≤ j ∧ j < m + s
          · have hk_m1 : k = m - 1 := by
              rcases hk_or with hlt | hge
              · have : j = k + 1 := by dsimp [j]; exact Nat.mod_eq_of_lt (by omega)
                omega
              · by_cases hk1 : k + 1 < P_new.length
                · have : j = k + 1 := by dsimp [j]; exact Nat.mod_eq_of_lt hk1
                  omega
                · have : j = 0 := by dsimp [j]; rw [show k + 1 = P_new.length by omega, Nat.mod_self]
                  omega
            have hj_m : j = m := by
              dsimp [j]; rw [show k + 1 = m by omega]; exact Nat.mod_eq_of_lt (by omega)
            have ho_k : oldK k = m - 1 := by dsimp [oldK]; rw [if_pos (by omega)]; exact hk_m1
            have hj1 : (j + 1) % P_new.length = m + 1 := by
              rw [hj_m, Nat.mod_eq_of_lt (by omega : m + 1 < P_new.length)]
            have hPnew_m : P_new.getD m 0 = Φ (ch.getD 0 (0, 0)) := by
              have h0' := hPnew_ch 0 (Nat.zero_le s)
              rwa [Nat.add_zero] at h0'
            intro X ⟨hX1, hX2⟩
            change X ∈ segment ℝ (P_new.getD k 0) (P_new.getD ((k + 1) % P_new.length) 0) at hX1
            rw [hk_st, hk_en, ho_k] at hX1
            rw [hj1, hj_m, hPnew_m, hPnew_ch 1 (by omega)] at hX2
            have hX_AC : X ∈ segment ℝ A C := by
              rw [← hInter3D_edge]
              exact ⟨hEdgeOld_mem (m - 1) (by omega) hX1, hnew_seg_in_T3D 0 (by omega) hX2⟩
            have hm_mod : (m - 1 + 1) % P_old.length = m := by
              rw [show m - 1 + 1 = m by omega]; exact Nat.mod_eq_of_lt (by omega)
            have hm2_eq : m - 1 + 2 = m + 1 := by omega
            have hX_A : X ∈ ({P_old.getD m 0} : Set R3) := by
              have h_in : X ∈
                  segment ℝ (P_old.getD (m - 1) 0) (P_old.getD ((m - 1 + 1) % P_old.length) 0) ∩
                  segment ℝ (P_old.getD ((m - 1 + 1) % P_old.length) 0)
                    (P_old.getD ((m - 1 + 2) % P_old.length) 0) := by
                refine ⟨hX1, ?_⟩
                rw [hm_mod, hm2_eq, hEdgeOld_m]
                exact hX_AC
              simpa [hm_mod] using hOld_adj (m - 1) (by omega) h_in
            rw [hj_m, hPnew_m, hch_0, hΦa, ← hPold_m]
            exact hX_A
          · have hj_or : j < m ∨ m + s ≤ j := by omega
            obtain ⟨_, _, hj_st, hj_en⟩ := holdK_props j hj hj_or
            have hadj_old : (oldK k + 1) % P_old.length = oldK j :=
              (holdK_adj k j hk hj hk_or hj_or).mp rfl
            have hk2_old : (oldK k + 2) % P_old.length = (oldK j + 1) % P_old.length := by
              rw [← hadj_old, Nat.mod_add_mod]
            change segment ℝ (P_new.getD k 0) (P_new.getD ((k + 1) % P_new.length) 0) ∩
              segment ℝ (P_new.getD j 0) (P_new.getD ((j + 1) % P_new.length) 0) ⊆
              {P_new.getD j 0}
            rw [hk_st, hk_en, hj_en, ← hk2_old]
            exact hOld_adj (oldK k) hk₀_lt
      · intro i₁ i₂ hne hn1 hn2
        simp only [getElem_eq_getD P_new _ _ (0 : R3)]
        by_cases h1_new : m ≤ i₁.val ∧ i₁.val < m + s
        · let r₁ := i₁.val - m
          have hr₁ : r₁ < s := by dsimp [r₁]; omega
          have hi₁_eq : i₁.val = m + r₁ := by dsimp [r₁]; omega
          have hi₁_nxt : (i₁.val + 1) % P_new.length = m + (r₁ + 1) := by
            rw [Nat.mod_eq_of_lt (by omega : i₁.val + 1 < P_new.length)]; omega
          rw [hi₁_nxt, hi₁_eq, hPnew_ch r₁ (by omega), hPnew_ch (r₁ + 1) (by omega)]
          by_cases h2_new : m ≤ i₂.val ∧ i₂.val < m + s
          · let r₂ := i₂.val - m
            have hr₂ : r₂ < s := by dsimp [r₂]; omega
            have hi₂_eq : i₂.val = m + r₂ := by dsimp [r₂]; omega
            have hi₂_nxt : (i₂.val + 1) % P_new.length = m + (r₂ + 1) := by
              rw [Nat.mod_eq_of_lt (by omega : i₂.val + 1 < P_new.length)]; omega
            rw [hi₂_nxt, hi₂_eq, hPnew_ch r₂ (by omega), hPnew_ch (r₂ + 1) (by omega),
                ← lift_segment, ← lift_segment]
            apply Set.disjoint_image_of_injective hΦ_inj
            rcases (show r₁ + 1 < r₂ ∨ r₂ + 1 < r₁ by omega) with hlt12 | hlt21
            · exact hCh_disj r₁ r₂ hr₁ hr₂ hlt12
            · exact (hCh_disj r₂ r₁ hr₂ hr₁ hlt21).symm
          · have h2_or : i₂.val < m ∨ m + s ≤ i₂.val := by omega
            obtain ⟨_, _, h2_st, h2_en⟩ := holdK_props i₂.val i₂.isLt h2_or
            rw [h2_st, h2_en]
            exact (hOld_vs_New i₂.val r₁ i₂.isLt h2_or hr₁
              (by simpa [hi₁_eq] using hn2) (by omega)).symm
        · have h1_or : i₁.val < m ∨ m + s ≤ i₁.val := by omega
          obtain ⟨h1_lt, _, h1_st, h1_en⟩ := holdK_props i₁.val i₁.isLt h1_or
          rw [h1_st, h1_en]
          by_cases h2_new : m ≤ i₂.val ∧ i₂.val < m + s
          · let r₂ := i₂.val - m
            have hr₂ : r₂ < s := by dsimp [r₂]; omega
            have hi₂_eq : i₂.val = m + r₂ := by dsimp [r₂]; omega
            have hi₂_nxt : (i₂.val + 1) % P_new.length = m + (r₂ + 1) := by
              rw [Nat.mod_eq_of_lt (by omega : i₂.val + 1 < P_new.length)]; omega
            rw [hi₂_nxt, hi₂_eq, hPnew_ch r₂ (by omega), hPnew_ch (r₂ + 1) (by omega)]
            exact hOld_vs_New i₁.val r₂ i₁.isLt h1_or hr₂
              (by simpa [hi₂_eq] using hn1) (by omega)
          · have h2_or : i₂.val < m ∨ m + s ≤ i₂.val := by omega
            obtain ⟨h2_lt, _, h2_st, h2_en⟩ := holdK_props i₂.val i₂.isLt h2_or
            rw [h2_st, h2_en]
            exact hOld_disj (oldK i₁.val) (oldK i₂.val) h1_lt h2_lt
              (fun heq => hne (holdK_inj i₁.val i₂.val h1_or h2_or heq))
              (mt (holdK_adj i₁.val i₂.val i₁.isLt i₂.isLt h1_or h2_or).mpr hn1)
              (mt (holdK_adj i₂.val i₁.val i₂.isLt i₁.isLt h2_or h1_or).mpr hn2)

    have hEdgeNew_sub : plEdgeUnion P_new ⊆ plPolyImage P_old ∪ T3D := by
      intro X hX
      rw [hImgOld_eq_Edge]
      unfold plEdgeUnion at hX
      rcases Set.mem_iUnion.mp hX with ⟨idx, hX_seg⟩
      simp only [getElem_eq_getD P_new _ _ (0 : R3)] at hX_seg
      by_cases hnew : m ≤ idx.val ∧ idx.val < m + s
      · let r := idx.val - m
        have hr : r < s := by dsimp [r]; omega
        have hidx : idx.val = m + r := by dsimp [r]; omega
        have hmod1 : (idx.val + 1) % P_new.length = m + (r + 1) := by
          rw [Nat.mod_eq_of_lt (by omega : idx.val + 1 < P_new.length)]; omega
        rw [hmod1, hidx, hPnew_ch r (by omega), hPnew_ch (r + 1) (by omega)] at hX_seg
        exact Or.inr (hnew_seg_in_T3D r hr hX_seg)
      · have h_or : idx.val < m ∨ m + s ≤ idx.val := by omega
        obtain ⟨hk₀_lt, _, hst, hend⟩ := holdK_props idx.val idx.isLt h_or
        rw [hst, hend] at hX_seg
        exact Or.inl (hEdgeOld_mem (oldK idx.val) hk₀_lt hX_seg)

    have hEmbU : IsEmbeddedPolygonalLink U := by
      refine ⟨by rw [hU_len]; exact hReg₁.1.1, ?_, ?_⟩
      · intro P hP
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_iff_getElem.mp hP
        by_cases hci : c₀ = i.val
        · subst hci
          rw [hU_i]
          exact (pl_simple_and_edge_union_equiv.2 P_new).mpr hSimpNew
        · have hc₀_p : c₀ < polys₁.length := by rw [← hU_len]; exact hc₀
          rw [hU_ne c₀ hc₀_p hci]
          exact hReg₁.1.2.1 (polys₁[c₀]'hc₀_p) (List.getElem_mem hc₀_p)
      · intro j₁ j₂ hjne
        have hj₁_lt : j₁.val < polys₁.length := by rw [← hU_len]; exact j₁.isLt
        have hj₂_lt : j₂.val < polys₁.length := by rw [← hU_len]; exact j₂.isLt
        have hImgNew_sub : plPolyImage P_new ⊆ plPolyImage P_old ∪ T3D := by
          rw [pl_simple_and_edge_union_equiv.1 P_new (by omega)]
          exact hEdgeNew_sub
        by_cases h1i : j₁.val = i.val
        · have h2_ne : j₂.val ≠ i.val := fun heq => hjne (Fin.ext (h1i.trans heq.symm))
          have hj₂_fin_ne : (⟨j₂.val, hj₂_lt⟩ : Fin polys₁.length) ≠ i :=
            fun heq => h2_ne (congrArg Fin.val heq)
          have hU1 : U[j₁.val]'j₁.isLt = P_new := hU_fin_i j₁ h1i
          rw [hU1, hU_ne j₂.val hj₂_lt h2_ne]
          apply Disjoint.mono_left hImgNew_sub
          exact Disjoint.union_left
            (hReg₁.1.2.2 i ⟨j₂.val, hj₂_lt⟩ hj₂_fin_ne.symm)
            (hDisj3D ⟨j₂.val, hj₂_lt⟩ hj₂_fin_ne).symm
        · by_cases h2i : j₂.val = i.val
          · have hj₁_fin_ne : (⟨j₁.val, hj₁_lt⟩ : Fin polys₁.length) ≠ i :=
              fun heq => h1i (congrArg Fin.val heq)
            have hU2 : U[j₂.val]'j₂.isLt = P_new := hU_fin_i j₂ h2i
            rw [hU_ne j₁.val hj₁_lt h1i, hU2]
            apply Disjoint.mono_right hImgNew_sub
            exact Disjoint.union_right
              (hReg₁.1.2.2 ⟨j₁.val, hj₁_lt⟩ i hj₁_fin_ne)
              (hDisj3D ⟨j₁.val, hj₁_lt⟩ hj₁_fin_ne)
          · rw [hU_ne j₁.val hj₁_lt h1i, hU_ne j₂.val hj₂_lt h2i]
            exact hReg₁.1.2.2 ⟨j₁.val, hj₁_lt⟩ ⟨j₂.val, hj₂_lt⟩
              (fun heq => hjne (Fin.ext (congrArg (fun x : Fin polys₁.length => x.val) heq)))

    
    let isNewU : ℕ → ℕ → Prop := fun c₀ k₀ => c₀ = i.val ∧ m ≤ k₀ ∧ k₀ < m + s
    let oldEdgeU : ℕ → ℕ → ℕ := fun c₀ k₀ => if c₀ = i.val then oldK k₀ else k₀

    have huEdge_new : ∀ r : ℕ, (hr : r < s) →
        projXY ((U[i.val]'(by rw [hU_len]; exact i.isLt)).getD (m + r) 0) = ch.getD r (0, 0) ∧
        projXY ((U[i.val]'(by rw [hU_len]; exact i.isLt)).getD
          ((m + r + 1) % (U[i.val]'(by rw [hU_len]; exact i.isLt)).length) 0) =
          ch.getD (r + 1) (0, 0) := by
      intro r hr
      rw [hU_i]
      have hmod : (m + r + 1) % P_new.length = m + (r + 1) := by
        rw [Nat.mod_eq_of_lt (by omega : m + r + 1 < P_new.length)]; omega
      rw [hmod, hPnew_ch r (by omega), hPnew_ch (r + 1) (by omega), hproj, hproj]
      exact ⟨rfl, rfl⟩

    have huEdge_old : ∀ (c₀ k₀ : ℕ) (hc₀ : c₀ < polys₁.length),
        k₀ < (U[c₀]'(by rw [hU_len]; exact hc₀)).length →
        ¬ isNewU c₀ k₀ →
        oldEdgeU c₀ k₀ < (polys₁[c₀]'hc₀).length ∧
        (c₀, oldEdgeU c₀ k₀) ≠ (i.val, m) ∧
        (U[c₀]'(by rw [hU_len]; exact hc₀)).getD k₀ 0 =
          (polys₁[c₀]'hc₀).getD (oldEdgeU c₀ k₀) 0 ∧
        (U[c₀]'(by rw [hU_len]; exact hc₀)).getD
          ((k₀ + 1) % (U[c₀]'(by rw [hU_len]; exact hc₀)).length) 0 =
          (polys₁[c₀]'hc₀).getD ((oldEdgeU c₀ k₀ + 1) % (polys₁[c₀]'hc₀).length) 0 := by
      intro c₀ k₀ hc₀ hk₀ hnot_new
      by_cases hci : c₀ = i.val
      · subst hci
        have h_or : k₀ < m ∨ m + s ≤ k₀ := by
          dsimp [isNewU] at hnot_new; omega
        rw [hU_i] at hk₀ ⊢
        have ho_eq : oldEdgeU i.val k₀ = oldK k₀ := if_pos rfl
        obtain ⟨hk_old_lt, hk_old_ne, hst, hend⟩ := holdK_props k₀ hk₀ h_or
        rw [ho_eq]
        exact ⟨hk_old_lt, fun heq => hk_old_ne (Prod.mk.inj heq).2, hst, hend⟩
      · have ho_eq : oldEdgeU c₀ k₀ = k₀ := if_neg hci
        rw [hU_ne c₀ hc₀ hci] at hk₀ ⊢
        refine ⟨by simpa [ho_eq] using hk₀, fun heq => hci (Prod.mk.inj heq).1, ?_, ?_⟩ <;>
          simp [ho_eq]

    have holdEdgeU_inj : ∀ (c_a k_a c_b k_b : ℕ)
        (hca : c_a < polys₁.length) (hcb : c_b < polys₁.length),
        k_a < (U[c_a]'(by rw [hU_len]; exact hca)).length →
        k_b < (U[c_b]'(by rw [hU_len]; exact hcb)).length →
        ¬ isNewU c_a k_a → ¬ isNewU c_b k_b →
        (c_a, oldEdgeU c_a k_a) = (c_b, oldEdgeU c_b k_b) →
        c_a = c_b ∧ k_a = k_b := by
      intro c_a k_a c_b k_b hca hcb hka hkb hna hnb heq
      rcases Prod.mk.inj heq with ⟨rfl, hk_eq⟩
      refine ⟨rfl, ?_⟩
      by_cases hci : c_a = i.val
      · subst hci
        rw [hU_i] at hka hkb
        have ha_or : k_a < m ∨ m + s ≤ k_a := by dsimp [isNewU] at hna; omega
        have hb_or : k_b < m ∨ m + s ≤ k_b := by dsimp [isNewU] at hnb; omega
        dsimp [oldEdgeU] at hk_eq
        rw [if_pos rfl, if_pos rfl] at hk_eq
        exact holdK_inj k_a k_b ha_or hb_or hk_eq
      · dsimp [oldEdgeU] at hk_eq
        rwa [if_neg hci, if_neg hci] at hk_eq

    have hNonVertU : ∀ P ∈ U, ∀ k : Fin P.length,
        projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ≠
          projXY (P[k.val]'k.isLt) := by
      intro P hP k
      obtain ⟨c₀, hc₀_U, rfl⟩ := List.mem_iff_getElem.mp hP
      have hc₀ : c₀ < polys₁.length := by rw [← hU_len]; exact hc₀_U
      simp only [getElem_eq_getD (U[c₀]'hc₀_U) _ _ (0 : R3)]
      by_cases hnew : isNewU c₀ k.val
      · rcases hnew with ⟨rfl, hm_le, hk_lt⟩
        let r := k.val - m
        have hr : r < s := by dsimp [r]; omega
        have hk_eq : k.val = m + r := by dsimp [r]; omega
        obtain ⟨hp1, hp2⟩ := huEdge_new r hr
        simp only [hk_eq]
        rw [hp1, hp2]
        exact (hCh_ne r hr).symm
      · obtain ⟨hk_old, _, hst, hend⟩ := huEdge_old c₀ k.val hc₀ k.isLt hnew
        rw [hst, hend]
        have h := hReg₁.2.1 (polys₁[c₀]'hc₀) (List.getElem_mem hc₀) ⟨oldEdgeU c₀ k.val, hk_old⟩
        simpa only [getElem_eq_getD (polys₁[c₀]'hc₀) _ _ (0 : R3)] using h

    have hVertAvoidU : ∀ (ac : Fin U.length) (k : Fin (U[ac.val]'ac.isLt).length)
        (bc : Fin U.length) (t : ℝ),
        t ∈ Set.Ico (0 : ℝ) ((U[bc.val]'bc.isLt).length : ℝ) →
        projXY ((U[ac.val]'ac.isLt)[k.val]'k.isLt) = projXY (plCurve (U[bc.val]'bc.isLt) t) →
        ac = bc ∧ t = (k.val : ℝ) := by
      intro ac k bc t ht hxy
      have hac : ac.val < polys₁.length := by rw [← hU_len]; exact ac.isLt
      have hbc : bc.val < polys₁.length := by rw [← hU_len]; exact bc.isLt
      have hbc_pos : 0 < (U[bc.val]'bc.isLt).length := by
        have h3 : 3 ≤ (U[bc.val]'bc.isLt).length :=
          (hEmbU.2.1 (U[bc.val]'bc.isLt) (List.getElem_mem bc.isLt)).1
        omega
      obtain ⟨kt, α, hkt_lt, hα_ico, rfl, hpl_bc⟩ :=
        plCurve_decomp (U[bc.val]'bc.isLt) hbc_pos t ht
      rw [getElem_eq_getD (U[ac.val]'ac.isLt) k.val k.isLt 0] at hxy
      set v := projXY ((U[ac.val]'ac.isLt).getD k.val 0)
      by_cases hac_i : ac.val = i.val ∧ m ≤ k.val ∧ k.val ≤ m + s
      · rcases hac_i with ⟨hac_eq, hm_le, hk_le⟩
        let r := k.val - m
        have hr_le : r ≤ s := by dsimp [r]; omega
        have hk_eq : k.val = m + r := by dsimp [r]; omega
        have hv_eq : v = ch.getD r (0, 0) := by
          dsimp [v]
          have h1 : (U[ac.val]'ac.isLt).getD k.val 0 = P_new.getD (m + r) 0 :=
            (congrArg (fun L => L.getD k.val 0) (hU_fin_i ac hac_eq)).trans (by rw [hk_eq])
          rw [h1, hPnew_ch r hr_le, hproj]
        by_cases hr0 : r = 0
        · 
          have hk_m : k.val = m := by omega
          have hv_a : v = a := by rw [hv_eq, hr0, hch_0]
          by_cases hbc_new : isNewU bc.val kt
          · rcases hbc_new with ⟨hbc_eq, hm_le_kt, hkt_ms⟩
            let r' := kt - m
            have hr' : r' < s := by dsimp [r']; omega
            have hkt_eq : kt = m + r' := by dsimp [r']; omega
            obtain ⟨hp1, hp2⟩ := huEdge_new r' hr'
            have hU_bc_i : U[bc.val]'bc.isLt = U[i.val]'(by rw [hU_len]; exact i.isLt) :=
              (hU_fin_i bc hbc_eq).trans hU_i.symm
            have h_comb : (1 - α) • ch.getD r' (0, 0) + α • ch.getD (r' + 1) (0, 0) = a := by
              have hpl' : projXY (plCurve (U[bc.val]'bc.isLt) ((kt : ℝ) + α)) =
                  (1 - α) • ch.getD r' (0, 0) + α • ch.getD (r' + 1) (0, 0) := by
                rw [hpl_bc, hU_bc_i, hkt_eq, hp1, hp2]
              rw [← hpl', ← hxy, hv_a]
            have ha_sr' : ch.getD 0 (0, 0) ∈
                segment ℝ (ch.getD r' (0, 0)) (ch.getD (r' + 1) (0, 0)) := by
              rw [hch_0, mem_segment_iff_icc]
              exact ⟨α, ⟨hα_ico.1, hα_ico.2.le⟩, h_comb⟩
            have ha_s0 : ch.getD 0 (0, 0) ∈ segment ℝ (ch.getD 0 (0, 0)) (ch.getD 1 (0, 0)) :=
              left_mem_segment ℝ _ _
            have hr'0 : r' = 0 := by
              by_contra hne0
              by_cases hr'1 : r' = 1
              · rw [hr'1] at ha_sr'
                have h_mem : ch.getD 0 (0, 0) ∈ ({ch.getD 1 (0, 0)} : Set (ℝ × ℝ)) := by
                  rw [← hCh_adj 0 (by omega)]; exact ⟨ha_s0, ha_sr'⟩
                exact hCh_ne 0 (by omega) (Set.mem_singleton_iff.mp h_mem)
              · exact Set.disjoint_left.mp (hCh_disj 0 r' (by omega) hr' (by omega)) ha_s0 ha_sr'
            rw [hr'0, show 0 + 1 = 1 from rfl, ← hch_0] at h_comb
            have hα0 : α = 0 := seg_left_eq_zero (hCh_ne 0 (by omega)) h_comb
            have hkt_m : kt = m := by omega
            exact ⟨Fin.ext (hac_eq.trans hbc_eq.symm), by rw [hkt_m, hk_m, hα0, add_zero]⟩
          · obtain ⟨hk_old, hne_m, hst, hend⟩ := huEdge_old bc.val kt hbc hkt_lt hbc_new
            obtain ⟨hs_old_ico, hpl_old⟩ :=
              plCurve_at_edge (polys₁[bc.val]'hbc) (oldEdgeU bc.val kt) hk_old hα_ico
            have hm_lt_old : m < (polys₁[i.val]'i.isLt).length := by
              change m < P_old.length; omega
            have hA_old : (polys₁[i.val]'i.isLt)[m]'hm_lt_old = A := by
              rw [getElem_eq_getD _ m hm_lt_old 0]; exact hPold_m
            have hxy_old : projXY ((polys₁[i.val]'i.isLt)[m]'hm_lt_old) =
                projXY (plCurve (polys₁[bc.val]'hbc) ((oldEdgeU bc.val kt : ℝ) + α)) := by
              rw [hA_old, hpl_old, ← hst, ← hend, ← hpl_bc, ← hxy, hv_a]
            obtain ⟨hibc, hs_eq⟩ :=
              hReg₁.2.2.1 i ⟨m, hm_lt_old⟩ ⟨bc.val, hbc⟩ _ hs_old_ico hxy_old
            have hk_eq_m : oldEdgeU bc.val kt = m :=
              (nat_add_ico_inj _ m hα_ico ⟨le_rfl, zero_lt_one⟩ (by simpa using hs_eq)).1
            exact False.elim (hne_m (Prod.ext (congrArg Fin.val hibc).symm hk_eq_m))
        · by_cases hrs : r = s
          · 
            have hk_ms : k.val = m + s := by omega
            have hv_c : v = c := by rw [hv_eq, hrs, hch_s]
            by_cases hbc_new : isNewU bc.val kt
            · rcases hbc_new with ⟨hbc_eq, hm_le_kt, hkt_ms⟩
              let r' := kt - m
              have hr' : r' < s := by dsimp [r']; omega
              have hkt_eq : kt = m + r' := by dsimp [r']; omega
              obtain ⟨hp1, hp2⟩ := huEdge_new r' hr'
              have hU_bc_i : U[bc.val]'bc.isLt = U[i.val]'(by rw [hU_len]; exact i.isLt) :=
                (hU_fin_i bc hbc_eq).trans hU_i.symm
              have h_comb : (1 - α) • ch.getD r' (0, 0) + α • ch.getD (r' + 1) (0, 0) = c := by
                have hpl' : projXY (plCurve (U[bc.val]'bc.isLt) ((kt : ℝ) + α)) =
                    (1 - α) • ch.getD r' (0, 0) + α • ch.getD (r' + 1) (0, 0) := by
                  rw [hpl_bc, hU_bc_i, hkt_eq, hp1, hp2]
                rw [← hpl', ← hxy, hv_c]
              have hc_sr' : ch.getD s (0, 0) ∈
                  segment ℝ (ch.getD r' (0, 0)) (ch.getD (r' + 1) (0, 0)) := by
                rw [hch_s, mem_segment_iff_icc]
                exact ⟨α, ⟨hα_ico.1, hα_ico.2.le⟩, h_comb⟩
              have hc_slast : ch.getD s (0, 0) ∈
                  segment ℝ (ch.getD (s - 1) (0, 0)) (ch.getD (s - 1 + 1) (0, 0)) := by
                rw [show s - 1 + 1 = s by omega]; exact right_mem_segment ℝ _ _
              by_cases hr'_last : r' = s - 1
              · rw [hr'_last, show s - 1 + 1 = s by omega, ← hch_s] at h_comb
                have hα1 : α = 1 := by
                  have hne_cs : ch.getD (s - 1) (0, 0) ≠ ch.getD s (0, 0) := by
                    simpa [show s - 1 + 1 = s by omega] using hCh_ne (s - 1) (by omega)
                  exact seg_right_eq_one hne_cs h_comb
                linarith [hα_ico.2]
              · by_cases hr'_adj : r' + 1 = s - 1
                · have h_mem : ch.getD s (0, 0) ∈ ({ch.getD (r' + 1) (0, 0)} : Set (ℝ × ℝ)) := by
                    rw [← hCh_adj r' (by omega)]
                    refine ⟨hc_sr', ?_⟩
                    simpa [← hr'_adj, show r' + 1 + 1 = r' + 2 by omega] using hc_slast
                  have heq_cs : ch.getD (s - 1) (0, 0) = ch.getD (s - 1 + 1) (0, 0) := by
                    rw [show s - 1 + 1 = s by omega, ← hr'_adj]
                    exact (Set.mem_singleton_iff.mp h_mem).symm
                  exact False.elim (hCh_ne (s - 1) (by omega) heq_cs)
                · exact False.elim (Set.disjoint_left.mp
                    (hCh_disj r' (s - 1) hr' (by omega) (by omega)) hc_sr' hc_slast)
            · obtain ⟨hk_old, _, hst, hend⟩ := huEdge_old bc.val kt hbc hkt_lt hbc_new
              obtain ⟨hs_old_ico, hpl_old⟩ :=
                plCurve_at_edge (polys₁[bc.val]'hbc) (oldEdgeU bc.val kt) hk_old hα_ico
              have hm1_lt_old : m + 1 < (polys₁[i.val]'i.isLt).length := by
                change m + 1 < P_old.length; omega
              have hC_old : (polys₁[i.val]'i.isLt)[m + 1]'hm1_lt_old = C := by
                rw [getElem_eq_getD _ (m + 1) hm1_lt_old 0]; exact hPold_m1
              have hxy_old : projXY ((polys₁[i.val]'i.isLt)[m + 1]'hm1_lt_old) =
                  projXY (plCurve (polys₁[bc.val]'hbc) ((oldEdgeU bc.val kt : ℝ) + α)) := by
                rw [hC_old, hpl_old, ← hst, ← hend, ← hpl_bc, ← hxy, hv_c]
              obtain ⟨hibc, hs_eq⟩ :=
                hReg₁.2.2.1 i ⟨m + 1, hm1_lt_old⟩ ⟨bc.val, hbc⟩ _ hs_old_ico hxy_old
              have hbc_eq_i : bc.val = i.val := (congrArg Fin.val hibc).symm
              obtain ⟨hk_old_eq, hα0⟩ :=
                nat_add_ico_inj _ (m + 1) hα_ico ⟨le_rfl, zero_lt_one⟩ (by simpa using hs_eq)
              have hkt_ms : kt = m + s := by
                have h_or : kt < m ∨ m + s ≤ kt := by
                  dsimp [isNewU] at hbc_new; omega
                dsimp [oldEdgeU, oldK] at hk_old_eq
                rw [if_pos hbc_eq_i] at hk_old_eq
                split_ifs at hk_old_eq <;> omega
              exact ⟨Fin.ext (hac_eq.trans hbc_eq_i.symm), by simp [hkt_ms, hk_ms, hα0]⟩
          · 
            have hr1 : 1 ≤ r := by omega
            have hr_lt : r < s := by omega
            obtain ⟨hv_T, hv_ne_a, hv_ne_c, hv_ne_e1, hv_ne_e2⟩ :=
              hMid_props v (hv_eq ▸ hch_mid r hr1 hr_lt)
            by_cases hbc_new : isNewU bc.val kt
            · rcases hbc_new with ⟨hbc_eq, hm_le_kt, hkt_ms⟩
              let r' := kt - m
              have hr' : r' < s := by dsimp [r']; omega
              have hkt_eq : kt = m + r' := by dsimp [r']; omega
              obtain ⟨hp1, hp2⟩ := huEdge_new r' hr'
              have hU_bc_i : U[bc.val]'bc.isLt = U[i.val]'(by rw [hU_len]; exact i.isLt) :=
                (hU_fin_i bc hbc_eq).trans hU_i.symm
              have h_comb : (1 - α) • ch.getD r' (0, 0) + α • ch.getD (r' + 1) (0, 0) =
                  ch.getD r (0, 0) := by
                have hpl' : projXY (plCurve (U[bc.val]'bc.isLt) ((kt : ℝ) + α)) =
                    (1 - α) • ch.getD r' (0, 0) + α • ch.getD (r' + 1) (0, 0) := by
                  rw [hpl_bc, hU_bc_i, hkt_eq, hp1, hp2]
                rw [← hpl', ← hxy, hv_eq]
              have hv_sr' : ch.getD r (0, 0) ∈
                  segment ℝ (ch.getD r' (0, 0)) (ch.getD (r' + 1) (0, 0)) := by
                rw [mem_segment_iff_icc]; exact ⟨α, ⟨hα_ico.1, hα_ico.2.le⟩, h_comb⟩
              have hv_sprev : ch.getD r (0, 0) ∈
                  segment ℝ (ch.getD (r - 1) (0, 0)) (ch.getD (r - 1 + 1) (0, 0)) := by
                rw [show r - 1 + 1 = r by omega]; exact right_mem_segment ℝ _ _
              have hv_scur : ch.getD r (0, 0) ∈
                  segment ℝ (ch.getD r (0, 0)) (ch.getD (r + 1) (0, 0)) :=
                left_mem_segment ℝ _ _
              by_cases hr'_eq : r' = r
              · rw [hr'_eq] at h_comb
                have hα0 : α = 0 := seg_left_eq_zero (hCh_ne r hr_lt) h_comb
                have hkt_k : kt = k.val := by omega
                exact ⟨Fin.ext (hac_eq.trans hbc_eq.symm), by rw [hkt_k, hα0, add_zero]⟩
              · exfalso
                by_cases hr'_prev : r' = r - 1
                · rw [hr'_prev, show r - 1 + 1 = r by omega] at h_comb
                  have hne_prev : ch.getD (r - 1) (0, 0) ≠ ch.getD r (0, 0) := by
                    simpa [show r - 1 + 1 = r by omega] using hCh_ne (r - 1) (by omega)
                  have hα1 : α = 1 := seg_right_eq_one hne_prev h_comb
                  linarith [hα_ico.2]
                · by_cases hr'_lt_prev : r' < r - 1
                  · by_cases hr'_adj : r' + 1 = r - 1
                    · have h_mem : ch.getD r (0, 0) ∈ ({ch.getD (r' + 1) (0, 0)} : Set (ℝ × ℝ)) := by
                        rw [← hCh_adj r' (by omega)]
                        refine ⟨hv_sr', ?_⟩
                        simpa [← hr'_adj, show r' + 1 + 1 = r' + 2 by omega] using hv_sprev
                      have heq_prev : ch.getD (r - 1) (0, 0) = ch.getD (r - 1 + 1) (0, 0) := by
                        rw [show r - 1 + 1 = r by omega, ← hr'_adj]
                        exact (Set.mem_singleton_iff.mp h_mem).symm
                      exact hCh_ne (r - 1) (by omega) heq_prev
                    · exact Set.disjoint_left.mp
                        (hCh_disj r' (r - 1) hr' (by omega) (by omega)) hv_sr' hv_sprev
                  · by_cases hr'_nxt : r' = r + 1
                    · rw [hr'_nxt, show r + 1 + 1 = r + 2 by omega] at hv_sr'
                      have h_mem : ch.getD r (0, 0) ∈ ({ch.getD (r + 1) (0, 0)} : Set (ℝ × ℝ)) := by
                        rw [← hCh_adj r (by omega)]; exact ⟨hv_scur, hv_sr'⟩
                      exact hCh_ne r hr_lt (Set.mem_singleton_iff.mp h_mem)
                    · exact Set.disjoint_left.mp
                        (hCh_disj r r' hr_lt hr' (by omega)) hv_scur hv_sr'
            · exfalso
              obtain ⟨hk_old, hne_m, hst, hend⟩ := huEdge_old bc.val kt hbc hkt_lt hbc_new
              have hget_bc : polys₁.getD bc.val [] = polys₁[bc.val]'hbc :=
                (getElem_eq_getD polys₁ bc.val hbc []).symm
              have hv_seg : v ∈ polyEdgeSeg2D polys₁ bc.val (oldEdgeU bc.val kt) := by
                unfold polyEdgeSeg2D
                rw [hget_bc, mem_segment_iff_icc]
                exact ⟨α, ⟨hα_ico.1, hα_ico.2.le⟩, by rw [← hst, ← hend, ← hpl_bc, ← hxy]⟩
              have hk_old_getD : oldEdgeU bc.val kt < (polys₁.getD bc.val []).length := by
                rwa [hget_bc]
              rcases old_edge_inter_T2D bc.val (oldEdgeU bc.val kt) hbc hk_old_getD hne_m
                hv_seg hv_T with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩
              · exact hv_ne_a h1
              · exact hv_ne_c h2
              · exact hv_ne_e1 h3
              · exact hv_ne_e2 h4
      · 
        let kv : ℕ := if ac.val = i.val ∧ m + s < k.val then k.val - d else k.val
        have hkv_props : kv < (polys₁[ac.val]'hac).length ∧
            (ac.val, kv) ≠ (i.val, m) ∧
            (ac.val, kv) ≠ (i.val, m + 1) ∧
            (U[ac.val]'ac.isLt).getD k.val 0 = (polys₁[ac.val]'hac).getD kv 0 := by
          by_cases haci : ac.val = i.val
          · have hk_split : k.val < m ∨ m + s < k.val := by omega
            have hU_ac : U[ac.val]'ac.isLt = P_new := hU_fin_i ac haci
            have hP_ac : polys₁[ac.val]'hac = P_old := hP_fin_i ac.val hac haci
            have hk_Pnew : k.val < P_new.length := by
              rw [← congrArg List.length hU_ac]; exact k.isLt
            rcases hk_split with hlt | hgt
            · have hkv_eq : kv = k.val := if_neg (by omega)
              refine ⟨by rw [congrArg List.length hP_ac]; omega,
                fun h => by have := (Prod.mk.inj h).2; omega,
                fun h => by have := (Prod.mk.inj h).2; omega, ?_⟩
              rw [congrArg (fun L => L.getD k.val 0) hU_ac,
                  congrArg (fun L => L.getD kv 0) hP_ac,
                  hkv_eq, hPnew_lt k.val hlt, hPold_lt k.val hlt]
            · have hkv_eq : kv = k.val - d := if_pos ⟨haci, hgt⟩
              let t_v := k.val - (m + s + 1)
              have htv : t_v < L₂.length := by dsimp [t_v]; omega
              have hk_eq : k.val = m + s + 1 + t_v := by dsimp [t_v]; omega
              have hkv_eq2 : kv = m + 2 + t_v := by dsimp [t_v]; omega
              refine ⟨by rw [congrArg List.length hP_ac]; omega,
                fun h => by have := (Prod.mk.inj h).2; omega,
                fun h => by have := (Prod.mk.inj h).2; omega, ?_⟩
              rw [congrArg (fun L => L.getD k.val 0) hU_ac,
                  congrArg (fun L => L.getD kv 0) hP_ac,
                  hk_eq, hkv_eq2, hPnew_gt t_v htv, hPold_gt t_v htv]
          · have hkv_eq : kv = k.val := if_neg (fun h => haci h.1)
            have hk_old : k.val < (polys₁[ac.val]'hac).length := by
              rw [← congrArg List.length (hU_ne ac.val hac haci)]; exact k.isLt
            refine ⟨by simpa [hkv_eq] using hk_old,
              fun h => haci (Prod.mk.inj h).1,
              fun h => haci (Prod.mk.inj h).1, ?_⟩
            exact (congrArg (fun L => L.getD k.val 0) (hU_ne ac.val hac haci)).trans
              (congrArg (fun n => (polys₁[ac.val]'hac).getD n 0) hkv_eq.symm)
        obtain ⟨hkv_lt, hkv_ne_m, hkv_ne_m1, hU_kv_eq⟩ := hkv_props
        have hv_out_T2D : v ∉ T2D := by
          have hget_ac : polys₁.getD ac.val [] = polys₁[ac.val]'hac :=
            (getElem_eq_getD polys₁ ac.val hac []).symm
          have h1 := hNoVert ac.val hac kv (by rwa [hget_ac]) hkv_ne_m hkv_ne_m1
          simpa only [v, hget_ac, hU_kv_eq] using h1
        have hbc_not_new : ¬ isNewU bc.val kt := by
          rintro ⟨hbc_eq, hm_le_kt, hkt_ms⟩
          let r' := kt - m
          have hr' : r' < s := by dsimp [r']; omega
          have hkt_eq : kt = m + r' := by dsimp [r']; omega
          obtain ⟨hp1, hp2⟩ := huEdge_new r' hr'
          have hU_bc_i : U[bc.val]'bc.isLt = U[i.val]'(by rw [hU_len]; exact i.isLt) :=
            (hU_fin_i bc hbc_eq).trans hU_i.symm
          have hv_in_sr' : v ∈ segment ℝ (ch.getD r' (0, 0)) (ch.getD (r' + 1) (0, 0)) := by
            rw [mem_segment_iff_icc]
            refine ⟨α, ⟨hα_ico.1, hα_ico.2.le⟩, ?_⟩
            have hpl' : projXY (plCurve (U[bc.val]'bc.isLt) ((kt : ℝ) + α)) =
                (1 - α) • ch.getD r' (0, 0) + α • ch.getD (r' + 1) (0, 0) := by
              rw [hpl_bc, hU_bc_i, hkt_eq, hp1, hp2]
            rw [← hpl', ← hxy]
          exact hv_out_T2D (hnew_seg_in_T2D r' hr' hv_in_sr')
        obtain ⟨hk_old, _, hst, hend⟩ := huEdge_old bc.val kt hbc hkt_lt hbc_not_new
        obtain ⟨hs_old_ico, hpl_old⟩ :=
          plCurve_at_edge (polys₁[bc.val]'hbc) (oldEdgeU bc.val kt) hk_old hα_ico
        have hxy_old : projXY ((polys₁[ac.val]'hac)[kv]'hkv_lt) =
            projXY (plCurve (polys₁[bc.val]'hbc) ((oldEdgeU bc.val kt : ℝ) + α)) := by
          rw [getElem_eq_getD _ kv hkv_lt 0, ← hU_kv_eq, hpl_old, ← hst, ← hend, ← hpl_bc, ← hxy]
        obtain ⟨hab_fin, hs_eq⟩ :=
          hReg₁.2.2.1 ⟨ac.val, hac⟩ ⟨kv, hkv_lt⟩ ⟨bc.val, hbc⟩ _ hs_old_ico hxy_old
        have hab_val : ac.val = bc.val := congrArg (fun x : Fin polys₁.length => x.val) hab_fin
        obtain ⟨hk_old_eq, hα0⟩ :=
          nat_add_ico_inj _ kv hα_ico ⟨le_rfl, zero_lt_one⟩ (by simpa using hs_eq)
        have hkt_eq_k : kt = k.val := by
          by_cases haci : ac.val = i.val
          · have hbci : bc.val = i.val := hab_val.symm.trans haci
            have hkt_or : kt < m ∨ m + s ≤ kt := by dsimp [isNewU] at hbc_not_new; omega
            have hk_split : k.val < m ∨ m + s < k.val := by omega
            dsimp [oldEdgeU, oldK, kv] at hk_old_eq hkv_ne_m1
            rw [if_pos hbci] at hk_old_eq
            split_ifs at hk_old_eq hkv_ne_m1 <;>
              (try exact False.elim (hkv_ne_m1 (Prod.ext haci (by omega)))) <;> omega
          · have hbci : bc.val ≠ i.val := fun h => haci (hab_val.trans h)
            dsimp [oldEdgeU, kv] at hk_old_eq
            rw [if_neg hbci, if_neg (fun h => haci h.1)] at hk_old_eq
            exact hk_old_eq
        exact ⟨Fin.ext hab_val, by simp [hkt_eq_k, hα0]⟩

    
    have no_new_new_cross : ∀ (r₁ r₂ : ℕ) (hr₁ : r₁ < s) (hr₂ : r₂ < s) {β₁ β₂ : ℝ},
        β₁ ∈ Set.Ioo (0 : ℝ) 1 → β₂ ∈ Set.Ioo (0 : ℝ) 1 →
        (1 - β₁) • ch.getD r₁ (0, 0) + β₁ • ch.getD (r₁ + 1) (0, 0) =
          (1 - β₂) • ch.getD r₂ (0, 0) + β₂ • ch.getD (r₂ + 1) (0, 0) →
        r₁ = r₂ ∧ β₁ = β₂ := by
      intro r₁ r₂ hr₁ hr₂ β₁ β₂ hβ₁ hβ₂ heq
      have hr_eq : r₁ = r₂ := by
        by_contra hne
        have hp1 : (1 - β₁) • ch.getD r₁ (0, 0) + β₁ • ch.getD (r₁ + 1) (0, 0) ∈
            segment ℝ (ch.getD r₁ (0, 0)) (ch.getD (r₁ + 1) (0, 0)) := by
          rw [mem_segment_iff_icc]; exact ⟨β₁, ⟨hβ₁.1.le, hβ₁.2.le⟩, rfl⟩
        have hp2 : (1 - β₁) • ch.getD r₁ (0, 0) + β₁ • ch.getD (r₁ + 1) (0, 0) ∈
            segment ℝ (ch.getD r₂ (0, 0)) (ch.getD (r₂ + 1) (0, 0)) := by
          rw [heq, mem_segment_iff_icc]; exact ⟨β₂, ⟨hβ₂.1.le, hβ₂.2.le⟩, rfl⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · by_cases hadj : r₁ + 1 = r₂
          · subst hadj
            have h_mem : (1 - β₁) • ch.getD r₁ (0, 0) + β₁ • ch.getD (r₁ + 1) (0, 0) ∈
                ({ch.getD (r₁ + 1) (0, 0)} : Set (ℝ × ℝ)) := by
              rw [← hCh_adj r₁ (by omega)]; exact ⟨hp1, hp2⟩
            have h1 : β₁ = 1 :=
              seg_right_eq_one (hCh_ne r₁ hr₁) (Set.mem_singleton_iff.mp h_mem)
            linarith [hβ₁.2]
          · exact Set.disjoint_left.mp (hCh_disj r₁ r₂ hr₁ hr₂ (by omega)) hp1 hp2
        · by_cases hadj : r₂ + 1 = r₁
          · subst hadj
            have h_mem : (1 - β₂) • ch.getD r₂ (0, 0) + β₂ • ch.getD (r₂ + 1) (0, 0) ∈
                ({ch.getD (r₂ + 1) (0, 0)} : Set (ℝ × ℝ)) := by
              rw [← hCh_adj r₂ (by omega)]
              exact ⟨by rwa [← heq], by rwa [← heq]⟩
            have h1 : β₂ = 1 :=
              seg_right_eq_one (hCh_ne r₂ hr₂) (Set.mem_singleton_iff.mp h_mem)
            linarith [hβ₂.2]
          · exact Set.disjoint_left.mp (hCh_disj r₂ r₁ hr₂ hr₁ (by omega)) hp2 hp1
      subst hr_eq
      exact ⟨rfl, same_seg_inj (hCh_ne r₁ hr₁).symm heq⟩

    have hTrans_new_old : ∀ (i_n i_o : Fin U.length)
        (k_n : Fin (U[i_n.val]'i_n.isLt).length)
        (k_o : Fin (U[i_o.val]'i_o.isLt).length)
        (s_n s_o : ℝ),
        s_n ∈ Set.Ioo (k_n.val : ℝ) ((k_n.val : ℝ) + 1) →
        s_o ∈ Set.Ioo (k_o.val : ℝ) ((k_o.val : ℝ) + 1) →
        isNewU i_n.val k_n.val →
        ¬ isNewU i_o.val k_o.val →
        projXY (plCurve (U[i_n.val]'i_n.isLt) s_n) =
          projXY (plCurve (U[i_o.val]'i_o.isLt) s_o) →
        let Pn := U[i_n.val]'i_n.isLt
        let Po := U[i_o.val]'i_o.isLt
        let dn := projXY (Pn[(k_n.val + 1) % Pn.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_n.isLt))) -
                  projXY (Pn[k_n.val]'k_n.isLt)
        let do_vec := projXY (Po[(k_o.val + 1) % Po.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_o.isLt))) -
                      projXY (Po[k_o.val]'k_o.isLt)
        dn.1 * do_vec.2 - dn.2 * do_vec.1 ≠ 0 ∧
        (∀ i₃ : Fin U.length, ∀ s₃ ∈ Set.Ico (0 : ℝ) ((U[i₃.val]'i₃.isLt).length : ℝ),
          projXY (plCurve (U[i₃.val]'i₃.isLt) s₃) =
            projXY (plCurve (U[i_n.val]'i_n.isLt) s_n) →
          (i₃ = i_n ∧ s₃ = s_n) ∨ (i₃ = i_o ∧ s₃ = s_o)) := by
      intro i_n i_o k_n k_o s_n s_o hsn hso hn_new ho_old hxy Pn Po dn do_vec
      rcases hn_new with ⟨hin_eq, hm_le_kn, hkn_lt_ms⟩
      have hio_lt : i_o.val < polys₁.length := by rw [← hU_len]; exact i_o.isLt
      let r₁ := k_n.val - m
      have hr₁ : r₁ < s := by dsimp [r₁]; omega
      have hkn_eq : k_n.val = m + r₁ := by dsimp [r₁]; omega
      let α_n := s_n - (k_n.val : ℝ)
      let α_o := s_o - (k_o.val : ℝ)
      have hαn_ioo : α_n ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [α_n]; linarith [hsn.1], by dsimp [α_n]; linarith [hsn.2]⟩
      have hαo_ioo : α_o ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [α_o]; linarith [hso.1], by dsimp [α_o]; linarith [hso.2]⟩
      have hsn_eq : s_n = (k_n.val : ℝ) + α_n := by dsimp [α_n]; ring
      have hso_eq : s_o = (k_o.val : ℝ) + α_o := by dsimp [α_o]; ring
      obtain ⟨_, hpl_n⟩ := plCurve_at_edge Pn k_n.val k_n.isLt ⟨hαn_ioo.1.le, hαn_ioo.2⟩
      obtain ⟨_, hpl_o⟩ := plCurve_at_edge Po k_o.val k_o.isLt ⟨hαo_ioo.1.le, hαo_ioo.2⟩
      obtain ⟨hpn1, hpn2⟩ := huEdge_new r₁ hr₁
      have hpn_endpts : projXY (Pn.getD k_n.val 0) = ch.getD r₁ (0, 0) ∧
          projXY (Pn.getD ((k_n.val + 1) % Pn.length) 0) = ch.getD (r₁ + 1) (0, 0) := by
        dsimp [Pn]
        have hin_fin : i_n = ⟨i.val, by rw [hU_len]; exact i.isLt⟩ := Fin.ext hin_eq
        subst hin_fin
        simpa only [hkn_eq] using ⟨hpn1, hpn2⟩
      set pt := projXY (plCurve Pn s_n)
      have hpt_comb_n : pt = (1 - α_n) • ch.getD r₁ (0, 0) + α_n • ch.getD (r₁ + 1) (0, 0) := by
        dsimp [pt]; rw [hsn_eq, hpl_n, hpn_endpts.1, hpn_endpts.2]
      have hpt_sr1 : pt ∈ segment ℝ (ch.getD r₁ (0, 0)) (ch.getD (r₁ + 1) (0, 0)) := by
        rw [mem_segment_iff_icc]; exact ⟨α_n, ⟨hαn_ioo.1.le, hαn_ioo.2.le⟩, hpt_comb_n.symm⟩
      have hpt_T2D : pt ∈ T2D := hnew_seg_in_T2D r₁ hr₁ hpt_sr1
      obtain ⟨hko_old_lt, hko_ne_m, ho_st, ho_en⟩ :=
        huEdge_old i_o.val k_o.val hio_lt k_o.isLt ho_old
      obtain ⟨_, hpl_o_old⟩ :=
        plCurve_at_edge (polys₁[i_o.val]'hio_lt) (oldEdgeU i_o.val k_o.val) hko_old_lt
          ⟨hαo_ioo.1.le, hαo_ioo.2⟩
      have hpt_eq_old : projXY (plCurve (polys₁[i_o.val]'hio_lt)
          ((oldEdgeU i_o.val k_o.val : ℝ) + α_o)) = pt := by
        rw [hpl_o_old, ← ho_st, ← ho_en]
        dsimp [Po] at hpl_o
        rw [← hpl_o, ← hso_eq, ← hxy]
      have hdn_eq : dn = ch.getD (r₁ + 1) (0, 0) - ch.getD r₁ (0, 0) := by
        dsimp [dn]
        rw [getElem_eq_getD Pn _ _ 0, getElem_eq_getD Pn _ _ 0, hpn_endpts.1, hpn_endpts.2]
      have hdo_eq : do_vec =
          projXY ((polys₁.getD i_o.val []).getD
            ((oldEdgeU i_o.val k_o.val + 1) % (polys₁.getD i_o.val []).length) 0) -
          projXY ((polys₁.getD i_o.val []).getD (oldEdgeU i_o.val k_o.val) 0) := by
        have h1 : Po[(k_o.val + 1) % Po.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_o.isLt)) =
            (polys₁.getD i_o.val []).getD
              ((oldEdgeU i_o.val k_o.val + 1) % (polys₁.getD i_o.val []).length) 0 := by
          rw [getElem_R3 Po _ _]
          dsimp [Po]
          rw [ho_en, getElem_eq_getD polys₁ i_o.val hio_lt []]
        have h2 : Po[k_o.val]'k_o.isLt =
            (polys₁.getD i_o.val []).getD (oldEdgeU i_o.val k_o.val) 0 := by
          rw [getElem_R3 Po _ _]
          dsimp [Po]
          rw [ho_st, getElem_eq_getD polys₁ i_o.val hio_lt []]
        dsimp [do_vec]
        rw [h1, h2]
      have hChSeg_r1 := hChSegs r₁ (by omega)
      simp only [getElem_eq_getD ch _ _ ((0 : ℝ), (0 : ℝ))] at hChSeg_r1
      have hdet_ne : dn.1 * do_vec.2 - dn.2 * do_vec.1 ≠ 0 := by
        change det2D dn do_vec ≠ 0
        rcases old_open_inter_T2D i_o.val (oldEdgeU i_o.val k_o.val) hio_lt hko_old_lt hko_ne_m
          hαo_ioo (hpt_eq_old.symm ▸ hpt_T2D) with ⟨heq1, hpt_E1⟩ | ⟨heq2, hpt_E2⟩
        · rcases Prod.mk.inj heq1 with ⟨hc_eq, hk_eq⟩
          rw [hpt_eq_old] at hpt_E1
          have hdo_e1 : do_vec = e₁.2 - e₁.1 := by
            rw [hdo_eq, hk_eq, hc_eq]
          rw [hdn_eq, hdo_e1]
          exact hChSeg_r1.2.1 ⟨pt, hpt_sr1, hpt_E1⟩
        · rcases Prod.mk.inj heq2 with ⟨hc_eq, hk_eq⟩
          rw [hpt_eq_old] at hpt_E2
          have hdo_e2 : do_vec = e₂.2 - e₂.1 := by
            rw [hdo_eq, hk_eq, hc_eq]
          rw [hdn_eq, hdo_e2]
          exact hChSeg_r1.2.2 ⟨pt, hpt_sr1, hpt_E2⟩
      refine ⟨hdet_ne, ?_⟩
      intro i₃ s₃ hs₃ hxy₃
      have hi₃_pos : 0 < (U[i₃.val]'i₃.isLt).length := by
        have h3 : 3 ≤ (U[i₃.val]'i₃.isLt).length :=
          (hEmbU.2.1 (U[i₃.val]'i₃.isLt) (List.getElem_mem i₃.isLt)).1
        omega
      obtain ⟨k₃, α₃, hk₃_lt, hα₃_ico, rfl, hpl₃⟩ :=
        plCurve_decomp (U[i₃.val]'i₃.isLt) hi₃_pos s₃ hs₃
      have hα₃_pos : 0 < α₃ := by
        refine lt_of_le_of_ne hα₃_ico.1 (fun h0 => ?_)
        subst h0
        simp only [add_zero, sub_zero, one_smul, zero_smul] at hpl₃ hxy₃ ⊢
        have hv_eq : projXY ((U[i₃.val]'i₃.isLt)[k₃]'hk₃_lt) = projXY (plCurve Pn s_n) := by
          rw [getElem_R3 _ k₃ hk₃_lt, ← hpl₃, hxy₃]
        have hs_in_ico : s_n ∈ Set.Ico (0 : ℝ) (Pn.length : ℝ) := by
          have hkn1 : (k_n.val : ℝ) + 1 ≤ (Pn.length : ℝ) := by exact_mod_cast k_n.isLt
          exact ⟨le_trans (Nat.cast_nonneg _) hsn.1.le, lt_of_lt_of_le hsn.2 hkn1⟩
        obtain ⟨_, hsn_nat⟩ := hVertAvoidU i₃ ⟨k₃, hk₃_lt⟩ i_n s_n hs_in_ico hv_eq
        have h_eq_k3 : (k_n.val : ℝ) + α_n = (k₃ : ℝ) + 0 := by
          dsimp only at hsn_nat; linarith [hsn_eq, hsn_nat]
        have h0' : α_n = 0 :=
          (nat_add_ico_inj k_n.val k₃ ⟨hαn_ioo.1.le, hαn_ioo.2⟩ ⟨le_rfl, zero_lt_one⟩ h_eq_k3).2
        linarith [hαn_ioo.1]
      have hα₃_ioo : α₃ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα₃_pos, hα₃_ico.2⟩
      by_cases h3_new : isNewU i₃.val k₃
      · left
        rcases h3_new with ⟨hi₃_eq, hm_le_k3, hk3_ms⟩
        let r₃ := k₃ - m
        have hr₃ : r₃ < s := by dsimp [r₃]; omega
        have hk₃_eq : k₃ = m + r₃ := by dsimp [r₃]; omega
        obtain ⟨hp3_1, hp3_2⟩ := huEdge_new r₃ hr₃
        have hcomb3 : (1 - α₃) • ch.getD r₃ (0, 0) + α₃ • ch.getD (r₃ + 1) (0, 0) =
            (1 - α_n) • ch.getD r₁ (0, 0) + α_n • ch.getD (r₁ + 1) (0, 0) := by
          have hpl3' : projXY (plCurve (U[i₃.val]'i₃.isLt) ((k₃ : ℝ) + α₃)) =
              (1 - α₃) • ch.getD r₃ (0, 0) + α₃ • ch.getD (r₃ + 1) (0, 0) := by
            have hi₃_fin : i₃ = ⟨i.val, by rw [hU_len]; exact i.isLt⟩ := Fin.ext hi₃_eq
            subst hi₃_fin
            simpa only [hk₃_eq, hp3_1, hp3_2] using hpl₃
          rw [← hpl3', hxy₃, hpt_comb_n]
        obtain ⟨hr_eq, hα_eq⟩ := no_new_new_cross r₃ r₁ hr₃ hr₁ hα₃_ioo hαn_ioo hcomb3
        have hk_eq : k₃ = k_n.val := by omega
        exact ⟨Fin.ext (hi₃_eq.trans hin_eq.symm), by rw [hsn_eq, hk_eq, hα_eq]⟩
      · right
        have hi₃_lt : i₃.val < polys₁.length := by rw [← hU_len]; exact i₃.isLt
        obtain ⟨hk3_old_lt, hk3_ne_m, h3_st, h3_en⟩ :=
          huEdge_old i₃.val k₃ hi₃_lt hk₃_lt h3_new
        obtain ⟨_, hpl₃_old⟩ :=
          plCurve_at_edge (polys₁[i₃.val]'hi₃_lt) (oldEdgeU i₃.val k₃) hk3_old_lt
            ⟨hα₃_ioo.1.le, hα₃_ioo.2⟩
        have hpt_eq_old3 : projXY (plCurve (polys₁[i₃.val]'hi₃_lt)
            ((oldEdgeU i₃.val k₃ : ℝ) + α₃)) = pt := by
          rw [hpl₃_old, ← h3_st, ← h3_en, ← hpl₃, hxy₃]
        have h2_hit := old_open_inter_T2D i_o.val (oldEdgeU i_o.val k_o.val) hio_lt
          hko_old_lt hko_ne_m hαo_ioo (hpt_eq_old.symm ▸ hpt_T2D)
        have h3_hit := old_open_inter_T2D i₃.val (oldEdgeU i₃.val k₃) hi₃_lt
          hk3_old_lt hk3_ne_m hα₃_ioo (hpt_eq_old3.symm ▸ hpt_T2D)
        have heq_old_pair : (i₃.val, oldEdgeU i₃.val k₃) = (i_o.val, oldEdgeU i_o.val k_o.val) := by
          rcases h3_hit with ⟨heq3_1, hpt3_E1⟩ | ⟨heq3_2, hpt3_E2⟩ <;>
            rcases h2_hit with ⟨heq2_1, hpt2_E1⟩ | ⟨heq2_2, hpt2_E2⟩
          · exact heq3_1.trans heq2_1.symm
          · rw [hpt_eq_old3] at hpt3_E1
            rw [hpt_eq_old] at hpt2_E2
            exact False.elim (Set.disjoint_left.mp hChSeg_r1.1 hpt_sr1 ⟨hpt3_E1, hpt2_E2⟩)
          · rw [hpt_eq_old3] at hpt3_E2
            rw [hpt_eq_old] at hpt2_E1
            exact False.elim (Set.disjoint_left.mp hChSeg_r1.1 hpt_sr1 ⟨hpt2_E1, hpt3_E2⟩)
          · exact heq3_2.trans heq2_2.symm
        obtain ⟨hi_eq, hk_eq⟩ := holdEdgeU_inj i₃.val k₃ i_o.val k_o.val
          hi₃_lt hio_lt hk₃_lt k_o.isLt h3_new ho_old heq_old_pair
        have hi₃_fin : i₃ = i_o := Fin.ext hi_eq
        subst hi₃_fin
        subst hk_eq
        have hwu : projXY (Po.getD ((k_o.val + 1) % Po.length) 0) ≠ projXY (Po.getD k_o.val 0) := by
          have hnv := hNonVertU Po (List.getElem_mem i₃.isLt) k_o
          simpa only [getElem_eq_getD Po _ _ (0 : R3)] using hnv
        have hcomb_eq : (1 - α₃) • projXY (Po.getD k_o.val 0) +
            α₃ • projXY (Po.getD ((k_o.val + 1) % Po.length) 0) =
            (1 - α_o) • projXY (Po.getD k_o.val 0) +
            α_o • projXY (Po.getD ((k_o.val + 1) % Po.length) 0) := by
          dsimp [Po] at hpl_o ⊢
          rw [← hpl₃, ← hpl_o, ← hso_eq, hxy₃, hxy]
        have hα_eq : α₃ = α_o := same_seg_inj hwu hcomb_eq
        exact ⟨rfl, by rw [hso_eq, hα_eq]⟩

    refine ⟨hEmbU, hNonVertU, hVertAvoidU, ?_⟩
    intro i₁' i₂' k₁' k₂' s₁ hs₁ s₂ hs₂ hne_param hxy
    by_cases h1_new : isNewU i₁'.val k₁'.val
    · by_cases h2_new : isNewU i₂'.val k₂'.val
      · 
        exfalso
        rcases h1_new with ⟨hi₁_eq, hm_le1, hk1_lt⟩
        rcases h2_new with ⟨hi₂_eq, hm_le2, hk2_lt⟩
        let r₁ := k₁'.val - m
        let r₂ := k₂'.val - m
        have hr₁ : r₁ < s := by dsimp [r₁]; omega
        have hr₂ : r₂ < s := by dsimp [r₂]; omega
        have hk₁_eq : k₁'.val = m + r₁ := by dsimp [r₁]; omega
        have hk₂_eq : k₂'.val = m + r₂ := by dsimp [r₂]; omega
        let α₁ := s₁ - (k₁'.val : ℝ)
        let α₂ := s₂ - (k₂'.val : ℝ)
        have hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [α₁]; linarith [hs₁.1], by dsimp [α₁]; linarith [hs₁.2]⟩
        have hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [α₂]; linarith [hs₂.1], by dsimp [α₂]; linarith [hs₂.2]⟩
        have hs₁_eq : s₁ = (k₁'.val : ℝ) + α₁ := by dsimp [α₁]; ring
        have hs₂_eq : s₂ = (k₂'.val : ℝ) + α₂ := by dsimp [α₂]; ring
        obtain ⟨_, hpl₁⟩ := plCurve_at_edge (U[i₁'.val]'i₁'.isLt) k₁'.val k₁'.isLt ⟨hα₁.1.le, hα₁.2⟩
        obtain ⟨_, hpl₂⟩ := plCurve_at_edge (U[i₂'.val]'i₂'.isLt) k₂'.val k₂'.isLt ⟨hα₂.1.le, hα₂.2⟩
        obtain ⟨hp1_1, hp1_2⟩ := huEdge_new r₁ hr₁
        obtain ⟨hp2_1, hp2_2⟩ := huEdge_new r₂ hr₂
        have hcomb1 : projXY (plCurve (U[i₁'.val]'i₁'.isLt) s₁) =
            (1 - α₁) • ch.getD r₁ (0, 0) + α₁ • ch.getD (r₁ + 1) (0, 0) := by
          have hU1_eq : U[i₁'.val]'i₁'.isLt = U[i.val]'(by rw [hU_len]; exact i.isLt) :=
            (hU_fin_i i₁' hi₁_eq).trans hU_i.symm
          have he1 : projXY ((U[i₁'.val]'i₁'.isLt).getD k₁'.val 0) = ch.getD r₁ (0, 0) := by
            rw [congrArg (fun L => projXY (L.getD k₁'.val 0)) hU1_eq, hk₁_eq]; exact hp1_1
          have he2 : projXY ((U[i₁'.val]'i₁'.isLt).getD
              ((k₁'.val + 1) % (U[i₁'.val]'i₁'.isLt).length) 0) = ch.getD (r₁ + 1) (0, 0) := by
            rw [congrArg (fun L => projXY (L.getD ((k₁'.val + 1) % L.length) 0)) hU1_eq, hk₁_eq]
            exact hp1_2
          rw [hs₁_eq, hpl₁, he1, he2]
        have hcomb2 : projXY (plCurve (U[i₂'.val]'i₂'.isLt) s₂) =
            (1 - α₂) • ch.getD r₂ (0, 0) + α₂ • ch.getD (r₂ + 1) (0, 0) := by
          have hU2_eq : U[i₂'.val]'i₂'.isLt = U[i.val]'(by rw [hU_len]; exact i.isLt) :=
            (hU_fin_i i₂' hi₂_eq).trans hU_i.symm
          have he1 : projXY ((U[i₂'.val]'i₂'.isLt).getD k₂'.val 0) = ch.getD r₂ (0, 0) := by
            rw [congrArg (fun L => projXY (L.getD k₂'.val 0)) hU2_eq, hk₂_eq]; exact hp2_1
          have he2 : projXY ((U[i₂'.val]'i₂'.isLt).getD
              ((k₂'.val + 1) % (U[i₂'.val]'i₂'.isLt).length) 0) = ch.getD (r₂ + 1) (0, 0) := by
            rw [congrArg (fun L => projXY (L.getD ((k₂'.val + 1) % L.length) 0)) hU2_eq, hk₂_eq]
            exact hp2_2
          rw [hs₂_eq, hpl₂, he1, he2]
        obtain ⟨hr_eq, hα_eq⟩ :=
          no_new_new_cross r₁ r₂ hr₁ hr₂ hα₁ hα₂ (hcomb1.symm.trans (hxy.trans hcomb2))
        have hk_eq : k₁'.val = k₂'.val := by omega
        exact hne_param (Prod.ext (hi₁_eq.trans hi₂_eq.symm) (by rw [hs₁_eq, hs₂_eq, hk_eq, hα_eq]))
      · exact hTrans_new_old i₁' i₂' k₁' k₂' s₁ s₂ hs₁ hs₂ h1_new h2_new hxy
    · by_cases h2_new : isNewU i₂'.val k₂'.val
      · obtain ⟨hdet_rev, h3_rev⟩ :=
          hTrans_new_old i₂' i₁' k₂' k₁' s₂ s₁ hs₂ hs₁ h2_new h1_new hxy.symm
        try dsimp only at hdet_rev ⊢
        refine ⟨?_, ?_⟩
        · intro hzero
          apply hdet_rev
          linarith
        · intro i₃ s₃ hs₃ hxy₃
          exact Or.symm (h3_rev i₃ s₃ hs₃ (hxy₃.trans hxy))
      · 
        have hi₁_lt : i₁'.val < polys₁.length := by rw [← hU_len]; exact i₁'.isLt
        have hi₂_lt : i₂'.val < polys₁.length := by rw [← hU_len]; exact i₂'.isLt
        obtain ⟨hk1_old_lt, hk1_ne_m, h1_st, h1_en⟩ :=
          huEdge_old i₁'.val k₁'.val hi₁_lt k₁'.isLt h1_new
        obtain ⟨hk2_old_lt, hk2_ne_m, h2_st, h2_en⟩ :=
          huEdge_old i₂'.val k₂'.val hi₂_lt k₂'.isLt h2_new
        let α₁ := s₁ - (k₁'.val : ℝ)
        let α₂ := s₂ - (k₂'.val : ℝ)
        have hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [α₁]; linarith [hs₁.1], by dsimp [α₁]; linarith [hs₁.2]⟩
        have hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [α₂]; linarith [hs₂.1], by dsimp [α₂]; linarith [hs₂.2]⟩
        have hs₁_eq : s₁ = (k₁'.val : ℝ) + α₁ := by dsimp [α₁]; ring
        have hs₂_eq : s₂ = (k₂'.val : ℝ) + α₂ := by dsimp [α₂]; ring
        obtain ⟨_, hpl₁⟩ := plCurve_at_edge (U[i₁'.val]'i₁'.isLt) k₁'.val k₁'.isLt ⟨hα₁.1.le, hα₁.2⟩
        obtain ⟨_, hpl₂⟩ := plCurve_at_edge (U[i₂'.val]'i₂'.isLt) k₂'.val k₂'.isLt ⟨hα₂.1.le, hα₂.2⟩
        obtain ⟨_, hpl₁_old⟩ :=
          plCurve_at_edge (polys₁[i₁'.val]'hi₁_lt) (oldEdgeU i₁'.val k₁'.val) hk1_old_lt
            ⟨hα₁.1.le, hα₁.2⟩
        obtain ⟨_, hpl₂_old⟩ :=
          plCurve_at_edge (polys₁[i₂'.val]'hi₂_lt) (oldEdgeU i₂'.val k₂'.val) hk2_old_lt
            ⟨hα₂.1.le, hα₂.2⟩
        let s₁_old : ℝ := (oldEdgeU i₁'.val k₁'.val : ℝ) + α₁
        let s₂_old : ℝ := (oldEdgeU i₂'.val k₂'.val : ℝ) + α₂
        have hs₁_old_ioo : s₁_old ∈ Set.Ioo (oldEdgeU i₁'.val k₁'.val : ℝ)
            ((oldEdgeU i₁'.val k₁'.val : ℝ) + 1) :=
          ⟨by dsimp [s₁_old]; linarith [hα₁.1], by dsimp [s₁_old]; linarith [hα₁.2]⟩
        have hs₂_old_ioo : s₂_old ∈ Set.Ioo (oldEdgeU i₂'.val k₂'.val : ℝ)
            ((oldEdgeU i₂'.val k₂'.val : ℝ) + 1) :=
          ⟨by dsimp [s₂_old]; linarith [hα₂.1], by dsimp [s₂_old]; linarith [hα₂.2]⟩
        have hne_old_edges : (i₁'.val, oldEdgeU i₁'.val k₁'.val) ≠
            (i₂'.val, oldEdgeU i₂'.val k₂'.val) := by
          intro heq_p
          obtain ⟨hi_eq, hk_eq⟩ := holdEdgeU_inj i₁'.val k₁'.val i₂'.val k₂'.val
            hi₁_lt hi₂_lt k₁'.isLt k₂'.isLt h1_new h2_new heq_p
          have hi_fin : i₁' = i₂' := Fin.ext hi_eq
          subst hi_fin
          have hk_fin : k₁' = k₂' := Fin.ext hk_eq
          subst hk_fin
          have hwu : projXY ((U[i₁'.val]'i₁'.isLt).getD
              ((k₁'.val + 1) % (U[i₁'.val]'i₁'.isLt).length) 0) ≠
              projXY ((U[i₁'.val]'i₁'.isLt).getD k₁'.val 0) := by
            have hnv := hNonVertU (U[i₁'.val]'i₁'.isLt) (List.getElem_mem i₁'.isLt) k₁'
            simpa only [getElem_R3] using hnv
          have hα_eq : α₁ = α₂ := same_seg_inj hwu (by rw [← hpl₁, ← hpl₂, ← hs₁_eq, ← hs₂_eq, hxy])
          exact hne_param (Prod.ext rfl (by rw [hs₁_eq, hs₂_eq, hα_eq]))
        have hne_old_param : (i₁'.val, s₁_old) ≠ (i₂'.val, s₂_old) := by
          intro heq
          rcases Prod.mk.inj heq with ⟨hi_eq, hs_eq⟩
          obtain ⟨hk_eq, _⟩ := nat_add_ico_inj _ _ ⟨hα₁.1.le, hα₁.2⟩ ⟨hα₂.1.le, hα₂.2⟩ hs_eq
          exact hne_old_edges (Prod.ext hi_eq hk_eq)
        have hpt1_eq : projXY (plCurve (polys₁[i₁'.val]'hi₁_lt) s₁_old) =
            projXY (plCurve (U[i₁'.val]'i₁'.isLt) s₁) := by
          dsimp [s₁_old]; rw [hpl₁_old, ← h1_st, ← h1_en, ← hpl₁, ← hs₁_eq]
        have hpt2_eq : projXY (plCurve (polys₁[i₂'.val]'hi₂_lt) s₂_old) =
            projXY (plCurve (U[i₂'.val]'i₂'.isLt) s₂) := by
          dsimp [s₂_old]; rw [hpl₂_old, ← h2_st, ← h2_en, ← hpl₂, ← hs₂_eq]
        obtain ⟨hdet_old, h3_old⟩ := hReg₁.2.2.2
          ⟨i₁'.val, hi₁_lt⟩ ⟨i₂'.val, hi₂_lt⟩
          ⟨oldEdgeU i₁'.val k₁'.val, hk1_old_lt⟩ ⟨oldEdgeU i₂'.val k₂'.val, hk2_old_lt⟩
          s₁_old hs₁_old_ioo s₂_old hs₂_old_ioo hne_old_param
          (hpt1_eq.trans (hxy.trans hpt2_eq.symm))
        try dsimp only at hdet_old ⊢
        refine ⟨?_, ?_⟩
        · dsimp only [U] at h1_st h1_en h2_st h2_en
          simpa only [getElem_R3, h1_st, h1_en, h2_st, h2_en] using hdet_old
        · intro i₃ s₃ hs₃ hxy₃
          have hi₃_pos : 0 < (U[i₃.val]'i₃.isLt).length := by
            have h3 : 3 ≤ (U[i₃.val]'i₃.isLt).length :=
              (hEmbU.2.1 (U[i₃.val]'i₃.isLt) (List.getElem_mem i₃.isLt)).1
            omega
          obtain ⟨k₃, α₃, hk₃_lt, hα₃_ico, rfl, hpl₃⟩ :=
            plCurve_decomp (U[i₃.val]'i₃.isLt) hi₃_pos s₃ hs₃
          have hα₃_pos : 0 < α₃ := by
            refine lt_of_le_of_ne hα₃_ico.1 (fun h0 => ?_)
            subst h0
            simp only [add_zero] at hxy₃
            have hv_eq : projXY ((U[i₃.val]'i₃.isLt)[k₃]'hk₃_lt) =
                projXY (plCurve (U[i₁'.val]'i₁'.isLt) s₁) := by
              simp only [add_zero, sub_zero, one_smul, zero_smul] at hpl₃
              rw [getElem_R3 _ k₃ hk₃_lt, ← hpl₃, hxy₃]
            have hs₁_ico : s₁ ∈ Set.Ico (0 : ℝ) ((U[i₁'.val]'i₁'.isLt).length : ℝ) := by
              have hkn1 : (k₁'.val : ℝ) + 1 ≤ ((U[i₁'.val]'i₁'.isLt).length : ℝ) := by
                exact_mod_cast k₁'.isLt
              exact ⟨le_trans (Nat.cast_nonneg _) hs₁.1.le, lt_of_lt_of_le hs₁.2 hkn1⟩
            obtain ⟨_, hs₁_nat⟩ := hVertAvoidU i₃ ⟨k₃, hk₃_lt⟩ i₁' s₁ hs₁_ico hv_eq
            have h_eq_k3 : (k₁'.val : ℝ) + α₁ = (k₃ : ℝ) + 0 := by
              dsimp only at hs₁_nat; linarith [hs₁_eq, hs₁_nat]
            have h0' : α₁ = 0 :=
              (nat_add_ico_inj k₁'.val k₃ ⟨hα₁.1.le, hα₁.2⟩ ⟨le_rfl, zero_lt_one⟩ h_eq_k3).2
            linarith [hα₁.1]
          have hα₃_ioo : α₃ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα₃_pos, hα₃_ico.2⟩
          by_cases h3_new : isNewU i₃.val k₃
          · 
            exfalso
            rcases h3_new with ⟨hi₃_eq, hm_le_k3, hk3_ms⟩
            let r₃ := k₃ - m
            have hr₃ : r₃ < s := by dsimp [r₃]; omega
            have hk₃_eq : k₃ = m + r₃ := by dsimp [r₃]; omega
            obtain ⟨hp3_1, hp3_2⟩ := huEdge_new r₃ hr₃
            have hU3_eq : U[i₃.val]'i₃.isLt = U[i.val]'(by rw [hU_len]; exact i.isLt) :=
              (hU_fin_i i₃ hi₃_eq).trans hU_i.symm
            set pt := projXY (plCurve (U[i₁'.val]'i₁'.isLt) s₁)
            have hpt_sr3 : pt ∈ segment ℝ (ch.getD r₃ (0, 0)) (ch.getD (r₃ + 1) (0, 0)) := by
              rw [mem_segment_iff_icc]
              refine ⟨α₃, ⟨hα₃_ioo.1.le, hα₃_ioo.2.le⟩, ?_⟩
              have hpl3' : projXY (plCurve (U[i₃.val]'i₃.isLt) ((k₃ : ℝ) + α₃)) =
                  (1 - α₃) • ch.getD r₃ (0, 0) + α₃ • ch.getD (r₃ + 1) (0, 0) := by
                rw [hpl₃, hU3_eq, hk₃_eq, hp3_1, hp3_2]
              rw [← hpl3', hxy₃]
            have hpt_T2D : pt ∈ T2D := hnew_seg_in_T2D r₃ hr₃ hpt_sr3
            have h1_hit := old_open_inter_T2D i₁'.val (oldEdgeU i₁'.val k₁'.val) hi₁_lt
              hk1_old_lt hk1_ne_m hα₁ (hpt1_eq.symm ▸ hpt_T2D)
            have h2_hit := old_open_inter_T2D i₂'.val (oldEdgeU i₂'.val k₂'.val) hi₂_lt
              hk2_old_lt hk2_ne_m hα₂ ((hpt2_eq.trans hxy.symm).symm ▸ hpt_T2D)
            have hChSeg_r3 := (hChSegs r₃ (by omega)).1
            simp only [getElem_eq_getD ch _ _ ((0 : ℝ), (0 : ℝ))] at hChSeg_r3
            rcases h1_hit with ⟨heq1_1, hpt1_E1⟩ | ⟨heq1_2, hpt1_E2⟩ <;>
              rcases h2_hit with ⟨heq2_1, hpt2_E1⟩ | ⟨heq2_2, hpt2_E2⟩
            · exact hne_old_edges (heq1_1.trans heq2_1.symm)
            · rw [hpt1_eq] at hpt1_E1
              rw [hpt2_eq, ← hxy] at hpt2_E2
              exact Set.disjoint_left.mp hChSeg_r3 hpt_sr3 ⟨hpt1_E1, hpt2_E2⟩
            · rw [hpt1_eq] at hpt1_E2
              rw [hpt2_eq, ← hxy] at hpt2_E1
              exact Set.disjoint_left.mp hChSeg_r3 hpt_sr3 ⟨hpt2_E1, hpt1_E2⟩
            · exact hne_old_edges (heq1_2.trans heq2_2.symm)
          · have hi₃_lt : i₃.val < polys₁.length := by rw [← hU_len]; exact i₃.isLt
            obtain ⟨hk3_old_lt, _, h3_st, h3_en⟩ :=
              huEdge_old i₃.val k₃ hi₃_lt hk₃_lt h3_new
            obtain ⟨hs₃_old_ico, hpl₃_old⟩ :=
              plCurve_at_edge (polys₁[i₃.val]'hi₃_lt) (oldEdgeU i₃.val k₃) hk3_old_lt
                ⟨hα₃_ioo.1.le, hα₃_ioo.2⟩
            have hxy₃_old : projXY (plCurve (polys₁[i₃.val]'hi₃_lt)
                ((oldEdgeU i₃.val k₃ : ℝ) + α₃)) =
                projXY (plCurve (polys₁[i₁'.val]'hi₁_lt) s₁_old) := by
              rw [hpl₃_old, ← h3_st, ← h3_en, ← hpl₃, hxy₃, hpt1_eq]
            rcases h3_old ⟨i₃.val, hi₃_lt⟩ _ hs₃_old_ico hxy₃_old with
              ⟨hi_eq1, hs_eq1⟩ | ⟨hi_eq2, hs_eq2⟩
            · left
              have hi_val : i₃.val = i₁'.val :=
                congrArg (fun x : Fin polys₁.length => x.val) hi_eq1
              obtain ⟨hk_old_eq, hα_eq⟩ :=
                nat_add_ico_inj _ _ ⟨hα₃_ioo.1.le, hα₃_ioo.2⟩ ⟨hα₁.1.le, hα₁.2⟩ hs_eq1
              obtain ⟨_, hk_eq⟩ := holdEdgeU_inj i₃.val k₃ i₁'.val k₁'.val
                hi₃_lt hi₁_lt hk₃_lt k₁'.isLt h3_new h1_new (Prod.ext hi_val hk_old_eq)
              exact ⟨Fin.ext hi_val, by rw [hs₁_eq, hk_eq, hα_eq]⟩
            · right
              have hi_val : i₃.val = i₂'.val :=
                congrArg (fun x : Fin polys₁.length => x.val) hi_eq2
              obtain ⟨hk_old_eq, hα_eq⟩ :=
                nat_add_ico_inj _ _ ⟨hα₃_ioo.1.le, hα₃_ioo.2⟩ ⟨hα₂.1.le, hα₂.2⟩ hs_eq2
              obtain ⟨_, hk_eq⟩ := holdEdgeU_inj i₃.val k₃ i₂'.val k₂'.val
                hi₃_lt hi₂_lt hk₃_lt k₂'.isLt h3_new h2_new (Prod.ext hi_val hk_old_eq)
              exact ⟨Fin.ext hi_val, by rw [hs₂_eq, hk_eq, hα_eq]⟩

  
  refine ⟨hLift_ac, hLift_abc, ?_⟩
  intro ch₁ ch₂ ⟨hVal₁, hVal₂, pre, suf, pA, pB, pC, hCh₁_split, hCh₂_split,
    hDet', hChainSegs, hStepGeom⟩

  let U₁ := liftChainLink polys₁ i L₁ A B C L₂ ch₁
  let U₂ := liftChainLink polys₁ i L₁ A B C L₂ ch₂
  have hRegU₁ : IsRegularPolygonalLink U₁ := lift_valid_chain_regular ch₁ hVal₁
  have hRegU₂ : IsRegularPolygonalLink U₂ := lift_valid_chain_regular ch₂ hVal₂

  rcases hVal₁ with ⟨hSimpCh₁, ⟨mid₁, hCh₁_mid, hMid₁⟩, _⟩
  rcases hVal₂ with ⟨_, ⟨mid₂, hCh₂_mid, hMid₂⟩, _⟩

  have hch₂_mem_T2D : ∀ v ∈ ch₂, v ∈ T2D := by
    intro v hv
    rw [hCh₂_mid] at hv
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with (rfl | hv_m) | rfl
    · exact ha_T2D
    · rcases (hMid₂ v hv_m).1 with rfl | hv_int
      · exact hb_T2D
      · exact hv_int.1
    · exact hc_T2D

  have hpA_T2D : pA ∈ T2D := hch₂_mem_T2D pA (by rw [hCh₂_split]; simp)
  have hpB_T2D : pB ∈ T2D := hch₂_mem_T2D pB (by rw [hCh₂_split]; simp)
  have hpC_T2D : pC ∈ T2D := hch₂_mem_T2D pC (by rw [hCh₂_split]; simp)

  let T' : Set (ℝ × ℝ) := triHull2D (pA, pB, pC)
  have hT'_sub_T2D : T' ⊆ T2D := by
    dsimp [T', T2D, triHull2D]
    apply convexHull_min _ (convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)))
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact hpA_T2D
    · exact hpB_T2D
    · exact hpC_T2D

  let P_A : R3 := Φ pA
  let P_B : R3 := Φ pB
  let P_C : R3 := Φ pC
  let T3D' : Set R3 := convexHull ℝ ({P_A, P_B, P_C} : Set R3)
  have hproj_PA : projXY P_A = pA := hproj pA
  have hproj_PB : projXY P_B = pB := hproj pB
  have hproj_PC : projXY P_C = pC := hproj pC
  have hlift_T' : Φ '' T' = T3D' := lift_triHull pA pB pC
  have hT3D'_sub_T3D : T3D' ⊆ T3D := by
    rw [← hlift_T', ← lift_T2D]
    exact Set.image_mono hT'_sub_T2D

  let L₁' : List R3 := L₁ ++ pre.map Φ
  let L₂' : List R3 := suf.map Φ ++ L₂
  let m' : ℕ := L₁'.length
  have hm'_eq : m' = m + pre.length := by dsimp [m', L₁', m]; simp
  have hm'1 : 1 ≤ m' := by omega
  have hU₁_len : U₁.length = polys₁.length := List.length_set
  have hU₂_len : U₂.length = polys₁.length := List.length_set
  let i₁ : Fin U₁.length := ⟨i.val, by rw [hU₁_len]; exact i.isLt⟩

  let d₁ : ℕ := mid₁.length
  have hd₁_def : d₁ = mid₁.length := rfl
  let s₁ : ℕ := d₁ + 1
  have hs₁_def : s₁ = d₁ + 1 := rfl
  let P_new₁ : List R3 := L₁ ++ ch₁.map Φ ++ L₂
  let oldK₁ : ℕ → ℕ := fun k => if k < m then k else k - d₁
  obtain ⟨hlen_ch₁, hlen_new₁, hlen_new_old₁, hch₁_0, hch₁_s, _,
    hPnew₁_lt, hPnew₁_ch, hPnew₁_gt, holdK₁_props, holdK₁_inj, _⟩ :=
    chain_indexing ch₁ mid₁ P_new₁ d₁ s₁ oldK₁ hCh₁_mid hd₁_def hs₁_def rfl (fun _ => rfl)

  have hlen_ch₁_split : ch₁.length = pre.length + 2 + suf.length := by
    rw [hCh₁_split]; simp; omega
  have hd₁_eq : d₁ = pre.length + suf.length := by omega
  have hs₁_eq : s₁ = pre.length + 1 + suf.length := by omega

  have hU₁_i : U₁[i₁.val]'i₁.isLt = P_new₁ := by
    dsimp [U₁, i₁, liftChainLink, P_new₁, Φ]
    exact List.getElem_set_self _
  have hU₁_ne : ∀ (c₀ : ℕ) (hc₀ : c₀ < polys₁.length), c₀ ≠ i.val →
      U₁[c₀]'(by rw [hU₁_len]; exact hc₀) = polys₁[c₀]'hc₀ := by
    intro c₀ hc₀ hne
    dsimp [U₁, liftChainLink]
    exact List.getElem_set_ne (Ne.symm hne) _
  have hU₂_i : U₂[i.val]'(by rw [hU₂_len]; exact i.isLt) = L₁ ++ ch₂.map Φ ++ L₂ := by
    dsimp [U₂, liftChainLink, Φ]
    exact List.getElem_set_self _
  have hU₂_ne : ∀ (c₀ : ℕ) (hc₀ : c₀ < polys₁.length), c₀ ≠ i.val →
      U₂[c₀]'(by rw [hU₂_len]; exact hc₀) = polys₁[c₀]'hc₀ := by
    intro c₀ hc₀ hne
    dsimp [U₂, liftChainLink]
    exact List.getElem_set_ne (Ne.symm hne) _

  have hch₁_pre : ch₁.getD pre.length (0, 0) = pA := by
    rw [← getElem_eq_getD ch₁ pre.length (by omega) (0, 0)]
    have hge : pre.length ≤ pre.length := le_refl _
    simp only [hCh₁_split, List.append_assoc, List.cons_append, List.nil_append,
      List.getElem_append_right hge, Nat.sub_self, List.getElem_cons_zero]

  have hch₁_pre1 : ch₁.getD (pre.length + 1) (0, 0) = pC := by
    rw [← getElem_eq_getD ch₁ (pre.length + 1) (by omega) (0, 0)]
    have hge : pre.length ≤ pre.length + 1 := Nat.le_succ _
    simp only [hCh₁_split, List.append_assoc, List.cons_append, List.nil_append,
      List.getElem_append_right hge, show pre.length + 1 - pre.length = 1 by omega,
      List.getElem_cons_succ, List.getElem_cons_zero]

  have hpre_nil_pA : pre = [] → pA = a := by
    intro hnil
    rw [← hch₁_pre, ← hch₁_0, hnil]
    rfl

  have hsuf_nil_pC : suf = [] → pC = c := by
    intro hnil
    have hs_eq : s₁ = pre.length + 1 := by simp [hs₁_eq, hnil]
    rw [← hch₁_pre1, ← hs_eq, hch₁_s]

  have hCh₁_ne : ∀ r : ℕ, r < s₁ → ch₁.getD r (0, 0) ≠ ch₁.getD (r + 1) (0, 0) := by
    intro r hr
    rw [← getElem_eq_getD ch₁ r (by omega) (0, 0), ← getElem_eq_getD ch₁ (r + 1) (by omega) (0, 0)]
    exact hSimpCh₁.2.1 r (by omega)

  have hChainSegs_getD : ∀ r : ℕ, r < s₁ →
      let sr := segment ℝ (ch₁.getD r (0, 0)) (ch₁.getD (r + 1) (0, 0))
      (r + 1 = pre.length → sr ∩ T' = {pA}) ∧
      (r = pre.length + 1 → sr ∩ T' = {pC}) ∧
      (r + 1 < pre.length → Disjoint sr T') ∧
      (pre.length + 1 < r → Disjoint sr T') := by
    intro r hr
    have h := hChainSegs r (by omega)
    simpa only [getElem_eq_getD ch₁ _ _ ((0 : ℝ), (0 : ℝ))] using h

  have hch₁_vert_out_T' : ∀ r : ℕ, r ≤ s₁ →
      r ≠ pre.length → r ≠ pre.length + 1 → ch₁.getD r (0, 0) ∉ T' := by
    intro r hr hne0 hne1 hv_T'
    by_cases hlt : r < pre.length
    · have hv_sr : ch₁.getD r (0, 0) ∈ segment ℝ (ch₁.getD r (0, 0)) (ch₁.getD (r + 1) (0, 0)) :=
        left_mem_segment ℝ _ _
      by_cases hadj : r + 1 = pre.length
      · have hint := (hChainSegs_getD r (by omega)).1 hadj
        have h_mem : ch₁.getD r (0, 0) ∈ ({pA} : Set (ℝ × ℝ)) := by
          rw [← hint]; exact ⟨hv_sr, hv_T'⟩
        have heq : ch₁.getD r (0, 0) = ch₁.getD (r + 1) (0, 0) := by
          rw [Set.mem_singleton_iff.mp h_mem, ← hch₁_pre, ← hadj]
        exact hCh₁_ne r (by omega) heq
      · exact Set.disjoint_left.mp
          ((hChainSegs_getD r (by omega)).2.2.1 (by omega)) hv_sr hv_T'
    · let j := r - 1
      have hj_ge : pre.length + 1 ≤ j := by dsimp [j]; omega
      have hj_lt : j < s₁ := by dsimp [j]; omega
      have hr_j1 : r = j + 1 := by dsimp [j]; omega
      have hv_sj : ch₁.getD r (0, 0) ∈ segment ℝ (ch₁.getD j (0, 0)) (ch₁.getD (j + 1) (0, 0)) := by
        rw [hr_j1]; exact right_mem_segment ℝ _ _
      by_cases hadj : j = pre.length + 1
      · have hint := (hChainSegs_getD j hj_lt).2.1 hadj
        have h_mem : ch₁.getD r (0, 0) ∈ ({pC} : Set (ℝ × ℝ)) := by
          rw [← hint]; exact ⟨hv_sj, hv_T'⟩
        have heq : ch₁.getD j (0, 0) = ch₁.getD (j + 1) (0, 0) := by
          rw [← hr_j1, Set.mem_singleton_iff.mp h_mem, ← hch₁_pre1, ← hadj]
        exact hCh₁_ne j hj_lt heq
      · exact Set.disjoint_left.mp
          ((hChainSegs_getD j hj_lt).2.2.2 (by omega)) hv_sj hv_T'

  have hInter3D' : plPolyImage (U₁[i₁.val]'i₁.isLt) ∩ T3D' = segment ℝ P_A P_C := by
    rw [hU₁_i, pl_simple_and_edge_union_equiv.1 P_new₁ (by omega)]
    apply Set.Subset.antisymm
    · intro X ⟨hX_edge, hX_T3D'⟩
      unfold plEdgeUnion at hX_edge
      rcases Set.mem_iUnion.mp hX_edge with ⟨idx, hX_seg⟩
      simp only [getElem_eq_getD P_new₁ _ _ (0 : R3)] at hX_seg
      by_cases hnew : m ≤ idx.val ∧ idx.val < m + s₁
      · let r := idx.val - m
        have hr : r < s₁ := by dsimp [r]; omega
        have hidx : idx.val = m + r := by dsimp [r]; omega
        have hmod1 : (idx.val + 1) % P_new₁.length = m + (r + 1) := by
          rw [Nat.mod_eq_of_lt (by omega : idx.val + 1 < P_new₁.length)]; omega
        rw [hmod1, hidx, hPnew₁_ch r (by omega), hPnew₁_ch (r + 1) (by omega),
            ← lift_segment] at hX_seg
        rw [← hlift_T'] at hX_T3D'
        have hX_inter : X ∈ Φ '' (segment ℝ (ch₁.getD r (0, 0)) (ch₁.getD (r + 1) (0, 0)) ∩ T') := by
          rw [Set.image_inter hΦ_inj]; exact ⟨hX_seg, hX_T3D'⟩
        rcases hX_inter with ⟨x2d, ⟨hx_sr, hx_T'⟩, rfl⟩
        by_cases hr_lt : r + 1 < pre.length
        · exact False.elim (Set.disjoint_left.mp ((hChainSegs_getD r hr).2.2.1 hr_lt) hx_sr hx_T')
        · by_cases hr_pre1 : r + 1 = pre.length
          · have hx_eq : x2d = pA := Set.mem_singleton_iff.mp
              (by rw [← (hChainSegs_getD r hr).1 hr_pre1]; exact ⟨hx_sr, hx_T'⟩)
            subst hx_eq
            exact left_mem_segment ℝ P_A P_C
          · by_cases hr_pre : r = pre.length
            · rw [hr_pre, hch₁_pre, hch₁_pre1] at hx_sr
              rw [← lift_segment]
              exact ⟨x2d, hx_sr, rfl⟩
            · by_cases hr_nxt : r = pre.length + 1
              · have hx_eq : x2d = pC := Set.mem_singleton_iff.mp
                  (by rw [← (hChainSegs_getD r hr).2.1 hr_nxt]; exact ⟨hx_sr, hx_T'⟩)
                subst hx_eq
                exact right_mem_segment ℝ P_A P_C
              · exact False.elim (Set.disjoint_left.mp
                  ((hChainSegs_getD r hr).2.2.2 (by omega)) hx_sr hx_T')
      · have h_or : idx.val < m ∨ m + s₁ ≤ idx.val := by omega
        obtain ⟨hk₀_lt, hk₀_ne_m, hst, hend⟩ := holdK₁_props idx.val idx.isLt h_or
        rw [hst, hend] at hX_seg
        have hX_AC : X ∈ segment ℝ A C := by
          rw [← hInter3D_edge]
          exact ⟨hEdgeOld_mem (oldK₁ idx.val) hk₀_lt hX_seg, hT3D'_sub_T3D hX_T3D'⟩
        have hprojX_T' : projXY X ∈ T' := by
          rw [← hlift_T'] at hX_T3D'
          rcases hX_T3D' with ⟨x2d, hx_T', rfl⟩
          rwa [hproj]
        have hOld_adj : ∀ k₀ : ℕ, k₀ < P_old.length →
            segment ℝ (P_old.getD k₀ 0) (P_old.getD ((k₀ + 1) % P_old.length) 0) ∩
              segment ℝ (P_old.getD ((k₀ + 1) % P_old.length) 0)
                (P_old.getD ((k₀ + 2) % P_old.length) 0) ⊆
              {P_old.getD ((k₀ + 1) % P_old.length) 0} := by
          intro k₀ hk₀
          simpa only [getElem_eq_getD P_old _ _ (0 : R3)] using hSimpOld.2.2.1 ⟨k₀, hk₀⟩
        by_cases hk₀_m1 : oldK₁ idx.val = m - 1
        · have hm_mod : (m - 1 + 1) % P_old.length = m := by
            rw [show m - 1 + 1 = m by omega]; exact Nat.mod_eq_of_lt (by omega)
          have hm2_eq : m - 1 + 2 = m + 1 := by omega
          have hX_A : X = A := by
            have h_in : X ∈
                segment ℝ (P_old.getD (m - 1) 0) (P_old.getD ((m - 1 + 1) % P_old.length) 0) ∩
                segment ℝ (P_old.getD ((m - 1 + 1) % P_old.length) 0)
                  (P_old.getD ((m - 1 + 2) % P_old.length) 0) := by
              refine ⟨by rwa [← hk₀_m1], ?_⟩
              rw [hm_mod, hm2_eq, hEdgeOld_m]
              exact hX_AC
            have h_sub := hOld_adj (m - 1) (by omega) h_in
            rw [hm_mod, hPold_m, Set.mem_singleton_iff] at h_sub
            exact h_sub
          have ha_in_T' : a ∈ T' := by dsimp [a]; rwa [← hX_A]
          have hpre_nil : pre = [] := by
            by_contra hne
            have hpos : 0 < pre.length := List.length_pos_of_ne_nil hne
            exact hch₁_vert_out_T' 0 (Nat.zero_le s₁) (by omega) (by omega) (by rwa [hch₁_0])
          have hpA_a : pA = a := hpre_nil_pA hpre_nil
          have hPA_A : P_A = A := by dsimp [P_A]; rw [hpA_a, hΦa]
          rw [hX_A, ← hPA_A]
          exact left_mem_segment ℝ P_A P_C
        · by_cases hk₀_mp1 : oldK₁ idx.val = m + 1
          · have hm1_mod : (m + 1) % P_old.length = m + 1 := Nat.mod_eq_of_lt (by omega)
            have hX_C : X = C := by
              have h_in : X ∈
                  segment ℝ (P_old.getD m 0) (P_old.getD ((m + 1) % P_old.length) 0) ∩
                  segment ℝ (P_old.getD ((m + 1) % P_old.length) 0)
                    (P_old.getD ((m + 2) % P_old.length) 0) := by
                refine ⟨by rwa [hEdgeOld_m], ?_⟩
                rw [hm1_mod]
                have hX_seg' := hX_seg
                rw [hk₀_mp1] at hX_seg'
                exact hX_seg'
              have h_sub := hOld_adj m (by omega) h_in
              rw [hm1_mod, hPold_m1, Set.mem_singleton_iff] at h_sub
              exact h_sub
            have hc_in_T' : c ∈ T' := by dsimp [c]; rwa [← hX_C]
            have hsuf_nil : suf = [] := by
              by_contra hne
              have hpos : 0 < suf.length := List.length_pos_of_ne_nil hne
              exact hch₁_vert_out_T' s₁ (le_refl s₁) (by omega) (by omega) (by rwa [hch₁_s])
            have hpC_c : pC = c := hsuf_nil_pC hsuf_nil
            have hPC_C : P_C = C := by dsimp [P_C]; rw [hpC_c, hΦc]
            rw [hX_C, ← hPC_C]
            exact right_mem_segment ℝ P_A P_C
          · exfalso
            have hn1 : (oldK₁ idx.val + 1) % P_old.length ≠ m := by
              by_cases hlt_len : oldK₁ idx.val + 1 < P_old.length
              · rw [Nat.mod_eq_of_lt hlt_len]; omega
              · rw [show oldK₁ idx.val + 1 = P_old.length by omega, Nat.mod_self]; omega
            have hn2 : (m + 1) % P_old.length ≠ oldK₁ idx.val := by
              rw [Nat.mod_eq_of_lt (by omega : m + 1 < P_old.length)]; omega
            have h_disj := hSimpOld.2.2.2 ⟨oldK₁ idx.val, hk₀_lt⟩ ⟨m, by omega⟩ hk₀_ne_m hn1 hn2
            simp only [getElem_eq_getD P_old _ _ (0 : R3)] at h_disj
            rw [hEdgeOld_m] at h_disj
            exact Set.disjoint_left.mp h_disj hX_seg hX_AC
    · intro X hX_seg
      have hPA_mem : P_A ∈ T3D' := subset_convexHull ℝ ({P_A, P_B, P_C} : Set R3) (by simp)
      have hPC_mem : P_C ∈ T3D' := subset_convexHull ℝ ({P_A, P_B, P_C} : Set R3) (by simp)
      refine ⟨?_, (convex_convexHull ℝ ({P_A, P_B, P_C} : Set R3)).segment_subset hPA_mem hPC_mem hX_seg⟩
      unfold plEdgeUnion
      rw [Set.mem_iUnion]
      refine ⟨⟨m + pre.length, by omega⟩, ?_⟩
      simp only [getElem_eq_getD P_new₁ _ _ (0 : R3)]
      have hmod : (m + pre.length + 1) % P_new₁.length = m + (pre.length + 1) := by
        rw [Nat.mod_eq_of_lt (by omega : m + pre.length + 1 < P_new₁.length)]; omega
      rw [hmod, hPnew₁_ch pre.length (by omega), hPnew₁_ch (pre.length + 1) (by omega),
          hch₁_pre, hch₁_pre1]
      exact hX_seg

  have hComU : CommonTriRegular U₁ U₂ i₁ L₁' P_A P_B P_C L₂' := by
    have hlenU : U₁.length = U₂.length := hU₁_len.trans hU₂_len.symm
    refine ⟨hRegU₁, hRegU₂, hm'1, ?_, ⟨hlenU, ?_, ?_, ?_⟩, hInter3D', ?_, ?_⟩
    · unfold det2XY
      rw [hproj_PA, hproj_PB, hproj_PC]
      exact hDet'
    · intro j hj_ne
      have hj_lt : j.val < polys₁.length := by rw [← hU₁_len]; exact j.isLt
      have hj_ne_val : j.val ≠ i.val := fun heq => hj_ne (Fin.ext heq)
      exact (hU₁_ne j.val hj_lt hj_ne_val).trans (hU₂_ne j.val hj_lt hj_ne_val).symm
    · rw [hU₁_i]
      dsimp [P_new₁, L₁', L₂', P_A, P_C]
      rw [hCh₁_split]
      simp [List.append_assoc]
    · have hU₂_i' : U₂[i₁.val]'(hlenU ▸ i₁.isLt) = L₁ ++ ch₂.map Φ ++ L₂ := hU₂_i
      rw [hU₂_i']
      dsimp [L₁', L₂', P_A, P_B, P_C]
      rw [hCh₂_split]
      simp [List.append_assoc]
    · intro j hj_ne
      have hj_lt : j.val < polys₁.length := by rw [← hU₁_len]; exact j.isLt
      have hj_ne_val : j.val ≠ i.val := fun heq => hj_ne (Fin.ext heq)
      rw [hU₁_ne j.val hj_lt hj_ne_val]
      exact Disjoint.mono_right hT3D'_sub_T3D
        (hDisj3D ⟨j.val, hj_lt⟩ (fun heq => hj_ne_val (congrArg Fin.val heq)))
    · rintro ⟨cv, hclt⟩
      rw [hproj_PA, hproj_PB, hproj_PC]
      have hc_lt : cv < polys₁.length := by rw [← hU₁_len]; exact hclt
      have h0_eq : (U₁[cv]'hclt).getD 0 0 = (polys₁[cv]'hc_lt).getD 0 0 := by
        by_cases hci : cv = i.val
        · subst hci
          have hU1_eq : U₁[i.val]'hclt = P_new₁ := hU₁_i
          have hP1_eq : polys₁[i.val]'hc_lt = P_old := rfl
          rw [hU1_eq, hP1_eq, hPnew₁_lt 0 (by omega), ← hPold_lt 0 (by omega)]
        · rw [hU₁_ne cv hc_lt hci]
      have h1_eq : (U₁[cv]'hclt).getD 1 0 = (polys₁[cv]'hc_lt).getD 1 0 := by
        by_cases hci : cv = i.val
        · subst hci
          have hU1_eq : U₁[i.val]'hclt = P_new₁ := hU₁_i
          have hP1_eq : polys₁[i.val]'hc_lt = P_old := rfl
          rw [hU1_eq, hP1_eq]
          by_cases hm2 : 1 < m
          · rw [hPnew₁_lt 1 hm2, ← hPold_lt 1 hm2]
          · have hm_eq1 : m = 1 := by omega
            have hnew1 : P_new₁.getD 1 0 = A := by
              have h0' := hPnew₁_ch 0 (Nat.zero_le s₁)
              rw [Nat.add_zero, hm_eq1, hch₁_0, hΦa] at h0'
              exact h0'
            have hold1 : P_old.getD 1 0 = A := by
              rw [← hm_eq1, hPold_m]
            rw [hnew1, hold1]
        · rw [hU₁_ne cv hc_lt hci]
      dsimp only
      rw [h0_eq, h1_eq]
      intro hmem
      exact hMid0 ⟨cv, hc_lt⟩ (hT'_sub_T2D hmem)

  
  have hSegU₁_new : ∀ r : ℕ, r < s₁ →
      polyEdgeSeg2D U₁ i.val (m + r) =
        segment ℝ (ch₁.getD r (0, 0)) (ch₁.getD (r + 1) (0, 0)) := by
    intro r hr
    unfold polyEdgeSeg2D
    have hget : U₁.getD i.val [] = P_new₁ := by
      rw [← getElem_eq_getD U₁ i.val i₁.isLt []]; exact hU₁_i
    have hmod : (m + r + 1) % P_new₁.length = m + (r + 1) := by
      rw [Nat.mod_eq_of_lt (by omega : m + r + 1 < P_new₁.length)]; omega
    dsimp only
    rw [hget, hmod, hPnew₁_ch r (by omega), hPnew₁_ch (r + 1) (by omega), hproj, hproj]

  have hSegU₁_old_i : ∀ k : ℕ, k < P_new₁.length → (k < m ∨ m + s₁ ≤ k) →
      polyEdgeSeg2D U₁ i.val k = polyEdgeSeg2D polys₁ i.val (oldK₁ k) := by
    intro k hk h_or
    unfold polyEdgeSeg2D
    have hgetU : U₁.getD i.val [] = P_new₁ := by
      rw [← getElem_eq_getD U₁ i.val i₁.isLt []]; exact hU₁_i
    have hgetP : polys₁.getD i.val [] = P_old :=
      (getElem_eq_getD polys₁ i.val i.isLt []).symm
    obtain ⟨_, _, hst, hend⟩ := holdK₁_props k hk h_or
    dsimp only
    rw [hgetU, hgetP, hst, hend]

  have hSegU₁_other : ∀ (c₀ k₀ : ℕ), c₀ < polys₁.length → c₀ ≠ i.val →
      polyEdgeSeg2D U₁ c₀ k₀ = polyEdgeSeg2D polys₁ c₀ k₀ := by
    intro c₀ k₀ hc₀ hne
    unfold polyEdgeSeg2D
    have hgetU : U₁.getD c₀ [] = polys₁[c₀]'hc₀ := by
      rw [← getElem_eq_getD U₁ c₀ (by rw [hU₁_len]; exact hc₀) []]
      exact hU₁_ne c₀ hc₀ hne
    have hgetP : polys₁.getD c₀ [] = polys₁[c₀]'hc₀ :=
      (getElem_eq_getD polys₁ c₀ hc₀ []).symm
    dsimp only
    rw [hgetU, hgetP]

  have hPrev' : polyEdgeSeg2D U₁ i₁.val (m' - 1) ∩ T' = {projXY P_A} := by
    rw [hproj_PA]
    change polyEdgeSeg2D U₁ i.val (m' - 1) ∩ T' = {pA}
    by_cases hpre : pre = []
    · have hm'_m : m' = m := by simp [hm'_eq, hpre]
      have hpA_a : pA = a := hpre_nil_pA hpre
      have ho_m1 : oldK₁ (m - 1) = m - 1 := if_pos (by omega)
      rw [hm'_m, hSegU₁_old_i (m - 1) (by omega) (Or.inl (by omega)), ho_m1, hpA_a]
      apply Set.Subset.antisymm
      · intro q ⟨hq1, hq2⟩
        rw [← hPrev]
        exact ⟨hq1, hT'_sub_T2D hq2⟩
      · intro q hq
        rw [Set.mem_singleton_iff] at hq
        subst hq
        have ha_prev : a ∈ polyEdgeSeg2D polys₁ i.val (m - 1) := by
          have ha_in : a ∈ ({a} : Set (ℝ × ℝ)) := Set.mem_singleton a
          rw [← hPrev] at ha_in
          exact ha_in.1
        have ha_T' : a ∈ T' := by
          rw [← hpA_a]; exact subset_convexHull ℝ ({pA, pB, pC} : Set (ℝ × ℝ)) (by simp)
        exact ⟨ha_prev, ha_T'⟩
    · have hpos : 0 < pre.length := List.length_pos_of_ne_nil hpre
      have hm'_sub : m' - 1 = m + (pre.length - 1) := by omega
      rw [hm'_sub, hSegU₁_new (pre.length - 1) (by omega)]
      exact (hChainSegs_getD (pre.length - 1) (by omega)).1 (by omega)

  have hNext' : polyEdgeSeg2D U₁ i₁.val (m' + 1) ∩ T' = {projXY P_C} := by
    rw [hproj_PC]
    change polyEdgeSeg2D U₁ i.val (m' + 1) ∩ T' = {pC}
    by_cases hsuf : suf = []
    · have hpC_c : pC = c := hsuf_nil_pC hsuf
      have hm'_s1 : m' + 1 = m + s₁ := by simp [hm'_eq, hs₁_eq, hsuf]; omega
      have ho_ms1 : oldK₁ (m + s₁) = m + 1 := by dsimp [oldK₁]; split_ifs <;> omega
      rw [hm'_s1, hSegU₁_old_i (m + s₁) (by omega) (Or.inr le_rfl), ho_ms1, hpC_c]
      apply Set.Subset.antisymm
      · intro q ⟨hq1, hq2⟩
        rw [← hNext]
        exact ⟨hq1, hT'_sub_T2D hq2⟩
      · intro q hq
        rw [Set.mem_singleton_iff] at hq
        subst hq
        have hc_next : c ∈ polyEdgeSeg2D polys₁ i.val (m + 1) := by
          have hc_in : c ∈ ({c} : Set (ℝ × ℝ)) := Set.mem_singleton c
          rw [← hNext] at hc_in
          exact hc_in.1
        have hc_T' : c ∈ T' := by
          rw [← hpC_c]; exact subset_convexHull ℝ ({pA, pB, pC} : Set (ℝ × ℝ)) (by simp)
        exact ⟨hc_next, hc_T'⟩
    · have hpos : 0 < suf.length := List.length_pos_of_ne_nil hsuf
      have hm'_add : m' + 1 = m + (pre.length + 1) := by omega
      rw [hm'_add, hSegU₁_new (pre.length + 1) (by omega)]
      exact (hChainSegs_getD (pre.length + 1) (by omega)).2.1 rfl

  have hNoVert' : ∀ c₀ < U₁.length, ∀ k₀ < (U₁.getD c₀ []).length,
      (c₀, k₀) ≠ (i₁.val, m') → (c₀, k₀) ≠ (i₁.val, m' + 1) →
      projXY ((U₁.getD c₀ []).getD k₀ 0) ∉ T' := by
    intro c₀ hc₀_U k₀ hk₀_U hne_m' hne_m'1 hv_T'
    have hc₀ : c₀ < polys₁.length := by rw [← hU₁_len]; exact hc₀_U
    by_cases hci : c₀ = i.val
    · subst hci
      have hgetU : U₁.getD i.val [] = P_new₁ := by
        rw [← getElem_eq_getD U₁ i.val i₁.isLt []]; exact hU₁_i
      have hgetP : polys₁.getD i.val [] = P_old :=
        (getElem_eq_getD polys₁ i.val i.isLt []).symm
      rw [hgetU] at hk₀_U hv_T'
      by_cases hk_lt_m : k₀ < m
      · rw [hPnew₁_lt k₀ hk_lt_m, ← hPold_lt k₀ hk_lt_m, ← hgetP] at hv_T'
        exact hNoVert i.val hc₀ k₀ (by rw [hgetP]; omega)
          (fun h => by have := (Prod.mk.inj h).2; omega)
          (fun h => by have := (Prod.mk.inj h).2; omega)
          (hT'_sub_T2D hv_T')
      · by_cases hk_le_ms : k₀ ≤ m + s₁
        · let r := k₀ - m
          have hr_le : r ≤ s₁ := by dsimp [r]; omega
          have hk_eq : k₀ = m + r := by dsimp [r]; omega
          have hr_ne0 : r ≠ pre.length := fun heq => hne_m' (Prod.ext rfl (by omega))
          have hr_ne1 : r ≠ pre.length + 1 := fun heq => hne_m'1 (Prod.ext rfl (by omega))
          rw [hk_eq, hPnew₁_ch r hr_le, hproj] at hv_T'
          exact hch₁_vert_out_T' r hr_le hr_ne0 hr_ne1 hv_T'
        · let t_v := k₀ - (m + s₁ + 1)
          have htv : t_v < L₂.length := by dsimp [t_v]; omega
          have hk_eq : k₀ = m + s₁ + 1 + t_v := by dsimp [t_v]; omega
          rw [hk_eq, hPnew₁_gt t_v htv, ← hPold_gt t_v htv, ← hgetP] at hv_T'
          exact hNoVert i.val hc₀ (m + 2 + t_v) (by rw [hgetP]; omega)
            (fun h => by have := (Prod.mk.inj h).2; omega)
            (fun h => by have := (Prod.mk.inj h).2; omega)
            (hT'_sub_T2D hv_T')
    · have hget_eq : U₁.getD c₀ [] = polys₁.getD c₀ [] := by
        rw [← getElem_eq_getD U₁ c₀ hc₀_U [], ← getElem_eq_getD polys₁ c₀ hc₀ []]
        exact hU₁_ne c₀ hc₀ hci
      rw [hget_eq] at hk₀_U hv_T'
      exact hNoVert c₀ hc₀ k₀ hk₀_U
        (fun h => hci (Prod.mk.inj h).1)
        (fun h => hci (Prod.mk.inj h).1)
        (hT'_sub_T2D hv_T')

  
  let shiftK : ℕ → ℕ → ℕ := fun c₀ k₀ => if c₀ = i.val ∧ m + 1 < k₀ then k₀ + d₁ else k₀
  have hShift_props : ∀ (c₀ k₀ : ℕ),
      IsNonIncBgEdgeIdx polys₁ i m c₀ k₀ →
      IsNonIncBgEdgeIdx U₁ i₁ m' c₀ (shiftK c₀ k₀) ∧
      polyEdgeSeg2D U₁ c₀ (shiftK c₀ k₀) = polyEdgeSeg2D polys₁ c₀ k₀ := by
    intro c₀ k₀ ⟨hc₀, hk₀, hne_m1, hne_m, hne_m1p⟩
    by_cases hci : c₀ = i.val
    · subst hci
      have hgetU : U₁.getD i.val [] = P_new₁ := by
        rw [← getElem_eq_getD U₁ i.val i₁.isLt []]; exact hU₁_i
      have hgetP : polys₁.getD i.val [] = P_old :=
        (getElem_eq_getD polys₁ i.val i.isLt []).symm
      rw [hgetP] at hk₀
      have hk_split : k₀ < m - 1 ∨ m + 1 < k₀ := by
        by_cases h1 : k₀ < m - 1
        · exact Or.inl h1
        · by_cases h2 : m + 1 < k₀
          · exact Or.inr h2
          · exfalso
            rcases (show k₀ = m - 1 ∨ k₀ = m ∨ k₀ = m + 1 by omega) with h | h | h
            · exact hne_m1 (Prod.ext rfl h)
            · exact hne_m (Prod.ext rfl h)
            · exact hne_m1p (Prod.ext rfl h)
      rcases hk_split with hlt | hgt
      · have hs_eq : shiftK i.val k₀ = k₀ := if_neg (by omega)
        have ho_eq : oldK₁ k₀ = k₀ := if_pos (by omega)
        refine ⟨⟨by rw [hU₁_len]; exact hc₀, by rw [hgetU, hs_eq]; omega,
          fun h => by have := (Prod.mk.inj h).2; omega,
          fun h => by have := (Prod.mk.inj h).2; omega,
          fun h => by have := (Prod.mk.inj h).2; omega⟩, ?_⟩
        rw [hs_eq, hSegU₁_old_i k₀ (by omega) (Or.inl (by omega)), ho_eq]
      · have hs_eq : shiftK i.val k₀ = k₀ + d₁ := if_pos ⟨rfl, hgt⟩
        have ho_eq : oldK₁ (k₀ + d₁) = k₀ := by dsimp [oldK₁]; split_ifs <;> omega
        refine ⟨⟨by rw [hU₁_len]; exact hc₀, by rw [hgetU, hs_eq]; omega,
          fun h => by have := (Prod.mk.inj h).2; omega,
          fun h => by have := (Prod.mk.inj h).2; omega,
          fun h => by have := (Prod.mk.inj h).2; omega⟩, ?_⟩
        rw [hs_eq, hSegU₁_old_i (k₀ + d₁) (by omega) (Or.inr (by omega)), ho_eq]
    · have hs_eq : shiftK c₀ k₀ = k₀ := if_neg (fun h => hci h.1)
      have hget_eq : U₁.getD c₀ [] = polys₁.getD c₀ [] := by
        rw [← getElem_eq_getD U₁ c₀ (by rw [hU₁_len]; exact hc₀) [],
            ← getElem_eq_getD polys₁ c₀ hc₀ []]
        exact hU₁_ne c₀ hc₀ hci
      refine ⟨⟨by rw [hU₁_len]; exact hc₀, by rwa [hget_eq, hs_eq],
        fun h => hci (Prod.mk.inj h).1,
        fun h => hci (Prod.mk.inj h).1,
        fun h => hci (Prod.mk.inj h).1⟩, ?_⟩
      rw [hs_eq, hSegU₁_other c₀ k₀ hc₀ hci]

  let k₁' : ℕ := shiftK c₁ k₁
  let k₂' : ℕ := shiftK c₂ k₂
  obtain ⟨hBg₁', hSeg₁'⟩ := hShift_props c₁ k₁ hBg₁
  obtain ⟨hBg₂', hSeg₂'⟩ := hShift_props c₂ k₂ hBg₂

  have hNePair' : (c₁, k₁') ≠ (c₂, k₂') := by
    intro heq
    rcases Prod.mk.inj heq with ⟨hc_eq, hk_eq⟩
    subst hc_eq
    apply hNePair
    refine Prod.ext rfl ?_
    dsimp [k₁', k₂', shiftK] at hk_eq
    split_ifs at hk_eq with h1 h2 h2
    · omega
    · exfalso
      rcases h1 with ⟨rfl, hgt1⟩
      have hk2_ne1 : k₂ ≠ m - 1 := fun h => hBg₂.2.2.1 (Prod.ext rfl h)
      have hk2_ne2 : k₂ ≠ m := fun h => hBg₂.2.2.2.1 (Prod.ext rfl h)
      have hk2_ne3 : k₂ ≠ m + 1 := fun h => hBg₂.2.2.2.2 (Prod.ext rfl h)
      omega
    · exfalso
      rcases h2 with ⟨rfl, hgt2⟩
      have hk1_ne1 : k₁ ≠ m - 1 := fun h => hBg₁.2.2.1 (Prod.ext rfl h)
      have hk1_ne2 : k₁ ≠ m := fun h => hBg₁.2.2.2.1 (Prod.ext rfl h)
      have hk1_ne3 : k₁ ≠ m + 1 := fun h => hBg₁.2.2.2.2 (Prod.ext rfl h)
      omega
    · exact hk_eq

  have hCover' : ∀ c₀' k₀' : ℕ,
      IsNonIncBgEdgeIdx U₁ i₁ m' c₀' k₀' →
      (polyEdgeSeg2D U₁ c₀' k₀' ∩ T').Nonempty →
      (c₀', k₀') = (c₁, k₁') ∨ (c₀', k₀') = (c₂, k₂') := by
    intro c₀' k₀' ⟨hc₀_U, hk₀_U, hne_m'1, hne_m', hne_m'1p⟩ ⟨q, hq_seg, hq_T'⟩
    have hc₀ : c₀' < polys₁.length := by rw [← hU₁_len]; exact hc₀_U
    have hq_T2D : q ∈ T2D := hT'_sub_T2D hq_T'
    by_cases hci : c₀' = i.val
    · subst hci
      have hgetU : U₁.getD i.val [] = P_new₁ := by
        rw [← getElem_eq_getD U₁ i.val i₁.isLt []]; exact hU₁_i
      have hgetP : polys₁.getD i.val [] = P_old :=
        (getElem_eq_getD polys₁ i.val i.isLt []).symm
      rw [hgetU] at hk₀_U
      by_cases hk_lt_m1 : k₀' < m - 1
      · have ho_eq : oldK₁ k₀' = k₀' := if_pos (by omega)
        rw [hSegU₁_old_i k₀' hk₀_U (Or.inl (by omega)), ho_eq] at hq_seg
        have hBg0 : IsNonIncBgEdgeIdx polys₁ i m i.val k₀' :=
          ⟨hc₀, by rw [hgetP]; omega,
           fun h => by have := (Prod.mk.inj h).2; omega,
           fun h => by have := (Prod.mk.inj h).2; omega,
           fun h => by have := (Prod.mk.inj h).2; omega⟩
        have hs_eq : shiftK i.val k₀' = k₀' := if_neg (by omega)
        rcases hCover i.val k₀' hBg0 ⟨q, hq_seg, hq_T2D⟩ with heq1 | heq2
        · rcases Prod.mk.inj heq1 with ⟨hc1, hk1⟩
          exact Or.inl (Prod.ext hc1 (by dsimp [k₁']; rw [← hc1, ← hk1, hs_eq]))
        · rcases Prod.mk.inj heq2 with ⟨hc2, hk2⟩
          exact Or.inr (Prod.ext hc2 (by dsimp [k₂']; rw [← hc2, ← hk2, hs_eq]))
      · by_cases hk_eq_m1 : k₀' = m - 1
        · exfalso
          have hpre_pos : 0 < pre.length := by
            by_contra h0
            exact hne_m'1 (Prod.ext rfl (by omega))
          have ho_eq : oldK₁ (m - 1) = m - 1 := if_pos (by omega)
          rw [hk_eq_m1, hSegU₁_old_i (m - 1) (by omega) (Or.inl (by omega)), ho_eq] at hq_seg
          have hq_a : q = a := Set.mem_singleton_iff.mp
            (by rw [← hPrev]; exact ⟨hq_seg, hq_T2D⟩)
          rw [hq_a, ← hch₁_0] at hq_T'
          exact hch₁_vert_out_T' 0 (Nat.zero_le s₁) (by omega) (by omega) hq_T'
        · by_cases hk_lt_ms : k₀' < m + s₁
          · exfalso
            let r := k₀' - m
            have hr : r < s₁ := by dsimp [r]; omega
            have hk_eq : k₀' = m + r := by dsimp [r]; omega
            have hr_ne1 : r + 1 ≠ pre.length := fun h => hne_m'1 (Prod.ext rfl (by omega))
            have hr_ne2 : r ≠ pre.length := fun h => hne_m' (Prod.ext rfl (by omega))
            have hr_ne3 : r ≠ pre.length + 1 := fun h => hne_m'1p (Prod.ext rfl (by omega))
            rw [hk_eq, hSegU₁_new r hr] at hq_seg
            rcases (show r + 1 < pre.length ∨ pre.length + 1 < r by omega) with hlt | hgt
            · exact Set.disjoint_left.mp ((hChainSegs_getD r hr).2.2.1 hlt) hq_seg hq_T'
            · exact Set.disjoint_left.mp ((hChainSegs_getD r hr).2.2.2 hgt) hq_seg hq_T'
          · by_cases hk_eq_ms : k₀' = m + s₁
            · exfalso
              have hsuf_pos : 0 < suf.length := by
                by_contra h0
                exact hne_m'1p (Prod.ext rfl (by omega))
              have ho_eq : oldK₁ (m + s₁) = m + 1 := by dsimp [oldK₁]; split_ifs <;> omega
              rw [hk_eq_ms, hSegU₁_old_i (m + s₁) (by omega) (Or.inr le_rfl), ho_eq] at hq_seg
              have hq_c : q = c := Set.mem_singleton_iff.mp
                (by rw [← hNext]; exact ⟨hq_seg, hq_T2D⟩)
              rw [hq_c, ← hch₁_s] at hq_T'
              exact hch₁_vert_out_T' s₁ (le_refl s₁) (by omega) (by omega) hq_T'
            · let k₀ := k₀' - d₁
              have hk₀_gt : m + 1 < k₀ := by dsimp [k₀]; omega
              have hk₀_lt : k₀ < P_old.length := by dsimp [k₀]; omega
              have ho_eq : oldK₁ k₀' = k₀ := if_neg (by omega)
              rw [hSegU₁_old_i k₀' hk₀_U (Or.inr (by omega)), ho_eq] at hq_seg
              have hBg0 : IsNonIncBgEdgeIdx polys₁ i m i.val k₀ :=
                ⟨hc₀, by rwa [hgetP],
                 fun h => by have := (Prod.mk.inj h).2; omega,
                 fun h => by have := (Prod.mk.inj h).2; omega,
                 fun h => by have := (Prod.mk.inj h).2; omega⟩
              have hs_eq : shiftK i.val k₀ = k₀' := by
                dsimp [shiftK]; rw [if_pos ⟨rfl, hk₀_gt⟩]; dsimp [k₀]; omega
              rcases hCover i.val k₀ hBg0 ⟨q, hq_seg, hq_T2D⟩ with heq1 | heq2
              · rcases Prod.mk.inj heq1 with ⟨hc1, hk1⟩
                exact Or.inl (Prod.ext hc1 (by dsimp [k₁']; rw [← hc1, ← hk1, hs_eq]))
              · rcases Prod.mk.inj heq2 with ⟨hc2, hk2⟩
                exact Or.inr (Prod.ext hc2 (by dsimp [k₂']; rw [← hc2, ← hk2, hs_eq]))
    · have hget_eq : U₁.getD c₀' [] = polys₁.getD c₀' [] := by
        rw [← getElem_eq_getD U₁ c₀' hc₀_U [], ← getElem_eq_getD polys₁ c₀' hc₀ []]
        exact hU₁_ne c₀' hc₀ hci
      rw [hSegU₁_other c₀' k₀' hc₀ hci] at hq_seg
      have hBg0 : IsNonIncBgEdgeIdx polys₁ i m c₀' k₀' :=
        ⟨hc₀, by rwa [← hget_eq],
         fun h => hci (Prod.mk.inj h).1,
         fun h => hci (Prod.mk.inj h).1,
         fun h => hci (Prod.mk.inj h).1⟩
      have hs_eq : shiftK c₀' k₀' = k₀' := if_neg (fun h => hci h.1)
      rcases hCover c₀' k₀' hBg0 ⟨q, hq_seg, hq_T2D⟩ with heq1 | heq2
      · rcases Prod.mk.inj heq1 with ⟨hc1, hk1⟩
        exact Or.inl (Prod.ext hc1 (by dsimp [k₁']; rw [← hc1, ← hk1, hs_eq]))
      · rcases Prod.mk.inj heq2 with ⟨hc2, hk2⟩
        exact Or.inr (Prod.ext hc2 (by dsimp [k₂']; rw [← hc2, ← hk2, hs_eq]))

  have hSeg₁'_E₁ : polyEdgeSeg2D U₁ c₁ k₁' = E₁ := hSeg₁'
  have hSeg₂'_E₂ : polyEdgeSeg2D U₁ c₂ k₂' = E₂ := hSeg₂'

  
  refine ⟨i₁, L₁', P_A, P_B, P_C, L₂', hComU,
    by simpa only [hproj_PA, hproj_PB, hproj_PC] using hPrev',
    by simpa only [hproj_PA, hproj_PB, hproj_PC] using hNext',
    Or.inr ⟨?_, ?_⟩⟩
  · simpa only [hproj_PA, hproj_PB, hproj_PC] using hNoVert'
  · simp only [hproj_PA, hproj_PB, hproj_PC]
    rcases hStepGeom with hD1 | ⟨hBase1, hBase2, hDisj12⟩ | ⟨hCross, hBase1, hBase2⟩
    · left
      intro ca ka cb kb hBga hBgb hNea hNeb
      rcases hCover' ca ka hBga hNea with ha1 | ha2 <;>
        rcases hCover' cb kb hBgb hNeb with hb1 | hb2
      · exact ha1.trans hb1.symm
      · rcases Prod.mk.inj ha1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj hb2 with ⟨rfl, rfl⟩
        rw [hSeg₁'_E₁] at hNea
        rw [hSeg₂'_E₂] at hNeb
        exact False.elim (hD1 hNea hNeb)
      · rcases Prod.mk.inj ha2 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj hb1 with ⟨rfl, rfl⟩
        rw [hSeg₂'_E₂] at hNea
        rw [hSeg₁'_E₁] at hNeb
        exact False.elim (hD1 hNeb hNea)
      · exact ha2.trans hb2.symm
    · right; left
      refine ⟨?_, ?_⟩
      · intro c₀' k₀' hBg0' hNe0'
        rcases hCover' c₀' k₀' hBg0' hNe0' with heq1 | heq2
        · rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
          rw [hSeg₁'_E₁] at hNe0' ⊢
          exact hBase1 hNe0'
        · rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
          rw [hSeg₂'_E₂] at hNe0' ⊢
          exact hBase2 hNe0'
      · intro ca ka cb kb hBga hBgb hne_ab
        by_cases hNea : (polyEdgeSeg2D U₁ ca ka ∩ T').Nonempty
        · by_cases hNeb : (polyEdgeSeg2D U₁ cb kb ∩ T').Nonempty
          · rcases hCover' ca ka hBga hNea with ha1 | ha2 <;>
              rcases hCover' cb kb hBgb hNeb with hb1 | hb2
            · exact False.elim (hne_ab (ha1.trans hb1.symm))
            · rcases Prod.mk.inj ha1 with ⟨rfl, rfl⟩
              rcases Prod.mk.inj hb2 with ⟨rfl, rfl⟩
              rw [hSeg₁'_E₁, hSeg₂'_E₂]
              exact hDisj12
            · rcases Prod.mk.inj ha2 with ⟨rfl, rfl⟩
              rcases Prod.mk.inj hb1 with ⟨rfl, rfl⟩
              rw [hSeg₂'_E₂, hSeg₁'_E₁]
              exact hDisj12.symm
            · exact False.elim (hne_ab (ha2.trans hb2.symm))
          · rw [Set.not_nonempty_iff_eq_empty.mp hNeb]
            exact disjoint_bot_right
        · rw [Set.not_nonempty_iff_eq_empty.mp hNea]
          exact disjoint_bot_left
    · right; right
      refine ⟨c₁, k₁', c₂, k₂', hBg₁', hBg₂', hNePair', ?_, ?_, ?_, ?_⟩
      · rw [hSeg₁'_E₁, hSeg₂'_E₂]
        exact hCross
      · rw [hSeg₁'_E₁]
        exact hBase1
      · rw [hSeg₂'_E₂]
        exact hBase2
      · intro c₀' k₀' hBg0' hne1 hne2
        rw [Set.disjoint_left]
        intro q hq_seg hq_T'
        rcases hCover' c₀' k₀' hBg0' ⟨q, hq_seg, hq_T'⟩ with heq1 | heq2
        · exact hne1 heq1
        · exact hne2 heq2


theorem disjoint_two_chords_chain_2d : ∀ (a b c : ℝ × ℝ) (e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ)),
      let T2D := triHull2D (a, b, c)
      let E₁ := segment ℝ e₁.1 e₁.2
      let E₂ := segment ℝ e₂.1 e₂.2
      det2D (b - a) (c - a) ≠ 0 →
      e₁.1 ∉ T2D → e₁.2 ∉ T2D →
      e₂.1 ∉ T2D → e₂.2 ∉ T2D →
      a ∉ E₁ → b ∉ E₁ → c ∉ E₁ →
      a ∉ E₂ → b ∉ E₂ → c ∉ E₂ →
      (∀ p q : ℝ × ℝ, (p, q) ∈ ([(a, c), (a, b), (b, c)] : List ((ℝ × ℝ) × (ℝ × ℝ))) →
        ((segment ℝ p q ∩ E₁).Nonempty → det2D (q - p) (e₁.2 - e₁.1) ≠ 0) ∧
        ((segment ℝ p q ∩ E₂).Nonempty → det2D (q - p) (e₂.2 - e₂.1) ≠ 0)) →
      Disjoint (E₁ ∩ T2D) (E₂ ∩ T2D) →
      Relation.ReflTransGen (SymValid2DSubTriStep a b c e₁ e₂) [a, c] [a, b, c] :=
by
  obtain ⟨dot2, hdot2⟩ : ∃ f : ℝ × ℝ → ℝ × ℝ → ℝ, f = fun u v => u.1 * v.1 + u.2 * v.2 := ⟨_, rfl⟩
  obtain ⟨IsAff, hIsAff⟩ : ∃ P : (ℝ × ℝ → ℝ) → Prop,
      P = fun f => ∀ (x y : ℝ × ℝ) (t : ℝ), f ((1 - t) • x + t • y) = (1 - t) * f x + t * f y :=
    ⟨_, rfl⟩

  have dot2_apply : ∀ u v : ℝ × ℝ, dot2 u v = u.1 * v.1 + u.2 * v.2 := by
    intro u v; rw [hdot2]

  have isAff_apply : ∀ {f : ℝ × ℝ → ℝ}, IsAff f →
      ∀ (x y : ℝ × ℝ) (t : ℝ), f ((1 - t) • x + t • y) = (1 - t) * f x + t * f y := by
    intro f hf; rwa [hIsAff] at hf

  have isAff_mk : ∀ {f : ℝ × ℝ → ℝ},
      (∀ (x y : ℝ × ℝ) (t : ℝ), f ((1 - t) • x + t • y) = (1 - t) * f x + t * f y) → IsAff f := by
    intro f h; rwa [hIsAff]

  clear hdot2 hIsAff

  have mem_segment_iff_icc : ∀ (u v p : ℝ × ℝ),
      p ∈ segment ℝ u v ↔ ∃ α ∈ Set.Icc (0 : ℝ) 1, (1 - α) • u + α • v = p := by
    intro u v p
    rw [segment_eq_image]
    simp only [Set.mem_image]

  have mem_openSegment_of_mem_segment_ne : ∀ {u v p : ℝ × ℝ},
      p ∈ segment ℝ u v → p ≠ u → p ≠ v → p ∈ openSegment ℝ u v := by
    intro u v p hp hpu hpv
    rw [mem_segment_iff_icc] at hp
    rcases hp with ⟨t, ⟨ht0, ht1⟩, heq⟩
    have ht_ne0 : t ≠ 0 := by rintro rfl; simp at heq; exact hpu heq.symm
    have ht_ne1 : t ≠ 1 := by rintro rfl; simp at heq; exact hpv heq.symm
    rw [openSegment_eq_image]
    exact ⟨t, ⟨lt_of_le_of_ne ht0 (Ne.symm ht_ne0), lt_of_le_of_ne ht1 ht_ne1⟩, heq⟩

  have isAff_dot2 : ∀ u : ℝ × ℝ, IsAff (dot2 u) := by
    intro u
    apply isAff_mk
    intro x y t
    simp only [dot2_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have isAff_baryA : ∀ p0 p1 p2 : ℝ × ℝ, IsAff (bary2DA p0 p1 p2) := by
    intro p0 p1 p2; apply isAff_mk; intro x y t
    unfold bary2DA
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    congr 1; unfold det2D
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub]
    ring

  have isAff_baryB : ∀ p0 p1 p2 : ℝ × ℝ, IsAff (bary2DB p0 p1 p2) := by
    intro p0 p1 p2; apply isAff_mk; intro x y t
    unfold bary2DB
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    congr 1; unfold det2D
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub]
    ring

  have isAff_baryC : ∀ p0 p1 p2 : ℝ × ℝ, IsAff (bary2DC p0 p1 p2) := by
    intro p0 p1 p2; apply isAff_mk; intro x y t
    unfold bary2DC
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    congr 1; unfold det2D
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub]
    ring

  have isAff_neg : ∀ {f : ℝ × ℝ → ℝ}, IsAff f → IsAff (fun q => -f q) := by
    intro f hf; apply isAff_mk; intro x y t
    rw [isAff_apply hf x y t]; ring

  have aff_le_triHull : ∀ {f : ℝ × ℝ → ℝ} {p0 p1 p2 : ℝ × ℝ} {γ : ℝ},
      IsAff f → f p0 ≤ γ → f p1 ≤ γ → f p2 ≤ γ →
      ∀ q ∈ triHull2D (p0, p1, p2), f q ≤ γ := by
    intro f p0 p1 p2 γ hf h0 h1 h2
    have hconv : Convex ℝ {z : ℝ × ℝ | f z ≤ γ} := by
      intro x hx y hy u v hu hv huv
      change f x ≤ γ at hx
      change f y ≤ γ at hy
      have hu' : u = 1 - v := by linarith
      change f (u • x + v • y) ≤ γ
      rw [hu', isAff_apply hf x y v]
      nlinarith
    refine fun q hq => convexHull_min ?_ hconv hq
    rintro z (rfl | rfl | rfl) <;> assumption

  have aff_ge_triHull : ∀ {f : ℝ × ℝ → ℝ} {p0 p1 p2 : ℝ × ℝ} {γ : ℝ},
      IsAff f → γ ≤ f p0 → γ ≤ f p1 → γ ≤ f p2 →
      ∀ q ∈ triHull2D (p0, p1, p2), γ ≤ f q := by
    intro f p0 p1 p2 γ hf h0 h1 h2 q hq
    have h := @aff_le_triHull (fun z => -f z) p0 p1 p2 (-γ) (isAff_neg hf)
      (by linarith) (by linarith) (by linarith) q hq
    linarith

  have seg_disj_lt_le : ∀ {f : ℝ × ℝ → ℝ} {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)} {γ : ℝ},
      IsAff f → f p < γ → f q < γ → (∀ z ∈ S, γ ≤ f z) →
      Disjoint (segment ℝ p q) S := by
    intro f p q S γ hf hfp hfq hS
    rw [Set.disjoint_left]
    intro x hx_seg hx_S
    rw [mem_segment_iff_icc] at hx_seg
    rcases hx_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hfx := isAff_apply hf p q t
    have hge := hS _ hx_S
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · linarith
    · nlinarith

  have seg_disj_gt_ge : ∀ {f : ℝ × ℝ → ℝ} {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)} {γ : ℝ},
      IsAff f → γ < f p → γ < f q → (∀ z ∈ S, f z ≤ γ) →
      Disjoint (segment ℝ p q) S := by
    intro f p q S γ hf hfp hfq hS
    exact @seg_disj_lt_le (fun z => -f z) p q S (-γ) (isAff_neg hf)
      (by linarith) (by linarith) (fun z hz => by linarith [hS z hz])

  have seg_inter_right_le : ∀ {f : ℝ × ℝ → ℝ} {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)} {γ : ℝ},
      IsAff f → q ∈ S → f p < γ → f q = γ → (∀ z ∈ S, γ ≤ f z) →
      segment ℝ p q ∩ S = {q} := by
    intro f p q S γ hf hqS hfp hfq hS
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx_seg, hx_S⟩
      rw [mem_segment_iff_icc] at hx_seg
      rcases hx_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hfx := isAff_apply hf p q t
      have hge := hS _ hx_S
      have ht_eq : t = 1 := by nlinarith
      subst ht_eq; simp
    · intro hxq; subst hxq; exact ⟨right_mem_segment ℝ p x, hqS⟩

  have seg_inter_right_ge : ∀ {f : ℝ × ℝ → ℝ} {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)} {γ : ℝ},
      IsAff f → q ∈ S → γ < f p → f q = γ → (∀ z ∈ S, f z ≤ γ) →
      segment ℝ p q ∩ S = {q} := by
    intro f p q S γ hf hqS hfp hfq hS
    exact @seg_inter_right_le (fun z => -f z) p q S (-γ) (isAff_neg hf) hqS
      (by linarith) (by linarith) (fun z hz => by linarith [hS z hz])

  have seg_inter_left_le : ∀ {f : ℝ × ℝ → ℝ} {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)} {γ : ℝ},
      IsAff f → p ∈ S → f p = γ → f q < γ → (∀ z ∈ S, γ ≤ f z) →
      segment ℝ p q ∩ S = {p} := by
    intro f p q S γ hf hpS hfp hfq hS
    rw [segment_symm ℝ p q]
    exact seg_inter_right_le hf hpS hfq hfp hS

  have seg_inter_left_ge : ∀ {f : ℝ × ℝ → ℝ} {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)} {γ : ℝ},
      IsAff f → p ∈ S → f p = γ → γ < f q → (∀ z ∈ S, f z ≤ γ) →
      segment ℝ p q ∩ S = {p} := by
    intro f p q S γ hf hpS hfp hfq hS
    rw [segment_symm ℝ p q]
    exact seg_inter_right_ge hf hpS hfq hfp hS

  have seg_disj_touch_ne : ∀ {f : ℝ × ℝ → ℝ} {p₁ q₁ p₂ q₂ : ℝ × ℝ} {γ : ℝ},
      IsAff f → f p₁ < γ → f q₁ = γ → γ < f p₂ → f q₂ = γ → q₁ ≠ q₂ →
      Disjoint (segment ℝ p₁ q₁) (segment ℝ p₂ q₂) := by
    intro f p₁ q₁ p₂ q₂ γ hf hp₁ hq₁ hp₂ hq₂ hne
    have hsub₂ : segment ℝ p₂ q₂ ⊆ {z : ℝ × ℝ | γ ≤ f z} := by
      intro x hx
      rw [mem_segment_iff_icc] at hx
      rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      change γ ≤ f ((1 - t) • p₂ + t • q₂)
      have := isAff_apply hf p₂ q₂ t
      nlinarith
    have hsub₁ : segment ℝ p₁ q₁ ⊆ {z : ℝ × ℝ | f z ≤ γ} := by
      intro x hx
      rw [mem_segment_iff_icc] at hx
      rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      change f ((1 - t) • p₁ + t • q₁) ≤ γ
      have := isAff_apply hf p₁ q₁ t
      nlinarith
    have hinter₁ := seg_inter_right_le hf (show q₁ ∈ {z : ℝ × ℝ | γ ≤ f z} by simp [hq₁])
      hp₁ hq₁ (fun _ hz => hz)
    have hinter₂ := seg_inter_right_ge hf (show q₂ ∈ {z : ℝ × ℝ | f z ≤ γ} by simp [hq₂])
      hp₂ hq₂ (fun _ hz => hz)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hx_q₁ : x = q₁ := by
      have : x ∈ segment ℝ p₁ q₁ ∩ {z : ℝ × ℝ | γ ≤ f z} := ⟨hx₁, hsub₂ hx₂⟩
      rwa [hinter₁, Set.mem_singleton_iff] at this
    have hx_q₂ : x = q₂ := by
      have : x ∈ segment ℝ p₂ q₂ ∩ {z : ℝ × ℝ | f z ≤ γ} := ⟨hx₂, hsub₁ hx₁⟩
      rwa [hinter₂, Set.mem_singleton_iff] at this
    exact hne (hx_q₁.symm.trans hx_q₂)

  have seg_inter_adj_of_det_ne_zero : ∀ {p v w : ℝ × ℝ},
      det2D (v - p) (w - v) ≠ 0 →
      p ≠ v ∧ v ≠ w ∧ segment ℝ p v ∩ segment ℝ v w = {v} := by
    intro p v w hdet
    have hpv : p ≠ v := by rintro rfl; apply hdet; unfold det2D; simp
    have hvw : v ≠ w := by rintro rfl; apply hdet; unfold det2D; simp
    refine ⟨hpv, hvw, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx₁, hx₂⟩
      rw [mem_segment_iff_icc] at hx₁ hx₂
      rcases hx₁ with ⟨s, ⟨hs0, hs1⟩, heq₁⟩
      rcases hx₂ with ⟨t, ⟨ht0, ht1⟩, heq₂⟩
      have hcomb : (1 - s) * det2D (v - p) (w - v) = 0 := by
        have hx1 := congrArg Prod.fst (heq₁.trans heq₂.symm)
        have hx2 := congrArg Prod.snd (heq₁.trans heq₂.symm)
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx1 hx2
        unfold det2D
        simp only [Prod.fst_sub, Prod.snd_sub]
        linear_combination -(w.2 - v.2) * hx1 + (w.1 - v.1) * hx2
      have hs_eq : s = 1 := by
        rcases mul_eq_zero.mp hcomb with h1s | hd0
        · linarith
        · exact False.elim (hdet hd0)
      subst hs_eq
      simpa using heq₁.symm
    · intro hxv; subst hxv; exact ⟨right_mem_segment ℝ p x, left_mem_segment ℝ x w⟩

  have isCompact_seg2D : ∀ u v : ℝ × ℝ, IsCompact (segment ℝ u v) := by
    intro u v
    rw [← convexHull_pair]
    exact Set.Finite.isCompact_convexHull ℝ (by simp : ({u, v} : Set (ℝ × ℝ)).Finite)

  have isCompact_triHull2D : ∀ p0 p1 p2 : ℝ × ℝ, IsCompact (triHull2D (p0, p1, p2)) := by
    intro p0 p1 p2
    unfold triHull2D
    exact Set.Finite.isCompact_convexHull ℝ (by simp : ({p0, p1, p2} : Set (ℝ × ℝ)).Finite)

  have mem_triHull2D_iff : ∀ (p0 p1 p2 q : ℝ × ℝ),
      q ∈ triHull2D (p0, p1, p2) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          α • p0 + β • p1 + γ • p2 = q := by
    intro p0 p1 p2 q
    unfold triHull2D
    dsimp only
    constructor
    · intro hq
      let S : Set (ℝ × ℝ) := {z | ∃ α β γ : ℝ,
        0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ α • p0 + β • p1 + γ • p2 = z}
      have hsub : ({p0, p1, p2} : Set (ℝ × ℝ)) ⊆ S := by
        rintro z (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hconv : Convex ℝ S := by
        intro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, hx⟩
              y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, hy⟩ u v hu hv huv
        refine ⟨u * α₁ + v * α₂, u * β₁ + v * β₂, u * γ₁ + v * γ₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        rw [← hx, ← hy]
        ext <;> simp <;> ring
      exact convexHull_min hsub hconv hq
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hp0 : p0 ∈ convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
      have hp1 : p1 ∈ convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
      have hp2 : p2 ∈ convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
      have hc := convex_convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ))
      by_cases hbc : β + γ = 0
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        subst hβ0; subst hγ0; subst hα1
        simpa using hp0
      · have hbc_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
        have hq_bc := hc hp1 hp2 (div_nonneg hβ hbc_pos.le) (div_nonneg hγ hbc_pos.le)
          (by field_simp [hbc])
        have h_all := hc hp0 hq_bc hα hbc_pos.le (by linarith)
        have heq_vec : α • p0 + (β + γ) • ((β / (β + γ)) • p1 + (γ / (β + γ)) • p2) =
            α • p0 + β • p1 + γ • p2 := by
          ext <;> simp <;> field_simp [hbc] <;> ring
        rwa [heq_vec] at h_all

  have bary_unique : ∀ (p0 p1 p2 : ℝ × ℝ), det2D (p1 - p0) (p2 - p0) ≠ 0 →
      ∀ (α β γ : ℝ), α + β + γ = 1 →
      bary2DA p0 p1 p2 (α • p0 + β • p1 + γ • p2) = α ∧
      bary2DB p0 p1 p2 (α • p0 + β • p1 + γ • p2) = β ∧
      bary2DC p0 p1 p2 (α • p0 + β • p1 + γ • p2) = γ := by
    intro p0 p1 p2 hD α β γ hsum
    have hα : α = 1 - β - γ := by linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold bary2DA; rw [div_eq_iff hD, hα]; unfold det2D
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]; ring
    · unfold bary2DB; rw [div_eq_iff hD, hα]; unfold det2D
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]; ring
    · unfold bary2DC; rw [div_eq_iff hD, hα]; unfold det2D
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]; ring

  have mem_triInt2D_of_pos : ∀ {p0 p1 p2 : ℝ × ℝ}, det2D (p1 - p0) (p2 - p0) ≠ 0 →
      ∀ {α β γ : ℝ}, 0 < α → 0 < β → 0 < γ → α + β + γ = 1 →
      α • p0 + β • p1 + γ • p2 ∈ triInt2D (p0, p1, p2) := by
    intro p0 p1 p2 hD α β γ hα hβ hγ hsum
    set q := α • p0 + β • p1 + γ • p2
    have hbu := bary_unique p0 p1 p2 hD α β γ hsum
    refine ⟨(mem_triHull2D_iff p0 p1 p2 q).mpr ⟨α, β, γ, hα.le, hβ.le, hγ.le, hsum, rfl⟩, ?_⟩
    rintro ((h01 | h12) | h20)
    · rw [mem_segment_iff_icc] at h01
      rcases h01 with ⟨t, _, heq⟩
      have hc0 := (bary_unique p0 p1 p2 hD (1 - t) t 0 (by ring)).2.2
      simp only [zero_smul, add_zero] at hc0
      rw [heq] at hc0; linarith [hbu.2.2]
    · rw [mem_segment_iff_icc] at h12
      rcases h12 with ⟨t, _, heq⟩
      have ha0 := (bary_unique p0 p1 p2 hD 0 (1 - t) t (by ring)).1
      simp only [zero_smul, zero_add] at ha0
      rw [heq] at ha0; linarith [hbu.1]
    · rw [mem_segment_iff_icc] at h20
      rcases h20 with ⟨t, _, heq⟩
      have hb0 := (bary_unique p0 p1 p2 hD t 0 (1 - t) (by ring)).2.1
      have heq' : t • p0 + (0 : ℝ) • p1 + (1 - t) • p2 = (1 - t) • p2 + t • p0 := by
        ext <;> simp <;> ring
      rw [heq', heq] at hb0; linarith [hbu.2.1]

  have triHull2D_sub : ∀ {p0 p1 p2 q0 q1 q2 : ℝ × ℝ},
      q0 ∈ triHull2D (p0, p1, p2) →
      q1 ∈ triHull2D (p0, p1, p2) →
      q2 ∈ triHull2D (p0, p1, p2) →
      triHull2D (q0, q1, q2) ⊆ triHull2D (p0, p1, p2) := by
    intro p0 p1 p2 q0 q1 q2 h0 h1 h2
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro z (rfl | rfl | rfl) <;> assumption

  have exists_base_sliver_margin : ∀ (p0 p1 p2 u_e w_e : ℝ × ℝ),
      det2D (p1 - p0) (p2 - p0) ≠ 0 →
      p0 ∉ segment ℝ u_e w_e →
      p2 ∉ segment ℝ u_e w_e →
      (segment ℝ u_e w_e ∩ triHull2D (p0, p1, p2)).Nonempty →
      ∃ m : ℝ, 0 < m ∧
        ∀ pStar ∈ triHull2D (p0, p1, p2),
          bary2DB p0 p1 p2 pStar ≤ m →
          (segment ℝ u_e w_e ∩ triHull2D (p0, pStar, p2)).Nonempty →
          (segment ℝ u_e w_e ∩ openSegment ℝ p0 p2).Nonempty := by
    intro p0 p1 p2 u_e w_e hD0 hp0_not hp2_not hK_ne
    set E := segment ℝ u_e w_e
    by_cases hHit : (E ∩ segment ℝ p0 p2).Nonempty
    · rcases hHit with ⟨z, hzE, hzSeg⟩
      have hz_ne0 : z ≠ p0 := fun h => hp0_not (h ▸ hzE)
      have hz_ne2 : z ≠ p2 := fun h => hp2_not (h ▸ hzE)
      exact ⟨1, one_pos, fun _ _ _ _ =>
        ⟨z, hzE, mem_openSegment_of_mem_segment_ne hzSeg hz_ne0 hz_ne2⟩⟩
    · set K := E ∩ triHull2D (p0, p1, p2)
      have hCont : ContinuousOn (bary2DB p0 p1 p2) K :=
        (by unfold bary2DB det2D; fun_prop : Continuous (bary2DB p0 p1 p2)).continuousOn
      obtain ⟨z₀, hz₀_K, hMin⟩ :=
        ((isCompact_seg2D u_e w_e).inter (isCompact_triHull2D p0 p1 p2)).exists_isMinOn hK_ne hCont
      rw [isMinOn_iff] at hMin
      obtain ⟨α₀, β₀, γ₀, hα₀, hβ₀, hγ₀, hsum₀, heq₀⟩ :=
        (mem_triHull2D_iff p0 p1 p2 z₀).mp hz₀_K.2
      have hb_z₀ : bary2DB p0 p1 p2 z₀ = β₀ := by
        rw [← heq₀]; exact (bary_unique p0 p1 p2 hD0 α₀ β₀ γ₀ hsum₀).2.1
      have hβ₀_pos : 0 < β₀ := by
        refine lt_of_le_of_ne hβ₀ (fun h0 => ?_)
        subst h0
        apply hHit
        refine ⟨z₀, hz₀_K.1, ?_⟩
        rw [mem_segment_iff_icc]
        refine ⟨γ₀, ⟨hγ₀, by linarith⟩, ?_⟩
        have hα1 : α₀ = 1 - γ₀ := by linarith
        rw [← heq₀, hα1]; ext <;> simp
      refine ⟨β₀ / 2, by linarith, ?_⟩
      intro pStar hpStar_T hpStar_le ⟨q, hqE, hqSub⟩
      have hSubT : triHull2D (p0, pStar, p2) ⊆ triHull2D (p0, p1, p2) :=
        triHull2D_sub (subset_convexHull ℝ _ (by simp)) hpStar_T (subset_convexHull ℝ _ (by simp))
      have hb0 : bary2DB p0 p1 p2 p0 = 0 := by
        simpa using (bary_unique p0 p1 p2 hD0 1 0 0 (by norm_num)).2.1
      have hb2 : bary2DB p0 p1 p2 p2 = 0 := by
        simpa using (bary_unique p0 p1 p2 hD0 0 0 1 (by norm_num)).2.1
      have hq_le : bary2DB p0 p1 p2 q ≤ β₀ / 2 :=
        aff_le_triHull (isAff_baryB p0 p1 p2)
          (by linarith) hpStar_le (by linarith) q hqSub
      have hq_ge : β₀ ≤ bary2DB p0 p1 p2 q := by
        rw [← hb_z₀]
        exact hMin q ⟨hqE, hSubT hqSub⟩
      linarith

  have exists_generic_eps : ∀ {ε₀ : ℝ} {d₁ d₂ : ℝ × ℝ}
      (pairs : List ((ℝ × ℝ) × (ℝ × ℝ))),
      0 < ε₀ → d₁ ≠ (0, 0) → d₂ ≠ (0, 0) →
      (∀ p ∈ pairs, det2D p.1 p.2 ≠ 0) →
      ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ∀ p ∈ pairs,
          det2D (p.1 + ε • p.2) d₁ ≠ 0 ∧
          det2D (p.1 + ε • p.2) d₂ ≠ 0 := by
    intro ε₀ d₁ d₂ pairs hε₀ hd₁ hd₂ hpairs
    let badRoot : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
      fun v0 v1 d => -det2D v0 d / det2D v1 d
    let badSet : Finset ℝ :=
      (pairs.map (fun p => badRoot p.1 p.2 d₁) ++
       pairs.map (fun p => badRoot p.1 p.2 d₂)).toFinset
    have hInf : (Set.Ioo (0 : ℝ) ε₀ \ (badSet : Set ℝ)).Infinite :=
      (Set.Ioo_infinite hε₀).sdiff badSet.finite_toSet
    obtain ⟨ε, hε_ioo, hε_not⟩ := hInf.nonempty
    refine ⟨ε, hε_ioo, ?_⟩
    have hSingle : ∀ {v0 v1 d : ℝ × ℝ},
        det2D v0 v1 ≠ 0 → d ≠ (0, 0) → ε ≠ badRoot v0 v1 d →
        det2D (v0 + ε • v1) d ≠ 0 := by
      intro v0 v1 d hv hd hne_r h0
      have hlin : det2D v0 d + ε * det2D v1 d = 0 := by
        unfold det2D at h0 ⊢
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0
        linarith
      by_cases hv1 : det2D v1 d = 0
      · have hv0 : det2D v0 d = 0 := by rw [hv1, mul_zero, add_zero] at hlin; exact hlin
        apply hd
        have hc1 : det2D v0 v1 * d.1 = det2D v0 d * v1.1 - det2D v1 d * v0.1 := by
          unfold det2D; ring
        have hc2 : det2D v0 v1 * d.2 = det2D v0 d * v1.2 - det2D v1 d * v0.2 := by
          unfold det2D; ring
        rw [hv0, hv1] at hc1 hc2
        simp only [zero_mul, sub_self] at hc1 hc2
        exact Prod.ext ((mul_eq_zero.mp hc1).resolve_left hv)
          ((mul_eq_zero.mp hc2).resolve_left hv)
      · apply hne_r
        dsimp [badRoot]
        rw [eq_div_iff hv1]
        linarith
    intro p hp
    have hv := hpairs p hp
    have hnot1 : ε ∉ (badSet : Set ℝ) := hε_not
    have hne1 : ε ≠ badRoot p.1 p.2 d₁ := by
      intro heq
      apply hnot1
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨p, hp, heq.symm⟩)
    have hne2 : ε ≠ badRoot p.1 p.2 d₂ := by
      intro heq
      apply hnot1
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨p, hp, heq.symm⟩)
    exact ⟨hSingle hv hd₁ hne1, hSingle hv hd₂ hne2⟩

  have simpleChain2 : ∀ {v0 v1 : ℝ × ℝ}, v0 ≠ v1 → SegmentSimpleChain2D [v0, v1] := by
    intro v0 v1 h01
    refine ⟨by simp, ?_, ?_⟩
    · intro k hk
      rcases k with _ | k
      · exact h01
      · simp at hk
    · intro k j hk hj
      rcases k with _ | k <;> rcases j with _ | j
      · exact ⟨by omega, by omega⟩
      · simp at hj
      · simp at hk
      · simp at hk

  have simpleChain3 : ∀ {v0 v1 v2 : ℝ × ℝ},
      det2D (v1 - v0) (v2 - v1) ≠ 0 →
      SegmentSimpleChain2D [v0, v1, v2] := by
    intro v0 v1 v2 hd01
    obtain ⟨h01, h12, hadj01⟩ := seg_inter_adj_of_det_ne_zero hd01
    refine ⟨by simp, ?_, ?_⟩
    · intro k hk
      rcases k with _ | _ | k
      · exact h01
      · exact h12
      · simp at hk; omega
    · intro k j hk hj
      rcases k with _ | _ | k <;> rcases j with _ | _ | j
      · exact ⟨by omega, by omega⟩
      · exact ⟨fun _ => hadj01, by omega⟩
      · simp at hj; omega
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · simp at hj; omega
      · simp at hk; omega
      · simp at hk; omega
      · simp at hk; omega

  have simpleChain4 : ∀ {v0 v1 v2 v3 : ℝ × ℝ},
      det2D (v1 - v0) (v2 - v1) ≠ 0 →
      det2D (v2 - v1) (v3 - v2) ≠ 0 →
      Disjoint (segment ℝ v0 v1) (segment ℝ v2 v3) →
      SegmentSimpleChain2D [v0, v1, v2, v3] := by
    intro v0 v1 v2 v3 hd01 hd12 hdisj02
    obtain ⟨h01, h12, hadj01⟩ := seg_inter_adj_of_det_ne_zero hd01
    obtain ⟨_, h23, hadj12⟩ := seg_inter_adj_of_det_ne_zero hd12
    refine ⟨by simp, ?_, ?_⟩
    · intro k hk
      rcases k with _ | _ | _ | k
      · exact h01
      · exact h12
      · exact h23
      · simp at hk; omega
    · intro k j hk hj
      rcases k with _ | _ | _ | k <;> rcases j with _ | _ | _ | j
      · exact ⟨by omega, by omega⟩
      · exact ⟨fun _ => hadj01, by omega⟩
      · exact ⟨by omega, fun _ => hdisj02⟩
      · simp at hj; omega
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨fun _ => hadj12, by omega⟩
      · simp at hj; omega
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · simp at hj; omega
      · simp at hk; omega
      · simp at hk; omega
      · simp at hk; omega
      · simp at hk; omega

  have simpleChain5 : ∀ {v0 v1 v2 v3 v4 : ℝ × ℝ},
      det2D (v1 - v0) (v2 - v1) ≠ 0 →
      det2D (v2 - v1) (v3 - v2) ≠ 0 →
      det2D (v3 - v2) (v4 - v3) ≠ 0 →
      Disjoint (segment ℝ v0 v1) (segment ℝ v2 v3) →
      Disjoint (segment ℝ v0 v1) (segment ℝ v3 v4) →
      Disjoint (segment ℝ v1 v2) (segment ℝ v3 v4) →
      SegmentSimpleChain2D [v0, v1, v2, v3, v4] := by
    intro v0 v1 v2 v3 v4 hd01 hd12 hd23 hdisj02 hdisj03 hdisj13
    obtain ⟨h01, h12, hadj01⟩ := seg_inter_adj_of_det_ne_zero hd01
    obtain ⟨_, h23, hadj12⟩ := seg_inter_adj_of_det_ne_zero hd12
    obtain ⟨_, h34, hadj23⟩ := seg_inter_adj_of_det_ne_zero hd23
    refine ⟨by simp, ?_, ?_⟩
    · intro k hk
      rcases k with _ | _ | _ | _ | k
      · exact h01
      · exact h12
      · exact h23
      · exact h34
      · simp at hk; omega
    · intro k j hk hj
      rcases k with _ | _ | _ | _ | k <;> rcases j with _ | _ | _ | _ | j
      · exact ⟨by omega, by omega⟩
      · exact ⟨fun _ => hadj01, by omega⟩
      · exact ⟨by omega, fun _ => hdisj02⟩
      · exact ⟨by omega, fun _ => hdisj03⟩
      · simp at hj; omega
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨fun _ => hadj12, by omega⟩
      · exact ⟨by omega, fun _ => hdisj13⟩
      · simp at hj; omega
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨fun _ => hadj23, by omega⟩
      · simp at hj; omega
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · simp at hj; omega
      · simp at hk; omega
      · simp at hk; omega
      · simp at hk; omega
      · simp at hk; omega
      · simp at hk; omega

  obtain ⟨GoodSeg, hGoodSeg⟩ : ∃ P : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) →
      ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) → Prop,
      P = fun _ _ _ e₁ e₂ p q =>
        Disjoint (segment ℝ p q) (segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2) ∧
        ((segment ℝ p q ∩ segment ℝ e₁.1 e₁.2).Nonempty → det2D (q - p) (e₁.2 - e₁.1) ≠ 0) ∧
        ((segment ℝ p q ∩ segment ℝ e₂.1 e₂.2).Nonempty → det2D (q - p) (e₂.2 - e₂.1) ≠ 0) :=
    ⟨_, rfl⟩

  obtain ⟨GoodMid, hGoodMid⟩ : ∃ P : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) →
      ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → Prop,
      P = fun a b c e₁ e₂ v =>
        (v = b ∨ v ∈ triInt2D (a, b, c)) ∧ v ∉ segment ℝ e₁.1 e₁.2 ∧ v ∉ segment ℝ e₂.1 e₂.2 :=
    ⟨_, rfl⟩

  have goodSeg_mk : ∀ {a b c : ℝ × ℝ} {e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ)} {p q : ℝ × ℝ},
      Disjoint (segment ℝ p q) (segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2) →
      ((segment ℝ p q ∩ segment ℝ e₁.1 e₁.2).Nonempty → det2D (q - p) (e₁.2 - e₁.1) ≠ 0) →
      ((segment ℝ p q ∩ segment ℝ e₂.1 e₂.2).Nonempty → det2D (q - p) (e₂.2 - e₂.1) ≠ 0) →
      GoodSeg a b c e₁ e₂ p q := by
    intro a b c e₁ e₂ p q h1 h2 h3; rw [hGoodSeg]; exact ⟨h1, h2, h3⟩

  have goodMid_mk : ∀ {a b c : ℝ × ℝ} {e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ)} {v : ℝ × ℝ},
      (v = b ∨ v ∈ triInt2D (a, b, c)) → v ∉ segment ℝ e₁.1 e₁.2 → v ∉ segment ℝ e₂.1 e₂.2 →
      GoodMid a b c e₁ e₂ v := by
    intro a b c e₁ e₂ v h1 h2 h3; rw [hGoodMid]; exact ⟨h1, h2, h3⟩

  have seg_disj_inter_of_mem_T2D : ∀ {a b c p q : ℝ × ℝ} {e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ)},
      Disjoint (segment ℝ e₁.1 e₁.2 ∩ triHull2D (a, b, c))
               (segment ℝ e₂.1 e₂.2 ∩ triHull2D (a, b, c)) →
      p ∈ triHull2D (a, b, c) → q ∈ triHull2D (a, b, c) →
      Disjoint (segment ℝ p q) (segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2) := by
    intro a b c p q e₁ e₂ hDisj hp hq
    have hsub : segment ℝ p q ⊆ triHull2D (a, b, c) :=
      (convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))).segment_subset hp hq
    rw [Set.disjoint_left]
    intro x hx_seg ⟨hx₁, hx₂⟩
    exact Set.disjoint_left.mp hDisj ⟨hx₁, hsub hx_seg⟩ ⟨hx₂, hsub hx_seg⟩

  have mkValidChain2 : ∀ {a b c : ℝ × ℝ} {e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ)},
      a ≠ c → GoodSeg a b c e₁ e₂ a c → Valid2DChain a b c e₁ e₂ [a, c] := by
    intro a b c e₁ e₂ hac gs0
    rw [hGoodSeg] at gs0
    refine ⟨simpleChain2 hac, ⟨[], rfl, by simp⟩, ?_⟩
    intro k hk
    rcases k with _ | k
    · exact gs0
    · simp at hk

  have mkValidChain3 : ∀ {a b c v1 : ℝ × ℝ} {e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ)},
      det2D (v1 - a) (c - v1) ≠ 0 →
      GoodMid a b c e₁ e₂ v1 →
      GoodSeg a b c e₁ e₂ a v1 → GoodSeg a b c e₁ e₂ v1 c →
      Valid2DChain a b c e₁ e₂ [a, v1, c] := by
    intro a b c v1 e₁ e₂ hd01 gm1 gs0 gs1
    rw [hGoodMid] at gm1; rw [hGoodSeg] at gs0 gs1
    refine ⟨simpleChain3 hd01, ⟨[v1], rfl, ?_⟩, ?_⟩
    · rintro v hv; simp at hv; subst hv; exact gm1
    · intro k hk
      rcases k with _ | _ | k
      · exact gs0
      · exact gs1
      · simp at hk; omega

  have mkValidChain4 : ∀ {a b c v1 v2 : ℝ × ℝ} {e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ)},
      det2D (v1 - a) (v2 - v1) ≠ 0 →
      det2D (v2 - v1) (c - v2) ≠ 0 →
      Disjoint (segment ℝ a v1) (segment ℝ v2 c) →
      GoodMid a b c e₁ e₂ v1 → GoodMid a b c e₁ e₂ v2 →
      GoodSeg a b c e₁ e₂ a v1 → GoodSeg a b c e₁ e₂ v1 v2 → GoodSeg a b c e₁ e₂ v2 c →
      Valid2DChain a b c e₁ e₂ [a, v1, v2, c] := by
    intro a b c v1 v2 e₁ e₂ hd01 hd12 hdisj02 gm1 gm2 gs0 gs1 gs2
    rw [hGoodMid] at gm1 gm2; rw [hGoodSeg] at gs0 gs1 gs2
    refine ⟨simpleChain4 hd01 hd12 hdisj02, ⟨[v1, v2], rfl, ?_⟩, ?_⟩
    · rintro v hv; simp at hv; rcases hv with rfl | rfl; exact gm1; exact gm2
    · intro k hk
      rcases k with _ | _ | _ | k
      · exact gs0
      · exact gs1
      · exact gs2
      · simp at hk; omega

  have mkValidChain5 : ∀ {a b c v1 v2 v3 : ℝ × ℝ} {e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ)},
      det2D (v1 - a) (v2 - v1) ≠ 0 →
      det2D (v2 - v1) (v3 - v2) ≠ 0 →
      det2D (v3 - v2) (c - v3) ≠ 0 →
      Disjoint (segment ℝ a v1) (segment ℝ v2 v3) →
      Disjoint (segment ℝ a v1) (segment ℝ v3 c) →
      Disjoint (segment ℝ v1 v2) (segment ℝ v3 c) →
      GoodMid a b c e₁ e₂ v1 → GoodMid a b c e₁ e₂ v2 → GoodMid a b c e₁ e₂ v3 →
      GoodSeg a b c e₁ e₂ a v1 → GoodSeg a b c e₁ e₂ v1 v2 →
      GoodSeg a b c e₁ e₂ v2 v3 → GoodSeg a b c e₁ e₂ v3 c →
      Valid2DChain a b c e₁ e₂ [a, v1, v2, v3, c] := by
    intro a b c v1 v2 v3 e₁ e₂ hd01 hd12 hd23 h02 h03 h13 gm1 gm2 gm3 gs0 gs1 gs2 gs3
    rw [hGoodMid] at gm1 gm2 gm3; rw [hGoodSeg] at gs0 gs1 gs2 gs3
    refine ⟨simpleChain5 hd01 hd12 hd23 h02 h03 h13, ⟨[v1, v2, v3], rfl, ?_⟩, ?_⟩
    · rintro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exact gm1; exact gm2; exact gm3
    · intro k hk
      rcases k with _ | _ | _ | _ | k
      · exact gs0
      · exact gs1
      · exact gs2
      · exact gs3
      · simp at hk; omega

  clear hGoodSeg hGoodMid

  have stepNonInc_00 : ∀ (pA pC : ℝ × ℝ) (T' : Set (ℝ × ℝ)),
      ∀ k : ℕ, ∀ hk : k + 1 < ([pA, pC] : List (ℝ × ℝ)).length,
        let s := segment ℝ ([pA, pC][k]'(Nat.lt_of_succ_lt hk)) ([pA, pC][k + 1]'hk)
        (k + 1 = ([] : List (ℝ × ℝ)).length → s ∩ T' = {pA}) ∧
        (k = ([] : List (ℝ × ℝ)).length + 1 → s ∩ T' = {pC}) ∧
        (k + 1 < ([] : List (ℝ × ℝ)).length → Disjoint s T') ∧
        (([] : List (ℝ × ℝ)).length + 1 < k → Disjoint s T') := by
    intro pA pC T' k hk
    rcases k with _ | k
    · exact ⟨by simp, by simp, by simp, by simp⟩
    · simp at hk

  have stepNonInc_01 : ∀ (pA pC w : ℝ × ℝ) (T' : Set (ℝ × ℝ)),
      segment ℝ pC w ∩ T' = {pC} →
      ∀ k : ℕ, ∀ hk : k + 1 < ([pA, pC, w] : List (ℝ × ℝ)).length,
        let s := segment ℝ ([pA, pC, w][k]'(Nat.lt_of_succ_lt hk)) ([pA, pC, w][k + 1]'hk)
        (k + 1 = ([] : List (ℝ × ℝ)).length → s ∩ T' = {pA}) ∧
        (k = ([] : List (ℝ × ℝ)).length + 1 → s ∩ T' = {pC}) ∧
        (k + 1 < ([] : List (ℝ × ℝ)).length → Disjoint s T') ∧
        (([] : List (ℝ × ℝ)).length + 1 < k → Disjoint s T') := by
    intro pA pC w T' h1 k hk
    rcases k with _ | _ | k
    · exact ⟨by simp, by simp, by simp, by simp⟩
    · exact ⟨by simp, fun _ => h1, by simp, by simp⟩
    · simp at hk; omega

  have stepNonInc_10 : ∀ (u0 pA pC : ℝ × ℝ) (T' : Set (ℝ × ℝ)),
      segment ℝ u0 pA ∩ T' = {pA} →
      ∀ k : ℕ, ∀ hk : k + 1 < ([u0, pA, pC] : List (ℝ × ℝ)).length,
        let s := segment ℝ ([u0, pA, pC][k]'(Nat.lt_of_succ_lt hk)) ([u0, pA, pC][k + 1]'hk)
        (k + 1 = ([u0] : List (ℝ × ℝ)).length → s ∩ T' = {pA}) ∧
        (k = ([u0] : List (ℝ × ℝ)).length + 1 → s ∩ T' = {pC}) ∧
        (k + 1 < ([u0] : List (ℝ × ℝ)).length → Disjoint s T') ∧
        (([u0] : List (ℝ × ℝ)).length + 1 < k → Disjoint s T') := by
    intro u0 pA pC T' h0 k hk
    rcases k with _ | _ | k
    · exact ⟨fun _ => h0, by simp, by simp, by simp⟩
    · exact ⟨by simp, by simp, by simp, by simp⟩
    · simp at hk; omega

  have stepNonInc_11 : ∀ (u0 pA pC w : ℝ × ℝ) (T' : Set (ℝ × ℝ)),
      segment ℝ u0 pA ∩ T' = {pA} →
      segment ℝ pC w ∩ T' = {pC} →
      ∀ k : ℕ, ∀ hk : k + 1 < ([u0, pA, pC, w] : List (ℝ × ℝ)).length,
        let s := segment ℝ ([u0, pA, pC, w][k]'(Nat.lt_of_succ_lt hk)) ([u0, pA, pC, w][k + 1]'hk)
        (k + 1 = ([u0] : List (ℝ × ℝ)).length → s ∩ T' = {pA}) ∧
        (k = ([u0] : List (ℝ × ℝ)).length + 1 → s ∩ T' = {pC}) ∧
        (k + 1 < ([u0] : List (ℝ × ℝ)).length → Disjoint s T') ∧
        (([u0] : List (ℝ × ℝ)).length + 1 < k → Disjoint s T') := by
    intro u0 pA pC w T' h0 h2 k hk
    rcases k with _ | _ | _ | k
    · exact ⟨fun _ => h0, by simp, by simp, by simp⟩
    · exact ⟨by simp, by simp, by simp, by simp⟩
    · exact ⟨by simp, fun _ => h2, by simp, by simp⟩
    · simp at hk; omega

  have stepNonInc_20 : ∀ (u0 u1 pA pC : ℝ × ℝ) (T' : Set (ℝ × ℝ)),
      Disjoint (segment ℝ u0 u1) T' →
      segment ℝ u1 pA ∩ T' = {pA} →
      ∀ k : ℕ, ∀ hk : k + 1 < ([u0, u1, pA, pC] : List (ℝ × ℝ)).length,
        let s := segment ℝ ([u0, u1, pA, pC][k]'(Nat.lt_of_succ_lt hk)) ([u0, u1, pA, pC][k + 1]'hk)
        (k + 1 = ([u0, u1] : List (ℝ × ℝ)).length → s ∩ T' = {pA}) ∧
        (k = ([u0, u1] : List (ℝ × ℝ)).length + 1 → s ∩ T' = {pC}) ∧
        (k + 1 < ([u0, u1] : List (ℝ × ℝ)).length → Disjoint s T') ∧
        (([u0, u1] : List (ℝ × ℝ)).length + 1 < k → Disjoint s T') := by
    intro u0 u1 pA pC T' h0 h1 k hk
    rcases k with _ | _ | _ | k
    · exact ⟨by simp, by simp, fun _ => h0, by simp⟩
    · exact ⟨fun _ => h1, by simp, by simp, by simp⟩
    · exact ⟨by simp, by simp, by simp, by simp⟩
    · simp at hk; omega

  have stepNonInc_02 : ∀ (pA pC w0 w1 : ℝ × ℝ) (T' : Set (ℝ × ℝ)),
      segment ℝ pC w0 ∩ T' = {pC} →
      Disjoint (segment ℝ w0 w1) T' →
      ∀ k : ℕ, ∀ hk : k + 1 < ([pA, pC, w0, w1] : List (ℝ × ℝ)).length,
        let s := segment ℝ ([pA, pC, w0, w1][k]'(Nat.lt_of_succ_lt hk)) ([pA, pC, w0, w1][k + 1]'hk)
        (k + 1 = ([] : List (ℝ × ℝ)).length → s ∩ T' = {pA}) ∧
        (k = ([] : List (ℝ × ℝ)).length + 1 → s ∩ T' = {pC}) ∧
        (k + 1 < ([] : List (ℝ × ℝ)).length → Disjoint s T') ∧
        (([] : List (ℝ × ℝ)).length + 1 < k → Disjoint s T') := by
    intro pA pC w0 w1 T' h1 h2 k hk
    rcases k with _ | _ | _ | k
    · exact ⟨by simp, by simp, by simp, by simp⟩
    · exact ⟨by simp, fun _ => h1, by simp, by simp⟩
    · exact ⟨by simp, by simp, by simp, fun _ => h2⟩
    · simp at hk; omega

  have s2_sep : ∀ (a b c : ℝ × ℝ) (e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ)),
      (segment ℝ e₁.1 e₁.2 ∩ triHull2D (a, b, c)).Nonempty →
      (segment ℝ e₂.1 e₂.2 ∩ triHull2D (a, b, c)).Nonempty →
      Disjoint (segment ℝ e₁.1 e₁.2 ∩ triHull2D (a, b, c))
               (segment ℝ e₂.1 e₂.2 ∩ triHull2D (a, b, c)) →
      ∃ (u : ℝ × ℝ) (c_mid : ℝ),
        (((∀ z ∈ segment ℝ e₁.1 e₁.2 ∩ triHull2D (a, b, c), dot2 u z < c_mid) ∧
          (∀ z ∈ segment ℝ e₂.1 e₂.2 ∩ triHull2D (a, b, c), c_mid < dot2 u z)) ∨
         ((∀ z ∈ segment ℝ e₂.1 e₂.2 ∩ triHull2D (a, b, c), dot2 u z < c_mid) ∧
          (∀ z ∈ segment ℝ e₁.1 e₁.2 ∩ triHull2D (a, b, c), c_mid < dot2 u z))) ∧
        ((dot2 u a < c_mid ∧ c_mid < dot2 u b ∧ c_mid < dot2 u c) ∨
         (dot2 u c < c_mid ∧ c_mid < dot2 u a ∧ c_mid < dot2 u b) ∨
         (dot2 u b < c_mid ∧ c_mid < dot2 u a ∧ c_mid < dot2 u c)) := by
    intro a b c e₁ e₂ hK₁ hK₂ hDisj
    set T2D := triHull2D (a, b, c)
    set K₁ := segment ℝ e₁.1 e₁.2 ∩ T2D
    set K₂ := segment ℝ e₂.1 e₂.2 ∩ T2D
    have hCompT : IsCompact T2D := isCompact_triHull2D a b c
    have hCompE₁ : IsCompact (segment ℝ e₁.1 e₁.2) := isCompact_seg2D e₁.1 e₁.2
    have hCompE₂ : IsCompact (segment ℝ e₂.1 e₂.2) := isCompact_seg2D e₂.1 e₂.2
    have hConvK₁ : Convex ℝ K₁ :=
      (convex_segment e₁.1 e₁.2).inter (convex_convexHull ℝ _)
    have hConvK₂ : Convex ℝ K₂ :=
      (convex_segment e₂.1 e₂.2).inter (convex_convexHull ℝ _)
    let d_sq : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
      fun p => (p.2.1 - p.1.1) ^ 2 + (p.2.2 - p.1.2) ^ 2
    have hContD : ContinuousOn d_sq (K₁ ×ˢ K₂) :=
      (by dsimp [d_sq]; fun_prop : Continuous d_sq).continuousOn
    obtain ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hMin⟩ :=
      ((hCompE₁.inter hCompT).prod (hCompE₂.inter hCompT)).exists_isMinOn
        (hK₁.prod hK₂) hContD
    rw [isMinOn_iff] at hMin
    have hx_ne : x₁ ≠ x₂ := fun h => Set.disjoint_left.mp hDisj hx₁ (h ▸ hx₂)
    let u₀ : ℝ × ℝ := x₂ - x₁
    have hu₀_pos : 0 < u₀.1 ^ 2 + u₀.2 ^ 2 := by
      by_contra hle
      apply hx_ne
      have h1 : u₀.1 = 0 := by nlinarith [sq_nonneg u₀.1, sq_nonneg u₀.2]
      have h2 : u₀.2 = 0 := by nlinarith [sq_nonneg u₀.1, sq_nonneg u₀.2]
      dsimp [u₀] at h1 h2
      exact Prod.ext (by linarith) (by linarith)
    have hUpperK₁ : ∀ x ∈ K₁, dot2 u₀ x ≤ dot2 u₀ x₁ := by
      intro x hx
      by_contra hgt_not
      have hgt : dot2 u₀ x₁ < dot2 u₀ x := lt_of_not_ge hgt_not
      set δ := dot2 u₀ x - dot2 u₀ x₁
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      set M := (x.1 - x₁.1) ^ 2 + (x.2 - x₁.2) ^ 2 + 1
      have hM_pos : 0 < M := by dsimp [M]; positivity
      set t := min (1 : ℝ) (δ / M)
      have ht_pos : 0 < t := lt_min one_pos (div_pos hδ_pos hM_pos)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have htM_le : t * M ≤ δ := (le_div_iff₀ hM_pos).mp (min_le_right _ _)
      have hxt_mem : (1 - t) • x₁ + t • x ∈ K₁ :=
        hConvK₁ hx₁ hx (by linarith) ht_pos.le (by ring)
      have hmin_le := hMin ((1 - t) • x₁ + t • x, x₂) ⟨hxt_mem, hx₂⟩
      have hid : d_sq ((1 - t) • x₁ + t • x, x₂) - d_sq (x₁, x₂) =
          t * (-2 * δ + t * (M - 1)) := by
        dsimp only [d_sq, δ, M, u₀]
        simp only [dot2_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
        ring
      have hdiff_nonneg : 0 ≤ t * (-2 * δ + t * (M - 1)) := by linarith
      nlinarith
    have hLowerK₂ : ∀ y ∈ K₂, dot2 u₀ x₂ ≤ dot2 u₀ y := by
      intro y hy
      by_contra hlt_not
      have hlt : dot2 u₀ y < dot2 u₀ x₂ := lt_of_not_ge hlt_not
      set δ := dot2 u₀ x₂ - dot2 u₀ y
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      set M := (y.1 - x₂.1) ^ 2 + (y.2 - x₂.2) ^ 2 + 1
      have hM_pos : 0 < M := by dsimp [M]; positivity
      set t := min (1 : ℝ) (δ / M)
      have ht_pos : 0 < t := lt_min one_pos (div_pos hδ_pos hM_pos)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have htM_le : t * M ≤ δ := (le_div_iff₀ hM_pos).mp (min_le_right _ _)
      have hyt_mem : (1 - t) • x₂ + t • y ∈ K₂ :=
        hConvK₂ hx₂ hy (by linarith) ht_pos.le (by ring)
      have hmin_le := hMin (x₁, (1 - t) • x₂ + t • y) ⟨hx₁, hyt_mem⟩
      have hid : d_sq (x₁, (1 - t) • x₂ + t • y) - d_sq (x₁, x₂) =
          t * (-2 * δ + t * (M - 1)) := by
        dsimp only [d_sq, δ, M, u₀]
        simp only [dot2_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
        ring
      have hdiff_nonneg : 0 ≤ t * (-2 * δ + t * (M - 1)) := by linarith
      nlinarith
    have hGap : dot2 u₀ x₁ < dot2 u₀ x₂ := by
      have : dot2 u₀ x₂ - dot2 u₀ x₁ = u₀.1 ^ 2 + u₀.2 ^ 2 := by
        dsimp only [u₀]; simp only [dot2_apply, Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    let badC : Finset ℝ := {dot2 u₀ a, dot2 u₀ b, dot2 u₀ c}
    obtain ⟨c₀, hc₀_ioo, hc₀_not⟩ :=
      ((Set.Ioo_infinite hGap).sdiff badC.finite_toSet).nonempty
    have ha_ne : dot2 u₀ a ≠ c₀ := fun h => hc₀_not (by simp [badC, h])
    have hb_ne : dot2 u₀ b ≠ c₀ := fun h => hc₀_not (by simp [badC, h])
    have hc_ne : dot2 u₀ c ≠ c₀ := fun h => hc₀_not (by simp [badC, h])
    have hK₁_lt : ∀ z ∈ K₁, dot2 u₀ z < c₀ :=
      fun z hz => lt_of_le_of_lt (hUpperK₁ z hz) hc₀_ioo.1
    have hK₂_gt : ∀ z ∈ K₂, c₀ < dot2 u₀ z :=
      fun z hz => lt_of_lt_of_le hc₀_ioo.2 (hLowerK₂ z hz)
    have hNotAllLt : ¬ (dot2 u₀ a < c₀ ∧ dot2 u₀ b < c₀ ∧ dot2 u₀ c < c₀) := by
      rintro ⟨hla, hlb, hlc⟩
      let m_max := max (dot2 u₀ a) (max (dot2 u₀ b) (dot2 u₀ c))
      have hm_lt : m_max < c₀ := max_lt hla (max_lt hlb hlc)
      have hx₂_le := aff_le_triHull (isAff_dot2 u₀)
        (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
        x₂ hx₂.2
      linarith [hK₂_gt x₂ hx₂]
    have hNotAllGt : ¬ (c₀ < dot2 u₀ a ∧ c₀ < dot2 u₀ b ∧ c₀ < dot2 u₀ c) := by
      rintro ⟨hga, hgb, hgc⟩
      let m_min := min (dot2 u₀ a) (min (dot2 u₀ b) (dot2 u₀ c))
      have hm_gt : c₀ < m_min := lt_min hga (lt_min hgb hgc)
      have hx₁_ge := aff_ge_triHull (isAff_dot2 u₀)
        (min_le_left _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _))
        (le_trans (min_le_right _ _) (min_le_right _ _))
        x₁ hx₁.2
      linarith [hK₁_lt x₁ hx₁]
    have hNegDot : ∀ q : ℝ × ℝ, dot2 (-u₀) q = -dot2 u₀ q := by
      intro q; simp only [dot2_apply, Prod.fst_neg, Prod.snd_neg]; ring
    rcases lt_or_gt_of_ne ha_ne with ha_lt | ha_gt <;>
      rcases lt_or_gt_of_ne hb_ne with hb_lt | hb_gt <;>
      rcases lt_or_gt_of_ne hc_ne with hc_lt | hc_gt
    · exact False.elim (hNotAllLt ⟨ha_lt, hb_lt, hc_lt⟩)
    · refine ⟨-u₀, -c₀, Or.inr ⟨fun z hz => by rw [hNegDot]; linarith [hK₂_gt z hz],
        fun z hz => by rw [hNegDot]; linarith [hK₁_lt z hz]⟩,
        Or.inr (Or.inl ⟨by rw [hNegDot]; linarith, by rw [hNegDot]; linarith,
          by rw [hNegDot]; linarith⟩)⟩
    · refine ⟨-u₀, -c₀, Or.inr ⟨fun z hz => by rw [hNegDot]; linarith [hK₂_gt z hz],
        fun z hz => by rw [hNegDot]; linarith [hK₁_lt z hz]⟩,
        Or.inr (Or.inr ⟨by rw [hNegDot]; linarith, by rw [hNegDot]; linarith,
          by rw [hNegDot]; linarith⟩)⟩
    · exact ⟨u₀, c₀, Or.inl ⟨hK₁_lt, hK₂_gt⟩, Or.inl ⟨ha_lt, hb_gt, hc_gt⟩⟩
    · refine ⟨-u₀, -c₀, Or.inr ⟨fun z hz => by rw [hNegDot]; linarith [hK₂_gt z hz],
        fun z hz => by rw [hNegDot]; linarith [hK₁_lt z hz]⟩,
        Or.inl ⟨by rw [hNegDot]; linarith, by rw [hNegDot]; linarith,
          by rw [hNegDot]; linarith⟩⟩
    · exact ⟨u₀, c₀, Or.inl ⟨hK₁_lt, hK₂_gt⟩, Or.inr (Or.inr ⟨hb_lt, ha_gt, hc_gt⟩)⟩
    · exact ⟨u₀, c₀, Or.inl ⟨hK₁_lt, hK₂_gt⟩, Or.inr (Or.inl ⟨hc_lt, ha_gt, hb_gt⟩)⟩
    · exact False.elim (hNotAllGt ⟨ha_gt, hb_gt, hc_gt⟩)

  have triHull2D_swap : ∀ pA pB pC : ℝ × ℝ,
      triHull2D (pC, pB, pA) = triHull2D (pA, pB, pC) := by
    intro pA pB pC
    unfold triHull2D; dsimp only
    congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

  have triEdges2D_swap : ∀ pA pB pC : ℝ × ℝ,
      triEdges2D (pC, pB, pA) = triEdges2D (pA, pB, pC) := by
    intro pA pB pC
    unfold triEdges2D; dsimp only
    ext x
    simp only [Set.mem_union, segment_symm ℝ pC pB, segment_symm ℝ pB pA, segment_symm ℝ pA pC]
    tauto

  have triInt2D_swap : ∀ pA pB pC : ℝ × ℝ,
      triInt2D (pC, pB, pA) = triInt2D (pA, pB, pC) := by
    intro pA pB pC
    unfold triInt2D
    rw [triHull2D_swap, triEdges2D_swap]

  have s3_rev : ∀ (a b c : ℝ × ℝ) (e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ)),
      Relation.ReflTransGen (SymValid2DSubTriStep c b a e₁ e₂) [c, a] [c, b, a] →
      Relation.ReflTransGen (SymValid2DSubTriStep a b c e₁ e₂) [a, c] [a, b, c] := by
    intro a b c e₁ e₂ hChain
    have rev_simple : ∀ {ch : List (ℝ × ℝ)},
        SegmentSimpleChain2D ch → SegmentSimpleChain2D ch.reverse := by
      intro ch ⟨hlen, hne_adj, hseg⟩
      have hlen_r : ch.reverse.length = ch.length := List.length_reverse
      refine ⟨by omega, ?_, ?_⟩
      · intro k hk
        set k' := ch.length - 2 - k
        have hk' : k' + 1 < ch.length := by omega
        rw [List.getElem_reverse, List.getElem_reverse]
        have h1 : ch[ch.length - 1 - k]'(by omega) = ch[k' + 1]'hk' := by congr 1; omega
        have h2 : ch[ch.length - 1 - (k + 1)]'(by omega) = ch[k']'(Nat.lt_of_succ_lt hk') := by
          congr 1; omega
        rw [h1, h2]
        exact (hne_adj k' hk').symm
      · intro k j hk hj
        set k' := ch.length - 2 - k
        set j' := ch.length - 2 - j
        have hk' : k' + 1 < ch.length := by omega
        have hj' : j' + 1 < ch.length := by omega
        have hk_seg : segment ℝ (ch.reverse[k]'(Nat.lt_of_succ_lt hk)) (ch.reverse[k + 1]'hk) =
            segment ℝ (ch[k']'(Nat.lt_of_succ_lt hk')) (ch[k' + 1]'hk') := by
          rw [List.getElem_reverse, List.getElem_reverse]
          have h1 : ch[ch.length - 1 - k]'(by omega) = ch[k' + 1]'hk' := by congr 1; omega
          have h2 : ch[ch.length - 1 - (k + 1)]'(by omega) = ch[k']'(Nat.lt_of_succ_lt hk') := by
            congr 1; omega
          rw [h1, h2, segment_symm]
        have hj_seg : segment ℝ (ch.reverse[j]'(Nat.lt_of_succ_lt hj)) (ch.reverse[j + 1]'hj) =
            segment ℝ (ch[j']'(Nat.lt_of_succ_lt hj')) (ch[j' + 1]'hj') := by
          rw [List.getElem_reverse, List.getElem_reverse]
          have h1 : ch[ch.length - 1 - j]'(by omega) = ch[j' + 1]'hj' := by congr 1; omega
          have h2 : ch[ch.length - 1 - (j + 1)]'(by omega) = ch[j']'(Nat.lt_of_succ_lt hj') := by
            congr 1; omega
          rw [h1, h2, segment_symm]
        dsimp only
        rw [hk_seg, hj_seg]
        refine ⟨?_, ?_⟩
        · intro hkj
          have hj'k' : j' + 1 = k' := by omega
          rw [Set.inter_comm, (hseg j' k' hj' hk').1 hj'k', List.getElem_reverse]
          congr 2
          omega
        · intro hkj
          have hj'k' : j' + 1 < k' := by omega
          exact ((hseg j' k' hj' hk').2 hj'k').symm
    have rev_valid : ∀ {ch : List (ℝ × ℝ)},
        Valid2DChain c b a e₁ e₂ ch → Valid2DChain a b c e₁ e₂ ch.reverse := by
      intro ch ⟨hSimp, ⟨mid, hch, hmid⟩, hSegs⟩
      have hlen : 2 ≤ ch.length := hSimp.1
      have hlen_r : ch.reverse.length = ch.length := List.length_reverse
      refine ⟨rev_simple hSimp, ⟨mid.reverse, ?_, ?_⟩, ?_⟩
      · rw [hch]; simp [List.reverse_append]
      · intro v hv
        rw [List.mem_reverse] at hv
        obtain ⟨hv_loc, hv1, hv2⟩ := hmid v hv
        rw [triInt2D_swap a b c] at hv_loc
        exact ⟨hv_loc, hv1, hv2⟩
      · intro k hk
        set k' := ch.length - 2 - k
        have hk' : k' + 1 < ch.length := by omega
        have hp_eq : ch.reverse[k]'(Nat.lt_of_succ_lt hk) = ch[k' + 1]'hk' := by
          rw [List.getElem_reverse]; congr 1; omega
        have hq_eq : ch.reverse[k + 1]'hk = ch[k']'(Nat.lt_of_succ_lt hk') := by
          rw [List.getElem_reverse]; congr 1; omega
        dsimp only
        rw [hp_eq, hq_eq, segment_symm ℝ (ch[k' + 1]'hk') (ch[k']'(Nat.lt_of_succ_lt hk'))]
        obtain ⟨hd12, htr1, htr2⟩ := hSegs k' hk'
        have hdet_neg : ∀ u d : ℝ × ℝ, det2D (-u) d = -det2D u d := by
          intro u d; unfold det2D; simp; ring
        refine ⟨hd12, fun hne => ?_, fun hne => ?_⟩
        · have hsub : ch[k']'(Nat.lt_of_succ_lt hk') - ch[k' + 1]'hk' =
              -(ch[k' + 1]'hk' - ch[k']'(Nat.lt_of_succ_lt hk')) := by ext <;> simp
          rw [hsub, hdet_neg]; exact neg_ne_zero.mpr (htr1 hne)
        · have hsub : ch[k']'(Nat.lt_of_succ_lt hk') - ch[k' + 1]'hk' =
              -(ch[k' + 1]'hk' - ch[k']'(Nat.lt_of_succ_lt hk')) := by ext <;> simp
          rw [hsub, hdet_neg]; exact neg_ne_zero.mpr (htr2 hne)
    have rev_step : ∀ {ch₁ ch₂ : List (ℝ × ℝ)},
        Valid2DSubTriStep c b a e₁ e₂ ch₁ ch₂ →
        Valid2DSubTriStep a b c e₁ e₂ ch₁.reverse ch₂.reverse := by
      intro ch₁ ch₂ ⟨hV₁, hV₂, pre, suf, pA, pB, pC, hch₁, hch₂, hDet, hNonInc, hChords⟩
      have hlen₁ : ch₁.length = pre.length + 2 + suf.length := by simp [hch₁]; omega
      refine ⟨rev_valid hV₁, rev_valid hV₂, suf.reverse, pre.reverse, pC, pB, pA, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hch₁]; simp [List.reverse_append]
      · rw [hch₂]; simp [List.reverse_append]
      · intro h0
        apply hDet
        have : det2D (pB - pC) (pA - pC) = -det2D (pB - pA) (pC - pA) := by
          unfold det2D; simp; ring
        linarith
      · intro k hk
        have hlen_r : ch₁.reverse.length = ch₁.length := List.length_reverse
        have hsuf_r : suf.reverse.length = suf.length := List.length_reverse
        set k' := ch₁.length - 2 - k
        have hk' : k' + 1 < ch₁.length := by omega
        have hs_eq : segment ℝ (ch₁.reverse[k]'(Nat.lt_of_succ_lt hk)) (ch₁.reverse[k + 1]'hk) =
            segment ℝ (ch₁[k']'(Nat.lt_of_succ_lt hk')) (ch₁[k' + 1]'hk') := by
          rw [List.getElem_reverse, List.getElem_reverse]
          have h1 : ch₁[ch₁.length - 1 - k]'(by omega) = ch₁[k' + 1]'hk' := by congr 1; omega
          have h2 : ch₁[ch₁.length - 1 - (k + 1)]'(by omega) = ch₁[k']'(Nat.lt_of_succ_lt hk') := by
            congr 1; omega
          rw [h1, h2, segment_symm]
        dsimp only
        rw [hs_eq, triHull2D_swap pA pB pC, hsuf_r]
        obtain ⟨hi1, hi2, hi3, hi4⟩ := hNonInc k' hk'
        exact ⟨fun h => hi2 (by omega), fun h => hi1 (by omega),
               fun h => hi4 (by omega), fun h => hi3 (by omega)⟩
      · rw [triHull2D_swap pA pB pC, triInt2D_swap pA pB pC, openSegment_symm ℝ pC pA]
        exact hChords
    have rev_chain_gen : ∀ {chA chB : List (ℝ × ℝ)},
        Relation.ReflTransGen (SymValid2DSubTriStep c b a e₁ e₂) chA chB →
        Relation.ReflTransGen (SymValid2DSubTriStep a b c e₁ e₂) chA.reverse chB.reverse := by
      intro chA chB h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hSt _ ih =>
          rcases hSt with hF | hB
          · exact Relation.ReflTransGen.trans
              (Relation.ReflTransGen.single (Or.inl (rev_step hF))) ih
          · exact Relation.ReflTransGen.trans
              (Relation.ReflTransGen.single (Or.inr (rev_step hB))) ih
    simpa using rev_chain_gen hChain

  have s4_base : ∀ (a b c : ℝ × ℝ) (e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ)) (u : ℝ × ℝ) (c_mid : ℝ),
      det2D (b - a) (c - a) ≠ 0 →
      e₁.1 ∉ triHull2D (a, b, c) → e₁.2 ∉ triHull2D (a, b, c) →
      e₂.1 ∉ triHull2D (a, b, c) → e₂.2 ∉ triHull2D (a, b, c) →
      a ∉ segment ℝ e₁.1 e₁.2 → b ∉ segment ℝ e₁.1 e₁.2 → c ∉ segment ℝ e₁.1 e₁.2 →
      a ∉ segment ℝ e₂.1 e₂.2 → b ∉ segment ℝ e₂.1 e₂.2 → c ∉ segment ℝ e₂.1 e₂.2 →
      (∀ p q : ℝ × ℝ, (p, q) ∈ ([(a, c), (a, b), (b, c)] : List ((ℝ × ℝ) × (ℝ × ℝ))) →
        ((segment ℝ p q ∩ segment ℝ e₁.1 e₁.2).Nonempty → det2D (q - p) (e₁.2 - e₁.1) ≠ 0) ∧
        ((segment ℝ p q ∩ segment ℝ e₂.1 e₂.2).Nonempty → det2D (q - p) (e₂.2 - e₂.1) ≠ 0)) →
      (segment ℝ e₁.1 e₁.2 ∩ triHull2D (a, b, c)).Nonempty →
      (segment ℝ e₂.1 e₂.2 ∩ triHull2D (a, b, c)).Nonempty →
      Disjoint (segment ℝ e₁.1 e₁.2 ∩ triHull2D (a, b, c))
               (segment ℝ e₂.1 e₂.2 ∩ triHull2D (a, b, c)) →
      (((∀ z ∈ segment ℝ e₁.1 e₁.2 ∩ triHull2D (a, b, c), dot2 u z < c_mid) ∧
        (∀ z ∈ segment ℝ e₂.1 e₂.2 ∩ triHull2D (a, b, c), c_mid < dot2 u z)) ∨
       ((∀ z ∈ segment ℝ e₂.1 e₂.2 ∩ triHull2D (a, b, c), dot2 u z < c_mid) ∧
        (∀ z ∈ segment ℝ e₁.1 e₁.2 ∩ triHull2D (a, b, c), c_mid < dot2 u z))) →
      dot2 u a < c_mid → c_mid < dot2 u b → c_mid < dot2 u c →
      Relation.ReflTransGen (SymValid2DSubTriStep a b c e₁ e₂) [a, c] [a, b, c] := by
    intro a b c e₁ e₂ u c_mid hD he₁_1 he₁_2 he₂_1 he₂_2
      ha_e₁ hb_e₁ hc_e₁ ha_e₂ hb_e₂ hc_e₂ hBdryTrans hK₁ hK₂ hDisj hSep hua hub huc
    have ha_T : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
    have hb_T : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
    have hc_T : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
    have hd₁_ne : e₁.2 - e₁.1 ≠ (0, 0) := by
      intro h0
      have heq : e₁.1 = e₁.2 := Prod.ext
        (by have := congrArg Prod.fst h0; simp at this; linarith)
        (by have := congrArg Prod.snd h0; simp at this; linarith)
      rcases hK₁ with ⟨z, hzE, hzT⟩
      rw [heq, segment_same, Set.mem_singleton_iff] at hzE
      exact he₁_2 (hzE ▸ hzT)
    have hd₂_ne : e₂.2 - e₂.1 ≠ (0, 0) := by
      intro h0
      have heq : e₂.1 = e₂.2 := Prod.ext
        (by have := congrArg Prod.fst h0; simp at this; linarith)
        (by have := congrArg Prod.snd h0; simp at this; linarith)
      rcases hK₂ with ⟨z, hzE, hzT⟩
      rw [heq, segment_same, Set.mem_singleton_iff] at hzE
      exact he₂_2 (hzE ▸ hzT)
    have hT_acb : triHull2D (a, c, b) = triHull2D (a, b, c) := by
      unfold triHull2D; dsimp only
      congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hD_acb_eq : det2D (c - a) (b - a) = -det2D (b - a) (c - a) := by
      unfold det2D; simp; ring
    have hD_acb : det2D (c - a) (b - a) ≠ 0 := by rw [hD_acb_eq]; exact neg_ne_zero.mpr hD
    have hbary_acb : ∀ q : ℝ × ℝ, bary2DB a c b q = bary2DC a b c q := by
      intro q; unfold bary2DB bary2DC; rw [hD_acb_eq, div_neg, ← neg_div]; congr 1
      unfold det2D; simp; ring
    obtain ⟨m_ac1, hm_ac1_pos, hm_ac1⟩ := exists_base_sliver_margin a b c e₁.1 e₁.2 hD ha_e₁ hc_e₁ hK₁
    obtain ⟨m_ac2, hm_ac2_pos, hm_ac2⟩ := exists_base_sliver_margin a b c e₂.1 e₂.2 hD ha_e₂ hc_e₂ hK₂
    obtain ⟨m_ab1, hm_ab1_pos, hm_ab1⟩ := exists_base_sliver_margin a c b e₁.1 e₁.2 hD_acb ha_e₁ hb_e₁
      (by rwa [hT_acb])
    obtain ⟨m_ab2, hm_ab2_pos, hm_ab2⟩ := exists_base_sliver_margin a c b e₂.1 e₂.2 hD_acb ha_e₂ hb_e₂
      (by rwa [hT_acb])
    obtain ⟨ε₀, hε₀_def⟩ : ∃ x : ℝ, x = min (1 / 5 : ℝ) (min (min m_ac1 m_ac2) (min m_ab1 m_ab2)) :=
      ⟨_, rfl⟩
    have hε₀_pos : 0 < ε₀ := by
      rw [hε₀_def]
      exact lt_min (by norm_num)
        (lt_min (lt_min hm_ac1_pos hm_ac2_pos) (lt_min hm_ab1_pos hm_ab2_pos))
    have hε₀_le_fifth : ε₀ ≤ 1 / 5 := by rw [hε₀_def]; exact min_le_left _ _
    have hε₀_ac1 : ε₀ ≤ m_ac1 := by
      rw [hε₀_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    have hε₀_ac2 : ε₀ ≤ m_ac2 := by
      rw [hε₀_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hε₀_ab1 : ε₀ ≤ m_ab1 := by
      rw [hε₀_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε₀_ab2 : ε₀ ≤ m_ab2 := by
      rw [hε₀_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    clear hε₀_def
    obtain ⟨t_ac, htac_def⟩ : ∃ x : ℝ, x = (c_mid - dot2 u a) / (dot2 u c - dot2 u a) := ⟨_, rfl⟩
    obtain ⟨t_ab, htab_def⟩ : ∃ x : ℝ, x = (c_mid - dot2 u a) / (dot2 u b - dot2 u a) := ⟨_, rfl⟩
    have htac_pos : 0 < t_ac := by rw [htac_def]; exact div_pos (by linarith) (by linarith)
    have htac_lt1 : t_ac < 1 := by rw [htac_def]; exact (div_lt_one (by linarith)).mpr (by linarith)
    have h1_tac : 0 < 1 - t_ac := by linarith
    have htab_pos : 0 < t_ab := by rw [htab_def]; exact div_pos (by linarith) (by linarith)
    have htab_lt1 : t_ab < 1 := by rw [htab_def]; exact (div_lt_one (by linarith)).mpr (by linarith)
    have h1_tab : 0 < 1 - t_ab := by linarith
    obtain ⟨p_ac0, hpac0_def⟩ : ∃ q : ℝ × ℝ, q = (1 - t_ac) • a + t_ac • c := ⟨_, rfl⟩
    obtain ⟨p_ab0, hpab0_def⟩ : ∃ q : ℝ × ℝ, q = (1 - t_ab) • a + t_ab • b := ⟨_, rfl⟩
    have hφ_pac0 : dot2 u p_ac0 = c_mid := by
      rw [hpac0_def, isAff_apply (isAff_dot2 u) a c t_ac, htac_def]
      field_simp [show dot2 u c - dot2 u a ≠ 0 by linarith]; ring
    have hφ_pab0 : dot2 u p_ab0 = c_mid := by
      rw [hpab0_def, isAff_apply (isAff_dot2 u) a b t_ab, htab_def]
      field_simp [show dot2 u b - dot2 u a ≠ 0 by linarith]; ring
    clear htac_def htab_def
    have hpairs_a : ∀ p ∈ ([(p_ac0 - a, p_ab0 - p_ac0),
                            (c - p_ac0, p_ac0 - p_ab0),
                            (p_ab0 - a, p_ac0 - p_ab0),
                            (b - p_ab0, p_ab0 - p_ac0),
                            (p_ac0 - b, p_ab0 - p_ac0)] : List ((ℝ × ℝ) × (ℝ × ℝ))),
        det2D p.1 p.2 ≠ 0 := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · have hid : det2D (p_ac0 - a) (p_ab0 - p_ac0) = -(t_ac * t_ab) * det2D (b - a) (c - a) := by
          rw [hpac0_def, hpab0_def]; unfold det2D
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            Prod.fst_sub, Prod.snd_sub]; ring
        rw [hid]; exact mul_ne_zero (ne_of_lt (neg_neg_of_pos (by positivity))) hD
      · have hid : det2D (c - p_ac0) (p_ac0 - p_ab0) = ((1 - t_ac) * t_ab) * det2D (b - a) (c - a) := by
          rw [hpac0_def, hpab0_def]; unfold det2D
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            Prod.fst_sub, Prod.snd_sub]; ring
        rw [hid]; exact mul_ne_zero (ne_of_gt (by positivity)) hD
      · have hid : det2D (p_ab0 - a) (p_ac0 - p_ab0) = (t_ab * t_ac) * det2D (b - a) (c - a) := by
          rw [hpac0_def, hpab0_def]; unfold det2D
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            Prod.fst_sub, Prod.snd_sub]; ring
        rw [hid]; exact mul_ne_zero (ne_of_gt (by positivity)) hD
      · have hid : det2D (b - p_ab0) (p_ab0 - p_ac0) = -((1 - t_ab) * t_ac) * det2D (b - a) (c - a) := by
          rw [hpac0_def, hpab0_def]; unfold det2D
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            Prod.fst_sub, Prod.snd_sub]; ring
        rw [hid]; exact mul_ne_zero (ne_of_lt (neg_neg_of_pos (by positivity))) hD
      · have hid : det2D (p_ac0 - b) (p_ab0 - p_ac0) = (t_ac * (1 - t_ab)) * det2D (b - a) (c - a) := by
          rw [hpac0_def, hpab0_def]; unfold det2D
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            Prod.fst_sub, Prod.snd_sub]; ring
        rw [hid]; exact mul_ne_zero (ne_of_gt (by positivity)) hD
    obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hε_gen⟩ := exists_generic_eps _ hε₀_pos hd₁_ne hd₂_ne hpairs_a
    clear hpairs_a
    have hε_le_fifth : ε ≤ 1 / 5 := le_trans hε_lt.le hε₀_le_fifth
    have h1_2ε : 0 < 1 - 2 * ε := by linarith
    have h1_ε : 0 < 1 - ε := by linarith
    obtain ⟨p_ac, hpac_def⟩ : ∃ q : ℝ × ℝ, q = (1 - ε) • p_ac0 + ε • p_ab0 := ⟨_, rfl⟩
    obtain ⟨p_ab, hpab_def⟩ : ∃ q : ℝ × ℝ, q = (1 - ε) • p_ab0 + ε • p_ac0 := ⟨_, rfl⟩
    have hφ_pac : dot2 u p_ac = c_mid := by
      rw [hpac_def, isAff_apply (isAff_dot2 u) p_ac0 p_ab0 ε, hφ_pac0, hφ_pab0]; ring
    have hφ_pab : dot2 u p_ab = c_mid := by
      rw [hpab_def, isAff_apply (isAff_dot2 u) p_ab0 p_ac0 ε, hφ_pab0, hφ_pac0]; ring
    obtain ⟨α_ac, hα_ac_def⟩ : ∃ x : ℝ, x = (1 - ε) * (1 - t_ac) + ε * (1 - t_ab) := ⟨_, rfl⟩
    obtain ⟨β_ac, hβ_ac_def⟩ : ∃ x : ℝ, x = ε * t_ab := ⟨_, rfl⟩
    obtain ⟨γ_ac, hγ_ac_def⟩ : ∃ x : ℝ, x = (1 - ε) * t_ac := ⟨_, rfl⟩
    have hα_ac_pos : 0 < α_ac := by rw [hα_ac_def]; positivity
    have hβ_ac_pos : 0 < β_ac := by rw [hβ_ac_def]; positivity
    have hγ_ac_pos : 0 < γ_ac := by rw [hγ_ac_def]; positivity
    have hsum_ac : α_ac + β_ac + γ_ac = 1 := by rw [hα_ac_def, hβ_ac_def, hγ_ac_def]; ring
    have hpac_bary_eq : α_ac • a + β_ac • b + γ_ac • c = p_ac := by
      rw [hα_ac_def, hβ_ac_def, hγ_ac_def, hpac_def, hpac0_def, hpab0_def]
      ext <;> simp <;> ring
    have hpac_int : p_ac ∈ triInt2D (a, b, c) := by
      rw [← hpac_bary_eq]
      exact mem_triInt2D_of_pos hD hα_ac_pos hβ_ac_pos hγ_ac_pos hsum_ac
    have hpac_T : p_ac ∈ triHull2D (a, b, c) := hpac_int.1
    have hbu_pac := bary_unique a b c hD α_ac β_ac γ_ac hsum_ac
    rw [hpac_bary_eq] at hbu_pac
    obtain ⟨α_ab, hα_ab_def⟩ : ∃ x : ℝ, x = (1 - ε) * (1 - t_ab) + ε * (1 - t_ac) := ⟨_, rfl⟩
    obtain ⟨β_ab, hβ_ab_def⟩ : ∃ x : ℝ, x = (1 - ε) * t_ab := ⟨_, rfl⟩
    obtain ⟨γ_ab, hγ_ab_def⟩ : ∃ x : ℝ, x = ε * t_ac := ⟨_, rfl⟩
    have hα_ab_pos : 0 < α_ab := by rw [hα_ab_def]; positivity
    have hβ_ab_pos : 0 < β_ab := by rw [hβ_ab_def]; positivity
    have hγ_ab_pos : 0 < γ_ab := by rw [hγ_ab_def]; positivity
    have hsum_ab : α_ab + β_ab + γ_ab = 1 := by rw [hα_ab_def, hβ_ab_def, hγ_ab_def]; ring
    have hpab_bary_eq : α_ab • a + β_ab • b + γ_ab • c = p_ab := by
      rw [hα_ab_def, hβ_ab_def, hγ_ab_def, hpab_def, hpab0_def, hpac0_def]
      ext <;> simp <;> ring
    have hpab_int : p_ab ∈ triInt2D (a, b, c) := by
      rw [← hpab_bary_eq]
      exact mem_triInt2D_of_pos hD hα_ab_pos hβ_ab_pos hγ_ab_pos hsum_ab
    have hpab_T : p_ab ∈ triHull2D (a, b, c) := hpab_int.1
    have hbu_pab := bary_unique a b c hD α_ab β_ab γ_ab hsum_ab
    rw [hpab_bary_eq] at hbu_pab
    have hpab_ne_pac : p_ab ≠ p_ac := by
      intro heq
      have h1 := hbu_pab.2.1
      have h2 := hbu_pac.2.1
      rw [heq] at h1
      have hbeq : β_ab = β_ac := h1.symm.trans h2
      rw [hβ_ab_def, hβ_ac_def] at hbeq
      have : (1 - 2 * ε) * t_ab = 0 := by linarith
      have hpos : 0 < (1 - 2 * ε) * t_ab := by positivity
      linarith
    have hdet_turn_eq : ∀ p v w : ℝ × ℝ, det2D (v - p) (w - v) = det2D (v - p) (w - p) := by
      intro p v w; unfold det2D; simp; ring
    have hd_a_pac_c : det2D (p_ac - a) (c - a) ≠ 0 := by
      have hid : det2D (p_ac - a) (c - a) = (ε * t_ab) * det2D (b - a) (c - a) := by
        rw [hpac_def, hpac0_def, hpab0_def]; unfold det2D
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]; ring
      rw [hid]; exact mul_ne_zero (ne_of_gt (by positivity)) hD
    have hd_a_pab_pac : det2D (p_ab - a) (p_ac - a) ≠ 0 := by
      have hid : det2D (p_ab - a) (p_ac - a) = ((1 - 2 * ε) * t_ab * t_ac) * det2D (b - a) (c - a) := by
        rw [hpac_def, hpab_def, hpac0_def, hpab0_def]; unfold det2D
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]; ring
      rw [hid]; exact mul_ne_zero (ne_of_gt (by positivity)) hD
    have hd_pab_pac_c : det2D (p_ac - p_ab) (c - p_ac) ≠ 0 := by
      have hid : det2D (p_ac - p_ab) (c - p_ac) =
          -((1 - 2 * ε) * t_ab * (1 - t_ac)) * det2D (b - a) (c - a) := by
        rw [hpac_def, hpab_def, hpac0_def, hpab0_def]; unfold det2D
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]; ring
      rw [hid]; exact mul_ne_zero (ne_of_lt (neg_neg_of_pos (by positivity))) hD
    have hd_a_pab_b : det2D (p_ab - a) (b - a) ≠ 0 := by
      have hid : det2D (p_ab - a) (b - a) = -(ε * t_ac) * det2D (b - a) (c - a) := by
        rw [hpab_def, hpab0_def, hpac0_def]; unfold det2D
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]; ring
      rw [hid]; exact mul_ne_zero (ne_of_lt (neg_neg_of_pos (by positivity))) hD
    have hd_pab_b_pac : det2D (b - p_ab) (p_ac - p_ab) ≠ 0 := by
      have hid : det2D (b - p_ab) (p_ac - p_ab) =
          ((1 - 2 * ε) * (1 - t_ab) * t_ac) * det2D (b - a) (c - a) := by
        rw [hpac_def, hpab_def, hpac0_def, hpab0_def]; unfold det2D
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]; ring
      rw [hid]; exact mul_ne_zero (ne_of_gt (by positivity)) hD
    have hd_b_pac_c : det2D (p_ac - b) (c - b) ≠ 0 := by
      have hid : det2D (p_ac - b) (c - b) = -α_ac * det2D (b - a) (c - a) := by
        rw [hα_ac_def, hpac_def, hpac0_def, hpab0_def]; unfold det2D
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]; ring
      rw [hid]; exact mul_ne_zero (ne_of_lt (neg_neg_of_pos hα_ac_pos)) hD
    have hd_pab_b_c : det2D (b - p_ab) (c - b) ≠ 0 := by
      have hid : det2D (b - p_ab) (c - b) = α_ab * det2D (b - a) (c - a) := by
        rw [hα_ab_def, hpab_def, hpab0_def, hpac0_def]; unfold det2D
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]; ring
      rw [hid]; exact mul_ne_zero (ne_of_gt hα_ab_pos) hD
    have honline_avoid : ∀ q ∈ triHull2D (a, b, c), dot2 u q = c_mid →
        q ∉ segment ℝ e₁.1 e₁.2 ∧ q ∉ segment ℝ e₂.1 e₂.2 := by
      intro q hqT hq_eq
      rcases hSep with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · exact ⟨fun hqE => by linarith [h1 q ⟨hqE, hqT⟩],
               fun hqE => by linarith [h2 q ⟨hqE, hqT⟩]⟩
      · exact ⟨fun hqE => by linarith [h1 q ⟨hqE, hqT⟩],
               fun hqE => by linarith [h2 q ⟨hqE, hqT⟩]⟩
    have gm_b : GoodMid a b c e₁ e₂ b := goodMid_mk (Or.inl rfl) hb_e₁ hb_e₂
    have gm_pac : GoodMid a b c e₁ e₂ p_ac :=
      goodMid_mk (Or.inr hpac_int) (honline_avoid p_ac hpac_T hφ_pac).1
        (honline_avoid p_ac hpac_T hφ_pac).2
    have gm_pab : GoodMid a b c e₁ e₂ p_ab :=
      goodMid_mk (Or.inr hpab_int) (honline_avoid p_ab hpab_T hφ_pab).1
        (honline_avoid p_ab hpab_T hφ_pab).2
    have gs_ac : GoodSeg a b c e₁ e₂ a c :=
      goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj ha_T hc_T)
        (hBdryTrans a c (by simp)).1 (hBdryTrans a c (by simp)).2
    have gs_ab : GoodSeg a b c e₁ e₂ a b :=
      goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj ha_T hb_T)
        (hBdryTrans a b (by simp)).1 (hBdryTrans a b (by simp)).2
    have gs_bc : GoodSeg a b c e₁ e₂ b c :=
      goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj hb_T hc_T)
        (hBdryTrans b c (by simp)).1 (hBdryTrans b c (by simp)).2
    have gs_a_pac : GoodSeg a b c e₁ e₂ a p_ac := by
      have hg := hε_gen (p_ac0 - a, p_ab0 - p_ac0) (by simp)
      have hv : p_ac - a = (p_ac0 - a) + ε • (p_ab0 - p_ac0) := by
        rw [hpac_def]; ext <;> simp <;> ring
      exact goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj ha_T hpac_T)
        (fun _ => hv ▸ hg.1) (fun _ => hv ▸ hg.2)
    have gs_pac_c : GoodSeg a b c e₁ e₂ p_ac c := by
      have hg := hε_gen (c - p_ac0, p_ac0 - p_ab0) (by simp)
      have hv : c - p_ac = (c - p_ac0) + ε • (p_ac0 - p_ab0) := by
        rw [hpac_def]; ext <;> simp <;> ring
      exact goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj hpac_T hc_T)
        (fun _ => hv ▸ hg.1) (fun _ => hv ▸ hg.2)
    have gs_a_pab : GoodSeg a b c e₁ e₂ a p_ab := by
      have hg := hε_gen (p_ab0 - a, p_ac0 - p_ab0) (by simp)
      have hv : p_ab - a = (p_ab0 - a) + ε • (p_ac0 - p_ab0) := by
        rw [hpab_def]; ext <;> simp <;> ring
      exact goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj ha_T hpab_T)
        (fun _ => hv ▸ hg.1) (fun _ => hv ▸ hg.2)
    have gs_pab_b : GoodSeg a b c e₁ e₂ p_ab b := by
      have hg := hε_gen (b - p_ab0, p_ab0 - p_ac0) (by simp)
      have hv : b - p_ab = (b - p_ab0) + ε • (p_ab0 - p_ac0) := by
        rw [hpab_def]; ext <;> simp <;> ring
      exact goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj hpab_T hb_T)
        (fun _ => hv ▸ hg.1) (fun _ => hv ▸ hg.2)
    have gs_b_pac : GoodSeg a b c e₁ e₂ b p_ac := by
      have hg := hε_gen (p_ac0 - b, p_ab0 - p_ac0) (by simp)
      have hv : p_ac - b = (p_ac0 - b) + ε • (p_ab0 - p_ac0) := by
        rw [hpac_def]; ext <;> simp <;> ring
      exact goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj hb_T hpac_T)
        (fun _ => hv ▸ hg.1) (fun _ => hv ▸ hg.2)
    have gs_pab_pac : GoodSeg a b c e₁ e₂ p_ab p_ac := by
      refine goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj hpab_T hpac_T) ?_ ?_
      · rintro ⟨q, hq_seg, hqE⟩
        have hqT : q ∈ triHull2D (a, b, c) :=
          (convex_convexHull ℝ _).segment_subset hpab_T hpac_T hq_seg
        rw [mem_segment_iff_icc] at hq_seg
        rcases hq_seg with ⟨t, _, rfl⟩
        have hqφ : dot2 u ((1 - t) • p_ab + t • p_ac) = c_mid := by
          rw [isAff_apply (isAff_dot2 u) p_ab p_ac t, hφ_pab, hφ_pac]; ring
        exact False.elim ((honline_avoid _ hqT hqφ).1 hqE)
      · rintro ⟨q, hq_seg, hqE⟩
        have hqT : q ∈ triHull2D (a, b, c) :=
          (convex_convexHull ℝ _).segment_subset hpab_T hpac_T hq_seg
        rw [mem_segment_iff_icc] at hq_seg
        rcases hq_seg with ⟨t, _, rfl⟩
        have hqφ : dot2 u ((1 - t) • p_ab + t • p_ac) = c_mid := by
          rw [isAff_apply (isAff_dot2 u) p_ab p_ac t, hφ_pab, hφ_pac]; ring
        exact False.elim ((honline_avoid _ hqT hqφ).2 hqE)
    have hβ_ac_sliv : bary2DB a b c p_ac ≤ ε := by
      rw [hbu_pac.2.1, hβ_ac_def]
      exact mul_le_of_le_one_right hε_pos.le htab_lt1.le
    have hγ_ab_sliv : bary2DB a c b p_ab ≤ ε := by
      rw [hbary_acb, hbu_pab.2.2, hγ_ab_def]
      exact mul_le_of_le_one_right hε_pos.le htac_lt1.le
    obtain ⟨δ_a, hδa_def⟩ : ∃ x : ℝ, x = (1 - 2 * ε) * t_ab * t_ac := ⟨_, rfl⟩
    have hδa_pos : 0 < δ_a := by rw [hδa_def]; positivity
    have hδa_lt_tac : δ_a < t_ac := by
      rw [hδa_def]
      have : (1 - 2 * ε) * t_ab < 1 :=
        lt_of_lt_of_le (mul_lt_of_lt_one_right h1_2ε htab_lt1) (by linarith)
      nlinarith
    have hneg_tab_lt : -t_ab < -δ_a := by
      rw [hδa_def]
      have : (1 - 2 * ε) * t_ac < 1 :=
        lt_of_lt_of_le (mul_lt_of_lt_one_right h1_2ε htac_lt1) (by linarith)
      nlinarith
    have hbu_a := bary_unique a b c hD 1 0 0 (by norm_num)
    have hbu_b := bary_unique a b c hD 0 1 0 (by norm_num)
    have hbu_c := bary_unique a b c hD 0 0 1 (by norm_num)
    simp only [one_smul, zero_smul, add_zero, zero_add] at hbu_a hbu_b hbu_c
    obtain ⟨ψ_a, hψa_def⟩ : ∃ f : ℝ × ℝ → ℝ,
        f = fun q => t_ac * bary2DB a b c q - t_ab * bary2DC a b c q := ⟨_, rfl⟩
    have hAff_ψa : IsAff ψ_a := by
      apply isAff_mk; intro x y t; rw [hψa_def]; dsimp only
      rw [isAff_apply (isAff_baryB a b c) x y t, isAff_apply (isAff_baryC a b c) x y t]; ring
    have hψa_a : ψ_a a = 0 := by rw [hψa_def]; dsimp only; rw [hbu_a.2.1, hbu_a.2.2]; ring
    have hψa_b : ψ_a b = t_ac := by rw [hψa_def]; dsimp only; rw [hbu_b.2.1, hbu_b.2.2]; ring
    have hψa_c : ψ_a c = -t_ab := by rw [hψa_def]; dsimp only; rw [hbu_c.2.1, hbu_c.2.2]; ring
    have hψa_pab : ψ_a p_ab = δ_a := by
      rw [hψa_def, hδa_def]; dsimp only; rw [hbu_pab.2.1, hbu_pab.2.2, hβ_ab_def, hγ_ab_def]; ring
    have hψa_pac : ψ_a p_ac = -δ_a := by
      rw [hψa_def, hδa_def]; dsimp only; rw [hbu_pac.2.1, hbu_pac.2.2, hβ_ac_def, hγ_ac_def]; ring
    obtain ⟨L_bac, hLbac_def⟩ : ∃ f : ℝ × ℝ → ℝ,
        f = fun q => γ_ac * bary2DA a b c q - α_ac * bary2DC a b c q := ⟨_, rfl⟩
    have hAff_Lbac : IsAff L_bac := by
      apply isAff_mk; intro x y t; rw [hLbac_def]; dsimp only
      rw [isAff_apply (isAff_baryA a b c) x y t, isAff_apply (isAff_baryC a b c) x y t]; ring
    have hLbac_b : L_bac b = 0 := by rw [hLbac_def]; dsimp only; rw [hbu_b.1, hbu_b.2.2]; ring
    have hLbac_pac : L_bac p_ac = 0 := by
      rw [hLbac_def]; dsimp only; rw [hbu_pac.1, hbu_pac.2.2]; ring
    have hLbac_c : L_bac c = -α_ac := by rw [hLbac_def]; dsimp only; rw [hbu_c.1, hbu_c.2.2]; ring
    have hLbac_a : L_bac a = γ_ac := by rw [hLbac_def]; dsimp only; rw [hbu_a.1, hbu_a.2.2]; ring
    have hLbac_pab_pos : 0 < L_bac p_ab := by
      have heq : L_bac p_ab = (1 - 2 * ε) * t_ac * (1 - t_ab) := by
        rw [hLbac_def]; dsimp only
        rw [hbu_pab.1, hbu_pab.2.2, hα_ab_def, hγ_ab_def, hα_ac_def, hγ_ac_def]; ring
      rw [heq]; positivity
    obtain ⟨L_ab, hLab_def⟩ : ∃ f : ℝ × ℝ → ℝ,
        f = fun q => α_ab * bary2DC a b c q - γ_ab * bary2DA a b c q := ⟨_, rfl⟩
    have hAff_Lab : IsAff L_ab := by
      apply isAff_mk; intro x y t; rw [hLab_def]; dsimp only
      rw [isAff_apply (isAff_baryC a b c) x y t, isAff_apply (isAff_baryA a b c) x y t]; ring
    have hLab_a : L_ab a = -γ_ab := by rw [hLab_def]; dsimp only; rw [hbu_a.1, hbu_a.2.2]; ring
    have hLab_pab : L_ab p_ab = 0 := by
      rw [hLab_def]; dsimp only; rw [hbu_pab.1, hbu_pab.2.2]; ring
    have hLab_b : L_ab b = 0 := by rw [hLab_def]; dsimp only; rw [hbu_b.1, hbu_b.2.2]; ring
    have hLab_c : L_ab c = α_ab := by rw [hLab_def]; dsimp only; rw [hbu_c.1, hbu_c.2.2]; ring
    clear hpac0_def hpab0_def hpac_def hpab_def hε_gen
      hα_ac_def hβ_ac_def hγ_ac_def hα_ab_def hβ_ab_def hγ_ab_def
      hδa_def hψa_def hLbac_def hLab_def
      hpac_bary_eq hpab_bary_eq hbu_pac hbu_pab hbu_a hbu_b hbu_c
    have disj1_of_le : ∀ {p0 p1 p2 : ℝ × ℝ},
        p0 ∈ triHull2D (a, b, c) → p1 ∈ triHull2D (a, b, c) → p2 ∈ triHull2D (a, b, c) →
        dot2 u p0 ≤ c_mid → dot2 u p1 ≤ c_mid → dot2 u p2 ≤ c_mid →
        (segment ℝ e₁.1 e₁.2 ∩ triHull2D (p0, p1, p2)).Nonempty →
        ¬ (segment ℝ e₂.1 e₂.2 ∩ triHull2D (p0, p1, p2)).Nonempty := by
      intro p0 p1 p2 h0 h1 h2 hl0 hl1 hl2 ⟨z1, hz1E, hz1T⟩ ⟨z2, hz2E, hz2T⟩
      have hSub := triHull2D_sub h0 h1 h2
      have hz1_le := aff_le_triHull (isAff_dot2 u) hl0 hl1 hl2 z1 hz1T
      have hz2_le := aff_le_triHull (isAff_dot2 u) hl0 hl1 hl2 z2 hz2T
      rcases hSep with ⟨_, hk2⟩ | ⟨_, hk1⟩
      · linarith [hk2 z2 ⟨hz2E, hSub hz2T⟩]
      · linarith [hk1 z1 ⟨hz1E, hSub hz1T⟩]
    have disj1_of_ge : ∀ {p0 p1 p2 : ℝ × ℝ},
        p0 ∈ triHull2D (a, b, c) → p1 ∈ triHull2D (a, b, c) → p2 ∈ triHull2D (a, b, c) →
        c_mid ≤ dot2 u p0 → c_mid ≤ dot2 u p1 → c_mid ≤ dot2 u p2 →
        (segment ℝ e₁.1 e₁.2 ∩ triHull2D (p0, p1, p2)).Nonempty →
        ¬ (segment ℝ e₂.1 e₂.2 ∩ triHull2D (p0, p1, p2)).Nonempty := by
      intro p0 p1 p2 h0 h1 h2 hg0 hg1 hg2 ⟨z1, hz1E, hz1T⟩ ⟨z2, hz2E, hz2T⟩
      have hSub := triHull2D_sub h0 h1 h2
      have hz1_ge := aff_ge_triHull (isAff_dot2 u) hg0 hg1 hg2 z1 hz1T
      have hz2_ge := aff_ge_triHull (isAff_dot2 u) hg0 hg1 hg2 z2 hz2T
      rcases hSep with ⟨hk1, _⟩ | ⟨hk2, _⟩
      · linarith [hk1 z1 ⟨hz1E, hSub hz1T⟩]
      · linarith [hk2 z2 ⟨hz2E, hSub hz2T⟩]
    have hdisj_apab_pacc : Disjoint (segment ℝ a p_ab) (segment ℝ p_ac c) := by
      refine (seg_disj_lt_le hAff_ψa (γ := 0) (by linarith) (by linarith) ?_).symm
      intro z hz
      rw [mem_segment_iff_icc] at hz
      rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rw [isAff_apply hAff_ψa a p_ab t, hψa_a, hψa_pab]; nlinarith
    have hdisj_pabb_pacc : Disjoint (segment ℝ p_ab b) (segment ℝ p_ac c) := by
      refine (seg_disj_lt_le hAff_ψa (γ := 0) (by linarith) (by linarith) ?_).symm
      intro z hz
      rw [mem_segment_iff_icc] at hz
      rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rw [isAff_apply hAff_ψa p_ab b t, hψa_pab, hψa_b]; nlinarith
    have hdisj_apab_bpac : Disjoint (segment ℝ a p_ab) (segment ℝ b p_ac) :=
      seg_disj_touch_ne (isAff_dot2 u) hua hφ_pab hub hφ_pac hpab_ne_pac
    have hdisj_apab_bc : Disjoint (segment ℝ a p_ab) (segment ℝ b c) := by
      refine (seg_disj_gt_ge (isAff_dot2 u) (γ := c_mid) hub huc ?_).symm
      intro z hz
      rw [mem_segment_iff_icc] at hz
      rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rw [isAff_apply (isAff_dot2 u) a p_ab t, hφ_pab]; nlinarith
    have hac_ne : a ≠ c := by rintro rfl; apply hD; unfold det2D; simp
    have hVC0 : Valid2DChain a b c e₁ e₂ [a, c] := mkValidChain2 hac_ne gs_ac
    have hVC1 : Valid2DChain a b c e₁ e₂ [a, p_ac, c] :=
      mkValidChain3 (by rwa [hdet_turn_eq]) gm_pac gs_a_pac gs_pac_c
    have hVC2 : Valid2DChain a b c e₁ e₂ [a, p_ab, p_ac, c] :=
      mkValidChain4 (by rwa [hdet_turn_eq]) hd_pab_pac_c hdisj_apab_pacc
        gm_pab gm_pac gs_a_pab gs_pab_pac gs_pac_c
    have hVC3 : Valid2DChain a b c e₁ e₂ [a, p_ab, b, p_ac, c] :=
      mkValidChain5 (by rwa [hdet_turn_eq]) (by rwa [hdet_turn_eq]) (by rwa [hdet_turn_eq])
        hdisj_apab_bpac hdisj_apab_pacc hdisj_pabb_pacc
        gm_pab gm_b gm_pac gs_a_pab gs_pab_b gs_b_pac gs_pac_c
    have hVC4 : Valid2DChain a b c e₁ e₂ [a, p_ab, b, c] :=
      mkValidChain4 (by rwa [hdet_turn_eq]) hd_pab_b_c hdisj_apab_bc
        gm_pab gm_b gs_a_pab gs_pab_b gs_bc
    have hVC5 : Valid2DChain a b c e₁ e₂ [a, b, c] :=
      mkValidChain3 (by rwa [hdet_turn_eq]) gm_b gs_ab gs_bc
    have hStep1 : Valid2DSubTriStep a b c e₁ e₂ [a, c] [a, p_ac, c] := by
      have hSub := triHull2D_sub ha_T hpac_T hc_T
      refine ⟨hVC0, hVC1, [], [], a, p_ac, c, rfl, rfl, hd_a_pac_c,
        stepNonInc_00 a c (triHull2D (a, p_ac, c)),
        Or.inr (Or.inl ⟨hm_ac1 p_ac hpac_T (by linarith),
                        hm_ac2 p_ac hpac_T (by linarith),
                        hDisj.mono (Set.inter_subset_inter_right _ hSub)
                                   (Set.inter_subset_inter_right _ hSub)⟩)⟩
    have hStep2 : Valid2DSubTriStep a b c e₁ e₂ [a, p_ac, c] [a, p_ab, p_ac, c] := by
      have hpacc_inter : segment ℝ p_ac c ∩ triHull2D (a, p_ab, p_ac) = {p_ac} :=
        seg_inter_left_ge (isAff_dot2 u) (subset_convexHull ℝ _ (by simp)) hφ_pac huc
          (aff_le_triHull (isAff_dot2 u) hua.le hφ_pab.le hφ_pac.le)
      exact ⟨hVC1, hVC2, [], [c], a, p_ab, p_ac, rfl, rfl, hd_a_pab_pac,
        stepNonInc_01 a p_ac c _ hpacc_inter,
        Or.inl (disj1_of_le ha_T hpab_T hpac_T hua.le hφ_pab.le hφ_pac.le)⟩
    have hStep3 : Valid2DSubTriStep a b c e₁ e₂ [a, p_ab, p_ac, c] [a, p_ab, b, p_ac, c] := by
      have hapab_inter : segment ℝ a p_ab ∩ triHull2D (p_ab, b, p_ac) = {p_ab} :=
        seg_inter_right_le (isAff_dot2 u) (subset_convexHull ℝ _ (by simp)) hua hφ_pab
          (aff_ge_triHull (isAff_dot2 u) hφ_pab.ge hub.le hφ_pac.ge)
      have hpacc_inter : segment ℝ p_ac c ∩ triHull2D (p_ab, b, p_ac) = {p_ac} :=
        seg_inter_left_le hAff_ψa (subset_convexHull ℝ _ (by simp)) hψa_pac
          (by rw [hψa_c]; exact hneg_tab_lt)
          (aff_ge_triHull hAff_ψa (by linarith) (by linarith) (by linarith))
      exact ⟨hVC2, hVC3, [a], [c], p_ab, b, p_ac, rfl, rfl, hd_pab_b_pac,
        stepNonInc_11 a p_ab p_ac c _ hapab_inter hpacc_inter,
        Or.inl (disj1_of_ge hpab_T hb_T hpac_T hφ_pab.ge hub.le hφ_pac.ge)⟩
    have hStep4 : Valid2DSubTriStep a b c e₁ e₂ [a, p_ab, b, c] [a, p_ab, b, p_ac, c] := by
      have hT4_le : ∀ q ∈ triHull2D (b, p_ac, c), L_bac q ≤ 0 :=
        aff_le_triHull hAff_Lbac (by linarith) (by linarith) (by linarith)
      have hapab_disj : Disjoint (segment ℝ a p_ab) (triHull2D (b, p_ac, c)) :=
        seg_disj_gt_ge hAff_Lbac (by linarith) hLbac_pab_pos hT4_le
      have hpabb_inter : segment ℝ p_ab b ∩ triHull2D (b, p_ac, c) = {b} :=
        seg_inter_right_ge hAff_Lbac (subset_convexHull ℝ _ (by simp)) hLbac_pab_pos hLbac_b hT4_le
      exact ⟨hVC4, hVC3, [a, p_ab], [], b, p_ac, c, rfl, rfl, hd_b_pac_c,
        stepNonInc_20 a p_ab b c _ hapab_disj hpabb_inter,
        Or.inl (disj1_of_ge hb_T hpac_T hc_T hub.le hφ_pac.ge huc.le)⟩
    have hStep5 : Valid2DSubTriStep a b c e₁ e₂ [a, b, c] [a, p_ab, b, c] := by
      have hT5_le : ∀ q ∈ triHull2D (a, p_ab, b), L_ab q ≤ 0 :=
        aff_le_triHull hAff_Lab (by linarith) (by linarith) (by linarith)
      have hbc_inter : segment ℝ b c ∩ triHull2D (a, p_ab, b) = {b} :=
        seg_inter_left_ge hAff_Lab (subset_convexHull ℝ _ (by simp)) hLab_b
          (by rw [hLab_c]; exact hα_ab_pos) hT5_le
      have hSub := triHull2D_sub ha_T hpab_T hb_T
      exact ⟨hVC5, hVC4, [], [c], a, p_ab, b, rfl, rfl, hd_a_pab_b,
        stepNonInc_01 a b c _ hbc_inter,
        Or.inr (Or.inl ⟨hm_ab1 p_ab (by rwa [hT_acb]) (by linarith),
                        hm_ab2 p_ab (by rwa [hT_acb]) (by linarith),
                        hDisj.mono (Set.inter_subset_inter_right _ hSub)
                                   (Set.inter_subset_inter_right _ hSub)⟩)⟩
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (Or.inl hStep1))
      (Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (Or.inl hStep2))
        (Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (Or.inl hStep3))
          (Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single (Or.inr hStep4))
            (Relation.ReflTransGen.single (Or.inr hStep5)))))

  have s5_apex : ∀ (a b c : ℝ × ℝ) (e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ)) (u : ℝ × ℝ) (c_mid : ℝ),
      det2D (b - a) (c - a) ≠ 0 →
      e₁.1 ∉ triHull2D (a, b, c) → e₁.2 ∉ triHull2D (a, b, c) →
      e₂.1 ∉ triHull2D (a, b, c) → e₂.2 ∉ triHull2D (a, b, c) →
      a ∉ segment ℝ e₁.1 e₁.2 → b ∉ segment ℝ e₁.1 e₁.2 → c ∉ segment ℝ e₁.1 e₁.2 →
      a ∉ segment ℝ e₂.1 e₂.2 → b ∉ segment ℝ e₂.1 e₂.2 → c ∉ segment ℝ e₂.1 e₂.2 →
      (∀ p q : ℝ × ℝ, (p, q) ∈ ([(a, c), (a, b), (b, c)] : List ((ℝ × ℝ) × (ℝ × ℝ))) →
        ((segment ℝ p q ∩ segment ℝ e₁.1 e₁.2).Nonempty → det2D (q - p) (e₁.2 - e₁.1) ≠ 0) ∧
        ((segment ℝ p q ∩ segment ℝ e₂.1 e₂.2).Nonempty → det2D (q - p) (e₂.2 - e₂.1) ≠ 0)) →
      (segment ℝ e₁.1 e₁.2 ∩ triHull2D (a, b, c)).Nonempty →
      (segment ℝ e₂.1 e₂.2 ∩ triHull2D (a, b, c)).Nonempty →
      Disjoint (segment ℝ e₁.1 e₁.2 ∩ triHull2D (a, b, c))
               (segment ℝ e₂.1 e₂.2 ∩ triHull2D (a, b, c)) →
      (((∀ z ∈ segment ℝ e₁.1 e₁.2 ∩ triHull2D (a, b, c), dot2 u z < c_mid) ∧
        (∀ z ∈ segment ℝ e₂.1 e₂.2 ∩ triHull2D (a, b, c), c_mid < dot2 u z)) ∨
       ((∀ z ∈ segment ℝ e₂.1 e₂.2 ∩ triHull2D (a, b, c), dot2 u z < c_mid) ∧
        (∀ z ∈ segment ℝ e₁.1 e₁.2 ∩ triHull2D (a, b, c), c_mid < dot2 u z))) →
      dot2 u b < c_mid → c_mid < dot2 u a → c_mid < dot2 u c →
      Relation.ReflTransGen (SymValid2DSubTriStep a b c e₁ e₂) [a, c] [a, b, c] := by
    intro a b c e₁ e₂ u c_mid hD he₁_1 he₁_2 he₂_1 he₂_2
      ha_e₁ hb_e₁ hc_e₁ ha_e₂ hb_e₂ hc_e₂ hBdryTrans hK₁ hK₂ hDisj hSep hub hua huc
    have ha_T : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
    have hb_T : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
    have hc_T : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
    have hd₁_ne : e₁.2 - e₁.1 ≠ (0, 0) := by
      intro h0
      have heq : e₁.1 = e₁.2 := Prod.ext
        (by have := congrArg Prod.fst h0; simp at this; linarith)
        (by have := congrArg Prod.snd h0; simp at this; linarith)
      rcases hK₁ with ⟨z, hzE, hzT⟩
      rw [heq, segment_same, Set.mem_singleton_iff] at hzE
      exact he₁_2 (hzE ▸ hzT)
    have hd₂_ne : e₂.2 - e₂.1 ≠ (0, 0) := by
      intro h0
      have heq : e₂.1 = e₂.2 := Prod.ext
        (by have := congrArg Prod.fst h0; simp at this; linarith)
        (by have := congrArg Prod.snd h0; simp at this; linarith)
      rcases hK₂ with ⟨z, hzE, hzT⟩
      rw [heq, segment_same, Set.mem_singleton_iff] at hzE
      exact he₂_2 (hzE ▸ hzT)
    have hT_acb : triHull2D (a, c, b) = triHull2D (a, b, c) := by
      unfold triHull2D; dsimp only
      congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hD_acb_eq : det2D (c - a) (b - a) = -det2D (b - a) (c - a) := by
      unfold det2D; simp; ring
    have hD_acb : det2D (c - a) (b - a) ≠ 0 := by rw [hD_acb_eq]; exact neg_ne_zero.mpr hD
    have hbary_acb : ∀ q : ℝ × ℝ, bary2DB a c b q = bary2DC a b c q := by
      intro q; unfold bary2DB bary2DC; rw [hD_acb_eq, div_neg, ← neg_div]; congr 1
      unfold det2D; simp; ring
    have hT_bac : triHull2D (b, a, c) = triHull2D (a, b, c) := by
      unfold triHull2D; dsimp only
      congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hD_bac_eq : det2D (a - b) (c - b) = -det2D (b - a) (c - a) := by
      unfold det2D; simp; ring
    have hD_bac : det2D (a - b) (c - b) ≠ 0 := by rw [hD_bac_eq]; exact neg_ne_zero.mpr hD
    have hbary_bac : ∀ q : ℝ × ℝ, bary2DB b a c q = bary2DA a b c q := by
      intro q; unfold bary2DB bary2DA; rw [hD_bac_eq, div_neg, ← neg_div]; congr 1
      unfold det2D; simp; ring
    obtain ⟨m_ab1, hm_ab1_pos, hm_ab1⟩ := exists_base_sliver_margin a c b e₁.1 e₁.2 hD_acb ha_e₁ hb_e₁
      (by rwa [hT_acb])
    obtain ⟨m_ab2, hm_ab2_pos, hm_ab2⟩ := exists_base_sliver_margin a c b e₂.1 e₂.2 hD_acb ha_e₂ hb_e₂
      (by rwa [hT_acb])
    obtain ⟨m_bc1, hm_bc1_pos, hm_bc1⟩ := exists_base_sliver_margin b a c e₁.1 e₁.2 hD_bac hb_e₁ hc_e₁
      (by rwa [hT_bac])
    obtain ⟨m_bc2, hm_bc2_pos, hm_bc2⟩ := exists_base_sliver_margin b a c e₂.1 e₂.2 hD_bac hb_e₂ hc_e₂
      (by rwa [hT_bac])
    obtain ⟨ε₀, hε₀_def⟩ : ∃ x : ℝ, x = min (1 / 5 : ℝ) (min (min m_ab1 m_ab2) (min m_bc1 m_bc2)) :=
      ⟨_, rfl⟩
    have hε₀_pos : 0 < ε₀ := by
      rw [hε₀_def]
      exact lt_min (by norm_num)
        (lt_min (lt_min hm_ab1_pos hm_ab2_pos) (lt_min hm_bc1_pos hm_bc2_pos))
    have hε₀_le_fifth : ε₀ ≤ 1 / 5 := by rw [hε₀_def]; exact min_le_left _ _
    have hε₀_ab1 : ε₀ ≤ m_ab1 := by
      rw [hε₀_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    have hε₀_ab2 : ε₀ ≤ m_ab2 := by
      rw [hε₀_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hε₀_bc1 : ε₀ ≤ m_bc1 := by
      rw [hε₀_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε₀_bc2 : ε₀ ≤ m_bc2 := by
      rw [hε₀_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    clear hε₀_def
    obtain ⟨s_ab, hsab_def⟩ : ∃ x : ℝ, x = (c_mid - dot2 u b) / (dot2 u a - dot2 u b) := ⟨_, rfl⟩
    obtain ⟨s_bc, hsbc_def⟩ : ∃ x : ℝ, x = (c_mid - dot2 u b) / (dot2 u c - dot2 u b) := ⟨_, rfl⟩
    have hsab_pos : 0 < s_ab := by rw [hsab_def]; exact div_pos (by linarith) (by linarith)
    have hsab_lt1 : s_ab < 1 := by rw [hsab_def]; exact (div_lt_one (by linarith)).mpr (by linarith)
    have h1_sab : 0 < 1 - s_ab := by linarith
    have hsbc_pos : 0 < s_bc := by rw [hsbc_def]; exact div_pos (by linarith) (by linarith)
    have hsbc_lt1 : s_bc < 1 := by rw [hsbc_def]; exact (div_lt_one (by linarith)).mpr (by linarith)
    have h1_sbc : 0 < 1 - s_bc := by linarith
    obtain ⟨p_ab0, hpab0_def⟩ : ∃ q : ℝ × ℝ, q = (1 - s_ab) • b + s_ab • a := ⟨_, rfl⟩
    obtain ⟨p_bc0, hpbc0_def⟩ : ∃ q : ℝ × ℝ, q = (1 - s_bc) • b + s_bc • c := ⟨_, rfl⟩
    have hφ_pab0 : dot2 u p_ab0 = c_mid := by
      rw [hpab0_def, isAff_apply (isAff_dot2 u) b a s_ab, hsab_def]
      field_simp [show dot2 u a - dot2 u b ≠ 0 by linarith]; ring
    have hφ_pbc0 : dot2 u p_bc0 = c_mid := by
      rw [hpbc0_def, isAff_apply (isAff_dot2 u) b c s_bc, hsbc_def]
      field_simp [show dot2 u c - dot2 u b ≠ 0 by linarith]; ring
    clear hsab_def hsbc_def
    have hpairs_b : ∀ p ∈ ([(p_ab0 - a, p_bc0 - p_ab0),
                            (c - p_ab0, p_ab0 - p_bc0),
                            (c - p_bc0, p_bc0 - p_ab0),
                            (b - p_ab0, p_ab0 - p_bc0),
                            (p_bc0 - b, p_ab0 - p_bc0)] : List ((ℝ × ℝ) × (ℝ × ℝ))),
        det2D p.1 p.2 ≠ 0 := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · have hid : det2D (p_ab0 - a) (p_bc0 - p_ab0) =
            ((1 - s_ab) * s_bc) * det2D (b - a) (c - a) := by
          rw [hpab0_def, hpbc0_def]; unfold det2D
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            Prod.fst_sub, Prod.snd_sub]; ring
        rw [hid]; exact mul_ne_zero (ne_of_gt (by positivity)) hD
      · have hid : det2D (c - p_ab0) (p_ab0 - p_bc0) =
            (s_ab * (1 - s_bc)) * det2D (b - a) (c - a) := by
          rw [hpab0_def, hpbc0_def]; unfold det2D
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            Prod.fst_sub, Prod.snd_sub]; ring
        rw [hid]; exact mul_ne_zero (ne_of_gt (by positivity)) hD
      · have hid : det2D (c - p_bc0) (p_bc0 - p_ab0) =
            -((1 - s_bc) * s_ab) * det2D (b - a) (c - a) := by
          rw [hpab0_def, hpbc0_def]; unfold det2D
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            Prod.fst_sub, Prod.snd_sub]; ring
        rw [hid]; exact mul_ne_zero (ne_of_lt (neg_neg_of_pos (by positivity))) hD
      · have hid : det2D (b - p_ab0) (p_ab0 - p_bc0) =
            -(s_ab * s_bc) * det2D (b - a) (c - a) := by
          rw [hpab0_def, hpbc0_def]; unfold det2D
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            Prod.fst_sub, Prod.snd_sub]; ring
        rw [hid]; exact mul_ne_zero (ne_of_lt (neg_neg_of_pos (by positivity))) hD
      · have hid : det2D (p_bc0 - b) (p_ab0 - p_bc0) =
            (s_ab * s_bc) * det2D (b - a) (c - a) := by
          rw [hpab0_def, hpbc0_def]; unfold det2D
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            Prod.fst_sub, Prod.snd_sub]; ring
        rw [hid]; exact mul_ne_zero (ne_of_gt (by positivity)) hD
    obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hε_gen⟩ := exists_generic_eps _ hε₀_pos hd₁_ne hd₂_ne hpairs_b
    clear hpairs_b
    have hε_le_fifth : ε ≤ 1 / 5 := le_trans hε_lt.le hε₀_le_fifth
    have h1_2ε : 0 < 1 - 2 * ε := by linarith
    have h1_ε : 0 < 1 - ε := by linarith
    obtain ⟨p_ab, hpab_def⟩ : ∃ q : ℝ × ℝ, q = (1 - ε) • p_ab0 + ε • p_bc0 := ⟨_, rfl⟩
    obtain ⟨p_bc, hpbc_def⟩ : ∃ q : ℝ × ℝ, q = (1 - ε) • p_bc0 + ε • p_ab0 := ⟨_, rfl⟩
    have hφ_pab : dot2 u p_ab = c_mid := by
      rw [hpab_def, isAff_apply (isAff_dot2 u) p_ab0 p_bc0 ε, hφ_pab0, hφ_pbc0]; ring
    have hφ_pbc : dot2 u p_bc = c_mid := by
      rw [hpbc_def, isAff_apply (isAff_dot2 u) p_bc0 p_ab0 ε, hφ_pbc0, hφ_pab0]; ring
    obtain ⟨α_ab, hα_ab_def⟩ : ∃ x : ℝ, x = (1 - ε) * s_ab := ⟨_, rfl⟩
    obtain ⟨β_ab, hβ_ab_def⟩ : ∃ x : ℝ, x = (1 - ε) * (1 - s_ab) + ε * (1 - s_bc) := ⟨_, rfl⟩
    obtain ⟨γ_ab, hγ_ab_def⟩ : ∃ x : ℝ, x = ε * s_bc := ⟨_, rfl⟩
    have hα_ab_pos : 0 < α_ab := by rw [hα_ab_def]; positivity
    have hβ_ab_pos : 0 < β_ab := by rw [hβ_ab_def]; positivity
    have hγ_ab_pos : 0 < γ_ab := by rw [hγ_ab_def]; positivity
    have hsum_ab : α_ab + β_ab + γ_ab = 1 := by rw [hα_ab_def, hβ_ab_def, hγ_ab_def]; ring
    have hpab_bary_eq : α_ab • a + β_ab • b + γ_ab • c = p_ab := by
      rw [hα_ab_def, hβ_ab_def, hγ_ab_def, hpab_def, hpab0_def, hpbc0_def]
      ext <;> simp <;> ring
    have hpab_int : p_ab ∈ triInt2D (a, b, c) := by
      rw [← hpab_bary_eq]
      exact mem_triInt2D_of_pos hD hα_ab_pos hβ_ab_pos hγ_ab_pos hsum_ab
    have hpab_T : p_ab ∈ triHull2D (a, b, c) := hpab_int.1
    have hbu_pab := bary_unique a b c hD α_ab β_ab γ_ab hsum_ab
    rw [hpab_bary_eq] at hbu_pab
    obtain ⟨α_bc, hα_bc_def⟩ : ∃ x : ℝ, x = ε * s_ab := ⟨_, rfl⟩
    obtain ⟨β_bc, hβ_bc_def⟩ : ∃ x : ℝ, x = (1 - ε) * (1 - s_bc) + ε * (1 - s_ab) := ⟨_, rfl⟩
    obtain ⟨γ_bc, hγ_bc_def⟩ : ∃ x : ℝ, x = (1 - ε) * s_bc := ⟨_, rfl⟩
    have hα_bc_pos : 0 < α_bc := by rw [hα_bc_def]; positivity
    have hβ_bc_pos : 0 < β_bc := by rw [hβ_bc_def]; positivity
    have hγ_bc_pos : 0 < γ_bc := by rw [hγ_bc_def]; positivity
    have hsum_bc : α_bc + β_bc + γ_bc = 1 := by rw [hα_bc_def, hβ_bc_def, hγ_bc_def]; ring
    have hpbc_bary_eq : α_bc • a + β_bc • b + γ_bc • c = p_bc := by
      rw [hα_bc_def, hβ_bc_def, hγ_bc_def, hpbc_def, hpbc0_def, hpab0_def]
      ext <;> simp <;> ring
    have hpbc_int : p_bc ∈ triInt2D (a, b, c) := by
      rw [← hpbc_bary_eq]
      exact mem_triInt2D_of_pos hD hα_bc_pos hβ_bc_pos hγ_bc_pos hsum_bc
    have hpbc_T : p_bc ∈ triHull2D (a, b, c) := hpbc_int.1
    have hbu_pbc := bary_unique a b c hD α_bc β_bc γ_bc hsum_bc
    rw [hpbc_bary_eq] at hbu_pbc
    have hdet_turn_eq : ∀ p v w : ℝ × ℝ, det2D (v - p) (w - v) = det2D (v - p) (w - p) := by
      intro p v w; unfold det2D; simp; ring
    have hd_a_pab_c : det2D (p_ab - a) (c - a) ≠ 0 := by
      have hid : det2D (p_ab - a) (c - a) = β_ab * det2D (b - a) (c - a) := by
        rw [hβ_ab_def, hpab_def, hpab0_def, hpbc0_def]; unfold det2D
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]; ring
      rw [hid]; exact mul_ne_zero (ne_of_gt hβ_ab_pos) hD
    have hd_a_pab_pbc : det2D (p_ab - a) (p_bc - p_ab) ≠ 0 := by
      have hid : det2D (p_ab - a) (p_bc - p_ab) =
          ((1 - 2 * ε) * (1 - s_ab) * s_bc) * det2D (b - a) (c - a) := by
        rw [hpab_def, hpbc_def, hpab0_def, hpbc0_def]; unfold det2D
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]; ring
      rw [hid]; exact mul_ne_zero (ne_of_gt (by positivity)) hD
    have hd_pab_pbc_c : det2D (p_bc - p_ab) (c - p_ab) ≠ 0 := by
      have hid : det2D (p_bc - p_ab) (c - p_ab) =
          ((1 - 2 * ε) * s_ab * (1 - s_bc)) * det2D (b - a) (c - a) := by
        rw [hpab_def, hpbc_def, hpab0_def, hpbc0_def]; unfold det2D
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]; ring
      rw [hid]; exact mul_ne_zero (ne_of_gt (by positivity)) hD
    have hd_a_pab_b : det2D (p_ab - a) (b - a) ≠ 0 := by
      have hid : det2D (p_ab - a) (b - a) = -(ε * s_bc) * det2D (b - a) (c - a) := by
        rw [hpab_def, hpab0_def, hpbc0_def]; unfold det2D
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]; ring
      rw [hid]; exact mul_ne_zero (ne_of_lt (neg_neg_of_pos (by positivity))) hD
    have hd_pab_b_pbc : det2D (b - p_ab) (p_bc - p_ab) ≠ 0 := by
      have hid : det2D (b - p_ab) (p_bc - p_ab) =
          ((1 - 2 * ε) * s_ab * s_bc) * det2D (b - a) (c - a) := by
        rw [hpab_def, hpbc_def, hpab0_def, hpbc0_def]; unfold det2D
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]; ring
      rw [hid]; exact mul_ne_zero (ne_of_gt (by positivity)) hD
    have hd_b_pbc_c : det2D (p_bc - b) (c - b) ≠ 0 := by
      have hid : det2D (p_bc - b) (c - b) = -(ε * s_ab) * det2D (b - a) (c - a) := by
        rw [hpbc_def, hpbc0_def, hpab0_def]; unfold det2D
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]; ring
      rw [hid]; exact mul_ne_zero (ne_of_lt (neg_neg_of_pos (by positivity))) hD
    have hd_a_b_pbc : det2D (b - a) (p_bc - b) ≠ 0 := by
      have hid : det2D (b - a) (p_bc - b) = ((1 - ε) * s_bc) * det2D (b - a) (c - a) := by
        rw [hpbc_def, hpbc0_def, hpab0_def]; unfold det2D
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]; ring
      rw [hid]; exact mul_ne_zero (ne_of_gt (by positivity)) hD
    have honline_avoid : ∀ q ∈ triHull2D (a, b, c), dot2 u q = c_mid →
        q ∉ segment ℝ e₁.1 e₁.2 ∧ q ∉ segment ℝ e₂.1 e₂.2 := by
      intro q hqT hq_eq
      rcases hSep with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · exact ⟨fun hqE => by linarith [h1 q ⟨hqE, hqT⟩],
               fun hqE => by linarith [h2 q ⟨hqE, hqT⟩]⟩
      · exact ⟨fun hqE => by linarith [h1 q ⟨hqE, hqT⟩],
               fun hqE => by linarith [h2 q ⟨hqE, hqT⟩]⟩
    have gm_b : GoodMid a b c e₁ e₂ b := goodMid_mk (Or.inl rfl) hb_e₁ hb_e₂
    have gm_pab : GoodMid a b c e₁ e₂ p_ab :=
      goodMid_mk (Or.inr hpab_int) (honline_avoid p_ab hpab_T hφ_pab).1
        (honline_avoid p_ab hpab_T hφ_pab).2
    have gm_pbc : GoodMid a b c e₁ e₂ p_bc :=
      goodMid_mk (Or.inr hpbc_int) (honline_avoid p_bc hpbc_T hφ_pbc).1
        (honline_avoid p_bc hpbc_T hφ_pbc).2
    have gs_ac : GoodSeg a b c e₁ e₂ a c :=
      goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj ha_T hc_T)
        (hBdryTrans a c (by simp)).1 (hBdryTrans a c (by simp)).2
    have gs_ab : GoodSeg a b c e₁ e₂ a b :=
      goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj ha_T hb_T)
        (hBdryTrans a b (by simp)).1 (hBdryTrans a b (by simp)).2
    have gs_bc : GoodSeg a b c e₁ e₂ b c :=
      goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj hb_T hc_T)
        (hBdryTrans b c (by simp)).1 (hBdryTrans b c (by simp)).2
    have gs_a_pab : GoodSeg a b c e₁ e₂ a p_ab := by
      have hg := hε_gen (p_ab0 - a, p_bc0 - p_ab0) (by simp)
      have hv : p_ab - a = (p_ab0 - a) + ε • (p_bc0 - p_ab0) := by
        rw [hpab_def]; ext <;> simp <;> ring
      exact goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj ha_T hpab_T)
        (fun _ => hv ▸ hg.1) (fun _ => hv ▸ hg.2)
    have gs_pab_c : GoodSeg a b c e₁ e₂ p_ab c := by
      have hg := hε_gen (c - p_ab0, p_ab0 - p_bc0) (by simp)
      have hv : c - p_ab = (c - p_ab0) + ε • (p_ab0 - p_bc0) := by
        rw [hpab_def]; ext <;> simp <;> ring
      exact goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj hpab_T hc_T)
        (fun _ => hv ▸ hg.1) (fun _ => hv ▸ hg.2)
    have gs_pbc_c : GoodSeg a b c e₁ e₂ p_bc c := by
      have hg := hε_gen (c - p_bc0, p_bc0 - p_ab0) (by simp)
      have hv : c - p_bc = (c - p_bc0) + ε • (p_bc0 - p_ab0) := by
        rw [hpbc_def]; ext <;> simp <;> ring
      exact goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj hpbc_T hc_T)
        (fun _ => hv ▸ hg.1) (fun _ => hv ▸ hg.2)
    have gs_pab_b : GoodSeg a b c e₁ e₂ p_ab b := by
      have hg := hε_gen (b - p_ab0, p_ab0 - p_bc0) (by simp)
      have hv : b - p_ab = (b - p_ab0) + ε • (p_ab0 - p_bc0) := by
        rw [hpab_def]; ext <;> simp <;> ring
      exact goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj hpab_T hb_T)
        (fun _ => hv ▸ hg.1) (fun _ => hv ▸ hg.2)
    have gs_b_pbc : GoodSeg a b c e₁ e₂ b p_bc := by
      have hg := hε_gen (p_bc0 - b, p_ab0 - p_bc0) (by simp)
      have hv : p_bc - b = (p_bc0 - b) + ε • (p_ab0 - p_bc0) := by
        rw [hpbc_def]; ext <;> simp <;> ring
      exact goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj hb_T hpbc_T)
        (fun _ => hv ▸ hg.1) (fun _ => hv ▸ hg.2)
    have gs_pab_pbc : GoodSeg a b c e₁ e₂ p_ab p_bc := by
      refine goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj hpab_T hpbc_T) ?_ ?_
      · rintro ⟨q, hq_seg, hqE⟩
        have hqT : q ∈ triHull2D (a, b, c) :=
          (convex_convexHull ℝ _).segment_subset hpab_T hpbc_T hq_seg
        rw [mem_segment_iff_icc] at hq_seg
        rcases hq_seg with ⟨t, _, rfl⟩
        have hqφ : dot2 u ((1 - t) • p_ab + t • p_bc) = c_mid := by
          rw [isAff_apply (isAff_dot2 u) p_ab p_bc t, hφ_pab, hφ_pbc]; ring
        exact False.elim ((honline_avoid _ hqT hqφ).1 hqE)
      · rintro ⟨q, hq_seg, hqE⟩
        have hqT : q ∈ triHull2D (a, b, c) :=
          (convex_convexHull ℝ _).segment_subset hpab_T hpbc_T hq_seg
        rw [mem_segment_iff_icc] at hq_seg
        rcases hq_seg with ⟨t, _, rfl⟩
        have hqφ : dot2 u ((1 - t) • p_ab + t • p_bc) = c_mid := by
          rw [isAff_apply (isAff_dot2 u) p_ab p_bc t, hφ_pab, hφ_pbc]; ring
        exact False.elim ((honline_avoid _ hqT hqφ).2 hqE)
    have hγ_ab_sliv : bary2DB a c b p_ab ≤ ε := by
      rw [hbary_acb, hbu_pab.2.2, hγ_ab_def]
      exact mul_le_of_le_one_right hε_pos.le hsbc_lt1.le
    have hα_bc_sliv : bary2DB b a c p_bc ≤ ε := by
      rw [hbary_bac, hbu_pbc.1, hα_bc_def]
      exact mul_le_of_le_one_right hε_pos.le hsab_lt1.le
    obtain ⟨δ_b, hδb_def⟩ : ∃ x : ℝ, x = (1 - 2 * ε) * s_ab * s_bc := ⟨_, rfl⟩
    have hδb_pos : 0 < δ_b := by rw [hδb_def]; positivity
    have hδb_lt_sbc : δ_b < s_bc := by
      rw [hδb_def]
      have : (1 - 2 * ε) * s_ab < 1 :=
        lt_of_lt_of_le (mul_lt_of_lt_one_right h1_2ε hsab_lt1) (by linarith)
      nlinarith
    have hneg_sab_lt : -s_ab < -δ_b := by
      rw [hδb_def]
      have : (1 - 2 * ε) * s_bc < 1 :=
        lt_of_lt_of_le (mul_lt_of_lt_one_right h1_2ε hsbc_lt1) (by linarith)
      nlinarith
    have hbu_a := bary_unique a b c hD 1 0 0 (by norm_num)
    have hbu_b := bary_unique a b c hD 0 1 0 (by norm_num)
    have hbu_c := bary_unique a b c hD 0 0 1 (by norm_num)
    simp only [one_smul, zero_smul, add_zero, zero_add] at hbu_a hbu_b hbu_c
    obtain ⟨ψ_b, hψb_def⟩ : ∃ f : ℝ × ℝ → ℝ,
        f = fun q => s_bc * bary2DA a b c q - s_ab * bary2DC a b c q := ⟨_, rfl⟩
    have hAff_ψb : IsAff ψ_b := by
      apply isAff_mk; intro x y t; rw [hψb_def]; dsimp only
      rw [isAff_apply (isAff_baryA a b c) x y t, isAff_apply (isAff_baryC a b c) x y t]; ring
    have hψb_a : ψ_b a = s_bc := by rw [hψb_def]; dsimp only; rw [hbu_a.1, hbu_a.2.2]; ring
    have hψb_pab : ψ_b p_ab = δ_b := by
      rw [hψb_def, hδb_def]; dsimp only; rw [hbu_pab.1, hbu_pab.2.2, hα_ab_def, hγ_ab_def]; ring
    have hψb_b : ψ_b b = 0 := by rw [hψb_def]; dsimp only; rw [hbu_b.1, hbu_b.2.2]; ring
    have hψb_pbc : ψ_b p_bc = -δ_b := by
      rw [hψb_def, hδb_def]; dsimp only; rw [hbu_pbc.1, hbu_pbc.2.2, hα_bc_def, hγ_bc_def]; ring
    have hψb_c : ψ_b c = -s_ab := by rw [hψb_def]; dsimp only; rw [hbu_c.1, hbu_c.2.2]; ring
    clear hpab0_def hpbc0_def hpab_def hpbc_def hε_gen
      hα_ab_def hβ_ab_def hγ_ab_def hα_bc_def hβ_bc_def hγ_bc_def
      hδb_def hψb_def hpab_bary_eq hpbc_bary_eq hbu_pab hbu_pbc hbu_a hbu_b hbu_c
    have disj1_of_le : ∀ {p0 p1 p2 : ℝ × ℝ},
        p0 ∈ triHull2D (a, b, c) → p1 ∈ triHull2D (a, b, c) → p2 ∈ triHull2D (a, b, c) →
        dot2 u p0 ≤ c_mid → dot2 u p1 ≤ c_mid → dot2 u p2 ≤ c_mid →
        (segment ℝ e₁.1 e₁.2 ∩ triHull2D (p0, p1, p2)).Nonempty →
        ¬ (segment ℝ e₂.1 e₂.2 ∩ triHull2D (p0, p1, p2)).Nonempty := by
      intro p0 p1 p2 h0 h1 h2 hl0 hl1 hl2 ⟨z1, hz1E, hz1T⟩ ⟨z2, hz2E, hz2T⟩
      have hSub := triHull2D_sub h0 h1 h2
      have hz1_le := aff_le_triHull (isAff_dot2 u) hl0 hl1 hl2 z1 hz1T
      have hz2_le := aff_le_triHull (isAff_dot2 u) hl0 hl1 hl2 z2 hz2T
      rcases hSep with ⟨_, hk2⟩ | ⟨_, hk1⟩
      · linarith [hk2 z2 ⟨hz2E, hSub hz2T⟩]
      · linarith [hk1 z1 ⟨hz1E, hSub hz1T⟩]
    have disj1_of_ge : ∀ {p0 p1 p2 : ℝ × ℝ},
        p0 ∈ triHull2D (a, b, c) → p1 ∈ triHull2D (a, b, c) → p2 ∈ triHull2D (a, b, c) →
        c_mid ≤ dot2 u p0 → c_mid ≤ dot2 u p1 → c_mid ≤ dot2 u p2 →
        (segment ℝ e₁.1 e₁.2 ∩ triHull2D (p0, p1, p2)).Nonempty →
        ¬ (segment ℝ e₂.1 e₂.2 ∩ triHull2D (p0, p1, p2)).Nonempty := by
      intro p0 p1 p2 h0 h1 h2 hg0 hg1 hg2 ⟨z1, hz1E, hz1T⟩ ⟨z2, hz2E, hz2T⟩
      have hSub := triHull2D_sub h0 h1 h2
      have hz1_ge := aff_ge_triHull (isAff_dot2 u) hg0 hg1 hg2 z1 hz1T
      have hz2_ge := aff_ge_triHull (isAff_dot2 u) hg0 hg1 hg2 z2 hz2T
      rcases hSep with ⟨hk1, _⟩ | ⟨hk2, _⟩
      · linarith [hk1 z1 ⟨hz1E, hSub hz1T⟩]
      · linarith [hk2 z2 ⟨hz2E, hSub hz2T⟩]
    have seg_disj_mono_ψb : ∀ {p₁ q₁ p₂ q₂ : ℝ × ℝ},
        ψ_b q₂ < ψ_b p₁ → ψ_b q₂ < ψ_b q₁ → ψ_b p₂ < ψ_b p₁ → ψ_b p₂ < ψ_b q₁ →
        Disjoint (segment ℝ p₁ q₁) (segment ℝ p₂ q₂) := by
      intro p₁ q₁ p₂ q₂ h1 h2 h3 h4
      let γ := min (ψ_b p₁) (ψ_b q₁)
      refine (seg_disj_lt_le hAff_ψb (γ := γ) (lt_min h3 h4) (lt_min h1 h2) ?_).symm
      intro z hz
      rw [mem_segment_iff_icc] at hz
      rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hmin1 : γ ≤ ψ_b p₁ := min_le_left _ _
      have hmin2 : γ ≤ ψ_b q₁ := min_le_right _ _
      rw [isAff_apply hAff_ψb p₁ q₁ t]; nlinarith
    have hdisj_apab_pbcc : Disjoint (segment ℝ a p_ab) (segment ℝ p_bc c) :=
      seg_disj_mono_ψb (by linarith) (by linarith) (by linarith) (by linarith)
    have hdisj_apab_bpbc : Disjoint (segment ℝ a p_ab) (segment ℝ b p_bc) :=
      seg_disj_mono_ψb (by linarith) (by linarith) (by linarith) (by linarith)
    have hdisj_pabb_pbcc : Disjoint (segment ℝ p_ab b) (segment ℝ p_bc c) :=
      seg_disj_mono_ψb (by linarith) (by linarith) (by linarith) (by linarith)
    have hdisj_ab_pbcc : Disjoint (segment ℝ a b) (segment ℝ p_bc c) :=
      seg_disj_mono_ψb (by linarith) (by linarith) (by linarith) (by linarith)
    have hac_ne : a ≠ c := by rintro rfl; apply hD; unfold det2D; simp
    have hVC0 : Valid2DChain a b c e₁ e₂ [a, c] := mkValidChain2 hac_ne gs_ac
    have hVC1 : Valid2DChain a b c e₁ e₂ [a, p_ab, c] :=
      mkValidChain3 (by rwa [hdet_turn_eq]) gm_pab gs_a_pab gs_pab_c
    have hVC2 : Valid2DChain a b c e₁ e₂ [a, p_ab, p_bc, c] :=
      mkValidChain4 hd_a_pab_pbc (by rwa [hdet_turn_eq]) hdisj_apab_pbcc
        gm_pab gm_pbc gs_a_pab gs_pab_pbc gs_pbc_c
    have hVC3 : Valid2DChain a b c e₁ e₂ [a, p_ab, b, p_bc, c] :=
      mkValidChain5 (by rwa [hdet_turn_eq]) (by rwa [hdet_turn_eq]) (by rwa [hdet_turn_eq])
        hdisj_apab_bpbc hdisj_apab_pbcc hdisj_pabb_pbcc
        gm_pab gm_b gm_pbc gs_a_pab gs_pab_b gs_b_pbc gs_pbc_c
    have hVC4 : Valid2DChain a b c e₁ e₂ [a, b, p_bc, c] :=
      mkValidChain4 hd_a_b_pbc (by rwa [hdet_turn_eq]) hdisj_ab_pbcc
        gm_b gm_pbc gs_ab gs_b_pbc gs_pbc_c
    have hVC5 : Valid2DChain a b c e₁ e₂ [a, b, c] :=
      mkValidChain3 (by rwa [hdet_turn_eq]) gm_b gs_ab gs_bc
    have hStep1 : Valid2DSubTriStep a b c e₁ e₂ [a, c] [a, p_ab, c] :=
      ⟨hVC0, hVC1, [], [], a, p_ab, c, rfl, rfl, hd_a_pab_c,
       stepNonInc_00 a c _, Or.inl (disj1_of_ge ha_T hpab_T hc_T hua.le hφ_pab.ge huc.le)⟩
    have hStep2 : Valid2DSubTriStep a b c e₁ e₂ [a, p_ab, c] [a, p_ab, p_bc, c] := by
      have hapab_inter : segment ℝ a p_ab ∩ triHull2D (p_ab, p_bc, c) = {p_ab} :=
        seg_inter_right_ge hAff_ψb (subset_convexHull ℝ _ (by simp))
          (by rw [hψb_a]; exact hδb_lt_sbc) hψb_pab
          (aff_le_triHull hAff_ψb (by linarith) (by linarith) (by linarith))
      exact ⟨hVC1, hVC2, [a], [], p_ab, p_bc, c, rfl, rfl, hd_pab_pbc_c,
        stepNonInc_10 a p_ab c _ hapab_inter,
        Or.inl (disj1_of_ge hpab_T hpbc_T hc_T hφ_pab.ge hφ_pbc.ge huc.le)⟩
    have hStep3 : Valid2DSubTriStep a b c e₁ e₂ [a, p_ab, p_bc, c] [a, p_ab, b, p_bc, c] := by
      have hT3_le : ∀ q ∈ triHull2D (p_ab, b, p_bc), dot2 u q ≤ c_mid :=
        aff_le_triHull (isAff_dot2 u) hφ_pab.le hub.le hφ_pbc.le
      have hapab_inter : segment ℝ a p_ab ∩ triHull2D (p_ab, b, p_bc) = {p_ab} :=
        seg_inter_right_ge (isAff_dot2 u) (subset_convexHull ℝ _ (by simp)) hua hφ_pab hT3_le
      have hpbcc_inter : segment ℝ p_bc c ∩ triHull2D (p_ab, b, p_bc) = {p_bc} :=
        seg_inter_left_ge (isAff_dot2 u) (subset_convexHull ℝ _ (by simp)) hφ_pbc huc hT3_le
      exact ⟨hVC2, hVC3, [a], [c], p_ab, b, p_bc, rfl, rfl, hd_pab_b_pbc,
        stepNonInc_11 a p_ab p_bc c _ hapab_inter hpbcc_inter,
        Or.inl (disj1_of_le hpab_T hb_T hpbc_T hφ_pab.le hub.le hφ_pbc.le)⟩
    have hStep4 : Valid2DSubTriStep a b c e₁ e₂ [a, b, p_bc, c] [a, p_ab, b, p_bc, c] := by
      have hT4_ge : ∀ q ∈ triHull2D (a, p_ab, b), 0 ≤ ψ_b q :=
        aff_ge_triHull hAff_ψb (by linarith) (by linarith) (by linarith)
      have hbpbc_inter : segment ℝ b p_bc ∩ triHull2D (a, p_ab, b) = {b} :=
        seg_inter_left_le hAff_ψb (subset_convexHull ℝ _ (by simp)) hψb_b
          (by linarith) hT4_ge
      have hpbcc_disj : Disjoint (segment ℝ p_bc c) (triHull2D (a, p_ab, b)) :=
        seg_disj_lt_le hAff_ψb (by linarith) (by linarith) hT4_ge
      have hSub := triHull2D_sub ha_T hpab_T hb_T
      exact ⟨hVC4, hVC3, [], [p_bc, c], a, p_ab, b, rfl, rfl, hd_a_pab_b,
        stepNonInc_02 a b p_bc c _ hbpbc_inter hpbcc_disj,
        Or.inr (Or.inl ⟨hm_ab1 p_ab (by rwa [hT_acb]) (by linarith),
                        hm_ab2 p_ab (by rwa [hT_acb]) (by linarith),
                        hDisj.mono (Set.inter_subset_inter_right _ hSub)
                                   (Set.inter_subset_inter_right _ hSub)⟩)⟩
    have hStep5 : Valid2DSubTriStep a b c e₁ e₂ [a, b, c] [a, b, p_bc, c] := by
      have hT5_le : ∀ q ∈ triHull2D (b, p_bc, c), ψ_b q ≤ 0 :=
        aff_le_triHull hAff_ψb (by linarith) (by linarith) (by linarith)
      have hab_inter : segment ℝ a b ∩ triHull2D (b, p_bc, c) = {b} :=
        seg_inter_right_ge hAff_ψb (subset_convexHull ℝ _ (by simp))
          (by linarith) hψb_b hT5_le
      have hSub := triHull2D_sub hb_T hpbc_T hc_T
      exact ⟨hVC5, hVC4, [a], [], b, p_bc, c, rfl, rfl, hd_b_pbc_c,
        stepNonInc_10 a b c _ hab_inter,
        Or.inr (Or.inl ⟨hm_bc1 p_bc (by rwa [hT_bac]) (by linarith),
                        hm_bc2 p_bc (by rwa [hT_bac]) (by linarith),
                        hDisj.mono (Set.inter_subset_inter_right _ hSub)
                                   (Set.inter_subset_inter_right _ hSub)⟩)⟩
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (Or.inl hStep1))
      (Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (Or.inl hStep2))
        (Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (Or.inl hStep3))
          (Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single (Or.inr hStep4))
            (Relation.ReflTransGen.single (Or.inr hStep5)))))

  intro a b c e₁ e₂ T2D E₁ E₂ hD he₁_1 he₁_2 he₂_1 he₂_2
    ha_e₁ hb_e₁ hc_e₁ ha_e₂ hb_e₂ hc_e₂ hBdryTrans hDisj
  by_cases hK₁ : (E₁ ∩ T2D).Nonempty
  · by_cases hK₂ : (E₂ ∩ T2D).Nonempty
    · obtain ⟨u, c_mid, hSep, hMode⟩ := s2_sep a b c e₁ e₂ hK₁ hK₂ hDisj
      rcases hMode with ⟨hua, hub, huc⟩ | ⟨huc, hua, hub⟩ | ⟨hub, hua, huc⟩
      · exact s4_base a b c e₁ e₂ u c_mid hD he₁_1 he₁_2 he₂_1 he₂_2
          ha_e₁ hb_e₁ hc_e₁ ha_e₂ hb_e₂ hc_e₂ hBdryTrans hK₁ hK₂ hDisj hSep hua hub huc
      · have hD_cba : det2D (b - c) (a - c) ≠ 0 := by
          have : det2D (b - c) (a - c) = -det2D (b - a) (c - a) := by unfold det2D; simp; ring
          rw [this]; exact neg_ne_zero.mpr hD
        have hT_cba : triHull2D (c, b, a) = T2D := triHull2D_swap a b c
        have hBdry_cba : ∀ p q : ℝ × ℝ,
            (p, q) ∈ ([(c, a), (c, b), (b, a)] : List ((ℝ × ℝ) × (ℝ × ℝ))) →
            ((segment ℝ p q ∩ E₁).Nonempty → det2D (q - p) (e₁.2 - e₁.1) ≠ 0) ∧
            ((segment ℝ p q ∩ E₂).Nonempty → det2D (q - p) (e₂.2 - e₂.1) ≠ 0) := by
          intro p q hpq
          have hflip : ∀ {x y : ℝ × ℝ},
              (x, y) ∈ ([(a, c), (a, b), (b, c)] : List ((ℝ × ℝ) × (ℝ × ℝ))) →
              ((segment ℝ y x ∩ E₁).Nonempty → det2D (x - y) (e₁.2 - e₁.1) ≠ 0) ∧
              ((segment ℝ y x ∩ E₂).Nonempty → det2D (x - y) (e₂.2 - e₂.1) ≠ 0) := by
            intro x y hxy
            obtain ⟨h1, h2⟩ := hBdryTrans x y hxy
            rw [segment_symm ℝ y x]
            have hd_neg : ∀ d : ℝ × ℝ, det2D (x - y) d = -det2D (y - x) d := by
              intro d; unfold det2D; simp; ring
            exact ⟨fun hne => by rw [hd_neg]; exact neg_ne_zero.mpr (h1 hne),
                   fun hne => by rw [hd_neg]; exact neg_ne_zero.mpr (h2 hne)⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpq
          rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hflip (by simp)
          · exact hflip (by simp)
          · exact hflip (by simp)
        apply s3_rev a b c e₁ e₂
        refine s4_base c b a e₁ e₂ u c_mid hD_cba
          (by rwa [hT_cba]) (by rwa [hT_cba]) (by rwa [hT_cba]) (by rwa [hT_cba])
          hc_e₁ hb_e₁ ha_e₁ hc_e₂ hb_e₂ ha_e₂ hBdry_cba
          (by rwa [hT_cba]) (by rwa [hT_cba]) (by rwa [hT_cba])
          (by rwa [hT_cba]) huc hub hua
      · exact s5_apex a b c e₁ e₂ u c_mid hD he₁_1 he₁_2 he₂_1 he₂_2
          ha_e₁ hb_e₁ hc_e₁ ha_e₂ hb_e₂ hc_e₂ hBdryTrans hK₁ hK₂ hDisj hSep hub hua huc
    · have ha_T : a ∈ T2D := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
      have hb_T : b ∈ T2D := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
      have hc_T : c ∈ T2D := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
      have hac_ne : a ≠ c := by rintro rfl; apply hD; unfold det2D; simp
      have hd_abc : det2D (b - a) (c - b) ≠ 0 := by
        have : det2D (b - a) (c - b) = det2D (b - a) (c - a) := by unfold det2D; simp; ring
        rwa [this]
      have hVC0 : Valid2DChain a b c e₁ e₂ [a, c] :=
        mkValidChain2 hac_ne (goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj ha_T hc_T)
          (hBdryTrans a c (by simp)).1 (hBdryTrans a c (by simp)).2)
      have hVC5 : Valid2DChain a b c e₁ e₂ [a, b, c] :=
        mkValidChain3 hd_abc (goodMid_mk (Or.inl rfl) hb_e₁ hb_e₂)
          (goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj ha_T hb_T)
            (hBdryTrans a b (by simp)).1 (hBdryTrans a b (by simp)).2)
          (goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj hb_T hc_T)
            (hBdryTrans b c (by simp)).1 (hBdryTrans b c (by simp)).2)
      exact Relation.ReflTransGen.single (Or.inl
        ⟨hVC0, hVC5, [], [], a, b, c, rfl, rfl, hD, stepNonInc_00 a c T2D, Or.inl (fun _ => hK₂)⟩)
  · have ha_T : a ∈ T2D := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
    have hb_T : b ∈ T2D := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
    have hc_T : c ∈ T2D := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
    have hac_ne : a ≠ c := by rintro rfl; apply hD; unfold det2D; simp
    have hd_abc : det2D (b - a) (c - b) ≠ 0 := by
      have : det2D (b - a) (c - b) = det2D (b - a) (c - a) := by unfold det2D; simp; ring
      rwa [this]
    have hVC0 : Valid2DChain a b c e₁ e₂ [a, c] :=
      mkValidChain2 hac_ne (goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj ha_T hc_T)
        (hBdryTrans a c (by simp)).1 (hBdryTrans a c (by simp)).2)
    have hVC5 : Valid2DChain a b c e₁ e₂ [a, b, c] :=
      mkValidChain3 hd_abc (goodMid_mk (Or.inl rfl) hb_e₁ hb_e₂)
        (goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj ha_T hb_T)
          (hBdryTrans a b (by simp)).1 (hBdryTrans a b (by simp)).2)
        (goodSeg_mk (seg_disj_inter_of_mem_T2D hDisj hb_T hc_T)
          (hBdryTrans b c (by simp)).1 (hBdryTrans b c (by simp)).2)
    exact Relation.ReflTransGen.single (Or.inl
      ⟨hVC0, hVC5, [], [], a, b, c, rfl, rfl, hD, stepNonInc_00 a c T2D,
       Or.inl (fun h => False.elim (hK₁ h))⟩)

