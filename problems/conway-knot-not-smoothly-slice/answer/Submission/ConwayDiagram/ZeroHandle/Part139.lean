import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part137
import Submission.ConwayDiagram.ZeroHandle.Part138

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2epm_collar_bdry_identities_and_post_spheres : ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ δ s₂ : ℝ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
      (m_sph : ℕ) (S_sph : Fin m_sph → PBTCCombSurf2)
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K'_m T_K'_p S_mid_K' : Set (Fin K'.n → ℝ))
      (h' : Fin K'.n → ℝ)
      (ψ' y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ))
      (vMap : Fin N₂ → Fin K'.n)
      (v_r2' v_r3' : Fin 4 → Fin K'.n)
      (ι_sph' : (j : Fin m_sph) → Fin (S_sph j).n → Fin K'.n),
      IsCompact X₁ →
      Disjoint (ι₁_ext '' M₁_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      IsCut2EPeriodicStripGeom tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ →
      IsCut2EPPushforwardState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁
        r₂ r₃ c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ m_sph S_sph
        K' ι_K' T_K'_m T_K'_p S_mid_K' h' ψ' y₂' vMap v_r2' v_r3' ι_sph' →
      let C'₂ := Finset.univ.image vMap
      let M₂ := cut2epmCutMan3 K' C'₂
      let r := cut2epmRExt K' C'₂
      IsCut2EPMBisectSpec K' C'₂ h' c₁ δ →
      IsFC1CombMan3 M₂ →
      (∀ F : Finset (Fin M₂.n), M₂.isBdryFace F ↔
        let F_bis := F.image (fun j => (r.symm j).1)
        F.card = 3 ∧
        ((F_bis ⊆ cut2epmVLid K' C'₂ ∧ ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, F_bis ⊆ zhTetFinset τ) ∨
         (¬ (F_bis ⊆ cut2epmVLid K' C'₂) ∧ (cut2epmBisMan K' C'₂).isBdryFace F_bis))) →
      ∃ (v_r2₂ v_r3₂ : Fin 4 → Fin M₂.n)
        (ι_sph₂ : (j : Fin m_sph) → Fin (S_sph j).n → Fin M₂.n),
        let ι₂_ext := cut2epmIota2Ext K' ι_K' C'₂ h' c₁ δ
        let S_mid₂ := cut2epmSMid2 M₂ v_r2₂
        let T_mer := cut2epmTMer M₂ S_mid₂
        let ψ_ext := cut2epmPsiExt K' C'₂ h' c₁ δ ψ'
        let h_ext := cut2epmHExt K' C'₂ h' c₁ δ
        IsCut2ETwoSidedAnnulusExcision W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁
          r₂ r₃ c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂
          K' ι_K' T_K'_m T_K'_p h' ψ' y₂' vMap
          M₂ ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ ψ_ext ∧
        IsCut2EPPostExcisionSpheres W₁₁ M₂ t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext
          m_sph S_sph ι_sph₂ :=
by
  classical
  have hSingle_mem : ∀ (n : ℕ) (s : Finset (Fin n)) (v : Fin n),
      v ∈ s → (Pi.single v (1 : ℝ) : Fin n → ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hv
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases hiv : i = v <;> simp [hiv]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hbv; exact Pi.single_eq_of_ne hbv _
      · intro h_abs; exact absurd (Finset.mem_univ v) h_abs
    · have hiv : i ≠ v := fun h => hi (h ▸ hv)
      exact Pi.single_eq_of_ne hiv _
  have hSimplex_mono : ∀ (n : ℕ) {s₁ s₂ : Finset (Fin n)},
      s₁ ⊆ s₂ → zhSimplexCarrier n s₁ ⊆ zhSimplexCarrier n s₂ := by
    intro n s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h1 => hi (hsub h1))⟩
  have hSimplex_pos_mem : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ},
      w ∈ zhSimplexCarrier n s → ∀ i : Fin n, w i ≠ 0 → i ∈ s := by
    intro n s w hw i hne
    by_contra hi
    exact hne (hw.2.2 i hi)
  have hSimplex_sum_sub : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ},
      w ∈ zhSimplexCarrier n s → ∑ i ∈ s, w i = 1 := by
    intro n s w hw
    rw [← hw.2.1]
    exact Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hw.2.2 i hi)
  have hSimplex_exists_pos : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ},
      w ∈ zhSimplexCarrier n s → ∃ i ∈ s, 0 < w i := by
    intro n s w hw
    have hsum : ∑ i ∈ s, w i ≠ 0 := by rw [hSimplex_sum_sub hw]; exact one_ne_zero
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact ⟨i, hi, lt_of_le_of_ne (hw.1 i) (Ne.symm hne)⟩
  have hClosed_simplex : ∀ (n : ℕ) (s : Finset (Fin n)), IsClosed (zhSimplexCarrier n s) := by
    intro n s
    have hEq : zhSimplexCarrier n s =
        (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
        {w : Fin n → ℝ | (∑ i : Fin n, w i) = 1} ∩
        (⋂ i ∈ (Finset.univ \ s), {w : Fin n → ℝ | w i = 0}) := by
      ext w
      simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter ?_
    exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const
  have hSimplex_decomp : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ},
      w ∈ zhSimplexCarrier n s → w = ∑ u ∈ s, w u • Pi.single u (1 : ℝ) := by
    intro n s w hw
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single i]
      · simp
      · intro u _ hui; rw [Pi.single_eq_of_ne (Ne.symm hui), mul_zero]
      · intro h_abs; exact absurd hi h_abs
    · symm
      rw [hw.2.2 i hi]
      refine Finset.sum_eq_zero fun u hu => ?_
      have hne : i ≠ u := fun h => hi (h ▸ hu)
      rw [Pi.single_eq_of_ne hne, mul_zero]
  have hLinear_mapsTo_simplex : ∀ {m n : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      (s : Finset (Fin m)) (φ : Fin m → Fin n),
      (∀ u ∈ s, L (Pi.single u 1) = Pi.single (φ u) 1) →
      ∀ w ∈ zhSimplexCarrier m s, L w ∈ zhSimplexCarrier n (s.image φ) := by
    intro m n L s φ hL w hw
    have hLw : L w = ∑ u ∈ s, w u • Pi.single (φ u) (1 : ℝ) := by
      conv_lhs => rw [hSimplex_decomp hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [map_smul, hL u hu]
    rw [hLw]
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_nonneg fun u _ => mul_nonneg (hw.1 u) ?_
      by_cases hiu : i = φ u <;> simp [hiu]
    · have h1 : (∑ i : Fin n, (∑ u ∈ s, w u • Pi.single (φ u) (1 : ℝ)) i) =
          ∑ i : Fin n, ∑ u ∈ s, w u * (Pi.single (φ u) (1 : ℝ) : Fin n → ℝ) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [h1, Finset.sum_comm]
      have h2 : ∀ u ∈ s, (∑ i : Fin n, w u * (Pi.single (φ u) (1 : ℝ) : Fin n → ℝ) i) = w u := by
        intro u _
        rw [Finset.sum_eq_single (φ u)]
        · simp
        · intro i _ hne; rw [Pi.single_eq_of_ne hne, mul_zero]
        · intro h_abs; exact absurd (Finset.mem_univ _) h_abs
      rw [Finset.sum_congr rfl h2]
      exact hSimplex_sum_sub hw
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun u hu => ?_
      have hne : i ≠ φ u := fun h => hi (Finset.mem_image.mpr ⟨u, hu, h.symm⟩)
      rw [Pi.single_eq_of_ne hne, mul_zero]
  have hLinear_image_simplex : ∀ {m n : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      (s : Finset (Fin m)) (φ : Fin m → Fin n),
      Set.InjOn φ s →
      (∀ u ∈ s, L (Pi.single u 1) = Pi.single (φ u) 1) →
      L '' zhSimplexCarrier m s = zhSimplexCarrier n (s.image φ) := by
    intro m n L s φ hInj hL
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hLinear_mapsTo_simplex L s φ hL w hw
    · intro hz
      let w : Fin m → ℝ := ∑ u ∈ s, z (φ u) • Pi.single u (1 : ℝ)
      have hw_mem : w ∈ zhSimplexCarrier m s := by
        refine ⟨fun u => ?_, ?_, fun u hu => ?_⟩
        · simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_nonneg fun v _ => mul_nonneg (hz.1 (φ v)) ?_
          by_cases huv : u = v <;> simp [huv]
        · have h1 : (∑ u : Fin m, w u) =
              ∑ u : Fin m, ∑ v ∈ s, z (φ v) * (Pi.single v (1 : ℝ) : Fin m → ℝ) u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            simp [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [h1, Finset.sum_comm]
          have h2 : ∀ v ∈ s, (∑ u : Fin m, z (φ v) * (Pi.single v (1 : ℝ) : Fin m → ℝ) u) = z (φ v) := by
            intro v _
            rw [Finset.sum_eq_single v]
            · simp
            · intro u _ hne; rw [Pi.single_eq_of_ne hne, mul_zero]
            · intro h_abs; exact absurd (Finset.mem_univ _) h_abs
          rw [Finset.sum_congr rfl h2, ← Finset.sum_image hInj]
          exact hSimplex_sum_sub hz
        · simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun v hv => ?_
          have hne : u ≠ v := fun h => hu (h ▸ hv)
          rw [Pi.single_eq_of_ne hne, mul_zero]
      refine ⟨w, hw_mem, ?_⟩
      dsimp only [w]
      rw [map_sum]
      have hsum_img : (∑ y ∈ s.image φ, z y • Pi.single y (1 : ℝ)) =
          ∑ u ∈ s, z (φ u) • Pi.single (φ u) (1 : ℝ) :=
        Finset.sum_image hInj
      calc ∑ u ∈ s, L (z (φ u) • Pi.single u (1 : ℝ))
          = ∑ u ∈ s, z (φ u) • Pi.single (φ u) (1 : ℝ) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [map_smul, hL u hu]
        _ = ∑ y ∈ s.image φ, z y • Pi.single y (1 : ℝ) := hsum_img.symm
        _ = z := (hSimplex_decomp hz).symm
  have hNodup_filter_one : ∀ {α : Type} {L : List α} (hNodup : L.Nodup) (p : α → Bool),
      (L.filter p).length = 1 ↔ ∃ a ∈ L, p a = true ∧ ∀ b ∈ L, p b = true → b = a := by
    intro α L hNodup p
    constructor
    · intro hlen
      cases hEq : L.filter p with
      | nil => rw [hEq] at hlen; simp at hlen
      | cons a tl =>
        rw [hEq, List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen
        subst hlen
        have ha : a ∈ L.filter p := by rw [hEq]; simp
        rcases List.mem_filter.mp ha with ⟨haL, hap⟩
        refine ⟨a, haL, hap, fun b hbL hbp => ?_⟩
        have hb : b ∈ L.filter p := List.mem_filter.mpr ⟨hbL, hbp⟩
        rw [hEq, List.mem_singleton] at hb
        exact hb
    · rintro ⟨a, haL, hap, huniq⟩
      have hfn : (L.filter p).Nodup := hNodup.filter p
      have ha : a ∈ L.filter p := List.mem_filter.mpr ⟨haL, hap⟩
      cases hEq : L.filter p with
      | nil => rw [hEq] at ha; cases ha
      | cons x xs =>
        rw [hEq] at hfn
        rcases List.nodup_cons.mp hfn with ⟨hx_not, _⟩
        have hx_mem : x ∈ L.filter p := by rw [hEq]; simp
        rcases List.mem_filter.mp hx_mem with ⟨hxL, hxp⟩
        have hxa : x = a := huniq x hxL hxp
        have hxs : xs = [] := by
          cases xs with
          | nil => rfl
          | cons y ys =>
            exfalso
            have hy_mem : y ∈ L.filter p := by rw [hEq]; simp
            rcases List.mem_filter.mp hy_mem with ⟨hyL, hyp⟩
            have hya : y = a := huniq y hyL hyp
            exact hx_not (by simp [hxa, hya])
        simp [hxs]
  have hBdryFace_iff_unique : ∀ (K : ZHCombMan3), (K.tets.map zhTetFinset).Nodup →
      ∀ f : Finset (Fin K.n), K.isBdryFace f ↔
        f.card = 3 ∧ ∃ t ∈ K.tets, f ⊆ zhTetFinset t ∧
          ∀ t' ∈ K.tets, f ⊆ zhTetFinset t' → t' = t := by
    intro K hNodup f
    have hTetsNodup : K.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup
    unfold ZHCombMan3.isBdryFace
    rw [hNodup_filter_one hTetsNodup]
    simp only [decide_eq_true_eq]
  have hMod1_eq : ∀ {a b : ℝ}, |a - b| < 1 →
      (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk b → a = b := by
    intro a b hab hmk
    have hmem : -a + b ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.eq.mp hmk
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    rw [zsmul_eq_mul, mul_one] at hk
    have hk0 : k = 0 := by
      by_contra hne
      have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
      have h1r : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast h1
      have hkeq : |(k : ℝ)| = |a - b| := by
        rw [hk, show -a + b = -(a - b) by ring, abs_neg]
      linarith
    rw [hk0, Int.cast_zero] at hk
    linarith
  have hLinDiff_bound : ∀ {n : ℕ} {s : Finset (Fin n)} {w h : Fin n → ℝ} {c B : ℝ},
      w ∈ zhSimplexCarrier n s → 0 ≤ B → (∀ v ∈ s, |h v - c| ≤ B) →
      |(∑ i : Fin n, w i * h i) - c| ≤ B := by
    intro n s w h c B hw hB hbound
    have hsum1 : ∑ i ∈ s, w i * h i = ∑ i : Fin n, w i * h i := by
      refine Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => ?_)
      rw [hw.2.2 i hi, zero_mul]
    have hdiff : (∑ i : Fin n, w i * h i) - c = ∑ i ∈ s, w i * (h i - c) := by
      rw [← hsum1]
      calc (∑ i ∈ s, w i * h i) - c
          = (∑ i ∈ s, w i * h i) - (∑ i ∈ s, w i) * c := by rw [hSimplex_sum_sub hw, one_mul]
        _ = (∑ i ∈ s, w i * h i) - ∑ i ∈ s, w i * c := by rw [Finset.sum_mul]
        _ = ∑ i ∈ s, (w i * h i - w i * c) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ i ∈ s, w i * (h i - c) := Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff]
    calc |∑ i ∈ s, w i * (h i - c)|
        ≤ ∑ i ∈ s, |w i * (h i - c)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, w i * |h i - c| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (hw.1 i)]
      _ ≤ ∑ i ∈ s, w i * B :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hbound i hi) (hw.1 i)
      _ = (∑ i ∈ s, w i) * B := (Finset.sum_mul _ _ _).symm
      _ = B := by rw [hSimplex_sum_sub hw, one_mul]
  have hLinLo_bound : ∀ {n : ℕ} {s : Finset (Fin n)} {w h : Fin n → ℝ} {c : ℝ},
      w ∈ zhSimplexCarrier n s → (∀ v ∈ s, h v ≤ c) → (∑ i : Fin n, w i * h i) ≤ c := by
    intro n s w h c hw hle
    have hsum1 : (∑ i : Fin n, w i * h i) = ∑ i ∈ s, w i * h i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => ?_)
      rw [hw.2.2 i hi, zero_mul]
    rw [hsum1]
    calc ∑ i ∈ s, w i * h i
        ≤ ∑ i ∈ s, w i * c := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hle i hi) (hw.1 i)
      _ = (∑ i ∈ s, w i) * c := (Finset.sum_mul _ _ _).symm
      _ = c := by rw [hSimplex_sum_sub hw, one_mul]
  have hLinHi_bound : ∀ {n : ℕ} {s : Finset (Fin n)} {w h : Fin n → ℝ} {c : ℝ},
      w ∈ zhSimplexCarrier n s → (∀ v ∈ s, c ≤ h v) → c ≤ (∑ i : Fin n, w i * h i) := by
    intro n s w h c hw hge
    have hsum1 : (∑ i : Fin n, w i * h i) = ∑ i ∈ s, w i * h i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => ?_)
      rw [hw.2.2 i hi, zero_mul]
    rw [hsum1]
    calc c = (∑ i ∈ s, w i) * c := by rw [hSimplex_sum_sub hw, one_mul]
      _ = ∑ i ∈ s, w i * c := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ s, w i * h i := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hge i hi) (hw.1 i)
  have hMapTet4_finset : ∀ {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 f t) = (zhTetFinset t).image f := by
    intro m₁ m₂ f ⟨a, b, c, d⟩
    simp [zhTetFinset, fc1iMapTet4]
  have hMapTet4_inj : ∀ {m₁ m₂ : ℕ} {f : Fin m₁ → Fin m₂},
      Function.Injective f → Function.Injective (fc1iMapTet4 f) := by
    intro m₁ m₂ f hf ⟨a₁, b₁, c₁', d₁⟩ ⟨a₂, b₂, c₂', d₂⟩ hEq
    simp only [fc1iMapTet4, Prod.mk.injEq] at hEq
    exact Prod.ext (hf hEq.1) (Prod.ext (hf hEq.2.1) (Prod.ext (hf hEq.2.2.1) (hf hEq.2.2.2)))
  have hFinset_image_inj : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      {f : α → β} (hf : Function.Injective f) {s₁ s₂ : Finset α},
      s₁.image f = s₂.image f → s₁ = s₂ := by
    intro α β _ _ f hf s₁ s₂ hEq
    ext x
    constructor <;> intro hx
    · have hfx : f x ∈ s₂.image f := hEq ▸ Finset.mem_image_of_mem f hx
      rcases Finset.mem_image.mp hfx with ⟨y, hy, hfy⟩
      exact hf hfy ▸ hy
    · have hfx : f x ∈ s₁.image f := hEq.symm ▸ Finset.mem_image_of_mem f hx
      rcases Finset.mem_image.mp hfx with ⟨y, hy, hfy⟩
      exact hf hfy ▸ hy
  have hCast0_inj : ∀ {n₀ m : ℕ}, Function.Injective (@fc1tCast0 n₀ m) := by
    intro n₀ m x y hxy
    exact Fin.ext (congrArg (fun z : Fin (n₀ + m) => z.val) hxy)
  have hCast0_ne_mid : ∀ {n₀ m : ℕ} (x : Fin n₀) (j : Fin m),
      fc1tCast0 x ≠ fc1tMidVert n₀ j := by
    intro n₀ m x j hEq
    have hv : (fc1tCast0 x : Fin (n₀ + m)).val = (fc1tMidVert n₀ j).val := congrArg Fin.val hEq
    have hx := x.isLt
    dsimp only [fc1tCast0, fc1tMidVert] at hv
    omega

  
  intro W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁ δ s₂
    N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ m_sph S_sph
    K' ι_K' T_K'_m T_K'_p S_mid_K' h' ψ' y₂' vMap v_r2' v_r3' ι_sph'
    _hComp_X1 hDisj_M1_r2 hInter_X1_M1 hStrip hPush
    C'₂ M₂ r hBisSpec hFC1_M2 hBdryIff

  let V_sph_all : Finset (Fin K'.n) :=
    Finset.univ.biUnion (fun j : Fin m_sph => Finset.univ.image (ι_sph' j))
  let m_len : ℕ := (cut2epmCrossEdges K' C'₂).length
  let e_fn := cut2epmCrossFn K' C'₂
  let K_bis : ZHCombMan3 := cut2epmBisMan K' C'₂
  let π_tot := cut2epmPiTot K' C'₂ h' c₁ δ
  let C'₂_bis := cut2epmC2Bis K' C'₂
  let V_off := cut2epmVOff K' C'₂
  let V_lid := cut2epmVLid K' C'₂
  let T_ext_raw := cut2epmExtTetsRaw K' C'₂
  let subTets := fun t => fc1tIterTets m_len [t] e_fn
  let emb_M := cut2epmEmbedM K' C'₂
  let ι_K₂' := cut2epmIotaK2' K' C'₂ h' c₁ δ
  let ι₂_ext := cut2epmIota2Ext K' ι_K' C'₂ h' c₁ δ
  let h_ext := cut2epmHExt K' C'₂ h' c₁ δ
  let ψ_ext := cut2epmPsiExt K' C'₂ h' c₁ δ ψ'
  let unlift : Fin M₂.n → Fin K_bis.n := fun j => (r.symm j).1
  let rM : Cut2epmExtSub K' C'₂ → Fin M₂.n := fun s => r s

  have ⟨hr2_lo, hr2_r3, hr3_hi, hc1_lo, hc1_hi,
      hδ_pos, hδ_hi, hs2_pm, hDisj_X1_r3,
      hFC1_K', hPreconn_K', hInj_ιK', hImg_K',
      hClosed_TKm, hClosed_TKp, hClosed_SmidK',
      hDisj_TKm_TKp, hDisj_TKm_Smid, hDisj_TKp_Smid,
      hBdry_K', hShell_K', hDisjShell_C2, _hBdryPtTri_K', hBdryFaceTri_K',
      hCyc_m, hCyc_p, hImg_TKm, hImg_TKp,
      hCont_ψ', hCont_y2', hψ'_Smid, hy2'_φ1, hEx_G',
      hg1_TKm, hg1_TKp, hAff_K', hInj_vMap, hvMap_bdry,
      hNotSub_C2, hEdge_C2, hFace_C2, hTwoSided_C2, hh'_C2,
      hStar_C2, hSlope_C2, hClear_off, hFiber_c1_K',
      hSph_K', hSphDisj_K'⟩ := hPush

  have ⟨hFC1_Kbis, hEx_σtot, hBdryIff_Kbis, hTets_Kbis, hSubCarrier, hSubDisj,
      _hDisj_C2_Voff, _hDisj_C2_Vlid, hDisj_Voff_Vlid, _hPart_Kbis, hExtVerts_eq,
      _hNoChord_Kbis, _hBdryVert_Kbis, hMidSpec, hCrossTetSpec, hLidFaceSpec⟩ := hBisSpec
  have hSubDisj_beta : ∀ t ∈ K'.tets, Disjoint (zhTetFinset t) C'₂ →
      fc1tIterTets (cut2epmCrossEdges K' C'₂).length [t] (cut2epmCrossFn K' C'₂) =
        [fc1iMapTet4 fc1tCast0 t] := hSubDisj
  obtain ⟨σ_tot, _hCont_σtot, hMapsTo_πtot, hMapsTo_σtot, hLeft_σπ, hRight_πσ⟩ := hEx_σtot

  
  have hUnlift_inj : Function.Injective unlift := by
    intro j₁ j₂ hEq
    exact r.symm.injective (Subtype.ext hEq)

  have hUnlift_r : ∀ (q : Fin K_bis.n) (hq : ∃ τ ∈ T_ext_raw, q ∈ zhTetFinset τ),
      unlift (r ⟨q, hq⟩) = q := by
    intro q hq
    dsimp only [unlift]
    rw [r.symm_apply_apply]

  have hUnlift_rM : ∀ (q : Fin K_bis.n) (hq : ∃ τ ∈ T_ext_raw, q ∈ zhTetFinset τ),
      unlift (rM ⟨q, hq⟩) = q := hUnlift_r

  have hEmb_apply : ∀ (w : Fin M₂.n → ℝ) (j : Fin M₂.n), emb_M w (unlift j) = w j := by
    intro w j
    change (if h : ∃ τ ∈ T_ext_raw, unlift j ∈ zhTetFinset τ then w (r ⟨unlift j, h⟩) else 0) = w j
    rw [dif_pos (r.symm j).2]
    have hsub : (⟨unlift j, (r.symm j).2⟩ : Cut2epmExtSub K' C'₂) = r.symm j := Subtype.ext rfl
    rw [hsub]
    exact congrArg w (r.apply_symm_apply j)

  have hEmb_inj : Function.Injective emb_M := by
    intro w₁ w₂ hEq
    ext j
    rw [← hEmb_apply w₁ j, ← hEmb_apply w₂ j, hEq]

  have hEmb_single : ∀ (j : Fin M₂.n) (c : ℝ), emb_M (Pi.single j c) = Pi.single (unlift j) c := by
    intro j c
    ext q
    change (if h : ∃ τ ∈ T_ext_raw, q ∈ zhTetFinset τ then
        (Pi.single j c : Fin M₂.n → ℝ) (rM ⟨q, h⟩) else 0) =
      (Pi.single (unlift j) c : Fin K_bis.n → ℝ) q
    split_ifs with h
    · by_cases hqj : q = unlift j
      · have hrj : rM ⟨q, h⟩ = j := hUnlift_inj ((hUnlift_rM q h).trans hqj)
        have hL : (Pi.single j c : Fin M₂.n → ℝ) (rM ⟨q, h⟩) = c := by
          generalize rM ⟨q, h⟩ = jq at hrj ⊢
          rw [hrj, Pi.single_eq_same]
        have hR : (Pi.single (unlift j) c : Fin K_bis.n → ℝ) q = c := by
          rw [hqj, Pi.single_eq_same]
        exact hL.trans hR.symm
      · have hrj : rM ⟨q, h⟩ ≠ j :=
          fun heq => hqj ((hUnlift_rM q h).symm.trans (congrArg unlift heq))
        have hL : (Pi.single j c : Fin M₂.n → ℝ) (rM ⟨q, h⟩) = 0 := by
          generalize rM ⟨q, h⟩ = jq at hrj ⊢
          rw [Pi.single_eq_of_ne hrj]
        have hR : (Pi.single (unlift j) c : Fin K_bis.n → ℝ) q = 0 := by
          rw [Pi.single_eq_of_ne hqj]
        exact hL.trans hR.symm
    · have hqj : q ≠ unlift j := fun heq => h (heq ▸ (r.symm j).2)
      symm
      rw [Pi.single_eq_of_ne hqj]

  have hEmb_simplex : ∀ F : Finset (Fin M₂.n),
      emb_M '' zhSimplexCarrier M₂.n F = zhSimplexCarrier K_bis.n (F.image unlift) :=
    fun F => hLinear_image_simplex emb_M F unlift hUnlift_inj.injOn (fun u _ => hEmb_single u 1)

  have hEmb_mem_simplex_iff : ∀ (F : Finset (Fin M₂.n)) (w : Fin M₂.n → ℝ),
      emb_M w ∈ zhSimplexCarrier K_bis.n (F.image unlift) ↔ w ∈ zhSimplexCarrier M₂.n F := by
    intro F w
    rw [← hEmb_simplex F]
    exact ⟨fun ⟨w', hw', heq⟩ => hEmb_inj heq ▸ hw', fun hw => ⟨w, hw, rfl⟩⟩

  have hM2_tet_iff : ∀ t_M : Fin M₂.n × Fin M₂.n × Fin M₂.n × Fin M₂.n,
      t_M ∈ M₂.tets ↔ fc1iMapTet4 unlift t_M ∈ T_ext_raw := by
    intro t_M
    constructor
    · intro ht_M
      rcases List.mem_map.mp ht_M with ⟨⟨τ, hτ⟩, _, hEq⟩
      have hmap : fc1iMapTet4 unlift t_M = τ := by
        rw [← hEq]
        exact Prod.ext (hUnlift_r _ _) (Prod.ext (hUnlift_r _ _)
          (Prod.ext (hUnlift_r _ _) (hUnlift_r _ _)))
      rwa [hmap]
    · intro hτ
      set τ := fc1iMapTet4 unlift t_M
      let t'_M : Fin M₂.n × Fin M₂.n × Fin M₂.n × Fin M₂.n :=
        (r ⟨τ.1, τ, hτ, by simp [zhTetFinset]⟩,
         r ⟨τ.2.1, τ, hτ, by simp [zhTetFinset]⟩,
         r ⟨τ.2.2.1, τ, hτ, by simp [zhTetFinset]⟩,
         r ⟨τ.2.2.2, τ, hτ, by simp [zhTetFinset]⟩)
      have ht'_mem : t'_M ∈ M₂.tets :=
        List.mem_map.mpr ⟨⟨τ, hτ⟩, List.mem_attach _ _, rfl⟩
      have heq_map : fc1iMapTet4 unlift t'_M = fc1iMapTet4 unlift t_M :=
        Prod.ext (hUnlift_r _ _) (Prod.ext (hUnlift_r _ _)
          (Prod.ext (hUnlift_r _ _) (hUnlift_r _ _)))
      rw [← hMapTet4_inj hUnlift_inj heq_map]
      exact ht'_mem

  have hEmb_carrier_iff : ∀ z : Fin K_bis.n → ℝ,
      z ∈ emb_M '' M₂.carrier ↔ ∃ τ ∈ T_ext_raw, z ∈ zhSimplexCarrier K_bis.n (zhTetFinset τ) := by
    intro z
    constructor
    · rintro ⟨w, ⟨t_M, ht_M, hw_t⟩, rfl⟩
      refine ⟨fc1iMapTet4 unlift t_M, (hM2_tet_iff t_M).mp ht_M, ?_⟩
      rw [hMapTet4_finset]
      exact (hEmb_mem_simplex_iff (zhTetFinset t_M) w).mpr hw_t
    · rintro ⟨τ, hτ, hz_τ⟩
      let t_M : Fin M₂.n × Fin M₂.n × Fin M₂.n × Fin M₂.n :=
        (r ⟨τ.1, τ, hτ, by simp [zhTetFinset]⟩,
         r ⟨τ.2.1, τ, hτ, by simp [zhTetFinset]⟩,
         r ⟨τ.2.2.1, τ, hτ, by simp [zhTetFinset]⟩,
         r ⟨τ.2.2.2, τ, hτ, by simp [zhTetFinset]⟩)
      have ht_M : t_M ∈ M₂.tets := List.mem_map.mpr ⟨⟨τ, hτ⟩, List.mem_attach _ _, rfl⟩
      have hfin : (zhTetFinset t_M).image unlift = zhTetFinset τ := by
        rw [← hMapTet4_finset]
        exact congrArg zhTetFinset (Prod.ext (hUnlift_r _ _)
          (Prod.ext (hUnlift_r _ _) (Prod.ext (hUnlift_r _ _) (hUnlift_r _ _))))
      rw [← hfin, ← hEmb_simplex (zhTetFinset t_M)] at hz_τ
      rcases hz_τ with ⟨w, hw, rfl⟩
      exact ⟨w, ⟨t_M, ht_M, hw⟩, rfl⟩

  have hMapsTo_embM : Set.MapsTo emb_M M₂.carrier K_bis.carrier := by
    intro w hw
    obtain ⟨τ, hτ, hw_τ⟩ := (hEmb_carrier_iff (emb_M w)).mp ⟨w, hw, rfl⟩
    exact ⟨τ, (List.mem_filter.mp hτ).1, hw_τ⟩

  have hMapsTo_ιK2' : Set.MapsTo ι_K₂' M₂.carrier K'.carrier :=
    fun w hw => hMapsTo_πtot (hMapsTo_embM hw)

  have hInj_ιK2' : Set.InjOn ι_K₂' M₂.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hπ : π_tot (emb_M w₁) = π_tot (emb_M w₂) := hEq
    have hσ := congrArg σ_tot hπ
    rw [hLeft_σπ _ (hMapsTo_embM hw₁), hLeft_σπ _ (hMapsTo_embM hw₂)] at hσ
    exact hEmb_inj hσ

  have hInj_ι2 : Set.InjOn ι₂_ext M₂.carrier :=
    fun w₁ hw₁ w₂ hw₂ hEq =>
      hInj_ιK2' hw₁ hw₂ (hInj_ιK' (hMapsTo_ιK2' hw₁) (hMapsTo_ιK2' hw₂) hEq)

  have hPi_cast0 : ∀ (x : Fin K'.n) (c : ℝ), π_tot (Pi.single (fc1tCast0 x) c) = Pi.single x c := by
    intro x c
    ext i
    change (Pi.single (fc1tCast0 x) c : Fin K_bis.n → ℝ) (fc1tCast0 i) +
      ∑ j : Fin m_len, (Pi.single (fc1tCast0 x) c : Fin K_bis.n → ℝ) (fc1tMidVert K'.n j) *
        (if i = (cut2epmCrossFn K' C'₂ j).1 then 1 - cut2epmLamFn K' C'₂ h' c₁ δ j
         else if i = (cut2epmCrossFn K' C'₂ j).2 then cut2epmLamFn K' C'₂ h' c₁ δ j
         else 0) = (Pi.single x c : Fin K'.n → ℝ) i
    have hsum0 : (∑ j : Fin m_len,
        (Pi.single (fc1tCast0 x) c : Fin K_bis.n → ℝ) (fc1tMidVert K'.n j) *
          (if i = (cut2epmCrossFn K' C'₂ j).1 then 1 - cut2epmLamFn K' C'₂ h' c₁ δ j
           else if i = (cut2epmCrossFn K' C'₂ j).2 then cut2epmLamFn K' C'₂ h' c₁ δ j
           else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Pi.single_eq_of_ne (hCast0_ne_mid x j).symm, zero_mul]
    rw [hsum0, add_zero]
    by_cases hix : i = x
    · subst hix; simp
    · have hne : (fc1tCast0 i : Fin K_bis.n) ≠ fc1tCast0 x := fun h => hix (hCast0_inj h)
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hix]

  have hExtVert_of_not_C2 : ∀ {x : Fin K'.n}, x ∉ C'₂ →
      ∃ τ ∈ T_ext_raw, fc1tCast0 x ∈ zhTetFinset τ := by
    intro x hx
    have hx_off : (fc1tCast0 x : Fin K_bis.n) ∈ V_off :=
      Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩
    have hx_ext : (fc1tCast0 x : Fin K_bis.n) ∈ cut2epmExtVerts K' C'₂ := by
      rw [hExtVerts_eq]
      exact Finset.mem_union_left _ hx_off
    simpa only [cut2epmExtVerts, Finset.mem_filter, Finset.mem_univ, true_and] using hx_ext

  let liftOff : ∀ (x : Fin K'.n), x ∉ C'₂ → Fin M₂.n :=
    fun x hx => r ⟨fc1tCast0 x, hExtVert_of_not_C2 hx⟩

  have hUnlift_liftOff : ∀ (x : Fin K'.n) (hx : x ∉ C'₂),
      unlift (liftOff x hx) = fc1tCast0 x :=
    fun x hx => hUnlift_r _ _

  have hOff_eval : ∀ {j : Fin M₂.n} {x : Fin K'.n}, unlift j = fc1tCast0 x →
      ι_K₂' (Pi.single j 1) = Pi.single x 1 ∧
      ι₂_ext (Pi.single j 1) = ι_K' (Pi.single x 1) ∧
      h_ext j = h' x := by
    intro j x hjx
    have h1 : ι_K₂' (Pi.single j 1) = Pi.single x 1 := by
      change π_tot (emb_M (Pi.single j 1)) = Pi.single x 1
      rw [hEmb_single j 1, hjx, hPi_cast0 x 1]
    have h2 : ι₂_ext (Pi.single j 1) = ι_K' (Pi.single x 1) := by
      change ι_K' (ι_K₂' (Pi.single j 1)) = ι_K' (Pi.single x 1)
      rw [h1]
    have h3 : h_ext j = h' x := by
      change ∑ i : Fin K'.n, ι_K₂' (Pi.single j 1) i * h' i = h' x
      rw [h1, Finset.sum_eq_single x]
      · simp
      · intro i _ hix; rw [Pi.single_eq_of_ne hix, zero_mul]
      · intro h_abs; exact absurd (Finset.mem_univ x) h_abs
    exact ⟨h1, h2, h3⟩

  have hHExt_sum : ∀ z : Fin M₂.n → ℝ,
      (∑ k : Fin M₂.n, z k * h_ext k) = ∑ i : Fin K'.n, (ι_K₂' z) i * h' i := by
    intro z
    have hz_eq : z = ∑ k : Fin M₂.n, z k • Pi.single k (1 : ℝ) := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk; rw [Pi.single_eq_of_ne (Ne.symm hmk), mul_zero]
      · intro h_abs; exact absurd (Finset.mem_univ k) h_abs
    have hIz : ι_K₂' z = ∑ k : Fin M₂.n, z k • ι_K₂' (Pi.single k (1 : ℝ)) := by
      conv_lhs => rw [hz_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
    calc ∑ k : Fin M₂.n, z k * h_ext k
        = ∑ k : Fin M₂.n, z k * (∑ i : Fin K'.n, ι_K₂' (Pi.single k 1) i * h' i) := rfl
      _ = ∑ k : Fin M₂.n, ∑ i : Fin K'.n, z k * (ι_K₂' (Pi.single k 1) i * h' i) :=
          Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin K'.n, ∑ k : Fin M₂.n, (z k * ι_K₂' (Pi.single k 1) i) * h' i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ i : Fin K'.n, (∑ k : Fin M₂.n, z k * ι_K₂' (Pi.single k 1) i) * h' i :=
          Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ i : Fin K'.n, (ι_K₂' z) i * h' i := by
          rw [hIz]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

  
  have hParent_off : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n}
      {τ : Fin K_bis.n × Fin K_bis.n × Fin K_bis.n × Fin K_bis.n} {x : Fin K'.n},
      t ∈ K'.tets → τ ∈ subTets t → fc1tCast0 x ∈ zhTetFinset τ → x ∈ zhTetFinset t := by
    intro t τ x ht hτ hx_in
    have he_bis : (Pi.single (fc1tCast0 x) (1 : ℝ) : Fin K_bis.n → ℝ) ∈
        zhSimplexCarrier K_bis.n (zhTetFinset τ) :=
      hSingle_mem K_bis.n (zhTetFinset τ) (fc1tCast0 x) hx_in
    have he_img : π_tot (Pi.single (fc1tCast0 x) (1 : ℝ)) ∈
        ⋃ τ' ∈ (subTets t).toFinset, π_tot '' zhSimplexCarrier K_bis.n (zhTetFinset τ') :=
      Set.mem_biUnion (List.mem_toFinset.mpr hτ) ⟨_, he_bis, rfl⟩
    rw [hSubCarrier t ht, hPi_cast0 x 1] at he_img
    exact hSimplex_pos_mem he_img x (by simp)

  have hDisj_tet_in_ext : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t ∈ K'.tets → Disjoint (zhTetFinset t) C'₂ →
      (fc1iMapTet4 fc1tCast0 t : Fin K_bis.n × Fin K_bis.n × Fin K_bis.n × Fin K_bis.n) ∈ T_ext_raw := by
    intro t ht hDisj
    have hτ_sub : (fc1iMapTet4 fc1tCast0 t : Fin K_bis.n × _) ∈ subTets t := by
      dsimp only [subTets, m_len, e_fn]
      rw [hSubDisj_beta t ht hDisj]
      simp
    have hτ_mem : (fc1iMapTet4 fc1tCast0 t : Fin K_bis.n × _) ∈ K_bis.tets := by
      rw [hTets_Kbis]; exact List.mem_flatMap.mpr ⟨t, ht, hτ_sub⟩
    have hτ_disj : Disjoint (zhTetFinset (fc1iMapTet4 (@fc1tCast0 K'.n m_len) t)) C'₂_bis := by
      rw [hMapTet4_finset, Finset.disjoint_left]
      intro q hq₁ hq₂
      rcases Finset.mem_image.mp hq₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨x₂, hx₂, heq⟩
      exact Finset.disjoint_left.mp hDisj hx₁ (hCast0_inj heq ▸ hx₂)
    exact List.mem_filter.mpr ⟨hτ_mem, decide_eq_true hτ_disj⟩

  have hDisj_tet_to_M2 : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t ∈ K'.tets → Disjoint (zhTetFinset t) C'₂ →
      ∃ t_M ∈ M₂.tets, fc1iMapTet4 unlift t_M = fc1iMapTet4 fc1tCast0 t := by
    intro t ht hDisj
    have ht1 : t.1 ∉ C'₂ := Finset.disjoint_left.mp hDisj (by simp [zhTetFinset])
    have ht2 : t.2.1 ∉ C'₂ := Finset.disjoint_left.mp hDisj (by simp [zhTetFinset])
    have ht3 : t.2.2.1 ∉ C'₂ := Finset.disjoint_left.mp hDisj (by simp [zhTetFinset])
    have ht4 : t.2.2.2 ∉ C'₂ := Finset.disjoint_left.mp hDisj (by simp [zhTetFinset])
    let t_M : Fin M₂.n × Fin M₂.n × Fin M₂.n × Fin M₂.n :=
      (liftOff t.1 ht1, liftOff t.2.1 ht2, liftOff t.2.2.1 ht3, liftOff t.2.2.2 ht4)
    have hmap : fc1iMapTet4 unlift t_M = fc1iMapTet4 fc1tCast0 t := by
      simp only [t_M, fc1iMapTet4, hUnlift_liftOff]
    refine ⟨t_M, (hM2_tet_iff t_M).mpr ?_, hmap⟩
    rw [hmap]
    exact hDisj_tet_in_ext ht hDisj

  have hUntouched_M2_tet_back : ∀ {x₀ : Fin K'.n},
      (∀ t ∈ K'.tets, x₀ ∈ zhTetFinset t → Disjoint (zhTetFinset t) C'₂) →
      ∀ {t_M : Fin M₂.n × Fin M₂.n × Fin M₂.n × Fin M₂.n} {j₀ : Fin M₂.n},
        t_M ∈ M₂.tets → j₀ ∈ zhTetFinset t_M → unlift j₀ = fc1tCast0 x₀ →
        ∃ t ∈ K'.tets, x₀ ∈ zhTetFinset t ∧ Disjoint (zhTetFinset t) C'₂ ∧
          fc1iMapTet4 unlift t_M = fc1iMapTet4 fc1tCast0 t := by
    intro x₀ hx₀_star t_M j₀ ht_M hj₀ hj₀_eq
    have hτ_ext : fc1iMapTet4 unlift t_M ∈ T_ext_raw := (hM2_tet_iff t_M).mp ht_M
    have hτ_mem : fc1iMapTet4 unlift t_M ∈ K_bis.tets := (List.mem_filter.mp hτ_ext).1
    rw [hTets_Kbis] at hτ_mem
    rcases List.mem_flatMap.mp hτ_mem with ⟨t, ht, hτ_sub⟩
    have hx₀_in_τ : (fc1tCast0 x₀ : Fin K_bis.n) ∈ zhTetFinset (fc1iMapTet4 unlift t_M) := by
      rw [hMapTet4_finset, ← hj₀_eq]
      exact Finset.mem_image_of_mem unlift hj₀
    have hx₀_t : x₀ ∈ zhTetFinset t := hParent_off ht hτ_sub hx₀_in_τ
    have hDisj : Disjoint (zhTetFinset t) C'₂ := hx₀_star t ht hx₀_t
    rw [hSubDisj_beta t ht hDisj, List.mem_singleton] at hτ_sub
    exact ⟨t, ht, hx₀_t, hDisj, hτ_sub⟩

  have hUntouched_bdry_fwd : ∀ {x₀ : Fin K'.n},
      (∀ t ∈ K'.tets, x₀ ∈ zhTetFinset t → Disjoint (zhTetFinset t) C'₂) →
      ∀ {f' : Finset (Fin K'.n)}, K'.isBdryFace f' → x₀ ∈ f' →
      ∃ F : Finset (Fin M₂.n), M₂.isBdryFace F ∧ F.image unlift = f'.image fc1tCast0 := by
    intro x₀ hx₀_star f' hf'_bf hx₀_f'
    rcases (hBdryFace_iff_unique K' hFC1_K'.2.1 f').mp hf'_bf with ⟨hf'_card, t₀, ht₀, hf'_sub, ht₀_uniq⟩
    have hDisj₀ : Disjoint (zhTetFinset t₀) C'₂ := hx₀_star t₀ ht₀ (hf'_sub hx₀_f')
    have hf'_not_C2 : ∀ x ∈ f', x ∉ C'₂ := fun x hx => Finset.disjoint_left.mp hDisj₀ (hf'_sub hx)
    let F : Finset (Fin M₂.n) := f'.attach.image (fun v => liftOff v.1 (hf'_not_C2 v.1 v.2))
    have hF_img : F.image unlift = f'.image fc1tCast0 := by
      ext q
      simp only [F, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨j, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, (hUnlift_liftOff x (hf'_not_C2 x hx)).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨liftOff x (hf'_not_C2 x hx), ⟨x, hx, rfl⟩, hUnlift_liftOff x (hf'_not_C2 x hx)⟩
    have hF_card : F.card = 3 := by
      have h1 : (F.image unlift).card = F.card := Finset.card_image_of_injective F hUnlift_inj
      have h2 : (f'.image (@fc1tCast0 K'.n m_len)).card = f'.card :=
        Finset.card_image_of_injective f' hCast0_inj
      rw [← h1, hF_img, h2, hf'_card]
    obtain ⟨t_M₀, ht_M₀, hmap₀⟩ := hDisj_tet_to_M2 ht₀ hDisj₀
    have hF_sub₀ : F ⊆ zhTetFinset t_M₀ := by
      intro j hj
      have hj_img : unlift j ∈ (zhTetFinset t_M₀).image unlift := by
        rw [← hMapTet4_finset, hmap₀, hMapTet4_finset]
        have hj_f : unlift j ∈ F.image unlift := Finset.mem_image_of_mem unlift hj
        rw [hF_img] at hj_f
        exact Finset.image_subset_image hf'_sub hj_f
      rcases Finset.mem_image.mp hj_img with ⟨j', hj', hjj'⟩
      exact hUnlift_inj hjj' ▸ hj'
    refine ⟨F, (hBdryFace_iff_unique M₂ hFC1_M2.2.1 F).mpr ⟨hF_card, t_M₀, ht_M₀, hF_sub₀, ?_⟩, hF_img⟩
    intro t_M ht_M hF_sub
    let j₀ := liftOff x₀ (hf'_not_C2 x₀ hx₀_f')
    have hj₀_F : j₀ ∈ F := Finset.mem_image.mpr ⟨⟨x₀, hx₀_f'⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨t, ht, _, _, hmap⟩ :=
      hUntouched_M2_tet_back hx₀_star ht_M (hF_sub hj₀_F)
        (hUnlift_liftOff x₀ (hf'_not_C2 x₀ hx₀_f'))
    have hf'_sub_t : f' ⊆ zhTetFinset t := by
      intro x hx
      have hcx : (fc1tCast0 x : Fin K_bis.n) ∈ (zhTetFinset t).image fc1tCast0 := by
        rw [← hMapTet4_finset, ← hmap, hMapTet4_finset]
        refine Finset.image_subset_image hF_sub ?_
        rw [hF_img]
        exact Finset.mem_image_of_mem _ hx
      rcases Finset.mem_image.mp hcx with ⟨x', hx', hxx'⟩
      exact hCast0_inj hxx' ▸ hx'
    have htt₀ : t = t₀ := ht₀_uniq t ht hf'_sub_t
    subst htt₀
    exact hMapTet4_inj hUnlift_inj (hmap.trans hmap₀.symm)

  have hUntouched_bdry_bwd : ∀ {x₀ : Fin K'.n}, x₀ ∉ C'₂ →
      (∀ t ∈ K'.tets, x₀ ∈ zhTetFinset t → Disjoint (zhTetFinset t) C'₂) →
      ∀ {F : Finset (Fin M₂.n)} {j₀ : Fin M₂.n},
        M₂.isBdryFace F → j₀ ∈ F → unlift j₀ = fc1tCast0 x₀ →
        ∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ x₀ ∈ f' ∧ F.image unlift = f'.image fc1tCast0 := by
    intro x₀ hx₀_not hx₀_star F j₀ hBF hj₀ hj₀_eq
    let F_bis := F.image unlift
    have hcx₀_off : (fc1tCast0 x₀ : Fin K_bis.n) ∈ V_off :=
      Finset.mem_image.mpr ⟨x₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₀, hx₀_not⟩, rfl⟩
    have hcx₀_Fbis : (fc1tCast0 x₀ : Fin K_bis.n) ∈ F_bis := by
      rw [← hj₀_eq]; exact Finset.mem_image_of_mem unlift hj₀
    have hNotLid : ¬ (F_bis ⊆ V_lid) :=
      fun hSub => Finset.disjoint_left.mp hDisj_Voff_Vlid hcx₀_off (hSub hcx₀_Fbis)
    have hBdry_iff_res := (hBdryIff F).mp hBF
    have hF_card : F.card = 3 := hBdry_iff_res.1
    have hKbis_bf : K_bis.isBdryFace F_bis := by
      rcases hBdry_iff_res.2 with ⟨hSub, _⟩ | ⟨_, hbf⟩
      · exact absurd hSub hNotLid
      · exact hbf
    rcases (hBdryFace_iff_unique K_bis hFC1_Kbis.2.1 F_bis).mp hKbis_bf with
      ⟨hFbis_card, τ₀, hτ₀_mem, hFbis_sub, hτ₀_uniq⟩
    rw [hTets_Kbis] at hτ₀_mem
    rcases List.mem_flatMap.mp hτ₀_mem with ⟨t₀, ht₀, hτ₀_sub⟩
    have hx₀_t₀ : x₀ ∈ zhTetFinset t₀ := hParent_off ht₀ hτ₀_sub (hFbis_sub hcx₀_Fbis)
    have hDisj₀ : Disjoint (zhTetFinset t₀) C'₂ := hx₀_star t₀ ht₀ hx₀_t₀
    have hτ₀_eq : τ₀ = fc1iMapTet4 fc1tCast0 t₀ := by
      rw [hSubDisj_beta t₀ ht₀ hDisj₀, List.mem_singleton] at hτ₀_sub
      exact hτ₀_sub
    subst hτ₀_eq
    let f' : Finset (Fin K'.n) := (zhTetFinset t₀).filter (fun x => fc1tCast0 x ∈ F_bis)
    have hf'_img : f'.image (@fc1tCast0 K'.n m_len) = F_bis := by
      ext q
      simp only [f', Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hqx⟩, rfl⟩; exact hqx
      · intro hq
        have hq_t₀ : q ∈ (zhTetFinset t₀).image (@fc1tCast0 K'.n m_len) := by
          rw [← hMapTet4_finset]; exact hFbis_sub hq
        rcases Finset.mem_image.mp hq_t₀ with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨hx, hq⟩, rfl⟩
    have hf'_card : f'.card = 3 := by
      have hc := Finset.card_image_of_injective f' (@hCast0_inj K'.n m_len)
      rw [hf'_img, hFbis_card] at hc
      exact hc.symm
    have hx₀_f' : x₀ ∈ f' := Finset.mem_filter.mpr ⟨hx₀_t₀, hcx₀_Fbis⟩
    refine ⟨f', (hBdryFace_iff_unique K' hFC1_K'.2.1 f').mpr
      ⟨hf'_card, t₀, ht₀, Finset.filter_subset _ _, ?_⟩, hx₀_f', hf'_img.symm⟩
    intro t₁ ht₁ hf'_sub₁
    have hDisj₁ : Disjoint (zhTetFinset t₁) C'₂ := hx₀_star t₁ ht₁ (hf'_sub₁ hx₀_f')
    have hτ₁_mem : (fc1iMapTet4 (@fc1tCast0 K'.n m_len) t₁) ∈ K_bis.tets :=
      (List.mem_filter.mp (hDisj_tet_in_ext ht₁ hDisj₁)).1
    have hFbis_sub₁ : F_bis ⊆ zhTetFinset (fc1iMapTet4 (@fc1tCast0 K'.n m_len) t₁) := by
      rw [hMapTet4_finset, ← hf'_img]
      exact Finset.image_subset_image hf'_sub₁
    exact hMapTet4_inj hCast0_inj (hτ₀_uniq _ hτ₁_mem hFbis_sub₁)

  
  have hv_r2'_star : ∀ (i : Fin 4), ∀ t ∈ K'.tets, v_r2' i ∈ zhTetFinset t →
      Disjoint (zhTetFinset t) C'₂ := by
    intro i t ht hvi
    by_contra hNotDisj
    rw [Finset.not_disjoint_iff_nonempty_inter] at hNotDisj
    exact ((hDisjShell_C2 t ht hNotDisj).2 i).1 hvi

  have hv_r3'_star : ∀ (i : Fin 4), ∀ t ∈ K'.tets, v_r3' i ∈ zhTetFinset t →
      Disjoint (zhTetFinset t) C'₂ := by
    intro i t ht hvi
    by_contra hNotDisj
    rw [Finset.not_disjoint_iff_nonempty_inter] at hNotDisj
    exact ((hDisjShell_C2 t ht hNotDisj).2 i).2 hvi

  have hv_r2'_not_C2 : ∀ i : Fin 4, v_r2' i ∉ C'₂ := by
    intro i hmem
    obtain ⟨t, ht, hvi⟩ := hFC1_K'.2.2.2.1 (v_r2' i)
    exact Finset.disjoint_left.mp (hv_r2'_star i t ht hvi) hvi hmem

  have hv_r3'_not_C2 : ∀ i : Fin 4, v_r3' i ∉ C'₂ := by
    intro i hmem
    obtain ⟨t, ht, hvi⟩ := hFC1_K'.2.2.2.1 (v_r3' i)
    exact Finset.disjoint_left.mp (hv_r3'_star i t ht hvi) hvi hmem

  have hι_sph'_not_C2 : ∀ (j : Fin m_sph) (i : Fin (S_sph j).n), ι_sph' j i ∉ C'₂ := by
    intro j i
    exact Finset.disjoint_left.mp (hSph_K' j).2.2.1
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))

  have hι_sph'_star : ∀ (j : Fin m_sph) (i : Fin (S_sph j).n),
      ∀ t ∈ K'.tets, ι_sph' j i ∈ zhTetFinset t → Disjoint (zhTetFinset t) C'₂ := by
    intro j i t ht hmem
    by_contra hNotDisj
    rw [Finset.not_disjoint_iff_nonempty_inter] at hNotDisj
    have hmem_all : ι_sph' j i ∈ V_sph_all :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    exact Finset.disjoint_left.mp (hStar_C2 t ht hNotDisj).1 hmem hmem_all

  let v_r2₂ : Fin 4 → Fin M₂.n := fun i => liftOff (v_r2' i) (hv_r2'_not_C2 i)
  let v_r3₂ : Fin 4 → Fin M₂.n := fun i => liftOff (v_r3' i) (hv_r3'_not_C2 i)
  let ι_sph₂ : (j : Fin m_sph) → Fin (S_sph j).n → Fin M₂.n :=
    fun j i => liftOff (ι_sph' j i) (hι_sph'_not_C2 j i)
  let S_mid₂ : Set (Fin M₂.n → ℝ) := cut2epmSMid2 M₂ v_r2₂
  let T_mer : Set (Fin M₂.n → ℝ) := cut2epmTMer M₂ S_mid₂
  let N_col : Set (Fin W₁₁.n → ℝ) := cut2eWeightedCollarSet K' ι_K' h' c₁ δ C'₂
  let A_lo : Set (Fin W₁₁.n → ℝ) := cut2eWeightedLidSet K' ι_K' h' c₁ δ C'₂ false
  let A_hi : Set (Fin W₁₁.n → ℝ) := cut2eWeightedLidSet K' ι_K' h' c₁ δ C'₂ true

  have hUnlift_vr2₂ : ∀ i : Fin 4, unlift (v_r2₂ i) = fc1tCast0 (v_r2' i) :=
    fun i => hUnlift_liftOff (v_r2' i) (hv_r2'_not_C2 i)
  have hUnlift_vr3₂ : ∀ i : Fin 4, unlift (v_r3₂ i) = fc1tCast0 (v_r3' i) :=
    fun i => hUnlift_liftOff (v_r3' i) (hv_r3'_not_C2 i)
  have hUnlift_sph₂ : ∀ (j : Fin m_sph) (i : Fin (S_sph j).n),
      unlift (ι_sph₂ j i) = fc1tCast0 (ι_sph' j i) :=
    fun j i => hUnlift_liftOff (ι_sph' j i) (hι_sph'_not_C2 j i)

  
  have hInj_vr2₂ : Function.Injective v_r2₂ := by
    intro i₁ i₂ hEq
    have h1 := congrArg unlift hEq
    rw [hUnlift_vr2₂, hUnlift_vr2₂] at h1
    exact hShell_K'.1 (hCast0_inj h1)

  have hInj_vr3₂ : Function.Injective v_r3₂ := by
    intro i₁ i₂ hEq
    have h1 := congrArg unlift hEq
    rw [hUnlift_vr3₂, hUnlift_vr3₂] at h1
    exact hShell_K'.2.1 (hCast0_inj h1)

  have hNe_vr23₂ : ∀ i j : Fin 4, v_r2₂ i ≠ v_r3₂ j := by
    intro i j hEq
    have h1 := congrArg unlift hEq
    rw [hUnlift_vr2₂, hUnlift_vr3₂] at h1
    exact hShell_K'.2.2.1 i j (hCast0_inj h1)

  have hShell_M2 : wtHasOuterShell12 W₁₁ M₂ t₀ ι₂_ext S_mid₂ r₂ r₃ v_r2₂ v_r3₂ := by
    have hPatVert : ∀ (b : Bool) (p : Fin 4),
        unlift (if b then v_r2₂ p else v_r3₂ p) = fc1tCast0 (if b then v_r2' p else v_r3' p) := by
      intro b p
      cases b
      · exact hUnlift_vr3₂ p
      · exact hUnlift_vr2₂ p
    refine ⟨hInj_vr2₂, hInj_vr3₂, hNe_vr23₂, ?_, ?_, rfl, ?_, ?_⟩
    · intro j
      rw [(hOff_eval (hUnlift_vr2₂ j)).2.1]
      exact hShell_K'.2.2.2.1 j
    · intro j
      rw [(hOff_eval (hUnlift_vr3₂ j)).2.1]
      exact hShell_K'.2.2.2.2.1 j
    · intro pat hpat
      have ht_pat : (if pat.2.2.2.2.1 then v_r2' pat.1 else v_r3' pat.1,
          if pat.2.2.2.2.2.1 then v_r2' pat.2.1 else v_r3' pat.2.1,
          if pat.2.2.2.2.2.2.1 then v_r2' pat.2.2.1 else v_r3' pat.2.2.1,
          if pat.2.2.2.2.2.2.2 then v_r2' pat.2.2.2.1 else v_r3' pat.2.2.2.1) ∈ K'.tets :=
        hShell_K'.2.2.2.2.2.2.1 pat hpat
      set t_p := (if pat.2.2.2.2.1 then v_r2' pat.1 else v_r3' pat.1,
          if pat.2.2.2.2.2.1 then v_r2' pat.2.1 else v_r3' pat.2.1,
          if pat.2.2.2.2.2.2.1 then v_r2' pat.2.2.1 else v_r3' pat.2.2.1,
          if pat.2.2.2.2.2.2.2 then v_r2' pat.2.2.2.1 else v_r3' pat.2.2.2.1)
      have hDisj_p : Disjoint (zhTetFinset t_p) C'₂ := by
        cases hb : pat.2.2.2.2.1
        · exact hv_r3'_star pat.1 t_p ht_pat (by simp [t_p, hb, zhTetFinset])
        · exact hv_r2'_star pat.1 t_p ht_pat (by simp [t_p, hb, zhTetFinset])
      obtain ⟨t_M, ht_M, hmap⟩ := hDisj_tet_to_M2 ht_pat hDisj_p
      set t_M_pat : Fin M₂.n × Fin M₂.n × Fin M₂.n × Fin M₂.n :=
        (if pat.2.2.2.2.1 then v_r2₂ pat.1 else v_r3₂ pat.1,
         if pat.2.2.2.2.2.1 then v_r2₂ pat.2.1 else v_r3₂ pat.2.1,
         if pat.2.2.2.2.2.2.1 then v_r2₂ pat.2.2.1 else v_r3₂ pat.2.2.1,
         if pat.2.2.2.2.2.2.2 then v_r2₂ pat.2.2.2.1 else v_r3₂ pat.2.2.2.1)
      have hmap_pat : fc1iMapTet4 unlift t_M_pat = fc1iMapTet4 fc1tCast0 t_p :=
        Prod.ext (hPatVert _ _) (Prod.ext (hPatVert _ _) (Prod.ext (hPatVert _ _) (hPatVert _ _)))
      have heq_tM : t_M = t_M_pat := hMapTet4_inj hUnlift_inj (hmap.trans hmap_pat.symm)
      change t_M_pat ∈ M₂.tets
      rwa [← heq_tM]
    · intro t_M ht_M ⟨j, hj_in⟩
      obtain ⟨t, ht, hvj_t, _, hmap⟩ :=
        hUntouched_M2_tet_back (hv_r2'_star j) ht_M hj_in (hUnlift_vr2₂ j)
      obtain ⟨pat, hpat, ht_eq⟩ := hShell_K'.2.2.2.2.2.2.2 t ht ⟨j, hvj_t⟩
      refine ⟨pat, hpat, ?_⟩
      apply hMapTet4_inj hUnlift_inj
      rw [hmap, ht_eq]
      exact Prod.ext (hPatVert _ _).symm (Prod.ext (hPatVert _ _).symm
        (Prod.ext (hPatVert _ _).symm (hPatVert _ _).symm))

  have hClosed_Smid2 : IsClosed S_mid₂ :=
    isClosed_iUnion_of_finite fun i => hClosed_simplex M₂.n ((Finset.univ.erase i).image v_r2₂)

  have hClosed_Tmer : IsClosed T_mer := by
    let S_faces : Set (Finset (Fin M₂.n)) :=
      {F | M₂.isBdryFace F ∧ ¬ (zhSimplexCarrier M₂.n F ⊆ S_mid₂)}
    have hEq : T_mer = ⋃ F ∈ S_faces, zhSimplexCarrier M₂.n F := by
      ext w
      simp only [T_mer, cut2epmTMer, S_faces, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨F, h1, h2, h3⟩ => ⟨F, ⟨h1, h2⟩, h3⟩, fun ⟨F, ⟨h1, h2⟩, h3⟩ => ⟨F, h1, h2, h3⟩⟩
    rw [hEq]
    exact (Set.toFinite S_faces).isClosed_biUnion fun F _ => hClosed_simplex M₂.n F

  have hSmid2_faces_bdry : ∀ i : Fin 4, M₂.isBdryFace ((Finset.univ.erase i).image v_r2₂) := by
    intro i
    let E_i : Finset (Fin 4) := Finset.univ.erase i
    let F'_i : Finset (Fin K'.n) := E_i.image v_r2'
    let F_i : Finset (Fin M₂.n) := E_i.image v_r2₂
    have hEi_card : E_i.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
      simp
    have hF'i_card : F'_i.card = 3 := by
      rw [Finset.card_image_of_injective E_i hShell_K'.1, hEi_card]
    let b_i : Fin K'.n → ℝ := ∑ k ∈ E_i, (1 / 3 : ℝ) • Pi.single (v_r2' k) (1 : ℝ)
    have hbi_mem : b_i ∈ zhSimplexCarrier K'.n F'_i := by
      refine ⟨fun x => ?_, ?_, fun x hx => ?_⟩
      · simp only [b_i, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num) ?_
        by_cases hxk : x = v_r2' k <;> simp [hxk]
      · have h1 : (∑ x : Fin K'.n, b_i x) =
            ∑ x : Fin K'.n, ∑ k ∈ E_i, (1 / 3 : ℝ) * (Pi.single (v_r2' k) (1 : ℝ) : Fin K'.n → ℝ) x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [b_i, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [h1, Finset.sum_comm]
        have h2 : ∀ k ∈ E_i,
            (∑ x : Fin K'.n, (1 / 3 : ℝ) * (Pi.single (v_r2' k) (1 : ℝ) : Fin K'.n → ℝ) x) = 1 / 3 := by
          intro k _
          rw [Finset.sum_eq_single (v_r2' k)]
          · simp
          · intro x _ hne; rw [Pi.single_eq_of_ne hne, mul_zero]
          · intro h_abs; exact absurd (Finset.mem_univ _) h_abs
        rw [Finset.sum_congr rfl h2, Finset.sum_const, hEi_card]
        norm_num
      · simp only [b_i, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : x ≠ v_r2' k := fun h => hx (Finset.mem_image.mpr ⟨k, hk, h.symm⟩)
        rw [Pi.single_eq_of_ne hne, mul_zero]
    have hbi_Smid : b_i ∈ S_mid_K' := by
      rw [hShell_K'.2.2.2.2.2.1, Set.mem_iUnion]
      exact ⟨i, hbi_mem⟩
    have hbi_bdry : b_i ∈ K'.bdryCarrier := by
      rw [hBdry_K']
      exact Or.inr hbi_Smid
    rcases hbi_bdry with ⟨f'_b, hf'_b, hbi_fb⟩
    have hF'_sub_fb : F'_i ⊆ f'_b := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      apply hSimplex_pos_mem hbi_fb (v_r2' k)
      have hval : b_i (v_r2' k) = 1 / 3 := by
        simp only [b_i, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk
          rw [Pi.single_eq_of_ne (fun h => hmk (hShell_K'.1 h).symm), mul_zero]
        · intro h_abs; exact absurd hk h_abs
      rw [hval]
      norm_num
    have hF'_eq : F'_i = f'_b :=
      Finset.eq_of_subset_of_card_le hF'_sub_fb (by rw [hf'_b.1, hF'i_card])
    have hf'_bf : K'.isBdryFace F'_i := hF'_eq.symm ▸ hf'_b
    let k₀ : Fin 4 := if i = 0 then 1 else 0
    have hk₀_ne : k₀ ≠ i := by
      dsimp only [k₀]
      split_ifs with hi
      · rw [hi]; decide
      · exact Ne.symm hi
    have hk₀_in : v_r2' k₀ ∈ F'_i :=
      Finset.mem_image_of_mem v_r2' (Finset.mem_erase.mpr ⟨hk₀_ne, Finset.mem_univ k₀⟩)
    obtain ⟨F_lift, hF_lift_bf, hF_lift_img⟩ :=
      hUntouched_bdry_fwd (hv_r2'_star k₀) hf'_bf hk₀_in
    have hFi_img : F_i.image unlift = F_lift.image unlift := by
      rw [hF_lift_img]
      ext q
      simp only [F_i, F'_i, Finset.mem_image]
      constructor
      · rintro ⟨j, ⟨k, hk, rfl⟩, rfl⟩
        exact ⟨v_r2' k, ⟨k, hk, rfl⟩, (hUnlift_vr2₂ k).symm⟩
      · rintro ⟨x, ⟨k, hk, rfl⟩, rfl⟩
        exact ⟨v_r2₂ k, ⟨k, hk, rfl⟩, hUnlift_vr2₂ k⟩
    have hFi_eq : F_i = F_lift := hFinset_image_inj hUnlift_inj hFi_img
    change M₂.isBdryFace F_i
    rwa [hFi_eq]

  have hBdry_M2 : M₂.bdryCarrier = T_mer ∪ S_mid₂ := by
    ext w
    constructor
    · rintro ⟨F, hBF, hw_F⟩
      by_cases hSub : zhSimplexCarrier M₂.n F ⊆ S_mid₂
      · exact Or.inr (hSub hw_F)
      · exact Or.inl ⟨F, hBF, hSub, hw_F⟩
    · rintro (⟨F, hBF, _, hw_F⟩ | hw_Smid)
      · exact ⟨F, hBF, hw_F⟩
      · rcases Set.mem_iUnion.mp hw_Smid with ⟨i, hw_Fi⟩
        exact ⟨(Finset.univ.erase i).image v_r2₂, hSmid2_faces_bdry i, hw_Fi⟩

  have hDisj_Tmer_Smid2 : Disjoint T_mer S_mid₂ := by
    rw [Set.disjoint_left]
    rintro w ⟨F, hBF, hNotSub, hw_F⟩ hw_Smid
    rcases Set.mem_iUnion.mp hw_Smid with ⟨i₀, hw_Fi₀⟩
    obtain ⟨j₀, hj₀_F, hw_pos⟩ := hSimplex_exists_pos hw_F
    have hj₀_Fi₀ : j₀ ∈ (Finset.univ.erase i₀).image v_r2₂ :=
      hSimplex_pos_mem hw_Fi₀ j₀ (ne_of_gt hw_pos)
    rcases Finset.mem_image.mp hj₀_Fi₀ with ⟨k₀, _, rfl⟩
    obtain ⟨f', hf'_bf, hk₀_f', hF_img⟩ :=
      hUntouched_bdry_bwd (hv_r2'_not_C2 k₀) (hv_r2'_star k₀) hBF hj₀_F (hUnlift_vr2₂ k₀)
    let k₁ : Fin 4 := if k₀ = 0 then 1 else 0
    have hk₁_ne : k₀ ≠ k₁ := by
      dsimp only [k₁]
      split_ifs with hk₀
      · rw [hk₀]; decide
      · exact hk₀
    have hek₀_Smid : (Pi.single (v_r2' k₀) (1 : ℝ) : Fin K'.n → ℝ) ∈ S_mid_K' := by
      rw [hShell_K'.2.2.2.2.2.1, Set.mem_iUnion]
      exact ⟨k₁, hSingle_mem K'.n _ _
        (Finset.mem_image_of_mem v_r2' (Finset.mem_erase.mpr ⟨hk₁_ne, Finset.mem_univ k₀⟩))⟩
    have hek₀_f' : (Pi.single (v_r2' k₀) (1 : ℝ) : Fin K'.n → ℝ) ∈ zhSimplexCarrier K'.n f' :=
      hSingle_mem K'.n f' (v_r2' k₀) hk₀_f'
    have hf'_sub_Smid : zhSimplexCarrier K'.n f' ⊆ S_mid_K' := by
      rcases hBdryFaceTri_K' f' hf'_bf with h_m | h_p | h_s
      · exact False.elim (Set.disjoint_left.mp hDisj_TKm_Smid (h_m hek₀_f') hek₀_Smid)
      · exact False.elim (Set.disjoint_left.mp hDisj_TKp_Smid (h_p hek₀_f') hek₀_Smid)
      · exact h_s
    have hf'_sub_img : f' ⊆ Finset.univ.image v_r2' := by
      intro x hx
      have hex : (Pi.single x (1 : ℝ) : Fin K'.n → ℝ) ∈ S_mid_K' :=
        hf'_sub_Smid (hSingle_mem K'.n f' x hx)
      rw [hShell_K'.2.2.2.2.2.1, Set.mem_iUnion] at hex
      rcases hex with ⟨i, hex_i⟩
      have hx_in : x ∈ (Finset.univ.erase i).image v_r2' :=
        hSimplex_pos_mem hex_i x (by simp)
      exact Finset.image_subset_image (Finset.erase_subset i Finset.univ) hx_in
    have hlt_card : f'.card < (Finset.univ.image v_r2').card := by
      rw [hf'_bf.1, Finset.card_image_of_injective Finset.univ hShell_K'.1]
      simp
    obtain ⟨y, hy_img, hy_not_f'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
    rcases Finset.mem_image.mp hy_img with ⟨i₁, _, rfl⟩
    have hf'_sub_erase : f' ⊆ (Finset.univ.erase i₁).image v_r2' := by
      intro x hx
      rcases Finset.mem_image.mp (hf'_sub_img hx) with ⟨k, _, rfl⟩
      have hki₁ : k ≠ i₁ := fun heq => hy_not_f' (heq ▸ hx)
      exact Finset.mem_image_of_mem v_r2' (Finset.mem_erase.mpr ⟨hki₁, Finset.mem_univ k⟩)
    have hF_sub_erase : F ⊆ (Finset.univ.erase i₁).image v_r2₂ := by
      intro j hj
      have hj_img : unlift j ∈ f'.image (@fc1tCast0 K'.n m_len) :=
        hF_img ▸ Finset.mem_image_of_mem unlift hj
      rcases Finset.mem_image.mp hj_img with ⟨x, hx, hj_eq⟩
      rcases Finset.mem_image.mp (hf'_sub_erase hx) with ⟨k, hk_er, rfl⟩
      have hjeq : j = v_r2₂ k :=
        hUnlift_inj (hj_eq.symm.trans (hUnlift_vr2₂ k).symm)
      exact hjeq ▸ Finset.mem_image_of_mem v_r2₂ hk_er
    apply hNotSub
    intro z hz
    exact Set.mem_iUnion.mpr ⟨i₁, hSimplex_mono M₂.n hF_sub_erase hz⟩

  have hIotaK2_Smid2 : ι_K₂' '' S_mid₂ ⊆ S_mid_K' := by
    rintro z ⟨w, hw_Smid, rfl⟩
    rcases Set.mem_iUnion.mp hw_Smid with ⟨i, hw_Fi⟩
    rw [hShell_K'.2.2.2.2.2.1, Set.mem_iUnion]
    refine ⟨i, ?_⟩
    let φ_r2 : Fin M₂.n → Fin K'.n := fun j =>
      if h : ∃ k : Fin 4, j = v_r2₂ k then v_r2' (Classical.choose h) else v_r2' 0
    have hφ_eq : ∀ k : Fin 4, φ_r2 (v_r2₂ k) = v_r2' k := by
      intro k
      have hex : ∃ k' : Fin 4, v_r2₂ k = v_r2₂ k' := ⟨k, rfl⟩
      dsimp only [φ_r2]
      rw [dif_pos hex]
      exact congrArg v_r2' (hInj_vr2₂ (Classical.choose_spec hex)).symm
    have hImg_eq : ((Finset.univ.erase i).image v_r2₂).image φ_r2 =
        (Finset.univ.erase i).image v_r2' := by
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨j, ⟨k, hk, rfl⟩, rfl⟩
        exact ⟨k, hk, (hφ_eq k).symm⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨v_r2₂ k, ⟨k, hk, rfl⟩, hφ_eq k⟩
    rw [← hImg_eq]
    refine hLinear_mapsTo_simplex ι_K₂' ((Finset.univ.erase i).image v_r2₂) φ_r2 ?_ w hw_Fi
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
    rw [hφ_eq k]
    exact (hOff_eval (hUnlift_vr2₂ k)).1

  have hCont_ιK2' : Continuous ι_K₂' :=
    LinearMap.continuous_of_finiteDimensional ι_K₂'

  have hCont_ψext : ContinuousOn ψ_ext M₂.carrier :=
    hCont_ψ'.comp hCont_ιK2'.continuousOn hMapsTo_ιK2'

  have hEx_Gext : ∃ G_ext : ℝ × (Fin M₂.n → ℝ) → AddCircle (1 : ℝ),
      ContinuousOn G_ext (Set.Icc (0 : ℝ) 1 ×ˢ M₂.carrier) ∧
      (∀ w ∈ M₂.carrier, ∀ w₁ ∈ M₁_ext.carrier,
        ι₂_ext w = ι₁_ext w₁ → G_ext (0, w) = (φ₁ w₁).2.1) ∧
      (∀ w ∈ M₂.carrier, G_ext (1, w) = ψ_ext w) := by
    obtain ⟨G', hCont_G', hG'0, hG'1⟩ := hEx_G'
    refine ⟨fun p => G' (p.1, ι_K₂' p.2), ?_, ?_, ?_⟩
    · refine hCont_G'.comp (continuous_fst.prodMk (hCont_ιK2'.comp continuous_snd)).continuousOn ?_
      rintro ⟨t_s, w⟩ ⟨ht_s, hw⟩
      exact ⟨ht_s, hMapsTo_ιK2' hw⟩
    · intro w hw w₁ hw₁ hEq
      exact hG'0 (ι_K₂' w) (hMapsTo_ιK2' hw) w₁ hw₁ hEq
    · intro w hw
      exact hG'1 (ι_K₂' w) (hMapsTo_ιK2' hw)

  have hψext_Smid2 : ∀ w ∈ S_mid₂, ψ_ext w = 0 :=
    fun w hw => hψ'_Smid (ι_K₂' w) (hIotaK2_Smid2 ⟨w, hw, rfl⟩)

  
  have hDisj_Ncol_r3 : Disjoint N_col (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) := by
    rw [Set.disjoint_left]
    rintro z ⟨t, ht, hne, w, hw, _, rfl⟩ hz_r3
    exact Set.disjoint_left.mp (hStar_C2 t ht hne).2.1 ⟨w, hw, rfl⟩ hz_r3

  have hM2_sub_M1 : (ι₂_ext '' M₂.carrier) ⊆ (ι₁_ext '' M₁_ext.carrier) := by
    rw [← hImg_K']
    rintro z ⟨w, hw, rfl⟩
    exact ⟨ι_K₂' w, hMapsTo_ιK2' hw, rfl⟩

  have hNcol_sub_M1 : N_col ⊆ (ι₁_ext '' M₁_ext.carrier) := by
    rw [← hImg_K']
    rintro z ⟨t, ht, _, w, hw, _, rfl⟩
    exact ⟨w, ⟨t, ht, hw⟩, rfl⟩

  have hDisj_M2_r2 : Disjoint (ι₂_ext '' M₂.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) :=
    hDisj_M1_r2.mono_left hM2_sub_M1

  have hCarrier_union : (ι₁_ext '' M₁_ext.carrier) = (ι₂_ext '' M₂.carrier) ∪ N_col := by
    apply Set.Subset.antisymm
    · rw [← hImg_K']
      rintro z ⟨w', hw'_carr, rfl⟩
      have hw_bis_carr : σ_tot w' ∈ K_bis.carrier := hMapsTo_σtot hw'_carr
      have hπ_wbis : π_tot (σ_tot w') = w' := hRight_πσ w'
      rcases hw_bis_carr with ⟨τ, hτ_mem, hw_bis_τ⟩
      by_cases hDisj_τ : Disjoint (zhTetFinset τ) C'₂_bis
      · left
        have hτ_ext : τ ∈ T_ext_raw := List.mem_filter.mpr ⟨hτ_mem, decide_eq_true hDisj_τ⟩
        obtain ⟨w_M, hw_M, hemb_eq⟩ := (hEmb_carrier_iff (σ_tot w')).mpr ⟨τ, hτ_ext, hw_bis_τ⟩
        refine ⟨w_M, hw_M, ?_⟩
        change ι_K' (π_tot (emb_M w_M)) = ι_K' w'
        rw [hemb_eq, hπ_wbis]
      · right
        rw [Finset.not_disjoint_iff_nonempty_inter] at hDisj_τ
        have hτ_flat := hτ_mem
        rw [hTets_Kbis] at hτ_flat
        rcases List.mem_flatMap.mp hτ_flat with ⟨t, ht, hτ_sub⟩
        rcases hDisj_τ with ⟨q, hq_inter⟩
        rcases Finset.mem_inter.mp hq_inter with ⟨hq_τ, hq_C2⟩
        rcases Finset.mem_image.mp hq_C2 with ⟨u, hu_C2, rfl⟩
        have hne_t : (zhTetFinset t ∩ C'₂).Nonempty :=
          ⟨u, Finset.mem_inter.mpr ⟨hParent_off ht hτ_sub hq_τ, hu_C2⟩⟩
        have hw'_t : w' ∈ zhSimplexCarrier K'.n (zhTetFinset t) := by
          rw [← hSubCarrier t ht]
          exact Set.mem_biUnion (List.mem_toFinset.mpr hτ_sub) ⟨σ_tot w', hw_bis_τ, hπ_wbis⟩
        have hle_δ : |(∑ i : Fin K'.n, w' i * h' i) - c₁| ≤ δ := by
          rw [← hπ_wbis]
          exact (((hCrossTetSpec t ht hne_t).2.2 τ hτ_sub (σ_tot w') hw_bis_τ).1
            ⟨fc1tCast0 u, hq_inter⟩).1
        exact ⟨t, ht, hne_t, w', hw'_t, hle_δ, rfl⟩
    · exact Set.union_subset hM2_sub_M1 hNcol_sub_M1

  have hLid_union_iff : ∀ z : Fin W₁₁.n → ℝ, z ∈ A_lo ∪ A_hi ↔
      ∃ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty ∧
        ∃ w ∈ zhSimplexCarrier K'.n (zhTetFinset t),
          |(∑ i : Fin K'.n, w i * h' i) - c₁| = δ ∧ ι_K' w = z := by
    intro z
    constructor
    · rintro (⟨t, ht, hne, w, hw, heq, rfl⟩ | ⟨t, ht, hne, w, hw, heq, rfl⟩)
      · refine ⟨t, ht, hne, w, hw, ?_, rfl⟩
        rw [if_neg Bool.false_ne_true] at heq
        rw [heq, show c₁ - δ - c₁ = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      · refine ⟨t, ht, hne, w, hw, ?_, rfl⟩
        rw [if_pos rfl] at heq
        rw [heq, show c₁ + δ - c₁ = δ by ring, abs_of_pos hδ_pos]
    · rintro ⟨t, ht, hne, w, hw, habs, rfl⟩
      rw [abs_eq (le_of_lt hδ_pos)] at habs
      rcases habs with hpos | hneg
      · right
        refine ⟨t, ht, hne, w, hw, ?_, rfl⟩
        rw [if_pos rfl]
        linarith
      · left
        refine ⟨t, ht, hne, w, hw, ?_, rfl⟩
        rw [if_neg Bool.false_ne_true]
        linarith

  have hLid_sub_Ncol : A_lo ∪ A_hi ⊆ N_col := by
    intro z hz
    rcases (hLid_union_iff z).mp hz with ⟨t, ht, hne, w, hw, habs, rfl⟩
    exact ⟨t, ht, hne, w, hw, le_of_eq habs, rfl⟩

  have hLidFace_M2_props : ∀ {F : Finset (Fin M₂.n)},
      F.card = 3 → F.image unlift ⊆ V_lid →
      (∃ τ ∈ T_ext_raw, F.image unlift ⊆ zhTetFinset τ) →
      M₂.isBdryFace F ∧ ¬ (zhSimplexCarrier M₂.n F ⊆ S_mid₂) ∧
      (∀ w_M ∈ zhSimplexCarrier M₂.n F, ι₂_ext w_M ∈ A_lo ∪ A_hi) := by
    intro F hF_card hF_lid ⟨τ_ext, hτ_ext, hF_sub_τ⟩
    have hBF : M₂.isBdryFace F :=
      (hBdryIff F).mpr ⟨hF_card, Or.inl ⟨hF_lid, τ_ext, hτ_ext, hF_sub_τ⟩⟩
    have hNotSmid : ¬ (zhSimplexCarrier M₂.n F ⊆ S_mid₂) := by
      intro hSub
      have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
      rcases hF_ne with ⟨j₀, hj₀_F⟩
      have he_Smid : (Pi.single j₀ (1 : ℝ) : Fin M₂.n → ℝ) ∈ S_mid₂ :=
        hSub (hSingle_mem M₂.n F j₀ hj₀_F)
      rcases Set.mem_iUnion.mp he_Smid with ⟨i₀, he_Fi₀⟩
      have hj₀_Fi₀ : j₀ ∈ (Finset.univ.erase i₀).image v_r2₂ :=
        hSimplex_pos_mem he_Fi₀ j₀ (by simp)
      rcases Finset.mem_image.mp hj₀_Fi₀ with ⟨k₀, _, rfl⟩
      have h_off : unlift (v_r2₂ k₀) ∈ V_off := by
        rw [hUnlift_vr2₂ k₀]
        exact Finset.mem_image.mpr ⟨v_r2' k₀,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_r2'_not_C2 k₀⟩, rfl⟩
      have h_lid : unlift (v_r2₂ k₀) ∈ V_lid := hF_lid (Finset.mem_image_of_mem unlift hj₀_F)
      exact Finset.disjoint_left.mp hDisj_Voff_Vlid h_off h_lid
    refine ⟨hBF, hNotSmid, fun w_M hw_M => ?_⟩
    have hτ_mem : τ_ext ∈ K_bis.tets := (List.mem_filter.mp hτ_ext).1
    have hτ_disj : Disjoint (zhTetFinset τ_ext) C'₂_bis :=
      of_decide_eq_true (List.mem_filter.mp hτ_ext).2
    rw [hTets_Kbis] at hτ_mem
    rcases List.mem_flatMap.mp hτ_mem with ⟨t_ext, ht_ext, hτ_sub⟩
    have hne_text : (zhTetFinset t_ext ∩ C'₂).Nonempty := by
      by_contra hNotNe
      rw [← Finset.not_disjoint_iff_nonempty_inter, Classical.not_not] at hNotNe
      have hτ_eq : τ_ext = fc1iMapTet4 fc1tCast0 t_ext := by
        rw [hSubDisj_beta t_ext ht_ext hNotNe, List.mem_singleton] at hτ_sub
        exact hτ_sub
      have hFbis_ne : (F.image unlift).Nonempty :=
        (Finset.card_pos.mp (by omega : 0 < F.card)).image unlift
      rcases hFbis_ne with ⟨q, hq_F⟩
      have hq_τ : q ∈ zhTetFinset τ_ext := hF_sub_τ hq_F
      rw [hτ_eq, hMapTet4_finset] at hq_τ
      rcases Finset.mem_image.mp hq_τ with ⟨x, _, rfl⟩
      have hq_lid : (fc1tCast0 x : Fin K_bis.n) ∈ V_lid := hF_lid hq_F
      have hval : K'.n ≤ (fc1tCast0 x : Fin K_bis.n).val :=
        (Finset.mem_filter.mp hq_lid).2
      have hx_lt := x.isLt
      dsimp only [fc1tCast0] at hval
      omega
    have hw_bis_F : emb_M w_M ∈ zhSimplexCarrier K_bis.n (F.image unlift) :=
      (hEmb_mem_simplex_iff F w_M).mpr hw_M
    have hw_bis_inter : emb_M w_M ∈ zhSimplexCarrier K_bis.n (zhTetFinset τ_ext ∩ V_lid) :=
      hSimplex_mono K_bis.n (Finset.subset_inter hF_sub_τ hF_lid) hw_bis_F
    have hw_bis_τ : emb_M w_M ∈ zhSimplexCarrier K_bis.n (zhTetFinset τ_ext) :=
      hSimplex_mono K_bis.n Finset.inter_subset_left hw_bis_inter
    have habs_eq : |(∑ i : Fin K'.n, (π_tot (emb_M w_M)) i * h' i) - c₁| = δ :=
      ((((hCrossTetSpec t_ext ht_ext hne_text).2.2 τ_ext hτ_sub (emb_M w_M) hw_bis_τ).2 hτ_disj).2).mpr
        hw_bis_inter
    have hw'_t : π_tot (emb_M w_M) ∈ zhSimplexCarrier K'.n (zhTetFinset t_ext) := by
      rw [← hSubCarrier t_ext ht_ext]
      exact Set.mem_biUnion (List.mem_toFinset.mpr hτ_sub) ⟨emb_M w_M, hw_bis_τ, rfl⟩
    exact (hLid_union_iff (ι₂_ext w_M)).mpr ⟨t_ext, ht_ext, hne_text, π_tot (emb_M w_M), hw'_t, habs_eq, rfl⟩

  have hLid_sub_Tmer : A_lo ∪ A_hi ⊆ ι₂_ext '' T_mer := by
    intro z hz
    rcases (hLid_union_iff z).mp hz with ⟨t, ht, hne, w', hw'_t, habs, rfl⟩
    have hw'_in : w' ∈ ⋃ τ ∈ (subTets t).toFinset, π_tot '' zhSimplexCarrier K_bis.n (zhTetFinset τ) := by
      rwa [hSubCarrier t ht]
    rcases Set.mem_iUnion₂.mp hw'_in with ⟨τ₀, hτ₀_fin, w_bis, hw_bis_τ₀, hπ_eq⟩
    have hτ₀_sub : τ₀ ∈ subTets t := List.mem_toFinset.mp hτ₀_fin
    have hw_bis_lid : w_bis ∈ zhSimplexCarrier K_bis.n (zhTetFinset τ₀ ∩ V_lid) := by
      by_cases hDisj : Disjoint (zhTetFinset τ₀) C'₂_bis
      · exact ((((hCrossTetSpec t ht hne).2.2 τ₀ hτ₀_sub w_bis hw_bis_τ₀).2 hDisj).2).mp
          (hπ_eq.symm ▸ habs)
      · rw [Finset.not_disjoint_iff_nonempty_inter] at hDisj
        exact ((((hCrossTetSpec t ht hne).2.2 τ₀ hτ₀_sub w_bis hw_bis_τ₀).1 hDisj).2).mp
          (hπ_eq.symm ▸ habs)
    obtain ⟨q₀, hq₀_inter, _⟩ := hSimplex_exists_pos hw_bis_lid
    obtain ⟨F_lid, hFlid_card, hFlid_lid, hInter_sub_Flid, _, hExt_len⟩ :=
      (hCrossTetSpec t ht hne).2.1 τ₀ hτ₀_sub ⟨q₀, hq₀_inter⟩
    have hExt_pos : 0 < (List.filter (fun σ => decide (F_lid ⊆ zhTetFinset σ))
        (cut2epmExtTetsRaw K' C'₂)).length := by
      rw [hExt_len]
      exact Nat.zero_lt_one
    obtain ⟨τ_ext, hτ_ext_filt⟩ := List.exists_mem_of_length_pos hExt_pos
    rcases List.mem_filter.mp hτ_ext_filt with ⟨hτ_ext, hFlid_sub_dec⟩
    have hFlid_sub_τ : F_lid ⊆ zhTetFinset τ_ext := of_decide_eq_true hFlid_sub_dec
    let F : Finset (Fin M₂.n) := F_lid.attach.image
      (fun q => rM ⟨q.1, τ_ext, hτ_ext, hFlid_sub_τ q.2⟩)
    have hF_img : F.image unlift = F_lid := by
      ext q
      simp only [F, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨j, ⟨q', hq', rfl⟩, rfl⟩
        rwa [hUnlift_rM]
      · intro hq
        exact ⟨rM ⟨q, τ_ext, hτ_ext, hFlid_sub_τ hq⟩, ⟨q, hq, rfl⟩, hUnlift_rM q _⟩
    have hF_card : F.card = 3 := by
      have h1 := Finset.card_image_of_injective F hUnlift_inj
      rw [hF_img, hFlid_card] at h1
      exact h1.symm
    obtain ⟨hBF_F, hNotSmid_F, _⟩ :=
      hLidFace_M2_props hF_card (hF_img ▸ hFlid_lid) ⟨τ_ext, hτ_ext, hF_img ▸ hFlid_sub_τ⟩
    have hw_bis_Flid : w_bis ∈ emb_M '' zhSimplexCarrier M₂.n F := by
      rw [hEmb_simplex F, hF_img]
      exact hSimplex_mono K_bis.n hInter_sub_Flid hw_bis_lid
    rcases hw_bis_Flid with ⟨w_M, hw_M_F, hemb_eq⟩
    refine ⟨w_M, ⟨F, hBF_F, hNotSmid_F, hw_M_F⟩, ?_⟩
    change ι_K' (π_tot (emb_M w_M)) = ι_K' w'
    rw [hemb_eq, hπ_eq]

  have hTmer_sub_carr : T_mer ⊆ M₂.carrier := by
    rintro w ⟨F, hBF, _, hw_F⟩
    rcases (hBdryFace_iff_unique M₂ hFC1_M2.2.1 F).mp hBF with ⟨_, t_M, ht_M, hF_sub, _⟩
    exact ⟨t_M, ht_M, hSimplex_mono M₂.n hF_sub hw_F⟩

  have hLid_sub_M2 : A_lo ∪ A_hi ⊆ ι₂_ext '' M₂.carrier :=
    hLid_sub_Tmer.trans (Set.image_mono hTmer_sub_carr)

  have hInter_M2_Ncol : (ι₂_ext '' M₂.carrier) ∩ N_col = A_lo ∪ A_hi := by
    apply Set.Subset.antisymm
    · rintro z ⟨⟨w_M, hw_M, rfl⟩, ⟨t_c, ht_c, hne_c, w'_c, hw'_c, hle_δ, hι_eq⟩⟩
      have hw'_eq : ι_K₂' w_M = w'_c :=
        hInj_ιK' (hMapsTo_ιK2' hw_M) ⟨t_c, ht_c, hw'_c⟩ hι_eq.symm
      obtain ⟨τ_e, hτ_e_ext, hw_bis_τe⟩ := (hEmb_carrier_iff (emb_M w_M)).mp ⟨w_M, hw_M, rfl⟩
      rcases List.mem_filter.mp hτ_e_ext with ⟨hτ_e_mem, hτ_e_disj_dec⟩
      have hτ_e_disj : Disjoint (zhTetFinset τ_e) C'₂_bis := of_decide_eq_true hτ_e_disj_dec
      rw [hTets_Kbis] at hτ_e_mem
      rcases List.mem_flatMap.mp hτ_e_mem with ⟨t_e, ht_e, hτ_e_sub⟩
      have hw'_te : w'_c ∈ zhSimplexCarrier K'.n (zhTetFinset t_e) := by
        rw [← hw'_eq, ← hSubCarrier t_e ht_e]
        exact Set.mem_biUnion (List.mem_toFinset.mpr hτ_e_sub) ⟨emb_M w_M, hw_bis_τe, rfl⟩
      have hne_e : (zhTetFinset t_e ∩ C'₂).Nonempty := by
        by_contra hNotNe
        rw [← Finset.not_disjoint_iff_nonempty_inter, Classical.not_not] at hNotNe
        have hw'_sdiff : w'_c ∈ zhSimplexCarrier K'.n (zhTetFinset t_c \ C'₂) := by
          refine ⟨hw'_c.1, hw'_c.2.1, fun i hi => ?_⟩
          by_cases hi_C2 : i ∈ C'₂
          · exact hw'_te.2.2 i (fun hi_te => Finset.disjoint_left.mp hNotNe hi_te hi_C2)
          · exact hw'_c.2.2 i (fun hi_tc => hi (Finset.mem_sdiff.mpr ⟨hi_tc, hi_C2⟩))
        have hSt_c := hStar_C2 t_c ht_c hne_c
        rcases hSt_c.2.2.2.2.2.1 with h_lt | h_gt
        · have hle_3δ : (∑ i : Fin K'.n, w'_c i * h' i) ≤ c₁ - 3 * δ := by
            refine hLinLo_bound hw'_sdiff fun b hb => ?_
            have h3 := hSt_c.2.2.2.1 b hb
            have hlt := h_lt b hb
            rw [abs_of_neg (by linarith)] at h3
            linarith
          have hge : c₁ - δ ≤ ∑ i : Fin K'.n, w'_c i * h' i := by linarith [(abs_le.mp hle_δ).1]
          linarith
        · have hge_3δ : c₁ + 3 * δ ≤ ∑ i : Fin K'.n, w'_c i * h' i := by
            refine hLinHi_bound hw'_sdiff fun b hb => ?_
            have h3 := hSt_c.2.2.2.1 b hb
            have hgt := h_gt b hb
            rw [abs_of_pos (by linarith)] at h3
            linarith
          have hle : (∑ i : Fin K'.n, w'_c i * h' i) ≤ c₁ + δ := by linarith [(abs_le.mp hle_δ).2]
          linarith
      have hge_δ : δ ≤ |(∑ i : Fin K'.n, w'_c i * h' i) - c₁| := by
        rw [← hw'_eq]
        exact (((hCrossTetSpec t_e ht_e hne_e).2.2 τ_e hτ_e_sub (emb_M w_M) hw_bis_τe).2 hτ_e_disj).1
      exact (hLid_union_iff (ι₂_ext w_M)).mpr
        ⟨t_c, ht_c, hne_c, w'_c, hw'_c, le_antisymm hle_δ hge_δ, hι_eq⟩
    · exact Set.subset_inter hLid_sub_M2 hLid_sub_Ncol

  
  have hBdry_vanish_sph : ∀ {w' : Fin K'.n → ℝ}, w' ∈ K'.bdryCarrier →
      ∀ v ∈ V_sph_all, w' v = 0 := by
    rintro w' ⟨f_b, hf_b, hw'_fb⟩ v hv_all
    rcases Finset.mem_biUnion.mp hv_all with ⟨j, _, hv_j⟩
    rcases Finset.mem_image.mp hv_j with ⟨i, _, rfl⟩
    exact hw'_fb.2.2 (ι_sph' j i) ((hSph_K' j).2.2.2.1 i f_b hf_b)

  have hTKmp_sub_bdry : T_K'_m ∪ T_K'_p ⊆ K'.bdryCarrier := by
    rw [hBdry_K']
    exact Set.subset_union_left

  have hBdry_sub_carr_K' : K'.bdryCarrier ⊆ K'.carrier := by
    rintro w' ⟨f_b, hf_b, hw'_fb⟩
    rcases (hBdryFace_iff_unique K' hFC1_K'.2.1 f_b).mp hf_b with ⟨_, t, ht, hfb_sub, _⟩
    exact ⟨t, ht, hSimplex_mono K'.n hfb_sub hw'_fb⟩

  have hMod1_bdry : ∀ {w' : Fin K'.n → ℝ} {r_val : ℝ},
      w' ∈ T_K'_m ∪ T_K'_p →
      r_val ∈ Set.Icc (c₁ - δ) (c₁ + δ) →
      ψ' w' = QuotientAddGroup.mk r_val →
      ∃ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty ∧
        w' ∈ zhSimplexCarrier K'.n (zhTetFinset t) ∧
        (∑ i : Fin K'.n, w' i * h' i) = r_val := by
    intro w' r_val hw'_mp hr_val hψ_eq
    have hw'_bdry : w' ∈ K'.bdryCarrier := hTKmp_sub_bdry hw'_mp
    rcases hw'_bdry with ⟨f_b, hf_b, hw'_fb⟩
    rcases (hBdryFace_iff_unique K' hFC1_K'.2.1 f_b).mp hf_b with ⟨_, t, ht, hfb_sub, _⟩
    have hw'_t : w' ∈ zhSimplexCarrier K'.n (zhTetFinset t) := hSimplex_mono K'.n hfb_sub hw'_fb
    have hne_t : (zhTetFinset t ∩ C'₂).Nonempty := by
      by_contra hNotNe
      rw [← Finset.not_disjoint_iff_nonempty_inter, Classical.not_not] at hNotNe
      have hzero_all : ∀ v ∈ C'₂ ∪ V_sph_all, w' v = 0 := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv_C2 | hv_sph
        · exact hw'_t.2.2 v (fun hv_t => Finset.disjoint_left.mp hNotNe hv_t hv_C2)
        · exact hBdry_vanish_sph ⟨f_b, hf_b, hw'_fb⟩ v hv_sph
      exact hClear_off w' ⟨t, ht, hw'_t⟩ hzero_all r_val hr_val hψ_eq
    have hSt := hStar_C2 t ht hne_t
    have hL_bound : |(∑ i : Fin K'.n, w' i * h' i) - c₁| ≤ 1 / 8 :=
      hLinDiff_bound hw'_t (by norm_num) fun v hv => le_of_lt (hSt.2.2.1 v hv).1
    have hr_bound : |r_val - c₁| ≤ δ := abs_le.mpr ⟨by linarith [hr_val.1], by linarith [hr_val.2]⟩
    have hdiff_lt1 : |(∑ i : Fin K'.n, w' i * h' i) - r_val| < 1 := by
      have htri : |(∑ i : Fin K'.n, w' i * h' i) - r_val| ≤
          |(∑ i : Fin K'.n, w' i * h' i) - c₁| + |r_val - c₁| := by
        rw [show (∑ i : Fin K'.n, w' i * h' i) - r_val =
          ((∑ i : Fin K'.n, w' i * h' i) - c₁) - (r_val - c₁) by ring]
        exact abs_sub _ _
      linarith
    have hmk_eq : (QuotientAddGroup.mk (∑ i : Fin K'.n, w' i * h' i) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk r_val := by
      rw [← hSt.2.2.2.2.1 w' hw'_t, hψ_eq]
    exact ⟨t, ht, hne_t, hw'_t, hMod1_eq hdiff_lt1 hmk_eq⟩

  have hCollar_inter_side : ∀ {S_side : Set (Fin K'.n → ℝ)}, S_side ⊆ T_K'_m ∪ T_K'_p →
      N_col ∩ (ι_K' '' S_side) =
        ι_K' '' {w ∈ S_side | ψ' w ∈ QuotientAddGroup.mk '' Set.Icc (c₁ - δ) (c₁ + δ)} := by
    intro S_side hSub
    ext z
    constructor
    · rintro ⟨⟨t, ht, hne, w_col, hw_col, hle_δ, hι_col⟩, ⟨w', hw'_side, rfl⟩⟩
      have hw'_carr : w' ∈ K'.carrier := hBdry_sub_carr_K' (hTKmp_sub_bdry (hSub hw'_side))
      have hw_eq : w' = w_col := hInj_ιK' hw'_carr ⟨t, ht, hw_col⟩ hι_col.symm
      subst hw_eq
      refine ⟨w', ⟨hw'_side, ∑ i : Fin K'.n, w' i * h' i, ?_,
        ((hStar_C2 t ht hne).2.2.2.2.1 w' hw_col).symm⟩, rfl⟩
      rcases abs_le.mp hle_δ with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨w', ⟨hw'_side, r_val, hr_val, hr_mk⟩, rfl⟩
      obtain ⟨t, ht, hne, hw'_t, hL_eq⟩ := hMod1_bdry (hSub hw'_side) hr_val hr_mk.symm
      have hle_δ : |(∑ i : Fin K'.n, w' i * h' i) - c₁| ≤ δ := by
        rw [hL_eq]
        exact abs_le.mpr ⟨by linarith [hr_val.1], by linarith [hr_val.2]⟩
      exact ⟨⟨t, ht, hne, w', hw'_t, hle_δ, rfl⟩, ⟨w', hw'_side, rfl⟩⟩

  have hInter_Ncol_TKm : N_col ∩ (ι_K' '' T_K'_m) =
      ι_K' '' {w ∈ T_K'_m | ψ' w ∈ QuotientAddGroup.mk '' Set.Icc (c₁ - δ) (c₁ + δ)} :=
    hCollar_inter_side Set.subset_union_left

  have hInter_Ncol_TKp : N_col ∩ (ι_K' '' T_K'_p) =
      ι_K' '' {w ∈ T_K'_p | ψ' w ∈ QuotientAddGroup.mk '' Set.Icc (c₁ - δ) (c₁ + δ)} :=
    hCollar_inter_side Set.subset_union_right

  have hInter_X1_K' : X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι_K' '' (T_K'_m ∪ T_K'_p) := by
    rw [hInter_X1_M1, Set.image_union, ← hImg_TKm, ← hImg_TKp, ← Set.image_union]

  have hInter_X1_M2 : X₁ ∩ (ι₂_ext '' M₂.carrier) =
      ι_K' '' {w ∈ T_K'_m ∪ T_K'_p | ψ' w ∉ QuotientAddGroup.mk '' Set.Ioo (c₁ - δ) (c₁ + δ)} := by
    ext z
    constructor
    · rintro ⟨hz_X1, ⟨w_M, hw_M, rfl⟩⟩
      have hz_M1 : ι₂_ext w_M ∈ X₁ ∩ (ι₁_ext '' M₁_ext.carrier) :=
        ⟨hz_X1, hM2_sub_M1 ⟨w_M, hw_M, rfl⟩⟩
      rw [hInter_X1_K'] at hz_M1
      rcases hz_M1 with ⟨w', hw'_mp, hι_eq⟩
      have hw'_eq : w' = ι_K₂' w_M :=
        hInj_ιK' (hBdry_sub_carr_K' (hTKmp_sub_bdry hw'_mp)) (hMapsTo_ιK2' hw_M) hι_eq
      refine ⟨w', ⟨hw'_mp, ?_⟩, hι_eq⟩
      rintro ⟨r_val, hr_oo, hr_mk⟩
      have hr_cc : r_val ∈ Set.Icc (c₁ - δ) (c₁ + δ) := ⟨le_of_lt hr_oo.1, le_of_lt hr_oo.2⟩
      obtain ⟨_, _, _, _, hL_eq⟩ := hMod1_bdry hw'_mp hr_cc hr_mk.symm
      have hlt_δ : |(∑ i : Fin K'.n, w' i * h' i) - c₁| < δ := by
        rw [hL_eq]
        exact abs_lt.mpr ⟨by linarith [hr_oo.1], by linarith [hr_oo.2]⟩
      obtain ⟨τ_e, hτ_e_ext, hw_bis_τe⟩ := (hEmb_carrier_iff (emb_M w_M)).mp ⟨w_M, hw_M, rfl⟩
      rcases List.mem_filter.mp hτ_e_ext with ⟨hτ_e_mem, hτ_e_disj_dec⟩
      have hτ_e_disj : Disjoint (zhTetFinset τ_e) C'₂_bis := of_decide_eq_true hτ_e_disj_dec
      rw [hTets_Kbis] at hτ_e_mem
      rcases List.mem_flatMap.mp hτ_e_mem with ⟨t_e, ht_e, hτ_e_sub⟩
      by_cases hDisj_te : Disjoint (zhTetFinset t_e) C'₂
      · have hw'_te : w' ∈ zhSimplexCarrier K'.n (zhTetFinset t_e) := by
          rw [hw'_eq, ← hSubCarrier t_e ht_e]
          exact Set.mem_biUnion (List.mem_toFinset.mpr hτ_e_sub) ⟨emb_M w_M, hw_bis_τe, rfl⟩
        have hzero_all : ∀ v ∈ C'₂ ∪ V_sph_all, w' v = 0 := by
          intro v hv
          rcases Finset.mem_union.mp hv with hv_C2 | hv_sph
          · exact hw'_te.2.2 v (fun hv_te => Finset.disjoint_left.mp hDisj_te hv_te hv_C2)
          · exact hBdry_vanish_sph (hTKmp_sub_bdry hw'_mp) v hv_sph
        exact hClear_off w' ⟨t_e, ht_e, hw'_te⟩ hzero_all r_val hr_cc hr_mk.symm
      · rw [Finset.not_disjoint_iff_nonempty_inter] at hDisj_te
        have hge_δ : δ ≤ |(∑ i : Fin K'.n, w' i * h' i) - c₁| := by
          rw [hw'_eq]
          exact (((hCrossTetSpec t_e ht_e hDisj_te).2.2 τ_e hτ_e_sub (emb_M w_M) hw_bis_τe).2 hτ_e_disj).1
        linarith
    · rintro ⟨w', ⟨hw'_mp, hNotIoo⟩, rfl⟩
      have hz_inter : ι_K' w' ∈ X₁ ∩ (ι₁_ext '' M₁_ext.carrier) := by
        rw [hInter_X1_K']
        exact ⟨w', hw'_mp, rfl⟩
      refine ⟨hz_inter.1, ?_⟩
      have hz_union := hz_inter.2
      rw [hCarrier_union] at hz_union
      rcases hz_union with hz_M2 | ⟨t_c, ht_c, hne_c, w_c, hw_c, hle_δ, hι_c⟩
      · exact hz_M2
      · have hw_eq : w' = w_c :=
          hInj_ιK' (hBdry_sub_carr_K' (hTKmp_sub_bdry hw'_mp)) ⟨t_c, ht_c, hw_c⟩ hι_c.symm
        subst hw_eq
        have hψ_w' : ψ' w' = QuotientAddGroup.mk (∑ i : Fin K'.n, w' i * h' i) :=
          (hStar_C2 t_c ht_c hne_c).2.2.2.2.1 w' hw_c
        have hNotInIoo : (∑ i : Fin K'.n, w' i * h' i) ∉ Set.Ioo (c₁ - δ) (c₁ + δ) :=
          fun hIn => hNotIoo ⟨_, hIn, hψ_w'.symm⟩
        have habs_eq : |(∑ i : Fin K'.n, w' i * h' i) - c₁| = δ := by
          rcases lt_or_eq_of_le hle_δ with hlt | heq
          · exfalso
            rcases abs_lt.mp hlt with ⟨h1, h2⟩
            exact hNotInIoo ⟨by linarith, by linarith⟩
          · exact heq
        exact hLid_sub_M2 ((hLid_union_iff (ι_K' w')).mpr ⟨t_c, ht_c, hne_c, w', hw_c, habs_eq, rfl⟩)

  
  have hCrossLam_bounds : ∀ j : Fin m_len,
      0 < cut2epmLamFn K' C'₂ h' c₁ δ j ∧ 0 < 1 - cut2epmLamFn K' C'₂ h' c₁ δ j := by
    intro j
    have hj_mem : e_fn j ∈ cut2epmCrossEdges K' C'₂ := List.getElem_mem j.isLt
    have hex_tet : ∃ t ∈ K'.tets, (e_fn j).1 ∈ zhTetFinset t ∧ (e_fn j).2 ∈ zhTetFinset t := by
      unfold cut2epmCrossEdges at hj_mem
      rcases List.mem_append.mp hj_mem with h_bdry | h_int
      · unfold cut2epmBdryCrossEdges at h_bdry
        rcases List.mem_flatMap.mp h_bdry with ⟨b, _, hu_map⟩
        rcases List.mem_map.mp hu_map with ⟨u, hu_filt, heq⟩
        have hdec := of_decide_eq_true (List.mem_filter.mp hu_filt).2
        have heq1 : (e_fn j).1 = u := (congrArg Prod.fst heq).symm
        have heq2 : (e_fn j).2 = b := (congrArg Prod.snd heq).symm
        rw [heq1, heq2]
        exact hdec.2
      · unfold cut2epmIntCrossEdges at h_int
        rcases List.mem_flatMap.mp h_int with ⟨b, _, hu_map⟩
        rcases List.mem_map.mp hu_map with ⟨u, hu_filt, heq⟩
        have hdec := of_decide_eq_true (List.mem_filter.mp hu_filt).2
        have heq1 : (e_fn j).1 = u := (congrArg Prod.fst heq).symm
        have heq2 : (e_fn j).2 = b := (congrArg Prod.snd heq).symm
        rw [heq1, heq2]
        exact hdec.2
    obtain ⟨t, ht, hu_t, hb_t⟩ := hex_tet
    have hu_C2 : (e_fn j).1 ∈ C'₂ := (hMidSpec j).1
    have hb_not_C2 : (e_fn j).2 ∉ C'₂ := (hMidSpec j).2.1
    have h3δ : 3 * δ ≤ |h' (e_fn j).2 - c₁| :=
      (hStar_C2 t ht ⟨(e_fn j).1, Finset.mem_inter.mpr ⟨hu_t, hu_C2⟩⟩).2.2.2.1
        (e_fn j).2 (Finset.mem_sdiff.mpr ⟨hb_t, hb_not_C2⟩)
    have hden_pos : 0 < |h' (e_fn j).2 - c₁| := by linarith
    refine ⟨div_pos hδ_pos hden_pos, ?_⟩
    have hlt1 : δ / |h' (e_fn j).2 - c₁| < 1 := (div_lt_one hden_pos).mpr (by linarith)
    change 0 < 1 - δ / |h' (e_fn j).2 - c₁|
    linarith

  have hImg_Tmer : ι₂_ext '' T_mer =
      A_lo ∪ A_hi ∪
      (ι_K' '' {w ∈ T_K'_m ∪ T_K'_p | ψ' w ∉ QuotientAddGroup.mk '' Set.Ioo (c₁ - δ) (c₁ + δ)}) := by
    apply Set.Subset.antisymm
    · rintro z ⟨w_M, ⟨F, hBF, hNotSmid, hw_M⟩, rfl⟩
      rcases ((hBdryIff F).mp hBF).2 with ⟨hLid, τ_ext, hτ_ext, hSub_τ⟩ | ⟨_, hKbis_bf⟩
      · left
        exact (hLidFace_M2_props hBF.1 hLid ⟨τ_ext, hτ_ext, hSub_τ⟩).2.2 w_M hw_M
      · right
        let F_bis := F.image unlift
        have hw_bis_F : emb_M w_M ∈ zhSimplexCarrier K_bis.n F_bis :=
          (hEmb_mem_simplex_iff F w_M).mpr hw_M
        have hw_M_carr : w_M ∈ M₂.carrier := hTmer_sub_carr ⟨F, hBF, hNotSmid, hw_M⟩
        have hw'_bdry : ι_K₂' w_M ∈ K'.bdryCarrier :=
          (hBdryIff_Kbis (emb_M w_M) (hMapsTo_embM hw_M_carr)).mpr ⟨F_bis, hKbis_bf, hw_bis_F⟩
        have hw'_not_Smid : ι_K₂' w_M ∉ S_mid_K' := by
          intro hw'_Smid
          rw [hShell_K'.2.2.2.2.2.1, Set.mem_iUnion] at hw'_Smid
          rcases hw'_Smid with ⟨i₀, hw'_Fi₀⟩
          obtain ⟨q₀, hq₀_Fbis, hq₀_pos⟩ := hSimplex_exists_pos hw_bis_F
          have hTerm_nonneg : ∀ (i : Fin K'.n) (j : Fin m_len),
              0 ≤ emb_M w_M (fc1tMidVert K'.n j) *
                (if i = (e_fn j).1 then 1 - cut2epmLamFn K' C'₂ h' c₁ δ j
                 else if i = (e_fn j).2 then cut2epmLamFn K' C'₂ h' c₁ δ j
                 else 0) := by
            intro i j
            refine mul_nonneg (hw_bis_F.1 _) ?_
            rcases hCrossLam_bounds j with ⟨hlam_pos, h1lam_pos⟩
            split_ifs
            · exact le_of_lt h1lam_pos
            · exact le_of_lt hlam_pos
            · exact le_rfl
          by_cases hq₀_lt : q₀.val < K'.n
          · let x₀ : Fin K'.n := ⟨q₀.val, hq₀_lt⟩
            have hq₀_eq : q₀ = fc1tCast0 x₀ := Fin.ext rfl
            have hw'_x₀_pos : 0 < (ι_K₂' w_M) x₀ := by
              change 0 < emb_M w_M (fc1tCast0 x₀) + ∑ j : Fin m_len, _
              rw [← hq₀_eq]
              exact add_pos_of_pos_of_nonneg hq₀_pos
                (Finset.sum_nonneg fun j _ => hTerm_nonneg x₀ j)
            have hx₀_Fi₀ : x₀ ∈ (Finset.univ.erase i₀).image v_r2' :=
              hSimplex_pos_mem hw'_Fi₀ x₀ (ne_of_gt hw'_x₀_pos)
            rcases Finset.mem_image.mp hx₀_Fi₀ with ⟨k₀, _, hx₀_eq⟩
            rcases Finset.mem_image.mp hq₀_Fbis with ⟨j_F, hj_F, hjeq⟩
            have hj_eq_vr2 : j_F = v_r2₂ k₀ := by
              apply hUnlift_inj
              rw [hjeq, hq₀_eq, ← hx₀_eq, hUnlift_vr2₂ k₀]
            rw [hj_eq_vr2] at hj_F
            have he_Tmer : (Pi.single (v_r2₂ k₀) (1 : ℝ) : Fin M₂.n → ℝ) ∈ T_mer :=
              ⟨F, hBF, hNotSmid, hSingle_mem M₂.n F (v_r2₂ k₀) hj_F⟩
            let k₁ : Fin 4 := if k₀ = 0 then 1 else 0
            have hk₁_ne : k₀ ≠ k₁ := by
              dsimp only [k₁]
              split_ifs with hk₀
              · rw [hk₀]; decide
              · exact hk₀
            have he_Smid2 : (Pi.single (v_r2₂ k₀) (1 : ℝ) : Fin M₂.n → ℝ) ∈ S_mid₂ :=
              Set.mem_iUnion.mpr ⟨k₁, hSingle_mem M₂.n _ _
                (Finset.mem_image_of_mem v_r2₂ (Finset.mem_erase.mpr ⟨hk₁_ne, Finset.mem_univ k₀⟩))⟩
            exact Set.disjoint_left.mp hDisj_Tmer_Smid2 he_Tmer he_Smid2
          · have hq₀_bound := q₀.isLt
            have hKbis_n : K_bis.n = K'.n + m_len := rfl
            let j₀ : Fin m_len := ⟨q₀.val - K'.n, by omega⟩
            have hq₀_eq : q₀ = fc1tMidVert K'.n j₀ := by
              ext; dsimp only [fc1tMidVert, j₀]; omega
            let u₀ : Fin K'.n := (e_fn j₀).1
            have hw'_u₀_pos : 0 < (ι_K₂' w_M) u₀ := by
              change 0 < emb_M w_M (fc1tCast0 u₀) + ∑ j : Fin m_len, _
              have hterm_j₀ : 0 < emb_M w_M (fc1tMidVert K'.n j₀) *
                  (if u₀ = (e_fn j₀).1 then 1 - cut2epmLamFn K' C'₂ h' c₁ δ j₀
                   else if u₀ = (e_fn j₀).2 then cut2epmLamFn K' C'₂ h' c₁ δ j₀
                   else 0) := by
                rw [if_pos rfl, ← hq₀_eq]
                exact mul_pos hq₀_pos (hCrossLam_bounds j₀).2
              have hsum_pos : 0 < ∑ j : Fin m_len,
                  emb_M w_M (fc1tMidVert K'.n j) *
                    (if u₀ = (e_fn j).1 then 1 - cut2epmLamFn K' C'₂ h' c₁ δ j
                     else if u₀ = (e_fn j).2 then cut2epmLamFn K' C'₂ h' c₁ δ j
                     else 0) :=
                lt_of_lt_of_le hterm_j₀
                  (Finset.single_le_sum (fun j _ => hTerm_nonneg u₀ j) (Finset.mem_univ j₀))
              exact add_pos_of_nonneg_of_pos (hw_bis_F.1 _) hsum_pos
            have hu₀_Fi₀ : u₀ ∈ (Finset.univ.erase i₀).image v_r2' :=
              hSimplex_pos_mem hw'_Fi₀ u₀ (ne_of_gt hw'_u₀_pos)
            rcases Finset.mem_image.mp hu₀_Fi₀ with ⟨k₀, _, hu₀_eq⟩
            exact hv_r2'_not_C2 k₀ (hu₀_eq ▸ (hMidSpec j₀).1)
        rw [hBdry_K'] at hw'_bdry
        rcases hw'_bdry with hw'_mp | hw'_smid
        · rw [← hInter_X1_M2]
          refine ⟨?_, ⟨w_M, hw_M_carr, rfl⟩⟩
          have hz_X1 : ι_K' (ι_K₂' w_M) ∈ X₁ ∩ (ι₁_ext '' M₁_ext.carrier) := by
            rw [hInter_X1_K']
            exact ⟨ι_K₂' w_M, hw'_mp, rfl⟩
          exact hz_X1.1
        · exact False.elim (hw'_not_Smid hw'_smid)
    · refine Set.union_subset hLid_sub_Tmer ?_
      rintro z ⟨w', ⟨hw'_mp, hNotIoo⟩, rfl⟩
      by_cases hInIcc : ψ' w' ∈ QuotientAddGroup.mk '' Set.Icc (c₁ - δ) (c₁ + δ)
      · rcases hInIcc with ⟨r_val, hr_cc, hr_mk⟩
        obtain ⟨t, ht, hne, hw'_t, hL_eq⟩ := hMod1_bdry hw'_mp hr_cc hr_mk.symm
        have hr_not_oo : r_val ∉ Set.Ioo (c₁ - δ) (c₁ + δ) :=
          fun h_oo => hNotIoo ⟨r_val, h_oo, hr_mk⟩
        have habs_eq : |(∑ i : Fin K'.n, w' i * h' i) - c₁| = δ := by
          rw [hL_eq]
          rcases lt_or_eq_of_le hr_cc.1 with h1_lt | h1_eq
          · rcases lt_or_eq_of_le hr_cc.2 with h2_lt | h2_eq
            · exact False.elim (hr_not_oo ⟨h1_lt, h2_lt⟩)
            · rw [h2_eq, show c₁ + δ - c₁ = δ by ring, abs_of_pos hδ_pos]
          · rw [← h1_eq, show c₁ - δ - c₁ = -δ by ring, abs_neg, abs_of_pos hδ_pos]
        exact hLid_sub_Tmer ((hLid_union_iff (ι_K' w')).mpr ⟨t, ht, hne, w', hw'_t, habs_eq, rfl⟩)
      · have hw'_bdry : w' ∈ K'.bdryCarrier := hTKmp_sub_bdry hw'_mp
        have hw'_carr : w' ∈ K'.carrier := hBdry_sub_carr_K' hw'_bdry
        let w_bis := σ_tot w'
        have hπ_wbis : π_tot w_bis = w' := hRight_πσ w'
        have hw_bis_bdry : w_bis ∈ K_bis.bdryCarrier :=
          (hBdryIff_Kbis w_bis (hMapsTo_σtot hw'_carr)).mp (hπ_wbis ▸ hw'_bdry)
        rcases hw_bis_bdry with ⟨F_bis, hKbis_bf, hw_bis_Fbis⟩
        rcases (hBdryFace_iff_unique K_bis hFC1_Kbis.2.1 F_bis).mp hKbis_bf with
          ⟨hFbis_card, τ, hτ_mem, hFbis_sub, _⟩
        have hw_bis_τ : w_bis ∈ zhSimplexCarrier K_bis.n (zhTetFinset τ) :=
          hSimplex_mono K_bis.n hFbis_sub hw_bis_Fbis
        have hτ_disj : Disjoint (zhTetFinset τ) C'₂_bis := by
          by_contra hNotDisj
          rw [Finset.not_disjoint_iff_nonempty_inter] at hNotDisj
          have hτ_flat := hτ_mem
          rw [hTets_Kbis] at hτ_flat
          rcases List.mem_flatMap.mp hτ_flat with ⟨t, ht, hτ_sub⟩
          rcases hNotDisj with ⟨q, hq_inter⟩
          rcases Finset.mem_inter.mp hq_inter with ⟨hq_τ, hq_C2⟩
          rcases Finset.mem_image.mp hq_C2 with ⟨u, hu_C2, rfl⟩
          have hne_t : (zhTetFinset t ∩ C'₂).Nonempty :=
            ⟨u, Finset.mem_inter.mpr ⟨hParent_off ht hτ_sub hq_τ, hu_C2⟩⟩
          have hw'_t : w' ∈ zhSimplexCarrier K'.n (zhTetFinset t) := by
            rw [← hSubCarrier t ht]
            exact Set.mem_biUnion (List.mem_toFinset.mpr hτ_sub) ⟨w_bis, hw_bis_τ, hπ_wbis⟩
          have hle_δ : |(∑ i : Fin K'.n, w' i * h' i) - c₁| ≤ δ := by
            rw [← hπ_wbis]
            exact (((hCrossTetSpec t ht hne_t).2.2 τ hτ_sub w_bis hw_bis_τ).1
              ⟨fc1tCast0 u, hq_inter⟩).1
          apply hInIcc
          refine ⟨∑ i : Fin K'.n, w' i * h' i, ?_, ((hStar_C2 t ht hne_t).2.2.2.2.1 w' hw'_t).symm⟩
          rcases abs_le.mp hle_δ with ⟨h1, h2⟩
          exact ⟨by linarith, by linarith⟩
        have hτ_ext : τ ∈ T_ext_raw := List.mem_filter.mpr ⟨hτ_mem, decide_eq_true hτ_disj⟩
        have hNotLid : ¬ (F_bis ⊆ V_lid) :=
          fun hLid => (hLidFaceSpec F_bis hFbis_card hLid ⟨τ, hτ_mem, hFbis_sub⟩).1 hKbis_bf
        let F : Finset (Fin M₂.n) := F_bis.attach.image
          (fun q => rM ⟨q.1, τ, hτ_ext, hFbis_sub q.2⟩)
        have hF_img : F.image unlift = F_bis := by
          ext q
          simp only [F, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨j, ⟨q', hq', rfl⟩, rfl⟩
            rwa [hUnlift_rM]
          · intro hq
            exact ⟨rM ⟨q, τ, hτ_ext, hFbis_sub hq⟩, ⟨q, hq, rfl⟩, hUnlift_rM q _⟩
        have hF_card : F.card = 3 := by
          have h1 := Finset.card_image_of_injective F hUnlift_inj
          rw [hF_img, hFbis_card] at h1
          exact h1.symm
        have hBF_F : M₂.isBdryFace F :=
          (hBdryIff F).mpr ⟨hF_card, Or.inr ⟨hF_img ▸ hNotLid, hF_img ▸ hKbis_bf⟩⟩
        have hw_bis_emb : w_bis ∈ emb_M '' zhSimplexCarrier M₂.n F := by
          rw [hEmb_simplex F, hF_img]
          exact hw_bis_Fbis
        rcases hw_bis_emb with ⟨w_M, hw_M_F, hemb_eq⟩
        have hNotSmid_F : ¬ (zhSimplexCarrier M₂.n F ⊆ S_mid₂) := by
          intro hSub
          have hw'_Smid : w' ∈ S_mid_K' := by
            have h_eq : ι_K₂' w_M = w' := by
              change π_tot (emb_M w_M) = w'
              rw [hemb_eq, hπ_wbis]
            exact h_eq ▸ hIotaK2_Smid2 ⟨w_M, hSub hw_M_F, rfl⟩
          rcases hw'_mp with hw'_m | hw'_p
          · exact Set.disjoint_left.mp hDisj_TKm_Smid hw'_m hw'_Smid
          · exact Set.disjoint_left.mp hDisj_TKp_Smid hw'_p hw'_Smid
        refine ⟨w_M, ⟨F, hBF_F, hNotSmid_F, hw_M_F⟩, ?_⟩
        change ι_K' (π_tot (emb_M w_M)) = ι_K' w'
        rw [hemb_eq, hπ_wbis]

  
  have hInj_sph₂ : ∀ j : Fin m_sph, Function.Injective (ι_sph₂ j) := by
    intro j i₁ i₂ hEq
    have h1 := congrArg unlift hEq
    rw [hUnlift_sph₂, hUnlift_sph₂] at h1
    exact (hSph_K' j).2.1 (hCast0_inj h1)

  have hSph_twoSided_M2 : ∀ (j : Fin m_sph), ∀ f ∈ (S_sph j).tris,
      let g := (pbtcTriFinset f).image (ι_sph₂ j)
      (∃ t_neg ∈ M₂.tets, g ⊆ zhTetFinset t_neg ∧ ∀ w ∈ zhTetFinset t_neg \ g, h_ext w < c₁) ∧
      (∃ t_pos ∈ M₂.tets, g ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ g, c₁ < h_ext w) := by
    intro j f hf
    dsimp only
    let g' := (pbtcTriFinset f).image (ι_sph' j)
    let g := (pbtcTriFinset f).image (ι_sph₂ j)
    rcases (hSph_K' j).2.2.2.2.2.2.2.2.1 f hf with ⟨⟨t'_neg, ht'_neg, hg'_neg, hlt_neg⟩,
      ⟨t'_pos, ht'_pos, hg'_pos, hgt_pos⟩⟩
    have hf1_mem : ι_sph' j f.1 ∈ g' :=
      Finset.mem_image_of_mem _ (by simp [pbtcTriFinset])
    constructor
    · have hDisj_neg : Disjoint (zhTetFinset t'_neg) C'₂ :=
        hι_sph'_star j f.1 t'_neg ht'_neg (hg'_neg hf1_mem)
      obtain ⟨t_neg, ht_neg, hmap_neg⟩ := hDisj_tet_to_M2 ht'_neg hDisj_neg
      have hg_sub : g ⊆ zhTetFinset t_neg := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        have hci : unlift (ι_sph₂ j i) ∈ (zhTetFinset t_neg).image unlift := by
          rw [← hMapTet4_finset, hmap_neg, hMapTet4_finset, hUnlift_sph₂ j i]
          exact Finset.mem_image_of_mem _ (hg'_neg (Finset.mem_image_of_mem _ hi))
        rcases Finset.mem_image.mp hci with ⟨v', hv', hvv'⟩
        exact hUnlift_inj hvv' ▸ hv'
      refine ⟨t_neg, ht_neg, hg_sub, fun w hw => ?_⟩
      rcases Finset.mem_sdiff.mp hw with ⟨hw_t, hw_not_g⟩
      have hcw : unlift w ∈ (zhTetFinset t'_neg).image (@fc1tCast0 K'.n m_len) := by
        rw [← hMapTet4_finset, ← hmap_neg, hMapTet4_finset]
        exact Finset.mem_image_of_mem unlift hw_t
      rcases Finset.mem_image.mp hcw with ⟨w', hw'_t, hw_eq⟩
      have hw'_not_g' : w' ∉ g' := by
        intro hw'_g'
        rcases Finset.mem_image.mp hw'_g' with ⟨i, hi, rfl⟩
        have hweq : w = ι_sph₂ j i :=
          hUnlift_inj (hw_eq.symm.trans (hUnlift_sph₂ j i).symm)
        exact hw_not_g (hweq ▸ Finset.mem_image_of_mem _ hi)
      rw [(hOff_eval hw_eq.symm).2.2]
      exact hlt_neg w' (Finset.mem_sdiff.mpr ⟨hw'_t, hw'_not_g'⟩)
    · have hDisj_pos : Disjoint (zhTetFinset t'_pos) C'₂ :=
        hι_sph'_star j f.1 t'_pos ht'_pos (hg'_pos hf1_mem)
      obtain ⟨t_pos, ht_pos, hmap_pos⟩ := hDisj_tet_to_M2 ht'_pos hDisj_pos
      have hg_sub : g ⊆ zhTetFinset t_pos := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        have hci : unlift (ι_sph₂ j i) ∈ (zhTetFinset t_pos).image unlift := by
          rw [← hMapTet4_finset, hmap_pos, hMapTet4_finset, hUnlift_sph₂ j i]
          exact Finset.mem_image_of_mem _ (hg'_pos (Finset.mem_image_of_mem _ hi))
        rcases Finset.mem_image.mp hci with ⟨v', hv', hvv'⟩
        exact hUnlift_inj hvv' ▸ hv'
      refine ⟨t_pos, ht_pos, hg_sub, fun w hw => ?_⟩
      rcases Finset.mem_sdiff.mp hw with ⟨hw_t, hw_not_g⟩
      have hcw : unlift w ∈ (zhTetFinset t'_pos).image (@fc1tCast0 K'.n m_len) := by
        rw [← hMapTet4_finset, ← hmap_pos, hMapTet4_finset]
        exact Finset.mem_image_of_mem unlift hw_t
      rcases Finset.mem_image.mp hcw with ⟨w', hw'_t, hw_eq⟩
      have hw'_not_g' : w' ∉ g' := by
        intro hw'_g'
        rcases Finset.mem_image.mp hw'_g' with ⟨i, hi, rfl⟩
        have hweq : w = ι_sph₂ j i :=
          hUnlift_inj (hw_eq.symm.trans (hUnlift_sph₂ j i).symm)
        exact hw_not_g (hweq ▸ Finset.mem_image_of_mem _ hi)
      rw [(hOff_eval hw_eq.symm).2.2]
      exact hgt_pos w' (Finset.mem_sdiff.mpr ⟨hw'_t, hw'_not_g'⟩)

  have hSph_post : IsCut2EPPostExcisionSpheres W₁₁ M₂ t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext
      m_sph S_sph ι_sph₂ := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have hSj := hSph_K' j
      let V'_j := Finset.univ.image (ι_sph' j)
      let V_j := Finset.univ.image (ι_sph₂ j)
      refine ⟨hSj.1, hInj_sph₂ j, ?_, ?_, ?_, ?_, ?_, hSph_twoSided_M2 j, ?_⟩
      · 
        intro i f_b hf_b hmem_fb
        obtain ⟨f'_b, hf'_b, hi_f'b, _⟩ :=
          hUntouched_bdry_bwd (hι_sph'_not_C2 j i) (hι_sph'_star j i)
            hf_b hmem_fb (hUnlift_sph₂ j i)
        exact hSj.2.2.2.1 i f'_b hf'_b hi_f'b
      · 
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        rw [(hOff_eval (hUnlift_sph₂ j i)).2.2]
        exact hSj.2.2.2.2.1 (ι_sph' j i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · 
        intro t_M ht_M hSub_Vj
        have ht1_Vj : t_M.1 ∈ V_j := hSub_Vj (by simp [zhTetFinset])
        rcases Finset.mem_image.mp ht1_Vj with ⟨i₀, _, ht1_eq⟩
        have huj₀ : unlift t_M.1 = fc1tCast0 (ι_sph' j i₀) :=
          (congrArg unlift ht1_eq).symm.trans (hUnlift_sph₂ j i₀)
        obtain ⟨t, ht, _, _, hmap⟩ :=
          hUntouched_M2_tet_back (hι_sph'_star j i₀) ht_M
            (by simp [zhTetFinset] : t_M.1 ∈ zhTetFinset t_M) huj₀
        apply hSj.2.2.2.2.2.1 t ht
        intro x hx
        have hcx : (fc1tCast0 x : Fin K_bis.n) ∈ (zhTetFinset t_M).image unlift := by
          rw [← hMapTet4_finset, hmap, hMapTet4_finset]
          exact Finset.mem_image_of_mem _ hx
        rcases Finset.mem_image.mp hcx with ⟨v, hv_tM, hv_eq⟩
        rcases Finset.mem_image.mp (hSub_Vj hv_tM) with ⟨i, _, rfl⟩
        rw [hUnlift_sph₂ j i] at hv_eq
        rw [← hCast0_inj hv_eq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · 
        intro e he_card he_sub ⟨t_M, ht_M, he_tM⟩
        have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
        rcases he_ne with ⟨v₀, hv₀_e⟩
        rcases Finset.mem_image.mp (he_sub hv₀_e) with ⟨i₀, _, rfl⟩
        obtain ⟨t, ht, _, _, hmap⟩ :=
          hUntouched_M2_tet_back (hι_sph'_star j i₀) ht_M (he_tM hv₀_e)
            (hUnlift_sph₂ j i₀)
        let I_e : Finset (Fin (S_sph j).n) := Finset.univ.filter (fun i => ι_sph₂ j i ∈ e)
        have he_img : I_e.image (ι_sph₂ j) = e := by
          ext v
          simp only [I_e, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hv
            rcases Finset.mem_image.mp (he_sub hv) with ⟨i, _, rfl⟩
            exact ⟨i, hv, rfl⟩
        have hIe_card : I_e.card = 2 := by
          have hc := Finset.card_image_of_injective I_e (hInj_sph₂ j)
          rw [he_img, he_card] at hc
          exact hc.symm
        let e' := I_e.image (ι_sph' j)
        have he'_card : e'.card = 2 := by
          rw [Finset.card_image_of_injective I_e hSj.2.1, hIe_card]
        have he'_Vj : e' ⊆ V'_j := Finset.image_subset_image (Finset.subset_univ I_e)
        have he'_t : e' ⊆ zhTetFinset t := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi_Ie, rfl⟩
          have hi_e : ι_sph₂ j i ∈ e := (Finset.mem_filter.mp hi_Ie).2
          have hci : (fc1tCast0 (ι_sph' j i) : Fin K_bis.n) ∈ (zhTetFinset t).image fc1tCast0 := by
            rw [← hMapTet4_finset, ← hmap, hMapTet4_finset, ← hUnlift_sph₂ j i]
            exact Finset.mem_image_of_mem unlift (he_tM hi_e)
          rcases Finset.mem_image.mp hci with ⟨x', hx', hxx'⟩
          exact hCast0_inj hxx' ▸ hx'
        obtain ⟨f, hf, he'_sub_f⟩ := hSj.2.2.2.2.2.2.1 e' he'_card he'_Vj ⟨t, ht, he'_t⟩
        refine ⟨f, hf, ?_⟩
        rw [← he_img]
        refine Finset.image_subset_image fun i hi => ?_
        have hi_f' : ι_sph' j i ∈ (pbtcTriFinset f).image (ι_sph' j) :=
          he'_sub_f (Finset.mem_image_of_mem _ hi)
        rcases Finset.mem_image.mp hi_f' with ⟨i', hi', hii'⟩
        exact hSj.2.1 hii' ▸ hi'
      · 
        intro g hg_card hg_sub ⟨t_M, ht_M, hg_tM⟩
        have hg_ne : g.Nonempty := Finset.card_pos.mp (by omega)
        rcases hg_ne with ⟨v₀, hv₀_g⟩
        rcases Finset.mem_image.mp (hg_sub hv₀_g) with ⟨i₀, _, rfl⟩
        obtain ⟨t, ht, _, _, hmap⟩ :=
          hUntouched_M2_tet_back (hι_sph'_star j i₀) ht_M (hg_tM hv₀_g)
            (hUnlift_sph₂ j i₀)
        let I_g : Finset (Fin (S_sph j).n) := Finset.univ.filter (fun i => ι_sph₂ j i ∈ g)
        have hg_img : I_g.image (ι_sph₂ j) = g := by
          ext v
          simp only [I_g, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hv
            rcases Finset.mem_image.mp (hg_sub hv) with ⟨i, _, rfl⟩
            exact ⟨i, hv, rfl⟩
        have hIg_card : I_g.card = 3 := by
          have hc := Finset.card_image_of_injective I_g (hInj_sph₂ j)
          rw [hg_img, hg_card] at hc
          exact hc.symm
        let g' := I_g.image (ι_sph' j)
        have hg'_card : g'.card = 3 := by
          rw [Finset.card_image_of_injective I_g hSj.2.1, hIg_card]
        have hg'_Vj : g' ⊆ V'_j := Finset.image_subset_image (Finset.subset_univ I_g)
        have hg'_t : g' ⊆ zhTetFinset t := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi_Ig, rfl⟩
          have hi_g : ι_sph₂ j i ∈ g := (Finset.mem_filter.mp hi_Ig).2
          have hci : (fc1tCast0 (ι_sph' j i) : Fin K_bis.n) ∈ (zhTetFinset t).image fc1tCast0 := by
            rw [← hMapTet4_finset, ← hmap, hMapTet4_finset, ← hUnlift_sph₂ j i]
            exact Finset.mem_image_of_mem unlift (hg_tM hi_g)
          rcases Finset.mem_image.mp hci with ⟨x', hx', hxx'⟩
          exact hCast0_inj hxx' ▸ hx'
        obtain ⟨f, hf, hg'_eq_f⟩ := hSj.2.2.2.2.2.2.2.1 g' hg'_card hg'_Vj ⟨t, ht, hg'_t⟩
        have hIg_eq : I_g = pbtcTriFinset f := hFinset_image_inj hSj.2.1 hg'_eq_f
        exact ⟨f, hf, by rw [← hg_img, hIg_eq]⟩
      · 
        intro t_M ht_M ⟨v₀, hv₀_inter⟩
        rcases Finset.mem_inter.mp hv₀_inter with ⟨hv₀_tM, hv₀_Vj⟩
        rcases Finset.mem_image.mp hv₀_Vj with ⟨i₀, _, rfl⟩
        obtain ⟨t, ht, hi₀_t, _, hmap⟩ :=
          hUntouched_M2_tet_back (hι_sph'_star j i₀) ht_M hv₀_tM
            (hUnlift_sph₂ j i₀)
        have hne_t : (zhTetFinset t ∩ V'_j).Nonempty :=
          ⟨ι_sph' j i₀, Finset.mem_inter.mpr ⟨hi₀_t, Finset.mem_image_of_mem _ (Finset.mem_univ i₀)⟩⟩
        have hSt_j := hSj.2.2.2.2.2.2.2.2.2 t ht hne_t
        have hSdiff_corresp : ∀ w ∈ zhTetFinset t_M \ V_j,
            ∃ w' ∈ zhTetFinset t \ V'_j, h_ext w = h' w' := by
          intro w hw
          rcases Finset.mem_sdiff.mp hw with ⟨hw_tM, hw_not_Vj⟩
          have hcw : unlift w ∈ (zhTetFinset t).image (@fc1tCast0 K'.n m_len) := by
            rw [← hMapTet4_finset, ← hmap, hMapTet4_finset]
            exact Finset.mem_image_of_mem unlift hw_tM
          rcases Finset.mem_image.mp hcw with ⟨w', hw'_t, hw_eq⟩
          have hw'_not_V'j : w' ∉ V'_j := by
            intro hw'_V'j
            rcases Finset.mem_image.mp hw'_V'j with ⟨i, _, rfl⟩
            have hweq : w = ι_sph₂ j i :=
              hUnlift_inj (hw_eq.symm.trans (hUnlift_sph₂ j i).symm)
            exact hw_not_Vj (hweq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
          exact ⟨w', Finset.mem_sdiff.mpr ⟨hw'_t, hw'_not_V'j⟩, (hOff_eval hw_eq.symm).2.2⟩
        have hIz_in_t : ∀ z ∈ zhSimplexCarrier M₂.n (zhTetFinset t_M),
            ι_K₂' z ∈ zhSimplexCarrier K'.n (zhTetFinset t) := by
          intro z hz
          let φ_t : Fin M₂.n → Fin K'.n := fun v =>
            if hv : (unlift v).val < K'.n then ⟨(unlift v).val, hv⟩ else ι_sph' j i₀
          have hφ_on_tM : ∀ v ∈ zhTetFinset t_M,
              unlift v = fc1tCast0 (φ_t v) ∧ φ_t v ∈ zhTetFinset t := by
            intro v hv
            have hcv : unlift v ∈ (zhTetFinset t).image (@fc1tCast0 K'.n m_len) := by
              rw [← hMapTet4_finset, ← hmap, hMapTet4_finset]
              exact Finset.mem_image_of_mem unlift hv
            rcases Finset.mem_image.mp hcv with ⟨x, hx_t, hv_eq⟩
            have hlt : (unlift v).val < K'.n := by rw [← hv_eq]; exact x.isLt
            have hφ_eq : φ_t v = x := by
              dsimp only [φ_t]
              rw [dif_pos hlt]
              exact Fin.ext (congrArg (fun q : Fin K_bis.n => q.val) hv_eq.symm)
            rw [hφ_eq]
            exact ⟨hv_eq.symm, hx_t⟩
          have hz_img := hLinear_mapsTo_simplex ι_K₂' (zhTetFinset t_M) φ_t
            (fun v hv => (hOff_eval (hφ_on_tM v hv).1).1) z hz
          refine hSimplex_mono K'.n ?_ hz_img
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
          exact (hφ_on_tM v hv).2
        refine ⟨?_, ?_, ?_, ?_⟩
        · refine hSt_j.1.mono_left ?_
          rintro y ⟨z, hz, rfl⟩
          exact ⟨ι_K₂' z, hIz_in_t z hz, rfl⟩
        · intro w hw
          obtain ⟨w', hw', hheq⟩ := hSdiff_corresp w hw
          rw [hheq]
          exact hSt_j.2.1 w' hw'
        · rcases hSt_j.2.2.1 with h_lt | h_gt
          · left
            intro w hw
            obtain ⟨w', hw', hheq⟩ := hSdiff_corresp w hw
            rw [hheq]
            exact h_lt w' hw'
          · right
            intro w hw
            obtain ⟨w', hw', hheq⟩ := hSdiff_corresp w hw
            rw [hheq]
            exact h_gt w' hw'
        · intro z hz
          change ψ' (ι_K₂' z) = QuotientAddGroup.mk (∑ k : Fin M₂.n, z k * h_ext k)
          rw [hHExt_sum z]
          exact hSt_j.2.2.2 (ι_K₂' z) (hIz_in_t z hz)
    · 
      intro j₁ j₂ hne_j
      have hDisj_K' := hSphDisj_K' j₁ j₂ hne_j
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        rcases Finset.mem_image.mp hv₁ with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hv₂ with ⟨i₂, _, heq⟩
        have h1 := congrArg unlift heq
        rw [hUnlift_sph₂, hUnlift_sph₂] at h1
        exact Finset.disjoint_left.mp hDisj_K'.1
          (Finset.mem_image_of_mem _ (Finset.mem_univ i₁))
          (hCast0_inj h1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i₂))
      · intro t_M ht_M ⟨⟨v₁, hv₁_inter⟩, ⟨v₂, hv₂_inter⟩⟩
        rcases Finset.mem_inter.mp hv₁_inter with ⟨hv₁_tM, hv₁_Vj1⟩
        rcases Finset.mem_inter.mp hv₂_inter with ⟨hv₂_tM, hv₂_Vj2⟩
        rcases Finset.mem_image.mp hv₁_Vj1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hv₂_Vj2 with ⟨i₂, _, rfl⟩
        obtain ⟨t, ht, hi₁_t, _, hmap⟩ :=
          hUntouched_M2_tet_back (hι_sph'_star j₁ i₁) ht_M hv₁_tM
            (hUnlift_sph₂ j₁ i₁)
        have hi₂_t : ι_sph' j₂ i₂ ∈ zhTetFinset t := by
          have hci₂ : (fc1tCast0 (ι_sph' j₂ i₂) : Fin K_bis.n) ∈ (zhTetFinset t).image fc1tCast0 := by
            rw [← hMapTet4_finset, ← hmap, hMapTet4_finset, ← hUnlift_sph₂ j₂ i₂]
            exact Finset.mem_image_of_mem unlift hv₂_tM
          rcases Finset.mem_image.mp hci₂ with ⟨x, hx, hxx⟩
          exact hCast0_inj hxx ▸ hx
        exact hDisj_K'.2 t ht
          ⟨⟨ι_sph' j₁ i₁, Finset.mem_inter.mpr ⟨hi₁_t, Finset.mem_image_of_mem _ (Finset.mem_univ i₁)⟩⟩,
           ⟨ι_sph' j₂ i₂, Finset.mem_inter.mpr ⟨hi₂_t, Finset.mem_image_of_mem _ (Finset.mem_univ i₂)⟩⟩⟩
    · 
      intro w hw_M hψ_c1
      obtain ⟨τ, hτ_ext, hw_bis_τ⟩ := (hEmb_carrier_iff (emb_M w)).mp ⟨w, hw_M, rfl⟩
      rcases List.mem_filter.mp hτ_ext with ⟨hτ_mem, hτ_disj_dec⟩
      have hτ_disj : Disjoint (zhTetFinset τ) C'₂_bis := of_decide_eq_true hτ_disj_dec
      rw [hTets_Kbis] at hτ_mem
      rcases List.mem_flatMap.mp hτ_mem with ⟨t, ht, hτ_sub⟩
      let z' := ι_K₂' w
      have hz'_t : z' ∈ zhSimplexCarrier K'.n (zhTetFinset t) := by
        rw [← hSubCarrier t ht]
        exact Set.mem_biUnion (List.mem_toFinset.mpr hτ_sub) ⟨emb_M w, hw_bis_τ, rfl⟩
      have hDisj_t : Disjoint (zhTetFinset t) C'₂ := by
        by_contra hNotDisj
        rw [Finset.not_disjoint_iff_nonempty_inter] at hNotDisj
        have hge_δ : δ ≤ |(∑ i : Fin K'.n, z' i * h' i) - c₁| :=
          (((hCrossTetSpec t ht hNotDisj).2.2 τ hτ_sub (emb_M w) hw_bis_τ).2 hτ_disj).1
        have hSt := hStar_C2 t ht hNotDisj
        have hle_18 : |(∑ i : Fin K'.n, z' i * h' i) - c₁| ≤ 1 / 8 :=
          hLinDiff_bound hz'_t (by norm_num) fun v hv => le_of_lt (hSt.2.2.1 v hv).1
        have hmk_eq : (QuotientAddGroup.mk (∑ i : Fin K'.n, z' i * h' i) : AddCircle (1 : ℝ)) =
            QuotientAddGroup.mk c₁ := by
          rw [← hSt.2.2.2.2.1 z' hz'_t]
          exact hψ_c1
        have heq_c1 : (∑ i : Fin K'.n, z' i * h' i) = c₁ :=
          hMod1_eq (by linarith) hmk_eq
        rw [heq_c1, sub_self, abs_zero] at hge_δ
        linarith
      have hz'_fib := (hFiber_c1_K' z' ⟨t, ht, hz'_t⟩).mp hψ_c1
      rcases hz'_fib with hz'_ann | ⟨j, u, hu_carr, hu_eq⟩
      · exfalso
        rcases hz'_ann with ⟨f_ann, hf_ann, hz'_fann⟩
        rcases List.mem_map.mp hf_ann with ⟨τ₂, _, rfl⟩
        have hf_sub_C2 : ({vMap τ₂.1, vMap τ₂.2.1, vMap τ₂.2.2} : Finset (Fin K'.n)) ⊆ C'₂ := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;>
            exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
        obtain ⟨x₀, hx₀_f, hz'_pos⟩ := hSimplex_exists_pos hz'_fann
        have hx₀_t : x₀ ∈ zhTetFinset t := hSimplex_pos_mem hz'_t x₀ (ne_of_gt hz'_pos)
        exact Finset.disjoint_left.mp hDisj_t hx₀_t (hf_sub_C2 hx₀_f)
      · rcases hu_carr with ⟨f, hf, hu_f⟩
        let w_cand := pbtcPushLinear (ι_sph₂ j) u
        have hPush_single : ∀ {m n : ℕ} (ι_fn : Fin m → Fin n) (i : Fin m),
            pbtcPushLinear ι_fn (Pi.single i (1 : ℝ)) = Pi.single (ι_fn i) (1 : ℝ) := by
          intro m n ι_fn i
          change ∑ k : Fin m, (Pi.single i (1 : ℝ) : Fin m → ℝ) k • Pi.single (ι_fn k) (1 : ℝ) = _
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; rw [Pi.single_eq_of_ne hki, zero_smul]
          · intro h_abs; exact absurd (Finset.mem_univ i) h_abs
        have hwcand_g : w_cand ∈ zhSimplexCarrier M₂.n ((pbtcTriFinset f).image (ι_sph₂ j)) :=
          hLinear_mapsTo_simplex (pbtcPushLinear (ι_sph₂ j)) (pbtcTriFinset f) (ι_sph₂ j)
            (fun i _ => hPush_single (ι_sph₂ j) i) u hu_f
        obtain ⟨t_neg, ht_neg, hg_sub, _⟩ := (hSph_twoSided_M2 j f hf).1
        have hwcand_carr : w_cand ∈ M₂.carrier :=
          ⟨t_neg, ht_neg, hSimplex_mono M₂.n hg_sub hwcand_g⟩
        have hIz_cand : ι_K₂' w_cand = z' := by
          rw [← hu_eq]
          change ι_K₂' (∑ i : Fin (S_sph j).n, u i • Pi.single (ι_sph₂ j i) (1 : ℝ)) =
            ∑ i : Fin (S_sph j).n, u i • Pi.single (ι_sph' j i) (1 : ℝ)
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, (hOff_eval (hUnlift_sph₂ j i)).1]
        have hw_eq : w = w_cand := hInj_ιK2' hw_M hwcand_carr hIz_cand.symm
        exact ⟨j, u, ⟨f, hf, hu_f⟩, hw_eq.symm⟩

  
  refine ⟨v_r2₂, v_r3₂, ι_sph₂, ?_⟩
  dsimp only
  refine ⟨?_, hSph_post⟩
  refine ⟨hr2_lo, hr2_r3, hr3_hi, hc1_lo, hc1_hi,
    hδ_pos, hδ_hi, hs2_pm, hStrip,
    hFC1_K', hPreconn_K', hInj_ιK', hImg_K',
    hClosed_TKm, hClosed_TKp, hDisj_TKm_TKp,
    (by rw [hBdry_K']; exact Set.subset_union_left.trans Set.subset_union_left),
    (by rw [hBdry_K']; exact Set.subset_union_right.trans Set.subset_union_left),
    ⟨S_mid_K', hClosed_SmidK', hDisj_TKm_Smid, hDisj_TKp_Smid, hBdry_K',
      fun t ht hne => (hDisjShell_C2 t ht hne).1⟩,
    hCyc_m, hCyc_p, hImg_TKm, hImg_TKp,
    hCont_ψ', hCont_y2', hy2'_φ1, hEx_G',
    hg1_TKm, hg1_TKp, hAff_K', hInj_vMap, hvMap_bdry,
    hNotSub_C2, hEdge_C2, hFace_C2, hTwoSided_C2, hh'_C2,
    (fun t ht hne =>
      let hSt := hStar_C2 t ht hne
      ⟨hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1, hSt.2.2.2.2.2.2.2⟩),
    hSlope_C2,
    hFC1_M2, hInj_ι2, hDisj_X1_r3, hDisj_Ncol_r3, hDisj_M2_r2,
    hM2_sub_M1, hNcol_sub_M1, hCarrier_union,
    hClosed_Tmer, hClosed_Smid2, hDisj_Tmer_Smid2, hBdry_M2, hShell_M2,
    hImg_Tmer, hInter_M2_Ncol, hInter_X1_M2, hInter_Ncol_TKm, hInter_Ncol_TKp,
    hCont_ψext, hEx_Gext, hψext_Smid2⟩


theorem cut2ep_weighted_method2a_annulus_excision : ((∀ (K : ZHCombMan3),
        IsFC1CombMan3 K →
        ∀ t ∈ K.tets, ∀ s : Finset (Fin K.n), s ⊆ zhTetFinset t → s.Nonempty →
          (∀ v ∈ s, ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
          s.card ≤ 3 ∧ ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ s ⊆ f_b) ∧
      (∀ (K : ZHCombMan3) (a b : Fin K.n) (lam : ℝ),
        IsFC1CombMan3 K →
        a ≠ b →
        (∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
        lam ∈ Set.Ioo (0 : ℝ) 1 →
        let K' := fc1iMidBisect K a b
        let π : (Fin (K.n + 1) → ℝ) → (Fin K.n → ℝ) := fun w i =>
          w i.castSucc + w (Fin.last K.n) * (if i = a then 1 - lam else if i = b then lam else 0)
        IsFC1CombMan3 K' ∧
        (∃ σ_inv : (Fin K.n → ℝ) → (Fin (K.n + 1) → ℝ),
          Continuous σ_inv ∧
          Set.MapsTo π K'.carrier K.carrier ∧
          Set.MapsTo σ_inv K.carrier K'.carrier ∧
          (∀ w ∈ K'.carrier, σ_inv (π w) = w) ∧
          (∀ z : Fin K.n → ℝ, π (σ_inv z) = z)) ∧
        (∀ w ∈ K'.carrier, π w ∈ K.bdryCarrier ↔ w ∈ K'.bdryCarrier) ∧
        (∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
           (t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)),
          t' ∈ fc1tBisectTets [t] a b →
          π '' zhSimplexCarrier (K.n + 1) (zhTetFinset t') ⊆
            zhSimplexCarrier K.n (zhTetFinset t)))) →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ δ s₂ : ℝ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
      (m_sph : ℕ) (S_sph : Fin m_sph → PBTCCombSurf2)
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K'_m T_K'_p S_mid_K' : Set (Fin K'.n → ℝ))
      (h' : Fin K'.n → ℝ)
      (ψ' y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ))
      (vMap : Fin N₂ → Fin K'.n)
      (v_r2' v_r3' : Fin 4 → Fin K'.n)
      (ι_sph' : (j : Fin m_sph) → Fin (S_sph j).n → Fin K'.n),
      IsCompact X₁ →
      Disjoint (ι₁_ext '' M₁_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      IsCut2EPeriodicStripGeom tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ →
      IsCut2EPPushforwardState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁
        r₂ r₃ c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ m_sph S_sph
        K' ι_K' T_K'_m T_K'_p S_mid_K' h' ψ' y₂' vMap v_r2' v_r3' ι_sph' →
      ∃ (M₂_ext : ZHCombMan3)
        (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
        (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
        (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
        (h_ext : Fin M₂_ext.n → ℝ)
        (ι_sph₂ : (j : Fin m_sph) → Fin (S_sph j).n → Fin M₂_ext.n),
        IsCut2ETwoSidedAnnulusExcision W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁
          r₂ r₃ c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂
          K' ι_K' T_K'_m T_K'_p h' ψ' y₂' vMap
          M₂_ext ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ ψ_ext ∧
        IsCut2EPPostExcisionSpheres W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext
          m_sph S_sph ι_sph₂ :=
by
  intro hBis W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁ δ s₂
    N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ m_sph S_sph
    K' ι_K' T_K'_m T_K'_p S_mid_K' h' ψ' y₂' vMap v_r2' v_r3' ι_sph'
    hComp_X1 hDisj_M1_r2 hInter_X1_M1 hStrip hPush
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  have ⟨_, _, _, _, _, hδ_pos, _, _, _, hFC1_K', _, _, _, _, _, _, _, _, _, _, _,
      hDisjShell_C2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hNotSub_C2, _, _, _, hh'_C2, hStar_C2, _⟩ := hPush
  have hv0_not_C2 : v_r2' 0 ∉ C'₂ := by
    intro hv0_mem
    obtain ⟨t_sh, ht_sh, hv0_t⟩ := hFC1_K'.2.2.2.1 (v_r2' 0)
    have hne : (zhTetFinset t_sh ∩ C'₂).Nonempty := ⟨v_r2' 0, Finset.mem_inter.mpr ⟨hv0_t, hv0_mem⟩⟩
    exact ((hDisjShell_C2 t_sh ht_sh hne).2 0).1 hv0_t
  have hBdryFace_C2 :
      ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
        ∀ b ∈ (zhTetFinset t \ C'₂) ∩ cut2epmBdryVerts K',
          ∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ (zhTetFinset t ∩ C'₂) ∪ {b} ⊆ f_b := by
    intro t ht hne b hb
    rcases Finset.mem_inter.mp hb with ⟨hb_sdiff, hb_bdry⟩
    have hb_ex : ∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ b ∈ f_b := by
      simpa only [cut2epmBdryVerts, Finset.mem_filter, Finset.mem_univ, true_and] using hb_bdry
    obtain ⟨f_b, hf_b, _, hf_sub⟩ := (hStar_C2 t ht hne).2.2.2.2.2.2.2 b hb_sdiff hb_ex
    exact ⟨f_b, hf_b, hf_sub⟩
  have hStarHyp_s2 :
      ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
        (∀ b ∈ zhTetFinset t \ C'₂, 3 * δ ≤ |h' b - c₁|) ∧
        ((∀ b ∈ zhTetFinset t \ C'₂, h' b < c₁) ∨ (∀ b ∈ zhTetFinset t \ C'₂, c₁ < h' b)) ∧
        (∃ b_int ∈ (zhTetFinset t \ C'₂) \ cut2epmBdryVerts K', True) ∧
        (∀ b ∈ (zhTetFinset t \ C'₂) ∩ cut2epmBdryVerts K',
          ∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ (zhTetFinset t ∩ C'₂) ∪ {b} ⊆ f_b) := by
    intro t ht hne
    have hSt := hStar_C2 t ht hne
    refine ⟨hSt.2.2.2.1, hSt.2.2.2.2.2.1, ?_, hBdryFace_C2 t ht hne⟩
    obtain ⟨b_int, hb_sdiff, hb_not_bdry⟩ := hSt.2.2.2.2.2.2.1
    refine ⟨b_int, Finset.mem_sdiff.mpr ⟨hb_sdiff, ?_⟩, trivial⟩
    simp only [cut2epmBdryVerts, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    exact hb_not_bdry
  have hBisSpec : IsCut2EPMBisectSpec K' C'₂ h' c₁ δ :=
    cut2epm_iter_bisect_invariants_and_tet_taxonomy hBis K' C'₂ h' c₁ δ
      hFC1_K' hδ_pos hNotSub_C2 hh'_C2 hStarHyp_s2
  have hDiskSplit :=
    cut2epm_oriented_surf2_cap_and_disk_split cut2ad_coherent_closed_surf_even_and_le_two
  obtain ⟨hFC1_M2, hBdryIff⟩ :=
    cut2epm_excised_man3_links_and_chordlessness hBis.1 hDiskSplit K' C'₂ h' c₁ δ
      hFC1_K' ⟨v_r2' 0, hv0_not_C2⟩ hNotSub_C2 hBdryFace_C2 hBisSpec
  obtain ⟨v_r2₂, v_r3₂, ι_sph₂, hExc, hSph⟩ :=
    cut2epm_collar_bdry_identities_and_post_spheres
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁ δ s₂
      N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ m_sph S_sph
      K' ι_K' T_K'_m T_K'_p S_mid_K' h' ψ' y₂' vMap v_r2' v_r3' ι_sph'
      hComp_X1 hDisj_M1_r2 hInter_X1_M1 hStrip hPush
      hBisSpec hFC1_M2 hBdryIff
  exact ⟨cut2epmCutMan3 K' C'₂, cut2epmIota2Ext K' ι_K' C'₂ h' c₁ δ,
    cut2epmTMer (cut2epmCutMan3 K' C'₂) (cut2epmSMid2 (cut2epmCutMan3 K' C'₂) v_r2₂),
    cut2epmSMid2 (cut2epmCutMan3 K' C'₂) v_r2₂,
    v_r2₂, v_r3₂,
    cut2epmPsiExt K' C'₂ h' c₁ δ ψ',
    cut2epmHExt K' C'₂ h' c₁ δ,
    ι_sph₂, hExc, hSph⟩


theorem cut2ep_surf2_cyclic_vertex_fan : ∀ (S : PBTCCombSurf2),
      IsPBTCClosedOrientSurf2 S →
      ∃ usOf : Fin S.n → List (Fin S.n),
        ∀ u : Fin S.n,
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
                us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) :=
by
  intro S hClosed
  rcases hClosed with ⟨_hNe, hNodupMap, hCard3, hVertCov, hEdge2, hNoSameDir, hLkPre⟩
  have hNodupTris : S.tris.Nodup := List.Nodup.of_map pbtcTriFinset hNodupMap
  have hTriInj : ∀ f₁ ∈ S.tris, ∀ f₂ ∈ S.tris,
      pbtcTriFinset f₁ = pbtcTriFinset f₂ → f₁ = f₂ :=
    (List.nodup_map_iff_inj_on hNodupTris).mp hNodupMap
  let triThird : (Fin S.n × Fin S.n × Fin S.n) → Fin S.n → Fin S.n → Fin S.n :=
    fun f x y =>
      if x = f.1 ∧ y = f.2.1 then f.2.2
      else if x = f.2.1 ∧ y = f.2.2 then f.1
      else f.2.1
  have hDirCases : ∀ (f : Fin S.n × Fin S.n × Fin S.n) (x y : Fin S.n),
      pbtcTriHasDirEdge f x y = true ↔
        (x = f.1 ∧ y = f.2.1) ∨ (x = f.2.1 ∧ y = f.2.2) ∨ (x = f.2.2 ∧ y = f.1) := by
    intro f x y
    simp only [pbtcTriHasDirEdge, decide_eq_true_eq]
  have hDistinct3 : ∀ {f : Fin S.n × Fin S.n × Fin S.n}, f ∈ S.tris →
      f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1 := by
    rintro ⟨a, b, c⟩ hf
    dsimp only
    have hc3 : ({a, b, c} : Finset (Fin S.n)).card = 3 := hCard3 (a, b, c) hf
    refine ⟨?_, ?_, ?_⟩
    · intro hab
      rw [hab] at hc3
      have hle : ({b, b, c} : Finset (Fin S.n)).card ≤ 2 := by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self b {c})]
        exact le_trans (Finset.card_insert_le b {c}) (by simp)
      omega
    · intro hbc
      rw [hbc] at hc3
      have hle : ({a, c, c} : Finset (Fin S.n)).card ≤ 2 := by
        have hcc : ({c, c} : Finset (Fin S.n)) = {c} :=
          Finset.insert_eq_of_mem (Finset.mem_singleton_self c)
        rw [hcc]
        exact le_trans (Finset.card_insert_le a {c}) (by simp)
      omega
    · intro hca
      rw [hca] at hc3
      have hle : ({a, b, a} : Finset (Fin S.n)).card ≤ 2 := by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))]
        exact le_trans (Finset.card_insert_le b {a}) (by simp)
      omega
  have hDirUniqueTarget : ∀ {f : Fin S.n × Fin S.n × Fin S.n} {x y₁ y₂ : Fin S.n},
      f ∈ S.tris →
      pbtcTriHasDirEdge f x y₁ = true →
      pbtcTriHasDirEdge f x y₂ = true →
      y₁ = y₂ := by
    rintro ⟨a, b, c⟩ x y₁ y₂ hf hd₁ hd₂
    obtain ⟨hab, hbc, hca⟩ := hDistinct3 hf
    dsimp only at hab hbc hca
    rw [hDirCases] at hd₁ hd₂
    dsimp only at hd₁ hd₂
    rcases hd₁ with ⟨hx, hy₁⟩ | ⟨hx, hy₁⟩ | ⟨hx, hy₁⟩ <;>
    subst x <;> subst y₁ <;>
    rcases hd₂ with ⟨h1, hy₂⟩ | ⟨h1, hy₂⟩ | ⟨h1, hy₂⟩ <;>
    subst y₂
    · rfl
    · exact absurd h1 hab
    · exact absurd h1.symm hca
    · exact absurd h1.symm hab
    · rfl
    · exact absurd h1 hbc
    · exact absurd h1 hca
    · exact absurd h1.symm hbc
    · rfl
  have hTriThirdSpec : ∀ {f : Fin S.n × Fin S.n × Fin S.n} {x y : Fin S.n},
      f ∈ S.tris →
      pbtcTriHasDirEdge f x y = true →
      let z := triThird f x y
      x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
      pbtcTriFinset f = {x, y, z} ∧
      pbtcTriHasDirEdge f y z = true ∧
      pbtcTriHasDirEdge f z x = true := by
    rintro ⟨a, b, c⟩ x y hf hd
    obtain ⟨hab, hbc, hca⟩ := hDistinct3 hf
    dsimp only at hab hbc hca
    rw [hDirCases] at hd
    dsimp only at hd
    rcases hd with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> subst x <;> subst y
    · have hz : triThird (a, b, c) a b = c := by simp [triThird]
      dsimp only
      rw [hz]
      refine ⟨hab, hca, hbc.symm, rfl, ?_, ?_⟩
      · rw [hDirCases]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rw [hDirCases]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · have hz : triThird (a, b, c) b c = a := by simp [triThird, hab.symm]
      dsimp only
      rw [hz]
      refine ⟨hbc, hab, hca.symm, ?_, ?_, ?_⟩
      · ext w; simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
      · rw [hDirCases]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · rw [hDirCases]; exact Or.inl ⟨rfl, rfl⟩
    · have hz : triThird (a, b, c) c a = b := by simp [triThird, hca, hbc.symm]
      dsimp only
      rw [hz]
      refine ⟨hca, hbc, hab.symm, ?_, ?_, ?_⟩
      · ext w; simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
      · rw [hDirCases]; exact Or.inl ⟨rfl, rfl⟩
      · rw [hDirCases]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hEdgeDichotomy : ∀ {f : Fin S.n × Fin S.n × Fin S.n} {x y : Fin S.n},
      f ∈ S.tris → x ≠ y → ({x, y} : Finset (Fin S.n)) ⊆ pbtcTriFinset f →
      pbtcTriHasDirEdge f x y = true ∨ pbtcTriHasDirEdge f y x = true := by
    rintro ⟨a, b, c⟩ x y _hf hxy hsub
    have hx : x ∈ ({a, b, c} : Finset (Fin S.n)) := hsub (Finset.mem_insert_self x {y})
    have hy : y ∈ ({a, b, c} : Finset (Fin S.n)) :=
      hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rw [hDirCases, hDirCases]
    dsimp only
    rcases hx with hx | hx | hx <;> subst x <;>
    rcases hy with hy | hy | hy <;> subst y
    · exact absurd rfl hxy
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact absurd rfl hxy
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact absurd rfl hxy
  have hDirOutExists : ∀ {f : Fin S.n × Fin S.n × Fin S.n} {x : Fin S.n},
      x ∈ pbtcTriFinset f → ∃ y : Fin S.n, pbtcTriHasDirEdge f x y = true := by
    rintro ⟨a, b, c⟩ x hx
    simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx <;> subst x
    · exact ⟨b, (hDirCases (a, b, c) a b).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨c, (hDirCases (a, b, c) b c).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨a, (hDirCases (a, b, c) c a).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

  apply @Classical.axiomOfChoice (Fin S.n) (fun _ => List (Fin S.n))
    (fun u us =>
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
            us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}))
  intro u
  let V_u : Finset (Fin S.n) :=
    Finset.univ.filter (fun v : Fin S.n =>
      v ≠ u ∧ ∃ f ∈ S.tris, ({u, v} : Finset (Fin S.n)) ⊆ pbtcTriFinset f)
  have hVu_iff : ∀ v : Fin S.n,
      v ∈ V_u ↔ v ≠ u ∧ ∃ f ∈ S.tris, ({u, v} : Finset (Fin S.n)) ⊆ pbtcTriFinset f := by
    intro v
    simp only [V_u, Finset.mem_filter, Finset.mem_univ, true_and]
  have hVu_ne : V_u.Nonempty := by
    obtain ⟨f₀, hf₀, hu_f₀⟩ := hVertCov u
    have hcard_er : ((pbtcTriFinset f₀).erase u).card = 2 := by
      rw [Finset.card_erase_of_mem hu_f₀, hCard3 f₀ hf₀]
    obtain ⟨v₀, hv₀_er⟩ := Finset.card_pos.mp (by omega : 0 < ((pbtcTriFinset f₀).erase u).card)
    obtain ⟨hv₀_ne, hv₀_mem⟩ := Finset.mem_erase.mp hv₀_er
    refine ⟨v₀, (hVu_iff v₀).mpr ⟨hv₀_ne, f₀, hf₀, ?_⟩⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hu_f₀
    · exact hv₀_mem
  have hOutExists : ∀ {v : Fin S.n}, v ∈ V_u → ∃ f ∈ S.tris, pbtcTriHasDirEdge f u v = true := by
    intro v hv
    obtain ⟨hv_ne, f₀, hf₀, hsub₀⟩ := (hVu_iff v).mp hv
    rcases hEdgeDichotomy hf₀ hv_ne.symm hsub₀ with hd₀ | hd₀
    · exact ⟨f₀, hf₀, hd₀⟩
    · let e : Finset (Fin S.n) := {u, v}
      let L_e := S.tris.filter (fun f => decide (e ⊆ pbtcTriFinset f))
      have hf₀_Le : f₀ ∈ L_e := List.mem_filter.mpr ⟨hf₀, decide_eq_true hsub₀⟩
      have he_mem : e ∈ S.edgeSet := by
        simp only [PBTCCombSurf2.edgeSet, Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ e, Finset.card_pair hv_ne.symm⟩,
          List.length_pos_iff_exists_mem.mpr ⟨f₀, hf₀_Le⟩⟩
      have hLen2 : L_e.length = 2 := hEdge2 e he_mem
      have hNodupLe : L_e.Nodup := hNodupTris.filter _
      have hex_other : ∃ f₁ ∈ L_e, f₁ ≠ f₀ := by
        rcases hLe_eq : L_e with _ | ⟨g₁, _ | ⟨g₂, _ | _⟩⟩
        · simp [hLe_eq] at hLen2
        · simp [hLe_eq] at hLen2
        · rw [hLe_eq] at hNodupLe
          have hg_ne : g₁ ≠ g₂ := fun h => (List.nodup_cons.mp hNodupLe).1 (by simp [h])
          by_cases hg1 : g₁ = f₀
          · exact ⟨g₂, by simp, fun hg2 => hg_ne (hg1.trans hg2.symm)⟩
          · exact ⟨g₁, by simp, hg1⟩
        · simp [hLe_eq] at hLen2
      obtain ⟨f₁, hf₁_Le, hf₁_ne⟩ := hex_other
      obtain ⟨hf₁, hsub₁_dec⟩ := List.mem_filter.mp hf₁_Le
      have hsub₁ : e ⊆ pbtcTriFinset f₁ := of_decide_eq_true hsub₁_dec
      rcases hEdgeDichotomy hf₁ hv_ne.symm hsub₁ with hd₁ | hd₁
      · exact ⟨f₁, hf₁, hd₁⟩
      · exfalso
        exact hNoSameDir f₁ hf₁ f₀ hf₀ hf₁_ne v u ⟨hd₁, hd₀⟩

  let fOutOpt : Fin S.n → Option (Fin S.n × Fin S.n × Fin S.n) :=
    fun v => S.tris.find? (fun f => pbtcTriHasDirEdge f u v)
  let nextFn : Fin S.n → Fin S.n :=
    fun v => match fOutOpt v with
      | some f => triThird f u v
      | none => v
  have hNextSpec : ∀ {v : Fin S.n}, v ∈ V_u →
      ∃ f ∈ S.tris,
        pbtcTriHasDirEdge f u v = true ∧
        nextFn v ≠ u ∧
        nextFn v ≠ v ∧
        pbtcTriFinset f = {u, v, nextFn v} ∧
        pbtcTriHasDirEdge f (nextFn v) u = true := by
    intro v hv
    have hisSome : (fOutOpt v).isSome = true := List.find?_isSome.mpr (hOutExists hv)
    obtain ⟨f, hf_opt⟩ := Option.isSome_iff_exists.mp hisSome
    have hf_mem : f ∈ S.tris := List.mem_of_find?_eq_some hf_opt
    have hf_dir : pbtcTriHasDirEdge f u v = true :=
      List.find?_some (p := fun g => pbtcTriHasDirEdge g u v) hf_opt
    have hnext_eq : nextFn v = triThird f u v := by
      dsimp only [nextFn]
      rw [hf_opt]
    obtain ⟨_huv, hzu, hzv, hfin, _hyz, hzu_dir⟩ := hTriThirdSpec hf_mem hf_dir
    rw [← hnext_eq] at hzu hzv hfin hzu_dir
    exact ⟨f, hf_mem, hf_dir, hzu, hzv, hfin, hzu_dir⟩
  have hNextMem : ∀ {v : Fin S.n}, v ∈ V_u → nextFn v ∈ V_u := by
    intro v hv
    obtain ⟨f, hf_mem, _hf_dir, hzu, _hzv, hfin, _hzu_dir⟩ := hNextSpec hv
    refine (hVu_iff (nextFn v)).mpr ⟨hzu, f, hf_mem, ?_⟩
    rw [hfin]
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    tauto
  have hNextInj : ∀ {v₁ v₂ : Fin S.n}, v₁ ∈ V_u → v₂ ∈ V_u →
      nextFn v₁ = nextFn v₂ → v₁ = v₂ := by
    intro v₁ v₂ hv₁ hv₂ hEq
    obtain ⟨f₁, hf₁, hd₁_uv, _, _, _, hd₁_wu⟩ := hNextSpec hv₁
    obtain ⟨f₂, hf₂, hd₂_uv, _, _, _, hd₂_wu⟩ := hNextSpec hv₂
    rw [← hEq] at hd₂_wu
    have hf_eq : f₁ = f₂ := by
      by_contra hne
      exact hNoSameDir f₁ hf₁ f₂ hf₂ hne (nextFn v₁) u ⟨hd₁_wu, hd₂_wu⟩
    rw [← hf_eq] at hd₂_uv
    exact hDirUniqueTarget hf₁ hd₁_uv hd₂_uv
  have hNoTwoCycle : ∀ {v : Fin S.n}, v ∈ V_u → nextFn (nextFn v) ≠ v := by
    intro v hv hEq2
    have hw : nextFn v ∈ V_u := hNextMem hv
    obtain ⟨f₁, hf₁, hd₁_uv, _, hw_ne_v, hfin₁, _⟩ := hNextSpec hv
    obtain ⟨f₂, hf₂, hd₂_uw, _, _, hfin₂, _⟩ := hNextSpec hw
    rw [hEq2] at hfin₂
    have hfin_eq : pbtcTriFinset f₁ = pbtcTriFinset f₂ := by
      rw [hfin₁, hfin₂]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hf_eq : f₁ = f₂ := hTriInj f₁ hf₁ f₂ hf₂ hfin_eq
    rw [← hf_eq] at hd₂_uw
    exact hw_ne_v (hDirUniqueTarget hf₁ hd₂_uw hd₁_uv)
  have hTriAtU : ∀ {f : Fin S.n × Fin S.n × Fin S.n}, f ∈ S.tris → u ∈ pbtcTriFinset f →
      ∃ v ∈ V_u,
        pbtcTriFinset f = {u, v, nextFn v} ∧
        pbtcTriFinset f \ {u} = {v, nextFn v} := by
    intro f hf hu_f
    obtain ⟨v, hd_uv⟩ := hDirOutExists hu_f
    obtain ⟨huv, _, _, hfin_f, _, _⟩ := hTriThirdSpec hf hd_uv
    have hv : v ∈ V_u := by
      refine (hVu_iff v).mpr ⟨huv.symm, f, hf, ?_⟩
      rw [hfin_f]
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      tauto
    obtain ⟨f', hf', hd'_uv, hzu, _, hfin_f', _⟩ := hNextSpec hv
    have hf_eq : f = f' := by
      by_contra hne
      exact hNoSameDir f hf f' hf' hne u v ⟨hd_uv, hd'_uv⟩
    have hfin_eq : pbtcTriFinset f = {u, v, nextFn v} := hf_eq ▸ hfin_f'
    refine ⟨v, hv, hfin_eq, ?_⟩
    rw [hfin_eq]
    have hv_ne_u : v ≠ u := huv.symm
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hnot⟩
      · exact absurd rfl hnot
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hv_ne_u⟩
      · exact ⟨Or.inr (Or.inr rfl), hzu⟩

  let v_init : Fin S.n := V_u.min' hVu_ne
  have hv_init : v_init ∈ V_u := Finset.min'_mem V_u hVu_ne
  let P : ℕ → Fin S.n := fun m => (nextFn^[m]) v_init
  have hP_mem : ∀ m : ℕ, P m ∈ V_u := by
    intro m
    induction m with
    | zero => exact hv_init
    | succ m ih =>
        change (nextFn^[m + 1]) v_init ∈ V_u
        rw [Function.iterate_succ_apply']
        exact hNextMem ih
  have hIter_inj : ∀ (a : ℕ) {x y : Fin S.n},
      x ∈ V_u → y ∈ V_u → (nextFn^[a]) x = (nextFn^[a]) y → x = y := by
    intro a
    induction a with
    | zero =>
        intro x y _ _ hEq
        exact hEq
    | succ a ih =>
        intro x y hx hy hEq
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at hEq
        exact hNextInj hx hy (ih (hNextMem hx) (hNextMem hy) hEq)
  have hCancel_P : ∀ {a b : ℕ}, a ≤ b → P a = P b → P (b - a) = P 0 := by
    intro a b hab hEq
    have hba : a + (b - a) = b := Nat.add_sub_of_le hab
    have hPb : P b = (nextFn^[a]) (P (b - a)) := by
      calc P b = P (a + (b - a)) := congrArg P hba.symm
        _ = (nextFn^[a]) (P (b - a)) := Function.iterate_add_apply nextFn a (b - a) v_init
    have hPa : P a = (nextFn^[a]) (P 0) := rfl
    rw [hPa, hPb] at hEq
    exact (hIter_inj a hv_init (hP_mem (b - a)) hEq).symm
  have hex_pos : ∃ m : ℕ, 0 < m ∧ P m = P 0 := by
    obtain ⟨a, b, hab, hEq⟩ := Finite.exists_ne_map_eq_of_infinite P
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨b - a, Nat.sub_pos_of_lt hlt, hCancel_P (le_of_lt hlt) hEq⟩
    · exact ⟨a - b, Nat.sub_pos_of_lt hgt, hCancel_P (le_of_lt hgt) hEq.symm⟩
  let p : ℕ := Nat.find hex_pos
  obtain ⟨hp_pos, hPp⟩ : 0 < p ∧ P p = P 0 := Nat.find_spec hex_pos
  have hp_min : ∀ {m : ℕ}, m < p → 0 < m → P m ≠ P 0 := by
    intro m hm hm_pos hPm
    exact Nat.find_min hex_pos hm ⟨hm_pos, hPm⟩
  have hp_ge3 : 3 ≤ p := by
    by_contra hlt3
    have hp12 : p = 1 ∨ p = 2 := by omega
    rcases hp12 with hp1 | hp2
    · have h1 : P 1 = P 0 := hp1 ▸ hPp
      change nextFn v_init = v_init at h1
      obtain ⟨_, _, _, _, hne_init, _, _⟩ := hNextSpec hv_init
      exact hne_init h1
    · have h2 : P 2 = P 0 := hp2 ▸ hPp
      change nextFn (nextFn v_init) = v_init at h2
      exact hNoTwoCycle hv_init h2
  have hP_add_p : ∀ r : ℕ, P (r + p) = P r := by
    intro r
    dsimp only [P]
    rw [Function.iterate_add_apply]
    change (nextFn^[r]) (P p) = (nextFn^[r]) v_init
    rw [hPp]
    rfl
  have hP_mul : ∀ r q : ℕ, P (r + p * q) = P r := by
    intro r q
    induction q with
    | zero => simp
    | succ q ih =>
        have hmul : r + p * (q + 1) = (r + p * q) + p := by ring
        rw [hmul, hP_add_p, ih]
  have hP_mod : ∀ n : ℕ, P (n % p) = P n := by
    intro n
    conv_rhs => rw [← Nat.mod_add_div n p]
    exact (hP_mul (n % p) (n / p)).symm
  have hP_inj_lt : ∀ {i j : ℕ}, i < p → j < p → P i = P j → i = j := by
    intro i j hi hj hEq
    rcases lt_trichotomy i j with hij | rfl | hji
    · exfalso
      exact hp_min (by omega : j - i < p) (Nat.sub_pos_of_lt hij) (hCancel_P (le_of_lt hij) hEq)
    · rfl
    · exfalso
      exact hp_min (by omega : i - j < p) (Nat.sub_pos_of_lt hji)
        (hCancel_P (le_of_lt hji) hEq.symm)

  let O_u : Finset (Fin S.n) := (Finset.range p).image P
  have hv_init_O : v_init ∈ O_u :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp_pos, rfl⟩
  have hO_iff : ∀ {v : Fin S.n}, v ∈ V_u → (v ∈ O_u ↔ nextFn v ∈ O_u) := by
    intro v hv
    constructor
    · intro hvO
      rcases Finset.mem_image.mp hvO with ⟨r, _hr, rfl⟩
      have hstep : nextFn (P r) = P ((r + 1) % p) := by
        rw [hP_mod]
        exact (Function.iterate_succ_apply' nextFn r v_init).symm
      rw [hstep]
      exact Finset.mem_image.mpr ⟨(r + 1) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp_pos), rfl⟩
    · intro hnextO
      rcases Finset.mem_image.mp hnextO with ⟨r, hr_mem, hr_eq⟩
      have hr : r < p := Finset.mem_range.mp hr_mem
      rcases r with _ | r'
      · have hp_pred : (p - 1) + 1 = p := Nat.sub_add_cancel hp_pos
        have hstep : nextFn (P (p - 1)) = P 0 := by
          calc nextFn (P (p - 1))
              = P ((p - 1) + 1) := (Function.iterate_succ_apply' nextFn (p - 1) v_init).symm
            _ = P p := by rw [hp_pred]
            _ = P 0 := hPp
        have hv_eq : v = P (p - 1) :=
          hNextInj hv (hP_mem (p - 1)) (hr_eq.symm.trans hstep.symm)
        rw [hv_eq]
        exact Finset.mem_image.mpr ⟨p - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · have hstep : nextFn (P r') = P (r' + 1) :=
          (Function.iterate_succ_apply' nextFn r' v_init).symm
        have hv_eq : v = P r' :=
          hNextInj hv (hP_mem r') (hr_eq.symm.trans hstep.symm)
        rw [hv_eq]
        exact Finset.mem_image.mpr ⟨r', Finset.mem_range.mpr (by omega), rfl⟩

  let L_u : Set (Fin S.n → ℝ) :=
    {w : Fin S.n → ℝ |
      ∃ f ∈ S.tris, u ∈ pbtcTriFinset f ∧ w ∈ zhSimplexCarrier S.n (pbtcTriFinset f \ {u})}
  let Φ_O : (Fin S.n → ℝ) → ℝ := fun w => ∑ i ∈ O_u, w i
  have hCont_Φ : Continuous Φ_O := continuous_finsetSum O_u (fun i _ => continuous_apply i)
  let U₁ : Set (Fin S.n → ℝ) := {w | (1 / 2 : ℝ) < Φ_O w}
  let U₂ : Set (Fin S.n → ℝ) := {w | Φ_O w < (1 / 2 : ℝ)}
  have hOpen₁ : IsOpen U₁ := isOpen_lt continuous_const hCont_Φ
  have hOpen₂ : IsOpen U₂ := isOpen_lt hCont_Φ continuous_const
  have hDisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    change (1 / 2 : ℝ) < Φ_O w at hw₁
    change Φ_O w < (1 / 2 : ℝ) at hw₂
    linarith
  have hLu_sub_union : L_u ⊆ U₁ ∪ U₂ := by
    rintro w ⟨f, hf, hu_f, _hw_nn, hw_sum, hw_supp⟩
    obtain ⟨v, hv, _, hsdiff⟩ := hTriAtU hf hu_f
    by_cases hvO : v ∈ O_u
    · left
      change (1 / 2 : ℝ) < ∑ i ∈ O_u, w i
      have hnextO : nextFn v ∈ O_u := (hO_iff hv).mp hvO
      have hsum1 : (∑ i ∈ O_u, w i) = ∑ i : Fin S.n, w i := by
        refine Finset.sum_subset (Finset.subset_univ O_u) (fun i _ hi_not => ?_)
        apply hw_supp i
        rw [hsdiff]
        intro hi_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
        rcases hi_mem with rfl | rfl
        · exact hi_not hvO
        · exact hi_not hnextO
      rw [hsum1, hw_sum]
      norm_num
    · right
      change (∑ i ∈ O_u, w i) < (1 / 2 : ℝ)
      have hnext_nO : nextFn v ∉ O_u := fun h => hvO ((hO_iff hv).mpr h)
      have hsum0 : (∑ i ∈ O_u, w i) = 0 := by
        refine Finset.sum_eq_zero (fun i hiO => ?_)
        apply hw_supp i
        rw [hsdiff]
        intro hi_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
        rcases hi_mem with rfl | rfl
        · exact hvO hiO
        · exact hnext_nO hiO
      rw [hsum0]
      norm_num
  have hSingle_Lu : ∀ {v : Fin S.n}, v ∈ V_u → Pi.single v (1 : ℝ) ∈ L_u := by
    intro v hv
    have hv_ne_u : v ≠ u := ((hVu_iff v).mp hv).1
    obtain ⟨f, hf, _, _, _, hfin, _⟩ := hNextSpec hv
    have hu_f : u ∈ pbtcTriFinset f := by
      rw [hfin]
      exact Finset.mem_insert_self u _
    have hv_sdiff : v ∈ pbtcTriFinset f \ {u} := by
      rw [hfin]
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self v _), Finset.notMem_singleton.mpr hv_ne_u⟩
    refine ⟨f, hf, hu_f, ?_, ?_, ?_⟩
    · intro i
      by_cases hiv : i = v
      · subst hiv; simp
      · simp [Pi.single_eq_of_ne hiv]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
      · intro h_abs; exact absurd (Finset.mem_univ v) h_abs
    · intro i hi_not
      have hiv : i ≠ v := fun h => hi_not (h ▸ hv_sdiff)
      simp [Pi.single_eq_of_ne hiv]
  have hLu_inter : (L_u ∩ U₁).Nonempty := by
    refine ⟨Pi.single v_init (1 : ℝ), hSingle_Lu hv_init, ?_⟩
    change (1 / 2 : ℝ) < ∑ i ∈ O_u, (Pi.single v_init (1 : ℝ) : Fin S.n → ℝ) i
    rw [Finset.sum_eq_single v_init]
    · simp; norm_num
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h_abs; exact absurd hv_init_O h_abs
  have hLu_sub_U1 : L_u ⊆ U₁ :=
    (hLkPre u).subset_left_of_subset_union hOpen₁ hOpen₂ hDisj hLu_sub_union hLu_inter
  have hVu_sub_Ou : ∀ {v : Fin S.n}, v ∈ V_u → v ∈ O_u := by
    intro v hv
    have hw_U1 : Pi.single v (1 : ℝ) ∈ U₁ := hLu_sub_U1 (hSingle_Lu hv)
    change (1 / 2 : ℝ) < ∑ i ∈ O_u, (Pi.single v (1 : ℝ) : Fin S.n → ℝ) i at hw_U1
    by_contra hnot
    have hsum0 : (∑ i ∈ O_u, (Pi.single v (1 : ℝ) : Fin S.n → ℝ) i) = 0 := by
      refine Finset.sum_eq_zero (fun i hiO => ?_)
      have hiv : i ≠ v := fun h => hnot (h ▸ hiO)
      simp [Pi.single_eq_of_ne hiv]
    rw [hsum0] at hw_U1
    linarith

  let us : List (Fin S.n) := (List.range p).map P
  have hLen : us.length = p := by
    simp [us]
  have hGet : ∀ (r : ℕ) (hr : r < us.length), us[r]'hr = P r := by
    intro r hr
    simp [us]
  refine ⟨us, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLen]
    exact hp_ge3
  · refine List.Nodup.map_on (fun i hi j hj hEq => ?_) List.nodup_range
    exact hP_inj_lt (List.mem_range.mp hi) (List.mem_range.mp hj) hEq
  · intro hu_us
    rcases List.mem_map.mp hu_us with ⟨r, _, hPr⟩
    exact ((hVu_iff (P r)).mp (hP_mem r)).1 hPr
  · intro k
    have hv₀_eq : us[k.val]'k.isLt = P k.val := hGet k.val k.isLt
    have hv₁_eq :
        us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          nextFn (P k.val) := by
      rw [hGet]
      calc P ((k.val + 1) % us.length)
          = P ((k.val + 1) % p) := congrArg (fun m => P ((k.val + 1) % m)) hLen
        _ = P (k.val + 1) := hP_mod (k.val + 1)
        _ = nextFn (P k.val) := Function.iterate_succ_apply' nextFn k.val v_init
    dsimp only
    rw [hv₀_eq, hv₁_eq]
    obtain ⟨f, hf_mem, hd_uv, _, _, hfin_f, _⟩ := hNextSpec (hP_mem k.val)
    refine ExistsUnique.intro f ⟨hf_mem, hfin_f, hd_uv⟩ ?_
    rintro f' ⟨hf'_mem, _, hd'_uv⟩
    by_contra hne
    exact hNoSameDir f' hf'_mem f hf_mem hne u (P k.val) ⟨hd'_uv, hd_uv⟩
  · intro f hf hu_f
    obtain ⟨v, hv, hfin_f, _⟩ := hTriAtU hf hu_f
    obtain ⟨r, hr_mem, hr_eq⟩ := Finset.mem_image.mp (hVu_sub_Ou hv)
    have hr : r < p := Finset.mem_range.mp hr_mem
    let k : Fin us.length := ⟨r, hLen.symm ▸ hr⟩
    refine ⟨k, ?_⟩
    have hk0 : us[k.val]'k.isLt = v := by
      rw [hGet]
      exact hr_eq
    have hk1 :
        us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = nextFn v := by
      rw [hGet]
      calc P ((r + 1) % us.length)
          = P ((r + 1) % p) := by rw [hLen]
        _ = P (r + 1) := hP_mod (r + 1)
        _ = nextFn (P r) := Function.iterate_succ_apply' nextFn r v_init
        _ = nextFn v := by rw [hr_eq]
    rw [hk0, hk1]
    exact hfin_f


theorem cut2ep_sphere_edge_link_chains : ∀ (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
      (S : PBTCCombSurf2) (ι_S : Fin S.n → Fin M.n),
      let V_S := Finset.univ.image ι_S
      IsFC1CombMan3 M →
      IsPBTCClosedOrientSurf2 S →
      Function.Injective ι_S →
      (∀ i : Fin S.n, ∀ f_b : Finset (Fin M.n), M.isBdryFace f_b → ι_S i ∉ f_b) →
      (∀ t ∈ M.tets, ¬ (zhTetFinset t ⊆ V_S)) →
      (∀ g : Finset (Fin M.n), g.card = 3 → g ⊆ V_S →
        (∃ t ∈ M.tets, g ⊆ zhTetFinset t) → ∃ f ∈ S.tris, g = (pbtcTriFinset f).image ι_S) →
      (∀ f ∈ S.tris,
        let g := (pbtcTriFinset f).image ι_S
        (∃ t_neg ∈ M.tets, g ⊆ zhTetFinset t_neg ∧ ∀ w ∈ zhTetFinset t_neg \ g, h_ext w < c₁) ∧
        (∃ t_pos ∈ M.tets, g ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ g, c₁ < h_ext w)) →
      (∀ t ∈ M.tets, (zhTetFinset t ∩ V_S).Nonempty →
        (∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁) ∨ (∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w)) →
      ∃ (tChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
        (wChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n)),
        ∀ u v : Fin S.n, (∃ f ∈ S.tris, pbtcTriHasDirEdge f u v = true) → ∀ b : Bool,
          IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S u v b (tChainOf u v b) (wChainOf u v b) ∧
          tChainOf v u b = (tChainOf u v b).reverse ∧
          wChainOf v u b = (wChainOf u v b).reverse :=
by
  intro M c₁ h_ext S ι_S V_S hFC1 hSurf hInj hInt hNo4 hTriFull hTwoSided hPureSide
  obtain ⟨_, hTetNodupMap, hTetCard4, _, _, _, hVertLk⟩ := hFC1
  obtain ⟨_, hTriNodupMap, hTriCard3, _, hSurfEdge2, hNoSameDir, _⟩ := hSurf

  have hInjOnMap : ∀ {α β : Type} (fn : α → β) (l : List α),
      (l.map fn).Nodup → ∀ x ∈ l, ∀ y ∈ l, fn x = fn y → x = y := by
    intro α β fn l hnd
    induction l with
    | nil =>
        intro x hx
        cases hx
    | cons a tl ih =>
        rw [List.map_cons, List.nodup_cons] at hnd
        intro x hx y hy hEq
        rcases List.mem_cons.mp hx with rfl | hx_tl <;>
          rcases List.mem_cons.mp hy with rfl | hy_tl
        · rfl
        · exfalso
          exact hnd.1 (hEq ▸ List.mem_map_of_mem hy_tl)
        · exfalso
          exact hnd.1 (hEq.symm ▸ List.mem_map_of_mem hx_tl)
        · exact ih hnd.2 x hx_tl y hy_tl hEq

  have hCardSdiff : ∀ {α : Type} [DecidableEq α] {s t : Finset α},
      s ⊆ t → (t \ s).card = t.card - s.card := by
    intro α _ s t hst
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hst]

  have hGetCongr : ∀ {α : Type} (l : List α) {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      i = j → l[i]'hi = l[j]'hj := by
    intro α l i j hi _ h
    subst h
    rfl

  have hMemVS : ∀ i : Fin S.n, ι_S i ∈ V_S :=
    fun i => Finset.mem_image_of_mem ι_S (Finset.mem_univ i)

  have hSurfEdge : ∀ u v : Fin S.n, (∃ f ∈ S.tris, pbtcTriHasDirEdge f u v = true) →
      u ≠ v ∧
      ∃ (f_prev f_next : Fin S.n × Fin S.n × Fin S.n) (q_prev q_next : Fin S.n),
        f_prev ∈ S.tris ∧ pbtcTriHasDirEdge f_prev v u = true ∧
        pbtcTriFinset f_prev = {u, v, q_prev} ∧ q_prev ≠ u ∧ q_prev ≠ v ∧
        f_next ∈ S.tris ∧ pbtcTriHasDirEdge f_next u v = true ∧
        pbtcTriFinset f_next = {u, v, q_next} ∧ q_next ≠ u ∧ q_next ≠ v ∧
        q_prev ≠ q_next ∧
        (∀ f ∈ S.tris, ({u, v} : Finset (Fin S.n)) ⊆ pbtcTriFinset f →
          f = f_prev ∨ f = f_next) := by
    rintro u v ⟨f_next, hf_next_mem, hf_next_dir⟩
    have hf_next_cases :
        (u = f_next.1 ∧ v = f_next.2.1) ∨
        (u = f_next.2.1 ∧ v = f_next.2.2) ∨
        (u = f_next.2.2 ∧ v = f_next.1) := by
      simpa only [pbtcTriHasDirEdge, decide_eq_true_eq] using hf_next_dir
    have hu_in_next : u ∈ pbtcTriFinset f_next := by
      rcases hf_next_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [pbtcTriFinset]
    have hv_in_next : v ∈ pbtcTriFinset f_next := by
      rcases hf_next_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [pbtcTriFinset]
    have hu_ne_v : u ≠ v := by
      intro huv
      subst huv
      have hcard3 := hTriCard3 f_next hf_next_mem
      rcases hf_next_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have heq : f_next.1 = f_next.2.1 := h1.symm.trans h2
        have hle : (pbtcTriFinset f_next).card ≤ 2 := by
          dsimp only [pbtcTriFinset]
          rw [heq, Finset.insert_idem]
          exact le_trans (Finset.card_insert_le _ _) (by simp)
        omega
      · have heq : f_next.2.1 = f_next.2.2 := h1.symm.trans h2
        have hsub : pbtcTriFinset f_next ⊆ {f_next.1, f_next.2.2} := by
          intro x hx
          simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · left; rfl
          · right; exact heq
          · right; rfl
        have hle : (pbtcTriFinset f_next).card ≤ 2 :=
          le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
        omega
      · have heq : f_next.2.2 = f_next.1 := h1.symm.trans h2
        have hsub : pbtcTriFinset f_next ⊆ {f_next.1, f_next.2.1} := by
          intro x hx
          simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · left; rfl
          · right; rfl
          · left; exact heq
        have hle : (pbtcTriFinset f_next).card ≤ 2 :=
          le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
        omega
    have h_sub_next : ({u, v} : Finset (Fin S.n)) ⊆ pbtcTriFinset f_next := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu_in_next
      · exact hv_in_next
    let L_uv := S.tris.filter (fun f => decide (({u, v} : Finset (Fin S.n)) ⊆ pbtcTriFinset f))
    have hf_next_L : f_next ∈ L_uv :=
      List.mem_filter.mpr ⟨hf_next_mem, decide_eq_true h_sub_next⟩
    have huv_edge : ({u, v} : Finset (Fin S.n)) ∈ S.edgeSet := by
      simp only [PBTCCombSurf2.edgeSet, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, Finset.card_pair hu_ne_v⟩, List.length_pos_of_mem hf_next_L⟩
    have hL_len2 : L_uv.length = 2 := hSurfEdge2 {u, v} huv_edge
    obtain ⟨f₁, f₂, hL_eq⟩ := List.length_eq_two.mp hL_len2
    have hL_nd : L_uv.Nodup := (List.Nodup.of_map pbtcTriFinset hTriNodupMap).filter _
    have hf₁₂_ne : f₁ ≠ f₂ := by
      rw [hL_eq, List.nodup_cons] at hL_nd
      simpa using hL_nd.1
    have hf_next_12 : f_next = f₁ ∨ f_next = f₂ := by
      have hm := hf_next_L
      rw [hL_eq] at hm
      simpa using hm
    let f_prev : Fin S.n × Fin S.n × Fin S.n := if f_next = f₁ then f₂ else f₁
    have hf_prev_props :
        f_prev ∈ L_uv ∧ f_prev ≠ f_next ∧ (∀ f ∈ L_uv, f = f_prev ∨ f = f_next) := by
      rcases hf_next_12 with rfl | rfl
      · refine ⟨?_, ?_, ?_⟩
        · simp only [f_prev, ↓reduceIte, hL_eq, List.mem_cons, or_true, true_or]
        · simp only [f_prev, ↓reduceIte]
          exact hf₁₂_ne.symm
        · intro f hf
          rw [hL_eq] at hf
          simp only [f_prev, ↓reduceIte]
          rcases List.mem_cons.mp hf with rfl | hf'
          · exact Or.inr rfl
          · rcases List.mem_cons.mp hf' with rfl | hnil
            · exact Or.inl rfl
            · cases hnil
      · refine ⟨?_, ?_, ?_⟩
        · simp only [f_prev, hf₁₂_ne.symm, ↓reduceIte, hL_eq, List.mem_cons, true_or]
        · simp only [f_prev, hf₁₂_ne.symm, ↓reduceIte]
          exact hf₁₂_ne
        · intro f hf
          rw [hL_eq] at hf
          simp only [f_prev, hf₁₂_ne.symm, ↓reduceIte]
          rcases List.mem_cons.mp hf with rfl | hf'
          · exact Or.inl rfl
          · rcases List.mem_cons.mp hf' with rfl | hnil
            · exact Or.inr rfl
            · cases hnil
    obtain ⟨hf_prev_L, hf_prev_ne_next, hL_exh⟩ := hf_prev_props
    have hf_prev_mem : f_prev ∈ S.tris := (List.mem_filter.mp hf_prev_L).1
    have h_sub_prev : ({u, v} : Finset (Fin S.n)) ⊆ pbtcTriFinset f_prev :=
      of_decide_eq_true (List.mem_filter.mp hf_prev_L).2
    have hDich_prev :
        pbtcTriHasDirEdge f_prev u v = true ∨ pbtcTriHasDirEdge f_prev v u = true := by
      have hu' : u ∈ pbtcTriFinset f_prev := h_sub_prev (by simp)
      have hv' : v ∈ pbtcTriFinset f_prev := h_sub_prev (by simp)
      simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu' hv'
      simp only [pbtcTriHasDirEdge, decide_eq_true_eq]
      rcases hu' with hu1 | hu2 | hu3 <;> rcases hv' with hv1 | hv2 | hv3
      · exact absurd (hu1.trans hv1.symm) hu_ne_v
      · left; left; exact ⟨hu1, hv2⟩
      · right; right; right; exact ⟨hv3, hu1⟩
      · right; left; exact ⟨hv1, hu2⟩
      · exact absurd (hu2.trans hv2.symm) hu_ne_v
      · left; right; left; exact ⟨hu2, hv3⟩
      · left; right; right; exact ⟨hu3, hv1⟩
      · right; right; left; exact ⟨hv2, hu3⟩
      · exact absurd (hu3.trans hv3.symm) hu_ne_v
    have hf_prev_dir : pbtcTriHasDirEdge f_prev v u = true := by
      rcases hDich_prev with hsame | hopp
      · exfalso
        exact hNoSameDir f_next hf_next_mem f_prev hf_prev_mem hf_prev_ne_next.symm u v
          ⟨hf_next_dir, hsame⟩
      · exact hopp
    have h_sdiff_prev : (pbtcTriFinset f_prev \ {u, v}).card = 1 := by
      rw [hCardSdiff h_sub_prev, hTriCard3 f_prev hf_prev_mem, Finset.card_pair hu_ne_v]
    obtain ⟨q_prev, hq_prev_eq⟩ := Finset.card_eq_one.mp h_sdiff_prev
    have hq_prev_mem : q_prev ∈ pbtcTriFinset f_prev \ {u, v} := by
      rw [hq_prev_eq]
      exact Finset.mem_singleton_self q_prev
    have hq_prev_not : q_prev ∉ ({u, v} : Finset (Fin S.n)) :=
      (Finset.mem_sdiff.mp hq_prev_mem).2
    have hq_prev_ne_u : q_prev ≠ u := fun h => hq_prev_not (by simp [h])
    have hq_prev_ne_v : q_prev ≠ v := fun h => hq_prev_not (by simp [h])
    have hf_prev_set : pbtcTriFinset f_prev = {u, v, q_prev} := by
      have hu_union := (Finset.union_sdiff_of_subset h_sub_prev).symm
      rw [hq_prev_eq] at hu_union
      rw [hu_union]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h_sdiff_next : (pbtcTriFinset f_next \ {u, v}).card = 1 := by
      rw [hCardSdiff h_sub_next, hTriCard3 f_next hf_next_mem, Finset.card_pair hu_ne_v]
    obtain ⟨q_next, hq_next_eq⟩ := Finset.card_eq_one.mp h_sdiff_next
    have hq_next_mem : q_next ∈ pbtcTriFinset f_next \ {u, v} := by
      rw [hq_next_eq]
      exact Finset.mem_singleton_self q_next
    have hq_next_not : q_next ∉ ({u, v} : Finset (Fin S.n)) :=
      (Finset.mem_sdiff.mp hq_next_mem).2
    have hq_next_ne_u : q_next ≠ u := fun h => hq_next_not (by simp [h])
    have hq_next_ne_v : q_next ≠ v := fun h => hq_next_not (by simp [h])
    have hf_next_set : pbtcTriFinset f_next = {u, v, q_next} := by
      have hu_union := (Finset.union_sdiff_of_subset h_sub_next).symm
      rw [hq_next_eq] at hu_union
      rw [hu_union]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hq_prev_ne_next : q_prev ≠ q_next := by
      intro hq_eq
      have hset_eq : pbtcTriFinset f_prev = pbtcTriFinset f_next := by
        rw [hf_prev_set, hf_next_set, hq_eq]
      exact hf_prev_ne_next (hInjOnMap pbtcTriFinset S.tris hTriNodupMap
        f_prev hf_prev_mem f_next hf_next_mem hset_eq)
    refine ⟨hu_ne_v, f_prev, f_next, q_prev, q_next,
      hf_prev_mem, hf_prev_dir, hf_prev_set, hq_prev_ne_u, hq_prev_ne_v,
      hf_next_mem, hf_next_dir, hf_next_set, hq_next_ne_u, hq_next_ne_v,
      hq_prev_ne_next, ?_⟩
    intro f hf hsub
    exact hL_exh f (List.mem_filter.mpr ⟨hf, decide_eq_true hsub⟩)

  have hExist : ∀ (u v : Fin S.n), (∃ f ∈ S.tris, pbtcTriHasDirEdge f u v = true) →
      ∀ (b : Bool),
        ∃ (tChain : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
          (wChain : List (Fin M.n)),
          IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S u v b tChain wChain := by
    intro u v hDir b
    obtain ⟨hu_ne_v, f_prev, f_next, q_prev, q_next,
      hf_prev_mem, hf_prev_dir, hf_prev_set, hq_prev_ne_u, hq_prev_ne_v,
      hf_next_mem, hf_next_dir, hf_next_set, hq_next_ne_u, hq_next_ne_v,
      hq_prev_ne_next, hSurfExh⟩ := hSurfEdge u v hDir

    let u_hat : Fin M.n := ι_S u
    let v_hat : Fin M.n := ι_S v
    let z_prev : Fin M.n := ι_S q_prev
    let z_next : Fin M.n := ι_S q_next
    have hu_hat_ne_v_hat : u_hat ≠ v_hat := hInj.ne hu_ne_v
    have hz_prev_ne_u : z_prev ≠ u_hat := hInj.ne hq_prev_ne_u
    have hz_prev_ne_v : z_prev ≠ v_hat := hInj.ne hq_prev_ne_v
    have hz_next_ne_u : z_next ≠ u_hat := hInj.ne hq_next_ne_u
    have hz_next_ne_v : z_next ≠ v_hat := hInj.ne hq_next_ne_v
    have hz_prev_ne_next : z_prev ≠ z_next := hInj.ne hq_prev_ne_next
    have hu_hat_VS : u_hat ∈ V_S := hMemVS u
    have hv_hat_VS : v_hat ∈ V_S := hMemVS v
    have hz_prev_VS : z_prev ∈ V_S := hMemVS q_prev
    have hz_next_VS : z_next ∈ V_S := hMemVS q_next

    have hg_prev_img : (pbtcTriFinset f_prev).image ι_S = {u_hat, v_hat, z_prev} := by
      rw [hf_prev_set]
      simp only [Finset.image_insert, Finset.image_singleton, u_hat, v_hat, z_prev]
    have hg_next_img : (pbtcTriFinset f_next).image ι_S = {u_hat, v_hat, z_next} := by
      rw [hf_next_set]
      simp only [Finset.image_insert, Finset.image_singleton, u_hat, v_hat, z_next]

    let T_uv := M.tets.filter (fun t =>
      decide (({u_hat, v_hat} : Finset (Fin M.n)) ⊆ zhTetFinset t))
    let lkList := T_uv.map (fun t => zhTetFinset t \ {u_hat, v_hat})
    let E_c : Finset (Finset (Fin M.n)) := lkList.toFinset
    let V_c : Finset (Fin M.n) := Finset.univ.filter (fun z => ∃ e ∈ E_c, z ∈ e)

    have hT_uv_mem : ∀ {t}, t ∈ T_uv ↔
        t ∈ M.tets ∧ ({u_hat, v_hat} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
      intro t
      simp only [T_uv, List.mem_filter, decide_eq_true_eq]

    have hEc_props : ∀ e ∈ E_c,
        e.card = 2 ∧
        Disjoint ({u_hat, v_hat} : Finset (Fin M.n)) e ∧
        (∃ t ∈ M.tets, zhTetFinset t = {u_hat, v_hat} ∪ e) ∧
        ((∀ y ∈ e \ V_S, h_ext y < c₁) ∨ (∀ y ∈ e \ V_S, c₁ < h_ext y)) := by
      intro e he
      obtain ⟨t, ht_Tuv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      obtain ⟨ht_mem, ht_sub⟩ := hT_uv_mem.mp ht_Tuv
      have hcard2 : (zhTetFinset t \ {u_hat, v_hat}).card = 2 := by
        rw [hCardSdiff ht_sub, hTetCard4 t ht_mem, Finset.card_pair hu_hat_ne_v_hat]
      have hdisj : Disjoint ({u_hat, v_hat} : Finset (Fin M.n))
          (zhTetFinset t \ {u_hat, v_hat}) :=
        Finset.disjoint_sdiff
      have hunion : zhTetFinset t = {u_hat, v_hat} ∪ (zhTetFinset t \ {u_hat, v_hat}) :=
        (Finset.union_sdiff_of_subset ht_sub).symm
      have hne_inter : (zhTetFinset t ∩ V_S).Nonempty :=
        ⟨u_hat, Finset.mem_inter.mpr ⟨ht_sub (by simp), hu_hat_VS⟩⟩
      have hpure_t := hPureSide t ht_mem hne_inter
      have hsub_sdiff : (zhTetFinset t \ {u_hat, v_hat}) \ V_S ⊆ zhTetFinset t \ V_S := by
        intro y hy
        exact Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1, (Finset.mem_sdiff.mp hy).2⟩
      have hpure_e :
          (∀ y ∈ (zhTetFinset t \ {u_hat, v_hat}) \ V_S, h_ext y < c₁) ∨
          (∀ y ∈ (zhTetFinset t \ {u_hat, v_hat}) \ V_S, c₁ < h_ext y) := by
        rcases hpure_t with hlt | hgt
        · exact Or.inl (fun y hy => hlt y (hsub_sdiff hy))
        · exact Or.inr (fun y hy => hgt y (hsub_sdiff hy))
      exact ⟨hcard2, hdisj, ⟨t, ht_mem, hunion⟩, hpure_e⟩

    have hLkNodup : lkList.Nodup := by
      have hT_nd : T_uv.Nodup := (List.Nodup.of_map zhTetFinset hTetNodupMap).filter _
      refine List.Nodup.map_on ?_ hT_nd
      intro t₁ ht₁ t₂ ht₂ hEq
      obtain ⟨ht₁_mem, ht₁_sub⟩ := hT_uv_mem.mp ht₁
      obtain ⟨ht₂_mem, ht₂_sub⟩ := hT_uv_mem.mp ht₂
      have hset_eq : zhTetFinset t₁ = zhTetFinset t₂ := by
        calc zhTetFinset t₁
            = {u_hat, v_hat} ∪ (zhTetFinset t₁ \ {u_hat, v_hat}) :=
              (Finset.union_sdiff_of_subset ht₁_sub).symm
          _ = {u_hat, v_hat} ∪ (zhTetFinset t₂ \ {u_hat, v_hat}) := by rw [hEq]
          _ = zhTetFinset t₂ := Finset.union_sdiff_of_subset ht₂_sub
      exact hInjOnMap zhTetFinset M.tets hTetNodupMap t₁ ht₁_mem t₂ ht₂_mem hset_eq

    let g_prev : Finset (Fin M.n) := (pbtcTriFinset f_prev).image ι_S
    have hg_prev_card3 : g_prev.card = 3 := by
      dsimp only [g_prev]
      rw [Finset.card_image_of_injective _ hInj, hTriCard3 f_prev hf_prev_mem]
    have hg_prev_sub_VS : g_prev ⊆ V_S := by
      intro x hx
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
      exact hMemVS q

    obtain ⟨⟨t_neg, ht_neg_mem, ht_neg_sub, ht_neg_lt⟩,
            ⟨t_pos, ht_pos_mem, ht_pos_sub, ht_pos_gt⟩⟩ := hTwoSided f_prev hf_prev_mem

    have hsdiff_tneg : (zhTetFinset t_neg \ g_prev).card = 1 := by
      rw [hCardSdiff ht_neg_sub, hTetCard4 t_neg ht_neg_mem, hg_prev_card3]
    obtain ⟨w_neg, hw_neg_eq⟩ := Finset.card_eq_one.mp hsdiff_tneg
    have hw_neg_sdiff : w_neg ∈ zhTetFinset t_neg \ g_prev := by
      rw [hw_neg_eq]
      exact Finset.mem_singleton_self w_neg
    have hw_neg_lt : h_ext w_neg < c₁ := ht_neg_lt w_neg hw_neg_sdiff
    have ht_neg_set : zhTetFinset t_neg = g_prev ∪ {w_neg} := by
      have hu_union := (Finset.union_sdiff_of_subset ht_neg_sub).symm
      rwa [hw_neg_eq] at hu_union
    have hw_neg_not_VS : w_neg ∉ V_S := by
      intro hw_VS
      apply hNo4 t_neg ht_neg_mem
      rw [ht_neg_set]
      intro x hx
      rcases Finset.mem_union.mp hx with hxg | hxw
      · exact hg_prev_sub_VS hxg
      · rw [Finset.mem_singleton.mp hxw]
        exact hw_VS
    have hw_neg_ne_u : w_neg ≠ u_hat := fun h => hw_neg_not_VS (h ▸ hu_hat_VS)
    have hw_neg_ne_v : w_neg ≠ v_hat := fun h => hw_neg_not_VS (h ▸ hv_hat_VS)
    have he_neg_mem : ({z_prev, w_neg} : Finset (Fin M.n)) ∈ E_c := by
      have ht_neg_Tuv : t_neg ∈ T_uv := by
        refine hT_uv_mem.mpr ⟨ht_neg_mem, ?_⟩
        intro x hx
        apply ht_neg_sub
        rw [hg_prev_img]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · left; rfl
        · right; left; rfl
      have he_eq : zhTetFinset t_neg \ {u_hat, v_hat} = {z_prev, w_neg} := by
        rw [ht_neg_set]
        dsimp only [g_prev]
        rw [hg_prev_img]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨(rfl | rfl | rfl) | rfl, hnot⟩
          · exfalso; exact hnot (Or.inl rfl)
          · exfalso; exact hnot (Or.inr rfl)
          · left; rfl
          · right; rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl (Or.inr (Or.inr rfl)), by simp [hz_prev_ne_u, hz_prev_ne_v]⟩
          · exact ⟨Or.inr rfl, by simp [hw_neg_ne_u, hw_neg_ne_v]⟩
      rw [← he_eq]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem ht_neg_Tuv)

    have hsdiff_tpos : (zhTetFinset t_pos \ g_prev).card = 1 := by
      rw [hCardSdiff ht_pos_sub, hTetCard4 t_pos ht_pos_mem, hg_prev_card3]
    obtain ⟨w_pos, hw_pos_eq⟩ := Finset.card_eq_one.mp hsdiff_tpos
    have hw_pos_sdiff : w_pos ∈ zhTetFinset t_pos \ g_prev := by
      rw [hw_pos_eq]
      exact Finset.mem_singleton_self w_pos
    have hw_pos_gt : c₁ < h_ext w_pos := ht_pos_gt w_pos hw_pos_sdiff
    have ht_pos_set : zhTetFinset t_pos = g_prev ∪ {w_pos} := by
      have hu_union := (Finset.union_sdiff_of_subset ht_pos_sub).symm
      rwa [hw_pos_eq] at hu_union
    have hw_pos_not_VS : w_pos ∉ V_S := by
      intro hw_VS
      apply hNo4 t_pos ht_pos_mem
      rw [ht_pos_set]
      intro x hx
      rcases Finset.mem_union.mp hx with hxg | hxw
      · exact hg_prev_sub_VS hxg
      · rw [Finset.mem_singleton.mp hxw]
        exact hw_VS
    have hw_pos_ne_u : w_pos ≠ u_hat := fun h => hw_pos_not_VS (h ▸ hu_hat_VS)
    have hw_pos_ne_v : w_pos ≠ v_hat := fun h => hw_pos_not_VS (h ▸ hv_hat_VS)
    have he_pos_mem : ({z_prev, w_pos} : Finset (Fin M.n)) ∈ E_c := by
      have ht_pos_Tuv : t_pos ∈ T_uv := by
        refine hT_uv_mem.mpr ⟨ht_pos_mem, ?_⟩
        intro x hx
        apply ht_pos_sub
        rw [hg_prev_img]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · left; rfl
        · right; left; rfl
      have he_eq : zhTetFinset t_pos \ {u_hat, v_hat} = {z_prev, w_pos} := by
        rw [ht_pos_set]
        dsimp only [g_prev]
        rw [hg_prev_img]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨(rfl | rfl | rfl) | rfl, hnot⟩
          · exfalso; exact hnot (Or.inl rfl)
          · exfalso; exact hnot (Or.inr rfl)
          · left; rfl
          · right; rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl (Or.inr (Or.inr rfl)), by simp [hz_prev_ne_u, hz_prev_ne_v]⟩
          · exact ⟨Or.inr rfl, by simp [hw_pos_ne_u, hw_pos_ne_v]⟩
      rw [← he_eq]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem ht_pos_Tuv)

    have hz_prev_Vc : z_prev ∈ V_c := by
      simp only [V_c, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨{z_prev, w_neg}, he_neg_mem, by simp⟩

    have hz_next_Vc : z_next ∈ V_c := by
      obtain ⟨⟨t_nn, ht_nn_mem, ht_nn_sub, _⟩, _⟩ := hTwoSided f_next hf_next_mem
      have ht_nn_Tuv : t_nn ∈ T_uv := by
        refine hT_uv_mem.mpr ⟨ht_nn_mem, ?_⟩
        intro x hx
        apply ht_nn_sub
        rw [hg_next_img]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · left; rfl
        · right; left; rfl
      have he_nn_mem : zhTetFinset t_nn \ {u_hat, v_hat} ∈ E_c :=
        List.mem_toFinset.mpr (List.mem_map_of_mem ht_nn_Tuv)
      have hz_in : z_next ∈ zhTetFinset t_nn \ {u_hat, v_hat} := by
        refine Finset.mem_sdiff.mpr ⟨?_, by simp [hz_next_ne_u, hz_next_ne_v]⟩
        apply ht_nn_sub
        rw [hg_next_img]
        simp
      simp only [V_c, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨zhTetFinset t_nn \ {u_hat, v_hat}, he_nn_mem, hz_in⟩

    have hInter_Vc_VS : V_c ∩ V_S = {z_prev, z_next} := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz_Vc, hz_VS⟩
        simp only [V_c, Finset.mem_filter, Finset.mem_univ, true_and] at hz_Vc
        obtain ⟨e, he_Ec, hz_e⟩ := hz_Vc
        obtain ⟨t, ht_Tuv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he_Ec)
        obtain ⟨ht_mem, ht_sub⟩ := hT_uv_mem.mp ht_Tuv
        obtain ⟨hz_t, hz_not_uv⟩ := Finset.mem_sdiff.mp hz_e
        have hz_ne_u : z ≠ u_hat := fun h => hz_not_uv (by simp [h])
        have hz_ne_v : z ≠ v_hat := fun h => hz_not_uv (by simp [h])
        let g : Finset (Fin M.n) := {u_hat, v_hat, z}
        have hg_card3 : g.card = 3 := by
          have her : g.erase u_hat = {v_hat, z} := by
            ext w
            simp only [g, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩
              · exact absurd rfl hne
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨hu_hat_ne_v_hat.symm, Or.inr (Or.inl rfl)⟩
              · exact ⟨hz_ne_u, Or.inr (Or.inr rfl)⟩
          have hce := Finset.card_erase_of_mem (show u_hat ∈ g by simp [g])
          rw [her, Finset.card_pair hz_ne_v.symm] at hce
          omega
        have hg_sub_VS : g ⊆ V_S := by
          intro x hx
          simp only [g, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hu_hat_VS
          · exact hv_hat_VS
          · exact hz_VS
        have hg_sub_t : g ⊆ zhTetFinset t := by
          intro x hx
          simp only [g, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact ht_sub (by simp)
          · exact ht_sub (by simp)
          · exact hz_t
        obtain ⟨f, hf_mem, hg_eq⟩ := hTriFull g hg_card3 hg_sub_VS ⟨t, ht_mem, hg_sub_t⟩
        have huv_sub_f : ({u, v} : Finset (Fin S.n)) ⊆ pbtcTriFinset f := by
          intro q hq
          have hq_img : ι_S q ∈ (pbtcTriFinset f).image ι_S := by
            rw [← hg_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl
            · simp [g, u_hat]
            · simp [g, v_hat]
          obtain ⟨q', hq'_mem, hq'_eq⟩ := Finset.mem_image.mp hq_img
          exact hInj hq'_eq ▸ hq'_mem
        rcases hSurfExh f hf_mem huv_sub_f with rfl | rfl
        · left
          have hz_in_prev : z ∈ ({u_hat, v_hat, z_prev} : Finset (Fin M.n)) := by
            rw [← hg_prev_img, ← hg_eq]
            simp [g]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in_prev
          rcases hz_in_prev with rfl | rfl | rfl
          · exact absurd rfl hz_ne_u
          · exact absurd rfl hz_ne_v
          · rfl
        · right
          have hz_in_next : z ∈ ({u_hat, v_hat, z_next} : Finset (Fin M.n)) := by
            rw [← hg_next_img, ← hg_eq]
            simp [g]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in_next
          rcases hz_in_next with rfl | rfl | rfl
          · exact absurd rfl hz_ne_u
          · exact absurd rfl hz_ne_v
          · rfl
      · rintro (rfl | rfl)
        · exact ⟨hz_prev_Vc, hz_prev_VS⟩
        · exact ⟨hz_next_Vc, hz_next_VS⟩

    let lkTris_u := (M.tets.filter (fun t => decide (u_hat ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {u_hat})
    have hClosed_u : IsClosedCombSurf2 M.n lkTris_u :=
      ((hVertLk u_hat).1 (hInt u)).1
    have hv_in_lkTris : v_hat ∈ surf2Verts M.n lkTris_u := by
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      have ht_neg_u : t_neg ∈ M.tets.filter (fun t => decide (u_hat ∈ zhTetFinset t)) := by
        refine List.mem_filter.mpr ⟨ht_neg_mem, decide_eq_true ?_⟩
        apply ht_neg_sub
        rw [hg_prev_img]
        simp
      refine ⟨zhTetFinset t_neg \ {u_hat}, List.mem_map_of_mem ht_neg_u, ?_⟩
      refine Finset.mem_sdiff.mpr ⟨?_, by simp [hu_hat_ne_v_hat.symm]⟩
      apply ht_neg_sub
      rw [hg_prev_img]
      simp
    obtain ⟨hConn_uv, hDeg2_uv⟩ := hClosed_u.2.2.2.2 v_hat hv_in_lkTris
    let lkEdges_uv := (lkTris_u.filter (fun τ => decide (v_hat ∈ τ))).map (fun τ => τ \ {v_hat})
    let lkVerts_uv := Finset.univ.filter (fun z => ∃ s ∈ lkEdges_uv, z ∈ s)

    have hLkListEqAux : ∀ l : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n),
        (((l.filter (fun t => decide (u_hat ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {u_hat})).filter
          (fun τ => decide (v_hat ∈ τ))).map (fun τ => τ \ {v_hat}) =
        (l.filter (fun t => decide (({u_hat, v_hat} : Finset (Fin M.n)) ⊆ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {u_hat, v_hat}) := by
      intro l
      induction l with
      | nil => rfl
      | cons t tl ih =>
          by_cases hu_t : u_hat ∈ zhTetFinset t
          · by_cases hv_t : v_hat ∈ zhTetFinset t
            · have hv_sdiff : v_hat ∈ zhTetFinset t \ {u_hat} :=
                Finset.mem_sdiff.mpr ⟨hv_t, by simp [hu_hat_ne_v_hat.symm]⟩
              have huv_sub : ({u_hat, v_hat} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact hu_t
                · exact hv_t
              have hsdiff_eq :
                  (zhTetFinset t \ {u_hat}) \ {v_hat} = zhTetFinset t \ {u_hat, v_hat} := by
                ext x
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                tauto
              simp only [List.filter_cons, decide_eq_true hu_t, decide_eq_true huv_sub, ↓reduceIte,
                List.map_cons, decide_eq_true hv_sdiff, hsdiff_eq]
              exact congrArg (List.cons _) ih
            · have hv_not_sdiff : v_hat ∉ zhTetFinset t \ {u_hat} :=
                fun h => hv_t (Finset.mem_sdiff.mp h).1
              have huv_not_sub : ¬ (({u_hat, v_hat} : Finset (Fin M.n)) ⊆ zhTetFinset t) :=
                fun h => hv_t (h (by simp))
              simp only [List.filter_cons, decide_eq_true hu_t, decide_eq_false huv_not_sub,
                ↓reduceIte, List.map_cons, decide_eq_false hv_not_sdiff]
              exact ih
          · have huv_not_sub : ¬ (({u_hat, v_hat} : Finset (Fin M.n)) ⊆ zhTetFinset t) :=
              fun h => hu_t (h (by simp))
            simp only [List.filter_cons, decide_eq_false hu_t, decide_eq_false huv_not_sub]
            exact ih

    have hLkEdgesEq : lkEdges_uv = lkList := hLkListEqAux M.tets
    have hLkVertsEq : lkVerts_uv = V_c := by
      ext z
      simp only [lkVerts_uv, V_c, Finset.mem_filter, Finset.mem_univ, true_and, hLkEdgesEq,
        E_c, List.mem_toFinset]

    have hConn_Vc : ∀ x_v ∈ V_c, ∀ y_v ∈ V_c,
        Relation.ReflTransGen (fun a c => ∃ e ∈ E_c, a ∈ e ∧ c ∈ e) x_v y_v := by
      intro x_v hx y_v hy
      have hx' : x_v ∈ lkVerts_uv := hLkVertsEq.symm ▸ hx
      have hy' : y_v ∈ lkVerts_uv := hLkVertsEq.symm ▸ hy
      have hRTG := hConn_uv.2 x_v hx' y_v hy'
      clear hx hy hx' hy'
      induction hRTG with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hAdj ih =>
          rcases hAdj with ⟨s, hs, h1, h2⟩
          change s ∈ lkEdges_uv at hs
          rw [hLkEdgesEq] at hs
          exact Relation.ReflTransGen.tail ih ⟨s, List.mem_toFinset.mpr hs, h1, h2⟩

    have hDeg2_Vc : ∀ z ∈ V_c, (E_c.filter (fun e => z ∈ e)).card = 2 := by
      intro z hz
      have hz' : z ∈ lkVerts_uv := hLkVertsEq.symm ▸ hz
      have hlen2 : (lkList.filter (fun s => decide (z ∈ s))).length = 2 := by
        rw [← hLkEdgesEq]
        exact hDeg2_uv z hz'
      have hflt_eq : E_c.filter (fun e => z ∈ e) =
          (lkList.filter (fun s => decide (z ∈ s))).toFinset := by
        ext e
        simp only [E_c, Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      rw [hflt_eq, List.toFinset_card_of_nodup (hLkNodup.filter _), hlen2]

    have hMemVc : ∀ {z : Fin M.n}, z ∈ V_c ↔ ∃ e ∈ E_c, z ∈ e := by
      intro z
      simp only [V_c, Finset.mem_filter, Finset.mem_univ, true_and]

    let Nhd : Fin M.n → Finset (Fin M.n) :=
      fun y => Finset.univ.filter (fun z : Fin M.n => z ≠ y ∧ ({y, z} : Finset (Fin M.n)) ∈ E_c)
    have hMemNhd : ∀ {y z : Fin M.n}, z ∈ Nhd y ↔ z ≠ y ∧ ({y, z} : Finset (Fin M.n)) ∈ E_c := by
      intro y z
      simp only [Nhd, Finset.mem_filter, Finset.mem_univ, true_and]
    have hPairInj : ∀ y : Fin M.n,
        Function.Injective (fun z : Fin M.n => ({y, z} : Finset (Fin M.n))) := by
      intro y z₁ z₂ hEq
      dsimp only at hEq
      by_cases hz₁ : z₁ = y
      · subst hz₁
        have hz₂_mem : z₂ ∈ ({z₁, z₂} : Finset (Fin M.n)) := by simp
        rw [← hEq] at hz₂_mem
        simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hz₂_mem
        exact hz₂_mem.symm
      · have hz₁_mem : z₁ ∈ ({y, z₁} : Finset (Fin M.n)) := by simp
        rw [hEq] at hz₁_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁_mem
        rcases hz₁_mem with rfl | rfl
        · exact absurd rfl hz₁
        · rfl
    have hNhdImage : ∀ y : Fin M.n,
        (Nhd y).image (fun z : Fin M.n => ({y, z} : Finset (Fin M.n))) =
          E_c.filter (fun e => y ∈ e) := by
      intro y
      ext e
      simp only [Finset.mem_image, hMemNhd, Finset.mem_filter]
      constructor
      · rintro ⟨z, ⟨_, hyz⟩, rfl⟩
        exact ⟨hyz, by simp⟩
      · rintro ⟨he, hye⟩
        obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.mp (hEc_props e he).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hye
        rcases hye with rfl | rfl
        · exact ⟨c, ⟨hac.symm, he⟩, rfl⟩
        · refine ⟨a, ⟨hac, ?_⟩, Finset.pair_comm y a⟩
          rwa [Finset.pair_comm]
    have hNhdCard : ∀ y ∈ V_c, (Nhd y).card = 2 := by
      intro y hy
      calc (Nhd y).card
          = ((Nhd y).image (fun z : Fin M.n => ({y, z} : Finset (Fin M.n)))).card :=
            (Finset.card_image_of_injective (Nhd y) (hPairInj y)).symm
        _ = (E_c.filter (fun e => y ∈ e)).card := by rw [hNhdImage y]
        _ = 2 := hDeg2_Vc y hy

    let DirE : Set (Fin M.n × Fin M.n) :=
      {p | p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin M.n)) ∈ E_c}
    let S_er : Fin M.n → Fin M.n → Finset (Fin M.n) := fun a y => (Nhd y).erase a
    let nextVert : Fin M.n → Fin M.n → Fin M.n :=
      fun a y => if h : (S_er a y).Nonempty then (S_er a y).min' h else y
    let step : Fin M.n × Fin M.n → Fin M.n × Fin M.n := fun p => (p.2, nextVert p.1 p.2)
    let rev : Fin M.n × Fin M.n → Fin M.n × Fin M.n := fun p => (p.2, p.1)

    have hRevRev : ∀ p : Fin M.n × Fin M.n, rev (rev p) = p := fun _ => Prod.ext rfl rfl
    have hStepProps : ∀ p ∈ DirE,
        step p ∈ DirE ∧
        (step p).2 ≠ p.1 ∧
        Nhd p.2 = {p.1, (step p).2} ∧
        step (rev (step p)) = rev p := by
      rintro ⟨a, y⟩ ⟨hay_ne, hay_mem⟩
      have hya_mem : ({y, a} : Finset (Fin M.n)) ∈ E_c := by rwa [Finset.pair_comm]
      have ha_nhd : a ∈ Nhd y := hMemNhd.mpr ⟨hay_ne, hya_mem⟩
      have hy_Vc : y ∈ V_c := hMemVc.mpr ⟨{a, y}, hay_mem, by simp⟩
      have hCard_y : (Nhd y).card = 2 := hNhdCard y hy_Vc
      have hCard_S : (S_er a y).card = 1 := by
        dsimp only [S_er]
        rw [Finset.card_erase_of_mem ha_nhd, hCard_y]
      have hS_ne : (S_er a y).Nonempty := Finset.card_pos.mp (by omega)
      let z : Fin M.n := nextVert a y
      have hz_mem_S : z ∈ S_er a y := by
        dsimp only [z, nextVert]
        rw [dif_pos hS_ne]
        exact Finset.min'_mem (S_er a y) hS_ne
      obtain ⟨hz_ne_a, hz_nhd⟩ := Finset.mem_erase.mp hz_mem_S
      obtain ⟨hz_ne_y, hyz_mem⟩ := hMemNhd.mp hz_nhd
      have hstep_mem : step (a, y) ∈ DirE := ⟨hz_ne_y.symm, hyz_mem⟩
      have hNhd_eq : Nhd y = {a, z} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact ha_nhd
          · exact hz_nhd
        · rw [hCard_y, Finset.card_pair hz_ne_a.symm]
      have hSz_eq : S_er z y = {a} := by
        dsimp only [S_er]
        rw [hNhd_eq, Finset.pair_comm a z, Finset.erase_insert (by simp [hz_ne_a])]
      have hSz_ne : (S_er z y).Nonempty := by
        rw [hSz_eq]
        exact Finset.singleton_nonempty a
      have hnext_zy : nextVert z y = a := by
        have hm : nextVert z y ∈ S_er z y := by
          dsimp only [nextVert]
          rw [dif_pos hSz_ne]
          exact Finset.min'_mem _ hSz_ne
        rw [hSz_eq] at hm
        exact Finset.mem_singleton.mp hm
      have hConj : step (rev (step (a, y))) = rev (a, y) := by
        change (y, nextVert z y) = (y, a)
        rw [hnext_zy]
      exact ⟨hstep_mem, hz_ne_a, hNhd_eq, hConj⟩

    have hStepInj : ∀ {p₁ p₂ : Fin M.n × Fin M.n},
        p₁ ∈ DirE → p₂ ∈ DirE → step p₁ = step p₂ → p₁ = p₂ := by
      intro p₁ p₂ hp₁ hp₂ hEq
      calc p₁ = rev (step (rev (step p₁))) := by rw [(hStepProps p₁ hp₁).2.2.2, hRevRev]
        _ = rev (step (rev (step p₂))) := by rw [hEq]
        _ = p₂ := by rw [(hStepProps p₂ hp₂).2.2.2, hRevRev]

    have hIterInj : ∀ (k : ℕ) {q₁ q₂ : Fin M.n × Fin M.n},
        q₁ ∈ DirE → q₂ ∈ DirE → (step^[k]) q₁ = (step^[k]) q₂ → q₁ = q₂ := by
      intro k
      induction k with
      | zero =>
          intro q₁ q₂ _ _ hEq
          exact hEq
      | succ k ih =>
          intro q₁ q₂ hq₁ hq₂ hEq
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at hEq
          exact hStepInj hq₁ hq₂ (ih (hStepProps q₁ hq₁).1 (hStepProps q₂ hq₂).1 hEq)

    let signB : Bool → Fin M.n → Prop :=
      fun β y => if β then c₁ < h_ext y else h_ext y < c₁
    let w_b : Fin M.n := if b then w_pos else w_neg
    let w_opp : Fin M.n := if b then w_neg else w_pos

    have hw_b_not_VS : w_b ∉ V_S := by cases b <;> dsimp only [w_b] <;> assumption
    have hw_opp_not_VS : w_opp ∉ V_S := by cases b <;> dsimp only [w_opp] <;> assumption
    have hw_b_sign : signB b w_b := by cases b <;> dsimp only [signB, w_b] <;> assumption
    have hw_opp_sign : signB (!b) w_opp := by cases b <;> dsimp only [signB, w_opp] <;> assumption
    have hw_b_ne_opp : w_b ≠ w_opp := by
      intro hEq
      cases b <;> simp only [w_b, w_opp, Bool.false_eq_true, ↓reduceIte] at hEq
      · rw [hEq] at hw_neg_lt
        linarith
      · rw [hEq] at hw_pos_gt
        linarith
    have he_wb_mem : ({z_prev, w_b} : Finset (Fin M.n)) ∈ E_c := by
      cases b <;> dsimp only [w_b] <;> assumption
    have he_wopp_mem : ({z_prev, w_opp} : Finset (Fin M.n)) ∈ E_c := by
      cases b <;> dsimp only [w_opp] <;> assumption

    let p₀ : Fin M.n × Fin M.n := (z_prev, w_b)
    have hp₀_mem : p₀ ∈ DirE :=
      ⟨fun h : z_prev = w_b => hw_b_not_VS (h ▸ hz_prev_VS), he_wb_mem⟩
    let P : ℕ → Fin M.n × Fin M.n := fun n => (step^[n]) p₀
    have hP_succ : ∀ n : ℕ, P (n + 1) = step (P n) :=
      fun n => Function.iterate_succ_apply' step n p₀
    have hP_mem : ∀ n : ℕ, P n ∈ DirE := by
      intro n
      induction n with
      | zero => exact hp₀_mem
      | succ n ih => rw [hP_succ n]; exact (hStepProps (P n) ih).1
    have hCancelOrbit : ∀ {a c : ℕ}, a ≤ c → P a = P c → P (c - a) = P 0 := by
      intro a c hac hEq
      have hc : c = a + (c - a) := (Nat.add_sub_of_le hac).symm
      have hEq' : (step^[a]) (P 0) = (step^[a]) (P (c - a)) := by
        change P a = (step^[a]) ((step^[c - a]) p₀)
        rw [← Function.iterate_add_apply step a (c - a) p₀, ← hc]
        exact hEq
      exact (hIterInj a (hP_mem 0) (hP_mem (c - a)) hEq').symm

    have hNoRevDiff : ∀ (d : ℕ) (a : ℕ), P a ≠ rev (P (a + d)) := by
      intro d
      refine Nat.strongRecOn d fun d ih a hEq => ?_
      match d with
      | 0 =>
          exact (hP_mem a).1 (congrArg Prod.fst hEq)
      | 1 =>
          rw [hP_succ a] at hEq
          exact (hStepProps (P a) (hP_mem a)).2.1 (congrArg Prod.fst hEq).symm
      | d' + 2 =>
          have hIdx : a + (d' + 2) = (a + 1 + d') + 1 := by omega
          rw [hIdx, hP_succ (a + 1 + d')] at hEq
          have hStepEq : step (P a) = step (rev (step (P (a + 1 + d')))) := congrArg step hEq
          rw [← hP_succ a, (hStepProps (P (a + 1 + d')) (hP_mem (a + 1 + d'))).2.2.2] at hStepEq
          exact ih d' (by omega) (a + 1) hStepEq
    have hNoRev : ∀ a c : ℕ, P a ≠ rev (P c) := by
      intro a c hEq
      rcases le_or_gt a c with hac | hca
      · rw [← Nat.add_sub_of_le hac] at hEq
        exact hNoRevDiff (c - a) a hEq
      · have hEq' : P c = rev (P a) := by
          have h := congrArg rev hEq
          rw [hRevRev] at h
          exact h.symm
        rw [← Nat.add_sub_of_le (le_of_lt hca)] at hEq'
        exact hNoRevDiff (a - c) c hEq'

    letI := Classical.decPred (fun m : ℕ => 0 < m ∧ P m = P 0)
    have hex_pos : ∃ m : ℕ, 0 < m ∧ P m = P 0 := by
      obtain ⟨a, c, hac, hPac⟩ := Finite.exists_ne_map_eq_of_infinite P
      rcases Nat.lt_or_gt_of_ne hac with hlt | hgt
      · exact ⟨c - a, by omega, hCancelOrbit (le_of_lt hlt) hPac⟩
      · exact ⟨a - c, by omega, hCancelOrbit (le_of_lt hgt) hPac.symm⟩
    let L : ℕ := Nat.find hex_pos
    have hL_spec : 0 < L ∧ P L = P 0 := Nat.find_spec hex_pos
    have hL_pos : 0 < L := hL_spec.1
    have hPL : P L = P 0 := hL_spec.2
    have hL_min : ∀ {m : ℕ}, m < L → 0 < m → P m ≠ P 0 := by
      intro m hm hm_pos hPm
      exact Nat.find_min hex_pos hm ⟨hm_pos, hPm⟩
    have hL_ne1 : L ≠ 1 := by
      intro h1
      have hP1 : P 1 = P 0 := h1 ▸ hPL
      rw [hP_succ 0] at hP1
      exact hp₀_mem.1 (congrArg Prod.fst hP1).symm
    have hL_ne2 : L ≠ 2 := by
      intro h2
      have hP2 : P 2 = P 0 := h2 ▸ hPL
      rw [hP_succ 1, hP_succ 0] at hP2
      exact (hStepProps p₀ hp₀_mem).2.1 (congrArg Prod.fst hP2)
    have hL_ge3 : 3 ≤ L := by omega

    have hP_addL : ∀ n : ℕ, P (n + L) = P n := by
      intro n
      change (step^[n + L]) p₀ = (step^[n]) p₀
      rw [Function.iterate_add_apply, show (step^[L]) p₀ = p₀ from hPL]
    have hP_mulL : ∀ (q r : ℕ), P (r + L * q) = P r := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih => intro r; rw [Nat.mul_succ, ← Nat.add_assoc, hP_addL, ih]
    have hP_mod : ∀ n : ℕ, P (n % L) = P n := by
      intro n
      calc P (n % L) = P (n % L + L * (n / L)) := (hP_mulL (n / L) (n % L)).symm
        _ = P n := by rw [Nat.mod_add_div]

    let x : ℕ → Fin M.n := fun n => (P n).1
    have hP_pair : ∀ n : ℕ, P n = (x n, x (n + 1)) := by
      intro n
      refine Prod.ext rfl ?_
      change (P n).2 = (P (n + 1)).1
      rw [hP_succ n]
    have hx_addL : ∀ n : ℕ, x (n + L) = x n := fun n => congrArg Prod.fst (hP_addL n)
    have hx_mod : ∀ n : ℕ, x (n % L) = x n := fun n => congrArg Prod.fst (hP_mod n)
    have hx0 : x 0 = z_prev := rfl
    have hx1 : x 1 = w_b := by
      have h0 := hP_pair 0
      change p₀ = (x 0, x 1) at h0
      exact (congrArg Prod.snd h0).symm
    have hx_edge : ∀ n : ℕ, ({x n, x (n + 1)} : Finset (Fin M.n)) ∈ E_c := by
      intro n
      have hm := (hP_mem n).2
      rwa [hP_pair n] at hm
    have hNhd_x : ∀ i : ℕ, Nhd (x i) = {x (i + L - 1), x (i + 1)} := by
      intro i
      let i_prev : ℕ := i + L - 1
      have hi_succ : i_prev + 1 = i + L := by omega
      have hNhd_prev := (hStepProps (P i_prev) (hP_mem i_prev)).2.2.1
      have hp2 : (P i_prev).2 = x i := by
        rw [hP_pair i_prev, hi_succ]
        exact hx_addL i
      have hsp2 : (step (P i_prev)).2 = x (i + 1) := by
        rw [← hP_succ i_prev, hi_succ, hP_addL i, hP_pair i]
      rw [hp2, hsp2] at hNhd_prev
      exact hNhd_prev

    have hx_inj_lt : ∀ {i j : ℕ}, i < j → j < L → x i ≠ x j := by
      intro i j hij hjL hEq
      obtain ⟨hxj_ne, hxj_mem⟩ := hP_mem j
      rw [hP_pair j] at hxj_ne hxj_mem
      dsimp only at hxj_ne hxj_mem
      rw [← hEq] at hxj_ne hxj_mem
      have hxj1_nhd : x (j + 1) ∈ Nhd (x i) := hMemNhd.mpr ⟨hxj_ne.symm, hxj_mem⟩
      rw [hNhd_x i, Finset.mem_insert, Finset.mem_singleton] at hxj1_nhd
      rcases hxj1_nhd with hprev | hnext
      · have hPj : P j = rev (P (i + L - 1)) := by
          rw [hP_pair j, hP_pair (i + L - 1), show i + L - 1 + 1 = i + L by omega,
            hx_addL i, ← hEq, hprev]
        exact hNoRev j (i + L - 1) hPj
      · have hPj : P i = P j := by
          rw [hP_pair i, hP_pair j, ← hEq, hnext]
        exact hL_min (show j - i < L by omega) (by omega) (hCancelOrbit (le_of_lt hij) hPj)
    have hx_inj : ∀ {i j : ℕ}, i < L → j < L → x i = x j → i = j := by
      intro i j hi hj hEq
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact absurd hEq (hx_inj_lt hij hj)
      · rfl
      · exact absurd hEq.symm (hx_inj_lt hji hi)

    let cyc : List (Fin M.n) := (List.range L).map x
    have hMemCyc_of_x : ∀ n : ℕ, x n ∈ cyc := by
      intro n
      rw [← hx_mod n]
      exact List.mem_map.mpr ⟨n % L, List.mem_range.mpr (Nat.mod_lt n hL_pos), rfl⟩
    have hVc_in_cyc : ∀ v_z ∈ V_c, v_z ∈ cyc := by
      intro v_z hv_z
      have hx0_cyc : x 0 ∈ cyc := hMemCyc_of_x 0
      have hStepCyc : ∀ {a c : Fin M.n}, a ∈ cyc → (∃ e ∈ E_c, a ∈ e ∧ c ∈ e) → c ∈ cyc := by
        rintro a c ha ⟨e, he, hae, hce⟩
        by_cases hca : c = a
        · rwa [hca]
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
          have he_eq : ({x i, c} : Finset (Fin M.n)) = e := by
            apply Finset.eq_of_subset_of_card_le
            · intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact hae
              · exact hce
            · rw [(hEc_props e he).1, Finset.card_pair (Ne.symm hca)]
          have hc_nhd : c ∈ Nhd (x i) := hMemNhd.mpr ⟨hca, he_eq ▸ he⟩
          rw [hNhd_x i, Finset.mem_insert, Finset.mem_singleton] at hc_nhd
          rcases hc_nhd with rfl | rfl
          · exact hMemCyc_of_x (i + L - 1)
          · exact hMemCyc_of_x (i + 1)
      have hRTG := hConn_Vc (x 0) hz_prev_Vc v_z hv_z
      clear hv_z
      induction hRTG with
      | refl => exact hx0_cyc
      | tail _ hAdj ih => exact hStepCyc ih hAdj

    have hEc_exh : ∀ e ∈ E_c, ∃ r < L, e = {x r, x (r + 1)} := by
      intro e he
      obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.mp (hEc_props e he).1
      have ha_Vc : a ∈ V_c := hMemVc.mpr ⟨{a, c}, he, by simp⟩
      obtain ⟨i, hi_range, rfl⟩ := List.mem_map.mp (hVc_in_cyc a ha_Vc)
      have hiL : i < L := List.mem_range.mp hi_range
      have hc_nhd : c ∈ Nhd (x i) := hMemNhd.mpr ⟨hac.symm, he⟩
      rw [hNhd_x i, Finset.mem_insert, Finset.mem_singleton] at hc_nhd
      rcases hc_nhd with rfl | rfl
      · by_cases hi0 : i = 0
        · subst hi0
          refine ⟨L - 1, by omega, ?_⟩
          have hL_eq : L - 1 + 1 = 0 + L := by omega
          rw [show 0 + L - 1 = L - 1 by omega, hL_eq, hx_addL 0, Finset.pair_comm]
        · refine ⟨i - 1, by omega, ?_⟩
          have h1 : i + L - 1 = (i - 1) + L := by omega
          have h2 : i - 1 + 1 = i := by omega
          rw [h1, hx_addL (i - 1), h2, Finset.pair_comm]
      · exact ⟨i, hiL, rfl⟩

    have hx_Lm1 : x (L - 1) = w_opp := by
      have hw_opp_nhd : w_opp ∈ Nhd (x 0) :=
        hMemNhd.mpr ⟨fun h => hw_opp_not_VS (h ▸ hz_prev_VS), he_wopp_mem⟩
      rw [hNhd_x 0, show 0 + L - 1 = L - 1 by omega, show 0 + 1 = 1 from rfl, hx1,
        Finset.mem_insert, Finset.mem_singleton] at hw_opp_nhd
      rcases hw_opp_nhd with hEq | hEq
      · exact hEq.symm
      · exact absurd hEq.symm hw_b_ne_opp

    obtain ⟨p, hp_range, hxp⟩ := List.mem_map.mp (hVc_in_cyc z_next hz_next_Vc)
    have hpL : p < L := List.mem_range.mp hp_range
    have hp_ne0 : p ≠ 0 := by
      intro hp0
      subst hp0
      exact hz_prev_ne_next hxp
    have hp_ne1 : p ≠ 1 := by
      intro hp1
      subst hp1
      rw [hx1] at hxp
      exact hw_b_not_VS (hxp ▸ hz_next_VS)
    have hp_neLm1 : p ≠ L - 1 := by
      intro hpLm1
      rw [hpLm1, hx_Lm1] at hxp
      exact hw_opp_not_VS (hxp ▸ hz_next_VS)
    have hp_ge2 : 2 ≤ p := by omega
    have hp_leLm2 : p + 2 ≤ L := by omega

    have hx_not_VS : ∀ {q : ℕ}, q < L → q ≠ 0 → q ≠ p → x q ∉ V_S := by
      intro q hqL hq0 hqp hqVS
      have hqVc : x q ∈ V_c := hMemVc.mpr ⟨{x q, x (q + 1)}, hx_edge q, by simp⟩
      have hqInter : x q ∈ V_c ∩ V_S := Finset.mem_inter.mpr ⟨hqVc, hqVS⟩
      rw [hInter_Vc_VS, Finset.mem_insert, Finset.mem_singleton, ← hx0, ← hxp] at hqInter
      rcases hqInter with h0 | hp
      · exact hq0 (hx_inj hqL hL_pos h0)
      · exact hqp (hx_inj hqL hpL hp)

    have hSignStep : ∀ {e : Finset (Fin M.n)} {y₁ y₂ : Fin M.n} (β : Bool),
        e ∈ E_c → y₁ ∈ e \ V_S → y₂ ∈ e \ V_S → signB β y₁ → signB β y₂ := by
      intro e y₁ y₂ β he hy₁ hy₂ hsy₁
      rcases (hEc_props e he).2.2.2 with hlt | hgt
      · cases β
        · exact hlt y₂ hy₂
        · exfalso
          have h1 : c₁ < h_ext y₁ := hsy₁
          have h2 : h_ext y₁ < c₁ := hlt y₁ hy₁
          linarith
      · cases β
        · exfalso
          have h1 : h_ext y₁ < c₁ := hsy₁
          have h2 : c₁ < h_ext y₁ := hgt y₁ hy₁
          linarith
        · exact hgt y₂ hy₂

    have hSignFwd : ∀ q : ℕ, 1 ≤ q → q < p → signB b (x q) := by
      intro q
      induction q with
      | zero =>
          intro h1
          omega
      | succ q ih =>
          intro h1 hqp
          by_cases hq0 : q = 0
          · subst hq0
            rw [hx1]
            exact hw_b_sign
          · have hq1 : 1 ≤ q := by omega
            have hsq : signB b (x q) := ih hq1 (by omega)
            have hx_q_not : x q ∉ V_S := hx_not_VS (by omega) hq0 (by omega)
            have hx_q1_not : x (q + 1) ∉ V_S := hx_not_VS (by omega) (by omega) (by omega)
            exact hSignStep b (hx_edge q)
              (Finset.mem_sdiff.mpr ⟨by simp, hx_q_not⟩)
              (Finset.mem_sdiff.mpr ⟨by simp, hx_q1_not⟩) hsq

    have hSignBwdAux : ∀ d : ℕ, p < L - 1 - d → signB (!b) (x (L - 1 - d)) := by
      intro d
      induction d with
      | zero =>
          intro _
          simp only [Nat.sub_zero, hx_Lm1]
          exact hw_opp_sign
      | succ d ih =>
          intro hd
          let q' : ℕ := L - 1 - (d + 1)
          have hq'_eq : q' + 1 = L - 1 - d := by dsimp only [q']; omega
          have hsq1 : signB (!b) (x (q' + 1)) := by
            rw [hq'_eq]
            exact ih (by omega)
          have hx_q1_not : x (q' + 1) ∉ V_S :=
            hx_not_VS (by dsimp only [q']; omega) (by dsimp only [q']; omega)
              (by dsimp only [q']; omega)
          have hx_q_not : x q' ∉ V_S :=
            hx_not_VS (by dsimp only [q']; omega) (by dsimp only [q']; omega)
              (by dsimp only [q']; omega)
          exact hSignStep (!b) (hx_edge q')
            (Finset.mem_sdiff.mpr ⟨by simp, hx_q1_not⟩)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hx_q_not⟩) hsq1

    have hSignBwd : ∀ q : ℕ, p < q → q < L → signB (!b) (x q) := by
      intro q hpq hqL
      have hq_eq : q = L - 1 - (L - 1 - q) := by omega
      rw [hq_eq]
      exact hSignBwdAux (L - 1 - q) (by omega)

    let tetOf : Finset (Fin M.n) → Fin M.n × Fin M.n × Fin M.n × Fin M.n :=
      fun e =>
        if h : ∃ t ∈ M.tets, zhTetFinset t = {u_hat, v_hat} ∪ e then
          Classical.choose h
        else (u_hat, u_hat, u_hat, u_hat)

    have hTetOf_spec : ∀ {e : Finset (Fin M.n)}, e ∈ E_c →
        tetOf e ∈ M.tets ∧ zhTetFinset (tetOf e) = {u_hat, v_hat} ∪ e := by
      intro e he
      have hex : ∃ t ∈ M.tets, zhTetFinset t = {u_hat, v_hat} ∪ e := (hEc_props e he).2.2.1
      dsimp only [tetOf]
      rw [dif_pos hex]
      exact Classical.choose_spec hex

    have hTetOf_uniq : ∀ {t : Fin M.n × Fin M.n × Fin M.n × Fin M.n} {e : Finset (Fin M.n)},
        t ∈ M.tets → e ∈ E_c → zhTetFinset t = {u_hat, v_hat} ∪ e → t = tetOf e := by
      intro t e ht he hset
      obtain ⟨ht_of, hset_of⟩ := hTetOf_spec he
      exact hInjOnMap zhTetFinset M.tets hTetNodupMap t ht (tetOf e) ht_of (hset.trans hset_of.symm)

    let wChain : List (Fin M.n) := (List.range (p - 1)).map (fun k => x (k + 1))
    let tChain : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n) :=
      (List.range p).map (fun r => tetOf {x r, x (r + 1)})

    refine ⟨tChain, wChain, ?_⟩
    dsimp only [IsCut2EPSphereEdgeLinkChain]
    have hw_len : wChain.length = p - 1 := by
      dsimp only [wChain]
      rw [List.length_map, List.length_range]
    have ht_len : tChain.length = p := by
      dsimp only [tChain]
      rw [List.length_map, List.length_range]

    refine ⟨by rw [hw_len]; omega, by rw [ht_len, hw_len]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [tChain]
      refine List.Nodup.map_on ?_ List.nodup_range
      intro r₁ hr₁ r₂ hr₂ hEq
      rw [List.mem_range] at hr₁ hr₂
      have he₁ : ({x r₁, x (r₁ + 1)} : Finset (Fin M.n)) ∈ E_c := hx_edge r₁
      have he₂ : ({x r₂, x (r₂ + 1)} : Finset (Fin M.n)) ∈ E_c := hx_edge r₂
      have hs₁ := Finset.union_sdiff_cancel_left (hEc_props _ he₁).2.1
      have hs₂ := Finset.union_sdiff_cancel_left (hEc_props _ he₂).2.1
      have hedge_eq : ({x r₁, x (r₁ + 1)} : Finset (Fin M.n)) = {x r₂, x (r₂ + 1)} := by
        calc ({x r₁, x (r₁ + 1)} : Finset (Fin M.n))
            = zhTetFinset (tetOf {x r₁, x (r₁ + 1)}) \ {u_hat, v_hat} := by
              rw [(hTetOf_spec he₁).2, hs₁]
          _ = zhTetFinset (tetOf {x r₂, x (r₂ + 1)}) \ {u_hat, v_hat} := by rw [hEq]
          _ = {x r₂, x (r₂ + 1)} := by rw [(hTetOf_spec he₂).2, hs₂]
      have hm1 : x r₁ ∈ ({x r₂, x (r₂ + 1)} : Finset (Fin M.n)) := by
        rw [← hedge_eq]; simp
      have hm2 : x (r₁ + 1) ∈ ({x r₂, x (r₂ + 1)} : Finset (Fin M.n)) := by
        rw [← hedge_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      have hc1 : r₁ = r₂ ∨ r₁ = r₂ + 1 := by
        rcases hm1 with h | h
        · exact Or.inl (hx_inj (by omega) (by omega) h)
        · exact Or.inr (hx_inj (by omega) (by omega) h)
      have hc2 : r₁ + 1 = r₂ ∨ r₁ + 1 = r₂ + 1 := by
        rcases hm2 with h | h
        · exact Or.inl (hx_inj (by omega) (by omega) h)
        · exact Or.inr (hx_inj (by omega) (by omega) h)
      omega
    · dsimp only [wChain]
      refine List.Nodup.map_on ?_ List.nodup_range
      intro k₁ hk₁ k₂ hk₂ hEq
      rw [List.mem_range] at hk₁ hk₂
      have h := hx_inj (by omega) (by omega) hEq
      omega
    · intro w hw
      dsimp only [wChain] at hw
      obtain ⟨k, hk_range, rfl⟩ := List.mem_map.mp hw
      rw [List.mem_range] at hk_range
      exact hx_not_VS (by omega) (by omega) (by omega)
    · intro t ht
      dsimp only [tChain] at ht
      obtain ⟨r, hr_range, rfl⟩ := List.mem_map.mp ht
      rw [List.mem_range] at hr_range
      obtain ⟨ht_mem, ht_set⟩ := hTetOf_spec (hx_edge r)
      refine ⟨ht_mem, ?_, ?_⟩
      · rw [ht_set]
        exact Finset.subset_union_left
      · have hy_sign : ∀ y ∈ zhTetFinset (tetOf {x r, x (r + 1)}) \ V_S, signB b y := by
          intro y hy
          rw [ht_set] at hy
          obtain ⟨hy_in, hy_not_VS⟩ := Finset.mem_sdiff.mp hy
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy_in
          rcases hy_in with (rfl | rfl) | (rfl | rfl)
          · exact absurd hu_hat_VS hy_not_VS
          · exact absurd hv_hat_VS hy_not_VS
          · have hr0 : r ≠ 0 := fun h0 => hy_not_VS (h0 ▸ hz_prev_VS)
            exact hSignFwd r (by omega) hr_range
          · have hr1_ne_p : r + 1 ≠ p := fun hp_eq => hy_not_VS (hp_eq ▸ hxp ▸ hz_next_VS)
            exact hSignFwd (r + 1) (by omega) (by omega)
        cases b
        · exact fun y hy => hy_sign y hy
        · exact fun y hy => hy_sign y hy
    · intro t ht_mem ht_sub ht_side
      have ht_sign : ∀ y ∈ zhTetFinset t \ V_S, signB b y := by
        cases b
        · exact ht_side
        · exact ht_side
      let e : Finset (Fin M.n) := zhTetFinset t \ {u_hat, v_hat}
      have he_Ec : e ∈ E_c :=
        List.mem_toFinset.mpr (List.mem_map_of_mem (hT_uv_mem.mpr ⟨ht_mem, ht_sub⟩))
      have ht_union : zhTetFinset t = {u_hat, v_hat} ∪ e :=
        (Finset.union_sdiff_of_subset ht_sub).symm
      have ht_eq_of : t = tetOf e := hTetOf_uniq ht_mem he_Ec ht_union
      obtain ⟨r, hrL, he_eq⟩ := hEc_exh e he_Ec
      have hr_lt_p : r < p := by
        by_contra h_ge
        have hp_le_r : p ≤ r := by omega
        rcases eq_or_lt_of_le hp_le_r with rfl | h_gt
        · have hxp1_not : x (p + 1) ∉ V_S := hx_not_VS (by omega) (by omega) (by omega)
          have hxp1_in_t : x (p + 1) ∈ zhTetFinset t \ V_S := by
            refine Finset.mem_sdiff.mpr ⟨?_, hxp1_not⟩
            rw [ht_union, he_eq]
            simp
          have hs1 : signB b (x (p + 1)) := ht_sign (x (p + 1)) hxp1_in_t
          have hs2 : signB (!b) (x (p + 1)) := hSignBwd (p + 1) (by omega) (by omega)
          cases b <;>
            simp only [signB, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hs1 hs2 <;>
            linarith
        · have hxr_not : x r ∉ V_S := hx_not_VS hrL (by omega) (by omega)
          have hxr_in_t : x r ∈ zhTetFinset t \ V_S := by
            refine Finset.mem_sdiff.mpr ⟨?_, hxr_not⟩
            rw [ht_union, he_eq]
            simp
          have hs1 : signB b (x r) := ht_sign (x r) hxr_in_t
          have hs2 : signB (!b) (x r) := hSignBwd r h_gt hrL
          cases b <;>
            simp only [signB, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hs1 hs2 <;>
            linarith
      rw [ht_eq_of, he_eq]
      exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr_lt_p, rfl⟩
    · intro h0 ht0
      refine ⟨f_prev, hf_prev_mem, hf_prev_dir, ?_⟩
      have ht0_eq : tChain[0]'ht0 = tetOf {x 0, x 1} := by
        dsimp only [tChain]
        rw [List.getElem_map, List.getElem_range]
      have hw0_eq : wChain[0]'h0 = x 1 := by
        dsimp only [wChain]
        rw [List.getElem_map, List.getElem_range]
      rw [ht0_eq, hw0_eq, (hTetOf_spec (hx_edge 0)).2, hx0, hg_prev_img]
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · intro k hk htk
      have htk_eq : tChain[k + 1]'htk = tetOf {x (k + 1), x (k + 2)} := by
        dsimp only [tChain]
        rw [List.getElem_map, List.getElem_range]
      have hwk_eq : wChain[k]'(Nat.lt_of_succ_lt hk) = x (k + 1) := by
        dsimp only [wChain]
        rw [List.getElem_map, List.getElem_range]
      have hwk1_eq : wChain[k + 1]'hk = x (k + 2) := by
        dsimp only [wChain]
        rw [List.getElem_map, List.getElem_range]
      rw [htk_eq, hwk_eq, hwk1_eq, (hTetOf_spec (hx_edge (k + 1))).2]
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, u_hat, v_hat]
      tauto
    · intro hL_w htL
      refine ⟨f_next, hf_next_mem, hf_next_dir, ?_⟩
      have htL_idx : wChain.length = p - 1 := hw_len
      have htp_lt : p - 1 < tChain.length := by rw [ht_len]; omega
      have htL_eq : tChain[wChain.length]'htL = tetOf {x (p - 1), x p} := by
        rw [hGetCongr tChain htL htp_lt htL_idx]
        dsimp only [tChain]
        rw [List.getElem_map, List.getElem_range, show p - 1 + 1 = p by omega]
      have hwp_lt : p - 2 < wChain.length := by rw [hw_len]; omega
      have hwL_eq : wChain[wChain.length - 1]'(Nat.sub_lt hL_w Nat.zero_lt_one) = x (p - 1) := by
        rw [hGetCongr wChain _ hwp_lt (by rw [hw_len]; omega)]
        dsimp only [wChain]
        rw [List.getElem_map, List.getElem_range, show p - 2 + 1 = p - 1 by omega]
      have he_pm1 : ({x (p - 1), x p} : Finset (Fin M.n)) ∈ E_c := by
        simpa only [show p - 1 + 1 = p by omega] using hx_edge (p - 1)
      rw [htL_eq, hwL_eq, (hTetOf_spec he_pm1).2, hxp, hg_next_img]
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto

  have hRev : ∀ (a c : Fin S.n) (b : Bool)
      (tc : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n)) (wc : List (Fin M.n)),
      IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S a c b tc wc →
      IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S c a b tc.reverse wc.reverse := by
    intro a c b tc wc hCh
    obtain ⟨hw1, htc_len, htc_nd, hwc_nd, hwc_off, htc_in, htc_exh, hFirst, hMid, hLast⟩ := hCh
    let m : ℕ := wc.length
    have hm1 : 1 ≤ m := hw1
    have htc_m : tc.length = m + 1 := htc_len
    refine ⟨?_, ?_, List.nodup_reverse.mpr htc_nd, List.nodup_reverse.mpr hwc_nd, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_reverse]
      exact hw1
    · rw [List.length_reverse, List.length_reverse]
      exact htc_len
    · intro w hw
      exact hwc_off w (List.mem_reverse.mp hw)
    · intro t ht
      obtain ⟨ht_mem, ht_sub, ht_side⟩ := htc_in t (List.mem_reverse.mp ht)
      refine ⟨ht_mem, ?_, ht_side⟩
      rwa [Finset.pair_comm]
    · intro t ht_mem ht_sub ht_side
      rw [List.mem_reverse]
      apply htc_exh t ht_mem _ ht_side
      rwa [Finset.pair_comm]
    · intro h0 ht0
      have hm_pos : 0 < m := by omega
      have htm_lt : m < tc.length := by rw [htc_m]; omega
      obtain ⟨f_next, hf_next_mem, hf_next_dir, hf_next_set⟩ := hLast hm_pos htm_lt
      refine ⟨f_next, hf_next_mem, hf_next_dir, ?_⟩
      have ht_rev0 : tc.reverse[0]'ht0 = tc[m]'htm_lt := by
        rw [List.getElem_reverse]
        exact hGetCongr tc _ htm_lt (by rw [htc_m]; omega)
      have hw_lt : m - 1 < wc.length := Nat.sub_lt hm_pos Nat.zero_lt_one
      have hw_rev0 : wc.reverse[0]'h0 = wc[m - 1]'hw_lt := by
        rw [List.getElem_reverse]
        exact hGetCongr wc _ hw_lt (by dsimp only [m]; omega)
      rw [ht_rev0, hw_rev0]
      exact hf_next_set
    · intro k hk htk
      have hk_w : k + 1 < wc.length := by rwa [List.length_reverse] at hk
      let j : ℕ := m - 2 - k
      have hj1_lt_w : j + 1 < wc.length := by dsimp only [j, m]; omega
      have hj1_lt_t : j + 1 < tc.length := by rw [htc_m]; dsimp only [j]; omega
      have hj_lt_w : j < wc.length := Nat.lt_of_succ_lt hj1_lt_w
      have ht_revk : tc.reverse[k + 1]'htk = tc[j + 1]'hj1_lt_t := by
        rw [List.getElem_reverse]
        exact hGetCongr tc _ hj1_lt_t (by rw [htc_m]; dsimp only [j]; omega)
      have hw_revk : wc.reverse[k]'(Nat.lt_of_succ_lt hk) = wc[j + 1]'hj1_lt_w := by
        rw [List.getElem_reverse]
        exact hGetCongr wc _ hj1_lt_w (by dsimp only [j, m]; omega)
      have hw_revk1 : wc.reverse[k + 1]'hk = wc[j]'hj_lt_w := by
        rw [List.getElem_reverse]
        exact hGetCongr wc _ hj_lt_w (by dsimp only [j, m]; omega)
      rw [ht_revk, hw_revk, hw_revk1, hMid j hj1_lt_w hj1_lt_t]
      ext y
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · intro hL_rev htL_rev
      have hm_pos : 0 < wc.length := by dsimp only [m] at hm1; omega
      have ht0_pos : 0 < tc.length := by rw [htc_m]; omega
      obtain ⟨f_prev, hf_prev_mem, hf_prev_dir, hf_prev_set⟩ := hFirst hm_pos ht0_pos
      refine ⟨f_prev, hf_prev_mem, hf_prev_dir, ?_⟩
      have ht_revL : tc.reverse[wc.reverse.length]'htL_rev = tc[0]'ht0_pos := by
        rw [List.getElem_reverse]
        exact hGetCongr tc _ ht0_pos (by rw [List.length_reverse, htc_m]; dsimp only [m]; omega)
      have hw_revL :
          wc.reverse[wc.reverse.length - 1]'(Nat.sub_lt hL_rev Nat.zero_lt_one) = wc[0]'hm_pos := by
        rw [List.getElem_reverse]
        exact hGetCongr wc _ hm_pos (by rw [List.length_reverse]; dsimp only [m] at hm1; omega)
      rw [ht_revL, hw_revL]
      exact hf_prev_set

  let rawPair : Fin S.n → Fin S.n → Bool →
      List (Fin M.n × Fin M.n × Fin M.n × Fin M.n) × List (Fin M.n) :=
    fun u v b =>
      if h : ∃ f ∈ S.tris, pbtcTriHasDirEdge f u v = true then
        let tc := Classical.choose (hExist u v h b)
        let wc := Classical.choose (Classical.choose_spec (hExist u v h b))
        (tc, wc)
      else ([], [])
  have hRawSpec : ∀ u v : Fin S.n, (∃ f ∈ S.tris, pbtcTriHasDirEdge f u v = true) → ∀ b : Bool,
      IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S u v b (rawPair u v b).1 (rawPair u v b).2 := by
    intro u v h b
    dsimp only [rawPair]
    rw [dif_pos h]
    exact Classical.choose_spec (Classical.choose_spec (hExist u v h b))

  let tChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n × Fin M.n × Fin M.n × Fin M.n) :=
    fun u v b => if u.val ≤ v.val then (rawPair u v b).1 else ((rawPair v u b).1).reverse
  let wChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n) :=
    fun u v b => if u.val ≤ v.val then (rawPair u v b).2 else ((rawPair v u b).2).reverse

  refine ⟨tChainOf, wChainOf, ?_⟩
  intro u v hDir b
  obtain ⟨hu_ne_v, f_prev, _, _, _, hf_prev_mem, hf_prev_dir, _⟩ := hSurfEdge u v hDir
  have hDir_vu : ∃ f ∈ S.tris, pbtcTriHasDirEdge f v u = true := ⟨f_prev, hf_prev_mem, hf_prev_dir⟩
  have huv_val : u.val ≠ v.val := fun h => hu_ne_v (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne huv_val with hlt | hgt
  · have hu_le : u.val ≤ v.val := le_of_lt hlt
    have hv_nle : ¬ (v.val ≤ u.val) := not_le_of_gt hlt
    have ht_uv : tChainOf u v b = (rawPair u v b).1 := if_pos hu_le
    have hw_uv : wChainOf u v b = (rawPair u v b).2 := if_pos hu_le
    have ht_vu : tChainOf v u b = ((rawPair u v b).1).reverse := if_neg hv_nle
    have hw_vu : wChainOf v u b = ((rawPair u v b).2).reverse := if_neg hv_nle
    rw [ht_uv, hw_uv, ht_vu, hw_vu]
    exact ⟨hRawSpec u v hDir b, rfl, rfl⟩
  · have hu_nle : ¬ (u.val ≤ v.val) := not_le_of_gt hgt
    have hv_le : v.val ≤ u.val := le_of_lt hgt
    have ht_uv : tChainOf u v b = ((rawPair v u b).1).reverse := if_neg hu_nle
    have hw_uv : wChainOf u v b = ((rawPair v u b).2).reverse := if_neg hu_nle
    have ht_vu : tChainOf v u b = (rawPair v u b).1 := if_pos hv_le
    have hw_vu : wChainOf v u b = (rawPair v u b).2 := if_pos hv_le
    rw [ht_uv, hw_uv, ht_vu, hw_vu]
    exact ⟨hRev v u b _ _ (hRawSpec v u hDir_vu b),
      (List.reverse_reverse _).symm, (List.reverse_reverse _).symm⟩


theorem cut2ep_lid_local_comb_and_links : ∀ (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
      (V_S : Finset (Fin M.n)) (u_hat : Fin M.n) (b : Bool),
      IsFC1CombMan3 M →
      u_hat ∈ V_S →
      (∀ f_b : Finset (Fin M.n), M.isBdryFace f_b → u_hat ∉ f_b) →
      (∀ t ∈ M.tets, ¬ (zhTetFinset t ⊆ V_S)) →
      (∃ t₀ ∈ M.tets, u_hat ∈ zhTetFinset t₀ ∧
        (if b then ∀ w ∈ zhTetFinset t₀ \ V_S, c₁ < h_ext w
         else ∀ w ∈ zhTetFinset t₀ \ V_S, h_ext w < c₁)) →
      (∀ t ∈ M.tets, u_hat ∈ zhTetFinset t →
        (∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁) ∨
        (∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w)) →
      let lidT := cut2epSphLidTris M c₁ h_ext V_S u_hat b
      let N_sd := cut2epSdCard M
      lidT ≠ [] ∧
      lidT.Nodup ∧
      (∀ f ∈ lidT, f.card = 3) ∧
      (∀ e ∈ surf2Edges N_sd lidT,
        (lidT.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (lidT.filter (fun f => decide (e ⊆ f))).length = 2) ∧
      (∀ v ∈ surf2Verts N_sd lidT,
        let lkEdges := (lidT.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges N_sd lidT, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges N_sd lidT, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) :=
by
  intro M c₁ h_ext V_S u_hat b hFC1 hu_VS hInt hNo4 hEx_t0 hPure
  dsimp only
  let lidT := cut2epSphLidTris M c₁ h_ext V_S u_hat b
  let N_sd := cut2epSdCard M
  let sdSimp : Fin N_sd → Finset (Fin M.n) := fun z => ((cut2epSdEquiv M).symm z).1
  have hInj_sd : Function.Injective sdSimp :=
    Subtype.val_injective.comp (cut2epSdEquiv M).symm.injective
  let sdIdx : ∀ s : Finset (Fin M.n), s ∈ cut2epSdSimps M → Fin N_sd :=
    fun s hs => cut2epSdEquiv M ⟨s, hs⟩
  have hSdSimp_idx : ∀ (s : Finset (Fin M.n)) (hs : s ∈ cut2epSdSimps M),
      sdSimp (sdIdx s hs) = s := by
    intro s hs
    dsimp only [sdSimp, sdIdx]
    rw [(cut2epSdEquiv M).symm_apply_apply]
  have hMemSdSimps : ∀ {s : Finset (Fin M.n)},
      s.Nonempty → (∃ t ∈ M.tets, s ⊆ zhTetFinset t) → s ∈ cut2epSdSimps M := by
    rintro s hs_ne ⟨t, ht, hsub⟩
    rw [cut2epSdSimps, Finset.mem_biUnion]
    exact ⟨t, List.mem_toFinset.mpr ht,
      Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hs_ne, Finset.mem_powerset.mpr hsub⟩⟩

  
  have hTetMapNodup : (M.tets.map zhTetFinset).Nodup := hFC1.2.1
  have hTetsNodup : M.tets.Nodup := List.Nodup.of_map zhTetFinset hTetMapNodup
  have hTetInj : ∀ {t₁ t₂}, t₁ ∈ M.tets → t₂ ∈ M.tets →
      zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
    fun ht₁ ht₂ heq => (List.nodup_map_iff_inj_on hTetsNodup).mp hTetMapNodup _ ht₁ _ ht₂ heq
  have hTetCard4 : ∀ {t}, t ∈ M.tets → (zhTetFinset t).card = 4 := fun ht => hFC1.2.2.1 _ ht

  have hNodupLen1 : ∀ {α : Type} [DecidableEq α] {L : List α} {a₀ : α},
      L.Nodup → (∀ a, a ∈ L ↔ a = a₀) → L.length = 1 := by
    intro α _ L a₀ hN hiff
    have hfin : L.toFinset = {a₀} := by
      ext a
      simp only [List.mem_toFinset, Finset.mem_singleton, hiff]
    have hcard := List.toFinset_card_of_nodup hN
    rw [hfin, Finset.card_singleton] at hcard
    exact hcard.symm

  have hNodupLen2 : ∀ {α : Type} [DecidableEq α] {L : List α} {a₁ a₂ : α},
      L.Nodup → a₁ ≠ a₂ → (∀ a, a ∈ L ↔ (a = a₁ ∨ a = a₂)) → L.length = 2 := by
    intro α _ L a₁ a₂ hN hne hiff
    have hfin : L.toFinset = {a₁, a₂} := by
      ext a
      simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, hiff]
    have hcard := List.toFinset_card_of_nodup hN
    rw [hfin, Finset.card_pair hne] at hcard
    exact hcard.symm

  have hTwoStarTets : ∀ (g : Finset (Fin M.n)),
      g.card = 3 → u_hat ∈ g → (∃ t ∈ M.tets, g ⊆ zhTetFinset t) →
      ∃ t₁ t₂, t₁ ≠ t₂ ∧ ∀ t', (t' ∈ M.tets ∧ g ⊆ zhTetFinset t') ↔ (t' = t₁ ∨ t' = t₂) := by
    intro g hg_card hu_g hex
    let L_g := M.tets.filter (fun t' => decide (g ⊆ zhTetFinset t'))
    have hlen12 : L_g.length = 1 ∨ L_g.length = 2 := hFC1.2.2.2.2.1 g hg_card hex
    have hlen_ne1 : L_g.length ≠ 1 := by
      intro h1
      exact hInt g ⟨hg_card, h1⟩ hu_g
    have hlen2 : L_g.length = 2 := hlen12.resolve_left hlen_ne1
    have hLN : L_g.Nodup := hTetsNodup.filter _
    have hcard2 : L_g.toFinset.card = 2 := by
      rw [List.toFinset_card_of_nodup hLN]
      exact hlen2
    obtain ⟨t₁, t₂, ht₁₂, hEqSet⟩ := Finset.card_eq_two.mp hcard2
    refine ⟨t₁, t₂, ht₁₂, fun t' => ?_⟩
    have hmem : t' ∈ L_g.toFinset ↔ t' ∈ ({t₁, t₂} : Finset _) := by rw [hEqSet]
    simpa only [L_g, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      Finset.mem_insert, Finset.mem_singleton] using hmem

  let sidePred : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → Prop := fun t =>
    if b then ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w
    else ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁

  have hSideSat : ∀ {t t' w}, sidePred t → w ∈ zhTetFinset t \ V_S →
      t' ∈ M.tets → u_hat ∈ zhTetFinset t' → w ∈ zhTetFinset t' → sidePred t' := by
    intro t t' w hside hw ht' hu_t' hw_t'
    have hw_not_VS : w ∉ V_S := (Finset.mem_sdiff.mp hw).2
    have hw' : w ∈ zhTetFinset t' \ V_S := Finset.mem_sdiff.mpr ⟨hw_t', hw_not_VS⟩
    rcases hPure t' ht' hu_t' with hlt | hgt
    · cases b
      · simpa [sidePred] using hlt
      · simp only [sidePred, ↓reduceIte] at hside
        exact absurd (hside w hw) (lt_asymm (hlt w hw'))
    · cases b
      · simp only [sidePred, Bool.false_eq_true, ↓reduceIte] at hside
        exact absurd (hside w hw) (lt_asymm (hgt w hw'))
      · simpa [sidePred] using hgt

  
  let ValidTriple : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → Fin M.n → Fin M.n → Prop :=
    fun t w x =>
      t ∈ M.tets ∧ u_hat ∈ zhTetFinset t ∧ sidePred t ∧
      w ∈ zhTetFinset t \ V_S ∧ x ∈ zhTetFinset t \ {u_hat, w}

  have hSimp1 : ∀ {t w x}, ValidTriple t w x → ({u_hat, w} : Finset (Fin M.n)) ∈ cut2epSdSimps M := by
    intro t w x hV
    refine hMemSdSimps ⟨u_hat, by simp⟩ ⟨t, hV.1, ?_⟩
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hV.2.1, (Finset.mem_sdiff.mp hV.2.2.2.1).1⟩

  have hSimp2 : ∀ {t w x}, ValidTriple t w x →
      ({u_hat, w, x} : Finset (Fin M.n)) ∈ cut2epSdSimps M := by
    intro t w x hV
    refine hMemSdSimps ⟨u_hat, by simp⟩ ⟨t, hV.1, ?_⟩
    rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hV.2.1, (Finset.mem_sdiff.mp hV.2.2.2.1).1, (Finset.mem_sdiff.mp hV.2.2.2.2).1⟩

  have hSimp3 : ∀ {t}, t ∈ M.tets → u_hat ∈ zhTetFinset t →
      zhTetFinset t ∈ cut2epSdSimps M := by
    intro t ht hu_t
    exact hMemSdSimps ⟨u_hat, hu_t⟩ ⟨t, ht, Finset.Subset.rfl⟩

  let mkTri : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (w x : Fin M.n),
      ValidTriple t w x → Finset (Fin N_sd) :=
    fun t w x hV =>
      {sdIdx {u_hat, w} (hSimp1 hV),
       sdIdx {u_hat, w, x} (hSimp2 hV),
       sdIdx (zhTetFinset t) (hSimp3 hV.1 hV.2.1)}

  have hMk1 : ∀ {t w x} (hV : ValidTriple t w x),
      sdIdx {u_hat, w} (hSimp1 hV) ∈ mkTri t w x hV := by
    intro _ _ _ _; simp [mkTri]

  have hMk2 : ∀ {t w x} (hV : ValidTriple t w x),
      sdIdx {u_hat, w, x} (hSimp2 hV) ∈ mkTri t w x hV := by
    intro _ _ _ _; simp [mkTri]

  have hMk3 : ∀ {t w x} (hV : ValidTriple t w x),
      sdIdx (zhTetFinset t) (hSimp3 hV.1 hV.2.1) ∈ mkTri t w x hV := by
    intro _ _ _ _; simp [mkTri]

  have hNe_uw : ∀ {t w x}, ValidTriple t w x → u_hat ≠ w := by
    intro t w x hV heq
    exact (Finset.mem_sdiff.mp hV.2.2.2.1).2 (heq ▸ hu_VS)

  have hNe_xu : ∀ {t w x}, ValidTriple t w x → x ≠ u_hat := by
    intro t w x hV heq
    exact (Finset.mem_sdiff.mp hV.2.2.2.2).2 (by simp [heq])

  have hNe_xw : ∀ {t w x}, ValidTriple t w x → x ≠ w := by
    intro t w x hV heq
    exact (Finset.mem_sdiff.mp hV.2.2.2.2).2 (by simp [heq])

  have hCard_uw : ∀ {t w x}, ValidTriple t w x → ({u_hat, w} : Finset (Fin M.n)).card = 2 :=
    fun hV => Finset.card_pair (hNe_uw hV)

  have hCard_uwx : ∀ {t w x}, ValidTriple t w x → ({u_hat, w, x} : Finset (Fin M.n)).card = 3 := by
    intro t w x hV
    rw [Finset.card_insert_of_notMem (by simp [hNe_uw hV, (hNe_xu hV).symm]),
      Finset.card_pair (hNe_xw hV).symm]

  have hMemLidT : ∀ f : Finset (Fin N_sd),
      f ∈ lidT ↔ ∃ t w x, ∃ hV : ValidTriple t w x, f = mkTri t w x hV := by
    intro f
    dsimp only [lidT, cut2epSphLidTris]
    rw [List.mem_dedup]
    constructor
    · intro hf
      rcases List.mem_flatMap.mp hf with ⟨t, ht_ub, hf_t⟩
      rcases List.mem_filter.mp ht_ub with ⟨ht_mem, ht_dec⟩
      have ht_pred : u_hat ∈ zhTetFinset t ∧ sidePred t := by
        simpa only [sidePred, decide_eq_true_eq] using ht_dec
      rcases List.mem_flatMap.mp hf_t with ⟨w, hw_flt, hf_w⟩
      have hw_mem : w ∈ zhTetFinset t \ V_S := by
        simpa only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] using hw_flt
      rcases List.mem_filterMap.mp hf_w with ⟨x, hx_flt, hx_opt⟩
      have hx_mem : x ∈ zhTetFinset t \ {u_hat, w} := by
        simpa only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] using hx_flt
      have hV : ValidTriple t w x := ⟨ht_mem, ht_pred.1, ht_pred.2, hw_mem, hx_mem⟩
      simp only [hSimp1 hV, hSimp2 hV, hSimp3 hV.1 hV.2.1, ↓reduceDIte] at hx_opt
      injection hx_opt with hEq
      exact ⟨t, w, x, hV, hEq.symm⟩
    · rintro ⟨t, w, x, hV, rfl⟩
      refine List.mem_flatMap.mpr ⟨t, ?_, ?_⟩
      · rw [List.mem_filter]
        refine ⟨hV.1, ?_⟩
        simpa only [sidePred, decide_eq_true_eq] using And.intro hV.2.1 hV.2.2.1
      · refine List.mem_flatMap.mpr ⟨w, ?_, ?_⟩
        · simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          exact hV.2.2.2.1
        · refine List.mem_filterMap.mpr ⟨x, ?_, ?_⟩
          · simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            exact hV.2.2.2.2
          · simp only [hSimp1 hV, hSimp2 hV, hSimp3 hV.1 hV.2.1, ↓reduceDIte]
            rfl

  have hMkTri_vert_cards : ∀ {t w x} (hV : ValidTriple t w x) {z : Fin N_sd},
      z ∈ mkTri t w x hV →
      ((sdSimp z).card = 2 ∧ sdSimp z = {u_hat, w}) ∨
      ((sdSimp z).card = 3 ∧ sdSimp z = {u_hat, w, x}) ∨
      ((sdSimp z).card = 4 ∧ sdSimp z = zhTetFinset t) := by
    intro t w x hV z hz
    dsimp only [mkTri] at hz
    rcases Finset.mem_insert.mp hz with rfl | hz23
    · left
      rw [hSdSimp_idx]
      exact ⟨hCard_uw hV, rfl⟩
    · rcases Finset.mem_insert.mp hz23 with rfl | hz3
      · right; left
        rw [hSdSimp_idx]
        exact ⟨hCard_uwx hV, rfl⟩
      · right; right
        rw [Finset.mem_singleton.mp hz3, hSdSimp_idx]
        exact ⟨hTetCard4 hV.1, rfl⟩

  have hMkTri_c2 : ∀ {t w x} (hV : ValidTriple t w x) {z : Fin N_sd},
      z ∈ mkTri t w x hV → (sdSimp z).card = 2 → sdSimp z = {u_hat, w} := by
    intro t w x hV z hz hc
    rcases hMkTri_vert_cards hV hz with ⟨_, h⟩ | ⟨hc3, _⟩ | ⟨hc4, _⟩
    · exact h
    · omega
    · omega

  have hMkTri_c3 : ∀ {t w x} (hV : ValidTriple t w x) {z : Fin N_sd},
      z ∈ mkTri t w x hV → (sdSimp z).card = 3 → sdSimp z = {u_hat, w, x} := by
    intro t w x hV z hz hc
    rcases hMkTri_vert_cards hV hz with ⟨hc2, _⟩ | ⟨_, h⟩ | ⟨hc4, _⟩
    · omega
    · exact h
    · omega

  have hMkTri_c4 : ∀ {t w x} (hV : ValidTriple t w x) {z : Fin N_sd},
      z ∈ mkTri t w x hV → (sdSimp z).card = 4 → sdSimp z = zhTetFinset t := by
    intro t w x hV z hz hc
    rcases hMkTri_vert_cards hV hz with ⟨hc2, _⟩ | ⟨hc3, _⟩ | ⟨_, h⟩
    · omega
    · omega
    · exact h

  have hMkTri_inj : ∀ {t w x t' w' x'} (hV : ValidTriple t w x) (hV' : ValidTriple t' w' x'),
      mkTri t w x hV = mkTri t' w' x' hV' → t = t' ∧ w = w' ∧ x = x' := by
    intro t w x t' w' x' hV hV' hEq
    let j₁ := sdIdx {u_hat, w} (hSimp1 hV)
    let j₂ := sdIdx {u_hat, w, x} (hSimp2 hV)
    let j₃ := sdIdx (zhTetFinset t) (hSimp3 hV.1 hV.2.1)
    have hj₁_in : j₁ ∈ mkTri t' w' x' hV' := by rw [← hEq]; simp [mkTri, j₁]
    have hj₂_in : j₂ ∈ mkTri t' w' x' hV' := by rw [← hEq]; simp [mkTri, j₂]
    have hj₃_in : j₃ ∈ mkTri t' w' x' hV' := by rw [← hEq]; simp [mkTri, j₃]
    have hs₁ : ({u_hat, w} : Finset (Fin M.n)) = {u_hat, w'} := by
      have hc : (sdSimp j₁).card = 2 := by rw [hSdSimp_idx]; exact hCard_uw hV
      simpa only [j₁, hSdSimp_idx] using hMkTri_c2 hV' hj₁_in hc
    have hw_eq : w = w' := by
      have hw_mem : w ∈ ({u_hat, w'} : Finset (Fin M.n)) := by rw [← hs₁]; simp
      rcases Finset.mem_insert.mp hw_mem with rfl | hw'
      · exact absurd rfl (hNe_uw hV)
      · exact Finset.mem_singleton.mp hw'
    have hs₂ : ({u_hat, w, x} : Finset (Fin M.n)) = {u_hat, w', x'} := by
      have hc : (sdSimp j₂).card = 3 := by rw [hSdSimp_idx]; exact hCard_uwx hV
      simpa only [j₂, hSdSimp_idx] using hMkTri_c3 hV' hj₂_in hc
    have hx_eq : x = x' := by
      rw [← hw_eq] at hs₂
      have hx_mem : x ∈ ({u_hat, w, x'} : Finset (Fin M.n)) := by rw [← hs₂]; simp
      rcases Finset.mem_insert.mp hx_mem with rfl | hwx'
      · exact absurd rfl (hNe_xu hV)
      · rcases Finset.mem_insert.mp hwx' with rfl | hx'
        · exact absurd rfl (hNe_xw hV)
        · exact Finset.mem_singleton.mp hx'
    have hs₃ : zhTetFinset t = zhTetFinset t' := by
      have hc : (sdSimp j₃).card = 4 := by rw [hSdSimp_idx]; exact hTetCard4 hV.1
      simpa only [j₃, hSdSimp_idx] using hMkTri_c4 hV' hj₃_in hc
    exact ⟨hTetInj hV.1 hV'.1 hs₃, hw_eq, hx_eq⟩

  
  have hLidNeNil : lidT ≠ [] := by
    obtain ⟨t₀, ht₀, hu_t₀, hside₀⟩ := hEx_t0
    obtain ⟨w₀, hw₀⟩ := Finset.sdiff_nonempty.mpr (hNo4 t₀ ht₀)
    have hNotSub2 : ¬ (zhTetFinset t₀ ⊆ ({u_hat, w₀} : Finset (Fin M.n))) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      have hc4 := hTetCard4 ht₀
      have hc2 : ({u_hat, w₀} : Finset (Fin M.n)).card ≤ 2 := by
        calc ({u_hat, w₀} : Finset (Fin M.n)).card
            ≤ ({w₀} : Finset (Fin M.n)).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp
      omega
    obtain ⟨x₀, hx₀⟩ := Finset.sdiff_nonempty.mpr hNotSub2
    have hV₀ : ValidTriple t₀ w₀ x₀ := ⟨ht₀, hu_t₀, hside₀, hw₀, hx₀⟩
    exact List.ne_nil_of_mem ((hMemLidT (mkTri t₀ w₀ x₀ hV₀)).mpr ⟨t₀, w₀, x₀, hV₀, rfl⟩)

  
  have hLidNodup : lidT.Nodup := List.nodup_dedup _

  
  have hLidCard3 : ∀ f ∈ lidT, f.card = 3 := by
    intro f hf
    obtain ⟨t, w, x, hV, rfl⟩ := (hMemLidT f).mp hf
    let j₁ := sdIdx {u_hat, w} (hSimp1 hV)
    let j₂ := sdIdx {u_hat, w, x} (hSimp2 hV)
    let j₃ := sdIdx (zhTetFinset t) (hSimp3 hV.1 hV.2.1)
    have hc1 : (sdSimp j₁).card = 2 := by rw [hSdSimp_idx]; exact hCard_uw hV
    have hc2 : (sdSimp j₂).card = 3 := by rw [hSdSimp_idx]; exact hCard_uwx hV
    have hc3 : (sdSimp j₃).card = 4 := by rw [hSdSimp_idx]; exact hTetCard4 hV.1
    have h12 : j₁ ≠ j₂ := fun h => by rw [h] at hc1; omega
    have h13 : j₁ ≠ j₃ := fun h => by rw [h] at hc1; omega
    have h23 : j₂ ≠ j₃ := fun h => by rw [h] at hc2; omega
    change ({j₁, j₂, j₃} : Finset (Fin N_sd)).card = 3
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

  
  have hLen24 : ∀ {t w x} (hV : ValidTriple t w x),
      (lidT.filter (fun f' => decide (({sdIdx {u_hat, w} (hSimp1 hV),
        sdIdx (zhTetFinset t) (hSimp3 hV.1 hV.2.1)} : Finset (Fin N_sd)) ⊆ f'))).length = 2 := by
    intro t w x hV
    let j₁ := sdIdx {u_hat, w} (hSimp1 hV)
    let j₃ := sdIdx (zhTetFinset t) (hSimp3 hV.1 hV.2.1)
    have hsub_uw : ({u_hat, w} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hV.2.1, (Finset.mem_sdiff.mp hV.2.2.2.1).1⟩
    have hcard_rem : (zhTetFinset t \ {u_hat, w}).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub_uw, hTetCard4 hV.1, hCard_uw hV]
    obtain ⟨x₁, x₂, hx₁₂, hRemEq⟩ := Finset.card_eq_two.mp hcard_rem
    have hx₁ : x₁ ∈ zhTetFinset t \ {u_hat, w} := by rw [hRemEq]; simp
    have hx₂ : x₂ ∈ zhTetFinset t \ {u_hat, w} := by rw [hRemEq]; simp
    have hV₁ : ValidTriple t w x₁ := ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hx₁⟩
    have hV₂ : ValidTriple t w x₂ := ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hx₂⟩
    have hne_f : mkTri t w x₁ hV₁ ≠ mkTri t w x₂ hV₂ :=
      fun heq => hx₁₂ (hMkTri_inj hV₁ hV₂ heq).2.2
    refine hNodupLen2 (hLidNodup.filter _) hne_f (fun f' => ?_)
    rw [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hf', hsub⟩
      obtain ⟨t', w', x', hV', rfl⟩ := (hMemLidT f').mp hf'
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
      have hs₁ : ({u_hat, w} : Finset (Fin M.n)) = {u_hat, w'} := by
        have hc : (sdSimp j₁).card = 2 := by rw [hSdSimp_idx]; exact hCard_uw hV
        simpa only [j₁, hSdSimp_idx] using hMkTri_c2 hV' hsub.1 hc
      have hw_eq : w' = w := by
        have hm : w' ∈ ({u_hat, w} : Finset (Fin M.n)) := by rw [hs₁]; simp
        rcases Finset.mem_insert.mp hm with rfl | hw''
        · exact absurd rfl (hNe_uw hV')
        · exact Finset.mem_singleton.mp hw''
      have hs₃ : zhTetFinset t = zhTetFinset t' := by
        have hc : (sdSimp j₃).card = 4 := by rw [hSdSimp_idx]; exact hTetCard4 hV.1
        simpa only [j₃, hSdSimp_idx] using hMkTri_c4 hV' hsub.2 hc
      have ht_eq : t' = t := hTetInj hV'.1 hV.1 hs₃.symm
      subst ht_eq; subst hw_eq
      have hx'_mem : x' ∈ ({x₁, x₂} : Finset (Fin M.n)) := by rw [← hRemEq]; exact hV'.2.2.2.2
      rcases Finset.mem_insert.mp hx'_mem with rfl | hx'2
      · left; rfl
      · obtain rfl := Finset.mem_singleton.mp hx'2
        right; rfl
    · rintro (rfl | rfl)
      · refine ⟨(hMemLidT _).mpr ⟨t, w, x₁, hV₁, rfl⟩, ?_⟩
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨by simp [mkTri], by simp [mkTri]⟩
      · refine ⟨(hMemLidT _).mpr ⟨t, w, x₂, hV₂, rfl⟩, ?_⟩
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨by simp [mkTri], by simp [mkTri]⟩

  have hLen23 : ∀ {t w x} (hV : ValidTriple t w x),
      (lidT.filter (fun f' => decide (({sdIdx {u_hat, w} (hSimp1 hV),
        sdIdx {u_hat, w, x} (hSimp2 hV)} : Finset (Fin N_sd)) ⊆ f'))).length = 2 := by
    intro t w x hV
    let j₁ := sdIdx {u_hat, w} (hSimp1 hV)
    let j₂ := sdIdx {u_hat, w, x} (hSimp2 hV)
    let g : Finset (Fin M.n) := {u_hat, w, x}
    have hg_sub : g ⊆ zhTetFinset t := by
      rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hV.2.1, (Finset.mem_sdiff.mp hV.2.2.2.1).1, (Finset.mem_sdiff.mp hV.2.2.2.2).1⟩
    obtain ⟨t₁, t₂, ht₁₂, hTetsEq⟩ :=
      hTwoStarTets g (hCard_uwx hV) (by simp [g]) ⟨t, hV.1, hg_sub⟩
    have ht₁ : t₁ ∈ M.tets ∧ g ⊆ zhTetFinset t₁ := (hTetsEq t₁).mpr (Or.inl rfl)
    have ht₂ : t₂ ∈ M.tets ∧ g ⊆ zhTetFinset t₂ := (hTetsEq t₂).mpr (Or.inr rfl)
    have hV₁ : ValidTriple t₁ w x := by
      have hu₁ : u_hat ∈ zhTetFinset t₁ := ht₁.2 (by simp [g])
      have hw₁_in : w ∈ zhTetFinset t₁ := ht₁.2 (by simp [g])
      have hx₁_in : x ∈ zhTetFinset t₁ := ht₁.2 (by simp [g])
      exact ⟨ht₁.1, hu₁, hSideSat hV.2.2.1 hV.2.2.2.1 ht₁.1 hu₁ hw₁_in,
        Finset.mem_sdiff.mpr ⟨hw₁_in, (Finset.mem_sdiff.mp hV.2.2.2.1).2⟩,
        Finset.mem_sdiff.mpr ⟨hx₁_in, (Finset.mem_sdiff.mp hV.2.2.2.2).2⟩⟩
    have hV₂ : ValidTriple t₂ w x := by
      have hu₂ : u_hat ∈ zhTetFinset t₂ := ht₂.2 (by simp [g])
      have hw₂_in : w ∈ zhTetFinset t₂ := ht₂.2 (by simp [g])
      have hx₂_in : x ∈ zhTetFinset t₂ := ht₂.2 (by simp [g])
      exact ⟨ht₂.1, hu₂, hSideSat hV.2.2.1 hV.2.2.2.1 ht₂.1 hu₂ hw₂_in,
        Finset.mem_sdiff.mpr ⟨hw₂_in, (Finset.mem_sdiff.mp hV.2.2.2.1).2⟩,
        Finset.mem_sdiff.mpr ⟨hx₂_in, (Finset.mem_sdiff.mp hV.2.2.2.2).2⟩⟩
    have hne_f : mkTri t₁ w x hV₁ ≠ mkTri t₂ w x hV₂ :=
      fun heq => ht₁₂ (hMkTri_inj hV₁ hV₂ heq).1
    refine hNodupLen2 (hLidNodup.filter _) hne_f (fun f' => ?_)
    rw [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hf', hsub⟩
      obtain ⟨t', w', x', hV', rfl⟩ := (hMemLidT f').mp hf'
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
      have hs₁ : ({u_hat, w} : Finset (Fin M.n)) = {u_hat, w'} := by
        have hc : (sdSimp j₁).card = 2 := by rw [hSdSimp_idx]; exact hCard_uw hV
        simpa only [j₁, hSdSimp_idx] using hMkTri_c2 hV' hsub.1 hc
      have hw_eq : w' = w := by
        have hm : w' ∈ ({u_hat, w} : Finset (Fin M.n)) := by rw [hs₁]; simp
        rcases Finset.mem_insert.mp hm with rfl | hw''
        · exact absurd rfl (hNe_uw hV')
        · exact Finset.mem_singleton.mp hw''
      have hs₂ : ({u_hat, w, x} : Finset (Fin M.n)) = {u_hat, w', x'} := by
        have hc : (sdSimp j₂).card = 3 := by rw [hSdSimp_idx]; exact hCard_uwx hV
        simpa only [j₂, hSdSimp_idx] using hMkTri_c3 hV' hsub.2 hc
      have hx_eq : x' = x := by
        rw [hw_eq] at hs₂
        have hm : x' ∈ ({u_hat, w, x} : Finset (Fin M.n)) := by rw [hs₂]; simp
        rcases Finset.mem_insert.mp hm with rfl | hwx
        · exact absurd rfl (hNe_xu hV')
        · rcases Finset.mem_insert.mp hwx with hxw | hx''
          · exact absurd (hxw.trans hw_eq.symm) (hNe_xw hV')
          · exact Finset.mem_singleton.mp hx''
      subst hw_eq; subst hx_eq
      have hg_sub' : g ⊆ zhTetFinset t' := by
        rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hV'.2.1, (Finset.mem_sdiff.mp hV'.2.2.2.1).1, (Finset.mem_sdiff.mp hV'.2.2.2.2).1⟩
      rcases (hTetsEq t').mp ⟨hV'.1, hg_sub'⟩ with rfl | rfl
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · refine ⟨(hMemLidT _).mpr ⟨t₁, w, x, hV₁, rfl⟩, ?_⟩
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨by simp [mkTri], by simp [mkTri]⟩
      · refine ⟨(hMemLidT _).mpr ⟨t₂, w, x, hV₂, rfl⟩, ?_⟩
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨by simp [mkTri], by simp [mkTri]⟩

  have hLen34_in : ∀ {t w x} (hV : ValidTriple t w x), x ∈ V_S →
      (lidT.filter (fun f' => decide (({sdIdx {u_hat, w, x} (hSimp2 hV),
        sdIdx (zhTetFinset t) (hSimp3 hV.1 hV.2.1)} : Finset (Fin N_sd)) ⊆ f'))).length = 1 := by
    intro t w x hV hx_VS
    let j₂ := sdIdx {u_hat, w, x} (hSimp2 hV)
    let j₃ := sdIdx (zhTetFinset t) (hSimp3 hV.1 hV.2.1)
    refine @hNodupLen1 _ _ _ (mkTri t w x hV) (hLidNodup.filter _) (fun f' => ?_)
    rw [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hf', hsub⟩
      obtain ⟨t', w', x', hV', rfl⟩ := (hMemLidT f').mp hf'
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
      have hs₃ : zhTetFinset t = zhTetFinset t' := by
        have hc : (sdSimp j₃).card = 4 := by rw [hSdSimp_idx]; exact hTetCard4 hV.1
        simpa only [j₃, hSdSimp_idx] using hMkTri_c4 hV' hsub.2 hc
      have ht_eq : t' = t := hTetInj hV'.1 hV.1 hs₃.symm
      have hs₂ : ({u_hat, w, x} : Finset (Fin M.n)) = {u_hat, w', x'} := by
        have hc : (sdSimp j₂).card = 3 := by rw [hSdSimp_idx]; exact hCard_uwx hV
        simpa only [j₂, hSdSimp_idx] using hMkTri_c3 hV' hsub.1 hc
      have hw_eq : w' = w := by
        have hm : w' ∈ ({u_hat, w, x} : Finset (Fin M.n)) := by rw [hs₂]; simp
        rcases Finset.mem_insert.mp hm with rfl | hwx
        · exact absurd rfl (hNe_uw hV')
        · rcases Finset.mem_insert.mp hwx with rfl | hx_eq_w'
          · rfl
          · exfalso
            rw [Finset.mem_singleton.mp hx_eq_w'] at hV'
            exact (Finset.mem_sdiff.mp hV'.2.2.2.1).2 hx_VS
      have hx_eq : x' = x := by
        rw [hw_eq] at hs₂
        have hm : x' ∈ ({u_hat, w, x} : Finset (Fin M.n)) := by rw [hs₂]; simp
        rcases Finset.mem_insert.mp hm with rfl | hwx
        · exact absurd rfl (hNe_xu hV')
        · rcases Finset.mem_insert.mp hwx with hxw | hx''
          · exact absurd (hxw.trans hw_eq.symm) (hNe_xw hV')
          · exact Finset.mem_singleton.mp hx''
      subst ht_eq; subst hw_eq; subst hx_eq
      rfl
    · rintro rfl
      refine ⟨(hMemLidT _).mpr ⟨t, w, x, hV, rfl⟩, ?_⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨by simp [mkTri], by simp [mkTri]⟩

  have hLen34_out : ∀ {t w x} (hV : ValidTriple t w x), x ∉ V_S →
      (lidT.filter (fun f' => decide (({sdIdx {u_hat, w, x} (hSimp2 hV),
        sdIdx (zhTetFinset t) (hSimp3 hV.1 hV.2.1)} : Finset (Fin N_sd)) ⊆ f'))).length = 2 := by
    intro t w x hV hx_not_VS
    let j₂ := sdIdx {u_hat, w, x} (hSimp2 hV)
    let j₃ := sdIdx (zhTetFinset t) (hSimp3 hV.1 hV.2.1)
    have hV_sw : ValidTriple t x w := by
      refine ⟨hV.1, hV.2.1, hV.2.2.1,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hV.2.2.2.2).1, hx_not_VS⟩,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hV.2.2.2.1).1, ?_⟩⟩
      simp [(hNe_uw hV).symm, (hNe_xw hV).symm]
    have hne_f : mkTri t w x hV ≠ mkTri t x w hV_sw :=
      fun heq => (hNe_xw hV) (hMkTri_inj hV hV_sw heq).2.1.symm
    have hSetSwap : ({u_hat, x, w} : Finset (Fin M.n)) = {u_hat, w, x} := by
      ext z; simp; tauto
    have hj₂_sw : sdIdx {u_hat, x, w} (hSimp2 hV_sw) = j₂ := by
      apply hInj_sd
      rw [hSdSimp_idx, hSdSimp_idx, hSetSwap]
    refine hNodupLen2 (hLidNodup.filter _) hne_f (fun f' => ?_)
    rw [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hf', hsub⟩
      obtain ⟨t', w', x', hV', rfl⟩ := (hMemLidT f').mp hf'
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
      have hs₃ : zhTetFinset t = zhTetFinset t' := by
        have hc : (sdSimp j₃).card = 4 := by rw [hSdSimp_idx]; exact hTetCard4 hV.1
        simpa only [j₃, hSdSimp_idx] using hMkTri_c4 hV' hsub.2 hc
      have ht_eq : t' = t := hTetInj hV'.1 hV.1 hs₃.symm
      have hs₂ : ({u_hat, w, x} : Finset (Fin M.n)) = {u_hat, w', x'} := by
        have hc : (sdSimp j₂).card = 3 := by rw [hSdSimp_idx]; exact hCard_uwx hV
        simpa only [j₂, hSdSimp_idx] using hMkTri_c3 hV' hsub.1 hc
      subst ht_eq
      have hm_w : w' ∈ ({u_hat, w, x} : Finset (Fin M.n)) := by rw [hs₂]; simp
      rcases Finset.mem_insert.mp hm_w with hw_u | hwx
      · exact absurd hw_u.symm (hNe_uw hV')
      · rcases Finset.mem_insert.mp hwx with hw_eq | hx_eq
        · subst hw_eq
          have hm_x : x' ∈ ({u_hat, w', x} : Finset (Fin M.n)) := by rw [hs₂]; simp
          rcases Finset.mem_insert.mp hm_x with hx_u | hwx2
          · exact absurd hx_u (hNe_xu hV')
          · rcases Finset.mem_insert.mp hwx2 with hx_w | hx_eq2
            · exact absurd hx_w (hNe_xw hV')
            · obtain rfl := Finset.mem_singleton.mp hx_eq2
              left; rfl
        · have hw'_eq : w' = x := Finset.mem_singleton.mp hx_eq
          subst hw'_eq
          have hm_x : x' ∈ ({u_hat, w, w'} : Finset (Fin M.n)) := by rw [hs₂]; simp
          rcases Finset.mem_insert.mp hm_x with hx_u | hwx2
          · exact absurd hx_u (hNe_xu hV')
          · rcases Finset.mem_insert.mp hwx2 with hx_w | hx_eq2
            · subst hx_w
              right; rfl
            · exact absurd (Finset.mem_singleton.mp hx_eq2) (hNe_xw hV')
    · rintro (rfl | rfl)
      · refine ⟨(hMemLidT _).mpr ⟨t, w, x, hV, rfl⟩, ?_⟩
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨by simp [mkTri], by simp [mkTri]⟩
      · refine ⟨(hMemLidT _).mpr ⟨t, x, w, hV_sw, rfl⟩, ?_⟩
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        refine ⟨?_, hMk3 hV_sw⟩
        show j₂ ∈ mkTri t x w hV_sw
        rw [← hj₂_sw]
        exact hMk2 hV_sw

  
  have hSubPairCases : ∀ {j₁ j₂ j₃ : Fin N_sd} {e : Finset (Fin N_sd)},
      e.card = 2 → e ⊆ ({j₁, j₂, j₃} : Finset (Fin N_sd)) →
      e = {j₁, j₂} ∨ e = {j₁, j₃} ∨ e = {j₂, j₃} := by
    intro j₁ j₂ j₃ e hcard hsub
    obtain ⟨z₁, z₂, hz₁₂, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
    rcases hsub with ⟨hz₁, hz₂⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    rcases hz₁ with rfl | rfl | rfl <;> rcases hz₂ with rfl | rfl | rfl
    · exact absurd rfl hz₁₂
    · left; rfl
    · right; left; rfl
    · left; exact Finset.pair_comm _ _
    · exact absurd rfl hz₁₂
    · right; right; rfl
    · right; left; exact Finset.pair_comm _ _
    · right; right; exact Finset.pair_comm _ _
    · exact absurd rfl hz₁₂

  have hEdgeMult : ∀ e ∈ surf2Edges N_sd lidT,
      (lidT.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (lidT.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨he_card, f, hf_mem, he_sub⟩
    obtain ⟨t, w, x, hV, rfl⟩ := (hMemLidT f).mp hf_mem
    rcases hSubPairCases he_card he_sub with rfl | rfl | rfl
    · right; exact hLen23 hV
    · right; exact hLen24 hV
    · by_cases hx_VS : x ∈ V_S
      · left; exact hLen34_in hV hx_VS
      · right; exact hLen34_out hV hx_VS

  have hMemBdryEdges : ∀ e : Finset (Fin N_sd),
      e ∈ surf2BdryEdges N_sd lidT ↔
        ∃ t w v_hat, ∃ hV : ValidTriple t w v_hat,
          v_hat ∈ V_S ∧
          e = {sdIdx {u_hat, w, v_hat} (hSimp2 hV),
               sdIdx (zhTetFinset t) (hSimp3 hV.1 hV.2.1)} := by
    intro e
    rw [surf2BdryEdges, Finset.mem_filter]
    constructor
    · rintro ⟨he_edges, hlen1⟩
      rcases (Finset.mem_filter.mp he_edges).2 with ⟨he_card, f, hf_mem, he_sub⟩
      obtain ⟨t, w, x, hV, rfl⟩ := (hMemLidT f).mp hf_mem
      rcases hSubPairCases he_card he_sub with rfl | rfl | rfl
      · rw [hLen23 hV] at hlen1; omega
      · rw [hLen24 hV] at hlen1; omega
      · by_cases hx_VS : x ∈ V_S
        · exact ⟨t, w, x, hV, hx_VS, rfl⟩
        · rw [hLen34_out hV hx_VS] at hlen1; omega
    · rintro ⟨t, w, v_hat, hV, hv_VS, rfl⟩
      let j₂ := sdIdx {u_hat, w, v_hat} (hSimp2 hV)
      let j₃ := sdIdx (zhTetFinset t) (hSimp3 hV.1 hV.2.1)
      have hj₂₃ : j₂ ≠ j₃ := by
        intro h
        have hc2 : (sdSimp j₂).card = 3 := by rw [hSdSimp_idx]; exact hCard_uwx hV
        have hc3 : (sdSimp j₃).card = 4 := by rw [hSdSimp_idx]; exact hTetCard4 hV.1
        rw [h] at hc2
        omega
      refine ⟨?_, hLen34_in hV hv_VS⟩
      rw [surf2Edges, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.card_pair hj₂₃, mkTri t w v_hat hV,
        (hMemLidT _).mpr ⟨t, w, v_hat, hV, rfl⟩, ?_⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨by simp [mkTri], by simp [mkTri]⟩

  
  refine ⟨hLidNeNil, hLidNodup, hLidCard3, hEdgeMult, ?_⟩
  intro v hv
  let lkEdges := (lidT.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
  let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)

  
  have hDegEqMult : ∀ {u : Fin N_sd}, u ≠ v →
      (lkEdges.filter (fun s => decide (u ∈ s))).length =
      (lidT.filter (fun f => decide (({v, u} : Finset (Fin N_sd)) ⊆ f))).length := by
    intro u huv
    dsimp only [lkEdges]
    rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1
    refine List.filter_congr (fun f _ => ?_)
    have hiff : (u ∈ f \ {v} ∧ v ∈ f) ↔ ({v, u} : Finset (Fin N_sd)) ⊆ f := by
      rw [Finset.mem_sdiff, Finset.mem_singleton,
        Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, huv⟩, h.1⟩⟩
    dsimp only [Function.comp_apply]
    rw [← Bool.decide_and, decide_eq_decide]
    exact hiff

  have hMemLkVerts : ∀ u : Fin N_sd,
      u ∈ lkVerts ↔ ({v, u} : Finset (Fin N_sd)) ∈ surf2Edges N_sd lidT := by
    intro u
    simp only [lkVerts, lkEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨s, ⟨f, ⟨hf, hvf⟩, rfl⟩, hus⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hus
      refine ⟨Finset.card_pair (Ne.symm hus.2), f, hf, ?_⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hvf, hus.1⟩
    · rintro ⟨hcard2, f, hf, hsub⟩
      have hvu : v ≠ u := by
        intro heq
        simp [heq] at hcard2
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
      exact ⟨f \ {v}, ⟨f, ⟨hf, hsub.1⟩, rfl⟩,
        Finset.mem_sdiff.mpr ⟨hsub.2, Finset.notMem_singleton.mpr hvu.symm⟩⟩

  have hLkDeg12 : ∀ u ∈ lkVerts,
      (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
      (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro u hu
    have he := (hMemLkVerts u).mp hu
    have hcard2 := ((Finset.mem_filter.mp he).2).1
    have huv : u ≠ v := by
      intro heq
      simp [heq] at hcard2
    rw [hDegEqMult huv]
    exact hEdgeMult _ he

  have hMemDeg1Iff : ∀ u : Fin N_sd,
      u ∈ lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) ↔
        ({v, u} : Finset (Fin N_sd)) ∈ surf2BdryEdges N_sd lidT := by
    intro u
    rw [Finset.mem_filter]
    rw [hMemLkVerts u, surf2BdryEdges, Finset.mem_filter]
    constructor
    · rintro ⟨he, hdeg1⟩
      have hcard2 := ((Finset.mem_filter.mp he).2).1
      have huv : u ≠ v := by
        intro heq
        simp [heq] at hcard2
      rw [hDegEqMult huv] at hdeg1
      exact ⟨he, hdeg1⟩
    · rintro ⟨he, hlen1⟩
      have hcard2 := ((Finset.mem_filter.mp he).2).1
      have huv : u ≠ v := by
        intro heq
        simp [heq] at hcard2
      rw [← hDegEqMult huv] at hlen1
      exact ⟨he, hlen1⟩

  
  have hIntDeg2 : (¬ ∃ e ∈ surf2BdryEdges N_sd lidT, v ∈ e) →
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro hNotBdry u hu
    rcases hLkDeg12 u hu with h1 | h2
    · exfalso
      have hb : ({v, u} : Finset (Fin N_sd)) ∈ surf2BdryEdges N_sd lidT :=
        (hMemDeg1Iff u).mp (Finset.mem_filter.mpr ⟨hu, h1⟩)
      exact hNotBdry ⟨{v, u}, hb, by simp⟩
    · exact h2

  
  have hBdryDeg : (∃ e ∈ surf2BdryEdges N_sd lidT, v ∈ e) →
      (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    rintro ⟨e₀, he₀, hv_e₀⟩
    refine ⟨?_, hLkDeg12⟩
    let B_v := lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)
    change B_v.card = 2
    obtain ⟨t₀, w₀, v_hat₀, hV₀, hv₀_VS, rfl⟩ := (hMemBdryEdges e₀).mp he₀
    rcases Finset.mem_insert.mp hv_e₀ with rfl | hv_tet
    · 
      let g : Finset (Fin M.n) := {u_hat, w₀, v_hat₀}
      have hg_sub : g ⊆ zhTetFinset t₀ := by
        rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hV₀.2.1, (Finset.mem_sdiff.mp hV₀.2.2.2.1).1, (Finset.mem_sdiff.mp hV₀.2.2.2.2).1⟩
      obtain ⟨t₁, t₂, ht₁₂, hTetsEq⟩ :=
        hTwoStarTets g (hCard_uwx hV₀) (by simp [g]) ⟨t₀, hV₀.1, hg_sub⟩
      have ht₁ : t₁ ∈ M.tets ∧ g ⊆ zhTetFinset t₁ := (hTetsEq t₁).mpr (Or.inl rfl)
      have ht₂ : t₂ ∈ M.tets ∧ g ⊆ zhTetFinset t₂ := (hTetsEq t₂).mpr (Or.inr rfl)
      have hu₁ : u_hat ∈ zhTetFinset t₁ := ht₁.2 (by simp [g])
      have hu₂ : u_hat ∈ zhTetFinset t₂ := ht₂.2 (by simp [g])
      let u₁ := sdIdx (zhTetFinset t₁) (hSimp3 ht₁.1 hu₁)
      let u₂ := sdIdx (zhTetFinset t₂) (hSimp3 ht₂.1 hu₂)
      have hu₁₂_ne : u₁ ≠ u₂ := by
        intro heq
        have hs : zhTetFinset t₁ = zhTetFinset t₂ := by
          simpa only [u₁, u₂, hSdSimp_idx] using congrArg sdSimp heq
        exact ht₁₂ (hTetInj ht₁.1 ht₂.1 hs)
      have hBv_eq : B_v = {u₁, u₂} := by
        ext u
        rw [hMemDeg1Iff u, hMemBdryEdges, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨t', w', v_hat', hV', _, hPairEq⟩
          let v_cur := sdIdx {u_hat, w₀, v_hat₀} (hSimp2 hV₀)
          have hvc_in : v_cur ∈ ({sdIdx {u_hat, w', v_hat'} (hSimp2 hV'),
              sdIdx (zhTetFinset t') (hSimp3 hV'.1 hV'.2.1)} : Finset (Fin N_sd)) := by
            rw [← hPairEq]; simp [v_cur]
          have hvc_card : (sdSimp v_cur).card = 3 := by
            dsimp only [v_cur]; rw [hSdSimp_idx]; exact hCard_uwx hV₀
          have hvc_eq : v_cur = sdIdx {u_hat, w', v_hat'} (hSimp2 hV') := by
            rcases Finset.mem_insert.mp hvc_in with h | h
            · exact h
            · exfalso
              rw [Finset.mem_singleton.mp h, hSdSimp_idx, hTetCard4 hV'.1] at hvc_card
              omega
          have hg_eq : g = {u_hat, w', v_hat'} := by
            simpa only [v_cur, g, hSdSimp_idx] using congrArg sdSimp hvc_eq
          have hu_in : u ∈ ({v_cur, sdIdx (zhTetFinset t') (hSimp3 hV'.1 hV'.2.1)} : Finset _) := by
            rw [hvc_eq, ← hPairEq]; simp
          have hu_ne : u ≠ v_cur := by
            intro heq
            have hc2 : ({v_cur, u} : Finset (Fin N_sd)).card = 2 := by
              rw [hPairEq]
              apply Finset.card_pair
              intro h_abs
              have h3 : (sdSimp (sdIdx {u_hat, w', v_hat'} (hSimp2 hV'))).card = 3 := by
                rw [hSdSimp_idx]; exact hCard_uwx hV'
              rw [h_abs, hSdSimp_idx, hTetCard4 hV'.1] at h3
              omega
            simp [heq] at hc2
          have hu_eq : u = sdIdx (zhTetFinset t') (hSimp3 hV'.1 hV'.2.1) := by
            rcases Finset.mem_insert.mp hu_in with h | h
            · exact absurd h hu_ne
            · exact Finset.mem_singleton.mp h
          have hg_sub' : g ⊆ zhTetFinset t' := by
            rw [hg_eq, Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨hV'.2.1, (Finset.mem_sdiff.mp hV'.2.2.2.1).1, (Finset.mem_sdiff.mp hV'.2.2.2.2).1⟩
          rcases (hTetsEq t').mp ⟨hV'.1, hg_sub'⟩ with rfl | rfl
          · left; exact hu_eq
          · right; exact hu_eq
        · rintro (rfl | rfl)
          · have hw₁_in : w₀ ∈ zhTetFinset t₁ := ht₁.2 (by simp [g])
            have hv₁_in : v_hat₀ ∈ zhTetFinset t₁ := ht₁.2 (by simp [g])
            have hV₁ : ValidTriple t₁ w₀ v_hat₀ :=
              ⟨ht₁.1, hu₁, hSideSat hV₀.2.2.1 hV₀.2.2.2.1 ht₁.1 hu₁ hw₁_in,
               Finset.mem_sdiff.mpr ⟨hw₁_in, (Finset.mem_sdiff.mp hV₀.2.2.2.1).2⟩,
               Finset.mem_sdiff.mpr ⟨hv₁_in, (Finset.mem_sdiff.mp hV₀.2.2.2.2).2⟩⟩
            exact ⟨t₁, w₀, v_hat₀, hV₁, hv₀_VS, rfl⟩
          · have hw₂_in : w₀ ∈ zhTetFinset t₂ := ht₂.2 (by simp [g])
            have hv₂_in : v_hat₀ ∈ zhTetFinset t₂ := ht₂.2 (by simp [g])
            have hV₂ : ValidTriple t₂ w₀ v_hat₀ :=
              ⟨ht₂.1, hu₂, hSideSat hV₀.2.2.1 hV₀.2.2.2.1 ht₂.1 hu₂ hw₂_in,
               Finset.mem_sdiff.mpr ⟨hw₂_in, (Finset.mem_sdiff.mp hV₀.2.2.2.1).2⟩,
               Finset.mem_sdiff.mpr ⟨hv₂_in, (Finset.mem_sdiff.mp hV₀.2.2.2.2).2⟩⟩
            exact ⟨t₂, w₀, v_hat₀, hV₂, hv₀_VS, rfl⟩
      rw [hBv_eq, Finset.card_pair hu₁₂_ne]
    · 
      obtain rfl := Finset.mem_singleton.mp hv_tet
      let v_cur := sdIdx (zhTetFinset t₀) (hSimp3 hV₀.1 hV₀.2.1)
      let R : Finset (Fin M.n) := zhTetFinset t₀ \ {u_hat}
      let A : Finset (Fin M.n) := R \ V_S
      let B : Finset (Fin M.n) := R ∩ V_S
      have hR_card : R.card = 3 := by
        dsimp only [R]
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hV₀.2.1),
          hTetCard4 hV₀.1, Finset.card_singleton]
      have hAB_sum : A.card + B.card = 3 :=
        (Finset.card_sdiff_add_card_inter R V_S).trans hR_card
      have hw₀_A : w₀ ∈ A := by
        dsimp only [A, R]
        rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨⟨(Finset.mem_sdiff.mp hV₀.2.2.2.1).1, (hNe_uw hV₀).symm⟩,
          (Finset.mem_sdiff.mp hV₀.2.2.2.1).2⟩
      have hv₀_B : v_hat₀ ∈ B := by
        dsimp only [B, R]
        rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨⟨(Finset.mem_sdiff.mp hV₀.2.2.2.2).1, hNe_xu hV₀⟩, hv₀_VS⟩
      have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨w₀, hw₀_A⟩
      have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨v_hat₀, hv₀_B⟩
      have hProd_card : (A ×ˢ B).card = 2 := by
        rw [Finset.card_product]
        have hcases : (A.card = 1 ∧ B.card = 2) ∨ (A.card = 2 ∧ B.card = 1) := by omega
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      have hValidOfAB : ∀ {p : Fin M.n × Fin M.n}, p ∈ A ×ˢ B → ValidTriple t₀ p.1 p.2 := by
        intro p hp
        rcases Finset.mem_product.mp hp with ⟨hpA, hpB⟩
        dsimp only [A, B, R] at hpA hpB
        rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_singleton] at hpA
        rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton] at hpB
        refine ⟨hV₀.1, hV₀.2.1, hV₀.2.2.1,
          Finset.mem_sdiff.mpr ⟨hpA.1.1, hpA.2⟩,
          Finset.mem_sdiff.mpr ⟨hpB.1.1, ?_⟩⟩
        rw [Finset.mem_insert, Finset.mem_singleton]
        rintro (h2u | h21)
        · exact hpB.1.2 h2u
        · exact hpA.2 (h21 ▸ hpB.2)
      symm
      refine hProd_card.symm.trans (Finset.card_bij
        (fun p hp => sdIdx {u_hat, p.1, p.2} (hSimp2 (hValidOfAB hp)))
        (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ hEq => ?_) (fun u hu => ?_))
      · dsimp only [B_v]
        rw [hMemDeg1Iff, hMemBdryEdges]
        exact ⟨t₀, p.1, p.2, hValidOfAB hp, (Finset.mem_inter.mp (Finset.mem_product.mp hp).2).2,
          Finset.pair_comm _ _⟩
      · have hs : ({u_hat, p₁.1, p₁.2} : Finset (Fin M.n)) = {u_hat, p₂.1, p₂.2} := by
          simpa only [hSdSimp_idx] using congrArg sdSimp hEq
        rcases Finset.mem_product.mp hp₁ with ⟨hp₁A, hp₁B⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hp₂A, hp₂B⟩
        have hp₁_notVS : p₁.1 ∉ V_S := (Finset.mem_sdiff.mp hp₁A).2
        have hp₂_notVS : p₂.1 ∉ V_S := (Finset.mem_sdiff.mp hp₂A).2
        have hp₁_VS : p₁.2 ∈ V_S := (Finset.mem_inter.mp hp₁B).2
        have hp₂_VS : p₂.2 ∈ V_S := (Finset.mem_inter.mp hp₂B).2
        have hp₁_ne_u : p₁.2 ≠ u_hat :=
          Finset.notMem_singleton.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₁B).1).2
        have h1_eq : p₁.1 = p₂.1 := by
          have hm : p₁.1 ∈ ({u_hat, p₂.1, p₂.2} : Finset (Fin M.n)) := by rw [← hs]; simp
          rcases Finset.mem_insert.mp hm with h | h
          · exact absurd (h ▸ hu_VS) hp₁_notVS
          · rcases Finset.mem_insert.mp h with h | h
            · exact h
            · exact absurd ((Finset.mem_singleton.mp h) ▸ hp₂_VS) hp₁_notVS
        have h2_eq : p₁.2 = p₂.2 := by
          have hm : p₁.2 ∈ ({u_hat, p₂.1, p₂.2} : Finset (Fin M.n)) := by rw [← hs]; simp
          rcases Finset.mem_insert.mp hm with h | h
          · exact absurd h hp₁_ne_u
          · rcases Finset.mem_insert.mp h with h | h
            · exact absurd (h ▸ hp₁_VS) hp₂_notVS
            · exact Finset.mem_singleton.mp h
        exact Prod.ext h1_eq h2_eq
      · dsimp only [B_v] at hu
        rw [hMemDeg1Iff, hMemBdryEdges] at hu
        obtain ⟨t', w', v_hat', hV', hv'_VS, hPairEq⟩ := hu
        have hvc_in : v_cur ∈ ({sdIdx {u_hat, w', v_hat'} (hSimp2 hV'),
            sdIdx (zhTetFinset t') (hSimp3 hV'.1 hV'.2.1)} : Finset (Fin N_sd)) := by
          rw [← hPairEq]; simp [v_cur]
        have hvc_card : (sdSimp v_cur).card = 4 := by
          dsimp only [v_cur]; rw [hSdSimp_idx]; exact hTetCard4 hV₀.1
        have hvc_eq : v_cur = sdIdx (zhTetFinset t') (hSimp3 hV'.1 hV'.2.1) := by
          rcases Finset.mem_insert.mp hvc_in with h | h
          · exfalso
            rw [h, hSdSimp_idx, hCard_uwx hV'] at hvc_card
            omega
          · exact Finset.mem_singleton.mp h
        have ht_eq : t' = t₀ := by
          have hs : zhTetFinset t₀ = zhTetFinset t' := by
            simpa only [v_cur, hSdSimp_idx] using congrArg sdSimp hvc_eq
          exact hTetInj hV'.1 hV₀.1 hs.symm
        subst ht_eq
        have hu_in : u ∈ ({sdIdx {u_hat, w', v_hat'} (hSimp2 hV'), v_cur} : Finset _) := by
          rw [hvc_eq, ← hPairEq]; simp
        have hu_ne : u ≠ v_cur := by
          intro heq
          have hc2 : ({v_cur, u} : Finset (Fin N_sd)).card = 2 := by
            rw [hPairEq]
            apply Finset.card_pair
            intro h_abs
            have h3 : (sdSimp (sdIdx {u_hat, w', v_hat'} (hSimp2 hV'))).card = 3 := by
              rw [hSdSimp_idx]; exact hCard_uwx hV'
            rw [h_abs, hSdSimp_idx, hTetCard4 hV'.1] at h3
            omega
          simp [heq] at hc2
        have hu_eq : u = sdIdx {u_hat, w', v_hat'} (hSimp2 hV') := by
          rcases Finset.mem_insert.mp hu_in with h | h
          · exact h
          · exact absurd (Finset.mem_singleton.mp h) hu_ne
        have hp_mem : (w', v_hat') ∈ A ×ˢ B := by
          rw [Finset.mem_product]
          refine ⟨?_, ?_⟩
          · dsimp only [A, R]
            rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_singleton]
            exact ⟨⟨(Finset.mem_sdiff.mp hV'.2.2.2.1).1, (hNe_uw hV').symm⟩,
              (Finset.mem_sdiff.mp hV'.2.2.2.1).2⟩
          · dsimp only [B, R]
            rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
            exact ⟨⟨(Finset.mem_sdiff.mp hV'.2.2.2.2).1, hNe_xu hV'⟩, hv'_VS⟩
        exact ⟨(w', v_hat'), hp_mem, hu_eq.symm⟩

  
  have hLkConn : IsSimpleGraphConn lkVerts lkEdges := by
    let Adj_v : Fin N_sd → Fin N_sd → Prop := fun a c => ∃ s ∈ lkEdges, a ∈ s ∧ c ∈ s
    have hAdjSymm : ∀ {a c}, Relation.ReflTransGen Adj_v a c → Relation.ReflTransGen Adj_v c a := by
      intro a c hac
      induction hac with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨s, hs, hx, hy⟩
        exact Relation.ReflTransGen.head ⟨s, hs, hy, hx⟩ ih
    have hConnOfBase : ∀ u_base ∈ lkVerts,
        (∀ u ∈ lkVerts, Relation.ReflTransGen Adj_v u u_base) →
        IsSimpleGraphConn lkVerts lkEdges := by
      intro u_base hu_base hReach
      refine ⟨⟨u_base, hu_base⟩, fun u₁ hu₁ u₂ hu₂ => ?_⟩
      exact Relation.ReflTransGen.trans (hReach u₁ hu₁) (hAdjSymm (hReach u₂ hu₂))
    have hAdjOfTri : ∀ {f : Finset (Fin N_sd)} {a c : Fin N_sd},
        f ∈ lidT → v ∈ f → a ∈ f → a ≠ v → c ∈ f → c ≠ v → Adj_v a c := by
      intro f a c hf hvf haf hav hcf hcv
      refine ⟨f \ {v}, ?_, Finset.mem_sdiff.mpr ⟨haf, Finset.notMem_singleton.mpr hav⟩,
        Finset.mem_sdiff.mpr ⟨hcf, Finset.notMem_singleton.mpr hcv⟩⟩
      simp only [lkEdges, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨f, ⟨hf, hvf⟩, rfl⟩
    have hMemLkVertsOfTri : ∀ {f : Finset (Fin N_sd)} {u : Fin N_sd},
        f ∈ lidT → v ∈ f → u ∈ f → u ≠ v → u ∈ lkVerts := by
      intro f u hf hvf huf huv
      simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨f \ {v}, ⟨f, ⟨hf, hvf⟩, rfl⟩,
        Finset.mem_sdiff.mpr ⟨huf, Finset.notMem_singleton.mpr huv⟩⟩

    rcases (Finset.mem_filter.mp hv).2 with ⟨f₀, hf₀_mem, hv_f₀⟩
    obtain ⟨t₀, w₀, x₀, hV₀, rfl⟩ := (hMemLidT f₀).mp hf₀_mem
    rcases hMkTri_vert_cards hV₀ hv_f₀ with ⟨hvc2, hvs2⟩ | ⟨hvc3, hvs3⟩ | ⟨hvc4, hvs4⟩
    · 
      let w := w₀
      let lkSurf := (M.tets.filter (fun t => decide (u_hat ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {u_hat})
      have hClosedSurf : IsClosedCombSurf2 M.n lkSurf := ((hFC1.2.2.2.2.2.2 u_hat).1 hInt).1
      have hw_Surf : w ∈ surf2Verts M.n lkSurf := by
        rw [surf2Verts, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, zhTetFinset t₀ \ {u_hat}, ?_, ?_⟩
        · simp only [lkSurf, List.mem_map, List.mem_filter, decide_eq_true_eq]
          exact ⟨t₀, ⟨hV₀.1, hV₀.2.1⟩, rfl⟩
        · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hV₀.2.2.2.1).1,
            Finset.notMem_singleton.mpr (hNe_uw hV₀).symm⟩
      let E_w := (lkSurf.filter (fun τ => decide (w ∈ τ))).map (fun τ => τ \ {w})
      let V_w := Finset.univ.filter (fun x : Fin M.n => ∃ s ∈ E_w, x ∈ s)
      have hConn_w : IsSimpleGraphConn V_w E_w := (hClosedSurf.2.2.2.2 w hw_Surf).1
      have hMemEw : ∀ s : Finset (Fin M.n),
          s ∈ E_w ↔ ∃ t' ∈ M.tets, u_hat ∈ zhTetFinset t' ∧ w ∈ zhTetFinset t' ∧
            s = zhTetFinset t' \ {u_hat, w} := by
        intro s
        simp only [E_w, lkSurf, List.mem_map, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨τ, ⟨⟨t', ⟨ht', hu_t'⟩, rfl⟩, hw_τ⟩, rfl⟩
          have hw_t' : w ∈ zhTetFinset t' := (Finset.mem_sdiff.mp hw_τ).1
          refine ⟨t', ht', hu_t', hw_t', ?_⟩
          ext z; simp; tauto
        · rintro ⟨t', ht', hu_t', hw_t', rfl⟩
          refine ⟨zhTetFinset t' \ {u_hat}, ⟨⟨t', ⟨ht', hu_t'⟩, rfl⟩, ?_⟩, ?_⟩
          · exact Finset.mem_sdiff.mpr ⟨hw_t', Finset.notMem_singleton.mpr (hNe_uw hV₀).symm⟩
          · ext z; simp; tauto
      let j₃_tot : Fin M.n → Fin N_sd := fun x =>
        if hx : ({u_hat, w, x} : Finset (Fin M.n)) ∈ cut2epSdSimps M then
          sdIdx {u_hat, w, x} hx
        else v
      have hj₃_eq : ∀ {t' x} (hV' : ValidTriple t' w x),
          j₃_tot x = sdIdx {u_hat, w, x} (hSimp2 hV') := by
        intro t' x hV'
        dsimp only [j₃_tot]
        simp only [hSimp2 hV', ↓reduceDIte]
      have hx₀_Vw : x₀ ∈ V_w := by
        simp only [V_w, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨zhTetFinset t₀ \ {u_hat, w}, ?_, hV₀.2.2.2.2⟩
        exact (hMemEw _).mpr ⟨t₀, hV₀.1, hV₀.2.1, (Finset.mem_sdiff.mp hV₀.2.2.2.1).1, rfl⟩
      let u_base := j₃_tot x₀
      have hu_base_ne : u_base ≠ v := by
        intro heq
        have hc3 : (sdSimp u_base).card = 3 := by
          dsimp only [u_base]; rw [hj₃_eq hV₀, hSdSimp_idx]; exact hCard_uwx hV₀
        rw [heq] at hc3
        omega
      have hu_base_mem : u_base ∈ lkVerts := by
        refine hMemLkVertsOfTri hf₀_mem hv_f₀ ?_ hu_base_ne
        dsimp only [u_base]
        rw [hj₃_eq hV₀]
        exact hMk2 hV₀
      let R_w : Fin M.n → Fin M.n → Prop := fun x₁ x₂ => ∃ s ∈ E_w, x₁ ∈ s ∧ x₂ ∈ s
      have hLiftStep : ∀ {x₁ x₂ : Fin M.n},
          R_w x₁ x₂ → Relation.ReflTransGen Adj_v (j₃_tot x₁) (j₃_tot x₂) := by
        rintro x₁ x₂ ⟨s, hs, hx₁, hx₂⟩
        obtain ⟨t', ht', hu_t', hw_t', rfl⟩ := (hMemEw s).mp hs
        have hside' : sidePred t' := hSideSat hV₀.2.2.1 hV₀.2.2.2.1 ht' hu_t' hw_t'
        have hw_sdiff' : w ∈ zhTetFinset t' \ V_S :=
          Finset.mem_sdiff.mpr ⟨hw_t', (Finset.mem_sdiff.mp hV₀.2.2.2.1).2⟩
        have hV₁ : ValidTriple t' w x₁ := ⟨ht', hu_t', hside', hw_sdiff', hx₁⟩
        have hV₂ : ValidTriple t' w x₂ := ⟨ht', hu_t', hside', hw_sdiff', hx₂⟩
        have hv_eq1 : v = sdIdx {u_hat, w} (hSimp1 hV₁) := by
          apply hInj_sd; rw [hSdSimp_idx]; exact hvs2
        let j_t' := sdIdx (zhTetFinset t') (hSimp3 ht' hu_t')
        have hjt_ne : j_t' ≠ v := by
          intro heq
          have hc4 : (sdSimp j_t').card = 4 := by rw [hSdSimp_idx]; exact hTetCard4 ht'
          rw [heq] at hc4; omega
        have hj1_ne : j₃_tot x₁ ≠ v := by
          intro heq
          have hc3 : (sdSimp (j₃_tot x₁)).card = 3 := by
            rw [hj₃_eq hV₁, hSdSimp_idx]; exact hCard_uwx hV₁
          rw [heq] at hc3; omega
        have hj2_ne : j₃_tot x₂ ≠ v := by
          intro heq
          have hc3 : (sdSimp (j₃_tot x₂)).card = 3 := by
            rw [hj₃_eq hV₂, hSdSimp_idx]; exact hCard_uwx hV₂
          rw [heq] at hc3; omega
        have hStep1 : Adj_v (j₃_tot x₁) j_t' :=
          hAdjOfTri ((hMemLidT _).mpr ⟨t', w, x₁, hV₁, rfl⟩)
            (hv_eq1.symm ▸ hMk1 hV₁)
            ((hj₃_eq hV₁).symm ▸ hMk2 hV₁) hj1_ne
            (hMk3 hV₁) hjt_ne
        have hStep2 : Adj_v j_t' (j₃_tot x₂) :=
          hAdjOfTri ((hMemLidT _).mpr ⟨t', w, x₂, hV₂, rfl⟩)
            (hv_eq1.symm ▸ hMk1 hV₂)
            (hMk3 hV₂) hjt_ne
            ((hj₃_eq hV₂).symm ▸ hMk2 hV₂) hj2_ne
        exact Relation.ReflTransGen.head hStep1 (Relation.ReflTransGen.single hStep2)
      have hLiftWalk : ∀ {x y : Fin M.n},
          Relation.ReflTransGen R_w x y →
          Relation.ReflTransGen Adj_v (j₃_tot x) (j₃_tot y) := by
        intro x y hxy
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih => exact Relation.ReflTransGen.trans ih (hLiftStep hstep)
      refine hConnOfBase u_base hu_base_mem (fun u hu => ?_)
      simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq] at hu
      rcases hu with ⟨_, ⟨f', ⟨hf', hv_f'⟩, rfl⟩, hu_sdiff⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hu_sdiff
      obtain ⟨t', w', x', hV', rfl⟩ := (hMemLidT f').mp hf'
      have hs₁ : ({u_hat, w} : Finset (Fin M.n)) = {u_hat, w'} :=
        hvs2.symm.trans (hMkTri_c2 hV' hv_f' hvc2)
      have hw_eq : w' = w := by
        have hm : w' ∈ ({u_hat, w} : Finset (Fin M.n)) := by rw [hs₁]; simp
        rcases Finset.mem_insert.mp hm with rfl | hw''
        · exact absurd rfl (hNe_uw hV')
        · exact Finset.mem_singleton.mp hw''
      subst hw_eq
      have hx'_Vw : x' ∈ V_w := by
        simp only [V_w, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨zhTetFinset t' \ {u_hat, w}, ?_, hV'.2.2.2.2⟩
        exact (hMemEw _).mpr ⟨t', hV'.1, hV'.2.1, (Finset.mem_sdiff.mp hV'.2.2.2.1).1, rfl⟩
      have hjx'_ne : j₃_tot x' ≠ v := by
        intro heq
        have hc3 : (sdSimp (j₃_tot x')).card = 3 := by
          rw [hj₃_eq hV', hSdSimp_idx]; exact hCard_uwx hV'
        rw [heq] at hc3; omega
      have hStep0 : Adj_v u (j₃_tot x') :=
        hAdjOfTri hf' hv_f' hu_sdiff.1 hu_sdiff.2
          ((hj₃_eq hV').symm ▸ hMk2 hV') hjx'_ne
      exact Relation.ReflTransGen.head hStep0 (hLiftWalk (hConn_w.2 x' hx'_Vw x₀ hx₀_Vw))

    · 
      let u_base := sdIdx {u_hat, w₀} (hSimp1 hV₀)
      have hu_base_ne : u_base ≠ v := by
        intro heq
        have hc2 : (sdSimp u_base).card = 2 := by rw [hSdSimp_idx]; exact hCard_uw hV₀
        rw [heq] at hc2; omega
      have hu_base_mem : u_base ∈ lkVerts :=
        hMemLkVertsOfTri hf₀_mem hv_f₀ (hMk1 hV₀) hu_base_ne
      refine hConnOfBase u_base hu_base_mem (fun u hu => ?_)
      simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq] at hu
      rcases hu with ⟨_, ⟨f', ⟨hf', hv_f'⟩, rfl⟩, hu_sdiff⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hu_sdiff
      obtain ⟨t', w', x', hV', rfl⟩ := (hMemLidT f').mp hf'
      have hs₂ : ({u_hat, w₀, x₀} : Finset (Fin M.n)) = {u_hat, w', x'} :=
        hvs3.symm.trans (hMkTri_c3 hV' hv_f' hvc3)
      have hsub_t' : ({u_hat, w₀, x₀} : Finset (Fin M.n)) ⊆ zhTetFinset t' := by
        rw [hs₂, Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hV'.2.1, (Finset.mem_sdiff.mp hV'.2.2.2.1).1, (Finset.mem_sdiff.mp hV'.2.2.2.2).1⟩
      have hV_br : ValidTriple t' w₀ x₀ :=
        ⟨hV'.1, hV'.2.1, hV'.2.2.1,
         Finset.mem_sdiff.mpr ⟨hsub_t' (by simp), (Finset.mem_sdiff.mp hV₀.2.2.2.1).2⟩,
         Finset.mem_sdiff.mpr ⟨hsub_t' (by simp), (Finset.mem_sdiff.mp hV₀.2.2.2.2).2⟩⟩
      let j_t' := sdIdx (zhTetFinset t') (hSimp3 hV'.1 hV'.2.1)
      have hjt_ne : j_t' ≠ v := by
        intro heq
        have hc4 : (sdSimp j_t').card = 4 := by rw [hSdSimp_idx]; exact hTetCard4 hV'.1
        rw [heq] at hc4; omega
      have hv_eq_br : v = sdIdx {u_hat, w₀, x₀} (hSimp2 hV_br) := by
        apply hInj_sd; rw [hSdSimp_idx]; exact hvs3
      have hStep1 : Adj_v u j_t' :=
        hAdjOfTri hf' hv_f' hu_sdiff.1 hu_sdiff.2 (hMk3 hV') hjt_ne
      have hStep2 : Adj_v j_t' u_base :=
        hAdjOfTri ((hMemLidT _).mpr ⟨t', w₀, x₀, hV_br, rfl⟩)
          (hv_eq_br.symm ▸ hMk2 hV_br)
          (hMk3 hV_br) hjt_ne
          (hMk1 hV_br) hu_base_ne
      exact Relation.ReflTransGen.head hStep1 (Relation.ReflTransGen.single hStep2)

    · 
      let u_base := sdIdx {u_hat, w₀} (hSimp1 hV₀)
      have hu_base_ne : u_base ≠ v := by
        intro heq
        have hc2 : (sdSimp u_base).card = 2 := by rw [hSdSimp_idx]; exact hCard_uw hV₀
        rw [heq] at hc2; omega
      have hu_base_mem : u_base ∈ lkVerts :=
        hMemLkVertsOfTri hf₀_mem hv_f₀ (hMk1 hV₀) hu_base_ne
      refine hConnOfBase u_base hu_base_mem (fun u hu => ?_)
      simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq] at hu
      rcases hu with ⟨_, ⟨f', ⟨hf', hv_f'⟩, rfl⟩, hu_sdiff⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hu_sdiff
      obtain ⟨t', w', x', hV', rfl⟩ := (hMemLidT f').mp hf'
      have hs₃ : zhTetFinset t₀ = zhTetFinset t' :=
        hvs4.symm.trans (hMkTri_c4 hV' hv_f' hvc4)
      have ht_eq : t' = t₀ := hTetInj hV'.1 hV₀.1 hs₃.symm
      subst ht_eq
      let j_w' := sdIdx {u_hat, w'} (hSimp1 hV')
      have hjw_ne : j_w' ≠ v := by
        intro heq
        have hc2 : (sdSimp j_w').card = 2 := by rw [hSdSimp_idx]; exact hCard_uw hV'
        rw [heq] at hc2; omega
      have hStep0 : Adj_v u j_w' :=
        hAdjOfTri hf' hv_f' hu_sdiff.1 hu_sdiff.2 (hMk1 hV') hjw_ne
      by_cases hww : w' = w₀
      · subst hww
        exact Relation.ReflTransGen.single hStep0
      · have hV₁ : ValidTriple t' w' w₀ := by
          refine ⟨hV₀.1, hV₀.2.1, hV₀.2.2.1, hV'.2.2.2.1,
            Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hV₀.2.2.2.1).1, ?_⟩⟩
          simp [(hNe_uw hV₀).symm, Ne.symm hww]
        have hV₂ : ValidTriple t' w₀ w' := by
          refine ⟨hV₀.1, hV₀.2.1, hV₀.2.2.1, hV₀.2.2.2.1,
            Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hV'.2.2.2.1).1, ?_⟩⟩
          simp [(hNe_uw hV').symm, hww]
        have hSwapSet : ({u_hat, w', w₀} : Finset (Fin M.n)) = {u_hat, w₀, w'} := by
          ext z; simp; tauto
        let j_mid := sdIdx {u_hat, w₀, w'} (hSimp2 hV₂)
        have hjmid_eq : sdIdx {u_hat, w', w₀} (hSimp2 hV₁) = j_mid := by
          apply hInj_sd; rw [hSdSimp_idx, hSdSimp_idx, hSwapSet]
        have hjmid_ne : j_mid ≠ v := by
          intro heq
          have hc3 : (sdSimp j_mid).card = 3 := by rw [hSdSimp_idx]; exact hCard_uwx hV₂
          rw [heq] at hc3; omega
        have hv_eq4 : v = sdIdx (zhTetFinset t') (hSimp3 hV₀.1 hV₀.2.1) := by
          apply hInj_sd; rw [hSdSimp_idx]; exact hvs4
        have hStep1 : Adj_v j_w' j_mid :=
          hAdjOfTri ((hMemLidT _).mpr ⟨t', w', w₀, hV₁, rfl⟩)
            (hv_eq4.symm ▸ hMk3 hV₁)
            (hMk1 hV₁) hjw_ne
            (hjmid_eq ▸ hMk2 hV₁) hjmid_ne
        have hStep2 : Adj_v j_mid u_base :=
          hAdjOfTri ((hMemLidT _).mpr ⟨t', w₀, w', hV₂, rfl⟩)
            (hv_eq4.symm ▸ hMk3 hV₂)
            (hMk2 hV₂) hjmid_ne
            (hMk1 hV₂) hu_base_ne
        exact Relation.ReflTransGen.head hStep0
          (Relation.ReflTransGen.head hStep1 (Relation.ReflTransGen.single hStep2))

  exact ⟨hLkConn, hBdryDeg, hIntDeg2⟩

