import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part105

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem c2is_comb_bdry_not_ambient_interior : (∀ (R : ℝ), 0 < R → ∀ (planes : List (R3 × ℝ)),
      ∃ cells : List PolyCell3,
        IsPolyCellPartition (closedCube3 R) cells ∧
        ∀ H ∈ cells, ∀ p ∈ planes,
          (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x)) →
    (∀ (f : R3 → R3),
      IsPiecewiseAffineMapOn (closedCube3 1) f →
      Set.InjOn f (closedCube3 1) →
      f 0 = 0 →
      ∃ r_min : ℝ, 0 < r_min ∧ openCube3 r_min ⊆ f '' closedCube3 1) →
    ∀ (W M : ZHCombMan3)
      (ι : (Fin M.n → ℝ) →ₗ[ℝ] (Fin W.n → ℝ))
      (f : Finset (Fin M.n)),
      IsZHOrientablePLMan3 W →
      W.bdryCarrier = ∅ →
      IsFC1CombMan3 M →
      Set.InjOn ι M.carrier →
      ι '' M.carrier ⊆ W.carrier →
      M.isBdryFace f →
      ∃ c_f ∈ zhSimplexCarrier M.n f,
        ∀ (V : Set (Fin W.n → ℝ)), IsOpen V → ι c_f ∈ V →
          ∃ w ∈ V ∩ W.carrier, w ∉ ι '' M.carrier :=
by
  classical
  intro hCubePart hPAOpen W M ι f hPL_W hBdry_W hFC1_M hInj_ι hSub_W hf_bdry
  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c :=
    fun a b c => by simp [BraidClosure.mkR3]

  
  rcases hf_bdry with ⟨hf_card, hf_len⟩
  obtain ⟨t_m, hfilt⟩ := List.length_eq_one_iff.mp hf_len
  have htm_mem_filt : t_m ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
    rw [hfilt]; simp
  have ht_m : t_m ∈ M.tets := (List.mem_filter.mp htm_mem_filt).1
  have hf_sub_tm : f ⊆ zhTetFinset t_m := of_decide_eq_true (List.mem_filter.mp htm_mem_filt).2

  let c_f : Fin M.n → ℝ := fun i => if i ∈ f then (1 / 3 : ℝ) else 0
  have hcf_mem : c_f ∈ zhSimplexCarrier M.n f := by
    refine ⟨?_, ?_, ?_⟩
    · intro i; dsimp only [c_f]; split_ifs <;> norm_num
    · have hsub : (∑ i : Fin M.n, c_f i) = ∑ i ∈ f, (1 / 3 : ℝ) := by
        dsimp only [c_f]
        rw [← Finset.sum_filter]
        congr 1; ext i; simp
      rw [hsub, Finset.sum_const, nsmul_eq_mul, hf_card]; norm_num
    · intro i hi; dsimp only [c_f]; exact if_neg hi
  have hcf_tm : c_f ∈ zhSimplexCarrier M.n (zhTetFinset t_m) :=
    ⟨hcf_mem.1, hcf_mem.2.1, fun i hi => hcf_mem.2.2 i (fun hif => hi (hf_sub_tm hif))⟩
  have hcf_carr : c_f ∈ M.carrier := ⟨t_m, ht_m, hcf_tm⟩

  let K_other : Set (Fin M.n → ℝ) :=
    {z : Fin M.n → ℝ | ∃ t' ∈ M.tets, t' ≠ t_m ∧ z ∈ zhSimplexCarrier M.n (zhTetFinset t')}
  have hKother_sub_carr : K_other ⊆ M.carrier := by
    rintro z ⟨t', ht', _, hz⟩
    exact ⟨t', ht', hz⟩
  have hCarr_split : ∀ z ∈ M.carrier,
      z ∈ zhSimplexCarrier M.n (zhTetFinset t_m) ∨ z ∈ K_other := by
    rintro z ⟨t', ht', hz⟩
    rcases eq_or_ne t' t_m with rfl | hne
    · exact Or.inl hz
    · exact Or.inr ⟨t', ht', hne, hz⟩
  have hcf_not_Kother : c_f ∉ K_other := by
    rintro ⟨t', ht', hne, hcf_t'⟩
    have hf_sub' : f ⊆ zhTetFinset t' := by
      intro v hv
      by_contra hnv
      have h0 : c_f v = 0 := hcf_t'.2.2 v hnv
      have h13 : c_f v = 1 / 3 := by dsimp only [c_f]; exact if_pos hv
      linarith
    have ht'_filt : t' ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
      List.mem_filter.mpr ⟨ht', decide_eq_true hf_sub'⟩
    rw [hfilt, List.mem_singleton] at ht'_filt
    exact hne ht'_filt

  have hClosed_simp : ∀ {n : ℕ} (s : Finset (Fin n)), IsClosed (zhSimplexCarrier n s) := by
    intro n s
    have hEq : zhSimplexCarrier n s =
        (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
        ({w : Fin n → ℝ | (∑ i : Fin n, w i) = 1} ∩
         ⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0}) := by
      ext w; simp [zhSimplexCarrier]
    rw [hEq]
    refine IsClosed.inter
      (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i)))
      (IsClosed.inter
        (isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const)
        (isClosed_iInter (fun i => ?_)))
    by_cases hi : i ∈ s
    · have hsub : {w : Fin n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
      rw [hsub]; exact isClosed_univ
    · have hsub : {w : Fin n → ℝ | i ∉ s → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
        ext w; simp [hi]
      rw [hsub]
      exact isClosed_eq (continuous_apply i)
        (continuous_const : Continuous (fun _ : Fin n → ℝ => (0 : ℝ)))

  have hComp_simp : ∀ {n : ℕ} (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1)))
      (hClosed_simp s) ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    have hle : w i ≤ ∑ j : Fin n, w j :=
      Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    linarith [hw.2.1]

  have hComp_Kother : IsCompact K_other := by
    suffices hList : ∀ L : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n),
        IsCompact {z : Fin M.n → ℝ |
          ∃ t' ∈ L, t' ≠ t_m ∧ z ∈ zhSimplexCarrier M.n (zhTetFinset t')} from
      hList M.tets
    intro L
    induction L with
    | nil =>
        convert isCompact_empty using 1; ext z; simp
    | cons t ts ih =>
        by_cases ht : t = t_m
        · subst ht
          have hSet :
              {z : Fin M.n → ℝ |
                ∃ τ ∈ t :: ts, τ ≠ t ∧ z ∈ zhSimplexCarrier M.n (zhTetFinset τ)} =
              {z : Fin M.n → ℝ |
                ∃ τ ∈ ts, τ ≠ t ∧ z ∈ zhSimplexCarrier M.n (zhTetFinset τ)} := by
            ext z; simp [List.mem_cons]
          rw [hSet]; exact ih
        · have hSet :
              {z : Fin M.n → ℝ |
                ∃ τ ∈ t :: ts, τ ≠ t_m ∧ z ∈ zhSimplexCarrier M.n (zhTetFinset τ)} =
              zhSimplexCarrier M.n (zhTetFinset t) ∪
              {z : Fin M.n → ℝ |
                ∃ τ ∈ ts, τ ≠ t_m ∧ z ∈ zhSimplexCarrier M.n (zhTetFinset τ)} := by
            ext z
            simp only [Set.mem_setOf_eq, List.mem_cons, Set.mem_union]
            constructor
            · rintro ⟨τ, rfl | hτ, hne, hz⟩
              · exact Or.inl hz
              · exact Or.inr ⟨τ, hτ, hne, hz⟩
            · rintro (hz | ⟨τ, hτ, hne, hz⟩)
              · exact ⟨t, Or.inl rfl, ht, hz⟩
              · exact ⟨τ, Or.inr hτ, hne, hz⟩
          rw [hSet]
          exact (hComp_simp (zhTetFinset t)).union ih

  have hClosed_imgK : IsClosed (ι '' K_other) :=
    (hComp_Kother.image (LinearMap.continuous_of_finiteDimensional ι)).isClosed
  let w_b : Fin W.n → ℝ := ι c_f
  have hwb_not_imgK : w_b ∉ ι '' K_other := by
    rintro ⟨z, hzK, hEq⟩
    have hzc : z = c_f := hInj_ι (hKother_sub_carr hzK) hcf_carr hEq
    exact hcf_not_Kother (hzc ▸ hzK)

  
  let v₀ : Fin M.n := t_m.1
  let v₁ : Fin M.n := t_m.2.1
  let v₂ : Fin M.n := t_m.2.2.1
  let v₃ : Fin M.n := t_m.2.2.2
  have htm_card4 : (zhTetFinset t_m).card = 4 := hFC1_M.2.2.1 t_m ht_m
  have hCard3_contra : ∀ a b c : Fin M.n,
      ¬ (zhTetFinset t_m ⊆ ({a, b, c} : Finset (Fin M.n))) := by
    intro a b c hsub
    have hle1 : (zhTetFinset t_m).card ≤ ({a, b, c} : Finset (Fin M.n)).card :=
      Finset.card_le_card hsub
    have hle2 : ({a, b, c} : Finset (Fin M.n)).card ≤ 3 := Finset.card_le_three
    omega
  have hv01 : v₀ ≠ v₁ := fun h => hCard3_contra v₁ v₂ v₃ (by
    intro x hx
    change x ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin M.n)) at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp [h])
  have hv02 : v₀ ≠ v₂ := fun h => hCard3_contra v₁ v₂ v₃ (by
    intro x hx
    change x ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin M.n)) at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp [h])
  have hv03 : v₀ ≠ v₃ := fun h => hCard3_contra v₁ v₂ v₃ (by
    intro x hx
    change x ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin M.n)) at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp [h])
  have hv12 : v₁ ≠ v₂ := fun h => hCard3_contra v₀ v₂ v₃ (by
    intro x hx
    change x ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin M.n)) at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp [h])
  have hv13 : v₁ ≠ v₃ := fun h => hCard3_contra v₀ v₂ v₃ (by
    intro x hx
    change x ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin M.n)) at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp [h])
  have hv23 : v₂ ≠ v₃ := fun h => hCard3_contra v₀ v₁ v₃ (by
    intro x hx
    change x ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin M.n)) at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp [h])

  let E_tm_lin : R3 →ₗ[ℝ] (Fin M.n → ℝ) := {
    toFun := fun u =>
      u 0 • (Pi.single v₁ (1 : ℝ) - Pi.single v₀ (1 : ℝ)) +
      u 1 • (Pi.single v₂ (1 : ℝ) - Pi.single v₀ (1 : ℝ)) +
      u 2 • (Pi.single v₃ (1 : ℝ) - Pi.single v₀ (1 : ℝ))
    map_add' := fun x y => by
      ext i
      simp only [PiLp.add_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    map_smul' := fun r x => by
      ext i
      simp only [PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        RingHom.id_apply]
      ring
  }
  let E_tm : R3 → (Fin M.n → ℝ) := fun u => E_tm_lin u + Pi.single v₀ (1 : ℝ)
  have hEtm_apply : ∀ (u : R3) (i : Fin M.n),
      E_tm u i =
        (1 - u 0 - u 1 - u 2) * (if i = v₀ then (1 : ℝ) else 0) +
        u 0 * (if i = v₁ then (1 : ℝ) else 0) +
        u 1 * (if i = v₂ then (1 : ℝ) else 0) +
        u 2 * (if i = v₃ then (1 : ℝ) else 0) := by
    intro u i
    dsimp only [E_tm, E_tm_lin, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
    ring
  have hEtm_v0 : ∀ u : R3, E_tm u v₀ = 1 - u 0 - u 1 - u 2 := by
    intro u; rw [hEtm_apply]; simp [hv01, hv02, hv03]
  have hEtm_v1 : ∀ u : R3, E_tm u v₁ = u 0 := by
    intro u; rw [hEtm_apply]; simp [hv01.symm, hv12, hv13]
  have hEtm_v2 : ∀ u : R3, E_tm u v₂ = u 1 := by
    intro u; rw [hEtm_apply]; simp [hv02.symm, hv12.symm, hv23]
  have hEtm_v3 : ∀ u : R3, E_tm u v₃ = u 2 := by
    intro u; rw [hEtm_apply]; simp [hv03.symm, hv13.symm, hv23.symm]

  let π_tm : (Fin M.n → ℝ) →ₗ[ℝ] R3 := mheTetReadout t_m
  have hLeft_π : ∀ u : R3, π_tm (E_tm u) = u := by
    intro u
    change BraidClosure.mkR3 (E_tm u v₁) (E_tm u v₂) (E_tm u v₃) = u
    rw [hEtm_v1, hEtm_v2, hEtm_v3]
    ext k
    fin_cases k
    · exact hMkR3_0 (u 0) (u 1) (u 2)
    · exact hMkR3_1 (u 0) (u 1) (u 2)
    · exact hMkR3_2 (u 0) (u 1) (u 2)

  have hEtm_mem : ∀ u ∈ stdTetSet3, E_tm u ∈ zhSimplexCarrier M.n (zhTetFinset t_m) := by
    rintro u ⟨hu0, hu1, hu2, husum⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hEtm_apply]
      have hc0 : 0 ≤ (if i = v₀ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have hc1 : 0 ≤ (if i = v₁ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have hc2 : 0 ≤ (if i = v₂ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have hc3 : 0 ≤ (if i = v₃ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      nlinarith
    · simp_rw [hEtm_apply u]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      ring
    · intro i hi
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨hi0, hi1, hi2, hi3⟩
      rw [hEtm_apply]
      simp [v₀, v₁, v₂, v₃, hi0, hi1, hi2, hi3]

  have hπ_simplex : ∀ z ∈ zhSimplexCarrier M.n (zhTetFinset t_m),
      π_tm z ∈ stdTetSet3 ∧ E_tm (π_tm z) = z := by
    intro z hz
    have hsum_tm : ∑ i ∈ zhTetFinset t_m, z i = 1 := by
      have hsub := Finset.sum_subset (Finset.subset_univ (zhTetFinset t_m))
        (fun i _ hi => hz.2.2 i hi)
      rw [hsub]
      exact hz.2.1
    have hn0 : v₀ ∉ ({v₁, v₂, v₃} : Finset (Fin M.n)) := by simp [hv01, hv02, hv03]
    have hn1 : v₁ ∉ ({v₂, v₃} : Finset (Fin M.n)) := by simp [hv12, hv13]
    have hn2 : v₂ ∉ ({v₃} : Finset (Fin M.n)) := by simp [hv23]
    have hsum4 : z v₀ + z v₁ + z v₂ + z v₃ = 1 := by
      change ∑ i ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin M.n)), z i = 1 at hsum_tm
      rw [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_insert hn2,
        Finset.sum_singleton] at hsum_tm
      linarith
    have hπ0 : (π_tm z) 0 = z v₁ := hMkR3_0 (z v₁) (z v₂) (z v₃)
    have hπ1 : (π_tm z) 1 = z v₂ := hMkR3_1 (z v₁) (z v₂) (z v₃)
    have hπ2 : (π_tm z) 2 = z v₃ := hMkR3_2 (z v₁) (z v₂) (z v₃)
    refine ⟨?_, ?_⟩
    · simp only [stdTetSet3, Set.mem_setOf_eq, hπ0, hπ1, hπ2]
      exact ⟨hz.1 v₁, hz.1 v₂, hz.1 v₃, by linarith [hz.1 v₀]⟩
    · ext i
      by_cases hi0 : i = v₀
      · subst hi0; rw [hEtm_v0, hπ0, hπ1, hπ2]; linarith
      · by_cases hi1 : i = v₁
        · subst hi1; rw [hEtm_v1, hπ0]
        · by_cases hi2 : i = v₂
          · subst hi2; rw [hEtm_v2, hπ1]
          · by_cases hi3 : i = v₃
            · subst hi3; rw [hEtm_v3, hπ2]
            · have hni : i ∉ zhTetFinset t_m := by
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hi0, hi1, hi2, hi3⟩
              rw [hz.2.2 i hni, hEtm_apply]
              simp [hi0, hi1, hi2, hi3]

  let u_c : R3 := π_tm c_f
  obtain ⟨huc_std, hEtm_uc⟩ := hπ_simplex c_f hcf_tm
  have hNotSub : ¬ (zhTetFinset t_m ⊆ f) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨v_out, hv_out⟩ := Finset.sdiff_nonempty.mpr hNotSub
  rcases Finset.mem_sdiff.mp hv_out with ⟨hv_in_tm, hv_not_f⟩
  have hcf_vout : E_tm u_c v_out = 0 := by
    rw [hEtm_uc]
    exact hcf_mem.2.2 v_out hv_not_f
  have huc_bdry : (u_c 0 + u_c 1 + u_c 2 = 1) ∨ (u_c 0 = 0) ∨ (u_c 1 = 0) ∨ (u_c 2 = 0) := by
    change v_out ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin M.n)) at hv_in_tm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in_tm
    rcases hv_in_tm with rfl | rfl | rfl | rfl
    · rw [hEtm_v0] at hcf_vout; exact Or.inl (by linarith)
    · rw [hEtm_v1] at hcf_vout; exact Or.inr (Or.inl hcf_vout)
    · rw [hEtm_v2] at hcf_vout; exact Or.inr (Or.inr (Or.inl hcf_vout))
    · rw [hEtm_v3] at hcf_vout; exact Or.inr (Or.inr (Or.inr hcf_vout))

  
  let A_lin : R3 →ₗ[ℝ] (Fin W.n → ℝ) := ι.comp E_tm_lin
  have hKer_Alin : A_lin.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu_ker
    have hAlin_u : A_lin u = 0 := LinearMap.mem_ker.mp hu_ker
    by_contra hu_ne
    have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let s : ℝ := (16 * ‖u‖)⁻¹
    have hs_pos : 0 < s := inv_pos.mpr (by linarith)
    let u_in : R3 := BraidClosure.mkR3 (1 / 4) (1 / 4) (1 / 4)
    have huin_std : u_in ∈ stdTetSet3 := by
      simp only [stdTetSet3, Set.mem_setOf_eq, u_in, hMkR3_0, hMkR3_1, hMkR3_2]
      norm_num
    have hsu_bound : ∀ k : Fin 3, |s * u k| ≤ 1 / 16 := by
      intro k
      have hk : |u k| ≤ ‖u‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u k
      rw [abs_mul, abs_of_pos hs_pos]
      dsimp only [s]
      calc (16 * ‖u‖)⁻¹ * |u k|
          ≤ (16 * ‖u‖)⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_left hk hs_pos.le
        _ = 1 / 16 := by field_simp [hnorm_pos.ne']
    have huin_add_std : u_in + s • u ∈ stdTetSet3 := by
      have b0 := abs_le.mp (hsu_bound 0)
      have b1 := abs_le.mp (hsu_bound 1)
      have b2 := abs_le.mp (hsu_bound 2)
      simp only [stdTetSet3, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        u_in, hMkR3_0, hMkR3_1, hMkR3_2]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have h1_carr : E_tm u_in ∈ M.carrier := ⟨t_m, ht_m, hEtm_mem u_in huin_std⟩
    have h2_carr : E_tm (u_in + s • u) ∈ M.carrier :=
      ⟨t_m, ht_m, hEtm_mem (u_in + s • u) huin_add_std⟩
    have hι_eq : ι (E_tm (u_in + s • u)) = ι (E_tm u_in) := by
      have hE_add : E_tm (u_in + s • u) = E_tm u_in + s • E_tm_lin u := by
        dsimp only [E_tm]
        rw [map_add, map_smul]
        abel
      rw [hE_add, map_add, map_smul]
      change ι (E_tm u_in) + s • A_lin u = ι (E_tm u_in)
      rw [hAlin_u, smul_zero, add_zero]
    have hE_eq : E_tm (u_in + s • u) = E_tm u_in := hInj_ι h2_carr h1_carr hι_eq
    have hu_eq : u_in + s • u = u_in := by
      have := congrArg π_tm hE_eq
      rwa [hLeft_π, hLeft_π] at this
    have hsu_zero : s • u = 0 := by
      calc s • u = (u_in + s • u) - u_in := (add_sub_cancel_left u_in (s • u)).symm
        _ = u_in - u_in := by rw [hu_eq]
        _ = 0 := sub_self u_in
    exact hu_ne ((smul_eq_zero.mp hsu_zero).resolve_left hs_pos.ne')

  obtain ⟨M_inv, hMinv_comp⟩ := LinearMap.exists_leftInverse_of_injective A_lin hKer_Alin
  let L_tm : (Fin W.n → ℝ) →ᵃ[ℝ] R3 :=
    M_inv.toAffineMap + AffineMap.const ℝ (Fin W.n → ℝ) (- M_inv (ι (Pi.single v₀ (1 : ℝ))))
  have hLtm_eval : ∀ w : Fin W.n → ℝ,
      L_tm w = M_inv w - M_inv (ι (Pi.single v₀ (1 : ℝ))) := by
    intro w
    change M_inv w + - M_inv (ι (Pi.single v₀ (1 : ℝ))) = _
    rw [sub_eq_add_neg]
  have hLtm_left : ∀ u : R3, L_tm (ι (E_tm u)) = u := by
    intro u
    rw [hLtm_eval]
    dsimp only [E_tm]
    rw [map_add, map_add, add_sub_cancel_right]
    exact LinearMap.congr_fun hMinv_comp u
  have hLtm_wb : L_tm w_b = u_c := by
    dsimp only [w_b]
    rw [← hEtm_uc]
    exact hLtm_left u_c

  
  refine ⟨c_f, hcf_mem, ?_⟩
  intro V hOpen_V hwb_V
  by_contra hNoEsc
  have hSub_V : ∀ w ∈ V ∩ W.carrier, w ∈ ι '' M.carrier := by
    intro w hw
    by_contra hnw
    exact hNoEsc ⟨w, hw, hnw⟩

  have hNoBdryFace_W : ∀ f_W : Finset (Fin W.n), ¬ W.isBdryFace f_W := by
    intro f_W hf_W
    let b : Fin W.n → ℝ := fun i => if i ∈ f_W then 1 / 3 else 0
    have hb_mem : b ∈ W.bdryCarrier := by
      refine ⟨f_W, hf_W, ?_, ?_, ?_⟩
      · intro i; dsimp only [b]; split_ifs <;> norm_num
      · have hsub : (∑ i : Fin W.n, b i) = ∑ i ∈ f_W, (1 / 3 : ℝ) := by
          dsimp only [b]
          rw [← Finset.sum_filter]
          congr 1; ext i; simp
        rw [hsub, Finset.sum_const, nsmul_eq_mul, hf_W.1]; norm_num
      · intro i hi; dsimp only [b]; exact if_neg hi
    rw [hBdry_W] at hb_mem
    exact hb_mem

  have hwb_W : w_b ∈ W.carrier := hSub_W ⟨c_f, hcf_carr, rfl⟩
  rcases hwb_W with ⟨t_W, ht_W, hwb_t⟩
  have hex_vW : ∃ v_W ∈ zhTetFinset t_W, 0 < w_b v_W := by
    by_contra hAllLe
    push_neg at hAllLe
    have hsum0 : (∑ i : Fin W.n, w_b i) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      by_cases hi : i ∈ zhTetFinset t_W
      · exact le_antisymm (hAllLe i hi) (hwb_t.1 i)
      · exact hwb_t.2.2 i hi
    linarith [hwb_t.2.1]
  rcases hex_vW with ⟨v_W, hv_W_mem, hwb_pos⟩
  have hwb_star : w_b ∈ W.closedStar v_W := ⟨t_W, ht_W, hv_W_mem, hwb_t⟩
  obtain ⟨φ_v, ψ_v, _hCont_φv, hPA_ψv, _hPA_tet, hMaps_φv, hMaps_ψv,
    hLeft_φv, hRight_φv, _hφv_0, hφv_bdry⟩ :=
    (hPL_W.2.2.2.2.2.2 v_W).1 (fun f_W hf_W _ => hNoBdryFace_W f_W hf_W)
  let x_b : R3 := φ_v w_b
  have hxb_cube : x_b ∈ closedCube3 1 := hMaps_φv hwb_star
  have hxb_open : x_b ∈ openCube3 1 := by
    by_contra hnot
    have hxb_bdry : x_b ∈ closedCube3 1 \ openCube3 1 := ⟨hxb_cube, hnot⟩
    rw [← hφv_bdry] at hxb_bdry
    rcases hxb_bdry with ⟨w', ⟨hw'_star, hw'_zero⟩, hφ_eq⟩
    have hw'_eq : w' = w_b := by
      calc w' = ψ_v (φ_v w') := (hLeft_φv w' hw'_star).symm
        _ = ψ_v x_b := by rw [hφ_eq]
        _ = w_b := hLeft_φv w_b hwb_star
    rw [hw'_eq] at hw'_zero
    linarith

  let V' : Set (Fin W.n → ℝ) := V ∩ (ι '' K_other)ᶜ
  have hOpen_V' : IsOpen V' := hOpen_V.inter hClosed_imgK.isOpen_compl
  have hψ_xb_V' : ψ_v x_b ∈ V' := by
    rw [hLeft_φv w_b hwb_star]
    exact ⟨hwb_V, hwb_not_imgK⟩
  obtain ⟨U_x, hOpen_Ux, hxb_Ux, hUx_sub⟩ :=
    continuousOn_iff.mp hPA_ψv.1 x_b hxb_cube V' hOpen_V' hψ_xb_V'
  obtain ⟨δ_x, hδx_pos, hBall_Ux⟩ := Metric.isOpen_iff.mp hOpen_Ux x_b hxb_Ux

  let η_cube : ℝ := (1 - max (max (|x_b 0|) (|x_b 1|)) (|x_b 2|)) / 2
  have hmax_lt1 : max (max (|x_b 0|) (|x_b 1|)) (|x_b 2|) < 1 :=
    max_lt (max_lt (hxb_open 0) (hxb_open 1)) (hxb_open 2)
  have hη_pos : 0 < η_cube := by dsimp only [η_cube]; linarith
  let r₁ : ℝ := min η_cube (δ_x / 4)
  have hr₁_pos : 0 < r₁ := lt_min hη_pos (by linarith)
  have hr₁_le_η : r₁ ≤ η_cube := min_le_left _ _
  have hr₁_le_δ : r₁ ≤ δ_x / 4 := min_le_right _ _

  let E_b : R3 →ᵃ[ℝ] R3 :=
    (r₁ • LinearMap.id (R := ℝ) (M := R3)).toAffineMap + AffineMap.const ℝ R3 x_b
  have hEb_eval : ∀ u : R3, E_b u = r₁ • u + x_b := fun _ => rfl
  have hMaps_Eb : Set.MapsTo E_b (closedCube3 1) (closedCube3 1) := by
    intro u hu i
    rw [hEb_eval]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hui : |u i| ≤ 1 := hu i
    have hxi_le : |x_b i| ≤ max (max (|x_b 0|) (|x_b 1|)) (|x_b 2|) := by
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_max_right _ _
    calc |r₁ * u i + x_b i|
      _ ≤ |r₁ * u i| + |x_b i| := abs_add_le _ _
      _ = r₁ * |u i| + |x_b i| := by rw [abs_mul, abs_of_pos hr₁_pos]
      _ ≤ r₁ * 1 + max (max (|x_b 0|) (|x_b 1|)) (|x_b 2|) :=
        add_le_add (mul_le_mul_of_nonneg_left hui hr₁_pos.le) hxi_le
      _ ≤ 1 := by dsimp only [η_cube] at hr₁_le_η; linarith

  have hEb_ball : ∀ u ∈ closedCube3 1, E_b u ∈ Metric.ball x_b δ_x := by
    intro u hu
    rw [Metric.mem_ball, dist_eq_norm, hEb_eval, add_sub_cancel_right]
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ 1 := by
      intro i; have hi := hu i; have h0 := abs_nonneg (u i); nlinarith
    have hnorm_sq : ‖r₁ • u‖ ^ 2 = ∑ i : Fin 3, ‖(r₁ • u).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (r₁ • u)
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖(r₁ • u).ofLp 0‖ ^ 2 = r₁ ^ 2 * |u 0| ^ 2 := by simp [Real.norm_eq_abs, mul_pow]
    have h1' : ‖(r₁ • u).ofLp 1‖ ^ 2 = r₁ ^ 2 * |u 1| ^ 2 := by simp [Real.norm_eq_abs, mul_pow]
    have h2' : ‖(r₁ • u).ofLp 2‖ ^ 2 = r₁ ^ 2 * |u 2| ^ 2 := by simp [Real.norm_eq_abs, mul_pow]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nn : 0 ≤ ‖r₁ • u‖ := norm_nonneg _
    nlinarith

  have hSub_tet : ∀ u ∈ closedCube3 1,
      L_tm (ψ_v (E_b u)) ∈ stdTetSet3 ∧ ι (E_tm (L_tm (ψ_v (E_b u)))) = ψ_v (E_b u) := by
    intro u hu
    have hV' : ψ_v (E_b u) ∈ V' :=
      hUx_sub ⟨hBall_Ux (hEb_ball u hu), hMaps_Eb hu⟩
    have hW_mem : ψ_v (E_b u) ∈ W.carrier := by
      rcases hMaps_ψv (hMaps_Eb hu) with ⟨t, ht, _, hw_t⟩
      exact ⟨t, ht, hw_t⟩
    have hM_img : ψ_v (E_b u) ∈ ι '' M.carrier := hSub_V (ψ_v (E_b u)) ⟨hV'.1, hW_mem⟩
    rcases hM_img with ⟨z, hz_carr, hz_eq⟩
    have hznK : z ∉ K_other := fun hzK => hV'.2 ⟨z, hzK, hz_eq⟩
    have hz_tm : z ∈ zhSimplexCarrier M.n (zhTetFinset t_m) :=
      (hCarr_split z hz_carr).resolve_right hznK
    obtain ⟨hu'_std, hEtm_u'⟩ := hπ_simplex z hz_tm
    have hι_u' : ι (E_tm (π_tm z)) = ψ_v (E_b u) := by rw [hEtm_u', hz_eq]
    have hL_eq : L_tm (ψ_v (E_b u)) = π_tm z := by
      rw [← hι_u', hLtm_left]
    rw [hL_eq]
    exact ⟨hu'_std, hι_u'⟩

  
  let G_post : (Fin W.n → ℝ) →ᵃ[ℝ] R3 :=
    L_tm + AffineMap.const ℝ (Fin W.n → ℝ) (- u_c)
  have hGpost_eval : ∀ w : Fin W.n → ℝ, G_post w = L_tm w - u_c := by
    intro w
    change L_tm w + - u_c = L_tm w - u_c
    rw [sub_eq_add_neg]
  let g : R3 → R3 := fun u => G_post (ψ_v (E_b u))
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    have hEb0 : E_b 0 = x_b := by rw [hEb_eval]; simp
    rw [hGpost_eval, hEb0, hLeft_φv w_b hwb_star, hLtm_wb, sub_self]

  have hInj_g : Set.InjOn g (closedCube3 1) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    dsimp only [g] at hEq
    rw [hGpost_eval, hGpost_eval] at hEq
    have hL_eq : L_tm (ψ_v (E_b u₁)) = L_tm (ψ_v (E_b u₂)) := by
      calc L_tm (ψ_v (E_b u₁)) = (L_tm (ψ_v (E_b u₁)) - u_c) + u_c := (sub_add_cancel _ _).symm
        _ = (L_tm (ψ_v (E_b u₂)) - u_c) + u_c := by rw [hEq]
        _ = L_tm (ψ_v (E_b u₂)) := sub_add_cancel _ _
    have hψ_eq : ψ_v (E_b u₁) = ψ_v (E_b u₂) := by
      rw [← (hSub_tet u₁ hu₁).2, hL_eq, (hSub_tet u₂ hu₂).2]
    have hEb_eq : E_b u₁ = E_b u₂ := by
      calc E_b u₁ = φ_v (ψ_v (E_b u₁)) := (hRight_φv _ (hMaps_Eb hu₁)).symm
        _ = φ_v (ψ_v (E_b u₂)) := congrArg φ_v hψ_eq
        _ = E_b u₂ := hRight_φv _ (hMaps_Eb hu₂)
    ext i
    have hi : (E_b u₁) i = (E_b u₂) i := congrArg (fun z : R3 => z i) hEb_eq
    simp only [hEb_eval, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
    have hsub0 : r₁ * (u₁ i - u₂ i) = 0 := by linarith
    have hd : u₁ i - u₂ i = 0 := (mul_eq_zero.mp hsub0).resolve_left hr₁_pos.ne'
    linarith

  have hCont_ψEb : ContinuousOn (fun u => ψ_v (E_b u)) (closedCube3 1) :=
    hPA_ψv.1.comp E_b.continuous_of_finiteDimensional.continuousOn hMaps_Eb
  have hCont_g : ContinuousOn g (closedCube3 1) :=
    G_post.continuous_of_finiteDimensional.comp_continuousOn hCont_ψEb

  rcases hPA_ψv.2 with ⟨cells_ψ, hPart_ψ, hAff_ψ⟩
  let planes_Eb : List (R3 × ℝ) :=
    (cells_ψ.flatten).map (fun q : R3 × ℝ => (r₁ • q.1, q.2 - inner ℝ q.1 x_b))
  have hInner_pb : ∀ (q : R3 × ℝ) (u : R3),
      inner ℝ (r₁ • q.1) u ≤ q.2 - inner ℝ q.1 x_b ↔ inner ℝ q.1 (E_b u) ≤ q.2 := by
    intro q u
    rw [hEb_eval, real_inner_smul_left, inner_add_right, real_inner_smul_right]
    constructor <;> intro h <;> linarith
  obtain ⟨cells_g, hPart_g, hSign_g⟩ := hCubePart 1 zero_lt_one planes_Eb
  have hAff_g : ∀ C ∈ cells_g, ∃ A_C : R3 →ᵃ[ℝ] R3, Set.EqOn g A_C (polyCellSet C) := by
    intro C hC
    obtain ⟨u₀, hu₀_int⟩ := hPart_g.1 C hC
    have hu₀_C : u₀ ∈ polyCellSet C := interior_subset hu₀_int
    obtain ⟨δ₀, hδ₀_pos, hBall_int⟩ := Metric.isOpen_iff.mp isOpen_interior u₀ hu₀_int
    have hu₀_cube : u₀ ∈ closedCube3 1 := by
      rw [hPart_g.2.2]
      exact ⟨C, hC, hu₀_C⟩
    have hEb_u₀_cube : E_b u₀ ∈ closedCube3 1 := hMaps_Eb hu₀_cube
    rw [hPart_ψ.2.2] at hEb_u₀_cube
    rcases hEb_u₀_cube with ⟨H₀, hH₀, hEb_u₀_H₀⟩
    have hMaps_C_H₀ : ∀ u ∈ polyCellSet C, E_b u ∈ polyCellSet H₀ := by
      intro u hu q hq
      let n' : R3 := r₁ • q.1
      let d' : ℝ := q.2 - inner ℝ q.1 x_b
      have hp_mem : (n', d') ∈ planes_Eb :=
        List.mem_map.mpr ⟨q, List.mem_flatten.mpr ⟨H₀, hH₀, hq⟩, rfl⟩
      rcases hSign_g C hC (n', d') hp_mem with hLe | hGe
      · exact (hInner_pb q u).mp (hLe u hu)
      · have hu₀_le : inner ℝ n' u₀ ≤ d' := (hInner_pb q u₀).mpr (hEb_u₀_H₀ q hq)
        have hu₀_ge : d' ≤ inner ℝ n' u₀ := hGe u₀ hu₀_C
        have hu₀_eq : inner ℝ n' u₀ = d' := le_antisymm hu₀_le hu₀_ge
        let c : ℝ := δ₀ / (2 * (‖u - u₀‖ + 1))
        have hden_pos : 0 < 2 * (‖u - u₀‖ + 1) := by linarith [norm_nonneg (u - u₀)]
        have hc_pos : 0 < c := div_pos hδ₀_pos hden_pos
        let u' : R3 := u₀ - c • (u - u₀)
        have hu'_ball : u' ∈ Metric.ball u₀ δ₀ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : u' - u₀ = -(c • (u - u₀)) := by dsimp only [u']; abel
          rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hc_pos.le]
          dsimp only [c]
          have h1 : δ₀ / (2 * (‖u - u₀‖ + 1)) * ‖u - u₀‖ <
              δ₀ / (2 * (‖u - u₀‖ + 1)) * (2 * (‖u - u₀‖ + 1)) := by
            refine mul_lt_mul_of_pos_left ?_ hc_pos
            linarith [norm_nonneg (u - u₀)]
          rwa [div_mul_cancel₀ δ₀ hden_pos.ne'] at h1
        have hu'_C : u' ∈ polyCellSet C := interior_subset (hBall_int hu'_ball)
        have hu'_ge : d' ≤ inner ℝ n' u' := hGe u' hu'_C
        have hexp : inner ℝ n' u' = d' - c * (inner ℝ n' u - d') := by
          dsimp only [u']
          rw [inner_sub_right, real_inner_smul_right, inner_sub_right, hu₀_eq]
        rw [hexp] at hu'_ge
        have hmul_nonpos : c * (inner ℝ n' u - d') ≤ 0 := by linarith
        have h_le_d' : inner ℝ n' u ≤ d' := by
          by_contra hgt
          push_neg at hgt
          linarith [mul_pos hc_pos (sub_pos.mpr hgt)]
        exact (hInner_pb q u).mp h_le_d'
    obtain ⟨B_H₀, hEq_B⟩ := hAff_ψ H₀ hH₀
    refine ⟨G_post.comp (B_H₀.comp E_b), ?_⟩
    intro u hu
    dsimp only [g, AffineMap.comp_apply]
    rw [hEq_B (hMaps_C_H₀ u hu)]

  have hPA_g : IsPiecewiseAffineMapOn (closedCube3 1) g :=
    ⟨hCont_g, cells_g, hPart_g, hAff_g⟩
  obtain ⟨r_b, hrb_pos, hrb_sub⟩ := hPAOpen g hPA_g hInj_g hg0

  have hShift_std : ∀ v ∈ openCube3 r_b, u_c + v ∈ stdTetSet3 := by
    intro v hv
    rcases hrb_sub hv with ⟨u, hu_cube, rfl⟩
    have heq : u_c + g u = L_tm (ψ_v (E_b u)) := by
      dsimp only [g]
      rw [hGpost_eval, add_sub_cancel]
    rw [heq]
    exact (hSub_tet u hu_cube).1

  rcases huc_bdry with hsum1 | h0 | h1 | h2
  · let v : R3 := BraidClosure.mkR3 (r_b / 2) (r_b / 2) (r_b / 2)
    have hv_open : v ∈ openCube3 r_b := by
      intro i
      fin_cases i
      · change |v 0| < r_b; rw [hMkR3_0, abs_of_pos (by linarith)]; linarith
      · change |v 1| < r_b; rw [hMkR3_1, abs_of_pos (by linarith)]; linarith
      · change |v 2| < r_b; rw [hMkR3_2, abs_of_pos (by linarith)]; linarith
    have hmem := hShift_std v hv_open
    have hle := hmem.2.2.2
    simp only [PiLp.add_apply, v, hMkR3_0, hMkR3_1, hMkR3_2] at hle
    linarith
  · let v : R3 := BraidClosure.mkR3 (-(r_b / 2)) 0 0
    have hv_open : v ∈ openCube3 r_b := by
      intro i
      fin_cases i
      · change |v 0| < r_b; rw [hMkR3_0, abs_neg, abs_of_pos (by linarith)]; linarith
      · change |v 1| < r_b; rw [hMkR3_1, abs_zero]; exact hrb_pos
      · change |v 2| < r_b; rw [hMkR3_2, abs_zero]; exact hrb_pos
    have hmem := hShift_std v hv_open
    have hge := hmem.1
    simp only [PiLp.add_apply, v, hMkR3_0] at hge
    linarith
  · let v : R3 := BraidClosure.mkR3 0 (-(r_b / 2)) 0
    have hv_open : v ∈ openCube3 r_b := by
      intro i
      fin_cases i
      · change |v 0| < r_b; rw [hMkR3_0, abs_zero]; exact hrb_pos
      · change |v 1| < r_b; rw [hMkR3_1, abs_neg, abs_of_pos (by linarith)]; linarith
      · change |v 2| < r_b; rw [hMkR3_2, abs_zero]; exact hrb_pos
    have hmem := hShift_std v hv_open
    have hge := hmem.2.1
    simp only [PiLp.add_apply, v, hMkR3_1] at hge
    linarith
  · let v : R3 := BraidClosure.mkR3 0 0 (-(r_b / 2))
    have hv_open : v ∈ openCube3 r_b := by
      intro i
      fin_cases i
      · change |v 0| < r_b; rw [hMkR3_0, abs_zero]; exact hrb_pos
      · change |v 1| < r_b; rw [hMkR3_1, abs_zero]; exact hrb_pos
      · change |v 2| < r_b; rw [hMkR3_2, abs_neg, abs_of_pos (by linarith)]; linarith
    have hmem := hShift_std v hv_open
    have hge := hmem.2.2.1
    simp only [PiLp.add_apply, v, hMkR3_2] at hge
    linarith


theorem c2is_pa_cube_inj_open_nhds_and_slab_inclusion : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus S_mid₁ : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g'₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (r₂ r₃ : ℝ),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      let B_slab_neg := closedBox3 (BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2))
      let B_slab_pos := closedBox3 (BraidClosure.mkR3 (1 / 8) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2))
      3 / 8 < r₂ →
      r₂ < r₃ →
      IsZHOrientablePLMan3 W₁₁ →
      IsFC1CombMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      IsFC1CombMan3 M₁_ext →
      Set.InjOn ι₁_ext M₁_ext.carrier →
      IsCompact X₁ →
      Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) →
      ι₁_ext '' M₁_ext.carrier =
        W₁₁.carrier \ (X₁ \ (ι₁_ext '' (T'_minus ∪ T'_plus)) ∪
          zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      IsClosed T'_minus →
      IsClosed T'_plus →
      IsClosed S_mid₁ →
      Disjoint T'_minus T'_plus →
      Disjoint T'_minus S_mid₁ →
      Disjoint T'_plus S_mid₁ →
      M₁_ext.bdryCarrier = T'_minus ∪ T'_plus ∪ S_mid₁ →
      ContinuousOn g'₁_slab X₁ →
      ContinuousOn g'₁_slab_inv P₁ →
      Set.MapsTo g'₁_slab X₁ P₁ →
      Set.MapsTo g'₁_slab_inv P₁ X₁ →
      (∀ w ∈ X₁, g'₁_slab_inv (g'₁_slab w) = w) →
      (∀ q ∈ P₁, g'₁_slab (g'₁_slab_inv q) = q) →
      g'₁_slab '' (ι₁_ext '' T'_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      g'₁_slab '' (ι₁_ext '' T'_plus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} →
      IsZHChartPAOn B_slab_neg (g'₁_slab_inv ∘ torus3Proj) →
      IsZHChartPAOn B_slab_pos (g'₁_slab_inv ∘ torus3Proj) →
      X₁ ⊆ W₁₁.carrier :=
by
  classical
  intro hArr W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus S_mid₁
    g'₁_slab g'₁_slab_inv r₂ r₃ P₁ B_slab_neg B_slab_pos
    hr₂ hr₂₃ hPL_W _hFC1_W hBdry_W hFC1_M hInj_ι _hComp_X₁ hDisj_X₁_r₃
    hImg_M hInter_X₁_M hClosed_Tm hClosed_Tp hClosed_Sm
    hDisj_Tm_Tp hDisj_Tm_Sm _hDisj_Tp_Sm hBdry_M
    hCont_g hCont_ginv hMaps_g hMaps_ginv hLeft_g hRight_g
    hImg_Tm hImg_Tp hPA_neg hPA_pos

  letI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hCov_mk : IsCoveringMap (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  have hOpen_mk : IsOpenMap (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    hCov_mk.isOpenMap
  have hCont_mk : Continuous (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    hCov_mk.continuous

  have hCubePart := global_pl_comp_arrangement_and_hull_push.2.1
  have hPAOpen :=
    c2is_pa_cube_inj_zero_open_nhd hArr c2is_punctured_cube_bdry_preconnected_and_dense
  obtain ⟨hPAPull, hPAComp, hPASlab⟩ :=
    c2is_zh_chart_pa_pullback_and_periodic_slab hCubePart
  have hBdryNotInt := c2is_comb_bdry_not_ambient_interior hCubePart hPAOpen

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_torus : Continuous torus3Proj :=
    (hCont_mk.comp (hCont_coord 0)).prodMk
      ((hCont_mk.comp (hCont_coord 1)).prodMk (hCont_mk.comp (hCont_coord 2)))

  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c :=
    fun a b c => by simp [BraidClosure.mkR3]

  have hMk_sub_int : ∀ (t : ℝ) (k : ℤ),
      (QuotientAddGroup.mk (t - (k : ℝ)) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk t := by
    intro t k
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨k, by simp⟩

  have hMk_add_int : ∀ (t : ℝ) (k : ℤ),
      (QuotientAddGroup.mk (t + (k : ℝ)) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk t := by
    intro t k
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-k, by simp⟩

  have hMk_eq_int : ∀ {a b : ℝ},
      (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk b →
      ∃ k : ℤ, b - a = (k : ℝ) := by
    intro a b h
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
    rcases h with ⟨k, hk⟩
    have hk' : (k : ℝ) = -a + b := by simpa using hk
    exact ⟨k, by linarith⟩

  have hTorus_sub_int : ∀ (x : R3) (k m₁ m₂ : ℤ),
      torus3Proj (x - BraidClosure.mkR3 (k : ℝ) (m₁ : ℝ) (m₂ : ℝ)) = torus3Proj x := by
    intro x k m₁ m₂
    unfold torus3Proj
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa [PiLp.sub_apply, hMkR3_0] using hMk_sub_int (x 0) k
    · simpa [PiLp.sub_apply, hMkR3_1] using hMk_sub_int (x 1) m₁
    · simpa [PiLp.sub_apply, hMkR3_2] using hMk_sub_int (x 2) m₂

  have hTorus_add_int : ∀ (x : R3) (k m₁ m₂ : ℤ),
      torus3Proj (x + BraidClosure.mkR3 (k : ℝ) (m₁ : ℝ) (m₂ : ℝ)) = torus3Proj x := by
    intro x k m₁ m₂
    unfold torus3Proj
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa [PiLp.add_apply, hMkR3_0] using hMk_add_int (x 0) k
    · simpa [PiLp.add_apply, hMkR3_1] using hMk_add_int (x 1) m₁
    · simpa [PiLp.add_apply, hMkR3_2] using hMk_add_int (x 2) m₂

  
  have hClosed_simp : ∀ {n : ℕ} (s : Finset (Fin n)), IsClosed (zhSimplexCarrier n s) := by
    intro n s
    have hEq : zhSimplexCarrier n s =
        (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
        ({w : Fin n → ℝ | (∑ i : Fin n, w i) = 1} ∩
         ⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0}) := by
      ext w; simp [zhSimplexCarrier]
    rw [hEq]
    refine IsClosed.inter
      (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i)))
      (IsClosed.inter
        (isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const)
        (isClosed_iInter (fun i => ?_)))
    by_cases hi : i ∈ s
    · have hsub : {w : Fin n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
      rw [hsub]; exact isClosed_univ
    · have hsub : {w : Fin n → ℝ | i ∉ s → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
        ext w; simp [hi]
      rw [hsub]
      exact isClosed_eq (continuous_apply i)
        (continuous_const : Continuous (fun _ : Fin n → ℝ => (0 : ℝ)))

  have hComp_simp : ∀ {n : ℕ} (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1)))
      (hClosed_simp s) ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    have hle : w i ≤ ∑ j : Fin n, w j :=
      Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    linarith [hw.2.1]

  have hComp_carr : ∀ K : ZHCombMan3, IsCompact K.carrier := by
    intro K
    suffices hList : ∀ L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        IsCompact {w : Fin K.n → ℝ | ∃ t ∈ L, w ∈ zhSimplexCarrier K.n (zhTetFinset t)} from
      hList K.tets
    intro L
    induction L with
    | nil =>
        convert isCompact_empty using 1; ext w; simp
    | cons t ts ih =>
        have hSet : {w : Fin K.n → ℝ | ∃ τ ∈ t :: ts, w ∈ zhSimplexCarrier K.n (zhTetFinset τ)} =
            zhSimplexCarrier K.n (zhTetFinset t) ∪
            {w : Fin K.n → ℝ | ∃ τ ∈ ts, w ∈ zhSimplexCarrier K.n (zhTetFinset τ)} := by
          ext w; simp [List.mem_cons, exists_eq_or_imp]
        rw [hSet]
        exact (hComp_simp (zhTetFinset t)).union ih

  have hBdry_sub_carr : ∀ K : ZHCombMan3, K.bdryCarrier ⊆ K.carrier := by
    intro K z hz
    rcases hz with ⟨f, hf_bdry, hz_f⟩
    have hpos : 0 < (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hf_bdry.2]; omega
    rcases List.length_pos_iff_exists_mem.mp hpos with ⟨t, ht_filt⟩
    have ht_mem : t ∈ K.tets := (List.mem_filter.mp ht_filt).1
    have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_filt).2
    exact ⟨t, ht_mem, hz_f.1, hz_f.2.1, fun i hi => hz_f.2.2 i (fun hif => hi (hf_sub hif))⟩

  have hClosed_stdTet : IsClosed stdTetSet3 := by
    have hEq : stdTetSet3 =
        {u : R3 | 0 ≤ u 0} ∩ ({u : R3 | 0 ≤ u 1} ∩
        ({u : R3 | 0 ≤ u 2} ∩ {u : R3 | u 0 + u 1 + u 2 ≤ 1})) := by
      ext u; simp [stdTetSet3, and_assoc]
    rw [hEq]
    exact (isClosed_le continuous_const (hCont_coord 0)).inter
      ((isClosed_le continuous_const (hCont_coord 1)).inter
        ((isClosed_le continuous_const (hCont_coord 2)).inter
          (isClosed_le (((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2))
            continuous_const)))

  have hComp_stdTet : IsCompact stdTetSet3 := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed_stdTet ?_
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = (u 0) ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = (u 1) ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = (u 2) ^ 2 := by simp [Real.norm_eq_abs]
    rcases hu with ⟨hu0, hu1, hu2, husum⟩
    have hnorm_nn : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  have hCont_homR3 : Continuous (fun v : R3 => (1 - r₃) • wtBary3 + r₃ • v) :=
    (continuous_const : Continuous (fun _ : R3 => (1 - r₃) • wtBary3)).add
      ((continuous_const : Continuous (fun _ : R3 => r₃)).smul
        (continuous_id : Continuous (fun v : R3 => v)))

  have hCont_tetEmbed : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
    refine continuous_pi (fun i => ?_)
    have hEq : (fun u : R3 => zhStdTetEmbed W₁₁.n t₀ u i) =
        fun u : R3 =>
          (1 - u 0 - u 1 - u 2) * (Pi.single (M := fun _ : Fin W₁₁.n => ℝ) t₀.1 1 i) +
          u 0 * (Pi.single (M := fun _ : Fin W₁₁.n => ℝ) t₀.2.1 1 i) +
          u 1 * (Pi.single (M := fun _ : Fin W₁₁.n => ℝ) t₀.2.2.1 1 i) +
          u 2 * (Pi.single (M := fun _ : Fin W₁₁.n => ℝ) t₀.2.2.2 1 i) := by
      ext u
      simp [zhStdTetEmbed, zhTetBaryComb]
    rw [hEq]
    exact ((((((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub (hCont_coord 2)).mul
      continuous_const).add ((hCont_coord 0).mul continuous_const)).add
        ((hCont_coord 1).mul continuous_const)).add ((hCont_coord 2).mul continuous_const)

  let B : Set (Fin W₁₁.n → ℝ) := ι₁_ext '' (T'_minus ∪ T'_plus)
  let O_slab : Set (Fin W₁₁.n → ℝ) := (X₁ \ B) ∩ W₁₁.carrier
  let K_r2 : Set (Fin W₁₁.n → ℝ) := zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂
  let K_r3 : Set (Fin W₁₁.n → ℝ) := zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃
  let C_avoid : Set (Fin W₁₁.n → ℝ) := (ι₁_ext '' M₁_ext.carrier) ∪ K_r3

  have hComp_Kr3 : IsCompact K_r3 := by
    have hHomEq : wtClosedHomTet r₃ = (fun v : R3 => (1 - r₃) • wtBary3 + r₃ • v) '' stdTetSet3 := by
      ext u; simp [wtClosedHomTet, eq_comm]
    dsimp only [K_r3]
    rw [hHomEq]
    exact (hComp_stdTet.image hCont_homR3).image hCont_tetEmbed

  have hClosed_Kr3 : IsClosed K_r3 := hComp_Kr3.isClosed
  have hClosed_W : IsClosed W₁₁.carrier := (hComp_carr W₁₁).isClosed
  have hComp_Cavoid : IsCompact C_avoid :=
    ((hComp_carr M₁_ext).image (LinearMap.continuous_of_finiteDimensional ι₁_ext)).union hComp_Kr3
  have hClosed_Cavoid : IsClosed C_avoid := hComp_Cavoid.isClosed

  
  have hStd_conv : Convex ℝ stdTetSet3 := by
    intro u hu v hv a b ha hb hab
    simp only [stdTetSet3, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

  have hBary_mem : wtBary3 ∈ stdTetSet3 := by
    simp [wtBary3, stdTetSet3, BraidClosure.mkR3]; norm_num

  have hHom_r2_sub_r3 : wtOpenHomTet r₂ ⊆ wtClosedHomTet r₃ := by
    rintro u ⟨v₀, hv₀, rfl⟩
    have hr3_pos : (0 : ℝ) < r₃ := by linarith
    have hv₀_std : v₀ ∈ stdTetSet3 := ⟨hv₀.1.le, hv₀.2.1.le, hv₀.2.2.1.le, hv₀.2.2.2.le⟩
    let v : R3 := ((r₃ - r₂) / r₃) • wtBary3 + (r₂ / r₃) • v₀
    have hv_mem : v ∈ stdTetSet3 := by
      refine hStd_conv hBary_mem hv₀_std ?_ ?_ ?_
      · exact div_nonneg (by linarith) hr3_pos.le
      · exact div_nonneg (by linarith) hr3_pos.le
      · field_simp [hr3_pos.ne']; ring
    refine ⟨v, hv_mem, ?_⟩
    ext k
    simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hr3_pos.ne']; ring

  have hKr2_sub_Kr3 : K_r2 ⊆ K_r3 := Set.image_mono hHom_r2_sub_r3

  have hB_sub_X1 : B ⊆ X₁ := by
    dsimp only [B]
    rw [← hInter_X₁_M]
    exact Set.inter_subset_left

  have hImgM_sub_W : ι₁_ext '' M₁_ext.carrier ⊆ W₁₁.carrier := by
    rw [hImg_M]; exact Set.diff_subset

  have hOslab_eq : O_slab = W₁₁.carrier ∩ C_avoidᶜ := by
    ext w
    constructor
    · rintro ⟨⟨hwX, hwnB⟩, hwW⟩
      refine ⟨hwW, ?_⟩
      rintro (hwM | hwKr3)
      · have hwB : w ∈ B := by
          dsimp only [B]; rw [← hInter_X₁_M]; exact ⟨hwX, hwM⟩
        exact hwnB hwB
      · exact Set.disjoint_left.mp hDisj_X₁_r₃ hwX hwKr3
    · rintro ⟨hwW, hwnC⟩
      have hwnM : w ∉ ι₁_ext '' M₁_ext.carrier := fun h => hwnC (Or.inl h)
      have hwnKr3 : w ∉ K_r3 := fun h => hwnC (Or.inr h)
      rw [hImg_M] at hwnM
      have hw_union : w ∈ (X₁ \ B) ∪ K_r2 := by
        by_contra hnot
        exact hwnM ⟨hwW, hnot⟩
      rcases hw_union with hwXB | hwKr2
      · exact ⟨hwXB, hwW⟩
      · exact False.elim (hwnKr3 (hKr2_sub_Kr3 hwKr2))

  
  have hOslab_nonempty : O_slab.Nonempty := by
    let x_m0 : R3 := BraidClosure.mkR3 (-(1 / 8 : ℝ)) 0 0
    have hxm0_mem : x_m0 ∈ {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} := by
      refine ⟨fun i => ?_, by simp [x_m0, hMkR3_0]⟩
      fin_cases i <;> simp [x_m0, hMkR3_0, hMkR3_1, hMkR3_2] <;> norm_num
    have hq_mem : torus3Proj x_m0 ∈ g'₁_slab '' (ι₁_ext '' T'_minus) := by
      rw [hImg_Tm]; exact ⟨x_m0, hxm0_mem, rfl⟩
    rcases hq_mem with ⟨_, ⟨z₀, hz₀_Tm, rfl⟩, _⟩
    have hz₀_bdry : z₀ ∈ M₁_ext.bdryCarrier := by
      rw [hBdry_M]; exact Or.inl (Or.inl hz₀_Tm)
    rcases hz₀_bdry with ⟨f, hf_bdry, hz₀_f⟩
    have hConv_f : Convex ℝ (zhSimplexCarrier M₁_ext.n f) := by
      intro u hu v hv a b ha hb hab
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hu.2.1, hv.2.1]; linarith
      · intro i hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu.2.2 i hi, hv.2.2 i hi]
        ring
    have hf_sub_bdry : zhSimplexCarrier M₁_ext.n f ⊆ T'_minus ∪ (T'_plus ∪ S_mid₁) := by
      intro z hz
      have hzb : z ∈ M₁_ext.bdryCarrier := ⟨f, hf_bdry, hz⟩
      rw [hBdry_M] at hzb
      rcases hzb with (hm | hp) | hs
      · exact Or.inl hm
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr hs)
    have hf_disj_inter : zhSimplexCarrier M₁_ext.n f ∩ (T'_minus ∩ (T'_plus ∪ S_mid₁)) = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hzm, hzp | hzs⟩
      · exact Set.disjoint_left.mp hDisj_Tm_Tp hzm hzp
      · exact Set.disjoint_left.mp hDisj_Tm_Sm hzm hzs
    have hf_cases : zhSimplexCarrier M₁_ext.n f ⊆ T'_minus ∨
        zhSimplexCarrier M₁_ext.n f ⊆ T'_plus ∪ S_mid₁ :=
      (isPreconnected_iff_subset_of_disjoint_closed.mp hConv_f.isPreconnected)
        T'_minus (T'_plus ∪ S_mid₁) hClosed_Tm (hClosed_Tp.union hClosed_Sm)
        hf_sub_bdry hf_disj_inter
    have hf_sub_Tm : zhSimplexCarrier M₁_ext.n f ⊆ T'_minus := by
      rcases hf_cases with h1 | h2
      · exact h1
      · exfalso
        rcases h2 hz₀_f with hzp | hzs
        · exact Set.disjoint_left.mp hDisj_Tm_Tp hz₀_Tm hzp
        · exact Set.disjoint_left.mp hDisj_Tm_Sm hz₀_Tm hzs
    obtain ⟨c_f, hcf_f, hcf_ext⟩ :=
      hBdryNotInt W₁₁ M₁_ext ι₁_ext f hPL_W hBdry_W hFC1_M hInj_ι hImgM_sub_W hf_bdry
    have hcf_B : ι₁_ext c_f ∈ B := ⟨c_f, Or.inl (hf_sub_Tm hcf_f), rfl⟩
    have hcf_Kr3c : ι₁_ext c_f ∈ K_r3ᶜ :=
      fun hKr3 => Set.disjoint_left.mp hDisj_X₁_r₃ (hB_sub_X1 hcf_B) hKr3
    obtain ⟨w_in, ⟨hw_Kr3c, hw_W⟩, hw_notM⟩ :=
      hcf_ext K_r3ᶜ hClosed_Kr3.isOpen_compl hcf_Kr3c
    refine ⟨w_in, ?_⟩
    rw [hOslab_eq]
    refine ⟨hw_W, ?_⟩
    rintro (hwM | hwKr3)
    · exact hw_notM hwM
    · exact hw_Kr3c hwKr3

  
  let dP₁ : Set Torus3 :=
    torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} ∪
    torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)}
  let Ω_int : Set R3 :=
    {y : R3 | (1 / 8 : ℝ) < y 0 ∧ y 0 < 7 / 8 ∧ |y 1| ≤ 1 / 2 ∧ |y 2| ≤ 1 / 2}

  have hImg_B_dP1 : g'₁_slab '' B = dP₁ := by
    dsimp only [B, dP₁]
    rw [Set.image_union, Set.image_union, hImg_Tm, hImg_Tp]

  have hg_mem_B_iff : ∀ w ∈ X₁, w ∈ B ↔ g'₁_slab w ∈ dP₁ := by
    intro w hwX
    rw [← hImg_B_dP1]
    constructor
    · exact fun hwB => ⟨w, hwB, rfl⟩
    · rintro ⟨w', hw'B, hEq⟩
      have hw'X : w' ∈ X₁ := hB_sub_X1 hw'B
      have heq_w : w' = w := by
        calc w' = g'₁_slab_inv (g'₁_slab w') := (hLeft_g w' hw'X).symm
          _ = g'₁_slab_inv (g'₁_slab w) := by rw [hEq]
          _ = w := hLeft_g w hwX
      exact heq_w ▸ hw'B

  have hg_maps_XB : ∀ w ∈ X₁ \ B, g'₁_slab w ∈ P₁ \ dP₁ := by
    rintro w ⟨hwX, hwnB⟩
    exact ⟨hMaps_g hwX, fun hd => hwnB ((hg_mem_B_iff w hwX).mpr hd)⟩

  have hginv_maps_PdP1 : ∀ q ∈ P₁ \ dP₁, g'₁_slab_inv q ∈ X₁ \ B := by
    rintro q ⟨hqP, hqnd⟩
    have hwX : g'₁_slab_inv q ∈ X₁ := hMaps_ginv hqP
    refine ⟨hwX, fun hwB => hqnd ?_⟩
    have hd := (hg_mem_B_iff (g'₁_slab_inv q) hwX).mp hwB
    rwa [hRight_g q hqP] at hd

  have hP1_diff_eq : P₁ \ dP₁ = torus3Proj '' Ω_int := by
    ext q
    constructor
    · rintro ⟨⟨x, ⟨hx_cube, hx0_ge⟩, rfl⟩, hq_not_d⟩
      have hx0_ne_neg : x 0 ≠ -(1 / 8 : ℝ) :=
        fun h => hq_not_d (Or.inl ⟨x, ⟨hx_cube, h⟩, rfl⟩)
      have hx0_ne_pos : x 0 ≠ (1 / 8 : ℝ) :=
        fun h => hq_not_d (Or.inr ⟨x, ⟨hx_cube, h⟩, rfl⟩)
      have hx0_abs_ne : |x 0| ≠ 1 / 8 := by
        intro habs
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 8) |>.mp habs with hp | hn
        · exact hx0_ne_pos hp
        · exact hx0_ne_neg hn
      have hx0_gt : 1 / 8 < |x 0| := lt_of_le_of_ne hx0_ge (Ne.symm hx0_abs_ne)
      have hx0_le : |x 0| ≤ 1 / 2 := hx_cube 0
      have hx1_le : |x 1| ≤ 1 / 2 := hx_cube 1
      have hx2_le : |x 2| ≤ 1 / 2 := hx_cube 2
      by_cases hx0_nn : 0 ≤ x 0
      · have hx0_val : |x 0| = x 0 := abs_of_nonneg hx0_nn
        refine ⟨x, ⟨by linarith, by linarith, hx1_le, hx2_le⟩, rfl⟩
      · push_neg at hx0_nn
        have hx0_val : |x 0| = -x 0 := abs_of_neg hx0_nn
        let y : R3 := x + BraidClosure.mkR3 ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ)
        have hy0 : y 0 = x 0 + 1 := by simp [y, PiLp.add_apply, hMkR3_0]
        have hy1 : y 1 = x 1 := by simp [y, PiLp.add_apply, hMkR3_1]
        have hy2 : y 2 = x 2 := by simp [y, PiLp.add_apply, hMkR3_2]
        refine ⟨y, ⟨by linarith, by linarith, hy1 ▸ hx1_le, hy2 ▸ hx2_le⟩,
          hTorus_add_int x 1 0 0⟩
    · rintro ⟨y, ⟨hy0_lo, hy0_hi, hy1_le, hy2_le⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · by_cases hy0_half : y 0 ≤ 1 / 2
        · refine ⟨y, ⟨fun i => ?_, ?_⟩, rfl⟩
          · fin_cases i
            · change |y 0| ≤ 1 / 2; exact abs_le.mpr ⟨by linarith, hy0_half⟩
            · exact hy1_le
            · exact hy2_le
          · exact le_trans (by linarith) (le_abs_self (y 0))
        · push_neg at hy0_half
          let x : R3 := y - BraidClosure.mkR3 ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ)
          have hx0 : x 0 = y 0 - 1 := by simp [x, PiLp.sub_apply, hMkR3_0]
          have hx1 : x 1 = y 1 := by simp [x, PiLp.sub_apply, hMkR3_1]
          have hx2 : x 2 = y 2 := by simp [x, PiLp.sub_apply, hMkR3_2]
          refine ⟨x, ⟨fun i => ?_, ?_⟩, hTorus_sub_int y 1 0 0⟩
          · fin_cases i
            · change |x 0| ≤ 1 / 2; rw [hx0]; exact abs_le.mpr ⟨by linarith, by linarith⟩
            · change |x 1| ≤ 1 / 2; rwa [hx1]
            · change |x 2| ≤ 1 / 2; rwa [hx2]
          · rw [hx0]
            exact le_trans (by linarith) (neg_le_abs (y 0 - 1))
      · rintro (⟨x, ⟨_, hx0⟩, hEq⟩ | ⟨x, ⟨_, hx0⟩, hEq⟩)
        · have h0 : (QuotientAddGroup.mk (x 0) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (y 0) :=
            congrArg Prod.fst hEq
          obtain ⟨k, hk⟩ := hMk_eq_int h0
          rw [hx0] at hk
          have hk_gt : (0 : ℤ) < k := by
            exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith)
          have hk_lt : k < (1 : ℤ) := by
            exact_mod_cast (show (k : ℝ) < (1 : ℝ) by linarith)
          omega
        · have h0 : (QuotientAddGroup.mk (x 0) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (y 0) :=
            congrArg Prod.fst hEq
          obtain ⟨k, hk⟩ := hMk_eq_int h0
          rw [hx0] at hk
          have hk_gt : (0 : ℤ) < k := by
            exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith)
          have hk_lt : k < (1 : ℤ) := by
            exact_mod_cast (show (k : ℝ) < (1 : ℝ) by linarith)
          omega

  have hConv_Ω : Convex ℝ Ω_int := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx0a, hx0b, hx1, hx2⟩
    rcases hy with ⟨hy0a, hy0b, hy1, hy2⟩
    have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
    have h1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
    have h2 : (a • x + b • y) 2 = a * x 2 + b * y 2 := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h0]
      by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        calc (1 / 8 : ℝ) = (a + b) * (1 / 8) := by rw [hab, one_mul]
          _ = a * (1 / 8) + b * (1 / 8) := by ring
          _ < a * x 0 + b * y 0 :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx0a ha_pos)
              (mul_le_mul_of_nonneg_left hy0a.le hb)
    · rw [h0]
      by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        calc a * x 0 + b * y 0
          _ < a * (7 / 8) + b * (7 / 8) :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx0b ha_pos)
              (mul_le_mul_of_nonneg_left hy0b.le hb)
          _ = (a + b) * (7 / 8) := by ring
          _ = 7 / 8 := by rw [hab, one_mul]
    · rw [h1]
      calc |a * x 1 + b * y 1|
        _ ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
        _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (1 / 2) + b * (1 / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
        _ = 1 / 2 := by linarith
    · rw [h2]
      calc |a * x 2 + b * y 2|
        _ ≤ |a * x 2| + |b * y 2| := abs_add_le _ _
        _ = a * |x 2| + b * |y 2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (1 / 2) + b * (1 / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)
        _ = 1 / 2 := by linarith

  have hPreconn_P1_diff : IsPreconnected (P₁ \ dP₁) := by
    rw [hP1_diff_eq]
    exact hConv_Ω.isPreconnected.image torus3Proj hCont_torus.continuousOn

  
  let F_slab : R3 → (Fin W₁₁.n → ℝ) := g'₁_slab_inv ∘ torus3Proj
  let B_per : Set R3 :=
    closedBox3 (BraidClosure.mkR3 (1 / 8) (-3 / 2) (-3 / 2))
      (BraidClosure.mkR3 (7 / 8) (3 / 2) (3 / 2))

  have hPA_Bper : IsZHChartPAOn B_per F_slab :=
    hPASlab F_slab
      (fun x k m₁ m₂ => congrArg g'₁_slab_inv (hTorus_sub_int x k m₁ m₂))
      hPA_neg hPA_pos

  
  have hOpen_torus_cube : ∀ (y₀ : R3) (δ s : ℝ), 0 < δ → 0 < s →
      IsOpen (torus3Proj '' ((fun u : R3 => δ • u + y₀) '' openCube3 s)) ∧
      torus3Proj y₀ ∈ torus3Proj '' ((fun u : R3 => δ • u + y₀) '' openCube3 s) := by
    intro y₀ δ s hδ hs
    refine ⟨?_, ?_⟩
    · have hEq : torus3Proj '' ((fun u : R3 => δ • u + y₀) '' openCube3 s) =
          (QuotientAddGroup.mk '' Set.Ioo (y₀ 0 - δ * s) (y₀ 0 + δ * s)) ×ˢ
          ((QuotientAddGroup.mk '' Set.Ioo (y₀ 1 - δ * s) (y₀ 1 + δ * s)) ×ˢ
           (QuotientAddGroup.mk '' Set.Ioo (y₀ 2 - δ * s) (y₀ 2 + δ * s))) := by
        ext q
        rcases q with ⟨q₀, q₁, q₂⟩
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, hq⟩
          injection hq with hq0 hq12
          injection hq12 with hq1 hq2
          have h_mem : ∀ i : Fin 3, δ * u i + y₀ i ∈ Set.Ioo (y₀ i - δ * s) (y₀ i + δ * s) := by
            intro i
            have hui := abs_lt.mp (hu i)
            exact ⟨by nlinarith, by nlinarith⟩
          exact ⟨⟨δ * u 0 + y₀ 0, h_mem 0, hq0⟩,
            ⟨δ * u 1 + y₀ 1, h_mem 1, hq1⟩,
            ⟨δ * u 2 + y₀ 2, h_mem 2, hq2⟩⟩
        · rintro ⟨⟨t₀, ht₀, rfl⟩, ⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, rfl⟩⟩
          let u : R3 := BraidClosure.mkR3 ((t₀ - y₀ 0) / δ) ((t₁ - y₀ 1) / δ) ((t₂ - y₀ 2) / δ)
          have hδ_ne : δ ≠ 0 := hδ.ne'
          have hδ_inv_pos : 0 < δ⁻¹ := inv_pos.mpr hδ
          have hδ_mul_inv : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ_ne
          have hu_mem : u ∈ openCube3 s := by
            intro i
            fin_cases i
            · change |u 0| < s
              rw [hMkR3_0, div_eq_mul_inv]
              exact abs_lt.mpr ⟨by nlinarith [ht₀.1], by nlinarith [ht₀.2]⟩
            · change |u 1| < s
              rw [hMkR3_1, div_eq_mul_inv]
              exact abs_lt.mpr ⟨by nlinarith [ht₁.1], by nlinarith [ht₁.2]⟩
            · change |u 2| < s
              rw [hMkR3_2, div_eq_mul_inv]
              exact abs_lt.mpr ⟨by nlinarith [ht₂.1], by nlinarith [ht₂.2]⟩
          refine ⟨δ • u + y₀, ⟨u, hu_mem, rfl⟩, ?_⟩
          unfold torus3Proj
          have he0 : (δ • u + y₀) 0 = t₀ := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, hMkR3_0]
            field_simp [hδ_ne]; ring
          have he1 : (δ • u + y₀) 1 = t₁ := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, hMkR3_1]
            field_simp [hδ_ne]; ring
          have he2 : (δ • u + y₀) 2 = t₂ := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, hMkR3_2]
            field_simp [hδ_ne]; ring
          rw [he0, he1, he2]
      rw [hEq]
      exact (hOpen_mk _ isOpen_Ioo).prod ((hOpen_mk _ isOpen_Ioo).prod (hOpen_mk _ isOpen_Ioo))
    · exact ⟨y₀, ⟨0, fun i => by simpa using hs, by simp⟩, rfl⟩

  
  let U_P : Set Torus3 := g'₁_slab '' O_slab

  have hNoBdryFace_W : ∀ f_W : Finset (Fin W₁₁.n), ¬ W₁₁.isBdryFace f_W := by
    intro f_W hf_W
    let b : Fin W₁₁.n → ℝ := fun i => if i ∈ f_W then 1 / 3 else 0
    have hb_mem : b ∈ W₁₁.bdryCarrier := by
      refine ⟨f_W, hf_W, ?_, ?_, ?_⟩
      · intro i; dsimp only [b]; split_ifs <;> norm_num
      · have hsub : (∑ i : Fin W₁₁.n, b i) = ∑ i ∈ f_W, (1 / 3 : ℝ) := by
          dsimp only [b]
          rw [← Finset.sum_filter]
          congr 1; ext i; simp
        rw [hsub, Finset.sum_const, nsmul_eq_mul, hf_W.1]; norm_num
      · intro i hi; dsimp only [b]; exact if_neg hi
    rw [hBdry_W] at hb_mem
    exact hb_mem

  have hOpen_UP : IsOpen U_P := by
    rw [isOpen_iff_forall_mem_open]
    rintro q₀ ⟨w₀, hw₀_O, rfl⟩
    have hw₀_XB : w₀ ∈ X₁ \ B := hw₀_O.1
    have hw₀_X : w₀ ∈ X₁ := hw₀_XB.1
    have hw₀_W : w₀ ∈ W₁₁.carrier := hw₀_O.2
    have hq₀_PdP1 : g'₁_slab w₀ ∈ P₁ \ dP₁ := hg_maps_XB w₀ hw₀_XB
    rw [hP1_diff_eq] at hq₀_PdP1
    rcases hq₀_PdP1 with ⟨y₀, ⟨hy₀_0a, hy₀_0b, hy₀_1, hy₀_2⟩, hy₀_proj⟩
    let δ_q : ℝ := min (min (y₀ 0 - 1 / 8) (7 / 8 - y₀ 0)) (1 / 4)
    have hδq_pos : 0 < δ_q :=
      lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
    have hδq_le1 : δ_q ≤ y₀ 0 - 1 / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδq_le2 : δ_q ≤ 7 / 8 - y₀ 0 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδq_le3 : δ_q ≤ 1 / 4 := min_le_right _ _
    let E_q : R3 →ᵃ[ℝ] R3 :=
      (δ_q • LinearMap.id (R := ℝ) (M := R3)).toAffineMap + AffineMap.const ℝ R3 y₀
    have hEq_eval : ∀ u : R3, E_q u = δ_q • u + y₀ := fun _ => rfl
    have hMaps_Eq_Bper : Set.MapsTo E_q (closedCube3 1) B_per := by
      intro u hu i
      rw [hEq_eval]
      fin_cases i
      · have hu0 : -1 ≤ u 0 ∧ u 0 ≤ 1 := abs_le.mp (hu 0)
        change (BraidClosure.mkR3 (1 / 8) (-3 / 2) (-3 / 2)) 0 ≤ (δ_q • u + y₀) 0 ∧
          (δ_q • u + y₀) 0 ≤ (BraidClosure.mkR3 (7 / 8) (3 / 2) (3 / 2)) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_0]
        exact ⟨by nlinarith, by nlinarith⟩
      · have hu1 : -1 ≤ u 1 ∧ u 1 ≤ 1 := abs_le.mp (hu 1)
        change (BraidClosure.mkR3 (1 / 8) (-3 / 2) (-3 / 2)) 1 ≤ (δ_q • u + y₀) 1 ∧
          (δ_q • u + y₀) 1 ≤ (BraidClosure.mkR3 (7 / 8) (3 / 2) (3 / 2)) 1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_1]
        have hy1 := abs_le.mp hy₀_1
        exact ⟨by nlinarith, by nlinarith⟩
      · have hu2 : -1 ≤ u 2 ∧ u 2 ≤ 1 := abs_le.mp (hu 2)
        change (BraidClosure.mkR3 (1 / 8) (-3 / 2) (-3 / 2)) 2 ≤ (δ_q • u + y₀) 2 ∧
          (δ_q • u + y₀) 2 ≤ (BraidClosure.mkR3 (7 / 8) (3 / 2) (3 / 2)) 2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_2]
        have hy2 := abs_le.mp hy₀_2
        exact ⟨by nlinarith, by nlinarith⟩
    let Ψ_slab : R3 → (Fin W₁₁.n → ℝ) := F_slab ∘ E_q
    have hPA_Ψslab : IsZHChartPAOn (closedCube3 1) Ψ_slab :=
      hPAPull B_per F_slab E_q hPA_Bper hMaps_Eq_Bper
    have hEq_proj_P1 : ∀ u ∈ closedCube3 1, torus3Proj (E_q u) ∈ P₁ := by
      intro u hu
      let z : R3 := E_q u
      have hz_Bper : z ∈ B_per := hMaps_Eq_Bper hu
      have hz0 : 1 / 8 ≤ z 0 ∧ z 0 ≤ 7 / 8 := by
        have h0 := hz_Bper 0
        simpa [hMkR3_0] using h0
      let m₁ : ℤ := Int.floor (z 1 + 1 / 2)
      let m₂ : ℤ := Int.floor (z 2 + 1 / 2)
      let k₀ : ℤ := if z 0 ≤ 1 / 2 then 0 else 1
      let x : R3 := z - BraidClosure.mkR3 (k₀ : ℝ) (m₁ : ℝ) (m₂ : ℝ)
      have hx1_le : |x 1| ≤ 1 / 2 := by
        have hx1 : x 1 = z 1 - (m₁ : ℝ) := by simp [x, PiLp.sub_apply, hMkR3_1]
        rw [hx1]
        dsimp only [m₁]
        exact abs_le.mpr
          ⟨by linarith [Int.floor_le (z 1 + 1 / 2)],
           by linarith [Int.lt_floor_add_one (z 1 + 1 / 2)]⟩
      have hx2_le : |x 2| ≤ 1 / 2 := by
        have hx2 : x 2 = z 2 - (m₂ : ℝ) := by simp [x, PiLp.sub_apply, hMkR3_2]
        rw [hx2]
        dsimp only [m₂]
        exact abs_le.mpr
          ⟨by linarith [Int.floor_le (z 2 + 1 / 2)],
           by linarith [Int.lt_floor_add_one (z 2 + 1 / 2)]⟩
      have hx0_bounds : |x 0| ≤ 1 / 2 ∧ 1 / 8 ≤ |x 0| := by
        have hx0 : x 0 = z 0 - (k₀ : ℝ) := by simp [x, PiLp.sub_apply, hMkR3_0]
        rw [hx0]
        dsimp only [k₀]
        split_ifs with hle
        · simp only [Int.cast_zero, sub_zero]
          exact ⟨abs_le.mpr ⟨by linarith [hz0.1], hle⟩,
            le_trans hz0.1 (le_abs_self (z 0))⟩
        · push_neg at hle
          simp only [Int.cast_one]
          exact ⟨abs_le.mpr ⟨by linarith, by linarith [hz0.2]⟩,
            le_trans (by linarith [hz0.2]) (neg_le_abs (z 0 - 1))⟩
      refine ⟨x, ⟨fun i => ?_, hx0_bounds.2⟩, hTorus_sub_int z k₀ m₁ m₂⟩
      fin_cases i
      · exact hx0_bounds.1
      · exact hx1_le
      · exact hx2_le
    have hInj_torus_Eq : Set.InjOn (torus3Proj ∘ E_q) (closedCube3 1) := by
      intro u₁ hu₁ u₂ hu₂ hEq
      ext i
      have hi_mk : (QuotientAddGroup.mk (E_q u₁ i) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk (E_q u₂ i) := by
        fin_cases i
        · exact congrArg Prod.fst hEq
        · exact congrArg (Prod.fst ∘ Prod.snd) hEq
        · exact congrArg (Prod.snd ∘ Prod.snd) hEq
      obtain ⟨k, hk⟩ := hMk_eq_int hi_mk
      have hdiff : E_q u₂ i - E_q u₁ i = δ_q * (u₂ i - u₁ i) := by
        simp only [hEq_eval, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hdiff] at hk
      have hu1i := abs_le.mp (hu₁ i)
      have hu2i := abs_le.mp (hu₂ i)
      have hk_gt : (-1 : ℤ) < k := by
        exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by nlinarith)
      have hk_lt : k < (1 : ℤ) := by
        exact_mod_cast (show (k : ℝ) < (1 : ℝ) by nlinarith)
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Int.cast_zero] at hk
      have hsub0 : u₂ i - u₁ i = 0 := (mul_eq_zero.mp hk).resolve_left hδq_pos.ne'
      linarith
    have hInj_Ψslab : Set.InjOn Ψ_slab (closedCube3 1) := by
      intro u₁ hu₁ u₂ hu₂ hEq
      apply hInj_torus_Eq hu₁ hu₂
      change torus3Proj (E_q u₁) = torus3Proj (E_q u₂)
      calc torus3Proj (E_q u₁) = g'₁_slab (Ψ_slab u₁) := (hRight_g _ (hEq_proj_P1 u₁ hu₁)).symm
        _ = g'₁_slab (Ψ_slab u₂) := by rw [hEq]
        _ = torus3Proj (E_q u₂) := hRight_g _ (hEq_proj_P1 u₂ hu₂)

    let U_T : Set Torus3 := torus3Proj '' (E_q '' openCube3 (1 / 2))
    have hUT_spec := hOpen_torus_cube y₀ δ_q (1 / 2) hδq_pos (by norm_num)
    have hOpen_UT : IsOpen U_T := hUT_spec.1
    have hq₀_UT : g'₁_slab w₀ ∈ U_T := hy₀_proj ▸ hUT_spec.2

    
    rcases hw₀_W with ⟨t_W, ht_W, hw₀_t⟩
    have hex_vW : ∃ v_W ∈ zhTetFinset t_W, 0 < w₀ v_W := by
      by_contra hAllLe
      push_neg at hAllLe
      have hsum0 : (∑ i : Fin W₁₁.n, w₀ i) = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        by_cases hi : i ∈ zhTetFinset t_W
        · exact le_antisymm (hAllLe i hi) (hw₀_t.1 i)
        · exact hw₀_t.2.2 i hi
      linarith [hw₀_t.2.1]
    rcases hex_vW with ⟨v_W, hv_W_mem, hw₀_pos⟩
    have hw₀_star : w₀ ∈ W₁₁.closedStar v_W := ⟨t_W, ht_W, hv_W_mem, hw₀_t⟩
    obtain ⟨φ_v, ψ_v, _hCont_φv, hPA_ψv, _hPA_tet, hMaps_φv, hMaps_ψv,
      hLeft_φv, hRight_φv, _hφv_0, hφv_bdry⟩ :=
      (hPL_W.2.2.2.2.2.2 v_W).1 (fun f_W hf_W _ => hNoBdryFace_W f_W hf_W)
    let x_W : R3 := φ_v w₀
    have hxW_cube : x_W ∈ closedCube3 1 := hMaps_φv hw₀_star
    have hxW_open : x_W ∈ openCube3 1 := by
      by_contra hnot
      have hxW_bdry : x_W ∈ closedCube3 1 \ openCube3 1 := ⟨hxW_cube, hnot⟩
      rw [← hφv_bdry] at hxW_bdry
      rcases hxW_bdry with ⟨w', ⟨hw'_star, hw'_zero⟩, hφ_eq⟩
      have hw'_eq : w' = w₀ := by
        calc w' = ψ_v (φ_v w') := (hLeft_φv w' hw'_star).symm
          _ = ψ_v x_W := by rw [hφ_eq]
          _ = w₀ := hLeft_φv w₀ hw₀_star
      rw [hw'_eq] at hw'_zero
      linarith

    obtain ⟨V_W, hOpen_VW, hw₀_VW, hVW_sub⟩ :=
      continuousOn_iff.mp hCont_g w₀ hw₀_X U_T hOpen_UT hq₀_UT
    let V_both : Set (Fin W₁₁.n → ℝ) := C_avoidᶜ ∩ V_W
    have hOpen_Vboth : IsOpen V_both := hClosed_Cavoid.isOpen_compl.inter hOpen_VW
    have hw₀_Vboth : ψ_v x_W ∈ V_both := by
      rw [hLeft_φv w₀ hw₀_star]
      have hw₀_C : w₀ ∈ C_avoidᶜ := ((hOslab_eq ▸ hw₀_O) : w₀ ∈ W₁₁.carrier ∩ C_avoidᶜ).2
      exact ⟨hw₀_C, hw₀_VW⟩
    obtain ⟨U_x, hOpen_Ux, hxW_Ux, hUx_sub⟩ :=
      continuousOn_iff.mp hPA_ψv.1 x_W hxW_cube V_both hOpen_Vboth hw₀_Vboth
    obtain ⟨δ_x, hδx_pos, hBall_Ux⟩ := Metric.isOpen_iff.mp hOpen_Ux x_W hxW_Ux

    let η_cube : ℝ := (1 - max (max (|x_W 0|) (|x_W 1|)) (|x_W 2|)) / 2
    have hxW0 : |x_W 0| < 1 := hxW_open 0
    have hxW1 : |x_W 1| < 1 := hxW_open 1
    have hxW2 : |x_W 2| < 1 := hxW_open 2
    have hmax_lt1 : max (max (|x_W 0|) (|x_W 1|)) (|x_W 2|) < 1 :=
      max_lt (max_lt hxW0 hxW1) hxW2
    have hη_pos : 0 < η_cube := by dsimp only [η_cube]; linarith
    let r_loc : ℝ := min η_cube (δ_x / 4)
    have hrloc_pos : 0 < r_loc := lt_min hη_pos (by linarith)
    have hrloc_le_η : r_loc ≤ η_cube := min_le_left _ _
    have hrloc_le_δ : r_loc ≤ δ_x / 4 := min_le_right _ _

    let E_W : R3 →ᵃ[ℝ] R3 :=
      (r_loc • LinearMap.id (R := ℝ) (M := R3)).toAffineMap + AffineMap.const ℝ R3 x_W
    have hEW_eval : ∀ u : R3, E_W u = r_loc • u + x_W := fun _ => rfl
    have hEW_in_cube : Set.MapsTo E_W (closedCube3 1) (closedCube3 1) := by
      intro u hu i
      rw [hEW_eval]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hui : |u i| ≤ 1 := hu i
      have hxi_le : |x_W i| ≤ max (max (|x_W 0|) (|x_W 1|)) (|x_W 2|) := by
        fin_cases i
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · exact le_max_right _ _
      calc |r_loc * u i + x_W i|
        _ ≤ |r_loc * u i| + |x_W i| := abs_add_le _ _
        _ = r_loc * |u i| + |x_W i| := by rw [abs_mul, abs_of_pos hrloc_pos]
        _ ≤ r_loc * 1 + max (max (|x_W 0|) (|x_W 1|)) (|x_W 2|) :=
          add_le_add (mul_le_mul_of_nonneg_left hui hrloc_pos.le) hxi_le
        _ ≤ 1 := by dsimp only [η_cube] at hrloc_le_η; linarith

    have hEW_in_ball : ∀ u ∈ closedCube3 1, E_W u ∈ Metric.ball x_W δ_x := by
      intro u hu
      rw [Metric.mem_ball, dist_eq_norm, hEW_eval]
      have hsub : r_loc • u + x_W - x_W = r_loc • u := add_sub_cancel_right _ _
      rw [hsub]
      have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ 1 := by
        intro i; have hi := hu i; have h0 := abs_nonneg (u i); nlinarith
      have hnorm_sq : ‖r_loc • u‖ ^ 2 = ∑ i : Fin 3, ‖(r_loc • u).ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (r_loc • u)
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖(r_loc • u).ofLp 0‖ ^ 2 = r_loc ^ 2 * |u 0| ^ 2 := by
        simp [Real.norm_eq_abs, mul_pow]
      have h1' : ‖(r_loc • u).ofLp 1‖ ^ 2 = r_loc ^ 2 * |u 1| ^ 2 := by
        simp [Real.norm_eq_abs, mul_pow]
      have h2' : ‖(r_loc • u).ofLp 2‖ ^ 2 = r_loc ^ 2 * |u 2| ^ 2 := by
        simp [Real.norm_eq_abs, mul_pow]
      have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
      have hnorm_nn : 0 ≤ ‖r_loc • u‖ := norm_nonneg _
      nlinarith

    let ψ_loc : R3 → (Fin W₁₁.n → ℝ) := ψ_v ∘ E_W
    have hPA_ψloc : IsZHChartPAOn (closedCube3 1) ψ_loc :=
      hPAPull (closedCube3 1) ψ_v E_W hPA_ψv hEW_in_cube

    have hψloc_props : ∀ u ∈ closedCube3 1,
        ψ_loc u ∈ O_slab ∧ g'₁_slab (ψ_loc u) ∈ U_T := by
      intro u hu
      have hV : ψ_loc u ∈ V_both :=
        hUx_sub ⟨hBall_Ux (hEW_in_ball u hu), hEW_in_cube hu⟩
      have hW_mem : ψ_loc u ∈ W₁₁.carrier := by
        rcases hMaps_ψv (hEW_in_cube hu) with ⟨t, ht, _, hw_t⟩
        exact ⟨t, ht, hw_t⟩
      have hO : ψ_loc u ∈ O_slab := by
        rw [hOslab_eq]; exact ⟨hW_mem, hV.1⟩
      exact ⟨hO, hVW_sub ⟨hV.2, hO.1.1⟩⟩

    
    let f_comp : R3 → R3 := fun u =>
      if h : ∃ v ∈ closedCube3 1, torus3Proj (E_q v) = g'₁_slab (ψ_loc u) then
        Classical.choose h
      else 0

    have hf_spec : ∀ u ∈ closedCube3 1,
        f_comp u ∈ closedCube3 1 ∧ torus3Proj (E_q (f_comp u)) = g'₁_slab (ψ_loc u) := by
      intro u hu
      have hUT : g'₁_slab (ψ_loc u) ∈ U_T := (hψloc_props u hu).2
      rcases hUT with ⟨_, ⟨v, hv_open, rfl⟩, hv_eq⟩
      have hex : ∃ v ∈ closedCube3 1, torus3Proj (E_q v) = g'₁_slab (ψ_loc u) :=
        ⟨v, fun i => by linarith [hv_open i], hv_eq⟩
      dsimp only [f_comp]
      rw [dif_pos hex]
      exact Classical.choose_spec hex

    have hMaps_fcomp : Set.MapsTo f_comp (closedCube3 1) (closedCube3 1) :=
      fun u hu => (hf_spec u hu).1

    have hEq_Ψ_fcomp : ∀ u ∈ closedCube3 1, Ψ_slab (f_comp u) = ψ_loc u := by
      intro u hu
      change g'₁_slab_inv (torus3Proj (E_q (f_comp u))) = ψ_loc u
      rw [(hf_spec u hu).2]
      exact hLeft_g (ψ_loc u) (hψloc_props u hu).1.1.1

    have h0_cube : (0 : R3) ∈ closedCube3 1 := fun i => by simp
    have hf_zero : f_comp 0 = 0 := by
      apply hInj_torus_Eq (hf_spec 0 h0_cube).1 h0_cube
      change torus3Proj (E_q (f_comp 0)) = torus3Proj (E_q 0)
      rw [(hf_spec 0 h0_cube).2]
      have hψ0 : ψ_loc 0 = w₀ := by
        change ψ_v (E_W 0) = w₀
        have hEW0 : E_W 0 = x_W := by rw [hEW_eval]; simp
        rw [hEW0]
        exact hLeft_φv w₀ hw₀_star
      have hEq0 : E_q 0 = y₀ := by rw [hEq_eval]; simp
      rw [hψ0, hEq0, hy₀_proj]

    have hPA_fcomp : IsPiecewiseAffineMapOn (closedCube3 1) f_comp :=
      hPAComp ψ_loc Ψ_slab f_comp hPA_ψloc hPA_Ψslab hInj_Ψslab hMaps_fcomp hEq_Ψ_fcomp

    have hInj_fcomp : Set.InjOn f_comp (closedCube3 1) := by
      intro u₁ hu₁ u₂ hu₂ hEq
      have hψ_eq : ψ_loc u₁ = ψ_loc u₂ := by
        rw [← hEq_Ψ_fcomp u₁ hu₁, hEq, hEq_Ψ_fcomp u₂ hu₂]
      have hEW_eq : E_W u₁ = E_W u₂ := by
        calc E_W u₁ = φ_v (ψ_v (E_W u₁)) := (hRight_φv _ (hEW_in_cube hu₁)).symm
          _ = φ_v (ψ_v (E_W u₂)) := congrArg φ_v hψ_eq
          _ = E_W u₂ := hRight_φv _ (hEW_in_cube hu₂)
      ext i
      have hi : (E_W u₁) i = (E_W u₂) i := congrArg (fun z : R3 => z i) hEW_eq
      simp only [hEW_eval, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      have hsub0 : r_loc * (u₁ i - u₂ i) = 0 := by linarith
      have hd : u₁ i - u₂ i = 0 := (mul_eq_zero.mp hsub0).resolve_left hrloc_pos.ne'
      linarith

    obtain ⟨r_open, hropen_pos, hropen_sub⟩ := hPAOpen f_comp hPA_fcomp hInj_fcomp hf_zero
    let V_T : Set Torus3 := torus3Proj '' (E_q '' openCube3 r_open)
    have hVT_spec := hOpen_torus_cube y₀ δ_q r_open hδq_pos hropen_pos
    refine ⟨V_T, ?_, hVT_spec.1, hy₀_proj ▸ hVT_spec.2⟩
    rintro q ⟨_, ⟨v, hv_open, rfl⟩, rfl⟩
    rcases hropen_sub hv_open with ⟨u, hu_cube, rfl⟩
    rw [(hf_spec u hu_cube).2]
    exact ⟨ψ_loc u, (hψloc_props u hu_cube).1, rfl⟩

  
  obtain ⟨O_out, hOpen_Oout, hOout_inter⟩ :=
    continuousOn_iff'.mp hCont_ginv (W₁₁.carrier)ᶜ hClosed_W.isOpen_compl

  have hDisj_UP_Oout : Disjoint U_P O_out := by
    rw [Set.disjoint_left]
    rintro q ⟨w, hwO, rfl⟩ hqOout
    have hwX : w ∈ X₁ := hwO.1.1
    have hqP : g'₁_slab w ∈ P₁ := hMaps_g hwX
    have hq_pre : g'₁_slab w ∈ g'₁_slab_inv ⁻¹' (W₁₁.carrier)ᶜ ∩ P₁ := by
      rw [hOout_inter]; exact ⟨hqOout, hqP⟩
    have hnwW : g'₁_slab_inv (g'₁_slab w) ∉ W₁₁.carrier := hq_pre.1
    rw [hLeft_g w hwX] at hnwW
    exact hnwW hwO.2

  have hCover_P1_diff : P₁ \ dP₁ ⊆ U_P ∪ O_out := by
    intro q hq
    have hwXB : g'₁_slab_inv q ∈ X₁ \ B := hginv_maps_PdP1 q hq
    by_cases hwW : g'₁_slab_inv q ∈ W₁₁.carrier
    · left
      exact ⟨g'₁_slab_inv q, ⟨hwXB, hwW⟩, hRight_g q hq.1⟩
    · right
      have hq_pre : q ∈ g'₁_slab_inv ⁻¹' (W₁₁.carrier)ᶜ ∩ P₁ := ⟨hwW, hq.1⟩
      rw [hOout_inter] at hq_pre
      exact hq_pre.1

  have hInter_P1_UP : ((P₁ \ dP₁) ∩ U_P).Nonempty := by
    rcases hOslab_nonempty with ⟨w_in, hw_in⟩
    exact ⟨g'₁_slab w_in, hg_maps_XB w_in hw_in.1, ⟨w_in, hw_in, rfl⟩⟩

  have hSub_UP : P₁ \ dP₁ ⊆ U_P :=
    IsPreconnected.subset_left_of_subset_union
      hOpen_UP hOpen_Oout hDisj_UP_Oout hCover_P1_diff hInter_P1_UP hPreconn_P1_diff

  intro w hwX
  by_cases hwB : w ∈ B
  · rcases hwB with ⟨z, hz_union, rfl⟩
    have hz_bdry : z ∈ M₁_ext.bdryCarrier := by
      rw [hBdry_M]
      exact Or.inl hz_union
    exact hImgM_sub_W ⟨z, hBdry_sub_carr M₁_ext hz_bdry, rfl⟩
  · have hq_UP : g'₁_slab w ∈ U_P := hSub_UP (hg_maps_XB w ⟨hwX, hwB⟩)
    rcases hq_UP with ⟨w', hw'_O, hEq⟩
    have hw'_eq : w' = w := by
      calc w' = g'₁_slab_inv (g'₁_slab w') := (hLeft_g w' hw'_O.1.1).symm
        _ = g'₁_slab_inv (g'₁_slab w) := by rw [hEq]
        _ = w := hLeft_g w hwX
    exact hw'_eq ▸ hw'_O.2


theorem c2is_safety_clearance_and_regular_crossing_data : ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ : ℝ),
      3 / 8 < r₂ →
      r₂ < r₃ →
      r₃ < 1 / 2 →
      IsFC1CombMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      IsFC1CombMan3 M₁_ext →
      X₁ ⊆ W₁₁.carrier →
      ι₁_ext '' M₁_ext.carrier ⊆ W₁₁.carrier →
      IsCompact X₁ →
      Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) →
      T'_minus ⊆ M₁_ext.carrier →
      g'₁_slab '' (ι₁_ext '' T'_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      (∀ w ∈ T'_minus,
        (φ₁ w).1 = -(1 / 8 : ℝ) ∧
        (QuotientAddGroup.mk (φ₁ w).1, (φ₁ w).2) = g'₁_slab (ι₁_ext w)) →
      (∀ w ∈ M₁_ext.carrier,
        ι₁_ext w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ → φ₁ w = (0, 0)) →
      (∀ t ∈ M₁_ext.tets,
        ∃ A_t : R3 →ᵃ[ℝ] R3,
          (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, ‖A_t u - A_t v‖ < 1 / 16) ∧
          ∀ u ∈ stdTetSet3,
            let y := A_t u
            φ₁ (zhStdTetEmbed M₁_ext.n t u) =
              (y 0, (QuotientAddGroup.mk (y 1), QuotientAddGroup.mk (y 2)))) →
      ∃ (α_safe c₁ : ℝ)
        (u_til : Fin M₁_ext.n → ℝ)
        (σ₀ : Fin M₁_ext.n → ℤ)
        (m : ℕ)
        (e_fn : Fin m → Fin M₁_ext.n × Fin M₁_ext.n)
        (lam_fn : Fin m → ℝ),
        r₃ < α_safe ∧
        α_safe < 1 / 2 ∧
        Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe) ∧
        3 / 8 < c₁ ∧
        c₁ < 7 / 16 ∧
        0 < m ∧
        (∀ u : Fin M₁_ext.n, σ₀ u = -1 ∨ σ₀ u = 1) ∧
        (∀ u : Fin M₁_ext.n,
          u_til u ∈ Set.Ico (c₁ - 1 / 2) (c₁ + 1 / 2) ∧
          u_til u ≠ c₁ ∧
          (σ₀ u = -1 ↔ u_til u < c₁) ∧
          (σ₀ u = 1 ↔ c₁ < u_til u) ∧
          QuotientAddGroup.mk (u_til u) = (φ₁ (Pi.single u 1)).2.1) ∧
        (∀ i j : Fin m, fc1tPairFinset (e_fn i) = fc1tPairFinset (e_fn j) → i = j) ∧
        (∀ j : Fin m,
          (e_fn j).1 ≠ (e_fn j).2 ∧
          u_til (e_fn j).1 < c₁ ∧
          c₁ < u_til (e_fn j).2 ∧
          u_til (e_fn j).2 - u_til (e_fn j).1 < 1 / 8 ∧
          lam_fn j ∈ Set.Ioo (0 : ℝ) 1 ∧
          (1 - lam_fn j) * u_til (e_fn j).1 + lam_fn j * u_til (e_fn j).2 = c₁ ∧
          ∃ t ∈ M₁_ext.tets, (e_fn j).1 ∈ zhTetFinset t ∧ (e_fn j).2 ∈ zhTetFinset t) ∧
        (∀ t₁ ∈ M₁_ext.tets,
          (∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₁) →
          (∀ u ∈ zhTetFinset t₁, ∀ v ∈ zhTetFinset t₁,
            (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u, v}) ↔ σ₀ u ≠ σ₀ v) ∧
          (∀ u ∈ zhTetFinset t₁, |u_til u - c₁| < 1 / 8) ∧
          (∀ z ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t₁),
            (φ₁ z).2.1 = QuotientAddGroup.mk (∑ u : Fin M₁_ext.n, z u * u_til u)) ∧
          Disjoint (ι₁_ext '' zhSimplexCarrier M₁_ext.n (zhTetFinset t₁))
            (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe)) ∧
        (∀ t₁ ∈ M₁_ext.tets,
          (∀ j : Fin m, ¬ (fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₁)) →
          ∀ z ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t₁),
            (φ₁ z).2.1 ≠ QuotientAddGroup.mk c₁) :=
by
  intro W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus g'₁_slab φ₁ r₂ r₃
    hr₂_lo hr₂₃ hr₃_hi hFC1_W ht₀ hFC1_M hX₁_sub hImg_M_sub
    hComp_X₁ hDisj_X₁_r₃ hTm_sub hImg_Tm hφ₁_Tm hφ₁_r₃ hAff_M

  have hMkR3 : ∀ x y z : ℝ,
      (BraidClosure.mkR3 x y z) 0 = x ∧
      (BraidClosure.mkR3 x y z) 1 = y ∧
      (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z
    exact ⟨rfl, rfl, rfl⟩

  have hBary : wtBary3 0 = 1 / 4 ∧ wtBary3 1 = 1 / 4 ∧ wtBary3 2 = 1 / 4 :=
    hMkR3 (1 / 4) (1 / 4) (1 / 4)

  have hDist4 : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro n t hcard
    have hno3 : ∀ (s : Finset (Fin n)), zhTetFinset t ⊆ s → s.card ≤ 3 → False := by
      intro s hsub hs3
      have hle := Finset.card_le_card hsub
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hno3 {t.2.1, t.2.2.1, t.2.2.2}
        (by intro x hx; simp [zhTetFinset, h] at hx; simp [hx]) Finset.card_le_three
    · intro h; exact hno3 {t.2.1, t.2.2.1, t.2.2.2}
        (by intro x hx; simp [zhTetFinset, h] at hx; simp [hx]) Finset.card_le_three
    · intro h; exact hno3 {t.2.1, t.2.2.1, t.2.2.2}
        (by intro x hx; simp [zhTetFinset, h] at hx; simp [hx]) Finset.card_le_three
    · intro h; exact hno3 {t.1, t.2.2.1, t.2.2.2}
        (by intro x hx; simp [zhTetFinset, h] at hx; simp [hx]) Finset.card_le_three
    · intro h; exact hno3 {t.1, t.2.2.1, t.2.2.2}
        (by intro x hx; simp [zhTetFinset, h] at hx; simp [hx]) Finset.card_le_three
    · intro h; exact hno3 {t.1, t.2.1, t.2.2.2}
        (by intro x hx; simp [zhTetFinset, h] at hx; simp [hx]) Finset.card_le_three

  have hEmbed_vals : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      ∀ u : R3,
        zhStdTetEmbed n t u t.1 = 1 - u 0 - u 1 - u 2 ∧
        zhStdTetEmbed n t u t.2.1 = u 0 ∧
        zhStdTetEmbed n t u t.2.2.1 = u 1 ∧
        zhStdTetEmbed n t u t.2.2.2 = u 2 := by
    intro n t hcard u
    have hd := hDist4 t hcard
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [zhStdTetEmbed, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hd.1, Pi.single_eq_of_ne hd.2.1,
          Pi.single_eq_of_ne hd.2.2.1]
      ring
    · simp only [zhStdTetEmbed, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [Pi.single_eq_of_ne (Ne.symm hd.1), Pi.single_eq_same,
          Pi.single_eq_of_ne hd.2.2.2.1, Pi.single_eq_of_ne hd.2.2.2.2.1]
      ring
    · simp only [zhStdTetEmbed, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [Pi.single_eq_of_ne (Ne.symm hd.2.1), Pi.single_eq_of_ne (Ne.symm hd.2.2.2.1),
          Pi.single_eq_same, Pi.single_eq_of_ne hd.2.2.2.2.2]
      ring
    · simp only [zhStdTetEmbed, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [Pi.single_eq_of_ne (Ne.symm hd.2.2.1), Pi.single_eq_of_ne (Ne.symm hd.2.2.2.2.1),
          Pi.single_eq_of_ne (Ne.symm hd.2.2.2.2.2), Pi.single_eq_same]
      ring

  have hReadoutGen : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      ∀ z ∈ zhSimplexCarrier n (zhTetFinset t),
        z t.1 + z t.2.1 + z t.2.2.1 + z t.2.2.2 = 1 ∧
        fc1sbTetCoordProj t z ∈ stdTetSet3 ∧
        zhStdTetEmbed n t (fc1sbTetCoordProj t z) = z := by
    intro n t hcard z hz
    have hd := hDist4 t hcard
    have hSum4 : z t.1 + z t.2.1 + z t.2.2.1 + z t.2.2.2 = 1 := by
      have hsub : (∑ i : Fin n, z i) = ∑ i ∈ zhTetFinset t, z i := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz.2.2 i hi)
      have hs1 := hz.2.1
      rw [hsub] at hs1
      unfold zhTetFinset at hs1
      rw [Finset.sum_insert (by simp [hd.1, hd.2.1, hd.2.2.1]),
          Finset.sum_insert (by simp [hd.2.2.2.1, hd.2.2.2.2.1]),
          Finset.sum_insert (by simp [hd.2.2.2.2.2]),
          Finset.sum_singleton] at hs1
      linarith
    have hc := hMkR3 (z t.2.1) (z t.2.2.1) (z t.2.2.2)
    have hp0 : (fc1sbTetCoordProj t z) 0 = z t.2.1 := hc.1
    have hp1 : (fc1sbTetCoordProj t z) 1 = z t.2.2.1 := hc.2.1
    have hp2 : (fc1sbTetCoordProj t z) 2 = z t.2.2.2 := hc.2.2
    refine ⟨hSum4, ?_, ?_⟩
    · simp only [stdTetSet3, Set.mem_ofPred_eq, hp0, hp1, hp2]
      exact ⟨hz.1 t.2.1, hz.1 t.2.2.1, hz.1 t.2.2.2, by linarith [hz.1 t.1]⟩
    · have hev := hEmbed_vals t hcard (fc1sbTetCoordProj t z)
      ext i
      by_cases hi0 : i = t.1
      · subst hi0; rw [hev.1, hp0, hp1, hp2]; linarith
      · by_cases hi1 : i = t.2.1
        · subst hi1; rw [hev.2.1, hp0]
        · by_cases hi2 : i = t.2.2.1
          · subst hi2; rw [hev.2.2.1, hp1]
          · by_cases hi3 : i = t.2.2.2
            · subst hi3; rw [hev.2.2.2, hp2]
            · have hi_not : i ∉ zhTetFinset t := by simp [zhTetFinset, hi0, hi1, hi2, hi3]
              simp only [zhStdTetEmbed, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rw [hz.2.2 i hi_not, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                  Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
              ring

  have hMk_eq_iff : ∀ a b : ℝ,
      (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk b ↔
        ∃ k : ℤ, a - b = (k : ℝ) := by
    intro a b
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      have hk' : (k : ℝ) = -a + b := by simpa using hk
      push_cast
      linarith
    · rintro ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      simp
      linarith

  let mu3 : R3 → ℝ := fun u => min (min (1 - u 0 - u 1 - u 2) (u 0)) (min (u 1) (u 2))

  have hHom_iff_mu : ∀ {α : ℝ}, 0 < α → ∀ u : R3,
      u ∈ wtClosedHomTet α ↔ (1 - α) / 4 ≤ mu3 u := by
    intro α hα u
    constructor
    · rintro ⟨v, hv, rfl⟩
      simp only [stdTetSet3, Set.mem_ofPred_eq] at hv
      have hu0 : ((1 - α) • wtBary3 + α • v) 0 = (1 - α) / 4 + α * v 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hBary.1]; ring
      have hu1 : ((1 - α) • wtBary3 + α • v) 1 = (1 - α) / 4 + α * v 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hBary.2.1]; ring
      have hu2 : ((1 - α) • wtBary3 + α • v) 2 = (1 - α) / 4 + α * v 2 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hBary.2.2]; ring
      dsimp only [mu3]
      rw [hu0, hu1, hu2]
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
      · nlinarith [hv.2.2.2]
      · nlinarith [hv.1]
      · nlinarith [hv.2.1]
      · nlinarith [hv.2.2.1]
    · intro hle
      dsimp only [mu3] at hle
      have h0 : (1 - α) / 4 ≤ 1 - u 0 - u 1 - u 2 :=
        le_trans hle (le_trans (min_le_left _ _) (min_le_left _ _))
      have h1 : (1 - α) / 4 ≤ u 0 :=
        le_trans hle (le_trans (min_le_left _ _) (min_le_right _ _))
      have h2 : (1 - α) / 4 ≤ u 1 :=
        le_trans hle (le_trans (min_le_right _ _) (min_le_left _ _))
      have h3 : (1 - α) / 4 ≤ u 2 :=
        le_trans hle (le_trans (min_le_right _ _) (min_le_right _ _))
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α)
        ((u 1 - (1 - α) / 4) / α)
        ((u 2 - (1 - α) / 4) / α)
      have hv_c := hMkR3 ((u 0 - (1 - α) / 4) / α)
        ((u 1 - (1 - α) / 4) / α) ((u 2 - (1 - α) / 4) / α)
      have hv_mem : v ∈ stdTetSet3 := by
        simp only [stdTetSet3, Set.mem_ofPred_eq]
        rw [hv_c.1, hv_c.2.1, hv_c.2.2]
        refine ⟨div_nonneg (by linarith) hα.le, div_nonneg (by linarith) hα.le,
          div_nonneg (by linarith) hα.le, ?_⟩
        have hsum_num : (u 0 - (1 - α) / 4) + (u 1 - (1 - α) / 4) + (u 2 - (1 - α) / 4) ≤ α := by
          linarith
        calc (u 0 - (1 - α) / 4) / α + (u 1 - (1 - α) / 4) / α + (u 2 - (1 - α) / 4) / α
          _ = ((u 0 - (1 - α) / 4) + (u 1 - (1 - α) / 4) + (u 2 - (1 - α) / 4)) / α := by ring
          _ ≤ 1 := (div_le_one hα).mpr hsum_num
      refine ⟨v, hv_mem, ?_⟩
      ext i
      fin_cases i
      · change u 0 = (1 - α) * wtBary3 0 + α * v 0
        rw [hBary.1, hv_c.1]; field_simp [hα.ne']; ring
      · change u 1 = (1 - α) * wtBary3 1 + α * v 1
        rw [hBary.2.1, hv_c.2.1]; field_simp [hα.ne']; ring
      · change u 2 = (1 - α) * wtBary3 2 + α * v 2
        rw [hBary.2.2, hv_c.2.2]; field_simp [hα.ne']; ring

  have ht0_card4 : (zhTetFinset t₀).card = 4 := hFC1_W.2.2.1 t₀ ht₀

  have hHomImg_fwd : ∀ {α : ℝ}, 0 < α → ∀ z : Fin W₁₁.n → ℝ,
      z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α →
      (1 - α) / 4 ≤ fc1scTetMinCoord t₀ z := by
    rintro α hα _ ⟨u, hu, rfl⟩
    have hev := hEmbed_vals t₀ ht0_card4 u
    unfold fc1scTetMinCoord
    rw [hev.1, hev.2.1, hev.2.2.1, hev.2.2.2]
    exact (hHom_iff_mu hα u).mp hu

  have hHomImg_bwd : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ z ∈ W₁₁.carrier,
      (1 - α) / 4 ≤ fc1scTetMinCoord t₀ z →
      z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α := by
    intro α hα hα1 z hz hle
    unfold fc1scTetMinCoord at hle
    have hpos_thr : 0 < (1 - α) / 4 := by linarith
    have hz0 : 0 < z t₀.1 :=
      lt_of_lt_of_le hpos_thr (le_trans hle (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hz1 : 0 < z t₀.2.1 :=
      lt_of_lt_of_le hpos_thr (le_trans hle (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hz2 : 0 < z t₀.2.2.1 :=
      lt_of_lt_of_le hpos_thr (le_trans hle (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hz3 : 0 < z t₀.2.2.2 :=
      lt_of_lt_of_le hpos_thr (le_trans hle (le_trans (min_le_right _ _) (min_le_right _ _)))
    rcases hz with ⟨t, ht, hz_t⟩
    have hsub_t0 : zhTetFinset t₀ ⊆ zhTetFinset t := by
      intro v hv
      by_contra hv_not
      have hzv0 := hz_t.2.2 v hv_not
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> linarith
    have ht_card4 : (zhTetFinset t).card = 4 := hFC1_W.2.2.1 t ht
    have hFin_eq : zhTetFinset t₀ = zhTetFinset t :=
      Finset.eq_of_subset_of_card_le hsub_t0 (by omega)
    have hz_t0 : z ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := hFin_eq ▸ hz_t
    obtain ⟨hSum4, _, hEmb_eq⟩ := hReadoutGen t₀ ht0_card4 z hz_t0
    let u := fc1sbTetCoordProj t₀ z
    have hu_c := hMkR3 (z t₀.2.1) (z t₀.2.2.1) (z t₀.2.2.2)
    have hu0 : u 0 = z t₀.2.1 := hu_c.1
    have hu1 : u 1 = z t₀.2.2.1 := hu_c.2.1
    have hu2 : u 2 = z t₀.2.2.2 := hu_c.2.2
    have hmu_eq : mu3 u = min (min (z t₀.1) (z t₀.2.1)) (min (z t₀.2.2.1) (z t₀.2.2.2)) := by
      dsimp only [mu3]
      rw [hu0, hu1, hu2]
      have h1sub : 1 - z t₀.2.1 - z t₀.2.2.1 - z t₀.2.2.2 = z t₀.1 := by linarith
      rw [h1sub]
    have hu_hom : u ∈ wtClosedHomTet α :=
      (hHom_iff_mu hα u).mpr (hmu_eq ▸ hle)
    exact ⟨u, hu_hom, hEmb_eq⟩

  have hComp_simp : ∀ (s : Finset (Fin M₁_ext.n)), IsCompact (zhSimplexCarrier M₁_ext.n s) := by
    intro s
    have hComp_cube : IsCompact (Set.univ.pi (fun _ : Fin M₁_ext.n => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed_s : IsClosed (zhSimplexCarrier M₁_ext.n s) := by
      have hEq : zhSimplexCarrier M₁_ext.n s =
          (⋂ i : Fin M₁_ext.n, {w : Fin M₁_ext.n → ℝ | 0 ≤ w i}) ∩
          ({w : Fin M₁_ext.n → ℝ | (∑ i : Fin M₁_ext.n, w i) = 1} ∩
           ⋂ i : Fin M₁_ext.n, {w : Fin M₁_ext.n → ℝ | i ∉ s → w i = 0}) := by
        ext w; simp [zhSimplexCarrier]
      rw [hEq]
      refine IsClosed.inter
        (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i)))
        (IsClosed.inter
          (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
          (isClosed_iInter (fun i => ?_)))
      by_cases hi : i ∈ s
      · have hsub : {w : Fin M₁_ext.n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
        rw [hsub]; exact isClosed_univ
      · have hsub : {w : Fin M₁_ext.n → ℝ | i ∉ s → w i = 0} = {w : Fin M₁_ext.n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hsub]
        exact isClosed_eq (continuous_apply i)
          (continuous_const : Continuous (fun _ : Fin M₁_ext.n → ℝ => (0 : ℝ)))
    refine IsCompact.of_isClosed_subset hComp_cube hClosed_s ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    have hle : w i ≤ ∑ j : Fin M₁_ext.n, w j :=
      Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    linarith [hw.2.1]

  have hCont_ι1 : Continuous ι₁_ext := LinearMap.continuous_of_finiteDimensional ι₁_ext

  let S_far : Finset (Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n) :=
    @Finset.filter _
      (fun t₁ =>
        Disjoint (ι₁_ext '' zhSimplexCarrier M₁_ext.n (zhTetFinset t₁))
          (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃))
      (Classical.decPred _) M₁_ext.tets.toFinset

  have hSfar_iff : ∀ t₁, t₁ ∈ S_far ↔
      t₁ ∈ M₁_ext.tets ∧
      Disjoint (ι₁_ext '' zhSimplexCarrier M₁_ext.n (zhTetFinset t₁))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) := by
    intro t₁
    simp only [S_far, @Finset.mem_filter _ _ (Classical.decPred _), List.mem_toFinset]

  let K_avoid : Set (Fin W₁₁.n → ℝ) :=
    X₁ ∪ ⋃ t₁ ∈ S_far, ι₁_ext '' zhSimplexCarrier M₁_ext.n (zhTetFinset t₁)

  have hComp_K : IsCompact K_avoid :=
    hComp_X₁.union (S_far.isCompact_biUnion (fun t₁ _ =>
      (hComp_simp (zhTetFinset t₁)).image hCont_ι1))

  have hK_sub_W : K_avoid ⊆ W₁₁.carrier := by
    intro z hz
    rcases hz with hzX | hzU
    · exact hX₁_sub hzX
    · rcases Set.mem_iUnion₂.mp hzU with ⟨t₁, ht₁_sf, w, hw, rfl⟩
      have ht₁_mem : t₁ ∈ M₁_ext.tets := ((hSfar_iff t₁).mp ht₁_sf).1
      exact hImg_M_sub ⟨w, ⟨t₁, ht₁_mem, hw⟩, rfl⟩

  have hr₃_pos : 0 < r₃ := by linarith
  have hr₃_lt1 : r₃ < 1 := by linarith

  have hK_lt_r3 : ∀ z ∈ K_avoid, fc1scTetMinCoord t₀ z < (1 - r₃) / 4 := by
    intro z hz
    by_contra hge
    have hle : (1 - r₃) / 4 ≤ fc1scTetMinCoord t₀ z := not_lt.mp hge
    have hz_in : z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ :=
      hHomImg_bwd hr₃_pos hr₃_lt1 z (hK_sub_W hz) hle
    rcases hz with hzX | hzU
    · exact Set.disjoint_left.mp hDisj_X₁_r₃ hzX hz_in
    · rcases Set.mem_iUnion₂.mp hzU with ⟨t₁, ht₁_sf, hz_t₁⟩
      exact Set.disjoint_left.mp (((hSfar_iff t₁).mp ht₁_sf).2) hz_t₁ hz_in

  have hCont_min : Continuous (fc1scTetMinCoord t₀) := by
    unfold fc1scTetMinCoord
    exact ((continuous_apply t₀.1).min (continuous_apply t₀.2.1)).min
      ((continuous_apply t₀.2.2.1).min (continuous_apply t₀.2.2.2))

  have hExists_safe : ∃ α_safe : ℝ,
      r₃ < α_safe ∧ α_safe < 1 / 2 ∧
      Disjoint K_avoid (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe) := by
    by_cases hKne : K_avoid.Nonempty
    · obtain ⟨z_max, hz_max, hMax⟩ := hComp_K.exists_isMaxOn hKne hCont_min.continuousOn
      have hMax_le : ∀ z ∈ K_avoid, fc1scTetMinCoord t₀ z ≤ fc1scTetMinCoord t₀ z_max :=
        isMaxOn_iff.mp hMax
      let m_max := fc1scTetMinCoord t₀ z_max
      have hm_lt : m_max < (1 - r₃) / 4 := hK_lt_r3 z_max hz_max
      let γ_min := 1 - 4 * m_max
      have hr₃_lt_γ : r₃ < γ_min := by dsimp only [γ_min]; linarith
      let α_safe := (r₃ + min γ_min (1 / 2)) / 2
      have hmin_gt : r₃ < min γ_min (1 / 2) := lt_min hr₃_lt_γ hr₃_hi
      have hmin_le1 : min γ_min (1 / 2) ≤ γ_min := min_le_left _ _
      have hmin_le2 : min γ_min (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have hr₃_α : r₃ < α_safe := by dsimp only [α_safe]; linarith
      have hα_hi : α_safe < 1 / 2 := by dsimp only [α_safe]; linarith
      have hα_pos : 0 < α_safe := by linarith
      refine ⟨α_safe, hr₃_α, hα_hi, ?_⟩
      rw [Set.disjoint_left]
      intro z hz hz_hom
      have hge := hHomImg_fwd hα_pos z hz_hom
      have hle_m : fc1scTetMinCoord t₀ z ≤ m_max := hMax_le z hz
      have hα_lt_γ : α_safe < γ_min := by dsimp only [α_safe]; linarith
      have hm_eq : m_max = (1 - γ_min) / 4 := by dsimp only [γ_min]; ring
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      refine ⟨(r₃ + 1 / 2) / 2, by linarith, by linarith, ?_⟩
      rw [hKne, Set.disjoint_left]
      intro z hz
      exact False.elim hz

  obtain ⟨α_safe, hr₃_α, hα_hi, hDisj_K_α⟩ := hExists_safe
  have hDisj_X₁_α : Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe) :=
    Disjoint.mono_left Set.subset_union_left hDisj_K_α

  let I₀ : Set ℝ := Set.Ioo (3 / 8 : ℝ) (7 / 16)
  let mk1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk

  have hInj_I0 : Set.InjOn mk1 I₀ := by
    intro x hx y hy hxy
    rcases (hMk_eq_iff x y).mp hxy with ⟨k, hk⟩
    have hk_gt : (-1 : ℤ) < k := by
      exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith [hx.1, hx.2, hy.1, hy.2])
    have hk_lt : k < (1 : ℤ) := by
      exact_mod_cast (show (k : ℝ) < (1 : ℝ) by linarith [hx.1, hx.2, hy.1, hy.2])
    have hk0 : k = 0 := by omega
    subst hk0
    simp at hk
    linarith

  have hInf_img : (mk1 '' I₀).Infinite :=
    (Set.Ioo_infinite (by norm_num : (3 / 8 : ℝ) < 7 / 16)).image hInj_I0

  let V_img : Finset (AddCircle (1 : ℝ)) :=
    @Finset.image _ _ (Classical.decEq _) (fun u : Fin M₁_ext.n => (φ₁ (Pi.single u 1)).2.1) Finset.univ

  obtain ⟨q₀, ⟨c₁, ⟨hc₁_lo, hc₁_hi⟩, rfl⟩, hq₀_not⟩ := hInf_img.exists_notMem_finset V_img

  have hc₁_avoid : ∀ u : Fin M₁_ext.n, (φ₁ (Pi.single u 1)).2.1 ≠ QuotientAddGroup.mk c₁ := by
    intro u heq
    apply hq₀_not
    dsimp only [mk1, V_img]
    rw [@Finset.mem_image _ _ (Classical.decEq _)]
    exact ⟨u, Finset.mem_univ u, heq⟩

  have hr₀_ex : ∀ u : Fin M₁_ext.n,
      ∃ r : ℝ, (QuotientAddGroup.mk r : AddCircle (1 : ℝ)) = (φ₁ (Pi.single u 1)).2.1 :=
    fun u => QuotientAddGroup.mk_surjective _
  choose r₀ hr₀ using hr₀_ex

  let u_til : Fin M₁_ext.n → ℝ := fun u =>
    r₀ u - (Int.floor (r₀ u - (c₁ - 1 / 2)) : ℝ)
  let σ₀ : Fin M₁_ext.n → ℤ := fun u =>
    @ite _ (u_til u < c₁) (Classical.propDecidable _) (-1) 1

  have hσ₀_pm : ∀ u : Fin M₁_ext.n, σ₀ u = -1 ∨ σ₀ u = 1 := by
    intro u
    by_cases h : u_til u < c₁ <;> simp [σ₀, h]

  have hu_til_props : ∀ u : Fin M₁_ext.n,
      u_til u ∈ Set.Ico (c₁ - 1 / 2) (c₁ + 1 / 2) ∧
      u_til u ≠ c₁ ∧
      (σ₀ u = -1 ↔ u_til u < c₁) ∧
      (σ₀ u = 1 ↔ c₁ < u_til u) ∧
      QuotientAddGroup.mk (u_til u) = (φ₁ (Pi.single u 1)).2.1 := by
    intro u
    have hfl_le := Int.floor_le (r₀ u - (c₁ - 1 / 2))
    have hfl_lt := Int.lt_floor_add_one (r₀ u - (c₁ - 1 / 2))
    have hIco : u_til u ∈ Set.Ico (c₁ - 1 / 2) (c₁ + 1 / 2) := by
      dsimp only [u_til]
      exact ⟨by linarith, by linarith⟩
    have hmk_u : (QuotientAddGroup.mk (u_til u) : AddCircle (1 : ℝ)) = (φ₁ (Pi.single u 1)).2.1 := by
      rw [← hr₀ u]
      exact (hMk_eq_iff (u_til u) (r₀ u)).mpr
        ⟨-Int.floor (r₀ u - (c₁ - 1 / 2)), by dsimp only [u_til]; push_cast; ring⟩
    have hne_c1 : u_til u ≠ c₁ := by
      intro heq
      apply hc₁_avoid u
      rw [← hmk_u, heq]
    have hσ_neg : σ₀ u = -1 ↔ u_til u < c₁ := by
      by_cases h : u_til u < c₁ <;> simp [σ₀, h]
    have hσ_pos : σ₀ u = 1 ↔ c₁ < u_til u := by
      by_cases h : u_til u < c₁
      · simp only [σ₀, h, ↓reduceIte]
        exact ⟨by omega, fun hgt => absurd h (not_lt_of_gt hgt)⟩
      · simp only [σ₀, h, ↓reduceIte, true_iff]
        exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne_c1)
    exact ⟨hIco, hne_c1, hσ_neg, hσ_pos, hmk_u⟩

  have hu_uniq : ∀ (u : Fin M₁_ext.n) (x : ℝ),
      (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = (φ₁ (Pi.single u 1)).2.1 →
      |x - c₁| < 1 / 2 →
      u_til u = x := by
    intro u x hx_mk hx_abs
    have hmk_eq : (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (u_til u) := by
      rw [hx_mk, (hu_til_props u).2.2.2.2]
    rcases (hMk_eq_iff x (u_til u)).mp hmk_eq with ⟨k, hk⟩
    rcases abs_lt.mp hx_abs with ⟨hx_lo, hx_hi⟩
    have hu_lo := (hu_til_props u).1.1
    have hu_hi := (hu_til_props u).1.2
    have hk_gt : (-1 : ℤ) < k := by
      exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith)
    have hk_lt : k < (1 : ℤ) := by
      exact_mod_cast (show (k : ℝ) < (1 : ℝ) by linarith)
    have hk0 : k = 0 := by omega
    subst hk0
    simp at hk
    linarith

  let x_hit : R3 := BraidClosure.mkR3 (-(1 / 8 : ℝ)) c₁ 0
  have hx_hit_c := hMkR3 (-(1 / 8 : ℝ)) c₁ 0
  have hx_hit_mem : x_hit ∈ {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} := by
    refine ⟨?_, hx_hit_c.1⟩
    intro i
    fin_cases i
    · change |x_hit 0| ≤ 1 / 2; rw [hx_hit_c.1]; norm_num
    · change |x_hit 1| ≤ 1 / 2; rw [hx_hit_c.2.1]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change |x_hit 2| ≤ 1 / 2; rw [hx_hit_c.2.2]; norm_num

  have hproj_hit : torus3Proj x_hit ∈ g'₁_slab '' (ι₁_ext '' T'_minus) := by
    rw [hImg_Tm]
    exact ⟨x_hit, hx_hit_mem, rfl⟩

  rcases hproj_hit with ⟨_, ⟨w_hit, hw_hit_Tm, rfl⟩, hg_hit⟩
  have hφ_hit_pair := (hφ₁_Tm w_hit hw_hit_Tm).2
  rw [hg_hit] at hφ_hit_pair
  have hφ_hit_c1 : (φ₁ w_hit).2.1 = QuotientAddGroup.mk c₁ := by
    have h21 := congrArg (fun p : Torus3 => p.2.1) hφ_hit_pair
    dsimp only [torus3Proj] at h21
    rwa [hx_hit_c.2.1] at h21

  rcases hTm_sub hw_hit_Tm with ⟨t_hit, ht_hit, hw_hit_simp⟩

  have hVert_simp : ∀ (s : Finset (Fin M₁_ext.n)) (u : Fin M₁_ext.n),
      u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier M₁_ext.n s := by
    intro s u hu
    refine ⟨?_, by simp, ?_⟩
    · intro i
      by_cases h : i = u
      · subst h; simp
      · rw [Pi.single_eq_of_ne h]
    · intro i hi
      apply Pi.single_eq_of_ne
      rintro rfl
      exact hi hu

  let proj1_lin : R3 →ₗ[ℝ] ℝ :=
    { toFun := fun y => y 1
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }

  have hTetReadout : ∀ t ∈ M₁_ext.tets,
      ∃ g_t : (Fin M₁_ext.n → ℝ) → ℝ,
        (∀ z ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t),
          (φ₁ z).2.1 = QuotientAddGroup.mk (g_t z)) ∧
        (∀ z₁ ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t),
         ∀ z₂ ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t),
          |g_t z₁ - g_t z₂| < 1 / 16) ∧
        (∀ z ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t),
          g_t z = ∑ u : Fin M₁_ext.n, z u * g_t (Pi.single u 1)) := by
    intro t ht
    obtain ⟨A_t, hA_diam, hA_eq⟩ := hAff_M t ht
    have ht_card4 : (zhTetFinset t).card = 4 := hFC1_M.2.2.1 t ht
    let g_aff : (Fin M₁_ext.n → ℝ) →ᵃ[ℝ] ℝ :=
      proj1_lin.toAffineMap.comp (A_t.comp (fc1sbTetCoordProj t).toAffineMap)
    refine ⟨g_aff, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨_, hu_mem, hu_emb⟩ := hReadoutGen t ht_card4 z hz
      have hφ_z := hA_eq (fc1sbTetCoordProj t z) hu_mem
      dsimp only at hφ_z
      rw [hu_emb] at hφ_z
      rw [hφ_z]
      rfl
    · intro z₁ hz₁ z₂ hz₂
      obtain ⟨_, hu₁, _⟩ := hReadoutGen t ht_card4 z₁ hz₁
      obtain ⟨_, hu₂, _⟩ := hReadoutGen t ht_card4 z₂ hz₂
      have hnorm := hA_diam _ hu₁ _ hu₂
      have hcoord : |g_aff z₁ - g_aff z₂| ≤
          ‖A_t (fc1sbTetCoordProj t z₁) - A_t (fc1sbTetCoordProj t z₂)‖ := by
        change |(A_t (fc1sbTetCoordProj t z₁)).ofLp 1 - (A_t (fc1sbTetCoordProj t z₂)).ofLp 1| ≤
          ‖A_t (fc1sbTetCoordProj t z₁) - A_t (fc1sbTetCoordProj t z₂)‖
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (A_t (fc1sbTetCoordProj t z₁) - A_t (fc1sbTetCoordProj t z₂)) 1
      linarith
    · intro z hz
      have hDecomp : ∀ w : Fin M₁_ext.n → ℝ, g_aff w = g_aff.linear w + g_aff 0 := by
        intro w
        have hv := AffineMap.linear_apply_vsub g_aff w 0
        simp only [vsub_eq_sub, sub_zero] at hv
        linarith
      have hz_basis : z = ∑ u : Fin M₁_ext.n, z u • Pi.single u (1 : ℝ) := by
        ext i
        simp [Pi.single_apply]
      have hlin_z : g_aff.linear z = ∑ u : Fin M₁_ext.n, z u * g_aff.linear (Pi.single u 1) := by
        conv_lhs => rw [hz_basis]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [map_smul, smul_eq_mul]
      have hconst_z : g_aff 0 = ∑ u : Fin M₁_ext.n, z u * g_aff 0 := by
        rw [← Finset.sum_mul, hz.2.1, one_mul]
      rw [hDecomp z, hlin_z, hconst_z, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← mul_add, ← hDecomp (Pi.single u 1)]

  let IsCrossPair : Fin M₁_ext.n × Fin M₁_ext.n → Prop := fun p =>
    u_til p.1 < c₁ ∧
    c₁ < u_til p.2 ∧
    u_til p.2 - u_til p.1 < 1 / 8 ∧
    ∃ t ∈ M₁_ext.tets, p.1 ∈ zhTetFinset t ∧ p.2 ∈ zhTetFinset t

  let E_list : List (Fin M₁_ext.n × Fin M₁_ext.n) :=
    (@Finset.filter _ IsCrossPair (Classical.decPred _) Finset.univ).toList

  let m : ℕ := E_list.length
  let e_fn : Fin m → Fin M₁_ext.n × Fin M₁_ext.n := fun j => E_list[j.val]'j.isLt
  let lam_fn : Fin m → ℝ := fun j =>
    (c₁ - u_til (e_fn j).1) / (u_til (e_fn j).2 - u_til (e_fn j).1)

  have hE_nodup : E_list.Nodup := Finset.nodup_toList _

  have hE_mem_iff : ∀ p : Fin M₁_ext.n × Fin M₁_ext.n, p ∈ E_list ↔ IsCrossPair p := by
    intro p
    simp only [E_list, Finset.mem_toList, @Finset.mem_filter _ _ (Classical.decPred _),
      Finset.mem_univ, true_and]

  have he_isCross : ∀ j : Fin m, IsCrossPair (e_fn j) := fun j =>
    (hE_mem_iff (e_fn j)).mp (List.getElem_mem j.isLt)

  have he_props : ∀ j : Fin m,
      (e_fn j).1 ≠ (e_fn j).2 ∧
      u_til (e_fn j).1 < c₁ ∧
      c₁ < u_til (e_fn j).2 ∧
      u_til (e_fn j).2 - u_til (e_fn j).1 < 1 / 8 ∧
      lam_fn j ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 - lam_fn j) * u_til (e_fn j).1 + lam_fn j * u_til (e_fn j).2 = c₁ ∧
      ∃ t ∈ M₁_ext.tets, (e_fn j).1 ∈ zhTetFinset t ∧ (e_fn j).2 ∈ zhTetFinset t := by
    intro j
    obtain ⟨hlo, hhi, hgap, htet⟩ := he_isCross j
    have hne : (e_fn j).1 ≠ (e_fn j).2 := by
      intro heq; rw [heq] at hlo; linarith
    have hden_pos : 0 < u_til (e_fn j).2 - u_til (e_fn j).1 := by linarith
    have hlam_Ioo : lam_fn j ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp only [lam_fn]
      exact ⟨div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩
    have hlam_comb : (1 - lam_fn j) * u_til (e_fn j).1 + lam_fn j * u_til (e_fn j).2 = c₁ := by
      dsimp only [lam_fn]
      field_simp [hden_pos.ne']
      ring
    exact ⟨hne, hlo, hhi, hgap, hlam_Ioo, hlam_comb, htet⟩

  have he_inj : ∀ i j : Fin m, fc1tPairFinset (e_fn i) = fc1tPairFinset (e_fn j) → i = j := by
    intro i j hpair
    obtain ⟨hi_lo, hi_hi, _, _⟩ := he_isCross i
    obtain ⟨hj_lo, hj_hi, _, _⟩ := he_isCross j
    have h1_mem : (e_fn i).1 ∈ ({(e_fn j).1, (e_fn j).2} : Finset (Fin M₁_ext.n)) := by
      change (e_fn i).1 ∈ fc1tPairFinset (e_fn j)
      rw [← hpair]; simp [fc1tPairFinset]
    have h2_mem : (e_fn i).2 ∈ ({(e_fn j).1, (e_fn j).2} : Finset (Fin M₁_ext.n)) := by
      change (e_fn i).2 ∈ fc1tPairFinset (e_fn j)
      rw [← hpair]; simp [fc1tPairFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1_mem h2_mem
    have hfst : (e_fn i).1 = (e_fn j).1 := by
      rcases h1_mem with h1 | h1
      · exact h1
      · exfalso; rw [h1] at hi_lo; linarith
    have hsnd : (e_fn i).2 = (e_fn j).2 := by
      rcases h2_mem with h2 | h2
      · exfalso; rw [h2] at hi_hi; linarith
      · exact h2
    have heq_p : E_list[i.val]'i.isLt = E_list[j.val]'j.isLt := Prod.ext hfst hsnd
    exact Fin.ext ((hE_nodup.getElem_inj_iff).mp heq_p)

  have hHitActive : ∀ t₁ ∈ M₁_ext.tets,
      ∀ z ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t₁),
      (φ₁ z).2.1 = QuotientAddGroup.mk c₁ →
      ∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₁ := by
    intro t₁ ht₁ z hz hφ_c1
    obtain ⟨g_t, hg_mk, hg_osc, hg_sum⟩ := hTetReadout t₁ ht₁
    have hmk_eq : (QuotientAddGroup.mk (g_t z) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk c₁ := by
      rw [← hg_mk z hz, hφ_c1]
    rcases (hMk_eq_iff (g_t z) c₁).mp hmk_eq with ⟨k₀, hk₀⟩
    have hu_align : ∀ v ∈ zhTetFinset t₁, u_til v = g_t (Pi.single v 1) - (k₀ : ℝ) := by
      intro v hv
      let x_v := g_t (Pi.single v 1) - (k₀ : ℝ)
      have hx_mk : (QuotientAddGroup.mk x_v : AddCircle (1 : ℝ)) = (φ₁ (Pi.single v 1)).2.1 := by
        rw [hg_mk (Pi.single v 1) (hVert_simp _ v hv)]
        exact (hMk_eq_iff x_v (g_t (Pi.single v 1))).mpr ⟨-k₀, by dsimp only [x_v]; push_cast; ring⟩
      have hx_diff : x_v - c₁ = g_t (Pi.single v 1) - g_t z := by
        dsimp only [x_v]; linarith
      have hx_abs : |x_v - c₁| < 1 / 2 := by
        rw [hx_diff]
        linarith [hg_osc (Pi.single v 1) (hVert_simp _ v hv) z hz]
      exact hu_uniq v x_v hx_mk hx_abs
    have hz_sum1 : (∑ v ∈ zhTetFinset t₁, z v) = 1 := by
      have hsub : (∑ u : Fin M₁_ext.n, z u) = ∑ v ∈ zhTetFinset t₁, z v := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hz.2.2 u hu)
      linarith [hz.2.1]
    have hg_sum_tet : g_t z = ∑ v ∈ zhTetFinset t₁, z v * g_t (Pi.single v 1) := by
      rw [hg_sum z hz]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => ?_)
      rw [hz.2.2 u hu, zero_mul]
    have hDiff0 : (∑ v ∈ zhTetFinset t₁, z v * (u_til v - c₁)) = 0 := by
      have hcongr : (∑ v ∈ zhTetFinset t₁, z v * (u_til v - c₁)) =
          ∑ v ∈ zhTetFinset t₁, (z v * g_t (Pi.single v 1) - z v * g_t z) := by
        refine Finset.sum_congr rfl (fun v hv => ?_)
        rw [hu_align v hv]
        have hc1_eq : c₁ = g_t z - (k₀ : ℝ) := by linarith
        rw [hc1_eq]
        ring
      rw [hcongr, Finset.sum_sub_distrib, ← hg_sum_tet, ← Finset.sum_mul, hz_sum1, one_mul, sub_self]
    have hex_pos : ∃ v₀ ∈ zhTetFinset t₁, 0 < z v₀ := by
      by_contra hall0
      simp only [not_exists, not_and, not_lt] at hall0
      have hle0 : (∑ v ∈ zhTetFinset t₁, z v) ≤ 0 := Finset.sum_nonpos hall0
      linarith
    rcases hex_pos with ⟨v₀, hv₀, hzv₀_pos⟩
    have hex_a : ∃ a ∈ zhTetFinset t₁, u_til a < c₁ := by
      by_contra hall_ge
      simp only [not_exists, not_and, not_lt] at hall_ge
      have hall_gt : ∀ v ∈ zhTetFinset t₁, 0 < u_til v - c₁ := by
        intro v hv
        have hne := (hu_til_props v).2.1
        have hge := hall_ge v hv
        exact sub_pos.mpr (lt_of_le_of_ne hge (Ne.symm hne))
      have hterm_pos : 0 < z v₀ * (u_til v₀ - c₁) := mul_pos hzv₀_pos (hall_gt v₀ hv₀)
      have hrest_nn : ∀ v ∈ (zhTetFinset t₁).erase v₀, 0 ≤ z v * (u_til v - c₁) := fun v hv =>
        mul_nonneg (hz.1 v) (le_of_lt (hall_gt v (Finset.mem_of_mem_erase hv)))
      have hsum_pos : 0 < ∑ v ∈ zhTetFinset t₁, z v * (u_til v - c₁) := by
        rw [← Finset.add_sum_erase _ _ hv₀]
        linarith [Finset.sum_nonneg hrest_nn]
      linarith
    have hex_b : ∃ b ∈ zhTetFinset t₁, c₁ < u_til b := by
      by_contra hall_le
      simp only [not_exists, not_and, not_lt] at hall_le
      have hall_lt : ∀ v ∈ zhTetFinset t₁, u_til v - c₁ < 0 := by
        intro v hv
        have hne := (hu_til_props v).2.1
        have hle := hall_le v hv
        exact sub_neg.mpr (lt_of_le_of_ne hle hne)
      have hterm_neg : z v₀ * (u_til v₀ - c₁) < 0 :=
        mul_neg_of_pos_of_neg hzv₀_pos (hall_lt v₀ hv₀)
      have hrest_np : ∀ v ∈ (zhTetFinset t₁).erase v₀, z v * (u_til v - c₁) ≤ 0 := fun v hv =>
        mul_nonpos_of_nonneg_of_nonpos (hz.1 v) (le_of_lt (hall_lt v (Finset.mem_of_mem_erase hv)))
      have hsum_neg : (∑ v ∈ zhTetFinset t₁, z v * (u_til v - c₁)) < 0 := by
        rw [← Finset.add_sum_erase _ _ hv₀]
        linarith [Finset.sum_nonpos hrest_np]
      linarith
    rcases hex_a with ⟨a, ha, hua⟩
    rcases hex_b with ⟨b, hb, hub⟩
    have hgap_ab : u_til b - u_til a < 1 / 8 := by
      rw [hu_align b hb, hu_align a ha]
      have hosc_ba := hg_osc (Pi.single b 1) (hVert_simp _ b hb) (Pi.single a 1) (hVert_simp _ a ha)
      linarith [le_abs_self (g_t (Pi.single b 1) - g_t (Pi.single a 1))]
    have hab_mem : (a, b) ∈ E_list :=
      (hE_mem_iff (a, b)).mpr ⟨hua, hub, hgap_ab, t₁, ht₁, ha, hb⟩
    rcases List.mem_iff_getElem.mp hab_mem with ⟨idx, hidx, heq_ab⟩
    refine ⟨⟨idx, hidx⟩, ?_⟩
    intro x hx
    have he_eq : e_fn ⟨idx, hidx⟩ = (a, b) := heq_ab
    rw [he_eq] at hx
    simp only [fc1tPairFinset, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption

  obtain ⟨j_hit, _⟩ := hHitActive t_hit ht_hit w_hit hw_hit_simp hφ_hit_c1
  have hm_pos : 0 < m := Nat.zero_lt_of_lt j_hit.isLt

  have hInact_M1 : ∀ t₁ ∈ M₁_ext.tets,
      (∀ j : Fin m, ¬ (fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₁)) →
      ∀ z ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t₁),
        (φ₁ z).2.1 ≠ QuotientAddGroup.mk c₁ := by
    intro t₁ ht₁ hInact z hz hEq
    rcases hHitActive t₁ ht₁ z hz hEq with ⟨j, hj⟩
    exact hInact j hj

  have hAct_M1 : ∀ t₁ ∈ M₁_ext.tets,
      (∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₁) →
      (∀ u ∈ zhTetFinset t₁, ∀ v ∈ zhTetFinset t₁,
        (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u, v}) ↔ σ₀ u ≠ σ₀ v) ∧
      (∀ u ∈ zhTetFinset t₁, |u_til u - c₁| < 1 / 8) ∧
      (∀ z ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t₁),
        (φ₁ z).2.1 = QuotientAddGroup.mk (∑ u : Fin M₁_ext.n, z u * u_til u)) ∧
      Disjoint (ι₁_ext '' zhSimplexCarrier M₁_ext.n (zhTetFinset t₁))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe) := by
    intro t₁ ht₁ ⟨j₀, hj₀_sub⟩
    obtain ⟨g_t, hg_mk, hg_osc, hg_sum⟩ := hTetReadout t₁ ht₁
    let a := (e_fn j₀).1
    let b := (e_fn j₀).2
    have ha_t1 : a ∈ zhTetFinset t₁ := hj₀_sub (by simp [fc1tPairFinset, a])
    have hb_t1 : b ∈ zhTetFinset t₁ := hj₀_sub (by simp [fc1tPairFinset, b])
    obtain ⟨hua_lt, hub_gt, hgap_j0, _⟩ := he_isCross j₀
    have ha_close8 : |u_til a - c₁| < 1 / 8 :=
      abs_lt.mpr ⟨by dsimp only [a, b] at *; linarith, by dsimp only [a] at *; linarith⟩
    have hmk_a : (QuotientAddGroup.mk (g_t (Pi.single a 1)) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk (u_til a) := by
      rw [← hg_mk (Pi.single a 1) (hVert_simp _ a ha_t1), (hu_til_props a).2.2.2.2]
    rcases (hMk_eq_iff (g_t (Pi.single a 1)) (u_til a)).mp hmk_a with ⟨k₁, hk₁⟩
    have hu_align : ∀ v ∈ zhTetFinset t₁, u_til v = g_t (Pi.single v 1) - (k₁ : ℝ) := by
      intro v hv
      let y_v := g_t (Pi.single v 1) - (k₁ : ℝ)
      have hy_mk : (QuotientAddGroup.mk y_v : AddCircle (1 : ℝ)) = (φ₁ (Pi.single v 1)).2.1 := by
        rw [hg_mk (Pi.single v 1) (hVert_simp _ v hv)]
        exact (hMk_eq_iff y_v (g_t (Pi.single v 1))).mpr ⟨-k₁, by dsimp only [y_v]; push_cast; ring⟩
      have hy_diff : y_v - c₁ = (g_t (Pi.single v 1) - g_t (Pi.single a 1)) + (u_til a - c₁) := by
        dsimp only [y_v]; linarith
      have hosc_va := hg_osc (Pi.single v 1) (hVert_simp _ v hv) (Pi.single a 1) (hVert_simp _ a ha_t1)
      rcases abs_lt.mp hosc_va with ⟨hva_lo, hva_hi⟩
      rcases abs_lt.mp ha_close8 with ⟨ha_lo, ha_hi⟩
      have hy_abs : |y_v - c₁| < 1 / 2 :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      exact hu_uniq v y_v hy_mk hy_abs
    have hgap_ab16 : u_til b - u_til a < 1 / 16 := by
      rw [hu_align b hb_t1, hu_align a ha_t1]
      have hosc_ba := hg_osc (Pi.single b 1) (hVert_simp _ b hb_t1) (Pi.single a 1) (hVert_simp _ a ha_t1)
      linarith [le_abs_self (g_t (Pi.single b 1) - g_t (Pi.single a 1))]
    have ha_close16 : |u_til a - c₁| < 1 / 16 :=
      abs_lt.mpr ⟨by dsimp only [a, b] at *; linarith, by dsimp only [a] at *; linarith⟩
    have hAll_close8 : ∀ u ∈ zhTetFinset t₁, |u_til u - c₁| < 1 / 8 := by
      intro u hu
      have hdiff_u : u_til u - c₁ = (g_t (Pi.single u 1) - g_t (Pi.single a 1)) + (u_til a - c₁) := by
        rw [hu_align u hu, hu_align a ha_t1]; ring
      have hosc_ua := hg_osc (Pi.single u 1) (hVert_simp _ u hu) (Pi.single a 1) (hVert_simp _ a ha_t1)
      rcases abs_lt.mp hosc_ua with ⟨hua_lo1, hua_hi1⟩
      rcases abs_lt.mp ha_close16 with ⟨ha_lo1, ha_hi1⟩
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hPair_iff : ∀ u ∈ zhTetFinset t₁, ∀ v ∈ zhTetFinset t₁,
        (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u, v}) ↔ σ₀ u ≠ σ₀ v := by
      intro u hu v hv
      constructor
      · rintro ⟨j, hj_eq⟩ hσ_eq
        obtain ⟨hj_lo, hj_hi, _, _⟩ := he_isCross j
        have hσ1 : σ₀ (e_fn j).1 = -1 := (hu_til_props (e_fn j).1).2.2.1.mpr hj_lo
        have hσ2 : σ₀ (e_fn j).2 = 1 := (hu_til_props (e_fn j).2).2.2.2.1.mpr hj_hi
        have hm1 : (e_fn j).1 ∈ ({u, v} : Finset (Fin M₁_ext.n)) := by
          rw [← hj_eq]; simp [fc1tPairFinset]
        have hm2 : (e_fn j).2 ∈ ({u, v} : Finset (Fin M₁_ext.n)) := by
          rw [← hj_eq]; simp [fc1tPairFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;>
          (rw [h1] at hσ1; rw [h2] at hσ2; omega)
      · intro hσ_ne
        rcases hσ₀_pm u with hσu_neg | hσu_pos
        · have hσv_pos : σ₀ v = 1 := by
            rcases hσ₀_pm v with hσv_neg | hσv_pos
            · exfalso; exact hσ_ne (by rw [hσu_neg, hσv_neg])
            · exact hσv_pos
          have hu_lt : u_til u < c₁ := (hu_til_props u).2.2.1.mp hσu_neg
          have hv_gt : c₁ < u_til v := (hu_til_props v).2.2.2.1.mp hσv_pos
          have hgap_uv : u_til v - u_til u < 1 / 8 := by
            rw [hu_align v hv, hu_align u hu]
            have hosc_vu := hg_osc (Pi.single v 1) (hVert_simp _ v hv) (Pi.single u 1) (hVert_simp _ u hu)
            linarith [le_abs_self (g_t (Pi.single v 1) - g_t (Pi.single u 1))]
          have huv_mem : (u, v) ∈ E_list :=
            (hE_mem_iff (u, v)).mpr ⟨hu_lt, hv_gt, hgap_uv, t₁, ht₁, hu, hv⟩
          rcases List.mem_iff_getElem.mp huv_mem with ⟨idx, hidx, heq_uv⟩
          refine ⟨⟨idx, hidx⟩, ?_⟩
          change fc1tPairFinset (E_list[idx]'hidx) = {u, v}
          rw [heq_uv]; rfl
        · have hσv_neg : σ₀ v = -1 := by
            rcases hσ₀_pm v with hσv_neg | hσv_pos
            · exact hσv_neg
            · exfalso; exact hσ_ne (by rw [hσu_pos, hσv_pos])
          have hv_lt : u_til v < c₁ := (hu_til_props v).2.2.1.mp hσv_neg
          have hu_gt : c₁ < u_til u := (hu_til_props u).2.2.2.1.mp hσu_pos
          have hgap_vu : u_til u - u_til v < 1 / 8 := by
            rw [hu_align u hu, hu_align v hv]
            have hosc_uv := hg_osc (Pi.single u 1) (hVert_simp _ u hu) (Pi.single v 1) (hVert_simp _ v hv)
            linarith [le_abs_self (g_t (Pi.single u 1) - g_t (Pi.single v 1))]
          have hvu_mem : (v, u) ∈ E_list :=
            (hE_mem_iff (v, u)).mpr ⟨hv_lt, hu_gt, hgap_vu, t₁, ht₁, hv, hu⟩
          rcases List.mem_iff_getElem.mp hvu_mem with ⟨idx, hidx, heq_vu⟩
          refine ⟨⟨idx, hidx⟩, ?_⟩
          change fc1tPairFinset (E_list[idx]'hidx) = {u, v}
          rw [heq_vu]
          exact Finset.pair_comm v u
    have hLin_mk : ∀ z ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t₁),
        (φ₁ z).2.1 = QuotientAddGroup.mk (∑ u : Fin M₁_ext.n, z u * u_til u) := by
      intro z hz
      rw [hg_mk z hz]
      have hz_sum1 : (∑ v ∈ zhTetFinset t₁, z v) = 1 := by
        have hsub : (∑ u : Fin M₁_ext.n, z u) = ∑ v ∈ zhTetFinset t₁, z v := by
          symm
          exact Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hz.2.2 u hu)
        linarith [hz.2.1]
      have hg_eq : g_t z = (∑ u : Fin M₁_ext.n, z u * u_til u) + (k₁ : ℝ) := by
        have h1 : g_t z = ∑ v ∈ zhTetFinset t₁, z v * g_t (Pi.single v 1) := by
          rw [hg_sum z hz]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => ?_)
          rw [hz.2.2 u hu, zero_mul]
        have h2 : (∑ u : Fin M₁_ext.n, z u * u_til u) = ∑ v ∈ zhTetFinset t₁, z v * u_til v := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => ?_)
          rw [hz.2.2 u hu, zero_mul]
        rw [h1, h2]
        have hcongr : (∑ v ∈ zhTetFinset t₁, z v * g_t (Pi.single v 1)) =
            ∑ v ∈ zhTetFinset t₁, (z v * u_til v + z v * (k₁ : ℝ)) := by
          refine Finset.sum_congr rfl (fun v hv => ?_)
          have hv_eq : g_t (Pi.single v 1) = u_til v + (k₁ : ℝ) := by linarith [hu_align v hv]
          rw [hv_eq]
          ring
        rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_mul, hz_sum1, one_mul]
      exact (hMk_eq_iff (g_t z) (∑ u : Fin M₁_ext.n, z u * u_til u)).mpr
        ⟨k₁, by linarith⟩
    have hDisj_r3 : Disjoint (ι₁_ext '' zhSimplexCarrier M₁_ext.n (zhTetFinset t₁))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hz_r3
      have hφ0 : φ₁ z = (0, 0) := hφ₁_r₃ z ⟨t₁, ht₁, hz⟩ hz_r3
      have hmk0 : (QuotientAddGroup.mk (∑ u : Fin M₁_ext.n, z u * u_til u) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk (0 : ℝ) := by
        rw [← hLin_mk z hz, hφ0]; rfl
      rcases (hMk_eq_iff (∑ u : Fin M₁_ext.n, z u * u_til u) 0).mp hmk0 with ⟨k, hk⟩
      have hz_sum1 : (∑ v ∈ zhTetFinset t₁, z v) = 1 := by
        have hsub : (∑ u : Fin M₁_ext.n, z u) = ∑ v ∈ zhTetFinset t₁, z v := by
          symm
          exact Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hz.2.2 u hu)
        linarith [hz.2.1]
      have hsum_tet : (∑ u : Fin M₁_ext.n, z u * u_til u) = ∑ v ∈ zhTetFinset t₁, z v * u_til v := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => ?_)
        rw [hz.2.2 u hu, zero_mul]
      have hsum_lo : (1 / 4 : ℝ) ≤ ∑ u : Fin M₁_ext.n, z u * u_til u := by
        rw [hsum_tet]
        calc (1 / 4 : ℝ) = (∑ v ∈ zhTetFinset t₁, z v) * (1 / 4 : ℝ) := by rw [hz_sum1, one_mul]
          _ = ∑ v ∈ zhTetFinset t₁, z v * (1 / 4 : ℝ) := Finset.sum_mul _ _ _
          _ ≤ ∑ v ∈ zhTetFinset t₁, z v * u_til v := by
              refine Finset.sum_le_sum (fun v hv => ?_)
              have hv_lo := (abs_lt.mp (hAll_close8 v hv)).1
              exact mul_le_mul_of_nonneg_left (by linarith) (hz.1 v)
      have hsum_hi : (∑ u : Fin M₁_ext.n, z u * u_til u) ≤ 9 / 16 := by
        rw [hsum_tet]
        calc ∑ v ∈ zhTetFinset t₁, z v * u_til v
          _ ≤ ∑ v ∈ zhTetFinset t₁, z v * (9 / 16 : ℝ) := by
              refine Finset.sum_le_sum (fun v hv => ?_)
              have hv_hi := (abs_lt.mp (hAll_close8 v hv)).2
              exact mul_le_mul_of_nonneg_left (by linarith) (hz.1 v)
          _ = (∑ v ∈ zhTetFinset t₁, z v) * (9 / 16 : ℝ) := (Finset.sum_mul _ _ _).symm
          _ = 9 / 16 := by rw [hz_sum1, one_mul]
      have hk_gt : (0 : ℤ) < k := by
        exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith)
      have hk_lt : k < (1 : ℤ) := by
        exact_mod_cast (show (k : ℝ) < (1 : ℝ) by linarith)
      omega
    have ht1_sf : t₁ ∈ S_far := (hSfar_iff t₁).mpr ⟨ht₁, hDisj_r3⟩
    have hDisj_α : Disjoint (ι₁_ext '' zhSimplexCarrier M₁_ext.n (zhTetFinset t₁))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe) := by
      refine Disjoint.mono_left ?_ hDisj_K_α
      intro y hy
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨t₁, ht1_sf, hy⟩)
    exact ⟨hPair_iff, hAll_close8, hLin_mk, hDisj_α⟩

  exact ⟨α_safe, c₁, u_til, σ₀, m, e_fn, lam_fn,
    hr₃_α, hα_hi, hDisj_X₁_α, hc₁_lo, hc₁_hi, hm_pos,
    hσ₀_pm, hu_til_props, he_inj, he_props, hAct_M1, hInact_M1⟩


theorem c2is_proper_slice_bdry_and_link_combinatorics : (∀ (N₀ N₁ : ℕ)
      (C₀ : List (Finset (Fin N₀)))
      (lkEdges : List (Finset (Fin N₁)))
      (μ : Fin N₀ → Fin N₁)
      (sub : Finset (Fin N₀) → Option (Fin N₁)),
      let V₀ := Finset.univ.filter (fun u => ∃ s ∈ C₀, u ∈ s)
      let lkVerts := Finset.univ.filter (fun v => ∃ e ∈ lkEdges, v ∈ e)
      C₀.Nodup →
      (∀ s ∈ C₀, s.card = 2) →
      IsSimpleGraphConn V₀ C₀ →
      (∀ u ∈ V₀, (C₀.filter (fun s => decide (u ∈ s))).length = 2) →
      lkEdges.Nodup →
      Function.Injective μ →
      (∀ s ∈ C₀, ∀ w, sub s = some w → ∀ u ∈ V₀, w ≠ μ u) →
      (∀ s₁ ∈ C₀, ∀ s₂ ∈ C₀, ∀ w, sub s₁ = some w → sub s₂ = some w → s₁ = s₂) →
      (∀ e : Finset (Fin N₁),
        e ∈ lkEdges ↔
          ∃ s ∈ C₀,
            (sub s = none ∧ e = s.image μ) ∨
            (∃ w, sub s = some w ∧ ∃ u ∈ s, e = {μ u, w})) →
      IsSimpleGraphConn lkVerts lkEdges ∧
      ∀ v ∈ lkVerts, (lkEdges.filter (fun e => decide (v ∈ e))).length = 2) →
    ∀ (M₁_ext : ZHCombMan3)
      (σ₀ : Fin M₁_ext.n → ℤ)
      (m : ℕ)
      (e_fn : Fin m → Fin M₁_ext.n × Fin M₁_ext.n)
      (lam_fn : Fin m → ℝ),
      let K₀ := fc1tIterMan M₁_ext m e_fn
      let X₀ := fc1tSliceVerts M₁_ext.n m
      let trisX := fc1SurfTris K₀ X₀
      let π_tot : (Fin K₀.n → ℝ) → (Fin M₁_ext.n → ℝ) := fun w i =>
        w (fc1tCast0 i) +
        ∑ j : Fin m, w (fc1tMidVert M₁_ext.n j) *
          (if i = (e_fn j).1 then 1 - lam_fn j else if i = (e_fn j).2 then lam_fn j else 0)
      IsFC1CombMan3 M₁_ext →
      IsFC1CombMan3 K₀ →
      (∀ w ∈ K₀.carrier, π_tot w ∈ M₁_ext.bdryCarrier ↔ w ∈ K₀.bdryCarrier) →
      (∀ v : Fin M₁_ext.n, σ₀ v = -1 ∨ σ₀ v = 1) →
      (∀ i j : Fin m, fc1tPairFinset (e_fn i) = fc1tPairFinset (e_fn j) → i = j) →
      (∀ j : Fin m,
        (e_fn j).1 ≠ (e_fn j).2 ∧
        σ₀ (e_fn j).1 ≠ σ₀ (e_fn j).2 ∧
        lam_fn j ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∃ t ∈ M₁_ext.tets, (e_fn j).1 ∈ zhTetFinset t ∧ (e_fn j).2 ∈ zhTetFinset t) →
      (∀ t ∈ M₁_ext.tets,
        (∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t) →
        ∀ u ∈ zhTetFinset t, ∀ v ∈ zhTetFinset t,
          (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u, v}) ↔ σ₀ u ≠ σ₀ v) →
      (∀ f : Finset (Fin K₀.n),
        f ∈ trisX ↔ ∃ t ∈ M₁_ext.tets, IsFC1tTetNormalTri e_fn t f) →
      (∀ e : Finset (Fin K₀.n), e.card = 2 → e ⊆ X₀ →
        (∃ t ∈ K₀.tets, e ⊆ zhTetFinset t) → e ∈ surf2Edges K₀.n trisX) →
      (∀ j : Fin m,
        let a := (e_fn j).1
        let b := (e_fn j).2
        let C_ab := (M₁_ext.tets.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {a, b})
        let V_ab := Finset.univ.filter (fun u => ∃ s ∈ C_ab, u ∈ s)
        let lkEdges := (trisX.filter (fun f => decide (fc1tMidVert M₁_ext.n j ∈ f))).map
          (fun f => f \ {fc1tMidVert M₁_ext.n j})
        lkEdges.Nodup ∧
        ∃ (μ : Fin M₁_ext.n → Fin K₀.n)
          (sub : Finset (Fin M₁_ext.n) → Option (Fin K₀.n)),
          Function.Injective μ ∧
          (∀ s ∈ C_ab, ∀ w, sub s = some w → ∀ u ∈ V_ab, w ≠ μ u) ∧
          (∀ s₁ ∈ C_ab, ∀ s₂ ∈ C_ab, ∀ w, sub s₁ = some w → sub s₂ = some w → s₁ = s₂) ∧
          (∀ e : Finset (Fin K₀.n),
            e ∈ lkEdges ↔
              ∃ s ∈ C_ab,
                (sub s = none ∧ e = s.image μ) ∨
                (∃ w, sub s = some w ∧ ∃ u ∈ s, e = {μ u, w}))) →
      surf2Verts K₀.n trisX = X₀ ∧
      (∀ v ∈ X₀,
        (∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ v ∈ f_b) ↔
          ∃ e ∈ surf2BdryEdges K₀.n trisX, v ∈ e) ∧
      (∀ e : Finset (Fin K₀.n), e.card = 2 → e ⊆ X₀ →
        ((∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b) ↔
          e ∈ surf2BdryEdges K₀.n trisX)) ∧
      (∀ f ∈ trisX, ¬ K₀.isBdryFace f) ∧
      (∀ e ∈ surf2Edges K₀.n trisX,
        (trisX.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (trisX.filter (fun f => decide (e ⊆ f))).length = 2) ∧
      (∀ v ∈ X₀,
        let lkEdges := (trisX.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges K₀.n trisX, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges K₀.n trisX, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) :=
by
  intro hTwoRegSubdiv M₁_ext σ₀ m e_fn lam_fn K₀ X₀ trisX π_tot
    hFC1_M1 hFC1_K0 hBdry_π hσ0_pm he_inj he_valid hAct_cons hTris_iff hChord_X0 hLkSubdiv

  
  have hPathSubdiv :
      ∀ (N₀ N₁ : ℕ)
        (C₀ : List (Finset (Fin N₀)))
        (lkEdges : List (Finset (Fin N₁)))
        (μ : Fin N₀ → Fin N₁)
        (sub : Finset (Fin N₀) → Option (Fin N₁)),
        let V₀ := Finset.univ.filter (fun u => ∃ s ∈ C₀, u ∈ s)
        let lkVerts := Finset.univ.filter (fun v => ∃ e ∈ lkEdges, v ∈ e)
        C₀.Nodup →
        (∀ s ∈ C₀, s.card = 2) →
        IsSimpleGraphConn V₀ C₀ →
        (V₀.filter (fun u => (C₀.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 →
        (∀ u ∈ V₀,
          (C₀.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (C₀.filter (fun s => decide (u ∈ s))).length = 2) →
        lkEdges.Nodup →
        Function.Injective μ →
        (∀ s ∈ C₀, ∀ w, sub s = some w → ∀ u ∈ V₀, w ≠ μ u) →
        (∀ s₁ ∈ C₀, ∀ s₂ ∈ C₀, ∀ w, sub s₁ = some w → sub s₂ = some w → s₁ = s₂) →
        (∀ e : Finset (Fin N₁),
          e ∈ lkEdges ↔
            ∃ s ∈ C₀,
              (sub s = none ∧ e = s.image μ) ∨
              (∃ w, sub s = some w ∧ ∃ u ∈ s, e = {μ u, w})) →
        IsSimpleGraphConn lkVerts lkEdges ∧
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro N₀ N₁ C₀ lkEdges μ sub V₀ lkVerts
      hC₀_nodup hC₀_card2 hC₀_conn hC₀_deg1_card hC₀_deg12
      hlk_nodup hμ_inj hsub_disj hsub_inj hlk_iff
    have hPairCancel : ∀ {a x y : Fin N₁}, ({a, x} : Finset (Fin N₁)) = {a, y} → x = y := by
      intro a x y hEq
      have hx : x ∈ ({a, y} : Finset (Fin N₁)) := by rw [← hEq]; simp
      rcases Finset.mem_insert.mp hx with rfl | hx_eq
      · have hy : y ∈ ({x, x} : Finset (Fin N₁)) := by rw [hEq]; simp
        exact (show y = x by simpa using hy).symm
      · exact Finset.mem_singleton.mp hx_eq
    have hMemV₀ : ∀ {s : Finset (Fin N₀)} {u : Fin N₀}, s ∈ C₀ → u ∈ s → u ∈ V₀ :=
      fun {s u} hs hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs, hu⟩
    have hOtherEnd : ∀ {s : Finset (Fin N₀)} {u₀ : Fin N₀},
        s ∈ C₀ → u₀ ∈ s → ∃ d ∈ V₀, s = {u₀, d} := by
      intro s u₀ hs hu₀
      rcases Finset.card_eq_two.mp (hC₀_card2 s hs) with ⟨c, d, _, rfl⟩
      rcases Finset.mem_insert.mp hu₀ with rfl | hu₀_d
      · exact ⟨d, hMemV₀ hs (by simp), rfl⟩
      · rw [Finset.mem_singleton.mp hu₀_d]
        exact ⟨c, hMemV₀ hs (by simp), Finset.pair_comm c d⟩
    have hlkVerts_iff : ∀ v : Fin N₁,
        v ∈ lkVerts ↔ (∃ u ∈ V₀, v = μ u) ∨ (∃ s ∈ C₀, sub s = some v) := by
      intro v
      constructor
      · intro hv
        rcases (Finset.mem_filter.mp hv).2 with ⟨e, he, hv_e⟩
        rcases (hlk_iff e).mp he with ⟨s, hs, ⟨_, rfl⟩ | ⟨w, hsub, u, hu_s, rfl⟩⟩
        · rcases Finset.mem_image.mp hv_e with ⟨u, hu_s, rfl⟩
          exact Or.inl ⟨u, hMemV₀ hs hu_s, rfl⟩
        · rcases Finset.mem_insert.mp hv_e with rfl | hv_w
          · exact Or.inl ⟨u, hMemV₀ hs hu_s, rfl⟩
          · rw [Finset.mem_singleton.mp hv_w]
            exact Or.inr ⟨s, hs, hsub⟩
      · rintro (⟨u, hu_V₀, rfl⟩ | ⟨s, hs, hsub⟩)
        · rcases (Finset.mem_filter.mp hu_V₀).2 with ⟨s, hs, hu_s⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          cases h_opt : sub s with
          | none =>
            exact ⟨s.image μ, (hlk_iff _).mpr ⟨s, hs, Or.inl ⟨h_opt, rfl⟩⟩,
              Finset.mem_image_of_mem μ hu_s⟩
          | some w =>
            exact ⟨{μ u, w}, (hlk_iff _).mpr ⟨s, hs, Or.inr ⟨w, h_opt, u, hu_s, rfl⟩⟩,
              by simp⟩
        · rcases Finset.card_pos.mp (by rw [hC₀_card2 s hs]; omega) with ⟨u, hu_s⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {μ u, v},
            (hlk_iff _).mpr ⟨s, hs, Or.inr ⟨v, hsub, u, hu_s, rfl⟩⟩, by simp⟩
    have hConn : IsSimpleGraphConn lkVerts lkEdges := by
      refine ⟨?_, ?_⟩
      · rcases hC₀_conn.1 with ⟨u₀, hu₀⟩
        exact ⟨μ u₀, (hlkVerts_iff (μ u₀)).mpr (Or.inl ⟨u₀, hu₀, rfl⟩)⟩
      · have hSymm₁ : ∀ {x y : Fin N₁},
            Relation.ReflTransGen (fun a b => ∃ e ∈ lkEdges, a ∈ e ∧ b ∈ e) x y →
            Relation.ReflTransGen (fun a b => ∃ e ∈ lkEdges, a ∈ e ∧ b ∈ e) y x := by
          intro x y hxy
          induction hxy using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | head hac _ ih =>
            rcases hac with ⟨e, he, ha, hc⟩
            exact Relation.ReflTransGen.tail ih ⟨e, he, hc, ha⟩
        have hLiftStep : ∀ {a b : Fin N₀}, (∃ s ∈ C₀, a ∈ s ∧ b ∈ s) →
            Relation.ReflTransGen (fun x y => ∃ e ∈ lkEdges, x ∈ e ∧ y ∈ e) (μ a) (μ b) := by
          rintro a b ⟨s, hs, ha, hb⟩
          cases h_opt : sub s with
          | none =>
            exact Relation.ReflTransGen.single ⟨s.image μ,
              (hlk_iff _).mpr ⟨s, hs, Or.inl ⟨h_opt, rfl⟩⟩,
              Finset.mem_image_of_mem μ ha, Finset.mem_image_of_mem μ hb⟩
          | some w =>
            have h1 : Relation.ReflTransGen (fun x y => ∃ e ∈ lkEdges, x ∈ e ∧ y ∈ e) (μ a) w :=
              Relation.ReflTransGen.single ⟨{μ a, w},
                (hlk_iff _).mpr ⟨s, hs, Or.inr ⟨w, h_opt, a, ha, rfl⟩⟩, by simp, by simp⟩
            exact Relation.ReflTransGen.tail h1
              ⟨{μ b, w}, (hlk_iff _).mpr ⟨s, hs, Or.inr ⟨w, h_opt, b, hb, rfl⟩⟩, by simp, by simp⟩
        have hLiftPath : ∀ {u₁ u₂ : Fin N₀},
            Relation.ReflTransGen (fun a b => ∃ s ∈ C₀, a ∈ s ∧ b ∈ s) u₁ u₂ →
            Relation.ReflTransGen (fun x y => ∃ e ∈ lkEdges, x ∈ e ∧ y ∈ e) (μ u₁) (μ u₂) := by
          intro u₁ u₂ hp
          induction hp using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | head hac _ ih => exact Relation.ReflTransGen.trans (hLiftStep hac) ih
        have hAnchor : ∀ v ∈ lkVerts, ∃ u ∈ V₀,
            Relation.ReflTransGen (fun x y => ∃ e ∈ lkEdges, x ∈ e ∧ y ∈ e) v (μ u) := by
          intro v hv
          rcases (hlkVerts_iff v).mp hv with ⟨u, hu_V₀, rfl⟩ | ⟨s, hs, hsub⟩
          · exact ⟨u, hu_V₀, Relation.ReflTransGen.refl⟩
          · rcases Finset.card_pos.mp (by rw [hC₀_card2 s hs]; omega) with ⟨u, hu_s⟩
            exact ⟨u, hMemV₀ hs hu_s, Relation.ReflTransGen.single ⟨{μ u, v},
              (hlk_iff _).mpr ⟨s, hs, Or.inr ⟨v, hsub, u, hu_s, rfl⟩⟩, by simp, by simp⟩⟩
        intro v₁ hv₁ v₂ hv₂
        rcases hAnchor v₁ hv₁ with ⟨u₁, hu₁, hp₁⟩
        rcases hAnchor v₂ hv₂ with ⟨u₂, hu₂, hp₂⟩
        exact Relation.ReflTransGen.trans hp₁
          (Relation.ReflTransGen.trans (hLiftPath (hC₀_conn.2 u₁ hu₁ u₂ hu₂)) (hSymm₁ hp₂))
    have hDeg_mu : ∀ u₀ ∈ V₀,
        (lkEdges.filter (fun e => decide (μ u₀ ∈ e))).length =
        (C₀.filter (fun s => decide (u₀ ∈ s))).length := by
      intro u₀ hu₀_V₀
      let S₀ := (C₀.filter (fun s => decide (u₀ ∈ s))).toFinset
      let E₁ := (lkEdges.filter (fun e => decide (μ u₀ ∈ e))).toFinset
      have hS₀_card : S₀.card = (C₀.filter (fun s => decide (u₀ ∈ s))).length :=
        List.toFinset_card_of_nodup (hC₀_nodup.filter _)
      have hE₁_card : E₁.card = (lkEdges.filter (fun e => decide (μ u₀ ∈ e))).length :=
        List.toFinset_card_of_nodup (hlk_nodup.filter _)
      rw [← hE₁_card, ← hS₀_card]
      symm
      refine Finset.card_bij
        (fun s _ => match sub s with | none => s.image μ | some w => {μ u₀, w})
        ?_ ?_ ?_
      · intro s hs_mem
        have hs_filt := List.mem_filter.mp (List.mem_toFinset.mp hs_mem)
        have hs_C₀ : s ∈ C₀ := hs_filt.1
        have hu₀_s : u₀ ∈ s := of_decide_eq_true hs_filt.2
        refine List.mem_toFinset.mpr (List.mem_filter.mpr ?_)
        cases h_opt : sub s with
        | none =>
          exact ⟨(hlk_iff _).mpr ⟨s, hs_C₀, Or.inl ⟨h_opt, rfl⟩⟩,
            decide_eq_true (Finset.mem_image_of_mem μ hu₀_s)⟩
        | some w =>
          exact ⟨(hlk_iff _).mpr ⟨s, hs_C₀, Or.inr ⟨w, h_opt, u₀, hu₀_s, rfl⟩⟩,
            decide_eq_true (by simp)⟩
      · intro s₁ hs₁_mem s₂ hs₂_mem hEq
        have hs₁_filt := List.mem_filter.mp (List.mem_toFinset.mp hs₁_mem)
        have hs₂_filt := List.mem_filter.mp (List.mem_toFinset.mp hs₂_mem)
        have hs₁_C₀ : s₁ ∈ C₀ := hs₁_filt.1
        have hu₀_s₁ : u₀ ∈ s₁ := of_decide_eq_true hs₁_filt.2
        have hs₂_C₀ : s₂ ∈ C₀ := hs₂_filt.1
        have hu₀_s₂ : u₀ ∈ s₂ := of_decide_eq_true hs₂_filt.2
        cases h₁ : sub s₁ <;> cases h₂ : sub s₂
        · simp only [h₁, h₂] at hEq
          exact Finset.image_injective hμ_inj hEq
        · rename_i w₂
          simp only [h₁, h₂] at hEq
          rcases hOtherEnd hs₁_C₀ hu₀_s₁ with ⟨d₁, hd₁_V₀, rfl⟩
          simp only [Finset.image_insert, Finset.image_singleton] at hEq
          exact absurd (hPairCancel hEq).symm (hsub_disj s₂ hs₂_C₀ w₂ h₂ d₁ hd₁_V₀)
        · rename_i w₁
          simp only [h₁, h₂] at hEq
          rcases hOtherEnd hs₂_C₀ hu₀_s₂ with ⟨d₂, hd₂_V₀, rfl⟩
          simp only [Finset.image_insert, Finset.image_singleton] at hEq
          exact absurd (hPairCancel hEq) (hsub_disj s₁ hs₁_C₀ w₁ h₁ d₂ hd₂_V₀)
        · rename_i w₁ w₂
          simp only [h₁, h₂] at hEq
          have hw : w₁ = w₂ := hPairCancel hEq
          subst hw
          exact hsub_inj s₁ hs₁_C₀ s₂ hs₂_C₀ w₁ h₁ h₂
      · intro e he_mem
        have he_filt := List.mem_filter.mp (List.mem_toFinset.mp he_mem)
        have he_lk : e ∈ lkEdges := he_filt.1
        have hμu₀_e : μ u₀ ∈ e := of_decide_eq_true he_filt.2
        rcases (hlk_iff e).mp he_lk with ⟨s, hs_C₀, ⟨h_none, rfl⟩ | ⟨w, h_some, u, hu_s, rfl⟩⟩
        · rcases Finset.mem_image.mp hμu₀_e with ⟨u', hu'_s, hμ_eq⟩
          have hu' : u' = u₀ := hμ_inj hμ_eq
          subst hu'
          refine ⟨s, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hs_C₀, decide_eq_true hu'_s⟩), ?_⟩
          simp [h_none]
        · rcases Finset.mem_insert.mp hμu₀_e with hμ_eq | hμ_w
          · have hu : u₀ = u := hμ_inj hμ_eq
            subst hu
            refine ⟨s, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hs_C₀, decide_eq_true hu_s⟩), ?_⟩
            simp [h_some]
          · exact absurd (Finset.mem_singleton.mp hμ_w).symm
              (hsub_disj s hs_C₀ w h_some u₀ hu₀_V₀)
    have hDeg_mid : ∀ s₀ ∈ C₀, ∀ w₀ : Fin N₁, sub s₀ = some w₀ →
        (lkEdges.filter (fun e => decide (w₀ ∈ e))).length = 2 := by
      intro s₀ hs₀ w₀ hsub₀
      rcases Finset.card_eq_two.mp (hC₀_card2 s₀ hs₀) with ⟨c, d, hcd, hs₀_eq⟩
      let E_w := (lkEdges.filter (fun e => decide (w₀ ∈ e))).toFinset
      have hEw_card : E_w.card = (lkEdges.filter (fun e => decide (w₀ ∈ e))).length :=
        List.toFinset_card_of_nodup (hlk_nodup.filter _)
      have hEw_eq : E_w = {{μ c, w₀}, {μ d, w₀}} := by
        ext e
        simp only [E_w, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨he_lk, hw₀_e⟩
          rcases (hlk_iff e).mp he_lk with ⟨s, hs_C₀, ⟨_, rfl⟩ | ⟨w, h_some, u, hu_s, rfl⟩⟩
          · rcases Finset.mem_image.mp hw₀_e with ⟨u, hu_s, hμ_eq⟩
            exact absurd hμ_eq.symm (hsub_disj s₀ hs₀ w₀ hsub₀ u (hMemV₀ hs_C₀ hu_s))
          · rcases Finset.mem_insert.mp hw₀_e with hw_μ | hw_eq
            · exact absurd hw_μ (hsub_disj s₀ hs₀ w₀ hsub₀ u (hMemV₀ hs_C₀ hu_s))
            · have hw_eq' : w₀ = w := Finset.mem_singleton.mp hw_eq
              subst hw_eq'
              have hs_eq : s = s₀ := hsub_inj s hs_C₀ s₀ hs₀ w₀ h_some hsub₀
              subst hs_eq
              rw [hs₀_eq] at hu_s
              rcases Finset.mem_insert.mp hu_s with rfl | hu_d
              · exact Or.inl rfl
              · rw [Finset.mem_singleton.mp hu_d]
                exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨(hlk_iff _).mpr ⟨s₀, hs₀, Or.inr ⟨w₀, hsub₀, c, by rw [hs₀_eq]; simp, rfl⟩⟩,
              by simp⟩
          · exact ⟨(hlk_iff _).mpr ⟨s₀, hs₀, Or.inr ⟨w₀, hsub₀, d, by rw [hs₀_eq]; simp, rfl⟩⟩,
              by simp⟩
      have hPair_ne : ({μ c, w₀} : Finset (Fin N₁)) ≠ {μ d, w₀} := by
        intro hEq
        rw [Finset.pair_comm (μ c) w₀, Finset.pair_comm (μ d) w₀] at hEq
        exact hcd (hμ_inj (hPairCancel hEq))
      rw [← hEw_card, hEw_eq, Finset.card_pair hPair_ne]
    have hDeg12 : ∀ v ∈ lkVerts,
        (lkEdges.filter (fun e => decide (v ∈ e))).length = 1 ∨
        (lkEdges.filter (fun e => decide (v ∈ e))).length = 2 := by
      intro v hv
      rcases (hlkVerts_iff v).mp hv with ⟨u₀, hu₀, rfl⟩ | ⟨s₀, hs₀, hsub₀⟩
      · rw [hDeg_mu u₀ hu₀]
        exact hC₀_deg12 u₀ hu₀
      · exact Or.inr (hDeg_mid s₀ hs₀ v hsub₀)
    have hFilter_eq :
        lkVerts.filter (fun v => (lkEdges.filter (fun e => decide (v ∈ e))).length = 1) =
        (V₀.filter (fun u => (C₀.filter (fun s => decide (u ∈ s))).length = 1)).image μ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hv_lk, hdeg1⟩
        rcases (hlkVerts_iff v).mp hv_lk with ⟨u₀, hu₀, rfl⟩ | ⟨s₀, hs₀, hsub₀⟩
        · exact ⟨u₀, ⟨hu₀, by rw [← hDeg_mu u₀ hu₀]; exact hdeg1⟩, rfl⟩
        · have h2 := hDeg_mid s₀ hs₀ v hsub₀
          omega
      · rintro ⟨u₀, ⟨hu₀, hdeg0⟩, rfl⟩
        exact ⟨(hlkVerts_iff (μ u₀)).mpr (Or.inl ⟨u₀, hu₀, rfl⟩),
          by rw [hDeg_mu u₀ hu₀]; exact hdeg0⟩
    refine ⟨hConn, ?_, hDeg12⟩
    rw [hFilter_eq, Finset.card_image_of_injective _ hμ_inj]
    exact hC₀_deg1_card

  
  have hEdgeLink :
      ∀ (M : ZHCombMan3) (a b : Fin M.n),
        IsFC1CombMan3 M →
        a ≠ b →
        (∃ t ∈ M.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
        let C_ab := (M.tets.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {a, b})
        let V_ab := Finset.univ.filter (fun u => ∃ s ∈ C_ab, u ∈ s)
        C_ab.Nodup ∧
        (∀ s ∈ C_ab, s.card = 2) ∧
        IsSimpleGraphConn V_ab C_ab ∧
        ((∃ f₀ : Finset (Fin M.n), M.isBdryFace f₀ ∧ {a, b} ⊆ f₀) →
          (V_ab.filter (fun u => (C_ab.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ V_ab,
            (C_ab.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (C_ab.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ f₀ : Finset (Fin M.n), M.isBdryFace f₀ ∧ {a, b} ⊆ f₀) →
          ∀ u ∈ V_ab, (C_ab.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro M a b hFC1 hab ⟨t₀, ht₀, ha₀, hb₀⟩ C_ab V_ab
    have hTets_nodup : M.tets.Nodup := List.Nodup.of_map zhTetFinset hFC1.2.1
    have hCab_nodup : C_ab.Nodup := by
      refine List.Nodup.map_on ?_ (hTets_nodup.filter _)
      intro t₁ ht₁ t₂ ht₂ hEq
      have ht₁_f := List.mem_filter.mp ht₁
      have ht₂_f := List.mem_filter.mp ht₂
      have hsub₁ : ({a, b} : Finset (Fin M.n)) ⊆ zhTetFinset t₁ := by
        have hab₁ := of_decide_eq_true ht₁_f.2
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx_b
        · exact hab₁.1
        · rw [Finset.mem_singleton.mp hx_b]; exact hab₁.2
      have hsub₂ : ({a, b} : Finset (Fin M.n)) ⊆ zhTetFinset t₂ := by
        have hab₂ := of_decide_eq_true ht₂_f.2
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx_b
        · exact hab₂.1
        · rw [Finset.mem_singleton.mp hx_b]; exact hab₂.2
      have hSetEq : zhTetFinset t₁ = zhTetFinset t₂ := by
        rw [← Finset.sdiff_union_of_subset hsub₁, hEq, Finset.sdiff_union_of_subset hsub₂]
      exact List.inj_on_of_nodup_map hFC1.2.1 ht₁_f.1 ht₂_f.1 hSetEq
    have hCab_card2 : ∀ s ∈ C_ab, s.card = 2 := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨t, ht_filt, rfl⟩
      have ht_mem : t ∈ M.tets := (List.mem_filter.mp ht_filt).1
      have hab_t := of_decide_eq_true (List.mem_filter.mp ht_filt).2
      have hsub : ({a, b} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx_b
        · exact hab_t.1
        · rw [Finset.mem_singleton.mp hx_b]; exact hab_t.2
      rw [Finset.card_sdiff_of_subset hsub, hFC1.2.2.1 t ht_mem, Finset.card_pair hab]
    let lkTris_a := (M.tets.filter (fun t => decide (a ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {a})
    have hb_in_lkVerts : b ∈ surf2Verts M.n lkTris_a := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, zhTetFinset t₀ \ {a}, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨t₀, List.mem_filter.mpr ⟨ht₀, decide_eq_true ha₀⟩, rfl⟩
      · exact Finset.mem_sdiff.mpr ⟨hb₀, Finset.notMem_singleton.mpr hab.symm⟩
    have hLkEdges_eq :
        (lkTris_a.filter (fun f => decide (b ∈ f))).map (fun f => f \ {b}) = C_ab := by
      dsimp only [lkTris_a, C_ab]
      rw [List.filter_map, List.filter_filter, List.map_map]
      have hFiltEq :
          M.tets.filter (fun t =>
            ((fun f => decide (b ∈ f)) ∘ fun t => zhTetFinset t \ {a}) t &&
            decide (a ∈ zhTetFinset t)) =
          M.tets.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t)) := by
        refine List.filter_congr (fun t _ => ?_)
        simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_singleton, hab.symm,
          not_false_eq_true, and_true, Bool.decide_and]
        exact Bool.and_comm _ _
      rw [hFiltEq]
      refine List.map_congr_left (fun t _ => ?_)
      ext x
      simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hClause7 := hFC1.2.2.2.2.2.2 a
    by_cases ha_bdry : ∃ f : Finset (Fin M.n), M.isBdryFace f ∧ a ∈ f
    · obtain ⟨hDisk, hBdryEdges_iff, _⟩ := hClause7.2 ha_bdry
      have hVertSpec := hDisk.2.2.2.2.1 b hb_in_lkVerts
      dsimp only at hVertSpec
      rw [hLkEdges_eq] at hVertSpec
      have hBdryEdge_b_iff :
          (∃ e₀ ∈ surf2BdryEdges M.n lkTris_a, b ∈ e₀) ↔
          (∃ f₀ : Finset (Fin M.n), M.isBdryFace f₀ ∧ {a, b} ⊆ f₀) := by
        constructor
        · rintro ⟨e₀, he₀, hb_e₀⟩
          have he₀_spec := (hBdryEdges_iff e₀).mp he₀
          refine ⟨insert a e₀, he₀_spec.2.2, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx_b
          · exact Finset.mem_insert_self x e₀
          · rw [Finset.mem_singleton.mp hx_b]
            exact Finset.mem_insert_of_mem hb_e₀
        · rintro ⟨f₀, hf₀, hab_f₀⟩
          have ha_f₀ : a ∈ f₀ := hab_f₀ (by simp)
          have hb_f₀ : b ∈ f₀ := hab_f₀ (by simp)
          refine ⟨f₀.erase a, (hBdryEdges_iff (f₀.erase a)).mpr ?_,
            Finset.mem_erase.mpr ⟨hab.symm, hb_f₀⟩⟩
          refine ⟨?_, Finset.notMem_erase a f₀, ?_⟩
          · rw [Finset.card_erase_of_mem ha_f₀, hf₀.1]
          · rwa [Finset.insert_erase ha_f₀]
      rw [hBdryEdge_b_iff] at hVertSpec
      exact ⟨hCab_nodup, hCab_card2, hVertSpec.1, hVertSpec.2.1, hVertSpec.2.2⟩
    · have ha_no_bdry : ∀ f : Finset (Fin M.n), M.isBdryFace f → a ∉ f :=
        fun f hf haf => ha_bdry ⟨f, hf, haf⟩
      have hClosed := (hClause7.1 ha_no_bdry).1
      have hVertSpec := hClosed.2.2.2.2 b hb_in_lkVerts
      dsimp only at hVertSpec
      rw [hLkEdges_eq] at hVertSpec
      refine ⟨hCab_nodup, hCab_card2, hVertSpec.1, ?_, fun _ => hVertSpec.2⟩
      rintro ⟨f₀, hf₀, hab_f₀⟩
      exact absurd (hab_f₀ (by simp)) (ha_no_bdry f₀ hf₀)

  
  let suppX : Finset (Fin K₀.n) → Finset (Fin M₁_ext.n) := fun s =>
    (Finset.univ.filter (fun j : Fin m => fc1tMidVert M₁_ext.n j ∈ s)).biUnion
      (fun j => fc1tPairFinset (e_fn j))

  have hPiBdry_iff : ∀ s : Finset (Fin K₀.n),
      s.Nonempty →
      s ⊆ X₀ →
      (∃ τ ∈ K₀.tets, s ⊆ zhTetFinset τ) →
      ((∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ s ⊆ f_b) ↔
        ∃ f₀ : Finset (Fin M₁_ext.n), M₁_ext.isBdryFace f₀ ∧ suppX s ⊆ f₀) := by
    intro s hs_ne hs_X0 ⟨τ, hτ, hs_τ⟩
    let w_s : Fin K₀.n → ℝ := fun x => if x ∈ s then (1 : ℝ) / (s.card : ℝ) else 0
    have hcard_pos : 0 < s.card := Finset.card_pos.mpr hs_ne
    have hrcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hcard_pos
    have hinv_pos : (0 : ℝ) < (1 : ℝ) / (s.card : ℝ) := div_pos one_pos hrcard_pos
    have hw_nonneg : ∀ x : Fin K₀.n, 0 ≤ w_s x := by
      intro x; dsimp only [w_s]; split_ifs
      · exact hinv_pos.le
      · exact le_rfl
    have hw_zero_iff : ∀ x : Fin K₀.n, w_s x = 0 ↔ x ∉ s := by
      intro x; dsimp only [w_s]; split_ifs with hx
      · exact ⟨fun h => absurd h hinv_pos.ne', fun h => absurd hx h⟩
      · exact ⟨fun _ => hx, fun _ => rfl⟩
    have hw_sum : ∑ x : Fin K₀.n, w_s x = 1 := by
      have hsub : (∑ x : Fin K₀.n, w_s x) = ∑ x ∈ s, w_s x := by
        symm
        exact Finset.sum_subset (Finset.subset_univ s) (fun x _ hx => (hw_zero_iff x).mpr hx)
      rw [hsub]
      have hconst : (∑ x ∈ s, w_s x) = ∑ _x ∈ s, (1 : ℝ) / (s.card : ℝ) :=
        Finset.sum_congr rfl (fun x hx => if_pos hx)
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ 1 hrcard_pos.ne']
    have hw_carr : w_s ∈ K₀.carrier :=
      ⟨τ, hτ, hw_nonneg, hw_sum, fun x hx => (hw_zero_iff x).mpr (fun hxs => hx (hs_τ hxs))⟩
    have hw_K0_bdry_iff :
        (∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ s ⊆ f_b) ↔ w_s ∈ K₀.bdryCarrier := by
      constructor
      · rintro ⟨f_b, hf_b, hs_fb⟩
        exact ⟨f_b, hf_b, hw_nonneg, hw_sum,
          fun x hx => (hw_zero_iff x).mpr (fun hxs => hx (hs_fb hxs))⟩
      · rintro ⟨f_b, hf_b, hw_fb⟩
        refine ⟨f_b, hf_b, fun x hxs => ?_⟩
        by_contra hxfb
        exact ((hw_zero_iff x).mp (hw_fb.2.2 x hxfb)) hxs
    have hw_cast0 : ∀ i : Fin M₁_ext.n, w_s (fc1tCast0 i) = 0 := by
      intro i
      apply (hw_zero_iff _).mpr
      intro his
      have hi_X0 := hs_X0 his
      have hi_ge : M₁_ext.n ≤ (fc1tCast0 i : Fin K₀.n).val := (Finset.mem_filter.mp hi_X0).2
      have hi_lt : (fc1tCast0 i : Fin K₀.n).val < M₁_ext.n := i.isLt
      omega
    let wt : Fin m → Fin M₁_ext.n → ℝ := fun j i =>
      if i = (e_fn j).1 then 1 - lam_fn j else if i = (e_fn j).2 then lam_fn j else 0
    have hwt_nonneg : ∀ j i, 0 ≤ wt j i := by
      intro j i
      have hlam := (he_valid j).2.2.1
      dsimp only [wt]
      split_ifs
      · linarith [hlam.2]
      · linarith [hlam.1]
      · exact le_rfl
    have hwt_zero_iff : ∀ j i, wt j i = 0 ↔ i ∉ fc1tPairFinset (e_fn j) := by
      intro j i
      have hab := (he_valid j).1
      have hlam := (he_valid j).2.2.1
      dsimp only [wt, fc1tPairFinset]
      by_cases h1 : i = (e_fn j).1
      · subst h1
        simp only [ite_true, Finset.mem_insert, true_or, not_true_eq_false, iff_false]
        linarith [hlam.2]
      · by_cases h2 : i = (e_fn j).2
        · subst h2
          simp only [if_neg h1, ite_true, Finset.mem_insert, Finset.mem_singleton, or_true,
            not_true_eq_false, iff_false]
          linarith [hlam.1]
        · simp [h1, h2]
    have hwt_sum : ∀ j : Fin m, ∑ i : Fin M₁_ext.n, wt j i = 1 := by
      intro j
      have hab := (he_valid j).1
      have hsub : (∑ i : Fin M₁_ext.n, wt j i) = ∑ i ∈ ({(e_fn j).1, (e_fn j).2} : Finset _), wt j i := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => (hwt_zero_iff j i).mpr hi)
      rw [hsub, Finset.sum_pair hab]
      dsimp only [wt]
      rw [if_pos rfl, if_neg hab.symm, if_pos rfl]
      ring
    have hπ_eq : ∀ i : Fin M₁_ext.n, π_tot w_s i = ∑ j : Fin m, w_s (fc1tMidVert M₁_ext.n j) * wt j i := by
      intro i
      dsimp only [π_tot, wt]
      rw [hw_cast0 i, zero_add]
    have hπ_nonneg : ∀ i : Fin M₁_ext.n, 0 ≤ π_tot w_s i := by
      intro i
      rw [hπ_eq i]
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (hw_nonneg _) (hwt_nonneg j i))
    have hπ_sum : ∑ i : Fin M₁_ext.n, π_tot w_s i = 1 := by
      simp_rw [hπ_eq]
      rw [Finset.sum_comm]
      have h1 : (∑ j : Fin m, ∑ i : Fin M₁_ext.n, w_s (fc1tMidVert M₁_ext.n j) * wt j i) =
          ∑ j : Fin m, w_s (fc1tMidVert M₁_ext.n j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.mul_sum, hwt_sum j, mul_one]
      rw [h1]
      have htot := hw_sum
      change (∑ x : Fin (M₁_ext.n + m), w_s x) = 1 at htot
      rw [Fin.sum_univ_add] at htot
      have hcast_zero : (∑ i : Fin M₁_ext.n, w_s (Fin.castAdd m i)) = 0 :=
        Finset.sum_eq_zero (fun i _ => hw_cast0 i)
      have hnat_eq : (∑ j : Fin m, w_s (Fin.natAdd M₁_ext.n j)) =
          ∑ j : Fin m, w_s (fc1tMidVert M₁_ext.n j) := rfl
      rw [hcast_zero, zero_add, hnat_eq] at htot
      exact htot
    have hπ_zero_iff : ∀ i : Fin M₁_ext.n, π_tot w_s i = 0 ↔ i ∉ suppX s := by
      intro i
      rw [hπ_eq i, Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hw_nonneg _) (hwt_nonneg j i))]
      simp only [Finset.mem_univ, forall_true_left, mul_eq_zero, hw_zero_iff, hwt_zero_iff,
        suppX, Finset.mem_biUnion, Finset.mem_filter, true_and, not_exists, not_and_or]
    have hπ_M1_bdry_iff :
        π_tot w_s ∈ M₁_ext.bdryCarrier ↔
        ∃ f₀ : Finset (Fin M₁_ext.n), M₁_ext.isBdryFace f₀ ∧ suppX s ⊆ f₀ := by
      constructor
      · rintro ⟨f₀, hf₀, hπ_f₀⟩
        refine ⟨f₀, hf₀, fun i hiU => ?_⟩
        by_contra hif₀
        exact ((hπ_zero_iff i).mp (hπ_f₀.2.2 i hif₀)) hiU
      · rintro ⟨f₀, hf₀, hU_f₀⟩
        exact ⟨f₀, hf₀, hπ_nonneg, hπ_sum,
          fun i hif₀ => (hπ_zero_iff i).mpr (fun hiU => hif₀ (hU_f₀ hiU))⟩
    exact hw_K0_bdry_iff.trans ((hBdry_π w_s hw_carr).symm.trans hπ_M1_bdry_iff)

  
  have hTris_nodup : trisX.Nodup := by
    dsimp only [trisX, fc1SurfTris]
    exact (Finset.nodup_toList _).filter _

  have hMid_inj : Function.Injective (fc1tMidVert M₁_ext.n (m := m)) := by
    intro j₁ j₂ hEq
    have hv := congrArg Fin.val hEq
    dsimp only [fc1tMidVert] at hv
    exact Fin.ext (by omega)

  have hMem_X0_iff : ∀ v : Fin K₀.n, v ∈ X₀ ↔ ∃ j : Fin m, v = fc1tMidVert M₁_ext.n j := by
    intro v
    simp only [X₀, fc1tSliceVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv
      refine ⟨⟨v.val - M₁_ext.n, by omega⟩, Fin.ext ?_⟩
      dsimp only [fc1tMidVert]
      omega
    · rintro ⟨j, rfl⟩
      dsimp only [fc1tMidVert]
      omega

  have hSuppX_mono : ∀ {s₁ s₂ : Finset (Fin K₀.n)}, s₁ ⊆ s₂ → suppX s₁ ⊆ suppX s₂ :=
    fun hsub => Finset.biUnion_subset_biUnion_of_subset_left _
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsub (Finset.mem_filter.mp hj).2⟩)

  have hSuppX_pair : ∀ j₁ j₂ : Fin m,
      suppX {fc1tMidVert M₁_ext.n j₁, fc1tMidVert M₁_ext.n j₂} =
        fc1tPairFinset (e_fn j₁) ∪ fc1tPairFinset (e_fn j₂) := by
    intro j₁ j₂
    have hfilt : Finset.univ.filter (fun k : Fin m =>
        fc1tMidVert M₁_ext.n k ∈ ({fc1tMidVert M₁_ext.n j₁, fc1tMidVert M₁_ext.n j₂} : Finset _)) =
        {j₁, j₂} := by
      ext k
      simp [hMid_inj.eq_iff]
    dsimp only [suppX]
    rw [hfilt, Finset.biUnion_insert, Finset.singleton_biUnion]

  have hPair_inj : Function.Injective (fun j : Fin m => fc1tPairFinset (e_fn j)) :=
    fun i j h => he_inj i j h

  have hParent_eq : ∀ t ∈ M₁_ext.tets, ∀ f : Finset (Fin K₀.n),
      IsFC1tTetNormalTri e_fn t f → suppX f = zhTetFinset t := by
    intro t ht f hNorm
    rcases hNorm with ⟨hf_card, hf_sub, _⟩
    let J_t := Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ zhTetFinset t)
    let I_f := Finset.univ.filter (fun j : Fin m => fc1tMidVert M₁_ext.n j ∈ f)
    have hIf_sub_Jt : I_f ⊆ J_t := by
      intro j hj
      have hj_f : fc1tMidVert M₁_ext.n j ∈ f := (Finset.mem_filter.mp hj).2
      rcases Finset.mem_image.mp (hf_sub hj_f) with ⟨j', hj'_Jt, hj'_eq⟩
      rwa [hMid_inj hj'_eq] at hj'_Jt
    have hIf_img : I_f.image (fc1tMidVert M₁_ext.n) = f := by
      ext x
      simp only [I_f, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj_f, rfl⟩; exact hj_f
      · intro hxf
        rcases Finset.mem_image.mp (hf_sub hxf) with ⟨j, _, rfl⟩
        exact ⟨j, hxf, rfl⟩
    have hIf_card : I_f.card = 3 := by
      have h := Finset.card_image_of_injective I_f hMid_inj
      rw [hIf_img, hf_card] at h
      exact h.symm
    have hSupp_sub : suppX f ⊆ zhTetFinset t := by
      refine Finset.biUnion_subset.mpr (fun j hj => ?_)
      exact (Finset.mem_filter.mp (hIf_sub_Jt hj)).2
    have hSt_card : (zhTetFinset t).card = 4 := hFC1_M1.2.2.1 t ht
    have hSupp_le4 : (suppX f).card ≤ 4 := hSt_card ▸ Finset.card_le_card hSupp_sub
    let E_fam := I_f.image (fun j => fc1tPairFinset (e_fn j))
    have hEfam_card : E_fam.card = 3 := by
      rw [Finset.card_image_of_injective I_f hPair_inj, hIf_card]
    have hEfam_sub : E_fam ⊆ (suppX f).powersetCard 2 := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨j, hj_If, rfl⟩
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_biUnion_of_mem (fun k => fc1tPairFinset (e_fn k)) hj_If,
         Finset.card_pair (he_valid j).1⟩
    have hChoose_ge3 : 3 ≤ (suppX f).card.choose 2 := by
      have hle := Finset.card_le_card hEfam_sub
      rwa [hEfam_card, Finset.card_powersetCard] at hle
    have hSupp_ge3 : 3 ≤ (suppX f).card := by
      by_contra hlt
      have hc : (suppX f).card = 0 ∨ (suppX f).card = 1 ∨ (suppX f).card = 2 := by omega
      rcases hc with h0 | h1 | h2
      · simp [h0] at hChoose_ge3
      · simp [h1] at hChoose_ge3
      · simp [h2] at hChoose_ge3
    have hSupp_ne3 : (suppX f).card ≠ 3 := by
      intro hc3
      have hPow_card : ((suppX f).powersetCard 2).card = 3 := by
        rw [Finset.card_powersetCard, hc3]; decide
      have hEfam_eq : E_fam = (suppX f).powersetCard 2 :=
        Finset.eq_of_subset_of_card_le hEfam_sub (by omega)
      rcases Finset.card_eq_three.mp hc3 with ⟨u, v, w, huv, huw, hvw, hSupp_uvw⟩
      have hDiff_pair : ∀ x y : Fin M₁_ext.n, x ≠ y → {x, y} ⊆ suppX f → σ₀ x ≠ σ₀ y := by
        intro x y hxy hsub_xy
        have hmem_pow : ({x, y} : Finset (Fin M₁_ext.n)) ∈ (suppX f).powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨hsub_xy, Finset.card_pair hxy⟩
        rw [← hEfam_eq] at hmem_pow
        rcases Finset.mem_image.mp hmem_pow with ⟨j, _, hj_eq⟩
        intro hσ_eq
        have h1 : (e_fn j).1 ∈ ({x, y} : Finset (Fin M₁_ext.n)) := by
          rw [← hj_eq]; simp [fc1tPairFinset]
        have h2 : (e_fn j).2 ∈ ({x, y} : Finset (Fin M₁_ext.n)) := by
          rw [← hj_eq]; simp [fc1tPairFinset]
        have hσ1 : σ₀ (e_fn j).1 = σ₀ x := by
          rcases Finset.mem_insert.mp h1 with h | h
          · rw [h]
          · rw [Finset.mem_singleton.mp h, hσ_eq]
        have hσ2 : σ₀ (e_fn j).2 = σ₀ x := by
          rcases Finset.mem_insert.mp h2 with h | h
          · rw [h]
          · rw [Finset.mem_singleton.mp h, hσ_eq]
        exact (he_valid j).2.1 (hσ1.trans hσ2.symm)
      have huv_σ : σ₀ u ≠ σ₀ v := hDiff_pair u v huv (by
        rw [hSupp_uvw]; intro z hz; simp at hz ⊢; tauto)
      have huw_σ : σ₀ u ≠ σ₀ w := hDiff_pair u w huw (by
        rw [hSupp_uvw]; intro z hz; simp at hz ⊢; tauto)
      have hvw_σ : σ₀ v ≠ σ₀ w := hDiff_pair v w hvw (by
        rw [hSupp_uvw]; intro z hz; simp at hz ⊢; tauto)
      rcases hσ0_pm u with hu | hu <;> rcases hσ0_pm v with hv | hv <;>
        rcases hσ0_pm w with hw | hw <;> omega
    exact Finset.eq_of_subset_of_card_le hSupp_sub (by omega)

  have hParent_unique : ∀ {t₁ t₂ : Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n}
      {f : Finset (Fin K₀.n)},
      t₁ ∈ M₁_ext.tets → t₂ ∈ M₁_ext.tets →
      IsFC1tTetNormalTri e_fn t₁ f → IsFC1tTetNormalTri e_fn t₂ f → t₁ = t₂ := by
    intro t₁ t₂ f ht₁ ht₂ hN₁ hN₂
    have hSetEq : zhTetFinset t₁ = zhTetFinset t₂ :=
      (hParent_eq t₁ ht₁ f hN₁).symm.trans (hParent_eq t₂ ht₂ f hN₂)
    exact List.inj_on_of_nodup_map hFC1_M1.2.1 ht₁ ht₂ hSetEq

  let φ_or : Fin m → Fin M₁_ext.n × Fin M₁_ext.n := fun j =>
    if σ₀ (e_fn j).1 = -1 then e_fn j else ((e_fn j).2, (e_fn j).1)
  have hφ_pair : ∀ j : Fin m, fc1tPairFinset (φ_or j) = fc1tPairFinset (e_fn j) := by
    intro j; dsimp only [φ_or, fc1tPairFinset]; split_ifs
    · rfl
    · exact Finset.pair_comm _ _
  have hφ_signs : ∀ j : Fin m, σ₀ (φ_or j).1 = -1 ∧ σ₀ (φ_or j).2 = 1 := by
    intro j
    have hdiff := (he_valid j).2.1
    dsimp only [φ_or]
    rcases hσ0_pm (e_fn j).1 with h1 | h1 <;> rcases hσ0_pm (e_fn j).2 with h2 | h2
    · exfalso; exact hdiff (h1.trans h2.symm)
    · rw [if_pos h1]; exact ⟨h1, h2⟩
    · rw [if_neg (by omega)]; exact ⟨h2, h1⟩
    · exfalso; exact hdiff (h1.trans h2.symm)
  have hφ_inj : Function.Injective φ_or := by
    intro i j hEq
    apply he_inj
    rw [← hφ_pair i, ← hφ_pair j, hEq]

  have hActive_class : ∀ t ∈ M₁_ext.tets,
      (∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t) →
      let J_t := Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ zhTetFinset t)
      let M_t := J_t.image (fc1tMidVert M₁_ext.n)
      (J_t.card = 3 ∧ (∀ f, IsFC1tTetNormalTri e_fn t f ↔ f = M_t)) ∨
      (J_t.card = 4 ∧
        (∀ j ∈ J_t, ∃ j' ∈ J_t, j' ≠ j ∧
          fc1tPairFinset (e_fn j') = zhTetFinset t \ fc1tPairFinset (e_fn j)) ∧
        ∃ (j_min j_opp : Fin m),
          j_min ∈ J_t ∧ j_opp ∈ J_t ∧ j_min ≠ j_opp ∧
          fc1tPairFinset (e_fn j_opp) = zhTetFinset t \ fc1tPairFinset (e_fn j_min) ∧
          ∀ f, IsFC1tTetNormalTri e_fn t f ↔
            (f.card = 3 ∧ f ⊆ M_t ∧ {fc1tMidVert M₁_ext.n j_min, fc1tMidVert M₁_ext.n j_opp} ⊆ f)) := by
    intro t ht hAct J_t M_t
    let S_t := zhTetFinset t
    have hSt_card : S_t.card = 4 := hFC1_M1.2.2.1 t ht
    let S_neg := S_t.filter (fun u => σ₀ u = -1)
    let S_pos := S_t.filter (fun u => σ₀ u = 1)
    have hDisj_np : Disjoint S_neg S_pos := by
      refine Finset.disjoint_filter.mpr (fun u _ h1 h2 => ?_)
      omega
    have hUnion_np : S_neg ∪ S_pos = S_t := by
      ext u
      simp only [S_neg, S_pos, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      · intro hu
        rcases hσ0_pm u with h | h
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, h⟩
    have hSum_np : S_neg.card + S_pos.card = 4 := by
      rw [← Finset.card_union_of_disjoint hDisj_np, hUnion_np, hSt_card]
    rcases hAct with ⟨j₀, hj₀_sub⟩
    have hNeg_pos : 1 ≤ S_neg.card := by
      refine Finset.card_pos.mpr ⟨(φ_or j₀).1, Finset.mem_filter.mpr ⟨?_, (hφ_signs j₀).1⟩⟩
      exact hj₀_sub (by rw [← hφ_pair j₀]; simp [fc1tPairFinset])
    have hPos_pos : 1 ≤ S_pos.card := by
      refine Finset.card_pos.mpr ⟨(φ_or j₀).2, Finset.mem_filter.mpr ⟨?_, (hφ_signs j₀).2⟩⟩
      exact hj₀_sub (by rw [← hφ_pair j₀]; simp [fc1tPairFinset])
    have hJt_card_prod : J_t.card = S_neg.card * S_pos.card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun j _ => φ_or j) ?_ ?_ ?_
      · intro j hj
        have hj_sub : fc1tPairFinset (φ_or j) ⊆ S_t := by
          rw [hφ_pair j]; exact (Finset.mem_filter.mp hj).2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hj_sub (by simp [fc1tPairFinset]), (hφ_signs j).1⟩,
           Finset.mem_filter.mpr ⟨hj_sub (by simp [fc1tPairFinset]), (hφ_signs j).2⟩⟩
      · intro j₁ _ j₂ _ hEq
        exact hφ_inj hEq
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have hu_t : p.1 ∈ S_t := (Finset.mem_filter.mp hp1).1
        have hu_neg : σ₀ p.1 = -1 := (Finset.mem_filter.mp hp1).2
        have hv_t : p.2 ∈ S_t := (Finset.mem_filter.mp hp2).1
        have hv_pos : σ₀ p.2 = 1 := (Finset.mem_filter.mp hp2).2
        obtain ⟨j, hj_eq⟩ :=
          (hAct_cons t ht ⟨j₀, hj₀_sub⟩ p.1 hu_t p.2 hv_t).mpr (by omega)
        have hj_Jt : j ∈ J_t := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
          rw [hj_eq]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxp2
          · exact hu_t
          · rw [Finset.mem_singleton.mp hxp2]; exact hv_t
        refine ⟨j, hj_Jt, ?_⟩
        have hpair : ({(φ_or j).1, (φ_or j).2} : Finset (Fin M₁_ext.n)) = {p.1, p.2} := by
          change fc1tPairFinset (φ_or j) = {p.1, p.2}
          rw [hφ_pair j, hj_eq]
        have h1_mem : (φ_or j).1 ∈ ({p.1, p.2} : Finset (Fin M₁_ext.n)) := by
          rw [← hpair]; simp
        have h2_mem : (φ_or j).2 ∈ ({p.1, p.2} : Finset (Fin M₁_ext.n)) := by
          rw [← hpair]; simp
        have hf1 : (φ_or j).1 = p.1 := by
          rcases Finset.mem_insert.mp h1_mem with h | h
          · exact h
          · have h' := Finset.mem_singleton.mp h
            have hs := (hφ_signs j).1
            rw [h', hv_pos] at hs; omega
        have hf2 : (φ_or j).2 = p.2 := by
          rcases Finset.mem_insert.mp h2_mem with h | h
          · have hs := (hφ_signs j).2
            rw [h, hu_neg] at hs; omega
          · exact Finset.mem_singleton.mp h
        exact Prod.ext hf1 hf2
    have hCard_cases :
        (S_neg.card = 1 ∧ S_pos.card = 3) ∨
        (S_neg.card = 3 ∧ S_pos.card = 1) ∨
        (S_neg.card = 2 ∧ S_pos.card = 2) := by omega
    rcases hCard_cases with ⟨hn1, hp3⟩ | ⟨hn3, hp1⟩ | ⟨hn2, hp2⟩
    · left
      have hJt3 : J_t.card = 3 := by rw [hJt_card_prod, hn1, hp3]
      have hMt3 : M_t.card = 3 := by
        rw [Finset.card_image_of_injective J_t hMid_inj, hJt3]
      refine ⟨hJt3, fun f => ?_⟩
      unfold IsFC1tTetNormalTri
      change (f.card = 3 ∧ f ⊆ M_t ∧ _) ↔ f = M_t
      constructor
      · rintro ⟨hf3, hf_sub, _⟩
        exact Finset.eq_of_subset_of_card_le hf_sub (by omega)
      · rintro rfl
        refine ⟨hMt3, Finset.Subset.rfl, fun j_m hjm _ j_o _ h_opp => ?_⟩
        exfalso
        rcases Finset.card_eq_one.mp hn1 with ⟨u₀, hu₀_eq⟩
        have hu_m : (φ_or j_m).1 = u₀ := by
          have hm : (φ_or j_m).1 ∈ S_neg := Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hjm).2 (by rw [← hφ_pair j_m]; simp [fc1tPairFinset]),
             (hφ_signs j_m).1⟩
          rwa [hu₀_eq, Finset.mem_singleton] at hm
        have hu_o : (φ_or j_o).1 = u₀ := by
          have ho_sub : fc1tPairFinset (e_fn j_o) ⊆ S_t :=
            h_opp ▸ Finset.sdiff_subset
          have ho : (φ_or j_o).1 ∈ S_neg := Finset.mem_filter.mpr
            ⟨ho_sub (by rw [← hφ_pair j_o]; simp [fc1tPairFinset]), (hφ_signs j_o).1⟩
          rwa [hu₀_eq, Finset.mem_singleton] at ho
        have hin_m : u₀ ∈ fc1tPairFinset (e_fn j_m) := by
          rw [← hφ_pair j_m, ← hu_m]; simp [fc1tPairFinset]
        have hin_o : u₀ ∈ fc1tPairFinset (e_fn j_o) := by
          rw [← hφ_pair j_o, ← hu_o]; simp [fc1tPairFinset]
        rw [h_opp] at hin_o
        exact (Finset.mem_sdiff.mp hin_o).2 hin_m
    · left
      have hJt3 : J_t.card = 3 := by rw [hJt_card_prod, hn3, hp1]
      have hMt3 : M_t.card = 3 := by
        rw [Finset.card_image_of_injective J_t hMid_inj, hJt3]
      refine ⟨hJt3, fun f => ?_⟩
      unfold IsFC1tTetNormalTri
      change (f.card = 3 ∧ f ⊆ M_t ∧ _) ↔ f = M_t
      constructor
      · rintro ⟨hf3, hf_sub, _⟩
        exact Finset.eq_of_subset_of_card_le hf_sub (by omega)
      · rintro rfl
        refine ⟨hMt3, Finset.Subset.rfl, fun j_m hjm _ j_o _ h_opp => ?_⟩
        exfalso
        rcases Finset.card_eq_one.mp hp1 with ⟨v₀, hv₀_eq⟩
        have hv_m : (φ_or j_m).2 = v₀ := by
          have hm : (φ_or j_m).2 ∈ S_pos := Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hjm).2 (by rw [← hφ_pair j_m]; simp [fc1tPairFinset]),
             (hφ_signs j_m).2⟩
          rwa [hv₀_eq, Finset.mem_singleton] at hm
        have hv_o : (φ_or j_o).2 = v₀ := by
          have ho_sub : fc1tPairFinset (e_fn j_o) ⊆ S_t :=
            h_opp ▸ Finset.sdiff_subset
          have ho : (φ_or j_o).2 ∈ S_pos := Finset.mem_filter.mpr
            ⟨ho_sub (by rw [← hφ_pair j_o]; simp [fc1tPairFinset]), (hφ_signs j_o).2⟩
          rwa [hv₀_eq, Finset.mem_singleton] at ho
        have hin_m : v₀ ∈ fc1tPairFinset (e_fn j_m) := by
          rw [← hφ_pair j_m, ← hv_m]; simp [fc1tPairFinset]
        have hin_o : v₀ ∈ fc1tPairFinset (e_fn j_o) := by
          rw [← hφ_pair j_o, ← hv_o]; simp [fc1tPairFinset]
        rw [h_opp] at hin_o
        exact (Finset.mem_sdiff.mp hin_o).2 hin_m
    · right
      have hJt4 : J_t.card = 4 := by rw [hJt_card_prod, hn2, hp2]
      have hOpp_ex : ∀ j ∈ J_t, ∃ j' ∈ J_t, j' ≠ j ∧
          fc1tPairFinset (e_fn j') = S_t \ fc1tPairFinset (e_fn j) := by
        intro j hj
        have hj_sub : fc1tPairFinset (φ_or j) ⊆ S_t := by
          rw [hφ_pair j]; exact (Finset.mem_filter.mp hj).2
        let u₁ := (φ_or j).1
        let v₁ := (φ_or j).2
        have hu₁_neg : u₁ ∈ S_neg :=
          Finset.mem_filter.mpr ⟨hj_sub (by simp [u₁, fc1tPairFinset]), (hφ_signs j).1⟩
        have hv₁_pos : v₁ ∈ S_pos :=
          Finset.mem_filter.mpr ⟨hj_sub (by simp [v₁, fc1tPairFinset]), (hφ_signs j).2⟩
        have hNeg_rem : (S_neg.erase u₁).card = 1 := by
          rw [Finset.card_erase_of_mem hu₁_neg, hn2]
        have hPos_rem : (S_pos.erase v₁).card = 1 := by
          rw [Finset.card_erase_of_mem hv₁_pos, hp2]
        rcases Finset.card_eq_one.mp hNeg_rem with ⟨u₂, hu₂_eq⟩
        rcases Finset.card_eq_one.mp hPos_rem with ⟨v₂, hv₂_eq⟩
        have hu₂_mem : u₂ ∈ S_neg.erase u₁ := by rw [hu₂_eq]; simp
        have hv₂_mem : v₂ ∈ S_pos.erase v₁ := by rw [hv₂_eq]; simp
        have hu₂_ne : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂_mem).1
        have hu₂_neg : u₂ ∈ S_neg := (Finset.mem_erase.mp hu₂_mem).2
        have hv₂_ne : v₂ ≠ v₁ := (Finset.mem_erase.mp hv₂_mem).1
        have hv₂_pos : v₂ ∈ S_pos := (Finset.mem_erase.mp hv₂_mem).2
        have hSneg_pair : S_neg = {u₁, u₂} := by
          rw [← Finset.insert_erase hu₁_neg, hu₂_eq]
        have hSpos_pair : S_pos = {v₁, v₂} := by
          rw [← Finset.insert_erase hv₁_pos, hv₂_eq]
        have hSdiff_eq : S_t \ fc1tPairFinset (e_fn j) = {u₂, v₂} := by
          rw [← hφ_pair j, ← hUnion_np, hSneg_pair, hSpos_pair]
          have hpair_uv : fc1tPairFinset (φ_or j) = {u₁, v₁} := rfl
          rw [hpair_uv]
          have hu₂_ne_v₁ : u₂ ≠ v₁ := by
            intro hEq
            have h1 := (Finset.mem_filter.mp hu₂_neg).2
            have h2 := (Finset.mem_filter.mp hv₁_pos).2
            rw [hEq] at h1; omega
          have hv₂_ne_u₁ : v₂ ≠ u₁ := by
            intro hEq
            have h1 := (Finset.mem_filter.mp hv₂_pos).2
            have h2 := (Finset.mem_filter.mp hu₁_neg).2
            rw [hEq] at h1; omega
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨(rfl | rfl) | (rfl | rfl), hnot⟩
            · exfalso; exact hnot (Or.inl rfl)
            · exact Or.inl rfl
            · exfalso; exact hnot (Or.inr rfl)
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl (Or.inr rfl), by simp [hu₂_ne, hu₂_ne_v₁]⟩
            · exact ⟨Or.inr (Or.inr rfl), by simp [hv₂_ne_u₁, hv₂_ne]⟩
        have hu₂_t : u₂ ∈ S_t := (Finset.mem_filter.mp hu₂_neg).1
        have hv₂_t : v₂ ∈ S_t := (Finset.mem_filter.mp hv₂_pos).1
        have hσ_diff : σ₀ u₂ ≠ σ₀ v₂ := by
          rw [(Finset.mem_filter.mp hu₂_neg).2, (Finset.mem_filter.mp hv₂_pos).2]; decide
        obtain ⟨j', hj'_eq⟩ :=
          (hAct_cons t ht ⟨j₀, hj₀_sub⟩ u₂ hu₂_t v₂ hv₂_t).mpr hσ_diff
        have hj'_opp : fc1tPairFinset (e_fn j') = S_t \ fc1tPairFinset (e_fn j) :=
          hj'_eq.trans hSdiff_eq.symm
        have hj'_Jt : j' ∈ J_t :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'_opp ▸ Finset.sdiff_subset⟩
        have hj'_ne : j' ≠ j := by
          intro hEq
          subst hEq
          have hu₂_in : u₂ ∈ fc1tPairFinset (e_fn j') := by rw [hj'_eq]; simp
          rw [hj'_opp] at hu₂_in
          exact (Finset.mem_sdiff.mp hu₂_in).2 (by rw [hj'_eq]; simp)
        exact ⟨j', hj'_Jt, hj'_ne, hj'_opp⟩
      have hJt_ne : J_t.Nonempty := Finset.card_pos.mp (by omega)
      let j_min := J_t.min' hJt_ne
      have hj_min_mem : j_min ∈ J_t := Finset.min'_mem J_t hJt_ne
      obtain ⟨j_opp, hj_opp_mem, hj_opp_ne, hj_opp_eq⟩ := hOpp_ex j_min hj_min_mem
      refine ⟨hJt4, hOpp_ex, j_min, j_opp, hj_min_mem, hj_opp_mem, hj_opp_ne.symm, hj_opp_eq,
        fun f => ?_⟩
      unfold IsFC1tTetNormalTri
      change (f.card = 3 ∧ f ⊆ M_t ∧ _) ↔ _
      constructor
      · rintro ⟨hf3, hf_sub, hmin_clause⟩
        exact ⟨hf3, hf_sub,
          hmin_clause j_min hj_min_mem (fun j' hj' => Finset.min'_le J_t j' hj')
            j_opp hj_opp_mem hj_opp_eq⟩
      · rintro ⟨hf3, hf_sub, hD_sub⟩
        refine ⟨hf3, hf_sub, fun j_m hjm hjm_le j_o _ hjo_eq => ?_⟩
        have hjm_eq : j_m = j_min :=
          le_antisymm (hjm_le j_min hj_min_mem) (Finset.min'_le J_t j_m hjm)
        subst hjm_eq
        have hjo_eq' : j_o = j_opp := he_inj j_o j_opp (hjo_eq.trans hj_opp_eq.symm)
        subst hjo_eq'
        exact hD_sub

  have hSurfVerts : surf2Verts K₀.n trisX = X₀ := by
    ext v
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, hf_tris, hv_f⟩
      rcases (hTris_iff f).mp hf_tris with ⟨t, _, _, hf_sub, _⟩
      rcases Finset.mem_image.mp (hf_sub hv_f) with ⟨j, _, rfl⟩
      exact (hMem_X0_iff _).mpr ⟨j, rfl⟩
    · intro hv_X0
      rcases (hMem_X0_iff v).mp hv_X0 with ⟨j₀, rfl⟩
      rcases (he_valid j₀).2.2.2 with ⟨t, ht, ha_t, hb_t⟩
      have hj₀_sub : fc1tPairFinset (e_fn j₀) ⊆ zhTetFinset t := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxb
        · exact ha_t
        · rw [Finset.mem_singleton.mp hxb]; exact hb_t
      let J_t := Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ zhTetFinset t)
      let M_t := J_t.image (fc1tMidVert M₁_ext.n)
      have hj₀_Jt : j₀ ∈ J_t := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_sub⟩
      have hv_Mt : fc1tMidVert M₁_ext.n j₀ ∈ M_t := Finset.mem_image_of_mem _ hj₀_Jt
      rcases hActive_class t ht ⟨j₀, hj₀_sub⟩ with ⟨_, hNorm_iff⟩ |
        ⟨hJt4, _, j_min, j_opp, hj_min_mem, hj_opp_mem, hj_min_ne, _, hNorm_iff⟩
      · exact ⟨M_t, (hTris_iff M_t).mpr ⟨t, ht, (hNorm_iff M_t).mpr rfl⟩, hv_Mt⟩
      · let D_t : Finset (Fin K₀.n) := {fc1tMidVert M₁_ext.n j_min, fc1tMidVert M₁_ext.n j_opp}
        have hDt_sub : D_t ⊆ M_t := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx_opp
          · exact Finset.mem_image_of_mem _ hj_min_mem
          · rw [Finset.mem_singleton.mp hx_opp]
            exact Finset.mem_image_of_mem _ hj_opp_mem
        have hDt_card : D_t.card = 2 := Finset.card_pair (hMid_inj.ne hj_min_ne)
        have hMt_card : M_t.card = 4 := by
          rw [Finset.card_image_of_injective J_t hMid_inj, hJt4]
        by_cases hv_Dt : fc1tMidVert M₁_ext.n j₀ ∈ D_t
        · have hRem_pos : 0 < (M_t \ D_t).card := by
            rw [Finset.card_sdiff_of_subset hDt_sub]; omega
          rcases Finset.card_pos.mp hRem_pos with ⟨m_a, hma_sdiff⟩
          have hma_Mt : m_a ∈ M_t := (Finset.mem_sdiff.mp hma_sdiff).1
          have hma_not : m_a ∉ D_t := (Finset.mem_sdiff.mp hma_sdiff).2
          let f := insert m_a D_t
          have hf_Norm : IsFC1tTetNormalTri e_fn t f := (hNorm_iff f).mpr
            ⟨by rw [Finset.card_insert_of_notMem hma_not, hDt_card],
             Finset.insert_subset_iff.mpr ⟨hma_Mt, hDt_sub⟩,
             Finset.subset_insert m_a D_t⟩
          exact ⟨f, (hTris_iff f).mpr ⟨t, ht, hf_Norm⟩, Finset.mem_insert_of_mem hv_Dt⟩
        · let f := insert (fc1tMidVert M₁_ext.n j₀) D_t
          have hf_Norm : IsFC1tTetNormalTri e_fn t f := (hNorm_iff f).mpr
            ⟨by rw [Finset.card_insert_of_notMem hv_Dt, hDt_card],
             Finset.insert_subset_iff.mpr ⟨hv_Mt, hDt_sub⟩,
             Finset.subset_insert _ D_t⟩
          exact ⟨f, (hTris_iff f).mpr ⟨t, ht, hf_Norm⟩, Finset.mem_insert_self _ D_t⟩

  have hTriSupp4 : ∀ f ∈ trisX, (suppX f).card = 4 := by
    intro f hf
    rcases (hTris_iff f).mp hf with ⟨t, ht, hNorm⟩
    rw [hParent_eq t ht f hNorm, hFC1_M1.2.2.1 t ht]

  have hUnique_E3 : ∀ (j₁ j₂ : Fin m), j₁ ≠ j₂ →
      let E₂ := fc1tPairFinset (e_fn j₁) ∪ fc1tPairFinset (e_fn j₂)
      E₂.card = 3 →
      ∀ t ∈ M₁_ext.tets, E₂ ⊆ zhTetFinset t →
        ∃! f : Finset (Fin K₀.n),
          IsFC1tTetNormalTri e_fn t f ∧
          ({fc1tMidVert M₁_ext.n j₁, fc1tMidVert M₁_ext.n j₂} : Finset (Fin K₀.n)) ⊆ f := by
    intro j₁ j₂ hj₁₂ E₂ hE₂_card3 t ht hE₂_sub
    let e : Finset (Fin K₀.n) := {fc1tMidVert M₁_ext.n j₁, fc1tMidVert M₁_ext.n j₂}
    have he_card : e.card = 2 := Finset.card_pair (hMid_inj.ne hj₁₂)
    have hA₁_sub : fc1tPairFinset (e_fn j₁) ⊆ zhTetFinset t :=
      Finset.subset_union_left.trans hE₂_sub
    have hA₂_sub : fc1tPairFinset (e_fn j₂) ⊆ zhTetFinset t :=
      Finset.subset_union_right.trans hE₂_sub
    let J_t := Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ zhTetFinset t)
    let M_t := J_t.image (fc1tMidVert M₁_ext.n)
    have hj₁_Jt : j₁ ∈ J_t := Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hA₁_sub⟩
    have hj₂_Jt : j₂ ∈ J_t := Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hA₂_sub⟩
    have he_Mt : e ⊆ M_t := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx₂
      · exact Finset.mem_image_of_mem _ hj₁_Jt
      · rw [Finset.mem_singleton.mp hx₂]; exact Finset.mem_image_of_mem _ hj₂_Jt
    rcases hActive_class t ht ⟨j₁, hA₁_sub⟩ with ⟨_, hNorm_iff⟩ |
      ⟨hJt4, hOpp_ex, j_min, j_opp, hj_min_mem, hj_opp_mem, hj_min_ne, hj_opp_eq, hNorm_iff⟩
    · refine ⟨M_t, ⟨(hNorm_iff M_t).mpr rfl, he_Mt⟩, ?_⟩
      rintro f ⟨hf_N, _⟩
      exact (hNorm_iff f).mp hf_N
    · let D_t : Finset (Fin K₀.n) := {fc1tMidVert M₁_ext.n j_min, fc1tMidVert M₁_ext.n j_opp}
      have hDt_card : D_t.card = 2 := Finset.card_pair (hMid_inj.ne hj_min_ne)
      have hDt_Mt : D_t ⊆ M_t := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx_opp
        · exact Finset.mem_image_of_mem _ hj_min_mem
        · rw [Finset.mem_singleton.mp hx_opp]; exact Finset.mem_image_of_mem _ hj_opp_mem
      have hSupp_Dt : suppX D_t = zhTetFinset t := by
        rw [hSuppX_pair j_min j_opp, hj_opp_eq]
        exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hj_min_mem).2
      have he_ne_Dt : e ≠ D_t := by
        intro hEq
        have hc := congrArg (fun s => (suppX s).card) hEq
        rw [hSuppX_pair j₁ j₂, hSupp_Dt, hFC1_M1.2.2.1 t ht] at hc
        change E₂.card = 4 at hc
        omega
      have hNotDisj : ¬ Disjoint e D_t := by
        intro hDisj
        have hj₁_ne_min : j₁ ≠ j_min := by
          intro h; subst h
          exact Finset.disjoint_left.mp hDisj
            (show fc1tMidVert M₁_ext.n j₁ ∈ e by simp [e]) (by simp [D_t])
        have hj₁_ne_opp : j₁ ≠ j_opp := by
          intro h; subst h
          exact Finset.disjoint_left.mp hDisj
            (show fc1tMidVert M₁_ext.n j₁ ∈ e by simp [e]) (by simp [D_t])
        have hj₂_ne_min : j₂ ≠ j_min := by
          intro h; subst h
          exact Finset.disjoint_left.mp hDisj
            (show fc1tMidVert M₁_ext.n j₂ ∈ e by simp [e]) (by simp [D_t])
        have hj₂_ne_opp : j₂ ≠ j_opp := by
          intro h; subst h
          exact Finset.disjoint_left.mp hDisj
            (show fc1tMidVert M₁_ext.n j₂ ∈ e by simp [e]) (by simp [D_t])
        obtain ⟨j₁', hj₁'_Jt, hj₁'_ne_j₁, hj₁'_eq⟩ := hOpp_ex j₁ hj₁_Jt
        have hj₁'_ne_j₂ : j₁' ≠ j₂ := by
          intro h; subst h
          have hU : E₂ = zhTetFinset t := by
            dsimp only [E₂]
            rw [hj₁'_eq]
            exact Finset.union_sdiff_of_subset hA₁_sub
          have hc4 : E₂.card = 4 := by rw [hU, hFC1_M1.2.2.1 t ht]
          omega
        have hj₁'_ne_min : j₁' ≠ j_min := by
          intro h; subst h
          have hA1_eq : fc1tPairFinset (e_fn j₁) = fc1tPairFinset (e_fn j_opp) := by
            rw [hj_opp_eq, hj₁'_eq, Finset.sdiff_sdiff_eq_self hA₁_sub]
          exact hj₁_ne_opp (he_inj j₁ j_opp hA1_eq)
        have hj₁'_ne_opp : j₁' ≠ j_opp := by
          intro h; subst h
          have hA1_eq : fc1tPairFinset (e_fn j₁) = fc1tPairFinset (e_fn j_min) := by
            have hmin_sub : fc1tPairFinset (e_fn j_min) ⊆ zhTetFinset t :=
              (Finset.mem_filter.mp hj_min_mem).2
            have heq_sdiff : zhTetFinset t \ fc1tPairFinset (e_fn j₁) =
                zhTetFinset t \ fc1tPairFinset (e_fn j_min) := hj₁'_eq.symm.trans hj_opp_eq
            rw [← Finset.sdiff_sdiff_eq_self hA₁_sub, heq_sdiff,
                Finset.sdiff_sdiff_eq_self hmin_sub]
          exact hj₁_ne_min (he_inj j₁ j_min hA1_eq)
        let F₅ : Finset (Fin m) := {j₁', j₁, j₂, j_min, j_opp}
        have hF₅_sub : F₅ ⊆ J_t := by
          intro x hx
          simp only [F₅, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact hj₁'_Jt
          · exact hj₁_Jt
          · exact hj₂_Jt
          · exact hj_min_mem
          · exact hj_opp_mem
        have hF₅_card : F₅.card = 5 := by
          dsimp only [F₅]
          rw [Finset.card_insert_of_notMem (by simp [hj₁'_ne_j₁, hj₁'_ne_j₂, hj₁'_ne_min, hj₁'_ne_opp]),
              Finset.card_insert_of_notMem (by simp [hj₁₂, hj₁_ne_min, hj₁_ne_opp]),
              Finset.card_insert_of_notMem (by simp [hj₂_ne_min, hj₂_ne_opp]),
              Finset.card_pair hj_min_ne]
        have hle : F₅.card ≤ J_t.card := Finset.card_le_card hF₅_sub
        change J_t.card = 4 at hJt4
        omega
      have hInter_ne : (e ∩ D_t).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hNotDisj
      have hInter_pos : 1 ≤ (e ∩ D_t).card := Finset.card_pos.mpr hInter_ne
      have hInter_lt2 : (e ∩ D_t).card < 2 := by
        by_contra hge2
        have he_eq_inter : e ∩ D_t = e :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have he_sub_Dt : e ⊆ D_t := by rw [← he_eq_inter]; exact Finset.inter_subset_right
        exact he_ne_Dt (Finset.eq_of_subset_of_card_le he_sub_Dt (by omega))
      have hUnion_card3 : (e ∪ D_t).card = 3 := by
        have h := Finset.card_union_add_card_inter e D_t
        omega
      refine ⟨e ∪ D_t,
        ⟨(hNorm_iff (e ∪ D_t)).mpr ⟨hUnion_card3, Finset.union_subset he_Mt hDt_Mt,
          Finset.subset_union_right⟩, Finset.subset_union_left⟩, ?_⟩
      rintro f ⟨hf_N, he_f⟩
      rcases (hNorm_iff f).mp hf_N with ⟨hf3, _, hDt_f⟩
      have hSub_union : e ∪ D_t ⊆ f := Finset.union_subset he_f hDt_f
      exact (Finset.eq_of_subset_of_card_le hSub_union (by omega)).symm

  have hPairEdge_E3 : ∀ (j₁ j₂ : Fin m),
      j₁ ≠ j₂ →
      let E₂ := fc1tPairFinset (e_fn j₁) ∪ fc1tPairFinset (e_fn j₂)
      E₂.card = 3 →
      (∃ t ∈ M₁_ext.tets, E₂ ⊆ zhTetFinset t) →
      ({fc1tMidVert M₁_ext.n j₁, fc1tMidVert M₁_ext.n j₂} : Finset (Fin K₀.n)) ∈
        surf2Edges K₀.n trisX := by
    intro j₁ j₂ hj₁₂ E₂ hE₂_card3 ⟨t, ht, hE₂_sub⟩
    obtain ⟨f, ⟨hf_Norm, he_f⟩, _⟩ := hUnique_E3 j₁ j₂ hj₁₂ hE₂_card3 t ht hE₂_sub
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.card_pair (hMid_inj.ne hj₁₂),
       f, (hTris_iff f).mpr ⟨t, ht, hf_Norm⟩, he_f⟩

  have hEdgeSpec : ∀ e ∈ surf2Edges K₀.n trisX,
      ((suppX e).card = 3 ∨ (suppX e).card = 4) ∧
      ((trisX.filter (fun f => decide (e ⊆ f))).length = 1 ∨
       (trisX.filter (fun f => decide (e ⊆ f))).length = 2) ∧
      (e ∈ surf2BdryEdges K₀.n trisX ↔ M₁_ext.isBdryFace (suppX e)) := by
    intro e he_surf
    rcases (Finset.mem_filter.mp he_surf).2 with ⟨he_card2, f₀, hf₀_tris, he_f₀⟩
    rcases (hTris_iff f₀).mp hf₀_tris with ⟨t₀, ht₀, hNorm₀⟩
    rcases Finset.card_eq_two.mp he_card2 with ⟨v₁, v₂, hv₁₂, rfl⟩
    have hv₁_X0 : v₁ ∈ X₀ := by
      rw [← hSurfVerts]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, f₀, hf₀_tris, he_f₀ (by simp)⟩
    have hv₂_X0 : v₂ ∈ X₀ := by
      rw [← hSurfVerts]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v₂, f₀, hf₀_tris, he_f₀ (by simp)⟩
    rcases (hMem_X0_iff v₁).mp hv₁_X0 with ⟨j₁, rfl⟩
    rcases (hMem_X0_iff v₂).mp hv₂_X0 with ⟨j₂, rfl⟩
    have hj₁₂ : j₁ ≠ j₂ := fun h => hv₁₂ (congrArg _ h)
    let e_pair : Finset (Fin K₀.n) := {fc1tMidVert M₁_ext.n j₁, fc1tMidVert M₁_ext.n j₂}
    let A₁ := fc1tPairFinset (e_fn j₁)
    let A₂ := fc1tPairFinset (e_fn j₂)
    have hA₁_card : A₁.card = 2 := Finset.card_pair (he_valid j₁).1
    have hA₂_card : A₂.card = 2 := Finset.card_pair (he_valid j₂).1
    have hSupp_e : suppX e_pair = A₁ ∪ A₂ := hSuppX_pair j₁ j₂
    have hSupp_sub_t₀ : suppX e_pair ⊆ zhTetFinset t₀ := by
      rw [← hParent_eq t₀ ht₀ f₀ hNorm₀]
      exact hSuppX_mono he_f₀
    have hSt₀_card : (zhTetFinset t₀).card = 4 := hFC1_M1.2.2.1 t₀ ht₀
    have hSupp_le4 : (suppX e_pair).card ≤ 4 := hSt₀_card ▸ Finset.card_le_card hSupp_sub_t₀
    have hSupp_ge3 : 3 ≤ (suppX e_pair).card := by
      rw [hSupp_e]
      have hge2 : 2 ≤ (A₁ ∪ A₂).card := hA₁_card ▸ Finset.card_le_card Finset.subset_union_left
      by_contra hlt3
      have hc2 : (A₁ ∪ A₂).card = 2 := by omega
      have hA₁_eq_U : A₁ = A₁ ∪ A₂ :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have hA₂_eq_U : A₂ = A₁ ∪ A₂ :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      exact hj₁₂ (he_inj j₁ j₂ (hA₁_eq_U.trans hA₂_eq_U.symm))
    have hCard_34 : (suppX e_pair).card = 3 ∨ (suppX e_pair).card = 4 := by omega
    let F_inc := (trisX.filter (fun f => decide (e_pair ⊆ f))).toFinset
    have hFinc_card : F_inc.card = (trisX.filter (fun f => decide (e_pair ⊆ f))).length :=
      List.toFinset_card_of_nodup (hTris_nodup.filter _)
    rcases hCard_34 with hc3 | hc4
    · let E₂ := suppX e_pair
      have hE₂_def : E₂ = A₁ ∪ A₂ := hSupp_e
      have hTets_nodup : M₁_ext.tets.Nodup := List.Nodup.of_map zhTetFinset hFC1_M1.2.1
      let T_inc := (M₁_ext.tets.filter (fun t => decide (E₂ ⊆ zhTetFinset t))).toFinset
      have hTinc_card : T_inc.card =
          (M₁_ext.tets.filter (fun t => decide (E₂ ⊆ zhTetFinset t))).length :=
        List.toFinset_card_of_nodup (hTets_nodup.filter _)
      have hCard_eq : T_inc.card = F_inc.card := by
        refine Finset.card_bij
          (fun t ht_mem =>
            have ht_f := List.mem_filter.mp (List.mem_toFinset.mp ht_mem)
            Classical.choose (hUnique_E3 j₁ j₂ hj₁₂ (hE₂_def ▸ hc3) t ht_f.1
              (hE₂_def ▸ of_decide_eq_true ht_f.2)))
          ?_ ?_ ?_
        · intro t ht_mem
          have ht_f := List.mem_filter.mp (List.mem_toFinset.mp ht_mem)
          have hSpec := (Classical.choose_spec (hUnique_E3 j₁ j₂ hj₁₂ (hE₂_def ▸ hc3) t ht_f.1
            (hE₂_def ▸ of_decide_eq_true ht_f.2))).1
          exact List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨(hTris_iff _).mpr ⟨t, ht_f.1, hSpec.1⟩, decide_eq_true hSpec.2⟩)
        · intro t₁ ht₁_mem t₂ ht₂_mem hEq
          have ht₁_f := List.mem_filter.mp (List.mem_toFinset.mp ht₁_mem)
          have ht₂_f := List.mem_filter.mp (List.mem_toFinset.mp ht₂_mem)
          have hSpec₁ := (Classical.choose_spec (hUnique_E3 j₁ j₂ hj₁₂ (hE₂_def ▸ hc3) t₁ ht₁_f.1
            (hE₂_def ▸ of_decide_eq_true ht₁_f.2))).1
          have hSpec₂ := (Classical.choose_spec (hUnique_E3 j₁ j₂ hj₁₂ (hE₂_def ▸ hc3) t₂ ht₂_f.1
            (hE₂_def ▸ of_decide_eq_true ht₂_f.2))).1
          rw [hEq] at hSpec₁
          exact hParent_unique ht₁_f.1 ht₂_f.1 hSpec₁.1 hSpec₂.1
        · intro f hf_mem
          have hf_f := List.mem_filter.mp (List.mem_toFinset.mp hf_mem)
          have he_f : e_pair ⊆ f := of_decide_eq_true hf_f.2
          rcases (hTris_iff f).mp hf_f.1 with ⟨t, ht_M, hNorm_f⟩
          have hE₂_sub_t : E₂ ⊆ zhTetFinset t := by
            rw [← hParent_eq t ht_M f hNorm_f]
            exact hSuppX_mono he_f
          have ht_Tinc : t ∈ T_inc :=
            List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_M, decide_eq_true hE₂_sub_t⟩)
          refine ⟨t, ht_Tinc, ?_⟩
          have hUniq := (Classical.choose_spec (hUnique_E3 j₁ j₂ hj₁₂ (hE₂_def ▸ hc3) t ht_M
            (hE₂_def ▸ hE₂_sub_t))).2
          exact (hUniq f ⟨hNorm_f, he_f⟩).symm
      have hLen_eq :
          (trisX.filter (fun f => decide (e_pair ⊆ f))).length =
          (M₁_ext.tets.filter (fun t => decide (E₂ ⊆ zhTetFinset t))).length := by
        rw [← hFinc_card, ← hTinc_card, hCard_eq]
      have hMult_12 := hFC1_M1.2.2.2.2.1 E₂ hc3 ⟨t₀, ht₀, hSupp_sub_t₀⟩
      refine ⟨Or.inl hc3, ?_, ?_⟩
      · rwa [hLen_eq]
      · dsimp only [e_pair] at hLen_eq
        simp only [surf2BdryEdges, Finset.mem_filter, he_surf, true_and, ZHCombMan3.isBdryFace]
        rw [hLen_eq]
        exact ⟨fun h1 => ⟨hc3, h1⟩, fun h => h.2⟩
    · have hSupp_eq_t₀ : A₁ ∪ A₂ = zhTetFinset t₀ := by
        rw [← hSupp_e]
        exact Finset.eq_of_subset_of_card_le hSupp_sub_t₀ (by omega)
      have hDisj_A12 : Disjoint A₁ A₂ := by
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
        have h := Finset.card_union_add_card_inter A₁ A₂
        rw [hSupp_eq_t₀, hSt₀_card, hA₁_card, hA₂_card] at h
        omega
      have hA₂_sdiff : A₂ = zhTetFinset t₀ \ A₁ := by
        rw [← hSupp_eq_t₀, Finset.union_sdiff_cancel_left hDisj_A12]
      have hA₁_sdiff : A₁ = zhTetFinset t₀ \ A₂ := by
        rw [← hSupp_eq_t₀, Finset.union_sdiff_cancel_right hDisj_A12]
      have hA₁_sub : A₁ ⊆ zhTetFinset t₀ := by
        rw [← hSupp_eq_t₀]; exact Finset.subset_union_left
      rcases hActive_class t₀ ht₀ ⟨j₁, hA₁_sub⟩ with ⟨hJt3_raw, _⟩ |
        ⟨hJt4, _, j_min, j_opp, hj_min_mem, hj_opp_mem, hj_min_ne, hj_opp_eq, hNorm_iff⟩
      · exfalso
        let J_t₀ := Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₀)
        have hJt3 : J_t₀.card = 3 := hJt3_raw
        let u_n1 := (φ_or j₁).1; let v_p1 := (φ_or j₁).2
        let u_n2 := (φ_or j₂).1; let v_p2 := (φ_or j₂).2
        have hun1_A1 : u_n1 ∈ A₁ := by dsimp [A₁, u_n1]; rw [← hφ_pair j₁]; simp [fc1tPairFinset]
        have hvp1_A1 : v_p1 ∈ A₁ := by dsimp [A₁, v_p1]; rw [← hφ_pair j₁]; simp [fc1tPairFinset]
        have hun2_A2 : u_n2 ∈ A₂ := by dsimp [A₂, u_n2]; rw [← hφ_pair j₂]; simp [fc1tPairFinset]
        have hvp2_A2 : v_p2 ∈ A₂ := by dsimp [A₂, v_p2]; rw [← hφ_pair j₂]; simp [fc1tPairFinset]
        have hA₂_sub : A₂ ⊆ zhTetFinset t₀ := by
          rw [← hSupp_eq_t₀]; exact Finset.subset_union_right
        obtain ⟨j₃, hj₃_eq⟩ := (hAct_cons t₀ ht₀ ⟨j₁, hA₁_sub⟩ u_n1 (hA₁_sub hun1_A1)
          v_p2 (hA₂_sub hvp2_A2)).mpr (by rw [(hφ_signs j₁).1, (hφ_signs j₂).2]; decide)
        obtain ⟨j₄, hj₄_eq⟩ := (hAct_cons t₀ ht₀ ⟨j₁, hA₁_sub⟩ u_n2 (hA₂_sub hun2_A2)
          v_p1 (hA₁_sub hvp1_A1)).mpr (by rw [(hφ_signs j₂).1, (hφ_signs j₁).2]; decide)
        have hun_ne : u_n1 ≠ u_n2 := fun h =>
          Finset.disjoint_left.mp hDisj_A12 hun1_A1 (h ▸ hun2_A2)
        have hj₃_Jt : j₃ ∈ J_t₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ j₃, by
          rw [hj₃_eq]; intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxp
          · exact hA₁_sub hun1_A1
          · rw [Finset.mem_singleton.mp hxp]; exact hA₂_sub hvp2_A2⟩
        have hj₄_Jt : j₄ ∈ J_t₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ j₄, by
          rw [hj₄_eq]; intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxp
          · exact hA₂_sub hun2_A2
          · rw [Finset.mem_singleton.mp hxp]; exact hA₁_sub hvp1_A1⟩
        have hj₁_Jt : j₁ ∈ J_t₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hA₁_sub⟩
        have hj₂_Jt : j₂ ∈ J_t₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hA₂_sub⟩
        have h13 : j₁ ≠ j₃ := by
          intro h; subst h
          have hv_in : v_p2 ∈ A₁ := by dsimp [A₁]; rw [hj₃_eq]; simp
          exact Finset.disjoint_left.mp hDisj_A12 hv_in hvp2_A2
        have h14 : j₁ ≠ j₄ := by
          intro h; subst h
          have hu_in : u_n2 ∈ A₁ := by dsimp [A₁]; rw [hj₄_eq]; simp
          exact Finset.disjoint_left.mp hDisj_A12 hu_in hun2_A2
        have h23 : j₂ ≠ j₃ := by
          intro h; subst h
          have hu_in : u_n1 ∈ A₂ := by dsimp [A₂]; rw [hj₃_eq]; simp
          exact Finset.disjoint_left.mp hDisj_A12 hun1_A1 hu_in
        have h24 : j₂ ≠ j₄ := by
          intro h; subst h
          have hv_in : v_p1 ∈ A₂ := by dsimp [A₂]; rw [hj₄_eq]; simp
          exact Finset.disjoint_left.mp hDisj_A12 hvp1_A1 hv_in
        have h34 : j₃ ≠ j₄ := by
          intro h; subst h
          have hu_in : u_n1 ∈ ({u_n2, v_p1} : Finset (Fin M₁_ext.n)) := by
            rw [← hj₄_eq, hj₃_eq]; simp
          rcases Finset.mem_insert.mp hu_in with h_eq | h_eq
          · exact hun_ne h_eq
          · have h_eq' : (φ_or j₁).1 = (φ_or j₁).2 := Finset.mem_singleton.mp h_eq
            have hs1 := (hφ_signs j₁).1
            have hs2 := (hφ_signs j₁).2
            rw [h_eq'] at hs1; omega
        let F₄ : Finset (Fin m) := {j₁, j₂, j₃, j₄}
        have hF₄_sub : F₄ ⊆ J_t₀ := by
          intro x hx; simp [F₄] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hF₄_card : F₄.card = 4 := by
          dsimp [F₄]
          rw [Finset.card_insert_of_notMem (by simp [hj₁₂, h13, h14]),
              Finset.card_insert_of_notMem (by simp [h23, h24]),
              Finset.card_pair h34]
        have hle : F₄.card ≤ J_t₀.card := Finset.card_le_card hF₄_sub
        omega
      · let J_t₀ := Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₀)
        let M_t₀ := J_t₀.image (fc1tMidVert M₁_ext.n)
        let D_t₀ : Finset (Fin K₀.n) := {fc1tMidVert M₁_ext.n j_min, fc1tMidVert M₁_ext.n j_opp}
        rcases (hNorm_iff f₀).mp hNorm₀ with ⟨hf₀_3, _, hDt₀_f₀⟩
        have hDt₀_card : D_t₀.card = 2 := Finset.card_pair (hMid_inj.ne hj_min_ne)
        have hInter_pos : 1 ≤ (e_pair ∩ D_t₀).card := by
          have hU_le : (e_pair ∪ D_t₀).card ≤ 3 :=
            hf₀_3 ▸ Finset.card_le_card (Finset.union_subset he_f₀ hDt₀_f₀)
          have h := Finset.card_union_add_card_inter e_pair D_t₀
          rw [he_card2, hDt₀_card] at h
          omega
        rcases Finset.card_pos.mp hInter_pos with ⟨x, hx_inter⟩
        have hx_e : x ∈ e_pair := (Finset.mem_inter.mp hx_inter).1
        have hx_D : x ∈ D_t₀ := (Finset.mem_inter.mp hx_inter).2
        have hmin_sub : fc1tPairFinset (e_fn j_min) ⊆ zhTetFinset t₀ :=
          (Finset.mem_filter.mp hj_min_mem).2
        have he_eq_Dt₀ : e_pair = D_t₀ := by
          simp only [e_pair, D_t₀, Finset.mem_insert, Finset.mem_singleton] at hx_e hx_D
          rcases hx_e with rfl | rfl <;> rcases hx_D with hEq | hEq
          · have hj := hMid_inj hEq; subst hj
            have hj2 : j₂ = j_opp := he_inj j₂ j_opp (hA₂_sdiff.trans hj_opp_eq.symm)
            subst hj2; rfl
          · have hj := hMid_inj hEq; subst hj
            have hA2_eq : A₂ = fc1tPairFinset (e_fn j_min) := by
              rw [hA₂_sdiff]; dsimp only [A₁]
              rw [hj_opp_eq, Finset.sdiff_sdiff_eq_self hmin_sub]
            have hj2 : j₂ = j_min := he_inj j₂ j_min hA2_eq
            subst hj2; exact Finset.pair_comm _ _
          · have hj := hMid_inj hEq; subst hj
            have hj1 : j₁ = j_opp := he_inj j₁ j_opp (hA₁_sdiff.trans hj_opp_eq.symm)
            subst hj1; exact Finset.pair_comm _ _
          · have hj := hMid_inj hEq; subst hj
            have hA1_eq : A₁ = fc1tPairFinset (e_fn j_min) := by
              rw [hA₁_sdiff]; dsimp only [A₂]
              rw [hj_opp_eq, Finset.sdiff_sdiff_eq_self hmin_sub]
            have hj1 : j₁ = j_min := he_inj j₁ j_min hA1_eq
            subst hj1; rfl
        have hDt₀_sub_Mt₀ : D_t₀ ⊆ M_t₀ := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy_opp
          · exact Finset.mem_image_of_mem _ hj_min_mem
          · rw [Finset.mem_singleton.mp hy_opp]; exact Finset.mem_image_of_mem _ hj_opp_mem
        have hMt₀_card : M_t₀.card = 4 := by
          rw [Finset.card_image_of_injective J_t₀ hMid_inj, hJt4]
        have hRem_card2 : (M_t₀ \ D_t₀).card = 2 := by
          rw [Finset.card_sdiff_of_subset hDt₀_sub_Mt₀, hMt₀_card, hDt₀_card]
        rcases Finset.card_eq_two.mp hRem_card2 with ⟨m_a, m_b, hmab, hRem_eq⟩
        have hma_sdiff : m_a ∈ M_t₀ \ D_t₀ := by rw [hRem_eq]; simp
        have hmb_sdiff : m_b ∈ M_t₀ \ D_t₀ := by rw [hRem_eq]; simp
        have hma_Mt₀ : m_a ∈ M_t₀ := (Finset.mem_sdiff.mp hma_sdiff).1
        have hma_not : m_a ∉ D_t₀ := (Finset.mem_sdiff.mp hma_sdiff).2
        have hmb_Mt₀ : m_b ∈ M_t₀ := (Finset.mem_sdiff.mp hmb_sdiff).1
        have hmb_not : m_b ∉ D_t₀ := (Finset.mem_sdiff.mp hmb_sdiff).2
        let f₁ := insert m_a D_t₀
        let f₂ := insert m_b D_t₀
        have hf₁_Norm : IsFC1tTetNormalTri e_fn t₀ f₁ := (hNorm_iff f₁).mpr
          ⟨by rw [Finset.card_insert_of_notMem hma_not, hDt₀_card],
           Finset.insert_subset_iff.mpr ⟨hma_Mt₀, hDt₀_sub_Mt₀⟩,
           Finset.subset_insert m_a D_t₀⟩
        have hf₂_Norm : IsFC1tTetNormalTri e_fn t₀ f₂ := (hNorm_iff f₂).mpr
          ⟨by rw [Finset.card_insert_of_notMem hmb_not, hDt₀_card],
           Finset.insert_subset_iff.mpr ⟨hmb_Mt₀, hDt₀_sub_Mt₀⟩,
           Finset.subset_insert m_b D_t₀⟩
        have hf₁_ne_f₂ : f₁ ≠ f₂ := by
          intro hEq
          change insert m_a D_t₀ = insert m_b D_t₀ at hEq
          have hmem : m_a ∈ insert m_b D_t₀ := by rw [← hEq]; exact Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp hmem with h | h
          · exact hmab h
          · exact hma_not h
        have hFinc_eq : F_inc = {f₁, f₂} := by
          ext f
          simp only [F_inc, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hf_tris, he_f⟩
            rcases (hTris_iff f).mp hf_tris with ⟨t, ht_M, hNorm_f⟩
            have hSub_t : zhTetFinset t₀ ⊆ zhTetFinset t := by
              rw [← hSupp_eq_t₀, ← hSupp_e, ← hParent_eq t ht_M f hNorm_f]
              exact hSuppX_mono he_f
            have ht_eq : t = t₀ := by
              have hSetEq := Finset.eq_of_subset_of_card_le hSub_t
                (by rw [hSt₀_card, hFC1_M1.2.2.1 t ht_M])
              exact (List.inj_on_of_nodup_map hFC1_M1.2.1 ht₀ ht_M hSetEq).symm
            subst ht_eq
            rcases (hNorm_iff f).mp hNorm_f with ⟨hf3, hf_sub, hDt₀_f⟩
            have hf_sdiff_card1 : (f \ D_t₀).card = 1 := by
              rw [Finset.card_sdiff_of_subset hDt₀_f, hf3, hDt₀_card]
            rcases Finset.card_eq_one.mp hf_sdiff_card1 with ⟨z, hz_eq⟩
            have hz_f_sdiff : z ∈ f \ D_t₀ := by rw [hz_eq]; simp
            have hz_rem : z ∈ M_t₀ \ D_t₀ :=
              Finset.mem_sdiff.mpr ⟨hf_sub (Finset.mem_sdiff.mp hz_f_sdiff).1,
                (Finset.mem_sdiff.mp hz_f_sdiff).2⟩
            have hf_ins : f = insert z D_t₀ := by
              rw [← Finset.sdiff_union_of_subset hDt₀_f, hz_eq, Finset.singleton_union]
            rw [hRem_eq] at hz_rem
            rcases Finset.mem_insert.mp hz_rem with rfl | hz_mb
            · exact Or.inl hf_ins
            · rw [Finset.mem_singleton.mp hz_mb] at hf_ins
              exact Or.inr hf_ins
          · rintro (rfl | rfl)
            · exact ⟨(hTris_iff f₁).mpr ⟨t₀, ht₀, hf₁_Norm⟩,
                he_eq_Dt₀ ▸ Finset.subset_insert m_a D_t₀⟩
            · exact ⟨(hTris_iff f₂).mpr ⟨t₀, ht₀, hf₂_Norm⟩,
                he_eq_Dt₀ ▸ Finset.subset_insert m_b D_t₀⟩
        have hLen2 : (trisX.filter (fun f => decide (e_pair ⊆ f))).length = 2 := by
          rw [← hFinc_card, hFinc_eq, Finset.card_pair hf₁_ne_f₂]
        refine ⟨Or.inr hc4, Or.inr hLen2, ?_⟩
        dsimp only [e_pair] at hLen2 hc4
        simp only [surf2BdryEdges, Finset.mem_filter, he_surf, true_and, ZHCombMan3.isBdryFace,
          hLen2, hc4]
        omega

  
  have hSurfTri_notBdry : ∀ f ∈ trisX, ¬ K₀.isBdryFace f := by
    intro f hf hf_bdry
    have hf_raw : f ∈ fc1SurfTris K₀ X₀ := hf
    unfold fc1SurfTris at hf_raw
    rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq] at hf_raw
    rcases hf_raw with ⟨⟨hf_X0, hf_card3⟩, hτ_ex⟩
    have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨f₀, hf₀_bdry, hsupp_sub⟩ :=
      (hPiBdry_iff f hf_ne hf_X0 hτ_ex).mp ⟨f, hf_bdry, Finset.Subset.rfl⟩
    have hle : (suppX f).card ≤ f₀.card := Finset.card_le_card hsupp_sub
    have hc4 : (suppX f).card = 4 := hTriSupp4 f hf
    have hc3 : f₀.card = 3 := hf₀_bdry.1
    omega

  have hBdryEdge_iff : ∀ e : Finset (Fin K₀.n), e.card = 2 → e ⊆ X₀ →
      ((∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b) ↔
        e ∈ surf2BdryEdges K₀.n trisX) := by
    intro e he_card2 he_X0
    have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
    constructor
    · rintro ⟨f_b, hf_b, he_fb⟩
      have hpos : 0 < (K₀.tets.filter (fun τ => decide (f_b ⊆ zhTetFinset τ))).length := by
        rw [hf_b.2]; omega
      rcases List.length_pos_iff_exists_mem.mp hpos with ⟨τ, hτ_filt⟩
      have hτ_mem : τ ∈ K₀.tets := (List.mem_filter.mp hτ_filt).1
      have hfb_τ : f_b ⊆ zhTetFinset τ := of_decide_eq_true (List.mem_filter.mp hτ_filt).2
      have he_τ : e ⊆ zhTetFinset τ := he_fb.trans hfb_τ
      have he_surf : e ∈ surf2Edges K₀.n trisX :=
        hChord_X0 e he_card2 he_X0 ⟨τ, hτ_mem, he_τ⟩
      obtain ⟨f₀, hf₀_bdry, hsupp_sub⟩ :=
        (hPiBdry_iff e he_ne he_X0 ⟨τ, hτ_mem, he_τ⟩).mp ⟨f_b, hf_b, he_fb⟩
      have hle : (suppX e).card ≤ f₀.card := Finset.card_le_card hsupp_sub
      have hc3_f₀ : f₀.card = 3 := hf₀_bdry.1
      have hCard34 := (hEdgeSpec e he_surf).1
      have hsupp_eq : suppX e = f₀ :=
        Finset.eq_of_subset_of_card_le hsupp_sub (by omega)
      exact ((hEdgeSpec e he_surf).2.2).mpr (hsupp_eq ▸ hf₀_bdry)
    · intro he_sb
      have he_surf : e ∈ surf2Edges K₀.n trisX := (Finset.mem_filter.mp he_sb).1
      rcases (Finset.mem_filter.mp he_surf).2.2 with ⟨f, hf_tris, he_f⟩
      have hf_raw : f ∈ fc1SurfTris K₀ X₀ := hf_tris
      unfold fc1SurfTris at hf_raw
      rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq] at hf_raw
      rcases hf_raw.2 with ⟨τ, hτ_mem, hf_τ⟩
      have hM_bdry : M₁_ext.isBdryFace (suppX e) := ((hEdgeSpec e he_surf).2.2).mp he_sb
      exact (hPiBdry_iff e he_ne he_X0 ⟨τ, hτ_mem, he_f.trans hf_τ⟩).mpr
        ⟨suppX e, hM_bdry, Finset.Subset.rfl⟩

  have hMidBdry_bridge : ∀ j : Fin m,
      let v := fc1tMidVert M₁_ext.n j
      let a := (e_fn j).1
      let b := (e_fn j).2
      ((∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ v ∈ f_b) ↔
        ∃ e ∈ surf2BdryEdges K₀.n trisX, v ∈ e) ∧
      ((∃ e ∈ surf2BdryEdges K₀.n trisX, v ∈ e) ↔
        ∃ f₀ : Finset (Fin M₁_ext.n), M₁_ext.isBdryFace f₀ ∧ {a, b} ⊆ f₀) := by
    intro j v a b
    have hv_X0 : v ∈ X₀ := (hMem_X0_iff v).mpr ⟨j, rfl⟩
    rcases hFC1_K0.2.2.2.1 v with ⟨τ, hτ_mem, hv_τ⟩
    have hSupp_v : suppX {v} = {a, b} := by
      have hfilt : Finset.univ.filter (fun k : Fin m =>
          fc1tMidVert M₁_ext.n k ∈ ({v} : Finset (Fin K₀.n))) = {j} := by
        ext k; simp [v, hMid_inj.eq_iff]
      dsimp only [suppX]
      rw [hfilt, Finset.singleton_biUnion]
      rfl
    have h1 : (∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ v ∈ f_b) ↔
        (∃ f₀ : Finset (Fin M₁_ext.n), M₁_ext.isBdryFace f₀ ∧ {a, b} ⊆ f₀) := by
      have hPi := hPiBdry_iff {v} (Finset.singleton_nonempty v)
        (Finset.singleton_subset_iff.mpr hv_X0)
        ⟨τ, hτ_mem, Finset.singleton_subset_iff.mpr hv_τ⟩
      rw [hSupp_v] at hPi
      simpa only [Finset.singleton_subset_iff] using hPi
    have h2 : (∃ f₀ : Finset (Fin M₁_ext.n), M₁_ext.isBdryFace f₀ ∧ {a, b} ⊆ f₀) →
        (∃ e ∈ surf2BdryEdges K₀.n trisX, v ∈ e) := by
      rintro ⟨f₀, hf₀, hab_f₀⟩
      have hab : a ≠ b := (he_valid j).1
      have hσ_ab : σ₀ a ≠ σ₀ b := (he_valid j).2.1
      have hpos : 0 < (M₁_ext.tets.filter (fun t => decide (f₀ ⊆ zhTetFinset t))).length := by
        rw [hf₀.2]; omega
      rcases List.length_pos_iff_exists_mem.mp hpos with ⟨t₀, ht₀_filt⟩
      have ht₀_mem : t₀ ∈ M₁_ext.tets := (List.mem_filter.mp ht₀_filt).1
      have hf₀_t₀ : f₀ ⊆ zhTetFinset t₀ := of_decide_eq_true (List.mem_filter.mp ht₀_filt).2
      have hRem_card1 : (f₀ \ {a, b}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hab_f₀, hf₀.1, Finset.card_pair hab]
      rcases Finset.card_eq_one.mp hRem_card1 with ⟨c, hc_eq⟩
      have hc_sdiff : c ∈ f₀ \ {a, b} := by rw [hc_eq]; simp
      have hc_f₀ : c ∈ f₀ := (Finset.mem_sdiff.mp hc_sdiff).1
      have hc_not_ab : c ∉ ({a, b} : Finset (Fin M₁_ext.n)) := (Finset.mem_sdiff.mp hc_sdiff).2
      have hf₀_union : {a, b} ∪ {c} = f₀ := by
        rw [← hc_eq, Finset.union_sdiff_of_subset hab_f₀]
      let u₀ : Fin M₁_ext.n := if σ₀ c = σ₀ a then b else a
      have hu₀_ab : u₀ ∈ ({a, b} : Finset (Fin M₁_ext.n)) := by
        dsimp only [u₀]; split_ifs <;> simp
      have hσ_u₀_c : σ₀ u₀ ≠ σ₀ c := by
        dsimp only [u₀]; split_ifs with hca
        · rw [hca]; exact hσ_ab.symm
        · exact Ne.symm hca
      have hAct_t₀ : ∃ k : Fin m, fc1tPairFinset (e_fn k) ⊆ zhTetFinset t₀ :=
        ⟨j, hab_f₀.trans hf₀_t₀⟩
      obtain ⟨j₁, hj₁_eq⟩ :=
        (hAct_cons t₀ ht₀_mem hAct_t₀ u₀ (hf₀_t₀ (hab_f₀ hu₀_ab)) c (hf₀_t₀ hc_f₀)).mpr hσ_u₀_c
      have hj_ne_j₁ : j ≠ j₁ := by
        intro hEq; subst hEq
        have hc_in : c ∈ ({a, b} : Finset (Fin M₁_ext.n)) := by
          change c ∈ fc1tPairFinset (e_fn j)
          rw [hj₁_eq]; simp
        exact hc_not_ab hc_in
      have hE₂_eq_f₀ : fc1tPairFinset (e_fn j) ∪ fc1tPairFinset (e_fn j₁) = f₀ := by
        change {a, b} ∪ fc1tPairFinset (e_fn j₁) = f₀
        rw [hj₁_eq, ← hf₀_union]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl) | (rfl | rfl))
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · rcases Finset.mem_insert.mp hu₀_ab with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr (Finset.mem_singleton.mp h))
          · exact Or.inr rfl
        · rintro ((rfl | rfl) | rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (Or.inr rfl)
      have hE₂_card3 : (fc1tPairFinset (e_fn j) ∪ fc1tPairFinset (e_fn j₁)).card = 3 := by
        rw [hE₂_eq_f₀, hf₀.1]
      have he_surf : ({v, fc1tMidVert M₁_ext.n j₁} : Finset (Fin K₀.n)) ∈ surf2Edges K₀.n trisX :=
        hPairEdge_E3 j j₁ hj_ne_j₁ hE₂_card3 ⟨t₀, ht₀_mem, hE₂_eq_f₀ ▸ hf₀_t₀⟩
      have hSupp_e : suppX {v, fc1tMidVert M₁_ext.n j₁} = f₀ := by
        rw [hSuppX_pair j j₁, hE₂_eq_f₀]
      have he_sb : ({v, fc1tMidVert M₁_ext.n j₁} : Finset (Fin K₀.n)) ∈ surf2BdryEdges K₀.n trisX :=
        ((hEdgeSpec _ he_surf).2.2).mpr (hSupp_e ▸ hf₀)
      exact ⟨{v, fc1tMidVert M₁_ext.n j₁}, he_sb, by simp⟩
    have h3 : (∃ e ∈ surf2BdryEdges K₀.n trisX, v ∈ e) →
        (∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ v ∈ f_b) := by
      rintro ⟨e, he_sb, hv_e⟩
      have he_surf : e ∈ surf2Edges K₀.n trisX := (Finset.mem_filter.mp he_sb).1
      have he_card2 : e.card = 2 := (Finset.mem_filter.mp he_surf).2.1
      have he_X0 : e ⊆ X₀ := by
        rcases (Finset.mem_filter.mp he_surf).2.2 with ⟨f, hf_tris, he_f⟩
        intro x hxe
        rw [← hSurfVerts]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, f, hf_tris, he_f hxe⟩
      obtain ⟨f_b, hf_b, he_fb⟩ := (hBdryEdge_iff e he_card2 he_X0).mpr he_sb
      exact ⟨f_b, hf_b, he_fb hv_e⟩
    exact ⟨⟨fun h => h2 (h1.mp h), h3⟩, ⟨fun h => h1.mp (h3 h), h2⟩⟩

  refine ⟨hSurfVerts, ?_, hBdryEdge_iff, hSurfTri_notBdry,
    fun e he => (hEdgeSpec e he).2.1, ?_⟩
  · intro v hv_X0
    rcases (hMem_X0_iff v).mp hv_X0 with ⟨j, rfl⟩
    exact (hMidBdry_bridge j).1
  · intro v hv_X0 lkEdges lkVerts
    rcases (hMem_X0_iff v).mp hv_X0 with ⟨j, rfl⟩
    let a := (e_fn j).1
    let b := (e_fn j).2
    obtain ⟨hCab_nodup, hCab_card2, hCab_conn, hCab_bdry, hCab_int⟩ :=
      hEdgeLink M₁_ext a b hFC1_M1 (he_valid j).1 (he_valid j).2.2.2
    obtain ⟨hlk_nodup, μ, sub, hμ_inj, hsub_disj, hsub_inj, hlk_iff⟩ := hLkSubdiv j
    have hBridge_j := (hMidBdry_bridge j).2
    by_cases hSb : ∃ e ∈ surf2BdryEdges K₀.n trisX, fc1tMidVert M₁_ext.n j ∈ e
    · obtain ⟨hCab_deg1_card, hCab_deg12⟩ := hCab_bdry (hBridge_j.mp hSb)
      obtain ⟨hLk_conn, hLk_deg1_card, hLk_deg12⟩ :=
        hPathSubdiv M₁_ext.n K₀.n _ lkEdges μ sub
          hCab_nodup hCab_card2 hCab_conn hCab_deg1_card hCab_deg12
          hlk_nodup hμ_inj hsub_disj hsub_inj hlk_iff
      exact ⟨hLk_conn, fun _ => ⟨hLk_deg1_card, hLk_deg12⟩, fun h => absurd hSb h⟩
    · have hCab_deg2 := hCab_int (fun hf₀ => hSb (hBridge_j.mpr hf₀))
      obtain ⟨hLk_conn, hLk_deg2⟩ :=
        hTwoRegSubdiv M₁_ext.n K₀.n _ lkEdges μ sub
          hCab_nodup hCab_card2 hCab_conn hCab_deg2
          hlk_nodup hμ_inj hsub_disj hsub_inj hlk_iff
      exact ⟨hLk_conn, fun h => absurd h hSb, fun _ => hLk_deg2⟩


theorem cut2_pa_ray_clopen_and_initial_proper_slice : (∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K) →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus S_mid₁ : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g'₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ : ℝ)
      (v_r2₁ v_r3₁ : Fin 4 → Fin M₁_ext.n),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      let B_slab_neg := closedBox3 (BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2))
      let B_slab_pos := closedBox3 (BraidClosure.mkR3 (1 / 8) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2))
      3 / 8 < r₂ →
      r₂ < r₃ →
      r₃ < 1 / 2 →
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      IsPreconnected W₁₁.carrier →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₁_ext →
      IsPreconnected M₁_ext.carrier →
      Set.InjOn ι₁_ext M₁_ext.carrier →
      IsCompact X₁ →
      Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) →
      ι₁_ext '' M₁_ext.carrier =
        W₁₁.carrier \ (X₁ \ (ι₁_ext '' (T'_minus ∪ T'_plus)) ∪
          zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      Disjoint (ι₁_ext '' M₁_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      IsClosed T'_minus →
      IsClosed T'_plus →
      IsClosed S_mid₁ →
      Disjoint T'_minus T'_plus →
      Disjoint T'_minus S_mid₁ →
      Disjoint T'_plus S_mid₁ →
      M₁_ext.bdryCarrier = T'_minus ∪ T'_plus ∪ S_mid₁ →
      wtHasOuterShell12 W₁₁ M₁_ext t₀ ι₁_ext S_mid₁ r₂ r₃ v_r2₁ v_r3₁ →
      ContinuousOn g'₁_slab X₁ →
      ContinuousOn g'₁_slab_inv P₁ →
      Set.MapsTo g'₁_slab X₁ P₁ →
      Set.MapsTo g'₁_slab_inv P₁ X₁ →
      (∀ w ∈ X₁, g'₁_slab_inv (g'₁_slab w) = w) →
      (∀ q ∈ P₁, g'₁_slab (g'₁_slab_inv q) = q) →
      g'₁_slab '' (ι₁_ext '' T'_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      g'₁_slab '' (ι₁_ext '' T'_plus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} →
      IsZHChartPAOn B_slab_neg (g'₁_slab_inv ∘ torus3Proj) →
      IsZHChartPAOn B_slab_pos (g'₁_slab_inv ∘ torus3Proj) →
      ContinuousOn φ₁ M₁_ext.carrier →
      (∀ w ∈ T'_minus,
        (φ₁ w).1 = -(1 / 8 : ℝ) ∧
        (QuotientAddGroup.mk (φ₁ w).1, (φ₁ w).2) = g'₁_slab (ι₁_ext w)) →
      (∀ w ∈ T'_plus,
        (φ₁ w).1 = (1 / 8 : ℝ) ∧
        (QuotientAddGroup.mk (φ₁ w).1, (φ₁ w).2) = g'₁_slab (ι₁_ext w)) →
      (∀ w ∈ M₁_ext.carrier,
        ι₁_ext w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ → φ₁ w = (0, 0)) →
      (∀ t ∈ M₁_ext.tets,
        ∃ A_t : R3 →ᵃ[ℝ] R3,
          (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, ‖A_t u - A_t v‖ < 1 / 16) ∧
          ∀ u ∈ stdTetSet3,
            let y := A_t u
            φ₁ (zhStdTetEmbed M₁_ext.n t u) =
              (y 0, (QuotientAddGroup.mk (y 1), QuotientAddGroup.mk (y 2)))) →
      (∀ γ : ℝ → (Fin M₁_ext.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₁_ext.carrier →
        IsZHNullhomotopicLoopIn Set.univ (fun t => (φ₁ (γ t)).2) →
        IsZHNullhomotopicLoopIn M₁_ext.carrier γ) →
      ∃ (K₀ : ZHCombMan3)
        (ι_K₀ : (Fin K₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_K0_m T_K0_p S_mid_0 : Set (Fin K₀.n → ℝ))
        (v_r2_0 v_r3_0 : Fin 4 → Fin K₀.n)
        (c₁ : ℝ)
        (X₀_init : Finset (Fin K₀.n))
        (ψ_init y₂_init : (Fin K₀.n → ℝ) → AddCircle (1 : ℝ)),
        X₁ ⊆ W₁₁.carrier ∧
        IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          K₀ ι_K₀ T_K0_m T_K0_p S_mid_0 v_r2_0 v_r3_0 X₀_init ψ_init y₂_init :=
by
  intro hBridge hArr W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus S_mid₁
    g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ v_r2₁ v_r3₁ P₁ B_slab_neg B_slab_pos
    hr2_lo hr23 hr3_hi hPL_W11 hBdry_W11 _hConn_W11 ht0_mem
    hPL_M1 hConn_M1 hInj_ι1 hComp_X1 hDisj_X1_r3 hImg_M1 _hDisj_M1_r2 hInter_X1_M1
    hClosed_Tm hClosed_Tp hClosed_Smid hDisj_Tm_Tp hDisj_Tm_Smid hDisj_Tp_Smid
    hBdry_M1 hShell_M1 hCont_g hCont_ginv hMaps_g hMaps_ginv hLeft_g hRight_g
    hImg_Tm hImg_Tp hPA_neg hPA_pos hCont_φ1 hφ1_Tm hφ1_Tp hφ1_r3 hAff_M1 hLoop_M1

  
  have hFC1_W11 : IsFC1CombMan3 W₁₁ := (hBridge W₁₁).mp hPL_W11
  have hFC1_M1 : IsFC1CombMan3 M₁_ext := (hBridge M₁_ext).mp hPL_M1

  have hX1_sub : X₁ ⊆ W₁₁.carrier :=
    c2is_pa_cube_inj_open_nhds_and_slab_inclusion hArr W₁₁ M₁_ext t₀ ι₁_ext X₁
      T'_minus T'_plus S_mid₁ g'₁_slab g'₁_slab_inv r₂ r₃
      hr2_lo hr23 hPL_W11 hFC1_W11 hBdry_W11 hFC1_M1 hInj_ι1 hComp_X1 hDisj_X1_r3
      hImg_M1 hInter_X1_M1 hClosed_Tm hClosed_Tp hClosed_Smid
      hDisj_Tm_Tp hDisj_Tm_Smid hDisj_Tp_Smid hBdry_M1
      hCont_g hCont_ginv hMaps_g hMaps_ginv hLeft_g hRight_g
      hImg_Tm hImg_Tp hPA_neg hPA_pos

  have hBdry_sub_M1 : M₁_ext.bdryCarrier ⊆ M₁_ext.carrier := by
    intro z hz
    rcases hz with ⟨f, hf_bdry, hz_f⟩
    have hpos : 0 < (M₁_ext.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hf_bdry.2]; omega
    rcases List.length_pos_iff_exists_mem.mp hpos with ⟨t, ht_filt⟩
    have ht_mem : t ∈ M₁_ext.tets := (List.mem_filter.mp ht_filt).1
    have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_filt).2
    exact ⟨t, ht_mem, hz_f.1, hz_f.2.1, fun i hi => hz_f.2.2 i (fun hif => hi (hf_sub hif))⟩

  have hTm_sub : T'_minus ⊆ M₁_ext.carrier := by
    intro z hz; apply hBdry_sub_M1; rw [hBdry_M1]; exact Or.inl (Or.inl hz)
  have hTp_sub : T'_plus ⊆ M₁_ext.carrier := by
    intro z hz; apply hBdry_sub_M1; rw [hBdry_M1]; exact Or.inl (Or.inr hz)
  have hImg_M1_sub : ι₁_ext '' M₁_ext.carrier ⊆ W₁₁.carrier := by
    rw [hImg_M1]; exact Set.diff_subset

  
  obtain ⟨α_safe, c₁, u_til, σ₀, m, e_fn, lam_fn,
    hr3_α, hα_hi, hDisj_X1_α, hc1_lo, hc1_hi, _hm_pos,
    hσ0_pm, hu_til, he_inj, he_cross, hAct_M1, hInact_M1⟩ :=
    c2is_safety_clearance_and_regular_crossing_data W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus
      g'₁_slab φ₁ r₂ r₃ hr2_lo hr23 hr3_hi hFC1_W11 ht0_mem hFC1_M1
      hX1_sub hImg_M1_sub hComp_X1 hDisj_X1_r3 hTm_sub hImg_Tm hφ1_Tm hφ1_r3 hAff_M1

  have he_valid_s2 : ∀ j : Fin m, (e_fn j).1 ≠ (e_fn j).2 ∧ σ₀ (e_fn j).1 ≠ σ₀ (e_fn j).2 := by
    intro j
    have hc := he_cross j
    have h1 : σ₀ (e_fn j).1 = -1 := (hu_til (e_fn j).1).2.2.1.mpr hc.2.1
    have h2 : σ₀ (e_fn j).2 = 1 := (hu_til (e_fn j).2).2.2.2.1.mpr hc.2.2.1
    exact ⟨hc.1, by omega⟩

  have he_valid_s3 : ∀ j : Fin m,
      (e_fn j).1 ≠ (e_fn j).2 ∧ σ₀ (e_fn j).1 ≠ σ₀ (e_fn j).2 ∧
      ∃ t ∈ M₁_ext.tets, (e_fn j).1 ∈ zhTetFinset t ∧ (e_fn j).2 ∈ zhTetFinset t := by
    intro j
    exact ⟨(he_valid_s2 j).1, (he_valid_s2 j).2, (he_cross j).2.2.2.2.2.2⟩

  have hCast0_inj : ∀ {r : ℕ}, Function.Injective (@fc1tCast0 M₁_ext.n r) := by
    intro r u v h
    have hv : (@fc1tCast0 M₁_ext.n r u).val = (@fc1tCast0 M₁_ext.n r v).val :=
      congrArg Fin.val h
    exact Fin.ext hv

  have hMapTet4_finset : ∀ {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 f t) = (zhTetFinset t).image f := by
    intro m₁ m₂ f t
    ext x
    simp [zhTetFinset, fc1iMapTet4]

  
  have hBisect_flatMap : ∀ {n : ℕ} {α : Type} (L : List α)
      (f : α → List (Fin n × Fin n × Fin n × Fin n)) (a b : Fin n),
      fc1tBisectTets (L.flatMap f) a b = L.flatMap (fun x => fc1tBisectTets (f x) a b) := by
    intro n α L f a b
    unfold fc1tBisectTets
    exact List.flatMap_assoc

  have hIter_flatMap : ∀ (r : ℕ) (e_r : Fin r → Fin M₁_ext.n × Fin M₁_ext.n)
      (L : List (Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n)),
      fc1tIterTets r L e_r = L.flatMap (fun t₁ => fc1tIterTets r [t₁] e_r) := by
    intro r
    induction r with
    | zero =>
        intro e_r L
        simp [fc1tIterTets]
    | succ r ih =>
        intro e_r L
        simp only [fc1tIterTets]
        rw [ih (fun j => e_r j.castSucc) L]
        exact hBisect_flatMap L _ _ _

  have hIter_cast0_mem : ∀ (r : ℕ) (e_r : Fin r → Fin M₁_ext.n × Fin M₁_ext.n)
      (t₁ : Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n)
      (τ : Fin (M₁_ext.n + r) × Fin (M₁_ext.n + r) × Fin (M₁_ext.n + r) × Fin (M₁_ext.n + r))
      (u : Fin M₁_ext.n),
      τ ∈ fc1tIterTets r [t₁] e_r →
      fc1tCast0 u ∈ zhTetFinset τ →
      u ∈ zhTetFinset t₁ := by
    intro r
    induction r with
    | zero =>
        intro e_r t₁ τ u hτ hu
        simp only [fc1tIterTets, List.mem_singleton] at hτ
        subst hτ
        exact hu
    | succ r ih =>
        intro e_r t₁ τ u hτ hu
        simp only [fc1tIterTets, fc1tBisectTets, List.mem_flatMap] at hτ
        rcases hτ with ⟨τ₀, hτ₀, hτ_in⟩
        have hu_τ₀ : (@fc1tCast0 M₁_ext.n r u) ∈ zhTetFinset τ₀ := by
          split_ifs at hτ_in with h_ab
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
            rcases hτ_in with rfl | rfl <;>
            · rw [hMapTet4_finset, Finset.mem_image] at hu
              rcases hu with ⟨x, hx_mem, hx_eq⟩
              unfold fc1iRepVert at hx_eq
              split_ifs at hx_eq with hx_t
              · exfalso
                have hval := congrArg Fin.val hx_eq
                simp [fc1tCast0] at hval
                have hu_lt := u.isLt
                omega
              · have hx_u : x = fc1tCast0 u := by
                  apply Fin.ext
                  have hval := congrArg Fin.val hx_eq
                  simpa [fc1tCast0] using hval
                rwa [← hx_u]
          · simp only [List.mem_singleton] at hτ_in
            subst hτ_in
            rw [hMapTet4_finset, Finset.mem_image] at hu
            rcases hu with ⟨x, hx_mem, hx_eq⟩
            have hx_u : x = fc1tCast0 u := by
              apply Fin.ext
              have hval := congrArg Fin.val hx_eq
              simpa [fc1tCast0] using hval
            rwa [← hx_u]
        exact ih (fun j => e_r j.castSucc) t₁ τ₀ u hτ₀ hu_τ₀

  have hIter_inactive : ∀ (r : ℕ) (e_r : Fin r → Fin M₁_ext.n × Fin M₁_ext.n)
      (t₁ : Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n),
      (∀ j : Fin r, ¬ (fc1tPairFinset (e_r j) ⊆ zhTetFinset t₁)) →
      fc1tIterTets r [t₁] e_r = [fc1iMapTet4 (@fc1tCast0 M₁_ext.n r) t₁] := by
    intro r
    induction r with
    | zero =>
        intro e_r t₁ _
        have hid : (@fc1tCast0 M₁_ext.n 0) = id := by ext x; rfl
        rcases t₁ with ⟨a, b, c, d⟩
        simp [fc1tIterTets, fc1iMapTet4, hid]
    | succ r ih =>
        intro e_r t₁ hInact
        simp only [fc1tIterTets]
        have hPrev := ih (fun j => e_r j.castSucc) t₁ (fun j => hInact j.castSucc)
        rw [hPrev]
        let p := e_r (Fin.last r)
        have hNotBoth : ¬ ((@fc1tCast0 M₁_ext.n r p.1) ∈
            zhTetFinset (fc1iMapTet4 (@fc1tCast0 M₁_ext.n r) t₁) ∧
            (@fc1tCast0 M₁_ext.n r p.2) ∈
            zhTetFinset (fc1iMapTet4 (@fc1tCast0 M₁_ext.n r) t₁)) := by
          rintro ⟨h1, h2⟩
          rw [hMapTet4_finset, Finset.mem_image] at h1 h2
          rcases h1 with ⟨x1, hx1, heq1⟩
          rcases h2 with ⟨x2, hx2, heq2⟩
          have hp1 : p.1 = x1 := (hCast0_inj heq1).symm
          have hp2 : p.2 = x2 := (hCast0_inj heq2).symm
          apply hInact (Fin.last r)
          intro z hz
          simp only [fc1tPairFinset, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hp1 ▸ hx1
          · exact hp2 ▸ hx2
        unfold fc1tBisectTets
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [if_neg hNotBoth]
        rcases t₁ with ⟨a, b, c, d⟩
        rfl

  have hIter_edge_survive : ∀ (r : ℕ) (e_r : Fin r → Fin M₁_ext.n × Fin M₁_ext.n)
      (t₁ : Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n)
      (u v : Fin M₁_ext.n),
      (∀ j : Fin r, (e_r j).1 ≠ (e_r j).2) →
      u ∈ zhTetFinset t₁ →
      v ∈ zhTetFinset t₁ →
      (∀ j : Fin r, fc1tPairFinset (e_r j) ≠ {u, v}) →
      ∃ τ ∈ fc1tIterTets r [t₁] e_r,
        (@fc1tCast0 M₁_ext.n r u) ∈ zhTetFinset τ ∧
        (@fc1tCast0 M₁_ext.n r v) ∈ zhTetFinset τ := by
    intro r
    induction r with
    | zero =>
        intro e_r t₁ u v _ hu hv _
        exact ⟨t₁, by simp [fc1tIterTets], hu, hv⟩
    | succ r ih =>
        intro e_r t₁ u v hNe hu hv hAvoid
        obtain ⟨τ₀, hτ₀, hu₀, hv₀⟩ := ih (fun j => e_r j.castSucc) t₁ u v
          (fun j => hNe j.castSucc) hu hv (fun j => hAvoid j.castSucc)
        simp only [fc1tIterTets, fc1tBisectTets, List.mem_flatMap]
        let p := e_r (Fin.last r)
        by_cases h_ab : (@fc1tCast0 M₁_ext.n r p.1) ∈ zhTetFinset τ₀ ∧
            (@fc1tCast0 M₁_ext.n r p.2) ∈ zhTetFinset τ₀
        · have h_not_sub : ¬ (p.1 ∈ ({u, v} : Finset (Fin M₁_ext.n)) ∧
              p.2 ∈ ({u, v} : Finset (Fin M₁_ext.n))) := by
            rintro ⟨hp1_uv, hp2_uv⟩
            have hsub : fc1tPairFinset p ⊆ ({u, v} : Finset (Fin M₁_ext.n)) := by
              intro z hz
              simp only [fc1tPairFinset, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have hcard_p : (fc1tPairFinset p).card = 2 :=
              Finset.card_pair (hNe (Fin.last r))
            have hcard_uv : ({u, v} : Finset (Fin M₁_ext.n)).card ≤ 2 := Finset.card_le_two
            have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
            exact hAvoid (Fin.last r) heq
          by_cases hp2_uv : p.2 ∈ ({u, v} : Finset (Fin M₁_ext.n))
          · have hp1_not : p.1 ∉ ({u, v} : Finset (Fin M₁_ext.n)) :=
              fun h1 => h_not_sub ⟨h1, hp2_uv⟩
            have hu_ne : (@fc1tCast0 M₁_ext.n r u) ≠ (@fc1tCast0 M₁_ext.n r p.1) := by
              intro h; apply hp1_not; rw [← hCast0_inj h]; simp
            have hv_ne : (@fc1tCast0 M₁_ext.n r v) ≠ (@fc1tCast0 M₁_ext.n r p.1) := by
              intro h; apply hp1_not; rw [← hCast0_inj h]; simp
            refine ⟨fc1iMapTet4 (fc1iRepVert (@fc1tCast0 M₁_ext.n r p.1)) τ₀,
              ⟨τ₀, hτ₀, by rw [if_pos h_ab]; dsimp only [p]; simp⟩, ?_, ?_⟩
            · rw [hMapTet4_finset, Finset.mem_image]
              exact ⟨fc1tCast0 u, hu₀, by simp [fc1iRepVert, hu_ne]; rfl⟩
            · rw [hMapTet4_finset, Finset.mem_image]
              exact ⟨fc1tCast0 v, hv₀, by simp [fc1iRepVert, hv_ne]; rfl⟩
          · have hu_ne : (@fc1tCast0 M₁_ext.n r u) ≠ (@fc1tCast0 M₁_ext.n r p.2) := by
              intro h; apply hp2_uv; rw [← hCast0_inj h]; simp
            have hv_ne : (@fc1tCast0 M₁_ext.n r v) ≠ (@fc1tCast0 M₁_ext.n r p.2) := by
              intro h; apply hp2_uv; rw [← hCast0_inj h]; simp
            refine ⟨fc1iMapTet4 (fc1iRepVert (@fc1tCast0 M₁_ext.n r p.2)) τ₀,
              ⟨τ₀, hτ₀, by rw [if_pos h_ab]; dsimp only [p]; simp⟩, ?_, ?_⟩
            · rw [hMapTet4_finset, Finset.mem_image]
              exact ⟨fc1tCast0 u, hu₀, by simp [fc1iRepVert, hu_ne]; rfl⟩
            · rw [hMapTet4_finset, Finset.mem_image]
              exact ⟨fc1tCast0 v, hv₀, by simp [fc1iRepVert, hv_ne]; rfl⟩
        · refine ⟨fc1iMapTet4 Fin.castSucc τ₀,
            ⟨τ₀, hτ₀, by rw [if_neg h_ab]; simp⟩, ?_, ?_⟩
          · rw [hMapTet4_finset, Finset.mem_image]
            exact ⟨fc1tCast0 u, hu₀, rfl⟩
          · rw [hMapTet4_finset, Finset.mem_image]
            exact ⟨fc1tCast0 v, hv₀, rfl⟩

  
  have hBisectStep := (c2is_bdry_fullness_and_weighted_edge_bisect
    fc1imb_surf2_relabel_and_cycle_susp
    fc1imb_surf2_interior_edge_subdiv
    c2is_surf2_path_susp_and_bdry_edge_subdiv).2

  let π_lin : ∀ (r : ℕ), r ≤ m → (Fin (M₁_ext.n + r) → ℝ) →ₗ[ℝ] (Fin M₁_ext.n → ℝ) :=
    fun r hr =>
      { toFun := fun w i =>
          w (fc1tCast0 i) +
          ∑ j : Fin r, w (fc1tMidVert M₁_ext.n j) *
            (if i = (e_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩).1 then
               1 - lam_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩
             else if i = (e_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩).2 then
               lam_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩
             else 0)
        map_add' := fun x y => by
          ext i
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          ring
        map_smul' := fun c x => by
          ext i
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add,
            Finset.mul_sum, mul_assoc] }

  have hIterMan : ∀ (r : ℕ) (hr : r ≤ m),
      let e_r : Fin r → Fin M₁_ext.n × Fin M₁_ext.n :=
        fun j => e_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩
      let K_r := fc1tIterMan M₁_ext r e_r
      let π_r := π_lin r hr
      IsFC1CombMan3 K_r ∧
      (∃ σ_r : (Fin M₁_ext.n → ℝ) → (Fin K_r.n → ℝ),
        Continuous σ_r ∧
        Set.MapsTo π_r K_r.carrier M₁_ext.carrier ∧
        Set.MapsTo σ_r M₁_ext.carrier K_r.carrier ∧
        (∀ w ∈ K_r.carrier, σ_r (π_r w) = w) ∧
        (∀ z : Fin M₁_ext.n → ℝ, π_r (σ_r z) = z)) ∧
      (∀ w ∈ K_r.carrier, π_r w ∈ M₁_ext.bdryCarrier ↔ w ∈ K_r.bdryCarrier) ∧
      (∀ (t₁ : Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n)
         (τ : Fin K_r.n × Fin K_r.n × Fin K_r.n × Fin K_r.n),
        τ ∈ fc1tIterTets r [t₁] e_r →
        π_r '' zhSimplexCarrier K_r.n (zhTetFinset τ) ⊆
          zhSimplexCarrier M₁_ext.n (zhTetFinset t₁)) := by
    intro r
    induction r with
    | zero =>
        intro hr
        dsimp only
        have hK0_eq : fc1tIterMan M₁_ext 0
            (fun j : Fin 0 => e_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩) = M₁_ext := by
          cases M₁_ext; rfl
        have hπ0_eq : ∀ w : Fin (M₁_ext.n + 0) → ℝ, π_lin 0 hr w = w := by
          intro w; ext i
          change w (fc1tCast0 i) + ∑ j : Fin 0, _ = w i
          simp [fc1tCast0]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [hK0_eq] using hFC1_M1
        · refine ⟨id, continuous_id, ?_, ?_, ?_, ?_⟩
          · intro w hw
            rw [hπ0_eq]
            exact hw
          · intro z hz
            exact hz
          · intro w _
            dsimp only [id]
            exact hπ0_eq w
          · intro z
            exact hπ0_eq z
        · intro w _
          rw [hπ0_eq]
          simp [ZHCombMan3.bdryCarrier, ZHCombMan3.isBdryFace, fc1tIterMan, fc1tIterTets]
        · intro t₁ τ hτ y hy
          simp only [fc1tIterTets, List.mem_singleton] at hτ
          subst hτ
          rcases hy with ⟨w, hw, rfl⟩
          rw [hπ0_eq]
          exact hw
    | succ r ih =>
        intro hr1
        have hr : r ≤ m := Nat.le_of_succ_le hr1
        have hr_lt : r < m := Nat.lt_of_succ_le hr1
        obtain ⟨hFC1_Kr, ⟨σ_r, hCont_σr, hMaps_πr, hMaps_σr, hLeft_r, hRight_r⟩,
          hBdry_r, hParent_r⟩ := ih hr
        let e_r : Fin r → Fin M₁_ext.n × Fin M₁_ext.n :=
          fun j => e_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩
        let e_r1 : Fin (r + 1) → Fin M₁_ext.n × Fin M₁_ext.n :=
          fun j => e_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr1⟩
        let K_r := fc1tIterMan M₁_ext r e_r
        let idx_r : Fin m := ⟨r, hr_lt⟩
        let p_r := e_fn idx_r
        let lam_r := lam_fn idx_r
        let a_r : Fin K_r.n := fc1tCast0 p_r.1
        let b_r : Fin K_r.n := fc1tCast0 p_r.2
        have hab_ne : a_r ≠ b_r := fun h => (he_cross idx_r).1 (hCast0_inj h)
        have hlam_mem : lam_r ∈ Set.Ioo (0 : ℝ) 1 := (he_cross idx_r).2.2.2.2.1
        have hex_edge : ∃ τ ∈ K_r.tets, a_r ∈ zhTetFinset τ ∧ b_r ∈ zhTetFinset τ := by
          rcases (he_cross idx_r).2.2.2.2.2.2 with ⟨t₁, ht₁, hp1, hp2⟩
          have hAvoid : ∀ j : Fin r, fc1tPairFinset (e_r j) ≠ {p_r.1, p_r.2} := by
            intro j hpair
            have hj_eq := he_inj ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩ idx_r hpair
            have hval : j.val = r := congrArg Fin.val hj_eq
            exact absurd hval (Nat.ne_of_lt j.isLt)
          obtain ⟨τ, hτ_loc, ha_τ, hb_τ⟩ := hIter_edge_survive r e_r t₁ p_r.1 p_r.2
            (fun j => (he_cross ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩).1) hp1 hp2 hAvoid
          refine ⟨τ, ?_, ha_τ, hb_τ⟩
          change τ ∈ fc1tIterTets r M₁_ext.tets e_r
          rw [hIter_flatMap]
          exact List.mem_flatMap.mpr ⟨t₁, ht₁, hτ_loc⟩
        obtain ⟨hFC1_next, ⟨σ_step, hCont_step, hMaps_step, hMaps_σstep, hLeft_step, hRight_step⟩,
          hBdry_step, hParent_step⟩ :=
          hBisectStep K_r a_r b_r lam_r hFC1_Kr hab_ne hex_edge hlam_mem
        let π_step : (Fin (K_r.n + 1) → ℝ) → (Fin K_r.n → ℝ) := fun w i =>
          w i.castSucc + w (Fin.last K_r.n) * (if i = a_r then 1 - lam_r else if i = b_r then lam_r else 0)
        have hπ_comp : ∀ w : Fin (M₁_ext.n + (r + 1)) → ℝ,
            π_lin (r + 1) hr1 w = π_lin r hr (π_step w) := by
          intro w
          ext i
          dsimp only [π_lin, LinearMap.coe_mk, AddHom.coe_mk, π_step]
          rw [Fin.sum_univ_castSucc]
          have hCast_cs : (@fc1tCast0 M₁_ext.n r i).castSucc =
              (@fc1tCast0 M₁_ext.n (r + 1) i) := rfl
          have hCast_a : ((@fc1tCast0 M₁_ext.n r i) = a_r) ↔ (i = p_r.1) :=
            ⟨fun h => hCast0_inj h, fun h => h ▸ rfl⟩
          have hCast_b : ((@fc1tCast0 M₁_ext.n r i) = b_r) ↔ (i = p_r.2) :=
            ⟨fun h => hCast0_inj h, fun h => h ▸ rfl⟩
          have hMid_ne_a : ∀ j : Fin r, fc1tMidVert M₁_ext.n j ≠ a_r := by
            intro j h
            have hv := congrArg Fin.val h
            simp [fc1tMidVert, a_r, fc1tCast0] at hv
            have hp := p_r.1.isLt
            omega
          have hMid_ne_b : ∀ j : Fin r, fc1tMidVert M₁_ext.n j ≠ b_r := by
            intro j h
            have hv := congrArg Fin.val h
            simp [fc1tMidVert, b_r, fc1tCast0] at hv
            have hp := p_r.2.isLt
            omega
          have hMid_cs : ∀ j : Fin r,
              (fc1tMidVert M₁_ext.n j).castSucc = fc1tMidVert M₁_ext.n j.castSucc := fun _ => rfl
          have hMid_last : fc1tMidVert M₁_ext.n (Fin.last r) = Fin.last K_r.n := by
            apply Fin.ext; simp [fc1tMidVert, K_r, fc1tIterMan]
          have hSum_eq :
              (∑ x : Fin r,
                (w (fc1tMidVert M₁_ext.n x).castSucc +
                  w (Fin.last K_r.n) *
                    (if fc1tMidVert M₁_ext.n x = a_r then 1 - lam_r
                     else if fc1tMidVert M₁_ext.n x = b_r then lam_r else 0)) *
                (if i = (e_fn ⟨x.val, Nat.lt_of_lt_of_le x.isLt hr⟩).1 then
                   1 - lam_fn ⟨x.val, Nat.lt_of_lt_of_le x.isLt hr⟩
                 else if i = (e_fn ⟨x.val, Nat.lt_of_lt_of_le x.isLt hr⟩).2 then
                   lam_fn ⟨x.val, Nat.lt_of_lt_of_le x.isLt hr⟩
                 else 0)) =
              ∑ x : Fin r,
                w (fc1tMidVert M₁_ext.n x.castSucc) *
                (if i = (e_fn ⟨x.castSucc.val, Nat.lt_of_lt_of_le x.castSucc.isLt hr1⟩).1 then
                   1 - lam_fn ⟨x.castSucc.val, Nat.lt_of_lt_of_le x.castSucc.isLt hr1⟩
                 else if i = (e_fn ⟨x.castSucc.val, Nat.lt_of_lt_of_le x.castSucc.isLt hr1⟩).2 then
                   lam_fn ⟨x.castSucc.val, Nat.lt_of_lt_of_le x.castSucc.isLt hr1⟩
                 else 0) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [if_neg (hMid_ne_a x), if_neg (hMid_ne_b x), mul_zero, add_zero, hMid_cs x]
            rfl
          rw [hSum_eq, hCast_cs, hMid_last]
          simp only [hCast_a, hCast_b]
          have hLast_idx : (⟨(Fin.last r).val, Nat.lt_of_lt_of_le (Fin.last r).isLt hr1⟩ : Fin m) =
              idx_r := rfl
          rw [hLast_idx]
          dsimp only [p_r, lam_r]
          ring
        have hMan_eq : fc1tIterMan M₁_ext (r + 1) e_r1 = fc1iMidBisect K_r a_r b_r := rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact hMan_eq ▸ hFC1_next
        · refine ⟨σ_step ∘ σ_r, hCont_step.comp hCont_σr, ?_, ?_, ?_, ?_⟩
          · intro w hw
            rw [hπ_comp]
            exact hMaps_πr (hMaps_step hw)
          · intro z hz
            exact hMaps_σstep (hMaps_σr hz)
          · intro w hw
            simp only [Function.comp_apply, hπ_comp w]
            rw [hLeft_r (π_step w) (hMaps_step hw), hLeft_step w hw]
          · intro z
            simp only [Function.comp_apply, hπ_comp]
            have h_st : π_step (σ_step (σ_r z)) = σ_r z := hRight_step (σ_r z)
            rw [h_st, hRight_r z]
        · intro w hw
          rw [hπ_comp]
          exact (hBdry_r (π_step w) (hMaps_step hw)).trans (hBdry_step w hw)
        · intro t₁ τ hτ y hy
          rcases hy with ⟨w, hw, rfl⟩
          rw [hπ_comp]
          simp only [fc1tIterTets, fc1tBisectTets, List.mem_flatMap] at hτ
          rcases hτ with ⟨τ₀, hτ₀, hτ_step⟩
          have hτ_single : τ ∈ fc1tBisectTets [τ₀] a_r b_r := by
            unfold fc1tBisectTets
            simpa using hτ_step
          have hw_step : π_step w ∈ zhSimplexCarrier K_r.n (zhTetFinset τ₀) :=
            hParent_step τ₀ τ hτ_single ⟨w, hw, rfl⟩
          exact hParent_r t₁ τ₀ hτ₀ ⟨π_step w, hw_step, rfl⟩

  
  obtain ⟨hFC1_K0, ⟨π_tot_inv, hCont_πinv, hMaps_π, hMaps_πinv, hLeft_π, hRight_π⟩,
    hBdry_π, hParent_π⟩ := hIterMan m le_rfl

  let K₀ : ZHCombMan3 := fc1tIterMan M₁_ext m e_fn
  let π_tot : (Fin K₀.n → ℝ) →ₗ[ℝ] (Fin M₁_ext.n → ℝ) := π_lin m le_rfl
  let ι_K₀ : (Fin K₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := ι₁_ext.comp π_tot
  let X₀_init : Finset (Fin K₀.n) := fc1tSliceVerts M₁_ext.n m
  let T_K0_m : Set (Fin K₀.n → ℝ) := K₀.carrier ∩ π_tot ⁻¹' T'_minus
  let T_K0_p : Set (Fin K₀.n → ℝ) := K₀.carrier ∩ π_tot ⁻¹' T'_plus
  let S_mid_0 : Set (Fin K₀.n → ℝ) := K₀.carrier ∩ π_tot ⁻¹' S_mid₁
  let v_r2_0 : Fin 4 → Fin K₀.n := fun j => fc1tCast0 (v_r2₁ j)
  let v_r3_0 : Fin 4 → Fin K₀.n := fun j => fc1tCast0 (v_r3₁ j)
  let ψ_init : (Fin K₀.n → ℝ) → AddCircle (1 : ℝ) := fun w => (φ₁ (π_tot w)).2.1
  let y₂_init : (Fin K₀.n → ℝ) → AddCircle (1 : ℝ) := fun w => (φ₁ (π_tot w)).2.2
  let h_K : Fin K₀.n → ℝ := fun v =>
    if h : v.val < M₁_ext.n then u_til ⟨v.val, h⟩ else c₁

  have hInj_π : Set.InjOn π_tot K₀.carrier := by
    intro w₁ hw₁ w₂ hw₂ heq
    calc w₁ = π_tot_inv (π_tot w₁) := (hLeft_π w₁ hw₁).symm
      _ = π_tot_inv (π_tot w₂) := by rw [heq]
      _ = w₂ := hLeft_π w₂ hw₂

  have hImg_π_carr : π_tot '' K₀.carrier = M₁_ext.carrier := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact hMaps_π hw
    · intro hz; exact ⟨π_tot_inv z, hMaps_πinv hz, hRight_π z⟩

  have hImg_πinv_carr : π_tot_inv '' M₁_ext.carrier = K₀.carrier := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact hMaps_πinv hz
    · intro hw; exact ⟨π_tot w, hMaps_π hw, hLeft_π w hw⟩

  have hCont_π : Continuous π_tot := by
    refine continuous_pi (fun i => ?_)
    dsimp only [π_tot, π_lin, LinearMap.coe_mk, AddHom.coe_mk]
    refine Continuous.add (continuous_apply _) ?_
    exact continuous_finset_sum _ (fun j _ => (continuous_apply _).mul continuous_const)

  have hCont_ι1 : Continuous ι₁_ext := LinearMap.continuous_of_finiteDimensional ι₁_ext
  have hCont_ιK0 : Continuous ι_K₀ := hCont_ι1.comp hCont_π

  have hClosed_simp : ∀ {n : ℕ} (s : Finset (Fin n)), IsClosed (zhSimplexCarrier n s) := by
    intro n s
    have hEq : zhSimplexCarrier n s =
        (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
        ({w : Fin n → ℝ | (∑ i : Fin n, w i) = 1} ∩
         ⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0}) := by
      ext w
      simp [zhSimplexCarrier]
    rw [hEq]
    refine IsClosed.inter (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i)))
      (IsClosed.inter (isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const)
        (isClosed_iInter (fun i => ?_)))
    by_cases hi : i ∈ s
    · have hsub : {w : Fin n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
      rw [hsub]; exact isClosed_univ
    · have hsub : {w : Fin n → ℝ | i ∉ s → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
        ext w; simp [hi]
      rw [hsub]
      exact isClosed_eq (continuous_apply i) (continuous_const : Continuous (fun _ : Fin n → ℝ => (0 : ℝ)))

  have hClosed_K0 : IsClosed K₀.carrier := by
    suffices hList : ∀ L : List (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
        IsClosed {w : Fin K₀.n → ℝ | ∃ t ∈ L, w ∈ zhSimplexCarrier K₀.n (zhTetFinset t)} from
      hList K₀.tets
    intro L
    induction L with
    | nil =>
        convert isClosed_empty using 1; ext w; simp
    | cons t ts ih =>
        have hSet : {w : Fin K₀.n → ℝ | ∃ τ ∈ t :: ts, w ∈ zhSimplexCarrier K₀.n (zhTetFinset τ)} =
            zhSimplexCarrier K₀.n (zhTetFinset t) ∪
            {w : Fin K₀.n → ℝ | ∃ τ ∈ ts, w ∈ zhSimplexCarrier K₀.n (zhTetFinset τ)} := by
          ext w; simp [List.mem_cons, exists_eq_or_imp]
        rw [hSet]
        exact (hClosed_simp (zhTetFinset t)).union ih

  have hBdry_sub_K0 : K₀.bdryCarrier ⊆ K₀.carrier := by
    intro w hw
    rcases hw with ⟨f, hf_bdry, hw_f⟩
    have hpos : 0 < (K₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hf_bdry.2]; omega
    rcases List.length_pos_iff_exists_mem.mp hpos with ⟨t, ht_filt⟩
    have ht_mem : t ∈ K₀.tets := (List.mem_filter.mp ht_filt).1
    have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_filt).2
    exact ⟨t, ht_mem, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (hf_sub hif))⟩

  
  have hStd_conv : Convex ℝ stdTetSet3 := by
    intro u hu v hv a b ha hb hab
    simp only [stdTetSet3, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

  have hBary_mem : wtBary3 ∈ stdTetSet3 := by
    simp [wtBary3, stdTetSet3, BraidClosure.mkR3]
    norm_num

  have hCorner_mem : ∀ j : Fin 4,
      (![BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0,
         BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1] j) ∈ stdTetSet3 := by
    intro j
    fin_cases j <;> simp [stdTetSet3, BraidClosure.mkR3]

  have hHom_r3_mem : ∀ j : Fin 4, wtHomTetVert r₃ j ∈ wtClosedHomTet r₃ := by
    intro j
    exact ⟨_, hCorner_mem j, rfl⟩

  have hHom_r2_mem : ∀ j : Fin 4, wtHomTetVert r₂ j ∈ wtClosedHomTet r₃ := by
    intro j
    have hr3_pos : (0 : ℝ) < r₃ := by linarith
    let c_j := (![BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0,
                  BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1] j)
    let v := ((r₃ - r₂) / r₃) • wtBary3 + (r₂ / r₃) • c_j
    have hv_mem : v ∈ stdTetSet3 := by
      refine hStd_conv hBary_mem (hCorner_mem j) ?_ ?_ ?_
      · exact div_nonneg (by linarith) hr3_pos.le
      · exact div_nonneg (by linarith) hr3_pos.le
      · field_simp [hr3_pos.ne']; ring
    refine ⟨v, hv_mem, ?_⟩
    ext k
    simp only [v, wtHomTetVert, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hr3_pos.ne']
    ring

  have hClosedHom_conv : Convex ℝ (wtClosedHomTet r₃) := by
    rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ a b ha hb hab
    refine ⟨a • v₁ + b • v₂, hStd_conv hv₁ hv₂ ha hb hab, ?_⟩
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc a * ((1 - r₃) * wtBary3 k + r₃ * v₁ k) + b * ((1 - r₃) * wtBary3 k + r₃ * v₂ k)
      _ = (a + b) * ((1 - r₃) * wtBary3 k) + r₃ * (a * v₁ k + b * v₂ k) := by ring
      _ = (1 - r₃) * wtBary3 k + r₃ * (a * v₁ k + b * v₂ k) := by rw [hab, one_mul]

  have hπ_single_cast0 : ∀ u : Fin M₁_ext.n,
      π_tot (Pi.single (fc1tCast0 u) 1) = Pi.single u 1 := by
    intro u
    ext i
    dsimp only [π_tot, π_lin, LinearMap.coe_mk, AddHom.coe_mk]
    have hSum0 : (∑ j : Fin m,
        (Pi.single (M := fun _ : Fin K₀.n => ℝ) (fc1tCast0 u) (1 : ℝ)) (fc1tMidVert M₁_ext.n j) *
          (if i = (e_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩).1 then
             1 - lam_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩
           else if i = (e_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩).2 then
             lam_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩
           else 0)) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hne : fc1tMidVert M₁_ext.n j ≠ (fc1tCast0 u : Fin K₀.n) := by
        intro h
        have hv := congrArg Fin.val h
        simp [fc1tMidVert, fc1tCast0] at hv
        have hu_lt := u.isLt
        omega
      rw [Pi.single_eq_of_ne hne, zero_mul]
    rw [hSum0, add_zero]
    by_cases hiu : i = u
    · subst hiu; simp
    · have hne : (fc1tCast0 i : Fin K₀.n) ≠ fc1tCast0 u := fun h => hiu (hCast0_inj h)
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hiu]

  have hVert_in_M1 : ∀ u : Fin M₁_ext.n, Pi.single u (1 : ℝ) ∈ M₁_ext.carrier := by
    intro u
    rcases hFC1_M1.2.2.2.1 u with ⟨t, ht, hu_t⟩
    refine ⟨t, ht, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = u
      · subst h; simp
      · rw [Pi.single_eq_of_ne h]
    · simp
    · intro i hi
      apply Pi.single_eq_of_ne
      rintro rfl
      exact hi hu_t

  have hShell_σ_neg : ∀ u : Fin M₁_ext.n,
      ((∃ j : Fin 4, u = v_r2₁ j) ∨ (∃ j : Fin 4, u = v_r3₁ j)) → σ₀ u = -1 := by
    intro u hu_sh
    have hImg_r3 : ι₁_ext (Pi.single u 1) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ := by
      rcases hu_sh with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [hShell_M1.2.2.2.1 j]
        exact ⟨wtHomTetVert r₂ j, hHom_r2_mem j, rfl⟩
      · rw [hShell_M1.2.2.2.2.1 j]
        exact ⟨wtHomTetVert r₃ j, hHom_r3_mem j, rfl⟩
    have hφ0 : φ₁ (Pi.single u 1) = (0, 0) := hφ1_r3 (Pi.single u 1) (hVert_in_M1 u) hImg_r3
    have hmk0 : (QuotientAddGroup.mk (u_til u) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (0 : ℝ) := by
      rw [(hu_til u).2.2.2.2, hφ0]; rfl
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hmk0
    rcases hmk0 with ⟨k, hk⟩
    have hk' : (k : ℝ) = -u_til u := by simpa using hk
    have hu_lo : c₁ - 1 / 2 ≤ u_til u := (hu_til u).1.1
    have hu_hi : u_til u < c₁ + 1 / 2 := (hu_til u).1.2
    have hk_gt : (-1 : ℤ) < k := by
      exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith)
    have hk_lt : k < (1 : ℤ) := by
      exact_mod_cast (show (k : ℝ) < (1 : ℝ) by linarith)
    have hk0 : k = 0 := by omega
    have hu0 : u_til u = 0 := by subst hk0; simp at hk'; linarith
    exact (hu_til u).2.2.1.mpr (by linarith)

  have hPat_inact : ∀ pat ∈ wtShell12Pattern,
      let u0 := if pat.2.2.2.2.1 then v_r2₁ pat.1 else v_r3₁ pat.1
      let u1 := if pat.2.2.2.2.2.1 then v_r2₁ pat.2.1 else v_r3₁ pat.2.1
      let u2 := if pat.2.2.2.2.2.2.1 then v_r2₁ pat.2.2.1 else v_r3₁ pat.2.2.1
      let u3 := if pat.2.2.2.2.2.2.2 then v_r2₁ pat.2.2.2.1 else v_r3₁ pat.2.2.2.1
      ∀ j : Fin m, ¬ (fc1tPairFinset (e_fn j) ⊆ zhTetFinset (u0, u1, u2, u3)) := by
    intro pat _hpat u0 u1 u2 u3 j hsub
    have hAllNeg : ∀ v ∈ zhTetFinset (u0, u1, u2, u3), σ₀ v = -1 := by
      intro v hv
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · dsimp only [u0]; split_ifs <;> [exact hShell_σ_neg _ (Or.inl ⟨_, rfl⟩); exact hShell_σ_neg _ (Or.inr ⟨_, rfl⟩)]
      · dsimp only [u1]; split_ifs <;> [exact hShell_σ_neg _ (Or.inl ⟨_, rfl⟩); exact hShell_σ_neg _ (Or.inr ⟨_, rfl⟩)]
      · dsimp only [u2]; split_ifs <;> [exact hShell_σ_neg _ (Or.inl ⟨_, rfl⟩); exact hShell_σ_neg _ (Or.inr ⟨_, rfl⟩)]
      · dsimp only [u3]; split_ifs <;> [exact hShell_σ_neg _ (Or.inl ⟨_, rfl⟩); exact hShell_σ_neg _ (Or.inr ⟨_, rfl⟩)]
    have h1 : (e_fn j).1 ∈ zhTetFinset (u0, u1, u2, u3) := hsub (by simp [fc1tPairFinset])
    have h2 : (e_fn j).2 ∈ zhTetFinset (u0, u1, u2, u3) := hsub (by simp [fc1tPairFinset])
    exact (he_valid_s2 j).2 (by rw [hAllNeg _ h1, hAllNeg _ h2])

  have hPat_in_K0 : ∀ pat ∈ wtShell12Pattern,
      let u0 := if pat.2.2.2.2.1 then v_r2_0 pat.1 else v_r3_0 pat.1
      let u1 := if pat.2.2.2.2.2.1 then v_r2_0 pat.2.1 else v_r3_0 pat.2.1
      let u2 := if pat.2.2.2.2.2.2.1 then v_r2_0 pat.2.2.1 else v_r3_0 pat.2.2.1
      let u3 := if pat.2.2.2.2.2.2.2 then v_r2_0 pat.2.2.2.1 else v_r3_0 pat.2.2.2.1
      (u0, u1, u2, u3) ∈ K₀.tets := by
    intro pat hpat
    dsimp only
    let u0_1 := if pat.2.2.2.2.1 then v_r2₁ pat.1 else v_r3₁ pat.1
    let u1_1 := if pat.2.2.2.2.2.1 then v_r2₁ pat.2.1 else v_r3₁ pat.2.1
    let u2_1 := if pat.2.2.2.2.2.2.1 then v_r2₁ pat.2.2.1 else v_r3₁ pat.2.2.1
    let u3_1 := if pat.2.2.2.2.2.2.2 then v_r2₁ pat.2.2.2.1 else v_r3₁ pat.2.2.2.1
    have ht1_mem : (u0_1, u1_1, u2_1, u3_1) ∈ M₁_ext.tets :=
      hShell_M1.2.2.2.2.2.2.1 pat hpat
    have hEq_map :
        (if pat.2.2.2.2.1 then v_r2_0 pat.1 else v_r3_0 pat.1,
         if pat.2.2.2.2.2.1 then v_r2_0 pat.2.1 else v_r3_0 pat.2.1,
         if pat.2.2.2.2.2.2.1 then v_r2_0 pat.2.2.1 else v_r3_0 pat.2.2.1,
         if pat.2.2.2.2.2.2.2 then v_r2_0 pat.2.2.2.1 else v_r3_0 pat.2.2.2.1) =
        fc1iMapTet4 (@fc1tCast0 M₁_ext.n m) (u0_1, u1_1, u2_1, u3_1) := by
      dsimp only [fc1iMapTet4, u0_1, u1_1, u2_1, u3_1, v_r2_0, v_r3_0]
      ext <;> split_ifs <;> rfl
    rw [hEq_map]
    change _ ∈ fc1tIterTets m M₁_ext.tets e_fn
    rw [hIter_flatMap]
    refine List.mem_flatMap.mpr ⟨(u0_1, u1_1, u2_1, u3_1), ht1_mem, ?_⟩
    rw [hIter_inactive m e_fn _ (hPat_inact pat hpat)]
    dsimp only [u0_1, u1_1, u2_1, u3_1]
    simp

  let push0 : (Fin M₁_ext.n → ℝ) → (Fin K₀.n → ℝ) := fun z v =>
    if h : v.val < M₁_ext.n then z ⟨v.val, h⟩ else 0

  have hπ_push0 : ∀ z : Fin M₁_ext.n → ℝ, π_tot (push0 z) = z := by
    intro z
    ext i
    dsimp only [π_tot, π_lin, LinearMap.coe_mk, AddHom.coe_mk, push0]
    have hCast : (fc1tCast0 i : Fin K₀.n).val < M₁_ext.n := i.isLt
    have hSum0 : (∑ j : Fin m,
        (if h : (fc1tMidVert M₁_ext.n j).val < M₁_ext.n then z ⟨(fc1tMidVert M₁_ext.n j).val, h⟩ else 0) *
          (if i = (e_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩).1 then
             1 - lam_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩
           else if i = (e_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩).2 then
             lam_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩
           else 0)) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hnot : ¬ ((fc1tMidVert M₁_ext.n j).val < M₁_ext.n) := by
        simp [fc1tMidVert]
      rw [dif_neg hnot, zero_mul]
    rw [dif_pos hCast, hSum0, add_zero]
    rfl

  have hPush0_simp : ∀ (s : Finset (Fin M₁_ext.n)) (z : Fin M₁_ext.n → ℝ),
      z ∈ zhSimplexCarrier M₁_ext.n s →
      push0 z ∈ zhSimplexCarrier K₀.n (s.image fc1tCast0) := by
    intro s z hz
    refine ⟨?_, ?_, ?_⟩
    · intro v
      dsimp only [push0]
      split_ifs with h
      · exact hz.1 ⟨v.val, h⟩
      · exact le_rfl
    · change ∑ v : Fin (M₁_ext.n + m), push0 z v = 1
      rw [Fin.sum_univ_add]
      have h1 : (∑ i : Fin M₁_ext.n, push0 z (Fin.castAdd m i)) = ∑ i : Fin M₁_ext.n, z i := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp only [push0]
        have hi_lt : (Fin.castAdd m i).val < M₁_ext.n := i.isLt
        rw [dif_pos hi_lt]; rfl
      have h2 : (∑ j : Fin m, push0 z (Fin.natAdd M₁_ext.n j)) = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        dsimp only [push0]
        exact dif_neg (by simp)
      rw [h1, h2, add_zero, hz.2.1]
    · intro v hv_not
      dsimp only [push0]
      split_ifs with h
      · apply hz.2.2 ⟨v.val, h⟩
        intro hmem
        apply hv_not
        exact Finset.mem_image.mpr ⟨⟨v.val, h⟩, hmem, Fin.ext rfl⟩
      · rfl

  have hπ_image_simp : ∀ (s : Finset (Fin M₁_ext.n)) (w : Fin K₀.n → ℝ),
      w ∈ zhSimplexCarrier K₀.n (s.image fc1tCast0) →
      π_tot w ∈ zhSimplexCarrier M₁_ext.n s := by
    intro s w hw
    have hw_mid : ∀ j : Fin m, w (fc1tMidVert M₁_ext.n j) = 0 := by
      intro j
      apply hw.2.2
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, _, hu_eq⟩
      have hv := congrArg Fin.val hu_eq
      simp [fc1tCast0, fc1tMidVert] at hv
      have hu_lt := u.isLt
      omega
    have hπ_eq : ∀ i : Fin M₁_ext.n, π_tot w i = w (fc1tCast0 i) := by
      intro i
      dsimp only [π_tot, π_lin, LinearMap.coe_mk, AddHom.coe_mk]
      have hSum0 : (∑ j : Fin m, w (fc1tMidVert M₁_ext.n j) *
          (if i = (e_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩).1 then
             1 - lam_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩
           else if i = (e_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩).2 then
             lam_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩
           else 0)) = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        rw [hw_mid j, zero_mul]
      rw [hSum0, add_zero]
    refine ⟨fun i => hπ_eq i ▸ hw.1 (fc1tCast0 i), ?_, ?_⟩
    · have hSum_eq : (∑ i : Fin M₁_ext.n, π_tot w i) = ∑ v : Fin (M₁_ext.n + m), w v := by
        rw [Fin.sum_univ_add]
        have h1 : (∑ i : Fin M₁_ext.n, π_tot w i) = ∑ i : Fin M₁_ext.n, w (Fin.castAdd m i) :=
          Finset.sum_congr rfl (fun i _ => hπ_eq i)
        have h2 : (∑ j : Fin m, w (Fin.natAdd M₁_ext.n j)) = 0 :=
          Finset.sum_eq_zero (fun j _ => hw_mid j)
        rw [h1, h2, add_zero]
      rw [hSum_eq]; exact hw.2.1
    · intro i hi
      rw [hπ_eq i]
      apply hw.2.2
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, hu_s, hu_eq⟩
      exact hi (hCast0_inj hu_eq ▸ hu_s)

  have hFace_in_K0 : ∀ i : Fin 4,
      zhSimplexCarrier K₀.n ((Finset.univ.erase i).image v_r2_0) ⊆ K₀.carrier := by
    intro i w hw
    fin_cases i
    · have hp := hPat_in_K0 (1, 1, 3, 2, false, true, true, true)
        (by simp [wtShell12Pattern])
      dsimp only at hp
      refine ⟨_, hp, hw.1, hw.2.1, fun x hx => hw.2.2 x (fun hmem => hx ?_)⟩
      rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
      fin_cases j
      · simp at hj
      · simp [zhTetFinset]
      · simp [zhTetFinset]
      · simp [zhTetFinset]
    · have hp := hPat_in_K0 (0, 0, 2, 3, false, true, true, true)
        (by simp [wtShell12Pattern])
      dsimp only at hp
      refine ⟨_, hp, hw.1, hw.2.1, fun x hx => hw.2.2 x (fun hmem => hx ?_)⟩
      rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
      fin_cases j
      · simp [zhTetFinset]
      · simp at hj
      · simp [zhTetFinset]
      · simp [zhTetFinset]
    · have hp := hPat_in_K0 (0, 0, 3, 1, false, true, true, true)
        (by simp [wtShell12Pattern])
      dsimp only at hp
      refine ⟨_, hp, hw.1, hw.2.1, fun x hx => hw.2.2 x (fun hmem => hx ?_)⟩
      rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
      fin_cases j
      · simp [zhTetFinset]
      · simp [zhTetFinset]
      · simp at hj
      · simp [zhTetFinset]
    · have hp := hPat_in_K0 (0, 0, 1, 2, false, true, true, true)
        (by simp [wtShell12Pattern])
      dsimp only at hp
      refine ⟨_, hp, hw.1, hw.2.1, fun x hx => hw.2.2 x (fun hmem => hx ?_)⟩
      rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
      fin_cases j
      · simp [zhTetFinset]
      · simp [zhTetFinset]
      · simp [zhTetFinset]
      · simp at hj

  have hSmid_img_r3 : ∀ z ∈ S_mid₁,
      ι₁_ext z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ := by
    intro z hz
    rw [hShell_M1.2.2.2.2.2.1] at hz
    rcases Set.mem_iUnion.mp hz with ⟨i, hz_face⟩
    have hv_inj : Function.Injective v_r2₁ := hShell_M1.1
    have h3Pt : ∀ (j₀ j₁ j₂ : Fin 4),
        j₀ ≠ j₁ → j₀ ≠ j₂ → j₁ ≠ j₂ →
        z ∈ zhSimplexCarrier M₁_ext.n {v_r2₁ j₀, v_r2₁ j₁, v_r2₁ j₂} →
        ι₁_ext z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ := by
      intro j₀ j₁ j₂ h01 h02 h12 hz3
      have hv01 : v_r2₁ j₀ ≠ v_r2₁ j₁ := fun h => h01 (hv_inj h)
      have hv02 : v_r2₁ j₀ ≠ v_r2₁ j₂ := fun h => h02 (hv_inj h)
      have hv12 : v_r2₁ j₁ ≠ v_r2₁ j₂ := fun h => h12 (hv_inj h)
      let a := z (v_r2₁ j₀)
      let b := z (v_r2₁ j₁)
      let c := z (v_r2₁ j₂)
      have ha : 0 ≤ a := hz3.1 _
      have hb : 0 ≤ b := hz3.1 _
      have hc : 0 ≤ c := hz3.1 _
      have hz_decomp : z =
          a • Pi.single (v_r2₁ j₀) (1 : ℝ) +
          b • Pi.single (v_r2₁ j₁) (1 : ℝ) +
          c • Pi.single (v_r2₁ j₂) (1 : ℝ) := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hk0 : k = v_r2₁ j₀
        · subst hk0
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hv01, Pi.single_eq_of_ne hv02]
          ring
        · by_cases hk1 : k = v_r2₁ j₁
          · subst hk1
            rw [Pi.single_eq_of_ne (Ne.symm hv01), Pi.single_eq_same, Pi.single_eq_of_ne hv12]
            ring
          · by_cases hk2 : k = v_r2₁ j₂
            · subst hk2
              rw [Pi.single_eq_of_ne (Ne.symm hv02), Pi.single_eq_of_ne (Ne.symm hv12), Pi.single_eq_same]
              ring
            · have hk_not : k ∉ ({v_r2₁ j₀, v_r2₁ j₁, v_r2₁ j₂} : Finset (Fin M₁_ext.n)) := by
                simp [hk0, hk1, hk2]
              rw [hz3.2.2 k hk_not, Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1, Pi.single_eq_of_ne hk2]
              ring
      have habc : a + b + c = 1 := by
        have hsum := hz3.2.1
        have hsub : (∑ k : Fin M₁_ext.n, z k) =
            ∑ k ∈ ({v_r2₁ j₀, v_r2₁ j₁, v_r2₁ j₂} : Finset (Fin M₁_ext.n)), z k := by
          symm
          exact Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => hz3.2.2 k hk)
        rw [hsub] at hsum
        rw [Finset.sum_insert (by simp [hv01, hv02]),
            Finset.sum_insert (by simp [hv12]),
            Finset.sum_singleton] at hsum
        dsimp only [a, b, c]; linarith
      let u_comb := a • wtHomTetVert r₂ j₀ + b • wtHomTetVert r₂ j₁ + c • wtHomTetVert r₂ j₂
      have hu_mem : u_comb ∈ wtClosedHomTet r₃ := by
        by_cases hbc : b + c = 0
        · have hb0 : b = 0 := by linarith
          have hc0 : c = 0 := by linarith
          have ha1 : a = 1 := by linarith
          dsimp only [u_comb]
          rw [ha1, hb0, hc0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
          exact hHom_r2_mem j₀
        · have hbc_pos : 0 < b + c := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
          let q := (b / (b + c)) • wtHomTetVert r₂ j₁ + (c / (b + c)) • wtHomTetVert r₂ j₂
          have hq_mem : q ∈ wtClosedHomTet r₃ :=
            hClosedHom_conv (hHom_r2_mem j₁) (hHom_r2_mem j₂)
              (div_nonneg hb hbc_pos.le) (div_nonneg hc hbc_pos.le)
              (by field_simp [hbc_pos.ne'])
          have hu_eq : u_comb = a • wtHomTetVert r₂ j₀ + (b + c) • q := by
            ext k
            simp only [u_comb, q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [hbc_pos.ne']
            ring
          rw [hu_eq]
          exact hClosedHom_conv (hHom_r2_mem j₀) hq_mem ha hbc_pos.le (by linarith)
      refine ⟨u_comb, hu_mem, ?_⟩
      have hMap : ι₁_ext z =
          a • zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₂ j₀) +
          b • zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₂ j₁) +
          c • zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₂ j₂) := by
        conv_lhs => rw [hz_decomp]
        simp only [map_add, map_smul, hShell_M1.2.2.2.1]
      rw [hMap]
      ext k
      simp only [zhStdTetEmbed, zhTetBaryComb, u_comb, Pi.add_apply, Pi.smul_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have h1 : 1 - (a * wtHomTetVert r₂ j₀ 0 + b * wtHomTetVert r₂ j₁ 0 + c * wtHomTetVert r₂ j₂ 0) -
          (a * wtHomTetVert r₂ j₀ 1 + b * wtHomTetVert r₂ j₁ 1 + c * wtHomTetVert r₂ j₂ 1) -
          (a * wtHomTetVert r₂ j₀ 2 + b * wtHomTetVert r₂ j₁ 2 + c * wtHomTetVert r₂ j₂ 2) =
          (a + b + c) - (a * wtHomTetVert r₂ j₀ 0 + b * wtHomTetVert r₂ j₁ 0 + c * wtHomTetVert r₂ j₂ 0) -
          (a * wtHomTetVert r₂ j₀ 1 + b * wtHomTetVert r₂ j₁ 1 + c * wtHomTetVert r₂ j₂ 1) -
          (a * wtHomTetVert r₂ j₀ 2 + b * wtHomTetVert r₂ j₁ 2 + c * wtHomTetVert r₂ j₂ 2) := by
        rw [habc]
      rw [h1]
      ring
    fin_cases i
    · refine h3Pt 1 2 3 (by decide) (by decide) (by decide) ?_
      refine ⟨hz_face.1, hz_face.2.1, fun k hk => hz_face.2.2 k (fun hmem => hk ?_)⟩
      rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
      fin_cases j <;> simp at hj ⊢
    · refine h3Pt 0 2 3 (by decide) (by decide) (by decide) ?_
      refine ⟨hz_face.1, hz_face.2.1, fun k hk => hz_face.2.2 k (fun hmem => hk ?_)⟩
      rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
      fin_cases j <;> simp at hj ⊢
    · refine h3Pt 0 1 3 (by decide) (by decide) (by decide) ?_
      refine ⟨hz_face.1, hz_face.2.1, fun k hk => hz_face.2.2 k (fun hmem => hk ?_)⟩
      rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
      fin_cases j <;> simp at hj ⊢
    · refine h3Pt 0 1 2 (by decide) (by decide) (by decide) ?_
      refine ⟨hz_face.1, hz_face.2.1, fun k hk => hz_face.2.2 k (fun hmem => hk ?_)⟩
      rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
      fin_cases j <;> simp at hj ⊢

  
  have hNoAllX0 : ∀ t ∈ K₀.tets, ¬ (zhTetFinset t ⊆ X₀_init) := by
    intro t ht
    change t ∈ fc1tIterTets m M₁_ext.tets e_fn at ht
    rw [hIter_flatMap] at ht
    rcases List.mem_flatMap.mp ht with ⟨t₁, ht₁, ht_loc⟩
    have hs2 := fc1t_single_tet_bisect_normal_tri_and_flanking M₁_ext.n m σ₀ e_fn t₁
      hσ0_pm he_inj he_valid_s2
    by_cases hAct : ∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₁
    · exact (hs2.2 (hFC1_M1.2.2.1 t₁ ht₁) hAct (hAct_M1 t₁ ht₁ hAct).1).1 t ht_loc |>.1
    · push_neg at hAct
      exact (hs2.1 hAct).1 t ht_loc |>.1

  have hParent_active_of_X0 : ∀ (t₁ : Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n)
      (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      t₁ ∈ M₁_ext.tets →
      t ∈ fc1tIterTets m [t₁] e_fn →
      (zhTetFinset t ∩ X₀_init).Nonempty →
      ∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₁ := by
    intro t₁ t _ht₁ ht_loc hne
    by_contra hInact
    push_neg at hInact
    have hs2 := fc1t_single_tet_bisect_normal_tri_and_flanking M₁_ext.n m σ₀ e_fn t₁
      hσ0_pm he_inj he_valid_s2
    have hemp := ((hs2.1 hInact).1 t ht_loc).2
    exact hne.ne_empty hemp

  have hSurfTris_iff : ∀ f : Finset (Fin K₀.n),
      f ∈ fc1SurfTris K₀ X₀_init ↔ ∃ t₁ ∈ M₁_ext.tets, IsFC1tTetNormalTri e_fn t₁ f := by
    intro f
    unfold fc1SurfTris
    rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hf_sub, hf_card⟩, ⟨t, ht, hf_t⟩⟩
      change t ∈ fc1tIterTets m M₁_ext.tets e_fn at ht
      rw [hIter_flatMap] at ht
      rcases List.mem_flatMap.mp ht with ⟨t₁, ht₁, ht_loc⟩
      have hf_nonemp : f.Nonempty := Finset.card_pos.mp (by omega)
      rcases hf_nonemp with ⟨v₀, hv₀⟩
      have hAct : ∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₁ :=
        hParent_active_of_X0 t₁ t ht₁ ht_loc ⟨v₀, Finset.mem_inter.mpr ⟨hf_t hv₀, hf_sub hv₀⟩⟩
      have hs2 := (fc1t_single_tet_bisect_normal_tri_and_flanking M₁_ext.n m σ₀ e_fn t₁
        hσ0_pm he_inj he_valid_s2).2 (hFC1_M1.2.2.1 t₁ ht₁) hAct (hAct_M1 t₁ ht₁ hAct).1
      exact ⟨t₁, ht₁, (hs2.2.1 f).mp ⟨hf_card, hf_sub, t, ht_loc, hf_t⟩⟩
    · rintro ⟨t₁, ht₁, hNorm⟩
      have hs2_all := fc1t_single_tet_bisect_normal_tri_and_flanking M₁_ext.n m σ₀ e_fn t₁
        hσ0_pm he_inj he_valid_s2
      have hAct : ∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₁ := by
        by_contra hInact
        push_neg at hInact
        exact (hs2_all.1 hInact).2 f hNorm
      have hs2 := hs2_all.2 (hFC1_M1.2.2.1 t₁ ht₁) hAct (hAct_M1 t₁ ht₁ hAct).1
      rcases (hs2.2.1 f).mpr hNorm with ⟨hf_card, hf_sub, t, ht_loc, hf_t⟩
      refine ⟨⟨hf_sub, hf_card⟩, t, ?_, hf_t⟩
      change t ∈ fc1tIterTets m M₁_ext.tets e_fn
      rw [hIter_flatMap]
      exact List.mem_flatMap.mpr ⟨t₁, ht₁, ht_loc⟩

  have hChord_X0 : ∀ e : Finset (Fin K₀.n), e.card = 2 → e ⊆ X₀_init →
      (∃ t ∈ K₀.tets, e ⊆ zhTetFinset t) →
      e ∈ surf2Edges K₀.n (fc1SurfTris K₀ X₀_init) := by
    intro e he_card he_sub ⟨t, ht, he_t⟩
    change t ∈ fc1tIterTets m M₁_ext.tets e_fn at ht
    rw [hIter_flatMap] at ht
    rcases List.mem_flatMap.mp ht with ⟨t₁, ht₁, ht_loc⟩
    rcases Finset.card_pos.mp (show 0 < e.card by omega) with ⟨v₀, hv₀⟩
    have hAct : ∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₁ :=
      hParent_active_of_X0 t₁ t ht₁ ht_loc ⟨v₀, Finset.mem_inter.mpr ⟨he_t hv₀, he_sub hv₀⟩⟩
    have hs2 := (fc1t_single_tet_bisect_normal_tri_and_flanking M₁_ext.n m σ₀ e_fn t₁
      hσ0_pm he_inj he_valid_s2).2 (hFC1_M1.2.2.1 t₁ ht₁) hAct (hAct_M1 t₁ ht₁ hAct).1
    obtain ⟨f, hNorm, he_f⟩ := hs2.2.2.1 e he_card he_sub ⟨t, ht_loc, he_t⟩
    have hf_mem : f ∈ fc1SurfTris K₀ X₀_init := (hSurfTris_iff f).mpr ⟨t₁, ht₁, hNorm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f, hf_mem, he_f⟩

  have hSurfTris_nodup : (fc1SurfTris K₀ X₀_init).Nodup := by
    unfold fc1SurfTris
    exact (Finset.nodup_toList _).filter _

  have hLkSubdiv := fc1t_normal_tris_midvert_link_subdiv M₁_ext σ₀ m e_fn
    (fc1SurfTris K₀ X₀_init) hFC1_M1.2.2.1 hσ0_pm he_inj he_valid_s3
    (fun t₁ ht₁ hAct => (hAct_M1 t₁ ht₁ hAct).1) hSurfTris_nodup hSurfTris_iff

  obtain ⟨hSurfVerts_eq_raw, hBdryVert_iff_raw, hBdryEdge_iff_raw, hSurfTri_notBdry_raw,
    hSurfEdge_mult_raw, hSurfLink_spec_raw⟩ :=
    c2is_proper_slice_bdry_and_link_combinatorics
      fc1t_two_regular_cycle_subdiv_closed_surf
      M₁_ext σ₀ m e_fn lam_fn
      hFC1_M1 hFC1_K0 hBdry_π hσ0_pm he_inj
      (fun j => ⟨(he_valid_s2 j).1, (he_valid_s2 j).2,
        (he_cross j).2.2.2.2.1, (he_cross j).2.2.2.2.2.2⟩)
      (fun t₁ ht₁ hAct => (hAct_M1 t₁ ht₁ hAct).1)
      hSurfTris_iff hChord_X0 hLkSubdiv

  have hSurfVerts_eq : surf2Verts K₀.n (fc1SurfTris K₀ X₀_init) = X₀_init := hSurfVerts_eq_raw
  have hBdryVert_iff : ∀ v ∈ X₀_init,
      (∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ v ∈ f_b) ↔
        ∃ e ∈ surf2BdryEdges K₀.n (fc1SurfTris K₀ X₀_init), v ∈ e := hBdryVert_iff_raw
  have hBdryEdge_iff : ∀ e : Finset (Fin K₀.n), e.card = 2 → e ⊆ X₀_init →
      ((∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b) ↔
        e ∈ surf2BdryEdges K₀.n (fc1SurfTris K₀ X₀_init)) := hBdryEdge_iff_raw
  have hSurfTri_notBdry : ∀ f ∈ fc1SurfTris K₀ X₀_init, ¬ K₀.isBdryFace f := hSurfTri_notBdry_raw
  have hSurfEdge_mult := hSurfEdge_mult_raw
  have hSurfLink_spec := hSurfLink_spec_raw

  
  have hhK_sum_eq : ∀ w : Fin K₀.n → ℝ,
      (∑ u : Fin M₁_ext.n, π_tot w u * u_til u) = ∑ i : Fin K₀.n, w i * h_K i := by
    intro w
    dsimp only [π_tot, π_lin, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hMid_sum : (∑ j : Fin m, ∑ u : Fin M₁_ext.n,
        w (fc1tMidVert M₁_ext.n j) *
          (if u = (e_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩).1 then
             1 - lam_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩
           else if u = (e_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩).2 then
             lam_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩
           else 0) * u_til u) =
        ∑ j : Fin m, w (fc1tMidVert M₁_ext.n j) * c₁ := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hj_eq : (⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩ : Fin m) = j := rfl
      rw [hj_eq]
      have hab : (e_fn j).1 ≠ (e_fn j).2 := (he_cross j).1
      have hlam_eq : (1 - lam_fn j) * u_til (e_fn j).1 + lam_fn j * u_til (e_fn j).2 = c₁ :=
        (he_cross j).2.2.2.2.2.1
      have hPair : (∑ u : Fin M₁_ext.n,
          w (fc1tMidVert M₁_ext.n j) *
            (if u = (e_fn j).1 then 1 - lam_fn j
             else if u = (e_fn j).2 then lam_fn j else 0) * u_til u) =
          ∑ u ∈ ({(e_fn j).1, (e_fn j).2} : Finset (Fin M₁_ext.n)),
            w (fc1tMidVert M₁_ext.n j) *
              (if u = (e_fn j).1 then 1 - lam_fn j
               else if u = (e_fn j).2 then lam_fn j else 0) * u_til u := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun u _ hu_not => ?_)
        have h1 : u ≠ (e_fn j).1 := fun h => hu_not (by simp [h])
        have h2 : u ≠ (e_fn j).2 := fun h => hu_not (by simp [h])
        simp [h1, h2]
      rw [hPair, Finset.sum_pair hab]
      simp only [ite_true, if_neg (Ne.symm hab)]
      calc w (fc1tMidVert M₁_ext.n j) * (1 - lam_fn j) * u_til (e_fn j).1 +
             w (fc1tMidVert M₁_ext.n j) * lam_fn j * u_til (e_fn j).2
        _ = w (fc1tMidVert M₁_ext.n j) *
              ((1 - lam_fn j) * u_til (e_fn j).1 + lam_fn j * u_til (e_fn j).2) := by ring
        _ = w (fc1tMidVert M₁_ext.n j) * c₁ := by rw [hlam_eq]
    rw [hMid_sum]
    change _ = ∑ i : Fin (M₁_ext.n + m), w i * h_K i
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl (fun u _ => ?_)
      have hCast : Fin.castAdd m u = (fc1tCast0 u : Fin K₀.n) := rfl
      rw [hCast]
      dsimp only [h_K]
      have hu_lt : (fc1tCast0 u : Fin K₀.n).val < M₁_ext.n := u.isLt
      rw [dif_pos hu_lt]
      rfl
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have hMid : Fin.natAdd M₁_ext.n j = fc1tMidVert M₁_ext.n j := rfl
      rw [hMid]
      dsimp only [h_K]
      rw [dif_neg (by simp [fc1tMidVert])]

  have hhK_on_X0 : ∀ v ∈ X₀_init, h_K v = c₁ := by
    intro v hv
    have hv_ge : M₁_ext.n ≤ v.val := (Finset.mem_filter.mp hv).2
    dsimp only [h_K]
    exact dif_neg (by omega)

  have hhK_sign_iff : ∀ v : Fin K₀.n, v ∉ X₀_init →
      (fc1tSideSign m σ₀ v = -1 ↔ h_K v < c₁) ∧
      (fc1tSideSign m σ₀ v = 1 ↔ c₁ < h_K v) := by
    intro v hv_not
    have hv_lt : v.val < M₁_ext.n := by
      by_contra hge
      exact hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
    dsimp only [fc1tSideSign, h_K]
    rw [dif_pos hv_lt, dif_pos hv_lt]
    exact ⟨(hu_til ⟨v.val, hv_lt⟩).2.2.1, (hu_til ⟨v.val, hv_lt⟩).2.2.2.1⟩

  have hhK_active_tet : ∀ (t₁ : Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n)
      (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      t₁ ∈ M₁_ext.tets →
      (∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₁) →
      t ∈ fc1tIterTets m [t₁] e_fn →
      (∀ v ∈ zhTetFinset t, |h_K v - c₁| < 1 / 8 ∧ (h_K v = c₁ ↔ v ∈ X₀_init)) ∧
      (∀ w ∈ zhSimplexCarrier K₀.n (zhTetFinset t),
        ψ_init w = QuotientAddGroup.mk (∑ i : Fin K₀.n, w i * h_K i)) ∧
      ((∀ v ∈ zhTetFinset t \ X₀_init, h_K v < c₁) ∨
       (∀ v ∈ zhTetFinset t \ X₀_init, c₁ < h_K v)) := by
    intro t₁ t ht₁ hAct ht_loc
    have hActData := hAct_M1 t₁ ht₁ hAct
    refine ⟨?_, ?_, ?_⟩
    · intro v hv_t
      by_cases hv_X0 : v ∈ X₀_init
      · rw [hhK_on_X0 v hv_X0]
        exact ⟨by norm_num, ⟨fun _ => hv_X0, fun _ => rfl⟩⟩
      · have hv_lt : v.val < M₁_ext.n := by
          by_contra hge
          exact hv_X0 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
        let u : Fin M₁_ext.n := ⟨v.val, hv_lt⟩
        have hv_eq : v = fc1tCast0 u := Fin.ext rfl
        have hu_t1 : u ∈ zhTetFinset t₁ :=
          hIter_cast0_mem m e_fn t₁ t u ht_loc (hv_eq ▸ hv_t)
        have hh_eq : h_K v = u_til u := by
          dsimp only [h_K]; exact dif_pos hv_lt
        rw [hh_eq]
        exact ⟨hActData.2.1 u hu_t1,
          ⟨fun heq => absurd heq (hu_til u).2.1, fun hmem => absurd hmem hv_X0⟩⟩
    · intro w hw
      have hz_mem : π_tot w ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t₁) :=
        hParent_π t₁ t ht_loc ⟨w, hw, rfl⟩
      dsimp only [ψ_init]
      rw [hActData.2.2.1 (π_tot w) hz_mem, hhK_sum_eq w]
    · have hs2 := (fc1t_single_tet_bisect_normal_tri_and_flanking M₁_ext.n m σ₀ e_fn t₁
        hσ0_pm he_inj he_valid_s2).2 (hFC1_M1.2.2.1 t₁ ht₁) hAct hActData.1
      have hPure := hs2.1 t ht_loc
      by_cases hHasNeg : ∃ v ∈ zhTetFinset t \ X₀_init, fc1tSideSign m σ₀ v = -1
      · left
        rcases hHasNeg with ⟨v₀, hv₀_sdiff, hv₀_neg⟩
        have hv₀_t : v₀ ∈ zhTetFinset t := (Finset.mem_sdiff.mp hv₀_sdiff).1
        intro v hv_sdiff
        have hv_t : v ∈ zhTetFinset t := (Finset.mem_sdiff.mp hv_sdiff).1
        have hv_not : v ∉ X₀_init := (Finset.mem_sdiff.mp hv_sdiff).2
        rcases hPure.2.1 v hv_t hv_not with hv_neg | hv_pos
        · exact (hhK_sign_iff v hv_not).1.mp hv_neg
        · exfalso; exact hPure.2.2 ⟨⟨v₀, hv₀_t, hv₀_neg⟩, ⟨v, hv_t, hv_pos⟩⟩
      · right
        push_neg at hHasNeg
        intro v hv_sdiff
        have hv_t : v ∈ zhTetFinset t := (Finset.mem_sdiff.mp hv_sdiff).1
        have hv_not : v ∉ X₀_init := (Finset.mem_sdiff.mp hv_sdiff).2
        rcases hPure.2.1 v hv_t hv_not with hv_neg | hv_pos
        · exfalso; exact hHasNeg v hv_sdiff hv_neg
        · exact (hhK_sign_iff v hv_not).2.mp hv_pos

  have hLevelSet_iff : ∀ w ∈ K₀.carrier,
      ψ_init w = QuotientAddGroup.mk c₁ ↔
      w ∈ surf2Carrier K₀.n (fc1SurfTris K₀ X₀_init) := by
    intro w hw
    constructor
    · intro hψ_eq
      rcases hw with ⟨t, ht, hw_t⟩
      change t ∈ fc1tIterTets m M₁_ext.tets e_fn at ht
      have ht_K0 : t ∈ K₀.tets := ht
      rw [hIter_flatMap] at ht
      rcases List.mem_flatMap.mp ht with ⟨t₁, ht₁, ht_loc⟩
      have hz_mem : π_tot w ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t₁) :=
        hParent_π t₁ t ht_loc ⟨w, hw_t, rfl⟩
      have hAct : ∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₁ := by
        by_contra hInact
        push_neg at hInact
        exact hInact_M1 t₁ ht₁ hInact (π_tot w) hz_mem hψ_eq
      obtain ⟨hhK_bnd, hhK_ψ, hhK_pure⟩ := hhK_active_tet t₁ t ht₁ hAct ht_loc
      have hmk_eq : (QuotientAddGroup.mk (∑ i : Fin K₀.n, w i * h_K i) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk c₁ := by
        rw [← hhK_ψ w hw_t, hψ_eq]
      have hSum_sub : (∑ i : Fin K₀.n, w i * h_K i) - c₁ =
          ∑ i ∈ zhTetFinset t, w i * (h_K i - c₁) := by
        have hw_sum : c₁ = (∑ i : Fin K₀.n, w i) * c₁ := by rw [hw_t.2.1, one_mul]
        conv_lhs => rw [hw_sum]
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        simp_rw [← mul_sub]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi_not => ?_)
        rw [hw_t.2.2 i hi_not, zero_mul]
      have hAbs_le : |(∑ i : Fin K₀.n, w i * h_K i) - c₁| ≤ 1 / 8 := by
        rw [hSum_sub]
        calc |∑ i ∈ zhTetFinset t, w i * (h_K i - c₁)|
          _ ≤ ∑ i ∈ zhTetFinset t, |w i * (h_K i - c₁)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ zhTetFinset t, w i * |h_K i - c₁| := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [abs_mul, abs_of_nonneg (hw_t.1 i)]
          _ ≤ ∑ i ∈ zhTetFinset t, w i * (1 / 8 : ℝ) := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              exact mul_le_mul_of_nonneg_left (hhK_bnd i hi).1.le (hw_t.1 i)
          _ = (∑ i ∈ zhTetFinset t, w i) * (1 / 8 : ℝ) := (Finset.sum_mul _ _ _).symm
          _ = (∑ i : Fin K₀.n, w i) * (1 / 8 : ℝ) := by
              congr 1
              exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw_t.2.2 i hi)
          _ = 1 / 8 := by rw [hw_t.2.1, one_mul]
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hmk_eq
      rcases hmk_eq with ⟨k, hk⟩
      have hk' : (k : ℝ) = -((∑ i : Fin K₀.n, w i * h_K i) - c₁) := by
        have hk0 : (k : ℝ) = -(∑ i : Fin K₀.n, w i * h_K i) + c₁ := by simpa using hk
        linarith
      have hAbs_lt : |(∑ i : Fin K₀.n, w i * h_K i) - c₁| < 1 / 2 := by linarith
      have hk_gt : (-1 : ℤ) < k := by
        exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by rw [hk']; linarith [abs_lt.mp hAbs_lt])
      have hk_lt : k < (1 : ℤ) := by
        exact_mod_cast (show (k : ℝ) < (1 : ℝ) by rw [hk']; linarith [abs_lt.mp hAbs_lt])
      have hk0 : k = 0 := by omega
      have hDiff0 : ∑ i ∈ zhTetFinset t, w i * (h_K i - c₁) = 0 := by
        rw [← hSum_sub]
        subst hk0; simp at hk'; linarith
      have hSplit_sdiff : (∑ i ∈ zhTetFinset t, w i * (h_K i - c₁)) =
          ∑ i ∈ zhTetFinset t \ X₀_init, w i * (h_K i - c₁) := by
        symm
        refine Finset.sum_subset Finset.sdiff_subset (fun i hi_t hi_not => ?_)
        have hi_X0 : i ∈ X₀_init := by
          by_contra hni
          exact hi_not (Finset.mem_sdiff.mpr ⟨hi_t, hni⟩)
        rw [hhK_on_X0 i hi_X0, sub_self, mul_zero]
      rw [hSplit_sdiff] at hDiff0
      have hw_zero_outside : ∀ v ∈ zhTetFinset t \ X₀_init, w v = 0 := by
        rcases hhK_pure with hAllLt | hAllGt
        · intro v hv
          by_contra hw_ne
          have hw_pos : 0 < w v := lt_of_le_of_ne (hw_t.1 v) (Ne.symm hw_ne)
          have hterm_neg : w v * (h_K v - c₁) < 0 :=
            mul_neg_of_pos_of_neg hw_pos (sub_neg.mpr (hAllLt v hv))
          have hRest_nonpos : ∀ u ∈ zhTetFinset t \ X₀_init, w u * (h_K u - c₁) ≤ 0 := fun u hu =>
            mul_nonpos_of_nonneg_of_nonpos (hw_t.1 u) (sub_nonpos.mpr (hAllLt u hu).le)
          have hSum_lt : (∑ u ∈ zhTetFinset t \ X₀_init, w u * (h_K u - c₁)) < 0 := by
            rw [← Finset.add_sum_erase _ _ hv]
            have her : (∑ u ∈ (zhTetFinset t \ X₀_init).erase v, w u * (h_K u - c₁)) ≤ 0 :=
              Finset.sum_nonpos (fun u hu => hRest_nonpos u (Finset.mem_of_mem_erase hu))
            linarith
          linarith
        · intro v hv
          by_contra hw_ne
          have hw_pos : 0 < w v := lt_of_le_of_ne (hw_t.1 v) (Ne.symm hw_ne)
          have hterm_pos : 0 < w v * (h_K v - c₁) :=
            mul_pos hw_pos (sub_pos.mpr (hAllGt v hv))
          have hRest_nonneg : ∀ u ∈ zhTetFinset t \ X₀_init, 0 ≤ w u * (h_K u - c₁) := fun u hu =>
            mul_nonneg (hw_t.1 u) (sub_nonneg.mpr (hAllGt u hu).le)
          have hSum_gt : 0 < (∑ u ∈ zhTetFinset t \ X₀_init, w u * (h_K u - c₁)) := by
            rw [← Finset.add_sum_erase _ _ hv]
            have her : 0 ≤ (∑ u ∈ (zhTetFinset t \ X₀_init).erase v, w u * (h_K u - c₁)) :=
              Finset.sum_nonneg (fun u hu => hRest_nonneg u (Finset.mem_of_mem_erase hu))
            linarith
          linarith
      let A := zhTetFinset t ∩ X₀_init
      have hw_A : w ∈ simplexCarrier K₀.n A := by
        refine ⟨hw_t.1, hw_t.2.1, fun i hi_not => ?_⟩
        by_cases hi_t : i ∈ zhTetFinset t
        · have hi_notX : i ∉ X₀_init := fun hX => hi_not (Finset.mem_inter.mpr ⟨hi_t, hX⟩)
          exact hw_zero_outside i (Finset.mem_sdiff.mpr ⟨hi_t, hi_notX⟩)
        · exact hw_t.2.2 i hi_t
      have hA_nonemp : A.Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        have hsum1 := hw_A.2.1
        have hsum0 : (∑ i : Fin K₀.n, w i) = 0 :=
          Finset.sum_eq_zero (fun i _ => hw_A.2.2 i (by simp [hEmp]))
        linarith
      have hA_card_pos : 1 ≤ A.card := Finset.card_pos.mpr hA_nonemp
      have hA_card_le3 : A.card ≤ 3 := by
        have ht_card4 : (zhTetFinset t).card = 4 := hFC1_K0.2.2.1 t ht_K0
        have hA_le4 : A.card ≤ 4 := ht_card4 ▸ Finset.card_le_card Finset.inter_subset_left
        by_contra hgt3
        have hA_eq4 : A.card = 4 := by omega
        have hA_eq_t : A = zhTetFinset t :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        apply hNoAllX0 t ht_K0
        rw [← hA_eq_t]
        exact Finset.inter_subset_right
      have hSub_surf : ∀ (f : Finset (Fin K₀.n)),
          f ∈ fc1SurfTris K₀ X₀_init → A ⊆ f →
          w ∈ surf2Carrier K₀.n (fc1SurfTris K₀ X₀_init) := by
        intro f hf hAf
        exact ⟨f, hf, hw_A.1, hw_A.2.1, fun i hi => hw_A.2.2 i (fun hiA => hi (hAf hiA))⟩
      by_cases hc1 : A.card = 1
      · rcases Finset.card_eq_one.mp hc1 with ⟨v₀, hv₀_eq⟩
        have hv₀_X0 : v₀ ∈ X₀_init := by
          have hv₀_A : v₀ ∈ A := by rw [hv₀_eq]; simp
          exact (Finset.mem_inter.mp hv₀_A).2
        rw [← hSurfVerts_eq] at hv₀_X0
        rcases (Finset.mem_filter.mp hv₀_X0).2 with ⟨f, hf, hv₀_f⟩
        exact hSub_surf f hf (by rw [hv₀_eq]; exact Finset.singleton_subset_iff.mpr hv₀_f)
      · by_cases hc2 : A.card = 2
        · have hA_edge : A ∈ surf2Edges K₀.n (fc1SurfTris K₀ X₀_init) :=
            hChord_X0 A hc2 Finset.inter_subset_right ⟨t, ht_K0, Finset.inter_subset_left⟩
          rcases (Finset.mem_filter.mp hA_edge).2.2 with ⟨f, hf, hAf⟩
          exact hSub_surf f hf hAf
        · have hc3 : A.card = 3 := by omega
          have hA_tri : A ∈ fc1SurfTris K₀ X₀_init := by
            unfold fc1SurfTris
            rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq]
            exact ⟨⟨Finset.inter_subset_right, hc3⟩, t, ht_K0, Finset.inter_subset_left⟩
          exact hSub_surf A hA_tri Finset.Subset.rfl
    · rintro ⟨f, hf, hw_f⟩
      have hf_filt := hf
      unfold fc1SurfTris at hf_filt
      rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq] at hf_filt
      rcases hf_filt with ⟨⟨hf_sub, hf_card⟩, ⟨t, ht, hf_t⟩⟩
      change t ∈ fc1tIterTets m M₁_ext.tets e_fn at ht
      rw [hIter_flatMap] at ht
      rcases List.mem_flatMap.mp ht with ⟨t₁, ht₁, ht_loc⟩
      rcases Finset.card_pos.mp (show 0 < f.card by omega) with ⟨v₀, hv₀⟩
      have hAct : ∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₁ :=
        hParent_active_of_X0 t₁ t ht₁ ht_loc ⟨v₀, Finset.mem_inter.mpr ⟨hf_t hv₀, hf_sub hv₀⟩⟩
      obtain ⟨_, hhK_ψ, _⟩ := hhK_active_tet t₁ t ht₁ hAct ht_loc
      have hw_t : w ∈ zhSimplexCarrier K₀.n (zhTetFinset t) :=
        ⟨hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (hf_t hif))⟩
      rw [hhK_ψ w hw_t]
      have hSum_c1 : (∑ i : Fin K₀.n, w i * h_K i) = c₁ := by
        calc ∑ i : Fin K₀.n, w i * h_K i
          _ = ∑ i ∈ f, w i * h_K i := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
              rw [hw_f.2.2 i hi, zero_mul]
          _ = ∑ i ∈ f, w i * c₁ :=
              Finset.sum_congr rfl (fun i hi => by rw [hhK_on_X0 i (hf_sub hi)])
          _ = (∑ i ∈ f, w i) * c₁ := (Finset.sum_mul _ _ _).symm
          _ = (∑ i : Fin K₀.n, w i) * c₁ := by
              congr 1
              exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw_f.2.2 i hi)
          _ = c₁ := by rw [hw_f.2.1, one_mul]
      rw [hSum_c1]

  
  refine ⟨K₀, ι_K₀, T_K0_m, T_K0_p, S_mid_0, v_r2_0, v_r3_0, c₁, X₀_init, ψ_init, y₂_init,
    hX1_sub, ?_⟩
  unfold IsCut2ProperSlice
  refine ⟨hr2_lo, hr23, hr3_hi, hc1_lo, hc1_hi, hFC1_K0, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hSurfVerts_eq, hLevelSet_iff, hNoAllX0, hChord_X0, hBdryVert_iff, hBdryEdge_iff,
    ?_, ?_, ?_⟩

  
  · rw [← hImg_πinv_carr]
    exact hConn_M1.image π_tot_inv hCont_πinv.continuousOn

  
  · intro w₁ hw₁ w₂ hw₂ heq
    exact hInj_π hw₁ hw₂ (hInj_ι1 (hMaps_π hw₁) (hMaps_π hw₂) heq)

  
  · change (ι₁_ext ∘ π_tot) '' K₀.carrier = ι₁_ext '' M₁_ext.carrier
    rw [Set.image_comp, hImg_π_carr]

  
  · exact hClosed_K0.inter (hClosed_Tm.preimage hCont_π)

  
  · exact hClosed_K0.inter (hClosed_Tp.preimage hCont_π)

  
  · exact hClosed_K0.inter (hClosed_Smid.preimage hCont_π)

  
  · rw [Set.disjoint_left]
    intro w hwm hwp
    exact Set.disjoint_left.mp hDisj_Tm_Tp hwm.2 hwp.2

  
  · rw [Set.disjoint_left]
    intro w hwm hws
    exact Set.disjoint_left.mp hDisj_Tm_Smid hwm.2 hws.2

  
  · rw [Set.disjoint_left]
    intro w hwp hws
    exact Set.disjoint_left.mp hDisj_Tp_Smid hwp.2 hws.2

  
  · ext w; constructor
    · intro hw_b
      have hw_c : w ∈ K₀.carrier := hBdry_sub_K0 hw_b
      have hπ_b : π_tot w ∈ M₁_ext.bdryCarrier := (hBdry_π w hw_c).mpr hw_b
      rw [hBdry_M1] at hπ_b
      rcases hπ_b with (hm | hp) | hs
      · exact Or.inl (Or.inl ⟨hw_c, hm⟩)
      · exact Or.inl (Or.inr ⟨hw_c, hp⟩)
      · exact Or.inr ⟨hw_c, hs⟩
    · intro hw_u
      rcases hw_u with (⟨hw_c, hm⟩ | ⟨hw_c, hp⟩) | ⟨hw_c, hs⟩
      · exact (hBdry_π w hw_c).mp (by rw [hBdry_M1]; exact Or.inl (Or.inl hm))
      · exact (hBdry_π w hw_c).mp (by rw [hBdry_M1]; exact Or.inl (Or.inr hp))
      · exact (hBdry_π w hw_c).mp (by rw [hBdry_M1]; exact Or.inr hs)

  
  · ext y; constructor
    · rintro ⟨w, ⟨_, hwm⟩, rfl⟩
      exact ⟨π_tot w, hwm, rfl⟩
    · rintro ⟨z, hzm, rfl⟩
      exact ⟨π_tot_inv z, ⟨hMaps_πinv (hTm_sub hzm), by rw [Set.mem_preimage, hRight_π z]; exact hzm⟩,
        by dsimp only [ι_K₀, LinearMap.comp_apply]; rw [hRight_π z]⟩

  
  · ext y; constructor
    · rintro ⟨w, ⟨_, hwp⟩, rfl⟩
      exact ⟨π_tot w, hwp, rfl⟩
    · rintro ⟨z, hzp, rfl⟩
      exact ⟨π_tot_inv z, ⟨hMaps_πinv (hTp_sub hzp), by rw [Set.mem_preimage, hRight_π z]; exact hzp⟩,
        by dsimp only [ι_K₀, LinearMap.comp_apply]; rw [hRight_π z]⟩

  
  · refine ⟨hCast0_inj.comp hShell_M1.1, hCast0_inj.comp hShell_M1.2.1,
      fun i j h => hShell_M1.2.2.1 i j (hCast0_inj h),
      fun j => by
        dsimp only [ι_K₀, LinearMap.comp_apply, v_r2_0]
        rw [hπ_single_cast0, hShell_M1.2.2.2.1 j],
      fun j => by
        dsimp only [ι_K₀, LinearMap.comp_apply, v_r3_0]
        rw [hπ_single_cast0, hShell_M1.2.2.2.2.1 j],
      ?_, hPat_in_K0, ?_⟩
    · ext w; constructor
      · rintro ⟨hw_c, hws⟩
        rw [Set.mem_preimage, hShell_M1.2.2.2.2.2.1] at hws
        rcases Set.mem_iUnion.mp hws with ⟨i, hz_i⟩
        have hImg_eq : ((Finset.univ.erase i).image v_r2₁).image (@fc1tCast0 M₁_ext.n m) =
            (Finset.univ.erase i).image v_r2_0 := by
          rw [Finset.image_image]; rfl
        have hw0_face : push0 (π_tot w) ∈ zhSimplexCarrier K₀.n ((Finset.univ.erase i).image v_r2_0) := by
          rw [← hImg_eq]
          exact hPush0_simp _ _ hz_i
        have hw0_carr : push0 (π_tot w) ∈ K₀.carrier := hFace_in_K0 i hw0_face
        have hw_eq : w = push0 (π_tot w) := hInj_π hw_c hw0_carr (hπ_push0 (π_tot w)).symm
        rw [hw_eq]
        exact Set.mem_iUnion.mpr ⟨i, hw0_face⟩
      · intro hw_u
        rcases Set.mem_iUnion.mp hw_u with ⟨i, hw_face⟩
        have hw_c : w ∈ K₀.carrier := hFace_in_K0 i hw_face
        have hImg_eq : ((Finset.univ.erase i).image v_r2₁).image (@fc1tCast0 M₁_ext.n m) =
            (Finset.univ.erase i).image v_r2_0 := by
          rw [Finset.image_image]; rfl
        rw [← hImg_eq] at hw_face
        refine ⟨hw_c, ?_⟩
        rw [Set.mem_preimage, hShell_M1.2.2.2.2.2.1]
        exact Set.mem_iUnion.mpr ⟨i, hπ_image_simp _ w hw_face⟩
    · intro τ hτ ⟨j, hj_mem⟩
      change τ ∈ fc1tIterTets m M₁_ext.tets e_fn at hτ
      rw [hIter_flatMap] at hτ
      rcases List.mem_flatMap.mp hτ with ⟨t₁, ht₁, hτ_loc⟩
      have hj_t1 : v_r2₁ j ∈ zhTetFinset t₁ :=
        hIter_cast0_mem m e_fn t₁ τ (v_r2₁ j) hτ_loc hj_mem
      obtain ⟨pat, hpat, ht1_eq⟩ := hShell_M1.2.2.2.2.2.2.2 t₁ ht₁ ⟨j, hj_t1⟩
      subst ht1_eq
      rw [hIter_inactive m e_fn _ (hPat_inact pat hpat), List.mem_singleton] at hτ_loc
      refine ⟨pat, hpat, ?_⟩
      rw [hτ_loc]
      dsimp only [fc1iMapTet4, v_r2_0, v_r3_0]
      ext <;> split_ifs <;> rfl

  
  · intro t ht
    change t ∈ fc1tIterTets m M₁_ext.tets e_fn at ht
    rw [hIter_flatMap] at ht
    rcases List.mem_flatMap.mp ht with ⟨t₁, ht₁, ht_loc⟩
    refine ⟨t₁, ht₁, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨π_tot w, hParent_π t₁ t ht_loc ⟨w, hw, rfl⟩, rfl⟩

  
  · refine ⟨α_safe, hr3_α, hα_hi, hDisj_X1_α, ?_⟩
    intro t ht hne
    change t ∈ fc1tIterTets m M₁_ext.tets e_fn at ht
    rw [hIter_flatMap] at ht
    rcases List.mem_flatMap.mp ht with ⟨t₁, ht₁, ht_loc⟩
    have hAct : ∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₁ :=
      hParent_active_of_X0 t₁ t ht₁ ht_loc hne
    have hDisj_t1 := (hAct_M1 t₁ ht₁ hAct).2.2.2
    refine Disjoint.mono_left ?_ hDisj_t1
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨π_tot w, hParent_π t₁ t ht_loc ⟨w, hw, rfl⟩, rfl⟩

  
  · exact (continuous_fst.comp continuous_snd).comp_continuousOn (hCont_φ1.comp hCont_π.continuousOn hMaps_π)

  
  · exact (continuous_snd.comp continuous_snd).comp_continuousOn (hCont_φ1.comp hCont_π.continuousOn hMaps_π)

  
  · intro w hw w₁ hw₁ heq
    have hπw : π_tot w = w₁ := hInj_ι1 (hMaps_π hw) hw₁ heq
    dsimp only [y₂_init]
    rw [hπw]

  
  · refine ⟨fun sw => ψ_init sw.2, ?_, ?_, ?_, ?_⟩
    · have hCont_ψ : ContinuousOn ψ_init K₀.carrier :=
        (continuous_fst.comp continuous_snd).comp_continuousOn (hCont_φ1.comp hCont_π.continuousOn hMaps_π)
      exact hCont_ψ.comp continuous_snd.continuousOn (fun sw hsw => hsw.2)
    · intro w hw w₁ hw₁ heq
      have hπw : π_tot w = w₁ := hInj_ι1 (hMaps_π hw) hw₁ heq
      dsimp only [ψ_init]
      rw [hπw]
    · intro w _; rfl
    · intro s _ w _; rfl

  
  · intro w hwm
    have hTm := hφ1_Tm (π_tot w) hwm.2
    dsimp only [ψ_init, y₂_init, ι_K₀, LinearMap.comp_apply]
    have hPair : (φ₁ (π_tot w)).2 = ((φ₁ (π_tot w)).2.1, (φ₁ (π_tot w)).2.2) := rfl
    rw [← hPair, ← hTm.1]
    exact hTm.2

  
  · intro w hwp
    have hTp := hφ1_Tp (π_tot w) hwp.2
    dsimp only [ψ_init, y₂_init, ι_K₀, LinearMap.comp_apply]
    have hPair : (φ₁ (π_tot w)).2 = ((φ₁ (π_tot w)).2.1, (φ₁ (π_tot w)).2.2) := rfl
    rw [← hPair, ← hTp.1]
    exact hTp.2

  
  · intro w hw hImg_r3
    have hφ0 := hφ1_r3 (π_tot w) (hMaps_π hw) hImg_r3
    dsimp only [ψ_init]
    rw [hφ0]; rfl

  
  · intro t ht
    have ht_K0 : t ∈ K₀.tets := ht
    change t ∈ fc1tIterTets m M₁_ext.tets e_fn at ht
    rw [hIter_flatMap] at ht
    rcases List.mem_flatMap.mp ht with ⟨t₁, ht₁, ht_loc⟩
    obtain ⟨A_t1, hA_diam, hA_eq⟩ := hAff_M1 t₁ ht₁
    let E_K_lin : R3 →ₗ[ℝ] (Fin K₀.n → ℝ) :=
      { toFun := fun u =>
          (-u 0 - u 1 - u 2) • Pi.single t.1 (1 : ℝ) +
          u 0 • Pi.single t.2.1 (1 : ℝ) +
          u 1 • Pi.single t.2.2.1 (1 : ℝ) +
          u 2 • Pi.single t.2.2.2 (1 : ℝ)
        map_add' := fun x y => by
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, smul_eq_mul]
          ring
        map_smul' := fun c x => by
          ext i
          simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.add_apply]
          ring }
    let E_K : R3 →ᵃ[ℝ] (Fin K₀.n → ℝ) :=
      E_K_lin.toAffineMap + AffineMap.const ℝ R3 (Pi.single t.1 (1 : ℝ) : Fin K₀.n → ℝ)
    have hEK_eq : ∀ u : R3, E_K u = zhStdTetEmbed K₀.n t u := by
      intro u; ext i
      change (E_K_lin u + (Pi.single t.1 (1 : ℝ) : Fin K₀.n → ℝ)) i = zhStdTetEmbed K₀.n t u i
      simp only [E_K_lin, LinearMap.coe_mk, AddHom.coe_mk, zhStdTetEmbed, zhTetBaryComb,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hEK_mem : ∀ u ∈ stdTetSet3, zhStdTetEmbed K₀.n t u ∈ zhSimplexCarrier K₀.n (zhTetFinset t) := by
      intro u hu
      simp only [stdTetSet3, Set.mem_setOf_eq] at hu
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [zhStdTetEmbed, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        have h0 : 0 ≤ (Pi.single (M := fun _ : Fin K₀.n => ℝ) t.1 (1 : ℝ)) i := by
          by_cases h : i = t.1
          · subst h; simp
          · rw [Pi.single_eq_of_ne h]
        have h1 : 0 ≤ (Pi.single (M := fun _ : Fin K₀.n => ℝ) t.2.1 (1 : ℝ)) i := by
          by_cases h : i = t.2.1
          · subst h; simp
          · rw [Pi.single_eq_of_ne h]
        have h2 : 0 ≤ (Pi.single (M := fun _ : Fin K₀.n => ℝ) t.2.2.1 (1 : ℝ)) i := by
          by_cases h : i = t.2.2.1
          · subst h; simp
          · rw [Pi.single_eq_of_ne h]
        have h3 : 0 ≤ (Pi.single (M := fun _ : Fin K₀.n => ℝ) t.2.2.2 (1 : ℝ)) i := by
          by_cases h : i = t.2.2.2
          · subst h; simp
          · rw [Pi.single_eq_of_ne h]
        nlinarith
      · have hsum1 : ∀ v : Fin K₀.n, (∑ x : Fin K₀.n, (Pi.single v (1 : ℝ) : Fin K₀.n → ℝ) x) = 1 :=
          fun _ => by simp
        simp only [zhStdTetEmbed, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1]
        ring
      · intro i hi
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [zhStdTetEmbed, zhTetBaryComb, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
    have ht1_card4 : (zhTetFinset t₁).card = 4 := hFC1_M1.2.2.1 t₁ ht₁
    have hDist_t1 :
        t₁.1 ≠ t₁.2.1 ∧ t₁.1 ≠ t₁.2.2.1 ∧ t₁.1 ≠ t₁.2.2.2 ∧
        t₁.2.1 ≠ t₁.2.2.1 ∧ t₁.2.1 ≠ t₁.2.2.2 ∧ t₁.2.2.1 ≠ t₁.2.2.2 := by
      have hne_of_sub : ∀ (s : Finset (Fin M₁_ext.n)), zhTetFinset t₁ ⊆ s → s.card ≤ 3 → False := by
        intro s hsub hs3
        have hle := Finset.card_le_card hsub
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; exact hne_of_sub {t₁.2.1, t₁.2.2.1, t₁.2.2.2}
          (by intro x hx; simp [zhTetFinset, h] at hx; simp [hx]) Finset.card_le_three
      · intro h; exact hne_of_sub {t₁.2.1, t₁.2.2.1, t₁.2.2.2}
          (by intro x hx; simp [zhTetFinset, h] at hx; simp [hx]) Finset.card_le_three
      · intro h; exact hne_of_sub {t₁.2.1, t₁.2.2.1, t₁.2.2.2}
          (by intro x hx; simp [zhTetFinset, h] at hx; simp [hx]) Finset.card_le_three
      · intro h; exact hne_of_sub {t₁.1, t₁.2.2.1, t₁.2.2.2}
          (by intro x hx; simp [zhTetFinset, h] at hx; simp [hx]) Finset.card_le_three
      · intro h; exact hne_of_sub {t₁.1, t₁.2.2.1, t₁.2.2.2}
          (by intro x hx; simp [zhTetFinset, h] at hx; simp [hx]) Finset.card_le_three
      · intro h; exact hne_of_sub {t₁.1, t₁.2.1, t₁.2.2.2}
          (by intro x hx; simp [zhTetFinset, h] at hx; simp [hx]) Finset.card_le_three
    have hReadout : ∀ z ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t₁),
        fc1sbTetCoordProj t₁ z ∈ stdTetSet3 ∧
        zhStdTetEmbed M₁_ext.n t₁ (fc1sbTetCoordProj t₁ z) = z := by
      intro z hz
      have hSum4 : z t₁.1 + z t₁.2.1 + z t₁.2.2.1 + z t₁.2.2.2 = 1 := by
        have hsub : (∑ i : Fin M₁_ext.n, z i) = ∑ i ∈ zhTetFinset t₁, z i := by
          symm
          exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz.2.2 i hi)
        have hs1 := hz.2.1
        rw [hsub] at hs1
        unfold zhTetFinset at hs1
        rw [Finset.sum_insert (by simp [hDist_t1.1, hDist_t1.2.1, hDist_t1.2.2.1]),
            Finset.sum_insert (by simp [hDist_t1.2.2.2.1, hDist_t1.2.2.2.2.1]),
            Finset.sum_insert (by simp [hDist_t1.2.2.2.2.2]),
            Finset.sum_singleton] at hs1
        linarith
      refine ⟨?_, ?_⟩
      · simp only [fc1sbTetCoordProj, LinearMap.coe_mk, AddHom.coe_mk, stdTetSet3,
          Set.mem_setOf_eq, BraidClosure.mkR3]
        have h0 := hz.1 t₁.1
        have h1 := hz.1 t₁.2.1
        have h2 := hz.1 t₁.2.2.1
        have h3 := hz.1 t₁.2.2.2
        norm_num
        exact ⟨h1, h2, h3, by linarith⟩
      · ext i
        simp only [zhStdTetEmbed, zhTetBaryComb, fc1sbTetCoordProj, LinearMap.coe_mk,
          AddHom.coe_mk, BraidClosure.mkR3, WithLp.ofLp_toLp, Fin.isValue,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        norm_num
        by_cases hi0 : i = t₁.1
        · subst hi0
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hDist_t1.1,
              Pi.single_eq_of_ne hDist_t1.2.1, Pi.single_eq_of_ne hDist_t1.2.2.1]
          linarith
        · by_cases hi1 : i = t₁.2.1
          · subst hi1
            rw [Pi.single_eq_of_ne (Ne.symm hDist_t1.1), Pi.single_eq_same,
                Pi.single_eq_of_ne hDist_t1.2.2.2.1, Pi.single_eq_of_ne hDist_t1.2.2.2.2.1]
            ring
          · by_cases hi2 : i = t₁.2.2.1
            · subst hi2
              rw [Pi.single_eq_of_ne (Ne.symm hDist_t1.2.1),
                  Pi.single_eq_of_ne (Ne.symm hDist_t1.2.2.2.1),
                  Pi.single_eq_same, Pi.single_eq_of_ne hDist_t1.2.2.2.2.2]
              ring
            · by_cases hi3 : i = t₁.2.2.2
              · subst hi3
                rw [Pi.single_eq_of_ne (Ne.symm hDist_t1.2.2.1),
                    Pi.single_eq_of_ne (Ne.symm hDist_t1.2.2.2.2.1),
                    Pi.single_eq_of_ne (Ne.symm hDist_t1.2.2.2.2.2), Pi.single_eq_same]
                ring
              · have hi_not : i ∉ zhTetFinset t₁ := by simp [zhTetFinset, hi0, hi1, hi2, hi3]
                rw [hz.2.2 i hi_not, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                    Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
                ring
    let proj1_lin : R3 →ₗ[ℝ] ℝ :=
      { toFun := fun y => y 1
        map_add' := fun x y => by simp
        map_smul' := fun c x => by simp }
    let proj2_lin : R3 →ₗ[ℝ] ℝ :=
      { toFun := fun y => y 2
        map_add' := fun x y => by simp
        map_smul' := fun c x => by simp }
    let G_aff : R3 →ᵃ[ℝ] R3 :=
      (fc1sbTetCoordProj t₁).toAffineMap.comp (π_tot.toAffineMap.comp E_K)
    let B_aff : R3 →ᵃ[ℝ] R3 := A_t1.comp G_aff
    let ℓ_t : R3 →ᵃ[ℝ] ℝ := proj1_lin.toAffineMap.comp B_aff
    let m_t : R3 →ᵃ[ℝ] ℝ := proj2_lin.toAffineMap.comp B_aff
    have hG_mem : ∀ u ∈ stdTetSet3,
        G_aff u ∈ stdTetSet3 ∧ zhStdTetEmbed M₁_ext.n t₁ (G_aff u) = π_tot (zhStdTetEmbed K₀.n t u) := by
      intro u hu
      have hz_u : π_tot (zhStdTetEmbed K₀.n t u) ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t₁) :=
        hParent_π t₁ t ht_loc ⟨zhStdTetEmbed K₀.n t u, hEK_mem u hu, rfl⟩
      have hGu_eq : G_aff u = fc1sbTetCoordProj t₁ (π_tot (zhStdTetEmbed K₀.n t u)) := by
        simp [G_aff, hEK_eq u]
      rw [hGu_eq]
      exact hReadout _ hz_u
    refine ⟨ℓ_t, m_t, ?_, ?_⟩
    · intro u hu v hv
      have hu' := (hG_mem u hu).1
      have hv' := (hG_mem v hv).1
      have hnorm : ‖A_t1 (G_aff u) - A_t1 (G_aff v)‖ < 1 / 16 := hA_diam (G_aff u) hu' (G_aff v) hv'
      have h1 : |ℓ_t u - ℓ_t v| ≤ ‖A_t1 (G_aff u) - A_t1 (G_aff v)‖ := by
        change |(A_t1 (G_aff u)).ofLp 1 - (A_t1 (G_aff v)).ofLp 1| ≤ ‖A_t1 (G_aff u) - A_t1 (G_aff v)‖
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (A_t1 (G_aff u) - A_t1 (G_aff v)) 1
      have h2 : |m_t u - m_t v| ≤ ‖A_t1 (G_aff u) - A_t1 (G_aff v)‖ := by
        change |(A_t1 (G_aff u)).ofLp 2 - (A_t1 (G_aff v)).ofLp 2| ≤ ‖A_t1 (G_aff u) - A_t1 (G_aff v)‖
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (A_t1 (G_aff u) - A_t1 (G_aff v)) 2
      exact ⟨by linarith, by linarith⟩
    · intro u hu
      obtain ⟨hu', hEmbed_u⟩ := hG_mem u hu
      have hφ_u := hA_eq (G_aff u) hu'
      dsimp only at hφ_u
      rw [hEmbed_u] at hφ_u
      dsimp only [ψ_init, y₂_init]
      rw [hφ_u]
      exact ⟨rfl, rfl⟩

  
  · intro γ hCont_γ hLoop_γ hMaps_γ hNull_torus
    have hNull1 : IsZHNullhomotopicLoopIn M₁_ext.carrier (fun s => π_tot (γ s)) :=
      hLoop_M1 (fun s => π_tot (γ s))
        (hCont_π.comp_continuousOn hCont_γ)
        (congrArg π_tot hLoop_γ)
        (fun s hs => hMaps_π (hMaps_γ hs))
        hNull_torus
    rcases hNull1 with ⟨H₁, p₁, hp₁, hCont_H₁, hMem_H₁, hPer_H₁, hEnds_H₁⟩
    refine ⟨fun st => π_tot_inv (H₁ st), π_tot_inv p₁, hMaps_πinv hp₁,
      hCont_πinv.comp_continuousOn hCont_H₁,
      fun s hs t ht => hMaps_πinv (hMem_H₁ s hs t ht),
      fun s hs => congrArg π_tot_inv (hPer_H₁ s hs),
      fun t ht => ⟨?_, congrArg π_tot_inv (hEnds_H₁ t ht).2⟩⟩
    calc π_tot_inv (H₁ (0, t)) = π_tot_inv (π_tot (γ t)) := congrArg π_tot_inv (hEnds_H₁ t ht).1
      _ = γ t := hLeft_π (γ t) (hMaps_γ ht)

  
  · intro w hw_bdry
    rcases hw_bdry with ⟨e, he_bdry, hw_e⟩
    have he_edge : e ∈ surf2Edges K₀.n (fc1SurfTris K₀ X₀_init) :=
      (Finset.mem_filter.mp he_bdry).1
    have he_card : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
    rcases (Finset.mem_filter.mp he_edge).2.2 with ⟨f, hf_surf, he_f⟩
    have he_sub_X0 : e ⊆ X₀_init := by
      intro v hv
      rw [← hSurfVerts_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, f, hf_surf, he_f hv⟩
    obtain ⟨f_b, hfb_bdry, he_fb⟩ := (hBdryEdge_iff e he_card he_sub_X0).mpr he_bdry
    have hw_bK : w ∈ K₀.bdryCarrier :=
      ⟨f_b, hfb_bdry, hw_e.1, hw_e.2.1, fun i hi => hw_e.2.2 i (fun hie => hi (he_fb hie))⟩
    have hw_c : w ∈ K₀.carrier := hBdry_sub_K0 hw_bK
    have hw_surf : w ∈ surf2Carrier K₀.n (fc1SurfTris K₀ X₀_init) :=
      ⟨f, hf_surf, hw_e.1, hw_e.2.1, fun i hi => hw_e.2.2 i (fun hie => hi (he_f hie))⟩
    have hψ_c1 : ψ_init w = QuotientAddGroup.mk c₁ := (hLevelSet_iff w hw_c).mpr hw_surf
    have hπ_b : π_tot w ∈ M₁_ext.bdryCarrier := (hBdry_π w hw_c).mpr hw_bK
    rw [hBdry_M1] at hπ_b
    rcases hπ_b with (hm | hp) | hs
    · exact Or.inl ⟨hw_c, hm⟩
    · exact Or.inr ⟨hw_c, hp⟩
    · exfalso
      have hImg_r3 : ι₁_ext (π_tot w) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ :=
        hSmid_img_r3 (π_tot w) hs
      have hφ0 := hφ1_r3 (π_tot w) (hMaps_π hw_c) hImg_r3
      have hψ0 : ψ_init w = 0 := by dsimp only [ψ_init]; rw [hφ0]; rfl
      have hmk0 : (QuotientAddGroup.mk c₁ : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (0 : ℝ) := by
        rw [← hψ_c1, hψ0]; rfl
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hmk0
      rcases hmk0 with ⟨k, hk⟩
      have hk' : (k : ℝ) = -c₁ := by simpa using hk
      have hk_gt : (-1 : ℤ) < k := by
        exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith)
      have hk_lt : k < (0 : ℤ) := by
        exact_mod_cast (show (k : ℝ) < (0 : ℝ) by linarith)
      omega

  
  · refine ⟨h_K, hhK_on_X0, ?_, ?_⟩
    · intro t ht hne
      change t ∈ fc1tIterTets m M₁_ext.tets e_fn at ht
      rw [hIter_flatMap] at ht
      rcases List.mem_flatMap.mp ht with ⟨t₁, ht₁, ht_loc⟩
      have hAct : ∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₁ :=
        hParent_active_of_X0 t₁ t ht₁ ht_loc hne
      exact hhK_active_tet t₁ t ht₁ hAct ht_loc
    · intro f hf
      refine ⟨hSurfTri_notBdry f hf, ?_⟩
      obtain ⟨t₁, ht₁, hNorm⟩ := (hSurfTris_iff f).mp hf
      have hs2_all := fc1t_single_tet_bisect_normal_tri_and_flanking M₁_ext.n m σ₀ e_fn t₁
        hσ0_pm he_inj he_valid_s2
      have hAct : ∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₁ := by
        by_contra hInact
        push_neg at hInact
        exact (hs2_all.1 hInact).2 f hNorm
      have hs2 := hs2_all.2 (hFC1_M1.2.2.1 t₁ ht₁) hAct (hAct_M1 t₁ ht₁ hAct).1
      obtain ⟨⟨τ_neg, hτ_neg_loc, hf_neg, hσ_neg⟩, ⟨τ_pos, hτ_pos_loc, hf_pos, hσ_pos⟩⟩ :=
        hs2.2.2.2 f hNorm
      have hf_sub_X0 : f ⊆ X₀_init := by
        unfold fc1SurfTris at hf
        rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard] at hf
        exact hf.1.1
      have hτ_neg_mem : τ_neg ∈ K₀.tets := by
        change τ_neg ∈ fc1tIterTets m M₁_ext.tets e_fn
        rw [hIter_flatMap]
        exact List.mem_flatMap.mpr ⟨t₁, ht₁, hτ_neg_loc⟩
      have hτ_pos_mem : τ_pos ∈ K₀.tets := by
        change τ_pos ∈ fc1tIterTets m M₁_ext.tets e_fn
        rw [hIter_flatMap]
        exact List.mem_flatMap.mpr ⟨t₁, ht₁, hτ_pos_loc⟩
      refine ⟨⟨τ_neg, hτ_neg_mem, hf_neg, ?_⟩, ⟨τ_pos, hτ_pos_mem, hf_pos, ?_⟩⟩
      · intro v hv_sdiff
        have hv_not : v ∉ X₀_init := by
          intro hv_X0
          have hs := hσ_neg v hv_sdiff
          have hv_ge : M₁_ext.n ≤ v.val := (Finset.mem_filter.mp hv_X0).2
          dsimp only [fc1tSideSign] at hs
          rw [dif_neg (by omega)] at hs
          omega
        exact (hhK_sign_iff v hv_not).1.mp (hσ_neg v hv_sdiff)
      · intro v hv_sdiff
        have hv_not : v ∉ X₀_init := by
          intro hv_X0
          have hs := hσ_pos v hv_sdiff
          have hv_ge : M₁_ext.n ≤ v.val := (Finset.mem_filter.mp hv_X0).2
          dsimp only [fc1tSideSign] at hs
          rw [dif_neg (by omega)] at hs
          omega
        exact (hhK_sign_iff v hv_not).2.mp (hσ_pos v hv_sdiff)

  
  · exact ⟨hSurfEdge_mult, hSurfLink_spec⟩

