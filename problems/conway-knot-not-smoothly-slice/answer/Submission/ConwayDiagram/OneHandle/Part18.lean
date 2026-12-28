import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part17

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem sd2_barycentric_three_zone_homotopy_inverse : ∀ (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ),
      IsSd2PosetParamAtlas K₀ V_S₀ S₀ sideOfSimp sgn →
      (∀ w₀ ∈ sd2BaryBase K₀ V_S₀,
        ∃ τ ∈ S₀, ∃ e : Finset (Fin K₀.n), ∃ v : Fin K₀.n,
          e ⊆ dTriFinset τ ∧ e.card = 2 ∧ v ∈ e ∧
          w₀ ∈ simplexCarrier (combSd K₀).n (sd2FlagSet K₀ v e (dTriFinset τ))) →
      ∃ (j_bary : (Fin (combSd K₀).n → ℝ) → (Fin (combSd K₀).n → ℝ))
        (H_bary : ℝ × (Fin (combSd K₀).n → ℝ) → (Fin (combSd K₀).n → ℝ)),
        ContinuousOn j_bary (sd2BaryBase K₀ V_S₀) ∧
        Set.MapsTo j_bary (sd2BaryBase K₀ V_S₀) (sd2BarySheet K₀ V_S₀ sideOfSimp sgn) ∧
        ContinuousOn H_bary (Set.Icc (0 : ℝ) 1 ×ˢ sd2BarySheet K₀ V_S₀ sideOfSimp sgn) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn,
          H_bary (s, x) ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn) ∧
        (∀ x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn,
          H_bary (0, x) = x ∧ H_bary (1, x) = j_bary (sd2BaryProj K₀ V_S₀ x)) :=
by
  classical
  
  have hPaste : ∀ {ι α β : Type} [TopologicalSpace α] [TopologicalSpace β]
      (I : Finset ι) (C : ι → Set α) (F_loc : ι → α → β) (dflt : β),
      (∀ i ∈ I, IsClosed (C i)) →
      (∀ i ∈ I, ContinuousOn (F_loc i) (C i)) →
      (∀ i ∈ I, ∀ j ∈ I, ∀ z ∈ C i ∩ C j, F_loc i z = F_loc j z) →
      ∃ F : α → β,
        IsClosed (⋃ i ∈ I, C i) ∧
        ContinuousOn F (⋃ i ∈ I, C i) ∧
        (∀ i ∈ I, ∀ z ∈ C i, F z = F_loc i z) := by
    intro ι α β _ _ I C F_loc dflt
    induction I using Finset.induction_on with
    | empty =>
      intro _ _ _
      refine ⟨fun _ => dflt, ?_, ?_, ?_⟩
      · simp [isClosed_empty]
      · simp [continuousOn_empty]
      · intro i hi
        simp at hi
    | @insert a J ha ih =>
      intro hClosed hCont hAgree
      obtain ⟨F_J, hClosed_J, hCont_J, hEq_J⟩ := ih
        (fun j hj => hClosed j (Finset.mem_insert_of_mem hj))
        (fun j hj => hCont j (Finset.mem_insert_of_mem hj))
        (fun i hi j hj => hAgree i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      let U_J : Set α := ⋃ j ∈ J, C j
      let F : α → β := fun z => if z ∈ C a then F_loc a z else F_J z
      have hUnion : (⋃ i ∈ insert a J, C i) = C a ∪ U_J := by
        ext z
        simp only [U_J, Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
        constructor
        · rintro ⟨i, rfl | hi, hz⟩
          · exact Or.inl hz
          · exact Or.inr ⟨i, hi, hz⟩
        · rintro (hz | ⟨i, hi, hz⟩)
          · exact ⟨a, Or.inl rfl, hz⟩
          · exact ⟨i, Or.inr hi, hz⟩
      have hClosed_a : IsClosed (C a) := hClosed a (Finset.mem_insert_self a J)
      have hCont_a : ContinuousOn (F_loc a) (C a) := hCont a (Finset.mem_insert_self a J)
      have hEqOn_a : Set.EqOn F (F_loc a) (C a) := fun z hz => if_pos hz
      have hEqOn_J : Set.EqOn F F_J U_J := by
        intro z hz
        dsimp only [F]
        by_cases hza : z ∈ C a
        · rw [if_pos hza]
          have hz' : z ∈ ⋃ j ∈ J, C j := hz
          simp only [Set.mem_iUnion] at hz'
          rcases hz' with ⟨j, hj, hzj⟩
          rw [hEq_J j hj z hzj]
          exact hAgree a (Finset.mem_insert_self a J) j (Finset.mem_insert_of_mem hj) z ⟨hza, hzj⟩
        · exact if_neg hza
      refine ⟨F, ?_, ?_, ?_⟩
      · rw [hUnion]
        exact hClosed_a.union hClosed_J
      · rw [hUnion]
        exact (hCont_a.congr hEqOn_a).union_of_isClosed (hCont_J.congr hEqOn_J) hClosed_a hClosed_J
      · intro i hi z hzi
        rcases Finset.mem_insert.mp hi with rfl | hiJ
        · exact hEqOn_a hzi
        · have hzU : z ∈ U_J := Set.mem_biUnion hiJ hzi
          rw [hEqOn_J hzU]
          exact hEq_J i hiJ z hzi

  
  have hIcc_lerp : ∀ {t a b : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      (1 - t) * a + t * b ∈ Set.Icc (0 : ℝ) 1 := by
    rintro t a b ⟨ht0, ht1⟩ ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    exact ⟨by nlinarith, by nlinarith⟩

  have hSq_scale : ∀ {r : ℝ} {p : ℝ × ℝ}, r ∈ Set.Icc (0 : ℝ) 1 →
      p ∈ closedSquare2 1 → (r * p.1, r * p.2) ∈ closedSquare2 1 := by
    rintro r p ⟨hr0, hr1⟩ ⟨hp1, hp2⟩
    rcases abs_le.mp hp1 with ⟨h1a, h1b⟩
    rcases abs_le.mp hp2 with ⟨h2a, h2b⟩
    exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

  have hSq_lerp : ∀ {t : ℝ} {a b : ℝ × ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      a ∈ closedSquare2 1 → b ∈ closedSquare2 1 →
      ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) ∈ closedSquare2 1 := by
    rintro t a b ⟨ht0, ht1⟩ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    rcases abs_le.mp ha1 with ⟨ha1l, ha1r⟩
    rcases abs_le.mp ha2 with ⟨ha2l, ha2r⟩
    rcases abs_le.mp hb1 with ⟨hb1l, hb1r⟩
    rcases abs_le.mp hb2 with ⟨hb2l, hb2r⟩
    exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

  have hIfConst : ∀ {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
      (P : Prop) [Decidable P] (f g : α → β),
      Continuous f → Continuous g → Continuous (fun x => if P then f x else g x) := by
    intro α β _ _ P _ f g hf hg
    by_cases hP : P
    · simpa only [if_pos hP] using hf
    · simpa only [if_neg hP] using hg

  have hDifConst : ∀ {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
      (P : Prop) [Decidable P] (f : P → α → β) (g : ¬ P → α → β),
      (∀ h : P, Continuous (f h)) → (∀ h : ¬ P, Continuous (g h)) →
      Continuous (fun x => if h : P then f h x else g h x) := by
    intro α β _ _ P _ f g hf hg
    by_cases hP : P
    · simpa only [dif_pos hP] using hf hP
    · simpa only [dif_neg hP] using hg hP

  intro K₀ V_S₀ S₀ sideOfSimp sgn hAtlas hBaseCover
  let K₁ := combSd K₀
  let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin

  
  have hCont_proj : Continuous (sd2BaryProj K₀ V_S₀) := by
    unfold sd2BaryProj
    exact continuous_pi fun u =>
      hIfConst _ _ _ (continuous_const.mul (continuous_apply u)) continuous_const

  have hCont_fib : Continuous (sd2BaryFiber K₀ V_S₀) := by
    unfold sd2BaryFiber
    exact continuous_pi fun u =>
      hIfConst _ _ _ continuous_const (continuous_const.mul (continuous_apply u))

  have hCont_wt : ∀ s : Finset (Fin K₀.n), Continuous (sd2SimpWeight K₀ s) := by
    intro s
    unfold sd2SimpWeight
    exact hDifConst _ _ _ (fun _ => continuous_apply _) (fun _ => continuous_const)

  have hClosed_simp : ∀ F : Finset (Fin K₁.n), IsClosed (simplexCarrier K₁.n F) := by
    intro F
    have hEq : simplexCarrier K₁.n F =
        (⋂ i : Fin K₁.n, {w : Fin K₁.n → ℝ | 0 ≤ w i}) ∩
        ({w : Fin K₁.n → ℝ | ∑ i : Fin K₁.n, w i = 1} ∩
         ⋂ i : Fin K₁.n, {w : Fin K₁.n → ℝ | i ∉ F → w i = 0}) := by
      ext w
      simp only [simplexCarrier, Set.mem_inter_iff, Set.mem_iInter]
      rfl
    rw [hEq]
    refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
    refine (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
      continuous_const).inter ?_
    refine isClosed_iInter fun i => ?_
    by_cases hi : i ∈ F
    · have hS : {w : Fin K₁.n → ℝ | i ∉ F → w i = 0} = Set.univ := by
        ext w; simp [hi]
      rw [hS]
      exact isClosed_univ
    · have hS : {w : Fin K₁.n → ℝ | i ∉ F → w i = 0} = {w : Fin K₁.n → ℝ | w i = 0} := by
        ext w; simp [hi]
      rw [hS]
      exact isClosed_eq (continuous_apply i) continuous_const

  have heV_iff : ∀ (u : Fin K₁.n) (s : Finset (Fin K₀.n)) (hs : s ∈ combManSimps K₀),
      (eV₁.symm u).1 = s ↔ u = eV₁ ⟨s, hs⟩ := by
    intro u s hs
    change (eV₁.symm u).1 = (⟨s, hs⟩ : ↥(combManSimps K₀)).1 ↔ u = eV₁ ⟨s, hs⟩
    rw [← Subtype.ext_iff, Equiv.symm_apply_eq]

  have hFlagSet_eq : ∀ (v : Fin K₀.n) (e f : Finset (Fin K₀.n))
      (hv : {v} ∈ combManSimps K₀) (he : e ∈ combManSimps K₀) (hf : f ∈ combManSimps K₀),
      sd2FlagSet K₀ v e f = {eV₁ ⟨{v}, hv⟩, eV₁ ⟨e, he⟩, eV₁ ⟨f, hf⟩} := by
    intro v e f hv he hf
    ext u
    simp only [sd2FlagSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    exact by
      rw [heV_iff u {v} hv, heV_iff u e he, heV_iff u f hf]

  have hCrushProps : ∀ (v : Fin K₀.n) (e f : Finset (Fin K₀.n)),
      {v} ∈ combManSimps K₀ → e ∈ combManSimps K₀ → f ∈ combManSimps K₀ →
      e.card = 2 → f.card = 3 →
      HasSd2FlagBaseCrushProps K₀ V_S₀ v e f := by
    intro v e f hv he hf he2 hf3
    refine ⟨hCont_proj, hCont_fib, hCont_wt, hClosed_simp _, ?_, ?_⟩
    · 
      unfold sd2FlagBaseCrush
      have hlv : Continuous (sd2SimpWeight K₀ {v}) := hCont_wt {v}
      have hle : Continuous (sd2SimpWeight K₀ e) := hCont_wt e
      have hlf : Continuous (sd2SimpWeight K₀ f) := hCont_wt f
      have het : Continuous (fun w₀ => max (0 : ℝ)
          (sd2SimpWeight K₀ e w₀ - (1 / 3 : ℝ) * sd2SimpWeight K₀ {v} w₀)) :=
        continuous_const.max (hle.sub (continuous_const.mul hlv))
      have hft : Continuous (fun w₀ => max (0 : ℝ)
          ((4 / 3 : ℝ) * sd2SimpWeight K₀ f w₀ - 1 / 3)) :=
        continuous_const.max ((continuous_const.mul hlf).sub continuous_const)
      let S_fn : (Fin K₁.n → ℝ) → ℝ := fun w₀ => max (1 / 2 : ℝ)
          (sd2SimpWeight K₀ {v} w₀ +
            max (0 : ℝ) (sd2SimpWeight K₀ e w₀ - (1 / 3 : ℝ) * sd2SimpWeight K₀ {v} w₀) +
            max (0 : ℝ) ((4 / 3 : ℝ) * sd2SimpWeight K₀ f w₀ - 1 / 3))
      have hS : Continuous S_fn :=
        continuous_const.max ((hlv.add het).add hft)
      have hS_ne : ∀ w₀, S_fn w₀ ≠ 0 := by
        intro w₀
        have hge : (1 / 2 : ℝ) ≤ S_fn w₀ := le_max_left _ _
        linarith
      exact (((hlv.div hS hS_ne).smul continuous_const).add
        ((het.div hS hS_ne).smul continuous_const)).add
        ((hft.div hS hS_ne).smul continuous_const)
    · 
      intro w₀ hw₀
      let v_hat : Fin K₁.n := eV₁ ⟨{v}, hv⟩
      let e_hat : Fin K₁.n := eV₁ ⟨e, he⟩
      let f_hat : Fin K₁.n := eV₁ ⟨f, hf⟩
      have hcard_ne : ∀ {s₁ s₂ : Finset (Fin K₀.n)} (hs₁ : s₁ ∈ combManSimps K₀)
          (hs₂ : s₂ ∈ combManSimps K₀), s₁.card ≠ s₂.card →
          eV₁ ⟨s₁, hs₁⟩ ≠ eV₁ ⟨s₂, hs₂⟩ := by
        intro s₁ s₂ hs₁ hs₂ hne hEq
        have hsub : (⟨s₁, hs₁⟩ : ↥(combManSimps K₀)) = ⟨s₂, hs₂⟩ := eV₁.injective hEq
        exact hne (congrArg (fun x : ↥(combManSimps K₀) => x.1.card) hsub)
      have hv_card : ({v} : Finset (Fin K₀.n)).card = 1 := Finset.card_singleton v
      have hve_ne : v_hat ≠ e_hat := hcard_ne hv he (by omega)
      have hvf_ne : v_hat ≠ f_hat := hcard_ne hv hf (by omega)
      have hef_ne : e_hat ≠ f_hat := hcard_ne he hf (by omega)
      have hF_vef : sd2FlagSet K₀ v e f = {v_hat, e_hat, f_hat} := hFlagSet_eq v e f hv he hf
      have hF_vee : sd2FlagSet K₀ v e e = {v_hat, e_hat} := by
        rw [hFlagSet_eq v e e hv he he]
        ext u; simp [v_hat, e_hat]
      have hF_vvv : sd2FlagSet K₀ v {v} {v} = {v_hat} := by
        rw [hFlagSet_eq v {v} {v} hv hv hv]
        ext u; simp [v_hat]
      have hwt_v : sd2SimpWeight K₀ {v} w₀ = w₀ v_hat := by
        dsimp only [sd2SimpWeight, v_hat]; exact dif_pos hv
      have hwt_e : sd2SimpWeight K₀ e w₀ = w₀ e_hat := by
        dsimp only [sd2SimpWeight, e_hat]; exact dif_pos he
      have hwt_f : sd2SimpWeight K₀ f w₀ = w₀ f_hat := by
        dsimp only [sd2SimpWeight, f_hat]; exact dif_pos hf
      have hbas_v : sd2SimpBasis K₀ {v} = Pi.single v_hat 1 := by
        dsimp only [sd2SimpBasis, v_hat]; exact dif_pos hv
      have hbas_e : sd2SimpBasis K₀ e = Pi.single e_hat 1 := by
        dsimp only [sd2SimpBasis, e_hat]; exact dif_pos he
      have hbas_f : sd2SimpBasis K₀ f = Pi.single f_hat 1 := by
        dsimp only [sd2SimpBasis, f_hat]; exact dif_pos hf
      rcases hw₀ with ⟨hw₀_nonneg, hw₀_sum, hw₀_supp⟩
      have hlv0 : 0 ≤ sd2SimpWeight K₀ {v} w₀ := by rw [hwt_v]; exact hw₀_nonneg v_hat
      have hle0 : 0 ≤ sd2SimpWeight K₀ e w₀ := by rw [hwt_e]; exact hw₀_nonneg e_hat
      have hlf0 : 0 ≤ sd2SimpWeight K₀ f w₀ := by rw [hwt_f]; exact hw₀_nonneg f_hat
      have hsum3 : sd2SimpWeight K₀ {v} w₀ + sd2SimpWeight K₀ e w₀ + sd2SimpWeight K₀ f w₀ = 1 := by
        rw [hwt_v, hwt_e, hwt_f]
        have hsub : ∑ u ∈ ({v_hat, e_hat, f_hat} : Finset (Fin K₁.n)), w₀ u =
            ∑ u ∈ Finset.univ, w₀ u := by
          refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
          apply hw₀_supp u
          rwa [hF_vef]
        have hve_nmem : v_hat ∉ ({e_hat, f_hat} : Finset (Fin K₁.n)) := by
          simp [hve_ne, hvf_ne]
        have hef_nmem : e_hat ∉ ({f_hat} : Finset (Fin K₁.n)) := by
          simp [hef_ne]
        rw [Finset.sum_insert hve_nmem, Finset.sum_insert hef_nmem, Finset.sum_singleton] at hsub
        linarith [hsub, hw₀_sum]
      let lv := sd2SimpWeight K₀ {v} w₀
      let le := sd2SimpWeight K₀ e w₀
      let lf := sd2SimpWeight K₀ f w₀
      let vt := lv
      let et := max (0 : ℝ) (le - (1 / 3 : ℝ) * lv)
      let ft := max (0 : ℝ) ((4 / 3 : ℝ) * lf - 1 / 3)
      let S := max (1 / 2 : ℝ) (vt + et + ft)
      have het0 : 0 ≤ et := le_max_left _ _
      have het_ge : le - (1 / 3 : ℝ) * lv ≤ et := le_max_right _ _
      have hft0 : 0 ≤ ft := le_max_left _ _
      have hft_ge : (4 / 3 : ℝ) * lf - 1 / 3 ≤ ft := le_max_right _ _
      have hraw_ge : (1 / 2 : ℝ) ≤ vt + et + ft := by
        dsimp only [vt]
        by_cases hlf_le : lf ≤ 1 / 4
        · linarith
        · linarith
      have hS_eq : S = vt + et + ft := max_eq_right hraw_ge
      have hS_pos : 0 < S := by linarith
      have hw₀'_eq : sd2FlagBaseCrush K₀ v e f w₀ =
          (vt / S) • Pi.single v_hat (1 : ℝ) +
          (et / S) • Pi.single e_hat (1 : ℝ) +
          (ft / S) • Pi.single f_hat (1 : ℝ) := by
        dsimp only [sd2FlagBaseCrush, lv, le, lf, vt, et, ft, S]
        rw [hbas_v, hbas_e, hbas_f]
      have hSingle_sum : ∀ x : Fin K₁.n, ∑ u : Fin K₁.n, Pi.single x (1 : ℝ) u = 1 := by
        intro x
        rw [Fintype.sum_eq_single x (fun u hu => Pi.single_eq_of_ne hu 1), Pi.single_eq_same]
      have hw₀'_v : sd2FlagBaseCrush K₀ v e f w₀ v_hat = vt / S := by
        rw [hw₀'_eq]
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hve_ne, Pi.single_eq_of_ne hvf_ne]
      have hw₀'_e : sd2FlagBaseCrush K₀ v e f w₀ e_hat = et / S := by
        rw [hw₀'_eq]
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hve_ne.symm, Pi.single_eq_of_ne hef_ne]
      have hw₀'_f : sd2FlagBaseCrush K₀ v e f w₀ f_hat = ft / S := by
        rw [hw₀'_eq]
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hvf_ne.symm, Pi.single_eq_of_ne hef_ne.symm]
      have hw₀'_out : ∀ u : Fin K₁.n, u ∉ ({v_hat, e_hat, f_hat} : Finset (Fin K₁.n)) →
          sd2FlagBaseCrush K₀ v e f w₀ u = 0 := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        rw [hw₀'_eq]
        simp [Pi.single_eq_of_ne hu.1, Pi.single_eq_of_ne hu.2.1, Pi.single_eq_of_ne hu.2.2]
      have hw₀'_nonneg : ∀ u : Fin K₁.n, 0 ≤ sd2FlagBaseCrush K₀ v e f w₀ u := by
        intro u
        by_cases hu : u ∈ ({v_hat, e_hat, f_hat} : Finset (Fin K₁.n))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · rw [hw₀'_v]; exact div_nonneg hlv0 (le_of_lt hS_pos)
          · rw [hw₀'_e]; exact div_nonneg het0 (le_of_lt hS_pos)
          · rw [hw₀'_f]; exact div_nonneg hft0 (le_of_lt hS_pos)
        · rw [hw₀'_out u hu]
      have hw₀'_sum : ∑ u : Fin K₁.n, sd2FlagBaseCrush K₀ v e f w₀ u = 1 := by
        rw [hw₀'_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSingle_sum, mul_one]
        calc vt / S + et / S + ft / S
            = (vt + et + ft) / S := by ring
          _ = S / S := by rw [← hS_eq]
          _ = 1 := div_self (ne_of_gt hS_pos)
      refine ⟨hlv0, hle0, hlf0, hsum3, ?_, ?_, ?_, ?_⟩
      · refine ⟨hw₀'_nonneg, hw₀'_sum, ?_⟩
        intro u hu
        rw [hF_vef] at hu
        exact hw₀'_out u hu
      · intro u hu_pos
        by_cases hu : u ∈ ({v_hat, e_hat, f_hat} : Finset (Fin K₁.n))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · rw [hw₀'_v, div_pos_iff_of_pos_right hS_pos] at hu_pos
            dsimp only [vt, lv] at hu_pos
            rwa [hwt_v] at hu_pos
          · rw [hw₀'_e, div_pos_iff_of_pos_right hS_pos] at hu_pos
            have het_pos : 0 < le - (1 / 3 : ℝ) * lv := by
              rcases max_choice (0 : ℝ) (le - (1 / 3 : ℝ) * lv) with h0 | h1
              · dsimp only [et] at hu_pos; linarith
              · dsimp only [et] at hu_pos; linarith
            have hle_pos : 0 < le := by linarith
            dsimp only [le] at hle_pos
            rwa [hwt_e] at hle_pos
          · rw [hw₀'_f, div_pos_iff_of_pos_right hS_pos] at hu_pos
            have hft_pos : 0 < (4 / 3 : ℝ) * lf - 1 / 3 := by
              rcases max_choice (0 : ℝ) ((4 / 3 : ℝ) * lf - 1 / 3) with h0 | h1
              · dsimp only [ft] at hu_pos; linarith
              · dsimp only [ft] at hu_pos; linarith
            have hlf_pos : 0 < lf := by linarith
            dsimp only [lf] at hlf_pos
            rwa [hwt_f] at hlf_pos
        · rw [hw₀'_out u hu] at hu_pos
          linarith
      · intro hlf_le
        have hft_zero : ft = 0 := max_eq_left (by linarith)
        refine ⟨hw₀'_nonneg, hw₀'_sum, ?_⟩
        intro u hu
        rw [hF_vee] at hu
        by_cases huf : u = f_hat
        · rw [huf, hw₀'_f, hft_zero, zero_div]
        · apply hw₀'_out u
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          push_neg at hu ⊢
          exact ⟨hu.1, hu.2, huf⟩
      · intro hlf_le hle_le
        have hft_zero : ft = 0 := max_eq_left (by linarith)
        have het_zero : et = 0 := max_eq_left (by linarith)
        refine ⟨hw₀'_nonneg, hw₀'_sum, ?_⟩
        intro u hu
        rw [hF_vvv, Finset.mem_singleton] at hu
        by_cases hue : u = e_hat
        · rw [hue, hw₀'_e, het_zero, zero_div]
        · by_cases huf : u = f_hat
          · rw [huf, hw₀'_f, hft_zero, zero_div]
          · apply hw₀'_out u
            simp [hu, hue, huf]

  have hCoordMatch : ∀ (v₁ v₂ : Fin K₀.n) (e₁ e₂ f₁ f₂ : Finset (Fin K₀.n)),
      {v₁} ∈ combManSimps K₀ → e₁ ∈ combManSimps K₀ → f₁ ∈ combManSimps K₀ →
      e₁.card = 2 → f₁.card = 3 →
      {v₂} ∈ combManSimps K₀ → e₂ ∈ combManSimps K₀ → f₂ ∈ combManSimps K₀ →
      e₂.card = 2 → f₂.card = 3 →
      ∀ w₀ ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v₁ e₁ f₁) ∩
             simplexCarrier K₁.n (sd2FlagSet K₀ v₂ e₂ f₂),
        ((sd2SimpWeight K₀ {v₁} w₀ = 0 ∧ sd2SimpWeight K₀ {v₂} w₀ = 0) ∨ v₁ = v₂) ∧
        ((sd2SimpWeight K₀ e₁ w₀ = 0 ∧ sd2SimpWeight K₀ e₂ w₀ = 0) ∨ e₁ = e₂) ∧
        ((sd2SimpWeight K₀ f₁ w₀ = 0 ∧ sd2SimpWeight K₀ f₂ w₀ = 0) ∨ f₁ = f₂) := by
    intro v₁ v₂ e₁ e₂ f₁ f₂ hv₁ he₁ hf₁ he₁_2 hf₁_3 hv₂ he₂ hf₂ he₂_2 hf₂_3 w₀ ⟨hw₁, hw₂⟩
    have hSimp_zero : ∀ {s : Finset (Fin K₀.n)} (hs : s ∈ combManSimps K₀)
        {v' : Fin K₀.n} {e' f' : Finset (Fin K₀.n)}
        (hv' : {v'} ∈ combManSimps K₀) (he' : e' ∈ combManSimps K₀) (hf' : f' ∈ combManSimps K₀)
        (hw : w₀ ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v' e' f')),
        s ≠ {v'} → s ≠ e' → s ≠ f' → sd2SimpWeight K₀ s w₀ = 0 := by
      intro s hs v' e' f' hv' he' hf' hw h1 h2 h3
      dsimp only [sd2SimpWeight]
      rw [dif_pos hs]
      apply hw.2.2
      rw [hFlagSet_eq v' e' f' hv' he' hf']
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩ <;> intro hEq <;>
        have hsub := congrArg (fun x : ↥(combManSimps K₀) => x.1) (eV₁.injective hEq)
      · exact h1 hsub
      · exact h2 hsub
      · exact h3 hsub
    have hv₁_card : ({v₁} : Finset (Fin K₀.n)).card = 1 := Finset.card_singleton v₁
    have hv₂_card : ({v₂} : Finset (Fin K₀.n)).card = 1 := Finset.card_singleton v₂
    have hne_of_card : ∀ {a b : Finset (Fin K₀.n)}, a.card ≠ b.card → a ≠ b :=
      fun hne hEq => hne (hEq ▸ rfl)
    refine ⟨?_, ?_, ?_⟩
    · by_cases hv : v₁ = v₂
      · exact Or.inr hv
      · left
        have hset_ne : ({v₁} : Finset (Fin K₀.n)) ≠ {v₂} :=
          fun hEq => hv (Finset.singleton_injective hEq)
        exact ⟨hSimp_zero hv₁ hv₂ he₂ hf₂ hw₂ hset_ne
            (hne_of_card (by omega)) (hne_of_card (by omega)),
          hSimp_zero hv₂ hv₁ he₁ hf₁ hw₁ hset_ne.symm
            (hne_of_card (by omega)) (hne_of_card (by omega))⟩
    · by_cases he : e₁ = e₂
      · exact Or.inr he
      · left
        exact ⟨hSimp_zero he₁ hv₂ he₂ hf₂ hw₂
            (hne_of_card (by omega)) he (hne_of_card (by omega)),
          hSimp_zero he₂ hv₁ he₁ hf₁ hw₁
            (hne_of_card (by omega)) (Ne.symm he) (hne_of_card (by omega))⟩
    · by_cases hf : f₁ = f₂
      · exact Or.inr hf
      · left
        exact ⟨hSimp_zero hf₁ hv₂ he₂ hf₂ hw₂
            (hne_of_card (by omega)) (hne_of_card (by omega)) hf,
          hSimp_zero hf₂ hv₁ he₁ hf₁ hw₁
            (hne_of_card (by omega)) (hne_of_card (by omega)) (Ne.symm hf)⟩

  
  obtain ⟨_hClosed_B, hClosed_X, hMaps_proj, hStage1,
    w_tri, α_edge, α_edge_inv, Φ_vert, Φ_vert_inv, hFlagAtlas⟩ := hAtlas

  
  have hFiberEval : ∀ (v : Fin K₀.n) (e f : Finset (Fin K₀.n)),
      IsSd2SingleFlagSpec K₀ V_S₀ sideOfSimp sgn w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v e f →
      HasSd2FlagBaseCrushProps K₀ V_S₀ v e f →
      (Continuous (sd2FlagFiberMap K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v e f) ∧
       (∀ w₀ : Fin K₁.n → ℝ,
         sd2FlagFiberMap K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v e f w₀ ∈
           sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v}) ∧
       (∀ w₀ ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v e f),
         (1 / 4 : ℝ) ≤ sd2SimpWeight K₀ f w₀ →
         sd2FlagFiberMap K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v e f w₀ = w_tri f) ∧
       (∀ w₀ ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v e f),
         sd2SimpWeight K₀ f w₀ ≤ (1 / 4 : ℝ) →
         (1 / 6 : ℝ) * sd2SimpWeight K₀ {v} w₀ ≤ sd2SimpWeight K₀ e w₀ →
         sd2FlagFiberMap K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v e f w₀ =
           sd2EdgeJoinPath K₀ w_tri α_edge α_edge_inv e f (4 * sd2SimpWeight K₀ f w₀) ∧
         sd2FlagFiberMap K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v e f w₀ ∈
           sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e)) := by
    intro v e f hSpec hCrush
    rcases hSpec with ⟨_, _, _, _, _, _, _, hwtri_Pe, hPe_sub_Pv,
      hCont_αe, _, hMaps_αe, hMaps_αe_inv, _, hRight_αe,
      hCont_Φv, hCont_Φv_inv, hMaps_Φv, hMaps_Φv_inv, _, hRight_Φv, _, _, _, _⟩
    rcases hCrush with ⟨_, _, hCont_wt', _, _, hBary⟩
    have hwtri_Pv : w_tri f ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v} := hPe_sub_Pv hwtri_Pe
    have hs_ef : α_edge_inv e (w_tri f) ∈ Set.Icc (0 : ℝ) 1 := hMaps_αe_inv hwtri_Pe
    have hp_vf : Φ_vert_inv v (w_tri f) ∈ closedSquare2 1 := hMaps_Φv_inv hwtri_Pv
    let r₁_fn : (Fin K₁.n → ℝ) → ℝ :=
      fun w₀ => max (0 : ℝ) (min 1 (4 * sd2SimpWeight K₀ f w₀))
    let denom_fn : (Fin K₁.n → ℝ) → ℝ :=
      fun w₀ => max (3 / 4 : ℝ) (1 - sd2SimpWeight K₀ f w₀)
    let r₂_fn : (Fin K₁.n → ℝ) → ℝ :=
      fun w₀ => max (0 : ℝ) (min 1 ((7 * sd2SimpWeight K₀ e w₀) / denom_fn w₀))
    have hr₁_Icc : ∀ w₀, r₁_fn w₀ ∈ Set.Icc (0 : ℝ) 1 :=
      fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hdenom_ne : ∀ w₀, denom_fn w₀ ≠ 0 := by
      intro w₀
      have hge : (3 / 4 : ℝ) ≤ denom_fn w₀ := le_max_left _ _
      linarith
    have hr₂_Icc : ∀ w₀, r₂_fn w₀ ∈ Set.Icc (0 : ℝ) 1 :=
      fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hCont_r₁ : Continuous r₁_fn :=
      continuous_const.max (continuous_const.min (continuous_const.mul (hCont_wt' f)))
    have hCont_denom : Continuous denom_fn :=
      continuous_const.max (continuous_const.sub (hCont_wt' f))
    have hCont_r₂ : Continuous r₂_fn :=
      continuous_const.max (continuous_const.min
        ((continuous_const.mul (hCont_wt' e)).div hCont_denom hdenom_ne))
    let u_fn : (Fin K₁.n → ℝ) → ℝ :=
      fun w₀ => (1 - r₁_fn w₀) * (1 / 2 : ℝ) + r₁_fn w₀ * α_edge_inv e (w_tri f)
    have hu_Icc : ∀ w₀, u_fn w₀ ∈ Set.Icc (0 : ℝ) 1 :=
      fun w₀ => hIcc_lerp (hr₁_Icc w₀) ⟨by norm_num, by norm_num⟩ hs_ef
    have hCont_u : Continuous u_fn :=
      ((continuous_const.sub hCont_r₁).mul continuous_const).add (hCont_r₁.mul continuous_const)
    let γ_fn : (Fin K₁.n → ℝ) → (Fin K₁.n → ℝ) :=
      fun w₀ => sd2EdgeJoinPath K₀ w_tri α_edge α_edge_inv e f (r₁_fn w₀)
    have hγ_Pe : ∀ w₀, γ_fn w₀ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e :=
      fun w₀ => hMaps_αe (hu_Icc w₀)
    have hCont_γ : Continuous γ_fn := by
      change Continuous ((α_edge e) ∘ u_fn)
      exact hCont_αe.comp_continuous hCont_u hu_Icc
    let g_fn : (Fin K₁.n → ℝ) → ℝ × ℝ := fun w₀ => Φ_vert_inv v (γ_fn w₀)
    have hg_sq : ∀ w₀, g_fn w₀ ∈ closedSquare2 1 :=
      fun w₀ => hMaps_Φv_inv (hPe_sub_Pv (hγ_Pe w₀))
    have hCont_g : Continuous g_fn := by
      change Continuous ((Φ_vert_inv v) ∘ γ_fn)
      exact hCont_Φv_inv.comp_continuous hCont_γ (fun w₀ => hPe_sub_Pv (hγ_Pe w₀))
    let q_fn : (Fin K₁.n → ℝ) → ℝ × ℝ := fun w₀ =>
      ((1 - r₂_fn w₀) * (r₁_fn w₀ * (Φ_vert_inv v (w_tri f)).1) + r₂_fn w₀ * (g_fn w₀).1,
       (1 - r₂_fn w₀) * (r₁_fn w₀ * (Φ_vert_inv v (w_tri f)).2) + r₂_fn w₀ * (g_fn w₀).2)
    have hq_sq : ∀ w₀, q_fn w₀ ∈ closedSquare2 1 :=
      fun w₀ => hSq_lerp (hr₂_Icc w₀) (hSq_scale (hr₁_Icc w₀) hp_vf) (hg_sq w₀)
    have hCont_q : Continuous q_fn :=
      ((((continuous_const.sub hCont_r₂).mul (hCont_r₁.mul continuous_const)).add
          (hCont_r₂.mul (continuous_fst.comp hCont_g))).prodMk
       (((continuous_const.sub hCont_r₂).mul (hCont_r₁.mul continuous_const)).add
          (hCont_r₂.mul (continuous_snd.comp hCont_g))))
    have hFib_eq : sd2FlagFiberMap K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v e f =
        (Φ_vert v) ∘ q_fn := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hFib_eq]
      exact hCont_Φv.comp_continuous hCont_q hq_sq
    · intro w₀
      exact hMaps_Φv (hq_sq w₀)
    · intro w₀ _ hlf_ge
      have hr₁_eq : r₁_fn w₀ = 1 := by
        dsimp only [r₁_fn]
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      have hγ_eq : γ_fn w₀ = w_tri f := by
        dsimp only [γ_fn, sd2EdgeJoinPath]
        rw [hr₁_eq]
        convert hRight_αe (w_tri f) hwtri_Pe using 2
        ring
      have hg_eq : g_fn w₀ = Φ_vert_inv v (w_tri f) := by
        dsimp only [g_fn]; rw [hγ_eq]
      have hq_eq : q_fn w₀ = Φ_vert_inv v (w_tri f) := by
        dsimp only [q_fn]
        rw [hr₁_eq, hg_eq]
        exact Prod.ext (by ring) (by ring)
      change Φ_vert v (q_fn w₀) = w_tri f
      rw [hq_eq]
      exact hRight_Φv (w_tri f) hwtri_Pv
    · intro w₀ hw₀ hlf_le hle_ge
      obtain ⟨hlv0, hle0, hlf0, hsum3, _, _, _, _⟩ := hBary w₀ hw₀
      have hr₁_eq : r₁_fn w₀ = 4 * sd2SimpWeight K₀ f w₀ := by
        dsimp only [r₁_fn]
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have hdenom_eq : denom_fn w₀ = 1 - sd2SimpWeight K₀ f w₀ :=
        max_eq_right (by linarith)
      have hdenom_pos : 0 < 1 - sd2SimpWeight K₀ f w₀ := by linarith
      have hdiv_ge : 1 ≤ (7 * sd2SimpWeight K₀ e w₀) / denom_fn w₀ := by
        rw [hdenom_eq, le_div_iff₀ hdenom_pos]
        linarith
      have hr₂_eq : r₂_fn w₀ = 1 := by
        dsimp only [r₂_fn]
        rw [min_eq_left hdiv_ge, max_eq_right zero_le_one]
      have hq_eq : q_fn w₀ = g_fn w₀ := by
        dsimp only [q_fn]
        rw [hr₂_eq]
        exact Prod.ext (by ring) (by ring)
      have hval_eq : sd2FlagFiberMap K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v e f w₀ =
          sd2EdgeJoinPath K₀ w_tri α_edge α_edge_inv e f (4 * sd2SimpWeight K₀ f w₀) := by
        change Φ_vert v (q_fn w₀) = _
        rw [hq_eq]
        dsimp only [g_fn]
        rw [hRight_Φv (γ_fn w₀) (hPe_sub_Pv (hγ_Pe w₀))]
        dsimp only [γ_fn]
        rw [hr₁_eq]
      refine ⟨hval_eq, ?_⟩
      rw [hval_eq, ← hr₁_eq]
      exact hγ_Pe w₀

  have hSingleValid : ∀ (v : Fin K₀.n) (e f : Finset (Fin K₀.n)),
      IsSd2SingleFlagSpec K₀ V_S₀ sideOfSimp sgn w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v e f →
      HasSd2FlagBaseCrushProps K₀ V_S₀ v e f →
      (let Δ_p : Set (Fin K₁.n → ℝ) := simplexCarrier K₁.n (sd2FlagSet K₀ v e f)
       let X_p : Set (Fin K₁.n → ℝ) :=
         {x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn | sd2BaryProj K₀ V_S₀ x ∈ Δ_p}
       let j_p := sd2FlagSection K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v e f
       let H_p := sd2FlagHomotopy K₀ V_S₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v e f
       IsClosed X_p ∧
       ContinuousOn j_p Δ_p ∧
       Set.MapsTo j_p Δ_p (sd2BarySheet K₀ V_S₀ sideOfSimp sgn) ∧
       ContinuousOn H_p (Set.Icc (0 : ℝ) 1 ×ˢ X_p) ∧
       (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ X_p,
         H_p (s, x) ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn) ∧
       (∀ x ∈ X_p,
         H_p (0, x) = x ∧ H_p (1, x) = j_p (sd2BaryProj K₀ V_S₀ x))) := by
    intro v e f hSpec hCrush
    obtain ⟨hCont_fibMap, hFib_Pv, hFib_A, hFib_BC⟩ := hFiberEval v e f hSpec hCrush
    rcases hSpec with ⟨hClosed_X', hStage1', _, _, _, _, _, hwtri_Pe, hPe_sub_Pv,
      hCont_αe, hCont_αe_inv, hMaps_αe, hMaps_αe_inv, _, hRight_αe,
      hCont_Φv, hCont_Φv_inv, hMaps_Φv, hMaps_Φv_inv, _, hRight_Φv,
      hJoin_f, hJoin_e, hJoin_v, hBackFib⟩
    rcases hCrush with ⟨hCont_proj', hCont_fib', hCont_wt', hClosed_Δ, hCont_crush, hBary⟩
    intro Δ_p X_p j_p H_p
    have hClosed_Xp : IsClosed X_p :=
      hClosed_X'.inter (hClosed_Δ.preimage hCont_proj')
    have hCont_jp : Continuous j_p := by
      change Continuous (fun w₀ =>
        (1 / 2 : ℝ) • sd2FlagBaseCrush K₀ v e f w₀ +
        (1 / 2 : ℝ) • sd2FlagFiberMap K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v e f w₀)
      exact ((continuous_const : Continuous fun _ : Fin K₁.n → ℝ => (1 / 2 : ℝ)).smul
        hCont_crush).add
        ((continuous_const : Continuous fun _ : Fin K₁.n → ℝ => (1 / 2 : ℝ)).smul hCont_fibMap)
    have hMaps_jp : Set.MapsTo j_p Δ_p (sd2BarySheet K₀ V_S₀ sideOfSimp sgn) := by
      intro w₀ hw₀
      obtain ⟨hlv0, _, _, _, hw₀'_Δ, _, hw₀'_col, hw₀'_cor⟩ := hBary w₀ hw₀
      dsimp only [j_p, sd2FlagSection]
      by_cases hA : (1 / 4 : ℝ) ≤ sd2SimpWeight K₀ f w₀
      · rw [hFib_A w₀ hw₀ hA]
        exact (hJoin_f _ hw₀'_Δ).2
      · have hlf_le : sd2SimpWeight K₀ f w₀ ≤ 1 / 4 := le_of_not_ge hA
        by_cases hB : (1 / 3 : ℝ) * sd2SimpWeight K₀ {v} w₀ ≤ sd2SimpWeight K₀ e w₀
        · have hBC : (1 / 6 : ℝ) * sd2SimpWeight K₀ {v} w₀ ≤ sd2SimpWeight K₀ e w₀ := by linarith
          exact hJoin_e _ (hw₀'_col hlf_le) _ (hFib_BC w₀ hw₀ hlf_le hBC).2
        · have hle_le : sd2SimpWeight K₀ e w₀ ≤ (1 / 3 : ℝ) * sd2SimpWeight K₀ {v} w₀ :=
            le_of_not_ge hB
          exact hJoin_v _ (hw₀'_cor hlf_le hle_le) _ (hFib_Pv w₀)

    
    let I : Set ℝ := Set.Icc (0 : ℝ) 1
    let S2_dom : Set (ℝ × (Fin K₁.n → ℝ)) := I ×ˢ X_p
    have hClosed_S2 : IsClosed S2_dom := isClosed_Icc.prod hClosed_Xp
    let lv_q : ℝ × (Fin K₁.n → ℝ) → ℝ :=
      fun q => sd2SimpWeight K₀ {v} (sd2BaryProj K₀ V_S₀ q.2)
    let le_q : ℝ × (Fin K₁.n → ℝ) → ℝ :=
      fun q => sd2SimpWeight K₀ e (sd2BaryProj K₀ V_S₀ q.2)
    let lf_q : ℝ × (Fin K₁.n → ℝ) → ℝ :=
      fun q => sd2SimpWeight K₀ f (sd2BaryProj K₀ V_S₀ q.2)
    have hCont_lvq : Continuous lv_q := (hCont_wt' {v}).comp (hCont_proj'.comp continuous_snd)
    have hCont_leq : Continuous le_q := (hCont_wt' e).comp (hCont_proj'.comp continuous_snd)
    have hCont_lfq : Continuous lf_q := (hCont_wt' f).comp (hCont_proj'.comp continuous_snd)
    let Z_2A : Set (ℝ × (Fin K₁.n → ℝ)) := {q ∈ S2_dom | (1 / 4 : ℝ) ≤ lf_q q}
    let Z_2BC : Set (ℝ × (Fin K₁.n → ℝ)) :=
      {q ∈ S2_dom | lf_q q ≤ 1 / 4 ∧ (1 / 6 : ℝ) * lv_q q ≤ le_q q}
    let Z_2Cin : Set (ℝ × (Fin K₁.n → ℝ)) :=
      {q ∈ S2_dom | lf_q q ≤ 1 / 4 ∧ le_q q ≤ (1 / 6 : ℝ) * lv_q q}
    have hClosed_2A : IsClosed Z_2A :=
      hClosed_S2.inter (isClosed_le continuous_const hCont_lfq)
    have hClosed_2BC : IsClosed Z_2BC :=
      hClosed_S2.inter ((isClosed_le hCont_lfq continuous_const).inter
        (isClosed_le (continuous_const.mul hCont_lvq) hCont_leq))
    have hClosed_2Cin : IsClosed Z_2Cin :=
      hClosed_S2.inter ((isClosed_le hCont_lfq continuous_const).inter
        (isClosed_le hCont_leq (continuous_const.mul hCont_lvq)))
    have hUnion_BC_Cin : Z_2BC ∪ Z_2Cin = {q ∈ S2_dom | lf_q q ≤ 1 / 4} := by
      ext q
      simp only [Z_2BC, Z_2Cin, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro (⟨hq, hlf, _⟩ | ⟨hq, hlf, _⟩) <;> exact ⟨hq, hlf⟩
      · rintro ⟨hq, hlf⟩
        rcases le_total ((1 / 6 : ℝ) * lv_q q) (le_q q) with h1 | h2
        · exact Or.inl ⟨hq, hlf, h1⟩
        · exact Or.inr ⟨hq, hlf, h2⟩
    have hClosed_BC_Cin : IsClosed (Z_2BC ∪ Z_2Cin) := hClosed_2BC.union hClosed_2Cin
    have hUnion_S2 : Z_2A ∪ (Z_2BC ∪ Z_2Cin) = S2_dom := by
      rw [hUnion_BC_Cin]
      ext q
      simp only [Z_2A, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
      · intro hq
        rcases le_total (1 / 4 : ℝ) (lf_q q) with h1 | h2
        · exact Or.inl ⟨hq, h1⟩
        · exact Or.inr ⟨hq, h2⟩

    let w₁p_fn := sd2FlagFiberMap K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v e f
    let qa_fn : (Fin K₁.n → ℝ) → ℝ × ℝ := fun x => Φ_vert_inv v (sd2BaryFiber K₀ V_S₀ x)
    let qb_fn : (Fin K₁.n → ℝ) → ℝ × ℝ := fun x => Φ_vert_inv v (w₁p_fn (sd2BaryProj K₀ V_S₀ x))
    have hqa_Maps : Set.MapsTo qa_fn X_p (closedSquare2 1) :=
      fun x hx => hMaps_Φv_inv (hBackFib x hx.1 hx.2).2.1
    have hCont_qa : ContinuousOn qa_fn X_p :=
      hCont_Φv_inv.comp hCont_fib'.continuousOn (fun x hx => (hBackFib x hx.1 hx.2).2.1)
    have hqb_sq : ∀ x, qb_fn x ∈ closedSquare2 1 :=
      fun x => hMaps_Φv_inv (hFib_Pv _)
    have hCont_qb : Continuous qb_fn := by
      change Continuous ((Φ_vert_inv v) ∘ (fun x => w₁p_fn (sd2BaryProj K₀ V_S₀ x)))
      exact hCont_Φv_inv.comp_continuous (hCont_fibMap.comp hCont_proj') (fun _ => hFib_Pv _)
    let qhv_fn : ℝ × (Fin K₁.n → ℝ) → ℝ × ℝ := fun q =>
      ((1 - q.1) * (qa_fn q.2).1 + q.1 * (qb_fn q.2).1,
       (1 - q.1) * (qa_fn q.2).2 + q.1 * (qb_fn q.2).2)
    have hqhv_Maps : Set.MapsTo qhv_fn S2_dom (closedSquare2 1) :=
      fun q hq => hSq_lerp hq.1 (hqa_Maps hq.2) (hqb_sq q.2)
    have hCont_qhv : ContinuousOn qhv_fn S2_dom := by
      have hqa_snd : ContinuousOn (fun q : ℝ × (Fin K₁.n → ℝ) => qa_fn q.2) S2_dom :=
        hCont_qa.comp continuous_snd.continuousOn (fun _ hq => hq.2)
      have hqb_snd : ContinuousOn (fun q : ℝ × (Fin K₁.n → ℝ) => qb_fn q.2) S2_dom :=
        (hCont_qb.comp continuous_snd).continuousOn
      exact ((((continuous_const.sub continuous_fst).continuousOn.mul
          (continuous_fst.comp_continuousOn hqa_snd)).add
          (continuous_fst.continuousOn.mul (continuous_fst.comp_continuousOn hqb_snd))).prodMk
        (((continuous_const.sub continuous_fst).continuousOn.mul
          (continuous_snd.comp_continuousOn hqa_snd)).add
          (continuous_fst.continuousOn.mul (continuous_snd.comp_continuousOn hqb_snd))))

    let W₁_uncurry : ℝ × (Fin K₁.n → ℝ) → (Fin K₁.n → ℝ) :=
      fun q => sd2FlagStage2Fiber K₀ V_S₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v e f q.1 q.2

    
    have hEq_2A : Set.EqOn W₁_uncurry (fun _ => w_tri f) Z_2A := by
      intro q ⟨_, hlf_ge⟩
      dsimp only [W₁_uncurry, sd2FlagStage2Fiber]
      exact if_pos hlf_ge
    have hCont_W₁_2A : ContinuousOn W₁_uncurry Z_2A :=
      continuousOn_const.congr hEq_2A

    
    let he_fn : ℝ × (Fin K₁.n → ℝ) → (Fin K₁.n → ℝ) := fun q =>
      sd2EdgeLerp K₀ α_edge α_edge_inv e q.1
        (sd2BaryFiber K₀ V_S₀ q.2) (w₁p_fn (sd2BaryProj K₀ V_S₀ q.2))
    have hle_pos_2BC : ∀ q ∈ Z_2BC, 0 < le_q q ∧ (9 / 28 : ℝ) ≤ 3 * le_q q := by
      intro q ⟨⟨_, hx⟩, hlf_le, hle_ge⟩
      obtain ⟨hlv0, hle0, hlf0, hsum3, _, _, _, _⟩ := hBary _ hx.2
      dsimp only [lv_q, le_q, lf_q] at hlf_le hle_ge ⊢
      exact ⟨by linarith, by linarith⟩
    have hw₁_Pe_2BC : ∀ q ∈ Z_2BC,
        sd2BaryFiber K₀ V_S₀ q.2 ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e :=
      fun q hq => (hBackFib q.2 hq.1.2.1 hq.1.2.2).2.2.1 (Or.inl (hle_pos_2BC q hq).1)
    have hw₁p_Pe_2BC : ∀ q ∈ Z_2BC,
        w₁p_fn (sd2BaryProj K₀ V_S₀ q.2) ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e :=
      fun q ⟨⟨_, hx⟩, hlf_le, hle_ge⟩ => (hFib_BC _ hx.2 hlf_le hle_ge).2
    have hhe_Maps : Set.MapsTo he_fn Z_2BC (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e) := by
      intro q hq
      dsimp only [he_fn, sd2EdgeLerp]
      exact hMaps_αe (hIcc_lerp hq.1.1
        (hMaps_αe_inv (hw₁_Pe_2BC q hq)) (hMaps_αe_inv (hw₁p_Pe_2BC q hq)))
    have hCont_he : ContinuousOn he_fn Z_2BC := by
      have hsa : ContinuousOn (fun q : ℝ × (Fin K₁.n → ℝ) =>
          α_edge_inv e (sd2BaryFiber K₀ V_S₀ q.2)) Z_2BC :=
        hCont_αe_inv.comp (hCont_fib'.comp continuous_snd).continuousOn hw₁_Pe_2BC
      have hsb : ContinuousOn (fun q : ℝ × (Fin K₁.n → ℝ) =>
          α_edge_inv e (w₁p_fn (sd2BaryProj K₀ V_S₀ q.2))) Z_2BC :=
        hCont_αe_inv.comp ((hCont_fibMap.comp hCont_proj').comp continuous_snd).continuousOn
          hw₁p_Pe_2BC
      have harg : ContinuousOn (fun q : ℝ × (Fin K₁.n → ℝ) =>
          (1 - q.1) * α_edge_inv e (sd2BaryFiber K₀ V_S₀ q.2) +
            q.1 * α_edge_inv e (w₁p_fn (sd2BaryProj K₀ V_S₀ q.2))) Z_2BC :=
        (((continuous_const.sub continuous_fst).continuousOn.mul hsa).add
          (continuous_fst.continuousOn.mul hsb))
      exact hCont_αe.comp harg (fun q hq => hIcc_lerp hq.1.1
        (hMaps_αe_inv (hw₁_Pe_2BC q hq)) (hMaps_αe_inv (hw₁p_Pe_2BC q hq)))
    let qhe_fn : ℝ × (Fin K₁.n → ℝ) → ℝ × ℝ := fun q => Φ_vert_inv v (he_fn q)
    have hqhe_Maps : Set.MapsTo qhe_fn Z_2BC (closedSquare2 1) :=
      fun _ hq => hMaps_Φv_inv (hPe_sub_Pv (hhe_Maps hq))
    have hCont_qhe : ContinuousOn qhe_fn Z_2BC :=
      hCont_Φv_inv.comp hCont_he (fun _ hq => hPe_sub_Pv (hhe_Maps hq))
    let θ_fn : ℝ × (Fin K₁.n → ℝ) → ℝ := fun q =>
      max (0 : ℝ) (min 1 ((6 * le_q q - lv_q q) / max (1 / 4 : ℝ) (3 * le_q q)))
    have hθ_Icc : ∀ q, θ_fn q ∈ Set.Icc (0 : ℝ) 1 :=
      fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hθ_denom_ne : ∀ q, max (1 / 4 : ℝ) (3 * le_q q) ≠ 0 := by
      intro q
      have hge : (1 / 4 : ℝ) ≤ max (1 / 4 : ℝ) (3 * le_q q) := le_max_left _ _
      linarith
    have hCont_θ : Continuous θ_fn :=
      continuous_const.max (continuous_const.min
        (((continuous_const.mul hCont_leq).sub hCont_lvq).div
          (continuous_const.max (continuous_const.mul hCont_leq)) hθ_denom_ne))
    let qBC_fn : ℝ × (Fin K₁.n → ℝ) → ℝ × ℝ := fun q =>
      ((1 - θ_fn q) * (qhv_fn q).1 + θ_fn q * (qhe_fn q).1,
       (1 - θ_fn q) * (qhv_fn q).2 + θ_fn q * (qhe_fn q).2)
    have hqBC_Maps : Set.MapsTo qBC_fn Z_2BC (closedSquare2 1) :=
      fun q hq => hSq_lerp (hθ_Icc q) (hqhv_Maps hq.1) (hqhe_Maps hq)
    have hCont_qBC : ContinuousOn qBC_fn Z_2BC := by
      have hqhv_BC : ContinuousOn qhv_fn Z_2BC := hCont_qhv.mono (fun _ hq => hq.1)
      exact ((((continuous_const.sub hCont_θ).continuousOn.mul
          (continuous_fst.comp_continuousOn hqhv_BC)).add
          (hCont_θ.continuousOn.mul (continuous_fst.comp_continuousOn hCont_qhe))).prodMk
        (((continuous_const.sub hCont_θ).continuousOn.mul
          (continuous_snd.comp_continuousOn hqhv_BC)).add
          (hCont_θ.continuousOn.mul (continuous_snd.comp_continuousOn hCont_qhe))))
    let F_2BC : ℝ × (Fin K₁.n → ℝ) → (Fin K₁.n → ℝ) := fun q => Φ_vert v (qBC_fn q)
    have hCont_F2BC : ContinuousOn F_2BC Z_2BC := hCont_Φv.comp hCont_qBC hqBC_Maps
    have hEq_2BC : Set.EqOn W₁_uncurry F_2BC Z_2BC := by
      intro q hq
      rcases hq with ⟨⟨ht, hx⟩, hlf_le, hle_ge⟩
      dsimp only [W₁_uncurry, sd2FlagStage2Fiber]
      by_cases hA : (1 / 4 : ℝ) ≤ lf_q q
      · rw [if_pos hA]
        have hlf_pos : 0 < lf_q q := by linarith
        have hw₁_eq : sd2BaryFiber K₀ V_S₀ q.2 = w_tri f :=
          (hBackFib q.2 hx.1 hx.2).2.2.2 hlf_pos
        have hw₁p_eq : w₁p_fn (sd2BaryProj K₀ V_S₀ q.2) = w_tri f :=
          hFib_A _ hx.2 hA
        have hqa_eq : qa_fn q.2 = Φ_vert_inv v (w_tri f) := by
          dsimp only [qa_fn]; rw [hw₁_eq]
        have hqb_eq : qb_fn q.2 = Φ_vert_inv v (w_tri f) := by
          dsimp only [qb_fn]; rw [hw₁p_eq]
        have hqhv_eq : qhv_fn q = Φ_vert_inv v (w_tri f) := by
          dsimp only [qhv_fn]
          rw [hqa_eq, hqb_eq]
          exact Prod.ext (by ring) (by ring)
        have hhe_eq : he_fn q = w_tri f := by
          dsimp only [he_fn, sd2EdgeLerp]
          rw [hw₁_eq, hw₁p_eq]
          convert hRight_αe (w_tri f) hwtri_Pe using 2
          ring
        have hqhe_eq : qhe_fn q = Φ_vert_inv v (w_tri f) := by
          dsimp only [qhe_fn]; rw [hhe_eq]
        have hqBC_eq : qBC_fn q = Φ_vert_inv v (w_tri f) := by
          dsimp only [qBC_fn]
          rw [hqhv_eq, hqhe_eq]
          exact Prod.ext (by ring) (by ring)
        dsimp only [F_2BC]
        rw [hqBC_eq, hRight_Φv (w_tri f) (hPe_sub_Pv hwtri_Pe)]
      · rw [if_neg hA, if_pos hle_ge]
    have hCont_W₁_2BC : ContinuousOn W₁_uncurry Z_2BC := hCont_F2BC.congr hEq_2BC

    
    let F_2Cin : ℝ × (Fin K₁.n → ℝ) → (Fin K₁.n → ℝ) := fun q => Φ_vert v (qhv_fn q)
    have hCont_F2Cin : ContinuousOn F_2Cin Z_2Cin :=
      (hCont_Φv.comp hCont_qhv hqhv_Maps).mono (fun _ hq => hq.1)
    have hEq_2Cin : Set.EqOn W₁_uncurry F_2Cin Z_2Cin := by
      intro q hq
      rcases hq with ⟨⟨_, hx⟩, hlf_le, hle_le⟩
      dsimp only [W₁_uncurry, sd2FlagStage2Fiber]
      by_cases hA : (1 / 4 : ℝ) ≤ lf_q q
      · rw [if_pos hA]
        have hlf_pos : 0 < lf_q q := by linarith
        have hw₁_eq : sd2BaryFiber K₀ V_S₀ q.2 = w_tri f :=
          (hBackFib q.2 hx.1 hx.2).2.2.2 hlf_pos
        have hw₁p_eq : w₁p_fn (sd2BaryProj K₀ V_S₀ q.2) = w_tri f :=
          hFib_A _ hx.2 hA
        have hqhv_eq : qhv_fn q = Φ_vert_inv v (w_tri f) := by
          dsimp only [qhv_fn, qa_fn, qb_fn]
          rw [hw₁_eq, hw₁p_eq]
          exact Prod.ext (by ring) (by ring)
        dsimp only [F_2Cin]
        rw [hqhv_eq, hRight_Φv (w_tri f) (hPe_sub_Pv hwtri_Pe)]
      · rw [if_neg hA]
        by_cases hBC : (1 / 6 : ℝ) * lv_q q ≤ le_q q
        · rw [if_pos hBC]
          have hnum_zero : 6 * le_q q - lv_q q = 0 := by linarith
          have hθ_zero : θ_fn q = 0 := by
            dsimp only [θ_fn]
            rw [hnum_zero, zero_div, min_eq_right zero_le_one, max_eq_left le_rfl]
          change Φ_vert v
            ((1 - θ_fn q) * (qhv_fn q).1 + θ_fn q * _,
             (1 - θ_fn q) * (qhv_fn q).2 + θ_fn q * _) = Φ_vert v (qhv_fn q)
          rw [hθ_zero]
          congr 1
          exact Prod.ext (by ring) (by ring)
        · rw [if_neg hBC]
    have hCont_W₁_2Cin : ContinuousOn W₁_uncurry Z_2Cin := hCont_F2Cin.congr hEq_2Cin

    have hCont_W₁ : ContinuousOn W₁_uncurry S2_dom := by
      rw [← hUnion_S2]
      exact hCont_W₁_2A.union_of_isClosed
        (hCont_W₁_2BC.union_of_isClosed hCont_W₁_2Cin hClosed_2BC hClosed_2Cin)
        hClosed_2A hClosed_BC_Cin

    
    have hW₁_sheet : ∀ t ∈ I, ∀ x ∈ X_p,
        (1 / 2 : ℝ) • sd2FlagBaseCrush K₀ v e f (sd2BaryProj K₀ V_S₀ x) +
          (1 / 2 : ℝ) • W₁_uncurry (t, x) ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn := by
      intro t ht x hx
      obtain ⟨hlv0, _, _, _, hw₀'_Δ, _, hw₀'_col, hw₀'_cor⟩ := hBary _ hx.2
      by_cases hA : (1 / 4 : ℝ) ≤ lf_q (t, x)
      · rw [hEq_2A ⟨⟨ht, hx⟩, hA⟩]
        exact (hJoin_f _ hw₀'_Δ).2
      · have hlf_le : lf_q (t, x) ≤ 1 / 4 := le_of_not_ge hA
        by_cases hBC : (1 / 6 : ℝ) * lv_q (t, x) ≤ le_q (t, x)
        · have hq_BC : (t, x) ∈ Z_2BC := ⟨⟨ht, hx⟩, hlf_le, hBC⟩
          rw [hEq_2BC hq_BC]
          by_cases hB : (1 / 3 : ℝ) * lv_q (t, x) ≤ le_q (t, x)
          · have h3le_ge : (9 / 28 : ℝ) ≤ 3 * le_q (t, x) := (hle_pos_2BC (t, x) hq_BC).2
            have hdenom_eq : max (1 / 4 : ℝ) (3 * le_q (t, x)) = 3 * le_q (t, x) :=
              max_eq_right (by linarith)
            have hdiv_ge : 1 ≤ (6 * le_q (t, x) - lv_q (t, x)) / max (1 / 4 : ℝ) (3 * le_q (t, x)) := by
              rw [hdenom_eq, le_div_iff₀ (by linarith)]
              linarith
            have hθ_one : θ_fn (t, x) = 1 := by
              dsimp only [θ_fn]
              rw [min_eq_left hdiv_ge, max_eq_right zero_le_one]
            have hF_eq : F_2BC (t, x) = he_fn (t, x) := by
              dsimp only [F_2BC, qBC_fn]
              rw [hθ_one]
              have hprod : ((1 - (1 : ℝ)) * (qhv_fn (t, x)).1 + 1 * (qhe_fn (t, x)).1,
                  (1 - (1 : ℝ)) * (qhv_fn (t, x)).2 + 1 * (qhe_fn (t, x)).2) = qhe_fn (t, x) :=
                Prod.ext (by ring) (by ring)
              rw [hprod]
              exact hRight_Φv (he_fn (t, x)) (hPe_sub_Pv (hhe_Maps hq_BC))
            rw [hF_eq]
            exact hJoin_e _ (hw₀'_col hlf_le) _ (hhe_Maps hq_BC)
          · have hle_le3 : le_q (t, x) ≤ (1 / 3 : ℝ) * lv_q (t, x) := le_of_not_ge hB
            exact hJoin_v _ (hw₀'_cor hlf_le hle_le3) _ (hMaps_Φv (hqBC_Maps hq_BC))
        · have hle_le6 : le_q (t, x) ≤ (1 / 6 : ℝ) * lv_q (t, x) := le_of_not_ge hBC
          have hq_Cin : (t, x) ∈ Z_2Cin := ⟨⟨ht, hx⟩, hlf_le, hle_le6⟩
          rw [hEq_2Cin hq_Cin]
          have hle_le3 : le_q (t, x) ≤ (1 / 3 : ℝ) * lv_q (t, x) := by
            dsimp only [lv_q, le_q] at hle_le6 ⊢
            linarith
          exact hJoin_v _ (hw₀'_cor hlf_le hle_le3) _ (hMaps_Φv (hqhv_Maps ⟨ht, hx⟩))

    have hW₁_end : ∀ x ∈ X_p,
        W₁_uncurry (0, x) = sd2BaryFiber K₀ V_S₀ x ∧
        W₁_uncurry (1, x) = w₁p_fn (sd2BaryProj K₀ V_S₀ x) := by
      intro x hx
      have h0_I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
      have h1_I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
      have hw₁_Pv : sd2BaryFiber K₀ V_S₀ x ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v} :=
        (hBackFib x hx.1 hx.2).2.1
      have hqhv0 : qhv_fn (0, x) = qa_fn x := by
        dsimp only [qhv_fn]; exact Prod.ext (by ring) (by ring)
      have hqhv1 : qhv_fn (1, x) = qb_fn x := by
        dsimp only [qhv_fn]; exact Prod.ext (by ring) (by ring)
      by_cases hA : (1 / 4 : ℝ) ≤ sd2SimpWeight K₀ f (sd2BaryProj K₀ V_S₀ x)
      · have hlf_pos : 0 < sd2SimpWeight K₀ f (sd2BaryProj K₀ V_S₀ x) := by linarith
        rw [hEq_2A ⟨⟨h0_I, hx⟩, hA⟩, hEq_2A ⟨⟨h1_I, hx⟩, hA⟩]
        exact ⟨((hBackFib x hx.1 hx.2).2.2.2 hlf_pos).symm, (hFib_A _ hx.2 hA).symm⟩
      · have hlf_le : sd2SimpWeight K₀ f (sd2BaryProj K₀ V_S₀ x) ≤ 1 / 4 := le_of_not_ge hA
        by_cases hBC : (1 / 6 : ℝ) * sd2SimpWeight K₀ {v} (sd2BaryProj K₀ V_S₀ x) ≤
            sd2SimpWeight K₀ e (sd2BaryProj K₀ V_S₀ x)
        · have hq0 : (0, x) ∈ Z_2BC := ⟨⟨h0_I, hx⟩, hlf_le, hBC⟩
          have hq1 : (1, x) ∈ Z_2BC := ⟨⟨h1_I, hx⟩, hlf_le, hBC⟩
          rw [hEq_2BC hq0, hEq_2BC hq1]
          have hhe0 : he_fn (0, x) = sd2BaryFiber K₀ V_S₀ x := by
            dsimp only [he_fn, sd2EdgeLerp]
            convert hRight_αe _ (hw₁_Pe_2BC (0, x) hq0) using 2
            ring
          have hhe1 : he_fn (1, x) = w₁p_fn (sd2BaryProj K₀ V_S₀ x) := by
            dsimp only [he_fn, sd2EdgeLerp]
            convert hRight_αe _ (hw₁p_Pe_2BC (1, x) hq1) using 2
            ring
          have hqhe0 : qhe_fn (0, x) = qa_fn x := by dsimp only [qhe_fn]; rw [hhe0]
          have hqhe1 : qhe_fn (1, x) = qb_fn x := by dsimp only [qhe_fn]; rw [hhe1]
          have hqBC0 : qBC_fn (0, x) = qa_fn x := by
            dsimp only [qBC_fn]; rw [hqhv0, hqhe0]; exact Prod.ext (by ring) (by ring)
          have hqBC1 : qBC_fn (1, x) = qb_fn x := by
            dsimp only [qBC_fn]; rw [hqhv1, hqhe1]; exact Prod.ext (by ring) (by ring)
          dsimp only [F_2BC]
          rw [hqBC0, hqBC1]
          exact ⟨hRight_Φv _ hw₁_Pv, hRight_Φv _ (hFib_Pv _)⟩
        · have hle_le : sd2SimpWeight K₀ e (sd2BaryProj K₀ V_S₀ x) ≤
              (1 / 6 : ℝ) * sd2SimpWeight K₀ {v} (sd2BaryProj K₀ V_S₀ x) := le_of_not_ge hBC
          rw [hEq_2Cin ⟨⟨h0_I, hx⟩, hlf_le, hle_le⟩, hEq_2Cin ⟨⟨h1_I, hx⟩, hlf_le, hle_le⟩]
          dsimp only [F_2Cin]
          rw [hqhv0, hqhv1]
          exact ⟨hRight_Φv _ hw₁_Pv, hRight_Φv _ (hFib_Pv _)⟩

    
    let S_lo : Set (ℝ × (Fin K₁.n → ℝ)) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ X_p
    let S_hi : Set (ℝ × (Fin K₁.n → ℝ)) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ X_p
    have hClosed_Slo : IsClosed S_lo := isClosed_Icc.prod hClosed_Xp
    have hClosed_Shi : IsClosed S_hi := isClosed_Icc.prod hClosed_Xp
    have hUnion_Hp : S_lo ∪ S_hi = I ×ˢ X_p := by
      ext ⟨s, x⟩
      simp only [S_lo, S_hi, I, Set.mem_union, Set.mem_prod, Set.mem_Icc]
      constructor
      · rintro (⟨⟨hs0, hs1⟩, hx⟩ | ⟨⟨hs0, hs1⟩, hx⟩) <;> exact ⟨⟨by linarith, by linarith⟩, hx⟩
      · rintro ⟨⟨hs0, hs1⟩, hx⟩
        by_cases hle : s ≤ 1 / 2
        · exact Or.inl ⟨⟨hs0, hle⟩, hx⟩
        · exact Or.inr ⟨⟨by linarith, hs1⟩, hx⟩
    let G_lo : ℝ × (Fin K₁.n → ℝ) → (Fin K₁.n → ℝ) := fun q =>
      let w₀ := sd2BaryProj K₀ V_S₀ q.2
      let w₁ := sd2BaryFiber K₀ V_S₀ q.2
      let w₀p := sd2FlagBaseCrush K₀ v e f w₀
      (1 / 2 : ℝ) • ((1 - 2 * q.1) • w₀ + (2 * q.1) • w₀p) + (1 / 2 : ℝ) • w₁
    let G_hi : ℝ × (Fin K₁.n → ℝ) → (Fin K₁.n → ℝ) := fun q =>
      (1 / 2 : ℝ) • sd2FlagBaseCrush K₀ v e f (sd2BaryProj K₀ V_S₀ q.2) +
        (1 / 2 : ℝ) • W₁_uncurry (2 * q.1 - 1, q.2)
    have hCont_Glo : Continuous G_lo := by
      have hw₀_c : Continuous (fun q : ℝ × (Fin K₁.n → ℝ) => sd2BaryProj K₀ V_S₀ q.2) :=
        hCont_proj'.comp continuous_snd
      have hw₁_c : Continuous (fun q : ℝ × (Fin K₁.n → ℝ) => sd2BaryFiber K₀ V_S₀ q.2) :=
        hCont_fib'.comp continuous_snd
      have hw₀p_c : Continuous (fun q : ℝ × (Fin K₁.n → ℝ) =>
          sd2FlagBaseCrush K₀ v e f (sd2BaryProj K₀ V_S₀ q.2)) :=
        hCont_crush.comp hw₀_c
      have hc1 : Continuous (fun q : ℝ × (Fin K₁.n → ℝ) => (1 : ℝ) - 2 * q.1) :=
        continuous_const.sub ((continuous_const : Continuous fun _ => (2 : ℝ)).mul continuous_fst)
      have hc2 : Continuous (fun q : ℝ × (Fin K₁.n → ℝ) => (2 : ℝ) * q.1) :=
        (continuous_const : Continuous fun _ => (2 : ℝ)).mul continuous_fst
      have hchalf : Continuous (fun _ : ℝ × (Fin K₁.n → ℝ) => (1 / 2 : ℝ)) := continuous_const
      exact (hchalf.smul ((hc1.smul hw₀_c).add (hc2.smul hw₀p_c))).add (hchalf.smul hw₁_c)
    have hCont_Ghi : ContinuousOn G_hi S_hi := by
      have hreparam : ContinuousOn (fun q : ℝ × (Fin K₁.n → ℝ) => (2 * q.1 - 1, q.2)) S_hi :=
        (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
          continuous_snd).continuousOn
      have hreparam_maps : Set.MapsTo (fun q : ℝ × (Fin K₁.n → ℝ) => (2 * q.1 - 1, q.2))
          S_hi S2_dom := by
        rintro ⟨s, x⟩ ⟨⟨hs0, hs1⟩, hx⟩
        exact ⟨⟨by linarith, by linarith⟩, hx⟩
      have hchalf : ContinuousOn (fun _ : ℝ × (Fin K₁.n → ℝ) => (1 / 2 : ℝ)) S_hi :=
        continuousOn_const
      exact (hchalf.smul
          (hCont_crush.comp (hCont_proj'.comp continuous_snd)).continuousOn).add
        (hchalf.smul (hCont_W₁.comp hreparam hreparam_maps))
    have hEq_Slo : Set.EqOn H_p G_lo S_lo := by
      rintro ⟨s, x⟩ ⟨⟨_, hs1⟩, _⟩
      dsimp only [H_p, sd2FlagHomotopy]
      exact if_pos hs1
    have hEq_Shi : Set.EqOn H_p G_hi S_hi := by
      rintro ⟨s, x⟩ ⟨⟨hs0, _⟩, hx⟩
      dsimp only [H_p, sd2FlagHomotopy]
      by_cases hle : s ≤ 1 / 2
      · rw [if_pos hle]
        have hs_eq : s = 1 / 2 := le_antisymm hle hs0
        dsimp only [G_hi]
        rw [hs_eq, show (2 : ℝ) * (1 / 2) - 1 = 0 by ring,
            show (2 : ℝ) * (1 / 2) = 1 by ring, (hW₁_end x hx).1]
        simp [one_smul]
      · exact if_neg hle
    have hCont_Hp : ContinuousOn H_p (I ×ˢ X_p) := by
      rw [← hUnion_Hp]
      exact (hCont_Glo.continuousOn.congr hEq_Slo).union_of_isClosed
        (hCont_Ghi.congr hEq_Shi) hClosed_Slo hClosed_Shi

    refine ⟨hClosed_Xp, hCont_jp.continuousOn, hMaps_jp, hCont_Hp, ?_, ?_⟩
    · intro s hs x hx
      dsimp only [H_p, sd2FlagHomotopy]
      by_cases hle : s ≤ 1 / 2
      · rw [if_pos hle]
        obtain ⟨_, _, _, _, hw₀'_Δ, hw₀'_supp, _, _⟩ := hBary _ hx.2
        exact hStage1' x hx.1 _ (hJoin_f _ hw₀'_Δ).1 hw₀'_supp
          (2 * s) ⟨by linarith [hs.1], by linarith⟩
      · rw [if_neg hle]
        exact hW₁_sheet (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩ x hx
    · intro x hx
      constructor
      · dsimp only [H_p, sd2FlagHomotopy]
        rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        simp only [mul_zero, sub_zero, one_smul, zero_smul, add_zero]
        exact (hBackFib x hx.1 hx.2).1.symm
      · dsimp only [H_p, sd2FlagHomotopy, j_p, sd2FlagSection]
        have hEnd1 : sd2FlagStage2Fiber K₀ V_S₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv
            v e f 1 x = w₁p_fn (sd2BaryProj K₀ V_S₀ x) := (hW₁_end x hx).2
        rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2)),
            show (2 : ℝ) * 1 - 1 = 1 by ring, hEnd1]

  
  have hOverlap : ∀ (v₁ v₂ : Fin K₀.n) (e₁ e₂ f₁ f₂ : Finset (Fin K₀.n)),
      IsSd2SingleFlagSpec K₀ V_S₀ sideOfSimp sgn w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v₁ e₁ f₁ →
      IsSd2SingleFlagSpec K₀ V_S₀ sideOfSimp sgn w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v₂ e₂ f₂ →
      HasSd2FlagBaseCrushProps K₀ V_S₀ v₁ e₁ f₁ →
      HasSd2FlagBaseCrushProps K₀ V_S₀ v₂ e₂ f₂ →
      (∀ w₀ ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v₁ e₁ f₁) ∩
              simplexCarrier K₁.n (sd2FlagSet K₀ v₂ e₂ f₂),
        sd2FlagSection K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v₁ e₁ f₁ w₀ =
          sd2FlagSection K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v₂ e₂ f₂ w₀) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn,
        sd2BaryProj K₀ V_S₀ x ∈
          simplexCarrier K₁.n (sd2FlagSet K₀ v₁ e₁ f₁) ∩
          simplexCarrier K₁.n (sd2FlagSet K₀ v₂ e₂ f₂) →
        sd2FlagHomotopy K₀ V_S₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v₁ e₁ f₁ (s, x) =
          sd2FlagHomotopy K₀ V_S₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v₂ e₂ f₂ (s, x)) := by
    intro v₁ v₂ e₁ e₂ f₁ f₂ hSpec₁ hSpec₂ hCrush₁ hCrush₂
    obtain ⟨_, _, hFib₁_A, hFib₁_BC⟩ := hFiberEval v₁ e₁ f₁ hSpec₁ hCrush₁
    obtain ⟨_, _, hFib₂_A, hFib₂_BC⟩ := hFiberEval v₂ e₂ f₂ hSpec₂ hCrush₂
    have hPointwise : ∀ w₀ ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v₁ e₁ f₁) ∩
            simplexCarrier K₁.n (sd2FlagSet K₀ v₂ e₂ f₂),
        sd2FlagBaseCrush K₀ v₁ e₁ f₁ w₀ = sd2FlagBaseCrush K₀ v₂ e₂ f₂ w₀ ∧
        sd2FlagFiberMap K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v₁ e₁ f₁ w₀ =
          sd2FlagFiberMap K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v₂ e₂ f₂ w₀ := by
      intro w₀ hw₀
      obtain ⟨hm_v, hm_e, hm_f⟩ := hCoordMatch v₁ v₂ e₁ e₂ f₁ f₂
        hSpec₁.2.2.1 hSpec₁.2.2.2.1 hSpec₁.2.2.2.2.1 hSpec₁.2.2.2.2.2.1 hSpec₁.2.2.2.2.2.2.1
        hSpec₂.2.2.1 hSpec₂.2.2.2.1 hSpec₂.2.2.2.2.1 hSpec₂.2.2.2.2.2.1 hSpec₂.2.2.2.2.2.2.1
        w₀ hw₀
      obtain ⟨hlv0, hle0, hlf0, hsum3, _, _, _, _⟩ := hCrush₁.2.2.2.2.2 w₀ hw₀.1
      have hlv_eq : sd2SimpWeight K₀ {v₁} w₀ = sd2SimpWeight K₀ {v₂} w₀ := by
        rcases hm_v with ⟨h1, h2⟩ | rfl
        · rw [h1, h2]
        · rfl
      have hle_eq : sd2SimpWeight K₀ e₁ w₀ = sd2SimpWeight K₀ e₂ w₀ := by
        rcases hm_e with ⟨h1, h2⟩ | rfl
        · rw [h1, h2]
        · rfl
      have hlf_eq : sd2SimpWeight K₀ f₁ w₀ = sd2SimpWeight K₀ f₂ w₀ := by
        rcases hm_f with ⟨h1, h2⟩ | rfl
        · rw [h1, h2]
        · rfl
      have hv_of_pos : 0 < sd2SimpWeight K₀ {v₁} w₀ → v₁ = v₂ := by
        intro hpos
        rcases hm_v with ⟨h0, _⟩ | hEq
        · linarith
        · exact hEq
      have he_of_pos : 0 < sd2SimpWeight K₀ e₁ w₀ → e₁ = e₂ := by
        intro hpos
        rcases hm_e with ⟨h0, _⟩ | hEq
        · linarith
        · exact hEq
      have hf_of_pos : 0 < sd2SimpWeight K₀ f₁ w₀ → f₁ = f₂ := by
        intro hpos
        rcases hm_f with ⟨h0, _⟩ | hEq
        · linarith
        · exact hEq
      have hBase_eq : sd2FlagBaseCrush K₀ v₁ e₁ f₁ w₀ = sd2FlagBaseCrush K₀ v₂ e₂ f₂ w₀ := by
        dsimp only [sd2FlagBaseCrush]
        rw [← hlv_eq, ← hle_eq, ← hlf_eq]
        congr 1
        · congr 1
          · rcases hm_v with ⟨h0, _⟩ | rfl
            · rw [h0, zero_div, zero_smul, zero_smul]
            · rfl
          · rcases hm_e with ⟨h0, _⟩ | rfl
            · have het0 : max (0 : ℝ) (sd2SimpWeight K₀ e₁ w₀ - (1 / 3 : ℝ) * sd2SimpWeight K₀ {v₁} w₀) = 0 :=
                max_eq_left (by linarith)
              rw [het0, zero_div, zero_smul, zero_smul]
            · rfl
        · rcases hm_f with ⟨h0, _⟩ | rfl
          · have hft0 : max (0 : ℝ) ((4 / 3 : ℝ) * sd2SimpWeight K₀ f₁ w₀ - 1 / 3) = 0 :=
              max_eq_left (by linarith)
            rw [hft0, zero_div, zero_smul, zero_smul]
          · rfl
      refine ⟨hBase_eq, ?_⟩
      by_cases hA : (1 / 4 : ℝ) ≤ sd2SimpWeight K₀ f₁ w₀
      · have hA₂ : (1 / 4 : ℝ) ≤ sd2SimpWeight K₀ f₂ w₀ := hlf_eq ▸ hA
        have hf_eq' : f₁ = f₂ := hf_of_pos (by linarith)
        rw [hFib₁_A w₀ hw₀.1 hA, hFib₂_A w₀ hw₀.2 hA₂, hf_eq']
      · have hlf_le : sd2SimpWeight K₀ f₁ w₀ ≤ 1 / 4 := le_of_not_ge hA
        have hlf_le₂ : sd2SimpWeight K₀ f₂ w₀ ≤ 1 / 4 := hlf_eq ▸ hlf_le
        by_cases hBC : (1 / 6 : ℝ) * sd2SimpWeight K₀ {v₁} w₀ ≤ sd2SimpWeight K₀ e₁ w₀
        · have hBC₂ : (1 / 6 : ℝ) * sd2SimpWeight K₀ {v₂} w₀ ≤ sd2SimpWeight K₀ e₂ w₀ := by
            rwa [← hlv_eq, ← hle_eq]
          have hle_pos : 0 < sd2SimpWeight K₀ e₁ w₀ := by linarith
          have he_eq' : e₁ = e₂ := he_of_pos hle_pos
          rw [(hFib₁_BC w₀ hw₀.1 hlf_le hBC).1, (hFib₂_BC w₀ hw₀.2 hlf_le₂ hBC₂).1,
              ← hlf_eq, he_eq']
          rcases hm_f with ⟨hf0, _⟩ | rfl
          · simp [sd2EdgeJoinPath, hf0]
          · rfl
        · have hlv_pos : 0 < sd2SimpWeight K₀ {v₁} w₀ := by linarith
          have hv_eq' : v₁ = v₂ := hv_of_pos hlv_pos
          subst hv_eq'
          dsimp only [sd2FlagFiberMap]
          rw [← hle_eq, ← hlf_eq]
          congr 1
          have hp_term :
              max (0 : ℝ) (min 1 (4 * sd2SimpWeight K₀ f₁ w₀)) • Φ_vert_inv v₁ (w_tri f₁) =
              max (0 : ℝ) (min 1 (4 * sd2SimpWeight K₀ f₁ w₀)) • Φ_vert_inv v₁ (w_tri f₂) := by
            rcases hm_f with ⟨hf0, _⟩ | rfl
            · simp [hf0]
            · rfl
          have hg_term :
              max (0 : ℝ) (min 1 ((7 * sd2SimpWeight K₀ e₁ w₀) /
                max (3 / 4 : ℝ) (1 - sd2SimpWeight K₀ f₁ w₀))) •
                Φ_vert_inv v₁ (sd2EdgeJoinPath K₀ w_tri α_edge α_edge_inv e₁ f₁
                  (max (0 : ℝ) (min 1 (4 * sd2SimpWeight K₀ f₁ w₀)))) =
              max (0 : ℝ) (min 1 ((7 * sd2SimpWeight K₀ e₁ w₀) /
                max (3 / 4 : ℝ) (1 - sd2SimpWeight K₀ f₁ w₀))) •
                Φ_vert_inv v₁ (sd2EdgeJoinPath K₀ w_tri α_edge α_edge_inv e₂ f₂
                  (max (0 : ℝ) (min 1 (4 * sd2SimpWeight K₀ f₁ w₀)))) := by
            rcases hm_e with ⟨he0, _⟩ | rfl
            · simp [he0]
            · congr 2
              rcases hm_f with ⟨hf0, _⟩ | rfl
              · simp [sd2EdgeJoinPath, hf0]
              · rfl
          have hp1 := congrArg Prod.fst hp_term
          have hp2 := congrArg Prod.snd hp_term
          have hg1 := congrArg Prod.fst hg_term
          have hg2 := congrArg Prod.snd hg_term
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp1 hp2 hg1 hg2
          exact Prod.ext (by rw [hp1, hg1]) (by rw [hp2, hg2])

    refine ⟨fun w₀ hw₀ => ?_, fun s hs x hx hw₀ => ?_⟩
    · obtain ⟨hB, hF⟩ := hPointwise w₀ hw₀
      dsimp only [sd2FlagSection]
      rw [hB, hF]
    · obtain ⟨hB, hF⟩ := hPointwise (sd2BaryProj K₀ V_S₀ x) hw₀
      dsimp only [sd2FlagHomotopy]
      rw [hB]
      by_cases hle : s ≤ 1 / 2
      · rw [if_pos hle, if_pos hle]
      · rw [if_neg hle, if_neg hle]
        congr 2
        let w₀ := sd2BaryProj K₀ V_S₀ x
        let t := 2 * s - 1
        have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
        obtain ⟨hm_v, hm_e, hm_f⟩ := hCoordMatch v₁ v₂ e₁ e₂ f₁ f₂
          hSpec₁.2.2.1 hSpec₁.2.2.2.1 hSpec₁.2.2.2.2.1 hSpec₁.2.2.2.2.2.1 hSpec₁.2.2.2.2.2.2.1
          hSpec₂.2.2.1 hSpec₂.2.2.2.1 hSpec₂.2.2.2.2.1 hSpec₂.2.2.2.2.2.1 hSpec₂.2.2.2.2.2.2.1
          w₀ hw₀
        obtain ⟨hlv0, hle0, hlf0, hsum3, _, _, _, _⟩ := hCrush₁.2.2.2.2.2 w₀ hw₀.1
        have hlv_eq : sd2SimpWeight K₀ {v₁} w₀ = sd2SimpWeight K₀ {v₂} w₀ := by
          rcases hm_v with ⟨h1, h2⟩ | rfl
          · rw [h1, h2]
          · rfl
        have hle_eq : sd2SimpWeight K₀ e₁ w₀ = sd2SimpWeight K₀ e₂ w₀ := by
          rcases hm_e with ⟨h1, h2⟩ | rfl
          · rw [h1, h2]
          · rfl
        have hlf_eq : sd2SimpWeight K₀ f₁ w₀ = sd2SimpWeight K₀ f₂ w₀ := by
          rcases hm_f with ⟨h1, h2⟩ | rfl
          · rw [h1, h2]
          · rfl
        dsimp only [sd2FlagStage2Fiber]
        change (if (1 / 4 : ℝ) ≤ sd2SimpWeight K₀ f₁ w₀ then _ else _) =
          (if (1 / 4 : ℝ) ≤ sd2SimpWeight K₀ f₂ w₀ then _ else _)
        rw [← hlf_eq]
        by_cases hA : (1 / 4 : ℝ) ≤ sd2SimpWeight K₀ f₁ w₀
        · rw [if_pos hA, if_pos hA]
          rcases hm_f with ⟨hf0, _⟩ | rfl
          · linarith
          · rfl
        · rw [if_neg hA, if_neg hA, ← hlv_eq, ← hle_eq]
          by_cases hBC : (1 / 6 : ℝ) * sd2SimpWeight K₀ {v₁} w₀ ≤ sd2SimpWeight K₀ e₁ w₀
          · rw [if_pos hBC, if_pos hBC]
            have hle_pos : 0 < sd2SimpWeight K₀ e₁ w₀ := by linarith
            have he_eq' : e₁ = e₂ := by
              rcases hm_e with ⟨he0, _⟩ | hEq
              · linarith
              · exact hEq
            subst he_eq'
            rcases hm_v with ⟨hv0, _⟩ | rfl
            · 
              have hle_gt : (3 / 4 : ℝ) < sd2SimpWeight K₀ e₁ w₀ := by linarith
              have hdenom_eq : max (1 / 4 : ℝ) (3 * sd2SimpWeight K₀ e₁ w₀) =
                  3 * sd2SimpWeight K₀ e₁ w₀ := max_eq_right (by linarith)
              have hdiv_ge : 1 ≤ (6 * sd2SimpWeight K₀ e₁ w₀ - sd2SimpWeight K₀ {v₁} w₀) /
                  max (1 / 4 : ℝ) (3 * sd2SimpWeight K₀ e₁ w₀) := by
                rw [hdenom_eq, hv0, le_div_iff₀ (by linarith)]
                linarith
              have hθ_one : max (0 : ℝ) (min 1
                  ((6 * sd2SimpWeight K₀ e₁ w₀ - sd2SimpWeight K₀ {v₁} w₀) /
                    max (1 / 4 : ℝ) (3 * sd2SimpWeight K₀ e₁ w₀))) = 1 := by
                rw [min_eq_left hdiv_ge, max_eq_right zero_le_one]
              rcases hSpec₁ with ⟨_, _, _, _, _, _, _, _, hPe_Pv₁,
                _, _, hMaps_αe₁, hMaps_αe_inv₁, _, _,
                _, _, _, _, _, hRight_Φv₁, _, _, _, hBack₁⟩
              rcases hSpec₂ with ⟨_, _, _, _, _, _, _, _, hPe_Pv₂,
                _, _, _, _, _, _,
                _, _, _, _, _, hRight_Φv₂, _, _, _, _⟩
              have hw₁_Pe : sd2BaryFiber K₀ V_S₀ x ∈
                  sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e₁ :=
                (hBack₁ x hx hw₀.1).2.2.1 (Or.inl hle_pos)
              have hw₁p_Pe : sd2FlagFiberMap K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv
                  v₁ e₁ f₁ w₀ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e₁ :=
                (hFib₁_BC w₀ hw₀.1 (le_of_not_ge hA) hBC).2
              let he_val := sd2EdgeLerp K₀ α_edge α_edge_inv e₁ t (sd2BaryFiber K₀ V_S₀ x)
                (sd2FlagFiberMap K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv v₁ e₁ f₁ w₀)
              have hhe_Pe : he_val ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e₁ :=
                hMaps_αe₁ (hIcc_lerp ht (hMaps_αe_inv₁ hw₁_Pe) (hMaps_αe_inv₁ hw₁p_Pe))
              dsimp only [w₀, t] at *
              rw [← hF]
              have hmul₁ : ∀ a b : ℝ, (1 - (1 : ℝ)) * a + 1 * b = b :=
                fun _ _ => by ring
              simp only [hθ_one, hmul₁, Prod.mk.eta]
              rw [hRight_Φv₁ _ (hPe_Pv₁ hhe_Pe), hRight_Φv₂ _ (hPe_Pv₂ hhe_Pe)]
            · rw [hF]
          · rw [if_neg hBC, if_neg hBC]
            have hlv_pos : 0 < sd2SimpWeight K₀ {v₁} w₀ := by linarith
            have hv_eq' : v₁ = v₂ := by
              rcases hm_v with ⟨hv0, _⟩ | hEq
              · linarith
              · exact hEq
            subst hv_eq'
            rw [hF]

  
  let F_flags : Finset (Fin K₀.n × Finset (Fin K₀.n) × Finset (Fin K₀.n)) :=
    (S₀.toFinset.image dTriFinset).biUnion (fun f =>
      (f.powersetCard 2).biUnion (fun e =>
        e.image (fun v => (v, e, f))))

  have hFlag_mem_iff : ∀ p : Fin K₀.n × Finset (Fin K₀.n) × Finset (Fin K₀.n),
      p ∈ F_flags ↔
        ∃ τ ∈ S₀, dTriFinset τ = p.2.2 ∧ p.2.1 ⊆ p.2.2 ∧ p.2.1.card = 2 ∧ p.1 ∈ p.2.1 := by
    intro ⟨v, e, f⟩
    simp only [F_flags, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset,
      Finset.mem_powersetCard, Prod.mk.injEq]
    constructor
    · rintro ⟨f', ⟨τ, hτ, rfl⟩, e', ⟨he'_sub, he'_card⟩, v', hv', rfl, rfl, rfl⟩
      exact ⟨τ, hτ, rfl, he'_sub, he'_card, hv'⟩
    · rintro ⟨τ, hτ, rfl, he_sub, he_card, hv⟩
      exact ⟨dTriFinset τ, ⟨τ, hτ, rfl⟩, e, ⟨he_sub, he_card⟩, v, hv, rfl, rfl, rfl⟩

  have hSpecOf : ∀ p ∈ F_flags,
      IsSd2SingleFlagSpec K₀ V_S₀ sideOfSimp sgn w_tri α_edge α_edge_inv
        Φ_vert Φ_vert_inv p.1 p.2.1 p.2.2 := by
    intro p hp
    obtain ⟨τ, hτ, hf_eq, he_sub, he_card, hv⟩ := (hFlag_mem_iff p).mp hp
    rw [← hf_eq] at he_sub ⊢
    obtain ⟨hv_s, he_s, hf_s, hf_card, _hf_sub, hrest⟩ :=
      hFlagAtlas τ hτ p.2.1 p.1 he_sub he_card hv
    exact ⟨hClosed_X, hStage1, hv_s, he_s, hf_s, he_card, hf_card, hrest⟩

  have hCrushOf : ∀ p ∈ F_flags, HasSd2FlagBaseCrushProps K₀ V_S₀ p.1 p.2.1 p.2.2 := by
    intro p hp
    have hSp := hSpecOf p hp
    exact hCrushProps p.1 p.2.1 p.2.2
      hSp.2.2.1 hSp.2.2.2.1 hSp.2.2.2.2.1 hSp.2.2.2.2.2.1 hSp.2.2.2.2.2.2.1

  let Δ_cov : (Fin K₀.n × Finset (Fin K₀.n) × Finset (Fin K₀.n)) → Set (Fin K₁.n → ℝ) :=
    fun p => simplexCarrier K₁.n (sd2FlagSet K₀ p.1 p.2.1 p.2.2)
  let X_cov : (Fin K₀.n × Finset (Fin K₀.n) × Finset (Fin K₀.n)) → Set (Fin K₁.n → ℝ) :=
    fun p => {x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn | sd2BaryProj K₀ V_S₀ x ∈ Δ_cov p}

  have hCover_B : sd2BaryBase K₀ V_S₀ = ⋃ p ∈ F_flags, Δ_cov p := by
    ext w₀
    simp only [Set.mem_iUnion]
    constructor
    · intro hw₀
      obtain ⟨τ, hτ, e, v, he_sub, he_card, hv, hw₀_Δ⟩ := hBaseCover w₀ hw₀
      refine ⟨(v, e, dTriFinset τ), ?_, hw₀_Δ⟩
      exact (hFlag_mem_iff (v, e, dTriFinset τ)).mpr ⟨τ, hτ, rfl, he_sub, he_card, hv⟩
    · rintro ⟨p, hp, hw₀_Δ⟩
      have hSp := hSpecOf p hp
      exact (hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w₀ hw₀_Δ).1

  have hCover_X : sd2BarySheet K₀ V_S₀ sideOfSimp sgn = ⋃ p ∈ F_flags, X_cov p := by
    ext x
    simp only [X_cov, Set.mem_iUnion]
    constructor
    · intro hx
      have hw₀_B : sd2BaryProj K₀ V_S₀ x ∈ sd2BaryBase K₀ V_S₀ := hMaps_proj hx
      rw [hCover_B, Set.mem_iUnion] at hw₀_B
      rcases hw₀_B with ⟨p, hw₀_B⟩
      rw [Set.mem_iUnion] at hw₀_B
      rcases hw₀_B with ⟨hp, hw₀_Δ⟩
      exact ⟨p, hp, hx, hw₀_Δ⟩
    · rintro ⟨p, _, hx, _⟩
      exact hx

  have hCover_prod : Set.Icc (0 : ℝ) 1 ×ˢ sd2BarySheet K₀ V_S₀ sideOfSimp sgn =
      ⋃ p ∈ F_flags, (Set.Icc (0 : ℝ) 1 ×ˢ X_cov p) := by
    rw [hCover_X]
    ext ⟨s, x⟩
    simp only [Set.mem_prod, Set.mem_iUnion]
    constructor
    · rintro ⟨hs, p, hp, hx⟩
      exact ⟨p, hp, hs, hx⟩
    · rintro ⟨p, hp, hs, hx⟩
      exact ⟨hs, p, hp, hx⟩

  obtain ⟨j_bary, _, hCont_jb_U, hEq_jb⟩ := hPaste F_flags Δ_cov
    (fun p => sd2FlagSection K₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv p.1 p.2.1 p.2.2) 0
    (fun p _ => hClosed_simp _)
    (fun p hp => (hSingleValid p.1 p.2.1 p.2.2 (hSpecOf p hp) (hCrushOf p hp)).2.1)
    (fun p₁ hp₁ p₂ hp₂ w₀ hw₀ =>
      (hOverlap p₁.1 p₂.1 p₁.2.1 p₂.2.1 p₁.2.2 p₂.2.2
        (hSpecOf p₁ hp₁) (hSpecOf p₂ hp₂) (hCrushOf p₁ hp₁) (hCrushOf p₂ hp₂)).1 w₀ hw₀)

  obtain ⟨H_bary, _, hCont_Hb_U, hEq_Hb⟩ := hPaste F_flags
    (fun p => Set.Icc (0 : ℝ) 1 ×ˢ X_cov p)
    (fun p => sd2FlagHomotopy K₀ V_S₀ w_tri α_edge α_edge_inv Φ_vert Φ_vert_inv p.1 p.2.1 p.2.2) 0
    (fun p hp => isClosed_Icc.prod
      (hSingleValid p.1 p.2.1 p.2.2 (hSpecOf p hp) (hCrushOf p hp)).1)
    (fun p hp => (hSingleValid p.1 p.2.1 p.2.2 (hSpecOf p hp) (hCrushOf p hp)).2.2.2.1)
    (fun p₁ hp₁ p₂ hp₂ q ⟨⟨hs, hx, hΔ₁⟩, ⟨_, _, hΔ₂⟩⟩ =>
      (hOverlap p₁.1 p₂.1 p₁.2.1 p₂.2.1 p₁.2.2 p₂.2.2
        (hSpecOf p₁ hp₁) (hSpecOf p₂ hp₂) (hCrushOf p₁ hp₁) (hCrushOf p₂ hp₂)).2
        q.1 hs q.2 hx ⟨hΔ₁, hΔ₂⟩)

  refine ⟨j_bary, H_bary, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hCover_B]
    exact hCont_jb_U
  · intro w₀ hw₀
    rw [hCover_B, Set.mem_iUnion] at hw₀
    rcases hw₀ with ⟨p, hw₀⟩
    rw [Set.mem_iUnion] at hw₀
    rcases hw₀ with ⟨hp, hw₀_Δ⟩
    rw [hEq_jb p hp w₀ hw₀_Δ]
    exact (hSingleValid p.1 p.2.1 p.2.2 (hSpecOf p hp) (hCrushOf p hp)).2.2.1 hw₀_Δ
  · rw [hCover_prod]
    exact hCont_Hb_U
  · intro s hs x hx
    rw [hCover_X, Set.mem_iUnion] at hx
    rcases hx with ⟨p, hx⟩
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨hp, hx_p⟩
    rw [hEq_Hb p hp (s, x) ⟨hs, hx_p⟩]
    exact (hSingleValid p.1 p.2.1 p.2.2 (hSpecOf p hp) (hCrushOf p hp)).2.2.2.2.1 s hs x hx_p
  · intro x hx
    have hx' : x ∈ ⋃ p ∈ F_flags, X_cov p := hCover_X ▸ hx
    rw [Set.mem_iUnion] at hx'
    rcases hx' with ⟨p, hx'⟩
    rw [Set.mem_iUnion] at hx'
    rcases hx' with ⟨hp, hx_p⟩
    have h0_I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1_I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    obtain ⟨h0, h1⟩ := (hSingleValid p.1 p.2.1 p.2.2 (hSpecOf p hp) (hCrushOf p hp)).2.2.2.2.2
      x hx_p
    rw [hEq_Hb p hp (0, x) ⟨h0_I, hx_p⟩, hEq_Hb p hp (1, x) ⟨h1_I, hx_p⟩,
        hEq_jb p hp (sd2BaryProj K₀ V_S₀ x) hx_p.2]
    exact ⟨h0, h1⟩


theorem sd2_barycentric_sheet_retract_and_loop_lift : ∀ (hCombDisk : CombDisk2SquareParamProp)
      (h_tilde Φ_step : R3 → R3) (Y_m : Set R3)
      (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ : ℝ) (K : List AnnTri3)
      (c_shell c_slit η₀ R_box ε_top ε_bot : ℝ)
      (Ψ_K Φ_bic f₂_fn : R3 → ℝ) (π₀ ρ_out : R3 → R3)
      (cells_core cells_MK : List PolyCell3)
      (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cellsOfTet₁ : (Fin (combSd K₀).n × Fin (combSd K₀).n ×
                      Fin (combSd K₀).n × Fin (combSd K₀).n) → List PolyCell3)
      (planes_1 planes_2 : List (R3 × ℝ)) (G₁ : R3 → ℝ)
      (sgn : ℝ),
      Continuous h_tilde →
      Function.Injective h_tilde →
      (∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i)) →
      0 < δ_r → 4 * δ_r ≤ r₀ → 0 < μ_r → 2 * μ_r ≤ δ_r →
      0 < ℓ_a → ℓ_a < ℓ_b → ℓ_b < ℓ₁' → ℓ₁' < ℓ₂ →
      (sgn = 1 ∨ sgn = -1) →
      IsPreconnected {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ₂} →
      IsSd2CoreSlitBundle h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
        c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
        cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ →
      IsSd2PosetLinkBundle K₀ V_S₀ S₀ sideOfSimp sgn →
      (let W_core : Set R3 :=
         {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧
           |max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|) - r₀| ≤ c_shell};
       let F_core : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ₂};
       let Y_sgn : Set R3 := {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * c_slit};
       IsPreconnected Y_sgn ∧
       (∀ α : ℝ → R3, ContinuousOn α (Set.Icc (0 : ℝ) 1) → α 0 = α 1 →
         Set.MapsTo α (Set.Icc (0 : ℝ) 1) Y_sgn →
         IsNullhomotopicLoopIn F_core (π₀ ∘ α) →
         IsNullhomotopicLoopIn Y_sgn α)) :=
by
  intro hCombDisk h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
    c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
    cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ sgn
    _hCont_ht _hInj_ht _hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12
    hSgn hPre_F hBundle hPoset W_core F_core Y_sgn
  obtain ⟨hTet4, hTriS₀, hBaseCover, hCont_π, hMaps_π,
      φ_base_inv, Γ_inv, Γ_fwd,
      hCont_φinv, hMaps_φinv, hLeft_φ, _hRight_φ,
      hCont_Γinv, hMaps_Γinv, hCont_Γfwd, hMaps_Γfwd,
      hLeft_Γ, _hRight_Γ, hComm_π⟩ :=
    sd2_level_sheet_barycentric_homeo
      h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ sgn
      hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12 hSgn hBundle
  have hAtlas : IsSd2PosetParamAtlas K₀ V_S₀ S₀ sideOfSimp sgn :=
    sd2_poset_charts_and_join_chains hCombDisk K₀ V_S₀ S₀ sideOfSimp sgn
      hSgn hTet4 hTriS₀ hPoset
  obtain ⟨j_bary, H_bary, hCont_jb, hMaps_jb, hCont_Hb, hMaps_Hb, hEnd_Hb⟩ :=
    sd2_barycentric_three_zone_homotopy_inverse K₀ V_S₀ S₀ sideOfSimp sgn hAtlas hBaseCover
  let B_base : Set (Fin (combSd K₀).n → ℝ) := sd2BaryBase K₀ V_S₀
  let X_sheet : Set (Fin (combSd K₀).n → ℝ) := sd2BarySheet K₀ V_S₀ sideOfSimp sgn
  have hMaps_proj : Set.MapsTo (sd2BaryProj K₀ V_S₀) X_sheet B_base := hAtlas.2.2.1
  let j_sgn : R3 → R3 := fun z => Γ_fwd (j_bary (φ_base_inv z))
  let H_sgn : ℝ × R3 → R3 := fun q => Γ_fwd (H_bary (q.1, Γ_inv q.2))
  have hCont_j : ContinuousOn j_sgn F_core := by
    have h1 : ContinuousOn (fun z => j_bary (φ_base_inv z)) F_core :=
      hCont_jb.comp hCont_φinv hMaps_φinv
    have h1_maps : Set.MapsTo (fun z => j_bary (φ_base_inv z)) F_core X_sheet :=
      hMaps_jb.comp hMaps_φinv
    exact hCont_Γfwd.comp h1 h1_maps
  have hMaps_j : Set.MapsTo j_sgn F_core Y_sgn :=
    hMaps_Γfwd.comp (hMaps_jb.comp hMaps_φinv)
  have hCont_H : ContinuousOn H_sgn (Set.Icc (0 : ℝ) 1 ×ˢ Y_sgn) := by
    let g_prod : ℝ × R3 → ℝ × (Fin (combSd K₀).n → ℝ) := fun q => (q.1, Γ_inv q.2)
    have hg_cont : ContinuousOn g_prod (Set.Icc (0 : ℝ) 1 ×ˢ Y_sgn) :=
      continuous_fst.continuousOn.prodMk
        (hCont_Γinv.comp continuous_snd.continuousOn (fun _ hq => hq.2))
    have hg_maps : Set.MapsTo g_prod (Set.Icc (0 : ℝ) 1 ×ˢ Y_sgn)
        (Set.Icc (0 : ℝ) 1 ×ˢ X_sheet) :=
      fun _ hq => ⟨hq.1, hMaps_Γinv hq.2⟩
    have hHb_cont : ContinuousOn (fun q : ℝ × R3 => H_bary (g_prod q))
        (Set.Icc (0 : ℝ) 1 ×ˢ Y_sgn) :=
      hCont_Hb.comp hg_cont hg_maps
    have hHb_maps : Set.MapsTo (fun q : ℝ × R3 => H_bary (g_prod q))
        (Set.Icc (0 : ℝ) 1 ×ˢ Y_sgn) X_sheet :=
      fun q hq => hMaps_Hb q.1 hq.1 (Γ_inv q.2) (hMaps_Γinv hq.2)
    exact hCont_Γfwd.comp hHb_cont hHb_maps
  have hMaps_H : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Y_sgn, H_sgn (s, y) ∈ Y_sgn :=
    fun s hs y hy => hMaps_Γfwd (hMaps_Hb s hs (Γ_inv y) (hMaps_Γinv hy))
  have hEnd_H : ∀ y ∈ Y_sgn, H_sgn (0, y) = y ∧ H_sgn (1, y) = j_sgn (π₀ y) := by
    intro y hy
    have hx : Γ_inv y ∈ X_sheet := hMaps_Γinv hy
    obtain ⟨h0, h1⟩ := hEnd_Hb (Γ_inv y) hx
    constructor
    · dsimp only [H_sgn]
      rw [h0]
      exact hLeft_Γ y hy
    · dsimp only [H_sgn, j_sgn]
      rw [h1, hComm_π y hy, hLeft_φ (sd2BaryProj K₀ V_S₀ (Γ_inv y)) (hMaps_proj hx)]
  have hPre_Y : IsPreconnected Y_sgn := by
    rw [isPreconnected_iff_subset_of_disjoint_closed]
    intro U V hClosed_U hClosed_V hSub_UV hDisj_UV
    have hPre_J : IsPreconnected (j_sgn '' F_core) := hPre_F.image j_sgn hCont_j
    have hJ_sub_Y : j_sgn '' F_core ⊆ Y_sgn := hMaps_j.image_subset
    have hJ_sub_UV : j_sgn '' F_core ⊆ U ∪ V := Set.Subset.trans hJ_sub_Y hSub_UV
    have hJ_disj : (j_sgn '' F_core) ∩ (U ∩ V) = ∅ := by
      rw [← Set.subset_empty_iff, ← hDisj_UV]
      exact Set.inter_subset_inter_left (U ∩ V) hJ_sub_Y
    have hStep : ∀ {A B : Set R3}, IsClosed A → IsClosed B →
        Y_sgn ⊆ A ∪ B → Y_sgn ∩ (A ∩ B) = ∅ → j_sgn '' F_core ⊆ A → Y_sgn ⊆ A := by
      intro A B hCA hCB hYAB hYDisj hJA y hy
      let γ_y : ℝ → R3 := fun s => H_sgn (s, y)
      have hCont_γ : ContinuousOn γ_y (Set.Icc (0 : ℝ) 1) :=
        hCont_H.comp (continuous_id.continuousOn.prodMk continuous_const.continuousOn)
          (fun s hs => ⟨hs, hy⟩)
      have hPre_P : IsPreconnected (γ_y '' Set.Icc (0 : ℝ) 1) :=
        (convex_Icc (0 : ℝ) 1).isPreconnected.image γ_y hCont_γ
      have hP_sub_Y : γ_y '' Set.Icc (0 : ℝ) 1 ⊆ Y_sgn := by
        rintro _ ⟨s, hs, rfl⟩
        exact hMaps_H s hs y hy
      have hP_disj : (γ_y '' Set.Icc (0 : ℝ) 1) ∩ (A ∩ B) = ∅ := by
        rw [← Set.subset_empty_iff, ← hYDisj]
        exact Set.inter_subset_inter_left (A ∩ B) hP_sub_Y
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hy0 : y ∈ γ_y '' Set.Icc (0 : ℝ) 1 :=
        ⟨0, h0_mem, (hEnd_H y hy).1⟩
      have hy1_P : j_sgn (π₀ y) ∈ γ_y '' Set.Icc (0 : ℝ) 1 :=
        ⟨1, h1_mem, (hEnd_H y hy).2⟩
      have hy1_A : j_sgn (π₀ y) ∈ A :=
        hJA (Set.mem_image_of_mem j_sgn (hMaps_π hy))
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPre_P A B hCA hCB
          (Set.Subset.trans hP_sub_Y hYAB) hP_disj with hPA | hPB
      · exact hPA hy0
      · exfalso
        have hMemEmpty : j_sgn (π₀ y) ∈ (∅ : Set R3) := by
          rw [← hYDisj]
          exact ⟨hP_sub_Y hy1_P, hy1_A, hPB hy1_P⟩
        exact hMemEmpty
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPre_J U V hClosed_U hClosed_V
        hJ_sub_UV hJ_disj with hJU | hJV
    · left
      exact hStep hClosed_U hClosed_V hSub_UV hDisj_UV hJU
    · right
      have hSub_VU : Y_sgn ⊆ V ∪ U := by rwa [Set.union_comm]
      have hDisj_VU : Y_sgn ∩ (V ∩ U) = ∅ := by rwa [Set.inter_comm V U]
      exact hStep hClosed_V hClosed_U hSub_VU hDisj_VU hJV
  refine ⟨hPre_Y, ?_⟩
  intro α hCont_α hLoop_α hMaps_α hNull_F
  rcases hNull_F with ⟨H₀, hCont_H₀, hMaps_H₀, hEnd_H₀, hPer_H₀⟩
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  have h0_I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  let H₁ : ℝ × ℝ → R3 := fun q => H_sgn (3 * q.1, α q.2)
  let H₂ : ℝ × ℝ → R3 := fun q => j_sgn (H₀ (3 * q.1 - 1, q.2))
  let H₃ : ℝ × ℝ → R3 := fun q => H_sgn (3 - 3 * q.1, α 0)
  let H_lift : ℝ × ℝ → R3 := fun q =>
    if q.1 ≤ 1 / 3 then H₁ q
    else if q.1 ≤ 2 / 3 then H₂ q
    else H₃ q
  let S₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 3) ×ˢ I
  let S₂ : Set (ℝ × ℝ) := Set.Icc (1 / 3 : ℝ) (2 / 3) ×ˢ I
  let S₃ : Set (ℝ × ℝ) := Set.Icc (2 / 3 : ℝ) 1 ×ˢ I
  let S₁₂ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 / 3) ×ˢ I
  have hClosed_S₁ : IsClosed S₁ := isClosed_Icc.prod isClosed_Icc
  have hClosed_S₂ : IsClosed S₂ := isClosed_Icc.prod isClosed_Icc
  have hClosed_S₃ : IsClosed S₃ := isClosed_Icc.prod isClosed_Icc
  have hClosed_S₁₂ : IsClosed S₁₂ := isClosed_Icc.prod isClosed_Icc
  have hCont_H₁ : ContinuousOn H₁ S₁ := by
    refine hCont_H.comp
      ((continuous_const.mul continuous_fst).continuousOn.prodMk
        (hCont_α.comp continuous_snd.continuousOn (fun _ hq => hq.2))) ?_
    rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
    exact ⟨⟨by linarith, by linarith⟩, hMaps_α ht⟩
  have hCont_H₂ : ContinuousOn H₂ S₂ := by
    have hSub_cont : ContinuousOn (fun q : ℝ × ℝ => H₀ (3 * q.1 - 1, q.2)) S₂ := by
      refine hCont_H₀.comp
        (((continuous_const.mul continuous_fst).sub continuous_const).continuousOn.prodMk
          continuous_snd.continuousOn) ?_
      rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
      exact ⟨⟨by linarith, by linarith⟩, ht⟩
    refine hCont_j.comp hSub_cont ?_
    rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
    exact hMaps_H₀ (3 * s - 1) ⟨by linarith, by linarith⟩ t ht
  have hCont_H₃ : ContinuousOn H₃ S₃ := by
    refine hCont_H.comp
      ((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn.prodMk
        continuous_const.continuousOn) ?_
    rintro ⟨s, _⟩ ⟨⟨hs0, hs1⟩, _⟩
    exact ⟨⟨by linarith, by linarith⟩, hMaps_α h0_I⟩
  have hEq_S₁ : Set.EqOn H_lift H₁ S₁ := by
    rintro ⟨s, t⟩ ⟨⟨_, hs1⟩, _⟩
    dsimp only [H_lift]
    rw [if_pos hs1]
  have hEq_S₂ : Set.EqOn H_lift H₂ S₂ := by
    rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
    dsimp only [H_lift]
    by_cases hle : s ≤ 1 / 3
    · rw [if_pos hle]
      have hs_eq : s = 1 / 3 := le_antisymm hle hs0
      dsimp only [H₁, H₂]
      rw [hs_eq,
          show (3 : ℝ) * (1 / 3) - 1 = 0 by ring,
          show (3 : ℝ) * (1 / 3) = 1 by ring,
          (hEnd_H (α t) (hMaps_α ht)).2,
          (hEnd_H₀ t ht).1]
      rfl
    · rw [if_neg hle, if_pos hs1]
  have hEq_S₃ : Set.EqOn H_lift H₃ S₃ := by
    rintro ⟨s, t⟩ ⟨⟨hs0, _⟩, ht⟩
    dsimp only [H_lift]
    have hn1 : ¬ s ≤ 1 / 3 := by linarith
    rw [if_neg hn1]
    by_cases hle : s ≤ 2 / 3
    · rw [if_pos hle]
      have hs_eq : s = 2 / 3 := le_antisymm hle hs0
      dsimp only [H₂, H₃]
      rw [hs_eq,
          show (3 : ℝ) * (2 / 3) - 1 = 1 by ring,
          show (3 : ℝ) - 3 * (2 / 3) = 1 by ring,
          (hEnd_H₀ t ht).2]
      exact ((hEnd_H (α 0) (hMaps_α h0_I)).2).symm
    · rw [if_neg hle]
  have hUnion₁₂ : S₁ ∪ S₂ = S₁₂ := by
    ext ⟨s, t⟩
    simp only [S₁, S₂, S₁₂, Set.mem_union, Set.mem_prod, Set.mem_Icc]
    constructor
    · rintro (⟨⟨hs0, hs1⟩, ht⟩ | ⟨⟨hs0, hs1⟩, ht⟩) <;> exact ⟨⟨by linarith, by linarith⟩, ht⟩
    · rintro ⟨⟨hs0, hs1⟩, ht⟩
      by_cases hle : s ≤ 1 / 3
      · left; exact ⟨⟨hs0, hle⟩, ht⟩
      · right; exact ⟨⟨by linarith, hs1⟩, ht⟩
  have hUnion_all : S₁₂ ∪ S₃ = I ×ˢ I := by
    ext ⟨s, t⟩
    simp only [S₁₂, S₃, I, Set.mem_union, Set.mem_prod, Set.mem_Icc]
    constructor
    · rintro (⟨⟨hs0, hs1⟩, ht⟩ | ⟨⟨hs0, hs1⟩, ht⟩) <;> exact ⟨⟨by linarith, by linarith⟩, ht⟩
    · rintro ⟨⟨hs0, hs1⟩, ht⟩
      by_cases hle : s ≤ 2 / 3
      · left; exact ⟨⟨hs0, hle⟩, ht⟩
      · right; exact ⟨⟨by linarith, hs1⟩, ht⟩
  have hCont_S₁₂ : ContinuousOn H_lift S₁₂ := by
    rw [← hUnion₁₂]
    exact (hCont_H₁.congr hEq_S₁).union_of_isClosed (hCont_H₂.congr hEq_S₂) hClosed_S₁ hClosed_S₂
  have hCont_lift : ContinuousOn H_lift (I ×ˢ I) := by
    rw [← hUnion_all]
    exact hCont_S₁₂.union_of_isClosed (hCont_H₃.congr hEq_S₃) hClosed_S₁₂ hClosed_S₃
  refine ⟨H_lift, hCont_lift, ?_, ?_, ?_⟩
  · intro s hs t ht
    dsimp only [H_lift]
    split_ifs with h1 h2
    · exact hMaps_H (3 * s) ⟨by linarith [hs.1], by linarith⟩ (α t) (hMaps_α ht)
    · exact hMaps_j (hMaps_H₀ (3 * s - 1) ⟨by linarith, by linarith⟩ t ht)
    · exact hMaps_H (3 - 3 * s) ⟨by linarith [hs.2], by linarith⟩ (α 0) (hMaps_α h0_I)
  · intro t ht
    constructor
    · dsimp only [H_lift, H₁]
      rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 3), mul_zero]
      exact (hEnd_H (α t) (hMaps_α ht)).1
    · dsimp only [H_lift, H₃]
      rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 3)),
          if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 2 / 3)),
          show (3 : ℝ) - 3 * 1 = 0 by ring]
      exact (hEnd_H (α 0) (hMaps_α h0_I)).1
  · intro s hs
    dsimp only [H_lift, H₁, H₂, H₃]
    split_ifs with h1 h2
    · rw [hLoop_α]
    · rw [hPer_H₀ (3 * s - 1) ⟨by linarith, by linarith⟩]
    · rfl


theorem sd2_level_sheets_homotopy_and_euler_chi (hStar : SlicePolygonStarProp)
    (hWind : WindingEngineSpec)
    (hPunc : PuncturedCubeChartSpec)
    (hCutPlanes : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S' := cutSurfByPlanes planes S;
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S ∧
       (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S', ∀ p ∈ planes,
         (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y))))
    (hMeisters : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData Q ε tris ∧
        (ε = 1 →
          ∃ (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
            ParabolaHomeoData Q tris uTris Φ))
    (h_tilde Φ_step : R3 → R3) (Y_m : Set R3)
    (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ : ℝ) (K : List AnnTri3)
    (c_shell c_slit η₀ R_box ε_top ε_bot : ℝ)
    (Ψ_K Φ_bic f₂_fn : R3 → ℝ) (π₀ ρ_out : R3 → R3)
    (cells_core cells_MK : List PolyCell3)
    (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ)
    (cellsOfTet₁ : (Fin (combSd K₀).n × Fin (combSd K₀).n ×
                    Fin (combSd K₀).n × Fin (combSd K₀).n) → List PolyCell3)
    (planes_1 planes_2 : List (R3 × ℝ)) (G₁ : R3 → ℝ) :
    Continuous h_tilde →
    Function.Injective h_tilde →
    (∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i)) →
    0 < δ_r → 4 * δ_r ≤ r₀ → 0 < μ_r → 2 * μ_r ≤ δ_r →
    0 < ℓ_a → ℓ_a < ℓ_b → ℓ_b < ℓ₁' → ℓ₁' < ℓ₂ →
    IsPreconnected {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ₂} →
    IsSd2CoreSlitBundle h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ →
    let W_core : Set R3 :=
      {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧
        |max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|) - r₀| ≤ c_shell}
    let F_core : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ₂}
    let r_slit : ℝ := 2 * c_slit * η₀
    ∃ S_pos_raw S_neg_raw : List AnnTri3,
      IsOrientedTriSurf2 S_pos_raw ∧
      IsPreconnected (annSurfCarrier S_pos_raw) ∧
      annSurfCarrier S_pos_raw = {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = c_slit} ∧
      annBdryCarrier S_pos_raw =
        h_tilde '' ({x : R3 | x 0 = ℓ₂ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ + ε_top * r_slit} ∪
                    {x : R3 | x 0 = -ℓ₂ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ + ε_bot * r_slit}) ∧
      {y : R3 | y ∈ annSurfCarrier S_pos_raw ∧ ℓ_b ≤ |Φ_step y 0|} =
        h_tilde '' ({x : R3 | ℓ_b ≤ x 0 ∧ x 0 ≤ ℓ₂ ∧
                      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ + ε_top * r_slit} ∪
                    {x : R3 | -ℓ₂ ≤ x 0 ∧ x 0 ≤ -ℓ_b ∧
                      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ + ε_bot * r_slit}) ∧
      (∀ t ∈ S_pos_raw,
        |Φ_step t.1 0| < ℓ₂ ∧
        (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (annTriSet t)) ∧
        ((∀ y ∈ annTriSet t, |Φ_step y 0| ≤ ℓ_b) ∨
         ((∀ y ∈ annTriSet t, ℓ_b ≤ |Φ_step y 0|) ∧
          ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn h_tilde A (Φ_step '' annTriSet t)))) ∧
      (∀ t ∈ S_pos_raw, ∀ y ∈ annTriSet t,
        Φ_step y 0 = ℓ₂ ∨ Φ_step y 0 = -ℓ₂ → y ∈ annBdryCarrier S_pos_raw) ∧
      (∀ e ∈ annBdryEdges S_pos_raw,
        (Φ_step e.1 0 = ℓ₂ ∧ Φ_step e.2 0 = ℓ₂) ∨
        (Φ_step e.1 0 = -ℓ₂ ∧ Φ_step e.2 0 = -ℓ₂)) ∧
      annNegTwoChi S_pos_raw = annNegTwoChi K ∧
      (∀ α : ℝ → R3, ContinuousOn α (Set.Icc (0 : ℝ) 1) → α 0 = α 1 →
        Set.MapsTo α (Set.Icc (0 : ℝ) 1) (annSurfCarrier S_pos_raw) →
        IsNullhomotopicLoopIn F_core (π₀ ∘ α) →
        IsNullhomotopicLoopIn (annSurfCarrier S_pos_raw) α) ∧
      IsOrientedTriSurf2 S_neg_raw ∧
      IsPreconnected (annSurfCarrier S_neg_raw) ∧
      annSurfCarrier S_neg_raw = {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = -c_slit} ∧
      annBdryCarrier S_neg_raw =
        h_tilde '' ({x : R3 | x 0 = ℓ₂ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ - ε_top * r_slit} ∪
                    {x : R3 | x 0 = -ℓ₂ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ - ε_bot * r_slit}) ∧
      {y : R3 | y ∈ annSurfCarrier S_neg_raw ∧ ℓ_b ≤ |Φ_step y 0|} =
        h_tilde '' ({x : R3 | ℓ_b ≤ x 0 ∧ x 0 ≤ ℓ₂ ∧
                      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ - ε_top * r_slit} ∪
                    {x : R3 | -ℓ₂ ≤ x 0 ∧ x 0 ≤ -ℓ_b ∧
                      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ - ε_bot * r_slit}) ∧
      (∀ t ∈ S_neg_raw,
        |Φ_step t.1 0| < ℓ₂ ∧
        (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (annTriSet t)) ∧
        ((∀ y ∈ annTriSet t, |Φ_step y 0| ≤ ℓ_b) ∨
         ((∀ y ∈ annTriSet t, ℓ_b ≤ |Φ_step y 0|) ∧
          ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn h_tilde A (Φ_step '' annTriSet t)))) ∧
      (∀ t ∈ S_neg_raw, ∀ y ∈ annTriSet t,
        Φ_step y 0 = ℓ₂ ∨ Φ_step y 0 = -ℓ₂ → y ∈ annBdryCarrier S_neg_raw) ∧
      (∀ e ∈ annBdryEdges S_neg_raw,
        (Φ_step e.1 0 = ℓ₂ ∧ Φ_step e.2 0 = ℓ₂) ∨
        (Φ_step e.1 0 = -ℓ₂ ∧ Φ_step e.2 0 = -ℓ₂)) ∧
      annNegTwoChi S_neg_raw = annNegTwoChi K ∧
      (∀ α : ℝ → R3, ContinuousOn α (Set.Icc (0 : ℝ) 1) → α 0 = α 1 →
        Set.MapsTo α (Set.Icc (0 : ℝ) 1) (annSurfCarrier S_neg_raw) →
        IsNullhomotopicLoopIn F_core (π₀ ∘ α) →
        IsNullhomotopicLoopIn (annSurfCarrier S_neg_raw) α) :=
by
  intro hCont_ht hInj_ht hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12 hPre_F
    hBundle W_core F_core r_slit
  have hCombDisk : CombDisk2SquareParamProp := comb_disk2_square_pl_param
  have hPos_sign : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hNeg_sign : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hPoset_pos : IsSd2PosetLinkBundle K₀ V_S₀ S₀ sideOfSimp 1 :=
    sd2_poset_link_disks_and_euler_one hWind hPunc hCutPlanes hMeisters
      h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ 1
      hCont_ht hInj_ht hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12
      hPos_sign hBundle
  obtain ⟨S_pos_raw, hStar_pos, hCar_pos, hBdry_pos, hCol_pos, hAff_pos, hTouch_pos, hEdges_pos⟩ :=
    sd2_signed_level_sheet_slicing_and_collar hStar
      h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ 1
      hCont_ht hInj_ht hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12
      hPos_sign hBundle
  have hChi_pos : annNegTwoChi S_pos_raw = annNegTwoChi K :=
    sd2_slice_star_bundle_euler_conservation hWind hMeisters
      h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ 1 S_pos_raw
      hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12
      hPos_sign hBundle hStar_pos hPoset_pos.1
  obtain ⟨hPre_pos, hLift_pos⟩ :=
    sd2_barycentric_sheet_retract_and_loop_lift hCombDisk
      h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ 1
      hCont_ht hInj_ht hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12
      hPos_sign hPre_F hBundle hPoset_pos
  have hPoset_neg : IsSd2PosetLinkBundle K₀ V_S₀ S₀ sideOfSimp (-1) :=
    sd2_poset_link_disks_and_euler_one hWind hPunc hCutPlanes hMeisters
      h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ (-1)
      hCont_ht hInj_ht hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12
      hNeg_sign hBundle
  obtain ⟨S_neg_raw, hStar_neg, hCar_neg, hBdry_neg, hCol_neg, hAff_neg, hTouch_neg, hEdges_neg⟩ :=
    sd2_signed_level_sheet_slicing_and_collar hStar
      h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ (-1)
      hCont_ht hInj_ht hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12
      hNeg_sign hBundle
  have hChi_neg : annNegTwoChi S_neg_raw = annNegTwoChi K :=
    sd2_slice_star_bundle_euler_conservation hWind hMeisters
      h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ (-1) S_neg_raw
      hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12
      hNeg_sign hBundle hStar_neg hPoset_neg.1
  obtain ⟨hPre_neg, hLift_neg⟩ :=
    sd2_barycentric_sheet_retract_and_loop_lift hCombDisk
      h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ (-1)
      hCont_ht hInj_ht hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12
      hNeg_sign hPre_F hBundle hPoset_neg
  rw [← hCar_pos] at hPre_pos hLift_pos
  rw [← hCar_neg] at hPre_neg hLift_neg
  simp only [one_mul] at hCar_pos hBdry_pos hCol_pos
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at hCar_neg hBdry_neg hCol_neg
  exact ⟨S_pos_raw, S_neg_raw,
    hStar_pos.1, hPre_pos, hCar_pos, hBdry_pos, hCol_pos,
    hAff_pos, hTouch_pos, hEdges_pos, hChi_pos, hLift_pos,
    hStar_neg.1, hPre_neg, hCar_neg, hBdry_neg, hCol_neg,
    hAff_neg, hTouch_neg, hEdges_neg, hChi_neg, hLift_neg⟩


theorem slit_domain_two_band_square_sleeve (p : ℝ × ℝ) (x_a r_a x_b r_b x_c r_c : ℝ)
    (h_ab : x_a < x_b) (h_bc : x_b < x_c)
    (hr_a : 0 < r_a) (hr_b : 0 < r_b) (hr_c : 0 < r_c) :
    let T_dom := buildSquareSleeve p x_a r_a x_b r_b x_c r_c
    T_dom ≠ [] ∧
    IsOrientedTriSurf2 T_dom ∧
    IsPreconnected (annSurfCarrier T_dom) ∧
    annNegTwoChi T_dom = 0 ∧
    annSurfCarrier T_dom =
      ({x : R3 | x_a ≤ x 0 ∧ x 0 ≤ x_b ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) =
            (1 - (x 0 - x_a) / (x_b - x_a)) * r_a + ((x 0 - x_a) / (x_b - x_a)) * r_b} ∪
       {x : R3 | x_b ≤ x 0 ∧ x 0 ≤ x_c ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) =
            (1 - (x 0 - x_b) / (x_c - x_b)) * r_b + ((x 0 - x_b) / (x_c - x_b)) * r_c}) ∧
    annBdryCarrier T_dom =
      ({x : R3 | x 0 = x_a ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_a} ∪
       {x : R3 | x 0 = x_c ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_c}) :=
by
  intro T_dom
  have hMk0 : ∀ a b c : ℝ, BraidClosure.mkR3 a b c 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, BraidClosure.mkR3 a b c 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, BraidClosure.mkR3 a b c 2 = c := fun _ _ _ => rfl
  have hCR0 : ∀ x₀ r : ℝ, sleeveCornerRing p x₀ r 0 = BraidClosure.mkR3 x₀ (p.1 + r) (p.2 - r) :=
    fun _ _ => rfl
  have hCR1 : ∀ x₀ r : ℝ, sleeveCornerRing p x₀ r 1 = BraidClosure.mkR3 x₀ (p.1 + r) (p.2 + r) :=
    fun _ _ => rfl
  have hCornerIf : ∀ (x₀ r : ℝ) (j : Fin 4),
      sleeveCornerRing p x₀ r j =
        if j.val = 0 then BraidClosure.mkR3 x₀ (p.1 + r) (p.2 - r)
        else if j.val = 1 then BraidClosure.mkR3 x₀ (p.1 + r) (p.2 + r)
        else if j.val = 2 then BraidClosure.mkR3 x₀ (p.1 - r) (p.2 + r)
        else BraidClosure.mkR3 x₀ (p.1 - r) (p.2 - r) := by
    rintro x₀ r ⟨_ | ⟨_ | ⟨_ | ⟨_ | n⟩⟩⟩, hj⟩ <;> rfl
  have hCorner0 : ∀ (x₀ r : ℝ) (j : Fin 4), sleeveCornerRing p x₀ r j 0 = x₀ := by
    intro x₀ r j; fin_cases j <;> rfl

  
  let xRing : Fin 3 → ℝ := fun i => if i.val = 0 then x_a else if i.val = 1 then x_b else x_c
  let rRing : Fin 3 → ℝ := fun i => if i.val = 0 then r_a else if i.val = 1 then r_b else r_c
  let V : Fin 3 → Fin 4 → R3 := fun i j => sleeveCornerRing p (xRing i) (rRing i) j
  let f : Fin 3 × Fin 4 → R3 := fun q => V q.1 q.2

  have hf : Function.Injective f := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    have hx : xRing i₁ = xRing i₂ := by
      have h0 := congrArg (fun v : R3 => v 0) hEq
      dsimp only [f, V] at h0
      rwa [hCorner0, hCorner0] at h0
    have hi : i₁ = i₂ := by
      fin_cases i₁ <;> fin_cases i₂ <;> dsimp [xRing] at hx <;>
        first | rfl | (exfalso; linarith)
    subst hi
    have hr_pos : 0 < rRing i₁ := by
      fin_cases i₁ <;> dsimp [rRing] <;> assumption
    have h1 := congrArg (fun v : R3 => v 1) hEq
    have h2 := congrArg (fun v : R3 => v 2) hEq
    dsimp only [f, V] at h1 h2
    rw [hCornerIf, hCornerIf] at h1 h2
    have hj : j₁ = j₂ := by
      fin_cases j₁ <;> fin_cases j₂ <;> dsimp [BraidClosure.mkR3] at h1 h2 <;>
        first | rfl | (exfalso; linarith)
    rw [hj]

  
  let nextJ : Fin 4 → Fin 4 := fun j => ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

  have hCar_append : ∀ L₁ L₂ : List AnnTri3,
      annSurfCarrier (L₁ ++ L₂) = annSurfCarrier L₁ ∪ annSurfCarrier L₂ := by
    intro L₁ L₂; ext y; simp [annSurfCarrier, List.mem_append, or_and_right, exists_or]

  have hComb :
      T_dom ≠ [] ∧
      T_dom.Nodup ∧
      (annDirEdges T_dom).Nodup ∧
      annNegTwoChi T_dom = 0 ∧
      (∀ v ∈ annSurfVerts T_dom, IsValidVertexFan (annLinkArrows T_dom v) v) ∧
      IsPreconnected (annSurfCarrier T_dom) ∧
      annBdryEdges T_dom =
        ((List.finRange 4).map fun j => (V 0 j, V 0 (nextJ j))) ++
        ((List.finRange 4).map fun j => (V 2 (nextJ j), V 2 j)) := by
    let prevJ : Fin 4 → Fin 4 := fun j => ⟨(j.val + 3) % 4, Nat.mod_lt _ (by decide)⟩
    let idxBand : Fin 3 → Fin 3 → List ((Fin 3 × Fin 4) × (Fin 3 × Fin 4) × (Fin 3 × Fin 4)) :=
      fun i_lo i_hi =>
        (List.finRange 4).flatMap fun j =>
          [((i_lo, j), (i_lo, nextJ j), (i_hi, nextJ j)),
           ((i_lo, j), (i_hi, nextJ j), (i_hi, j))]
    let idxTris := idxBand 0 1 ++ idxBand 1 2
    let idxDirEdges := idxTris.flatMap fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
    let idxBdryEdges := idxDirEdges.filter fun e => decide ((e.2, e.1) ∉ idxDirEdges)
    let rawIdxVerts := idxTris.flatMap fun t => [t.1, t.2.1, t.2.2]
    let idxVerts := rawIdxVerts.dedup
    let mapTri : ∀ {α β : Type}, (α → β) → α × α × α → β × β × β :=
      fun g t => (g t.1, g t.2.1, g t.2.2)

    have hT_map : T_dom = idxTris.map (mapTri f) := by
      dsimp only [T_dom, buildSquareSleeve, sleeveBandTris, idxTris, idxBand, nextJ, mapTri]
      rw [List.map_append, List.map_flatMap, List.map_flatMap]
      rfl

    have hDir_map : annDirEdges T_dom = idxDirEdges.map (Prod.map f f) := by
      rw [hT_map]
      dsimp only [annDirEdges, idxDirEdges, mapTri, Prod.map]
      rw [List.flatMap_map, List.map_flatMap]
      rfl

    have hInjTri : Function.Injective (mapTri f) := by
      rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
      dsimp only [mapTri] at h
      rcases Prod.mk.inj h with ⟨ha, hbc⟩
      rcases Prod.mk.inj hbc with ⟨hb, hc⟩
      rw [hf ha, hf hb, hf hc]

    have hInjEdge : Function.Injective (Prod.map f f) := hf.prodMap hf

    have hT_len : T_dom.length = 16 := by
      rw [hT_map, List.length_map]
      exact (show idxTris.length = 16 by decide)

    have hT_ne : T_dom ≠ [] := by
      intro hNil
      rw [hNil] at hT_len
      contradiction

    have hT_nodup : T_dom.Nodup := by
      rw [hT_map]
      exact (show idxTris.Nodup by decide).map hInjTri

    have hDir_nodup : (annDirEdges T_dom).Nodup := by
      rw [hDir_map]
      exact (show idxDirEdges.Nodup by decide).map hInjEdge

    have hBdry_map : annBdryEdges T_dom = idxBdryEdges.map (Prod.map f f) := by
      dsimp only [annBdryEdges, idxBdryEdges]
      rw [hDir_map, List.filter_map]
      congr 1
      apply List.filter_congr
      intro e₀ _
      dsimp only [Function.comp_apply, Prod.map]
      rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.propDecidable _), decide_eq_true_eq]
      change (Prod.map f f (e₀.2, e₀.1) ∉ idxDirEdges.map (Prod.map f f)) ↔
        (e₀.2, e₀.1) ∉ idxDirEdges
      rw [List.mem_map_of_injective hInjEdge]

    have hBdry_len : (annBdryEdges T_dom).length = 8 := by
      rw [hBdry_map, List.length_map]
      exact (show idxBdryEdges.length = 8 by decide)

    have hBdry_eq : annBdryEdges T_dom =
        ((List.finRange 4).map fun j => (V 0 j, V 0 (nextJ j))) ++
        ((List.finRange 4).map fun j => (V 2 (nextJ j), V 2 j)) := by
      have hIdxBdry : idxBdryEdges =
          ((List.finRange 4).map fun j => ((0, j), (0, nextJ j))) ++
          ((List.finRange 4).map fun j => ((2, nextJ j), (2, j))) := by decide
      rw [hBdry_map, hIdxBdry, List.map_append, List.map_map, List.map_map]
      rfl

    have hRawVerts_map : (T_dom.flatMap fun t => [t.1, t.2.1, t.2.2]) = rawIdxVerts.map f := by
      rw [hT_map]
      dsimp only [rawIdxVerts, mapTri]
      rw [List.flatMap_map, List.map_flatMap]
      rfl

    have hVerts_perm : (annSurfVerts T_dom).Perm (idxVerts.map f) := by
      let _ : DecidableEq R3 := Classical.decEq R3
      have hNodup1 : (annSurfVerts T_dom).Nodup := by
        dsimp only [annSurfVerts]
        exact List.nodup_dedup _
      have hNodup2 : (idxVerts.map f).Nodup :=
        (show idxVerts.Nodup by decide).map hf
      rw [List.perm_ext_iff_of_nodup hNodup1 hNodup2]
      intro v
      dsimp only [annSurfVerts]
      rw [List.mem_dedup, hRawVerts_map, List.mem_map, List.mem_map]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, List.mem_dedup.mpr hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, List.mem_dedup.mp hq, rfl⟩

    have hChi : annNegTwoChi T_dom = 0 := by
      have hVerts_len : (annSurfVerts T_dom).length = 12 := by
        rw [hVerts_perm.length_eq, List.length_map]
        exact (show idxVerts.length = 12 by decide)
      dsimp only [annNegTwoChi]
      rw [hT_len, hBdry_len, hVerts_len]
      norm_num

    let idxLinkArrows : Fin 3 × Fin 4 → List ((Fin 3 × Fin 4) × (Fin 3 × Fin 4)) :=
      fun q =>
        idxTris.filterMap fun t =>
          if q = t.1 then some (t.2.1, t.2.2)
          else if q = t.2.1 then some (t.2.2, t.1)
          else if q = t.2.2 then some (t.1, t.2.1)
          else none

    let idxFan : Fin 3 × Fin 4 → List (Fin 3 × Fin 4) :=
      fun q =>
        if q.1.val = 0 then [(0, nextJ q.2), (1, nextJ q.2), (1, q.2), (0, prevJ q.2)]
        else if q.1.val = 1 then
          [(0, q.2), (1, nextJ q.2), (2, nextJ q.2), (2, q.2), (1, prevJ q.2), (0, prevJ q.2)]
        else [(2, prevJ q.2), (1, prevJ q.2), (1, q.2), (2, nextJ q.2)]

    have hLink_map : ∀ q : Fin 3 × Fin 4,
        annLinkArrows T_dom (f q) = (idxLinkArrows q).map (Prod.map f f) := by
      intro q
      dsimp only [annLinkArrows, idxLinkArrows]
      rw [hT_map, List.filterMap_map]
      have hStep : ∀ (L : List ((Fin 3 × Fin 4) × (Fin 3 × Fin 4) × (Fin 3 × Fin 4))),
          (L.filterMap fun t =>
            if @decide (f q = (mapTri f t).1) (Classical.propDecidable _) then
              some ((mapTri f t).2.1, (mapTri f t).2.2)
            else if @decide (f q = (mapTri f t).2.1) (Classical.propDecidable _) then
              some ((mapTri f t).2.2, (mapTri f t).1)
            else if @decide (f q = (mapTri f t).2.2) (Classical.propDecidable _) then
              some ((mapTri f t).1, (mapTri f t).2.1)
            else none) =
          (L.filterMap fun t =>
            if q = t.1 then some (t.2.1, t.2.2)
            else if q = t.2.1 then some (t.2.2, t.1)
            else if q = t.2.2 then some (t.1, t.2.1)
            else none).map (Prod.map f f) := by
        intro L; induction L with
        | nil => rfl
        | cons t ts ih =>
          have h1 : @decide (f q = f t.1) (Classical.propDecidable _) = decide (q = t.1) := by
            rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.propDecidable _),
                decide_eq_true_eq, hf.eq_iff]
          have h2 : @decide (f q = f t.2.1) (Classical.propDecidable _) = decide (q = t.2.1) := by
            rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.propDecidable _),
                decide_eq_true_eq, hf.eq_iff]
          have h3 : @decide (f q = f t.2.2) (Classical.propDecidable _) = decide (q = t.2.2) := by
            rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.propDecidable _),
                decide_eq_true_eq, hf.eq_iff]
          have hOpt :
              (if @decide (f q = (mapTri f t).1) (Classical.propDecidable _) then
                some ((mapTri f t).2.1, (mapTri f t).2.2)
              else if @decide (f q = (mapTri f t).2.1) (Classical.propDecidable _) then
                some ((mapTri f t).2.2, (mapTri f t).1)
              else if @decide (f q = (mapTri f t).2.2) (Classical.propDecidable _) then
                some ((mapTri f t).1, (mapTri f t).2.1)
              else none) =
              Option.map (Prod.map f f)
                (if q = t.1 then some (t.2.1, t.2.2)
                 else if q = t.2.1 then some (t.2.2, t.1)
                 else if q = t.2.2 then some (t.1, t.2.1)
                 else none) := by
            dsimp only [mapTri]
            rw [h1, h2, h3]
            simp only [decide_eq_true_eq]
            split_ifs <;> rfl
          simp only [List.filterMap_cons, hOpt, ih]
          cases (if q = t.1 then some (t.2.1, t.2.2)
                 else if q = t.2.1 then some (t.2.2, t.1)
                 else if q = t.2.2 then some (t.1, t.2.1)
                 else none) <;> rfl
      exact hStep idxTris

    have hMapCyc : ∀ (u0 : List (Fin 3 × Fin 4)),
        ((List.finRange u0.length).map fun k =>
          (u0[k.val]'k.isLt,
           u0[(k.val + 1) % u0.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))).map
          (Prod.map f f) =
        (List.finRange (u0.map f).length).map fun k =>
          ((u0.map f)[k.val]'k.isLt,
           (u0.map f)[(k.val + 1) % (u0.map f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
      intro u0
      apply List.ext_getElem
      · simp
      · intro n hn1 hn2
        simp [Prod.map]

    have hMapLin : ∀ (u0 : List (Fin 3 × Fin 4)),
        ((List.finRange (u0.length - 1)).map fun k =>
          (u0[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
           u0[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))).map (Prod.map f f) =
        (List.finRange ((u0.map f).length - 1)).map fun k =>
          ((u0.map f)[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
           (u0.map f)[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)) := by
      intro u0
      apply List.ext_getElem
      · simp
      · intro n hn1 hn2
        simp [Prod.map]

    have hIdxFans : ∀ q : Fin 3 × Fin 4,
        (idxFan q).Nodup ∧ q ∉ idxFan q ∧
        ((3 ≤ (idxFan q).length ∧
          (idxLinkArrows q).Perm ((List.finRange (idxFan q).length).map fun k =>
            ((idxFan q)[k.val]'k.isLt,
             (idxFan q)[(k.val + 1) % (idxFan q).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))))) ∨
         (2 ≤ (idxFan q).length ∧
          (idxLinkArrows q).Perm ((List.finRange ((idxFan q).length - 1)).map fun k =>
            ((idxFan q)[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
             (idxFan q)[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))))) := by
      decide

    have hFans : ∀ v ∈ annSurfVerts T_dom, IsValidVertexFan (annLinkArrows T_dom v) v := by
      intro v hv
      rcases List.mem_map.mp (hVerts_perm.mem_iff.mp hv) with ⟨q, _, rfl⟩
      obtain ⟨hFNodup, hFNotMem, hFOr⟩ := hIdxFans q
      refine ⟨(idxFan q).map f, hFNodup.map hf, ?_, ?_⟩
      · intro hmem
        exact hFNotMem ((List.mem_map_of_injective hf).mp hmem)
      · rw [hLink_map q]
        rcases hFOr with ⟨hlen3, hPermCyc⟩ | ⟨hlen2, hPermLin⟩
        · left
          refine ⟨by simpa using hlen3, ?_⟩
          rw [← hMapCyc]
          exact hPermCyc.map (Prod.map f f)
        · right
          refine ⟨by simpa using hlen2, ?_⟩
          rw [← hMapLin]
          exact hPermLin.map (Prod.map f f)

    have hBandPreconn : ∀ (R_lo R_hi : Fin 4 → R3),
        IsPreconnected (annSurfCarrier (sleeveBandTris R_lo R_hi)) ∧
        R_lo 0 ∈ annSurfCarrier (sleeveBandTris R_lo R_hi) ∧
        R_hi 0 ∈ annSurfCarrier (sleeveBandTris R_lo R_hi) := by
      intro R_lo R_hi
      let t0 : Fin 4 → AnnTri3 := fun j => (R_lo j, R_lo (nextJ j), R_hi (nextJ j))
      let t1 : Fin 4 → AnnTri3 := fun j => (R_lo j, R_hi (nextJ j), R_hi j)
      let P : Fin 4 → Set R3 := fun j => annTriSet (t0 j) ∪ annTriSet (t1 j)
      have hP_pre : ∀ j : Fin 4, IsPreconnected (P j) := fun j =>
        ((convex_convexHull ℝ _).isPreconnected).union (R_lo j)
          (subset_convexHull ℝ _ (by simp [t0]))
          (subset_convexHull ℝ _ (by simp [t1]))
          ((convex_convexHull ℝ _).isPreconnected)
      have hP_lo : ∀ j : Fin 4, R_lo j ∈ P j := fun j =>
        Or.inl (subset_convexHull ℝ _ (by simp [t0]))
      have hP_lon : ∀ j : Fin 4, R_lo (nextJ j) ∈ P j := fun j =>
        Or.inl (subset_convexHull ℝ _ (by simp [t0]))
      have hP_hi : ∀ j : Fin 4, R_hi j ∈ P j := fun j =>
        Or.inr (subset_convexHull ℝ _ (by simp [t1]))
      have h01 : IsPreconnected (P 0 ∪ P 1) :=
        (hP_pre 0).union (R_lo 1) (hP_lon 0) (hP_lo 1) (hP_pre 1)
      have h012 : IsPreconnected ((P 0 ∪ P 1) ∪ P 2) :=
        h01.union (R_lo 2) (Or.inr (hP_lon 1)) (hP_lo 2) (hP_pre 2)
      have h0123 : IsPreconnected (((P 0 ∪ P 1) ∪ P 2) ∪ P 3) :=
        h012.union (R_lo 3) (Or.inr (hP_lon 2)) (hP_lo 3) (hP_pre 3)
      have hFin4 : List.finRange 4 = [0, 1, 2, 3] := by decide
      have hCarEq : annSurfCarrier (sleeveBandTris R_lo R_hi) = (((P 0 ∪ P 1) ∪ P 2) ∪ P 3) := by
        ext y
        simp only [annSurfCarrier, sleeveBandTris, hFin4, List.flatMap_cons, List.flatMap_nil,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left, P, t0, t1, nextJ, Set.mem_union, or_assoc]
        rfl
      rw [hCarEq]
      exact ⟨h0123, Or.inl (Or.inl (Or.inl (hP_lo 0))), Or.inl (Or.inl (Or.inl (hP_hi 0)))⟩

    have hPreconn : IsPreconnected (annSurfCarrier T_dom) := by
      change IsPreconnected (annSurfCarrier (sleeveBandTris (V 0) (V 1) ++ sleeveBandTris (V 1) (V 2)))
      rw [hCar_append]
      obtain ⟨hPre0, _, hHi0⟩ := hBandPreconn (V 0) (V 1)
      obtain ⟨hPre1, hLo1, _⟩ := hBandPreconn (V 1) (V 2)
      exact hPre0.union (V 1 0) hHi0 hLo1 hPre1

    exact ⟨hT_ne, hT_nodup, hDir_nodup, hChi, hFans, hPreconn, hBdry_eq⟩

  obtain ⟨hT_ne, hT_nodup, hDir_nodup, hChi, hFans, hPreconn, hBdry_eq⟩ := hComb

  
  let L_rot : R3 →ₗ[ℝ] R3 := {
    toFun := fun v => BraidClosure.mkR3 (v 0) (-v 2) (v 1)
    map_add' := fun u v => by
      ext i; fin_cases i
      · simp [BraidClosure.mkR3]
      · simp [BraidClosure.mkR3]; ring
      · simp [BraidClosure.mkR3]
    map_smul' := fun c v => by
      ext i; fin_cases i
      · simp [BraidClosure.mkR3]
      · simp [BraidClosure.mkR3]
      · simp [BraidClosure.mkR3]
  }
  let p3 : R3 := BraidClosure.mkR3 0 p.1 p.2
  let rotAff : R3 →ᵃ[ℝ] R3 := L_rot.toAffineMap + AffineMap.const ℝ R3 (p3 - L_rot p3)
  let rotMap : Fin 4 → (R3 →ᵃ[ℝ] R3) := fun j =>
    if j.val = 0 then AffineMap.id ℝ R3
    else if j.val = 1 then rotAff
    else if j.val = 2 then rotAff.comp rotAff
    else rotAff.comp (rotAff.comp rotAff)
  let rotInv : Fin 4 → (R3 →ᵃ[ℝ] R3) := fun j =>
    rotMap ⟨(4 - j.val) % 4, Nat.mod_lt _ (by decide)⟩

  have hRotLeft : ∀ (j : Fin 4) (x : R3), rotInv j (rotMap j x) = x := by
    intro j x
    fin_cases j <;> (ext i; fin_cases i <;>
      simp [rotInv, rotMap, rotAff, L_rot, p3, BraidClosure.mkR3] <;> ring)

  have hRotRight : ∀ (j : Fin 4) (x : R3), rotMap j (rotInv j x) = x := by
    intro j x
    fin_cases j <;> (ext i; fin_cases i <;>
      simp [rotInv, rotMap, rotAff, L_rot, p3, BraidClosure.mkR3] <;> ring)

  have hRot0 : ∀ (j : Fin 4) (x : R3), (rotMap j x) 0 = x 0 := by
    intro j x
    fin_cases j <;> simp [rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]

  have hRotInv0 : ∀ (j : Fin 4) (x : R3), (rotInv j x) 0 = x 0 := by
    intro j x
    fin_cases j <;> simp [rotInv, rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]

  have hRotMax : ∀ (j : Fin 4) (x : R3),
      max (|(rotMap j x) 1 - p.1|) (|(rotMap j x) 2 - p.2|) =
        max (|x 1 - p.1|) (|x 2 - p.2|) := by
    intro j x
    fin_cases j
    · rfl
    · change max (|(rotMap 1 x) 1 - p.1|) (|(rotMap 1 x) 2 - p.2|) = _
      have h1 : (rotMap 1 x) 1 - p.1 = -(x 2 - p.2) := by
        simp [rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
      have h2 : (rotMap 1 x) 2 - p.2 = x 1 - p.1 := by
        simp [rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
      rw [h1, h2, abs_neg, max_comm]
    · change max (|(rotMap 2 x) 1 - p.1|) (|(rotMap 2 x) 2 - p.2|) = _
      have h1 : (rotMap 2 x) 1 - p.1 = -(x 1 - p.1) := by
        simp [rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
      have h2 : (rotMap 2 x) 2 - p.2 = -(x 2 - p.2) := by
        simp [rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
      rw [h1, h2, abs_neg, abs_neg]
    · change max (|(rotMap 3 x) 1 - p.1|) (|(rotMap 3 x) 2 - p.2|) = _
      have h1 : (rotMap 3 x) 1 - p.1 = x 2 - p.2 := by
        simp [rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
      have h2 : (rotMap 3 x) 2 - p.2 = -(x 1 - p.1) := by
        simp [rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
      rw [h1, h2, abs_neg, max_comm]

  have hRotCorner0 : ∀ (x₀ r : ℝ) (j : Fin 4),
      rotMap j (sleeveCornerRing p x₀ r 0) = sleeveCornerRing p x₀ r j := by
    intro x₀ r j
    rw [hCornerIf x₀ r 0, hCornerIf x₀ r j]
    fin_cases j <;> (ext i; fin_cases i <;>
      simp [rotMap, rotAff, L_rot, p3, BraidClosure.mkR3] <;> ring)

  have hRotCorner1 : ∀ (x₀ r : ℝ) (j : Fin 4),
      rotMap j (sleeveCornerRing p x₀ r 1) = sleeveCornerRing p x₀ r (nextJ j) := by
    intro x₀ r j
    rw [hCornerIf x₀ r 1, hCornerIf x₀ r (nextJ j)]
    fin_cases j <;> (ext i; fin_cases i <;>
      simp [nextJ, rotMap, rotAff, L_rot, p3, BraidClosure.mkR3] <;> ring)

  have hRotInvCorner : ∀ (x₀ r : ℝ) (j₁ j₂ : Fin 4),
      rotInv j₁ (sleeveCornerRing p x₀ r j₂) =
        sleeveCornerRing p x₀ r ⟨(j₂.val + 4 - j₁.val) % 4, Nat.mod_lt _ (by decide)⟩ := by
    intro x₀ r j₁ j₂
    rw [hCornerIf x₀ r j₂, hCornerIf x₀ r _]
    fin_cases j₁ <;> fin_cases j₂ <;> (ext i; fin_cases i <;>
      simp [rotInv, rotMap, rotAff, L_rot, p3, BraidClosure.mkR3] <;> ring)

  have hConv3 : ∀ (a b c : R3) (α β γ : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • a + β • b + γ • c ∈ convexHull ℝ ({a, b, c} : Set R3) := by
    intro a b c α β γ hα hβ hγ hsum
    have ha : a ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hb : b ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hc : c ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hConv := convex_convexHull ℝ ({a, b, c} : Set R3)
    by_cases hβγ : β + γ = 0
    · have hβ0 : β = 0 := by linarith
      have hγ0 : γ = 0 := by linarith
      have hα1 : α = 1 := by linarith
      rw [hα1, hβ0, hγ0]; simp [ha]
    · have hβγ_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hβγ)
      let q : R3 := (β / (β + γ)) • b + (γ / (β + γ)) • c
      have hq : q ∈ convexHull ℝ ({a, b, c} : Set R3) := by
        refine hConv hb hc (div_nonneg hβ (le_of_lt hβγ_pos)) (div_nonneg hγ (le_of_lt hβγ_pos)) ?_
        rw [← add_div, div_self hβγ]
      have hcomb : α • a + (β + γ) • q ∈ convexHull ℝ ({a, b, c} : Set R3) :=
        hConv ha hq hα (le_of_lt hβγ_pos) (by linarith)
      have hEq : α • a + (β + γ) • q = α • a + β • b + γ • c := by
        dsimp only [q]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hβγ, mul_div_cancel₀ _ hβγ,
          ← add_assoc]
      rwa [← hEq]

  have hBandGeom : ∀ (x_lo r_lo x_hi r_hi : ℝ),
      x_lo < x_hi → 0 < r_lo → 0 < r_hi →
      let R_lo := sleeveCornerRing p x_lo r_lo
      let R_hi := sleeveCornerRing p x_hi r_hi
      let B := sleeveBandTris R_lo R_hi
      (∀ t ∈ B, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) ∧
      annSurfCarrier B =
        {x : R3 | x_lo ≤ x 0 ∧ x 0 ≤ x_hi ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) =
            (1 - (x 0 - x_lo) / (x_hi - x_lo)) * r_lo + ((x 0 - x_lo) / (x_hi - x_lo)) * r_hi} := by
    intro x_lo r_lo x_hi r_hi h_lt hr_lo hr_hi R_lo R_hi B
    let u₀ := R_lo 0
    let u₁ := R_lo 1
    let w₀ := R_hi 0
    let w₁ := R_hi 1
    have hdx_pos : 0 < x_hi - x_lo := by linarith
    have hdx_ne : x_hi - x_lo ≠ 0 := ne_of_gt hdx_pos

    have hNC00 : ¬ Collinear ℝ ({u₀, u₁, w₁} : Set R3) := by
      intro hCol
      obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : u₀ ∈ ({u₀, u₁, w₁} : Set R3))).mp hCol
      obtain ⟨s₁, hs₁⟩ := hv u₁ (by simp)
      obtain ⟨s₂, hs₂⟩ := hv w₁ (by simp)
      have h1_2 : u₁ 2 = s₁ * v 2 + u₀ 2 := by
        simpa [vadd_eq_add] using congrArg (fun z : R3 => z 2) hs₁
      have h1_0 : u₁ 0 = s₁ * v 0 + u₀ 0 := by
        simpa [vadd_eq_add] using congrArg (fun z : R3 => z 0) hs₁
      have h2_0 : w₁ 0 = s₂ * v 0 + u₀ 0 := by
        simpa [vadd_eq_add] using congrArg (fun z : R3 => z 0) hs₂
      dsimp only [u₀, u₁, w₁, R_lo, R_hi] at h1_2 h1_0 h2_0
      rw [hCR1, hCR0, hMk2, hMk2] at h1_2
      rw [hCR1, hCR0, hMk0, hMk0] at h1_0
      rw [hCR1, hCR0, hMk0, hMk0] at h2_0
      have hs₁_ne : s₁ ≠ 0 := by
        intro hs0; rw [hs0, zero_mul, zero_add] at h1_2; linarith
      have hv0 : v 0 = 0 := by
        have : s₁ * v 0 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hs₁_ne
      rw [hv0, mul_zero, zero_add] at h2_0
      linarith

    have hNC01 : ¬ Collinear ℝ ({u₀, w₁, w₀} : Set R3) := by
      intro hCol
      obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : w₀ ∈ ({u₀, w₁, w₀} : Set R3))).mp hCol
      obtain ⟨s₁, hs₁⟩ := hv w₁ (by simp)
      obtain ⟨s₂, hs₂⟩ := hv u₀ (by simp)
      have h1_2 : w₁ 2 = s₁ * v 2 + w₀ 2 := by
        simpa [vadd_eq_add] using congrArg (fun z : R3 => z 2) hs₁
      have h1_0 : w₁ 0 = s₁ * v 0 + w₀ 0 := by
        simpa [vadd_eq_add] using congrArg (fun z : R3 => z 0) hs₁
      have h2_0 : u₀ 0 = s₂ * v 0 + w₀ 0 := by
        simpa [vadd_eq_add] using congrArg (fun z : R3 => z 0) hs₂
      dsimp only [u₀, w₀, w₁, R_lo, R_hi] at h1_2 h1_0 h2_0
      rw [hCR1, hCR0, hMk2, hMk2] at h1_2
      rw [hCR1, hCR0, hMk0, hMk0] at h1_0
      rw [hCR0, hCR0, hMk0, hMk0] at h2_0
      have hs₁_ne : s₁ ≠ 0 := by
        intro hs0; rw [hs0, zero_mul, zero_add] at h1_2; linarith
      have hv0 : v 0 = 0 := by
        have : s₁ * v 0 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hs₁_ne
      rw [hv0, mul_zero, zero_add] at h2_0
      linarith

    have hColPull : ∀ (j : Fin 4) (a b c : R3),
        Collinear ℝ ({rotMap j a, rotMap j b, rotMap j c} : Set R3) →
        Collinear ℝ ({a, b, c} : Set R3) := by
      intro j a b c hCol
      obtain ⟨v, hv⟩ := (collinear_iff_of_mem
        (by simp : rotMap j a ∈ ({rotMap j a, rotMap j b, rotMap j c} : Set R3))).mp hCol
      rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set R3))]
      refine ⟨(rotInv j).linear v, fun z hz => ?_⟩
      have hz_img : rotMap j z ∈ ({rotMap j a, rotMap j b, rotMap j c} : Set R3) := by
        rcases hz with rfl | rfl | rfl <;> simp
      obtain ⟨r, hr⟩ := hv (rotMap j z) hz_img
      refine ⟨r, ?_⟩
      have hApp := congrArg (rotInv j) hr
      rw [hRotLeft, AffineMap.map_vadd, LinearMap.map_smul, hRotLeft] at hApp
      exact hApp

    have hNC_all : ∀ t ∈ B, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro t ht
      dsimp only [B, sleeveBandTris] at ht
      rw [List.mem_flatMap] at ht
      rcases ht with ⟨j, _, ht_j⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_j
      rcases ht_j with rfl | rfl
      · intro hCol
        apply hNC00
        apply hColPull j u₀ u₁ w₁
        dsimp only [u₀, u₁, w₁, R_lo, R_hi]
        rwa [hRotCorner0 x_lo r_lo j, hRotCorner1 x_lo r_lo j, hRotCorner1 x_hi r_hi j]
      · intro hCol
        apply hNC01
        apply hColPull j u₀ w₁ w₀
        dsimp only [u₀, w₁, w₀, R_lo, R_hi]
        rwa [hRotCorner0 x_lo r_lo j, hRotCorner1 x_hi r_hi j, hRotCorner0 x_hi r_hi j]

    let ρ_fn : R3 → ℝ := fun x =>
      (1 - (x 0 - x_lo) / (x_hi - x_lo)) * r_lo + ((x 0 - x_lo) / (x_hi - x_lo)) * r_hi
    let E₀ : Set R3 :=
      {x : R3 | x_lo ≤ x 0 ∧ x 0 ≤ x_hi ∧ x 1 - p.1 = ρ_fn x ∧ |x 2 - p.2| ≤ ρ_fn x}

    have hρ_aff : ∀ (x y : R3) (a b : ℝ), a + b = 1 →
        ρ_fn (a • x + b • y) = a * ρ_fn x + b * ρ_fn y := by
      intro x y a b hab
      have hb : b = 1 - a := by linarith
      subst hb
      dsimp only [ρ_fn]
      have hz0 : (a • x + (1 - a) • y) 0 = a * x 0 + (1 - a) * y 0 := by simp
      rw [hz0]
      ring

    have hConv_E0 : Convex ℝ E₀ := by
      intro x hx y hy a b ha hb hab
      rcases hx with ⟨hx_lo, hx_hi, hx1, hx2⟩
      rcases hy with ⟨hy_lo, hy_hi, hy1, hy2⟩
      have hz0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
      have hz1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
      have hz2 : (a • x + b • y) 2 = a * x 2 + b * y 2 := by simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hz0]
        calc x_lo = (a + b) * x_lo := by rw [hab, one_mul]
          _ = a * x_lo + b * x_lo := by ring
          _ ≤ a * x 0 + b * y 0 := add_le_add (mul_le_mul_of_nonneg_left hx_lo ha)
              (mul_le_mul_of_nonneg_left hy_lo hb)
      · rw [hz0]
        calc a * x 0 + b * y 0
            ≤ a * x_hi + b * x_hi := add_le_add (mul_le_mul_of_nonneg_left hx_hi ha)
                (mul_le_mul_of_nonneg_left hy_hi hb)
          _ = (a + b) * x_hi := by ring
          _ = x_hi := by rw [hab, one_mul]
      · rw [hz1, hρ_aff x y a b hab]
        calc a * x 1 + b * y 1 - p.1
            = a * x 1 + b * y 1 - (a + b) * p.1 := by rw [hab, one_mul]
          _ = a * (x 1 - p.1) + b * (y 1 - p.1) := by ring
          _ = a * ρ_fn x + b * ρ_fn y := by rw [hx1, hy1]
      · rw [hz2, hρ_aff x y a b hab]
        have hlin2 : a * x 2 + b * y 2 - p.2 = a * (x 2 - p.2) + b * (y 2 - p.2) := by
          calc a * x 2 + b * y 2 - p.2
              = a * x 2 + b * y 2 - (a + b) * p.2 := by rw [hab, one_mul]
            _ = a * (x 2 - p.2) + b * (y 2 - p.2) := by ring
        rw [hlin2]
        calc |a * (x 2 - p.2) + b * (y 2 - p.2)|
            ≤ |a * (x 2 - p.2)| + |b * (y 2 - p.2)| := abs_add_le _ _
          _ = a * |x 2 - p.2| + b * |y 2 - p.2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * ρ_fn x + b * ρ_fn y :=
              add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)

    have hu₀_E0 : u₀ ∈ E₀ := by
      refine ⟨le_rfl, le_of_lt h_lt, ?_, ?_⟩
      · dsimp [u₀, R_lo, ρ_fn]; rw [hCR0, hMk0, hMk1]; ring
      · dsimp [u₀, R_lo, ρ_fn]; rw [hCR0, hMk0, hMk2, sub_self, zero_div]
        have hsub : p.2 - r_lo - p.2 = -r_lo := by ring
        rw [hsub, abs_neg, abs_of_pos hr_lo]; linarith

    have hu₁_E0 : u₁ ∈ E₀ := by
      refine ⟨le_rfl, le_of_lt h_lt, ?_, ?_⟩
      · dsimp [u₁, R_lo, ρ_fn]; rw [hCR1, hMk0, hMk1]; ring
      · dsimp [u₁, R_lo, ρ_fn]; rw [hCR1, hMk0, hMk2, sub_self, zero_div]
        have hsub : p.2 + r_lo - p.2 = r_lo := by ring
        rw [hsub, abs_of_pos hr_lo]; linarith

    have hw₀_E0 : w₀ ∈ E₀ := by
      refine ⟨le_of_lt h_lt, le_rfl, ?_, ?_⟩
      · dsimp [w₀, R_hi, ρ_fn]; rw [hCR0, hMk0, hMk1, div_self hdx_ne]; ring
      · dsimp [w₀, R_hi, ρ_fn]; rw [hCR0, hMk0, hMk2, div_self hdx_ne]
        have hsub : p.2 - r_hi - p.2 = -r_hi := by ring
        rw [hsub, abs_neg, abs_of_pos hr_hi]; linarith

    have hw₁_E0 : w₁ ∈ E₀ := by
      refine ⟨le_of_lt h_lt, le_rfl, ?_, ?_⟩
      · dsimp [w₁, R_hi, ρ_fn]; rw [hCR1, hMk0, hMk1, div_self hdx_ne]; ring
      · dsimp [w₁, R_hi, ρ_fn]; rw [hCR1, hMk0, hMk2, div_self hdx_ne]
        have hsub : p.2 + r_hi - p.2 = r_hi := by ring
        rw [hsub, abs_of_pos hr_hi]; linarith

    have hEast_eq : annTriSet (u₀, u₁, w₁) ∪ annTriSet (u₀, w₁, w₀) = E₀ := by
      apply Set.Subset.antisymm
      · rintro x (hx00 | hx01)
        · exact convexHull_min (by rintro z (rfl | rfl | rfl); exacts [hu₀_E0, hu₁_E0, hw₁_E0])
            hConv_E0 hx00
        · exact convexHull_min (by rintro z (rfl | rfl | rfl); exacts [hu₀_E0, hw₁_E0, hw₀_E0])
            hConv_E0 hx01
      · rintro x ⟨hx_lo, hx_hi, hx1, hx2⟩
        let lam : ℝ := (x 0 - x_lo) / (x_hi - x_lo)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hdx_pos)
        have hlam1 : lam ≤ 1 := (div_le_one hdx_pos).mpr (by linarith)
        have hx0_eq : (1 - lam) * x_lo + lam * x_hi = x 0 := by
          dsimp only [lam]
          have hmul : (x 0 - x_lo) / (x_hi - x_lo) * (x_hi - x_lo) = x 0 - x_lo :=
            div_mul_cancel₀ _ hdx_ne
          linarith
        let ρ : ℝ := (1 - lam) * r_lo + lam * r_hi
        have hρ_eq : ρ_fn x = ρ := rfl
        rw [hρ_eq] at hx1 hx2
        rcases abs_le.mp hx2 with ⟨hdy_lo, hdy_hi⟩
        let dy : ℝ := x 2 - p.2
        let d_diag : ℝ := -(1 - lam) * r_lo + lam * r_hi
        rcases le_total d_diag dy with h_up | h_dn
        · left
          let β : ℝ := (dy - d_diag) / (2 * r_lo)
          let α : ℝ := (1 - lam) - β
          let γ : ℝ := lam
          have hβ0 : 0 ≤ β := div_nonneg (by linarith) (by linarith)
          have hβ_hi : β ≤ 1 - lam := by
            dsimp only [β]
            rw [div_le_iff₀ (by linarith : 0 < 2 * r_lo)]
            dsimp only [dy, d_diag, ρ] at hdy_hi ⊢
            linarith
          have hComb : α • u₀ + β • u₁ + γ • w₁ = x := by
            have h2β : 2 * r_lo * β = dy - d_diag := mul_div_cancel₀ _ (by linarith)
            ext i; fin_cases i
            · change α * u₀ 0 + β * u₁ 0 + γ * w₁ 0 = x 0
              dsimp only [u₀, u₁, w₁, R_lo, R_hi]
              rw [hCR0, hCR1, hCR1, hMk0, hMk0, hMk0]
              dsimp only [α, γ]; linarith [hx0_eq]
            · change α * u₀ 1 + β * u₁ 1 + γ * w₁ 1 = x 1
              dsimp only [u₀, u₁, w₁, R_lo, R_hi]
              rw [hCR0, hCR1, hCR1, hMk1, hMk1, hMk1]
              dsimp only [α, γ, ρ] at hx1 ⊢; linarith
            · change α * u₀ 2 + β * u₁ 2 + γ * w₁ 2 = x 2
              dsimp only [u₀, u₁, w₁, R_lo, R_hi]
              rw [hCR0, hCR1, hCR1, hMk2, hMk2, hMk2]
              dsimp only [α, γ, dy, d_diag] at h2β ⊢; linarith
          rw [← hComb]
          exact hConv3 u₀ u₁ w₁ α β γ (by dsimp [α]; linarith) hβ0 hlam0 (by dsimp [α, γ]; ring)
        · right
          let α' : ℝ := 1 - lam
          let β' : ℝ := (dy + ρ) / (2 * r_hi)
          let γ' : ℝ := lam - β'
          have hβ'0 : 0 ≤ β' := div_nonneg (by dsimp [dy]; linarith) (by linarith)
          have hβ'_hi : β' ≤ lam := by
            dsimp only [β']
            rw [div_le_iff₀ (by linarith : 0 < 2 * r_hi)]
            dsimp only [dy, d_diag, ρ] at h_dn ⊢
            linarith
          have hComb : α' • u₀ + β' • w₁ + γ' • w₀ = x := by
            have h2β' : 2 * r_hi * β' = dy + ρ := mul_div_cancel₀ _ (by linarith)
            ext i; fin_cases i
            · change α' * u₀ 0 + β' * w₁ 0 + γ' * w₀ 0 = x 0
              dsimp only [u₀, w₁, w₀, R_lo, R_hi]
              rw [hCR0, hCR1, hCR0, hMk0, hMk0, hMk0]
              dsimp only [α', γ']; linarith [hx0_eq]
            · change α' * u₀ 1 + β' * w₁ 1 + γ' * w₀ 1 = x 1
              dsimp only [u₀, w₁, w₀, R_lo, R_hi]
              rw [hCR0, hCR1, hCR0, hMk1, hMk1, hMk1]
              dsimp only [α', γ', ρ] at hx1 ⊢; linarith
            · change α' * u₀ 2 + β' * w₁ 2 + γ' * w₀ 2 = x 2
              dsimp only [u₀, w₁, w₀, R_lo, R_hi]
              rw [hCR0, hCR1, hCR0, hMk2, hMk2, hMk2]
              dsimp only [α', γ', dy, ρ] at h2β' ⊢; linarith
          rw [← hComb]
          exact hConv3 u₀ w₁ w₀ α' β' γ' (by dsimp [α']; linarith) hβ'0
            (by dsimp [γ']; linarith) (by dsimp [α', γ']; ring)

    have hSide_eq : ∀ j : Fin 4,
        annTriSet (R_lo j, R_lo (nextJ j), R_hi (nextJ j)) ∪
          annTriSet (R_lo j, R_hi (nextJ j), R_hi j) = rotMap j '' E₀ := by
      intro j
      rw [← hEast_eq, Set.image_union]
      have hImgTri : ∀ a b c : R3,
          rotMap j '' convexHull ℝ ({a, b, c} : Set R3) =
            convexHull ℝ ({rotMap j a, rotMap j b, rotMap j c} : Set R3) := by
        intro a b c
        rw [AffineMap.image_convexHull]
        simp [Set.image_insert_eq]
      dsimp only [annTriSet, u₀, u₁, w₀, w₁]
      rw [hImgTri, hImgTri]
      dsimp only [R_lo, R_hi]
      rw [hRotCorner0 x_lo r_lo j, hRotCorner1 x_lo r_lo j,
          hRotCorner0 x_hi r_hi j, hRotCorner1 x_hi r_hi j]

    have hCar_B : annSurfCarrier B =
        {x : R3 | x_lo ≤ x 0 ∧ x 0 ≤ x_hi ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) = ρ_fn x} := by
      have hB_un : annSurfCarrier B = ⋃ j : Fin 4, rotMap j '' E₀ := by
        ext x
        simp only [annSurfCarrier, B, sleeveBandTris, List.mem_flatMap, List.mem_finRange,
          true_and, List.mem_cons, List.not_mem_nil, or_false, Set.mem_iUnion]
        constructor
        · rintro ⟨t, ⟨j, rfl | rfl⟩, hxt⟩
          · exact ⟨j, (hSide_eq j).subset (Or.inl hxt)⟩
          · exact ⟨j, (hSide_eq j).subset (Or.inr hxt)⟩
        · rintro ⟨j, hxj⟩
          rcases (hSide_eq j).symm.subset hxj with h0 | h1
          · exact ⟨_, ⟨j, Or.inl rfl⟩, h0⟩
          · exact ⟨_, ⟨j, Or.inr rfl⟩, h1⟩
      rw [hB_un]
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, y, ⟨hy_lo, hy_hi, hy1, hy2⟩, rfl⟩
        have hρ_rot : ρ_fn (rotMap j y) = ρ_fn y := by
          dsimp only [ρ_fn]; rw [hRot0]
        have hlam0 : 0 ≤ (y 0 - x_lo) / (x_hi - x_lo) := div_nonneg (by linarith) (le_of_lt hdx_pos)
        have hlam1 : (y 0 - x_lo) / (x_hi - x_lo) ≤ 1 := (div_le_one hdx_pos).mpr (by linarith)
        have hρ_nonneg : 0 ≤ ρ_fn y := by
          dsimp only [ρ_fn]
          exact add_nonneg (mul_nonneg (by linarith) (le_of_lt hr_lo))
            (mul_nonneg hlam0 (le_of_lt hr_hi))
        refine ⟨by rwa [hRot0], by rwa [hRot0], ?_⟩
        rw [hRotMax, hρ_rot, hy1, abs_of_nonneg hρ_nonneg, max_eq_left hy2]
      · rintro ⟨hx_lo, hx_hi, hxm⟩
        have hlam0 : 0 ≤ (x 0 - x_lo) / (x_hi - x_lo) := div_nonneg (by linarith) (le_of_lt hdx_pos)
        have hlam1 : (x 0 - x_lo) / (x_hi - x_lo) ≤ 1 := (div_le_one hdx_pos).mpr (by linarith)
        have hρ_nonneg : 0 ≤ ρ_fn x := by
          dsimp only [ρ_fn]
          exact add_nonneg (mul_nonneg (by linarith) (le_of_lt hr_lo))
            (mul_nonneg hlam0 (le_of_lt hr_hi))
        have h1_le : |x 1 - p.1| ≤ ρ_fn x := hxm ▸ le_max_left _ _
        have h2_le : |x 2 - p.2| ≤ ρ_fn x := hxm ▸ le_max_right _ _
        rcases max_choice (|x 1 - p.1|) (|x 2 - p.2|) with hm1 | hm2
        · rw [hm1] at hxm
          rcases (abs_eq hρ_nonneg).mp hxm with hp1 | hn1
          · refine ⟨0, x, ⟨hx_lo, hx_hi, hp1, h2_le⟩, rfl⟩
          · refine ⟨2, rotInv 2 x, ⟨?_, ?_, ?_, ?_⟩, hRotRight 2 x⟩
            · rw [hRotInv0]; exact hx_lo
            · rw [hRotInv0]; exact hx_hi
            · dsimp only [ρ_fn]; rw [hRotInv0]
              have hval : (rotInv 2 x) 1 - p.1 = -(x 1 - p.1) := by
                simp [rotInv, rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
              rw [hval, hn1, neg_neg]
            · dsimp only [ρ_fn]; rw [hRotInv0]
              have hval : (rotInv 2 x) 2 - p.2 = -(x 2 - p.2) := by
                simp [rotInv, rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
              rw [hval, abs_neg]; exact h2_le
        · rw [hm2] at hxm
          rcases (abs_eq hρ_nonneg).mp hxm with hp2 | hn2
          · refine ⟨1, rotInv 1 x, ⟨?_, ?_, ?_, ?_⟩, hRotRight 1 x⟩
            · rw [hRotInv0]; exact hx_lo
            · rw [hRotInv0]; exact hx_hi
            · dsimp only [ρ_fn]; rw [hRotInv0]
              have hval : (rotInv 1 x) 1 - p.1 = x 2 - p.2 := by
                simp [rotInv, rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
              rw [hval, hp2]
            · dsimp only [ρ_fn]; rw [hRotInv0]
              have hval : (rotInv 1 x) 2 - p.2 = -(x 1 - p.1) := by
                simp [rotInv, rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
              rw [hval, abs_neg]; exact h1_le
          · refine ⟨3, rotInv 3 x, ⟨?_, ?_, ?_, ?_⟩, hRotRight 3 x⟩
            · rw [hRotInv0]; exact hx_lo
            · rw [hRotInv0]; exact hx_hi
            · dsimp only [ρ_fn]; rw [hRotInv0]
              have hval : (rotInv 3 x) 1 - p.1 = -(x 2 - p.2) := by
                simp [rotInv, rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
              rw [hval, hn2, neg_neg]
            · dsimp only [ρ_fn]; rw [hRotInv0]
              have hval : (rotInv 3 x) 2 - p.2 = x 1 - p.1 := by
                simp [rotInv, rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
              rw [hval]; exact h1_le

    exact ⟨hNC_all, hCar_B⟩

  have hLoopGeom : ∀ (x₀ r : ℝ), 0 < r →
      let R := sleeveCornerRing p x₀ r
      {y : R3 | ∃ j ∈ List.finRange 4, y ∈ segment ℝ (R j) (R (nextJ j))} =
        {x : R3 | x 0 = x₀ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r} := by
    intro x₀ r hr R
    let S₀ : Set R3 := {x : R3 | x 0 = x₀ ∧ x 1 - p.1 = r ∧ |x 2 - p.2| ≤ r}
    have hSeg0 : segment ℝ (R 0) (R 1) = S₀ := by
      rw [segment_eq_image]
      apply Set.Subset.antisymm
      · rintro y ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · change (1 - θ) * (R 0) 0 + θ * (R 1) 0 = x₀
          dsimp only [R]; rw [hCR0, hCR1, hMk0, hMk0]; ring
        · change (1 - θ) * (R 0) 1 + θ * (R 1) 1 - p.1 = r
          dsimp only [R]; rw [hCR0, hCR1, hMk1, hMk1]; ring
        · change |(1 - θ) * (R 0) 2 + θ * (R 1) 2 - p.2| ≤ r
          dsimp only [R]; rw [hCR0, hCR1, hMk2, hMk2]
          have hlin : (1 - θ) * (p.2 - r) + θ * (p.2 + r) - p.2 = (2 * θ - 1) * r := by ring
          have hlo : -r ≤ (2 * θ - 1) * r := by
            have := mul_le_mul_of_nonneg_right (show (-1 : ℝ) ≤ 2 * θ - 1 by linarith) (le_of_lt hr)
            linarith
          have hhi : (2 * θ - 1) * r ≤ r := by
            have := mul_le_mul_of_nonneg_right (show 2 * θ - 1 ≤ 1 by linarith) (le_of_lt hr)
            linarith
          rw [hlin]
          exact abs_le.mpr ⟨hlo, hhi⟩
      · rintro x ⟨hx0, hx1, hx2⟩
        rcases abs_le.mp hx2 with ⟨h2_lo, h2_hi⟩
        let θ : ℝ := (x 2 - p.2 + r) / (2 * r)
        refine ⟨θ, ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith : 0 < 2 * r)).mpr (by linarith)⟩, ?_⟩
        have h2θ : 2 * r * θ = x 2 - p.2 + r := mul_div_cancel₀ _ (by linarith)
        ext i; fin_cases i
        · change (1 - θ) * (R 0) 0 + θ * (R 1) 0 = x 0
          dsimp only [R]; rw [hCR0, hCR1, hMk0, hMk0, hx0]; ring
        · change (1 - θ) * (R 0) 1 + θ * (R 1) 1 = x 1
          dsimp only [R]; rw [hCR0, hCR1, hMk1, hMk1]; linarith
        · change (1 - θ) * (R 0) 2 + θ * (R 1) 2 = x 2
          dsimp only [R]; rw [hCR0, hCR1, hMk2, hMk2]; linarith
    have hSeg_j : ∀ j : Fin 4, segment ℝ (R j) (R (nextJ j)) = rotMap j '' S₀ := by
      intro j
      rw [← hSeg0, ← convexHull_pair, ← convexHull_pair, AffineMap.image_convexHull]
      simp only [Set.image_insert_eq, Set.image_singleton]
      dsimp only [R]
      rw [hRotCorner0 x₀ r j, hRotCorner1 x₀ r j]
    ext x
    simp only [Set.mem_ofPred_eq, List.mem_finRange, true_and]
    constructor
    · rintro ⟨j, hx⟩
      rw [hSeg_j j] at hx
      rcases hx with ⟨y, ⟨hy0, hy1, hy2⟩, rfl⟩
      refine ⟨by rw [hRot0, hy0], ?_⟩
      rw [hRotMax, hy1, abs_of_pos hr, max_eq_left hy2]
    · rintro ⟨hx0, hxm⟩
      have h1_le : |x 1 - p.1| ≤ r := hxm ▸ le_max_left _ _
      have h2_le : |x 2 - p.2| ≤ r := hxm ▸ le_max_right _ _
      rcases max_choice (|x 1 - p.1|) (|x 2 - p.2|) with hm1 | hm2
      · rw [hm1] at hxm
        rcases (abs_eq (le_of_lt hr)).mp hxm with hp1 | hn1
        · refine ⟨0, ?_⟩; rw [hSeg_j 0]; exact ⟨x, ⟨hx0, hp1, h2_le⟩, rfl⟩
        · refine ⟨2, ?_⟩; rw [hSeg_j 2]; refine ⟨rotInv 2 x, ⟨?_, ?_, ?_⟩, hRotRight 2 x⟩
          · rw [hRotInv0, hx0]
          · have hval : (rotInv 2 x) 1 - p.1 = -(x 1 - p.1) := by
              simp [rotInv, rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
            rw [hval, hn1, neg_neg]
          · have hval : (rotInv 2 x) 2 - p.2 = -(x 2 - p.2) := by
              simp [rotInv, rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
            rw [hval, abs_neg]; exact h2_le
      · rw [hm2] at hxm
        rcases (abs_eq (le_of_lt hr)).mp hxm with hp2 | hn2
        · refine ⟨1, ?_⟩; rw [hSeg_j 1]; refine ⟨rotInv 1 x, ⟨?_, ?_, ?_⟩, hRotRight 1 x⟩
          · rw [hRotInv0, hx0]
          · have hval : (rotInv 1 x) 1 - p.1 = x 2 - p.2 := by
              simp [rotInv, rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
            rw [hval, hp2]
          · have hval : (rotInv 1 x) 2 - p.2 = -(x 1 - p.1) := by
              simp [rotInv, rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
            rw [hval, abs_neg]; exact h1_le
        · refine ⟨3, ?_⟩; rw [hSeg_j 3]; refine ⟨rotInv 3 x, ⟨?_, ?_, ?_⟩, hRotRight 3 x⟩
          · rw [hRotInv0, hx0]
          · have hval : (rotInv 3 x) 1 - p.1 = -(x 2 - p.2) := by
              simp [rotInv, rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
            rw [hval, hn2, neg_neg]
          · have hval : (rotInv 3 x) 2 - p.2 = x 1 - p.1 := by
              simp [rotInv, rotMap, rotAff, L_rot, p3, BraidClosure.mkR3]; ring
            rw [hval]; exact h1_le

  
  have hSub2 : ∀ (P Q : R3) (S : Set R3),
      S ⊆ ({P, Q} : Set R3) →
      S = ∅ ∨ S = {P} ∨ S = {Q} ∨ S = {P, Q} := by
    intro P Q S hS
    by_cases hP : P ∈ S <;> by_cases hQ : Q ∈ S
    · right; right; right
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun hz => hS hz, by rintro (rfl | rfl) <;> assumption⟩
    · right; left
      ext z; simp only [Set.mem_singleton_iff]
      refine ⟨fun hz => ?_, by rintro rfl; exact hP⟩
      rcases hS hz with rfl | rfl
      · rfl
      · exact False.elim (hQ hz)
    · right; right; left
      ext z; simp only [Set.mem_singleton_iff]
      refine ⟨fun hz => ?_, by rintro rfl; exact hQ⟩
      rcases hS hz with rfl | rfl
      · exact False.elim (hP hz)
      · rfl
    · left
      ext z; simp only [Set.mem_empty_iff_false, iff_false]
      intro hz
      rcases hS hz with rfl | rfl
      · exact hP hz
      · exact hQ hz

  have hTwoPt : ∀ (P Q : R3) (A₀ B₀ : Set R3),
      A₀ ⊆ ({P, Q} : Set R3) → B₀ ⊆ ({P, Q} : Set R3) →
      convexHull ℝ A₀ ∩ convexHull ℝ B₀ ⊆ convexHull ℝ (A₀ ∩ B₀) := by
    intro P Q A₀ B₀ hA₀ hB₀
    rcases hSub2 P Q A₀ hA₀ with rfl | rfl | rfl | rfl
    · rw [convexHull_empty, Set.empty_inter]; exact Set.empty_subset _
    · rcases hSub2 P Q B₀ hB₀ with rfl | rfl | rfl | rfl
      · rw [convexHull_empty, Set.inter_empty]; exact Set.empty_subset _
      · rw [convexHull_singleton]; exact subset_convexHull ℝ _
      · rw [convexHull_singleton, convexHull_singleton]; exact subset_convexHull ℝ _
      · rw [Set.inter_eq_self_of_subset_left hA₀]; exact Set.inter_subset_left
    · rcases hSub2 P Q B₀ hB₀ with rfl | rfl | rfl | rfl
      · rw [convexHull_empty, Set.inter_empty]; exact Set.empty_subset _
      · rw [convexHull_singleton, convexHull_singleton]; exact subset_convexHull ℝ _
      · rw [convexHull_singleton]; exact subset_convexHull ℝ _
      · rw [Set.inter_eq_self_of_subset_left hA₀]; exact Set.inter_subset_left
    · rw [Set.inter_eq_self_of_subset_right hB₀]; exact Set.inter_subset_right

  have hFace : ∀ (ℓ : R3 → ℝ),
      (∀ (x y : R3) (a b : ℝ), a + b = 1 → ℓ (a • x + b • y) = a * ℓ x + b * ℓ y) →
      ∀ (S : Set R3), (∀ v ∈ S, ℓ v ≤ 0) →
      (∀ x ∈ convexHull ℝ S, ℓ x ≤ 0) ∧
      {x ∈ convexHull ℝ S | ℓ x = 0} ⊆ convexHull ℝ {v ∈ S | ℓ v = 0} := by
    intro ℓ hAff S hS
    let S₀ : Set R3 := {v ∈ S | ℓ v = 0}
    have hConv_le : Convex ℝ {z : R3 | ℓ z ≤ 0} := by
      intro x hx y hy a b ha hb hab
      change ℓ (a • x + b • y) ≤ 0
      rw [hAff x y a b hab]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
    have hHull_le : ∀ x ∈ convexHull ℝ S, ℓ x ≤ 0 :=
      fun x hx => convexHull_min hS hConv_le hx
    have hConv_eq : Convex ℝ {z : R3 | ℓ z = 0} := by
      intro x hx y hy a b _ _ hab
      change ℓ (a • x + b • y) = 0
      rw [hAff x y a b hab, hx, hy]; ring
    have hZero_S0 : ∀ z ∈ convexHull ℝ S₀, ℓ z = 0 :=
      fun z hz => convexHull_min (fun v hv => hv.2) hConv_eq hz
    let C : Set R3 := {z : R3 | ℓ z < 0} ∪ convexHull ℝ S₀
    have hC_le : ∀ z ∈ C, ℓ z ≤ 0 := by
      rintro z (hz_lt | hz_0)
      · exact le_of_lt hz_lt
      · exact le_of_eq (hZero_S0 z hz_0)
    have hConv_C : Convex ℝ C := by
      intro x hx y hy a b ha hb hab
      rcases hx with hx_lt | hx_0
      · rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          rw [hb1, zero_smul, one_smul, zero_add]; exact hy
        · left
          change ℓ (a • x + b • y) < 0
          rw [hAff x y a b hab]
          have h1 : a * ℓ x < 0 := mul_neg_of_pos_of_neg ha_pos hx_lt
          have h2 : b * ℓ y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (hC_le y hy)
          linarith
      · rcases hy with hy_lt | hy_0
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            rw [ha1, one_smul, zero_smul, add_zero]; exact Or.inr hx_0
          · left
            change ℓ (a • x + b • y) < 0
            rw [hAff x y a b hab, hZero_S0 x hx_0, mul_zero, zero_add]
            exact mul_neg_of_pos_of_neg hb_pos hy_lt
        · exact Or.inr ((convex_convexHull ℝ S₀) hx_0 hy_0 ha hb hab)
    have hS_sub_C : S ⊆ C := by
      intro v hv
      rcases lt_or_eq_of_le (hS v hv) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (subset_convexHull ℝ S₀ ⟨hv, heq⟩)
    have hHull_sub_C : convexHull ℝ S ⊆ C := convexHull_min hS_sub_C hConv_C
    refine ⟨hHull_le, ?_⟩
    rintro x ⟨hxS, hx0⟩
    rcases hHull_sub_C hxS with hx_lt | hx_S0
    · exfalso; change ℓ x < 0 at hx_lt; linarith
    · exact hx_S0

  have hSep : ∀ (ℓ : R3 → ℝ),
      (∀ (x y : R3) (a b : ℝ), a + b = 1 → ℓ (a • x + b • y) = a * ℓ x + b * ℓ y) →
      ∀ (A B : Set R3),
      (∀ v ∈ A, ℓ v ≤ 0) → (∀ w ∈ B, 0 ≤ ℓ w) →
      (convexHull ℝ {v ∈ A | ℓ v = 0} ∩ convexHull ℝ {w ∈ B | ℓ w = 0} ⊆
        convexHull ℝ ({v ∈ A | ℓ v = 0} ∩ {w ∈ B | ℓ w = 0})) →
      convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ (A ∩ B) := by
    intro ℓ hAff A B hA hB hZeroInter x ⟨hxA, hxB⟩
    obtain ⟨hLeA, hFaceA⟩ := hFace ℓ hAff A hA
    obtain ⟨hLeB, hFaceB⟩ := hFace (fun z => -ℓ z)
      (fun u v a b hab => by rw [hAff u v a b hab]; ring) B
      (fun w hw => by linarith [hB w hw])
    have hx_le : ℓ x ≤ 0 := hLeA x hxA
    have hx_ge : 0 ≤ ℓ x := by have := hLeB x hxB; linarith
    have hx_eq : ℓ x = 0 := le_antisymm hx_le hx_ge
    have hxA0 : x ∈ convexHull ℝ {v ∈ A | ℓ v = 0} := hFaceA ⟨hxA, hx_eq⟩
    have hxB0 : x ∈ convexHull ℝ {w ∈ B | ℓ w = 0} := by
      have hxB0' := hFaceB ⟨hxB, neg_eq_zero.mpr hx_eq⟩
      have hSetEq : {w ∈ B | -ℓ w = 0} = {w ∈ B | ℓ w = 0} := by
        ext w; simp [neg_eq_zero]
      rwa [hSetEq] at hxB0'
    have hxAB0 := hZeroInter ⟨hxA0, hxB0⟩
    have hMono : convexHull ℝ ({v ∈ A | ℓ v = 0} ∩ {w ∈ B | ℓ w = 0}) ⊆ convexHull ℝ (A ∩ B) :=
      convexHull_mono (fun z hz => ⟨hz.1.1, hz.2.1⟩)
    exact hMono hxAB0

  have hRotConform : ∀ (j : Fin 4) (A B : Set R3),
      (convexHull ℝ (rotInv j '' A) ∩ convexHull ℝ (rotInv j '' B) ⊆
        convexHull ℝ ((rotInv j '' A) ∩ (rotInv j '' B))) →
      convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ (A ∩ B) := by
    intro j A B hRot x ⟨hxA, hxB⟩
    have hInjR : Function.Injective (rotInv j) := Function.LeftInverse.injective (hRotRight j)
    have h1 : rotInv j x ∈ convexHull ℝ (rotInv j '' A) := by
      rw [← AffineMap.image_convexHull]; exact Set.mem_image_of_mem _ hxA
    have h2 : rotInv j x ∈ convexHull ℝ (rotInv j '' B) := by
      rw [← AffineMap.image_convexHull]; exact Set.mem_image_of_mem _ hxB
    have h3 : rotInv j x ∈ convexHull ℝ ((rotInv j '' A) ∩ (rotInv j '' B)) := hRot ⟨h1, h2⟩
    rw [← Set.image_inter hInjR, ← AffineMap.image_convexHull] at h3
    rcases h3 with ⟨z, hz, hEq⟩
    have hxz : z = x := hInjR hEq
    rwa [← hxz]

  have hQuadBase0 : ∀ (x_lo r_lo x_hi r_hi : ℝ),
      0 < r_lo → 0 < r_hi →
      ∀ (d : Fin 4), d ≠ 0 →
      let R_lo := sleeveCornerRing p x_lo r_lo
      let R_hi := sleeveCornerRing p x_hi r_hi
      let Q : Fin 4 → Set R3 := fun k => {R_lo k, R_lo (nextJ k), R_hi k, R_hi (nextJ k)}
      ∀ (S₁ S₂ : Set R3), S₁ ⊆ Q 0 → S₂ ⊆ Q d →
      convexHull ℝ S₁ ∩ convexHull ℝ S₂ ⊆ convexHull ℝ (S₁ ∩ S₂) := by
    intro x_lo r_lo x_hi r_hi hr_lo hr_hi d hd_ne R_lo R_hi Q S₁ S₂ hS₁ hS₂
    fin_cases d
    · exact False.elim (hd_ne rfl)
    · let ℓ_EN : R3 → ℝ := fun x => (x 2 - p.2) - (x 1 - p.1)
      have hAff_EN : ∀ (x y : R3) (a b : ℝ), a + b = 1 →
          ℓ_EN (a • x + b • y) = a * ℓ_EN x + b * ℓ_EN y := by
        intro x y a b hab
        have hb : b = 1 - a := by linarith
        subst hb; dsimp only [ℓ_EN]; simp; ring
      refine hSep ℓ_EN hAff_EN S₁ S₂ (fun v hv => ?_) (fun w hw => ?_) ?_
      · rcases hS₁ hv with rfl | rfl | rfl | rfl <;>
          dsimp only [ℓ_EN, R_lo, R_hi] <;>
          rw [hCornerIf] <;> simp [nextJ, BraidClosure.mkR3] <;> linarith
      · rcases hS₂ hw with rfl | rfl | rfl | rfl <;>
          dsimp only [ℓ_EN, R_lo, R_hi] <;>
          rw [hCornerIf] <;> simp [nextJ, BraidClosure.mkR3] <;> linarith
      · refine hTwoPt (R_lo 1) (R_hi 1) _ _ (fun v ⟨hv, hv0⟩ => ?_) (fun w ⟨hw, hw0⟩ => ?_)
        · rcases hS₁ hv with rfl | rfl | rfl | rfl
          · exfalso; dsimp only [ℓ_EN, R_lo] at hv0; rw [hCornerIf] at hv0
            simp [BraidClosure.mkR3] at hv0; linarith
          · exact Or.inl rfl
          · exfalso; dsimp only [ℓ_EN, R_hi] at hv0; rw [hCornerIf] at hv0
            simp [BraidClosure.mkR3] at hv0; linarith
          · exact Or.inr rfl
        · rcases hS₂ hw with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exfalso; dsimp only [ℓ_EN, R_lo] at hw0; rw [hCornerIf] at hw0
            simp [nextJ, BraidClosure.mkR3] at hw0; linarith
          · exact Or.inr rfl
          · exfalso; dsimp only [ℓ_EN, R_hi] at hw0; rw [hCornerIf] at hw0
            simp [nextJ, BraidClosure.mkR3] at hw0; linarith
    · let ℓ_WE : R3 → ℝ := fun x => -(x 1 - p.1)
      have hAff_WE : ∀ (x y : R3) (a b : ℝ), a + b = 1 →
          ℓ_WE (a • x + b • y) = a * ℓ_WE x + b * ℓ_WE y := by
        intro x y a b hab
        have hb : b = 1 - a := by linarith
        subst hb; dsimp only [ℓ_WE]; simp; ring
      refine hSep ℓ_WE hAff_WE S₁ S₂ (fun v hv => ?_) (fun w hw => ?_) ?_
      · rcases hS₁ hv with rfl | rfl | rfl | rfl <;>
          dsimp only [ℓ_WE, R_lo, R_hi] <;>
          rw [hCornerIf] <;> simp [nextJ, BraidClosure.mkR3] <;> linarith
      · rcases hS₂ hw with rfl | rfl | rfl | rfl <;>
          dsimp only [ℓ_WE, R_lo, R_hi] <;>
          rw [hCornerIf] <;> simp [nextJ, BraidClosure.mkR3] <;> linarith
      · refine hTwoPt (R_lo 0) (R_hi 0) _ _ (fun v ⟨hv, hv0⟩ => ?_) (fun w ⟨hw, hw0⟩ => ?_)
        · exfalso
          rcases hS₁ hv with rfl | rfl | rfl | rfl <;>
            dsimp only [ℓ_WE, R_lo, R_hi] at hv0 <;>
            rw [hCornerIf] at hv0 <;> simp [nextJ, BraidClosure.mkR3] at hv0 <;> linarith
        · exfalso
          rcases hS₂ hw with rfl | rfl | rfl | rfl <;>
            dsimp only [ℓ_WE, R_lo, R_hi] at hw0 <;>
            rw [hCornerIf] at hw0 <;> simp [nextJ, BraidClosure.mkR3] at hw0 <;> linarith
    · let ℓ_ES : R3 → ℝ := fun x => -(x 2 - p.2) - (x 1 - p.1)
      have hAff_ES : ∀ (x y : R3) (a b : ℝ), a + b = 1 →
          ℓ_ES (a • x + b • y) = a * ℓ_ES x + b * ℓ_ES y := by
        intro x y a b hab
        have hb : b = 1 - a := by linarith
        subst hb; dsimp only [ℓ_ES]; simp; ring
      refine hSep ℓ_ES hAff_ES S₁ S₂ (fun v hv => ?_) (fun w hw => ?_) ?_
      · rcases hS₁ hv with rfl | rfl | rfl | rfl <;>
          dsimp only [ℓ_ES, R_lo, R_hi] <;>
          rw [hCornerIf] <;> simp [nextJ, BraidClosure.mkR3] <;> linarith
      · rcases hS₂ hw with rfl | rfl | rfl | rfl <;>
          dsimp only [ℓ_ES, R_lo, R_hi] <;>
          rw [hCornerIf] <;> simp [nextJ, BraidClosure.mkR3] <;> linarith
      · refine hTwoPt (R_lo 0) (R_hi 0) _ _ (fun v ⟨hv, hv0⟩ => ?_) (fun w ⟨hw, hw0⟩ => ?_)
        · rcases hS₁ hv with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exfalso; dsimp only [ℓ_ES, R_lo] at hv0; rw [hCornerIf] at hv0
            simp [nextJ, BraidClosure.mkR3] at hv0; linarith
          · exact Or.inr rfl
          · exfalso; dsimp only [ℓ_ES, R_hi] at hv0; rw [hCornerIf] at hv0
            simp [nextJ, BraidClosure.mkR3] at hv0; linarith
        · rcases hS₂ hw with rfl | rfl | rfl | rfl
          · exfalso; dsimp only [ℓ_ES, R_lo] at hw0; rw [hCornerIf] at hw0
            simp [BraidClosure.mkR3] at hw0; linarith
          · exact Or.inl rfl
          · exfalso; dsimp only [ℓ_ES, R_hi] at hw0; rw [hCornerIf] at hw0
            simp [BraidClosure.mkR3] at hw0; linarith
          · exact Or.inr rfl

  have hQuadDiffSide : ∀ (x_lo r_lo x_hi r_hi : ℝ),
      0 < r_lo → 0 < r_hi →
      let R_lo := sleeveCornerRing p x_lo r_lo
      let R_hi := sleeveCornerRing p x_hi r_hi
      let Q : Fin 4 → Set R3 := fun k => {R_lo k, R_lo (nextJ k), R_hi k, R_hi (nextJ k)}
      ∀ (j₁ j₂ : Fin 4), j₁ ≠ j₂ →
      ∀ (S₁ S₂ : Set R3), S₁ ⊆ Q j₁ → S₂ ⊆ Q j₂ →
      convexHull ℝ S₁ ∩ convexHull ℝ S₂ ⊆ convexHull ℝ (S₁ ∩ S₂) := by
    intro x_lo r_lo x_hi r_hi hr_lo hr_hi R_lo R_hi Q j₁ j₂ hj_ne S₁ S₂ hS₁ hS₂
    apply hRotConform j₁
    let d : Fin 4 := ⟨(j₂.val + 4 - j₁.val) % 4, Nat.mod_lt _ (by decide)⟩
    have hd_ne : d ≠ 0 := by
      fin_cases j₁ <;> fin_cases j₂ <;> dsimp [d] <;> first | exact False.elim (hj_ne rfl) | decide
    have hNextShift : ∀ (k₁ k₂ : Fin 4),
        (⟨((nextJ k₂).val + 4 - k₁.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
          nextJ ⟨(k₂.val + 4 - k₁.val) % 4, Nat.mod_lt _ (by decide)⟩ := by
      decide
    have hSelfShift : ∀ k : Fin 4,
        (⟨(k.val + 4 - k.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0 := by
      decide
    refine hQuadBase0 x_lo r_lo x_hi r_hi hr_lo hr_hi d hd_ne (rotInv j₁ '' S₁) (rotInv j₁ '' S₂) ?_ ?_
    · rintro y ⟨z, hz, rfl⟩
      rcases hS₁ hz with rfl | rfl | rfl | rfl
      · dsimp only [R_lo]; rw [hRotInvCorner, hSelfShift]; simp
      · dsimp only [R_lo]; rw [hRotInvCorner, hNextShift, hSelfShift]; simp
      · dsimp only [R_hi]; rw [hRotInvCorner, hSelfShift]; simp
      · dsimp only [R_hi]; rw [hRotInvCorner, hNextShift, hSelfShift]; simp
    · rintro y ⟨z, hz, rfl⟩
      rcases hS₂ hz with rfl | rfl | rfl | rfl
      · dsimp only [R_lo]; rw [hRotInvCorner]; simp [d]
      · dsimp only [R_lo]; rw [hRotInvCorner, hNextShift]; simp [d]
      · dsimp only [R_hi]; rw [hRotInvCorner]; simp [d]
      · dsimp only [R_hi]; rw [hRotInvCorner, hNextShift]; simp [d]

  have hSameSideDiag : ∀ (x_lo r_lo x_hi r_hi : ℝ),
      x_lo < x_hi → 0 < r_lo → 0 < r_hi →
      let R_lo := sleeveCornerRing p x_lo r_lo
      let R_hi := sleeveCornerRing p x_hi r_hi
      ∀ j : Fin 4,
      let A := ({R_lo j, R_hi (nextJ j), R_hi j} : Set R3)
      let B := ({R_lo j, R_lo (nextJ j), R_hi (nextJ j)} : Set R3)
      convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ (A ∩ B) := by
    intro x_lo r_lo x_hi r_hi h_lt hr_lo hr_hi R_lo R_hi j A B
    apply hRotConform j
    let u₀ := R_lo 0
    let u₁ := R_lo 1
    let w₀ := R_hi 0
    let w₁ := R_hi 1
    have hImgA : rotInv j '' A = ({u₀, w₁, w₀} : Set R3) := by
      have h0 : rotInv j (R_lo j) = u₀ := by
        dsimp [u₀, R_lo]; rw [← hRotCorner0 x_lo r_lo j, hRotLeft]
      have h1 : rotInv j (R_hi (nextJ j)) = w₁ := by
        dsimp [w₁, R_hi]; rw [← hRotCorner1 x_hi r_hi j, hRotLeft]
      have h2 : rotInv j (R_hi j) = w₀ := by
        dsimp [w₀, R_hi]; rw [← hRotCorner0 x_hi r_hi j, hRotLeft]
      dsimp only [A]
      simp [Set.image_insert_eq, h0, h1, h2]
    have hImgB : rotInv j '' B = ({u₀, u₁, w₁} : Set R3) := by
      have h0 : rotInv j (R_lo j) = u₀ := by
        dsimp [u₀, R_lo]; rw [← hRotCorner0 x_lo r_lo j, hRotLeft]
      have h1 : rotInv j (R_lo (nextJ j)) = u₁ := by
        dsimp [u₁, R_lo]; rw [← hRotCorner1 x_lo r_lo j, hRotLeft]
      have h2 : rotInv j (R_hi (nextJ j)) = w₁ := by
        dsimp [w₁, R_hi]; rw [← hRotCorner1 x_hi r_hi j, hRotLeft]
      dsimp only [B]
      simp [Set.image_insert_eq, h0, h1, h2]
    rw [hImgA, hImgB]
    let ℓ_diag : R3 → ℝ := fun x =>
      (x 2 - p.2) * (x_hi - x_lo) + (x_hi - x 0) * r_lo - (x 0 - x_lo) * r_hi
    have hAff_diag : ∀ (x y : R3) (a b : ℝ), a + b = 1 →
        ℓ_diag (a • x + b • y) = a * ℓ_diag x + b * ℓ_diag y := by
      intro x y a b hab
      have hb : b = 1 - a := by linarith
      subst hb; dsimp only [ℓ_diag]; simp; ring
    have hdx_pos : 0 < x_hi - x_lo := by linarith
    have hpos_lo : 0 < r_lo * (x_hi - x_lo) := mul_pos hr_lo hdx_pos
    have hpos_hi : 0 < r_hi * (x_hi - x_lo) := mul_pos hr_hi hdx_pos
    refine hSep ℓ_diag hAff_diag {u₀, w₁, w₀} {u₀, u₁, w₁}
      (fun v hv => ?_) (fun w hw => ?_) ?_
    · rcases hv with rfl | rfl | rfl
      · dsimp only [ℓ_diag, u₀, R_lo]; rw [hCR0, hMk0, hMk2]; linarith
      · dsimp only [ℓ_diag, w₁, R_hi]; rw [hCR1, hMk0, hMk2]; linarith
      · dsimp only [ℓ_diag, w₀, R_hi]; rw [hCR0, hMk0, hMk2]
        have hEq : (p.2 - r_hi - p.2) * (x_hi - x_lo) + (x_hi - x_hi) * r_lo -
            (x_hi - x_lo) * r_hi = -(2 * (r_hi * (x_hi - x_lo))) := by ring
        rw [hEq]; linarith
    · rcases hw with rfl | rfl | rfl
      · dsimp only [ℓ_diag, u₀, R_lo]; rw [hCR0, hMk0, hMk2]; linarith
      · dsimp only [ℓ_diag, u₁, R_lo]; rw [hCR1, hMk0, hMk2]
        have hEq : (p.2 + r_lo - p.2) * (x_hi - x_lo) + (x_hi - x_lo) * r_lo -
            (x_lo - x_lo) * r_hi = 2 * (r_lo * (x_hi - x_lo)) := by ring
        rw [hEq]; linarith
      · dsimp only [ℓ_diag, w₁, R_hi]; rw [hCR1, hMk0, hMk2]; linarith
    · refine hTwoPt u₀ w₁ _ _ (fun v ⟨hv, hv0⟩ => ?_) (fun w ⟨hw, hw0⟩ => ?_)
      · rcases hv with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso
          dsimp only [ℓ_diag, w₀, R_hi] at hv0
          rw [hCR0, hMk0, hMk2] at hv0
          have hEq : (p.2 - r_hi - p.2) * (x_hi - x_lo) + (x_hi - x_hi) * r_lo -
              (x_hi - x_lo) * r_hi = -(2 * (r_hi * (x_hi - x_lo))) := by ring
          rw [hEq] at hv0; linarith
      · rcases hw with rfl | rfl | rfl
        · exact Or.inl rfl
        · exfalso
          dsimp only [ℓ_diag, u₁, R_lo] at hw0
          rw [hCR1, hMk0, hMk2] at hw0
          have hEq : (p.2 + r_lo - p.2) * (x_hi - x_lo) + (x_hi - x_lo) * r_lo -
              (x_lo - x_lo) * r_hi = 2 * (r_lo * (x_hi - x_lo)) := by ring
          rw [hEq] at hw0; linarith
        · exact Or.inr rfl

  have hSameBandInter : ∀ (x_lo r_lo x_hi r_hi : ℝ),
      x_lo < x_hi → 0 < r_lo → 0 < r_hi →
      let B := sleeveBandTris (sleeveCornerRing p x_lo r_lo) (sleeveCornerRing p x_hi r_hi)
      ∀ t₁ ∈ B, ∀ t₂ ∈ B,
      annTriSet t₁ ∩ annTriSet t₂ ⊆
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    intro x_lo r_lo x_hi r_hi h_lt hr_lo hr_hi B t₁ ht₁ t₂ ht₂
    let R_lo := sleeveCornerRing p x_lo r_lo
    let R_hi := sleeveCornerRing p x_hi r_hi
    dsimp only [B, sleeveBandTris] at ht₁ ht₂
    rw [List.mem_flatMap] at ht₁ ht₂
    rcases ht₁ with ⟨j₁, _, ht₁_j⟩
    rcases ht₂ with ⟨j₂, _, ht₂_j⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁_j ht₂_j
    by_cases hj : j₁ = j₂
    · subst hj
      rcases ht₁_j with rfl | rfl <;> rcases ht₂_j with rfl | rfl
      · rw [Set.inter_self, Set.inter_self]; exact subset_rfl
      · dsimp only [annTriSet]
        rw [Set.inter_comm, Set.inter_comm ({R_lo j₁, R_lo (nextJ j₁), R_hi (nextJ j₁)} : Set R3)]
        exact hSameSideDiag x_lo r_lo x_hi r_hi h_lt hr_lo hr_hi j₁
      · dsimp only [annTriSet]
        exact hSameSideDiag x_lo r_lo x_hi r_hi h_lt hr_lo hr_hi j₁
      · rw [Set.inter_self, Set.inter_self]; exact subset_rfl
    · refine hQuadDiffSide x_lo r_lo x_hi r_hi hr_lo hr_hi j₁ j₂ hj _ _ ?_ ?_
      · rcases ht₁_j with rfl | rfl <;> (rintro z (rfl | rfl | rfl) <;> simp [nextJ])
      · rcases ht₂_j with rfl | rfl <;> (rintro z (rfl | rfl | rfl) <;> simp [nextJ])

  have hCrossBandInter :
      ∀ t₁ ∈ sleeveBandTris (V 0) (V 1), ∀ t₂ ∈ sleeveBandTris (V 1) (V 2),
      annTriSet t₁ ∩ annTriSet t₂ ⊆
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    intro t₁ ht₁ t₂ ht₂
    dsimp only [sleeveBandTris] at ht₁ ht₂
    rw [List.mem_flatMap] at ht₁ ht₂
    rcases ht₁ with ⟨j₁, _, ht₁_j⟩
    rcases ht₂ with ⟨j₂, _, ht₂_j⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁_j ht₂_j
    let ℓ_band : R3 → ℝ := fun x => x 0 - x_b
    have hAff_band : ∀ (x y : R3) (a b : ℝ), a + b = 1 →
        ℓ_band (a • x + b • y) = a * ℓ_band x + b * ℓ_band y := by
      intro x y a b hab
      have hb : b = 1 - a := by linarith
      subst hb; dsimp only [ℓ_band]; simp; ring
    have hV0_0 : ∀ k : Fin 4, (V 0 k) 0 = x_a := fun k => hCorner0 x_a r_a k
    have hV1_0 : ∀ k : Fin 4, (V 1 k) 0 = x_b := fun k => hCorner0 x_b r_b k
    have hV2_0 : ∀ k : Fin 4, (V 2 k) 0 = x_c := fun k => hCorner0 x_c r_c k
    refine hSep ℓ_band hAff_band {t₁.1, t₁.2.1, t₁.2.2} {t₂.1, t₂.2.1, t₂.2.2}
      (fun v hv => ?_) (fun w hw => ?_) ?_
    · rcases ht₁_j with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        dsimp only [ℓ_band] <;> (first | rw [hV0_0] | rw [hV1_0]) <;> linarith
    · rcases ht₂_j with rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        dsimp only [ℓ_band] <;> (first | rw [hV1_0] | rw [hV2_0]) <;> linarith
    · have hSubA0 : {v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) | ℓ_band v = 0} ⊆
          ({V 1 j₁, V 1 (nextJ j₁)} : Set R3) := by
        rintro v ⟨hv, hv0⟩
        rcases ht₁_j with rfl | rfl
        · rcases hv with rfl | rfl | rfl
          · exfalso; dsimp only [ℓ_band] at hv0; rw [hV0_0] at hv0; linarith
          · exfalso; dsimp only [ℓ_band] at hv0; rw [hV0_0] at hv0; linarith
          · exact Or.inr rfl
        · rcases hv with rfl | rfl | rfl
          · exfalso; dsimp only [ℓ_band] at hv0; rw [hV0_0] at hv0; linarith
          · exact Or.inr rfl
          · exact Or.inl rfl
      have hSubB0 : {w ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) | ℓ_band w = 0} ⊆
          ({V 1 j₂, V 1 (nextJ j₂)} : Set R3) := by
        rintro w ⟨hw, hw0⟩
        rcases ht₂_j with rfl | rfl
        · rcases hw with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; dsimp only [ℓ_band] at hw0; rw [hV2_0] at hw0; linarith
        · rcases hw with rfl | rfl | rfl
          · exact Or.inl rfl
          · exfalso; dsimp only [ℓ_band] at hw0; rw [hV2_0] at hw0; linarith
          · exfalso; dsimp only [ℓ_band] at hw0; rw [hV2_0] at hw0; linarith
      by_cases hj : j₁ = j₂
      · subst hj
        exact hTwoPt (V 1 j₁) (V 1 (nextJ j₁)) _ _ hSubA0 hSubB0
      · refine hQuadDiffSide x_b r_b x_b r_b hr_b hr_b j₁ j₂ hj _ _
          (fun z hz => ?_) (fun z hz => ?_)
        · rcases hSubA0 hz with rfl | rfl <;> simp [V, xRing, rRing]
        · rcases hSubB0 hz with rfl | rfl <;> simp [V, xRing, rRing]

  have hConfAll : ∀ t₁ ∈ T_dom, ∀ t₂ ∈ T_dom,
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    intro t₁ ht₁ t₂ ht₂
    apply Set.Subset.antisymm
    · change t₁ ∈ sleeveBandTris (V 0) (V 1) ++ sleeveBandTris (V 1) (V 2) at ht₁
      change t₂ ∈ sleeveBandTris (V 0) (V 1) ++ sleeveBandTris (V 1) (V 2) at ht₂
      rcases List.mem_append.mp ht₁ with ht₁_0 | ht₁_1 <;>
        rcases List.mem_append.mp ht₂ with ht₂_0 | ht₂_1
      · exact hSameBandInter x_a r_a x_b r_b h_ab hr_a hr_b t₁ ht₁_0 t₂ ht₂_0
      · exact hCrossBandInter t₁ ht₁_0 t₂ ht₂_1
      · rw [Set.inter_comm (annTriSet t₁),
            Set.inter_comm ({t₁.1, t₁.2.1, t₁.2.2} : Set R3)]
        exact hCrossBandInter t₂ ht₂_0 t₁ ht₁_1
      · exact hSameBandInter x_b r_b x_c r_c h_bc hr_b hr_c t₁ ht₁_1 t₂ ht₂_1
    · exact Set.subset_inter
        (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right)

  
  obtain ⟨hNC_0, hCar_0⟩ := hBandGeom x_a r_a x_b r_b h_ab hr_a hr_b
  obtain ⟨hNC_1, hCar_1⟩ := hBandGeom x_b r_b x_c r_c h_bc hr_b hr_c

  have hNC_dom : ∀ t ∈ T_dom, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro t ht
    change t ∈ sleeveBandTris (V 0) (V 1) ++ sleeveBandTris (V 1) (V 2) at ht
    rcases List.mem_append.mp ht with ht0 | ht1
    · exact hNC_0 t ht0
    · exact hNC_1 t ht1

  have hOri : IsOrientedTriSurf2 T_dom :=
    ⟨hT_nodup, hDir_nodup, hNC_dom, hConfAll, hFans⟩

  have hV0_eq : V 0 = sleeveCornerRing p x_a r_a := rfl
  have hV1_eq : V 1 = sleeveCornerRing p x_b r_b := rfl
  have hV2_eq : V 2 = sleeveCornerRing p x_c r_c := rfl

  have hSurfCar : annSurfCarrier T_dom =
      ({x : R3 | x_a ≤ x 0 ∧ x 0 ≤ x_b ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) =
            (1 - (x 0 - x_a) / (x_b - x_a)) * r_a + ((x 0 - x_a) / (x_b - x_a)) * r_b} ∪
       {x : R3 | x_b ≤ x 0 ∧ x 0 ≤ x_c ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) =
            (1 - (x 0 - x_b) / (x_c - x_b)) * r_b + ((x 0 - x_b) / (x_c - x_b)) * r_c}) := by
    change annSurfCarrier (sleeveBandTris (V 0) (V 1) ++ sleeveBandTris (V 1) (V 2)) = _
    rw [hCar_append, hV0_eq, hV1_eq, hV2_eq, hCar_0, hCar_1]

  have hBdryCar : annBdryCarrier T_dom =
      ({x : R3 | x 0 = x_a ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_a} ∪
       {x : R3 | x 0 = x_c ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_c}) := by
    have hSplit : annBdryCarrier T_dom =
        {y : R3 | ∃ j ∈ List.finRange 4,
          y ∈ segment ℝ (sleeveCornerRing p x_a r_a j) (sleeveCornerRing p x_a r_a (nextJ j))} ∪
        {y : R3 | ∃ j ∈ List.finRange 4,
          y ∈ segment ℝ (sleeveCornerRing p x_c r_c j) (sleeveCornerRing p x_c r_c (nextJ j))} := by
      dsimp only [annBdryCarrier]
      rw [hBdry_eq, hV0_eq, hV2_eq]
      ext y
      simp only [List.mem_append, List.mem_map, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e, (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩), hy⟩
        · exact Or.inl ⟨j, hj, hy⟩
        · rw [segment_symm ℝ] at hy
          exact Or.inr ⟨j, hj, hy⟩
      · rintro (⟨j, hj, hy⟩ | ⟨j, hj, hy⟩)
        · exact ⟨_, Or.inl ⟨j, hj, rfl⟩, hy⟩
        · rw [segment_symm ℝ] at hy
          exact ⟨_, Or.inr ⟨j, hj, rfl⟩, hy⟩
    rw [hSplit, hLoopGeom x_a r_a hr_a, hLoopGeom x_c r_c hr_c]

  exact ⟨hT_ne, hOri, hPreconn, hChi, hSurfCar, hBdryCar⟩

