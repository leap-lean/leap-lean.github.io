import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part154
import Submission.ConwayDiagram.ZeroHandle.Part163

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem outer_and_inner_shell12_manifold_gluing : ∀ (W₁₁ M_out M_col : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι_out : (Fin M_out.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_col : (Fin M_col.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (S_out S_mid_out : Set (Fin M_out.n → ℝ))
      (S_mid_col B_in_col : Set (Fin M_col.n → ℝ))
      (v_r2 v_rout : Fin 4 → Fin M_out.n)
      (w_r2 w_r1 : Fin 4 → Fin M_col.n)
      (r₂ r_out : ℝ),
      5 / 16 < r₂ →
      r₂ < r_out →
      r_out < 1 / 2 →
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M_out →
      Set.InjOn ι_out M_out.carrier →
      Disjoint (ι_out '' M_out.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      IsClosed S_out →
      IsClosed S_mid_out →
      Disjoint S_out S_mid_out →
      M_out.bdryCarrier = S_out ∪ S_mid_out →
      wtHasOuterShell12 W₁₁ M_out t₀ ι_out S_mid_out r₂ r_out v_r2 v_rout →
      IsZHOrientablePLMan3 M_col →
      Set.InjOn ι_col M_col.carrier →
      ι_col '' M_col.carrier =
        zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4)) →
      IsClosed S_mid_col →
      IsClosed B_in_col →
      Disjoint S_mid_col B_in_col →
      M_col.bdryCarrier = S_mid_col ∪ B_in_col →
      ι_col '' B_in_col = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) →
      wtHasInnerShell12 W₁₁ M_col t₀ ι_col S_mid_col (5 / 16) r₂ w_r2 w_r1 →
      ∃ (M₃ : ZHCombMan3)
        (ι₃_m : (Fin M₃.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (S_bdry₃ B_in₃ : Set (Fin M₃.n → ℝ))
        (φ_out : Fin M_out.n → Fin M₃.n)
        (φ_col : Fin M_col.n → Fin M₃.n),
        IsZHOrientablePLMan3 M₃ ∧
        Set.InjOn ι₃_m M₃.carrier ∧
        ι₃_m '' M₃.carrier = (ι_out '' M_out.carrier) ∪ (ι_col '' M_col.carrier) ∧
        Disjoint (ι₃_m '' M₃.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) ∧
        IsClosed S_bdry₃ ∧
        IsClosed B_in₃ ∧
        Disjoint S_bdry₃ B_in₃ ∧
        M₃.bdryCarrier = S_bdry₃ ∪ B_in₃ ∧
        ι₃_m '' S_bdry₃ = ι_out '' S_out ∧
        ι₃_m '' B_in₃ = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) ∧
        Function.Injective φ_out ∧
        Function.Injective φ_col ∧
        (∀ x : Fin M_out.n → ℝ, ι₃_m (wtPushBaryLin φ_out x) = ι_out x) ∧
        (∀ y : Fin M_col.n → ℝ, ι₃_m (wtPushBaryLin φ_col y) = ι_col y) ∧
        (∀ f : Finset (Fin M_out.n),
          M_out.isBdryFace f →
          zhSimplexCarrier M_out.n f ⊆ S_out →
          M₃.isBdryFace (f.image φ_out) ∧
          zhSimplexCarrier M₃.n (f.image φ_out) ⊆ S_bdry₃ ∧
          (∀ x ∈ zhSimplexCarrier M_out.n f,
            wtPushBaryLin φ_out x ∈ zhSimplexCarrier M₃.n (f.image φ_out))) ∧
        (∀ f : Finset (Fin M_col.n),
          M_col.isBdryFace f →
          zhSimplexCarrier M_col.n f ⊆ B_in_col →
          M₃.isBdryFace (f.image φ_col) ∧
          zhSimplexCarrier M₃.n (f.image φ_col) ⊆ B_in₃ ∧
          (∀ y ∈ zhSimplexCarrier M_col.n f,
            wtPushBaryLin φ_col y ∈ zhSimplexCarrier M₃.n (f.image φ_col))) :=
by
  classical
  intro W₁₁ M_out M_col t₀ ι_out ι_col S_out S_mid_out S_mid_col B_in_col
    v_r2 v_rout w_r2 w_r1 r₂ r_out
    hr₂_lo _hr₂_hi _hrout_hi hMan_W11 ht₀
    hMan_out hInj_out hDisj_out_r2 hCl_Sout hCl_Smid_out hDisj_out_bdry hBdry_out hSh_out
    hMan_col hInj_col hImg_col hCl_Smid_col hCl_Bin_col hDisj_col_bdry hBdry_col hImg_Bin_col hSh_col

  let M₃ : ZHCombMan3 := oisgMan3 M_out M_col v_r2 w_r2
  let φ_out : Fin M_out.n → Fin M₃.n := oisgPhiOut M_out.n M_col.n w_r2
  let φ_col : Fin M_col.n → Fin M₃.n := oisgPhiCol M_out.n M_col.n v_r2 w_r2
  let ι₃_m : (Fin M₃.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := oisgIota M_out M_col ι_out ι_col w_r2
  let S_bdry₃ : Set (Fin M₃.n → ℝ) := wtPushBaryLin φ_out '' S_out
  let B_in₃ : Set (Fin M₃.n → ℝ) := wtPushBaryLin φ_col '' B_in_col

  have hTets_M3 :
      M₃.tets = M_out.tets.map (oisgMapTet4 φ_out) ++ M_col.tets.map (oisgMapTet4 φ_col) := rfl

  have hCard4 : (zhTetFinset t₀).card = 4 := hMan_W11.2.2.1 t₀ ht₀

  have hBdryFaceTet : ∀ (K : ZHCombMan3) (f : Finset (Fin K.n)),
      K.isBdryFace f → ∃ t ∈ K.tets, f ⊆ zhTetFinset t := by
    intro K f ⟨_, hlen⟩
    cases hL : K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil =>
        rw [hL] at hlen
        cases hlen
    | cons t ts =>
        have ht : t ∈ K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
          rw [hL]; simp
        obtain ⟨ht_mem, ht_sub⟩ := List.mem_filter.mp ht
        exact ⟨t, ht_mem, of_decide_eq_true ht_sub⟩

  have hBdrySubCarrier : ∀ K : ZHCombMan3, K.bdryCarrier ⊆ K.carrier := by
    rintro K w ⟨f, hf, hw_nn, hw_sum, hw_supp⟩
    obtain ⟨t, ht_mem, hf_sub⟩ := hBdryFaceTet K f hf
    exact ⟨t, ht_mem, hw_nn, hw_sum, fun i hi => hw_supp i (fun hif => hi (hf_sub hif))⟩

  have hSout_sub : S_out ⊆ M_out.carrier :=
    fun _ hx => hBdrySubCarrier M_out (hBdry_out ▸ Or.inl hx)

  have hBin_sub : B_in_col ⊆ M_col.carrier :=
    fun _ hy => hBdrySubCarrier M_col (hBdry_col ▸ Or.inr hy)

  obtain ⟨hInj_φout, hInj_φcol, hφ_r2, hφ_overlap, hι3_φout, hι3_φcol,
      _hCarr_M3, hSeam, hInj_ι3, hImg_M3, hDisj_M3_14,
      hCl_Sbdry3, hCl_Bin3, hDisj_S3Bin3, hImg_Sbdry3, hImg_Bin3⟩ :=
    oisg_carrier_inj_and_hom_tet_disjoint W₁₁ M_out M_col t₀ ι_out ι_col
      S_out S_mid_out S_mid_col B_in_col v_r2 v_rout w_r2 w_r1 r₂ r_out
      hr₂_lo hCard4 hInj_out hDisj_out_r2 hCl_Sout hSout_sub hSh_out
      hInj_col hImg_col hCl_Bin_col hBin_sub hImg_Bin_col hSh_col

  obtain ⟨hTetsNe_M3, hNodup_M3, hCard4_M3, hNoOrphan_M3, hFaceMult_M3, hOriCancel_M3,
      hBdryIff_M3, hBdry_M3, hPushFace_out, hPushFace_col⟩ :=
    oisg_shell12_combinatorics_and_bdry_cancel W₁₁ M_out M_col t₀ ι_out ι_col
      S_out S_mid_out S_mid_col B_in_col v_r2 v_rout w_r2 w_r1 r₂ r_out
      hMan_out hCl_Sout hCl_Smid_out hDisj_out_bdry hBdry_out hSh_out
      hMan_col hCl_Smid_col hCl_Bin_col hDisj_col_bdry hBdry_col hSh_col

  change Function.Injective φ_out at hInj_φout
  change Function.Injective φ_col at hInj_φcol
  change ∀ j : Fin 4, φ_col (w_r2 j) = φ_out (v_r2 j) at hφ_r2
  change ∀ (u : Fin M_out.n) (w : Fin M_col.n),
    φ_out u = φ_col w → ∃ j : Fin 4, u = v_r2 j ∧ w = w_r2 j at hφ_overlap
  change ∀ x : Fin M_out.n → ℝ, ι₃_m (wtPushBaryLin φ_out x) = ι_out x at hι3_φout
  change ∀ y : Fin M_col.n → ℝ, ι₃_m (wtPushBaryLin φ_col y) = ι_col y at hι3_φcol
  change ∀ x ∈ M_out.carrier, ∀ y ∈ M_col.carrier, ι_out x = ι_col y →
    x ∈ S_mid_out ∧ y ∈ S_mid_col ∧ wtPushBaryLin φ_out x = wtPushBaryLin φ_col y at hSeam
  change ∀ f : Finset (Fin M₃.n),
    M₃.isBdryFace f ↔
      (∃ f₀ : Finset (Fin M_out.n),
        M_out.isBdryFace f₀ ∧ zhSimplexCarrier M_out.n f₀ ⊆ S_out ∧ f = f₀.image φ_out) ∨
      (∃ f₁ : Finset (Fin M_col.n),
        M_col.isBdryFace f₁ ∧ zhSimplexCarrier M_col.n f₁ ⊆ B_in_col ∧ f = f₁.image φ_col)
    at hBdryIff_M3
  change M₃.bdryCarrier = wtPushBaryLin φ_out '' S_out ∪ wtPushBaryLin φ_col '' B_in_col at hBdry_M3
  change ∀ f : Finset (Fin M_out.n),
    M_out.isBdryFace f → zhSimplexCarrier M_out.n f ⊆ S_out →
    M₃.isBdryFace (f.image φ_out) ∧
    zhSimplexCarrier M₃.n (f.image φ_out) ⊆ S_bdry₃ ∧
    (∀ x ∈ zhSimplexCarrier M_out.n f,
      wtPushBaryLin φ_out x ∈ zhSimplexCarrier M₃.n (f.image φ_out)) at hPushFace_out
  change ∀ f : Finset (Fin M_col.n),
    M_col.isBdryFace f → zhSimplexCarrier M_col.n f ⊆ B_in_col →
    M₃.isBdryFace (f.image φ_col) ∧
    zhSimplexCarrier M₃.n (f.image φ_col) ⊆ B_in₃ ∧
    (∀ y ∈ zhSimplexCarrier M_col.n f,
      wtPushBaryLin φ_col y ∈ zhSimplexCarrier M₃.n (f.image φ_col)) at hPushFace_col

  have hSingleMemSimp : ∀ {n : ℕ} (s : Finset (Fin n)) (i : Fin n),
      Pi.single i (1 : ℝ) ∈ zhSimplexCarrier n s ↔ i ∈ s := by
    intro n s i
    constructor
    · intro ⟨_, _, hsupp⟩
      by_contra hni
      have h0 : (Pi.single i (1 : ℝ) : Fin n → ℝ) i = 0 := hsupp i hni
      simp at h0
    · intro his
      refine ⟨?_, ?_, ?_⟩
      · intro k
        simp only [Pi.single_apply]
        split_ifs <;> norm_num
      · exact Fintype.sum_pi_single' i (1 : ℝ)
      · intro k hnk
        have hki : k ≠ i := fun h => hnk (h ▸ his)
        simp [Pi.single_apply, hki]

  have hConvSimp : ∀ (n : ℕ) (s : Finset (Fin n)), Convex ℝ (zhSimplexCarrier n s) := by
    intro n s x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one, hab]
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi,
        mul_zero, add_zero]

  have hConvSq0 : Convex ℝ {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} := by
    intro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
    refine ⟨?_, ?_⟩
    · intro i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * x i + b * y i|
          ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx1 i) ha)
              (mul_le_mul_of_nonneg_left (hy1 i) hb)
        _ = 1 := by linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx2, hy2, mul_zero, add_zero]

  have hPreconnSubClosed : ∀ {n : ℕ} {A U V : Set (Fin n → ℝ)},
      IsPreconnected A → IsClosed U → IsClosed V → Disjoint U V →
      A ⊆ U ∪ V → ∀ x ∈ A, x ∈ U → A ⊆ U := by
    intro n A U V hPre hCU hCV hDisj hSub x hxA hxU
    have hInterEmpty : A ∩ (U ∩ V) = ∅ := by
      rw [Set.disjoint_iff_inter_eq_empty.mp hDisj, Set.inter_empty]
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPre U V hCU hCV hSub hInterEmpty with
      hAU | hAV
    · exact hAU
    · exact False.elim (Set.disjoint_left.mp hDisj hxU (hAV hxA))

  have hClosedStarBdryPreconn : ∀ (K : ZHCombMan3) (u : Fin K.n),
      IsZHOrientablePLMan3 K →
      (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ u ∈ f₀) →
      IsPreconnected (K.closedStar u ∩ K.bdryCarrier) := by
    intro K u hMan hex
    obtain ⟨φ_u, ψ_u, _, hPA_ψu, _, _, _, hLeft_u, _, _, hFloor_u, _⟩ :=
      (hMan.2.2.2.2.2.2 u).2 hex
    let Sq₀ : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0}
    have hSqSub : Sq₀ ⊆ {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} :=
      fun x ⟨hx1, hx2⟩ => ⟨hx1, le_of_eq hx2.symm⟩
    have hEqImg : K.closedStar u ∩ K.bdryCarrier = ψ_u '' Sq₀ := by
      ext w
      constructor
      · intro hw
        have hφw : φ_u w ∈ Sq₀ := by
          dsimp only [Sq₀]
          rw [← hFloor_u]
          exact Set.mem_image_of_mem φ_u hw
        exact ⟨φ_u w, hφw, hLeft_u w hw.1⟩
      · rintro ⟨x, hxSq, rfl⟩
        dsimp only [Sq₀] at hxSq
        rw [← hFloor_u] at hxSq
        rcases hxSq with ⟨w, hw, rfl⟩
        rw [hLeft_u w hw.1]
        exact hw
    rw [hEqImg]
    exact hConvSq0.isPreconnected.image ψ_u (hPA_ψu.1.mono hSqSub)

  have hPushApply : ∀ {n₁ n₂ : ℕ} {φ : Fin n₁ → Fin n₂},
      Function.Injective φ → ∀ (x : Fin n₁ → ℝ) (i : Fin n₁),
        wtPushBaryLin φ x (φ i) = x i := by
    intro n₁ n₂ φ hInj x i
    change (∑ k ∈ Finset.univ.filter (fun k => φ k = φ i), x k) = x i
    have hFilt : Finset.univ.filter (fun k => φ k = φ i) = {i} := by
      ext k
      simp [hInj.eq_iff]
    rw [hFilt, Finset.sum_singleton]

  have hPushInj : ∀ {n₁ n₂ : ℕ} {φ : Fin n₁ → Fin n₂},
      Function.Injective φ → Function.Injective (wtPushBaryLin φ) := by
    intro n₁ n₂ φ hInj x₁ x₂ hEq
    funext i
    rw [← hPushApply hInj x₁ i, hEq, hPushApply hInj x₂ i]

  have hPushSimp_eq : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂) (f : Finset (Fin n₁)),
      Function.Injective φ →
      wtPushBaryLin φ '' zhSimplexCarrier n₁ f = zhSimplexCarrier n₂ (f.image φ) := by
    intro n₁ n₂ φ f hInj
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro j
        change 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => φ i = j), x i
        exact Finset.sum_nonneg (fun i _ => hx.1 i)
      · change (∑ j : Fin n₂, ∑ i ∈ Finset.univ.filter (fun i => φ i = j), x i) = 1
        rw [← Finset.sum_biUnion]
        · have hUniv : (Finset.univ : Finset (Fin n₂)).biUnion
              (fun j => Finset.univ.filter (fun i => φ i = j)) = Finset.univ := by
            ext i; simp
          rw [hUniv]; exact hx.2.1
        · intro j₁ _ j₂ _ hne s hs₁ hs₂ i hi
          have h1 := (Finset.mem_filter.mp (hs₁ hi)).2
          have h2 := (Finset.mem_filter.mp (hs₂ hi)).2
          exact False.elim (hne (h1.symm.trans h2))
      · intro j hj
        change (∑ i ∈ Finset.univ.filter (fun i => φ i = j), x i) = 0
        refine Finset.sum_eq_zero fun i hi => hx.2.2 i (fun hif => ?_)
        have hij := (Finset.mem_filter.mp hi).2
        exact hj (hij ▸ Finset.mem_image_of_mem φ hif)
    · intro hz
      let x : Fin n₁ → ℝ := fun i => z (φ i)
      have hx_mem : x ∈ zhSimplexCarrier n₁ f := by
        refine ⟨fun i => hz.1 (φ i), ?_, ?_⟩
        · have hSum : ∑ i : Fin n₁, x i = ∑ j : Fin n₂, z j := by
            refine Fintype.sum_of_injective φ hInj x z (fun j hj => ?_) (fun _ => rfl)
            refine hz.2.2 j (fun hjf => ?_)
            rcases Finset.mem_image.mp hjf with ⟨i, _, rfl⟩
            exact hj ⟨i, rfl⟩
          exact hSum.trans hz.2.1
        · intro i hif
          exact hz.2.2 (φ i) (fun hmem => by
            rcases Finset.mem_image.mp hmem with ⟨i', hi'f, hEq⟩
            exact hif (hInj hEq ▸ hi'f))
      refine ⟨x, hx_mem, ?_⟩
      ext j
      change (∑ i ∈ Finset.univ.filter (fun i => φ i = j), z (φ i)) = z j
      by_cases hex : ∃ i₀ : Fin n₁, φ i₀ = j
      · obtain ⟨i₀, rfl⟩ := hex
        have hFilt : Finset.univ.filter (fun i => φ i = φ i₀) = {i₀} := by
          ext i; simp [hInj.eq_iff]
        rw [hFilt, Finset.sum_singleton]
      · push_neg at hex
        have hFilt : Finset.univ.filter (fun i => φ i = j) = ∅ := by
          ext i; simp [hex i]
        rw [hFilt, Finset.sum_empty]
        refine (hz.2.2 j (fun hjf => ?_)).symm
        rcases Finset.mem_image.mp hjf with ⟨i, _, hi_eq⟩
        exact hex i hi_eq

  have hMapTetFinset : ∀ {m₁ m₂ : ℕ} (φ : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (oisgMapTet4 φ t) = (zhTetFinset t).image φ := by
    intro m₁ m₂ φ t
    ext x
    simp [oisgMapTet4, zhTetFinset]

  have hStarImgEq : ∀ (K : ZHCombMan3) (φ : Fin K.n → Fin M₃.n) (u : Fin K.n),
      Function.Injective φ →
      (∀ t ∈ K.tets, u ∈ zhTetFinset t → oisgMapTet4 φ t ∈ M₃.tets) →
      (∀ τ ∈ M₃.tets, φ u ∈ zhTetFinset τ →
        ∃ t ∈ K.tets, u ∈ zhTetFinset t ∧ τ = oisgMapTet4 φ t) →
      M₃.closedStar (φ u) = wtPushBaryLin φ '' K.closedStar u := by
    intro K φ u hInj hFwd hBwd
    ext z
    constructor
    · rintro ⟨τ, hτ, huτ, hz⟩
      obtain ⟨t, ht_mem, hut, rfl⟩ := hBwd τ hτ huτ
      rw [hMapTetFinset φ t, ← hPushSimp_eq φ (zhTetFinset t) hInj] at hz
      rcases hz with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨t, ht_mem, hut, hx⟩, rfl⟩
    · rintro ⟨x, ⟨t, ht_mem, hut, hx⟩, rfl⟩
      refine ⟨oisgMapTet4 φ t, hFwd t ht_mem hut, ?_, ?_⟩
      · rw [hMapTetFinset φ t]
        exact Finset.mem_image_of_mem φ hut
      · rw [hMapTetFinset φ t, ← hPushSimp_eq φ (zhTetFinset t) hInj]
        exact Set.mem_image_of_mem (wtPushBaryLin φ) hx

  have hSingleInSmidOut : ∀ j : Fin 4, Pi.single (v_r2 j) (1 : ℝ) ∈ S_mid_out := by
    intro j
    rw [hSh_out.2.2.2.2.2.1, Set.mem_iUnion]
    let i : Fin 4 := if j = 0 then 1 else 0
    have hji : j ≠ i := by fin_cases j <;> decide
    refine ⟨i, (hSingleMemSimp _ _).mpr ?_⟩
    exact Finset.mem_image_of_mem v_r2 (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)

  have hSingleInSmidCol : ∀ j : Fin 4, Pi.single (w_r2 j) (1 : ℝ) ∈ S_mid_col := by
    intro j
    rw [hSh_col.2.2.2.2.2.1, Set.mem_iUnion]
    let i : Fin 4 := if j = 0 then 1 else 0
    have hji : j ≠ i := by fin_cases j <;> decide
    refine ⟨i, (hSingleMemSimp _ _).mpr ?_⟩
    exact Finset.mem_image_of_mem w_r2 (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)

  have hNoBdry_r2 : ∀ (j : Fin 4) (f : Finset (Fin M₃.n)),
      M₃.isBdryFace f → φ_out (v_r2 j) ∉ f := by
    intro j f hf hv_in_f
    rcases (hBdryIff_M3 f).mp hf with ⟨f₀, _, hf₀_sub, rfl⟩ | ⟨f₁, _, hf₁_sub, rfl⟩
    · rcases Finset.mem_image.mp hv_in_f with ⟨u, huf₀, hEq⟩
      have hu_eq : u = v_r2 j := hInj_φout hEq
      have hInSout : Pi.single (v_r2 j) (1 : ℝ) ∈ S_out :=
        hf₀_sub ((hSingleMemSimp f₀ (v_r2 j)).mpr (hu_eq ▸ huf₀))
      exact Set.disjoint_left.mp hDisj_out_bdry hInSout (hSingleInSmidOut j)
    · rw [← hφ_r2 j] at hv_in_f
      rcases Finset.mem_image.mp hv_in_f with ⟨w, hwf₁, hEq⟩
      have hw_eq : w = w_r2 j := hInj_φcol hEq
      have hInBin : Pi.single (w_r2 j) (1 : ℝ) ∈ B_in_col :=
        hf₁_sub ((hSingleMemSimp f₁ (w_r2 j)).mpr (hw_eq ▸ hwf₁))
      exact Set.disjoint_right.mp hDisj_col_bdry hInBin (hSingleInSmidCol j)

  have hStarCharts_M3 : ∀ v : Fin M₃.n,
      ((∀ f : Finset (Fin M₃.n), M₃.isBdryFace f → v ∉ f) →
        ∃ (φ_v : (Fin M₃.n → ℝ) → R3) (ψ_v : R3 → (Fin M₃.n → ℝ)),
          ContinuousOn φ_v (M₃.closedStar v) ∧
          IsZHChartPAOn (closedCube3 1) ψ_v ∧
          (∀ t ∈ M₃.tets, v ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed M₃.n t)) ∧
          Set.MapsTo φ_v (M₃.closedStar v) (closedCube3 1) ∧
          Set.MapsTo ψ_v (closedCube3 1) (M₃.closedStar v) ∧
          (∀ w ∈ M₃.closedStar v, ψ_v (φ_v w) = w) ∧
          (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
          φ_v (Pi.single v 1) = 0 ∧
          φ_v '' {w ∈ M₃.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1) ∧
      ((∃ f : Finset (Fin M₃.n), M₃.isBdryFace f ∧ v ∈ f) →
        ∃ (φ_v : (Fin M₃.n → ℝ) → R3) (ψ_v : R3 → (Fin M₃.n → ℝ)),
          let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
          ContinuousOn φ_v (M₃.closedStar v) ∧
          IsZHChartPAOn H_plus ψ_v ∧
          (∀ t ∈ M₃.tets, v ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed M₃.n t)) ∧
          Set.MapsTo φ_v (M₃.closedStar v) H_plus ∧
          Set.MapsTo ψ_v H_plus (M₃.closedStar v) ∧
          (∀ w ∈ M₃.closedStar v, ψ_v (φ_v w) = w) ∧
          (∀ x ∈ H_plus, φ_v (ψ_v x) = x) ∧
          φ_v (Pi.single v 1) = 0 ∧
          φ_v '' (M₃.closedStar v ∩ M₃.bdryCarrier) =
            {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
          φ_v '' {w ∈ M₃.closedStar v | w v = 0} =
            {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}) := by
    intro v
    by_cases hv_out : v.val < M_out.n
    · let u : Fin M_out.n := ⟨v.val, hv_out⟩
      have hv_eq : v = φ_out u := by
        ext; rfl
      rw [hv_eq]
      by_cases hu_r2 : ∃ j : Fin 4, u = v_r2 j
      · 
        obtain ⟨j, hu_eq_j⟩ := hu_r2
        rw [hu_eq_j]
        refine ⟨fun _ =>
          oisg_mid_shell_r2_vertex_star_charts W₁₁ M_out M_col t₀ ι_out ι_col
            S_mid_out S_mid_col v_r2 v_rout w_r2 w_r1 r₂ r_out j hCard4 hSh_out hSh_col
            static_tet_and_pyramid_cone_star_charts.1
            (pss_pa_lattice_and_tet_pullback static_tet_and_pyramid_cone_star_charts.2.2
              poly_cell_partition_restriction_and_pullback)
            (pss_mid_vertex_linear_ktet_bij W₁₁ t₀ j hCard4),
          fun ⟨f, hf, hvf⟩ => False.elim (hNoBdry_r2 j f hf hvf)⟩
      · 
        have hu_not_r2 : ∀ j : Fin 4, u ≠ v_r2 j := fun j hj => hu_r2 ⟨j, hj⟩
        have hu_not_col : ∀ w : Fin M_col.n, φ_out u ≠ φ_col w := by
          intro w hEq
          obtain ⟨j, huj, _⟩ := hφ_overlap u w hEq
          exact hu_not_r2 j huj
        have hFwd_out : ∀ t ∈ M_out.tets, u ∈ zhTetFinset t → oisgMapTet4 φ_out t ∈ M₃.tets :=
          fun t ht _ => hTets_M3 ▸ List.mem_append_left _ (List.mem_map_of_mem ht)
        have hBwd_out : ∀ τ ∈ M₃.tets, φ_out u ∈ zhTetFinset τ →
            ∃ t ∈ M_out.tets, u ∈ zhTetFinset t ∧ τ = oisgMapTet4 φ_out t := by
          intro τ hτ huτ
          rw [hTets_M3] at hτ
          rcases List.mem_append.mp hτ with hInOut | hInCol
          · obtain ⟨t, ht_mem, rfl⟩ := List.mem_map.mp hInOut
            rw [hMapTetFinset φ_out t] at huτ
            rcases Finset.mem_image.mp huτ with ⟨u', hu't, hEq⟩
            exact ⟨t, ht_mem, hInj_φout hEq ▸ hu't, rfl⟩
          · obtain ⟨t_c, _, rfl⟩ := List.mem_map.mp hInCol
            rw [hMapTetFinset φ_col t_c] at huτ
            rcases Finset.mem_image.mp huτ with ⟨w, _, hEq⟩
            exact False.elim (hu_not_col w hEq.symm)
        have hFaceSubSout : ∀ f₀ : Finset (Fin M_out.n),
            M_out.isBdryFace f₀ → u ∈ f₀ → zhSimplexCarrier M_out.n f₀ ⊆ S_out := by
          intro f₀ hf₀ huf₀
          have hSubBdry : zhSimplexCarrier M_out.n f₀ ⊆ S_out ∪ S_mid_out := by
            rw [← hBdry_out]
            exact fun w hw => ⟨f₀, hf₀, hw⟩
          have huSingleNotMid : Pi.single u (1 : ℝ) ∉ S_mid_out := by
            rw [hSh_out.2.2.2.2.2.1, Set.mem_iUnion]
            rintro ⟨i, hi_mem⟩
            have hu_img := (hSingleMemSimp _ u).mp hi_mem
            rcases Finset.mem_image.mp hu_img with ⟨j, _, hj_eq⟩
            exact hu_not_r2 j hj_eq.symm
          have huSingleInSout : Pi.single u (1 : ℝ) ∈ S_out := by
            rcases hSubBdry ((hSingleMemSimp f₀ u).mpr huf₀) with hS | hM
            · exact hS
            · exact False.elim (huSingleNotMid hM)
          exact hPreconnSubClosed (hConvSimp M_out.n f₀).isPreconnected
            hCl_Sout hCl_Smid_out hDisj_out_bdry hSubBdry
            (Pi.single u 1) ((hSingleMemSimp f₀ u).mpr huf₀) huSingleInSout
        have hBdryVertIff_out :
            (∃ f : Finset (Fin M₃.n), M₃.isBdryFace f ∧ φ_out u ∈ f) ↔
              (∃ f₀ : Finset (Fin M_out.n), M_out.isBdryFace f₀ ∧ u ∈ f₀) := by
          constructor
          · rintro ⟨f, hf, huf⟩
            rcases (hBdryIff_M3 f).mp hf with ⟨f₀, hf₀, _, rfl⟩ | ⟨f₁, _, _, rfl⟩
            · rcases Finset.mem_image.mp huf with ⟨u', hu'f₀, hEq⟩
              exact ⟨f₀, hf₀, hInj_φout hEq ▸ hu'f₀⟩
            · rcases Finset.mem_image.mp huf with ⟨w, _, hEq⟩
              exact False.elim (hu_not_col w hEq.symm)
          · rintro ⟨f₀, hf₀, huf₀⟩
            have hf₀_sub := hFaceSubSout f₀ hf₀ huf₀
            exact ⟨f₀.image φ_out, (hPushFace_out f₀ hf₀ hf₀_sub).1,
              Finset.mem_image_of_mem φ_out huf₀⟩
        have hStarBdryEq_out :
            (∃ f₀ : Finset (Fin M_out.n), M_out.isBdryFace f₀ ∧ u ∈ f₀) →
            M₃.closedStar (φ_out u) ∩ M₃.bdryCarrier =
              wtPushBaryLin φ_out '' (M_out.closedStar u ∩ M_out.bdryCarrier) := by
          rintro ⟨f₀, hf₀, huf₀⟩
          have hStarEq := hStarImgEq M_out φ_out u hInj_φout hFwd_out hBwd_out
          obtain ⟨t_u, ht_u, hf₀_sub_t⟩ := hBdryFaceTet M_out f₀ hf₀
          have hu_in_star_bdry : Pi.single u (1 : ℝ) ∈ M_out.closedStar u ∩ M_out.bdryCarrier :=
            ⟨⟨t_u, ht_u, hf₀_sub_t huf₀,
              (hSingleMemSimp (zhTetFinset t_u) u).mpr (hf₀_sub_t huf₀)⟩,
             ⟨f₀, hf₀, (hSingleMemSimp f₀ u).mpr huf₀⟩⟩
          have hu_in_Sout : Pi.single u (1 : ℝ) ∈ S_out :=
            hFaceSubSout f₀ hf₀ huf₀ ((hSingleMemSimp f₀ u).mpr huf₀)
          have hStarBdrySubSout : M_out.closedStar u ∩ M_out.bdryCarrier ⊆ S_out := by
            refine hPreconnSubClosed (hClosedStarBdryPreconn M_out u hMan_out ⟨f₀, hf₀, huf₀⟩)
              hCl_Sout hCl_Smid_out hDisj_out_bdry ?_
              (Pi.single u 1) hu_in_star_bdry hu_in_Sout
            rw [← hBdry_out]
            exact Set.inter_subset_right
          ext z
          constructor
          · rintro ⟨hz_st, hz_bd⟩
            rw [hStarEq] at hz_st
            rcases hz_st with ⟨x, hx_st, rfl⟩
            have hx_carr : x ∈ M_out.carrier := by
              rcases hx_st with ⟨t, ht, _, hx_s⟩
              exact ⟨t, ht, hx_s⟩
            rw [hBdry_M3] at hz_bd
            rcases hz_bd with ⟨x', hx'_Sout, hEq⟩ | ⟨y, hy_Bin, hEq⟩
            · have hxx' : x = x' := hPushInj hInj_φout hEq.symm
              subst hxx'
              have hx_bdry : x ∈ M_out.bdryCarrier := by
                rw [hBdry_out]; exact Or.inl hx'_Sout
              exact ⟨x, ⟨hx_st, hx_bdry⟩, rfl⟩
            · exfalso
              have hy_carr : y ∈ M_col.carrier := hBin_sub hy_Bin
              have hιEq : ι_out x = ι_col y := by
                rw [← hι3_φout x, ← hι3_φcol y, hEq]
              have hy_mid : y ∈ S_mid_col := (hSeam x hx_carr y hy_carr hιEq).2.1
              exact Set.disjoint_left.mp hDisj_col_bdry hy_mid hy_Bin
          · rintro ⟨x, hx, rfl⟩
            refine ⟨?_, ?_⟩
            · rw [hStarEq]
              exact Set.mem_image_of_mem (wtPushBaryLin φ_out) hx.1
            · rw [hBdry_M3]
              exact Or.inl (Set.mem_image_of_mem (wtPushBaryLin φ_out) (hStarBdrySubSout hx))
        exact zh_inj_subcomplex_star_chart_transfer M_out M₃ φ_out u
          hMan_out hInj_φout hFwd_out hBwd_out hBdryVertIff_out hStarBdryEq_out
    · 
      have hk_lt : v.val - M_out.n < (oisgRemCol w_r2).length := by
        have hv_lt := v.isLt
        dsimp [M₃, oisgMan3, oisgNumVerts] at hv_lt
        omega
      let w : Fin M_col.n := (oisgRemCol w_r2)[v.val - M_out.n]'hk_lt
      have hw_mem_rem : w ∈ oisgRemCol w_r2 := List.getElem_mem hk_lt
      have hw_not_r2 : ∀ j : Fin 4, w ≠ w_r2 j :=
        of_decide_eq_true (List.mem_filter.mp hw_mem_rem).2
      have hFindNone : oisgFindR2 w_r2 w = none := by
        dsimp [oisgFindR2]
        rw [if_neg (hw_not_r2 0), if_neg (hw_not_r2 1), if_neg (hw_not_r2 2), if_neg (hw_not_r2 3)]
      have hRemNodup : (oisgRemCol w_r2).Nodup :=
        (List.nodup_finRange M_col.n).filter _
      have hIdxEq : (oisgRemCol w_r2).idxOf w = v.val - M_out.n :=
        hRemNodup.idxOf_getElem (v.val - M_out.n) hk_lt
      have hIdxLt : (oisgRemCol w_r2).idxOf w < (oisgRemCol w_r2).length := by
        rw [hIdxEq]; exact hk_lt
      have hφ_col_val : (φ_col w).val = M_out.n + (oisgRemCol w_r2).idxOf w := by
        have h1 : oisgPhiCol M_out.n M_col.n v_r2 w_r2 w =
            Fin.natAdd M_out.n ⟨(oisgRemCol w_r2).idxOf w, hIdxLt⟩ := by
          dsimp only [oisgPhiCol]
          rw [hFindNone]
          dsimp only
          exact dif_pos hIdxLt
        exact (congrArg Fin.val h1).trans (Fin.val_natAdd M_out.n _)
      have hv_eq : v = φ_col w := by
        ext
        rw [hφ_col_val, hIdxEq]
        omega
      rw [hv_eq]
      have hw_not_out : ∀ u : Fin M_out.n, φ_col w ≠ φ_out u := by
        intro u hEq
        obtain ⟨j, _, hwj⟩ := hφ_overlap u w hEq.symm
        exact hw_not_r2 j hwj
      have hFwd_col : ∀ t ∈ M_col.tets, w ∈ zhTetFinset t → oisgMapTet4 φ_col t ∈ M₃.tets :=
        fun t ht _ => hTets_M3 ▸ List.mem_append_right _ (List.mem_map_of_mem ht)
      have hBwd_col : ∀ τ ∈ M₃.tets, φ_col w ∈ zhTetFinset τ →
          ∃ t ∈ M_col.tets, w ∈ zhTetFinset t ∧ τ = oisgMapTet4 φ_col t := by
        intro τ hτ hwτ
        rw [hTets_M3] at hτ
        rcases List.mem_append.mp hτ with hInOut | hInCol
        · obtain ⟨t_o, _, rfl⟩ := List.mem_map.mp hInOut
          rw [hMapTetFinset φ_out t_o] at hwτ
          rcases Finset.mem_image.mp hwτ with ⟨u, _, hEq⟩
          exact False.elim (hw_not_out u hEq.symm)
        · obtain ⟨t, ht_mem, rfl⟩ := List.mem_map.mp hInCol
          rw [hMapTetFinset φ_col t] at hwτ
          rcases Finset.mem_image.mp hwτ with ⟨w', hw't, hEq⟩
          exact ⟨t, ht_mem, hInj_φcol hEq ▸ hw't, rfl⟩
      have hFaceSubBin : ∀ f₁ : Finset (Fin M_col.n),
          M_col.isBdryFace f₁ → w ∈ f₁ → zhSimplexCarrier M_col.n f₁ ⊆ B_in_col := by
        intro f₁ hf₁ hwf₁
        have hSubBdry : zhSimplexCarrier M_col.n f₁ ⊆ B_in_col ∪ S_mid_col := by
          rw [Set.union_comm, ← hBdry_col]
          exact fun y hy => ⟨f₁, hf₁, hy⟩
        have hwSingleNotMid : Pi.single w (1 : ℝ) ∉ S_mid_col := by
          rw [hSh_col.2.2.2.2.2.1, Set.mem_iUnion]
          rintro ⟨i, hi_mem⟩
          have hw_img := (hSingleMemSimp _ w).mp hi_mem
          rcases Finset.mem_image.mp hw_img with ⟨j, _, hj_eq⟩
          exact hw_not_r2 j hj_eq.symm
        have hwSingleInBin : Pi.single w (1 : ℝ) ∈ B_in_col := by
          rcases hSubBdry ((hSingleMemSimp f₁ w).mpr hwf₁) with hB | hM
          · exact hB
          · exact False.elim (hwSingleNotMid hM)
        exact hPreconnSubClosed (hConvSimp M_col.n f₁).isPreconnected
          hCl_Bin_col hCl_Smid_col hDisj_col_bdry.symm hSubBdry
          (Pi.single w 1) ((hSingleMemSimp f₁ w).mpr hwf₁) hwSingleInBin
      have hBdryVertIff_col :
          (∃ f : Finset (Fin M₃.n), M₃.isBdryFace f ∧ φ_col w ∈ f) ↔
            (∃ f₁ : Finset (Fin M_col.n), M_col.isBdryFace f₁ ∧ w ∈ f₁) := by
        constructor
        · rintro ⟨f, hf, hwf⟩
          rcases (hBdryIff_M3 f).mp hf with ⟨f₀, _, _, rfl⟩ | ⟨f₁, hf₁, _, rfl⟩
          · rcases Finset.mem_image.mp hwf with ⟨u, _, hEq⟩
            exact False.elim (hw_not_out u hEq.symm)
          · rcases Finset.mem_image.mp hwf with ⟨w', hw'f₁, hEq⟩
            exact ⟨f₁, hf₁, hInj_φcol hEq ▸ hw'f₁⟩
        · rintro ⟨f₁, hf₁, hwf₁⟩
          have hf₁_sub := hFaceSubBin f₁ hf₁ hwf₁
          exact ⟨f₁.image φ_col, (hPushFace_col f₁ hf₁ hf₁_sub).1,
            Finset.mem_image_of_mem φ_col hwf₁⟩
      have hStarBdryEq_col :
          (∃ f₁ : Finset (Fin M_col.n), M_col.isBdryFace f₁ ∧ w ∈ f₁) →
          M₃.closedStar (φ_col w) ∩ M₃.bdryCarrier =
            wtPushBaryLin φ_col '' (M_col.closedStar w ∩ M_col.bdryCarrier) := by
        rintro ⟨f₁, hf₁, hwf₁⟩
        have hStarEq := hStarImgEq M_col φ_col w hInj_φcol hFwd_col hBwd_col
        obtain ⟨t_w, ht_w, hf₁_sub_t⟩ := hBdryFaceTet M_col f₁ hf₁
        have hw_in_star_bdry : Pi.single w (1 : ℝ) ∈ M_col.closedStar w ∩ M_col.bdryCarrier :=
          ⟨⟨t_w, ht_w, hf₁_sub_t hwf₁,
            (hSingleMemSimp (zhTetFinset t_w) w).mpr (hf₁_sub_t hwf₁)⟩,
           ⟨f₁, hf₁, (hSingleMemSimp f₁ w).mpr hwf₁⟩⟩
        have hw_in_Bin : Pi.single w (1 : ℝ) ∈ B_in_col :=
          hFaceSubBin f₁ hf₁ hwf₁ ((hSingleMemSimp f₁ w).mpr hwf₁)
        have hStarBdrySubBin : M_col.closedStar w ∩ M_col.bdryCarrier ⊆ B_in_col := by
          refine hPreconnSubClosed (hClosedStarBdryPreconn M_col w hMan_col ⟨f₁, hf₁, hwf₁⟩)
            hCl_Bin_col hCl_Smid_col hDisj_col_bdry.symm ?_
            (Pi.single w 1) hw_in_star_bdry hw_in_Bin
          rw [Set.union_comm, ← hBdry_col]
          exact Set.inter_subset_right
        ext z
        constructor
        · rintro ⟨hz_st, hz_bd⟩
          rw [hStarEq] at hz_st
          rcases hz_st with ⟨y, hy_st, rfl⟩
          have hy_carr : y ∈ M_col.carrier := by
            rcases hy_st with ⟨t, ht, _, hy_s⟩
            exact ⟨t, ht, hy_s⟩
          rw [hBdry_M3] at hz_bd
          rcases hz_bd with ⟨x, hx_Sout, hEq⟩ | ⟨y', hy'_Bin, hEq⟩
          · exfalso
            have hx_carr : x ∈ M_out.carrier := hSout_sub hx_Sout
            have hιEq : ι_out x = ι_col y := by
              rw [← hι3_φout x, ← hι3_φcol y, hEq]
            have hx_mid : x ∈ S_mid_out := (hSeam x hx_carr y hy_carr hιEq).1
            exact Set.disjoint_left.mp hDisj_out_bdry hx_Sout hx_mid
          · have hyy' : y = y' := hPushInj hInj_φcol hEq.symm
            subst hyy'
            have hy_bdry : y ∈ M_col.bdryCarrier := by
              rw [hBdry_col]; exact Or.inr hy'_Bin
            exact ⟨y, ⟨hy_st, hy_bdry⟩, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          refine ⟨?_, ?_⟩
          · rw [hStarEq]
            exact Set.mem_image_of_mem (wtPushBaryLin φ_col) hy.1
          · rw [hBdry_M3]
            exact Or.inr (Set.mem_image_of_mem (wtPushBaryLin φ_col) (hStarBdrySubBin hy))
      exact zh_inj_subcomplex_star_chart_transfer M_col M₃ φ_col w
        hMan_col hInj_φcol hFwd_col hBwd_col hBdryVertIff_col hStarBdryEq_col

  have hMan_M3 : IsZHOrientablePLMan3 M₃ :=
    ⟨hTetsNe_M3, hNodup_M3, hCard4_M3, hNoOrphan_M3, hFaceMult_M3, hOriCancel_M3, hStarCharts_M3⟩

  exact ⟨M₃, ι₃_m, S_bdry₃, B_in₃, φ_out, φ_col,
    hMan_M3, hInj_ι3, hImg_M3, hDisj_M3_14,
    hCl_Sbdry3, hCl_Bin3, hDisj_S3Bin3, hBdry_M3, hImg_Sbdry3, hImg_Bin3,
    hInj_φout, hInj_φcol, hι3_φout, hι3_φcol, hPushFace_out, hPushFace_col⟩


theorem comb_meridional_disk_cut_and_shell_gluing : ∀ (W₁₁ M₂_ext M_col : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_col : (Fin M_col.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₂ : Set (Fin W₁₁.n → ℝ))
      (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
      (S_mid_col B_in_col : Set (Fin M_col.n → ℝ))
      (f_minus_col : Finset (Fin M_col.n))
      (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
      (w_r2 w_r1 : Fin 4 → Fin M_col.n)
      (g₂_skel : (Fin W₁₁.n → ℝ) → Torus3)
      (g₂_skel_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (Φ₁₁' : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁'_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (Φ_hat₂ : (Fin M₂_ext.n → ℝ) → ℝ × ℝ × AddCircle (1 : ℝ))
      (γ_mer : ℝ → (Fin M₂_ext.n → ℝ))
      (r₂ r₃ : ℝ),
      3 / 8 < r₂ →
      r₂ < r₃ →
      r₃ < 1 / 2 →
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      IsPreconnected W₁₁.carrier →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₂_ext →
      IsPreconnected M₂_ext.carrier →
      Set.InjOn ι₂_ext M₂_ext.carrier →
      IsCompact X₂ →
      Disjoint X₂ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) →
      Disjoint (ι₂_ext '' M₂_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      X₂ ∪ (ι₂_ext '' M₂_ext.carrier) ∪
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) = W₁₁.carrier →
      X₂ ∩ (ι₂_ext '' M₂_ext.carrier) = ι₂_ext '' T_mer →
      IsClosed T_mer →
      IsClosed S_mid₂ →
      Disjoint T_mer S_mid₂ →
      M₂_ext.bdryCarrier = T_mer ∪ S_mid₂ →
      wtHasOuterShell12 W₁₁ M₂_ext t₀ ι₂_ext S_mid₂ r₂ r₃ v_r2₂ v_r3₂ →
      IsZHOrientablePLMan3 M_col →
      IsPreconnected M_col.carrier →
      Set.InjOn ι_col M_col.carrier →
      ι_col '' M_col.carrier =
        zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4)) →
      IsClosed S_mid_col →
      IsClosed B_in_col →
      Disjoint S_mid_col B_in_col →
      M_col.bdryCarrier = S_mid_col ∪ B_in_col →
      ι_col '' B_in_col = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) →
      wtHasInnerShell12 W₁₁ M_col t₀ ι_col S_mid_col (5 / 16) r₂ w_r2 w_r1 →
      M_col.isBdryFace f_minus_col →
      zhSimplexCarrier M_col.n f_minus_col ⊆ B_in_col →
      ι_col '' zhSimplexCarrier M_col.n f_minus_col =
        zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
          {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} →
      (∃ A_m_col : R3 →ᵃ[ℝ] (Fin M_col.n → ℝ),
        ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
          A_m_col u ∈ zhSimplexCarrier M_col.n f_minus_col ∧
          ι_col (A_m_col u) = zhStdTetEmbed W₁₁.n t₀ u) →
      ContinuousOn g₂_skel X₂ →
      ContinuousOn g₂_skel_inv wtCutP12 →
      Set.MapsTo g₂_skel X₂ wtCutP12 →
      Set.MapsTo g₂_skel_inv wtCutP12 X₂ →
      (∀ w ∈ X₂, g₂_skel_inv (g₂_skel w) = w) →
      (∀ q ∈ wtCutP12, g₂_skel (g₂_skel_inv q) = q) →
      g₂_skel '' (ι₂_ext '' T_mer) = wtCutTmerModel →
      (∀ k : Fin 4, IsZHChartPAOn (wtColBox k) (g₂_skel_inv ∘ torus3Proj)) →
      ContinuousOn Φ₁₁' W₁₁.carrier →
      Continuous Φ₁₁'_inv →
      Set.MapsTo Φ₁₁'_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁'_inv (Φ₁₁' w) = w) →
      (∀ p : Torus3, Φ₁₁' (Φ₁₁'_inv p) = p) →
      ContinuousOn Φ_hat₂ M₂_ext.carrier →
      (∀ w ∈ M₂_ext.carrier,
        (QuotientAddGroup.mk (Φ_hat₂ w).1,
          QuotientAddGroup.mk (Φ_hat₂ w).2.1, (Φ_hat₂ w).2.2) = Φ₁₁' (ι₂_ext w)) →
      (∀ γ : ℝ → (Fin M₂_ext.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₂_ext.carrier →
        IsZHNullhomotopicLoopIn Set.univ (fun t => (Φ_hat₂ (γ t)).2.2) →
        IsZHNullhomotopicLoopIn M₂_ext.carrier γ) →
      ContinuousOn γ_mer (Set.Icc (0 : ℝ) 1) →
      γ_mer 0 = γ_mer 1 →
      Set.MapsTo γ_mer (Set.Icc (0 : ℝ) 1) T_mer →
      IsZHNullhomotopicLoopIn M₂_ext.carrier γ_mer →
      ¬ IsZHNullhomotopicLoopIn T_mer γ_mer →
      ZHCombLoopDiskProp →
      ∃ (E_Δ : R3 → (Fin M₂_ext.n → ℝ))
        (f_band : ℝ × ℝ → ℝ × ℝ)
        (M₃ : ZHCombMan3)
        (ι₃_m : (Fin M₃.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (S_bdry₃ B_in₃ : Set (Fin M₃.n → ℝ))
        (f_plus_neg f_plus_pos f_minus : Finset (Fin M₃.n))
        (U_neg₀ U_neg₁ U_neg₂ U_pos₀ U_pos₁ U_pos₂ : R3),
        let X_skel := X₂ ∪ (ι₂_ext '' (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 1 / 2}))
        let B₃ := (ι₃_m '' M₃.carrier) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4))
        ContinuousOn E_Δ (closedCube3 1) ∧
        Set.InjOn E_Δ (closedCube3 1) ∧
        E_Δ '' closedCube3 1 ⊆ M₂_ext.carrier ∧
        (∀ u ∈ closedCube3 1, E_Δ u ∈ M₂_ext.bdryCarrier ↔ max (|u 0|) (|u 1|) = 1) ∧
        (∀ u ∈ closedCube3 1, max (|u 0|) (|u 1|) = 1 → E_Δ u ∈ T_mer) ∧
        wtIsValidPAWaistBand2D (fun u => g₂_skel (ι₂_ext (E_Δ u))) f_band ∧
        IsZHOrientablePLMan3 M₃ ∧
        IsPreconnected M₃.carrier ∧
        Set.InjOn ι₃_m M₃.carrier ∧
        IsCompact X_skel ∧
        Disjoint X_skel (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
        Disjoint (ι₃_m '' M₃.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) ∧
        X_skel ∪ B₃ = W₁₁.carrier ∧
        IsClosed S_bdry₃ ∧
        IsClosed B_in₃ ∧
        Disjoint S_bdry₃ B_in₃ ∧
        M₃.bdryCarrier = S_bdry₃ ∪ B_in₃ ∧
        ι₃_m '' B_in₃ = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) ∧
        X_skel ∩ B₃ = ι₃_m '' S_bdry₃ ∧
        ι₃_m '' S_bdry₃ =
          (ι₂_ext '' (T_mer \ (E_Δ '' {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2}))) ∪
            (ι₂_ext '' (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| = 1 / 2})) ∧
        M₃.isBdryFace f_plus_neg ∧
        zhSimplexCarrier M₃.n f_plus_neg ⊆ S_bdry₃ ∧
        (∀ k : Fin 3,
          let U := ![U_neg₀, U_neg₁, U_neg₂] k
          |U 0| < 1 ∧ |U 1| < 1 ∧ U 2 = -(1 / 2 : ℝ)) ∧
        det2D (U_neg₁ 0 - U_neg₀ 0, U_neg₁ 1 - U_neg₀ 1)
          (U_neg₂ 0 - U_neg₀ 0, U_neg₂ 1 - U_neg₀ 1) ≠ 0 ∧
        ι₃_m '' zhSimplexCarrier M₃.n f_plus_neg =
          (ι₂_ext ∘ E_Δ) '' convexHull ℝ {U_neg₀, U_neg₁, U_neg₂} ∧
        (∃ A_fn : R3 →ᵃ[ℝ] (Fin M₃.n → ℝ),
          ∀ u ∈ convexHull ℝ {U_neg₀, U_neg₁, U_neg₂},
            A_fn u ∈ zhSimplexCarrier M₃.n f_plus_neg ∧
            ι₃_m (A_fn u) = ι₂_ext (E_Δ u)) ∧
        M₃.isBdryFace f_plus_pos ∧
        zhSimplexCarrier M₃.n f_plus_pos ⊆ S_bdry₃ ∧
        (∀ k : Fin 3,
          let U := ![U_pos₀, U_pos₁, U_pos₂] k
          |U 0| < 1 ∧ |U 1| < 1 ∧ U 2 = (1 / 2 : ℝ)) ∧
        det2D (U_pos₁ 0 - U_pos₀ 0, U_pos₁ 1 - U_pos₀ 1)
          (U_pos₂ 0 - U_pos₀ 0, U_pos₂ 1 - U_pos₀ 1) ≠ 0 ∧
        ι₃_m '' zhSimplexCarrier M₃.n f_plus_pos =
          (ι₂_ext ∘ E_Δ) '' convexHull ℝ {U_pos₀, U_pos₁, U_pos₂} ∧
        (∃ A_fp : R3 →ᵃ[ℝ] (Fin M₃.n → ℝ),
          ∀ u ∈ convexHull ℝ {U_pos₀, U_pos₁, U_pos₂},
            A_fp u ∈ zhSimplexCarrier M₃.n f_plus_pos ∧
            ι₃_m (A_fp u) = ι₂_ext (E_Δ u)) ∧
        M₃.isBdryFace f_minus ∧
        zhSimplexCarrier M₃.n f_minus ⊆ B_in₃ ∧
        ι₃_m '' zhSimplexCarrier M₃.n f_minus =
          zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
            {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} ∧
        (∃ A_m₃ : R3 →ᵃ[ℝ] (Fin M₃.n → ℝ),
          ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
            A_m₃ u ∈ zhSimplexCarrier M₃.n f_minus ∧
            ι₃_m (A_m₃ u) = zhStdTetEmbed W₁₁.n t₀ u) :=
by
  classical
  intro W₁₁ M₂_ext M_col t₀ ι₂_ext ι_col X₂ T_mer S_mid₂ S_mid_col B_in_col f_minus_col
    v_r2₂ v_r3₂ w_r2 w_r1 g₂_skel g₂_skel_inv Φ₁₁' Φ₁₁'_inv Φ_hat₂ γ_mer r₂ r₃
    hr₂_gt hr₂_lt_r₃ hr₃_lt hMan_W _hBdry_W _hPre_W ht₀
    hMan_M2ext hPre_M2ext hInj_ι2ext hComp_X2 hDisj_X2_r3 hDisj_M2ext_r2
    hUnion_M2ext hInter_X2_M2ext hCl_Tmer hCl_Smid2 hDisj_TmerS2 hBdry_M2ext hOuterShell2
    hMan_Mcol hPre_Mcol hInj_ιcol hImg_Mcol hCl_Smidcol hCl_Bincol hDisj_ScolBin
    hBdry_Mcol hImg_Bincol hInnerShell hf_mcol_bdry hf_mcol_sub hf_mcol_img hAm_col
    hCont_g2 hCont_g2inv hMaps_g2 hMaps_g2inv hLeft_g2 hRight_g2
    hImg_Tmer hPA_colBox
    hCont_Φ11' _hCont_Φ11'inv _hMaps_Φ11'inv _hLeft_Φ11' _hRight_Φ11'
    hCont_Φhat2 hΦhat2_eq hLoopRefl_M2ext
    hCont_γmer hγmer_ends hMaps_γmer hNull_γmer_M2 hNotNull_γmer_T
    hLoop

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
    intro P h0 h1 h2 i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  
  let O_B : Set (Fin M₂_ext.n → ℝ) := (S_mid₂)ᶜ
  have hOpen_OB : IsOpen O_B := hCl_Smid2.isOpen_compl
  have hOB_inter : O_B ∩ M₂_ext.bdryCarrier = T_mer := by
    ext w
    simp only [O_B, Set.mem_inter_iff, Set.mem_compl_iff, hBdry_M2ext, Set.mem_union]
    constructor
    · rintro ⟨hns, hT | hS⟩
      · exact hT
      · exact False.elim (hns hS)
    · intro hT
      exact ⟨Set.disjoint_left.mp hDisj_TmerS2 hT, Or.inl hT⟩

  obtain ⟨E_Δ, hEΔ_pa, hEΔ_inj, hEΔ_sub, hEΔ_bdry, hEΔ_rim_raw, hEΔ_ess_raw⟩ :=
    hLoop M₂_ext O_B γ_mer hMan_M2ext hOpen_OB hCont_γmer hγmer_ends
      (by rwa [hOB_inter]) hNull_γmer_M2 (by rwa [hOB_inter])
  have hEΔ_cont : ContinuousOn E_Δ (closedCube3 1) := hEΔ_pa.1
  have hEΔ_rim : ∀ u ∈ closedCube3 1, max (|u 0|) (|u 1|) = 1 → E_Δ u ∈ T_mer := by
    intro u hu hm
    simpa only [hOB_inter] using hEΔ_rim_raw u hu hm
  have hEΔ_ess : ¬ IsZHNullhomotopicLoopIn T_mer (fun t => E_Δ (zhSqRim t)) := by
    simpa only [hOB_inter] using hEΔ_ess_raw

  have hComp_man : ∀ K : ZHCombMan3, IsCompact K.carrier := by
    intro K
    have hComp_simp : ∀ s : Finset (Fin K.n), IsCompact (zhSimplexCarrier K.n s) := by
      intro s
      let K_box : Set (Fin K.n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
      have hComp_box : IsCompact K_box := isCompact_univ_pi (fun _ => isCompact_Icc)
      have hCl_simp : IsClosed (zhSimplexCarrier K.n s) := by
        have hEq : zhSimplexCarrier K.n s =
            (⋂ i : Fin K.n, {w : Fin K.n → ℝ | 0 ≤ w i}) ∩
            {w : Fin K.n → ℝ | (∑ i : Fin K.n, w i) = 1} ∩
            (⋂ i : Fin K.n, {w : Fin K.n → ℝ | i ∉ s → w i = 0}) := by
          ext w
          simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
          tauto
        rw [hEq]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finset_sum Finset.univ fun i _ => continuous_apply i)
            continuous_const)).inter
          (isClosed_iInter fun i => ?_)
        by_cases hi : i ∈ s
        · have hUniv : {w : Fin K.n → ℝ | i ∉ s → w i = 0} = Set.univ := by
            ext w; simp [hi]
          rw [hUniv]; exact isClosed_univ
        · have hZero : {w : Fin K.n → ℝ | i ∉ s → w i = 0} = {w : Fin K.n → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hZero]; exact isClosed_eq (continuous_apply i) continuous_const
      refine IsCompact.of_isClosed_subset hComp_box hCl_simp ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      rw [← hw.2.1]
      exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    have hEq_carr : K.carrier =
        ⋃ t ∈ K.tets.toFinset, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq_carr]
    exact K.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp (zhTetFinset t))

  have hBdry_sub_carr : ∀ K : ZHCombMan3, K.bdryCarrier ⊆ K.carrier := by
    intro K w ⟨f, hf_bdry, hwf⟩
    have hlen_pos : 0 < (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hf_bdry.2]; decide
    obtain ⟨t, ht_filt⟩ := List.exists_mem_of_length_pos hlen_pos
    rcases List.mem_filter.mp ht_filt with ⟨ht_mem, hf_sub⟩
    have hf_sub' : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub
    exact ⟨t, ht_mem, hwf.1, hwf.2.1, fun i hi => hwf.2.2 i (fun hif => hi (hf_sub' hif))⟩

  have hTmer_sub_bdry : T_mer ⊆ M₂_ext.bdryCarrier := by
    intro w hw; rw [hBdry_M2ext]; exact Or.inl hw
  have hSmid2_sub_bdry : S_mid₂ ⊆ M₂_ext.bdryCarrier := by
    intro w hw; rw [hBdry_M2ext]; exact Or.inr hw
  have hTmer_sub_carr : T_mer ⊆ M₂_ext.carrier :=
    Set.Subset.trans hTmer_sub_bdry (hBdry_sub_carr M₂_ext)
  have hSmid2_sub_carr : S_mid₂ ⊆ M₂_ext.carrier :=
    Set.Subset.trans hSmid2_sub_bdry (hBdry_sub_carr M₂_ext)
  have hComp_M2ext : IsCompact M₂_ext.carrier := hComp_man M₂_ext
  have hComp_Tmer : IsCompact T_mer :=
    IsCompact.of_isClosed_subset hComp_M2ext hCl_Tmer hTmer_sub_carr

  have hX2_sub_W : X₂ ⊆ W₁₁.carrier := by
    intro w hw; rw [← hUnion_M2ext]; exact Or.inl (Or.inl hw)
  have hM2_sub_W : ι₂_ext '' M₂_ext.carrier ⊆ W₁₁.carrier := by
    intro w hw; rw [← hUnion_M2ext]; exact Or.inl (Or.inr hw)
  have hDisj_Tmer_r3 : Disjoint (ι₂_ext '' T_mer) (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) := by
    refine hDisj_X2_r3.mono_left ?_
    rw [← hInter_X2_M2ext]
    exact Set.inter_subset_left

  
  obtain ⟨f_band_raw, m₁, m₂, hRawBand⟩ :=
    waist_band_raw_pa_and_primitive_slope
      arrangement_face_poset_barycenters_and_carrier_bij
      w_ray_engine_and_triangle
      W₁₁ M₂_ext ι₂_ext X₂ T_mer g₂_skel g₂_skel_inv E_Δ
      hInj_ι2ext hInter_X2_M2ext hTmer_sub_carr hComp_Tmer
      hCont_g2 hCont_g2inv hMaps_g2 hMaps_g2inv hLeft_g2 hRight_g2
      hImg_Tmer hPA_colBox hEΔ_pa hEΔ_inj hEΔ_sub hEΔ_rim hEΔ_ess

  
  obtain ⟨r'_3, M₃_ext, ι₃_ext, S_bdry₃_ext, S_mid₃, v_r2₃, v_r3'₃,
      f_plus_neg_ext, f_plus_pos_ext,
      U_neg₀, U_neg₁, U_neg₂, U_pos₀, U_pos₁, U_pos₂,
      hr2_lt_r'3, hr'3_lt_r3, hMan_M3ext, hInj_ι3ext, hImg_M3ext,
      hCl_Sbdry3_ext, hCl_Smid3, hDisj_S3ext_Smid3, hBdry_M3ext, hOuterShell3,
      hImg_Sbdry3_ext,
      hf_pn_ext_bdry, hf_pn_ext_sub, hU_neg_mem, hU_neg_det, hf_pn_ext_img, hA_fn_ext_ex,
      hf_pp_ext_bdry, hf_pp_ext_sub, hU_pos_mem, hU_pos_det, hf_pp_ext_img, hA_fp_ext_ex⟩ :=
    meridional_handle_excision_outer_manifold
      W₁₁ M₂_ext t₀ ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ E_Δ r₂ r₃
      hr₂_gt hr₂_lt_r₃ hr₃_lt hMan_W ht₀
      hMan_M2ext hPre_M2ext hInj_ι2ext hM2_sub_W hDisj_M2ext_r2 hDisj_Tmer_r3
      hCl_Tmer hCl_Smid2 hDisj_TmerS2 hBdry_M2ext hOuterShell2
      hEΔ_pa hEΔ_inj hEΔ_sub hEΔ_bdry hEΔ_rim

  
  let O_band3 : Set (Fin M₂_ext.n → ℝ) :=
    E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 1 / 2}
  let R : Set (Fin M₂_ext.n → ℝ) := M₂_ext.carrier \ O_band3
  have hR_sub_M2 : R ⊆ M₂_ext.carrier := Set.diff_subset
  have hCont_ι2ext : Continuous ι₂_ext := ι₂_ext.continuous_of_finiteDimensional
  have hCont_ι3ext : Continuous ι₃_ext := ι₃_ext.continuous_of_finiteDimensional

  have hCl_R : IsClosed R := by
    have hComp_imgR : IsCompact (ι₂_ext '' R) := by
      rw [← hImg_M3ext]
      exact (hComp_man M₃_ext).image hCont_ι3ext
    have hEq_R : R = M₂_ext.carrier ∩ ι₂_ext ⁻¹' (ι₂_ext '' R) := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
      constructor
      · intro hw
        exact ⟨hw.1, w, hw, rfl⟩
      · rintro ⟨hwM, w', hw'R, hw_eq⟩
        have heq : w' = w := hInj_ι2ext hw'R.1 hwM hw_eq
        exact heq ▸ hw'R
    rw [hEq_R]
    exact hComp_M2ext.isClosed.inter (hComp_imgR.isClosed.preimage hCont_ι2ext)

  obtain ⟨hValidBand, hPre_Trem⟩ :=
    meridional_slope_commutator_and_collar_bridge
      torus2_meridian_band_pl_collar_untangling
      W₁₁ M₂_ext ι₂_ext X₂ T_mer g₂_skel g₂_skel_inv Φ₁₁' Φ_hat₂ E_Δ f_band_raw m₁ m₂
      hInj_ι2ext hX2_sub_W hM2_sub_W hInter_X2_M2ext hTmer_sub_carr hTmer_sub_bdry hComp_Tmer
      hCont_g2 hCont_g2inv hMaps_g2 hMaps_g2inv hLeft_g2 hRight_g2 hImg_Tmer
      hCont_Φ11' hCont_Φhat2 hΦhat2_eq hLoopRefl_M2ext
      hEΔ_cont hEΔ_inj hEΔ_sub hEΔ_bdry hEΔ_rim hCl_R hRawBand

  
  have hDisj_M3ext_r2 :
      Disjoint (ι₃_ext '' M₃_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) := by
    rw [hImg_M3ext]
    exact hDisj_M2ext_r2.mono_left (Set.image_mono hR_sub_M2)

  obtain ⟨M₃, ι₃_m, S_bdry₃, B_in₃, φ_out, φ_col,
      hMan_M3, hInj_ι3, hImg_M3, hDisj_M3_14,
      hCl_Sbdry3, hCl_Bin3, hDisj_S3Bin3, hBdry_M3,
      hImg_Sbdry3_eq, hImg_Bin3,
      hInj_φout, hInj_φcol, hι3_φout, hι3_φcol,
      hPushFace_out, hPushFace_col⟩ :=
    outer_and_inner_shell12_manifold_gluing
      W₁₁ M₃_ext M_col t₀ ι₃_ext ι_col S_bdry₃_ext S_mid₃ S_mid_col B_in_col
      v_r2₃ v_r3'₃ w_r2 w_r1 r₂ r'_3
      (by linarith) hr2_lt_r'3 (by linarith) hMan_W ht₀
      hMan_M3ext hInj_ι3ext hDisj_M3ext_r2
      hCl_Sbdry3_ext hCl_Smid3 hDisj_S3ext_Smid3 hBdry_M3ext hOuterShell3
      hMan_Mcol hInj_ιcol hImg_Mcol
      hCl_Smidcol hCl_Bincol hDisj_ScolBin hBdry_Mcol hImg_Bincol hInnerShell

  have hImg_Sbdry3_split :
      ι₃_m '' S_bdry₃ =
        (ι₂_ext '' (T_mer \ (E_Δ '' {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2}))) ∪
          (ι₂_ext '' (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| = 1 / 2})) :=
    hImg_Sbdry3_eq.trans hImg_Sbdry3_ext

  
  let D_cut : Set R3 := {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 1 / 2}
  let K_band : Set (Fin M₂_ext.n → ℝ) := E_Δ '' D_cut
  let X_skel : Set (Fin W₁₁.n → ℝ) := X₂ ∪ (ι₂_ext '' K_band)
  let B₃ : Set (Fin W₁₁.n → ℝ) :=
    (ι₃_m '' M₃.carrier) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4))

  have hCl_cube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hComp_cube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hCl_cube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ (1 : ℝ) ^ 2 := by
      intro i; have hi := hx i; have h0 := abs_nonneg (x i); nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnn := norm_nonneg x
    nlinarith

  have hComp_Dcut : IsCompact D_cut :=
    IsCompact.of_isClosed_subset hComp_cube1
      (hCl_cube1.inter (isClosed_le (hCont_coord 2).abs continuous_const))
      (fun _ hu => hu.1)

  have hComp_Kband : IsCompact K_band :=
    hComp_Dcut.image_of_continuousOn (hEΔ_cont.mono (fun _ hu => hu.1))
  have hCl_Kband : IsClosed K_band := hComp_Kband.isClosed
  have hComp_Xskel : IsCompact X_skel :=
    hComp_X2.union (hComp_Kband.image hCont_ι2ext)

  have hClosedSubOpen : ∀ {α β : ℝ}, 0 ≤ α → α < β → wtClosedHomTet α ⊆ wtOpenHomTet β := by
    rintro α β hα hαβ _ ⟨v, hv, rfl⟩
    have hβ_pos : 0 < β := lt_of_le_of_lt hα hαβ
    have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
    let c : ℝ := α / β
    have hc_nn : 0 ≤ c := div_nonneg hα (le_of_lt hβ_pos)
    have hc_lt1 : c < 1 := (div_lt_one hβ_pos).mpr hαβ
    let w : R3 := (1 - c) • wtBary3 + c • v
    refine ⟨w, ?_, ?_⟩
    · obtain ⟨hv0, hv1, hv2, hvs⟩ := hv
      have hw_i : ∀ i : Fin 3, w i = (1 - c) * (1 / 4) + c * v i := by
        refine hFin3 ?_ ?_ ?_ <;> simp [w, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      rw [wtOpenTet3, Set.mem_setOf_eq, hw_i 0, hw_i 1, hw_i 2]
      refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
      calc ((1 - c) * (1 / 4) + c * v 0) + ((1 - c) * (1 / 4) + c * v 1) +
            ((1 - c) * (1 / 4) + c * v 2)
          = (1 - c) * (3 / 4) + c * (v 0 + v 1 + v 2) := by ring
        _ ≤ (1 - c) * (3 / 4) + c * 1 := by
            linarith [mul_le_mul_of_nonneg_left hvs hc_nn]
        _ < 1 := by linarith
    · ext i
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hcb : c * β = α := div_mul_cancel₀ α hβ_ne
      calc (1 - α) * wtBary3 i + α * v i
          = (1 - c * β) * wtBary3 i + (c * β) * v i := by rw [hcb]
        _ = (1 - β) * wtBary3 i + β * ((1 - c) * wtBary3 i + c * v i) := by ring

  have hOpenSubClosedHom : ∀ α : ℝ, wtOpenHomTet α ⊆ wtClosedHomTet α := by
    rintro α _ ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
    exact ⟨v, ⟨le_of_lt hv0, le_of_lt hv1, le_of_lt hv2, le_of_lt hvs⟩, rfl⟩

  have h38_sub_open_r2 : wtClosedHomTet (3 / 8) ⊆ wtOpenHomTet r₂ :=
    hClosedSubOpen (by norm_num) hr₂_gt
  have hClosed_r2_sub_r3 : wtClosedHomTet r₂ ⊆ wtClosedHomTet r₃ :=
    Set.Subset.trans (hClosedSubOpen (by linarith) hr₂_lt_r₃) (hOpenSubClosedHom r₃)
  have h38_sub_r3 : wtClosedHomTet (3 / 8) ⊆ wtClosedHomTet r₃ :=
    Set.Subset.trans h38_sub_open_r2 (Set.Subset.trans (hOpenSubClosedHom r₂) hClosed_r2_sub_r3)

  have hKband_sub_M2 : K_band ⊆ M₂_ext.carrier :=
    Set.Subset.trans (Set.image_mono (fun _ hu => hu.1)) hEΔ_sub

  have hDisj_Xskel_38 :
      Disjoint X_skel (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) := by
    refine Disjoint.union_left
      (hDisj_X2_r3.mono_right (Set.image_mono h38_sub_r3))
      ((hDisj_M2ext_r2.mono_left (Set.image_mono hKband_sub_M2)).mono_right
        (Set.image_mono h38_sub_open_r2))

  
  have hSub_of_preconn_closed : ∀ {S F₁ F₂ : Set (Fin M₂_ext.n → ℝ)},
      IsPreconnected S → IsClosed F₁ → IsClosed F₂ →
      Disjoint F₁ F₂ → S ⊆ F₁ ∪ F₂ → S ⊆ F₁ ∨ S ⊆ F₂ := by
    intro S F₁ F₂ hPre hCl₁ hCl₂ hDisj hSub
    by_contra hNot
    rcases not_or.mp hNot with ⟨hNot1, hNot2⟩
    obtain ⟨x₁, hx₁S, hx₁n⟩ := Set.not_subset.mp hNot1
    obtain ⟨x₂, hx₂S, hx₂n⟩ := Set.not_subset.mp hNot2
    have hCover : S ⊆ (F₁)ᶜ ∪ (F₂)ᶜ := by
      intro z _
      by_cases hz : z ∈ F₁
      · exact Or.inr (Set.disjoint_left.mp hDisj hz)
      · exact Or.inl hz
    obtain ⟨z, hzS, hz₁, hz₂⟩ :=
      hPre (F₁)ᶜ (F₂)ᶜ hCl₁.isOpen_compl hCl₂.isOpen_compl hCover
        ⟨x₁, hx₁S, hx₁n⟩ ⟨x₂, hx₂S, hx₂n⟩
    rcases hSub hzS with h1 | h2
    · exact hz₁ h1
    · exact hz₂ h2

  let Sq_neg : Set R3 := {u : R3 | u ∈ closedCube3 1 ∧ u 2 = -(1 / 2 : ℝ)}
  let Sq_pos : Set R3 := {u : R3 | u ∈ closedCube3 1 ∧ u 2 = (1 / 2 : ℝ)}
  let Lid_neg : Set (Fin M₂_ext.n → ℝ) := E_Δ '' Sq_neg
  let Lid_pos : Set (Fin M₂_ext.n → ℝ) := E_Δ '' Sq_pos
  let T_rem : Set (Fin M₂_ext.n → ℝ) :=
    T_mer \ (E_Δ '' {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2})
  let K_collar : Set (Fin M₂_ext.n → ℝ) := (Lid_neg ∪ T_rem) ∪ Lid_pos

  have hConv_Sq : ∀ c : ℝ, |c| ≤ 1 → Convex ℝ {u : R3 | u ∈ closedCube3 1 ∧ u 2 = c} := by
    intro c _ x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
    refine ⟨?_, ?_⟩
    · intro i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * x i + b * y i|
          ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx1 i) ha)
              (mul_le_mul_of_nonneg_left (hy1 i) hb)
        _ = 1 := by linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx2, hy2]
      calc a * c + b * c = (a + b) * c := by ring
        _ = c := by rw [hab, one_mul]

  have hPre_Lid_neg : IsPreconnected Lid_neg :=
    (hConv_Sq (-(1 / 2 : ℝ)) (by norm_num)).isPreconnected.image E_Δ
      (hEΔ_cont.mono (fun _ hu => hu.1))
  have hPre_Lid_pos : IsPreconnected Lid_pos :=
    (hConv_Sq (1 / 2 : ℝ) (by norm_num)).isPreconnected.image E_Δ
      (hEΔ_cont.mono (fun _ hu => hu.1))

  have hu_in_cube1 : ∀ u : R3, max (|u 0|) (|u 1|) = 1 → |u 2| ≤ 1 / 2 → u ∈ closedCube3 1 := by
    intro u hm h2
    refine hFin3 ?_ ?_ ?_
    · exact le_trans (le_max_left _ _) (le_of_eq hm)
    · exact le_trans (le_max_right _ _) (le_of_eq hm)
    · linarith

  let u_neg_pt : R3 := BraidClosure.mkR3 1 0 (-(1 / 2 : ℝ))
  let u_pos_pt : R3 := BraidClosure.mkR3 1 0 (1 / 2 : ℝ)
  have hu_neg_sq : u_neg_pt ∈ Sq_neg := by
    refine ⟨?_, rfl⟩
    refine hFin3 ?_ ?_ ?_ <;> simp [u_neg_pt, BraidClosure.mkR3] <;> norm_num
  have hu_pos_sq : u_pos_pt ∈ Sq_pos := by
    refine ⟨?_, rfl⟩
    refine hFin3 ?_ ?_ ?_ <;> simp [u_pos_pt, BraidClosure.mkR3] <;> norm_num

  have hu_neg_Trem : E_Δ u_neg_pt ∈ T_rem := by
    have hm : max (|u_neg_pt 0|) (|u_neg_pt 1|) = 1 := by
      simp [u_neg_pt, BraidClosure.mkR3]
    refine ⟨hEΔ_rim u_neg_pt hu_neg_sq.1 hm, ?_⟩
    rintro ⟨u', ⟨hm', h2'⟩, hEq⟩
    have hu'1 : u' ∈ closedCube3 1 := hu_in_cube1 u' hm' (le_of_lt h2')
    have heq : u' = u_neg_pt := hEΔ_inj hu'1 hu_neg_sq.1 hEq
    rw [heq, hmk2] at h2'
    norm_num at h2'

  have hu_pos_Trem : E_Δ u_pos_pt ∈ T_rem := by
    have hm : max (|u_pos_pt 0|) (|u_pos_pt 1|) = 1 := by
      simp [u_pos_pt, BraidClosure.mkR3]
    refine ⟨hEΔ_rim u_pos_pt hu_pos_sq.1 hm, ?_⟩
    rintro ⟨u', ⟨hm', h2'⟩, hEq⟩
    have hu'1 : u' ∈ closedCube3 1 := hu_in_cube1 u' hm' (le_of_lt h2')
    have heq : u' = u_pos_pt := hEΔ_inj hu'1 hu_pos_sq.1 hEq
    rw [heq, hmk2] at h2'
    norm_num at h2'

  have hPre_Kcollar : IsPreconnected K_collar := by
    have h1 : IsPreconnected (Lid_neg ∪ T_rem) :=
      hPre_Lid_neg.union (E_Δ u_neg_pt) ⟨u_neg_pt, hu_neg_sq, rfl⟩ hu_neg_Trem hPre_Trem
    exact h1.union (E_Δ u_pos_pt) (Or.inr hu_pos_Trem) ⟨u_pos_pt, hu_pos_sq, rfl⟩ hPre_Lid_pos

  have hTrem_eq_R : T_rem = T_mer ∩ R := by
    ext z
    simp only [T_rem, R, O_band3, Set.mem_diff, Set.mem_inter_iff, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hzT, hzn⟩
      refine ⟨hzT, hTmer_sub_carr hzT, ?_⟩
      rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      have hm : max (|u 0|) (|u 1|) = 1 := (hEΔ_bdry u hu1).mp (hTmer_sub_bdry hzT)
      exact hzn ⟨u, ⟨hm, hu2⟩, rfl⟩
    · rintro ⟨hzT, _, hzn⟩
      refine ⟨hzT, ?_⟩
      rintro ⟨u, ⟨hm, hu2⟩, rfl⟩
      exact hzn ⟨u, ⟨hu_in_cube1 u hm (le_of_lt hu2), hu2⟩, rfl⟩

  have hKcollar_sub_R : K_collar ⊆ R := by
    rintro z ((⟨u, ⟨hu1, hu2⟩, rfl⟩ | hzT) | ⟨u, ⟨hu1, hu2⟩, rfl⟩)
    · refine ⟨hEΔ_sub ⟨u, hu1, rfl⟩, ?_⟩
      rintro ⟨u', ⟨hu'1, hu'2⟩, hEq⟩
      have heq := hEΔ_inj hu'1 hu1 hEq
      rw [heq, hu2] at hu'2; norm_num at hu'2
    · rw [hTrem_eq_R] at hzT; exact hzT.2
    · refine ⟨hEΔ_sub ⟨u, hu1, rfl⟩, ?_⟩
      rintro ⟨u', ⟨hu'1, hu'2⟩, hEq⟩
      have heq := hEΔ_inj hu'1 hu1 hEq
      rw [heq, hu2] at hu'2; norm_num at hu'2

  have hM2_split : M₂_ext.carrier = R ∪ K_band := by
    ext z
    constructor
    · intro hz
      by_cases hzo : z ∈ O_band3
      · rcases hzo with ⟨u, ⟨hu1, hu2⟩, rfl⟩
        exact Or.inr ⟨u, ⟨hu1, le_of_lt hu2⟩, rfl⟩
      · exact Or.inl ⟨hz, hzo⟩
    · rintro (hzR | hzK)
      · exact hzR.1
      · exact hKband_sub_M2 hzK

  have hRKband_sub : R ∩ K_band ⊆ K_collar := by
    rintro z ⟨⟨_, hzn⟩, ⟨u, ⟨hu1, hu2⟩, rfl⟩⟩
    rcases lt_or_eq_of_le hu2 with hlt | heq
    · exact False.elim (hzn ⟨u, ⟨hu1, hlt⟩, rfl⟩)
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp heq with hp | hn
      · exact Or.inr ⟨u, ⟨hu1, hp⟩, rfl⟩
      · exact Or.inl (Or.inl ⟨u, ⟨hu1, hn⟩, rfl⟩)

  have hPre_R : IsPreconnected R := by
    intro U V hOpenU hOpenV hSubUV hRU hRV
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    let F_U : Set (Fin M₂_ext.n → ℝ) := R \ V
    let F_V : Set (Fin M₂_ext.n → ℝ) := R \ U
    have hCl_FU : IsClosed F_U := hCl_R.sdiff hOpenV
    have hCl_FV : IsClosed F_V := hCl_R.sdiff hOpenU
    have hDisj_F : Disjoint F_U F_V := by
      rw [Set.disjoint_iff_inter_eq_empty]
      ext z; simp only [F_U, F_V, Set.mem_inter_iff, Set.mem_diff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hzR, hznV⟩, ⟨_, hznU⟩⟩
      rcases hSubUV hzR with hzU | hzV
      · exact hznU hzU
      · exact hznV hzV
    have hR_eq : R = F_U ∪ F_V := by
      ext z; simp only [F_U, F_V, Set.mem_union, Set.mem_diff]
      constructor
      · intro hzR
        by_cases hzV : z ∈ V
        · right; refine ⟨hzR, fun hzU => ?_⟩
          have hmem : z ∈ R ∩ (U ∩ V) := ⟨hzR, hzU, hzV⟩
          rw [hEmpty] at hmem; exact hmem
        · exact Or.inl ⟨hzR, hzV⟩
      · rintro (⟨hzR, _⟩ | ⟨hzR, _⟩) <;> exact hzR
    have hElim : ∀ {A B : Set (Fin M₂_ext.n → ℝ)},
        IsClosed A → IsClosed B → Disjoint A B → R = A ∪ B →
        K_collar ⊆ A → B = ∅ := by
      intro A B hClA hClB hDisjAB hRAB hKA
      let C₁ := A ∪ K_band
      have hClC₁ : IsClosed C₁ := hClA.union hCl_Kband
      have hDisjC : Disjoint C₁ B := by
        refine Disjoint.union_left hDisjAB ?_
        rw [Set.disjoint_iff_inter_eq_empty]
        ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hzK, hzB⟩
        have hzR : z ∈ R := by rw [hRAB]; exact Or.inr hzB
        have hzCol : z ∈ K_collar := hRKband_sub ⟨hzR, hzK⟩
        exact Set.disjoint_left.mp hDisjAB (hKA hzCol) hzB
      have hM2_sub : M₂_ext.carrier ⊆ C₁ ∪ B := by
        intro z hz
        rw [hM2_split] at hz
        rcases hz with hzR | hzK
        · rw [hRAB] at hzR
          rcases hzR with hzA | hzB
          · exact Or.inl (Or.inl hzA)
          · exact Or.inr hzB
        · exact Or.inl (Or.inr hzK)
      rcases hSub_of_preconn_closed hPre_M2ext hClC₁ hClB hDisjC hM2_sub with hSub1 | hSub2
      · ext z; simp only [Set.mem_empty_iff_false, iff_false]
        intro hzB
        have hzM : z ∈ M₂_ext.carrier := hR_sub_M2 (by rw [hRAB]; exact Or.inr hzB)
        exact Set.disjoint_left.mp hDisjC (hSub1 hzM) hzB
      · exfalso
        have h0_cube : (0 : R3) ∈ closedCube3 1 := fun i => by simp
        have h0_K : E_Δ 0 ∈ K_band := ⟨0, ⟨h0_cube, by simp⟩, rfl⟩
        have h0_M : E_Δ 0 ∈ M₂_ext.carrier := hEΔ_sub ⟨0, h0_cube, rfl⟩
        exact Set.disjoint_left.mp hDisjC (Or.inr h0_K) (hSub2 h0_M)
    have hK_sub : K_collar ⊆ F_U ∪ F_V := by rw [← hR_eq]; exact hKcollar_sub_R
    rcases hSub_of_preconn_closed hPre_Kcollar hCl_FU hCl_FV hDisj_F hK_sub with hKU | hKV
    · have hFV_empty : F_V = ∅ := hElim hCl_FU hCl_FV hDisj_F hR_eq hKU
      rcases hRV with ⟨z, hzR, hzV⟩
      have hznU : z ∉ U := fun hzU => by
        have hmem : z ∈ R ∩ (U ∩ V) := ⟨hzR, hzU, hzV⟩
        rw [hEmpty] at hmem; exact hmem
      have hzFV : z ∈ F_V := ⟨hzR, hznU⟩
      rw [hFV_empty] at hzFV; exact hzFV
    · have hFU_empty : F_U = ∅ :=
        hElim hCl_FV hCl_FU hDisj_F.symm (by rw [Set.union_comm, ← hR_eq]) hKV
      rcases hRU with ⟨z, hzR, hzU⟩
      have hznV : z ∉ V := fun hzV => by
        have hmem : z ∈ R ∩ (U ∩ V) := ⟨hzR, hzU, hzV⟩
        rw [hEmpty] at hmem; exact hmem
      have hzFU : z ∈ F_U := ⟨hzR, hznV⟩
      rw [hFU_empty] at hzFU; exact hzFU

  have hSmid2_sub_R : S_mid₂ ⊆ R := by
    intro z hz
    refine ⟨hSmid2_sub_carr hz, ?_⟩
    rintro ⟨u, ⟨hu1, _⟩, rfl⟩
    have hm : max (|u 0|) (|u 1|) = 1 := (hEΔ_bdry u hu1).mp (hSmid2_sub_bdry hz)
    exact Set.disjoint_left.mp hDisj_TmerS2 (hEΔ_rim u hu1 hm) hz

  have hSingle_in_face : ∀ {n : ℕ} (v : Fin 4 → Fin n),
      Pi.single (v 0) (1 : ℝ) ∈ zhSimplexCarrier n ((Finset.univ.erase (3 : Fin 4)).image v) := by
    intro n v
    refine ⟨fun i => by by_cases h : i = v 0 <;> simp [h], by simp, fun i hi => ?_⟩
    have hmem0 : v 0 ∈ (Finset.univ.erase (3 : Fin 4)).image v :=
      Finset.mem_image.mpr ⟨0, by decide, rfl⟩
    have hne : i ≠ v 0 := fun hEq => hi (hEq ▸ hmem0)
    simp [Pi.single_apply, hne]

  have hPre_M3 : IsPreconnected M₃.carrier := by
    let p_join : Fin W₁₁.n → ℝ := zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₂ 0)
    have hp_left : p_join ∈ ι₂_ext '' R := by
      refine ⟨Pi.single (v_r2₂ 0) 1, hSmid2_sub_R ?_, hOuterShell2.2.2.2.1 0⟩
      rw [hOuterShell2.2.2.2.2.2.1]
      exact Set.mem_iUnion.mpr ⟨3, hSingle_in_face v_r2₂⟩
    have hp_right : p_join ∈ ι_col '' M_col.carrier := by
      refine ⟨Pi.single (w_r2 0) 1, hBdry_sub_carr M_col ?_, hInnerShell.2.2.2.1 0⟩
      rw [hBdry_Mcol]; left
      rw [hInnerShell.2.2.2.2.2.1]
      exact Set.mem_iUnion.mpr ⟨3, hSingle_in_face w_r2⟩
    have hPre_imgM3 : IsPreconnected (ι₃_m '' M₃.carrier) := by
      rw [hImg_M3, hImg_M3ext]
      exact (hPre_R.image ι₂_ext hCont_ι2ext.continuousOn).union p_join hp_left hp_right
        (hPre_Mcol.image ι_col ι_col.continuous_of_finiteDimensional.continuousOn)
    have hComp_M3 : IsCompact M₃.carrier := hComp_man M₃
    have hCont_ι3 : Continuous ι₃_m := ι₃_m.continuous_of_finiteDimensional
    haveI : CompactSpace ↥M₃.carrier := isCompact_iff_compactSpace.mp hComp_M3
    let e_M3 : ↥M₃.carrier ≃ ↥(ι₃_m '' M₃.carrier) :=
      Equiv.ofBijective
        (fun x => ⟨ι₃_m x.1, ⟨x.1, x.2, rfl⟩⟩)
        ⟨fun x₁ x₂ h => Subtype.ext (hInj_ι3 x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
         fun ⟨_, x, hx, hxq⟩ => ⟨⟨x, hx⟩, Subtype.ext hxq⟩⟩
    have hCont_symm : Continuous ⇑e_M3.symm :=
      ((hCont_ι3.comp continuous_subtype_val).subtype_mk _ :
        Continuous ⇑e_M3).continuous_symm_of_equiv_compact_to_t2
    let f_back : (Fin W₁₁.n → ℝ) → (Fin M₃.n → ℝ) := fun q =>
      if hq : q ∈ ι₃_m '' M₃.carrier then (e_M3.symm ⟨q, hq⟩).1 else 0
    have hContOn_back : ContinuousOn f_back (ι₃_m '' M₃.carrier) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : (ι₃_m '' M₃.carrier).domRestrict f_back =
          fun q : ↥(ι₃_m '' M₃.carrier) => (e_M3.symm q).1 := by
        funext ⟨q, hq⟩; dsimp [f_back]; exact dif_pos hq
      rw [hEqDom]
      exact continuous_subtype_val.comp hCont_symm
    have hImg_back : f_back '' (ι₃_m '' M₃.carrier) = M₃.carrier := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        dsimp [f_back]; rw [dif_pos hq]; exact (e_M3.symm ⟨q, hq⟩).2
      · intro hx
        have hq : ι₃_m x ∈ ι₃_m '' M₃.carrier := ⟨x, hx, rfl⟩
        refine ⟨ι₃_m x, hq, ?_⟩
        dsimp [f_back]; rw [dif_pos hq]
        exact congrArg Subtype.val (e_M3.symm_apply_apply ⟨x, hx⟩)
    rw [← hImg_back]
    exact hPre_imgM3.image f_back hContOn_back

  
  have hInj_tetEmb : Function.Injective (zhStdTetEmbed W₁₁.n t₀) := by
    have ht₀_card : (zhTetFinset t₀).card = 4 := hMan_W.2.2.1 t₀ ht₀
    have hCard3 : ∀ (a b c : Fin W₁₁.n), ({a, b, c} : Finset (Fin W₁₁.n)).card ≤ 3 := by
      intro a b c
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    have hne10 : t₀.2.1 ≠ t₀.1 := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    have hne12 : t₀.2.1 ≠ t₀.2.2.1 := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    have hne13 : t₀.2.1 ≠ t₀.2.2.2 := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    have hne20 : t₀.2.2.1 ≠ t₀.1 := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.2} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    have hne23 : t₀.2.2.1 ≠ t₀.2.2.2 := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.2} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    have hne30 : t₀.2.2.2 ≠ t₀.1 := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.1} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    have hRead : ∀ u : R3,
        (zhStdTetEmbed W₁₁.n t₀ u) t₀.2.1 = u 0 ∧
        (zhStdTetEmbed W₁₁.n t₀ u) t₀.2.2.1 = u 1 ∧
        (zhStdTetEmbed W₁₁.n t₀ u) t₀.2.2.2 = u 2 := by
      intro u
      refine ⟨?_, ?_, ?_⟩
      · simp [zhStdTetEmbed, zhTetBaryComb, hne10, hne12, hne13]
      · simp [zhStdTetEmbed, zhTetBaryComb, hne20, Ne.symm hne12, hne23]
      · simp [zhStdTetEmbed, zhTetBaryComb, hne30, Ne.symm hne13, Ne.symm hne23]
    intro u₁ u₂ hEq
    ext i
    refine @hFin3 (fun j => u₁ j = u₂ j) ?_ ?_ ?_ i
    · rw [← (hRead u₁).1, ← (hRead u₂).1, hEq]
    · rw [← (hRead u₁).2.1, ← (hRead u₂).2.1, hEq]
    · rw [← (hRead u₁).2.2, ← (hRead u₂).2.2, hEq]

  have hB3_eq : B₃ = (ι₂_ext '' R) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) := by
    have hHom_union :
        (wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4)) ∪ wtClosedHomTet (1 / 4) =
          wtClosedHomTet r₂ := by
      have h14_sub : wtClosedHomTet (1 / 4) ⊆ wtClosedHomTet r₂ :=
        Set.Subset.trans (hClosedSubOpen (by norm_num) (by linarith)) (hOpenSubClosedHom r₂)
      have hop_sub : wtOpenHomTet (1 / 4) ⊆ wtClosedHomTet (1 / 4) := hOpenSubClosedHom (1 / 4)
      ext u; constructor
      · rintro (⟨hu, _⟩ | hu)
        · exact hu
        · exact h14_sub hu
      · intro hu
        by_cases ho : u ∈ wtOpenHomTet (1 / 4)
        · exact Or.inr (hop_sub ho)
        · exact Or.inl ⟨hu, ho⟩
    dsimp [B₃]
    rw [hImg_M3, hImg_M3ext, hImg_Mcol, Set.union_assoc, ← Set.image_union, hHom_union]

  have hUnion_B3 : X_skel ∪ B₃ = W₁₁.carrier := by
    rw [hB3_eq]
    calc (X₂ ∪ (ι₂_ext '' K_band)) ∪ ((ι₂_ext '' R) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂))
        = X₂ ∪ ((ι₂_ext '' K_band) ∪ (ι₂_ext '' R)) ∪
            (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) := by
            ext w; simp only [Set.mem_union]; tauto
      _ = X₂ ∪ (ι₂_ext '' M₂_ext.carrier) ∪
            (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) := by
            rw [← Set.image_union, Set.union_comm K_band R, ← hM2_split]
      _ = W₁₁.carrier := hUnion_M2ext

  have hBdryHom_in_Smid2 :
      zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet r₂ ⊆ ι₂_ext '' S_mid₂ := by
    rintro _ ⟨y, ⟨⟨v, hv, rfl⟩, hyn_open⟩, rfl⟩
    let lam : Fin 4 → ℝ := ![1 - v 0 - v 1 - v 2, v 0, v 1, v 2]
    have hlam_nn : ∀ j : Fin 4, 0 ≤ lam j := by
      obtain ⟨hv0, hv1, hv2, hvs⟩ := hv
      intro j; fin_cases j <;> dsimp [lam] <;> linarith
    have hlam_sum : ∑ j : Fin 4, lam j = 1 := by
      rw [Fin.sum_univ_four]; dsimp [lam]; ring
    have hex_zero : ∃ i₀ : Fin 4, lam i₀ = 0 := by
      obtain ⟨hv0, hv1, hv2, hvs⟩ := hv
      by_contra hAll
      push_neg at hAll
      have h0 : lam 0 ≠ 0 := hAll 0
      have h1 : lam 1 ≠ 0 := hAll 1
      have h2 : lam 2 ≠ 0 := hAll 2
      have h3 : lam 3 ≠ 0 := hAll 3
      dsimp [lam] at h0 h1 h2 h3
      refine hyn_open ⟨v, ⟨lt_of_le_of_ne hv0 (fun h => h1 h.symm),
        lt_of_le_of_ne hv1 (fun h => h2 h.symm),
        lt_of_le_of_ne hv2 (fun h => h3 h.symm), ?_⟩, rfl⟩
      exact lt_of_le_of_ne hvs (fun hEq => h0 (by linarith))
    obtain ⟨i₀, hi₀⟩ := hex_zero
    let x_s : Fin M₂_ext.n → ℝ :=
      ∑ j : Fin 4, lam j • (Pi.single (v_r2₂ j) (1 : ℝ) : Fin M₂_ext.n → ℝ)
    have hxs_Smid2 : x_s ∈ S_mid₂ := by
      rw [hOuterShell2.2.2.2.2.2.1]
      refine Set.mem_iUnion.mpr ⟨i₀, ?_, ?_, ?_⟩
      · intro k
        dsimp [x_s]
        rw [Finset.sum_apply]
        refine Finset.sum_nonneg fun j _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (hlam_nn j) (by by_cases hk : k = v_r2₂ j <;> simp [hk])
      · dsimp [x_s]
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        have h1 : ∀ j : Fin 4,
            (∑ x : Fin M₂_ext.n,
              lam j * (Pi.single (v_r2₂ j) (1 : ℝ) : Fin M₂_ext.n → ℝ) x) = lam j := by
          intro j
          rw [← Finset.mul_sum]
          have hsum1 : (∑ x : Fin M₂_ext.n,
              (Pi.single (v_r2₂ j) (1 : ℝ) : Fin M₂_ext.n → ℝ) x) = 1 := by simp
          rw [hsum1, mul_one]
        simp_rw [h1]
        exact hlam_sum
      · intro k hk
        dsimp [x_s]
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hj : j = i₀
        · rw [hj, hi₀, zero_mul]
        · have hmem : v_r2₂ j ∈ (Finset.univ.erase i₀).image v_r2₂ :=
            Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩
          have hne : k ≠ v_r2₂ j := fun hEq => hk (hEq ▸ hmem)
          simp [Pi.single_apply, hne]
    refine ⟨x_s, hxs_Smid2, ?_⟩
    have hEmb_apply : ∀ u : R3, zhStdTetEmbed W₁₁.n t₀ u =
        (1 - u 0 - u 1 - u 2) • Pi.single t₀.1 (1 : ℝ) +
        u 0 • Pi.single t₀.2.1 (1 : ℝ) +
        u 1 • Pi.single t₀.2.2.1 (1 : ℝ) +
        u 2 • Pi.single t₀.2.2.2 (1 : ℝ) := by
      intro u; simp [zhStdTetEmbed, zhTetBaryComb]
    dsimp [x_s]
    rw [map_sum]
    simp_rw [map_smul, hOuterShell2.2.2.2.1, hEmb_apply]
    rw [Fin.sum_univ_four]
    ext m
    dsimp [lam, wtHomTetVert, wtBary3, BraidClosure.mkR3]
    norm_num
    ring

  have hDisj_X2_Hr2 : Disjoint X₂ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) :=
    hDisj_X2_r3.mono_right (Set.image_mono hClosed_r2_sub_r3)

  have hDisj_Kband_Hr2 :
      Disjoint (ι₂_ext '' K_band) (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, ⟨u, ⟨hu1, _⟩, rfl⟩, rfl⟩, ⟨y, hy_cl, hEq_w⟩⟩
    have hy_not_op : y ∉ wtOpenHomTet r₂ := by
      intro hy_op
      have hw_M2 : ι₂_ext (E_Δ u) ∈ ι₂_ext '' M₂_ext.carrier :=
        Set.mem_image_of_mem ι₂_ext (hEΔ_sub ⟨u, hu1, rfl⟩)
      have hw_op : ι₂_ext (E_Δ u) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂ :=
        hEq_w ▸ Set.mem_image_of_mem _ hy_op
      exact Set.disjoint_left.mp hDisj_M2ext_r2 hw_M2 hw_op
    have hw_Smid2 : ι₂_ext (E_Δ u) ∈ ι₂_ext '' S_mid₂ :=
      hEq_w ▸ hBdryHom_in_Smid2 ⟨y, ⟨hy_cl, hy_not_op⟩, rfl⟩
    rcases hw_Smid2 with ⟨s, hs, hs_eq⟩
    have hEu_eq : E_Δ u = s :=
      hInj_ι2ext (hEΔ_sub ⟨u, hu1, rfl⟩) (hSmid2_sub_carr hs) hs_eq.symm
    have hm : max (|u 0|) (|u 1|) = 1 :=
      (hEΔ_bdry u hu1).mp (hEu_eq ▸ hSmid2_sub_bdry hs)
    exact Set.disjoint_left.mp hDisj_TmerS2 (hEu_eq ▸ hEΔ_rim u hu1 hm) hs

  have hInter_X2_R : X₂ ∩ (ι₂_ext '' R) = ι₂_ext '' T_rem := by
    rw [hTrem_eq_R]
    ext w
    constructor
    · rintro ⟨hwX, z, hzR, rfl⟩
      have hw_inter : ι₂_ext z ∈ X₂ ∩ (ι₂_ext '' M₂_ext.carrier) :=
        ⟨hwX, Set.mem_image_of_mem ι₂_ext hzR.1⟩
      rw [hInter_X2_M2ext] at hw_inter
      rcases hw_inter with ⟨z', hz'T, hz'_eq⟩
      have heq : z' = z := hInj_ι2ext (hTmer_sub_carr hz'T) hzR.1 hz'_eq
      exact ⟨z, ⟨heq ▸ hz'T, hzR⟩, rfl⟩
    · rintro ⟨z, ⟨hzT, hzR⟩, rfl⟩
      have hw_inter : ι₂_ext z ∈ X₂ ∩ (ι₂_ext '' M₂_ext.carrier) := by
        rw [hInter_X2_M2ext]; exact Set.mem_image_of_mem ι₂_ext hzT
      exact ⟨hw_inter.1, Set.mem_image_of_mem ι₂_ext hzR⟩

  have hInter_Kband_R :
      (ι₂_ext '' K_band) ∩ (ι₂_ext '' R) =
        ι₂_ext '' (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| = 1 / 2}) := by
    ext w
    constructor
    · rintro ⟨⟨_, ⟨u, ⟨hu1, hu2⟩, rfl⟩, rfl⟩, ⟨z, hzR, hz_eq⟩⟩
      have hEu_eq : z = E_Δ u := hInj_ι2ext hzR.1 (hEΔ_sub ⟨u, hu1, rfl⟩) hz_eq
      have hEu_R : E_Δ u ∈ R := hEu_eq ▸ hzR
      rcases lt_or_eq_of_le hu2 with hlt | heq
      · exact False.elim (hEu_R.2 ⟨u, ⟨hu1, hlt⟩, rfl⟩)
      · exact Set.mem_image_of_mem ι₂_ext ⟨u, ⟨hu1, heq⟩, rfl⟩
    · rintro ⟨_, ⟨u, ⟨hu1, hu2⟩, rfl⟩, rfl⟩
      refine ⟨Set.mem_image_of_mem ι₂_ext ⟨u, ⟨hu1, le_of_eq hu2⟩, rfl⟩,
        Set.mem_image_of_mem ι₂_ext ⟨hEΔ_sub ⟨u, hu1, rfl⟩, ?_⟩⟩
      rintro ⟨u', ⟨hu'1, hu'2⟩, hEq⟩
      have heq := hEΔ_inj hu'1 hu1 hEq
      rw [heq, hu2] at hu'2; linarith

  have hInter_XskelB3 : X_skel ∩ B₃ = ι₃_m '' S_bdry₃ := by
    rw [hB3_eq, hImg_Sbdry3_split]
    have hDisj1 : (X₂ ∩ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp hDisj_X2_Hr2
    have hDisj2 : ((ι₂_ext '' K_band) ∩ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp hDisj_Kband_Hr2
    calc (X₂ ∪ (ι₂_ext '' K_band)) ∩
          ((ι₂_ext '' R) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂))
        = (X₂ ∩ (ι₂_ext '' R)) ∪
          (X₂ ∩ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) ∪
          ((ι₂_ext '' K_band) ∩ (ι₂_ext '' R)) ∪
          ((ι₂_ext '' K_band) ∩ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) := by
            ext w; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
      _ = (ι₂_ext '' T_rem) ∪ (ι₂_ext '' (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| = 1 / 2})) := by
            rw [hDisj1, hDisj2, Set.union_empty, Set.union_empty, hInter_X2_R, hInter_Kband_R]

  
  have hPushSimp_eq : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂) (f : Finset (Fin n₁)),
      Function.Injective φ →
      wtPushBaryLin φ '' zhSimplexCarrier n₁ f = zhSimplexCarrier n₂ (f.image φ) := by
    intro n₁ n₂ φ f hInj
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro j
        change 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => φ i = j), x i
        exact Finset.sum_nonneg (fun i _ => hx.1 i)
      · change (∑ j : Fin n₂, ∑ i ∈ Finset.univ.filter (fun i => φ i = j), x i) = 1
        rw [← Finset.sum_biUnion]
        · have hUniv : (Finset.univ : Finset (Fin n₂)).biUnion
              (fun j => Finset.univ.filter (fun i => φ i = j)) = Finset.univ := by
            ext i; simp
          rw [hUniv]; exact hx.2.1
        · intro j₁ _ j₂ _ hne s hs₁ hs₂ i hi
          have h1 := (Finset.mem_filter.mp (hs₁ hi)).2
          have h2 := (Finset.mem_filter.mp (hs₂ hi)).2
          exact False.elim (hne (h1.symm.trans h2))
      · intro j hj
        change (∑ i ∈ Finset.univ.filter (fun i => φ i = j), x i) = 0
        refine Finset.sum_eq_zero fun i hi => hx.2.2 i (fun hif => ?_)
        have hij := (Finset.mem_filter.mp hi).2
        exact hj (hij ▸ Finset.mem_image_of_mem φ hif)
    · intro hz
      let x : Fin n₁ → ℝ := fun i => z (φ i)
      have hx_mem : x ∈ zhSimplexCarrier n₁ f := by
        refine ⟨fun i => hz.1 (φ i), ?_, ?_⟩
        · have hSum : ∑ i : Fin n₁, x i = ∑ j : Fin n₂, z j := by
            refine Fintype.sum_of_injective φ hInj x z (fun j hj => ?_) (fun _ => rfl)
            refine hz.2.2 j (fun hjf => ?_)
            rcases Finset.mem_image.mp hjf with ⟨i, _, rfl⟩
            exact hj ⟨i, rfl⟩
          exact hSum.trans hz.2.1
        · intro i hif
          exact hz.2.2 (φ i) (fun hmem => by
            rcases Finset.mem_image.mp hmem with ⟨i', hi'f, hEq⟩
            exact hif (hInj hEq ▸ hi'f))
      refine ⟨x, hx_mem, ?_⟩
      ext j
      change (∑ i ∈ Finset.univ.filter (fun i => φ i = j), z (φ i)) = z j
      by_cases hex : ∃ i₀ : Fin n₁, φ i₀ = j
      · obtain ⟨i₀, rfl⟩ := hex
        have hFilt : Finset.univ.filter (fun i => φ i = φ i₀) = {i₀} := by
          ext i; simp [hInj.eq_iff]
        rw [hFilt, Finset.sum_singleton]
      · push_neg at hex
        have hFilt : Finset.univ.filter (fun i => φ i = j) = ∅ := by
          ext i; simp [hex i]
        rw [hFilt, Finset.sum_empty]
        refine (hz.2.2 j (fun hjf => ?_)).symm
        rcases Finset.mem_image.mp hjf with ⟨i, _, hi_eq⟩
        exact hex i hi_eq

  let f_plus_neg : Finset (Fin M₃.n) := f_plus_neg_ext.image φ_out
  let f_plus_pos : Finset (Fin M₃.n) := f_plus_pos_ext.image φ_out
  let f_minus : Finset (Fin M₃.n) := f_minus_col.image φ_col

  obtain ⟨hf_pn_bdry, hf_pn_sub, hPush_pn⟩ :=
    hPushFace_out f_plus_neg_ext hf_pn_ext_bdry hf_pn_ext_sub
  obtain ⟨hf_pp_bdry, hf_pp_sub, hPush_pp⟩ :=
    hPushFace_out f_plus_pos_ext hf_pp_ext_bdry hf_pp_ext_sub
  obtain ⟨hf_minus_bdry, hf_minus_sub, hPush_minus⟩ :=
    hPushFace_col f_minus_col hf_mcol_bdry hf_mcol_sub

  have hf_pn_img :
      ι₃_m '' zhSimplexCarrier M₃.n f_plus_neg =
        (ι₂_ext ∘ E_Δ) '' convexHull ℝ {U_neg₀, U_neg₁, U_neg₂} := by
    rw [← hf_pn_ext_img]
    dsimp [f_plus_neg]
    rw [← hPushSimp_eq φ_out f_plus_neg_ext hInj_φout, ← Set.image_comp]
    have hComp_eq : ι₃_m ∘ wtPushBaryLin φ_out = ι₃_ext := funext hι3_φout
    rw [hComp_eq]

  have hf_pp_img :
      ι₃_m '' zhSimplexCarrier M₃.n f_plus_pos =
        (ι₂_ext ∘ E_Δ) '' convexHull ℝ {U_pos₀, U_pos₁, U_pos₂} := by
    rw [← hf_pp_ext_img]
    dsimp [f_plus_pos]
    rw [← hPushSimp_eq φ_out f_plus_pos_ext hInj_φout, ← Set.image_comp]
    have hComp_eq : ι₃_m ∘ wtPushBaryLin φ_out = ι₃_ext := funext hι3_φout
    rw [hComp_eq]

  have hf_minus_img :
      ι₃_m '' zhSimplexCarrier M₃.n f_minus =
        zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
          {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} := by
    rw [← hf_mcol_img]
    dsimp [f_minus]
    rw [← hPushSimp_eq φ_col f_minus_col hInj_φcol, ← Set.image_comp]
    have hComp_eq : ι₃_m ∘ wtPushBaryLin φ_col = ι_col := funext hι3_φcol
    rw [hComp_eq]

  obtain ⟨A_fn_ext, hA_fn_ext⟩ := hA_fn_ext_ex
  have hA_fn_ex :
      ∃ A_fn : R3 →ᵃ[ℝ] (Fin M₃.n → ℝ),
        ∀ u ∈ convexHull ℝ {U_neg₀, U_neg₁, U_neg₂},
          A_fn u ∈ zhSimplexCarrier M₃.n f_plus_neg ∧
          ι₃_m (A_fn u) = ι₂_ext (E_Δ u) := by
    refine ⟨(wtPushBaryLin φ_out).toAffineMap.comp A_fn_ext, fun u hu => ?_⟩
    obtain ⟨h1, h2⟩ := hA_fn_ext u hu
    exact ⟨hPush_pn (A_fn_ext u) h1, (hι3_φout (A_fn_ext u)).trans h2⟩

  obtain ⟨A_fp_ext, hA_fp_ext⟩ := hA_fp_ext_ex
  have hA_fp_ex :
      ∃ A_fp : R3 →ᵃ[ℝ] (Fin M₃.n → ℝ),
        ∀ u ∈ convexHull ℝ {U_pos₀, U_pos₁, U_pos₂},
          A_fp u ∈ zhSimplexCarrier M₃.n f_plus_pos ∧
          ι₃_m (A_fp u) = ι₂_ext (E_Δ u) := by
    refine ⟨(wtPushBaryLin φ_out).toAffineMap.comp A_fp_ext, fun u hu => ?_⟩
    obtain ⟨h1, h2⟩ := hA_fp_ext u hu
    exact ⟨hPush_pp (A_fp_ext u) h1, (hι3_φout (A_fp_ext u)).trans h2⟩

  obtain ⟨A_m_col, hA_m_col⟩ := hAm_col
  have hAm3_ex :
      ∃ A_m₃ : R3 →ᵃ[ℝ] (Fin M₃.n → ℝ),
        ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
          A_m₃ u ∈ zhSimplexCarrier M₃.n f_minus ∧
          ι₃_m (A_m₃ u) = zhStdTetEmbed W₁₁.n t₀ u := by
    refine ⟨(wtPushBaryLin φ_col).toAffineMap.comp A_m_col, fun u hu => ?_⟩
    obtain ⟨h1, h2⟩ := hA_m_col u hu
    exact ⟨hPush_minus (A_m_col u) h1, (hι3_φcol (A_m_col u)).trans h2⟩

  exact ⟨E_Δ, f_band_raw, M₃, ι₃_m, S_bdry₃, B_in₃,
    f_plus_neg, f_plus_pos, f_minus,
    U_neg₀, U_neg₁, U_neg₂, U_pos₀, U_pos₁, U_pos₂,
    hEΔ_cont, hEΔ_inj, hEΔ_sub, hEΔ_bdry, hEΔ_rim, hValidBand,
    hMan_M3, hPre_M3, hInj_ι3, hComp_Xskel, hDisj_Xskel_38, hDisj_M3_14, hUnion_B3,
    hCl_Sbdry3, hCl_Bin3, hDisj_S3Bin3, hBdry_M3, hImg_Bin3, hInter_XskelB3, hImg_Sbdry3_split,
    hf_pn_bdry, hf_pn_sub, hU_neg_mem, hU_neg_det, hf_pn_img, hA_fn_ex,
    hf_pp_bdry, hf_pp_sub, hU_pos_mem, hU_pos_det, hf_pp_img, hA_fp_ex,
    hf_minus_bdry, hf_minus_sub, hf_minus_img, hAm3_ex⟩


theorem punctured_torus_complement_schoenflies_ball_lift : ∀ (N : ℕ)
      (W_carr X_skel B₃ S_bdry : Set (Fin N → ℝ))
      (g_skel : (Fin N → ℝ) → Torus3)
      (g_skel_inv : Torus3 → (Fin N → ℝ))
      (Φ₁₁' : (Fin N → ℝ) → Torus3)
      (Φ₁₁'_inv : Torus3 → (Fin N → ℝ)),
      let P_ext := (Set.univ : Set Torus3) \ (torus3Proj '' openCube3 (1 / 8))
      IsCompact X_skel →
      IsCompact B₃ →
      IsPreconnected B₃ →
      X_skel ∪ B₃ = W_carr →
      X_skel ∩ B₃ = S_bdry →
      ContinuousOn g_skel X_skel →
      ContinuousOn g_skel_inv P_ext →
      Set.MapsTo g_skel X_skel P_ext →
      Set.MapsTo g_skel_inv P_ext X_skel →
      (∀ w ∈ X_skel, g_skel_inv (g_skel w) = w) →
      (∀ q ∈ P_ext, g_skel (g_skel_inv q) = q) →
      g_skel '' S_bdry = torus3Proj '' (closedCube3 (1 / 8) \ openCube3 (1 / 8)) →
      ContinuousOn Φ₁₁' W_carr →
      Continuous Φ₁₁'_inv →
      Set.MapsTo Φ₁₁'_inv Set.univ W_carr →
      (∀ w ∈ W_carr, Φ₁₁'_inv (Φ₁₁' w) = w) →
      (∀ p : Torus3, Φ₁₁' (Φ₁₁'_inv p) = p) →
      BrownSchoenflies3DProp →
      ∃ Φ_til_B3 : (Fin N → ℝ) → R3,
        ContinuousOn Φ_til_B3 B₃ ∧
        ∀ w ∈ B₃, torus3Proj (Φ_til_B3 w) = Φ₁₁' w :=
by
  classical
  intro N W_carr X_skel B₃ S_bdry g_skel g_skel_inv Φ₁₁' Φ₁₁'_inv P_ext
    hComp_X hComp_B hPre_B hUnion_W hInter_S
    hCont_g hCont_ginv hMaps_g hMaps_ginv hLeft_g hRight_g hImg_S
    hCont_Φ hCont_Φinv hMaps_Φinv hLeft_Φ hRight_Φ hBrown

  let mkR3 : ℝ → ℝ → ℝ → R3 := fun x y z =>
    WithLp.toLp 2 (fun i : Fin 3 =>
      if i.val = 0 then x else if i.val = 1 then y else z)

  
  
  
  have hmk0 : ∀ a b c : ℝ, (mkR3 a b c) 0 = a := fun a b c => by simp [mkR3]
  have hmk1 : ∀ a b c : ℝ, (mkR3 a b c) 1 = b := fun a b c => by simp [mkR3]
  have hmk2 : ∀ a b c : ℝ, (mkR3 a b c) 2 = c := fun a b c => by simp [mkR3]

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_mkR3_gen : ∀ {α : Type} [TopologicalSpace α] {f₀ f₁ f₂ : α → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun a : α => mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
    intro α _ f₀ f₁ f₂ hc0 hc1 hc2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> [exact hc0; exact hc1; exact hc2]

  have hCont_r : Continuous srbCubeNorm := by
    unfold srbCubeNorm
    exact (hCont_coord 0).abs.max ((hCont_coord 1).abs.max (hCont_coord 2).abs)

  have hr_nonneg : ∀ x : R3, 0 ≤ srbCubeNorm x :=
    fun x => le_trans (abs_nonneg (x 0)) (le_max_left _ _)

  have hr_coord_le : ∀ (x : R3) (i : Fin 3), |x i| ≤ srbCubeNorm x := by
    intro x i
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)

  have hClosedCube_iff : ∀ (B : ℝ) (x : R3), x ∈ closedCube3 B ↔ srbCubeNorm x ≤ B := by
    intro B x
    constructor
    · intro hx; exact max_le (hx 0) (max_le (hx 1) (hx 2))
    · intro h i; exact le_trans (hr_coord_le x i) h

  have hOpenCube_iff : ∀ (B : ℝ) (x : R3), x ∈ openCube3 B ↔ srbCubeNorm x < B := by
    intro B x
    constructor
    · intro hx; exact max_lt (hx 0) (max_lt (hx 1) (hx 2))
    · intro h i; exact lt_of_le_of_lt (hr_coord_le x i) h

  have hShell_iff : ∀ (a b : ℝ) (x : R3),
      x ∈ closedCube3 b \ openCube3 a ↔ a ≤ srbCubeNorm x ∧ srbCubeNorm x ≤ b := by
    intro a b x
    rw [Set.mem_sdiff, hClosedCube_iff, hOpenCube_iff, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

  have hOpenShell_iff : ∀ (a b : ℝ) (x : R3),
      x ∈ openCube3 b \ closedCube3 a ↔ a < srbCubeNorm x ∧ srbCubeNorm x < b := by
    intro a b x
    rw [Set.mem_sdiff, hOpenCube_iff, hClosedCube_iff, not_le]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

  have hSphere_iff : ∀ (a : ℝ) (x : R3),
      x ∈ closedCube3 a \ openCube3 a ↔ srbCubeNorm x = a := by
    intro a x
    rw [hShell_iff]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨le_of_eq h.symm, le_of_eq h⟩⟩

  have hr_smul : ∀ (c : ℝ) (x : R3), 0 ≤ c → srbCubeNorm (c • x) = c * srbCubeNorm x := by
    intro c x hc
    unfold srbCubeNorm
    have h0 : |(c • x) 0| = c * |x 0| := by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    have h1 : |(c • x) 1| = c * |x 1| := by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    have h2 : |(c • x) 2| = c * |x 2| := by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    rw [h0, h1, h2, ← mul_max_of_nonneg _ _ hc, ← mul_max_of_nonneg _ _ hc]

  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = {x : R3 | srbCubeNorm x < B} := by
      ext x; exact hOpenCube_iff B x
    rw [hEq]
    exact isOpen_lt hCont_r continuous_const

  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = {x : R3 | srbCubeNorm x ≤ B} := by
      ext x; exact hClosedCube_iff B x
    rw [hEq]
    exact isClosed_le hCont_r continuous_const

  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right B 0
    have hBM : B ≤ M := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
      intro i
      have hi : |x i| ≤ M := le_trans (hx i) hBM
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnn := norm_nonneg x
    nlinarith

  have hBoxConv : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ),
      Convex ℝ {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂} := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
    rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
    rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
    simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc a₀ = (α + β) * a₀ := by rw [hαβ, one_mul]
        _ ≤ α * x 0 + β * y 0 := by nlinarith
    · calc α * x 0 + β * y 0 ≤ (α + β) * b₀ := by nlinarith
        _ = b₀ := by rw [hαβ, one_mul]
    · calc a₁ = (α + β) * a₁ := by rw [hαβ, one_mul]
        _ ≤ α * x 1 + β * y 1 := by nlinarith
    · calc α * x 1 + β * y 1 ≤ (α + β) * b₁ := by nlinarith
        _ = b₁ := by rw [hαβ, one_mul]
    · calc a₂ = (α + β) * a₂ := by rw [hαβ, one_mul]
        _ ≤ α * x 2 + β * y 2 := by nlinarith
    · calc α * x 2 + β * y 2 ≤ (α + β) * b₂ := by nlinarith
        _ = b₂ := by rw [hαβ, one_mul]

  let S₁ : Set R3 := closedCube3 1 \ openCube3 1
  have hPre_S1 : IsPreconnected S₁ := by
    let F0p : Set R3 := {x | (1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 1}
    let F1p : Set R3 := {x | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ (1 : ℝ) ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 1}
    let F2p : Set R3 := {x | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ (1 : ℝ) ≤ x 2 ∧ x 2 ≤ 1}
    let F0n : Set R3 := {x | -1 ≤ x 0 ∧ x 0 ≤ (-1 : ℝ) ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 1}
    let F1n : Set R3 := {x | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ (-1 : ℝ) ∧ -1 ≤ x 2 ∧ x 2 ≤ 1}
    let F2n : Set R3 := {x | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ (-1 : ℝ)}
    have hp01 : IsPreconnected (F0p ∪ F1p) :=
      (hBoxConv _ _ _ _ _ _).isPreconnected.union (mkR3 1 1 1)
        (by simp [F0p, hmk0, hmk1, hmk2]) (by simp [F1p, hmk0, hmk1, hmk2])
        (hBoxConv _ _ _ _ _ _).isPreconnected
    have hp_pos : IsPreconnected ((F0p ∪ F1p) ∪ F2p) :=
      hp01.union (mkR3 1 1 1)
        (Or.inl (by simp [F0p, hmk0, hmk1, hmk2])) (by simp [F2p, hmk0, hmk1, hmk2])
        (hBoxConv _ _ _ _ _ _).isPreconnected
    have hn01 : IsPreconnected (F0n ∪ F1n) :=
      (hBoxConv _ _ _ _ _ _).isPreconnected.union (mkR3 (-1) (-1) (-1))
        (by simp [F0n, hmk0, hmk1, hmk2]) (by simp [F1n, hmk0, hmk1, hmk2])
        (hBoxConv _ _ _ _ _ _).isPreconnected
    have hp_neg : IsPreconnected ((F0n ∪ F1n) ∪ F2n) :=
      hn01.union (mkR3 (-1) (-1) (-1))
        (Or.inl (by simp [F0n, hmk0, hmk1, hmk2])) (by simp [F2n, hmk0, hmk1, hmk2])
        (hBoxConv _ _ _ _ _ _).isPreconnected
    have hp_all : IsPreconnected (((F0p ∪ F1p) ∪ F2p) ∪ ((F0n ∪ F1n) ∪ F2n)) :=
      hp_pos.union (mkR3 1 (-1) 1)
        (Or.inl (Or.inl (by simp [F0p, hmk0, hmk1, hmk2])))
        (Or.inl (Or.inr (by simp [F1n, hmk0, hmk1, hmk2])))
        hp_neg
    have hEqS1 : S₁ = (((F0p ∪ F1p) ∪ F2p) ∪ ((F0n ∪ F1n) ∪ F2n)) := by
      ext x
      rw [show x ∈ S₁ ↔ srbCubeNorm x = 1 from hSphere_iff 1 x]
      simp only [F0p, F1p, F2p, F0n, F1n, F2n, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · intro hr
        have h0 := abs_le.mp (hr ▸ hr_coord_le x 0)
        have h1 := abs_le.mp (hr ▸ hr_coord_le x 1)
        have h2 := abs_le.mp (hr ▸ hr_coord_le x 2)
        have hmax : max (|x 0|) (max (|x 1|) (|x 2|)) = 1 := hr
        rcases max_choice (|x 0|) (max (|x 1|) (|x 2|)) with hm0 | hm12
        · rw [hm0] at hmax
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hmax with hx0 | hx0
          · exact Or.inl (Or.inl (Or.inl ⟨by linarith, by linarith, h1.1, h1.2, h2.1, h2.2⟩))
          · exact Or.inr (Or.inl (Or.inl ⟨by linarith, by linarith, h1.1, h1.2, h2.1, h2.2⟩))
        · rw [hm12] at hmax
          rcases max_choice (|x 1|) (|x 2|) with hm1 | hm2
          · rw [hm1] at hmax
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hmax with hx1 | hx1
            · exact Or.inl (Or.inl (Or.inr ⟨h0.1, h0.2, by linarith, by linarith, h2.1, h2.2⟩))
            · exact Or.inr (Or.inl (Or.inr ⟨h0.1, h0.2, by linarith, by linarith, h2.1, h2.2⟩))
          · rw [hm2] at hmax
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hmax with hx2 | hx2
            · exact Or.inl (Or.inr ⟨h0.1, h0.2, h1.1, h1.2, by linarith, by linarith⟩)
            · exact Or.inr (Or.inr ⟨h0.1, h0.2, h1.1, h1.2, by linarith, by linarith⟩)
      · intro h
        have hle : srbCubeNorm x ≤ 1 ∧ 1 ≤ srbCubeNorm x := by
          rcases h with ((hF | hF) | hF) | ((hF | hF) | hF) <;>
          rcases hF with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          · exact ⟨max_le (abs_le.mpr ⟨by linarith, h0b⟩)
                (max_le (abs_le.mpr ⟨h1a, h1b⟩) (abs_le.mpr ⟨h2a, h2b⟩)),
              le_trans (by linarith [le_abs_self (x 0)]) (hr_coord_le x 0)⟩
          · exact ⟨max_le (abs_le.mpr ⟨h0a, h0b⟩)
                (max_le (abs_le.mpr ⟨by linarith, h1b⟩) (abs_le.mpr ⟨h2a, h2b⟩)),
              le_trans (by linarith [le_abs_self (x 1)]) (hr_coord_le x 1)⟩
          · exact ⟨max_le (abs_le.mpr ⟨h0a, h0b⟩)
                (max_le (abs_le.mpr ⟨h1a, h1b⟩) (abs_le.mpr ⟨by linarith, h2b⟩)),
              le_trans (by linarith [le_abs_self (x 2)]) (hr_coord_le x 2)⟩
          · exact ⟨max_le (abs_le.mpr ⟨h0a, by linarith⟩)
                (max_le (abs_le.mpr ⟨h1a, h1b⟩) (abs_le.mpr ⟨h2a, h2b⟩)),
              le_trans (by linarith [neg_le_abs (x 0)]) (hr_coord_le x 0)⟩
          · exact ⟨max_le (abs_le.mpr ⟨h0a, h0b⟩)
                (max_le (abs_le.mpr ⟨h1a, by linarith⟩) (abs_le.mpr ⟨h2a, h2b⟩)),
              le_trans (by linarith [neg_le_abs (x 1)]) (hr_coord_le x 1)⟩
          · exact ⟨max_le (abs_le.mpr ⟨h0a, h0b⟩)
                (max_le (abs_le.mpr ⟨h1a, h1b⟩) (abs_le.mpr ⟨h2a, by linarith⟩)),
              le_trans (by linarith [neg_le_abs (x 2)]) (hr_coord_le x 2)⟩
        exact le_antisymm hle.1 hle.2
    rw [hEqS1]
    exact hp_all

  have hPreShell : ∀ (I : Set ℝ), IsPreconnected I → (∀ t ∈ I, 0 < t) →
      IsPreconnected {x : R3 | srbCubeNorm x ∈ I} := by
    intro I hPreI hPosI
    have hEq : {x : R3 | srbCubeNorm x ∈ I} =
        (fun p : R3 × ℝ => p.2 • p.1) '' (S₁ ×ˢ I) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_prod]
      constructor
      · intro hx
        have hr_pos : 0 < srbCubeNorm x := hPosI _ hx
        have hr_ne : srbCubeNorm x ≠ 0 := ne_of_gt hr_pos
        refine ⟨((srbCubeNorm x)⁻¹ • x, srbCubeNorm x), ⟨?_, hx⟩, ?_⟩
        · rw [show (srbCubeNorm x)⁻¹ • x ∈ S₁ ↔ srbCubeNorm ((srbCubeNorm x)⁻¹ • x) = 1 from
            hSphere_iff 1 _]
          rw [hr_smul _ _ (inv_nonneg.mpr (le_of_lt hr_pos)), inv_mul_cancel₀ hr_ne]
        · exact smul_inv_smul₀ hr_ne x
      · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
        have hu1 : srbCubeNorm u = 1 := (hSphere_iff 1 u).mp hu
        rw [hr_smul t u (le_of_lt (hPosI t ht)), hu1, mul_one]
        exact ht
    rw [hEq]
    exact (hPre_S1.prod hPreI).image _ (continuous_snd.smul continuous_fst).continuousOn

  have hInvCompact : ∀ {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
      [T2Space β] (x_def : α) (K : Set α) (f : α → β),
      IsCompact K → ContinuousOn f K → Set.InjOn f K →
      ∃ g : β → α,
        ContinuousOn g (f '' K) ∧
        Set.MapsTo g (f '' K) K ∧
        (∀ x ∈ K, g (f x) = x) ∧
        (∀ y ∈ f '' K, f (g y) = y) := by
    intro α β _ _ _ x_def K f hCompK hContf hInjf
    have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hCompK
    let eK : ↥K ≃ ↥(f '' K) :=
      Equiv.ofBijective
        (fun x => ⟨f x.1, Set.mem_image_of_mem f x.2⟩)
        ⟨fun x₁ x₂ h => Subtype.ext (hInjf x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
         fun ⟨y, x, hx, hxy⟩ => ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
    have hCont_eK : Continuous ⇑eK := by
      have hRestr : Continuous (K.domRestrict f) :=
        continuousOn_iff_continuous_domRestrict.mp hContf
      exact hRestr.subtype_mk (fun x => Set.mem_image_of_mem f x.2)
    have hCont_symm : Continuous ⇑eK.symm :=
      hCont_eK.continuous_symm_of_equiv_compact_to_t2
    let g : β → α := fun y => if hy : y ∈ f '' K then (eK.symm ⟨y, hy⟩).1 else x_def
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : (f '' K).domRestrict g = fun y : ↥(f '' K) => (eK.symm y).1 := by
        funext ⟨y, hy⟩; dsimp [g]; exact dif_pos hy
      rw [hEq]
      exact continuous_subtype_val.comp hCont_symm
    · intro y hy; dsimp [g]; rw [dif_pos hy]; exact (eK.symm ⟨y, hy⟩).2
    · intro x hx
      have hy : f x ∈ f '' K := Set.mem_image_of_mem f hx
      dsimp [g]; rw [dif_pos hy]
      exact congrArg Subtype.val (eK.symm_apply_apply ⟨x, hx⟩)
    · intro y hy
      dsimp [g]; rw [dif_pos hy]
      exact Subtype.ext_iff.mp (eK.apply_symm_apply ⟨y, hy⟩)

  have hCont_q1 : Continuous (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    continuous_quotient_mk'

  have hCont_proj : Continuous torus3Proj := by
    unfold torus3Proj
    exact (hCont_q1.comp (hCont_coord 0)).prodMk
      ((hCont_q1.comp (hCont_coord 1)).prodMk (hCont_q1.comp (hCont_coord 2)))

  have hProj_add : ∀ x y : R3, torus3Proj (x + y) = torus3Proj x + torus3Proj y := by
    intro x y
    unfold torus3Proj
    simp only [PiLp.add_apply, QuotientAddGroup.mk_add, Prod.mk_add_mk]

  have hProj_sub : ∀ x y : R3, torus3Proj (x - y) = torus3Proj x - torus3Proj y := by
    intro x y
    unfold torus3Proj
    simp only [PiLp.sub_apply, QuotientAddGroup.mk_sub, Prod.mk_sub_mk]

  have hq1_int : ∀ k : ℤ, (QuotientAddGroup.mk (k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    intro k
    have h1 : (k : ℝ) = k • (1 : ℝ) := by simp [zsmul_eq_mul]
    rw [h1]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, rfl⟩

  have hProj_int : ∀ k₀ k₁ k₂ : ℤ, torus3Proj (mkR3 (k₀ : ℝ) (k₁ : ℝ) (k₂ : ℝ)) = 0 := by
    intro k₀ k₁ k₂
    unfold torus3Proj
    rw [hmk0, hmk1, hmk2, hq1_int, hq1_int, hq1_int]
    rfl

  have hOpenMap_proj : IsOpenMap torus3Proj := by
    let fin3ToProd : (Fin 3 → ℝ) ≃ₜ ℝ × ℝ × ℝ :=
      { toFun := fun f => (f 0, f 1, f 2)
        invFun := fun p => ![p.1, p.2.1, p.2.2]
        left_inv := fun f => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨a, b, c⟩ => rfl
        continuous_toFun := (continuous_apply 0).prodMk
          ((continuous_apply 1).prodMk (continuous_apply 2))
        continuous_invFun := continuous_pi fun i => by
          fin_cases i
          · exact continuous_fst
          · exact continuous_fst.comp continuous_snd
          · exact continuous_snd.comp continuous_snd }
    have hOpen_q1 : IsOpenMap (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
      QuotientAddGroup.isOpenMap_coe
    have hOpen_q3 : IsOpenMap (Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))
        (Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))
                  (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)))) :=
      hOpen_q1.prodMap (hOpen_q1.prodMap hOpen_q1)
    have hEq : torus3Proj =
        (Prod.map QuotientAddGroup.mk (Prod.map QuotientAddGroup.mk QuotientAddGroup.mk)) ∘
        fin3ToProd ∘ (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)) := by
      funext x; rfl
    rw [hEq]
    exact hOpen_q3.comp (fin3ToProd.isOpenMap.comp (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isOpenMap)

  have hInj_proj_1164 : Set.InjOn torus3Proj (closedCube3 (11 / 64)) := by
    intro x hx y hy hEq
    have hCoord : ∀ i : Fin 3,
        (QuotientAddGroup.mk (x i) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (y i) →
        x i = y i := by
      intro i hi
      have hsub : (QuotientAddGroup.mk (x i - y i) : AddCircle (1 : ℝ)) = 0 := by
        rw [QuotientAddGroup.mk_sub, hi, sub_self]
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hsub
      have hk' : (k : ℝ) = x i - y i := by simpa [zsmul_eq_mul] using hk
      have hxi := abs_le.mp (hx i)
      have hyi := abs_le.mp (hy i)
      have hlo : (-1 : ℝ) < (k : ℝ) := by linarith
      have hhi : (k : ℝ) < (1 : ℝ) := by linarith
      have hk_lo : (-1 : ℤ) < k := by exact_mod_cast hlo
      have hk_hi : k < (1 : ℤ) := by exact_mod_cast hhi
      have hk0 : k = 0 := by omega
      rw [hk0, Int.cast_zero] at hk'
      linarith
    ext i
    fin_cases i
    · exact hCoord 0 (congrArg Prod.fst hEq)
    · exact hCoord 1 (congrArg (fun p => p.2.1) hEq)
    · exact hCoord 2 (congrArg (fun p => p.2.2) hEq)

  
  
  
  let C54 : Set R3 := closedCube3 (5 / 4) \ openCube3 (3 / 4)
  let O54 : Set R3 := openCube3 (5 / 4) \ closedCube3 (3 / 4)
  let C_small : Set R3 := closedCube3 (11 / 64) \ openCube3 (9 / 64)
  let O_small : Set R3 := openCube3 (11 / 64) \ closedCube3 (9 / 64)

  have hSub_XW : X_skel ⊆ W_carr := fun w hw => hUnion_W ▸ Or.inl hw
  have hSub_BW : B₃ ⊆ W_carr := fun w hw => hUnion_W ▸ Or.inr hw

  let K_X : Set Torus3 := Φ₁₁' '' X_skel
  let K_B : Set Torus3 := Φ₁₁' '' B₃
  let ψ_ext : Torus3 → Torus3 := fun q => Φ₁₁' (g_skel_inv q)
  let ψ_ext_inv : Torus3 → Torus3 := fun p => g_skel (Φ₁₁'_inv p)

  have hUnion_KB : K_X ∪ K_B = Set.univ := by
    ext p
    simp only [K_X, K_B, ← Set.image_union, hUnion_W, Set.mem_univ, iff_true]
    exact ⟨Φ₁₁'_inv p, hMaps_Φinv (Set.mem_univ p), hRight_Φ p⟩

  have hComp_KX : IsCompact K_X := hComp_X.image_of_continuousOn (hCont_Φ.mono hSub_XW)
  have hComp_KB : IsCompact K_B := hComp_B.image_of_continuousOn (hCont_Φ.mono hSub_BW)
  have hPre_KB : IsPreconnected K_B := hPre_B.image Φ₁₁' (hCont_Φ.mono hSub_BW)
  have hComp_Pext : IsCompact P_ext := by
    have hEqP : P_ext = g_skel '' X_skel := by
      ext q
      constructor
      · intro hq; exact ⟨g_skel_inv q, hMaps_ginv hq, hRight_g q hq⟩
      · rintro ⟨w, hw, rfl⟩; exact hMaps_g hw
    rw [hEqP]
    exact hComp_X.image_of_continuousOn hCont_g

  have hMaps_Φinv_KX : Set.MapsTo Φ₁₁'_inv K_X X_skel := by
    rintro p ⟨w, hw, rfl⟩
    rw [hLeft_Φ w (hSub_XW hw)]
    exact hw

  have hCont_ψext : ContinuousOn ψ_ext P_ext :=
    hCont_Φ.comp hCont_ginv (fun q hq => hSub_XW (hMaps_ginv hq))
  have hCont_ψinv : ContinuousOn ψ_ext_inv K_X :=
    hCont_g.comp hCont_Φinv.continuousOn hMaps_Φinv_KX
  have hMaps_ψext : Set.MapsTo ψ_ext P_ext K_X :=
    fun q hq => Set.mem_image_of_mem Φ₁₁' (hMaps_ginv hq)
  have hMaps_ψinv : Set.MapsTo ψ_ext_inv K_X P_ext :=
    fun p hp => hMaps_g (hMaps_Φinv_KX hp)
  have hLeft_ψext : ∀ q ∈ P_ext, ψ_ext_inv (ψ_ext q) = q := by
    intro q hq
    dsimp [ψ_ext, ψ_ext_inv]
    rw [hLeft_Φ _ (hSub_XW (hMaps_ginv hq)), hRight_g q hq]
  have hRight_ψext : ∀ p ∈ K_X, ψ_ext (ψ_ext_inv p) = p := by
    intro p hp
    dsimp [ψ_ext, ψ_ext_inv]
    rw [hLeft_g _ (hMaps_Φinv_KX hp), hRight_Φ p]

  let ρ_bic : R3 → R3 := fun x => ((3 / 32 : ℝ) / srbCubeNorm x + 1 / 16) • x
  let ρ_bic_inv : R3 → R3 := fun y => (16 - (3 / 2 : ℝ) / srbCubeNorm y) • y

  have hCont_ρbic : ContinuousOn ρ_bic C54 := by
    have hc : ContinuousOn (fun x : R3 => (3 / 32 : ℝ) / srbCubeNorm x + 1 / 16) C54 := by
      refine ContinuousOn.add (continuousOn_const.div hCont_r.continuousOn ?_) continuousOn_const
      intro x hx
      have hx' := (hShell_iff (3 / 4) (5 / 4) x).mp hx
      linarith
    exact hc.smul continuousOn_id

  have hρbic_norm : ∀ x : R3, 0 < srbCubeNorm x →
      srbCubeNorm (ρ_bic x) = 3 / 32 + srbCubeNorm x / 16 := by
    intro x hpos
    have hc : 0 ≤ (3 / 32 : ℝ) / srbCubeNorm x + 1 / 16 :=
      add_nonneg (div_nonneg (by norm_num) (le_of_lt hpos)) (by norm_num)
    dsimp [ρ_bic]
    rw [hr_smul _ _ hc]
    have hne : srbCubeNorm x ≠ 0 := ne_of_gt hpos
    calc ((3 / 32 : ℝ) / srbCubeNorm x + 1 / 16) * srbCubeNorm x
        = (3 / 32 : ℝ) / srbCubeNorm x * srbCubeNorm x + srbCubeNorm x / 16 := by ring
      _ = 3 / 32 + srbCubeNorm x / 16 := by rw [div_mul_cancel₀ _ hne]

  have hMaps_ρbic : Set.MapsTo ρ_bic C54 C_small := by
    intro x hx
    have hx' := (hShell_iff (3 / 4) (5 / 4) x).mp hx
    rw [show ρ_bic x ∈ C_small ↔ 9 / 64 ≤ srbCubeNorm (ρ_bic x) ∧ srbCubeNorm (ρ_bic x) ≤ 11 / 64
      from hShell_iff (9 / 64) (11 / 64) (ρ_bic x)]
    rw [hρbic_norm x (by linarith)]
    exact ⟨by linarith, by linarith⟩

  have hLeft_ρbic : ∀ x ∈ C54, ρ_bic_inv (ρ_bic x) = x := by
    intro x hx
    have hx' := (hShell_iff (3 / 4) (5 / 4) x).mp hx
    have hpos : 0 < srbCubeNorm x := by linarith
    have hne : srbCubeNorm x ≠ 0 := ne_of_gt hpos
    have hr' := hρbic_norm x hpos
    dsimp [ρ_bic_inv]
    rw [hr']
    dsimp [ρ_bic]
    rw [smul_smul]
    have hmul : (16 - (3 / 2 : ℝ) / (3 / 32 + srbCubeNorm x / 16)) *
        ((3 / 32 : ℝ) / srbCubeNorm x + 1 / 16) = 1 := by
      have hd : (3 / 32 : ℝ) + srbCubeNorm x / 16 ≠ 0 := by linarith
      have hA : srbCubeNorm x * ((3 / 32 : ℝ) / srbCubeNorm x + 1 / 16) =
          3 / 32 + srbCubeNorm x / 16 := by
        calc srbCubeNorm x * ((3 / 32 : ℝ) / srbCubeNorm x + 1 / 16)
            = srbCubeNorm x * ((3 / 32 : ℝ) / srbCubeNorm x) + srbCubeNorm x / 16 := by ring
          _ = 3 / 32 + srbCubeNorm x / 16 := by rw [mul_div_cancel₀ _ hne]
      have hB : (3 / 32 + srbCubeNorm x / 16) *
          (16 - (3 / 2 : ℝ) / (3 / 32 + srbCubeNorm x / 16)) = srbCubeNorm x := by
        calc (3 / 32 + srbCubeNorm x / 16) * (16 - (3 / 2 : ℝ) / (3 / 32 + srbCubeNorm x / 16))
            = 16 * (3 / 32 + srbCubeNorm x / 16) -
              (3 / 32 + srbCubeNorm x / 16) * ((3 / 2 : ℝ) / (3 / 32 + srbCubeNorm x / 16)) := by ring
          _ = 16 * (3 / 32 + srbCubeNorm x / 16) - 3 / 2 := by rw [mul_div_cancel₀ _ hd]
          _ = srbCubeNorm x := by ring
      apply mul_left_cancel₀ (mul_ne_zero hd hne)
      calc ((3 / 32 + srbCubeNorm x / 16) * srbCubeNorm x) *
            ((16 - (3 / 2 : ℝ) / (3 / 32 + srbCubeNorm x / 16)) *
              ((3 / 32 : ℝ) / srbCubeNorm x + 1 / 16))
          = ((3 / 32 + srbCubeNorm x / 16) * (16 - (3 / 2 : ℝ) / (3 / 32 + srbCubeNorm x / 16))) *
            (srbCubeNorm x * ((3 / 32 : ℝ) / srbCubeNorm x + 1 / 16)) := by ring
        _ = srbCubeNorm x * (3 / 32 + srbCubeNorm x / 16) := by rw [hB, hA]
        _ = ((3 / 32 + srbCubeNorm x / 16) * srbCubeNorm x) * 1 := by ring
    rw [hmul, one_smul]

  have hImg_ρbic_O54 : ρ_bic '' O54 = O_small := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' := (hOpenShell_iff (3 / 4) (5 / 4) x).mp hx
      rw [show ρ_bic x ∈ O_small ↔ 9 / 64 < srbCubeNorm (ρ_bic x) ∧ srbCubeNorm (ρ_bic x) < 11 / 64
        from hOpenShell_iff (9 / 64) (11 / 64) (ρ_bic x)]
      rw [hρbic_norm x (by linarith)]
      exact ⟨by linarith, by linarith⟩
    · intro hy
      have hy' := (hOpenShell_iff (9 / 64) (11 / 64) y).mp hy
      let x := ρ_bic_inv y
      have hry_pos : 0 < srbCubeNorm y := by linarith
      have hry_ne : srbCubeNorm y ≠ 0 := ne_of_gt hry_pos
      have hc : 0 ≤ 16 - (3 / 2 : ℝ) / srbCubeNorm y := by
        have hdiv : (3 / 2 : ℝ) / srbCubeNorm y ≤ 16 := by
          rw [div_le_iff₀ hry_pos]; linarith
        linarith
      have hrx : srbCubeNorm x = 16 * srbCubeNorm y - 3 / 2 := by
        dsimp [x, ρ_bic_inv]
        rw [hr_smul _ _ hc]
        calc (16 - (3 / 2 : ℝ) / srbCubeNorm y) * srbCubeNorm y
            = 16 * srbCubeNorm y - (3 / 2 : ℝ) / srbCubeNorm y * srbCubeNorm y := by ring
          _ = 16 * srbCubeNorm y - 3 / 2 := by rw [div_mul_cancel₀ _ hry_ne]
      have hx_O54 : x ∈ O54 := by
        rw [show x ∈ O54 ↔ 3 / 4 < srbCubeNorm x ∧ srbCubeNorm x < 5 / 4 from
          hOpenShell_iff (3 / 4) (5 / 4) x]
        rw [hrx]
        exact ⟨by linarith, by linarith⟩
      refine ⟨x, hx_O54, ?_⟩
      dsimp [x, ρ_bic, ρ_bic_inv]
      rw [hrx, smul_smul]
      have hd : 16 * srbCubeNorm y - 3 / 2 ≠ 0 := by linarith
      have hmul : ((3 / 32 : ℝ) / (16 * srbCubeNorm y - 3 / 2) + 1 / 16) *
          (16 - (3 / 2 : ℝ) / srbCubeNorm y) = 1 := by
        have hA : (16 * srbCubeNorm y - 3 / 2) *
            ((3 / 32 : ℝ) / (16 * srbCubeNorm y - 3 / 2) + 1 / 16) = srbCubeNorm y := by
          calc (16 * srbCubeNorm y - 3 / 2) *
                ((3 / 32 : ℝ) / (16 * srbCubeNorm y - 3 / 2) + 1 / 16)
              = (16 * srbCubeNorm y - 3 / 2) * ((3 / 32 : ℝ) / (16 * srbCubeNorm y - 3 / 2)) +
                (16 * srbCubeNorm y - 3 / 2) / 16 := by ring
            _ = 3 / 32 + (16 * srbCubeNorm y - 3 / 2) / 16 := by rw [mul_div_cancel₀ _ hd]
            _ = srbCubeNorm y := by ring
        have hB : srbCubeNorm y * (16 - (3 / 2 : ℝ) / srbCubeNorm y) =
            16 * srbCubeNorm y - 3 / 2 := by
          calc srbCubeNorm y * (16 - (3 / 2 : ℝ) / srbCubeNorm y)
              = 16 * srbCubeNorm y - srbCubeNorm y * ((3 / 2 : ℝ) / srbCubeNorm y) := by ring
            _ = 16 * srbCubeNorm y - 3 / 2 := by rw [mul_div_cancel₀ _ hry_ne]
        apply mul_left_cancel₀ (mul_ne_zero hd hry_ne)
        calc ((16 * srbCubeNorm y - 3 / 2) * srbCubeNorm y) *
              (((3 / 32 : ℝ) / (16 * srbCubeNorm y - 3 / 2) + 1 / 16) *
                (16 - (3 / 2 : ℝ) / srbCubeNorm y))
            = ((16 * srbCubeNorm y - 3 / 2) *
                ((3 / 32 : ℝ) / (16 * srbCubeNorm y - 3 / 2) + 1 / 16)) *
              (srbCubeNorm y * (16 - (3 / 2 : ℝ) / srbCubeNorm y)) := by ring
          _ = srbCubeNorm y * (16 * srbCubeNorm y - 3 / 2) := by rw [hA, hB]
          _ = ((16 * srbCubeNorm y - 3 / 2) * srbCubeNorm y) * 1 := by ring
      rw [hmul, one_smul]

  have hImg_ρbic_S1 : ρ_bic '' S₁ = closedCube3 (5 / 32) \ openCube3 (5 / 32) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hrx : srbCubeNorm x = 1 := (hSphere_iff 1 x).mp hx
      rw [hSphere_iff (5 / 32) (ρ_bic x), hρbic_norm x (by linarith), hrx]
      norm_num
    · intro hy
      have hry : srbCubeNorm y = 5 / 32 := (hSphere_iff (5 / 32) y).mp hy
      let x := ρ_bic_inv y
      have hrx : srbCubeNorm x = 1 := by
        dsimp [x, ρ_bic_inv]
        rw [hry, hr_smul _ _ (by norm_num), hry]
        norm_num
      refine ⟨x, (hSphere_iff 1 x).mpr hrx, ?_⟩
      dsimp [x, ρ_bic, ρ_bic_inv]
      rw [hrx, hry, smul_smul]
      norm_num

  have hDisj_Csmall_18 : Disjoint (torus3Proj '' C_small) (torus3Proj '' closedCube3 (1 / 8)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    have hx11 : x ∈ closedCube3 (11 / 64) := hx.1
    have hy11 : y ∈ closedCube3 (11 / 64) := fun i => le_trans (hy i) (by norm_num)
    have hxy : x = y := hInj_proj_1164 hx11 hy11 hEq.symm
    have hrx := (hShell_iff (9 / 64) (11 / 64) x).mp hx
    have hry := (hClosedCube_iff (1 / 8) y).mp hy
    rw [hxy] at hrx
    linarith

  have hSub_Csmall_Pext : torus3Proj '' C_small ⊆ P_ext := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Set.mem_univ _, ?_⟩
    rintro ⟨y, hy, hEq⟩
    have hy_cl : y ∈ closedCube3 (1 / 8) := fun i => le_of_lt (hy i)
    exact Set.disjoint_left.mp hDisj_Csmall_18 ⟨x, hx, rfl⟩ ⟨y, hy_cl, hEq⟩

  let ψ : R3 → Torus3 := fun x => ψ_ext (torus3Proj (ρ_bic x))

  have hCont_ψ : ContinuousOn ψ C54 := by
    refine hCont_ψext.comp (hCont_proj.comp_continuousOn hCont_ρbic) ?_
    intro x hx
    exact hSub_Csmall_Pext (Set.mem_image_of_mem torus3Proj (hMaps_ρbic hx))

  have hInj_ψ : Set.InjOn ψ C54 := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hq₁ : torus3Proj (ρ_bic x₁) ∈ P_ext :=
      hSub_Csmall_Pext (Set.mem_image_of_mem torus3Proj (hMaps_ρbic hx₁))
    have hq₂ : torus3Proj (ρ_bic x₂) ∈ P_ext :=
      hSub_Csmall_Pext (Set.mem_image_of_mem torus3Proj (hMaps_ρbic hx₂))
    have hproj_eq : torus3Proj (ρ_bic x₁) = torus3Proj (ρ_bic x₂) := by
      calc torus3Proj (ρ_bic x₁) = ψ_ext_inv (ψ_ext (torus3Proj (ρ_bic x₁))) := (hLeft_ψext _ hq₁).symm
        _ = ψ_ext_inv (ψ_ext (torus3Proj (ρ_bic x₂))) := congrArg ψ_ext_inv hEq
        _ = torus3Proj (ρ_bic x₂) := hLeft_ψext _ hq₂
    have hρ_eq : ρ_bic x₁ = ρ_bic x₂ :=
      hInj_proj_1164 (hMaps_ρbic hx₁).1 (hMaps_ρbic hx₂).1 hproj_eq
    calc x₁ = ρ_bic_inv (ρ_bic x₁) := (hLeft_ρbic x₁ hx₁).symm
      _ = ρ_bic_inv (ρ_bic x₂) := congrArg ρ_bic_inv hρ_eq
      _ = x₂ := hLeft_ρbic x₂ hx₂

  have hOpen_ψO54 : IsOpen (ψ '' O54) := by
    let O_small_T : Set Torus3 := torus3Proj '' O_small
    have hOpen_Osmall : IsOpen O_small := (hOpenCube (11 / 64)).sdiff (hClosedCube (9 / 64))
    have hOpen_OT : IsOpen O_small_T := hOpenMap_proj _ hOpen_Osmall
    have hOT_sub_Csmall : O_small_T ⊆ torus3Proj '' C_small :=
      Set.image_mono (fun y hy => by
        have hy' := (hOpenShell_iff (9 / 64) (11 / 64) y).mp hy
        exact (hShell_iff (9 / 64) (11 / 64) y).mpr ⟨le_of_lt hy'.1, le_of_lt hy'.2⟩)
    have hOT_sub_Pext : O_small_T ⊆ P_ext := Set.Subset.trans hOT_sub_Csmall hSub_Csmall_Pext
    have hImgEq : ψ '' O54 = ψ_ext '' O_small_T := by
      change (ψ_ext ∘ torus3Proj ∘ ρ_bic) '' O54 = ψ_ext '' (torus3Proj '' O_small)
      rw [Set.image_comp, Set.image_comp, hImg_ρbic_O54]
    rw [hImgEq, ← isClosed_compl_iff]
    have hComplEq : (ψ_ext '' O_small_T)ᶜ = (ψ_ext '' (P_ext \ O_small_T)) ∪ K_B := by
      ext p
      simp only [Set.mem_compl_iff, Set.mem_union]
      constructor
      · intro hp_not
        have hp_univ : p ∈ K_X ∪ K_B := by rw [hUnion_KB]; exact Set.mem_univ p
        rcases hp_univ with hpX | hpB
        · left
          refine ⟨ψ_ext_inv p, ⟨hMaps_ψinv hpX, ?_⟩, hRight_ψext p hpX⟩
          intro hq_OT
          exact hp_not ⟨ψ_ext_inv p, hq_OT, hRight_ψext p hpX⟩
        · exact Or.inr hpB
      · rintro (⟨q, ⟨hqP, hq_not_OT⟩, rfl⟩ | hpB) ⟨q', hq'_OT, hEq⟩
        · have hqq' : q' = q := by
            calc q' = ψ_ext_inv (ψ_ext q') := (hLeft_ψext q' (hOT_sub_Pext hq'_OT)).symm
              _ = ψ_ext_inv (ψ_ext q) := congrArg ψ_ext_inv hEq
              _ = q := hLeft_ψext q hqP
          exact hq_not_OT (hqq' ▸ hq'_OT)
        · rcases hpB with ⟨w₁, hw₁, rfl⟩
          have hq'P : q' ∈ P_ext := hOT_sub_Pext hq'_OT
          have hw_eq : g_skel_inv q' = w₁ := by
            calc g_skel_inv q' = Φ₁₁'_inv (Φ₁₁' (g_skel_inv q')) :=
                  (hLeft_Φ _ (hSub_XW (hMaps_ginv hq'P))).symm
              _ = Φ₁₁'_inv (Φ₁₁' w₁) := congrArg Φ₁₁'_inv hEq
              _ = w₁ := hLeft_Φ w₁ (hSub_BW hw₁)
          have hw_S : w₁ ∈ S_bdry := by
            rw [← hInter_S]; exact ⟨hw_eq ▸ hMaps_ginv hq'P, hw₁⟩
          have hq'_bdry : q' ∈ torus3Proj '' (closedCube3 (1 / 8) \ openCube3 (1 / 8)) := by
            rw [← hImg_S]
            exact ⟨w₁, hw_S, hw_eq ▸ hRight_g q' hq'P⟩
          have hq'_cl18 : q' ∈ torus3Proj '' closedCube3 (1 / 8) :=
            Set.image_mono Set.sdiff_subset hq'_bdry
          exact Set.disjoint_left.mp hDisj_Csmall_18 (hOT_sub_Csmall hq'_OT) hq'_cl18
    rw [hComplEq]
    have hComp1 : IsCompact (ψ_ext '' (P_ext \ O_small_T)) :=
      (hComp_Pext.diff hOpen_OT).image_of_continuousOn (hCont_ψext.mono Set.sdiff_subset)
    exact (hComp1.union hComp_KB).isClosed

  
  
  
  have hcov : IsCoveringMap (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)

  have hComp_C54 : IsCompact C54 := (hCompactCube (5 / 4)).diff (hOpenCube (3 / 4))
  have hCl_C54 : IsClosed C54 := hComp_C54.isClosed

  let H_plus : Set R3 := {x ∈ C54 | 0 ≤ x 2}
  let H_minus : Set R3 := {x ∈ C54 | x 2 ≤ 0}
  have hCl_Hp : IsClosed H_plus := hCl_C54.inter (isClosed_le continuous_const (hCont_coord 2))
  have hCl_Hm : IsClosed H_minus := hCl_C54.inter (isClosed_le (hCont_coord 2) continuous_const)
  have hUnion_Hpm : H_plus ∪ H_minus = C54 := by
    ext x
    simp only [H_plus, H_minus, Set.mem_union, Set.mem_setOf_eq]
    exact ⟨fun h => h.elim And.left And.left,
      fun hx => (le_total 0 (x 2)).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)⟩

  let p_plus : R3 := mkR3 0 0 1
  let w_plus : ℝ × R3 → R3 := fun tx =>
    (1 - tx.1) • p_plus + tx.1 • ((srbCubeNorm tx.2)⁻¹ • tx.2)
  let h_plus : ℝ × R3 → R3 := fun tx =>
    (((1 - tx.1) + tx.1 * srbCubeNorm tx.2) / srbCubeNorm (w_plus tx)) • w_plus tx

  have hwp_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ H_plus, 1 / 2 ≤ srbCubeNorm (w_plus (t, x)) := by
    intro t ⟨ht0, ht1⟩ x ⟨hxC, hx2⟩
    have hrx := (hShell_iff (3 / 4) (5 / 4) x).mp hxC
    have hrx_pos : 0 < srbCubeNorm x := by linarith
    have hrx_ne : srbCubeNorm x ≠ 0 := ne_of_gt hrx_pos
    set u : R3 := (srbCubeNorm x)⁻¹ • x
    have hru : srbCubeNorm u = 1 := by
      dsimp [u]; rw [hr_smul _ _ (inv_nonneg.mpr (le_of_lt hrx_pos)), inv_mul_cancel₀ hrx_ne]
    have hu2_nn : 0 ≤ u 2 := by
      dsimp [u]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hrx_pos)) hx2
    by_cases htle : t ≤ 1 / 2
    · have hw2 : 1 / 2 ≤ (w_plus (t, x)) 2 := by
        change 1 / 2 ≤ (1 - t) * p_plus 2 + t * u 2
        rw [hmk2]
        nlinarith
      exact le_trans hw2 (le_trans (le_abs_self _) (hr_coord_le _ 2))
    · have htle' : 1 / 2 < t := lt_of_not_ge htle
      have hmax : max (|u 0|) (max (|u 1|) (|u 2|)) = 1 := hru
      rcases max_choice (|u 0|) (max (|u 1|) (|u 2|)) with hm0 | hm12
      · rw [hm0] at hmax
        have hw0 : |(w_plus (t, x)) 0| = t := by
          change |(1 - t) * p_plus 0 + t * u 0| = t
          rw [hmk0, mul_zero, zero_add, abs_mul, hmax, mul_one, abs_of_nonneg ht0]
        calc (1 / 2 : ℝ) ≤ t := le_of_lt htle'
          _ = |(w_plus (t, x)) 0| := hw0.symm
          _ ≤ srbCubeNorm (w_plus (t, x)) := hr_coord_le _ 0
      · rw [hm12] at hmax
        rcases max_choice (|u 1|) (|u 2|) with hm1 | hm2
        · rw [hm1] at hmax
          have hw1 : |(w_plus (t, x)) 1| = t := by
            change |(1 - t) * p_plus 1 + t * u 1| = t
            rw [hmk1, mul_zero, zero_add, abs_mul, hmax, mul_one, abs_of_nonneg ht0]
          calc (1 / 2 : ℝ) ≤ t := le_of_lt htle'
            _ = |(w_plus (t, x)) 1| := hw1.symm
            _ ≤ srbCubeNorm (w_plus (t, x)) := hr_coord_le _ 1
        · rw [hm2, abs_of_nonneg hu2_nn] at hmax
          have hw2 : (w_plus (t, x)) 2 = 1 := by
            change (1 - t) * p_plus 2 + t * u 2 = 1
            rw [hmk2, hmax]
            ring
          exact le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
            (le_trans (le_of_eq hw2.symm) (le_trans (le_abs_self _) (hr_coord_le _ 2)))

  have hCont_wplus : ContinuousOn w_plus (Set.Icc (0 : ℝ) 1 ×ˢ H_plus) := by
    have hc : ContinuousOn (fun tx : ℝ × R3 => (srbCubeNorm tx.2)⁻¹)
        (Set.Icc (0 : ℝ) 1 ×ˢ H_plus) := by
      refine ContinuousOn.inv₀ (hCont_r.comp_continuousOn continuousOn_snd) ?_
      rintro ⟨t, x⟩ ⟨_, hxC, _⟩
      have hrx := (hShell_iff (3 / 4) (5 / 4) x).mp hxC
      linarith
    exact ((continuousOn_const.sub continuousOn_fst).smul continuousOn_const).add
      (continuousOn_fst.smul (hc.smul continuousOn_snd))

  have hCont_hplus : ContinuousOn h_plus (Set.Icc (0 : ℝ) 1 ×ˢ H_plus) := by
    have hc : ContinuousOn
        (fun tx : ℝ × R3 => ((1 - tx.1) + tx.1 * srbCubeNorm tx.2) / srbCubeNorm (w_plus tx))
        (Set.Icc (0 : ℝ) 1 ×ˢ H_plus) := by
      refine ContinuousOn.div
        ((continuousOn_const.sub continuousOn_fst).add
          (continuousOn_fst.mul (hCont_r.comp_continuousOn continuousOn_snd)))
        (hCont_r.comp_continuousOn hCont_wplus) ?_
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have hge := hwp_ge t ht x hx
      linarith
    exact hc.smul hCont_wplus

  have hMaps_hplus_Hp : Set.MapsTo h_plus (Set.Icc (0 : ℝ) 1 ×ˢ H_plus) H_plus := by
    rintro ⟨t, x⟩ ⟨⟨ht0, ht1⟩, hxC, hx2⟩
    have hrx := (hShell_iff (3 / 4) (5 / 4) x).mp hxC
    have hrx_pos : 0 < srbCubeNorm x := by linarith
    have hw_ge := hwp_ge t ⟨ht0, ht1⟩ x ⟨hxC, hx2⟩
    have hw_pos : 0 < srbCubeNorm (w_plus (t, x)) := by linarith
    have hnum_lo : 3 / 4 ≤ (1 - t) + t * srbCubeNorm x := by nlinarith
    have hnum_hi : (1 - t) + t * srbCubeNorm x ≤ 5 / 4 := by nlinarith
    have hc_nn : 0 ≤ ((1 - t) + t * srbCubeNorm x) / srbCubeNorm (w_plus (t, x)) :=
      div_nonneg (by linarith) (le_of_lt hw_pos)
    refine ⟨?_, ?_⟩
    · rw [show h_plus (t, x) ∈ C54 ↔
        3 / 4 ≤ srbCubeNorm (h_plus (t, x)) ∧ srbCubeNorm (h_plus (t, x)) ≤ 5 / 4 from
        hShell_iff (3 / 4) (5 / 4) _]
      dsimp [h_plus]
      rw [hr_smul _ _ hc_nn, div_mul_cancel₀ _ (ne_of_gt hw_pos)]
      exact ⟨hnum_lo, hnum_hi⟩
    · change 0 ≤ (((1 - t) + t * srbCubeNorm x) / srbCubeNorm (w_plus (t, x))) *
        ((1 - t) * p_plus 2 + t * ((srbCubeNorm x)⁻¹ * x 2))
      rw [hmk2]
      exact mul_nonneg hc_nn (add_nonneg (by nlinarith)
        (mul_nonneg ht0 (mul_nonneg (inv_nonneg.mpr (le_of_lt hrx_pos)) hx2)))

  have hhplus_0 : ∀ x ∈ H_plus, h_plus (0, x) = p_plus := by
    intro x _
    have hwp0 : w_plus (0, x) = p_plus := by
      dsimp [w_plus]; simp
    have hr_p : srbCubeNorm p_plus = 1 := by
      unfold srbCubeNorm; rw [hmk0, hmk1, hmk2]; norm_num
    dsimp [h_plus]
    rw [hwp0, hr_p]
    norm_num

  have hhplus_1 : ∀ x ∈ H_plus, h_plus (1, x) = x := by
    intro x ⟨hxC, _⟩
    have hrx := (hShell_iff (3 / 4) (5 / 4) x).mp hxC
    have hrx_pos : 0 < srbCubeNorm x := by linarith
    have hrx_ne : srbCubeNorm x ≠ 0 := ne_of_gt hrx_pos
    have hwp1 : w_plus (1, x) = (srbCubeNorm x)⁻¹ • x := by
      dsimp [w_plus]; simp
    have hr_wp1 : srbCubeNorm ((srbCubeNorm x)⁻¹ • x) = 1 := by
      rw [hr_smul _ _ (inv_nonneg.mpr (le_of_lt hrx_pos)), inv_mul_cancel₀ hrx_ne]
    dsimp [h_plus]
    rw [hwp1, hr_wp1]
    simp [smul_inv_smul₀ hrx_ne]

  let R_Z : R3 → R3 := fun x => mkR3 (x 0) (x 1) (-(x 2))
  have hCont_RZ : Continuous R_Z :=
    hCont_mkR3_gen (hCont_coord 0) (hCont_coord 1) (hCont_coord 2).neg
  have hRZ_invol : ∀ x : R3, R_Z (R_Z x) = x := by
    intro x; ext i; fin_cases i <;> simp [R_Z, mkR3]
  have hr_RZ : ∀ x : R3, srbCubeNorm (R_Z x) = srbCubeNorm x := by
    intro x; unfold srbCubeNorm; simp [R_Z, hmk0, hmk1, hmk2]
  have hMaps_RZ_Hm : Set.MapsTo R_Z H_minus H_plus := by
    rintro x ⟨hxC, hx2⟩
    refine ⟨?_, ?_⟩
    · rw [show R_Z x ∈ C54 ↔ 3 / 4 ≤ srbCubeNorm (R_Z x) ∧ srbCubeNorm (R_Z x) ≤ 5 / 4 from
        hShell_iff (3 / 4) (5 / 4) _]
      rw [hr_RZ]; exact (hShell_iff (3 / 4) (5 / 4) x).mp hxC
    · dsimp [R_Z]; rw [hmk2]; linarith
  have hMaps_RZ_Hp : Set.MapsTo R_Z H_plus H_minus := by
    rintro x ⟨hxC, hx2⟩
    refine ⟨?_, ?_⟩
    · rw [show R_Z x ∈ C54 ↔ 3 / 4 ≤ srbCubeNorm (R_Z x) ∧ srbCubeNorm (R_Z x) ≤ 5 / 4 from
        hShell_iff (3 / 4) (5 / 4) _]
      rw [hr_RZ]; exact (hShell_iff (3 / 4) (5 / 4) x).mp hxC
    · dsimp [R_Z]; rw [hmk2]; linarith

  let p_minus : R3 := R_Z p_plus
  let h_minus : ℝ × R3 → R3 := fun tx => R_Z (h_plus (tx.1, R_Z tx.2))

  have hCont_hminus : ContinuousOn h_minus (Set.Icc (0 : ℝ) 1 ×ˢ H_minus) := by
    refine hCont_RZ.comp_continuousOn (hCont_hplus.comp
      (continuousOn_fst.prodMk (hCont_RZ.comp_continuousOn continuousOn_snd)) ?_)
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨ht, hMaps_RZ_Hm hx⟩

  have hMaps_hminus_Hm : Set.MapsTo h_minus (Set.Icc (0 : ℝ) 1 ×ˢ H_minus) H_minus := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact hMaps_RZ_Hp (hMaps_hplus_Hp ⟨ht, hMaps_RZ_Hm hx⟩)

  have hhminus_0 : ∀ x ∈ H_minus, h_minus (0, x) = p_minus := by
    intro x hx; dsimp [h_minus]; rw [hhplus_0 (R_Z x) (hMaps_RZ_Hm hx)]

  have hhminus_1 : ∀ x ∈ H_minus, h_minus (1, x) = x := by
    intro x hx; dsimp [h_minus]; rw [hhplus_1 (R_Z x) (hMaps_RZ_Hm hx), hRZ_invol]

  have hLiftHemi : ∀ (A : Set R3) (p₀ : R3) (h : ℝ × R3 → R3),
      A ⊆ C54 → p₀ ∈ A →
      ContinuousOn h (Set.Icc (0 : ℝ) 1 ×ˢ A) →
      Set.MapsTo h (Set.Icc (0 : ℝ) 1 ×ˢ A) C54 →
      (∀ x ∈ A, h (0, x) = p₀) →
      (∀ x ∈ A, h (1, x) = x) →
      ∃ f : R3 → R3, ContinuousOn f A ∧ ∀ x ∈ A, torus3Proj (f x) = ψ x := by
    intro A p₀ h hASub hp₀ hConth hMapsh hh0 hh1
    obtain ⟨z₀, hz₀⟩ := QuotientAddGroup.mk_surjective (ψ p₀).1
    obtain ⟨z₁, hz₁⟩ := QuotientAddGroup.mk_surjective (ψ p₀).2.1
    obtain ⟨z₂, hz₂⟩ := QuotientAddGroup.mk_surjective (ψ p₀).2.2
    let toDom : ↥unitInterval × ↥A → ℝ × R3 := fun ta => (ta.1.1, ta.2.1)
    have hCont_toDom : Continuous toDom :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    have hMem_toDom : ∀ ta : ↥unitInterval × ↥A, toDom ta ∈ Set.Icc (0 : ℝ) 1 ×ˢ A :=
      fun ta => ⟨ta.1.2, ta.2.2⟩
    have hCont_hDom : Continuous (fun ta : ↥unitInterval × ↥A => h (toDom ta)) :=
      hConth.comp_continuous hCont_toDom hMem_toDom
    have hCont_G : Continuous (fun ta : ↥unitInterval × ↥A => ψ (h (toDom ta))) :=
      hCont_ψ.comp_continuous hCont_hDom (fun ta => hMapsh (hMem_toDom ta))
    let H₀ : C(↥unitInterval × ↥A, AddCircle (1 : ℝ)) :=
      ⟨fun ta => (ψ (h (toDom ta))).1, continuous_fst.comp hCont_G⟩
    let H₁ : C(↥unitInterval × ↥A, AddCircle (1 : ℝ)) :=
      ⟨fun ta => (ψ (h (toDom ta))).2.1, continuous_fst.comp (continuous_snd.comp hCont_G)⟩
    let H₂ : C(↥unitInterval × ↥A, AddCircle (1 : ℝ)) :=
      ⟨fun ta => (ψ (h (toDom ta))).2.2, continuous_snd.comp (continuous_snd.comp hCont_G)⟩
    have hH₀_0 : ∀ a : ↥A, H₀ (0, a) = QuotientAddGroup.mk ((ContinuousMap.const ↥A z₀) a) := by
      intro a; change (ψ (h (0, a.1))).1 = QuotientAddGroup.mk z₀
      rw [hh0 a.1 a.2, hz₀]
    have hH₁_0 : ∀ a : ↥A, H₁ (0, a) = QuotientAddGroup.mk ((ContinuousMap.const ↥A z₁) a) := by
      intro a; change (ψ (h (0, a.1))).2.1 = QuotientAddGroup.mk z₁
      rw [hh0 a.1 a.2, hz₁]
    have hH₂_0 : ∀ a : ↥A, H₂ (0, a) = QuotientAddGroup.mk ((ContinuousMap.const ↥A z₂) a) := by
      intro a; change (ψ (h (0, a.1))).2.2 = QuotientAddGroup.mk z₂
      rw [hh0 a.1 a.2, hz₂]
    let L₀ := hcov.liftHomotopy H₀ (ContinuousMap.const ↥A z₀) hH₀_0
    let L₁ := hcov.liftHomotopy H₁ (ContinuousMap.const ↥A z₁) hH₁_0
    let L₂ := hcov.liftHomotopy H₂ (ContinuousMap.const ↥A z₂) hH₂_0
    let ev1 : ↥A → ↥unitInterval × ↥A := fun a => (1, a)
    have hCont_ev1 : Continuous ev1 := continuous_const.prodMk continuous_id
    let f_sub : ↥A → R3 := fun a => mkR3 (L₀ (ev1 a)) (L₁ (ev1 a)) (L₂ (ev1 a))
    have hCont_fsub : Continuous f_sub :=
      hCont_mkR3_gen (L₀.continuous.comp hCont_ev1)
        (L₁.continuous.comp hCont_ev1) (L₂.continuous.comp hCont_ev1)
    let f : R3 → R3 := fun x => if hx : x ∈ A then f_sub ⟨x, hx⟩ else 0
    refine ⟨f, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : A.domRestrict f = f_sub := by
        funext ⟨x, hx⟩; dsimp [f]; exact dif_pos hx
      rw [hEq]; exact hCont_fsub
    · intro x hx
      dsimp [f]; rw [dif_pos hx]
      unfold torus3Proj
      dsimp [f_sub, ev1]
      rw [hmk0, hmk1, hmk2]
      have h0 := congrFun (hcov.liftHomotopy_lifts H₀ (ContinuousMap.const ↥A z₀) hH₀_0) (1, ⟨x, hx⟩)
      have h1 := congrFun (hcov.liftHomotopy_lifts H₁ (ContinuousMap.const ↥A z₁) hH₁_0) (1, ⟨x, hx⟩)
      have h2 := congrFun (hcov.liftHomotopy_lifts H₂ (ContinuousMap.const ↥A z₂) hH₂_0) (1, ⟨x, hx⟩)
      change QuotientAddGroup.mk (L₀ (1, ⟨x, hx⟩)) = (ψ (h (1, x))).1 at h0
      change QuotientAddGroup.mk (L₁ (1, ⟨x, hx⟩)) = (ψ (h (1, x))).2.1 at h1
      change QuotientAddGroup.mk (L₂ (1, ⟨x, hx⟩)) = (ψ (h (1, x))).2.2 at h2
      rw [hh1 x hx] at h0 h1 h2
      exact Prod.ext h0 (Prod.ext h1 h2)

  have hp_plus_mem : p_plus ∈ H_plus := by
    refine ⟨(hShell_iff (3 / 4) (5 / 4) p_plus).mpr ?_, ?_⟩
    · unfold srbCubeNorm; rw [hmk0, hmk1, hmk2]; constructor <;> norm_num
    · rw [hmk2]; norm_num
  have hp_minus_mem : p_minus ∈ H_minus := hMaps_RZ_Hp hp_plus_mem

  obtain ⟨e_plus, hCont_ep, hProj_ep⟩ := hLiftHemi H_plus p_plus h_plus
    (fun _ hx => hx.1) hp_plus_mem hCont_hplus
    (fun tx htx => (hMaps_hplus_Hp htx).1) hhplus_0 hhplus_1

  obtain ⟨e_minus_raw, hCont_em_raw, hProj_em_raw⟩ := hLiftHemi H_minus p_minus h_minus
    (fun _ hx => hx.1) hp_minus_mem hCont_hminus
    (fun tx htx => (hMaps_hminus_Hm htx).1) hhminus_0 hhminus_1

  let E_eq : Set R3 := H_plus ∩ H_minus
  have hPre_Eeq : IsPreconnected E_eq := by
    let R0p : Set R3 := {x | (3 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 / 4 ∧ -(5 / 4) ≤ x 1 ∧ x 1 ≤ 5 / 4 ∧ 0 ≤ x 2 ∧ x 2 ≤ 0}
    let R1p : Set R3 := {x | -(5 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 / 4 ∧ 3 / 4 ≤ x 1 ∧ x 1 ≤ 5 / 4 ∧ 0 ≤ x 2 ∧ x 2 ≤ 0}
    let R0n : Set R3 := {x | -(5 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ -(3 / 4) ∧ -(5 / 4) ≤ x 1 ∧ x 1 ≤ 5 / 4 ∧ 0 ≤ x 2 ∧ x 2 ≤ 0}
    let R1n : Set R3 := {x | -(5 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 / 4 ∧ -(5 / 4) ≤ x 1 ∧ x 1 ≤ -(3 / 4) ∧ 0 ≤ x 2 ∧ x 2 ≤ 0}
    have h12 : IsPreconnected (R0p ∪ R1p) :=
      (hBoxConv _ _ _ _ _ _).isPreconnected.union (mkR3 1 1 0)
        (by simp [R0p, hmk0, hmk1, hmk2]; norm_num)
        (by simp [R1p, hmk0, hmk1, hmk2]; norm_num)
        (hBoxConv _ _ _ _ _ _).isPreconnected
    have h123 : IsPreconnected ((R0p ∪ R1p) ∪ R0n) :=
      h12.union (mkR3 (-1) 1 0)
        (Or.inr (by simp [R1p, hmk0, hmk1, hmk2]; norm_num))
        (by simp [R0n, hmk0, hmk1, hmk2]; norm_num)
        (hBoxConv _ _ _ _ _ _).isPreconnected
    have h1234 : IsPreconnected (((R0p ∪ R1p) ∪ R0n) ∪ R1n) :=
      h123.union (mkR3 (-1) (-1) 0)
        (Or.inr (by simp [R0n, hmk0, hmk1, hmk2]; norm_num))
        (by simp [R1n, hmk0, hmk1, hmk2]; norm_num)
        (hBoxConv _ _ _ _ _ _).isPreconnected
    have hEqE : E_eq = (((R0p ∪ R1p) ∪ R0n) ∪ R1n) := by
      ext x
      simp only [E_eq, H_plus, H_minus, R0p, R1p, R0n, R1n, Set.mem_inter_iff, Set.mem_union,
        Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨hxC, hx2a⟩, _, hx2b⟩
        have hx2 : x 2 = 0 := le_antisymm hx2b hx2a
        have hrx := (hShell_iff (3 / 4) (5 / 4) x).mp hxC
        have h0 := abs_le.mp (le_trans (hr_coord_le x 0) hrx.2)
        have h1 := abs_le.mp (le_trans (hr_coord_le x 1) hrx.2)
        have hm01 : 3 / 4 ≤ max (|x 0|) (|x 1|) := by
          have hr_eq : srbCubeNorm x = max (|x 0|) (|x 1|) := by
            unfold srbCubeNorm
            rw [hx2, abs_zero, max_eq_left (abs_nonneg (x 1))]
          linarith [hrx.1]
        rcases le_max_iff.mp hm01 with h0b | h1b
        · rcases le_abs.mp h0b with h0p | h0n
          · exact Or.inl (Or.inl (Or.inl ⟨h0p, h0.2, h1.1, h1.2, le_of_eq hx2.symm, le_of_eq hx2⟩))
          · exact Or.inl (Or.inr ⟨h0.1, by linarith, h1.1, h1.2, le_of_eq hx2.symm, le_of_eq hx2⟩)
        · rcases le_abs.mp h1b with h1p | h1n
          · exact Or.inl (Or.inl (Or.inr ⟨h0.1, h0.2, h1p, h1.2, le_of_eq hx2.symm, le_of_eq hx2⟩))
          · exact Or.inr ⟨h0.1, h0.2, h1.1, by linarith, le_of_eq hx2.symm, le_of_eq hx2⟩
      · intro h
        have hB : 3 / 4 ≤ srbCubeNorm x ∧ srbCubeNorm x ≤ 5 / 4 ∧ x 2 = 0 := by
          rcases h with ((hR | hR) | hR) | hR <;>
          rcases hR with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩ <;>
          have hx2 : x 2 = 0 := le_antisymm h2b h2a
          · refine ⟨le_trans (by linarith [le_abs_self (x 0)]) (hr_coord_le x 0),
              max_le (abs_le.mpr ⟨by linarith, h0b⟩)
                (max_le (abs_le.mpr ⟨h1a, h1b⟩) (by rw [hx2, abs_zero]; norm_num)), hx2⟩
          · refine ⟨le_trans (by linarith [le_abs_self (x 1)]) (hr_coord_le x 1),
              max_le (abs_le.mpr ⟨h0a, h0b⟩)
                (max_le (abs_le.mpr ⟨by linarith, h1b⟩) (by rw [hx2, abs_zero]; norm_num)), hx2⟩
          · refine ⟨le_trans (by linarith [neg_le_abs (x 0)]) (hr_coord_le x 0),
              max_le (abs_le.mpr ⟨h0a, by linarith⟩)
                (max_le (abs_le.mpr ⟨h1a, h1b⟩) (by rw [hx2, abs_zero]; norm_num)), hx2⟩
          · refine ⟨le_trans (by linarith [neg_le_abs (x 1)]) (hr_coord_le x 1),
              max_le (abs_le.mpr ⟨h0a, h0b⟩)
                (max_le (abs_le.mpr ⟨h1a, by linarith⟩) (by rw [hx2, abs_zero]; norm_num)), hx2⟩
        have hxC : x ∈ C54 := (hShell_iff (3 / 4) (5 / 4) x).mpr ⟨hB.1, hB.2.1⟩
        exact ⟨⟨hxC, le_of_eq hB.2.2.symm⟩, ⟨hxC, le_of_eq hB.2.2⟩⟩
    rw [hEqE]
    exact h1234

  let x_eq : R3 := mkR3 1 0 0
  have hx_eq_mem : x_eq ∈ E_eq := by
    have hxC : x_eq ∈ C54 := by
      rw [show x_eq ∈ C54 ↔ 3 / 4 ≤ srbCubeNorm x_eq ∧ srbCubeNorm x_eq ≤ 5 / 4 from
        hShell_iff (3 / 4) (5 / 4) x_eq]
      unfold srbCubeNorm; rw [hmk0, hmk1, hmk2]; constructor <;> norm_num
    exact ⟨⟨hxC, by rw [hmk2]⟩, ⟨hxC, by rw [hmk2]⟩⟩

  let Δ_eq : R3 := e_plus x_eq - e_minus_raw x_eq
  have hProj_Δ : torus3Proj Δ_eq = 0 := by
    dsimp [Δ_eq]
    rw [hProj_sub, hProj_ep x_eq hx_eq_mem.1, hProj_em_raw x_eq hx_eq_mem.2, sub_self]

  let e_minus : R3 → R3 := fun x => e_minus_raw x + Δ_eq
  have hCont_em : ContinuousOn e_minus H_minus := hCont_em_raw.add continuousOn_const
  have hProj_em : ∀ x ∈ H_minus, torus3Proj (e_minus x) = ψ x := by
    intro x hx
    dsimp [e_minus]
    rw [hProj_add, hProj_em_raw x hx, hProj_Δ, add_zero]

  have hEq_on_Eeq : ∀ x ∈ E_eq, e_plus x = e_minus x := by
    have : PreconnectedSpace ↥E_eq := isPreconnected_iff_preconnectedSpace.mp hPre_Eeq
    have hCont_p_sub : Continuous (fun z : ↥E_eq => e_plus z.1) :=
      continuousOn_iff_continuous_domRestrict.mp (hCont_ep.mono Set.inter_subset_left)
    have hCont_m_sub : Continuous (fun z : ↥E_eq => e_minus z.1) :=
      continuousOn_iff_continuous_domRestrict.mp (hCont_em.mono Set.inter_subset_right)
    have hCoordEq : ∀ i : Fin 3,
        (fun z : ↥E_eq => e_plus z.1 i) = (fun z : ↥E_eq => e_minus z.1 i) := by
      intro i
      refine hcov.eq_of_comp_eq ((hCont_coord i).comp hCont_p_sub)
        ((hCont_coord i).comp hCont_m_sub) ?_ ⟨x_eq, hx_eq_mem⟩ ?_
      · funext z
        have hEqProj : torus3Proj (e_plus z.1) = torus3Proj (e_minus z.1) := by
          rw [hProj_ep z.1 z.2.1, hProj_em z.1 z.2.2]
        fin_cases i
        · exact congrArg Prod.fst hEqProj
        · exact congrArg (fun p => p.2.1) hEqProj
        · exact congrArg (fun p => p.2.2) hEqProj
      · dsimp [e_minus, Δ_eq]
        ring
    intro x hx
    ext i
    exact congrFun (hCoordEq i) ⟨x, hx⟩

  let e : R3 → R3 := fun x => if 0 ≤ x 2 then e_plus x else e_minus x
  have he_on_Hp : Set.EqOn e e_plus H_plus := by
    intro x ⟨_, hx2⟩; dsimp [e]; rw [if_pos hx2]
  have he_on_Hm : Set.EqOn e e_minus H_minus := by
    intro x hx
    dsimp [e]
    by_cases hx2 : 0 ≤ x 2
    · rw [if_pos hx2]; exact hEq_on_Eeq x ⟨⟨hx.1, hx2⟩, hx⟩
    · rw [if_neg hx2]

  have hCont_e : ContinuousOn e C54 := by
    rw [← hUnion_Hpm]
    exact ContinuousOn.union_of_isClosed
      (hCont_ep.congr he_on_Hp) (hCont_em.congr he_on_Hm) hCl_Hp hCl_Hm

  have hProj_e : ∀ x ∈ C54, torus3Proj (e x) = ψ x := by
    intro x hx
    rw [← hUnion_Hpm] at hx
    rcases hx with hxp | hxm
    · rw [he_on_Hp hxp, hProj_ep x hxp]
    · rw [he_on_Hm hxm, hProj_em x hxm]

  have hInj_e : Set.InjOn e C54 := by
    intro x₁ hx₁ x₂ hx₂ hEq
    apply hInj_ψ hx₁ hx₂
    rw [← hProj_e x₁ hx₁, ← hProj_e x₂ hx₂, hEq]

  have hOpen_eO54 : IsOpen (e '' O54) := by
    let K_lift : Set R3 := e '' C54
    have hComp_Klift : IsCompact K_lift := hComp_C54.image_of_continuousOn hCont_e
    have hNE_Klift : K_lift.Nonempty := ⟨e p_plus, Set.mem_image_of_mem e hp_plus_mem.1⟩
    obtain ⟨z_max, _, hz_max⟩ :=
      hComp_Klift.exists_isMaxOn hNE_Klift continuous_norm.continuousOn
    have hz_max' : ∀ z ∈ K_lift, ‖z‖ ≤ ‖z_max‖ := isMaxOn_iff.mp hz_max
    let ι_lat := {k : ℤ × ℤ × ℤ // k ≠ (0, 0, 0)}
    let shift : ι_lat → R3 := fun k => mkR3 (k.1.1 : ℝ) (k.1.2.1 : ℝ) (k.1.2.2 : ℝ)
    let F_lat : ι_lat → Set R3 := fun k => (fun z : R3 => z + shift k) '' K_lift
    have hCl_Flat : ∀ k : ι_lat, IsClosed (F_lat k) :=
      fun k => (hComp_Klift.image (continuous_id.add continuous_const)).isClosed
    have hLF : LocallyFinite F_lat := by
      intro y₀
      refine ⟨Metric.ball y₀ 1, Metric.ball_mem_nhds y₀ zero_lt_one, ?_⟩
      let M : ℤ := Int.ceil (1 + ‖y₀‖ + ‖z_max‖)
      let boxZ : Finset (ℤ × ℤ × ℤ) :=
        Finset.Icc (-M) M ×ˢ (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M)
      refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
      refine boxZ.finite_toSet.subset ?_
      rintro _ ⟨k, ⟨y, ⟨z, hzK, rfl⟩, hy_ball⟩, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm] at hy_ball
      have hz_le : ‖z‖ ≤ ‖z_max‖ := hz_max' z hzK
      have hsh_norm : ‖shift k‖ ≤ (M : ℝ) := by
        have htri : ‖shift k‖ ≤ ‖z + shift k - y₀‖ + ‖y₀‖ + ‖z‖ := by
          calc ‖shift k‖ = ‖(z + shift k - y₀) + y₀ - z‖ := by congr 1; abel
            _ ≤ ‖(z + shift k - y₀) + y₀‖ + ‖z‖ := norm_sub_le _ _
            _ ≤ ‖z + shift k - y₀‖ + ‖y₀‖ + ‖z‖ := add_le_add (norm_add_le _ _) le_rfl
        have hceil : 1 + ‖y₀‖ + ‖z_max‖ ≤ (M : ℝ) := Int.le_ceil _
        linarith
      have hcoordZ : ∀ (m : ℤ) (i : Fin 3), (shift k) i = (m : ℝ) → m ∈ Finset.Icc (-M) M := by
        intro m i hmi
        have h1 : |(shift k) i| ≤ ‖shift k‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (shift k) i
        rw [hmi] at h1
        have h2 : |(m : ℝ)| ≤ (M : ℝ) := le_trans h1 hsh_norm
        rcases abs_le.mp h2 with ⟨hlo, hhi⟩
        have hlo' : -M ≤ m := by exact_mod_cast hlo
        have hhi' : m ≤ M := by exact_mod_cast hhi
        exact Finset.mem_Icc.mpr ⟨hlo', hhi'⟩
      exact Finset.mem_product.mpr ⟨hcoordZ k.1.1 0 (hmk0 _ _ _),
        Finset.mem_product.mpr ⟨hcoordZ k.1.2.1 1 (hmk1 _ _ _),
          hcoordZ k.1.2.2 2 (hmk2 _ _ _)⟩⟩
    have hCl_other : IsClosed (⋃ k : ι_lat, F_lat k) := hLF.isClosed_iUnion hCl_Flat
    have hO54_sub_C54 : O54 ⊆ C54 := by
      intro x hx
      have hx' := (hOpenShell_iff (3 / 4) (5 / 4) x).mp hx
      exact (hShell_iff (3 / 4) (5 / 4) x).mpr ⟨le_of_lt hx'.1, le_of_lt hx'.2⟩
    have hEqOpen : e '' O54 = (torus3Proj ⁻¹' (ψ '' O54)) \ (⋃ k : ι_lat, F_lat k) := by
      ext y
      constructor
      · rintro ⟨x, hxO, rfl⟩
        have hxC : x ∈ C54 := hO54_sub_C54 hxO
        refine ⟨?_, ?_⟩
        · change torus3Proj (e x) ∈ ψ '' O54
          rw [hProj_e x hxC]
          exact Set.mem_image_of_mem ψ hxO
        · intro hy_un
          rcases Set.mem_iUnion.mp hy_un with ⟨k, _, ⟨x', hx'C, rfl⟩, hEq_y⟩
          dsimp only at hEq_y
          have hProj_eq : ψ x' = ψ x := by
            rw [← hProj_e x' hx'C, ← hProj_e x hxC, ← hEq_y, hProj_add]
            dsimp [shift]; rw [hProj_int, add_zero]
          have hxx' : x' = x := hInj_ψ hx'C hxC hProj_eq
          rw [hxx'] at hEq_y
          have hsh0 : shift k = 0 := by
            calc shift k = (e x + shift k) - e x := by abel
              _ = e x - e x := by rw [hEq_y]
              _ = 0 := sub_self _
          apply k.2
          have hc0 : (k.1.1 : ℝ) = 0 := by
            have h := congrArg (fun v : R3 => v 0) hsh0
            simpa [shift, hmk0] using h
          have hc1 : (k.1.2.1 : ℝ) = 0 := by
            have h := congrArg (fun v : R3 => v 1) hsh0
            simpa [shift, hmk1] using h
          have hc2 : (k.1.2.2 : ℝ) = 0 := by
            have h := congrArg (fun v : R3 => v 2) hsh0
            simpa [shift, hmk2] using h
          exact Prod.ext (Int.cast_eq_zero.mp hc0)
            (Prod.ext (Int.cast_eq_zero.mp hc1) (Int.cast_eq_zero.mp hc2))
      · rintro ⟨⟨x, hxO, hψx⟩, hy_not_un⟩
        have hxC : x ∈ C54 := hO54_sub_C54 hxO
        have hProj_eq : torus3Proj y = torus3Proj (e x) := by
          rw [hProj_e x hxC]; exact hψx.symm
        have hex_int : ∀ i : Fin 3, ∃ m : ℤ, y i - (e x) i = (m : ℝ) := by
          intro i
          have hi : (QuotientAddGroup.mk (y i - (e x) i) : AddCircle (1 : ℝ)) = 0 := by
            rw [QuotientAddGroup.mk_sub, sub_eq_zero]
            fin_cases i
            · exact congrArg Prod.fst hProj_eq
            · exact congrArg (fun p => p.2.1) hProj_eq
            · exact congrArg (fun p => p.2.2) hProj_eq
          obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hi
          exact ⟨m, by simpa [zsmul_eq_mul] using hm.symm⟩
        obtain ⟨m₀, hm₀⟩ := hex_int 0
        obtain ⟨m₁, hm₁⟩ := hex_int 1
        obtain ⟨m₂, hm₂⟩ := hex_int 2
        have hy_decomp : y = e x + mkR3 (m₀ : ℝ) (m₁ : ℝ) (m₂ : ℝ) := by
          ext i; fin_cases i <;> dsimp [mkR3] <;> linarith
        by_cases hm_zero : (m₀, m₁, m₂) = (0, 0, 0)
        · rcases Prod.mk.inj hm_zero with ⟨rfl, hm12⟩
          rcases Prod.mk.inj hm12 with ⟨rfl, rfl⟩
          have hmk_zero : mkR3 ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) = 0 := by
            ext i; fin_cases i <;> simp [mkR3]
          rw [hy_decomp, hmk_zero, add_zero]
          exact Set.mem_image_of_mem e hxO
        · exfalso
          apply hy_not_un
          refine Set.mem_iUnion.mpr ⟨⟨(m₀, m₁, m₂), hm_zero⟩, ?_⟩
          exact ⟨e x, Set.mem_image_of_mem e hxC, hy_decomp.symm⟩
    rw [hEqOpen]
    exact (hOpen_ψO54.preimage hCont_proj).sdiff hCl_other

  
  
  
  let K_lift : Set R3 := e '' C54
  have hComp_Klift : IsCompact K_lift := hComp_C54.image_of_continuousOn hCont_e
  obtain ⟨e_inv, hCont_einv, hMaps_einv, hLeft_e, hRight_e⟩ :=
    hInvCompact (0 : R3) C54 e hComp_C54 hCont_e hInj_e

  have hNE_Klift : K_lift.Nonempty := ⟨e p_plus, Set.mem_image_of_mem e hp_plus_mem.1⟩
  obtain ⟨z_rmax, _, hz_rmax⟩ :=
    hComp_Klift.exists_isMaxOn hNE_Klift hCont_r.continuousOn
  have hz_rmax' : ∀ z ∈ K_lift, srbCubeNorm z ≤ srbCubeNorm z_rmax := isMaxOn_iff.mp hz_rmax
  let R₀ : ℝ := srbCubeNorm z_rmax + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [hr_nonneg z_rmax]
  have hKlift_sub_R0 : K_lift ⊆ openCube3 R₀ := by
    intro z hz
    rw [hOpenCube_iff]
    have hle := hz_rmax' z hz
    dsimp [R₀]; linarith

  let C_mid : Set R3 := closedCube3 (9 / 8) \ openCube3 (7 / 8)
  let O_mid : Set R3 := openCube3 (9 / 8) \ closedCube3 (7 / 8)

  have hSub_Cmid_C54 : C_mid ⊆ C54 := by
    intro x hx
    have hx' := (hShell_iff (7 / 8) (9 / 8) x).mp hx
    exact (hShell_iff (3 / 4) (5 / 4) x).mpr ⟨by linarith, by linarith⟩

  have hSub_Omid_O54 : O_mid ⊆ O54 := by
    intro x hx
    have hx' := (hOpenShell_iff (7 / 8) (9 / 8) x).mp hx
    exact (hOpenShell_iff (3 / 4) (5 / 4) x).mpr ⟨by linarith, by linarith⟩

  have hSub_Omid_Cmid : O_mid ⊆ C_mid := by
    intro x hx
    have hx' := (hOpenShell_iff (7 / 8) (9 / 8) x).mp hx
    exact (hShell_iff (7 / 8) (9 / 8) x).mpr ⟨le_of_lt hx'.1, le_of_lt hx'.2⟩

  have hOpen_Omid : IsOpen O_mid := (hOpenCube (9 / 8)).sdiff (hClosedCube (7 / 8))
  have hComp_Cmid : IsCompact C_mid := (hCompactCube (9 / 8)).diff (hOpenCube (7 / 8))
  have hComp_eCmid : IsCompact (e '' C_mid) :=
    hComp_Cmid.image_of_continuousOn (hCont_e.mono hSub_Cmid_C54)

  have hOpen_eOmid : IsOpen (e '' O_mid) := by
    have hEqO : e '' O_mid = (e '' O54) \ (e '' (C54 \ O_mid)) := by
      ext y
      constructor
      · rintro ⟨x, hxO, rfl⟩
        refine ⟨Set.mem_image_of_mem e (hSub_Omid_O54 hxO), ?_⟩
        rintro ⟨x', ⟨hx'C, hx'nO⟩, hEq⟩
        have hxx' : x' = x := hInj_e hx'C (hSub_Cmid_C54 (hSub_Omid_Cmid hxO)) hEq
        exact hx'nO (hxx' ▸ hxO)
      · rintro ⟨⟨x, hxO54, rfl⟩, hyn⟩
        have hxC : x ∈ C54 := by
          have hx' := (hOpenShell_iff (3 / 4) (5 / 4) x).mp hxO54
          exact (hShell_iff (3 / 4) (5 / 4) x).mpr ⟨le_of_lt hx'.1, le_of_lt hx'.2⟩
        by_cases hx_mid : x ∈ O_mid
        · exact Set.mem_image_of_mem e hx_mid
        · exact False.elim (hyn ⟨x, ⟨hxC, hx_mid⟩, rfl⟩)
    rw [hEqO]
    have hCl_rem : IsClosed (e '' (C54 \ O_mid)) :=
      ((hComp_C54.diff hOpen_Omid).image_of_continuousOn (hCont_e.mono Set.sdiff_subset)).isClosed
    exact hOpen_eO54.sdiff hCl_rem

  let μ : R3 → AddCircle (1 : ℝ) := fun y =>
    if y ∈ e '' C_mid then QuotientAddGroup.mk (4 * (srbCubeNorm (e_inv y) - 7 / 8)) else 0

  have hμ_outside_Omid : ∀ y ∈ (e '' O_mid)ᶜ, μ y = 0 := by
    intro y hy_not
    dsimp [μ]
    by_cases hyC : y ∈ e '' C_mid
    · rw [if_pos hyC]
      rcases hyC with ⟨x, hxC, rfl⟩
      rw [hLeft_e x (hSub_Cmid_C54 hxC)]
      have hrx := (hShell_iff (7 / 8) (9 / 8) x).mp hxC
      rcases eq_or_lt_of_le hrx.1 with h78 | h78
      · have h0 : 4 * (srbCubeNorm x - 7 / 8) = ((0 : ℤ) : ℝ) := by
          rw [← h78]; push_cast; ring
        rw [h0]; exact hq1_int 0
      · rcases lt_or_eq_of_le hrx.2 with h98 | h98
        · exfalso
          exact hy_not (Set.mem_image_of_mem e ((hOpenShell_iff (7 / 8) (9 / 8) x).mpr ⟨h78, h98⟩))
        · have h1 : 4 * (srbCubeNorm x - 7 / 8) = ((1 : ℤ) : ℝ) := by
            rw [h98]; push_cast; ring
          rw [h1]; exact hq1_int 1
    · rw [if_neg hyC]

  have hCont_μ : Continuous μ := by
    rw [← continuousOn_univ]
    have hCover : (e '' C_mid) ∪ (e '' O_mid)ᶜ = Set.univ := by
      ext y
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hy : y ∈ e '' O_mid
      · exact Or.inl (Set.image_mono hSub_Omid_Cmid hy)
      · exact Or.inr hy
    rw [← hCover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hComp_eCmid.isClosed (isClosed_compl_iff.mpr hOpen_eOmid)
    · have hSub_K : e '' C_mid ⊆ K_lift := Set.image_mono hSub_Cmid_C54
      have hCont_formula : ContinuousOn
          (fun y : R3 => (QuotientAddGroup.mk (4 * (srbCubeNorm (e_inv y) - 7 / 8)) : AddCircle (1 : ℝ)))
          (e '' C_mid) :=
        hCont_q1.comp_continuousOn (continuousOn_const.mul
          ((hCont_r.comp_continuousOn (hCont_einv.mono hSub_K)).sub continuousOn_const))
      refine hCont_formula.congr ?_
      intro y hy; dsimp [μ]; rw [if_pos hy]
    · refine (continuousOn_const : ContinuousOn (fun _ : R3 => (0 : AddCircle (1 : ℝ))) (e '' O_mid)ᶜ).congr ?_
      intro y hy; exact hμ_outside_Omid y hy

  let y_inf : R3 := mkR3 (R₀ + 1) 0 0
  have hy_inf_norm : srbCubeNorm y_inf = R₀ + 1 := by
    unfold srbCubeNorm
    rw [hmk0, hmk1, hmk2, abs_zero, max_self, abs_of_pos (by linarith : 0 < R₀ + 1)]
    exact max_eq_left (by linarith)
  have hy_inf_not_R0 : y_inf ∉ openCube3 R₀ := by
    rw [hOpenCube_iff, hy_inf_norm]; linarith
  have hμ_outside_R0 : ∀ y : R3, y ∉ openCube3 R₀ → μ y = 0 := by
    intro y hy
    apply hμ_outside_Omid y
    intro hyO
    exact hy (hKlift_sub_R0 (Set.image_mono (Set.Subset.trans hSub_Omid_Cmid hSub_Cmid_C54) hyO))

  let H_lima : C(↥unitInterval × R3, AddCircle (1 : ℝ)) :=
    ⟨fun ty => μ ((1 - ty.1.1) • y_inf + ty.1.1 • ty.2),
     hCont_μ.comp (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
       continuous_const).add ((continuous_subtype_val.comp continuous_fst).smul continuous_snd))⟩
  have hHlima_0 : ∀ y : R3, H_lima (0, y) = QuotientAddGroup.mk ((ContinuousMap.const R3 (0 : ℝ)) y) := by
    intro y
    change μ ((1 - (0 : ℝ)) • y_inf + (0 : ℝ) • y) = QuotientAddGroup.mk (0 : ℝ)
    simp [hμ_outside_R0 y_inf hy_inf_not_R0]

  let L_lima := hcov.liftHomotopy H_lima (ContinuousMap.const R3 (0 : ℝ)) hHlima_0
  let μ_til : R3 → ℝ := fun y => L_lima (1, y)

  have hCont_μtil : Continuous μ_til :=
    L_lima.continuous.comp (continuous_const.prodMk continuous_id)

  have hProj_μtil : ∀ y : R3, (QuotientAddGroup.mk (μ_til y) : AddCircle (1 : ℝ)) = μ y := by
    intro y
    have h := congrFun (hcov.liftHomotopy_lifts H_lima (ContinuousMap.const R3 (0 : ℝ)) hHlima_0) (1, y)
    change QuotientAddGroup.mk (μ_til y) = μ ((1 - (1 : ℝ)) • y_inf + (1 : ℝ) • y) at h
    simpa using h

  have hμtil_yinf : μ_til y_inf = 0 := by
    have hEq_path : (fun t : ↥unitInterval => L_lima (t, y_inf)) = fun _ => (0 : ℝ) := by
      refine hcov.eq_of_comp_eq
        (L_lima.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const ?_ (0 : ↥unitInterval) ?_
      · funext t
        have h := congrFun (hcov.liftHomotopy_lifts H_lima (ContinuousMap.const R3 (0 : ℝ)) hHlima_0)
          (t, y_inf)
        change QuotientAddGroup.mk (L_lima (t, y_inf)) = μ ((1 - t.1) • y_inf + t.1 • y_inf) at h
        have hcomb : (1 - t.1) • y_inf + t.1 • y_inf = y_inf := by
          rw [← add_smul, sub_add_cancel, one_smul]
        rw [hcomb, hμ_outside_R0 y_inf hy_inf_not_R0] at h
        simpa using h
      · exact hcov.liftHomotopy_zero H_lima (ContinuousMap.const R3 (0 : ℝ)) hHlima_0 y_inf
    exact congrFun hEq_path (1 : ↥unitInterval)

  have hμtil_outside_R0 : ∀ y : R3, y ∉ openCube3 R₀ → μ_til y = 0 := by
    have hPre_extR0 : IsPreconnected (openCube3 R₀)ᶜ := by
      have hEqExt : (openCube3 R₀)ᶜ = {y : R3 | srbCubeNorm y ∈ Set.Ici R₀} := by
        ext y; simp [Set.mem_compl_iff, hOpenCube_iff, not_lt]
      rw [hEqExt]
      exact hPreShell (Set.Ici R₀) isPreconnected_Ici (fun t ht => lt_of_lt_of_le hR₀_pos ht)
    have : PreconnectedSpace ↥((openCube3 R₀)ᶜ) := isPreconnected_iff_preconnectedSpace.mp hPre_extR0
    have hEq_ext : (fun z : ↥((openCube3 R₀)ᶜ) => μ_til z.1) = fun _ => (0 : ℝ) := by
      refine hcov.eq_of_comp_eq (hCont_μtil.comp continuous_subtype_val)
        continuous_const ?_ ⟨y_inf, hy_inf_not_R0⟩ hμtil_yinf
      funext z
      change QuotientAddGroup.mk (μ_til z.1) = QuotientAddGroup.mk (0 : ℝ)
      rw [hProj_μtil z.1, hμ_outside_R0 z.1 z.2, QuotientAddGroup.mk_zero]
    intro y hy
    exact congrFun hEq_ext ⟨y, hy⟩

  let x_78 : R3 := mkR3 (7 / 8) 0 0
  have hx_78_norm : srbCubeNorm x_78 = 7 / 8 := by
    unfold srbCubeNorm; rw [hmk0, hmk1, hmk2]; norm_num
  have hx_78_Cmid : x_78 ∈ C_mid := by
    rw [show x_78 ∈ C_mid ↔ 7 / 8 ≤ srbCubeNorm x_78 ∧ srbCubeNorm x_78 ≤ 9 / 8 from
      hShell_iff (7 / 8) (9 / 8) x_78, hx_78_norm]
    constructor <;> norm_num

  have hex_k : ∃ k : ℤ, μ_til (e x_78) = (k : ℝ) := by
    have hmk_z : (QuotientAddGroup.mk (μ_til (e x_78)) : AddCircle (1 : ℝ)) = 0 := by
      rw [hProj_μtil]
      apply hμ_outside_Omid
      rintro ⟨x', hx'O, hEq⟩
      have hxx' : x' = x_78 := hInj_e (hSub_Cmid_C54 (hSub_Omid_Cmid hx'O))
        (hSub_Cmid_C54 hx_78_Cmid) hEq
      have hrx' := (hOpenShell_iff (7 / 8) (9 / 8) x').mp hx'O
      rw [hxx', hx_78_norm] at hrx'
      linarith
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hmk_z
    exact ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩
  obtain ⟨k_lima, hk_lima⟩ := hex_k

  have hPre_Cmid : IsPreconnected C_mid := by
    have hEqC : C_mid = {x : R3 | srbCubeNorm x ∈ Set.Icc (7 / 8) (9 / 8)} := by
      ext x; exact hShell_iff (7 / 8) (9 / 8) x
    rw [hEqC]
    exact hPreShell (Set.Icc (7 / 8) (9 / 8)) isPreconnected_Icc (fun t ht => by linarith [ht.1])

  have hμtil_on_Cmid : ∀ x ∈ C_mid, μ_til (e x) = (k_lima : ℝ) + 4 * (srbCubeNorm x - 7 / 8) := by
    have : PreconnectedSpace ↥C_mid := isPreconnected_iff_preconnectedSpace.mp hPre_Cmid
    have hCont_e_sub : Continuous (fun z : ↥C_mid => e z.1) :=
      continuousOn_iff_continuous_domRestrict.mp (hCont_e.mono hSub_Cmid_C54)
    have hEq_sub : (fun z : ↥C_mid => μ_til (e z.1)) =
        fun z : ↥C_mid => (k_lima : ℝ) + 4 * (srbCubeNorm z.1 - 7 / 8) := by
      refine hcov.eq_of_comp_eq (hCont_μtil.comp hCont_e_sub)
        (continuous_const.add (continuous_const.mul ((hCont_r.comp continuous_subtype_val).sub
          continuous_const))) ?_ ⟨x_78, hx_78_Cmid⟩ ?_
      · funext z
        change QuotientAddGroup.mk (μ_til (e z.1)) =
          QuotientAddGroup.mk ((k_lima : ℝ) + 4 * (srbCubeNorm z.1 - 7 / 8))
        rw [hProj_μtil, QuotientAddGroup.mk_add, hq1_int k_lima, zero_add]
        dsimp [μ]
        rw [if_pos (Set.mem_image_of_mem e z.2), hLeft_e z.1 (hSub_Cmid_C54 z.2)]
      · dsimp
        rw [hk_lima, hx_78_norm]
        ring
    intro x hx
    exact congrFun hEq_sub ⟨x, hx⟩

  have hμtil_int_outside : ∀ y : R3, y ∉ e '' O_mid → ∃ m : ℤ, μ_til y = (m : ℝ) := by
    intro y hy
    have hz : (QuotientAddGroup.mk (μ_til y) : AddCircle (1 : ℝ)) = 0 := by
      rw [hProj_μtil, hμ_outside_Omid y hy]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    exact ⟨m, by simpa [zsmul_eq_mul] using hm.symm⟩

  have hx_eq_Cmid : x_eq ∈ C_mid := by
    rw [show x_eq ∈ C_mid ↔ 7 / 8 ≤ srbCubeNorm x_eq ∧ srbCubeNorm x_eq ≤ 9 / 8 from
      hShell_iff (7 / 8) (9 / 8) x_eq]
    unfold srbCubeNorm; rw [hmk0, hmk1, hmk2]; constructor <;> norm_num
  have hμtil_xeq : μ_til (e x_eq) = (k_lima : ℝ) + 1 / 2 := by
    rw [hμtil_on_Cmid x_eq hx_eq_Cmid]
    have hrx : srbCubeNorm x_eq = 1 := by
      unfold srbCubeNorm; rw [hmk0, hmk1, hmk2]; norm_num
    rw [hrx]; ring

  have hμtil_lt_hi : ∀ y : R3, μ_til y < (k_lima : ℝ) + 3 / 2 := by
    let V_hi : Set R3 := {y : R3 | μ_til y < (k_lima : ℝ) + 3 / 2}
    let U_hi : Set R3 := {y : R3 | (k_lima : ℝ) + 3 / 2 < μ_til y}
    have hOpenV : IsOpen V_hi := isOpen_lt hCont_μtil continuous_const
    have hOpenU : IsOpen U_hi := isOpen_lt continuous_const hCont_μtil
    have hDisjVU : Disjoint V_hi U_hi := by
      rw [Set.disjoint_left]; intro y h1 h2; dsimp [V_hi, U_hi] at h1 h2; linarith
    have hCov : (Set.univ : Set R3) ⊆ V_hi ∪ U_hi := by
      intro y _
      rcases lt_trichotomy (μ_til y) ((k_lima : ℝ) + 3 / 2) with hlt | heq | hgt
      · exact Or.inl hlt
      · exfalso
        by_cases hyO : y ∈ e '' O_mid
        · rcases hyO with ⟨x, hxO, rfl⟩
          have hrx := (hOpenShell_iff (7 / 8) (9 / 8) x).mp hxO
          have hval := hμtil_on_Cmid x (hSub_Omid_Cmid hxO)
          linarith
        · obtain ⟨m, hm⟩ := hμtil_int_outside y hyO
          have h2 : ((2 * m - 2 * k_lima : ℤ) : ℝ) = (3 : ℝ) := by
            push_cast; linarith
          have h2' : 2 * m - 2 * k_lima = 3 := by exact_mod_cast h2
          omega
      · exact Or.inr hgt
    have hSub : (Set.univ : Set R3) ⊆ V_hi :=
      isPreconnected_univ.subset_left_of_subset_union hOpenV hOpenU hDisjVU hCov
        ⟨e x_eq, Set.mem_univ _, show μ_til (e x_eq) < (k_lima : ℝ) + 3 / 2 by linarith [hμtil_xeq]⟩
    intro y; exact hSub (Set.mem_univ y)

  have hμtil_gt_lo : ∀ y : R3, (k_lima : ℝ) - 1 / 2 < μ_til y := by
    let V_lo : Set R3 := {y : R3 | (k_lima : ℝ) - 1 / 2 < μ_til y}
    let U_lo : Set R3 := {y : R3 | μ_til y < (k_lima : ℝ) - 1 / 2}
    have hOpenV : IsOpen V_lo := isOpen_lt continuous_const hCont_μtil
    have hOpenU : IsOpen U_lo := isOpen_lt hCont_μtil continuous_const
    have hDisjVU : Disjoint V_lo U_lo := by
      rw [Set.disjoint_left]; intro y h1 h2; dsimp [V_lo, U_lo] at h1 h2; linarith
    have hCov : (Set.univ : Set R3) ⊆ V_lo ∪ U_lo := by
      intro y _
      rcases lt_trichotomy ((k_lima : ℝ) - 1 / 2) (μ_til y) with hlt | heq | hgt
      · exact Or.inl hlt
      · exfalso
        by_cases hyO : y ∈ e '' O_mid
        · rcases hyO with ⟨x, hxO, rfl⟩
          have hrx := (hOpenShell_iff (7 / 8) (9 / 8) x).mp hxO
          have hval := hμtil_on_Cmid x (hSub_Omid_Cmid hxO)
          linarith
        · obtain ⟨m, hm⟩ := hμtil_int_outside y hyO
          have h2 : ((2 * m - 2 * k_lima : ℤ) : ℝ) = (-1 : ℝ) := by
            push_cast; linarith
          have h2' : 2 * m - 2 * k_lima = -1 := by exact_mod_cast h2
          omega
      · exact Or.inr hgt
    have hSub : (Set.univ : Set R3) ⊆ V_lo :=
      isPreconnected_univ.subset_left_of_subset_union hOpenV hOpenU hDisjVU hCov
        ⟨e x_eq, Set.mem_univ _, show (k_lima : ℝ) - 1 / 2 < μ_til (e x_eq) by linarith [hμtil_xeq]⟩
    intro y; exact hSub (Set.mem_univ y)

  have hμtil_two_vals : ∀ y : R3, y ∉ e '' O_mid →
      μ_til y = (k_lima : ℝ) ∨ μ_til y = (k_lima : ℝ) + 1 := by
    intro y hy
    obtain ⟨m, hm⟩ := hμtil_int_outside y hy
    have hlo : (k_lima : ℝ) - 1 / 2 < (m : ℝ) := hm ▸ hμtil_gt_lo y
    have hhi : (m : ℝ) < (k_lima : ℝ) + 3 / 2 := hm ▸ hμtil_lt_hi y
    have hloZ : 2 * k_lima - 1 < 2 * m := by
      have h : ((2 * k_lima - 1 : ℤ) : ℝ) < ((2 * m : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h
    have hhiZ : 2 * m < 2 * k_lima + 3 := by
      have h : ((2 * m : ℤ) : ℝ) < ((2 * k_lima + 3 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h
    have hm_cases : m = k_lima ∨ m = k_lima + 1 := by omega
    rcases hm_cases with rfl | rfl
    · exact Or.inl hm
    · right; rw [hm]; push_cast; ring

  have hk_cases : k_lima = -1 ∨ k_lima = 0 := by
    have hy_not_O : y_inf ∉ e '' O_mid := by
      intro hyO
      exact hy_inf_not_R0 (hKlift_sub_R0
        (Set.image_mono (Set.Subset.trans hSub_Omid_Cmid hSub_Cmid_C54) hyO))
    rcases hμtil_two_vals y_inf hy_not_O with h0 | h1
    · rw [hμtil_yinf] at h0
      right; exact_mod_cast h0.symm
    · rw [hμtil_yinf] at h1
      have h1' : ((k_lima + 1 : ℤ) : ℝ) = (0 : ℝ) := by push_cast; linarith
      have hk1 : k_lima + 1 = 0 := Int.cast_eq_zero.mp h1'
      left; omega

  have hNorm : ∃ (e_norm : R3 → R3) (μ_hat : R3 → ℝ),
      ContinuousOn e_norm C54 ∧
      Set.InjOn e_norm C54 ∧
      Continuous μ_hat ∧
      e_norm '' C54 = e '' C_mid ∧
      (∀ x ∈ S₁, e_norm x = e x) ∧
      (∀ x ∈ C54, μ_hat (e_norm x) = 5 / 2 - 2 * srbCubeNorm x) ∧
      (∀ y : R3, y ∉ e_norm '' C54 → μ_hat y = 0 ∨ μ_hat y = 1) ∧
      (∀ y : R3, y ∉ openCube3 R₀ → μ_hat y = 0) ∧
      (∃ w_in : R3, w_in ∉ e_norm '' C54 ∧ μ_hat w_in = 1) := by
    rcases hk_cases with hk_neg1 | hk_zero
    · 
      let τ_p : R3 → R3 := fun x => ((srbCubeNorm x + 1) / (2 * srbCubeNorm x)) • x
      let τ_p_inv : R3 → R3 := fun y => ((2 * srbCubeNorm y - 1) / srbCubeNorm y) • y
      have hCont_τp : ContinuousOn τ_p C54 := by
        have hc : ContinuousOn (fun x : R3 => (srbCubeNorm x + 1) / (2 * srbCubeNorm x)) C54 := by
          refine ContinuousOn.div (hCont_r.continuousOn.add continuousOn_const)
            (continuousOn_const.mul hCont_r.continuousOn) ?_
          intro x hx; have hrx := (hShell_iff (3 / 4) (5 / 4) x).mp hx; linarith
        exact hc.smul continuousOn_id
      have hτp_norm : ∀ x ∈ C54, srbCubeNorm (τ_p x) = (srbCubeNorm x + 1) / 2 := by
        intro x hx
        have hrx := (hShell_iff (3 / 4) (5 / 4) x).mp hx
        have hpos : 0 < srbCubeNorm x := by linarith
        have hc : 0 ≤ (srbCubeNorm x + 1) / (2 * srbCubeNorm x) :=
          div_nonneg (by linarith) (by linarith)
        dsimp [τ_p]
        rw [hr_smul _ _ hc]
        have h2ne : 2 * srbCubeNorm x ≠ 0 := by linarith
        calc (srbCubeNorm x + 1) / (2 * srbCubeNorm x) * srbCubeNorm x
            = ((srbCubeNorm x + 1) / 2) * ((2 * srbCubeNorm x) / (2 * srbCubeNorm x)) := by ring
          _ = (srbCubeNorm x + 1) / 2 := by rw [div_self h2ne, mul_one]
      have hMaps_τp : Set.MapsTo τ_p C54 C_mid := by
        intro x hx
        have hrx := (hShell_iff (3 / 4) (5 / 4) x).mp hx
        rw [show τ_p x ∈ C_mid ↔ 7 / 8 ≤ srbCubeNorm (τ_p x) ∧ srbCubeNorm (τ_p x) ≤ 9 / 8 from
          hShell_iff (7 / 8) (9 / 8) _, hτp_norm x hx]
        exact ⟨by linarith, by linarith⟩
      have hLeft_τp : ∀ x ∈ C54, τ_p_inv (τ_p x) = x := by
        intro x hx
        have hrx := (hShell_iff (3 / 4) (5 / 4) x).mp hx
        have h2ne : 2 * srbCubeNorm x ≠ 0 := by linarith
        have hd2 : (srbCubeNorm x + 1) / 2 ≠ 0 := by linarith
        dsimp [τ_p_inv]
        rw [hτp_norm x hx]
        dsimp [τ_p]
        rw [smul_smul]
        have hm : (2 * ((srbCubeNorm x + 1) / 2) - 1) / ((srbCubeNorm x + 1) / 2) *
            ((srbCubeNorm x + 1) / (2 * srbCubeNorm x)) = 1 := by
          have htop : 2 * ((srbCubeNorm x + 1) / 2) - 1 = srbCubeNorm x := by ring
          rw [htop]
          apply mul_left_cancel₀ (mul_ne_zero hd2 h2ne)
          calc (((srbCubeNorm x + 1) / 2) * (2 * srbCubeNorm x)) *
                (srbCubeNorm x / ((srbCubeNorm x + 1) / 2) *
                  ((srbCubeNorm x + 1) / (2 * srbCubeNorm x)))
              = (((srbCubeNorm x + 1) / 2) * (srbCubeNorm x / ((srbCubeNorm x + 1) / 2))) *
                ((2 * srbCubeNorm x) * ((srbCubeNorm x + 1) / (2 * srbCubeNorm x))) := by ring
            _ = srbCubeNorm x * (srbCubeNorm x + 1) := by
                rw [mul_div_cancel₀ _ hd2, mul_div_cancel₀ _ h2ne]
            _ = (((srbCubeNorm x + 1) / 2) * (2 * srbCubeNorm x)) * 1 := by ring
        rw [hm, one_smul]
      have hImg_τp : τ_p '' C54 = C_mid := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hMaps_τp hx
        · intro hy
          have hry := (hShell_iff (7 / 8) (9 / 8) y).mp hy
          have hy_ne : srbCubeNorm y ≠ 0 := by linarith
          let x := τ_p_inv y
          have hc : 0 ≤ (2 * srbCubeNorm y - 1) / srbCubeNorm y :=
            div_nonneg (by linarith) (by linarith)
          have hrx : srbCubeNorm x = 2 * srbCubeNorm y - 1 := by
            dsimp [x, τ_p_inv]; rw [hr_smul _ _ hc, div_mul_cancel₀ _ hy_ne]
          have hxC : x ∈ C54 := by
            rw [show x ∈ C54 ↔ 3 / 4 ≤ srbCubeNorm x ∧ srbCubeNorm x ≤ 5 / 4 from
              hShell_iff (3 / 4) (5 / 4) x, hrx]
            exact ⟨by linarith, by linarith⟩
          refine ⟨x, hxC, ?_⟩
          dsimp [x, τ_p, τ_p_inv]
          rw [hrx, smul_smul]
          have hd : 2 * (2 * srbCubeNorm y - 1) ≠ 0 := by linarith
          have hm : (2 * srbCubeNorm y - 1 + 1) / (2 * (2 * srbCubeNorm y - 1)) *
              ((2 * srbCubeNorm y - 1) / srbCubeNorm y) = 1 := by
            have h1 : (2 * srbCubeNorm y - 1 + 1) / (2 * (2 * srbCubeNorm y - 1)) =
                srbCubeNorm y / (2 * srbCubeNorm y - 1) := by
              rw [div_eq_div_iff hd (by linarith)]; ring
            rw [h1, div_mul_div_cancel₀ (by linarith), div_self hy_ne]
          rw [hm, one_smul]
      have hImg_enorm : (fun x => e (τ_p x)) '' C54 = e '' C_mid := by
        change (e ∘ τ_p) '' C54 = e '' C_mid
        rw [Set.image_comp, hImg_τp]
      refine ⟨fun x => e (τ_p x), fun y => -μ_til y,
        hCont_e.comp hCont_τp (fun x hx => hSub_Cmid_C54 (hMaps_τp hx)), ?_, hCont_μtil.neg,
        hImg_enorm, ?_, ?_, ?_, ?_, ?_⟩
      · intro x₁ hx₁ x₂ hx₂ hEq
        have hτ : τ_p x₁ = τ_p x₂ :=
          hInj_e (hSub_Cmid_C54 (hMaps_τp hx₁)) (hSub_Cmid_C54 (hMaps_τp hx₂)) hEq
        calc x₁ = τ_p_inv (τ_p x₁) := (hLeft_τp x₁ hx₁).symm
          _ = τ_p_inv (τ_p x₂) := congrArg τ_p_inv hτ
          _ = x₂ := hLeft_τp x₂ hx₂
      · intro x hxS
        have hrx : srbCubeNorm x = 1 := (hSphere_iff 1 x).mp hxS
        have hτx : τ_p x = x := by
          dsimp [τ_p]; rw [hrx]; norm_num
        dsimp only; rw [hτx]
      · intro x hx
        dsimp only
        rw [hμtil_on_Cmid (τ_p x) (hMaps_τp hx), hτp_norm x hx, hk_neg1]
        push_cast; ring
      · intro y hy
        rw [hImg_enorm] at hy
        have hyO : y ∉ e '' O_mid := fun h => hy (Set.image_mono hSub_Omid_Cmid h)
        rcases hμtil_two_vals y hyO with h0 | h1
        · right; dsimp only; rw [h0, hk_neg1]; norm_num
        · left; dsimp only; rw [h1, hk_neg1]; norm_num
      · intro y hy; dsimp only; rw [hμtil_outside_R0 y hy, neg_zero]
      · let C_minus : Set R3 := closedCube3 (7 / 8) \ openCube3 (3 / 4)
        have hPre_Cm : IsPreconnected C_minus := by
          have hEq : C_minus = {x : R3 | srbCubeNorm x ∈ Set.Icc (3 / 4) (7 / 8)} := by
            ext x; exact hShell_iff (3 / 4) (7 / 8) x
          rw [hEq]
          exact hPreShell (Set.Icc (3 / 4) (7 / 8)) isPreconnected_Icc (fun t ht => by linarith [ht.1])
        have hSub_Cm_C54 : C_minus ⊆ C54 := by
          intro x hx
          have hrx := (hShell_iff (3 / 4) (7 / 8) x).mp hx
          exact (hShell_iff (3 / 4) (5 / 4) x).mpr ⟨hrx.1, by linarith⟩
        let x_w : R3 := mkR3 (13 / 16) 0 0
        have hx_w_norm : srbCubeNorm x_w = 13 / 16 := by
          unfold srbCubeNorm; rw [hmk0, hmk1, hmk2]; norm_num
        have hx_w_Cm : x_w ∈ C_minus := by
          rw [show x_w ∈ C_minus ↔ 3 / 4 ≤ srbCubeNorm x_w ∧ srbCubeNorm x_w ≤ 7 / 8 from
            hShell_iff (3 / 4) (7 / 8) x_w, hx_w_norm]
          constructor <;> norm_num
        have hx_78_Cm : x_78 ∈ C_minus := by
          rw [show x_78 ∈ C_minus ↔ 3 / 4 ≤ srbCubeNorm x_78 ∧ srbCubeNorm x_78 ≤ 7 / 8 from
            hShell_iff (3 / 4) (7 / 8) x_78, hx_78_norm]
          constructor <;> norm_num
        have hPre_eCm : IsPreconnected (e '' C_minus) :=
          hPre_Cm.image e (hCont_e.mono hSub_Cm_C54)
        have heCm_sub : e '' C_minus ⊆ {y : R3 | μ_til y < -(1 / 2 : ℝ)} ∪ {y : R3 | -(1 / 2 : ℝ) < μ_til y} := by
          rintro _ ⟨x, hxCm, rfl⟩
          have hx_not_O : e x ∉ e '' O_mid := by
            rintro ⟨x', hx'O, hEq⟩
            have hxx' : x' = x := hInj_e (hSub_Cmid_C54 (hSub_Omid_Cmid hx'O)) (hSub_Cm_C54 hxCm) hEq
            have hrx' := (hOpenShell_iff (7 / 8) (9 / 8) x').mp hx'O
            have hrx := (hShell_iff (3 / 4) (7 / 8) x).mp hxCm
            rw [hxx'] at hrx'; linarith
          rcases hμtil_two_vals (e x) hx_not_O with h0 | h1
          · left; change μ_til (e x) < -(1 / 2 : ℝ); rw [h0, hk_neg1]; norm_num
          · right; change -(1 / 2 : ℝ) < μ_til (e x); rw [h1, hk_neg1]; norm_num
        have heCm_left : e '' C_minus ⊆ {y : R3 | μ_til y < -(1 / 2 : ℝ)} :=
          hPre_eCm.subset_left_of_subset_union
            (isOpen_lt hCont_μtil continuous_const) (isOpen_lt continuous_const hCont_μtil)
            (Set.disjoint_left.mpr fun y h1 h2 => by dsimp at h1 h2; linarith)
            heCm_sub
            ⟨e x_78, Set.mem_image_of_mem e hx_78_Cm, by
              change μ_til (e x_78) < -(1 / 2 : ℝ); rw [hk_lima, hk_neg1]; norm_num⟩
        have hx_w_not_Cmid : e x_w ∉ e '' C_mid := by
          rintro ⟨x', hx'C, hEq⟩
          have hxx' : x' = x_w := hInj_e (hSub_Cmid_C54 hx'C) (hSub_Cm_C54 hx_w_Cm) hEq
          have hrx' := (hShell_iff (7 / 8) (9 / 8) x').mp hx'C
          rw [hxx', hx_w_norm] at hrx'; linarith
        refine ⟨e x_w, hImg_enorm.symm ▸ hx_w_not_Cmid, ?_⟩
        have hlt_neg : μ_til (e x_w) < -(1 / 2 : ℝ) := heCm_left (Set.mem_image_of_mem e hx_w_Cm)
        have hnO : e x_w ∉ e '' O_mid := fun h => hx_w_not_Cmid (Set.image_mono hSub_Omid_Cmid h)
        rcases hμtil_two_vals (e x_w) hnO with h0 | h1
        · dsimp only; rw [h0, hk_neg1]; norm_num
        · rw [h1, hk_neg1] at hlt_neg; norm_num at hlt_neg
    · 
      let τ_m : R3 → R3 := fun x => ((3 - srbCubeNorm x) / (2 * srbCubeNorm x)) • x
      let τ_m_inv : R3 → R3 := fun y => ((3 - 2 * srbCubeNorm y) / srbCubeNorm y) • y
      have hCont_τm : ContinuousOn τ_m C54 := by
        have hc : ContinuousOn (fun x : R3 => (3 - srbCubeNorm x) / (2 * srbCubeNorm x)) C54 := by
          refine ContinuousOn.div (continuousOn_const.sub hCont_r.continuousOn)
            (continuousOn_const.mul hCont_r.continuousOn) ?_
          intro x hx; have hrx := (hShell_iff (3 / 4) (5 / 4) x).mp hx; linarith
        exact hc.smul continuousOn_id
      have hτm_norm : ∀ x ∈ C54, srbCubeNorm (τ_m x) = (3 - srbCubeNorm x) / 2 := by
        intro x hx
        have hrx := (hShell_iff (3 / 4) (5 / 4) x).mp hx
        have hc : 0 ≤ (3 - srbCubeNorm x) / (2 * srbCubeNorm x) :=
          div_nonneg (by linarith) (by linarith)
        dsimp [τ_m]
        rw [hr_smul _ _ hc]
        have h2ne : 2 * srbCubeNorm x ≠ 0 := by linarith
        calc (3 - srbCubeNorm x) / (2 * srbCubeNorm x) * srbCubeNorm x
            = ((3 - srbCubeNorm x) / 2) * ((2 * srbCubeNorm x) / (2 * srbCubeNorm x)) := by ring
          _ = (3 - srbCubeNorm x) / 2 := by rw [div_self h2ne, mul_one]
      have hMaps_τm : Set.MapsTo τ_m C54 C_mid := by
        intro x hx
        have hrx := (hShell_iff (3 / 4) (5 / 4) x).mp hx
        rw [show τ_m x ∈ C_mid ↔ 7 / 8 ≤ srbCubeNorm (τ_m x) ∧ srbCubeNorm (τ_m x) ≤ 9 / 8 from
          hShell_iff (7 / 8) (9 / 8) _, hτm_norm x hx]
        exact ⟨by linarith, by linarith⟩
      have hLeft_τm : ∀ x ∈ C54, τ_m_inv (τ_m x) = x := by
        intro x hx
        have hrx := (hShell_iff (3 / 4) (5 / 4) x).mp hx
        have h2ne : 2 * srbCubeNorm x ≠ 0 := by linarith
        have hd2 : (3 - srbCubeNorm x) / 2 ≠ 0 := by linarith
        dsimp [τ_m_inv]
        rw [hτm_norm x hx]
        dsimp [τ_m]
        rw [smul_smul]
        have hm : (3 - 2 * ((3 - srbCubeNorm x) / 2)) / ((3 - srbCubeNorm x) / 2) *
            ((3 - srbCubeNorm x) / (2 * srbCubeNorm x)) = 1 := by
          have htop : 3 - 2 * ((3 - srbCubeNorm x) / 2) = srbCubeNorm x := by ring
          rw [htop]
          apply mul_left_cancel₀ (mul_ne_zero hd2 h2ne)
          calc (((3 - srbCubeNorm x) / 2) * (2 * srbCubeNorm x)) *
                (srbCubeNorm x / ((3 - srbCubeNorm x) / 2) *
                  ((3 - srbCubeNorm x) / (2 * srbCubeNorm x)))
              = (((3 - srbCubeNorm x) / 2) * (srbCubeNorm x / ((3 - srbCubeNorm x) / 2))) *
                ((2 * srbCubeNorm x) * ((3 - srbCubeNorm x) / (2 * srbCubeNorm x))) := by ring
            _ = srbCubeNorm x * (3 - srbCubeNorm x) := by
                rw [mul_div_cancel₀ _ hd2, mul_div_cancel₀ _ h2ne]
            _ = (((3 - srbCubeNorm x) / 2) * (2 * srbCubeNorm x)) * 1 := by ring
        rw [hm, one_smul]
      have hImg_τm : τ_m '' C54 = C_mid := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hMaps_τm hx
        · intro hy
          have hry := (hShell_iff (7 / 8) (9 / 8) y).mp hy
          have hy_ne : srbCubeNorm y ≠ 0 := by linarith
          let x := τ_m_inv y
          have hc : 0 ≤ (3 - 2 * srbCubeNorm y) / srbCubeNorm y :=
            div_nonneg (by linarith) (by linarith)
          have hrx : srbCubeNorm x = 3 - 2 * srbCubeNorm y := by
            dsimp [x, τ_m_inv]; rw [hr_smul _ _ hc, div_mul_cancel₀ _ hy_ne]
          have hxC : x ∈ C54 := by
            rw [show x ∈ C54 ↔ 3 / 4 ≤ srbCubeNorm x ∧ srbCubeNorm x ≤ 5 / 4 from
              hShell_iff (3 / 4) (5 / 4) x, hrx]
            exact ⟨by linarith, by linarith⟩
          refine ⟨x, hxC, ?_⟩
          dsimp [x, τ_m, τ_m_inv]
          rw [hrx, smul_smul]
          have hd : 2 * (3 - 2 * srbCubeNorm y) ≠ 0 := by linarith
          have hm : (3 - (3 - 2 * srbCubeNorm y)) / (2 * (3 - 2 * srbCubeNorm y)) *
              ((3 - 2 * srbCubeNorm y) / srbCubeNorm y) = 1 := by
            have h1 : (3 - (3 - 2 * srbCubeNorm y)) / (2 * (3 - 2 * srbCubeNorm y)) =
                srbCubeNorm y / (3 - 2 * srbCubeNorm y) := by
              rw [div_eq_div_iff hd (by linarith)]; ring
            rw [h1, div_mul_div_cancel₀ (by linarith), div_self hy_ne]
          rw [hm, one_smul]
      have hImg_enorm : (fun x => e (τ_m x)) '' C54 = e '' C_mid := by
        change (e ∘ τ_m) '' C54 = e '' C_mid
        rw [Set.image_comp, hImg_τm]
      refine ⟨fun x => e (τ_m x), μ_til,
        hCont_e.comp hCont_τm (fun x hx => hSub_Cmid_C54 (hMaps_τm hx)), ?_, hCont_μtil,
        hImg_enorm, ?_, ?_, ?_, hμtil_outside_R0, ?_⟩
      · intro x₁ hx₁ x₂ hx₂ hEq
        have hτ : τ_m x₁ = τ_m x₂ :=
          hInj_e (hSub_Cmid_C54 (hMaps_τm hx₁)) (hSub_Cmid_C54 (hMaps_τm hx₂)) hEq
        calc x₁ = τ_m_inv (τ_m x₁) := (hLeft_τm x₁ hx₁).symm
          _ = τ_m_inv (τ_m x₂) := congrArg τ_m_inv hτ
          _ = x₂ := hLeft_τm x₂ hx₂
      · intro x hxS
        have hrx : srbCubeNorm x = 1 := (hSphere_iff 1 x).mp hxS
        have hτx : τ_m x = x := by
          dsimp [τ_m]; rw [hrx]; norm_num
        dsimp only; rw [hτx]
      · intro x hx
        dsimp only
        rw [hμtil_on_Cmid (τ_m x) (hMaps_τm hx), hτm_norm x hx, hk_zero]
        push_cast; ring
      · intro y hy
        rw [hImg_enorm] at hy
        have hyO : y ∉ e '' O_mid := fun h => hy (Set.image_mono hSub_Omid_Cmid h)
        rcases hμtil_two_vals y hyO with h0 | h1
        · left; rw [h0, hk_zero]; norm_num
        · right; rw [h1, hk_zero]; norm_num
      · let C_plus : Set R3 := closedCube3 (5 / 4) \ openCube3 (9 / 8)
        have hPre_Cp : IsPreconnected C_plus := by
          have hEq : C_plus = {x : R3 | srbCubeNorm x ∈ Set.Icc (9 / 8) (5 / 4)} := by
            ext x; exact hShell_iff (9 / 8) (5 / 4) x
          rw [hEq]
          exact hPreShell (Set.Icc (9 / 8) (5 / 4)) isPreconnected_Icc (fun t ht => by linarith [ht.1])
        have hSub_Cp_C54 : C_plus ⊆ C54 := by
          intro x hx
          have hrx := (hShell_iff (9 / 8) (5 / 4) x).mp hx
          exact (hShell_iff (3 / 4) (5 / 4) x).mpr ⟨by linarith, hrx.2⟩
        let x_98 : R3 := mkR3 (9 / 8) 0 0
        have hx_98_norm : srbCubeNorm x_98 = 9 / 8 := by
          unfold srbCubeNorm; rw [hmk0, hmk1, hmk2]; norm_num
        have hx_98_Cmid : x_98 ∈ C_mid := by
          rw [show x_98 ∈ C_mid ↔ 7 / 8 ≤ srbCubeNorm x_98 ∧ srbCubeNorm x_98 ≤ 9 / 8 from
            hShell_iff (7 / 8) (9 / 8) x_98, hx_98_norm]
          constructor <;> norm_num
        have hx_98_Cp : x_98 ∈ C_plus := by
          rw [show x_98 ∈ C_plus ↔ 9 / 8 ≤ srbCubeNorm x_98 ∧ srbCubeNorm x_98 ≤ 5 / 4 from
            hShell_iff (9 / 8) (5 / 4) x_98, hx_98_norm]
          constructor <;> norm_num
        let x_w : R3 := mkR3 (19 / 16) 0 0
        have hx_w_norm : srbCubeNorm x_w = 19 / 16 := by
          unfold srbCubeNorm; rw [hmk0, hmk1, hmk2]; norm_num
        have hx_w_Cp : x_w ∈ C_plus := by
          rw [show x_w ∈ C_plus ↔ 9 / 8 ≤ srbCubeNorm x_w ∧ srbCubeNorm x_w ≤ 5 / 4 from
            hShell_iff (9 / 8) (5 / 4) x_w, hx_w_norm]
          constructor <;> norm_num
        have hPre_eCp : IsPreconnected (e '' C_plus) :=
          hPre_Cp.image e (hCont_e.mono hSub_Cp_C54)
        have heCp_sub : e '' C_plus ⊆ {y : R3 | (1 / 2 : ℝ) < μ_til y} ∪ {y : R3 | μ_til y < (1 / 2 : ℝ)} := by
          rintro _ ⟨x, hxCp, rfl⟩
          have hx_not_O : e x ∉ e '' O_mid := by
            rintro ⟨x', hx'O, hEq⟩
            have hxx' : x' = x := hInj_e (hSub_Cmid_C54 (hSub_Omid_Cmid hx'O)) (hSub_Cp_C54 hxCp) hEq
            have hrx' := (hOpenShell_iff (7 / 8) (9 / 8) x').mp hx'O
            have hrx := (hShell_iff (9 / 8) (5 / 4) x).mp hxCp
            rw [hxx'] at hrx'; linarith
          rcases hμtil_two_vals (e x) hx_not_O with h0 | h1
          · right; change μ_til (e x) < (1 / 2 : ℝ); rw [h0, hk_zero]; norm_num
          · left; change (1 / 2 : ℝ) < μ_til (e x); rw [h1, hk_zero]; norm_num
        have heCp_left : e '' C_plus ⊆ {y : R3 | (1 / 2 : ℝ) < μ_til y} :=
          hPre_eCp.subset_left_of_subset_union
            (isOpen_lt continuous_const hCont_μtil) (isOpen_lt hCont_μtil continuous_const)
            (Set.disjoint_left.mpr fun y h1 h2 => by dsimp at h1 h2; linarith)
            heCp_sub
            ⟨e x_98, Set.mem_image_of_mem e hx_98_Cp, by
              change (1 / 2 : ℝ) < μ_til (e x_98)
              rw [hμtil_on_Cmid x_98 hx_98_Cmid, hx_98_norm, hk_zero]; norm_num⟩
        have hx_w_not_Cmid : e x_w ∉ e '' C_mid := by
          rintro ⟨x', hx'C, hEq⟩
          have hxx' : x' = x_w := hInj_e (hSub_Cmid_C54 hx'C) (hSub_Cp_C54 hx_w_Cp) hEq
          have hrx' := (hShell_iff (7 / 8) (9 / 8) x').mp hx'C
          rw [hxx', hx_w_norm] at hrx'; linarith
        refine ⟨e x_w, hImg_enorm.symm ▸ hx_w_not_Cmid, ?_⟩
        have hgt_half : (1 / 2 : ℝ) < μ_til (e x_w) := heCp_left (Set.mem_image_of_mem e hx_w_Cp)
        have hnO : e x_w ∉ e '' O_mid := fun h => hx_w_not_Cmid (Set.image_mono hSub_Omid_Cmid h)
        rcases hμtil_two_vals (e x_w) hnO with h0 | h1
        · rw [h0, hk_zero] at hgt_half; norm_num at hgt_half
        · rw [h1, hk_zero]; norm_num

  obtain ⟨e_norm, μ_hat, hCont_enorm, hInj_enorm, hCont_μhat, hImg_enorm,
    henorm_S1, hμhat_on_C54, hμhat_outside, hμhat_outside_R0, ⟨w_in, hw_in_not, hw_in_val⟩⟩ := hNorm

  have hCl_enormC54 : IsClosed (e_norm '' C54) := by
    rw [hImg_enorm]; exact hComp_eCmid.isClosed

  let U_in : Set R3 := {y : R3 | y ∉ e_norm '' C54 ∧ 1 / 2 < μ_hat y}
  let U_out : Set R3 := {y : R3 | y ∉ e_norm '' C54 ∧ μ_hat y < 1 / 2}

  have hOpen_Uin : IsOpen U_in :=
    (isOpen_compl_iff.mpr hCl_enormC54).inter (isOpen_lt continuous_const hCont_μhat)
  have hOpen_Uout : IsOpen U_out :=
    (isOpen_compl_iff.mpr hCl_enormC54).inter (isOpen_lt hCont_μhat continuous_const)
  have hNE_Uin : U_in.Nonempty := ⟨w_in, hw_in_not, by rw [hw_in_val]; norm_num⟩
  have hNE_Uout : U_out.Nonempty := by
    refine ⟨y_inf, ?_, ?_⟩
    · rw [hImg_enorm]
      intro hy
      exact hy_inf_not_R0 (hKlift_sub_R0 (Set.image_mono hSub_Cmid_C54 hy))
    · rw [hμhat_outside_R0 y_inf hy_inf_not_R0]; norm_num
  have hBd_Uin : Bornology.IsBounded U_in := by
    refine (hCompactCube R₀).isBounded.subset ?_
    intro y ⟨_, hy_gt⟩
    have hyR0 : y ∈ openCube3 R₀ := by
      by_contra hnot
      have h0 := hμhat_outside_R0 y hnot
      linarith
    exact fun i => le_of_lt (hyR0 i)
  have hDisj_Uin_Uout : Disjoint U_in U_out := by
    rw [Set.disjoint_left]; rintro y ⟨_, h1⟩ ⟨_, h2⟩; linarith
  have hCompl_enorm : (e_norm '' C54)ᶜ = U_in ∪ U_out := by
    ext y
    simp only [U_in, U_out, Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro hy
      rcases hμhat_outside y hy with h0 | h1
      · exact Or.inr ⟨hy, by rw [h0]; norm_num⟩
      · exact Or.inl ⟨hy, by rw [h1]; norm_num⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy

  have hBdry_Uin : closure U_in \ U_in ⊆ e_norm '' (closedCube3 (3 / 4) \ openCube3 (3 / 4)) := by
    have hCl1 : closure U_in ⊆ {y : R3 | μ_hat y = 1} := by
      refine closure_minimal ?_ (isClosed_eq hCont_μhat continuous_const)
      rintro y ⟨hy_not, hy_gt⟩
      rcases hμhat_outside y hy_not with h0 | h1
      · linarith
      · exact h1
    rintro y ⟨hy_cl, hy_not_Uin⟩
    have hy1 : μ_hat y = 1 := hCl1 hy_cl
    have hy_mem : y ∈ e_norm '' C54 := by
      by_contra hnot
      exact hy_not_Uin ⟨hnot, by rw [hy1]; norm_num⟩
    rcases hy_mem with ⟨x, hxC, rfl⟩
    rw [hμhat_on_C54 x hxC] at hy1
    have hrx : srbCubeNorm x = 3 / 4 := by linarith
    exact Set.mem_image_of_mem e_norm ((hSphere_iff (3 / 4) x).mpr hrx)

  have hBdry_Uout : closure U_out \ U_out ⊆ e_norm '' (closedCube3 (5 / 4) \ openCube3 (5 / 4)) := by
    have hCl0 : closure U_out ⊆ {y : R3 | μ_hat y = 0} := by
      refine closure_minimal ?_ (isClosed_eq hCont_μhat continuous_const)
      rintro y ⟨hy_not, hy_lt⟩
      rcases hμhat_outside y hy_not with h0 | h1
      · exact h0
      · linarith
    rintro y ⟨hy_cl, hy_not_Uout⟩
    have hy0 : μ_hat y = 0 := hCl0 hy_cl
    have hy_mem : y ∈ e_norm '' C54 := by
      by_contra hnot
      exact hy_not_Uout ⟨hnot, by rw [hy0]; norm_num⟩
    rcases hy_mem with ⟨x, hxC, rfl⟩
    rw [hμhat_on_C54 x hxC] at hy0
    have hrx : srbCubeNorm x = 5 / 4 := by linarith
    exact Set.mem_image_of_mem e_norm ((hSphere_iff (5 / 4) x).mpr hrx)

  obtain ⟨B_homeo, B_homeo_inv, hCont_Bh, hCont_Bhinv, hMaps_Bh, hMaps_Bhinv,
      hLeft_Bh, hRight_Bh, hBh_bdry⟩ :=
    hBrown e_norm U_in U_out hCont_enorm hInj_enorm hOpen_Uin hOpen_Uout
      hNE_Uin hNE_Uout hBd_Uin hDisj_Uin_Uout hCompl_enorm hBdry_Uin hBdry_Uout

  let E_in : Set R3 := U_in ∪ e_norm '' (closedCube3 1 \ openCube3 (3 / 4))
  let U_ball : Set R3 := {y : R3 | 1 / 2 < μ_hat y}

  have hEin_eq : E_in = {y : R3 | 1 / 2 ≤ μ_hat y} := by
    ext y
    simp only [E_in, U_in, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨_, hy_gt⟩ | ⟨x, hx1, rfl⟩)
      · exact le_of_lt hy_gt
      · have hrx := (hShell_iff (3 / 4) 1 x).mp hx1
        have hxC : x ∈ C54 := (hShell_iff (3 / 4) (5 / 4) x).mpr ⟨hrx.1, by linarith⟩
        rw [hμhat_on_C54 x hxC]; linarith
    · intro hle
      by_cases hyC : y ∈ e_norm '' C54
      · right
        rcases hyC with ⟨x, hxC, rfl⟩
        rw [hμhat_on_C54 x hxC] at hle
        have hrx := (hShell_iff (3 / 4) (5 / 4) x).mp hxC
        exact Set.mem_image_of_mem e_norm ((hShell_iff (3 / 4) 1 x).mpr ⟨hrx.1, by linarith⟩)
      · left
        rcases hμhat_outside y hyC with h0 | h1
        · linarith
        · exact ⟨hyC, by rw [h1]; norm_num⟩

  have hLevel_half : {y : R3 | μ_hat y = 1 / 2} = e '' S₁ := by
    ext y
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hhalf
      have hyC : y ∈ e_norm '' C54 := by
        by_contra hnot
        rcases hμhat_outside y hnot with h0 | h1 <;> linarith
      rcases hyC with ⟨x, hxC, rfl⟩
      rw [hμhat_on_C54 x hxC] at hhalf
      have hrx : srbCubeNorm x = 1 := by linarith
      have hxS : x ∈ S₁ := (hSphere_iff 1 x).mpr hrx
      rw [henorm_S1 x hxS]
      exact Set.mem_image_of_mem e hxS
    · rintro ⟨x, hxS, rfl⟩
      have hrx : srbCubeNorm x = 1 := (hSphere_iff 1 x).mp hxS
      have hxC : x ∈ C54 := (hShell_iff (3 / 4) (5 / 4) x).mpr ⟨by linarith, by linarith⟩
      rw [← henorm_S1 x hxS, hμhat_on_C54 x hxC, hrx]
      norm_num

  have hOpen_Uball : IsOpen U_ball := isOpen_lt continuous_const hCont_μhat
  have hDisj_Uball_S1 : Disjoint U_ball (e '' S₁) := by
    rw [← hLevel_half, Set.disjoint_left]
    intro y h1 h2; dsimp [U_ball] at h1 h2; linarith
  have hEin_split : E_in = U_ball ∪ e '' S₁ := by
    rw [hEin_eq, ← hLevel_half]
    ext y; simp only [U_ball, Set.mem_setOf_eq, Set.mem_union]
    exact ⟨fun h => lt_or_eq_of_le h |>.imp id Eq.symm,
      fun h => h.elim le_of_lt (fun heq => le_of_eq heq.symm)⟩

  have hComp_Ein : IsCompact E_in := by
    refine IsCompact.of_isClosed_subset (hCompactCube R₀) ?_ ?_
    · rw [hEin_eq]; exact isClosed_le continuous_const hCont_μhat
    · intro y hy
      rw [hEin_eq] at hy
      change (1 / 2 : ℝ) ≤ μ_hat y at hy
      have hyR0 : y ∈ openCube3 R₀ := by
        by_contra hnot
        have h0 := hμhat_outside_R0 y hnot
        linarith
      exact fun i => le_of_lt (hyR0 i)

  have hUball_eq_img : U_ball = B_homeo '' openCube3 1 := by
    ext y
    constructor
    · intro hyU
      have hyE : y ∈ E_in := by rw [hEin_split]; exact Or.inl hyU
      let x := B_homeo_inv y
      have hx_cl : x ∈ closedCube3 1 := hMaps_Bhinv hyE
      have hBxy : B_homeo x = y := hRight_Bh y hyE
      have hx_op : x ∈ openCube3 1 := by
        by_contra hnot
        have hxS : x ∈ S₁ := ⟨hx_cl, hnot⟩
        have hyS : y ∈ e '' S₁ := by
          rw [← hBxy, hBh_bdry x hxS, henorm_S1 x hxS]
          exact Set.mem_image_of_mem e hxS
        exact Set.disjoint_left.mp hDisj_Uball_S1 hyU hyS
      exact ⟨x, hx_op, hBxy⟩
    · rintro ⟨x, hx_op, rfl⟩
      have hx_cl : x ∈ closedCube3 1 := fun i => le_of_lt (hx_op i)
      have hyE : B_homeo x ∈ E_in := hMaps_Bh hx_cl
      rw [hEin_split] at hyE
      rcases hyE with hyU | ⟨x', hx'S, hEq⟩
      · exact hyU
      · exfalso
        have hEq' : B_homeo x = B_homeo x' := by
          rw [← hEq, ← henorm_S1 x' hx'S, ← hBh_bdry x' hx'S]
        have hxx' : x = x' := by
          calc x = B_homeo_inv (B_homeo x) := (hLeft_Bh x hx_cl).symm
            _ = B_homeo_inv (B_homeo x') := congrArg B_homeo_inv hEq'
            _ = x' := hLeft_Bh x' hx'S.1
        exact hx'S.2 (hxx' ▸ hx_op)

  have h0_in_open1 : (0 : R3) ∈ openCube3 1 := by
    intro i; simp
  have hNE_Uball : U_ball.Nonempty := by
    rw [hUball_eq_img]; exact ⟨B_homeo 0, Set.mem_image_of_mem B_homeo h0_in_open1⟩

  have hConv_open1 : Convex ℝ (openCube3 1) := by
    intro x hx y hy a b ha hb hab i
    change |a * x i + b * y i| < 1
    have hx' := hx i; have hy' := hy i
    calc |a * x i + b * y i|
        ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * 1 + b * 1 := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul, mul_one]; exact hy'
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' ha_pos)
              (mul_le_mul_of_nonneg_left (le_of_lt hy') hb)
      _ = 1 := by rw [← add_mul, hab, one_mul]

  have hPre_Uball : IsPreconnected U_ball := by
    rw [hUball_eq_img]
    exact hConv_open1.isPreconnected.image B_homeo
      (hCont_Bh.mono (fun _ hx i => le_of_lt (hx i)))

  have hSub_S1_C54 : S₁ ⊆ C54 := by
    intro x hx
    have hrx : srbCubeNorm x = 1 := (hSphere_iff 1 x).mp hx
    exact (hShell_iff (3 / 4) (5 / 4) x).mpr ⟨by linarith, by linarith⟩

  have hInj_proj_eS1 : Set.InjOn torus3Proj (e '' S₁) := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hEq
    rw [hProj_e x₁ (hSub_S1_C54 hx₁), hProj_e x₂ (hSub_S1_C54 hx₂)] at hEq
    rw [hInj_ψ (hSub_S1_C54 hx₁) (hSub_S1_C54 hx₂) hEq]

  have hPre_Ein : IsPreconnected E_in := by
    have hEin_img : E_in = B_homeo '' closedCube3 1 := by
      ext y
      constructor
      · intro hy; exact ⟨B_homeo_inv y, hMaps_Bhinv hy, hRight_Bh y hy⟩
      · rintro ⟨x, hx, rfl⟩; exact hMaps_Bh hx
    have hConv_cl1 : Convex ℝ (closedCube3 1) := by
      have hEq : closedCube3 1 = {x : R3 | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 1} := by
        ext x; simp only [closedCube3, Set.mem_setOf_eq]
        constructor
        · intro hx
          exact ⟨(abs_le.mp (hx 0)).1, (abs_le.mp (hx 0)).2,
            (abs_le.mp (hx 1)).1, (abs_le.mp (hx 1)).2,
            (abs_le.mp (hx 2)).1, (abs_le.mp (hx 2)).2⟩
        · rintro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩ i
          fin_cases i
          · exact abs_le.mpr ⟨h0a, h0b⟩
          · exact abs_le.mpr ⟨h1a, h1b⟩
          · exact abs_le.mpr ⟨h2a, h2b⟩
      rw [hEq]; exact hBoxConv _ _ _ _ _ _
    rw [hEin_img]
    exact hConv_cl1.isPreconnected.image B_homeo hCont_Bh

  have hInj_proj_Ein : Set.InjOn torus3Proj E_in := by
    intro x₁ hx₁ x₂ hx₂ hEq_proj
    by_contra hne_x
    let v : R3 := x₂ - x₁
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hne_x)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
    have hv_inner : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    have hv_proj0 : torus3Proj v = 0 := by
      dsimp [v]; rw [hProj_sub, hEq_proj, sub_self]
    let Sigma_sph : Set R3 := e '' S₁
    let U_ext : Set R3 := E_inᶜ
    have hUext_eq : U_ext = {y : R3 | μ_hat y < 1 / 2} := by
      ext y; simp [U_ext, hEin_eq]
    have hOpen_Uext : IsOpen U_ext := by
      rw [hUext_eq]; exact isOpen_lt hCont_μhat continuous_const
    have hDisj_ext_ball : Disjoint U_ext U_ball := by
      rw [hUext_eq, Set.disjoint_left]
      intro y h1 h2; dsimp [U_ball] at h1 h2; linarith
    have hCompl_Sigma : Sigma_sphᶜ = U_ext ∪ U_ball := by
      ext y
      have hy_iff : y ∈ Sigma_sph ↔ μ_hat y = 1 / 2 := by
        dsimp [Sigma_sph]; rw [← hLevel_half]; rfl
      simp only [Set.mem_compl_iff, hy_iff, hUext_eq, U_ball, Set.mem_union, Set.mem_setOf_eq]
      exact ⟨fun hne => lt_or_gt_of_ne hne,
        fun h heq => h.elim (fun h1 => by linarith) (fun h2 => by linarith)⟩
    have hShift_Sigma_sub : (fun y : R3 => y + v) '' Sigma_sph ⊆ U_ext ∪ U_ball := by
      rw [← hCompl_Sigma]
      rintro _ ⟨y, hySigma, rfl⟩ hy_in_Sigma
      have hpeq : torus3Proj (y + v) = torus3Proj y := by
        rw [hProj_add, hv_proj0, add_zero]
      have hy_eq : y + v = y := hInj_proj_eS1 hy_in_Sigma hySigma hpeq
      have hv0 : v = (y + v) - y := by abel
      rw [hy_eq, sub_self] at hv0
      exact hv_ne hv0
    have hCont_lin : Continuous (fun x : R3 => inner ℝ v x) :=
      continuous_const.inner continuous_id
    obtain ⟨x_max, hx_max_mem, hMax⟩ :=
      hComp_Ein.exists_isMaxOn ⟨x₁, hx₁⟩ hCont_lin.continuousOn
    have hMax' : ∀ x ∈ E_in, inner ℝ v x ≤ inner ℝ v x_max := isMaxOn_iff.mp hMax
    have hx_max_Sigma : x_max ∈ Sigma_sph := by
      have hx_split := hx_max_mem
      rw [hEin_split] at hx_split
      rcases hx_split with hxU | hxSigma
      · exfalso
        obtain ⟨ε, hε_pos, hBall_sub⟩ := Metric.isOpen_iff.mp hOpen_Uball x_max hxU
        let t_step : ℝ := ε / (2 * ‖v‖)
        have ht_pos : 0 < t_step := div_pos hε_pos (by linarith)
        let x' : R3 := x_max + t_step • v
        have hx'_ball : x' ∈ Metric.ball x_max ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : x' - x_max = t_step • v := by dsimp [x']; abel
          rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hcalc : t_step * ‖v‖ = ε / 2 := by
            dsimp [t_step]
            have h2v : 2 * ‖v‖ ≠ 0 := by linarith
            calc ε / (2 * ‖v‖) * ‖v‖ = (ε / 2) * ((2 * ‖v‖) / (2 * ‖v‖)) := by ring
              _ = ε / 2 := by rw [div_self h2v, mul_one]
          linarith
        have hx'_Ein : x' ∈ E_in := by
          rw [hEin_split]; exact Or.inl (hBall_sub hx'_ball)
        have hle := hMax' x' hx'_Ein
        have hgt : inner ℝ v x_max < inner ℝ v x' := by
          dsimp [x']
          rw [inner_add_right, inner_smul_right, hv_inner]
          have hprod : 0 < t_step * ‖v‖ ^ 2 := mul_pos ht_pos hv_sq_pos
          linarith
        linarith
      · exact hxSigma
    have hxmax_v_ext : x_max + v ∈ U_ext := by
      intro hmem
      have hle := hMax' (x_max + v) hmem
      rw [inner_add_right, hv_inner] at hle
      linarith
    have hPre_Sigma : IsPreconnected Sigma_sph :=
      hPre_S1.image e (hCont_e.mono hSub_S1_C54)
    have hPre_shiftSigma : IsPreconnected ((fun y : R3 => y + v) '' Sigma_sph) :=
      hPre_Sigma.image _ (continuous_id.add continuous_const).continuousOn
    have hShift_Sigma_ext : (fun y : R3 => y + v) '' Sigma_sph ⊆ U_ext :=
      hPre_shiftSigma.subset_left_of_subset_union hOpen_Uext hOpen_Uball hDisj_ext_ball hShift_Sigma_sub
        ⟨x_max + v, Set.mem_image_of_mem _ hx_max_Sigma, hxmax_v_ext⟩
    have hShift_Ein_sub : (fun y : R3 => y - v) '' E_in ⊆ U_ext ∪ U_ball := by
      rw [← hCompl_Sigma]
      rintro _ ⟨y, hyE, rfl⟩ hy_in_Sigma
      have hy_back : y ∈ (fun z : R3 => z + v) '' Sigma_sph :=
        ⟨y - v, hy_in_Sigma, sub_add_cancel y v⟩
      exact hShift_Sigma_ext hy_back hyE
    obtain ⟨x_min, hx_min_mem, hMin⟩ :=
      hComp_Ein.exists_isMinOn ⟨x₁, hx₁⟩ hCont_lin.continuousOn
    have hMin' : ∀ x ∈ E_in, inner ℝ v x_min ≤ inner ℝ v x := isMinOn_iff.mp hMin
    have hxmin_v_ext : x_min - v ∈ U_ext := by
      intro hmem
      have hge := hMin' (x_min - v) hmem
      rw [inner_sub_right, hv_inner] at hge
      linarith
    have hPre_shiftE : IsPreconnected ((fun y : R3 => y - v) '' E_in) :=
      hPre_Ein.image _ (continuous_id.sub continuous_const).continuousOn
    have hShift_Ein_ext : (fun y : R3 => y - v) '' E_in ⊆ U_ext :=
      hPre_shiftE.subset_left_of_subset_union hOpen_Uext hOpen_Uball hDisj_ext_ball hShift_Ein_sub
        ⟨x_min - v, Set.mem_image_of_mem _ hx_min_mem, hxmin_v_ext⟩
    have hx₁_in_shift : x₁ ∈ (fun y : R3 => y - v) '' E_in :=
      ⟨x₂, hx₂, by dsimp [v]; abel⟩
    exact hShift_Ein_ext hx₁_in_shift hx₁

  
  
  
  let D_in : Set Torus3 := torus3Proj '' E_in
  let O_in : Set Torus3 := torus3Proj '' U_ball
  let S_mid : Set Torus3 := torus3Proj '' (closedCube3 (5 / 32) \ openCube3 (5 / 32))

  obtain ⟨s_Ein, hCont_sEin, hMaps_sEin, hLeft_sEin, hRight_sEin⟩ :=
    hInvCompact (0 : R3) E_in torus3Proj hComp_Ein hCont_proj.continuousOn hInj_proj_Ein

  have hComp_Din : IsCompact D_in := hComp_Ein.image hCont_proj
  have hOpen_Oin : IsOpen O_in := hOpenMap_proj _ hOpen_Uball
  have hNE_Oin : O_in.Nonempty := hNE_Uball.image torus3Proj
  have hPre_Oin : IsPreconnected O_in := hPre_Uball.image torus3Proj hCont_proj.continuousOn
  have hOin_sub_Din : O_in ⊆ D_in :=
    Set.image_mono (by rw [hEin_split]; exact Set.subset_union_left)

  have hSmid_sub_Csmall : S_mid ⊆ torus3Proj '' C_small := by
    refine Set.image_mono ?_
    intro y hy
    have hry : srbCubeNorm y = 5 / 32 := (hSphere_iff (5 / 32) y).mp hy
    exact (hShell_iff (9 / 64) (11 / 64) y).mpr ⟨by linarith, by linarith⟩
  have hSmid_sub_Pext : S_mid ⊆ P_ext := Set.Subset.trans hSmid_sub_Csmall hSub_Csmall_Pext

  have hProj_eS1_eq : torus3Proj '' (e '' S₁) = ψ_ext '' S_mid := by
    have h1 : torus3Proj '' (e '' S₁) = ψ '' S₁ := by
      ext p
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
        exact ⟨x, hxS, (hProj_e x (hSub_S1_C54 hxS)).symm⟩
      · rintro ⟨x, hxS, rfl⟩
        exact ⟨e x, ⟨x, hxS, rfl⟩, hProj_e x (hSub_S1_C54 hxS)⟩
    have h2 : ψ '' S₁ = ψ_ext '' S_mid := by
      change (ψ_ext ∘ torus3Proj ∘ ρ_bic) '' S₁ = ψ_ext '' S_mid
      rw [Set.image_comp, Set.image_comp, hImg_ρbic_S1]
    exact h1.trans h2

  have hDin_split : D_in = O_in ∪ ψ_ext '' S_mid := by
    dsimp [D_in, O_in]
    rw [hEin_split, Set.image_union, hProj_eS1_eq]

  have hDisj_Oin_ψSmid : Disjoint O_in (ψ_ext '' S_mid) := by
    rw [← hProj_eS1_eq, Set.disjoint_left]
    rintro _ ⟨y₁, hy₁U, rfl⟩ ⟨y₂, hy₂S, hEq⟩
    have hy₁E : y₁ ∈ E_in := by rw [hEin_split]; exact Or.inl hy₁U
    have hy₂E : y₂ ∈ E_in := by rw [hEin_split]; exact Or.inr hy₂S
    have hy_eq : y₁ = y₂ := hInj_proj_Ein hy₁E hy₂E hEq.symm
    exact Set.disjoint_left.mp hDisj_Uball_S1 hy₁U (hy_eq ▸ hy₂S)

  have hDisj_KB_ψSmid : Disjoint K_B (ψ_ext '' S_mid) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨q, hqS, hEq⟩
    have hqP : q ∈ P_ext := hSmid_sub_Pext hqS
    have hw_eq : g_skel_inv q = w₁ := by
      calc g_skel_inv q = Φ₁₁'_inv (Φ₁₁' (g_skel_inv q)) :=
            (hLeft_Φ _ (hSub_XW (hMaps_ginv hqP))).symm
        _ = Φ₁₁'_inv (Φ₁₁' w₁) := congrArg Φ₁₁'_inv hEq
        _ = w₁ := hLeft_Φ w₁ (hSub_BW hw₁)
    have hw_S : w₁ ∈ S_bdry := by
      rw [← hInter_S]; exact ⟨hw_eq ▸ hMaps_ginv hqP, hw₁⟩
    have hq_bdry : q ∈ torus3Proj '' (closedCube3 (1 / 8) \ openCube3 (1 / 8)) := by
      rw [← hImg_S]
      exact ⟨w₁, hw_S, hw_eq ▸ hRight_g q hqP⟩
    exact Set.disjoint_left.mp hDisj_Csmall_18 (hSmid_sub_Csmall hqS)
      (Set.image_mono Set.sdiff_subset hq_bdry)

  have hKB_sub_union : K_B ⊆ O_in ∪ D_inᶜ := by
    intro p hpB
    by_cases hpD : p ∈ D_in
    · rw [hDin_split] at hpD
      rcases hpD with hpO | hpS
      · exact Or.inl hpO
      · exact False.elim (Set.disjoint_left.mp hDisj_KB_ψSmid hpB hpS)
    · exact Or.inr hpD

  have hKB_sub_Din : K_B ⊆ D_in := by
    by_cases hInter_KBO : (K_B ∩ O_in).Nonempty
    · have hSubO : K_B ⊆ O_in :=
        hPre_KB.subset_left_of_subset_union hOpen_Oin (isOpen_compl_iff.mpr hComp_Din.isClosed)
          (Set.disjoint_left.mpr fun _ hpO hpDc => hpDc (hOin_sub_Din hpO))
          hKB_sub_union hInter_KBO
      exact Set.Subset.trans hSubO hOin_sub_Din
    · exfalso
      have hDisj_KB_Oin : Disjoint K_B O_in :=
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hInter_KBO)
      have hDisj_KB_Din : Disjoint K_B D_in := by
        rw [hDin_split]
        exact hDisj_KB_Oin.union_right hDisj_KB_ψSmid
      have hDin_sub_KX : D_in ⊆ K_X := by
        intro p hpD
        have hpU : p ∈ K_X ∪ K_B := by rw [hUnion_KB]; exact Set.mem_univ p
        rcases hpU with hpX | hpB
        · exact hpX
        · exact False.elim (Set.disjoint_left.mp hDisj_KB_Din hpB hpD)
      have hOin_sub_KX : O_in ⊆ K_X := Set.Subset.trans hOin_sub_Din hDin_sub_KX

      let Q_D : Set Torus3 := ψ_ext_inv '' D_in
      let Q_O : Set Torus3 := ψ_ext_inv '' O_in
      have hComp_QD : IsCompact Q_D :=
        hComp_Din.image_of_continuousOn (hCont_ψinv.mono hDin_sub_KX)
      have hNE_QO : Q_O.Nonempty := hNE_Oin.image ψ_ext_inv
      have hPre_QO : IsPreconnected Q_O :=
        hPre_Oin.image ψ_ext_inv (hCont_ψinv.mono hOin_sub_KX)
      have hQO_sub_QD : Q_O ⊆ Q_D := Set.image_mono hOin_sub_Din

      have hQO_sub_Pext_diff : Q_O ⊆ P_ext \ S_mid := by
        rintro _ ⟨p, hpO, rfl⟩
        refine ⟨hMaps_ψinv (hOin_sub_KX hpO), ?_⟩
        intro hqS
        have hp_eq : ψ_ext (ψ_ext_inv p) = p := hRight_ψext p (hOin_sub_KX hpO)
        have hp_in_S : p ∈ ψ_ext '' S_mid := ⟨ψ_ext_inv p, hqS, hp_eq⟩
        exact Set.disjoint_left.mp hDisj_Oin_ψSmid hpO hp_in_S

      have hQD_sub_QOS : Q_D ⊆ Q_O ∪ S_mid := by
        dsimp [Q_D, Q_O]
        rw [hDin_split, Set.image_union]
        refine Set.union_subset_union_right _ ?_
        rintro _ ⟨_, ⟨q, hqS, rfl⟩, rfl⟩
        rw [hLeft_ψext q (hSmid_sub_Pext hqS)]
        exact hqS

      have hPext_diff_sub_union : P_ext \ S_mid ⊆ Q_O ∪ Q_Dᶜ := by
        rintro q ⟨_, hq_not_S⟩
        by_cases hqD : q ∈ Q_D
        · rcases hQD_sub_QOS hqD with hqO | hqS
          · exact Or.inl hqO
          · exact False.elim (hq_not_S hqS)
        · exact Or.inr hqD

      have hOpen_QO : IsOpen Q_O := by
        rw [← isClosed_compl_iff]
        have hQOc_eq : Q_Oᶜ = (torus3Proj '' closedCube3 (1 / 8)) ∪ (ψ_ext_inv '' (K_X \ O_in)) := by
          ext q
          simp only [Set.mem_compl_iff, Set.mem_union]
          constructor
          · intro hq_not_QO
            by_cases hqP : q ∈ P_ext
            · right
              refine ⟨ψ_ext q, ⟨hMaps_ψext hqP, ?_⟩, hLeft_ψext q hqP⟩
              intro hpO
              exact hq_not_QO ⟨ψ_ext q, hpO, hLeft_ψext q hqP⟩
            · left
              have hq_not_P : ¬ (q ∈ (Set.univ : Set Torus3) ∧ q ∉ torus3Proj '' openCube3 (1 / 8)) := hqP
              have hq_in_op : q ∈ torus3Proj '' openCube3 (1 / 8) := by
                by_contra hno
                exact hq_not_P ⟨Set.mem_univ q, hno⟩
              have hsub18 : openCube3 (1 / 8) ⊆ closedCube3 (1 / 8) := fun _ hx i => le_of_lt (hx i)
              exact Set.image_mono hsub18 hq_in_op
          · rintro (⟨x, hx_cl, rfl⟩ | ⟨p', ⟨hp'X, hp'_not_O⟩, rfl⟩) ⟨p, hpO, hEq⟩
            · have hqP : torus3Proj x ∈ P_ext := by
                rw [← hEq]; exact hMaps_ψinv (hOin_sub_KX hpO)
              by_cases hx_op : x ∈ openCube3 (1 / 8)
              · exact hqP.2 (Set.mem_image_of_mem torus3Proj hx_op)
              · have hq_S : torus3Proj x ∈ g_skel '' S_bdry := by
                  rw [hImg_S]; exact Set.mem_image_of_mem torus3Proj ⟨hx_cl, hx_op⟩
                rcases hq_S with ⟨w, hwS, hw_eq⟩
                rw [← hInter_S] at hwS
                have hginv_eq : g_skel_inv (torus3Proj x) = w := by
                  rw [← hw_eq, hLeft_g w hwS.1]
                have hp_eq : p = Φ₁₁' w := by
                  calc p = ψ_ext (ψ_ext_inv p) := (hRight_ψext p (hOin_sub_KX hpO)).symm
                    _ = ψ_ext (torus3Proj x) := congrArg ψ_ext hEq
                    _ = Φ₁₁' (g_skel_inv (torus3Proj x)) := rfl
                    _ = Φ₁₁' w := congrArg Φ₁₁' hginv_eq
                have hpB : p ∈ K_B := ⟨w, hwS.2, hp_eq.symm⟩
                exact Set.disjoint_left.mp hDisj_KB_Oin hpB hpO
            · have hpp' : p = p' := by
                calc p = ψ_ext (ψ_ext_inv p) := (hRight_ψext p (hOin_sub_KX hpO)).symm
                  _ = ψ_ext (ψ_ext_inv p') := congrArg ψ_ext hEq
                  _ = p' := hRight_ψext p' hp'X
              exact hp'_not_O (hpp' ▸ hpO)
        rw [hQOc_eq]
        have hComp1 : IsCompact (torus3Proj '' closedCube3 (1 / 8)) :=
          (hCompactCube (1 / 8)).image hCont_proj
        have hComp2 : IsCompact (ψ_ext_inv '' (K_X \ O_in)) :=
          (hComp_KX.diff hOpen_Oin).image_of_continuousOn (hCont_ψinv.mono Set.sdiff_subset)
        exact (hComp1.union hComp2).isClosed

      
      let P_collar_in : Set Torus3 := torus3Proj '' (openCube3 (5 / 32) \ openCube3 (1 / 8))
      let P_outer : Set Torus3 := (Set.univ : Set Torus3) \ (torus3Proj '' closedCube3 (5 / 32))

      have hPre_Pcollar : IsPreconnected P_collar_in := by
        have hEq : openCube3 (5 / 32) \ openCube3 (1 / 8) =
            {x : R3 | srbCubeNorm x ∈ Set.Ico (1 / 8) (5 / 32)} := by
          ext x; rw [Set.mem_sdiff, hOpenCube_iff, hOpenCube_iff, not_lt]
          simp only [Set.mem_setOf_eq, Set.mem_Ico]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
        dsimp [P_collar_in]; rw [hEq]
        exact (hPreShell (Set.Ico (1 / 8) (5 / 32)) isPreconnected_Ico
          (fun t ht => lt_of_lt_of_le (by norm_num) ht.1)).image torus3Proj hCont_proj.continuousOn

      have hPre_Pouter : IsPreconnected P_outer := by
        have hCubeHalfLift : ∀ q : Torus3, ∃ x ∈ closedCube3 (1 / 2), torus3Proj x = q := by
          intro q
          have h1d : ∀ z : AddCircle (1 : ℝ),
              ∃ t : ℝ, |t| ≤ 1 / 2 ∧ (QuotientAddGroup.mk t : AddCircle (1 : ℝ)) = z := by
            intro z
            obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
            let m : ℤ := Int.floor (a + 1 / 2)
            let t : ℝ := a - (m : ℝ)
            have hlo : (m : ℝ) ≤ a + 1 / 2 := Int.floor_le _
            have hhi : a + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
            refine ⟨t, abs_le.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, ?_⟩
            dsimp [t]
            rw [hq1_int m, sub_zero]
          obtain ⟨t₀, ht₀, hq₀⟩ := h1d q.1
          obtain ⟨t₁, ht₁, hq₁⟩ := h1d q.2.1
          obtain ⟨t₂, ht₂, hq₂⟩ := h1d q.2.2
          refine ⟨mkR3 t₀ t₁ t₂, ?_, ?_⟩
          · intro i; fin_cases i <;> dsimp [mkR3] <;> [exact ht₀; exact ht₁; exact ht₂]
          · unfold torus3Proj; rw [hmk0, hmk1, hmk2, hq₀, hq₁, hq₂]
        have hHalfNormEq : ∀ {x y : R3},
            x ∈ closedCube3 (1 / 2) → y ∈ closedCube3 (1 / 2) →
            torus3Proj x = torus3Proj y → srbCubeNorm x = srbCubeNorm y := by
          intro x y hx hy hEq
          have hcAbs : ∀ i : Fin 3,
              (QuotientAddGroup.mk (x i) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (y i) →
              |x i| = |y i| := by
            intro i hi
            have hsub : (QuotientAddGroup.mk (x i - y i) : AddCircle (1 : ℝ)) = 0 := by
              rw [QuotientAddGroup.mk_sub, hi, sub_self]
            obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hsub
            have hm' : (m : ℝ) = x i - y i := by simpa [zsmul_eq_mul] using hm
            rcases abs_le.mp (hx i) with ⟨hxlo, hxhi⟩
            rcases abs_le.mp (hy i) with ⟨hylo, hyhi⟩
            have hmlo : (-1 : ℝ) ≤ (m : ℝ) := by linarith
            have hmhi : (m : ℝ) ≤ (1 : ℝ) := by linarith
            have hmloZ : (-1 : ℤ) ≤ m := by exact_mod_cast hmlo
            have hmhiZ : m ≤ (1 : ℤ) := by exact_mod_cast hmhi
            have hm_cases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
            rcases hm_cases with rfl | rfl | rfl
            · push_cast at hm'
              have hxv : x i = -(1 / 2 : ℝ) := by linarith
              have hyv : y i = 1 / 2 := by linarith
              rw [hxv, hyv]; norm_num
            · push_cast at hm'
              have hxy : x i = y i := by linarith
              rw [hxy]
            · push_cast at hm'
              have hxv : x i = 1 / 2 := by linarith
              have hyv : y i = -(1 / 2 : ℝ) := by linarith
              rw [hxv, hyv]; norm_num
          unfold srbCubeNorm
          rw [hcAbs 0 (congrArg Prod.fst hEq),
              hcAbs 1 (congrArg (fun p => p.2.1) hEq),
              hcAbs 2 (congrArg (fun p => p.2.2) hEq)]
        have hEqOuter : P_outer = torus3Proj '' {x : R3 | srbCubeNorm x ∈ Set.Ioc (5 / 32) (1 / 2)} := by
          ext q
          simp only [P_outer, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_image, Set.mem_setOf_eq,
            Set.mem_Ioc]
          constructor
          · intro hq_not
            obtain ⟨x, hx_half, rfl⟩ := hCubeHalfLift q
            refine ⟨x, ⟨?_, (hClosedCube_iff (1 / 2) x).mp hx_half⟩, rfl⟩
            by_contra hle
            exact hq_not ⟨x, (hClosedCube_iff (5 / 32) x).mpr (not_lt.mp hle), rfl⟩
          · rintro ⟨x, ⟨hr_gt, hr_le⟩, rfl⟩ ⟨y, hy532, hEq⟩
            have hx_half : x ∈ closedCube3 (1 / 2) := (hClosedCube_iff (1 / 2) x).mpr hr_le
            have hy_half : y ∈ closedCube3 (1 / 2) :=
              fun i => le_trans (hy532 i) (by norm_num)
            have hr_eq := hHalfNormEq hx_half hy_half hEq.symm
            have hry := (hClosedCube_iff (5 / 32) y).mp hy532
            linarith
        rw [hEqOuter]
        exact (hPreShell (Set.Ioc (5 / 32) (1 / 2)) isPreconnected_Ioc
          (fun t ht => lt_trans (by norm_num) ht.1)).image torus3Proj hCont_proj.continuousOn

      have hPcollar_sub : P_collar_in ⊆ P_ext \ S_mid := by
        rintro _ ⟨x, ⟨hx532, hx_not18⟩, rfl⟩
        refine ⟨⟨Set.mem_univ _, ?_⟩, ?_⟩
        · rintro ⟨y, hy18, hEq⟩
          have hx11 : x ∈ closedCube3 (11 / 64) := fun i => le_trans (le_of_lt (hx532 i)) (by norm_num)
          have hy11 : y ∈ closedCube3 (11 / 64) := fun i => le_trans (le_of_lt (hy18 i)) (by norm_num)
          exact hx_not18 (hInj_proj_1164 hx11 hy11 hEq.symm ▸ hy18)
        · rintro ⟨y, hyS, hEq⟩
          have hx11 : x ∈ closedCube3 (11 / 64) := fun i => le_trans (le_of_lt (hx532 i)) (by norm_num)
          have hy11 : y ∈ closedCube3 (11 / 64) := fun i => le_trans (hyS.1 i) (by norm_num)
          exact hyS.2 (hInj_proj_1164 hy11 hx11 hEq ▸ hx532)

      have hPouter_sub : P_outer ⊆ P_ext \ S_mid := by
        intro q ⟨hqU, hq_not532⟩
        refine ⟨⟨hqU, ?_⟩, ?_⟩
        · rintro ⟨y, hy18, rfl⟩
          exact hq_not532 ⟨y, fun i => le_trans (le_of_lt (hy18 i)) (by norm_num), rfl⟩
        · rintro ⟨y, hyS, rfl⟩
          exact hq_not532 ⟨y, hyS.1, rfl⟩

      have hSplit_Pext : P_ext \ S_mid = P_collar_in ∪ P_outer := by
        ext q
        constructor
        · rintro ⟨hqP, hq_notS⟩
          by_cases hq532 : q ∈ torus3Proj '' closedCube3 (5 / 32)
          · left
            rcases hq532 with ⟨x, hx_cl, rfl⟩
            have hx_op : x ∈ openCube3 (5 / 32) := by
              by_contra hno
              exact hq_notS ⟨x, ⟨hx_cl, hno⟩, rfl⟩
            have hx_not18 : x ∉ openCube3 (1 / 8) :=
              fun h18 => hqP.2 ⟨x, h18, rfl⟩
            exact ⟨x, ⟨hx_op, hx_not18⟩, rfl⟩
          · exact Or.inr ⟨Set.mem_univ q, hq532⟩
        · rintro (hqC | hqO)
          · exact hPcollar_sub hqC
          · exact hPouter_sub hqO

      let V_in532 : Set Torus3 := torus3Proj '' openCube3 (5 / 32)
      have hOpen_Vin532 : IsOpen V_in532 := hOpenMap_proj _ (hOpenCube (5 / 32))
      have hOpen_Pouter : IsOpen P_outer :=
        isOpen_univ.sdiff ((hCompactCube (5 / 32)).image hCont_proj).isClosed
      have hDisj_V532_Pouter : Disjoint V_in532 P_outer := by
        rw [Set.disjoint_left]
        rintro _ ⟨x, hx_op, rfl⟩ ⟨_, hnot_cl⟩
        exact hnot_cl ⟨x, fun i => le_of_lt (hx_op i), rfl⟩

      have hQO_dich : Q_O ⊆ P_collar_in ∨ Q_O ⊆ P_outer := by
        have hQO_V : Q_O ⊆ V_in532 ∪ P_outer := by
          intro q hq
          have hq' := hQO_sub_Pext_diff hq
          rw [hSplit_Pext] at hq'
          rcases hq' with ⟨x, ⟨hx_op, _⟩, rfl⟩ | hqO
          · exact Or.inl ⟨x, hx_op, rfl⟩
          · exact Or.inr hqO
        by_cases hIntV : (Q_O ∩ V_in532).Nonempty
        · left
          have hSubV : Q_O ⊆ V_in532 :=
            hPre_QO.subset_left_of_subset_union hOpen_Vin532 hOpen_Pouter hDisj_V532_Pouter
              hQO_V hIntV
          intro q hq
          have hq_split := hQO_sub_Pext_diff hq
          rw [hSplit_Pext] at hq_split
          rcases hq_split with hqC | hqOut
          · exact hqC
          · exact False.elim (Set.disjoint_left.mp hDisj_V532_Pouter (hSubV hq) hqOut)
        · right
          intro q hq
          rcases hQO_V hq with hqV | hqOut
          · exact False.elim (hIntV ⟨q, hq, hqV⟩)
          · exact hqOut

      have hDisj_QO_QDc : Disjoint Q_O Q_Dᶜ :=
        Set.disjoint_left.mpr fun _ hqO hqDc => hqDc (hQO_sub_QD hqO)
      have hOpen_QDc : IsOpen Q_Dᶜ := isOpen_compl_iff.mpr hComp_QD.isClosed

      rcases hQO_dich with hQO_in_col | hQO_in_out
      · 
        rcases hNE_QO with ⟨q₀, hq₀⟩
        have hPcol_sub_QO : P_collar_in ⊆ Q_O :=
          hPre_Pcollar.subset_left_of_subset_union hOpen_QO hOpen_QDc hDisj_QO_QDc
            (Set.Subset.trans hPcollar_sub hPext_diff_sub_union)
            ⟨q₀, hQO_in_col hq₀, hq₀⟩
        let x_18 : R3 := mkR3 (1 / 8) 0 0
        have hx_18_norm : srbCubeNorm x_18 = 1 / 8 := by
          unfold srbCubeNorm; rw [hmk0, hmk1, hmk2]; norm_num
        have hx_18_col : torus3Proj x_18 ∈ P_collar_in := by
          refine ⟨x_18, ⟨?_, ?_⟩, rfl⟩
          · rw [hOpenCube_iff, hx_18_norm]; norm_num
          · rw [hOpenCube_iff, hx_18_norm]; norm_num
        rcases hPcol_sub_QO hx_18_col with ⟨p_bad, hp_bad_O, hp_bad_eq⟩
        have hq_18_Pext : torus3Proj x_18 ∈ P_ext := (hPcollar_sub hx_18_col).1
        have hq_18_bdry : torus3Proj x_18 ∈ g_skel '' S_bdry := by
          rw [hImg_S]
          exact Set.mem_image_of_mem torus3Proj ((hSphere_iff (1 / 8) x_18).mpr hx_18_norm)
        rcases hq_18_bdry with ⟨w_b, hw_b_S, hw_b_eq⟩
        rw [← hInter_S] at hw_b_S
        have hginv_b : g_skel_inv (torus3Proj x_18) = w_b := by
          rw [← hw_b_eq, hLeft_g w_b hw_b_S.1]
        have hp_bad_val : p_bad = Φ₁₁' w_b := by
          calc p_bad = ψ_ext (ψ_ext_inv p_bad) := (hRight_ψext p_bad (hOin_sub_KX hp_bad_O)).symm
            _ = ψ_ext (torus3Proj x_18) := congrArg ψ_ext hp_bad_eq
            _ = Φ₁₁' (g_skel_inv (torus3Proj x_18)) := rfl
            _ = Φ₁₁' w_b := congrArg Φ₁₁' hginv_b
        exact Set.disjoint_left.mp hDisj_KB_Oin ⟨w_b, hw_b_S.2, hp_bad_val.symm⟩ hp_bad_O
      · 
        rcases hNE_QO with ⟨q₀, hq₀⟩
        have hPout_sub_QO : P_outer ⊆ Q_O :=
          hPre_Pouter.subset_left_of_subset_union hOpen_QO hOpen_QDc hDisj_QO_QDc
            (Set.Subset.trans hPouter_sub hPext_diff_sub_union)
            ⟨q₀, hQO_in_out hq₀, hq₀⟩
        have hPout_sub_QD : P_outer ⊆ Q_D := Set.Subset.trans hPout_sub_QO hQO_sub_QD

        let G_ball : R3 → Torus3 := fun x => ψ_ext_inv (torus3Proj (B_homeo x))
        let G_ball_inv : Torus3 → R3 := fun q => B_homeo_inv (s_Ein (ψ_ext q))

        have hMaps_projBh : Set.MapsTo (fun x => torus3Proj (B_homeo x)) (closedCube3 1) D_in :=
          fun x hx => Set.mem_image_of_mem torus3Proj (hMaps_Bh hx)
        have hCont_Gball : ContinuousOn G_ball (closedCube3 1) :=
          hCont_ψinv.comp (hCont_proj.comp_continuousOn hCont_Bh)
            (fun x hx => hDin_sub_KX (hMaps_projBh hx))
        have hQD_sub_Pext : Q_D ⊆ P_ext := by
          rintro _ ⟨p, hpD, rfl⟩
          exact hMaps_ψinv (hDin_sub_KX hpD)
        have hMaps_ψ_QD : Set.MapsTo ψ_ext Q_D D_in := by
          rintro _ ⟨p, hpD, rfl⟩
          rw [hRight_ψext p (hDin_sub_KX hpD)]
          exact hpD
        have hCont_Gball_inv : ContinuousOn G_ball_inv Q_D :=
          hCont_Bhinv.comp
            (hCont_sEin.comp (hCont_ψext.mono hQD_sub_Pext) hMaps_ψ_QD)
            (fun q hq => hMaps_sEin (hMaps_ψ_QD hq))
        have hMaps_Gball_inv : Set.MapsTo G_ball_inv Q_D (closedCube3 1) :=
          fun q hq => hMaps_Bhinv (hMaps_sEin (hMaps_ψ_QD hq))
        have hRight_Gball : ∀ q ∈ Q_D, G_ball (G_ball_inv q) = q := by
          intro q hq
          have hpD : ψ_ext q ∈ D_in := hMaps_ψ_QD hq
          dsimp [G_ball, G_ball_inv]
          rw [hRight_Bh _ (hMaps_sEin hpD), hRight_sEin _ hpD, hLeft_ψext q (hQD_sub_Pext hq)]

        let γ₁ : ℝ → Torus3 := fun t => torus3Proj (mkR3 t (3 / 8) (3 / 8))
        have hCont_γ₁ : Continuous γ₁ :=
          hCont_proj.comp (hCont_mkR3_gen continuous_id continuous_const continuous_const)
        have hγ₁_mem_Pout : ∀ t : ℝ, γ₁ t ∈ P_outer := by
          intro t
          refine ⟨Set.mem_univ _, ?_⟩
          rintro ⟨y, hy532, hEq⟩
          have h1 : (QuotientAddGroup.mk ((3 / 8 : ℝ) - y 1) : AddCircle (1 : ℝ)) = 0 := by
            rw [QuotientAddGroup.mk_sub, sub_eq_zero]
            have hc1 := congrArg (fun p : Torus3 => p.2.1) hEq.symm
            simpa [γ₁, torus3Proj, hmk1] using hc1
          obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1
          have hm' : (m : ℝ) = 3 / 8 - y 1 := by simpa [zsmul_eq_mul] using hm
          rcases abs_le.mp (hy532 1) with ⟨hylo, hyhi⟩
          have hmlo : (0 : ℝ) < (m : ℝ) := by linarith
          have hmhi : (m : ℝ) < (1 : ℝ) := by linarith
          have hmloZ : (0 : ℤ) < m := by exact_mod_cast hmlo
          have hmhiZ : m < (1 : ℤ) := by exact_mod_cast hmhi
          omega
        have hγ₁_mem_QD : ∀ t : ℝ, γ₁ t ∈ Q_D := fun t => hPout_sub_QD (hγ₁_mem_Pout t)
        have hγ₁_per : γ₁ 0 = γ₁ 1 := by
          dsimp [γ₁]
          unfold torus3Proj
          rw [hmk0, hmk1, hmk2, hmk0, hmk1, hmk2]
          have h0 : (QuotientAddGroup.mk (0 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
            exact_mod_cast hq1_int 0
          have h1 : (QuotientAddGroup.mk (1 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
            exact_mod_cast hq1_int 1
          rw [h0, h1]

        let c_til : ↥unitInterval → R3 := fun t => G_ball_inv (γ₁ t.1)
        have hCont_ctil : Continuous c_til :=
          hCont_Gball_inv.comp_continuous (hCont_γ₁.comp continuous_subtype_val)
            (fun t => hγ₁_mem_QD t.1)
        have hctil_mem : ∀ t : ↥unitInterval, c_til t ∈ closedCube3 1 :=
          fun t => hMaps_Gball_inv (hγ₁_mem_QD t.1)
        have hctil_per : c_til 0 = c_til 1 := by
          dsimp [c_til]; rw [hγ₁_per]

        have hScale_mem : ∀ st : ↥unitInterval × ↥unitInterval,
            (1 - st.1.1) • c_til st.2 ∈ closedCube3 1 := by
          intro ⟨s, t⟩
          have hs0 : 0 ≤ 1 - s.1 := sub_nonneg.mpr s.2.2
          have hs1 : 1 - s.1 ≤ 1 := sub_le_self 1 s.2.1
          rw [hClosedCube_iff, hr_smul _ _ hs0]
          have hrc : srbCubeNorm (c_til t) ≤ 1 := (hClosedCube_iff 1 _).mp (hctil_mem t)
          nlinarith

        have hCont_Gloop : Continuous (fun st : ↥unitInterval × ↥unitInterval =>
            G_ball ((1 - st.1.1) • c_til st.2)) :=
          hCont_Gball.comp_continuous
            (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              (hCont_ctil.comp continuous_snd)))
            hScale_mem

        let H₀_loop : C(↥unitInterval × ↥unitInterval, AddCircle (1 : ℝ)) :=
          ⟨fun st => (G_ball ((1 - st.1.1) • c_til st.2)).1, continuous_fst.comp hCont_Gloop⟩
        let f_init : C(↥unitInterval, ℝ) := ⟨fun t => t.1, continuous_subtype_val⟩
        have hH₀_0 : ∀ t : ↥unitInterval, H₀_loop (0, t) = QuotientAddGroup.mk (f_init t) := by
          intro t
          change (G_ball ((1 - (0 : ℝ)) • c_til t)).1 = QuotientAddGroup.mk t.1
          rw [sub_zero, one_smul]
          dsimp [c_til]
          rw [hRight_Gball (γ₁ t.1) (hγ₁_mem_QD t.1)]
          dsimp [γ₁, torus3Proj]
          rw [hmk0]

        let L₀_loop := hcov.liftHomotopy H₀_loop f_init hH₀_0
        have hDiff_const : (fun s : ↥unitInterval => L₀_loop (s, 1) - L₀_loop (s, 0)) =
            fun _ => (1 : ℝ) := by
          refine hcov.eq_of_comp_eq
            ((L₀_loop.continuous.comp (continuous_id.prodMk continuous_const)).sub
              (L₀_loop.continuous.comp (continuous_id.prodMk continuous_const)))
            continuous_const ?_ (0 : ↥unitInterval) ?_
          · funext s
            change QuotientAddGroup.mk (L₀_loop (s, 1) - L₀_loop (s, 0)) =
              QuotientAddGroup.mk (1 : ℝ)
            have hL1 := congrFun (hcov.liftHomotopy_lifts H₀_loop f_init hH₀_0) (s, 1)
            have hL0 := congrFun (hcov.liftHomotopy_lifts H₀_loop f_init hH₀_0) (s, 0)
            change QuotientAddGroup.mk (L₀_loop (s, 1)) =
              (G_ball ((1 - s.1) • c_til 1)).1 at hL1
            change QuotientAddGroup.mk (L₀_loop (s, 0)) =
              (G_ball ((1 - s.1) • c_til 0)).1 at hL0
            rw [QuotientAddGroup.mk_sub, hL1, hL0, hctil_per, sub_self]
            exact_mod_cast (hq1_int 1).symm
          · dsimp only [L₀_loop]
            rw [hcov.liftHomotopy_zero H₀_loop f_init hH₀_0 1,
                hcov.liftHomotopy_zero H₀_loop f_init hH₀_0 0]
            change (1 : ℝ) - (0 : ℝ) = 1
            ring

        have hDiff_at_1 : L₀_loop (1, 1) - L₀_loop (1, 0) = 1 :=
          congrFun hDiff_const (1 : ↥unitInterval)

        have hTop_const : (fun t : ↥unitInterval => L₀_loop (1, t)) =
            fun _ => L₀_loop (1, 0) := by
          refine hcov.eq_of_comp_eq
            (L₀_loop.continuous.comp (continuous_const.prodMk continuous_id))
            continuous_const ?_ (0 : ↥unitInterval) rfl
          funext t
          have hLt := congrFun (hcov.liftHomotopy_lifts H₀_loop f_init hH₀_0) (1, t)
          have hL0 := congrFun (hcov.liftHomotopy_lifts H₀_loop f_init hH₀_0) (1, 0)
          change QuotientAddGroup.mk (L₀_loop (1, t)) =
            (G_ball ((1 - (1 : ℝ)) • c_til t)).1 at hLt
          change QuotientAddGroup.mk (L₀_loop (1, 0)) =
            (G_ball ((1 - (1 : ℝ)) • c_til 0)).1 at hL0
          simp only [sub_self, zero_smul] at hLt hL0
          exact hLt.trans hL0.symm

        have hEq_at_1 : L₀_loop (1, 1) = L₀_loop (1, 0) :=
          congrFun hTop_const (1 : ↥unitInterval)
        linarith

  
  refine ⟨fun w => s_Ein (Φ₁₁' w), ?_, ?_⟩
  · refine hCont_sEin.comp (hCont_Φ.mono hSub_BW) ?_
    intro w hw
    exact hKB_sub_Din (Set.mem_image_of_mem Φ₁₁' hw)
  · intro w hw
    exact hRight_sEin (Φ₁₁' w) (hKB_sub_Din (Set.mem_image_of_mem Φ₁₁' hw))


theorem comb_slab_box_annulus_and_meridional_cuts : ∀ (W₁₁ M₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T_minus T_plus B_in₁ : Set (Fin M₁.n → ℝ))
      (f_minus₁ : Finset (Fin M₁.n))
      (g₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (Φ₁₁' : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁'_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (Φ_hat₁ : (Fin M₁.n → ℝ) → ℝ × wtTorus2),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      let B_slab_neg := closedBox3 (BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2))
      let B_slab_pos := closedBox3 (BraidClosure.mkR3 (1 / 8) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2))
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      IsPreconnected W₁₁.carrier →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₁ →
      IsPreconnected M₁.carrier →
      Set.InjOn ι₁ M₁.carrier →
      IsCompact X₁ →
      Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) →
      Disjoint (ι₁ '' M₁.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) →
      X₁ ∪ (ι₁ '' M₁.carrier) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4)) = W₁₁.carrier →
      IsClosed T_minus →
      IsClosed T_plus →
      IsClosed B_in₁ →
      Disjoint T_minus T_plus →
      Disjoint T_minus B_in₁ →
      Disjoint T_plus B_in₁ →
      M₁.bdryCarrier = T_minus ∪ T_plus ∪ B_in₁ →
      ι₁ '' B_in₁ = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) →
      M₁.isBdryFace f_minus₁ →
      zhSimplexCarrier M₁.n f_minus₁ ⊆ B_in₁ →
      ι₁ '' zhSimplexCarrier M₁.n f_minus₁ =
        zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
          {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} →
      (∃ A_m₁ : R3 →ᵃ[ℝ] (Fin M₁.n → ℝ),
        ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
          A_m₁ u ∈ zhSimplexCarrier M₁.n f_minus₁ ∧
          ι₁ (A_m₁ u) = zhStdTetEmbed W₁₁.n t₀ u) →
      X₁ ∩ (ι₁ '' M₁.carrier) = ι₁ '' (T_minus ∪ T_plus) →
      ContinuousOn g₁_slab X₁ →
      ContinuousOn g₁_slab_inv P₁ →
      Set.MapsTo g₁_slab X₁ P₁ →
      Set.MapsTo g₁_slab_inv P₁ X₁ →
      (∀ w ∈ X₁, g₁_slab_inv (g₁_slab w) = w) →
      (∀ q ∈ P₁, g₁_slab (g₁_slab_inv q) = q) →
      g₁_slab '' (ι₁ '' T_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      g₁_slab '' (ι₁ '' T_plus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} →
      IsZHChartPAOn B_slab_neg (g₁_slab_inv ∘ torus3Proj) →
      IsZHChartPAOn B_slab_pos (g₁_slab_inv ∘ torus3Proj) →
      ContinuousOn Φ₁₁' W₁₁.carrier →
      Continuous Φ₁₁'_inv →
      Set.MapsTo Φ₁₁'_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁'_inv (Φ₁₁' w) = w) →
      (∀ p : Torus3, Φ₁₁' (Φ₁₁'_inv p) = p) →
      ContinuousOn Φ_hat₁ M₁.carrier →
      (∀ w ∈ M₁.carrier, (QuotientAddGroup.mk (Φ_hat₁ w).1, (Φ_hat₁ w).2) = Φ₁₁' (ι₁ w)) →
      (∀ γ : ℝ → (Fin M₁.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₁.carrier →
        IsZHNullhomotopicLoopIn Set.univ (fun t => (Φ_hat₁ (γ t)).2) →
        IsZHNullhomotopicLoopIn M₁.carrier γ) →
      BrownSchoenflies3DProp →
      ZHCombLoopDiskProp →
      ∃ (M₃ : ZHCombMan3)
        (ι₃_m : (Fin M₃.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (X_skel : Set (Fin W₁₁.n → ℝ))
        (S_bdry₃ B_in₃ : Set (Fin M₃.n → ℝ))
        (g_skel : (Fin W₁₁.n → ℝ) → Torus3)
        (g_skel_inv : Torus3 → (Fin W₁₁.n → ℝ))
        (f_plus f_minus : Finset (Fin M₃.n))
        (B₀ B₁ B₂ : R3)
        (Φ_til_B3 : (Fin W₁₁.n → ℝ) → R3),
        let P_ext := (Set.univ : Set Torus3) \ (torus3Proj '' openCube3 (1 / 8))
        let B₃ := (ι₃_m '' M₃.carrier) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4))
        IsZHOrientablePLMan3 M₃ ∧
        IsPreconnected M₃.carrier ∧
        Set.InjOn ι₃_m M₃.carrier ∧
        IsCompact X_skel ∧
        Disjoint X_skel (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
        Disjoint (ι₃_m '' M₃.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) ∧
        X_skel ∪ B₃ = W₁₁.carrier ∧
        IsClosed S_bdry₃ ∧
        IsClosed B_in₃ ∧
        Disjoint S_bdry₃ B_in₃ ∧
        M₃.bdryCarrier = S_bdry₃ ∪ B_in₃ ∧
        ι₃_m '' B_in₃ = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) ∧
        X_skel ∩ B₃ = ι₃_m '' S_bdry₃ ∧
        ContinuousOn g_skel X_skel ∧
        ContinuousOn g_skel_inv P_ext ∧
        Set.MapsTo g_skel X_skel P_ext ∧
        Set.MapsTo g_skel_inv P_ext X_skel ∧
        (∀ w ∈ X_skel, g_skel_inv (g_skel w) = w) ∧
        (∀ q ∈ P_ext, g_skel (g_skel_inv q) = q) ∧
        g_skel '' (ι₃_m '' S_bdry₃) =
          torus3Proj '' (closedCube3 (1 / 8) \ openCube3 (1 / 8)) ∧
        M₃.isBdryFace f_plus ∧
        zhSimplexCarrier M₃.n f_plus ⊆ S_bdry₃ ∧
        wtNonCollinearBase B₀ B₁ B₂ ∧
        ι₃_m '' zhSimplexCarrier M₃.n f_plus =
          (g_skel_inv ∘ torus3Proj) '' convexHull ℝ {B₀, B₁, B₂} ∧
        (∃ A_f : R3 →ᵃ[ℝ] (Fin M₃.n → ℝ),
          ∀ x ∈ convexHull ℝ {B₀, B₁, B₂},
            A_f x ∈ zhSimplexCarrier M₃.n f_plus ∧
            ι₃_m (A_f x) = g_skel_inv (torus3Proj x)) ∧
        M₃.isBdryFace f_minus ∧
        zhSimplexCarrier M₃.n f_minus ⊆ B_in₃ ∧
        ι₃_m '' zhSimplexCarrier M₃.n f_minus =
          zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
            {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} ∧
        (∃ A_m₃ : R3 →ᵃ[ℝ] (Fin M₃.n → ℝ),
          ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
            A_m₃ u ∈ zhSimplexCarrier M₃.n f_minus ∧
            ι₃_m (A_m₃ u) = zhStdTetEmbed W₁₁.n t₀ u) ∧
        ContinuousOn Φ_til_B3 B₃ ∧
        (∀ w ∈ B₃, torus3Proj (Φ_til_B3 w) = Φ₁₁' w) :=
by
  classical
  intro W₁₁ M₁ t₀ ι₁ X₁ T_minus T_plus B_in₁ f_minus₁ g₁_slab g₁_slab_inv
    Φ₁₁' Φ₁₁'_inv Φ_hat₁ P₁ B_slab_neg B_slab_pos
    hMan_W hBdry_W hPre_W ht₀ hMan_M1 hPre_M1 hInj_ι1 hComp_X1
    hDisj_X1 hDisj_M1 hUnion_M1
    hCl_Tm hCl_Tp hCl_Bin1 hDisj_TmTp hDisj_TmBin hDisj_TpBin hBdry_M1 hImg_Bin1
    hf_minus1_bdry hf_minus1_sub hf_minus1_img hAm1 hInter_X1M1
    hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
    hImg_Tm hImg_Tp hPA_neg hPA_pos
    hCont_Φ11' hCont_Φ11'inv hMaps_Φ11'inv hLeft_Φ11' hRight_Φ11'
    hCont_Φhat1 hΦhat1_eq hLoopRefl1 hBrown hLoop

  
  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hCont_q1 : Continuous q1 := continuous_quot_mk
  have _hc1 : IsCoveringMap q1 := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_proj : Continuous torus3Proj :=
    (hCont_q1.comp (hCont_coord 0)).prodMk
      ((hCont_q1.comp (hCont_coord 1)).prodMk (hCont_q1.comp (hCont_coord 2)))
  have hq1_eq_zero_iff : ∀ a : ℝ, q1 a = 0 ↔ ∃ k : ℤ, (k : ℝ) = a := by
    intro a
    rw [AddCircle.coe_eq_zero_iff (1 : ℝ)]
    simp
  have hq1_int : ∀ k : ℤ, q1 (k : ℝ) = 0 := by
    intro k
    exact (hq1_eq_zero_iff (k : ℝ)).mpr ⟨k, rfl⟩

  have hAbsEq : ∀ {x y : R3}, x ∈ closedCube3 (1 / 2) → y ∈ closedCube3 (1 / 2) →
      torus3Proj x = torus3Proj y →
      ∀ i : Fin 3, |x i| = |y i| ∧
        (x i = y i ∨ (x i = 1 / 2 ∧ y i = -(1 / 2 : ℝ)) ∨
          (x i = -(1 / 2 : ℝ) ∧ y i = 1 / 2)) := by
    intro x y hx hy hEq i
    rcases Prod.mk.inj hEq with ⟨h0, h12⟩
    rcases Prod.mk.inj h12 with ⟨h1, h2⟩
    have hci : q1 (x i) = q1 (y i) := by fin_cases i <;> assumption
    have hSub0 : q1 (x i - y i) = 0 := by
      change QuotientAddGroup.mk (x i - y i) = (0 : AddCircle (1 : ℝ))
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]
      exact hci
    obtain ⟨k, hk⟩ := (hq1_eq_zero_iff (x i - y i)).mp hSub0
    rcases abs_le.mp (hx i) with ⟨hxa, hxb⟩
    rcases abs_le.mp (hy i) with ⟨hya, hyb⟩
    have hk_lo : (-2 : ℝ) < (k : ℝ) := by linarith
    have hk_hi : (k : ℝ) < (2 : ℝ) := by linarith
    have hk_zlo : (-2 : ℤ) < k := by exact_mod_cast hk_lo
    have hk_zhi : k < (2 : ℤ) := by exact_mod_cast hk_hi
    have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · simp only [Int.cast_zero] at hk
      have hxy : x i = y i := by linarith
      exact ⟨by rw [hxy], Or.inl hxy⟩
    · simp only [Int.cast_one] at hk
      have hx_eq : x i = 1 / 2 := by linarith
      have hy_eq : y i = -(1 / 2 : ℝ) := by linarith
      exact ⟨by rw [hx_eq, hy_eq]; norm_num, Or.inr (Or.inl ⟨hx_eq, hy_eq⟩)⟩
    · simp only [Int.cast_neg, Int.cast_one] at hk
      have hx_eq : x i = -(1 / 2 : ℝ) := by linarith
      have hy_eq : y i = 1 / 2 := by linarith
      exact ⟨by rw [hx_eq, hy_eq]; norm_num, Or.inr (Or.inr ⟨hx_eq, hy_eq⟩)⟩

  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
    intro P h0 h1 h2 i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hSurjCubeHalf : ∀ q : Torus3, ∃ x ∈ closedCube3 (1 / 2), torus3Proj x = q := by
    rintro ⟨q₀, q₁, q₂⟩
    obtain ⟨a₀, rfl⟩ := QuotientAddGroup.mk_surjective q₀
    obtain ⟨a₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨a₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    have hRep : ∀ a : ℝ, ∃ r : ℝ, |r| ≤ 1 / 2 ∧ q1 r = QuotientAddGroup.mk a := by
      intro a
      let k : ℤ := Int.floor (a + 1 / 2)
      refine ⟨a - (k : ℝ), ?_, ?_⟩
      · rw [abs_le]
        dsimp only [k]
        have hfl_le : (⌊a + 1 / 2⌋ : ℝ) ≤ a + 1 / 2 := Int.floor_le (a + 1 / 2)
        have hfl_lt : a + 1 / 2 < (⌊a + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (a + 1 / 2)
        constructor <;> linarith
      · change QuotientAddGroup.mk (a - (k : ℝ)) = QuotientAddGroup.mk a
        rw [QuotientAddGroup.mk_sub, show (QuotientAddGroup.mk (k : ℝ) : AddCircle (1 : ℝ)) = 0
          from hq1_int k, sub_zero]
    obtain ⟨r₀, hr₀, hq₀⟩ := hRep a₀
    obtain ⟨r₁, hr₁, hq₁⟩ := hRep a₁
    obtain ⟨r₂_c, hr₂_c, hq₂⟩ := hRep a₂
    refine ⟨BraidClosure.mkR3 r₀ r₁ r₂_c, ?_, ?_⟩
    · refine hFin3 ?_ ?_ ?_
      · rw [hmk0]; exact hr₀
      · rw [hmk1]; exact hr₁
      · rw [hmk2]; exact hr₂_c
    · simp [torus3Proj, BraidClosure.mkR3, q1] at hq₀ hq₁ hq₂ ⊢
      exact ⟨hq₀, hq₁, hq₂⟩

  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hCompCubeHalf : IsCompact (closedCube3 (1 / 2)) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 1)
      (hClosedCube (1 / 2)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      intro i; have hi := hx i; have h0 := abs_nonneg (x i); nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnn := norm_nonneg x
    nlinarith

  
  obtain ⟨r₂, r₃, g'₁_slab, g'₁_slab_inv, M₁_ext, M_col, ι₁_ext, ι_col,
      T'_minus, T'_plus, S_mid₁, S_mid_col, B_in_col, f_minus_col,
      v_r2₁, v_r3₁, w_r2, w_r1, φ₁, H₁,
      hr₂_gt, hr₂_lt_r₃, hr₃_lt, hDisj_X1_r3,
      hCont_g'1, hCont_g'1inv, hMaps_g'1, hMaps_g'1inv, hLeft_g'1, hRight_g'1,
      hImg_g'1_Tm_raw, hImg_g'1_Tp_raw, hPA'_neg, hPA'_pos,
      hMan_M1ext, hPre_M1ext, hInj_ι1ext, hImg_M1ext, _hDisj_M1ext_38,
      hCl_T'm, hCl_T'p, hCl_Smid1, hDisj_T'mT'p, hDisj_T'mS1, hDisj_T'pS1,
      hBdry_M1ext, hImg_T'm, hImg_T'p, hOuterShell1,
      hMan_Mcol, hPre_Mcol, hInj_ιcol, hImg_Mcol,
      hCl_Smidcol, hCl_Bincol, hDisj_ScolBin, hBdry_Mcol, hImg_Bincol, hInnerShell,
      hf_mcol_bdry, hf_mcol_sub, hf_mcol_img, hAm_col,
      hCont_φ1, hCont_H1, hH1_ends, hφ1_Tm, hφ1_Tp, hφ1_r3, hφ1_pa, hLoopRefl_M1ext⟩ :=
    slab_box_gl2_alignment_and_collar_split W₁₁ M₁ t₀ ι₁ X₁ T_minus T_plus B_in₁ f_minus₁
      g₁_slab g₁_slab_inv Φ₁₁' Φ₁₁'_inv Φ_hat₁
      hMan_W hBdry_W hPre_W ht₀ hMan_M1 hPre_M1 hInj_ι1 hComp_X1
      hDisj_X1 hDisj_M1 hUnion_M1
      hCl_Tm hCl_Tp hCl_Bin1 hDisj_TmTp hDisj_TmBin hDisj_TpBin hBdry_M1 hImg_Bin1
      hf_minus1_bdry hf_minus1_sub hf_minus1_img hAm1 hInter_X1M1
      hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
      hImg_Tm hImg_Tp hPA_neg hPA_pos
      hCont_Φ11' hCont_Φ11'inv hMaps_Φ11'inv hLeft_Φ11' hRight_Φ11'
      hCont_Φhat1 hΦhat1_eq hLoopRefl1

  have hClosedSubOpen : ∀ {α β : ℝ}, 0 ≤ α → α < β → wtClosedHomTet α ⊆ wtOpenHomTet β := by
    rintro α β hα hαβ _ ⟨v, hv, rfl⟩
    have hβ_pos : 0 < β := lt_of_le_of_lt hα hαβ
    have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
    let c : ℝ := α / β
    have hc_nn : 0 ≤ c := div_nonneg hα (le_of_lt hβ_pos)
    have hc_lt1 : c < 1 := (div_lt_one hβ_pos).mpr hαβ
    have h1c_pos : 0 < 1 - c := by linarith
    let w : R3 := (1 - c) • wtBary3 + c • v
    refine ⟨w, ?_, ?_⟩
    · obtain ⟨hv0, hv1, hv2, hvs⟩ := hv
      have hw_i : ∀ i : Fin 3, w i = (1 - c) * (1 / 4) + c * v i := by
        refine hFin3 ?_ ?_ ?_ <;> simp [w, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      rw [wtOpenTet3, Set.mem_setOf_eq, hw_i 0, hw_i 1, hw_i 2]
      refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
      calc ((1 - c) * (1 / 4) + c * v 0) + ((1 - c) * (1 / 4) + c * v 1) +
            ((1 - c) * (1 / 4) + c * v 2)
          = (1 - c) * (3 / 4) + c * (v 0 + v 1 + v 2) := by ring
        _ ≤ (1 - c) * (3 / 4) + c * 1 := by
            linarith [mul_le_mul_of_nonneg_left hvs hc_nn]
        _ < 1 := by linarith
    · ext i
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hcb : c * β = α := div_mul_cancel₀ α hβ_ne
      calc (1 - α) * wtBary3 i + α * v i
          = (1 - c * β) * wtBary3 i + (c * β) * v i := by rw [hcb]
        _ = (1 - β) * wtBary3 i + β * ((1 - c) * wtBary3 i + c * v i) := by ring

  have hOpenSubClosedHom : ∀ α : ℝ, wtOpenHomTet α ⊆ wtClosedHomTet α := by
    rintro α _ ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
    exact ⟨v, ⟨le_of_lt hv0, le_of_lt hv1, le_of_lt hv2, le_of_lt hvs⟩, rfl⟩

  have hHom14_sub_open_r2 : wtClosedHomTet (1 / 4) ⊆ wtOpenHomTet r₂ :=
    hClosedSubOpen (by norm_num) (by linarith)
  have hOpen_r2_sub_r3 : wtOpenHomTet r₂ ⊆ wtClosedHomTet r₃ :=
    Set.Subset.trans (hOpenSubClosedHom r₂)
      (Set.Subset.trans (hClosedSubOpen (by linarith) hr₂_lt_r₃) (hOpenSubClosedHom r₃))

  have hDisj_X1_open_r2 : Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) :=
    hDisj_X1_r3.mono_right (Set.image_mono hOpen_r2_sub_r3)
  have hDisj_M1ext_open_r2 :
      Disjoint (ι₁_ext '' M₁_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) := by
    rw [hImg_M1ext]
    exact Set.disjoint_sdiff_left

  have hImg_T'union : ι₁_ext '' (T'_minus ∪ T'_plus) = ι₁ '' (T_minus ∪ T_plus) := by
    rw [Set.image_union, Set.image_union, hImg_T'm, hImg_T'p]

  have hInter_X1_M1ext : X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) := by
    rw [hImg_M1ext, hImg_T'union]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_diff]
    constructor
    · rintro ⟨hwX, hwM, _⟩
      exact hInter_X1M1 ▸ ⟨hwX, hwM⟩
    · intro hw
      have hwXM : w ∈ X₁ ∩ (ι₁ '' M₁.carrier) := hInter_X1M1.symm ▸ hw
      exact ⟨hwXM.1, hwXM.2, Set.disjoint_left.mp hDisj_X1_open_r2 hwXM.1⟩

  have hImg_M1ext_compl :
      ι₁_ext '' M₁_ext.carrier =
        W₁₁.carrier \ (X₁ \ (ι₁_ext '' (T'_minus ∪ T'_plus)) ∪
          zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) := by
    rw [hImg_M1ext, hImg_T'union, ← hInter_X1M1]
    ext w
    constructor
    · rintro ⟨hwM, hwnR⟩
      have hwW : w ∈ W₁₁.carrier := by
        rw [← hUnion_M1]; left; right; exact hwM
      refine ⟨hwW, ?_⟩
      rintro (⟨hwX, hwnXM⟩ | hwR)
      · exact hwnXM ⟨hwX, hwM⟩
      · exact hwnR hwR
    · rintro ⟨hwW, hwn⟩
      have hwnR : w ∉ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂ :=
        fun h => hwn (Or.inr h)
      rw [← hUnion_M1] at hwW
      rcases hwW with (hwX | hwM) | hw14
      · by_contra hnc
        have hwM : w ∈ ι₁ '' M₁.carrier := by
          by_contra hnm
          exact hwn (Or.inl ⟨hwX, fun h => hnm h.2⟩)
        exact hnc ⟨hwM, hwnR⟩
      · exact ⟨hwM, hwnR⟩
      · exact False.elim (hwnR (Set.image_mono hHom14_sub_open_r2 hw14))

  have hImg_g'1_Tm : g'₁_slab '' (ι₁_ext '' T'_minus) =
      torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} := by
    rw [hImg_T'm, hImg_g'1_Tm_raw]
  have hImg_g'1_Tp : g'₁_slab '' (ι₁_ext '' T'_plus) =
      torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} := by
    rw [hImg_T'p, hImg_g'1_Tp_raw]

  obtain ⟨M₂_ext, ι₂_ext, X₂, T_mer, S_mid₂, v_r2₂, v_r3₂,
      g₂_skel, g₂_skel_inv, Φ_hat₂, γ_mer,
      hMan_M2ext, hPre_M2ext, hInj_ι2ext, hComp_X2,
      hDisj_X2_r3, hDisj_M2ext_r2, hUnion_M2ext, hInter_X2_M2ext,
      hCl_Tmer, hCl_Smid2, hDisj_TmerS2, hBdry_M2ext, hOuterShell2,
      hCont_g2, hCont_g2inv, hMaps_g2, hMaps_g2inv, hLeft_g2, hRight_g2,
      hImg_Tmer, hPA_colBox, hCont_Φhat2, hΦhat2_eq, hLoopRefl_M2ext,
      hCont_γmer, hγmer_ends, hMaps_γmer, hNull_γmer_M2, hNotNull_γmer_T⟩ :=
    comb_proper_annulus_cut_and_meridian_nullhomotopy
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus S_mid₁
      g'₁_slab g'₁_slab_inv Φ₁₁' Φ₁₁'_inv φ₁ H₁ r₂ r₃ v_r2₁ v_r3₁
      hr₂_gt hr₂_lt_r₃ hr₃_lt hMan_W hBdry_W hPre_W ht₀
      hMan_M1ext hPre_M1ext hInj_ι1ext hComp_X1 hDisj_X1_r3
      hImg_M1ext_compl hDisj_M1ext_open_r2 hInter_X1_M1ext
      hCl_T'm hCl_T'p hCl_Smid1 hDisj_T'mT'p hDisj_T'mS1 hDisj_T'pS1
      hBdry_M1ext hOuterShell1
      hCont_g'1 hCont_g'1inv hMaps_g'1 hMaps_g'1inv hLeft_g'1 hRight_g'1
      hImg_g'1_Tm hImg_g'1_Tp hPA'_neg hPA'_pos
      hCont_Φ11' hCont_Φ11'inv hMaps_Φ11'inv hLeft_Φ11' hRight_Φ11'
      hCont_φ1 hCont_H1 hH1_ends hφ1_Tm hφ1_Tp hφ1_r3 hφ1_pa hLoopRefl_M1ext
      hBrown hLoop

  obtain ⟨E_Δ, f_band, M₃, ι₃_m, S_bdry₃, B_in₃,
      f_plus_neg, f_plus_pos, f_minus,
      U_neg₀, U_neg₁, U_neg₂, U_pos₀, U_pos₁, U_pos₂,
      hCont_EΔ, hInj_EΔ, hSub_EΔ_M2, hEΔ_bdry_iff, hEΔ_rim_Tmer, hValidBand,
      hMan_M3, hPre_M3, hInj_ι3, hComp_Xskel, hDisj_Xskel_38, hDisj_M3_14, hUnion_B3,
      hCl_Sbdry3, hCl_Bin3, hDisj_S3Bin3, hBdry_M3, hImg_Bin3, hInter_XskelB3, hImg_Sbdry3_split,
      hf_pn_bdry, hf_pn_sub, hU_neg_mem, hU_neg_det, hf_pn_img, hA_fn_ex,
      hf_pp_bdry, hf_pp_sub, hU_pos_mem, hU_pos_det, hf_pp_img, hA_fp_ex,
      hf_minus_bdry, hf_minus_sub, hf_minus_img, hAm3⟩ :=
    comb_meridional_disk_cut_and_shell_gluing
      W₁₁ M₂_ext M_col t₀ ι₂_ext ι_col X₂ T_mer S_mid₂ S_mid_col B_in_col f_minus_col
      v_r2₂ v_r3₂ w_r2 w_r1 g₂_skel g₂_skel_inv Φ₁₁' Φ₁₁'_inv Φ_hat₂ γ_mer r₂ r₃
      hr₂_gt hr₂_lt_r₃ hr₃_lt hMan_W hBdry_W hPre_W ht₀
      hMan_M2ext hPre_M2ext hInj_ι2ext hComp_X2 hDisj_X2_r3 hDisj_M2ext_r2
      hUnion_M2ext hInter_X2_M2ext hCl_Tmer hCl_Smid2 hDisj_TmerS2 hBdry_M2ext hOuterShell2
      hMan_Mcol hPre_Mcol hInj_ιcol hImg_Mcol hCl_Smidcol hCl_Bincol hDisj_ScolBin
      hBdry_Mcol hImg_Bincol hInnerShell hf_mcol_bdry hf_mcol_sub hf_mcol_img hAm_col
      hCont_g2 hCont_g2inv hMaps_g2 hMaps_g2inv hLeft_g2 hRight_g2
      hImg_Tmer hPA_colBox
      hCont_Φ11' hCont_Φ11'inv hMaps_Φ11'inv hLeft_Φ11' hRight_Φ11'
      hCont_Φhat2 hΦhat2_eq hLoopRefl_M2ext
      hCont_γmer hγmer_ends hMaps_γmer hNull_γmer_M2 hNotNull_γmer_T
      hLoop

  let e_rim : R3 → Torus3 := fun u => g₂_skel (ι₂_ext (E_Δ u))
  have hu_in_cube1 : ∀ u : R3, max (|u 0|) (|u 1|) = 1 → |u 2| ≤ 1 / 2 → u ∈ closedCube3 1 := by
    intro u hm h2
    refine hFin3 ?_ ?_ ?_
    · exact le_trans (le_max_left _ _) (le_of_eq hm)
    · exact le_trans (le_max_right _ _) (le_of_eq hm)
    · linarith
  have hMaps_erim :
      Set.MapsTo e_rim {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| ≤ 1 / 2} wtCutTmerModel := by
    rintro u ⟨hm, h2⟩
    have hu1 : u ∈ closedCube3 1 := hu_in_cube1 u hm h2
    have hT : E_Δ u ∈ T_mer := hEΔ_rim_Tmer u hu1 hm
    rw [← hImg_Tmer]
    exact Set.mem_image_of_mem g₂_skel (Set.mem_image_of_mem ι₂_ext hT)
  have hInj_erim : Set.InjOn e_rim {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| ≤ 1 / 2} := by
    rintro u₁ ⟨hm₁, h2₁⟩ u₂ ⟨hm₂, h2₂⟩ hEq
    have hu₁ : u₁ ∈ closedCube3 1 := hu_in_cube1 u₁ hm₁ h2₁
    have hu₂ : u₂ ∈ closedCube3 1 := hu_in_cube1 u₂ hm₂ h2₂
    have hT₁ : E_Δ u₁ ∈ T_mer := hEΔ_rim_Tmer u₁ hu₁ hm₁
    have hT₂ : E_Δ u₂ ∈ T_mer := hEΔ_rim_Tmer u₂ hu₂ hm₂
    have hw₁_X2 : ι₂_ext (E_Δ u₁) ∈ X₂ := by
      have hmem : ι₂_ext (E_Δ u₁) ∈ X₂ ∩ (ι₂_ext '' M₂_ext.carrier) := by
        rw [hInter_X2_M2ext]; exact Set.mem_image_of_mem ι₂_ext hT₁
      exact hmem.1
    have hw₂_X2 : ι₂_ext (E_Δ u₂) ∈ X₂ := by
      have hmem : ι₂_ext (E_Δ u₂) ∈ X₂ ∩ (ι₂_ext '' M₂_ext.carrier) := by
        rw [hInter_X2_M2ext]; exact Set.mem_image_of_mem ι₂_ext hT₂
      exact hmem.1
    have hι_eq : ι₂_ext (E_Δ u₁) = ι₂_ext (E_Δ u₂) := by
      calc ι₂_ext (E_Δ u₁) = g₂_skel_inv (g₂_skel (ι₂_ext (E_Δ u₁))) :=
            (hLeft_g2 _ hw₁_X2).symm
        _ = g₂_skel_inv (g₂_skel (ι₂_ext (E_Δ u₂))) := congrArg g₂_skel_inv hEq
        _ = ι₂_ext (E_Δ u₂) := hLeft_g2 _ hw₂_X2
    have hE_eq : E_Δ u₁ = E_Δ u₂ :=
      hInj_ι2ext (hSub_EΔ_M2 (Set.mem_image_of_mem E_Δ hu₁))
        (hSub_EΔ_M2 (Set.mem_image_of_mem E_Δ hu₂)) hι_eq
    exact hInj_EΔ hu₁ hu₂ hE_eq

  obtain ⟨σ₀, σ₂, Ψ_col, Ψ_col_inv, hσ₀, hσ₂,
      hCont_Ψcol, hCont_Ψcol_inv, hMaps_Ψcol, hMaps_Ψcol_inv,
      hMaps_Ψcol_Tmer, hMaps_Ψcol_inv_Tmer,
      hLeft_Ψcol, hRight_Ψcol, hΨcol_outer_id, hΨcol_inner_eq⟩ :=
    torus2_meridian_band_pl_collar_untangling e_rim f_band hMaps_erim hInj_erim hValidBand

  have hσ₀_sq : σ₀ * σ₀ = 1 := by rcases hσ₀ with rfl | rfl <;> norm_num
  have hσ₂_sq : σ₂ * σ₂ = 1 := by rcases hσ₂ with rfl | rfl <;> norm_num
  have hσ₀_abs : |σ₀| = 1 := by rcases hσ₀ with rfl | rfl <;> norm_num
  have hσ₂_abs : |σ₂| = 1 := by rcases hσ₂ with rfl | rfl <;> norm_num
  have hσ₀_ne : σ₀ ≠ 0 := by rcases hσ₀ with rfl | rfl <;> norm_num

  have hMaxScale : ∀ x : R3,
      max (|(wtP3MapU σ₀ σ₂ x) 0|) (|(wtP3MapU σ₀ σ₂ x) 1|) =
        8 * max (|x 0|) (|x 1|) := by
    intro x
    change max (|σ₀ * (8 * x 0)|) (|8 * x 1|) = 8 * max (|x 0|) (|x 1|)
    have h0 : |σ₀ * (8 * x 0)| = 8 * |x 0| := by
      rw [abs_mul, hσ₀_abs, one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h1 : |8 * x 1| = 8 * |x 1| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    rw [h0, h1, ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8)]

  have hwtP3_lid : ∀ x : R3, |x 2| = 1 / 8 → |(wtP3MapU σ₀ σ₂ x) 2| = 1 / 2 := by
    intro x hx2
    change |σ₂ * (if x 2 ≤ 0 then -(4 / 3 : ℝ) * (x 2 + 1 / 2)
      else (4 / 3 : ℝ) * (1 / 2 - x 2))| = 1 / 2
    rw [abs_mul, hσ₂_abs, one_mul]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 8)).mp hx2 with hpos | hneg
    · rw [hpos, if_neg (by norm_num : ¬ ((1 / 8 : ℝ) ≤ 0))]
      norm_num
    · rw [hneg, if_pos (by norm_num : (-(1 / 8 : ℝ)) ≤ 0)]
      norm_num

  
  let P_ext : Set Torus3 := (Set.univ : Set Torus3) \ (torus3Proj '' openCube3 (1 / 8))
  let X_skel : Set (Fin W₁₁.n → ℝ) :=
    X₂ ∪ (ι₂_ext '' (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 1 / 2}))
  let B₃ : Set (Fin W₁₁.n → ℝ) :=
    (ι₃_m '' M₃.carrier) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4))

  have hCont_m01 : Continuous (fun x : R3 => max (|x 0|) (|x 1|)) :=
    ((hCont_coord 0).abs).max ((hCont_coord 1).abs)

  have hCl_wtP12 : IsClosed wtCutP12 := by
    refine (IsCompact.of_isClosed_subset hCompCubeHalf
      ((hClosedCube (1 / 2)).inter (isClosed_le continuous_const hCont_m01))
      (fun _ hx => hx.1)).image hCont_proj |>.isClosed
  have hCl_wtP12Outer : IsClosed wtCutP12Outer := by
    refine (IsCompact.of_isClosed_subset hCompCubeHalf
      ((hClosedCube (1 / 2)).inter (isClosed_le continuous_const hCont_m01))
      (fun _ hx => hx.1)).image hCont_proj |>.isClosed
  have hCl_wtRcol : IsClosed wtCutRcol := by
    refine (IsCompact.of_isClosed_subset hCompCubeHalf
      ((hClosedCube (1 / 2)).inter
        ((isClosed_le continuous_const hCont_m01).inter (isClosed_le hCont_m01 continuous_const)))
      (fun _ hx => hx.1)).image hCont_proj |>.isClosed
  have hCl_wtP3 : IsClosed wtCutP3 := by
    refine (IsCompact.of_isClosed_subset hCompCubeHalf
      ((hClosedCube (1 / 2)).inter
        ((isClosed_le (hCont_coord 0).abs continuous_const).inter
          ((isClosed_le (hCont_coord 1).abs continuous_const).inter
            (isClosed_le continuous_const (hCont_coord 2).abs))))
      (fun _ hx => hx.1)).image hCont_proj |>.isClosed

  have hP12_union : wtCutP12 = wtCutP12Outer ∪ wtCutRcol := by
    ext q
    constructor
    · rintro ⟨x, ⟨hx, hm⟩, rfl⟩
      rcases le_or_gt (1 / 4 : ℝ) (max (|x 0|) (|x 1|)) with hge | hlt
      · exact Or.inl ⟨x, ⟨hx, hge⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨hx, hm, le_of_lt hlt⟩, rfl⟩
    · rintro (⟨x, ⟨hx, hm⟩, rfl⟩ | ⟨x, ⟨hx, hm, _⟩, rfl⟩)
      · exact ⟨x, ⟨hx, le_trans (by norm_num) hm⟩, rfl⟩
      · exact ⟨x, ⟨hx, hm⟩, rfl⟩

  have hPext_union : P_ext = wtCutP12 ∪ wtCutP3 := by
    ext q
    constructor
    · intro ⟨_, hqn⟩
      obtain ⟨x, hx, rfl⟩ := hSurjCubeHalf q
      by_cases hm : (1 / 8 : ℝ) ≤ max (|x 0|) (|x 1|)
      · exact Or.inl ⟨x, ⟨hx, hm⟩, rfl⟩
      · push_neg at hm
        have hx0 : |x 0| < 1 / 8 := lt_of_le_of_lt (le_max_left _ _) hm
        have hx1 : |x 1| < 1 / 8 := lt_of_le_of_lt (le_max_right _ _) hm
        have hx2 : (1 / 8 : ℝ) ≤ |x 2| := by
          by_contra hx2_lt
          push_neg at hx2_lt
          refine hqn ⟨x, ?_, rfl⟩
          intro i; fin_cases i <;> assumption
        exact Or.inr ⟨x, ⟨hx, le_of_lt hx0, le_of_lt hx1, hx2⟩, rfl⟩
    · rintro (⟨x, ⟨hx, hm⟩, rfl⟩ | ⟨x, ⟨hx, _, _, hx2⟩, rfl⟩)
      · refine ⟨Set.mem_univ _, ?_⟩
        rintro ⟨y, hy, hEq⟩
        have hy_half : y ∈ closedCube3 (1 / 2) :=
          fun i => le_trans (le_of_lt (hy i)) (by norm_num)
        have h0 := (hAbsEq hx hy_half hEq.symm 0).1
        have h1 := (hAbsEq hx hy_half hEq.symm 1).1
        have hm_lt : max (|x 0|) (|x 1|) < 1 / 8 := by
          rw [h0, h1]; exact max_lt (hy 0) (hy 1)
        linarith
      · refine ⟨Set.mem_univ _, ?_⟩
        rintro ⟨y, hy, hEq⟩
        have hy_half : y ∈ closedCube3 (1 / 2) :=
          fun i => le_trans (le_of_lt (hy i)) (by norm_num)
        have h2 := (hAbsEq hx hy_half hEq.symm 2).1
        have hy2 := hy 2
        linarith

  have hComp_Pext : IsCompact P_ext := by
    rw [hPext_union]
    exact ((IsCompact.of_isClosed_subset hCompCubeHalf
      ((hClosedCube (1 / 2)).inter (isClosed_le continuous_const hCont_m01))
      (fun _ hx => hx.1)).image hCont_proj).union
      ((IsCompact.of_isClosed_subset hCompCubeHalf
        ((hClosedCube (1 / 2)).inter
          ((isClosed_le (hCont_coord 0).abs continuous_const).inter
            ((isClosed_le (hCont_coord 1).abs continuous_const).inter
              (isClosed_le continuous_const (hCont_coord 2).abs))))
        (fun _ hx => hx.1)).image hCont_proj)

  let Θ_P12_inv : Torus3 → Torus3 := fun q => if q ∈ wtCutRcol then Ψ_col_inv q else q
  let Θ_P12 : Torus3 → Torus3 := fun q => if q ∈ wtCutRcol then Ψ_col q else q

  have hΘ12_eq_outer : Set.EqOn Θ_P12_inv id wtCutP12Outer := by
    rintro _ ⟨x, ⟨hx, hm_ge⟩, rfl⟩
    dsimp [Θ_P12_inv]
    by_cases hqR : torus3Proj x ∈ wtCutRcol
    · simp only [hqR, ↓reduceIte]
      rcases hqR with ⟨y, ⟨hy, _, hm_le⟩, hEq⟩
      have h0 := (hAbsEq hx hy hEq.symm 0).1
      have h1 := (hAbsEq hx hy hEq.symm 1).1
      have hm_eq : max (|x 0|) (|x 1|) = 1 / 4 := by
        have hm_xy : max (|x 0|) (|x 1|) = max (|y 0|) (|y 1|) := by rw [h0, h1]
        linarith
      exact (hΨcol_outer_id x hx hm_eq).2
    · simp only [hqR, ↓reduceIte]

  have hCont_Θ12_inv : ContinuousOn Θ_P12_inv wtCutP12 := by
    rw [hP12_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hCl_wtP12Outer hCl_wtRcol
    · exact continuousOn_id.congr hΘ12_eq_outer
    · refine hCont_Ψcol_inv.congr ?_
      intro q hq; dsimp [Θ_P12_inv]; simp only [hq, ↓reduceIte]

  have hMaps_Θ12_inv : Set.MapsTo Θ_P12_inv wtCutP12 wtCutP12 := by
    intro q hq
    dsimp [Θ_P12_inv]
    by_cases hqR : q ∈ wtCutRcol
    · simp only [hqR, ↓reduceIte]
      rw [hP12_union]; exact Or.inr (hMaps_Ψcol_inv hqR)
    · simp only [hqR, ↓reduceIte]; exact hq

  have hLeft_Θ12 : ∀ q ∈ wtCutP12, Θ_P12 (Θ_P12_inv q) = q := by
    intro q _
    dsimp [Θ_P12, Θ_P12_inv]
    by_cases hqR : q ∈ wtCutRcol
    · have himg : Ψ_col_inv q ∈ wtCutRcol := hMaps_Ψcol_inv hqR
      simp only [hqR, himg, ↓reduceIte]
      exact hRight_Ψcol q hqR
    · simp only [hqR, ↓reduceIte]

  have hRight_Θ12 : ∀ q ∈ wtCutP12, Θ_P12_inv (Θ_P12 q) = q := by
    intro q _
    dsimp [Θ_P12, Θ_P12_inv]
    by_cases hqR : q ∈ wtCutRcol
    · have himg : Ψ_col q ∈ wtCutRcol := hMaps_Ψcol hqR
      simp only [hqR, himg, ↓reduceIte]
      exact hLeft_Ψcol q hqR
    · simp only [hqR, ↓reduceIte]

  let g_P12_inv : Torus3 → (Fin W₁₁.n → ℝ) := fun q => g₂_skel_inv (Θ_P12_inv q)
  have hCont_gP12_inv : ContinuousOn g_P12_inv wtCutP12 :=
    hCont_g2inv.comp hCont_Θ12_inv hMaps_Θ12_inv
  have hMaps_gP12_inv : Set.MapsTo g_P12_inv wtCutP12 X₂ :=
    hMaps_g2inv.comp hMaps_Θ12_inv

  let B_P3_neg : Set R3 :=
    closedBox3 (BraidClosure.mkR3 (-(1 / 8)) (-(1 / 8)) (-(1 / 2)))
      (BraidClosure.mkR3 (1 / 8) (1 / 8) (-(1 / 8)))
  let B_P3_pos : Set R3 :=
    closedBox3 (BraidClosure.mkR3 (-(1 / 8)) (-(1 / 8)) (1 / 8))
      (BraidClosure.mkR3 (1 / 8) (1 / 8) (1 / 2))
  let P3_neg : Set Torus3 := torus3Proj '' B_P3_neg
  let P3_pos : Set Torus3 := torus3Proj '' B_P3_pos

  have hClosedBox : ∀ a b : R3, IsClosed (closedBox3 a b) := by
    intro a b
    have hEq : closedBox3 a b = ⋂ i : Fin 3, {x : R3 | a i ≤ x i ∧ x i ≤ b i} := by
      ext x; simp [closedBox3]
    rw [hEq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hCont_coord i)).inter
        (isClosed_le (hCont_coord i) continuous_const)

  have hSub_BP3_neg_half : B_P3_neg ⊆ closedCube3 (1 / 2) := by
    intro x hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    rw [hmk0, hmk0] at h0; rw [hmk1, hmk1] at h1; rw [hmk2, hmk2] at h2
    refine hFin3 ?_ ?_ ?_
    · exact abs_le.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
    · exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · exact abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩

  have hSub_BP3_pos_half : B_P3_pos ⊆ closedCube3 (1 / 2) := by
    intro x hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    rw [hmk0, hmk0] at h0; rw [hmk1, hmk1] at h1; rw [hmk2, hmk2] at h2
    refine hFin3 ?_ ?_ ?_
    · exact abs_le.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
    · exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · exact abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩

  have hComp_BP3_neg : IsCompact B_P3_neg :=
    IsCompact.of_isClosed_subset hCompCubeHalf (hClosedBox _ _) hSub_BP3_neg_half
  have hComp_BP3_pos : IsCompact B_P3_pos :=
    IsCompact.of_isClosed_subset hCompCubeHalf (hClosedBox _ _) hSub_BP3_pos_half
  have hCl_P3_neg : IsClosed P3_neg := (hComp_BP3_neg.image hCont_proj).isClosed
  have hCl_P3_pos : IsClosed P3_pos := (hComp_BP3_pos.image hCont_proj).isClosed

  have hBP3_union :
      B_P3_neg ∪ B_P3_pos =
        {x : R3 | x ∈ closedCube3 (1 / 2) ∧ |x 0| ≤ 1 / 8 ∧ |x 1| ≤ 1 / 8 ∧ 1 / 8 ≤ |x 2|} := by
    ext x
    constructor
    · rintro (hx | hx)
      · have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
        rw [hmk0, hmk0] at h0; rw [hmk1, hmk1] at h1; rw [hmk2, hmk2] at h2
        exact ⟨hSub_BP3_neg_half hx, abs_le.mpr h0, abs_le.mpr h1,
          le_trans (by linarith [h2.2]) (neg_le_abs (x 2))⟩
      · have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
        rw [hmk0, hmk0] at h0; rw [hmk1, hmk1] at h1; rw [hmk2, hmk2] at h2
        exact ⟨hSub_BP3_pos_half hx, abs_le.mpr h0, abs_le.mpr h1,
          le_trans h2.1 (le_abs_self (x 2))⟩
    · rintro ⟨hx_half, hx0, hx1, hx2⟩
      rcases abs_le.mp hx0 with ⟨hx0a, hx0b⟩
      rcases abs_le.mp hx1 with ⟨hx1a, hx1b⟩
      rcases abs_le.mp (hx_half 2) with ⟨hx2a, hx2b⟩
      rcases le_abs.mp hx2 with hx2_pos | hx2_neg
      · right
        refine hFin3 ?_ ?_ ?_
        · rw [hmk0, hmk0]; exact ⟨hx0a, hx0b⟩
        · rw [hmk1, hmk1]; exact ⟨hx1a, hx1b⟩
        · rw [hmk2, hmk2]; exact ⟨hx2_pos, hx2b⟩
      · left
        refine hFin3 ?_ ?_ ?_
        · rw [hmk0, hmk0]; exact ⟨hx0a, hx0b⟩
        · rw [hmk1, hmk1]; exact ⟨hx1a, hx1b⟩
        · rw [hmk2, hmk2]; exact ⟨hx2a, by linarith⟩

  have hwtCutP3_union : wtCutP3 = P3_neg ∪ P3_pos := by
    dsimp [wtCutP3, P3_neg, P3_pos]
    rw [← Set.image_union, hBP3_union]

  have hInj_BP3_neg : Set.InjOn torus3Proj B_P3_neg := by
    intro x hx y hy hEq
    ext i
    have hcases := (hAbsEq (hSub_BP3_neg_half hx) (hSub_BP3_neg_half hy) hEq i).2
    rcases hcases with hxy | ⟨hx_hi, hy_lo⟩ | ⟨hx_lo, hy_hi⟩
    · exact hxy
    · have hxi := hx i
      fin_cases i <;> simp [BraidClosure.mkR3] at hxi hx_hi <;> linarith
    · have hyi := hy i
      fin_cases i <;> simp [BraidClosure.mkR3] at hyi hy_hi <;> linarith

  have hInj_BP3_pos : Set.InjOn torus3Proj B_P3_pos := by
    intro x hx y hy hEq
    ext i
    have hcases := (hAbsEq (hSub_BP3_pos_half hx) (hSub_BP3_pos_half hy) hEq i).2
    rcases hcases with hxy | ⟨hx_hi, hy_lo⟩ | ⟨hx_lo, hy_hi⟩
    · exact hxy
    · have hyi := hy i
      fin_cases i <;> simp [BraidClosure.mkR3] at hyi hy_lo <;> linarith
    · have hxi := hx i
      fin_cases i <;> simp [BraidClosure.mkR3] at hxi hx_lo <;> linarith

  haveI : CompactSpace ↥B_P3_neg := isCompact_iff_compactSpace.mp hComp_BP3_neg
  let e_P3_neg : ↥B_P3_neg ≃ ↥P3_neg :=
    Equiv.ofBijective
      (fun x => ⟨torus3Proj x.1, ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun x₁ x₂ h => Subtype.ext (hInj_BP3_neg x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨_, x, hx, hxq⟩ => ⟨⟨x, hx⟩, Subtype.ext hxq⟩⟩
  have hCont_eP3_neg_symm : Continuous ⇑e_P3_neg.symm :=
    ((hCont_proj.comp continuous_subtype_val).subtype_mk _ :
      Continuous ⇑e_P3_neg).continuous_symm_of_equiv_compact_to_t2
  let s_P3_neg : Torus3 → R3 := fun q =>
    if hq : q ∈ P3_neg then (e_P3_neg.symm ⟨q, hq⟩).1 else 0
  have hContOn_sP3_neg : ContinuousOn s_P3_neg P3_neg := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : P3_neg.domRestrict s_P3_neg = fun q : ↥P3_neg => (e_P3_neg.symm q).1 := by
      funext ⟨q, hq⟩; dsimp [s_P3_neg]; exact dif_pos hq
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_eP3_neg_symm
  have hsP3_neg_mem : ∀ q ∈ P3_neg, s_P3_neg q ∈ B_P3_neg := by
    intro q hq; dsimp [s_P3_neg]; rw [dif_pos hq]; exact (e_P3_neg.symm ⟨q, hq⟩).2
  have hsP3_neg_right : ∀ q ∈ P3_neg, torus3Proj (s_P3_neg q) = q := by
    intro q hq; dsimp [s_P3_neg]; rw [dif_pos hq]
    exact Subtype.ext_iff.mp (e_P3_neg.apply_symm_apply ⟨q, hq⟩)
  have _hsP3_neg_left : ∀ x ∈ B_P3_neg, s_P3_neg (torus3Proj x) = x := by
    intro x hx
    have hq : torus3Proj x ∈ P3_neg := ⟨x, hx, rfl⟩
    dsimp [s_P3_neg]; rw [dif_pos hq]
    exact congrArg Subtype.val (e_P3_neg.symm_apply_apply ⟨x, hx⟩)

  haveI : CompactSpace ↥B_P3_pos := isCompact_iff_compactSpace.mp hComp_BP3_pos
  let e_P3_pos : ↥B_P3_pos ≃ ↥P3_pos :=
    Equiv.ofBijective
      (fun x => ⟨torus3Proj x.1, ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun x₁ x₂ h => Subtype.ext (hInj_BP3_pos x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨_, x, hx, hxq⟩ => ⟨⟨x, hx⟩, Subtype.ext hxq⟩⟩
  have hCont_eP3_pos_symm : Continuous ⇑e_P3_pos.symm :=
    ((hCont_proj.comp continuous_subtype_val).subtype_mk _ :
      Continuous ⇑e_P3_pos).continuous_symm_of_equiv_compact_to_t2
  let s_P3_pos : Torus3 → R3 := fun q =>
    if hq : q ∈ P3_pos then (e_P3_pos.symm ⟨q, hq⟩).1 else 0
  have hContOn_sP3_pos : ContinuousOn s_P3_pos P3_pos := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : P3_pos.domRestrict s_P3_pos = fun q : ↥P3_pos => (e_P3_pos.symm q).1 := by
      funext ⟨q, hq⟩; dsimp [s_P3_pos]; exact dif_pos hq
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_eP3_pos_symm
  have hsP3_pos_mem : ∀ q ∈ P3_pos, s_P3_pos q ∈ B_P3_pos := by
    intro q hq; dsimp [s_P3_pos]; rw [dif_pos hq]; exact (e_P3_pos.symm ⟨q, hq⟩).2
  have _hsP3_pos_right : ∀ q ∈ P3_pos, torus3Proj (s_P3_pos q) = q := by
    intro q hq; dsimp [s_P3_pos]; rw [dif_pos hq]
    exact Subtype.ext_iff.mp (e_P3_pos.apply_symm_apply ⟨q, hq⟩)
  have hsP3_pos_left : ∀ x ∈ B_P3_pos, s_P3_pos (torus3Proj x) = x := by
    intro x hx
    have hq : torus3Proj x ∈ P3_pos := ⟨x, hx, rfl⟩
    dsimp [s_P3_pos]; rw [dif_pos hq]
    exact congrArg Subtype.val (e_P3_pos.symm_apply_apply ⟨x, hx⟩)

  have hCont_mkR3 : ∀ {f₀ f₁ f₂ : R3 → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x : R3 => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro f₀ f₁ f₂ hc0 hc1 hc2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> [exact hc0; exact hc1; exact hc2]

  have hContOn_wtP3_neg : ContinuousOn (wtP3MapU σ₀ σ₂) B_P3_neg := by
    have hc_neg : Continuous (fun x : R3 =>
        BraidClosure.mkR3 (σ₀ * (8 * x 0)) (8 * x 1) (σ₂ * (-(4 / 3 : ℝ) * (x 2 + 1 / 2)))) :=
      hCont_mkR3
        (continuous_const.mul (continuous_const.mul (hCont_coord 0)))
        (continuous_const.mul (hCont_coord 1))
        (continuous_const.mul (continuous_const.mul ((hCont_coord 2).add continuous_const)))
    refine hc_neg.continuousOn.congr ?_
    intro x hx
    have hx2 : x 2 ≤ 0 := by have h2 := hx 2; rw [hmk2, hmk2] at h2; linarith
    dsimp only [wtP3MapU]
    rw [if_pos hx2]

  have hContOn_wtP3_pos : ContinuousOn (wtP3MapU σ₀ σ₂) B_P3_pos := by
    have hc_pos : Continuous (fun x : R3 =>
        BraidClosure.mkR3 (σ₀ * (8 * x 0)) (8 * x 1) (σ₂ * ((4 / 3 : ℝ) * (1 / 2 - x 2)))) :=
      hCont_mkR3
        (continuous_const.mul (continuous_const.mul (hCont_coord 0)))
        (continuous_const.mul (hCont_coord 1))
        (continuous_const.mul (continuous_const.mul (continuous_const.sub (hCont_coord 2))))
    refine hc_pos.continuousOn.congr ?_
    intro x hx
    have hx2 : ¬ (x 2 ≤ 0) := by have h2 := hx 2; rw [hmk2, hmk2] at h2; linarith
    dsimp only [wtP3MapU]
    rw [if_neg hx2]

  have hwtP3_mem : ∀ x ∈ B_P3_neg ∪ B_P3_pos,
      wtP3MapU σ₀ σ₂ x ∈ {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 1 / 2} := by
    intro x hx
    rw [hBP3_union] at hx
    rcases hx with ⟨hx_half, hx0, hx1, hx2⟩
    have hu0 : |σ₀ * (8 * x 0)| ≤ 1 := by
      rw [abs_mul, abs_mul, hσ₀_abs, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    have hu1 : |8 * x 1| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    have hu2 : |(wtP3MapU σ₀ σ₂ x) 2| ≤ 1 / 2 := by
      dsimp [wtP3MapU, BraidClosure.mkR3]
      rcases abs_le.mp (hx_half 2) with ⟨h2lo, h2hi⟩
      by_cases hle0 : x 2 ≤ 0
      · have hx2_le : x 2 ≤ -(1 / 8 : ℝ) := by
          rcases le_abs.mp hx2 with hpos | hneg <;> linarith
        simp only [hle0, ↓reduceIte]
        rw [abs_mul, hσ₂_abs, one_mul, abs_le]
        constructor <;> linarith
      · push_neg at hle0
        have hx2_ge : (1 / 8 : ℝ) ≤ x 2 := by
          rcases le_abs.mp hx2 with hpos | hneg <;> linarith
        simp only [not_le.mpr hle0, ↓reduceIte]
        rw [abs_mul, hσ₂_abs, one_mul, abs_le]
        constructor <;> linarith
    refine ⟨?_, hu2⟩
    intro i; fin_cases i
    · simpa [wtP3MapU, BraidClosure.mkR3] using hu0
    · simpa [wtP3MapU, BraidClosure.mkR3] using hu1
    · exact le_trans hu2 (by norm_num)

  have hwtP3_congr_proj : ∀ {x y : R3},
      x ∈ B_P3_neg ∪ B_P3_pos → y ∈ B_P3_neg ∪ B_P3_pos →
      torus3Proj x = torus3Proj y → wtP3MapU σ₀ σ₂ x = wtP3MapU σ₀ σ₂ y := by
    intro x y hx hy hEq
    rw [hBP3_union] at hx hy
    rcases hx with ⟨hx_half, hx0, hx1, _⟩
    rcases hy with ⟨hy_half, hy0, hy1, _⟩
    have hc0 : x 0 = y 0 := by
      rcases (hAbsEq hx_half hy_half hEq 0).2 with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exfalso; rw [h] at hx0; norm_num at hx0
      · exfalso; rw [h] at hx0; norm_num at hx0
    have hc1 : x 1 = y 1 := by
      rcases (hAbsEq hx_half hy_half hEq 1).2 with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exfalso; rw [h] at hx1; norm_num at hx1
      · exfalso; rw [h] at hx1; norm_num at hx1
    rcases (hAbsEq hx_half hy_half hEq 2).2 with hc2 | ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
    · ext i; fin_cases i <;> simp [wtP3MapU, BraidClosure.mkR3, hc0, hc1, hc2]
    · ext i; fin_cases i <;> simp [wtP3MapU, BraidClosure.mkR3, hc0, hc1, hx2, hy2] <;> norm_num
    · ext i; fin_cases i <;> simp [wtP3MapU, BraidClosure.mkR3, hc0, hc1, hx2, hy2] <;> norm_num

  have hCont_ι2 : Continuous ι₂_ext := ι₂_ext.continuous_of_finiteDimensional
  let g_P3_inv : Torus3 → (Fin W₁₁.n → ℝ) := fun q =>
    if q ∈ P3_neg then ι₂_ext (E_Δ (wtP3MapU σ₀ σ₂ (s_P3_neg q)))
    else ι₂_ext (E_Δ (wtP3MapU σ₀ σ₂ (s_P3_pos q)))

  have hgP3_apply : ∀ x ∈ B_P3_neg ∪ B_P3_pos,
      g_P3_inv (torus3Proj x) = ι₂_ext (E_Δ (wtP3MapU σ₀ σ₂ x)) := by
    intro x hx
    dsimp [g_P3_inv]
    by_cases hq : torus3Proj x ∈ P3_neg
    · simp only [hq, ↓reduceIte]
      have hs_mem : s_P3_neg (torus3Proj x) ∈ B_P3_neg ∪ B_P3_pos :=
        Or.inl (hsP3_neg_mem _ hq)
      rw [hwtP3_congr_proj hs_mem hx (hsP3_neg_right _ hq)]
    · simp only [hq, ↓reduceIte]
      rcases hx with hx_n | hx_p
      · exact False.elim (hq ⟨x, hx_n, rfl⟩)
      · rw [hsP3_pos_left x hx_p]

  have hCont_gP3_inv : ContinuousOn g_P3_inv wtCutP3 := by
    rw [hwtCutP3_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hCl_P3_neg hCl_P3_pos
    · have hComp1 : ContinuousOn (fun q => wtP3MapU σ₀ σ₂ (s_P3_neg q)) P3_neg :=
        hContOn_wtP3_neg.comp hContOn_sP3_neg hsP3_neg_mem
      have hMaps1 : Set.MapsTo (fun q => wtP3MapU σ₀ σ₂ (s_P3_neg q)) P3_neg (closedCube3 1) :=
        fun q hq => (hwtP3_mem _ (Or.inl (hsP3_neg_mem q hq))).1
      refine (hCont_ι2.comp_continuousOn (hCont_EΔ.comp hComp1 hMaps1)).congr ?_
      intro q hq; dsimp [g_P3_inv]; simp only [hq, ↓reduceIte]
    · have hComp2 : ContinuousOn (fun q => wtP3MapU σ₀ σ₂ (s_P3_pos q)) P3_pos :=
        hContOn_wtP3_pos.comp hContOn_sP3_pos hsP3_pos_mem
      have hMaps2 : Set.MapsTo (fun q => wtP3MapU σ₀ σ₂ (s_P3_pos q)) P3_pos (closedCube3 1) :=
        fun q hq => (hwtP3_mem _ (Or.inr (hsP3_pos_mem q hq))).1
      refine (hCont_ι2.comp_continuousOn (hCont_EΔ.comp hComp2 hMaps2)).congr ?_
      rintro _ ⟨x, hx_pos, rfl⟩
      dsimp only [Function.comp_apply]
      rw [hgP3_apply x (Or.inr hx_pos), hsP3_pos_left x hx_pos]

  let g_skel_inv : Torus3 → (Fin W₁₁.n → ℝ) := fun q =>
    if q ∈ wtCutP3 then g_P3_inv q else g_P12_inv q

  have hSeam_P12_P3 : ∀ q ∈ wtCutP12 ∩ wtCutP3, g_P3_inv q = g_P12_inv q := by
    rintro q ⟨⟨y, ⟨hy_half, hmy⟩, rfl⟩, hqP3⟩
    rw [hwtCutP3_union] at hqP3
    have hex_x : ∃ x ∈ B_P3_neg ∪ B_P3_pos, torus3Proj x = torus3Proj y := by
      rcases hqP3 with ⟨x, hx, hEq⟩ | ⟨x, hx, hEq⟩
      · exact ⟨x, Or.inl hx, hEq⟩
      · exact ⟨x, Or.inr hx, hEq⟩
    obtain ⟨x, hx_mem, hEq_xy⟩ := hex_x
    have hx_props := (Set.ext_iff.mp hBP3_union x).mp hx_mem
    rcases hx_props with ⟨hx_half, hx0, hx1, hx2⟩
    have h0 := (hAbsEq hx_half hy_half hEq_xy 0).1
    have h1 := (hAbsEq hx_half hy_half hEq_xy 1).1
    have hm_le : max (|x 0|) (|x 1|) ≤ 1 / 8 := max_le hx0 hx1
    have hm_ge : 1 / 8 ≤ max (|x 0|) (|x 1|) := by rw [h0, h1]; exact hmy
    have hm_eq : max (|x 0|) (|x 1|) = 1 / 8 := le_antisymm hm_le hm_ge
    have hq_Rcol : torus3Proj x ∈ wtCutRcol :=
      ⟨x, ⟨hx_half, le_of_eq hm_eq.symm, le_trans (le_of_eq hm_eq) (by norm_num)⟩, rfl⟩
    rw [← hEq_xy, hgP3_apply x hx_mem]
    dsimp [g_P12_inv, Θ_P12_inv]
    simp only [hq_Rcol, ↓reduceIte]
    rw [hΨcol_inner_eq x hx_half hm_eq hx2]
    dsimp [e_rim]
    set u := wtP3MapU σ₀ σ₂ x
    have hu_mem := hwtP3_mem x hx_mem
    have hu_rim : max (|u 0|) (|u 1|) = 1 := by
      dsimp only [u]
      rw [hMaxScale x, hm_eq]
      norm_num
    have hT : E_Δ u ∈ T_mer := hEΔ_rim_Tmer u hu_mem.1 hu_rim
    have hw_X2 : ι₂_ext (E_Δ u) ∈ X₂ := by
      have hmem : ι₂_ext (E_Δ u) ∈ X₂ ∩ (ι₂_ext '' M₂_ext.carrier) := by
        rw [hInter_X2_M2ext]; exact Set.mem_image_of_mem ι₂_ext hT
      exact hmem.1
    exact (hLeft_g2 _ hw_X2).symm

  have hg_eq_P12 : Set.EqOn g_skel_inv g_P12_inv wtCutP12 := by
    intro q hq
    dsimp [g_skel_inv]
    by_cases hq3 : q ∈ wtCutP3
    · simp only [hq3, ↓reduceIte]; exact hSeam_P12_P3 q ⟨hq, hq3⟩
    · simp only [hq3, ↓reduceIte]

  have hg_eq_P3 : Set.EqOn g_skel_inv g_P3_inv wtCutP3 := by
    intro q hq; dsimp [g_skel_inv]; simp only [hq, ↓reduceIte]

  have hCont_gskel_inv : ContinuousOn g_skel_inv P_ext := by
    rw [hPext_union]
    exact ContinuousOn.union_of_isClosed
      (hCont_gP12_inv.congr hg_eq_P12) (hCont_gP3_inv.congr hg_eq_P3)
      hCl_wtP12 hCl_wtP3

  have hwtP3_surj : ∀ u : R3, u ∈ closedCube3 1 → |u 2| ≤ 1 / 2 →
      ∃ x ∈ B_P3_neg ∪ B_P3_pos, wtP3MapU σ₀ σ₂ x = u := by
    intro u hu1 hu2
    let s : ℝ := σ₂ * u 2
    have hs_abs : |s| ≤ 1 / 2 := by
      dsimp [s]; rw [abs_mul, hσ₂_abs, one_mul]; exact hu2
    rcases abs_le.mp hs_abs with ⟨hs_lo, hs_hi⟩
    let x₂ : ℝ := if s ≤ 0 then -(1 / 2 : ℝ) - (3 / 4 : ℝ) * s else (1 / 2 : ℝ) - (3 / 4 : ℝ) * s
    let x : R3 := BraidClosure.mkR3 (σ₀ * u 0 / 8) (u 1 / 8) x₂
    have hx0 : |x 0| ≤ 1 / 8 := by
      change |σ₀ * u 0 / 8| ≤ 1 / 8
      rw [abs_div, abs_mul, hσ₀_abs, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have h0 := hu1 0; linarith
    have hx1 : |x 1| ≤ 1 / 8 := by
      change |u 1 / 8| ≤ 1 / 8
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have h1 := hu1 1; linarith
    have hx_mem : x ∈ B_P3_neg ∪ B_P3_pos := by
      rw [hBP3_union]
      refine ⟨?_, hx0, hx1, ?_⟩
      · refine hFin3 ?_ ?_ ?_
        · linarith
        · linarith
        · change |x₂| ≤ 1 / 2
          dsimp [x₂]
          by_cases hle : s ≤ 0
          · simp only [hle, ↓reduceIte]; rw [abs_le]; constructor <;> linarith
          · simp only [hle, ↓reduceIte]; push_neg at hle; rw [abs_le]; constructor <;> linarith
      · change 1 / 8 ≤ |x₂|
        dsimp [x₂]
        by_cases hle : s ≤ 0
        · simp only [hle, ↓reduceIte]
          exact le_trans (by linarith) (neg_le_abs _)
        · simp only [hle, ↓reduceIte]; push_neg at hle
          exact le_trans (by linarith) (le_abs_self _)
    refine ⟨x, hx_mem, ?_⟩
    ext i; fin_cases i
    · change σ₀ * (8 * (σ₀ * u 0 / 8)) = u 0
      calc σ₀ * (8 * (σ₀ * u 0 / 8)) = (σ₀ * σ₀) * u 0 := by ring
        _ = u 0 := by rw [hσ₀_sq, one_mul]
    · change 8 * (u 1 / 8) = u 1; ring
    · dsimp [wtP3MapU, BraidClosure.mkR3, x, x₂]
      by_cases hle : s ≤ 0
      · simp only [hle, ↓reduceIte]
        have hx2_le0 : -(1 / 2 : ℝ) - (3 / 4 : ℝ) * s ≤ 0 := by linarith
        simp only [hx2_le0, ↓reduceIte]
        calc σ₂ * (-(4 / 3 : ℝ) * (-(1 / 2 : ℝ) - 3 / 4 * s + 1 / 2))
            = σ₂ * s := by ring
          _ = (σ₂ * σ₂) * u 2 := by dsimp [s]; ring
          _ = u 2 := by rw [hσ₂_sq, one_mul]
      · simp only [hle, ↓reduceIte]; push_neg at hle
        have hx2_gt0 : ¬ ((1 / 2 : ℝ) - (3 / 4 : ℝ) * s ≤ 0) := by linarith
        simp only [hx2_gt0, ↓reduceIte]
        calc σ₂ * ((4 / 3 : ℝ) * (1 / 2 - (1 / 2 - 3 / 4 * s)))
            = σ₂ * s := by ring
          _ = (σ₂ * σ₂) * u 2 := by dsimp [s]; ring
          _ = u 2 := by rw [hσ₂_sq, one_mul]

  have hMaps_gskel_inv : Set.MapsTo g_skel_inv P_ext X_skel := by
    intro q hq
    rw [hPext_union] at hq
    rcases hq with hq12 | hq3
    · rw [hg_eq_P12 hq12]
      exact Or.inl (hMaps_gP12_inv hq12)
    · rw [hg_eq_P3 hq3]
      rw [hwtCutP3_union] at hq3
      have hex_x : ∃ x ∈ B_P3_neg ∪ B_P3_pos, torus3Proj x = q := by
        rcases hq3 with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact ⟨x, Or.inl hx, rfl⟩
        · exact ⟨x, Or.inr hx, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hex_x
      rw [hgP3_apply x hx]
      exact Or.inr (Set.mem_image_of_mem ι₂_ext
        (Set.mem_image_of_mem E_Δ (hwtP3_mem x hx)))

  have hSurj_gskel_inv : ∀ w ∈ X_skel, ∃ q ∈ P_ext, g_skel_inv q = w := by
    rintro w (hwX2 | ⟨_, ⟨u, ⟨hu1, hu2⟩, rfl⟩, rfl⟩)
    · let q := Θ_P12 (g₂_skel w)
      have hgw_P12 : g₂_skel w ∈ wtCutP12 := hMaps_g2 hwX2
      have hq_P12 : q ∈ wtCutP12 := by
        dsimp [q, Θ_P12]
        by_cases hr : g₂_skel w ∈ wtCutRcol
        · simp only [hr, ↓reduceIte]; rw [hP12_union]; exact Or.inr (hMaps_Ψcol hr)
        · simp only [hr, ↓reduceIte]; exact hgw_P12
      refine ⟨q, hPext_union ▸ Or.inl hq_P12, ?_⟩
      rw [hg_eq_P12 hq_P12]
      dsimp [g_P12_inv, q]
      rw [hRight_Θ12 (g₂_skel w) hgw_P12, hLeft_g2 w hwX2]
    · obtain ⟨x, hx, hux⟩ := hwtP3_surj u hu1 hu2
      have hq3 : torus3Proj x ∈ wtCutP3 := by
        rw [hwtCutP3_union]
        rcases hx with hxn | hxp
        · exact Or.inl ⟨x, hxn, rfl⟩
        · exact Or.inr ⟨x, hxp, rfl⟩
      refine ⟨torus3Proj x, hPext_union ▸ Or.inr hq3, ?_⟩
      rw [hg_eq_P3 hq3, hgP3_apply x hx, hux]

  have hInj_gP12_inv : Set.InjOn g_P12_inv wtCutP12 := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have hΘ_eq : Θ_P12_inv q₁ = Θ_P12_inv q₂ := by
      calc Θ_P12_inv q₁ = g₂_skel (g₂_skel_inv (Θ_P12_inv q₁)) :=
            (hRight_g2 _ (hMaps_Θ12_inv hq₁)).symm
        _ = g₂_skel (g₂_skel_inv (Θ_P12_inv q₂)) := congrArg g₂_skel hEq
        _ = Θ_P12_inv q₂ := hRight_g2 _ (hMaps_Θ12_inv hq₂)
    calc q₁ = Θ_P12 (Θ_P12_inv q₁) := (hLeft_Θ12 q₁ hq₁).symm
      _ = Θ_P12 (Θ_P12_inv q₂) := congrArg Θ_P12 hΘ_eq
      _ = q₂ := hLeft_Θ12 q₂ hq₂

  have hInj_gP3_inv : Set.InjOn g_P3_inv wtCutP3 := by
    intro q₁ hq₁ q₂ hq₂ hEq
    rw [hwtCutP3_union] at hq₁ hq₂
    have hex₁ : ∃ x₁ ∈ B_P3_neg ∪ B_P3_pos, torus3Proj x₁ = q₁ := by
      rcases hq₁ with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨x, Or.inl hx, rfl⟩
      · exact ⟨x, Or.inr hx, rfl⟩
    have hex₂ : ∃ x₂ ∈ B_P3_neg ∪ B_P3_pos, torus3Proj x₂ = q₂ := by
      rcases hq₂ with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨x, Or.inl hx, rfl⟩
      · exact ⟨x, Or.inr hx, rfl⟩
    obtain ⟨x₁, hx₁, rfl⟩ := hex₁
    obtain ⟨x₂, hx₂, rfl⟩ := hex₂
    rw [hgP3_apply x₁ hx₁, hgP3_apply x₂ hx₂] at hEq
    have hu₁ := (hwtP3_mem x₁ hx₁).1
    have hu₂ := (hwtP3_mem x₂ hx₂).1
    have hE_eq : E_Δ (wtP3MapU σ₀ σ₂ x₁) = E_Δ (wtP3MapU σ₀ σ₂ x₂) :=
      hInj_ι2ext (hSub_EΔ_M2 (Set.mem_image_of_mem E_Δ hu₁))
        (hSub_EΔ_M2 (Set.mem_image_of_mem E_Δ hu₂)) hEq
    have hu_eq : wtP3MapU σ₀ σ₂ x₁ = wtP3MapU σ₀ σ₂ x₂ := hInj_EΔ hu₁ hu₂ hE_eq
    have hc0 : x₁ 0 = x₂ 0 := by
      have h := congrArg (fun u : R3 => u 0) hu_eq
      simp only [wtP3MapU, BraidClosure.mkR3, WithLp.ofLp_toLp, ↓reduceIte] at h
      exact mul_left_cancel₀ (by norm_num : (8 : ℝ) ≠ 0) (mul_left_cancel₀ hσ₀_ne h)
    have hc1 : x₁ 1 = x₂ 1 := by
      have h := congrArg (fun u : R3 => u 1) hu_eq
      change 8 * x₁ 1 = 8 * x₂ 1 at h
      linarith
    have hc2_u : (wtP3MapU σ₀ σ₂ x₁) 2 = (wtP3MapU σ₀ σ₂ x₂) 2 :=
      congrArg (fun u : R3 => u 2) hu_eq
    simp only [wtP3MapU, BraidClosure.mkR3, WithLp.ofLp_toLp] at hc2_u
    have hσ₂_ne : σ₂ ≠ 0 := by rcases hσ₂ with rfl | rfl <;> norm_num
    have hu2_eq := mul_left_cancel₀ hσ₂_ne hc2_u
    have hx₁_p := (Set.ext_iff.mp hBP3_union x₁).mp hx₁
    have hx₂_p := (Set.ext_iff.mp hBP3_union x₂).mp hx₂
    rcases abs_le.mp (hx₁_p.1 2) with ⟨hx1_lo, hx1_hi⟩
    rcases abs_le.mp (hx₂_p.1 2) with ⟨hx2_lo, hx2_hi⟩
    have hq2_eq : q1 (x₁ 2) = q1 (x₂ 2) := by
      by_cases h1 : x₁ 2 ≤ 0 <;> by_cases h2 : x₂ 2 ≤ 0 <;>
        simp only [h1, h2, ↓reduceIte] at hu2_eq
      · congr 1; linarith
      · push_neg at h2
        have hx1_eq : x₁ 2 = -(1 / 2 : ℝ) := by linarith
        have hx2_eq : x₂ 2 = 1 / 2 := by linarith
        have hsub : (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; ring
        rw [hx1_eq, hx2_eq]
        change QuotientAddGroup.mk (-(1 / 2 : ℝ)) = QuotientAddGroup.mk (1 / 2 : ℝ)
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, hsub]
        exact hq1_int (-1)
      · push_neg at h1
        have hx1_eq : x₁ 2 = 1 / 2 := by linarith
        have hx2_eq : x₂ 2 = -(1 / 2 : ℝ) := by linarith
        have hsub : (1 / 2 : ℝ) - (-(1 / 2 : ℝ)) = ((1 : ℤ) : ℝ) := by push_cast; ring
        rw [hx1_eq, hx2_eq]
        change QuotientAddGroup.mk (1 / 2 : ℝ) = QuotientAddGroup.mk (-(1 / 2 : ℝ))
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, hsub]
        exact hq1_int 1
      · congr 1; linarith
    exact Prod.ext (congrArg q1 hc0) (Prod.ext (congrArg q1 hc1) hq2_eq)

  have hInj_gskel_inv : Set.InjOn g_skel_inv P_ext := by
    have hCross : ∀ {q₁ q₂ : Torus3}, q₁ ∈ wtCutP12 → q₂ ∈ wtCutP3 →
        g_P12_inv q₁ = g_P3_inv q₂ → q₁ = q₂ := by
      intro q₁ q₂ hq₁ hq₂ hEq
      have hq₂' := hq₂
      rw [hwtCutP3_union] at hq₂'
      have hex_x : ∃ x ∈ B_P3_neg ∪ B_P3_pos, torus3Proj x = q₂ := by
        rcases hq₂' with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact ⟨x, Or.inl hx, rfl⟩
        · exact ⟨x, Or.inr hx, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hex_x
      rw [hgP3_apply x hx] at hEq
      set u := wtP3MapU σ₀ σ₂ x
      have hu_mem := hwtP3_mem x hx
      have hw_inter : ι₂_ext (E_Δ u) ∈ X₂ ∩ (ι₂_ext '' M₂_ext.carrier) :=
        ⟨hEq ▸ hMaps_gP12_inv hq₁,
          Set.mem_image_of_mem ι₂_ext (hSub_EΔ_M2 (Set.mem_image_of_mem E_Δ hu_mem.1))⟩
      rw [hInter_X2_M2ext] at hw_inter
      rcases hw_inter with ⟨w_t, hw_t, hw_eq⟩
      have hT_sub_carr : T_mer ⊆ M₂_ext.carrier := by
        intro z hz
        have hzb : z ∈ M₂_ext.bdryCarrier := by rw [hBdry_M2ext]; exact Or.inl hz
        rcases hzb with ⟨f, hf_bdry, hzf⟩
        have hlen_pos : 0 < (M₂_ext.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
          rw [hf_bdry.2]; decide
        obtain ⟨t, ht_filt⟩ := List.exists_mem_of_length_pos hlen_pos
        rcases List.mem_filter.mp ht_filt with ⟨ht_mem, hf_sub⟩
        have hf_sub' : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub
        refine ⟨t, ht_mem, hzf.1, hzf.2.1, fun i hi => hzf.2.2 i (fun hif => hi (hf_sub' hif))⟩
      have hEu_eq : E_Δ u = w_t :=
        hInj_ι2ext (hSub_EΔ_M2 (Set.mem_image_of_mem E_Δ hu_mem.1)) (hT_sub_carr hw_t) hw_eq.symm
      have hEu_bdry : E_Δ u ∈ M₂_ext.bdryCarrier := by
        rw [hBdry_M2ext, hEu_eq]; exact Or.inl hw_t
      have hu_rim : max (|u 0|) (|u 1|) = 1 := (hEΔ_bdry_iff u hu_mem.1).mp hEu_bdry
      have hm_x : max (|x 0|) (|x 1|) = 1 / 8 := by
        dsimp only [u] at hu_rim
        rw [hMaxScale x] at hu_rim
        linarith
      have hx_half : x ∈ closedCube3 (1 / 2) := ((Set.ext_iff.mp hBP3_union x).mp hx).1
      have hq₂_P12 : torus3Proj x ∈ wtCutP12 := ⟨x, ⟨hx_half, le_of_eq hm_x.symm⟩, rfl⟩
      have hEq12 : g_P12_inv q₁ = g_P12_inv (torus3Proj x) := by
        rw [hEq, ← hgP3_apply x hx, hSeam_P12_P3 (torus3Proj x) ⟨hq₂_P12, hq₂⟩]
      exact hInj_gP12_inv hq₁ hq₂_P12 hEq12
    intro q₁ hq₁ q₂ hq₂ hEq
    rw [hPext_union] at hq₁ hq₂
    rcases hq₁ with h1_12 | h1_3 <;> rcases hq₂ with h2_12 | h2_3
    · rw [hg_eq_P12 h1_12, hg_eq_P12 h2_12] at hEq
      exact hInj_gP12_inv h1_12 h2_12 hEq
    · rw [hg_eq_P12 h1_12, hg_eq_P3 h2_3] at hEq
      exact hCross h1_12 h2_3 hEq
    · rw [hg_eq_P3 h1_3, hg_eq_P12 h2_12] at hEq
      exact (hCross h2_12 h1_3 hEq.symm).symm
    · rw [hg_eq_P3 h1_3, hg_eq_P3 h2_3] at hEq
      exact hInj_gP3_inv h1_3 h2_3 hEq

  haveI : CompactSpace ↥P_ext := isCompact_iff_compactSpace.mp hComp_Pext
  let e_skel : ↥P_ext ≃ ↥X_skel :=
    Equiv.ofBijective
      (fun q => ⟨g_skel_inv q.1, hMaps_gskel_inv q.2⟩)
      ⟨fun q₁ q₂ h => Subtype.ext (hInj_gskel_inv q₁.2 q₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨w, hw⟩ => by
         obtain ⟨q, hq, hqw⟩ := hSurj_gskel_inv w hw
         exact ⟨⟨q, hq⟩, Subtype.ext hqw⟩⟩
  have hCont_eskel : Continuous ⇑e_skel := by
    have hDom : Continuous (P_ext.domRestrict g_skel_inv) :=
      continuousOn_iff_continuous_domRestrict.mp hCont_gskel_inv
    exact hDom.subtype_mk (fun q => hMaps_gskel_inv q.2)
  have hCont_eskel_symm : Continuous ⇑e_skel.symm :=
    hCont_eskel.continuous_symm_of_equiv_compact_to_t2
  let g_skel : (Fin W₁₁.n → ℝ) → Torus3 := fun w =>
    if hw : w ∈ X_skel then (e_skel.symm ⟨w, hw⟩).1 else 0

  have hCont_gskel : ContinuousOn g_skel X_skel := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : X_skel.domRestrict g_skel = fun w : ↥X_skel => (e_skel.symm w).1 := by
      funext ⟨w, hw⟩; dsimp [g_skel]; exact dif_pos hw
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_eskel_symm

  have hMaps_gskel : Set.MapsTo g_skel X_skel P_ext := by
    intro w hw; dsimp [g_skel]; rw [dif_pos hw]; exact (e_skel.symm ⟨w, hw⟩).2

  have hLeft_gskel : ∀ w ∈ X_skel, g_skel_inv (g_skel w) = w := by
    intro w hw; dsimp [g_skel]; rw [dif_pos hw]
    exact Subtype.ext_iff.mp (e_skel.apply_symm_apply ⟨w, hw⟩)

  have hRight_gskel : ∀ q ∈ P_ext, g_skel (g_skel_inv q) = q := by
    intro q hq
    have hw : g_skel_inv q ∈ X_skel := hMaps_gskel_inv hq
    dsimp [g_skel]; rw [dif_pos hw]
    exact congrArg Subtype.val (e_skel.symm_apply_apply ⟨q, hq⟩)

  have hImg_Sbdry3 :
      g_skel '' (ι₃_m '' S_bdry₃) =
        torus3Proj '' (closedCube3 (1 / 8) \ openCube3 (1 / 8)) := by
    let K_lat : Set R3 := {x : R3 | max (|x 0|) (|x 1|) = 1 / 8 ∧ |x 2| ≤ 1 / 8}
    let K_lids : Set R3 := {x : R3 | |x 0| ≤ 1 / 8 ∧ |x 1| ≤ 1 / 8 ∧ |x 2| = 1 / 8}
    have hBdry18_split : closedCube3 (1 / 8) \ openCube3 (1 / 8) = K_lat ∪ K_lids := by
      ext x
      constructor
      · rintro ⟨hx_cl, hx_not_op⟩
        have h0 := hx_cl 0; have h1 := hx_cl 1; have h2 := hx_cl 2
        have hm_le : max (|x 0|) (|x 1|) ≤ 1 / 8 := max_le h0 h1
        rcases lt_or_eq_of_le hm_le with hm_lt | hm_eq
        · right
          refine ⟨h0, h1, ?_⟩
          rcases lt_or_eq_of_le h2 with h2_lt | h2_eq
          · exfalso; refine hx_not_op ?_
            intro i; fin_cases i
            · exact lt_of_le_of_lt (le_max_left _ _) hm_lt
            · exact lt_of_le_of_lt (le_max_right _ _) hm_lt
            · exact h2_lt
          · exact h2_eq
        · exact Or.inl ⟨hm_eq, h2⟩
      · rintro (⟨hm, h2⟩ | ⟨h0, h1, h2⟩)
        · refine ⟨?_, ?_⟩
          · intro i; fin_cases i
            · exact le_trans (le_max_left _ _) (le_of_eq hm)
            · exact le_trans (le_max_right _ _) (le_of_eq hm)
            · exact h2
          · intro ho
            have hm_lt : max (|x 0|) (|x 1|) < 1 / 8 := max_lt (ho 0) (ho 1)
            linarith
        · refine ⟨?_, ?_⟩
          · refine hFin3 ?_ ?_ ?_ <;> linarith
          · intro ho; have h2_lt := ho 2; linarith

    have hImg_lids :
        g_skel_inv '' (torus3Proj '' K_lids) =
          ι₂_ext '' (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| = 1 / 2}) := by
      ext w
      constructor
      · rintro ⟨_, ⟨x, ⟨hx0, hx1, hx2⟩, rfl⟩, rfl⟩
        have hx_half : x ∈ closedCube3 (1 / 2) := by
          refine hFin3 ?_ ?_ ?_ <;> linarith
        have hx_BP3 : x ∈ B_P3_neg ∪ B_P3_pos :=
          (Set.ext_iff.mp hBP3_union x).mpr ⟨hx_half, hx0, hx1, le_of_eq hx2.symm⟩
        have hq3 : torus3Proj x ∈ wtCutP3 :=
          ⟨x, ⟨hx_half, hx0, hx1, le_of_eq hx2.symm⟩, rfl⟩
        rw [hg_eq_P3 hq3, hgP3_apply x hx_BP3]
        exact Set.mem_image_of_mem ι₂_ext
          ⟨wtP3MapU σ₀ σ₂ x, ⟨(hwtP3_mem x hx_BP3).1, hwtP3_lid x hx2⟩, rfl⟩
      · rintro ⟨_, ⟨u, ⟨hu1, hu2⟩, rfl⟩, rfl⟩
        obtain ⟨x, hx_BP3, hux⟩ := hwtP3_surj u hu1 (le_of_eq hu2)
        have hx_p := (Set.ext_iff.mp hBP3_union x).mp hx_BP3
        rcases hx_p with ⟨hx_half, hx0, hx1, hx2_ge⟩
        have hx2_eq : |x 2| = 1 / 8 := by
          have hu2' : |(wtP3MapU σ₀ σ₂ x) 2| = 1 / 2 := by rw [hux]; exact hu2
          dsimp [wtP3MapU, BraidClosure.mkR3] at hu2'
          rw [abs_mul, hσ₂_abs, one_mul] at hu2'
          rcases abs_le.mp (hx_half 2) with ⟨h2lo, h2hi⟩
          by_cases hle : x 2 ≤ 0
          · simp only [hle, ↓reduceIte] at hu2'
            have hnn : 0 ≤ x 2 + 1 / 2 := by linarith
            rw [abs_mul, abs_of_neg (by norm_num : (-(4 / 3 : ℝ)) < 0), abs_of_nonneg hnn] at hu2'
            have hx2_val : x 2 = -(1 / 8 : ℝ) := by linarith
            rw [hx2_val]; norm_num
          · simp only [hle, ↓reduceIte] at hu2'; push_neg at hle
            have hnn : 0 ≤ 1 / 2 - x 2 := by linarith
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3), abs_of_nonneg hnn] at hu2'
            have hx2_val : x 2 = 1 / 8 := by linarith
            rw [hx2_val]; norm_num
        have hq3 : torus3Proj x ∈ wtCutP3 := ⟨x, ⟨hx_half, hx0, hx1, hx2_ge⟩, rfl⟩
        refine ⟨torus3Proj x, ⟨x, ⟨hx0, hx1, hx2_eq⟩, rfl⟩, ?_⟩
        rw [hg_eq_P3 hq3, hgP3_apply x hx_BP3, hux]

    have hTmer_sub_Rcol : wtCutTmerModel ⊆ wtCutRcol := by
      rintro _ ⟨x, ⟨hx, hm⟩, rfl⟩
      exact ⟨x, ⟨hx, le_of_eq hm.symm, le_trans (le_of_eq hm) (by norm_num)⟩, rfl⟩

    have hΨ_lat_compl :
        Ψ_col_inv '' (torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧
            max (|x 0|) (|x 1|) = 1 / 8 ∧ 1 / 8 < |x 2|}) =
          e_rim '' {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2} := by
      ext p
      constructor
      · rintro ⟨_, ⟨x, ⟨hx_half, hm_eq, hx2_gt⟩, rfl⟩, rfl⟩
        rw [hΨcol_inner_eq x hx_half hm_eq (le_of_lt hx2_gt)]
        refine ⟨wtP3MapU σ₀ σ₂ x, ⟨?_, ?_⟩, rfl⟩
        · rw [hMaxScale x, hm_eq]; norm_num
        · dsimp [wtP3MapU, BraidClosure.mkR3]
          rw [abs_mul, hσ₂_abs, one_mul]
          rcases abs_le.mp (hx_half 2) with ⟨h2lo, h2hi⟩
          by_cases hle : x 2 ≤ 0
          · have hx2_lt : x 2 < -(1 / 8 : ℝ) := by
              rcases lt_abs.mp hx2_gt with hpos | hneg <;> linarith
            simp only [hle, ↓reduceIte]; rw [abs_lt]; constructor <;> linarith
          · push_neg at hle
            have hx2_gt' : 1 / 8 < x 2 := by
              rcases lt_abs.mp hx2_gt with hpos | hneg <;> linarith
            simp only [not_le.mpr hle, ↓reduceIte]; rw [abs_lt]; constructor <;> linarith
      · rintro ⟨u, ⟨hu_rim, hu2_lt⟩, rfl⟩
        have hu1 : u ∈ closedCube3 1 := hu_in_cube1 u hu_rim (le_of_lt hu2_lt)
        obtain ⟨x, hx_BP3, hux⟩ := hwtP3_surj u hu1 (le_of_lt hu2_lt)
        rcases (Set.ext_iff.mp hBP3_union x).mp hx_BP3 with ⟨hx_half, hx0, hx1, hx2_ge⟩
        have hm_eq : max (|x 0|) (|x 1|) = 1 / 8 := by
          have hr : max (|(wtP3MapU σ₀ σ₂ x) 0|) (|(wtP3MapU σ₀ σ₂ x) 1|) = 1 := by
            rw [hux]; exact hu_rim
          rw [hMaxScale x] at hr
          linarith
        have hx2_gt : 1 / 8 < |x 2| := by
          rcases lt_or_eq_of_le hx2_ge with hgt | heq
          · exact hgt
          · exfalso
            have hu2_half : |(wtP3MapU σ₀ σ₂ x) 2| = 1 / 2 := hwtP3_lid x heq.symm
            rw [hux] at hu2_half
            linarith
        refine ⟨torus3Proj x, ⟨x, ⟨hx_half, hm_eq, hx2_gt⟩, rfl⟩, ?_⟩
        rw [hΨcol_inner_eq x hx_half hm_eq hx2_ge, hux]

    have hΨ_lat :
        Ψ_col_inv '' (torus3Proj '' K_lat) =
          wtCutTmerModel \ (e_rim '' {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2}) := by
      rw [← hΨ_lat_compl]
      ext p
      constructor
      · rintro ⟨q, ⟨x, ⟨hm_x, hx2_le⟩, rfl⟩, rfl⟩
        have hx_half : x ∈ closedCube3 (1 / 2) := by
          refine hFin3 ?_ ?_ ?_
          · exact le_trans (le_max_left _ _) (le_trans (le_of_eq hm_x) (by norm_num))
          · exact le_trans (le_max_right _ _) (le_trans (le_of_eq hm_x) (by norm_num))
          · linarith
        have hq_Tmer : torus3Proj x ∈ wtCutTmerModel := ⟨x, ⟨hx_half, hm_x⟩, rfl⟩
        refine ⟨hMaps_Ψcol_inv_Tmer hq_Tmer, ?_⟩
        rintro ⟨q', ⟨y, ⟨hy_half, hm_y, hy2_gt⟩, rfl⟩, hEq_p⟩
        have hq'_Tmer : torus3Proj y ∈ wtCutTmerModel := ⟨y, ⟨hy_half, hm_y⟩, rfl⟩
        have hxy_proj : torus3Proj y = torus3Proj x := by
          calc torus3Proj y = Ψ_col (Ψ_col_inv (torus3Proj y)) :=
                (hRight_Ψcol _ (hTmer_sub_Rcol hq'_Tmer)).symm
            _ = Ψ_col (Ψ_col_inv (torus3Proj x)) := congrArg Ψ_col hEq_p
            _ = torus3Proj x := hRight_Ψcol _ (hTmer_sub_Rcol hq_Tmer)
        have h2 := (hAbsEq hy_half hx_half hxy_proj 2).1
        linarith
      · rintro ⟨hp_Tmer, hpn⟩
        let q := Ψ_col p
        have hq_Tmer : q ∈ wtCutTmerModel := hMaps_Ψcol_Tmer hp_Tmer
        have hp_eq : Ψ_col_inv q = p := hLeft_Ψcol p (hTmer_sub_Rcol hp_Tmer)
        rcases hq_Tmer with ⟨x, ⟨hx_half, hm_x⟩, hqx⟩
        rcases le_or_gt (|x 2|) (1 / 8) with hx2_le | hx2_gt
        · exact ⟨q, ⟨x, ⟨hm_x, hx2_le⟩, hqx⟩, hp_eq⟩
        · exfalso
          exact hpn ⟨q, ⟨x, ⟨hx_half, hm_x, hx2_gt⟩, hqx⟩, hp_eq⟩

    have hImg_lat :
        g_skel_inv '' (torus3Proj '' K_lat) =
          ι₂_ext '' (T_mer \ (E_Δ '' {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2})) := by
      have hg_on_lat : ∀ q ∈ torus3Proj '' K_lat, g_skel_inv q = g₂_skel_inv (Ψ_col_inv q) := by
        rintro _ ⟨x, ⟨hm_x, hx2_le⟩, rfl⟩
        have hx_half : x ∈ closedCube3 (1 / 2) := by
          refine hFin3 ?_ ?_ ?_
          · exact le_trans (le_max_left _ _) (le_trans (le_of_eq hm_x) (by norm_num))
          · exact le_trans (le_max_right _ _) (le_trans (le_of_eq hm_x) (by norm_num))
          · linarith
        have hq_Rcol : torus3Proj x ∈ wtCutRcol :=
          hTmer_sub_Rcol ⟨x, ⟨hx_half, hm_x⟩, rfl⟩
        have hq_P12 : torus3Proj x ∈ wtCutP12 := by rw [hP12_union]; exact Or.inr hq_Rcol
        rw [hg_eq_P12 hq_P12]
        dsimp [g_P12_inv, Θ_P12_inv]
        simp only [hq_Rcol, ↓reduceIte]
      have hImg_eq : g_skel_inv '' (torus3Proj '' K_lat) =
          g₂_skel_inv '' (Ψ_col_inv '' (torus3Proj '' K_lat)) := by
        ext w
        simp only [Set.mem_image]
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨Ψ_col_inv q, ⟨q, hq, rfl⟩, (hg_on_lat q hq).symm⟩
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          exact ⟨q, hq, hg_on_lat q hq⟩
      rw [hImg_eq, hΨ_lat]
      have hT_sub_carr : T_mer ⊆ M₂_ext.carrier := by
        intro z hz
        have hzb : z ∈ M₂_ext.bdryCarrier := by rw [hBdry_M2ext]; exact Or.inl hz
        rcases hzb with ⟨f, hf_bdry, hzf⟩
        have hlen_pos : 0 < (M₂_ext.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
          rw [hf_bdry.2]; decide
        obtain ⟨t, ht_filt⟩ := List.exists_mem_of_length_pos hlen_pos
        rcases List.mem_filter.mp ht_filt with ⟨ht_mem, hf_sub⟩
        have hf_sub' : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub
        refine ⟨t, ht_mem, hzf.1, hzf.2.1, fun i hi => hzf.2.2 i (fun hif => hi (hf_sub' hif))⟩
      ext w
      constructor
      · rintro ⟨p, ⟨hp_Tmer, hpn_erim⟩, rfl⟩
        rw [← hImg_Tmer] at hp_Tmer
        rcases hp_Tmer with ⟨w₀, ⟨z, hz_Tmer, rfl⟩, rfl⟩
        have hw₀_X2 : ι₂_ext z ∈ X₂ := by
          have hmem : ι₂_ext z ∈ X₂ ∩ (ι₂_ext '' M₂_ext.carrier) := by
            rw [hInter_X2_M2ext]; exact Set.mem_image_of_mem ι₂_ext hz_Tmer
          exact hmem.1
        rw [hLeft_g2 (ι₂_ext z) hw₀_X2]
        refine ⟨z, ⟨hz_Tmer, ?_⟩, rfl⟩
        rintro ⟨u, ⟨hu_rim, hu2_lt⟩, hEu⟩
        apply hpn_erim
        refine ⟨u, ⟨hu_rim, hu2_lt⟩, ?_⟩
        dsimp [e_rim]; rw [hEu]
      · rintro ⟨z, ⟨hz_Tmer, hzn_E⟩, rfl⟩
        have hw_X2 : ι₂_ext z ∈ X₂ := by
          have hmem : ι₂_ext z ∈ X₂ ∩ (ι₂_ext '' M₂_ext.carrier) := by
            rw [hInter_X2_M2ext]; exact Set.mem_image_of_mem ι₂_ext hz_Tmer
          exact hmem.1
        refine ⟨g₂_skel (ι₂_ext z), ⟨?_, ?_⟩, hLeft_g2 (ι₂_ext z) hw_X2⟩
        · rw [← hImg_Tmer]
          exact Set.mem_image_of_mem g₂_skel (Set.mem_image_of_mem ι₂_ext hz_Tmer)
        · rintro ⟨u, ⟨hu_rim, hu2_lt⟩, hEq_g⟩
          apply hzn_E
          have hu1 : u ∈ closedCube3 1 := hu_in_cube1 u hu_rim (le_of_lt hu2_lt)
          have hEu_Tmer : E_Δ u ∈ T_mer := hEΔ_rim_Tmer u hu1 hu_rim
          have hEu_X2 : ι₂_ext (E_Δ u) ∈ X₂ := by
            have hmem : ι₂_ext (E_Δ u) ∈ X₂ ∩ (ι₂_ext '' M₂_ext.carrier) := by
              rw [hInter_X2_M2ext]; exact Set.mem_image_of_mem ι₂_ext hEu_Tmer
            exact hmem.1
          have hι_eq : ι₂_ext (E_Δ u) = ι₂_ext z := by
            calc ι₂_ext (E_Δ u) = g₂_skel_inv (g₂_skel (ι₂_ext (E_Δ u))) :=
                  (hLeft_g2 _ hEu_X2).symm
              _ = g₂_skel_inv (g₂_skel (ι₂_ext z)) := congrArg g₂_skel_inv hEq_g
              _ = ι₂_ext z := hLeft_g2 _ hw_X2
          exact ⟨u, ⟨hu_rim, hu2_lt⟩,
            hInj_ι2ext (hT_sub_carr hEu_Tmer) (hT_sub_carr hz_Tmer) hι_eq⟩

    have hInv_bdry :
        g_skel_inv '' (torus3Proj '' (closedCube3 (1 / 8) \ openCube3 (1 / 8))) =
          ι₃_m '' S_bdry₃ := by
      rw [hBdry18_split, Set.image_union, Set.image_union, hImg_lat, hImg_lids,
          ← hImg_Sbdry3_split]

    have hBdry18_sub_Pext :
        torus3Proj '' (closedCube3 (1 / 8) \ openCube3 (1 / 8)) ⊆ P_ext := by
      rintro _ ⟨x, ⟨hx_cl, hx_not_op⟩, rfl⟩
      refine ⟨Set.mem_univ _, ?_⟩
      rintro ⟨y, hy_op, hEq⟩
      apply hx_not_op
      have hx_half : x ∈ closedCube3 (1 / 2) := fun i => le_trans (hx_cl i) (by norm_num)
      have hy_half : y ∈ closedCube3 (1 / 2) :=
        fun i => le_trans (le_of_lt (hy_op i)) (by norm_num)
      intro i
      rw [(hAbsEq hx_half hy_half hEq.symm i).1]
      exact hy_op i

    rw [← hInv_bdry, ← Set.image_comp]
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa [Function.comp_apply, hRight_gskel p (hBdry18_sub_Pext hp)] using hp
    · intro hq
      exact ⟨q, hq, hRight_gskel q (hBdry18_sub_Pext hq)⟩

  
  have hCont_ι3 : Continuous ι₃_m := ι₃_m.continuous_of_finiteDimensional
  have hComp_M3 : IsCompact M₃.carrier := by
    have hComp_simp : ∀ s : Finset (Fin M₃.n), IsCompact (zhSimplexCarrier M₃.n s) := by
      intro s
      let K_box : Set (Fin M₃.n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
      have hComp_box : IsCompact K_box := isCompact_univ_pi (fun _ => isCompact_Icc)
      have hCl_simp : IsClosed (zhSimplexCarrier M₃.n s) := by
        have hEq : zhSimplexCarrier M₃.n s =
            (⋂ i : Fin M₃.n, {w : Fin M₃.n → ℝ | 0 ≤ w i}) ∩
            {w : Fin M₃.n → ℝ | (∑ i : Fin M₃.n, w i) = 1} ∩
            (⋂ i : Fin M₃.n, {w : Fin M₃.n → ℝ | i ∉ s → w i = 0}) := by
          ext w
          simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
          tauto
        rw [hEq]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finset_sum Finset.univ fun i _ => continuous_apply i)
            continuous_const)).inter
          (isClosed_iInter fun i => ?_)
        by_cases hi : i ∈ s
        · have hUniv : {w : Fin M₃.n → ℝ | i ∉ s → w i = 0} = Set.univ := by
            ext w; simp [hi]
          rw [hUniv]
          exact isClosed_univ
        · have hZero : {w : Fin M₃.n → ℝ | i ∉ s → w i = 0} = {w : Fin M₃.n → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hZero]
          exact isClosed_eq (continuous_apply i) continuous_const
      refine IsCompact.of_isClosed_subset hComp_box hCl_simp ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      rw [← hw.2.1]
      exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    have hEq_carr : M₃.carrier =
        ⋃ t ∈ M₃.tets.toFinset, zhSimplexCarrier M₃.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq_carr]
    exact M₃.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp (zhTetFinset t))

  have hComp_stdTet : IsCompact stdTetSet3 := by
    have hCompCube1 : IsCompact (closedCube3 1) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2)
        (hClosedCube 1) ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ (1 : ℝ) ^ 2 := by
        intro i; have hi := hx i; have h0 := abs_nonneg (x i); nlinarith
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
      have hnn := norm_nonneg x
      nlinarith
    have hCl_tet : IsClosed stdTetSet3 := by
      unfold stdTetSet3
      exact (isClosed_le continuous_const (hCont_coord 0)).inter
        ((isClosed_le continuous_const (hCont_coord 1)).inter
          ((isClosed_le continuous_const (hCont_coord 2)).inter
            (isClosed_le (((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2))
              continuous_const)))
    refine IsCompact.of_isClosed_subset hCompCube1 hCl_tet ?_
    rintro u ⟨hu0, hu1, hu2, hus⟩
    refine hFin3 ?_ ?_ ?_
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hConv_stdTet : Convex ℝ stdTetSet3 := by
    rintro x ⟨hx0, hx1, hx2, hxs⟩ y ⟨hy0, hy1, hy2, hys⟩ a b ha hb hab
    simp only [stdTetSet3, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
    calc (a * x 0 + b * y 0) + (a * x 1 + b * y 1) + (a * x 2 + b * y 2)
        = a * (x 0 + x 1 + x 2) + b * (y 0 + y 1 + y 2) := by ring
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hxs ha) (mul_le_mul_of_nonneg_left hys hb)
      _ = 1 := by linarith

  let hom14 : R3 → R3 := fun v => (1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • v
  have hCont_hom14 : Continuous hom14 :=
    continuous_const.add ((continuous_const : Continuous (fun _ : R3 => (1 / 4 : ℝ))).smul continuous_id)
  have hEq_hom14 : wtClosedHomTet (1 / 4) = hom14 '' stdTetSet3 := by
    ext u
    simp only [wtClosedHomTet, hom14, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩

  have hCont_tetEmb : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
    have hEq_emb : zhStdTetEmbed W₁₁.n t₀ = fun u : R3 =>
        (1 - u 0 - u 1 - u 2) • Pi.single t₀.1 (1 : ℝ) +
        u 0 • Pi.single t₀.2.1 (1 : ℝ) +
        u 1 • Pi.single t₀.2.2.1 (1 : ℝ) +
        u 2 • Pi.single t₀.2.2.2 (1 : ℝ) := by
      funext u
      simp [zhStdTetEmbed, zhTetBaryComb]
    rw [hEq_emb]
    exact (((((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub
      (hCont_coord 2)).smul continuous_const).add
      ((hCont_coord 0).smul continuous_const)).add
      ((hCont_coord 1).smul continuous_const) |>.add
      ((hCont_coord 2).smul continuous_const)

  have hComp_B3 : IsCompact B₃ := by
    refine (hComp_M3.image hCont_ι3).union ?_
    rw [hEq_hom14]
    exact (hComp_stdTet.image hCont_hom14).image hCont_tetEmb

  have hPre_B3 : IsPreconnected B₃ := by
    have hPre_left : IsPreconnected (ι₃_m '' M₃.carrier) :=
      hPre_M3.image ι₃_m hCont_ι3.continuousOn
    have hPre_right : IsPreconnected (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4)) := by
      rw [hEq_hom14]
      exact (hConv_stdTet.isPreconnected.image hom14 hCont_hom14.continuousOn).image
        (zhStdTetEmbed W₁₁.n t₀) hCont_tetEmb.continuousOn
    let w₀ : Fin W₁₁.n → ℝ := zhStdTetEmbed W₁₁.n t₀ (wtInnerTetVert 0)
    have hw₀_right : w₀ ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4) := by
      refine Set.mem_image_of_mem _ ⟨BraidClosure.mkR3 0 0 0, ?_, ?_⟩
      · simp [stdTetSet3, BraidClosure.mkR3]
      · change (3 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • BraidClosure.mkR3 0 0 0 =
            (1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • BraidClosure.mkR3 0 0 0
        norm_num
    have hw₀_left : w₀ ∈ ι₃_m '' M₃.carrier := by
      have hw₀_hull : w₀ ∈ zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
          {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} :=
        Set.mem_image_of_mem _ (subset_convexHull ℝ _ (Or.inl rfl))
      rw [← hf_minus_img] at hw₀_hull
      rcases hw₀_hull with ⟨z, hz_f, hzw₀⟩
      have hlen_pos : 0 < (M₃.tets.filter (fun t => decide (f_minus ⊆ zhTetFinset t))).length := by
        rw [hf_minus_bdry.2]; decide
      obtain ⟨t, ht_filt⟩ := List.exists_mem_of_length_pos hlen_pos
      rcases List.mem_filter.mp ht_filt with ⟨ht_mem, hf_sub⟩
      have hf_sub' : f_minus ⊆ zhTetFinset t := of_decide_eq_true hf_sub
      refine ⟨z, ⟨t, ht_mem, hz_f.1, hz_f.2.1, fun i hi => hz_f.2.2 i (fun hif => hi (hf_sub' hif))⟩,
        hzw₀⟩
    exact hPre_left.union w₀ hw₀_left hw₀_right hPre_right

  obtain ⟨Φ_til_B3, hCont_Φtil, hΦtil_proj⟩ :=
    punctured_torus_complement_schoenflies_ball_lift
      W₁₁.n W₁₁.carrier X_skel B₃ (ι₃_m '' S_bdry₃)
      g_skel g_skel_inv Φ₁₁' Φ₁₁'_inv
      hComp_Xskel hComp_B3 hPre_B3 hUnion_B3 hInter_XskelB3
      hCont_gskel hCont_gskel_inv hMaps_gskel hMaps_gskel_inv
      hLeft_gskel hRight_gskel hImg_Sbdry3
      hCont_Φ11' hCont_Φ11'inv hMaps_Φ11'inv hLeft_Φ11' hRight_Φ11'
      hBrown

  
  have hSelectFace :
      ∃ (f_plus : Finset (Fin M₃.n)) (U₀ U₁ U₂ : R3) (A_u : R3 →ᵃ[ℝ] (Fin M₃.n → ℝ)),
        M₃.isBdryFace f_plus ∧
        zhSimplexCarrier M₃.n f_plus ⊆ S_bdry₃ ∧
        (∀ k : Fin 3,
          let U := ![U₀, U₁, U₂] k
          |U 0| < 1 ∧ |U 1| < 1 ∧ U 2 = -σ₂ / 2) ∧
        det2D (U₁ 0 - U₀ 0, U₁ 1 - U₀ 1) (U₂ 0 - U₀ 0, U₂ 1 - U₀ 1) ≠ 0 ∧
        ι₃_m '' zhSimplexCarrier M₃.n f_plus =
          (ι₂_ext ∘ E_Δ) '' convexHull ℝ {U₀, U₁, U₂} ∧
        (∀ u ∈ convexHull ℝ {U₀, U₁, U₂},
          A_u u ∈ zhSimplexCarrier M₃.n f_plus ∧
          ι₃_m (A_u u) = ι₂_ext (E_Δ u)) := by
    rcases hσ₂ with rfl | rfl
    · obtain ⟨A_fn, hA_fn⟩ := hA_fn_ex
      refine ⟨f_plus_neg, U_neg₀, U_neg₁, U_neg₂, A_fn,
        hf_pn_bdry, hf_pn_sub, ?_, hU_neg_det, hf_pn_img, hA_fn⟩
      intro k; simpa [neg_div] using hU_neg_mem k
    · obtain ⟨A_fp, hA_fp⟩ := hA_fp_ex
      refine ⟨f_plus_pos, U_pos₀, U_pos₁, U_pos₂, A_fp,
        hf_pp_bdry, hf_pp_sub, ?_, hU_pos_det, hf_pp_img, hA_fp⟩
      intro k
      have hk := hU_pos_mem k
      simpa [show -(-1 : ℝ) / 2 = (1 / 2 : ℝ) by norm_num] using hk

  obtain ⟨f_plus, U₀, U₁, U₂, A_u,
      hf_plus_bdry, hf_plus_sub, hU_mem, hU_det, hf_plus_img_U, hA_u⟩ := hSelectFace

  let L_to_U_lin : R3 →ₗ[ℝ] R3 :=
    { toFun := fun x => BraidClosure.mkR3 (σ₀ * (8 * x 0)) (8 * x 1) 0
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply] <;> ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply] <;> ring }
  let L_to_U : R3 →ᵃ[ℝ] R3 :=
    L_to_U_lin.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 0 0 (-σ₂ / 2))

  have hL_to_U_apply : ∀ x : R3,
      L_to_U x = BraidClosure.mkR3 (σ₀ * (8 * x 0)) (8 * x 1) (-σ₂ / 2) := by
    intro x
    ext i; fin_cases i <;> simp [L_to_U, L_to_U_lin, BraidClosure.mkR3]

  let P₀ : R3 := BraidClosure.mkR3 (σ₀ * U₀ 0 / 8) (U₀ 1 / 8) (-(1 / 8 : ℝ))
  let P₁_pt : R3 := BraidClosure.mkR3 (σ₀ * U₁ 0 / 8) (U₁ 1 / 8) (-(1 / 8 : ℝ))
  let P₂ : R3 := BraidClosure.mkR3 (σ₀ * U₂ 0 / 8) (U₂ 1 / 8) (-(1 / 8 : ℝ))

  have hLP_eq : L_to_U P₀ = U₀ ∧ L_to_U P₁_pt = U₁ ∧ L_to_U P₂ = U₂ := by
    have h0 := hU_mem 0; have h1 := hU_mem 1; have h2 := hU_mem 2
    dsimp at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [hL_to_U_apply, P₀, BraidClosure.mkR3]
      · calc σ₀ * (8 * (σ₀ * U₀ 0 / 8)) = (σ₀ * σ₀) * U₀ 0 := by ring
          _ = U₀ 0 := by rw [hσ₀_sq, one_mul]
      · ring
      · exact h0.2.2.symm
    · ext i; fin_cases i <;> simp [hL_to_U_apply, P₁_pt, BraidClosure.mkR3]
      · calc σ₀ * (8 * (σ₀ * U₁ 0 / 8)) = (σ₀ * σ₀) * U₁ 0 := by ring
          _ = U₁ 0 := by rw [hσ₀_sq, one_mul]
      · ring
      · exact h1.2.2.symm
    · ext i; fin_cases i <;> simp [hL_to_U_apply, P₂, BraidClosure.mkR3]
      · calc σ₀ * (8 * (σ₀ * U₂ 0 / 8)) = (σ₀ * σ₀) * U₂ 0 := by ring
          _ = U₂ 0 := by rw [hσ₀_sq, one_mul]
      · ring
      · exact h2.2.2.symm

  have hP_base : P₀ ∈ wtBaseFace3 ∧ P₁_pt ∈ wtBaseFace3 ∧ P₂ ∈ wtBaseFace3 := by
    have h0 := hU_mem 0; have h1 := hU_mem 1; have h2 := hU_mem 2
    dsimp at h0 h1 h2
    have hmk : ∀ U : R3, |U 0| < 1 → |U 1| < 1 →
        BraidClosure.mkR3 (σ₀ * U 0 / 8) (U 1 / 8) (-(1 / 8 : ℝ)) ∈ wtBaseFace3 := by
      intro U hu0 hu1
      refine ⟨?_, ?_, ?_⟩
      · rw [hmk0, abs_div, abs_mul, hσ₀_abs, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith
      · rw [hmk1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith
      · rw [hmk2]
    exact ⟨hmk U₀ h0.1 h0.2.1, hmk U₁ h1.1 h1.2.1, hmk U₂ h2.1 h2.2.1⟩

  let areaP : ℝ :=
    (P₁_pt 0 - P₀ 0) * (P₂ 1 - P₀ 1) - (P₁_pt 1 - P₀ 1) * (P₂ 0 - P₀ 0)
  have hAreaP_ne : areaP ≠ 0 := by
    have hEqArea : areaP =
        (σ₀ / 64) * det2D (U₁ 0 - U₀ 0, U₁ 1 - U₀ 1) (U₂ 0 - U₀ 0, U₂ 1 - U₀ 1) := by
      dsimp [areaP, det2D, P₀, P₁_pt, P₂, BraidClosure.mkR3]
      ring
    rw [hEqArea]
    exact mul_ne_zero (div_ne_zero hσ₀_ne (by norm_num)) hU_det

  let B₀ : R3 := P₀
  let B₁ : R3 := if 0 < areaP then P₁_pt else P₂
  let B₂ : R3 := if 0 < areaP then P₂ else P₁_pt

  have hNonColl_B : wtNonCollinearBase B₀ B₁ B₂ := by
    dsimp [B₀, B₁, B₂]
    by_cases hpos : 0 < areaP
    · simp only [hpos, ↓reduceIte]
      exact ⟨hP_base.1, hP_base.2.1, hP_base.2.2, hpos⟩
    · simp only [hpos, ↓reduceIte]
      refine ⟨hP_base.1, hP_base.2.2, hP_base.2.1, ?_⟩
      have hlt : areaP < 0 := lt_of_le_of_ne (not_lt.mp hpos) hAreaP_ne
      dsimp [areaP] at hlt
      linarith

  have hSetEq_BP : ({B₀, B₁, B₂} : Set R3) = {P₀, P₁_pt, P₂} := by
    dsimp [B₀, B₁, B₂]
    by_cases hpos : 0 < areaP
    · simp only [hpos, ↓reduceIte]
    · simp only [hpos, ↓reduceIte]
      rw [Set.pair_comm P₂ P₁_pt]

  have hConvBase : Convex ℝ wtBaseFace3 := by
    intro x hx y hy a b ha hb hab
    rcases abs_lt.mp hx.1 with ⟨hx0a, hx0b⟩
    rcases abs_lt.mp hy.1 with ⟨hy0a, hy0b⟩
    rcases abs_lt.mp hx.2.1 with ⟨hx1a, hx1b⟩
    rcases abs_lt.mp hy.2.1 with ⟨hy1a, hy1b⟩
    have hx2 := hx.2.2; have hy2 := hy.2.2
    have hStrictLo : ∀ {u v : ℝ}, -(1 / 8 : ℝ) < u → -(1 / 8 : ℝ) < v → -(1 / 8 : ℝ) < a * u + b * v := by
      intro u v hu hv
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hv
      · have h1 := mul_lt_mul_of_pos_left hu ha_pos
        have h2 := mul_le_mul_of_nonneg_left (le_of_lt hv) hb
        linarith
    have hStrictHi : ∀ {u v : ℝ}, u < 1 / 8 → v < 1 / 8 → a * u + b * v < 1 / 8 := by
      intro u v hu hv
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hv
      · have h1 := mul_lt_mul_of_pos_left hu ha_pos
        have h2 := mul_le_mul_of_nonneg_left (le_of_lt hv) hb
        linarith
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact abs_lt.mpr ⟨hStrictLo hx0a hy0a, hStrictHi hx0b hy0b⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact abs_lt.mpr ⟨hStrictLo hx1a hy1a, hStrictHi hx1b hy1b⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx2, hy2]
      linarith

  have hHull_sub_base : convexHull ℝ {B₀, B₁, B₂} ⊆ wtBaseFace3 := by
    refine convexHull_min ?_ hConvBase
    rintro x (rfl | rfl | rfl)
    · exact hNonColl_B.1
    · exact hNonColl_B.2.1
    · exact hNonColl_B.2.2.1

  have hg_on_base : ∀ x ∈ wtBaseFace3,
      g_skel_inv (torus3Proj x) = ι₂_ext (E_Δ (L_to_U x)) := by
    intro x hx
    have hx_BP3 : x ∈ B_P3_neg ∪ B_P3_pos := by
      left
      refine hFin3 ?_ ?_ ?_
      · rw [hmk0, hmk0]; exact abs_le.mp (le_of_lt hx.1)
      · rw [hmk1, hmk1]; exact abs_le.mp (le_of_lt hx.2.1)
      · rw [hmk2, hmk2, hx.2.2]; norm_num
    have hq3 : torus3Proj x ∈ wtCutP3 := by
      rw [hwtCutP3_union]
      rcases hx_BP3 with hxn | hxp
      · exact Or.inl ⟨x, hxn, rfl⟩
      · exact Or.inr ⟨x, hxp, rfl⟩
    rw [hg_eq_P3 hq3, hgP3_apply x hx_BP3]
    congr 2
    ext i
    refine @hFin3 (fun i => (wtP3MapU σ₀ σ₂ x) i = (L_to_U x) i) ?_ ?_ ?_ i
    · rw [hL_to_U_apply]; rfl
    · rw [hL_to_U_apply]; rfl
    · rw [hL_to_U_apply, hmk2]
      change σ₂ * (if x 2 ≤ 0 then -(4 / 3 : ℝ) * (x 2 + 1 / 2)
        else (4 / 3 : ℝ) * (1 / 2 - x 2)) = -σ₂ / 2
      rw [hx.2.2, if_pos (by norm_num : (-(1 / 8 : ℝ)) ≤ 0)]
      ring

  have hL_hull :
      L_to_U '' convexHull ℝ {B₀, B₁, B₂} = convexHull ℝ {U₀, U₁, U₂} := by
    rw [hSetEq_BP, AffineMap.image_convexHull]
    simp [Set.image_insert_eq, hLP_eq.1, hLP_eq.2.1, hLP_eq.2.2]

  have hf_plus_img :
      ι₃_m '' zhSimplexCarrier M₃.n f_plus =
        (g_skel_inv ∘ torus3Proj) '' convexHull ℝ {B₀, B₁, B₂} := by
    rw [hf_plus_img_U, ← hL_hull]
    ext w
    simp only [Set.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, hg_on_base x (hHull_sub_base hx)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨L_to_U x, ⟨x, hx, rfl⟩, (hg_on_base x (hHull_sub_base hx)).symm⟩

  let A_f : R3 →ᵃ[ℝ] (Fin M₃.n → ℝ) := A_u.comp L_to_U
  have hAf_props :
      ∀ x ∈ convexHull ℝ {B₀, B₁, B₂},
        A_f x ∈ zhSimplexCarrier M₃.n f_plus ∧
        ι₃_m (A_f x) = g_skel_inv (torus3Proj x) := by
    intro x hx
    have hu_mem : L_to_U x ∈ convexHull ℝ {U₀, U₁, U₂} := by
      rw [← hL_hull]; exact Set.mem_image_of_mem L_to_U hx
    obtain ⟨h1, h2⟩ := hA_u (L_to_U x) hu_mem
    exact ⟨h1, h2.trans (hg_on_base x (hHull_sub_base hx)).symm⟩

  exact ⟨M₃, ι₃_m, X_skel, S_bdry₃, B_in₃, g_skel, g_skel_inv,
    f_plus, f_minus, B₀, B₁, B₂, Φ_til_B3,
    hMan_M3, hPre_M3, hInj_ι3, hComp_Xskel, hDisj_Xskel_38, hDisj_M3_14, hUnion_B3,
    hCl_Sbdry3, hCl_Bin3, hDisj_S3Bin3, hBdry_M3, hImg_Bin3, hInter_XskelB3,
    hCont_gskel, hCont_gskel_inv, hMaps_gskel, hMaps_gskel_inv,
    hLeft_gskel, hRight_gskel, hImg_Sbdry3,
    hf_plus_bdry, hf_plus_sub, hNonColl_B, hf_plus_img, ⟨A_f, hAf_props⟩,
    hf_minus_bdry, hf_minus_sub, hf_minus_img, hAm3,
    hCont_Φtil, hΦtil_proj⟩

