import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part031
import Submission.ConwayDiagram.ZeroHandle.Part047
import Submission.ConwayDiagram.ZeroHandle.Part062

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pbtc_filtered_submanifold_and_buffer_restriction : ∀ (K N_half : ZHCombMan3)
      (Q_buf : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n))
      (t₀ : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
      (ψ_buf : R3 → (Fin K.n → ℝ))
      (φ_buf : (Fin K.n → ℝ) → R3)
      (A_t0 : R3 →ᵃ[ℝ] R3)
      (S : PBTCCombSurf2)
      (ι_S : Fin S.n → Fin K.n)
      (ι_NH : Fin N_half.n → Fin K.n)
      (ι_bdry_H : Fin S.n → Fin N_half.n)
      (keep : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → Bool),
      let Sigma_K := pbtcPushLinear ι_S '' S.carrier
      let B_buf := {w : Fin K.n → ℝ | ∃ t ∈ Q_buf, w ∈ zhSimplexCarrier K.n (zhTetFinset t)}
      IsZHOrientablePLMan3 K →
      IsPBTCValidBuffer K Q_buf t₀ ψ_buf φ_buf A_t0 →
      IsPBTCClosedOrientSurf2 S →
      Function.Injective ι_S →
      Function.Injective ι_NH →
      (∀ u : Fin S.n, ι_NH (ι_bdry_H u) = ι_S u) →
      IsZHOrientablePLMan3 N_half →
      Disjoint Sigma_K B_buf →
      (∀ t ∈ K.tets, (zhSimplexCarrier K.n (zhTetFinset t) ∩ B_buf).Nonempty → keep t = true) →
      (∀ t ∈ K.tets, keep t = true → Disjoint (zhSimplexCarrier K.n (zhTetFinset t)) K.bdryCarrier) →
      (∀ t ∈ K.tets, keep t = true →
        ∀ f_K : Finset (Fin K.n), f_K.card = 3 → f_K ⊆ zhTetFinset t →
          ¬ (zhSimplexCarrier K.n f_K ⊆ Sigma_K) →
          ∀ t' ∈ K.tets, f_K ⊆ zhTetFinset t' → keep t' = true) →
      (∀ f_K : Finset (Fin K.n), f_K.card = 3 → zhSimplexCarrier K.n f_K ⊆ Sigma_K →
        (∃ t ∈ K.tets, keep t = true ∧ f_K ⊆ zhTetFinset t) →
        (K.tets.filter (fun t' => keep t' && decide (f_K ⊆ zhTetFinset t'))).length = 1) →
      (∀ f_S ∈ S.tris,
        ∃ t ∈ K.tets, keep t = true ∧ (pbtcTriFinset f_S).image ι_S ⊆ zhTetFinset t) →
      (∀ t ∈ K.tets, keep t = true →
        ∀ v_K ∈ zhTetFinset t, v_K ∉ Set.range ι_S →
          ∀ t' ∈ K.tets, v_K ∈ zhTetFinset t' → keep t' = true) →
      (∀ t_H ∈ N_half.tets,
        pbtcMapTet ι_NH t_H ∈ K.tets ∧ keep (pbtcMapTet ι_NH t_H) = true) →
      (∀ u₀ : Fin S.n,
        (∀ t ∈ K.tets, keep t = true → ι_S u₀ ∈ zhTetFinset t →
          ∃ t_H ∈ N_half.tets, pbtcMapTet ι_NH t_H = t) ∧
        (∃ f_H : Finset (Fin N_half.n), N_half.isBdryFace f_H ∧ ι_bdry_H u₀ ∈ f_H) ∧
        N_half.closedStar (ι_bdry_H u₀) ∩ N_half.bdryCarrier =
          {z ∈ N_half.closedStar (ι_bdry_H u₀) | pbtcPushLinear ι_NH z ∈ Sigma_K}) →
      ∃ (M_ext : ZHCombMan3)
        (ι_ext : Fin M_ext.n → Fin K.n)
        (ι_bdry : Fin S.n → Fin M_ext.n),
        Function.Injective ι_ext ∧
        Function.Injective ι_bdry ∧
        (∀ u : Fin S.n, ι_ext (ι_bdry u) = ι_S u) ∧
        IsZHOrientablePLMan3 M_ext ∧
        pbtcPushLinear ι_ext '' M_ext.carrier =
          {w : Fin K.n → ℝ | ∃ t ∈ K.tets, keep t = true ∧ w ∈ zhSimplexCarrier K.n (zhTetFinset t)} ∧
        pbtcPushLinear ι_bdry '' S.carrier = M_ext.bdryCarrier ∧
        (∃ Q_ext t_ext ψ_ext φ_ext,
          Q_ext.map (pbtcMapTet ι_ext) = Q_buf ∧
          pbtcMapTet ι_ext t_ext = t₀ ∧
          IsPBTCValidBuffer M_ext Q_ext t_ext ψ_ext φ_ext A_t0) :=
by
  intro K N_half Q_buf t₀ ψ_buf φ_buf A_t0 S ι_S ι_NH ι_bdry_H keep
  dsimp only
  intro hMan_K hBuf_K hClosed_S hInj_S hInj_NH hComp_bdry_H hMan_NH
    hDisj_Sig_Buf hKeep_Buf hKeep_DisjBdry hKeep_FaceTrans hKeep_Mult1
    hSurf_Kept hKeep_VertTrans hNH_Kept hBdry_Star
  let Sigma_K : Set (Fin K.n → ℝ) := pbtcPushLinear ι_S '' S.carrier
  let B_buf : Set (Fin K.n → ℝ) :=
    {w : Fin K.n → ℝ | ∃ t ∈ Q_buf, w ∈ zhSimplexCarrier K.n (zhTetFinset t)}

  let pbtcPull : ∀ {a₀ b₀ : ℕ}, (Fin a₀ → Fin b₀) → ((Fin b₀ → ℝ) →ₗ[ℝ] (Fin a₀ → ℝ)) :=
    fun ι =>
      { toFun := fun w i => w (ι i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }

  have hSingle_nn : ∀ {a₀ : ℕ} (v i : Fin a₀),
      (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin a₀ → ℝ) i := by
    intro a₀ v i
    by_cases h : i = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

  have hSingle_sum : ∀ {a₀ : ℕ} (v : Fin a₀),
      ∑ i : Fin a₀, (Pi.single v (1 : ℝ) : Fin a₀ → ℝ) i = 1 := by
    intro a₀ v
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
    · intro hv; exact absurd (Finset.mem_univ v) hv

  have hSimp_single : ∀ {a₀ : ℕ} {s : Finset (Fin a₀)} {v : Fin a₀},
      v ∈ s → (Pi.single v (1 : ℝ) : Fin a₀ → ℝ) ∈ zhSimplexCarrier a₀ s := by
    intro a₀ s v hv
    refine ⟨hSingle_nn v, hSingle_sum v, ?_⟩
    intro i hi
    have hne : i ≠ v := fun heq => hi (heq ▸ hv)
    simp [Pi.single_eq_of_ne hne]

  have hPush_single : ∀ {a₀ b₀ : ℕ} (ι : Fin a₀ → Fin b₀) (i : Fin a₀),
      pbtcPushLinear ι (Pi.single i (1 : ℝ)) = Pi.single (ι i) (1 : ℝ) := by
    intro a₀ b₀ ι i
    change (∑ k : Fin a₀, ((Pi.single i (1 : ℝ) : Fin a₀ → ℝ) k) •
        (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ)) =
      (Pi.single (ι i) (1 : ℝ) : Fin b₀ → ℝ)
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi

  have hPush_comp : ∀ {a₀ b₀ c₀ : ℕ} (ι₂ : Fin b₀ → Fin c₀) (ι₁ : Fin a₀ → Fin b₀)
      (u : Fin a₀ → ℝ),
      pbtcPushLinear ι₂ (pbtcPushLinear ι₁ u) = pbtcPushLinear (ι₂ ∘ ι₁) u := by
    intro a₀ b₀ c₀ ι₂ ι₁ u
    change pbtcPushLinear ι₂ (∑ i : Fin a₀, u i • Pi.single (ι₁ i) (1 : ℝ)) =
      ∑ i : Fin a₀, u i • Pi.single (ι₂ (ι₁ i)) (1 : ℝ)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hPush_single]

  have hPush_apply_inj : ∀ {a₀ b₀ : ℕ} {ι : Fin a₀ → Fin b₀},
      Function.Injective ι → ∀ (u : Fin a₀ → ℝ) (i : Fin a₀),
      pbtcPushLinear ι u (ι i) = u i := by
    intro a₀ b₀ ι hι u i
    change (∑ k : Fin a₀, u k • (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ)) (ι i) = u i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hne : ι i ≠ ι k := fun heq => hki (hι heq).symm
      simp [Pi.single_eq_of_ne hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi

  have hPull_push : ∀ {a₀ b₀ : ℕ} {ι : Fin a₀ → Fin b₀},
      Function.Injective ι → ∀ (u : Fin a₀ → ℝ),
      pbtcPull ι (pbtcPushLinear ι u) = u := by
    intro a₀ b₀ ι hι u
    ext i
    exact hPush_apply_inj hι u i

  have hPush_inj : ∀ {a₀ b₀ : ℕ} {ι : Fin a₀ → Fin b₀},
      Function.Injective ι → Function.Injective (pbtcPushLinear ι) := by
    intro a₀ b₀ ι hι u₁ u₂ h
    rw [← hPull_push hι u₁, ← hPull_push hι u₂, h]

  have hPush_pull_of_mem_range : ∀ {a₀ b₀ : ℕ} {ι : Fin a₀ → Fin b₀},
      Function.Injective ι → ∀ {X : Set (Fin a₀ → ℝ)} {w : Fin b₀ → ℝ},
      w ∈ pbtcPushLinear ι '' X →
      pbtcPull ι w ∈ X ∧ pbtcPushLinear ι (pbtcPull ι w) = w := by
    rintro a₀ b₀ ι hι X _ ⟨u, hu, rfl⟩
    rw [hPull_push hι u]
    exact ⟨hu, rfl⟩

  have hPush_not_range_zero : ∀ {a₀ b₀ : ℕ} (ι : Fin a₀ → Fin b₀) (u : Fin a₀ → ℝ)
      {v : Fin b₀}, v ∉ Set.range ι → pbtcPushLinear ι u v = 0 := by
    intro a₀ b₀ ι u v hv
    change (∑ k : Fin a₀, u k • (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ)) v = 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : v ≠ ι k := fun heq => hv ⟨k, heq.symm⟩
    simp [Pi.single_eq_of_ne hne]

  have hPush_simplex_eq : ∀ {a₀ b₀ : ℕ} {ι : Fin a₀ → Fin b₀},
      Function.Injective ι → ∀ (s : Finset (Fin a₀)),
      pbtcPushLinear ι '' zhSimplexCarrier a₀ s = zhSimplexCarrier b₀ (s.image ι) := by
    intro a₀ b₀ ι hι s
    ext w
    constructor
    · rintro ⟨u, ⟨hu0, hu1, hus⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro r
        change (∑ k : Fin a₀, u k • (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ)) r ≥ 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (hu0 k) (hSingle_nn (ι k) r)
      · change ∑ r : Fin b₀,
            (∑ k : Fin a₀, u k • (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ)) r = 1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        calc ∑ k : Fin a₀, ∑ r : Fin b₀, u k * (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ) r
            = ∑ k : Fin a₀, u k * ∑ r : Fin b₀, (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ) r :=
              Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ k : Fin a₀, u k := by simp only [hSingle_sum, mul_one]
          _ = 1 := hu1
      · intro r hr
        change (∑ k : Fin a₀, u k • (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ)) r = 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hks : k ∈ s
        · have hne : r ≠ ι k := fun heq => hr (heq ▸ Finset.mem_image_of_mem ι hks)
          simp [Pi.single_eq_of_ne hne]
        · rw [hus k hks, zero_mul]
    · rintro ⟨hw0, hw1, hws⟩
      let u : Fin a₀ → ℝ := fun k => w (ι k)
      have hus : ∀ k : Fin a₀, k ∉ s → u k = 0 := by
        intro k hks
        refine hws (ι k) ?_
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨k', hk's, heq⟩
        exact hks (hι heq ▸ hk's)
      refine ⟨u, ⟨fun k => hw0 (ι k), ?_, hus⟩, ?_⟩
      · calc ∑ k : Fin a₀, u k
            = ∑ k ∈ s, w (ι k) :=
              (Finset.sum_subset (Finset.subset_univ s) fun k _ hks => hus k hks).symm
          _ = ∑ r ∈ s.image ι, w r :=
              (Finset.sum_image fun x _ y _ hxy => hι hxy).symm
          _ = ∑ r : Fin b₀, w r :=
              Finset.sum_subset (Finset.subset_univ _) fun r _ hrs => hws r hrs
          _ = 1 := hw1
      · ext r
        by_cases hr : r ∈ Set.range ι
        · rcases hr with ⟨k, rfl⟩
          exact hPush_apply_inj hι u k
        · rw [hPush_not_range_zero ι u hr]
          refine (hws r ?_).symm
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
          exact hr ⟨k, rfl⟩

  have hMapTet_finset : ∀ {a₀ b₀ : ℕ} (ι : Fin a₀ → Fin b₀)
      (t : Fin a₀ × Fin a₀ × Fin a₀ × Fin a₀),
      zhTetFinset (pbtcMapTet ι t) = (zhTetFinset t).image ι := by
    intro a₀ b₀ ι t
    ext x
    simp [zhTetFinset, pbtcMapTet]

  have hMapTet_inj : ∀ {a₀ b₀ : ℕ} {ι : Fin a₀ → Fin b₀},
      Function.Injective ι →
      Function.Injective (pbtcMapTet ι) := by
    rintro a₀ b₀ ι hι ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
    simp only [pbtcMapTet, Prod.mk.injEq] at h ⊢
    exact ⟨hι h.1, hι h.2.1, hι h.2.2.1, hι h.2.2.2⟩

  have hOriFace_map : ∀ {a₀ b₀ : ℕ} {ι : Fin a₀ → Fin b₀},
      Function.Injective ι →
      ∀ (t : Fin a₀ × Fin a₀ × Fin a₀ × Fin a₀) (a b c : Fin a₀),
      zhTetHasOrientedFace (pbtcMapTet ι t) (ι a) (ι b) (ι c) =
        zhTetHasOrientedFace t a b c := by
    intro a₀ b₀ ι hι t a b c
    unfold zhTetHasOrientedFace zhEvenCycle3 pbtcMapTet
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, hι.eq_iff]

  have hPush_stdTetEmbed : ∀ {a₀ b₀ : ℕ} (ι : Fin a₀ → Fin b₀)
      (t : Fin a₀ × Fin a₀ × Fin a₀ × Fin a₀) (u : R3),
      pbtcPushLinear ι (zhStdTetEmbed a₀ t u) = zhStdTetEmbed b₀ (pbtcMapTet ι t) u := by
    intro a₀ b₀ ι t u
    dsimp only [zhStdTetEmbed, zhTetBaryComb, pbtcMapTet]
    simp only [map_add, map_smul, hPush_single]

  have hPA_linear : ∀ {a₀ b₀ : ℕ} (L : (Fin a₀ → ℝ) →ₗ[ℝ] (Fin b₀ → ℝ))
      {X : Set R3} {ψ : R3 → (Fin a₀ → ℝ)},
      IsZHChartPAOn X ψ → IsZHChartPAOn X (fun x => L (ψ x)) := by
    rintro a₀ b₀ L X ψ ⟨hCont, cells, hPart, hAff⟩
    refine ⟨L.continuous_of_finiteDimensional.comp_continuousOn hCont, cells, hPart, ?_⟩
    intro H hH
    obtain ⟨A, hEqA⟩ := hAff H hH
    refine ⟨L.toAffineMap.comp A, fun x hx => ?_⟩
    change L (ψ x) = L (A x)
    exact congrArg L (hEqA hx)

  let T_ext : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n) :=
    K.tets.filter (fun t => keep t)

  have hKeep_Q : ∀ t_q ∈ Q_buf, t_q ∈ T_ext := by
    intro t_q ht_q
    have ht_K : t_q ∈ K.tets := hBuf_K.1 t_q ht_q
    have hw_q : (Pi.single t_q.1 (1 : ℝ) : Fin K.n → ℝ) ∈
        zhSimplexCarrier K.n (zhTetFinset t_q) :=
      hSimp_single (by simp [zhTetFinset])
    have hkt : keep t_q = true :=
      hKeep_Buf t_q ht_K ⟨Pi.single t_q.1 1, hw_q, ⟨t_q, ht_q, hw_q⟩⟩
    exact List.mem_filter.mpr ⟨ht_K, hkt⟩

  have ht₀_Text : t₀ ∈ T_ext := hKeep_Q t₀ hBuf_K.2.1

  let V_ext : Finset (Fin K.n) := T_ext.toFinset.biUnion zhTetFinset

  have hSub_Vext : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n},
      t ∈ T_ext → zhTetFinset t ⊆ V_ext := by
    intro t ht
    exact Finset.subset_biUnion_of_mem zhTetFinset (List.mem_toFinset.mpr ht)

  have ht₀1 : t₀.1 ∈ V_ext := hSub_Vext ht₀_Text (by simp [zhTetFinset])

  let e_ext : ↥V_ext ≃ Fin V_ext.card := V_ext.equivFin
  let v_def : Fin V_ext.card := e_ext ⟨t₀.1, ht₀1⟩
  let liftVert : Fin K.n → Fin V_ext.card :=
    fun v => if hv : v ∈ V_ext then e_ext ⟨v, hv⟩ else v_def
  let M_ext : ZHCombMan3 :=
    { n := V_ext.card, tets := T_ext.map (pbtcMapTet liftVert) }
  let ι_ext : Fin M_ext.n → Fin K.n := fun i => (e_ext.symm i).val

  have hInj_ext : Function.Injective ι_ext :=
    Subtype.val_injective.comp e_ext.symm.injective

  have hLift_left : ∀ i : Fin M_ext.n, liftVert (ι_ext i) = i := by
    intro i
    dsimp only [liftVert, ι_ext]
    simp only [(e_ext.symm i).2, ↓reduceDIte]
    exact e_ext.apply_symm_apply i

  have hRight_Vext : ∀ {v : Fin K.n}, v ∈ V_ext → ι_ext (liftVert v) = v := by
    intro v hv
    dsimp only [liftVert, ι_ext]
    simp only [hv, ↓reduceDIte]
    exact congrArg Subtype.val (e_ext.symm_apply_apply ⟨v, hv⟩)

  have hMapTet_left : ∀ t_M : Fin M_ext.n × Fin M_ext.n × Fin M_ext.n × Fin M_ext.n,
      pbtcMapTet liftVert (pbtcMapTet ι_ext t_M) = t_M := by
    rintro ⟨a, b, c, d⟩
    simp only [pbtcMapTet, hLift_left]

  have hMapTet_right : ∀ {t_K : Fin K.n × Fin K.n × Fin K.n × Fin K.n},
      zhTetFinset t_K ⊆ V_ext →
      pbtcMapTet ι_ext (pbtcMapTet liftVert t_K) = t_K := by
    rintro ⟨a, b, c, d⟩ hsub
    have ha : a ∈ V_ext := hsub (by simp [zhTetFinset])
    have hb : b ∈ V_ext := hsub (by simp [zhTetFinset])
    have hc : c ∈ V_ext := hsub (by simp [zhTetFinset])
    have hd : d ∈ V_ext := hsub (by simp [zhTetFinset])
    simp only [pbtcMapTet, hRight_Vext ha, hRight_Vext hb, hRight_Vext hc, hRight_Vext hd]

  have hMap_M_tets : M_ext.tets.map (pbtcMapTet ι_ext) = T_ext := by
    dsimp only [M_ext]
    rw [List.map_map]
    calc List.map (pbtcMapTet ι_ext ∘ pbtcMapTet liftVert) T_ext
        = List.map id T_ext :=
          List.map_congr_left fun t_K ht_K => hMapTet_right (hSub_Vext ht_K)
      _ = T_ext := by simp

  have hMem_M_iff : ∀ t_M : Fin M_ext.n × Fin M_ext.n × Fin M_ext.n × Fin M_ext.n,
      t_M ∈ M_ext.tets ↔ pbtcMapTet ι_ext t_M ∈ T_ext := by
    intro t_M
    constructor
    · intro ht_M
      rcases List.mem_map.mp ht_M with ⟨t_K, ht_K, rfl⟩
      rwa [hMapTet_right (hSub_Vext ht_K)]
    · intro ht_K
      rw [← hMapTet_left t_M]
      exact List.mem_map_of_mem (f := pbtcMapTet liftVert) ht_K

  have hS_Vext : ∀ u : Fin S.n, ι_S u ∈ V_ext := by
    intro u
    obtain ⟨f_S, hf_S, hu_f⟩ := hClosed_S.2.2.2.1 u
    obtain ⟨t_K, ht_K, hkt_K, hsub_f⟩ := hSurf_Kept f_S hf_S
    have ht_Text : t_K ∈ T_ext := List.mem_filter.mpr ⟨ht_K, hkt_K⟩
    exact hSub_Vext ht_Text (hsub_f (Finset.mem_image_of_mem ι_S hu_f))

  let ι_bdry : Fin S.n → Fin M_ext.n := fun u => liftVert (ι_S u)

  have hComp_bdry : ∀ u : Fin S.n, ι_ext (ι_bdry u) = ι_S u :=
    fun u => hRight_Vext (hS_Vext u)

  have hInj_bdry : Function.Injective ι_bdry := by
    have hEq : ι_ext ∘ ι_bdry = ι_S := funext hComp_bdry
    exact Function.Injective.of_comp (f := ι_ext) (by rwa [hEq])

  have hNH_Vext : ∀ a : Fin N_half.n, ι_NH a ∈ V_ext := by
    intro a
    obtain ⟨t_H, ht_H, ha_t⟩ := hMan_NH.2.2.2.1 a
    obtain ⟨ht_K, hkt_K⟩ := hNH_Kept t_H ht_H
    have ht_Text : pbtcMapTet ι_NH t_H ∈ T_ext := List.mem_filter.mpr ⟨ht_K, hkt_K⟩
    refine hSub_Vext ht_Text ?_
    rw [hMapTet_finset]
    exact Finset.mem_image_of_mem ι_NH ha_t

  let ι_HM : Fin N_half.n → Fin M_ext.n := fun a => liftVert (ι_NH a)

  have hComp_HM : ∀ a : Fin N_half.n, ι_ext (ι_HM a) = ι_NH a :=
    fun a => hRight_Vext (hNH_Vext a)

  have hInj_HM : Function.Injective ι_HM := by
    have hEq : ι_ext ∘ ι_HM = ι_NH := funext hComp_HM
    exact Function.Injective.of_comp (f := ι_ext) (by rwa [hEq])

  have hComp_HM_bdry : ∀ u : Fin S.n, ι_HM (ι_bdry_H u) = ι_bdry u := by
    intro u
    apply hInj_ext
    rw [hComp_HM, hComp_bdry_H, hComp_bdry]

  have hM_nonempty : M_ext.tets ≠ [] := by
    intro hNil
    have hmem : pbtcMapTet liftVert t₀ ∈ M_ext.tets :=
      List.mem_map_of_mem (f := pbtcMapTet liftVert) ht₀_Text
    rw [hNil] at hmem
    cases hmem

  have hM_nodup : (M_ext.tets.map zhTetFinset).Nodup := by
    have hMapEq : (M_ext.tets.map zhTetFinset).map (Finset.image ι_ext) =
        T_ext.map zhTetFinset := by
      calc (M_ext.tets.map zhTetFinset).map (Finset.image ι_ext)
          = M_ext.tets.map (Finset.image ι_ext ∘ zhTetFinset) := List.map_map
        _ = M_ext.tets.map (zhTetFinset ∘ pbtcMapTet ι_ext) :=
            List.map_congr_left fun t_M _ => (hMapTet_finset ι_ext t_M).symm
        _ = (M_ext.tets.map (pbtcMapTet ι_ext)).map zhTetFinset := List.map_map.symm
        _ = T_ext.map zhTetFinset := by rw [hMap_M_tets]
    have hSub : (T_ext.map zhTetFinset).Sublist (K.tets.map zhTetFinset) :=
      List.Sublist.map zhTetFinset List.filter_sublist
    have hNd_T : (T_ext.map zhTetFinset).Nodup := List.Nodup.sublist hSub hMan_K.2.1
    rw [← hMapEq] at hNd_T
    exact List.Nodup.of_map (Finset.image ι_ext) hNd_T

  have hM_card4 : ∀ t_M ∈ M_ext.tets, (zhTetFinset t_M).card = 4 := by
    intro t_M ht_M
    have ht_K : pbtcMapTet ι_ext t_M ∈ K.tets :=
      (List.mem_filter.mp ((hMem_M_iff t_M).mp ht_M)).1
    have h4 : (zhTetFinset (pbtcMapTet ι_ext t_M)).card = 4 := hMan_K.2.2.1 _ ht_K
    rwa [hMapTet_finset, Finset.card_image_of_injective _ hInj_ext] at h4

  have hM_vert_cov : ∀ v_M : Fin M_ext.n, ∃ t_M ∈ M_ext.tets, v_M ∈ zhTetFinset t_M := by
    intro v_M
    have hv_mem : ι_ext v_M ∈ V_ext := (e_ext.symm v_M).2
    rcases Finset.mem_biUnion.mp hv_mem with ⟨t_K, ht_K_fin, hv_tK⟩
    have ht_K : t_K ∈ T_ext := List.mem_toFinset.mp ht_K_fin
    refine ⟨pbtcMapTet liftVert t_K, List.mem_map_of_mem (f := pbtcMapTet liftVert) ht_K, ?_⟩
    have hEq : (zhTetFinset (pbtcMapTet liftVert t_K)).image ι_ext = zhTetFinset t_K := by
      rw [← hMapTet_finset, hMapTet_right (hSub_Vext ht_K)]
    rw [← hEq] at hv_tK
    rcases Finset.mem_image.mp hv_tK with ⟨v', hv', hEqV⟩
    exact hInj_ext hEqV ▸ hv'

  have hM_ori : ∀ t₁ ∈ M_ext.tets, ∀ t₂ ∈ M_ext.tets, t₁ ≠ t₂ → ∀ a b c : Fin M_ext.n,
      ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) := by
    intro t₁ ht₁ t₂ ht₂ hne a b c
    have ht₁_K : pbtcMapTet ι_ext t₁ ∈ K.tets :=
      (List.mem_filter.mp ((hMem_M_iff t₁).mp ht₁)).1
    have ht₂_K : pbtcMapTet ι_ext t₂ ∈ K.tets :=
      (List.mem_filter.mp ((hMem_M_iff t₂).mp ht₂)).1
    have hne_K : pbtcMapTet ι_ext t₁ ≠ pbtcMapTet ι_ext t₂ :=
      (hMapTet_inj hInj_ext).ne hne
    rw [← hOriFace_map hInj_ext t₁ a b c, ← hOriFace_map hInj_ext t₂ a b c]
    exact hMan_K.2.2.2.2.2.1 _ ht₁_K _ ht₂_K hne_K (ι_ext a) (ι_ext b) (ι_ext c)

  have hFaceMult_eq : ∀ f_M : Finset (Fin M_ext.n),
      (M_ext.tets.filter (fun t_M => decide (f_M ⊆ zhTetFinset t_M))).length =
      (K.tets.filter (fun t_K =>
        keep t_K && decide (f_M.image ι_ext ⊆ zhTetFinset t_K))).length := by
    intro f_M
    let f_K : Finset (Fin K.n) := f_M.image ι_ext
    let p_K : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → Bool :=
      fun t_K => decide (f_K ⊆ zhTetFinset t_K)
    have hSub_iff : ∀ t_M : Fin M_ext.n × Fin M_ext.n × Fin M_ext.n × Fin M_ext.n,
        decide (f_M ⊆ zhTetFinset t_M) = p_K (pbtcMapTet ι_ext t_M) := by
      intro t_M
      dsimp only [p_K, f_K]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, hMapTet_finset, Finset.image_subset_image_iff hInj_ext]
    calc (M_ext.tets.filter (fun t_M => decide (f_M ⊆ zhTetFinset t_M))).length
        = (M_ext.tets.filter (p_K ∘ pbtcMapTet ι_ext)).length :=
          congrArg List.length (List.filter_congr fun t_M _ => hSub_iff t_M)
      _ = ((M_ext.tets.filter (p_K ∘ pbtcMapTet ι_ext)).map (pbtcMapTet ι_ext)).length :=
          (List.length_map _).symm
      _ = ((M_ext.tets.map (pbtcMapTet ι_ext)).filter p_K).length := by
          rw [← List.filter_map]
      _ = ((K.tets.filter (fun t => keep t)).filter p_K).length := by
          rw [hMap_M_tets]
      _ = (K.tets.filter (fun t_K => p_K t_K && keep t_K)).length := by
          rw [List.filter_filter]
      _ = (K.tets.filter (fun t_K => keep t_K && p_K t_K)).length := by
          rw [List.filter_congr fun t_K _ => Bool.and_comm _ _]

  have hFace_dichotomy : ∀ f_M : Finset (Fin M_ext.n),
      f_M.card = 3 → (∃ t_M ∈ M_ext.tets, f_M ⊆ zhTetFinset t_M) →
      ((zhSimplexCarrier K.n (f_M.image ι_ext) ⊆ Sigma_K →
          (M_ext.tets.filter (fun t_M => decide (f_M ⊆ zhTetFinset t_M))).length = 1) ∧
       (¬ (zhSimplexCarrier K.n (f_M.image ι_ext) ⊆ Sigma_K) →
          (M_ext.tets.filter (fun t_M => decide (f_M ⊆ zhTetFinset t_M))).length = 2)) := by
    rintro f_M hf_M ⟨t_M, ht_M, hf_sub_M⟩
    let f_K : Finset (Fin K.n) := f_M.image ι_ext
    have hf_K : f_K.card = 3 := by
      dsimp only [f_K]
      rw [Finset.card_image_of_injective _ hInj_ext]
      exact hf_M
    rcases List.mem_filter.mp ((hMem_M_iff t_M).mp ht_M) with ⟨ht_K, hkt_K⟩
    have hf_sub_K : f_K ⊆ zhTetFinset (pbtcMapTet ι_ext t_M) := by
      rw [hMapTet_finset]
      exact Finset.image_subset_image hf_sub_M
    rw [hFaceMult_eq f_M]
    constructor
    · intro hSub_Sig
      exact hKeep_Mult1 f_K hf_K hSub_Sig ⟨pbtcMapTet ι_ext t_M, ht_K, hkt_K, hf_sub_K⟩
    · intro hNot_Sig
      have hTrans := hKeep_FaceTrans _ ht_K hkt_K f_K hf_K hf_sub_K hNot_Sig
      have hFiltEq : K.tets.filter (fun t_K => keep t_K && decide (f_K ⊆ zhTetFinset t_K)) =
          K.tets.filter (fun t_K => decide (f_K ⊆ zhTetFinset t_K)) := by
        refine List.filter_congr fun t' ht' => ?_
        by_cases hsub : f_K ⊆ zhTetFinset t'
        · simp [hsub, hTrans t' ht' hsub]
        · simp [hsub]
      rw [hFiltEq]
      rcases hMan_K.2.2.2.2.1 f_K hf_K ⟨pbtcMapTet ι_ext t_M, ht_K, hf_sub_K⟩ with h1 | h2
      · exfalso
        have hne : f_K.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v, hv⟩ := hne
        have hv_tK : Pi.single v (1 : ℝ) ∈
            zhSimplexCarrier K.n (zhTetFinset (pbtcMapTet ι_ext t_M)) :=
          hSimp_single (hf_sub_K hv)
        have hv_bdry : Pi.single v (1 : ℝ) ∈ K.bdryCarrier :=
          ⟨f_K, ⟨hf_K, h1⟩, hSimp_single hv⟩
        exact Set.disjoint_left.mp (hKeep_DisjBdry _ ht_K hkt_K) hv_tK hv_bdry
      · exact h2

  have hM_face12 : ∀ f_M : Finset (Fin M_ext.n),
      f_M.card = 3 → (∃ t_M ∈ M_ext.tets, f_M ⊆ zhTetFinset t_M) →
      (M_ext.tets.filter (fun t_M => decide (f_M ⊆ zhTetFinset t_M))).length = 1 ∨
      (M_ext.tets.filter (fun t_M => decide (f_M ⊆ zhTetFinset t_M))).length = 2 := by
    intro f_M hf_M hex
    by_cases hSub : zhSimplexCarrier K.n (f_M.image ι_ext) ⊆ Sigma_K
    · exact Or.inl ((hFace_dichotomy f_M hf_M hex).1 hSub)
    · exact Or.inr ((hFace_dichotomy f_M hf_M hex).2 hSub)

  have hBdryFace_M_iff : ∀ f_M : Finset (Fin M_ext.n),
      M_ext.isBdryFace f_M ↔
        f_M.card = 3 ∧
        (∃ t_M ∈ M_ext.tets, f_M ⊆ zhTetFinset t_M) ∧
        zhSimplexCarrier K.n (f_M.image ι_ext) ⊆ Sigma_K := by
    intro f_M
    constructor
    · rintro ⟨hf_M, hlen1⟩
      have hpos : 0 < (M_ext.tets.filter (fun t_M => decide (f_M ⊆ zhTetFinset t_M))).length := by
        omega
      obtain ⟨t_M, ht_filt⟩ := List.length_pos_iff_exists_mem.mp hpos
      rcases List.mem_filter.mp ht_filt with ⟨ht_M, hdec⟩
      have hex : ∃ t_M ∈ M_ext.tets, f_M ⊆ zhTetFinset t_M :=
        ⟨t_M, ht_M, of_decide_eq_true hdec⟩
      refine ⟨hf_M, hex, ?_⟩
      by_contra hNot
      have hlen2 := (hFace_dichotomy f_M hf_M hex).2 hNot
      omega
    · rintro ⟨hf_M, hex, hSub⟩
      exact ⟨hf_M, (hFace_dichotomy f_M hf_M hex).1 hSub⟩

  have hCarr_Mext : pbtcPushLinear ι_ext '' M_ext.carrier =
      {w : Fin K.n → ℝ |
        ∃ t ∈ K.tets, keep t = true ∧ w ∈ zhSimplexCarrier K.n (zhTetFinset t)} := by
    ext w
    constructor
    · rintro ⟨z, ⟨t_M, ht_M, hz_M⟩, rfl⟩
      rcases List.mem_filter.mp ((hMem_M_iff t_M).mp ht_M) with ⟨ht_K, hkt_K⟩
      refine ⟨pbtcMapTet ι_ext t_M, ht_K, hkt_K, ?_⟩
      rw [hMapTet_finset, ← hPush_simplex_eq hInj_ext]
      exact ⟨z, hz_M, rfl⟩
    · rintro ⟨t_K, ht_K, hkt_K, hw_tK⟩
      have ht_Text : t_K ∈ T_ext := List.mem_filter.mpr ⟨ht_K, hkt_K⟩
      let t_M := pbtcMapTet liftVert t_K
      have ht_M : t_M ∈ M_ext.tets :=
        List.mem_map_of_mem (f := pbtcMapTet liftVert) ht_Text
      have hw_img : w ∈ pbtcPushLinear ι_ext '' zhSimplexCarrier M_ext.n (zhTetFinset t_M) := by
        rw [hPush_simplex_eq hInj_ext, ← hMapTet_finset, hMapTet_right (hSub_Vext ht_Text)]
        exact hw_tK
      rcases hw_img with ⟨z, hz_tM, rfl⟩
      exact ⟨z, ⟨t_M, ht_M, hz_tM⟩, rfl⟩

  have hPush_bdry_SigK :
      pbtcPushLinear ι_ext '' (pbtcPushLinear ι_bdry '' S.carrier) = Sigma_K := by
    dsimp only [Sigma_K]
    rw [← Set.image_comp]
    refine Set.image_congr fun u _ => ?_
    calc pbtcPushLinear ι_ext (pbtcPushLinear ι_bdry u)
        = pbtcPushLinear (ι_ext ∘ ι_bdry) u := hPush_comp ι_ext ι_bdry u
      _ = pbtcPushLinear ι_S u := by rw [show ι_ext ∘ ι_bdry = ι_S from funext hComp_bdry]

  have hBdry_Mext : pbtcPushLinear ι_bdry '' S.carrier = M_ext.bdryCarrier := by
    ext z
    constructor
    · rintro ⟨u_S, ⟨f_S, hf_S, hu_S⟩, rfl⟩
      let f_M : Finset (Fin M_ext.n) := (pbtcTriFinset f_S).image ι_bdry
      have hf_M_card : f_M.card = 3 := by
        dsimp only [f_M]
        rw [Finset.card_image_of_injective _ hInj_bdry]
        exact hClosed_S.2.2.1 f_S hf_S
      have hf_M_img : f_M.image ι_ext = (pbtcTriFinset f_S).image ι_S := by
        dsimp only [f_M]
        rw [Finset.image_image, show ι_ext ∘ ι_bdry = ι_S from funext hComp_bdry]
      obtain ⟨t_K, ht_K, hkt_K, hsub_fK⟩ := hSurf_Kept f_S hf_S
      have ht_Text : t_K ∈ T_ext := List.mem_filter.mpr ⟨ht_K, hkt_K⟩
      let t_M := pbtcMapTet liftVert t_K
      have ht_M : t_M ∈ M_ext.tets :=
        List.mem_map_of_mem (f := pbtcMapTet liftVert) ht_Text
      have hf_M_sub : f_M ⊆ zhTetFinset t_M := by
        rw [← Finset.image_subset_image_iff hInj_ext, ← hMapTet_finset,
          hMapTet_right (hSub_Vext ht_Text), hf_M_img]
        exact hsub_fK
      have hf_M_Sig : zhSimplexCarrier K.n (f_M.image ι_ext) ⊆ Sigma_K := by
        rw [hf_M_img, ← hPush_simplex_eq hInj_S]
        exact Set.image_mono fun u hu => ⟨f_S, hf_S, hu⟩
      have hBdry_fM : M_ext.isBdryFace f_M :=
        (hBdryFace_M_iff f_M).mpr ⟨hf_M_card, ⟨t_M, ht_M, hf_M_sub⟩, hf_M_Sig⟩
      refine ⟨f_M, hBdry_fM, ?_⟩
      dsimp only [f_M]
      rw [← hPush_simplex_eq hInj_bdry]
      exact ⟨u_S, hu_S, rfl⟩
    · rintro ⟨f_M, hBdry_fM, hz_fM⟩
      have hSub_Sig : zhSimplexCarrier K.n (f_M.image ι_ext) ⊆ Sigma_K :=
        ((hBdryFace_M_iff f_M).mp hBdry_fM).2.2
      have hpush_mem : pbtcPushLinear ι_ext z ∈
          pbtcPushLinear ι_ext '' (pbtcPushLinear ι_bdry '' S.carrier) := by
        rw [hPush_bdry_SigK]
        refine hSub_Sig ?_
        rw [← hPush_simplex_eq hInj_ext]
        exact ⟨z, hz_fM, rfl⟩
      exact (hPush_inj hInj_ext).mem_set_image.mp hpush_mem

  have hMem_bdryM_iff : ∀ z : Fin M_ext.n → ℝ,
      z ∈ M_ext.bdryCarrier ↔ pbtcPushLinear ι_ext z ∈ Sigma_K := by
    intro z
    rw [← hBdry_Mext, ← hPush_bdry_SigK]
    exact (hPush_inj hInj_ext).mem_set_image.symm

  have hM_charts : ∀ v_M : Fin M_ext.n,
      ((∀ f_M : Finset (Fin M_ext.n), M_ext.isBdryFace f_M → v_M ∉ f_M) →
        ∃ (φ_v : (Fin M_ext.n → ℝ) → R3) (ψ_v : R3 → (Fin M_ext.n → ℝ)),
          ContinuousOn φ_v (M_ext.closedStar v_M) ∧
          IsZHChartPAOn (closedCube3 1) ψ_v ∧
          (∀ t_M ∈ M_ext.tets, v_M ∈ zhTetFinset t_M →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed M_ext.n t_M)) ∧
          Set.MapsTo φ_v (M_ext.closedStar v_M) (closedCube3 1) ∧
          Set.MapsTo ψ_v (closedCube3 1) (M_ext.closedStar v_M) ∧
          (∀ z ∈ M_ext.closedStar v_M, ψ_v (φ_v z) = z) ∧
          (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
          φ_v (Pi.single v_M 1) = 0 ∧
          φ_v '' {z ∈ M_ext.closedStar v_M | z v_M = 0} = closedCube3 1 \ openCube3 1) ∧
      ((∃ f_M : Finset (Fin M_ext.n), M_ext.isBdryFace f_M ∧ v_M ∈ f_M) →
        ∃ (φ_v : (Fin M_ext.n → ℝ) → R3) (ψ_v : R3 → (Fin M_ext.n → ℝ)),
          let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
          ContinuousOn φ_v (M_ext.closedStar v_M) ∧
          IsZHChartPAOn H_plus ψ_v ∧
          (∀ t_M ∈ M_ext.tets, v_M ∈ zhTetFinset t_M →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed M_ext.n t_M)) ∧
          Set.MapsTo φ_v (M_ext.closedStar v_M) H_plus ∧
          Set.MapsTo ψ_v H_plus (M_ext.closedStar v_M) ∧
          (∀ z ∈ M_ext.closedStar v_M, ψ_v (φ_v z) = z) ∧
          (∀ x ∈ H_plus, φ_v (ψ_v x) = x) ∧
          φ_v (Pi.single v_M 1) = 0 ∧
          φ_v '' (M_ext.closedStar v_M ∩ M_ext.bdryCarrier) =
            {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
          φ_v '' {z ∈ M_ext.closedStar v_M | z v_M = 0} =
            {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}) := by
    intro v_M
    constructor
    · intro hInt_M
      let v_K : Fin K.n := ι_ext v_M
      have hvK_not_S : v_K ∉ Set.range ι_S := by
        rintro ⟨u₀, hu₀⟩
        have hvM_eq : v_M = ι_bdry u₀ := hInj_ext (by rw [hComp_bdry]; exact hu₀.symm)
        obtain ⟨f_S, hf_S, hu₀_f⟩ := hClosed_S.2.2.2.1 u₀
        have hmem_bdry : Pi.single v_M (1 : ℝ) ∈ M_ext.bdryCarrier := by
          rw [← hBdry_Mext, hvM_eq]
          exact ⟨Pi.single u₀ 1, ⟨f_S, hf_S, hSimp_single hu₀_f⟩, hPush_single ι_bdry u₀⟩
        rcases hmem_bdry with ⟨f_M, hf_M_bdry, hsingle_mem⟩
        have hv_not : v_M ∉ f_M := hInt_M f_M hf_M_bdry
        have h0 : (Pi.single v_M (1 : ℝ) : Fin M_ext.n → ℝ) v_M = 0 :=
          hsingle_mem.2.2 v_M hv_not
        simp at h0
      obtain ⟨t_M0, ht_M0, hv_M0⟩ := hM_vert_cov v_M
      rcases List.mem_filter.mp ((hMem_M_iff t_M0).mp ht_M0) with ⟨ht_K0, hkt_K0⟩
      have hv_K0 : v_K ∈ zhTetFinset (pbtcMapTet ι_ext t_M0) := by
        rw [hMapTet_finset]
        exact Finset.mem_image_of_mem ι_ext hv_M0
      have hInt_K : ∀ f_K : Finset (Fin K.n), K.isBdryFace f_K → v_K ∉ f_K := by
        intro f_K hf_K hv_fK
        exact Set.disjoint_left.mp (hKeep_DisjBdry _ ht_K0 hkt_K0)
          (hSimp_single hv_K0) ⟨f_K, hf_K, hSimp_single hv_fK⟩
      have hStar_int_eq :
          pbtcPushLinear ι_ext '' M_ext.closedStar v_M = K.closedStar v_K := by
        ext w_K
        constructor
        · rintro ⟨z, ⟨t_M, ht_M, hv_M, hz_M⟩, rfl⟩
          have ht_K : pbtcMapTet ι_ext t_M ∈ K.tets :=
            (List.mem_filter.mp ((hMem_M_iff t_M).mp ht_M)).1
          refine ⟨pbtcMapTet ι_ext t_M, ht_K, ?_, ?_⟩
          · rw [hMapTet_finset]; exact Finset.mem_image_of_mem ι_ext hv_M
          · rw [hMapTet_finset, ← hPush_simplex_eq hInj_ext]; exact ⟨z, hz_M, rfl⟩
        · rintro ⟨t'_K, ht'_K, hv'_K, hw_K⟩
          have hkt'_K : keep t'_K = true :=
            hKeep_VertTrans _ ht_K0 hkt_K0 v_K hv_K0 hvK_not_S t'_K ht'_K hv'_K
          have ht'_Text : t'_K ∈ T_ext := List.mem_filter.mpr ⟨ht'_K, hkt'_K⟩
          let t'_M := pbtcMapTet liftVert t'_K
          have ht'_M : t'_M ∈ M_ext.tets :=
            List.mem_map_of_mem (f := pbtcMapTet liftVert) ht'_Text
          have ht'_eq : pbtcMapTet ι_ext t'_M = t'_K := hMapTet_right (hSub_Vext ht'_Text)
          have hv'_M : v_M ∈ zhTetFinset t'_M := by
            have hmem_img : ι_ext v_M ∈ (zhTetFinset t'_M).image ι_ext := by
              rw [← hMapTet_finset, ht'_eq]; exact hv'_K
            rcases Finset.mem_image.mp hmem_img with ⟨v', hv', hEqV⟩
            exact hInj_ext hEqV ▸ hv'
          have hw_img : w_K ∈ pbtcPushLinear ι_ext '' zhSimplexCarrier M_ext.n (zhTetFinset t'_M) := by
            rw [hPush_simplex_eq hInj_ext, ← hMapTet_finset, ht'_eq]; exact hw_K
          rcases hw_img with ⟨z, hz, rfl⟩
          exact ⟨z, ⟨t'_M, ht'_M, hv'_M, hz⟩, rfl⟩
      obtain ⟨φ_K, ψ_K, hCont_φK, hPA_ψK, hPA_tet_K, hMaps_φK, hMaps_ψK,
          hLeft_K, hRight_K, hZero_K, hRim_K⟩ :=
        (hMan_K.2.2.2.2.2.2 v_K).1 hInt_K
      let φ_M : (Fin M_ext.n → ℝ) → R3 := fun z => φ_K (pbtcPushLinear ι_ext z)
      let ψ_M : R3 → (Fin M_ext.n → ℝ) := fun x => pbtcPull ι_ext (ψ_K x)
      have hMaps_push_star : Set.MapsTo (pbtcPushLinear ι_ext)
          (M_ext.closedStar v_M) (K.closedStar v_K) :=
        fun z hz => hStar_int_eq ▸ ⟨z, hz, rfl⟩
      refine ⟨φ_M, ψ_M,
        hCont_φK.comp (pbtcPushLinear ι_ext).continuous_of_finiteDimensional.continuousOn
          hMaps_push_star,
        hPA_linear (pbtcPull ι_ext) hPA_ψK,
        ?_,
        hMaps_φK.comp hMaps_push_star,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro t_M ht_M hv_M
        have ht_K : pbtcMapTet ι_ext t_M ∈ K.tets :=
          (List.mem_filter.mp ((hMem_M_iff t_M).mp ht_M)).1
        have hv_K : v_K ∈ zhTetFinset (pbtcMapTet ι_ext t_M) := by
          rw [hMapTet_finset]; exact Finset.mem_image_of_mem ι_ext hv_M
        have hCompEq : φ_M ∘ zhStdTetEmbed M_ext.n t_M =
            φ_K ∘ zhStdTetEmbed K.n (pbtcMapTet ι_ext t_M) := by
          funext u; dsimp only [φ_M, Function.comp_apply]; rw [hPush_stdTetEmbed]
        rw [hCompEq]
        exact hPA_tet_K _ ht_K hv_K
      · intro x hx
        exact (hPush_pull_of_mem_range hInj_ext (hStar_int_eq.symm ▸ hMaps_ψK hx)).1
      · intro z hz
        dsimp only [φ_M, ψ_M]
        rw [hLeft_K _ (hMaps_push_star hz), hPull_push hInj_ext z]
      · intro x hx
        dsimp only [φ_M, ψ_M]
        rw [(hPush_pull_of_mem_range hInj_ext (hStar_int_eq.symm ▸ hMaps_ψK hx)).2]
        exact hRight_K x hx
      · dsimp only [φ_M]
        rw [hPush_single]
        exact hZero_K
      · have hLinkEq : pbtcPushLinear ι_ext '' {z ∈ M_ext.closedStar v_M | z v_M = 0} =
            {w ∈ K.closedStar v_K | w v_K = 0} := by
          ext w
          constructor
          · rintro ⟨z, ⟨hz_s, hz0⟩, rfl⟩
            exact ⟨hMaps_push_star hz_s,
              by dsimp only [v_K]; rw [hPush_apply_inj hInj_ext]; exact hz0⟩
          · rintro ⟨hw_s, hw0⟩
            rcases hStar_int_eq.symm ▸ hw_s with ⟨z, hz_s, rfl⟩
            refine ⟨z, ⟨hz_s, ?_⟩, rfl⟩
            rw [← hPush_apply_inj hInj_ext z v_M]
            exact hw0
        change (φ_K ∘ pbtcPushLinear ι_ext) '' {z ∈ M_ext.closedStar v_M | z v_M = 0} =
          closedCube3 1 \ openCube3 1
        rw [Set.image_comp, hLinkEq, hRim_K]
    · intro hBdry_M
      rcases hBdry_M with ⟨f_M, hf_M, hv_fM⟩
      have hSingle_Sig : Pi.single (ι_ext v_M) (1 : ℝ) ∈ Sigma_K := by
        rw [← hPush_single ι_ext v_M, ← hMem_bdryM_iff]
        exact ⟨f_M, hf_M, hSimp_single hv_fM⟩
      have hvK_in_S : ι_ext v_M ∈ Set.range ι_S := by
        rcases hSingle_Sig with ⟨u_S, _, hEq⟩
        by_contra hnr
        have h0 : pbtcPushLinear ι_S u_S (ι_ext v_M) = 0 :=
          hPush_not_range_zero ι_S u_S hnr
        rw [hEq] at h0
        simp at h0
      obtain ⟨u₀, hu₀⟩ := hvK_in_S
      have hvM_bdry : v_M = ι_bdry u₀ := hInj_ext (by rw [hComp_bdry]; exact hu₀.symm)
      let v_H : Fin N_half.n := ι_bdry_H u₀
      have hvH_HM : ι_HM v_H = v_M := by
        dsimp only [v_H]; rw [hComp_HM_bdry, hvM_bdry]
      obtain ⟨hStar_lift, hStar_isBdry, hStar_inter⟩ := hBdry_Star u₀
      have hTet_HM_fwd : ∀ t_H ∈ N_half.tets, pbtcMapTet ι_HM t_H ∈ M_ext.tets := by
        intro t_H ht_H
        rw [hMem_M_iff]
        have hEq : pbtcMapTet ι_ext (pbtcMapTet ι_HM t_H) = pbtcMapTet ι_NH t_H := by
          rcases t_H with ⟨a, b, c, d⟩
          simp only [pbtcMapTet, hComp_HM]
        rw [hEq]
        rcases hNH_Kept t_H ht_H with ⟨ht_K, hkt_K⟩
        exact List.mem_filter.mpr ⟨ht_K, hkt_K⟩
      have hTet_HM_bwd : ∀ t_M ∈ M_ext.tets, v_M ∈ zhTetFinset t_M →
          ∃ t_H ∈ N_half.tets, v_H ∈ zhTetFinset t_H ∧ t_M = pbtcMapTet ι_HM t_H := by
        intro t_M ht_M hv_M
        rcases List.mem_filter.mp ((hMem_M_iff t_M).mp ht_M) with ⟨ht_K, hkt_K⟩
        have hu₀_tK : ι_S u₀ ∈ zhTetFinset (pbtcMapTet ι_ext t_M) := by
          rw [hu₀, hMapTet_finset]
          exact Finset.mem_image_of_mem ι_ext hv_M
        obtain ⟨t_H, ht_H, hMapEq⟩ := hStar_lift _ ht_K hkt_K hu₀_tK
        have hMap_HM : pbtcMapTet ι_ext (pbtcMapTet ι_HM t_H) = pbtcMapTet ι_ext t_M := by
          calc pbtcMapTet ι_ext (pbtcMapTet ι_HM t_H)
              = pbtcMapTet ι_NH t_H := by
                rcases t_H with ⟨a, b, c, d⟩; simp only [pbtcMapTet, hComp_HM]
            _ = pbtcMapTet ι_ext t_M := hMapEq
        have ht_M_eq : t_M = pbtcMapTet ι_HM t_H := (hMapTet_inj hInj_ext hMap_HM).symm
        have hv_H : v_H ∈ zhTetFinset t_H := by
          have hmem_img : ι_HM v_H ∈ (zhTetFinset t_H).image ι_HM := by
            rw [hvH_HM, ← hMapTet_finset, ← ht_M_eq]; exact hv_M
          rcases Finset.mem_image.mp hmem_img with ⟨a', ha', hEqA⟩
          exact hInj_HM hEqA ▸ ha'
        exact ⟨t_H, ht_H, hv_H, ht_M_eq⟩
      have hStar_bdry_eq :
          pbtcPushLinear ι_HM '' N_half.closedStar v_H = M_ext.closedStar v_M := by
        ext z_M
        constructor
        · rintro ⟨z_H, ⟨t_H, ht_H, hv_H, hz_H⟩, rfl⟩
          refine ⟨pbtcMapTet ι_HM t_H, hTet_HM_fwd t_H ht_H, ?_, ?_⟩
          · rw [← hvH_HM, hMapTet_finset]; exact Finset.mem_image_of_mem ι_HM hv_H
          · rw [hMapTet_finset, ← hPush_simplex_eq hInj_HM]; exact ⟨z_H, hz_H, rfl⟩
        · rintro ⟨t_M, ht_M, hv_M, hz_M⟩
          obtain ⟨t_H, ht_H, hv_H, rfl⟩ := hTet_HM_bwd t_M ht_M hv_M
          have hz_img : z_M ∈ pbtcPushLinear ι_HM '' zhSimplexCarrier N_half.n (zhTetFinset t_H) := by
            rw [hPush_simplex_eq hInj_HM, ← hMapTet_finset]; exact hz_M
          rcases hz_img with ⟨z_H, hz_H, rfl⟩
          exact ⟨z_H, ⟨t_H, ht_H, hv_H, hz_H⟩, rfl⟩
      have hPush_NH_eq : ∀ z_H : Fin N_half.n → ℝ,
          pbtcPushLinear ι_NH z_H = pbtcPushLinear ι_ext (pbtcPushLinear ι_HM z_H) := by
        intro z_H
        rw [hPush_comp, show ι_ext ∘ ι_HM = ι_NH from funext hComp_HM]
      have hStar_bdry_inter :
          pbtcPushLinear ι_HM '' (N_half.closedStar v_H ∩ N_half.bdryCarrier) =
            M_ext.closedStar v_M ∩ M_ext.bdryCarrier := by
        change pbtcPushLinear ι_HM ''
            (N_half.closedStar (ι_bdry_H u₀) ∩ N_half.bdryCarrier) =
          M_ext.closedStar v_M ∩ M_ext.bdryCarrier
        rw [hStar_inter]
        ext z_M
        constructor
        · rintro ⟨z_H, ⟨hz_s, hz_Sig⟩, rfl⟩
          refine ⟨hStar_bdry_eq ▸ ⟨z_H, hz_s, rfl⟩, ?_⟩
          rw [hMem_bdryM_iff, ← hPush_NH_eq]
          exact hz_Sig
        · rintro ⟨hz_s, hz_bdry⟩
          rcases hStar_bdry_eq.symm ▸ hz_s with ⟨z_H, hz_Hs, rfl⟩
          refine ⟨z_H, ⟨hz_Hs, ?_⟩, rfl⟩
          rw [hPush_NH_eq, ← hMem_bdryM_iff]
          exact hz_bdry
      obtain ⟨φ_H, ψ_H, hCont_φH, hPA_ψH, hPA_tet_H, hMaps_φH, hMaps_ψH,
          hLeft_H, hRight_H, hZero_H, hBdryImg_H, hRim_H⟩ :=
        (hMan_NH.2.2.2.2.2.2 v_H).2 hStar_isBdry
      let φ_M : (Fin M_ext.n → ℝ) → R3 := fun z => φ_H (pbtcPull ι_HM z)
      let ψ_M : R3 → (Fin M_ext.n → ℝ) := fun x => pbtcPushLinear ι_HM (ψ_H x)
      have hMaps_pull_star : Set.MapsTo (pbtcPull ι_HM)
          (M_ext.closedStar v_M) (N_half.closedStar v_H) :=
        fun z hz => (hPush_pull_of_mem_range hInj_HM (hStar_bdry_eq.symm ▸ hz)).1
      have hComp_φM_HM : φ_M ∘ pbtcPushLinear ι_HM = φ_H := by
        funext z_H; dsimp only [φ_M, Function.comp_apply]; rw [hPull_push hInj_HM]
      refine ⟨φ_M, ψ_M, ?_⟩
      dsimp only
      refine ⟨hCont_φH.comp (pbtcPull ι_HM).continuous_of_finiteDimensional.continuousOn
          hMaps_pull_star,
        hPA_linear (pbtcPushLinear ι_HM) hPA_ψH,
        ?_,
        hMaps_φH.comp hMaps_pull_star,
        fun x hx => hStar_bdry_eq ▸ ⟨ψ_H x, hMaps_ψH hx, rfl⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro t_M ht_M hv_M
        obtain ⟨t_H, ht_H, hv_H, rfl⟩ := hTet_HM_bwd t_M ht_M hv_M
        have hCompEq : φ_M ∘ zhStdTetEmbed M_ext.n (pbtcMapTet ι_HM t_H) =
            φ_H ∘ zhStdTetEmbed N_half.n t_H := by
          funext u
          dsimp only [φ_M, Function.comp_apply]
          rw [← hPush_stdTetEmbed, hPull_push hInj_HM]
        rw [hCompEq]
        exact hPA_tet_H t_H ht_H hv_H
      · intro z hz
        dsimp only [φ_M, ψ_M]
        rw [hLeft_H _ (hMaps_pull_star hz)]
        exact (hPush_pull_of_mem_range hInj_HM (hStar_bdry_eq.symm ▸ hz)).2
      · intro x hx
        dsimp only [φ_M, ψ_M]
        rw [hPull_push hInj_HM]
        exact hRight_H x hx
      · dsimp only [φ_M]
        rw [← hvH_HM, ← hPush_single ι_HM v_H, hPull_push hInj_HM]
        exact hZero_H
      · rw [← hStar_bdry_inter, ← Set.image_comp, hComp_φM_HM]
        exact hBdryImg_H
      · have hLinkEq : pbtcPushLinear ι_HM '' {z_H ∈ N_half.closedStar v_H | z_H v_H = 0} =
            {z ∈ M_ext.closedStar v_M | z v_M = 0} := by
          ext z_M
          constructor
          · rintro ⟨z_H, ⟨hz_s, hz0⟩, rfl⟩
            exact ⟨hStar_bdry_eq ▸ ⟨z_H, hz_s, rfl⟩,
              by rw [← hvH_HM, hPush_apply_inj hInj_HM]; exact hz0⟩
          · rintro ⟨hz_s, hz0⟩
            rcases hStar_bdry_eq.symm ▸ hz_s with ⟨z_H, hz_Hs, rfl⟩
            refine ⟨z_H, ⟨hz_Hs, ?_⟩, rfl⟩
            rw [← hPush_apply_inj hInj_HM z_H v_H, hvH_HM]
            exact hz0
        rw [← hLinkEq, ← Set.image_comp, hComp_φM_HM]
        exact hRim_H

  have hMan_Mext : IsZHOrientablePLMan3 M_ext :=
    ⟨hM_nonempty, hM_nodup, hM_card4, hM_vert_cov, hM_face12, hM_ori, hM_charts⟩

  let Q_ext : List (Fin M_ext.n × Fin M_ext.n × Fin M_ext.n × Fin M_ext.n) :=
    Q_buf.map (pbtcMapTet liftVert)
  let t_ext : Fin M_ext.n × Fin M_ext.n × Fin M_ext.n × Fin M_ext.n :=
    pbtcMapTet liftVert t₀
  let ψ_ext : R3 → (Fin M_ext.n → ℝ) := fun x => pbtcPull ι_ext (ψ_buf x)
  let φ_ext : (Fin M_ext.n → ℝ) → R3 := fun z => φ_buf (pbtcPushLinear ι_ext z)

  have hQ_ext_map : Q_ext.map (pbtcMapTet ι_ext) = Q_buf := by
    dsimp only [Q_ext]
    rw [List.map_map]
    calc List.map (pbtcMapTet ι_ext ∘ pbtcMapTet liftVert) Q_buf
        = List.map id Q_buf :=
          List.map_congr_left fun t_q ht_q => hMapTet_right (hSub_Vext (hKeep_Q t_q ht_q))
      _ = Q_buf := by simp

  have ht_ext_map : pbtcMapTet ι_ext t_ext = t₀ :=
    hMapTet_right (hSub_Vext ht₀_Text)

  obtain ⟨_hQ_sub_K, ht₀_Q, _hDisj_Buf_BdryK, hPA_ψbuf, hCont_φbuf,
      hMaps_ψbuf, hMaps_φbuf, hRight_buf, hLeft_buf, hFrontier_buf,
      hInj_At0, hSub_At0, hStd_At0⟩ := hBuf_K

  let B_buf_M : Set (Fin M_ext.n → ℝ) :=
    {z : Fin M_ext.n → ℝ |
      ∃ t_M ∈ Q_ext, z ∈ zhSimplexCarrier M_ext.n (zhTetFinset t_M)}
  let E_ext_M : Set (Fin M_ext.n → ℝ) :=
    {z : Fin M_ext.n → ℝ |
      ∃ t_M ∈ M_ext.tets, t_M ∉ Q_ext ∧ z ∈ zhSimplexCarrier M_ext.n (zhTetFinset t_M)}
  let E_ext_K : Set (Fin K.n → ℝ) :=
    {w : Fin K.n → ℝ |
      ∃ t_K ∈ K.tets, t_K ∉ Q_buf ∧ w ∈ zhSimplexCarrier K.n (zhTetFinset t_K)}

  have hMem_Qext_iff : ∀ t_M : Fin M_ext.n × Fin M_ext.n × Fin M_ext.n × Fin M_ext.n,
      t_M ∈ Q_ext ↔ pbtcMapTet ι_ext t_M ∈ Q_buf := by
    intro t_M
    constructor
    · intro ht_M
      rcases List.mem_map.mp ht_M with ⟨t_q, ht_q, rfl⟩
      rwa [hMapTet_right (hSub_Vext (hKeep_Q t_q ht_q))]
    · intro ht_q
      rw [← hMapTet_left t_M]
      exact List.mem_map_of_mem (f := pbtcMapTet liftVert) ht_q

  have hBbuf_img : pbtcPushLinear ι_ext '' B_buf_M = B_buf := by
    ext w
    constructor
    · rintro ⟨z, ⟨t_M, ht_M_Q, hz_tM⟩, rfl⟩
      refine ⟨pbtcMapTet ι_ext t_M, (hMem_Qext_iff t_M).mp ht_M_Q, ?_⟩
      rw [hMapTet_finset, ← hPush_simplex_eq hInj_ext]
      exact ⟨z, hz_tM, rfl⟩
    · rintro ⟨t_q, ht_q, hw_tq⟩
      let t_M := pbtcMapTet liftVert t_q
      have ht_M_Q : t_M ∈ Q_ext :=
        List.mem_map_of_mem (f := pbtcMapTet liftVert) ht_q
      have hw_img : w ∈ pbtcPushLinear ι_ext '' zhSimplexCarrier M_ext.n (zhTetFinset t_M) := by
        rw [hPush_simplex_eq hInj_ext, ← hMapTet_finset,
          hMapTet_right (hSub_Vext (hKeep_Q t_q ht_q))]
        exact hw_tq
      rcases hw_img with ⟨z, hz_tM, rfl⟩
      exact ⟨z, ⟨t_M, ht_M_Q, hz_tM⟩, rfl⟩

  have hMaps_push_Bbuf : Set.MapsTo (pbtcPushLinear ι_ext) B_buf_M B_buf :=
    fun z hz => hBbuf_img ▸ ⟨z, hz, rfl⟩

  have hBE_img : pbtcPushLinear ι_ext '' (B_buf_M ∩ E_ext_M) = B_buf ∩ E_ext_K := by
    ext w
    constructor
    · rintro ⟨z, ⟨hz_B, ⟨t_M, ht_M, ht_not_Q, hz_tM⟩⟩, rfl⟩
      have ht_K : pbtcMapTet ι_ext t_M ∈ K.tets :=
        (List.mem_filter.mp ((hMem_M_iff t_M).mp ht_M)).1
      have ht_K_not_Q : pbtcMapTet ι_ext t_M ∉ Q_buf :=
        mt (hMem_Qext_iff t_M).mpr ht_not_Q
      refine ⟨hMaps_push_Bbuf hz_B, ⟨pbtcMapTet ι_ext t_M, ht_K, ht_K_not_Q, ?_⟩⟩
      rw [hMapTet_finset, ← hPush_simplex_eq hInj_ext]
      exact ⟨z, hz_tM, rfl⟩
    · rintro ⟨hw_B, ⟨t_K, ht_K, ht_not_Q, hw_tK⟩⟩
      have hkt_K : keep t_K = true := hKeep_Buf t_K ht_K ⟨w, hw_tK, hw_B⟩
      have ht_Text : t_K ∈ T_ext := List.mem_filter.mpr ⟨ht_K, hkt_K⟩
      let t_M := pbtcMapTet liftVert t_K
      have ht_M : t_M ∈ M_ext.tets :=
        List.mem_map_of_mem (f := pbtcMapTet liftVert) ht_Text
      have ht_M_eq : pbtcMapTet ι_ext t_M = t_K := hMapTet_right (hSub_Vext ht_Text)
      have ht_M_not_Q : t_M ∉ Q_ext := by
        rw [hMem_Qext_iff, ht_M_eq]; exact ht_not_Q
      have hw_img : w ∈ pbtcPushLinear ι_ext '' zhSimplexCarrier M_ext.n (zhTetFinset t_M) := by
        rw [hPush_simplex_eq hInj_ext, ← hMapTet_finset, ht_M_eq]
        exact hw_tK
      rcases hw_img with ⟨z, hz_tM, rfl⟩
      have hz_B : z ∈ B_buf_M :=
        (hPush_inj hInj_ext).mem_set_image.mp (hBbuf_img.symm ▸ hw_B)
      exact ⟨z, ⟨hz_B, ⟨t_M, ht_M, ht_M_not_Q, hz_tM⟩⟩, rfl⟩

  have hPull_ψbuf : ∀ {x : R3}, x ∈ closedCube3 1 →
      ψ_ext x ∈ B_buf_M ∧ pbtcPushLinear ι_ext (ψ_ext x) = ψ_buf x := by
    intro x hx
    have hmem : ψ_buf x ∈ pbtcPushLinear ι_ext '' B_buf_M := by
      rw [hBbuf_img]
      exact hMaps_ψbuf hx
    exact hPush_pull_of_mem_range hInj_ext hmem

  have hBuf_Mext : IsPBTCValidBuffer M_ext Q_ext t_ext ψ_ext φ_ext A_t0 := by
    unfold IsPBTCValidBuffer
    dsimp only
    refine ⟨?_, List.mem_map_of_mem (f := pbtcMapTet liftVert) ht₀_Q, ?_,
      hPA_linear (pbtcPull ι_ext) hPA_ψbuf,
      hCont_φbuf.comp (pbtcPushLinear ι_ext).continuous_of_finiteDimensional.continuousOn
        hMaps_push_Bbuf,
      ?_,
      hMaps_φbuf.comp hMaps_push_Bbuf,
      ?_, ?_, ?_,
      hInj_At0, hSub_At0, ?_⟩
    · intro t_M ht_M_Q
      rcases List.mem_map.mp ht_M_Q with ⟨t_q, ht_q, rfl⟩
      exact List.mem_map_of_mem (f := pbtcMapTet liftVert) (hKeep_Q t_q ht_q)
    · rw [Set.disjoint_left]
      intro z hz_B hz_bdry
      exact Set.disjoint_left.mp hDisj_Sig_Buf
        ((hMem_bdryM_iff z).mp hz_bdry) (hMaps_push_Bbuf hz_B)
    · intro x hx
      exact (hPull_ψbuf hx).1
    · intro x hx
      dsimp only [φ_ext]
      rw [(hPull_ψbuf hx).2]
      exact hRight_buf x hx
    · intro z hz
      dsimp only [φ_ext, ψ_ext]
      rw [hLeft_buf _ (hMaps_push_Bbuf hz), hPull_push hInj_ext z]
    · apply (hPush_inj hInj_ext).image_injective
      change pbtcPushLinear ι_ext '' (B_buf_M ∩ E_ext_M) =
        pbtcPushLinear ι_ext '' (ψ_ext '' (closedCube3 1 \ openCube3 1))
      rw [hBE_img, hFrontier_buf, ← Set.image_comp]
      refine Set.image_congr fun x hx => ?_
      dsimp only [Function.comp_apply]
      exact ((hPull_ψbuf hx.1).2).symm
    · intro u hu
      dsimp only [ψ_ext]
      rw [hStd_At0 u hu, ← ht_ext_map, ← hPush_stdTetEmbed, hPull_push hInj_ext]

  exact ⟨M_ext, ι_ext, ι_bdry, hInj_ext, hInj_bdry, hComp_bdry, hMan_Mext,
    hCarr_Mext, hBdry_Mext, ⟨Q_ext, t_ext, ψ_ext, φ_ext, hQ_ext_map, ht_ext_map, hBuf_Mext⟩⟩


theorem pecs_sphere_indicator_and_repaired_ext_extractor : ∀ (K₁ N_pos : ZHCombMan3)
      (Q_buf₁ : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (t₀₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (ψ_buf₁ : R3 → (Fin K₁.n → ℝ))
      (φ_buf₁ : (Fin K₁.n → ℝ) → R3)
      (A_t0 : R3 →ᵃ[ℝ] R3)
      (Φ₁ : (Fin K₁.n → ℝ) → Torus3)
      (ι_N : Fin N_pos.n → Fin K₁.n)
      (B_in B_out : Set (Fin N_pos.n → ℝ))
      (K_inner_set K_outer_set : Set (Fin K₁.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam_N : (j : Fin m) → Fin (S_fam j).n → Fin N_pos.n)
      (bic_fam_N : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N_pos.n → ℝ))
      (U_in U_out : Set (Fin N_pos.n → ℝ)),
      let ι_fam := fun j => ι_N ∘ ι_fam_N j
      let bic_fam := fun j q => pbtcPushLinear ι_N (bic_fam_N j q)
      Function.Injective ι_N →
      IsZHOrientablePLMan3 K₁ →
      IsPECSStarAffineMan3 N_pos →
      IsPECSSepBicollaredSurf N_pos B_in B_out m S_fam ι_fam_N bic_fam_N U_in U_out →
      (∀ j : Fin m, IsPBTCComb2Sphere (S_fam j)) →
      ContinuousOn Φ₁ K₁.carrier →
      Set.InjOn Φ₁ K₁.carrier →
      Φ₁ '' K₁.bdryCarrier ⊆ pbtcOpenPuncture3 (1 / 16) \ punctureBox3 (3 / 64) →
      (pbtcOpenPuncture3 (1 / 16))ᶜ ⊆ Φ₁ '' (K₁.carrier \ K₁.bdryCarrier) →
      (∀ t ∈ Q_buf₁, ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
        Φ₁ w ∉ pbtcOpenPuncture3 (1 / 4)) →
      IsPBTCValidBuffer K₁ Q_buf₁ t₀₁ ψ_buf₁ φ_buf₁ A_t0 →
      (∀ u : Fin N_pos.n, Pi.single u (1 : ℝ) ∉ N_pos.bdryCarrier →
        K₁.closedStar (ι_N u) = pbtcPushLinear ι_N '' (N_pos.closedStar u)) →
      (∀ t_N ∈ N_pos.tets, pbtcMapTet ι_N t_N ∈ K₁.tets) →
      (∀ t ∈ K₁.tets,
        (∃ t_N ∈ N_pos.tets, t = pbtcMapTet ι_N t_N) ∨
        zhSimplexCarrier K₁.n (zhTetFinset t) ⊆ K_inner_set ∨
        zhSimplexCarrier K₁.n (zhTetFinset t) ⊆ K_outer_set) →
      IsCompact K_inner_set →
      IsCompact K_outer_set →
      K_inner_set ∪ (pbtcPushLinear ι_N '' N_pos.carrier) ∪ K_outer_set = K₁.carrier →
      Disjoint K_inner_set K_outer_set →
      K_inner_set ∩ (pbtcPushLinear ι_N '' N_pos.carrier) = pbtcPushLinear ι_N '' B_in →
      K_outer_set ∩ (pbtcPushLinear ι_N '' N_pos.carrier) = pbtcPushLinear ι_N '' B_out →
      Φ₁ '' K_inner_set ⊆ pbtcOpenPuncture3 (6 / 64) →
      Φ₁ '' K_outer_set ⊆ (punctureBox3 (11 / 64))ᶜ →
      Φ₁ '' (pbtcPushLinear ι_N '' N_pos.carrier) ⊆
        pbtcOpenPuncture3 (13 / 64) \ punctureBox3 (1 / 16) →
      Disjoint (pbtcPushLinear ι_N '' N_pos.carrier)
        (K₁.bdryCarrier ∪
          {w : Fin K₁.n → ℝ | ∃ t ∈ Q_buf₁, w ∈ zhSimplexCarrier K₁.n (zhTetFinset t)}) →
      ∃ χ_in : Torus3 → Bool,
        0 < m ∧
        (∀ j : Fin m, IsPBTCSphereSliceIn K₁ Q_buf₁ (S_fam j) (ι_fam j) (bic_fam j)) ∧
        (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
          Disjoint (bic_fam j₁ '' ((S_fam j₁).carrier ×ˢ Set.Icc (-1 : ℝ) 1))
                   (bic_fam j₂ '' ((S_fam j₂).carrier ×ˢ Set.Icc (-1 : ℝ) 1))) ∧
        (∀ j : Fin m,
          Φ₁ '' (bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1)) ⊆
            pbtcOpenPuncture3 (13 / 64) \ punctureBox3 (1 / 16)) ∧
        ContinuousOn χ_in
          (pbtcOpenPuncture3 (1 / 4) \
            ⋃ j : Fin m, Φ₁ '' (pbtcPushLinear (ι_fam j) '' (S_fam j).carrier)) ∧
        (∀ p ∈ punctureBox3 (1 / 16), χ_in p = true) ∧
        (∀ p ∈ pbtcOpenPuncture3 (1 / 4) \ pbtcOpenPuncture3 (13 / 64), χ_in p = false) ∧
        (∀ j : Fin m, ∀ u ∈ (S_fam j).carrier,
          χ_in (Φ₁ (bic_fam j (u, -1))) = !χ_in (Φ₁ (bic_fam j (u, 1)))) ∧
        (∀ (j : Fin m) (V_in V_out : Set Torus3),
          IsOpen V_in →
          IsOpen V_out →
          Disjoint V_in V_out →
          (Φ₁ '' (pbtcPushLinear (ι_fam j) '' (S_fam j).carrier))ᶜ = V_in ∪ V_out →
          punctureBox3 (1 / 16) ⊆ V_in →
          (pbtcOpenPuncture3 (13 / 64))ᶜ ⊆ V_out →
          ((∀ u ∈ (S_fam j).carrier, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
              Φ₁ (bic_fam j (u, s)) ∈ V_out ∧ Φ₁ (bic_fam j (u, -s)) ∈ V_in) ∨
           (∀ u ∈ (S_fam j).carrier, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
              Φ₁ (bic_fam j (u, -s)) ∈ V_out ∧ Φ₁ (bic_fam j (u, s)) ∈ V_in)) →
          ∃ (M_ext : ZHCombMan3)
            (ι_ext : Fin M_ext.n → Fin K₁.n)
            (ι_bdry : Fin (S_fam j).n → Fin M_ext.n),
            Function.Injective ι_ext ∧
            Function.Injective ι_bdry ∧
            (∀ u : Fin (S_fam j).n, ι_ext (ι_bdry u) = ι_fam j u) ∧
            IsZHOrientablePLMan3 M_ext ∧
            pbtcPushLinear ι_ext '' M_ext.carrier = {w ∈ K₁.carrier | Φ₁ w ∈ V_inᶜ} ∧
            pbtcPushLinear ι_bdry '' (S_fam j).carrier = M_ext.bdryCarrier ∧
            (∃ Q_ext t_ext ψ_ext φ_ext,
              Q_ext.map (pbtcMapTet ι_ext) = Q_buf₁ ∧
              pbtcMapTet ι_ext t_ext = t₀₁ ∧
              IsPBTCValidBuffer M_ext Q_ext t_ext ψ_ext φ_ext A_t0)) :=
by
  classical
  intro K₁ N_pos Q_buf₁ t₀₁ ψ_buf₁ φ_buf₁ A_t0 Φ₁ ι_N B_in B_out K_inner_set K_outer_set
    m S_fam ι_fam_N bic_fam_N U_in U_out
  dsimp only
  intro hInj_ι_N hMan_K₁ hAff_N hSep_N hSph hCont_Φ₁ hInj_Φ₁ hBdry_Φ₁ hCover_Φ₁
    hBuf_out hBuf_K₁ _hStar_N_K₁ hTets_N_K₁ hTets_tri hComp_inner hComp_outer
    hUnion_K₁ hDisj_io hInter_inner hInter_outer hPunc_inner hPunc_outer hPunc_N
    hDisj_N_bdrybuf

  let ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin K₁.n := fun j => ι_N ∘ ι_fam_N j
  let bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin K₁.n → ℝ) :=
    fun j q => pbtcPushLinear ι_N (bic_fam_N j q)

  obtain ⟨χ_in, hm_pos, hSlice_fam, hDisj_bic, hPunc_bic,
      hCont_χ, hχ_true, hχ_false, hχ_flip⟩ :=
    pecs_compact_cover_sphere_indicator K₁ N_pos Q_buf₁ Φ₁ ι_N B_in B_out
      K_inner_set K_outer_set m S_fam ι_fam_N bic_fam_N U_in U_out
      hInj_ι_N hSep_N hSph hCont_Φ₁ hInj_Φ₁ hCover_Φ₁
      hComp_inner hComp_outer hUnion_K₁ hDisj_io hInter_inner hInter_outer
      hPunc_inner hPunc_outer hPunc_N hDisj_N_bdrybuf

  refine ⟨χ_in, hm_pos, hSlice_fam, hDisj_bic, hPunc_bic,
    hCont_χ, hχ_true, hχ_false, hχ_flip, ?_⟩

  intro j V_in V_out hOpen_Vin hOpen_Vout hDisj_V hCompl_V hBox_Vin hOut_Vout hCol_V

  
  have hSingle_nn : ∀ {a₀ : ℕ} (v i : Fin a₀),
      (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin a₀ → ℝ) i := by
    intro a₀ v i
    by_cases h : i = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

  have hSingle_sum : ∀ {a₀ : ℕ} (v : Fin a₀),
      ∑ i : Fin a₀, (Pi.single v (1 : ℝ) : Fin a₀ → ℝ) i = 1 := by
    intro a₀ v
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
    · intro hv; exact absurd (Finset.mem_univ v) hv

  have hSimp_single : ∀ {a₀ : ℕ} {s : Finset (Fin a₀)} {v : Fin a₀},
      v ∈ s → (Pi.single v (1 : ℝ) : Fin a₀ → ℝ) ∈ zhSimplexCarrier a₀ s := by
    intro a₀ s v hv
    refine ⟨hSingle_nn v, hSingle_sum v, ?_⟩
    intro i hi
    have hne : i ≠ v := fun heq => hi (heq ▸ hv)
    simp [Pi.single_eq_of_ne hne]

  have hPush_single : ∀ {a₀ b₀ : ℕ} (ι : Fin a₀ → Fin b₀) (i : Fin a₀),
      pbtcPushLinear ι (Pi.single i (1 : ℝ)) = Pi.single (ι i) (1 : ℝ) := by
    intro a₀ b₀ ι i
    change (∑ k : Fin a₀, ((Pi.single i (1 : ℝ) : Fin a₀ → ℝ) k) •
        (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ)) =
      (Pi.single (ι i) (1 : ℝ) : Fin b₀ → ℝ)
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi

  have hPush_comp : ∀ {a₀ b₀ c₀ : ℕ} (ι₂ : Fin b₀ → Fin c₀) (ι₁ : Fin a₀ → Fin b₀)
      (u : Fin a₀ → ℝ),
      pbtcPushLinear ι₂ (pbtcPushLinear ι₁ u) = pbtcPushLinear (ι₂ ∘ ι₁) u := by
    intro a₀ b₀ c₀ ι₂ ι₁ u
    change pbtcPushLinear ι₂ (∑ i : Fin a₀, u i • Pi.single (ι₁ i) (1 : ℝ)) =
      ∑ i : Fin a₀, u i • Pi.single (ι₂ (ι₁ i)) (1 : ℝ)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hPush_single]

  have hPush_apply_inj : ∀ {a₀ b₀ : ℕ} {ι : Fin a₀ → Fin b₀},
      Function.Injective ι → ∀ (u : Fin a₀ → ℝ) (i : Fin a₀),
      pbtcPushLinear ι u (ι i) = u i := by
    intro a₀ b₀ ι hι u i
    change (∑ k : Fin a₀, u k • (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ)) (ι i) = u i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hne : ι i ≠ ι k := fun heq => hki (hι heq).symm
      simp [Pi.single_eq_of_ne hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi

  have hPush_inj : ∀ {a₀ b₀ : ℕ} {ι : Fin a₀ → Fin b₀},
      Function.Injective ι → Function.Injective (pbtcPushLinear ι) := by
    intro a₀ b₀ ι hι u v huv
    ext i
    rw [← hPush_apply_inj hι u i, ← hPush_apply_inj hι v i, huv]

  have hPush_not_range_zero : ∀ {a₀ b₀ : ℕ} (ι : Fin a₀ → Fin b₀) (u : Fin a₀ → ℝ)
      {v : Fin b₀}, v ∉ Set.range ι → pbtcPushLinear ι u v = 0 := by
    intro a₀ b₀ ι u v hv
    change (∑ k : Fin a₀, u k • (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ)) v = 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : v ≠ ι k := fun heq => hv ⟨k, heq.symm⟩
    simp [Pi.single_eq_of_ne hne]

  have hPush_simplex_eq : ∀ {a₀ b₀ : ℕ} {ι : Fin a₀ → Fin b₀},
      Function.Injective ι → ∀ (s : Finset (Fin a₀)),
      pbtcPushLinear ι '' zhSimplexCarrier a₀ s = zhSimplexCarrier b₀ (s.image ι) := by
    intro a₀ b₀ ι hι s
    ext w
    constructor
    · rintro ⟨u, ⟨hu0, hu1, hus⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro r
        change (∑ k : Fin a₀, u k • (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ)) r ≥ 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (hu0 k) (hSingle_nn (ι k) r)
      · change ∑ r : Fin b₀,
            (∑ k : Fin a₀, u k • (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ)) r = 1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        calc ∑ k : Fin a₀, ∑ r : Fin b₀, u k * (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ) r
            = ∑ k : Fin a₀, u k * ∑ r : Fin b₀, (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ) r :=
              Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ k : Fin a₀, u k := by simp only [hSingle_sum, mul_one]
          _ = 1 := hu1
      · intro r hr
        change (∑ k : Fin a₀, u k • (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ)) r = 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hks : k ∈ s
        · have hne : r ≠ ι k := fun heq => hr (heq ▸ Finset.mem_image_of_mem ι hks)
          simp [Pi.single_eq_of_ne hne]
        · rw [hus k hks, zero_mul]
    · rintro ⟨hw0, hw1, hws⟩
      let u : Fin a₀ → ℝ := fun k => w (ι k)
      have hus : ∀ k : Fin a₀, k ∉ s → u k = 0 := by
        intro k hks
        refine hws (ι k) ?_
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨k', hk's, heq⟩
        exact hks (hι heq ▸ hk's)
      refine ⟨u, ⟨fun k => hw0 (ι k), ?_, hus⟩, ?_⟩
      · calc ∑ k : Fin a₀, u k
            = ∑ k ∈ s, w (ι k) :=
              (Finset.sum_subset (Finset.subset_univ s) fun k _ hks => hus k hks).symm
          _ = ∑ r ∈ s.image ι, w r :=
              (Finset.sum_image fun x _ y _ hxy => hι hxy).symm
          _ = ∑ r : Fin b₀, w r :=
              Finset.sum_subset (Finset.subset_univ _) fun r _ hrs => hws r hrs
          _ = 1 := hw1
      · ext r
        by_cases hr : r ∈ Set.range ι
        · rcases hr with ⟨k, rfl⟩
          exact hPush_apply_inj hι u k
        · rw [hPush_not_range_zero ι u hr]
          refine (hws r ?_).symm
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
          exact hr ⟨k, rfl⟩

  have hMapTet_finset : ∀ {a₀ b₀ : ℕ} (ι : Fin a₀ → Fin b₀)
      (t : Fin a₀ × Fin a₀ × Fin a₀ × Fin a₀),
      zhTetFinset (pbtcMapTet ι t) = (zhTetFinset t).image ι := by
    intro a₀ b₀ ι t
    ext x
    simp [zhTetFinset, pbtcMapTet]

  have hPush_tetBary : ∀ {a₀ b₀ : ℕ} (ι : Fin a₀ → Fin b₀)
      (t : Fin a₀ × Fin a₀ × Fin a₀ × Fin a₀),
      pbtcPushLinear ι (pecsTetBary a₀ t) = pecsTetBary b₀ (pbtcMapTet ι t) := by
    intro a₀ b₀ ι t
    dsimp only [pecsTetBary, zhTetBaryComb, pbtcMapTet]
    simp only [map_add, map_smul, hPush_single]

  have hCard4_distinct : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    rintro n₀ ⟨a, b, c, d⟩ h4
    dsimp only [zhTetFinset] at h4 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hsub : ({a, c, d} : Finset (Fin n₀)) = {a, a, c, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, c, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin n₀)) = {a, b, a, d} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, a} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin n₀)) = {a, b, b, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, b} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, c} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega

  have hTetBary_mem_pos : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀),
      (zhTetFinset t).card = 4 →
      pecsTetBary n₀ t ∈ zhSimplexCarrier n₀ (zhTetFinset t) ∧
      (∀ v ∈ zhTetFinset t, 0 < pecsTetBary n₀ t v) := by
    intro n₀ t h4
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4_distinct t h4
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      dsimp only [pecsTetBary, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hSingle_nn t.1 i, hSingle_nn t.2.1 i, hSingle_nn t.2.2.1 i, hSingle_nn t.2.2.2 i]
    · dsimp only [pecsTetBary, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSingle_sum]
      norm_num
    · intro i hi
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨hi0, hi1, hi2, hi3⟩
      dsimp only [pecsTetBary, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
        Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
    · intro v hv
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      dsimp only [pecsTetBary, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases hv with rfl | rfl | rfl | rfl
      · simp [Pi.single_eq_same, Pi.single_eq_of_ne h01,
          Pi.single_eq_of_ne h02, Pi.single_eq_of_ne h03]
      · simp [Pi.single_eq_same, Pi.single_eq_of_ne h01.symm,
          Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h13]
      · simp [Pi.single_eq_same, Pi.single_eq_of_ne h02.symm,
          Pi.single_eq_of_ne h12.symm, Pi.single_eq_of_ne h23]
      · simp [Pi.single_eq_same, Pi.single_eq_of_ne h03.symm,
          Pi.single_eq_of_ne h13.symm, Pi.single_eq_of_ne h23.symm]

  have hSimp_seg : ∀ {n₀ : ℕ} {s : Finset (Fin n₀)} {w₁ w₂ : Fin n₀ → ℝ} {α : ℝ},
      w₁ ∈ zhSimplexCarrier n₀ s →
      w₂ ∈ zhSimplexCarrier n₀ s →
      α ∈ Set.Icc (0 : ℝ) 1 →
      (1 - α) • w₁ + α • w₂ ∈ zhSimplexCarrier n₀ s := by
    rintro n₀ s w₁ w₂ α ⟨h1_0, h1_1, h1_s⟩ ⟨h2_0, h2_1, h2_s⟩ ⟨hα0, hα1⟩
    have h1α0 : 0 ≤ 1 - α := by linarith
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg h1α0 (h1_0 i)) (mul_nonneg hα0 (h2_0 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, h1_1, h2_1]
      ring
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1_s i hi, h2_s i hi,
        mul_zero, add_zero]

  have hNodup_filter_eq : ∀ {α : Type} [DecidableEq α] {L : List α} {x : α},
      L.Nodup → x ∈ L → (L.filter (fun y => decide (y = x))).length = 1 := by
    intro α _ L x hnd hx
    induction L with
    | nil => cases hx
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx_as
      · have hEmpty : as.filter (fun y => decide (y = x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          simp only [decide_eq_true_eq]
          rintro rfl
          exact hnd.1 hy
        simp [hEmpty]
      · have hne : a ≠ x := fun hEq => hnd.1 (hEq ▸ hx_as)
        simp [hne, ih hnd.2 hx_as]

  
  have ⟨_, _, _, hBdryN_eq, _, _, _, _, _, hSurf_fam, _, _⟩ := hSep_N
  obtain ⟨hClosed_Sj, _, hInj_ι_Sj, hTris_in_N, _, _, hMaps_bicN, hBic0_N,
      _, _, _, hSlice_s0⟩ := hSurf_fam j

  let Sigma_N : Set (Fin N_pos.n → ℝ) := pbtcPushLinear (ι_fam_N j) '' (S_fam j).carrier
  let Sigma_K : Set (Fin K₁.n → ℝ) := pbtcPushLinear (ι_fam j) '' (S_fam j).carrier

  have hSigK_eq_pushN : pbtcPushLinear ι_N '' Sigma_N = Sigma_K := by
    dsimp only [Sigma_N, Sigma_K, ι_fam]
    rw [← Set.image_comp]
    refine Set.image_congr fun u _ => ?_
    exact hPush_comp ι_N (ι_fam_N j) u

  have hBic0_eq_SigN : bic_fam_N j '' ((S_fam j).carrier ×ˢ {(0 : ℝ)}) = Sigma_N := by
    ext w
    simp only [Sigma_N, Set.mem_image, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨u, s⟩, ⟨hu, rfl⟩, rfl⟩
      exact ⟨u, hu, (hBic0_N u hu).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(u, 0), ⟨hu, rfl⟩, hBic0_N u hu⟩

  have hSigN_sub_intN : Sigma_N ⊆ N_pos.carrier \ N_pos.bdryCarrier := by
    rintro w ⟨u, hu, rfl⟩
    rw [← hBic0_N u hu]
    exact hMaps_bicN ⟨hu, by norm_num, by norm_num⟩

  have hPushN_sub_K₁ : pbtcPushLinear ι_N '' N_pos.carrier ⊆ K₁.carrier := by
    intro w hw
    rw [← hUnion_K₁]
    exact Or.inl (Or.inr hw)

  have hMaps_pushN : Set.MapsTo (pbtcPushLinear ι_N) N_pos.carrier K₁.carrier :=
    fun _ hw => hPushN_sub_K₁ ⟨_, hw, rfl⟩

  have hSigK_sub_K₁ : Sigma_K ⊆ K₁.carrier := by
    rw [← hSigK_eq_pushN]
    exact (Set.image_mono fun _ hw => (hSigN_sub_intN hw).1).trans hPushN_sub_K₁

  
  let Φ_N : (Fin N_pos.n → ℝ) → Torus3 := fun w => Φ₁ (pbtcPushLinear ι_N w)
  have hCont_ΦN : ContinuousOn Φ_N N_pos.carrier :=
    hCont_Φ₁.comp (pbtcPushLinear ι_N).continuous_of_finiteDimensional.continuousOn hMaps_pushN

  obtain ⟨G_in, hOpen_Gin, hEq_Gin⟩ := (continuousOn_iff'.mp hCont_ΦN) V_in hOpen_Vin
  obtain ⟨G_out, hOpen_Gout, hEq_Gout⟩ := (continuousOn_iff'.mp hCont_ΦN) V_out hOpen_Vout

  let W_in : Set (Fin N_pos.n → ℝ) := N_pos.carrier ∩ G_in
  let W_out : Set (Fin N_pos.n → ℝ) := N_pos.carrier ∩ G_out

  have hWin_iff : ∀ w : Fin N_pos.n → ℝ, w ∈ W_in ↔ w ∈ N_pos.carrier ∧ Φ_N w ∈ V_in := by
    intro w
    have hmem : w ∈ G_in ∩ N_pos.carrier ↔ w ∈ Φ_N ⁻¹' V_in ∩ N_pos.carrier := by
      rw [hEq_Gin]
    simpa only [W_in, Set.mem_inter_iff, Set.mem_preimage, and_comm] using hmem

  have hWout_iff : ∀ w : Fin N_pos.n → ℝ, w ∈ W_out ↔ w ∈ N_pos.carrier ∧ Φ_N w ∈ V_out := by
    intro w
    have hmem : w ∈ G_out ∩ N_pos.carrier ↔ w ∈ Φ_N ⁻¹' V_out ∩ N_pos.carrier := by
      rw [hEq_Gout]
    simpa only [W_out, Set.mem_inter_iff, Set.mem_preimage, and_comm] using hmem

  have hDisj_W : Disjoint W_in W_out := by
    rw [Set.disjoint_left]
    intro w hw_in hw_out
    exact Set.disjoint_left.mp hDisj_V ((hWin_iff w).mp hw_in).2 ((hWout_iff w).mp hw_out).2

  have hΦ₁_mem_SigK_iff : ∀ z ∈ K₁.carrier, Φ₁ z ∈ Φ₁ '' Sigma_K ↔ z ∈ Sigma_K := by
    intro z hz
    constructor
    · rintro ⟨z', hz', hEq⟩
      rw [← hInj_Φ₁ (hSigK_sub_K₁ hz') hz hEq]
      exact hz'
    · intro hz'
      exact ⟨z, hz', rfl⟩

  have hCompl_W : N_pos.carrier \ Sigma_N = W_in ∪ W_out := by
    ext w
    constructor
    · rintro ⟨hw_c, hw_not⟩
      have hpush_not : pbtcPushLinear ι_N w ∉ Sigma_K := by
        rw [← hSigK_eq_pushN]
        rintro ⟨w', hw', hEq⟩
        exact hw_not (hPush_inj hInj_ι_N hEq ▸ hw')
      have hΦ_not : Φ_N w ∈ (Φ₁ '' Sigma_K)ᶜ := by
        intro hmem
        exact hpush_not ((hΦ₁_mem_SigK_iff _ (hMaps_pushN hw_c)).mp hmem)
      rw [hCompl_V] at hΦ_not
      rcases hΦ_not with h_in | h_out
      · exact Or.inl ((hWin_iff w).mpr ⟨hw_c, h_in⟩)
      · exact Or.inr ((hWout_iff w).mpr ⟨hw_c, h_out⟩)
    · rintro (hw_in | hw_out)
      · rcases (hWin_iff w).mp hw_in with ⟨hw_c, h_in⟩
        refine ⟨hw_c, fun hw_Sig => ?_⟩
        have h_SigK : Φ_N w ∈ Φ₁ '' Sigma_K :=
          ⟨pbtcPushLinear ι_N w, hSigK_eq_pushN ▸ ⟨w, hw_Sig, rfl⟩, rfl⟩
        have h_compl : Φ_N w ∈ (Φ₁ '' Sigma_K)ᶜ := hCompl_V.symm ▸ Or.inl h_in
        exact h_compl h_SigK
      · rcases (hWout_iff w).mp hw_out with ⟨hw_c, h_out⟩
        refine ⟨hw_c, fun hw_Sig => ?_⟩
        have h_SigK : Φ_N w ∈ Φ₁ '' Sigma_K :=
          ⟨pbtcPushLinear ι_N w, hSigK_eq_pushN ▸ ⟨w, hw_Sig, rfl⟩, rfl⟩
        have h_compl : Φ_N w ∈ (Φ₁ '' Sigma_K)ᶜ := hCompl_V.symm ▸ Or.inr h_out
        exact h_compl h_SigK

  have hCol_W :
      (∀ u ∈ (S_fam j).carrier, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
          bic_fam_N j (u, s) ∈ W_out ∧ bic_fam_N j (u, -s) ∈ W_in) ∨
      (∀ u ∈ (S_fam j).carrier, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
          bic_fam_N j (u, -s) ∈ W_out ∧ bic_fam_N j (u, s) ∈ W_in) := by
    rcases hCol_V with hBranch1 | hBranch2
    · left
      intro u hu s ⟨hs0, hs1⟩
      have hcs_pos : bic_fam_N j (u, s) ∈ N_pos.carrier :=
        (hMaps_bicN ⟨hu, by linarith, by linarith⟩).1
      have hcs_neg : bic_fam_N j (u, -s) ∈ N_pos.carrier :=
        (hMaps_bicN ⟨hu, by linarith, by linarith⟩).1
      rcases hBranch1 u hu s ⟨hs0, hs1⟩ with ⟨hv_out, hv_in⟩
      exact ⟨(hWout_iff _).mpr ⟨hcs_pos, hv_out⟩, (hWin_iff _).mpr ⟨hcs_neg, hv_in⟩⟩
    · right
      intro u hu s ⟨hs0, hs1⟩
      have hcs_pos : bic_fam_N j (u, s) ∈ N_pos.carrier :=
        (hMaps_bicN ⟨hu, by linarith, by linarith⟩).1
      have hcs_neg : bic_fam_N j (u, -s) ∈ N_pos.carrier :=
        (hMaps_bicN ⟨hu, by linarith, by linarith⟩).1
      rcases hBranch2 u hu s ⟨hs0, hs1⟩ with ⟨hv_out, hv_in⟩
      exact ⟨(hWout_iff _).mpr ⟨hcs_neg, hv_out⟩, (hWin_iff _).mpr ⟨hcs_pos, hv_in⟩⟩

  
  obtain ⟨hSide_N, hMult1_N, N_half, ι_H, ι_bdry_H,
      hInj_ι_H, _hInj_bdry_H, hComp_bdry_H, hMan_Nhalf,
      hTets_H_to_N, hTets_N_to_H, hCarr_Nhalf, hBdryStar_H⟩ :=
    pecs_shell_bicollar_half_subcomplex_star_affine ssbc_star_affine_upgrade_and_cut_handle.1
      N_pos B_in B_out m S_fam ι_fam_N bic_fam_N U_in U_out j G_in G_out
      hAff_N hSep_N hOpen_Gin hOpen_Gout hDisj_W hCompl_W hCol_W

  
  have hDisj_inner_SigK : Disjoint K_inner_set Sigma_K := by
    rw [Set.disjoint_left]
    intro w hw_in hw_SigK
    rw [← hSigK_eq_pushN] at hw_SigK
    rcases hw_SigK with ⟨u, hu_SigN, rfl⟩
    have hu_int := hSigN_sub_intN hu_SigN
    have hmem : pbtcPushLinear ι_N u ∈ K_inner_set ∩ (pbtcPushLinear ι_N '' N_pos.carrier) :=
      ⟨hw_in, ⟨u, hu_int.1, rfl⟩⟩
    rw [hInter_inner] at hmem
    rcases hmem with ⟨b, hb_in, hEq⟩
    have hub : u = b := hPush_inj hInj_ι_N hEq.symm
    exact hu_int.2 (hBdryN_eq ▸ Or.inl (hub ▸ hb_in))

  have hDisj_outer_SigK : Disjoint K_outer_set Sigma_K := by
    rw [Set.disjoint_left]
    intro w hw_out hw_SigK
    rw [← hSigK_eq_pushN] at hw_SigK
    rcases hw_SigK with ⟨u, hu_SigN, rfl⟩
    have hu_int := hSigN_sub_intN hu_SigN
    have hmem : pbtcPushLinear ι_N u ∈ K_outer_set ∩ (pbtcPushLinear ι_N '' N_pos.carrier) :=
      ⟨hw_out, ⟨u, hu_int.1, rfl⟩⟩
    rw [hInter_outer] at hmem
    rcases hmem with ⟨b, hb_out, hEq⟩
    have hub : u = b := hPush_inj hInj_ι_N hEq.symm
    exact hu_int.2 (hBdryN_eq ▸ Or.inr (hub ▸ hb_out))

  
  have hBary_not_SigN : ∀ t_N ∈ N_pos.tets, pecsTetBary N_pos.n t_N ∉ Sigma_N := by
    intro t_N ht_N hmem
    have hCard4_N : (zhTetFinset t_N).card = 4 := hAff_N.1.2.2.1 t_N ht_N
    have hb_pos := hTetBary_mem_pos t_N hCard4_N
    have hDisj0 := (hSlice_s0 0 (by simp)).1 t_N ht_N
    rw [hBic0_eq_SigN] at hDisj0
    exact Set.disjoint_left.mp hDisj0 ⟨hb_pos.1, hb_pos.2⟩ hmem

  have hSide_K₁ : ∀ t ∈ K₁.tets,
      pecsTetBary K₁.n t ∉ Sigma_K ∧
      (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
        w ∉ Sigma_K → (Φ₁ w ∈ V_out ↔ Φ₁ (pecsTetBary K₁.n t) ∈ V_out)) := by
    intro t ht
    have hCard4_K : (zhTetFinset t).card = 4 := hMan_K₁.2.2.1 t ht
    have hb_mem : pecsTetBary K₁.n t ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
      (hTetBary_mem_pos t hCard4_K).1
    rcases hTets_tri t ht with ⟨t_N, ht_N, rfl⟩ | hSub_in | hSub_out
    · have hCard4_N : (zhTetFinset t_N).card = 4 := hAff_N.1.2.2.1 t_N ht_N
      have hbN_mem : pecsTetBary N_pos.n t_N ∈ N_pos.carrier :=
        ⟨t_N, ht_N, (hTetBary_mem_pos t_N hCard4_N).1⟩
      have hbK_not : pecsTetBary K₁.n (pbtcMapTet ι_N t_N) ∉ Sigma_K := by
        rw [← hPush_tetBary, ← hSigK_eq_pushN]
        rintro ⟨u, hu, hEq⟩
        exact hBary_not_SigN t_N ht_N (hPush_inj hInj_ι_N hEq ▸ hu)
      refine ⟨hbK_not, ?_⟩
      intro w hw hw_not
      have hw_img : w ∈ pbtcPushLinear ι_N '' zhSimplexCarrier N_pos.n (zhTetFinset t_N) := by
        rwa [hPush_simplex_eq hInj_ι_N, ← hMapTet_finset]
      rcases hw_img with ⟨w_N, hw_N_simp, rfl⟩
      have hw_N_carr : w_N ∈ N_pos.carrier := ⟨t_N, ht_N, hw_N_simp⟩
      have hw_N_not : w_N ∉ Sigma_N := by
        intro hw_SigN
        exact hw_not (hSigK_eq_pushN ▸ ⟨w_N, hw_SigN, rfl⟩)
      have hIff_N := hSide_N t_N ht_N w_N hw_N_simp hw_N_not
      rw [← hPush_tetBary]
      calc Φ₁ (pbtcPushLinear ι_N w_N) ∈ V_out
          ↔ w_N ∈ W_out :=
            ⟨fun h => (hWout_iff w_N).mpr ⟨hw_N_carr, h⟩,
             fun h => ((hWout_iff w_N).mp h).2⟩
        _ ↔ pecsTetBary N_pos.n t_N ∈ W_out := hIff_N
        _ ↔ Φ₁ (pbtcPushLinear ι_N (pecsTetBary N_pos.n t_N)) ∈ V_out :=
            ⟨fun h => ((hWout_iff _).mp h).2,
             fun h => (hWout_iff _).mpr ⟨hbN_mem, h⟩⟩
    · have hDisj_t : Disjoint (zhSimplexCarrier K₁.n (zhTetFinset t)) Sigma_K :=
        hDisj_inner_SigK.mono_left hSub_in
      refine ⟨fun hb_Sig => Set.disjoint_left.mp hDisj_t hb_mem hb_Sig, ?_⟩
      intro w hw _
      let seg : ℝ → (Fin K₁.n → ℝ) := fun α => (1 - α) • w + α • pecsTetBary K₁.n t
      have hSeg_cont : Continuous seg :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hSeg_maps : Set.MapsTo seg (Set.Icc (0 : ℝ) 1) K₁.carrier :=
        fun α hα => ⟨t, ht, hSimp_seg hw hb_mem hα⟩
      let γ : ℝ → Torus3 := Φ₁ ∘ seg
      have hCont_γ : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
        hCont_Φ₁.comp hSeg_cont.continuousOn hSeg_maps
      have hPre_γ : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
        isPreconnected_Icc.image γ hCont_γ
      have hSub_γ : γ '' Set.Icc (0 : ℝ) 1 ⊆ V_in ∪ V_out := by
        rintro _ ⟨α, hα, rfl⟩
        have hz_simp : seg α ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
          hSimp_seg hw hb_mem hα
        have hz_not : seg α ∉ Sigma_K := Set.disjoint_left.mp hDisj_t hz_simp
        have hΦ_not : Φ₁ (seg α) ∈ (Φ₁ '' Sigma_K)ᶜ :=
          fun hm => hz_not ((hΦ₁_mem_SigK_iff (seg α) ⟨t, ht, hz_simp⟩).mp hm)
        rwa [hCompl_V] at hΦ_not
      have hγ0 : γ 0 = Φ₁ w := by dsimp [γ, seg]; simp
      have hγ1 : γ 1 = Φ₁ (pecsTetBary K₁.n t) := by dsimp [γ, seg]; simp
      have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have h1_icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      constructor
      · intro hw_out
        have hSub_outV : γ '' Set.Icc (0 : ℝ) 1 ⊆ V_out :=
          IsPreconnected.subset_right_of_subset_union hOpen_Vin hOpen_Vout hDisj_V hSub_γ
            ⟨Φ₁ w, ⟨0, h0_icc, hγ0⟩, hw_out⟩ hPre_γ
        exact hSub_outV ⟨1, h1_icc, hγ1⟩
      · intro hb_out
        have hSub_outV : γ '' Set.Icc (0 : ℝ) 1 ⊆ V_out :=
          IsPreconnected.subset_right_of_subset_union hOpen_Vin hOpen_Vout hDisj_V hSub_γ
            ⟨Φ₁ (pecsTetBary K₁.n t), ⟨1, h1_icc, hγ1⟩, hb_out⟩ hPre_γ
        exact hSub_outV ⟨0, h0_icc, hγ0⟩
    · have hDisj_t : Disjoint (zhSimplexCarrier K₁.n (zhTetFinset t)) Sigma_K :=
        hDisj_outer_SigK.mono_left hSub_out
      refine ⟨fun hb_Sig => Set.disjoint_left.mp hDisj_t hb_mem hb_Sig, ?_⟩
      intro w hw _
      let seg : ℝ → (Fin K₁.n → ℝ) := fun α => (1 - α) • w + α • pecsTetBary K₁.n t
      have hSeg_cont : Continuous seg :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hSeg_maps : Set.MapsTo seg (Set.Icc (0 : ℝ) 1) K₁.carrier :=
        fun α hα => ⟨t, ht, hSimp_seg hw hb_mem hα⟩
      let γ : ℝ → Torus3 := Φ₁ ∘ seg
      have hCont_γ : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
        hCont_Φ₁.comp hSeg_cont.continuousOn hSeg_maps
      have hPre_γ : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
        isPreconnected_Icc.image γ hCont_γ
      have hSub_γ : γ '' Set.Icc (0 : ℝ) 1 ⊆ V_in ∪ V_out := by
        rintro _ ⟨α, hα, rfl⟩
        have hz_simp : seg α ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
          hSimp_seg hw hb_mem hα
        have hz_not : seg α ∉ Sigma_K := Set.disjoint_left.mp hDisj_t hz_simp
        have hΦ_not : Φ₁ (seg α) ∈ (Φ₁ '' Sigma_K)ᶜ :=
          fun hm => hz_not ((hΦ₁_mem_SigK_iff (seg α) ⟨t, ht, hz_simp⟩).mp hm)
        rwa [hCompl_V] at hΦ_not
      have hγ0 : γ 0 = Φ₁ w := by dsimp [γ, seg]; simp
      have hγ1 : γ 1 = Φ₁ (pecsTetBary K₁.n t) := by dsimp [γ, seg]; simp
      have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have h1_icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      constructor
      · intro hw_out
        have hSub_outV : γ '' Set.Icc (0 : ℝ) 1 ⊆ V_out :=
          IsPreconnected.subset_right_of_subset_union hOpen_Vin hOpen_Vout hDisj_V hSub_γ
            ⟨Φ₁ w, ⟨0, h0_icc, hγ0⟩, hw_out⟩ hPre_γ
        exact hSub_outV ⟨1, h1_icc, hγ1⟩
      · intro hb_out
        have hSub_outV : γ '' Set.Icc (0 : ℝ) 1 ⊆ V_out :=
          IsPreconnected.subset_right_of_subset_union hOpen_Vin hOpen_Vout hDisj_V hSub_γ
            ⟨Φ₁ (pecsTetBary K₁.n t), ⟨1, h1_icc, hγ1⟩, hb_out⟩ hPre_γ
        exact hSub_outV ⟨0, h0_icc, hγ0⟩

  
  let keep : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool :=
    fun t => @decide (Φ₁ (pecsTetBary K₁.n t) ∈ V_out) (Classical.propDecidable _)
  let ι_NH : Fin N_half.n → Fin K₁.n := ι_N ∘ ι_H
  let B_buf₁ : Set (Fin K₁.n → ℝ) :=
    {w : Fin K₁.n → ℝ | ∃ t ∈ Q_buf₁, w ∈ zhSimplexCarrier K₁.n (zhTetFinset t)}

  have hKeep_iff : ∀ t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      keep t = true ↔ Φ₁ (pecsTetBary K₁.n t) ∈ V_out := by
    intro t
    dsimp only [keep]
    exact (@decide_eq_true_eq _ (Classical.propDecidable _)).to_iff

  have hKept_not_Vin : ∀ t ∈ K₁.tets, keep t = true →
      ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t), Φ₁ w ∈ V_inᶜ := by
    intro t ht hkt w hw h_in
    by_cases hw_Sig : w ∈ Sigma_K
    · have h_compl : Φ₁ w ∈ (Φ₁ '' Sigma_K)ᶜ := hCompl_V.symm ▸ Or.inl h_in
      exact h_compl ⟨w, hw_Sig, rfl⟩
    · have hw_out : Φ₁ w ∈ V_out :=
        ((hSide_K₁ t ht).2 w hw hw_Sig).mpr ((hKeep_iff t).mp hkt)
      exact Set.disjoint_left.mp hDisj_V h_in hw_out

  have hInj_ιS : Function.Injective (ι_fam j) := hInj_ι_N.comp hInj_ι_Sj
  have hInj_ιNH : Function.Injective ι_NH := hInj_ι_N.comp hInj_ι_H
  have hComp_bdry_NH : ∀ u : Fin (S_fam j).n, ι_NH (ι_bdry_H u) = ι_fam j u :=
    fun u => congrArg ι_N (hComp_bdry_H u)

  have hDisj_SigK_Bbuf : Disjoint Sigma_K B_buf₁ := by
    have hSub1 : Sigma_K ⊆ pbtcPushLinear ι_N '' N_pos.carrier := by
      rw [← hSigK_eq_pushN]
      exact Set.image_mono fun _ hw => (hSigN_sub_intN hw).1
    exact (hDisj_N_bdrybuf.mono_left hSub1).mono_right Set.subset_union_right

  have hKeep_Bbuf : ∀ t ∈ K₁.tets,
      (zhSimplexCarrier K₁.n (zhTetFinset t) ∩ B_buf₁).Nonempty → keep t = true := by
    rintro t ht ⟨w, hw_t, t_q, ht_q, hw_q⟩
    have hnot_14 : Φ₁ w ∉ pbtcOpenPuncture3 (1 / 4) := hBuf_out t_q ht_q w hw_q
    have hnot_13 : Φ₁ w ∈ (pbtcOpenPuncture3 (13 / 64))ᶜ := by
      rintro ⟨x, hx, hproj⟩
      exact hnot_14 ⟨x, fun i => lt_of_lt_of_le (hx i) (by norm_num), hproj⟩
    have hw_out : Φ₁ w ∈ V_out := hOut_Vout hnot_13
    have hw_not_Sig : w ∉ Sigma_K :=
      fun hw_Sig => Set.disjoint_left.mp hDisj_SigK_Bbuf hw_Sig ⟨t_q, ht_q, hw_q⟩
    exact (hKeep_iff t).mpr (((hSide_K₁ t ht).2 w hw_t hw_not_Sig).mp hw_out)

  have hKeep_disj_bdry : ∀ t ∈ K₁.tets, keep t = true →
      Disjoint (zhSimplexCarrier K₁.n (zhTetFinset t)) K₁.bdryCarrier := by
    intro t ht hkt
    rw [Set.disjoint_left]
    intro w hw_t hw_bdry
    have h_not_in : Φ₁ w ∈ V_inᶜ := hKept_not_Vin t ht hkt w hw_t
    have h_punc : Φ₁ w ∈ pbtcOpenPuncture3 (1 / 16) := (hBdry_Φ₁ ⟨w, hw_bdry, rfl⟩).1
    rcases h_punc with ⟨x, hx, hproj⟩
    have h_box : Φ₁ w ∈ punctureBox3 (1 / 16) := ⟨x, fun i => le_of_lt (hx i), hproj⟩
    exact h_not_in (hBox_Vin h_box)

  have hKeep_face_trans : ∀ t ∈ K₁.tets, keep t = true →
      ∀ f_K : Finset (Fin K₁.n), f_K.card = 3 → f_K ⊆ zhTetFinset t →
        ¬ (zhSimplexCarrier K₁.n f_K ⊆ Sigma_K) →
        ∀ t' ∈ K₁.tets, f_K ⊆ zhTetFinset t' → keep t' = true := by
    intro t ht hkt f_K _ hf_t hnot_sub t' ht' hf_t'
    obtain ⟨w, hw_f, hw_not_Sig⟩ := Set.not_subset.mp hnot_sub
    have hw_t : w ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
      ⟨hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i fun hif => hi (hf_t hif)⟩
    have hw_t' : w ∈ zhSimplexCarrier K₁.n (zhTetFinset t') :=
      ⟨hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i fun hif => hi (hf_t' hif)⟩
    have hw_out : Φ₁ w ∈ V_out :=
      ((hSide_K₁ t ht).2 w hw_t hw_not_Sig).mpr ((hKeep_iff t).mp hkt)
    exact (hKeep_iff t').mpr (((hSide_K₁ t' ht').2 w hw_t' hw_not_Sig).mp hw_out)

  have hTet_hit_SigK_is_N : ∀ t ∈ K₁.tets,
      (zhSimplexCarrier K₁.n (zhTetFinset t) ∩ Sigma_K).Nonempty →
      ∃ t_N ∈ N_pos.tets, t = pbtcMapTet ι_N t_N := by
    rintro t ht ⟨w, hw_t, hw_Sig⟩
    rcases hTets_tri t ht with hN | hIn | hOut
    · exact hN
    · exact False.elim (Set.disjoint_left.mp hDisj_inner_SigK (hIn hw_t) hw_Sig)
    · exact False.elim (Set.disjoint_left.mp hDisj_outer_SigK (hOut hw_t) hw_Sig)

  have hKeep_mapTet_iff : ∀ t_N ∈ N_pos.tets,
      keep (pbtcMapTet ι_N t_N) = true ↔ pecsTetBary N_pos.n t_N ∈ W_out := by
    intro t_N ht_N
    have hb_carr : pecsTetBary N_pos.n t_N ∈ N_pos.carrier :=
      ⟨t_N, ht_N, (hTetBary_mem_pos t_N (hAff_N.1.2.2.1 t_N ht_N)).1⟩
    rw [hKeep_iff, ← hPush_tetBary]
    exact ⟨fun h => (hWout_iff _).mpr ⟨hb_carr, h⟩, fun h => ((hWout_iff _).mp h).2⟩

  have hMult1_K₁ : ∀ f_K : Finset (Fin K₁.n), f_K.card = 3 →
      zhSimplexCarrier K₁.n f_K ⊆ Sigma_K →
      (∃ t ∈ K₁.tets, keep t = true ∧ f_K ⊆ zhTetFinset t) →
      (K₁.tets.filter (fun t' => keep t' && decide (f_K ⊆ zhTetFinset t'))).length = 1 := by
    rintro f_K hf_card hf_sub ⟨t_wit, ht_wit, _, hf_wit⟩
    have hf_ne : f_K.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hf_ne
    have hv₀_Sig : Pi.single v₀ (1 : ℝ) ∈ Sigma_K := hf_sub (hSimp_single hv₀)
    have hf_range : ∀ v ∈ f_K, v ∈ Set.range ι_N := by
      intro v hv
      have hv_Sig : Pi.single v (1 : ℝ) ∈ pbtcPushLinear ι_N '' Sigma_N :=
        hSigK_eq_pushN.symm ▸ hf_sub (hSimp_single hv)
      rcases hv_Sig with ⟨u, _, hEq⟩
      by_contra hnr
      have h0 : pbtcPushLinear ι_N u v = 0 := hPush_not_range_zero ι_N u hnr
      rw [hEq] at h0
      simp at h0
    let f_N : Finset (Fin N_pos.n) := Finset.univ.filter (fun u_N => ι_N u_N ∈ f_K)
    have hf_N_img : f_N.image ι_N = f_K := by
      ext v
      simp only [f_N, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨u_N, hu, hEq⟩ => hEq ▸ hu, fun hv => ?_⟩
      rcases hf_range v hv with ⟨u_N, rfl⟩
      exact ⟨u_N, hv, rfl⟩
    have hf_N_card : f_N.card = 3 := by
      have hEq : (f_N.image ι_N).card = f_N.card := Finset.card_image_of_injective f_N hInj_ι_N
      rw [hf_N_img] at hEq
      omega
    have hf_N_sub : zhSimplexCarrier N_pos.n f_N ⊆ Sigma_N := by
      intro w_N hw_N
      have hpush : pbtcPushLinear ι_N w_N ∈ pbtcPushLinear ι_N '' Sigma_N := by
        rw [hSigK_eq_pushN]
        refine hf_sub ?_
        rw [← hf_N_img, ← hPush_simplex_eq hInj_ι_N]
        exact ⟨w_N, hw_N, rfl⟩
      rcases hpush with ⟨u_N, hu_N, hEq⟩
      exact hPush_inj hInj_ι_N hEq ▸ hu_N
    have hf_sub_map_iff : ∀ t_N : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n × Fin N_pos.n,
        f_K ⊆ zhTetFinset (pbtcMapTet ι_N t_N) ↔ f_N ⊆ zhTetFinset t_N := by
      intro t_N
      rw [← hf_N_img, hMapTet_finset]
      constructor
      · intro hsub u_N hu_N
        have hmem := hsub (Finset.mem_image_of_mem ι_N hu_N)
        rcases Finset.mem_image.mp hmem with ⟨u', hu', hEq⟩
        exact hInj_ι_N hEq ▸ hu'
      · exact Finset.image_subset_image
    obtain ⟨t_N0, ht_N0, rfl⟩ := hTet_hit_SigK_is_N t_wit ht_wit
      ⟨Pi.single v₀ 1, hSimp_single (hf_wit hv₀), hv₀_Sig⟩
    have hf_N_t0 : f_N ⊆ zhTetFinset t_N0 := (hf_sub_map_iff t_N0).mp hf_wit
    have hLen1_N := hMult1_N f_N hf_N_card hf_N_sub ⟨t_N0, ht_N0, hf_N_t0⟩
    obtain ⟨t_N_star, hFilter_N_eq⟩ := List.length_eq_one_iff.mp hLen1_N
    have hStar_mem : t_N_star ∈ N_pos.tets.filter (fun t_N =>
        @decide (pecsTetBary N_pos.n t_N ∈ W_out) (Classical.propDecidable _) &&
        decide (f_N ⊆ zhTetFinset t_N)) := by
      rw [hFilter_N_eq]; simp
    rw [List.mem_filter] at hStar_mem
    have ht_N_star : t_N_star ∈ N_pos.tets := hStar_mem.1
    have hStar_bary : pecsTetBary N_pos.n t_N_star ∈ W_out := by
      have h1 := (Bool.and_eq_true _ _).mp hStar_mem.2
      exact @of_decide_eq_true _ (Classical.propDecidable _) h1.1
    have hStar_sub : f_N ⊆ zhTetFinset t_N_star := by
      have h1 := (Bool.and_eq_true _ _).mp hStar_mem.2
      exact of_decide_eq_true h1.2
    let t_K_star := pbtcMapTet ι_N t_N_star
    have ht_K_star : t_K_star ∈ K₁.tets := hTets_N_K₁ t_N_star ht_N_star
    have hFilter_congr : K₁.tets.filter (fun t' => keep t' && decide (f_K ⊆ zhTetFinset t')) =
        K₁.tets.filter (fun t' => decide (t' = t_K_star)) := by
      refine List.filter_congr fun t' ht' => ?_
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hkt', hf_t'⟩
        obtain ⟨t_N, ht_N, rfl⟩ := hTet_hit_SigK_is_N t' ht'
          ⟨Pi.single v₀ 1, hSimp_single (hf_t' hv₀), hv₀_Sig⟩
        have hBary_N : pecsTetBary N_pos.n t_N ∈ W_out :=
          (hKeep_mapTet_iff t_N ht_N).mp hkt'
        have hf_tN : f_N ⊆ zhTetFinset t_N := (hf_sub_map_iff t_N).mp hf_t'
        have hmem_filt : t_N ∈ N_pos.tets.filter (fun x =>
            @decide (pecsTetBary N_pos.n x ∈ W_out) (Classical.propDecidable _) &&
            decide (f_N ⊆ zhTetFinset x)) := by
          rw [List.mem_filter]
          refine ⟨ht_N, Bool.and_eq_true _ _ |>.mpr ⟨?_, decide_eq_true hf_tN⟩⟩
          exact @decide_eq_true _ (Classical.propDecidable _) hBary_N
        rw [hFilter_N_eq, List.mem_singleton] at hmem_filt
        subst hmem_filt
        rfl
      · rintro rfl
        exact ⟨(hKeep_mapTet_iff t_N_star ht_N_star).mpr hStar_bary,
          (hf_sub_map_iff t_N_star).mpr hStar_sub⟩
    rw [hFilter_congr]
    exact hNodup_filter_eq (List.Nodup.of_map zhTetFinset hMan_K₁.2.1) ht_K_star

  have hSurf_tris_kept : ∀ f_S ∈ (S_fam j).tris,
      ∃ t ∈ K₁.tets, keep t = true ∧ (pbtcTriFinset f_S).image (ι_fam j) ⊆ zhTetFinset t := by
    intro f_S hf_S
    let f_N : Finset (Fin N_pos.n) := (pbtcTriFinset f_S).image (ι_fam_N j)
    have hf_S_card : (pbtcTriFinset f_S).card = 3 := hClosed_Sj.2.2.1 f_S hf_S
    have hf_N_card : f_N.card = 3 := by
      dsimp only [f_N]
      rw [Finset.card_image_of_injective _ hInj_ι_Sj]
      exact hf_S_card
    have hf_N_sub : zhSimplexCarrier N_pos.n f_N ⊆ Sigma_N := by
      dsimp only [f_N]
      rw [← hPush_simplex_eq hInj_ι_Sj]
      exact Set.image_mono fun u hu => ⟨f_S, hf_S, hu⟩
    have hLen1 := hMult1_N f_N hf_N_card hf_N_sub (hTris_in_N f_S hf_S)
    obtain ⟨t_N, hEq⟩ := List.length_eq_one_iff.mp hLen1
    have ht_mem : t_N ∈ N_pos.tets.filter (fun x =>
        @decide (pecsTetBary N_pos.n x ∈ W_out) (Classical.propDecidable _) &&
        decide (f_N ⊆ zhTetFinset x)) := by
      rw [hEq]; simp
    rw [List.mem_filter] at ht_mem
    have h1 := (Bool.and_eq_true _ _).mp ht_mem.2
    have hBary : pecsTetBary N_pos.n t_N ∈ W_out :=
      @of_decide_eq_true _ (Classical.propDecidable _) h1.1
    have hSub : f_N ⊆ zhTetFinset t_N := of_decide_eq_true h1.2
    refine ⟨pbtcMapTet ι_N t_N, hTets_N_K₁ t_N ht_mem.1,
      (hKeep_mapTet_iff t_N ht_mem.1).mpr hBary, ?_⟩
    rw [hMapTet_finset]
    have hImgEq : (pbtcTriFinset f_S).image (ι_fam j) = f_N.image ι_N := by
      dsimp only [f_N, ι_fam]
      rw [Finset.image_image]
    rw [hImgEq]
    exact Finset.image_subset_image hSub

  have hKeep_vert_trans : ∀ t ∈ K₁.tets, keep t = true →
      ∀ v_K ∈ zhTetFinset t, v_K ∉ Set.range (ι_fam j) →
        ∀ t' ∈ K₁.tets, v_K ∈ zhTetFinset t' → keep t' = true := by
    intro t ht hkt v_K hv_t hv_nr t' ht' hv_t'
    have hv_not_Sig : Pi.single v_K (1 : ℝ) ∉ Sigma_K := by
      rintro ⟨u, _, hEq⟩
      have h0 : pbtcPushLinear (ι_fam j) u v_K = 0 := hPush_not_range_zero (ι_fam j) u hv_nr
      rw [hEq] at h0
      simp at h0
    have hv_out : Φ₁ (Pi.single v_K 1) ∈ V_out :=
      ((hSide_K₁ t ht).2 (Pi.single v_K 1) (hSimp_single hv_t) hv_not_Sig).mpr
        ((hKeep_iff t).mp hkt)
    exact (hKeep_iff t').mpr
      (((hSide_K₁ t' ht').2 (Pi.single v_K 1) (hSimp_single hv_t') hv_not_Sig).mp hv_out)

  have hMapTet_comp : ∀ {a₀ b₀ c₀ : ℕ} (g : Fin b₀ → Fin c₀) (f : Fin a₀ → Fin b₀)
      (t : Fin a₀ × Fin a₀ × Fin a₀ × Fin a₀),
      pbtcMapTet (g ∘ f) t = pbtcMapTet g (pbtcMapTet f t) :=
    fun _ _ _ => rfl

  have hNhalf_kept : ∀ t_H ∈ N_half.tets,
      pbtcMapTet ι_NH t_H ∈ K₁.tets ∧ keep (pbtcMapTet ι_NH t_H) = true := by
    intro t_H ht_H
    rcases hTets_H_to_N t_H ht_H with ⟨ht_N, hb_N⟩
    rw [hMapTet_comp]
    exact ⟨hTets_N_K₁ _ ht_N, (hKeep_mapTet_iff _ ht_N).mpr hb_N⟩

  have hBdry_star_K₁ : ∀ u₀ : Fin (S_fam j).n,
      (∀ t ∈ K₁.tets, keep t = true → ι_fam j u₀ ∈ zhTetFinset t →
        ∃ t_H ∈ N_half.tets, pbtcMapTet ι_NH t_H = t) ∧
      (∃ f_H : Finset (Fin N_half.n), N_half.isBdryFace f_H ∧ ι_bdry_H u₀ ∈ f_H) ∧
      N_half.closedStar (ι_bdry_H u₀) ∩ N_half.bdryCarrier =
        {z ∈ N_half.closedStar (ι_bdry_H u₀) | pbtcPushLinear ι_NH z ∈ Sigma_K} := by
    intro u₀
    refine ⟨?_, (hBdryStar_H u₀).1, ?_⟩
    · intro t ht hkt hu₀_t
      obtain ⟨f_S, hf_S, hu₀_f⟩ := hClosed_Sj.2.2.2.1 u₀
      have hu₀_carr : Pi.single u₀ (1 : ℝ) ∈ (S_fam j).carrier :=
        ⟨f_S, hf_S, hSimp_single hu₀_f⟩
      have hv_SigK : Pi.single (ι_fam j u₀) (1 : ℝ) ∈ Sigma_K :=
        ⟨Pi.single u₀ 1, hu₀_carr, hPush_single (ι_fam j) u₀⟩
      obtain ⟨t_N, ht_N, rfl⟩ := hTet_hit_SigK_is_N t ht
        ⟨Pi.single (ι_fam j u₀) 1, hSimp_single hu₀_t, hv_SigK⟩
      have hb_N : pecsTetBary N_pos.n t_N ∈ W_out := (hKeep_mapTet_iff t_N ht_N).mp hkt
      obtain ⟨t_H, ht_H, rfl⟩ := hTets_N_to_H t_N ht_N hb_N
      exact ⟨t_H, ht_H, rfl⟩
    · rw [(hBdryStar_H u₀).2]
      ext z
      simp only [Set.mem_sep_iff]
      refine and_congr_right fun _ => ?_
      rw [← hSigK_eq_pushN]
      dsimp only [ι_NH]
      rw [← hPush_comp]
      exact ⟨fun h => ⟨pbtcPushLinear ι_H z, h, rfl⟩,
        fun ⟨y, hy, hEq⟩ => hPush_inj hInj_ι_N hEq ▸ hy⟩

  
  obtain ⟨M_ext, ι_ext, ι_bdry, hInj_ext, hInj_bdry, hComp_bdry, hMan_Mext,
      hCarr_Mext, hBdry_Mext, hBuf_Mext⟩ :=
    pbtc_filtered_submanifold_and_buffer_restriction K₁ N_half Q_buf₁ t₀₁ ψ_buf₁ φ_buf₁ A_t0
      (S_fam j) (ι_fam j) ι_NH ι_bdry_H keep
      hMan_K₁ hBuf_K₁ hClosed_Sj hInj_ιS hInj_ιNH hComp_bdry_NH hMan_Nhalf
      hDisj_SigK_Bbuf hKeep_Bbuf hKeep_disj_bdry hKeep_face_trans hMult1_K₁
      hSurf_tris_kept hKeep_vert_trans hNhalf_kept hBdry_star_K₁

  refine ⟨M_ext, ι_ext, ι_bdry, hInj_ext, hInj_bdry, hComp_bdry, hMan_Mext,
    ?_, hBdry_Mext, hBuf_Mext⟩

  
  rw [hCarr_Mext]
  ext w
  constructor
  · rintro ⟨t, ht, hkt, hw_t⟩
    exact ⟨⟨t, ht, hw_t⟩, hKept_not_Vin t ht hkt w hw_t⟩
  · rintro ⟨hw_carr, hw_not_in⟩
    by_cases hw_Sig : w ∈ Sigma_K
    · rw [← hSigK_eq_pushN] at hw_Sig
      rcases hw_Sig with ⟨w_N, hw_SigN, rfl⟩
      have hw_Nhalf : w_N ∈ pbtcPushLinear ι_H '' N_half.carrier := by
        rw [hCarr_Nhalf]
        exact Or.inr hw_SigN
      rcases hw_Nhalf with ⟨z_H, ⟨t_H, ht_H, hz_H⟩, rfl⟩
      rcases hNhalf_kept t_H ht_H with ⟨ht_NH, hk_NH⟩
      refine ⟨pbtcMapTet ι_NH t_H, ht_NH, hk_NH, ?_⟩
      dsimp only [ι_NH]
      rw [hPush_comp, hMapTet_finset, ← hPush_simplex_eq hInj_ιNH]
      exact ⟨z_H, hz_H, rfl⟩
    · rcases hw_carr with ⟨t, ht, hw_t⟩
      have hΦ_not_Sig : Φ₁ w ∈ (Φ₁ '' Sigma_K)ᶜ :=
        fun hm => hw_Sig ((hΦ₁_mem_SigK_iff w ⟨t, ht, hw_t⟩).mp hm)
      rw [hCompl_V] at hΦ_not_Sig
      rcases hΦ_not_Sig with h_in | h_out
      · exact False.elim (hw_not_in h_in)
      · have hkt : keep t = true :=
          (hKeep_iff t).mpr (((hSide_K₁ t ht).2 w hw_t hw_Sig).mp h_out)
        exact ⟨t, ht, hkt, hw_t⟩


theorem punctured_end_compression_to_sphere_submanifold_ext : ∀ (K₀ : ZHCombMan3)
      (Q_buf : List (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)
      (ψ_buf : R3 → (Fin K₀.n → ℝ))
      (φ_buf : (Fin K₀.n → ℝ) → R3)
      (A_t0 : R3 →ᵃ[ℝ] R3)
      (Φ₀ : (Fin K₀.n → ℝ) → Torus3)
      (Φ₀_inv : Torus3 → (Fin K₀.n → ℝ)),
      ZHCombLoopDiskProp →
      IsZHOrientablePLMan3 K₀ →
      IsPBTCValidBuffer K₀ Q_buf t₀ ψ_buf φ_buf A_t0 →
      ContinuousOn Φ₀ K₀.carrier →
      ContinuousOn Φ₀_inv (Φ₀ '' K₀.carrier) →
      Set.MapsTo Φ₀_inv (Φ₀ '' K₀.carrier) K₀.carrier →
      (∀ w ∈ K₀.carrier, Φ₀_inv (Φ₀ w) = w) →
      (∀ p ∈ Φ₀ '' K₀.carrier, Φ₀ (Φ₀_inv p) = p) →
      Φ₀ '' K₀.bdryCarrier ⊆ pbtcOpenPuncture3 (1 / 16) \ punctureBox3 (3 / 64) →
      (pbtcOpenPuncture3 (1 / 16))ᶜ ⊆ Φ₀ '' (K₀.carrier \ K₀.bdryCarrier) →
      (∀ t ∈ Q_buf, ∀ w ∈ zhSimplexCarrier K₀.n (zhTetFinset t),
        Φ₀ w ∉ pbtcOpenPuncture3 (1 / 4)) →
      ∃ (K₁ : ZHCombMan3)
        (ι₀ : Fin K₀.n → Fin K₁.n)
        (π₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ))
        (m : ℕ)
        (S_fam : Fin m → PBTCCombSurf2)
        (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin K₁.n)
        (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin K₁.n → ℝ))
        (χ_in : Torus3 → Bool),
        let Q_buf₁ := Q_buf.map (pbtcMapTet ι₀)
        let t₀₁ := pbtcMapTet ι₀ t₀
        let ψ_buf₁ := pbtcPushLinear ι₀ ∘ ψ_buf
        let Φ₁ := Φ₀ ∘ π₁
        0 < m ∧
        Function.Injective ι₀ ∧
        (∀ v : Fin K₀.n, π₁ (Pi.single (ι₀ v) 1) = Pi.single v 1) ∧
        IsZHOrientablePLMan3 K₁ ∧
        ContinuousOn Φ₁ K₁.carrier ∧
        Set.InjOn Φ₁ K₁.carrier ∧
        Φ₁ '' K₁.carrier = Φ₀ '' K₀.carrier ∧
        Φ₁ '' K₁.bdryCarrier = Φ₀ '' K₀.bdryCarrier ∧
        (∃ φ_buf₁ : (Fin K₁.n → ℝ) → R3, IsPBTCValidBuffer K₁ Q_buf₁ t₀₁ ψ_buf₁ φ_buf₁ A_t0) ∧
        (∀ j : Fin m, IsPBTCSphereSliceIn K₁ Q_buf₁ (S_fam j) (ι_fam j) (bic_fam j)) ∧
        (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
          Disjoint (bic_fam j₁ '' ((S_fam j₁).carrier ×ˢ Set.Icc (-1 : ℝ) 1))
                   (bic_fam j₂ '' ((S_fam j₂).carrier ×ˢ Set.Icc (-1 : ℝ) 1))) ∧
        (∀ j : Fin m,
          Φ₁ '' (bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1)) ⊆
            pbtcOpenPuncture3 (13 / 64) \ punctureBox3 (1 / 16)) ∧
        ContinuousOn χ_in
          (pbtcOpenPuncture3 (1 / 4) \
            ⋃ j : Fin m, Φ₁ '' (pbtcPushLinear (ι_fam j) '' (S_fam j).carrier)) ∧
        (∀ p ∈ punctureBox3 (1 / 16), χ_in p = true) ∧
        (∀ p ∈ pbtcOpenPuncture3 (1 / 4) \ pbtcOpenPuncture3 (13 / 64), χ_in p = false) ∧
        (∀ j : Fin m, ∀ u ∈ (S_fam j).carrier,
          χ_in (Φ₁ (bic_fam j (u, -1))) = !χ_in (Φ₁ (bic_fam j (u, 1)))) ∧
        (∀ (j : Fin m) (V_in V_out : Set Torus3),
          IsOpen V_in →
          IsOpen V_out →
          Disjoint V_in V_out →
          (Φ₁ '' (pbtcPushLinear (ι_fam j) '' (S_fam j).carrier))ᶜ = V_in ∪ V_out →
          punctureBox3 (1 / 16) ⊆ V_in →
          (pbtcOpenPuncture3 (13 / 64))ᶜ ⊆ V_out →
          ((∀ u ∈ (S_fam j).carrier, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
              Φ₁ (bic_fam j (u, s)) ∈ V_out ∧ Φ₁ (bic_fam j (u, -s)) ∈ V_in) ∨
           (∀ u ∈ (S_fam j).carrier, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
              Φ₁ (bic_fam j (u, -s)) ∈ V_out ∧ Φ₁ (bic_fam j (u, s)) ∈ V_in)) →
          ∃ (M_ext : ZHCombMan3)
            (ι_ext : Fin M_ext.n → Fin K₁.n)
            (ι_bdry : Fin (S_fam j).n → Fin M_ext.n),
            Function.Injective ι_ext ∧
            Function.Injective ι_bdry ∧
            (∀ u : Fin (S_fam j).n, ι_ext (ι_bdry u) = ι_fam j u) ∧
            IsZHOrientablePLMan3 M_ext ∧
            pbtcPushLinear ι_ext '' M_ext.carrier = {w ∈ K₁.carrier | Φ₁ w ∈ V_inᶜ} ∧
            pbtcPushLinear ι_bdry '' (S_fam j).carrier = M_ext.bdryCarrier ∧
            (∃ Q_ext t_ext ψ_ext φ_ext,
              Q_ext.map (pbtcMapTet ι_ext) = Q_buf₁ ∧
              pbtcMapTet ι_ext t_ext = t₀₁ ∧
              IsPBTCValidBuffer M_ext Q_ext t_ext ψ_ext φ_ext A_t0)) :=
by
  classical
  intro K₀ Q_buf t₀ ψ_buf φ_buf A_t0 Φ₀ Φ₀_inv
    hLD hMan₀ hBuf₀ hCont_Φ₀ _ _ hLeft_Φ₀ _
    hBdry_Φ₀ hCover_Φ₀ hBuf_out₀

  have hInj_Φ₀ : Set.InjOn Φ₀ K₀.carrier := by
    intro w₁ hw₁ w₂ hw₂ heq
    calc w₁ = Φ₀_inv (Φ₀ w₁) := (hLeft_Φ₀ w₁ hw₁).symm
      _ = Φ₀_inv (Φ₀ w₂) := by rw [heq]
      _ = w₂ := hLeft_Φ₀ w₂ hw₂

  have hBdry_sub_carr : ∀ K : ZHCombMan3, K.bdryCarrier ⊆ K.carrier := by
    rintro K w ⟨f, ⟨_, hlen1⟩, hw_f⟩
    cases hL : K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil => rw [hL] at hlen1; simp at hlen1
    | cons t ts =>
      have ht_mem : t ∈ K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hL]; exact List.mem_cons_self
      rw [List.mem_filter] at ht_mem
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true ht_mem.2
      exact ⟨t, ht_mem.1, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (hf_sub hif))⟩

  have hDiff_img : ∀ {K K' : ZHCombMan3} (π : (Fin K.n → ℝ) → (Fin K'.n → ℝ)),
      Set.InjOn π K.carrier →
      π '' K.carrier = K'.carrier →
      π '' K.bdryCarrier = K'.bdryCarrier →
      K'.carrier \ K'.bdryCarrier ⊆ π '' (K.carrier \ K.bdryCarrier) := by
    intro K K' π _ hCarr hBdry z ⟨hz_c, hz_nb⟩
    rw [← hCarr] at hz_c
    rcases hz_c with ⟨w, hw_c, rfl⟩
    refine ⟨w, ⟨hw_c, ?_⟩, rfl⟩
    intro hw_b
    apply hz_nb
    rw [← hBdry]
    exact ⟨w, hw_b, rfl⟩

  have hSingle_nn : ∀ {n₀ : ℕ} (v i : Fin n₀), (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i := by
    intro n₀ v i
    by_cases h : i = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

  have hSingle_sum : ∀ {n₀ : ℕ} (v : Fin n₀), ∑ i : Fin n₀, (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i = 1 := by
    intro n₀ v
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
    · intro hv; exact absurd (Finset.mem_univ v) hv

  have hSimp_single : ∀ {n₀ : ℕ} {s : Finset (Fin n₀)} {v : Fin n₀},
      v ∈ s → (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) ∈ zhSimplexCarrier n₀ s := by
    intro n₀ s v hv
    refine ⟨hSingle_nn v, hSingle_sum v, ?_⟩
    intro i hi
    have hne : i ≠ v := fun heq => hi (heq ▸ hv)
    simp [Pi.single_eq_of_ne hne]

  have hDecomp_vec : ∀ {m₀ : ℕ} (u : Fin m₀ → ℝ),
      u = ∑ i : Fin m₀, u i • Pi.single i (1 : ℝ) := by
    intro m₀ u
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj

  have hPush_single : ∀ {m₀ n₀ : ℕ} (ι : Fin m₀ → Fin n₀) (i : Fin m₀),
      pbtcPushLinear ι (Pi.single i (1 : ℝ)) = Pi.single (ι i) (1 : ℝ) := by
    intro m₀ n₀ ι i
    change (∑ k : Fin m₀, ((Pi.single i (1 : ℝ) : Fin m₀ → ℝ) k) •
        (Pi.single (ι k) (1 : ℝ) : Fin n₀ → ℝ)) =
      (Pi.single (ι i) (1 : ℝ) : Fin n₀ → ℝ)
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi

  have hPush_comp : ∀ {a₀ b₀ c₀ : ℕ} (ι₂ : Fin b₀ → Fin c₀) (ι₁ : Fin a₀ → Fin b₀)
      (u : Fin a₀ → ℝ),
      pbtcPushLinear ι₂ (pbtcPushLinear ι₁ u) = pbtcPushLinear (ι₂ ∘ ι₁) u := by
    intro a₀ b₀ c₀ ι₂ ι₁ u
    change pbtcPushLinear ι₂ (∑ i : Fin a₀, u i • Pi.single (ι₁ i) (1 : ℝ)) =
      ∑ i : Fin a₀, u i • Pi.single (ι₂ (ι₁ i)) (1 : ℝ)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, hPush_single]

  have hMapSimplex_mem : ∀ {a₀ b₀ : ℕ} (ι : Fin a₀ → Fin b₀)
      (π : (Fin b₀ → ℝ) →ₗ[ℝ] (Fin a₀ → ℝ))
      (t : Fin a₀ × Fin a₀ × Fin a₀ × Fin a₀),
      Function.Injective ι →
      (∀ v : Fin a₀, π (Pi.single (ι v) 1) = Pi.single v 1) →
      ∀ w ∈ zhSimplexCarrier b₀ (zhTetFinset (pbtcMapTet ι t)),
        π w ∈ zhSimplexCarrier a₀ (zhTetFinset t) := by
    intro a₀ b₀ ι π t hInj hSingle w hw
    have hTetEq : zhTetFinset (pbtcMapTet ι t) = (zhTetFinset t).image ι := by
      ext x; simp [zhTetFinset, pbtcMapTet]
    have hw_decomp : w = ∑ i ∈ zhTetFinset (pbtcMapTet ι t), w i • Pi.single i (1 : ℝ) := by
      conv_lhs => rw [hDecomp_vec w]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
      rw [hw.2.2 i hi, zero_smul]
    rw [hTetEq, Finset.sum_image (fun x _ y _ hxy => hInj hxy)] at hw_decomp
    have hπw : π w = ∑ v ∈ zhTetFinset t, w (ι v) • Pi.single v (1 : ℝ) := by
      conv_lhs => rw [hw_decomp]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun v _ => by rw [map_smul, hSingle v])
    have hsum1 : ∑ v ∈ zhTetFinset t, w (ι v) = 1 := by
      rw [← Finset.sum_image (fun x _ y _ hxy => hInj hxy), ← hTetEq]
      calc ∑ i ∈ zhTetFinset (pbtcMapTet ι t), w i
          = ∑ i : Fin b₀, w i :=
            Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
        _ = 1 := hw.2.1
    rw [hπw]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg (fun v _ => mul_nonneg (hw.1 (ι v)) (hSingle_nn v j))
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      calc ∑ x ∈ zhTetFinset t, ∑ y : Fin a₀, w (ι x) * (Pi.single x (1 : ℝ) : Fin a₀ → ℝ) y
          = ∑ x ∈ zhTetFinset t, w (ι x) * ∑ y : Fin a₀, (Pi.single x (1 : ℝ) : Fin a₀ → ℝ) y :=
            Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
        _ = ∑ x ∈ zhTetFinset t, w (ι x) := by simp only [hSingle_sum, mul_one]
        _ = 1 := hsum1
    · intro j hj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero (fun v hv => ?_)
      have hne : j ≠ v := fun heq => hj (heq ▸ hv)
      simp [Pi.single_eq_of_ne hne]

  have hCoord_uniq : ∀ (x y : ℝ),
      |x - (1 / 2 : ℝ)| < 1 / 4 →
      |y - (1 / 2 : ℝ)| < 1 / 4 →
      (QuotientAddGroup.mk y : AddCircle (1 : ℝ)) = QuotientAddGroup.mk x →
      y = x := by
    intro x y hx hy heq
    have hmem : -y + x ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.eq.mp heq
    rw [AddSubgroup.mem_zmultiples_iff] at hmem
    rcases hmem with ⟨k, hk⟩
    have hk' : (k : ℝ) = x - y := by
      have h1 : k • (1 : ℝ) = (k : ℝ) := by simp
      linarith
    have hbd1 : (-1 : ℝ) < (k : ℝ) := by
      rw [hk']
      linarith [(abs_lt.mp hx).1, (abs_lt.mp hy).2]
    have hbd2 : (k : ℝ) < (1 : ℝ) := by
      rw [hk']
      linarith [(abs_lt.mp hx).2, (abs_lt.mp hy).1]
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast hbd1
    have hk2 : k < (1 : ℤ) := by exact_mod_cast hbd2
    have hk0 : k = 0 := by omega
    subst hk0
    simp at hk'
    linarith

  have hPuncDist_eval : ∀ x : R3,
      (∀ i : Fin 3, |x i - (1 / 2 : ℝ)| < 1 / 4) →
      pecsPunctureDist (torus3Proj x) =
        max (|x 0 - (1 / 2 : ℝ)|) (max (|x 1 - (1 / 2 : ℝ)|) (|x 2 - (1 / 2 : ℝ)|)) := by
    intro x hx
    have hp : ∃ y : R3, (∀ i : Fin 3, |y i - (1 / 2 : ℝ)| < 1 / 4) ∧ torus3Proj y = torus3Proj x :=
      ⟨x, hx, rfl⟩
    unfold pecsPunctureDist
    simp only [hp, ↓reduceDIte]
    set y := Classical.choose hp
    obtain ⟨hy, heq⟩ := Classical.choose_spec hp
    have h0 : y 0 = x 0 := hCoord_uniq (x 0) (y 0) (hx 0) (hy 0) (congrArg Prod.fst heq)
    have h1 : y 1 = x 1 :=
      hCoord_uniq (x 1) (y 1) (hx 1) (hy 1) (congrArg (Prod.fst ∘ Prod.snd) heq)
    have h2 : y 2 = x 2 :=
      hCoord_uniq (x 2) (y 2) (hx 2) (hy 2) (congrArg (Prod.snd ∘ Prod.snd) heq)
    rw [h0, h1, h2]

  have hDist_lt_imp_openPunc : ∀ {r : ℝ} {p : Torus3},
      r ≤ 1 / 4 → pecsPunctureDist p < r → p ∈ pbtcOpenPuncture3 r := by
    intro r p hr hlt
    unfold pecsPunctureDist at hlt
    split_ifs at hlt with hp
    · set x := Classical.choose hp
      obtain ⟨_, hproj⟩ := Classical.choose_spec hp
      refine ⟨x, ?_, hproj⟩
      intro i
      fin_cases i
      · exact lt_of_le_of_lt (le_max_left _ _) hlt
      · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlt
      · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hlt
    · exfalso; linarith

  have hPuncBox_imp_dist_le : ∀ {r : ℝ} {p : Torus3},
      r < 1 / 4 → p ∈ punctureBox3 r → pecsPunctureDist p ≤ r := by
    rintro r _ hr ⟨x, hx, rfl⟩
    rw [hPuncDist_eval x (fun i => lt_of_le_of_lt (hx i) hr)]
    exact max_le (hx 0) (max_le (hx 1) (hx 2))

  have hOpenPunc_imp_dist_lt : ∀ {r : ℝ} {p : Torus3},
      0 < r → r ≤ 1 / 4 → p ∈ pbtcOpenPuncture3 r → pecsPunctureDist p < r := by
    rintro r _ hr0 hr ⟨x, hx, rfl⟩
    rw [hPuncDist_eval x (fun i => lt_of_lt_of_le (hx i) hr)]
    exact max_lt (hx 0) (max_lt (hx 1) (hx 2))

  have hLinEval_comp : ∀ {a₀ b₀ : ℕ} (π : (Fin a₀ → ℝ) →ₗ[ℝ] (Fin b₀ → ℝ))
      (u : Fin b₀ → ℝ) (w : Fin a₀ → ℝ),
      pecsLinEval (fun j => pecsLinEval u (π (Pi.single j 1))) w = pecsLinEval u (π w) := by
    intro a₀ b₀ π u w
    have hπw : π w = ∑ j : Fin a₀, w j • π (Pi.single j (1 : ℝ)) := by
      conv_lhs => rw [hDecomp_vec w]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _ => map_smul π (w j) _)
    dsimp only [pecsLinEval]
    rw [hπw]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ j : Fin a₀, (∑ i : Fin b₀, u i * (π (Pi.single j 1)) i) * w j
        = ∑ j : Fin a₀, ∑ i : Fin b₀, u i * (w j * (π (Pi.single j 1)) i) :=
          Finset.sum_congr rfl (fun j _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun i _ => by ring))
      _ = ∑ i : Fin b₀, ∑ j : Fin a₀, u i * (w j * (π (Pi.single j 1)) i) := Finset.sum_comm
      _ = ∑ i : Fin b₀, u i * ∑ j : Fin a₀, w j * (π (Pi.single j 1)) i :=
          Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)

  have hCard4_distinct : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    rintro n₀ ⟨a, b, c, d⟩ h4
    dsimp only [zhTetFinset] at h4 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hsub : ({a, c, d} : Finset (Fin n₀)) = {a, a, c, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, c, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin n₀)) = {a, b, a, d} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, a} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin n₀)) = {a, b, b, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, b} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, c} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega

  have hRefinesPos_trans : ∀ {a₀ b₀ c₀ : ℕ}
      {π₁ : (Fin a₀ → ℝ) →ₗ[ℝ] (Fin b₀ → ℝ)}
      {π₂ : (Fin b₀ → ℝ) →ₗ[ℝ] (Fin c₀ → ℝ)}
      {t'' : Fin a₀ × Fin a₀ × Fin a₀ × Fin a₀}
      {t' : Fin b₀ × Fin b₀ × Fin b₀ × Fin b₀}
      {t : Fin c₀ × Fin c₀ × Fin c₀ × Fin c₀},
      (zhTetFinset t').card = 4 →
      pecsTetRefinesPos π₁ t'' t' →
      pecsTetRefinesPos π₂ t' t →
      pecsTetRefinesPos (π₂.comp π₁) t'' t := by
    intro a₀ b₀ c₀ π₁ π₂ t'' t' t hCard4 hRef1 hRef2
    refine ⟨?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hRef2.1 ⟨π₁ w, hRef1.1 ⟨w, hw, rfl⟩, rfl⟩
    · obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4_distinct t' hCard4
      have hz_diff : ∀ z w : Fin b₀ → ℝ,
          z ∈ zhSimplexCarrier b₀ (zhTetFinset t') →
          w ∈ zhSimplexCarrier b₀ (zhTetFinset t') →
          z - w =
            (z t'.2.1 - w t'.2.1) • (Pi.single t'.2.1 (1 : ℝ) - Pi.single t'.1 (1 : ℝ)) +
            (z t'.2.2.1 - w t'.2.2.1) • (Pi.single t'.2.2.1 (1 : ℝ) - Pi.single t'.1 (1 : ℝ)) +
            (z t'.2.2.2 - w t'.2.2.2) • (Pi.single t'.2.2.2 (1 : ℝ) - Pi.single t'.1 (1 : ℝ)) := by
        intro z w hz hw
        have hsum4 : ∀ u : Fin b₀ → ℝ, u ∈ zhSimplexCarrier b₀ (zhTetFinset t') →
            u t'.1 + u t'.2.1 + u t'.2.2.1 + u t'.2.2.2 = 1 := by
          intro u hu
          have h1 : ∑ i : Fin b₀, u i = ∑ i ∈ zhTetFinset t', u i :=
            (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hu.2.2 i hi)).symm
          rw [hu.2.1] at h1
          dsimp only [zhTetFinset] at h1
          have hm0 : t'.1 ∉ ({t'.2.1, t'.2.2.1, t'.2.2.2} : Finset (Fin b₀)) := by
            simp [hne01, hne02, hne03]
          have hm1 : t'.2.1 ∉ ({t'.2.2.1, t'.2.2.2} : Finset (Fin b₀)) := by simp [hne12, hne13]
          have hm2 : t'.2.2.1 ∉ ({t'.2.2.2} : Finset (Fin b₀)) := by simp [hne23]
          rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
            Finset.sum_singleton] at h1
          linarith
        have hzs := hsum4 z hz
        have hws := hsum4 w hw
        ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi0 : i = t'.1
        · subst hi0
          simp [Pi.single_eq_of_ne hne01, Pi.single_eq_of_ne hne02, Pi.single_eq_of_ne hne03]
          linarith
        · by_cases hi1 : i = t'.2.1
          · subst hi1
            simp [Pi.single_eq_of_ne hne01.symm, Pi.single_eq_of_ne hne12, Pi.single_eq_of_ne hne13]
          · by_cases hi2 : i = t'.2.2.1
            · subst hi2
              simp [Pi.single_eq_of_ne hne02.symm, Pi.single_eq_of_ne hne12.symm,
                Pi.single_eq_of_ne hne23]
            · by_cases hi3 : i = t'.2.2.2
              · subst hi3
                simp [Pi.single_eq_of_ne hne03.symm, Pi.single_eq_of_ne hne13.symm,
                  Pi.single_eq_of_ne hne23.symm]
              · have hni : i ∉ zhTetFinset t' := by
                  simp [zhTetFinset, hi0, hi1, hi2, hi3]
                rw [hz.2.2 i hni, hw.2.2 i hni]
                simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                  Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
      let z₀ := π₁ (Pi.single t''.1 1)
      let z₁ := π₁ (Pi.single t''.2.1 1)
      let z₂ := π₁ (Pi.single t''.2.2.1 1)
      let z₃ := π₁ (Pi.single t''.2.2.2 1)
      have hz₀ : z₀ ∈ zhSimplexCarrier b₀ (zhTetFinset t') :=
        hRef1.1 ⟨Pi.single t''.1 1, hSimp_single (by simp [zhTetFinset]), rfl⟩
      have hz₁ : z₁ ∈ zhSimplexCarrier b₀ (zhTetFinset t') :=
        hRef1.1 ⟨Pi.single t''.2.1 1, hSimp_single (by simp [zhTetFinset]), rfl⟩
      have hz₂ : z₂ ∈ zhSimplexCarrier b₀ (zhTetFinset t') :=
        hRef1.1 ⟨Pi.single t''.2.2.1 1, hSimp_single (by simp [zhTetFinset]), rfl⟩
      have hz₃ : z₃ ∈ zhSimplexCarrier b₀ (zhTetFinset t') :=
        hRef1.1 ⟨Pi.single t''.2.2.2 1, hSimp_single (by simp [zhTetFinset]), rfl⟩
      let p_t : (Fin c₀ → ℝ) → R3 := fun u => BraidClosure.mkR3 (u t.2.1) (u t.2.2.1) (u t.2.2.2)
      let p_t' : (Fin b₀ → ℝ) → R3 := fun u => BraidClosure.mkR3 (u t'.2.1) (u t'.2.2.1) (u t'.2.2.2)
      let U₁ : R3 := p_t (π₂ (Pi.single t'.2.1 1)) - p_t (π₂ (Pi.single t'.1 1))
      let U₂ : R3 := p_t (π₂ (Pi.single t'.2.2.1 1)) - p_t (π₂ (Pi.single t'.1 1))
      let U₃ : R3 := p_t (π₂ (Pi.single t'.2.2.2 1)) - p_t (π₂ (Pi.single t'.1 1))
      let d₁ : R3 := p_t' z₁ - p_t' z₀
      let d₂ : R3 := p_t' z₂ - p_t' z₀
      let d₃ : R3 := p_t' z₃ - p_t' z₀
      have hDet_U : 0 < det3Vec U₁ U₂ U₃ := hRef2.2
      have hDet_d : 0 < det3Vec d₁ d₂ d₃ := hRef1.2
      have hCol : ∀ z : Fin b₀ → ℝ, z ∈ zhSimplexCarrier b₀ (zhTetFinset t') →
          p_t (π₂ z) - p_t (π₂ z₀) =
            (z t'.2.1 - z₀ t'.2.1) • U₁ +
            (z t'.2.2.1 - z₀ t'.2.2.1) • U₂ +
            (z t'.2.2.2 - z₀ t'.2.2.2) • U₃ := by
        intro z hz
        have hπ_sub : π₂ z - π₂ z₀ =
            (z t'.2.1 - z₀ t'.2.1) • (π₂ (Pi.single t'.2.1 1) - π₂ (Pi.single t'.1 1)) +
            (z t'.2.2.1 - z₀ t'.2.2.1) • (π₂ (Pi.single t'.2.2.1 1) - π₂ (Pi.single t'.1 1)) +
            (z t'.2.2.2 - z₀ t'.2.2.2) • (π₂ (Pi.single t'.2.2.2 1) - π₂ (Pi.single t'.1 1)) := by
          rw [← map_sub, hz_diff z z₀ hz hz₀]
          simp only [map_add, map_smul, map_sub]
        ext k
        fin_cases k <;> {
          dsimp only [p_t, U₁, U₂, U₃, BraidClosure.mkR3]
          have hk := congrFun hπ_sub
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
          simp [hk]
        }
      change 0 < det3Vec (p_t (π₂ z₁) - p_t (π₂ z₀))
        (p_t (π₂ z₂) - p_t (π₂ z₀)) (p_t (π₂ z₃) - p_t (π₂ z₀))
      rw [hCol z₁ hz₁, hCol z₂ hz₂, hCol z₃ hz₃]
      have hPoly :
          det3Vec
            ((z₁ t'.2.1 - z₀ t'.2.1) • U₁ + (z₁ t'.2.2.1 - z₀ t'.2.2.1) • U₂ +
              (z₁ t'.2.2.2 - z₀ t'.2.2.2) • U₃)
            ((z₂ t'.2.1 - z₀ t'.2.1) • U₁ + (z₂ t'.2.2.1 - z₀ t'.2.2.1) • U₂ +
              (z₂ t'.2.2.2 - z₀ t'.2.2.2) • U₃)
            ((z₃ t'.2.1 - z₀ t'.2.1) • U₁ + (z₃ t'.2.2.1 - z₀ t'.2.2.1) • U₂ +
              (z₃ t'.2.2.2 - z₀ t'.2.2.2) • U₃) =
          det3Vec U₁ U₂ U₃ * det3Vec d₁ d₂ d₃ := by
        simp [det3Vec, d₁, d₂, d₃, p_t', BraidClosure.mkR3]
        ring
      rw [hPoly]
      exact mul_pos hDet_U hDet_d

  obtain ⟨K_fine, ι_fine, π_fine, φ_buf_fine,
      hInj_ι_fine, hπ_fine_single, hMan_fine, hInj_π_fine,
      hImg_fine, hBdryImg_fine, hBuf_fine, hBufOut_fine, hOsc_fine⟩ :=
    pecs_rel_barycentric_buffer_isolation_and_mesh K₀ Q_buf t₀ ψ_buf φ_buf A_t0 Φ₀
      hMan₀ hBuf₀ hCont_Φ₀ hBuf_out₀

  let Q_f := Q_buf.map (pbtcMapTet ι_fine)
  let t₀_f := pbtcMapTet ι_fine t₀
  let ψ_f := pbtcPushLinear ι_fine ∘ ψ_buf
  let Φ_f : (Fin K_fine.n → ℝ) → Torus3 := Φ₀ ∘ π_fine
  let u_f : Fin K_fine.n → ℝ := fun v => pecsPunctureDist (Φ_f (Pi.single v 1))

  have hMaps_π_fine : Set.MapsTo π_fine K_fine.carrier K₀.carrier := by
    intro w hw; rw [← hImg_fine]; exact ⟨w, hw, rfl⟩
  have hCont_Φf : ContinuousOn Φ_f K_fine.carrier :=
    hCont_Φ₀.comp π_fine.continuous_of_finiteDimensional.continuousOn hMaps_π_fine
  have hInj_Φf : Set.InjOn Φ_f K_fine.carrier :=
    hInj_Φ₀.comp hInj_π_fine hMaps_π_fine
  have hBdry_Φf : Φ_f '' K_fine.bdryCarrier ⊆ pbtcOpenPuncture3 (1 / 16) \ punctureBox3 (3 / 64) := by
    dsimp only [Φ_f]; rw [Set.image_comp, hBdryImg_fine]; exact hBdry_Φ₀
  have hCover_Φf : (pbtcOpenPuncture3 (1 / 16))ᶜ ⊆ Φ_f '' (K_fine.carrier \ K_fine.bdryCarrier) := by
    refine hCover_Φ₀.trans ?_
    dsimp only [Φ_f]; rw [Set.image_comp]
    exact Set.image_mono (hDiff_img π_fine hInj_π_fine hImg_fine hBdryImg_fine)
  have hBuf_out_f : ∀ t ∈ Q_f, ∀ w ∈ zhSimplexCarrier K_fine.n (zhTetFinset t),
      Φ_f w ∉ pbtcOpenPuncture3 (1 / 4) := by
    intro t' ht' w hw
    rcases List.mem_map.mp ht' with ⟨t_q, ht_q, rfl⟩
    exact hBuf_out₀ t_q ht_q (π_fine w) (hMapSimplex_mem ι_fine π_fine t_q hInj_ι_fine hπ_fine_single w hw)
  have hStBuf_f : ∀ t ∈ K_fine.tets,
      (∃ t_q' ∈ Q_f, ∃ v_q' ∈ zhTetFinset t_q', v_q' ∈ zhTetFinset t) →
      ∀ w ∈ zhSimplexCarrier K_fine.n (zhTetFinset t),
        15 / 64 < pecsPunctureDist (Φ_f w) := by
    rintro t ht ⟨t_q', ht_q', v_q', hv_q', hv_t⟩ w hw
    rcases List.mem_map.mp ht_q' with ⟨t_q, ht_q, rfl⟩
    have hv_img : v_q' ∈ (zhTetFinset t_q).image ι_fine := by
      simpa [zhTetFinset, pbtcMapTet] using hv_q'
    rcases Finset.mem_image.mp hv_img with ⟨v_q, hv_q0, rfl⟩
    exact hBufOut_fine t ht ⟨t_q, ht_q, v_q, hv_q0, hv_t⟩ w hw

  obtain ⟨N_raw, π_raw, B_in_raw, B_out_raw, c_in_box, c_out_box,
      hc_in_box, hc_out_box, hMan_raw, hInj_raw, hSub_raw_int, hImg_raw_eq,
      hCl_Bin_raw, hCl_Bout_raw, hDisj_B_raw, hUnion_B_raw,
      hEval_Bin_raw, hEval_Bout_raw, hEval_int_raw, hSplice_raw⟩ :=
    pecs_four_level_guard_slice_and_resplice K_fine Q_f t₀_f ψ_f φ_buf_fine A_t0 Φ_f u_f
      hMan_fine hBuf_fine hCont_Φf hInj_Φf hBdry_Φf hCover_Φf hBuf_out_f
      (fun _ => rfl) hStBuf_f hOsc_fine

  have hOsc_on_tet : ∀ {t : Fin K_fine.n × Fin K_fine.n × Fin K_fine.n × Fin K_fine.n},
      t ∈ K_fine.tets →
      (∃ w₀ ∈ zhSimplexCarrier K_fine.n (zhTetFinset t), pecsPunctureDist (Φ_f w₀) ≤ 15 / 64) →
      ∀ z ∈ zhSimplexCarrier K_fine.n (zhTetFinset t),
        |pecsPunctureDist (Φ_f z) - pecsLinEval u_f z| < 1 / 512 := by
    intro t ht hex z hz
    have hOsc_v : ∀ v ∈ zhTetFinset t, |pecsPunctureDist (Φ_f z) - u_f v| < 1 / 512 :=
      fun v hv => hOsc_fine t ht hex z hz (Pi.single v 1) (hSimp_single hv)
    have hsum_z : ∑ v ∈ zhTetFinset t, z v = 1 := by
      calc ∑ v ∈ zhTetFinset t, z v
          = ∑ v : Fin K_fine.n, z v :=
            Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hz.2.2 v hv)
        _ = 1 := hz.2.1
    have hsum_ne : ∑ v ∈ zhTetFinset t, z v ≠ 0 := by rw [hsum_z]; norm_num
    obtain ⟨v₁, hv₁_mem, hv₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hv₁_pos : 0 < z v₁ := lt_of_le_of_ne (hz.1 v₁) (Ne.symm hv₁_ne)
    have hDiff_eq : pecsPunctureDist (Φ_f z) - pecsLinEval u_f z =
        ∑ v ∈ zhTetFinset t, (pecsPunctureDist (Φ_f z) - u_f v) * z v := by
      have hLin_sub : pecsLinEval u_f z = ∑ v ∈ zhTetFinset t, u_f v * z v := by
        dsimp only [pecsLinEval]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => ?_)
        rw [hz.2.2 v hv, mul_zero]
      rw [hLin_sub]
      calc pecsPunctureDist (Φ_f z) - ∑ v ∈ zhTetFinset t, u_f v * z v
          = pecsPunctureDist (Φ_f z) * (∑ v ∈ zhTetFinset t, z v) -
              ∑ v ∈ zhTetFinset t, u_f v * z v := by rw [hsum_z, mul_one]
        _ = ∑ v ∈ zhTetFinset t, pecsPunctureDist (Φ_f z) * z v -
              ∑ v ∈ zhTetFinset t, u_f v * z v := by rw [Finset.mul_sum]
        _ = ∑ v ∈ zhTetFinset t, (pecsPunctureDist (Φ_f z) - u_f v) * z v := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun v _ => by ring)
    rw [hDiff_eq]
    calc |∑ v ∈ zhTetFinset t, (pecsPunctureDist (Φ_f z) - u_f v) * z v|
        ≤ ∑ v ∈ zhTetFinset t, |(pecsPunctureDist (Φ_f z) - u_f v) * z v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v ∈ zhTetFinset t, |pecsPunctureDist (Φ_f z) - u_f v| * z v :=
          Finset.sum_congr rfl (fun v _ => by rw [abs_mul, abs_of_nonneg (hz.1 v)])
      _ < ∑ v ∈ zhTetFinset t, (1 / 512 : ℝ) * z v := by
          refine Finset.sum_lt_sum
            (fun v hv => mul_le_mul_of_nonneg_right (le_of_lt (hOsc_v v hv)) (hz.1 v))
            ⟨v₁, hv₁_mem, mul_lt_mul_of_pos_right (hOsc_v v₁ hv₁_mem) hv₁_pos⟩
      _ = 1 / 512 := by rw [← Finset.mul_sum, hsum_z, mul_one]

  let Φ_raw : (Fin N_raw.n → ℝ) → Torus3 := Φ_f ∘ π_raw
  let u_raw : Fin N_raw.n → ℝ := fun v => pecsLinEval u_f (π_raw (Pi.single v 1))
  have hu_raw_eval : ∀ w : Fin N_raw.n → ℝ, pecsLinEval u_raw w = pecsLinEval u_f (π_raw w) :=
    hLinEval_comp π_raw u_f
  have hMaps_π_raw : Set.MapsTo π_raw N_raw.carrier K_fine.carrier := by
    intro w hw; exact (hSub_raw_int ⟨w, hw, rfl⟩).1
  have hCont_Φraw : ContinuousOn Φ_raw N_raw.carrier :=
    hCont_Φf.comp π_raw.continuous_of_finiteDimensional.continuousOn hMaps_π_raw
  have hInj_Φraw : Set.InjOn Φ_raw N_raw.carrier :=
    hInj_Φf.comp hInj_raw hMaps_π_raw
  have hBounds_raw : ∀ w ∈ N_raw.carrier,
      c_in_box ≤ pecsLinEval u_raw w ∧ pecsLinEval u_raw w ≤ c_out_box := by
    intro w hw
    rw [hu_raw_eval w]
    have hmem : π_raw w ∈ π_raw '' N_raw.carrier := ⟨w, hw, rfl⟩
    rw [hImg_raw_eq] at hmem
    exact hmem.2

  have hOsc_raw : ∀ w ∈ N_raw.carrier,
      |pecsPunctureDist (Φ_raw w) - pecsLinEval u_raw w| < 1 / 512 := by
    intro w hw
    rw [hu_raw_eval w]
    have hz_c : π_raw w ∈ K_fine.carrier := hMaps_π_raw hw
    rcases hz_c with ⟨t, ht, hz_t⟩
    have hle_out : pecsLinEval u_f (π_raw w) ≤ c_out_box := by
      rw [← hu_raw_eval w]; exact (hBounds_raw w hw).2
    have hex_v0 : ∃ w₀ ∈ zhSimplexCarrier K_fine.n (zhTetFinset t),
        pecsPunctureDist (Φ_f w₀) ≤ 15 / 64 := by
      by_contra hAllGt
      have hAllGt' : ∀ w₀ ∈ zhSimplexCarrier K_fine.n (zhTetFinset t),
          15 / 64 < pecsPunctureDist (Φ_f w₀) :=
        fun w₀ hw₀ => lt_of_not_ge (fun hle => hAllGt ⟨w₀, hw₀, hle⟩)
      have hsum_z : ∑ v ∈ zhTetFinset t, (π_raw w) v = 1 := by
        calc ∑ v ∈ zhTetFinset t, (π_raw w) v
            = ∑ v : Fin K_fine.n, (π_raw w) v :=
              Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hz_t.2.2 v hv)
          _ = 1 := hz_t.2.1
      have hLin_ge : 15 / 64 ≤ pecsLinEval u_f (π_raw w) := by
        have hLin_sub : pecsLinEval u_f (π_raw w) = ∑ v ∈ zhTetFinset t, u_f v * (π_raw w) v := by
          dsimp only [pecsLinEval]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => ?_)
          rw [hz_t.2.2 v hv, mul_zero]
        rw [hLin_sub]
        calc (15 / 64 : ℝ) = (15 / 64 : ℝ) * ∑ v ∈ zhTetFinset t, (π_raw w) v := by
              rw [hsum_z, mul_one]
          _ = ∑ v ∈ zhTetFinset t, (15 / 64 : ℝ) * (π_raw w) v := Finset.mul_sum _ _ _
          _ ≤ ∑ v ∈ zhTetFinset t, u_f v * (π_raw w) v :=
              Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_right
                (le_of_lt (hAllGt' (Pi.single v 1) (hSimp_single hv))) (hz_t.1 v))
      linarith [hc_out_box.2]
    exact hOsc_on_tet ht hex_v0 (π_raw w) hz_t

  have hPunc_raw : Φ_raw '' N_raw.carrier ⊆ pbtcOpenPuncture3 (13 / 64) \ punctureBox3 (1 / 16) := by
    rintro _ ⟨w, hw, rfl⟩
    have hbd := hBounds_raw w hw
    have hosc := abs_lt.mp (hOsc_raw w hw)
    refine ⟨hDist_lt_imp_openPunc (by norm_num) (by linarith [hc_out_box.2, hbd.2, hosc.2]), ?_⟩
    intro hp16
    have hle16 := hPuncBox_imp_dist_le (by norm_num) hp16
    linarith [hc_in_box.1, hbd.1, hosc.1]

  have hCover_shell_raw : {p : Torus3 | pecsPunctureDist p ∈ Set.Icc (6 / 64 : ℝ) (11 / 64)} ⊆
      Φ_raw '' (N_raw.carrier \ N_raw.bdryCarrier) := by
    intro p ⟨hp_lo, hp_hi⟩
    have hp_compl : p ∈ (pbtcOpenPuncture3 (1 / 16))ᶜ := by
      intro hop
      have hlt := hOpenPunc_imp_dist_lt (by norm_num) (by norm_num) hop
      linarith
    rcases hCover_Φf hp_compl with ⟨z, ⟨hz_c, _⟩, rfl⟩
    rcases hz_c with ⟨t, ht, hz_t⟩
    have hosc := abs_lt.mp (hOsc_on_tet ht ⟨z, hz_t, by linarith⟩ z hz_t)
    have hlt_in : c_in_box < pecsLinEval u_f z := by linarith [hc_in_box.2, hp_lo, hosc.1]
    have hlt_out : pecsLinEval u_f z < c_out_box := by linarith [hc_out_box.1, hp_hi, hosc.2]
    have hz_mem_raw : z ∈ π_raw '' N_raw.carrier := by
      rw [hImg_raw_eq]
      exact ⟨⟨t, ht, hz_t⟩, le_of_lt hlt_in, le_of_lt hlt_out⟩
    rcases hz_mem_raw with ⟨w, hw_c, rfl⟩
    refine ⟨w, ⟨hw_c, ?_⟩, rfl⟩
    rw [← hUnion_B_raw]
    rintro (hw_in | hw_out)
    · linarith [hEval_Bin_raw w hw_in]
    · linarith [hEval_Bout_raw w hw_out]

  obtain ⟨N₀, π_N₀, M₀, u_shell, m₀, S_fam₀, ι_fam₀, bic_fam₀, U_in₀, U_out₀,
      hAff_N₀, hInj_N₀, hImg_N₀, hBdryImg_N₀, hRefPos_N₀,
      hSep_N₀, hMu_N₀, hOsc_shell, hBin₀_lt, hBout₀_gt, hBic₀_bounds⟩ :=
    pecs_shell_star_affine_and_frozen_bicollar_subdiv N_raw B_in_raw B_out_raw Φ_raw u_raw
      c_in_box c_out_box hc_in_box hc_out_box hMan_raw hCl_Bin_raw hCl_Bout_raw
      hDisj_B_raw hUnion_B_raw
      (fun w hw => by rw [hu_raw_eval]; exact hEval_Bin_raw w hw)
      (fun w hw => by rw [hu_raw_eval]; exact hEval_Bout_raw w hw)
      hBounds_raw
      (fun w hw => by rw [hu_raw_eval]; exact hEval_int_raw w hw)
      hCont_Φraw hInj_Φraw hOsc_raw

  let Δr : ℝ := 1 / (64 * ((M₀ : ℝ) + 4))
  let B_in₀ : Set (Fin N₀.n → ℝ) := π_N₀ ⁻¹' B_in_raw ∩ N₀.carrier
  let B_out₀ : Set (Fin N₀.n → ℝ) := π_N₀ ⁻¹' B_out_raw ∩ N₀.carrier
  let Φ_N₀ : (Fin N₀.n → ℝ) → Torus3 := Φ_raw ∘ π_N₀

  have hΔr_pos : 0 < Δr := by
    dsimp only [Δr]
    positivity
  have hΔr_tot : ((M₀ : ℝ) + 4) * Δr = 1 / 64 := by
    dsimp only [Δr]
    have hne : (64 : ℝ) * ((M₀ : ℝ) + 4) ≠ 0 := by positivity
    field_simp [hne]

  have hMaps_πN₀ : Set.MapsTo π_N₀ N₀.carrier N_raw.carrier := by
    intro w hw; rw [← hImg_N₀]; exact ⟨w, hw, rfl⟩
  have hCont_ΦN₀ : ContinuousOn Φ_N₀ N₀.carrier :=
    hCont_Φraw.comp π_N₀.continuous_of_finiteDimensional.continuousOn hMaps_πN₀
  have hInj_ΦN₀ : Set.InjOn Φ_N₀ N₀.carrier :=
    hInj_Φraw.comp hInj_N₀ hMaps_πN₀
  have hCover_shell_N₀ : {p : Torus3 | pecsPunctureDist p ∈ Set.Icc (6 / 64 : ℝ) (11 / 64)} ⊆
      Φ_N₀ '' (N₀.carrier \ N₀.bdryCarrier) := by
    calc {p : Torus3 | pecsPunctureDist p ∈ Set.Icc (6 / 64 : ℝ) (11 / 64)}
        ⊆ Φ_raw '' (N_raw.carrier \ N_raw.bdryCarrier) := hCover_shell_raw
      _ ⊆ Φ_raw '' (π_N₀ '' (N₀.carrier \ N₀.bdryCarrier)) :=
          Set.image_mono (hDiff_img π_N₀ hInj_N₀ hImg_N₀ hBdryImg_N₀)
      _ = Φ_N₀ '' (N₀.carrier \ N₀.bdryCarrier) := (Set.image_comp Φ_raw π_N₀ _).symm

  obtain ⟨hSphereContr, hEulerLe2, hExtractLoop⟩ :=
    non_sphere_surface_essential_loop_and_innermost_disk

  have hStrong : ∀ μ : ℕ,
      ∀ (k : ℕ)
        (N_k : ZHCombMan3)
        (π_k : (Fin N_k.n → ℝ) →ₗ[ℝ] (Fin N₀.n → ℝ))
        (m_k : ℕ)
        (S_fam_k : Fin m_k → PBTCCombSurf2)
        (ι_fam_k : (j : Fin m_k) → Fin (S_fam_k j).n → Fin N_k.n)
        (bic_fam_k : (j : Fin m_k) → (Fin (S_fam_k j).n → ℝ) × ℝ → (Fin N_k.n → ℝ))
        (U_in_k U_out_k : Set (Fin N_k.n → ℝ)),
        k + μ ≤ M₀ →
        pecsFamMu S_fam_k = μ →
        IsPECSStarAffineMan3 N_k →
        Set.InjOn π_k N_k.carrier →
        π_k '' N_k.carrier = N₀.carrier →
        π_k '' N_k.bdryCarrier = N₀.bdryCarrier →
        (∀ t' ∈ N_k.tets, ∃ t₀ ∈ N₀.tets,
          π_k '' zhSimplexCarrier N_k.n (zhTetFinset t') ⊆
            zhSimplexCarrier N₀.n (zhTetFinset t₀)) →
        IsPECSSepBicollaredSurf N_k (π_k ⁻¹' B_in₀ ∩ N_k.carrier) (π_k ⁻¹' B_out₀ ∩ N_k.carrier)
          m_k S_fam_k ι_fam_k bic_fam_k U_in_k U_out_k →
        (∀ j : Fin m_k, ∀ q ∈ (S_fam_k j).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
          pecsLinEval u_shell (π_k (bic_fam_k j q)) ∈
            Set.Ioo (7 / 64 - (k : ℝ) * Δr) (10 / 64 + (k : ℝ) * Δr)) →
        ∃ (N_fin : ZHCombMan3)
          (π_fin : (Fin N_fin.n → ℝ) →ₗ[ℝ] (Fin N₀.n → ℝ))
          (m_fin : ℕ)
          (S_fam_fin : Fin m_fin → PBTCCombSurf2)
          (ι_fam_fin : (j : Fin m_fin) → Fin (S_fam_fin j).n → Fin N_fin.n)
          (bic_fam_fin : (j : Fin m_fin) → (Fin (S_fam_fin j).n → ℝ) × ℝ → (Fin N_fin.n → ℝ))
          (U_in_fin U_out_fin : Set (Fin N_fin.n → ℝ)),
          IsPECSStarAffineMan3 N_fin ∧
          Set.InjOn π_fin N_fin.carrier ∧
          π_fin '' N_fin.carrier = N₀.carrier ∧
          π_fin '' N_fin.bdryCarrier = N₀.bdryCarrier ∧
          (∀ t' ∈ N_fin.tets, ∃ t₀ ∈ N₀.tets,
            π_fin '' zhSimplexCarrier N_fin.n (zhTetFinset t') ⊆
              zhSimplexCarrier N₀.n (zhTetFinset t₀)) ∧
          IsPECSSepBicollaredSurf N_fin (π_fin ⁻¹' B_in₀ ∩ N_fin.carrier)
            (π_fin ⁻¹' B_out₀ ∩ N_fin.carrier)
            m_fin S_fam_fin ι_fam_fin bic_fam_fin U_in_fin U_out_fin ∧
          (∀ j : Fin m_fin, IsPBTCComb2Sphere (S_fam_fin j)) := by
    intro μ
    refine Nat.strongRecOn μ ?_
    clear μ
    intro μ ih k N_k π_k m_k S_fam_k ι_fam_k bic_fam_k U_in_k U_out_k
      hkμ hMu_eq hAff_k hInj_k hImg_k hBdry_k hRef_k hSep_k hBic_k
    by_cases hμ0 : μ = 0
    · refine ⟨N_k, π_k, m_k, S_fam_k, ι_fam_k, bic_fam_k, U_in_k, U_out_k,
        hAff_k, hInj_k, hImg_k, hBdry_k, hRef_k, hSep_k, ?_⟩
      intro j
      have hSum0 : ∑ i : Fin m_k, pecsSurfCompMu (S_fam_k i) = 0 := by
        simpa [pecsFamMu, hμ0] using hMu_eq
      have hComp0 : pecsSurfCompMu (S_fam_k j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hSum0 j (Finset.mem_univ j)
      have hSurf_j := hSep_k.2.2.2.2.2.2.2.2.2.1 j
      have hClosed_j : IsPBTCClosedOrientSurf2 (S_fam_k j) := hSurf_j.1
      have hPreconn_j : IsPreconnected (S_fam_k j).carrier := hSurf_j.2.1
      have hLe2 : pecsSurfEuler (S_fam_k j) ≤ 2 := hEulerLe2 (S_fam_k j) hClosed_j hPreconn_j
      have hBetti0 : pecsSurfBetti1 (S_fam_k j) = 0 := by
        dsimp only [pecsSurfCompMu] at hComp0
        by_cases hb : pecsSurfBetti1 (S_fam_k j) = 0
        · exact hb
        · simp only [hb, ↓reduceIte] at hComp0
          omega
      have hLe0 : 2 - pecsSurfEuler (S_fam_k j) ≤ 0 := Int.toNat_eq_zero.mp hBetti0
      have hEuler2 : pecsSurfEuler (S_fam_k j) = 2 := by linarith
      exact ⟨hClosed_j, hPreconn_j, hEuler2⟩
    · have hμ_pos : 0 < μ := Nat.pos_of_ne_zero hμ0
      have hk1_le : k + 1 ≤ M₀ := by omega
      have hk1_real : (k : ℝ) + 1 ≤ (M₀ : ℝ) := by exact_mod_cast hk1_le
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk1_Δr_lt : ((k : ℝ) + 1) * Δr < 1 / 64 := by
        calc ((k : ℝ) + 1) * Δr ≤ (M₀ : ℝ) * Δr :=
              mul_le_mul_of_nonneg_right hk1_real (le_of_lt hΔr_pos)
          _ < ((M₀ : ℝ) + 4) * Δr :=
              mul_lt_mul_of_pos_right (by linarith) hΔr_pos
          _ = 1 / 64 := hΔr_tot
      let Φ_k : (Fin N_k.n → ℝ) → Torus3 := Φ_N₀ ∘ π_k
      let u_k : Fin N_k.n → ℝ := fun v => pecsLinEval u_shell (π_k (Pi.single v 1))
      have hu_k_eval : ∀ w : Fin N_k.n → ℝ, pecsLinEval u_k w = pecsLinEval u_shell (π_k w) :=
        hLinEval_comp π_k u_shell
      have hMaps_πk : Set.MapsTo π_k N_k.carrier N₀.carrier := by
        intro w hw; rw [← hImg_k]; exact ⟨w, hw, rfl⟩
      have hCont_Φk : ContinuousOn Φ_k N_k.carrier :=
        hCont_ΦN₀.comp π_k.continuous_of_finiteDimensional.continuousOn hMaps_πk
      have hInj_Φk : Set.InjOn Φ_k N_k.carrier :=
        hInj_ΦN₀.comp hInj_k hMaps_πk
      have hOsc_k : ∀ w ∈ N_k.carrier,
          |pecsPunctureDist (Φ_k w) - pecsLinEval u_k w| < Δr / 8 := by
        intro w hw
        rw [hu_k_eval w]
        exact hOsc_shell (π_k w) (hMaps_πk hw)
      have hCover_k : {p : Torus3 | pecsPunctureDist p ∈ Set.Icc (6 / 64 : ℝ) (11 / 64)} ⊆
          Φ_k '' (N_k.carrier \ N_k.bdryCarrier) := by
        calc {p : Torus3 | pecsPunctureDist p ∈ Set.Icc (6 / 64 : ℝ) (11 / 64)}
            ⊆ Φ_N₀ '' (N₀.carrier \ N₀.bdryCarrier) := hCover_shell_N₀
          _ ⊆ Φ_N₀ '' (π_k '' (N_k.carrier \ N_k.bdryCarrier)) :=
              Set.image_mono (hDiff_img π_k hInj_k hImg_k hBdry_k)
          _ = Φ_k '' (N_k.carrier \ N_k.bdryCarrier) := (Set.image_comp Φ_N₀ π_k _).symm

      let r_lo : ℝ := 7 / 64 - ((k : ℝ) + 1 / 8) * Δr
      let r_hi : ℝ := 10 / 64 + ((k : ℝ) + 1 / 8) * Δr
      let c_in : ℝ := 7 / 64 - ((k : ℝ) + 5 / 8) * Δr
      let c_out : ℝ := 10 / 64 + ((k : ℝ) + 5 / 8) * Δr
      have h58_lt : ((k : ℝ) + 5 / 8) * Δr < 1 / 64 := by
        calc ((k : ℝ) + 5 / 8) * Δr < ((k : ℝ) + 1) * Δr :=
              mul_lt_mul_of_pos_right (by linarith) hΔr_pos
          _ < 1 / 64 := hk1_Δr_lt
      have hc_in_gt : 6 / 64 < c_in := by dsimp [c_in]; linarith
      have hc_out_lt : c_out < 11 / 64 := by dsimp [c_out]; linarith
      have hr_bounds : 0 < r_lo ∧ r_lo ≤ r_hi ∧ r_hi < 1 / 4 := by
        dsimp [r_lo, r_hi]
        refine ⟨by linarith, by nlinarith [hΔr_pos, hk_nn], by linarith⟩
      have hBic_both : ∀ j : Fin m_k, ∀ q ∈ (S_fam_k j).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
          pecsPunctureDist (Φ_k (bic_fam_k j q)) ∈ Set.Icc r_lo r_hi ∧
          pecsLinEval u_k (bic_fam_k j q) ∈ Set.Ioo c_in c_out := by
        intro j q hq
        have hw_c : bic_fam_k j q ∈ N_k.carrier :=
          ((hSep_k.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.2.2.1 hq).1
        have hlin := hBic_k j q hq
        rw [← hu_k_eval] at hlin
        have hosc := abs_lt.mp (hOsc_k (bic_fam_k j q) hw_c)
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · dsimp [r_lo]; linarith [hlin.1, hosc.1]
        · dsimp [r_hi]; linarith [hlin.2, hosc.2]
        · dsimp [c_in]; linarith [hlin.1, hΔr_pos]
        · dsimp [c_out]; linarith [hlin.2, hΔr_pos]
      have hCover_r : {p : Torus3 | pecsPunctureDist p ∈ Set.Icc r_lo r_hi} ⊆
          Φ_k '' {w ∈ N_k.carrier \ N_k.bdryCarrier | pecsLinEval u_k w ∈ Set.Ioo c_in c_out} := by
        intro p ⟨hp_lo, hp_hi⟩
        have hp_6_11 : pecsPunctureDist p ∈ Set.Icc (6 / 64 : ℝ) (11 / 64) := by
          dsimp [r_lo, r_hi] at hp_lo hp_hi
          exact ⟨by linarith [hc_in_gt, hΔr_pos], by linarith [hc_out_lt, hΔr_pos]⟩
        rcases hCover_k hp_6_11 with ⟨w, ⟨hw_c, hw_nb⟩, rfl⟩
        have hosc := abs_lt.mp (hOsc_k w hw_c)
        refine ⟨w, ⟨⟨hw_c, hw_nb⟩, ?_, ?_⟩, rfl⟩
        · dsimp [c_in]; dsimp [r_lo] at hp_lo; linarith [hp_lo, hosc.1, hΔr_pos]
        · dsimp [c_out]; dsimp [r_hi] at hp_hi; linarith [hp_hi, hosc.2, hΔr_pos]

      obtain ⟨j_a, σ, γ₀, hσ, hMu_ja, hCont_γ₀, hLoop_γ₀, hMaps_γ₀, hEss_γ₀, hNull_γ₀⟩ :=
        hExtractLoop N_k (π_k ⁻¹' B_in₀ ∩ N_k.carrier) (π_k ⁻¹' B_out₀ ∩ N_k.carrier)
          m_k S_fam_k ι_fam_k bic_fam_k U_in_k U_out_k Φ_k u_k r_lo r_hi c_in c_out
          hAff_k hSep_k (hMu_eq ▸ hμ_pos) hCont_Φk hInj_Φk hr_bounds hBic_both hCover_r

      have hWit : ∃ w₀ ∈ N_k.carrier, pecsLinEval u_k w₀ ∈ Set.Ioo c_in c_out ∧
          w₀ ∉ ⋃ j : Fin m_k, bic_fam_k j '' ((S_fam_k j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) := by
        let r_wit : ℝ := 10 / 64 + ((k : ℝ) + 3 / 8) * Δr
        have hr_wit_pos : 0 < r_wit := by dsimp [r_wit]; nlinarith [hΔr_pos, hk_nn]
        have hr_wit_lt11 : r_wit < 11 / 64 := by
          dsimp [r_wit]; dsimp [c_out] at hc_out_lt; linarith [hc_out_lt, hΔr_pos]
        let x_wit : R3 := BraidClosure.mkR3 (1 / 2 + r_wit) (1 / 2) (1 / 2)
        have hx_wit_lt : ∀ i : Fin 3, |x_wit i - (1 / 2 : ℝ)| < 1 / 4 := by
          intro i
          fin_cases i
          · dsimp [x_wit, BraidClosure.mkR3]; simp; rw [abs_of_pos hr_wit_pos]; linarith
          · dsimp [x_wit, BraidClosure.mkR3]; simp
          · dsimp [x_wit, BraidClosure.mkR3]; simp
        have hDist_wit : pecsPunctureDist (torus3Proj x_wit) = r_wit := by
          rw [hPuncDist_eval x_wit hx_wit_lt]
          have h0 : |x_wit 0 - (1 / 2 : ℝ)| = r_wit := by
            dsimp [x_wit, BraidClosure.mkR3]; simp [le_of_lt hr_wit_pos]
          have h1 : |x_wit 1 - (1 / 2 : ℝ)| = 0 := by
            dsimp [x_wit, BraidClosure.mkR3]; simp
          have h2 : |x_wit 2 - (1 / 2 : ℝ)| = 0 := by
            dsimp [x_wit, BraidClosure.mkR3]; simp
          rw [h0, h1, h2, max_self]
          exact max_eq_left (le_of_lt hr_wit_pos)
        have hp_wit_mem : torus3Proj x_wit ∈
            {p : Torus3 | pecsPunctureDist p ∈ Set.Icc (6 / 64 : ℝ) (11 / 64)} := by
          change 6 / 64 ≤ pecsPunctureDist (torus3Proj x_wit) ∧
            pecsPunctureDist (torus3Proj x_wit) ≤ 11 / 64
          rw [hDist_wit]
          exact ⟨by dsimp [r_wit]; nlinarith [hΔr_pos, hk_nn], le_of_lt hr_wit_lt11⟩
        rcases hCover_k hp_wit_mem with ⟨w₀, ⟨hw₀_c, _⟩, hΦw₀⟩
        have hosc0 := abs_lt.mp (hOsc_k w₀ hw₀_c)
        rw [hΦw₀, hDist_wit] at hosc0
        refine ⟨w₀, hw₀_c, ⟨?_, ?_⟩, ?_⟩
        · dsimp [c_in]; dsimp [r_wit] at hosc0; nlinarith [hosc0.1, hΔr_pos, hk_nn]
        · dsimp [c_out]; dsimp [r_wit] at hosc0; linarith [hosc0.2, hΔr_pos]
        · rintro ⟨_, ⟨j, rfl⟩, q, hq, rfl⟩
          have hlin_q := (hBic_k j q hq).2
          rw [← hu_k_eval] at hlin_q
          dsimp [r_wit] at hosc0
          linarith [hlin_q, hosc0.1, hΔr_pos]

      obtain ⟨N', π', m', S_fam', ι_fam', bic_fam', U_in', U_out',
          hAff', hInj', hImg', hBdry', hRef', hSep', hMu_lt, hBic'⟩ :=
        single_step_bicollar_cut_and_cup_handle_compression
          N_k (π_k ⁻¹' B_in₀ ∩ N_k.carrier) (π_k ⁻¹' B_out₀ ∩ N_k.carrier)
          m_k S_fam_k ι_fam_k bic_fam_k U_in_k U_out_k u_k c_in c_out j_a σ γ₀
          hLD hSphereContr hAff_k hSep_k
          (fun w hw => by rw [hu_k_eval]; exact lt_trans (hBin₀_lt (π_k w) hw.1) hc_in_gt)
          (fun w hw => by rw [hu_k_eval]; exact lt_trans hc_out_lt (hBout₀_gt (π_k w) hw.1))
          hWit
          (fun j q hq => (hBic_both j q hq).2)
          hσ hMu_ja hCont_γ₀ hLoop_γ₀ hMaps_γ₀ hEss_γ₀ hNull_γ₀

      have hMu'_lt_μ : pecsFamMu S_fam' < μ := hMu_eq ▸ hMu_lt
      have hMaps_π' : Set.MapsTo π' N'.carrier N_k.carrier := by
        intro w hw; rw [← hImg']; exact ⟨w, hw, rfl⟩
      have hBin_comp : (π_k.comp π') ⁻¹' B_in₀ ∩ N'.carrier =
          π' ⁻¹' (π_k ⁻¹' B_in₀ ∩ N_k.carrier) ∩ N'.carrier := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_preimage, LinearMap.comp_apply]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hMaps_π' h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
      have hBout_comp : (π_k.comp π') ⁻¹' B_out₀ ∩ N'.carrier =
          π' ⁻¹' (π_k ⁻¹' B_out₀ ∩ N_k.carrier) ∩ N'.carrier := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_preimage, LinearMap.comp_apply]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hMaps_π' h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
      rw [← hBin_comp, ← hBout_comp] at hSep'

      exact ih (pecsFamMu S_fam') hMu'_lt_μ (k + 1) N' (π_k.comp π')
        m' S_fam' ι_fam' bic_fam' U_in' U_out'
        (by omega) rfl hAff'
        (hInj_k.comp hInj' hMaps_π')
        (by rw [LinearMap.coe_comp, Set.image_comp, hImg', hImg_k])
        (by rw [LinearMap.coe_comp, Set.image_comp, hBdry', hBdry_k])
        (fun t'' ht'' => by
          obtain ⟨t', ht', hsub1⟩ := hRef' t'' ht''
          obtain ⟨t₀_p, ht₀_p, hsub2⟩ := hRef_k t' ht'
          refine ⟨t₀_p, ht₀_p, ?_⟩
          rw [LinearMap.coe_comp, Set.image_comp]
          exact (Set.image_mono hsub1).trans hsub2)
        hSep'
        (fun j q hq => by
          have hmem := hBic' j q hq
          rw [hu_k_eval] at hmem
          simp only [LinearMap.comp_apply, Nat.cast_add, Nat.cast_one]
          refine ⟨?_, ?_⟩
          · dsimp [c_in] at hmem; linarith [hmem.1, hΔr_pos]
          · dsimp [c_out] at hmem; linarith [hmem.2, hΔr_pos])

  have hBin₀_id : (LinearMap.id : (Fin N₀.n → ℝ) →ₗ[ℝ] (Fin N₀.n → ℝ)) ⁻¹' B_in₀ ∩ N₀.carrier =
      B_in₀ := by
    ext w; simp only [B_in₀, Set.mem_inter_iff, Set.mem_preimage, LinearMap.id_apply]; tauto
  have hBout₀_id : (LinearMap.id : (Fin N₀.n → ℝ) →ₗ[ℝ] (Fin N₀.n → ℝ)) ⁻¹' B_out₀ ∩ N₀.carrier =
      B_out₀ := by
    ext w; simp only [B_out₀, Set.mem_inter_iff, Set.mem_preimage, LinearMap.id_apply]; tauto

  obtain ⟨N_fin, π_fin, m_fin, S_fam_fin, ι_fam_N, bic_fam_N, U_in_fin, U_out_fin,
      hAff_fin, hInj_fin, hImg_fin, hBdry_fin, hRef_fin, hSep_fin, hSph_fin⟩ :=
    hStrong M₀ 0 N₀ LinearMap.id m₀ S_fam₀ ι_fam₀ bic_fam₀ U_in₀ U_out₀
      (by omega) hMu_N₀ hAff_N₀
      (fun _ _ _ _ h => h)
      (by simp) (by simp)
      (fun t₀' ht₀' => ⟨t₀', ht₀', by simp⟩)
      (by rw [hBin₀_id, hBout₀_id]; exact hSep_N₀)
      (fun j q hq => by simpa using hBic₀_bounds j q hq)

  let B_in_fin := π_fin ⁻¹' B_in₀ ∩ N_fin.carrier
  let B_out_fin := π_fin ⁻¹' B_out₀ ∩ N_fin.carrier

  obtain ⟨tets_pos, hCarr_pos, hBdry_pos, _, hAff_pos, hSep_pos, hRefPos_fin⟩ :=
    pecs_star_affine_refinement_orient_align N₀ N_fin π_fin B_in_fin B_out_fin
      m_fin S_fam_fin ι_fam_N bic_fam_N U_in_fin U_out_fin
      hAff_N₀ hAff_fin hInj_fin hImg_fin hBdry_fin hRef_fin hSep_fin

  let N_pos : ZHCombMan3 := { n := N_fin.n, tets := tets_pos }
  let π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ) := π_N₀.comp π_fin

  have hInj_pos : Set.InjOn π_pos N_pos.carrier := by
    change Set.InjOn (π_N₀ ∘ π_fin) N_pos.carrier
    rw [hCarr_pos]
    exact hInj_N₀.comp hInj_fin (fun w hw => by rw [← hImg_fin]; exact ⟨w, hw, rfl⟩)
  have hImg_pos : π_pos '' N_pos.carrier = N_raw.carrier := by
    change (π_N₀ ∘ π_fin) '' N_pos.carrier = N_raw.carrier
    rw [hCarr_pos, Set.image_comp, hImg_fin, hImg_N₀]
  have hBdryImg_pos : π_pos '' N_pos.bdryCarrier = N_raw.bdryCarrier := by
    change (π_N₀ ∘ π_fin) '' N_pos.bdryCarrier = N_raw.bdryCarrier
    rw [hBdry_pos, Set.image_comp, hBdry_fin, hBdryImg_N₀]
  have hRefPos_pos : ∀ t'' ∈ N_pos.tets, ∃ t_r ∈ N_raw.tets, pecsTetRefinesPos π_pos t'' t_r := by
    intro t'' ht''
    obtain ⟨t₀', ht₀', hpos1⟩ := hRefPos_fin t'' ht''
    obtain ⟨t_r, ht_r, hpos2⟩ := hRefPos_N₀ t₀' ht₀'
    exact ⟨t_r, ht_r, hRefinesPos_trans (hAff_N₀.1.2.2.1 t₀' ht₀') hpos1 hpos2⟩

  obtain ⟨K₁, ι_fine₁, ι_N, π₁_f, K_inner_set, K_outer_set,
      hInj_ι_fine₁, hInj_ι_N, hπ₁f_single, hπ₁f_pushN, hMan_K₁, hInj_π₁f,
      hImg_π₁f, hBdry_π₁f, ⟨φ_buf₁, hBuf_K₁_raw⟩,
      hStar_N_K₁, hTets_N_K₁, hTets_tri_K₁,
      hComp_inner, hComp_outer, hUnion_K₁, hDisj_io,
      hInter_inner, hInter_outer, hPunc_inner, hPunc_outer, hDisj_N_bdrybuf⟩ :=
    hSplice_raw N_pos π_pos hAff_pos hInj_pos hImg_pos hBdryImg_pos hRefPos_pos

  let ι₀ : Fin K₀.n → Fin K₁.n := ι_fine₁ ∘ ι_fine
  let π₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ) := π_fine.comp π₁_f
  let Q_buf₁ := Q_buf.map (pbtcMapTet ι₀)
  let t₀₁ := pbtcMapTet ι₀ t₀
  let ψ_buf₁ := pbtcPushLinear ι₀ ∘ ψ_buf
  let Φ₁ : (Fin K₁.n → ℝ) → Torus3 := Φ₀ ∘ π₁
  let ι_fam : (j : Fin m_fin) → Fin (S_fam_fin j).n → Fin K₁.n := fun j => ι_N ∘ ι_fam_N j
  let bic_fam : (j : Fin m_fin) → (Fin (S_fam_fin j).n → ℝ) × ℝ → (Fin K₁.n → ℝ) :=
    fun j q => pbtcPushLinear ι_N (bic_fam_N j q)

  have hInj_ι₀ : Function.Injective ι₀ := hInj_ι_fine₁.comp hInj_ι_fine
  have hπ₁_single : ∀ v : Fin K₀.n, π₁ (Pi.single (ι₀ v) 1) = Pi.single v 1 := by
    intro v
    change π_fine (π₁_f (Pi.single (ι_fine₁ (ι_fine v)) 1)) = Pi.single v 1
    rw [hπ₁f_single (ι_fine v), hπ_fine_single v]

  have hQ_eq : Q_f.map (pbtcMapTet ι_fine₁) = Q_buf₁ := by
    dsimp only [Q_f, Q_buf₁, ι₀]
    rw [List.map_map]
    rfl
  have ht0_eq : pbtcMapTet ι_fine₁ t₀_f = t₀₁ := rfl
  have hψ_eq : pbtcPushLinear ι_fine₁ ∘ ψ_f = ψ_buf₁ := by
    funext x
    dsimp only [ψ_f, ψ_buf₁, ι₀, Function.comp_apply]
    exact hPush_comp ι_fine₁ ι_fine (ψ_buf x)

  have hBuf_K₁ : IsPBTCValidBuffer K₁ Q_buf₁ t₀₁ ψ_buf₁ φ_buf₁ A_t0 := by
    rwa [hQ_eq, ht0_eq, hψ_eq] at hBuf_K₁_raw

  have hMaps_π₁f : Set.MapsTo π₁_f K₁.carrier K_fine.carrier := by
    intro w hw; rw [← hImg_π₁f]; exact ⟨w, hw, rfl⟩
  have hΦ₁_eq_Φf : Φ₁ = Φ_f ∘ π₁_f := rfl
  have hCont_Φ₁ : ContinuousOn Φ₁ K₁.carrier :=
    hCont_Φf.comp π₁_f.continuous_of_finiteDimensional.continuousOn hMaps_π₁f
  have hInj_Φ₁ : Set.InjOn Φ₁ K₁.carrier :=
    hInj_Φf.comp hInj_π₁f hMaps_π₁f
  have hImg_Φ₁ : Φ₁ '' K₁.carrier = Φ₀ '' K₀.carrier := by
    change (Φ₀ ∘ (π_fine ∘ π₁_f)) '' K₁.carrier = Φ₀ '' K₀.carrier
    rw [Set.image_comp, Set.image_comp, hImg_π₁f, hImg_fine]
  have hBdryImg_Φ₁ : Φ₁ '' K₁.bdryCarrier = Φ₀ '' K₀.bdryCarrier := by
    change (Φ₀ ∘ (π_fine ∘ π₁_f)) '' K₁.bdryCarrier = Φ₀ '' K₀.bdryCarrier
    rw [Set.image_comp, Set.image_comp, hBdry_π₁f, hBdryImg_fine]
  have hBdry_Φ₁ : Φ₁ '' K₁.bdryCarrier ⊆ pbtcOpenPuncture3 (1 / 16) \ punctureBox3 (3 / 64) := by
    rw [hBdryImg_Φ₁]; exact hBdry_Φ₀
  have hCover_Φ₁ : (pbtcOpenPuncture3 (1 / 16))ᶜ ⊆ Φ₁ '' (K₁.carrier \ K₁.bdryCarrier) := by
    calc (pbtcOpenPuncture3 (1 / 16))ᶜ
        ⊆ Φ_f '' (K_fine.carrier \ K_fine.bdryCarrier) := hCover_Φf
      _ ⊆ Φ_f '' (π₁_f '' (K₁.carrier \ K₁.bdryCarrier)) :=
          Set.image_mono (hDiff_img π₁_f hInj_π₁f hImg_π₁f hBdry_π₁f)
      _ = Φ₁ '' (K₁.carrier \ K₁.bdryCarrier) := (Set.image_comp Φ_f π₁_f _).symm
  have hBuf_out_K₁ : ∀ t ∈ Q_buf₁, ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
      Φ₁ w ∉ pbtcOpenPuncture3 (1 / 4) := by
    intro t' ht' w hw
    rcases List.mem_map.mp ht' with ⟨t_q, ht_q, rfl⟩
    exact hBuf_out₀ t_q ht_q (π₁ w) (hMapSimplex_mem ι₀ π₁ t_q hInj_ι₀ hπ₁_single w hw)

  have hBin_pos_eq : π_pos ⁻¹' B_in_raw ∩ N_pos.carrier = B_in_fin := by
    rw [hCarr_pos]
    ext w
    simp only [B_in_fin, B_in₀, π_pos, Set.mem_inter_iff, Set.mem_preimage, LinearMap.comp_apply]
    refine ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, ?_⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    rw [← hImg_fin]; exact ⟨w, h2, rfl⟩
  have hBout_pos_eq : π_pos ⁻¹' B_out_raw ∩ N_pos.carrier = B_out_fin := by
    rw [hCarr_pos]
    ext w
    simp only [B_out_fin, B_out₀, π_pos, Set.mem_inter_iff, Set.mem_preimage, LinearMap.comp_apply]
    refine ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, ?_⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    rw [← hImg_fin]; exact ⟨w, h2, rfl⟩

  have hInter_inner' : K_inner_set ∩ (pbtcPushLinear ι_N '' N_pos.carrier) =
      pbtcPushLinear ι_N '' B_in_fin := by
    rwa [hBin_pos_eq] at hInter_inner
  have hInter_outer' : K_outer_set ∩ (pbtcPushLinear ι_N '' N_pos.carrier) =
      pbtcPushLinear ι_N '' B_out_fin := by
    rwa [hBout_pos_eq] at hInter_outer

  have hPunc_Npos : Φ₁ '' (pbtcPushLinear ι_N '' N_pos.carrier) ⊆
      pbtcOpenPuncture3 (13 / 64) \ punctureBox3 (1 / 16) := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hw_raw : π_pos w ∈ N_raw.carrier := by rw [← hImg_pos]; exact ⟨w, hw, rfl⟩
    have hΦeq : Φ₁ (pbtcPushLinear ι_N w) = Φ_raw (π_pos w) := by
      change Φ_f (π₁_f (pbtcPushLinear ι_N w)) = Φ_f (π_raw (π_pos w))
      rw [hπ₁f_pushN w]
    rw [hΦeq]
    exact hPunc_raw ⟨π_pos w, hw_raw, rfl⟩

  have hDisj_N_bdrybuf' : Disjoint (pbtcPushLinear ι_N '' N_pos.carrier)
      (K₁.bdryCarrier ∪
        {w : Fin K₁.n → ℝ | ∃ t ∈ Q_buf₁, w ∈ zhSimplexCarrier K₁.n (zhTetFinset t)}) := by
    rwa [hQ_eq] at hDisj_N_bdrybuf

  obtain ⟨χ_in, hm_pos, hSph_K₁, hDisj_bic_K₁, hPunc_bic_K₁,
      hCont_χ, hχ_true, hχ_false, hχ_flip, hExt_K₁⟩ :=
    pecs_sphere_indicator_and_repaired_ext_extractor K₁ N_pos Q_buf₁ t₀₁ ψ_buf₁ φ_buf₁ A_t0 Φ₁
      ι_N B_in_fin B_out_fin K_inner_set K_outer_set m_fin S_fam_fin ι_fam_N bic_fam_N
      U_in_fin U_out_fin
      hInj_ι_N hMan_K₁ hAff_pos hSep_pos hSph_fin hCont_Φ₁ hInj_Φ₁
      hBdry_Φ₁ hCover_Φ₁ hBuf_out_K₁ hBuf_K₁
      hStar_N_K₁ hTets_N_K₁ hTets_tri_K₁
      hComp_inner hComp_outer hUnion_K₁ hDisj_io
      hInter_inner' hInter_outer'
      (by rw [hΦ₁_eq_Φf, Set.image_comp]; exact hPunc_inner)
      (by rw [hΦ₁_eq_Φf, Set.image_comp]; exact hPunc_outer)
      hPunc_Npos hDisj_N_bdrybuf'

  exact ⟨K₁, ι₀, π₁, m_fin, S_fam_fin, ι_fam, bic_fam, χ_in,
    hm_pos, hInj_ι₀, hπ₁_single, hMan_K₁, hCont_Φ₁, hInj_Φ₁, hImg_Φ₁, hBdryImg_Φ₁,
    ⟨φ_buf₁, hBuf_K₁⟩, hSph_K₁, hDisj_bic_K₁, hPunc_bic_K₁,
    hCont_χ, hχ_true, hχ_false, hχ_flip, hExt_K₁⟩


theorem pbtc_cone_cap_comb_orient_and_buffer : ∀ (M_ext : ZHCombMan3)
      (Q_ext : List (Fin M_ext.n × Fin M_ext.n × Fin M_ext.n × Fin M_ext.n))
      (t_ext : Fin M_ext.n × Fin M_ext.n × Fin M_ext.n × Fin M_ext.n)
      (ψ_ext : R3 → (Fin M_ext.n → ℝ))
      (φ_ext : (Fin M_ext.n → ℝ) → R3)
      (A_t0 : R3 →ᵃ[ℝ] R3)
      (S : PBTCCombSurf2)
      (ι_bdry : Fin S.n → Fin M_ext.n)
      (β : R3 → (Fin S.n → ℝ))
      (β_inv : (Fin S.n → ℝ) → R3),
      IsZHOrientablePLMan3 M_ext →
      IsPBTCValidBuffer M_ext Q_ext t_ext ψ_ext φ_ext A_t0 →
      IsPBTCComb2Sphere S →
      Function.Injective ι_bdry →
      pbtcPushLinear ι_bdry '' S.carrier = M_ext.bdryCarrier →
      ContinuousOn β (closedCube3 1 \ openCube3 1) →
      ContinuousOn β_inv S.carrier →
      Set.MapsTo β (closedCube3 1 \ openCube3 1) S.carrier →
      Set.MapsTo β_inv S.carrier (closedCube3 1 \ openCube3 1) →
      (∀ x ∈ closedCube3 1 \ openCube3 1, β_inv (β x) = x) →
      (∀ w ∈ S.carrier, β (β_inv w) = w) →
      IsZHChartPAOn (closedCube3 1) (pbtcConeMap β) →
      (∀ f ∈ S.tris, IsPiecewiseAffineMapOn stdTetSet3 (fun u =>
        if u 0 + u 1 + u 2 = 0 then (0 : R3)
        else (u 0 + u 1 + u 2) • β_inv (
          ((u 0 + u 1 + u 2)⁻¹ * u 0) • Pi.single f.1 1 +
          ((u 0 + u 1 + u 2)⁻¹ * u 1) • Pi.single f.2.1 1 +
          ((u 0 + u 1 + u 2)⁻¹ * u 2) • Pi.single f.2.2 1))) →
      ∃ (tets_cone : List (Fin (M_ext.n + 1) × Fin (M_ext.n + 1) × Fin (M_ext.n + 1) × Fin (M_ext.n + 1)))
        (ψ_cap : R3 → (Fin (M_ext.n + 1) → ℝ))
        (φ_cap : (Fin (M_ext.n + 1) → ℝ) → R3)
        (φ_buf₁₁ : (Fin (M_ext.n + 1) → ℝ) → R3),
        let W₁₁ : ZHCombMan3 := {
          n := M_ext.n + 1
          tets := M_ext.tets.map (pbtcMapTet Fin.castSucc) ++ tets_cone
        }
        let ι_M : Fin M_ext.n → Fin W₁₁.n := Fin.castSucc
        let Q_buf₁₁ := Q_ext.map (pbtcMapTet ι_M)
        let t₀₁₁ := pbtcMapTet ι_M t_ext
        let ψ_buf₁₁ := pbtcPushLinear ι_M ∘ ψ_ext
        let C_cap := ψ_cap '' closedCube3 1
        W₁₁.tets ≠ [] ∧
        (W₁₁.tets.map zhTetFinset).Nodup ∧
        (∀ t ∈ W₁₁.tets, (zhTetFinset t).card = 4) ∧
        (∀ v : Fin W₁₁.n, ∃ t ∈ W₁₁.tets, v ∈ zhTetFinset t) ∧
        (∀ f : Finset (Fin W₁₁.n), f.card = 3 → (∃ t ∈ W₁₁.tets, f ⊆ zhTetFinset t) →
          (W₁₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) ∧
        (∀ t₁ ∈ W₁₁.tets, ∀ t₂ ∈ W₁₁.tets, t₁ ≠ t₂ → ∀ a b c : Fin W₁₁.n,
          ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) ∧
        W₁₁.bdryCarrier = ∅ ∧
        (∃ (φ_apex : (Fin W₁₁.n → ℝ) → R3) (ψ_apex : R3 → (Fin W₁₁.n → ℝ)),
          ContinuousOn φ_apex (W₁₁.closedStar (Fin.last M_ext.n)) ∧
          IsZHChartPAOn (closedCube3 1) ψ_apex ∧
          (∀ t ∈ W₁₁.tets, Fin.last M_ext.n ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_apex ∘ zhStdTetEmbed W₁₁.n t)) ∧
          Set.MapsTo φ_apex (W₁₁.closedStar (Fin.last M_ext.n)) (closedCube3 1) ∧
          Set.MapsTo ψ_apex (closedCube3 1) (W₁₁.closedStar (Fin.last M_ext.n)) ∧
          (∀ w ∈ W₁₁.closedStar (Fin.last M_ext.n), ψ_apex (φ_apex w) = w) ∧
          (∀ x ∈ closedCube3 1, φ_apex (ψ_apex x) = x) ∧
          φ_apex (Pi.single (Fin.last M_ext.n) 1) = 0 ∧
          φ_apex '' {w ∈ W₁₁.closedStar (Fin.last M_ext.n) | w (Fin.last M_ext.n) = 0} =
            closedCube3 1 \ openCube3 1) ∧
        (∀ v₀ : Fin M_ext.n, v₀ ∉ Set.range ι_bdry →
          ∃ (φ_v : (Fin W₁₁.n → ℝ) → R3) (ψ_v : R3 → (Fin W₁₁.n → ℝ)),
            ContinuousOn φ_v (W₁₁.closedStar (Fin.castSucc v₀)) ∧
            IsZHChartPAOn (closedCube3 1) ψ_v ∧
            (∀ t ∈ W₁₁.tets, Fin.castSucc v₀ ∈ zhTetFinset t →
              IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed W₁₁.n t)) ∧
            Set.MapsTo φ_v (W₁₁.closedStar (Fin.castSucc v₀)) (closedCube3 1) ∧
            Set.MapsTo ψ_v (closedCube3 1) (W₁₁.closedStar (Fin.castSucc v₀)) ∧
            (∀ w ∈ W₁₁.closedStar (Fin.castSucc v₀), ψ_v (φ_v w) = w) ∧
            (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
            φ_v (Pi.single (Fin.castSucc v₀) 1) = 0 ∧
            φ_v '' {w ∈ W₁₁.closedStar (Fin.castSucc v₀) | w (Fin.castSucc v₀) = 0} =
              closedCube3 1 \ openCube3 1) ∧
        (∀ v₀ ∈ Set.range ι_bdry,
          (∃ f : Finset (Fin M_ext.n), M_ext.isBdryFace f ∧ v₀ ∈ f) ∧
          W₁₁.closedStar (Fin.castSucc v₀) =
            (pbtcLiftZero '' M_ext.closedStar v₀) ∪
            pbtcStarConeSet (M_ext.closedStar v₀ ∩ M_ext.bdryCarrier) ∧
          (∀ t ∈ tets_cone, Fin.castSucc v₀ ∈ zhTetFinset t →
            ∃ c₀ c₁ c₂ : Fin M_ext.n,
              t = (Fin.last M_ext.n, Fin.castSucc c₀, Fin.castSucc c₁, Fin.castSucc c₂) ∧
              ({c₀, c₁, c₂} : Finset (Fin M_ext.n)).card = 3 ∧
              zhSimplexCarrier M_ext.n {c₀, c₁, c₂} ⊆ M_ext.closedStar v₀ ∩ M_ext.bdryCarrier ∧
              ∃ t_M ∈ M_ext.tets, v₀ ∈ zhTetFinset t_M ∧ {c₀, c₁, c₂} ⊆ zhTetFinset t_M)) ∧
        IsPBTCValidBuffer W₁₁ Q_buf₁₁ t₀₁₁ ψ_buf₁₁ φ_buf₁₁ A_t0 ∧
        ContinuousOn ψ_cap (closedCube3 1) ∧
        ContinuousOn φ_cap C_cap ∧
        Set.MapsTo φ_cap C_cap (closedCube3 1) ∧
        (∀ x ∈ closedCube3 1, φ_cap (ψ_cap x) = x) ∧
        (∀ w ∈ C_cap, ψ_cap (φ_cap w) = w) ∧
        (∀ x ∈ closedCube3 1 \ openCube3 1,
          ψ_cap x = pbtcPushLinear ι_M (pbtcPushLinear ι_bdry (β x))) ∧
        W₁₁.carrier = (pbtcPushLinear ι_M '' M_ext.carrier) ∪ C_cap ∧
        (pbtcPushLinear ι_M '' M_ext.carrier) ∩ C_cap = ψ_cap '' (closedCube3 1 \ openCube3 1) ∧
        ψ_cap '' (closedCube3 1 \ openCube3 1) = pbtcPushLinear ι_M '' M_ext.bdryCarrier :=
by
  intro M_ext Q_ext t_ext ψ_ext φ_ext A_t0 S ι_bdry β β_inv
    hMan_M hBuf_M hSph hInj_bdry hBdry_eq
    hCont_β hCont_βinv hMaps_β hMaps_βinv hLeft_β hRight_β hPA_cone hPA_tris

  
  let N := M_ext.n
  let v_apex : Fin (N + 1) := Fin.last N
  let ι_M : Fin N → Fin (N + 1) := Fin.castSucc
  have hInj_ιM : Function.Injective ι_M := Fin.castSucc_injective N
  have hInj_comp : Function.Injective (ι_M ∘ ι_bdry) := hInj_ιM.comp hInj_bdry

  have hSingleNe : ∀ {m : ℕ} {c i : Fin m}, i ≠ c → (Pi.single c (1 : ℝ) : Fin m → ℝ) i = 0 :=
    fun h => Pi.single_eq_of_ne (M := fun _ => ℝ) h (1 : ℝ)

  have hSumSingle : ∀ {m : ℕ} (c : Fin m),
      ∑ i : Fin m, (Pi.single c (1 : ℝ) : Fin m → ℝ) i = 1 := by
    intro m c
    rw [Finset.sum_eq_single c]
    · exact Pi.single_eq_same (M := fun _ => ℝ) c (1 : ℝ)
    · intro b _ hbc; exact hSingleNe hbc
    · intro hc; exact False.elim (hc (Finset.mem_univ c))

  have hPush_single : ∀ {a b : ℕ} (ι : Fin a → Fin b) (i : Fin a),
      pbtcPushLinear ι (Pi.single i (1 : ℝ)) = Pi.single (ι i) (1 : ℝ) := by
    intro a b ι i
    change (∑ k : Fin a, ((Pi.single i (1 : ℝ) : Fin a → ℝ) k) •
        (Pi.single (ι k) (1 : ℝ) : Fin b → ℝ)) = Pi.single (ι i) (1 : ℝ)
    simp [Pi.single_apply]

  have hPush_comp : ∀ {a b c : ℕ} (ι₁ : Fin a → Fin b) (ι₂ : Fin b → Fin c) (u : Fin a → ℝ),
      pbtcPushLinear ι₂ (pbtcPushLinear ι₁ u) = pbtcPushLinear (ι₂ ∘ ι₁) u := by
    intro a b c ι₁ ι₂ u
    change pbtcPushLinear ι₂ (∑ i : Fin a, u i • Pi.single (ι₁ i) (1 : ℝ)) = _
    rw [map_sum]
    simp only [map_smul, hPush_single]
    rfl

  have hPush_left : ∀ {a b : ℕ} {ι : Fin a → Fin b}, Function.Injective ι →
      ∀ (u : Fin a → ℝ) (i : Fin a), pbtcPushLinear ι u (ι i) = u i := by
    intro a b ι hι u i
    change (∑ k : Fin a, u k • Pi.single (ι k) (1 : ℝ)) (ι i) = u i
    rw [Finset.sum_apply]
    have hterm : ∀ k : Fin a, (u k • Pi.single (ι k) (1 : ℝ)) (ι i) =
        if k = i then u i else 0 := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [Pi.single_apply]
      · have hne : ι i ≠ ι k := fun hEq => hki (hι hEq.symm)
        simp [Pi.single_apply, hne, hki]
    simp [hterm]

  have hPush_out : ∀ {a b : ℕ} (ι : Fin a → Fin b) (u : Fin a → ℝ) (j : Fin b),
      j ∉ Set.range ι → pbtcPushLinear ι u j = 0 := by
    intro a b ι u j hj
    change (∑ k : Fin a, u k • Pi.single (ι k) (1 : ℝ)) j = 0
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : j ≠ ι k := fun hEq => hj ⟨k, hEq.symm⟩
    simp [Pi.single_apply, hne]

  have hPush_sum : ∀ {a b : ℕ} (ι : Fin a → Fin b) (u : Fin a → ℝ),
      ∑ j : Fin b, pbtcPushLinear ι u j = ∑ i : Fin a, u i := by
    intro a b ι u
    change ∑ j : Fin b, (∑ i : Fin a, u i • Pi.single (ι i) (1 : ℝ)) j = _
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, hSumSingle, mul_one]

  have hLift_eq_push : ∀ {m : ℕ} (u : Fin m → ℝ),
      pbtcLiftZero u = pbtcPushLinear Fin.castSucc u := by
    intro m u
    ext i
    refine Fin.lastCases ?_ ?_ i
    · have hlt : ¬ (Fin.last m).val < m := Nat.lt_irrefl m
      have hout : Fin.last m ∉ Set.range (Fin.castSucc : Fin m → Fin (m + 1)) := by
        rintro ⟨k, hk⟩; exact Fin.castSucc_ne_last k hk
      rw [pbtcLiftZero, dif_neg hlt, hPush_out _ _ _ hout]
    · intro k
      rw [hPush_left (Fin.castSucc_injective m) u k]
      dsimp [pbtcLiftZero]
      exact if_pos k.isLt

  have hPush_simplex : ∀ {a b : ℕ} {ι : Fin a → Fin b}, Function.Injective ι →
      ∀ (s : Finset (Fin a)),
        pbtcPushLinear ι '' zhSimplexCarrier a s = zhSimplexCarrier b (s.image ι) := by
    intro a b ι hι s
    ext w
    constructor
    · rintro ⟨u, ⟨hu0, hu1, hus⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro j
        change 0 ≤ (∑ i : Fin a, u i • Pi.single (ι i) (1 : ℝ)) j
        rw [Finset.sum_apply]
        refine Finset.sum_nonneg fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs
        · linarith [hu0 i]
        · norm_num
      · rw [hPush_sum, hu1]
      · intro j hj
        change (∑ i : Fin a, u i • Pi.single (ι i) (1 : ℝ)) j = 0
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases his : i ∈ s
        · have hne : j ≠ ι i := fun hEq => hj (hEq ▸ Finset.mem_image_of_mem ι his)
          simp [Pi.single_apply, hne]
        · simp [hus i his]
    · rintro ⟨hw0, hw1, hws⟩
      let u : Fin a → ℝ := fun i => w (ι i)
      have hpu : pbtcPushLinear ι u = w := by
        ext j
        by_cases hj : j ∈ Set.range ι
        · rcases hj with ⟨i, rfl⟩
          exact hPush_left hι u i
        · have hj_nin : j ∉ s.image ι := by
            rintro hmem
            rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
            exact hj ⟨i, rfl⟩
          rw [hPush_out ι u j hj, hws j hj_nin]
      refine ⟨u, ⟨fun i => hw0 (ι i), ?_, ?_⟩, hpu⟩
      · rw [← hPush_sum ι u, hpu, hw1]
      · intro i hi
        have hnin : ι i ∉ s.image ι := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨k, hk, hEq⟩
          exact hi (hι hEq ▸ hk)
        exact hws (ι i) hnin

  have hSingleSimplex : ∀ {m : ℕ} {s : Finset (Fin m)} {c : Fin m},
      c ∈ s → Pi.single c (1 : ℝ) ∈ zhSimplexCarrier m s := by
    intro m s c hc
    refine ⟨?_, hSumSingle c, ?_⟩
    · intro i
      by_cases h : i = c
      · rw [h, Pi.single_eq_same]; norm_num
      · rw [hSingleNe h]
    · intro i hi
      exact hSingleNe (fun hEq => hi (hEq ▸ hc))

  have hConeSimplexEq : ∀ {m : ℕ} (F : Finset (Fin m)), F.Nonempty →
      zhSimplexCarrier (m + 1) (insert (Fin.last m) (F.image Fin.castSucc)) =
        pbtcStarConeSet (zhSimplexCarrier m F) := by
    intro m F hFne
    ext w
    constructor
    · rintro ⟨hw0, hw1, hws⟩
      have hw_last_le : w (Fin.last m) ≤ 1 := by
        have hle : w (Fin.last m) ≤ ∑ i : Fin (m + 1), w i :=
          Finset.single_le_sum (fun i _ => hw0 i) (Finset.mem_univ _)
        linarith
      by_cases hlast1 : w (Fin.last m) = 1
      · rcases hFne with ⟨x₀, hx₀⟩
        refine ⟨0, ⟨by norm_num, by norm_num⟩, Pi.single x₀ 1, hSingleSimplex hx₀, ?_⟩
        ext i
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        by_cases hi : i = Fin.last m
        · rw [hi, hlast1, Pi.single_eq_same]
        · rw [hSingleNe hi]
          have hsum_rest : ∑ j ∈ Finset.univ.erase (Fin.last m), w j = 0 := by
            have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ (Fin.last m))
            linarith
          have himem : i ∈ Finset.univ.erase (Fin.last m) :=
            Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
          exact le_antisymm
            (le_trans (Finset.single_le_sum (fun j _ => hw0 j) himem) (le_of_eq hsum_rest))
            (hw0 i)
      · let s : ℝ := 1 - w (Fin.last m)
        have hs_pos : 0 < s := by
          have hlt : w (Fin.last m) < 1 := lt_of_le_of_ne hw_last_le hlast1
          dsimp [s]; linarith
        have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        have hs_le1 : s ≤ 1 := by dsimp [s]; linarith [hw0 (Fin.last m)]
        let w' : Fin (m + 1) → ℝ := s⁻¹ • (w - w (Fin.last m) • Pi.single (Fin.last m) (1 : ℝ))
        have hw'_last : w' (Fin.last m) = 0 := by
          dsimp [w']
          simp [Pi.single_eq_same]
        have hw'_mem : w' ∈ zhSimplexCarrier (m + 1) (F.image Fin.castSucc) := by
          refine ⟨?_, ?_, ?_⟩
          · intro i
            by_cases hi : i = Fin.last m
            · rw [hi, hw'_last]
            · dsimp [w']
              simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hSingleNe hi, mul_zero, sub_zero]
              exact mul_nonneg (inv_nonneg.mpr (le_of_lt hs_pos)) (hw0 i)
          · dsimp [w']
            simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
              Finset.sum_sub_distrib, hSumSingle, mul_one, hw1]
            exact inv_mul_cancel₀ hs_ne
          · intro i hi
            by_cases hil : i = Fin.last m
            · rw [hil, hw'_last]
            · have hi_ins : i ∉ insert (Fin.last m) (F.image Fin.castSucc) := by
                simp [hil, hi]
              dsimp [w']
              simp [hws i hi_ins, hSingleNe hil]
        rw [← hPush_simplex (Fin.castSucc_injective m) F] at hw'_mem
        rcases hw'_mem with ⟨z, hzF, hzEq⟩
        refine ⟨s, ⟨le_of_lt hs_pos, hs_le1⟩, z, hzF, ?_⟩
        rw [hLift_eq_push, hzEq]
        dsimp [w', s]
        rw [smul_inv_smul₀ hs_ne]
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
    · rintro ⟨s, ⟨hs0, hs1⟩, z, hzF, rfl⟩
      have h1s : 0 ≤ 1 - s := by linarith
      have hz_img : pbtcLiftZero z ∈ zhSimplexCarrier (m + 1) (F.image Fin.castSucc) := by
        rw [hLift_eq_push, ← hPush_simplex (Fin.castSucc_injective m) F]
        exact Set.mem_image_of_mem _ hzF
      rcases hz_img with ⟨hz0, hz1, hzs⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hp : 0 ≤ (Pi.single (Fin.last m) (1 : ℝ) : Fin (m + 1) → ℝ) i := by
          by_cases h : i = Fin.last m
          · rw [h, Pi.single_eq_same]; norm_num
          · rw [hSingleNe h]
        exact add_nonneg (mul_nonneg h1s hp) (mul_nonneg hs0 (hz0 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSumSingle, hz1, mul_one]
        ring
      · intro i hi
        simp only [Finset.mem_insert, not_or] at hi
        simp [hSingleNe hi.1, hzs i hi.2]

  
  let baryOf : ∀ (m : ℕ), Finset (Fin m) → (Fin m → ℝ) :=
    fun _ s i => if i ∈ s then (s.card : ℝ)⁻¹ else 0

  have hBaryMem : ∀ {m : ℕ} {s : Finset (Fin m)}, s.Nonempty →
      baryOf m s ∈ zhSimplexCarrier m s := by
    intro m s hsne
    have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hsne)
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp [baryOf]
      split_ifs
      · exact inv_nonneg.mpr (le_of_lt hpos)
      · norm_num
    · dsimp [baryOf]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hpos)]
    · intro i hi
      dsimp [baryOf]
      exact if_neg hi

  let F_M : (Fin S.n × Fin S.n × Fin S.n) → Finset (Fin N) :=
    fun f => (pbtcTriFinset f).image ι_bdry

  have hFM_card3 : ∀ f ∈ S.tris, (F_M f).card = 3 := by
    intro f hf
    dsimp [F_M]
    rw [Finset.card_image_of_injective _ hInj_bdry]
    exact hSph.1.2.2.1 f hf

  have hFM_isBdry : ∀ f ∈ S.tris, M_ext.isBdryFace (F_M f) := by
    intro f hf
    have hcard3 := hFM_card3 f hf
    have hne : (F_M f).Nonempty := Finset.card_pos.mp (by omega)
    have hb_mem : baryOf N (F_M f) ∈ M_ext.bdryCarrier := by
      rw [← hBdry_eq]
      have hb_simp : baryOf N (F_M f) ∈ pbtcPushLinear ι_bdry '' zhSimplexCarrier S.n (pbtcTriFinset f) := by
        rw [hPush_simplex hInj_bdry (pbtcTriFinset f)]
        exact hBaryMem hne
      rcases hb_simp with ⟨u, hu, hEq⟩
      exact ⟨u, ⟨f, hf, hu⟩, hEq⟩
    rcases hb_mem with ⟨F, hFBdry, hbF⟩
    have hSub : F_M f ⊆ F := by
      intro x hx
      by_contra hxF
      have hzero : baryOf N (F_M f) x = 0 := hbF.2.2 x hxF
      dsimp [baryOf] at hzero
      rw [if_pos hx, hcard3] at hzero
      norm_num at hzero
    have hEq : F_M f = F := Finset.eq_of_subset_of_card_le hSub (by linarith [hFBdry.1])
    rwa [hEq]

  have hBdry_eq_FM : ∀ F : Finset (Fin N), M_ext.isBdryFace F → ∃ f ∈ S.tris, F = F_M f := by
    intro F hFBdry
    have hne : F.Nonempty := Finset.card_pos.mp (by linarith [hFBdry.1])
    have hb_bdry : baryOf N F ∈ M_ext.bdryCarrier := ⟨F, hFBdry, hBaryMem hne⟩
    rw [← hBdry_eq] at hb_bdry
    rcases hb_bdry with ⟨u, ⟨f, hf, hu⟩, hEq⟩
    have hb_FM : baryOf N F ∈ zhSimplexCarrier N (F_M f) := by
      rw [← hPush_simplex hInj_bdry (pbtcTriFinset f)]
      exact ⟨u, hu, hEq⟩
    have hSub : F ⊆ F_M f := by
      intro x hx
      by_contra hxFM
      have hzero : baryOf N F x = 0 := hb_FM.2.2 x hxFM
      dsimp [baryOf] at hzero
      rw [if_pos hx, hFBdry.1] at hzero
      norm_num at hzero
    exact ⟨f, hf, Finset.eq_of_subset_of_card_le hSub (by linarith [hFM_card3 f hf, hFBdry.1])⟩

  have hNodup_Stris : S.tris.Nodup := List.Nodup.of_map pbtcTriFinset hSph.1.2.1
  have hNodup_Mtets : M_ext.tets.Nodup := List.Nodup.of_map zhTetFinset hMan_M.2.1

  have hFM_inj : ∀ f₁ ∈ S.tris, ∀ f₂ ∈ S.tris, F_M f₁ = F_M f₂ → f₁ = f₂ := by
    intro f₁ hf₁ f₂ hf₂ hEq
    have hTriEq : pbtcTriFinset f₁ = pbtcTriFinset f₂ := Finset.image_injective hInj_bdry hEq
    exact List.inj_on_of_nodup_map hSph.1.2.1 hf₁ hf₂ hTriEq

  have hFilterEqOne : ∀ {α : Type} {l : List α} (p : α → Bool) (x₀ : α),
      l.Nodup → x₀ ∈ l → (∀ x ∈ l, p x = true ↔ x = x₀) →
      (l.filter p).length = 1 := by
    intro α l p x₀ hnd hx₀ hp
    induction l with
    | nil => cases hx₀
    | cons a as ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha_nin, hnd_as⟩
      by_cases hax : a = x₀
      · subst hax
        have hpa : p a = true := (hp a List.mem_cons_self).mpr rfl
        have hnil : as.filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy hpy
          have hyx : y = a := (hp y (List.mem_cons_of_mem a hy)).mp hpy
          exact ha_nin (hyx ▸ hy)
        simp [List.filter_cons, hpa, hnil]
      · have hpa : p a = false := Bool.eq_false_iff.mpr fun h =>
          hax ((hp a List.mem_cons_self).mp h)
        have hx₀_as : x₀ ∈ as := (List.mem_cons.mp hx₀).resolve_left (Ne.symm hax)
        simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte]
        exact ih hnd_as hx₀_as (fun y hy => hp y (List.mem_cons_of_mem a hy))

  
  let makeConeTet : Fin N → Fin N → Fin N →
      Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin (N + 1) :=
    fun b₀ b₁ b₂ =>
      if M_ext.tets.any (fun t => zhTetHasOrientedFace t b₀ b₁ b₂) then
        (v_apex, ι_M b₀, ι_M b₂, ι_M b₁)
      else
        (v_apex, ι_M b₀, ι_M b₁, ι_M b₂)

  let coneTetOf : (Fin S.n × Fin S.n × Fin S.n) →
      Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin (N + 1) :=
    fun f => makeConeTet (ι_bdry f.1) (ι_bdry f.2.1) (ι_bdry f.2.2)

  let tets_cone := S.tris.map coneTetOf
  let W₁₁ : ZHCombMan3 := {
    n := N + 1
    tets := M_ext.tets.map (pbtcMapTet ι_M) ++ tets_cone
  }

  have hMapTetFinset : ∀ {a b : ℕ} (ι : Fin a → Fin b) (t : Fin a × Fin a × Fin a × Fin a),
      zhTetFinset (pbtcMapTet ι t) = (zhTetFinset t).image ι := by
    intro a b ι t
    ext x
    simp [zhTetFinset, pbtcMapTet]

  have hConeTetFinset : ∀ f : Fin S.n × Fin S.n × Fin S.n,
      zhTetFinset (coneTetOf f) = insert v_apex ((F_M f).image ι_M) := by
    intro f
    dsimp [coneTetOf, makeConeTet, F_M, pbtcTriFinset]
    split_ifs <;> {
      ext x
      simp only [zhTetFinset, Finset.image_insert, Finset.image_singleton,
        Finset.mem_insert, Finset.mem_singleton]
      try tauto
    }

  have hv_not_in_map : ∀ s : Finset (Fin N), v_apex ∉ s.image ι_M := by
    intro s hmem
    rcases Finset.mem_image.mp hmem with ⟨x, _, hEq⟩
    exact Fin.castSucc_ne_last x hEq

  have hW_ne : W₁₁.tets ≠ [] := by
    intro hnil
    have h1 := (List.append_eq_nil_iff.mp hnil).1
    rw [List.map_eq_nil_iff] at h1
    exact hMan_M.1 h1

  have hW_nodup : (W₁₁.tets.map zhTetFinset).Nodup := by
    dsimp [W₁₁]
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · have hEq : (M_ext.tets.map (pbtcMapTet ι_M)).map zhTetFinset =
          (M_ext.tets.map zhTetFinset).map (fun s => s.image ι_M) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun t _ => hMapTetFinset ι_M t
      rw [hEq]
      exact hMan_M.2.1.map (Finset.image_injective hInj_ιM)
    · rw [List.map_map]
      refine List.Nodup.map_on ?_ hNodup_Stris
      intro f₁ hf₁ f₂ hf₂ hEq
      dsimp [Function.comp] at hEq
      rw [hConeTetFinset f₁, hConeTetFinset f₂] at hEq
      have hErase : (insert v_apex ((F_M f₁).image ι_M)).erase v_apex =
          (insert v_apex ((F_M f₂).image ι_M)).erase v_apex := congrArg (·.erase v_apex) hEq
      rw [Finset.erase_insert (hv_not_in_map _), Finset.erase_insert (hv_not_in_map _)] at hErase
      exact hFM_inj f₁ hf₁ f₂ hf₂ (Finset.image_injective hInj_ιM hErase)
    · intro s₁ hs₁ s₂ hs₂ hEq
      rcases List.mem_map.mp hs₁ with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp ht₁ with ⟨t_M, _, rfl⟩
      rcases List.mem_map.mp hs₂ with ⟨t₂, ht₂, rfl⟩
      rcases List.mem_map.mp ht₂ with ⟨f, _, rfl⟩
      rw [hMapTetFinset, hConeTetFinset] at hEq
      have hmem : v_apex ∈ (zhTetFinset t_M).image ι_M := by
        rw [hEq]; exact Finset.mem_insert_self _ _
      exact hv_not_in_map _ hmem

  have hW_card4 : ∀ t ∈ W₁₁.tets, (zhTetFinset t).card = 4 := by
    intro t ht
    rcases List.mem_append.mp ht with ht_map | ht_cone
    · rcases List.mem_map.mp ht_map with ⟨t_M, ht_M, rfl⟩
      rw [hMapTetFinset, Finset.card_image_of_injective _ hInj_ιM]
      exact hMan_M.2.2.1 t_M ht_M
    · rcases List.mem_map.mp ht_cone with ⟨f, hf, rfl⟩
      rw [hConeTetFinset, Finset.card_insert_of_notMem (hv_not_in_map _),
        Finset.card_image_of_injective _ hInj_ιM, hFM_card3 f hf]

  have hW_vert : ∀ v : Fin W₁₁.n, ∃ t ∈ W₁₁.tets, v ∈ zhTetFinset t := by
    intro v
    refine Fin.lastCases ?_ ?_ v
    · cases hStris : S.tris with
      | nil => exact False.elim (hSph.1.1 hStris)
      | cons f₀ fs =>
        refine ⟨coneTetOf f₀, List.mem_append_right _ (List.mem_map.mpr ⟨f₀, by simp [hStris], rfl⟩), ?_⟩
        rw [hConeTetFinset]
        exact Finset.mem_insert_self _ _
    · intro v₀
      obtain ⟨t_M, ht_M, hv₀⟩ := hMan_M.2.2.2.1 v₀
      refine ⟨pbtcMapTet ι_M t_M, List.mem_append_left _ (List.mem_map_of_mem ht_M), ?_⟩
      rw [hMapTetFinset]
      exact Finset.mem_image_of_mem ι_M hv₀

  have hW_face2 : ∀ G : Finset (Fin W₁₁.n), G.card = 3 → (∃ t ∈ W₁₁.tets, G ⊆ zhTetFinset t) →
      (W₁₁.tets.filter (fun t => decide (G ⊆ zhTetFinset t))).length = 2 := by
    intro G hG3 ⟨t₀, ht₀, hGt₀⟩
    dsimp [W₁₁]
    rw [List.filter_append, List.length_append, List.filter_map, List.length_map,
      List.filter_map, List.length_map]
    by_cases hv : v_apex ∈ G
    · have hOld0 : (M_ext.tets.filter
          ((fun t => decide (G ⊆ zhTetFinset t)) ∘ pbtcMapTet ι_M)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro t_M _ hdec
        dsimp [Function.comp] at hdec
        rw [decide_eq_true_eq, hMapTetFinset] at hdec
        exact hv_not_in_map _ (hdec hv)
      rw [hOld0, zero_add]
      have ht₀_cone : t₀ ∈ tets_cone := by
        rcases List.mem_append.mp ht₀ with ht₀_map | ht₀_c
        · rcases List.mem_map.mp ht₀_map with ⟨t_M, _, rfl⟩
          rw [hMapTetFinset] at hGt₀
          exact False.elim (hv_not_in_map _ (hGt₀ hv))
        · exact ht₀_c
      rcases List.mem_map.mp ht₀_cone with ⟨f₀, hf₀, rfl⟩
      let G' := G.erase v_apex
      have hG'_card : G'.card = 2 := by
        dsimp [G']
        rw [Finset.card_erase_of_mem hv, hG3]
      have hG_eq_ins : insert v_apex G' = G := Finset.insert_erase hv
      have hG'_sub : G' ⊆ (pbtcTriFinset f₀).image (ι_M ∘ ι_bdry) := by
        intro w hw
        have hwG : w ∈ G := Finset.mem_of_mem_erase hw
        have hwne : w ≠ v_apex := Finset.ne_of_mem_erase hw
        have hmem := hGt₀ hwG
        rw [hConeTetFinset, Finset.mem_insert] at hmem
        have hmem' := hmem.resolve_left hwne
        dsimp [F_M] at hmem'
        rwa [Finset.image_image] at hmem'
      let e : Finset (Fin S.n) := Finset.univ.filter (fun u => (ι_M ∘ ι_bdry) u ∈ G')
      have he_img : e.image (ι_M ∘ ι_bdry) = G' := by
        ext w
        simp only [e, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hw
          rcases Finset.mem_image.mp (hG'_sub hw) with ⟨u, _, rfl⟩
          exact ⟨u, hw, rfl⟩
      have he_card2 : e.card = 2 := by
        have h1 := Finset.card_image_of_injective e hInj_comp
        rw [he_img, hG'_card] at h1
        exact h1.symm
      have hConePred : ∀ f : Fin S.n × Fin S.n × Fin S.n,
          (((fun t => decide (G ⊆ zhTetFinset t)) ∘ coneTetOf) f = true) ↔
          decide (e ⊆ pbtcTriFinset f) = true := by
        intro f
        dsimp [Function.comp]
        rw [decide_eq_true_eq, decide_eq_true_eq, hConeTetFinset, ← hG_eq_ins]
        constructor
        · intro hSub u hu
          have hmem : (ι_M ∘ ι_bdry) u ∈ insert v_apex ((F_M f).image ι_M) :=
            hSub (Finset.mem_insert_of_mem (he_img ▸ Finset.mem_image_of_mem _ hu))
          rw [Finset.mem_insert] at hmem
          have hmem' := hmem.resolve_left (Fin.castSucc_ne_last _)
          dsimp [F_M] at hmem'
          rw [Finset.image_image] at hmem'
          rcases Finset.mem_image.mp hmem' with ⟨u', hu', hEq⟩
          exact hInj_comp hEq ▸ hu'
        · intro hSub w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Finset.mem_insert_self _ _
          · rw [← he_img] at hw'
            rcases Finset.mem_image.mp hw' with ⟨u, hu, rfl⟩
            apply Finset.mem_insert_of_mem
            dsimp [F_M]
            rw [Finset.image_image]
            exact Finset.mem_image_of_mem (ι_M ∘ ι_bdry) (hSub hu)
      have hFilterEq : S.tris.filter (((fun t => decide (G ⊆ zhTetFinset t)) ∘ coneTetOf)) =
          S.tris.filter (fun f => decide (e ⊆ pbtcTriFinset f)) := by
        refine List.filter_congr fun f _ => ?_
        exact Bool.eq_iff_iff.mpr (hConePred f)
      rw [hFilterEq]
      have he_f₀ : e ⊆ pbtcTriFinset f₀ :=
        of_decide_eq_true ((hConePred f₀).mp (decide_eq_true hGt₀))
      have he_edge : e ∈ S.edgeSet := by
        simp only [PBTCCombSurf2.edgeSet, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        exact ⟨he_card2, List.length_pos_of_mem (List.mem_filter.mpr ⟨hf₀, decide_eq_true he_f₀⟩)⟩
      exact hSph.1.2.2.2.2.1 e he_edge
    · let F : Finset (Fin N) := Finset.univ.filter (fun x => ι_M x ∈ G)
      have hF_img : F.image ι_M = G := by
        ext w
        simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hw
          refine Fin.lastCases ?_ (fun x hx => ⟨x, hx, rfl⟩) w hw
          intro hlast
          exact False.elim (hv hlast)
      have hF3 : F.card = 3 := by
        have h1 := Finset.card_image_of_injective F hInj_ιM
        rw [hF_img, hG3] at h1
        exact h1.symm
      have hOldEq : M_ext.tets.filter (((fun t => decide (G ⊆ zhTetFinset t)) ∘ pbtcMapTet ι_M)) =
          M_ext.tets.filter (fun t_M => decide (F ⊆ zhTetFinset t_M)) := by
        refine List.filter_congr fun t_M _ => ?_
        dsimp [Function.comp]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hMapTetFinset, ← hF_img]
        exact ⟨fun h x hx => by
          rcases Finset.mem_image.mp (h (Finset.mem_image_of_mem ι_M hx)) with ⟨y, hy, hEq⟩
          exact hInj_ιM hEq ▸ hy,
          fun h => Finset.image_subset_image h⟩
      rw [hOldEq]
      have hConePred : ∀ f ∈ S.tris,
          (((fun t => decide (G ⊆ zhTetFinset t)) ∘ coneTetOf) f = true) ↔ F = F_M f := by
        intro f hf
        dsimp [Function.comp]
        rw [decide_eq_true_eq, hConeTetFinset]
        constructor
        · intro hSub
          have hSub' : F ⊆ F_M f := by
            intro x hx
            have hmem := hSub (hF_img ▸ Finset.mem_image_of_mem ι_M hx)
            rw [Finset.mem_insert] at hmem
            rcases Finset.mem_image.mp (hmem.resolve_left (Fin.castSucc_ne_last x)) with ⟨y, hy, hEq⟩
            exact hInj_ιM hEq ▸ hy
          exact Finset.eq_of_subset_of_card_le hSub' (by linarith [hFM_card3 f hf])
        · intro hEq
          rw [← hF_img, hEq]
          exact fun w hw => Finset.mem_insert_of_mem hw
      rcases List.mem_append.mp ht₀ with ht₀_map | ht₀_cone
      · rcases List.mem_map.mp ht₀_map with ⟨t_M, ht_M, rfl⟩
        have hFtM : F ⊆ zhTetFinset t_M := by
          intro x hx
          have hmem := hGt₀ (hF_img ▸ Finset.mem_image_of_mem ι_M hx)
          rw [hMapTetFinset] at hmem
          rcases Finset.mem_image.mp hmem with ⟨y, hy, hEq⟩
          exact hInj_ιM hEq ▸ hy
        rcases hMan_M.2.2.2.2.1 F hF3 ⟨t_M, ht_M, hFtM⟩ with hlen1 | hlen2
        · rw [hlen1]
          obtain ⟨f₀, hf₀, hFF₀⟩ := hBdry_eq_FM F ⟨hF3, hlen1⟩
          have hCone1 : (S.tris.filter (((fun t => decide (G ⊆ zhTetFinset t)) ∘ coneTetOf))).length = 1 :=
            hFilterEqOne _ f₀ hNodup_Stris hf₀ fun f hf =>
              (hConePred f hf).trans ⟨fun h => hFM_inj f hf f₀ hf₀ (h.symm.trans hFF₀),
                fun h => by rw [h, hFF₀]⟩
          rw [hCone1]
        · rw [hlen2]
          have hCone0 : (S.tris.filter (((fun t => decide (G ⊆ zhTetFinset t)) ∘ coneTetOf))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro f hf htrue
            have hEq := (hConePred f hf).mp htrue
            have hB := (hFM_isBdry f hf).2
            rw [← hEq, hlen2] at hB
            norm_num at hB
          rw [hCone0]
      · rcases List.mem_map.mp ht₀_cone with ⟨f₀, hf₀, rfl⟩
        have hFF₀ : F = F_M f₀ := (hConePred f₀ hf₀).mp (decide_eq_true hGt₀)
        have hlen1 : (M_ext.tets.filter (fun t_M => decide (F ⊆ zhTetFinset t_M))).length = 1 := by
          rw [hFF₀]; exact (hFM_isBdry f₀ hf₀).2
        have hCone1 : (S.tris.filter (((fun t => decide (G ⊆ zhTetFinset t)) ∘ coneTetOf))).length = 1 :=
          hFilterEqOne _ f₀ hNodup_Stris hf₀ fun f hf =>
            (hConePred f hf).trans ⟨fun h => hFM_inj f hf f₀ hf₀ (h.symm.trans hFF₀),
              fun h => by rw [h, hFF₀]⟩
        rw [hlen1, hCone1]

  have hW_bdry_empty : W₁₁.bdryCarrier = ∅ := by
    ext w
    simp only [ZHCombMan3.bdryCarrier, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨G, ⟨hG3, hlen1⟩, _⟩
    cases hflt : W₁₁.tets.filter (fun t => decide (G ⊆ zhTetFinset t)) with
    | nil => rw [hflt] at hlen1; simp at hlen1
    | cons t ts =>
      have ht : t ∈ W₁₁.tets.filter (fun t => decide (G ⊆ zhTetFinset t)) := by
        rw [hflt]; exact List.mem_cons_self
      rw [List.mem_filter, decide_eq_true_eq] at ht
      have hlen2 := hW_face2 G hG3 ⟨t, ht.1, ht.2⟩
      omega

  
  have hTetDistinct4 : ∀ {m : ℕ} {t : Fin m × Fin m × Fin m × Fin m},
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro m t h4
    rcases t with ⟨q₀, q₁, q₂, q₃⟩
    dsimp [zhTetFinset] at h4 ⊢
    have hnot : ∀ {a : Fin m} {s : Finset (Fin m)}, s.card ≤ 3 → (insert a s).card = 4 → a ∉ s := by
      intro a s hs hcard ha
      rw [Finset.insert_eq_of_mem ha] at hcard
      omega
    have hc3 : ({q₁, q₂, q₃} : Finset (Fin m)).card ≤ 3 := by
      calc ({q₁, q₂, q₃} : Finset (Fin m)).card
          ≤ ({q₂, q₃} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({q₃} : Finset (Fin m)).card + 1 + 1 := by linarith [Finset.card_insert_le q₂ {q₃}]
        _ = 3 := by simp
    have hq0_nin : q₀ ∉ ({q₁, q₂, q₃} : Finset (Fin m)) := hnot hc3 h4
    have h3 : ({q₁, q₂, q₃} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem hq0_nin] at h4; omega
    have hq1_nin : q₁ ∉ ({q₂, q₃} : Finset (Fin m)) := by
      intro h1
      rw [Finset.insert_eq_of_mem h1] at h3
      have := Finset.card_insert_le q₂ ({q₃} : Finset (Fin m))
      simp at this; omega
    have h2 : ({q₂, q₃} : Finset (Fin m)).card = 2 := by
      rw [Finset.card_insert_of_notMem hq1_nin] at h3; omega
    have hq23 : q₂ ≠ q₃ := by
      intro hEq; subst hEq; simp at h2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq0_nin hq1_nin
    exact ⟨hq0_nin.1, hq0_nin.2.1, hq0_nin.2.2, hq1_nin.1, hq1_nin.2, hq23⟩

  have hFaceMemCard3 : ∀ {m : ℕ} {t : Fin m × Fin m × Fin m × Fin m} {a b c : Fin m},
      (zhTetFinset t).card = 4 →
      zhTetHasOrientedFace t a b c = true →
      ({a, b, c} : Finset (Fin m)) ⊆ zhTetFinset t ∧ ({a, b, c} : Finset (Fin m)).card = 3 ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c := by
    intro m t a b c h4 hFace
    rcases hTetDistinct4 h4 with ⟨h01, h02, h03, h12, h13, h23⟩
    have hCycle : ∀ {u v w : Fin m}, u ≠ v → u ≠ w → v ≠ w →
        u ∈ zhTetFinset t → v ∈ zhTetFinset t → w ∈ zhTetFinset t →
        zhEvenCycle3 u v w a b c = true →
        ({a, b, c} : Finset (Fin m)) ⊆ zhTetFinset t ∧ ({a, b, c} : Finset (Fin m)).card = 3 ∧
        a ≠ b ∧ b ≠ c ∧ a ≠ c := by
      intro u v w huv huw hvw hu hv hw hec
      simp only [zhEvenCycle3, decide_eq_true_eq] at hec
      have hcard3_uvw : ({u, v, w} : Finset (Fin m)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
          Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
      rcases hec with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
      · rw [ha, hb, hc]
        refine ⟨?_, hcard3_uvw, huv, hvw, huw⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [ha, hb, hc]
        have heq : ({v, w, u} : Finset (Fin m)) = {u, v, w} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
        refine ⟨?_, heq ▸ hcard3_uvw, hvw, huw.symm, huv.symm⟩
        intro z hz; rw [heq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [ha, hb, hc]
        have heq : ({w, u, v} : Finset (Fin m)) = {u, v, w} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
        refine ⟨?_, heq ▸ hcard3_uvw, huw.symm, huv, hvw.symm⟩
        intro z hz; rw [heq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
    have ht0 : t.1 ∈ zhTetFinset t := by simp [zhTetFinset]
    have ht1 : t.2.1 ∈ zhTetFinset t := by simp [zhTetFinset]
    have ht2 : t.2.2.1 ∈ zhTetFinset t := by simp [zhTetFinset]
    have ht3 : t.2.2.2 ∈ zhTetFinset t := by simp [zhTetFinset]
    simp only [zhTetHasOrientedFace, Bool.or_eq_true] at hFace
    rcases hFace with ((hf0 | hf1) | hf2) | hf3
    · exact hCycle h12 h13 h23 ht1 ht2 ht3 hf0
    · exact hCycle h03 h02 h23.symm ht0 ht3 ht2 hf1
    · exact hCycle h01 h03 h13 ht0 ht1 ht3 hf2
    · exact hCycle h02 h01 h12.symm ht0 ht2 ht1 hf3

  have hFaceCyc : ∀ {m : ℕ} {t' : Fin m × Fin m × Fin m × Fin m} {a b c : Fin m},
      zhTetHasOrientedFace t' a b c = true →
      zhTetHasOrientedFace t' b c a = true := by
    intro m t' a b c h
    have hec : ∀ x y z : Fin m, zhEvenCycle3 x y z a b c = true → zhEvenCycle3 x y z b c a = true := by
      intro x y z hh
      simp only [zhEvenCycle3, decide_eq_true_eq] at hh ⊢
      tauto
    simp only [zhTetHasOrientedFace, Bool.or_eq_true] at h ⊢
    rcases h with ((h0 | h1) | h2) | h3
    · left; left; left; exact hec _ _ _ h0
    · left; left; right; exact hec _ _ _ h1
    · left; right; exact hec _ _ _ h2
    · right; exact hec _ _ _ h3

  have hFaceDichotomy : ∀ {m : ℕ} {t : Fin m × Fin m × Fin m × Fin m} {a b c : Fin m},
      (zhTetFinset t).card = 4 →
      ({a, b, c} : Finset (Fin m)) ⊆ zhTetFinset t →
      a ≠ b → b ≠ c → a ≠ c →
      (zhTetHasOrientedFace t a b c = true ∨ zhTetHasOrientedFace t b a c = true) ∧
      ¬ (zhTetHasOrientedFace t a b c = true ∧ zhTetHasOrientedFace t b a c = true) := by
    intro m t a b c h4 hSub hab hbc hac
    rcases hTetDistinct4 h4 with ⟨h01, h02, h03, h12, h13, h23⟩
    have hTripleOr : ∀ {u v w : Fin m},
        ({a, b, c} : Finset (Fin m)) ⊆ {u, v, w} →
        zhEvenCycle3 u v w a b c = true ∨ zhEvenCycle3 u v w b a c = true := by
      intro u v w hS
      have ha : a ∈ ({u, v, w} : Finset (Fin m)) := hS (by simp)
      have hb : b ∈ ({u, v, w} : Finset (Fin m)) := hS (by simp)
      have hc : c ∈ ({u, v, w} : Finset (Fin m)) := hS (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      simp only [zhEvenCycle3, decide_eq_true_eq]
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc
      · exact False.elim (hab (ha.trans hb.symm))
      · exact False.elim (hab (ha.trans hb.symm))
      · exact False.elim (hab (ha.trans hb.symm))
      · exact False.elim (hac (ha.trans hc.symm))
      · exact False.elim (hbc (hb.trans hc.symm))
      · left; left; exact ⟨ha, hb, hc⟩
      · exact False.elim (hac (ha.trans hc.symm))
      · right; right; right; exact ⟨hb, ha, hc⟩
      · exact False.elim (hbc (hb.trans hc.symm))
      · exact False.elim (hbc (hb.trans hc.symm))
      · exact False.elim (hac (ha.trans hc.symm))
      · right; left; exact ⟨hb, ha, hc⟩
      · exact False.elim (hab (ha.trans hb.symm))
      · exact False.elim (hab (ha.trans hb.symm))
      · exact False.elim (hab (ha.trans hb.symm))
      · left; right; left; exact ⟨ha, hb, hc⟩
      · exact False.elim (hac (ha.trans hc.symm))
      · exact False.elim (hbc (hb.trans hc.symm))
      · exact False.elim (hbc (hb.trans hc.symm))
      · left; right; right; exact ⟨ha, hb, hc⟩
      · exact False.elim (hac (ha.trans hc.symm))
      · right; right; left; exact ⟨hb, ha, hc⟩
      · exact False.elim (hbc (hb.trans hc.symm))
      · exact False.elim (hac (ha.trans hc.symm))
      · exact False.elim (hab (ha.trans hb.symm))
      · exact False.elim (hab (ha.trans hb.symm))
      · exact False.elim (hab (ha.trans hb.symm))
    have hTripleNotBoth : ∀ {u v w : Fin m}, u ≠ v → u ≠ w → v ≠ w →
        ¬ (zhEvenCycle3 u v w a b c = true ∧ zhEvenCycle3 u v w b a c = true) := by
      intro u v w huv huw hvw ⟨h1, h2⟩
      simp only [zhEvenCycle3, decide_eq_true_eq] at h1 h2
      rcases h1 with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;>
        rcases h2 with ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩
      · exact huv (ha.symm.trans h2b)
      · exact huw (ha.symm.trans h2b)
      · exact hvw (hb.symm.trans h2a)
      · exact huw (hc.symm.trans h2c)
      · exact hvw (ha.symm.trans h2b)
      · exact huv (hc.symm.trans h2c)
      · exact hvw (hc.symm.trans h2c)
      · exact huv (hb.symm.trans h2a)
      · exact huw (hb.symm.trans h2a)
    have hEcSet : ∀ {u v w p q r : Fin m}, zhEvenCycle3 u v w p q r = true →
        ({p, q, r} : Finset (Fin m)) = {u, v, w} := by
      intro u v w p q r hh
      simp only [zhEvenCycle3, decide_eq_true_eq] at hh
      rcases hh with ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
      · rw [hp, hq, hr]
      · rw [hp, hq, hr]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · rw [hp, hq, hr]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    constructor
    · by_cases hq0 : t.1 ∈ ({a, b, c} : Finset (Fin m))
      · by_cases hq1 : t.2.1 ∈ ({a, b, c} : Finset (Fin m))
        · by_cases hq2 : t.2.2.1 ∈ ({a, b, c} : Finset (Fin m))
          · by_cases hq3 : t.2.2.2 ∈ ({a, b, c} : Finset (Fin m))
            · exfalso
              have hAll : zhTetFinset t ⊆ ({a, b, c} : Finset (Fin m)) := by
                intro z hz; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl | rfl <;> assumption
              have hle4 : 4 ≤ ({a, b, c} : Finset (Fin m)).card := h4 ▸ Finset.card_le_card hAll
              have hc3 : ({a, b, c} : Finset (Fin m)).card ≤ 3 := by
                calc ({a, b, c} : Finset (Fin m)).card
                    ≤ ({b, c} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
                  _ ≤ ({c} : Finset (Fin m)).card + 1 + 1 := by linarith [Finset.card_insert_le b {c}]
                  _ = 3 := by simp
              omega
            · have hS3 : ({a, b, c} : Finset (Fin m)) ⊆ {t.1, t.2.2.1, t.2.1} := by
                intro z hz
                have hzt := hSub hz
                have hzne : z ≠ t.2.2.2 := fun h => hq3 (h ▸ hz)
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hzt ⊢
                rcases hzt with rfl | rfl | rfl | rfl
                · left; rfl
                · right; right; rfl
                · right; left; rfl
                · exact False.elim (hzne rfl)
              rcases hTripleOr hS3 with hE | hO
              · left; simp [zhTetHasOrientedFace, hE]
              · right; simp [zhTetHasOrientedFace, hO]
          · have hS2 : ({a, b, c} : Finset (Fin m)) ⊆ {t.1, t.2.1, t.2.2.2} := by
              intro z hz
              have hzt := hSub hz
              have hzne : z ≠ t.2.2.1 := fun h => hq2 (h ▸ hz)
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hzt ⊢
              rcases hzt with rfl | rfl | rfl | rfl
              · left; rfl
              · right; left; rfl
              · exact False.elim (hzne rfl)
              · right; right; rfl
            rcases hTripleOr hS2 with hE | hO
            · left; simp [zhTetHasOrientedFace, hE]
            · right; simp [zhTetHasOrientedFace, hO]
        · have hS1 : ({a, b, c} : Finset (Fin m)) ⊆ {t.1, t.2.2.2, t.2.2.1} := by
            intro z hz
            have hzt := hSub hz
            have hzne : z ≠ t.2.1 := fun h => hq1 (h ▸ hz)
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hzt ⊢
            rcases hzt with rfl | rfl | rfl | rfl
            · left; rfl
            · exact False.elim (hzne rfl)
            · right; right; rfl
            · right; left; rfl
          rcases hTripleOr hS1 with hE | hO
          · left; simp [zhTetHasOrientedFace, hE]
          · right; simp [zhTetHasOrientedFace, hO]
      · have hS0 : ({a, b, c} : Finset (Fin m)) ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
          intro z hz
          have hzt := hSub hz
          have hzne : z ≠ t.1 := fun h => hq0 (h ▸ hz)
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hzt ⊢
          rcases hzt with rfl | rfl | rfl | rfl
          · exact False.elim (hzne rfl)
          · left; rfl
          · right; left; rfl
          · right; right; rfl
        rcases hTripleOr hS0 with hE | hO
        · left; simp [zhTetHasOrientedFace, hE]
        · right; simp [zhTetHasOrientedFace, hO]
    · rintro ⟨h1, h2⟩
      have hbac : ({b, a, c} : Finset (Fin m)) = {a, b, c} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
      simp only [zhTetHasOrientedFace, Bool.or_eq_true] at h1 h2
      rcases h1 with ((h10 | h11) | h12') | h13' <;>
        rcases h2 with ((h20 | h21) | h22') | h23'
      · exact hTripleNotBoth h12 h13 h23 ⟨h10, h20⟩
      · have hEq := (hEcSet h10).symm.trans (hbac ▸ hEcSet h21)
        have hm : t.1 ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m)) := by rw [hEq]; simp
        simp [h01, h02, h03] at hm
      · have hEq := (hEcSet h10).symm.trans (hbac ▸ hEcSet h22')
        have hm : t.1 ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m)) := by rw [hEq]; simp
        simp [h01, h02, h03] at hm
      · have hEq := (hEcSet h10).symm.trans (hbac ▸ hEcSet h23')
        have hm : t.1 ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m)) := by rw [hEq]; simp
        simp [h01, h02, h03] at hm
      · have hEq := (hEcSet h20).symm.trans (hbac.symm ▸ hEcSet h11)
        have hm : t.1 ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m)) := by rw [hEq]; simp
        simp [h01, h02, h03] at hm
      · exact hTripleNotBoth h03 h02 h23.symm ⟨h11, h21⟩
      · have hEq := (hEcSet h11).symm.trans (hbac ▸ hEcSet h22')
        have hm : t.2.1 ∈ ({t.1, t.2.2.2, t.2.2.1} : Finset (Fin m)) := by rw [hEq]; simp
        simp [h01.symm, h13, h12] at hm
      · have hEq := (hEcSet h11).symm.trans (hbac ▸ hEcSet h23')
        have hm : t.2.1 ∈ ({t.1, t.2.2.2, t.2.2.1} : Finset (Fin m)) := by rw [hEq]; simp
        simp [h01.symm, h13, h12] at hm
      · have hEq := (hEcSet h20).symm.trans (hbac.symm ▸ hEcSet h12')
        have hm : t.1 ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m)) := by rw [hEq]; simp
        simp [h01, h02, h03] at hm
      · have hEq := (hEcSet h21).symm.trans (hbac.symm ▸ hEcSet h12')
        have hm : t.2.1 ∈ ({t.1, t.2.2.2, t.2.2.1} : Finset (Fin m)) := by rw [hEq]; simp
        simp [h01.symm, h13, h12] at hm
      · exact hTripleNotBoth h01 h03 h13 ⟨h12', h22'⟩
      · have hEq := (hEcSet h12').symm.trans (hbac ▸ hEcSet h23')
        have hm : t.2.2.1 ∈ ({t.1, t.2.1, t.2.2.2} : Finset (Fin m)) := by rw [hEq]; simp
        simp [h02.symm, h12.symm, h23] at hm
      · have hEq := (hEcSet h20).symm.trans (hbac.symm ▸ hEcSet h13')
        have hm : t.1 ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m)) := by rw [hEq]; simp
        simp [h01, h02, h03] at hm
      · have hEq := (hEcSet h21).symm.trans (hbac.symm ▸ hEcSet h13')
        have hm : t.2.1 ∈ ({t.1, t.2.2.2, t.2.2.1} : Finset (Fin m)) := by rw [hEq]; simp
        simp [h01.symm, h13, h12] at hm
      · have hEq := (hEcSet h22').symm.trans (hbac.symm ▸ hEcSet h13')
        have hm : t.2.2.1 ∈ ({t.1, t.2.1, t.2.2.2} : Finset (Fin m)) := by rw [hEq]; simp
        simp [h02.symm, h12.symm, h23] at hm
      · exact hTripleNotBoth h02 h01 h12.symm ⟨h13', h23'⟩

  have hMapOrientedFace : ∀ {a b : ℕ} {ι : Fin a → Fin b}, Function.Injective ι →
      ∀ (t : Fin a × Fin a × Fin a × Fin a) (x y z : Fin a),
        zhTetHasOrientedFace (pbtcMapTet ι t) (ι x) (ι y) (ι z) =
          zhTetHasOrientedFace t x y z := by
    intro a b ι hι t x y z
    simp [zhTetHasOrientedFace, zhEvenCycle3, pbtcMapTet, hι.eq_iff]

  
  let sgnFace : (Fin N × Fin N × Fin N × Fin N) → Fin N → Fin N → Fin N → ℤ :=
    fun t x y z =>
      (if zhTetHasOrientedFace t x y z = true then (1 : ℤ) else 0) -
      (if zhTetHasOrientedFace t y x z = true then (1 : ℤ) else 0)

  have hTetRowZero : ∀ t ∈ M_ext.tets, ∀ x y : Fin N,
      ∑ z : Fin N, sgnFace t x y z = 0 := by
    intro t ht x y
    rcases hTetDistinct4 (hMan_M.2.2.1 t ht) with ⟨h01, h02, h03, h12, h13, h23⟩
    let ec : Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → ℤ :=
      fun u v w a b c => if zhEvenCycle3 u v w a b c = true then 1 else 0
    let δ2 : Fin N → Fin N → Fin N → Fin N → ℤ :=
      fun u v a b => if a = u ∧ b = v then 1 else 0
    have hEcSum : ∀ {u v w : Fin N}, u ≠ v → u ≠ w → v ≠ w → ∀ a b : Fin N,
        ∑ z : Fin N, ec u v w a b z = δ2 u v a b + δ2 v w a b + δ2 w u a b := by
      intro u v w huv huw hvw a b
      by_cases h1 : a = u ∧ b = v
      · rcases h1 with ⟨ha, hb⟩
        subst ha hb
        rw [Finset.sum_eq_single w]
        · dsimp [ec, δ2, zhEvenCycle3]
          simp [huv, huw, hvw]
        · intro z _ hzw
          dsimp only [ec]
          rw [if_neg]
          rw [zhEvenCycle3, decide_eq_true_eq]
          rintro (⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩)
          · exact hzw rfl
          · exact huv h
          · exact huw h
        · intro hw; exact False.elim (hw (Finset.mem_univ w))
      · by_cases h2 : a = v ∧ b = w
        · rcases h2 with ⟨ha, hb⟩
          subst ha hb
          rw [Finset.sum_eq_single u]
          · dsimp [ec, δ2, zhEvenCycle3]
            simp [huv, huw, hvw, huv.symm]
          · intro z _ hzu
            dsimp only [ec]
            rw [if_neg]
            rw [zhEvenCycle3, decide_eq_true_eq]
            rintro (⟨h, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _, _⟩)
            · exact huv.symm h
            · exact hzu rfl
            · exact hvw h
          · intro hu; exact False.elim (hu (Finset.mem_univ u))
        · by_cases h3 : a = w ∧ b = u
          · rcases h3 with ⟨ha, hb⟩
            subst ha hb
            rw [Finset.sum_eq_single v]
            · dsimp [ec, δ2, zhEvenCycle3]
              simp [huv, huw, hvw, huw.symm, hvw.symm]
            · intro z _ hzv
              dsimp only [ec]
              rw [if_neg]
              rw [zhEvenCycle3, decide_eq_true_eq]
              rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩)
              · exact huw.symm h
              · exact hvw.symm h
              · exact hzv rfl
            · intro hv; exact False.elim (hv (Finset.mem_univ v))
          · have hzero : ∀ z : Fin N, ec u v w a b z = 0 := by
              intro z
              dsimp only [ec]
              rw [if_neg]
              rw [zhEvenCycle3, decide_eq_true_eq, not_or, not_or]
              exact ⟨fun h => h1 ⟨h.1, h.2.1⟩, fun h => h2 ⟨h.1, h.2.1⟩, fun h => h3 ⟨h.1, h.2.1⟩⟩
            simp [hzero, δ2, h1, h2, h3]
    have hBoolSum4 : ∀ (b₀ b₁ b₂ b₃ : Bool),
        ¬ (b₀ = true ∧ b₁ = true) → ¬ (b₀ = true ∧ b₂ = true) → ¬ (b₀ = true ∧ b₃ = true) →
        ¬ (b₁ = true ∧ b₂ = true) → ¬ (b₁ = true ∧ b₃ = true) → ¬ (b₂ = true ∧ b₃ = true) →
        (if (b₀ || b₁ || b₂ || b₃) = true then (1 : ℤ) else 0) =
          (if b₀ = true then 1 else 0) + (if b₁ = true then 1 else 0) +
          (if b₂ = true then 1 else 0) + (if b₃ = true then 1 else 0) := by
      intro b₀ b₁ b₂ b₃ p01 p02 p03 p12 p13 p23
      cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
        simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true, add_zero, zero_add] <;>
        exfalso <;>
        first
        | exact p01 ⟨rfl, rfl⟩ | exact p02 ⟨rfl, rfl⟩ | exact p03 ⟨rfl, rfl⟩
        | exact p12 ⟨rfl, rfl⟩ | exact p13 ⟨rfl, rfl⟩ | exact p23 ⟨rfl, rfl⟩
    have hSplitFace : ∀ a b c : Fin N,
        (if zhTetHasOrientedFace t a b c = true then (1 : ℤ) else 0) =
          ec t.2.1 t.2.2.1 t.2.2.2 a b c +
          ec t.1 t.2.2.2 t.2.2.1 a b c +
          ec t.1 t.2.1 t.2.2.2 a b c +
          ec t.1 t.2.2.1 t.2.1 a b c := by
      intro a b c
      have hMemSet : ∀ {u v w : Fin N}, zhEvenCycle3 u v w a b c = true →
          ({a, b, c} : Finset (Fin N)) = {u, v, w} := by
        intro u v w hh
        simp only [zhEvenCycle3, decide_eq_true_eq] at hh
        rcases hh with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
        · rw [ha, hb, hc]
        · rw [ha, hb, hc]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · rw [ha, hb, hc]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      set b₀ := zhEvenCycle3 t.2.1 t.2.2.1 t.2.2.2 a b c
      set b₁ := zhEvenCycle3 t.1 t.2.2.2 t.2.2.1 a b c
      set b₂ := zhEvenCycle3 t.1 t.2.1 t.2.2.2 a b c
      set b₃ := zhEvenCycle3 t.1 t.2.2.1 t.2.1 a b c
      have hn01 : ¬ (b₀ = true ∧ b₁ = true) := by
        rintro ⟨hb0, hb1⟩
        have hEq := (hMemSet hb0).symm.trans (hMemSet hb1)
        have hm : t.1 ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin N)) := by
          rw [hEq]; simp
        simp [h01, h02, h03] at hm
      have hn02 : ¬ (b₀ = true ∧ b₂ = true) := by
        rintro ⟨hb0, hb2⟩
        have hEq := (hMemSet hb0).symm.trans (hMemSet hb2)
        have hm : t.1 ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin N)) := by
          rw [hEq]; simp
        simp [h01, h02, h03] at hm
      have hn03 : ¬ (b₀ = true ∧ b₃ = true) := by
        rintro ⟨hb0, hb3⟩
        have hEq := (hMemSet hb0).symm.trans (hMemSet hb3)
        have hm : t.1 ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin N)) := by
          rw [hEq]; simp
        simp [h01, h02, h03] at hm
      have hn12 : ¬ (b₁ = true ∧ b₂ = true) := by
        rintro ⟨hb1, hb2⟩
        have hEq := (hMemSet hb1).symm.trans (hMemSet hb2)
        have hm : t.2.1 ∈ ({t.1, t.2.2.2, t.2.2.1} : Finset (Fin N)) := by
          rw [hEq]; simp
        simp [h01.symm, h13, h12] at hm
      have hn13 : ¬ (b₁ = true ∧ b₃ = true) := by
        rintro ⟨hb1, hb3⟩
        have hEq := (hMemSet hb1).symm.trans (hMemSet hb3)
        have hm : t.2.1 ∈ ({t.1, t.2.2.2, t.2.2.1} : Finset (Fin N)) := by
          rw [hEq]; simp
        simp [h01.symm, h13, h12] at hm
      have hn23 : ¬ (b₂ = true ∧ b₃ = true) := by
        rintro ⟨hb2, hb3⟩
        have hEq := (hMemSet hb2).symm.trans (hMemSet hb3)
        have hm : t.2.2.1 ∈ ({t.1, t.2.1, t.2.2.2} : Finset (Fin N)) := by
          rw [hEq]; simp
        simp [h02.symm, h12.symm, h23] at hm
      exact hBoolSum4 b₀ b₁ b₂ b₃ hn01 hn02 hn03 hn12 hn13 hn23
    have hδSwap : ∀ u v : Fin N, δ2 u v y x = δ2 v u x y := by
      intro u v; dsimp [δ2]; simp [and_comm]
    dsimp [sgnFace]
    rw [Finset.sum_sub_distrib]
    simp_rw [hSplitFace, Finset.sum_add_distrib,
      hEcSum h12 h13 h23, hEcSum h03 h02 h23.symm,
      hEcSum h01 h03 h13, hEcSum h02 h01 h12.symm, hδSwap]
    ring

  have hCastSuccEx : ∀ {w : Fin (N + 1)}, w ≠ v_apex → ∃ x : Fin N, ι_M x = w := by
    intro w
    refine Fin.lastCases ?_ ?_ w
    · intro h; exact False.elim (h rfl)
    · intro x _; exact ⟨x, rfl⟩

  have hCard3Dist : ∀ {x y z : Fin N}, ({x, y, z} : Finset (Fin N)).card = 3 →
      x ≠ y ∧ y ≠ z ∧ x ≠ z := by
    intro x y z hc3
    refine ⟨?_, ?_, ?_⟩
    · intro h
      rw [h, Finset.insert_idem] at hc3
      have := Finset.card_insert_le y ({z} : Finset (Fin N))
      rw [Finset.card_singleton] at this; omega
    · intro h
      have heq : ({x, z, z} : Finset (Fin N)) = {x, z} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton, or_self]
      rw [h, heq] at hc3
      have := Finset.card_insert_le x ({z} : Finset (Fin N))
      rw [Finset.card_singleton] at this; omega
    · intro h
      have heq : ({z, y, z} : Finset (Fin N)) = {y, z} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [h, heq] at hc3
      have := Finset.card_insert_le y ({z} : Finset (Fin N))
      rw [Finset.card_singleton] at this; omega

  have hLiftedConeNoClash : ∀ t_M ∈ M_ext.tets, ∀ f ∈ S.tris, ∀ a b c : Fin W₁₁.n,
      ¬ (zhTetHasOrientedFace (pbtcMapTet ι_M t_M) a b c = true ∧
         zhTetHasOrientedFace (coneTetOf f) a b c = true) := by
    intro t_M ht_M f hf a b c hBoth
    have hL := hBoth.1
    have hC := hBoth.2
    have ht_lift_mem : pbtcMapTet ι_M t_M ∈ W₁₁.tets :=
      List.mem_append_left _ (List.mem_map_of_mem ht_M)
    have ht_cone_mem : coneTetOf f ∈ W₁₁.tets :=
      List.mem_append_right _ (List.mem_map_of_mem hf)
    obtain ⟨hSubL, hCard3G, hab, hbc, hac⟩ := hFaceMemCard3 (hW_card4 _ ht_lift_mem) hL
    obtain ⟨hSubC, _, _, _, _⟩ := hFaceMemCard3 (hW_card4 _ ht_cone_mem) hC
    rw [hMapTetFinset] at hSubL
    have ha_ne : a ≠ v_apex := fun hEq => by
      have hm : a ∈ (zhTetFinset t_M).image ι_M := hSubL (by simp)
      rw [hEq] at hm; exact hv_not_in_map _ hm
    have hb_ne : b ≠ v_apex := fun hEq => by
      have hm : b ∈ (zhTetFinset t_M).image ι_M := hSubL (by simp)
      rw [hEq] at hm; exact hv_not_in_map _ hm
    have hc_ne : c ≠ v_apex := fun hEq => by
      have hm : c ∈ (zhTetFinset t_M).image ι_M := hSubL (by simp)
      rw [hEq] at hm; exact hv_not_in_map _ hm
    rcases hCastSuccEx ha_ne with ⟨a₀, ha₀⟩
    rcases hCastSuccEx hb_ne with ⟨b₀', hb₀'⟩
    rcases hCastSuccEx hc_ne with ⟨c₀', hc₀'⟩
    rw [← ha₀, ← hb₀', ← hc₀'] at hL hC hCard3G hSubC
    rw [hMapOrientedFace hInj_ιM] at hL
    let b₀ := ι_bdry f.1
    let b₁ := ι_bdry f.2.1
    let b₂ := ι_bdry f.2.2
    have hSubFM : ({a₀, b₀', c₀'} : Finset (Fin N)) ⊆ F_M f := by
      intro x hx
      have hmem : ι_M x ∈ ({ι_M a₀, ι_M b₀', ι_M c₀'} : Finset (Fin W₁₁.n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> tauto
      have hc_mem := hSubC hmem
      rw [hConeTetFinset, Finset.mem_insert] at hc_mem
      rcases Finset.mem_image.mp (hc_mem.resolve_left (Fin.castSucc_ne_last x)) with ⟨y, hy, hEq⟩
      exact hInj_ιM hEq ▸ hy
    obtain ⟨hSub_tM, hCard3_abc0, _, _, _⟩ := hFaceMemCard3 (hMan_M.2.2.1 t_M ht_M) hL
    have hEqFM : ({a₀, b₀', c₀'} : Finset (Fin N)) = F_M f :=
      Finset.eq_of_subset_of_card_le hSubFM (by rw [hFM_card3 f hf, hCard3_abc0])
    rw [hEqFM] at hSub_tM
    have hUnique_tM : ∀ t' ∈ M_ext.tets, F_M f ⊆ zhTetFinset t' → t' = t_M := by
      intro t' ht' hSub'
      have hlen1 := (hFM_isBdry f hf).2
      cases hflt : M_ext.tets.filter (fun t => decide (F_M f ⊆ zhTetFinset t)) with
      | nil => rw [hflt] at hlen1; simp at hlen1
      | cons u us =>
        have hus : us = [] := by
          rw [hflt, List.length_cons] at hlen1
          exact List.length_eq_zero_iff.mp (by omega)
        rw [hus] at hflt
        have hm1 : t' ∈ [u] := hflt ▸ List.mem_filter.mpr ⟨ht', decide_eq_true hSub'⟩
        have hm2 : t_M ∈ [u] := hflt ▸ List.mem_filter.mpr ⟨ht_M, decide_eq_true hSub_tM⟩
        simp at hm1 hm2
        exact hm1.trans hm2.symm
    have hFM_def : F_M f = {b₀, b₁, b₂} := by
      dsimp [F_M, pbtcTriFinset, b₀, b₁, b₂]
      ext x; simp
    have hb_dist : b₀ ≠ b₁ ∧ b₁ ≠ b₂ ∧ b₀ ≠ b₂ := hCard3Dist (hFM_def ▸ hFM_card3 f hf)
    dsimp [coneTetOf, makeConeTet] at hC
    by_cases hany : M_ext.tets.any (fun t => zhTetHasOrientedFace t b₀ b₁ b₂) = true
    · rw [if_pos hany] at hC
      rcases List.any_eq_true.mp hany with ⟨t', ht', ht'Face⟩
      obtain ⟨hSub', _, _, _, _⟩ := hFaceMemCard3 (hMan_M.2.2.1 t' ht') ht'Face
      rw [← hFM_def] at hSub'
      have ht'_eq := hUnique_tM t' ht' hSub'
      rw [ht'_eq] at ht'Face
      simp only [zhTetHasOrientedFace, Bool.or_eq_true] at hC
      have hC0 : zhEvenCycle3 (ι_M b₀) (ι_M b₂) (ι_M b₁) (ι_M a₀) (ι_M b₀') (ι_M c₀') = true := by
        rcases hC with ((h0 | h1) | h2) | h3
        · exact h0
        · exfalso; simp only [zhEvenCycle3, decide_eq_true_eq] at h1
          rcases h1 with ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> exact Fin.castSucc_ne_last _ h
        · exfalso; simp only [zhEvenCycle3, decide_eq_true_eq] at h2
          rcases h2 with ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> exact Fin.castSucc_ne_last _ h
        · exfalso; simp only [zhEvenCycle3, decide_eq_true_eq] at h3
          rcases h3 with ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> exact Fin.castSucc_ne_last _ h
      simp only [zhEvenCycle3, decide_eq_true_eq, hInj_ιM.eq_iff] at hC0
      have hOdd : zhTetHasOrientedFace t_M b₁ b₀ b₂ = true := by
        rcases hC0 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
        · rw [e1, e2, e3] at hL; exact hFaceCyc (hFaceCyc hL)
        · rw [e1, e2, e3] at hL; exact hFaceCyc hL
        · rw [e1, e2, e3] at hL; exact hL
      exact (hFaceDichotomy (hMan_M.2.2.1 t_M ht_M) (hFM_def ▸ hSub_tM)
        hb_dist.1 hb_dist.2.1 hb_dist.2.2).2 ⟨ht'Face, hOdd⟩
    · rw [if_neg hany] at hC
      simp only [zhTetHasOrientedFace, Bool.or_eq_true] at hC
      have hC0 : zhEvenCycle3 (ι_M b₀) (ι_M b₁) (ι_M b₂) (ι_M a₀) (ι_M b₀') (ι_M c₀') = true := by
        rcases hC with ((h0 | h1) | h2) | h3
        · exact h0
        · exfalso; simp only [zhEvenCycle3, decide_eq_true_eq] at h1
          rcases h1 with ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> exact Fin.castSucc_ne_last _ h
        · exfalso; simp only [zhEvenCycle3, decide_eq_true_eq] at h2
          rcases h2 with ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> exact Fin.castSucc_ne_last _ h
        · exfalso; simp only [zhEvenCycle3, decide_eq_true_eq] at h3
          rcases h3 with ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> exact Fin.castSucc_ne_last _ h
      simp only [zhEvenCycle3, decide_eq_true_eq, hInj_ιM.eq_iff] at hC0
      have hEven : zhTetHasOrientedFace t_M b₀ b₁ b₂ = true := by
        rcases hC0 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
        · rw [e1, e2, e3] at hL; exact hL
        · rw [e1, e2, e3] at hL; exact hFaceCyc (hFaceCyc hL)
        · rw [e1, e2, e3] at hL; exact hFaceCyc hL
      exact hany (List.any_eq_true.mpr ⟨t_M, ht_M, hEven⟩)

  have hConeLatSign : ∀ f ∈ S.tris, ∀ x y : Fin N,
      zhTetHasOrientedFace (coneTetOf f) v_apex (ι_M x) (ι_M y) = true →
      ∃ z : Fin N, F_M f = {x, y, z} ∧ z ≠ x ∧ z ≠ y ∧
        (∑ t ∈ M_ext.tets.toFinset, sgnFace t x y z) = 1 := by
    intro f hf x y hC
    let b₀ := ι_bdry f.1
    let b₁ := ι_bdry f.2.1
    let b₂ := ι_bdry f.2.2
    have hFM_def : F_M f = {b₀, b₁, b₂} := by
      dsimp [F_M, pbtcTriFinset, b₀, b₁, b₂]; ext w; simp
    have hb_dist : b₀ ≠ b₁ ∧ b₁ ≠ b₂ ∧ b₀ ≠ b₂ := hCard3Dist (hFM_def ▸ hFM_card3 f hf)
    have hlen1 := (hFM_isBdry f hf).2
    have hex_tM : ∃ t_f ∈ M_ext.tets, F_M f ⊆ zhTetFinset t_f ∧
        ∀ t' ∈ M_ext.tets, F_M f ⊆ zhTetFinset t' → t' = t_f := by
      cases hflt : M_ext.tets.filter (fun t => decide (F_M f ⊆ zhTetFinset t)) with
      | nil => rw [hflt] at hlen1; simp at hlen1
      | cons t_f ts =>
        have hts : ts = [] := by
          rw [hflt, List.length_cons] at hlen1
          exact List.length_eq_zero_iff.mp (by omega)
        rw [hts] at hflt
        have htf_mem : t_f ∈ M_ext.tets ∧ F_M f ⊆ zhTetFinset t_f := by
          have hm : t_f ∈ [t_f] := List.mem_singleton_self _
          rw [← hflt, List.mem_filter, decide_eq_true_eq] at hm
          exact hm
        refine ⟨t_f, htf_mem.1, htf_mem.2, fun t' ht' hSub' => ?_⟩
        have hm' : t' ∈ [t_f] := hflt ▸ List.mem_filter.mpr ⟨ht', decide_eq_true hSub'⟩
        exact List.mem_singleton.mp hm'
    obtain ⟨t_f, htf_mem, hSub_tf, hUnique_tf⟩ := hex_tM
    have hExtractD : ∃ d₀ d₁ d₂ : Fin N,
        coneTetOf f = (v_apex, ι_M d₀, ι_M d₁, ι_M d₂) ∧
        ({d₀, d₁, d₂} : Finset (Fin N)) = F_M f ∧
        d₀ ≠ d₁ ∧ d₁ ≠ d₂ ∧ d₀ ≠ d₂ ∧
        zhTetHasOrientedFace t_f d₀ d₂ d₁ = true := by
      dsimp [coneTetOf, makeConeTet]
      by_cases hany : M_ext.tets.any (fun t => zhTetHasOrientedFace t b₀ b₁ b₂) = true
      · rw [if_pos hany]
        rcases List.any_eq_true.mp hany with ⟨t', ht', ht'Face⟩
        obtain ⟨hSub', _, _, _, _⟩ := hFaceMemCard3 (hMan_M.2.2.1 t' ht') ht'Face
        rw [← hFM_def] at hSub'
        have ht'_eq := hUnique_tf t' ht' hSub'
        subst ht'_eq
        refine ⟨b₀, b₂, b₁, rfl, ?_, hb_dist.2.2, hb_dist.2.1.symm, hb_dist.1, ht'Face⟩
        rw [hFM_def]; ext w; simp; tauto
      · rw [if_neg hany]
        have hnEven : ¬ zhTetHasOrientedFace t_f b₀ b₁ b₂ = true :=
          fun hE => hany (List.any_eq_true.mpr ⟨t_f, htf_mem, hE⟩)
        have hOdd_b102 : zhTetHasOrientedFace t_f b₁ b₀ b₂ = true :=
          ((hFaceDichotomy (hMan_M.2.2.1 t_f htf_mem) (hFM_def ▸ hSub_tf)
            hb_dist.1 hb_dist.2.1 hb_dist.2.2).1).resolve_left hnEven
        have hOdd_b021 : zhTetHasOrientedFace t_f b₀ b₂ b₁ = true :=
          hFaceCyc hOdd_b102
        exact ⟨b₀, b₁, b₂, rfl, hFM_def.symm, hb_dist.1, hb_dist.2.1, hb_dist.2.2, hOdd_b021⟩
    obtain ⟨d₀, d₁, d₂, hConeEq, hSetD, hd01, hd12, hd02, htf_d021⟩ := hExtractD
    rw [hConeEq] at hC
    simp only [zhTetHasOrientedFace, Bool.or_eq_true] at hC
    have hPairs : (x = d₂ ∧ y = d₁) ∨ (x = d₀ ∧ y = d₂) ∨ (x = d₁ ∧ y = d₀) := by
      rcases hC with ((h0 | h1) | h2) | h3
      · exfalso; simp only [zhEvenCycle3, decide_eq_true_eq] at h0
        rcases h0 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact Fin.castSucc_ne_last _ h.symm
      · left; simp only [zhEvenCycle3, decide_eq_true_eq] at h1
        rcases h1 with ⟨_, hx, hy⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        · exact ⟨hInj_ιM hx, hInj_ιM hy⟩
        · exact False.elim (Fin.castSucc_ne_last _ h.symm)
        · exact False.elim (Fin.castSucc_ne_last _ h.symm)
      · right; left; simp only [zhEvenCycle3, decide_eq_true_eq] at h2
        rcases h2 with ⟨_, hx, hy⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        · exact ⟨hInj_ιM hx, hInj_ιM hy⟩
        · exact False.elim (Fin.castSucc_ne_last _ h.symm)
        · exact False.elim (Fin.castSucc_ne_last _ h.symm)
      · right; right; simp only [zhEvenCycle3, decide_eq_true_eq] at h3
        rcases h3 with ⟨_, hx, hy⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        · exact ⟨hInj_ιM hx, hInj_ιM hy⟩
        · exact False.elim (Fin.castSucc_ne_last _ h.symm)
        · exact False.elim (Fin.castSucc_ne_last _ h.symm)
    have hFinishZ : ∀ z : Fin N, ({x, y, z} : Finset (Fin N)) = {d₀, d₁, d₂} →
        z ≠ x → z ≠ y → x ≠ y → zhTetHasOrientedFace t_f x y z = true →
        F_M f = {x, y, z} ∧ z ≠ x ∧ z ≠ y ∧
        (∑ t ∈ M_ext.tets.toFinset, sgnFace t x y z) = 1 := by
      intro z hxyz hzx hzy hxy hPos
      refine ⟨hSetD.symm.trans hxyz.symm, hzx, hzy, ?_⟩
      rw [Finset.sum_eq_single t_f]
      · have hNeg : ¬ zhTetHasOrientedFace t_f y x z = true := fun hN =>
          (hFaceDichotomy (hMan_M.2.2.1 t_f htf_mem) (hxyz ▸ hSetD ▸ hSub_tf) hxy hzy.symm hzx.symm).2
            ⟨hPos, hN⟩
        dsimp [sgnFace]
        simp [hPos, hNeg]
      · intro t' ht' hne
        have ht'_mem := List.mem_toFinset.mp ht'
        have hnPos : ¬ zhTetHasOrientedFace t' x y z = true := by
          intro hp
          have hSub' := (hFaceMemCard3 (hMan_M.2.2.1 t' ht'_mem) hp).1
          rw [hxyz, hSetD] at hSub'
          exact hne (hUnique_tf t' ht'_mem hSub')
        have hnNeg : ¬ zhTetHasOrientedFace t' y x z = true := by
          intro hn
          have hSub' := (hFaceMemCard3 (hMan_M.2.2.1 t' ht'_mem) hn).1
          have heq_yxz : ({y, x, z} : Finset (Fin N)) = {x, y, z} := by ext w; simp; tauto
          rw [heq_yxz, hxyz, hSetD] at hSub'
          exact hne (hUnique_tf t' ht'_mem hSub')
        dsimp [sgnFace]; simp [hnPos, hnNeg]
      · intro hn; exact False.elim (hn (List.mem_toFinset.mpr htf_mem))
    rcases hPairs with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · subst hx hy
      refine ⟨d₀, hFinishZ d₀ (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        hd02 hd01 hd12.symm ?_⟩
      exact hFaceCyc htf_d021
    · subst hx hy
      refine ⟨d₁, hFinishZ d₁ (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        hd01.symm hd12 hd02 htf_d021⟩
    · subst hx hy
      refine ⟨d₂, hFinishZ d₂ (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        hd12.symm hd02.symm hd01.symm ?_⟩
      exact hFaceCyc (hFaceCyc htf_d021)

  have hW_orient : ∀ t₁ ∈ W₁₁.tets, ∀ t₂ ∈ W₁₁.tets, t₁ ≠ t₂ → ∀ a b c : Fin W₁₁.n,
      ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) := by
    intro t₁ ht₁ t₂ ht₂ hne a b c ⟨hF₁, hF₂⟩
    rcases List.mem_append.mp ht₁ with ht₁_map | ht₁_cone <;>
      rcases List.mem_append.mp ht₂ with ht₂_map | ht₂_cone
    · rcases List.mem_map.mp ht₁_map with ⟨tM₁, htM₁, rfl⟩
      rcases List.mem_map.mp ht₂_map with ⟨tM₂, htM₂, rfl⟩
      have hneM : tM₁ ≠ tM₂ := fun h => hne (congrArg (pbtcMapTet ι_M) h)
      obtain ⟨hSub₁, _, _, _, _⟩ := hFaceMemCard3 (hW_card4 _ ht₁) hF₁
      rw [hMapTetFinset] at hSub₁
      have ha_im : a ∈ (zhTetFinset tM₁).image ι_M := hSub₁ (by simp)
      have hb_im : b ∈ (zhTetFinset tM₁).image ι_M := hSub₁ (by simp)
      have hc_im : c ∈ (zhTetFinset tM₁).image ι_M := hSub₁ (by simp)
      rcases Finset.mem_image.mp ha_im with ⟨a₀, _, rfl⟩
      rcases Finset.mem_image.mp hb_im with ⟨b₀, _, rfl⟩
      rcases Finset.mem_image.mp hc_im with ⟨c₀, _, rfl⟩
      rw [hMapOrientedFace hInj_ιM] at hF₁ hF₂
      exact hMan_M.2.2.2.2.2.1 tM₁ htM₁ tM₂ htM₂ hneM a₀ b₀ c₀ ⟨hF₁, hF₂⟩
    · rcases List.mem_map.mp ht₁_map with ⟨t_M, ht_M, rfl⟩
      rcases List.mem_map.mp ht₂_cone with ⟨f, hf, rfl⟩
      exact hLiftedConeNoClash t_M ht_M f hf a b c ⟨hF₁, hF₂⟩
    · rcases List.mem_map.mp ht₁_cone with ⟨f, hf, rfl⟩
      rcases List.mem_map.mp ht₂_map with ⟨t_M, ht_M, rfl⟩
      exact hLiftedConeNoClash t_M ht_M f hf a b c ⟨hF₂, hF₁⟩
    · rcases List.mem_map.mp ht₁_cone with ⟨f₁, hf₁, rfl⟩
      rcases List.mem_map.mp ht₂_cone with ⟨f₂, hf₂, rfl⟩
      have hne_f : f₁ ≠ f₂ := fun h => hne (congrArg coneTetOf h)
      obtain ⟨hSub₁, hCard3G, hab, hbc, hac⟩ := hFaceMemCard3 (hW_card4 _ ht₁) hF₁
      obtain ⟨hSub₂, _, _, _, _⟩ := hFaceMemCard3 (hW_card4 _ ht₂) hF₂
      have hv_in_abc : v_apex ∈ ({a, b, c} : Finset (Fin W₁₁.n)) := by
        by_contra hnv
        have hSubI₁ : ({a, b, c} : Finset (Fin W₁₁.n)) ⊆ (F_M f₁).image ι_M := by
          intro w hw
          have hm := hSub₁ hw
          rw [hConeTetFinset, Finset.mem_insert] at hm
          exact hm.resolve_left (fun hEq => hnv (hEq ▸ hw))
        have hSubI₂ : ({a, b, c} : Finset (Fin W₁₁.n)) ⊆ (F_M f₂).image ι_M := by
          intro w hw
          have hm := hSub₂ hw
          rw [hConeTetFinset, Finset.mem_insert] at hm
          exact hm.resolve_left (fun hEq => hnv (hEq ▸ hw))
        have hEq1 : ({a, b, c} : Finset (Fin W₁₁.n)) = (F_M f₁).image ι_M :=
          Finset.eq_of_subset_of_card_le hSubI₁
            (by rw [Finset.card_image_of_injective _ hInj_ιM, hFM_card3 f₁ hf₁, hCard3G])
        have hEq2 : ({a, b, c} : Finset (Fin W₁₁.n)) = (F_M f₂).image ι_M :=
          Finset.eq_of_subset_of_card_le hSubI₂
            (by rw [Finset.card_image_of_injective _ hInj_ιM, hFM_card3 f₂ hf₂, hCard3G])
        exact hne_f (hFM_inj f₁ hf₁ f₂ hf₂ (Finset.image_injective hInj_ιM (hEq1.symm.trans hEq2)))
      have hex_xy : ∃ p q : Fin W₁₁.n, p ≠ v_apex ∧ q ≠ v_apex ∧ p ≠ q ∧
          zhTetHasOrientedFace (coneTetOf f₁) v_apex p q = true ∧
          zhTetHasOrientedFace (coneTetOf f₂) v_apex p q = true := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in_abc
        rcases hv_in_abc with rfl | rfl | rfl
        · exact ⟨b, c, hab.symm, hac.symm, hbc, hF₁, hF₂⟩
        · exact ⟨c, a, hbc.symm, hab, hac.symm, hFaceCyc hF₁, hFaceCyc hF₂⟩
        · exact ⟨a, b, hac, hbc, hab, hFaceCyc (hFaceCyc hF₁), hFaceCyc (hFaceCyc hF₂)⟩
      rcases hex_xy with ⟨p, q, hp_ne, hq_ne, hpq_ne, hC₁, hC₂⟩
      rcases hCastSuccEx hp_ne with ⟨x, rfl⟩
      rcases hCastSuccEx hq_ne with ⟨y, rfl⟩
      have hxy : x ≠ y := fun h => hpq_ne (congrArg ι_M h)
      obtain ⟨z₁, hFM₁, hz₁x, hz₁y, hSum₁⟩ := hConeLatSign f₁ hf₁ x y hC₁
      obtain ⟨z₂, hFM₂, hz₂x, hz₂y, hSum₂⟩ := hConeLatSign f₂ hf₂ x y hC₂
      have hz12_ne : z₁ ≠ z₂ := by
        intro hEq; subst hEq
        exact hne_f (hFM_inj f₁ hf₁ f₂ hf₂ (hFM₁.trans hFM₂.symm))
      have hx_FM1 : x ∈ F_M f₁ := by rw [hFM₁]; simp
      have hy_FM1 : y ∈ F_M f₁ := by rw [hFM₁]; simp
      have hx_FM2 : x ∈ F_M f₂ := by rw [hFM₂]; simp
      have hy_FM2 : y ∈ F_M f₂ := by rw [hFM₂]; simp
      rcases Finset.mem_image.mp hx_FM1 with ⟨u₁, hu₁_f1, rfl⟩
      rcases Finset.mem_image.mp hy_FM1 with ⟨u₂, hu₂_f1, rfl⟩
      have hu12_ne : u₁ ≠ u₂ := fun h => hxy (congrArg ι_bdry h)
      have hu₁_f2 : u₁ ∈ pbtcTriFinset f₂ := by
        rcases Finset.mem_image.mp hx_FM2 with ⟨u', hu', hEq⟩
        exact hInj_bdry hEq ▸ hu'
      have hu₂_f2 : u₂ ∈ pbtcTriFinset f₂ := by
        rcases Finset.mem_image.mp hy_FM2 with ⟨u', hu', hEq⟩
        exact hInj_bdry hEq ▸ hu'
      let e_S : Finset (Fin S.n) := {u₁, u₂}
      have he_sub1 : e_S ⊆ pbtcTriFinset f₁ := by
        intro u hu; simp only [e_S, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      have he_sub2 : e_S ⊆ pbtcTriFinset f₂ := by
        intro u hu; simp only [e_S, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      have he_card2 : e_S.card = 2 := by
        dsimp [e_S]; rw [Finset.card_insert_of_notMem (by simp [hu12_ne]), Finset.card_singleton]
      have he_mem : e_S ∈ S.edgeSet := by
        simp only [PBTCCombSurf2.edgeSet, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        exact ⟨he_card2, List.length_pos_of_mem
          (List.mem_filter.mpr ⟨hf₁, decide_eq_true he_sub1⟩)⟩
      have hTwoTris : ∀ f ∈ S.tris, e_S ⊆ pbtcTriFinset f → f = f₁ ∨ f = f₂ := by
        have hlen2 := hSph.1.2.2.2.2.1 e_S he_mem
        have hnd_flt : (S.tris.filter (fun f => decide (e_S ⊆ pbtcTriFinset f))).Nodup :=
          hNodup_Stris.filter _
        cases hL : S.tris.filter (fun f => decide (e_S ⊆ pbtcTriFinset f)) with
        | nil => rw [hL] at hlen2; simp at hlen2
        | cons g₁ gs =>
          cases gs with
          | nil => rw [hL] at hlen2; simp at hlen2
          | cons g₂ gs' =>
            have hgs' : gs' = [] := by
              rw [hL] at hlen2; simp at hlen2; exact hlen2
            rw [hgs'] at hL
            have hm1 : f₁ ∈ [g₁, g₂] := hL ▸ List.mem_filter.mpr ⟨hf₁, decide_eq_true he_sub1⟩
            have hm2 : f₂ ∈ [g₁, g₂] := hL ▸ List.mem_filter.mpr ⟨hf₂, decide_eq_true he_sub2⟩
            intro f hf he_f
            have hmf : f ∈ [g₁, g₂] := hL ▸ List.mem_filter.mpr ⟨hf, decide_eq_true he_f⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2 hmf
            rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl <;>
              rcases hmf with rfl | rfl <;> tauto
      have hColOtherZero : ∀ z : Fin N, z ≠ z₁ → z ≠ z₂ →
          (∑ t ∈ M_ext.tets.toFinset, sgnFace t (ι_bdry u₁) (ι_bdry u₂) z) = 0 := by
        intro z hnz₁ hnz₂
        by_cases hzx : z = ι_bdry u₁ ∨ z = ι_bdry u₂
        · refine Finset.sum_eq_zero fun t ht => ?_
          have ht_mem := List.mem_toFinset.mp ht
          have hnP : ¬ zhTetHasOrientedFace t (ι_bdry u₁) (ι_bdry u₂) z = true := by
            intro hp
            obtain ⟨_, _, _, h2, h3⟩ := hFaceMemCard3 (hMan_M.2.2.1 t ht_mem) hp
            rcases hzx with rfl | rfl
            · exact h3 rfl
            · exact h2 rfl
          have hnN : ¬ zhTetHasOrientedFace t (ι_bdry u₂) (ι_bdry u₁) z = true := by
            intro hn
            obtain ⟨_, _, _, h2, h3⟩ := hFaceMemCard3 (hMan_M.2.2.1 t ht_mem) hn
            rcases hzx with rfl | rfl
            · exact h2 rfl
            · exact h3 rfl
          dsimp [sgnFace]; simp [hnP, hnN]
        · push_neg at hzx
          rcases hzx with ⟨hzx, hzy⟩
          let F_z : Finset (Fin N) := {ι_bdry u₁, ι_bdry u₂, z}
          have hFz3 : F_z.card = 3 := by
            dsimp [F_z]
            rw [Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]),
              Finset.card_insert_of_notMem (by simp [hzy.symm]), Finset.card_singleton]
          by_cases hex_t : ∃ t ∈ M_ext.tets, F_z ⊆ zhTetFinset t
          · rcases hMan_M.2.2.2.2.1 F_z hFz3 hex_t with hlen1_z | hlen2_z
            · exfalso
              obtain ⟨f_z, hfz_mem, hFz_eq⟩ := hBdry_eq_FM F_z ⟨hFz3, hlen1_z⟩
              have he_fz : e_S ⊆ pbtcTriFinset f_z := by
                intro u hu
                have hmem : ι_bdry u ∈ F_M f_z := by
                  rw [← hFz_eq]; dsimp [F_z]
                  simp only [e_S, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
                  rcases hu with rfl | rfl <;> tauto
                rcases Finset.mem_image.mp hmem with ⟨u', hu', hEq⟩
                exact hInj_bdry hEq ▸ hu'
              rcases hTwoTris f_z hfz_mem he_fz with rfl | rfl
              · have hz_mem : z ∈ ({ι_bdry u₁, ι_bdry u₂, z₁} : Finset (Fin N)) := by
                  rw [← hFM₁, ← hFz_eq]; dsimp [F_z]; simp
                simp [hzx, hzy, hnz₁] at hz_mem
              · have hz_mem : z ∈ ({ι_bdry u₁, ι_bdry u₂, z₂} : Finset (Fin N)) := by
                  rw [← hFM₂, ← hFz_eq]; dsimp [F_z]; simp
                simp [hzx, hzy, hnz₂] at hz_mem
            · have hnd_flt : (M_ext.tets.filter (fun t => decide (F_z ⊆ zhTetFinset t))).Nodup :=
                hNodup_Mtets.filter _
              cases hL : M_ext.tets.filter (fun t => decide (F_z ⊆ zhTetFinset t)) with
              | nil => rw [hL] at hlen2_z; simp at hlen2_z
              | cons q₁ qs =>
                cases qs with
                | nil => rw [hL] at hlen2_z; simp at hlen2_z
                | cons q₂ qs' =>
                  have hqs' : qs' = [] := by
                    rw [hL] at hlen2_z; simp at hlen2_z; exact hlen2_z
                  rw [hqs'] at hL
                  have hq12_ne : q₁ ≠ q₂ := by
                    have hnd' := hL ▸ hnd_flt
                    exact fun h => (List.nodup_cons.mp hnd').1 (h ▸ List.mem_cons_self)
                  have hq1_mem : q₁ ∈ M_ext.tets ∧ F_z ⊆ zhTetFinset q₁ := by
                    have hm : q₁ ∈ [q₁, q₂] := by simp
                    rw [← hL, List.mem_filter, decide_eq_true_eq] at hm; exact hm
                  have hq2_mem : q₂ ∈ M_ext.tets ∧ F_z ⊆ zhTetFinset q₂ := by
                    have hm : q₂ ∈ [q₁, q₂] := by simp
                    rw [← hL, List.mem_filter, decide_eq_true_eq] at hm; exact hm
                  have hOutZero : ∀ t ∈ M_ext.tets.toFinset, t ≠ q₁ → t ≠ q₂ →
                      sgnFace t (ι_bdry u₁) (ι_bdry u₂) z = 0 := by
                    intro t ht ht1 ht2
                    have ht_m := List.mem_toFinset.mp ht
                    have hnSub : ¬ (F_z ⊆ zhTetFinset t) := by
                      intro hSub
                      have hm : t ∈ [q₁, q₂] := hL ▸ List.mem_filter.mpr ⟨ht_m, decide_eq_true hSub⟩
                      simp [ht1, ht2] at hm
                    have hnP : ¬ zhTetHasOrientedFace t (ι_bdry u₁) (ι_bdry u₂) z = true :=
                      fun hp => hnSub (hFaceMemCard3 (hMan_M.2.2.1 t ht_m) hp).1
                    have hnN : ¬ zhTetHasOrientedFace t (ι_bdry u₂) (ι_bdry u₁) z = true := by
                      intro hn
                      have hS := (hFaceMemCard3 (hMan_M.2.2.1 t ht_m) hn).1
                      have heq : ({ι_bdry u₂, ι_bdry u₁, z} : Finset (Fin N)) = F_z := by
                        dsimp [F_z]; ext w; simp; tauto
                      exact hnSub (heq ▸ hS)
                    dsimp [sgnFace]; simp [hnP, hnN]
                  have hPair : ({q₁, q₂} : Finset _) ⊆ M_ext.tets.toFinset := by
                    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                    rcases ht with rfl | rfl
                    · exact List.mem_toFinset.mpr hq1_mem.1
                    · exact List.mem_toFinset.mpr hq2_mem.1
                  rw [← Finset.sum_subset hPair (fun t ht hnin => by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnin
                    exact hOutZero t ht hnin.1 hnin.2),
                    Finset.sum_pair hq12_ne]
                  have hd1 := hFaceDichotomy (hMan_M.2.2.1 q₁ hq1_mem.1) hq1_mem.2 hxy hzy.symm hzx.symm
                  have hd2 := hFaceDichotomy (hMan_M.2.2.1 q₂ hq2_mem.1) hq2_mem.2 hxy hzy.symm hzx.symm
                  have hNoBothP := hMan_M.2.2.2.2.2.1 q₁ hq1_mem.1 q₂ hq2_mem.1 hq12_ne
                    (ι_bdry u₁) (ι_bdry u₂) z
                  have hNoBothN := hMan_M.2.2.2.2.2.1 q₁ hq1_mem.1 q₂ hq2_mem.1 hq12_ne
                    (ι_bdry u₂) (ι_bdry u₁) z
                  dsimp [sgnFace]
                  rcases hd1.1 with hp1 | hn1 <;> rcases hd2.1 with hp2 | hn2
                  · exact False.elim (hNoBothP ⟨hp1, hp2⟩)
                  · have h1f : ¬ zhTetHasOrientedFace q₁ (ι_bdry u₂) (ι_bdry u₁) z = true :=
                      fun h => hd1.2 ⟨hp1, h⟩
                    have h2f : ¬ zhTetHasOrientedFace q₂ (ι_bdry u₁) (ι_bdry u₂) z = true :=
                      fun h => hd2.2 ⟨h, hn2⟩
                    simp [hp1, h1f, hn2, h2f]
                  · have h1f : ¬ zhTetHasOrientedFace q₁ (ι_bdry u₁) (ι_bdry u₂) z = true :=
                      fun h => hd1.2 ⟨h, hn1⟩
                    have h2f : ¬ zhTetHasOrientedFace q₂ (ι_bdry u₂) (ι_bdry u₁) z = true :=
                      fun h => hd2.2 ⟨hp2, h⟩
                    simp [hn1, h1f, hp2, h2f]
                  · exact False.elim (hNoBothN ⟨hn1, hn2⟩)
          · refine Finset.sum_eq_zero fun t ht => ?_
            have ht_m := List.mem_toFinset.mp ht
            have hnP : ¬ zhTetHasOrientedFace t (ι_bdry u₁) (ι_bdry u₂) z = true :=
              fun hp => hex_t ⟨t, ht_m, (hFaceMemCard3 (hMan_M.2.2.1 t ht_m) hp).1⟩
            have hnN : ¬ zhTetHasOrientedFace t (ι_bdry u₂) (ι_bdry u₁) z = true := by
              intro hn
              have hS := (hFaceMemCard3 (hMan_M.2.2.1 t ht_m) hn).1
              have heq : ({ι_bdry u₂, ι_bdry u₁, z} : Finset (Fin N)) = F_z := by
                dsimp [F_z]; ext w; simp; tauto
              exact hex_t ⟨t, ht_m, heq ▸ hS⟩
            dsimp [sgnFace]; simp [hnP, hnN]
      have hDoubleZero :
          ∑ z : Fin N, ∑ t ∈ M_ext.tets.toFinset, sgnFace t (ι_bdry u₁) (ι_bdry u₂) z = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun t ht =>
          hTetRowZero t (List.mem_toFinset.mp ht) (ι_bdry u₁) (ι_bdry u₂)
      have hSubZ : ({z₁, z₂} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hSubZ (fun z _ hnin => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnin
        exact hColOtherZero z hnin.1 hnin.2),
        Finset.sum_pair hz12_ne, hSum₁, hSum₂] at hDoubleZero
      omega

  
  let supNorm3 : R3 → ℝ := fun x => max (|x 0|) (max (|x 1|) (|x 2|))
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hSup_nonneg : ∀ x : R3, 0 ≤ supNorm3 x :=
    fun x => le_trans (abs_nonneg (x 0)) (le_max_left _ _)
  have hClosedCube_sup : ∀ (R : ℝ) (x : R3), x ∈ closedCube3 R ↔ supNorm3 x ≤ R := by
    intro R x
    simp only [closedCube3, supNorm3, Set.mem_setOf_eq, max_le_iff]
    exact ⟨fun hx => ⟨hx 0, hx 1, hx 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩
  have hOpenCube_sup : ∀ (R : ℝ) (x : R3), x ∈ openCube3 R ↔ supNorm3 x < R := by
    intro R x
    simp only [openCube3, supNorm3, Set.mem_setOf_eq, max_lt_iff]
    exact ⟨fun hx => ⟨hx 0, hx 1, hx 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩
  have hBdry1_sup : ∀ x : R3, x ∈ closedCube3 1 \ openCube3 1 ↔ supNorm3 x = 1 := by
    intro x
    rw [Set.mem_diff, hClosedCube_sup, hOpenCube_sup, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩
  have hSup_smul : ∀ (c : ℝ) (x : R3), 0 ≤ c → supNorm3 (c • x) = c * supNorm3 x := by
    intro c x hc
    dsimp [supNorm3]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc,
      ← mul_max_of_nonneg _ _ hc, ← mul_max_of_nonneg _ _ hc]
  have hSup_eq_zero : ∀ x : R3, supNorm3 x = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro h0
      ext i
      have hle : |x i| ≤ supNorm3 x := by
        fin_cases i
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      rw [h0] at hle
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    · rintro rfl; simp [supNorm3]

  have hCompactCube1 : IsCompact (closedCube3 1) := by
    have hClosed : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := fun i => by
      have hi := hx i; have h0 := abs_nonneg (x i); nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have := hsq 0; have := hsq 1; have := hsq 2; have := norm_nonneg x
    nlinarith

  let κ : Fin (S.n + 1) → Fin W₁₁.n := Fin.lastCases v_apex (ι_M ∘ ι_bdry)
  have hInj_κ : Function.Injective κ := by
    intro i j
    refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
    · intro _; rfl
    · intro b hEq
      simp only [κ, Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply] at hEq
      exact False.elim (Fin.castSucc_ne_last _ hEq.symm)
    · intro a hEq
      simp only [κ, Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply] at hEq
      exact False.elim (Fin.castSucc_ne_last _ hEq)
    · intro a b hEq
      simp only [κ, Fin.lastCases_castSucc, Function.comp_apply] at hEq
      exact congrArg Fin.castSucc (hInj_comp hEq)

  let ψ_cap : R3 → (Fin W₁₁.n → ℝ) := fun x => pbtcPushLinear κ (pbtcConeMap β x)
  let pull_S : (Fin W₁₁.n → ℝ) → (Fin S.n → ℝ) := fun w j => w (ι_M (ι_bdry j))
  let φ_cap : (Fin W₁₁.n → ℝ) → R3 := fun w =>
    if 1 - w v_apex ≤ 0 then (0 : R3)
    else (1 - w v_apex) • β_inv ((1 - w v_apex)⁻¹ • pull_S w)
  let C_cap : Set (Fin W₁₁.n → ℝ) := ψ_cap '' closedCube3 1

  have hκ_lift : ∀ u : Fin S.n → ℝ,
      pbtcPushLinear κ (pbtcLiftZero u) = pbtcPushLinear ι_M (pbtcPushLinear ι_bdry u) := by
    intro u
    rw [hLift_eq_push, hPush_comp, hPush_comp]
    have hcomp : κ ∘ Fin.castSucc = ι_M ∘ ι_bdry := by
      ext j; simp [κ]
    rw [hcomp]

  have hψcap_eval : ∀ x : R3,
      ψ_cap x = if supNorm3 x = 0 then Pi.single v_apex 1
        else (1 - supNorm3 x) • Pi.single v_apex 1 +
          supNorm3 x • pbtcPushLinear ι_M (pbtcPushLinear ι_bdry (β ((supNorm3 x)⁻¹ • x))) := by
    intro x
    dsimp [ψ_cap, pbtcConeMap, supNorm3]
    split_ifs with hr
    · rw [hPush_single]; simp [κ]
    · rw [map_add, map_smul, map_smul, hPush_single, hκ_lift]; simp [κ]

  have hψcap_bdry : ∀ x ∈ closedCube3 1 \ openCube3 1,
      ψ_cap x = pbtcPushLinear ι_M (pbtcPushLinear ι_bdry (β x)) := by
    intro x hx
    have hr1 : supNorm3 x = 1 := (hBdry1_sup x).mp hx
    rw [hψcap_eval x]
    change (if supNorm3 x = 0 then _ else _) = _
    rw [hr1]
    norm_num

  have hPA_ψcap : IsZHChartPAOn (closedCube3 1) ψ_cap := by
    rcases hPA_cone with ⟨hCont_c, cells, hPart, hAff⟩
    refine ⟨(pbtcPushLinear κ).continuous_of_finiteDimensional.comp_continuousOn hCont_c,
      cells, hPart, fun H hH => ?_⟩
    rcases hAff H hH with ⟨A, hA⟩
    exact ⟨(pbtcPushLinear κ).toAffineMap.comp A, fun x hx => congrArg (pbtcPushLinear κ) (hA hx)⟩

  have hCont_ψcap : ContinuousOn ψ_cap (closedCube3 1) := hPA_ψcap.1

  have hLeft_cap : ∀ x ∈ closedCube3 1, φ_cap (ψ_cap x) = x := by
    intro x hx
    have hr_le1 : supNorm3 x ≤ 1 := (hClosedCube_sup 1 x).mp hx
    have hr_nn : 0 ≤ supNorm3 x := hSup_nonneg x
    by_cases hr0 : supNorm3 x = 0
    · have hx0 : x = 0 := (hSup_eq_zero x).mp hr0
      subst hx0
      have hψ0 : ψ_cap 0 = Pi.single v_apex 1 := by
        rw [hψcap_eval 0]; simp [supNorm3]
      rw [hψ0]
      dsimp [φ_cap]
      rw [Pi.single_eq_same]
      norm_num
    · have hr_pos : 0 < supNorm3 x := lt_of_le_of_ne hr_nn (Ne.symm hr0)
      have hψ_val : ψ_cap x = (1 - supNorm3 x) • Pi.single v_apex 1 +
          supNorm3 x • pbtcPushLinear (ι_M ∘ ι_bdry) (β ((supNorm3 x)⁻¹ • x)) := by
        rw [hψcap_eval x, ← hPush_comp]
        change (if supNorm3 x = 0 then _ else _) = _
        rw [if_neg hr0]
      have hv_not_comp : v_apex ∉ Set.range (ι_M ∘ ι_bdry) := by
        rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last _ hj
      have hψ_apex : (ψ_cap x) v_apex = 1 - supNorm3 x := by
        rw [hψ_val]
        simp [Pi.single_eq_same, hPush_out _ _ _ hv_not_comp]
      have hp_pull : pull_S (ψ_cap x) = supNorm3 x • β ((supNorm3 x)⁻¹ • x) := by
        ext j
        dsimp [pull_S]
        rw [hψ_val]
        have hne : ι_M (ι_bdry j) ≠ v_apex := Fin.castSucc_ne_last _
        have hj_eq : (pbtcPushLinear (ι_M ∘ ι_bdry) (β ((supNorm3 x)⁻¹ • x))) (ι_M (ι_bdry j)) =
            β ((supNorm3 x)⁻¹ • x) j :=
          hPush_left hInj_comp (β ((supNorm3 x)⁻¹ • x)) j
        simp [hSingleNe hne, hj_eq]
      have hy_bdry : (supNorm3 x)⁻¹ • x ∈ closedCube3 1 \ openCube3 1 := by
        rw [hBdry1_sup, hSup_smul _ _ (inv_nonneg.mpr (le_of_lt hr_pos)), inv_mul_cancel₀ hr0]
      dsimp [φ_cap]
      rw [hψ_apex, sub_sub_cancel, if_neg (not_le.mpr hr_pos), hp_pull,
        inv_smul_smul₀ hr0, hLeft_β _ hy_bdry, smul_inv_smul₀ hr0]

  have hMaps_φcap : Set.MapsTo φ_cap C_cap (closedCube3 1) := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [hLeft_cap x hx]

  have hRight_cap : ∀ w ∈ C_cap, ψ_cap (φ_cap w) = w := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hLeft_cap x hx]

  have hCont_φcap : ContinuousOn φ_cap C_cap := by
    rw [continuousOn_iff_isClosed]
    intro F hClosed_F
    have hComp_CF : IsCompact (closedCube3 1 ∩ F) := hCompactCube1.inter_right hClosed_F
    have hClosed_img : IsClosed (ψ_cap '' (closedCube3 1 ∩ F)) :=
      (hComp_CF.image_of_continuousOn (hCont_ψcap.mono Set.inter_subset_left)).isClosed
    refine ⟨ψ_cap '' (closedCube3 1 ∩ F), hClosed_img, ?_⟩
    ext w
    constructor
    · rintro ⟨hwF, x, hx, rfl⟩
      rw [Set.mem_preimage, hLeft_cap x hx] at hwF
      exact ⟨⟨x, ⟨hx, hwF⟩, rfl⟩, ⟨x, hx, rfl⟩⟩
    · rintro ⟨⟨x, ⟨hx, hxF⟩, rfl⟩, hwC⟩
      refine ⟨?_, hwC⟩
      rw [Set.mem_preimage, hLeft_cap x hx]
      exact hxF

  have hStarApex_eq_Ccap : W₁₁.closedStar v_apex = C_cap := by
    ext w
    constructor
    · rintro ⟨t, ht, hv_in, hwt⟩
      rcases List.mem_append.mp ht with ht_map | ht_cone
      · rcases List.mem_map.mp ht_map with ⟨t_M, _, rfl⟩
        rw [hMapTetFinset] at hv_in
        exact False.elim (hv_not_in_map _ hv_in)
      · rcases List.mem_map.mp ht_cone with ⟨f, hf, rfl⟩
        have hne_FM : (F_M f).Nonempty := Finset.card_pos.mp (by linarith [hFM_card3 f hf])
        rw [hConeTetFinset, hConeSimplexEq (F_M f) hne_FM] at hwt
        rcases hwt with ⟨s, ⟨hs0, hs1⟩, z, hzFM, rfl⟩
        have hz_img : z ∈ pbtcPushLinear ι_bdry '' zhSimplexCarrier S.n (pbtcTriFinset f) := by
          rwa [hPush_simplex hInj_bdry (pbtcTriFinset f)]
        rcases hz_img with ⟨u, hu_f, rfl⟩
        have huS : u ∈ S.carrier := ⟨f, hf, hu_f⟩
        by_cases hs_zero : s = 0
        · subst hs_zero
          refine ⟨0, by rw [hClosedCube_sup]; simp [supNorm3], ?_⟩
          rw [hψcap_eval 0]; simp [supNorm3, v_apex]
        · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
          let y := β_inv u
          have hy_bdry : y ∈ closedCube3 1 \ openCube3 1 := hMaps_βinv huS
          have hy_sup1 : supNorm3 y = 1 := (hBdry1_sup y).mp hy_bdry
          let x : R3 := s • y
          have hx_sup : supNorm3 x = s := by
            dsimp [x]; rw [hSup_smul s y hs0, hy_sup1, mul_one]
          have hx_mem : x ∈ closedCube3 1 := (hClosedCube_sup 1 x).mpr (hx_sup ▸ hs1)
          refine ⟨x, hx_mem, ?_⟩
          rw [hψcap_eval x]
          change (if supNorm3 x = 0 then _ else _) = _
          rw [hx_sup, if_neg hs_zero]
          dsimp [x, v_apex, ι_M]
          rw [inv_smul_smul₀ hs_zero, hRight_β u huS, hLift_eq_push]
    · rintro ⟨x, hx, rfl⟩
      have hr_le1 : supNorm3 x ≤ 1 := (hClosedCube_sup 1 x).mp hx
      have hr_nn : 0 ≤ supNorm3 x := hSup_nonneg x
      by_cases hr0 : supNorm3 x = 0
      · cases hStris : S.tris with
        | nil => exact False.elim (hSph.1.1 hStris)
        | cons f₀ fs =>
          have hf₀ : f₀ ∈ S.tris := by simp [hStris]
          refine ⟨coneTetOf f₀, List.mem_append_right _ (List.mem_map_of_mem hf₀), ?_, ?_⟩
          · rw [hConeTetFinset]; exact Finset.mem_insert_self _ _
          · rw [hψcap_eval x]
            change (if supNorm3 x = 0 then _ else _) ∈ _
            rw [if_pos hr0, hConeTetFinset]
            exact hSingleSimplex (Finset.mem_insert_self _ _)
      · have hr_pos : 0 < supNorm3 x := lt_of_le_of_ne hr_nn (Ne.symm hr0)
        have hy_bdry : (supNorm3 x)⁻¹ • x ∈ closedCube3 1 \ openCube3 1 := by
          rw [hBdry1_sup, hSup_smul _ _ (inv_nonneg.mpr (le_of_lt hr_pos)), inv_mul_cancel₀ hr0]
        rcases hMaps_β hy_bdry with ⟨f, hf, hβf⟩
        have hne_FM : (F_M f).Nonempty := Finset.card_pos.mp (by linarith [hFM_card3 f hf])
        refine ⟨coneTetOf f, List.mem_append_right _ (List.mem_map_of_mem hf), ?_, ?_⟩
        · rw [hConeTetFinset]; exact Finset.mem_insert_self _ _
        · rw [hConeTetFinset, hConeSimplexEq (F_M f) hne_FM]
          refine ⟨supNorm3 x, ⟨hr_nn, hr_le1⟩, pbtcPushLinear ι_bdry (β ((supNorm3 x)⁻¹ • x)), ?_, ?_⟩
          · rw [← hPush_simplex hInj_bdry (pbtcTriFinset f)]
            exact Set.mem_image_of_mem _ hβf
          · rw [hψcap_eval x]
            change (if supNorm3 x = 0 then _ else _) = _
            dsimp [v_apex, ι_M]
            rw [if_neg hr0, hLift_eq_push]

  have hφ_apex_zero : φ_cap (Pi.single v_apex 1) = 0 := by
    dsimp [φ_cap]; rw [Pi.single_eq_same]; norm_num

  have hφ_apex_link :
      φ_cap '' {w ∈ W₁₁.closedStar v_apex | w v_apex = 0} = closedCube3 1 \ openCube3 1 := by
    rw [hStarApex_eq_Ccap]
    ext x
    constructor
    · rintro ⟨_, ⟨⟨y, hy, rfl⟩, h0⟩, rfl⟩
      rw [hLeft_cap y hy, hBdry1_sup]
      have h0' := congrFun (hψcap_eval y) v_apex
      rw [h0] at h0'
      by_cases hr0 : supNorm3 y = 0
      · exfalso
        rw [if_pos hr0, Pi.single_eq_same] at h0'
        norm_num at h0'
      · rw [if_neg hr0] at h0'
        have hout : v_apex ∉ Set.range ι_M := fun ⟨k, hk⟩ => Fin.castSucc_ne_last k hk
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
          hPush_out ι_M _ _ hout, mul_zero, add_zero] at h0'
        linarith
    · intro hx
      refine ⟨ψ_cap x, ⟨⟨x, hx.1, rfl⟩, ?_⟩, hLeft_cap x hx.1⟩
      rw [hψcap_bdry x hx]
      exact hPush_out ι_M _ v_apex (fun ⟨k, hk⟩ => Fin.castSucc_ne_last k hk)

  have hPA_congr : ∀ {X : Set R3} {F G : R3 → R3},
      IsPiecewiseAffineMapOn X F → Set.EqOn G F X → IsPiecewiseAffineMapOn X G := by
    rintro X F G ⟨hCont, cells, hPart, hAff⟩ hEq
    refine ⟨hCont.congr hEq, cells, hPart, fun H hH => ?_⟩
    rcases hAff H hH with ⟨A, hA⟩
    refine ⟨A, (hEq.mono ?_).trans hA⟩
    intro u hu; rw [hPart.2.2]; exact ⟨H, hH, hu⟩

  let swap12 : R3 → R3 := fun u => BraidClosure.mkR3 (u 0) (u 2) (u 1)
  let swap12Lin : R3 →ₗ[ℝ] R3 := {
    toFun := swap12
    map_add' := fun x y => by ext i; fin_cases i <;> simp [swap12, BraidClosure.mkR3]
    map_smul' := fun r x => by ext i; fin_cases i <;> simp [swap12, BraidClosure.mkR3]
  }
  have hSwap12_inv : ∀ u : R3, swap12 (swap12 u) = u := by
    intro u; ext i; fin_cases i <;> rfl
  have hCont_swap12 : Continuous swap12 := swap12Lin.continuous_of_finiteDimensional
  let swap12Homeo : R3 ≃ₜ R3 := {
    toFun := swap12
    invFun := swap12
    left_inv := hSwap12_inv
    right_inv := hSwap12_inv
    continuous_toFun := hCont_swap12
    continuous_invFun := hCont_swap12
  }
  have hSwap12_inner : ∀ p u : R3, inner ℝ (swap12 p) u = inner ℝ p (swap12 u) := by
    intro p u
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    change u 0 * (swap12 p) 0 + u 1 * (swap12 p) 1 + u 2 * (swap12 p) 2 =
      (swap12 u) 0 * p 0 + (swap12 u) 1 * p 1 + (swap12 u) 2 * p 2
    have hp0 : (swap12 p) 0 = p 0 := rfl
    have hp1 : (swap12 p) 1 = p 2 := rfl
    have hp2 : (swap12 p) 2 = p 1 := rfl
    have hu0 : (swap12 u) 0 = u 0 := rfl
    have hu1 : (swap12 u) 1 = u 2 := rfl
    have hu2 : (swap12 u) 2 = u 1 := rfl
    rw [hp0, hp1, hp2, hu0, hu1, hu2]; ring

  have hPA_swap12 : ∀ {G : R3 → R3},
      IsPiecewiseAffineMapOn stdTetSet3 G →
      IsPiecewiseAffineMapOn stdTetSet3 (G ∘ swap12) := by
    rintro G ⟨hContG, cells, ⟨hIntNe, hDisj, hUnion⟩, hAff⟩
    have hMaps_tet : Set.MapsTo swap12 stdTetSet3 stdTetSet3 := by
      rintro u ⟨h0, h1, h2, hsum⟩
      exact ⟨h0, h2, h1, by change u 0 + u 2 + u 1 ≤ 1; linarith⟩
    let mapCell : PolyCell3 → PolyCell3 := fun H => H.map (fun p => (swap12 p.1, p.2))
    have hCellImg : ∀ H : PolyCell3, polyCellSet (mapCell H) = swap12Homeo '' polyCellSet H := by
      intro H
      ext u
      constructor
      · intro hu
        refine ⟨swap12 u, ?_, hSwap12_inv u⟩
        intro p hp
        rw [← hSwap12_inner]
        exact hu (swap12 p.1, p.2) (List.mem_map_of_mem hp)
      · rintro ⟨v, hv, rfl⟩ p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        change inner ℝ (swap12 q.1) (swap12 v) ≤ q.2
        rw [hSwap12_inner, hSwap12_inv]
        exact hv q hq
    refine ⟨hContG.comp hCont_swap12.continuousOn hMaps_tet, cells.map mapCell,
      ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
      rw [hCellImg H, ← swap12Homeo.image_interior]
      exact (hIntNe H hH).image _
    · intro i j hij
      let i₀ : Fin cells.length := ⟨i.val, by simpa using i.isLt⟩
      let j₀ : Fin cells.length := ⟨j.val, by simpa using j.isLt⟩
      have hij₀ : i₀ ≠ j₀ := by
        intro h
        apply hij
        ext
        exact congrArg (Fin.val : Fin cells.length → ℕ) h
      have hi_eq : (cells.map mapCell)[i] = mapCell cells[i₀] := by simp [i₀]
      have hj_eq : (cells.map mapCell)[j] = mapCell cells[j₀] := by simp [j₀]
      rw [hi_eq, hj_eq, hCellImg, hCellImg,
        ← swap12Homeo.image_interior, ← swap12Homeo.image_interior]
      exact Set.disjoint_image_of_injective swap12Homeo.injective (hDisj i₀ j₀ hij₀)
    · ext u
      constructor
      · intro hu
        have hsu : swap12 u ∈ stdTetSet3 := hMaps_tet hu
        rw [hUnion] at hsu
        rcases hsu with ⟨H, hH, hsuH⟩
        refine ⟨mapCell H, List.mem_map_of_mem hH, ?_⟩
        rw [hCellImg H]
        exact ⟨swap12 u, hsuH, hSwap12_inv u⟩
      · rintro ⟨H', hH', huH'⟩
        rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
        rw [hCellImg H] at huH'
        rcases huH' with ⟨v, hvH, rfl⟩
        have hv_tet : v ∈ stdTetSet3 := by rw [hUnion]; exact ⟨H, hH, hvH⟩
        exact hMaps_tet hv_tet
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
      rcases hAff H hH with ⟨A, hA⟩
      refine ⟨A.comp swap12Lin.toAffineMap, fun u hu => ?_⟩
      rw [hCellImg H] at hu
      rcases hu with ⟨v, hvH, rfl⟩
      change G (swap12 (swap12 v)) = A (swap12 (swap12 v))
      rw [hSwap12_inv v]
      exact hA hvH

  have hApex_tetPA : ∀ t ∈ W₁₁.tets, v_apex ∈ zhTetFinset t →
      IsPiecewiseAffineMapOn stdTetSet3 (φ_cap ∘ zhStdTetEmbed W₁₁.n t) := by
    intro t ht hv_in
    rcases List.mem_append.mp ht with ht_map | ht_cone
    · rcases List.mem_map.mp ht_map with ⟨t_M, _, rfl⟩
      rw [hMapTetFinset] at hv_in
      exact False.elim (hv_not_in_map _ hv_in)
    · rcases List.mem_map.mp ht_cone with ⟨f, hf, rfl⟩
      let G_f : R3 → R3 := fun u =>
        if u 0 + u 1 + u 2 = 0 then (0 : R3)
        else (u 0 + u 1 + u 2) • β_inv (
          ((u 0 + u 1 + u 2)⁻¹ * u 0) • Pi.single f.1 1 +
          ((u 0 + u 1 + u 2)⁻¹ * u 1) • Pi.single f.2.1 1 +
          ((u 0 + u 1 + u 2)⁻¹ * u 2) • Pi.single f.2.2 1)
      have hEvalCone : ∀ (a₀ a₁ a₂ : Fin S.n) (u : R3), u ∈ stdTetSet3 →
          φ_cap (zhStdTetEmbed W₁₁.n
            (v_apex, ι_M (ι_bdry a₀), ι_M (ι_bdry a₁), ι_M (ι_bdry a₂)) u) =
          if u 0 + u 1 + u 2 = 0 then (0 : R3)
          else (u 0 + u 1 + u 2) • β_inv (
            ((u 0 + u 1 + u 2)⁻¹ * u 0) • Pi.single a₀ 1 +
            ((u 0 + u 1 + u 2)⁻¹ * u 1) • Pi.single a₁ 1 +
            ((u 0 + u 1 + u 2)⁻¹ * u 2) • Pi.single a₂ 1) := by
        intro a₀ a₁ a₂ u ⟨hu0, hu1, hu2, _⟩
        set w := zhStdTetEmbed W₁₁.n
          (v_apex, ι_M (ι_bdry a₀), ι_M (ι_bdry a₁), ι_M (ι_bdry a₂)) u
        have hw_apex : w v_apex = 1 - u 0 - u 1 - u 2 := by
          have hv_single0 : ∀ k : Fin N,
              (Pi.single (ι_M k) (1 : ℝ) : Fin W₁₁.n → ℝ) v_apex = 0 :=
            fun k => hSingleNe (Fin.castSucc_ne_last k).symm
          dsimp [w, zhStdTetEmbed, zhTetBaryComb]
          simp [Pi.single_eq_same, hv_single0]
        have h1w : 1 - w v_apex = u 0 + u 1 + u 2 := by rw [hw_apex]; ring
        have hpull : pull_S w =
            u 0 • Pi.single a₀ 1 + u 1 • Pi.single a₁ 1 + u 2 • Pi.single a₂ 1 := by
          ext j
          dsimp [pull_S, w, zhStdTetEmbed, zhTetBaryComb]
          have hne_ap : ι_M (ι_bdry j) ≠ v_apex := Fin.castSucc_ne_last _
          have hpull_s : ∀ a : Fin S.n,
              (Pi.single (ι_M (ι_bdry a)) (1 : ℝ) : Fin W₁₁.n → ℝ) (ι_M (ι_bdry j)) =
              (Pi.single a (1 : ℝ) : Fin S.n → ℝ) j := by
            intro a
            by_cases hja : j = a
            · subst hja; simp [Pi.single_eq_same]
            · have hne' : ι_M (ι_bdry j) ≠ ι_M (ι_bdry a) := fun h => hja (hInj_comp h)
              rw [hSingleNe hne', hSingleNe hja]
          simp [hSingleNe hne_ap, hpull_s]
        dsimp [φ_cap]
        rw [h1w, hpull]
        have hsum_nn : 0 ≤ u 0 + u 1 + u 2 := by linarith
        by_cases hsum0 : u 0 + u 1 + u 2 = 0
        · simp [hsum0]
        · have hpos : 0 < u 0 + u 1 + u 2 := lt_of_le_of_ne hsum_nn (Ne.symm hsum0)
          rw [if_neg (not_le.mpr hpos), if_neg hsum0]
          simp only [smul_add, smul_smul]
      dsimp [coneTetOf, makeConeTet]
      split_ifs
      · refine hPA_congr (hPA_swap12 (hPA_tris f hf)) ?_
        intro u hu
        dsimp [Function.comp, G_f]
        rw [hEvalCone f.1 f.2.2 f.2.1 u hu]
        have hs0 : (swap12 u) 0 = u 0 := rfl
        have hs1 : (swap12 u) 1 = u 2 := rfl
        have hs2 : (swap12 u) 2 = u 1 := rfl
        rw [hs0, hs1, hs2]
        have hsum_eq : u 0 + u 2 + u 1 = u 0 + u 1 + u 2 := by ring
        rw [hsum_eq]
        split_ifs with h0
        · rfl
        · congr 2
          abel
      · refine hPA_congr (hPA_tris f hf) ?_
        intro u hu
        dsimp [Function.comp, G_f]
        exact hEvalCone f.1 f.2.1 f.2.2 u hu

  have hCarr_W : W₁₁.carrier = (pbtcPushLinear ι_M '' M_ext.carrier) ∪ C_cap := by
    ext w
    constructor
    · rintro ⟨t, ht, hwt⟩
      rcases List.mem_append.mp ht with ht_map | ht_cone
      · left
        rcases List.mem_map.mp ht_map with ⟨t_M, ht_M, rfl⟩
        rw [hMapTetFinset, ← hPush_simplex hInj_ιM] at hwt
        rcases hwt with ⟨z, hz, rfl⟩
        exact ⟨z, ⟨t_M, ht_M, hz⟩, rfl⟩
      · right
        rw [← hStarApex_eq_Ccap]
        rcases List.mem_map.mp ht_cone with ⟨f, hf, rfl⟩
        refine ⟨coneTetOf f, List.mem_append_right _ (List.mem_map_of_mem hf), ?_, hwt⟩
        rw [hConeTetFinset]; exact Finset.mem_insert_self _ _
    · rintro (⟨z, ⟨t_M, ht_M, hz⟩, rfl⟩ | hwC)
      · refine ⟨pbtcMapTet ι_M t_M, List.mem_append_left _ (List.mem_map_of_mem ht_M), ?_⟩
        rw [hMapTetFinset, ← hPush_simplex hInj_ιM]
        exact Set.mem_image_of_mem _ hz
      · rw [← hStarApex_eq_Ccap] at hwC
        rcases hwC with ⟨t, ht, _, hwt⟩
        exact ⟨t, ht, hwt⟩

  have hBdryCap_eq :
      ψ_cap '' (closedCube3 1 \ openCube3 1) = pbtcPushLinear ι_M '' M_ext.bdryCarrier := by
    have hβ_img : β '' (closedCube3 1 \ openCube3 1) = S.carrier := by
      ext u
      exact ⟨fun ⟨x, hx, hEq⟩ => hEq ▸ hMaps_β hx,
        fun hu => ⟨β_inv u, hMaps_βinv hu, hRight_β u hu⟩⟩
    rw [← hBdry_eq, ← hβ_img]
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hψcap_bdry x hx]
      exact ⟨pbtcPushLinear ι_bdry (β x), ⟨β x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, hψcap_bdry x hx⟩

  have hBdry_sub_Mcarr : M_ext.bdryCarrier ⊆ M_ext.carrier := by
    rintro z ⟨F, ⟨_, hlen1⟩, hzF⟩
    cases hflt : M_ext.tets.filter (fun t => decide (F ⊆ zhTetFinset t)) with
    | nil => rw [hflt] at hlen1; simp at hlen1
    | cons t_M ts =>
      have hm : t_M ∈ M_ext.tets.filter (fun t => decide (F ⊆ zhTetFinset t)) := by
        rw [hflt]; exact List.mem_cons_self
      rw [List.mem_filter, decide_eq_true_eq] at hm
      exact ⟨t_M, hm.1, hzF.1, hzF.2.1, fun i hi => hzF.2.2 i (fun hiF => hi (hm.2 hiF))⟩

  have hInter_W :
      (pbtcPushLinear ι_M '' M_ext.carrier) ∩ C_cap = ψ_cap '' (closedCube3 1 \ openCube3 1) := by
    ext w
    constructor
    · rintro ⟨⟨z, _, rfl⟩, hwC⟩
      have hw_apex0 : (pbtcPushLinear ι_M z) v_apex = 0 :=
        hPush_out ι_M z v_apex (fun ⟨k, hk⟩ => Fin.castSucc_ne_last k hk)
      have hw_star : pbtcPushLinear ι_M z ∈ W₁₁.closedStar v_apex := by
        rwa [hStarApex_eq_Ccap]
      have hφ_mem : φ_cap (pbtcPushLinear ι_M z) ∈ closedCube3 1 \ openCube3 1 := by
        rw [← hφ_apex_link]
        exact ⟨pbtcPushLinear ι_M z, ⟨hw_star, hw_apex0⟩, rfl⟩
      exact ⟨φ_cap (pbtcPushLinear ι_M z), hφ_mem, hRight_cap _ hwC⟩
    · intro hw
      refine ⟨?_, Set.image_mono Set.diff_subset hw⟩
      rw [hBdryCap_eq] at hw
      exact Set.image_mono hBdry_sub_Mcarr hw

  
  let dropLast : (Fin W₁₁.n → ℝ) → (Fin N → ℝ) := fun w i => w (ι_M i)
  have hCont_drop : Continuous dropLast :=
    continuous_pi fun i => continuous_apply (ι_M i)
  have hDrop_push : ∀ z : Fin N → ℝ, dropLast (pbtcPushLinear ι_M z) = z := by
    intro z; ext i; exact hPush_left hInj_ιM z i
  have hPush_drop : ∀ w : Fin W₁₁.n → ℝ, w v_apex = 0 → pbtcPushLinear ι_M (dropLast w) = w := by
    intro w hw0
    ext i
    refine Fin.lastCases ?_ ?_ i
    · rw [hw0, hPush_out ι_M _ v_apex (fun ⟨k, hk⟩ => Fin.castSucc_ne_last k hk)]
    · intro k; exact hPush_left hInj_ιM (dropLast w) k

  have hPush_stdEmbed : ∀ (t_M : Fin N × Fin N × Fin N × Fin N) (u : R3),
      pbtcPushLinear ι_M (zhStdTetEmbed N t_M u) =
        zhStdTetEmbed W₁₁.n (pbtcMapTet ι_M t_M) u := by
    intro t_M u
    dsimp [zhStdTetEmbed, zhTetBaryComb, pbtcMapTet]
    simp only [map_add, map_smul, hPush_single]

  have hChart_int : ∀ v₀ : Fin N, v₀ ∉ Set.range ι_bdry →
      ∃ (φ_v : (Fin W₁₁.n → ℝ) → R3) (ψ_v : R3 → (Fin W₁₁.n → ℝ)),
        ContinuousOn φ_v (W₁₁.closedStar (Fin.castSucc v₀)) ∧
        IsZHChartPAOn (closedCube3 1) ψ_v ∧
        (∀ t ∈ W₁₁.tets, Fin.castSucc v₀ ∈ zhTetFinset t →
          IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed W₁₁.n t)) ∧
        Set.MapsTo φ_v (W₁₁.closedStar (Fin.castSucc v₀)) (closedCube3 1) ∧
        Set.MapsTo ψ_v (closedCube3 1) (W₁₁.closedStar (Fin.castSucc v₀)) ∧
        (∀ w ∈ W₁₁.closedStar (Fin.castSucc v₀), ψ_v (φ_v w) = w) ∧
        (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
        φ_v (Pi.single (Fin.castSucc v₀) 1) = 0 ∧
        φ_v '' {w ∈ W₁₁.closedStar (Fin.castSucc v₀) | w (Fin.castSucc v₀) = 0} =
          closedCube3 1 \ openCube3 1 := by
    intro v₀ hv₀_nin
    have hNoBdry_v0 : ∀ F : Finset (Fin N), M_ext.isBdryFace F → v₀ ∉ F := by
      intro F hFB hv₀F
      obtain ⟨f, _, rfl⟩ := hBdry_eq_FM F hFB
      rcases Finset.mem_image.mp hv₀F with ⟨u, _, hEq⟩
      exact hv₀_nin ⟨u, hEq⟩
    obtain ⟨φ₀, ψ₀, hCont_φ0, hPA_ψ0, hTetPA_0, hMaps_φ0, hMaps_ψ0,
      hLeft_0, hRight_0, hZero_0, hLink_0⟩ := (hMan_M.2.2.2.2.2.2 v₀).1 hNoBdry_v0
    have hNoCone_v0 : ∀ t ∈ tets_cone, ι_M v₀ ∉ zhTetFinset t := by
      intro t ht hmem
      rcases List.mem_map.mp ht with ⟨f, _, rfl⟩
      rw [hConeTetFinset, Finset.mem_insert] at hmem
      rcases Finset.mem_image.mp (hmem.resolve_left (Fin.castSucc_ne_last v₀)) with ⟨y, hy, hEq⟩
      rcases Finset.mem_image.mp (hInj_ιM hEq ▸ hy) with ⟨u, _, hEq'⟩
      exact hv₀_nin ⟨u, hEq'⟩
    have hStar_int : W₁₁.closedStar (ι_M v₀) = pbtcPushLinear ι_M '' M_ext.closedStar v₀ := by
      ext w
      constructor
      · rintro ⟨t, ht, hv_in, hwt⟩
        rcases List.mem_append.mp ht with ht_map | ht_cone
        · rcases List.mem_map.mp ht_map with ⟨t_M, ht_M, rfl⟩
          rw [hMapTetFinset] at hv_in hwt
          rcases Finset.mem_image.mp hv_in with ⟨y, hy, hEq⟩
          have hv₀_tM : v₀ ∈ zhTetFinset t_M := hInj_ιM hEq ▸ hy
          rw [← hPush_simplex hInj_ιM] at hwt
          rcases hwt with ⟨z, hz, rfl⟩
          exact ⟨z, ⟨t_M, ht_M, hv₀_tM, hz⟩, rfl⟩
        · exact False.elim (hNoCone_v0 t ht_cone hv_in)
      · rintro ⟨z, ⟨t_M, ht_M, hv₀_tM, hz⟩, rfl⟩
        refine ⟨pbtcMapTet ι_M t_M, List.mem_append_left _ (List.mem_map_of_mem ht_M), ?_, ?_⟩
        · rw [hMapTetFinset]; exact Finset.mem_image_of_mem ι_M hv₀_tM
        · rw [hMapTetFinset, ← hPush_simplex hInj_ιM]; exact Set.mem_image_of_mem _ hz
    let φ_v : (Fin W₁₁.n → ℝ) → R3 := φ₀ ∘ dropLast
    let ψ_v : R3 → (Fin W₁₁.n → ℝ) := pbtcPushLinear ι_M ∘ ψ₀
    have hPA_ψv : IsZHChartPAOn (closedCube3 1) ψ_v := by
      rcases hPA_ψ0 with ⟨hCont0, cells, hPart, hAff⟩
      refine ⟨(pbtcPushLinear ι_M).continuous_of_finiteDimensional.comp_continuousOn hCont0,
        cells, hPart, fun H hH => ?_⟩
      rcases hAff H hH with ⟨A, hA⟩
      exact ⟨(pbtcPushLinear ι_M).toAffineMap.comp A,
        fun x hx => congrArg (pbtcPushLinear ι_M) (hA hx)⟩
    have hMaps_drop : Set.MapsTo dropLast (W₁₁.closedStar (ι_M v₀)) (M_ext.closedStar v₀) := by
      rintro w₀ ⟨t, ht, hv_in, hwt⟩
      have hw : w₀ ∈ pbtcPushLinear ι_M '' M_ext.closedStar v₀ := by
        rw [← hStar_int]; exact ⟨t, ht, hv_in, hwt⟩
      rcases hw with ⟨z, hz, rfl⟩
      rwa [hDrop_push]
    refine ⟨φ_v, ψ_v, hCont_φ0.comp hCont_drop.continuousOn hMaps_drop, hPA_ψv,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht hv_in
      rcases List.mem_append.mp ht with ht_map | ht_cone
      · rcases List.mem_map.mp ht_map with ⟨t_M, ht_M, rfl⟩
        rw [hMapTetFinset] at hv_in
        rcases Finset.mem_image.mp hv_in with ⟨y, hy, hEq⟩
        have hv₀_tM : v₀ ∈ zhTetFinset t_M := hInj_ιM hEq ▸ hy
        refine hPA_congr (hTetPA_0 t_M ht_M hv₀_tM) ?_
        intro u _
        dsimp [φ_v, Function.comp]
        rw [← hPush_stdEmbed, hDrop_push]
      · exact False.elim (hNoCone_v0 t ht_cone hv_in)
    · exact hMaps_φ0.comp hMaps_drop
    · intro x hx
      rw [hStar_int]
      exact Set.mem_image_of_mem _ (hMaps_ψ0 hx)
    · intro w hw
      rw [hStar_int] at hw
      rcases hw with ⟨z, hz, rfl⟩
      dsimp [φ_v, ψ_v]
      rw [hDrop_push, hLeft_0 z hz]
    · intro x hx
      dsimp [φ_v, ψ_v]
      rw [hDrop_push, hRight_0 x hx]
    · dsimp [φ_v]
      rw [← hPush_single ι_M v₀, hDrop_push]
      exact hZero_0
    · rw [← hLink_0]
      ext x
      constructor
      · rintro ⟨w, ⟨hwS, hw0⟩, rfl⟩
        rw [hStar_int] at hwS
        rcases hwS with ⟨z, hzS, rfl⟩
        rw [hPush_left hInj_ιM] at hw0
        exact ⟨z, ⟨hzS, hw0⟩, by dsimp [φ_v]; rw [hDrop_push]⟩
      · rintro ⟨z, ⟨hzS, hz0⟩, rfl⟩
        refine ⟨pbtcPushLinear ι_M z, ⟨?_, ?_⟩, by dsimp [φ_v]; rw [hDrop_push]⟩
        · rw [hStar_int]; exact Set.mem_image_of_mem _ hzS
        · rw [hPush_left hInj_ιM]; exact hz0

  have hComp_simp : ∀ (m : ℕ) (s : Finset (Fin m)), IsCompact (zhSimplexCarrier m s) := by
    intro m s
    have hClosed : IsClosed (zhSimplexCarrier m s) := by
      have hEq : zhSimplexCarrier m s =
          (⋂ i : Fin m, {w : Fin m → ℝ | 0 ≤ w i}) ∩
          ({w : Fin m → ℝ | ∑ i : Fin m, w i = 1} ∩
           ⋂ i : Fin m, {w : Fin m → ℝ | i ∉ s → w i = 0}) := by
        ext w; simp [zhSimplexCarrier, and_assoc]
      rw [hEq]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        ((isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const).inter
         (isClosed_iInter fun i => ?_))
      by_cases hi : i ∈ s
      · simp [hi, isClosed_univ]
      · simpa [hi] using isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin m => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
      hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    have hle : w i ≤ ∑ k : Fin m, w k :=
      Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ i)
    linarith [hw.2.1]

  have hBdry_star : ∀ v₀ ∈ Set.range ι_bdry,
      (∃ f : Finset (Fin N), M_ext.isBdryFace f ∧ v₀ ∈ f) ∧
      W₁₁.closedStar (Fin.castSucc v₀) =
        (pbtcLiftZero '' M_ext.closedStar v₀) ∪
        pbtcStarConeSet (M_ext.closedStar v₀ ∩ M_ext.bdryCarrier) ∧
      (∀ t ∈ tets_cone, Fin.castSucc v₀ ∈ zhTetFinset t →
        ∃ c₀ c₁ c₂ : Fin N,
          t = (Fin.last N, Fin.castSucc c₀, Fin.castSucc c₁, Fin.castSucc c₂) ∧
          ({c₀, c₁, c₂} : Finset (Fin N)).card = 3 ∧
          zhSimplexCarrier N {c₀, c₁, c₂} ⊆ M_ext.closedStar v₀ ∩ M_ext.bdryCarrier ∧
          ∃ t_M ∈ M_ext.tets, v₀ ∈ zhTetFinset t_M ∧ {c₀, c₁, c₂} ⊆ zhTetFinset t_M) := by
    rintro v₀ ⟨u, rfl⟩
    obtain ⟨f_u, hf_u, hu_fu⟩ := hSph.1.2.2.2.1 u
    have hex_bdry : ∃ f : Finset (Fin N), M_ext.isBdryFace f ∧ ι_bdry u ∈ f :=
      ⟨F_M f_u, hFM_isBdry f_u hf_u, Finset.mem_image_of_mem ι_bdry hu_fu⟩
    obtain ⟨φ_M, ψ_M, hCont_φM, _, _, _, _, hLeft_M, _, _, hImg_D0, hImg_linkM⟩ :=
      (hMan_M.2.2.2.2.2.2 (ι_bdry u)).2 hex_bdry
    let D₀ : Set (Fin N → ℝ) := M_ext.closedStar (ι_bdry u) ∩ M_ext.bdryCarrier
    let tris_u := S.tris.filter (fun f => decide (u ∈ pbtcTriFinset f))
    let A_u : Set (Fin N → ℝ) := ⋃ f ∈ tris_u.toFinset, zhSimplexCarrier N (F_M f)
    have hFM_in_tM : ∀ f ∈ S.tris, u ∈ pbtcTriFinset f →
        ∃ t_M ∈ M_ext.tets, ι_bdry u ∈ zhTetFinset t_M ∧ F_M f ⊆ zhTetFinset t_M := by
      intro f hf huf
      have hlen1 := (hFM_isBdry f hf).2
      cases hflt : M_ext.tets.filter (fun t => decide (F_M f ⊆ zhTetFinset t)) with
      | nil => rw [hflt] at hlen1; simp at hlen1
      | cons t_M ts =>
        have hm : t_M ∈ M_ext.tets.filter (fun t => decide (F_M f ⊆ zhTetFinset t)) := by
          rw [hflt]; exact List.mem_cons_self
        rw [List.mem_filter, decide_eq_true_eq] at hm
        exact ⟨t_M, hm.1, hm.2 (Finset.mem_image_of_mem ι_bdry huf), hm.2⟩
    have hAu_sub_D0 : A_u ⊆ D₀ := by
      intro w hw
      simp only [A_u, Set.mem_iUnion, List.mem_toFinset, tris_u, List.mem_filter,
        decide_eq_true_eq] at hw
      rcases hw with ⟨f, ⟨hf, huf⟩, hwf⟩
      obtain ⟨t_M, ht_M, hu_tM, hSub_tM⟩ := hFM_in_tM f hf huf
      refine ⟨⟨t_M, ht_M, hu_tM, hwf.1, hwf.2.1, fun i hi => hwf.2.2 i (fun hiF => hi (hSub_tM hiF))⟩,
        ⟨F_M f, hFM_isBdry f hf, hwf⟩⟩
    have hComp_Au : IsCompact A_u :=
      tris_u.toFinset.finite_toSet.isCompact_biUnion fun f _ => hComp_simp N (F_M f)
    have hClosed_imgAu : IsClosed (φ_M '' A_u) :=
      (hComp_Au.image_of_continuousOn
        (hCont_φM.mono (hAu_sub_D0.trans Set.inter_subset_left))).isClosed
    have hOpenSq_sub : {y : R3 | |y 0| < 1 ∧ |y 1| < 1 ∧ y 2 = 0} ⊆ φ_M '' A_u := by
      rintro y ⟨hy0, hy1, hy2⟩
      have hy_cube1 : y ∈ closedCube3 1 := by
        intro i; fin_cases i
        · exact le_of_lt hy0
        · exact le_of_lt hy1
        · change |y 2| ≤ 1; rw [hy2]; norm_num
      have hy_open1 : y ∈ openCube3 1 := by
        intro i; fin_cases i
        · exact hy0
        · exact hy1
        · change |y 2| < 1; rw [hy2]; norm_num
      have hy_D0 : y ∈ φ_M '' D₀ := by
        rw [hImg_D0]; exact ⟨hy_cube1, hy2⟩
      rcases hy_D0 with ⟨w, hwD0, rfl⟩
      have hw_ne0 : w (ι_bdry u) ≠ 0 := by
        intro hw0
        have hmem_lk : φ_M w ∈ φ_M '' {z ∈ M_ext.closedStar (ι_bdry u) | z (ι_bdry u) = 0} :=
          ⟨w, ⟨hwD0.1, hw0⟩, rfl⟩
        rw [hImg_linkM] at hmem_lk
        exact hmem_lk.1.2 hy_open1
      rcases hwD0.2 with ⟨F, hFBdry, hwF⟩
      obtain ⟨f, hf, rfl⟩ := hBdry_eq_FM F hFBdry
      have hv_in_FM : ι_bdry u ∈ F_M f := by
        by_contra hnin
        exact hw_ne0 (hwF.2.2 _ hnin)
      rcases Finset.mem_image.mp hv_in_FM with ⟨u', hu'_f, hEq_u⟩
      have hu_f : u ∈ pbtcTriFinset f := hInj_bdry hEq_u ▸ hu'_f
      refine Set.mem_image_of_mem φ_M ?_
      simp only [A_u, Set.mem_iUnion, List.mem_toFinset, tris_u, List.mem_filter, decide_eq_true_eq]
      exact ⟨f, ⟨hf, hu_f⟩, hwF⟩
    have hClosedSq_sub : {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ⊆ φ_M '' A_u := by
      rintro x ⟨hx1, hx2⟩
      let K_t : Set ℝ := (fun t : ℝ => t • x) ⁻¹' (φ_M '' A_u)
      have hClosed_Kt : IsClosed K_t :=
        hClosed_imgAu.preimage (continuous_id.smul continuous_const)
      have hIoo_sub : Set.Ioo (0 : ℝ) 1 ⊆ K_t := by
        rintro t ⟨ht0, ht1⟩
        apply hOpenSq_sub
        refine ⟨?_, ?_, ?_⟩
        · change |t * x 0| < 1
          rw [abs_mul, abs_of_pos ht0]
          calc t * |x 0| ≤ t * 1 := mul_le_mul_of_nonneg_left (hx1 0) (le_of_lt ht0)
            _ < 1 := by linarith
        · change |t * x 1| < 1
          rw [abs_mul, abs_of_pos ht0]
          calc t * |x 1| ≤ t * 1 := mul_le_mul_of_nonneg_left (hx1 1) (le_of_lt ht0)
            _ < 1 := by linarith
        · change t * x 2 = 0
          rw [hx2, mul_zero]
      have h1_mem : (1 : ℝ) ∈ K_t := by
        rw [← hClosed_Kt.closure_eq]
        have h1_icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
        rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at h1_icc
        exact closure_mono hIoo_sub h1_icc
      simpa [K_t, one_smul] using h1_mem
    have hD0_eq_Au : D₀ = A_u := by
      refine Set.Subset.antisymm ?_ hAu_sub_D0
      intro w hwD0
      have hφw : φ_M w ∈ φ_M '' A_u := by
        apply hClosedSq_sub
        rw [← hImg_D0]
        exact Set.mem_image_of_mem φ_M hwD0
      rcases hφw with ⟨w', hw'Au, hEq⟩
      have hw'_star : w' ∈ M_ext.closedStar (ι_bdry u) := (hAu_sub_D0 hw'Au).1
      have hw_eq : w = w' := by
        calc w = ψ_M (φ_M w) := (hLeft_M w hwD0.1).symm
          _ = ψ_M (φ_M w') := by rw [hEq]
          _ = w' := hLeft_M w' hw'_star
      exact hw_eq ▸ hw'Au
    refine ⟨hex_bdry, ?_, ?_⟩
    · change W₁₁.closedStar (ι_M (ι_bdry u)) =
        (pbtcLiftZero '' M_ext.closedStar (ι_bdry u)) ∪ pbtcStarConeSet D₀
      rw [hD0_eq_Au]
      ext w
      constructor
      · rintro ⟨t, ht, hv_in, hwt⟩
        rcases List.mem_append.mp ht with ht_map | ht_cone
        · left
          rcases List.mem_map.mp ht_map with ⟨t_M, ht_M, rfl⟩
          rw [hMapTetFinset] at hv_in hwt
          rcases Finset.mem_image.mp hv_in with ⟨y, hy, hEq⟩
          have hu_tM : ι_bdry u ∈ zhTetFinset t_M := hInj_ιM hEq ▸ hy
          rw [← hPush_simplex hInj_ιM] at hwt
          rcases hwt with ⟨z, hz, rfl⟩
          rw [← hLift_eq_push]
          exact ⟨z, ⟨t_M, ht_M, hu_tM, hz⟩, rfl⟩
        · right
          rcases List.mem_map.mp ht_cone with ⟨f, hf, rfl⟩
          rw [hConeTetFinset, Finset.mem_insert] at hv_in
          rcases Finset.mem_image.mp (hv_in.resolve_left (Fin.castSucc_ne_last _)) with ⟨y, hy, hEq⟩
          have hu_FM : ι_bdry u ∈ F_M f := hInj_ιM hEq ▸ hy
          rcases Finset.mem_image.mp hu_FM with ⟨u', hu'_f, hEq_u⟩
          have hu_f : u ∈ pbtcTriFinset f := hInj_bdry hEq_u ▸ hu'_f
          have hne_FM : (F_M f).Nonempty := Finset.card_pos.mp (by linarith [hFM_card3 f hf])
          rw [hConeTetFinset, hConeSimplexEq (F_M f) hne_FM] at hwt
          rcases hwt with ⟨s, hs, z, hz, rfl⟩
          refine ⟨s, hs, z, ?_, rfl⟩
          simp only [A_u, Set.mem_iUnion, List.mem_toFinset, tris_u, List.mem_filter, decide_eq_true_eq]
          exact ⟨f, ⟨hf, hu_f⟩, hz⟩
      · rintro (⟨z, ⟨t_M, ht_M, hu_tM, hz⟩, rfl⟩ | ⟨s, hs, z, hzAu, rfl⟩)
        · refine ⟨pbtcMapTet ι_M t_M, List.mem_append_left _ (List.mem_map_of_mem ht_M), ?_, ?_⟩
          · rw [hMapTetFinset]; exact Finset.mem_image_of_mem ι_M hu_tM
          · rw [hLift_eq_push, hMapTetFinset, ← hPush_simplex hInj_ιM]
            exact Set.mem_image_of_mem _ hz
        · simp only [A_u, Set.mem_iUnion, List.mem_toFinset, tris_u, List.mem_filter,
            decide_eq_true_eq] at hzAu
          rcases hzAu with ⟨f, ⟨hf, hu_f⟩, hzFM⟩
          have hne_FM : (F_M f).Nonempty := Finset.card_pos.mp (by linarith [hFM_card3 f hf])
          refine ⟨coneTetOf f, List.mem_append_right _ (List.mem_map_of_mem hf), ?_, ?_⟩
          · rw [hConeTetFinset]
            exact Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem ι_M (Finset.mem_image_of_mem ι_bdry hu_f))
          · rw [hConeTetFinset, hConeSimplexEq (F_M f) hne_FM]
            exact ⟨s, hs, z, hzFM, rfl⟩
    · intro t ht hv_in
      rcases List.mem_map.mp ht with ⟨f, hf, rfl⟩
      rw [hConeTetFinset, Finset.mem_insert] at hv_in
      rcases Finset.mem_image.mp (hv_in.resolve_left (Fin.castSucc_ne_last _)) with ⟨y, hy, hEq⟩
      have hu_FM : ι_bdry u ∈ F_M f := hInj_ιM hEq ▸ hy
      rcases Finset.mem_image.mp hu_FM with ⟨u', hu'_f, hEq_u⟩
      have hu_f : u ∈ pbtcTriFinset f := hInj_bdry hEq_u ▸ hu'_f
      obtain ⟨t_M, ht_M, hu_tM, hSub_tM⟩ := hFM_in_tM f hf hu_f
      have hSub_Au : zhSimplexCarrier N (F_M f) ⊆ D₀ := by
        rw [hD0_eq_Au]
        intro z hz
        simp only [A_u, Set.mem_iUnion, List.mem_toFinset, tris_u, List.mem_filter, decide_eq_true_eq]
        exact ⟨f, ⟨hf, hu_f⟩, hz⟩
      let b₀ := ι_bdry f.1
      let b₁ := ι_bdry f.2.1
      let b₂ := ι_bdry f.2.2
      have hFM_def : F_M f = {b₀, b₁, b₂} := by
        dsimp [F_M, pbtcTriFinset, b₀, b₁, b₂]; ext x; simp
      dsimp [coneTetOf, makeConeTet]
      split_ifs
      · have hSetSwap : ({b₀, b₂, b₁} : Finset (Fin N)) = F_M f := by
          rw [hFM_def]; ext x; simp; tauto
        refine ⟨b₀, b₂, b₁, rfl, hSetSwap ▸ hFM_card3 f hf, hSetSwap ▸ hSub_Au,
          t_M, ht_M, hu_tM, hSetSwap ▸ hSub_tM⟩
      · refine ⟨b₀, b₁, b₂, rfl, hFM_def ▸ hFM_card3 f hf, hFM_def ▸ hSub_Au,
          t_M, ht_M, hu_tM, hFM_def ▸ hSub_tM⟩

  
  let Q_buf₁₁ := Q_ext.map (pbtcMapTet ι_M)
  let t₀₁₁ := pbtcMapTet ι_M t_ext
  let ψ_buf₁₁ := pbtcPushLinear ι_M ∘ ψ_ext
  let φ_buf₁₁ : (Fin W₁₁.n → ℝ) → R3 := φ_ext ∘ dropLast
  let B_buf_M := {z : Fin N → ℝ | ∃ t ∈ Q_ext, z ∈ zhSimplexCarrier N (zhTetFinset t)}
  let E_ext_M := {z : Fin N → ℝ | ∃ t ∈ M_ext.tets, t ∉ Q_ext ∧ z ∈ zhSimplexCarrier N (zhTetFinset t)}
  let B_buf₁₁ := {w : Fin W₁₁.n → ℝ | ∃ t ∈ Q_buf₁₁, w ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t)}
  let E_ext₁₁ := {w : Fin W₁₁.n → ℝ | ∃ t ∈ W₁₁.tets, t ∉ Q_buf₁₁ ∧ w ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t)}

  rcases hBuf_M with ⟨hQ_in_M, ht_in_Q, hDisj_buf_bdry, hPA_ψext, hCont_φext,
    hMaps_ψext, hMaps_φext, hLeft_bufM, hRight_bufM, hInter_bufM,
    hInj_At0, hSub_At0, hAt0_embedM⟩

  have hBbuf11_eq : B_buf₁₁ = pbtcPushLinear ι_M '' B_buf_M := by
    ext w
    constructor
    · rintro ⟨t, htQ, hwt⟩
      rcases List.mem_map.mp htQ with ⟨t_M, ht_M, rfl⟩
      rw [hMapTetFinset, ← hPush_simplex hInj_ιM] at hwt
      rcases hwt with ⟨z, hz, rfl⟩
      exact ⟨z, ⟨t_M, ht_M, hz⟩, rfl⟩
    · rintro ⟨z, ⟨t_M, ht_M, hz⟩, rfl⟩
      refine ⟨pbtcMapTet ι_M t_M, List.mem_map_of_mem ht_M, ?_⟩
      rw [hMapTetFinset, ← hPush_simplex hInj_ιM]
      exact Set.mem_image_of_mem _ hz

  have hInj_mapTet : Function.Injective (pbtcMapTet ι_M) := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ hEq
    simp only [pbtcMapTet, Prod.mk.injEq, hInj_ιM.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
    rfl

  have hBuf_W : IsPBTCValidBuffer W₁₁ Q_buf₁₁ t₀₁₁ ψ_buf₁₁ φ_buf₁₁ A_t0 := by
    refine ⟨?_, List.mem_map_of_mem ht_in_Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hInj_At0, hSub_At0, ?_⟩
    · intro t htQ
      rcases List.mem_map.mp htQ with ⟨t_M, ht_M, rfl⟩
      exact List.mem_append_left _ (List.mem_map_of_mem (hQ_in_M t_M ht_M))
    · rw [hW_bdry_empty]
      exact Set.disjoint_empty _
    · rcases hPA_ψext with ⟨hCont_e, cells, hPart, hAff⟩
      refine ⟨(pbtcPushLinear ι_M).continuous_of_finiteDimensional.comp_continuousOn hCont_e,
        cells, hPart, fun H hH => ?_⟩
      rcases hAff H hH with ⟨A, hA⟩
      exact ⟨(pbtcPushLinear ι_M).toAffineMap.comp A,
        fun x hx => congrArg (pbtcPushLinear ι_M) (hA hx)⟩
    · refine hCont_φext.comp hCont_drop.continuousOn ?_
      intro w hw
      change w ∈ B_buf₁₁ at hw
      rw [hBbuf11_eq] at hw
      rcases hw with ⟨z, hz, rfl⟩
      rwa [hDrop_push]
    · intro x hx
      change ψ_buf₁₁ x ∈ B_buf₁₁
      rw [hBbuf11_eq]
      exact Set.mem_image_of_mem _ (hMaps_ψext hx)
    · intro w hw
      change w ∈ B_buf₁₁ at hw
      rw [hBbuf11_eq] at hw
      rcases hw with ⟨z, hz, rfl⟩
      dsimp [φ_buf₁₁]
      rw [hDrop_push]
      exact hMaps_φext hz
    · intro x hx
      dsimp [φ_buf₁₁, ψ_buf₁₁]
      rw [hDrop_push]
      exact hLeft_bufM x hx
    · intro w hw
      change w ∈ B_buf₁₁ at hw
      rw [hBbuf11_eq] at hw
      rcases hw with ⟨z, hz, rfl⟩
      dsimp [φ_buf₁₁, ψ_buf₁₁]
      rw [hDrop_push, hRight_bufM z hz]
    · change B_buf₁₁ ∩ E_ext₁₁ = ψ_buf₁₁ '' (closedCube3 1 \ openCube3 1)
      have hImg_comp : ψ_buf₁₁ '' (closedCube3 1 \ openCube3 1) =
          pbtcPushLinear ι_M '' (ψ_ext '' (closedCube3 1 \ openCube3 1)) := by
        dsimp [ψ_buf₁₁]; rw [Set.image_comp]
      rw [hImg_comp, ← hInter_bufM]
      ext w
      constructor
      · rintro ⟨hwB, t, htW, htnQ, hwt⟩
        rw [hBbuf11_eq] at hwB
        rcases hwB with ⟨z, hzB, rfl⟩
        rcases List.mem_append.mp htW with ht_map | ht_cone
        · rcases List.mem_map.mp ht_map with ⟨t_M, ht_M, rfl⟩
          have htnQM : t_M ∉ Q_ext := fun h => htnQ (List.mem_map_of_mem h)
          rw [hMapTetFinset, ← hPush_simplex hInj_ιM] at hwt
          rcases hwt with ⟨z', hz', hEq⟩
          have hzz' : z = z' := by
            calc z = dropLast (pbtcPushLinear ι_M z) := (hDrop_push z).symm
              _ = dropLast (pbtcPushLinear ι_M z') := by rw [hEq]
              _ = z' := hDrop_push z'
          subst hzz'
          exact ⟨z, ⟨hzB, t_M, ht_M, htnQM, hz'⟩, rfl⟩
        · exfalso
          rcases List.mem_map.mp ht_cone with ⟨f, hf, rfl⟩
          have hne_FM : (F_M f).Nonempty := Finset.card_pos.mp (by linarith [hFM_card3 f hf])
          rw [hConeTetFinset, hConeSimplexEq (F_M f) hne_FM] at hwt
          rcases hwt with ⟨s, _, z_b, hzb_FM, hEq⟩
          have h0 : (pbtcPushLinear ι_M z) v_apex = 0 :=
            hPush_out ι_M z v_apex (fun ⟨k, hk⟩ => Fin.castSucc_ne_last k hk)
          have hs1 : s = 1 := by
            have hv_eq := congrFun hEq v_apex
            rw [h0, hLift_eq_push] at hv_eq
            dsimp [v_apex, ι_M] at hv_eq
            have hout : Fin.last N ∉ Set.range (Fin.castSucc : Fin N → Fin (N + 1)) :=
              fun ⟨k, hk⟩ => Fin.castSucc_ne_last k hk
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
              hPush_out Fin.castSucc _ _ hout, mul_zero, add_zero] at hv_eq
            linarith
          subst hs1
          rw [sub_self, zero_smul, zero_add, one_smul, hLift_eq_push] at hEq
          have hzzb : z = z_b := by
            calc z = dropLast (pbtcPushLinear ι_M z) := (hDrop_push z).symm
              _ = dropLast (pbtcPushLinear ι_M z_b) := by rw [hEq]
              _ = z_b := hDrop_push z_b
          subst hzzb
          exact Set.disjoint_left.mp hDisj_buf_bdry hzB ⟨F_M f, hFM_isBdry f hf, hzb_FM⟩
      · rintro ⟨z, ⟨hzB, t_M, ht_M, htnQM, hzE⟩, rfl⟩
        refine ⟨?_, pbtcMapTet ι_M t_M,
          List.mem_append_left _ (List.mem_map_of_mem ht_M), ?_, ?_⟩
        · rw [hBbuf11_eq]; exact Set.mem_image_of_mem _ hzB
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨t', ht', hEq⟩
          exact htnQM (hInj_mapTet hEq ▸ ht')
        · rw [hMapTetFinset, ← hPush_simplex hInj_ιM]
          exact Set.mem_image_of_mem _ hzE
    · intro u hu
      dsimp [ψ_buf₁₁, t₀₁₁]
      rw [hAt0_embedM u hu, hPush_stdEmbed]

  exact ⟨tets_cone, ψ_cap, φ_cap, φ_buf₁₁,
    hW_ne, hW_nodup, hW_card4, hW_vert, hW_face2, hW_orient, hW_bdry_empty,
    ⟨φ_cap, ψ_cap,
      by rwa [hStarApex_eq_Ccap],
      hPA_ψcap,
      hApex_tetPA,
      by rwa [hStarApex_eq_Ccap],
      fun x hx => by rw [hStarApex_eq_Ccap]; exact Set.mem_image_of_mem _ hx,
      fun w hw => by rw [hStarApex_eq_Ccap] at hw; exact hRight_cap w hw,
      hLeft_cap,
      hφ_apex_zero,
      hφ_apex_link⟩,
    hChart_int, hBdry_star, hBuf_W,
    hCont_ψcap, hCont_φcap, hMaps_φcap, hLeft_cap, hRight_cap,
    hψcap_bdry, hCarr_W, hInter_W, hBdryCap_eq⟩


theorem pbtc_half_cube_to_pyr_pl_bijection : (∀ (R : ℝ), 0 < R → ∀ (planes : List (R3 × ℝ)),
      ∃ cells : List PolyCell3,
        IsPolyCellPartition (closedCube3 R) cells ∧
        ∀ H ∈ cells, ∀ p ∈ planes,
          (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x)) →
    Continuous pbtcHCP_HalfCubeToPyr ∧
    Continuous pbtcHCP_PyrToHalfCube ∧
    Set.MapsTo pbtcHCP_HalfCubeToPyr pbtcHCP_HalfCubeMinusSet pbtcHCP_PyrMinusSet ∧
    Set.MapsTo pbtcHCP_PyrToHalfCube pbtcHCP_PyrMinusSet pbtcHCP_HalfCubeMinusSet ∧
    (∀ x ∈ pbtcHCP_HalfCubeMinusSet, pbtcHCP_PyrToHalfCube (pbtcHCP_HalfCubeToPyr x) = x) ∧
    (∀ y ∈ pbtcHCP_PyrMinusSet, pbtcHCP_HalfCubeToPyr (pbtcHCP_PyrToHalfCube y) = y) ∧
    (∀ x : R3, x 2 = 0 → pbtcHCP_HalfCubeToPyr x = x ∧ pbtcHCP_PyrToHalfCube x = x) ∧
    pbtcHCP_HalfCubeToPyr (BraidClosure.mkR3 0 0 (-1)) = BraidClosure.mkR3 0 0 (-1) ∧
    pbtcHCP_PyrToHalfCube (BraidClosure.mkR3 0 0 (-1)) = BraidClosure.mkR3 0 0 (-1) ∧
    (∀ x : R3, x 2 < 0 → (pbtcHCP_HalfCubeToPyr x) 2 < 0) ∧
    (∀ x ∈ openCube3 1, x 2 ≤ 0 → -1 < (pbtcHCP_HalfCubeToPyr x) 2) ∧
    (∀ x ∈ pbtcHCP_HalfCubeMinusSet,
      x ∈ closedCube3 1 \ openCube3 1 ↔
        max (|(pbtcHCP_HalfCubeToPyr x) 0|) (|(pbtcHCP_HalfCubeToPyr x) 1|) =
          1 + (pbtcHCP_HalfCubeToPyr x) 2) ∧
    IsPiecewiseAffineMapOn pbtcHCP_PyrMinusSet pbtcHCP_PyrToHalfCube ∧
    ∃ (planes_pyr : List (R3 × ℝ)) (lin_pyr : List (R3 →ₗ[ℝ] R3)),
      ∀ C : Set R3, C ⊆ pbtcHCP_HalfCubeMinusSet →
        (∀ p ∈ planes_pyr, (∀ x ∈ C, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ C, p.2 ≤ inner ℝ p.1 x)) →
        ∃ L ∈ lin_pyr, ∀ x ∈ C, pbtcHCP_HalfCubeToPyr x = L x :=
by
  classical
  intro hArr
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hInnerMkR3 : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  let e_vec : Fin 3 → R3 := fun i =>
    if i.val = 0 then BraidClosure.mkR3 1 0 0
    else if i.val = 1 then BraidClosure.mkR3 0 1 0
    else BraidClosure.mkR3 0 0 1
  have hInnerE : ∀ (i : Fin 3) (x : R3), inner ℝ (e_vec i) x = x i := by
    intro i x
    fin_cases i <;> dsimp [e_vec] <;> rw [hInnerMkR3] <;> ring
  let mkLin3 (a b c : R3) : R3 →ₗ[ℝ] R3 :=
    { toFun := fun x => BraidClosure.mkR3 (inner ℝ a x) (inner ℝ b x) (inner ℝ c x)
      map_add' := fun x y => by
        ext i; fin_cases i <;> dsimp [BraidClosure.mkR3] <;> rw [inner_add_right]
      map_smul' := fun r x => by
        ext i; fin_cases i <;> dsimp [BraidClosure.mkR3] <;> rw [real_inner_smul_right] }
  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i
      have hi := hle i
      have h0 : 0 ≤ |u i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nn : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  let SignDef0 : List R3 → Set R3 → Prop := fun normals S =>
    ∀ n ∈ normals, (∀ x ∈ S, inner ℝ n x ≤ 0) ∨ (∀ x ∈ S, 0 ≤ inner ℝ n x)
  have hSD_left : ∀ {L₁ L₂ : List R3} {S : Set R3}, SignDef0 (L₁ ++ L₂) S → SignDef0 L₁ S :=
    fun h n hn => h n (List.mem_append_left _ hn)
  have hSD_right : ∀ {L₁ L₂ : List R3} {S : Set R3}, SignDef0 (L₁ ++ L₂) S → SignDef0 L₂ S :=
    fun h n hn => h n (List.mem_append_right _ hn)
  let HasSplitLin : (R3 → ℝ) → Prop := fun f =>
    Continuous f ∧
    ∃ (normals : List R3) (forms : List R3),
      ∀ S : Set R3, SignDef0 normals S →
        ∃ w ∈ forms, ∀ x ∈ S, f x = inner ℝ w x
  have hSL_congr : ∀ {f g : R3 → ℝ}, HasSplitLin f → (∀ x, g x = f x) → HasSplitLin g := by
    rintro f g ⟨hCf, nf, wf, hSpec⟩ hEq
    refine ⟨hCf.congr (fun x => (hEq x).symm), nf, wf, fun S hS => ?_⟩
    obtain ⟨w, hw, hwEq⟩ := hSpec S hS
    exact ⟨w, hw, fun x hx => (hEq x).trans (hwEq x hx)⟩
  have hSL_coord : ∀ i : Fin 3, HasSplitLin (fun x : R3 => x i) := by
    intro i
    refine ⟨PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i, [], [e_vec i], fun S _ => ?_⟩
    exact ⟨e_vec i, List.mem_singleton_self _, fun x _ => (hInnerE i x).symm⟩
  have hSL_smul : ∀ (a : ℝ) {f : R3 → ℝ}, HasSplitLin f → HasSplitLin (fun x => a * f x) := by
    rintro a f ⟨hCf, nf, wf, hf⟩
    refine ⟨continuous_const.mul hCf, nf, wf.map (fun w => a • w), fun S hS => ?_⟩
    obtain ⟨w, hw, hwEq⟩ := hf S hS
    refine ⟨a • w, List.mem_map_of_mem hw, fun x hx => ?_⟩
    dsimp only
    rw [hwEq x hx, real_inner_smul_left]
  have hSL_neg : ∀ {f : R3 → ℝ}, HasSplitLin f → HasSplitLin (fun x => -f x) :=
    fun hf => hSL_congr (hSL_smul (-1) hf) (fun x => by ring)
  have hSL_div2 : ∀ {f : R3 → ℝ}, HasSplitLin f → HasSplitLin (fun x => f x / 2) :=
    fun hf => hSL_congr (hSL_smul (1 / 2) hf) (fun x => by ring)
  have hSL_add : ∀ {f g : R3 → ℝ}, HasSplitLin f → HasSplitLin g →
      HasSplitLin (fun x => f x + g x) := by
    rintro f g ⟨hCf, nf, wf, hf⟩ ⟨hCg, ng, wg, hg⟩
    refine ⟨hCf.add hCg, nf ++ ng, wf.flatMap (fun u => wg.map (fun v => u + v)), fun S hS => ?_⟩
    obtain ⟨u, hu, huEq⟩ := hf S (hSD_left hS)
    obtain ⟨v, hv, hvEq⟩ := hg S (hSD_right hS)
    refine ⟨u + v, List.mem_flatMap.mpr ⟨u, hu, List.mem_map_of_mem hv⟩, fun x hx => ?_⟩
    dsimp only
    rw [huEq x hx, hvEq x hx, inner_add_left]
  have hSL_sub : ∀ {f g : R3 → ℝ}, HasSplitLin f → HasSplitLin g →
      HasSplitLin (fun x => f x - g x) :=
    fun hf hg => hSL_congr (hSL_add hf (hSL_neg hg)) (fun x => by ring)
  have hSL_max : ∀ {f g : R3 → ℝ}, HasSplitLin f → HasSplitLin g →
      HasSplitLin (fun x => max (f x) (g x)) := by
    rintro f g ⟨hCf, nf, wf, hf⟩ ⟨hCg, ng, wg, hg⟩
    let cross : List R3 := wf.flatMap (fun u => wg.map (fun v => u - v))
    refine ⟨hCf.max hCg, (nf ++ ng) ++ cross, wf ++ wg, fun S hS => ?_⟩
    obtain ⟨u, hu, huEq⟩ := hf S (hSD_left (hSD_left hS))
    obtain ⟨v, hv, hvEq⟩ := hg S (hSD_right (hSD_left hS))
    have huv : u - v ∈ cross := List.mem_flatMap.mpr ⟨u, hu, List.mem_map_of_mem hv⟩
    rcases hSD_right hS (u - v) huv with hle | hge
    · refine ⟨v, List.mem_append_right _ hv, fun x hx => ?_⟩
      dsimp only
      have hsub := hle x hx
      rw [inner_sub_left, ← huEq x hx, ← hvEq x hx] at hsub
      rw [max_eq_right (by linarith), hvEq x hx]
    · refine ⟨u, List.mem_append_left _ hu, fun x hx => ?_⟩
      dsimp only
      have hsub := hge x hx
      rw [inner_sub_left, ← huEq x hx, ← hvEq x hx] at hsub
      rw [max_eq_left (by linarith), huEq x hx]
  have hSL_min : ∀ {f g : R3 → ℝ}, HasSplitLin f → HasSplitLin g →
      HasSplitLin (fun x => min (f x) (g x)) := by
    intro f g hf hg
    refine hSL_congr (hSL_neg (hSL_max (hSL_neg hf) (hSL_neg hg))) (fun x => ?_)
    rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have hSL_abs : ∀ {f : R3 → ℝ}, HasSplitLin f → HasSplitLin (fun x => |f x|) :=
    fun hf => hSL_congr (hSL_max hf (hSL_neg hf)) (fun _ => abs_eq_max_neg)
  have hSL_theta : ∀ {u t : R3 → ℝ}, HasSplitLin u → HasSplitLin t →
      HasSplitLin (fun x => pbtcHCP_Theta (u x) (t x)) :=
    fun hu ht => hSL_min (hSL_add hu (hSL_div2 ht)) (hSL_max (hSL_div2 hu) (hSL_sub hu (hSL_div2 ht)))
  have hSL_thetaInv : ∀ {v t : R3 → ℝ}, HasSplitLin v → HasSplitLin t →
      HasSplitLin (fun x => pbtcHCP_ThetaInv (v x) (t x)) :=
    fun hv ht => hSL_max (hSL_sub hv (hSL_div2 ht))
      (hSL_min (hSL_smul 2 hv) (hSL_add hv (hSL_div2 ht)))

  let f₀ : R3 → ℝ := fun x => pbtcHCP_Theta (x 0) (-x 2)
  let f₁ : R3 → ℝ := fun x => pbtcHCP_Theta (x 1) (-x 2)
  let f₂ : R3 → ℝ := fun x => min (x 2 / 2) (x 2 + max (|x 0|) (|x 1|) / 2)
  have hf₀ : HasSplitLin f₀ := hSL_theta (hSL_coord 0) (hSL_neg (hSL_coord 2))
  have hf₁ : HasSplitLin f₁ := hSL_theta (hSL_coord 1) (hSL_neg (hSL_coord 2))
  have hf₂ : HasSplitLin f₂ :=
    hSL_min (hSL_div2 (hSL_coord 2))
      (hSL_add (hSL_coord 2) (hSL_div2 (hSL_max (hSL_abs (hSL_coord 0)) (hSL_abs (hSL_coord 1)))))

  let mp_fn : R3 → ℝ := fun y => max (|y 0|) (|y 1|)
  let tinv_fn : R3 → ℝ := fun y => min (-2 * y 2) (mp_fn y - y 2)
  let g₀ : R3 → ℝ := fun y => pbtcHCP_ThetaInv (y 0) (tinv_fn y)
  let g₁ : R3 → ℝ := fun y => pbtcHCP_ThetaInv (y 1) (tinv_fn y)
  let g₂ : R3 → ℝ := fun y => -tinv_fn y
  have hmp_sl : HasSplitLin mp_fn := hSL_max (hSL_abs (hSL_coord 0)) (hSL_abs (hSL_coord 1))
  have htinv_sl : HasSplitLin tinv_fn :=
    hSL_min (hSL_smul (-2) (hSL_coord 2)) (hSL_sub hmp_sl (hSL_coord 2))
  have hg₀ : HasSplitLin g₀ := hSL_thetaInv (hSL_coord 0) htinv_sl
  have hg₁ : HasSplitLin g₁ := hSL_thetaInv (hSL_coord 1) htinv_sl
  have hg₂ : HasSplitLin g₂ := hSL_neg htinv_sl

  have hCont_fwd : Continuous pbtcHCP_HalfCubeToPyr := by
    change Continuous (fun x : R3 => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x))
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> [exact hf₀.1; exact hf₁.1; exact hf₂.1]
  have hCont_inv : Continuous pbtcHCP_PyrToHalfCube := by
    change Continuous (fun y : R3 => BraidClosure.mkR3 (g₀ y) (g₁ y) (g₂ y))
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> [exact hg₀.1; exact hg₁.1; exact hg₂.1]

  have hConj14 : ∃ (planes_pyr : List (R3 × ℝ)) (lin_pyr : List (R3 →ₗ[ℝ] R3)),
      ∀ C : Set R3, C ⊆ pbtcHCP_HalfCubeMinusSet →
        (∀ p ∈ planes_pyr, (∀ x ∈ C, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ C, p.2 ≤ inner ℝ p.1 x)) →
        ∃ L ∈ lin_pyr, ∀ x ∈ C, pbtcHCP_HalfCubeToPyr x = L x := by
    obtain ⟨nf₀, wf₀, hwf₀⟩ := hf₀.2
    obtain ⟨nf₁, wf₁, hwf₁⟩ := hf₁.2
    obtain ⟨nf₂, wf₂, hwf₂⟩ := hf₂.2
    let planes_pyr : List (R3 × ℝ) := ((nf₀ ++ nf₁) ++ nf₂).map (fun n => (n, (0 : ℝ)))
    let lin_pyr : List (R3 →ₗ[ℝ] R3) :=
      wf₀.flatMap (fun a => wf₁.flatMap (fun b => wf₂.map (fun c => mkLin3 a b c)))
    refine ⟨planes_pyr, lin_pyr, fun C _ hC => ?_⟩
    have hSD_all : SignDef0 ((nf₀ ++ nf₁) ++ nf₂) C := by
      intro n hn
      exact hC (n, 0) (List.mem_map_of_mem hn)
    obtain ⟨a, ha, haEq⟩ := hwf₀ C (hSD_left (hSD_left hSD_all))
    obtain ⟨b, hb, hbEq⟩ := hwf₁ C (hSD_right (hSD_left hSD_all))
    obtain ⟨c, hc, hcEq⟩ := hwf₂ C (hSD_right hSD_all)
    refine ⟨mkLin3 a b c,
      List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb, List.mem_map_of_mem hc⟩⟩,
      fun x hx => ?_⟩
    ext i
    fin_cases i
    · change f₀ x = inner ℝ a x; exact haEq x hx
    · change f₁ x = inner ℝ b x; exact hbEq x hx
    · change f₂ x = inner ℝ c x; exact hcEq x hx

  have hConj13 : IsPiecewiseAffineMapOn pbtcHCP_PyrMinusSet pbtcHCP_PyrToHalfCube := by
    obtain ⟨ng₀, wg₀, hwg₀⟩ := hg₀.2
    obtain ⟨ng₁, wg₁, hwg₁⟩ := hg₁.2
    obtain ⟨ng₂, wg₂, hwg₂⟩ := hg₂.2
    let planes_inv : List (R3 × ℝ) := ((ng₀ ++ ng₁) ++ ng₂).map (fun n => (n, (0 : ℝ)))
    let planes_Pbdry : List (R3 × ℝ) :=
      [(BraidClosure.mkR3 0 0 (-1), 1),
       (BraidClosure.mkR3 0 0 1, 0),
       (BraidClosure.mkR3 1 0 (-1), 1),
       (BraidClosure.mkR3 (-1) 0 (-1), 1),
       (BraidClosure.mkR3 0 1 (-1), 1),
       (BraidClosure.mkR3 0 (-1) (-1), 1)]
    have hPyrEqCell : polyCellSet planes_Pbdry = pbtcHCP_PyrMinusSet := by
      ext y
      simp only [polyCellSet, planes_Pbdry, pbtcHCP_PyrMinusSet, Set.mem_ofPred_eq,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hInnerMkR3]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        refine ⟨by linarith, by linarith, max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
          (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
      · rintro ⟨hy1, hy2, hmax⟩
        rcases abs_le.mp (le_trans (le_max_left _ _) hmax) with ⟨h0a, h0b⟩
        rcases abs_le.mp (le_trans (le_max_right _ _) hmax) with ⟨h1a, h1b⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hPyrSubCube : pbtcHCP_PyrMinusSet ⊆ closedCube3 1 := by
      rintro y ⟨hy1, hy2, hmax⟩ i
      have h0 : |y 0| ≤ 1 := by linarith [le_trans (le_max_left _ _) hmax]
      have h1 : |y 1| ≤ 1 := by linarith [le_trans (le_max_right _ _) hmax]
      have h2 : |y 2| ≤ 1 := abs_le.mpr ⟨hy1, by linarith⟩
      fin_cases i <;> [exact h0; exact h1; exact h2]
    have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      induction H with
      | nil =>
        have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [hEq]; exact isClosed_univ
      | cons p ps ih =>
        have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
          ext x; simp [polyCellSet]
        rw [hEq]
        exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
    have hClosedUnion : ∀ L : List PolyCell3, IsClosed {y : R3 | ∃ H ∈ L, y ∈ polyCellSet H} := by
      intro L
      induction L with
      | nil =>
        have hEq : {y : R3 | ∃ H ∈ ([] : List PolyCell3), y ∈ polyCellSet H} = ∅ := by
          ext y; simp
        rw [hEq]; exact isClosed_empty
      | cons H Hs ih =>
        have hEq : {y : R3 | ∃ H' ∈ H :: Hs, y ∈ polyCellSet H'} =
            polyCellSet H ∪ {y : R3 | ∃ H' ∈ Hs, y ∈ polyCellSet H'} := by
          ext y; simp
        rw [hEq]; exact (hClosedCell H).union ih
    obtain ⟨cells_all, hPart_all, hSign_all⟩ := hArr 1 zero_lt_one (planes_Pbdry ++ planes_inv)
    let predP : PolyCell3 → Bool :=
      fun H => @decide (polyCellSet H ⊆ pbtcHCP_PyrMinusSet) (Classical.propDecidable _)
    let cells_P : List PolyCell3 := cells_all.filter predP
    have hPair_all : List.Pairwise
        (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) cells_all := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      exact hPart_all.2.1 ⟨i, hi⟩ ⟨j, hj⟩ (fun hEq => Nat.ne_of_lt hij (congrArg Fin.val hEq))
    have hPair_P : List.Pairwise
        (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) cells_P :=
      hPair_all.filter predP
    have hDisj_P : ∀ i j : Fin cells_P.length, i ≠ j →
        Disjoint (interior (polyCellSet cells_P[i])) (interior (polyCellSet cells_P[j])) := by
      intro i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hPair_P i.val j.val i.isLt j.isLt hlt
      · exact (List.pairwise_iff_getElem.mp hPair_P j.val i.val j.isLt i.isLt hgt).symm
    let S_union : Set R3 := {y : R3 | ∃ H ∈ cells_P, y ∈ polyCellSet H}
    have hClosed_S : IsClosed S_union := hClosedUnion cells_P
    have hStrict_in_S : ∀ z : R3,
        -1 < z 2 ∧ z 2 < 0 ∧ max (|z 0|) (|z 1|) < 1 + z 2 → z ∈ S_union := by
      rintro z ⟨hz1, hz2, hzmax⟩
      have hz_pyr : z ∈ pbtcHCP_PyrMinusSet := ⟨le_of_lt hz1, le_of_lt hz2, le_of_lt hzmax⟩
      have hz_cube : z ∈ closedCube3 1 := hPyrSubCube hz_pyr
      rw [hPart_all.2.2] at hz_cube
      rcases hz_cube with ⟨H, hH_all, hzH⟩
      have hSubH : polyCellSet H ⊆ pbtcHCP_PyrMinusSet := by
        rw [← hPyrEqCell]
        intro w hw p hp
        have hp_lt : inner ℝ p.1 z < p.2 := by
          rcases abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hzmax) with ⟨hz0a, hz0b⟩
          rcases abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hzmax) with ⟨hz1a, hz1b⟩
          simp only [planes_Pbdry, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
            rw [hInnerMkR3] <;> linarith
        rcases hSign_all H hH_all p (List.mem_append_left _ hp) with hle | hge
        · exact hle w hw
        · linarith [hge z hzH]
      refine ⟨H, List.mem_filter.mpr ⟨hH_all, ?_⟩, hzH⟩
      simpa only [predP, decide_eq_true_eq] using hSubH
    have hUnion_eq : pbtcHCP_PyrMinusSet = S_union := by
      ext y
      constructor
      · intro hy
        rw [← hClosed_S.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        let y_c : R3 := BraidClosure.mkR3 0 0 (-1 / 2)
        have hNorm_diff : ‖y - y_c‖ ≤ 4 := by
          have h4 : (4 : ℝ) = 2 * 2 := by norm_num
          rw [h4]
          refine hNorm_le_two_sup (y - y_c) 2 (by norm_num) (fun i => ?_)
          have hy_i : |y i| ≤ 1 := hPyrSubCube hy i
          have hyc_i : |y_c i| ≤ 1 := by
            fin_cases i
            · change |(0 : ℝ)| ≤ 1; norm_num
            · change |(0 : ℝ)| ≤ 1; norm_num
            · change |(-1 / 2 : ℝ)| ≤ 1; norm_num
          calc |(y - y_c) i| = |y i - y_c i| := rfl
            _ ≤ |y i| + |y_c i| := abs_sub _ _
            _ ≤ 2 := by linarith
        let θ : ℝ := min (1 / 2) (ε / 5)
        have hθ_pos : 0 < θ := lt_min (by norm_num) (by linarith)
        have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
        have hθ_le_eps : θ ≤ ε / 5 := min_le_right _ _
        have h1θ_pos : 0 < 1 - θ := by linarith
        let z : R3 := (1 - θ) • y + θ • y_c
        have hz_S : z ∈ S_union := by
          apply hStrict_in_S z
          rcases hy with ⟨hy1, hy2, hymax⟩
          have hz2_eq : z 2 = (1 - θ) * y 2 + θ * (-1 / 2) := by
            change (1 - θ) * y 2 + θ * y_c 2 = _
            rw [hMk2]
          have hz0_eq : z 0 = (1 - θ) * y 0 := by
            change (1 - θ) * y 0 + θ * y_c 0 = _
            rw [hMk0]; ring
          have hz1_eq : z 1 = (1 - θ) * y 1 := by
            change (1 - θ) * y 1 + θ * y_c 1 = _
            rw [hMk1]; ring
          have hy0_le : |y 0| ≤ 1 + y 2 := le_trans (le_max_left _ _) hymax
          have hy1_le : |y 1| ≤ 1 + y 2 := le_trans (le_max_right _ _) hymax
          have hz0_lt : |z 0| < 1 + z 2 := by
            rw [hz0_eq, hz2_eq, abs_mul, abs_of_pos h1θ_pos]
            nlinarith
          have hz1_lt : |z 1| < 1 + z 2 := by
            rw [hz1_eq, hz2_eq, abs_mul, abs_of_pos h1θ_pos]
            nlinarith
          exact ⟨by rw [hz2_eq]; nlinarith, by rw [hz2_eq]; nlinarith, max_lt hz0_lt hz1_lt⟩
        refine ⟨z, hz_S, ?_⟩
        have hdiff_eq : y - z = θ • (y - y_c) := by
          ext i
          change y i - ((1 - θ) * y i + θ * y_c i) = θ * (y i - y_c i)
          ring
        rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
        nlinarith [norm_nonneg (y - y_c)]
      · rintro ⟨H, hHP, hyH⟩
        have hSub : polyCellSet H ⊆ pbtcHCP_PyrMinusSet := by
          simpa only [predP, decide_eq_true_eq] using (List.mem_filter.mp hHP).2
        exact hSub hyH
    refine ⟨hCont_inv.continuousOn, cells_P,
      ⟨fun H hHP => hPart_all.1 H (List.mem_filter.mp hHP).1, hDisj_P, hUnion_eq⟩,
      fun H hHP => ?_⟩
    have hH_all : H ∈ cells_all := (List.mem_filter.mp hHP).1
    have hSD_H : SignDef0 ((ng₀ ++ ng₁) ++ ng₂) (polyCellSet H) := by
      intro n hn
      exact hSign_all H hH_all (n, 0) (List.mem_append_right _ (List.mem_map_of_mem hn))
    obtain ⟨a, _, haEq⟩ := hwg₀ (polyCellSet H) (hSD_left (hSD_left hSD_H))
    obtain ⟨b, _, hbEq⟩ := hwg₁ (polyCellSet H) (hSD_right (hSD_left hSD_H))
    obtain ⟨c, _, hcEq⟩ := hwg₂ (polyCellSet H) (hSD_right hSD_H)
    refine ⟨(mkLin3 a b c).toAffineMap, fun y hyH => ?_⟩
    ext i
    fin_cases i
    · change g₀ y = inner ℝ a y; exact haEq y hyH
    · change g₁ y = inner ℝ b y; exact hbEq y hyH
    · change g₂ y = inner ℝ c y; exact hcEq y hyH

  have hTheta_lo : ∀ u t : ℝ, 0 ≤ t → u ≤ -t → pbtcHCP_Theta u t = u + t / 2 := by
    intro u t ht hu
    dsimp [pbtcHCP_Theta]
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  have hTheta_mid : ∀ u t : ℝ, -t ≤ u → u ≤ t → pbtcHCP_Theta u t = u / 2 := by
    intro u t hlo hhi
    dsimp [pbtcHCP_Theta]
    rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  have hTheta_hi : ∀ u t : ℝ, 0 ≤ t → t ≤ u → pbtcHCP_Theta u t = u - t / 2 := by
    intro u t ht hu
    dsimp [pbtcHCP_Theta]
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]

  have hThetaInv_lo : ∀ v t : ℝ, 0 ≤ t → v ≤ -t / 2 → pbtcHCP_ThetaInv v t = v - t / 2 := by
    intro v t ht hv
    dsimp [pbtcHCP_ThetaInv]
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  have hThetaInv_mid : ∀ v t : ℝ, -t / 2 ≤ v → v ≤ t / 2 → pbtcHCP_ThetaInv v t = 2 * v := by
    intro v t hlo hhi
    dsimp [pbtcHCP_ThetaInv]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have hThetaInv_hi : ∀ v t : ℝ, 0 ≤ t → t / 2 ≤ v → pbtcHCP_ThetaInv v t = v + t / 2 := by
    intro v t ht hv
    dsimp [pbtcHCP_ThetaInv]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

  have hTheta_left : ∀ u t : ℝ, 0 ≤ t → pbtcHCP_ThetaInv (pbtcHCP_Theta u t) t = u := by
    intro u t ht
    rcases le_total u (-t) with h1 | h1
    · rw [hTheta_lo u t ht h1, hThetaInv_lo _ t ht (by linarith)]; ring
    · rcases le_total u t with h2 | h2
      · rw [hTheta_mid u t h1 h2, hThetaInv_mid _ t (by linarith) (by linarith)]; ring
      · rw [hTheta_hi u t ht h2, hThetaInv_hi _ t ht (by linarith)]; ring

  have hTheta_right : ∀ v t : ℝ, 0 ≤ t → pbtcHCP_Theta (pbtcHCP_ThetaInv v t) t = v := by
    intro v t ht
    rcases le_total v (-t / 2) with h1 | h1
    · rw [hThetaInv_lo v t ht h1, hTheta_lo _ t ht (by linarith)]; ring
    · rcases le_total v (t / 2) with h2 | h2
      · rw [hThetaInv_mid v t h1 h2, hTheta_mid _ t (by linarith) (by linarith)]; ring
      · rw [hThetaInv_hi v t ht h2, hTheta_hi _ t ht (by linarith)]; ring

  have hAbs_theta : ∀ u t : ℝ, 0 ≤ t → |pbtcHCP_Theta u t| = max (|u| / 2) (|u| - t / 2) := by
    intro u t ht
    rcases le_total u (-t) with h1 | h1
    · rw [hTheta_lo u t ht h1, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
        max_eq_right (by linarith)]
      ring
    · rcases le_total u t with h2 | h2
      · have habs_u : |u| ≤ t := abs_le.mpr ⟨h1, h2⟩
        rw [hTheta_mid u t h1 h2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          max_eq_left (by linarith)]
      · rw [hTheta_hi u t ht h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          max_eq_right (by linarith)]

  have hAbs_thetaInv : ∀ v t : ℝ, 0 ≤ t →
      |pbtcHCP_ThetaInv v t| = min (2 * |v|) (|v| + t / 2) := by
    intro v t ht
    rcases le_total v (-t / 2) with h1 | h1
    · rw [hThetaInv_lo v t ht h1, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
        min_eq_right (by linarith)]
      ring
    · rcases le_total v (t / 2) with h2 | h2
      · have habs_v : |v| ≤ t / 2 := abs_le.mpr ⟨by linarith, h2⟩
        rw [hThetaInv_mid v t h1 h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          min_eq_left (by linarith)]
      · rw [hThetaInv_hi v t ht h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          min_eq_right (by linarith)]

  have hTheta_zero : ∀ u : ℝ, pbtcHCP_Theta u 0 = u := by
    intro u
    rcases le_total u 0 with h | h
    · simpa using hTheta_lo u 0 le_rfl (by linarith)
    · simpa using hTheta_hi u 0 le_rfl h

  have hThetaInv_zero : ∀ v : ℝ, pbtcHCP_ThetaInv v 0 = v := by
    intro v
    rcases le_total v 0 with h | h
    · simpa using hThetaInv_lo v 0 le_rfl (by linarith)
    · simpa using hThetaInv_hi v 0 le_rfl (by linarith)

  have hMaxDistFwd : ∀ a b t : ℝ,
      max (max (a / 2) (a - t / 2)) (max (b / 2) (b - t / 2)) =
        max (max a b / 2) (max a b - t / 2) := by
    intro a b t
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (max_le_max (by linarith) (by linarith))]
    · rw [max_eq_left h, max_eq_left (max_le_max (by linarith) (by linarith))]

  have hMaxDistInv : ∀ a b t : ℝ,
      max (min (2 * a) (a + t / 2)) (min (2 * b) (b + t / 2)) =
        min (2 * max a b) (max a b + t / 2) := by
    intro a b t
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (min_le_min (by linarith) (by linarith))]
    · rw [max_eq_left h, max_eq_left (min_le_min (by linarith) (by linarith))]

  have hFwd_half : ∀ x : R3, x 2 ≤ 0 →
      max (|(pbtcHCP_HalfCubeToPyr x) 0|) (|(pbtcHCP_HalfCubeToPyr x) 1|) -
          (pbtcHCP_HalfCubeToPyr x) 2 =
        max (max (|x 0|) (|x 1|)) (|x 2|) ∧
      pbtcHCP_PyrToHalfCube (pbtcHCP_HalfCubeToPyr x) = x := by
    intro x hx2
    set t : ℝ := -x 2
    have ht : 0 ≤ t := by dsimp [t]; linarith
    have hx2_abs : |x 2| = t := by dsimp [t]; exact abs_of_nonpos hx2
    set m : ℝ := max (|x 0|) (|x 1|)
    set y : R3 := pbtcHCP_HalfCubeToPyr x
    have hy0 : y 0 = pbtcHCP_Theta (x 0) t := rfl
    have hy1 : y 1 = pbtcHCP_Theta (x 1) t := rfl
    have hy2 : y 2 = min (x 2 / 2) (x 2 + m / 2) := rfl
    have hmp : max (|y 0|) (|y 1|) = max (m / 2) (m - t / 2) := by
      rw [hy0, hy1, hAbs_theta (x 0) t ht, hAbs_theta (x 1) t ht, hMaxDistFwd]
    have hNorm_and_t : max (|y 0|) (|y 1|) - y 2 = max m t ∧
        min (-2 * y 2) (max (|y 0|) (|y 1|) - y 2) = t := by
      rw [hmp, hy2]
      have hx2_t : x 2 = -t := by dsimp [t]; ring
      rw [hx2_t]
      rcases le_total t m with htm | hmt
      · rw [max_eq_right (by linarith), min_eq_left (by linarith), max_eq_left htm]
        refine ⟨by ring, ?_⟩
        rw [min_eq_left (by linarith)]
        ring
      · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_right hmt]
        refine ⟨by ring, ?_⟩
        rw [min_eq_right (by linarith)]
        ring
    refine ⟨?_, ?_⟩
    · rw [hx2_abs]; exact hNorm_and_t.1
    · ext i
      fin_cases i
      · change pbtcHCP_ThetaInv (y 0) (min (-2 * y 2) (max (|y 0|) (|y 1|) - y 2)) = x 0
        rw [hNorm_and_t.2, hy0, hTheta_left (x 0) t ht]
      · change pbtcHCP_ThetaInv (y 1) (min (-2 * y 2) (max (|y 0|) (|y 1|) - y 2)) = x 1
        rw [hNorm_and_t.2, hy1, hTheta_left (x 1) t ht]
      · change -(min (-2 * y 2) (max (|y 0|) (|y 1|) - y 2)) = x 2
        rw [hNorm_and_t.2]; dsimp [t]; ring

  have hRight_half : ∀ y : R3, y 2 ≤ 0 →
      pbtcHCP_HalfCubeToPyr (pbtcHCP_PyrToHalfCube y) = y := by
    intro y hy2
    set mp : ℝ := max (|y 0|) (|y 1|)
    have hmp_nn : 0 ≤ mp := le_trans (abs_nonneg _) (le_max_left _ _)
    set t : ℝ := min (-2 * y 2) (mp - y 2)
    have ht : 0 ≤ t := le_min (by linarith) (by linarith)
    set x : R3 := pbtcHCP_PyrToHalfCube y
    have hx0 : x 0 = pbtcHCP_ThetaInv (y 0) t := rfl
    have hx1 : x 1 = pbtcHCP_ThetaInv (y 1) t := rfl
    have hx2 : x 2 = -t := rfl
    have hnx2 : -x 2 = t := by rw [hx2]; ring
    have hm : max (|x 0|) (|x 1|) = min (2 * mp) (mp + t / 2) := by
      rw [hx0, hx1, hAbs_thetaInv (y 0) t ht, hAbs_thetaInv (y 1) t ht, hMaxDistInv]
    ext i
    fin_cases i
    · change pbtcHCP_Theta (x 0) (-x 2) = y 0
      rw [hnx2, hx0, hTheta_right (y 0) t ht]
    · change pbtcHCP_Theta (x 1) (-x 2) = y 1
      rw [hnx2, hx1, hTheta_right (y 1) t ht]
    · change min (x 2 / 2) (x 2 + max (|x 0|) (|x 1|) / 2) = y 2
      rw [hx2, hm]
      rcases le_total (-y 2) mp with h1 | h2
      · have ht_eq : t = -2 * y 2 := min_eq_left (by linarith)
        have hm_eq : min (2 * mp) (mp + t / 2) = mp - y 2 := by
          rw [ht_eq, min_eq_right (by linarith)]
          ring
        rw [hm_eq, ht_eq, min_eq_left (by linarith)]
        ring
      · have ht_eq : t = mp - y 2 := min_eq_right (by linarith)
        have hm_eq : min (2 * mp) (mp + t / 2) = 2 * mp := by
          rw [ht_eq]
          exact min_eq_left (by linarith)
        rw [hm_eq, ht_eq, min_eq_right (by linarith)]
        ring

  have hMaps_fwd : Set.MapsTo pbtcHCP_HalfCubeToPyr
      pbtcHCP_HalfCubeMinusSet pbtcHCP_PyrMinusSet := by
    rintro x ⟨hxcube, hx2⟩
    have hx2_lo : -1 ≤ x 2 := (abs_le.mp (hxcube 2)).1
    have hm_nn : 0 ≤ max (|x 0|) (|x 1|) := le_trans (abs_nonneg _) (le_max_left _ _)
    have hy2_lo : -1 ≤ (pbtcHCP_HalfCubeToPyr x) 2 := by
      change -1 ≤ min (x 2 / 2) (x 2 + max (|x 0|) (|x 1|) / 2)
      exact le_min (by linarith) (by linarith)
    have hy2_hi : (pbtcHCP_HalfCubeToPyr x) 2 ≤ 0 := by
      change min (x 2 / 2) (x 2 + max (|x 0|) (|x 1|) / 2) ≤ 0
      exact le_trans (min_le_left _ _) (by linarith)
    have hnorm := (hFwd_half x hx2).1
    have hsup_le : max (max (|x 0|) (|x 1|)) (|x 2|) ≤ 1 :=
      max_le (max_le (hxcube 0) (hxcube 1)) (hxcube 2)
    exact ⟨hy2_lo, hy2_hi, by linarith⟩

  have hMaps_inv : Set.MapsTo pbtcHCP_PyrToHalfCube
      pbtcHCP_PyrMinusSet pbtcHCP_HalfCubeMinusSet := by
    rintro y ⟨hy1, hy2, hymax⟩
    set x := pbtcHCP_PyrToHalfCube y
    have hmp_nn : 0 ≤ max (|y 0|) (|y 1|) := le_trans (abs_nonneg _) (le_max_left _ _)
    have ht_nn : 0 ≤ min (-2 * y 2) (max (|y 0|) (|y 1|) - y 2) :=
      le_min (by linarith) (by linarith)
    have hx2 : x 2 ≤ 0 := by
      change -(min (-2 * y 2) (max (|y 0|) (|y 1|) - y 2)) ≤ 0
      linarith
    have hy_eq : pbtcHCP_HalfCubeToPyr x = y := hRight_half y hy2
    have hnorm : max (max (|x 0|) (|x 1|)) (|x 2|) ≤ 1 := by
      rw [← (hFwd_half x hx2).1, hy_eq]
      linarith
    refine ⟨fun i => ?_, hx2⟩
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnorm)
    · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnorm)
    · exact le_trans (le_max_right _ _) hnorm

  have hSeam : ∀ x : R3, x 2 = 0 →
      pbtcHCP_HalfCubeToPyr x = x ∧ pbtcHCP_PyrToHalfCube x = x := by
    intro x hx2
    have hm_nn : 0 ≤ max (|x 0|) (|x 1|) := le_trans (abs_nonneg _) (le_max_left _ _)
    refine ⟨?_, ?_⟩
    · ext i
      fin_cases i
      · change pbtcHCP_Theta (x 0) (-x 2) = x 0; rw [hx2, neg_zero, hTheta_zero]
      · change pbtcHCP_Theta (x 1) (-x 2) = x 1; rw [hx2, neg_zero, hTheta_zero]
      · change min (x 2 / 2) (x 2 + max (|x 0|) (|x 1|) / 2) = x 2
        rw [hx2]; simp [min_eq_left (by linarith : (0 : ℝ) ≤ max (|x 0|) (|x 1|) / 2)]
    · have ht0 : min (-2 * x 2) (max (|x 0|) (|x 1|) - x 2) = 0 := by
        rw [hx2]; simp [hm_nn]
      ext i
      fin_cases i
      · change pbtcHCP_ThetaInv (x 0) (min (-2 * x 2) (max (|x 0|) (|x 1|) - x 2)) = x 0
        rw [ht0, hThetaInv_zero]
      · change pbtcHCP_ThetaInv (x 1) (min (-2 * x 2) (max (|x 0|) (|x 1|) - x 2)) = x 1
        rw [ht0, hThetaInv_zero]
      · change -(min (-2 * x 2) (max (|x 0|) (|x 1|) - x 2)) = x 2
        rw [ht0, hx2, neg_zero]

  have hApex_fwd : pbtcHCP_HalfCubeToPyr (BraidClosure.mkR3 0 0 (-1)) =
      BraidClosure.mkR3 0 0 (-1) := by
    let z₀ := BraidClosure.mkR3 0 0 (-1)
    have hθ0 : pbtcHCP_Theta 0 1 = 0 := by dsimp [pbtcHCP_Theta]; norm_num
    ext i
    fin_cases i
    · change pbtcHCP_Theta (z₀ 0) (-z₀ 2) = z₀ 0
      rw [hMk0, hMk2]; norm_num [hθ0]
    · change pbtcHCP_Theta (z₀ 1) (-z₀ 2) = z₀ 1
      rw [hMk1, hMk2]; norm_num [hθ0]
    · change min (z₀ 2 / 2) (z₀ 2 + max (|z₀ 0|) (|z₀ 1|) / 2) = z₀ 2
      rw [hMk0, hMk1, hMk2]; norm_num

  have hApex_inv : pbtcHCP_PyrToHalfCube (BraidClosure.mkR3 0 0 (-1)) =
      BraidClosure.mkR3 0 0 (-1) := by
    have hz2 : (BraidClosure.mkR3 0 0 (-1)) 2 ≤ 0 := by rw [hMk2]; norm_num
    calc pbtcHCP_PyrToHalfCube (BraidClosure.mkR3 0 0 (-1))
        = pbtcHCP_PyrToHalfCube (pbtcHCP_HalfCubeToPyr (BraidClosure.mkR3 0 0 (-1))) := by
            rw [hApex_fwd]
      _ = BraidClosure.mkR3 0 0 (-1) := (hFwd_half _ hz2).2

  have hNeg : ∀ x : R3, x 2 < 0 → (pbtcHCP_HalfCubeToPyr x) 2 < 0 := by
    intro x hx2
    change min (x 2 / 2) (x 2 + max (|x 0|) (|x 1|) / 2) < 0
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

  have hOpen : ∀ x ∈ openCube3 1, x 2 ≤ 0 → -1 < (pbtcHCP_HalfCubeToPyr x) 2 := by
    intro x hx hx2
    have hx2_gt : -1 < x 2 := (abs_lt.mp (hx 2)).1
    have hm_nn : 0 ≤ max (|x 0|) (|x 1|) := le_trans (abs_nonneg _) (le_max_left _ _)
    change -1 < min (x 2 / 2) (x 2 + max (|x 0|) (|x 1|) / 2)
    exact lt_min (by linarith) (by linarith)

  have hBdry : ∀ x ∈ pbtcHCP_HalfCubeMinusSet,
      x ∈ closedCube3 1 \ openCube3 1 ↔
        max (|(pbtcHCP_HalfCubeToPyr x) 0|) (|(pbtcHCP_HalfCubeToPyr x) 1|) =
          1 + (pbtcHCP_HalfCubeToPyr x) 2 := by
    rintro x ⟨hxcube, hx2⟩
    have hnorm := (hFwd_half x hx2).1
    set S : ℝ := max (max (|x 0|) (|x 1|)) (|x 2|)
    have hS_le : S ≤ 1 := max_le (max_le (hxcube 0) (hxcube 1)) (hxcube 2)
    have hOpen_iff : x ∈ openCube3 1 ↔ S < 1 := by
      constructor
      · intro ho; exact max_lt (max_lt (ho 0) (ho 1)) (ho 2)
      · intro hlt i
        fin_cases i
        · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlt
        · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlt
        · exact lt_of_le_of_lt (le_max_right _ _) hlt
    rw [Set.mem_sdiff, and_iff_right hxcube, hOpen_iff]
    constructor
    · intro hnot; linarith
    · intro heq; linarith

  exact ⟨hCont_fwd, hCont_inv, hMaps_fwd, hMaps_inv,
    fun x hx => (hFwd_half x hx.2).2,
    fun y hy => hRight_half y hy.2.1,
    hSeam, hApex_fwd, hApex_inv, hNeg, hOpen, hBdry, hConj13, hConj14⟩

