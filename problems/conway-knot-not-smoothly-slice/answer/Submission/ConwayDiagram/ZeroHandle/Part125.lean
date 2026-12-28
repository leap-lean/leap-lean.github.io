import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2e_local_sd_rel_with_bdry_and_shell : (∀ (M : ZHCombMan3) (t₀_M : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      IsFC1CombMan3 M → t₀_M ∈ M.tets →
      let M' : ZHCombMan3 := {
        n := M.n + 1
        tets := M.tets.flatMap (fun t =>
          if zhTetFinset t = zhTetFinset t₀_M then
            [fc1iMapTet4 (fc1iRepVert t.1) t,
             fc1iMapTet4 (fc1iRepVert t.2.1) t,
             fc1iMapTet4 (fc1iRepVert t.2.2.1) t,
             fc1iMapTet4 (fc1iRepVert t.2.2.2) t]
          else
            [fc1iMapTet4 Fin.castSucc t]) }
      let π₄ : (Fin (M.n + 1) → ℝ) → (Fin M.n → ℝ) :=
        fun w i => w i.castSucc + w (Fin.last M.n) * (if i ∈ zhTetFinset t₀_M then (1 / 4 : ℝ) else 0)
      IsFC1CombMan3 M' ∧
      (∃ σ₄ : (Fin M.n → ℝ) → (Fin (M.n + 1) → ℝ),
        Continuous σ₄ ∧
        Set.MapsTo π₄ M'.carrier M.carrier ∧
        Set.MapsTo σ₄ M.carrier M'.carrier ∧
        (∀ w ∈ M'.carrier, σ₄ (π₄ w) = w) ∧
        (∀ z : Fin M.n → ℝ, π₄ (σ₄ z) = z)) ∧
      (∀ w ∈ M'.carrier, π₄ w ∈ M.bdryCarrier ↔ w ∈ M'.bdryCarrier)) →
    (∀ (M : ZHCombMan3) (a b c : Fin M.n),
      IsFC1CombMan3 M → a ≠ b → b ≠ c → c ≠ a →
      (∃ t ∈ M.tets, ({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t) →
      let M' := fc1spgStellarTri M a b c
      let π₃ := fc1spgPiStep a b c
      IsFC1CombMan3 M' ∧
      (∃ σ₃ : (Fin M.n → ℝ) → (Fin (M.n + 1) → ℝ),
        Continuous σ₃ ∧
        Set.MapsTo π₃ M'.carrier M.carrier ∧
        Set.MapsTo σ₃ M.carrier M'.carrier ∧
        (∀ w ∈ M'.carrier, σ₃ (π₃ w) = w) ∧
        (∀ z : Fin M.n → ℝ, π₃ (σ₃ z) = z)) ∧
      (∀ w ∈ M'.carrier, π₃ w ∈ M.bdryCarrier ↔ w ∈ M'.bdryCarrier)) →
    (∀ (K : ZHCombMan3) (a b : Fin K.n) (lam : ℝ),
      IsFC1CombMan3 K → a ≠ b →
      (∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
      lam ∈ Set.Ioo (0 : ℝ) 1 →
      let K' := fc1iMidBisect K a b
      let π : (Fin (K.n + 1) → ℝ) → (Fin K.n → ℝ) :=
        fun w i => w i.castSucc + w (Fin.last K.n) * (if i = a then 1 - lam else if i = b then lam else 0)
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
        π '' zhSimplexCarrier (K.n + 1) (zhTetFinset t') ⊆ zhSimplexCarrier K.n (zhTetFinset t))) →
    ∀ (K : ZHCombMan3) (V_fix : Finset (Fin K.n)),
      IsFC1CombMan3 K →
      ∃ (K₁ : ZHCombMan3)
        (π_sd : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
        (σ_sd : (Fin K.n → ℝ) → (Fin K₁.n → ℝ))
        (τ_of : Fin K₁.n → Finset (Fin K.n))
        (q_orig : Fin K.n → Fin K₁.n),
        IsFC1CombMan3 K₁ ∧
        Continuous σ_sd ∧
        Set.MapsTo π_sd K₁.carrier K.carrier ∧
        Set.MapsTo σ_sd K.carrier K₁.carrier ∧
        (∀ w ∈ K₁.carrier, σ_sd (π_sd w) = w) ∧
        (∀ z : Fin K.n → ℝ, π_sd (σ_sd z) = z) ∧
        (∀ w ∈ K₁.carrier, π_sd w ∈ K.bdryCarrier ↔ w ∈ K₁.bdryCarrier) ∧
        Function.Injective τ_of ∧
        (∀ v : Fin K₁.n,
          (τ_of v).Nonempty ∧
          (∃ t₀_k ∈ K.tets, τ_of v ⊆ zhTetFinset t₀_k) ∧
          π_sd (Pi.single v 1) = simpBarycenter K.n (τ_of v)) ∧
        (∀ z : Fin K.n, τ_of (q_orig z) = {z}) ∧
        (∀ s : Finset (Fin K.n),
          s ∈ Set.range τ_of ↔
            ((∃ z : Fin K.n, s = {z}) ∨
             (2 ≤ s.card ∧ ¬ (s ⊆ V_fix) ∧ ∃ t₀_k ∈ K.tets, s ⊆ zhTetFinset t₀_k))) ∧
        (∀ t ∈ K₁.tets, ∃ t₀_k ∈ K.tets, ∀ v ∈ zhTetFinset t, τ_of v ⊆ zhTetFinset t₀_k) ∧
        (∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix →
          (q_orig t₀_k.1, q_orig t₀_k.2.1, q_orig t₀_k.2.2.1, q_orig t₀_k.2.2.2) ∈ K₁.tets) ∧
        (∀ t ∈ K₁.tets, ∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix →
          (∀ v ∈ zhTetFinset t, τ_of v ⊆ zhTetFinset t₀_k) →
          t = (q_orig t₀_k.1, q_orig t₀_k.2.1, q_orig t₀_k.2.2.1, q_orig t₀_k.2.2.2)) ∧
        (∀ t ∈ K₁.tets, ∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ∩ V_fix = ∅ →
          (∀ v ∈ zhTetFinset t, τ_of v ⊆ zhTetFinset t₀_k) →
          ∃ p₀ p₁ p₂ p₃ : Fin K.n,
            [p₀, p₁, p₂, p₃].Nodup ∧
            ({p₀, p₁, p₂, p₃} : Finset (Fin K.n)) = zhTetFinset t₀_k ∧
            (zhTetFinset t).image τ_of =
              {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}}) ∧
        (∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ∩ V_fix = ∅ →
          ∀ p₀ p₁ p₂ p₃ : Fin K.n,
            [p₀, p₁, p₂, p₃].Nodup →
            ({p₀, p₁, p₂, p₃} : Finset (Fin K.n)) = zhTetFinset t₀_k →
            ∃ t ∈ K₁.tets,
              (zhTetFinset t).image τ_of =
                {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}}) ∧
        (∀ f_b : Finset (Fin K₁.n),
          K₁.isBdryFace f_b ↔
            (f_b.card = 3 ∧
             (∃ t ∈ K₁.tets, f_b ⊆ zhTetFinset t) ∧
             ∃ g_b : Finset (Fin K.n), K.isBdryFace g_b ∧ ∀ v ∈ f_b, τ_of v ⊆ g_b)) :=
by
  intro hTetStep hFaceStep hEdgeBisect K V_fix hFC1_K
  have hNd_K : (K.tets.map zhTetFinset).Nodup := hFC1_K.2.1
  have hCard4_K : ∀ t ∈ K.tets, (zhTetFinset t).card = 4 := hFC1_K.2.2.1
  have hCover_K : ∀ v : Fin K.n, ∃ t ∈ K.tets, v ∈ zhTetFinset t := hFC1_K.2.2.2.1
  have hTetInj_K := List.inj_on_of_nodup_map hNd_K

  let singImg : Finset (Fin K.n) → Finset (Finset (Fin K.n)) :=
    fun s => s.image (fun z => ({z} : Finset (Fin K.n)))
  let SdRelState : ∀ (M : ZHCombMan3),
      ((Fin M.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) →
      ((Fin K.n → ℝ) → (Fin M.n → ℝ)) →
      (Fin M.n → Finset (Fin K.n)) →
      (Fin K.n → Fin M.n) → Prop :=
    fun M π_M σ_M τ_M q_M =>
      IsFC1CombMan3 M ∧
      Continuous σ_M ∧
      Set.MapsTo π_M M.carrier K.carrier ∧
      Set.MapsTo σ_M K.carrier M.carrier ∧
      (∀ w ∈ M.carrier, σ_M (π_M w) = w) ∧
      (∀ z : Fin K.n → ℝ, π_M (σ_M z) = z) ∧
      (∀ w ∈ M.carrier, π_M w ∈ K.bdryCarrier ↔ w ∈ M.bdryCarrier) ∧
      Function.Injective τ_M ∧
      (∀ v : Fin M.n,
        (τ_M v).Nonempty ∧
        (∃ t₀_k ∈ K.tets, τ_M v ⊆ zhTetFinset t₀_k) ∧
        π_M (Pi.single v 1) = simpBarycenter K.n (τ_M v)) ∧
      (∀ z : Fin K.n, τ_M (q_M z) = {z}) ∧
      (∀ t ∈ M.tets, ∃ t₀_k ∈ K.tets, ∀ v ∈ zhTetFinset t, τ_M v ⊆ zhTetFinset t₀_k) ∧
      (∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix →
        (q_M t₀_k.1, q_M t₀_k.2.1, q_M t₀_k.2.2.1, q_M t₀_k.2.2.2) ∈ M.tets)

  
  have hSingInj : Function.Injective (fun z : Fin K.n => ({z} : Finset (Fin K.n))) :=
    Finset.singleton_injective
  have hSingImgInj : Function.Injective singImg :=
    Finset.image_injective hSingInj
  have hImgSubIff : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] {g : α → β},
      Function.Injective g → ∀ {s₁ s₂ : Finset α}, s₁.image g ⊆ s₂.image g ↔ s₁ ⊆ s₂ := by
    intro α β _ _ g hg s₁ s₂
    constructor
    · intro h x hx
      rcases Finset.mem_image.mp (h (Finset.mem_image_of_mem g hx)) with ⟨y, hy, hyx⟩
      exact hg hyx ▸ hy
    · exact Finset.image_subset_image
  have hSingSub : ∀ {a b : Finset (Fin K.n)}, singImg a ⊆ singImg b ↔ a ⊆ b :=
    fun {_ _} => hImgSubIff hSingInj
  have hSingMemCard : ∀ {s a : Finset (Fin K.n)}, s ∈ singImg a → s.card = 1 := by
    intro s a hs
    rcases Finset.mem_image.mp hs with ⟨z, _, rfl⟩
    exact Finset.card_singleton z
  have hSingErase : ∀ (a : Finset (Fin K.n)) (v : Fin K.n),
      (singImg a).erase {v} = singImg (a.erase v) :=
    fun a v => (Finset.image_erase hSingInj a v).symm

  have hEraseBij : ∀ {A B : Finset (Fin K.n)} {k : ℕ},
      A.card = k + 1 → ((B ⊆ A ∧ B.card = k) ↔ ∃ v ∈ A, B = A.erase v) := by
    intro A B k hA
    constructor
    · rintro ⟨hBA, hB⟩
      have hAdd := Finset.card_sdiff_add_card_eq_card hBA
      have hDiff1 : (A \ B).card = 1 := by omega
      obtain ⟨v, hvEq⟩ := Finset.card_eq_one.mp hDiff1
      have hvMem : v ∈ A \ B := hvEq ▸ Finset.mem_singleton_self v
      rcases Finset.mem_sdiff.mp hvMem with ⟨hvA, hvNotB⟩
      refine ⟨v, hvA, ?_⟩
      ext x
      simp only [Finset.mem_erase]
      constructor
      · intro hxB
        exact ⟨fun hxv => hvNotB (hxv ▸ hxB), hBA hxB⟩
      · rintro ⟨hxv, hxA⟩
        by_contra hxNotB
        have hxDiff : x ∈ A \ B := Finset.mem_sdiff.mpr ⟨hxA, hxNotB⟩
        rw [hvEq, Finset.mem_singleton] at hxDiff
        exact hxv hxDiff
    · rintro ⟨v, hvA, rfl⟩
      refine ⟨Finset.erase_subset v A, ?_⟩
      have hErase := Finset.card_erase_of_mem hvA
      omega

  have hBarySing : ∀ z : Fin K.n, simpBarycenter K.n {z} = Pi.single z 1 := by
    intro z; ext j
    simp only [simpBarycenter, Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one,
      Pi.single_apply]

  have hSumSingleBary : ∀ s : Finset (Fin K.n),
      (∑ z ∈ s, ((1 : ℝ) / (s.card : ℝ)) • Pi.single z (1 : ℝ)) = simpBarycenter K.n s := by
    intro s; ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, simpBarycenter]
    exact Finset.sum_ite_eq s j (fun _ => (1 : ℝ) / (s.card : ℝ))

  have hMapTetFinset : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 g t) = (zhTetFinset t).image g := by
    intro m₁ m₂ g t
    simp only [zhTetFinset, fc1iMapTet4, Finset.image_insert, Finset.image_singleton]

  have hRepImage : ∀ {m : ℕ} (s : Finset (Fin m)) (u : Fin m),
      u ∈ s → s.image (fc1iRepVert u) = insert (Fin.last m) ((s.erase u).image Fin.castSucc) := by
    intro m s u hu; ext y
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase, fc1iRepVert]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxu : x = u
      · left; simp [hxu]
      · right; exact ⟨x, ⟨hxu, hx⟩, by simp [hxu]⟩
    · rintro (rfl | ⟨x, ⟨hxu, hx⟩, rfl⟩)
      · exact ⟨u, hu, by simp⟩
      · exact ⟨x, hx, by simp [hxu]⟩

  have hCastTauImage : ∀ {m : ℕ} (S_star : Finset (Fin K.n)) (τ_M : Fin m → Finset (Fin K.n))
      (s : Finset (Fin m)),
      (s.image Fin.castSucc).image (Fin.lastCases S_star τ_M) = s.image τ_M := by
    intro m S_star τ_M s
    ext A
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.castSucc, ⟨x, hx, rfl⟩, by simp⟩

  have hRepTauImage : ∀ {m : ℕ} (S_star : Finset (Fin K.n)) (τ_M : Fin m → Finset (Fin K.n)),
      Function.Injective τ_M →
      ∀ (s : Finset (Fin m)) (u : Fin m), u ∈ s →
        (s.image (fc1iRepVert u)).image (Fin.lastCases S_star τ_M) =
          insert S_star ((s.image τ_M).erase (τ_M u)) := by
    intro m S_star τ_M hInj s u hu
    rw [hRepImage s u hu, Finset.image_insert, Fin.lastCases_last, hCastTauImage S_star τ_M,
      Finset.image_erase hInj]

  
  have hLiftCommon : ∀ (M : ZHCombMan3)
      (π_M : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (σ_M : (Fin K.n → ℝ) → (Fin M.n → ℝ))
      (τ_M : Fin M.n → Finset (Fin K.n))
      (q_M : Fin K.n → Fin M.n)
      (tets' : List (Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)))
      (π_step : (Fin (M.n + 1) → ℝ) →ₗ[ℝ] (Fin M.n → ℝ))
      (σ_step : (Fin M.n → ℝ) → (Fin (M.n + 1) → ℝ))
      (S_star : Finset (Fin K.n)),
      SdRelState M π_M σ_M τ_M q_M →
      let M' : ZHCombMan3 := { n := M.n + 1, tets := tets' }
      let τ' : Fin (M.n + 1) → Finset (Fin K.n) := Fin.lastCases S_star τ_M
      IsFC1CombMan3 M' →
      Continuous σ_step →
      Set.MapsTo π_step M'.carrier M.carrier →
      Set.MapsTo σ_step M.carrier M'.carrier →
      (∀ w ∈ M'.carrier, σ_step (π_step w) = w) →
      (∀ y : Fin M.n → ℝ, π_step (σ_step y) = y) →
      (∀ w ∈ M'.carrier, π_step w ∈ M.bdryCarrier ↔ w ∈ M'.bdryCarrier) →
      S_star.Nonempty →
      (∃ t₀_k ∈ K.tets, S_star ⊆ zhTetFinset t₀_k) →
      S_star ∉ Set.range τ_M →
      (∀ u : Fin M.n, π_step (Pi.single u.castSucc 1) = Pi.single u 1) →
      π_step (Pi.single (Fin.last M.n) 1) =
        ∑ z ∈ S_star, ((1 : ℝ) / (S_star.card : ℝ)) • Pi.single (q_M z) 1 →
      (∀ t' ∈ tets', ∃ t₀_k ∈ K.tets, ∀ v' ∈ zhTetFinset t', τ' v' ⊆ zhTetFinset t₀_k) →
      (∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix →
        ((q_M t₀_k.1).castSucc, (q_M t₀_k.2.1).castSucc,
         (q_M t₀_k.2.2.1).castSucc, (q_M t₀_k.2.2.2).castSucc) ∈ tets') →
      SdRelState M' (π_M.comp π_step) (σ_step ∘ σ_M) τ' (fun z => (q_M z).castSucc) ∧
      Set.range τ' = insert S_star (Set.range τ_M) := by
    intro M π_M σ_M τ_M q_M tets' π_step σ_step S_star hState M' τ'
      hFC1_M' hCont_step hMaps_πstep hMaps_σstep hLeft_step hRight_step hBdry_step
      hS_ne hS_tet hS_notRange hπ_cast hπ_last hParent' hFixed'
    rcases hState with ⟨_, hCont_M, hMaps_πM, hMaps_σM, hLeft_M, hRight_M, hBdry_M,
      hInj_τM, hVert_M, hSing_qM, _, _⟩
    have hπ_qM : ∀ z : Fin K.n, π_M (Pi.single (q_M z) 1) = Pi.single z 1 := by
      intro z
      rw [(hVert_M (q_M z)).2.2, hSing_qM z, hBarySing z]
    refine ⟨?_, ?_⟩
    · refine ⟨hFC1_M', hCont_step.comp hCont_M, hMaps_πM.comp hMaps_πstep,
        hMaps_σstep.comp hMaps_σM, ?_, ?_, ?_, ?_, ?_, ?_, hParent', hFixed'⟩
      · intro w hw
        dsimp only [LinearMap.comp_apply, Function.comp_apply]
        rw [hLeft_M (π_step w) (hMaps_πstep hw), hLeft_step w hw]
      · intro z
        dsimp only [LinearMap.comp_apply, Function.comp_apply]
        rw [hRight_step (σ_M z), hRight_M z]
      · intro w hw
        dsimp only [LinearMap.comp_apply]
        exact (hBdry_M (π_step w) (hMaps_πstep hw)).trans (hBdry_step w hw)
      · intro v₁ v₂
        refine Fin.lastCases ?_ ?_ v₁
        · refine Fin.lastCases ?_ ?_ v₂
          · intro _; rfl
          · intro u₂ hEq
            dsimp only [τ'] at hEq
            rw [Fin.lastCases_last, Fin.lastCases_castSucc] at hEq
            exact False.elim (hS_notRange ⟨u₂, hEq.symm⟩)
        · intro u₁
          refine Fin.lastCases ?_ ?_ v₂
          · intro hEq
            dsimp only [τ'] at hEq
            rw [Fin.lastCases_castSucc, Fin.lastCases_last] at hEq
            exact False.elim (hS_notRange ⟨u₁, hEq⟩)
          · intro u₂ hEq
            dsimp only [τ'] at hEq
            rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at hEq
            exact congrArg Fin.castSucc (hInj_τM hEq)
      · intro v'
        refine Fin.lastCases ?_ ?_ v'
        · dsimp only [τ', LinearMap.comp_apply]
          rw [Fin.lastCases_last, hπ_last, map_sum]
          refine ⟨hS_ne, hS_tet, ?_⟩
          have hSumEq : (∑ z ∈ S_star, π_M (((1 : ℝ) / (S_star.card : ℝ)) • Pi.single (q_M z) 1)) =
              ∑ z ∈ S_star, ((1 : ℝ) / (S_star.card : ℝ)) • Pi.single z 1 := by
            refine Finset.sum_congr rfl ?_
            intro z _
            rw [map_smul, hπ_qM z]
          rw [hSumEq, hSumSingleBary S_star]
        · intro u
          dsimp only [τ', LinearMap.comp_apply]
          rw [Fin.lastCases_castSucc, hπ_cast u]
          exact hVert_M u
      · intro z
        dsimp only [τ']
        rw [Fin.lastCases_castSucc]
        exact hSing_qM z
    · ext s
      simp only [Set.mem_range, Set.mem_insert_iff]
      constructor
      · rintro ⟨v', rfl⟩
        refine Fin.lastCases ?_ ?_ v'
        · left; dsimp only [τ']; rw [Fin.lastCases_last]
        · intro u; right; refine ⟨u, ?_⟩; dsimp only [τ']; rw [Fin.lastCases_castSucc]
      · rintro (rfl | ⟨u, rfl⟩)
        · exact ⟨Fin.last M.n, by dsimp only [τ']; rw [Fin.lastCases_last]⟩
        · exact ⟨u.castSucc, by dsimp only [τ']; rw [Fin.lastCases_castSucc]⟩

  
  have hTetTrans : ∀ (M : ZHCombMan3)
      (π_M : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (σ_M : (Fin K.n → ℝ) → (Fin M.n → ℝ))
      (τ_M : Fin M.n → Finset (Fin K.n))
      (q_M : Fin K.n → Fin M.n)
      (t_star : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
      SdRelState M π_M σ_M τ_M q_M →
      t_star ∈ K.tets →
      ¬ (zhTetFinset t_star ⊆ V_fix) →
      zhTetFinset t_star ∉ Set.range τ_M →
      (q_M t_star.1, q_M t_star.2.1, q_M t_star.2.2.1, q_M t_star.2.2.2) ∈ M.tets →
      ∃ (M' : ZHCombMan3)
        (π' : (Fin M'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
        (σ' : (Fin K.n → ℝ) → (Fin M'.n → ℝ))
        (τ' : Fin M'.n → Finset (Fin K.n))
        (q' : Fin K.n → Fin M'.n),
        SdRelState M' π' σ' τ' q' ∧
        (∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ≠ zhTetFinset t_star →
          (q_M t₀_k.1, q_M t₀_k.2.1, q_M t₀_k.2.2.1, q_M t₀_k.2.2.2) ∈ M.tets →
          (q' t₀_k.1, q' t₀_k.2.1, q' t₀_k.2.2.1, q' t₀_k.2.2.2) ∈ M'.tets) ∧
        Set.range τ' = insert (zhTetFinset t_star) (Set.range τ_M) ∧
        (∀ S : Finset (Finset (Fin K.n)),
          (∃ t' ∈ M'.tets, (zhTetFinset t').image τ' = S) ↔
            ((S ≠ singImg (zhTetFinset t_star) ∧
              ∃ t ∈ M.tets, (zhTetFinset t).image τ_M = S) ∨
             (∃ v ∈ zhTetFinset t_star,
              S = insert (zhTetFinset t_star) (singImg ((zhTetFinset t_star).erase v))))) := by
    intro M π_M σ_M τ_M q_M t_star hState ht_star ht_act ht_notRange ht₀_M
    have hFC1_M : IsFC1CombMan3 M := hState.1
    have hInj_τM : Function.Injective τ_M := hState.2.2.2.2.2.2.2.1
    have hSing_qM : ∀ z : Fin K.n, τ_M (q_M z) = {z} := hState.2.2.2.2.2.2.2.2.2.1
    have hParent_M := hState.2.2.2.2.2.2.2.2.2.2.1
    have hFixed_M := hState.2.2.2.2.2.2.2.2.2.2.2
    have hInj_qM : Function.Injective q_M := by
      intro x y hxy
      have hEq : ({x} : Finset (Fin K.n)) = {y} := by
        rw [← hSing_qM x, ← hSing_qM y, hxy]
      exact hSingInj hEq
    let t₀_M : Fin M.n × Fin M.n × Fin M.n × Fin M.n := fc1iMapTet4 q_M t_star
    have ht₀_M' : t₀_M ∈ M.tets := ht₀_M
    have ht₀_finset : zhTetFinset t₀_M = (zhTetFinset t_star).image q_M :=
      hMapTetFinset q_M t_star
    have ht₀_tau : (zhTetFinset t₀_M).image τ_M = singImg (zhTetFinset t_star) := by
      rw [ht₀_finset, Finset.image_image]
      have hfn : τ_M ∘ q_M = fun z => ({z} : Finset (Fin K.n)) := funext hSing_qM
      rw [hfn]
    have hEqT0Iff : ∀ t : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
        zhTetFinset t = zhTetFinset t₀_M ↔
          (zhTetFinset t).image τ_M = singImg (zhTetFinset t_star) := by
      intro t
      rw [← ht₀_tau]
      exact ⟨fun h => h ▸ rfl, fun h => Finset.image_injective hInj_τM h⟩
    have hStep := hTetStep M t₀_M hFC1_M ht₀_M'
    dsimp only at hStep
    rcases hStep with ⟨hFC1_M', ⟨σ₄, hCont_σ₄, hMaps_π₄, hMaps_σ₄, hLeft_σ₄, hRight_σ₄⟩, hBdry_π₄⟩
    let tets' := M.tets.flatMap (fun t =>
      if zhTetFinset t = zhTetFinset t₀_M then
        [fc1iMapTet4 (fc1iRepVert t.1) t,
         fc1iMapTet4 (fc1iRepVert t.2.1) t,
         fc1iMapTet4 (fc1iRepVert t.2.2.1) t,
         fc1iMapTet4 (fc1iRepVert t.2.2.2) t]
      else
        [fc1iMapTet4 Fin.castSucc t])
    let M' : ZHCombMan3 := { n := M.n + 1, tets := tets' }
    let π₄_lin : (Fin (M.n + 1) → ℝ) →ₗ[ℝ] (Fin M.n → ℝ) := {
      toFun := fun w i =>
        w i.castSucc + w (Fin.last M.n) * (if i ∈ zhTetFinset t₀_M then (1 / 4 : ℝ) else 0)
      map_add' := fun x y => by ext i; simp only [Pi.add_apply]; ring
      map_smul' := fun r x => by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    }
    let S_star : Finset (Fin K.n) := zhTetFinset t_star
    let τ' : Fin (M.n + 1) → Finset (Fin K.n) := Fin.lastCases S_star τ_M
    let q' : Fin K.n → Fin (M.n + 1) := fun z => (q_M z).castSucc
    have hS_card : S_star.card = 4 := hCard4_K t_star ht_star
    have hS_ne : S_star.Nonempty := Finset.card_pos.mp (by omega)
    have hπ_cast : ∀ u : Fin M.n, π₄_lin (Pi.single u.castSucc 1) = Pi.single u 1 := by
      intro u; ext i
      let eu : Fin (M.n + 1) → ℝ := Pi.single u.castSucc 1
      let eu0 : Fin M.n → ℝ := Pi.single u 1
      change eu i.castSucc + eu (Fin.last M.n) *
          (if i ∈ zhTetFinset t₀_M then (1 / 4 : ℝ) else 0) = eu0 i
      have hne : Fin.last M.n ≠ u.castSucc := (Fin.castSucc_ne_last u).symm
      simp only [eu, eu0, Pi.single_apply, Fin.castSucc_inj, hne, ↓reduceIte, zero_mul, add_zero]
    have hπ_last : π₄_lin (Pi.single (Fin.last M.n) 1) =
        ∑ z ∈ S_star, ((1 : ℝ) / (S_star.card : ℝ)) • Pi.single (q_M z) 1 := by
      ext i
      let eL : Fin (M.n + 1) → ℝ := Pi.single (Fin.last M.n) 1
      change eL i.castSucc + eL (Fin.last M.n) *
          (if i ∈ zhTetFinset t₀_M then (1 / 4 : ℝ) else 0) =
        (∑ z ∈ S_star, ((1 : ℝ) / (S_star.card : ℝ)) • (Pi.single (q_M z) 1 : Fin M.n → ℝ)) i
      have hne : i.castSucc ≠ Fin.last M.n := Fin.castSucc_ne_last i
      dsimp only [eL]
      have hS_cardR : (S_star.card : ℝ) = 4 := by exact_mod_cast hS_card
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_same, zero_add, one_mul, hS_cardR, ht₀_finset]
      have hInjOn : Set.InjOn q_M ↑S_star := fun _ _ _ _ h => hInj_qM h
      rw [← Finset.sum_image (f := fun j => ((1 : ℝ) / (4 : ℝ)) • (Pi.single j 1 : Fin M.n → ℝ)) hInjOn]
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      have hEq := Finset.sum_ite_eq (S_star.image q_M) i (fun _ => (1 : ℝ) / (4 : ℝ))
      exact hEq.symm
    have hPersist : ∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ≠ S_star →
        (q_M t₀_k.1, q_M t₀_k.2.1, q_M t₀_k.2.2.1, q_M t₀_k.2.2.2) ∈ M.tets →
        ((q_M t₀_k.1).castSucc, (q_M t₀_k.2.1).castSucc,
         (q_M t₀_k.2.2.1).castSucc, (q_M t₀_k.2.2.2).castSucc) ∈ tets' := by
      intro t₀_k _ hNe htMem
      have hNeM : zhTetFinset (fc1iMapTet4 q_M t₀_k) ≠ zhTetFinset t₀_M := by
        rw [hMapTetFinset, ht₀_finset]
        exact fun h => hNe (Finset.image_injective hInj_qM h)
      refine List.mem_flatMap.mpr ⟨fc1iMapTet4 q_M t₀_k, htMem, ?_⟩
      simp only [hNeM, ↓reduceIte, List.mem_singleton]
      rfl
    have hParent' : ∀ t' ∈ tets', ∃ t₀_k ∈ K.tets, ∀ v' ∈ zhTetFinset t',
        τ' v' ⊆ zhTetFinset t₀_k := by
      intro t' ht'
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_in⟩
      by_cases hEq : zhTetFinset t = zhTetFinset t₀_M
      · simp only [hEq, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
        have hu_mem : ∃ u ∈ zhTetFinset t, t' = fc1iMapTet4 (fc1iRepVert u) t := by
          rcases ht'_in with rfl | rfl | rfl | rfl
          · exact ⟨t.1, by simp [zhTetFinset], rfl⟩
          · exact ⟨t.2.1, by simp [zhTetFinset], rfl⟩
          · exact ⟨t.2.2.1, by simp [zhTetFinset], rfl⟩
          · exact ⟨t.2.2.2, by simp [zhTetFinset], rfl⟩
        rcases hu_mem with ⟨u, hu, rfl⟩
        refine ⟨t_star, ht_star, ?_⟩
        intro v' hv'
        have hImgMem : τ' v' ∈ (zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t)).image τ' :=
          Finset.mem_image_of_mem τ' hv'
        rw [hMapTetFinset, hRepTauImage S_star τ_M hInj_τM _ u hu,
          (hEqT0Iff t).mp hEq] at hImgMem
        rcases Finset.mem_insert.mp hImgMem with hEqS | hRem
        · rw [hEqS]
        · rcases Finset.mem_image.mp (Finset.erase_subset _ _ hRem) with ⟨z, hz, hEqZ⟩
          rw [← hEqZ]
          exact Finset.singleton_subset_iff.mpr hz
      · simp only [hEq, ↓reduceIte, List.mem_singleton] at ht'_in
        subst ht'_in
        obtain ⟨t₀_k, ht₀_k, hSub⟩ := hParent_M t ht
        refine ⟨t₀_k, ht₀_k, ?_⟩
        intro v' hv'
        rw [hMapTetFinset] at hv'
        rcases Finset.mem_image.mp hv' with ⟨u, hu, rfl⟩
        dsimp only [τ']
        rw [Fin.lastCases_castSucc]
        exact hSub u hu
    have hFixed' : ∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix →
        ((q_M t₀_k.1).castSucc, (q_M t₀_k.2.1).castSucc,
         (q_M t₀_k.2.2.1).castSucc, (q_M t₀_k.2.2.2).castSucc) ∈ tets' := by
      intro t₀_k ht₀_k hSubV
      have hNe : zhTetFinset t₀_k ≠ S_star := by
        intro h
        dsimp only [S_star] at h
        exact ht_act (h ▸ hSubV)
      exact hPersist t₀_k ht₀_k hNe (hFixed_M t₀_k ht₀_k hSubV)
    obtain ⟨hState', hRange'⟩ := hLiftCommon M π_M σ_M τ_M q_M tets' π₄_lin σ₄ S_star hState
      hFC1_M' hCont_σ₄ hMaps_π₄ hMaps_σ₄ hLeft_σ₄ hRight_σ₄ hBdry_π₄
      hS_ne ⟨t_star, ht_star, Finset.Subset.rfl⟩ ht_notRange hπ_cast hπ_last hParent' hFixed'
    refine ⟨M', π_M.comp π₄_lin, σ₄ ∘ σ_M, τ', q', hState', hPersist, hRange', ?_⟩
    intro S
    constructor
    · rintro ⟨t', ht', rfl⟩
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_in⟩
      by_cases hEq : zhTetFinset t = zhTetFinset t₀_M
      · simp only [hEq, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
        have hu_mem : ∃ u ∈ zhTetFinset t, t' = fc1iMapTet4 (fc1iRepVert u) t := by
          rcases ht'_in with rfl | rfl | rfl | rfl
          · exact ⟨t.1, by simp [zhTetFinset], rfl⟩
          · exact ⟨t.2.1, by simp [zhTetFinset], rfl⟩
          · exact ⟨t.2.2.1, by simp [zhTetFinset], rfl⟩
          · exact ⟨t.2.2.2, by simp [zhTetFinset], rfl⟩
        rcases hu_mem with ⟨u, hu, rfl⟩
        have hu_img : u ∈ (zhTetFinset t_star).image q_M := by rwa [← ht₀_finset, ← hEq]
        rcases Finset.mem_image.mp hu_img with ⟨v, hv, rfl⟩
        right
        refine ⟨v, hv, ?_⟩
        rw [hMapTetFinset, hRepTauImage S_star τ_M hInj_τM _ (q_M v) hu,
          (hEqT0Iff t).mp hEq, hSing_qM v, hSingErase]
      · simp only [hEq, ↓reduceIte, List.mem_singleton] at ht'_in
        subst ht'_in
        left
        rw [hMapTetFinset, hCastTauImage S_star τ_M]
        exact ⟨mt (hEqT0Iff t).mpr hEq, t, ht, rfl⟩
    · rintro (⟨hNeS, t, ht, rfl⟩ | ⟨v, hv, rfl⟩)
      · have hNeT : zhTetFinset t ≠ zhTetFinset t₀_M := mt (hEqT0Iff t).mp hNeS
        refine ⟨fc1iMapTet4 Fin.castSucc t, ?_, ?_⟩
        · refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
          simp only [hNeT, ↓reduceIte, List.mem_singleton]
        · rw [hMapTetFinset, hCastTauImage S_star τ_M]
      · have hqv_mem : q_M v ∈ zhTetFinset t₀_M := by
          rw [ht₀_finset]
          exact Finset.mem_image_of_mem q_M hv
        refine ⟨fc1iMapTet4 (fc1iRepVert (q_M v)) t₀_M, ?_, ?_⟩
        · refine List.mem_flatMap.mpr ⟨t₀_M, ht₀_M', ?_⟩
          simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hqv_mem
          rcases hqv_mem with hEq | hEq | hEq | hEq
          · left; rw [hEq]
          · right; left; rw [hEq]
          · right; right; left; rw [hEq]
          · right; right; right; rw [hEq]
        · rw [hMapTetFinset, hRepTauImage S_star τ_M hInj_τM _ (q_M v) hqv_mem,
            ht₀_tau, hSing_qM v, hSingErase]

  
  have hFaceTrans : ∀ (M : ZHCombMan3)
      (π_M : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (σ_M : (Fin K.n → ℝ) → (Fin M.n → ℝ))
      (τ_M : Fin M.n → Finset (Fin K.n))
      (q_M : Fin K.n → Fin M.n)
      (f : Finset (Fin K.n)),
      SdRelState M π_M σ_M τ_M q_M →
      f.card = 3 →
      ¬ (f ⊆ V_fix) →
      f ∉ Set.range τ_M →
      (∃ t₀ ∈ M.tets, singImg f ⊆ (zhTetFinset t₀).image τ_M) →
      ∃ (M' : ZHCombMan3)
        (π' : (Fin M'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
        (σ' : (Fin K.n → ℝ) → (Fin M'.n → ℝ))
        (τ' : Fin M'.n → Finset (Fin K.n))
        (q' : Fin K.n → Fin M'.n),
        SdRelState M' π' σ' τ' q' ∧
        Set.range τ' = insert f (Set.range τ_M) ∧
        (∀ S : Finset (Finset (Fin K.n)),
          (∃ t' ∈ M'.tets, (zhTetFinset t').image τ' = S) ↔
            ((¬ (singImg f ⊆ S) ∧
              ∃ t ∈ M.tets, (zhTetFinset t).image τ_M = S) ∨
             (∃ S₀ : Finset (Finset (Fin K.n)),
              (∃ t ∈ M.tets, (zhTetFinset t).image τ_M = S₀) ∧
              singImg f ⊆ S₀ ∧
              ∃ v ∈ f, S = insert f (S₀.erase ({v} : Finset (Fin K.n)))))) := by
    intro M π_M σ_M τ_M q_M f hState hf_card hf_act hf_notRange ⟨t₀, ht₀, ht₀_sub⟩
    have hFC1_M : IsFC1CombMan3 M := hState.1
    have hInj_τM : Function.Injective τ_M := hState.2.2.2.2.2.2.2.1
    have hSing_qM : ∀ z : Fin K.n, τ_M (q_M z) = {z} := hState.2.2.2.2.2.2.2.2.2.1
    have hParent_M := hState.2.2.2.2.2.2.2.2.2.2.1
    have hFixed_M := hState.2.2.2.2.2.2.2.2.2.2.2
    have hInj_qM : Function.Injective q_M := by
      intro x y hxy
      have hEq : ({x} : Finset (Fin K.n)) = {y} := by
        rw [← hSing_qM x, ← hSing_qM y, hxy]
      exact hSingInj hEq
    rcases Finset.card_eq_three.mp hf_card with ⟨a, b, c, hab, hac, hbc, rfl⟩
    let qa := q_M a
    let qb := q_M b
    let qc := q_M c
    have hqab : qa ≠ qb := fun h => hab (hInj_qM h)
    have hqbc : qb ≠ qc := fun h => hbc (hInj_qM h)
    have hqca : qc ≠ qa := fun h => hac (hInj_qM h).symm
    have hFaceSubIff : ∀ t : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
        ({qa, qb, qc} : Finset (Fin M.n)) ⊆ zhTetFinset t ↔
          singImg ({a, b, c} : Finset (Fin K.n)) ⊆ (zhTetFinset t).image τ_M := by
      intro t
      rw [← hImgSubIff hInj_τM]
      have hImgEq : ({qa, qb, qc} : Finset (Fin M.n)).image τ_M =
          singImg ({a, b, c} : Finset (Fin K.n)) := by
        simp only [singImg, qa, qb, qc, Finset.image_insert, Finset.image_singleton, hSing_qM]
      rw [hImgEq]
    have ht₀_q : ({qa, qb, qc} : Finset (Fin M.n)) ⊆ zhTetFinset t₀ :=
      (hFaceSubIff t₀).mpr ht₀_sub
    have hf_tet : ∃ t₀_k ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t₀_k := by
      obtain ⟨t₀_k, ht₀_k, hSub⟩ := hParent_M t₀ ht₀
      refine ⟨t₀_k, ht₀_k, ?_⟩
      intro z hz
      have hqz : q_M z ∈ ({qa, qb, qc} : Finset (Fin M.n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with hza | hzb | hzc
        · subst z; left; rfl
        · subst z; right; left; rfl
        · subst z; right; right; rfl
      have hSingSubT := hSub (q_M z) (ht₀_q hqz)
      rw [hSing_qM z, Finset.singleton_subset_iff] at hSingSubT
      exact hSingSubT
    have hStep := hFaceStep M qa qb qc hFC1_M hqab hqbc hqca ⟨t₀, ht₀, ht₀_q⟩
    dsimp only at hStep
    rcases hStep with ⟨hFC1_M', ⟨σ₃, hCont_σ₃, hMaps_π₃, hMaps_σ₃, hLeft_σ₃, hRight_σ₃⟩, hBdry_π₃⟩
    let tets' : List (Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)) :=
      M.tets.flatMap (fun t =>
        if ({qa, qb, qc} : Finset (Fin M.n)) ⊆ zhTetFinset t then
          [fc1iMapTet4 (fc1iRepVert qa) t,
           fc1iMapTet4 (fc1iRepVert qb) t,
           fc1iMapTet4 (fc1iRepVert qc) t]
        else
          [fc1iMapTet4 Fin.castSucc t])
    let M' : ZHCombMan3 := { n := M.n + 1, tets := tets' }
    let π₃ := fc1spgPiStep qa qb qc
    let f₀ : Finset (Fin K.n) := {a, b, c}
    let τ' : Fin (M.n + 1) → Finset (Fin K.n) := Fin.lastCases f₀ τ_M
    let q' : Fin K.n → Fin (M.n + 1) := fun z => (q_M z).castSucc
    have hf_ne : f₀.Nonempty := Finset.insert_nonempty a {b, c}
    have hπ_cast : ∀ u : Fin M.n, π₃ (Pi.single u.castSucc 1) = Pi.single u 1 := by
      intro u; ext i
      let eu : Fin (M.n + 1) → ℝ := Pi.single u.castSucc 1
      let eu0 : Fin M.n → ℝ := Pi.single u 1
      let eqa : Fin M.n → ℝ := Pi.single qa 1
      let eqb : Fin M.n → ℝ := Pi.single qb 1
      let eqc : Fin M.n → ℝ := Pi.single qc 1
      change ((∑ v : Fin M.n, eu v.castSucc • (Pi.single v 1 : Fin M.n → ℝ)) +
        eu (Fin.last M.n) • ((1 / 3 : ℝ) • (eqa + eqb + eqc))) i = eu0 i
      have hne : Fin.last M.n ≠ u.castSucc := (Fin.castSucc_ne_last u).symm
      dsimp only [eu, eu0]
      rw [Pi.single_eq_of_ne hne, zero_smul, add_zero]
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, Fin.castSucc_inj, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single u]
      · simp only [↓reduceIte]
      · intro v _ hvu
        simp only [hvu, ↓reduceIte, ite_self]
      · intro hu; exact False.elim (hu (Finset.mem_univ u))
    have hπ_last : π₃ (Pi.single (Fin.last M.n) 1) =
        ∑ z ∈ f₀, ((1 : ℝ) / (f₀.card : ℝ)) • Pi.single (q_M z) 1 := by
      have habc_not : a ∉ ({b, c} : Finset (Fin K.n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac⟩
      have hbc_not : b ∉ ({c} : Finset (Fin K.n)) := by simp [hbc]
      rw [hf_card]
      dsimp only [f₀]
      rw [Finset.sum_insert habc_not, Finset.sum_insert hbc_not, Finset.sum_singleton]
      ext i
      let eL : Fin (M.n + 1) → ℝ := Pi.single (Fin.last M.n) 1
      let eqa : Fin M.n → ℝ := Pi.single qa 1
      let eqb : Fin M.n → ℝ := Pi.single qb 1
      let eqc : Fin M.n → ℝ := Pi.single qc 1
      change ((∑ v : Fin M.n, eL v.castSucc • (Pi.single v 1 : Fin M.n → ℝ)) +
        eL (Fin.last M.n) • ((1 / 3 : ℝ) • (eqa + eqb + eqc))) i =
        (((1 : ℝ) / (3 : ℝ)) • eqa + (((1 : ℝ) / (3 : ℝ)) • eqb + ((1 : ℝ) / (3 : ℝ)) • eqc)) i
      have hSum0 : (∑ v : Fin M.n, eL v.castSucc • (Pi.single v 1 : Fin M.n → ℝ)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro v _
        dsimp only [eL]
        rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last v), zero_smul]
      dsimp only [eL] at hSum0 ⊢
      rw [hSum0, zero_add, Pi.single_eq_same, one_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hParent' : ∀ t' ∈ tets', ∃ t₀_k ∈ K.tets, ∀ v' ∈ zhTetFinset t',
        τ' v' ⊆ zhTetFinset t₀_k := by
      intro t' ht'
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_in⟩
      obtain ⟨t₀_k, ht₀_k, hSub⟩ := hParent_M t ht
      refine ⟨t₀_k, ht₀_k, ?_⟩
      by_cases hAct : ({qa, qb, qc} : Finset (Fin M.n)) ⊆ zhTetFinset t
      · simp only [hAct, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
        have hf_sub_tk : f₀ ⊆ zhTetFinset t₀_k := by
          intro z hz
          have hqz : q_M z ∈ ({qa, qb, qc} : Finset (Fin M.n)) := by
            simp only [f₀, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with hza | hzb | hzc
            · subst z; left; rfl
            · subst z; right; left; rfl
            · subst z; right; right; rfl
          have hSingSubT := hSub (q_M z) (hAct hqz)
          rw [hSing_qM z, Finset.singleton_subset_iff] at hSingSubT
          exact hSingSubT
        have hu_mem : ∃ u ∈ zhTetFinset t, t' = fc1iMapTet4 (fc1iRepVert u) t := by
          rcases ht'_in with rfl | rfl | rfl
          · exact ⟨qa, hAct (by simp), rfl⟩
          · exact ⟨qb, hAct (by simp), rfl⟩
          · exact ⟨qc, hAct (by simp), rfl⟩
        rcases hu_mem with ⟨u, hu, rfl⟩
        intro v' hv'
        have hImgMem : τ' v' ∈ (zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t)).image τ' :=
          Finset.mem_image_of_mem τ' hv'
        rw [hMapTetFinset, hRepTauImage f₀ τ_M hInj_τM _ u hu] at hImgMem
        rcases Finset.mem_insert.mp hImgMem with hvf | hRem
        · rw [hvf]; exact hf_sub_tk
        · rcases Finset.mem_image.mp (Finset.erase_subset _ _ hRem) with ⟨x, hx, hEqx⟩
          rw [← hEqx]; exact hSub x hx
      · simp only [hAct, ↓reduceIte, List.mem_singleton] at ht'_in
        subst ht'_in
        intro v' hv'
        rw [hMapTetFinset] at hv'
        rcases Finset.mem_image.mp hv' with ⟨u, hu, rfl⟩
        dsimp only [τ']
        rw [Fin.lastCases_castSucc]
        exact hSub u hu
    have hFixed' : ∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix →
        ((q_M t₀_k.1).castSucc, (q_M t₀_k.2.1).castSucc,
         (q_M t₀_k.2.2.1).castSucc, (q_M t₀_k.2.2.2).castSucc) ∈ tets' := by
      intro t₀_k ht₀_k hSubV
      have htMem : fc1iMapTet4 q_M t₀_k ∈ M.tets := hFixed_M t₀_k ht₀_k hSubV
      have hNotAct : ¬ (({qa, qb, qc} : Finset (Fin M.n)) ⊆
          zhTetFinset (fc1iMapTet4 q_M t₀_k)) := by
        rw [hFaceSubIff]
        intro hSubSing
        rw [hMapTetFinset, Finset.image_image] at hSubSing
        have hfn : τ_M ∘ q_M = fun z => ({z} : Finset (Fin K.n)) := funext hSing_qM
        rw [hfn, hSingSub] at hSubSing
        exact hf_act (Finset.Subset.trans hSubSing hSubV)
      refine List.mem_flatMap.mpr ⟨fc1iMapTet4 q_M t₀_k, htMem, ?_⟩
      simp only [hNotAct, ↓reduceIte, List.mem_singleton]
      rfl
    obtain ⟨hState', hRange'⟩ := hLiftCommon M π_M σ_M τ_M q_M tets' π₃ σ₃ f₀ hState
      hFC1_M' hCont_σ₃ hMaps_π₃ hMaps_σ₃ hLeft_σ₃ hRight_σ₃ hBdry_π₃
      hf_ne hf_tet hf_notRange hπ_cast hπ_last hParent' hFixed'
    refine ⟨M', π_M.comp π₃, σ₃ ∘ σ_M, τ', q', hState', hRange', ?_⟩
    intro S
    constructor
    · rintro ⟨t', ht', rfl⟩
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_in⟩
      by_cases hAct : ({qa, qb, qc} : Finset (Fin M.n)) ⊆ zhTetFinset t
      · simp only [hAct, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
        right
        refine ⟨(zhTetFinset t).image τ_M, ⟨t, ht, rfl⟩, (hFaceSubIff t).mp hAct, ?_⟩
        rcases ht'_in with rfl | rfl | rfl
        · refine ⟨a, by simp, ?_⟩
          rw [hMapTetFinset, hRepTauImage f₀ τ_M hInj_τM _ qa (hAct (by simp)), hSing_qM a]
        · refine ⟨b, by simp, ?_⟩
          rw [hMapTetFinset, hRepTauImage f₀ τ_M hInj_τM _ qb (hAct (by simp)), hSing_qM b]
        · refine ⟨c, by simp, ?_⟩
          rw [hMapTetFinset, hRepTauImage f₀ τ_M hInj_τM _ qc (hAct (by simp)), hSing_qM c]
      · simp only [hAct, ↓reduceIte, List.mem_singleton] at ht'_in
        subst ht'_in
        left
        rw [hMapTetFinset, hCastTauImage f₀ τ_M]
        exact ⟨mt (hFaceSubIff t).mpr hAct, t, ht, rfl⟩
    · rintro (⟨hNotSub, t, ht, rfl⟩ | ⟨S₀, ⟨t, ht, rfl⟩, hSubS, v, hv, rfl⟩)
      · have hNotAct : ¬ (({qa, qb, qc} : Finset (Fin M.n)) ⊆ zhTetFinset t) :=
          mt (hFaceSubIff t).mp hNotSub
        refine ⟨fc1iMapTet4 Fin.castSucc t, ?_, ?_⟩
        · refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
          simp only [hNotAct, ↓reduceIte, List.mem_singleton]
        · rw [hMapTetFinset, hCastTauImage f₀ τ_M]
      · have hAct : ({qa, qb, qc} : Finset (Fin M.n)) ⊆ zhTetFinset t :=
          (hFaceSubIff t).mpr hSubS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hva | hvb | hvc
        · subst v
          refine ⟨fc1iMapTet4 (fc1iRepVert qa) t, ?_, ?_⟩
          · refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
            simp [hAct]
          · rw [hMapTetFinset, hRepTauImage f₀ τ_M hInj_τM _ qa (hAct (by simp)), hSing_qM a]
        · subst v
          refine ⟨fc1iMapTet4 (fc1iRepVert qb) t, ?_, ?_⟩
          · refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
            simp [hAct]
          · rw [hMapTetFinset, hRepTauImage f₀ τ_M hInj_τM _ qb (hAct (by simp)), hSing_qM b]
        · subst v
          refine ⟨fc1iMapTet4 (fc1iRepVert qc) t, ?_, ?_⟩
          · refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
            simp [hAct]
          · rw [hMapTetFinset, hRepTauImage f₀ τ_M hInj_τM _ qc (hAct (by simp)), hSing_qM c]

  
  have hEdgeTrans : ∀ (M : ZHCombMan3)
      (π_M : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (σ_M : (Fin K.n → ℝ) → (Fin M.n → ℝ))
      (τ_M : Fin M.n → Finset (Fin K.n))
      (q_M : Fin K.n → Fin M.n)
      (e : Finset (Fin K.n)),
      SdRelState M π_M σ_M τ_M q_M →
      e.card = 2 →
      ¬ (e ⊆ V_fix) →
      e ∉ Set.range τ_M →
      (∃ t₀ ∈ M.tets, singImg e ⊆ (zhTetFinset t₀).image τ_M) →
      ∃ (M' : ZHCombMan3)
        (π' : (Fin M'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
        (σ' : (Fin K.n → ℝ) → (Fin M'.n → ℝ))
        (τ' : Fin M'.n → Finset (Fin K.n))
        (q' : Fin K.n → Fin M'.n),
        SdRelState M' π' σ' τ' q' ∧
        Set.range τ' = insert e (Set.range τ_M) ∧
        (∀ S : Finset (Finset (Fin K.n)),
          (∃ t' ∈ M'.tets, (zhTetFinset t').image τ' = S) ↔
            ((¬ (singImg e ⊆ S) ∧
              ∃ t ∈ M.tets, (zhTetFinset t).image τ_M = S) ∨
             (∃ S₀ : Finset (Finset (Fin K.n)),
              (∃ t ∈ M.tets, (zhTetFinset t).image τ_M = S₀) ∧
              singImg e ⊆ S₀ ∧
              ∃ v ∈ e, S = insert e (S₀.erase ({v} : Finset (Fin K.n)))))) := by
    intro M π_M σ_M τ_M q_M e hState he_card he_act he_notRange ⟨t₀, ht₀, ht₀_sub⟩
    have hFC1_M : IsFC1CombMan3 M := hState.1
    have hInj_τM : Function.Injective τ_M := hState.2.2.2.2.2.2.2.1
    have hSing_qM : ∀ z : Fin K.n, τ_M (q_M z) = {z} := hState.2.2.2.2.2.2.2.2.2.1
    have hParent_M := hState.2.2.2.2.2.2.2.2.2.2.1
    have hFixed_M := hState.2.2.2.2.2.2.2.2.2.2.2
    have hInj_qM : Function.Injective q_M := by
      intro x y hxy
      have hEq : ({x} : Finset (Fin K.n)) = {y} := by
        rw [← hSing_qM x, ← hSing_qM y, hxy]
      exact hSingInj hEq
    rcases Finset.card_eq_two.mp he_card with ⟨a, b, hab, rfl⟩
    let qa := q_M a
    let qb := q_M b
    have hqab : qa ≠ qb := fun h => hab (hInj_qM h)
    have hEdgeSubIff : ∀ t : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
        (qa ∈ zhTetFinset t ∧ qb ∈ zhTetFinset t) ↔
          singImg ({a, b} : Finset (Fin K.n)) ⊆ (zhTetFinset t).image τ_M := by
      intro t
      have hPairSub : (qa ∈ zhTetFinset t ∧ qb ∈ zhTetFinset t) ↔
          ({qa, qb} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
        constructor
        · rintro ⟨ha, hb⟩ x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · intro h
          exact ⟨h (by simp), h (by simp)⟩
      rw [hPairSub, ← hImgSubIff hInj_τM]
      have hImgEq : ({qa, qb} : Finset (Fin M.n)).image τ_M =
          singImg ({a, b} : Finset (Fin K.n)) := by
        simp only [singImg, qa, qb, Finset.image_insert, Finset.image_singleton, hSing_qM]
      rw [hImgEq]
    have ht₀_q : qa ∈ zhTetFinset t₀ ∧ qb ∈ zhTetFinset t₀ :=
      (hEdgeSubIff t₀).mpr ht₀_sub
    have he_tet : ∃ t₀_k ∈ K.tets, ({a, b} : Finset (Fin K.n)) ⊆ zhTetFinset t₀_k := by
      obtain ⟨t₀_k, ht₀_k, hSub⟩ := hParent_M t₀ ht₀
      refine ⟨t₀_k, ht₀_k, ?_⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hza | hzb
      · subst z; have h1 := hSub qa ht₀_q.1; rwa [hSing_qM a, Finset.singleton_subset_iff] at h1
      · subst z; have h2 := hSub qb ht₀_q.2; rwa [hSing_qM b, Finset.singleton_subset_iff] at h2
    have hLamMem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    have hStep := hEdgeBisect M qa qb (1 / 2) hFC1_M hqab ⟨t₀, ht₀, ht₀_q⟩ hLamMem
    dsimp only at hStep
    rcases hStep with ⟨hFC1_M', ⟨σ₂, hCont_σ₂, hMaps_π₂, hMaps_σ₂, hLeft_σ₂, hRight_σ₂⟩,
      hBdry_π₂, _⟩
    let tets' : List (Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)) :=
      M.tets.flatMap (fun t =>
        if qa ∈ zhTetFinset t ∧ qb ∈ zhTetFinset t then
          [fc1iMapTet4 (fc1iRepVert qb) t, fc1iMapTet4 (fc1iRepVert qa) t]
        else
          [fc1iMapTet4 Fin.castSucc t])
    let M' : ZHCombMan3 := { n := M.n + 1, tets := tets' }
    let π₂_lin : (Fin (M.n + 1) → ℝ) →ₗ[ℝ] (Fin M.n → ℝ) := {
      toFun := fun w i =>
        w i.castSucc + w (Fin.last M.n) *
          (if i = qa then 1 - (1 / 2 : ℝ) else if i = qb then (1 / 2 : ℝ) else 0)
      map_add' := fun x y => by ext i; simp only [Pi.add_apply]; ring
      map_smul' := fun r x => by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    }
    let e₀ : Finset (Fin K.n) := {a, b}
    let τ' : Fin (M.n + 1) → Finset (Fin K.n) := Fin.lastCases e₀ τ_M
    let q' : Fin K.n → Fin (M.n + 1) := fun z => (q_M z).castSucc
    have he_ne : e₀.Nonempty := Finset.insert_nonempty a {b}
    have hπ_cast : ∀ u : Fin M.n, π₂_lin (Pi.single u.castSucc 1) = Pi.single u 1 := by
      intro u; ext i
      let eu : Fin (M.n + 1) → ℝ := Pi.single u.castSucc 1
      let eu0 : Fin M.n → ℝ := Pi.single u 1
      change eu i.castSucc + eu (Fin.last M.n) *
          (if i = qa then 1 - (1 / 2 : ℝ) else if i = qb then (1 / 2 : ℝ) else 0) = eu0 i
      have hne : Fin.last M.n ≠ u.castSucc := (Fin.castSucc_ne_last u).symm
      simp only [eu, eu0, Pi.single_apply, Fin.castSucc_inj, hne, ↓reduceIte, zero_mul, add_zero]
    have hπ_last : π₂_lin (Pi.single (Fin.last M.n) 1) =
        ∑ z ∈ e₀, ((1 : ℝ) / (e₀.card : ℝ)) • Pi.single (q_M z) 1 := by
      have hab_not : a ∉ ({b} : Finset (Fin K.n)) := by simp [hab]
      rw [he_card]
      dsimp only [e₀]
      rw [Finset.sum_insert hab_not, Finset.sum_singleton]
      ext i
      let eL : Fin (M.n + 1) → ℝ := Pi.single (Fin.last M.n) 1
      let eqa : Fin M.n → ℝ := Pi.single qa 1
      let eqb : Fin M.n → ℝ := Pi.single qb 1
      change eL i.castSucc + eL (Fin.last M.n) *
          (if i = qa then 1 - (1 / 2 : ℝ) else if i = qb then (1 / 2 : ℝ) else 0) =
        (((1 : ℝ) / (2 : ℝ)) • eqa + ((1 : ℝ) / (2 : ℝ)) • eqb) i
      dsimp only [eL, eqa, eqb]
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i), Pi.single_eq_same, zero_add, one_mul]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      by_cases hia : i = qa
      · subst hia; simp only [↓reduceIte, hqab]; norm_num
      · by_cases hib : i = qb
        · subst hib; simp only [hia, ↓reduceIte]; norm_num
        · simp only [hia, hib, ↓reduceIte]; norm_num
    have hParent' : ∀ t' ∈ tets', ∃ t₀_k ∈ K.tets, ∀ v' ∈ zhTetFinset t',
        τ' v' ⊆ zhTetFinset t₀_k := by
      intro t' ht'
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_in⟩
      obtain ⟨t₀_k, ht₀_k, hSub⟩ := hParent_M t ht
      refine ⟨t₀_k, ht₀_k, ?_⟩
      by_cases hAct : qa ∈ zhTetFinset t ∧ qb ∈ zhTetFinset t
      · simp only [hAct, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
        have he_sub_tk : e₀ ⊆ zhTetFinset t₀_k := by
          intro z hz
          simp only [e₀, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hza | hzb
          · subst z; have h1 := hSub qa hAct.1; rwa [hSing_qM a, Finset.singleton_subset_iff] at h1
          · subst z; have h2 := hSub qb hAct.2; rwa [hSing_qM b, Finset.singleton_subset_iff] at h2
        have hu_mem : ∃ u ∈ zhTetFinset t, t' = fc1iMapTet4 (fc1iRepVert u) t := by
          rcases ht'_in with rfl | rfl
          · exact ⟨qb, hAct.2, rfl⟩
          · exact ⟨qa, hAct.1, rfl⟩
        rcases hu_mem with ⟨u, hu, rfl⟩
        intro v' hv'
        have hImgMem : τ' v' ∈ (zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t)).image τ' :=
          Finset.mem_image_of_mem τ' hv'
        rw [hMapTetFinset, hRepTauImage e₀ τ_M hInj_τM _ u hu] at hImgMem
        rcases Finset.mem_insert.mp hImgMem with hve | hRem
        · rw [hve]; exact he_sub_tk
        · rcases Finset.mem_image.mp (Finset.erase_subset _ _ hRem) with ⟨x, hx, hEqx⟩
          rw [← hEqx]; exact hSub x hx
      · simp only [hAct, ↓reduceIte, List.mem_singleton] at ht'_in
        subst ht'_in
        intro v' hv'
        rw [hMapTetFinset] at hv'
        rcases Finset.mem_image.mp hv' with ⟨u, hu, rfl⟩
        dsimp only [τ']
        rw [Fin.lastCases_castSucc]
        exact hSub u hu
    have hFixed' : ∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix →
        ((q_M t₀_k.1).castSucc, (q_M t₀_k.2.1).castSucc,
         (q_M t₀_k.2.2.1).castSucc, (q_M t₀_k.2.2.2).castSucc) ∈ tets' := by
      intro t₀_k ht₀_k hSubV
      have htMem : fc1iMapTet4 q_M t₀_k ∈ M.tets := hFixed_M t₀_k ht₀_k hSubV
      have hNotAct : ¬ (qa ∈ zhTetFinset (fc1iMapTet4 q_M t₀_k) ∧
          qb ∈ zhTetFinset (fc1iMapTet4 q_M t₀_k)) := by
        rw [hEdgeSubIff]
        intro hSubSing
        rw [hMapTetFinset, Finset.image_image] at hSubSing
        have hfn : τ_M ∘ q_M = fun z => ({z} : Finset (Fin K.n)) := funext hSing_qM
        rw [hfn, hSingSub] at hSubSing
        exact he_act (Finset.Subset.trans hSubSing hSubV)
      refine List.mem_flatMap.mpr ⟨fc1iMapTet4 q_M t₀_k, htMem, ?_⟩
      simp only [hNotAct, ↓reduceIte, List.mem_singleton]
      rfl
    obtain ⟨hState', hRange'⟩ := hLiftCommon M π_M σ_M τ_M q_M tets' π₂_lin σ₂ e₀ hState
      hFC1_M' hCont_σ₂ hMaps_π₂ hMaps_σ₂ hLeft_σ₂ hRight_σ₂ hBdry_π₂
      he_ne he_tet he_notRange hπ_cast hπ_last hParent' hFixed'
    refine ⟨M', π_M.comp π₂_lin, σ₂ ∘ σ_M, τ', q', hState', hRange', ?_⟩
    intro S
    constructor
    · rintro ⟨t', ht', rfl⟩
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_in⟩
      by_cases hAct : qa ∈ zhTetFinset t ∧ qb ∈ zhTetFinset t
      · simp only [hAct, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
        right
        refine ⟨(zhTetFinset t).image τ_M, ⟨t, ht, rfl⟩, (hEdgeSubIff t).mp hAct, ?_⟩
        rcases ht'_in with rfl | rfl
        · refine ⟨b, by simp, ?_⟩
          rw [hMapTetFinset, hRepTauImage e₀ τ_M hInj_τM _ qb hAct.2, hSing_qM b]
        · refine ⟨a, by simp, ?_⟩
          rw [hMapTetFinset, hRepTauImage e₀ τ_M hInj_τM _ qa hAct.1, hSing_qM a]
      · simp only [hAct, ↓reduceIte, List.mem_singleton] at ht'_in
        subst ht'_in
        left
        rw [hMapTetFinset, hCastTauImage e₀ τ_M]
        exact ⟨mt (hEdgeSubIff t).mpr hAct, t, ht, rfl⟩
    · rintro (⟨hNotSub, t, ht, rfl⟩ | ⟨S₀, ⟨t, ht, rfl⟩, hSubS, v, hv, rfl⟩)
      · have hNotAct : ¬ (qa ∈ zhTetFinset t ∧ qb ∈ zhTetFinset t) :=
          mt (hEdgeSubIff t).mp hNotSub
        refine ⟨fc1iMapTet4 Fin.castSucc t, ?_, ?_⟩
        · refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
          simp only [hNotAct, ↓reduceIte, List.mem_singleton]
        · rw [hMapTetFinset, hCastTauImage e₀ τ_M]
      · have hAct : qa ∈ zhTetFinset t ∧ qb ∈ zhTetFinset t :=
          (hEdgeSubIff t).mpr hSubS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hva | hvb
        · subst v
          refine ⟨fc1iMapTet4 (fc1iRepVert qa) t, ?_, ?_⟩
          · refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
            simp [hAct]
          · rw [hMapTetFinset, hRepTauImage e₀ τ_M hInj_τM _ qa hAct.1, hSing_qM a]
        · subst v
          refine ⟨fc1iMapTet4 (fc1iRepVert qb) t, ?_, ?_⟩
          · refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
            simp [hAct]
          · rw [hMapTetFinset, hRepTauImage e₀ τ_M hInj_τM _ qb hAct.2, hSing_qM b]

  
  
  let τ₀ : Fin K.n → Finset (Fin K.n) := fun z => {z}
  have hState₀ : SdRelState K LinearMap.id id τ₀ id := by
    refine ⟨hFC1_K, continuous_id, Set.mapsTo_id _, Set.mapsTo_id _,
      fun _ _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, hSingInj, ?_,
      fun _ => rfl, ?_, ?_⟩
    · intro v
      obtain ⟨t₀_k, ht₀_k, hv⟩ := hCover_K v
      exact ⟨Finset.singleton_nonempty v,
        ⟨t₀_k, ht₀_k, Finset.singleton_subset_iff.mpr hv⟩,
        (hBarySing v).symm⟩
    · intro t ht
      exact ⟨t, ht, fun v hv => Finset.singleton_subset_iff.mpr hv⟩
    · intro t₀_k ht₀_k _
      exact ht₀_k

  
  have hPass1 : ∀ (L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n)),
      (L.map zhTetFinset).Nodup →
      (∀ t ∈ L, t ∈ K.tets ∧ ¬ (zhTetFinset t ⊆ V_fix)) →
      ∃ (M : ZHCombMan3)
        (π_M : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
        (σ_M : (Fin K.n → ℝ) → (Fin M.n → ℝ))
        (τ_M : Fin M.n → Finset (Fin K.n))
        (q_M : Fin K.n → Fin M.n),
        SdRelState M π_M σ_M τ_M q_M ∧
        (∀ t₀_k ∈ K.tets, t₀_k ∉ L →
          (q_M t₀_k.1, q_M t₀_k.2.1, q_M t₀_k.2.2.1, q_M t₀_k.2.2.2) ∈ M.tets) ∧
        (∀ s : Finset (Fin K.n),
          s ∈ Set.range τ_M ↔ ((∃ z : Fin K.n, s = {z}) ∨ (∃ t ∈ L, s = zhTetFinset t))) ∧
        (∀ S : Finset (Finset (Fin K.n)),
          (∃ t ∈ M.tets, (zhTetFinset t).image τ_M = S) ↔
            ((∃ t₀_k ∈ K.tets, t₀_k ∉ L ∧ S = singImg (zhTetFinset t₀_k)) ∨
             (∃ t₀_k ∈ L, ∃ v ∈ zhTetFinset t₀_k,
              S = insert (zhTetFinset t₀_k) (singImg ((zhTetFinset t₀_k).erase v))))) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      refine ⟨K, LinearMap.id, id, τ₀, id, hState₀, fun t₀_k ht₀_k _ => ht₀_k, ?_, ?_⟩
      · intro s
        simp only [Set.mem_range, τ₀, List.not_mem_nil, false_and, exists_false, or_false]
        exact ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩
      · intro S
        simp only [List.not_mem_nil, not_false_eq_true, true_and, false_and, exists_false, or_false]
        exact ⟨fun ⟨t, ht, hEq⟩ => ⟨t, ht, hEq.symm⟩, fun ⟨t, ht, hEq⟩ => ⟨t, ht, hEq.symm⟩⟩
    | cons t_star L' ih =>
      intro hNdL hSubL
      rw [List.map_cons, List.nodup_cons] at hNdL
      rcases hNdL with ⟨hNotMemMap, hNdL'⟩
      have ht_star_info := hSubL t_star List.mem_cons_self
      have hSubL' : ∀ t ∈ L', t ∈ K.tets ∧ ¬ (zhTetFinset t ⊆ V_fix) :=
        fun t ht => hSubL t (List.mem_cons_of_mem t_star ht)
      obtain ⟨M, π_M, σ_M, τ_M, q_M, hStateM, hUntouchedM, hRangeM, hTetsM⟩ := ih hNdL' hSubL'
      have ht_not_L' : t_star ∉ L' := fun h => hNotMemMap (List.mem_map_of_mem h)
      have ht_notRange : zhTetFinset t_star ∉ Set.range τ_M := by
        rw [hRangeM]
        rintro (⟨z, hz⟩ | ⟨t, ht, hEq⟩)
        · have h4 := hCard4_K t_star ht_star_info.1
          rw [hz, Finset.card_singleton] at h4
          omega
        · exact hNotMemMap (List.mem_map.mpr ⟨t, ht, hEq.symm⟩)
      have ht₀_in_M := hUntouchedM t_star ht_star_info.1 ht_not_L'
      obtain ⟨M', π', σ', τ', q', hState', hPersist', hRange', hTets'⟩ :=
        hTetTrans M π_M σ_M τ_M q_M t_star hStateM ht_star_info.1 ht_star_info.2 ht_notRange ht₀_in_M
      refine ⟨M', π', σ', τ', q', hState', ?_, ?_, ?_⟩
      · intro t₀_k ht₀_k hNotCons
        rw [List.mem_cons, not_or] at hNotCons
        have hNeSet : zhTetFinset t₀_k ≠ zhTetFinset t_star :=
          fun hEq => hNotCons.1 (hTetInj_K ht₀_k ht_star_info.1 hEq)
        exact hPersist' t₀_k ht₀_k hNeSet (hUntouchedM t₀_k ht₀_k hNotCons.2)
      · intro s
        rw [hRange', Set.mem_insert_iff, hRangeM s]
        constructor
        · rintro (rfl | ⟨z, rfl⟩ | ⟨t, ht, rfl⟩)
          · right; exact ⟨t_star, List.mem_cons_self, rfl⟩
          · left; exact ⟨z, rfl⟩
          · right; exact ⟨t, List.mem_cons_of_mem t_star ht, rfl⟩
        · rintro (⟨z, rfl⟩ | ⟨t, ht, rfl⟩)
          · right; left; exact ⟨z, rfl⟩
          · rcases List.mem_cons.mp ht with rfl | ht'
            · left; rfl
            · right; right; exact ⟨t, ht', rfl⟩
      · intro S
        rw [hTets' S, hTetsM S]
        constructor
        · rintro (⟨hNeS, (⟨t₀_k, ht₀_k, hNotL', rfl⟩ | ⟨t₀_k, htL', v, hv, rfl⟩)⟩ | ⟨v, hv, rfl⟩)
          · left
            have hNeT : t₀_k ≠ t_star := fun h => hNeS (h ▸ rfl)
            exact ⟨t₀_k, ht₀_k, List.not_mem_cons_of_ne_of_not_mem hNeT hNotL', rfl⟩
          · right
            exact ⟨t₀_k, List.mem_cons_of_mem t_star htL', v, hv, rfl⟩
          · right
            exact ⟨t_star, List.mem_cons_self, v, hv, rfl⟩
        · rintro (⟨t₀_k, ht₀_k, hNotCons, rfl⟩ | ⟨t₀_k, htCons, v, hv, rfl⟩)
          · rw [List.mem_cons, not_or] at hNotCons
            left
            refine ⟨?_, Or.inl ⟨t₀_k, ht₀_k, hNotCons.2, rfl⟩⟩
            intro hEq
            exact hNotCons.1 (hTetInj_K ht₀_k ht_star_info.1 (hSingImgInj hEq))
          · rcases List.mem_cons.mp htCons with rfl | htL'
            · right; exact ⟨v, hv, rfl⟩
            · left
              refine ⟨?_, Or.inr ⟨t₀_k, htL', v, hv, rfl⟩⟩
              intro hEq
              have hMemSing : zhTetFinset t₀_k ∈ singImg (zhTetFinset t_star) :=
                hEq ▸ Finset.mem_insert_self _ _
              have hc1 := hSingMemCard hMemSing
              have hc4 := hCard4_K t₀_k (hSubL' t₀_k htL').1
              omega

  let L₄ := K.tets.filter (fun t => !decide (zhTetFinset t ⊆ V_fix))
  have hNd_L4 : (L₄.map zhTetFinset).Nodup :=
    hNd_K.sublist ((List.filter_sublist).map zhTetFinset)
  have hSub_L4 : ∀ t ∈ L₄, t ∈ K.tets ∧ ¬ (zhTetFinset t ⊆ V_fix) := by
    intro t ht
    rw [List.mem_filter] at ht
    exact ⟨ht.1, by simpa using ht.2⟩
  obtain ⟨M₁, π₁, σ₁, τ₁, q₁, hState₁, _, hRange₁_raw, hTets₁_raw⟩ := hPass1 L₄ hNd_L4 hSub_L4
  have hRange₁ : ∀ s : Finset (Fin K.n),
      s ∈ Set.range τ₁ ↔
        ((∃ z : Fin K.n, s = {z}) ∨
         (s.card = 4 ∧ ¬ (s ⊆ V_fix) ∧ ∃ t₀_k ∈ K.tets, s ⊆ zhTetFinset t₀_k)) := by
    intro s
    rw [hRange₁_raw s]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨t, htL4, rfl⟩
      rcases hSub_L4 t htL4 with ⟨htK, htAct⟩
      exact ⟨hCard4_K t htK, htAct, t, htK, Finset.Subset.rfl⟩
    · rintro ⟨hs4, hsAct, t₀_k, ht₀_k, hsSub⟩
      have hsEq : s = zhTetFinset t₀_k :=
        Finset.eq_of_subset_of_card_le hsSub (by rw [hCard4_K t₀_k ht₀_k, hs4])
      subst hsEq
      refine ⟨t₀_k, ?_, rfl⟩
      rw [List.mem_filter]
      exact ⟨ht₀_k, by simpa using hsAct⟩
  have hTets₁ : ∀ S : Finset (Finset (Fin K.n)),
      (∃ t ∈ M₁.tets, (zhTetFinset t).image τ₁ = S) ↔
        ((∃ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix ∧ S = singImg (zhTetFinset t₀_k)) ∨
         (∃ t₀_k ∈ K.tets, ¬ (zhTetFinset t₀_k ⊆ V_fix) ∧
          ∃ f : Finset (Fin K.n), f ⊆ zhTetFinset t₀_k ∧ f.card = 3 ∧
            S = insert (zhTetFinset t₀_k) (singImg f))) := by
    intro S
    rw [hTets₁_raw S]
    refine or_congr ?_ ?_
    · constructor
      · rintro ⟨t₀_k, ht₀_k, hNotL4, rfl⟩
        have hSubV : zhTetFinset t₀_k ⊆ V_fix := by
          by_contra hNotV
          exact hNotL4 (List.mem_filter.mpr ⟨ht₀_k, by simpa using hNotV⟩)
        exact ⟨t₀_k, ht₀_k, hSubV, rfl⟩
      · rintro ⟨t₀_k, ht₀_k, hSubV, rfl⟩
        refine ⟨t₀_k, ht₀_k, ?_, rfl⟩
        rw [List.mem_filter]
        simp [hSubV]
    · constructor
      · rintro ⟨t₀_k, htL4, v, hv, rfl⟩
        rcases hSub_L4 t₀_k htL4 with ⟨htK, htAct⟩
        have hCard4 := hCard4_K t₀_k htK
        have hfPair := (hEraseBij (B := (zhTetFinset t₀_k).erase v) hCard4).mpr ⟨v, hv, rfl⟩
        exact ⟨t₀_k, htK, htAct, (zhTetFinset t₀_k).erase v, hfPair.1, hfPair.2, rfl⟩
      · rintro ⟨t₀_k, htK, htAct, f, hfSub, hf3, rfl⟩
        obtain ⟨v, hv, rfl⟩ := (hEraseBij (hCard4_K t₀_k htK)).mp ⟨hfSub, hf3⟩
        exact ⟨t₀_k, List.mem_filter.mpr ⟨htK, by simpa using htAct⟩, v, hv, rfl⟩

  
  have hPass2 : ∀ (L : List (Finset (Fin K.n))),
      L.Nodup →
      (∀ f ∈ L, f.card = 3 ∧ ¬ (f ⊆ V_fix) ∧ ∃ t ∈ K.tets, f ⊆ zhTetFinset t) →
      ∃ (M : ZHCombMan3)
        (π_M : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
        (σ_M : (Fin K.n → ℝ) → (Fin M.n → ℝ))
        (τ_M : Fin M.n → Finset (Fin K.n))
        (q_M : Fin K.n → Fin M.n),
        SdRelState M π_M σ_M τ_M q_M ∧
        (∀ s : Finset (Fin K.n), s ∈ Set.range τ_M ↔ (s ∈ Set.range τ₁ ∨ s ∈ L)) ∧
        (∀ S : Finset (Finset (Fin K.n)),
          (∃ t ∈ M.tets, (zhTetFinset t).image τ_M = S) ↔
            ((∃ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix ∧ S = singImg (zhTetFinset t₀_k)) ∨
             (∃ t₀_k ∈ K.tets, ¬ (zhTetFinset t₀_k ⊆ V_fix) ∧
              ∃ f : Finset (Fin K.n), f ⊆ zhTetFinset t₀_k ∧ f.card = 3 ∧ f ∉ L ∧
                S = insert (zhTetFinset t₀_k) (singImg f)) ∨
             (∃ t₀_k ∈ K.tets,
              ∃ f : Finset (Fin K.n), f ⊆ zhTetFinset t₀_k ∧ f.card = 3 ∧ f ∈ L ∧
              ∃ v ∈ f, S = insert (zhTetFinset t₀_k) (insert f (singImg (f.erase v)))))) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      refine ⟨M₁, π₁, σ₁, τ₁, q₁, hState₁, ?_, ?_⟩
      · intro s; simp only [List.not_mem_nil, or_false]
      · intro S
        rw [hTets₁ S]
        constructor
        · rintro (h1 | ⟨t₀_k, htK, htAct, f, hfSub, hf3, hS⟩)
          · left; exact h1
          · right; left; exact ⟨t₀_k, htK, htAct, f, hfSub, hf3, List.not_mem_nil, hS⟩
        · rintro (h1 | ⟨t₀_k, htK, htAct, f, hfSub, hf3, _, hS⟩ | ⟨_, _, _, _, _, hNil, _⟩)
          · left; exact h1
          · right; exact ⟨t₀_k, htK, htAct, f, hfSub, hf3, hS⟩
          · exact False.elim (List.not_mem_nil hNil)
    | cons f₀ L' ih =>
      intro hNdL hSubL
      rw [List.nodup_cons] at hNdL
      rcases hNdL with ⟨hf₀_notL', hNdL'⟩
      rcases hSubL f₀ List.mem_cons_self with ⟨hf₀_card, hf₀_act, t_wit, ht_wit, hf₀_sub⟩
      have hSubL' : ∀ f ∈ L', f.card = 3 ∧ ¬ (f ⊆ V_fix) ∧ ∃ t ∈ K.tets, f ⊆ zhTetFinset t :=
        fun f hf => hSubL f (List.mem_cons_of_mem f₀ hf)
      obtain ⟨M, π_M, σ_M, τ_M, q_M, hStateM, hRangeM, hTetsM⟩ := ih hNdL' hSubL'
      have hf₀_notRange : f₀ ∉ Set.range τ_M := by
        rw [hRangeM f₀, hRange₁ f₀]
        rintro ((⟨z, hz⟩ | ⟨h4, _, _⟩) | hMemL')
        · rw [hz, Finset.card_singleton] at hf₀_card; omega
        · omega
        · exact hf₀_notL' hMemL'
      have ht_wit_act : ¬ (zhTetFinset t_wit ⊆ V_fix) :=
        fun hSubV => hf₀_act (Finset.Subset.trans hf₀_sub hSubV)
      obtain ⟨t₀, ht₀, ht₀_eq⟩ := (hTetsM (insert (zhTetFinset t_wit) (singImg f₀))).mpr
        (Or.inr (Or.inl ⟨t_wit, ht_wit, ht_wit_act, f₀, hf₀_sub, hf₀_card, hf₀_notL', rfl⟩))
      have ht₀_sub : singImg f₀ ⊆ (zhTetFinset t₀).image τ_M := by
        rw [ht₀_eq]
        exact Finset.subset_insert _ _
      obtain ⟨M', π', σ', τ', q', hState', hRange', hTets'⟩ :=
        hFaceTrans M π_M σ_M τ_M q_M f₀ hStateM hf₀_card hf₀_act hf₀_notRange ⟨t₀, ht₀, ht₀_sub⟩
      have hNotSubBr1 : ∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix →
          ¬ (singImg f₀ ⊆ singImg (zhTetFinset t₀_k)) := by
        intro t₀_k _ hSubV hSub
        exact hf₀_act (Finset.Subset.trans (hSingSub.mp hSub) hSubV)
      have hSubBr2Iff : ∀ t₀_k ∈ K.tets, ∀ f : Finset (Fin K.n), f.card = 3 →
          (singImg f₀ ⊆ insert (zhTetFinset t₀_k) (singImg f) ↔ f₀ = f) := by
        intro t₀_k ht₀_k f hf3
        constructor
        · intro hSub
          have hf₀_le_f : f₀ ⊆ f := by
            intro z hz
            have hzMem := hSub (Finset.mem_image_of_mem _ hz)
            rcases Finset.mem_insert.mp hzMem with hEqT | hzSing
            · have hc := hCard4_K t₀_k ht₀_k
              rw [← hEqT, Finset.card_singleton] at hc; omega
            · rcases Finset.mem_image.mp hzSing with ⟨w, hw, hwEq⟩
              exact (hSingInj hwEq) ▸ hw
          exact Finset.eq_of_subset_of_card_le hf₀_le_f (by omega)
        · rintro rfl
          exact Finset.subset_insert _ _
      have hNotSubBr3 : ∀ t₀_k ∈ K.tets, ∀ f : Finset (Fin K.n), f.card = 3 → ∀ v ∈ f,
          ¬ (singImg f₀ ⊆ insert (zhTetFinset t₀_k) (insert f (singImg (f.erase v)))) := by
        intro t₀_k ht₀_k f hf3 v hv hSub
        have hf₀_le : f₀ ⊆ f.erase v := by
          intro z hz
          have hzMem := hSub (Finset.mem_image_of_mem _ hz)
          rcases Finset.mem_insert.mp hzMem with hEqT | hz2
          · have hc := hCard4_K t₀_k ht₀_k
            rw [← hEqT, Finset.card_singleton] at hc; omega
          · rcases Finset.mem_insert.mp hz2 with hEqF | hzSing
            · rw [← hEqF, Finset.card_singleton] at hf3; omega
            · rcases Finset.mem_image.mp hzSing with ⟨w, hw, hwEq⟩
              exact (hSingInj hwEq) ▸ hw
        have hCardLe := Finset.card_le_card hf₀_le
        have hCardEr := Finset.card_erase_of_mem hv
        omega
      refine ⟨M', π', σ', τ', q', hState', ?_, ?_⟩
      · intro s
        rw [hRange', Set.mem_insert_iff, hRangeM s, List.mem_cons]
        tauto
      · intro S
        rw [hTets' S]
        constructor
        · rintro (⟨hNotSub, hExM⟩ | ⟨S₀, hExM, hSubS₀, v, hv, rfl⟩)
          · rcases (hTetsM S).mp hExM with
              (⟨t₀_k, htK, hSubV, rfl⟩ |
               ⟨t₀_k, htK, htAct, f, hfSub, hf3, hfNotL', rfl⟩ |
               ⟨t₀_k, htK, f, hfSub, hf3, hfL', w, hw, rfl⟩)
            · left; exact ⟨t₀_k, htK, hSubV, rfl⟩
            · right; left
              have hne : f ≠ f₀ := fun h => hNotSub (h ▸ Finset.subset_insert _ _)
              exact ⟨t₀_k, htK, htAct, f, hfSub, hf3,
                List.not_mem_cons_of_ne_of_not_mem hne hfNotL', rfl⟩
            · right; right
              exact ⟨t₀_k, htK, f, hfSub, hf3, List.mem_cons_of_mem f₀ hfL', w, hw, rfl⟩
          · rcases (hTetsM S₀).mp hExM with
              (⟨t₀_k, htK, hSubV, rfl⟩ |
               ⟨t₀_k, htK, htAct, f, hfSub, hf3, _, rfl⟩ |
               ⟨t₀_k, htK, f, _, hf3, _, w, hw, rfl⟩)
            · exact False.elim (hNotSubBr1 t₀_k htK hSubV hSubS₀)
            · have hEqF : f₀ = f := (hSubBr2Iff t₀_k htK f hf3).mp hSubS₀
              subst hEqF
              right; right
              refine ⟨t₀_k, htK, f₀, hfSub, hf₀_card, List.mem_cons_self, v, hv, ?_⟩
              have hNeTV : zhTetFinset t₀_k ≠ ({v} : Finset (Fin K.n)) := by
                intro hEq
                have hc := hCard4_K t₀_k htK
                rw [hEq, Finset.card_singleton] at hc; omega
              rw [Finset.erase_insert_of_ne hNeTV, hSingErase, Finset.insert_comm]
            · exact False.elim (hNotSubBr3 t₀_k htK f hf3 w hw hSubS₀)
        · rintro (⟨t₀_k, htK, hSubV, rfl⟩ |
                  ⟨t₀_k, htK, htAct, f, hfSub, hf3, hfNotCons, rfl⟩ |
                  ⟨t₀_k, htK, f, hfSub, hf3, hfCons, v, hv, rfl⟩)
          · left
            exact ⟨hNotSubBr1 t₀_k htK hSubV, (hTetsM _).mpr (Or.inl ⟨t₀_k, htK, hSubV, rfl⟩)⟩
          · rw [List.mem_cons, not_or] at hfNotCons
            left
            refine ⟨?_, (hTetsM _).mpr (Or.inr (Or.inl ⟨t₀_k, htK, htAct, f, hfSub, hf3,
              hfNotCons.2, rfl⟩))⟩
            rw [hSubBr2Iff t₀_k htK f hf3]
            exact Ne.symm hfNotCons.1
          · rcases List.mem_cons.mp hfCons with hEqF | hfL'
            · subst f
              right
              have htAct : ¬ (zhTetFinset t₀_k ⊆ V_fix) :=
                fun hV => hf₀_act (Finset.Subset.trans hfSub hV)
              refine ⟨insert (zhTetFinset t₀_k) (singImg f₀),
                (hTetsM _).mpr (Or.inr (Or.inl ⟨t₀_k, htK, htAct, f₀, hfSub, hf₀_card,
                  hf₀_notL', rfl⟩)),
                Finset.subset_insert _ _, v, hv, ?_⟩
              have hNeTV : zhTetFinset t₀_k ≠ ({v} : Finset (Fin K.n)) := by
                intro hEq
                have hc := hCard4_K t₀_k htK
                rw [hEq, Finset.card_singleton] at hc; omega
              rw [Finset.erase_insert_of_ne hNeTV, hSingErase, Finset.insert_comm]
            · left
              exact ⟨hNotSubBr3 t₀_k htK f hf3 v hv,
                (hTetsM _).mpr (Or.inr (Or.inr ⟨t₀_k, htK, f, hfSub, hf3, hfL', v, hv, rfl⟩))⟩

  let F_act : Finset (Finset (Fin K.n)) :=
    (Finset.univ.powersetCard 3).filter (fun f =>
      ¬ (f ⊆ V_fix) ∧ ∃ t ∈ K.tets, f ⊆ zhTetFinset t)
  let L₃ : List (Finset (Fin K.n)) := F_act.toList
  have hMem_L3 : ∀ f : Finset (Fin K.n),
      f ∈ L₃ ↔ (f.card = 3 ∧ ¬ (f ⊆ V_fix) ∧ ∃ t ∈ K.tets, f ⊆ zhTetFinset t) := by
    intro f
    simp only [L₃, F_act, Finset.mem_toList, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
  obtain ⟨M₂, π₂, σ₂, τ₂, q₂, hState₂, hRange₂_raw, hTets₂_raw⟩ :=
    hPass2 L₃ (Finset.nodup_toList F_act) (fun f hf => (hMem_L3 f).mp hf)
  have hTets₂ : ∀ S : Finset (Finset (Fin K.n)),
      (∃ t ∈ M₂.tets, (zhTetFinset t).image τ₂ = S) ↔
        ((∃ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix ∧ S = singImg (zhTetFinset t₀_k)) ∨
         (∃ t₀_k ∈ K.tets, ¬ (zhTetFinset t₀_k ⊆ V_fix) ∧
          ∃ f : Finset (Fin K.n), f ⊆ zhTetFinset t₀_k ∧ f.card = 3 ∧ f ⊆ V_fix ∧
            S = insert (zhTetFinset t₀_k) (singImg f)) ∨
         (∃ t₀_k ∈ K.tets,
          ∃ f : Finset (Fin K.n), f ⊆ zhTetFinset t₀_k ∧ f.card = 3 ∧ ¬ (f ⊆ V_fix) ∧
          ∃ e : Finset (Fin K.n), e ⊆ f ∧ e.card = 2 ∧
            S = insert (zhTetFinset t₀_k) (insert f (singImg e)))) := by
    intro S
    rw [hTets₂_raw S]
    refine or_congr Iff.rfl (or_congr ?_ ?_)
    · constructor
      · rintro ⟨t₀_k, htK, htAct, f, hfSub, hf3, hfNotL3, rfl⟩
        have hfV : f ⊆ V_fix := by
          by_contra hNotV
          exact hfNotL3 ((hMem_L3 f).mpr ⟨hf3, hNotV, t₀_k, htK, hfSub⟩)
        exact ⟨t₀_k, htK, htAct, f, hfSub, hf3, hfV, rfl⟩
      · rintro ⟨t₀_k, htK, htAct, f, hfSub, hf3, hfV, rfl⟩
        refine ⟨t₀_k, htK, htAct, f, hfSub, hf3, ?_, rfl⟩
        rw [hMem_L3]; rintro ⟨_, hNotV, _⟩; exact hNotV hfV
    · constructor
      · rintro ⟨t₀_k, htK, f, hfSub, hf3, hfL3, v, hv, rfl⟩
        have hfAct := ((hMem_L3 f).mp hfL3).2.1
        have hePair := (hEraseBij (B := f.erase v) hf3).mpr ⟨v, hv, rfl⟩
        exact ⟨t₀_k, htK, f, hfSub, hf3, hfAct, f.erase v, hePair.1, hePair.2, rfl⟩
      · rintro ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2, rfl⟩
        obtain ⟨v, hv, rfl⟩ := (hEraseBij hf3).mp ⟨heSub, he2⟩
        exact ⟨t₀_k, htK, f, hfSub, hf3, (hMem_L3 f).mpr ⟨hf3, hfAct, t₀_k, htK, hfSub⟩,
          v, hv, rfl⟩

  
  have hPass3 : ∀ (L : List (Finset (Fin K.n))),
      L.Nodup →
      (∀ e ∈ L, e.card = 2 ∧ ¬ (e ⊆ V_fix) ∧ ∃ t ∈ K.tets, e ⊆ zhTetFinset t) →
      ∃ (M : ZHCombMan3)
        (π_M : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
        (σ_M : (Fin K.n → ℝ) → (Fin M.n → ℝ))
        (τ_M : Fin M.n → Finset (Fin K.n))
        (q_M : Fin K.n → Fin M.n),
        SdRelState M π_M σ_M τ_M q_M ∧
        (∀ s : Finset (Fin K.n), s ∈ Set.range τ_M ↔ (s ∈ Set.range τ₂ ∨ s ∈ L)) ∧
        (∀ S : Finset (Finset (Fin K.n)),
          (∃ t ∈ M.tets, (zhTetFinset t).image τ_M = S) ↔
            ((∃ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix ∧ S = singImg (zhTetFinset t₀_k)) ∨
             (∃ t₀_k ∈ K.tets, ¬ (zhTetFinset t₀_k ⊆ V_fix) ∧
              ∃ f : Finset (Fin K.n), f ⊆ zhTetFinset t₀_k ∧ f.card = 3 ∧ f ⊆ V_fix ∧
                S = insert (zhTetFinset t₀_k) (singImg f)) ∨
             (∃ t₀_k ∈ K.tets,
              ∃ f : Finset (Fin K.n), f ⊆ zhTetFinset t₀_k ∧ f.card = 3 ∧ ¬ (f ⊆ V_fix) ∧
              ∃ e : Finset (Fin K.n), e ⊆ f ∧ e.card = 2 ∧ e ∉ L ∧
                S = insert (zhTetFinset t₀_k) (insert f (singImg e))) ∨
             (∃ t₀_k ∈ K.tets,
              ∃ f : Finset (Fin K.n), f ⊆ zhTetFinset t₀_k ∧ f.card = 3 ∧ ¬ (f ⊆ V_fix) ∧
              ∃ e : Finset (Fin K.n), e ⊆ f ∧ e.card = 2 ∧ e ∈ L ∧
              ∃ v ∈ e,
                S = insert (zhTetFinset t₀_k) (insert f (insert e (singImg (e.erase v))))))) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      refine ⟨M₂, π₂, σ₂, τ₂, q₂, hState₂, ?_, ?_⟩
      · intro s; simp only [List.not_mem_nil, or_false]
      · intro S
        rw [hTets₂ S]
        constructor
        · rintro (h1 | h2 | ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2, hS⟩)
          · left; exact h1
          · right; left; exact h2
          · right; right; left
            exact ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2, List.not_mem_nil, hS⟩
        · rintro (h1 | h2 |
            ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2, _, hS⟩ |
            ⟨_, _, _, _, _, _, _, _, _, hNil, _⟩)
          · left; exact h1
          · right; left; exact h2
          · right; right; exact ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2, hS⟩
          · exact False.elim (List.not_mem_nil hNil)
    | cons e₀ L' ih =>
      intro hNdL hSubL
      rw [List.nodup_cons] at hNdL
      rcases hNdL with ⟨he₀_notL', hNdL'⟩
      rcases hSubL e₀ List.mem_cons_self with ⟨he₀_card, he₀_act, t_wit, ht_wit, he₀_sub⟩
      have hSubL' : ∀ e ∈ L', e.card = 2 ∧ ¬ (e ⊆ V_fix) ∧ ∃ t ∈ K.tets, e ⊆ zhTetFinset t :=
        fun e he => hSubL e (List.mem_cons_of_mem e₀ he)
      obtain ⟨M, π_M, σ_M, τ_M, q_M, hStateM, hRangeM, hTetsM⟩ := ih hNdL' hSubL'
      have he₀_notRange : e₀ ∉ Set.range τ_M := by
        rw [hRangeM e₀, hRange₂_raw e₀, hRange₁ e₀, hMem_L3 e₀]
        rintro (((⟨z, hz⟩ | ⟨h4, _, _⟩) | ⟨h3, _, _⟩) | hMemL')
        · rw [hz, Finset.card_singleton] at he₀_card; omega
        · omega
        · omega
        · exact he₀_notL' hMemL'
      have hWitTet : ∃ t₀ ∈ M.tets, singImg e₀ ⊆ (zhTetFinset t₀).image τ_M := by
        have hAdd := Finset.card_sdiff_add_card_eq_card he₀_sub
        have hCardT := hCard4_K t_wit ht_wit
        have hDiffPos : 0 < (zhTetFinset t_wit \ e₀).card := by omega
        obtain ⟨w₃, hw₃⟩ := Finset.card_pos.mp hDiffPos
        rcases Finset.mem_sdiff.mp hw₃ with ⟨hw₃_t, hw₃_not_e⟩
        let f_wit : Finset (Fin K.n) := insert w₃ e₀
        have hf_sub : f_wit ⊆ zhTetFinset t_wit := Finset.insert_subset hw₃_t he₀_sub
        have hf_card : f_wit.card = 3 := by
          dsimp only [f_wit]
          rw [Finset.card_insert_of_notMem hw₃_not_e, he₀_card]
        have he_sub_f : e₀ ⊆ f_wit := Finset.subset_insert w₃ e₀
        have hf_act : ¬ (f_wit ⊆ V_fix) := fun hV => he₀_act (Finset.Subset.trans he_sub_f hV)
        obtain ⟨t₀, ht₀, ht₀_eq⟩ :=
          (hTetsM (insert (zhTetFinset t_wit) (insert f_wit (singImg e₀)))).mpr
            (Or.inr (Or.inr (Or.inl ⟨t_wit, ht_wit, f_wit, hf_sub, hf_card, hf_act,
              e₀, he_sub_f, he₀_card, he₀_notL', rfl⟩)))
        refine ⟨t₀, ht₀, ?_⟩
        rw [ht₀_eq]
        exact Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)
      obtain ⟨M', π', σ', τ', q', hState', hRange', hTets'⟩ :=
        hEdgeTrans M π_M σ_M τ_M q_M e₀ hStateM he₀_card he₀_act he₀_notRange hWitTet
      have hNotSubBr1 : ∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix →
          ¬ (singImg e₀ ⊆ singImg (zhTetFinset t₀_k)) := by
        intro t₀_k _ hSubV hSub
        exact he₀_act (Finset.Subset.trans (hSingSub.mp hSub) hSubV)
      have hNotSubBr2 : ∀ t₀_k ∈ K.tets, ∀ f : Finset (Fin K.n), f ⊆ V_fix →
          ¬ (singImg e₀ ⊆ insert (zhTetFinset t₀_k) (singImg f)) := by
        intro t₀_k htK f hfV hSub
        have he_le_f : e₀ ⊆ f := by
          intro z hz
          rcases Finset.mem_insert.mp (hSub (Finset.mem_image_of_mem _ hz)) with hEqT | hzSing
          · have hc := hCard4_K t₀_k htK
            rw [← hEqT, Finset.card_singleton] at hc; omega
          · rcases Finset.mem_image.mp hzSing with ⟨w, hw, hwEq⟩
            exact (hSingInj hwEq) ▸ hw
        exact he₀_act (Finset.Subset.trans he_le_f hfV)
      have hSubBr3Iff : ∀ t₀_k ∈ K.tets, ∀ f : Finset (Fin K.n), f.card = 3 →
          ∀ e : Finset (Fin K.n), e.card = 2 →
          (singImg e₀ ⊆ insert (zhTetFinset t₀_k) (insert f (singImg e)) ↔ e₀ = e) := by
        intro t₀_k htK f hf3 e he2
        constructor
        · intro hSub
          have he₀_le_e : e₀ ⊆ e := by
            intro z hz
            rcases Finset.mem_insert.mp (hSub (Finset.mem_image_of_mem _ hz)) with hEqT | hz2
            · have hc := hCard4_K t₀_k htK
              rw [← hEqT, Finset.card_singleton] at hc; omega
            · rcases Finset.mem_insert.mp hz2 with hEqF | hzSing
              · rw [← hEqF, Finset.card_singleton] at hf3; omega
              · rcases Finset.mem_image.mp hzSing with ⟨w, hw, hwEq⟩
                exact (hSingInj hwEq) ▸ hw
          exact Finset.eq_of_subset_of_card_le he₀_le_e (by omega)
        · rintro rfl
          exact Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)
      have hNotSubBr4 : ∀ t₀_k ∈ K.tets, ∀ f : Finset (Fin K.n), f.card = 3 →
          ∀ e : Finset (Fin K.n), e.card = 2 → ∀ v ∈ e,
          ¬ (singImg e₀ ⊆ insert (zhTetFinset t₀_k) (insert f (insert e (singImg (e.erase v))))) := by
        intro t₀_k htK f hf3 e he2 v hv hSub
        have he₀_le : e₀ ⊆ e.erase v := by
          intro z hz
          rcases Finset.mem_insert.mp (hSub (Finset.mem_image_of_mem _ hz)) with hEqT | hz2
          · have hc := hCard4_K t₀_k htK
            rw [← hEqT, Finset.card_singleton] at hc; omega
          · rcases Finset.mem_insert.mp hz2 with hEqF | hz3
            · rw [← hEqF, Finset.card_singleton] at hf3; omega
            · rcases Finset.mem_insert.mp hz3 with hEqE | hzSing
              · rw [← hEqE, Finset.card_singleton] at he2; omega
              · rcases Finset.mem_image.mp hzSing with ⟨w, hw, hwEq⟩
                exact (hSingInj hwEq) ▸ hw
        have hCardLe := Finset.card_le_card he₀_le
        have hCardEr := Finset.card_erase_of_mem hv
        omega
      refine ⟨M', π', σ', τ', q', hState', ?_, ?_⟩
      · intro s
        rw [hRange', Set.mem_insert_iff, hRangeM s, List.mem_cons]
        tauto
      · intro S
        rw [hTets' S]
        constructor
        · rintro (⟨hNotSub, hExM⟩ | ⟨S₀, hExM, hSubS₀, v, hv, rfl⟩)
          · rcases (hTetsM S).mp hExM with
              (⟨t₀_k, htK, hSubV, rfl⟩ |
               ⟨t₀_k, htK, htAct, f, hfSub, hf3, hfV, rfl⟩ |
               ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2, heNotL', rfl⟩ |
               ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2, heL', w, hw, rfl⟩)
            · left; exact ⟨t₀_k, htK, hSubV, rfl⟩
            · right; left; exact ⟨t₀_k, htK, htAct, f, hfSub, hf3, hfV, rfl⟩
            · right; right; left
              have hne : e ≠ e₀ := fun h => hNotSub
                (h ▸ Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _))
              exact ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2,
                List.not_mem_cons_of_ne_of_not_mem hne heNotL', rfl⟩
            · right; right; right
              exact ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2,
                List.mem_cons_of_mem e₀ heL', w, hw, rfl⟩
          · rcases (hTetsM S₀).mp hExM with
              (⟨t₀_k, htK, hSubV, rfl⟩ |
               ⟨t₀_k, htK, _, f, _, _, hfV, rfl⟩ |
               ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2, _, rfl⟩ |
               ⟨t₀_k, htK, f, _, hf3, _, e, _, he2, _, w, hw, rfl⟩)
            · exact False.elim (hNotSubBr1 t₀_k htK hSubV hSubS₀)
            · exact False.elim (hNotSubBr2 t₀_k htK f hfV hSubS₀)
            · have hEqE : e₀ = e := (hSubBr3Iff t₀_k htK f hf3 e he2).mp hSubS₀
              subst hEqE
              right; right; right
              refine ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e₀, heSub, he₀_card,
                List.mem_cons_self, v, hv, ?_⟩
              have hNeTV : zhTetFinset t₀_k ≠ ({v} : Finset (Fin K.n)) := by
                intro hEq
                have hc := hCard4_K t₀_k htK
                rw [hEq, Finset.card_singleton] at hc; omega
              have hNeFV : f ≠ ({v} : Finset (Fin K.n)) := by
                intro hEq; rw [hEq, Finset.card_singleton] at hf3; omega
              rw [Finset.erase_insert_of_ne hNeTV, Finset.erase_insert_of_ne hNeFV, hSingErase,
                Finset.insert_comm e₀ (zhTetFinset t₀_k), Finset.insert_comm e₀ f]
            · exact False.elim (hNotSubBr4 t₀_k htK f hf3 e he2 w hw hSubS₀)
        · rintro (⟨t₀_k, htK, hSubV, rfl⟩ |
                  ⟨t₀_k, htK, htAct, f, hfSub, hf3, hfV, rfl⟩ |
                  ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2, heNotCons, rfl⟩ |
                  ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2, heCons, v, hv, rfl⟩)
          · left
            exact ⟨hNotSubBr1 t₀_k htK hSubV, (hTetsM _).mpr (Or.inl ⟨t₀_k, htK, hSubV, rfl⟩)⟩
          · left
            exact ⟨hNotSubBr2 t₀_k htK f hfV,
              (hTetsM _).mpr (Or.inr (Or.inl ⟨t₀_k, htK, htAct, f, hfSub, hf3, hfV, rfl⟩))⟩
          · rw [List.mem_cons, not_or] at heNotCons
            left
            refine ⟨?_, (hTetsM _).mpr (Or.inr (Or.inr (Or.inl
              ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2, heNotCons.2, rfl⟩)))⟩
            rw [hSubBr3Iff t₀_k htK f hf3 e he2]
            exact Ne.symm heNotCons.1
          · rcases List.mem_cons.mp heCons with hEqE | heL'
            · subst e
              right
              refine ⟨insert (zhTetFinset t₀_k) (insert f (singImg e₀)),
                (hTetsM _).mpr (Or.inr (Or.inr (Or.inl
                  ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e₀, heSub, he₀_card, he₀_notL', rfl⟩))),
                Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _),
                v, hv, ?_⟩
              have hNeTV : zhTetFinset t₀_k ≠ ({v} : Finset (Fin K.n)) := by
                intro hEq
                have hc := hCard4_K t₀_k htK
                rw [hEq, Finset.card_singleton] at hc; omega
              have hNeFV : f ≠ ({v} : Finset (Fin K.n)) := by
                intro hEq; rw [hEq, Finset.card_singleton] at hf3; omega
              rw [Finset.erase_insert_of_ne hNeTV, Finset.erase_insert_of_ne hNeFV, hSingErase,
                Finset.insert_comm e₀ (zhTetFinset t₀_k), Finset.insert_comm e₀ f]
            · left
              exact ⟨hNotSubBr4 t₀_k htK f hf3 e he2 v hv,
                (hTetsM _).mpr (Or.inr (Or.inr (Or.inr
                  ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2, heL', v, hv, rfl⟩)))⟩

  let E_act : Finset (Finset (Fin K.n)) :=
    (Finset.univ.powersetCard 2).filter (fun e =>
      ¬ (e ⊆ V_fix) ∧ ∃ t ∈ K.tets, e ⊆ zhTetFinset t)
  let L₂ : List (Finset (Fin K.n)) := E_act.toList
  have hMem_L2 : ∀ e : Finset (Fin K.n),
      e ∈ L₂ ↔ (e.card = 2 ∧ ¬ (e ⊆ V_fix) ∧ ∃ t ∈ K.tets, e ⊆ zhTetFinset t) := by
    intro e
    simp only [L₂, E_act, Finset.mem_toList, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
  obtain ⟨K₁, π_sd, σ_sd, τ_of, q_orig, hState, hRange_raw, hTets_raw⟩ :=
    hPass3 L₂ (Finset.nodup_toList E_act) (fun e he => (hMem_L2 e).mp he)

  
  have hRange : ∀ s : Finset (Fin K.n),
      s ∈ Set.range τ_of ↔
        ((∃ z : Fin K.n, s = {z}) ∨
         (2 ≤ s.card ∧ ¬ (s ⊆ V_fix) ∧ ∃ t₀_k ∈ K.tets, s ⊆ zhTetFinset t₀_k)) := by
    intro s
    rw [hRange_raw s, hRange₂_raw s, hRange₁ s, hMem_L3 s, hMem_L2 s]
    constructor
    · rintro (((⟨z, rfl⟩ | ⟨h4, hAct, hEx⟩) | ⟨h3, hAct, hEx⟩) | ⟨h2, hAct, hEx⟩)
      · left; exact ⟨z, rfl⟩
      · right; exact ⟨by omega, hAct, hEx⟩
      · right; exact ⟨by omega, hAct, hEx⟩
      · right; exact ⟨by omega, hAct, hEx⟩
    · rintro (⟨z, rfl⟩ | ⟨h2, hAct, t₀_k, htK, hsSub⟩)
      · left; left; left; exact ⟨z, rfl⟩
      · have hsLe4 : s.card ≤ 4 := by
          have hc := Finset.card_le_card hsSub
          rwa [hCard4_K t₀_k htK] at hc
        have hCases : s.card = 4 ∨ s.card = 3 ∨ s.card = 2 := by omega
        rcases hCases with h4 | h3 | h2'
        · left; left; right; exact ⟨h4, hAct, t₀_k, htK, hsSub⟩
        · left; right; exact ⟨h3, hAct, t₀_k, htK, hsSub⟩
        · right; exact ⟨h2', hAct, t₀_k, htK, hsSub⟩

  
  have hFourTypes : ∀ S : Finset (Finset (Fin K.n)),
      (∃ t ∈ K₁.tets, (zhTetFinset t).image τ_of = S) ↔
        ((∃ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix ∧
            S = singImg (zhTetFinset t₀_k)) ∨
         (∃ t₀_k ∈ K.tets, ¬ (zhTetFinset t₀_k ⊆ V_fix) ∧
          ∃ f : Finset (Fin K.n), f ⊆ zhTetFinset t₀_k ∧ f.card = 3 ∧ f ⊆ V_fix ∧
            S = insert (zhTetFinset t₀_k) (singImg f)) ∨
         (∃ t₀_k ∈ K.tets,
          ∃ f : Finset (Fin K.n), f ⊆ zhTetFinset t₀_k ∧ f.card = 3 ∧ ¬ (f ⊆ V_fix) ∧
          ∃ e : Finset (Fin K.n), e ⊆ f ∧ e.card = 2 ∧ e ⊆ V_fix ∧
            S = insert (zhTetFinset t₀_k) (insert f (singImg e))) ∨
         (∃ t₀_k ∈ K.tets,
          ∃ s₀ s₁ s₂ : Finset (Fin K.n),
            s₀.card = 1 ∧ s₀ ⊂ s₁ ∧ ¬ (s₁ ⊆ V_fix) ∧ s₁ ⊂ s₂ ∧
            s₂ ⊂ zhTetFinset t₀_k ∧
            S = ({s₀, s₁, s₂, zhTetFinset t₀_k} : Finset (Finset (Fin K.n))))) := by
    intro S
    rw [hTets_raw S]
    refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ ?_))
    · constructor
      · rintro ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2, heNotL2, rfl⟩
        have heV : e ⊆ V_fix := by
          by_contra hNotV
          exact heNotL2 ((hMem_L2 e).mpr ⟨he2, hNotV, t₀_k, htK, Finset.Subset.trans heSub hfSub⟩)
        exact ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2, heV, rfl⟩
      · rintro ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2, heV, rfl⟩
        refine ⟨t₀_k, htK, f, hfSub, hf3, hfAct, e, heSub, he2, ?_, rfl⟩
        rw [hMem_L2]; rintro ⟨_, hNotV, _⟩; exact hNotV heV
    · constructor
      · rintro ⟨t₀_k, htK, f, hfSub, hf3, _, e, heSub, he2, heL2, v, hv, rfl⟩
        have heAct := ((hMem_L2 e).mp heL2).2.1
        have hErCard : (e.erase v).card = 1 := by
          have hc := Finset.card_erase_of_mem hv; omega
        obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hErCard
        have hSingP0 : singImg (e.erase v) = {e.erase v} := by
          rw [hp₀]; simp only [singImg, Finset.image_singleton]
        refine ⟨t₀_k, htK, e.erase v, e, f, hErCard, Finset.erase_ssubset hv, heAct, ?_, ?_, ?_⟩
        · exact Finset.ssubset_iff_subset_ne.mpr ⟨heSub, fun h => by rw [h] at he2; omega⟩
        · have hCardT := hCard4_K t₀_k htK
          exact Finset.ssubset_iff_subset_ne.mpr ⟨hfSub, fun h => by rw [h] at hf3; omega⟩
        · rw [hSingP0]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · rintro ⟨t₀_k, htK, s₀, s₁, s₂, hs0, hs01, hs1Act, hs12, hs2T, rfl⟩
        have hc01 := Finset.card_lt_card hs01
        have hc12 := Finset.card_lt_card hs12
        have hc2T := Finset.card_lt_card hs2T
        have hCardT := hCard4_K t₀_k htK
        have hs1Card : s₁.card = 2 := by omega
        have hs2Card : s₂.card = 3 := by omega
        have hs2Act : ¬ (s₂ ⊆ V_fix) := fun hV => hs1Act (Finset.Subset.trans hs12.1 hV)
        obtain ⟨v, hv, hs0Eq⟩ := (hEraseBij hs1Card).mp ⟨hs01.1, hs0⟩
        obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hs0
        have hSingS0 : singImg (s₁.erase v) = {s₀} := by
          rw [← hs0Eq, hp₀]; simp only [singImg, Finset.image_singleton]
        refine ⟨t₀_k, htK, s₂, hs2T.1, hs2Card, hs2Act, s₁, hs12.1, hs1Card,
          (hMem_L2 s₁).mpr ⟨hs1Card, hs1Act, t₀_k, htK, Finset.Subset.trans hs12.1 hs2T.1⟩,
          v, hv, ?_⟩
        rw [hSingS0]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

  
  rcases hState with ⟨hFC1_1, hCont_σ, hMaps_π, hMaps_σ, hLeftInv, hRightInv,
    hBdry_π, hInj_τ, hVert_τ, hSing_q, hParent_1, hFixed_mem⟩
  have hTetInj_1 := List.inj_on_of_nodup_map hFC1_1.2.1
  have hCard4_1 : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 := hFC1_1.2.2.1

  
  have hFixed_uniq : ∀ t ∈ K₁.tets, ∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix →
      (∀ v ∈ zhTetFinset t, τ_of v ⊆ zhTetFinset t₀_k) →
      t = (q_orig t₀_k.1, q_orig t₀_k.2.1, q_orig t₀_k.2.2.1, q_orig t₀_k.2.2.2) := by
    intro t ht t₀_k htK hSubV hSubT
    let t_fix := (q_orig t₀_k.1, q_orig t₀_k.2.1, q_orig t₀_k.2.2.1, q_orig t₀_k.2.2.2)
    have ht_fix : t_fix ∈ K₁.tets := hFixed_mem t₀_k htK hSubV
    have hSubFix : zhTetFinset t ⊆ zhTetFinset t_fix := by
      intro v hv
      have hτV : τ_of v ⊆ V_fix := Finset.Subset.trans (hSubT v hv) hSubV
      have hInRange : τ_of v ∈ Set.range τ_of := ⟨v, rfl⟩
      rcases (hRange (τ_of v)).mp hInRange with ⟨z, hz⟩ | ⟨_, hNotV, _⟩
      · have hzInT : z ∈ zhTetFinset t₀_k := by
          have h1 := hSubT v hv; rwa [hz, Finset.singleton_subset_iff] at h1
        have hvEq : v = q_orig z := hInj_τ (by rw [hz, hSing_q z])
        subst hvEq
        change q_orig z ∈ zhTetFinset (fc1iMapTet4 q_orig t₀_k)
        rw [hMapTetFinset]
        exact Finset.mem_image_of_mem q_orig hzInT
      · exact False.elim (hNotV hτV)
    have hEqSet : zhTetFinset t = zhTetFinset t_fix :=
      Finset.eq_of_subset_of_card_le hSubFix (by rw [hCard4_1 t ht, hCard4_1 t_fix ht_fix])
    exact hTetInj_1 ht ht_fix hEqSet

  
  have hFlag_fwd : ∀ t ∈ K₁.tets, ∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ∩ V_fix = ∅ →
      (∀ v ∈ zhTetFinset t, τ_of v ⊆ zhTetFinset t₀_k) →
      ∃ p₀ p₁ p₂ p₃ : Fin K.n,
        [p₀, p₁, p₂, p₃].Nodup ∧
        ({p₀, p₁, p₂, p₃} : Finset (Fin K.n)) = zhTetFinset t₀_k ∧
        (zhTetFinset t).image τ_of =
          {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}} := by
    intro t ht t₀_k htK hDisjV hSubT
    let S := (zhTetFinset t).image τ_of
    have hS_sub : ∀ s ∈ S, s ⊆ zhTetFinset t₀_k := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨v, hv, rfl⟩
      exact hSubT v hv
    have hNotInBoth : ∀ x : Fin K.n, x ∈ zhTetFinset t₀_k → x ∈ V_fix → False := by
      intro x hx1 hx2
      have hxInter : x ∈ zhTetFinset t₀_k ∩ V_fix := Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rw [hDisjV] at hxInter
      simp at hxInter
    rcases (hFourTypes S).mp ⟨t, ht, rfl⟩ with
      (⟨t', ht', ht'V, hSEq⟩ |
       ⟨t', ht', _, f, hfSub, hf3, hfV, hSEq⟩ |
       ⟨t', ht', f, hfSub, _, _, e, heSub, he2, heV, hSEq⟩ |
       ⟨t', ht', s₀, s₁, s₂, hs0, hs01, _, hs12, hs2T, hSEq⟩)
    · have ht'Sub : zhTetFinset t' ⊆ zhTetFinset t₀_k := by
        intro x hx
        have hxSing : ({x} : Finset (Fin K.n)) ∈ S :=
          hSEq ▸ Finset.mem_image_of_mem _ hx
        exact Finset.singleton_subset_iff.mp (hS_sub {x} hxSing)
      have ht'Eq : zhTetFinset t' = zhTetFinset t₀_k :=
        Finset.eq_of_subset_of_card_le ht'Sub (by rw [hCard4_K t' ht', hCard4_K t₀_k htK])
      have hx : t₀_k.1 ∈ zhTetFinset t₀_k := by simp [zhTetFinset]
      exact False.elim (hNotInBoth t₀_k.1 hx (ht'V (ht'Eq.symm ▸ hx)))
    · have ht'Sub : zhTetFinset t' ⊆ zhTetFinset t₀_k :=
        hS_sub (zhTetFinset t') (hSEq ▸ Finset.mem_insert_self _ _)
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
      exact False.elim (hNotInBoth x (ht'Sub (hfSub hx)) (hfV hx))
    · have ht'Sub : zhTetFinset t' ⊆ zhTetFinset t₀_k :=
        hS_sub (zhTetFinset t') (hSEq ▸ Finset.mem_insert_self _ _)
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      exact False.elim (hNotInBoth x (ht'Sub (hfSub (heSub hx))) (heV hx))
    · have ht'Sub : zhTetFinset t' ⊆ zhTetFinset t₀_k :=
        hS_sub (zhTetFinset t') (hSEq ▸ by simp)
      have ht'Eq : zhTetFinset t' = zhTetFinset t₀_k :=
        Finset.eq_of_subset_of_card_le ht'Sub (by rw [hCard4_K t' ht', hCard4_K t₀_k htK])
      rw [ht'Eq] at hs2T hSEq
      have hc01 := Finset.card_lt_card hs01
      have hc12 := Finset.card_lt_card hs12
      have hc2T := Finset.card_lt_card hs2T
      have hCardT := hCard4_K t₀_k htK
      have hs1Card : s₁.card = 2 := by omega
      have hs2Card : s₂.card = 3 := by omega
      obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hs0
      have hAdd1 := Finset.card_sdiff_add_card_eq_card hs01.1
      obtain ⟨p₁, hp₁⟩ := Finset.card_eq_one.mp (by omega : (s₁ \ s₀).card = 1)
      rcases Finset.mem_sdiff.mp (hp₁ ▸ Finset.mem_singleton_self p₁) with ⟨hp₁_in, hp₁_not⟩
      have hs₁_eq : s₁ = {p₀, p₁} := by
        ext x
        constructor
        · intro hx
          by_cases hxs0 : x ∈ s₀
          · rw [hp₀, Finset.mem_singleton] at hxs0; simp [hxs0]
          · have hxD : x ∈ s₁ \ s₀ := Finset.mem_sdiff.mpr ⟨hx, hxs0⟩
            rw [hp₁, Finset.mem_singleton] at hxD; simp [hxD]
        · intro hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hxp0 | hxp1
          · subst x; exact hs01.1 (hp₀ ▸ Finset.mem_singleton_self p₀)
          · subst x; exact hp₁_in
      have hAdd2 := Finset.card_sdiff_add_card_eq_card hs12.1
      obtain ⟨p₂, hp₂⟩ := Finset.card_eq_one.mp (by omega : (s₂ \ s₁).card = 1)
      rcases Finset.mem_sdiff.mp (hp₂ ▸ Finset.mem_singleton_self p₂) with ⟨hp₂_in, hp₂_not⟩
      have hs₂_eq : s₂ = {p₀, p₁, p₂} := by
        ext x
        constructor
        · intro hx
          by_cases hxs1 : x ∈ s₁
          · rw [hs₁_eq] at hxs1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxs1 ⊢
            tauto
          · have hxD : x ∈ s₂ \ s₁ := Finset.mem_sdiff.mpr ⟨hx, hxs1⟩
            rw [hp₂, Finset.mem_singleton] at hxD; simp [hxD]
        · intro hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hxp0 | hxp1 | hxp2
          · subst x; exact hs12.1 (hs₁_eq ▸ by simp)
          · subst x; exact hs12.1 (hs₁_eq ▸ by simp)
          · subst x; exact hp₂_in
      have hAdd3 := Finset.card_sdiff_add_card_eq_card hs2T.1
      obtain ⟨p₃, hp₃⟩ := Finset.card_eq_one.mp (by omega : (zhTetFinset t₀_k \ s₂).card = 1)
      rcases Finset.mem_sdiff.mp (hp₃ ▸ Finset.mem_singleton_self p₃) with ⟨hp₃_in, hp₃_not⟩
      have hT_eq : ({p₀, p₁, p₂, p₃} : Finset (Fin K.n)) = zhTetFinset t₀_k := by
        ext x
        constructor
        · intro hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hxp0 | hxp1 | hxp2 | hxp3
          · subst x; exact hs2T.1 (hs₂_eq ▸ by simp)
          · subst x; exact hs2T.1 (hs₂_eq ▸ by simp)
          · subst x; exact hs2T.1 (hs₂_eq ▸ by simp)
          · subst x; exact hp₃_in
        · intro hx
          by_cases hxs2 : x ∈ s₂
          · rw [hs₂_eq] at hxs2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxs2 ⊢
            tauto
          · have hxD : x ∈ zhTetFinset t₀_k \ s₂ := Finset.mem_sdiff.mpr ⟨hx, hxs2⟩
            rw [hp₃, Finset.mem_singleton] at hxD; simp [hxD]
      have hp01 : p₀ ≠ p₁ := fun h => hp₁_not (h ▸ hp₀ ▸ Finset.mem_singleton_self p₀)
      have hp02 : p₀ ≠ p₂ := fun h => hp₂_not (h ▸ hs₁_eq ▸ by simp)
      have hp12 : p₁ ≠ p₂ := fun h => hp₂_not (h ▸ hs₁_eq ▸ by simp)
      have hp03 : p₀ ≠ p₃ := fun h => hp₃_not (h ▸ hs₂_eq ▸ by simp)
      have hp13 : p₁ ≠ p₃ := fun h => hp₃_not (h ▸ hs₂_eq ▸ by simp)
      have hp23 : p₂ ≠ p₃ := fun h => hp₃_not (h ▸ hs₂_eq ▸ by simp)
      refine ⟨p₀, p₁, p₂, p₃, ?_, hT_eq, ?_⟩
      · simp [hp01, hp02, hp03, hp12, hp13, hp23]
      · dsimp only [S] at hSEq
        rw [hSEq, hp₀, hs₁_eq, hs₂_eq, ← hT_eq]

  
  have hFlag_bwd : ∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ∩ V_fix = ∅ →
      ∀ p₀ p₁ p₂ p₃ : Fin K.n,
        [p₀, p₁, p₂, p₃].Nodup →
        ({p₀, p₁, p₂, p₃} : Finset (Fin K.n)) = zhTetFinset t₀_k →
        ∃ t ∈ K₁.tets,
          (zhTetFinset t).image τ_of =
            {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}} := by
    intro t₀_k htK hDisjV p₀ p₁ p₂ p₃ hNd4 hSetEq
    have hp01 : p₀ ≠ p₁ := fun h => (List.nodup_cons.mp hNd4).1 (by simp [h])
    have hp02 : p₀ ≠ p₂ := fun h => (List.nodup_cons.mp hNd4).1 (by simp [h])
    have hp03 : p₀ ≠ p₃ := fun h => (List.nodup_cons.mp hNd4).1 (by simp [h])
    have hNd3 := (List.nodup_cons.mp hNd4).2
    have hp12 : p₁ ≠ p₂ := fun h => (List.nodup_cons.mp hNd3).1 (by simp [h])
    have hp13 : p₁ ≠ p₃ := fun h => (List.nodup_cons.mp hNd3).1 (by simp [h])
    have hNd2 := (List.nodup_cons.mp hNd3).2
    have hp23 : p₂ ≠ p₃ := fun h => (List.nodup_cons.mp hNd2).1 (by simp [h])
    let s₀ : Finset (Fin K.n) := {p₀}
    let s₁ : Finset (Fin K.n) := {p₀, p₁}
    let s₂ : Finset (Fin K.n) := {p₀, p₁, p₂}
    have hs01 : s₀ ⊂ s₁ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro x hx
        simp only [s₀, s₁, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        tauto
      · intro hEq
        have hp1 : p₁ ∈ s₀ := hEq ▸ (by simp [s₁])
        simp only [s₀, Finset.mem_singleton] at hp1
        exact hp01 hp1.symm
    have hs12 : s₁ ⊂ s₂ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro x hx
        simp only [s₁, s₂, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        tauto
      · intro hEq
        have hp2 : p₂ ∈ s₁ := hEq ▸ (by simp [s₂])
        simp only [s₁, Finset.mem_insert, Finset.mem_singleton] at hp2
        rcases hp2 with h1 | h2
        · exact hp02 h1.symm
        · exact hp12 h2.symm
    have hs2T : s₂ ⊂ zhTetFinset t₀_k := by
      rw [← hSetEq]
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro x hx
        simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        tauto
      · intro hEq
        have hp3 : p₃ ∈ s₂ := hEq ▸ (by simp)
        simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hp3
        rcases hp3 with h1 | h2 | h3
        · exact hp03 h1.symm
        · exact hp13 h2.symm
        · exact hp23 h3.symm
    have hs1Act : ¬ (s₁ ⊆ V_fix) := by
      intro hV
      have hp0T : p₀ ∈ zhTetFinset t₀_k := hSetEq ▸ (by simp)
      have hp0V : p₀ ∈ V_fix := hV (by simp [s₁])
      have hp0Inter : p₀ ∈ zhTetFinset t₀_k ∩ V_fix := Finset.mem_inter.mpr ⟨hp0T, hp0V⟩
      rw [hDisjV] at hp0Inter
      simp at hp0Inter
    rw [hSetEq]
    exact (hFourTypes _).mpr
      (Or.inr (Or.inr (Or.inr ⟨t₀_k, htK, s₀, s₁, s₂, Finset.card_singleton p₀,
        hs01, hs1Act, hs12, hs2T, rfl⟩)))

  
  have hBaryInSimp : ∀ {N : ℕ} (s : Finset (Fin N)),
      s.Nonempty → simpBarycenter N s ∈ zhSimplexCarrier N s := by
    intro N s hs
    have hPosNat : 0 < s.card := Finset.Nonempty.card_pos hs
    have hPos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hPosNat
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp only [simpBarycenter]
      split_ifs
      · exact div_nonneg zero_le_one (le_of_lt hPos)
      · exact le_refl 0
    · dsimp only [simpBarycenter]
      rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hPos)]
    · intro i hi
      simp only [simpBarycenter, hi, ↓reduceIte]

  have hSimpMono : ∀ {N : ℕ} {s₁ s₂ : Finset (Fin N)},
      s₁ ⊆ s₂ → zhSimplexCarrier N s₁ ⊆ zhSimplexCarrier N s₂ := by
    intro N s₁ s₂ hSub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h1 => hi (hSub h1))⟩

  have hPiBary3 : ∀ (f_b : Finset (Fin K₁.n)), f_b.card = 3 →
      ∀ u : Fin K.n,
        (π_sd (simpBarycenter K₁.n f_b)) u =
          ∑ v ∈ f_b, (1 / 3 : ℝ) * simpBarycenter K.n (τ_of v) u := by
    intro f_b hf_card u
    let w_b := simpBarycenter K₁.n f_b
    have hw_decomp : w_b = ∑ v : Fin K₁.n, w_b v • Pi.single v (1 : ℝ) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
      · intro v _ hvj
        have hjv : j ≠ v := hvj.symm
        simp only [hjv, ↓reduceIte]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have hMap : π_sd w_b = ∑ v : Fin K₁.n, w_b v • simpBarycenter K.n (τ_of v) := by
      conv_lhs => rw [hw_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro v _
      rw [map_smul, (hVert_τ v).2.2]
    rw [hMap]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w_b, simpBarycenter, hf_card,
      Nat.cast_ofNat]
    have hIte : (∑ x : Fin K₁.n,
        (if x ∈ f_b then (1 : ℝ) / 3 else 0) *
          (if u ∈ τ_of x then (1 : ℝ) / ((τ_of x).card : ℝ) else 0)) =
      ∑ x : Fin K₁.n,
        if x ∈ f_b then (1 / 3 : ℝ) *
          (if u ∈ τ_of x then (1 : ℝ) / ((τ_of x).card : ℝ) else 0) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro x _
      split_ifs <;> ring
    rw [hIte, Fintype.sum_ite_mem]

  have hBdryFace_1 : ∀ f_b : Finset (Fin K₁.n),
      K₁.isBdryFace f_b ↔
        (f_b.card = 3 ∧
         (∃ t ∈ K₁.tets, f_b ⊆ zhTetFinset t) ∧
         ∃ g_b : Finset (Fin K.n), K.isBdryFace g_b ∧ ∀ v ∈ f_b, τ_of v ⊆ g_b) := by
    intro f_b
    constructor
    · intro hBdry
      rcases hBdry with ⟨hf_card, hf_len⟩
      obtain ⟨t, htFilt⟩ := List.exists_mem_of_length_pos (by omega :
        0 < (K₁.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t))).length)
      rw [List.mem_filter] at htFilt
      have ht : t ∈ K₁.tets := htFilt.1
      have hf_sub_t : f_b ⊆ zhTetFinset t := of_decide_eq_true htFilt.2
      let w_b := simpBarycenter K₁.n f_b
      have hf_ne : f_b.Nonempty := Finset.card_pos.mp (by omega)
      have hw_simp : w_b ∈ zhSimplexCarrier K₁.n f_b := hBaryInSimp f_b hf_ne
      have hw_carr : w_b ∈ K₁.carrier := ⟨t, ht, hSimpMono hf_sub_t hw_simp⟩
      have hw_bdry : w_b ∈ K₁.bdryCarrier := ⟨f_b, ⟨hf_card, hf_len⟩, hw_simp⟩
      obtain ⟨g_b, hg_bdry, hπ_simp⟩ := (hBdry_π w_b hw_carr).mpr hw_bdry
      refine ⟨hf_card, ⟨t, ht, hf_sub_t⟩, g_b, hg_bdry, ?_⟩
      intro v hv u hu
      by_contra hu_not_gb
      have hZero : (π_sd w_b) u = 0 := hπ_simp.2.2 u hu_not_gb
      rw [hPiBary3 f_b hf_card u] at hZero
      have hNonneg : ∀ x ∈ f_b, 0 ≤ (1 / 3 : ℝ) * simpBarycenter K.n (τ_of x) u := by
        intro x _
        have hBary := (hBaryInSimp (τ_of x) (hVert_τ x).1).1 u
        linarith
      have hSingleLe := Finset.single_le_sum hNonneg hv
      have hPosCard : (0 : ℝ) < ((τ_of v).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hVert_τ v).1)
      have hTermPos : 0 < (1 / 3 : ℝ) * simpBarycenter K.n (τ_of v) u := by
        simp only [simpBarycenter, hu, ↓reduceIte]
        exact mul_pos (by norm_num) (one_div_pos.mpr hPosCard)
      linarith
    · rintro ⟨hf_card, ⟨t, ht, hf_sub_t⟩, g_b, hg_bdry, hτ_sub_gb⟩
      let w_b := simpBarycenter K₁.n f_b
      have hf_ne : f_b.Nonempty := Finset.card_pos.mp (by omega)
      have hw_simp : w_b ∈ zhSimplexCarrier K₁.n f_b := hBaryInSimp f_b hf_ne
      have hw_carr : w_b ∈ K₁.carrier := ⟨t, ht, hSimpMono hf_sub_t hw_simp⟩
      have hπ_in_gb : π_sd w_b ∈ zhSimplexCarrier K.n g_b := by
        refine ⟨?_, ?_, ?_⟩
        · intro u
          rw [hPiBary3 f_b hf_card u]
          refine Finset.sum_nonneg ?_
          intro v _
          have hBary := (hBaryInSimp (τ_of v) (hVert_τ v).1).1 u
          linarith
        · have hSumEach : ∀ v : Fin K₁.n, ∑ u : Fin K.n, simpBarycenter K.n (τ_of v) u = 1 :=
            fun v => (hBaryInSimp (τ_of v) (hVert_τ v).1).2.1
          have hExpand : (∑ u : Fin K.n, (π_sd w_b) u) =
              ∑ u : Fin K.n, ∑ v ∈ f_b, (1 / 3 : ℝ) * simpBarycenter K.n (τ_of v) u := by
            refine Finset.sum_congr rfl ?_
            intro u _
            exact hPiBary3 f_b hf_card u
          rw [hExpand, Finset.sum_comm]
          have hInner : (∑ v ∈ f_b, ∑ u : Fin K.n, (1 / 3 : ℝ) * simpBarycenter K.n (τ_of v) u) =
              ∑ _v ∈ f_b, (1 / 3 : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro v _
            rw [← Finset.mul_sum, hSumEach v, mul_one]
          rw [hInner, Finset.sum_const, hf_card, nsmul_eq_mul]
          norm_num
        · intro u hu_not_gb
          rw [hPiBary3 f_b hf_card u]
          refine Finset.sum_eq_zero ?_
          intro v hv
          have hu_not_τ : u ∉ τ_of v := fun huτ => hu_not_gb (hτ_sub_gb v hv huτ)
          simp only [simpBarycenter, hu_not_τ, ↓reduceIte, mul_zero]
      have hw_bdry : w_b ∈ K₁.bdryCarrier :=
        (hBdry_π w_b hw_carr).mp ⟨g_b, hg_bdry, hπ_in_gb⟩
      rcases hw_bdry with ⟨f'_b, hf'_bdry, hw_in_f'⟩
      have hf_sub_f' : f_b ⊆ f'_b := by
        intro v hv
        by_contra hv_not_f'
        have hZero : w_b v = 0 := hw_in_f'.2.2 v hv_not_f'
        simp only [w_b, simpBarycenter, hv, ↓reduceIte, hf_card] at hZero
        norm_num at hZero
      have hEqF : f_b = f'_b :=
        Finset.eq_of_subset_of_card_le hf_sub_f' (by rw [hf'_bdry.1, hf_card])
      exact hEqF ▸ hf'_bdry

  exact ⟨K₁, π_sd, σ_sd, τ_of, q_orig,
    hFC1_1, hCont_σ, hMaps_π, hMaps_σ, hLeftInv, hRightInv, hBdry_π,
    hInj_τ, hVert_τ, hSing_q, hRange, hParent_1, hFixed_mem,
    hFixed_uniq, hFlag_fwd, hFlag_bwd, hBdryFace_1⟩


theorem cut2e_sd1_shell_lifts_and_h1_active : ∀ (W₁₁ K K₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (S_mid_K : Set (Fin K.n → ℝ))
    (r₂ r₃ α_safe c₁ : ℝ)
    (v_r2_K v_r3_K : Fin 4 → Fin K.n)
    (X₀ : Finset (Fin K.n))
    (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ))
    (h_K : Fin K.n → ℝ)
    (π_sd : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
    (τ_of : Fin K₁.n → Finset (Fin K.n))
    (q_orig : Fin K.n → Fin K₁.n),
    let U_act : Finset (Fin K.n) :=
      Finset.univ.filter (fun z : Fin K.n => ∃ t ∈ K.tets, z ∈ zhTetFinset t ∧ (zhTetFinset t ∩ X₀).Nonempty)
    let V_fix : Finset (Fin K.n) := Finset.univ \ U_act
    let ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := ι_K.comp π_sd
    let S_mid_1 : Set (Fin K₁.n → ℝ) := K₁.carrier ∩ (π_sd ⁻¹' S_mid_K)
    let v_r2_1 : Fin 4 → Fin K₁.n := fun j => q_orig (v_r2_K j)
    let v_r3_1 : Fin 4 → Fin K₁.n := fun j => q_orig (v_r3_K j)
    let X₀_1 : Finset (Fin K₁.n) := Finset.univ.filter (fun v : Fin K₁.n => τ_of v ⊆ X₀)
    let ψ_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ) := ψ_K ∘ π_sd
    let y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ) := y₂_K ∘ π_sd
    let h_1 : Fin K₁.n → ℝ := fun v => ((τ_of v).card : ℝ)⁻¹ * ∑ u ∈ τ_of v, h_K u
    0 < r₂ →
    r₂ < r₃ →
    r₃ < α_safe →
    (∀ t ∈ K.tets, (zhTetFinset t).card = 4) →
    wtHasOuterShell12 W₁₁ K t₀ ι_K S_mid_K r₂ r₃ v_r2_K v_r3_K →
    (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
      Disjoint (ι_K '' zhSimplexCarrier K.n (zhTetFinset t))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe)) →
    (∀ t ∈ K.tets,
      ∃ (ℓ_t m_t : R3 →ᵃ[ℝ] ℝ),
        (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |ℓ_t u - ℓ_t v| < 1 / 8 ∧ |m_t u - m_t v| < 1 / 8) ∧
        (∀ u ∈ stdTetSet3,
          ψ_K (zhStdTetEmbed K.n t u) = QuotientAddGroup.mk (ℓ_t u) ∧
          y₂_K (zhStdTetEmbed K.n t u) = QuotientAddGroup.mk (m_t u))) →
    (∀ v ∈ X₀, h_K v = c₁) →
    (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
      (∀ v ∈ zhTetFinset t, |h_K v - c₁| < 1 / 8 ∧ (h_K v = c₁ ↔ v ∈ X₀)) ∧
      (∀ w ∈ zhSimplexCarrier K.n (zhTetFinset t),
        ψ_K w = QuotientAddGroup.mk (∑ i : Fin K.n, w i * h_K i)) ∧
      ((∀ v ∈ zhTetFinset t \ X₀, h_K v < c₁) ∨
       (∀ v ∈ zhTetFinset t \ X₀, c₁ < h_K v))) →
    Function.Injective τ_of →
    (∀ v : Fin K₁.n,
      (τ_of v).Nonempty ∧
      (∃ t₀_k ∈ K.tets, τ_of v ⊆ zhTetFinset t₀_k) ∧
      π_sd (Pi.single v 1) = simpBarycenter K.n (τ_of v)) →
    (∀ z : Fin K.n, τ_of (q_orig z) = {z}) →
    (∀ s : Finset (Fin K.n),
      s ∈ Set.range τ_of ↔
        ((∃ z : Fin K.n, s = {z}) ∨
         (2 ≤ s.card ∧ ¬ (s ⊆ V_fix) ∧ ∃ t₀_k ∈ K.tets, s ⊆ zhTetFinset t₀_k))) →
    (∀ t ∈ K₁.tets, ∃ t₀_k ∈ K.tets, ∀ v ∈ zhTetFinset t, τ_of v ⊆ zhTetFinset t₀_k) →
    (∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix →
      (q_orig t₀_k.1, q_orig t₀_k.2.1, q_orig t₀_k.2.2.1, q_orig t₀_k.2.2.2) ∈ K₁.tets) →
    (∀ t ∈ K₁.tets, ∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix →
      (∀ v ∈ zhTetFinset t, τ_of v ⊆ zhTetFinset t₀_k) →
      t = (q_orig t₀_k.1, q_orig t₀_k.2.1, q_orig t₀_k.2.2.1, q_orig t₀_k.2.2.2)) →
    (∀ (s₁ : Finset (Fin K₁.n)) (g₀ : Finset (Fin K.n)),
      (∀ v ∈ s₁, τ_of v ⊆ g₀) →
      π_sd '' zhSimplexCarrier K₁.n s₁ ⊆ zhSimplexCarrier K.n g₀) ∧
    wtHasOuterShell12 W₁₁ K₁ t₀ ι_K₁ S_mid_1 r₂ r₃ v_r2_1 v_r3_1 ∧
    (∀ t ∈ K₁.tets,
      ∃ (ℓ'_t m'_t : R3 →ᵃ[ℝ] ℝ),
        (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |ℓ'_t u - ℓ'_t v| < 1 / 8 ∧ |m'_t u - m'_t v| < 1 / 8) ∧
        (∀ u ∈ stdTetSet3,
          ψ_1 (zhStdTetEmbed K₁.n t u) = QuotientAddGroup.mk (ℓ'_t u) ∧
          y₂_1 (zhStdTetEmbed K₁.n t u) = QuotientAddGroup.mk (m'_t u))) ∧
    (∀ v ∈ X₀_1, h_1 v = c₁) ∧
    (∀ t ∈ K₁.tets, (zhTetFinset t ∩ X₀_1).Nonempty →
      (∀ v ∈ zhTetFinset t, |h_1 v - c₁| < 1 / 8 ∧ (h_1 v = c₁ ↔ v ∈ X₀_1)) ∧
      (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
        ψ_1 w = QuotientAddGroup.mk (∑ i : Fin K₁.n, w i * h_1 i)) ∧
      ((∀ v ∈ zhTetFinset t \ X₀_1, h_1 v < c₁) ∨
       (∀ v ∈ zhTetFinset t \ X₀_1, c₁ < h_1 v))) :=
by
  intro W₁₁ K K₁ t₀ ι_K S_mid_K r₂ r₃ α_safe c₁ v_r2_K v_r3_K X₀ ψ_K y₂_K h_K
    π_sd τ_of q_orig
    U_act V_fix ι_K₁ S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    hr2_pos hr2_r3 hr3_α hCard4_K hShell_K hDisj_act_α hAff_K hhK_X0 hhK_act
    hInj_τ hVert_τ hSing_q hRange_τ hParent_1 hFixed_mem hFixed_uniq

  have hw_basis : ∀ w : Fin K₁.n → ℝ, w = ∑ v : Fin K₁.n, w v • Pi.single v (1 : ℝ) := by
    intro w
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h_eq : ∀ v : Fin K₁.n,
        w v * (Pi.single v (1 : ℝ) : Fin K₁.n → ℝ) j = if v = j then w j else 0 := by
      intro v
      by_cases hv : v = j
      · subst hv; simp
      · rw [Pi.single_eq_of_ne (Ne.symm hv), mul_zero]
        simp only [hv, ↓reduceIte]
    simp_rw [h_eq]
    simp

  have hπ_apply : ∀ (w : Fin K₁.n → ℝ) (u : Fin K.n),
      (π_sd w) u = ∑ v : Fin K₁.n, w v * simpBarycenter K.n (τ_of v) u := by
    intro w u
    conv_lhs => rw [hw_basis w]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, (hVert_τ v).2.2, Pi.smul_apply, smul_eq_mul]

  have hBary_nonneg : ∀ (s : Finset (Fin K.n)) (u : Fin K.n), 0 ≤ simpBarycenter K.n s u := by
    intro s u
    unfold simpBarycenter
    split_ifs
    · exact div_nonneg zero_le_one (Nat.cast_nonneg s.card)
    · exact le_refl 0

  have hBary_sum : ∀ {s : Finset (Fin K.n)}, s.Nonempty →
      ∑ u : Fin K.n, simpBarycenter K.n s u = 1 := by
    intro s hs
    have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
    unfold simpBarycenter
    rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt hc_pos)

  have hBary_pos : ∀ {s : Finset (Fin K.n)} {u : Fin K.n}, u ∈ s →
      0 < simpBarycenter K.n s u := by
    intro s u hu
    have hc_pos : (0 : ℝ) < (s.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, hu⟩)
    simp only [simpBarycenter, hu, ↓reduceIte]
    exact one_div_pos.mpr hc_pos

  have hSimp_π : ∀ (s₁ : Finset (Fin K₁.n)) (g₀ : Finset (Fin K.n)),
      (∀ v ∈ s₁, τ_of v ⊆ g₀) →
      π_sd '' zhSimplexCarrier K₁.n s₁ ⊆ zhSimplexCarrier K.n g₀ := by
    rintro s₁ g₀ hSub _ ⟨w, ⟨hw_nn, hw_sum, hw_supp⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u
      rw [hπ_apply]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (hw_nn v) (hBary_nonneg _ u)
    · simp_rw [hπ_apply]
      rw [Finset.sum_comm]
      have h_inner : ∀ v : Fin K₁.n,
          ∑ u : Fin K.n, w v * simpBarycenter K.n (τ_of v) u = w v := by
        intro v
        rw [← Finset.mul_sum, hBary_sum (hVert_τ v).1, mul_one]
      simp_rw [h_inner]
      exact hw_sum
    · intro u hu_not
      rw [hπ_apply]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v ∈ s₁
      · have hu_not_τ : u ∉ τ_of v := fun hu_τ => hu_not (hSub v hv hu_τ)
        simp only [simpBarycenter, hu_not_τ, ↓reduceIte, mul_zero]
      · rw [hw_supp v hv, zero_mul]

  have hPos_π : ∀ {w : Fin K₁.n → ℝ}, (∀ v : Fin K₁.n, 0 ≤ w v) →
      ∀ {v₀ : Fin K₁.n} {u : Fin K.n}, 0 < w v₀ → u ∈ τ_of v₀ → 0 < (π_sd w) u := by
    intro w hw_nn v₀ u hw_pos hu_τ
    rw [hπ_apply]
    have h_term : 0 < w v₀ * simpBarycenter K.n (τ_of v₀) u :=
      mul_pos hw_pos (hBary_pos hu_τ)
    have h_le : w v₀ * simpBarycenter K.n (τ_of v₀) u ≤
        ∑ v : Fin K₁.n, w v * simpBarycenter K.n (τ_of v) u :=
      Finset.single_le_sum (fun v _ => mul_nonneg (hw_nn v) (hBary_nonneg _ u))
        (Finset.mem_univ v₀)
    exact lt_of_lt_of_le h_term h_le

  have hq_inj : Function.Injective q_orig := by
    intro z₁ z₂ hEq
    have h1 := hSing_q z₁
    rw [hEq, hSing_q z₂] at h1
    exact (Finset.singleton_injective h1).symm

  have hπ_q : ∀ z : Fin K.n, π_sd (Pi.single (q_orig z) 1) = Pi.single z 1 := by
    intro z
    rw [(hVert_τ (q_orig z)).2.2, hSing_q z]
    ext u
    unfold simpBarycenter
    by_cases huz : u = z
    · subst huz; simp
    · simp [huz]

  have hHom_in_α : ∀ {r : ℝ}, 0 < r → r < α_safe →
      ∀ j : Fin 4, wtHomTetVert r j ∈ wtClosedHomTet α_safe := by
    intro r hr_pos hr_lt j
    let e_std : Fin 4 → R3 :=
      ![BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0,
        BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1]
    have hα_pos : 0 < α_safe := lt_trans hr_pos hr_lt
    let lam : ℝ := r / α_safe
    have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt hr_pos) (le_of_lt hα_pos)
    have hlam1 : lam ≤ 1 := le_of_lt ((div_lt_one hα_pos).mpr hr_lt)
    let v_hom : R3 := (1 - lam) • wtBary3 + lam • e_std j
    have hv_std : v_hom ∈ stdTetSet3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (fin_cases j <;> { simp [v_hom, wtBary3, e_std, BraidClosure.mkR3]; try linarith })
    refine ⟨v_hom, hv_std, ?_⟩
    have hs2 : α_safe * lam = r := mul_div_cancel₀ r (ne_of_gt hα_pos)
    have hs1 : (1 - α_safe) + α_safe * (1 - lam) = 1 - r := by linarith [hs2]
    dsimp only [v_hom, wtHomTetVert]
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, hs1, hs2]

  have hSingle_nn : ∀ {n : ℕ} (a i : Fin n), 0 ≤ (Pi.single a (1 : ℝ) : Fin n → ℝ) i := by
    intro n a i
    by_cases h : i = a
    · subst h; simp
    · rw [Pi.single_eq_of_ne h]

  have hSingle_in_simp : ∀ {n : ℕ} {z : Fin n} {s : Finset (Fin n)},
      z ∈ s → (Pi.single z (1 : ℝ) : Fin n → ℝ) ∈ zhSimplexCarrier n s := by
    intro n z s hz
    refine ⟨fun i => hSingle_nn z i, Fintype.sum_pi_single' z (1 : ℝ), ?_⟩
    intro i hi
    have hne : i ≠ z := by rintro rfl; exact hi hz
    rw [Pi.single_eq_of_ne hne]

  rcases hShell_K with ⟨hInj_r2, hInj_r3, hNe_23, hEmb_r2, hEmb_r3, hSmid_K, hPat_K, hUniq_K⟩

  have hVert_in_fix : ∀ {z : Fin K.n} {r : ℝ} {j : Fin 4},
      0 < r → r < α_safe →
      ι_K (Pi.single z 1) = zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r j) →
      z ∈ V_fix := by
    intro z r j hr_pos hr_lt hEmb
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ z, fun hz_act => ?_⟩
    rcases (Finset.mem_filter.mp hz_act).2 with ⟨t_k, ht_k, hz_t, hne⟩
    have hy1 : ι_K (Pi.single z 1) ∈ ι_K '' zhSimplexCarrier K.n (zhTetFinset t_k) :=
      ⟨Pi.single z 1, hSingle_in_simp hz_t, rfl⟩
    have hy2 : ι_K (Pi.single z 1) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe := by
      rw [hEmb]
      exact ⟨wtHomTetVert r j, hHom_in_α hr_pos hr_lt j, rfl⟩
    exact Set.disjoint_left.mp (hDisj_act_α t_k ht_k hne) hy1 hy2

  have hShell_fix : ∀ j : Fin 4, v_r2_K j ∈ V_fix ∧ v_r3_K j ∈ V_fix := fun j =>
    ⟨hVert_in_fix hr2_pos (lt_trans hr2_r3 hr3_α) (hEmb_r2 j),
     hVert_in_fix (lt_trans hr2_pos hr2_r3) hr3_α (hEmb_r3 j)⟩

  have hSlot_fix : ∀ (b : Bool) (idx : Fin 4),
      (if b then v_r2_K idx else v_r3_K idx) ∈ V_fix := by
    intro b idx
    cases b
    · exact (hShell_fix idx).2
    · exact (hShell_fix idx).1

  have hSlot_q : ∀ (b : Bool) (idx : Fin 4),
      q_orig (if b then v_r2_K idx else v_r3_K idx) =
        if b then v_r2_1 idx else v_r3_1 idx := by
    intro b idx
    cases b <;> rfl

  have hPat_sub_fix : ∀ pat : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool,
      zhTetFinset
        (if pat.2.2.2.2.1 then v_r2_K pat.1 else v_r3_K pat.1,
         if pat.2.2.2.2.2.1 then v_r2_K pat.2.1 else v_r3_K pat.2.1,
         if pat.2.2.2.2.2.2.1 then v_r2_K pat.2.2.1 else v_r3_K pat.2.2.1,
         if pat.2.2.2.2.2.2.2 then v_r2_K pat.2.2.2.1 else v_r3_K pat.2.2.2.1) ⊆ V_fix := by
    intro pat z hz
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hSlot_fix _ _
    · exact hSlot_fix _ _
    · exact hSlot_fix _ _
    · exact hSlot_fix _ _

  have hPat_1 : ∀ pat ∈ wtShell12Pattern,
      let u0 := if pat.2.2.2.2.1 then v_r2_1 pat.1 else v_r3_1 pat.1
      let u1 := if pat.2.2.2.2.2.1 then v_r2_1 pat.2.1 else v_r3_1 pat.2.1
      let u2 := if pat.2.2.2.2.2.2.1 then v_r2_1 pat.2.2.1 else v_r3_1 pat.2.2.1
      let u3 := if pat.2.2.2.2.2.2.2 then v_r2_1 pat.2.2.2.1 else v_r3_1 pat.2.2.2.1
      (u0, u1, u2, u3) ∈ K₁.tets := by
    intro pat hpat
    have hmem := hFixed_mem _ (hPat_K pat hpat) (hPat_sub_fix pat)
    simpa only [hSlot_q] using hmem

  have hUniq_1 : ∀ t ∈ K₁.tets, (∃ j : Fin 4, v_r2_1 j ∈ zhTetFinset t) →
      ∃ pat ∈ wtShell12Pattern,
        let u0 := if pat.2.2.2.2.1 then v_r2_1 pat.1 else v_r3_1 pat.1
        let u1 := if pat.2.2.2.2.2.1 then v_r2_1 pat.2.1 else v_r3_1 pat.2.1
        let u2 := if pat.2.2.2.2.2.2.1 then v_r2_1 pat.2.2.1 else v_r3_1 pat.2.2.1
        let u3 := if pat.2.2.2.2.2.2.2 then v_r2_1 pat.2.2.2.1 else v_r3_1 pat.2.2.2.1
        t = (u0, u1, u2, u3) := by
    rintro t ht ⟨j, hj⟩
    obtain ⟨t₀_k, ht₀_k, hSub_t⟩ := hParent_1 t ht
    have hj_k : v_r2_K j ∈ zhTetFinset t₀_k := by
      have hsub_j := hSub_t (v_r2_1 j) hj
      change τ_of (q_orig (v_r2_K j)) ⊆ zhTetFinset t₀_k at hsub_j
      rw [hSing_q] at hsub_j
      exact Finset.singleton_subset_iff.mp hsub_j
    obtain ⟨pat, hpat, ht₀_eq⟩ := hUniq_K t₀_k ht₀_k ⟨j, hj_k⟩
    have ht₀_fix : zhTetFinset t₀_k ⊆ V_fix := by
      rw [ht₀_eq]
      exact hPat_sub_fix pat
    have ht_eq := hFixed_uniq t ht t₀_k ht₀_k ht₀_fix hSub_t
    refine ⟨pat, hpat, ?_⟩
    rw [ht_eq, ht₀_eq]
    simp only [hSlot_q]

  have hFace_in_tet1 : ∀ i : Fin 4, ∃ t_i ∈ K₁.tets,
      (Finset.univ.erase i).image v_r2_1 ⊆ zhTetFinset t_i := by
    intro i
    fin_cases i
    · refine ⟨_, hPat_1 (1, 1, 3, 2, false, true, true, true) (by simp [wtShell12Pattern]), ?_⟩
      rintro v hv
      rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
      have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk).1
      fin_cases k
      · exact absurd rfl hk_ne
      · simp [zhTetFinset]
      · simp [zhTetFinset]
      · simp [zhTetFinset]
    · refine ⟨_, hPat_1 (0, 0, 2, 3, false, true, true, true) (by simp [wtShell12Pattern]), ?_⟩
      rintro v hv
      rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
      have hk_ne : k ≠ 1 := (Finset.mem_erase.mp hk).1
      fin_cases k
      · simp [zhTetFinset]
      · exact absurd rfl hk_ne
      · simp [zhTetFinset]
      · simp [zhTetFinset]
    · refine ⟨_, hPat_1 (0, 0, 3, 1, false, true, true, true) (by simp [wtShell12Pattern]), ?_⟩
      rintro v hv
      rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
      have hk_ne : k ≠ 2 := (Finset.mem_erase.mp hk).1
      fin_cases k
      · simp [zhTetFinset]
      · simp [zhTetFinset]
      · exact absurd rfl hk_ne
      · simp [zhTetFinset]
    · refine ⟨_, hPat_1 (0, 0, 1, 2, false, true, true, true) (by simp [wtShell12Pattern]), ?_⟩
      rintro v hv
      rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
      have hk_ne : k ≠ 3 := (Finset.mem_erase.mp hk).1
      fin_cases k
      · simp [zhTetFinset]
      · simp [zhTetFinset]
      · simp [zhTetFinset]
      · exact absurd rfl hk_ne

  have hSmid_1 : S_mid_1 = (⋃ i : Fin 4, zhSimplexCarrier K₁.n
      ((Finset.univ.erase i).image v_r2_1)) := by
    ext w
    constructor
    · rintro ⟨⟨t_w, _, hw_nn, hw_sum, _⟩, hw_pre⟩
      have hπ_in : π_sd w ∈ S_mid_K := hw_pre
      rw [hSmid_K, Set.mem_iUnion] at hπ_in
      rcases hπ_in with ⟨i, hπ_simp⟩
      rw [Set.mem_iUnion]
      refine ⟨i, hw_nn, hw_sum, ?_⟩
      intro v hv_not
      by_contra hw_ne
      have hw_pos : 0 < w v := lt_of_le_of_ne (hw_nn v) (Ne.symm hw_ne)
      have hτ_img : τ_of v ⊆ (Finset.univ.erase i).image v_r2_K := by
        intro u hu_τ
        have hu_pos : 0 < (π_sd w) u := hPos_π hw_nn hw_pos hu_τ
        by_contra hu_not
        have hu_zero : (π_sd w) u = 0 := hπ_simp.2.2 u hu_not
        linarith
      have hτ_fix : τ_of v ⊆ V_fix := by
        intro u hu_τ
        rcases Finset.mem_image.mp (hτ_img hu_τ) with ⟨k, _, rfl⟩
        exact (hShell_fix k).1
      rcases (hRange_τ (τ_of v)).mp ⟨v, rfl⟩ with ⟨z, hz_eq⟩ | ⟨_, hnot_fix, _⟩
      · have hz_mem : z ∈ (Finset.univ.erase i).image v_r2_K :=
          hτ_img (hz_eq ▸ Finset.mem_singleton_self z)
        rcases Finset.mem_image.mp hz_mem with ⟨k, hk_er, rfl⟩
        have hv_eq : v = v_r2_1 k := by
          apply hInj_τ
          rw [hz_eq]
          exact (hSing_q (v_r2_K k)).symm
        exact hv_not (hv_eq ▸ Finset.mem_image_of_mem v_r2_1 hk_er)
      · exact hnot_fix hτ_fix
    · intro hw_u
      rw [Set.mem_iUnion] at hw_u
      rcases hw_u with ⟨i, hw_simp⟩
      obtain ⟨t_i, ht_i, hsub_ti⟩ := hFace_in_tet1 i
      have hw_carr : w ∈ K₁.carrier :=
        ⟨t_i, ht_i, hw_simp.1, hw_simp.2.1,
          fun v hv => hw_simp.2.2 v (fun hv' => hv (hsub_ti hv'))⟩
      have hSub_face : ∀ v ∈ (Finset.univ.erase i).image v_r2_1,
          τ_of v ⊆ (Finset.univ.erase i).image v_r2_K := by
        rintro v hv
        rcases Finset.mem_image.mp hv with ⟨k, hk_er, rfl⟩
        change τ_of (q_orig (v_r2_K k)) ⊆ (Finset.univ.erase i).image v_r2_K
        rw [hSing_q]
        exact Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem v_r2_K hk_er)
      have hπ_face : π_sd w ∈ zhSimplexCarrier K.n ((Finset.univ.erase i).image v_r2_K) :=
        hSimp_π _ _ hSub_face ⟨w, hw_simp, rfl⟩
      have hπ_smid : π_sd w ∈ S_mid_K := by
        rw [hSmid_K, Set.mem_iUnion]
        exact ⟨i, hπ_face⟩
      exact ⟨hw_carr, hπ_smid⟩

  have hShell_1 : wtHasOuterShell12 W₁₁ K₁ t₀ ι_K₁ S_mid_1 r₂ r₃ v_r2_1 v_r3_1 := by
    refine ⟨hq_inj.comp hInj_r2, hq_inj.comp hInj_r3,
      fun i j h => hNe_23 i j (hq_inj h), ?_, ?_, hSmid_1, hPat_1, hUniq_1⟩
    · intro j
      change ι_K (π_sd (Pi.single (q_orig (v_r2_K j)) 1)) =
        zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₂ j)
      rw [hπ_q, hEmb_r2]
    · intro j
      change ι_K (π_sd (Pi.single (q_orig (v_r3_K j)) 1)) =
        zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₃ j)
      rw [hπ_q, hEmb_r3]

  have hEmbed_in_simp : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) {u : R3},
      u ∈ stdTetSet3 → zhStdTetEmbed n t u ∈ zhSimplexCarrier n (zhTetFinset t) := by
    intro n t u ⟨hu0, hu1, hu2, husum⟩
    have hc0 : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp [zhStdTetEmbed, zhTetBaryComb]
      have h0 := mul_nonneg hc0 (hSingle_nn t.1 i)
      have h1 := mul_nonneg hu0 (hSingle_nn t.2.1 i)
      have h2 := mul_nonneg hu1 (hSingle_nn t.2.2.1 i)
      have h3 := mul_nonneg hu2 (hSingle_nn t.2.2.2 i)
      linarith
    · simp [zhStdTetEmbed, zhTetBaryComb, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    · intro i hi_not
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not
      rcases hi_not with ⟨hne0, hne1, hne2, hne3⟩
      simp [zhStdTetEmbed, zhTetBaryComb,
        Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1,
        Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hne3]

  have hAff_1 : ∀ t ∈ K₁.tets,
      ∃ (ℓ'_t m'_t : R3 →ᵃ[ℝ] ℝ),
        (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |ℓ'_t u - ℓ'_t v| < 1 / 8 ∧ |m'_t u - m'_t v| < 1 / 8) ∧
        (∀ u ∈ stdTetSet3,
          ψ_1 (zhStdTetEmbed K₁.n t u) = QuotientAddGroup.mk (ℓ'_t u) ∧
          y₂_1 (zhStdTetEmbed K₁.n t u) = QuotientAddGroup.mk (m'_t u)) := by
    intro t ht
    obtain ⟨⟨x₀, x₁, x₂, x₃⟩, ht₀_k, hSub_t⟩ := hParent_1 t ht
    obtain ⟨ℓ_0, m_0, hDiam_0, hLift_0⟩ := hAff_K (x₀, x₁, x₂, x₃) ht₀_k
    have hCard4 : ({x₀, x₁, x₂, x₃} : Finset (Fin K.n)).card = 4 :=
      hCard4_K (x₀, x₁, x₂, x₃) ht₀_k
    have hNoSub3 : ∀ a b c : Fin K.n, ¬ (({x₀, x₁, x₂, x₃} : Finset (Fin K.n)) ⊆ {a, b, c}) := by
      intro a b c hsub
      have hle := (Finset.card_le_card hsub).trans Finset.card_le_three
      omega
    have hx01 : x₀ ≠ x₁ := by rintro rfl; exact hNoSub3 x₀ x₂ x₃ (by intro y; simp)
    have hx02 : x₀ ≠ x₂ := by rintro rfl; exact hNoSub3 x₀ x₁ x₃ (by intro y; simp; tauto)
    have hx03 : x₀ ≠ x₃ := by rintro rfl; exact hNoSub3 x₀ x₁ x₂ (by intro y; simp; tauto)
    have hx12 : x₁ ≠ x₂ := by rintro rfl; exact hNoSub3 x₀ x₁ x₃ (by intro y; simp)
    have hx13 : x₁ ≠ x₃ := by rintro rfl; exact hNoSub3 x₀ x₁ x₂ (by intro y; simp; tauto)
    have hx23 : x₂ ≠ x₃ := by rintro rfl; exact hNoSub3 x₀ x₁ x₂ (by intro y; simp)
    let R_coord : (Fin K.n → ℝ) →ₗ[ℝ] R3 := fc1sbTetCoordProj (x₀, x₁, x₂, x₃)
    let e₀ : Fin K₁.n → ℝ := Pi.single t.1 1
    let d₁ : Fin K₁.n → ℝ := Pi.single t.2.1 1 - Pi.single t.1 1
    let d₂ : Fin K₁.n → ℝ := Pi.single t.2.2.1 1 - Pi.single t.1 1
    let d₃ : Fin K₁.n → ℝ := Pi.single t.2.2.2 1 - Pi.single t.1 1
    let L_t : R3 →ₗ[ℝ] (Fin K₁.n → ℝ) := {
      toFun := fun u => u 0 • d₁ + u 1 • d₂ + u 2 • d₃
      map_add' := fun u v => by
        ext i
        simp only [PiLp.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r u => by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.add_apply, Pi.smul_apply]
        ring
    }
    let E_t : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ) :=
      L_t.toAffineMap + AffineMap.const ℝ R3 e₀
    have hEt_eq : ∀ u : R3, E_t u = zhStdTetEmbed K₁.n t u := by
      intro u
      ext i
      simp [E_t, L_t, e₀, d₁, d₂, d₃, AffineMap.coe_add, LinearMap.coe_toAffineMap,
        zhStdTetEmbed, zhTetBaryComb]
      ring
    let A_sub : R3 →ᵃ[ℝ] R3 := R_coord.toAffineMap.comp (π_sd.toAffineMap.comp E_t)
    have hA_prop : ∀ {u : R3}, u ∈ stdTetSet3 →
        A_sub u ∈ stdTetSet3 ∧
          zhStdTetEmbed K.n (x₀, x₁, x₂, x₃) (A_sub u) = π_sd (zhStdTetEmbed K₁.n t u) := by
      intro u hu
      let z : Fin K.n → ℝ := π_sd (zhStdTetEmbed K₁.n t u)
      have hz_mem : z ∈ zhSimplexCarrier K.n (zhTetFinset (x₀, x₁, x₂, x₃)) :=
        hSimp_π (zhTetFinset t) (zhTetFinset (x₀, x₁, x₂, x₃)) hSub_t
          ⟨zhStdTetEmbed K₁.n t u, hEmbed_in_simp t hu, rfl⟩
      rcases hz_mem with ⟨hz_nn, hz_sum, hz_supp⟩
      have hz_sum4 : z x₀ + z x₁ + z x₂ + z x₃ = 1 := by
        have hsub_eq : ∑ i ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin K.n)), z i = ∑ i : Fin K.n, z i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz_supp i hi)
        rw [Finset.sum_insert (by simp [hx01, hx02, hx03]),
            Finset.sum_insert (by simp [hx12, hx13]),
            Finset.sum_insert (by simp [hx23]),
            Finset.sum_singleton, hz_sum] at hsub_eq
        linarith
      have hA_eq : A_sub u = R_coord z := by
        simp only [A_sub, AffineMap.comp_apply, LinearMap.coe_toAffineMap, hEt_eq, z]
      have hA0 : (A_sub u) 0 = z x₁ := by simp [hA_eq, R_coord, fc1sbTetCoordProj, BraidClosure.mkR3]
      have hA1 : (A_sub u) 1 = z x₂ := by simp [hA_eq, R_coord, fc1sbTetCoordProj, BraidClosure.mkR3]
      have hA2 : (A_sub u) 2 = z x₃ := by simp [hA_eq, R_coord, fc1sbTetCoordProj, BraidClosure.mkR3]
      have hA_std : A_sub u ∈ stdTetSet3 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hA0]; exact hz_nn x₁
        · rw [hA1]; exact hz_nn x₂
        · rw [hA2]; exact hz_nn x₃
        · rw [hA0, hA1, hA2]; linarith [hz_nn x₀, hz_sum4]
      refine ⟨hA_std, ?_⟩
      ext i
      change (zhStdTetEmbed K.n (x₀, x₁, x₂, x₃) (A_sub u)) i = z i
      have h_lhs : (zhStdTetEmbed K.n (x₀, x₁, x₂, x₃) (A_sub u)) i =
          z x₀ * (Pi.single x₀ (1 : ℝ) : Fin K.n → ℝ) i +
          z x₁ * (Pi.single x₁ (1 : ℝ) : Fin K.n → ℝ) i +
          z x₂ * (Pi.single x₂ (1 : ℝ) : Fin K.n → ℝ) i +
          z x₃ * (Pi.single x₃ (1 : ℝ) : Fin K.n → ℝ) i := by
        simp [zhStdTetEmbed, zhTetBaryComb, hA0, hA1, hA2]
        left
        linarith [hz_sum4]
      rw [h_lhs]
      by_cases hi0 : i = x₀
      · subst hi0
        simp [Pi.single_eq_of_ne hx01, Pi.single_eq_of_ne hx02, Pi.single_eq_of_ne hx03]
      · by_cases hi1 : i = x₁
        · subst hi1
          simp [Pi.single_eq_of_ne (Ne.symm hx01), Pi.single_eq_of_ne hx12, Pi.single_eq_of_ne hx13]
        · by_cases hi2 : i = x₂
          · subst hi2
            simp [Pi.single_eq_of_ne (Ne.symm hx02), Pi.single_eq_of_ne (Ne.symm hx12),
              Pi.single_eq_of_ne hx23]
          · by_cases hi3 : i = x₃
            · subst hi3
              simp [Pi.single_eq_of_ne (Ne.symm hx03), Pi.single_eq_of_ne (Ne.symm hx13),
                Pi.single_eq_of_ne (Ne.symm hx23)]
            · have hi_not : i ∉ zhTetFinset (x₀, x₁, x₂, x₃) := by
                simp [zhTetFinset, hi0, hi1, hi2, hi3]
              rw [hz_supp i hi_not]
              simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
    refine ⟨ℓ_0.comp A_sub, m_0.comp A_sub, ?_, ?_⟩
    · intro u hu v hv
      simp only [AffineMap.comp_apply]
      exact hDiam_0 (A_sub u) (hA_prop hu).1 (A_sub v) (hA_prop hv).1
    · intro u hu
      obtain ⟨hA_std, hA_rec⟩ := hA_prop hu
      simp only [AffineMap.comp_apply]
      change ψ_K (π_sd (zhStdTetEmbed K₁.n t u)) = QuotientAddGroup.mk (ℓ_0 (A_sub u)) ∧
        y₂_K (π_sd (zhStdTetEmbed K₁.n t u)) = QuotientAddGroup.mk (m_0 (A_sub u))
      rw [← hA_rec]
      exact hLift_0 (A_sub u) hA_std

  have hG2 : ∀ v ∈ X₀_1, h_1 v = c₁ := by
    intro v hv
    have hτ_X0 : τ_of v ⊆ X₀ := (Finset.mem_filter.mp hv).2
    have hc_ne : ((τ_of v).card : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (Finset.card_pos.mpr (hVert_τ v).1))
    dsimp only [h_1]
    rw [Finset.sum_congr rfl (fun u hu => hhK_X0 u (hτ_X0 hu)),
        Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hc_ne]

  have hSum_adj : ∀ w : Fin K₁.n → ℝ,
      ∑ u : Fin K.n, (π_sd w) u * h_K u = ∑ v : Fin K₁.n, w v * h_1 v := by
    intro w
    have h_bary_h : ∀ v : Fin K₁.n,
        ∑ u : Fin K.n, simpBarycenter K.n (τ_of v) u * h_K u = h_1 v := by
      intro v
      unfold simpBarycenter
      simp only [ite_mul, zero_mul, one_div]
      rw [Fintype.sum_ite_mem, ← Finset.mul_sum]
    simp_rw [hπ_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum, h_bary_h v]

  have hG3 : ∀ t ∈ K₁.tets, (zhTetFinset t ∩ X₀_1).Nonempty →
      (∀ v ∈ zhTetFinset t, |h_1 v - c₁| < 1 / 8 ∧ (h_1 v = c₁ ↔ v ∈ X₀_1)) ∧
      (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
        ψ_1 w = QuotientAddGroup.mk (∑ i : Fin K₁.n, w i * h_1 i)) ∧
      ((∀ v ∈ zhTetFinset t \ X₀_1, h_1 v < c₁) ∨
       (∀ v ∈ zhTetFinset t \ X₀_1, c₁ < h_1 v)) := by
    rintro t ht ⟨v₀, hv₀_inter⟩
    obtain ⟨t₀_k, ht₀_k, hSub_t⟩ := hParent_1 t ht
    rcases Finset.mem_inter.mp hv₀_inter with ⟨hv₀_t, hv₀_X1⟩
    have hv₀_sub : τ_of v₀ ⊆ X₀ := (Finset.mem_filter.mp hv₀_X1).2
    obtain ⟨u₀, hu₀_τ⟩ := (hVert_τ v₀).1
    have hne_0 : (zhTetFinset t₀_k ∩ X₀).Nonempty :=
      ⟨u₀, Finset.mem_inter.mpr ⟨hSub_t v₀ hv₀_t hu₀_τ, hv₀_sub hu₀_τ⟩⟩
    obtain ⟨hhK_bd, hhK_ψ, hhK_sign⟩ := hhK_act t₀_k ht₀_k hne_0
    have hSign_1 : (∀ v ∈ zhTetFinset t \ X₀_1, h_1 v < c₁) ∨
        (∀ v ∈ zhTetFinset t \ X₀_1, c₁ < h_1 v) := by
      rcases hhK_sign with h_neg | h_pos
      · left
        intro v hv_sdiff
        rcases Finset.mem_sdiff.mp hv_sdiff with ⟨hv_t, hv_not_X1⟩
        have hnot_sub : ¬ (τ_of v ⊆ X₀) := fun hsub =>
          hv_not_X1 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hsub⟩)
        obtain ⟨u_star, hu_star_τ, hu_star_not_X0⟩ := Finset.not_subset.mp hnot_sub
        have hc_pos : (0 : ℝ) < ((τ_of v).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr (hVert_τ v).1)
        have hsum_lt : ∑ u ∈ τ_of v, h_K u < ∑ _u ∈ τ_of v, c₁ := by
          refine Finset.sum_lt_sum (fun u hu => ?_)
            ⟨u_star, hu_star_τ, h_neg u_star (Finset.mem_sdiff.mpr ⟨hSub_t v hv_t hu_star_τ, hu_star_not_X0⟩)⟩
          by_cases hu_X0 : u ∈ X₀
          · exact le_of_eq (hhK_X0 u hu_X0)
          · exact le_of_lt (h_neg u (Finset.mem_sdiff.mpr ⟨hSub_t v hv_t hu, hu_X0⟩))
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
        dsimp only [h_1]
        calc ((τ_of v).card : ℝ)⁻¹ * ∑ u ∈ τ_of v, h_K u
            < ((τ_of v).card : ℝ)⁻¹ * (((τ_of v).card : ℝ) * c₁) :=
              mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hc_pos)
          _ = c₁ := inv_mul_cancel_left₀ (ne_of_gt hc_pos) c₁
      · right
        intro v hv_sdiff
        rcases Finset.mem_sdiff.mp hv_sdiff with ⟨hv_t, hv_not_X1⟩
        have hnot_sub : ¬ (τ_of v ⊆ X₀) := fun hsub =>
          hv_not_X1 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hsub⟩)
        obtain ⟨u_star, hu_star_τ, hu_star_not_X0⟩ := Finset.not_subset.mp hnot_sub
        have hc_pos : (0 : ℝ) < ((τ_of v).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr (hVert_τ v).1)
        have hsum_lt : ∑ _u ∈ τ_of v, c₁ < ∑ u ∈ τ_of v, h_K u := by
          refine Finset.sum_lt_sum (fun u hu => ?_)
            ⟨u_star, hu_star_τ, h_pos u_star (Finset.mem_sdiff.mpr ⟨hSub_t v hv_t hu_star_τ, hu_star_not_X0⟩)⟩
          by_cases hu_X0 : u ∈ X₀
          · exact le_of_eq (hhK_X0 u hu_X0).symm
          · exact le_of_lt (h_pos u (Finset.mem_sdiff.mpr ⟨hSub_t v hv_t hu, hu_X0⟩))
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
        dsimp only [h_1]
        calc c₁ = ((τ_of v).card : ℝ)⁻¹ * (((τ_of v).card : ℝ) * c₁) :=
              (inv_mul_cancel_left₀ (ne_of_gt hc_pos) c₁).symm
          _ < ((τ_of v).card : ℝ)⁻¹ * ∑ u ∈ τ_of v, h_K u :=
              mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hc_pos)
    refine ⟨?_, ?_, hSign_1⟩
    · intro v hv_t
      have hc_pos : (0 : ℝ) < ((τ_of v).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (hVert_τ v).1)
      have hc_inv_pos : (0 : ℝ) < ((τ_of v).card : ℝ)⁻¹ := inv_pos.mpr hc_pos
      have hdiff_eq : h_1 v - c₁ = ((τ_of v).card : ℝ)⁻¹ * ∑ u ∈ τ_of v, (h_K u - c₁) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
            inv_mul_cancel_left₀ (ne_of_gt hc_pos)]
      have h_abs_lt : |h_1 v - c₁| < 1 / 8 := by
        rw [hdiff_eq, abs_mul, abs_of_pos hc_inv_pos]
        have hsum_le : |∑ u ∈ τ_of v, (h_K u - c₁)| ≤ ∑ u ∈ τ_of v, |h_K u - c₁| :=
          Finset.abs_sum_le_sum_abs _ _
        have hsum_lt : ∑ u ∈ τ_of v, |h_K u - c₁| < ∑ _u ∈ τ_of v, (1 / 8 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty (hVert_τ v).1
            (fun u hu => (hhK_bd u (hSub_t v hv_t hu)).1)
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
        calc ((τ_of v).card : ℝ)⁻¹ * |∑ u ∈ τ_of v, (h_K u - c₁)|
            ≤ ((τ_of v).card : ℝ)⁻¹ * ∑ u ∈ τ_of v, |h_K u - c₁| :=
              mul_le_mul_of_nonneg_left hsum_le (le_of_lt hc_inv_pos)
          _ < ((τ_of v).card : ℝ)⁻¹ * (((τ_of v).card : ℝ) * (1 / 8 : ℝ)) :=
              mul_lt_mul_of_pos_left hsum_lt hc_inv_pos
          _ = 1 / 8 := inv_mul_cancel_left₀ (ne_of_gt hc_pos) (1 / 8)
      refine ⟨h_abs_lt, ⟨?_, fun hv_X1 => hG2 v hv_X1⟩⟩
      intro heq
      by_contra hv_not_X1
      have hv_sdiff : v ∈ zhTetFinset t \ X₀_1 := Finset.mem_sdiff.mpr ⟨hv_t, hv_not_X1⟩
      rcases hSign_1 with h_neg | h_pos
      · linarith [h_neg v hv_sdiff]
      · linarith [h_pos v hv_sdiff]
    · intro w hw
      have hπ_w : π_sd w ∈ zhSimplexCarrier K.n (zhTetFinset t₀_k) :=
        hSimp_π (zhTetFinset t) (zhTetFinset t₀_k) hSub_t ⟨w, hw, rfl⟩
      change ψ_K (π_sd w) = QuotientAddGroup.mk (∑ i : Fin K₁.n, w i * h_1 i)
      rw [hhK_ψ (π_sd w) hπ_w, hSum_adj w]

  exact ⟨hSimp_π, hShell_1, hAff_1, hG2, hG3⟩


theorem cut2e_sd1_flag_tris_carrier_and_flanking : ∀ (K K₁ : ZHCombMan3)
    (X₀ : Finset (Fin K.n))
    (c₁ : ℝ)
    (h_K : Fin K.n → ℝ)
    (π_sd : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
    (τ_of : Fin K₁.n → Finset (Fin K.n))
    (q_orig : Fin K.n → Fin K₁.n),
    let X₀_1 : Finset (Fin K₁.n) := Finset.univ.filter (fun v : Fin K₁.n => τ_of v ⊆ X₀)
    let h_1 : Fin K₁.n → ℝ := fun v => ((τ_of v).card : ℝ)⁻¹ * ∑ u ∈ τ_of v, h_K u
    let trisX₀ := fc1SurfTris K X₀
    let trisX₁ := fc1SurfTris K₁ X₀_1
    IsFC1CombMan3 K →
    (∀ t ∈ K₁.tets, (zhTetFinset t).card = 4) →
    surf2Verts K.n trisX₀ = X₀ →
    (∀ t₀_k ∈ K.tets, ¬ (zhTetFinset t₀_k ⊆ X₀)) →
    (∀ e₀ : Finset (Fin K.n), e₀.card = 2 → e₀ ⊆ X₀ →
      (∃ t₀_k ∈ K.tets, e₀ ⊆ zhTetFinset t₀_k) → e₀ ∈ surf2Edges K.n trisX₀) →
    (∀ u ∈ X₀, h_K u = c₁) →
    (∀ f₀ ∈ trisX₀,
      ¬ K.isBdryFace f₀ ∧
      (∃ t_neg_0 ∈ K.tets, f₀ ⊆ zhTetFinset t_neg_0 ∧ ∀ u ∈ zhTetFinset t_neg_0 \ f₀, h_K u < c₁) ∧
      (∃ t_pos_0 ∈ K.tets, f₀ ⊆ zhTetFinset t_pos_0 ∧ ∀ u ∈ zhTetFinset t_pos_0 \ f₀, c₁ < h_K u)) →
    Function.Injective τ_of →
    (∀ v : Fin K₁.n,
      (τ_of v).Nonempty ∧
      (∃ t₀_k ∈ K.tets, τ_of v ⊆ zhTetFinset t₀_k) ∧
      π_sd (Pi.single v 1) = simpBarycenter K.n (τ_of v)) →
    (∀ z : Fin K.n, τ_of (q_orig z) = {z}) →
    (∀ t ∈ K₁.tets, (∃ v ∈ zhTetFinset t, (τ_of v ∩ X₀).Nonempty) →
      ∃ t₀_k ∈ K.tets,
        ∃ p₀ p₁ p₂ p₃ : Fin K.n,
          [p₀, p₁, p₂, p₃].Nodup ∧
          ({p₀, p₁, p₂, p₃} : Finset (Fin K.n)) = zhTetFinset t₀_k ∧
          (zhTetFinset t).image τ_of =
            {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}}) →
    (∀ t₀_k ∈ K.tets, (zhTetFinset t₀_k ∩ X₀).Nonempty →
      ∀ p₀ p₁ p₂ p₃ : Fin K.n,
        [p₀, p₁, p₂, p₃].Nodup →
        ({p₀, p₁, p₂, p₃} : Finset (Fin K.n)) = zhTetFinset t₀_k →
        ∃ t ∈ K₁.tets,
          (zhTetFinset t).image τ_of =
            {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}}) →
    (∀ f_b : Finset (Fin K₁.n),
      K₁.isBdryFace f_b ↔
        (f_b.card = 3 ∧
         (∃ t ∈ K₁.tets, f_b ⊆ zhTetFinset t) ∧
         ∃ g_b : Finset (Fin K.n), K.isBdryFace g_b ∧ ∀ v ∈ f_b, τ_of v ⊆ g_b)) →
    (∀ s : Finset (Fin K.n),
      (∃ v ∈ X₀_1, τ_of v = s) ↔
        ((∃ u ∈ X₀, s = {u}) ∨ s ∈ surf2Edges K.n trisX₀ ∨ s ∈ trisX₀)) ∧
    (∀ f₁ : Finset (Fin K₁.n),
      f₁ ∈ trisX₁ ↔
        (f₁.card = 3 ∧
         ∃ q₀ q₁ q₂ : Fin K.n,
           [q₀, q₁, q₂].Nodup ∧
           ({q₀, q₁, q₂} : Finset (Fin K.n)) ∈ trisX₀ ∧
           f₁.image τ_of = {({q₀} : Finset (Fin K.n)), {q₀, q₁}, {q₀, q₁, q₂}})) ∧
    surf2Verts K₁.n trisX₁ = X₀_1 ∧
    (∀ t ∈ K₁.tets, ¬ (zhTetFinset t ⊆ X₀_1)) ∧
    (∀ e₁ : Finset (Fin K₁.n), e₁.card = 2 → e₁ ⊆ X₀_1 →
      (∃ t ∈ K₁.tets, e₁ ⊆ zhTetFinset t) → e₁ ∈ surf2Edges K₁.n trisX₁) ∧
    (∀ C ∈ fc1SurfComps K₁ X₀_1, ∀ t ∈ K₁.tets,
      (zhTetFinset t ∩ C).Nonempty → zhTetFinset t ∩ X₀_1 = zhTetFinset t ∩ C) ∧
    π_sd '' surf2Carrier K₁.n trisX₁ = surf2Carrier K.n trisX₀ ∧
    (∀ f₁ ∈ trisX₁,
      ¬ K₁.isBdryFace f₁ ∧
      (∃ t_neg ∈ K₁.tets, f₁ ⊆ zhTetFinset t_neg ∧ ∀ v ∈ zhTetFinset t_neg \ f₁, h_1 v < c₁) ∧
      (∃ t_pos ∈ K₁.tets, f₁ ⊆ zhTetFinset t_pos ∧ ∀ v ∈ zhTetFinset t_pos \ f₁, c₁ < h_1 v)) :=
by
  intro K K₁ X₀ c₁ h_K π_sd τ_of q_orig
    X₀_1 h_1 trisX₀ trisX₁
    hFC1_K hCard4_1 hSurfVerts_0 hNoFullTet_0 hChord_0 hhK_X0 hhK_tris
    hInj_τ hVert_τ hSing_q hFlag_fwd hFlag_bwd hBdryFace_1

  have hCard4_0 : ∀ t₀_k ∈ K.tets, (zhTetFinset t₀_k).card = 4 := hFC1_K.2.2.1

  
  have hCard3 : ∀ {α : Type} [DecidableEq α] (a b c : α),
      [a, b, c].Nodup → ({a, b, c} : Finset α).card = 3 := by
    intro α _ a b c hN
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hN
    rcases hN with ⟨⟨hab, hac⟩, hbc⟩
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]),
        Finset.card_singleton]

  have hCard4 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      [a, b, c, d].Nodup → ({a, b, c, d} : Finset α).card = 4 := by
    intro α _ a b c d hN
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hN
    rcases hN with ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]),
        Finset.card_singleton]

  have hCardLe3 : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α).card ≤ 3 := by
    intro α _ a b c
    calc ({a, b, c} : Finset α).card
        ≤ ({b, c} : Finset α).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset α).card + 1 + 1 := by
          gcongr
          exact Finset.card_insert_le b {c}
      _ = 3 := by rw [Finset.card_singleton]

  have hMemTris : ∀ (M : ZHCombMan3) (X : Finset (Fin M.n)) (f : Finset (Fin M.n)),
      f ∈ fc1SurfTris M X ↔ f ⊆ X ∧ f.card = 3 ∧ ∃ t ∈ M.tets, f ⊆ zhTetFinset t := by
    intro M X f
    unfold fc1SurfTris
    rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq]
    tauto

  have hMemX01 : ∀ v : Fin K₁.n, v ∈ X₀_1 ↔ τ_of v ⊆ X₀ := by
    intro v
    simp only [X₀_1, Finset.mem_filter, Finset.mem_univ, true_and]

  have hSubOfImgSub : ∀ (A B : Finset (Fin K₁.n)),
      A.image τ_of ⊆ B.image τ_of → A ⊆ B := by
    intro A B hSub v hv
    have hmem : τ_of v ∈ B.image τ_of := hSub (Finset.mem_image_of_mem τ_of hv)
    rcases Finset.mem_image.mp hmem with ⟨v', hv', hEq⟩
    exact hInj_τ hEq ▸ hv'

  
  have hExtend1to3 : ∀ (f₀ : Finset (Fin K.n)) (q₀ : Fin K.n),
      f₀.card = 3 → q₀ ∈ f₀ →
      ∃ q₁ q₂ : Fin K.n, [q₀, q₁, q₂].Nodup ∧ ({q₀, q₁, q₂} : Finset (Fin K.n)) = f₀ := by
    intro f₀ q₀ hc3 hq₀
    have hsub : ({q₀} : Finset (Fin K.n)) ⊆ f₀ := Finset.singleton_subset_iff.mpr hq₀
    have hsdiff_card : (f₀ \ {q₀}).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, hc3, Finset.card_singleton]
    rcases Finset.card_eq_two.mp hsdiff_card with ⟨q₁, q₂, hq12, hsdiff_eq⟩
    have hq₁_mem : q₁ ∈ f₀ \ {q₀} := by rw [hsdiff_eq]; simp
    have hq₂_mem : q₂ ∈ f₀ \ {q₀} := by rw [hsdiff_eq]; simp
    rcases Finset.mem_sdiff.mp hq₁_mem with ⟨_, hq₁_ne⟩
    rcases Finset.mem_sdiff.mp hq₂_mem with ⟨_, hq₂_ne⟩
    have hq01 : q₀ ≠ q₁ := fun h => hq₁_ne (Finset.mem_singleton.mpr h.symm)
    have hq02 : q₀ ≠ q₂ := fun h => hq₂_ne (Finset.mem_singleton.mpr h.symm)
    refine ⟨q₁, q₂, ?_, ?_⟩
    · simp [hq01, hq02, hq12]
    · ext x
      have hx_sdiff : x ∈ f₀ \ {q₀} ↔ x = q₁ ∨ x = q₂ := by
        rw [hsdiff_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hx_sdiff
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hx0 : x = q₀
      · subst hx0; simp [hq₀]
      · simp [hx0, ← hx_sdiff]

  
  have hExtend2to3 : ∀ (f₀ : Finset (Fin K.n)) (q₀ q₁ : Fin K.n),
      f₀.card = 3 → q₀ ≠ q₁ → ({q₀, q₁} : Finset (Fin K.n)) ⊆ f₀ →
      ∃ q₂ : Fin K.n, [q₀, q₁, q₂].Nodup ∧ ({q₀, q₁, q₂} : Finset (Fin K.n)) = f₀ := by
    intro f₀ q₀ q₁ hc3 hq01 hsub
    have hsdiff_card : (f₀ \ {q₀, q₁}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hc3, Finset.card_pair hq01]
    rcases Finset.card_eq_one.mp hsdiff_card with ⟨q₂, hsdiff_eq⟩
    have hq₂_mem : q₂ ∈ f₀ \ {q₀, q₁} := by rw [hsdiff_eq]; simp
    rcases Finset.mem_sdiff.mp hq₂_mem with ⟨_, hq₂_not⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq₂_not
    refine ⟨q₂, ?_, ?_⟩
    · simp [hq01, Ne.symm hq₂_not.1, Ne.symm hq₂_not.2]
    · ext x
      have hx_sdiff : x ∈ f₀ \ {q₀, q₁} ↔ x = q₂ := by
        rw [hsdiff_eq]; simp only [Finset.mem_singleton]
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx_sdiff
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hx01 : x = q₀ ∨ x = q₁
      · have hxf : x ∈ f₀ := hsub (by simp [hx01])
        tauto
      · tauto

  
  have hFlagTetOfTri : ∀ (t₀_k : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
      (q₀ q₁ q₂ : Fin K.n),
      t₀_k ∈ K.tets →
      [q₀, q₁, q₂].Nodup →
      ({q₀, q₁, q₂} : Finset (Fin K.n)) ⊆ X₀ →
      ({q₀, q₁, q₂} : Finset (Fin K.n)) ⊆ zhTetFinset t₀_k →
      ∃ (q₃ : Fin K.n) (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        q₃ ∈ zhTetFinset t₀_k \ ({q₀, q₁, q₂} : Finset (Fin K.n)) ∧
        [q₀, q₁, q₂, q₃].Nodup ∧
        t ∈ K₁.tets ∧
        (zhTetFinset t).image τ_of =
          {({q₀} : Finset (Fin K.n)), {q₀, q₁}, {q₀, q₁, q₂}, {q₀, q₁, q₂, q₃}} := by
    intro t₀_k q₀ q₁ q₂ ht₀_k hN3 hf0_X0 hf0_tet
    let f₀ : Finset (Fin K.n) := {q₀, q₁, q₂}
    have hf0_card : f₀.card = 3 := hCard3 q₀ q₁ q₂ hN3
    have hsdiff_card : (zhTetFinset t₀_k \ f₀).card = 1 := by
      rw [Finset.card_sdiff_of_subset hf0_tet, hCard4_0 t₀_k ht₀_k, hf0_card]
    rcases Finset.card_eq_one.mp hsdiff_card with ⟨q₃, hsdiff_eq⟩
    have hq₃_sdiff : q₃ ∈ zhTetFinset t₀_k \ f₀ := by rw [hsdiff_eq]; simp
    have hq₃_not : q₃ ∉ f₀ := (Finset.mem_sdiff.mp hq₃_sdiff).2
    have hq₃_ne : q₃ ≠ q₀ ∧ q₃ ≠ q₁ ∧ q₃ ≠ q₂ := by
      dsimp only [f₀] at hq₃_not
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hq₃_not
    have hN3' := hN3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hN3'
    have hN4 : [q₀, q₁, q₂, q₃].Nodup := by
      simp [hN3'.1.1, hN3'.1.2, hN3'.2, Ne.symm hq₃_ne.1, Ne.symm hq₃_ne.2.1, Ne.symm hq₃_ne.2.2]
    have hTetEq : ({q₀, q₁, q₂, q₃} : Finset (Fin K.n)) = zhTetFinset t₀_k := by
      ext x
      have hx_sdiff : x ∈ zhTetFinset t₀_k \ f₀ ↔ x = q₃ := by
        rw [hsdiff_eq]; simp only [Finset.mem_singleton]
      rw [Finset.mem_sdiff] at hx_sdiff
      by_cases hxf : x ∈ f₀
      · have hxt : x ∈ zhTetFinset t₀_k := hf0_tet hxf
        dsimp only [f₀] at hxf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxf ⊢
        tauto
      · have hxt_iff : x ∈ zhTetFinset t₀_k ↔ x = q₃ := by tauto
        dsimp only [f₀] at hxf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxf ⊢
        tauto
    have hq₀_f0 : q₀ ∈ f₀ := by simp [f₀]
    have hne_inter : (zhTetFinset t₀_k ∩ X₀).Nonempty :=
      ⟨q₀, Finset.mem_inter.mpr ⟨hf0_tet hq₀_f0, hf0_X0 hq₀_f0⟩⟩
    obtain ⟨t, ht, hImg⟩ := hFlag_bwd t₀_k ht₀_k hne_inter q₀ q₁ q₂ q₃ hN4 hTetEq
    exact ⟨q₃, t, hq₃_sdiff, hN4, ht, hImg⟩

  
  have hSubChain3 : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (S : Finset (Fin K₁.n)),
      t ∈ K₁.tets → S.Nonempty → S ⊆ X₀_1 → S ⊆ zhTetFinset t →
      ∃ t₀_k ∈ K.tets, ∃ p₀ p₁ p₂ p₃ : Fin K.n,
        [p₀, p₁, p₂, p₃].Nodup ∧
        ({p₀, p₁, p₂, p₃} : Finset (Fin K.n)) = zhTetFinset t₀_k ∧
        (zhTetFinset t).image τ_of =
          {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}} ∧
        S.image τ_of ⊆ {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}} := by
    intro t S ht hSne hSX hSt
    rcases hSne with ⟨v₀, hv₀S⟩
    obtain ⟨u₀, hu₀⟩ := (hVert_τ v₀).1
    have hv₀X : τ_of v₀ ⊆ X₀ := (hMemX01 v₀).mp (hSX hv₀S)
    have hExTouch : ∃ v ∈ zhTetFinset t, (τ_of v ∩ X₀).Nonempty :=
      ⟨v₀, hSt hv₀S, u₀, Finset.mem_inter.mpr ⟨hu₀, hv₀X hu₀⟩⟩
    obtain ⟨t₀_k, ht₀_k, p₀, p₁, p₂, p₃, hN4, hTetEq, hImg⟩ := hFlag_fwd t ht hExTouch
    refine ⟨t₀_k, ht₀_k, p₀, p₁, p₂, p₃, hN4, hTetEq, hImg, ?_⟩
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨v, hvS, rfl⟩
    have hv_X0 : τ_of v ⊆ X₀ := (hMemX01 v).mp (hSX hvS)
    have hv_img : τ_of v ∈ (zhTetFinset t).image τ_of :=
      Finset.mem_image_of_mem τ_of (hSt hvS)
    rw [hImg] at hv_img
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_img ⊢
    rcases hv_img with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
    · exfalso
      rw [h4, hTetEq] at hv_X0
      exact hNoFullTet_0 t₀_k ht₀_k hv_X0

  
  have hVertSpec : ∀ s : Finset (Fin K.n),
      (∃ v ∈ X₀_1, τ_of v = s) ↔
        ((∃ u ∈ X₀, s = {u}) ∨ s ∈ surf2Edges K.n trisX₀ ∨ s ∈ trisX₀) := by
    intro s
    constructor
    · rintro ⟨v, hv_X01, rfl⟩
      have hs_X0 : τ_of v ⊆ X₀ := (hMemX01 v).mp hv_X01
      obtain ⟨hne, ⟨t₀_k, ht₀_k, hs_tet⟩, _⟩ := hVert_τ v
      have hc_ge1 : 1 ≤ (τ_of v).card := Finset.one_le_card.mpr hne
      have hc_le4 : (τ_of v).card ≤ 4 := by
        calc (τ_of v).card ≤ (zhTetFinset t₀_k).card := Finset.card_le_card hs_tet
          _ = 4 := hCard4_0 t₀_k ht₀_k
      have hc_ne4 : (τ_of v).card ≠ 4 := by
        intro hc4
        have hEq : τ_of v = zhTetFinset t₀_k :=
          Finset.eq_of_subset_of_card_le hs_tet (by rw [hCard4_0 t₀_k ht₀_k, hc4])
        rw [hEq] at hs_X0
        exact hNoFullTet_0 t₀_k ht₀_k hs_X0
      have hcases : (τ_of v).card = 1 ∨ (τ_of v).card = 2 ∨ (τ_of v).card = 3 := by omega
      rcases hcases with hc1 | hc2 | hc3
      · rcases Finset.card_eq_one.mp hc1 with ⟨u, hu_eq⟩
        have hu_X0 : u ∈ X₀ := hs_X0 (by rw [hu_eq]; simp)
        exact Or.inl ⟨u, hu_X0, hu_eq⟩
      · exact Or.inr (Or.inl (hChord_0 (τ_of v) hc2 hs_X0 ⟨t₀_k, ht₀_k, hs_tet⟩))
      · exact Or.inr (Or.inr ((hMemTris K X₀ (τ_of v)).mpr ⟨hs_X0, hc3, t₀_k, ht₀_k, hs_tet⟩))
    · rintro (⟨u, hu_X0, rfl⟩ | hs_edge | hs_tri)
      · refine ⟨q_orig u, ?_, hSing_q u⟩
        rw [hMemX01, hSing_q u, Finset.singleton_subset_iff]
        exact hu_X0
      · unfold surf2Edges at hs_edge
        rcases Finset.mem_filter.mp hs_edge with ⟨_, hc2, f₀, hf₀, hs_sub_f0⟩
        rcases (hMemTris K X₀ f₀).mp hf₀ with ⟨hf₀_X0, hf₀_c3, t₀_k, ht₀_k, hf₀_tet⟩
        rcases Finset.card_eq_two.mp hc2 with ⟨q₀, q₁, hq01, rfl⟩
        obtain ⟨q₂, hN3, hf₀_eq⟩ := hExtend2to3 f₀ q₀ q₁ hf₀_c3 hq01 hs_sub_f0
        have hf₀_X0' : ({q₀, q₁, q₂} : Finset (Fin K.n)) ⊆ X₀ := hf₀_eq.symm ▸ hf₀_X0
        have hf₀_tet' : ({q₀, q₁, q₂} : Finset (Fin K.n)) ⊆ zhTetFinset t₀_k := hf₀_eq.symm ▸ hf₀_tet
        obtain ⟨_, t, _, _, _, hImg⟩ := hFlagTetOfTri t₀_k q₀ q₁ q₂ ht₀_k hN3 hf₀_X0' hf₀_tet'
        have hmem_img : ({q₀, q₁} : Finset (Fin K.n)) ∈ (zhTetFinset t).image τ_of := by
          rw [hImg]; simp
        rcases Finset.mem_image.mp hmem_img with ⟨v, _, hv_eq⟩
        refine ⟨v, ?_, hv_eq⟩
        rw [hMemX01, hv_eq]
        exact Finset.Subset.trans hs_sub_f0 hf₀_X0
      · rcases (hMemTris K X₀ s).mp hs_tri with ⟨hs_X0, hs_c3, t₀_k, ht₀_k, hs_tet⟩
        rcases Finset.card_eq_three.mp hs_c3 with ⟨q₀, q₁, q₂, hq01, hq02, hq12, rfl⟩
        have hN3 : [q₀, q₁, q₂].Nodup := by simp [hq01, hq02, hq12]
        obtain ⟨_, t, _, _, _, hImg⟩ := hFlagTetOfTri t₀_k q₀ q₁ q₂ ht₀_k hN3 hs_X0 hs_tet
        have hmem_img : ({q₀, q₁, q₂} : Finset (Fin K.n)) ∈ (zhTetFinset t).image τ_of := by
          rw [hImg]; simp
        rcases Finset.mem_image.mp hmem_img with ⟨v, _, hv_eq⟩
        exact ⟨v, (hMemX01 v).mpr (hv_eq ▸ hs_X0), hv_eq⟩

  
  have hNoFullTet_1 : ∀ t ∈ K₁.tets, ¬ (zhTetFinset t ⊆ X₀_1) := by
    intro t ht hSub
    have hc4 : (zhTetFinset t).card = 4 := hCard4_1 t ht
    have hne : (zhTetFinset t).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨_, _, p₀, p₁, p₂, _, _, _, _, hImgSub⟩ :=
      hSubChain3 t (zhTetFinset t) ht hne hSub Finset.Subset.rfl
    have hImgCard : ((zhTetFinset t).image τ_of).card = 4 := by
      rw [Finset.card_image_of_injective _ hInj_τ, hc4]
    have hLe : ((zhTetFinset t).image τ_of).card ≤ 3 :=
      le_trans (Finset.card_le_card hImgSub) (hCardLe3 {p₀} {p₀, p₁} {p₀, p₁, p₂})
    omega

  
  have hFlagTriSpec : ∀ f₁ : Finset (Fin K₁.n),
      f₁ ∈ trisX₁ ↔
        (f₁.card = 3 ∧
         ∃ q₀ q₁ q₂ : Fin K.n,
           [q₀, q₁, q₂].Nodup ∧
           ({q₀, q₁, q₂} : Finset (Fin K.n)) ∈ trisX₀ ∧
           f₁.image τ_of = {({q₀} : Finset (Fin K.n)), {q₀, q₁}, {q₀, q₁, q₂}}) := by
    intro f₁
    constructor
    · intro hf₁
      rcases (hMemTris K₁ X₀_1 f₁).mp hf₁ with ⟨hf₁_X01, hf₁_c3, t, ht, hf₁_tet⟩
      have hne : f₁.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨t₀_k, ht₀_k, p₀, p₁, p₂, p₃, hN4, hTetEq, _, hImgSub⟩ :=
        hSubChain3 t f₁ ht hne hf₁_X01 hf₁_tet
      have hImgCard : (f₁.image τ_of).card = 3 := by
        rw [Finset.card_image_of_injective _ hInj_τ, hf₁_c3]
      have hImgEq : f₁.image τ_of = {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}} :=
        Finset.eq_of_subset_of_card_le hImgSub
          (by rw [hImgCard]; exact hCardLe3 ({p₀} : Finset (Fin K.n)) {p₀, p₁} {p₀, p₁, p₂})
      have hN4' := hN4
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hN4'
      have hN3 : [p₀, p₁, p₂].Nodup := by simp [hN4'.1.1, hN4'.1.2.1, hN4'.2.1.1]
      have hp3_mem : ({p₀, p₁, p₂} : Finset (Fin K.n)) ∈ f₁.image τ_of := by
        rw [hImgEq]; simp
      rcases Finset.mem_image.mp hp3_mem with ⟨v₂, hv₂_f1, hv₂_eq⟩
      have hp3_X0 : ({p₀, p₁, p₂} : Finset (Fin K.n)) ⊆ X₀ :=
        hv₂_eq ▸ (hMemX01 v₂).mp (hf₁_X01 hv₂_f1)
      have hp3_tet : ({p₀, p₁, p₂} : Finset (Fin K.n)) ⊆ zhTetFinset t₀_k := by
        rw [← hTetEq]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        tauto
      have hp3_tri : ({p₀, p₁, p₂} : Finset (Fin K.n)) ∈ trisX₀ :=
        (hMemTris K X₀ {p₀, p₁, p₂}).mpr ⟨hp3_X0, hCard3 p₀ p₁ p₂ hN3, t₀_k, ht₀_k, hp3_tet⟩
      exact ⟨hf₁_c3, p₀, p₁, p₂, hN3, hp3_tri, hImgEq⟩
    · rintro ⟨hf₁_c3, q₀, q₁, q₂, hN3, hf₀_tri, hImgEq⟩
      rcases (hMemTris K X₀ {q₀, q₁, q₂}).mp hf₀_tri with ⟨hf₀_X0, _, t₀_k, ht₀_k, hf₀_tet⟩
      have hf₁_X01 : f₁ ⊆ X₀_1 := by
        intro v hv
        rw [hMemX01]
        have hv_img : τ_of v ∈ f₁.image τ_of := Finset.mem_image_of_mem τ_of hv
        rw [hImgEq] at hv_img
        have hv_f0 : τ_of v ⊆ ({q₀, q₁, q₂} : Finset (Fin K.n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_img
          rcases hv_img with h1 | h2 | h3
          · rw [h1]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          · rw [h2]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          · rw [h3]
        exact Finset.Subset.trans hv_f0 hf₀_X0
      obtain ⟨q₃, t, _, _, ht, hTetImg⟩ := hFlagTetOfTri t₀_k q₀ q₁ q₂ ht₀_k hN3 hf₀_X0 hf₀_tet
      have hImgSub : f₁.image τ_of ⊆ (zhTetFinset t).image τ_of := by
        rw [hImgEq, hTetImg]
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        tauto
      exact (hMemTris K₁ X₀_1 f₁).mpr ⟨hf₁_X01, hf₁_c3, t, ht, hSubOfImgSub f₁ (zhTetFinset t) hImgSub⟩

  
  have hMkFlagTri : ∀ (q₀ q₁ q₂ : Fin K.n),
      [q₀, q₁, q₂].Nodup →
      ({q₀, q₁, q₂} : Finset (Fin K.n)) ∈ trisX₀ →
      ∃ v₀ v₁ v₂ : Fin K₁.n,
        [v₀, v₁, v₂].Nodup ∧
        τ_of v₀ = {q₀} ∧
        τ_of v₁ = {q₀, q₁} ∧
        τ_of v₂ = {q₀, q₁, q₂} ∧
        ({v₀, v₁, v₂} : Finset (Fin K₁.n)) ∈ trisX₁ := by
    intro q₀ q₁ q₂ hN3 hf₀_tri
    have hf₀_X0 : ({q₀, q₁, q₂} : Finset (Fin K.n)) ⊆ X₀ :=
      ((hMemTris K X₀ {q₀, q₁, q₂}).mp hf₀_tri).1
    have hN3' := hN3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hN3'
    have hq₀_X0 : q₀ ∈ X₀ := hf₀_X0 (by simp)
    have hEdge01 : ({q₀, q₁} : Finset (Fin K.n)) ∈ surf2Edges K.n trisX₀ := by
      unfold surf2Edges
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.card_pair hN3'.1.1, {q₀, q₁, q₂}, hf₀_tri, ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
    obtain ⟨v₀, _, hv₀_eq⟩ := (hVertSpec {q₀}).mpr (Or.inl ⟨q₀, hq₀_X0, rfl⟩)
    obtain ⟨v₁, _, hv₁_eq⟩ := (hVertSpec {q₀, q₁}).mpr (Or.inr (Or.inl hEdge01))
    obtain ⟨v₂, _, hv₂_eq⟩ := (hVertSpec {q₀, q₁, q₂}).mpr (Or.inr (Or.inr hf₀_tri))
    have hc_v0 : (τ_of v₀).card = 1 := by rw [hv₀_eq, Finset.card_singleton]
    have hc_v1 : (τ_of v₁).card = 2 := by rw [hv₁_eq, Finset.card_pair hN3'.1.1]
    have hc_v2 : (τ_of v₂).card = 3 := by rw [hv₂_eq]; exact hCard3 q₀ q₁ q₂ hN3
    have hv01 : v₀ ≠ v₁ := fun h => by rw [h] at hc_v0; omega
    have hv02 : v₀ ≠ v₂ := fun h => by rw [h] at hc_v0; omega
    have hv12 : v₁ ≠ v₂ := fun h => by rw [h] at hc_v1; omega
    have hNv : [v₀, v₁, v₂].Nodup := by simp [hv01, hv02, hv12]
    have hImgEq : ({v₀, v₁, v₂} : Finset (Fin K₁.n)).image τ_of =
        {({q₀} : Finset (Fin K.n)), {q₀, q₁}, {q₀, q₁, q₂}} := by
      simp [Finset.image_insert, Finset.image_singleton, hv₀_eq, hv₁_eq, hv₂_eq]
    have hf₁_tri : ({v₀, v₁, v₂} : Finset (Fin K₁.n)) ∈ trisX₁ :=
      (hFlagTriSpec {v₀, v₁, v₂}).mpr ⟨hCard3 v₀ v₁ v₂ hNv, q₀, q₁, q₂, hN3, hf₀_tri, hImgEq⟩
    exact ⟨v₀, v₁, v₂, hNv, hv₀_eq, hv₁_eq, hv₂_eq, hf₁_tri⟩

  
  have hSurfVerts_1 : surf2Verts K₁.n trisX₁ = X₀_1 := by
    ext v
    unfold surf2Verts
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f₁, hf₁, hv_f1⟩
      exact ((hMemTris K₁ X₀_1 f₁).mp hf₁).1 hv_f1
    · intro hv_X01
      rcases (hVertSpec (τ_of v)).mp ⟨v, hv_X01, rfl⟩ with ⟨q₀, hq₀_X0, hτ_eq⟩ | hEdge | hTri
      · have hq₀_sv : q₀ ∈ surf2Verts K.n trisX₀ := hSurfVerts_0.symm ▸ hq₀_X0
        unfold surf2Verts at hq₀_sv
        rcases (Finset.mem_filter.mp hq₀_sv).2 with ⟨f₀, hf₀, hq₀_f0⟩
        have hf₀_c3 : f₀.card = 3 := ((hMemTris K X₀ f₀).mp hf₀).2.1
        obtain ⟨q₁, q₂, hN3, hf₀_eq⟩ := hExtend1to3 f₀ q₀ hf₀_c3 hq₀_f0
        obtain ⟨v₀, v₁, v₂, _, hv₀_eq, _, _, hf₁_tri⟩ :=
          hMkFlagTri q₀ q₁ q₂ hN3 (hf₀_eq.symm ▸ hf₀)
        have hv_eq : v = v₀ := hInj_τ (hτ_eq.trans hv₀_eq.symm)
        exact ⟨{v₀, v₁, v₂}, hf₁_tri, by simp [hv_eq]⟩
      · unfold surf2Edges at hEdge
        rcases Finset.mem_filter.mp hEdge with ⟨_, hc2, f₀, hf₀, hsub_f0⟩
        rcases Finset.card_eq_two.mp hc2 with ⟨q₀, q₁, hq01, hτ_eq⟩
        rw [hτ_eq] at hsub_f0
        have hf₀_c3 : f₀.card = 3 := ((hMemTris K X₀ f₀).mp hf₀).2.1
        obtain ⟨q₂, hN3, hf₀_eq⟩ := hExtend2to3 f₀ q₀ q₁ hf₀_c3 hq01 hsub_f0
        obtain ⟨v₀, v₁, v₂, _, _, hv₁_eq, _, hf₁_tri⟩ :=
          hMkFlagTri q₀ q₁ q₂ hN3 (hf₀_eq.symm ▸ hf₀)
        have hv_eq : v = v₁ := hInj_τ (hτ_eq.trans hv₁_eq.symm)
        exact ⟨{v₀, v₁, v₂}, hf₁_tri, by simp [hv_eq]⟩
      · have hc3 : (τ_of v).card = 3 := ((hMemTris K X₀ (τ_of v)).mp hTri).2.1
        rcases Finset.card_eq_three.mp hc3 with ⟨q₀, q₁, q₂, hq01, hq02, hq12, hτ_eq⟩
        have hN3 : [q₀, q₁, q₂].Nodup := by simp [hq01, hq02, hq12]
        obtain ⟨v₀, v₁, v₂, _, _, _, hv₂_eq, hf₁_tri⟩ :=
          hMkFlagTri q₀ q₁ q₂ hN3 (hτ_eq ▸ hTri)
        have hv_eq : v = v₂ := hInj_τ (hτ_eq.trans hv₂_eq.symm)
        exact ⟨{v₀, v₁, v₂}, hf₁_tri, by simp [hv_eq]⟩

  
  have hChord_1 : ∀ e₁ : Finset (Fin K₁.n), e₁.card = 2 → e₁ ⊆ X₀_1 →
      (∃ t ∈ K₁.tets, e₁ ⊆ zhTetFinset t) → e₁ ∈ surf2Edges K₁.n trisX₁ := by
    intro e₁ hc2 he₁_X01 ⟨t, ht, he₁_tet⟩
    have hne : e₁.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t₀_k, ht₀_k, p₀, p₁, p₂, p₃, hN4, hTetEq, _, hImgSub⟩ :=
      hSubChain3 t e₁ ht hne he₁_X01 he₁_tet
    have hN4' := hN4
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hN4'
    have hImgCard : (e₁.image τ_of).card = 2 := by
      rw [Finset.card_image_of_injective _ hInj_τ, hc2]
    by_cases hp3_in : ({p₀, p₁, p₂} : Finset (Fin K.n)) ∈ e₁.image τ_of
    · rcases Finset.mem_image.mp hp3_in with ⟨v₂, hv₂_e1, hv₂_eq⟩
      have hp3_X0 : ({p₀, p₁, p₂} : Finset (Fin K.n)) ⊆ X₀ :=
        hv₂_eq ▸ (hMemX01 v₂).mp (he₁_X01 hv₂_e1)
      have hN3 : [p₀, p₁, p₂].Nodup := by simp [hN4'.1.1, hN4'.1.2.1, hN4'.2.1.1]
      have hp3_tet : ({p₀, p₁, p₂} : Finset (Fin K.n)) ⊆ zhTetFinset t₀_k := by
        rw [← hTetEq]
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      have hp3_tri : ({p₀, p₁, p₂} : Finset (Fin K.n)) ∈ trisX₀ :=
        (hMemTris K X₀ {p₀, p₁, p₂}).mpr ⟨hp3_X0, hCard3 p₀ p₁ p₂ hN3, t₀_k, ht₀_k, hp3_tet⟩
      obtain ⟨v₀, v₁, v₂', _, hv₀_eq, hv₁_eq, hv₂'_eq, hf₁_tri⟩ := hMkFlagTri p₀ p₁ p₂ hN3 hp3_tri
      have hf₁_img : ({v₀, v₁, v₂'} : Finset (Fin K₁.n)).image τ_of =
          {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}} := by
        simp [Finset.image_insert, Finset.image_singleton, hv₀_eq, hv₁_eq, hv₂'_eq]
      have he₁_sub : e₁ ⊆ {v₀, v₁, v₂'} :=
        hSubOfImgSub e₁ {v₀, v₁, v₂'} (hf₁_img.symm ▸ hImgSub)
      unfold surf2Edges
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, {v₀, v₁, v₂'}, hf₁_tri, he₁_sub⟩
    · have hSub2 : e₁.image τ_of ⊆ {({p₀} : Finset (Fin K.n)), {p₀, p₁}} := by
        intro s hs
        have hs3 := hImgSub hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs3 ⊢
        rcases hs3 with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd (h3 ▸ hs) hp3_in
      have hCardLe2 : ({({p₀} : Finset (Fin K.n)), {p₀, p₁}} : Finset (Finset (Fin K.n))).card ≤ 2 := by
        calc ({({p₀} : Finset (Fin K.n)), {p₀, p₁}} : Finset (Finset (Fin K.n))).card
            ≤ ({({p₀, p₁} : Finset (Fin K.n))} : Finset (Finset (Fin K.n))).card + 1 :=
              Finset.card_insert_le _ _
          _ = 2 := by rw [Finset.card_singleton]
      have hImgEq2 : e₁.image τ_of = {({p₀} : Finset (Fin K.n)), {p₀, p₁}} :=
        Finset.eq_of_subset_of_card_le hSub2 (by rw [hImgCard]; exact hCardLe2)
      have hp2_in : ({p₀, p₁} : Finset (Fin K.n)) ∈ e₁.image τ_of := by rw [hImgEq2]; simp
      rcases Finset.mem_image.mp hp2_in with ⟨v₁, hv₁_e1, hv₁_eq⟩
      have hp2_X0 : ({p₀, p₁} : Finset (Fin K.n)) ⊆ X₀ :=
        hv₁_eq ▸ (hMemX01 v₁).mp (he₁_X01 hv₁_e1)
      have hp2_tet : ({p₀, p₁} : Finset (Fin K.n)) ⊆ zhTetFinset t₀_k := by
        rw [← hTetEq]
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      have hp2_edge : ({p₀, p₁} : Finset (Fin K.n)) ∈ surf2Edges K.n trisX₀ :=
        hChord_0 {p₀, p₁} (Finset.card_pair hN4'.1.1) hp2_X0 ⟨t₀_k, ht₀_k, hp2_tet⟩
      unfold surf2Edges at hp2_edge
      rcases (Finset.mem_filter.mp hp2_edge).2.2 with ⟨f₀, hf₀, hp2_sub_f0⟩
      have hf₀_c3 : f₀.card = 3 := ((hMemTris K X₀ f₀).mp hf₀).2.1
      obtain ⟨q₂, hN3, hf₀_eq⟩ := hExtend2to3 f₀ p₀ p₁ hf₀_c3 hN4'.1.1 hp2_sub_f0
      obtain ⟨v₀, v₁', v₂, _, hv₀_eq, hv₁'_eq, hv₂_eq, hf₁_tri⟩ :=
        hMkFlagTri p₀ p₁ q₂ hN3 (hf₀_eq.symm ▸ hf₀)
      have hSubImg : e₁.image τ_of ⊆ ({v₀, v₁', v₂} : Finset (Fin K₁.n)).image τ_of := by
        rw [hImgEq2]
        simp only [Finset.image_insert, Finset.image_singleton, hv₀_eq, hv₁'_eq, hv₂_eq]
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        tauto
      have he₁_sub : e₁ ⊆ {v₀, v₁', v₂} := hSubOfImgSub e₁ {v₀, v₁', v₂} hSubImg
      unfold surf2Edges
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, {v₀, v₁', v₂}, hf₁_tri, he₁_sub⟩

  
  have hIso_1 : ∀ C ∈ fc1SurfComps K₁ X₀_1, ∀ t ∈ K₁.tets,
      (zhTetFinset t ∩ C).Nonempty → zhTetFinset t ∩ X₀_1 = zhTetFinset t ∩ C := by
    have hMemComp : ∀ v_r u : Fin K₁.n,
        u ∈ fc1CompVerts K₁ X₀_1 v_r ↔
          u ∈ X₀_1 ∧ Relation.ReflTransGen (fc1SurfAdj trisX₁) v_r u :=
      fun v_r u => @Finset.mem_filter _ _ (Classical.decPred _) X₀_1 u
    intro C hC t ht ⟨u₁, hu₁_inter⟩
    unfold fc1SurfComps at hC
    rcases Finset.mem_image.mp hC with ⟨v_root, _, rfl⟩
    rcases Finset.mem_inter.mp hu₁_inter with ⟨hu₁_tet, hu₁_C⟩
    rcases (hMemComp v_root u₁).mp hu₁_C with ⟨hu₁_X01, hWalk_u1⟩
    ext u₂
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hu₂_tet, hu₂_X01⟩
      refine ⟨hu₂_tet, (hMemComp v_root u₂).mpr ⟨hu₂_X01, ?_⟩⟩
      by_cases hEq : u₂ = u₁
      · exact hEq ▸ hWalk_u1
      · have he₁_c2 : ({u₁, u₂} : Finset (Fin K₁.n)).card = 2 :=
          Finset.card_pair (Ne.symm hEq)
        have he₁_X01 : ({u₁, u₂} : Finset (Fin K₁.n)) ⊆ X₀_1 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have he₁_tet : ({u₁, u₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have he₁_edge : ({u₁, u₂} : Finset (Fin K₁.n)) ∈ surf2Edges K₁.n trisX₁ :=
          hChord_1 {u₁, u₂} he₁_c2 he₁_X01 ⟨t, ht, he₁_tet⟩
        unfold surf2Edges at he₁_edge
        rcases (Finset.mem_filter.mp he₁_edge).2.2 with ⟨f₁, hf₁, hsub_f1⟩
        have hadj : fc1SurfAdj trisX₁ u₁ u₂ :=
          ⟨f₁, hf₁, hsub_f1 (by simp), hsub_f1 (by simp)⟩
        exact Relation.ReflTransGen.tail hWalk_u1 hadj
    · rintro ⟨hu₂_tet, hu₂_C⟩
      exact ⟨hu₂_tet, ((hMemComp v_root u₂).mp hu₂_C).1⟩

  
  have hSurfCarrImg : π_sd '' surf2Carrier K₁.n trisX₁ = surf2Carrier K.n trisX₀ := by
    ext z
    constructor
    · rintro ⟨w, ⟨f₁, hf₁, hw_f1⟩, rfl⟩
      rcases (hFlagTriSpec f₁).mp hf₁ with ⟨_, q₀, q₁, q₂, _, hf₀_tri, hImgEq⟩
      let f₀ : Finset (Fin K.n) := {q₀, q₁, q₂}
      have hw_sum_eq : w = ∑ v : Fin K₁.n, w v • Pi.single v (1 : ℝ) := by
        funext j
        rw [Finset.sum_apply]
        simp [Pi.single_apply]
      have hπ_eval : ∀ u : Fin K.n,
          (π_sd w) u = ∑ v : Fin K₁.n, w v * simpBarycenter K.n (τ_of v) u := by
        intro u
        conv_lhs => rw [hw_sum_eq]
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [map_smul, (hVert_τ v).2.2, Pi.smul_apply, smul_eq_mul]
      have hBarySum : ∀ v : Fin K₁.n, ∑ u : Fin K.n, simpBarycenter K.n (τ_of v) u = 1 := by
        intro v
        unfold simpBarycenter
        rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
        have hc_pos : 0 < (τ_of v).card := Finset.card_pos.mpr (hVert_τ v).1
        have hc_ne : ((τ_of v).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact mul_one_div_cancel hc_ne
      refine ⟨f₀, hf₀_tri, ?_, ?_, ?_⟩
      · intro u
        rw [hπ_eval u]
        refine Finset.sum_nonneg fun v _ => mul_nonneg (hw_f1.1 v) ?_
        unfold simpBarycenter
        split_ifs
        · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
        · exact le_rfl
      · simp_rw [hπ_eval]
        rw [Finset.sum_comm]
        calc ∑ v : Fin K₁.n, ∑ u : Fin K.n, w v * simpBarycenter K.n (τ_of v) u
            = ∑ v : Fin K₁.n, w v * ∑ u : Fin K.n, simpBarycenter K.n (τ_of v) u := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.mul_sum]
          _ = ∑ v : Fin K₁.n, w v := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [hBarySum v, mul_one]
          _ = 1 := hw_f1.2.1
      · intro u hu_not_f0
        rw [hπ_eval u]
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases hv_f1 : v ∈ f₁
        · have hv_img : τ_of v ∈ f₁.image τ_of := Finset.mem_image_of_mem τ_of hv_f1
          rw [hImgEq] at hv_img
          have hv_sub_f0 : τ_of v ⊆ f₀ := by
            dsimp only [f₀]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_img
            rcases hv_img with h1 | h2 | h3
            · rw [h1]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
            · rw [h2]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
            · rw [h3]
          have hu_not_τ : u ∉ τ_of v := fun hu_τ => hu_not_f0 (hv_sub_f0 hu_τ)
          unfold simpBarycenter
          simp [hu_not_τ]
        · rw [hw_f1.2.2 v hv_f1, zero_mul]
    · rintro ⟨f₀, hf₀_tri, hz_f0⟩
      have hf₀_c3 : f₀.card = 3 := ((hMemTris K X₀ f₀).mp hf₀_tri).2.1
      rcases Finset.card_eq_three.mp hf₀_c3 with ⟨a, b, c, hab, hac, hbc, hf₀_abc⟩
      
      have hSort : ∃ q₀ q₁ q₂ : Fin K.n,
          [q₀, q₁, q₂].Nodup ∧
          ({q₀, q₁, q₂} : Finset (Fin K.n)) = {a, b, c} ∧
          z q₂ ≤ z q₁ ∧ z q₁ ≤ z q₀ := by
        rcases le_total (z b) (z a) with hba | hab_z
        · rcases le_total (z c) (z b) with hcb | hbc_z
          · refine ⟨a, b, c, by simp [hab, hac, hbc], rfl, hcb, hba⟩
          · rcases le_total (z c) (z a) with hca | hac_z
            · refine ⟨a, c, b, by simp [hac, hab, Ne.symm hbc], ?_, hbc_z, hca⟩
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            · refine ⟨c, a, b, by simp [Ne.symm hac, Ne.symm hbc, hab], ?_, hba, hac_z⟩
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · rcases le_total (z c) (z a) with hca | hac_z
          · refine ⟨b, a, c, by simp [Ne.symm hab, hbc, hac], ?_, hca, hab_z⟩
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · rcases le_total (z c) (z b) with hcb | hbc_z
            · refine ⟨b, c, a, by simp [hbc, Ne.symm hab, Ne.symm hac], ?_, hac_z, hcb⟩
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            · refine ⟨c, b, a, by simp [Ne.symm hbc, Ne.symm hac, Ne.symm hab], ?_, hab_z, hbc_z⟩
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      obtain ⟨q₀, q₁, q₂, hNq, hq_abc, hzq21, hzq10⟩ := hSort
      have hq_f0 : ({q₀, q₁, q₂} : Finset (Fin K.n)) = f₀ := hq_abc.trans hf₀_abc.symm
      have hNq' := hNq
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true] at hNq'
      rcases hNq' with ⟨⟨hq01, hq02⟩, hq12⟩
      have hz_sum3 : z q₀ + (z q₁ + z q₂) = 1 := by
        have hsub_sum : ∑ u ∈ f₀, z u = ∑ u : Fin K.n, z u :=
          Finset.sum_subset (Finset.subset_univ f₀) (fun u _ hu => hz_f0.2.2 u hu)
        rw [hz_f0.2.1, ← hq_f0,
            Finset.sum_insert (by simp [hq01, hq02]),
            Finset.sum_insert (by simp [hq12]),
            Finset.sum_singleton] at hsub_sum
        exact hsub_sum
      obtain ⟨v₀, v₁, v₂, hNv, hv₀_eq, hv₁_eq, hv₂_eq, hf₁_tri⟩ :=
        hMkFlagTri q₀ q₁ q₂ hNq (hq_f0.symm ▸ hf₀_tri)
      let μ₀ : ℝ := z q₀ - z q₁
      let μ₁ : ℝ := 2 * (z q₁ - z q₂)
      let μ₂ : ℝ := 3 * z q₂
      have hμ₀ : 0 ≤ μ₀ := by dsimp only [μ₀]; linarith
      have hμ₁ : 0 ≤ μ₁ := by dsimp only [μ₁]; linarith
      have hμ₂ : 0 ≤ μ₂ := by dsimp only [μ₂]; linarith [hz_f0.1 q₂]
      let w : Fin K₁.n → ℝ :=
        μ₀ • Pi.single v₀ (1 : ℝ) + μ₁ • Pi.single v₁ (1 : ℝ) + μ₂ • Pi.single v₂ (1 : ℝ)
      refine ⟨w, ⟨{v₀, v₁, v₂}, hf₁_tri, ?_, ?_, ?_⟩, ?_⟩
      · intro v
        dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hp : ∀ x : Fin K₁.n, 0 ≤ (Pi.single x (1 : ℝ) : Fin K₁.n → ℝ) v := by
          intro x; simp only [Pi.single_apply]; split_ifs <;> norm_num
        exact add_nonneg (add_nonneg (mul_nonneg hμ₀ (hp v₀)) (mul_nonneg hμ₁ (hp v₁)))
          (mul_nonneg hμ₂ (hp v₂))
      · have hSingleSum : ∀ (c : ℝ) (x : Fin K₁.n),
            (∑ v : Fin K₁.n, (c • Pi.single x (1 : ℝ) : Fin K₁.n → ℝ) v) = c := by
          intro c x; simp [Pi.single_apply]
        dsimp only [w]
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        rw [hSingleSum μ₀ v₀, hSingleSum μ₁ v₁, hSingleSum μ₂ v₂]
        dsimp only [μ₀, μ₁, μ₂]
        linarith
      · intro v hv_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
        dsimp only [w]
        simp [hv_not.1, hv_not.2.1, hv_not.2.2]
      · have hπ_w : π_sd w =
            μ₀ • simpBarycenter K.n {q₀} +
            μ₁ • simpBarycenter K.n {q₀, q₁} +
            μ₂ • simpBarycenter K.n {q₀, q₁, q₂} := by
          dsimp only [w]
          rw [map_add, map_add, map_smul, map_smul, map_smul,
              (hVert_τ v₀).2.2, (hVert_τ v₁).2.2, (hVert_τ v₂).2.2,
              hv₀_eq, hv₁_eq, hv₂_eq]
        rw [hπ_w]
        have hc_q1 : ({q₀} : Finset (Fin K.n)).card = 1 := Finset.card_singleton q₀
        have hc_q2 : ({q₀, q₁} : Finset (Fin K.n)).card = 2 := Finset.card_pair hq01
        have hc_q3 : ({q₀, q₁, q₂} : Finset (Fin K.n)).card = 3 := hCard3 q₀ q₁ q₂ hNq
        funext u
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
          hc_q1, hc_q2, hc_q3, Nat.cast_one, Nat.cast_ofNat]
        by_cases hu0 : u = q₀
        · subst hu0
          simp only [Finset.mem_singleton, Finset.mem_insert, true_or, ↓reduceIte]
          dsimp only [μ₀, μ₁, μ₂]; ring
        · by_cases hu1 : u = q₁
          · subst hu1
            simp only [Finset.mem_singleton, Finset.mem_insert, hu0, false_or, true_or, ↓reduceIte]
            dsimp only [μ₀, μ₁, μ₂]; ring
          · by_cases hu2 : u = q₂
            · subst hu2
              simp only [Finset.mem_singleton, Finset.mem_insert, hu0, hu1, false_or, ↓reduceIte]
              dsimp only [μ₀, μ₁, μ₂]; ring
            · have hu_not_f0 : u ∉ f₀ := by
                rw [← hq_f0]
                simp [hu0, hu1, hu2]
              simp only [Finset.mem_singleton, Finset.mem_insert, hu0, hu1, hu2,
                false_or, ↓reduceIte, mul_zero, add_zero]
              exact (hz_f0.2.2 u hu_not_f0).symm

  
  have hFlank_1 : ∀ f₁ ∈ trisX₁,
      ¬ K₁.isBdryFace f₁ ∧
      (∃ t_neg ∈ K₁.tets, f₁ ⊆ zhTetFinset t_neg ∧ ∀ v ∈ zhTetFinset t_neg \ f₁, h_1 v < c₁) ∧
      (∃ t_pos ∈ K₁.tets, f₁ ⊆ zhTetFinset t_pos ∧ ∀ v ∈ zhTetFinset t_pos \ f₁, c₁ < h_1 v) := by
    intro f₁ hf₁
    rcases (hFlagTriSpec f₁).mp hf₁ with ⟨_, q₀, q₁, q₂, hNq, hf₀_tri, hImgEq⟩
    let f₀ : Finset (Fin K.n) := {q₀, q₁, q₂}
    have hf₀_X0 : f₀ ⊆ X₀ := ((hMemTris K X₀ f₀).mp hf₀_tri).1
    have hf₀_c3 : f₀.card = 3 := hCard3 q₀ q₁ q₂ hNq
    obtain ⟨hNoBdry_0, ⟨t_neg_0, ht_neg_0, hSub_neg_0, hhK_neg_0⟩,
        ⟨t_pos_0, ht_pos_0, hSub_pos_0, hhK_pos_0⟩⟩ := hhK_tris f₀ hf₀_tri
    have hNoBdry_1 : ¬ K₁.isBdryFace f₁ := by
      intro hb₁
      rcases (hBdryFace_1 f₁).mp hb₁ with ⟨_, _, g_b, hgb_bdry, hgb_sub⟩
      have hf₀_in_img : f₀ ∈ f₁.image τ_of := by
        dsimp only [f₀]; rw [hImgEq]; simp
      rcases Finset.mem_image.mp hf₀_in_img with ⟨v₂, hv₂_f1, hv₂_eq⟩
      have hf₀_sub_gb : f₀ ⊆ g_b := hv₂_eq ▸ hgb_sub v₂ hv₂_f1
      have hgb_c3 : g_b.card = 3 := hgb_bdry.1
      have hEq_fg : f₀ = g_b :=
        Finset.eq_of_subset_of_card_le hf₀_sub_gb (by rw [hf₀_c3, hgb_c3])
      exact hNoBdry_0 (hEq_fg.symm ▸ hgb_bdry)
    have hFlankLift : ∀ t_0 ∈ K.tets, f₀ ⊆ zhTetFinset t_0 →
        ∃ (q₃ : Fin K.n) (t_1 : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
          q₃ ∈ zhTetFinset t_0 \ f₀ ∧
          t_1 ∈ K₁.tets ∧
          f₁ ⊆ zhTetFinset t_1 ∧
          ∀ v ∈ zhTetFinset t_1 \ f₁, h_1 v = (4 : ℝ)⁻¹ * (3 * c₁ + h_K q₃) := by
      intro t_0 ht_0 hSub_0
      obtain ⟨q₃, t_1, hq₃_sdiff, hN4, ht_1, hTetImg⟩ :=
        hFlagTetOfTri t_0 q₀ q₁ q₂ ht_0 hNq hf₀_X0 hSub_0
      have hImgSub : f₁.image τ_of ⊆ (zhTetFinset t_1).image τ_of := by
        rw [hImgEq, hTetImg]
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; tauto
      have hf₁_sub : f₁ ⊆ zhTetFinset t_1 := hSubOfImgSub f₁ (zhTetFinset t_1) hImgSub
      refine ⟨q₃, t_1, hq₃_sdiff, ht_1, hf₁_sub, ?_⟩
      intro v hv_sdiff
      rcases Finset.mem_sdiff.mp hv_sdiff with ⟨hv_t1, hv_not_f1⟩
      have hv_img : τ_of v ∈ (zhTetFinset t_1).image τ_of :=
        Finset.mem_image_of_mem τ_of hv_t1
      have hv_not_img : τ_of v ∉ f₁.image τ_of := by
        intro h_in
        rcases Finset.mem_image.mp h_in with ⟨v', hv'_f1, hEq⟩
        exact hv_not_f1 (hInj_τ hEq ▸ hv'_f1)
      rw [hTetImg] at hv_img
      rw [hImgEq] at hv_not_img
      have hv_top : τ_of v = {q₀, q₁, q₂, q₃} := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_img hv_not_img
        rcases hv_img with h1 | h2 | h3 | h4
        · exact absurd h1 hv_not_img.1
        · exact absurd h2 hv_not_img.2.1
        · exact absurd h3 hv_not_img.2.2
        · exact h4
      have hN4' := hN4
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hN4'
      rcases hN4' with ⟨⟨hq01, hq02, hq03⟩, ⟨hq12, hq13⟩, hq23⟩
      have hc_top : (τ_of v).card = 4 := by
        rw [hv_top]; exact hCard4 q₀ q₁ q₂ q₃ hN4
      have hh0 : h_K q₀ = c₁ := hhK_X0 q₀ (hf₀_X0 (by simp [f₀]))
      have hh1 : h_K q₁ = c₁ := hhK_X0 q₁ (hf₀_X0 (by simp [f₀]))
      have hh2 : h_K q₂ = c₁ := hhK_X0 q₂ (hf₀_X0 (by simp [f₀]))
      dsimp only [h_1]
      rw [hc_top, hv_top,
          Finset.sum_insert (by simp [hq01, hq02, hq03]),
          Finset.sum_insert (by simp [hq12, hq13]),
          Finset.sum_insert (by simp [hq23]),
          Finset.sum_singleton, hh0, hh1, hh2]
      norm_num
      ring
    obtain ⟨q_neg, t_neg, hq_neg, ht_neg, hf₁_neg, hh1_neg⟩ :=
      hFlankLift t_neg_0 ht_neg_0 hSub_neg_0
    obtain ⟨q_pos, t_pos, hq_pos, ht_pos, hf₁_pos, hh1_pos⟩ :=
      hFlankLift t_pos_0 ht_pos_0 hSub_pos_0
    refine ⟨hNoBdry_1,
      ⟨t_neg, ht_neg, hf₁_neg, fun v hv => by
        rw [hh1_neg v hv]; linarith [hhK_neg_0 q_neg hq_neg]⟩,
      ⟨t_pos, ht_pos, hf₁_pos, fun v hv => by
        rw [hh1_pos v hv]; linarith [hhK_pos_0 q_pos hq_pos]⟩⟩

  exact ⟨hVertSpec, hFlagTriSpec, hSurfVerts_1, hNoFullTet_1, hChord_1,
    hIso_1, hSurfCarrImg, hFlank_1⟩


theorem cut2e_sd1_bdry_edges_and_vertex_links : ∀ (K K₁ : ZHCombMan3)
    (X₀ : Finset (Fin K.n))
    (τ_of : Fin K₁.n → Finset (Fin K.n))
    (q_orig : Fin K.n → Fin K₁.n),
    let X₀_1 : Finset (Fin K₁.n) := Finset.univ.filter (fun v : Fin K₁.n => τ_of v ⊆ X₀)
    let trisX₀ := fc1SurfTris K X₀
    let trisX₁ := fc1SurfTris K₁ X₀_1
    IsFC1CombMan3 K →
    (∀ u ∈ X₀,
      (∃ g_b : Finset (Fin K.n), K.isBdryFace g_b ∧ u ∈ g_b) ↔
        ∃ e₀ ∈ surf2BdryEdges K.n trisX₀, u ∈ e₀) →
    (∀ e₀ : Finset (Fin K.n), e₀.card = 2 → e₀ ⊆ X₀ →
      ((∃ g_b : Finset (Fin K.n), K.isBdryFace g_b ∧ e₀ ⊆ g_b) ↔
        e₀ ∈ surf2BdryEdges K.n trisX₀)) →
    (∀ f₀ ∈ trisX₀, ¬ K.isBdryFace f₀) →
    (∀ e₀ ∈ surf2Edges K.n trisX₀,
      (trisX₀.filter (fun f => decide (e₀ ⊆ f))).length = 1 ∨
      (trisX₀.filter (fun f => decide (e₀ ⊆ f))).length = 2) →
    (∀ u ∈ X₀,
      let lkEdges := (trisX₀.filter (fun f => decide (u ∈ f))).map (fun f => f \ {u})
      let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e₀ ∈ surf2BdryEdges K.n trisX₀, u ∈ e₀) →
        (lkVerts.filter (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 1)).card = 2 ∧
        ∀ w ∈ lkVerts,
          (lkEdges.filter (fun s => decide (w ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (w ∈ s))).length = 2) ∧
      ((¬ ∃ e₀ ∈ surf2BdryEdges K.n trisX₀, u ∈ e₀) →
        ∀ w ∈ lkVerts, (lkEdges.filter (fun s => decide (w ∈ s))).length = 2)) →
    Function.Injective τ_of →
    (∀ z : Fin K.n, τ_of (q_orig z) = {z}) →
    (∀ s : Finset (Fin K.n),
      (∃ v ∈ X₀_1, τ_of v = s) ↔
        ((∃ u ∈ X₀, s = {u}) ∨ s ∈ surf2Edges K.n trisX₀ ∨ s ∈ trisX₀)) →
    (∀ f₁ : Finset (Fin K₁.n),
      f₁ ∈ trisX₁ ↔
        (f₁.card = 3 ∧
         ∃ q₀ q₁ q₂ : Fin K.n,
           [q₀, q₁, q₂].Nodup ∧
           ({q₀, q₁, q₂} : Finset (Fin K.n)) ∈ trisX₀ ∧
           f₁.image τ_of = {({q₀} : Finset (Fin K.n)), {q₀, q₁}, {q₀, q₁, q₂}})) →
    (∀ e₁ : Finset (Fin K₁.n), e₁.card = 2 → e₁ ⊆ X₀_1 →
      (∃ t ∈ K₁.tets, e₁ ⊆ zhTetFinset t) → e₁ ∈ surf2Edges K₁.n trisX₁) →
    (∀ t₀_k ∈ K.tets, (zhTetFinset t₀_k ∩ X₀).Nonempty →
      ∀ p₀ p₁ p₂ p₃ : Fin K.n,
        [p₀, p₁, p₂, p₃].Nodup →
        ({p₀, p₁, p₂, p₃} : Finset (Fin K.n)) = zhTetFinset t₀_k →
        ∃ t ∈ K₁.tets,
          (zhTetFinset t).image τ_of =
            {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}}) →
    (∀ f_b : Finset (Fin K₁.n),
      K₁.isBdryFace f_b ↔
        (f_b.card = 3 ∧
         (∃ t ∈ K₁.tets, f_b ⊆ zhTetFinset t) ∧
         ∃ g_b : Finset (Fin K.n), K.isBdryFace g_b ∧ ∀ v ∈ f_b, τ_of v ⊆ g_b)) →
    (∀ e₁ ∈ surf2BdryEdges K₁.n trisX₁,
      ∃ e₀ ∈ surf2BdryEdges K.n trisX₀, ∀ v ∈ e₁, τ_of v ⊆ e₀) ∧
    (∀ v ∈ X₀_1,
      (∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ v ∈ f_b) ↔
        ∃ e₁ ∈ surf2BdryEdges K₁.n trisX₁, v ∈ e₁) ∧
    (∀ e₁ : Finset (Fin K₁.n), e₁.card = 2 → e₁ ⊆ X₀_1 →
      ((∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ e₁ ⊆ f_b) ↔
        e₁ ∈ surf2BdryEdges K₁.n trisX₁)) ∧
    ((∀ e₁ ∈ surf2Edges K₁.n trisX₁,
       (trisX₁.filter (fun f => decide (e₁ ⊆ f))).length = 1 ∨
       (trisX₁.filter (fun f => decide (e₁ ⊆ f))).length = 2) ∧
     (∀ v ∈ X₀_1,
       let lkEdges := (trisX₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
       let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
       IsSimpleGraphConn lkVerts lkEdges ∧
       ((∃ e₁ ∈ surf2BdryEdges K₁.n trisX₁, v ∈ e₁) →
         (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
         ∀ u ∈ lkVerts,
           (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
           (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
       ((¬ ∃ e₁ ∈ surf2BdryEdges K₁.n trisX₁, v ∈ e₁) →
         ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2))) :=
by
  intro K K₁ X₀ τ_of q_orig X₀_1 trisX₀ trisX₁
    hFC1_K hBdryVert_0 hBdryEdge_0 hNoBdryTri_0 hEdgeMult_0 hLink_0
    hInj_τ hSing_q hVertSpec hFlagTriSpec hChord_1 hFlag_bwd_X0 hBdryFace_1
  
  
  
  have h_eq_q_orig : ∀ {v : Fin K₁.n} {z : Fin K.n}, τ_of v = {z} → v = q_orig z := by
    intro v z hv
    exact hInj_τ (hv.trans (hSing_q z).symm)
  have hq_inj : Function.Injective q_orig := by
    intro z₁ z₂ hq
    have h1 : ({z₁} : Finset (Fin K.n)) = {z₂} := by
      rw [← hSing_q z₁, ← hSing_q z₂, hq]
    exact Finset.singleton_injective h1
  have hTris_nodup : ∀ (M : ZHCombMan3) (X : Finset (Fin M.n)), (fc1SurfTris M X).Nodup := by
    intro M X
    exact (Finset.nodup_toList _).filter _
  have hTris0_nodup : trisX₀.Nodup := hTris_nodup K X₀
  have hTris1_nodup : trisX₁.Nodup := hTris_nodup K₁ X₀_1
  have hTris0_mem : ∀ {f₀ : Finset (Fin K.n)}, f₀ ∈ trisX₀ → f₀.card = 3 ∧ f₀ ⊆ X₀ := by
    intro f₀ hf₀
    have hm : f₀ ∈ (X₀.powersetCard 3).toList := (List.mem_filter.mp hf₀).1
    have hp : f₀ ∈ X₀.powersetCard 3 := Finset.mem_toList.mp hm
    exact ⟨(Finset.mem_powersetCard.mp hp).2, (Finset.mem_powersetCard.mp hp).1⟩
  have hEdge0_mem : ∀ {e₀ : Finset (Fin K.n)}, e₀ ∈ surf2Edges K.n trisX₀ →
      e₀.card = 2 ∧ e₀ ⊆ X₀ ∧ ∃ f₀ ∈ trisX₀, e₀ ⊆ f₀ := by
    intro e₀ he₀
    rcases (Finset.mem_filter.mp he₀).2 with ⟨hc, f₀, hf₀, he_sub⟩
    exact ⟨hc, Finset.Subset.trans he_sub (hTris0_mem hf₀).2, f₀, hf₀, he_sub⟩
  have hFilter_len_eq_card : ∀ {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup)
      (P : α → Prop) [DecidablePred P],
      (L.filter (fun x => decide (P x))).length = (L.toFinset.filter P).card := by
    intro α _ L hnd P _
    have hnd' : (L.filter (fun x => decide (P x))).Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hnd']
    congr 1
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
  have hNodup3 : ∀ {x y z : Fin K.n}, [x, y, z].Nodup ↔ (x ≠ y ∧ x ≠ z ∧ y ≠ z) := by
    intro x y z
    simp [and_assoc]
  have hPerm3 : ∀ {α : Type} [DecidableEq α] (x y z : α),
      ({y, x, z} : Finset α) = {x, y, z} ∧
      ({x, z, y} : Finset α) = {x, y, z} ∧
      ({y, z, x} : Finset α) = {x, y, z} ∧
      ({z, y, x} : Finset α) = {x, y, z} := by
    intro α _ x y z
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;>
        (rintro (rfl | rfl | rfl) <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)))
  have hSub23 : ∀ {α : Type} [DecidableEq α] (x y z : α),
      ({x, y} : Finset α) ⊆ {x, y, z} := by
    intro α _ x y z w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hFlag3_cards : ∀ {p₀ p₁ p₂ : Fin K.n}, [p₀, p₁, p₂].Nodup →
      (p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂) ∧
      (({p₀} : Finset (Fin K.n)).card = 1 ∧
       ({p₀, p₁} : Finset (Fin K.n)).card = 2 ∧
       ({p₀, p₁, p₂} : Finset (Fin K.n)).card = 3) ∧
      ({({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}} : Finset (Finset (Fin K.n))).card = 3 ∧
      ∀ {s : Finset (Fin K.n)},
        s ∈ ({({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}} : Finset (Finset (Fin K.n))) →
        (s.card = 1 → s = {p₀}) ∧ (s.card = 2 → s = {p₀, p₁}) ∧ (s.card = 3 → s = {p₀, p₁, p₂}) := by
    intro p₀ p₁ p₂ hnd
    rcases hNodup3.mp hnd with ⟨h01, h02, h12⟩
    have hc1 : ({p₀} : Finset (Fin K.n)).card = 1 := Finset.card_singleton p₀
    have hc2 : ({p₀, p₁} : Finset (Fin K.n)).card = 2 := Finset.card_pair h01
    have hc3 : ({p₀, p₁, p₂} : Finset (Fin K.n)).card = 3 :=
      Finset.card_eq_three.mpr ⟨p₀, p₁, p₂, h01, h02, h12, rfl⟩
    have hne12 : ({p₀} : Finset (Fin K.n)) ≠ {p₀, p₁} := fun h => by
      have := congrArg Finset.card h; omega
    have hne13 : ({p₀} : Finset (Fin K.n)) ≠ {p₀, p₁, p₂} := fun h => by
      have := congrArg Finset.card h; omega
    have hne23 : ({p₀, p₁} : Finset (Fin K.n)) ≠ {p₀, p₁, p₂} := fun h => by
      have := congrArg Finset.card h; omega
    have hFC : ({({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}} :
        Finset (Finset (Fin K.n))).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, hne12, hne13, hne23, rfl⟩
    refine ⟨⟨h01, h02, h12⟩, ⟨hc1, hc2, hc3⟩, hFC, ?_⟩
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases hs with rfl | rfl | rfl <;> first | rfl | omega
    · rcases hs with rfl | rfl | rfl <;> first | rfl | omega
    · rcases hs with rfl | rfl | rfl <;> first | rfl | omega
  have hFlagTri_mem : ∀ {q₀ q₁ q₂ : Fin K.n} {u₁ u₂ u₃ : Fin K₁.n},
      [q₀, q₁, q₂].Nodup →
      ({q₀, q₁, q₂} : Finset (Fin K.n)) ∈ trisX₀ →
      τ_of u₁ = {q₀} →
      τ_of u₂ = {q₀, q₁} →
      τ_of u₃ = {q₀, q₁, q₂} →
      ({u₁, u₂, u₃} : Finset (Fin K₁.n)) ∈ trisX₁ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
    intro q₀ q₁ q₂ u₁ u₂ u₃ hnd hf₀ hu₁ hu₂ hu₃
    have himg : ({u₁, u₂, u₃} : Finset (Fin K₁.n)).image τ_of =
        {({q₀} : Finset (Fin K.n)), {q₀, q₁}, {q₀, q₁, q₂}} := by
      simp only [Finset.image_insert, Finset.image_singleton, hu₁, hu₂, hu₃]
    have hcard_img : (({u₁, u₂, u₃} : Finset (Fin K₁.n)).image τ_of).card = 3 := by
      rw [himg]; exact (hFlag3_cards hnd).2.2.1
    have hcard3 : ({u₁, u₂, u₃} : Finset (Fin K₁.n)).card = 3 := by
      rwa [Finset.card_image_of_injective _ hInj_τ] at hcard_img
    have hmem : ({u₁, u₂, u₃} : Finset (Fin K₁.n)) ∈ trisX₁ :=
      (hFlagTriSpec _).mpr ⟨hcard3, q₀, q₁, q₂, hnd, hf₀, himg⟩
    have hc_sep := (hFlag3_cards hnd).2.1
    have h12 : u₁ ≠ u₂ := fun h => by
      have : (τ_of u₁).card = (τ_of u₂).card := by rw [h]
      rw [hu₁, hu₂, hc_sep.1, hc_sep.2.1] at this; omega
    have h13 : u₁ ≠ u₃ := fun h => by
      have : (τ_of u₁).card = (τ_of u₃).card := by rw [h]
      rw [hu₁, hu₃, hc_sep.1, hc_sep.2.2] at this; omega
    have h23 : u₂ ≠ u₃ := fun h => by
      have : (τ_of u₂).card = (τ_of u₃).card := by rw [h]
      rw [hu₂, hu₃, hc_sep.2.1, hc_sep.2.2] at this; omega
    exact ⟨hmem, h12, h13, h23⟩
  have hMkFlagTri : ∀ {q₀ q₁ q₂ : Fin K.n},
      [q₀, q₁, q₂].Nodup →
      ({q₀, q₁, q₂} : Finset (Fin K.n)) ∈ trisX₀ →
      ∃ f₁ ∈ trisX₁, f₁.image τ_of = {({q₀} : Finset (Fin K.n)), {q₀, q₁}, {q₀, q₁, q₂}} := by
    intro q₀ q₁ q₂ hnd hf₀
    have he₀ : ({q₀, q₁} : Finset (Fin K.n)) ∈ surf2Edges K.n trisX₀ := by
      rw [surf2Edges, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hFlag3_cards hnd).2.1.2.1, {q₀, q₁, q₂}, hf₀, hSub23 q₀ q₁ q₂⟩
    obtain ⟨v₁, _, hv₁⟩ := (hVertSpec {q₀, q₁}).mpr (Or.inr (Or.inl he₀))
    obtain ⟨v₂, _, hv₂⟩ := (hVertSpec {q₀, q₁, q₂}).mpr (Or.inr (Or.inr hf₀))
    refine ⟨{q_orig q₀, v₁, v₂}, (hFlagTri_mem hnd hf₀ (hSing_q q₀) hv₁ hv₂).1, ?_⟩
    simp only [Finset.image_insert, Finset.image_singleton, hSing_q, hv₁, hv₂]
  have hCompleteEdge3 : ∀ {f₀ : Finset (Fin K.n)} {a b : Fin K.n},
      f₀.card = 3 → a ≠ b → ({a, b} : Finset (Fin K.n)) ⊆ f₀ →
      ∃ c : Fin K.n, [a, b, c].Nodup ∧ ({a, b, c} : Finset (Fin K.n)) = f₀ := by
    intro f₀ a b hf_card hab hab_sub
    have h_sd : (f₀ \ {a, b}).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hab_sub
      have h2 : ({a, b} : Finset (Fin K.n)).card = 2 := Finset.card_pair hab
      omega
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp h_sd
    have hc_mem : c ∈ f₀ \ {a, b} := by rw [hc_eq]; exact Finset.mem_singleton_self c
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc_mem
    refine ⟨c, hNodup3.mpr ⟨hab, Ne.symm hc_mem.2.1, Ne.symm hc_mem.2.2⟩, ?_⟩
    · ext x
      have hx_iff : x ∈ f₀ \ ({a, b} : Finset (Fin K.n)) ↔ x = c := by
        rw [hc_eq, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx_iff ⊢
      constructor
      · rintro (rfl | rfl | rfl)
        · exact hab_sub (by simp)
        · exact hab_sub (by simp)
        · exact hc_mem.1
      · intro hxf
        by_cases hxa : x = a
        · exact Or.inl hxa
        · by_cases hxb : x = b
          · exact Or.inr (Or.inl hxb)
          · exact Or.inr (Or.inr (hx_iff.mp ⟨hxf, hxa, hxb⟩))
  have hCompleteVert3 : ∀ {f₀ : Finset (Fin K.n)} {a : Fin K.n},
      f₀.card = 3 → a ∈ f₀ →
      ∃ b c : Fin K.n, b ≠ c ∧ f₀ \ {a} = {b, c} ∧
        [a, b, c].Nodup ∧ [a, c, b].Nodup ∧ ({a, b, c} : Finset (Fin K.n)) = f₀ := by
    intro f₀ a hf_card ha
    have ha_sub : ({a} : Finset (Fin K.n)) ⊆ f₀ := Finset.singleton_subset_iff.mpr ha
    have h_sd : (f₀ \ {a}).card = 2 := by
      have h1 := Finset.card_sdiff_add_card_eq_card ha_sub
      rw [Finset.card_singleton] at h1; omega
    obtain ⟨b, c, hbc, hbc_eq⟩ := Finset.card_eq_two.mp h_sd
    have hb_mem : b ∈ f₀ \ {a} := by rw [hbc_eq]; simp
    have hc_mem : c ∈ f₀ \ {a} := by rw [hbc_eq]; simp
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hb_mem hc_mem
    have hnd1 : [a, b, c].Nodup := hNodup3.mpr ⟨Ne.symm hb_mem.2, Ne.symm hc_mem.2, hbc⟩
    have hnd2 : [a, c, b].Nodup := hNodup3.mpr ⟨Ne.symm hc_mem.2, Ne.symm hb_mem.2, hbc.symm⟩
    refine ⟨b, c, hbc, hbc_eq, hnd1, hnd2, ?_⟩
    ext x
    have hx_iff : x ∈ f₀ \ ({a} : Finset (Fin K.n)) ↔ x ∈ ({b, c} : Finset (Fin K.n)) := by
      rw [hbc_eq]
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx_iff ⊢
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ha
      · exact hb_mem.1
      · exact hc_mem.1
    · intro hxf
      by_cases hxa : x = a
      · exact Or.inl hxa
      · exact Or.inr (hx_iff.mp ⟨hxf, hxa⟩)
  
  
  
  have hEdgeTypes : ∀ e₁ ∈ surf2Edges K₁.n trisX₁,
      (∃ e₀ ∈ surf2Edges K.n trisX₀, ∃ a ∈ e₀,
        e₁.image τ_of = {({a} : Finset (Fin K.n)), e₀}) ∨
      (∃ f₀ ∈ trisX₀, ∃ a ∈ f₀,
        e₁.image τ_of = {({a} : Finset (Fin K.n)), f₀}) ∨
      (∃ e₀ ∈ surf2Edges K.n trisX₀, ∃ f₀ ∈ trisX₀, e₀ ⊆ f₀ ∧
        e₁.image τ_of = {e₀, f₀}) := by
    intro e₁ he₁
    rcases (Finset.mem_filter.mp he₁).2 with ⟨he₁_card, f₁, hf₁, he₁_sub⟩
    obtain ⟨_, q₀, q₁, q₂, hnd, hf₀, hf₁_img⟩ := (hFlagTriSpec f₁).mp hf₁
    set S₁ : Finset (Fin K.n) := {q₀}
    set S₂ : Finset (Fin K.n) := {q₀, q₁}
    set S₃ : Finset (Fin K.n) := {q₀, q₁, q₂}
    set E := e₁.image τ_of
    have hE_card : E.card = 2 := by
      rw [Finset.card_image_of_injective e₁ hInj_τ, he₁_card]
    have hE_sub : E ⊆ {S₁, S₂, S₃} := by
      rw [← hf₁_img]
      exact (Finset.image_subset_image_iff hInj_τ).mpr he₁_sub
    have hF_card : ({S₁, S₂, S₃} : Finset (Finset (Fin K.n))).card = 3 :=
      (hFlag3_cards hnd).2.2.1
    have h_sd : (({S₁, S₂, S₃} : Finset (Finset (Fin K.n))) \ E).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hE_sub
      omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h_sd
    have hx_mem : x ∈ ({S₁, S₂, S₃} : Finset (Finset (Fin K.n))) \ E := by
      rw [hx_eq]; exact Finset.mem_singleton_self x
    rw [Finset.mem_sdiff] at hx_mem
    rcases hx_mem with ⟨hx_in, hx_not⟩
    have hS₂_edge : S₂ ∈ surf2Edges K.n trisX₀ := by
      rw [surf2Edges, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hFlag3_cards hnd).2.1.2.1, S₃, hf₀, hSub23 q₀ q₁ q₂⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
    rcases hx_in with rfl | rfl | rfl
    · right; right
      refine ⟨S₂, hS₂_edge, S₃, hf₀, hSub23 q₀ q₁ q₂, ?_⟩
      · refine Finset.eq_of_subset_of_card_le ?_ (le_trans Finset.card_le_two (by omega))
        intro y hy
        have hy3 := hE_sub hy
        have hy_ne : y ≠ S₁ := fun h => hx_not (h ▸ hy)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy3 ⊢
        rcases hy3 with rfl | rfl | rfl
        · exact absurd rfl hy_ne
        · exact Or.inl rfl
        · exact Or.inr rfl
    · right; left
      refine ⟨S₃, hf₀, q₀, by simp [S₃], ?_⟩
      refine Finset.eq_of_subset_of_card_le ?_ (le_trans Finset.card_le_two (by omega))
      intro y hy
      have hy3 := hE_sub hy
      have hy_ne : y ≠ S₂ := fun h => hx_not (h ▸ hy)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy3 ⊢
      rcases hy3 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl hy_ne
      · exact Or.inr rfl
    · left
      refine ⟨S₂, hS₂_edge, q₀, by simp [S₂], ?_⟩
      refine Finset.eq_of_subset_of_card_le ?_ (le_trans Finset.card_le_two (by omega))
      intro y hy
      have hy3 := hE_sub hy
      have hy_ne : y ≠ S₃ := fun h => hx_not (h ▸ hy)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy3 ⊢
      rcases hy3 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hy_ne
  have hMult12 : ∀ {e₁ : Finset (Fin K₁.n)} {e₀ : Finset (Fin K.n)} {a : Fin K.n},
      e₀ ∈ surf2Edges K.n trisX₀ → a ∈ e₀ →
      e₁.image τ_of = {({a} : Finset (Fin K.n)), e₀} →
      (trisX₁.filter (fun f => decide (e₁ ⊆ f))).length =
        (trisX₀.filter (fun f => decide (e₀ ⊆ f))).length := by
    intro e₁ e₀ a he₀ ha he₁_img
    rw [hFilter_len_eq_card hTris1_nodup (fun f => e₁ ⊆ f),
        hFilter_len_eq_card hTris0_nodup (fun f => e₀ ⊆ f)]
    have he₀_card : e₀.card = 2 := (hEdge0_mem he₀).1
    have ha_sub : ({a} : Finset (Fin K.n)) ⊆ e₀ := Finset.singleton_subset_iff.mpr ha
    have h_sd : (e₀ \ {a}).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card ha_sub
      rw [Finset.card_singleton] at h1; omega
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp h_sd
    have hb_mem : b ∈ e₀ \ {a} := by rw [hb_eq]; exact Finset.mem_singleton_self b
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hb_mem
    have hab : a ≠ b := Ne.symm hb_mem.2
    have he₀_ab : e₀ = {a, b} := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hab]; omega)
      intro x hx
      by_cases hxa : x = a
      · simp [hxa]
      · have hx_b : x ∈ e₀ \ {a} :=
          Finset.mem_sdiff.mpr ⟨hx, fun h => hxa (Finset.mem_singleton.mp h)⟩
        rw [hb_eq, Finset.mem_singleton] at hx_b
        simp [hx_b]
    set T₁ := trisX₁.toFinset.filter (fun f₁ => e₁ ⊆ f₁)
    set T₀ := trisX₀.toFinset.filter (fun g₀ => e₀ ⊆ g₀)
    have h_map : ∀ f₁ ∈ T₁,
        f₁.biUnion τ_of ∈ T₀ ∧
        f₁.image τ_of = {({a} : Finset (Fin K.n)), e₀, f₁.biUnion τ_of} := by
      intro f₁ hf₁_T
      rcases Finset.mem_filter.mp hf₁_T with ⟨hf₁_mem, he₁_sub⟩
      rw [List.mem_toFinset] at hf₁_mem
      obtain ⟨_, p₀, p₁, p₂, hnd, hg₀_mem, hf₁_img⟩ := (hFlagTriSpec f₁).mp hf₁_mem
      set g₀ : Finset (Fin K.n) := {p₀, p₁, p₂}
      have h_sub_img : ({({a} : Finset (Fin K.n)), e₀} : Finset _) ⊆
          {({p₀} : Finset (Fin K.n)), {p₀, p₁}, g₀} := by
        rw [← he₁_img, ← hf₁_img]
        exact (Finset.image_subset_image_iff hInj_τ).mpr he₁_sub
      have ha_in : ({a} : Finset (Fin K.n)) ∈
          ({({p₀} : Finset (Fin K.n)), {p₀, p₁}, g₀} : Finset _) :=
        h_sub_img (by simp)
      have he₀_in : e₀ ∈ ({({p₀} : Finset (Fin K.n)), {p₀, p₁}, g₀} : Finset _) :=
        h_sub_img (by simp)
      have ha_eq : ({a} : Finset (Fin K.n)) = {p₀} :=
        ((hFlag3_cards hnd).2.2.2 ha_in).1 (Finset.card_singleton a)
      have he₀_eq : e₀ = {p₀, p₁} :=
        ((hFlag3_cards hnd).2.2.2 he₀_in).2.1 he₀_card
      have he₀_sub_g₀ : e₀ ⊆ g₀ := by rw [he₀_eq]; exact hSub23 p₀ p₁ p₂
      have hbi : f₁.biUnion τ_of = g₀ := by
        ext z
        simp only [Finset.mem_biUnion]
        constructor
        · rintro ⟨w, hw, hzw⟩
          have hτ_in : τ_of w ∈ ({({p₀} : Finset (Fin K.n)), {p₀, p₁}, g₀} : Finset _) := by
            rw [← hf₁_img]; exact Finset.mem_image_of_mem τ_of hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hτ_in
          rcases hτ_in with h1 | h2 | h3
          · rw [h1, Finset.mem_singleton] at hzw; simp [g₀, hzw]
          · rw [h2] at hzw; rw [← he₀_eq] at hzw; exact he₀_sub_g₀ hzw
          · rwa [h3] at hzw
        · intro hzg
          have hg₀_img : g₀ ∈ f₁.image τ_of := by rw [hf₁_img]; simp
          obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hg₀_img
          exact ⟨w, hw, hw_eq.symm ▸ hzg⟩
      refine ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hbi.symm ▸ hg₀_mem), hbi.symm ▸ he₀_sub_g₀⟩, ?_⟩
      rw [hf₁_img, ← ha_eq, ← he₀_eq, hbi]
    refine Finset.card_bij (fun f₁ _ => f₁.biUnion τ_of)
      (fun f₁ hf₁ => (h_map f₁ hf₁).1)
      (fun f₁ hf₁ f₂ hf₂ hbi_eq => ?_)
      (fun g₀ hg₀ => ?_)
    · apply (Finset.image_inj hInj_τ).mp
      rw [(h_map f₁ hf₁).2, (h_map f₂ hf₂).2, hbi_eq]
    · rcases Finset.mem_filter.mp hg₀ with ⟨hg₀_mem, he₀_sub⟩
      rw [List.mem_toFinset] at hg₀_mem
      have hab_sub : ({a, b} : Finset (Fin K.n)) ⊆ g₀ := he₀_ab ▸ he₀_sub
      obtain ⟨c, hnd, habc_eq⟩ := hCompleteEdge3 (hTris0_mem hg₀_mem).1 hab hab_sub
      obtain ⟨f₁, hf₁_mem, hf₁_img⟩ := hMkFlagTri hnd (habc_eq.symm ▸ hg₀_mem)
      rw [← he₀_ab, habc_eq] at hf₁_img
      have he₁_sub : e₁ ⊆ f₁ := by
        apply (Finset.image_subset_image_iff hInj_τ).mp
        rw [he₁_img, hf₁_img]
        exact hSub23 _ _ _
      have hf₁_T : f₁ ∈ T₁ := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hf₁_mem, he₁_sub⟩
      refine ⟨f₁, hf₁_T, ?_⟩
      have h_img2 := (h_map f₁ hf₁_T).2
      rw [hf₁_img] at h_img2
      have hg₀_in : g₀ ∈ ({({a} : Finset (Fin K.n)), e₀, f₁.biUnion τ_of} : Finset _) := by
        rw [← h_img2]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg₀_in
      have hg₀_card : g₀.card = 3 := (hTris0_mem hg₀_mem).1
      rcases hg₀_in with h1 | h2 | h3
      · have := congrArg Finset.card h1; rw [Finset.card_singleton] at this; omega
      · have := congrArg Finset.card h2; omega
      · exact h3.symm
  have hMult13 : ∀ {e₁ : Finset (Fin K₁.n)} {f₀ : Finset (Fin K.n)} {a : Fin K.n},
      f₀ ∈ trisX₀ → a ∈ f₀ →
      e₁.image τ_of = {({a} : Finset (Fin K.n)), f₀} →
      (trisX₁.filter (fun f => decide (e₁ ⊆ f))).length = 2 := by
    intro e₁ f₀ a hf₀ ha he₁_img
    rw [hFilter_len_eq_card hTris1_nodup (fun f => e₁ ⊆ f)]
    obtain ⟨b, c, hbc, hf₀_sd, hnd_abc, hnd_acb, h_abc⟩ :=
      hCompleteVert3 (hTris0_mem hf₀).1 ha
    have h_acb : ({a, c, b} : Finset (Fin K.n)) = f₀ := (hPerm3 a b c).2.1.trans h_abc
    obtain ⟨f₁_b, hf₁_b_mem, hf₁_b_img⟩ := hMkFlagTri hnd_abc (h_abc.symm ▸ hf₀)
    obtain ⟨f₁_c, hf₁_c_mem, hf₁_c_img⟩ := hMkFlagTri hnd_acb (h_acb.symm ▸ hf₀)
    rw [h_abc] at hf₁_b_img
    rw [h_acb] at hf₁_c_img
    have hfb_ne_fc : f₁_b ≠ f₁_c := by
      intro heq
      have h_in : ({a, b} : Finset (Fin K.n)) ∈
          ({({a} : Finset (Fin K.n)), {a, c}, f₀} : Finset _) := by
        rw [← hf₁_c_img, ← heq, hf₁_b_img]; simp
      rw [← h_acb] at h_in
      have hab_eq_ac : ({a, b} : Finset (Fin K.n)) = {a, c} :=
        ((hFlag3_cards hnd_acb).2.2.2 h_in).2.1 (hFlag3_cards hnd_abc).2.1.2.1
      have hb_in : b ∈ ({a, c} : Finset (Fin K.n)) := by rw [← hab_eq_ac]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
      rcases hb_in with rfl | rfl
      · exact (hFlag3_cards hnd_abc).1.1 rfl
      · exact hbc rfl
    have h_eq_pair : trisX₁.toFinset.filter (fun f₁ => e₁ ⊆ f₁) = {f₁_b, f₁_c} := by
      ext f₁
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hf₁_mem, he₁_sub⟩
        obtain ⟨_, p₀, p₁, p₂, hnd, _, hf₁_img⟩ := (hFlagTriSpec f₁).mp hf₁_mem
        have h_sub_img : ({({a} : Finset (Fin K.n)), f₀} : Finset _) ⊆
            {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}} := by
          rw [← he₁_img, ← hf₁_img]
          exact (Finset.image_subset_image_iff hInj_τ).mpr he₁_sub
        have ha_eq : ({a} : Finset (Fin K.n)) = {p₀} :=
          ((hFlag3_cards hnd).2.2.2 (h_sub_img (by simp))).1 (Finset.card_singleton a)
        have hf₀_eq : f₀ = {p₀, p₁, p₂} :=
          ((hFlag3_cards hnd).2.2.2 (h_sub_img (by simp))).2.2 (hTris0_mem hf₀).1
        have hp₀ : p₀ = a := (Finset.singleton_injective ha_eq).symm
        have hp₁_sd : p₁ ∈ f₀ \ {a} := by
          rw [Finset.mem_sdiff, Finset.mem_singleton]
          refine ⟨by rw [hf₀_eq]; simp, ?_⟩
          rw [← hp₀]; exact (hFlag3_cards hnd).1.1.symm
        rw [hf₀_sd, Finset.mem_insert, Finset.mem_singleton] at hp₁_sd
        rcases hp₁_sd with rfl | rfl
        · left; apply (Finset.image_inj hInj_τ).mp
          rw [hf₁_img, hf₁_b_img, hf₀_eq, hp₀]
        · right; apply (Finset.image_inj hInj_τ).mp
          rw [hf₁_img, hf₁_c_img, hf₀_eq, hp₀]
      · rintro (rfl | rfl)
        · refine ⟨hf₁_b_mem, (Finset.image_subset_image_iff hInj_τ).mp ?_⟩
          rw [he₁_img, hf₁_b_img, (hPerm3 ({a}) f₀ {a, b}).2.1]
          exact hSub23 _ _ _
        · refine ⟨hf₁_c_mem, (Finset.image_subset_image_iff hInj_τ).mp ?_⟩
          rw [he₁_img, hf₁_c_img, (hPerm3 ({a}) f₀ {a, c}).2.1]
          exact hSub23 _ _ _
    rw [h_eq_pair, Finset.card_pair hfb_ne_fc]
  have hMult23 : ∀ {e₁ : Finset (Fin K₁.n)} {e₀ f₀ : Finset (Fin K.n)},
      e₀ ∈ surf2Edges K.n trisX₀ → f₀ ∈ trisX₀ → e₀ ⊆ f₀ →
      e₁.image τ_of = {e₀, f₀} →
      (trisX₁.filter (fun f => decide (e₁ ⊆ f))).length = 2 := by
    intro e₁ e₀ f₀ he₀ hf₀ he₀_sub he₁_img
    rw [hFilter_len_eq_card hTris1_nodup (fun f => e₁ ⊆ f)]
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hEdge0_mem he₀).1
    obtain ⟨c, hnd_abc, h_abc⟩ := hCompleteEdge3 (hTris0_mem hf₀).1 hab he₀_sub
    have hnd_bac : [b, a, c].Nodup := by
      rcases (hFlag3_cards hnd_abc).1 with ⟨_, hac, hbc⟩
      exact hNodup3.mpr ⟨hab.symm, hbc, hac⟩
    have h_bac : ({b, a, c} : Finset (Fin K.n)) = f₀ := (hPerm3 a b c).1.trans h_abc
    obtain ⟨f₁_a, hf₁_a_mem, hf₁_a_img⟩ := hMkFlagTri hnd_abc (h_abc.symm ▸ hf₀)
    obtain ⟨f₁_b, hf₁_b_mem, hf₁_b_img⟩ := hMkFlagTri hnd_bac (h_bac.symm ▸ hf₀)
    rw [h_abc] at hf₁_a_img
    rw [h_bac, Finset.pair_comm b a] at hf₁_b_img
    have hfa_ne_fb : f₁_a ≠ f₁_b := by
      intro heq
      have h_in : ({a} : Finset (Fin K.n)) ∈
          ({({b} : Finset (Fin K.n)), {a, b}, f₀} : Finset _) := by
        rw [← hf₁_b_img, ← heq, hf₁_a_img]; simp
      rw [← Finset.pair_comm b a, ← h_bac] at h_in
      have ha_eq_b : ({a} : Finset (Fin K.n)) = {b} :=
        ((hFlag3_cards hnd_bac).2.2.2 h_in).1 (Finset.card_singleton a)
      exact hab (Finset.singleton_injective ha_eq_b)
    have h_eq_pair : trisX₁.toFinset.filter (fun f₁ => e₁ ⊆ f₁) = {f₁_a, f₁_b} := by
      ext f₁
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hf₁_mem, he₁_sub⟩
        obtain ⟨_, p₀, p₁, p₂, hnd, _, hf₁_img⟩ := (hFlagTriSpec f₁).mp hf₁_mem
        have h_sub_img : ({{a, b}, f₀} : Finset _) ⊆
            {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}} := by
          rw [← he₁_img, ← hf₁_img]
          exact (Finset.image_subset_image_iff hInj_τ).mpr he₁_sub
        have hab_eq : ({a, b} : Finset (Fin K.n)) = {p₀, p₁} :=
          ((hFlag3_cards hnd).2.2.2 (h_sub_img (by simp))).2.1 (Finset.card_pair hab)
        have hf₀_eq : f₀ = {p₀, p₁, p₂} :=
          ((hFlag3_cards hnd).2.2.2 (h_sub_img (by simp))).2.2 (hTris0_mem hf₀).1
        have hp₀_in : p₀ ∈ ({a, b} : Finset (Fin K.n)) := by rw [hab_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp₀_in
        rcases hp₀_in with rfl | rfl
        · left; apply (Finset.image_inj hInj_τ).mp
          rw [hf₁_img, hf₁_a_img, ← hab_eq, ← hf₀_eq]
        · right; apply (Finset.image_inj hInj_τ).mp
          rw [hf₁_img, hf₁_b_img, ← hab_eq, ← hf₀_eq]
      · rintro (rfl | rfl)
        · refine ⟨hf₁_a_mem, (Finset.image_subset_image_iff hInj_τ).mp ?_⟩
          rw [he₁_img, hf₁_a_img, ← (hPerm3 ({a}) {a, b} f₀).2.2.1]
          exact hSub23 _ _ _
        · refine ⟨hf₁_b_mem, (Finset.image_subset_image_iff hInj_τ).mp ?_⟩
          rw [he₁_img, hf₁_b_img, ← (hPerm3 ({b}) {a, b} f₀).2.2.1]
          exact hSub23 _ _ _
    rw [h_eq_pair, Finset.card_pair hfa_ne_fb]
  have hEdgeMult_1 : ∀ e₁ ∈ surf2Edges K₁.n trisX₁,
      (trisX₁.filter (fun f => decide (e₁ ⊆ f))).length = 1 ∨
      (trisX₁.filter (fun f => decide (e₁ ⊆ f))).length = 2 := by
    intro e₁ he₁
    rcases hEdgeTypes e₁ he₁ with
      ⟨e₀, he₀, a, ha, himg⟩ | ⟨f₀, hf₀, a, ha, himg⟩ | ⟨e₀, he₀, f₀, hf₀, hsub, himg⟩
    · rw [hMult12 he₀ ha himg]; exact hEdgeMult_0 e₀ he₀
    · right; exact hMult13 hf₀ ha himg
    · right; exact hMult23 he₀ hf₀ hsub himg
  have hBdryEdgeSpec : ∀ e₁ : Finset (Fin K₁.n),
      e₁ ∈ surf2BdryEdges K₁.n trisX₁ ↔
        (e₁.card = 2 ∧ ∃ e₀ ∈ surf2BdryEdges K.n trisX₀, ∃ a ∈ e₀,
          e₁.image τ_of = {({a} : Finset (Fin K.n)), e₀}) := by
    intro e₁
    constructor
    · intro he₁_b
      rcases Finset.mem_filter.mp he₁_b with ⟨he₁_edge, hlen1⟩
      have he₁_card : e₁.card = 2 := (Finset.mem_filter.mp he₁_edge).2.1
      rcases hEdgeTypes e₁ he₁_edge with
        ⟨e₀, he₀, a, ha, himg⟩ | ⟨f₀, hf₀, a, ha, himg⟩ | ⟨e₀, he₀, f₀, hf₀, hsub, himg⟩
      · rw [hMult12 he₀ ha himg] at hlen1
        exact ⟨he₁_card, e₀, Finset.mem_filter.mpr ⟨he₀, hlen1⟩, a, ha, himg⟩
      · rw [hMult13 hf₀ ha himg] at hlen1; omega
      · rw [hMult23 he₀ hf₀ hsub himg] at hlen1; omega
    · rintro ⟨he₁_card, e₀, he₀_b, a, ha, himg⟩
      rcases Finset.mem_filter.mp he₀_b with ⟨he₀_edge, hlen0⟩
      obtain ⟨he₀_card, _, f₀, hf₀, he₀_sub⟩ := hEdge0_mem he₀_edge
      have ha_sub : ({a} : Finset (Fin K.n)) ⊆ e₀ := Finset.singleton_subset_iff.mpr ha
      have h_sd : (e₀ \ {a}).card = 1 := by
        have h1 := Finset.card_sdiff_add_card_eq_card ha_sub
        rw [Finset.card_singleton] at h1; omega
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp h_sd
      have hb_mem : b ∈ e₀ \ {a} := by rw [hb_eq]; exact Finset.mem_singleton_self b
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hb_mem
      have hab : a ≠ b := Ne.symm hb_mem.2
      have he₀_ab : e₀ = {a, b} := by
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hab]; omega)
        intro x hx
        by_cases hxa : x = a
        · simp [hxa]
        · have hxb : x ∈ e₀ \ {a} :=
            Finset.mem_sdiff.mpr ⟨hx, fun h => hxa (Finset.mem_singleton.mp h)⟩
          rw [hb_eq, Finset.mem_singleton] at hxb; simp [hxb]
      obtain ⟨c, hnd, h_abc⟩ := hCompleteEdge3 (hTris0_mem hf₀).1 hab (he₀_ab ▸ he₀_sub)
      obtain ⟨f₁, hf₁_mem, hf₁_img⟩ := hMkFlagTri hnd (h_abc.symm ▸ hf₀)
      rw [← he₀_ab, h_abc] at hf₁_img
      have he₁_sub : e₁ ⊆ f₁ := by
        apply (Finset.image_subset_image_iff hInj_τ).mp
        rw [himg, hf₁_img]
        exact hSub23 _ _ _
      have he₁_edge : e₁ ∈ surf2Edges K₁.n trisX₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁_card, f₁, hf₁_mem, he₁_sub⟩
      refine Finset.mem_filter.mpr ⟨he₁_edge, ?_⟩
      rw [hMult12 he₀_edge ha himg, hlen0]
  have hBdryEdgePush : ∀ e₁ ∈ surf2BdryEdges K₁.n trisX₁,
      ∃ e₀ ∈ surf2BdryEdges K.n trisX₀, ∀ v ∈ e₁, τ_of v ⊆ e₀ := by
    intro e₁ he₁
    obtain ⟨_, e₀, he₀_b, a, ha, himg⟩ := (hBdryEdgeSpec e₁).mp he₁
    refine ⟨e₀, he₀_b, fun v hv => ?_⟩
    have hτ_in : τ_of v ∈ ({({a} : Finset (Fin K.n)), e₀} : Finset _) := by
      rw [← himg]; exact Finset.mem_image_of_mem τ_of hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hτ_in
    rcases hτ_in with h1 | h2
    · rw [h1]; exact Finset.singleton_subset_iff.mpr ha
    · rw [h2]
  
  
  
  have hBdryEdgeBwd_uncond : ∀ e₁ ∈ surf2BdryEdges K₁.n trisX₁,
      ∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ e₁ ⊆ f_b := by
    intro e₁ he₁_b
    obtain ⟨_, e₀, he₀_b, a, ha, himg⟩ := (hBdryEdgeSpec e₁).mp he₁_b
    have he₀_edge : e₀ ∈ surf2Edges K.n trisX₀ := (Finset.mem_filter.mp he₀_b).1
    obtain ⟨he₀_card, he₀_X0, _⟩ := hEdge0_mem he₀_edge
    have ha_sub : ({a} : Finset (Fin K.n)) ⊆ e₀ := Finset.singleton_subset_iff.mpr ha
    have h_sd_e : (e₀ \ {a}).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card ha_sub
      rw [Finset.card_singleton] at h1; omega
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp h_sd_e
    have hb_mem : b ∈ e₀ \ {a} := by rw [hb_eq]; exact Finset.mem_singleton_self b
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hb_mem
    have hab : a ≠ b := Ne.symm hb_mem.2
    have he₀_ab : e₀ = {a, b} := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hab]; omega)
      intro x hx
      by_cases hxa : x = a
      · simp [hxa]
      · have hxb : x ∈ e₀ \ {a} :=
          Finset.mem_sdiff.mpr ⟨hx, fun h => hxa (Finset.mem_singleton.mp h)⟩
        rw [hb_eq, Finset.mem_singleton] at hxb; simp [hxb]
    obtain ⟨g_b, hgb_bdry, he₀_gb⟩ := (hBdryEdge_0 e₀ he₀_card he₀_X0).mpr he₀_b
    rcases hgb_bdry with ⟨hgb_card, hgb_len⟩
    obtain ⟨t₀_k, ht₀_filt⟩ :=
      List.exists_mem_of_length_pos (by rw [hgb_len]; exact Nat.zero_lt_one)
    rw [List.mem_filter, decide_eq_true_eq] at ht₀_filt
    rcases ht₀_filt with ⟨ht₀_k, hgb_sub_t⟩
    have ht₀_card : (zhTetFinset t₀_k).card = 4 := hFC1_K.2.2.1 t₀_k ht₀_k
    obtain ⟨p₂, hnd3, hgb_eq⟩ := hCompleteEdge3 hgb_card hab (he₀_ab ▸ he₀_gb)
    have h_sd_t : (zhTetFinset t₀_k \ g_b).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hgb_sub_t
      omega
    obtain ⟨p₃, hp₃_eq⟩ := Finset.card_eq_one.mp h_sd_t
    have hp₃_mem : p₃ ∈ zhTetFinset t₀_k \ g_b := by
      rw [hp₃_eq]; exact Finset.mem_singleton_self p₃
    rw [Finset.mem_sdiff] at hp₃_mem
    rcases hp₃_mem with ⟨hp₃_in_t, hp₃_not_gb⟩
    have hnd4 : [a, b, p₂, p₃].Nodup := by
      rcases (hFlag3_cards hnd3).1 with ⟨_, hap₂, hbp₂⟩
      have hap₃ : a ≠ p₃ := fun h => hp₃_not_gb (by rw [← h, ← hgb_eq]; simp)
      have hbp₃ : b ≠ p₃ := fun h => hp₃_not_gb (by rw [← h, ← hgb_eq]; simp)
      have hp₂p₃ : p₂ ≠ p₃ := fun h => hp₃_not_gb (by rw [← h, ← hgb_eq]; simp)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
        not_false_eq_true, not_or, List.nodup_nil, and_true]
      exact ⟨⟨hab, hap₂, hap₃⟩, ⟨hbp₂, hbp₃⟩, hp₂p₃⟩
    have htet_eq : ({a, b, p₂, p₃} : Finset (Fin K.n)) = zhTetFinset t₀_k := by
      ext x
      have hx_iff : x ∈ zhTetFinset t₀_k \ g_b ↔ x = p₃ := by
        rw [hp₃_eq, Finset.mem_singleton]
      rw [Finset.mem_sdiff, ← hgb_eq] at hx_iff
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_iff ⊢
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact hgb_sub_t (by rw [← hgb_eq]; simp)
        · exact hgb_sub_t (by rw [← hgb_eq]; simp)
        · exact hgb_sub_t (by rw [← hgb_eq]; simp)
        · exact hp₃_in_t
      · intro hxt
        by_cases hxg : x = a ∨ x = b ∨ x = p₂
        · rcases hxg with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (hx_iff.mp ⟨hxt, hxg⟩)))
    have ha_inter : (zhTetFinset t₀_k ∩ X₀).Nonempty :=
      ⟨a, Finset.mem_inter.mpr ⟨hgb_sub_t (he₀_gb ha), he₀_X0 ha⟩⟩
    obtain ⟨t, ht_mem, ht_img⟩ := hFlag_bwd_X0 t₀_k ht₀_k ha_inter a b p₂ p₃ hnd4 htet_eq
    rw [← he₀_ab, hgb_eq] at ht_img
    let f_b : Finset (Fin K₁.n) := (zhTetFinset t).filter (fun v => τ_of v ⊆ g_b)
    have hfb_img : f_b.image τ_of = {({a} : Finset (Fin K.n)), e₀, g_b} := by
      ext s
      simp only [f_b, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨v, ⟨hv_t, hv_gb⟩, rfl⟩
        have hτ_in : τ_of v ∈
            ({({a} : Finset (Fin K.n)), e₀, g_b, {a, b, p₂, p₃}} : Finset _) := by
          rw [← ht_img]; exact Finset.mem_image_of_mem τ_of hv_t
        simp only [Finset.mem_insert, Finset.mem_singleton] at hτ_in
        rcases hτ_in with h1 | h2 | h3 | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
        · exfalso; apply hp₃_not_gb
          exact hv_gb (by rw [h4]; simp)
      · intro hs
        have hs_in_4 : s ∈ (zhTetFinset t).image τ_of := by
          rw [ht_img]; simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hs with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        obtain ⟨v, hv_t, rfl⟩ := Finset.mem_image.mp hs_in_4
        refine ⟨v, ⟨hv_t, ?_⟩, rfl⟩
        rcases hs with h1 | h2 | h3
        · rw [h1]; exact Finset.singleton_subset_iff.mpr (he₀_gb ha)
        · rw [h2]; exact he₀_gb
        · rw [h3]
    have hfb_card : f_b.card = 3 := by
      rw [← Finset.card_image_of_injective f_b hInj_τ, hfb_img, he₀_ab, ← hgb_eq]
      exact (hFlag3_cards hnd3).2.2.1
    have hfb_bdry : K₁.isBdryFace f_b :=
      (hBdryFace_1 f_b).mpr ⟨hfb_card, ⟨t, ht_mem, Finset.filter_subset _ _⟩,
        ⟨g_b, ⟨hgb_card, hgb_len⟩, fun v hv => (Finset.mem_filter.mp hv).2⟩⟩
    have he₁_sub_fb : e₁ ⊆ f_b := by
      apply (Finset.image_subset_image_iff hInj_τ).mp
      rw [himg, hfb_img]
      exact hSub23 _ _ _
    exact ⟨f_b, hfb_bdry, he₁_sub_fb⟩
  have hBdryEdge_1 : ∀ e₁ : Finset (Fin K₁.n), e₁.card = 2 → e₁ ⊆ X₀_1 →
      ((∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ e₁ ⊆ f_b) ↔
        e₁ ∈ surf2BdryEdges K₁.n trisX₁) := by
    intro e₁ he₁_card he₁_X0
    constructor
    · rintro ⟨f_b, hfb_bdry, he₁_fb⟩
      obtain ⟨_, ⟨t, ht_mem, hfb_t⟩, ⟨g_b, hgb_bdry, hfb_gb⟩⟩ := (hBdryFace_1 f_b).mp hfb_bdry
      have he₁_edge : e₁ ∈ surf2Edges K₁.n trisX₁ :=
        hChord_1 e₁ he₁_card he₁_X0 ⟨t, ht_mem, Finset.Subset.trans he₁_fb hfb_t⟩
      rcases hEdgeTypes e₁ he₁_edge with
        ⟨e₀, he₀, a, ha, himg⟩ | ⟨f₀, hf₀, a, _, himg⟩ | ⟨e₀, _, f₀, hf₀, _, himg⟩
      · have he₀_in : e₀ ∈ e₁.image τ_of := by rw [himg]; simp
        obtain ⟨v, hv_e1, hv_eq⟩ := Finset.mem_image.mp he₀_in
        have he₀_gb : e₀ ⊆ g_b := hv_eq ▸ hfb_gb v (he₁_fb hv_e1)
        obtain ⟨he₀_card, he₀_X0, _⟩ := hEdge0_mem he₀
        have he₀_b : e₀ ∈ surf2BdryEdges K.n trisX₀ :=
          (hBdryEdge_0 e₀ he₀_card he₀_X0).mp ⟨g_b, hgb_bdry, he₀_gb⟩
        exact (hBdryEdgeSpec e₁).mpr ⟨he₁_card, e₀, he₀_b, a, ha, himg⟩
      · exfalso
        have hf₀_in : f₀ ∈ e₁.image τ_of := by rw [himg]; simp
        obtain ⟨v, hv_e1, hv_eq⟩ := Finset.mem_image.mp hf₀_in
        have hf₀_gb : f₀ ⊆ g_b := hv_eq ▸ hfb_gb v (he₁_fb hv_e1)
        have hf₀_eq_gb : f₀ = g_b :=
          Finset.eq_of_subset_of_card_le hf₀_gb (by rw [hgb_bdry.1, (hTris0_mem hf₀).1])
        exact hNoBdryTri_0 f₀ hf₀ (hf₀_eq_gb.symm ▸ hgb_bdry)
      · exfalso
        have hf₀_in : f₀ ∈ e₁.image τ_of := by rw [himg]; simp
        obtain ⟨v, hv_e1, hv_eq⟩ := Finset.mem_image.mp hf₀_in
        have hf₀_gb : f₀ ⊆ g_b := hv_eq ▸ hfb_gb v (he₁_fb hv_e1)
        have hf₀_eq_gb : f₀ = g_b :=
          Finset.eq_of_subset_of_card_le hf₀_gb (by rw [hgb_bdry.1, (hTris0_mem hf₀).1])
        exact hNoBdryTri_0 f₀ hf₀ (hf₀_eq_gb.symm ▸ hgb_bdry)
    · exact hBdryEdgeBwd_uncond e₁
  have hBdryVert_1 : ∀ v ∈ X₀_1,
      (∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ v ∈ f_b) ↔
        ∃ e₁ ∈ surf2BdryEdges K₁.n trisX₁, v ∈ e₁ := by
    intro v hv_X0
    constructor
    · rintro ⟨f_b, hfb_bdry, hv_fb⟩
      obtain ⟨_, _, ⟨g_b, hgb_bdry, hfb_gb⟩⟩ := (hBdryFace_1 f_b).mp hfb_bdry
      have hv_gb : τ_of v ⊆ g_b := hfb_gb v hv_fb
      rcases (hVertSpec (τ_of v)).mp ⟨v, hv_X0, rfl⟩ with
        ⟨a, ha_X0, hτ_eq⟩ | hτ_edge | hτ_tri
      · have ha_gb : a ∈ g_b := hv_gb (by rw [hτ_eq]; simp)
        obtain ⟨e₀, he₀_b, ha_e0⟩ := (hBdryVert_0 a ha_X0).mp ⟨g_b, hgb_bdry, ha_gb⟩
        have he₀_edge : e₀ ∈ surf2Edges K.n trisX₀ := (Finset.mem_filter.mp he₀_b).1
        obtain ⟨v_e, _, hv_e⟩ := (hVertSpec e₀).mpr (Or.inr (Or.inl he₀_edge))
        have hv_ne : v ≠ v_e := fun h => by
          have : (τ_of v).card = (τ_of v_e).card := by rw [h]
          rw [hτ_eq, hv_e, Finset.card_singleton, (hEdge0_mem he₀_edge).1] at this; omega
        refine ⟨{v, v_e}, (hBdryEdgeSpec {v, v_e}).mpr ⟨Finset.card_pair hv_ne, e₀, he₀_b,
          a, ha_e0, ?_⟩, by simp⟩
        simp only [Finset.image_insert, Finset.image_singleton, hτ_eq, hv_e]
      · obtain ⟨he₀_card, he₀_X0, _⟩ := hEdge0_mem hτ_edge
        have he₀_b : τ_of v ∈ surf2BdryEdges K.n trisX₀ :=
          (hBdryEdge_0 (τ_of v) he₀_card he₀_X0).mp ⟨g_b, hgb_bdry, hv_gb⟩
        obtain ⟨a, ha_in⟩ := Finset.card_pos.mp (by omega : 0 < (τ_of v).card)
        have hq_ne : q_orig a ≠ v := fun h => by
          have : (τ_of (q_orig a)).card = (τ_of v).card := by rw [h]
          rw [hSing_q, Finset.card_singleton, he₀_card] at this; omega
        refine ⟨{q_orig a, v}, (hBdryEdgeSpec {q_orig a, v}).mpr ⟨Finset.card_pair hq_ne,
          τ_of v, he₀_b, a, ha_in, ?_⟩, by simp⟩
        simp only [Finset.image_insert, Finset.image_singleton, hSing_q]
      · exfalso
        have hf_eq : τ_of v = g_b :=
          Finset.eq_of_subset_of_card_le hv_gb (by rw [hgb_bdry.1, (hTris0_mem hτ_tri).1])
        exact hNoBdryTri_0 (τ_of v) hτ_tri (hf_eq.symm ▸ hgb_bdry)
    · rintro ⟨e₁, he₁_b, hv_e1⟩
      obtain ⟨f_b, hfb_bdry, he₁_fb⟩ := hBdryEdgeBwd_uncond e₁ he₁_b
      exact ⟨f_b, hfb_bdry, he₁_fb hv_e1⟩
  
  
  
  have hLkV_iff : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (w z : Fin N),
      (∃ s ∈ (tris.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w}), z ∈ s) ↔
        ({w, z} : Finset (Fin N)) ∈ surf2Edges N tris := by
    intro N tris w z
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨f, ⟨hf, hwf⟩, rfl⟩, hzf⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hzf
      refine ⟨Finset.card_pair (Ne.symm hzf.2), f, hf, ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hwf
      · exact hzf.1
    · rintro ⟨hcard, f, hf, hsub⟩
      have hwz : w ≠ z := by
        rintro rfl
        simp only [Finset.pair_eq_singleton, Finset.card_singleton] at hcard; omega
      refine ⟨f \ {w}, ⟨f, ⟨hf, hsub (by simp)⟩, rfl⟩, ?_⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨hsub (by simp), hwz.symm⟩
  have hLkDeg_eq : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (w z : Fin N),
      z ≠ w →
      (((tris.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})).filter
        (fun s => decide (z ∈ s))).length =
        (tris.filter (fun f => decide (({w, z} : Finset (Fin N)) ⊆ f))).length := by
    intro N tris w z hzw
    rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1; congr 1
    funext f
    simp only [Function.comp_apply, Bool.and_eq_decide, decide_eq_true_eq, decide_eq_decide,
      Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hzf, _⟩, hwf⟩ x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro hsub
      exact ⟨⟨hsub (by simp), hzw⟩, hsub (by simp)⟩
  have hLkDeg1_iff : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (w z : Fin N),
      ((∃ s ∈ (tris.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w}), z ∈ s) ∧
       (((tris.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})).filter
         (fun s => decide (z ∈ s))).length = 1) ↔
        ({w, z} : Finset (Fin N)) ∈ surf2BdryEdges N tris := by
    intro N tris w z
    rw [hLkV_iff N tris w z, surf2BdryEdges, Finset.mem_filter]
    constructor
    · rintro ⟨hedge, hlen⟩
      have hcard : ({w, z} : Finset (Fin N)).card = 2 := (Finset.mem_filter.mp hedge).2.1
      have hzw : z ≠ w := by
        rintro rfl; simp only [Finset.pair_eq_singleton, Finset.card_singleton] at hcard; omega
      rw [hLkDeg_eq N tris w z hzw] at hlen
      exact ⟨hedge, hlen⟩
    · rintro ⟨hedge, hlen⟩
      have hcard : ({w, z} : Finset (Fin N)).card = 2 := (Finset.mem_filter.mp hedge).2.1
      have hzw : z ≠ w := by
        rintro rfl; simp only [Finset.pair_eq_singleton, Finset.card_singleton] at hcard; omega
      rw [← hLkDeg_eq N tris w z hzw] at hlen
      exact ⟨hedge, hlen⟩
  have hLink_1 : ∀ v ∈ X₀_1,
      let lkEdges := (trisX₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e₁ ∈ surf2BdryEdges K₁.n trisX₁, v ∈ e₁) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e₁ ∈ surf2BdryEdges K₁.n trisX₁, v ∈ e₁) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v hv_X0 lkEdges lkVerts
    have hDeg12 : ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro u hu
      have hedge : ({v, u} : Finset (Fin K₁.n)) ∈ surf2Edges K₁.n trisX₁ :=
        (hLkV_iff K₁.n trisX₁ v u).mp (Finset.mem_filter.mp hu).2
      have hcard : ({v, u} : Finset (Fin K₁.n)).card = 2 := (Finset.mem_filter.mp hedge).2.1
      have huv : u ≠ v := by
        rintro rfl; simp only [Finset.pair_eq_singleton, Finset.card_singleton] at hcard; omega
      rw [hLkDeg_eq K₁.n trisX₁ v u huv]
      exact hEdgeMult_1 {v, u} hedge
    have hIntDeg2 : (¬ ∃ e₁ ∈ surf2BdryEdges K₁.n trisX₁, v ∈ e₁) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro hno u hu
      rcases hDeg12 u hu with h1 | h2
      · exfalso
        have hb : ({v, u} : Finset (Fin K₁.n)) ∈ surf2BdryEdges K₁.n trisX₁ :=
          (hLkDeg1_iff K₁.n trisX₁ v u).mp ⟨(Finset.mem_filter.mp hu).2, h1⟩
        exact hno ⟨{v, u}, hb, by simp⟩
      · exact h2
    have hBdryDeg1Card : (∃ e₁ ∈ surf2BdryEdges K₁.n trisX₁, v ∈ e₁) →
        (lkVerts.filter (fun u =>
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 := by
      rintro ⟨e_star, he_star, hv_star⟩
      set B₁ := Finset.univ.filter (fun u : Fin K₁.n =>
        ({v, u} : Finset (Fin K₁.n)) ∈ surf2BdryEdges K₁.n trisX₁)
      have hB₁_eq : lkVerts.filter (fun u =>
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) = B₁ := by
        ext u
        simp only [B₁, lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hLkDeg1_iff K₁.n trisX₁ v u
      rw [hB₁_eq]
      obtain ⟨_, e₀_star, he₀_star, a_star, ha_star, himg_star⟩ :=
        (hBdryEdgeSpec e_star).mp he_star
      have hτ_in : τ_of v ∈ ({({a_star} : Finset (Fin K.n)), e₀_star} : Finset _) := by
        rw [← himg_star]; exact Finset.mem_image_of_mem τ_of hv_star
      have he₀_star_edge : e₀_star ∈ surf2Edges K.n trisX₀ := (Finset.mem_filter.mp he₀_star).1
      have he₀_star_card : e₀_star.card = 2 := (hEdge0_mem he₀_star_edge).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ_in
      rcases hτ_in with hτ_sing | hτ_edge
      · 
        have ha_X0 : a_star ∈ X₀ := (hEdge0_mem he₀_star_edge).2.1 ha_star
        set B₀ := Finset.univ.filter (fun w : Fin K.n =>
          ({a_star, w} : Finset (Fin K.n)) ∈ surf2BdryEdges K.n trisX₀)
        have hB₀_card : B₀.card = 2 := by
          have hL0 := ((hLink_0 a_star ha_X0).2.1 ⟨e₀_star, he₀_star, ha_star⟩).1
          rw [← hL0]
          congr 1; ext w
          simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hLkDeg1_iff K.n trisX₀ a_star w).symm
        set E₀_bdry := (surf2BdryEdges K.n trisX₀).filter (fun e₀ => a_star ∈ e₀)
        have h_bij1 : B₁.card = E₀_bdry.card := by
          refine Finset.card_bij (fun u _ => τ_of u)
            (fun u hu => ?_)
            (fun u₁ _ u₂ _ h_eq => hInj_τ h_eq)
            (fun e₀ he₀ => ?_)
          · simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            obtain ⟨_, e₀, he₀_b, x, hx_e0, himg⟩ := (hBdryEdgeSpec {v, u}).mp hu
            simp only [Finset.image_insert, Finset.image_singleton, hτ_sing] at himg
            have he₀_c2 : e₀.card = 2 := (hEdge0_mem (Finset.mem_filter.mp he₀_b).1).1
            have ha_in : ({a_star} : Finset (Fin K.n)) ∈
                ({({x} : Finset (Fin K.n)), e₀} : Finset _) := by rw [← himg]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
            have hax : a_star = x := by
              rcases ha_in with h1 | h2
              · exact Finset.singleton_injective h1
              · have := congrArg Finset.card h2; rw [Finset.card_singleton] at this; omega
            have he₀_in : e₀ ∈ ({{a_star}, τ_of u} : Finset _) := by rw [himg]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at he₀_in
            have he₀_u : e₀ = τ_of u := by
              rcases he₀_in with h1 | h2
              · have := congrArg Finset.card h1; rw [Finset.card_singleton] at this; omega
              · exact h2
            exact Finset.mem_filter.mpr ⟨he₀_u ▸ he₀_b, he₀_u ▸ hax ▸ hx_e0⟩
          · rcases Finset.mem_filter.mp he₀ with ⟨he₀_b, ha_e0⟩
            have he₀_edge : e₀ ∈ surf2Edges K.n trisX₀ := (Finset.mem_filter.mp he₀_b).1
            obtain ⟨u, _, hu_eq⟩ := (hVertSpec e₀).mpr (Or.inr (Or.inl he₀_edge))
            have hvu_ne : v ≠ u := fun h => by
              have : (τ_of v).card = (τ_of u).card := by rw [h]
              rw [hτ_sing, hu_eq, Finset.card_singleton, (hEdge0_mem he₀_edge).1] at this; omega
            have hu_B₁ : u ∈ B₁ := by
              simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and]
              refine (hBdryEdgeSpec {v, u}).mpr ⟨Finset.card_pair hvu_ne, e₀, he₀_b,
                a_star, ha_e0, ?_⟩
              simp only [Finset.image_insert, Finset.image_singleton, hτ_sing, hu_eq]
            exact ⟨u, hu_B₁, hu_eq⟩
        have h_bij2 : B₀.card = E₀_bdry.card := by
          refine Finset.card_bij (fun w _ => ({a_star, w} : Finset (Fin K.n)))
            (fun w hw => ?_)
            (fun w₁ hw₁ w₂ _ h_eq => ?_)
            (fun e₀ he₀ => ?_)
          · simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            exact Finset.mem_filter.mpr ⟨hw, by simp⟩
          · simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁
            have hc2 : ({a_star, w₁} : Finset (Fin K.n)).card = 2 :=
              (hEdge0_mem (Finset.mem_filter.mp hw₁).1).1
            have hw₁_ne : w₁ ≠ a_star := by
              rintro rfl; simp only [Finset.pair_eq_singleton, Finset.card_singleton] at hc2; omega
            have hw₁_in : w₁ ∈ ({a_star, w₂} : Finset (Fin K.n)) := by rw [← h_eq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_in
            rcases hw₁_in with rfl | rfl
            · exact absurd rfl hw₁_ne
            · rfl
          · rcases Finset.mem_filter.mp he₀ with ⟨he₀_b, ha_e0⟩
            have he₀_c2 : e₀.card = 2 := (hEdge0_mem (Finset.mem_filter.mp he₀_b).1).1
            have ha_sub : ({a_star} : Finset (Fin K.n)) ⊆ e₀ := Finset.singleton_subset_iff.mpr ha_e0
            have h_sd : (e₀ \ {a_star}).card = 1 := by
              have h1 := Finset.card_sdiff_add_card_eq_card ha_sub
              rw [Finset.card_singleton] at h1; omega
            obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h_sd
            have hw_mem : w ∈ e₀ \ {a_star} := by rw [hw_eq]; exact Finset.mem_singleton_self w
            rw [Finset.mem_sdiff, Finset.mem_singleton] at hw_mem
            have he₀_aw : ({a_star, w} : Finset (Fin K.n)) = e₀ := by
              symm
              refine Finset.eq_of_subset_of_card_le ?_
                (by rw [Finset.card_pair (Ne.symm hw_mem.2)]; omega)
              intro z hz
              by_cases hza : z = a_star
              · simp [hza]
              · have hzw : z ∈ e₀ \ {a_star} :=
                  Finset.mem_sdiff.mpr ⟨hz, fun h => hza (Finset.mem_singleton.mp h)⟩
                rw [hw_eq, Finset.mem_singleton] at hzw; simp [hzw]
            refine ⟨w, ?_, he₀_aw⟩
            simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and]
            rwa [he₀_aw]
        omega
      · 
        obtain ⟨a, b, hab, he₀_ab⟩ := Finset.card_eq_two.mp he₀_star_card
        have hB₁_pair : B₁ = {q_orig a, q_orig b} := by
          ext u
          simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hu
            obtain ⟨_, e₀, he₀_b, x, hx_e0, himg⟩ := (hBdryEdgeSpec {v, u}).mp hu
            simp only [Finset.image_insert, Finset.image_singleton, hτ_edge] at himg
            have he₀_c2 : e₀.card = 2 := (hEdge0_mem (Finset.mem_filter.mp he₀_b).1).1
            have he_in : e₀_star ∈ ({({x} : Finset (Fin K.n)), e₀} : Finset _) := by
              rw [← himg]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at he_in
            have he_eq : e₀_star = e₀ := by
              rcases he_in with h1 | h2
              · have := congrArg Finset.card h1; rw [Finset.card_singleton] at this; omega
              · exact h2
            have hx_in : ({x} : Finset (Fin K.n)) ∈ ({e₀_star, τ_of u} : Finset _) := by
              rw [himg]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
            have hu_sing : τ_of u = {x} := by
              rcases hx_in with h1 | h2
              · have := congrArg Finset.card h1; rw [Finset.card_singleton] at this; omega
              · exact h2.symm
            have hu_eq : u = q_orig x := h_eq_q_orig hu_sing
            rw [← he_eq, he₀_ab, Finset.mem_insert, Finset.mem_singleton] at hx_e0
            rcases hx_e0 with rfl | rfl
            · exact Or.inl hu_eq
            · exact Or.inr hu_eq
          · have h_mk : ∀ x ∈ e₀_star,
                ({v, q_orig x} : Finset (Fin K₁.n)) ∈ surf2BdryEdges K₁.n trisX₁ := by
              intro x hx
              have hvq_ne : v ≠ q_orig x := fun h => by
                have : (τ_of v).card = (τ_of (q_orig x)).card := by rw [h]
                rw [hτ_edge, hSing_q, Finset.card_singleton, he₀_star_card] at this; omega
              refine (hBdryEdgeSpec {v, q_orig x}).mpr ⟨Finset.card_pair hvq_ne, e₀_star,
                he₀_star, x, hx, ?_⟩
              simp only [Finset.image_insert, Finset.image_singleton, hτ_edge, hSing_q,
                Finset.pair_comm e₀_star {x}]
            rintro (rfl | rfl)
            · exact h_mk a (by rw [he₀_ab]; simp)
            · exact h_mk b (by rw [he₀_ab]; simp)
        rw [hB₁_pair]
        exact Finset.card_pair (fun h => hab (hq_inj h))
    
    set R_v : Fin K₁.n → Fin K₁.n → Prop := fun x y => ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s
    have hRv_symm : ∀ {x y : Fin K₁.n}, R_v x y → R_v y x :=
      fun ⟨s, hs, hx, hy⟩ => ⟨s, hs, hy, hx⟩
    have hRTG_symm : ∀ {x y : Fin K₁.n},
        Relation.ReflTransGen R_v x y → Relation.ReflTransGen R_v y x := by
      intro x y hxy
      induction hxy using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hstep _ ih => exact ih.tail (hRv_symm hstep)
    have hHubConn : (∃ u₀ ∈ lkVerts, ∀ u ∈ lkVerts, Relation.ReflTransGen R_v u₀ u) →
        IsSimpleGraphConn lkVerts lkEdges := by
      rintro ⟨u₀, hu₀, hconn⟩
      exact ⟨⟨u₀, hu₀⟩, fun x hx y hy => (hRTG_symm (hconn x hx)).trans (hconn y hy)⟩
    have hTriStep : ∀ {f₁ : Finset (Fin K₁.n)} {x y : Fin K₁.n},
        f₁ ∈ trisX₁ → v ∈ f₁ → x ∈ f₁ → y ∈ f₁ → x ≠ v → y ≠ v →
        x ∈ lkVerts ∧ y ∈ lkVerts ∧ Relation.ReflTransGen R_v x y := by
      intro f₁ x y hf₁ hvf hxf hyf hxv hyv
      have hs_mem : f₁ \ {v} ∈ lkEdges :=
        List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hf₁, decide_eq_true hvf⟩, rfl⟩
      have hxs : x ∈ f₁ \ {v} :=
        Finset.mem_sdiff.mpr ⟨hxf, fun h => hxv (Finset.mem_singleton.mp h)⟩
      have hys : y ∈ f₁ \ {v} :=
        Finset.mem_sdiff.mpr ⟨hyf, fun h => hyv (Finset.mem_singleton.mp h)⟩
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁ \ {v}, hs_mem, hxs⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁ \ {v}, hs_mem, hys⟩,
        Relation.ReflTransGen.single ⟨f₁ \ {v}, hs_mem, hxs, hys⟩⟩
    have hConn_1 : IsSimpleGraphConn lkVerts lkEdges := by
      apply hHubConn
      rcases (hVertSpec (τ_of v)).mp ⟨v, hv_X0, rfl⟩ with
        ⟨a, ha_X0, hτ_sing⟩ | hτ_edge | hτ_tri
      · 
        let lkEdges₀ := (trisX₀.filter (fun f => decide (a ∈ f))).map (fun f => f \ {a})
        let lkVerts₀ := Finset.univ.filter (fun w => ∃ s ∈ lkEdges₀, w ∈ s)
        let R₀ : Fin K.n → Fin K.n → Prop := fun x y => ∃ s ∈ lkEdges₀, x ∈ s ∧ y ∈ s
        obtain ⟨⟨b₀, hb₀⟩, hConn₀⟩ := (hLink_0 a ha_X0).1
        let mid_a : Fin K.n → Fin K₁.n := fun x =>
          if h : ({a, x} : Finset (Fin K.n)) ∈ surf2Edges K.n trisX₀ then
            Classical.choose ((hVertSpec {a, x}).mpr (Or.inr (Or.inl h)))
          else v
        have hmid_spec : ∀ {x : Fin K.n},
            ({a, x} : Finset (Fin K.n)) ∈ surf2Edges K.n trisX₀ →
            τ_of (mid_a x) = {a, x} ∧ mid_a x ∈ lkVerts := by
          intro x hx_edge
          have hτ_m : τ_of (mid_a x) = {a, x} := by
            simp only [mid_a, hx_edge, ↓reduceDIte]
            exact (Classical.choose_spec ((hVertSpec {a, x}).mpr (Or.inr (Or.inl hx_edge)))).2
          obtain ⟨hax_c2, _, f₀, hf₀, hax_sub⟩ := hEdge0_mem hx_edge
          have hax_ne : a ≠ x := by
            rintro rfl; simp only [Finset.pair_eq_singleton, Finset.card_singleton] at hax_c2; omega
          obtain ⟨c, hnd, h_axc⟩ := hCompleteEdge3 (hTris0_mem hf₀).1 hax_ne hax_sub
          obtain ⟨v_f, _, hv_f⟩ := (hVertSpec f₀).mpr (Or.inr (Or.inr hf₀))
          obtain ⟨htri, hvm_ne, hvvf_ne, _⟩ :=
            hFlagTri_mem hnd (h_axc.symm ▸ hf₀) hτ_sing hτ_m (h_axc.trans hv_f.symm).symm
          have hstep := hTriStep htri (by simp) (by simp) (by simp) hvm_ne.symm hvvf_ne.symm
          exact ⟨hτ_m, hstep.1⟩
        have hb₀_edge : ({a, b₀} : Finset (Fin K.n)) ∈ surf2Edges K.n trisX₀ :=
          (hLkV_iff K.n trisX₀ a b₀).mp (Finset.mem_filter.mp hb₀).2
        have hLift1 : ∀ x y : Fin K.n, R₀ x y →
            Relation.ReflTransGen R_v (mid_a x) (mid_a y) := by
          intro x y ⟨s, hs_mem, hxs, hys⟩
          obtain ⟨f₀, hf₀_filt, rfl⟩ := List.mem_map.mp hs_mem
          rcases List.mem_filter.mp hf₀_filt with ⟨hf₀, haf_dec⟩
          have haf : a ∈ f₀ := of_decide_eq_true haf_dec
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hxs hys
          by_cases hxy : x = y
          · rw [hxy]
          · have hnd_axy : [a, x, y].Nodup :=
              hNodup3.mpr ⟨Ne.symm hxs.2, Ne.symm hys.2, hxy⟩
            have hnd_ayx : [a, y, x].Nodup :=
              hNodup3.mpr ⟨Ne.symm hys.2, Ne.symm hxs.2, Ne.symm hxy⟩
            have h_axy_eq : ({a, x, y} : Finset (Fin K.n)) = f₀ := by
              refine Finset.eq_of_subset_of_card_le ?_
                (by rw [(hTris0_mem hf₀).1, (hFlag3_cards hnd_axy).2.1.2.2])
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact haf
              · exact hxs.1
              · exact hys.1
            have h_ayx_eq : ({a, y, x} : Finset (Fin K.n)) = f₀ :=
              (hPerm3 a x y).2.1.trans h_axy_eq
            have hax_edge : ({a, x} : Finset (Fin K.n)) ∈ surf2Edges K.n trisX₀ := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair (Ne.symm hxs.2),
                f₀, hf₀, ?_⟩
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> [exact haf; exact hxs.1]
            have hay_edge : ({a, y} : Finset (Fin K.n)) ∈ surf2Edges K.n trisX₀ := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair (Ne.symm hys.2),
                f₀, hf₀, ?_⟩
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> [exact haf; exact hys.1]
            obtain ⟨v_f, _, hv_f⟩ := (hVertSpec f₀).mpr (Or.inr (Or.inr hf₀))
            obtain ⟨htri1, h12_1, h13_1, _⟩ :=
              hFlagTri_mem hnd_axy (h_axy_eq.symm ▸ hf₀) hτ_sing
                (hmid_spec hax_edge).1 (hv_f.trans h_axy_eq.symm)
            obtain ⟨htri2, h12_2, h13_2, _⟩ :=
              hFlagTri_mem hnd_ayx (h_ayx_eq.symm ▸ hf₀) hτ_sing
                (hmid_spec hay_edge).1 (hv_f.trans h_ayx_eq.symm)
            have hw1 := (hTriStep htri1 (by simp) (by simp) (by simp) h12_1.symm h13_1.symm).2.2
            have hw2 := (hTriStep htri2 (by simp) (by simp) (by simp) h13_2.symm h12_2.symm).2.2
            exact hw1.trans hw2
        have hLiftWalk : ∀ {x y : Fin K.n},
            Relation.ReflTransGen R₀ x y →
            Relation.ReflTransGen R_v (mid_a x) (mid_a y) := by
          intro x y hxy
          induction hxy using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | head hstep _ ih => exact (hLift1 _ _ hstep).trans ih
        refine ⟨mid_a b₀, (hmid_spec hb₀_edge).2, fun u hu => ?_⟩
        rcases Finset.mem_filter.mp hu with ⟨_, s, hs_mem, hus⟩
        obtain ⟨f₁, hf₁_filt, rfl⟩ := List.mem_map.mp hs_mem
        rcases List.mem_filter.mp hf₁_filt with ⟨hf₁, hvf_dec⟩
        have hvf : v ∈ f₁ := of_decide_eq_true hvf_dec
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hus
        rcases hus with ⟨huf, huv_ne⟩
        obtain ⟨_, p₀, p₁, p₂, hnd, hf₀, hf₁_img⟩ := (hFlagTriSpec f₁).mp hf₁
        have hv_in : ({a} : Finset (Fin K.n)) ∈
            ({({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}} : Finset _) := by
          rw [← hτ_sing, ← hf₁_img]; exact Finset.mem_image_of_mem τ_of hvf
        have hp₀_eq : p₀ = a :=
          (Finset.singleton_injective (((hFlag3_cards hnd).2.2.2 hv_in).1 (Finset.card_singleton a))).symm
        rw [hp₀_eq] at hnd hf₀ hf₁_img
        have hp₁_edge : ({a, p₁} : Finset (Fin K.n)) ∈ surf2Edges K.n trisX₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hFlag3_cards hnd).2.1.2.1,
            {a, p₁, p₂}, hf₀, hSub23 a p₁ p₂⟩
        have hp₁_lk : p₁ ∈ lkVerts₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hLkV_iff K.n trisX₀ a p₁).mpr hp₁_edge⟩
        have hwalk_mid : Relation.ReflTransGen R_v (mid_a b₀) (mid_a p₁) :=
          hLiftWalk (hConn₀ b₀ hb₀ p₁ hp₁_lk)
        have hu_in : τ_of u ∈
            ({({a} : Finset (Fin K.n)), {a, p₁}, {a, p₁, p₂}} : Finset _) := by
          rw [← hf₁_img]; exact Finset.mem_image_of_mem τ_of huf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
        rcases hu_in with h1 | h2 | h3
        · exact absurd (hInj_τ (h1.trans hτ_sing.symm)) huv_ne
        · have hu_eq : u = mid_a p₁ := hInj_τ (h2.trans (hmid_spec hp₁_edge).1.symm)
          rwa [hu_eq]
        · obtain ⟨htri, h12, h13, _⟩ :=
            hFlagTri_mem hnd hf₀ hτ_sing (hmid_spec hp₁_edge).1 h3
          exact hwalk_mid.trans
            (hTriStep htri (by simp) (by simp) (by simp) h12.symm h13.symm).2.2
      · 
        obtain ⟨he₀_c2, _, f_star, hf_star, he₀_sub_star⟩ := hEdge0_mem hτ_edge
        obtain ⟨a, b, hab, hτ_ab⟩ := Finset.card_eq_two.mp he₀_c2
        obtain ⟨c_star, hnd_star, h_abc_star⟩ :=
          hCompleteEdge3 (hTris0_mem hf_star).1 hab (hτ_ab ▸ he₀_sub_star)
        have hnd_bac_star : [b, a, c_star].Nodup := by
          rcases (hFlag3_cards hnd_star).1 with ⟨_, hac, hbc⟩
          exact hNodup3.mpr ⟨hab.symm, hbc, hac⟩
        have h_bac_star : ({b, a, c_star} : Finset (Fin K.n)) = f_star :=
          (hPerm3 a b c_star).1.trans h_abc_star
        obtain ⟨v_fs, _, hv_fs⟩ := (hVertSpec f_star).mpr (Or.inr (Or.inr hf_star))
        obtain ⟨htri_a, hqa_v, _, hv_vfs⟩ :=
          hFlagTri_mem hnd_star (h_abc_star.symm ▸ hf_star)
            (hSing_q a) hτ_ab (hv_fs.trans h_abc_star.symm)
        obtain ⟨htri_b, hqb_v, _, _⟩ :=
          hFlagTri_mem hnd_bac_star (h_bac_star.symm ▸ hf_star)
            (hSing_q b) (hτ_ab.trans (Finset.pair_comm a b)) (hv_fs.trans h_bac_star.symm)
        have hs_a := hTriStep htri_a (by simp) (by simp) (by simp) hqa_v hv_vfs.symm
        have hs_b := hTriStep htri_b (by simp) (by simp) (by simp) hv_vfs.symm hqb_v
        have hwalk_ab : Relation.ReflTransGen R_v (q_orig a) (q_orig b) := hs_a.2.2.trans hs_b.2.2
        refine ⟨q_orig a, hs_a.1, fun u hu => ?_⟩
        rcases Finset.mem_filter.mp hu with ⟨_, s, hs_mem, hus⟩
        obtain ⟨f₁, hf₁_filt, rfl⟩ := List.mem_map.mp hs_mem
        rcases List.mem_filter.mp hf₁_filt with ⟨hf₁, hvf_dec⟩
        have hvf : v ∈ f₁ := of_decide_eq_true hvf_dec
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hus
        rcases hus with ⟨huf, huv_ne⟩
        obtain ⟨_, p₀, p₁, p₂, hnd, hf₀, hf₁_img⟩ := (hFlagTriSpec f₁).mp hf₁
        have hv_in : τ_of v ∈
            ({({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}} : Finset _) := by
          rw [← hf₁_img]; exact Finset.mem_image_of_mem τ_of hvf
        have hτ_p01 : τ_of v = {p₀, p₁} := ((hFlag3_cards hnd).2.2.2 hv_in).2.1 he₀_c2
        have hab_p01 : ({a, b} : Finset (Fin K.n)) = {p₀, p₁} := hτ_ab ▸ hτ_p01
        have hu_in : τ_of u ∈
            ({({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}} : Finset _) := by
          rw [← hf₁_img]; exact Finset.mem_image_of_mem τ_of huf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
        rcases hu_in with h1 | h2 | h3
        · have hu_eq : u = q_orig p₀ := h_eq_q_orig h1
          have hp₀_ab : p₀ ∈ ({a, b} : Finset (Fin K.n)) := by rw [hab_p01]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp₀_ab
          rcases hp₀_ab with rfl | rfl
          · rw [hu_eq]
          · rw [hu_eq]; exact hwalk_ab
        · exact absurd (hInj_τ (h2.trans hτ_p01.symm)) huv_ne
        · have hab_sub_f0 : ({a, b} : Finset (Fin K.n)) ⊆ {p₀, p₁, p₂} := by
            rw [hab_p01]; exact hSub23 p₀ p₁ p₂
          obtain ⟨c₀, hnd_c0, h_abc_c0⟩ := hCompleteEdge3 (hTris0_mem hf₀).1 hab hab_sub_f0
          obtain ⟨htri_u, hqa_v', _, hv_u⟩ :=
            hFlagTri_mem hnd_c0 (h_abc_c0.symm ▸ hf₀)
              (hSing_q a) hτ_ab (h3.trans h_abc_c0.symm)
          exact (hTriStep htri_u (by simp) (by simp) (by simp) hqa_v' hv_u.symm).2.2
      · 
        obtain ⟨a, b, c, hab, hac, hbc, hτ_abc⟩ := Finset.card_eq_three.mp (hTris0_mem hτ_tri).1
        have hnd_abc : [a, b, c].Nodup := hNodup3.mpr ⟨hab, hac, hbc⟩
        have hnd_bac : [b, a, c].Nodup := hNodup3.mpr ⟨hab.symm, hbc, hac⟩
        have hnd_bca : [b, c, a].Nodup := hNodup3.mpr ⟨hbc, hab.symm, hac.symm⟩
        have hnd_cba : [c, b, a].Nodup := hNodup3.mpr ⟨hbc.symm, hac.symm, hab.symm⟩
        have hnd_acb : [a, c, b].Nodup := hNodup3.mpr ⟨hac, hab, hbc.symm⟩
        have h_bac : ({b, a, c} : Finset (Fin K.n)) = τ_of v :=
          (hPerm3 a b c).1.trans hτ_abc.symm
        have h_bca : ({b, c, a} : Finset (Fin K.n)) = τ_of v :=
          (hPerm3 a b c).2.2.1.trans hτ_abc.symm
        have h_cba : ({c, b, a} : Finset (Fin K.n)) = τ_of v :=
          (hPerm3 a b c).2.2.2.trans hτ_abc.symm
        have h_acb : ({a, c, b} : Finset (Fin K.n)) = τ_of v :=
          (hPerm3 a b c).2.1.trans hτ_abc.symm
        have he_ab : ({a, b} : Finset (Fin K.n)) ∈ surf2Edges K.n trisX₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab, τ_of v, hτ_tri,
            by rw [hτ_abc]; exact hSub23 a b c⟩
        have he_bc : ({b, c} : Finset (Fin K.n)) ∈ surf2Edges K.n trisX₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hbc, τ_of v, hτ_tri,
            by rw [← h_bca]; exact hSub23 b c a⟩
        have he_ac : ({a, c} : Finset (Fin K.n)) ∈ surf2Edges K.n trisX₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hac, τ_of v, hτ_tri,
            by rw [← h_acb]; exact hSub23 a c b⟩
        obtain ⟨v_ab, _, hv_ab⟩ := (hVertSpec {a, b}).mpr (Or.inr (Or.inl he_ab))
        obtain ⟨v_bc, _, hv_bc⟩ := (hVertSpec {b, c}).mpr (Or.inr (Or.inl he_bc))
        obtain ⟨v_ac, _, hv_ac⟩ := (hVertSpec {a, c}).mpr (Or.inr (Or.inl he_ac))
        obtain ⟨ht1, _, h1_v, h2_v1⟩ :=
          hFlagTri_mem hnd_abc (hτ_abc ▸ hτ_tri) (hSing_q a) hv_ab hτ_abc
        obtain ⟨ht2, _, h1_v2, h2_v2⟩ :=
          hFlagTri_mem hnd_bac (h_bac.symm ▸ hτ_tri)
            (hSing_q b) (hv_ab.trans (Finset.pair_comm a b)) h_bac.symm
        obtain ⟨ht3, _, h1_v3, h2_v3⟩ :=
          hFlagTri_mem hnd_bca (h_bca.symm ▸ hτ_tri) (hSing_q b) hv_bc h_bca.symm
        obtain ⟨ht4, _, h1_v4, h2_v4⟩ :=
          hFlagTri_mem hnd_cba (h_cba.symm ▸ hτ_tri)
            (hSing_q c) (hv_bc.trans (Finset.pair_comm b c)) h_cba.symm
        obtain ⟨ht5, _, h1_v5, h2_v5⟩ :=
          hFlagTri_mem hnd_acb (h_acb.symm ▸ hτ_tri) (hSing_q a) hv_ac h_acb.symm
        have hs1 := hTriStep ht1 (by simp) (by simp) (by simp) h1_v h2_v1
        have hs2 := hTriStep ht2 (by simp) (by simp) (by simp) h2_v2 h1_v2
        have hs3 := hTriStep ht3 (by simp) (by simp) (by simp) h1_v3 h2_v3
        have hs4 := hTriStep ht4 (by simp) (by simp) (by simp) h2_v4 h1_v4
        have hs5 := hTriStep ht5 (by simp) (by simp) (by simp) h1_v5 h2_v5
        have hw_ab : Relation.ReflTransGen R_v (q_orig a) v_ab := hs1.2.2
        have hw_b : Relation.ReflTransGen R_v (q_orig a) (q_orig b) := hw_ab.trans hs2.2.2
        have hw_bc : Relation.ReflTransGen R_v (q_orig a) v_bc := hw_b.trans hs3.2.2
        have hw_c : Relation.ReflTransGen R_v (q_orig a) (q_orig c) := hw_bc.trans hs4.2.2
        have hw_ac : Relation.ReflTransGen R_v (q_orig a) v_ac := hs5.2.2
        refine ⟨q_orig a, hs1.1, fun u hu => ?_⟩
        rcases Finset.mem_filter.mp hu with ⟨_, s, hs_mem, hus⟩
        obtain ⟨f₁, hf₁_filt, rfl⟩ := List.mem_map.mp hs_mem
        rcases List.mem_filter.mp hf₁_filt with ⟨hf₁, hvf_dec⟩
        have hvf : v ∈ f₁ := of_decide_eq_true hvf_dec
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hus
        rcases hus with ⟨huf, huv_ne⟩
        obtain ⟨_, p₀, p₁, p₂, hnd, _, hf₁_img⟩ := (hFlagTriSpec f₁).mp hf₁
        have hv_in : τ_of v ∈
            ({({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}} : Finset _) := by
          rw [← hf₁_img]; exact Finset.mem_image_of_mem τ_of hvf
        have hτ_p012 : τ_of v = {p₀, p₁, p₂} :=
          ((hFlag3_cards hnd).2.2.2 hv_in).2.2 (hTris0_mem hτ_tri).1
        have habc_p012 : ({a, b, c} : Finset (Fin K.n)) = {p₀, p₁, p₂} := hτ_abc ▸ hτ_p012
        have hu_in : τ_of u ∈
            ({({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}} : Finset _) := by
          rw [← hf₁_img]; exact Finset.mem_image_of_mem τ_of huf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
        rcases hu_in with h1 | h2 | h3
        · have hu_eq : u = q_orig p₀ := h_eq_q_orig h1
          have hp₀_abc : p₀ ∈ ({a, b, c} : Finset (Fin K.n)) := by rw [habc_p012]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp₀_abc
          rcases hp₀_abc with rfl | rfl | rfl
          · rw [hu_eq]
          · rw [hu_eq]; exact hw_b
          · rw [hu_eq]; exact hw_c
        · have hp01_sub : ({p₀, p₁} : Finset (Fin K.n)) ⊆ {a, b, c} := by
            rw [habc_p012]; exact hSub23 p₀ p₁ p₂
          have hp01_c2 : ({p₀, p₁} : Finset (Fin K.n)).card = 2 := (hFlag3_cards hnd).2.1.2.1
          have h_sd : (({a, b, c} : Finset (Fin K.n)) \ {p₀, p₁}).card = 1 := by
            have h_add := Finset.card_sdiff_add_card_eq_card hp01_sub
            have h_c3 := (hFlag3_cards hnd_abc).2.1.2.2
            omega
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h_sd
          have hx_mem : x ∈ ({a, b, c} : Finset (Fin K.n)) \ {p₀, p₁} := by
            rw [hx_eq]; exact Finset.mem_singleton_self x
          rw [Finset.mem_sdiff] at hx_mem
          rcases hx_mem with ⟨hx_in, hx_not⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
          rcases hx_in with hxa | hxb | hxc
          · subst x
            have h_eq_bc : ({p₀, p₁} : Finset (Fin K.n)) = {b, c} := by
              refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hbc, hp01_c2])
              intro z hz
              have hz3 := hp01_sub hz
              have hza : z ≠ a := fun h => hx_not (h ▸ hz)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz3 ⊢
              rcases hz3 with rfl | rfl | rfl
              · exact absurd rfl hza
              · exact Or.inl rfl
              · exact Or.inr rfl
            have hu_eq : u = v_bc := hInj_τ (h2.trans (h_eq_bc.trans hv_bc.symm))
            rwa [hu_eq]
          · subst x
            have h_eq_ac : ({p₀, p₁} : Finset (Fin K.n)) = {a, c} := by
              refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hac, hp01_c2])
              intro z hz
              have hz3 := hp01_sub hz
              have hzb : z ≠ b := fun h => hx_not (h ▸ hz)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz3 ⊢
              rcases hz3 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd rfl hzb
              · exact Or.inr rfl
            have hu_eq : u = v_ac := hInj_τ (h2.trans (h_eq_ac.trans hv_ac.symm))
            rwa [hu_eq]
          · subst x
            have h_eq_ab : ({p₀, p₁} : Finset (Fin K.n)) = {a, b} := by
              refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hab, hp01_c2])
              intro z hz
              have hz3 := hp01_sub hz
              have hzc : z ≠ c := fun h => hx_not (h ▸ hz)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz3 ⊢
              rcases hz3 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd rfl hzc
            have hu_eq : u = v_ab := hInj_τ (h2.trans (h_eq_ab.trans hv_ab.symm))
            rwa [hu_eq]
        · exact absurd (hInj_τ (h3.trans hτ_p012.symm)) huv_ne
    exact ⟨hConn_1, fun hb => ⟨hBdryDeg1Card hb, hDeg12⟩, hIntDeg2⟩
  exact ⟨hBdryEdgePush, hBdryVert_1, hBdryEdge_1, ⟨hEdgeMult_1, hLink_1⟩⟩


theorem cut2e_sd1_comps_bij_and_measure_eq : ∀ (K K₁ : ZHCombMan3)
    (X₀ : Finset (Fin K.n))
    (τ_of : Fin K₁.n → Finset (Fin K.n))
    (q_orig : Fin K.n → Fin K₁.n),
    let X₀_1 : Finset (Fin K₁.n) := Finset.univ.filter (fun v : Fin K₁.n => τ_of v ⊆ X₀)
    let trisX₀ := fc1SurfTris K X₀
    let trisX₁ := fc1SurfTris K₁ X₀_1
    surf2Verts K.n trisX₀ = X₀ →
    Function.Injective τ_of →
    (∀ z : Fin K.n, τ_of (q_orig z) = {z}) →
    (∀ s : Finset (Fin K.n),
      (∃ v ∈ X₀_1, τ_of v = s) ↔
        ((∃ u ∈ X₀, s = {u}) ∨ s ∈ surf2Edges K.n trisX₀ ∨ s ∈ trisX₀)) →
    (∀ f₁ : Finset (Fin K₁.n),
      f₁ ∈ trisX₁ ↔
        (f₁.card = 3 ∧
         ∃ q₀ q₁ q₂ : Fin K.n,
           [q₀, q₁, q₂].Nodup ∧
           ({q₀, q₁, q₂} : Finset (Fin K.n)) ∈ trisX₀ ∧
           f₁.image τ_of = {({q₀} : Finset (Fin K.n)), {q₀, q₁}, {q₀, q₁, q₂}})) →
    cut2CompMeasure K₁ X₀_1 = cut2CompMeasure K X₀ :=
by
  intro K K₁ X₀ τ_of q_orig X₀_1 trisX₀ trisX₁ hSurfVerts₀ hInj_τ hSing_q hVertSpec hFlagTriSpec

  
  have hCard3_mk : ∀ {β : Type} [DecidableEq β] {a b c : β},
      a ≠ b → a ≠ c → b ≠ c → ({a, b, c} : Finset β).card = 3 := by
    intro β _ a b c hab hac hbc
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]),
        Finset.card_singleton]

  have hDecomp3 : ∀ {f₀ : Finset (Fin K.n)} {q₀ q₁ : Fin K.n},
      f₀.card = 3 → (q₀, q₁) ∈ f₀.offDiag →
      ∃ q₂ : Fin K.n, [q₀, q₁, q₂].Nodup ∧ ({q₀, q₁, q₂} : Finset (Fin K.n)) = f₀ := by
    intro f₀ q₀ q₁ hf₀ hp
    rcases Finset.mem_offDiag.mp hp with ⟨hq₀, hq₁, h01⟩
    have hc1 : (f₀.erase q₀).card = 2 := by
      rw [Finset.card_erase_of_mem hq₀, hf₀]
    have hq₁_er : q₁ ∈ f₀.erase q₀ := Finset.mem_erase.mpr ⟨h01.symm, hq₁⟩
    have hc2 : ((f₀.erase q₀).erase q₁).card = 1 := by
      rw [Finset.card_erase_of_mem hq₁_er, hc1]
    obtain ⟨q₂, hq₂_eq⟩ := Finset.card_eq_one.mp hc2
    have hq₂_mem : q₂ ∈ (f₀.erase q₀).erase q₁ := by rw [hq₂_eq]; exact Finset.mem_singleton_self q₂
    rcases Finset.mem_erase.mp hq₂_mem with ⟨h21, hq₂_er0⟩
    rcases Finset.mem_erase.mp hq₂_er0 with ⟨h20, _⟩
    refine ⟨q₂, ?_, ?_⟩
    · simp [List.nodup_cons, h01, h20.symm, h21.symm]
    · rw [← hq₂_eq, Finset.insert_erase hq₁_er, Finset.insert_erase hq₀]

  have hFlagPin : ∀ {f₀ : Finset (Fin K.n)} {q₀ q₁ : Fin K.n} {s : Finset (Fin K.n)},
      f₀.card = 3 → (q₀, q₁) ∈ f₀.offDiag →
      s ∈ ({({q₀} : Finset (Fin K.n)), {q₀, q₁}, f₀} : Finset (Finset (Fin K.n))) →
      (s.card = 1 → s = {q₀}) ∧ (s.card = 2 → s = {q₀, q₁}) ∧ (s.card = 3 → s = f₀) := by
    intro f₀ q₀ q₁ s hf₀ hp hs
    rcases Finset.mem_offDiag.mp hp with ⟨_, _, h01⟩
    have hc_pair : ({q₀, q₁} : Finset (Fin K.n)).card = 2 := Finset.card_pair h01
    have hc_sing : ({q₀} : Finset (Fin K.n)).card = 1 := Finset.card_singleton q₀
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
    · rcases hs with rfl | rfl | rfl
      · rfl
      · omega
      · omega
    · rcases hs with rfl | rfl | rfl
      · omega
      · rfl
      · omega
    · rcases hs with rfl | rfl | rfl
      · omega
      · omega
      · rfl

  have hFlagUniq : ∀ {f₀ g₀ : Finset (Fin K.n)} {q₀ q₁ r₀ r₁ : Fin K.n},
      f₀.card = 3 → (q₀, q₁) ∈ f₀.offDiag →
      g₀.card = 3 → (r₀, r₁) ∈ g₀.offDiag →
      ({({q₀} : Finset (Fin K.n)), {q₀, q₁}, f₀} : Finset (Finset (Fin K.n))) =
        {({r₀} : Finset (Fin K.n)), {r₀, r₁}, g₀} →
      f₀ = g₀ ∧ q₀ = r₀ ∧ q₁ = r₁ := by
    intro f₀ g₀ q₀ q₁ r₀ r₁ hf₀ hp hg₀ hr hEq
    have hf_mem : f₀ ∈ ({({r₀} : Finset (Fin K.n)), {r₀, r₁}, g₀} : Finset (Finset (Fin K.n))) := by
      rw [← hEq]; simp
    have hf_eq : f₀ = g₀ := (hFlagPin hg₀ hr hf_mem).2.2 hf₀
    have h0_mem : ({q₀} : Finset (Fin K.n)) ∈
        ({({r₀} : Finset (Fin K.n)), {r₀, r₁}, g₀} : Finset (Finset (Fin K.n))) := by
      rw [← hEq]; simp
    have h0_eq_set : ({q₀} : Finset (Fin K.n)) = {r₀} :=
      (hFlagPin hg₀ hr h0_mem).1 (Finset.card_singleton q₀)
    have h0_eq : q₀ = r₀ := Finset.singleton_injective h0_eq_set
    have h1_mem : ({q₀, q₁} : Finset (Fin K.n)) ∈
        ({({r₀} : Finset (Fin K.n)), {r₀, r₁}, g₀} : Finset (Finset (Fin K.n))) := by
      rw [← hEq]; simp
    rcases Finset.mem_offDiag.mp hp with ⟨_, _, h01⟩
    have h1_eq_set : ({q₀, q₁} : Finset (Fin K.n)) = {r₀, r₁} :=
      (hFlagPin hg₀ hr h1_mem).2.1 (Finset.card_pair h01)
    rw [h0_eq] at h1_eq_set h01
    have hq₁_in : q₁ ∈ ({r₀, r₁} : Finset (Fin K.n)) := by
      rw [← h1_eq_set]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq₁_in
    rcases hq₁_in with rfl | h1_eq
    · exact absurd rfl h01
    · exact ⟨hf_eq, h0_eq, h1_eq⟩

  have hSub2Of3 : ∀ {β : Type} [DecidableEq β] {x y z : β} {P : Finset β},
      P ⊆ ({x, y, z} : Finset β) → P.card = 2 →
      P = {x, y} ∨ P = {x, z} ∨ P = {y, z} := by
    intro β _ x y z P hSub hCard
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hCard
    have ha : a ∈ ({x, y, z} : Finset β) := hSub (by simp)
    have hb : b ∈ ({x, y, z} : Finset β) := hSub (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Finset.pair_comm _ _)
    · exact absurd rfl hab
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (Finset.pair_comm _ _))
    · exact Or.inr (Or.inr (Finset.pair_comm _ _))
    · exact absurd rfl hab

  have hPairInj : ∀ {s₁ s₂ t₁ t₂ : Finset (Fin K.n)},
      s₁.card < s₂.card → t₁.card < t₂.card →
      ({s₁, s₂} : Finset (Finset (Fin K.n))) = {t₁, t₂} →
      s₁ = t₁ ∧ s₂ = t₂ := by
    intro s₁ s₂ t₁ t₂ hs ht hEq
    have hs₁ : s₁ ∈ ({t₁, t₂} : Finset (Finset (Fin K.n))) := by rw [← hEq]; simp
    have hs₂ : s₂ ∈ ({t₁, t₂} : Finset (Finset (Fin K.n))) := by rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · omega
    · exact ⟨rfl, rfl⟩
    · omega
    · omega

  
  have hSurfTrisProps : ∀ (M : ZHCombMan3) (X : Finset (Fin M.n)),
      (fc1SurfTris M X).Nodup ∧ ∀ f ∈ fc1SurfTris M X, f ⊆ X ∧ f.card = 3 := by
    intro M X
    refine ⟨(Finset.nodup_toList _).filter _, fun f hf => ?_⟩
    unfold fc1SurfTris at hf
    rcases List.mem_filter.mp hf with ⟨hf_pow, _⟩
    exact Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow)

  obtain ⟨hNod_X₀, hSub_X₀⟩ := hSurfTrisProps K X₀
  obtain ⟨hNod_X₁, hSub_X₁⟩ := hSurfTrisProps K₁ X₀_1

  have hAdjSymm : ∀ {n : ℕ} {L : List (Finset (Fin n))} {a b : Fin n},
      Relation.ReflTransGen (fc1SurfAdj L) a b →
      Relation.ReflTransGen (fc1SurfAdj L) b a := by
    intro n L a b h
    refine Relation.ReflTransGen.head_induction_on h Relation.ReflTransGen.refl ?_
    intro x y hxy _ ih
    rcases hxy with ⟨f, hf, hx, hy⟩
    exact ih.tail ⟨f, hf, hy, hx⟩

  let Adj₀ := fc1SurfAdj trisX₀
  let Adj₁ := fc1SurfAdj trisX₁

  have hQOrig_mem : ∀ u ∈ X₀, q_orig u ∈ X₀_1 := by
    intro u hu
    simp only [X₀_1, Finset.mem_filter, Finset.mem_univ, true_and, hSing_q u,
      Finset.singleton_subset_iff]
    exact hu

  have hFlagX₁ : ∀ {f₀ : Finset (Fin K.n)} {q₀ q₁ : Fin K.n},
      f₀ ∈ trisX₀ → (q₀, q₁) ∈ f₀.offDiag →
      ∃ v₁ v₂ : Fin K₁.n,
        v₁ ∈ X₀_1 ∧ v₂ ∈ X₀_1 ∧
        τ_of v₁ = {q₀, q₁} ∧ τ_of v₂ = f₀ ∧
        ({q_orig q₀, v₁, v₂} : Finset (Fin K₁.n)) ∈ trisX₁ := by
    intro f₀ q₀ q₁ hf₀ hp
    obtain ⟨hf₀_sub, hf₀_card⟩ := hSub_X₀ f₀ hf₀
    obtain ⟨q₂, hNodup_q, hEq_f₀⟩ := hDecomp3 hf₀_card hp
    rcases Finset.mem_offDiag.mp hp with ⟨hq₀_f, hq₁_f, h01⟩
    have hEdge_mem : ({q₀, q₁} : Finset (Fin K.n)) ∈ surf2Edges K.n trisX₀ := by
      unfold surf2Edges
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Finset.card_pair h01, f₀, hf₀,
        Finset.insert_subset_iff.mpr ⟨hq₀_f, Finset.singleton_subset_iff.mpr hq₁_f⟩⟩
    obtain ⟨v₁, hv₁, hτ₁⟩ := (hVertSpec {q₀, q₁}).mpr (Or.inr (Or.inl hEdge_mem))
    obtain ⟨v₂, hv₂, hτ₂⟩ := (hVertSpec f₀).mpr (Or.inr (Or.inr hf₀))
    have hc0 : (τ_of (q_orig q₀)).card = 1 := by rw [hSing_q q₀, Finset.card_singleton]
    have hc1 : (τ_of v₁).card = 2 := by rw [hτ₁]; exact Finset.card_pair h01
    have hc2 : (τ_of v₂).card = 3 := by rw [hτ₂]; exact hf₀_card
    have hne01 : q_orig q₀ ≠ v₁ := fun h => by rw [h] at hc0; omega
    have hne02 : q_orig q₀ ≠ v₂ := fun h => by rw [h] at hc0; omega
    have hne12 : v₁ ≠ v₂ := fun h => by rw [h] at hc1; omega
    have hf₁_mem : ({q_orig q₀, v₁, v₂} : Finset (Fin K₁.n)) ∈ trisX₁ := by
      rw [hFlagTriSpec]
      refine ⟨hCard3_mk hne01 hne02 hne12, q₀, q₁, q₂, hNodup_q, ?_, ?_⟩
      · rwa [hEq_f₀]
      · simp only [Finset.image_insert, Finset.image_singleton, hSing_q q₀, hτ₁, hτ₂, hEq_f₀]
    exact ⟨v₁, v₂, hv₁, hv₂, hτ₁, hτ₂, hf₁_mem⟩

  have hSuppAndReach : ∀ v ∈ X₀_1,
      (τ_of v).Nonempty ∧
      (∃ f₀ ∈ trisX₀, τ_of v ⊆ f₀) ∧
      (∀ u ∈ τ_of v, Relation.ReflTransGen Adj₁ v (q_orig u)) := by
    intro v hv
    have hSpec := (hVertSpec (τ_of v)).mp ⟨v, hv, rfl⟩
    rcases hSpec with ⟨u₀, hu₀_X₀, hτ_sing⟩ | hEdge | hTri₀
    · have hu₀_sv : u₀ ∈ surf2Verts K.n trisX₀ := by rwa [hSurfVerts₀]
      rcases (Finset.mem_filter.mp hu₀_sv).2 with ⟨f₀, hf₀, hu₀_f⟩
      refine ⟨⟨u₀, by rw [hτ_sing]; simp⟩,
        ⟨f₀, hf₀, by rw [hτ_sing, Finset.singleton_subset_iff]; exact hu₀_f⟩, ?_⟩
      intro u hu
      rw [hτ_sing, Finset.mem_singleton] at hu
      subst hu
      have hv_eq : v = q_orig u := hInj_τ (by rw [hτ_sing, hSing_q u])
      exact hv_eq ▸ Relation.ReflTransGen.refl
    · rcases (Finset.mem_filter.mp hEdge).2 with ⟨hc2, f₀, hf₀, hSub_f⟩
      refine ⟨Finset.card_pos.mp (by omega), ⟨f₀, hf₀, hSub_f⟩, ?_⟩
      intro u hu
      have hc_er : ((τ_of v).erase u).card = 1 := by
        rw [Finset.card_erase_of_mem hu, hc2]
      obtain ⟨q₁, hq₁_eq⟩ := Finset.card_eq_one.mp hc_er
      have hq₁_er : q₁ ∈ (τ_of v).erase u := by rw [hq₁_eq]; exact Finset.mem_singleton_self q₁
      rcases Finset.mem_erase.mp hq₁_er with ⟨h10, hq₁_τ⟩
      have hPair_eq : ({u, q₁} : Finset (Fin K.n)) = τ_of v := by
        rw [← hq₁_eq, Finset.insert_erase hu]
      have hp : (u, q₁) ∈ f₀.offDiag :=
        Finset.mem_offDiag.mpr ⟨hSub_f hu, hSub_f hq₁_τ, h10.symm⟩
      obtain ⟨v₁, v₂, _, _, hτ₁, _, hf₁_mem⟩ := hFlagX₁ hf₀ hp
      have hv_eq : v = v₁ := hInj_τ (by rw [hτ₁, hPair_eq])
      refine Relation.ReflTransGen.single ⟨{q_orig u, v₁, v₂}, hf₁_mem, ?_, by simp⟩
      rw [hv_eq]; simp
    · obtain ⟨_, hc3⟩ := hSub_X₀ (τ_of v) hTri₀
      refine ⟨Finset.card_pos.mp (by omega), ⟨τ_of v, hTri₀, Finset.Subset.rfl⟩, ?_⟩
      intro u hu
      have hc_er : ((τ_of v).erase u).card = 2 := by
        rw [Finset.card_erase_of_mem hu, hc3]
      obtain ⟨q₁, hq₁_er⟩ := Finset.card_pos.mp (show 0 < ((τ_of v).erase u).card by omega)
      rcases Finset.mem_erase.mp hq₁_er with ⟨h10, hq₁_τ⟩
      have hp : (u, q₁) ∈ (τ_of v).offDiag :=
        Finset.mem_offDiag.mpr ⟨hu, hq₁_τ, h10.symm⟩
      obtain ⟨v₁, v₂, _, _, _, hτ₂, hf₁_mem⟩ := hFlagX₁ hTri₀ hp
      have hv_eq : v = v₂ := hInj_τ hτ₂.symm
      refine Relation.ReflTransGen.single ⟨{q_orig u, v₁, v₂}, hf₁_mem, ?_, by simp⟩
      rw [hv_eq]; simp

  have hWalkLiftSing : ∀ {a b : Fin K.n},
      Relation.ReflTransGen Adj₀ a b →
      Relation.ReflTransGen Adj₁ (q_orig a) (q_orig b) := by
    intro a b h
    refine Relation.ReflTransGen.head_induction_on h Relation.ReflTransGen.refl ?_
    intro x y hxy _ ih
    rcases hxy with ⟨f₀, hf₀, hx, hy⟩
    obtain ⟨v_f, hv_f, hτ_vf⟩ := (hVertSpec f₀).mpr (Or.inr (Or.inr hf₀))
    have h1 : Relation.ReflTransGen Adj₁ (q_orig x) v_f :=
      hAdjSymm ((hSuppAndReach v_f hv_f).2.2 x (by rwa [hτ_vf]))
    have h2 : Relation.ReflTransGen Adj₁ v_f (q_orig y) :=
      (hSuppAndReach v_f hv_f).2.2 y (by rwa [hτ_vf])
    exact (h1.trans h2).trans ih

  have hStepPush : ∀ {w₁ w₂ : Fin K₁.n},
      Adj₁ w₁ w₂ →
      w₁ ∈ X₀_1 ∧ w₂ ∈ X₀_1 ∧ ∀ a ∈ τ_of w₁, ∀ b ∈ τ_of w₂, Adj₀ a b := by
    intro w₁ w₂ ⟨f₁, hf₁, hw₁, hw₂⟩
    obtain ⟨hf₁_sub, _⟩ := hSub_X₁ f₁ hf₁
    obtain ⟨_, q₀, q₁, q₂, _, hf₀, hImg⟩ := (hFlagTriSpec f₁).mp hf₁
    let f₀ : Finset (Fin K.n) := {q₀, q₁, q₂}
    have hSub_f₀ : ∀ w ∈ f₁, τ_of w ⊆ f₀ := by
      intro w hw x hx
      have hMem : τ_of w ∈ ({({q₀} : Finset (Fin K.n)), {q₀, q₁}, f₀} :
          Finset (Finset (Fin K.n))) := by
        rw [← hImg]
        exact Finset.mem_image_of_mem τ_of hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
      rcases hMem with hEq | hEq | hEq
      · rw [hEq, Finset.mem_singleton] at hx; subst hx; simp [f₀]
      · rw [hEq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [f₀]
      · rwa [hEq] at hx
    exact ⟨hf₁_sub hw₁, hf₁_sub hw₂,
      fun a ha b hb => ⟨f₀, hf₀, hSub_f₀ w₁ hw₁ ha, hSub_f₀ w₂ hw₂ hb⟩⟩

  have hWalkPush : ∀ {v₁ v₂ : Fin K₁.n},
      Relation.ReflTransGen Adj₁ v₁ v₂ →
      v₁ ∈ X₀_1 →
      ∀ u₁ ∈ τ_of v₁, ∀ u₂ ∈ τ_of v₂, Relation.ReflTransGen Adj₀ u₁ u₂ := by
    intro v₁ v₂ h
    refine Relation.ReflTransGen.head_induction_on h ?_ ?_
    · intro hv₁ u₁ hu₁ u₂ hu₂
      obtain ⟨f₀, hf₀, hSub⟩ := (hSuppAndReach v₂ hv₁).2.1
      exact Relation.ReflTransGen.single ⟨f₀, hf₀, hSub hu₁, hSub hu₂⟩
    · intro x y hxy _ ih _hx u₁ hu₁ u₂ hu₂
      obtain ⟨_, hy_X₁, hAdj_xy⟩ := hStepPush hxy
      obtain ⟨u_mid, hu_mid⟩ := (hSuppAndReach y hy_X₁).1
      exact (Relation.ReflTransGen.single (hAdj_xy u₁ hu₁ u_mid hu_mid)).trans
        (ih hy_X₁ u_mid hu_mid u₂ hu₂)

  have hWalkEq : ∀ {v₁ v₂ : Fin K₁.n} {u₁ u₂ : Fin K.n},
      v₁ ∈ X₀_1 → v₂ ∈ X₀_1 → u₁ ∈ τ_of v₁ → u₂ ∈ τ_of v₂ →
      (Relation.ReflTransGen Adj₁ v₁ v₂ ↔ Relation.ReflTransGen Adj₀ u₁ u₂) := by
    intro v₁ v₂ u₁ u₂ hv₁ hv₂ hu₁ hu₂
    refine ⟨fun h => hWalkPush h hv₁ u₁ hu₁ u₂ hu₂, fun h => ?_⟩
    have h1 := (hSuppAndReach v₁ hv₁).2.2 u₁ hu₁
    have h2 := hWalkLiftSing h
    have h3 := hAdjSymm ((hSuppAndReach v₂ hv₂).2.2 u₂ hu₂)
    exact (h1.trans h2).trans h3

  have hMemCompVerts : ∀ (M : ZHCombMan3) (X : Finset (Fin M.n)) (v u : Fin M.n),
      u ∈ fc1CompVerts M X v ↔
        u ∈ X ∧ Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris M X)) v u := by
    intro M X v u
    unfold fc1CompVerts
    exact @Finset.mem_filter _ _ (Classical.decPred _) X u

  let Φ_comp : Finset (Fin K.n) → Finset (Fin K₁.n) :=
    fun C₀ => X₀_1.filter (fun v : Fin K₁.n => τ_of v ⊆ C₀)
  let Ψ_comp : Finset (Fin K₁.n) → Finset (Fin K.n) :=
    fun C₁ => X₀.filter (fun u : Fin K.n => q_orig u ∈ C₁)

  have hCompEq : ∀ u₀ ∈ X₀,
      fc1CompVerts K₁ X₀_1 (q_orig u₀) = Φ_comp (fc1CompVerts K X₀ u₀) := by
    intro u₀ hu₀
    have hq₀ : q_orig u₀ ∈ X₀_1 := hQOrig_mem u₀ hu₀
    have hu₀_τ : u₀ ∈ τ_of (q_orig u₀) := by rw [hSing_q u₀]; simp
    ext v
    simp only [Φ_comp, hMemCompVerts, Finset.mem_filter]
    constructor
    · rintro ⟨hv, hReach⟩
      refine ⟨hv, fun x hx => ?_⟩
      rw [hMemCompVerts]
      have hx_X₀ : x ∈ X₀ := (Finset.mem_filter.mp hv).2 hx
      exact ⟨hx_X₀, (hWalkEq hq₀ hv hu₀_τ hx).mp hReach⟩
    · rintro ⟨hv, hSub⟩
      refine ⟨hv, ?_⟩
      obtain ⟨x, hx⟩ := (hSuppAndReach v hv).1
      have hReach₀ : Relation.ReflTransGen Adj₀ u₀ x := ((hMemCompVerts K X₀ u₀ x).mp (hSub hx)).2
      exact (hWalkEq hq₀ hv hu₀_τ hx).mpr hReach₀

  have hLeftInv : ∀ C₀ ∈ fc1SurfComps K X₀, Ψ_comp (Φ_comp C₀) = C₀ := by
    intro C₀ hC₀
    rcases Finset.mem_image.mp hC₀ with ⟨u₀, _, rfl⟩
    ext u
    simp only [Ψ_comp, Φ_comp, Finset.mem_filter, hSing_q u, Finset.singleton_subset_iff]
    constructor
    · rintro ⟨_, _, hu_C₀⟩
      exact hu_C₀
    · intro hu_C₀
      have hu_X₀ : u ∈ X₀ := ((hMemCompVerts K X₀ u₀ u).mp hu_C₀).1
      exact ⟨hu_X₀, hQOrig_mem u hu_X₀, hu_C₀⟩

  have hFwdMem : ∀ C₀ ∈ fc1SurfComps K X₀, Φ_comp C₀ ∈ fc1SurfComps K₁ X₀_1 := by
    intro C₀ hC₀
    rcases Finset.mem_image.mp hC₀ with ⟨u₀, hu₀, rfl⟩
    unfold fc1SurfComps
    rw [← hCompEq u₀ hu₀]
    exact Finset.mem_image_of_mem _ (hQOrig_mem u₀ hu₀)

  have hBwdAndRightInv : ∀ C₁ ∈ fc1SurfComps K₁ X₀_1,
      Ψ_comp C₁ ∈ fc1SurfComps K X₀ ∧ Φ_comp (Ψ_comp C₁) = C₁ := by
    intro C₁ hC₁
    rcases Finset.mem_image.mp hC₁ with ⟨v₀, hv₀, rfl⟩
    obtain ⟨u₀, hu₀_τ⟩ := (hSuppAndReach v₀ hv₀).1
    have hu₀_X₀ : u₀ ∈ X₀ := (Finset.mem_filter.mp hv₀).2 hu₀_τ
    have hReach_v₀ : Relation.ReflTransGen Adj₁ v₀ (q_orig u₀) :=
      (hSuppAndReach v₀ hv₀).2.2 u₀ hu₀_τ
    have hEq_C₁ : fc1CompVerts K₁ X₀_1 v₀ = fc1CompVerts K₁ X₀_1 (q_orig u₀) := by
      ext v
      simp only [hMemCompVerts]
      exact ⟨fun ⟨hv, h⟩ => ⟨hv, (hAdjSymm hReach_v₀).trans h⟩,
             fun ⟨hv, h⟩ => ⟨hv, hReach_v₀.trans h⟩⟩
    let C₀ := fc1CompVerts K X₀ u₀
    have hC₀_mem : C₀ ∈ fc1SurfComps K X₀ := Finset.mem_image_of_mem _ hu₀_X₀
    have hC₁_phi : fc1CompVerts K₁ X₀_1 v₀ = Φ_comp C₀ := by
      rw [hEq_C₁, hCompEq u₀ hu₀_X₀]
    rw [hC₁_phi, hLeftInv C₀ hC₀_mem]
    exact ⟨hC₀_mem, rfl⟩

  
  have hWeightEq : ∀ C₀ ∈ fc1SurfComps K X₀,
      cut2CompWeight K X₀ C₀ = cut2CompWeight K₁ X₀_1 (Φ_comp C₀) := by
    intro C₀ hC₀
    rcases Finset.mem_image.mp hC₀ with ⟨u₀, _hu₀_X₀, hC₀_def⟩
    have hC₀_sub_X₀ : C₀ ⊆ X₀ := by
      intro x hx
      rw [← hC₀_def, hMemCompVerts] at hx
      exact hx.1
    have hTriClose : ∀ f₀ ∈ trisX₀, (∃ x ∈ f₀, x ∈ C₀) → f₀ ⊆ C₀ := by
      intro f₀ hf₀ ⟨x, hx_f, hx_C⟩ y hy_f
      rw [← hC₀_def, hMemCompVerts] at hx_C ⊢
      have hy_X₀ : y ∈ X₀ := (hSub_X₀ f₀ hf₀).1 hy_f
      exact ⟨hy_X₀, hx_C.2.tail ⟨f₀, hf₀, hx_f, hy_f⟩⟩

    let C₁ := Φ_comp C₀
    let tris₀ := trisX₀.filter (fun f => decide (f ⊆ C₀))
    let tris₁ := trisX₁.filter (fun f => decide (f ⊆ C₁))

    have hNod₀ : tris₀.Nodup := hNod_X₀.filter _
    have hNod₁ : tris₁.Nodup := hNod_X₁.filter _
    have hSub₀ : ∀ f₀ ∈ tris₀, f₀ ⊆ C₀ ∧ f₀.card = 3 := by
      intro f₀ hf₀
      rcases List.mem_filter.mp hf₀ with ⟨hf₀_X₀, hf₀_dec⟩
      exact ⟨of_decide_eq_true hf₀_dec, (hSub_X₀ f₀ hf₀_X₀).2⟩

    have hVert_C : ∀ s : Finset (Fin K.n),
        (∃ v ∈ C₁, τ_of v = s) ↔
          ((∃ u ∈ C₀, s = {u}) ∨ s ∈ surf2Edges K.n tris₀ ∨ s ∈ tris₀) := by
      intro s
      have hStep1 : (∃ v ∈ C₁, τ_of v = s) ↔ (∃ v ∈ X₀_1, τ_of v = s) ∧ s ⊆ C₀ := by
        constructor
        · rintro ⟨v, hv_C₁, rfl⟩
          rcases Finset.mem_filter.mp hv_C₁ with ⟨hv_X₁, hv_sub⟩
          exact ⟨⟨v, hv_X₁, rfl⟩, hv_sub⟩
        · rintro ⟨⟨v, hv_X₁, rfl⟩, hs_sub⟩
          exact ⟨v, Finset.mem_filter.mpr ⟨hv_X₁, hs_sub⟩, rfl⟩
      rw [hStep1, hVertSpec s]
      constructor
      · rintro ⟨hDisj, hs_sub⟩
        rcases hDisj with ⟨u, _, rfl⟩ | hE | hT
        · exact Or.inl ⟨u, hs_sub (Finset.mem_singleton_self u), rfl⟩
        · right; left
          rcases (Finset.mem_filter.mp hE).2 with ⟨hc2, f₀, hf₀_X₀, hs_f₀⟩
          obtain ⟨x, hx_s⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
          have hf₀_sub : f₀ ⊆ C₀ := hTriClose f₀ hf₀_X₀ ⟨x, hs_f₀ hx_s, hs_sub hx_s⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, f₀,
            List.mem_filter.mpr ⟨hf₀_X₀, decide_eq_true hf₀_sub⟩, hs_f₀⟩
        · exact Or.inr (Or.inr (List.mem_filter.mpr ⟨hT, decide_eq_true hs_sub⟩))
      · intro hRhs
        rcases hRhs with ⟨u, hu_C₀, rfl⟩ | hE | hT
        · exact ⟨Or.inl ⟨u, hC₀_sub_X₀ hu_C₀, rfl⟩, Finset.singleton_subset_iff.mpr hu_C₀⟩
        · rcases (Finset.mem_filter.mp hE).2 with ⟨hc2, f₀, hf₀_C, hs_f₀⟩
          rcases List.mem_filter.mp hf₀_C with ⟨hf₀_X₀, hf₀_dec⟩
          exact ⟨Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, f₀, hf₀_X₀, hs_f₀⟩)),
            hs_f₀.trans (of_decide_eq_true hf₀_dec)⟩
        · rcases List.mem_filter.mp hT with ⟨hT_X₀, hs_dec⟩
          exact ⟨Or.inr (Or.inr hT_X₀), of_decide_eq_true hs_dec⟩

    have hTri_C : ∀ f₁ : Finset (Fin K₁.n),
        f₁ ∈ tris₁ ↔
          (f₁.card = 3 ∧
           ∃ q₀ q₁ q₂ : Fin K.n,
             [q₀, q₁, q₂].Nodup ∧
             ({q₀, q₁, q₂} : Finset (Fin K.n)) ∈ tris₀ ∧
             f₁.image τ_of = {({q₀} : Finset (Fin K.n)), {q₀, q₁}, {q₀, q₁, q₂}}) := by
      intro f₁
      rw [List.mem_filter]
      constructor
      · rintro ⟨hf₁_X₁, hf₁_dec⟩
        have hf₁_sub : f₁ ⊆ C₁ := of_decide_eq_true hf₁_dec
        obtain ⟨hc3, q₀, q₁, q₂, hNod_q, hf₀_X₀, hImg⟩ := (hFlagTriSpec f₁).mp hf₁_X₁
        have hf₀_in_img : ({q₀, q₁, q₂} : Finset (Fin K.n)) ∈ f₁.image τ_of := by
          rw [hImg]; simp
        rcases Finset.mem_image.mp hf₀_in_img with ⟨v₂, hv₂_f₁, hτ_v₂⟩
        have hf₀_sub : ({q₀, q₁, q₂} : Finset (Fin K.n)) ⊆ C₀ := by
          rw [← hτ_v₂]
          exact (Finset.mem_filter.mp (hf₁_sub hv₂_f₁)).2
        exact ⟨hc3, q₀, q₁, q₂, hNod_q,
          List.mem_filter.mpr ⟨hf₀_X₀, decide_eq_true hf₀_sub⟩, hImg⟩
      · rintro ⟨hc3, q₀, q₁, q₂, hNod_q, hf₀_C, hImg⟩
        rcases List.mem_filter.mp hf₀_C with ⟨hf₀_X₀, hf₀_dec⟩
        have hf₀_sub : ({q₀, q₁, q₂} : Finset (Fin K.n)) ⊆ C₀ := of_decide_eq_true hf₀_dec
        have hf₁_X₁ : f₁ ∈ trisX₁ :=
          (hFlagTriSpec f₁).mpr ⟨hc3, q₀, q₁, q₂, hNod_q, hf₀_X₀, hImg⟩
        have hf₁_sub_X₁ : f₁ ⊆ X₀_1 := (hSub_X₁ f₁ hf₁_X₁).1
        have hf₁_sub_C₁ : f₁ ⊆ C₁ := by
          intro v hv
          refine Finset.mem_filter.mpr ⟨hf₁_sub_X₁ hv, ?_⟩
          have hMem : τ_of v ∈ ({({q₀} : Finset (Fin K.n)), {q₀, q₁}, {q₀, q₁, q₂}} :
              Finset (Finset (Fin K.n))) := by
            rw [← hImg]
            exact Finset.mem_image_of_mem τ_of hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
          rcases hMem with hEq | hEq | hEq <;> rw [hEq]
          · exact Finset.singleton_subset_iff.mpr (hf₀_sub (by simp))
          · exact Finset.insert_subset_iff.mpr
              ⟨hf₀_sub (by simp), Finset.singleton_subset_iff.mpr (hf₀_sub (by simp))⟩
          · exact hf₀_sub
        exact ⟨hf₁_X₁, decide_eq_true hf₁_sub_C₁⟩

    
    let Ψ : Finset (Fin K₁.n) → Finset (Finset (Fin K.n)) := fun s₁ => s₁.image τ_of
    have hInj_Ψ : Function.Injective Ψ := Finset.image_injective hInj_τ

    let S₁ : Finset (Finset (Fin K.n)) := C₀.image (fun u => ({u} : Finset (Fin K.n)))
    let S₂ : Finset (Finset (Fin K.n)) := surf2Edges K.n tris₀
    let S₃ : Finset (Finset (Fin K.n)) := tris₀.toFinset

    have hCard_S₁ : ∀ s ∈ S₁, s.card = 1 := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨u, _, rfl⟩
      exact Finset.card_singleton u
    have hCard_S₂ : ∀ s ∈ S₂, s.card = 2 :=
      fun s hs => (Finset.mem_filter.mp hs).2.1
    have hCard_S₃ : ∀ s ∈ S₃, s.card = 3 :=
      fun s hs => (hSub₀ s (List.mem_toFinset.mp hs)).2

    have hDisj_12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      have c1 := hCard_S₁ s hs₁
      have c2 := hCard_S₂ s hs₂
      omega
    have hDisj_12_3 : Disjoint (S₁ ∪ S₂) S₃ := by
      rw [Finset.disjoint_left]
      intro s hs12 hs₃
      have c3 := hCard_S₃ s hs₃
      rcases Finset.mem_union.mp hs12 with hs₁ | hs₂
      · have c1 := hCard_S₁ s hs₁; omega
      · have c2 := hCard_S₂ s hs₂; omega

    have hC₁_img : C₁.image τ_of = (S₁ ∪ S₂) ∪ S₃ := by
      ext s
      simp only [Finset.mem_image, Finset.mem_union, S₁, S₂, S₃, List.mem_toFinset]
      rw [hVert_C s]
      simp only [eq_comm (a := ({_} : Finset (Fin K.n))), or_assoc]

    have hCard_C₁ : C₁.card = C₀.card + (surf2Edges K.n tris₀).card + tris₀.length := by
      calc C₁.card = (C₁.image τ_of).card := (Finset.card_image_of_injective C₁ hInj_τ).symm
        _ = ((S₁ ∪ S₂) ∪ S₃).card := by rw [hC₁_img]
        _ = (S₁ ∪ S₂).card + S₃.card := Finset.card_union_of_disjoint hDisj_12_3
        _ = S₁.card + S₂.card + S₃.card := by rw [Finset.card_union_of_disjoint hDisj_12]
        _ = C₀.card + (surf2Edges K.n tris₀).card + tris₀.length := by
            rw [Finset.card_image_of_injective C₀ Finset.singleton_injective,
                List.toFinset_card_of_nodup hNod₀]

    
    have hFlagC₁ : ∀ {f₀ : Finset (Fin K.n)} {q₀ q₁ : Fin K.n},
        f₀ ∈ tris₀ → (q₀, q₁) ∈ f₀.offDiag →
        ∃ v₀ v₁ v₂ : Fin K₁.n,
          τ_of v₀ = {q₀} ∧ τ_of v₁ = {q₀, q₁} ∧ τ_of v₂ = f₀ ∧
          ({v₀, v₁, v₂} : Finset (Fin K₁.n)) ∈ tris₁ := by
      intro f₀ q₀ q₁ hf₀ hp
      obtain ⟨hf₀_sub, hf₀_card⟩ := hSub₀ f₀ hf₀
      obtain ⟨q₂, hNod_q, hEq_f₀⟩ := hDecomp3 hf₀_card hp
      rcases Finset.mem_offDiag.mp hp with ⟨hq₀_f, hq₁_f, h01⟩
      have hEdge_C : ({q₀, q₁} : Finset (Fin K.n)) ∈ surf2Edges K.n tris₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair h01, f₀, hf₀,
          Finset.insert_subset_iff.mpr ⟨hq₀_f, Finset.singleton_subset_iff.mpr hq₁_f⟩⟩
      obtain ⟨v₀, _, hτ₀⟩ := (hVert_C {q₀}).mpr (Or.inl ⟨q₀, hf₀_sub hq₀_f, rfl⟩)
      obtain ⟨v₁, _, hτ₁⟩ := (hVert_C {q₀, q₁}).mpr (Or.inr (Or.inl hEdge_C))
      obtain ⟨v₂, _, hτ₂⟩ := (hVert_C f₀).mpr (Or.inr (Or.inr hf₀))
      have hc0 : (τ_of v₀).card = 1 := by rw [hτ₀, Finset.card_singleton]
      have hc1 : (τ_of v₁).card = 2 := by rw [hτ₁]; exact Finset.card_pair h01
      have hc2 : (τ_of v₂).card = 3 := by rw [hτ₂]; exact hf₀_card
      have hne01 : v₀ ≠ v₁ := fun h => by rw [h] at hc0; omega
      have hne02 : v₀ ≠ v₂ := fun h => by rw [h] at hc0; omega
      have hne12 : v₁ ≠ v₂ := fun h => by rw [h] at hc1; omega
      refine ⟨v₀, v₁, v₂, hτ₀, hτ₁, hτ₂, ?_⟩
      rw [hTri_C]
      refine ⟨hCard3_mk hne01 hne02 hne12, q₀, q₁, q₂, hNod_q, ?_, ?_⟩
      · rwa [hEq_f₀]
      · simp only [Finset.image_insert, Finset.image_singleton, hτ₀, hτ₁, hτ₂, hEq_f₀]

    let flagSet : Finset (Fin K.n) → Finset (Finset (Finset (Fin K.n))) :=
      fun f₀ => f₀.offDiag.image (fun p =>
        ({({p.1} : Finset (Fin K.n)), {p.1, p.2}, f₀} : Finset (Finset (Fin K.n))))

    have hTris₁_img : tris₁.toFinset.image Ψ = S₃.biUnion flagSet := by
      ext F
      simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_biUnion, S₃, flagSet]
      constructor
      · rintro ⟨f₁, hf₁, rfl⟩
        obtain ⟨_, q₀, q₁, q₂, hNod_q, hf₀, hImg⟩ := (hTri_C f₁).mp hf₁
        have h01 : q₀ ≠ q₁ := fun h => (List.nodup_cons.mp hNod_q).1 (by simp [h])
        refine ⟨{q₀, q₁, q₂}, hf₀, (q₀, q₁), ?_, hImg.symm⟩
        exact Finset.mem_offDiag.mpr ⟨by simp, by simp, h01⟩
      · rintro ⟨f₀, hf₀, ⟨q₀, q₁⟩, hp, rfl⟩
        obtain ⟨v₀, v₁, v₂, hτ₀, hτ₁, hτ₂, hf₁⟩ := hFlagC₁ hf₀ hp
        refine ⟨{v₀, v₁, v₂}, hf₁, ?_⟩
        simp only [Ψ, Finset.image_insert, Finset.image_singleton, hτ₀, hτ₁, hτ₂]

    have hDisj_flags : (S₃ : Set (Finset (Fin K.n))).PairwiseDisjoint flagSet := by
      intro f₀ hf₀ g₀ hg₀ hne
      refine Finset.disjoint_left.mpr fun F hFf hFg => ?_
      rcases Finset.mem_image.mp hFf with ⟨⟨q₀, q₁⟩, hp, rfl⟩
      rcases Finset.mem_image.mp hFg with ⟨⟨r₀, r₁⟩, hr, hEq⟩
      exact hne (hFlagUniq (hCard_S₃ f₀ hf₀) hp (hCard_S₃ g₀ hg₀) hr hEq.symm).1

    have hLen_tris₁ : tris₁.length = 6 * tris₀.length := by
      calc tris₁.length = tris₁.toFinset.card := (List.toFinset_card_of_nodup hNod₁).symm
        _ = (tris₁.toFinset.image Ψ).card := (Finset.card_image_of_injective _ hInj_Ψ).symm
        _ = (S₃.biUnion flagSet).card := by rw [hTris₁_img]
        _ = ∑ f₀ ∈ S₃, (flagSet f₀).card := Finset.card_biUnion hDisj_flags
        _ = S₃.card * 6 := by
            refine Finset.sum_const_nat (fun f₀ hf₀ => ?_)
            have hc3 : f₀.card = 3 := hCard_S₃ f₀ hf₀
            have hInj_f : Set.InjOn
                (fun p : Fin K.n × Fin K.n =>
                  ({({p.1} : Finset (Fin K.n)), {p.1, p.2}, f₀} : Finset (Finset (Fin K.n))))
                f₀.offDiag := by
              intro ⟨q₀, q₁⟩ hp ⟨r₀, r₁⟩ hr hEq
              obtain ⟨_, h0, h1⟩ := hFlagUniq hc3 hp hc3 hr hEq
              exact Prod.ext h0 h1
            rw [Finset.card_image_of_injOn hInj_f, Finset.offDiag_card, hc3]
        _ = 6 * tris₀.length := by
            rw [List.toFinset_card_of_nodup hNod₀, Nat.mul_comm]

    
    let E₁₂ : Finset (Finset (Finset (Fin K.n))) :=
      S₂.biUnion (fun e₀ => e₀.image (fun u => ({({u} : Finset (Fin K.n)), e₀} : Finset (Finset (Fin K.n)))))
    let E₁₃ : Finset (Finset (Finset (Fin K.n))) :=
      S₃.biUnion (fun f₀ => f₀.image (fun u => ({({u} : Finset (Fin K.n)), f₀} : Finset (Finset (Fin K.n)))))
    let E₂₃ : Finset (Finset (Finset (Fin K.n))) :=
      S₃.biUnion (fun f₀ => (f₀.powersetCard 2).image (fun e₀ =>
        ({e₀, f₀} : Finset (Finset (Fin K.n)))))

    have hRank_E₁₂ : ∀ P ∈ E₁₂, ∃ a b : Finset (Fin K.n), a.card = 1 ∧ b.card = 2 ∧ P = {a, b} := by
      intro P hP
      rcases Finset.mem_biUnion.mp hP with ⟨e₀, he₀, hImg⟩
      rcases Finset.mem_image.mp hImg with ⟨u, _, rfl⟩
      exact ⟨{u}, e₀, Finset.card_singleton u, hCard_S₂ e₀ he₀, rfl⟩
    have hRank_E₁₃ : ∀ P ∈ E₁₃, ∃ a b : Finset (Fin K.n), a.card = 1 ∧ b.card = 3 ∧ P = {a, b} := by
      intro P hP
      rcases Finset.mem_biUnion.mp hP with ⟨f₀, hf₀, hImg⟩
      rcases Finset.mem_image.mp hImg with ⟨u, _, rfl⟩
      exact ⟨{u}, f₀, Finset.card_singleton u, hCard_S₃ f₀ hf₀, rfl⟩
    have hRank_E₂₃ : ∀ P ∈ E₂₃, ∃ a b : Finset (Fin K.n), a.card = 2 ∧ b.card = 3 ∧ P = {a, b} := by
      intro P hP
      rcases Finset.mem_biUnion.mp hP with ⟨f₀, hf₀, hImg⟩
      rcases Finset.mem_image.mp hImg with ⟨e₀, he₀, rfl⟩
      exact ⟨e₀, f₀, (Finset.mem_powersetCard.mp he₀).2, hCard_S₃ f₀ hf₀, rfl⟩

    have hEdges₁_img : (surf2Edges K₁.n tris₁).image Ψ = (E₁₂ ∪ E₁₃) ∪ E₂₃ := by
      ext P
      constructor
      · intro hP
        rcases Finset.mem_image.mp hP with ⟨e₁, he₁, rfl⟩
        rcases (Finset.mem_filter.mp he₁).2 with ⟨hc2_e₁, f₁, hf₁, he₁_sub⟩
        have hΨf₁_mem : Ψ f₁ ∈ S₃.biUnion flagSet := by
          rw [← hTris₁_img]
          exact Finset.mem_image_of_mem Ψ (List.mem_toFinset.mpr hf₁)
        rcases Finset.mem_biUnion.mp hΨf₁_mem with ⟨f₀, hf₀, hFf₀⟩
        rcases Finset.mem_image.mp hFf₀ with ⟨⟨q₀, q₁⟩, hp, hEq_flag⟩
        rcases Finset.mem_offDiag.mp hp with ⟨hq₀, hq₁, h01⟩
        have hSub_P : Ψ e₁ ⊆ ({({q₀} : Finset (Fin K.n)), {q₀, q₁}, f₀} : Finset (Finset (Fin K.n))) := by
          rw [hEq_flag]
          exact Finset.image_subset_image he₁_sub
        have hc2_P : (Ψ e₁).card = 2 := by
          rw [Finset.card_image_of_injective e₁ hInj_τ, hc2_e₁]
        rcases hSub2Of3 hSub_P hc2_P with h12 | h13 | h23
        · rw [h12]
          apply Finset.mem_union_left _ (Finset.mem_union_left _ _)
          refine Finset.mem_biUnion.mpr ⟨{q₀, q₁}, ?_, Finset.mem_image.mpr ⟨q₀, by simp, rfl⟩⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair h01,
            f₀, List.mem_toFinset.mp hf₀,
            Finset.insert_subset_iff.mpr ⟨hq₀, Finset.singleton_subset_iff.mpr hq₁⟩⟩
        · rw [h13]
          apply Finset.mem_union_left _ (Finset.mem_union_right _ _)
          exact Finset.mem_biUnion.mpr ⟨f₀, hf₀, Finset.mem_image.mpr ⟨q₀, hq₀, rfl⟩⟩
        · rw [h23]
          apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨f₀, hf₀, Finset.mem_image.mpr ⟨{q₀, q₁}, ?_, rfl⟩⟩
          exact Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset_iff.mpr ⟨hq₀, Finset.singleton_subset_iff.mpr hq₁⟩,
             Finset.card_pair h01⟩
      · intro hP
        rcases Finset.mem_union.mp hP with h12_13 | h23
        · rcases Finset.mem_union.mp h12_13 with h12 | h13
          · rcases Finset.mem_biUnion.mp h12 with ⟨e₀, he₀, hImg_u⟩
            rcases Finset.mem_image.mp hImg_u with ⟨u, hu_e₀, rfl⟩
            rcases (Finset.mem_filter.mp he₀).2 with ⟨hc2_e₀, f₀, hf₀, he₀_sub⟩
            have hc_er : (e₀.erase u).card = 1 := by
              rw [Finset.card_erase_of_mem hu_e₀, hc2_e₀]
            obtain ⟨q₁, hq₁_eq⟩ := Finset.card_eq_one.mp hc_er
            have hq₁_er : q₁ ∈ e₀.erase u := by rw [hq₁_eq]; exact Finset.mem_singleton_self q₁
            rcases Finset.mem_erase.mp hq₁_er with ⟨h10, hq₁_e₀⟩
            have hPair_e₀ : ({u, q₁} : Finset (Fin K.n)) = e₀ := by
              rw [← hq₁_eq, Finset.insert_erase hu_e₀]
            have hp : (u, q₁) ∈ f₀.offDiag :=
              Finset.mem_offDiag.mpr ⟨he₀_sub hu_e₀, he₀_sub hq₁_e₀, h10.symm⟩
            obtain ⟨v₀, v₁, v₂, hτ₀, hτ₁, _, hf₁⟩ := hFlagC₁ hf₀ hp
            have hne01 : v₀ ≠ v₁ := fun h => by
              have c0 : (τ_of v₀).card = 1 := by rw [hτ₀, Finset.card_singleton]
              have c1 : (τ_of v₁).card = 2 := by rw [hτ₁, hPair_e₀, hc2_e₀]
              rw [h] at c0; omega
            refine Finset.mem_image.mpr ⟨{v₀, v₁}, ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne01,
                {v₀, v₁, v₂}, hf₁, by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto⟩
            · simp only [Ψ, Finset.image_insert, Finset.image_singleton, hτ₀, hτ₁, hPair_e₀]
          · rcases Finset.mem_biUnion.mp h13 with ⟨f₀, hf₀_S₃, hImg_u⟩
            rcases Finset.mem_image.mp hImg_u with ⟨u, hu_f₀, rfl⟩
            have hf₀ : f₀ ∈ tris₀ := List.mem_toFinset.mp hf₀_S₃
            have hc3_f₀ : f₀.card = 3 := (hSub₀ f₀ hf₀).2
            have hc_er : (f₀.erase u).card = 2 := by
              rw [Finset.card_erase_of_mem hu_f₀, hc3_f₀]
            obtain ⟨q₁, hq₁_er⟩ := Finset.card_pos.mp (show 0 < (f₀.erase u).card by omega)
            rcases Finset.mem_erase.mp hq₁_er with ⟨h10, hq₁_f₀⟩
            have hp : (u, q₁) ∈ f₀.offDiag :=
              Finset.mem_offDiag.mpr ⟨hu_f₀, hq₁_f₀, h10.symm⟩
            obtain ⟨v₀, v₁, v₂, hτ₀, _, hτ₂, hf₁⟩ := hFlagC₁ hf₀ hp
            have hne02 : v₀ ≠ v₂ := fun h => by
              have c0 : (τ_of v₀).card = 1 := by rw [hτ₀, Finset.card_singleton]
              have c2 : (τ_of v₂).card = 3 := by rw [hτ₂, hc3_f₀]
              rw [h] at c0; omega
            refine Finset.mem_image.mpr ⟨{v₀, v₂}, ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne02,
                {v₀, v₁, v₂}, hf₁, by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto⟩
            · simp only [Ψ, Finset.image_insert, Finset.image_singleton, hτ₀, hτ₂]
        · rcases Finset.mem_biUnion.mp h23 with ⟨f₀, hf₀_S₃, hImg_e⟩
          rcases Finset.mem_image.mp hImg_e with ⟨e₀, he₀_pow, rfl⟩
          have hf₀ : f₀ ∈ tris₀ := List.mem_toFinset.mp hf₀_S₃
          have hc3_f₀ : f₀.card = 3 := (hSub₀ f₀ hf₀).2
          rcases Finset.mem_powersetCard.mp he₀_pow with ⟨he₀_sub, hc2_e₀⟩
          obtain ⟨q₀, q₁, h01, rfl⟩ := Finset.card_eq_two.mp hc2_e₀
          have hp : (q₀, q₁) ∈ f₀.offDiag :=
            Finset.mem_offDiag.mpr ⟨he₀_sub (by simp), he₀_sub (by simp), h01⟩
          obtain ⟨v₀, v₁, v₂, _, hτ₁, hτ₂, hf₁⟩ := hFlagC₁ hf₀ hp
          have hne12 : v₁ ≠ v₂ := fun h => by
            have c1 : (τ_of v₁).card = 2 := by rw [hτ₁, hc2_e₀]
            have c2 : (τ_of v₂).card = 3 := by rw [hτ₂, hc3_f₀]
            rw [h] at c1; omega
          refine Finset.mem_image.mpr ⟨{v₁, v₂}, ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne12,
              {v₀, v₁, v₂}, hf₁, by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto⟩
          · simp only [Ψ, Finset.image_insert, Finset.image_singleton, hτ₁, hτ₂]

    have hDisj_E12_13 : Disjoint E₁₂ E₁₃ := by
      rw [Finset.disjoint_left]
      intro P h12 h13
      obtain ⟨a, b, ha, hb, rfl⟩ := hRank_E₁₂ P h12
      obtain ⟨c, d, hc, hd, hEq⟩ := hRank_E₁₃ _ h13
      have hEq_bd := (hPairInj (by omega) (by omega) hEq).2
      rw [hEq_bd] at hb; omega

    have hDisj_E1213_23 : Disjoint (E₁₂ ∪ E₁₃) E₂₃ := by
      rw [Finset.disjoint_left]
      intro P h1213 h23
      obtain ⟨c, d, hc, hd, hEq⟩ := hRank_E₂₃ P h23
      rcases Finset.mem_union.mp h1213 with h12 | h13
      · obtain ⟨a, b, ha, hb, hEq12⟩ := hRank_E₁₂ P h12
        rw [hEq] at hEq12
        have hEq_ca := (hPairInj (by omega) (by omega) hEq12).1
        rw [hEq_ca] at hc; omega
      · obtain ⟨a, b, ha, hb, hEq13⟩ := hRank_E₁₃ P h13
        rw [hEq] at hEq13
        have hEq_ca := (hPairInj (by omega) (by omega) hEq13).1
        rw [hEq_ca] at hc; omega

    have hCard_E₁₂ : E₁₂.card = 2 * S₂.card := by
      have hDisj : (S₂ : Set (Finset (Fin K.n))).PairwiseDisjoint
          (fun e₀ => e₀.image (fun u => ({({u} : Finset (Fin K.n)), e₀} : Finset (Finset (Fin K.n))))) := by
        intro e₀ he₀ e'₀ he'₀ hne
        refine Finset.disjoint_left.mpr fun P hP hP' => ?_
        rcases Finset.mem_image.mp hP with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp hP' with ⟨w, _, hEq⟩
        exact hne (hPairInj (by rw [Finset.card_singleton, hCard_S₂ e₀ he₀]; omega)
          (by rw [Finset.card_singleton, hCard_S₂ e'₀ he'₀]; omega) hEq.symm).2
      rw [Finset.card_biUnion hDisj, Nat.mul_comm]
      refine Finset.sum_const_nat (fun e₀ he₀ => ?_)
      have hInj : Set.InjOn
          (fun u : Fin K.n => ({({u} : Finset (Fin K.n)), e₀} : Finset (Finset (Fin K.n)))) e₀ := by
        intro u _ w _ hEq
        have hSing := (hPairInj (by rw [Finset.card_singleton, hCard_S₂ e₀ he₀]; omega)
          (by rw [Finset.card_singleton, hCard_S₂ e₀ he₀]; omega) hEq).1
        exact Finset.singleton_injective hSing
      rw [Finset.card_image_of_injOn hInj, hCard_S₂ e₀ he₀]

    have hCard_E₁₃ : E₁₃.card = 3 * S₃.card := by
      have hDisj : (S₃ : Set (Finset (Fin K.n))).PairwiseDisjoint
          (fun f₀ => f₀.image (fun u => ({({u} : Finset (Fin K.n)), f₀} : Finset (Finset (Fin K.n))))) := by
        intro f₀ hf₀ f'₀ hf'₀ hne
        refine Finset.disjoint_left.mpr fun P hP hP' => ?_
        rcases Finset.mem_image.mp hP with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp hP' with ⟨w, _, hEq⟩
        exact hne (hPairInj (by rw [Finset.card_singleton, hCard_S₃ f₀ hf₀]; omega)
          (by rw [Finset.card_singleton, hCard_S₃ f'₀ hf'₀]; omega) hEq.symm).2
      rw [Finset.card_biUnion hDisj, Nat.mul_comm]
      refine Finset.sum_const_nat (fun f₀ hf₀ => ?_)
      have hInj : Set.InjOn
          (fun u : Fin K.n => ({({u} : Finset (Fin K.n)), f₀} : Finset (Finset (Fin K.n)))) f₀ := by
        intro u _ w _ hEq
        have hSing := (hPairInj (by rw [Finset.card_singleton, hCard_S₃ f₀ hf₀]; omega)
          (by rw [Finset.card_singleton, hCard_S₃ f₀ hf₀]; omega) hEq).1
        exact Finset.singleton_injective hSing
      rw [Finset.card_image_of_injOn hInj, hCard_S₃ f₀ hf₀]

    have hCard_E₂₃ : E₂₃.card = 3 * S₃.card := by
      have hDisj : (S₃ : Set (Finset (Fin K.n))).PairwiseDisjoint
          (fun f₀ => (f₀.powersetCard 2).image (fun e₀ =>
            ({e₀, f₀} : Finset (Finset (Fin K.n))))) := by
        intro f₀ hf₀ f'₀ hf'₀ hne
        refine Finset.disjoint_left.mpr fun P hP hP' => ?_
        rcases Finset.mem_image.mp hP with ⟨e₀, he₀, rfl⟩
        rcases Finset.mem_image.mp hP' with ⟨e'₀, he'₀, hEq⟩
        exact hne (hPairInj
          (by rw [(Finset.mem_powersetCard.mp he₀).2, hCard_S₃ f₀ hf₀]; omega)
          (by rw [(Finset.mem_powersetCard.mp he'₀).2, hCard_S₃ f'₀ hf'₀]; omega) hEq.symm).2
      rw [Finset.card_biUnion hDisj, Nat.mul_comm]
      refine Finset.sum_const_nat (fun f₀ hf₀ => ?_)
      have hInj : Set.InjOn
          (fun e₀ : Finset (Fin K.n) => ({e₀, f₀} : Finset (Finset (Fin K.n))))
          (f₀.powersetCard 2) := by
        intro e₀ he₀ e'₀ he'₀ hEq
        exact (hPairInj
          (by rw [(Finset.mem_powersetCard.mp he₀).2, hCard_S₃ f₀ hf₀]; omega)
          (by rw [(Finset.mem_powersetCard.mp he'₀).2, hCard_S₃ f₀ hf₀]; omega) hEq).1
      rw [Finset.card_image_of_injOn hInj, Finset.card_powersetCard, hCard_S₃ f₀ hf₀]
      decide

    have hCard_Edges₁ :
        (surf2Edges K₁.n tris₁).card = 2 * (surf2Edges K.n tris₀).card + 6 * tris₀.length := by
      calc (surf2Edges K₁.n tris₁).card
          = ((surf2Edges K₁.n tris₁).image Ψ).card := (Finset.card_image_of_injective _ hInj_Ψ).symm
        _ = ((E₁₂ ∪ E₁₃) ∪ E₂₃).card := by rw [hEdges₁_img]
        _ = (E₁₂ ∪ E₁₃).card + E₂₃.card := Finset.card_union_of_disjoint hDisj_E1213_23
        _ = E₁₂.card + E₁₃.card + E₂₃.card := by rw [Finset.card_union_of_disjoint hDisj_E12_13]
        _ = 2 * S₂.card + 3 * S₃.card + 3 * S₃.card := by rw [hCard_E₁₂, hCard_E₁₃, hCard_E₂₃]
        _ = 2 * (surf2Edges K.n tris₀).card + 6 * tris₀.length := by
            have hS₃ : S₃.card = tris₀.length := List.toFinset_card_of_nodup hNod₀
            dsimp only [S₂]
            omega

    have hEuler :
        ((C₁.card : ℤ) - ((surf2Edges K₁.n tris₁).card : ℤ) + (tris₁.length : ℤ)) =
        ((C₀.card : ℤ) - ((surf2Edges K.n tris₀).card : ℤ) + (tris₀.length : ℤ)) := by
      rw [hCard_C₁, hCard_Edges₁, hLen_tris₁]
      push_cast
      ring

    
    have hMult₀ : ∀ e₀ : Finset (Fin K.n),
        (tris₀.filter (fun f => decide (e₀ ⊆ f))).length =
          (S₃.filter (fun f₀ => e₀ ⊆ f₀)).card := by
      intro e₀
      rw [← List.toFinset_card_of_nodup (hNod₀.filter _), List.toFinset_filter]
      exact congrArg Finset.card (Finset.filter_congr (fun _ _ => decide_eq_true_iff))

    have hMult₁ : ∀ e₁ : Finset (Fin K₁.n),
        (tris₁.filter (fun f => decide (e₁ ⊆ f))).length =
          ((S₃.biUnion flagSet).filter (fun F => Ψ e₁ ⊆ F)).card := by
      intro e₁
      rw [← List.toFinset_card_of_nodup (hNod₁.filter _), List.toFinset_filter]
      have hSub_eq :
          (tris₁.toFinset.filter (fun x => decide (e₁ ⊆ x) = true)) =
            tris₁.toFinset.filter (fun x => e₁ ⊆ x) :=
        Finset.filter_congr (fun _ _ => decide_eq_true_iff)
      rw [hSub_eq, ← Finset.card_image_of_injective _ hInj_Ψ]
      congr 1
      ext F
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨f₁, ⟨hf₁, he₁_sub⟩, rfl⟩
        rw [← hTris₁_img]
        exact ⟨Finset.mem_image_of_mem Ψ hf₁, Finset.image_subset_image he₁_sub⟩
      · rintro ⟨hF_mem, hΨ_sub⟩
        rw [← hTris₁_img] at hF_mem
        rcases Finset.mem_image.mp hF_mem with ⟨f₁, hf₁, rfl⟩
        exact ⟨f₁, ⟨hf₁, (Finset.image_subset_image_iff hInj_τ).mp hΨ_sub⟩, rfl⟩

    have hNotBdry_E₁₃ : ∀ e₁ : Finset (Fin K₁.n),
        Ψ e₁ ∈ E₁₃ → (tris₁.filter (fun f => decide (e₁ ⊆ f))).length ≠ 1 := by
      intro e₁ hMem
      rcases Finset.mem_biUnion.mp hMem with ⟨f₀, hf₀_S₃, hImg_u⟩
      rcases Finset.mem_image.mp hImg_u with ⟨u, hu_f₀, hΨ_eq⟩
      have hc3 : f₀.card = 3 := hCard_S₃ f₀ hf₀_S₃
      have hc_er : (f₀.erase u).card = 2 := by
        rw [Finset.card_erase_of_mem hu_f₀, hc3]
      obtain ⟨w₁, w₂, hw12, hEr_eq⟩ := Finset.card_eq_two.mp hc_er
      have hw₁_er : w₁ ∈ f₀.erase u := by rw [hEr_eq]; simp
      have hw₂_er : w₂ ∈ f₀.erase u := by rw [hEr_eq]; simp
      rcases Finset.mem_erase.mp hw₁_er with ⟨hw₁_u, hw₁_f⟩
      rcases Finset.mem_erase.mp hw₂_er with ⟨hw₂_u, hw₂_f⟩
      have hp₁ : (u, w₁) ∈ f₀.offDiag := Finset.mem_offDiag.mpr ⟨hu_f₀, hw₁_f, hw₁_u.symm⟩
      have hp₂ : (u, w₂) ∈ f₀.offDiag := Finset.mem_offDiag.mpr ⟨hu_f₀, hw₂_f, hw₂_u.symm⟩
      let F₁ : Finset (Finset (Fin K.n)) := {{u}, {u, w₁}, f₀}
      let F₂ : Finset (Finset (Fin K.n)) := {{u}, {u, w₂}, f₀}
      have hF_ne : F₁ ≠ F₂ := fun hEq =>
        hw12 (hFlagUniq hc3 hp₁ hc3 hp₂ hEq).2.2
      have hSub_two : ({F₁, F₂} : Finset (Finset (Finset (Fin K.n)))) ⊆
          (S₃.biUnion flagSet).filter (fun F => Ψ e₁ ⊆ F) := by
        intro F hF
        rw [Finset.mem_filter, ← hΨ_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hF
        rcases hF with rfl | rfl
        · refine ⟨Finset.mem_biUnion.mpr ⟨f₀, hf₀_S₃, Finset.mem_image.mpr ⟨(u, w₁), hp₁, rfl⟩⟩, ?_⟩
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [F₁]
        · refine ⟨Finset.mem_biUnion.mpr ⟨f₀, hf₀_S₃, Finset.mem_image.mpr ⟨(u, w₂), hp₂, rfl⟩⟩, ?_⟩
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [F₂]
      have hLe : 2 ≤ (tris₁.filter (fun f => decide (e₁ ⊆ f))).length := by
        rw [hMult₁ e₁, ← Finset.card_pair hF_ne]
        exact Finset.card_le_card hSub_two
      omega

    have hNotBdry_E₂₃ : ∀ e₁ : Finset (Fin K₁.n),
        Ψ e₁ ∈ E₂₃ → (tris₁.filter (fun f => decide (e₁ ⊆ f))).length ≠ 1 := by
      intro e₁ hMem
      rcases Finset.mem_biUnion.mp hMem with ⟨f₀, hf₀_S₃, hImg_e⟩
      rcases Finset.mem_image.mp hImg_e with ⟨e₀, he₀_pow, hΨ_eq⟩
      have hc3 : f₀.card = 3 := hCard_S₃ f₀ hf₀_S₃
      rcases Finset.mem_powersetCard.mp he₀_pow with ⟨he₀_sub, hc2⟩
      obtain ⟨w₁, w₂, hw12, rfl⟩ := Finset.card_eq_two.mp hc2
      have hp₁ : (w₁, w₂) ∈ f₀.offDiag :=
        Finset.mem_offDiag.mpr ⟨he₀_sub (by simp), he₀_sub (by simp), hw12⟩
      have hp₂ : (w₂, w₁) ∈ f₀.offDiag :=
        Finset.mem_offDiag.mpr ⟨he₀_sub (by simp), he₀_sub (by simp), hw12.symm⟩
      let F₁ : Finset (Finset (Fin K.n)) := {{w₁}, {w₁, w₂}, f₀}
      let F₂ : Finset (Finset (Fin K.n)) := {{w₂}, {w₂, w₁}, f₀}
      have hF_ne : F₁ ≠ F₂ := fun hEq =>
        hw12 (hFlagUniq hc3 hp₁ hc3 hp₂ hEq).2.1
      have hSub_two : ({F₁, F₂} : Finset (Finset (Finset (Fin K.n)))) ⊆
          (S₃.biUnion flagSet).filter (fun F => Ψ e₁ ⊆ F) := by
        intro F hF
        rw [Finset.mem_filter, ← hΨ_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hF
        rcases hF with rfl | rfl
        · refine ⟨Finset.mem_biUnion.mpr ⟨f₀, hf₀_S₃, Finset.mem_image.mpr ⟨(w₁, w₂), hp₁, rfl⟩⟩, ?_⟩
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [F₁]
        · refine ⟨Finset.mem_biUnion.mpr ⟨f₀, hf₀_S₃, Finset.mem_image.mpr ⟨(w₂, w₁), hp₂, rfl⟩⟩, ?_⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp [F₂, Finset.pair_comm]
          · simp [F₂]
      have hLe : 2 ≤ (tris₁.filter (fun f => decide (e₁ ⊆ f))).length := by
        rw [hMult₁ e₁, ← Finset.card_pair hF_ne]
        exact Finset.card_le_card hSub_two
      omega

    have hMult_E₁₂ : ∀ (e₁ : Finset (Fin K₁.n)) (e₀ : Finset (Fin K.n)) (u : Fin K.n),
        e₀ ∈ S₂ → u ∈ e₀ →
        Ψ e₁ = {({u} : Finset (Fin K.n)), e₀} →
        (tris₁.filter (fun f => decide (e₁ ⊆ f))).length =
          (tris₀.filter (fun f => decide (e₀ ⊆ f))).length := by
      intro e₁ e₀ u he₀_S₂ hu_e₀ hΨ_eq
      have hc2_e₀ : e₀.card = 2 := hCard_S₂ e₀ he₀_S₂
      rw [hMult₁ e₁, hMult₀ e₀, hΨ_eq]
      have hFib_eq :
          ((S₃.biUnion flagSet).filter (fun F => ({({u} : Finset (Fin K.n)), e₀} : Finset (Finset (Fin K.n))) ⊆ F)) =
            (S₃.filter (fun g₀ => e₀ ⊆ g₀)).image
              (fun g₀ => ({({u} : Finset (Fin K.n)), e₀, g₀} : Finset (Finset (Fin K.n)))) := by
        ext F
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, flagSet]
        constructor
        · rintro ⟨⟨g₀, hg₀_S₃, ⟨x₀, x₁⟩, hp, rfl⟩, hSub_F⟩
          have hc3_g : g₀.card = 3 := hCard_S₃ g₀ hg₀_S₃
          have hu_in : ({u} : Finset (Fin K.n)) ∈
              ({({x₀} : Finset (Fin K.n)), {x₀, x₁}, g₀} : Finset (Finset (Fin K.n))) :=
            hSub_F (by simp)
          have he₀_in : e₀ ∈
              ({({x₀} : Finset (Fin K.n)), {x₀, x₁}, g₀} : Finset (Finset (Fin K.n))) :=
            hSub_F (by simp)
          have hu_eq : ({u} : Finset (Fin K.n)) = {x₀} :=
            (hFlagPin hc3_g hp hu_in).1 (Finset.card_singleton u)
          have he₀_eq : e₀ = {x₀, x₁} :=
            (hFlagPin hc3_g hp he₀_in).2.1 hc2_e₀
          rcases Finset.mem_offDiag.mp hp with ⟨hx₀_g, hx₁_g, _⟩
          have he₀_sub_g : e₀ ⊆ g₀ := by
            rw [he₀_eq]
            exact Finset.insert_subset_iff.mpr ⟨hx₀_g, Finset.singleton_subset_iff.mpr hx₁_g⟩
          refine ⟨g₀, ⟨hg₀_S₃, he₀_sub_g⟩, ?_⟩
          rw [hu_eq, he₀_eq]
        · rintro ⟨g₀, ⟨hg₀_S₃, he₀_sub_g⟩, rfl⟩
          have hc_er : (e₀.erase u).card = 1 := by
            rw [Finset.card_erase_of_mem hu_e₀, hc2_e₀]
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc_er
          have hw_er : w ∈ e₀.erase u := by rw [hw_eq]; exact Finset.mem_singleton_self w
          rcases Finset.mem_erase.mp hw_er with ⟨hwu, hw_e₀⟩
          have hPair_e₀ : ({u, w} : Finset (Fin K.n)) = e₀ := by
            rw [← hw_eq, Finset.insert_erase hu_e₀]
          have hp : (u, w) ∈ g₀.offDiag :=
            Finset.mem_offDiag.mpr ⟨he₀_sub_g hu_e₀, he₀_sub_g hw_e₀, hwu.symm⟩
          refine ⟨⟨g₀, hg₀_S₃, (u, w), hp, by rw [hPair_e₀]⟩, ?_⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> tauto
      rw [hFib_eq]
      refine Finset.card_image_of_injOn ?_
      intro g₀ hg₀ g'₀ _ hEq
      dsimp only at hEq
      have hg₀_S₃ : g₀ ∈ S₃ := (Finset.mem_filter.mp hg₀).1
      have hc3_g : g₀.card = 3 := hCard_S₃ g₀ hg₀_S₃
      have hg_in : g₀ ∈ ({({u} : Finset (Fin K.n)), e₀, g'₀} : Finset (Finset (Fin K.n))) := by
        rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg_in
      rcases hg_in with rfl | rfl | h_eq
      · rw [Finset.card_singleton] at hc3_g; omega
      · omega
      · exact h_eq

    have hBdryNonemptyIff :
        (surf2BdryEdges K₁.n tris₁).Nonempty ↔ (surf2BdryEdges K.n tris₀).Nonempty := by
      constructor
      · rintro ⟨e₁, he₁_bdry⟩
        rcases Finset.mem_filter.mp he₁_bdry with ⟨he₁_edge, hMult1_eq⟩
        have hΨ_mem : Ψ e₁ ∈ (E₁₂ ∪ E₁₃) ∪ E₂₃ := by
          rw [← hEdges₁_img]
          exact Finset.mem_image_of_mem Ψ he₁_edge
        rcases Finset.mem_union.mp hΨ_mem with h1213 | h23
        · rcases Finset.mem_union.mp h1213 with h12 | h13
          · rcases Finset.mem_biUnion.mp h12 with ⟨e₀, he₀_S₂, hImg_u⟩
            rcases Finset.mem_image.mp hImg_u with ⟨u, hu_e₀, hΨ_eq⟩
            have hMult0_eq : (tris₀.filter (fun f => decide (e₀ ⊆ f))).length = 1 := by
              rw [← hMult_E₁₂ e₁ e₀ u he₀_S₂ hu_e₀ hΨ_eq.symm]
              exact hMult1_eq
            exact ⟨e₀, Finset.mem_filter.mpr ⟨he₀_S₂, hMult0_eq⟩⟩
          · exact absurd hMult1_eq (hNotBdry_E₁₃ e₁ h13)
        · exact absurd hMult1_eq (hNotBdry_E₂₃ e₁ h23)
      · rintro ⟨e₀, he₀_bdry⟩
        rcases Finset.mem_filter.mp he₀_bdry with ⟨he₀_S₂, hMult0_eq⟩
        have hc2_e₀ : e₀.card = 2 := hCard_S₂ e₀ he₀_S₂
        obtain ⟨u, hu_e₀⟩ := Finset.card_pos.mp (show 0 < e₀.card by omega)
        have hMem_E₁₂ : ({({u} : Finset (Fin K.n)), e₀} : Finset (Finset (Fin K.n))) ∈
            (surf2Edges K₁.n tris₁).image Ψ := by
          rw [hEdges₁_img]
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨e₀, he₀_S₂, Finset.mem_image.mpr ⟨u, hu_e₀, rfl⟩⟩))
        rcases Finset.mem_image.mp hMem_E₁₂ with ⟨e₁, he₁_edge, hΨ_eq⟩
        have hMult1_eq : (tris₁.filter (fun f => decide (e₁ ⊆ f))).length = 1 := by
          rw [hMult_E₁₂ e₁ e₀ u he₀_S₂ hu_e₀ hΨ_eq]
          exact hMult0_eq
        exact ⟨e₁, Finset.mem_filter.mpr ⟨he₁_edge, hMult1_eq⟩⟩

    unfold cut2CompWeight
    change @ite _ (surf2BdryEdges K.n tris₀).Nonempty (Classical.propDecidable _)
        (-((C₀.card : ℤ) - ((surf2Edges K.n tris₀).card : ℤ) + (tris₀.length : ℤ))).toNat
        (1 - ((C₀.card : ℤ) - ((surf2Edges K.n tris₀).card : ℤ) + (tris₀.length : ℤ))).toNat =
      @ite _ (surf2BdryEdges K₁.n tris₁).Nonempty (Classical.propDecidable _)
        (-((C₁.card : ℤ) - ((surf2Edges K₁.n tris₁).card : ℤ) + (tris₁.length : ℤ))).toNat
        (1 - ((C₁.card : ℤ) - ((surf2Edges K₁.n tris₁).card : ℤ) + (tris₁.length : ℤ))).toNat
    rw [hEuler]
    by_cases hB₀ : (surf2BdryEdges K.n tris₀).Nonempty
    · have hB₁ : (surf2BdryEdges K₁.n tris₁).Nonempty := hBdryNonemptyIff.mpr hB₀
      simp only [hB₀, hB₁, ↓reduceIte]
    · have hB₁ : ¬ (surf2BdryEdges K₁.n tris₁).Nonempty := fun h => hB₀ (hBdryNonemptyIff.mp h)
      simp only [hB₀, hB₁, ↓reduceIte]

  
  unfold cut2CompMeasure cut2SurfComps
  refine (Finset.sum_nbij' Φ_comp Ψ_comp ?_ ?_ ?_ ?_ ?_).symm
  · exact hFwdMem
  · exact fun C₁ hC₁ => (hBwdAndRightInv C₁ hC₁).1
  · exact hLeftInv
  · exact fun C₁ hC₁ => (hBwdAndRightInv C₁ hC₁).2
  · exact hWeightEq

