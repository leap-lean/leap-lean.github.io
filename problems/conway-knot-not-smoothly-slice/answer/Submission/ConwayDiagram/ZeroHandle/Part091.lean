import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part090

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1tpsd_tet_stellar_step : ∀ (K' M : ZHCombMan3)
      (ι : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
      (sOf : Fin M.n → Finset (Fin K'.n))
      (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
      let RelabelProp : Prop :=
        ∀ (n m : ℕ) (tris : List (Finset (Fin n))) (g : Fin n → Fin m),
          Function.Injective g →
          let tris' := tris.map (fun f => f.image g)
          ((IsClosedCombSurf2 n tris ∧
            IsSimpleGraphConn (surf2Verts n tris) tris ∧
            ((surf2Verts n tris).card : ℤ) - ((surf2Edges n tris).card : ℤ) + (tris.length : ℤ) = 2) →
            IsClosedCombSurf2 m tris' ∧
            IsSimpleGraphConn (surf2Verts m tris') tris' ∧
            ((surf2Verts m tris').card : ℤ) - ((surf2Edges m tris').card : ℤ) + (tris'.length : ℤ) = 2) ∧
          (IsCombDisk2 n tris →
            IsCombDisk2 m tris' ∧
            ∀ e' : Finset (Fin m),
              e' ∈ surf2BdryEdges m tris' ↔
                ∃ e ∈ surf2BdryEdges n tris, e' = e.image g)
      let TriSubProp : Prop :=
        ∀ (n : ℕ) (tris : List (Finset (Fin n))) (x y z : Fin n),
          x ≠ y → x ≠ z → y ≠ z →
          ({x, y, z} : Finset (Fin n)) ∈ tris →
          let tris' := tris.flatMap (fun f =>
            if f = ({x, y, z} : Finset (Fin n)) then
              [f.image (fc1iRepVert x), f.image (fc1iRepVert y), f.image (fc1iRepVert z)]
            else
              [f.image Fin.castSucc])
          ((IsClosedCombSurf2 n tris ∧
            IsSimpleGraphConn (surf2Verts n tris) tris ∧
            ((surf2Verts n tris).card : ℤ) - ((surf2Edges n tris).card : ℤ) + (tris.length : ℤ) = 2) →
            IsClosedCombSurf2 (n + 1) tris' ∧
            IsSimpleGraphConn (surf2Verts (n + 1) tris') tris' ∧
            ((surf2Verts (n + 1) tris').card : ℤ) - ((surf2Edges (n + 1) tris').card : ℤ) +
              (tris'.length : ℤ) = 2) ∧
          (IsCombDisk2 n tris →
            IsCombDisk2 (n + 1) tris' ∧
            ∀ e' : Finset (Fin (n + 1)),
              e' ∈ surf2BdryEdges (n + 1) tris' ↔
                ∃ e ∈ surf2BdryEdges n tris, e' = e.image Fin.castSucc)
      let SdState := fun (M₀ : ZHCombMan3)
          (ι₀ : (Fin M₀.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
          (sOf₀ : Fin M₀.n → Finset (Fin K'.n)) =>
        IsFC1CombMan3 M₀ ∧
        Set.InjOn ι₀ M₀.carrier ∧
        ι₀ '' M₀.carrier = K'.carrier ∧
        Function.Injective sOf₀ ∧
        (∀ q : Fin M₀.n,
          (sOf₀ q).Nonempty ∧
          (∃ t₀ ∈ K'.tets, sOf₀ q ⊆ zhTetFinset t₀) ∧
          ι₀ (Pi.single q (1 : ℝ)) = simpBarycenter K'.n (sOf₀ q)) ∧
        (∀ z : Fin K'.n, ∃ q : Fin M₀.n, sOf₀ q = ({z} : Finset (Fin K'.n))) ∧
        (∀ τ ∈ M₀.tets, ∃ t₀ ∈ K'.tets, ∀ q ∈ zhTetFinset τ, sOf₀ q ⊆ zhTetFinset t₀) ∧
        (∀ F : Finset (Fin M₀.n),
          M₀.isBdryFace F ↔
            ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧
              F.image sOf₀ = f.image (fun z => ({z} : Finset (Fin K'.n))))
      RelabelProp →
      TriSubProp →
      IsFC1CombMan3 K' →
      SdState M ι sOf →
      t ∈ K'.tets →
      zhTetFinset t ∉ Set.range sOf →
      (∃ τ₀ ∈ M.tets,
        (zhTetFinset τ₀).image sOf =
          (zhTetFinset t).image (fun z => ({z} : Finset (Fin K'.n)))) →
      ∃ (M' : ZHCombMan3)
        (ι' : (Fin M'.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
        (sOf' : Fin M'.n → Finset (Fin K'.n)),
        SdState M' ι' sOf' ∧
        Set.range sOf' = insert (zhTetFinset t) (Set.range sOf) ∧
        (∀ S : Finset (Finset (Fin K'.n)),
          (∃ τ' ∈ M'.tets, (zhTetFinset τ').image sOf' = S) ↔
            ((S ≠ (zhTetFinset t).image (fun z => ({z} : Finset (Fin K'.n))) ∧
              ∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S) ∨
             (∃ v ∈ zhTetFinset t,
              S = insert (zhTetFinset t)
                (((zhTetFinset t).erase v).image (fun z => ({z} : Finset (Fin K'.n))))))) :=
by
  intro K' M ι sOf t RelabelProp TriSubProp SdState
    hRelabel hTriSub hFC1_K' hState ht ht_notRange hEx_τ₀
  obtain ⟨τ₀, hτ₀, hτ₀_img⟩ := hEx_τ₀
  obtain ⟨hFC1_M, hInj_ι, hCarr_ι, hInj_sOf, hsOf_props, hsOf_sing, hTetSub, hBdryState⟩ := hState
  obtain ⟨_hNeM, hNodupM, hCard4M, hCoverM, hMultM, hOrientM, hLinksM⟩ := hFC1_M
  have ht_card4 : (zhTetFinset t).card = 4 := hFC1_K'.2.2.1 t ht
  have hτ₀_card4 : (zhTetFinset τ₀).card = 4 := hCard4M τ₀ hτ₀
  have hNodupTets : M.tets.Nodup := List.Nodup.of_map zhTetFinset hNodupM
  have hFinsetInj : ∀ τ₁ ∈ M.tets, ∀ τ₂ ∈ M.tets, zhTetFinset τ₁ = zhTetFinset τ₂ → τ₁ = τ₂ :=
    fun τ₁ h₁ τ₂ h₂ hEq => (List.nodup_map_iff_inj_on hNodupTets).mp hNodupM τ₁ h₁ τ₂ h₂ hEq

  let m : Fin (M.n + 1) := Fin.last M.n
  let a₀ : Fin M.n := τ₀.1
  let a₁ : Fin M.n := τ₀.2.1
  let a₂ : Fin M.n := τ₀.2.2.1
  let a₃ : Fin M.n := τ₀.2.2.2
  let emit : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) →
      List (Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)) :=
    fun τ =>
      if τ = τ₀ then
        [fc1iMapTet4 (fc1iRepVert a₀) τ₀,
         fc1iMapTet4 (fc1iRepVert a₁) τ₀,
         fc1iMapTet4 (fc1iRepVert a₂) τ₀,
         fc1iMapTet4 (fc1iRepVert a₃) τ₀]
      else
        [fc1iMapTet4 Fin.castSucc τ]
  let tets' : List (Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)) :=
    M.tets.flatMap emit
  let M' : ZHCombMan3 := { n := M.n + 1, tets := tets' }
  let idx : Fin 4 → Fin M.n := ![a₀, a₁, a₂, a₃]

  have hIdxImg : (Finset.univ : Finset (Fin 4)).image idx = zhTetFinset τ₀ := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, zhTetFinset,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [idx, a₀, a₁, a₂, a₃]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩

  have hInjIdx : Function.Injective idx := by
    have hCardEq : ((Finset.univ : Finset (Fin 4)).image idx).card =
        (Finset.univ : Finset (Fin 4)).card := by
      rw [hIdxImg, hτ₀_card4]; rfl
    have hInjOn := Finset.injOn_of_card_image_eq hCardEq
    exact fun i j hij => hInjOn (Finset.mem_univ i) (Finset.mem_univ j) hij

  have ha01 : a₀ ≠ a₁ := fun h => absurd (hInjIdx (show idx 0 = idx 1 from h)) (by decide)
  have ha02 : a₀ ≠ a₂ := fun h => absurd (hInjIdx (show idx 0 = idx 2 from h)) (by decide)
  have ha03 : a₀ ≠ a₃ := fun h => absurd (hInjIdx (show idx 0 = idx 3 from h)) (by decide)
  have ha12 : a₁ ≠ a₂ := fun h => absurd (hInjIdx (show idx 1 = idx 2 from h)) (by decide)
  have ha13 : a₁ ≠ a₃ := fun h => absurd (hInjIdx (show idx 1 = idx 3 from h)) (by decide)
  have ha23 : a₂ ≠ a₃ := fun h => absurd (hInjIdx (show idx 2 = idx 3 from h)) (by decide)

  have ha0_mem : a₀ ∈ zhTetFinset τ₀ := by simp [zhTetFinset, a₀]
  have ha1_mem : a₁ ∈ zhTetFinset τ₀ := by simp [zhTetFinset, a₁]
  have ha2_mem : a₂ ∈ zhTetFinset τ₀ := by simp [zhTetFinset, a₂]
  have ha3_mem : a₃ ∈ zhTetFinset τ₀ := by simp [zhTetFinset, a₃]

  have hMapFinset : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
      (τ : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 g τ) = (zhTetFinset τ).image g := by
    intro m₁ m₂ g τ
    simp only [zhTetFinset, fc1iMapTet4, Finset.image_insert, Finset.image_singleton]

  have hInjCast : Function.Injective (Fin.castSucc : Fin M.n → Fin (M.n + 1)) :=
    Fin.castSucc_injective M.n

  have hInjRep : ∀ target : Fin M.n, Function.Injective (fc1iRepVert target) := by
    intro target x y hEq
    unfold fc1iRepVert at hEq
    split_ifs at hEq with hx hy hy
    · rw [hx, hy]
    · exact absurd hEq.symm (Fin.castSucc_ne_last y)
    · exact absurd hEq (Fin.castSucc_ne_last x)
    · exact Fin.castSucc_inj.mp hEq

  have hLastMemRep : ∀ (s : Finset (Fin M.n)) (target : Fin M.n),
      m ∈ s.image (fc1iRepVert target) ↔ target ∈ s := by
    intro s target
    simp only [Finset.mem_image, fc1iRepVert, m]
    constructor
    · rintro ⟨x, hx, hEq⟩
      split_ifs at hEq with hxt
      · exact hxt ▸ hx
      · exact absurd hEq (Fin.castSucc_ne_last x)
    · intro ht_s
      exact ⟨target, ht_s, by simp⟩

  have hLastNotMemCast : ∀ (s : Finset (Fin M.n)), m ∉ s.image Fin.castSucc := by
    intro s hmem
    rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
    exact Fin.castSucc_ne_last x hx

  have hCastMemCast : ∀ (s : Finset (Fin M.n)) (u : Fin M.n),
      Fin.castSucc u ∈ s.image Fin.castSucc ↔ u ∈ s :=
    fun s u => hInjCast.mem_finset_image

  have hCastMemRep : ∀ (s : Finset (Fin M.n)) (target u : Fin M.n),
      Fin.castSucc u ∈ s.image (fc1iRepVert target) ↔ (u ∈ s ∧ u ≠ target) := by
    intro s target u
    simp only [Finset.mem_image, fc1iRepVert]
    constructor
    · rintro ⟨x, hx, hEq⟩
      split_ifs at hEq with hxt
      · exact absurd hEq.symm (Fin.castSucc_ne_last u)
      · have hxu : x = u := Fin.castSucc_inj.mp hEq
        exact ⟨hxu ▸ hx, hxu ▸ hxt⟩
    · rintro ⟨hu, hne⟩
      exact ⟨u, hu, if_neg hne⟩

  
  
  
  have hC1 : M'.tets ≠ [] := by
    change tets' ≠ []
    intro hNil
    have hMem : fc1iMapTet4 (fc1iRepVert a₀) τ₀ ∈ tets' :=
      List.mem_flatMap.mpr ⟨τ₀, hτ₀, by simp [emit]⟩
    rw [hNil] at hMem
    cases hMem

  have hC3 : ∀ t' ∈ M'.tets, (zhTetFinset t').card = 4 := by
    intro t' ht'
    rcases List.mem_flatMap.mp ht' with ⟨τ, hτ, ht'_emit⟩
    by_cases hτ_eq : τ = τ₀
    · subst τ
      simp only [emit, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_emit
      rcases ht'_emit with rfl | rfl | rfl | rfl <;>
        rw [hMapFinset, Finset.card_image_of_injective _ (hInjRep _), hτ₀_card4]
    · simp only [emit, hτ_eq, ↓reduceIte, List.mem_singleton] at ht'_emit
      subst ht'_emit
      rw [hMapFinset, Finset.card_image_of_injective _ hInjCast, hCard4M τ hτ]

  have hC4 : ∀ v' : Fin M'.n, ∃ t' ∈ M'.tets, v' ∈ zhTetFinset t' := by
    intro v'
    refine Fin.lastCases ?_ (fun i => ?_) v'
    · refine ⟨fc1iMapTet4 (fc1iRepVert a₀) τ₀,
        List.mem_flatMap.mpr ⟨τ₀, hτ₀, by simp [emit]⟩, ?_⟩
      rw [hMapFinset]
      exact (hLastMemRep _ a₀).mpr ha0_mem
    · obtain ⟨τ, hτ, hi⟩ := hCoverM i
      by_cases hτ_eq : τ = τ₀
      · subst hτ_eq
        by_cases hi0 : i = a₀
        · subst i
          refine ⟨fc1iMapTet4 (fc1iRepVert a₁) τ,
            List.mem_flatMap.mpr ⟨τ, hτ, by simp [emit]⟩, ?_⟩
          rw [hMapFinset]
          exact (hCastMemRep _ a₁ a₀).mpr ⟨hi, ha01⟩
        · refine ⟨fc1iMapTet4 (fc1iRepVert a₀) τ,
            List.mem_flatMap.mpr ⟨τ, hτ, by simp [emit]⟩, ?_⟩
          rw [hMapFinset]
          exact (hCastMemRep _ a₀ i).mpr ⟨hi, hi0⟩
      · refine ⟨fc1iMapTet4 Fin.castSucc τ,
          List.mem_flatMap.mpr ⟨τ, hτ, by simp [emit, hτ_eq]⟩, ?_⟩
        rw [hMapFinset]
        exact Finset.mem_image_of_mem Fin.castSucc hi

  have hPairwiseOfNodup : ∀ {α : Type} [DecidableEq α] {L : List α} {R : α → α → Prop},
      L.Nodup → (∀ x ∈ L, ∀ y ∈ L, x ≠ y → R x y) → List.Pairwise R L := by
    intro α _ L R
    induction L with
    | nil => intro _ _; exact List.Pairwise.nil
    | cons x xs ih =>
        rw [List.nodup_cons, List.pairwise_cons]
        rintro ⟨hx_not, hnd⟩ hR
        exact ⟨fun y hy => hR x List.mem_cons_self y (List.mem_cons_of_mem x hy)
            (fun hEq => hx_not (hEq ▸ hy)),
          ih hnd (fun u hu v hv huv =>
            hR u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv) huv)⟩

  have hRepSetNe : ∀ {q₁ q₂ : Fin M.n}, q₁ ∈ zhTetFinset τ₀ → q₁ ≠ q₂ →
      (zhTetFinset τ₀).image (fc1iRepVert q₁) ≠ (zhTetFinset τ₀).image (fc1iRepVert q₂) := by
    intro q₁ q₂ hq₁ hne hEq
    have hIn₂ : Fin.castSucc q₁ ∈ (zhTetFinset τ₀).image (fc1iRepVert q₂) :=
      (hCastMemRep _ q₂ q₁).mpr ⟨hq₁, hne⟩
    rw [← hEq] at hIn₂
    exact ((hCastMemRep _ q₁ q₁).mp hIn₂).2 rfl

  have hC2 : (M'.tets.map zhTetFinset).Nodup := by
    change (tets'.map zhTetFinset).Nodup
    rw [List.map_flatMap]
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro τ _
      by_cases hτ_eq : τ = τ₀
      · subst τ
        simp only [emit, ↓reduceIte, List.map_cons, List.map_nil, hMapFinset,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or]
        exact ⟨⟨hRepSetNe ha0_mem ha01, hRepSetNe ha0_mem ha02, hRepSetNe ha0_mem ha03⟩,
          ⟨hRepSetNe ha1_mem ha12, hRepSetNe ha1_mem ha13⟩,
          ⟨hRepSetNe ha2_mem ha23, not_false⟩⟩
      · simp [emit, hτ_eq]
    · refine hPairwiseOfNodup hNodupTets (fun τ₁ hτ₁ τ₂ hτ₂ hne => ?_)
      rw [Function.onFun, List.disjoint_left]
      intro S hS₁ hS₂
      have hMemM : ∀ τ : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
          S ∈ (emit τ).map zhTetFinset → (m ∈ S ↔ τ = τ₀) := by
        intro τ hS
        by_cases hτ_eq : τ = τ₀
        · subst hτ_eq
          simp only [emit, ↓reduceIte, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false, hMapFinset, iff_true] at hS ⊢
          rcases hS with rfl | rfl | rfl | rfl
          · exact (hLastMemRep _ a₀).mpr ha0_mem
          · exact (hLastMemRep _ a₁).mpr ha1_mem
          · exact (hLastMemRep _ a₂).mpr ha2_mem
          · exact (hLastMemRep _ a₃).mpr ha3_mem
        · simp only [emit, hτ_eq, ↓reduceIte, List.map_cons, List.map_nil,
            List.mem_singleton, hMapFinset] at hS
          subst hS
          exact ⟨fun hm => absurd hm (hLastNotMemCast _), fun h => absurd h hτ_eq⟩
      by_cases hmS : m ∈ S
      · exact hne (((hMemM τ₁ hS₁).mp hmS).trans ((hMemM τ₂ hS₂).mp hmS).symm)
      · have hne₁ : τ₁ ≠ τ₀ := fun h => hmS ((hMemM τ₁ hS₁).mpr h)
        have hne₂ : τ₂ ≠ τ₀ := fun h => hmS ((hMemM τ₂ hS₂).mpr h)
        simp only [emit, hne₁, ↓reduceIte, List.map_cons, List.map_nil,
          List.mem_singleton, hMapFinset] at hS₁
        simp only [emit, hne₂, ↓reduceIte, List.map_cons, List.map_nil,
          List.mem_singleton, hMapFinset] at hS₂
        have hFinEq : zhTetFinset τ₁ = zhTetFinset τ₂ :=
          Finset.image_injective hInjCast (hS₁.symm.trans hS₂)
        exact hne (hFinsetInj τ₁ hτ₁ τ₂ hτ₂ hFinEq)

  let preSet : Finset (Fin (M.n + 1)) → Finset (Fin M.n) :=
    fun s' => Finset.univ.filter (fun u : Fin M.n => Fin.castSucc u ∈ s')

  have hPreImageErase : ∀ s' : Finset (Fin (M.n + 1)),
      (preSet s').image Fin.castSucc = s'.erase m := by
    intro s'
    dsimp only [m]
    ext v'
    refine Fin.lastCases ?_ (fun u => ?_) v'
    · simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
      exact hLastNotMemCast _
    · simp only [preSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq, Fin.castSucc_ne_last, not_false_eq_true, true_and]
      exact ⟨fun ⟨w, hw, hEq⟩ => Fin.castSucc_inj.mp hEq ▸ hw, fun hu => ⟨u, hu, rfl⟩⟩

  have hFilterFlatMapOne : ∀ {α β : Type} (L : List α) (h : α → List β)
      (p' : β → Bool) (q : α → Bool),
      (∀ x ∈ L, ((h x).filter p').length = if q x = true then 1 else 0) →
      ((L.flatMap h).filter p').length = (L.filter q).length := by
    intro α β L h p' q
    induction L with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro hlen
        rw [List.flatMap_cons, List.filter_append, List.length_append,
          hlen x List.mem_cons_self,
          ih (fun y hy => hlen y (List.mem_cons_of_mem x hy)),
          List.filter_cons]
        (cases q x <;> simp); omega

  have hFilterFlatMapZero : ∀ {α β : Type} (L : List α) (h : α → List β) (p' : β → Bool),
      (∀ x ∈ L, ((h x).filter p').length = 0) →
      ((L.flatMap h).filter p').length = 0 := by
    intro α β L h p'
    induction L with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro hlen
        rw [List.flatMap_cons, List.filter_append, List.length_append,
          hlen x List.mem_cons_self,
          ih (fun y hy => hlen y (List.mem_cons_of_mem x hy))]

  have hFilterFlatMapUniqueTwo : ∀ {α β : Type} [DecidableEq α] (L : List α) (h : α → List β)
      (p' : β → Bool) (x₀ : α),
      L.Nodup → x₀ ∈ L → ((h x₀).filter p').length = 2 →
      (∀ x ∈ L, x ≠ x₀ → ((h x).filter p').length = 0) →
      ((L.flatMap h).filter p').length = 2 := by
    intro α β _ L h p' x₀
    induction L with
    | nil => intro _ hx₀; cases hx₀
    | cons x xs ih =>
        rw [List.nodup_cons]
        rintro ⟨hx_not_mem, hnd_xs⟩ hx₀ htwo hzero
        rw [List.flatMap_cons, List.filter_append, List.length_append]
        rcases List.mem_cons.mp hx₀ with rfl | hx₀_xs
        · have hz_xs : ((xs.flatMap h).filter p').length = 0 :=
            hFilterFlatMapZero xs h p' (fun y hy =>
              hzero y (List.mem_cons_of_mem x₀ hy) (fun hEq => hx_not_mem (hEq ▸ hy)))
          omega
        · have hx_ne : x ≠ x₀ := fun hEq => hx_not_mem (hEq ▸ hx₀_xs)
          have hz_x : ((h x).filter p').length = 0 := hzero x List.mem_cons_self hx_ne
          have htwo_xs : ((xs.flatMap h).filter p').length = 2 :=
            ih hnd_xs hx₀_xs htwo (fun y hy hne => hzero y (List.mem_cons_of_mem x hy) hne)
          omega

  have hBranchNotMem : ∀ (f' : Finset (Fin (M.n + 1))),
      f'.card = 3 → m ∉ f' →
      (preSet f').image Fin.castSucc = f' ∧
      (preSet f').card = 3 ∧
      (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length =
        (M.tets.filter (fun τ => decide (preSet f' ⊆ zhTetFinset τ))).length := by
    intro f' hf'3 hm
    let f := preSet f'
    have hf_img : f.image Fin.castSucc = f' := by
      dsimp only [f]
      rw [hPreImageErase, Finset.erase_eq_of_notMem hm]
    have hf3 : f.card = 3 := by
      have hci := Finset.card_image_of_injective f hInjCast
      rw [hf_img] at hci
      exact hci.symm.trans hf'3
    refine ⟨hf_img, hf3, ?_⟩
    refine hFilterFlatMapOne M.tets emit
      (fun t' => decide (f' ⊆ zhTetFinset t'))
      (fun τ => decide (f ⊆ zhTetFinset τ)) (fun τ _ => ?_)
    by_cases hτ_eq : τ = τ₀
    · subst hτ_eq
      have hSubIff : ∀ k : Fin 4,
          f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert (idx k)) τ) ↔
            (f ⊆ zhTetFinset τ ∧ idx k ∉ f) := by
        intro k
        rw [← hf_img, hMapFinset]
        constructor
        · intro hsub
          refine ⟨fun u hu => ?_, fun hk_in => ?_⟩
          · exact ((hCastMemRep _ (idx k) u).mp (hsub (Finset.mem_image_of_mem _ hu))).1
          · exact ((hCastMemRep _ (idx k) (idx k)).mp (hsub (Finset.mem_image_of_mem _ hk_in))).2 rfl
        · rintro ⟨hf_sub, hk_not⟩ w' hw'
          rcases Finset.mem_image.mp hw' with ⟨u, hu, rfl⟩
          exact (hCastMemRep _ (idx k) u).mpr ⟨hf_sub hu, fun hEq => hk_not (hEq ▸ hu)⟩
      by_cases hf_sub : f ⊆ zhTetFinset τ
      · have hSdiffCard : (zhTetFinset τ \ f).card = 1 := by
          have hcs := Finset.card_sdiff_add_card_eq_card hf_sub
          rw [hf3, hτ₀_card4] at hcs
          omega
        rcases Finset.card_eq_one.mp hSdiffCard with ⟨u₀, hu₀_eq⟩
        have hu₀_mem : u₀ ∈ (Finset.univ : Finset (Fin 4)).image idx := by
          rw [hIdxImg]
          exact (Finset.mem_sdiff.mp (hu₀_eq ▸ Finset.mem_singleton_self u₀)).1
        rcases Finset.mem_image.mp hu₀_mem with ⟨k₀, _, rfl⟩
        have hDecK : ∀ k : Fin 4,
            decide (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert (idx k)) τ)) = decide (k = k₀) := by
          intro k
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hSubIff k]
          constructor
          · rintro ⟨_, hk_not⟩
            have hk_sd : idx k ∈ zhTetFinset τ \ f :=
              Finset.mem_sdiff.mpr ⟨hIdxImg ▸ Finset.mem_image_of_mem idx (Finset.mem_univ k), hk_not⟩
            rw [hu₀_eq, Finset.mem_singleton] at hk_sd
            exact hInjIdx hk_sd
          · rintro rfl
            have hk_not : idx k ∉ f :=
              (Finset.mem_sdiff.mp (hu₀_eq ▸ Finset.mem_singleton_self (idx k))).2
            exact ⟨hf_sub, hk_not⟩
        simp only [emit, ↓reduceIte, decide_eq_true hf_sub]
        change ([fc1iMapTet4 (fc1iRepVert (idx 0)) τ,
                 fc1iMapTet4 (fc1iRepVert (idx 1)) τ,
                 fc1iMapTet4 (fc1iRepVert (idx 2)) τ,
                 fc1iMapTet4 (fc1iRepVert (idx 3)) τ].filter
          (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1
        simp only [List.filter_cons, List.filter_nil, hDecK 0, hDecK 1, hDecK 2, hDecK 3]
        fin_cases k₀ <;> simp
      · have hDecFalse : ∀ k : Fin 4,
            decide (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert (idx k)) τ)) = false := by
          intro k
          rw [decide_eq_false_iff_not, hSubIff k]
          exact fun h => hf_sub h.1
        simp only [emit, ↓reduceIte, decide_eq_false hf_sub, Bool.false_eq_true]
        change ([fc1iMapTet4 (fc1iRepVert (idx 0)) τ,
                 fc1iMapTet4 (fc1iRepVert (idx 1)) τ,
                 fc1iMapTet4 (fc1iRepVert (idx 2)) τ,
                 fc1iMapTet4 (fc1iRepVert (idx 3)) τ].filter
          (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 0
        simp only [List.filter_cons, List.filter_nil,
          hDecFalse 0, hDecFalse 1, hDecFalse 2, hDecFalse 3, Bool.false_eq_true, ↓reduceIte]
        rfl
    · have hCastSubIff : f' ⊆ zhTetFinset (fc1iMapTet4 Fin.castSucc τ) ↔ f ⊆ zhTetFinset τ := by
        rw [← hf_img, hMapFinset]
        exact Finset.image_subset_image_iff hInjCast
      simp only [emit, hτ_eq, ↓reduceIte, List.filter_cons, List.filter_nil]
      by_cases hf_sub : f ⊆ zhTetFinset τ
      · simp [hCastSubIff.mpr hf_sub, hf_sub]
      · simp [mt hCastSubIff.mp hf_sub, hf_sub]

  have hBranchMem : ∀ (f' : Finset (Fin (M.n + 1))),
      f'.card = 3 → m ∈ f' →
      (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 0 ∨
      (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2 := by
    intro f' hf'3 hm
    let e := preSet f'
    have he_img : e.image Fin.castSucc = f'.erase m := hPreImageErase f'
    have hf'_eq : f' = insert m (e.image Fin.castSucc) := by
      rw [he_img, Finset.insert_erase hm]
    have he2 : e.card = 2 := by
      have hci := Finset.card_image_of_injective e hInjCast
      have her := Finset.card_erase_add_one hm
      rw [he_img] at hci
      omega
    have hSubChild : ∀ k : Fin 4,
        f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert (idx k)) τ₀) ↔
          (e ⊆ zhTetFinset τ₀ ∧ idx k ∉ e) := by
      intro k
      have hk_mem : idx k ∈ zhTetFinset τ₀ :=
        hIdxImg ▸ Finset.mem_image_of_mem idx (Finset.mem_univ k)
      rw [hf'_eq, hMapFinset, Finset.insert_subset_iff, hLastMemRep]
      constructor
      · rintro ⟨_, he_sub⟩
        refine ⟨fun u hu => ?_, fun hk_e => ?_⟩
        · exact ((hCastMemRep _ (idx k) u).mp (he_sub (Finset.mem_image_of_mem _ hu))).1
        · exact ((hCastMemRep _ (idx k) (idx k)).mp (he_sub (Finset.mem_image_of_mem _ hk_e))).2 rfl
      · rintro ⟨he_sub, hk_not⟩
        refine ⟨hk_mem, fun w' hw' => ?_⟩
        rcases Finset.mem_image.mp hw' with ⟨u, hu, rfl⟩
        exact (hCastMemRep _ (idx k) u).mpr ⟨he_sub hu, fun hEq => hk_not (hEq ▸ hu)⟩
    have hZeroOther : ∀ τ ∈ M.tets, τ ≠ τ₀ →
        ((emit τ).filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 0 := by
      intro τ _ hne
      have hNotSub : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 Fin.castSucc τ)) := by
        rw [hMapFinset]
        exact fun hsub => hLastNotMemCast _ (hsub hm)
      simp [emit, hne, hNotSub]
    by_cases he_sub : e ⊆ zhTetFinset τ₀
    · right
      have hSdiffCard : (zhTetFinset τ₀ \ e).card = 2 := by
        have hcs := Finset.card_sdiff_add_card_eq_card he_sub
        rw [he2, hτ₀_card4] at hcs
        omega
      rcases Finset.card_eq_two.mp hSdiffCard with ⟨u₁, u₂, hu₁₂, hu_eq⟩
      have hu₁_mem : u₁ ∈ (Finset.univ : Finset (Fin 4)).image idx := by
        rw [hIdxImg]
        exact (Finset.mem_sdiff.mp (hu_eq ▸ Finset.mem_insert_self u₁ {u₂})).1
      have hu₂_mem : u₂ ∈ (Finset.univ : Finset (Fin 4)).image idx := by
        rw [hIdxImg]
        exact (Finset.mem_sdiff.mp (hu_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))).1
      rcases Finset.mem_image.mp hu₁_mem with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp hu₂_mem with ⟨k₂, _, rfl⟩
      have hk₁₂ : k₁ ≠ k₂ := fun hEq => hu₁₂ (congrArg idx hEq)
      have hDecK : ∀ k : Fin 4,
          decide (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert (idx k)) τ₀)) =
            decide (k = k₁ ∨ k = k₂) := by
        intro k
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hSubChild k]
        constructor
        · rintro ⟨_, hk_not⟩
          have hk_sd : idx k ∈ zhTetFinset τ₀ \ e :=
            Finset.mem_sdiff.mpr ⟨hIdxImg ▸ Finset.mem_image_of_mem idx (Finset.mem_univ k), hk_not⟩
          rw [hu_eq, Finset.mem_insert, Finset.mem_singleton, hInjIdx.eq_iff, hInjIdx.eq_iff] at hk_sd
          exact hk_sd
        · intro hk_or
          have hk_sd : idx k ∈ zhTetFinset τ₀ \ e := by
            rw [hu_eq, Finset.mem_insert, Finset.mem_singleton]
            rcases hk_or with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          exact ⟨he_sub, (Finset.mem_sdiff.mp hk_sd).2⟩
      refine hFilterFlatMapUniqueTwo M.tets emit
        (fun t' => decide (f' ⊆ zhTetFinset t')) τ₀ hNodupTets hτ₀ ?_ hZeroOther
      simp only [emit, ↓reduceIte]
      change ([fc1iMapTet4 (fc1iRepVert (idx 0)) τ₀,
               fc1iMapTet4 (fc1iRepVert (idx 1)) τ₀,
               fc1iMapTet4 (fc1iRepVert (idx 2)) τ₀,
               fc1iMapTet4 (fc1iRepVert (idx 3)) τ₀].filter
        (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2
      simp only [List.filter_cons, List.filter_nil, hDecK 0, hDecK 1, hDecK 2, hDecK 3]
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hk₁₂ ⊢
    · left
      refine hFilterFlatMapZero M.tets emit (fun t' => decide (f' ⊆ zhTetFinset t')) (fun τ hτ => ?_)
      by_cases hτ_eq : τ = τ₀
      · subst hτ_eq
        have hDecFalse : ∀ k : Fin 4,
            decide (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert (idx k)) τ)) = false := by
          intro k
          rw [decide_eq_false_iff_not, hSubChild k]
          exact fun h => he_sub h.1
        simp only [emit, ↓reduceIte]
        change ([fc1iMapTet4 (fc1iRepVert (idx 0)) τ,
                 fc1iMapTet4 (fc1iRepVert (idx 1)) τ,
                 fc1iMapTet4 (fc1iRepVert (idx 2)) τ,
                 fc1iMapTet4 (fc1iRepVert (idx 3)) τ].filter
          (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 0
        simp only [List.filter_cons, List.filter_nil,
          hDecFalse 0, hDecFalse 1, hDecFalse 2, hDecFalse 3, Bool.false_eq_true, ↓reduceIte]
        rfl
      · exact hZeroOther τ hτ hτ_eq

  have hC5 : ∀ f' : Finset (Fin M'.n), f'.card = 3 → (∃ t' ∈ M'.tets, f' ⊆ zhTetFinset t') →
      (M'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
      (M'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2 := by
    intro f' hf'3 ⟨t'₀, ht'₀, hf'_sub⟩
    have hPos : 0 < (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨ht'₀, decide_eq_true hf'_sub⟩)
    by_cases hm : m ∈ f'
    · rcases hBranchMem f' hf'3 hm with h0 | h2
      · rw [h0] at hPos; cases hPos
      · exact Or.inr h2
    · obtain ⟨_, hf3, hLenEq⟩ := hBranchNotMem f' hf'3 hm
      rw [hLenEq] at hPos ⊢
      have hNeNil : M.tets.filter (fun τ => decide (preSet f' ⊆ zhTetFinset τ)) ≠ [] :=
        List.ne_nil_of_length_pos hPos
      obtain ⟨τ, hτ_filt⟩ := List.exists_mem_of_ne_nil _ hNeNil
      rw [List.mem_filter, decide_eq_true_eq] at hτ_filt
      exact hMultM (preSet f') hf3 ⟨τ, hτ_filt.1, hτ_filt.2⟩

  have hBdryIff : ∀ f' : Finset (Fin (M.n + 1)),
      M'.isBdryFace f' ↔ ∃ f : Finset (Fin M.n), M.isBdryFace f ∧ f' = f.image Fin.castSucc := by
    intro f'
    change (f'.card = 3 ∧ (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1) ↔ _
    constructor
    · rintro ⟨hf'3, hlen1⟩
      by_cases hm : m ∈ f'
      · rcases hBranchMem f' hf'3 hm with h0 | h2 <;> omega
      · obtain ⟨hf_img, hf3, hLenEq⟩ := hBranchNotMem f' hf'3 hm
        rw [hLenEq] at hlen1
        exact ⟨preSet f', ⟨hf3, hlen1⟩, hf_img.symm⟩
    · rintro ⟨f, ⟨hf3, hlen1_M⟩, rfl⟩
      have hf'3 : (f.image Fin.castSucc).card = 3 := by
        rw [Finset.card_image_of_injective f hInjCast, hf3]
      have hm : m ∉ f.image Fin.castSucc := hLastNotMemCast f
      have hPreEq : preSet (f.image Fin.castSucc) = f := by
        ext u
        simp [preSet, Fin.castSucc_inj]
      obtain ⟨_, _, hLenEq⟩ := hBranchNotMem (f.image Fin.castSucc) hf'3 hm
      rw [hPreEq] at hLenEq
      exact ⟨hf'3, hLenEq.trans hlen1_M⟩

  have hEvenInj : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      (g : α → β), Function.Injective g → ∀ (u v w x y z : α),
      zhEvenCycle3 (g u) (g v) (g w) (g x) (g y) (g z) = zhEvenCycle3 u v w x y z := by
    intro α β _ _ g hg u v w x y z
    unfold zhEvenCycle3
    simp only [hg.eq_iff]

  have hMapOri : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂), Function.Injective g →
      ∀ (τ : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁) (x y z : Fin m₁),
        zhTetHasOrientedFace (fc1iMapTet4 g τ) (g x) (g y) (g z) =
          zhTetHasOrientedFace τ x y z := by
    intro m₁ m₂ g hg τ x y z
    unfold zhTetHasOrientedFace fc1iMapTet4
    rw [hEvenInj g hg, hEvenInj g hg, hEvenInj g hg, hEvenInj g hg]

  have hEvenSet : ∀ {α : Type} [DecidableEq α] (p q r x y z : α),
      zhEvenCycle3 p q r x y z = true → ({x, y, z} : Finset α) = {p, q, r} := by
    intro α _ p q r x y z h
    unfold zhEvenCycle3 at h
    rw [decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rfl
    · ext w; simp; tauto
    · ext w; simp; tauto

  have hOriSub : ∀ {m₂ : ℕ} (τ : Fin m₂ × Fin m₂ × Fin m₂ × Fin m₂) (x y z : Fin m₂),
      zhTetHasOrientedFace τ x y z = true →
      ({x, y, z} : Finset (Fin m₂)) ⊆ zhTetFinset τ := by
    intro m₂ τ x y z hOri
    unfold zhTetHasOrientedFace at hOri
    simp only [Bool.or_eq_true] at hOri
    rcases hOri with ((h1 | h2) | h3) | h4
    · rw [hEvenSet _ _ _ _ _ _ h1]
      intro w hw; simp [zhTetFinset] at hw ⊢; tauto
    · rw [hEvenSet _ _ _ _ _ _ h2]
      intro w hw; simp [zhTetFinset] at hw ⊢; tauto
    · rw [hEvenSet _ _ _ _ _ _ h3]
      intro w hw; simp [zhTetFinset] at hw ⊢; tauto
    · rw [hEvenSet _ _ _ _ _ _ h4]
      intro w hw; simp [zhTetFinset] at hw ⊢; tauto

  have hStdOrient : ∀ (k₁ k₂ : Fin 4) (p q r : Fin 5),
      k₁ ≠ k₂ →
      ¬ (zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert k₁) ((0 : Fin 4), 1, 2, 3)) p q r = true ∧
         zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert k₂) ((0 : Fin 4), 1, 2, 3)) p q r = true) := by
    decide

  have hC6 : ∀ t₁ ∈ M'.tets, ∀ t₂ ∈ M'.tets, t₁ ≠ t₂ → ∀ x y z : Fin M'.n,
      ¬ (zhTetHasOrientedFace t₁ x y z = true ∧ zhTetHasOrientedFace t₂ x y z = true) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂ x y z ⟨hO₁, hO₂⟩
    have hxyz_sub₁ := hOriSub t₁ x y z hO₁
    have hxyz_sub₂ := hOriSub t₂ x y z hO₂
    rcases List.mem_flatMap.mp ht₁ with ⟨p₁, hp₁, ht₁_emit⟩
    rcases List.mem_flatMap.mp ht₂ with ⟨p₂, hp₂, ht₂_emit⟩
    by_cases hp : p₁ = p₂
    · subst hp
      by_cases hp_eq : p₁ = τ₀
      · subst p₁
        have hEmitIdx : ∀ τ' ∈ emit τ₀, ∃ k : Fin 4, τ' = fc1iMapTet4 (fc1iRepVert (idx k)) τ₀ := by
          intro τ' hτ'
          simp only [emit, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ'
          rcases hτ' with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        rcases hEmitIdx t₁ ht₁_emit with ⟨k₁, rfl⟩
        rcases hEmitIdx t₂ ht₂_emit with ⟨k₂, rfl⟩
        have hk₁₂ : k₁ ≠ k₂ := fun hEq => ht₁₂ (hEq ▸ rfl)
        let idx5 : Fin 5 → Fin (M.n + 1) := Fin.lastCases m (fun k : Fin 4 => Fin.castSucc (idx k))
        have hInjIdx5 : Function.Injective idx5 := by
          intro u v
          refine Fin.lastCases ?_ (fun ku => ?_) u <;> refine Fin.lastCases ?_ (fun kv => ?_) v
          · intro _; rfl
          · intro huv
            simp only [idx5, Fin.lastCases_last, Fin.lastCases_castSucc, m] at huv
            exact absurd huv.symm (Fin.castSucc_ne_last _)
          · intro huv
            simp only [idx5, Fin.lastCases_castSucc, Fin.lastCases_last, m] at huv
            exact absurd huv (Fin.castSucc_ne_last _)
          · intro huv
            simp only [idx5, Fin.lastCases_castSucc] at huv
            exact congrArg Fin.castSucc (hInjIdx (Fin.castSucc_inj.mp huv))
        have hRepComm : ∀ (k j : Fin 4),
            fc1iRepVert (idx k) (idx j) = idx5 (fc1iRepVert k j) := by
          intro k j
          by_cases hjk : j = k
          · subst hjk
            simp only [fc1iRepVert, ↓reduceIte, idx5, Fin.lastCases_last, m]
          · have hne : idx j ≠ idx k := fun h => hjk (hInjIdx h)
            simp [fc1iRepVert, hjk, hne, idx5]
        have hChildFactor : ∀ k : Fin 4,
            fc1iMapTet4 (fc1iRepVert (idx k)) τ₀ =
              fc1iMapTet4 idx5 (fc1iMapTet4 (fc1iRepVert k) ((0 : Fin 4), 1, 2, 3)) := by
          intro k
          change (fc1iRepVert (idx k) (idx 0), fc1iRepVert (idx k) (idx 1),
                  fc1iRepVert (idx k) (idx 2), fc1iRepVert (idx k) (idx 3)) = _
          rw [hRepComm, hRepComm, hRepComm, hRepComm]
          rfl
        rw [hChildFactor k₁, hMapFinset] at hxyz_sub₁
        have hx_in : x ∈ (zhTetFinset (fc1iMapTet4 (fc1iRepVert k₁) ((0 : Fin 4), 1, 2, 3))).image idx5 :=
          hxyz_sub₁ (by simp)
        have hy_in : y ∈ (zhTetFinset (fc1iMapTet4 (fc1iRepVert k₁) ((0 : Fin 4), 1, 2, 3))).image idx5 :=
          hxyz_sub₁ (by simp)
        have hz_in : z ∈ (zhTetFinset (fc1iMapTet4 (fc1iRepVert k₁) ((0 : Fin 4), 1, 2, 3))).image idx5 :=
          hxyz_sub₁ (by simp)
        rcases Finset.mem_image.mp hx_in with ⟨p₅, _, hp₅⟩
        rcases Finset.mem_image.mp hy_in with ⟨q₅, _, hq₅⟩
        rcases Finset.mem_image.mp hz_in with ⟨r₅, _, hr₅⟩
        have hOb₁ : zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert (idx k₁)) τ₀)
            (idx5 p₅) (idx5 q₅) (idx5 r₅) = true := by
          rw [hp₅, hq₅, hr₅]; exact hO₁
        have hOb₂ : zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert (idx k₂)) τ₀)
            (idx5 p₅) (idx5 q₅) (idx5 r₅) = true := by
          rw [hp₅, hq₅, hr₅]; exact hO₂
        rw [hChildFactor k₁, hMapOri idx5 hInjIdx5] at hOb₁
        rw [hChildFactor k₂, hMapOri idx5 hInjIdx5] at hOb₂
        exact hStdOrient k₁ k₂ p₅ q₅ r₅ hk₁₂ ⟨hOb₁, hOb₂⟩
      · simp only [emit, hp_eq, ↓reduceIte, List.mem_singleton] at ht₁_emit ht₂_emit
        exact ht₁₂ (ht₁_emit.trans ht₂_emit.symm)
    · have hm_not : m ∉ ({x, y, z} : Finset (Fin (M.n + 1))) := by
        intro hm_in
        by_cases hp₁_eq : p₁ = τ₀
        · have hp₂_ne : p₂ ≠ τ₀ := fun h => hp (hp₁_eq.trans h.symm)
          simp only [emit, hp₂_ne, ↓reduceIte, List.mem_singleton] at ht₂_emit
          subst ht₂_emit
          rw [hMapFinset] at hxyz_sub₂
          exact hLastNotMemCast _ (hxyz_sub₂ hm_in)
        · simp only [emit, hp₁_eq, ↓reduceIte, List.mem_singleton] at ht₁_emit
          subst ht₁_emit
          rw [hMapFinset] at hxyz_sub₁
          exact hLastNotMemCast _ (hxyz_sub₁ hm_in)
      have hExCast : ∀ w' : Fin (M.n + 1), w' ≠ m → ∃ u : Fin M.n, w' = Fin.castSucc u := by
        intro w'
        refine Fin.lastCases ?_ (fun u _ => ⟨u, rfl⟩) w'
        intro hne; exact absurd rfl hne
      rcases hExCast x (fun hEq => hm_not (by simp [hEq])) with ⟨x₀, rfl⟩
      rcases hExCast y (fun hEq => hm_not (by simp [hEq])) with ⟨y₀, rfl⟩
      rcases hExCast z (fun hEq => hm_not (by simp [hEq])) with ⟨z₀, rfl⟩
      have hPullCast : ∀ (p : Fin M.n × Fin M.n × Fin M.n × Fin M.n)
          (τ' : Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)),
          τ' ∈ emit p →
          ({Fin.castSucc x₀, Fin.castSucc y₀, Fin.castSucc z₀} : Finset (Fin (M.n + 1))) ⊆
            zhTetFinset τ' →
          zhTetHasOrientedFace τ' (Fin.castSucc x₀) (Fin.castSucc y₀) (Fin.castSucc z₀) = true →
          zhTetHasOrientedFace p x₀ y₀ z₀ = true := by
        intro p τ' hτ' hsub hOri
        by_cases hp_eq : p = τ₀
        · subst hp_eq
          have hForTarget : ∀ target : Fin M.n,
              ({Fin.castSucc x₀, Fin.castSucc y₀, Fin.castSucc z₀} : Finset (Fin (M.n + 1))) ⊆
                zhTetFinset (fc1iMapTet4 (fc1iRepVert target) p) →
              zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert target) p)
                (Fin.castSucc x₀) (Fin.castSucc y₀) (Fin.castSucc z₀) = true →
              zhTetHasOrientedFace p x₀ y₀ z₀ = true := by
            intro target hsub_t hOri_t
            rw [hMapFinset] at hsub_t
            have hx_t : fc1iRepVert target x₀ = Fin.castSucc x₀ :=
              if_neg ((hCastMemRep _ target x₀).mp (hsub_t (by simp))).2
            have hy_t : fc1iRepVert target y₀ = Fin.castSucc y₀ :=
              if_neg ((hCastMemRep _ target y₀).mp (hsub_t (by simp))).2
            have hz_t : fc1iRepVert target z₀ = Fin.castSucc z₀ :=
              if_neg ((hCastMemRep _ target z₀).mp (hsub_t (by simp))).2
            rw [← hx_t, ← hy_t, ← hz_t, hMapOri (fc1iRepVert target) (hInjRep target)] at hOri_t
            exact hOri_t
          simp only [emit, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ'
          rcases hτ' with rfl | rfl | rfl | rfl
          · exact hForTarget a₀ hsub hOri
          · exact hForTarget a₁ hsub hOri
          · exact hForTarget a₂ hsub hOri
          · exact hForTarget a₃ hsub hOri
        · simp only [emit, hp_eq, ↓reduceIte, List.mem_singleton] at hτ'
          subst hτ'
          rw [hMapOri Fin.castSucc hInjCast] at hOri
          exact hOri
      exact hOrientM p₁ hp₁ p₂ hp₂ hp x₀ y₀ z₀
        ⟨hPullCast p₁ t₁ ht₁_emit hxyz_sub₁ hO₁, hPullCast p₂ t₂ ht₂_emit hxyz_sub₂ hO₂⟩

  
  
  
  let isSph : ∀ (k : ℕ), List (Finset (Fin k)) → Prop := fun k T =>
    IsClosedCombSurf2 k T ∧
    IsSimpleGraphConn (surf2Verts k T) T ∧
    ((surf2Verts k T).card : ℤ) - ((surf2Edges k T).card : ℤ) + (T.length : ℤ) = 2
  let lkM : Fin M.n → List (Finset (Fin M.n)) := fun v =>
    (M.tets.filter (fun τ => decide (v ∈ zhTetFinset τ))).map (fun τ => zhTetFinset τ \ {v})
  let lkM' : Fin (M.n + 1) → List (Finset (Fin (M.n + 1))) := fun v' =>
    (tets'.filter (fun t' => decide (v' ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {v'})

  have hFlatMapUnique : ∀ {α β : Type} [DecidableEq α] (L : List α) (G : α → List β) (x₀ : α),
      L.Nodup → x₀ ∈ L → (∀ x ∈ L, x ≠ x₀ → G x = []) → L.flatMap G = G x₀ := by
    intro α β _ L G x₀
    induction L with
    | nil => intro _ hx; cases hx
    | cons x xs ih =>
        rw [List.nodup_cons]
        rintro ⟨hx_not, hnd⟩ hx₀ hzero
        rw [List.flatMap_cons]
        rcases List.mem_cons.mp hx₀ with rfl | hx₀_xs
        · have hRest : xs.flatMap G = [] :=
            List.flatMap_eq_nil_iff.mpr (fun y hy =>
              hzero y (List.mem_cons_of_mem x₀ hy) (fun hEq => hx_not (hEq ▸ hy)))
          rw [hRest, List.append_nil]
        · have hx_ne : x ≠ x₀ := fun hEq => hx_not (hEq ▸ hx₀_xs)
          rw [hzero x List.mem_cons_self hx_ne, List.nil_append]
          exact ih hnd hx₀_xs (fun y hy hne => hzero y (List.mem_cons_of_mem x hy) hne)

  have hCastBack : ∀ τ ∈ M.tets, ∀ t' ∈ emit τ, ∀ i : Fin M.n,
      Fin.castSucc i ∈ zhTetFinset t' → i ∈ zhTetFinset τ := by
    intro τ _ t' ht' i hi
    by_cases hτ_eq : τ = τ₀
    · subst τ
      simp only [emit, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'
      rcases ht' with rfl | rfl | rfl | rfl <;>
        rw [hMapFinset, hCastMemRep] at hi <;> exact hi.1
    · simp only [emit, hτ_eq, ↓reduceIte, List.mem_singleton] at ht'
      subst ht'
      rw [hMapFinset, hCastMemCast] at hi
      exact hi

  have hC7 : ∀ v' : Fin M'.n,
      ((∀ f' : Finset (Fin M'.n), M'.isBdryFace f' → v' ∉ f') →
        IsClosedCombSurf2 M'.n (lkM' v') ∧
        IsSimpleGraphConn (surf2Verts M'.n (lkM' v')) (lkM' v') ∧
        ((surf2Verts M'.n (lkM' v')).card : ℤ) - ((surf2Edges M'.n (lkM' v')).card : ℤ) +
          ((lkM' v').length : ℤ) = 2) ∧
      ((∃ f' : Finset (Fin M'.n), M'.isBdryFace f' ∧ v' ∈ f') →
        IsCombDisk2 M'.n (lkM' v') ∧
        (∀ e' : Finset (Fin M'.n),
          e' ∈ surf2BdryEdges M'.n (lkM' v') ↔
            (e'.card = 2 ∧ v' ∉ e' ∧ M'.isBdryFace (insert v' e'))) ∧
        M'.closedStar v' ∩ M'.bdryCarrier =
          {w' : Fin M'.n → ℝ | ∃ f' : Finset (Fin M'.n),
            M'.isBdryFace f' ∧ v' ∈ f' ∧ w' ∈ zhSimplexCarrier M'.n f'}) := by
    intro v'
    refine Fin.lastCases ?_ (fun v => ?_) v'
    · 
      have hNotMemLast : ∀ f' : Finset (Fin M'.n), M'.isBdryFace f' → m ∉ f' := by
        intro f' hf' hmem
        rcases (hBdryIff f').mp hf' with ⟨f, _, rfl⟩
        exact hLastNotMemCast f hmem
      constructor
      · intro _
        let T4 : List (Finset (Fin 4)) := [{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}]
        let g_idx : Fin 4 → Fin (M.n + 1) := fun j => Fin.castSucc (idx j)
        have hInjGIdx : Function.Injective g_idx := hInjCast.comp hInjIdx
        have hSphT4 : isSph 4 T4 := by
          have hNe : T4 ≠ [] := by decide
          have hNd : T4.Nodup := by decide
          have hC3_T4 : ∀ f ∈ T4, f.card = 3 := by decide
          have hE2_T4 : ∀ e ∈ surf2Edges 4 T4,
              (T4.filter (fun f => decide (e ⊆ f))).length = 2 := by decide
          have hLkNe_T4 : ∀ w : Fin 4,
              let lkEdges := (T4.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
              let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
              lkVerts.Nonempty := by decide
          have hLkAdj_T4 : ∀ w : Fin 4,
              let lkEdges := (T4.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
              let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
              ∀ u ∈ lkVerts, ∀ v ∈ lkVerts, ∃ c ∈ lkEdges, u ∈ c ∧ v ∈ c := by decide
          have hLkDeg_T4 : ∀ w ∈ surf2Verts 4 T4,
              let lkEdges := (T4.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
              let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
              ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by decide
          have hGlobAdj_T4 : ∀ u v : Fin 4, ∃ c ∈ T4, u ∈ c ∧ v ∈ c := by decide
          have hChi_T4 : ((surf2Verts 4 T4).card : ℤ) - ((surf2Edges 4 T4).card : ℤ) +
              (T4.length : ℤ) = 2 := by decide
          refine ⟨⟨hNe, hNd, hC3_T4, hE2_T4, fun w hw =>
              ⟨⟨hLkNe_T4 w, fun u hu v hv =>
                  Relation.ReflTransGen.single (hLkAdj_T4 w u hu v hv)⟩,
               hLkDeg_T4 w hw⟩⟩,
            ⟨⟨0, by decide⟩, fun u _ v _ => Relation.ReflTransGen.single (hGlobAdj_T4 u v)⟩,
            hChi_T4⟩
        have hFaceErase : ∀ k : Fin 4,
            zhTetFinset (fc1iMapTet4 (fc1iRepVert (idx k)) τ₀) \ {m} =
              ((Finset.univ : Finset (Fin 4)).erase k).image g_idx := by
          intro k
          ext y
          refine Fin.lastCases ?_ (fun u => ?_) y
          · simp only [m, Finset.mem_sdiff, Finset.mem_singleton_self, not_true_eq_false,
              and_false, Finset.mem_image, g_idx, false_iff]
            rintro ⟨j, _, hj⟩
            exact Fin.castSucc_ne_last (idx j) hj
          · rw [Finset.mem_sdiff, hMapFinset, hCastMemRep, Finset.mem_singleton]
            simp only [m, Fin.castSucc_ne_last, not_false_eq_true, and_true,
              Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, g_idx, Fin.castSucc_inj]
            constructor
            · rintro ⟨hu_mem, hu_ne⟩
              rw [← hIdxImg, Finset.mem_image] at hu_mem
              rcases hu_mem with ⟨j, _, rfl⟩
              exact ⟨j, fun hEq => hu_ne (congrArg idx hEq), rfl⟩
            · rintro ⟨j, hjk, rfl⟩
              exact ⟨hIdxImg ▸ Finset.mem_image_of_mem idx (Finset.mem_univ j),
                fun hEq => hjk (hInjIdx hEq)⟩
        have hLkLastEq : lkM' m = T4.map (fun f => f.image g_idx) := by
          dsimp only [lkM', tets']
          rw [List.filter_flatMap, List.map_flatMap]
          rw [hFlatMapUnique M.tets _ τ₀ hNodupTets hτ₀]
          · have hm0 : m ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert a₀) τ₀) := by
              rw [hMapFinset]; exact (hLastMemRep _ a₀).mpr ha0_mem
            have hm1 : m ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert a₁) τ₀) := by
              rw [hMapFinset]; exact (hLastMemRep _ a₁).mpr ha1_mem
            have hm2 : m ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert a₂) τ₀) := by
              rw [hMapFinset]; exact (hLastMemRep _ a₂).mpr ha2_mem
            have hm3 : m ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert a₃) τ₀) := by
              rw [hMapFinset]; exact (hLastMemRep _ a₃).mpr ha3_mem
            have he0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
            have he1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
            have he2' : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
            have he3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
            simp only [emit, ↓reduceIte, List.filter_cons, List.filter_nil,
              decide_eq_true hm0, decide_eq_true hm1, decide_eq_true hm2, decide_eq_true hm3,
              List.map_cons, List.map_nil]
            change [zhTetFinset (fc1iMapTet4 (fc1iRepVert (idx 0)) τ₀) \ {m},
                    zhTetFinset (fc1iMapTet4 (fc1iRepVert (idx 1)) τ₀) \ {m},
                    zhTetFinset (fc1iMapTet4 (fc1iRepVert (idx 2)) τ₀) \ {m},
                    zhTetFinset (fc1iMapTet4 (fc1iRepVert (idx 3)) τ₀) \ {m}] = _
            rw [hFaceErase 0, hFaceErase 1, hFaceErase 2, hFaceErase 3, he0, he1, he2', he3]
            rfl
          · intro τ _ hne
            have hm_not : m ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc τ) := by
              rw [hMapFinset]; exact hLastNotMemCast _
            simp [emit, hne, hm_not]
        have hRel := (hRelabel 4 (M.n + 1) T4 g_idx hInjGIdx).1 hSphT4
        simpa only [← hLkLastEq] using hRel
      · rintro ⟨f', hf', hmem⟩
        exact absurd hmem (hNotMemLast f' hf')
    · 
      have hLiftEq : ∀ (L : List (Finset (Fin (M.n + 1)))),
          lkM' (Fin.castSucc v) = L →
          ((isSph M.n (lkM v) → isSph (M.n + 1) L) ∧
            (IsCombDisk2 M.n (lkM v) →
              IsCombDisk2 (M.n + 1) L ∧
              ∀ e' : Finset (Fin (M.n + 1)),
                e' ∈ surf2BdryEdges (M.n + 1) L ↔
                  ∃ e₀ ∈ surf2BdryEdges M.n (lkM v), e' = e₀.image Fin.castSucc)) →
          (isSph M.n (lkM v) → isSph (M.n + 1) (lkM' (Fin.castSucc v))) ∧
          (IsCombDisk2 M.n (lkM v) →
            IsCombDisk2 (M.n + 1) (lkM' (Fin.castSucc v)) ∧
            ∀ e' : Finset (Fin (M.n + 1)),
              e' ∈ surf2BdryEdges (M.n + 1) (lkM' (Fin.castSucc v)) ↔
                ∃ e₀ ∈ surf2BdryEdges M.n (lkM v), e' = e₀.image Fin.castSucc) := by
        intro L hEq hL
        subst hEq
        exact hL
      have hTrans :
          (isSph M.n (lkM v) → isSph (M.n + 1) (lkM' (Fin.castSucc v))) ∧
          (IsCombDisk2 M.n (lkM v) →
            IsCombDisk2 (M.n + 1) (lkM' (Fin.castSucc v)) ∧
            ∀ e' : Finset (Fin (M.n + 1)),
              e' ∈ surf2BdryEdges (M.n + 1) (lkM' (Fin.castSucc v)) ↔
                ∃ e₀ ∈ surf2BdryEdges M.n (lkM v), e' = e₀.image Fin.castSucc) := by
        by_cases hv_in : v ∈ zhTetFinset τ₀
        · have hChildLkSelf : ∀ w : Fin M.n,
              Fin.castSucc w ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert w) τ₀) := by
            intro w
            rw [hMapFinset, hCastMemRep]
            exact fun h => h.2 rfl
          have hChildLkOther : ∀ (w q : Fin M.n),
              w ∈ zhTetFinset τ₀ → w ≠ q →
              Fin.castSucc w ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert q) τ₀) ∧
              zhTetFinset (fc1iMapTet4 (fc1iRepVert q) τ₀) \ {Fin.castSucc w} =
                (zhTetFinset τ₀ \ {w}).image (fc1iRepVert q) := by
            intro w q hw_in hwq
            refine ⟨by rw [hMapFinset, hCastMemRep]; exact ⟨hw_in, hwq⟩, ?_⟩
            have hRepWQ : fc1iRepVert q w = Fin.castSucc w := if_neg hwq
            have hSingEq : ({Fin.castSucc w} : Finset (Fin (M.n + 1))) =
                ({w} : Finset (Fin M.n)).image (fc1iRepVert q) := by
              rw [Finset.image_singleton, hRepWQ]
            rw [hMapFinset, hSingEq, ← Finset.image_sdiff _ _ (hInjRep q)]
          have hTriSubAt : ∀ (x y z : Fin M.n),
              x ≠ y → x ≠ z → y ≠ z →
              zhTetFinset τ₀ \ {v} = ({x, y, z} : Finset (Fin M.n)) →
              ((emit τ₀).filter (fun t' => decide (Fin.castSucc v ∈ zhTetFinset t'))).map
                (fun t' => zhTetFinset t' \ {Fin.castSucc v}) =
                [({x, y, z} : Finset (Fin M.n)).image (fc1iRepVert x),
                 ({x, y, z} : Finset (Fin M.n)).image (fc1iRepVert y),
                 ({x, y, z} : Finset (Fin M.n)).image (fc1iRepVert z)] →
              (isSph M.n (lkM v) → isSph (M.n + 1) (lkM' (Fin.castSucc v))) ∧
              (IsCombDisk2 M.n (lkM v) →
                IsCombDisk2 (M.n + 1) (lkM' (Fin.castSucc v)) ∧
                ∀ e' : Finset (Fin (M.n + 1)),
                  e' ∈ surf2BdryEdges (M.n + 1) (lkM' (Fin.castSucc v)) ↔
                    ∃ e₀ ∈ surf2BdryEdges M.n (lkM v), e' = e₀.image Fin.castSucc) := by
            intro x y z hxy hxz hyz hSdiff0 hEmit0
            have hMemLk : ({x, y, z} : Finset (Fin M.n)) ∈ lkM v := by
              dsimp only [lkM]
              rw [← hSdiff0]
              exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hτ₀, decide_eq_true hv_in⟩)
            let step_xyz : Finset (Fin M.n) → List (Finset (Fin (M.n + 1))) := fun f =>
              if f = ({x, y, z} : Finset (Fin M.n)) then
                [f.image (fc1iRepVert x), f.image (fc1iRepVert y), f.image (fc1iRepVert z)]
              else
                [f.image Fin.castSucc]
            have hGen : ∀ (ts : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n)),
                (∀ τ ∈ ts, τ ∈ M.tets) →
                (((ts.flatMap emit).filter
                  (fun t' => decide (Fin.castSucc v ∈ zhTetFinset t'))).map
                  (fun t' => zhTetFinset t' \ {Fin.castSucc v})) =
                (((ts.filter (fun τ => decide (v ∈ zhTetFinset τ))).map
                  (fun τ => zhTetFinset τ \ {v})).flatMap step_xyz) := by
              intro ts
              induction ts with
              | nil => intro _; rfl
              | cons τ ts ih =>
                  intro hsub_ts
                  have hτ_mem : τ ∈ M.tets := hsub_ts τ List.mem_cons_self
                  have ih' := ih (fun u hu => hsub_ts u (List.mem_cons_of_mem τ hu))
                  rw [List.flatMap_cons, List.filter_append, List.map_append]
                  by_cases hτ_eq : τ = τ₀
                  · subst hτ_eq
                    have hStep0 : step_xyz (zhTetFinset τ \ {v}) =
                        [({x, y, z} : Finset (Fin M.n)).image (fc1iRepVert x),
                         ({x, y, z} : Finset (Fin M.n)).image (fc1iRepVert y),
                         ({x, y, z} : Finset (Fin M.n)).image (fc1iRepVert z)] := by
                      rw [hSdiff0]
                      dsimp only [step_xyz]
                      simp only [↓reduceIte]
                    rw [hEmit0]
                    simp only [List.filter_cons, decide_eq_true hv_in, ↓reduceIte,
                      List.map_cons, List.flatMap_cons, hStep0, ih']
                  · by_cases hv_τ : v ∈ zhTetFinset τ
                    · have hm_cast : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc τ) := by
                        rw [hMapFinset, hCastMemCast]; exact hv_τ
                      have hSet_cast : zhTetFinset (fc1iMapTet4 Fin.castSucc τ) \ {Fin.castSucc v} =
                          (zhTetFinset τ \ {v}).image Fin.castSucc := by
                        rw [hMapFinset, ← Finset.image_singleton,
                          ← Finset.image_sdiff _ _ hInjCast]
                      have hNeXYZ : zhTetFinset τ \ {v} ≠ ({x, y, z} : Finset (Fin M.n)) := by
                        intro hEq
                        rw [← hSdiff0] at hEq
                        have hU₁ : zhTetFinset τ \ {v} ∪ {v} = zhTetFinset τ :=
                          Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hv_τ)
                        have hU₂ : zhTetFinset τ₀ \ {v} ∪ {v} = zhTetFinset τ₀ :=
                          Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hv_in)
                        have hTetEq : zhTetFinset τ = zhTetFinset τ₀ := by
                          rw [← hU₁, hEq, hU₂]
                        exact hτ_eq (hFinsetInj τ hτ_mem τ₀ hτ₀ hTetEq)
                      have hStep_ne : step_xyz (zhTetFinset τ \ {v}) =
                          [(zhTetFinset τ \ {v}).image Fin.castSucc] := if_neg hNeXYZ
                      simp only [emit, hτ_eq, ↓reduceIte, List.filter_cons, List.filter_nil,
                        decide_eq_true hm_cast, decide_eq_true hv_τ, List.map_cons, List.map_nil,
                        List.flatMap_cons, List.singleton_append, hSet_cast, hStep_ne, ih']
                    · have hm_not : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc τ) := by
                        rw [hMapFinset, hCastMemCast]; exact hv_τ
                      simp only [emit, hτ_eq, ↓reduceIte, List.filter_cons, List.filter_nil,
                        decide_eq_false hm_not, decide_eq_false hv_τ, Bool.false_eq_true,
                        List.map_nil, List.nil_append, ih']
            exact hLiftEq ((lkM v).flatMap step_xyz)
              (hGen M.tets (fun τ hτ => hτ))
              (hTriSub M.n (lkM v) x y z hxy hxz hyz hMemLk)
          have hv_cases : v = a₀ ∨ v = a₁ ∨ v = a₂ ∨ v = a₃ := by
            simpa only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] using hv_in
          rcases hv_cases with rfl | rfl | rfl | rfl
          · have hSd : zhTetFinset τ₀ \ {a₀} = {a₁, a₂, a₃} := by
              ext u
              simp only [zhTetFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
                a₀, a₁, a₂, a₃]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
                · exact absurd rfl hne
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
              · rintro (rfl | rfl | rfl)
                · exact ⟨Or.inr (Or.inl rfl), ha01.symm⟩
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha02.symm⟩
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), ha03.symm⟩
            have h0 := hChildLkSelf a₀
            obtain ⟨hm1, hs1⟩ := hChildLkOther a₀ a₁ hv_in ha01
            obtain ⟨hm2, hs2⟩ := hChildLkOther a₀ a₂ hv_in ha02
            obtain ⟨hm3, hs3⟩ := hChildLkOther a₀ a₃ hv_in ha03
            refine hTriSubAt a₁ a₂ a₃ ha12 ha13 ha23 hSd ?_
            simp only [emit, ↓reduceIte, List.filter_cons, List.filter_nil,
              decide_eq_false h0, decide_eq_true hm1, decide_eq_true hm2, decide_eq_true hm3,
              Bool.false_eq_true, List.map_cons, List.map_nil, hs1, hs2, hs3, hSd]
          · have hSd : zhTetFinset τ₀ \ {a₁} = {a₀, a₂, a₃} := by
              ext u
              simp only [zhTetFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
                a₀, a₁, a₂, a₃]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
                · exact Or.inl rfl
                · exact absurd rfl hne
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
              · rintro (rfl | rfl | rfl)
                · exact ⟨Or.inl rfl, ha01⟩
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha12.symm⟩
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), ha13.symm⟩
            obtain ⟨hm0, hs0⟩ := hChildLkOther a₁ a₀ hv_in ha01.symm
            have h1 := hChildLkSelf a₁
            obtain ⟨hm2, hs2⟩ := hChildLkOther a₁ a₂ hv_in ha12
            obtain ⟨hm3, hs3⟩ := hChildLkOther a₁ a₃ hv_in ha13
            refine hTriSubAt a₀ a₂ a₃ ha02 ha03 ha23 hSd ?_
            simp only [emit, ↓reduceIte, List.filter_cons, List.filter_nil,
              decide_eq_true hm0, decide_eq_false h1, decide_eq_true hm2, decide_eq_true hm3,
              Bool.false_eq_true, List.map_cons, List.map_nil, hs0, hs2, hs3, hSd]
          · have hSd : zhTetFinset τ₀ \ {a₂} = {a₀, a₁, a₃} := by
              ext u
              simp only [zhTetFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
                a₀, a₁, a₂, a₃]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact absurd rfl hne
                · exact Or.inr (Or.inr rfl)
              · rintro (rfl | rfl | rfl)
                · exact ⟨Or.inl rfl, ha02⟩
                · exact ⟨Or.inr (Or.inl rfl), ha12⟩
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), ha23.symm⟩
            obtain ⟨hm0, hs0⟩ := hChildLkOther a₂ a₀ hv_in ha02.symm
            obtain ⟨hm1, hs1⟩ := hChildLkOther a₂ a₁ hv_in ha12.symm
            have h2 := hChildLkSelf a₂
            obtain ⟨hm3, hs3⟩ := hChildLkOther a₂ a₃ hv_in ha23
            refine hTriSubAt a₀ a₁ a₃ ha01 ha03 ha13 hSd ?_
            simp only [emit, ↓reduceIte, List.filter_cons, List.filter_nil,
              decide_eq_true hm0, decide_eq_true hm1, decide_eq_false h2, decide_eq_true hm3,
              Bool.false_eq_true, List.map_cons, List.map_nil, hs0, hs1, hs3, hSd]
          · have hSd : zhTetFinset τ₀ \ {a₃} = {a₀, a₁, a₂} := by
              ext u
              simp only [zhTetFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
                a₀, a₁, a₂, a₃]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact absurd rfl hne
              · rintro (rfl | rfl | rfl)
                · exact ⟨Or.inl rfl, ha03⟩
                · exact ⟨Or.inr (Or.inl rfl), ha13⟩
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha23⟩
            obtain ⟨hm0, hs0⟩ := hChildLkOther a₃ a₀ hv_in ha03.symm
            obtain ⟨hm1, hs1⟩ := hChildLkOther a₃ a₁ hv_in ha13.symm
            obtain ⟨hm2, hs2⟩ := hChildLkOther a₃ a₂ hv_in ha23.symm
            have h3 := hChildLkSelf a₃
            refine hTriSubAt a₀ a₁ a₂ ha01 ha02 ha12 hSd ?_
            simp only [emit, ↓reduceIte, List.filter_cons, List.filter_nil,
              decide_eq_true hm0, decide_eq_true hm1, decide_eq_true hm2, decide_eq_false h3,
              Bool.false_eq_true, List.map_cons, List.map_nil, hs0, hs1, hs2, hSd]
        · 
          have hUntouchedGen : ∀ (ts : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n)),
              (((ts.flatMap emit).filter
                (fun t' => decide (Fin.castSucc v ∈ zhTetFinset t'))).map
                (fun t' => zhTetFinset t' \ {Fin.castSucc v})) =
              (((ts.filter (fun τ => decide (v ∈ zhTetFinset τ))).map
                (fun τ => zhTetFinset τ \ {v})).map (fun f => f.image Fin.castSucc)) := by
            intro ts
            induction ts with
            | nil => rfl
            | cons τ ts ih =>
                rw [List.flatMap_cons, List.filter_append, List.map_append]
                by_cases hτ_eq : τ = τ₀
                · subst hτ_eq
                  have hn0 : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert a₀) τ) := by
                    rw [hMapFinset, hCastMemRep]; exact fun h => hv_in h.1
                  have hn1 : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert a₁) τ) := by
                    rw [hMapFinset, hCastMemRep]; exact fun h => hv_in h.1
                  have hn2 : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert a₂) τ) := by
                    rw [hMapFinset, hCastMemRep]; exact fun h => hv_in h.1
                  have hn3 : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert a₃) τ) := by
                    rw [hMapFinset, hCastMemRep]; exact fun h => hv_in h.1
                  simp only [emit, ↓reduceIte, List.filter_cons, List.filter_nil,
                    decide_eq_false hn0, decide_eq_false hn1, decide_eq_false hn2,
                    decide_eq_false hn3, decide_eq_false hv_in, Bool.false_eq_true,
                    List.map_nil, List.nil_append, ih]
                · by_cases hv_τ : v ∈ zhTetFinset τ
                  · have hm_cast : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc τ) := by
                      rw [hMapFinset, hCastMemCast]; exact hv_τ
                    have hSet_cast : zhTetFinset (fc1iMapTet4 Fin.castSucc τ) \ {Fin.castSucc v} =
                        (zhTetFinset τ \ {v}).image Fin.castSucc := by
                      rw [hMapFinset, ← Finset.image_singleton,
                        ← Finset.image_sdiff _ _ hInjCast]
                    simp only [emit, hτ_eq, ↓reduceIte, List.filter_cons, List.filter_nil,
                      decide_eq_true hm_cast, decide_eq_true hv_τ, List.map_cons, List.map_nil,
                      List.singleton_append, hSet_cast, ih]
                  · have hm_not : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc τ) := by
                      rw [hMapFinset, hCastMemCast]; exact hv_τ
                    simp only [emit, hτ_eq, ↓reduceIte, List.filter_cons, List.filter_nil,
                      decide_eq_false hm_not, decide_eq_false hv_τ, Bool.false_eq_true,
                      List.map_nil, List.nil_append, ih]
          exact hLiftEq ((lkM v).map (fun f => f.image Fin.castSucc))
            (hUntouchedGen M.tets)
            (hRelabel M.n (M.n + 1) (lkM v) Fin.castSucc hInjCast)
      constructor
      · intro hNoBdry'
        have hNoBdry : ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f := by
          intro f hf hvf
          exact hNoBdry' (f.image Fin.castSucc)
            ((hBdryIff _).mpr ⟨f, hf, rfl⟩) (Finset.mem_image_of_mem _ hvf)
        exact hTrans.1 ((hLinksM v).1 hNoBdry)
      · intro hExBdry'
        have hExBdry : ∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v ∈ f := by
          rcases hExBdry' with ⟨f', hf', hv'⟩
          rcases (hBdryIff f').mp hf' with ⟨f, hf, rfl⟩
          exact ⟨f, hf, (hCastMemCast f v).mp hv'⟩
        obtain ⟨hDisk_v, hBdryE_v, hStar_v⟩ := (hLinksM v).2 hExBdry
        obtain ⟨hDisk_v', hBdryE_iff⟩ := hTrans.2 hDisk_v
        refine ⟨hDisk_v', ?_, ?_⟩
        · intro e'
          rw [hBdryE_iff e']
          constructor
          · rintro ⟨e, he, rfl⟩
            obtain ⟨he_card, hv_not, hBdry_ins⟩ := (hBdryE_v e).mp he
            refine ⟨Finset.card_image_of_injective e hInjCast ▸ he_card, ?_, ?_⟩
            · rw [hCastMemCast]; exact hv_not
            · exact (hBdryIff _).mpr ⟨insert v e, hBdry_ins,
                (Finset.image_insert Fin.castSucc v e).symm⟩
          · rintro ⟨he'_card, hv'_not, hf'_bdry⟩
            rcases (hBdryIff (insert (Fin.castSucc v) e')).mp hf'_bdry with ⟨f, hf_bdry, hf_eq⟩
            have hv_f : v ∈ f :=
              (hCastMemCast f v).mp (hf_eq ▸ Finset.mem_insert_self (Fin.castSucc v) e')
            let e : Finset (Fin M.n) := f.erase v
            have he_img : e.image Fin.castSucc = e' := by
              dsimp only [e]
              rw [Finset.image_erase hInjCast f v, ← hf_eq, Finset.erase_insert hv'_not]
            have he_card : e.card = 2 := by
              have hci := Finset.card_image_of_injective e hInjCast
              rw [he_img] at hci
              exact hci.symm.trans he'_card
            have hv_not_e : v ∉ e := Finset.notMem_erase v f
            have hIns_eq : insert v e = f := Finset.insert_erase hv_f
            exact ⟨e, (hBdryE_v e).mpr ⟨he_card, hv_not_e, hIns_eq.symm ▸ hf_bdry⟩, he_img.symm⟩
        · ext w'
          constructor
          · rintro ⟨hw'_star, hw'_bdry⟩
            rcases hw'_bdry with ⟨f₀', hf₀'_bdry, hw'_f₀'⟩
            rcases (hBdryIff f₀').mp hf₀'_bdry with ⟨f₀, hf₀_bdry, hf₀'_eq⟩
            have hw'_last : w' m = 0 := by
              apply hw'_f₀'.2.2 m
              intro hmem
              exact hLastNotMemCast f₀ (hf₀'_eq ▸ hmem)
            let w₀ : Fin M.n → ℝ := fun i => w' (Fin.castSucc i)
            have hw₀_nn : ∀ i : Fin M.n, 0 ≤ w₀ i := fun i => hw'_f₀'.1 (Fin.castSucc i)
            have hw'_sum1 : ∑ j : Fin (M.n + 1), w' j = 1 := hw'_f₀'.2.1
            have hw₀_sum : ∑ i : Fin M.n, w₀ i = 1 := by
              have hSum := Fin.sum_univ_castSucc w'
              rw [hw'_sum1] at hSum
              change 1 = (∑ i : Fin M.n, w₀ i) + w' m at hSum
              rw [hw'_last, add_zero] at hSum
              exact hSum.symm
            have hw₀_bdry : w₀ ∈ M.bdryCarrier := by
              refine ⟨f₀, hf₀_bdry, hw₀_nn, hw₀_sum, ?_⟩
              intro i hi_not
              apply hw'_f₀'.2.2 (Fin.castSucc i)
              intro hmem
              exact hi_not ((hCastMemCast f₀ i).mp (hf₀'_eq ▸ hmem))
            rcases hw'_star with ⟨t', ht'_mem, hv'_t', hw'_t'⟩
            rcases List.mem_flatMap.mp ht'_mem with ⟨τ, hτ_mem, ht'_emit⟩
            have hw₀_star : w₀ ∈ M.closedStar v := by
              refine ⟨τ, hτ_mem, hCastBack τ hτ_mem t' ht'_emit v hv'_t', hw₀_nn, hw₀_sum, ?_⟩
              intro i hi_not
              exact hw'_t'.2.2 (Fin.castSucc i) (mt (hCastBack τ hτ_mem t' ht'_emit i) hi_not)
            have hw₀_mem : w₀ ∈ M.closedStar v ∩ M.bdryCarrier := ⟨hw₀_star, hw₀_bdry⟩
            rw [hStar_v] at hw₀_mem
            rcases hw₀_mem with ⟨f_v, hf_v_bdry, hv_fv, hw₀_fv⟩
            refine ⟨f_v.image Fin.castSucc, (hBdryIff _).mpr ⟨f_v, hf_v_bdry, rfl⟩,
              Finset.mem_image_of_mem Fin.castSucc hv_fv, hw'_f₀'.1, hw'_sum1, ?_⟩
            intro j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · intro _; exact hw'_last
            · intro hj_not
              exact hw₀_fv.2.2 i (fun hi => hj_not (Finset.mem_image_of_mem Fin.castSucc hi))
          · rintro ⟨f', hf'_bdry, hv'_f', hw'_f'⟩
            refine ⟨?_, ⟨f', hf'_bdry, hw'_f'⟩⟩
            have hLen1 : (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 :=
              hf'_bdry.2
            cases hFilt : tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t')) with
            | nil => rw [hFilt] at hLen1; cases hLen1
            | cons t' ts' =>
                have ht'_in : t' ∈ tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t')) :=
                  hFilt ▸ List.mem_cons_self
                have ht'_mem : t' ∈ tets' := (List.mem_filter.mp ht'_in).1
                have hf'_sub : f' ⊆ zhTetFinset t' :=
                  of_decide_eq_true (List.mem_filter.mp ht'_in).2
                refine ⟨t', ht'_mem, hf'_sub hv'_f', hw'_f'.1, hw'_f'.2.1, ?_⟩
                intro j hj_not
                exact hw'_f'.2.2 j (fun hj => hj_not (hf'_sub hj))

  have hFC1_M' : IsFC1CombMan3 M' := ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7⟩

  
  
  
  let ι' : (Fin M'.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ) := {
    toFun := fun w' =>
      (∑ i : Fin M.n, w' (Fin.castSucc i) • ι (Pi.single i (1 : ℝ))) +
        w' m • simpBarycenter K'.n (zhTetFinset t)
    map_add' := fun x y => by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      abel
    map_smul' := fun r x => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum, smul_add]
  }
  let sOf' : Fin M'.n → Finset (Fin K'.n) := Fin.lastCases (zhTetFinset t) sOf
  let sing : Fin K'.n → Finset (Fin K'.n) := fun z => ({z} : Finset (Fin K'.n))

  have hSimpSingle : ∀ z : Fin K'.n, simpBarycenter K'.n (sing z) = Pi.single z (1 : ℝ) := by
    intro z
    ext k
    simp [simpBarycenter, sing, Pi.single_apply]

  have hBaryTau0 :
      (1 / 4 : ℝ) • (∑ q ∈ zhTetFinset τ₀, ι (Pi.single q (1 : ℝ))) =
        simpBarycenter K'.n (zhTetFinset t) := by
    have h1 : (∑ q ∈ zhTetFinset τ₀, ι (Pi.single q (1 : ℝ))) =
        ∑ q ∈ zhTetFinset τ₀, simpBarycenter K'.n (sOf q) :=
      Finset.sum_congr rfl (fun q _ => (hsOf_props q).2.2)
    have h2 : (∑ q ∈ zhTetFinset τ₀, simpBarycenter K'.n (sOf q)) =
        ∑ S ∈ (zhTetFinset τ₀).image sOf, simpBarycenter K'.n S :=
      (Finset.sum_image hInj_sOf.injOn).symm
    have h3 : (∑ S ∈ (zhTetFinset t).image sing, simpBarycenter K'.n S) =
        ∑ z ∈ zhTetFinset t, simpBarycenter K'.n (sing z) :=
      Finset.sum_image Finset.singleton_injective.injOn
    have h4 : (∑ z ∈ zhTetFinset t, simpBarycenter K'.n (sing z)) =
        ∑ z ∈ zhTetFinset t, (Pi.single z (1 : ℝ) : Fin K'.n → ℝ) :=
      Finset.sum_congr rfl (fun z _ => hSimpSingle z)
    rw [h1, h2, hτ₀_img, h3, h4]
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, simpBarycenter, ht_card4,
      Nat.cast_ofNat]
    by_cases hk : k ∈ zhTetFinset t
    · rw [if_pos hk, Finset.sum_eq_single k]
      · rw [Pi.single_eq_same]; ring
      · intro z _ hne
        exact Pi.single_eq_of_ne (Ne.symm hne) _
      · intro h_abs
        exact absurd hk h_abs
    · rw [if_neg hk, Finset.sum_eq_zero]
      · ring
      · intro z hz
        have hne : k ≠ z := fun hEq => hk (hEq ▸ hz)
        exact Pi.single_eq_of_ne hne _

  let π₄ : (Fin (M.n + 1) → ℝ) → (Fin M.n → ℝ) := fun w' i =>
    w' (Fin.castSucc i) + if i ∈ zhTetFinset τ₀ then (1 / 4 : ℝ) * w' m else 0
  let μ₄ : (Fin M.n → ℝ) → ℝ := fun w =>
    min (min (w a₀) (w a₁)) (min (w a₂) (w a₃))
  let σ₄ : (Fin M.n → ℝ) → (Fin (M.n + 1) → ℝ) := fun w =>
    Fin.lastCases (4 * μ₄ w) (fun i => w i - if i ∈ zhTetFinset τ₀ then μ₄ w else 0)

  have hDecompVec : ∀ v : Fin M.n → ℝ, v = ∑ i : Fin M.n, v i • Pi.single i (1 : ℝ) := by
    intro v
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne; simp [hne.symm]
    · intro h_abs; exact False.elim (h_abs (Finset.mem_univ j))

  have hι'_eq : ∀ w' : Fin M'.n → ℝ, ι' w' = ι (π₄ w') := by
    intro w'
    have hRhs : ι (π₄ w') = ∑ i : Fin M.n, (π₄ w' i) • ι (Pi.single i (1 : ℝ)) := by
      conv_lhs => rw [hDecompVec (π₄ w')]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => map_smul ι (π₄ w' i) (Pi.single i (1 : ℝ)))
    rw [hRhs]
    have hTerm : ∀ i : Fin M.n,
        (π₄ w' i) • ι (Pi.single i (1 : ℝ)) =
          w' (Fin.castSucc i) • ι (Pi.single i (1 : ℝ)) +
          if i ∈ zhTetFinset τ₀ then w' m • ((1 / 4 : ℝ) • ι (Pi.single i (1 : ℝ))) else 0 := by
      intro i
      dsimp only [π₄]
      rw [add_smul]
      congr 1
      split_ifs
      · rw [mul_comm (1 / 4 : ℝ) (w' m), mul_smul]
      · simp
    simp_rw [hTerm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.smul_sum, ← Finset.smul_sum, hBaryTau0]
    rfl

  have hπ_σ : ∀ w : Fin M.n → ℝ, π₄ (σ₄ w) = w := by
    intro w
    ext i
    dsimp only [π₄, σ₄]
    rw [Fin.lastCases_castSucc, Fin.lastCases_last]
    split_ifs <;> ring

  have hSum_π : ∀ w' : Fin (M.n + 1) → ℝ,
      (∑ i : Fin M.n, π₄ w' i) = ∑ j : Fin (M.n + 1), w' j := by
    intro w'
    rw [Fin.sum_univ_castSucc]
    dsimp only [π₄]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, hτ₀_card4, nsmul_eq_mul]
    change (∑ i : Fin M.n, w' (Fin.castSucc i)) + (4 : ℕ) * ((1 / 4 : ℝ) * w' m) =
      (∑ i : Fin M.n, w' (Fin.castSucc i)) + w' m
    norm_num
    ring

  have hNotAllFour : ∀ τ ∈ M.tets, τ ≠ τ₀ →
      a₀ ∉ zhTetFinset τ ∨ a₁ ∉ zhTetFinset τ ∨ a₂ ∉ zhTetFinset τ ∨ a₃ ∉ zhTetFinset τ := by
    intro τ hτ hne
    by_contra h_not
    push_neg at h_not
    rcases h_not with ⟨h0, h1, h2, h3⟩
    have hSub : zhTetFinset τ₀ ⊆ zhTetFinset τ := by
      intro u hu
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    have hEq := Finset.eq_of_subset_of_card_le hSub (by rw [hCard4M τ hτ, hτ₀_card4])
    exact hne (hFinsetInj τ hτ τ₀ hτ₀ hEq.symm)

  have hMissingSlot : ∀ τ' ∈ tets',
      Fin.castSucc a₀ ∉ zhTetFinset τ' ∨
      Fin.castSucc a₁ ∉ zhTetFinset τ' ∨
      Fin.castSucc a₂ ∉ zhTetFinset τ' ∨
      Fin.castSucc a₃ ∉ zhTetFinset τ' := by
    intro τ' hτ'
    rcases List.mem_flatMap.mp hτ' with ⟨τ, hτ, hτ'_emit⟩
    by_cases hτ_eq : τ = τ₀
    · subst τ
      simp only [emit, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ'_emit
      rcases hτ'_emit with rfl | rfl | rfl | rfl
      · left; rw [hMapFinset, hCastMemRep]; exact fun h => h.2 rfl
      · right; left; rw [hMapFinset, hCastMemRep]; exact fun h => h.2 rfl
      · right; right; left; rw [hMapFinset, hCastMemRep]; exact fun h => h.2 rfl
      · right; right; right; rw [hMapFinset, hCastMemRep]; exact fun h => h.2 rfl
    · simp only [emit, hτ_eq, ↓reduceIte, List.mem_singleton] at hτ'_emit
      subst hτ'_emit
      rw [hMapFinset]
      rcases hNotAllFour τ hτ hτ_eq with h0 | h1 | h2 | h3
      · left; rw [hCastMemCast]; exact h0
      · right; left; rw [hCastMemCast]; exact h1
      · right; right; left; rw [hCastMemCast]; exact h2
      · right; right; right; rw [hCastMemCast]; exact h3

  have hMuLe0 : ∀ w : Fin M.n → ℝ, μ₄ w ≤ w a₀ :=
    fun w => le_trans (min_le_left _ _) (min_le_left _ _)
  have hMuLe1 : ∀ w : Fin M.n → ℝ, μ₄ w ≤ w a₁ :=
    fun w => le_trans (min_le_left _ _) (min_le_right _ _)
  have hMuLe2 : ∀ w : Fin M.n → ℝ, μ₄ w ≤ w a₂ :=
    fun w => le_trans (min_le_right _ _) (min_le_left _ _)
  have hMuLe3 : ∀ w : Fin M.n → ℝ, μ₄ w ≤ w a₃ :=
    fun w => le_trans (min_le_right _ _) (min_le_right _ _)

  have hσ_π : ∀ w' ∈ M'.carrier, σ₄ (π₄ w') = w' := by
    intro w' hw'
    rcases hw' with ⟨τ', hτ', hw'_nn, _, hw'_supp⟩
    have hπ_ge : ∀ q ∈ zhTetFinset τ₀, (1 / 4 : ℝ) * w' m ≤ π₄ w' q := by
      intro q hq
      dsimp only [π₄]
      rw [if_pos hq]
      linarith [hw'_nn (Fin.castSucc q)]
    have hGe : (1 / 4 : ℝ) * w' m ≤ μ₄ (π₄ w') :=
      le_min (le_min (hπ_ge a₀ ha0_mem) (hπ_ge a₁ ha1_mem))
             (le_min (hπ_ge a₂ ha2_mem) (hπ_ge a₃ ha3_mem))
    have hLe : μ₄ (π₄ w') ≤ (1 / 4 : ℝ) * w' m := by
      rcases hMissingSlot τ' hτ' with h0 | h1 | h2 | h3
      · calc μ₄ (π₄ w') ≤ π₄ w' a₀ := hMuLe0 _
          _ = w' (Fin.castSucc a₀) + (1 / 4 : ℝ) * w' m := by dsimp [π₄]; rw [if_pos ha0_mem]
          _ = (1 / 4 : ℝ) * w' m := by rw [hw'_supp _ h0, zero_add]
      · calc μ₄ (π₄ w') ≤ π₄ w' a₁ := hMuLe1 _
          _ = w' (Fin.castSucc a₁) + (1 / 4 : ℝ) * w' m := by dsimp [π₄]; rw [if_pos ha1_mem]
          _ = (1 / 4 : ℝ) * w' m := by rw [hw'_supp _ h1, zero_add]
      · calc μ₄ (π₄ w') ≤ π₄ w' a₂ := hMuLe2 _
          _ = w' (Fin.castSucc a₂) + (1 / 4 : ℝ) * w' m := by dsimp [π₄]; rw [if_pos ha2_mem]
          _ = (1 / 4 : ℝ) * w' m := by rw [hw'_supp _ h2, zero_add]
      · calc μ₄ (π₄ w') ≤ π₄ w' a₃ := hMuLe3 _
          _ = w' (Fin.castSucc a₃) + (1 / 4 : ℝ) * w' m := by dsimp [π₄]; rw [if_pos ha3_mem]
          _ = (1 / 4 : ℝ) * w' m := by rw [hw'_supp _ h3, zero_add]
    have hMuEq : μ₄ (π₄ w') = (1 / 4 : ℝ) * w' m := le_antisymm hLe hGe
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · dsimp only [σ₄]
      rw [Fin.lastCases_last, hMuEq]
      ring
    · dsimp only [σ₄]
      rw [Fin.lastCases_castSucc, hMuEq]
      dsimp only [π₄]
      split_ifs <;> ring

  have hMaps_π : Set.MapsTo π₄ M'.carrier M.carrier := by
    intro w' ⟨τ', hτ', hw'_nn, hw'_sum, hw'_supp⟩
    rcases List.mem_flatMap.mp hτ' with ⟨τ, hτ, hτ'_emit⟩
    refine ⟨τ, hτ, ?_, ?_, ?_⟩
    · intro i
      dsimp only [π₄]
      have h1 : 0 ≤ w' (Fin.castSucc i) := hw'_nn _
      have h2 : 0 ≤ w' m := hw'_nn _
      split_ifs <;> linarith
    · rw [hSum_π w']
      exact hw'_sum
    · intro i hi_not
      have hcs_not : Fin.castSucc i ∉ zhTetFinset τ' :=
        mt (hCastBack τ hτ τ' hτ'_emit i) hi_not
      dsimp only [π₄]
      rw [hw'_supp _ hcs_not, zero_add]
      by_cases hτ_eq : τ = τ₀
      · subst hτ_eq
        exact if_neg hi_not
      · simp only [emit, hτ_eq, ↓reduceIte, List.mem_singleton] at hτ'_emit
        subst hτ'_emit
        have hm_not : m ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc τ) := by
          rw [hMapFinset]; exact hLastNotMemCast _
        rw [hw'_supp m hm_not, mul_zero, ite_self]

  have hMaps_σ : Set.MapsTo σ₄ M.carrier M'.carrier := by
    intro w ⟨τ, hτ, hw_nn, hw_sum, hw_supp⟩
    have hMu_nn : 0 ≤ μ₄ w :=
      le_min (le_min (hw_nn a₀) (hw_nn a₁)) (le_min (hw_nn a₂) (hw_nn a₃))
    have hMu_le_all : ∀ q ∈ zhTetFinset τ₀, μ₄ w ≤ w q := by
      intro q hq
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact hMuLe0 w
      · exact hMuLe1 w
      · exact hMuLe2 w
      · exact hMuLe3 w
    have hσ_nn : ∀ j : Fin (M.n + 1), 0 ≤ σ₄ w j := by
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · dsimp only [σ₄]; rw [Fin.lastCases_last]; linarith
      · dsimp only [σ₄]; rw [Fin.lastCases_castSucc]
        by_cases hi : i ∈ zhTetFinset τ₀
        · rw [if_pos hi]; linarith [hMu_le_all i hi]
        · rw [if_neg hi, sub_zero]; exact hw_nn i
    have hσ_sum : ∑ j : Fin (M.n + 1), σ₄ w j = 1 := by
      rw [← hSum_π (σ₄ w), hπ_σ w, hw_sum]
    by_cases hτ_eq : τ = τ₀
    · subst hτ_eq
      have hExMin : ∃ q : Fin M.n,
          fc1iMapTet4 (fc1iRepVert q) τ ∈ emit τ ∧ q ∈ zhTetFinset τ ∧ μ₄ w = w q := by
        rcases min_choice (min (w a₀) (w a₁)) (min (w a₂) (w a₃)) with hL | hR
        · rcases min_choice (w a₀) (w a₁) with h0 | h1
          · exact ⟨a₀, by simp [emit], ha0_mem, hL.trans h0⟩
          · exact ⟨a₁, by simp [emit], ha1_mem, hL.trans h1⟩
        · rcases min_choice (w a₂) (w a₃) with h2 | h3
          · exact ⟨a₂, by simp [emit], ha2_mem, hR.trans h2⟩
          · exact ⟨a₃, by simp [emit], ha3_mem, hR.trans h3⟩
      rcases hExMin with ⟨q, hq_emit, hq_mem, hMu_eq⟩
      refine ⟨fc1iMapTet4 (fc1iRepVert q) τ,
        List.mem_flatMap.mpr ⟨τ, hτ, hq_emit⟩, hσ_nn, hσ_sum, ?_⟩
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro hj_not
        rw [hMapFinset, hLastMemRep] at hj_not
        exact absurd hq_mem hj_not
      · intro hi_not
        rw [hMapFinset, hCastMemRep] at hi_not
        dsimp only [σ₄]
        rw [Fin.lastCases_castSucc]
        by_cases hi_τ : i ∈ zhTetFinset τ
        · have hi_eq : i = q := by_contra (fun hne => hi_not ⟨hi_τ, hne⟩)
          subst hi_eq
          rw [if_pos hi_τ, hMu_eq, sub_self]
        · rw [if_neg hi_τ, sub_zero, hw_supp i hi_τ]
    · have hMu0 : μ₄ w = 0 := by
        have hLe0 : μ₄ w ≤ 0 := by
          rcases hNotAllFour τ hτ hτ_eq with h0 | h1 | h2 | h3
          · exact (hMuLe0 w).trans (le_of_eq (hw_supp a₀ h0))
          · exact (hMuLe1 w).trans (le_of_eq (hw_supp a₁ h1))
          · exact (hMuLe2 w).trans (le_of_eq (hw_supp a₂ h2))
          · exact (hMuLe3 w).trans (le_of_eq (hw_supp a₃ h3))
        exact le_antisymm hLe0 hMu_nn
      refine ⟨fc1iMapTet4 Fin.castSucc τ,
        List.mem_flatMap.mpr ⟨τ, hτ, by simp [emit, hτ_eq]⟩, hσ_nn, hσ_sum, ?_⟩
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro _; dsimp only [σ₄]; rw [Fin.lastCases_last, hMu0, mul_zero]
      · intro hi_not
        rw [hMapFinset, hCastMemCast] at hi_not
        dsimp only [σ₄]
        rw [Fin.lastCases_castSucc, hMu0, ite_self, sub_zero, hw_supp i hi_not]

  have hInj_ι' : Set.InjOn ι' M'.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rw [hι'_eq w₁, hι'_eq w₂] at hEq
    have hπ_eq : π₄ w₁ = π₄ w₂ := hInj_ι (hMaps_π hw₁) (hMaps_π hw₂) hEq
    rw [← hσ_π w₁ hw₁, ← hσ_π w₂ hw₂, hπ_eq]

  have hCarr_ι' : ι' '' M'.carrier = K'.carrier := by
    rw [← hCarr_ι]
    ext z
    constructor
    · rintro ⟨w', hw', rfl⟩
      rw [hι'_eq w']
      exact Set.mem_image_of_mem ι (hMaps_π hw')
    · rintro ⟨w, hw, rfl⟩
      refine ⟨σ₄ w, hMaps_σ hw, ?_⟩
      rw [hι'_eq (σ₄ w), hπ_σ w]

  have hInj_sOf' : Function.Injective sOf' := by
    intro q₁ q₂ hEq
    refine Fin.lastCases ?_ (fun i₁ => ?_) q₁ hEq <;>
      refine Fin.lastCases ?_ (fun i₂ => ?_) q₂
    · intro _; rfl
    · intro h
      dsimp only [sOf'] at h
      rw [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact absurd ⟨i₂, h.symm⟩ ht_notRange
    · intro h
      dsimp only [sOf'] at h
      rw [Fin.lastCases_castSucc, Fin.lastCases_last] at h
      exact absurd ⟨i₁, h⟩ ht_notRange
    · intro h
      dsimp only [sOf'] at h
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at h
      exact congrArg Fin.castSucc (hInj_sOf h)

  have hRange_sOf' : Set.range sOf' = insert (zhTetFinset t) (Set.range sOf) := by
    ext s
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨q', rfl⟩
      refine Fin.lastCases ?_ (fun q => ?_) q'
      · left; dsimp only [sOf']; rw [Fin.lastCases_last]
      · right; exact ⟨q, by dsimp only [sOf']; rw [Fin.lastCases_castSucc]⟩
    · rintro (rfl | ⟨q, rfl⟩)
      · exact ⟨Fin.last M.n, by dsimp only [sOf']; rw [Fin.lastCases_last]⟩
      · exact ⟨Fin.castSucc q, by dsimp only [sOf']; rw [Fin.lastCases_castSucc]⟩

  have hsOf'_props : ∀ q' : Fin M'.n,
      (sOf' q').Nonempty ∧
      (∃ t₀ ∈ K'.tets, sOf' q' ⊆ zhTetFinset t₀) ∧
      ι' (Pi.single q' (1 : ℝ)) = simpBarycenter K'.n (sOf' q') := by
    intro q'
    refine Fin.lastCases ?_ (fun q => ?_) q'
    · dsimp only [sOf']
      rw [Fin.lastCases_last]
      refine ⟨⟨t.1, by simp [zhTetFinset]⟩, ⟨t, ht, Finset.Subset.rfl⟩, ?_⟩
      change (∑ i : Fin M.n,
          (Pi.single m (1 : ℝ) : Fin (M.n + 1) → ℝ) (Fin.castSucc i) •
            ι (Pi.single i (1 : ℝ))) +
        (Pi.single m (1 : ℝ) : Fin (M.n + 1) → ℝ) m • simpBarycenter K'.n (zhTetFinset t) =
        simpBarycenter K'.n (zhTetFinset t)
      have hSum0 : (∑ i : Fin M.n,
          (Pi.single m (1 : ℝ) : Fin (M.n + 1) → ℝ) (Fin.castSucc i) •
            ι (Pi.single i (1 : ℝ))) = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i), zero_smul]
      rw [hSum0, zero_add, Pi.single_eq_same, one_smul]
    · dsimp only [sOf']
      rw [Fin.lastCases_castSucc]
      refine ⟨(hsOf_props q).1, (hsOf_props q).2.1, ?_⟩
      change (∑ i : Fin M.n,
          (Pi.single (Fin.castSucc q) (1 : ℝ) : Fin (M.n + 1) → ℝ) (Fin.castSucc i) •
            ι (Pi.single i (1 : ℝ))) +
        (Pi.single (Fin.castSucc q) (1 : ℝ) : Fin (M.n + 1) → ℝ) m •
          simpBarycenter K'.n (zhTetFinset t) =
        simpBarycenter K'.n (sOf q)
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last q).symm, zero_smul, add_zero,
        Finset.sum_eq_single q]
      · rw [Pi.single_eq_same, one_smul]
        exact (hsOf_props q).2.2
      · intro i _ hne
        have hne' : Fin.castSucc i ≠ Fin.castSucc q := fun h => hne (Fin.castSucc_inj.mp h)
        rw [Pi.single_eq_of_ne hne', zero_smul]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ q))

  have hsOf'_sing : ∀ z : Fin K'.n, ∃ q' : Fin M'.n, sOf' q' = ({z} : Finset (Fin K'.n)) := by
    intro z
    obtain ⟨q, hq⟩ := hsOf_sing z
    exact ⟨Fin.castSucc q, by dsimp only [sOf']; rw [Fin.lastCases_castSucc, hq]⟩

  have hTetSub' : ∀ τ' ∈ M'.tets, ∃ t₀ ∈ K'.tets,
      ∀ q' ∈ zhTetFinset τ', sOf' q' ⊆ zhTetFinset t₀ := by
    intro τ' hτ'
    rcases List.mem_flatMap.mp hτ' with ⟨τ, hτ, hτ'_emit⟩
    by_cases hτ_eq : τ = τ₀
    · subst hτ_eq
      refine ⟨t, ht, fun q' hq' => ?_⟩
      refine Fin.lastCases ?_ (fun q => ?_) q' hq'
      · intro _
        dsimp only [sOf']
        rw [Fin.lastCases_last]
      · intro hq'_mem
        dsimp only [sOf']
        rw [Fin.lastCases_castSucc]
        have hq_mem : q ∈ zhTetFinset τ := hCastBack τ hτ τ' hτ'_emit q hq'_mem
        have hsOf_mem : sOf q ∈ (zhTetFinset t).image sing :=
          hτ₀_img ▸ Finset.mem_image_of_mem sOf hq_mem
        rcases Finset.mem_image.mp hsOf_mem with ⟨z, hz_t, hz_eq⟩
        rw [← hz_eq]
        exact Finset.singleton_subset_iff.mpr hz_t
    · simp only [emit, hτ_eq, ↓reduceIte, List.mem_singleton] at hτ'_emit
      subst hτ'_emit
      obtain ⟨t₀, ht₀, hSub_t₀⟩ := hTetSub τ hτ
      refine ⟨t₀, ht₀, fun q' hq' => ?_⟩
      rw [hMapFinset] at hq'
      rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
      dsimp only [sOf']
      rw [Fin.lastCases_castSucc]
      exact hSub_t₀ q hq

  have hComp_sOf : sOf' ∘ Fin.castSucc = sOf := by
    funext q; dsimp only [Function.comp, sOf']; rw [Fin.lastCases_castSucc]

  have hBdryState' : ∀ F' : Finset (Fin M'.n),
      M'.isBdryFace F' ↔
        ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧
          F'.image sOf' = f.image (fun z => ({z} : Finset (Fin K'.n))) := by
    intro F'
    rw [hBdryIff F']
    constructor
    · rintro ⟨F, hF, rfl⟩
      obtain ⟨f, hf, hImgEq⟩ := (hBdryState F).mp hF
      refine ⟨f, hf, ?_⟩
      rw [Finset.image_image, hComp_sOf, hImgEq]
    · rintro ⟨f, hf, hImgEq⟩
      have hLastNotMem : m ∉ F' := by
        intro hmem
        have ht_mem : zhTetFinset t ∈ f.image sing := by
          rw [← hImgEq]
          have hs_last : sOf' m = zhTetFinset t := by
            dsimp only [sOf', m]; rw [Fin.lastCases_last]
          rw [← hs_last]
          exact Finset.mem_image_of_mem sOf' hmem
        rcases Finset.mem_image.mp ht_mem with ⟨z, _, hz_eq⟩
        have hc1 : (sing z).card = (zhTetFinset t).card := congrArg Finset.card hz_eq
        dsimp only [sing] at hc1
        rw [Finset.card_singleton, ht_card4] at hc1
        omega
      have hF_img : (preSet F').image Fin.castSucc = F' := by
        rw [hPreImageErase, Finset.erase_eq_of_notMem hLastNotMem]
      have hF_bdry : M.isBdryFace (preSet F') := by
        refine (hBdryState (preSet F')).mpr ⟨f, hf, ?_⟩
        rw [← hComp_sOf, ← Finset.image_image, hF_img, hImgEq]
      exact ⟨preSet F', hF_bdry, hF_img.symm⟩

  have hUniqueTau0Img : ∀ τ ∈ M.tets,
      (zhTetFinset τ).image sOf = (zhTetFinset t).image sing ↔ τ = τ₀ := by
    intro τ hτ
    constructor
    · intro hEq
      rw [← hτ₀_img] at hEq
      exact hFinsetInj τ hτ τ₀ hτ₀ (Finset.image_injective hInj_sOf hEq)
    · rintro rfl
      exact hτ₀_img

  have hChildImg : ∀ (q : Fin M.n) (v : Fin K'.n),
      q ∈ zhTetFinset τ₀ →
      sOf q = sing v →
      (zhTetFinset (fc1iMapTet4 (fc1iRepVert q) τ₀)).image sOf' =
        insert (zhTetFinset t) (((zhTetFinset t).erase v).image sing) := by
    intro q v hq_mem hq_sOf
    rw [hMapFinset, Finset.image_image]
    conv_lhs => rw [← Finset.insert_erase hq_mem, Finset.image_insert]
    have hHead : (sOf' ∘ fc1iRepVert q) q = zhTetFinset t := by
      dsimp only [Function.comp, fc1iRepVert, sOf']
      simp only [↓reduceIte, Fin.lastCases_last]
    have hTail : ((zhTetFinset τ₀).erase q).image (sOf' ∘ fc1iRepVert q) =
        ((zhTetFinset τ₀).erase q).image sOf := by
      refine Finset.image_congr (fun u hu => ?_)
      have hne : u ≠ q := Finset.ne_of_mem_erase hu
      dsimp only [Function.comp, fc1iRepVert, sOf']
      simp only [hne, ↓reduceIte, Fin.lastCases_castSucc]
    rw [hHead, hTail, Finset.image_erase hInj_sOf, hq_sOf, hτ₀_img,
      ← Finset.image_erase Finset.singleton_injective]

  have hUnsplitImg : ∀ τ : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
      (zhTetFinset (fc1iMapTet4 Fin.castSucc τ)).image sOf' = (zhTetFinset τ).image sOf := by
    intro τ
    rw [hMapFinset, Finset.image_image, hComp_sOf]

  have hSetTrans : ∀ S : Finset (Finset (Fin K'.n)),
      (∃ τ' ∈ M'.tets, (zhTetFinset τ').image sOf' = S) ↔
        ((S ≠ (zhTetFinset t).image sing ∧
          ∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S) ∨
         (∃ v ∈ zhTetFinset t,
          S = insert (zhTetFinset t) (((zhTetFinset t).erase v).image sing))) := by
    intro S
    constructor
    · rintro ⟨τ', hτ', rfl⟩
      rcases List.mem_flatMap.mp hτ' with ⟨τ, hτ, hτ'_emit⟩
      by_cases hτ_eq : τ = τ₀
      · subst hτ_eq
        right
        have hExQ : ∃ q ∈ zhTetFinset τ, τ' = fc1iMapTet4 (fc1iRepVert q) τ := by
          simp only [emit, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ'_emit
          rcases hτ'_emit with rfl | rfl | rfl | rfl
          · exact ⟨a₀, ha0_mem, rfl⟩
          · exact ⟨a₁, ha1_mem, rfl⟩
          · exact ⟨a₂, ha2_mem, rfl⟩
          · exact ⟨a₃, ha3_mem, rfl⟩
        rcases hExQ with ⟨q, hq_mem, rfl⟩
        have hsOf_mem : sOf q ∈ (zhTetFinset t).image sing :=
          hτ₀_img ▸ Finset.mem_image_of_mem sOf hq_mem
        rcases Finset.mem_image.mp hsOf_mem with ⟨v, hv_t, hv_eq⟩
        exact ⟨v, hv_t, hChildImg q v hq_mem hv_eq.symm⟩
      · simp only [emit, hτ_eq, ↓reduceIte, List.mem_singleton] at hτ'_emit
        subst hτ'_emit
        rw [hUnsplitImg τ]
        left
        exact ⟨mt (hUniqueTau0Img τ hτ).mp hτ_eq, τ, hτ, rfl⟩
    · rintro (⟨hNe, τ, hτ, rfl⟩ | ⟨v, hv_t, rfl⟩)
      · have hτ_ne : τ ≠ τ₀ := mt (hUniqueTau0Img τ hτ).mpr hNe
        exact ⟨fc1iMapTet4 Fin.castSucc τ,
          List.mem_flatMap.mpr ⟨τ, hτ, by simp [emit, hτ_ne]⟩, hUnsplitImg τ⟩
      · have hs_mem : sing v ∈ (zhTetFinset τ₀).image sOf :=
          hτ₀_img.symm ▸ Finset.mem_image_of_mem sing hv_t
        rcases Finset.mem_image.mp hs_mem with ⟨q, hq_mem, hq_eq⟩
        have hq_emit : fc1iMapTet4 (fc1iRepVert q) τ₀ ∈ emit τ₀ := by
          have hq_cases : q = a₀ ∨ q = a₁ ∨ q = a₂ ∨ q = a₃ := by
            simpa only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] using hq_mem
          rcases hq_cases with rfl | rfl | rfl | rfl <;> simp [emit]
        exact ⟨fc1iMapTet4 (fc1iRepVert q) τ₀,
          List.mem_flatMap.mpr ⟨τ₀, hτ₀, hq_emit⟩, hChildImg q v hq_mem hq_eq⟩

  exact ⟨M', ι', sOf',
    ⟨hFC1_M', hInj_ι', hCarr_ι', hInj_sOf', hsOf'_props, hsOf'_sing, hTetSub', hBdryState'⟩,
    hRange_sOf', hSetTrans⟩


theorem fc1tpsd_face_stellar_step : ∀ (K' M : ZHCombMan3)
      (ι : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
      (sOf : Fin M.n → Finset (Fin K'.n))
      (f : Finset (Fin K'.n)),
      let RelabelProp : Prop :=
        ∀ (n m : ℕ) (tris : List (Finset (Fin n))) (g : Fin n → Fin m),
          Function.Injective g →
          let tris' := tris.map (fun f => f.image g)
          ((IsClosedCombSurf2 n tris ∧
            IsSimpleGraphConn (surf2Verts n tris) tris ∧
            ((surf2Verts n tris).card : ℤ) - ((surf2Edges n tris).card : ℤ) + (tris.length : ℤ) = 2) →
            IsClosedCombSurf2 m tris' ∧
            IsSimpleGraphConn (surf2Verts m tris') tris' ∧
            ((surf2Verts m tris').card : ℤ) - ((surf2Edges m tris').card : ℤ) + (tris'.length : ℤ) = 2) ∧
          (IsCombDisk2 n tris →
            IsCombDisk2 m tris' ∧
            ∀ e' : Finset (Fin m),
              e' ∈ surf2BdryEdges m tris' ↔
                ∃ e ∈ surf2BdryEdges n tris, e' = e.image g)
      let TriSubProp : Prop :=
        ∀ (n : ℕ) (tris : List (Finset (Fin n))) (x y z : Fin n),
          x ≠ y → x ≠ z → y ≠ z →
          ({x, y, z} : Finset (Fin n)) ∈ tris →
          let tris' := tris.flatMap (fun f =>
            if f = ({x, y, z} : Finset (Fin n)) then
              [f.image (fc1iRepVert x), f.image (fc1iRepVert y), f.image (fc1iRepVert z)]
            else
              [f.image Fin.castSucc])
          ((IsClosedCombSurf2 n tris ∧
            IsSimpleGraphConn (surf2Verts n tris) tris ∧
            ((surf2Verts n tris).card : ℤ) - ((surf2Edges n tris).card : ℤ) + (tris.length : ℤ) = 2) →
            IsClosedCombSurf2 (n + 1) tris' ∧
            IsSimpleGraphConn (surf2Verts (n + 1) tris') tris' ∧
            ((surf2Verts (n + 1) tris').card : ℤ) - ((surf2Edges (n + 1) tris').card : ℤ) +
              (tris'.length : ℤ) = 2) ∧
          (IsCombDisk2 n tris →
            IsCombDisk2 (n + 1) tris' ∧
            ∀ e' : Finset (Fin (n + 1)),
              e' ∈ surf2BdryEdges (n + 1) tris' ↔
                ∃ e ∈ surf2BdryEdges n tris, e' = e.image Fin.castSucc)
      let EdgeSubProp : Prop :=
        ∀ (n : ℕ) (tris : List (Finset (Fin n))) (x y : Fin n),
          x ≠ y →
          (tris.filter (fun f => decide ({x, y} ⊆ f))).length = 2 →
          let tris' := tris.flatMap (fun f =>
            if x ∈ f ∧ y ∈ f then
              [f.image (fc1iRepVert y), f.image (fc1iRepVert x)]
            else
              [f.image Fin.castSucc])
          ((IsClosedCombSurf2 n tris ∧
            IsSimpleGraphConn (surf2Verts n tris) tris ∧
            ((surf2Verts n tris).card : ℤ) - ((surf2Edges n tris).card : ℤ) + (tris.length : ℤ) = 2) →
            IsClosedCombSurf2 (n + 1) tris' ∧
            IsSimpleGraphConn (surf2Verts (n + 1) tris') tris' ∧
            ((surf2Verts (n + 1) tris').card : ℤ) - ((surf2Edges (n + 1) tris').card : ℤ) +
              (tris'.length : ℤ) = 2) ∧
          (IsCombDisk2 n tris →
            IsCombDisk2 (n + 1) tris' ∧
            ∀ e' : Finset (Fin (n + 1)),
              e' ∈ surf2BdryEdges (n + 1) tris' ↔
                ∃ e ∈ surf2BdryEdges n tris, e' = e.image Fin.castSucc)
      let SdState := fun (M₀ : ZHCombMan3)
          (ι₀ : (Fin M₀.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
          (sOf₀ : Fin M₀.n → Finset (Fin K'.n)) =>
        IsFC1CombMan3 M₀ ∧
        Set.InjOn ι₀ M₀.carrier ∧
        ι₀ '' M₀.carrier = K'.carrier ∧
        Function.Injective sOf₀ ∧
        (∀ q : Fin M₀.n,
          (sOf₀ q).Nonempty ∧
          (∃ t₀ ∈ K'.tets, sOf₀ q ⊆ zhTetFinset t₀) ∧
          ι₀ (Pi.single q (1 : ℝ)) = simpBarycenter K'.n (sOf₀ q)) ∧
        (∀ z : Fin K'.n, ∃ q : Fin M₀.n, sOf₀ q = ({z} : Finset (Fin K'.n))) ∧
        (∀ τ ∈ M₀.tets, ∃ t₀ ∈ K'.tets, ∀ q ∈ zhTetFinset τ, sOf₀ q ⊆ zhTetFinset t₀) ∧
        (∀ F : Finset (Fin M₀.n),
          M₀.isBdryFace F ↔
            ∃ f₀ : Finset (Fin K'.n), K'.isBdryFace f₀ ∧
              F.image sOf₀ = f₀.image (fun z => ({z} : Finset (Fin K'.n))))
      RelabelProp →
      TriSubProp →
      EdgeSubProp →
      SdState M ι sOf →
      f.card = 3 →
      ¬ K'.isBdryFace f →
      f ∉ Set.range sOf →
      (∃ τ₀ ∈ M.tets,
        f.image (fun z => ({z} : Finset (Fin K'.n))) ⊆ (zhTetFinset τ₀).image sOf) →
      ∃ (M' : ZHCombMan3)
        (ι' : (Fin M'.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
        (sOf' : Fin M'.n → Finset (Fin K'.n)),
        SdState M' ι' sOf' ∧
        Set.range sOf' = insert f (Set.range sOf) ∧
        (∀ S : Finset (Finset (Fin K'.n)),
          (∃ τ' ∈ M'.tets, (zhTetFinset τ').image sOf' = S) ↔
            ((¬ (f.image (fun z => ({z} : Finset (Fin K'.n))) ⊆ S) ∧
              ∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S) ∨
             (∃ S₀ : Finset (Finset (Fin K'.n)),
              (∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S₀) ∧
              f.image (fun z => ({z} : Finset (Fin K'.n))) ⊆ S₀ ∧
              ∃ v ∈ f, S = insert f (S₀.erase ({v} : Finset (Fin K'.n)))))) :=
by
  classical
  intro K' M ι sOf f RelabelProp TriSubProp EdgeSubProp SdState
    hRelabel hTriSub hEdgeSub hState hf_card hf_notBdry hf_notRange hτ₀_ex
  obtain ⟨hFC1, hInj_ι, hCarr_ι, hInj_sOf, hsOf_props, hsOf_sing, hTetSub, hBdryState⟩ := hState
  obtain ⟨hM_ne, hM_nd, hM_card4, hM_cover, hM_mult, hM_ori, hM_lk⟩ := hFC1
  obtain ⟨x₀, x₁, x₂, hx₀₁, hx₀₂, hx₁₂, hf_eq⟩ := Finset.card_eq_three.mp hf_card
  obtain ⟨τ₀, hτ₀_mem, hτ₀_sub⟩ := hτ₀_ex
  have hx₀_img : ({x₀} : Finset (Fin K'.n)) ∈ (zhTetFinset τ₀).image sOf :=
    hτ₀_sub (Finset.mem_image_of_mem _ (by simp [hf_eq]))
  have hx₁_img : ({x₁} : Finset (Fin K'.n)) ∈ (zhTetFinset τ₀).image sOf :=
    hτ₀_sub (Finset.mem_image_of_mem _ (by simp [hf_eq]))
  have hx₂_img : ({x₂} : Finset (Fin K'.n)) ∈ (zhTetFinset τ₀).image sOf :=
    hτ₀_sub (Finset.mem_image_of_mem _ (by simp [hf_eq]))
  obtain ⟨q₀, hq₀_τ₀, hq₀_sOf⟩ := Finset.mem_image.mp hx₀_img
  obtain ⟨q₁, hq₁_τ₀, hq₁_sOf⟩ := Finset.mem_image.mp hx₁_img
  obtain ⟨q₂, hq₂_τ₀, hq₂_sOf⟩ := Finset.mem_image.mp hx₂_img
  have hq₀₁ : q₀ ≠ q₁ :=
    fun h => hx₀₁ (Finset.singleton_injective (by rw [← hq₀_sOf, ← hq₁_sOf, h]))
  have hq₀₂ : q₀ ≠ q₂ :=
    fun h => hx₀₂ (Finset.singleton_injective (by rw [← hq₀_sOf, ← hq₂_sOf, h]))
  have hq₁₂ : q₁ ≠ q₂ :=
    fun h => hx₁₂ (Finset.singleton_injective (by rw [← hq₁_sOf, ← hq₂_sOf, h]))

  let F_M : Finset (Fin M.n) := {q₀, q₁, q₂}
  have hFM_card : F_M.card = 3 := by
    dsimp only [F_M]
    rw [Finset.card_insert_of_notMem (by simp [hq₀₁, hq₀₂]),
        Finset.card_insert_of_notMem (by simp [hq₁₂]),
        Finset.card_singleton]
  have hFM_sub_iff : ∀ S : Finset (Fin M.n),
      (q₀ ∈ S ∧ q₁ ∈ S ∧ q₂ ∈ S) ↔ F_M ⊆ S := by
    intro S
    simp only [F_M, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  have hFM_sub_τ₀ : F_M ⊆ zhTetFinset τ₀ := (hFM_sub_iff _).mp ⟨hq₀_τ₀, hq₁_τ₀, hq₂_τ₀⟩
  have hFM_img : F_M.image sOf = f.image (fun z => ({z} : Finset (Fin K'.n))) := by
    simp only [F_M, hf_eq, Finset.image_insert, Finset.image_singleton,
      hq₀_sOf, hq₁_sOf, hq₂_sOf]
  have hFM_notBdry : ¬ M.isBdryFace F_M := by
    intro hB
    obtain ⟨f₀, hf₀_bdry, hf₀_eq⟩ := (hBdryState F_M).mp hB
    rw [hFM_img] at hf₀_eq
    have hf_eq_f₀ : f = f₀ := Finset.image_injective Finset.singleton_injective hf₀_eq
    exact hf_notBdry (hf_eq_f₀ ▸ hf₀_bdry)
  obtain ⟨t_f, ht_f_mem, ht_f_sub⟩ := hTetSub τ₀ hτ₀_mem
  have hf_sub_tf : f ⊆ zhTetFinset t_f := by
    intro z hz
    rw [hf_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ht_f_sub q₀ hq₀_τ₀ (by simp [hq₀_sOf])
    · exact ht_f_sub q₁ hq₁_τ₀ (by simp [hq₁_sOf])
    · exact ht_f_sub q₂ hq₂_τ₀ (by simp [hq₂_sOf])

  
  have hDia_len : (M.tets.filter (fun τ => decide (F_M ⊆ zhTetFinset τ))).length = 2 := by
    rcases hM_mult F_M hFM_card ⟨τ₀, hτ₀_mem, hFM_sub_τ₀⟩ with h1 | h2
    · exact False.elim (hFM_notBdry ⟨hFM_card, h1⟩)
    · exact h2
  obtain ⟨τ_a, τ_b, hDia_eq⟩ := List.length_eq_two.mp hDia_len
  have hDia_nd : ((M.tets.filter (fun τ => decide (F_M ⊆ zhTetFinset τ))).map zhTetFinset).Nodup := by
    have hMapFilt :
        (M.tets.filter (fun τ => decide (F_M ⊆ zhTetFinset τ))).map zhTetFinset =
          (M.tets.map zhTetFinset).filter (fun S => decide (F_M ⊆ S)) :=
      (List.filter_map (f := zhTetFinset) (p := fun S => decide (F_M ⊆ S))).symm
    rw [hMapFilt]
    exact hM_nd.filter _
  rw [hDia_eq] at hDia_nd
  have hτ_ab_set_ne : zhTetFinset τ_a ≠ zhTetFinset τ_b := by
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton] at hDia_nd
    exact hDia_nd.1
  have hτ_a_filter : τ_a ∈ M.tets.filter (fun τ => decide (F_M ⊆ zhTetFinset τ)) := by
    rw [hDia_eq]; simp
  have hτ_b_filter : τ_b ∈ M.tets.filter (fun τ => decide (F_M ⊆ zhTetFinset τ)) := by
    rw [hDia_eq]; simp
  have hτ_a_mem : τ_a ∈ M.tets := (List.mem_filter.mp hτ_a_filter).1
  have hFM_sub_a : F_M ⊆ zhTetFinset τ_a := of_decide_eq_true (List.mem_filter.mp hτ_a_filter).2
  have hτ_b_mem : τ_b ∈ M.tets := (List.mem_filter.mp hτ_b_filter).1
  have hFM_sub_b : F_M ⊆ zhTetFinset τ_b := of_decide_eq_true (List.mem_filter.mp hτ_b_filter).2
  have hApexOf : ∀ τ ∈ M.tets, F_M ⊆ zhTetFinset τ →
      ∃ p : Fin M.n, p ∉ F_M ∧ zhTetFinset τ = insert p F_M := by
    intro τ hτ hsub
    have hc_sdiff : (zhTetFinset τ \ F_M).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      rw [hFM_card, hM_card4 τ hτ] at hadd
      omega
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc_sdiff
    have hp_mem : p ∈ zhTetFinset τ \ F_M := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp_not : p ∉ F_M := (Finset.mem_sdiff.mp hp_mem).2
    have h_union : zhTetFinset τ = insert p F_M := by
      calc zhTetFinset τ = (zhTetFinset τ \ F_M) ∪ F_M := (Finset.sdiff_union_of_subset hsub).symm
        _ = {p} ∪ F_M := by rw [hp_eq]
        _ = insert p F_M := by simp
    exact ⟨p, hp_not, h_union⟩
  obtain ⟨p_a, hpa_not, hτ_a_set⟩ := hApexOf τ_a hτ_a_mem hFM_sub_a
  obtain ⟨p_b, hpb_not, hτ_b_set⟩ := hApexOf τ_b hτ_b_mem hFM_sub_b
  have hp_ab : p_a ≠ p_b := by
    intro hEq
    apply hτ_ab_set_ne
    rw [hτ_a_set, hτ_b_set, hEq]

  
  let emit : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) →
      List (Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)) := fun τ =>
    if q₀ ∈ zhTetFinset τ ∧ q₁ ∈ zhTetFinset τ ∧ q₂ ∈ zhTetFinset τ then
      [fc1iMapTet4 (fc1iRepVert q₀) τ,
       fc1iMapTet4 (fc1iRepVert q₁) τ,
       fc1iMapTet4 (fc1iRepVert q₂) τ]
    else
      [fc1iMapTet4 Fin.castSucc τ]
  let tets' : List (Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)) :=
    M.tets.flatMap emit
  let M' : ZHCombMan3 := { n := M.n + 1, tets := tets' }
  let sOf' : Fin (M.n + 1) → Finset (Fin K'.n) := Fin.lastCases f sOf
  let b_f : Fin K'.n → ℝ :=
    (1 / 3 : ℝ) • ι (Pi.single q₀ (1 : ℝ)) +
    (1 / 3 : ℝ) • ι (Pi.single q₁ (1 : ℝ)) +
    (1 / 3 : ℝ) • ι (Pi.single q₂ (1 : ℝ))
  let ι' : (Fin (M.n + 1) → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ) :=
    { toFun := fun w' =>
        (∑ i : Fin M.n, w' (Fin.castSucc i) • ι (Pi.single i (1 : ℝ))) +
        w' (Fin.last M.n) • b_f
      map_add' := fun x y => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply,
          Finset.smul_sum, smul_add] }

  
  have hMapTetFinset : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
      (τ : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 g τ) = (zhTetFinset τ).image g := by
    intro m₁ m₂ g τ
    simp only [zhTetFinset, fc1iMapTet4, Finset.image_insert, Finset.image_singleton]
  have hInj_rep : ∀ {n : ℕ} (target : Fin n), Function.Injective (fc1iRepVert target) := by
    intro n target x y hEq
    unfold fc1iRepVert at hEq
    split_ifs at hEq with hx hy hy
    · rw [hx, hy]
    · exact absurd hEq.symm (Fin.castSucc_ne_last y)
    · exact absurd hEq (Fin.castSucc_ne_last x)
    · exact Fin.castSucc_inj.mp hEq
  have hLastMemRep : ∀ (S : Finset (Fin M.n)) (target : Fin M.n),
      target ∈ S → Fin.last M.n ∈ S.image (fc1iRepVert target) := by
    intro S target hmem
    have hrep : fc1iRepVert target target = Fin.last M.n := by simp [fc1iRepVert]
    rw [← hrep]
    exact Finset.mem_image_of_mem _ hmem
  have hLastNotMemCast : ∀ (S : Finset (Fin M.n)), Fin.last M.n ∉ S.image Fin.castSucc := by
    intro S hmem
    rcases Finset.mem_image.mp hmem with ⟨u, _, hu_eq⟩
    exact Fin.castSucc_ne_last u hu_eq
  have hCastMemRepIff : ∀ (S : Finset (Fin M.n)) (target u : Fin M.n),
      Fin.castSucc u ∈ S.image (fc1iRepVert target) ↔ (u ∈ S ∧ u ≠ target) := by
    intro S target u
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨w, hw, hw_eq⟩
      unfold fc1iRepVert at hw_eq
      split_ifs at hw_eq with hwt
      · exact absurd hw_eq.symm (Fin.castSucc_ne_last u)
      · have hwu : w = u := Fin.castSucc_inj.mp hw_eq
        exact ⟨hwu ▸ hw, hwu ▸ hwt⟩
    · rintro ⟨hu, hne⟩
      have hrep : fc1iRepVert target u = Fin.castSucc u := by simp [fc1iRepVert, hne]
      rw [← hrep]
      exact Finset.mem_image_of_mem _ hu
  have hImgSubRep : ∀ (E S : Finset (Fin M.n)) (target : Fin M.n),
      E.image Fin.castSucc ⊆ S.image (fc1iRepVert target) ↔ (E ⊆ S ∧ target ∉ E) := by
    intro E S target
    rw [Finset.image_subset_iff]
    constructor
    · intro h
      refine ⟨fun u hu => ((hCastMemRepIff S target u).mp (h u hu)).1, fun ht => ?_⟩
      exact ((hCastMemRepIff S target target).mp (h target ht)).2 rfl
    · rintro ⟨hsub, hnot⟩ u hu
      exact (hCastMemRepIff S target u).mpr ⟨hsub hu, fun heq => hnot (heq ▸ hu)⟩

  
  have hC1 : tets' ≠ [] := by
    refine List.ne_nil_of_mem (a := fc1iMapTet4 (fc1iRepVert q₀) τ₀) ?_
    refine List.mem_flatMap.mpr ⟨τ₀, hτ₀_mem, ?_⟩
    simp only [emit, hq₀_τ₀, hq₁_τ₀, hq₂_τ₀, and_self, ↓reduceIte, List.mem_cons, true_or]

  
  have hC3 : ∀ τ' ∈ tets', (zhTetFinset τ').card = 4 := by
    intro τ' hτ'
    rcases List.mem_flatMap.mp hτ' with ⟨τ, hτ, h_in⟩
    dsimp only [emit] at h_in
    split_ifs at h_in
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h_in
      rcases h_in with rfl | rfl | rfl <;>
        rw [hMapTetFinset, Finset.card_image_of_injective _ (hInj_rep _), hM_card4 τ hτ]
    · simp only [List.mem_singleton] at h_in
      subst h_in
      rw [hMapTetFinset, Finset.card_image_of_injective _ (Fin.castSucc_injective M.n), hM_card4 τ hτ]

  
  have hChildSetNe : ∀ (S : Finset (Fin M.n)) (a₁ a₂ : Fin M.n),
      a₁ ∈ S → a₁ ≠ a₂ →
      S.image (fc1iRepVert a₁) ≠ S.image (fc1iRepVert a₂) := by
    intro S a₁ a₂ ha₁ hne hEq
    have hmem2 : Fin.castSucc a₁ ∈ S.image (fc1iRepVert a₂) :=
      (hCastMemRepIff S a₂ a₁).mpr ⟨ha₁, hne⟩
    rw [← hEq] at hmem2
    exact ((hCastMemRepIff S a₁ a₁).mp hmem2).2 rfl
  have hC2 : (tets'.map zhTetFinset).Nodup := by
    dsimp only [tets']
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro τ hτ
      dsimp only [emit]
      split_ifs with hP
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, List.mem_nil_iff, or_false, not_or, not_false_eq_true,
          List.nodup_nil, and_true]
        simp only [hMapTetFinset]
        exact ⟨⟨hChildSetNe _ q₀ q₁ hP.1 hq₀₁, hChildSetNe _ q₀ q₂ hP.1 hq₀₂⟩,
          hChildSetNe _ q₁ q₂ hP.2.1 hq₁₂⟩
      · simp
    · have hPairM : List.Pairwise (fun τ₁ τ₂ => zhTetFinset τ₁ ≠ zhTetFinset τ₂) M.tets :=
        List.pairwise_map.mp hM_nd
      refine hPairM.imp_of_mem (fun {τ₁ τ₂} _ _ hSetNe => ?_)
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro S hS₁ hS₂
      rcases List.mem_map.mp hS₁ with ⟨τ'₁, h₁_in, rfl⟩
      rcases List.mem_map.mp hS₂ with ⟨τ'₂, h₂_in, hEqSet⟩
      dsimp only [emit] at h₁_in h₂_in
      split_ifs at h₁_in with hP₁ <;> split_ifs at h₂_in with hP₂
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁_in h₂_in
        have hEx1 : ∃ a₁ ∈ F_M, τ'₁ = fc1iMapTet4 (fc1iRepVert a₁) τ₁ := by
          rcases h₁_in with rfl | rfl | rfl
          · exact ⟨q₀, by simp [F_M], rfl⟩
          · exact ⟨q₁, by simp [F_M], rfl⟩
          · exact ⟨q₂, by simp [F_M], rfl⟩
        have hEx2 : ∃ a₂ ∈ F_M, τ'₂ = fc1iMapTet4 (fc1iRepVert a₂) τ₂ := by
          rcases h₂_in with rfl | rfl | rfl
          · exact ⟨q₀, by simp [F_M], rfl⟩
          · exact ⟨q₁, by simp [F_M], rfl⟩
          · exact ⟨q₂, by simp [F_M], rfl⟩
        obtain ⟨a₁, ha₁_FM, rfl⟩ := hEx1
        obtain ⟨a₂, _, rfl⟩ := hEx2
        rw [hMapTetFinset, hMapTetFinset] at hEqSet
        by_cases ha : a₁ = a₂
        · subst ha
          exact hSetNe (Finset.image_injective (hInj_rep a₁) hEqSet.symm)
        · have ha₁_τ₂ : a₁ ∈ zhTetFinset τ₂ := ((hFM_sub_iff _).mp hP₂) ha₁_FM
          have hmem2 : Fin.castSucc a₁ ∈ (zhTetFinset τ₂).image (fc1iRepVert a₂) :=
            (hCastMemRepIff _ a₂ a₁).mpr ⟨ha₁_τ₂, ha⟩
          rw [hEqSet] at hmem2
          exact ((hCastMemRepIff _ a₁ a₁).mp hmem2).2 rfl
      · simp only [List.mem_singleton] at h₂_in
        subst h₂_in
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁_in
        have hLastIn : Fin.last M.n ∈ zhTetFinset τ'₁ := by
          rcases h₁_in with rfl | rfl | rfl <;> rw [hMapTetFinset]
          · exact hLastMemRep _ q₀ hP₁.1
          · exact hLastMemRep _ q₁ hP₁.2.1
          · exact hLastMemRep _ q₂ hP₁.2.2
        rw [← hEqSet, hMapTetFinset] at hLastIn
        exact hLastNotMemCast _ hLastIn
      · simp only [List.mem_singleton] at h₁_in
        subst h₁_in
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h₂_in
        have hLastIn : Fin.last M.n ∈ zhTetFinset τ'₂ := by
          rcases h₂_in with rfl | rfl | rfl <;> rw [hMapTetFinset]
          · exact hLastMemRep _ q₀ hP₂.1
          · exact hLastMemRep _ q₁ hP₂.2.1
          · exact hLastMemRep _ q₂ hP₂.2.2
        rw [hEqSet, hMapTetFinset] at hLastIn
        exact hLastNotMemCast _ hLastIn
      · simp only [List.mem_singleton] at h₁_in h₂_in
        subst h₁_in; subst h₂_in
        rw [hMapTetFinset, hMapTetFinset] at hEqSet
        exact hSetNe (Finset.image_injective (Fin.castSucc_injective M.n) hEqSet.symm)

  
  have hC4 : ∀ v' : Fin (M.n + 1), ∃ τ' ∈ tets', v' ∈ zhTetFinset τ' := by
    intro v'
    refine Fin.lastCases ?_ (fun v => ?_) v'
    · refine ⟨fc1iMapTet4 (fc1iRepVert q₀) τ₀, List.mem_flatMap.mpr ⟨τ₀, hτ₀_mem, ?_⟩, ?_⟩
      · simp only [emit, hq₀_τ₀, hq₁_τ₀, hq₂_τ₀, and_self, ↓reduceIte, List.mem_cons, true_or]
      · rw [hMapTetFinset]; exact hLastMemRep _ q₀ hq₀_τ₀
    · obtain ⟨τ, hτ, hv⟩ := hM_cover v
      by_cases hP : q₀ ∈ zhTetFinset τ ∧ q₁ ∈ zhTetFinset τ ∧ q₂ ∈ zhTetFinset τ
      · by_cases hv0 : v = q₀
        · subst hv0
          refine ⟨fc1iMapTet4 (fc1iRepVert q₁) τ, List.mem_flatMap.mpr ⟨τ, hτ, ?_⟩, ?_⟩
          · dsimp only [emit]; rw [if_pos hP]; simp
          · rw [hMapTetFinset]; exact (hCastMemRepIff _ q₁ v).mpr ⟨hv, hq₀₁⟩
        · refine ⟨fc1iMapTet4 (fc1iRepVert q₀) τ, List.mem_flatMap.mpr ⟨τ, hτ, ?_⟩, ?_⟩
          · dsimp only [emit]; rw [if_pos hP]; simp
          · rw [hMapTetFinset]; exact (hCastMemRepIff _ q₀ v).mpr ⟨hv, hv0⟩
      · refine ⟨fc1iMapTet4 Fin.castSucc τ, List.mem_flatMap.mpr ⟨τ, hτ, ?_⟩, ?_⟩
        · dsimp only [emit]; rw [if_neg hP]; simp
        · rw [hMapTetFinset]; exact Finset.mem_image_of_mem _ hv

  
  let preSet : Finset (Fin (M.n + 1)) → Finset (Fin M.n) :=
    fun F' => Finset.univ.filter (fun u : Fin M.n => Fin.castSucc u ∈ F')
  have hPreNotLast : ∀ F' : Finset (Fin (M.n + 1)),
      Fin.last M.n ∉ F' → (preSet F').image Fin.castSucc = F' := by
    intro F' hNot
    ext u'
    refine Fin.lastCases ?_ (fun u => ?_) u'
    · simp only [Finset.mem_image, hNot, iff_false]
      rintro ⟨u, _, hu_eq⟩
      exact Fin.castSucc_ne_last u hu_eq
    · simp only [Finset.mem_image, preSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨w, hw, heq⟩ => Fin.castSucc_inj.mp heq ▸ hw, fun hu => ⟨u, hu, rfl⟩⟩
  have hPreMemLast : ∀ F' : Finset (Fin (M.n + 1)),
      Fin.last M.n ∈ F' → insert (Fin.last M.n) ((preSet F').image Fin.castSucc) = F' := by
    intro F' hMem
    ext u'
    refine Fin.lastCases ?_ (fun u => ?_) u'
    · simp [hMem]
    · simp only [Finset.mem_insert, Fin.castSucc_ne_last u, false_or, Finset.mem_image,
        preSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨w, hw, heq⟩ => Fin.castSucc_inj.mp heq ▸ hw, fun hu => ⟨u, hu, rfl⟩⟩
  have hFlatFilterLen : ∀ {α β : Type} (L : List α) (g : α → List β)
      (p' : β → Bool) (p : α → Bool),
      (∀ x ∈ L, ((g x).filter p').length = if p x then 1 else 0) →
      ((L.flatMap g).filter p').length = (L.filter p).length := by
    intro α β L g p' p
    induction L with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro h
        rw [List.flatMap_cons, List.filter_append, List.length_append,
            h hd List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
            List.filter_cons]
        cases p hd <;> simp [Nat.add_comm]
  have hFlatFilterDrop : ∀ {α β : Type} (L : List α) (g : α → List β)
      (p' : β → Bool) (q : α → Bool),
      (∀ x ∈ L, q x = false → (g x).filter p' = []) →
      (L.flatMap g).filter p' = ((L.filter q).flatMap g).filter p' := by
    intro α β L g p' q
    induction L with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro h
        rw [List.flatMap_cons, List.filter_append, List.filter_cons]
        cases hq : q hd
        · rw [h hd List.mem_cons_self hq, List.nil_append]
          exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
        · simp only [↓reduceIte, List.flatMap_cons, List.filter_append]
          rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
  have hBranchNotMem_FM :
      (tets'.filter (fun τ' => decide (F_M.image Fin.castSucc ⊆ zhTetFinset τ'))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro τ' hτ'
    simp only [decide_eq_true_eq]
    intro hsub
    rcases List.mem_flatMap.mp hτ' with ⟨τ, _, h_in⟩
    dsimp only [emit] at h_in
    split_ifs at h_in with hP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h_in
      rcases h_in with rfl | rfl | rfl <;> rw [hMapTetFinset, hImgSubRep] at hsub
      · exact hsub.2 (by simp [F_M])
      · exact hsub.2 (by simp [F_M])
      · exact hsub.2 (by simp [F_M])
    · simp only [List.mem_singleton] at h_in
      subst h_in
      rw [hMapTetFinset, Finset.image_subset_image_iff (Fin.castSucc_injective M.n)] at hsub
      exact hP ((hFM_sub_iff _).mpr hsub)
  have hBranchNotMem_Ne : ∀ F : Finset (Fin M.n), F.card = 3 → F ≠ F_M →
      (tets'.filter (fun τ' => decide (F.image Fin.castSucc ⊆ zhTetFinset τ'))).length =
        (M.tets.filter (fun τ => decide (F ⊆ zhTetFinset τ))).length := by
    intro F hF_card hF_ne
    refine hFlatFilterLen M.tets emit _ _ (fun τ hτ => ?_)
    dsimp only [emit]
    by_cases hP : q₀ ∈ zhTetFinset τ ∧ q₁ ∈ zhTetFinset τ ∧ q₂ ∈ zhTetFinset τ
    · rw [if_pos hP]
      have hFM_τ : F_M ⊆ zhTetFinset τ := (hFM_sub_iff _).mp hP
      by_cases hF_τ : F ⊆ zhTetFinset τ
      · rw [if_pos (decide_eq_true hF_τ)]
        have hc_sdiff : (zhTetFinset τ \ F).card = 1 := by
          have hadd := Finset.card_sdiff_add_card_eq_card hF_τ
          rw [hF_card, hM_card4 τ hτ] at hadd
          omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc_sdiff
        have hw_FM : w ∈ F_M := by
          by_contra hw_not
          have hFM_sub_F : F_M ⊆ F := by
            intro u hu
            have hu_τ : u ∈ zhTetFinset τ := hFM_τ hu
            by_contra hu_not_F
            have hu_sdiff : u ∈ zhTetFinset τ \ F := Finset.mem_sdiff.mpr ⟨hu_τ, hu_not_F⟩
            rw [hw_eq, Finset.mem_singleton] at hu_sdiff
            exact hw_not (hu_sdiff ▸ hu)
          have hEqFM : F_M = F := Finset.eq_of_subset_of_card_le hFM_sub_F (by rw [hF_card, hFM_card])
          exact hF_ne hEqFM.symm
        have hNotInF : ∀ u ∈ F_M, u ∉ F ↔ u = w := by
          intro u hu
          constructor
          · intro hu_not
            have hm : u ∈ zhTetFinset τ \ F := Finset.mem_sdiff.mpr ⟨hFM_τ hu, hu_not⟩
            rwa [hw_eq, Finset.mem_singleton] at hm
          · rintro rfl
            have hm : u ∈ zhTetFinset τ \ F := by rw [hw_eq]; exact Finset.mem_singleton_self u
            exact (Finset.mem_sdiff.mp hm).2
        have hCond : ∀ k : Fin M.n, k ∈ F_M →
            decide (F.image Fin.castSucc ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert k) τ)) =
              decide (k = w) := by
          intro k hk
          rw [hMapTetFinset]
          simp only [decide_eq_decide, hImgSubRep, hF_τ, true_and, hNotInF k hk]
        simp only [List.filter_cons, List.filter_nil, hCond q₀ (by simp [F_M]),
          hCond q₁ (by simp [F_M]), hCond q₂ (by simp [F_M])]
        simp only [F_M, Finset.mem_insert, Finset.mem_singleton] at hw_FM
        rcases hw_FM with rfl | rfl | rfl
        · simp [hq₀₁.symm, hq₀₂.symm]
        · simp [hq₀₁, hq₁₂.symm]
        · simp [hq₀₂, hq₁₂]
      · have hCond0 : ∀ k : Fin M.n,
            decide (F.image Fin.castSucc ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert k) τ)) = false := by
          intro k
          rw [hMapTetFinset, decide_eq_false_iff_not, hImgSubRep]
          exact fun h => hF_τ h.1
        simp [hCond0, hF_τ]
    · rw [if_neg hP]
      by_cases hF_τ : F ⊆ zhTetFinset τ <;>
        simp [hF_τ, hMapTetFinset, Finset.image_subset_image_iff (Fin.castSucc_injective M.n)]
  have hBranchMemLast : ∀ E : Finset (Fin M.n), E.card = 2 →
      let F' := insert (Fin.last M.n) (E.image Fin.castSucc)
      (∃ τ' ∈ tets', F' ⊆ zhTetFinset τ') →
      (tets'.filter (fun τ' => decide (F' ⊆ zhTetFinset τ'))).length = 2 := by
    intro E hE_card F' hEx
    have hDrop : tets'.filter (fun τ' => decide (F' ⊆ zhTetFinset τ')) =
        (((M.tets.filter (fun τ => decide (F_M ⊆ zhTetFinset τ))).flatMap emit).filter
          (fun τ' => decide (F' ⊆ zhTetFinset τ'))) := by
      refine hFlatFilterDrop M.tets emit _ _ (fun τ _ hq => ?_)
      have hNotFM : ¬ (F_M ⊆ zhTetFinset τ) := of_decide_eq_false hq
      have hNotP : ¬ (q₀ ∈ zhTetFinset τ ∧ q₁ ∈ zhTetFinset τ ∧ q₂ ∈ zhTetFinset τ) :=
        fun h => hNotFM ((hFM_sub_iff _).mp h)
      dsimp only [emit]
      rw [if_neg hNotP]
      simp only [List.filter_cons, List.filter_nil, ite_eq_right_iff, decide_eq_true_eq]
      intro hsub
      rw [hMapTetFinset] at hsub
      exact absurd (hsub (Finset.mem_insert_self _ _)) (hLastNotMemCast _)
    rw [hDrop, hDia_eq]
    have hEx' : ((([τ_a, τ_b].flatMap emit).filter (fun τ' => decide (F' ⊆ zhTetFinset τ')))).length > 0 := by
      rcases hEx with ⟨τ', hτ', hsub'⟩
      have hmem_filt : τ' ∈ tets'.filter (fun τ'' => decide (F' ⊆ zhTetFinset τ'')) :=
        List.mem_filter.mpr ⟨hτ', decide_eq_true hsub'⟩
      rw [hDrop, hDia_eq] at hmem_filt
      exact List.length_pos_of_mem hmem_filt
    have hPa : q₀ ∈ zhTetFinset τ_a ∧ q₁ ∈ zhTetFinset τ_a ∧ q₂ ∈ zhTetFinset τ_a :=
      (hFM_sub_iff _).mpr hFM_sub_a
    have hPb : q₀ ∈ zhTetFinset τ_b ∧ q₁ ∈ zhTetFinset τ_b ∧ q₂ ∈ zhTetFinset τ_b :=
      (hFM_sub_iff _).mpr hFM_sub_b
    have hSubChild : ∀ (τ : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (k : Fin M.n),
        F_M ⊆ zhTetFinset τ → k ∈ F_M →
        (F' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert k) τ) ↔ (E ⊆ zhTetFinset τ ∧ k ∉ E)) := by
      intro τ k hFM_τ hk
      dsimp only [F']
      rw [hMapTetFinset, Finset.insert_subset_iff, hImgSubRep]
      exact and_iff_right (hLastMemRep _ k (hFM_τ hk))
    have hEmitLen : ∀ (τ : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
        (q₀ ∈ zhTetFinset τ ∧ q₁ ∈ zhTetFinset τ ∧ q₂ ∈ zhTetFinset τ) →
        ((emit τ).filter (fun τ' => decide (F' ⊆ zhTetFinset τ'))).length =
          (if E ⊆ zhTetFinset τ ∧ q₀ ∉ E then 1 else 0) +
          (if E ⊆ zhTetFinset τ ∧ q₁ ∉ E then 1 else 0) +
          (if E ⊆ zhTetFinset τ ∧ q₂ ∉ E then 1 else 0) := by
      intro τ hP
      have hFM_τ : F_M ⊆ zhTetFinset τ := (hFM_sub_iff _).mp hP
      dsimp only [emit]
      rw [if_pos hP]
      simp only [List.filter_cons, List.filter_nil,
        hSubChild τ q₀ hFM_τ (by simp [F_M]),
        hSubChild τ q₁ hFM_τ (by simp [F_M]),
        hSubChild τ q₂ hFM_τ (by simp [F_M]), decide_eq_true_eq]
      split_ifs <;> rfl
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
      List.length_append, hEmitLen τ_a hPa, hEmitLen τ_b hPb] at hEx' ⊢
    by_cases hE_FM : E ⊆ F_M
    · have hE_a : E ⊆ zhTetFinset τ_a := hE_FM.trans hFM_sub_a
      have hE_b : E ⊆ zhTetFinset τ_b := hE_FM.trans hFM_sub_b
      have hc_sdiff : (F_M \ E).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hE_FM
        rw [hE_card, hFM_card] at hadd
        omega
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc_sdiff
      have hw_mem : w ∈ F_M \ E := by rw [hw_eq]; exact Finset.mem_singleton_self w
      have hw_FM : w ∈ F_M := (Finset.mem_sdiff.mp hw_mem).1
      have hNotInE : ∀ k ∈ F_M, k ∉ E ↔ k = w := by
        intro k hk
        constructor
        · intro hk_not
          have hm : k ∈ F_M \ E := Finset.mem_sdiff.mpr ⟨hk, hk_not⟩
          rwa [hw_eq, Finset.mem_singleton] at hm
        · rintro rfl
          exact (Finset.mem_sdiff.mp hw_mem).2
      simp only [hE_a, hE_b, true_and, hNotInE q₀ (by simp [F_M]),
        hNotInE q₁ (by simp [F_M]), hNotInE q₂ (by simp [F_M])]
      simp only [F_M, Finset.mem_insert, Finset.mem_singleton] at hw_FM
      rcases hw_FM with rfl | rfl | rfl
      · simp [hq₀₁.symm, hq₀₂.symm]
      · simp [hq₀₁, hq₁₂.symm]
      · simp [hq₀₂, hq₁₂]
    · have hEither : E ⊆ zhTetFinset τ_a ∨ E ⊆ zhTetFinset τ_b := by
        by_contra hNeither
        push_neg at hNeither
        simp [hNeither.1, hNeither.2] at hEx'
      have hCount2 : ∀ (p : Fin M.n), p ∉ F_M → E ⊆ insert p F_M →
          (if q₀ ∉ E then 1 else 0) + (if q₁ ∉ E then 1 else 0) + (if q₂ ∉ E then 1 else 0) = 2 := by
        intro p hp_not hE_ins
        have hp_in_E : p ∈ E := by
          by_contra hp_not_E
          apply hE_FM
          intro u hu
          have hm := hE_ins hu
          rw [Finset.mem_insert] at hm
          rcases hm with rfl | hFM
          · exact False.elim (hp_not_E hu)
          · exact hFM
        have hEr_sub : E.erase p ⊆ F_M := by
          intro u hu
          have hm := hE_ins (Finset.mem_of_mem_erase hu)
          rw [Finset.mem_insert] at hm
          rcases hm with rfl | hFM
          · exact False.elim (Finset.ne_of_mem_erase hu rfl)
          · exact hFM
        have hEr_card : (E.erase p).card = 1 := by
          rw [Finset.card_erase_of_mem hp_in_E, hE_card]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hEr_card
        have hw_FM : w ∈ F_M := hEr_sub (by rw [hw_eq]; exact Finset.mem_singleton_self w)
        have hMemE : ∀ k ∈ F_M, k ∈ E ↔ k = w := by
          intro k hk
          have hkp : k ≠ p := fun h => hp_not (h ▸ hk)
          have h1 : k ∈ E.erase p ↔ k = w := by rw [hw_eq, Finset.mem_singleton]
          simpa [Finset.mem_erase, hkp] using h1
        simp only [hMemE q₀ (by simp [F_M]), hMemE q₁ (by simp [F_M]), hMemE q₂ (by simp [F_M])]
        simp only [F_M, Finset.mem_insert, Finset.mem_singleton] at hw_FM
        rcases hw_FM with rfl | rfl | rfl
        · simp [hq₀₁.symm, hq₀₂.symm]
        · simp [hq₀₁, hq₁₂.symm]
        · simp [hq₀₂, hq₁₂]
      rcases hEither with hE_a | hE_b
      · have hNot_b : ¬ (E ⊆ zhTetFinset τ_b) := by
          intro hE_b
          have hp_in_E : p_a ∈ E := by
            by_contra hp_not_E
            apply hE_FM
            intro u hu
            have hm := hE_a hu
            rw [hτ_a_set, Finset.mem_insert] at hm
            exact hm.resolve_left (fun heq => hp_not_E (heq ▸ hu))
          have hm_b := hE_b hp_in_E
          rw [hτ_b_set, Finset.mem_insert] at hm_b
          exact hm_b.elim hp_ab hpa_not
        simp only [hE_a, hNot_b, true_and, false_and, ↓reduceIte, add_zero]
        rw [hτ_a_set] at hE_a
        exact hCount2 p_a hpa_not hE_a
      · have hNot_a : ¬ (E ⊆ zhTetFinset τ_a) := by
          intro hE_a
          have hp_in_E : p_b ∈ E := by
            by_contra hp_not_E
            apply hE_FM
            intro u hu
            have hm := hE_b hu
            rw [hτ_b_set, Finset.mem_insert] at hm
            exact hm.resolve_left (fun heq => hp_not_E (heq ▸ hu))
          have hm_a := hE_a hp_in_E
          rw [hτ_a_set, Finset.mem_insert] at hm_a
          exact hm_a.elim hp_ab.symm hpb_not
        simp only [hNot_a, hE_b, true_and, false_and, ↓reduceIte, zero_add]
        rw [hτ_b_set] at hE_b
        exact hCount2 p_b hpb_not hE_b

  have hC5 : ∀ F' : Finset (Fin (M.n + 1)), F'.card = 3 →
      (∃ τ' ∈ tets', F' ⊆ zhTetFinset τ') →
      (tets'.filter (fun τ' => decide (F' ⊆ zhTetFinset τ'))).length = 1 ∨
      (tets'.filter (fun τ' => decide (F' ⊆ zhTetFinset τ'))).length = 2 := by
    intro F' hF'_card hEx
    by_cases hLast : Fin.last M.n ∈ F'
    · have hEqF' := hPreMemLast F' hLast
      have hE_card : (preSet F').card = 2 := by
        have hc : (insert (Fin.last M.n) ((preSet F').image Fin.castSucc)).card = 3 := by
          rw [hEqF', hF'_card]
        rw [Finset.card_insert_of_notMem (hLastNotMemCast _),
            Finset.card_image_of_injective _ (Fin.castSucc_injective M.n)] at hc
        omega
      right
      rw [← hEqF'] at hEx ⊢
      exact hBranchMemLast (preSet F') hE_card hEx
    · have hEqF' := hPreNotLast F' hLast
      have hF_card : (preSet F').card = 3 := by
        have hc : ((preSet F').image Fin.castSucc).card = 3 := by rw [hEqF', hF'_card]
        rwa [Finset.card_image_of_injective _ (Fin.castSucc_injective M.n)] at hc
      by_cases hEqFM : preSet F' = F_M
      · exfalso
        rw [← hEqF', hEqFM] at hEx
        rcases hEx with ⟨τ', hτ', hsub⟩
        have hpos : 0 < (tets'.filter (fun τ'' => decide (F_M.image Fin.castSucc ⊆ zhTetFinset τ''))).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hτ', decide_eq_true hsub⟩)
        rw [hBranchNotMem_FM] at hpos
        omega
      · rw [← hEqF', hBranchNotMem_Ne (preSet F') hF_card hEqFM]
        have hExM : ∃ τ ∈ M.tets, preSet F' ⊆ zhTetFinset τ := by
          rcases hEx with ⟨τ', hτ', hsub⟩
          have hpos : 0 < (tets'.filter (fun τ'' => decide (F' ⊆ zhTetFinset τ''))).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hτ', decide_eq_true hsub⟩)
          rw [← hEqF', hBranchNotMem_Ne (preSet F') hF_card hEqFM,
              List.length_pos_iff_ne_nil] at hpos
          obtain ⟨τ, hτ_f⟩ := List.exists_mem_of_ne_nil _ hpos
          exact ⟨τ, (List.mem_filter.mp hτ_f).1, of_decide_eq_true (List.mem_filter.mp hτ_f).2⟩
        exact hM_mult (preSet F') hF_card hExM

  have hBdryIff : ∀ F' : Finset (Fin (M.n + 1)),
      M'.isBdryFace F' ↔ ∃ F : Finset (Fin M.n), M.isBdryFace F ∧ F' = F.image Fin.castSucc := by
    intro F'
    constructor
    · rintro ⟨hF'_card, hLen1⟩
      change (tets'.filter (fun τ' => decide (F' ⊆ zhTetFinset τ'))).length = 1 at hLen1
      by_cases hLast : Fin.last M.n ∈ F'
      · exfalso
        have hEqF' := hPreMemLast F' hLast
        have hE_card : (preSet F').card = 2 := by
          have hc : (insert (Fin.last M.n) ((preSet F').image Fin.castSucc)).card = 3 := by
            rw [hEqF', hF'_card]
          rw [Finset.card_insert_of_notMem (hLastNotMemCast _),
              Finset.card_image_of_injective _ (Fin.castSucc_injective M.n)] at hc
          omega
        have hne : tets'.filter (fun τ' => decide (F' ⊆ zhTetFinset τ')) ≠ [] := by
          rw [← List.length_pos_iff_ne_nil]; omega
        obtain ⟨τ', hτ'_f⟩ := List.exists_mem_of_ne_nil _ hne
        have hEx : ∃ τ' ∈ tets', insert (Fin.last M.n) ((preSet F').image Fin.castSucc) ⊆ zhTetFinset τ' := by
          rw [hEqF']
          exact ⟨τ', (List.mem_filter.mp hτ'_f).1, of_decide_eq_true (List.mem_filter.mp hτ'_f).2⟩
        have hLen2 := hBranchMemLast (preSet F') hE_card hEx
        rw [hEqF'] at hLen2
        omega
      · have hEqF' := hPreNotLast F' hLast
        have hF_card : (preSet F').card = 3 := by
          have hc : ((preSet F').image Fin.castSucc).card = 3 := by rw [hEqF', hF'_card]
          rwa [Finset.card_image_of_injective _ (Fin.castSucc_injective M.n)] at hc
        by_cases hEqFM : preSet F' = F_M
        · rw [← hEqF', hEqFM, hBranchNotMem_FM] at hLen1; omega
        · rw [← hEqF', hBranchNotMem_Ne (preSet F') hF_card hEqFM] at hLen1
          exact ⟨preSet F', ⟨hF_card, hLen1⟩, hEqF'.symm⟩
    · rintro ⟨F, ⟨hF_card, hLen1⟩, rfl⟩
      have hF_ne : F ≠ F_M := fun hEq => hFM_notBdry (hEq ▸ ⟨hF_card, hLen1⟩)
      refine ⟨?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective M.n), hF_card]
      · change (tets'.filter (fun τ' => decide (F.image Fin.castSucc ⊆ zhTetFinset τ'))).length = 1
        rw [hBranchNotMem_Ne F hF_card hF_ne, hLen1]

  
  have hMapOri : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂),
      Function.Injective g →
      ∀ (τ : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁) (a b c : Fin m₁),
        zhTetHasOrientedFace (fc1iMapTet4 g τ) (g a) (g b) (g c) =
          zhTetHasOrientedFace τ a b c := by
    intro m₁ m₂ g hg τ a b c
    unfold zhTetHasOrientedFace fc1iMapTet4 zhEvenCycle3
    simp only [hg.eq_iff]
  have hStdOriCard3 :
      ∀ a b c : Fin 4,
        zhTetHasOrientedFace (0, 1, 2, 3) a b c = true →
        ({a, b, c} : Finset (Fin 4)).card = 3 := by
    decide
  have hStdOrient :
      ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → ∀ p₀ p₁ p₂ : Fin 5,
        ¬ (zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert k₁) (0, 1, 2, 3)) p₀ p₁ p₂ = true ∧
           zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert k₂) (0, 1, 2, 3)) p₀ p₁ p₂ = true) := by
    decide
  have hIdx4Props : ∀ {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset τ).card = 4 →
      let idx4 : Fin 4 → Fin m := ![τ.1, τ.2.1, τ.2.2.1, τ.2.2.2]
      (Finset.univ : Finset (Fin 4)).image idx4 = zhTetFinset τ ∧
      Function.Injective idx4 := by
    intro m τ hcard4 idx4
    have huniv4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    have hImg : (Finset.univ : Finset (Fin 4)).image idx4 = zhTetFinset τ := by
      rw [huniv4]
      simp [idx4, zhTetFinset]
    have hInjOn : Set.InjOn idx4 ↑(Finset.univ : Finset (Fin 4)) :=
      Finset.injOn_of_card_image_eq (by rw [hImg, hcard4]; decide)
    exact ⟨hImg, fun i j hij =>
      hInjOn (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ j)) hij⟩
  have hOriMemCard : ∀ {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m) (x y z : Fin m),
      (zhTetFinset τ).card = 4 →
      zhTetHasOrientedFace τ x y z = true →
      ({x, y, z} : Finset (Fin m)) ⊆ zhTetFinset τ ∧
      ({x, y, z} : Finset (Fin m)).card = 3 := by
    intro m τ x y z hcard4 hOri
    have hMem : x ∈ zhTetFinset τ ∧ y ∈ zhTetFinset τ ∧ z ∈ zhTetFinset τ := by
      unfold zhTetHasOrientedFace zhEvenCycle3 at hOri
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hOri
      rcases hOri with (((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
        (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
        (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
        (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        simp [zhTetFinset]
    have hSub : ({x, y, z} : Finset (Fin m)) ⊆ zhTetFinset τ := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact hMem
    let idx4 : Fin 4 → Fin m := ![τ.1, τ.2.1, τ.2.2.1, τ.2.2.2]
    obtain ⟨hImg4, hInj4⟩ := hIdx4Props τ hcard4
    rw [← hImg4] at hMem
    obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp hMem.1
    obtain ⟨b, _, hb_eq⟩ := Finset.mem_image.mp hMem.2.1
    obtain ⟨c, _, hc_eq⟩ := Finset.mem_image.mp hMem.2.2
    have hτ_eq : τ = fc1iMapTet4 idx4 (0, 1, 2, 3) := rfl
    rw [hτ_eq, ← ha_eq, ← hb_eq, ← hc_eq] at hOri
    rw [hMapOri idx4 hInj4] at hOri
    have hc3 : ({a, b, c} : Finset (Fin 4)).card = 3 := hStdOriCard3 a b c hOri
    have hImg3 : ({a, b, c} : Finset (Fin 4)).image idx4 = {x, y, z} := by
      dsimp only [idx4]
      simp only [Finset.image_insert, Finset.image_singleton, ha_eq, hb_eq, hc_eq]
    have hcard_xyz : ({x, y, z} : Finset (Fin m)).card = 3 := by
      rw [← hImg3, Finset.card_image_of_injective _ hInj4, hc3]
    exact ⟨hSub, hcard_xyz⟩

  have hC6 : ∀ τ'₁ ∈ tets', ∀ τ'₂ ∈ tets', τ'₁ ≠ τ'₂ →
      ∀ x y z : Fin (M.n + 1),
        ¬ (zhTetHasOrientedFace τ'₁ x y z = true ∧ zhTetHasOrientedFace τ'₂ x y z = true) := by
    intro τ'₁ hτ'₁ τ'₂ hτ'₂ hne x y z ⟨hOri₁, hOri₂⟩
    obtain ⟨hSub₁, hxyz_card⟩ := hOriMemCard τ'₁ x y z (hC3 τ'₁ hτ'₁) hOri₁
    obtain ⟨hSub₂, _⟩ := hOriMemCard τ'₂ x y z (hC3 τ'₂ hτ'₂) hOri₂
    rcases List.mem_flatMap.mp hτ'₁ with ⟨τ₁, hτ₁, h₁_in⟩
    rcases List.mem_flatMap.mp hτ'₂ with ⟨τ₂, hτ₂, h₂_in⟩
    by_cases hτ₁₂ : τ₁ = τ₂
    · subst hτ₁₂
      dsimp only [emit] at h₁_in h₂_in
      split_ifs at h₁_in h₂_in with hP
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁_in h₂_in
        have hEx1 : ∃ a₁ ∈ zhTetFinset τ₁, τ'₁ = fc1iMapTet4 (fc1iRepVert a₁) τ₁ := by
          rcases h₁_in with rfl | rfl | rfl
          · exact ⟨q₀, hP.1, rfl⟩
          · exact ⟨q₁, hP.2.1, rfl⟩
          · exact ⟨q₂, hP.2.2, rfl⟩
        have hEx2 : ∃ a₂ ∈ zhTetFinset τ₁, τ'₂ = fc1iMapTet4 (fc1iRepVert a₂) τ₁ := by
          rcases h₂_in with rfl | rfl | rfl
          · exact ⟨q₀, hP.1, rfl⟩
          · exact ⟨q₁, hP.2.1, rfl⟩
          · exact ⟨q₂, hP.2.2, rfl⟩
        obtain ⟨a₁, ha₁_mem, rfl⟩ := hEx1
        obtain ⟨a₂, ha₂_mem, rfl⟩ := hEx2
        have ha₁₂ : a₁ ≠ a₂ := fun h => hne (h ▸ rfl)
        let idx4 : Fin 4 → Fin M.n := ![τ₁.1, τ₁.2.1, τ₁.2.2.1, τ₁.2.2.2]
        obtain ⟨hImg4, hInj4⟩ := hIdx4Props τ₁ (hM_card4 τ₁ hτ₁)
        rw [← hImg4] at ha₁_mem ha₂_mem
        rcases Finset.mem_image.mp ha₁_mem with ⟨k₁, _, rfl⟩
        rcases Finset.mem_image.mp ha₂_mem with ⟨k₂, _, rfl⟩
        have hk₁₂ : k₁ ≠ k₂ := fun h => ha₁₂ (congrArg idx4 h)
        let idx5 : Fin 5 → Fin (M.n + 1) := Fin.lastCases (Fin.last M.n) (Fin.castSucc ∘ idx4)
        have hInj5 : Function.Injective idx5 := by
          intro i j hij
          refine Fin.lastCases ?_ (fun i₀ => ?_) i hij <;>
            refine Fin.lastCases ?_ (fun j₀ => ?_) j
          · intro _; rfl
          · intro h
            dsimp only [idx5, Function.comp] at h
            rw [Fin.lastCases_last, Fin.lastCases_castSucc] at h
            exact absurd h.symm (Fin.castSucc_ne_last _)
          · intro h
            dsimp only [idx5, Function.comp] at h
            rw [Fin.lastCases_castSucc, Fin.lastCases_last] at h
            exact absurd h (Fin.castSucc_ne_last _)
          · intro h
            dsimp only [idx5, Function.comp] at h
            rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at h
            exact congrArg Fin.castSucc (hInj4 (Fin.castSucc_inj.mp h))
        have hComm : ∀ k : Fin 4,
            fc1iMapTet4 (fc1iRepVert (idx4 k)) τ₁ =
              fc1iMapTet4 idx5 (fc1iMapTet4 (fc1iRepVert k) (0, 1, 2, 3)) := by
          intro k
          have hPt : ∀ j : Fin 4, fc1iRepVert (idx4 k) (idx4 j) = idx5 (fc1iRepVert k j) := by
            intro j
            have hjk_iff : idx4 j = idx4 k ↔ j = k := hInj4.eq_iff
            unfold fc1iRepVert
            simp only [hjk_iff]
            split_ifs with hjk
            · dsimp only [idx5]; rw [Fin.lastCases_last]
            · dsimp only [idx5]; rw [Fin.lastCases_castSucc]; rfl
          exact Prod.ext (hPt 0) (Prod.ext (hPt 1) (Prod.ext (hPt 2) (hPt 3)))
        have hInRange5 : ∀ u ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert (idx4 k₁)) τ₁),
            ∃ p : Fin 5, idx5 p = u := by
          intro u hu
          rw [hComm k₁, hMapTetFinset] at hu
          rcases Finset.mem_image.mp hu with ⟨p, _, rfl⟩
          exact ⟨p, rfl⟩
        obtain ⟨p₀, rfl⟩ := hInRange5 x (hSub₁ (by simp))
        obtain ⟨p₁, rfl⟩ := hInRange5 y (hSub₁ (by simp))
        obtain ⟨p₂, rfl⟩ := hInRange5 z (hSub₁ (by simp))
        rw [hComm k₁, hMapOri idx5 hInj5] at hOri₁
        rw [hComm k₂, hMapOri idx5 hInj5] at hOri₂
        exact hStdOrient k₁ k₂ hk₁₂ p₀ p₁ p₂ ⟨hOri₁, hOri₂⟩
      · simp only [List.mem_singleton] at h₁_in h₂_in
        exact hne (h₁_in.trans h₂_in.symm)
    · by_cases hLast : Fin.last M.n ∈ ({x, y, z} : Finset (Fin (M.n + 1)))
      · have hChildOfLast : ∀ (τ : Fin M.n × Fin M.n × Fin M.n × Fin M.n)
            (τ' : Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)),
            τ' ∈ emit τ → Fin.last M.n ∈ zhTetFinset τ' →
            F_M ⊆ zhTetFinset τ ∧ ∃ a ∈ F_M, τ' = fc1iMapTet4 (fc1iRepVert a) τ := by
          intro τ τ' h_in hL
          dsimp only [emit] at h_in
          split_ifs at h_in with hP
          · refine ⟨(hFM_sub_iff _).mp hP, ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h_in
            rcases h_in with rfl | rfl | rfl
            · exact ⟨q₀, by simp [F_M], rfl⟩
            · exact ⟨q₁, by simp [F_M], rfl⟩
            · exact ⟨q₂, by simp [F_M], rfl⟩
          · simp only [List.mem_singleton] at h_in
            subst h_in
            rw [hMapTetFinset] at hL
            exact False.elim (hLastNotMemCast _ hL)
        obtain ⟨hFM₁, a₁, ha₁_FM, rfl⟩ := hChildOfLast τ₁ τ'₁ h₁_in (hSub₁ hLast)
        obtain ⟨hFM₂, a₂, ha₂_FM, rfl⟩ := hChildOfLast τ₂ τ'₂ h₂_in (hSub₂ hLast)
        let E : Finset (Fin M.n) := preSet {x, y, z}
        have hEqXYZ : insert (Fin.last M.n) (E.image Fin.castSucc) = {x, y, z} :=
          hPreMemLast {x, y, z} hLast
        have hE_card : E.card = 2 := by
          have hc : (insert (Fin.last M.n) (E.image Fin.castSucc)).card = 3 := by
            rw [hEqXYZ, hxyz_card]
          rw [Finset.card_insert_of_notMem (hLastNotMemCast _),
              Finset.card_image_of_injective _ (Fin.castSucc_injective M.n)] at hc
          omega
        have hE_sub₁ : E ⊆ zhTetFinset τ₁ ∧ a₁ ∉ E := by
          rw [← hImgSubRep, hMapTetFinset] at *
          exact (Finset.insert_subset_iff.mp (hEqXYZ.symm ▸ hSub₁)).2
        have hE_sub₂ : E ⊆ zhTetFinset τ₂ ∧ a₂ ∉ E := by
          rw [← hImgSubRep, hMapTetFinset] at *
          exact (Finset.insert_subset_iff.mp (hEqXYZ.symm ▸ hSub₂)).2
        have ha_eq : a₁ = a₂ := by
          by_contra ha_ne
          let Q : Finset (Fin M.n) := insert a₁ (insert a₂ E)
          have hQ_card : Q.card = 4 := by
            dsimp only [Q]
            rw [Finset.card_insert_of_notMem (by simp [ha_ne, hE_sub₁.2]),
                Finset.card_insert_of_notMem hE_sub₂.2, hE_card]
          have hQ_sub₁ : Q ⊆ zhTetFinset τ₁ := by
            dsimp only [Q]
            rw [Finset.insert_subset_iff, Finset.insert_subset_iff]
            exact ⟨hFM₁ ha₁_FM, hFM₁ ha₂_FM, hE_sub₁.1⟩
          have hQ_sub₂ : Q ⊆ zhTetFinset τ₂ := by
            dsimp only [Q]
            rw [Finset.insert_subset_iff, Finset.insert_subset_iff]
            exact ⟨hFM₂ ha₁_FM, hFM₂ ha₂_FM, hE_sub₂.1⟩
          have hSetEq₁ : Q = zhTetFinset τ₁ :=
            Finset.eq_of_subset_of_card_le hQ_sub₁ (by rw [hQ_card, hM_card4 τ₁ hτ₁])
          have hSetEq₂ : Q = zhTetFinset τ₂ :=
            Finset.eq_of_subset_of_card_le hQ_sub₂ (by rw [hQ_card, hM_card4 τ₂ hτ₂])
          have hInjSet : ∀ x ∈ M.tets, ∀ y ∈ M.tets, zhTetFinset x = zhTetFinset y → x = y :=
            (List.nodup_map_iff_inj_on (List.Nodup.of_map zhTetFinset hM_nd)).mp hM_nd
          exact hτ₁₂ (hInjSet τ₁ hτ₁ τ₂ hτ₂ (hSetEq₁.symm.trans hSetEq₂))
        subst ha_eq
        let pre : Fin (M.n + 1) → Fin M.n := Fin.lastCases a₁ id
        have hRepPre : ∀ w ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert a₁) τ₁),
            fc1iRepVert a₁ (pre w) = w := by
          intro w hw
          rw [hMapTetFinset] at hw
          rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
          by_cases hua : u = a₁
          · subst hua
            have h1 : fc1iRepVert u u = Fin.last M.n := by simp [fc1iRepVert]
            rw [h1]; dsimp only [pre]; rw [Fin.lastCases_last, h1]
          · have h1 : fc1iRepVert a₁ u = Fin.castSucc u := by simp [fc1iRepVert, hua]
            rw [h1]; dsimp only [pre]; rw [Fin.lastCases_castSucc]; exact h1
        have hx_pre := hRepPre x (hSub₁ (by simp))
        have hy_pre := hRepPre y (hSub₁ (by simp))
        have hz_pre := hRepPre z (hSub₁ (by simp))
        rw [← hx_pre, ← hy_pre, ← hz_pre, hMapOri _ (hInj_rep a₁)] at hOri₁ hOri₂
        exact hM_ori τ₁ hτ₁ τ₂ hτ₂ hτ₁₂ (pre x) (pre y) (pre z) ⟨hOri₁, hOri₂⟩
      · have hCastOfNotLast : ∀ w : Fin (M.n + 1), w ≠ Fin.last M.n → ∃ u : Fin M.n, Fin.castSucc u = w := by
          intro w hw
          refine Fin.lastCases ?_ (fun u _ => ⟨u, rfl⟩) w hw
          exact fun h => False.elim (h rfl)
        obtain ⟨x₀', rfl⟩ := hCastOfNotLast x (fun h => hLast (by simp [h]))
        obtain ⟨y₀', rfl⟩ := hCastOfNotLast y (fun h => hLast (by simp [h]))
        obtain ⟨z₀', rfl⟩ := hCastOfNotLast z (fun h => hLast (by simp [h]))
        have hPullCast : ∀ (τ : Fin M.n × Fin M.n × Fin M.n × Fin M.n)
            (τ' : Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)),
            τ' ∈ emit τ →
            ({Fin.castSucc x₀', Fin.castSucc y₀', Fin.castSucc z₀'} : Finset (Fin (M.n + 1))) ⊆ zhTetFinset τ' →
            zhTetHasOrientedFace τ' (Fin.castSucc x₀') (Fin.castSucc y₀') (Fin.castSucc z₀') =
              zhTetHasOrientedFace τ x₀' y₀' z₀' := by
          intro τ τ' h_in hSub
          dsimp only [emit] at h_in
          split_ifs at h_in with hP
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h_in
            have hEx : ∃ a : Fin M.n, τ' = fc1iMapTet4 (fc1iRepVert a) τ := by
              rcases h_in with rfl | rfl | rfl
              · exact ⟨q₀, rfl⟩
              · exact ⟨q₁, rfl⟩
              · exact ⟨q₂, rfl⟩
            obtain ⟨a, rfl⟩ := hEx
            have hx' := (hCastMemRepIff (zhTetFinset τ) a x₀').mp
              (by rw [← hMapTetFinset]; exact hSub (by simp))
            have hy' := (hCastMemRepIff (zhTetFinset τ) a y₀').mp
              (by rw [← hMapTetFinset]; exact hSub (by simp))
            have hz' := (hCastMemRepIff (zhTetFinset τ) a z₀').mp
              (by rw [← hMapTetFinset]; exact hSub (by simp))
            have hrx : fc1iRepVert a x₀' = Fin.castSucc x₀' := by simp [fc1iRepVert, hx'.2]
            have hry : fc1iRepVert a y₀' = Fin.castSucc y₀' := by simp [fc1iRepVert, hy'.2]
            have hrz : fc1iRepVert a z₀' = Fin.castSucc z₀' := by simp [fc1iRepVert, hz'.2]
            rw [← hrx, ← hry, ← hrz, hMapOri (fc1iRepVert a) (hInj_rep a)]
          · simp only [List.mem_singleton] at h_in
            subst h_in
            exact hMapOri Fin.castSucc (Fin.castSucc_injective M.n) τ x₀' y₀' z₀'
        rw [hPullCast τ₁ τ'₁ h₁_in hSub₁] at hOri₁
        rw [hPullCast τ₂ τ'₂ h₂_in hSub₂] at hOri₂
        exact hM_ori τ₁ hτ₁ τ₂ hτ₂ hτ₁₂ x₀' y₀' z₀' ⟨hOri₁, hOri₂⟩

  
  let isSph : ∀ (k : ℕ), List (Finset (Fin k)) → Prop := fun k T =>
    IsClosedCombSurf2 k T ∧
    IsSimpleGraphConn (surf2Verts k T) T ∧
    ((surf2Verts k T).card : ℤ) - ((surf2Edges k T).card : ℤ) + (T.length : ℤ) = 2
  let lkM : Fin M.n → List (Finset (Fin M.n)) := fun v =>
    (M.tets.filter (fun τ => decide (v ∈ zhTetFinset τ))).map (fun τ => zhTetFinset τ \ {v})
  let lkM' : Fin (M.n + 1) → List (Finset (Fin (M.n + 1))) := fun v' =>
    (tets'.filter (fun τ' => decide (v' ∈ zhTetFinset τ'))).map (fun τ' => zhTetFinset τ' \ {v'})
  let oct5 : List (Finset (Fin 5)) :=
    [({3, 1, 2} : Finset (Fin 5)), ({3, 0, 2} : Finset (Fin 5)), ({3, 0, 1} : Finset (Fin 5)),
     ({4, 1, 2} : Finset (Fin 5)), ({4, 0, 2} : Finset (Fin 5)), ({4, 0, 1} : Finset (Fin 5))]
  have hOct5 : isSph 5 oct5 := by
    have hConnOfHub : ∀ (V : Finset (Fin 5)) (C : List (Finset (Fin 5))),
        V.Nonempty →
        (∃ h : Fin 5, ∀ u ∈ V,
          u = h ∨ (∃ c ∈ C, u ∈ c ∧ h ∈ c) ∨
          (∃ m : Fin 5, (∃ c ∈ C, u ∈ c ∧ m ∈ c) ∧ (∃ c ∈ C, m ∈ c ∧ h ∈ c))) →
        IsSimpleGraphConn V C := by
      rintro V C hne ⟨h, hHub⟩
      refine ⟨hne, fun u hu w hw => ?_⟩
      have hTo : Relation.ReflTransGen (fun a b => ∃ c ∈ C, a ∈ c ∧ b ∈ c) u h := by
        rcases hHub u hu with rfl | h1 | ⟨m, hm1, hm2⟩
        · exact .refl
        · exact .single h1
        · exact .head hm1 (.single hm2)
      have hFrom : Relation.ReflTransGen (fun a b => ∃ c ∈ C, a ∈ c ∧ b ∈ c) h w := by
        rcases hHub w hw with rfl | ⟨c, hc, hw_c, hh_c⟩ | ⟨m, ⟨c₁, hc₁, hw₁, hm₁⟩, ⟨c₂, hc₂, hm₂, hh₂⟩⟩
        · exact .refl
        · exact .single ⟨c, hc, hh_c, hw_c⟩
        · exact .head ⟨c₂, hc₂, hh₂, hm₂⟩ (.single ⟨c₁, hc₁, hm₁, hw₁⟩)
      exact hTo.trans hFrom
    refine ⟨⟨by decide, by decide, by decide, by decide, ?_⟩, ?_, by decide⟩
    · intro v _
      refine ⟨hConnOfHub _ _ ?_ ?_, ?_⟩
      · revert v; decide
      · revert v; decide
      · revert v; decide
    · exact hConnOfHub _ _ (by decide) (by decide)

  have hpa_ne0 : p_a ≠ q₀ := fun h => hpa_not (by simp [F_M, h])
  have hpa_ne1 : p_a ≠ q₁ := fun h => hpa_not (by simp [F_M, h])
  have hpa_ne2 : p_a ≠ q₂ := fun h => hpa_not (by simp [F_M, h])
  have hpb_ne0 : p_b ≠ q₀ := fun h => hpb_not (by simp [F_M, h])
  have hpb_ne1 : p_b ≠ q₁ := fun h => hpb_not (by simp [F_M, h])
  have hpb_ne2 : p_b ≠ q₂ := fun h => hpb_not (by simp [F_M, h])
  let g5 : Fin 5 → Fin (M.n + 1) :=
    ![Fin.castSucc q₀, Fin.castSucc q₁, Fin.castSucc q₂, Fin.castSucc p_a, Fin.castSucc p_b]
  have hg5_inj : Function.Injective g5 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [g5] at hij
    all_goals first
      | rfl
      | exact False.elim (hq₀₁ hij)
      | exact False.elim (hq₀₁.symm hij)
      | exact False.elim (hq₀₂ hij)
      | exact False.elim (hq₀₂.symm hij)
      | exact False.elim (hq₁₂ hij)
      | exact False.elim (hq₁₂.symm hij)
      | exact False.elim (hpa_ne0.symm hij)
      | exact False.elim (hpa_ne0 hij)
      | exact False.elim (hpa_ne1.symm hij)
      | exact False.elim (hpa_ne1 hij)
      | exact False.elim (hpa_ne2.symm hij)
      | exact False.elim (hpa_ne2 hij)
      | exact False.elim (hpb_ne0.symm hij)
      | exact False.elim (hpb_ne0 hij)
      | exact False.elim (hpb_ne1.symm hij)
      | exact False.elim (hpb_ne1 hij)
      | exact False.elim (hpb_ne2.symm hij)
      | exact False.elim (hpb_ne2 hij)
      | exact False.elim (hp_ab hij)
      | exact False.elim (hp_ab.symm hij)

  have hLkLast_eq : lkM' (Fin.last M.n) = oct5.map (fun s => s.image g5) := by
    dsimp only [lkM']
    have hDrop : tets'.filter (fun τ' => decide (Fin.last M.n ∈ zhTetFinset τ')) =
        (((M.tets.filter (fun τ => decide (F_M ⊆ zhTetFinset τ))).flatMap emit).filter
          (fun τ' => decide (Fin.last M.n ∈ zhTetFinset τ'))) := by
      refine hFlatFilterDrop M.tets emit _ _ (fun τ _ hq => ?_)
      have hNotFM : ¬ (F_M ⊆ zhTetFinset τ) := of_decide_eq_false hq
      have hNotP : ¬ (q₀ ∈ zhTetFinset τ ∧ q₁ ∈ zhTetFinset τ ∧ q₂ ∈ zhTetFinset τ) :=
        fun h => hNotFM ((hFM_sub_iff _).mp h)
      dsimp only [emit]
      rw [if_neg hNotP]
      simp only [List.filter_cons, List.filter_nil, ite_eq_right_iff, decide_eq_true_eq,
        hMapTetFinset]
      exact fun h => False.elim (hLastNotMemCast _ h)
    rw [hDrop, hDia_eq]
    have hPa : q₀ ∈ zhTetFinset τ_a ∧ q₁ ∈ zhTetFinset τ_a ∧ q₂ ∈ zhTetFinset τ_a :=
      (hFM_sub_iff _).mpr hFM_sub_a
    have hPb : q₀ ∈ zhTetFinset τ_b ∧ q₁ ∈ zhTetFinset τ_b ∧ q₂ ∈ zhTetFinset τ_b :=
      (hFM_sub_iff _).mpr hFM_sub_b
    have hChildLast : ∀ (τ : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (p : Fin M.n),
        zhTetFinset τ = insert p F_M → p ∉ F_M →
        ((emit τ).filter (fun τ' => decide (Fin.last M.n ∈ zhTetFinset τ'))).map
          (fun τ' => zhTetFinset τ' \ {Fin.last M.n}) =
          [({Fin.castSucc p, Fin.castSucc q₁, Fin.castSucc q₂} : Finset (Fin (M.n + 1))),
           ({Fin.castSucc p, Fin.castSucc q₀, Fin.castSucc q₂} : Finset (Fin (M.n + 1))),
           ({Fin.castSucc p, Fin.castSucc q₀, Fin.castSucc q₁} : Finset (Fin (M.n + 1)))] := by
      intro τ p hSet hp_not
      have hFM_τ : F_M ⊆ zhTetFinset τ := by rw [hSet]; exact Finset.subset_insert p F_M
      have hP : q₀ ∈ zhTetFinset τ ∧ q₁ ∈ zhTetFinset τ ∧ q₂ ∈ zhTetFinset τ :=
        (hFM_sub_iff _).mpr hFM_τ
      have hSdiffRep : ∀ (k u v : Fin M.n), k ∈ F_M →
          insert p F_M \ {k} = {p, u, v} →
          zhTetFinset (fc1iMapTet4 (fc1iRepVert k) τ) \ {Fin.last M.n} =
            {Fin.castSucc p, Fin.castSucc u, Fin.castSucc v} := by
        intro k u v hk hSd
        rw [hMapTetFinset, hSet]
        have hSing : ({Fin.last M.n} : Finset (Fin (M.n + 1))) =
            ({k} : Finset (Fin M.n)).image (fc1iRepVert k) := by
          simp [fc1iRepVert]
        rw [hSing, ← Finset.image_sdiff _ _ (hInj_rep k)]
        have hCong : ((insert p F_M \ {k}).image (fc1iRepVert k)) =
            ((insert p F_M \ {k}).image Fin.castSucc) := by
          refine Finset.image_congr (fun w hw => ?_)
          have hwk : w ≠ k := by
            have hm := (Finset.mem_sdiff.mp hw).2
            rwa [Finset.mem_singleton] at hm
          simp [fc1iRepVert, hwk]
        rw [hCong, hSd]
        simp only [Finset.image_insert, Finset.image_singleton]
      have hp0 : p ≠ q₀ := fun h => hp_not (by simp [F_M, h])
      have hp1 : p ≠ q₁ := fun h => hp_not (by simp [F_M, h])
      have hp2 : p ≠ q₂ := fun h => hp_not (by simp [F_M, h])
      have hSd0 : insert p F_M \ {q₀} = {p, q₁, q₂} := by
        ext w; simp only [F_M, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · exact Or.inl rfl
          · exact False.elim (hne rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, hp0⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hq₀₁.symm⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hq₀₂.symm⟩
      have hSd1 : insert p F_M \ {q₁} = {p, q₀, q₂} := by
        ext w; simp only [F_M, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact False.elim (hne rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, hp1⟩
          · exact ⟨Or.inr (Or.inl rfl), hq₀₁⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hq₁₂.symm⟩
      have hSd2 : insert p F_M \ {q₂} = {p, q₀, q₁} := by
        ext w; simp only [F_M, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact False.elim (hne rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, hp2⟩
          · exact ⟨Or.inr (Or.inl rfl), hq₀₂⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hq₁₂⟩
      dsimp only [emit]
      rw [if_pos hP]
      have hL0 : Fin.last M.n ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₀) τ) := by
        rw [hMapTetFinset]; exact hLastMemRep _ q₀ hP.1
      have hL1 : Fin.last M.n ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₁) τ) := by
        rw [hMapTetFinset]; exact hLastMemRep _ q₁ hP.2.1
      have hL2 : Fin.last M.n ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₂) τ) := by
        rw [hMapTetFinset]; exact hLastMemRep _ q₂ hP.2.2
      simp only [List.filter_cons, List.filter_nil, hL0, hL1, hL2, decide_true, ↓reduceIte,
        List.map_cons, List.map_nil,
        hSdiffRep q₀ q₁ q₂ (by simp [F_M]) hSd0,
        hSdiffRep q₁ q₀ q₂ (by simp [F_M]) hSd1,
        hSdiffRep q₂ q₀ q₁ (by simp [F_M]) hSd2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
      List.map_append, hChildLast τ_a p_a hτ_a_set hpa_not, hChildLast τ_b p_b hτ_b_set hpb_not]
    simp [oct5, g5, Finset.image_insert, Finset.image_singleton]

  have hFilterMapFlatMap : ∀ {α β γ : Type} (L : List α) (P : α → Prop) [DecidablePred P]
      (fn : α → β) (G : β → List γ),
      ((L.filter (fun x => decide (P x))).map fn).flatMap G =
        L.flatMap (fun x => if P x then G (fn x) else []) := by
    intro α β γ L P _ fn G
    induction L with
    | nil => rfl
    | cons hd tl ih =>
        rw [List.filter_cons, List.flatMap_cons]
        by_cases hP : P hd <;> simp [hP, ih]
  have hRepSdiff : ∀ (S : Finset (Fin M.n)) (target v : Fin M.n), target ≠ v →
      S.image (fc1iRepVert target) \ {Fin.castSucc v} =
        (S \ {v}).image (fc1iRepVert target) := by
    intro S target v hne
    have hSing : ({Fin.castSucc v} : Finset (Fin (M.n + 1))) =
        ({v} : Finset (Fin M.n)).image (fc1iRepVert target) := by
      simp [fc1iRepVert, hne.symm]
    rw [hSing, ← Finset.image_sdiff _ _ (hInj_rep target)]
  have hCastSdiff : ∀ (S : Finset (Fin M.n)) (v : Fin M.n),
      S.image Fin.castSucc \ {Fin.castSucc v} = (S \ {v}).image Fin.castSucc := by
    intro S v
    rw [← Finset.image_singleton, ← Finset.image_sdiff _ _ (Fin.castSucc_injective M.n)]
  have hLkM'_flat : ∀ v : Fin M.n,
      lkM' (Fin.castSucc v) = M.tets.flatMap (fun τ =>
        (((emit τ).filter (fun τ' => decide (Fin.castSucc v ∈ zhTetFinset τ'))).map
          (fun τ' => zhTetFinset τ' \ {Fin.castSucc v}))) := by
    intro v
    dsimp only [lkM', tets']
    rw [List.filter_flatMap, List.map_flatMap]
  have hEdgeMult2 : ∀ (u x y : Fin M.n),
      u ≠ x → u ≠ y → ({u, x, y} : Finset (Fin M.n)) = F_M →
      ((lkM u).filter (fun f => decide ({x, y} ⊆ f))).length = 2 := by
    intro u x y hux huy hSetFM
    dsimp only [lkM]
    rw [List.filter_map, List.length_map, List.filter_filter]
    dsimp only [Function.comp]
    have hPredEq : (fun τ : Fin M.n × Fin M.n × Fin M.n × Fin M.n =>
        (decide ({x, y} ⊆ zhTetFinset τ \ {u}) && decide (u ∈ zhTetFinset τ))) =
        (fun τ => decide (F_M ⊆ zhTetFinset τ)) := by
      funext τ
      have hIff : ({x, y} ⊆ zhTetFinset τ \ {u} ∧ u ∈ zhTetFinset τ) ↔ F_M ⊆ zhTetFinset τ := by
        rw [← hSetFM]
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_sdiff,
          Finset.mem_singleton, hux.symm, huy.symm, not_false_eq_true, and_true]
        tauto
      by_cases hFM : F_M ⊆ zhTetFinset τ
      · obtain ⟨h1, h2⟩ := hIff.mpr hFM
        simp [hFM, h1, h2]
      · have hnot : ¬ ({x, y} ⊆ zhTetFinset τ \ {u} ∧ u ∈ zhTetFinset τ) :=
          fun h => hFM (hIff.mp h)
        by_cases h1 : {x, y} ⊆ zhTetFinset τ \ {u} <;>
          by_cases h2 : u ∈ zhTetFinset τ
        · exact False.elim (hnot ⟨h1, h2⟩)
        · simp [hFM, h1, h2]
        · simp [hFM, h1, h2]
        · simp [hFM, h1, h2]
    rw [hPredEq, hDia_len]

  have hLiftEq : ∀ (v : Fin M.n) (L : List (Finset (Fin (M.n + 1)))),
      lkM' (Fin.castSucc v) = L →
      ((isSph M.n (lkM v) → isSph (M.n + 1) L) ∧
        (IsCombDisk2 M.n (lkM v) →
          IsCombDisk2 (M.n + 1) L ∧
          ∀ e' : Finset (Fin (M.n + 1)),
            e' ∈ surf2BdryEdges (M.n + 1) L ↔
              ∃ e₀ ∈ surf2BdryEdges M.n (lkM v), e' = e₀.image Fin.castSucc)) →
      (isSph M.n (lkM v) → isSph (M.n + 1) (lkM' (Fin.castSucc v))) ∧
      (IsCombDisk2 M.n (lkM v) →
        IsCombDisk2 (M.n + 1) (lkM' (Fin.castSucc v)) ∧
        ∀ e' : Finset (Fin (M.n + 1)),
          e' ∈ surf2BdryEdges (M.n + 1) (lkM' (Fin.castSucc v)) ↔
            ∃ e₀ ∈ surf2BdryEdges M.n (lkM v), e' = e₀.image Fin.castSucc) := by
    intro v L hEq hL
    subst hEq
    exact hL

  have hC7 : ∀ v' : Fin M'.n,
      ((∀ F' : Finset (Fin M'.n), M'.isBdryFace F' → v' ∉ F') →
        IsClosedCombSurf2 M'.n (lkM' v') ∧
        IsSimpleGraphConn (surf2Verts M'.n (lkM' v')) (lkM' v') ∧
        ((surf2Verts M'.n (lkM' v')).card : ℤ) - ((surf2Edges M'.n (lkM' v')).card : ℤ) +
          ((lkM' v').length : ℤ) = 2) ∧
      ((∃ F' : Finset (Fin M'.n), M'.isBdryFace F' ∧ v' ∈ F') →
        IsCombDisk2 M'.n (lkM' v') ∧
        (∀ e' : Finset (Fin M'.n),
          e' ∈ surf2BdryEdges M'.n (lkM' v') ↔
            (e'.card = 2 ∧ v' ∉ e' ∧ M'.isBdryFace (insert v' e'))) ∧
        M'.closedStar v' ∩ M'.bdryCarrier =
          {w' : Fin M'.n → ℝ | ∃ F' : Finset (Fin M'.n),
            M'.isBdryFace F' ∧ v' ∈ F' ∧ w' ∈ zhSimplexCarrier M'.n F'}) := by
    change ∀ v' : Fin (M.n + 1),
      ((∀ F' : Finset (Fin (M.n + 1)), M'.isBdryFace F' → v' ∉ F') →
        isSph (M.n + 1) (lkM' v')) ∧
      ((∃ F' : Finset (Fin (M.n + 1)), M'.isBdryFace F' ∧ v' ∈ F') →
        IsCombDisk2 (M.n + 1) (lkM' v') ∧
        (∀ e' : Finset (Fin (M.n + 1)),
          e' ∈ surf2BdryEdges (M.n + 1) (lkM' v') ↔
            (e'.card = 2 ∧ v' ∉ e' ∧ M'.isBdryFace (insert v' e'))) ∧
        M'.closedStar v' ∩ M'.bdryCarrier =
          {w' : Fin (M.n + 1) → ℝ | ∃ F' : Finset (Fin (M.n + 1)),
            M'.isBdryFace F' ∧ v' ∈ F' ∧ w' ∈ zhSimplexCarrier (M.n + 1) F'})
    intro v'
    refine Fin.lastCases ?_ (fun v => ?_) v'
    · constructor
      · intro _
        rw [hLkLast_eq]
        exact (hRelabel 5 (M.n + 1) oct5 g5 hg5_inj).1 hOct5
      · rintro ⟨F', hF', hmem⟩
        rcases (hBdryIff F').mp hF' with ⟨F, _, rfl⟩
        exact False.elim (hLastNotMemCast F hmem)
    · have hTrans :
          (isSph M.n (lkM v) → isSph (M.n + 1) (lkM' (Fin.castSucc v))) ∧
          (IsCombDisk2 M.n (lkM v) →
            IsCombDisk2 (M.n + 1) (lkM' (Fin.castSucc v)) ∧
            ∀ e' : Finset (Fin (M.n + 1)),
              e' ∈ surf2BdryEdges (M.n + 1) (lkM' (Fin.castSucc v)) ↔
                ∃ e₀ ∈ surf2BdryEdges M.n (lkM v), e' = e₀.image Fin.castSucc) := by
        by_cases hv0 : v = q₀
        · subst hv0
          have hMult : ((lkM v).filter (fun f => decide ({q₂, q₁} ⊆ f))).length = 2 :=
            hEdgeMult2 v q₂ q₁ hq₀₂ hq₀₁ (by ext u; simp [F_M]; tauto)
          have hLkEq : lkM' (Fin.castSucc v) =
              (lkM v).flatMap (fun f =>
                if q₂ ∈ f ∧ q₁ ∈ f then
                  [f.image (fc1iRepVert q₁), f.image (fc1iRepVert q₂)]
                else
                  [f.image Fin.castSucc]) := by
            rw [hLkM'_flat v, hFilterMapFlatMap]
            refine List.flatMap_congr (fun τ _ => ?_)
            dsimp only [emit]
            by_cases hv_τ : v ∈ zhTetFinset τ
            · rw [if_pos hv_τ]
              have hIff : (q₂ ∈ zhTetFinset τ \ {v} ∧ q₁ ∈ zhTetFinset τ \ {v}) ↔
                  (v ∈ zhTetFinset τ ∧ q₁ ∈ zhTetFinset τ ∧ q₂ ∈ zhTetFinset τ) := by
                simp only [Finset.mem_sdiff, Finset.mem_singleton, hq₀₂.symm, hq₀₁.symm,
                  not_false_eq_true, and_true, hv_τ, true_and, and_comm]
              split_ifs with hP hSub hSub
              · have h0 : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert v) τ) := by
                  rw [hMapTetFinset, hCastMemRepIff]; simp
                have h1 : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₁) τ) := by
                  rw [hMapTetFinset, hCastMemRepIff]; exact ⟨hv_τ, hq₀₁⟩
                have h2 : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₂) τ) := by
                  rw [hMapTetFinset, hCastMemRepIff]; exact ⟨hv_τ, hq₀₂⟩
                simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, h0, h1, h2,
                  ↓reduceIte, List.map_cons, List.map_nil]
                simp only [hMapTetFinset, hRepSdiff _ q₁ v hq₀₁.symm, hRepSdiff _ q₂ v hq₀₂.symm]
              · exact False.elim (hSub (hIff.mpr hP))
              · exact False.elim (hP (hIff.mp hSub))
              · have hc : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc τ) := by
                  rw [hMapTetFinset]; exact Finset.mem_image_of_mem _ hv_τ
                simp only [List.filter_cons, List.filter_nil, hc, decide_true, ↓reduceIte,
                  List.map_cons, List.map_nil]
                simp only [hMapTetFinset, hCastSdiff]
            · rw [if_neg hv_τ]
              have hNotP : ¬ (v ∈ zhTetFinset τ ∧ q₁ ∈ zhTetFinset τ ∧ q₂ ∈ zhTetFinset τ) :=
                fun h => hv_τ h.1
              rw [if_neg hNotP]
              have hnc : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc τ) := by
                rw [hMapTetFinset]
                exact fun hm => hv_τ ((Fin.castSucc_injective M.n).mem_finset_image.mp hm)
              simp [hnc]
          exact hLiftEq v _ hLkEq (hEdgeSub M.n (lkM v) q₂ q₁ hq₁₂.symm hMult)
        · by_cases hv1 : v = q₁
          · subst hv1
            have hMult : ((lkM v).filter (fun f => decide ({q₂, q₀} ⊆ f))).length = 2 :=
              hEdgeMult2 v q₂ q₀ hq₁₂ hq₀₁.symm (by ext u; simp [F_M]; tauto)
            have hLkEq : lkM' (Fin.castSucc v) =
                (lkM v).flatMap (fun f =>
                  if q₂ ∈ f ∧ q₀ ∈ f then
                    [f.image (fc1iRepVert q₀), f.image (fc1iRepVert q₂)]
                  else
                    [f.image Fin.castSucc]) := by
              rw [hLkM'_flat v, hFilterMapFlatMap]
              refine List.flatMap_congr (fun τ _ => ?_)
              dsimp only [emit]
              by_cases hv_τ : v ∈ zhTetFinset τ
              · rw [if_pos hv_τ]
                have hIff : (q₂ ∈ zhTetFinset τ \ {v} ∧ q₀ ∈ zhTetFinset τ \ {v}) ↔
                    (q₀ ∈ zhTetFinset τ ∧ v ∈ zhTetFinset τ ∧ q₂ ∈ zhTetFinset τ) := by
                  simp only [Finset.mem_sdiff, Finset.mem_singleton, hq₁₂.symm, hq₀₁,
                    not_false_eq_true, and_true, hv_τ, true_and, and_comm]
                split_ifs with hP hSub hSub
                · have h0 : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₀) τ) := by
                    rw [hMapTetFinset, hCastMemRepIff]; exact ⟨hv_τ, hq₀₁.symm⟩
                  have h1 : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert v) τ) := by
                    rw [hMapTetFinset, hCastMemRepIff]; simp
                  have h2 : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₂) τ) := by
                    rw [hMapTetFinset, hCastMemRepIff]; exact ⟨hv_τ, hq₁₂⟩
                  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, h0, h1, h2,
                    ↓reduceIte, List.map_cons, List.map_nil]
                  simp only [hMapTetFinset, hRepSdiff _ q₀ v hq₀₁, hRepSdiff _ q₂ v hq₁₂.symm]
                · exact False.elim (hSub (hIff.mpr hP))
                · exact False.elim (hP (hIff.mp hSub))
                · have hc : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc τ) := by
                    rw [hMapTetFinset]; exact Finset.mem_image_of_mem _ hv_τ
                  simp only [List.filter_cons, List.filter_nil, hc, decide_true, ↓reduceIte,
                    List.map_cons, List.map_nil]
                  simp only [hMapTetFinset, hCastSdiff]
              · rw [if_neg hv_τ]
                have hNotP : ¬ (q₀ ∈ zhTetFinset τ ∧ v ∈ zhTetFinset τ ∧ q₂ ∈ zhTetFinset τ) :=
                  fun h => hv_τ h.2.1
                rw [if_neg hNotP]
                have hnc : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc τ) := by
                  rw [hMapTetFinset]
                  exact fun hm => hv_τ ((Fin.castSucc_injective M.n).mem_finset_image.mp hm)
                simp [hnc]
            exact hLiftEq v _ hLkEq (hEdgeSub M.n (lkM v) q₂ q₀ hq₀₂.symm hMult)
          · by_cases hv2 : v = q₂
            · subst hv2
              have hMult : ((lkM v).filter (fun f => decide ({q₁, q₀} ⊆ f))).length = 2 :=
                hEdgeMult2 v q₁ q₀ hq₁₂.symm hq₀₂.symm (by ext u; simp [F_M]; tauto)
              have hLkEq : lkM' (Fin.castSucc v) =
                  (lkM v).flatMap (fun f =>
                    if q₁ ∈ f ∧ q₀ ∈ f then
                      [f.image (fc1iRepVert q₀), f.image (fc1iRepVert q₁)]
                    else
                      [f.image Fin.castSucc]) := by
                rw [hLkM'_flat v, hFilterMapFlatMap]
                refine List.flatMap_congr (fun τ _ => ?_)
                dsimp only [emit]
                by_cases hv_τ : v ∈ zhTetFinset τ
                · rw [if_pos hv_τ]
                  have hIff : (q₁ ∈ zhTetFinset τ \ {v} ∧ q₀ ∈ zhTetFinset τ \ {v}) ↔
                      (q₀ ∈ zhTetFinset τ ∧ q₁ ∈ zhTetFinset τ ∧ v ∈ zhTetFinset τ) := by
                    simp only [Finset.mem_sdiff, Finset.mem_singleton, hq₁₂, hq₀₂,
                      not_false_eq_true, and_true, hv_τ]
                    tauto
                  split_ifs with hP hSub hSub
                  · have h0 : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₀) τ) := by
                      rw [hMapTetFinset, hCastMemRepIff]; exact ⟨hv_τ, hq₀₂.symm⟩
                    have h1 : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₁) τ) := by
                      rw [hMapTetFinset, hCastMemRepIff]; exact ⟨hv_τ, hq₁₂.symm⟩
                    have h2 : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert v) τ) := by
                      rw [hMapTetFinset, hCastMemRepIff]; simp
                    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, h0, h1, h2,
                      ↓reduceIte, List.map_cons, List.map_nil]
                    simp only [hMapTetFinset, hRepSdiff _ q₀ v hq₀₂, hRepSdiff _ q₁ v hq₁₂]
                  · exact False.elim (hSub (hIff.mpr hP))
                  · exact False.elim (hP (hIff.mp hSub))
                  · have hc : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc τ) := by
                      rw [hMapTetFinset]; exact Finset.mem_image_of_mem _ hv_τ
                    simp only [List.filter_cons, List.filter_nil, hc, decide_true, ↓reduceIte,
                      List.map_cons, List.map_nil]
                    simp only [hMapTetFinset, hCastSdiff]
                · rw [if_neg hv_τ]
                  have hNotP : ¬ (q₀ ∈ zhTetFinset τ ∧ q₁ ∈ zhTetFinset τ ∧ v ∈ zhTetFinset τ) :=
                    fun h => hv_τ h.2.2
                  rw [if_neg hNotP]
                  have hnc : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc τ) := by
                    rw [hMapTetFinset]
                    exact fun hm => hv_τ ((Fin.castSucc_injective M.n).mem_finset_image.mp hm)
                  simp [hnc]
              exact hLiftEq v _ hLkEq (hEdgeSub M.n (lkM v) q₁ q₀ hq₀₁.symm hMult)
            · have hv_not_FM : v ∉ F_M := by simp [F_M, hv0, hv1, hv2]
              by_cases hv_apex : v = p_a ∨ v = p_b
              · have hFM_in_lk : F_M ∈ lkM v := by
                  rcases hv_apex with rfl | rfl
                  · refine List.mem_map.mpr ⟨τ_a, List.mem_filter.mpr ⟨hτ_a_mem, ?_⟩, ?_⟩
                    · rw [hτ_a_set]; simp
                    · rw [hτ_a_set, Finset.sdiff_singleton_eq_erase, Finset.erase_insert hpa_not]
                  · refine List.mem_map.mpr ⟨τ_b, List.mem_filter.mpr ⟨hτ_b_mem, ?_⟩, ?_⟩
                    · rw [hτ_b_set]; simp
                    · rw [hτ_b_set, Finset.sdiff_singleton_eq_erase, Finset.erase_insert hpb_not]
                have hLkEq : lkM' (Fin.castSucc v) =
                    (lkM v).flatMap (fun f =>
                      if f = F_M then
                        [f.image (fc1iRepVert q₀), f.image (fc1iRepVert q₁), f.image (fc1iRepVert q₂)]
                      else
                        [f.image Fin.castSucc]) := by
                  rw [hLkM'_flat v, hFilterMapFlatMap]
                  refine List.flatMap_congr (fun τ hτ => ?_)
                  dsimp only [emit]
                  by_cases hv_τ : v ∈ zhTetFinset τ
                  · rw [if_pos hv_τ]
                    have hIff : (zhTetFinset τ \ {v} = F_M) ↔
                        (q₀ ∈ zhTetFinset τ ∧ q₁ ∈ zhTetFinset τ ∧ q₂ ∈ zhTetFinset τ) := by
                      rw [hFM_sub_iff]
                      constructor
                      · intro hEq
                        rw [← hEq]
                        exact Finset.sdiff_subset
                      · intro hSub
                        have hSubSd : F_M ⊆ zhTetFinset τ \ {v} := by
                          intro u hu
                          exact Finset.mem_sdiff.mpr ⟨hSub hu,
                            Finset.notMem_singleton.mpr (fun heq => hv_not_FM (heq ▸ hu))⟩
                        have hc3 : (zhTetFinset τ \ {v}).card = 3 := by
                          have hadd := Finset.card_sdiff_add_card_eq_card
                            (Finset.singleton_subset_iff.mpr hv_τ)
                          rw [Finset.card_singleton, hM_card4 τ hτ] at hadd
                          omega
                        exact (Finset.eq_of_subset_of_card_le hSubSd (by rw [hc3, hFM_card])).symm
                    split_ifs with hP hEqFM hEqFM
                    · have h0 : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₀) τ) := by
                        rw [hMapTetFinset, hCastMemRepIff]; exact ⟨hv_τ, hv0⟩
                      have h1 : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₁) τ) := by
                        rw [hMapTetFinset, hCastMemRepIff]; exact ⟨hv_τ, hv1⟩
                      have h2 : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₂) τ) := by
                        rw [hMapTetFinset, hCastMemRepIff]; exact ⟨hv_τ, hv2⟩
                      simp only [List.filter_cons, List.filter_nil, h0, h1, h2, decide_true,
                        ↓reduceIte, List.map_cons, List.map_nil]
                      simp only [hMapTetFinset,
                        hRepSdiff _ q₀ v (Ne.symm hv0),
                        hRepSdiff _ q₁ v (Ne.symm hv1),
                        hRepSdiff _ q₂ v (Ne.symm hv2)]
                    · exact False.elim (hEqFM (hIff.mpr hP))
                    · exact False.elim (hP (hIff.mp hEqFM))
                    · have hc : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc τ) := by
                        rw [hMapTetFinset]; exact Finset.mem_image_of_mem _ hv_τ
                      simp only [List.filter_cons, List.filter_nil, hc, decide_true, ↓reduceIte,
                        List.map_cons, List.map_nil]
                      simp only [hMapTetFinset, hCastSdiff]
                  · rw [if_neg hv_τ]
                    split_ifs with hP
                    · have h0 : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₀) τ) := by
                        rw [hMapTetFinset, hCastMemRepIff]; exact fun h => hv_τ h.1
                      have h1 : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₁) τ) := by
                        rw [hMapTetFinset, hCastMemRepIff]; exact fun h => hv_τ h.1
                      have h2 : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₂) τ) := by
                        rw [hMapTetFinset, hCastMemRepIff]; exact fun h => hv_τ h.1
                      simp [h0, h1, h2]
                    · have hnc : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc τ) := by
                        rw [hMapTetFinset]
                        exact fun hm => hv_τ ((Fin.castSucc_injective M.n).mem_finset_image.mp hm)
                      simp [hnc]
                exact hLiftEq v _ hLkEq (hTriSub M.n (lkM v) q₀ q₁ q₂ hq₀₁ hq₀₂ hq₁₂ hFM_in_lk)
              · push_neg at hv_apex
                have hLkEq : lkM' (Fin.castSucc v) = (lkM v).map (fun f => f.image Fin.castSucc) := by
                  rw [← List.flatMap_singleton' ((lkM v).map (fun f => f.image Fin.castSucc)),
                      List.flatMap_map, hLkM'_flat v, hFilterMapFlatMap]
                  refine List.flatMap_congr (fun τ hτ => ?_)
                  dsimp only [emit]
                  by_cases hP : q₀ ∈ zhTetFinset τ ∧ q₁ ∈ zhTetFinset τ ∧ q₂ ∈ zhTetFinset τ
                  · have hv_not_τ : v ∉ zhTetFinset τ := by
                      intro hv_τ
                      have h_in_dia : τ ∈ M.tets.filter (fun t => decide (F_M ⊆ zhTetFinset t)) :=
                        List.mem_filter.mpr ⟨hτ, decide_eq_true ((hFM_sub_iff _).mp hP)⟩
                      rw [hDia_eq, List.mem_cons, List.mem_singleton] at h_in_dia
                      rcases h_in_dia with rfl | rfl
                      · rw [hτ_a_set, Finset.mem_insert] at hv_τ
                        exact hv_τ.elim hv_apex.1 hv_not_FM
                      · rw [hτ_b_set, Finset.mem_insert] at hv_τ
                        exact hv_τ.elim hv_apex.2 hv_not_FM
                    rw [if_pos hP, if_neg hv_not_τ]
                    have h0 : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₀) τ) := by
                      rw [hMapTetFinset, hCastMemRepIff]; exact fun h => hv_not_τ h.1
                    have h1 : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₁) τ) := by
                      rw [hMapTetFinset, hCastMemRepIff]; exact fun h => hv_not_τ h.1
                    have h2 : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert q₂) τ) := by
                      rw [hMapTetFinset, hCastMemRepIff]; exact fun h => hv_not_τ h.1
                    simp [h0, h1, h2]
                  · rw [if_neg hP]
                    by_cases hv_τ : v ∈ zhTetFinset τ
                    · have hc : Fin.castSucc v ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc τ) := by
                        rw [hMapTetFinset]; exact Finset.mem_image_of_mem _ hv_τ
                      simp only [hv_τ, ↓reduceIte, List.filter_cons, List.filter_nil, hc,
                        decide_true, List.map_cons, List.map_nil]
                      simp only [hMapTetFinset, hCastSdiff]
                    · have hnc : Fin.castSucc v ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc τ) := by
                        rw [hMapTetFinset]
                        exact fun hm => hv_τ ((Fin.castSucc_injective M.n).mem_finset_image.mp hm)
                      simp [hv_τ, hnc]
                exact hLiftEq v _ hLkEq
                  (hRelabel M.n (M.n + 1) (lkM v) Fin.castSucc (Fin.castSucc_injective M.n))

      constructor
      · intro hNoBdry'
        have hNoBdry : ∀ F : Finset (Fin M.n), M.isBdryFace F → v ∉ F := by
          intro F hF hvF
          exact hNoBdry' (F.image Fin.castSucc)
            ((hBdryIff _).mpr ⟨F, hF, rfl⟩) (Finset.mem_image_of_mem _ hvF)
        exact hTrans.1 ((hM_lk v).1 hNoBdry)
      · rintro ⟨F₀', hF₀'_bdry, hv_F₀'⟩
        rcases (hBdryIff F₀').mp hF₀'_bdry with ⟨F₀, hF₀_bdry, rfl⟩
        have hv_F₀ : v ∈ F₀ := (Fin.castSucc_injective M.n).mem_finset_image.mp hv_F₀'
        obtain ⟨hDisk_v, hBdryE_v, hStar_v⟩ := (hM_lk v).2 ⟨F₀, hF₀_bdry, hv_F₀⟩
        obtain ⟨hDisk_v', hBdryE_v'⟩ := hTrans.2 hDisk_v
        refine ⟨hDisk_v', ?_, ?_⟩
        · intro e'
          rw [hBdryE_v' e']
          constructor
          · rintro ⟨e, he, rfl⟩
            obtain ⟨he_card, hv_not_e, hBdry_ins⟩ := (hBdryE_v e).mp he
            refine ⟨by rw [Finset.card_image_of_injective _ (Fin.castSucc_injective M.n), he_card],
              fun hm => hv_not_e ((Fin.castSucc_injective M.n).mem_finset_image.mp hm), ?_⟩
            rw [← Finset.image_insert]
            exact (hBdryIff _).mpr ⟨insert v e, hBdry_ins, rfl⟩
          · rintro ⟨he'_card, hv'_not, hBdry_ins'⟩
            rcases (hBdryIff _).mp hBdry_ins' with ⟨F_e, hFe_bdry, hFe_eq⟩
            have hv_Fe : v ∈ F_e := by
              have hm : Fin.castSucc v ∈ F_e.image Fin.castSucc := by
                rw [← hFe_eq]; exact Finset.mem_insert_self _ _
              exact (Fin.castSucc_injective M.n).mem_finset_image.mp hm
            let e : Finset (Fin M.n) := F_e.erase v
            have he_img : e.image Fin.castSucc = e' := by
              dsimp only [e]
              rw [Finset.image_erase (Fin.castSucc_injective M.n), ← hFe_eq,
                  Finset.erase_insert hv'_not]
            have he_card : e.card = 2 := by
              have hc : (e.image Fin.castSucc).card = 2 := by rw [he_img, he'_card]
              rwa [Finset.card_image_of_injective _ (Fin.castSucc_injective M.n)] at hc
            have hv_not_e : v ∉ e := Finset.notMem_erase v F_e
            have hIns_eq : insert v e = F_e := Finset.insert_erase hv_Fe
            refine ⟨e, (hBdryE_v e).mpr ⟨he_card, hv_not_e, hIns_eq ▸ hFe_bdry⟩, he_img.symm⟩
        · ext w'
          constructor
          · rintro ⟨⟨τ', hτ'_mem, hv_τ', hw'_τ'⟩, ⟨F₁', hF₁'_bdry, hw'_F₁'⟩⟩
            rcases (hBdryIff F₁').mp hF₁'_bdry with ⟨F₁, hF₁_bdry, rfl⟩
            have hw'_last : w' (Fin.last M.n) = 0 :=
              hw'_F₁'.2.2 (Fin.last M.n) (hLastNotMemCast F₁)
            let w₀ : Fin M.n → ℝ := fun i => w' (Fin.castSucc i)
            have hw₀_sum : ∑ i : Fin M.n, w₀ i = 1 := by
              have hs1 : ∑ j : Fin (M.n + 1), w' j = 1 := hw'_τ'.2.1
              rw [Fin.sum_univ_castSucc, hw'_last, add_zero] at hs1
              exact hs1
            have hw₀_bdry : w₀ ∈ M.bdryCarrier := by
              refine ⟨F₁, hF₁_bdry, fun i => hw'_τ'.1 (Fin.castSucc i), hw₀_sum, fun i hi => ?_⟩
              exact hw'_F₁'.2.2 (Fin.castSucc i)
                (fun hm => hi ((Fin.castSucc_injective M.n).mem_finset_image.mp hm))
            rcases List.mem_flatMap.mp hτ'_mem with ⟨τ, hτ_mem, h_in⟩
            have hCastPull : ∀ u : Fin M.n,
                Fin.castSucc u ∈ zhTetFinset τ' → u ∈ zhTetFinset τ := by
              intro u hu_in
              dsimp only [emit] at h_in
              split_ifs at h_in
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h_in
                rcases h_in with rfl | rfl | rfl <;>
                  (rw [hMapTetFinset, hCastMemRepIff] at hu_in; exact hu_in.1)
              · simp only [List.mem_singleton] at h_in
                subst h_in
                rw [hMapTetFinset] at hu_in
                exact (Fin.castSucc_injective M.n).mem_finset_image.mp hu_in
            have hw₀_star : w₀ ∈ M.closedStar v := by
              refine ⟨τ, hτ_mem, hCastPull v hv_τ',
                fun i => hw'_τ'.1 (Fin.castSucc i), hw₀_sum, fun i hi => ?_⟩
              exact hw'_τ'.2.2 (Fin.castSucc i) (fun hm => hi (hCastPull i hm))
            have hw₀_inter : w₀ ∈ M.closedStar v ∩ M.bdryCarrier := ⟨hw₀_star, hw₀_bdry⟩
            rw [hStar_v] at hw₀_inter
            rcases hw₀_inter with ⟨F_v, hFv_bdry, hv_Fv, hw₀_Fv⟩
            refine ⟨F_v.image Fin.castSucc, (hBdryIff _).mpr ⟨F_v, hFv_bdry, rfl⟩,
              Finset.mem_image_of_mem _ hv_Fv, hw'_τ'.1, hw'_τ'.2.1, ?_⟩
            intro j hj_not
            refine Fin.lastCases ?_ (fun i => ?_) j hj_not
            · intro _; exact hw'_last
            · intro hi_not
              exact hw₀_Fv.2.2 i (fun hm => hi_not (Finset.mem_image_of_mem Fin.castSucc hm))
          · rintro ⟨F', hF'_bdry, hv_F', hw'_F'⟩
            have hne : tets'.filter (fun τ' => decide (F' ⊆ zhTetFinset τ')) ≠ [] := by
              rw [← List.length_pos_iff_ne_nil]
              have h1 : (tets'.filter (fun τ' => decide (F' ⊆ zhTetFinset τ'))).length = 1 := hF'_bdry.2
              omega
            obtain ⟨τ', hτ'_filt⟩ := List.exists_mem_of_ne_nil _ hne
            have hτ'_mem : τ' ∈ tets' := (List.mem_filter.mp hτ'_filt).1
            have hF'_sub : F' ⊆ zhTetFinset τ' := of_decide_eq_true (List.mem_filter.mp hτ'_filt).2
            exact ⟨⟨τ', hτ'_mem, hF'_sub hv_F', hw'_F'.1, hw'_F'.2.1,
              fun j hj => hw'_F'.2.2 j (fun hm => hj (hF'_sub hm))⟩,
              ⟨F', hF'_bdry, hw'_F'⟩⟩

  have hFC1' : IsFC1CombMan3 M' := ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7⟩

  
  let π₃ : (Fin (M.n + 1) → ℝ) → (Fin M.n → ℝ) := fun w' i =>
    w' (Fin.castSucc i) +
      w' (Fin.last M.n) *
        ((if i = q₀ then (1 / 3 : ℝ) else 0) +
         (if i = q₁ then (1 / 3 : ℝ) else 0) +
         (if i = q₂ then (1 / 3 : ℝ) else 0))
  let σ₃ : (Fin M.n → ℝ) → (Fin (M.n + 1) → ℝ) := fun w =>
    let μ := min (w q₀) (min (w q₁) (w q₂))
    Fin.lastCases (3 * μ) (fun i =>
      w i - ((if i = q₀ then μ else 0) + (if i = q₁ then μ else 0) + (if i = q₂ then μ else 0)))
  have hDecompVec : ∀ v : Fin M.n → ℝ, v = ∑ i : Fin M.n, v i • Pi.single i (1 : ℝ) := by
    intro v
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne; simp [hne.symm]
    · intro h_abs; exact False.elim (h_abs (Finset.mem_univ j))
  have hι'_eq : ∀ w' : Fin (M.n + 1) → ℝ, ι' w' = ι (π₃ w') := by
    intro w'
    have hRhs : ι (π₃ w') = ∑ i : Fin M.n, (π₃ w' i) • ι (Pi.single i 1) := by
      conv_lhs => rw [hDecompVec (π₃ w')]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => map_smul ι (π₃ w' i) (Pi.single i 1))
    rw [hRhs]
    have hTerm : ∀ i : Fin M.n,
        (π₃ w' i) • ι (Pi.single i 1) =
          w' (Fin.castSucc i) • ι (Pi.single i 1) +
          w' (Fin.last M.n) •
            (((if i = q₀ then (1 / 3 : ℝ) else 0) • ι (Pi.single i 1) +
              (if i = q₁ then (1 / 3 : ℝ) else 0) • ι (Pi.single i 1)) +
             (if i = q₂ then (1 / 3 : ℝ) else 0) • ι (Pi.single i 1)) := by
      intro i
      dsimp only [π₃]
      rw [add_smul, mul_smul, add_smul, add_smul]
    simp_rw [hTerm]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hSumIf : ∀ x : Fin M.n,
        (∑ i : Fin M.n, (if i = x then (1 / 3 : ℝ) else 0) • ι (Pi.single i 1)) =
          (1 / 3 : ℝ) • ι (Pi.single x 1) := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp
      · intro i _ hne; simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ x))
    rw [hSumIf q₀, hSumIf q₁, hSumIf q₂]
    rfl
  have hπ_σ : ∀ w : Fin M.n → ℝ, π₃ (σ₃ w) = w := by
    intro w
    ext i
    dsimp only [π₃, σ₃]
    rw [Fin.lastCases_castSucc, Fin.lastCases_last]
    by_cases hi0 : i = q₀ <;> by_cases hi1 : i = q₁ <;> by_cases hi2 : i = q₂
    · exact absurd (hi0.symm.trans hi1) hq₀₁
    · exact absurd (hi0.symm.trans hi1) hq₀₁
    · exact absurd (hi0.symm.trans hi2) hq₀₂
    · subst hi0; simp only [↓reduceIte, hq₀₁, hq₀₂]; ring
    · exact absurd (hi1.symm.trans hi2) hq₁₂
    · subst hi1; simp only [↓reduceIte, hq₀₁.symm, hq₁₂]; ring
    · subst hi2; simp only [↓reduceIte, hq₀₂.symm, hq₁₂.symm]; ring
    · simp only [hi0, hi1, hi2, ↓reduceIte]; ring
  have hSum_π : ∀ w' : Fin (M.n + 1) → ℝ,
      (∑ i : Fin M.n, π₃ w' i) = ∑ j : Fin (M.n + 1), w' j := by
    intro w'
    rw [Fin.sum_univ_castSucc]
    dsimp only [π₃]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : ∀ x : Fin M.n, (∑ i : Fin M.n, if i = x then (1 / 3 : ℝ) else 0) = 1 / 3 := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp
      · intro i _ hne; simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ x))
    rw [h1 q₀, h1 q₁, h1 q₂]
    ring
  have hNoAll3 : ∀ τ' ∈ tets',
      Fin.castSucc q₀ ∉ zhTetFinset τ' ∨
      Fin.castSucc q₁ ∉ zhTetFinset τ' ∨
      Fin.castSucc q₂ ∉ zhTetFinset τ' := by
    intro τ' hτ'
    rcases List.mem_flatMap.mp hτ' with ⟨τ, _, h_in⟩
    dsimp only [emit] at h_in
    split_ifs at h_in with hP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h_in
      rcases h_in with rfl | rfl | rfl
      · left; rw [hMapTetFinset, hCastMemRepIff]; simp
      · right; left; rw [hMapTetFinset, hCastMemRepIff]; simp
      · right; right; rw [hMapTetFinset, hCastMemRepIff]; simp
    · simp only [List.mem_singleton] at h_in
      subst h_in
      rw [hMapTetFinset]
      by_contra hAll
      push_neg at hAll
      exact hP ⟨(Fin.castSucc_injective M.n).mem_finset_image.mp hAll.1,
        (Fin.castSucc_injective M.n).mem_finset_image.mp hAll.2.1,
        (Fin.castSucc_injective M.n).mem_finset_image.mp hAll.2.2⟩
  have hσ_π : ∀ w' ∈ M'.carrier, σ₃ (π₃ w') = w' := by
    rintro w' ⟨τ', hτ', hw'_nn, _, hw'_supp⟩
    have hπ0 : π₃ w' q₀ = w' (Fin.castSucc q₀) + (1 / 3 : ℝ) * w' (Fin.last M.n) := by
      dsimp only [π₃]; simp only [↓reduceIte, hq₀₁, hq₀₂]; ring
    have hπ1 : π₃ w' q₁ = w' (Fin.castSucc q₁) + (1 / 3 : ℝ) * w' (Fin.last M.n) := by
      dsimp only [π₃]; simp only [↓reduceIte, hq₀₁.symm, hq₁₂]; ring
    have hπ2 : π₃ w' q₂ = w' (Fin.castSucc q₂) + (1 / 3 : ℝ) * w' (Fin.last M.n) := by
      dsimp only [π₃]; simp only [↓reduceIte, hq₀₂.symm, hq₁₂.symm]; ring
    have hMinEq : min (π₃ w' q₀) (min (π₃ w' q₁) (π₃ w' q₂)) = (1 / 3 : ℝ) * w' (Fin.last M.n) := by
      apply le_antisymm
      · rcases hNoAll3 τ' hτ' with hn0 | hn1 | hn2
        · calc min (π₃ w' q₀) (min (π₃ w' q₁) (π₃ w' q₂))
              ≤ π₃ w' q₀ := min_le_left _ _
            _ = (1 / 3 : ℝ) * w' (Fin.last M.n) := by rw [hπ0, hw'_supp _ hn0, zero_add]
        · calc min (π₃ w' q₀) (min (π₃ w' q₁) (π₃ w' q₂))
              ≤ π₃ w' q₁ := le_trans (min_le_right _ _) (min_le_left _ _)
            _ = (1 / 3 : ℝ) * w' (Fin.last M.n) := by rw [hπ1, hw'_supp _ hn1, zero_add]
        · calc min (π₃ w' q₀) (min (π₃ w' q₁) (π₃ w' q₂))
              ≤ π₃ w' q₂ := le_trans (min_le_right _ _) (min_le_right _ _)
            _ = (1 / 3 : ℝ) * w' (Fin.last M.n) := by rw [hπ2, hw'_supp _ hn2, zero_add]
      · refine le_min ?_ (le_min ?_ ?_)
        · rw [hπ0]; linarith [hw'_nn (Fin.castSucc q₀)]
        · rw [hπ1]; linarith [hw'_nn (Fin.castSucc q₁)]
        · rw [hπ2]; linarith [hw'_nn (Fin.castSucc q₂)]
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · dsimp only [σ₃]; rw [Fin.lastCases_last, hMinEq]; ring
    · dsimp only [σ₃]
      rw [Fin.lastCases_castSucc, hMinEq]
      dsimp only [π₃]
      by_cases hi0 : i = q₀ <;> by_cases hi1 : i = q₁ <;> by_cases hi2 : i = q₂
      · exact absurd (hi0.symm.trans hi1) hq₀₁
      · exact absurd (hi0.symm.trans hi1) hq₀₁
      · exact absurd (hi0.symm.trans hi2) hq₀₂
      · subst hi0; simp only [↓reduceIte, hq₀₁, hq₀₂]; ring
      · exact absurd (hi1.symm.trans hi2) hq₁₂
      · subst hi1; simp only [↓reduceIte, hq₀₁.symm, hq₁₂]; ring
      · subst hi2; simp only [↓reduceIte, hq₀₂.symm, hq₁₂.symm]; ring
      · simp only [hi0, hi1, hi2, ↓reduceIte]; ring
  have hMaps_π : Set.MapsTo π₃ M'.carrier M.carrier := by
    rintro w' ⟨τ', hτ', hw'_nn, hw'_sum, hw'_supp⟩
    rcases List.mem_flatMap.mp hτ' with ⟨τ, hτ, h_in⟩
    refine ⟨τ, hτ, ?_, ?_, ?_⟩
    · intro i
      dsimp only [π₃]
      have h1 : 0 ≤ w' (Fin.castSucc i) := hw'_nn _
      have h2 : 0 ≤ w' (Fin.last M.n) := hw'_nn _
      have h3 : 0 ≤ (if i = q₀ then (1 / 3 : ℝ) else 0) +
          (if i = q₁ then (1 / 3 : ℝ) else 0) + (if i = q₂ then (1 / 3 : ℝ) else 0) :=
        add_nonneg (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
          (by split_ifs <;> norm_num)
      exact add_nonneg h1 (mul_nonneg h2 h3)
    · rw [hSum_π w']; exact hw'_sum
    · intro i hi_not
      dsimp only [π₃]
      dsimp only [emit] at h_in
      split_ifs at h_in with hP
      · have hi0 : i ≠ q₀ := fun h => hi_not (h ▸ hP.1)
        have hi1 : i ≠ q₁ := fun h => hi_not (h ▸ hP.2.1)
        have hi2 : i ≠ q₂ := fun h => hi_not (h ▸ hP.2.2)
        have hcs_not : Fin.castSucc i ∉ zhTetFinset τ' := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h_in
          rcases h_in with rfl | rfl | rfl <;>
            (rw [hMapTetFinset, hCastMemRepIff]; exact fun h => hi_not h.1)
        simp only [hw'_supp _ hcs_not, hi0, hi1, hi2, ↓reduceIte, add_zero, mul_zero]
      · simp only [List.mem_singleton] at h_in
        subst h_in
        rw [hMapTetFinset] at hw'_supp
        have hcs_not : Fin.castSucc i ∉ (zhTetFinset τ).image Fin.castSucc :=
          fun hm => hi_not ((Fin.castSucc_injective M.n).mem_finset_image.mp hm)
        simp only [hw'_supp _ hcs_not, hw'_supp _ (hLastNotMemCast _), zero_mul, add_zero]
  have hMaps_σ : Set.MapsTo σ₃ M.carrier M'.carrier := by
    rintro w ⟨τ, hτ, hw_nn, hw_sum, hw_supp⟩
    let μ := min (w q₀) (min (w q₁) (w q₂))
    have hμ_nn : 0 ≤ μ := le_min (hw_nn q₀) (le_min (hw_nn q₁) (hw_nn q₂))
    have hμ_le0 : μ ≤ w q₀ := min_le_left _ _
    have hμ_le1 : μ ≤ w q₁ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hμ_le2 : μ ≤ w q₂ := le_trans (min_le_right _ _) (min_le_right _ _)
    have hσ_nn : ∀ j : Fin (M.n + 1), 0 ≤ σ₃ w j := by
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · dsimp only [σ₃]; rw [Fin.lastCases_last]; linarith
      · dsimp only [σ₃]; rw [Fin.lastCases_castSucc]
        by_cases hi0 : i = q₀ <;> by_cases hi1 : i = q₁ <;> by_cases hi2 : i = q₂
        · exact absurd (hi0.symm.trans hi1) hq₀₁
        · exact absurd (hi0.symm.trans hi1) hq₀₁
        · exact absurd (hi0.symm.trans hi2) hq₀₂
        · subst hi0; simp only [↓reduceIte, hq₀₁, hq₀₂, add_zero]; linarith
        · exact absurd (hi1.symm.trans hi2) hq₁₂
        · subst hi1; simp only [↓reduceIte, hq₀₁.symm, hq₁₂, zero_add, add_zero]; linarith
        · subst hi2; simp only [↓reduceIte, hq₀₂.symm, hq₁₂.symm, add_zero, zero_add]; linarith
        · simp only [hi0, hi1, hi2, ↓reduceIte, add_zero, sub_zero]; exact hw_nn i
    have hσ_sum : ∑ j : Fin (M.n + 1), σ₃ w j = 1 := by
      rw [← hSum_π (σ₃ w), hπ_σ w, hw_sum]
    by_cases hP : q₀ ∈ zhTetFinset τ ∧ q₁ ∈ zhTetFinset τ ∧ q₂ ∈ zhTetFinset τ
    · have hPickChild : ∀ (target : Fin M.n),
          target ∈ F_M →
          fc1iMapTet4 (fc1iRepVert target) τ ∈ tets' →
          μ = w target →
          ∀ j : Fin (M.n + 1), j ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert target) τ) → σ₃ w j = 0 := by
        intro target ht_FM _ hμ_eq j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · intro hj_not
          rw [hMapTetFinset] at hj_not
          exact False.elim (hj_not (hLastMemRep _ target (((hFM_sub_iff _).mp hP) ht_FM)))
        · intro hi_not
          rw [hMapTetFinset, hCastMemRepIff] at hi_not
          dsimp only [σ₃]
          rw [Fin.lastCases_castSucc]
          change w i - ((if i = q₀ then μ else 0) + (if i = q₁ then μ else 0) +
            (if i = q₂ then μ else 0)) = 0
          by_cases hit : i = target
          · subst hit
            simp only [F_M, Finset.mem_insert, Finset.mem_singleton] at ht_FM
            rcases ht_FM with rfl | rfl | rfl
            · simp only [↓reduceIte, hq₀₁, hq₀₂, ← hμ_eq]; ring
            · simp only [↓reduceIte, hq₀₁.symm, hq₁₂, ← hμ_eq]; ring
            · simp only [↓reduceIte, hq₀₂.symm, hq₁₂.symm, ← hμ_eq]; ring
          · have hi_not_τ : i ∉ zhTetFinset τ := fun hm => hi_not ⟨hm, hit⟩
            have hi0 : i ≠ q₀ := fun h => hi_not_τ (h ▸ hP.1)
            have hi1 : i ≠ q₁ := fun h => hi_not_τ (h ▸ hP.2.1)
            have hi2 : i ≠ q₂ := fun h => hi_not_τ (h ▸ hP.2.2)
            simp only [hi0, hi1, hi2, ↓reduceIte, add_zero, sub_zero, hw_supp i hi_not_τ]
      rcases min_choice (w q₀) (min (w q₁) (w q₂)) with hμ0 | hμ12
      · have hm0 : fc1iMapTet4 (fc1iRepVert q₀) τ ∈ tets' :=
          List.mem_flatMap.mpr ⟨τ, hτ, by simp [emit, hP]⟩
        exact ⟨_, hm0, hσ_nn, hσ_sum, hPickChild q₀ (by simp [F_M]) hm0 hμ0⟩
      · rcases min_choice (w q₁) (w q₂) with hμ1 | hμ2
        · have hm1 : fc1iMapTet4 (fc1iRepVert q₁) τ ∈ tets' :=
            List.mem_flatMap.mpr ⟨τ, hτ, by simp [emit, hP]⟩
          exact ⟨_, hm1, hσ_nn, hσ_sum, hPickChild q₁ (by simp [F_M]) hm1 (hμ12.trans hμ1)⟩
        · have hm2 : fc1iMapTet4 (fc1iRepVert q₂) τ ∈ tets' :=
            List.mem_flatMap.mpr ⟨τ, hτ, by simp [emit, hP]⟩
          exact ⟨_, hm2, hσ_nn, hσ_sum, hPickChild q₂ (by simp [F_M]) hm2 (hμ12.trans hμ2)⟩
    · have hμ_zero : μ = 0 := by
        apply le_antisymm _ hμ_nn
        by_cases h0 : q₀ ∈ zhTetFinset τ
        · by_cases h1 : q₁ ∈ zhTetFinset τ
          · have h2 : q₂ ∉ zhTetFinset τ := fun h2 => hP ⟨h0, h1, h2⟩
            calc μ ≤ w q₂ := hμ_le2
              _ = 0 := hw_supp q₂ h2
          · calc μ ≤ w q₁ := hμ_le1
              _ = 0 := hw_supp q₁ h1
        · calc μ ≤ w q₀ := hμ_le0
            _ = 0 := hw_supp q₀ h0
      have hm_cast : fc1iMapTet4 Fin.castSucc τ ∈ tets' :=
        List.mem_flatMap.mpr ⟨τ, hτ, by simp [emit, hP]⟩
      refine ⟨_, hm_cast, hσ_nn, hσ_sum, ?_⟩
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro _; dsimp only [σ₃]; rw [Fin.lastCases_last]; change 3 * μ = 0; rw [hμ_zero, mul_zero]
      · intro hi_not
        rw [hMapTetFinset] at hi_not
        have hi_not_τ : i ∉ zhTetFinset τ :=
          fun hm => hi_not (Finset.mem_image_of_mem Fin.castSucc hm)
        dsimp only [σ₃]
        rw [Fin.lastCases_castSucc]
        change w i - ((if i = q₀ then μ else 0) + (if i = q₁ then μ else 0) +
          (if i = q₂ then μ else 0)) = 0
        rw [hμ_zero]
        simp only [ite_self, add_zero, sub_zero, hw_supp i hi_not_τ]

  have hInj_ι' : Set.InjOn ι' M'.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rw [hι'_eq w₁, hι'_eq w₂] at hEq
    have hπ_eq : π₃ w₁ = π₃ w₂ := hInj_ι (hMaps_π hw₁) (hMaps_π hw₂) hEq
    rw [← hσ_π w₁ hw₁, ← hσ_π w₂ hw₂, hπ_eq]
  have hCarr_ι' : ι' '' M'.carrier = K'.carrier := by
    rw [← hCarr_ι]
    ext z
    constructor
    · rintro ⟨w', hw', rfl⟩
      rw [hι'_eq w']
      exact Set.mem_image_of_mem ι (hMaps_π hw')
    · rintro ⟨w, hw, rfl⟩
      refine ⟨σ₃ w, hMaps_σ hw, ?_⟩
      rw [hι'_eq (σ₃ w), hπ_σ w]

  
  have hInj_sOf' : Function.Injective sOf' := by
    intro u₁ u₂ hEq
    refine Fin.lastCases ?_ (fun i₁ => ?_) u₁ hEq <;>
      refine Fin.lastCases ?_ (fun i₂ => ?_) u₂
    · intro _; rfl
    · intro h
      dsimp only [sOf'] at h
      rw [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact absurd ⟨i₂, h.symm⟩ hf_notRange
    · intro h
      dsimp only [sOf'] at h
      rw [Fin.lastCases_castSucc, Fin.lastCases_last] at h
      exact absurd ⟨i₁, h⟩ hf_notRange
    · intro h
      dsimp only [sOf'] at h
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at h
      exact congrArg Fin.castSucc (hInj_sOf h)
  have hRange_sOf' : Set.range sOf' = insert f (Set.range sOf) := by
    ext s
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨q', rfl⟩
      refine Fin.lastCases ?_ (fun q => ?_) q'
      · left; dsimp only [sOf']; rw [Fin.lastCases_last]
      · right; exact ⟨q, by dsimp only [sOf']; rw [Fin.lastCases_castSucc]⟩
    · rintro (rfl | ⟨q, rfl⟩)
      · exact ⟨Fin.last M.n, by dsimp only [sOf']; rw [Fin.lastCases_last]⟩
      · exact ⟨Fin.castSucc q, by dsimp only [sOf']; rw [Fin.lastCases_castSucc]⟩
  have hSimpSingle : ∀ z : Fin K'.n,
      simpBarycenter K'.n ({z} : Finset (Fin K'.n)) = Pi.single z (1 : ℝ) := by
    intro z; ext k; simp [simpBarycenter, Pi.single_apply]
  have hSimpTriple : simpBarycenter K'.n f =
      (1 / 3 : ℝ) • Pi.single x₀ (1 : ℝ) +
      (1 / 3 : ℝ) • Pi.single x₁ (1 : ℝ) +
      (1 / 3 : ℝ) • Pi.single x₂ (1 : ℝ) := by
    ext k
    have hLhs : simpBarycenter K'.n f k = if k ∈ f then (1 : ℝ) / (f.card : ℝ) else 0 := rfl
    rw [hLhs, hf_card, hf_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.cast_ofNat,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hk0 : k = x₀ <;> by_cases hk1 : k = x₁ <;> by_cases hk2 : k = x₂
    · exact absurd (hk0.symm.trans hk1) hx₀₁
    · exact absurd (hk0.symm.trans hk1) hx₀₁
    · exact absurd (hk0.symm.trans hk2) hx₀₂
    · subst hk0; simp [hx₀₁, hx₀₂]
    · exact absurd (hk1.symm.trans hk2) hx₁₂
    · subst hk1; simp [hx₀₁.symm, hx₁₂]
    · subst hk2; simp [hx₀₂.symm, hx₁₂.symm]
    · simp [hk0, hk1, hk2]
  have hsOf'_props : ∀ q' : Fin M'.n,
      (sOf' q').Nonempty ∧
      (∃ t₀ ∈ K'.tets, sOf' q' ⊆ zhTetFinset t₀) ∧
      ι' (Pi.single q' (1 : ℝ)) = simpBarycenter K'.n (sOf' q') := by
    change ∀ q' : Fin (M.n + 1),
      (sOf' q').Nonempty ∧
      (∃ t₀ ∈ K'.tets, sOf' q' ⊆ zhTetFinset t₀) ∧
      ι' (Pi.single q' (1 : ℝ)) = simpBarycenter K'.n (sOf' q')
    intro q'
    refine Fin.lastCases ?_ (fun q => ?_) q'
    · dsimp only [sOf']
      rw [Fin.lastCases_last]
      refine ⟨⟨x₀, by simp [hf_eq]⟩, ⟨t_f, ht_f_mem, hf_sub_tf⟩, ?_⟩
      change (∑ i : Fin M.n,
          (Pi.single (Fin.last M.n) (1 : ℝ) : Fin (M.n + 1) → ℝ) (Fin.castSucc i) •
            ι (Pi.single i 1)) +
        (Pi.single (Fin.last M.n) (1 : ℝ) : Fin (M.n + 1) → ℝ) (Fin.last M.n) • b_f =
        simpBarycenter K'.n f
      have hSum0 : (∑ i : Fin M.n,
          (Pi.single (Fin.last M.n) (1 : ℝ) : Fin (M.n + 1) → ℝ) (Fin.castSucc i) •
            ι (Pi.single i 1)) = 0 :=
        Finset.sum_eq_zero (fun i _ => by simp)
      rw [hSum0, zero_add, Pi.single_eq_same, one_smul]
      dsimp only [b_f]
      rw [(hsOf_props q₀).2.2, (hsOf_props q₁).2.2, (hsOf_props q₂).2.2,
          hq₀_sOf, hq₁_sOf, hq₂_sOf,
          hSimpSingle x₀, hSimpSingle x₁, hSimpSingle x₂, hSimpTriple]
    · dsimp only [sOf']
      rw [Fin.lastCases_castSucc]
      refine ⟨(hsOf_props q).1, (hsOf_props q).2.1, ?_⟩
      change (∑ i : Fin M.n,
          (Pi.single (Fin.castSucc q) (1 : ℝ) : Fin (M.n + 1) → ℝ) (Fin.castSucc i) •
            ι (Pi.single i 1)) +
        (Pi.single (Fin.castSucc q) (1 : ℝ) : Fin (M.n + 1) → ℝ) (Fin.last M.n) • b_f =
        simpBarycenter K'.n (sOf q)
      have hLast0 :
          (Pi.single (Fin.castSucc q) (1 : ℝ) : Fin (M.n + 1) → ℝ) (Fin.last M.n) = 0 := by
        simp [(Fin.castSucc_ne_last q).symm]
      rw [hLast0, zero_smul, add_zero, Finset.sum_eq_single q]
      · rw [Pi.single_eq_same, one_smul]; exact (hsOf_props q).2.2
      · intro i _ hne
        have hne' : Fin.castSucc i ≠ Fin.castSucc q := fun h => hne (Fin.castSucc_inj.mp h)
        rw [Pi.single_eq_of_ne hne', zero_smul]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ q))
  have hsOf'_sing : ∀ z : Fin K'.n, ∃ q' : Fin M'.n, sOf' q' = ({z} : Finset (Fin K'.n)) := by
    intro z
    obtain ⟨q, hq⟩ := hsOf_sing z
    exact ⟨Fin.castSucc q, by dsimp only [sOf']; rw [Fin.lastCases_castSucc, hq]⟩
  have hTetSub' : ∀ τ' ∈ M'.tets, ∃ t₀ ∈ K'.tets, ∀ q' ∈ zhTetFinset τ', sOf' q' ⊆ zhTetFinset t₀ := by
    change ∀ τ' ∈ tets', ∃ t₀ ∈ K'.tets, ∀ q' ∈ zhTetFinset τ', sOf' q' ⊆ zhTetFinset t₀
    intro τ' hτ'
    rcases List.mem_flatMap.mp hτ' with ⟨τ, hτ, h_in⟩
    obtain ⟨t, ht, hSub_t⟩ := hTetSub τ hτ
    refine ⟨t, ht, fun q' hq' => ?_⟩
    dsimp only [emit] at h_in
    split_ifs at h_in with hP
    · have hf_sub_t : f ⊆ zhTetFinset t := by
        intro z hz
        rw [hf_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hSub_t q₀ hP.1 (by simp [hq₀_sOf])
        · exact hSub_t q₁ hP.2.1 (by simp [hq₁_sOf])
        · exact hSub_t q₂ hP.2.2 (by simp [hq₂_sOf])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h_in
      rcases h_in with rfl | rfl | rfl <;> rw [hMapTetFinset] at hq' <;>
        rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩ <;>
        unfold fc1iRepVert <;> split_ifs
      · dsimp only [sOf']; rw [Fin.lastCases_last]; exact hf_sub_t
      · dsimp only [sOf']; rw [Fin.lastCases_castSucc]; exact hSub_t q hq
      · dsimp only [sOf']; rw [Fin.lastCases_last]; exact hf_sub_t
      · dsimp only [sOf']; rw [Fin.lastCases_castSucc]; exact hSub_t q hq
      · dsimp only [sOf']; rw [Fin.lastCases_last]; exact hf_sub_t
      · dsimp only [sOf']; rw [Fin.lastCases_castSucc]; exact hSub_t q hq
    · simp only [List.mem_singleton] at h_in
      subst h_in
      rw [hMapTetFinset] at hq'
      rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
      dsimp only [sOf']
      rw [Fin.lastCases_castSucc]
      exact hSub_t q hq
  have hBdryState' : ∀ F' : Finset (Fin M'.n),
      M'.isBdryFace F' ↔
        ∃ f₀ : Finset (Fin K'.n), K'.isBdryFace f₀ ∧
          F'.image sOf' = f₀.image (fun z => ({z} : Finset (Fin K'.n))) := by
    change ∀ F' : Finset (Fin (M.n + 1)),
      M'.isBdryFace F' ↔
        ∃ f₀ : Finset (Fin K'.n), K'.isBdryFace f₀ ∧
          F'.image sOf' = f₀.image (fun z => ({z} : Finset (Fin K'.n)))
    intro F'
    rw [hBdryIff F']
    have hComp : sOf' ∘ Fin.castSucc = sOf := by
      funext q; dsimp only [Function.comp, sOf']; rw [Fin.lastCases_castSucc]
    constructor
    · rintro ⟨F, hF, rfl⟩
      obtain ⟨f₀, hf₀, hImgEq⟩ := (hBdryState F).mp hF
      refine ⟨f₀, hf₀, ?_⟩
      rw [Finset.image_image, hComp, hImgEq]
    · rintro ⟨f₀, hf₀, hImgEq⟩
      have hLastNot : Fin.last M.n ∉ F' := by
        intro hmem
        have hf_mem : f ∈ f₀.image (fun z => ({z} : Finset (Fin K'.n))) := by
          rw [← hImgEq]
          have hs_last : sOf' (Fin.last M.n) = f := by
            dsimp only [sOf']; rw [Fin.lastCases_last]
          rw [← hs_last]
          exact Finset.mem_image_of_mem sOf' hmem
        rcases Finset.mem_image.mp hf_mem with ⟨z, _, hz_eq⟩
        have hc1 : ({z} : Finset (Fin K'.n)).card = f.card := congrArg Finset.card hz_eq
        rw [Finset.card_singleton, hf_card] at hc1
        omega
      have hF_img : (preSet F').image Fin.castSucc = F' := hPreNotLast F' hLastNot
      have hF_bdry : M.isBdryFace (preSet F') := by
        refine (hBdryState (preSet F')).mpr ⟨f₀, hf₀, ?_⟩
        rw [← hComp, ← Finset.image_image, hF_img, hImgEq]
      exact ⟨preSet F', hF_bdry, hF_img.symm⟩

  have hChildImg : ∀ (τ : Fin M.n × Fin M.n × Fin M.n × Fin M.n)
      (target : Fin M.n) (x_t : Fin K'.n),
      target ∈ zhTetFinset τ →
      sOf target = ({x_t} : Finset (Fin K'.n)) →
      (zhTetFinset (fc1iMapTet4 (fc1iRepVert target) τ)).image sOf' =
        insert f (((zhTetFinset τ).image sOf).erase ({x_t} : Finset (Fin K'.n))) := by
    intro τ target x_t h_mem h_sOf
    rw [hMapTetFinset, Finset.image_image]
    conv_lhs => rw [← Finset.insert_erase h_mem, Finset.image_insert]
    have hHead : (sOf' ∘ fc1iRepVert target) target = f := by
      dsimp only [Function.comp, fc1iRepVert, sOf']
      simp only [↓reduceIte, Fin.lastCases_last]
    have hTail : ((zhTetFinset τ).erase target).image (sOf' ∘ fc1iRepVert target) =
        ((zhTetFinset τ).erase target).image sOf := by
      refine Finset.image_congr (fun q hq => ?_)
      have hne : q ≠ target := Finset.ne_of_mem_erase hq
      dsimp only [Function.comp, fc1iRepVert, sOf']
      simp only [hne, ↓reduceIte, Fin.lastCases_castSucc]
    rw [hHead, hTail, Finset.image_erase hInj_sOf, h_sOf]
  have hUnsplitImg : ∀ (τ : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      (zhTetFinset (fc1iMapTet4 Fin.castSucc τ)).image sOf' = (zhTetFinset τ).image sOf := by
    intro τ
    rw [hMapTetFinset, Finset.image_image]
    refine Finset.image_congr (fun q _ => ?_)
    dsimp only [Function.comp, sOf']
    rw [Fin.lastCases_castSucc]
  have hSubCond : ∀ (τ : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      (q₀ ∈ zhTetFinset τ ∧ q₁ ∈ zhTetFinset τ ∧ q₂ ∈ zhTetFinset τ) ↔
        f.image (fun z => ({z} : Finset (Fin K'.n))) ⊆ (zhTetFinset τ).image sOf := by
    intro τ
    constructor
    · rintro ⟨hq₀, hq₁, hq₂⟩ s hs
      rcases Finset.mem_image.mp hs with ⟨z, hz, rfl⟩
      rw [hf_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · rw [← hq₀_sOf]; exact Finset.mem_image_of_mem sOf hq₀
      · rw [← hq₁_sOf]; exact Finset.mem_image_of_mem sOf hq₁
      · rw [← hq₂_sOf]; exact Finset.mem_image_of_mem sOf hq₂
    · intro hsub
      have hm0 : sOf q₀ ∈ (zhTetFinset τ).image sOf := by
        rw [hq₀_sOf]; exact hsub (Finset.mem_image_of_mem _ (by simp [hf_eq]))
      have hm1 : sOf q₁ ∈ (zhTetFinset τ).image sOf := by
        rw [hq₁_sOf]; exact hsub (Finset.mem_image_of_mem _ (by simp [hf_eq]))
      have hm2 : sOf q₂ ∈ (zhTetFinset τ).image sOf := by
        rw [hq₂_sOf]; exact hsub (Finset.mem_image_of_mem _ (by simp [hf_eq]))
      exact ⟨hInj_sOf.mem_finset_image.mp hm0,
        hInj_sOf.mem_finset_image.mp hm1,
        hInj_sOf.mem_finset_image.mp hm2⟩

  have hSetTrans : ∀ S : Finset (Finset (Fin K'.n)),
      (∃ τ' ∈ M'.tets, (zhTetFinset τ').image sOf' = S) ↔
        ((¬ (f.image (fun z => ({z} : Finset (Fin K'.n))) ⊆ S) ∧
          ∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S) ∨
         (∃ S₀ : Finset (Finset (Fin K'.n)),
          (∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S₀) ∧
          f.image (fun z => ({z} : Finset (Fin K'.n))) ⊆ S₀ ∧
          ∃ v ∈ f, S = insert f (S₀.erase ({v} : Finset (Fin K'.n))))) := by
    intro S
    change (∃ τ' ∈ tets', (zhTetFinset τ').image sOf' = S) ↔ _
    constructor
    · rintro ⟨τ', hτ', rfl⟩
      rcases List.mem_flatMap.mp hτ' with ⟨τ, hτ, h_in⟩
      dsimp only [emit] at h_in
      split_ifs at h_in with hP
      · right
        refine ⟨(zhTetFinset τ).image sOf, ⟨τ, hτ, rfl⟩, (hSubCond τ).mp hP, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h_in
        rcases h_in with rfl | rfl | rfl
        · exact ⟨x₀, by simp [hf_eq], hChildImg τ q₀ x₀ hP.1 hq₀_sOf⟩
        · exact ⟨x₁, by simp [hf_eq], hChildImg τ q₁ x₁ hP.2.1 hq₁_sOf⟩
        · exact ⟨x₂, by simp [hf_eq], hChildImg τ q₂ x₂ hP.2.2 hq₂_sOf⟩
      · simp only [List.mem_singleton] at h_in
        subst h_in
        rw [hUnsplitImg τ]
        left
        exact ⟨fun hsub => hP ((hSubCond τ).mpr hsub), τ, hτ, rfl⟩
    · rintro (⟨hnsub, τ, hτ, rfl⟩ | ⟨S₀, ⟨τ, hτ, rfl⟩, hsub, v, hv, rfl⟩)
      · have hnP : ¬ (q₀ ∈ zhTetFinset τ ∧ q₁ ∈ zhTetFinset τ ∧ q₂ ∈ zhTetFinset τ) :=
          fun hP => hnsub ((hSubCond τ).mp hP)
        exact ⟨fc1iMapTet4 Fin.castSucc τ,
          List.mem_flatMap.mpr ⟨τ, hτ, by simp [emit, hnP]⟩, hUnsplitImg τ⟩
      · have hP : q₀ ∈ zhTetFinset τ ∧ q₁ ∈ zhTetFinset τ ∧ q₂ ∈ zhTetFinset τ :=
          (hSubCond τ).mpr hsub
        rw [hf_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨fc1iMapTet4 (fc1iRepVert q₀) τ,
            List.mem_flatMap.mpr ⟨τ, hτ, by simp [emit, hP]⟩, hChildImg τ q₀ v hP.1 hq₀_sOf⟩
        · exact ⟨fc1iMapTet4 (fc1iRepVert q₁) τ,
            List.mem_flatMap.mpr ⟨τ, hτ, by simp [emit, hP]⟩, hChildImg τ q₁ v hP.2.1 hq₁_sOf⟩
        · exact ⟨fc1iMapTet4 (fc1iRepVert q₂) τ,
            List.mem_flatMap.mpr ⟨τ, hτ, by simp [emit, hP]⟩, hChildImg τ q₂ v hP.2.2 hq₂_sOf⟩

  exact ⟨M', ι', sOf',
    ⟨hFC1', hInj_ι', hCarr_ι', hInj_sOf', hsOf'_props, hsOf'_sing, hTetSub', hBdryState'⟩,
    hRange_sOf', hSetTrans⟩


theorem fc1tpsd_three_pass_flags_and_segments : ∀ (K' : ZHCombMan3) (C'₁ : Finset (Fin K'.n)),
      IsFC1CombMan3 K' →
      (∀ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ C'₁)) →
      (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₁).Nonempty →
        ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin K'.n), K'.isBdryFace f → v ∉ f) →
      let SdState := fun (M : ZHCombMan3)
          (ι : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
          (sOf : Fin M.n → Finset (Fin K'.n)) =>
        IsFC1CombMan3 M ∧
        Set.InjOn ι M.carrier ∧
        ι '' M.carrier = K'.carrier ∧
        Function.Injective sOf ∧
        (∀ q : Fin M.n,
          (sOf q).Nonempty ∧
          (∃ t ∈ K'.tets, sOf q ⊆ zhTetFinset t) ∧
          ι (Pi.single q (1 : ℝ)) = simpBarycenter K'.n (sOf q)) ∧
        (∀ z : Fin K'.n, ∃ q : Fin M.n, sOf q = ({z} : Finset (Fin K'.n))) ∧
        (∀ τ ∈ M.tets, ∃ t ∈ K'.tets, ∀ q ∈ zhTetFinset τ, sOf q ⊆ zhTetFinset t) ∧
        (∀ F : Finset (Fin M.n),
          M.isBdryFace F ↔
            ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧
              F.image sOf = f.image (fun z => ({z} : Finset (Fin K'.n))))
      let TetStepProp : Prop :=
        ∀ (M : ZHCombMan3)
          (ι : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
          (sOf : Fin M.n → Finset (Fin K'.n))
          (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
          SdState M ι sOf →
          t ∈ K'.tets →
          zhTetFinset t ∉ Set.range sOf →
          (∃ τ₀ ∈ M.tets,
            (zhTetFinset τ₀).image sOf =
              (zhTetFinset t).image (fun z => ({z} : Finset (Fin K'.n)))) →
          ∃ (M' : ZHCombMan3)
            (ι' : (Fin M'.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
            (sOf' : Fin M'.n → Finset (Fin K'.n)),
            SdState M' ι' sOf' ∧
            Set.range sOf' = insert (zhTetFinset t) (Set.range sOf) ∧
            (∀ S : Finset (Finset (Fin K'.n)),
              (∃ τ' ∈ M'.tets, (zhTetFinset τ').image sOf' = S) ↔
                ((S ≠ (zhTetFinset t).image (fun z => ({z} : Finset (Fin K'.n))) ∧
                  ∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S) ∨
                 (∃ v ∈ zhTetFinset t,
                  S = insert (zhTetFinset t)
                    (((zhTetFinset t).erase v).image (fun z => ({z} : Finset (Fin K'.n)))))))
      let FaceStepProp : Prop :=
        ∀ (M : ZHCombMan3)
          (ι : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
          (sOf : Fin M.n → Finset (Fin K'.n))
          (f : Finset (Fin K'.n)),
          SdState M ι sOf →
          f.card = 3 →
          ¬ K'.isBdryFace f →
          f ∉ Set.range sOf →
          (∃ τ₀ ∈ M.tets,
            f.image (fun z => ({z} : Finset (Fin K'.n))) ⊆ (zhTetFinset τ₀).image sOf) →
          ∃ (M' : ZHCombMan3)
            (ι' : (Fin M'.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
            (sOf' : Fin M'.n → Finset (Fin K'.n)),
            SdState M' ι' sOf' ∧
            Set.range sOf' = insert f (Set.range sOf) ∧
            (∀ S : Finset (Finset (Fin K'.n)),
              (∃ τ' ∈ M'.tets, (zhTetFinset τ').image sOf' = S) ↔
                ((¬ (f.image (fun z => ({z} : Finset (Fin K'.n))) ⊆ S) ∧
                  ∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S) ∨
                 (∃ S₀ : Finset (Finset (Fin K'.n)),
                  (∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S₀) ∧
                  f.image (fun z => ({z} : Finset (Fin K'.n))) ⊆ S₀ ∧
                  ∃ v ∈ f, S = insert f (S₀.erase ({v} : Finset (Fin K'.n))))))
      let EdgeStepProp : Prop :=
        ∀ (M : ZHCombMan3)
          (ι : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
          (sOf : Fin M.n → Finset (Fin K'.n))
          (e : Finset (Fin K'.n)),
          SdState M ι sOf →
          e.card = 2 →
          (∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → ¬ (e ⊆ f_b)) →
          e ∉ Set.range sOf →
          (∃ τ₀ ∈ M.tets,
            e.image (fun z => ({z} : Finset (Fin K'.n))) ⊆ (zhTetFinset τ₀).image sOf) →
          ∃ (M' : ZHCombMan3)
            (ι' : (Fin M'.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
            (sOf' : Fin M'.n → Finset (Fin K'.n)),
            SdState M' ι' sOf' ∧
            Set.range sOf' = insert e (Set.range sOf) ∧
            (∀ S : Finset (Finset (Fin K'.n)),
              (∃ τ' ∈ M'.tets, (zhTetFinset τ').image sOf' = S) ↔
                ((¬ (e.image (fun z => ({z} : Finset (Fin K'.n))) ⊆ S) ∧
                  ∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S) ∨
                 (∃ S₀ : Finset (Finset (Fin K'.n)),
                  (∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S₀) ∧
                  e.image (fun z => ({z} : Finset (Fin K'.n))) ⊆ S₀ ∧
                  ∃ v ∈ e, S = insert e (S₀.erase ({v} : Finset (Fin K'.n))))))
      TetStepProp →
      FaceStepProp →
      EdgeStepProp →
      ∃ (K_sd : ZHCombMan3)
        (ι_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
        (sOf : Fin K_sd.n → Finset (Fin K'.n)),
        IsFC1TPSdRelSpec K' C'₁ K_sd ι_sd sOf :=
by
  intro K' C'₁ hFC1_K' _hNoSub hDisjBdry
    SdState TetStepProp FaceStepProp EdgeStepProp
    hTetStep hFaceStep hEdgeStep
  obtain ⟨_, hNd_K', hCard4_K', hCover_K', _, _, _⟩ := id hFC1_K'
  have hTetInj : ∀ {L : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)},
      (L.map zhTetFinset).Nodup →
      ∀ t₁ ∈ L, ∀ t₂ ∈ L, zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ := by
    intro L hNd
    induction L with
    | nil =>
      intro t₁ ht₁
      cases ht₁
    | cons a L' ih =>
      rw [List.map_cons, List.nodup_cons] at hNd
      intro t₁ ht₁ t₂ ht₂ hEq
      rcases List.mem_cons.mp ht₁ with rfl | ht₁' <;>
        rcases List.mem_cons.mp ht₂ with rfl | ht₂'
      · rfl
      · exact False.elim (hNd.1 (List.mem_map.mpr ⟨t₂, ht₂', hEq.symm⟩))
      · exact False.elim (hNd.1 (List.mem_map.mpr ⟨t₁, ht₁', hEq⟩))
      · exact ih hNd.2 t₁ ht₁' t₂ ht₂' hEq
  let A_fix : Finset (Fin K'.n) :=
    Finset.univ.filter (fun z : Fin K'.n =>
      ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₁).Nonempty → z ∉ zhTetFinset t)
  have hBdryAfix : ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → f_b ⊆ A_fix := by
    intro f_b hf_b v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
      fun t ht hne hv_t => hDisjBdry t ht hne v hv_t f_b hf_b hv⟩
  have hDisjC1 : ∀ u ∈ C'₁, u ∉ A_fix := by
    intro u huC huA
    obtain ⟨t_u, ht_u, hu_t⟩ := hCover_K' u
    exact (Finset.mem_filter.mp huA).2 t_u ht_u
      ⟨u, Finset.mem_inter.mpr ⟨hu_t, huC⟩⟩ hu_t
  have hMeetDisj : ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₁).Nonempty →
      ∀ z ∈ zhTetFinset t, z ∉ A_fix := by
    intro t ht hne z hz_t hzA
    exact (Finset.mem_filter.mp hzA).2 t ht hne hz_t

  let singImg : Finset (Fin K'.n) → Finset (Finset (Fin K'.n)) :=
    fun s => s.image (fun z => ({z} : Finset (Fin K'.n)))
  have hMemSing : ∀ {a : Finset (Fin K'.n)} {z : Fin K'.n},
      z ∈ a → ({z} : Finset (Fin K'.n)) ∈ singImg a :=
    fun hz => Finset.mem_image_of_mem (fun w : Fin K'.n => ({w} : Finset (Fin K'.n))) hz
  have hSingFnInj : Function.Injective (fun z : Fin K'.n => ({z} : Finset (Fin K'.n))) :=
    fun _ _ h => Finset.singleton_injective h
  have hSingInj : Function.Injective singImg :=
    Finset.image_injective hSingFnInj
  have hSingSub : ∀ a b : Finset (Fin K'.n), singImg a ⊆ singImg b ↔ a ⊆ b := by
    intro a b
    constructor
    · intro h z hz
      have hmem : ({z} : Finset (Fin K'.n)) ∈ singImg b :=
        h (Finset.mem_image_of_mem _ hz)
      rcases Finset.mem_image.mp hmem with ⟨w, hw, hw_eq⟩
      exact Finset.singleton_injective hw_eq ▸ hw
    · exact Finset.image_subset_image
  have hSingMemCard : ∀ (a : Finset (Fin K'.n)) (s : Finset (Fin K'.n)),
      s ∈ singImg a → s.card = 1 := by
    intro a s hs
    rcases Finset.mem_image.mp hs with ⟨z, _, rfl⟩
    exact Finset.card_singleton z
  have hSingErase : ∀ (a : Finset (Fin K'.n)) (v : Fin K'.n),
      (singImg a).erase ({v} : Finset (Fin K'.n)) = singImg (a.erase v) := by
    intro a v
    exact (Finset.image_erase hSingFnInj a v).symm
  have hEraseBij : ∀ {k : ℕ} (A B : Finset (Fin K'.n)),
      A.card = k + 1 → ((B ⊆ A ∧ B.card = k) ↔ ∃ v ∈ A, B = A.erase v) := by
    intro k A B hA
    constructor
    · rintro ⟨hBA, hB⟩
      have hDiffCard : (A \ B).card = 1 := by
        rw [Finset.card_sdiff_of_subset hBA, hA, hB]
        omega
      obtain ⟨v, hvEq⟩ := Finset.card_eq_one.mp hDiffCard
      have hvMem : v ∈ A \ B := hvEq ▸ Finset.mem_singleton_self v
      obtain ⟨hvA, hvNotB⟩ := Finset.mem_sdiff.mp hvMem
      refine ⟨v, hvA, ?_⟩
      ext x
      rw [Finset.mem_erase]
      constructor
      · intro hxB
        exact ⟨fun hxv => hvNotB (hxv ▸ hxB), hBA hxB⟩
      · rintro ⟨hxv, hxA⟩
        by_contra hxNotB
        have hxDiff : x ∈ A \ B := Finset.mem_sdiff.mpr ⟨hxA, hxNotB⟩
        rw [hvEq, Finset.mem_singleton] at hxDiff
        exact hxv hxDiff
    · rintro ⟨v, hvA, rfl⟩
      refine ⟨fun x hx => (Finset.mem_erase.mp hx).2, ?_⟩
      rw [Finset.card_erase_of_mem hvA, hA]
      omega

  let sOf₀ : Fin K'.n → Finset (Fin K'.n) := fun z => ({z} : Finset (Fin K'.n))
  have hSimpSingle : ∀ z : Fin K'.n,
      simpBarycenter K'.n ({z} : Finset (Fin K'.n)) = Pi.single z (1 : ℝ) := by
    intro z
    ext k
    simp [simpBarycenter, Pi.single_apply]
  have hSd₀ : SdState K' LinearMap.id sOf₀ := by
    refine ⟨hFC1_K', fun _ _ _ _ h => h, by simp, hSingFnInj, ?_, ?_, ?_, ?_⟩
    · intro q
      obtain ⟨t, ht, hq⟩ := hCover_K' q
      exact ⟨Finset.singleton_nonempty q,
        ⟨t, ht, Finset.singleton_subset_iff.mpr hq⟩,
        (hSimpSingle q).symm⟩
    · intro z
      exact ⟨z, rfl⟩
    · intro τ hτ
      exact ⟨τ, hτ, fun q hq => Finset.singleton_subset_iff.mpr hq⟩
    · intro F
      constructor
      · intro hF
        exact ⟨F, hF, rfl⟩
      · rintro ⟨f, hf, hEq⟩
        have hFf : F = f := hSingInj hEq
        exact hFf ▸ hf
  have hRange₀ : Set.range sOf₀ = {s : Finset (Fin K'.n) | s.card = 1} := by
    ext s
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨z, rfl⟩
      exact Finset.card_singleton z
    · intro hs
      obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hs
      exact ⟨z, rfl⟩

  
  have hPass1_ind : ∀ (L : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)),
      (L.map zhTetFinset).Nodup →
      (∀ t ∈ L, t ∈ K'.tets) →
      ∃ (M : ZHCombMan3)
        (ι : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
        (sOf : Fin M.n → Finset (Fin K'.n)),
        SdState M ι sOf ∧
        Set.range sOf =
          {s : Finset (Fin K'.n) | s.card = 1} ∪
          {s : Finset (Fin K'.n) | ∃ t ∈ L, s = zhTetFinset t} ∧
        (∀ S : Finset (Finset (Fin K'.n)),
          (∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S) ↔
            ((∃ t ∈ K'.tets, t ∉ L ∧ S = singImg (zhTetFinset t)) ∨
             (∃ t ∈ L, ∃ v ∈ zhTetFinset t,
               S = insert (zhTetFinset t) (singImg ((zhTetFinset t).erase v))))) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      refine ⟨K', LinearMap.id, sOf₀, hSd₀, ?_, ?_⟩
      · ext s
        simp [hRange₀]
      · intro S
        simp only [List.not_mem_nil, not_false_eq_true, true_and, false_and, exists_false, or_false]
        constructor
        · rintro ⟨τ, hτ, rfl⟩
          exact ⟨τ, hτ, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t, ht, rfl⟩
    | cons t₀ L' ih =>
      intro hNd hSub
      rw [List.map_cons, List.nodup_cons] at hNd
      obtain ⟨ht₀_not_map, hNd_L'⟩ := hNd
      have ht₀_K' : t₀ ∈ K'.tets := hSub t₀ (List.mem_cons.mpr (Or.inl rfl))
      have hSub_L' : ∀ t ∈ L', t ∈ K'.tets :=
        fun t ht => hSub t (List.mem_cons.mpr (Or.inr ht))
      have ht₀_not_L' : t₀ ∉ L' :=
        fun ht => ht₀_not_map (List.mem_map.mpr ⟨t₀, ht, rfl⟩)
      obtain ⟨M, ι, sOf, hSd, hRange, hTets⟩ := ih hNd_L' hSub_L'
      have ht₀_not_range : zhTetFinset t₀ ∉ Set.range sOf := by
        rw [hRange]
        rintro (hCard1 | ⟨t, ht, hEq⟩)
        · have h4 : (zhTetFinset t₀).card = 4 := hCard4_K' t₀ ht₀_K'
          have h1 : (zhTetFinset t₀).card = 1 := hCard1
          omega
        · exact ht₀_not_map (List.mem_map.mpr ⟨t, ht, hEq.symm⟩)
      have hτ₀_ex : ∃ τ₀ ∈ M.tets,
          (zhTetFinset τ₀).image sOf = singImg (zhTetFinset t₀) :=
        (hTets (singImg (zhTetFinset t₀))).mpr (Or.inl ⟨t₀, ht₀_K', ht₀_not_L', rfl⟩)
      obtain ⟨M', ι', sOf', hSd', hRange', hStep'⟩ :=
        hTetStep M ι sOf t₀ hSd ht₀_K' ht₀_not_range hτ₀_ex
      refine ⟨M', ι', sOf', hSd', ?_, ?_⟩
      · rw [hRange', hRange]
        ext s
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_setOf_eq]
        constructor
        · rintro (rfl | h1 | ⟨t, ht, rfl⟩)
          · exact Or.inr ⟨t₀, List.mem_cons.mpr (Or.inl rfl), rfl⟩
          · exact Or.inl h1
          · exact Or.inr ⟨t, List.mem_cons.mpr (Or.inr ht), rfl⟩
        · rintro (h1 | ⟨t, ht, rfl⟩)
          · exact Or.inr (Or.inl h1)
          · rcases List.mem_cons.mp ht with rfl | ht'
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨t, ht', rfl⟩)
      · intro S
        rw [hStep' S, hTets S]
        constructor
        · rintro (⟨hNe, (⟨t, ht, ht_not_L', rfl⟩ | ⟨t, ht_L', v, hv, rfl⟩)⟩ | ⟨v, hv, rfl⟩)
          · left
            refine ⟨t, ht, ?_, rfl⟩
            rw [List.mem_cons, not_or]
            exact ⟨fun hEq => hNe (hEq ▸ rfl), ht_not_L'⟩
          · exact Or.inr ⟨t, List.mem_cons.mpr (Or.inr ht_L'), v, hv, rfl⟩
          · exact Or.inr ⟨t₀, List.mem_cons.mpr (Or.inl rfl), v, hv, rfl⟩
        · rintro (⟨t, ht, ht_not_cons, rfl⟩ | ⟨t, ht_cons, v, hv, rfl⟩)
          · rw [List.mem_cons, not_or] at ht_not_cons
            left
            refine ⟨?_, Or.inl ⟨t, ht, ht_not_cons.2, rfl⟩⟩
            intro hEq
            exact ht_not_cons.1 (hTetInj hNd_K' t ht t₀ ht₀_K' (hSingInj hEq))
          · rcases List.mem_cons.mp ht_cons with rfl | ht_L'
            · exact Or.inr ⟨v, hv, rfl⟩
            · left
              refine ⟨?_, Or.inr ⟨t, ht_L', v, hv, rfl⟩⟩
              intro hEq
              have hMemSing_t : zhTetFinset t ∈ singImg (zhTetFinset t₀) := by
                dsimp only [singImg]
                rw [← hEq]
                exact Finset.mem_insert_self _ _
              have h1 : (zhTetFinset t).card = 1 := hSingMemCard _ _ hMemSing_t
              have h4 : (zhTetFinset t).card = 4 := hCard4_K' t (hSub_L' t ht_L')
              omega

  let L₄ := K'.tets.filter (fun t => decide (¬ (zhTetFinset t ⊆ A_fix)))
  have hNd_L₄ : (L₄.map zhTetFinset).Nodup :=
    hNd_K'.sublist (List.filter_sublist.map zhTetFinset)
  have hSub_L₄ : ∀ t ∈ L₄, t ∈ K'.tets :=
    fun t ht => (List.mem_filter.mp ht).1
  obtain ⟨M₁, ι₁, sOf₁, hSd₁, hRange₁_raw, hTets₁_raw⟩ := hPass1_ind L₄ hNd_L₄ hSub_L₄
  have hRange₁ : ∀ s ∈ Set.range sOf₁, s.card = 1 ∨ s.card = 4 := by
    intro s hs
    rw [hRange₁_raw] at hs
    rcases hs with h1 | ⟨t, ht, rfl⟩
    · exact Or.inl h1
    · exact Or.inr (hCard4_K' t (hSub_L₄ t ht))
  have hTets₁ : ∀ S : Finset (Finset (Fin K'.n)),
      (∃ τ ∈ M₁.tets, (zhTetFinset τ).image sOf₁ = S) ↔
        ((∃ t ∈ K'.tets, zhTetFinset t ⊆ A_fix ∧ S = singImg (zhTetFinset t)) ∨
         (∃ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ A_fix) ∧
           ∃ f : Finset (Fin K'.n), f ⊆ zhTetFinset t ∧ f.card = 3 ∧
             S = insert (zhTetFinset t) (singImg f))) := by
    intro S
    rw [hTets₁_raw S]
    constructor
    · rintro (⟨t, ht, ht_not_L₄, rfl⟩ | ⟨t, ht_L₄, v, hv, rfl⟩)
      · left
        refine ⟨t, ht, ?_, rfl⟩
        by_contra hNotSub
        exact ht_not_L₄ (List.mem_filter.mpr ⟨ht, decide_eq_true hNotSub⟩)
      · obtain ⟨ht, hDec⟩ := List.mem_filter.mp ht_L₄
        have hNotSub : ¬ (zhTetFinset t ⊆ A_fix) := of_decide_eq_true hDec
        obtain ⟨hf_sub, hf_card⟩ :=
          (hEraseBij (zhTetFinset t) ((zhTetFinset t).erase v) (hCard4_K' t ht)).mpr ⟨v, hv, rfl⟩
        exact Or.inr ⟨t, ht, hNotSub, (zhTetFinset t).erase v, hf_sub, hf_card, rfl⟩
    · rintro (⟨t, ht, ht_sub, rfl⟩ | ⟨t, ht, hNotSub, f, hf_sub, hf_card, rfl⟩)
      · left
        refine ⟨t, ht, ?_, rfl⟩
        intro ht_L₄
        exact of_decide_eq_true (List.mem_filter.mp ht_L₄).2 ht_sub
      · obtain ⟨v, hv, rfl⟩ :=
          (hEraseBij (zhTetFinset t) f (hCard4_K' t ht)).mp ⟨hf_sub, hf_card⟩
        exact Or.inr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hNotSub⟩, v, hv, rfl⟩

  
  have hPass2_ind : ∀ (L : List (Finset (Fin K'.n))),
      L.Nodup →
      (∀ f ∈ L, f.card = 3 ∧ ¬ (f ⊆ A_fix) ∧ ∃ t ∈ K'.tets, f ⊆ zhTetFinset t) →
      ∃ (M : ZHCombMan3)
        (ι : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
        (sOf : Fin M.n → Finset (Fin K'.n)),
        SdState M ι sOf ∧
        Set.range sOf = Set.range sOf₁ ∪ {s : Finset (Fin K'.n) | s ∈ L} ∧
        (∀ S : Finset (Finset (Fin K'.n)),
          (∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S) ↔
            ((∃ t ∈ K'.tets, zhTetFinset t ⊆ A_fix ∧ S = singImg (zhTetFinset t)) ∨
             (∃ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ A_fix) ∧
               ∃ f : Finset (Fin K'.n), f ⊆ zhTetFinset t ∧ f.card = 3 ∧ f ∉ L ∧
                 S = insert (zhTetFinset t) (singImg f)) ∨
             (∃ t ∈ K'.tets,
               ∃ f : Finset (Fin K'.n), f ⊆ zhTetFinset t ∧ f ∈ L ∧
                 ∃ v ∈ f, S = insert (zhTetFinset t) (insert f (singImg (f.erase v)))))) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      refine ⟨M₁, ι₁, sOf₁, hSd₁, ?_, ?_⟩
      · ext s
        simp
      · intro S
        rw [hTets₁ S]
        constructor
        · rintro (h1 | ⟨t, ht, hna, f, hfs, hfc, rfl⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨t, ht, hna, f, hfs, hfc, List.not_mem_nil, rfl⟩)
        · rintro (h1 | ⟨t, ht, hna, f, hfs, hfc, _, rfl⟩ | ⟨_, _, _, _, hf_nil, _⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨t, ht, hna, f, hfs, hfc, rfl⟩
          · cases hf_nil
    | cons f₀ L' ih =>
      intro hNd hProps
      obtain ⟨hf₀_not_L', hNd_L'⟩ := List.nodup_cons.mp hNd
      obtain ⟨hf₀_card, hf₀_not_A, ⟨t₀, ht₀_K', hf₀_sub_t₀⟩⟩ :=
        hProps f₀ (List.mem_cons.mpr (Or.inl rfl))
      have hProps_L' : ∀ f ∈ L',
          f.card = 3 ∧ ¬ (f ⊆ A_fix) ∧ ∃ t ∈ K'.tets, f ⊆ zhTetFinset t :=
        fun f hf => hProps f (List.mem_cons.mpr (Or.inr hf))
      obtain ⟨M, ι, sOf, hSd, hRange, hTets⟩ := ih hNd_L' hProps_L'
      have hf₀_not_bdry : ¬ K'.isBdryFace f₀ :=
        fun hBdry => hf₀_not_A (hBdryAfix f₀ hBdry)
      have hf₀_not_range : f₀ ∉ Set.range sOf := by
        rw [hRange]
        rintro (hIn1 | hInL')
        · rcases hRange₁ f₀ hIn1 with h1 | h4 <;> omega
        · exact hf₀_not_L' hInL'
      have ht₀_not_A : ¬ (zhTetFinset t₀ ⊆ A_fix) :=
        fun hSub => hf₀_not_A (hf₀_sub_t₀.trans hSub)
      have hτ₀_ex : ∃ τ₀ ∈ M.tets, singImg f₀ ⊆ (zhTetFinset τ₀).image sOf := by
        obtain ⟨τ₀, hτ₀, hEq⟩ :=
          (hTets (insert (zhTetFinset t₀) (singImg f₀))).mpr
            (Or.inr (Or.inl ⟨t₀, ht₀_K', ht₀_not_A, f₀, hf₀_sub_t₀, hf₀_card, hf₀_not_L', rfl⟩))
        exact ⟨τ₀, hτ₀, hEq.symm ▸ Finset.subset_insert _ _⟩
      obtain ⟨M', ι', sOf', hSd', hRange', hStep'⟩ :=
        hFaceStep M ι sOf f₀ hSd hf₀_card hf₀_not_bdry hf₀_not_range hτ₀_ex
      have hNotSub_P2_1 : ∀ t ∈ K'.tets, zhTetFinset t ⊆ A_fix →
          ¬ (singImg f₀ ⊆ singImg (zhTetFinset t)) := by
        intro t _ ht_A hSub
        exact hf₀_not_A (((hSingSub f₀ (zhTetFinset t)).mp hSub).trans ht_A)
      have hSub_P2_2 : ∀ t ∈ K'.tets, ∀ f : Finset (Fin K'.n), f.card = 3 →
          (singImg f₀ ⊆ insert (zhTetFinset t) (singImg f) ↔ f = f₀) := by
        intro t ht f hf_c
        constructor
        · intro hSub
          have hSubSing : singImg f₀ ⊆ singImg f := by
            intro s hs
            rcases Finset.mem_insert.mp (hSub hs) with rfl | hs_f
            · have h1 := hSingMemCard f₀ _ hs
              have h4 := hCard4_K' t ht
              omega
            · exact hs_f
          exact (Finset.eq_of_subset_of_card_le ((hSingSub f₀ f).mp hSubSing) (by omega)).symm
        · rintro rfl
          exact Finset.subset_insert _ _
      have hNotSub_P2_3 : ∀ t ∈ K'.tets, ∀ f ∈ L', ∀ v ∈ f,
          ¬ (singImg f₀ ⊆ insert (zhTetFinset t) (insert f (singImg (f.erase v)))) := by
        intro t ht f hf_L' v hv hSub
        have hf_c : f.card = 3 := (hProps_L' f hf_L').1
        have hSubSing : singImg f₀ ⊆ singImg (f.erase v) := by
          intro s hs
          have hs1 : s.card = 1 := hSingMemCard f₀ s hs
          rcases Finset.mem_insert.mp (hSub hs) with rfl | hs_ins2
          · have h4 := hCard4_K' t ht; omega
          · rcases Finset.mem_insert.mp hs_ins2 with rfl | hs_er
            · omega
            · exact hs_er
        have hCardLe : f₀.card ≤ (f.erase v).card :=
          Finset.card_le_card ((hSingSub f₀ (f.erase v)).mp hSubSing)
        have hEraseC : (f.erase v).card = 2 := by
          rw [Finset.card_erase_of_mem hv, hf_c]
        omega
      have hSplit_P2 : ∀ t ∈ K'.tets, ∀ v ∈ f₀,
          insert f₀ ((insert (zhTetFinset t) (singImg f₀)).erase ({v} : Finset (Fin K'.n))) =
            insert (zhTetFinset t) (insert f₀ (singImg (f₀.erase v))) := by
        intro t ht v _
        have hNeT : ({v} : Finset (Fin K'.n)) ≠ zhTetFinset t := by
          intro hEq
          have h1 : ({v} : Finset (Fin K'.n)).card = (zhTetFinset t).card :=
            congrArg Finset.card hEq
          rw [Finset.card_singleton, hCard4_K' t ht] at h1
          omega
        rw [Finset.erase_insert_of_ne hNeT.symm, hSingErase f₀ v, Finset.insert_comm]
      refine ⟨M', ι', sOf', hSd', ?_, ?_⟩
      · rw [hRange', hRange]
        ext s
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_setOf_eq, List.mem_cons]
        tauto
      · intro S
        rw [hStep' S]
        constructor
        · rintro (⟨hNotSub, hExM⟩ | ⟨S₀, hExM, hSub, v, hv, rfl⟩)
          · rcases (hTets S).mp hExM with
              (⟨t, ht, ht_A, rfl⟩ |
               ⟨t, ht, ht_not_A, f, hf_sub, hf_c, hf_not_L', rfl⟩ |
               ⟨t, ht, f, hf_sub, hf_L', v, hv, rfl⟩)
            · exact Or.inl ⟨t, ht, ht_A, rfl⟩
            · right; left
              refine ⟨t, ht, ht_not_A, f, hf_sub, hf_c, ?_, rfl⟩
              rw [List.mem_cons, not_or]
              exact ⟨fun hEq => hNotSub ((hSub_P2_2 t ht f hf_c).mpr hEq), hf_not_L'⟩
            · exact Or.inr (Or.inr ⟨t, ht, f, hf_sub, List.mem_cons.mpr (Or.inr hf_L'), v, hv, rfl⟩)
          · rcases (hTets S₀).mp hExM with
              (⟨t, ht, ht_A, rfl⟩ |
               ⟨t, ht, _, f, hf_sub, hf_c, _, rfl⟩ |
               ⟨t, ht, f, _, hf_L', w, hw, rfl⟩)
            · exact False.elim (hNotSub_P2_1 t ht ht_A hSub)
            · have hEq_f : f = f₀ := (hSub_P2_2 t ht f hf_c).mp hSub
              rw [hEq_f] at hf_sub ⊢
              exact Or.inr (Or.inr ⟨t, ht, f₀, hf_sub,
                List.mem_cons.mpr (Or.inl rfl), v, hv, hSplit_P2 t ht v hv⟩)
            · exact False.elim (hNotSub_P2_3 t ht f hf_L' w hw hSub)
        · rintro (⟨t, ht, ht_A, rfl⟩ |
                  ⟨t, ht, ht_not_A, f, hf_sub, hf_c, hf_not_cons, rfl⟩ |
                  ⟨t, ht, f, hf_sub, hf_cons, v, hv, rfl⟩)
          · left
            exact ⟨hNotSub_P2_1 t ht ht_A, (hTets _).mpr (Or.inl ⟨t, ht, ht_A, rfl⟩)⟩
          · rw [List.mem_cons, not_or] at hf_not_cons
            left
            exact ⟨fun hSub => hf_not_cons.1 ((hSub_P2_2 t ht f hf_c).mp hSub),
              (hTets _).mpr (Or.inr (Or.inl ⟨t, ht, ht_not_A, f, hf_sub, hf_c, hf_not_cons.2, rfl⟩))⟩
          · rcases List.mem_cons.mp hf_cons with hf_eq | hf_L'
            · rw [hf_eq] at hf_sub hv ⊢
              right
              have ht_not_A : ¬ (zhTetFinset t ⊆ A_fix) :=
                fun hA => hf₀_not_A (hf_sub.trans hA)
              exact ⟨insert (zhTetFinset t) (singImg f₀),
                (hTets _).mpr (Or.inr (Or.inl ⟨t, ht, ht_not_A, f₀, hf_sub, hf₀_card, hf₀_not_L', rfl⟩)),
                Finset.subset_insert _ _,
                v, hv, (hSplit_P2 t ht v hv).symm⟩
            · left
              exact ⟨hNotSub_P2_3 t ht f hf_L' v hv,
                (hTets _).mpr (Or.inr (Or.inr ⟨t, ht, f, hf_sub, hf_L', v, hv, rfl⟩))⟩

  let L₃ : List (Finset (Fin K'.n)) :=
    ((Finset.univ.powersetCard 3).filter (fun f : Finset (Fin K'.n) =>
      ¬ (f ⊆ A_fix) ∧ ∃ t ∈ K'.tets, f ⊆ zhTetFinset t)).toList
  have hNd_L₃ : L₃.Nodup := Finset.nodup_toList _
  have hProps_L₃ : ∀ f ∈ L₃,
      f.card = 3 ∧ ¬ (f ⊆ A_fix) ∧ ∃ t ∈ K'.tets, f ⊆ zhTetFinset t := by
    intro f hf
    dsimp only [L₃] at hf
    rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_powersetCard] at hf
    exact ⟨hf.1.2, hf.2.1, hf.2.2⟩
  obtain ⟨M₂, ι₂, sOf₂, hSd₂, hRange₂_raw, hTets₂_raw⟩ := hPass2_ind L₃ hNd_L₃ hProps_L₃
  have hNoCard2 : ∀ s ∈ Set.range sOf₂, s.card ≠ 2 := by
    intro s hs
    rw [hRange₂_raw] at hs
    rcases hs with hIn1 | hInL₃
    · rcases hRange₁ s hIn1 with h1 | h4 <;> omega
    · have h3 : s.card = 3 := (hProps_L₃ s hInL₃).1
      omega
  have hMem_L₃ : ∀ t ∈ K'.tets, ∀ f : Finset (Fin K'.n),
      f ⊆ zhTetFinset t → f.card = 3 → (f ∈ L₃ ↔ ¬ (f ⊆ A_fix)) := by
    intro t ht f hf_sub hf_c
    dsimp only [L₃]
    rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h => h.2.1, fun hNotA => ⟨⟨Finset.subset_univ f, hf_c⟩, hNotA, t, ht, hf_sub⟩⟩
  have hTets₂ : ∀ S : Finset (Finset (Fin K'.n)),
      (∃ τ ∈ M₂.tets, (zhTetFinset τ).image sOf₂ = S) ↔
        ((∃ t ∈ K'.tets, zhTetFinset t ⊆ A_fix ∧ S = singImg (zhTetFinset t)) ∨
         (∃ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ A_fix) ∧
           ∃ f : Finset (Fin K'.n), f ⊆ zhTetFinset t ∧ f.card = 3 ∧ f ⊆ A_fix ∧
             S = insert (zhTetFinset t) (singImg f)) ∨
         (∃ t ∈ K'.tets,
           ∃ f : Finset (Fin K'.n), f ⊆ zhTetFinset t ∧ f.card = 3 ∧ ¬ (f ⊆ A_fix) ∧
             ∃ e : Finset (Fin K'.n), e ⊆ f ∧ e.card = 2 ∧
               S = insert (zhTetFinset t) (insert f (singImg e)))) := by
    intro S
    rw [hTets₂_raw S]
    constructor
    · rintro (hA | ⟨t, ht, ht_not_A, f, hf_sub, hf_c, hf_not_L₃, rfl⟩ |
              ⟨t, ht, f, hf_sub, hf_L₃, v, hv, rfl⟩)
      · exact Or.inl hA
      · have hf_A : f ⊆ A_fix := by
          by_contra hNotA
          exact hf_not_L₃ ((hMem_L₃ t ht f hf_sub hf_c).mpr hNotA)
        exact Or.inr (Or.inl ⟨t, ht, ht_not_A, f, hf_sub, hf_c, hf_A, rfl⟩)
      · obtain ⟨hf_c, hf_not_A, _⟩ := hProps_L₃ f hf_L₃
        obtain ⟨he_sub, he_c⟩ := (hEraseBij f (f.erase v) hf_c).mpr ⟨v, hv, rfl⟩
        exact Or.inr (Or.inr ⟨t, ht, f, hf_sub, hf_c, hf_not_A, f.erase v, he_sub, he_c, rfl⟩)
    · rintro (hA | ⟨t, ht, ht_not_A, f, hf_sub, hf_c, hf_A, rfl⟩ |
              ⟨t, ht, f, hf_sub, hf_c, hf_not_A, e, he_sub, he_c, rfl⟩)
      · exact Or.inl hA
      · have hf_not_L₃ : f ∉ L₃ :=
          fun hm => ((hMem_L₃ t ht f hf_sub hf_c).mp hm) hf_A
        exact Or.inr (Or.inl ⟨t, ht, ht_not_A, f, hf_sub, hf_c, hf_not_L₃, rfl⟩)
      · have hf_L₃ : f ∈ L₃ := (hMem_L₃ t ht f hf_sub hf_c).mpr hf_not_A
        obtain ⟨v, hv, rfl⟩ := (hEraseBij f e hf_c).mp ⟨he_sub, he_c⟩
        exact Or.inr (Or.inr ⟨t, ht, f, hf_sub, hf_L₃, v, hv, rfl⟩)

  
  have hPass3_ind : ∀ (L : List (Finset (Fin K'.n))),
      L.Nodup →
      (∀ e ∈ L, e.card = 2 ∧ ¬ (e ⊆ A_fix) ∧ ∃ t ∈ K'.tets, e ⊆ zhTetFinset t) →
      ∃ (M : ZHCombMan3)
        (ι : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
        (sOf : Fin M.n → Finset (Fin K'.n)),
        SdState M ι sOf ∧
        Set.range sOf = Set.range sOf₂ ∪ {s : Finset (Fin K'.n) | s ∈ L} ∧
        (∀ S : Finset (Finset (Fin K'.n)),
          (∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S) ↔
            ((∃ t ∈ K'.tets, zhTetFinset t ⊆ A_fix ∧ S = singImg (zhTetFinset t)) ∨
             (∃ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ A_fix) ∧
               ∃ f : Finset (Fin K'.n), f ⊆ zhTetFinset t ∧ f.card = 3 ∧ f ⊆ A_fix ∧
                 S = insert (zhTetFinset t) (singImg f)) ∨
             (∃ t ∈ K'.tets,
               ∃ f : Finset (Fin K'.n), f ⊆ zhTetFinset t ∧ f.card = 3 ∧ ¬ (f ⊆ A_fix) ∧
                 ∃ e : Finset (Fin K'.n), e ⊆ f ∧ e.card = 2 ∧ e ∉ L ∧
                   S = insert (zhTetFinset t) (insert f (singImg e))) ∨
             (∃ t ∈ K'.tets,
               ∃ f : Finset (Fin K'.n), f ⊆ zhTetFinset t ∧ f.card = 3 ∧ ¬ (f ⊆ A_fix) ∧
                 ∃ e : Finset (Fin K'.n), e ⊆ f ∧ e ∈ L ∧
                   ∃ v ∈ e,
                     S = insert (zhTetFinset t) (insert f (insert e (singImg (e.erase v))))))) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      refine ⟨M₂, ι₂, sOf₂, hSd₂, ?_, ?_⟩
      · ext s
        simp
      · intro S
        rw [hTets₂ S]
        constructor
        · rintro (h1 | h2 | ⟨t, ht, f, hfs, hfc, hna, e, hes, hec, rfl⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl ⟨t, ht, f, hfs, hfc, hna, e, hes, hec, List.not_mem_nil, rfl⟩))
        · rintro (h1 | h2 | ⟨t, ht, f, hfs, hfc, hna, e, hes, hec, _, rfl⟩ |
                  ⟨_, _, _, _, _, _, _, _, he_nil, _⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨t, ht, f, hfs, hfc, hna, e, hes, hec, rfl⟩)
          · cases he_nil
    | cons e₀ L' ih =>
      intro hNd hProps
      obtain ⟨he₀_not_L', hNd_L'⟩ := List.nodup_cons.mp hNd
      obtain ⟨he₀_card, he₀_not_A, ⟨t₀, ht₀_K', he₀_sub_t₀⟩⟩ :=
        hProps e₀ (List.mem_cons.mpr (Or.inl rfl))
      have hProps_L' : ∀ e ∈ L',
          e.card = 2 ∧ ¬ (e ⊆ A_fix) ∧ ∃ t ∈ K'.tets, e ⊆ zhTetFinset t :=
        fun e he => hProps e (List.mem_cons.mpr (Or.inr he))
      obtain ⟨M, ι, sOf, hSd, hRange, hTets⟩ := ih hNd_L' hProps_L'
      have he₀_no_bdry : ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → ¬ (e₀ ⊆ f_b) :=
        fun f_b hf_b hSub => he₀_not_A (hSub.trans (hBdryAfix f_b hf_b))
      have he₀_not_range : e₀ ∉ Set.range sOf := by
        rw [hRange]
        rintro (hIn2 | hInL')
        · exact hNoCard2 e₀ hIn2 he₀_card
        · exact he₀_not_L' hInL'
      have hτ₀_ex : ∃ τ₀ ∈ M.tets, singImg e₀ ⊆ (zhTetFinset τ₀).image sOf := by
        have hDiffPos : 0 < (zhTetFinset t₀ \ e₀).card := by
          rw [Finset.card_sdiff_of_subset he₀_sub_t₀, hCard4_K' t₀ ht₀_K', he₀_card]
          omega
        obtain ⟨w₃, hw₃_mem⟩ := Finset.card_pos.mp hDiffPos
        obtain ⟨hw₃_t₀, hw₃_not_e₀⟩ := Finset.mem_sdiff.mp hw₃_mem
        let f₀ : Finset (Fin K'.n) := insert w₃ e₀
        have hf₀_sub : f₀ ⊆ zhTetFinset t₀ :=
          Finset.insert_subset_iff.mpr ⟨hw₃_t₀, he₀_sub_t₀⟩
        have hf₀_card : f₀.card = 3 := by
          dsimp only [f₀]
          rw [Finset.card_insert_of_notMem hw₃_not_e₀, he₀_card]
        have hf₀_not_A : ¬ (f₀ ⊆ A_fix) :=
          fun hA => he₀_not_A ((Finset.subset_insert w₃ e₀).trans hA)
        obtain ⟨τ₀, hτ₀, hEq⟩ :=
          (hTets (insert (zhTetFinset t₀) (insert f₀ (singImg e₀)))).mpr
            (Or.inr (Or.inr (Or.inl ⟨t₀, ht₀_K', f₀, hf₀_sub, hf₀_card, hf₀_not_A,
              e₀, Finset.subset_insert w₃ e₀, he₀_card, he₀_not_L', rfl⟩)))
        refine ⟨τ₀, hτ₀, ?_⟩
        rw [hEq]
        exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      obtain ⟨M', ι', sOf', hSd', hRange', hStep'⟩ :=
        hEdgeStep M ι sOf e₀ hSd he₀_card he₀_no_bdry he₀_not_range hτ₀_ex
      have hNotSub_P3_1 : ∀ t ∈ K'.tets, zhTetFinset t ⊆ A_fix →
          ¬ (singImg e₀ ⊆ singImg (zhTetFinset t)) := by
        intro t _ ht_A hSub
        exact he₀_not_A (((hSingSub e₀ (zhTetFinset t)).mp hSub).trans ht_A)
      have hNotSub_P3_2 : ∀ t ∈ K'.tets, ∀ f : Finset (Fin K'.n), f ⊆ A_fix →
          ¬ (singImg e₀ ⊆ insert (zhTetFinset t) (singImg f)) := by
        intro t ht f hf_A hSub
        have hSubSing : singImg e₀ ⊆ singImg f := by
          intro s hs
          rcases Finset.mem_insert.mp (hSub hs) with rfl | hs_f
          · have h1 := hSingMemCard e₀ _ hs
            have h4 := hCard4_K' t ht
            omega
          · exact hs_f
        exact he₀_not_A (((hSingSub e₀ f).mp hSubSing).trans hf_A)
      have hSub_P3_3 : ∀ t ∈ K'.tets, ∀ f : Finset (Fin K'.n), f.card = 3 →
          ∀ e : Finset (Fin K'.n), e.card = 2 →
          (singImg e₀ ⊆ insert (zhTetFinset t) (insert f (singImg e)) ↔ e = e₀) := by
        intro t ht f hf_c e he_c
        constructor
        · intro hSub
          have hSubSing : singImg e₀ ⊆ singImg e := by
            intro s hs
            have hs1 : s.card = 1 := hSingMemCard e₀ s hs
            rcases Finset.mem_insert.mp (hSub hs) with rfl | hs_ins2
            · have h4 := hCard4_K' t ht; omega
            · rcases Finset.mem_insert.mp hs_ins2 with rfl | hs_e
              · omega
              · exact hs_e
          exact (Finset.eq_of_subset_of_card_le ((hSingSub e₀ e).mp hSubSing) (by omega)).symm
        · rintro rfl
          exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      have hNotSub_P3_4 : ∀ t ∈ K'.tets, ∀ f : Finset (Fin K'.n), f.card = 3 →
          ∀ e ∈ L', ∀ v ∈ e,
          ¬ (singImg e₀ ⊆ insert (zhTetFinset t) (insert f (insert e (singImg (e.erase v))))) := by
        intro t ht f hf_c e he_L' v hv hSub
        have he_c : e.card = 2 := (hProps_L' e he_L').1
        have hSubSing : singImg e₀ ⊆ singImg (e.erase v) := by
          intro s hs
          have hs1 : s.card = 1 := hSingMemCard e₀ s hs
          rcases Finset.mem_insert.mp (hSub hs) with rfl | hs_ins2
          · have h4 := hCard4_K' t ht; omega
          · rcases Finset.mem_insert.mp hs_ins2 with rfl | hs_ins3
            · omega
            · rcases Finset.mem_insert.mp hs_ins3 with rfl | hs_er
              · omega
              · exact hs_er
        have hCardLe : e₀.card ≤ (e.erase v).card :=
          Finset.card_le_card ((hSingSub e₀ (e.erase v)).mp hSubSing)
        have hEraseC : (e.erase v).card = 1 := by
          rw [Finset.card_erase_of_mem hv, he_c]
        omega
      have hSplit_P3 : ∀ t ∈ K'.tets, ∀ f : Finset (Fin K'.n), f.card = 3 → ∀ v ∈ e₀,
          insert e₀
            ((insert (zhTetFinset t) (insert f (singImg e₀))).erase ({v} : Finset (Fin K'.n))) =
            insert (zhTetFinset t) (insert f (insert e₀ (singImg (e₀.erase v)))) := by
        intro t ht f hf_c v _
        have hNeT : ({v} : Finset (Fin K'.n)) ≠ zhTetFinset t := by
          intro hEq
          have h1 := congrArg Finset.card hEq
          rw [Finset.card_singleton, hCard4_K' t ht] at h1
          omega
        have hNeF : ({v} : Finset (Fin K'.n)) ≠ f := by
          intro hEq
          have h1 := congrArg Finset.card hEq
          rw [Finset.card_singleton, hf_c] at h1
          omega
        rw [Finset.erase_insert_of_ne hNeT.symm, Finset.erase_insert_of_ne hNeF.symm,
          hSingErase e₀ v,
          Finset.insert_comm e₀ (zhTetFinset t), Finset.insert_comm e₀ f]
      refine ⟨M', ι', sOf', hSd', ?_, ?_⟩
      · rw [hRange', hRange]
        ext s
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_setOf_eq, List.mem_cons]
        tauto
      · intro S
        rw [hStep' S]
        constructor
        · rintro (⟨hNotSub, hExM⟩ | ⟨S₀, hExM, hSub, v, hv, rfl⟩)
          · rcases (hTets S).mp hExM with
              (⟨t, ht, ht_A, rfl⟩ |
               ⟨t, ht, ht_not_A, f, hf_sub, hf_c, hf_A, rfl⟩ |
               ⟨t, ht, f, hf_sub, hf_c, hf_not_A, e, he_sub, he_c, he_not_L', rfl⟩ |
               ⟨t, ht, f, hf_sub, hf_c, hf_not_A, e, he_sub, he_L', v, hv, rfl⟩)
            · exact Or.inl ⟨t, ht, ht_A, rfl⟩
            · exact Or.inr (Or.inl ⟨t, ht, ht_not_A, f, hf_sub, hf_c, hf_A, rfl⟩)
            · right; right; left
              refine ⟨t, ht, f, hf_sub, hf_c, hf_not_A, e, he_sub, he_c, ?_, rfl⟩
              rw [List.mem_cons, not_or]
              exact ⟨fun hEq => hNotSub ((hSub_P3_3 t ht f hf_c e he_c).mpr hEq), he_not_L'⟩
            · exact Or.inr (Or.inr (Or.inr ⟨t, ht, f, hf_sub, hf_c, hf_not_A,
                e, he_sub, List.mem_cons.mpr (Or.inr he_L'), v, hv, rfl⟩))
          · rcases (hTets S₀).mp hExM with
              (⟨t, ht, ht_A, rfl⟩ |
               ⟨t, ht, _, f, _, _, hf_A, rfl⟩ |
               ⟨t, ht, f, hf_sub, hf_c, hf_not_A, e, he_sub, he_c, _, rfl⟩ |
               ⟨t, ht, f, _, hf_c, _, e, _, he_L', w, hw, rfl⟩)
            · exact False.elim (hNotSub_P3_1 t ht ht_A hSub)
            · exact False.elim (hNotSub_P3_2 t ht f hf_A hSub)
            · have hEq_e : e = e₀ := (hSub_P3_3 t ht f hf_c e he_c).mp hSub
              rw [hEq_e] at he_sub ⊢
              exact Or.inr (Or.inr (Or.inr ⟨t, ht, f, hf_sub, hf_c, hf_not_A,
                e₀, he_sub, List.mem_cons.mpr (Or.inl rfl), v, hv, hSplit_P3 t ht f hf_c v hv⟩))
            · exact False.elim (hNotSub_P3_4 t ht f hf_c e he_L' w hw hSub)
        · rintro (⟨t, ht, ht_A, rfl⟩ |
                  ⟨t, ht, ht_not_A, f, hf_sub, hf_c, hf_A, rfl⟩ |
                  ⟨t, ht, f, hf_sub, hf_c, hf_not_A, e, he_sub, he_c, he_not_cons, rfl⟩ |
                  ⟨t, ht, f, hf_sub, hf_c, hf_not_A, e, he_sub, he_cons, v, hv, rfl⟩)
          · left
            exact ⟨hNotSub_P3_1 t ht ht_A, (hTets _).mpr (Or.inl ⟨t, ht, ht_A, rfl⟩)⟩
          · left
            exact ⟨hNotSub_P3_2 t ht f hf_A,
              (hTets _).mpr (Or.inr (Or.inl ⟨t, ht, ht_not_A, f, hf_sub, hf_c, hf_A, rfl⟩))⟩
          · rw [List.mem_cons, not_or] at he_not_cons
            left
            exact ⟨fun hSub => he_not_cons.1 ((hSub_P3_3 t ht f hf_c e he_c).mp hSub),
              (hTets _).mpr (Or.inr (Or.inr (Or.inl ⟨t, ht, f, hf_sub, hf_c, hf_not_A,
                e, he_sub, he_c, he_not_cons.2, rfl⟩)))⟩
          · rcases List.mem_cons.mp he_cons with he_eq | he_L'
            · rw [he_eq] at he_sub hv ⊢
              right
              exact ⟨insert (zhTetFinset t) (insert f (singImg e₀)),
                (hTets _).mpr (Or.inr (Or.inr (Or.inl ⟨t, ht, f, hf_sub, hf_c, hf_not_A,
                  e₀, he_sub, he₀_card, he₀_not_L', rfl⟩))),
                (Finset.subset_insert _ _).trans (Finset.subset_insert _ _),
                v, hv, (hSplit_P3 t ht f hf_c v hv).symm⟩
            · left
              exact ⟨hNotSub_P3_4 t ht f hf_c e he_L' v hv,
                (hTets _).mpr (Or.inr (Or.inr (Or.inr ⟨t, ht, f, hf_sub, hf_c, hf_not_A,
                  e, he_sub, he_L', v, hv, rfl⟩)))⟩

  let L₂ : List (Finset (Fin K'.n)) :=
    ((Finset.univ.powersetCard 2).filter (fun e : Finset (Fin K'.n) =>
      ¬ (e ⊆ A_fix) ∧ ∃ t ∈ K'.tets, e ⊆ zhTetFinset t)).toList
  have hNd_L₂ : L₂.Nodup := Finset.nodup_toList _
  have hProps_L₂ : ∀ e ∈ L₂,
      e.card = 2 ∧ ¬ (e ⊆ A_fix) ∧ ∃ t ∈ K'.tets, e ⊆ zhTetFinset t := by
    intro e he
    dsimp only [L₂] at he
    rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_powersetCard] at he
    exact ⟨he.1.2, he.2.1, he.2.2⟩
  obtain ⟨K_sd, ι_sd, sOf, hSd_fin, _, hTets_fin⟩ := hPass3_ind L₂ hNd_L₂ hProps_L₂
  have hMem_L₂ : ∀ t ∈ K'.tets, ∀ e : Finset (Fin K'.n),
      e ⊆ zhTetFinset t → e.card = 2 → (e ∈ L₂ ↔ ¬ (e ⊆ A_fix)) := by
    intro t ht e he_sub he_c
    dsimp only [L₂]
    rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h => h.2.1, fun hNotA => ⟨⟨Finset.subset_univ e, he_c⟩, hNotA, t, ht, he_sub⟩⟩

  
  have h4Type : ∀ S : Finset (Finset (Fin K'.n)),
      (∃ τ_sd ∈ K_sd.tets, (zhTetFinset τ_sd).image sOf = S) ↔
        ((∃ t ∈ K'.tets, zhTetFinset t ⊆ A_fix ∧ S = singImg (zhTetFinset t)) ∨
         (∃ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ A_fix) ∧
           ∃ f : Finset (Fin K'.n), f ⊆ zhTetFinset t ∧ f.card = 3 ∧ f ⊆ A_fix ∧
             S = insert (zhTetFinset t) (singImg f)) ∨
         (∃ t ∈ K'.tets,
           ∃ f : Finset (Fin K'.n), f ⊆ zhTetFinset t ∧ f.card = 3 ∧ ¬ (f ⊆ A_fix) ∧
             ∃ e : Finset (Fin K'.n), e ⊆ f ∧ e.card = 2 ∧ e ⊆ A_fix ∧
               S = insert (zhTetFinset t) (insert f (singImg e))) ∨
         (∃ t ∈ K'.tets,
           ∃ s₀ s₁ s₂ : Finset (Fin K'.n),
             s₀.card = 1 ∧ s₀ ⊂ s₁ ∧ ¬ (s₁ ⊆ A_fix) ∧ s₁ ⊂ s₂ ∧ s₂ ⊂ zhTetFinset t ∧
             S = ({s₀, s₁, s₂, zhTetFinset t} : Finset (Finset (Fin K'.n))))) := by
    intro S
    rw [hTets_fin S]
    constructor
    · rintro (hA | hB |
              ⟨t, ht, f, hf_sub, hf_c, hf_not_A, e, he_sub, he_c, he_not_L₂, rfl⟩ |
              ⟨t, ht, f, hf_sub, hf_c, _, e, he_sub, he_L₂, v, hv, rfl⟩)
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)
      · have he_A : e ⊆ A_fix := by
          by_contra hNotA
          exact he_not_L₂ ((hMem_L₂ t ht e (he_sub.trans hf_sub) he_c).mpr hNotA)
        exact Or.inr (Or.inr (Or.inl ⟨t, ht, f, hf_sub, hf_c, hf_not_A, e, he_sub, he_c, he_A, rfl⟩))
      · obtain ⟨he_c, he_not_A, _⟩ := hProps_L₂ e he_L₂
        let s₀ : Finset (Fin K'.n) := e.erase v
        have hs₀_c : s₀.card = 1 := by
          dsimp only [s₀]
          rw [Finset.card_erase_of_mem hv, he_c]
        have hs₀₁ : s₀ ⊂ e := Finset.erase_ssubset hv
        have hs₁₂ : e ⊂ f := Finset.ssubset_iff_subset_ne.mpr ⟨he_sub, fun hEq => by
          have h1 := congrArg Finset.card hEq; omega⟩
        have hs₂₃ : f ⊂ zhTetFinset t := Finset.ssubset_iff_subset_ne.mpr ⟨hf_sub, fun hEq => by
          have h1 := congrArg Finset.card hEq; rw [hf_c, hCard4_K' t ht] at h1; omega⟩
        obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hs₀_c
        have hSing_s₀ : singImg s₀ = {s₀} := by
          rw [hw₀_eq]
          simp only [singImg, Finset.image_singleton]
        refine Or.inr (Or.inr (Or.inr ⟨t, ht, s₀, e, f, hs₀_c, hs₀₁, he_not_A, hs₁₂, hs₂₃, ?_⟩))
        change insert (zhTetFinset t) (insert f (insert e (singImg s₀))) =
          {s₀, e, f, zhTetFinset t}
        rw [hSing_s₀]
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
    · rintro (hA | hB |
              ⟨t, ht, f, hf_sub, hf_c, hf_not_A, e, he_sub, he_c, he_A, rfl⟩ |
              ⟨t, ht, s₀, s₁, s₂, hs₀_c, hs₀₁, hs₁_not_A, hs₁₂, hs₂₃, rfl⟩)
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)
      · have he_not_L₂ : e ∉ L₂ :=
          fun hm => ((hMem_L₂ t ht e (he_sub.trans hf_sub) he_c).mp hm) he_A
        exact Or.inr (Or.inr (Or.inl ⟨t, ht, f, hf_sub, hf_c, hf_not_A,
          e, he_sub, he_c, he_not_L₂, rfl⟩))
      · have hc01 : s₀.card < s₁.card := Finset.card_lt_card hs₀₁
        have hc12 : s₁.card < s₂.card := Finset.card_lt_card hs₁₂
        have hc23 : s₂.card < (zhTetFinset t).card := Finset.card_lt_card hs₂₃
        have hcT : (zhTetFinset t).card = 4 := hCard4_K' t ht
        have hs₁_c : s₁.card = 2 := by omega
        have hs₂_c : s₂.card = 3 := by omega
        have hs₂_not_A : ¬ (s₂ ⊆ A_fix) :=
          fun hA => hs₁_not_A (hs₁₂.subset.trans hA)
        have hs₁_L₂ : s₁ ∈ L₂ :=
          (hMem_L₂ t ht s₁ (hs₁₂.subset.trans hs₂₃.subset) hs₁_c).mpr hs₁_not_A
        obtain ⟨v, hv, hs₀_eq⟩ := (hEraseBij s₁ s₀ hs₁_c).mp ⟨hs₀₁.subset, hs₀_c⟩
        obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hs₀_c
        have hSing_er : singImg (s₁.erase v) = {s₀} := by
          rw [← hs₀_eq, hw₀_eq]
          simp only [singImg, Finset.image_singleton]
        refine Or.inr (Or.inr (Or.inr ⟨t, ht, s₂, hs₂₃.subset, hs₂_c, hs₂_not_A,
          s₁, hs₁₂.subset, hs₁_L₂, v, hv, ?_⟩))
        rw [hSing_er]
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto

  
  obtain ⟨hFC1_sd, hInj_ι, hCarr_ι, hInj_sOf, hsOf_props, hsOf_sing, hTetSub, hBdry_sd⟩ := hSd_fin

  have hJ7_2 : ∀ τ_sd ∈ K_sd.tets,
      (∃ q ∈ zhTetFinset τ_sd, (sOf q ∩ C'₁).Nonempty) →
      ∃ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
        (q₀ q₁ q₂ q₃ : Fin K_sd.n),
        t ∈ K'.tets ∧
        zhTetFinset τ_sd = {q₀, q₁, q₂, q₃} ∧
        (sOf q₀).card = 1 ∧
        sOf q₀ ⊂ sOf q₁ ∧ sOf q₁ ⊂ sOf q₂ ∧ sOf q₂ ⊂ sOf q₃ ∧
        sOf q₃ = zhTetFinset t := by
    intro τ_sd hτ_sd ⟨q_hit, hq_hit, ⟨u_hit, hu_hit⟩⟩
    obtain ⟨hu_sOf, hu_C1⟩ := Finset.mem_inter.mp hu_hit
    have hs_mem : sOf q_hit ∈ (zhTetFinset τ_sd).image sOf :=
      Finset.mem_image_of_mem sOf hq_hit
    rcases (h4Type ((zhTetFinset τ_sd).image sOf)).mp ⟨τ_sd, hτ_sd, rfl⟩ with
      (⟨t, _, ht_A, hEqS⟩ |
       ⟨t, ht, _, f, hf_sub, hf_c, hf_A, hEqS⟩ |
       ⟨t, ht, f, hf_sub, _, _, e, he_sub, he_c, he_A, hEqS⟩ |
       ⟨t, ht, s₀, s₁, s₂, hs₀_c, hs₀₁, _, hs₁₂, hs₂₃, hEqS⟩)
    · rw [hEqS] at hs_mem
      rcases Finset.mem_image.mp hs_mem with ⟨z, hz_t, hz_eq⟩
      rw [← hz_eq, Finset.mem_singleton] at hu_sOf
      exact False.elim (hDisjC1 u_hit hu_C1 (ht_A (hu_sOf ▸ hz_t)))
    · rw [hEqS] at hs_mem
      have hu_t : u_hit ∈ zhTetFinset t := by
        rcases Finset.mem_insert.mp hs_mem with hEqT | hs_f
        · rw [hEqT] at hu_sOf; exact hu_sOf
        · rcases Finset.mem_image.mp hs_f with ⟨z, hz_f, hz_eq⟩
          rw [← hz_eq, Finset.mem_singleton] at hu_sOf
          exact hf_sub (hu_sOf ▸ hz_f)
      have hMeet : (zhTetFinset t ∩ C'₁).Nonempty :=
        ⟨u_hit, Finset.mem_inter.mpr ⟨hu_t, hu_C1⟩⟩
      obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (show 0 < f.card by omega)
      exact False.elim (hMeetDisj t ht hMeet z₀ (hf_sub hz₀) (hf_A hz₀))
    · rw [hEqS] at hs_mem
      have hu_t : u_hit ∈ zhTetFinset t := by
        rcases Finset.mem_insert.mp hs_mem with hEqT | hs_rest
        · rw [hEqT] at hu_sOf; exact hu_sOf
        · rcases Finset.mem_insert.mp hs_rest with hEqF | hs_e
          · rw [hEqF] at hu_sOf; exact hf_sub hu_sOf
          · rcases Finset.mem_image.mp hs_e with ⟨z, hz_e, hz_eq⟩
            rw [← hz_eq, Finset.mem_singleton] at hu_sOf
            exact hf_sub (he_sub (hu_sOf ▸ hz_e))
      have hMeet : (zhTetFinset t ∩ C'₁).Nonempty :=
        ⟨u_hit, Finset.mem_inter.mpr ⟨hu_t, hu_C1⟩⟩
      obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
      exact False.elim (hMeetDisj t ht hMeet z₀ (hf_sub (he_sub hz₀)) (he_A hz₀))
    · have hMem0 : s₀ ∈ (zhTetFinset τ_sd).image sOf := by rw [hEqS]; simp
      have hMem1 : s₁ ∈ (zhTetFinset τ_sd).image sOf := by rw [hEqS]; simp
      have hMem2 : s₂ ∈ (zhTetFinset τ_sd).image sOf := by rw [hEqS]; simp
      have hMem3 : zhTetFinset t ∈ (zhTetFinset τ_sd).image sOf := by rw [hEqS]; simp
      obtain ⟨q₀, hq₀, h_q₀⟩ := Finset.mem_image.mp hMem0
      obtain ⟨q₁, hq₁, h_q₁⟩ := Finset.mem_image.mp hMem1
      obtain ⟨q₂, hq₂, h_q₂⟩ := Finset.mem_image.mp hMem2
      obtain ⟨q₃, hq₃, h_q₃⟩ := Finset.mem_image.mp hMem3
      refine ⟨t, q₀, q₁, q₂, q₃, ht, ?_, h_q₀.symm ▸ hs₀_c,
        by rwa [h_q₀, h_q₁], by rwa [h_q₁, h_q₂], by rwa [h_q₂, h_q₃], h_q₃⟩
      ext q
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hq
        have hsq : sOf q ∈ ({s₀, s₁, s₂, zhTetFinset t} : Finset (Finset (Fin K'.n))) :=
          hEqS ▸ Finset.mem_image_of_mem sOf hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsq
        rcases hsq with h0 | h1 | h2 | h3
        · exact Or.inl (hInj_sOf (h0.trans h_q₀.symm))
        · exact Or.inr (Or.inl (hInj_sOf (h1.trans h_q₁.symm)))
        · exact Or.inr (Or.inr (Or.inl (hInj_sOf (h2.trans h_q₂.symm))))
        · exact Or.inr (Or.inr (Or.inr (hInj_sOf (h3.trans h_q₃.symm))))
      · rintro (rfl | rfl | rfl | rfl)
        · exact hq₀
        · exact hq₁
        · exact hq₂
        · exact hq₃

  have hJ8 : ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₁).Nonempty →
      ∀ s₀ s₁ s₂ : Finset (Fin K'.n),
        s₀.card = 1 → s₀ ⊂ s₁ → s₁ ⊂ s₂ → s₂ ⊂ zhTetFinset t →
        ∃ τ_sd ∈ K_sd.tets,
          (zhTetFinset τ_sd).image sOf = {s₀, s₁, s₂, zhTetFinset t} := by
    intro t ht hMeet s₀ s₁ s₂ hs₀_c hs₀₁ hs₁₂ hs₂₃
    obtain ⟨z, hz₀⟩ := Finset.card_pos.mp (show 0 < s₀.card by omega)
    have hz₁ : z ∈ s₁ := hs₀₁.subset hz₀
    have hzT : z ∈ zhTetFinset t := hs₂₃.subset (hs₁₂.subset hz₁)
    have hs₁_not_A : ¬ (s₁ ⊆ A_fix) :=
      fun hA => hMeetDisj t ht hMeet z hzT (hA hz₁)
    exact (h4Type {s₀, s₁, s₂, zhTetFinset t}).mpr
      (Or.inr (Or.inr (Or.inr ⟨t, ht, s₀, s₁, s₂, hs₀_c, hs₀₁, hs₁_not_A, hs₁₂, hs₂₃, rfl⟩)))

  let T_cut_carr : Set (Fin K_sd.n → ℝ) :=
    {w | ∃ τ_sd ∈ K_sd.tets,
      (∀ q ∈ zhTetFinset τ_sd, ¬ (sOf q ⊆ C'₁)) ∧
      w ∈ zhSimplexCarrier K_sd.n (zhTetFinset τ_sd)}

  have hSimpPair : ∀ {x y : Fin K'.n}, x ≠ y →
      simpBarycenter K'.n ({x, y} : Finset (Fin K'.n)) =
        (1 / 2 : ℝ) • Pi.single x (1 : ℝ) + (1 / 2 : ℝ) • Pi.single y (1 : ℝ) := by
    intro x y hxy
    ext k
    have hLhs : simpBarycenter K'.n ({x, y} : Finset (Fin K'.n)) k =
        if k ∈ ({x, y} : Finset (Fin K'.n)) then
          (1 : ℝ) / (({x, y} : Finset (Fin K'.n)).card : ℝ)
        else 0 := rfl
    rw [hLhs, Finset.card_pair hxy]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.cast_ofNat,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hkx : k = x <;> by_cases hky : k = y
    · exfalso; exact hxy (hkx.symm.trans hky)
    · subst hkx; simp [hxy]
    · subst hky; simp [hxy.symm]
    · simp [hkx, hky]

  have hSegInCut : ∀ (S : Finset (Finset (Fin K'.n))),
      (∃ τ_sd ∈ K_sd.tets, (zhTetFinset τ_sd).image sOf = S) →
      (∀ s ∈ S, ¬ (s ⊆ C'₁)) →
      ∀ (s_a s_b : Finset (Fin K'.n)), s_a ∈ S → s_b ∈ S →
        segment ℝ (simpBarycenter K'.n s_a) (simpBarycenter K'.n s_b) ⊆
          ι_sd '' T_cut_carr := by
    intro S ⟨τ_sd, hτ_sd, hImg⟩ hNoSubC s_a s_b hs_a hs_b
    have hs_a_img : s_a ∈ (zhTetFinset τ_sd).image sOf := hImg.symm ▸ hs_a
    have hs_b_img : s_b ∈ (zhTetFinset τ_sd).image sOf := hImg.symm ▸ hs_b
    obtain ⟨p_a, hp_a, h_pa⟩ := Finset.mem_image.mp hs_a_img
    obtain ⟨p_b, hp_b, h_pb⟩ := Finset.mem_image.mp hs_b_img
    have hCut_τ : ∀ q ∈ zhTetFinset τ_sd, ¬ (sOf q ⊆ C'₁) :=
      fun q hq => hNoSubC (sOf q) (hImg ▸ Finset.mem_image_of_mem sOf hq)
    rw [segment_subset_iff ℝ]
    intro a b ha hb hab
    let e_a : Fin K_sd.n → ℝ := Pi.single p_a (1 : ℝ)
    let e_b : Fin K_sd.n → ℝ := Pi.single p_b (1 : ℝ)
    let w : Fin K_sd.n → ℝ := a • e_a + b • e_b
    have hSingleSum : ∀ p : Fin K_sd.n,
        (∑ i : Fin K_sd.n, (Pi.single p (1 : ℝ) : Fin K_sd.n → ℝ) i) = 1 := by
      intro p
      rw [Finset.sum_eq_single p]
      · simp
      · intro i _ hne; simp [Pi.single_apply, hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ p))
    have hw_simp : w ∈ zhSimplexCarrier K_sd.n (zhTetFinset τ_sd) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [w, e_a, e_b]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hpa_nn : 0 ≤ (Pi.single p_a (1 : ℝ) : Fin K_sd.n → ℝ) i := by
          by_cases h : i = p_a <;> simp [Pi.single_apply, h]
        have hpb_nn : 0 ≤ (Pi.single p_b (1 : ℝ) : Fin K_sd.n → ℝ) i := by
          by_cases h : i = p_b <;> simp [Pi.single_apply, h]
        exact add_nonneg (mul_nonneg ha hpa_nn) (mul_nonneg hb hpb_nn)
      · dsimp only [w, e_a, e_b]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hSingleSum p_a, hSingleSum p_b]
        linarith
      · intro i hi_not
        dsimp only [w, e_a, e_b]
        have hia : i ≠ p_a := fun h => hi_not (h ▸ hp_a)
        have hib : i ≠ p_b := fun h => hi_not (h ▸ hp_b)
        simp [Pi.single_apply, hia, hib]
    refine ⟨w, ⟨τ_sd, hτ_sd, hCut_τ, hw_simp⟩, ?_⟩
    dsimp only [w, e_a, e_b]
    rw [map_add, map_smul, map_smul, (hsOf_props p_a).2.2, (hsOf_props p_b).2.2, h_pa, h_pb]

  have hMidSplit : ∀ (p_x p_y : Fin K'.n → ℝ) (U : Set (Fin K'.n → ℝ)),
      segment ℝ p_x ((1 / 2 : ℝ) • p_x + (1 / 2 : ℝ) • p_y) ⊆ U →
      segment ℝ ((1 / 2 : ℝ) • p_x + (1 / 2 : ℝ) • p_y) p_y ⊆ U →
      segment ℝ p_x p_y ⊆ U := by
    intro p_x p_y U h1 h2
    rw [segment_subset_iff ℝ]
    intro a b ha hb hab
    have ha_eq : a = 1 - b := by linarith
    by_cases hb_half : b ≤ 1 / 2
    · have hmem := (segment_subset_iff ℝ).mp h1
        (1 - 2 * b) (2 * b) (by linarith) (by linarith) (by ring)
      have hEqVec :
          (1 - 2 * b) • p_x + (2 * b) • ((1 / 2 : ℝ) • p_x + (1 / 2 : ℝ) • p_y) =
            a • p_x + b • p_y := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha_eq]
        ring
      rwa [hEqVec] at hmem
    · have hmem := (segment_subset_iff ℝ).mp h2
        (2 - 2 * b) (2 * b - 1) (by linarith) (by linarith) (by ring)
      have hEqVec :
          (2 - 2 * b) • ((1 / 2 : ℝ) • p_x + (1 / 2 : ℝ) • p_y) + (2 * b - 1) • p_y =
            a • p_x + b • p_y := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha_eq]
        ring
      rwa [hEqVec] at hmem

  have hTypeDFlag : ∀ t ∈ K'.tets, ∀ a₀ b₀ : Fin K'.n,
      a₀ ∈ zhTetFinset t → b₀ ∈ zhTetFinset t → a₀ ≠ b₀ →
      a₀ ∉ C'₁ → ¬ (({a₀, b₀} : Finset (Fin K'.n)) ⊆ A_fix) →
      segment ℝ (simpBarycenter K'.n {a₀}) (simpBarycenter K'.n {a₀, b₀}) ⊆
        ι_sd '' T_cut_carr ∧
      segment ℝ (simpBarycenter K'.n {a₀}) (simpBarycenter K'.n {a₀}) ⊆
        ι_sd '' T_cut_carr := by
    intro t ht a₀ b₀ ha₀_t hb₀_t hab ha₀_not_C hab_not_A
    let e : Finset (Fin K'.n) := {a₀, b₀}
    have he_sub : e ⊆ zhTetFinset t := by
      intro z hz
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have he_c : e.card = 2 := Finset.card_pair hab
    have hDiffPos : 0 < (zhTetFinset t \ e).card := by
      rw [Finset.card_sdiff_of_subset he_sub, hCard4_K' t ht, he_c]
      omega
    obtain ⟨w₃, hw₃_mem⟩ := Finset.card_pos.mp hDiffPos
    obtain ⟨hw₃_t, hw₃_not_e⟩ := Finset.mem_sdiff.mp hw₃_mem
    let f : Finset (Fin K'.n) := insert w₃ e
    have hf_sub : f ⊆ zhTetFinset t := Finset.insert_subset_iff.mpr ⟨hw₃_t, he_sub⟩
    have hf_c : f.card = 3 := by
      dsimp only [f]
      rw [Finset.card_insert_of_notMem hw₃_not_e, he_c]
    have hss01 : ({a₀} : Finset (Fin K'.n)) ⊂ e :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr (by simp [e]), fun hEq => by
          have h1 := congrArg Finset.card hEq
          rw [Finset.card_singleton, he_c] at h1
          omega⟩
    have hss12 : e ⊂ f :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert w₃ e, fun hEq => by
        have h1 := congrArg Finset.card hEq; omega⟩
    have hss23 : f ⊂ zhTetFinset t :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hf_sub, fun hEq => by
        have h1 := congrArg Finset.card hEq
        rw [hf_c, hCard4_K' t ht] at h1
        omega⟩
    let S : Finset (Finset (Fin K'.n)) := {{a₀}, e, f, zhTetFinset t}
    have hExS : ∃ τ_sd ∈ K_sd.tets, (zhTetFinset τ_sd).image sOf = S :=
      (h4Type S).mpr (Or.inr (Or.inr (Or.inr
        ⟨t, ht, {a₀}, e, f, Finset.card_singleton a₀, hss01, hab_not_A, hss12, hss23, rfl⟩)))
    have hNoSubS : ∀ s ∈ S, ¬ (s ⊆ C'₁) := by
      intro s hs hSubC
      apply ha₀_not_C
      apply hSubC
      dsimp only [S] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact Finset.mem_singleton_self a₀
      · dsimp only [e]; simp
      · exact Finset.mem_insert_of_mem (by dsimp only [e]; simp)
      · exact ha₀_t
    exact ⟨hSegInCut S hExS hNoSubS {a₀} e (by dsimp only [S]; simp) (by dsimp only [S]; simp),
      hSegInCut S hExS hNoSubS {a₀} {a₀} (by dsimp only [S]; simp) (by dsimp only [S]; simp)⟩

  have hJ10 : ∀ t ∈ K'.tets, ∀ x ∈ zhTetFinset t \ C'₁, ∀ y ∈ zhTetFinset t \ C'₁,
      segment ℝ (Pi.single x (1 : ℝ)) (Pi.single y (1 : ℝ)) ⊆ ι_sd '' T_cut_carr := by
    intro t ht x hx_diff y hy_diff
    obtain ⟨hxT, hxC⟩ := Finset.mem_sdiff.mp hx_diff
    obtain ⟨hyT, hyC⟩ := Finset.mem_sdiff.mp hy_diff
    rw [← hSimpSingle x, ← hSimpSingle y]
    by_cases hT_A : zhTetFinset t ⊆ A_fix
    · have hExA : ∃ τ_sd ∈ K_sd.tets,
          (zhTetFinset τ_sd).image sOf = singImg (zhTetFinset t) :=
        (h4Type _).mpr (Or.inl ⟨t, ht, hT_A, rfl⟩)
      have hNoSubA : ∀ s ∈ singImg (zhTetFinset t), ¬ (s ⊆ C'₁) := by
        intro s hs hSubC
        rcases Finset.mem_image.mp hs with ⟨z, hzT, rfl⟩
        exact hDisjC1 z (hSubC (Finset.mem_singleton_self z)) (hT_A hzT)
      exact hSegInCut (singImg (zhTetFinset t)) hExA hNoSubA {x} {y}
        (hMemSing hxT) (hMemSing hyT)
    · by_cases hxy : x = y
      · subst hxy
        obtain ⟨u₀, hu₀T, hu₀A⟩ := Finset.not_subset.mp hT_A
        by_cases hu₀x : u₀ = x
        · rw [hu₀x] at hu₀A
          have hErPos : 0 < ((zhTetFinset t).erase x).card := by
            rw [Finset.card_erase_of_mem hxT, hCard4_K' t ht]
            omega
          obtain ⟨z, hz_er⟩ := Finset.card_pos.mp hErPos
          obtain ⟨hzx, hzT⟩ := Finset.mem_erase.mp hz_er
          exact (hTypeDFlag t ht x z hxT hzT (Ne.symm hzx) hxC
            (fun h => hu₀A (h (by simp)))).2
        · exact (hTypeDFlag t ht x u₀ hxT hu₀T (Ne.symm hu₀x) hxC
            (fun h => hu₀A (h (by simp)))).2
      · by_cases hxy_A : ({x, y} : Finset (Fin K'.n)) ⊆ A_fix
        · have hxy_sub_T : ({x, y} : Finset (Fin K'.n)) ⊆ zhTetFinset t := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hxy_c : ({x, y} : Finset (Fin K'.n)).card = 2 := Finset.card_pair hxy
          have hDiffPos : 0 < (zhTetFinset t \ {x, y}).card := by
            rw [Finset.card_sdiff_of_subset hxy_sub_T, hCard4_K' t ht, hxy_c]
            omega
          obtain ⟨w₃, hw₃_mem⟩ := Finset.card_pos.mp hDiffPos
          obtain ⟨hw₃T, hw₃_not⟩ := Finset.mem_sdiff.mp hw₃_mem
          let f : Finset (Fin K'.n) := insert w₃ {x, y}
          have hf_sub : f ⊆ zhTetFinset t := Finset.insert_subset_iff.mpr ⟨hw₃T, hxy_sub_T⟩
          have hf_c : f.card = 3 := by
            dsimp only [f]
            rw [Finset.card_insert_of_notMem hw₃_not, hxy_c]
          by_cases hf_A : f ⊆ A_fix
          · let S : Finset (Finset (Fin K'.n)) := insert (zhTetFinset t) (singImg f)
            have hExB : ∃ τ_sd ∈ K_sd.tets, (zhTetFinset τ_sd).image sOf = S :=
              (h4Type S).mpr (Or.inr (Or.inl ⟨t, ht, hT_A, f, hf_sub, hf_c, hf_A, rfl⟩))
            have hNoSubB : ∀ s ∈ S, ¬ (s ⊆ C'₁) := by
              intro s hs hSubC
              rcases Finset.mem_insert.mp hs with rfl | hs_f
              · exact hxC (hSubC hxT)
              · rcases Finset.mem_image.mp hs_f with ⟨z, hzf, rfl⟩
                exact hDisjC1 z (hSubC (Finset.mem_singleton_self z)) (hf_A hzf)
            exact hSegInCut S hExB hNoSubB {x} {y}
              (Finset.mem_insert_of_mem (hMemSing (by dsimp only [f]; simp)))
              (Finset.mem_insert_of_mem (hMemSing (by dsimp only [f]; simp)))
          · let S : Finset (Finset (Fin K'.n)) :=
              insert (zhTetFinset t) (insert f (singImg {x, y}))
            have hExC : ∃ τ_sd ∈ K_sd.tets, (zhTetFinset τ_sd).image sOf = S :=
              (h4Type S).mpr (Or.inr (Or.inr (Or.inl
                ⟨t, ht, f, hf_sub, hf_c, hf_A, {x, y},
                  Finset.subset_insert _ _, hxy_c, hxy_A, rfl⟩)))
            have hNoSubC : ∀ s ∈ S, ¬ (s ⊆ C'₁) := by
              intro s hs hSubC
              rcases Finset.mem_insert.mp hs with rfl | hs_rest
              · exact hxC (hSubC hxT)
              · rcases Finset.mem_insert.mp hs_rest with rfl | hs_xy
                · exact hxC (hSubC (by dsimp only [f]; simp))
                · rcases Finset.mem_image.mp hs_xy with ⟨z, hzxy, rfl⟩
                  exact hDisjC1 z (hSubC (Finset.mem_singleton_self z)) (hxy_A hzxy)
            exact hSegInCut S hExC hNoSubC {x} {y}
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hMemSing (by simp))))
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hMemSing (by simp))))
        · have hHalf1 :
              segment ℝ (simpBarycenter K'.n {x}) (simpBarycenter K'.n {x, y}) ⊆
                ι_sd '' T_cut_carr :=
            (hTypeDFlag t ht x y hxT hyT hxy hxC hxy_A).1
          have hyx_not_A : ¬ (({y, x} : Finset (Fin K'.n)) ⊆ A_fix) := by
            rwa [Finset.pair_comm y x]
          have hHalf2 :
              segment ℝ (simpBarycenter K'.n {x, y}) (simpBarycenter K'.n {y}) ⊆
                ι_sd '' T_cut_carr := by
            rw [segment_symm ℝ, Finset.pair_comm x y]
            exact (hTypeDFlag t ht y x hyT hxT (Ne.symm hxy) hyC hyx_not_A).1
          rw [hSimpPair hxy, ← hSimpSingle x, ← hSimpSingle y] at hHalf1 hHalf2
          exact hMidSplit (simpBarycenter K'.n {x}) (simpBarycenter K'.n {y})
            (ι_sd '' T_cut_carr) hHalf1 hHalf2

  have hJ11 : ∀ t ∈ K'.tets, ∀ u ∈ C'₁, ∀ w ∈ zhTetFinset t \ C'₁,
      ({u, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t →
      segment ℝ (Pi.single w (1 : ℝ)) (simpBarycenter K'.n {u, w}) ⊆
        ι_sd '' T_cut_carr := by
    intro t ht u huC w hw_diff huw_sub
    obtain ⟨hwT, hwC⟩ := Finset.mem_sdiff.mp hw_diff
    have huT : u ∈ zhTetFinset t := huw_sub (by simp)
    have hwu : w ≠ u := fun hEq => hwC (hEq ▸ huC)
    have hwu_not_A : ¬ (({w, u} : Finset (Fin K'.n)) ⊆ A_fix) :=
      fun h => hDisjC1 u huC (h (by simp))
    rw [← hSimpSingle w, Finset.pair_comm u w]
    exact (hTypeDFlag t ht w u hwT huT hwu hwC hwu_not_A).1

  exact ⟨K_sd, ι_sd, sOf,
    hFC1_sd, hInj_ι, hCarr_ι, hInj_sOf, hsOf_props, hsOf_sing,
    (fun τ_sd hτ_sd => ⟨hTetSub τ_sd hτ_sd, hJ7_2 τ_sd hτ_sd⟩),
    hJ8, hBdry_sd, hJ10, hJ11⟩


theorem fc1tp_local_sd_rel_subdiv : ∀ (K' : ZHCombMan3) (C'₁ : Finset (Fin K'.n)),
      IsFC1CombMan3 K' →
      (∀ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ C'₁)) →
      (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₁).Nonempty →
        ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin K'.n), K'.isBdryFace f → v ∉ f) →
      ∃ (K_sd : ZHCombMan3)
        (ι_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
        (sOf : Fin K_sd.n → Finset (Fin K'.n)),
        IsFC1TPSdRelSpec K' C'₁ K_sd ι_sd sOf :=
by
  obtain ⟨hRelabel, hSusp⟩ := fc1imb_surf2_relabel_and_cycle_susp
  let SdState := fun (K' M : ZHCombMan3)
      (ι : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
      (sOf : Fin M.n → Finset (Fin K'.n)) =>
    IsFC1CombMan3 M ∧
    Set.InjOn ι M.carrier ∧
    ι '' M.carrier = K'.carrier ∧
    Function.Injective sOf ∧
    (∀ q : Fin M.n,
      (sOf q).Nonempty ∧
      (∃ t ∈ K'.tets, sOf q ⊆ zhTetFinset t) ∧
      ι (Pi.single q (1 : ℝ)) = simpBarycenter K'.n (sOf q)) ∧
    (∀ z : Fin K'.n, ∃ q : Fin M.n, sOf q = ({z} : Finset (Fin K'.n))) ∧
    (∀ τ ∈ M.tets, ∃ t ∈ K'.tets, ∀ q ∈ zhTetFinset τ, sOf q ⊆ zhTetFinset t) ∧
    (∀ F : Finset (Fin M.n),
      M.isBdryFace F ↔
        ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧
          F.image sOf = f.image (fun z => ({z} : Finset (Fin K'.n))))
  have hMapTetFinset : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
      (τ : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 g τ) = (zhTetFinset τ).image g := by
    intro m₁ m₂ g τ
    simp only [zhTetFinset, fc1iMapTet4, Finset.image_insert, Finset.image_singleton]
  have hInj_rep : ∀ {n : ℕ} (target : Fin n), Function.Injective (fc1iRepVert target) := by
    intro n target x y hEq
    unfold fc1iRepVert at hEq
    split_ifs at hEq with hx hy hy
    · rw [hx, hy]
    · exact absurd hEq.symm (Fin.castSucc_ne_last y)
    · exact absurd hEq (Fin.castSucc_ne_last x)
    · exact Fin.castSucc_inj.mp hEq
  have hEdgeStep : ∀ (K₀ M : ZHCombMan3)
      (ι : (Fin M.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ))
      (sOf : Fin M.n → Finset (Fin K₀.n))
      (e : Finset (Fin K₀.n)),
      SdState K₀ M ι sOf →
      e.card = 2 →
      (∀ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b → ¬ (e ⊆ f_b)) →
      e ∉ Set.range sOf →
      (∃ τ₀ ∈ M.tets,
        e.image (fun z => ({z} : Finset (Fin K₀.n))) ⊆ (zhTetFinset τ₀).image sOf) →
      ∃ (M' : ZHCombMan3)
        (ι' : (Fin M'.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ))
        (sOf' : Fin M'.n → Finset (Fin K₀.n)),
        SdState K₀ M' ι' sOf' ∧
        Set.range sOf' = insert e (Set.range sOf) ∧
        (∀ S : Finset (Finset (Fin K₀.n)),
          (∃ τ' ∈ M'.tets, (zhTetFinset τ').image sOf' = S) ↔
            ((¬ (e.image (fun z => ({z} : Finset (Fin K₀.n))) ⊆ S) ∧
              ∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S) ∨
             (∃ S₀ : Finset (Finset (Fin K₀.n)),
              (∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S₀) ∧
              e.image (fun z => ({z} : Finset (Fin K₀.n))) ⊆ S₀ ∧
              ∃ v ∈ e, S = insert e (S₀.erase ({v} : Finset (Fin K₀.n)))))) := by
    intro K₀ M ι sOf e hState he_card he_noBdry he_notRange hτ₀_ex
    obtain ⟨hFC1, hInj_ι, hCarr_ι, hInj_sOf, hsOf_props, hsOf_sing, hTetSub, hBdryState⟩ := hState
    obtain ⟨x₀, x₁, hx₀₁, he_eq⟩ := Finset.card_eq_two.mp he_card
    obtain ⟨τ₀, hτ₀_mem, hτ₀_sub⟩ := hτ₀_ex
    have hx₀_img : ({x₀} : Finset (Fin K₀.n)) ∈ (zhTetFinset τ₀).image sOf :=
      hτ₀_sub (Finset.mem_image_of_mem _ (by simp [he_eq]))
    have hx₁_img : ({x₁} : Finset (Fin K₀.n)) ∈ (zhTetFinset τ₀).image sOf :=
      hτ₀_sub (Finset.mem_image_of_mem _ (by simp [he_eq]))
    obtain ⟨a, ha_τ₀, ha_sOf⟩ := Finset.mem_image.mp hx₀_img
    obtain ⟨b, hb_τ₀, hb_sOf⟩ := Finset.mem_image.mp hx₁_img
    have hab : a ≠ b := by
      intro hEq
      apply hx₀₁
      apply Finset.singleton_injective
      rw [← ha_sOf, ← hb_sOf, hEq]
    have hEdge_M : ∃ t ∈ M.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t :=
      ⟨τ₀, hτ₀_mem, ha_τ₀, hb_τ₀⟩
    obtain ⟨t_e, ht_e, hSub_te⟩ := hTetSub τ₀ hτ₀_mem
    have he_sub_te : e ⊆ zhTetFinset t_e := by
      intro z hz
      rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hSub_te a ha_τ₀ (by simp [ha_sOf])
      · exact hSub_te b hb_τ₀ (by simp [hb_sOf])
    have hNotBdry_M : ∀ F : Finset (Fin M.n), M.isBdryFace F → ¬ (a ∈ F ∧ b ∈ F) := by
      intro F hF ⟨haF, hbF⟩
      obtain ⟨f_b, hf_b, hImgEq⟩ := (hBdryState F).mp hF
      apply he_noBdry f_b hf_b
      intro z hz
      rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · have hmem : ({z} : Finset (Fin K₀.n)) ∈ f_b.image (fun w => ({w} : Finset (Fin K₀.n))) := by
          rw [← hImgEq, ← ha_sOf]
          exact Finset.mem_image_of_mem sOf haF
        rcases Finset.mem_image.mp hmem with ⟨w, hw, hw_eq⟩
        exact Finset.singleton_injective hw_eq ▸ hw
      · have hmem : ({z} : Finset (Fin K₀.n)) ∈ f_b.image (fun w => ({w} : Finset (Fin K₀.n))) := by
          rw [← hImgEq, ← hb_sOf]
          exact Finset.mem_image_of_mem sOf hbF
        rcases Finset.mem_image.mp hmem with ⟨w, hw, hw_eq⟩
        exact Finset.singleton_injective hw_eq ▸ hw
    set M' : ZHCombMan3 := fc1iMidBisect M a b
    let ι' : (Fin (M.n + 1) → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ) := fc1iMidIncl ι a b
    let sOf' : Fin (M.n + 1) → Finset (Fin K₀.n) := Fin.lastCases e sOf
    obtain ⟨hC1, hC2, hC3, hC4, hC5, hC6, hBdryIff⟩ :=
      fc1imb_facets_bdry_and_orient M a b hFC1 hab hEdge_M hNotBdry_M
    obtain ⟨hMid, hLkA, hLkB, hLkOther, hBdryV⟩ :=
      fc1imb_link_lists_and_bdry_star M a b hFC1 hab hEdge_M hNotBdry_M hBdryIff
    let isSph : ∀ (k : ℕ), List (Finset (Fin k)) → Prop := fun k T =>
      IsClosedCombSurf2 k T ∧
      IsSimpleGraphConn (surf2Verts k T) T ∧
      ((surf2Verts k T).card : ℤ) - ((surf2Edges k T).card : ℤ) + (T.length : ℤ) = 2
    let lkM : Fin M.n → List (Finset (Fin M.n)) := fun v =>
      (M.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map (fun t => zhTetFinset t \ {v})
    let lkM' : Fin M'.n → List (Finset (Fin M'.n)) := fun v' =>
      (M'.tets.filter (fun t' => decide (v' ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {v'})
    have hC7 : ∀ v' : Fin M'.n,
        ((∀ f' : Finset (Fin M'.n), M'.isBdryFace f' → v' ∉ f') →
          IsClosedCombSurf2 M'.n (lkM' v') ∧
          IsSimpleGraphConn (surf2Verts M'.n (lkM' v')) (lkM' v') ∧
          ((surf2Verts M'.n (lkM' v')).card : ℤ) - ((surf2Edges M'.n (lkM' v')).card : ℤ) +
            ((lkM' v').length : ℤ) = 2) ∧
        ((∃ f' : Finset (Fin M'.n), M'.isBdryFace f' ∧ v' ∈ f') →
          IsCombDisk2 M'.n (lkM' v') ∧
          (∀ e' : Finset (Fin M'.n),
            e' ∈ surf2BdryEdges M'.n (lkM' v') ↔
              (e'.card = 2 ∧ v' ∉ e' ∧ M'.isBdryFace (insert v' e'))) ∧
          M'.closedStar v' ∩ M'.bdryCarrier =
            {w' : Fin M'.n → ℝ | ∃ f' : Finset (Fin M'.n),
              M'.isBdryFace f' ∧ v' ∈ f' ∧ w' ∈ zhSimplexCarrier M'.n f'}) := by
      intro v'
      refine Fin.lastCases ?_ (fun v => ?_) v'
      · have hNotMemLast : ∀ f' : Finset (Fin M'.n), M'.isBdryFace f' → Fin.last M.n ∉ f' := by
          intro f' hf' hmem
          rcases (hBdryIff f').mp hf' with ⟨f, _, rfl⟩
          rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
          exact Fin.castSucc_ne_last x hx
        constructor
        · intro _
          rcases hMid with ⟨hCab_ne, hCab_nd, hCab_card, hCab_conn, hCab_deg2, hLkLast_eq⟩
          have hab' : (Fin.castSucc a : Fin (M.n + 1)) ≠ Fin.castSucc b :=
            fun hEq => hab (Fin.castSucc_inj.mp hEq)
          have hEqLast : (lkM' (Fin.last M.n) : List (Finset (Fin (M.n + 1)))) =
              ((M.tets.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))).map
                (fun t => (zhTetFinset t \ {a, b}).image Fin.castSucc)).flatMap
                (fun s => [insert (Fin.castSucc a) s, insert (Fin.castSucc b) s]) := hLkLast_eq
          have hSphRhs : isSph (M.n + 1)
              (((M.tets.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))).map
                (fun t => (zhTetFinset t \ {a, b}).image Fin.castSucc)).flatMap
                (fun s => [insert (Fin.castSucc a) s, insert (Fin.castSucc b) s])) :=
            hSusp (M.n + 1) (Fin.castSucc a) (Fin.castSucc b) _
              hab' hCab_ne hCab_nd hCab_card hCab_conn hCab_deg2
          exact Eq.mpr (congrArg (isSph (M.n + 1)) hEqLast) hSphRhs
        · rintro ⟨f', hf', hmem⟩
          exact absurd hmem (hNotMemLast f' hf')
      · have hC7_M := hFC1.2.2.2.2.2.2 v
        have hLiftEq : ∀ (L : List (Finset (Fin (M.n + 1)))),
            (lkM' (Fin.castSucc v) : List (Finset (Fin (M.n + 1)))) = L →
            ((isSph M.n (lkM v) → isSph (M.n + 1) L) ∧
              (IsCombDisk2 M.n (lkM v) →
                IsCombDisk2 (M.n + 1) L ∧
                ∀ e' : Finset (Fin (M.n + 1)),
                  e' ∈ surf2BdryEdges (M.n + 1) L ↔
                    ∃ e₀ ∈ surf2BdryEdges M.n (lkM v), e' = e₀.image Fin.castSucc)) →
            (isSph M.n (lkM v) →
              isSph (M.n + 1) (lkM' (Fin.castSucc v))) ∧
            (IsCombDisk2 M.n (lkM v) →
              IsCombDisk2 (M.n + 1) (lkM' (Fin.castSucc v)) ∧
              ∀ e' : Finset (Fin (M.n + 1)),
                e' ∈ surf2BdryEdges (M.n + 1) (lkM' (Fin.castSucc v)) ↔
                  ∃ e₀ ∈ surf2BdryEdges M.n (lkM v), e' = e₀.image Fin.castSucc) := by
          intro L hEq hL
          refine ⟨fun hS => Eq.mpr (congrArg (isSph (M.n + 1)) hEq) (hL.1 hS),
            fun hD => ?_⟩
          obtain ⟨hD_L, hBdry_L⟩ := hL.2 hD
          refine ⟨Eq.mpr (congrArg (IsCombDisk2 (M.n + 1)) hEq) hD_L, fun e' => ?_⟩
          have hMemEq := congrArg (fun T => e' ∈ surf2BdryEdges (M.n + 1) T) hEq
          exact ⟨fun hm => (hBdry_L e').mp (Eq.mp hMemEq hm),
            fun hm => Eq.mpr hMemEq ((hBdry_L e').mpr hm)⟩
        have hTrans :
            (isSph M.n (lkM v) →
              isSph (M.n + 1) (lkM' (Fin.castSucc v))) ∧
            (IsCombDisk2 M.n (lkM v) →
              IsCombDisk2 (M.n + 1) (lkM' (Fin.castSucc v)) ∧
              ∀ e' : Finset (Fin (M.n + 1)),
                e' ∈ surf2BdryEdges (M.n + 1) (lkM' (Fin.castSucc v)) ↔
                  ∃ e₀ ∈ surf2BdryEdges M.n (lkM v), e' = e₀.image Fin.castSucc) := by
          by_cases hva : v = a
          · subst hva
            have hRel := hRelabel M.n (M.n + 1) (lkM v) (fc1iRepVert b) (hInj_rep b)
            refine hLiftEq ((lkM v).map (fun f => f.image (fc1iRepVert b))) hLkA.1 ⟨hRel.1, ?_⟩
            intro hD
            obtain ⟨hD', hBdryE⟩ := hRel.2 hD
            refine ⟨hD', fun e' => (hBdryE e').trans ?_⟩
            constructor
            · rintro ⟨e₀, he₀, rfl⟩
              refine ⟨e₀, he₀, Finset.image_congr (fun x hx => ?_)⟩
              have hxb : x ≠ b := fun hEq => hLkA.2 e₀ he₀ (hEq ▸ hx)
              simp [fc1iRepVert, hxb]
            · rintro ⟨e₀, he₀, rfl⟩
              refine ⟨e₀, he₀, Finset.image_congr (fun x hx => ?_)⟩
              have hxb : x ≠ b := fun hEq => hLkA.2 e₀ he₀ (hEq ▸ hx)
              simp [fc1iRepVert, hxb]
          · by_cases hvb : v = b
            · subst hvb
              have hRel := hRelabel M.n (M.n + 1) (lkM v) (fc1iRepVert a) (hInj_rep a)
              refine hLiftEq ((lkM v).map (fun f => f.image (fc1iRepVert a))) hLkB.1 ⟨hRel.1, ?_⟩
              intro hD
              obtain ⟨hD', hBdryE⟩ := hRel.2 hD
              refine ⟨hD', fun e' => (hBdryE e').trans ?_⟩
              constructor
              · rintro ⟨e₀, he₀, rfl⟩
                refine ⟨e₀, he₀, Finset.image_congr (fun x hx => ?_)⟩
                have hxa : x ≠ a := fun hEq => hLkB.2 e₀ he₀ (hEq ▸ hx)
                simp [fc1iRepVert, hxa]
              · rintro ⟨e₀, he₀, rfl⟩
                refine ⟨e₀, he₀, Finset.image_congr (fun x hx => ?_)⟩
                have hxa : x ≠ a := fun hEq => hLkB.2 e₀ he₀ (hEq ▸ hx)
                simp [fc1iRepVert, hxa]
            · rcases hLkOther v hva hvb with hUntouched | ⟨hMult2, hSubdiv⟩
              · exact hLiftEq ((lkM v).map (fun f => f.image Fin.castSucc)) hUntouched
                  (hRelabel M.n (M.n + 1) (lkM v) Fin.castSucc (Fin.castSucc_injective M.n))
              · exact hLiftEq
                  ((lkM v).flatMap (fun f =>
                    if a ∈ f ∧ b ∈ f then
                      [f.image (fc1iRepVert b), f.image (fc1iRepVert a)]
                    else
                      [f.image Fin.castSucc]))
                  hSubdiv
                  (fc1imb_surf2_interior_edge_subdiv M.n (lkM v) a b hab hMult2)
        constructor
        · intro hNoBdry'
          have hNoBdry : ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f := by
            intro f hf hvf
            exact hNoBdry' (f.image Fin.castSucc)
              ((hBdryIff _).mpr ⟨f, hf, rfl⟩) (Finset.mem_image_of_mem _ hvf)
          exact hTrans.1 (hC7_M.1 hNoBdry)
        · intro hExBdry'
          have hExBdry : ∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v ∈ f :=
            (hBdryV v).1.mp hExBdry'
          obtain ⟨hDisk_v, _⟩ := hC7_M.2 hExBdry
          obtain ⟨hDisk_v', hBdryE_iff⟩ := hTrans.2 hDisk_v
          obtain ⟨hBdryFace_iff, hStarEq⟩ := (hBdryV v).2 hExBdry
          exact ⟨hDisk_v', fun e' => (hBdryE_iff e').trans (hBdryFace_iff e'), hStarEq⟩
    have hFC1' : IsFC1CombMan3 M' := ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7⟩

    
    let π₂ : (Fin (M.n + 1) → ℝ) → (Fin M.n → ℝ) := fun w' i =>
      w' (Fin.castSucc i) +
        w' (Fin.last M.n) * ((if i = a then (1 / 2 : ℝ) else 0) + (if i = b then (1 / 2 : ℝ) else 0))
    let σ₂ : (Fin M.n → ℝ) → (Fin (M.n + 1) → ℝ) := fun w =>
      let μ := min (w a) (w b)
      Fin.lastCases (2 * μ) (fun i => w i - ((if i = a then μ else 0) + (if i = b then μ else 0)))
    have hDecompVec : ∀ v : Fin M.n → ℝ, v = ∑ i : Fin M.n, v i • Pi.single i (1 : ℝ) := by
      intro v
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [hne.symm]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ j))
    have hι'_eq : ∀ w' : Fin (M.n + 1) → ℝ, ι' w' = ι (π₂ w') := by
      intro w'
      have hRhs : ι (π₂ w') = ∑ i : Fin M.n, (π₂ w' i) • ι (Pi.single i 1) := by
        conv_lhs => rw [hDecompVec (π₂ w')]
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => map_smul ι (π₂ w' i) (Pi.single i 1))
      rw [hRhs]
      have hTerm : ∀ i : Fin M.n,
          (π₂ w' i) • ι (Pi.single i 1) =
            w' (Fin.castSucc i) • ι (Pi.single i 1) +
            w' (Fin.last M.n) •
              ((if i = a then (1 / 2 : ℝ) else 0) • ι (Pi.single i 1) +
               (if i = b then (1 / 2 : ℝ) else 0) • ι (Pi.single i 1)) := by
        intro i
        dsimp only [π₂]
        rw [add_smul, mul_smul, add_smul]
      simp_rw [hTerm]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_add_distrib]
      have hSumIf : ∀ x : Fin M.n,
          (∑ i : Fin M.n, (if i = x then (1 / 2 : ℝ) else 0) • ι (Pi.single i 1)) =
            (1 / 2 : ℝ) • ι (Pi.single x 1) := by
        intro x
        rw [Finset.sum_eq_single x]
        · simp
        · intro i _ hne; simp [hne]
        · intro h_abs; exact False.elim (h_abs (Finset.mem_univ x))
      rw [hSumIf a, hSumIf b]
      rfl
    have hπ_σ : ∀ w : Fin M.n → ℝ, π₂ (σ₂ w) = w := by
      intro w
      ext i
      dsimp only [π₂, σ₂]
      rw [Fin.lastCases_castSucc, Fin.lastCases_last]
      by_cases hia : i = a <;> by_cases hib : i = b
      · exfalso; exact hab (hia.symm.trans hib)
      · subst hia; simp only [↓reduceIte, hab]; ring
      · subst hib; simp only [↓reduceIte, hab.symm]; ring
      · simp only [hia, hib, ↓reduceIte]; ring
    have hSum_π : ∀ w' : Fin (M.n + 1) → ℝ,
        (∑ i : Fin M.n, π₂ w' i) = ∑ j : Fin (M.n + 1), w' j := by
      intro w'
      rw [Fin.sum_univ_castSucc]
      dsimp only [π₂]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
      have h1 : ∀ x : Fin M.n, (∑ i : Fin M.n, if i = x then (1 / 2 : ℝ) else 0) = 1 / 2 := by
        intro x
        rw [Finset.sum_eq_single x]
        · simp
        · intro i _ hne; simp [hne]
        · intro h_abs; exact False.elim (h_abs (Finset.mem_univ x))
      rw [h1 a, h1 b]
      ring
    let tets' : List (Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)) :=
      M.tets.flatMap (fun t =>
        if a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t then
          [fc1iMapTet4 (fc1iRepVert b) t, fc1iMapTet4 (fc1iRepVert a) t]
        else
          [fc1iMapTet4 Fin.castSucc t])
    have hMemTets' : ∀ τ' : Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1),
        τ' ∈ tets' ↔
          ∃ τ ∈ M.tets, τ' ∈
            (if a ∈ zhTetFinset τ ∧ b ∈ zhTetFinset τ then
              [fc1iMapTet4 (fc1iRepVert b) τ, fc1iMapTet4 (fc1iRepVert a) τ]
            else
              [fc1iMapTet4 Fin.castSucc τ]) :=
      fun _ => List.mem_flatMap
    have hCarrDef : M'.carrier =
        {w' : Fin (M.n + 1) → ℝ | ∃ τ' ∈ tets',
          w' ∈ zhSimplexCarrier (M.n + 1) (zhTetFinset τ')} := rfl
    have hNoBoth : ∀ τ' ∈ tets',
        Fin.castSucc a ∉ zhTetFinset τ' ∨ Fin.castSucc b ∉ zhTetFinset τ' := by
      intro τ' hτ'
      rw [hMemTets'] at hτ'
      rcases hτ' with ⟨τ, _, hτ'_mem⟩
      split_ifs at hτ'_mem with hab_τ
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ'_mem
        rcases hτ'_mem with rfl | rfl
        · right
          rw [hMapTetFinset]
          rintro hmem
          rcases Finset.mem_image.mp hmem with ⟨q, _, hq_eq⟩
          unfold fc1iRepVert at hq_eq
          split_ifs at hq_eq with hqb
          · exact Fin.castSucc_ne_last b hq_eq.symm
          · exact hqb (Fin.castSucc_inj.mp hq_eq)
        · left
          rw [hMapTetFinset]
          rintro hmem
          rcases Finset.mem_image.mp hmem with ⟨q, _, hq_eq⟩
          unfold fc1iRepVert at hq_eq
          split_ifs at hq_eq with hqa
          · exact Fin.castSucc_ne_last a hq_eq.symm
          · exact hqa (Fin.castSucc_inj.mp hq_eq)
      · simp only [List.mem_singleton] at hτ'_mem
        subst hτ'_mem
        rw [hMapTetFinset]
        rcases not_and_or.mp hab_τ with hna | hnb
        · left
          exact fun hm => hna ((Fin.castSucc_injective M.n).mem_finset_image.mp hm)
        · right
          exact fun hm => hnb ((Fin.castSucc_injective M.n).mem_finset_image.mp hm)
    have hσ_π : ∀ w' ∈ M'.carrier, σ₂ (π₂ w') = w' := by
      intro w' hw'
      rw [hCarrDef] at hw'
      rcases hw' with ⟨τ', hτ', hw'_nn, _, hw'_supp⟩
      have hπ_a : π₂ w' a = w' (Fin.castSucc a) + (1 / 2 : ℝ) * w' (Fin.last M.n) := by
        dsimp only [π₂]
        simp only [↓reduceIte, hab, add_zero]
        ring
      have hπ_b : π₂ w' b = w' (Fin.castSucc b) + (1 / 2 : ℝ) * w' (Fin.last M.n) := by
        dsimp only [π₂]
        simp only [↓reduceIte, hab.symm, zero_add]
        ring
      have hMinEq : min (π₂ w' a) (π₂ w' b) = (1 / 2 : ℝ) * w' (Fin.last M.n) := by
        rw [hπ_a, hπ_b]
        rcases hNoBoth τ' hτ' with hna | hnb
        · rw [hw'_supp _ hna, zero_add]
          exact min_eq_left (by linarith [hw'_nn (Fin.castSucc b)])
        · rw [hw'_supp _ hnb, zero_add]
          exact min_eq_right (by linarith [hw'_nn (Fin.castSucc a)])
      ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · dsimp only [σ₂]
        rw [Fin.lastCases_last, hMinEq]
        ring
      · dsimp only [σ₂]
        rw [Fin.lastCases_castSucc, hMinEq]
        dsimp only [π₂]
        by_cases hia : i = a <;> by_cases hib : i = b
        · exfalso; exact hab (hia.symm.trans hib)
        · subst hia; simp only [↓reduceIte, hab]; ring
        · subst hib; simp only [↓reduceIte, hab.symm]; ring
        · simp only [hia, hib, ↓reduceIte]; ring
    have hMaps_π : Set.MapsTo π₂ M'.carrier M.carrier := by
      intro w' hw'
      rw [hCarrDef] at hw'
      rcases hw' with ⟨τ', hτ', hw'_nn, hw'_sum, hw'_supp⟩
      rw [hMemTets'] at hτ'
      rcases hτ' with ⟨τ, hτ, hτ'_mem⟩
      refine ⟨τ, hτ, ?_, ?_, ?_⟩
      · intro i
        dsimp only [π₂]
        have h1 : 0 ≤ w' (Fin.castSucc i) := hw'_nn _
        have h2 : 0 ≤ w' (Fin.last M.n) := hw'_nn _
        have h3 : 0 ≤ (if i = a then (1 / 2 : ℝ) else 0) + (if i = b then (1 / 2 : ℝ) else 0) :=
          add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
        exact add_nonneg h1 (mul_nonneg h2 h3)
      · rw [hSum_π w']
        exact hw'_sum
      · intro i hi_not
        dsimp only [π₂]
        split_ifs at hτ'_mem with hab_τ
        · have hia : i ≠ a := fun h => hi_not (h ▸ hab_τ.1)
          have hib : i ≠ b := fun h => hi_not (h ▸ hab_τ.2)
          have hcs_not : Fin.castSucc i ∉ zhTetFinset τ' := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ'_mem
            rcases hτ'_mem with rfl | rfl <;> rw [hMapTetFinset] <;> rintro hm <;>
              rcases Finset.mem_image.mp hm with ⟨q, hq, hq_eq⟩ <;>
              unfold fc1iRepVert at hq_eq <;> split_ifs at hq_eq
            · exact Fin.castSucc_ne_last i hq_eq.symm
            · exact hi_not (Fin.castSucc_inj.mp hq_eq ▸ hq)
            · exact Fin.castSucc_ne_last i hq_eq.symm
            · exact hi_not (Fin.castSucc_inj.mp hq_eq ▸ hq)
          simp only [hw'_supp _ hcs_not, hia, hib, ↓reduceIte, add_zero, mul_zero]
        · simp only [List.mem_singleton] at hτ'_mem
          subst hτ'_mem
          rw [hMapTetFinset] at hw'_supp
          have hcs_not : Fin.castSucc i ∉ (zhTetFinset τ).image Fin.castSucc :=
            fun hm => hi_not ((Fin.castSucc_injective M.n).mem_finset_image.mp hm)
          have hlast_not : Fin.last M.n ∉ (zhTetFinset τ).image Fin.castSucc := by
            rintro hm
            rcases Finset.mem_image.mp hm with ⟨q, _, hq_eq⟩
            exact Fin.castSucc_ne_last q hq_eq
          simp only [hw'_supp _ hcs_not, hw'_supp _ hlast_not, zero_mul, add_zero]
    have hMaps_σ : Set.MapsTo σ₂ M.carrier M'.carrier := by
      intro w ⟨τ, hτ, hw_nn, hw_sum, hw_supp⟩
      rw [hCarrDef]
      have hσ_nn : ∀ j : Fin (M.n + 1), 0 ≤ σ₂ w j := by
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · dsimp only [σ₂]
          rw [Fin.lastCases_last]
          linarith [le_min (hw_nn a) (hw_nn b)]
        · dsimp only [σ₂]
          rw [Fin.lastCases_castSucc]
          by_cases hia : i = a <;> by_cases hib : i = b
          · exfalso; exact hab (hia.symm.trans hib)
          · subst hia; simp only [↓reduceIte, hib, add_zero]; linarith [min_le_left (w i) (w b)]
          · subst hib; simp only [↓reduceIte, hia, zero_add]; linarith [min_le_right (w a) (w i)]
          · simp only [hia, hib, ↓reduceIte, add_zero, sub_zero]; exact hw_nn i
      have hσ_sum : ∑ j : Fin (M.n + 1), σ₂ w j = 1 := by
        rw [← hSum_π (σ₂ w), hπ_σ w, hw_sum]
      by_cases hab_τ : a ∈ zhTetFinset τ ∧ b ∈ zhTetFinset τ
      · rcases le_total (w a) (w b) with hwa_le | hwb_le
        · refine ⟨fc1iMapTet4 (fc1iRepVert a) τ,
            (hMemTets' _).mpr ⟨τ, hτ, by simp [hab_τ]⟩, hσ_nn, hσ_sum, ?_⟩
          intro j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · intro hj_not
            exfalso
            apply hj_not
            rw [hMapTetFinset]
            have hrep_a : fc1iRepVert a a = Fin.last M.n := by simp [fc1iRepVert]
            rw [← hrep_a]
            exact Finset.mem_image_of_mem _ hab_τ.1
          · intro hi_not
            dsimp only [σ₂]
            rw [Fin.lastCases_castSucc, min_eq_left hwa_le]
            by_cases hia : i = a
            · subst hia; simp only [↓reduceIte, hab, add_zero, sub_self]
            · have hi_not_τ : i ∉ zhTetFinset τ := by
                intro hi_τ
                apply hi_not
                rw [hMapTetFinset]
                have hrep_i : fc1iRepVert a i = Fin.castSucc i := by simp [fc1iRepVert, hia]
                rw [← hrep_i]
                exact Finset.mem_image_of_mem _ hi_τ
              have hib : i ≠ b := fun h => hi_not_τ (h ▸ hab_τ.2)
              simp only [hia, hib, ↓reduceIte, add_zero, sub_zero, hw_supp i hi_not_τ]
        · refine ⟨fc1iMapTet4 (fc1iRepVert b) τ,
            (hMemTets' _).mpr ⟨τ, hτ, by simp [hab_τ]⟩, hσ_nn, hσ_sum, ?_⟩
          intro j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · intro hj_not
            exfalso
            apply hj_not
            rw [hMapTetFinset]
            have hrep_b : fc1iRepVert b b = Fin.last M.n := by simp [fc1iRepVert]
            rw [← hrep_b]
            exact Finset.mem_image_of_mem _ hab_τ.2
          · intro hi_not
            dsimp only [σ₂]
            rw [Fin.lastCases_castSucc, min_eq_right hwb_le]
            by_cases hib : i = b
            · subst hib; simp only [↓reduceIte, hab.symm, zero_add, sub_self]
            · have hi_not_τ : i ∉ zhTetFinset τ := by
                intro hi_τ
                apply hi_not
                rw [hMapTetFinset]
                have hrep_i : fc1iRepVert b i = Fin.castSucc i := by simp [fc1iRepVert, hib]
                rw [← hrep_i]
                exact Finset.mem_image_of_mem _ hi_τ
              have hia : i ≠ a := fun h => hi_not_τ (h ▸ hab_τ.1)
              simp only [hia, hib, ↓reduceIte, add_zero, sub_zero, hw_supp i hi_not_τ]
      · have hMin0 : min (w a) (w b) = 0 := by
          rcases not_and_or.mp hab_τ with hna | hnb
          · rw [hw_supp a hna]; exact min_eq_left (hw_nn b)
          · rw [hw_supp b hnb]; exact min_eq_right (hw_nn a)
        refine ⟨fc1iMapTet4 Fin.castSucc τ,
          (hMemTets' _).mpr ⟨τ, hτ, by simp [hab_τ]⟩, hσ_nn, hσ_sum, ?_⟩
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · intro _; dsimp only [σ₂]; rw [Fin.lastCases_last, hMin0, mul_zero]
        · intro hi_not
          rw [hMapTetFinset] at hi_not
          have hi_not_τ : i ∉ zhTetFinset τ :=
            fun hm => hi_not (Finset.mem_image_of_mem Fin.castSucc hm)
          dsimp only [σ₂]
          rw [Fin.lastCases_castSucc, hMin0]
          simp only [ite_self, add_zero, sub_zero, hw_supp i hi_not_τ]
    have hInj_ι' : Set.InjOn ι' M'.carrier := by
      intro w₁ hw₁ w₂ hw₂ hEq
      rw [hι'_eq w₁, hι'_eq w₂] at hEq
      have hπ_eq : π₂ w₁ = π₂ w₂ := hInj_ι (hMaps_π hw₁) (hMaps_π hw₂) hEq
      rw [← hσ_π w₁ hw₁, ← hσ_π w₂ hw₂, hπ_eq]
    have hCarr_ι' : ι' '' M'.carrier = K₀.carrier := by
      rw [← hCarr_ι]
      ext z
      constructor
      · rintro ⟨w', hw', rfl⟩
        rw [hι'_eq w']
        exact Set.mem_image_of_mem ι (hMaps_π hw')
      · rintro ⟨w, hw, rfl⟩
        refine ⟨σ₂ w, hMaps_σ hw, ?_⟩
        rw [hι'_eq (σ₂ w), hπ_σ w]

    
    have hInj_sOf' : Function.Injective sOf' := by
      intro q₁ q₂ hEq
      refine Fin.lastCases ?_ (fun i₁ => ?_) q₁ hEq <;>
        refine Fin.lastCases ?_ (fun i₂ => ?_) q₂
      · intro _; rfl
      · intro h
        dsimp only [sOf'] at h
        rw [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd ⟨i₂, h.symm⟩ he_notRange
      · intro h
        dsimp only [sOf'] at h
        rw [Fin.lastCases_castSucc, Fin.lastCases_last] at h
        exact absurd ⟨i₁, h⟩ he_notRange
      · intro h
        dsimp only [sOf'] at h
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at h
        exact congrArg Fin.castSucc (hInj_sOf h)
    have hRange_sOf' : Set.range sOf' = insert e (Set.range sOf) := by
      ext s
      simp only [Set.mem_range, Set.mem_insert_iff]
      constructor
      · rintro ⟨q', rfl⟩
        refine Fin.lastCases ?_ (fun q => ?_) q'
        · left; dsimp only [sOf']; rw [Fin.lastCases_last]
        · right; exact ⟨q, by dsimp only [sOf']; rw [Fin.lastCases_castSucc]⟩
      · rintro (rfl | ⟨q, rfl⟩)
        · exact ⟨Fin.last M.n, by dsimp only [sOf']; rw [Fin.lastCases_last]⟩
        · exact ⟨Fin.castSucc q, by dsimp only [sOf']; rw [Fin.lastCases_castSucc]⟩
    have hSimpSingle : ∀ z : Fin K₀.n,
        simpBarycenter K₀.n ({z} : Finset (Fin K₀.n)) = Pi.single z (1 : ℝ) := by
      intro z
      ext k
      simp [simpBarycenter, Pi.single_apply]
    have hSimpPair : simpBarycenter K₀.n e =
        (1 / 2 : ℝ) • Pi.single x₀ (1 : ℝ) + (1 / 2 : ℝ) • Pi.single x₁ (1 : ℝ) := by
      ext k
      have hLhs : simpBarycenter K₀.n e k = if k ∈ e then (1 : ℝ) / (e.card : ℝ) else 0 := rfl
      rw [hLhs, he_card, he_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton, Nat.cast_ofNat,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hk0 : k = x₀ <;> by_cases hk1 : k = x₁
      · exfalso; exact hx₀₁ (hk0.symm.trans hk1)
      · subst hk0; simp [hx₀₁]
      · subst hk1; simp [hx₀₁.symm]
      · simp [hk0, hk1]
    have hsOf'_props : ∀ q' : Fin M'.n,
        (sOf' q').Nonempty ∧
        (∃ t ∈ K₀.tets, sOf' q' ⊆ zhTetFinset t) ∧
        ι' (Pi.single q' (1 : ℝ)) = simpBarycenter K₀.n (sOf' q') := by
      intro q'
      refine Fin.lastCases ?_ (fun q => ?_) q'
      · dsimp only [sOf']
        rw [Fin.lastCases_last]
        refine ⟨⟨x₀, by simp [he_eq]⟩, ⟨t_e, ht_e, he_sub_te⟩, ?_⟩
        change (∑ i : Fin M.n,
            (Pi.single (Fin.last M.n) (1 : ℝ) : Fin (M.n + 1) → ℝ) (Fin.castSucc i) •
              ι (Pi.single i 1)) +
          (Pi.single (Fin.last M.n) (1 : ℝ) : Fin (M.n + 1) → ℝ) (Fin.last M.n) •
            ((1 / 2 : ℝ) • ι (Pi.single a 1) + (1 / 2 : ℝ) • ι (Pi.single b 1)) =
          simpBarycenter K₀.n e
        have hSum0 : (∑ i : Fin M.n,
            (Pi.single (Fin.last M.n) (1 : ℝ) : Fin (M.n + 1) → ℝ) (Fin.castSucc i) •
              ι (Pi.single i 1)) = 0 := by
          refine Finset.sum_eq_zero (fun i _ => ?_)
          simp
        rw [hSum0, zero_add, Pi.single_eq_same, one_smul,
          (hsOf_props a).2.2, (hsOf_props b).2.2, ha_sOf, hb_sOf,
          hSimpSingle x₀, hSimpSingle x₁, hSimpPair]
      · dsimp only [sOf']
        rw [Fin.lastCases_castSucc]
        refine ⟨(hsOf_props q).1, (hsOf_props q).2.1, ?_⟩
        change (∑ i : Fin M.n,
            (Pi.single (Fin.castSucc q) (1 : ℝ) : Fin (M.n + 1) → ℝ) (Fin.castSucc i) •
              ι (Pi.single i 1)) +
          (Pi.single (Fin.castSucc q) (1 : ℝ) : Fin (M.n + 1) → ℝ) (Fin.last M.n) •
            ((1 / 2 : ℝ) • ι (Pi.single a 1) + (1 / 2 : ℝ) • ι (Pi.single b 1)) =
          simpBarycenter K₀.n (sOf q)
        have hLast0 :
            (Pi.single (Fin.castSucc q) (1 : ℝ) : Fin (M.n + 1) → ℝ) (Fin.last M.n) = 0 := by
          simp [(Fin.castSucc_ne_last q).symm]
        rw [hLast0, zero_smul, add_zero, Finset.sum_eq_single q]
        · rw [Pi.single_eq_same, one_smul]
          exact (hsOf_props q).2.2
        · intro i _ hne
          have hne' : Fin.castSucc i ≠ Fin.castSucc q := fun h => hne (Fin.castSucc_inj.mp h)
          rw [Pi.single_eq_of_ne hne', zero_smul]
        · intro h_abs; exact False.elim (h_abs (Finset.mem_univ q))
    have hsOf'_sing : ∀ z : Fin K₀.n, ∃ q' : Fin M'.n, sOf' q' = ({z} : Finset (Fin K₀.n)) := by
      intro z
      obtain ⟨q, hq⟩ := hsOf_sing z
      exact ⟨Fin.castSucc q, by dsimp only [sOf']; rw [Fin.lastCases_castSucc, hq]⟩
    have hTetSub' : ∀ τ' ∈ M'.tets, ∃ t ∈ K₀.tets, ∀ q' ∈ zhTetFinset τ', sOf' q' ⊆ zhTetFinset t := by
      change ∀ τ' ∈ tets', ∃ t ∈ K₀.tets,
        ∀ q' ∈ zhTetFinset τ', sOf' q' ⊆ zhTetFinset t
      intro τ' hτ'
      rw [hMemTets'] at hτ'
      rcases hτ' with ⟨τ, hτ, hτ'_mem⟩
      obtain ⟨t, ht, hSub_t⟩ := hTetSub τ hτ
      refine ⟨t, ht, fun q' hq' => ?_⟩
      split_ifs at hτ'_mem with hab_τ
      · have he_sub_t : e ⊆ zhTetFinset t := by
          intro z hz
          rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hSub_t a hab_τ.1 (by simp [ha_sOf])
          · exact hSub_t b hab_τ.2 (by simp [hb_sOf])
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ'_mem
        rcases hτ'_mem with rfl | rfl <;> rw [hMapTetFinset] at hq' <;>
          rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩ <;>
          unfold fc1iRepVert <;> split_ifs
        · dsimp only [sOf']; rw [Fin.lastCases_last]; exact he_sub_t
        · dsimp only [sOf']; rw [Fin.lastCases_castSucc]; exact hSub_t q hq
        · dsimp only [sOf']; rw [Fin.lastCases_last]; exact he_sub_t
        · dsimp only [sOf']; rw [Fin.lastCases_castSucc]; exact hSub_t q hq
      · simp only [List.mem_singleton] at hτ'_mem
        subst hτ'_mem
        rw [hMapTetFinset] at hq'
        rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
        dsimp only [sOf']
        rw [Fin.lastCases_castSucc]
        exact hSub_t q hq
    have hBdryState' : ∀ F' : Finset (Fin M'.n),
        M'.isBdryFace F' ↔
          ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧
            F'.image sOf' = f.image (fun z => ({z} : Finset (Fin K₀.n))) := by
      change ∀ F' : Finset (Fin (M.n + 1)),
        (fc1iMidBisect M a b).isBdryFace F' ↔
          ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧
            F'.image sOf' = f.image (fun z => ({z} : Finset (Fin K₀.n)))
      intro F'
      rw [hBdryIff F']
      constructor
      · rintro ⟨F, hF, rfl⟩
        obtain ⟨f, hf, hImgEq⟩ := (hBdryState F).mp hF
        refine ⟨f, hf, ?_⟩
        rw [Finset.image_image]
        have hComp : sOf' ∘ Fin.castSucc = sOf := by
          funext q; dsimp only [Function.comp, sOf']; rw [Fin.lastCases_castSucc]
        rw [hComp, hImgEq]
      · rintro ⟨f, hf, hImgEq⟩
        have hLastNotMem : Fin.last M.n ∉ F' := by
          intro hmem
          have he_mem : e ∈ f.image (fun z => ({z} : Finset (Fin K₀.n))) := by
            rw [← hImgEq]
            have hs_last : sOf' (Fin.last M.n) = e := by
              dsimp only [sOf']; rw [Fin.lastCases_last]
            rw [← hs_last]
            exact Finset.mem_image_of_mem sOf' hmem
          rcases Finset.mem_image.mp he_mem with ⟨z, _, hz_eq⟩
          have hc1 : ({z} : Finset (Fin K₀.n)).card = e.card := congrArg Finset.card hz_eq
          rw [Finset.card_singleton, he_card] at hc1
          omega
        let F : Finset (Fin M.n) := Finset.univ.filter (fun q : Fin M.n => Fin.castSucc q ∈ F')
        have hF_img : F.image Fin.castSucc = F' := by
          ext q'
          refine Fin.lastCases ?_ (fun q => ?_) q'
          · simp only [Finset.mem_image, hLastNotMem, iff_false]
            rintro ⟨q, _, hq_eq⟩
            exact Fin.castSucc_ne_last q hq_eq
          · simp only [Finset.mem_image, F, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨q₀, hq₀, h_eq⟩ => Fin.castSucc_inj.mp h_eq ▸ hq₀, fun hq => ⟨q, hq, rfl⟩⟩
        have hF_bdry : M.isBdryFace F := by
          refine (hBdryState F).mpr ⟨f, hf, ?_⟩
          have hComp : sOf' ∘ Fin.castSucc = sOf := by
            funext q; dsimp only [Function.comp, sOf']; rw [Fin.lastCases_castSucc]
          rw [← hComp, ← Finset.image_image, hF_img, hImgEq]
        exact ⟨F, hF_bdry, hF_img.symm⟩
    have hChildImg : ∀ (τ : Fin M.n × Fin M.n × Fin M.n × Fin M.n)
        (target : Fin M.n) (x_t : Fin K₀.n),
        target ∈ zhTetFinset τ →
        sOf target = ({x_t} : Finset (Fin K₀.n)) →
        (zhTetFinset (fc1iMapTet4 (fc1iRepVert target) τ)).image sOf' =
          insert e (((zhTetFinset τ).image sOf).erase ({x_t} : Finset (Fin K₀.n))) := by
      intro τ target x_t h_mem h_sOf
      rw [hMapTetFinset, Finset.image_image]
      conv_lhs => rw [← Finset.insert_erase h_mem, Finset.image_insert]
      have hHead : (sOf' ∘ fc1iRepVert target) target = e := by
        dsimp only [Function.comp, fc1iRepVert, sOf']
        simp only [↓reduceIte, Fin.lastCases_last]
      have hTail : ((zhTetFinset τ).erase target).image (sOf' ∘ fc1iRepVert target) =
          ((zhTetFinset τ).erase target).image sOf := by
        refine Finset.image_congr (fun q hq => ?_)
        have hne : q ≠ target := Finset.ne_of_mem_erase hq
        dsimp only [Function.comp, fc1iRepVert, sOf']
        simp only [hne, ↓reduceIte, Fin.lastCases_castSucc]
      rw [hHead, hTail, Finset.image_erase hInj_sOf, h_sOf]
    have hUnsplitImg : ∀ (τ : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
        (zhTetFinset (fc1iMapTet4 Fin.castSucc τ)).image sOf' = (zhTetFinset τ).image sOf := by
      intro τ
      rw [hMapTetFinset, Finset.image_image]
      refine Finset.image_congr (fun q _ => ?_)
      dsimp only [Function.comp, sOf']
      rw [Fin.lastCases_castSucc]
    have hSubCond : ∀ (τ : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
        (a ∈ zhTetFinset τ ∧ b ∈ zhTetFinset τ) ↔
          e.image (fun z => ({z} : Finset (Fin K₀.n))) ⊆ (zhTetFinset τ).image sOf := by
      intro τ
      constructor
      · rintro ⟨ha, hb⟩ s hs
        rcases Finset.mem_image.mp hs with ⟨z, hz, rfl⟩
        rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [← ha_sOf]; exact Finset.mem_image_of_mem sOf ha
        · rw [← hb_sOf]; exact Finset.mem_image_of_mem sOf hb
      · intro hsub
        have hx₀_mem : sOf a ∈ (zhTetFinset τ).image sOf := by
          rw [ha_sOf]
          exact hsub (Finset.mem_image_of_mem _ (by simp [he_eq]))
        have hx₁_mem : sOf b ∈ (zhTetFinset τ).image sOf := by
          rw [hb_sOf]
          exact hsub (Finset.mem_image_of_mem _ (by simp [he_eq]))
        exact ⟨(hInj_sOf.mem_finset_image).mp hx₀_mem, (hInj_sOf.mem_finset_image).mp hx₁_mem⟩
    have hSetTrans : ∀ S : Finset (Finset (Fin K₀.n)),
        (∃ τ' ∈ M'.tets, (zhTetFinset τ').image sOf' = S) ↔
          ((¬ (e.image (fun z => ({z} : Finset (Fin K₀.n))) ⊆ S) ∧
            ∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S) ∨
           (∃ S₀ : Finset (Finset (Fin K₀.n)),
            (∃ τ ∈ M.tets, (zhTetFinset τ).image sOf = S₀) ∧
            e.image (fun z => ({z} : Finset (Fin K₀.n))) ⊆ S₀ ∧
            ∃ v ∈ e, S = insert e (S₀.erase ({v} : Finset (Fin K₀.n))))) := by
      intro S
      change (∃ τ' ∈ tets', (zhTetFinset τ').image sOf' = S) ↔ _
      constructor
      · rintro ⟨τ', hτ', rfl⟩
        rw [hMemTets'] at hτ'
        rcases hτ' with ⟨τ, hτ, hτ'_mem⟩
        split_ifs at hτ'_mem with hab_τ
        · right
          refine ⟨(zhTetFinset τ).image sOf, ⟨τ, hτ, rfl⟩, (hSubCond τ).mp hab_τ, ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ'_mem
          rcases hτ'_mem with rfl | rfl
          · exact ⟨x₁, by simp [he_eq], hChildImg τ b x₁ hab_τ.2 hb_sOf⟩
          · exact ⟨x₀, by simp [he_eq], hChildImg τ a x₀ hab_τ.1 ha_sOf⟩
        · simp only [List.mem_singleton] at hτ'_mem
          subst hτ'_mem
          rw [hUnsplitImg τ]
          left
          exact ⟨fun hsub => hab_τ ((hSubCond τ).mpr hsub), τ, hτ, rfl⟩
      · rintro (⟨hnsub, τ, hτ, rfl⟩ | ⟨S₀, ⟨τ, hτ, rfl⟩, hsub, v, hv, rfl⟩)
        · have hnab_τ : ¬ (a ∈ zhTetFinset τ ∧ b ∈ zhTetFinset τ) :=
            fun hab_τ => hnsub ((hSubCond τ).mp hab_τ)
          exact ⟨fc1iMapTet4 Fin.castSucc τ,
            (hMemTets' _).mpr ⟨τ, hτ, by simp [hnab_τ]⟩, hUnsplitImg τ⟩
        · have hab_τ : a ∈ zhTetFinset τ ∧ b ∈ zhTetFinset τ := (hSubCond τ).mpr hsub
          rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact ⟨fc1iMapTet4 (fc1iRepVert a) τ,
              (hMemTets' _).mpr ⟨τ, hτ, by simp [hab_τ]⟩, hChildImg τ a v hab_τ.1 ha_sOf⟩
          · exact ⟨fc1iMapTet4 (fc1iRepVert b) τ,
              (hMemTets' _).mpr ⟨τ, hτ, by simp [hab_τ]⟩, hChildImg τ b v hab_τ.2 hb_sOf⟩
    exact ⟨M', ι', sOf',
      ⟨hFC1', hInj_ι', hCarr_ι', hInj_sOf', hsOf'_props, hsOf'_sing, hTetSub', hBdryState'⟩,
      hRange_sOf', hSetTrans⟩
  intro K' C'₁ hFC1_K' hNoSub hDisjBdry
  exact fc1tpsd_three_pass_flags_and_segments K' C'₁ hFC1_K' hNoSub hDisjBdry
    (fun M ι sOf t => fc1tpsd_tet_stellar_step K' M ι sOf t hRelabel fc1tpsd_surf2_tri_subdiv hFC1_K')
    (fun M ι sOf f =>
      fc1tpsd_face_stellar_step K' M ι sOf f
        hRelabel fc1tpsd_surf2_tri_subdiv fc1imb_surf2_interior_edge_subdiv)
    (hEdgeStep K')

