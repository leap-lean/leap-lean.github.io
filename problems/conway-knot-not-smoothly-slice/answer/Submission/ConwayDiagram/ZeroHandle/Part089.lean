import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1tpzv_outside_int_vert_links : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (X₀ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n))
      (C₁ : Finset (Fin K.n))
      (tris_ori : List (CombTri C₁.card))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)),
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
      IsFC1TSelectedTorus W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori →
      IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf →
      IsFC1TSurfPatchSpec tris_ori N₂ tris₂ ι_surf →
      IsFC1TPZCarrierSpec K X₀ C₁ tris_ori N₂ tris₂ ι_surf →
      IsFC1TPZBaseComplexSpec K C₁ tris_ori N₂ tris₂ ι_surf →
      (let K' := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
       ∀ x : {w : Fin K.n // w ∉ C₁},
         let v := fc1tpzEmbOut C₁ N₂ x
         (∀ f' : Finset (Fin K'.n), K'.isBdryFace f' → v ∉ f') →
         (let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {v})
          IsSimpleGraphConn (surf2Verts K'.n lkTris) lkTris ∧
          lkTris.length + 4 = 2 * (surf2Verts K'.n lkTris).card)) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch _hCarr hBase K' x _v hInt _lkTris
  let N' : ℕ := fc1tpzNOut C₁ + N₂
  let w : Fin K.n := x.1
  let v₀ : Fin N' := fc1tpzEmbOut C₁ N₂ x
  let emb_out : {z : Fin K.n // z ∉ C₁} → Fin N' := fc1tpzEmbOut C₁ N₂
  let vMap : Fin N₂ → Fin N' := fc1tpzVMap C₁ N₂
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
  let F₁ : List (Finset (Fin K.n)) := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))
  let F₂_std : List (Finset (Fin N₂)) := tris₂.map dTriFinset
  let lkTris₀ : List (Finset (Fin N')) :=
    ((K.tets.flatMap (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf)).filter
      (fun t' => decide (v₀ ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {v₀})

  obtain ⟨hCombK, _, _, _, _, _, _, _, _, _, _, hNoSubX0, _, hStarX0, _, _, _, _, _, _, _⟩ :=
    id hState
  obtain ⟨_, _, hCard4_K, _, _, _, hVertLinks_K⟩ := id hCombK
  obtain ⟨_, hC1_sub_X0, _, _, _, hOri1, _, hF1_iff, _, _, _, hFullE1, hFullF1, _, _⟩ := id hSel
  obtain ⟨hOri2, _, hInjSurf, _, hCorner, hTriMap, hEdgeCh⟩ := id hRef
  obtain ⟨_, hPatchDisk, hPatchChain⟩ := id hPatch
  obtain ⟨_, _, _, _, _, _, hBdryIff⟩ := id hBase

  have hPiSingle_cl : ∀ {m : ℕ} (u : Fin m) (c : ℝ),
      @Pi.single (Fin m) (fun _ => ℝ) _ (fun p q => Classical.propDecidable (p = q)) u c =
        Pi.single u c :=
    fun u c => congrArg (fun inst => @Pi.single _ (fun _ => ℝ) _ inst u c) (Subsingleton.elim _ _)
  have hPair_cl : ∀ {m : ℕ} (a b : Fin m),
      @insert (Fin m) (Finset (Fin m))
        (@Finset.instInsert (Fin m) (fun p q => Classical.propDecidable (p = q))) a {b} =
        ({a, b} : Finset (Fin m)) := by
    intro m a b; ext z; simp
  have hQuadUnion : ∀ (p₁ p₂ p₃ p₄ : Fin N'),
      ({p₁, p₂, p₃, p₄} : Finset (Fin N')) = ({p₁, p₂} : Finset (Fin N')) ∪ {p₃, p₄} := by
    intro p₁ p₂ p₃ p₄
    ext q
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hQuadSwap34 : ∀ (p₁ p₂ p₃ p₄ : Fin N'),
      ({p₁, p₂, p₄, p₃} : Finset (Fin N')) = {p₁, p₂, p₃, p₄} := by
    intro p₁ p₂ p₃ p₄
    rw [hQuadUnion, Finset.pair_comm p₄ p₃, ← hQuadUnion]

  have hSingleInSimp : ∀ {m : ℕ} (u : Fin m) (f : Finset (Fin m)),
      u ∈ f → Pi.single u (1 : ℝ) ∈ simplexCarrier m f := by
    intro m u f hu
    refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · by_cases hju : j = u
      · subst hju; simp
      · simp [Pi.single_eq_of_ne hju]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro j _ hju; simp [Pi.single_eq_of_ne hju]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ u))
    · have hju : j ≠ u := fun h => hj (h ▸ hu)
      simp [Pi.single_eq_of_ne hju]

  have hSurfDoubleCount : ∀ (M : ℕ) (T : List (Finset (Fin M))),
      T.Nodup →
      (∀ f ∈ T, f.card = 3) →
      (∀ e ∈ surf2Edges M T,
        (T.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (T.filter (fun f => decide (e ⊆ f))).length = 2) →
      3 * T.length + (surf2BdryEdges M T).card = 2 * (surf2Edges M T).card := by
    intro M T hNodup hCard3 hMult
    let E := surf2Edges M T
    let B := surf2BdryEdges M T
    have hRow : ∀ f ∈ T.toFinset,
        (∑ e ∈ E, if e ⊆ f then (1 : ℕ) else 0) = 3 := by
      intro f hf
      have hf_mem : f ∈ T := List.mem_toFinset.mp hf
      rw [Finset.sum_boole, Nat.cast_id]
      have hEq : E.filter (fun e => e ⊆ f) = f.powersetCard 2 := by
        ext e
        simp only [Finset.mem_filter, E, surf2Edges, Finset.mem_univ, true_and,
          Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨hc, _⟩, hsub⟩ => ⟨hsub, hc⟩,
          fun ⟨hsub, hc⟩ => ⟨⟨hc, f, hf_mem, hsub⟩, hsub⟩⟩
      rw [hEq, Finset.card_powersetCard, hCard3 f hf_mem]
      rfl
    have hSum1 : (∑ f ∈ T.toFinset, ∑ e ∈ E, if e ⊆ f then (1 : ℕ) else 0) = 3 * T.length := by
      rw [Finset.sum_congr rfl hRow, Finset.sum_const, smul_eq_mul,
        List.toFinset_card_of_nodup hNodup]
      ring
    have hCol : ∀ e ∈ E,
        (∑ f ∈ T.toFinset, if e ⊆ f then (1 : ℕ) else 0) + (if e ∈ B then 1 else 0) = 2 := by
      intro e he
      rw [Finset.sum_boole, Nat.cast_id]
      have hEq : T.toFinset.filter (fun f => e ⊆ f) =
          (T.filter (fun f => decide (e ⊆ f))).toFinset := by
        ext f; simp
      rw [hEq, List.toFinset_card_of_nodup (hNodup.filter _)]
      by_cases heB : e ∈ B
      · have h1 : (T.filter (fun f => decide (e ⊆ f))).length = 1 :=
          (Finset.mem_filter.mp heB).2
        simp [heB, h1]
      · have hne1 : (T.filter (fun f => decide (e ⊆ f))).length ≠ 1 :=
          fun h1 => heB (Finset.mem_filter.mpr ⟨he, h1⟩)
        rcases hMult e he with h1 | h2
        · exact False.elim (hne1 h1)
        · simp [heB, h2]
    have hSumB : (∑ e ∈ E, if e ∈ B then (1 : ℕ) else 0) = B.card := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hEqB : E.filter (fun e => e ∈ B) = B := by
        ext e
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
      rw [hEqB]
    have hSum2 : (∑ e ∈ E, ∑ f ∈ T.toFinset, if e ⊆ f then (1 : ℕ) else 0) + B.card =
        2 * E.card := by
      rw [← hSumB, ← Finset.sum_add_distrib, Finset.sum_congr rfl hCol,
        Finset.sum_const, smul_eq_mul]
      ring
    rw [Finset.sum_comm] at hSum1
    dsimp only [E, B] at hSum1 hSum2
    omega

  
  have hvOf_mem : ∀ i : Fin C₁.card, vOf i ∈ C₁ := fun i => (C₁.equivFin.symm i).2
  have hvOf_inj : Function.Injective vOf :=
    fun _ _ h => C₁.equivFin.symm.injective (Subtype.ext h)
  have hvOf_equiv : ∀ z : Fin K.n, ∀ hz : z ∈ C₁, vOf (C₁.equivFin ⟨z, hz⟩) = z := by
    intro z hz
    exact congrArg Subtype.val (C₁.equivFin.symm_apply_apply ⟨z, hz⟩)
  have hequiv_vOf : ∀ i : Fin C₁.card, C₁.equivFin ⟨vOf i, hvOf_mem i⟩ = i := by
    intro i
    have hsub : (⟨vOf i, hvOf_mem i⟩ : ↥C₁) = C₁.equivFin.symm i := Subtype.ext rfl
    rw [hsub]
    exact C₁.equivFin.apply_symm_apply i

  have hemb_lt : ∀ y : {z : Fin K.n // z ∉ C₁}, (emb_out y).val < fc1tpzNOut C₁ :=
    fun y => Fin.castAdd_lt N₂ _
  have hvMap_ge : ∀ u : Fin N₂, fc1tpzNOut C₁ ≤ (vMap u).val := by
    intro u
    change fc1tpzNOut C₁ ≤ (Fin.natAdd (fc1tpzNOut C₁) u).val
    rw [Fin.val_natAdd]
    omega
  have hemb_ne_vMap : ∀ (y : {z : Fin K.n // z ∉ C₁}) (u : Fin N₂), emb_out y ≠ vMap u := by
    intro y u hEq
    have h1 := hemb_lt y
    have h2 := hvMap_ge u
    rw [hEq] at h1
    omega
  have hemb_inj : Function.Injective emb_out := by
    intro y₁ y₂ hEq
    have hcast := Fin.castAdd_injective _ _ hEq
    have hsub := (fc1tpzOutFinset C₁).equivFin.injective hcast
    have hval := congrArg Subtype.val hsub
    exact Subtype.ext hval
  have hvMap_inj : Function.Injective vMap :=
    Fin.natAdd_injective N₂ (fc1tpzNOut C₁)

  let cornerOf : Fin C₁.card → Fin N₂ := fun i => Classical.choose (hCorner i).exists
  have hCorner_eval : ∀ i : Fin C₁.card, ι_surf (Pi.single (cornerOf i) 1) = Pi.single i 1 :=
    fun i => Classical.choose_spec (hCorner i).exists
  have hCorner_uniq : ∀ (i : Fin C₁.card) (u : Fin N₂),
      ι_surf (Pi.single u 1) = Pi.single i 1 → u = cornerOf i :=
    fun i u hu => (hCorner i).unique hu (hCorner_eval i)
  have hCorner_inj : Function.Injective cornerOf := by
    intro i₁ i₂ hEq
    by_contra hne
    have hEval : (Pi.single i₁ (1 : ℝ) : Fin C₁.card → ℝ) = Pi.single i₂ (1 : ℝ) := by
      rw [← hCorner_eval i₁, ← hCorner_eval i₂, hEq]
    have hApp := congrFun hEval i₁
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hApp

  let mapV : Fin K.n → Fin N' := fun z =>
    if hz : z ∈ C₁ then vMap (cornerOf (C₁.equivFin ⟨z, hz⟩)) else emb_out ⟨z, hz⟩
  have hmapV_in : ∀ (z : Fin K.n) (hz : z ∈ C₁),
      mapV z = vMap (cornerOf (C₁.equivFin ⟨z, hz⟩)) := by
    intro z hz; simp [mapV, hz]
  have hmapV_out : ∀ (z : Fin K.n) (hz : z ∉ C₁), mapV z = emb_out ⟨z, hz⟩ := by
    intro z hz; simp [mapV, hz]
  have hmapV_w : mapV w = v₀ := hmapV_out x.1 x.2
  have hmapV_inj : Function.Injective mapV := by
    intro z₁ z₂ hEq
    by_cases hz₁ : z₁ ∈ C₁ <;> by_cases hz₂ : z₂ ∈ C₁
    · rw [hmapV_in z₁ hz₁, hmapV_in z₂ hz₂] at hEq
      have hc := hCorner_inj (hvMap_inj hEq)
      exact congrArg Subtype.val (C₁.equivFin.injective hc)
    · rw [hmapV_in z₁ hz₁, hmapV_out z₂ hz₂] at hEq
      exact False.elim (hemb_ne_vMap ⟨z₂, hz₂⟩ _ hEq.symm)
    · rw [hmapV_out z₁ hz₁, hmapV_in z₂ hz₂] at hEq
      exact False.elim (hemb_ne_vMap ⟨z₁, hz₁⟩ _ hEq)
    · rw [hmapV_out z₁ hz₁, hmapV_out z₂ hz₂] at hEq
      exact congrArg Subtype.val (hemb_inj hEq)

  have hMapVOpt : ∀ z : Fin K.n, fc1tpzMapVOpt C₁ N₂ ι_surf z = some (mapV z) := by
    intro z
    dsimp only [fc1tpzMapVOpt]
    by_cases hz : z ∈ C₁
    · simp only [hz, ↓reduceDIte, hmapV_in z hz]
      let i := C₁.equivFin ⟨z, hz⟩
      let p : Fin N₂ → Bool := fun u =>
        @decide (ι_surf (@Pi.single (Fin N₂) (fun _ => ℝ) _
            (fun a b => Classical.propDecidable (a = b)) u 1) =
          @Pi.single (Fin C₁.card) (fun _ => ℝ) _
            (fun a b => Classical.propDecidable (a = b)) i 1)
          (Classical.propDecidable _)
      have hp_corner : p (cornerOf i) = true := by
        dsimp only [p]
        rw [hPiSingle_cl, hPiSingle_cl]
        exact @decide_eq_true _ (Classical.propDecidable _) (hCorner_eval i)
      have hSome : ((List.finRange N₂).find? p).isSome = true :=
        List.find?_isSome.mpr ⟨cornerOf i, List.mem_finRange _, hp_corner⟩
      obtain ⟨u', hu'_find⟩ := Option.isSome_iff_exists.mp hSome
      have hp_u' : p u' = true := List.find?_some hu'_find
      have hu'_eval : ι_surf (Pi.single u' 1) = Pi.single i 1 := by
        have hraw := @of_decide_eq_true _ (Classical.propDecidable _) hp_u'
        rwa [hPiSingle_cl, hPiSingle_cl] at hraw
      have hu'_eq : u' = cornerOf i := hCorner_uniq i u' hu'_eval
      change ((List.finRange N₂).find? p).map vMap = some (vMap (cornerOf i))
      rw [hu'_find, hu'_eq]
      rfl
    · simp only [hz, ↓reduceDIte, hmapV_out z hz]; rfl

  
  let supp : Fin N₂ → Finset (Fin C₁.card) := fun u =>
    @Finset.filter (Fin C₁.card) (fun i => 0 < ι_surf (Pi.single u 1) i)
      (Classical.decPred _) Finset.univ
  have hmem_supp : ∀ (u : Fin N₂) (i : Fin C₁.card),
      i ∈ supp u ↔ 0 < ι_surf (Pi.single u 1) i := by
    intro u i
    exact ⟨fun h => (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ i).mp h |>.2,
      fun h => (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ i).mpr
        ⟨Finset.mem_univ i, h⟩⟩

  have hVertInTri2 : ∀ u : Fin N₂, ∃ τ₀ ∈ tris₂, u ∈ dTriFinset τ₀ := by
    intro u
    obtain ⟨us, _, _, hus_len, hPerm⟩ := hOri2.2.2.2.2.2.2.1 u
    have hLen : (combLinkArrows tris₂ u).length = us.length := by
      rw [hPerm.length_eq, List.length_map, List.length_finRange]
    have hNe : combLinkArrows tris₂ u ≠ [] := by
      intro hNil
      rw [hNil] at hLen
      simp at hLen
      omega
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hNe
    obtain ⟨τ₀, hτ₀, hopt⟩ := List.mem_filterMap.mp hp
    refine ⟨τ₀, hτ₀, ?_⟩
    by_cases h1 : u = τ₀.1
    · simp [dTriFinset, h1]
    · by_cases h2 : u = τ₀.2.1
      · simp [dTriFinset, h2]
      · by_cases h3 : u = τ₀.2.2
        · simp [dTriFinset, h3]
        · simp [h1, h2, h3] at hopt

  have hSuppProps : ∀ u : Fin N₂,
      1 ≤ (supp u).card ∧ (supp u).card ≤ 3 ∧
      ∀ A : Finset (Fin C₁.card),
        ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card A ↔ supp u ⊆ A := by
    intro u
    obtain ⟨τ₀, hτ₀, hu_τ₀⟩ := hVertInTri2 u
    obtain ⟨σ₀, _, hτ₀_carr, _⟩ := hTriMap τ₀ hτ₀
    obtain ⟨hp_nn, hp_sum, hp_zero⟩ := hτ₀_carr u hu_τ₀
    have hIff : ∀ A : Finset (Fin C₁.card),
        ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card A ↔ supp u ⊆ A := by
      intro A
      constructor
      · intro hA i hi
        have hpos : 0 < ι_surf (Pi.single u 1) i := (hmem_supp u i).mp hi
        by_contra hiA
        have hz : ι_surf (Pi.single u 1) i = 0 := hA.2.2 i hiA
        linarith
      · intro hsub
        refine ⟨hp_nn, hp_sum, fun i hiA => ?_⟩
        have hnot : i ∉ supp u := fun his => hiA (hsub his)
        have hnlt : ¬ (0 < ι_surf (Pi.single u 1) i) := fun hpos => hnot ((hmem_supp u i).mpr hpos)
        linarith [hp_nn i]
    have hsub_σ₀ : supp u ⊆ dTriFinset σ₀ := (hIff (dTriFinset σ₀)).mp ⟨hp_nn, hp_sum, hp_zero⟩
    have hcard_σ₀ : (dTriFinset σ₀).card ≤ 3 := by
      dsimp only [dTriFinset]
      calc ({σ₀.1, σ₀.2.1, σ₀.2.2} : Finset (Fin C₁.card)).card
          ≤ ({σ₀.2.1, σ₀.2.2} : Finset (Fin C₁.card)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({σ₀.2.2} : Finset (Fin C₁.card)).card + 1 + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    have hle3 : (supp u).card ≤ 3 := le_trans (Finset.card_le_card hsub_σ₀) hcard_σ₀
    have hge1 : 1 ≤ (supp u).card := by
      by_contra hlt1
      have h0 : (supp u).card = 0 := by omega
      have hemp : supp u = ∅ := Finset.card_eq_zero.mp h0
      have hA0 := (hIff ∅).mpr (by rw [hemp])
      have hall0 : ∀ i : Fin C₁.card, ι_surf (Pi.single u 1) i = 0 :=
        fun i => hA0.2.2 i (Finset.notMem_empty i)
      have hsum0 : (∑ i : Fin C₁.card, ι_surf (Pi.single u 1) i) = 0 :=
        Finset.sum_eq_zero (fun i _ => hall0 i)
      linarith
    exact ⟨hge1, hle3, hIff⟩

  have hSuppCorner : ∀ i : Fin C₁.card, supp (cornerOf i) = {i} := by
    intro i
    ext j
    rw [hmem_supp, hCorner_eval i, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

  have hSuppSubSingle : ∀ (u : Fin N₂) (i : Fin C₁.card),
      supp u ⊆ {i} ↔ u = cornerOf i := by
    intro u i
    constructor
    · intro hsub
      have hcarr := ((hSuppProps u).2.2 {i}).mpr hsub
      have heval : ι_surf (Pi.single u 1) = Pi.single i 1 := by
        ext j
        by_cases hji : j = i
        · subst hji
          have hsum1 : (∑ x : Fin C₁.card, ι_surf (Pi.single u 1) x) =
              ι_surf (Pi.single u 1) j :=
            Finset.sum_eq_single j (fun b _ hbj => hcarr.2.2 b (by simp [hbj]))
              (fun h_abs => False.elim (h_abs (Finset.mem_univ j)))
          have hj1 : ι_surf (Pi.single u 1) j = 1 := hsum1.symm.trans hcarr.2.1
          rw [Pi.single_eq_same, hj1]
        · rw [Pi.single_eq_of_ne hji]
          exact hcarr.2.2 j (by simp [hji])
      exact hCorner_uniq i u heval
    · rintro rfl
      rw [hSuppCorner i]

  have hSuppEqSingle : ∀ (u : Fin N₂) (i : Fin C₁.card),
      supp u = {i} ↔ u = cornerOf i := by
    intro u i
    exact ⟨fun h => (hSuppSubSingle u i).mp (h ▸ Finset.Subset.rfl),
      fun h => h ▸ hSuppCorner i⟩

  have hChCanSpec : ∀ (a b : Fin C₁.card), (a, b) ∈ combDirEdges tris_ori →
      let ch := fc1tpzChCan tris₂ ι_surf a b
      a ≠ b ∧
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
        (u₀, u₁) ∈ combDirEdges tris₂) ∧
      (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {a, b} ↔ u ∈ ch) ∧
      (∀ e ∈ surf2Edges N₂ F₂_std,
        (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {a, b}) →
        ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
          e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}) ∧
      (Finset.univ.filter (fun u : Fin N₂ => supp u = {a, b})).card + 2 = ch.length := by
    intro a b hab
    have hab_ne : a ≠ b := by
      rcases List.mem_flatMap.mp hab with ⟨σ, hσ, hmem⟩
      obtain ⟨h12, h23, h31⟩ := hOri1.2.2.2.1 σ hσ
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h12
      · exact h23
      · exact h31
    obtain ⟨ch₀, h0_len, h0_nd, h0_first, h0_last, h0_step, h0_mem, h0_edge⟩ := hEdgeCh a b hab
    let P_cl : List (Fin N₂) → Prop := fun ch =>
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length,
        ι_surf (@Pi.single (Fin N₂) (fun _ => ℝ) _
          (fun p q => Classical.propDecidable (p = q)) (ch[0]'h0) 1) =
        @Pi.single (Fin C₁.card) (fun _ => ℝ) _
          (fun p q => Classical.propDecidable (p = q)) a 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (@Pi.single (Fin N₂) (fun _ => ℝ) _
          (fun p q => Classical.propDecidable (p = q)) (ch[ch.length - 1]'hL) 1) =
        @Pi.single (Fin C₁.card) (fun _ => ℝ) _
          (fun p q => Classical.propDecidable (p = q)) b 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        ι_surf (@Pi.single (Fin N₂) (fun _ => ℝ) _
          (fun p q => Classical.propDecidable (p = q)) u₀ 1) b <
        ι_surf (@Pi.single (Fin N₂) (fun _ => ℝ) _
          (fun p q => Classical.propDecidable (p = q)) u₁ 1) b ∧
        (u₀, u₁) ∈ combDirEdges tris₂) ∧
      (∀ u : Fin N₂,
        ι_surf (@Pi.single (Fin N₂) (fun _ => ℝ) _
          (fun p q => Classical.propDecidable (p = q)) u 1) ∈
          simplexCarrier C₁.card
            (@insert (Fin C₁.card) (Finset (Fin C₁.card))
              (@Finset.instInsert (Fin C₁.card)
                (fun p q => Classical.propDecidable (p = q))) a {b}) ↔ u ∈ ch) ∧
      (∀ e ∈ surf2Edges N₂ F₂_std,
        (∀ u ∈ e,
          ι_surf (@Pi.single (Fin N₂) (fun _ => ℝ) _
            (fun p q => Classical.propDecidable (p = q)) u 1) ∈
            simplexCarrier C₁.card
              (@insert (Fin C₁.card) (Finset (Fin C₁.card))
                (@Finset.instInsert (Fin C₁.card)
                  (fun p q => Classical.propDecidable (p = q))) a {b})) →
        ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
          e = @insert (Fin N₂) (Finset (Fin N₂))
            (@Finset.instInsert (Fin N₂)
              (fun p q => Classical.propDecidable (p = q)))
            (ch[k]'(Nat.lt_of_succ_lt hk)) {ch[k + 1]'hk})
    have hEx : ∃ ch : List (Fin N₂), P_cl ch := by
      refine ⟨ch₀, h0_len, h0_nd, ?_, ?_, ?_, ?_, ?_⟩
      · intro h0; simp only [hPiSingle_cl]; exact h0_first h0
      · intro hL; simp only [hPiSingle_cl]; exact h0_last hL
      · intro k hk; simp only [hPiSingle_cl]; exact h0_step k hk
      · intro u; simp only [hPiSingle_cl, hPair_cl]; exact h0_mem u
      · intro e he; simp only [hPiSingle_cl, hPair_cl]; exact h0_edge e he
    let ch := fc1tpzChCan tris₂ ι_surf a b
    have hch_eq : ch = Classical.choose hEx := by
      dsimp only [ch, fc1tpzChCan]
      exact @dite_eq_left (∃ ch, P_cl ch) (Classical.propDecidable _) hEx _ _ _
    have hSpec : P_cl ch := hch_eq ▸ Classical.choose_spec hEx
    obtain ⟨hch_len, hch_nd, _, _, hch_step_cl, hch_mem_cl, hch_edge_cl⟩ := hSpec
    have hch_step : ∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
        (u₀, u₁) ∈ combDirEdges tris₂ := by
      intro k hk
      have h := hch_step_cl k hk
      simpa only [hPiSingle_cl] using h
    have hch_mem : ∀ u : Fin N₂,
        ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {a, b} ↔ u ∈ ch := by
      intro u
      have h := hch_mem_cl u
      simpa only [hPiSingle_cl, hPair_cl] using h
    have hch_edge : ∀ e ∈ surf2Edges N₂ F₂_std,
        (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {a, b}) →
        ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
          e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} := by
      intro e he hsub
      have hsub' : ∀ u ∈ e,
          ι_surf (@Pi.single (Fin N₂) (fun _ => ℝ) _
            (fun p q => Classical.propDecidable (p = q)) u 1) ∈
            simplexCarrier C₁.card
              (@insert (Fin C₁.card) (Finset (Fin C₁.card))
                (@Finset.instInsert (Fin C₁.card)
                  (fun p q => Classical.propDecidable (p = q))) a {b}) := by
        intro u hu
        simpa only [hPiSingle_cl, hPair_cl] using hsub u hu
      obtain ⟨k, hk, heq⟩ := hch_edge_cl e he hsub'
      rw [hPair_cl] at heq
      exact ⟨k, hk, heq⟩
    let S_ab := Finset.univ.filter (fun u : Fin N₂ => supp u = {a, b})
    have hFinEq : ch.toFinset = insert (cornerOf a) (insert (cornerOf b) S_ab) := by
      ext u
      rw [List.mem_toFinset, ← hch_mem u, (hSuppProps u).2.2 {a, b}]
      simp only [Finset.mem_insert, S_ab, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hsub
        have hcard_ab : ({a, b} : Finset (Fin C₁.card)).card = 2 := Finset.card_pair hab_ne
        have hle2 : (supp u).card ≤ 2 := hcard_ab ▸ Finset.card_le_card hsub
        have hge1 : 1 ≤ (supp u).card := (hSuppProps u).1
        rcases Nat.eq_or_lt_of_le hge1 with h1 | hgt1
        · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1.symm
          have hc_mem : c ∈ ({a, b} : Finset (Fin C₁.card)) :=
            hsub (hc ▸ Finset.mem_singleton_self c)
          rcases Finset.mem_insert.mp hc_mem with rfl | hcb
          · exact Or.inl ((hSuppEqSingle u c).mp hc)
          · rw [Finset.mem_singleton.mp hcb] at hc
            exact Or.inr (Or.inl ((hSuppEqSingle u b).mp hc))
        · have h2 : (supp u).card = 2 := by omega
          exact Or.inr (Or.inr (Finset.eq_of_subset_of_card_le hsub (by omega)))
      · rintro (rfl | rfl | heq)
        · rw [hSuppCorner a]; intro x hx; simp [Finset.mem_singleton.mp hx]
        · rw [hSuppCorner b]; intro x hx; simp [Finset.mem_singleton.mp hx]
        · rw [heq]
    have hb_not : cornerOf b ∉ S_ab := by
      intro hb
      have heq : supp (cornerOf b) = {a, b} := (Finset.mem_filter.mp hb).2
      rw [hSuppCorner b] at heq
      have h12 := congrArg Finset.card heq
      rw [Finset.card_singleton, Finset.card_pair hab_ne] at h12
      omega
    have ha_not : cornerOf a ∉ insert (cornerOf b) S_ab := by
      intro ha
      rcases Finset.mem_insert.mp ha with hab_c | ha_S
      · exact hab_ne (hCorner_inj hab_c)
      · have heq : supp (cornerOf a) = {a, b} := (Finset.mem_filter.mp ha_S).2
        rw [hSuppCorner a] at heq
        have h12 := congrArg Finset.card heq
        rw [Finset.card_singleton, Finset.card_pair hab_ne] at h12
        omega
    have hCardEq : S_ab.card + 2 = ch.length := by
      have hc1 : ch.toFinset.card = ch.length := List.toFinset_card_of_nodup hch_nd
      rw [hFinEq, Finset.card_insert_of_notMem ha_not,
        Finset.card_insert_of_notMem hb_not] at hc1
      omega
    exact ⟨hab_ne, hch_len, hch_nd, hch_step, hch_mem, hch_edge, hCardEq⟩

  
  have hPatchFaceCount : ∀ σ ∈ tris_ori,
      let P_σ := fc1tpPatchTris σ tris₂ ι_surf
      let P_std := P_σ.map dTriFinset
      let V_int := Finset.univ.filter (fun u : Fin N₂ => supp u = dTriFinset σ)
      (∀ u : Fin N₂, u ∈ surf2Verts N₂ P_std ↔ supp u ⊆ dTriFinset σ) ∧
      P_σ.length = 1 + 2 * V_int.card +
        ∑ e₀ ∈ (dTriFinset σ).powersetCard 2,
          (Finset.univ.filter (fun u : Fin N₂ => supp u = e₀)).card := by
    intro σ hσ
    let P_σ := fc1tpPatchTris σ tris₂ ι_surf
    let P_std := P_σ.map dTriFinset
    let V_int := Finset.univ.filter (fun u : Fin N₂ => supp u = dTriFinset σ)
    let E₀_σ := (dTriFinset σ).powersetCard 2
    let S₂ := ∑ e₀ ∈ E₀_σ, (Finset.univ.filter (fun u : Fin N₂ => supp u = e₀)).card
    obtain ⟨_, hDisk, hP_carr, hP_bdry⟩ := hPatchDisk σ hσ
    obtain ⟨hσ12, hσ23, hσ31⟩ := hOri1.2.2.2.1 σ hσ
    have hσ_card : (dTriFinset σ).card = 3 := by
      dsimp only [dTriFinset]
      have hn1 : σ.1 ∉ ({σ.2.1, σ.2.2} : Finset (Fin C₁.card)) := by
        simp [hσ12, hσ31.symm]
      rw [Finset.card_insert_of_notMem hn1, Finset.card_pair hσ23]
    have hPVerts : ∀ u : Fin N₂, u ∈ surf2Verts N₂ P_std ↔ supp u ⊆ dTriFinset σ := by
      intro u
      constructor
      · intro hu
        obtain ⟨f, hf, hu_f⟩ := (Finset.mem_filter.mp hu).2
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hf
        dsimp only [P_σ, fc1tpPatchTris] at hτ
        obtain ⟨_, hτ_dec⟩ := List.mem_filter.mp hτ
        have hτ_all := @of_decide_eq_true _ (Classical.propDecidable _) hτ_dec
        have hu_carr : ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card (dTriFinset σ) := by
          simpa only [hPiSingle_cl] using hτ_all u hu_f
        exact ((hSuppProps u).2.2 (dTriFinset σ)).mp hu_carr
      · intro hsub
        have hu_carr : ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card (dTriFinset σ) :=
          ((hSuppProps u).2.2 (dTriFinset σ)).mpr hsub
        rw [← hP_carr] at hu_carr
        obtain ⟨w_p, hw_p, hw_eq⟩ := hu_carr
        have hw_F2 : w_p ∈ surf2Carrier N₂ F₂_std := by
          obtain ⟨f, hf, hwf⟩ := hw_p
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hf
          have hτ_in : τ ∈ tris₂ := (List.mem_filter.mp hτ).1
          exact ⟨dTriFinset τ, List.mem_map_of_mem hτ_in, hwf⟩
        have hu_F2 : Pi.single u (1 : ℝ) ∈ surf2Carrier N₂ F₂_std := by
          obtain ⟨τ₀, hτ₀, hu_τ₀⟩ := hVertInTri2 u
          exact ⟨dTriFinset τ₀, List.mem_map_of_mem hτ₀, hSingleInSimp u _ hu_τ₀⟩
        have hw_single : w_p = Pi.single u 1 := hInjSurf hw_F2 hu_F2 hw_eq
        rw [hw_single] at hw_p
        obtain ⟨f, hf, huf_carr⟩ := hw_p
        have hu_in_f : u ∈ f := by
          by_contra hunf
          have h0 : (Pi.single u (1 : ℝ) : Fin N₂ → ℝ) u = 0 := huf_carr.2.2 u hunf
          simp at h0
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, f, hf, hu_in_f⟩

    
    let V_P := surf2Verts N₂ P_std
    let V₁ := V_P.filter (fun u => (supp u).card = 1)
    let V₂ := V_P.filter (fun u => (supp u).card = 2)
    let V₃ := V_P.filter (fun u => (supp u).card = 3)
    have hVP_union : V_P = (V₁ ∪ V₂) ∪ V₃ := by
      ext u
      simp only [V₁, V₂, V₃, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hu
        have h1 := (hSuppProps u).1
        have h3 := (hSuppProps u).2.1
        have hcases : (supp u).card = 1 ∨ (supp u).card = 2 ∨ (supp u).card = 3 := by omega
        rcases hcases with hc1 | hc2 | hc3
        · exact Or.inl (Or.inl ⟨hu, hc1⟩)
        · exact Or.inl (Or.inr ⟨hu, hc2⟩)
        · exact Or.inr ⟨hu, hc3⟩
      · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
    have hDisj12 : Disjoint V₁ V₂ := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      have c1 := (Finset.mem_filter.mp h1).2
      have c2 := (Finset.mem_filter.mp h2).2
      omega
    have hDisj12_3 : Disjoint (V₁ ∪ V₂) V₃ := by
      rw [Finset.disjoint_left]
      intro u h12 h3
      have c3 := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have c1 := (Finset.mem_filter.mp h1).2; omega
      · have c2 := (Finset.mem_filter.mp h2).2; omega
    have hV1_eq : V₁ = (dTriFinset σ).image cornerOf := by
      ext u
      simp only [V₁, V_P, Finset.mem_filter, hPVerts, Finset.mem_image]
      constructor
      · rintro ⟨hsub, hc1⟩
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
        have hi_in : i ∈ dTriFinset σ := hsub (hi ▸ Finset.mem_singleton_self i)
        exact ⟨i, hi_in, ((hSuppEqSingle u i).mp hi).symm⟩
      · rintro ⟨i, hi_in, rfl⟩
        rw [hSuppCorner i]
        exact ⟨Finset.singleton_subset_iff.mpr hi_in, Finset.card_singleton i⟩
    have hV1_card : V₁.card = 3 := by
      rw [hV1_eq, Finset.card_image_of_injective _ hCorner_inj, hσ_card]
    have hV2_eq : V₂ = E₀_σ.biUnion (fun e₀ => Finset.univ.filter (fun u => supp u = e₀)) := by
      ext u
      simp only [V₂, V_P, E₀_σ, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard,
        Finset.mem_univ, true_and, hPVerts]
      exact ⟨fun ⟨hsub, hc2⟩ => ⟨supp u, ⟨hsub, hc2⟩, rfl⟩,
        fun ⟨e₀, ⟨hsub, hc2⟩, heq⟩ => ⟨heq ▸ hsub, heq ▸ hc2⟩⟩
    have hV2_card : V₂.card = S₂ := by
      rw [hV2_eq, Finset.card_biUnion]
      intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u h1 h2
      have he1 := (Finset.mem_filter.mp h1).2
      have he2 := (Finset.mem_filter.mp h2).2
      exact hne (he1.symm.trans he2)
    have hV3_eq : V₃ = V_int := by
      ext u
      simp only [V₃, V_P, V_int, Finset.mem_filter, Finset.mem_univ, true_and, hPVerts]
      exact ⟨fun ⟨hsub, hc3⟩ => Finset.eq_of_subset_of_card_le hsub (by omega),
        fun heq => ⟨heq ▸ Finset.Subset.rfl, heq ▸ hσ_card⟩⟩
    have hVP_card : V_P.card = 3 + S₂ + V_int.card := by
      rw [hVP_union, Finset.card_union_of_disjoint hDisj12_3,
        Finset.card_union_of_disjoint hDisj12, hV1_card, hV2_card, hV3_eq]

    
    let B_P := surf2BdryEdges N₂ P_std
    have hBdrySupp : ∀ e ∈ B_P, e.biUnion supp ∈ E₀_σ := by
      intro e he
      obtain ⟨he_edge, a, ha, b, hb, hab, hall⟩ := (hP_bdry e).mp he
      have he_card2 : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
      obtain ⟨u₀, u₁, hu_ne, rfl⟩ := Finset.card_eq_two.mp he_card2
      let U_e := ({u₀, u₁} : Finset (Fin N₂)).biUnion supp
      have hU_sub_ab : U_e ⊆ {a, b} :=
        Finset.biUnion_subset.mpr (fun u hu => ((hSuppProps u).2.2 {a, b}).mp (hall u hu))
      have hab_sub : ({a, b} : Finset (Fin C₁.card)) ⊆ dTriFinset σ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzb
        · exact ha
        · exact (Finset.mem_singleton.mp hzb).symm ▸ hb
      have hU_le2 : U_e.card ≤ 2 :=
        (Finset.card_pair hab) ▸ Finset.card_le_card hU_sub_ab
      have hU_ge1 : 1 ≤ U_e.card :=
        le_trans (hSuppProps u₀).1
          (Finset.card_le_card (Finset.subset_biUnion_of_mem supp (Finset.mem_insert_self u₀ _)))
      have hU_ne1 : U_e.card ≠ 1 := by
        intro hc1
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc1
        have h0 : supp u₀ ⊆ {c} :=
          hc ▸ Finset.subset_biUnion_of_mem supp (Finset.mem_insert_self u₀ _)
        have h1 : supp u₁ ⊆ {c} :=
          hc ▸ Finset.subset_biUnion_of_mem supp
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁))
        exact hu_ne (((hSuppSubSingle u₀ c).mp h0).trans ((hSuppSubSingle u₁ c).mp h1).symm)
      have hU_card2 : U_e.card = 2 := by omega
      exact Finset.mem_powersetCard.mpr ⟨hU_sub_ab.trans hab_sub, hU_card2⟩

    have hBP_biUnion : B_P = E₀_σ.biUnion (fun e₀ => B_P.filter (fun e => e.biUnion supp = e₀)) := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun he => ⟨e.biUnion supp, hBdrySupp e he, he, rfl⟩,
        fun ⟨_, _, he, _⟩ => he⟩
    have hBP_fiber : ∀ e₀ ∈ E₀_σ,
        (B_P.filter (fun e => e.biUnion supp = e₀)).card =
          (Finset.univ.filter (fun u : Fin N₂ => supp u = e₀)).card + 1 := by
      intro e₀ he₀
      obtain ⟨he₀_sub, he₀_card⟩ := Finset.mem_powersetCard.mp he₀
      obtain ⟨p, q, hpq_ne, he₀_pq⟩ := Finset.card_eq_two.mp he₀_card
      have hp_in : p ∈ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin C₁.card)) :=
        he₀_sub (he₀_pq ▸ Finset.mem_insert_self p {q})
      have hq_in : q ∈ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin C₁.card)) :=
        he₀_sub (he₀_pq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
      have hex_pos : ∃ a b : Fin C₁.card,
          (a, b) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] ∧ e₀ = {a, b} := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in hq_in
        rcases hp_in with rfl | rfl | rfl <;> rcases hq_in with rfl | rfl | rfl
        · exact False.elim (hpq_ne rfl)
        · exact ⟨σ.1, σ.2.1, by simp, he₀_pq⟩
        · exact ⟨σ.2.2, σ.1, by simp, he₀_pq.trans (Finset.pair_comm _ _)⟩
        · exact ⟨σ.1, σ.2.1, by simp, he₀_pq.trans (Finset.pair_comm _ _)⟩
        · exact False.elim (hpq_ne rfl)
        · exact ⟨σ.2.1, σ.2.2, by simp, he₀_pq⟩
        · exact ⟨σ.2.2, σ.1, by simp, he₀_pq⟩
        · exact ⟨σ.2.1, σ.2.2, by simp, he₀_pq.trans (Finset.pair_comm _ _)⟩
        · exact False.elim (hpq_ne rfl)
      obtain ⟨a, b, hab_dir, rfl⟩ := hex_pos
      have hab_comb : (a, b) ∈ combDirEdges tris_ori :=
        List.mem_flatMap.mpr ⟨σ, hσ, hab_dir⟩
      obtain ⟨hab_ne, hch_len, hch_nd, hch_step, hch_mem, hch_edge, hch_card⟩ :=
        hChCanSpec a b hab_comb
      let ch := fc1tpzChCan tris₂ ι_surf a b
      have hSegInP : ∀ k : ℕ, ∀ hk : k + 1 < ch.length,
          ∃ τ ∈ P_σ,
            ({ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} : Finset (Fin N₂)) ⊆ dTriFinset τ := by
        intro k hk
        obtain ⟨τ, ⟨hτ_in, hτ_sub, _⟩, _⟩ :=
          ((hPatchChain a b hab_comb ch hch_len hch_nd hch_step hch_mem).2 σ hσ hab_dir).1 k hk
        exact ⟨τ, hτ_in, hτ_sub⟩
      let segFn : Fin (ch.length - 1) → Finset (Fin N₂) := fun k =>
        {ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
         ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)}
      have hSegInj : Function.Injective segFn := by
        intro k₁ k₂ hEq
        by_contra hne
        have hval_ne : k₁.val ≠ k₂.val := fun hv => hne (Fin.ext hv)
        rcases lt_trichotomy k₁.val k₂.val with hlt | hval_eq | hgt
        · have hk1_mem : ch[k₁.val]'(Nat.lt_of_lt_of_le k₁.isLt (Nat.sub_le _ _)) ∈ segFn k₂ := by
            rw [← hEq]; exact Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp hk1_mem with he1 | he2
          · have hidx := (List.Nodup.getElem_inj_iff hch_nd).mp he1
            omega
          · have hidx := (List.Nodup.getElem_inj_iff hch_nd).mp (Finset.mem_singleton.mp he2)
            omega
        · exact hval_ne hval_eq
        · have hk2_mem : ch[k₂.val]'(Nat.lt_of_lt_of_le k₂.isLt (Nat.sub_le _ _)) ∈ segFn k₁ := by
            rw [hEq]; exact Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp hk2_mem with he1 | he2
          · have hidx := (List.Nodup.getElem_inj_iff hch_nd).mp he1
            omega
          · have hidx := (List.Nodup.getElem_inj_iff hch_nd).mp (Finset.mem_singleton.mp he2)
            omega
      have hFiberEq : B_P.filter (fun e => e.biUnion supp = {a, b}) =
          (Finset.univ : Finset (Fin (ch.length - 1))).image segFn := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨heB, he_supp⟩
          have he_P : e ∈ surf2Edges N₂ P_std := (Finset.mem_filter.mp heB).1
          obtain ⟨he_c2, f, hf, he_sub⟩ := (Finset.mem_filter.mp he_P).2
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hf
          have hτ_in : τ ∈ tris₂ := (List.mem_filter.mp hτ).1
          have he_F2 : e ∈ surf2Edges N₂ F₂_std :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_c2, dTriFinset τ,
              List.mem_map_of_mem hτ_in, he_sub⟩
          have hall_ab : ∀ u ∈ e, ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {a, b} := by
            intro u hu
            refine ((hSuppProps u).2.2 {a, b}).mpr ?_
            rw [← he_supp]
            exact Finset.subset_biUnion_of_mem supp hu
          obtain ⟨k, hk, rfl⟩ := hch_edge e he_F2 hall_ab
          exact ⟨⟨k, Nat.lt_sub_of_add_lt hk⟩, rfl⟩
        · rintro ⟨k, rfl⟩
          have hk1 : k.val + 1 < ch.length := Nat.add_lt_of_lt_sub k.isLt
          have hk0 : k.val < ch.length := Nat.lt_of_succ_lt hk1
          have hu_ne : ch[k.val]'hk0 ≠ ch[k.val + 1]'hk1 := by
            intro heq
            have hidx := (List.Nodup.getElem_inj_iff hch_nd).mp heq
            omega
          obtain ⟨τ, hτ, hsub_τ⟩ := hSegInP k.val hk1
          have hseg_edge : segFn k ∈ surf2Edges N₂ P_std :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu_ne,
              dTriFinset τ, List.mem_map_of_mem hτ, hsub_τ⟩
          have ha_σ : a ∈ dTriFinset σ :=
            he₀_sub (Finset.mem_insert_self a {b})
          have hb_σ : b ∈ dTriFinset σ :=
            he₀_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          have hall_seg : ∀ u ∈ segFn k,
              ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {a, b} := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact (hch_mem _).mpr (List.getElem_mem hk0)
            · rw [Finset.mem_singleton.mp hu1]
              exact (hch_mem _).mpr (List.getElem_mem hk1)
          have hseg_B : segFn k ∈ B_P :=
            (hP_bdry (segFn k)).mpr ⟨hseg_edge, a, ha_σ, b, hb_σ, hab_ne, hall_seg⟩
          have hU_c2 : ((segFn k).biUnion supp).card = 2 :=
            (Finset.mem_powersetCard.mp (hBdrySupp (segFn k) hseg_B)).2
          have hU_sub : (segFn k).biUnion supp ⊆ {a, b} :=
            Finset.biUnion_subset.mpr
              (fun u hu => ((hSuppProps u).2.2 {a, b}).mp (hall_seg u hu))
          have hU_eq : (segFn k).biUnion supp = {a, b} :=
            Finset.eq_of_subset_of_card_le hU_sub (by rw [Finset.card_pair hab_ne, hU_c2])
          exact ⟨hseg_B, hU_eq⟩
      rw [hFiberEq, Finset.card_image_of_injective _ hSegInj, Finset.card_fin]
      dsimp only [ch] at hch_len hch_card ⊢
      omega
    have hE0_card : E₀_σ.card = 3 := by
      dsimp only [E₀_σ]
      rw [Finset.card_powersetCard, hσ_card]
      rfl
    have hBP_card : B_P.card = S₂ + 3 := by
      rw [hBP_biUnion, Finset.card_biUnion]
      · rw [Finset.sum_congr rfl hBP_fiber, Finset.sum_add_distrib, Finset.sum_const,
          smul_eq_mul, hE0_card]
      · intro e₁ _ e₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

    have hDC_P : 3 * P_std.length + B_P.card = 2 * (surf2Edges N₂ P_std).card :=
      hSurfDoubleCount N₂ P_std hDisk.2.1 hDisk.2.2.1 hDisk.2.2.2.1
    have hEuler_P : (V_P.card : ℤ) - ((surf2Edges N₂ P_std).card : ℤ) + (P_std.length : ℤ) = 1 :=
      hDisk.2.2.2.2.2.2.2.2
    have hLen_P : P_std.length = P_σ.length := List.length_map _
    refine ⟨hPVerts, ?_⟩
    dsimp only [V_P, B_P, P_std, P_σ, V_int, S₂, E₀_σ] at hVP_card hBP_card hDC_P hEuler_P hLen_P ⊢
    omega

  
  let em_v : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → List (Finset (Fin N')) := fun t =>
    ((fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter
      (fun t' => decide (v₀ ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {v₀})

  have hStarLocal : ∀ t ∈ K.tets,
      (w ∉ zhTetFinset t → em_v t = []) ∧
      (w ∈ zhTetFinset t →
        let g := zhTetFinset t \ {w}
        let I_g := Finset.univ.filter (fun i : Fin C₁.card => vOf i ∈ g)
        (∀ y : {z : Fin K.n // z ∉ C₁}, (∃ g' ∈ em_v t, emb_out y ∈ g') ↔ y.1 ∈ g) ∧
        (∀ u : Fin N₂, (∃ g' ∈ em_v t, vMap u ∈ g') ↔ supp u ⊆ I_g) ∧
        (∀ q₁ q₂ : Fin N', (∃ g'₁ ∈ em_v t, q₁ ∈ g'₁) → (∃ g'₂ ∈ em_v t, q₂ ∈ g'₂) →
          Relation.ReflTransGen (fun a b => ∃ g' ∈ em_v t, a ∈ g' ∧ b ∈ g') q₁ q₂) ∧
        ((I_g.card ≤ 1 → (em_v t).length = 1) ∧
         (∀ hne : I_g.Nonempty, I_g.card = 2 →
            (em_v t).length =
              (fc1tpzChCan tris₂ ι_surf (I_g.min' hne) (I_g.max' hne)).length - 1) ∧
         (I_g.card = 3 →
            ∃ σ ∈ tris_ori, dTriFinset σ = I_g ∧
              (em_v t).length = (fc1tpPatchTris σ tris₂ ι_surf).length))) := by
    intro t ht
    let inC : List (Fin C₁.card) :=
      letI := Classical.propDecidable
      (List.finRange C₁.card).filter (fun i =>
        decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))
    let outC : List {z : Fin K.n // z ∉ C₁} :=
      letI := Classical.propDecidable
      (List.finRange K.n).filterMap (fun w =>
        if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)
    have hInC_def : (letI := Classical.propDecidable
        (List.finRange C₁.card).filter (fun i =>
          decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))) = inC := rfl
    have hOutC_def : (letI := Classical.propDecidable
        (List.finRange K.n).filterMap (fun w =>
          if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)) = outC := rfl
    have hinC_mem : ∀ i : Fin C₁.card, i ∈ inC ↔ vOf i ∈ zhTetFinset t := by
      intro i
      simp [inC, vOf]
    have hinC_nd : inC.Nodup := (List.nodup_finRange C₁.card).filter _
    have hinC_pw : List.Pairwise (· < ·) inC := (List.pairwise_lt_finRange C₁.card).filter _
    have houtC_mem : ∀ y : {z : Fin K.n // z ∉ C₁}, y ∈ outC ↔ y.1 ∈ zhTetFinset t := by
      intro y
      simp only [outC, List.mem_filterMap, List.mem_finRange, true_and]
      constructor
      · rintro ⟨z, hz_opt⟩
        split_ifs at hz_opt with hz
        injection hz_opt with hy_eq
        exact hy_eq ▸ hz.1
      · intro hy
        refine ⟨y.1, ?_⟩
        have hy_and : y.1 ∈ zhTetFinset t ∧ y.1 ∉ C₁ := ⟨hy, y.2⟩
        simp [hy_and]
    have houtC_nd : outC.Nodup := by
      refine (List.nodup_finRange K.n).filterMap ?_
      intro z₁ z₂ y h1 h2
      simp only [Option.mem_def] at h1 h2
      split_ifs at h1 with hz₁
      injection h1 with hy1
      split_ifs at h2 with hz₂
      injection h2 with hy2
      exact (congrArg Subtype.val hy1).trans (congrArg Subtype.val hy2).symm
    have hin_card : inC.length = (zhTetFinset t ∩ C₁).card := by
      have hImg : inC.toFinset.image vOf = zhTetFinset t ∩ C₁ := by
        ext z
        simp only [Finset.mem_image, List.mem_toFinset, hinC_mem, Finset.mem_inter]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨hi, hvOf_mem i⟩
        · rintro ⟨hz_t, hz_c⟩
          exact ⟨C₁.equivFin ⟨z, hz_c⟩, by rwa [hvOf_equiv z hz_c], hvOf_equiv z hz_c⟩
      rw [← List.toFinset_card_of_nodup hinC_nd,
        ← Finset.card_image_of_injective _ hvOf_inj, hImg]
    have hout_card : outC.length = (zhTetFinset t \ C₁).card := by
      have hImg : outC.toFinset.image Subtype.val = zhTetFinset t \ C₁ := by
        ext z
        simp only [Finset.mem_image, List.mem_toFinset, houtC_mem, Finset.mem_sdiff]
        exact ⟨fun ⟨y, hy, hyz⟩ => hyz ▸ ⟨hy, y.2⟩,
          fun ⟨hz_t, hz_nc⟩ => ⟨⟨z, hz_nc⟩, hz_t, rfl⟩⟩
      rw [← List.toFinset_card_of_nodup houtC_nd,
        ← Finset.card_image_of_injective _ Subtype.val_injective, hImg]
    have hLenSum : inC.length + outC.length = 4 := by
      rw [hin_card, hout_card, Finset.card_inter_add_card_sdiff, hCard4_K t ht]
    have hOutPos : 1 ≤ outC.length := by
      by_contra h0
      have hout0 : (zhTetFinset t \ C₁).card = 0 := by omega
      have hsdiff_emp : zhTetFinset t \ C₁ = ∅ := Finset.card_eq_zero.mp hout0
      have hsub_C1 : zhTetFinset t ⊆ C₁ := by
        intro z hz
        by_contra hz_nc
        have hmem : z ∈ zhTetFinset t \ C₁ := Finset.mem_sdiff.mpr ⟨hz, hz_nc⟩
        rw [hsdiff_emp] at hmem
        exact Finset.notMem_empty z hmem
      exact hNoSubX0 t ht (hsub_C1.trans hC1_sub_X0)

    
    have hNotMem : w ∉ zhTetFinset t → em_v t = [] := by
      intro hw_not
      have hx_not_out : x ∉ outC := fun hx_in => hw_not ((houtC_mem x).mp hx_in)
      have hFltNil : (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter
          (fun t' => decide (v₀ ∈ zhTetFinset t')) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t' ht'
        simp only [decide_eq_true_eq]
        intro hv_in
        dsimp only [fc1tpzEmitTet] at ht'
        rw [hInC_def, hOutC_def] at ht'
        rcases hin_eq : inC with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, tl_in⟩⟩⟩⟩ <;>
          rcases hout_eq : outC with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, _ | ⟨y₄, tl_out⟩⟩⟩⟩⟩
        all_goals rw [hin_eq, hout_eq] at ht'
        all_goals try exact List.not_mem_nil ht'
        · rw [hMapVOpt t.1, hMapVOpt t.2.1, hMapVOpt t.2.2.1, hMapVOpt t.2.2.2] at ht'
          rcases List.mem_singleton.mp ht' with rfl
          have himg : v₀ ∈ (zhTetFinset t).image mapV := by
            simpa [zhTetFinset, Finset.image_insert] using hv_in
          obtain ⟨z, hz_t, hz_eq⟩ := Finset.mem_image.mp himg
          rw [← hmapV_w] at hz_eq
          exact hw_not (hmapV_inj hz_eq ▸ hz_t)
        · rw [hMapVOpt t.1, hMapVOpt t.2.1, hMapVOpt t.2.2.1, hMapVOpt t.2.2.2] at ht'
          rcases List.mem_singleton.mp ht' with rfl
          have himg : v₀ ∈ (zhTetFinset t).image mapV := by
            simpa [zhTetFinset, Finset.image_insert] using hv_in
          obtain ⟨z, hz_t, hz_eq⟩ := Finset.mem_image.mp himg
          rw [← hmapV_w] at hz_eq
          exact hw_not (hmapV_inj hz_eq ▸ hz_t)
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht'
          dsimp only [zhTetFinset] at hv_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
          rcases hv_in with hv0 | hv1 | hv2 | hv3
          · by_cases hori : zhTetHasOrientedFace t y₁.1 (C₁.equivFin.symm i₀).1
                (C₁.equivFin.symm i₁).1 = true
            · simp only [hori, ↓reduceIte] at hv0
              exact hx_not_out (hout_eq ▸ by simp [hemb_inj hv0])
            · simp only [hori, Bool.false_eq_true, ↓reduceIte] at hv0
              exact hx_not_out (hout_eq ▸ by simp [hemb_inj hv0])
          · by_cases hori : zhTetHasOrientedFace t y₁.1 (C₁.equivFin.symm i₀).1
                (C₁.equivFin.symm i₁).1 = true
            · simp only [hori, ↓reduceIte] at hv1
              exact hx_not_out (hout_eq ▸ by simp [hemb_inj hv1])
            · simp only [hori, Bool.false_eq_true, ↓reduceIte] at hv1
              exact hx_not_out (hout_eq ▸ by simp [hemb_inj hv1])
          · exact hemb_ne_vMap x _ hv2
          · exact hemb_ne_vMap x _ hv3
        · dsimp only at ht'
          revert ht'
          generalize tris_ori.find? _ = opt_σ
          cases opt_σ
          · intro ht'; cases ht'
          · rename_i σ
            intro ht'
            obtain ⟨τ, _, ht'_eq⟩ := List.mem_map.mp ht'
            by_cases hori : zhTetHasOrientedFace t (C₁.equivFin.symm σ.1).1
                (C₁.equivFin.symm σ.2.1).1 (C₁.equivFin.symm σ.2.2).1 = true
            · simp only [hori, ↓reduceIte] at ht'_eq
              rw [← ht'_eq] at hv_in
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in
              rcases hv_in with h0 | h1 | h2 | h3
              · exact hx_not_out (hout_eq ▸ List.mem_singleton.mpr (hemb_inj h0))
              · exact hemb_ne_vMap x _ h1
              · exact hemb_ne_vMap x _ h2
              · exact hemb_ne_vMap x _ h3
            · simp only [hori, Bool.false_eq_true, ↓reduceIte] at ht'_eq
              rw [← ht'_eq] at hv_in
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in
              rcases hv_in with h0 | h1 | h2 | h3
              · exact hx_not_out (hout_eq ▸ List.mem_singleton.mpr (hemb_inj h0))
              · exact hemb_ne_vMap x _ h1
              · exact hemb_ne_vMap x _ h2
              · exact hemb_ne_vMap x _ h3
      dsimp only [em_v]
      rw [hFltNil]
      rfl

    
    refine ⟨hNotMem, ?_⟩
    intro hw_in g I_g
    have hIg_eq : I_g = inC.toFinset := by
      ext i
      simp only [I_g, g, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_singleton, List.mem_toFinset, hinC_mem]
      exact ⟨fun h => h.1, fun h => ⟨h, fun hvw => x.2 (by
        have hw_c : w ∈ C₁ := hvw ▸ hvOf_mem i
        exact hw_c)⟩⟩
    have hIg_card : I_g.card = inC.length := by
      rw [hIg_eq, List.toFinset_card_of_nodup hinC_nd]
    have hx_outC : x ∈ outC := (houtC_mem x).mpr hw_in
    have hy_g_iff : ∀ y : {z : Fin K.n // z ∉ C₁}, y.1 ∈ g ↔ (y ∈ outC ∧ y ≠ x) := by
      intro y
      simp only [g, Finset.mem_sdiff, Finset.mem_singleton, houtC_mem]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hyx => h2 (congrArg Subtype.val hyx)⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun hyw => h2 (Subtype.ext hyw)⟩⟩

    
    have hCase01 : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
        [(mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2)] →
        em_v t = [g.image mapV] := by
      intro hEmit
      dsimp only [em_v]
      rw [hEmit]
      let t'₀ := (mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2)
      have ht'₀_set : zhTetFinset t'₀ = (zhTetFinset t).image mapV := by
        ext q; simp [t'₀, zhTetFinset]
      have hv₀_mem : v₀ ∈ zhTetFinset t'₀ := by
        rw [ht'₀_set, ← hmapV_w]
        exact Finset.mem_image_of_mem mapV hw_in
      have hsdiff_eq : zhTetFinset t'₀ \ {v₀} = g.image mapV := by
        ext q
        simp only [ht'₀_set, ← hmapV_w, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image,
          g]
        constructor
        · rintro ⟨⟨z, hzt, rfl⟩, hne⟩
          exact ⟨z, ⟨hzt, fun hzw => hne (congrArg mapV hzw)⟩, rfl⟩
        · rintro ⟨z, ⟨hzt, hne⟩, rfl⟩
          exact ⟨⟨z, hzt, rfl⟩, fun hm => hne (hmapV_inj hm)⟩
      simp [t'₀, hv₀_mem, hsdiff_eq]

    have hInLe3 : inC.length ≤ 3 := by omega
    rcases hin_eq : inC with _ | ⟨a₀, _ | ⟨b₀, _ | ⟨c₀, tl_in⟩⟩⟩
    · 
      have hout4 : outC.length = 4 := by rw [hin_eq] at hLenSum; simpa using hLenSum
      rcases hout_eq : outC with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, tl_out⟩⟩⟩⟩
      · rw [hout_eq] at hout4; cases hout4
      · rw [hout_eq] at hout4; cases hout4
      · rw [hout_eq] at hout4; cases hout4
      · rw [hout_eq] at hout4; cases hout4
      · have htl_nil : tl_out = [] := by
          rw [hout_eq] at hout4
          cases tl_out
          · rfl
          · simp only [List.length_cons] at hout4; omega
        subst htl_nil
        have hEmit : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
            [(mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2)] := by
          dsimp only [fc1tpzEmitTet]
          rw [hInC_def, hOutC_def, hin_eq, hout_eq,
            hMapVOpt t.1, hMapVOpt t.2.1, hMapVOpt t.2.2.1, hMapVOpt t.2.2.2]
        have hem_eq : em_v t = [g.image mapV] := hCase01 hEmit
        have hIg_emp : I_g = ∅ := by rw [hIg_eq, hin_eq]; rfl
        have hIg_c0 : I_g.card = 0 := by rw [hIg_emp]; rfl
        refine ⟨?_, ?_, ?_, ⟨fun _ => by rw [hem_eq]; rfl,
          fun _ h2 => by omega, fun h3 => by omega⟩⟩
        · intro y
          rw [hem_eq]
          simp only [List.mem_singleton, exists_eq_left, ← hmapV_out y.1 y.2,
            Finset.mem_image, hmapV_inj.eq_iff, exists_eq_right]
        · intro u
          rw [hem_eq, hIg_emp]
          simp only [List.mem_singleton, exists_eq_left, Finset.subset_empty]
          constructor
          · intro hmem
            obtain ⟨z, hz_g, hz_eq⟩ := Finset.mem_image.mp hmem
            by_cases hz_c : z ∈ C₁
            · have hi_in : C₁.equivFin ⟨z, hz_c⟩ ∈ inC :=
                (hinC_mem _).mpr (by rw [hvOf_equiv z hz_c]; exact (Finset.mem_sdiff.mp hz_g).1)
              rw [hin_eq] at hi_in
              cases hi_in
            · rw [hmapV_out z hz_c] at hz_eq
              exact False.elim (hemb_ne_vMap ⟨z, hz_c⟩ u hz_eq)
          · intro hemp
            have h1 := (hSuppProps u).1
            rw [hemp] at h1
            simp at h1
        · intro q₁ q₂ ⟨g₁, hg₁, hq₁⟩ ⟨g₂, hg₂, hq₂⟩
          rw [hem_eq] at hg₁ hg₂ ⊢
          rcases List.mem_singleton.mp hg₁ with rfl
          rcases List.mem_singleton.mp hg₂ with rfl
          exact Relation.ReflTransGen.single ⟨g.image mapV, List.mem_singleton_self _, hq₁, hq₂⟩
    · 
      have hout3 : outC.length = 3 := by
        rw [hin_eq] at hLenSum; simp only [List.length_cons, List.length_nil] at hLenSum; omega
      rcases hout_eq : outC with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, tl_out⟩⟩⟩
      · rw [hout_eq] at hout3; cases hout3
      · rw [hout_eq] at hout3; cases hout3
      · rw [hout_eq] at hout3; cases hout3
      · have htl_nil : tl_out = [] := by
          rw [hout_eq] at hout3
          cases tl_out
          · rfl
          · simp only [List.length_cons] at hout3; omega
        subst htl_nil
        have hEmit : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
            [(mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2)] := by
          dsimp only [fc1tpzEmitTet]
          rw [hInC_def, hOutC_def, hin_eq, hout_eq,
            hMapVOpt t.1, hMapVOpt t.2.1, hMapVOpt t.2.2.1, hMapVOpt t.2.2.2]
        have hem_eq : em_v t = [g.image mapV] := hCase01 hEmit
        have hIg_sing : I_g = {a₀} := by rw [hIg_eq, hin_eq]; simp
        have hIg_c1 : I_g.card = 1 := by rw [hIg_sing]; rfl
        refine ⟨?_, ?_, ?_, ⟨fun _ => by rw [hem_eq]; rfl,
          fun _ h2 => by omega, fun h3 => by omega⟩⟩
        · intro y
          rw [hem_eq]
          simp only [List.mem_singleton, exists_eq_left, ← hmapV_out y.1 y.2,
            Finset.mem_image, hmapV_inj.eq_iff, exists_eq_right]
        · intro u
          rw [hem_eq, hIg_sing, hSuppSubSingle u a₀]
          simp only [List.mem_singleton, exists_eq_left]
          constructor
          · intro hmem
            obtain ⟨z, hz_g, hz_eq⟩ := Finset.mem_image.mp hmem
            by_cases hz_c : z ∈ C₁
            · rw [hmapV_in z hz_c] at hz_eq
              have hi_in : C₁.equivFin ⟨z, hz_c⟩ ∈ I_g := by
                rw [hIg_eq, List.mem_toFinset, hinC_mem, hvOf_equiv z hz_c]
                exact (Finset.mem_sdiff.mp hz_g).1
              rw [hIg_sing, Finset.mem_singleton] at hi_in
              rw [hi_in] at hz_eq
              exact (hvMap_inj hz_eq).symm
            · rw [hmapV_out z hz_c] at hz_eq
              exact False.elim (hemb_ne_vMap ⟨z, hz_c⟩ u hz_eq)
          · rintro rfl
            have ha₀_g : vOf a₀ ∈ g := by
              have ha₀_Ig : a₀ ∈ I_g := by rw [hIg_sing]; exact Finset.mem_singleton_self a₀
              exact (Finset.mem_filter.mp ha₀_Ig).2
            refine Finset.mem_image.mpr ⟨vOf a₀, ha₀_g, ?_⟩
            rw [hmapV_in (vOf a₀) (hvOf_mem a₀), hequiv_vOf a₀]
        · intro q₁ q₂ ⟨g₁, hg₁, hq₁⟩ ⟨g₂, hg₂, hq₂⟩
          rw [hem_eq] at hg₁ hg₂ ⊢
          rcases List.mem_singleton.mp hg₁ with rfl
          rcases List.mem_singleton.mp hg₂ with rfl
          exact Relation.ReflTransGen.single ⟨g.image mapV, List.mem_singleton_self _, hq₁, hq₂⟩
    · 
      have hout2 : outC.length = 2 := by
        rw [hin_eq] at hLenSum; simp only [List.length_cons, List.length_nil] at hLenSum; omega
      rcases hout_eq : outC with _ | ⟨x_a, _ | ⟨x_b, tl_out⟩⟩
      · rw [hout_eq] at hout2; cases hout2
      · rw [hout_eq] at hout2; cases hout2
      · have htl_nil : tl_out = [] := by
          rw [hout_eq] at hout2
          cases tl_out
          · rfl
          · simp only [List.length_cons] at hout2; omega
        subst htl_nil
        have hab_lt : a₀ < b₀ := by
          rw [hin_eq] at hinC_pw
          exact (List.pairwise_cons.mp hinC_pw).1 b₀ (List.mem_singleton_self b₀)
        have hab_ne : a₀ ≠ b₀ := ne_of_lt hab_lt
        have hIg_pair : I_g = {a₀, b₀} := by rw [hIg_eq, hin_eq]; simp
        have hIg_c2 : I_g.card = 2 := by rw [hIg_pair, Finset.card_pair hab_ne]
        have hab_comb : (a₀, b₀) ∈ combDirEdges tris_ori := by
          have ha_t : vOf a₀ ∈ zhTetFinset t :=
            (hinC_mem a₀).mp (by simp [hin_eq])
          have hb_t : vOf b₀ ∈ zhTetFinset t :=
            (hinC_mem b₀).mp (by simp [hin_eq])
          let e_K : Finset (Fin K.n) := {vOf a₀, vOf b₀}
          have heK_c2 : e_K.card = 2 := Finset.card_pair (hvOf_inj.ne hab_ne)
          have heK_C1 : e_K ⊆ C₁ := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzb
            · exact hvOf_mem a₀
            · exact (Finset.mem_singleton.mp hzb).symm ▸ hvOf_mem b₀
          have heK_t : e_K ⊆ zhTetFinset t := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzb
            · exact ha_t
            · exact (Finset.mem_singleton.mp hzb).symm ▸ hb_t
          have heK_edge : e_K ∈ surf2Edges K.n F₁ := hFullE1 e_K heK_c2 heK_C1 ⟨t, ht, heK_t⟩
          obtain ⟨_, f, hf_F1, heK_sub⟩ := (Finset.mem_filter.mp heK_edge).2
          obtain ⟨σ, hσ, rfl⟩ := (hF1_iff f).mp hf_F1
          have ha_f : vOf a₀ ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) :=
            heK_sub (Finset.mem_insert_self _ _)
          have hb_f : vOf b₀ ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) :=
            heK_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          simp only [Finset.mem_insert, Finset.mem_singleton, hvOf_inj.eq_iff] at ha_f hb_f
          rcases ha_f with rfl | rfl | rfl <;> rcases hb_f with rfl | rfl | rfl
          · exact False.elim (hab_ne rfl)
          · exact List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩
          · exact hOri1.2.2.2.2.2.1 (σ.2.2, σ.1) (List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩)
          · exact hOri1.2.2.2.2.2.1 (σ.1, σ.2.1) (List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩)
          · exact False.elim (hab_ne rfl)
          · exact List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩
          · exact List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩
          · exact hOri1.2.2.2.2.2.1 (σ.2.1, σ.2.2) (List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩)
          · exact False.elim (hab_ne rfl)
        obtain ⟨_, hch_len, hch_nd, _, hch_mem, _, _⟩ := hChCanSpec a₀ b₀ hab_comb
        let ch := fc1tpzChCan tris₂ ι_surf a₀ b₀
        have hch_len' : 2 ≤ ch.length := hch_len
        have hxab_ne : x_a ≠ x_b := by
          rw [hout_eq] at houtC_nd
          simpa using (List.nodup_cons.mp houtC_nd).1
        have hx_in_pair : x = x_a ∨ x = x_b := by
          rw [hout_eq] at hx_outC
          simpa using hx_outC
        let x_oth : {z : Fin K.n // z ∉ C₁} := if x = x_a then x_b else x_a
        have hx_oth_ne : x_oth ≠ x := by
          dsimp only [x_oth]
          rcases hx_in_pair with hxa | hxb
          · simp only [hxa, ↓reduceIte]; exact hxab_ne.symm
          · have hne : ¬ (x = x_a) := by rw [hxb]; exact hxab_ne.symm
            simp only [hne, ↓reduceIte]; rw [hxb]; exact hxab_ne
        have hPairOut : ({emb_out x_a, emb_out x_b} : Finset (Fin N')) =
            {v₀, emb_out x_oth} := by
          change ({emb_out x_a, emb_out x_b} : Finset (Fin N')) = {emb_out x, emb_out x_oth}
          dsimp only [x_oth]
          rcases hx_in_pair with hxa | hxb
          · simp only [hxa, ↓reduceIte]
          · have hne : ¬ (x = x_a) := by rw [hxb]; exact hxab_ne.symm
            simp only [hne, ↓reduceIte]; rw [hxb]; exact Finset.pair_comm _ _
        have hem_eq : em_v t = (List.finRange (ch.length - 1)).map (fun k =>
            ({emb_out x_oth,
              vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
              vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))} : Finset (Fin N'))) := by
          have h_tet : ∀ (w₀ w₁ : {z : Fin K.n // z ∉ C₁}) (u₀ u₁ : Fin N₂),
              ({emb_out w₀, emb_out w₁} : Finset (Fin N')) = {v₀, emb_out x_oth} →
              v₀ ∈ zhTetFinset (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁) ∧
              zhTetFinset (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁) \ {v₀} =
                {emb_out x_oth, vMap u₀, vMap u₁} := by
            intro w₀ w₁ u₀ u₁ hpair
            have hset : zhTetFinset (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁) =
                insert v₀ {emb_out x_oth, vMap u₀, vMap u₁} := by
              change ({emb_out w₀, emb_out w₁, vMap u₀, vMap u₁} : Finset (Fin N')) =
                {v₀, emb_out x_oth, vMap u₀, vMap u₁}
              rw [hQuadUnion, hpair, ← hQuadUnion]
            refine ⟨hset ▸ Finset.mem_insert_self _ _, ?_⟩
            rw [hset, Finset.sdiff_singleton_eq_erase, Finset.erase_insert]
            intro hv_in
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
            rcases hv_in with h0 | h1 | h2
            · exact hx_oth_ne (hemb_inj h0).symm
            · exact hemb_ne_vMap x _ h1
            · exact hemb_ne_vMap x _ h2
          dsimp only [em_v, fc1tpzEmitTet]
          rw [hInC_def, hOutC_def, hin_eq, hout_eq]
          dsimp only
          rw [List.filter_eq_self.mpr, List.map_map]
          · refine List.map_congr_left fun k _ => ?_
            dsimp only [Function.comp_apply]
            refine (h_tet _ _ _ _ ?_).2
            by_cases hori : zhTetHasOrientedFace t x_b.1 (C₁.equivFin.symm a₀).1
                (C₁.equivFin.symm b₀).1 = true
            · simp only [hori, ↓reduceIte]; exact hPairOut
            · simp only [hori, Bool.false_eq_true, ↓reduceIte]
              rw [Finset.pair_comm]; exact hPairOut
          · intro t' ht'
            obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht'
            rw [decide_eq_true_eq]
            refine (h_tet _ _ _ _ ?_).1
            by_cases hori : zhTetHasOrientedFace t x_b.1 (C₁.equivFin.symm a₀).1
                (C₁.equivFin.symm b₀).1 = true
            · simp only [hori, ↓reduceIte]; exact hPairOut
            · simp only [hori, Bool.false_eq_true, ↓reduceIte]
              rw [Finset.pair_comm]; exact hPairOut

        have hk0 : Fin (ch.length - 1) := ⟨0, by omega⟩
        refine ⟨?_, ?_, ?_, ⟨fun hle1 => by omega, fun hne _ => ?_, fun h3 => by omega⟩⟩
        · intro y
          rw [hem_eq, hy_g_iff y, hout_eq]
          constructor
          · rintro ⟨g', hg', hy_g'⟩
            obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_g'
            rcases hy_g' with hy0 | hy1 | hy2
            · have hy_eq : y = x_oth := hemb_inj hy0
              rw [hy_eq]
              refine ⟨?_, hx_oth_ne⟩
              by_cases hxa : x = x_a <;> simp [x_oth, hxa]
            · exact False.elim (hemb_ne_vMap y _ hy1)
            · exact False.elim (hemb_ne_vMap y _ hy2)
          · rintro ⟨hy_in, hy_nx⟩
            have hy_oth : y = x_oth := by
              dsimp only [x_oth]
              rcases hx_in_pair with rfl | rfl
              · simp only [↓reduceIte]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy_in
                rcases hy_in with rfl | rfl
                · exact False.elim (hy_nx rfl)
                · rfl
              · simp only [hxab_ne.symm, ↓reduceIte]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy_in
                rcases hy_in with rfl | rfl
                · rfl
                · exact False.elim (hy_nx rfl)
            rw [hy_oth]
            exact ⟨_, List.mem_map_of_mem (List.mem_finRange hk0),
              Finset.mem_insert_self _ _⟩
        · intro u
          rw [hem_eq, hIg_pair, ← (hSuppProps u).2.2 {a₀, b₀}, hch_mem u]
          constructor
          · rintro ⟨g', hg', hu_g'⟩
            obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_g'
            rcases hu_g' with hu0 | hu1 | hu2
            · exact False.elim (hemb_ne_vMap x_oth u hu0.symm)
            · rw [hvMap_inj hu1]; exact List.getElem_mem _
            · rw [hvMap_inj hu2]; exact List.getElem_mem _
          · intro hu_ch
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu_ch
            by_cases hlt : idx + 1 < ch.length
            · let k : Fin (ch.length - 1) := ⟨idx, Nat.lt_sub_of_add_lt hlt⟩
              exact ⟨_, List.mem_map_of_mem (List.mem_finRange k),
                Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
            · have hidx' : idx < ch.length := hidx
              let k : Fin (ch.length - 1) := ⟨ch.length - 2, by omega⟩
              have hk_idx : k.val + 1 = idx := by
                change ch.length - 2 + 1 = idx
                omega
              refine ⟨_, List.mem_map_of_mem (List.mem_finRange k),
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_))⟩
              congr 2
              exact hk_idx.symm
        · intro q₁ q₂ ⟨g₁, hg₁, hq₁⟩ ⟨g₂, hg₂, hq₂⟩
          have ha₁ : emb_out x_oth ∈ g₁ := by
            rw [hem_eq] at hg₁
            obtain ⟨k₁, _, rfl⟩ := List.mem_map.mp hg₁
            exact Finset.mem_insert_self _ _
          have ha₂ : emb_out x_oth ∈ g₂ := by
            rw [hem_eq] at hg₂
            obtain ⟨k₂, _, rfl⟩ := List.mem_map.mp hg₂
            exact Finset.mem_insert_self _ _
          exact (Relation.ReflTransGen.single ⟨g₁, hg₁, hq₁, ha₁⟩).tail ⟨g₂, hg₂, ha₂, hq₂⟩
        · have hmin_eq : I_g.min' hne = a₀ := by
            apply le_antisymm
            · exact Finset.min'_le I_g a₀ (hIg_pair ▸ Finset.mem_insert_self a₀ {b₀})
            · refine Finset.le_min' I_g hne a₀ (fun j hj => ?_)
              rw [hIg_pair] at hj
              rcases Finset.mem_insert.mp hj with rfl | hjb
              · exact le_rfl
              · rw [Finset.mem_singleton.mp hjb]; exact le_of_lt hab_lt
          have hmax_eq : I_g.max' hne = b₀ := by
            apply le_antisymm
            · refine Finset.max'_le I_g hne b₀ (fun j hj => ?_)
              rw [hIg_pair] at hj
              rcases Finset.mem_insert.mp hj with rfl | hjb
              · exact le_of_lt hab_lt
              · rw [Finset.mem_singleton.mp hjb]
            · exact Finset.le_max' I_g b₀
                (hIg_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀))
          rw [hem_eq, List.length_map, List.length_finRange, hmin_eq, hmax_eq]
    · 
      have hin_nil : tl_in = [] := by
        rw [hin_eq] at hInLe3
        cases tl_in
        · rfl
        · simp only [List.length_cons] at hInLe3; omega
      subst hin_nil
      have hout1 : outC.length = 1 := by
        rw [hin_eq] at hLenSum; simp only [List.length_cons, List.length_nil] at hLenSum; omega
      rcases hout_eq : outC with _ | ⟨x_w, tl_out⟩
      · rw [hout_eq] at hout1; cases hout1
      · have htl_nil : tl_out = [] := by
          rw [hout_eq] at hout1
          cases tl_out
          · rfl
          · simp only [List.length_cons] at hout1; omega
        subst htl_nil
        have hout_single : outC = [x] := by
          have hxw_eq : x_w = x := by
            rw [hout_eq] at hx_outC
            exact (List.mem_singleton.mp hx_outC).symm
          rw [hout_eq, hxw_eq]
        have hIg_tri : I_g = {a₀, b₀, c₀} := by rw [hIg_eq, hin_eq]; simp
        have hIg_c3 : I_g.card = 3 := by rw [hIg_card, hin_eq]; rfl
        have hex_σ : ∃ σ₀ ∈ tris_ori, dTriFinset σ₀ = I_g := by
          let f_K := I_g.image vOf
          have hfK_c3 : f_K.card = 3 := by
            rw [Finset.card_image_of_injective _ hvOf_inj, hIg_c3]
          have hfK_C1 : f_K ⊆ C₁ := by
            intro z hz
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
            exact hvOf_mem i
          have hfK_t : f_K ⊆ zhTetFinset t := by
            intro z hz
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).2).1
          have hfK_F1 : f_K ∈ F₁ := hFullF1 f_K hfK_c3 hfK_C1 ⟨t, ht, hfK_t⟩
          obtain ⟨σ₀, hσ₀, hfK_eq⟩ := (hF1_iff f_K).mp hfK_F1
          have hImg_eq : I_g.image vOf = (dTriFinset σ₀).image vOf := by
            rw [show f_K = I_g.image vOf from rfl] at hfK_eq
            simpa [dTriFinset] using hfK_eq
          exact ⟨σ₀, hσ₀, (Finset.image_injective hvOf_inj hImg_eq).symm⟩
        obtain ⟨σ₀, hσ₀_in, hσ₀_set⟩ := hex_σ
        let p_tri : CombTri C₁.card → Bool :=
          letI := Classical.propDecidable
          fun σ => decide (dTriFinset σ = ({a₀, b₀, c₀} : Finset (Fin C₁.card)))
        have hp_σ₀ : p_tri σ₀ = true := by
          dsimp only [p_tri]
          refine @decide_eq_true _ (Classical.propDecidable _) ?_
          ext z
          have hz := Finset.ext_iff.mp (hσ₀_set.trans hIg_tri) z
          simpa using hz
        have hFindSome : (tris_ori.find? p_tri).isSome = true :=
          List.find?_isSome.mpr ⟨σ₀, hσ₀_in, hp_σ₀⟩
        obtain ⟨σ, hσ_find⟩ := Option.isSome_iff_exists.mp hFindSome
        have hσ_in : σ ∈ tris_ori := List.mem_of_find?_eq_some hσ_find
        have hσ_set : dTriFinset σ = I_g := by
          have hp : p_tri σ = true := List.find?_some hσ_find
          dsimp only [p_tri] at hp
          have hraw := @of_decide_eq_true _ (Classical.propDecidable _) hp
          ext z
          have hz := Finset.ext_iff.mp hraw z
          have hz2 := Finset.ext_iff.mp hIg_tri z
          simpa [hz2] using hz
        let P_σ := fc1tpPatchTris σ tris₂ ι_surf
        let P_std := P_σ.map dTriFinset
        have hem_eq : em_v t = P_std.map (fun f => f.image vMap) := by
          dsimp only [em_v, fc1tpzEmitTet]
          rw [hInC_def, hOutC_def, hin_eq, hout_single]
          dsimp only
          rw [show (tris_ori.find? (letI := Classical.propDecidable
            fun σ => decide (dTriFinset σ = ({a₀, b₀, c₀} : Finset (Fin C₁.card))))) =
            tris_ori.find? p_tri from rfl, hσ_find]
          dsimp only
          rw [List.filter_eq_self.mpr, List.map_map, List.map_map]
          · refine List.map_congr_left fun τ _ => ?_
            dsimp only [Function.comp_apply]
            have h_er : ∀ (t' : Fin N' × Fin N' × Fin N' × Fin N'),
                zhTetFinset t' = insert v₀ ((dTriFinset τ).image vMap) →
                zhTetFinset t' \ {v₀} = (dTriFinset τ).image vMap := by
              intro t' hset
              rw [hset, Finset.sdiff_singleton_eq_erase, Finset.erase_insert]
              intro hv_in
              obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp hv_in
              exact hemb_ne_vMap x u hu_eq.symm
            refine h_er _ ?_
            have h_img_τ : insert v₀ ((dTriFinset τ).image vMap) =
                ({v₀, vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin N')) := by
              simp [dTriFinset]
            by_cases hori : zhTetHasOrientedFace t (C₁.equivFin.symm σ.1).1
                (C₁.equivFin.symm σ.2.1).1 (C₁.equivFin.symm σ.2.2).1 = true
            · simp only [hori, ↓reduceIte]
              rw [h_img_τ]; rfl
            · simp only [hori, Bool.false_eq_true, ↓reduceIte]
              rw [h_img_τ]
              change ({v₀, vMap τ.1, vMap τ.2.2, vMap τ.2.1} : Finset (Fin N')) = _
              exact hQuadSwap34 _ _ _ _
          · intro t' ht'
            obtain ⟨τ, _, rfl⟩ := List.mem_map.mp ht'
            rw [decide_eq_true_eq]
            by_cases hori : zhTetHasOrientedFace t (C₁.equivFin.symm σ.1).1
                (C₁.equivFin.symm σ.2.1).1 (C₁.equivFin.symm σ.2.2).1 = true
            · simp [hori, zhTetFinset, v₀]
            · simp [hori, zhTetFinset, v₀]

        refine ⟨?_, ?_, ?_, ⟨fun hle1 => by omega, fun _ h2 => by omega,
          fun _ => ⟨σ, hσ_in, hσ_set, by rw [hem_eq, List.length_map, List.length_map]⟩⟩⟩
        · intro y
          rw [hem_eq, hy_g_iff y, hout_single]
          constructor
          · rintro ⟨g', hg', hy_g'⟩
            obtain ⟨f, _, rfl⟩ := List.mem_map.mp hg'
            obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp hy_g'
            exact False.elim (hemb_ne_vMap y u hu_eq.symm)
          · rintro ⟨hy_in, hy_nx⟩
            exact False.elim (hy_nx (List.mem_singleton.mp hy_in))
        · intro u
          rw [hem_eq, ← hσ_set, ← (hPatchFaceCount σ hσ_in).1 u]
          simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨g', hg', hu_g'⟩
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg'
            obtain ⟨u', hu'_f, hu'_eq⟩ := Finset.mem_image.mp hu_g'
            rw [hvMap_inj hu'_eq] at hu'_f
            exact ⟨f, hf, hu'_f⟩
          · rintro ⟨f, hf, hu_f⟩
            exact ⟨f.image vMap, List.mem_map_of_mem hf, Finset.mem_image_of_mem vMap hu_f⟩
        · intro q₁ q₂ ⟨g₁, hg₁, hq₁⟩ ⟨g₂, hg₂, hq₂⟩
          rw [hem_eq] at hg₁ hg₂
          obtain ⟨f₁, hf₁, rfl⟩ := List.mem_map.mp hg₁
          obtain ⟨f₂, hf₂, rfl⟩ := List.mem_map.mp hg₂
          obtain ⟨u₁, hu₁_f, rfl⟩ := Finset.mem_image.mp hq₁
          obtain ⟨u₂, hu₂_f, rfl⟩ := Finset.mem_image.mp hq₂
          have hDisk_σ := (hPatchDisk σ hσ_in).2.1
          have hConnP := hDisk_σ.2.2.2.2.2.1
          have hu₁_V : u₁ ∈ surf2Verts N₂ P_std :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, f₁, hf₁, hu₁_f⟩
          have hu₂_V : u₂ ∈ surf2Verts N₂ P_std :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, f₂, hf₂, hu₂_f⟩
          have hWalk := hConnP.2 u₁ hu₁_V u₂ hu₂_V
          refine Relation.ReflTransGen.head_induction_on hWalk
            Relation.ReflTransGen.refl (fun hstep _ ih => ?_)
          obtain ⟨f, hf, ha, hb⟩ := hstep
          have hstep' : ∃ g' ∈ em_v t, vMap _ ∈ g' ∧ vMap _ ∈ g' :=
            ⟨f.image vMap, hem_eq ▸ List.mem_map_of_mem hf,
              Finset.mem_image_of_mem vMap ha, Finset.mem_image_of_mem vMap hb⟩
          exact (Relation.ReflTransGen.single hstep').trans ih

  
  have hInt_w : ∀ f : Finset (Fin K.n), K.isBdryFace f → w ∉ f := by
    intro f hf_bdry hw_f
    have hLen1 : (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 := hf_bdry.2
    have hNe : K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) ≠ [] := by
      intro hNil; rw [hNil] at hLen1; cases hLen1
    obtain ⟨t_b, ht_b_flt⟩ := List.exists_mem_of_ne_nil _ hNe
    obtain ⟨ht_b, hf_sub_dec⟩ := List.mem_filter.mp ht_b_flt
    have hf_sub : f ⊆ zhTetFinset t_b := of_decide_eq_true hf_sub_dec
    have hf_disj : ∀ z ∈ f, z ∉ C₁ := by
      intro z hz_f hz_c
      have hne_X0 : (zhTetFinset t_b ∩ X₀).Nonempty :=
        ⟨z, Finset.mem_inter.mpr ⟨hf_sub hz_f, hC1_sub_X0 hz_c⟩⟩
      exact (hStarX0 t_b ht_b hne_X0).2 w (hf_sub hw_f) f hf_bdry hw_f
    let f' : Finset (Fin K'.n) :=
      f.attach.image (fun z => fc1tpzEmbOut C₁ N₂ ⟨z.1, hf_disj z.1 z.2⟩)
    have hf'_bdry : K'.isBdryFace f' := (hBdryIff f').mpr ⟨f, hf_disj, hf_bdry, rfl⟩
    have hv_in_f' : fc1tpzEmbOut C₁ N₂ x ∈ f' := by
      refine Finset.mem_image.mpr ⟨⟨w, hw_f⟩, Finset.mem_attach f ⟨w, hw_f⟩, ?_⟩
      exact congrArg (fc1tpzEmbOut C₁ N₂) (Subtype.ext rfl)
    exact hInt f' hf'_bdry hv_in_f'

  let T_w := K.tets.filter (fun t => decide (w ∈ zhTetFinset t))
  let tris₀ := T_w.map (fun t => zhTetFinset t \ {w})
  obtain ⟨hSurf₀, hConn₀, hEuler₀⟩ := (hVertLinks_K w).1 hInt_w

  have hBdry₀_emp : surf2BdryEdges K.n tris₀ = ∅ := by
    ext e
    simp only [surf2BdryEdges, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro he
    rw [hSurf₀.2.2.2.1 e he]
    omega
  have hDC₀ : 3 * tris₀.length = 2 * (surf2Edges K.n tris₀).card := by
    have h := hSurfDoubleCount K.n tris₀ hSurf₀.2.1 hSurf₀.2.2.1
      (fun e he => Or.inr (hSurf₀.2.2.2.1 e he))
    rw [hBdry₀_emp, Finset.card_empty, Nat.add_zero] at h
    exact h
  have hBaseFV : tris₀.length + 4 = 2 * (surf2Verts K.n tris₀).card := by
    dsimp only [tris₀, T_w] at hDC₀ ⊢
    omega

  have hFlatFlt : ∀ L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n),
      (∀ t ∈ L, t ∈ K.tets) →
      L.flatMap em_v = (L.filter (fun t => decide (w ∈ zhTetFinset t))).flatMap em_v := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons t tl ih =>
        intro hL
        have ht : t ∈ K.tets := hL t List.mem_cons_self
        have htl : ∀ s ∈ tl, s ∈ K.tets := fun s hs => hL s (List.mem_cons_of_mem _ hs)
        by_cases hw_t : w ∈ zhTetFinset t
        · simp [hw_t, List.flatMap_cons, ih htl]
        · have hem_nil : em_v t = [] := (hStarLocal t ht).1 hw_t
          simp [hw_t, List.flatMap_cons, hem_nil, ih htl]

  have hlk_eq : lkTris₀ = T_w.flatMap em_v := by
    dsimp only [lkTris₀, em_v, T_w]
    rw [List.filter_flatMap, List.map_flatMap]
    exact hFlatFlt K.tets (fun _ h => h)

  
  let R' : Fin N' → Fin N' → Prop := fun a b => ∃ g' ∈ lkTris₀, a ∈ g' ∧ b ∈ g'
  have hR'_symm : ∀ {a b : Fin N'},
      Relation.ReflTransGen R' a b → Relation.ReflTransGen R' b a := by
    intro a b h
    refine Relation.ReflTransGen.head_induction_on h
      Relation.ReflTransGen.refl (fun hstep _ ih => ?_)
    obtain ⟨g', hg', ha, hb⟩ := hstep
    exact ih.tail ⟨g', hg', hb, ha⟩

  have hMapV_in_em : ∀ t ∈ T_w, ∀ z ∈ zhTetFinset t \ {w},
      ∃ g' ∈ em_v t, mapV z ∈ g' := by
    intro t ht_Tw z hz_g
    have ht : t ∈ K.tets := (List.mem_filter.mp ht_Tw).1
    have hw_t : w ∈ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_Tw).2
    obtain ⟨hOut_t, hIn_t, _, _⟩ := (hStarLocal t ht).2 hw_t
    by_cases hz_c : z ∈ C₁
    · rw [hmapV_in z hz_c]
      refine (hIn_t (cornerOf (C₁.equivFin ⟨z, hz_c⟩))).mpr ?_
      rw [hSuppCorner]
      refine Finset.singleton_subset_iff.mpr ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hvOf_equiv z hz_c]⟩
    · rw [hmapV_out z hz_c]
      exact (hOut_t ⟨z, hz_c⟩).mpr hz_g

  have hLocToGlob : ∀ t ∈ T_w, ∀ {a b : Fin N'},
      Relation.ReflTransGen (fun p q => ∃ g' ∈ em_v t, p ∈ g' ∧ q ∈ g') a b →
      Relation.ReflTransGen R' a b := by
    intro t ht_Tw a b h
    refine Relation.ReflTransGen.head_induction_on h
      Relation.ReflTransGen.refl (fun hstep _ ih => ?_)
    obtain ⟨g', hg', hp, hq⟩ := hstep
    have hg'_lk : g' ∈ lkTris₀ := hlk_eq ▸ List.mem_flatMap.mpr ⟨t, ht_Tw, hg'⟩
    exact (Relation.ReflTransGen.single ⟨g', hg'_lk, hp, hq⟩).trans ih

  have hLiftBaseWalk : ∀ z₁ ∈ surf2Verts K.n tris₀, ∀ z₂ ∈ surf2Verts K.n tris₀,
      Relation.ReflTransGen R' (mapV z₁) (mapV z₂) := by
    intro z₁ hz₁ z₂ hz₂
    have hW0 := hConn₀.2 z₁ hz₁ z₂ hz₂
    refine Relation.ReflTransGen.head_induction_on hW0
      Relation.ReflTransGen.refl (fun hstep _ ih => ?_)
    obtain ⟨g, hg, ha, hb⟩ := hstep
    obtain ⟨t, ht_Tw, rfl⟩ := List.mem_map.mp hg
    have ht : t ∈ K.tets := (List.mem_filter.mp ht_Tw).1
    have hw_t : w ∈ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_Tw).2
    have ha' := hMapV_in_em t ht_Tw _ ha
    have hb' := hMapV_in_em t ht_Tw _ hb
    have hloc := ((hStarLocal t ht).2 hw_t).2.2.1 _ _ ha' hb'
    exact (hLocToGlob t ht_Tw hloc).trans ih

  have hAnchorVert : ∀ q ∈ surf2Verts N' lkTris₀,
      ∃ z ∈ surf2Verts K.n tris₀, Relation.ReflTransGen R' q (mapV z) := by
    intro q hq
    obtain ⟨g', hg'_lk, hq_g'⟩ := (Finset.mem_filter.mp hq).2
    rw [hlk_eq] at hg'_lk
    obtain ⟨t, ht_Tw, hg'_em⟩ := List.mem_flatMap.mp hg'_lk
    have ht : t ∈ K.tets := (List.mem_filter.mp ht_Tw).1
    have hw_t : w ∈ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_Tw).2
    let g := zhTetFinset t \ {w}
    have hg_mem : g ∈ tris₀ := List.mem_map_of_mem ht_Tw
    have hg_ne : g.Nonempty := Finset.card_pos.mp (by rw [hSurf₀.2.2.1 g hg_mem]; omega)
    obtain ⟨z, hz_g⟩ := hg_ne
    have hz_V0 : z ∈ surf2Verts K.n tris₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, g, hg_mem, hz_g⟩
    have hz_em := hMapV_in_em t ht_Tw z hz_g
    have hloc := ((hStarLocal t ht).2 hw_t).2.2.1 q (mapV z) ⟨g', hg'_em, hq_g'⟩ hz_em
    exact ⟨z, hz_V0, hLocToGlob t ht_Tw hloc⟩

  have hConn_lk : IsSimpleGraphConn (surf2Verts N' lkTris₀) lkTris₀ := by
    refine ⟨?_, ?_⟩
    · obtain ⟨z₀, hz₀⟩ := hConn₀.1
      obtain ⟨g₀, hg₀, hz₀_g⟩ := (Finset.mem_filter.mp hz₀).2
      obtain ⟨t₀, ht₀_Tw, rfl⟩ := List.mem_map.mp hg₀
      obtain ⟨g'₀, hg'₀_em, hz₀_em⟩ := hMapV_in_em t₀ ht₀_Tw z₀ hz₀_g
      exact ⟨mapV z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        g'₀, hlk_eq ▸ List.mem_flatMap.mpr ⟨t₀, ht₀_Tw, hg'₀_em⟩, hz₀_em⟩⟩
    · intro q₁ hq₁ q₂ hq₂
      obtain ⟨z₁, hz₁, hw₁⟩ := hAnchorVert q₁ hq₁
      obtain ⟨z₂, hz₂, hw₂⟩ := hAnchorVert q₂ hq₂
      exact (hw₁.trans (hLiftBaseWalk z₁ hz₁ z₂ hz₂)).trans (hR'_symm hw₂)

  
  let V' := surf2Verts N' lkTris₀
  let V₀ := surf2Verts K.n tris₀
  let E_C1 := (surf2Edges K.n tris₀).filter (fun e => e ⊆ C₁)
  let U_in := Finset.univ.filter (fun u : Fin N₂ => ∃ g ∈ tris₀, (supp u).image vOf ⊆ g)
  let w_edge : Finset (Fin K.n) → ℕ := fun e =>
    (Finset.univ.filter (fun u : Fin N₂ => (supp u).image vOf = e)).card
  let w_tri : Finset (Fin K.n) → ℕ := fun g =>
    (Finset.univ.filter (fun u : Fin N₂ => (supp u).card = 3 ∧ (supp u).image vOf = g)).card

  have hV'_out : V'.filter (fun q => q.val < fc1tpzNOut C₁) =
      (V₀ \ C₁).attach.image (fun z => emb_out ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩) := by
    ext q
    simp only [Finset.mem_filter, V', surf2Verts, Finset.mem_univ, true_and, hlk_eq,
      List.mem_flatMap, Finset.mem_image, Finset.mem_attach]
    constructor
    · rintro ⟨⟨g', ⟨t, ht_Tw, hg'_em⟩, hq_g'⟩, hq_lt⟩
      let s := (fc1tpzOutFinset C₁).equivFin.symm ⟨q.val, hq_lt⟩
      have hs_nc : s.1 ∉ C₁ := (Finset.mem_sdiff.mp s.2).2
      let y : {z : Fin K.n // z ∉ C₁} := ⟨s.1, hs_nc⟩
      have hq_eq : emb_out y = q := by
        apply Fin.ext
        have hy_sub : (⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩ :
            ↥(fc1tpzOutFinset C₁)) = s := Subtype.ext rfl
        change (Fin.castAdd N₂ ((fc1tpzOutFinset C₁).equivFin _)).val = q.val
        rw [hy_sub, (fc1tpzOutFinset C₁).equivFin.apply_symm_apply, Fin.val_castAdd]
      rw [← hq_eq] at hq_g'
      have ht : t ∈ K.tets := (List.mem_filter.mp ht_Tw).1
      have hw_t : w ∈ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_Tw).2
      have hy_g : y.1 ∈ zhTetFinset t \ {w} :=
        (((hStarLocal t ht).2 hw_t).1 y).mp ⟨g', hg'_em, hq_g'⟩
      have hy_V0 : y.1 ∈ V₀ \ C₁ := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, zhTetFinset t \ {w},
          List.mem_map_of_mem ht_Tw, hy_g⟩, y.2⟩
      exact ⟨⟨y.1, hy_V0⟩, hq_eq⟩
    · rintro ⟨⟨z, hz_sdiff⟩, rfl⟩
      obtain ⟨hz_V0, hz_nc⟩ := Finset.mem_sdiff.mp hz_sdiff
      obtain ⟨g, hg, hz_g⟩ := (Finset.mem_filter.mp hz_V0).2
      obtain ⟨t, ht_Tw, rfl⟩ := List.mem_map.mp hg
      have ht : t ∈ K.tets := (List.mem_filter.mp ht_Tw).1
      have hw_t : w ∈ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_Tw).2
      obtain ⟨g', hg'_em, hz_g'⟩ := (((hStarLocal t ht).2 hw_t).1 ⟨z, hz_nc⟩).mpr hz_g
      exact ⟨⟨g', ⟨t, ht_Tw, hg'_em⟩, hz_g'⟩, hemb_lt ⟨z, hz_nc⟩⟩

  have hV'_in : V'.filter (fun q => ¬ (q.val < fc1tpzNOut C₁)) = U_in.image vMap := by
    ext q
    simp only [Finset.mem_filter, V', surf2Verts, Finset.mem_univ, true_and, hlk_eq,
      List.mem_flatMap, Finset.mem_image, U_in]
    constructor
    · rintro ⟨⟨g', ⟨t, ht_Tw, hg'_em⟩, hq_g'⟩, hq_ge⟩
      have hq_isLt : q.val < fc1tpzNOut C₁ + N₂ := q.isLt
      let u : Fin N₂ := ⟨q.val - fc1tpzNOut C₁, by omega⟩
      have hq_eq : vMap u = q := by
        apply Fin.ext
        change (Fin.natAdd (fc1tpzNOut C₁) u).val = q.val
        rw [Fin.val_natAdd]
        dsimp only [u]
        omega
      rw [← hq_eq] at hq_g'
      have ht : t ∈ K.tets := (List.mem_filter.mp ht_Tw).1
      have hw_t : w ∈ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_Tw).2
      have hu_sub : supp u ⊆ Finset.univ.filter (fun i => vOf i ∈ zhTetFinset t \ {w}) :=
        (((hStarLocal t ht).2 hw_t).2.1 u).mp ⟨g', hg'_em, hq_g'⟩
      have hu_img : (supp u).image vOf ⊆ zhTetFinset t \ {w} := by
        intro z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp (hu_sub hi)).2
      exact ⟨u, ⟨zhTetFinset t \ {w}, List.mem_map_of_mem ht_Tw, hu_img⟩, hq_eq⟩
    · rintro ⟨u, ⟨g, hg, hu_sub⟩, rfl⟩
      obtain ⟨t, ht_Tw, rfl⟩ := List.mem_map.mp hg
      have ht : t ∈ K.tets := (List.mem_filter.mp ht_Tw).1
      have hw_t : w ∈ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_Tw).2
      have hu_Ig : supp u ⊆ Finset.univ.filter (fun i => vOf i ∈ zhTetFinset t \ {w}) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu_sub (Finset.mem_image_of_mem vOf hi)⟩
      obtain ⟨g', hg'_em, hu_g'⟩ := (((hStarLocal t ht).2 hw_t).2.1 u).mpr hu_Ig
      have hge := hvMap_ge u
      exact ⟨⟨g', ⟨t, ht_Tw, hg'_em⟩, hu_g'⟩, by omega⟩

  have hV'_split : V'.card = (V₀ \ C₁).card + U_in.card := by
    have h := (Finset.card_filter_add_card_filter_not (s := V')
      (p := fun q : Fin N' => q.val < fc1tpzNOut C₁)).symm
    have hInjOut : Function.Injective
        (fun z : ↥(V₀ \ C₁) => emb_out ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩) := by
      intro z₁ z₂ hEq
      have hval := congrArg Subtype.val (hemb_inj hEq)
      exact Subtype.ext hval
    rw [h, hV'_out, hV'_in, Finset.card_image_of_injective _ hInjOut,
      Finset.card_attach, Finset.card_image_of_injective _ hvMap_inj]

  
  let U₁ := U_in.filter (fun u => (supp u).card = 1)
  let U₂ := U_in.filter (fun u => (supp u).card = 2)
  let U₃ := U_in.filter (fun u => (supp u).card = 3)
  have hU_union : U_in = (U₁ ∪ U₂) ∪ U₃ := by
    ext u
    simp only [U₁, U₂, U₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hu
      have h1 := (hSuppProps u).1
      have h3 := (hSuppProps u).2.1
      have hcases : (supp u).card = 1 ∨ (supp u).card = 2 ∨ (supp u).card = 3 := by omega
      rcases hcases with hc1 | hc2 | hc3
      · exact Or.inl (Or.inl ⟨hu, hc1⟩)
      · exact Or.inl (Or.inr ⟨hu, hc2⟩)
      · exact Or.inr ⟨hu, hc3⟩
    · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
  have hU_d12 : Disjoint U₁ U₂ := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_filter.mp h2).2; omega
  have hU_d123 : Disjoint (U₁ ∪ U₂) U₃ := by
    rw [Finset.disjoint_left]; intro u h12 h3
    have c3 := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have c1 := (Finset.mem_filter.mp h1).2; omega
    · have c2 := (Finset.mem_filter.mp h2).2; omega

  have hU1_eq : U₁ = (V₀ ∩ C₁).attach.image
      (fun z => cornerOf (C₁.equivFin ⟨z.1, (Finset.mem_inter.mp z.2).2⟩)) := by
    ext u
    simp only [U₁, U_in, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_attach]
    constructor
    · rintro ⟨⟨g, hg, hsub⟩, hc1⟩
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
      have hu_c : u = cornerOf i := (hSuppEqSingle u i).mp hi
      have hvi_g : vOf i ∈ g := hsub (hi ▸ Finset.mem_image_of_mem vOf (Finset.mem_singleton_self i))
      have hvi_inter : vOf i ∈ V₀ ∩ C₁ := Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hvi_g⟩, hvOf_mem i⟩
      refine ⟨⟨vOf i, hvi_inter⟩, ?_⟩
      rw [hequiv_vOf i, hu_c]
    · rintro ⟨⟨z, hz_inter⟩, rfl⟩
      obtain ⟨hz_V0, hz_C1⟩ := Finset.mem_inter.mp hz_inter
      obtain ⟨g, hg, hz_g⟩ := (Finset.mem_filter.mp hz_V0).2
      rw [hSuppCorner]
      refine ⟨⟨g, hg, ?_⟩, Finset.card_singleton _⟩
      rw [Finset.image_singleton, hvOf_equiv z hz_C1]
      exact Finset.singleton_subset_iff.mpr hz_g

  have hU1_card : U₁.card = (V₀ ∩ C₁).card := by
    have hInj1 : Function.Injective
        (fun z : ↥(V₀ ∩ C₁) => cornerOf (C₁.equivFin ⟨z.1, (Finset.mem_inter.mp z.2).2⟩)) := by
      intro z₁ z₂ hEq
      have hval := congrArg Subtype.val (C₁.equivFin.injective (hCorner_inj hEq))
      exact Subtype.ext hval
    rw [hU1_eq, Finset.card_image_of_injective _ hInj1, Finset.card_attach]

  have hU2_eq : U₂ = E_C1.biUnion
      (fun e => Finset.univ.filter (fun u : Fin N₂ => (supp u).image vOf = e)) := by
    ext u
    simp only [U₂, U_in, E_C1, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨g, hg, hsub⟩, hc2⟩
      have himg_c2 : ((supp u).image vOf).card = 2 := by
        rw [Finset.card_image_of_injective _ hvOf_inj, hc2]
      have himg_C1 : (supp u).image vOf ⊆ C₁ := by
        intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hvOf_mem i
      exact ⟨(supp u).image vOf, ⟨⟨himg_c2, g, hg, hsub⟩, himg_C1⟩, rfl⟩
    · rintro ⟨e, ⟨⟨he_c2, g, hg, he_sub⟩, _⟩, rfl⟩
      have hc2 : (supp u).card = 2 := by
        rwa [Finset.card_image_of_injective _ hvOf_inj] at he_c2
      exact ⟨⟨g, hg, he_sub⟩, hc2⟩

  have hU2_card : U₂.card = ∑ e ∈ E_C1, w_edge e := by
    rw [hU2_eq, Finset.card_biUnion]
    intro e₁ _ e₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

  have hU3_eq : U₃ = tris₀.toFinset.biUnion
      (fun g => Finset.univ.filter (fun u : Fin N₂ => (supp u).card = 3 ∧ (supp u).image vOf = g)) := by
    ext u
    simp only [U₃, U_in, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · rintro ⟨⟨g, hg, hsub⟩, hc3⟩
      have himg_c3 : ((supp u).image vOf).card = 3 := by
        rw [Finset.card_image_of_injective _ hvOf_inj, hc3]
      have hg_c3 : g.card = 3 := hSurf₀.2.2.1 g hg
      exact ⟨g, hg, hc3, Finset.eq_of_subset_of_card_le hsub (by omega)⟩
    · rintro ⟨g, hg, hc3, hg_eq⟩
      rw [hg_eq]
      exact ⟨⟨g, hg, Finset.Subset.rfl⟩, hc3⟩

  have hU3_card : U₃.card = ∑ g ∈ tris₀.toFinset, w_tri g := by
    rw [hU3_eq, Finset.card_biUnion]
    intro g₁ _ g₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)

  have hV'_card : V'.card = V₀.card + (∑ e ∈ E_C1, w_edge e) + (∑ g ∈ tris₀.toFinset, w_tri g) := by
    have hV0_split : (V₀ ∩ C₁).card + (V₀ \ C₁).card = V₀.card :=
      Finset.card_inter_add_card_sdiff V₀ C₁
    rw [hV'_split, hU_union, Finset.card_union_of_disjoint hU_d123,
      Finset.card_union_of_disjoint hU_d12, hU1_card, hU2_card, hU3_card]
    omega

  
  let F_of : Finset (Fin K.n) → ℕ := fun g =>
    1 + 2 * w_tri g + ∑ e ∈ E_C1, if e ⊆ g then w_edge e else 0

  have hEmLen : ∀ t ∈ T_w, (em_v t).length = F_of (zhTetFinset t \ {w}) := by
    intro t ht_Tw
    have ht : t ∈ K.tets := (List.mem_filter.mp ht_Tw).1
    have hw_t : w ∈ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_Tw).2
    let g := zhTetFinset t \ {w}
    have hg_mem : g ∈ tris₀ := List.mem_map_of_mem ht_Tw
    have hg_c3 : g.card = 3 := hSurf₀.2.2.1 g hg_mem
    let I_g := Finset.univ.filter (fun i : Fin C₁.card => vOf i ∈ g)
    obtain ⟨_, _, _, hLen01, hLen2, hLen3⟩ := (hStarLocal t ht).2 hw_t
    have hIg_img : I_g.image vOf = g ∩ C₁ := by
      ext z
      simp only [Finset.mem_image, I_g, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter]
      exact ⟨fun ⟨i, hi, hiz⟩ => hiz ▸ ⟨hi, hvOf_mem i⟩,
        fun ⟨hz_g, hz_c⟩ => ⟨C₁.equivFin ⟨z, hz_c⟩, by rwa [hvOf_equiv z hz_c], hvOf_equiv z hz_c⟩⟩
    have hIg_le3 : I_g.card ≤ 3 := by
      have hc : I_g.card = (g ∩ C₁).card := by
        rw [← hIg_img, Finset.card_image_of_injective _ hvOf_inj]
      exact hc ▸ (hg_c3 ▸ Finset.card_le_card Finset.inter_subset_left)

    by_cases hc1 : I_g.card ≤ 1
    · rw [hLen01 hc1]
      have hw_tri0 : w_tri g = 0 := by
        dsimp only [w_tri]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro u _ ⟨hu3, hug⟩
        have hsub_C1 : (supp u).image vOf ⊆ C₁ := by
          intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hvOf_mem i
        have hinter_eq : (supp u).image vOf ∩ C₁ = (supp u).image vOf :=
          Finset.inter_eq_left.mpr hsub_C1
        have hc_ig : I_g.card = 3 := by
          rw [← Finset.card_image_of_injective _ hvOf_inj, hIg_img, ← hug,
            hinter_eq, Finset.card_image_of_injective _ hvOf_inj, hu3]
        omega
      have hsum0 : (∑ e ∈ E_C1, if e ⊆ g then w_edge e else 0) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        by_cases hsub : e ⊆ g
        · obtain ⟨he_edge, he_C1⟩ := Finset.mem_filter.mp he
          have he_c2 : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
          have he_inter : e ⊆ I_g.image vOf := hIg_img.symm ▸ Finset.subset_inter hsub he_C1
          have h2le : 2 ≤ I_g.card := by
            have := Finset.card_le_card he_inter
            rwa [he_c2, Finset.card_image_of_injective _ hvOf_inj] at this
          omega
        · simp [hsub]
      dsimp only [F_of]
      rw [hw_tri0, hsum0]
    · by_cases hc2 : I_g.card = 2
      · have hne : I_g.Nonempty := Finset.card_pos.mp (by omega)
        let a := I_g.min' hne
        let b := I_g.max' hne
        have ha_mem : a ∈ I_g := Finset.min'_mem I_g hne
        have hb_mem : b ∈ I_g := Finset.max'_mem I_g hne
        have hab_ne : a ≠ b := by
          intro heq
          have hsub_single : I_g ⊆ {a} := by
            intro j hj
            have h1 : a ≤ j := Finset.min'_le I_g j hj
            have h2 : j ≤ b := Finset.le_max' I_g j hj
            rw [← heq] at h2
            exact Finset.mem_singleton.mpr (le_antisymm h2 h1)
          have hle := Finset.card_le_card hsub_single
          rw [Finset.card_singleton] at hle
          omega
        have hIg_ab : I_g = {a, b} := by
          refine (Finset.eq_of_subset_of_card_le (s := {a, b}) (t := I_g) ?_
            (by rw [Finset.card_pair hab_ne, hc2])).symm
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzb
          · exact ha_mem
          · exact (Finset.mem_singleton.mp hzb).symm ▸ hb_mem
        have hab_comb : (a, b) ∈ combDirEdges tris_ori := by
          let e_g := I_g.image vOf
          have heg_c2 : e_g.card = 2 := by
            rw [Finset.card_image_of_injective _ hvOf_inj, hc2]
          have heg_C1 : e_g ⊆ C₁ := by
            intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hvOf_mem i
          have heg_t : e_g ⊆ zhTetFinset t := by
            dsimp only [e_g]
            rw [hIg_img]
            exact Finset.inter_subset_left.trans Finset.sdiff_subset
          have heg_F1 : e_g ∈ surf2Edges K.n F₁ := hFullE1 e_g heg_c2 heg_C1 ⟨t, ht, heg_t⟩
          obtain ⟨_, f, hf_F1, heg_sub⟩ := (Finset.mem_filter.mp heg_F1).2
          obtain ⟨σ, hσ, rfl⟩ := (hF1_iff f).mp hf_F1
          have ha_f : vOf a ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) :=
            heg_sub (Finset.mem_image_of_mem vOf ha_mem)
          have hb_f : vOf b ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) :=
            heg_sub (Finset.mem_image_of_mem vOf hb_mem)
          simp only [Finset.mem_insert, Finset.mem_singleton, hvOf_inj.eq_iff] at ha_f hb_f
          rcases ha_f with ha | ha | ha <;> rcases hb_f with hb | hb | hb <;> rw [ha, hb]
          · exact False.elim (hab_ne (ha.trans hb.symm))
          · exact List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩
          · exact hOri1.2.2.2.2.2.1 (σ.2.2, σ.1) (List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩)
          · exact hOri1.2.2.2.2.2.1 (σ.1, σ.2.1) (List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩)
          · exact False.elim (hab_ne (ha.trans hb.symm))
          · exact List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩
          · exact List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩
          · exact hOri1.2.2.2.2.2.1 (σ.2.1, σ.2.2) (List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩)
          · exact False.elim (hab_ne (ha.trans hb.symm))
        obtain ⟨_, hch_len, _, _, _, _, hch_card⟩ := hChCanSpec a b hab_comb
        have hw_tri0 : w_tri g = 0 := by
          dsimp only [w_tri]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro u _ ⟨hu3, hug⟩
          have hsub_C1 : (supp u).image vOf ⊆ C₁ := by
            intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hvOf_mem i
          have hinter_eq : (supp u).image vOf ∩ C₁ = (supp u).image vOf :=
            Finset.inter_eq_left.mpr hsub_C1
          have hc_ig : I_g.card = 3 := by
            rw [← Finset.card_image_of_injective _ hvOf_inj, hIg_img, ← hug,
              hinter_eq, Finset.card_image_of_injective _ hvOf_inj, hu3]
          omega
        let e_g := I_g.image vOf
        have heg_sub_g : e_g ⊆ g := by
          dsimp only [e_g]; rw [hIg_img]; exact Finset.inter_subset_left
        have heg_sub_C1 : e_g ⊆ C₁ := by
          dsimp only [e_g]; rw [hIg_img]; exact Finset.inter_subset_right
        have heg_mem : e_g ∈ E_C1 := by
          have heg_c2 : e_g.card = 2 := by
            rw [Finset.card_image_of_injective _ hvOf_inj, hc2]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heg_c2, g, hg_mem, heg_sub_g⟩, heg_sub_C1⟩
        have hsum_single : (∑ e ∈ E_C1, if e ⊆ g then w_edge e else 0) = w_edge e_g := by
          rw [Finset.sum_eq_single e_g]
          · simp [heg_sub_g]
          · intro e he hne_e
            by_cases hsub : e ⊆ g
            · obtain ⟨he_edge, he_C1⟩ := Finset.mem_filter.mp he
              have he_c2 : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
              have he_sub_eg : e ⊆ e_g := by
                dsimp only [e_g]; rw [hIg_img]; exact Finset.subset_inter hsub he_C1
              have heg_c2 : e_g.card = 2 := by
                rw [Finset.card_image_of_injective _ hvOf_inj, hc2]
              exact False.elim (hne_e (Finset.eq_of_subset_of_card_le he_sub_eg (by omega)))
            · simp [hsub]
          · intro h_abs; exact False.elim (h_abs heg_mem)
        have hwedge_eq : w_edge e_g =
            (Finset.univ.filter (fun u : Fin N₂ => supp u = {a, b})).card := by
          dsimp only [w_edge, e_g]
          congr 1
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            (Finset.image_injective hvOf_inj).eq_iff, hIg_ab]
        rw [hLen2 hne hc2]
        dsimp only [F_of]
        rw [hw_tri0, hsum_single, hwedge_eq]
        dsimp only [a, b, I_g, g] at hch_len hch_card ⊢
        omega
      · have hc3 : I_g.card = 3 := by omega
        obtain ⟨σ, hσ_in, hσ_set, hlen_eq⟩ := hLen3 hc3
        have hσ_Ig : dTriFinset σ = I_g := hσ_set
        have hg_eq : g = (dTriFinset σ).image vOf := by
          have hsub : I_g.image vOf ⊆ g := by rw [hIg_img]; exact Finset.inter_subset_left
          have hc_img : (I_g.image vOf).card = 3 := by
            rw [Finset.card_image_of_injective _ hvOf_inj, hc3]
          rw [← hσ_Ig] at hsub hc_img
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hwtri_eq : w_tri g =
            (Finset.univ.filter (fun u : Fin N₂ => supp u = dTriFinset σ)).card := by
          dsimp only [w_tri]
          congr 1
          ext u
          rw [hg_eq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            (Finset.image_injective hvOf_inj).eq_iff]
          exact ⟨fun h => h.2, fun h => ⟨by rw [h, hσ_Ig, hc3], h⟩⟩
        have hFltEdges : E_C1.filter (fun e => e ⊆ g) =
            ((dTriFinset σ).powersetCard 2).image (fun e₀ => e₀.image vOf) := by
          ext e
          simp only [Finset.mem_filter, E_C1, surf2Edges, Finset.mem_univ, true_and,
            Finset.mem_image, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨⟨he_c2, _⟩, he_C1⟩, he_sub_g⟩
            let e₀ := Finset.univ.filter (fun i : Fin C₁.card => vOf i ∈ e)
            have he₀_img : e₀.image vOf = e := by
              ext z
              simp only [Finset.mem_image, e₀, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨i, hi, hiz⟩ => hiz ▸ hi,
                fun hz => ⟨C₁.equivFin ⟨z, he_C1 hz⟩, by rwa [hvOf_equiv z (he_C1 hz)],
                  hvOf_equiv z (he_C1 hz)⟩⟩
            have he₀_c2 : e₀.card = 2 := by
              rw [← Finset.card_image_of_injective _ hvOf_inj, he₀_img, he_c2]
            have he₀_sub : e₀ ⊆ dTriFinset σ := by
              intro i hi
              have hvi : vOf i ∈ (dTriFinset σ).image vOf :=
                hg_eq ▸ he_sub_g (Finset.mem_filter.mp hi).2
              obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hvi
              rwa [hvOf_inj hji] at hj
            exact ⟨e₀, ⟨he₀_sub, he₀_c2⟩, he₀_img⟩
          · rintro ⟨e₀, ⟨he₀_sub, he₀_c2⟩, rfl⟩
            have he_c2 : (e₀.image vOf).card = 2 := by
              rw [Finset.card_image_of_injective _ hvOf_inj, he₀_c2]
            have he_sub_g : e₀.image vOf ⊆ g :=
              hg_eq ▸ Finset.image_subset_image he₀_sub
            have he_C1 : e₀.image vOf ⊆ C₁ := by
              intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hvOf_mem i
            exact ⟨⟨⟨he_c2, g, hg_mem, he_sub_g⟩, he_C1⟩, he_sub_g⟩
        have hsum_edges : (∑ e ∈ E_C1, if e ⊆ g then w_edge e else 0) =
            ∑ e₀ ∈ (dTriFinset σ).powersetCard 2,
              (Finset.univ.filter (fun u : Fin N₂ => supp u = e₀)).card := by
          rw [← Finset.sum_filter, hFltEdges,
            Finset.sum_image (fun _ _ _ _ h => Finset.image_injective hvOf_inj h)]
          refine Finset.sum_congr rfl fun e₀ _ => ?_
          dsimp only [w_edge]
          congr 1
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            (Finset.image_injective hvOf_inj).eq_iff]
        rw [hlen_eq, (hPatchFaceCount σ hσ_in).2]
        dsimp only [F_of]
        rw [hwtri_eq, hsum_edges]

  have hlk_len_sum : lkTris₀.length = ∑ g ∈ tris₀.toFinset, F_of g := by
    rw [hlk_eq, List.length_flatMap]
    have hMapEq : T_w.map (fun t => (em_v t).length) = tris₀.map F_of := by
      dsimp only [tris₀]
      rw [List.map_map]
      exact List.map_congr_left hEmLen
    rw [hMapEq, ← List.sum_toFinset F_of hSurf₀.2.1]

  have hEdgeSwap : (∑ g ∈ tris₀.toFinset, ∑ e ∈ E_C1, if e ⊆ g then w_edge e else 0) =
      2 * ∑ e ∈ E_C1, w_edge e := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have he_edge : e ∈ surf2Edges K.n tris₀ := (Finset.mem_filter.mp he).1
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hEqFlt : tris₀.toFinset.filter (fun g => e ⊆ g) =
        (tris₀.filter (fun g => decide (e ⊆ g))).toFinset := by
      ext g; simp
    rw [hEqFlt, List.toFinset_card_of_nodup (hSurf₀.2.1.filter _),
      hSurf₀.2.2.2.1 e he_edge]

  have hF_total : lkTris₀.length =
      tris₀.length + 2 * (∑ g ∈ tris₀.toFinset, w_tri g) + 2 * (∑ e ∈ E_C1, w_edge e) := by
    rw [hlk_len_sum]
    dsimp only [F_of]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      List.toFinset_card_of_nodup hSurf₀.2.1, ← Finset.mul_sum, hEdgeSwap]
    ring

  have hFV_lk : lkTris₀.length + 4 = 2 * V'.card := by
    rw [hF_total, hV'_card]
    dsimp only [V₀]
    omega

  exact ⟨hConn_lk, hFV_lk⟩


theorem fc1tpzvt_torus_ring_and_trichotomy : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (X₀ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n))
      (C₁ : Finset (Fin K.n))
      (tris_ori : List (CombTri C₁.card))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)),
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
      IsFC1TSelectedTorus W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori →
      IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf →
      IsFC1TSurfPatchSpec tris_ori N₂ tris₂ ι_surf →
      (let K' := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
       let C'₁ : Finset (Fin K'.n) := Finset.univ.image (fc1tpzVMap C₁ N₂)
       ∀ u : Fin N₂,
         let v := fc1tpzVMap C₁ N₂ u
         let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
           (fun t' => zhTetFinset t' \ {v})
         let V_lk := surf2Verts K'.n lkTris
         let d₂ := (tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))).length
         ((∃ σ ∈ tris_ori, ∀ i ∈ dTriFinset σ, 0 < ι_surf (Pi.single u 1) i) ∨
          (∃ a b : Fin C₁.card, a < b ∧ (a, b) ∈ combDirEdges tris_ori ∧
            0 < ι_surf (Pi.single u 1) a ∧ 0 < ι_surf (Pi.single u 1) b ∧
            ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {a, b}) ∨
          (∃ a : Fin C₁.card, ι_surf (Pi.single u 1) = Pi.single a 1)) ∧
         (V_lk ∩ C'₁).Nonempty ∧
         (V_lk ∩ C'₁).card = d₂ ∧
         (∀ q₁ ∈ V_lk ∩ C'₁, ∀ q₂ ∈ V_lk ∩ C'₁,
           Relation.ReflTransGen (fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g) q₁ q₂)) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch
  dsimp only
  intro u
  let n' : ℕ := fc1tpzNOut C₁ + N₂
  let K' : ZHCombMan3 := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
  let vMap : Fin N₂ → Fin n' := fc1tpzVMap C₁ N₂
  let emb_out : {w : Fin K.n // w ∉ C₁} → Fin n' := fc1tpzEmbOut C₁ N₂
  let C'₁ : Finset (Fin n') := Finset.univ.image vMap
  let v : Fin n' := vMap u
  let lkTris : List (Finset (Fin n')) :=
    (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {v})
  let V_lk : Finset (Fin n') := surf2Verts n' lkTris
  let d₂ : ℕ := (tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))).length
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1

  have hInj_vMap : Function.Injective vMap :=
    Fin.natAdd_injective N₂ (fc1tpzNOut C₁)
  have hNe_emb_vMap : ∀ (x : {w : Fin K.n // w ∉ C₁}) (z : Fin N₂), emb_out x ≠ vMap z := by
    intro x z hEq
    have hlt : (emb_out x).val < fc1tpzNOut C₁ := by
      change (Fin.castAdd N₂ ((fc1tpzOutFinset C₁).equivFin _)).val < fc1tpzNOut C₁
      rw [Fin.val_castAdd]
      exact ((fc1tpzOutFinset C₁).equivFin _).isLt
    have hge : (vMap z).val = fc1tpzNOut C₁ + z.val :=
      Fin.val_natAdd (fc1tpzNOut C₁) z
    have hval : (emb_out x).val = (vMap z).val := congrArg Fin.val hEq
    omega
  have hInj_vOf : Function.Injective vOf :=
    Subtype.val_injective.comp C₁.equivFin.symm.injective
  have hvOf_mem : ∀ i : Fin C₁.card, vOf i ∈ C₁ :=
    fun i => (C₁.equivFin.symm i).2
  have hvOf_equiv : ∀ (w : Fin K.n) (hw : w ∈ C₁), vOf (C₁.equivFin ⟨w, hw⟩) = w :=
    fun w hw => congrArg Subtype.val (C₁.equivFin.symm_apply_apply ⟨w, hw⟩)

  have hArrowLen : ∀ L : List (CombTri N₂),
      (combLinkArrows L u).length = (L.filter (fun τ => decide (u ∈ dTriFinset τ))).length := by
    intro L
    induction L with
    | nil => rfl
    | cons τ tl ih =>
      dsimp only [combLinkArrows] at ih ⊢
      rw [List.filterMap_cons, List.filter_cons]
      by_cases hu : u ∈ dTriFinset τ
      · simp only [hu, decide_true, ↓reduceIte, List.length_cons]
        have hu' : u = τ.1 ∨ u = τ.2.1 ∨ u = τ.2.2 := by
          simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hu
        by_cases h1 : u = τ.1
        · rw [if_pos h1, List.length_cons, ih]
        · by_cases h2 : u = τ.2.1
          · rw [if_neg h1, if_pos h2, List.length_cons, ih]
          · have h3 : u = τ.2.2 := by
              rcases hu' with h | h | h
              · exact False.elim (h1 h)
              · exact False.elim (h2 h)
              · exact h
            rw [if_neg h1, if_neg h2, if_pos h3, List.length_cons, ih]
      · have h1 : u ≠ τ.1 := fun h => hu (by simp [dTriFinset, h])
        have h2 : u ≠ τ.2.1 := fun h => hu (by simp [dTriFinset, h])
        have h3 : u ≠ τ.2.2 := fun h => hu (by simp [dTriFinset, h])
        simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [if_neg h1, if_neg h2, if_neg h3, ih]

  have hSurf₂ : IsClosedOriSurf2 N₂ tris₂ := hRef.1
  obtain ⟨us₂, hus₂_nodup, hu_not_us₂, hus₂_len3, hPerm⟩ := hSurf₂.2.2.2.2.2.2.1 u
  have hus₂_pos : 0 < us₂.length := by omega
  have hd₂_eq : d₂ = us₂.length := by
    calc d₂ = (combLinkArrows tris₂ u).length := (hArrowLen tris₂).symm
      _ = ((List.finRange us₂.length).map fun i =>
            (us₂[i.val]'i.isLt,
             us₂[(i.val + 1) % us₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).length :=
          hPerm.length_eq
      _ = us₂.length := by simp
  have hex_τ₀ : ∃ τ₀ ∈ tris₂, u ∈ dTriFinset τ₀ := by
    let j0 : Fin us₂.length := ⟨0, hus₂_pos⟩
    have hmem_map :
        (us₂[j0.val]'j0.isLt,
         us₂[(j0.val + 1) % us₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j0.isLt))) ∈
          (List.finRange us₂.length).map (fun i =>
            (us₂[i.val]'i.isLt,
             us₂[(i.val + 1) % us₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
      List.mem_map.mpr ⟨j0, List.mem_finRange j0, rfl⟩
    have hmem_arr := hPerm.mem_iff.mpr hmem_map
    rcases List.mem_filterMap.mp hmem_arr with ⟨τ₀, hτ₀, hopt⟩
    refine ⟨τ₀, hτ₀, ?_⟩
    by_contra hnu
    have h1 : u ≠ τ₀.1 := fun h => hnu (by simp [dTriFinset, h])
    have h2 : u ≠ τ₀.2.1 := fun h => hnu (by simp [dTriFinset, h])
    have h3 : u ≠ τ₀.2.2 := fun h => hnu (by simp [dTriFinset, h])
    rw [if_neg h1, if_neg h2, if_neg h3] at hopt
    cases hopt
  obtain ⟨τ₀, hτ₀, hu_τ₀⟩ := hex_τ₀

  have hSurf₁ : IsClosedOriSurf2 C₁.card tris_ori := hSel.2.2.2.2.2.1
  have hTriDist₁ : ∀ σ ∈ tris_ori, σ.1 ≠ σ.2.1 ∧ σ.2.1 ≠ σ.2.2 ∧ σ.2.2 ≠ σ.1 :=
    hSurf₁.2.2.2.1
  have hRev₁ : ∀ e ∈ combDirEdges tris_ori, (e.2, e.1) ∈ combDirEdges tris_ori :=
    hSurf₁.2.2.2.2.2.1

  have hTrichotomy :
      (∃ σ ∈ tris_ori, ∀ i ∈ dTriFinset σ, 0 < ι_surf (Pi.single u 1) i) ∨
      (∃ a b : Fin C₁.card, a < b ∧ (a, b) ∈ combDirEdges tris_ori ∧
        0 < ι_surf (Pi.single u 1) a ∧ 0 < ι_surf (Pi.single u 1) b ∧
        ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {a, b}) ∨
      (∃ a : Fin C₁.card, ι_surf (Pi.single u 1) = Pi.single a 1) := by
    let p : Fin C₁.card → ℝ := ι_surf (Pi.single u 1)
    obtain ⟨σ₀, hσ₀, hτ₀_carr, _⟩ := hRef.2.2.2.2.2.1 τ₀ hτ₀
    obtain ⟨hp_nn, hp_sum, hp_zero⟩ := hτ₀_carr u hu_τ₀
    obtain ⟨hne01, hne12, hne20⟩ := hTriDist₁ σ₀ hσ₀
    have hi0_not : σ₀.1 ∉ ({σ₀.2.1, σ₀.2.2} : Finset (Fin C₁.card)) := by
      simp [hne01, Ne.symm hne20]
    have hi1_not : σ₀.2.1 ∉ ({σ₀.2.2} : Finset (Fin C₁.card)) := by
      simp [hne12]
    let i₀ : Fin C₁.card := σ₀.1
    let i₁ : Fin C₁.card := σ₀.2.1
    let i₂ : Fin C₁.card := σ₀.2.2
    have hp_tri_sum : p i₀ + p i₁ + p i₂ = 1 := by
      have hsub : ∑ i ∈ dTriFinset σ₀, p i = ∑ i : Fin C₁.card, p i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hp_zero i hi)
      rw [hp_sum] at hsub
      dsimp only [dTriFinset] at hsub
      rw [Finset.sum_insert hi0_not, Finset.sum_insert hi1_not, Finset.sum_singleton] at hsub
      dsimp only [i₀, i₁, i₂]
      linarith
    have he01 : (i₀, i₁) ∈ combDirEdges tris_ori :=
      List.mem_flatMap.mpr ⟨σ₀, hσ₀, by simp [i₀, i₁]⟩
    have he12 : (i₁, i₂) ∈ combDirEdges tris_ori :=
      List.mem_flatMap.mpr ⟨σ₀, hσ₀, by simp [i₁, i₂]⟩
    have he20 : (i₂, i₀) ∈ combDirEdges tris_ori :=
      List.mem_flatMap.mpr ⟨σ₀, hσ₀, by simp [i₂, i₀]⟩
    have hSingleCase : ∀ a : Fin C₁.card, (∀ i : Fin C₁.card, i ≠ a → p i = 0) →
        p = Pi.single a 1 := by
      intro a hz
      have hpa : p a = 1 := by
        have hs := Fintype.sum_eq_single a hz
        linarith [hp_sum]
      ext i
      by_cases hia : i = a
      · subst hia; rw [Pi.single_eq_same]; exact hpa
      · rw [Pi.single_eq_of_ne hia]; exact hz i hia
    have hEdgeCase : ∀ x y : Fin C₁.card, x ≠ y → (x, y) ∈ combDirEdges tris_ori →
        0 < p x → 0 < p y →
        (∀ i : Fin C₁.card, i ∉ ({x, y} : Finset (Fin C₁.card)) → p i = 0) →
        ∃ a b : Fin C₁.card, a < b ∧ (a, b) ∈ combDirEdges tris_ori ∧
          0 < p a ∧ 0 < p b ∧ p ∈ simplexCarrier C₁.card {a, b} := by
      intro x y hxy_ne hxy_edge hx_pos hy_pos hz
      rcases lt_trichotomy x y with hlt | heq | hgt
      · exact ⟨x, y, hlt, hxy_edge, hx_pos, hy_pos, ⟨hp_nn, hp_sum, hz⟩⟩
      · exact False.elim (hxy_ne heq)
      · have hyx_edge : (y, x) ∈ combDirEdges tris_ori := hRev₁ (x, y) hxy_edge
        have hz' : ∀ i : Fin C₁.card, i ∉ ({y, x} : Finset (Fin C₁.card)) → p i = 0 := by
          intro i hi
          rw [Finset.pair_comm] at hi
          exact hz i hi
        exact ⟨y, x, hgt, hyx_edge, hy_pos, hx_pos, ⟨hp_nn, hp_sum, hz'⟩⟩
    rcases lt_or_eq_of_le (hp_nn i₀) with h0_pos | h0_zero <;>
    rcases lt_or_eq_of_le (hp_nn i₁) with h1_pos | h1_zero <;>
    rcases lt_or_eq_of_le (hp_nn i₂) with h2_pos | h2_zero
    · refine Or.inl ⟨σ₀, hσ₀, fun i hi => ?_⟩
      rcases (by simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hi :
          i = i₀ ∨ i = i₁ ∨ i = i₂) with rfl | rfl | rfl
      · exact h0_pos
      · exact h1_pos
      · exact h2_pos
    · refine Or.inr (Or.inl (hEdgeCase i₀ i₁ hne01 he01 h0_pos h1_pos fun i hi => ?_))
      by_cases hi2 : i = i₂
      · rw [hi2]; exact h2_zero.symm
      · exact hp_zero i (by
          intro hmem
          rcases (by simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hmem :
              i = i₀ ∨ i = i₁ ∨ i = i₂) with rfl | rfl | rfl
          · exact hi (by simp)
          · exact hi (by simp)
          · exact hi2 rfl)
    · refine Or.inr (Or.inl (hEdgeCase i₂ i₀ hne20 he20 h2_pos h0_pos fun i hi => ?_))
      by_cases hi1 : i = i₁
      · rw [hi1]; exact h1_zero.symm
      · exact hp_zero i (by
          intro hmem
          rcases (by simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hmem :
              i = i₀ ∨ i = i₁ ∨ i = i₂) with rfl | rfl | rfl
          · exact hi (by simp)
          · exact hi1 rfl
          · exact hi (by simp))
    · refine Or.inr (Or.inr ⟨i₀, hSingleCase i₀ fun i hi0 => ?_⟩)
      by_cases hi1 : i = i₁
      · rw [hi1]; exact h1_zero.symm
      · by_cases hi2 : i = i₂
        · rw [hi2]; exact h2_zero.symm
        · exact hp_zero i (by
            intro hmem
            rcases (by simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hmem :
                i = i₀ ∨ i = i₁ ∨ i = i₂) with rfl | rfl | rfl
            · exact hi0 rfl
            · exact hi1 rfl
            · exact hi2 rfl)
    · refine Or.inr (Or.inl (hEdgeCase i₁ i₂ hne12 he12 h1_pos h2_pos fun i hi => ?_))
      by_cases hi0 : i = i₀
      · rw [hi0]; exact h0_zero.symm
      · exact hp_zero i (by
          intro hmem
          rcases (by simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hmem :
              i = i₀ ∨ i = i₁ ∨ i = i₂) with rfl | rfl | rfl
          · exact hi0 rfl
          · exact hi (by simp)
          · exact hi (by simp))
    · refine Or.inr (Or.inr ⟨i₁, hSingleCase i₁ fun i hi1 => ?_⟩)
      by_cases hi0 : i = i₀
      · rw [hi0]; exact h0_zero.symm
      · by_cases hi2 : i = i₂
        · rw [hi2]; exact h2_zero.symm
        · exact hp_zero i (by
            intro hmem
            rcases (by simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hmem :
                i = i₀ ∨ i = i₁ ∨ i = i₂) with rfl | rfl | rfl
            · exact hi0 rfl
            · exact hi1 rfl
            · exact hi2 rfl)
    · refine Or.inr (Or.inr ⟨i₂, hSingleCase i₂ fun i hi2 => ?_⟩)
      by_cases hi0 : i = i₀
      · rw [hi0]; exact h0_zero.symm
      · by_cases hi1 : i = i₁
        · rw [hi1]; exact h1_zero.symm
        · exact hp_zero i (by
            intro hmem
            rcases (by simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hmem :
                i = i₀ ∨ i = i₁ ∨ i = i₂) with rfl | rfl | rfl
            · exact hi0 rfl
            · exact hi1 rfl
            · exact hi2 rfl)
    · exfalso
      linarith

  obtain ⟨hCombK, _, _, _, _, _, _, _, _, _, _, hNoAllX0, _⟩ := hState
  have hCard4_K : ∀ t ∈ K.tets, (zhTetFinset t).card = 4 := hCombK.2.2.1
  have hC1_sub_X0 : C₁ ⊆ X₀ := hSel.2.1
  have hMapNodup_ori : (tris_ori.map dTriFinset).Nodup := hSel.2.2.2.2.2.2.1
  have hPosTet := hSel.2.2.2.2.2.2.2.2.1
  let R_lk : Fin n' → Fin n' → Prop := fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g

  have hCycleStep : ∀ j : Fin us₂.length,
      let z₀ := us₂[j.val]'j.isLt
      let z₁ := us₂[(j.val + 1) % us₂.length]'(Nat.mod_lt _ hus₂_pos)
      R_lk (vMap z₀) (vMap z₁) := by
    intro j
    dsimp only
    let z₀ : Fin N₂ := us₂[j.val]'j.isLt
    let z₁ : Fin N₂ := us₂[(j.val + 1) % us₂.length]'(Nat.mod_lt _ hus₂_pos)
    have hz₀_ne : z₀ ≠ u := fun h => hu_not_us₂ (h ▸ List.getElem_mem _)
    have hz₁_ne : z₁ ≠ u := fun h => hu_not_us₂ (h ▸ List.getElem_mem _)
    have hmem_map : (z₀, z₁) ∈ (List.finRange us₂.length).map (fun i =>
        (us₂[i.val]'i.isLt,
         us₂[(i.val + 1) % us₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    have hmem_arr : (z₀, z₁) ∈ combLinkArrows tris₂ u := hPerm.mem_iff.mpr hmem_map
    rcases List.mem_filterMap.mp hmem_arr with ⟨τ_j, hτ_j, hopt⟩
    have hτ_verts : u ∈ dTriFinset τ_j ∧ z₀ ∈ dTriFinset τ_j ∧ z₁ ∈ dTriFinset τ_j := by
      by_cases h1 : u = τ_j.1
      · rw [if_pos h1] at hopt
        obtain ⟨hz0_eq, hz1_eq⟩ := Prod.mk.inj (Option.some.inj hopt)
        simp [dTriFinset, h1, ← hz0_eq, ← hz1_eq]
      · by_cases h2 : u = τ_j.2.1
        · rw [if_neg h1, if_pos h2] at hopt
          obtain ⟨hz0_eq, hz1_eq⟩ := Prod.mk.inj (Option.some.inj hopt)
          simp [dTriFinset, h2, ← hz0_eq, ← hz1_eq]
        · by_cases h3 : u = τ_j.2.2
          · rw [if_neg h1, if_neg h2, if_pos h3] at hopt
            obtain ⟨hz0_eq, hz1_eq⟩ := Prod.mk.inj (Option.some.inj hopt)
            simp [dTriFinset, h3, ← hz0_eq, ← hz1_eq]
          · rw [if_neg h1, if_neg h2, if_neg h3] at hopt
            cases hopt
    obtain ⟨hu_τj, hz₀_τj, hz₁_τj⟩ := hτ_verts
    obtain ⟨σ_j, ⟨hσ_j, hτ_in_patch⟩, _⟩ := hPatch.1 τ_j hτ_j
    obtain ⟨t_pos, ht_pos, hf_sub, _, hOri_pos⟩ := hPosTet σ_j hσ_j
    let f_j : Finset (Fin K.n) := {vOf σ_j.1, vOf σ_j.2.1, vOf σ_j.2.2}
    have hfj_eq_img : f_j = (dTriFinset σ_j).image vOf := by
      ext w
      simp [f_j, dTriFinset]
    obtain ⟨hd01, hd12, hd20⟩ := hTriDist₁ σ_j hσ_j
    have hdTri_card : (dTriFinset σ_j).card = 3 := by
      dsimp only [dTriFinset]
      rw [Finset.card_insert_of_notMem (by simp [hd01, Ne.symm hd20]),
          Finset.card_pair hd12]
    have hfj_card : f_j.card = 3 := by
      rw [hfj_eq_img, Finset.card_image_of_injective _ hInj_vOf, hdTri_card]
    have hfj_sub_inter : f_j ⊆ zhTetFinset t_pos ∩ C₁ := by
      intro w hw
      refine Finset.mem_inter.mpr ⟨hf_sub hw, ?_⟩
      rw [hfj_eq_img] at hw
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      exact hvOf_mem i
    have hInter_eq : zhTetFinset t_pos ∩ C₁ = f_j := by
      by_contra hne
      have hssub : f_j ⊂ zhTetFinset t_pos ∩ C₁ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hfj_sub_inter, Ne.symm hne⟩
      have hlt : 3 < (zhTetFinset t_pos ∩ C₁).card := by
        have := Finset.card_lt_card hssub
        omega
      have ht_card : (zhTetFinset t_pos).card = 4 := hCard4_K t_pos ht_pos
      have hle : (zhTetFinset t_pos).card ≤ (zhTetFinset t_pos ∩ C₁).card := by omega
      have hall_C1 : zhTetFinset t_pos ∩ C₁ = zhTetFinset t_pos :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
      have hsub_X0 : zhTetFinset t_pos ⊆ X₀ := by
        intro w hw
        rw [← hall_C1] at hw
        exact hC1_sub_X0 (Finset.mem_inter.mp hw).2
      exact hNoAllX0 t_pos ht_pos hsub_X0
    have hSdiff_card : (zhTetFinset t_pos \ C₁).card = 1 := by
      have hsplit := Finset.card_sdiff_add_card_inter (zhTetFinset t_pos) C₁
      rw [hInter_eq, hfj_card, hCard4_K t_pos ht_pos] at hsplit
      omega
    let inC : List (Fin C₁.card) :=
      letI := Classical.propDecidable
      (List.finRange C₁.card).filter (fun i =>
        decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t_pos))
    let outC : List {w : Fin K.n // w ∉ C₁} :=
      letI := Classical.propDecidable
      (List.finRange K.n).filterMap (fun w =>
        if hw : w ∈ zhTetFinset t_pos ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)
    have hinC_nodup : inC.Nodup := (List.nodup_finRange C₁.card).filter _
    have hinC_toFinset : inC.toFinset = dTriFinset σ_j := by
      ext i
      rw [List.mem_toFinset]
      dsimp only [inC]
      rw [List.mem_filter]
      simp only [List.mem_finRange, true_and]
      rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
      change vOf i ∈ zhTetFinset t_pos ↔ i ∈ dTriFinset σ_j
      constructor
      · intro hi_t
        have hi_inter : vOf i ∈ zhTetFinset t_pos ∩ C₁ :=
          Finset.mem_inter.mpr ⟨hi_t, hvOf_mem i⟩
        rw [hInter_eq, hfj_eq_img] at hi_inter
        rcases Finset.mem_image.mp hi_inter with ⟨i', hi', hEq⟩
        exact hInj_vOf hEq ▸ hi'
      · intro hi_d
        have hi_fj : vOf i ∈ f_j := by
          rw [hfj_eq_img]
          exact Finset.mem_image_of_mem vOf hi_d
        exact hf_sub hi_fj
    have hinC_len : inC.length = 3 := by
      rw [← List.toFinset_card_of_nodup hinC_nodup, hinC_toFinset, hdTri_card]
    rcases hinC_eq : inC with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, tl_in⟩⟩⟩⟩
    · rw [hinC_eq] at hinC_len; simp at hinC_len
    · rw [hinC_eq] at hinC_len; simp at hinC_len
    · rw [hinC_eq] at hinC_len; simp at hinC_len
    · obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hSdiff_card
      have hw₀_mem : w₀ ∈ zhTetFinset t_pos \ C₁ := by
        rw [hw₀_eq]; exact Finset.mem_singleton_self w₀
      have hw₀_pair : w₀ ∈ zhTetFinset t_pos ∧ w₀ ∉ C₁ := Finset.mem_sdiff.mp hw₀_mem
      have houtC_mem₀ : (⟨w₀, hw₀_pair.2⟩ : {w : Fin K.n // w ∉ C₁}) ∈ outC := by
        dsimp only [outC]
        refine List.mem_filterMap.mpr ⟨w₀, List.mem_finRange w₀, ?_⟩
        rw [@dif_pos _ (Classical.propDecidable _) hw₀_pair]
      have houtC_all_eq : ∀ x ∈ outC, x = ⟨w₀, hw₀_pair.2⟩ := by
        intro x hx
        dsimp only [outC] at hx
        rcases List.mem_filterMap.mp hx with ⟨w, _, hw_opt⟩
        by_cases hw : w ∈ zhTetFinset t_pos ∧ w ∉ C₁
        · rw [@dif_pos _ (Classical.propDecidable _) hw] at hw_opt
          have hx_eq : (⟨w, hw.2⟩ : {w : Fin K.n // w ∉ C₁}) = x := Option.some.inj hw_opt
          have hw_sdiff : w ∈ zhTetFinset t_pos \ C₁ := Finset.mem_sdiff.mpr hw
          rw [hw₀_eq, Finset.mem_singleton] at hw_sdiff
          subst hw_sdiff
          exact hx_eq.symm
        · rw [@dif_neg _ (Classical.propDecidable _) hw] at hw_opt
          cases hw_opt
      have houtC_nodup : outC.Nodup := by
        dsimp only [outC]
        refine List.Nodup.filterMap ?_ (List.nodup_finRange K.n)
        intro w₁ w₂ b h₁ h₂
        rw [Option.mem_def] at h₁ h₂
        by_cases hw₁ : w₁ ∈ zhTetFinset t_pos ∧ w₁ ∉ C₁ <;>
        by_cases hw₂ : w₂ ∈ zhTetFinset t_pos ∧ w₂ ∉ C₁
        · rw [@dif_pos _ (Classical.propDecidable _) hw₁] at h₁
          rw [@dif_pos _ (Classical.propDecidable _) hw₂] at h₂
          have hb₁ : (⟨w₁, hw₁.2⟩ : {w : Fin K.n // w ∉ C₁}) = b := Option.some.inj h₁
          have hb₂ : (⟨w₂, hw₂.2⟩ : {w : Fin K.n // w ∉ C₁}) = b := Option.some.inj h₂
          exact congrArg Subtype.val (hb₁.trans hb₂.symm)
        · rw [@dif_neg _ (Classical.propDecidable _) hw₂] at h₂; cases h₂
        · rw [@dif_neg _ (Classical.propDecidable _) hw₁] at h₁; cases h₁
        · rw [@dif_neg _ (Classical.propDecidable _) hw₁] at h₁; cases h₁
      rcases houtC_eq : outC with _ | ⟨w_out, _ | ⟨w_out₂, tl_out⟩⟩
      · rw [houtC_eq] at houtC_mem₀; cases houtC_mem₀
      · have hSet3 : (letI := Classical.propDecidable; ({i₀, i₁, i₂} : Finset (Fin C₁.card))) =
            dTriFinset σ_j := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rw [← hinC_toFinset, List.mem_toFinset, hinC_eq]
          simp
        let p_find : CombTri C₁.card → Bool :=
          letI := Classical.propDecidable
          fun σ => decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))
        have hp_find_iff : ∀ σ : CombTri C₁.card,
            p_find σ = true ↔ dTriFinset σ = dTriFinset σ_j := by
          intro σ
          dsimp only [p_find]
          rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
          change dTriFinset σ =
            (letI := Classical.propDecidable; ({i₀, i₁, i₂} : Finset (Fin C₁.card))) ↔ _
          rw [hSet3]
        have hfind : tris_ori.find? p_find = some σ_j := by
          rcases hfn : tris_ori.find? p_find with _ | σ'
          · exfalso
            have hfalse := List.find?_eq_none.mp hfn σ_j hσ_j
            exact hfalse ((hp_find_iff σ_j).mpr rfl)
          · have hσ' : σ' ∈ tris_ori := List.mem_of_find?_eq_some hfn
            have hd_eq : dTriFinset σ' = dTriFinset σ_j :=
              (hp_find_iff σ').mp (List.find?_some hfn)
            exact congrArg some (List.inj_on_of_nodup_map hMapNodup_ori hσ' hσ_j hd_eq)
        let t'_j : Fin n' × Fin n' × Fin n' × Fin n' :=
          (emb_out w_out, vMap τ_j.1, vMap τ_j.2.1, vMap τ_j.2.2)
        have ht'_emit : t'_j ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t_pos := by
          unfold fc1tpzEmitTet
          dsimp only [inC] at hinC_eq
          dsimp only [outC] at houtC_eq
          rw [hinC_eq, houtC_eq]
          dsimp only
          dsimp only [p_find] at hfind
          rw [hfind]
          dsimp only
          refine List.mem_map.mpr ⟨τ_j, hτ_in_patch, ?_⟩
          dsimp only at hOri_pos
          rw [@if_pos _ (Classical.propDecidable _) hOri_pos]
        have ht'_mem : t'_j ∈ K'.tets :=
          List.mem_flatMap.mpr ⟨t_pos, ht_pos, ht'_emit⟩
        have ht'_finset : zhTetFinset t'_j =
            {emb_out w_out, vMap τ_j.1, vMap τ_j.2.1, vMap τ_j.2.2} := rfl
        have hv_mem_t' : v ∈ zhTetFinset t'_j := by
          rw [ht'_finset]
          dsimp only [v]
          rcases (by simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hu_τj :
              u = τ_j.1 ∨ u = τ_j.2.1 ∨ u = τ_j.2.2) with h | h | h <;>
            (rw [h]; simp)
        have hz₀_mem_t' : vMap z₀ ∈ zhTetFinset t'_j := by
          rw [ht'_finset]
          rcases (by simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hz₀_τj :
              z₀ = τ_j.1 ∨ z₀ = τ_j.2.1 ∨ z₀ = τ_j.2.2) with h | h | h <;>
            (rw [h]; simp)
        have hz₁_mem_t' : vMap z₁ ∈ zhTetFinset t'_j := by
          rw [ht'_finset]
          rcases (by simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hz₁_τj :
              z₁ = τ_j.1 ∨ z₁ = τ_j.2.1 ∨ z₁ = τ_j.2.2) with h | h | h <;>
            (rw [h]; simp)
        have hg_mem : zhTetFinset t'_j \ {v} ∈ lkTris :=
          List.mem_map.mpr ⟨t'_j, List.mem_filter.mpr ⟨ht'_mem, decide_eq_true hv_mem_t'⟩, rfl⟩
        refine ⟨zhTetFinset t'_j \ {v}, hg_mem, ?_, ?_⟩
        · exact Finset.mem_sdiff.mpr ⟨hz₀_mem_t',
            fun h => hInj_vMap.ne hz₀_ne (Finset.mem_singleton.mp h)⟩
        · exact Finset.mem_sdiff.mpr ⟨hz₁_mem_t',
            fun h => hInj_vMap.ne hz₁_ne (Finset.mem_singleton.mp h)⟩
      · exfalso
        have eq1 : w_out = ⟨w₀, hw₀_pair.2⟩ := houtC_all_eq w_out (by rw [houtC_eq]; simp)
        have eq2 : w_out₂ = ⟨w₀, hw₀_pair.2⟩ := houtC_all_eq w_out₂ (by rw [houtC_eq]; simp)
        rw [houtC_eq, eq1, eq2] at houtC_nodup
        simp at houtC_nodup
    · rw [hinC_eq] at hinC_len; simp at hinC_len

  have hSub_fwd : us₂.toFinset.image vMap ⊆ V_lk ∩ C'₁ := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨z, hz_tf, rfl⟩
    have hz : z ∈ us₂ := List.mem_toFinset.mp hz_tf
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    obtain ⟨g, hg, hq_g, _⟩ := hCycleStep ⟨k, hk⟩
    refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem vMap (Finset.mem_univ _)⟩
    dsimp only [V_lk, surf2Verts]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hq_g⟩

  have hReach0 : ∀ (k : ℕ) (hk : k < us₂.length),
      Relation.ReflTransGen R_lk (vMap (us₂[0]'hus₂_pos)) (vMap (us₂[k]'hk)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro hm1
      have hm : m < us₂.length := Nat.lt_of_succ_lt hm1
      have hstep := hCycleStep ⟨m, hm⟩
      dsimp only at hstep
      have hmod : (m + 1) % us₂.length = m + 1 := Nat.mod_eq_of_lt hm1
      have hstep' : R_lk (vMap (us₂[m]'hm)) (vMap (us₂[m + 1]'hm1)) := by
        simpa only [hmod] using hstep
      exact (ih hm).tail hstep'

  have hChSpec : ∀ (a b : Fin C₁.card),
      0 < (fc1tpzChCan tris₂ ι_surf a b).length →
      ∀ (k : ℕ) (hk : k + 1 < (fc1tpzChCan tris₂ ι_surf a b).length),
        ((fc1tpzChCan tris₂ ι_surf a b)[k]'(Nat.lt_of_succ_lt hk),
         (fc1tpzChCan tris₂ ι_surf a b)[k + 1]'hk) ∈ combDirEdges tris₂ := by
    intro a b hpos
    unfold fc1tpzChCan at hpos ⊢
    dsimp only at hpos ⊢
    split_ifs with h_ch
    · intro k hk
      exact ((Classical.choose_spec h_ch).2.2.2.2.1 k hk).2
    · rw [@dif_neg _ (Classical.propDecidable _) h_ch] at hpos
      simp at hpos

  have hMapVOptFalse : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
      (q₀ q₁ q₂ q₃ : Fin n') (z : Fin N₂),
      z ≠ u →
      vMap u ∈ zhTetFinset (q₀, q₁, q₂, q₃) →
      vMap z ∈ zhTetFinset (q₀, q₁, q₂, q₃) →
      ((letI := Classical.propDecidable
        (List.finRange C₁.card).filter (fun i =>
          decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))).length ≤ 1) →
      fc1tpzMapVOpt C₁ N₂ ι_surf t.1 = some q₀ →
      fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 = some q₁ →
      fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 = some q₂ →
      fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 = some q₃ →
      False := by
    intro t q₀ q₁ q₂ q₃ z hz_ne hv_t' hz_t' hin_le h0 h1 h2 h3
    have hex_w : ∀ y : Fin N₂, vMap y ∈ zhTetFinset (q₀, q₁, q₂, q₃) →
        ∃ w ∈ zhTetFinset t, fc1tpzMapVOpt C₁ N₂ ι_surf w = some (vMap y) := by
      intro y hy
      dsimp only [zhTetFinset] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy0 | hy1 | hy2 | hy3
      · exact ⟨t.1, by simp [zhTetFinset], hy0 ▸ h0⟩
      · exact ⟨t.2.1, by simp [zhTetFinset], hy1 ▸ h1⟩
      · exact ⟨t.2.2.1, by simp [zhTetFinset], hy2 ▸ h2⟩
      · exact ⟨t.2.2.2, by simp [zhTetFinset], hy3 ▸ h3⟩
    obtain ⟨w₁, hw₁_t, hw₁_opt⟩ := hex_w u hv_t'
    obtain ⟨w₂, hw₂_t, hw₂_opt⟩ := hex_w z hz_t'
    have hw_ne : w₁ ≠ w₂ := by
      intro hEq
      rw [hEq, hw₂_opt] at hw₁_opt
      exact hz_ne (hInj_vMap (Option.some.inj hw₁_opt))
    have hInC_of_opt : ∀ (w : Fin K.n) (y : Fin N₂),
        w ∈ zhTetFinset t →
        fc1tpzMapVOpt C₁ N₂ ι_surf w = some (vMap y) →
        ∃ hw : w ∈ C₁,
          C₁.equivFin ⟨w, hw⟩ ∈ (letI := Classical.propDecidable
            (List.finRange C₁.card).filter (fun i =>
              decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))) := by
      intro w y hw_t hOpt
      by_cases hw : w ∈ C₁
      · refine ⟨hw, ?_⟩
        rw [List.mem_filter]
        refine ⟨List.mem_finRange _, ?_⟩
        rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
        change vOf (C₁.equivFin ⟨w, hw⟩) ∈ zhTetFinset t
        rw [hvOf_equiv w hw]
        exact hw_t
      · exfalso
        unfold fc1tpzMapVOpt at hOpt
        rw [@dif_neg _ (Classical.propDecidable _) hw] at hOpt
        exact hNe_emb_vMap ⟨w, hw⟩ y (Option.some.inj hOpt)
    obtain ⟨hw₁_C, hj₁_in⟩ := hInC_of_opt w₁ u hw₁_t hw₁_opt
    obtain ⟨hw₂_C, hj₂_in⟩ := hInC_of_opt w₂ z hw₂_t hw₂_opt
    have hj_ne : C₁.equivFin ⟨w₁, hw₁_C⟩ ≠ C₁.equivFin ⟨w₂, hw₂_C⟩ := by
      intro hEq
      exact hw_ne (congrArg Subtype.val (C₁.equivFin.injective hEq))
    set L_in := (letI := Classical.propDecidable
      (List.finRange C₁.card).filter (fun i =>
        decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t)))
    rcases L_in with _ | ⟨a₀, _ | ⟨a₁, tl⟩⟩
    · cases hj₁_in
    · have h1' : C₁.equivFin ⟨w₁, hw₁_C⟩ = a₀ := List.mem_singleton.mp hj₁_in
      have h2' : C₁.equivFin ⟨w₂, hw₂_C⟩ = a₀ := List.mem_singleton.mp hj₂_in
      exact hj_ne (h1'.trans h2'.symm)
    · simp at hin_le

  have hSub_rev : V_lk ∩ C'₁ ⊆ us₂.toFinset.image vMap := by
    intro q hq
    obtain ⟨hq_V, hq_C⟩ := Finset.mem_inter.mp hq
    rcases Finset.mem_image.mp hq_C with ⟨z, _, rfl⟩
    dsimp only [V_lk, surf2Verts] at hq_V
    obtain ⟨_, g, hg, hz_g⟩ := Finset.mem_filter.mp hq_V
    rcases List.mem_map.mp hg with ⟨t', ht'_flt, rfl⟩
    obtain ⟨ht'_mem, hv_dec⟩ := List.mem_filter.mp ht'_flt
    have hv_t' : vMap u ∈ zhTetFinset t' := of_decide_eq_true hv_dec
    obtain ⟨hz_t', hz_not_v⟩ := Finset.mem_sdiff.mp hz_g
    have hz_ne : z ≠ u := fun h => hz_not_v (Finset.mem_singleton.mpr (congrArg vMap h))
    have hFromTri : ∀ τ ∈ tris₂, u ∈ dTriFinset τ → z ∈ dTriFinset τ →
        vMap z ∈ us₂.toFinset.image vMap := by
      intro τ hτ hu_τ hz_τ
      have hu_cases : u = τ.1 ∨ u = τ.2.1 ∨ u = τ.2.2 := by
        simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hu_τ
      have hz_cases : z = τ.1 ∨ z = τ.2.1 ∨ z = τ.2.2 := by
        simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hz_τ
      have hex_arr : ∃ e ∈ combLinkArrows tris₂ u, z = e.1 ∨ z = e.2 := by
        by_cases h1 : u = τ.1
        · refine ⟨(τ.2.1, τ.2.2), List.mem_filterMap.mpr ⟨τ, hτ, ?_⟩, ?_⟩
          · rw [if_pos h1]
          · rcases hz_cases with h | h | h
            · exact False.elim (hz_ne (h.trans h1.symm))
            · exact Or.inl h
            · exact Or.inr h
        · by_cases h2 : u = τ.2.1
          · refine ⟨(τ.2.2, τ.1), List.mem_filterMap.mpr ⟨τ, hτ, ?_⟩, ?_⟩
            · rw [if_neg h1, if_pos h2]
            · rcases hz_cases with h | h | h
              · exact Or.inr h
              · exact False.elim (hz_ne (h.trans h2.symm))
              · exact Or.inl h
          · have h3 : u = τ.2.2 := by
              rcases hu_cases with h | h | h
              · exact False.elim (h1 h)
              · exact False.elim (h2 h)
              · exact h
            refine ⟨(τ.1, τ.2.1), List.mem_filterMap.mpr ⟨τ, hτ, ?_⟩, ?_⟩
            · rw [if_neg h1, if_neg h2, if_pos h3]
            · rcases hz_cases with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact False.elim (hz_ne (h.trans h3.symm))
      obtain ⟨e, he_arr, hz_e⟩ := hex_arr
      have he_map := hPerm.mem_iff.mp he_arr
      rcases List.mem_map.mp he_map with ⟨j, _, hj_eq⟩
      rw [← hj_eq] at hz_e
      have hz_us₂ : z ∈ us₂ := by
        rcases hz_e with rfl | rfl <;> exact List.getElem_mem _
      exact Finset.mem_image_of_mem vMap (List.mem_toFinset.mpr hz_us₂)
    rcases List.mem_flatMap.mp ht'_mem with ⟨t, _, ht'⟩
    let inC_t : List (Fin C₁.card) :=
      letI := Classical.propDecidable
      (List.finRange C₁.card).filter (fun i =>
        decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))
    let outC_t : List {w : Fin K.n // w ∉ C₁} :=
      letI := Classical.propDecidable
      (List.finRange K.n).filterMap (fun w =>
        if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)
    rcases hin : inC_t with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, tl_in⟩⟩⟩⟩
    · have hin_le : inC_t.length ≤ 1 := by rw [hin]; simp
      dsimp only [inC_t] at hin hin_le
      unfold fc1tpzEmitTet at ht'
      rw [hin] at ht'
      rcases hout : outC_t with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, _ | _⟩⟩⟩⟩ <;>
        (dsimp only [outC_t] at hout; rw [hout] at ht'; dsimp only at ht')
      · cases ht'
      · cases ht'
      · cases ht'
      · cases ht'
      · exfalso
        rcases h0 : fc1tpzMapVOpt C₁ N₂ ι_surf t.1 with _ | q₀
        · rw [h0] at ht'; dsimp only at ht'; cases ht'
        rcases h1 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 with _ | q₁
        · rw [h0, h1] at ht'; dsimp only at ht'; cases ht'
        rcases h2 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 with _ | q₂
        · rw [h0, h1, h2] at ht'; dsimp only at ht'; cases ht'
        rcases h3 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 with _ | q₃
        · rw [h0, h1, h2, h3] at ht'; dsimp only at ht'; cases ht'
        rw [h0, h1, h2, h3] at ht'
        dsimp only at ht'
        rw [List.mem_singleton.mp ht'] at hv_t' hz_t'
        exact hMapVOptFalse t q₀ q₁ q₂ q₃ z hz_ne hv_t' hz_t' hin_le h0 h1 h2 h3
      · cases ht'
    · have hin_le : inC_t.length ≤ 1 := by rw [hin]; simp
      dsimp only [inC_t] at hin hin_le
      unfold fc1tpzEmitTet at ht'
      rw [hin] at ht'
      rcases hout : outC_t with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩⟩ <;>
        (dsimp only [outC_t] at hout; rw [hout] at ht'; dsimp only at ht')
      · cases ht'
      · cases ht'
      · cases ht'
      · exfalso
        rcases h0 : fc1tpzMapVOpt C₁ N₂ ι_surf t.1 with _ | q₀
        · rw [h0] at ht'; dsimp only at ht'; cases ht'
        rcases h1 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 with _ | q₁
        · rw [h0, h1] at ht'; dsimp only at ht'; cases ht'
        rcases h2 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 with _ | q₂
        · rw [h0, h1, h2] at ht'; dsimp only at ht'; cases ht'
        rcases h3 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 with _ | q₃
        · rw [h0, h1, h2, h3] at ht'; dsimp only at ht'; cases ht'
        rw [h0, h1, h2, h3] at ht'
        dsimp only at ht'
        rw [List.mem_singleton.mp ht'] at hv_t' hz_t'
        exact hMapVOptFalse t q₀ q₁ q₂ q₃ z hz_ne hv_t' hz_t' hin_le h0 h1 h2 h3
      · cases ht'
    · dsimp only [inC_t] at hin
      unfold fc1tpzEmitTet at ht'
      rw [hin] at ht'
      rcases hout : outC_t with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩ <;>
        (dsimp only [outC_t] at hout; rw [hout] at ht'; dsimp only at ht')
      · cases ht'
      · cases ht'
      · rcases List.mem_map.mp ht' with ⟨k, _, hk_eq⟩
        let ch := fc1tpzChCan tris₂ ι_surf i₀ i₁
        have hk1 : k.val + 1 < ch.length := Nat.add_lt_of_lt_sub k.isLt
        have hch_pos : 0 < ch.length := by omega
        have hedge : (ch[k.val]'(Nat.lt_of_succ_lt hk1), ch[k.val + 1]'hk1) ∈ combDirEdges tris₂ :=
          hChSpec i₀ i₁ hch_pos k.val hk1
        rcases List.mem_flatMap.mp hedge with ⟨τ, hτ, hpair⟩
        have hu₀₁_τ : ch[k.val]'(Nat.lt_of_succ_lt hk1) ∈ dTriFinset τ ∧
            ch[k.val + 1]'hk1 ∈ dTriFinset τ := by
          rcases List.mem_cons.mp hpair with h | hpair1
          · obtain ⟨h0, h1⟩ := Prod.mk.inj h; simp [dTriFinset, h0, h1]
          · rcases List.mem_cons.mp hpair1 with h | hpair2
            · obtain ⟨h0, h1⟩ := Prod.mk.inj h; simp [dTriFinset, h0, h1]
            · obtain ⟨h0, h1⟩ := Prod.mk.inj (List.mem_singleton.mp hpair2)
              simp [dTriFinset, h0, h1]
        rw [← hk_eq] at hv_t' hz_t'
        have hex_in_pair : ∀ (q_a q_b : {w : Fin K.n // w ∉ C₁}) (y : Fin N₂),
            vMap y ∈ zhTetFinset
              (fc1tpzEmbOut C₁ N₂ q_a,
               fc1tpzEmbOut C₁ N₂ q_b,
               fc1tpzVMap C₁ N₂ (ch[k.val]'(Nat.lt_of_succ_lt hk1)),
               fc1tpzVMap C₁ N₂ (ch[k.val + 1]'hk1)) →
            y ∈ dTriFinset τ := by
          intro q_a q_b y hy
          dsimp only [zhTetFinset] at hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with h | h | h | h
          · exact False.elim (hNe_emb_vMap _ y h.symm)
          · exact False.elim (hNe_emb_vMap _ y h.symm)
          · exact hInj_vMap h ▸ hu₀₁_τ.1
          · exact hInj_vMap h ▸ hu₀₁_τ.2
        exact hFromTri τ hτ (hex_in_pair _ _ u hv_t') (hex_in_pair _ _ z hz_t')
      · cases ht'
    · dsimp only [inC_t] at hin
      unfold fc1tpzEmitTet at ht'
      rw [hin] at ht'
      rcases hout : outC_t with _ | ⟨w_out, _ | _⟩ <;>
        (dsimp only [outC_t] at hout; rw [hout] at ht'; dsimp only at ht')
      · cases ht'
      · revert ht'
        generalize (tris_ori.find? _) = fOpt
        rintro ht'
        rcases fOpt with _ | σ
        · cases ht'
        · dsimp only at ht'
          rcases List.mem_map.mp ht' with ⟨τ, hτ_patch, hτ_eq⟩
          have hτ : τ ∈ tris₂ := (List.mem_filter.mp hτ_patch).1
          have ht'_finset : zhTetFinset t' =
              {emb_out w_out, vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
            rw [← hτ_eq]
            dsimp only [emb_out, vMap]
            split_ifs
            · rfl
            · dsimp only [zhTetFinset]
              rw [Finset.pair_comm]
          have hex_in_tri : ∀ y : Fin N₂, vMap y ∈ zhTetFinset t' → y ∈ dTriFinset τ := by
            intro y hy
            rw [ht'_finset] at hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with h | h | h | h
            · exact False.elim (hNe_emb_vMap w_out y h.symm)
            · simp [dTriFinset, hInj_vMap h]
            · simp [dTriFinset, hInj_vMap h]
            · simp [dTriFinset, hInj_vMap h]
          exact hFromTri τ hτ (hex_in_tri u hv_t') (hex_in_tri z hz_t')
      · cases ht'
    · dsimp only [inC_t] at hin
      unfold fc1tpzEmitTet at ht'
      rw [hin] at ht'
      rcases hout : outC_t with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;>
        (dsimp only [outC_t] at hout; rw [hout] at ht'; dsimp only at ht'; cases ht')

  have hEq_ring : V_lk ∩ C'₁ = us₂.toFinset.image vMap :=
    Finset.Subset.antisymm hSub_rev hSub_fwd

  have hNonempty : (V_lk ∩ C'₁).Nonempty := by
    rw [hEq_ring]
    exact ⟨vMap (us₂[0]'hus₂_pos),
      Finset.mem_image_of_mem vMap (List.mem_toFinset.mpr (List.getElem_mem _))⟩

  have hCard_eq : (V_lk ∩ C'₁).card = d₂ := by
    rw [hEq_ring, Finset.card_image_of_injective _ hInj_vMap,
        List.toFinset_card_of_nodup hus₂_nodup, hd₂_eq]

  have hRTG_symm : ∀ {x y : Fin n'},
      Relation.ReflTransGen R_lk x y → Relation.ReflTransGen R_lk y x := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rcases hbc with ⟨g, hg, hx, hy⟩
      exact ih.head ⟨g, hg, hy, hx⟩

  have hConn : ∀ q₁ ∈ V_lk ∩ C'₁, ∀ q₂ ∈ V_lk ∩ C'₁,
      Relation.ReflTransGen R_lk q₁ q₂ := by
    intro q₁ hq₁ q₂ hq₂
    rw [hEq_ring] at hq₁ hq₂
    rcases Finset.mem_image.mp hq₁ with ⟨z₁, hz₁_tf, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨z₂, hz₂_tf, rfl⟩
    obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz₁_tf)
    obtain ⟨k₂, hk₂, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz₂_tf)
    exact (hRTG_symm (hReach0 k₁ hk₁)).trans (hReach0 k₂ hk₂)

  exact ⟨hTrichotomy, hNonempty, hCard_eq, hConn⟩


theorem fc1tpzvt_patch_int_outside_and_facets : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (X₀ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n))
      (C₁ : Finset (Fin K.n))
      (tris_ori : List (CombTri C₁.card))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)),
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
      IsFC1TSelectedTorus W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori →
      IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf →
      IsFC1TSurfPatchSpec tris_ori N₂ tris₂ ι_surf →
      (let K' := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
       let C'₁ : Finset (Fin K'.n) := Finset.univ.image (fc1tpzVMap C₁ N₂)
       ∀ (u : Fin N₂) (σ : CombTri C₁.card),
         σ ∈ tris_ori →
         (∀ i ∈ dTriFinset σ, 0 < ι_surf (Pi.single u 1) i) →
         (let v := fc1tpzVMap C₁ N₂ u
          let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {v})
          let V_lk := surf2Verts K'.n lkTris
          let d₂ := (tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))).length
          lkTris.length = 2 * d₂ ∧
          (V_lk \ C'₁).card = 2 ∧
          (∀ q ∈ V_lk \ C'₁, ∃ q' ∈ V_lk ∩ C'₁, ∃ g ∈ lkTris, q ∈ g ∧ q' ∈ g))) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch _K' _C'₁ u σ hσ hPos _v _lkTris _V_lk _d₂
  let N_out : ℕ := fc1tpzNOut C₁
  let emb_out : {w : Fin K.n // w ∉ C₁} → Fin (N_out + N₂) := fc1tpzEmbOut C₁ N₂
  let vMap : Fin N₂ → Fin (N_out + N₂) := fc1tpzVMap C₁ N₂
  let C'₁₀ : Finset (Fin (N_out + N₂)) := Finset.univ.image vMap
  let v₀ : Fin (N_out + N₂) := vMap u
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
  let emitTet := fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf
  let emit_v := fun t => (emitTet t).filter (fun t' => decide (v₀ ∈ zhTetFinset t'))
  let lkTris₀ : List (Finset (Fin (N_out + N₂))) :=
    ((K.tets.flatMap emitTet).filter (fun t' => decide (v₀ ∈ zhTetFinset t'))).map
      (fun t' => zhTetFinset t' \ {v₀})
  let V_lk₀ : Finset (Fin (N_out + N₂)) := surf2Verts (N_out + N₂) lkTris₀
  let L_u : List (CombTri N₂) := tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))
  let d₂ : ℕ := L_u.length

  
  have hInstFin : ∀ m : ℕ,
      (fun a b : Fin m => Classical.propDecidable (a = b)) = instDecidableEqFin m :=
    fun _ => Subsingleton.elim _ _
  have hItePos : ∀ {α : Type} {P : Prop} {inst : Decidable P} (_h : P) (x y : α),
      @ite α P inst x y = x := by
    intro α P inst h x y
    cases inst with
    | isFalse hn => exact False.elim (hn h)
    | isTrue _ => rfl
  have hIteNeg : ∀ {α : Type} {P : Prop} {inst : Decidable P} (_h : ¬ P) (x y : α),
      @ite α P inst x y = y := by
    intro α P inst h x y
    cases inst with
    | isFalse _ => rfl
    | isTrue hp => exact False.elim (h hp)
  have hDitePos : ∀ {α : Type} {P : Prop} {inst : Decidable P} (h : P)
      (t : P → α) (e : ¬ P → α), @dite α P inst t e = t h := by
    intro α P inst h t e
    cases inst with
    | isFalse hn => exact False.elim (hn h)
    | isTrue _ => rfl
  have hDiteNeg : ∀ {α : Type} {P : Prop} {inst : Decidable P} (h : ¬ P)
      (t : P → α) (e : ¬ P → α), @dite α P inst t e = e h := by
    intro α P inst h t e
    cases inst with
    | isFalse _ => rfl
    | isTrue hp => exact False.elim (h hp)

  have hVOfInj : Function.Injective vOf :=
    Subtype.val_injective.comp C₁.equivFin.symm.injective
  have hVOfMem : ∀ i : Fin C₁.card, vOf i ∈ C₁ := fun i => (C₁.equivFin.symm i).2
  have hVOfEquiv : ∀ (w : Fin K.n) (hw : w ∈ C₁), vOf (C₁.equivFin ⟨w, hw⟩) = w :=
    fun w hw => congrArg Subtype.val (C₁.equivFin.symm_apply_apply ⟨w, hw⟩)
  have hEmbInj : Function.Injective emb_out := by
    intro x₁ x₂ hEq
    have h1 := Fin.castAdd_injective N_out N₂ hEq
    have h2 := (fc1tpzOutFinset C₁).equivFin.injective h1
    have h3 : x₁.1 = x₂.1 := congrArg (fun z : ↥(fc1tpzOutFinset C₁) => z.1) h2
    exact Subtype.ext h3
  have hVMapInj : Function.Injective vMap := Fin.natAdd_injective N₂ N_out
  have hEmbNeVMap : ∀ (x : {w : Fin K.n // w ∉ C₁}) (z : Fin N₂), emb_out x ≠ vMap z := by
    intro x z hEq
    have hlt : (emb_out x).val < N_out := Fin.castAdd_lt N₂ _
    have hval : (vMap z).val = N_out + z.val := Fin.val_natAdd N_out z
    have heq_val : (emb_out x).val = (vMap z).val := congrArg Fin.val hEq
    omega
  have hEmbNotInC' : ∀ x : {w : Fin K.n // w ∉ C₁}, emb_out x ∉ C'₁₀ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, _, hz⟩
    exact hEmbNeVMap x z hz.symm
  have hVMapInC' : ∀ z : Fin N₂, vMap z ∈ C'₁₀ :=
    fun z => Finset.mem_image_of_mem vMap (Finset.mem_univ z)

  
  obtain ⟨_, hC1_sub_X0, _, _, _, hOri1, hNodup1, hF1_iff, _, _, _, _, _, _, _⟩ := id hSel
  have hOri2 : IsClosedOriSurf2 N₂ tris₂ := hRef.1
  have hDist_σ : σ.1 ≠ σ.2.1 ∧ σ.2.1 ≠ σ.2.2 ∧ σ.2.2 ≠ σ.1 := hOri1.2.2.2.1 σ hσ
  have hNotSingle : ∀ a₀ : Fin C₁.card, ι_surf (Pi.single u 1) ≠ Pi.single a₀ 1 := by
    intro a₀ hEq
    let j : Fin C₁.card := if σ.1 = a₀ then σ.2.1 else σ.1
    have hj_ne : j ≠ a₀ := by
      dsimp only [j]
      by_cases h1 : σ.1 = a₀
      · rw [hItePos h1]
        intro h2
        exact hDist_σ.1 (h1.trans h2.symm)
      · rw [hIteNeg h1]
        exact h1
    have hj_σ : j ∈ dTriFinset σ := by
      dsimp only [j, dTriFinset]
      by_cases h1 : σ.1 = a₀
      · rw [hItePos h1]; simp
      · rw [hIteNeg h1]; simp
    have hpos_j : 0 < ι_surf (Pi.single u 1) j := hPos j hj_σ
    have hzero_j : ι_surf (Pi.single u 1) j = 0 := by
      rw [hEq]
      exact Pi.single_eq_of_ne hj_ne 1
    linarith
  have hNotPair : ∀ a b : Fin C₁.card,
      ι_surf (Pi.single u 1) ∉ simplexCarrier C₁.card {a, b} := by
    intro a b hMem
    have hInAB : ∀ i ∈ dTriFinset σ, i = a ∨ i = b := by
      intro i hi
      by_contra hni
      have hni' : i ∉ ({a, b} : Finset (Fin C₁.card)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hni (Or.inl h), fun h => hni (Or.inr h)⟩
      have h0 := hMem.2.2 i hni'
      linarith [hPos i hi]
    have h1 := hInAB σ.1 (by simp [dTriFinset])
    have h2 := hInAB σ.2.1 (by simp [dTriFinset])
    have h3 := hInAB σ.2.2 (by simp [dTriFinset])
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b <;> rcases h3 with h3a | h3b
    · exact hDist_σ.1 (h1a.trans h2a.symm)
    · exact hDist_σ.1 (h1a.trans h2a.symm)
    · exact hDist_σ.2.2 (h3a.trans h1a.symm)
    · exact hDist_σ.2.1 (h2b.trans h3b.symm)
    · exact hDist_σ.2.1 (h2a.trans h3a.symm)
    · exact hDist_σ.2.2 (h3b.trans h1b.symm)
    · exact hDist_σ.1 (h1b.trans h2b.symm)
    · exact hDist_σ.1 (h1b.trans h2b.symm)

  have hMapVOpt_ne : ∀ w : Fin K.n, fc1tpzMapVOpt C₁ N₂ ι_surf w ≠ some v₀ := by
    intro w hOpt
    unfold fc1tpzMapVOpt at hOpt
    by_cases hw : w ∈ C₁
    · rw [hDitePos hw] at hOpt
      cases h_find : (letI := Classical.propDecidable
          (List.finRange N₂).find? (fun u' =>
            decide (ι_surf (Pi.single u' 1) = Pi.single (C₁.equivFin ⟨w, hw⟩) 1))) with
      | none =>
        rw [h_find] at hOpt
        cases hOpt
      | some u' =>
        rw [h_find] at hOpt
        simp only [Option.map_some, Option.some.injEq] at hOpt
        have hu'_eq : u' = u := hVMapInj hOpt
        have hdec := List.find?_some h_find
        have hSurfEq := @of_decide_eq_true _ (Classical.propDecidable _) hdec
        rw [hInstFin N₂, hInstFin C₁.card, hu'_eq] at hSurfEq
        exact hNotSingle (C₁.equivFin ⟨w, hw⟩) hSurfEq
    · rw [hDiteNeg hw] at hOpt
      simp only [Option.some.injEq] at hOpt
      exact hEmbNeVMap ⟨w, hw⟩ u hOpt

  
  let P_σ : List (CombTri N₂) := fc1tpPatchTris σ tris₂ ι_surf
  have hCardσ : (dTriFinset σ).card = 3 := by
    dsimp only [dTriFinset]
    have hnot1 : σ.1 ∉ ({σ.2.1, σ.2.2} : Finset (Fin C₁.card)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hDist_σ.1, hDist_σ.2.2.symm⟩
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair hDist_σ.2.1]
  have hAllInP : ∀ τ ∈ tris₂, u ∈ dTriFinset τ → τ ∈ P_σ := by
    intro τ hτ hu_τ
    obtain ⟨σ', hσ', hτ_P'⟩ := (hPatch.1 τ hτ).exists
    have hMemP' : ∀ u' ∈ dTriFinset τ,
        ι_surf (Pi.single u' 1) ∈ simplexCarrier C₁.card (dTriFinset σ') := by
      have hd := (List.mem_filter.mp hτ_P').2
      have hm := @of_decide_eq_true _ (Classical.propDecidable _) hd
      rwa [hInstFin N₂] at hm
    have hu_carr' := hMemP' u hu_τ
    have hSub_σ : dTriFinset σ ⊆ dTriFinset σ' := by
      intro i hi
      by_contra hni
      have h0 := hu_carr'.2.2 i hni
      linarith [hPos i hi]
    have hCard_σ'_le : (dTriFinset σ').card ≤ 3 := by
      dsimp only [dTriFinset]
      have hle1 := Finset.card_insert_le σ'.1 ({σ'.2.1, σ'.2.2} : Finset (Fin C₁.card))
      have hle2 := Finset.card_insert_le σ'.2.1 ({σ'.2.2} : Finset (Fin C₁.card))
      rw [Finset.card_singleton] at hle2
      omega
    have hSetEq : dTriFinset σ = dTriFinset σ' :=
      Finset.eq_of_subset_of_card_le hSub_σ (by omega)
    have hσ_eq : σ = σ' :=
      (List.nodup_map_iff_inj_on hOri1.2.2.1).mp hNodup1 σ hσ σ' hσ' hSetEq
    dsimp only [P_σ]
    rwa [hσ_eq]
  have hFilterP : P_σ.filter (fun τ => decide (u ∈ dTriFinset τ)) = L_u := by
    dsimp only [P_σ, fc1tpPatchTris, L_u]
    rw [List.filter_filter]
    refine List.filter_congr (fun τ hτ => ?_)
    by_cases hu : u ∈ dTriFinset τ
    · have hτP : τ ∈ P_σ := hAllInP τ hτ hu
      have hp_true := (List.mem_filter.mp hτP).2
      simp [hu, hp_true]
    · simp [hu]

  obtain ⟨us₂, _, _, hus₂_len, hPerm_u⟩ := hOri2.2.2.2.2.2.2.1 u
  have hArrows_len : (combLinkArrows tris₂ u).length = us₂.length := by
    rw [hPerm_u.length_eq, List.length_map, List.length_finRange]
  have hArrows_ne : combLinkArrows tris₂ u ≠ [] := by
    intro hNil
    rw [hNil, List.length_nil] at hArrows_len
    omega
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil (combLinkArrows tris₂ u) hArrows_ne
  obtain ⟨τ₀, hτ₀_tris2, hτ₀_opt⟩ := List.mem_filterMap.mp he₀
  have hu_τ0 : u ∈ dTriFinset τ₀ := by
    dsimp only [dTriFinset]
    by_cases h1 : u = τ₀.1
    · simp [h1]
    · by_cases h2 : u = τ₀.2.1
      · simp [h2]
      · by_cases h3 : u = τ₀.2.2
        · simp [h3]
        · simp [h1, h2, h3] at hτ₀_opt
  have hτ₀_Lu : τ₀ ∈ L_u := List.mem_filter.mpr ⟨hτ₀_tris2, decide_eq_true hu_τ0⟩
  have hDist_τ0 := hOri2.2.2.2.1 τ₀ hτ₀_tris2
  let z₀ : Fin N₂ := if u = τ₀.1 then τ₀.2.1 else τ₀.1
  have hz₀_in : z₀ ∈ dTriFinset τ₀ := by
    dsimp only [z₀, dTriFinset]
    by_cases h1 : u = τ₀.1 <;> simp [h1]
  have hz₀_ne : z₀ ≠ u := by
    dsimp only [z₀]
    by_cases h1 : u = τ₀.1
    · rw [hItePos h1]
      intro hEq
      exact hDist_τ0.1 (h1.symm.trans hEq.symm)
    · rw [hIteNeg h1]
      exact Ne.symm h1

  
  obtain ⟨hFC1_K, _, _, _, _, _, _, _, _, _, _, hNoSubX0, _, _, _, _, _, hSidesK, _, _, _⟩ :=
    id hState
  have hKTetCard4 : ∀ t ∈ K.tets, (zhTetFinset t).card = 4 := hFC1_K.2.2.1
  have hKFaceMult := hFC1_K.2.2.2.2.1
  let f_σ : Finset (Fin K.n) := (dTriFinset σ).image vOf
  have hf_σ_card : f_σ.card = 3 := by
    rw [Finset.card_image_of_injective _ hVOfInj, hCardσ]
  have hf_σ_C1 : f_σ ⊆ C₁ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact hVOfMem i
  have hf_σ_eq3 : f_σ = {vOf σ.1, vOf σ.2.1, vOf σ.2.2} := by
    ext y
    simp [f_σ, dTriFinset]
  have hf_σ_surf : f_σ ∈ fc1SurfTris K X₀ :=
    (List.mem_filter.mp ((hF1_iff f_σ).mpr ⟨σ, hσ, hf_σ_eq3⟩)).1

  have hCt_le3 : ∀ t ∈ K.tets, (zhTetFinset t ∩ C₁).card ≤ 3 := by
    intro t ht
    have hle4 : (zhTetFinset t ∩ C₁).card ≤ 4 := by
      rw [← hKTetCard4 t ht]
      exact Finset.card_le_card Finset.inter_subset_left
    by_contra hgt3
    have heq4 : (zhTetFinset t ∩ C₁).card = 4 := by omega
    have hEqSet : zhTetFinset t ∩ C₁ = zhTetFinset t :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hKTetCard4 t ht, heq4])
    have hSubC1 : zhTetFinset t ⊆ C₁ := by
      rw [← hEqSet]
      exact Finset.inter_subset_right
    exact hNoSubX0 t ht (hSubC1.trans hC1_sub_X0)

  have hStarApex : ∀ t ∈ K.tets, f_σ ⊆ zhTetFinset t →
      zhTetFinset t ∩ C₁ = f_σ ∧
      ∃ (w_t : Fin K.n), w_t ∉ C₁ ∧ w_t ∈ zhTetFinset t \ f_σ ∧ zhTetFinset t \ C₁ = {w_t} := by
    intro t ht hf_t
    have hf_sub_inter : f_σ ⊆ zhTetFinset t ∩ C₁ :=
      Finset.subset_inter hf_t hf_σ_C1
    have hle3 := hCt_le3 t ht
    have hInterEq : zhTetFinset t ∩ C₁ = f_σ :=
      (Finset.eq_of_subset_of_card_le hf_sub_inter (by rw [hf_σ_card]; exact hle3)).symm
    have hSdiffEq : zhTetFinset t \ C₁ = zhTetFinset t \ f_σ := by
      ext y
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨hyt, hynC⟩
        exact ⟨hyt, fun hyf => hynC (hf_σ_C1 hyf)⟩
      · rintro ⟨hyt, hynf⟩
        refine ⟨hyt, fun hyC => hynf ?_⟩
        rw [← hInterEq]
        exact Finset.mem_inter.mpr ⟨hyt, hyC⟩
    have hCardSplit := Finset.card_inter_add_card_sdiff (zhTetFinset t) C₁
    rw [hInterEq, hf_σ_card, hKTetCard4 t ht] at hCardSplit
    have hSdiffCard1 : (zhTetFinset t \ C₁).card = 1 := by omega
    obtain ⟨w_t, hw_t_eq⟩ := Finset.card_eq_one.mp hSdiffCard1
    have hw_t_mem : w_t ∈ zhTetFinset t \ C₁ := by
      rw [hw_t_eq]
      exact Finset.mem_singleton_self w_t
    refine ⟨hInterEq, w_t, (Finset.mem_sdiff.mp hw_t_mem).2, ?_, hw_t_eq⟩
    rw [← hSdiffEq]
    exact hw_t_mem

  obtain ⟨⟨t_neg, ht_neg, hf_neg, hSig_neg⟩, ⟨t_pos, ht_pos, hf_pos, hSig_pos⟩⟩ :=
    hSidesK f_σ hf_σ_surf
  obtain ⟨hInter_neg, w_neg, hw_neg_not, hw_neg_sdiff, hOut_neg⟩ := hStarApex t_neg ht_neg hf_neg
  obtain ⟨hInter_pos, w_pos, hw_pos_not, hw_pos_sdiff, hOut_pos⟩ := hStarApex t_pos ht_pos hf_pos
  have hVal_neg : σ_side w_neg = -1 := hSig_neg w_neg hw_neg_sdiff
  have hVal_pos : σ_side w_pos = 1 := hSig_pos w_pos hw_pos_sdiff
  have hw_ne : w_pos ≠ w_neg := by
    intro hEq
    rw [hEq, hVal_neg] at hVal_pos
    omega
  have ht_ne : t_pos ≠ t_neg := by
    intro hEq
    have hSingEq : ({w_pos} : Finset (Fin K.n)) = {w_neg} := by
      rw [← hOut_pos, hEq, hOut_neg]
    have hm : w_pos ∈ ({w_neg} : Finset (Fin K.n)) := by
      rw [← hSingEq]
      exact Finset.mem_singleton_self w_pos
    exact hw_ne (Finset.mem_singleton.mp hm)

  let T_f := K.tets.filter (fun t => decide (f_σ ⊆ zhTetFinset t))
  have ht_pos_Tf : t_pos ∈ T_f := List.mem_filter.mpr ⟨ht_pos, decide_eq_true hf_pos⟩
  have ht_neg_Tf : t_neg ∈ T_f := List.mem_filter.mpr ⟨ht_neg, decide_eq_true hf_neg⟩
  have hTf_len : T_f.length = 1 ∨ T_f.length = 2 :=
    hKFaceMult f_σ hf_σ_card ⟨t_pos, ht_pos, hf_pos⟩
  have hTf_cases : T_f = [t_pos, t_neg] ∨ T_f = [t_neg, t_pos] := by
    rcases hTf : T_f with _ | ⟨t₁, _ | ⟨t₂, _ | ⟨t₃, tl⟩⟩⟩
    · rw [hTf] at hTf_len; simp at hTf_len
    · rw [hTf] at ht_pos_Tf ht_neg_Tf
      simp only [List.mem_singleton] at ht_pos_Tf ht_neg_Tf
      exact False.elim (ht_ne (ht_pos_Tf.trans ht_neg_Tf.symm))
    · rw [hTf] at ht_pos_Tf ht_neg_Tf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_pos_Tf ht_neg_Tf
      rcases ht_pos_Tf with rfl | rfl <;> rcases ht_neg_Tf with rfl | rfl
      · exact False.elim (ht_ne rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (ht_ne rfl)
    · rw [hTf] at hTf_len; simp at hTf_len

  
  let inCOf : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → List (Fin C₁.card) :=
    fun t =>
      letI := Classical.propDecidable
      (List.finRange C₁.card).filter (fun i =>
        decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))
  let outCOf : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → List {w : Fin K.n // w ∉ C₁} :=
    fun t =>
      letI := Classical.propDecidable
      (List.finRange K.n).filterMap (fun w =>
        if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)
  let emitBody : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) →
      List (Fin C₁.card) → List {w : Fin K.n // w ∉ C₁} →
      List (Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂)) :=
    fun t inC outC =>
      letI := Classical.propDecidable
      match inC, outC with
      | [], [_, _, _, _] =>
          match fc1tpzMapVOpt C₁ N₂ ι_surf t.1, fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1,
                fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1, fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 with
          | some q₀, some q₁, some q₂, some q₃ => [(q₀, q₁, q₂, q₃)]
          | _, _, _, _ => []
      | [_], [_, _, _] =>
          match fc1tpzMapVOpt C₁ N₂ ι_surf t.1, fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1,
                fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1, fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 with
          | some q₀, some q₁, some q₂, some q₃ => [(q₀, q₁, q₂, q₃)]
          | _, _, _, _ => []
      | [a, b], [x_a, x_b] =>
          let va := (C₁.equivFin.symm a).1
          let vb := (C₁.equivFin.symm b).1
          let w₀ := if zhTetHasOrientedFace t x_b.1 va vb then x_a else x_b
          let w₁ := if zhTetHasOrientedFace t x_b.1 va vb then x_b else x_a
          let ch := fc1tpzChCan tris₂ ι_surf a b
          (List.finRange (ch.length - 1)).map (fun (k : Fin (ch.length - 1)) =>
            let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
            let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
            (fc1tpzEmbOut C₁ N₂ w₀, fc1tpzEmbOut C₁ N₂ w₁,
             fc1tpzVMap C₁ N₂ u₀, fc1tpzVMap C₁ N₂ u₁))
      | [i₀, i₁, i₂], [w] =>
          match tris_ori.find? (fun σ =>
            decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))) with
          | some σ =>
              let v₀ := (C₁.equivFin.symm σ.1).1
              let v₁ := (C₁.equivFin.symm σ.2.1).1
              let v₂ := (C₁.equivFin.symm σ.2.2).1
              let posOri := zhTetHasOrientedFace t v₀ v₁ v₂
              (fc1tpPatchTris σ tris₂ ι_surf).map (fun (τ : CombTri N₂) =>
                if posOri then
                  (fc1tpzEmbOut C₁ N₂ w, fc1tpzVMap C₁ N₂ τ.1,
                   fc1tpzVMap C₁ N₂ τ.2.1, fc1tpzVMap C₁ N₂ τ.2.2)
                else
                  (fc1tpzEmbOut C₁ N₂ w, fc1tpzVMap C₁ N₂ τ.1,
                   fc1tpzVMap C₁ N₂ τ.2.2, fc1tpzVMap C₁ N₂ τ.2.1))
          | none => []
      | _, _ => []
  have hEmitDef : ∀ t, emitTet t = emitBody t (inCOf t) (outCOf t) := by
    intro t
    dsimp only [emitTet, fc1tpzEmitTet, emitBody, inCOf, outCOf]
    generalize (letI := Classical.propDecidable
      (List.finRange C₁.card).filter (fun i =>
        decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))) = L_in
    generalize (letI := Classical.propDecidable
      (List.finRange K.n).filterMap (fun w =>
        if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then
          some (⟨w, hw.2⟩ : {w : Fin K.n // w ∉ C₁})
        else none)) = L_out
    rcases L_in with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, tl_in⟩⟩⟩⟩
    · rcases L_out with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · dsimp only
        cases fc1tpzMapVOpt C₁ N₂ ι_surf t.1 <;>
        cases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 <;>
        cases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 <;>
        cases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 <;> rfl
      · rfl
    · rcases L_out with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · dsimp only
        cases fc1tpzMapVOpt C₁ N₂ ι_surf t.1 <;>
        cases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 <;>
        cases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 <;>
        cases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 <;> rfl
      · rfl
    · rcases L_out with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩ <;> rfl
    · rcases L_out with _ | ⟨x_w, _ | _⟩
      · rfl
      · dsimp only
        cases (letI := Classical.propDecidable
          tris_ori.find? (fun σ' =>
            decide (dTriFinset σ' = ({a₀, a₁, a₂} : Finset (Fin C₁.card))))) <;> rfl
      · rfl
    · rfl

  have hEmitEmpty : ∀ t ∈ K.tets, ¬ (f_σ ⊆ zhTetFinset t) → emit_v t = [] := by
    intro t _ht hNotSub
    rw [List.filter_eq_nil_iff]
    intro t' ht' hv_dec
    have hv_t' : v₀ ∈ zhTetFinset t' := of_decide_eq_true hv_dec
    rw [hEmitDef t] at ht'
    have hInC_mem : ∀ i : Fin C₁.card, i ∈ inCOf t → vOf i ∈ zhTetFinset t := by
      intro i hi
      exact @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hi).2
    have hCheckMap4 :
        t' ∈ (match fc1tpzMapVOpt C₁ N₂ ι_surf t.1, fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1,
                    fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1, fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 with
              | some q₀, some q₁, some q₂, some q₃ => [(q₀, q₁, q₂, q₃)]
              | _, _, _, _ => []) → False := by
      intro hm
      cases h0 : fc1tpzMapVOpt C₁ N₂ ι_surf t.1 with
      | none => rw [h0] at hm; cases hm
      | some q₀ =>
        cases h1 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 with
        | none => rw [h0, h1] at hm; cases hm
        | some q₁ =>
          cases h2 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 with
          | none => rw [h0, h1, h2] at hm; cases hm
          | some q₂ =>
            cases h3 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 with
            | none => rw [h0, h1, h2, h3] at hm; cases hm
            | some q₃ =>
              rw [h0, h1, h2, h3] at hm
              simp only [List.mem_singleton] at hm
              rw [hm] at hv_t'
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_t'
              rcases hv_t' with rfl | rfl | rfl | rfl
              · exact hMapVOpt_ne t.1 h0
              · exact hMapVOpt_ne t.2.1 h1
              · exact hMapVOpt_ne t.2.2.1 h2
              · exact hMapVOpt_ne t.2.2.2 h3
    rcases hin : inCOf t with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, tl_in⟩⟩⟩⟩
    · rcases hout : outCOf t with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩
      · rw [hin, hout] at ht'; cases ht'
      · rw [hin, hout] at ht'; cases ht'
      · rw [hin, hout] at ht'; cases ht'
      · rw [hin, hout] at ht'; cases ht'
      · rw [hin, hout] at ht'; exact hCheckMap4 ht'
      · rw [hin, hout] at ht'; cases ht'
    · rcases hout : outCOf t with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
      · rw [hin, hout] at ht'; cases ht'
      · rw [hin, hout] at ht'; cases ht'
      · rw [hin, hout] at ht'; cases ht'
      · rw [hin, hout] at ht'; exact hCheckMap4 ht'
      · rw [hin, hout] at ht'; cases ht'
    · rcases hout : outCOf t with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩
      · rw [hin, hout] at ht'; cases ht'
      · rw [hin, hout] at ht'; cases ht'
      · rw [hin, hout] at ht'
        dsimp only [emitBody] at ht'
        rcases List.mem_map.mp ht' with ⟨k, _, hk_eq⟩
        rw [← hk_eq] at hv_t'
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_t'
        let ch := fc1tpzChCan tris₂ ι_surf a₀ a₁
        have hu_ch : u ∈ ch := by
          rcases hv_t' with hEq | hEq | hEq | hEq
          · exact False.elim (hEmbNeVMap _ u hEq.symm)
          · exact False.elim (hEmbNeVMap _ u hEq.symm)
          · rw [hVMapInj hEq]
            exact List.getElem_mem _
          · rw [hVMapInj hEq]
            exact List.getElem_mem _
        have hex_ch : (letI := Classical.propDecidable
            let F₂_std := tris₂.map dTriFinset
            ∃ ch' : List (Fin N₂),
              2 ≤ ch'.length ∧
              ch'.Nodup ∧
              (∀ h0 : 0 < ch'.length, ι_surf (Pi.single (ch'[0]'h0) 1) = Pi.single a₀ 1) ∧
              (∀ hL : ch'.length - 1 < ch'.length,
                ι_surf (Pi.single (ch'[ch'.length - 1]'hL) 1) = Pi.single a₁ 1) ∧
              (∀ k : ℕ, ∀ hk : k + 1 < ch'.length,
                let u₀ := ch'[k]'(Nat.lt_of_succ_lt hk)
                let u₁ := ch'[k + 1]'hk
                ι_surf (Pi.single u₀ 1) a₁ < ι_surf (Pi.single u₁ 1) a₁ ∧
                (u₀, u₁) ∈ combDirEdges tris₂) ∧
              (∀ u' : Fin N₂, ι_surf (Pi.single u' 1) ∈ simplexCarrier C₁.card {a₀, a₁} ↔ u' ∈ ch') ∧
              (∀ e ∈ surf2Edges N₂ F₂_std,
                (∀ u' ∈ e, ι_surf (Pi.single u' 1) ∈ simplexCarrier C₁.card {a₀, a₁}) →
                ∃ k : ℕ, ∃ hk : k + 1 < ch'.length,
                  e = {ch'[k]'(Nat.lt_of_succ_lt hk), ch'[k + 1]'hk})) := by
          by_contra hnex
          have hNil : ch = [] := by
            dsimp only [ch, fc1tpzChCan]
            exact hDiteNeg hnex _ _
          rw [hNil] at hu_ch
          cases hu_ch
        have hEqCh : ch = Classical.choose hex_ch := by
          dsimp only [ch, fc1tpzChCan]
          exact hDitePos hex_ch _ _
        have hIff := (Classical.choose_spec hex_ch).2.2.2.2.2.1 u
        rw [← hEqCh] at hIff
        rw [hInstFin N₂, hInstFin C₁.card] at hIff
        exact hNotPair a₀ a₁ (hIff.mpr hu_ch)
      · rw [hin, hout] at ht'; cases ht'
    · rcases hout : outCOf t with _ | ⟨x_w, _ | _⟩
      · rw [hin, hout] at ht'; cases ht'
      · rw [hin, hout] at ht'
        dsimp only [emitBody] at ht'
        cases h_find : (letI := Classical.propDecidable
            tris_ori.find? (fun σ' =>
              decide (dTriFinset σ' = ({a₀, a₁, a₂} : Finset (Fin C₁.card))))) with
        | none =>
          rw [h_find] at ht'
          cases ht'
        | some σ₁ =>
          rw [h_find] at ht'
          dsimp only at ht'
          rcases List.mem_map.mp ht' with ⟨τ, hτ_P1, hτ_eq⟩
          have hσ₁_mem : σ₁ ∈ tris_ori := List.mem_of_find?_eq_some h_find
          have hσ₁_set : dTriFinset σ₁ = ({a₀, a₁, a₂} : Finset (Fin C₁.card)) := by
            have hd := List.find?_some h_find
            have heq := @of_decide_eq_true _ (Classical.propDecidable _) hd
            rw [hInstFin C₁.card] at heq
            exact heq
          let posOri := zhTetHasOrientedFace t
            (C₁.equivFin.symm σ₁.1).1 (C₁.equivFin.symm σ₁.2.1).1 (C₁.equivFin.symm σ₁.2.2).1
          have hTetSet : zhTetFinset t' = insert (emb_out x_w) ((dTriFinset τ).image vMap) := by
            rw [← hτ_eq]
            by_cases hb : posOri = true
            · rw [hItePos hb]
              ext q
              simp only [zhTetFinset, dTriFinset, Finset.image_insert, Finset.image_singleton,
                Finset.mem_insert, Finset.mem_singleton, emb_out, vMap]
            · rw [hIteNeg hb]
              ext q
              simp only [zhTetFinset, dTriFinset, Finset.image_insert, Finset.image_singleton,
                Finset.mem_insert, Finset.mem_singleton, emb_out, vMap]
              constructor
              · rintro (rfl | rfl | rfl | rfl) <;> simp
              · rintro (rfl | rfl | rfl | rfl) <;> simp
          rw [hTetSet, Finset.mem_insert] at hv_t'
          have hu_τ : u ∈ dTriFinset τ := by
            rcases hv_t' with hEq | hImg
            · exact False.elim (hEmbNeVMap x_w u hEq.symm)
            · rcases Finset.mem_image.mp hImg with ⟨u', hu', hu'_eq⟩
              exact (hVMapInj hu'_eq) ▸ hu'
          have hτ_tris2 : τ ∈ tris₂ := (List.mem_filter.mp hτ_P1).1
          have hτ_Pσ : τ ∈ P_σ := hAllInP τ hτ_tris2 hu_τ
          have hσ₁_eq : σ₁ = σ :=
            (hPatch.1 τ hτ_tris2).unique ⟨hσ₁_mem, hτ_P1⟩ ⟨hσ, hτ_Pσ⟩
          rw [hσ₁_eq] at hσ₁_set
          apply hNotSub
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨i, hi_σ, rfl⟩
          rw [hσ₁_set] at hi_σ
          have hi_inC : i ∈ inCOf t := by
            rw [hin]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi_σ
            simp [hi_σ]
          exact hInC_mem i hi_inC
      · rw [hin, hout] at ht'; cases ht'
    · rw [hin] at ht'; cases ht'

  have hEmitSide : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
      (w_t : Fin K.n) (hw_t : w_t ∉ C₁),
      zhTetFinset t ∩ C₁ = f_σ →
      zhTetFinset t \ C₁ = {w_t} →
      (emit_v t).length = d₂ ∧
      (emit_v t).map (fun t' => zhTetFinset t' \ {v₀}) =
        L_u.map (fun τ => insert (emb_out ⟨w_t, hw_t⟩) ((dTriFinset τ).image vMap) \ {v₀}) := by
    intro t w_t hw_t hInter hOut
    let x_t : {w : Fin K.n // w ∉ C₁} := ⟨w_t, hw_t⟩
    let inC_t : List (Fin C₁.card) := inCOf t
    let outC_t : List {w : Fin K.n // w ∉ C₁} := outCOf t
    have hInC_iff : ∀ i : Fin C₁.card, i ∈ inC_t ↔ vOf i ∈ zhTetFinset t := by
      intro i
      simp only [inC_t, inCOf, List.mem_filter, List.mem_finRange, true_and]
      exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))
    have hInC_nodup : inC_t.Nodup := (List.nodup_finRange C₁.card).filter _
    have hInC_img : inC_t.toFinset.image vOf = zhTetFinset t ∩ C₁ := by
      ext y
      simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(hInC_iff i).mp hi, hVOfMem i⟩
      · rintro ⟨hyt, hyC⟩
        exact ⟨C₁.equivFin ⟨y, hyC⟩, (hInC_iff _).mpr ((hVOfEquiv y hyC).symm ▸ hyt),
          hVOfEquiv y hyC⟩
    have hInC_len : inC_t.length = 3 := by
      have hc : (inC_t.toFinset.image vOf).card = 3 := by
        rw [hInC_img, hInter, hf_σ_card]
      rw [Finset.card_image_of_injective _ hVOfInj,
        List.toFinset_card_of_nodup hInC_nodup] at hc
      exact hc
    obtain ⟨i₀, i₁, i₂, hInC_eq⟩ : ∃ i₀ i₁ i₂, inCOf t = [i₀, i₁, i₂] := by
      change ∃ i₀ i₁ i₂, inC_t = [i₀, i₁, i₂]
      rcases hL : inC_t with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩⟩
      · rw [hL] at hInC_len; simp at hInC_len
      · rw [hL] at hInC_len; simp at hInC_len
      · rw [hL] at hInC_len; simp at hInC_len
      · exact ⟨i₀, i₁, i₂, rfl⟩
      · rw [hL] at hInC_len; simp at hInC_len
    have hσ_set_eq : dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)) := by
      ext i
      have hi_mem : i ∈ ({i₀, i₁, i₂} : Finset (Fin C₁.card)) ↔ i ∈ inC_t := by
        change i ∈ ({i₀, i₁, i₂} : Finset (Fin C₁.card)) ↔ i ∈ inCOf t
        rw [hInC_eq]
        simp
      rw [hi_mem, hInC_iff]
      constructor
      · intro hi_σ
        have hv_f : vOf i ∈ f_σ := Finset.mem_image_of_mem vOf hi_σ
        rw [← hInter] at hv_f
        exact (Finset.mem_inter.mp hv_f).1
      · intro hv_t
        have hv_f : vOf i ∈ f_σ := by
          rw [← hInter]
          exact Finset.mem_inter.mpr ⟨hv_t, hVOfMem i⟩
        rcases Finset.mem_image.mp hv_f with ⟨i', hi', hEq_v⟩
        exact (hVOfInj hEq_v) ▸ hi'

    have hOutC_iff : ∀ x : {w : Fin K.n // w ∉ C₁}, x ∈ outC_t ↔ x.1 ∈ zhTetFinset t := by
      intro x
      simp only [outC_t, outCOf, List.mem_filterMap, List.mem_finRange, true_and]
      constructor
      · rintro ⟨w, hw_opt⟩
        by_cases hw : w ∈ zhTetFinset t ∧ w ∉ C₁
        · rw [hDitePos hw] at hw_opt
          cases hw_opt
          exact hw.1
        · rw [hDiteNeg hw] at hw_opt
          cases hw_opt
      · intro hxt
        refine ⟨x.1, ?_⟩
        have hw : x.1 ∈ zhTetFinset t ∧ x.1 ∉ C₁ := ⟨hxt, x.2⟩
        rw [hDitePos hw]
    have hOutC_nodup : outC_t.Nodup := by
      refine (List.nodup_finRange K.n).filterMap ?_
      intro w₁ w₂ b h1 h2
      by_cases hw1 : w₁ ∈ zhTetFinset t ∧ w₁ ∉ C₁
      · rw [hDitePos hw1] at h1
        cases h1
        by_cases hw2 : w₂ ∈ zhTetFinset t ∧ w₂ ∉ C₁
        · rw [hDitePos hw2] at h2
          cases h2
          rfl
        · rw [hDiteNeg hw2] at h2
          cases h2
      · rw [hDiteNeg hw1] at h1
        cases h1
    have hxt_in_outC : x_t ∈ outC_t := by
      rw [hOutC_iff]
      have hm : w_t ∈ zhTetFinset t \ C₁ := by
        rw [hOut]
        exact Finset.mem_singleton_self w_t
      exact (Finset.mem_sdiff.mp hm).1
    have hOutC_all : ∀ x ∈ outC_t, x = x_t := by
      intro x hx
      have hxt : x.1 ∈ zhTetFinset t \ C₁ :=
        Finset.mem_sdiff.mpr ⟨(hOutC_iff x).mp hx, x.2⟩
      rw [hOut, Finset.mem_singleton] at hxt
      exact Subtype.ext hxt
    have hOutC_eq : outCOf t = [x_t] := by
      change outC_t = [x_t]
      rcases hL : outC_t with _ | ⟨x₀, _ | ⟨x₁, tl⟩⟩
      · rw [hL] at hxt_in_outC; cases hxt_in_outC
      · have hx0 : x₀ = x_t := hOutC_all x₀ (by rw [hL]; simp)
        rw [hx0]
      · have hx0 : x₀ = x_t := hOutC_all x₀ (by rw [hL]; simp)
        have hx1 : x₁ = x_t := hOutC_all x₁ (by rw [hL]; simp)
        rw [hL] at hOutC_nodup
        exfalso
        exact (List.nodup_cons.mp hOutC_nodup).1 (hx0.trans hx1.symm ▸ List.mem_cons_self)

    let posOri := zhTetHasOrientedFace t
      (C₁.equivFin.symm σ.1).1 (C₁.equivFin.symm σ.2.1).1 (C₁.equivFin.symm σ.2.2).1
    let f_emit : CombTri N₂ →
        Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) :=
      fun τ =>
        letI := Classical.propDecidable
        if posOri then
          (fc1tpzEmbOut C₁ N₂ x_t, fc1tpzVMap C₁ N₂ τ.1,
           fc1tpzVMap C₁ N₂ τ.2.1, fc1tpzVMap C₁ N₂ τ.2.2)
        else
          (fc1tpzEmbOut C₁ N₂ x_t, fc1tpzVMap C₁ N₂ τ.1,
           fc1tpzVMap C₁ N₂ τ.2.2, fc1tpzVMap C₁ N₂ τ.2.1)
    have hEmitEq : emitTet t = P_σ.map f_emit := by
      rw [hEmitDef t, hInC_eq, hOutC_eq]
      dsimp only [emitBody]
      cases h_find : (letI := Classical.propDecidable
          tris_ori.find? (fun σ' =>
            decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C₁.card))))) with
      | none =>
        exfalso
        have hnot := List.find?_eq_none.mp h_find σ hσ
        apply hnot
        refine @decide_eq_true _ (Classical.propDecidable _) ?_
        rw [hInstFin C₁.card]
        exact hσ_set_eq
      | some σ₁ =>
        have hσ₁_mem : σ₁ ∈ tris_ori := List.mem_of_find?_eq_some h_find
        have hσ₁_set : dTriFinset σ₁ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)) := by
          have hd := List.find?_some h_find
          have heq := @of_decide_eq_true _ (Classical.propDecidable _) hd
          rw [hInstFin C₁.card] at heq
          exact heq
        have hσ₁_eq : σ₁ = σ :=
          (List.nodup_map_iff_inj_on hOri1.2.2.1).mp hNodup1 σ₁ hσ₁_mem σ hσ
            (hσ₁_set.trans hσ_set_eq.symm)
        rw [hσ₁_eq]
    have hF_set : ∀ τ : CombTri N₂,
        zhTetFinset (f_emit τ) = insert (emb_out x_t) ((dTriFinset τ).image vMap) := by
      intro τ
      dsimp only [f_emit]
      by_cases hb : posOri = true
      · rw [hItePos hb]
        ext q
        simp only [zhTetFinset, dTriFinset, Finset.image_insert, Finset.image_singleton,
          Finset.mem_insert, Finset.mem_singleton, emb_out, vMap]
      · rw [hIteNeg hb]
        ext q
        simp only [zhTetFinset, dTriFinset, Finset.image_insert, Finset.image_singleton,
          Finset.mem_insert, Finset.mem_singleton, emb_out, vMap]
        constructor
        · rintro (rfl | rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;> simp
    have hEmitV_eq : emit_v t = L_u.map f_emit := by
      dsimp only [emit_v]
      rw [hEmitEq, List.filter_map]
      have hCongr : P_σ.filter ((fun t' => decide (v₀ ∈ zhTetFinset t')) ∘ f_emit) =
          P_σ.filter (fun τ => decide (u ∈ dTriFinset τ)) := by
        refine List.filter_congr (fun τ _ => ?_)
        dsimp only [Function.comp_apply]
        rw [hF_set τ]
        have hIff : v₀ ∈ insert (emb_out x_t) ((dTriFinset τ).image vMap) ↔ u ∈ dTriFinset τ := by
          simp only [Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro (hEq | ⟨u', hu', hu'_eq⟩)
            · exact False.elim (hEmbNeVMap x_t u hEq.symm)
            · exact (hVMapInj hu'_eq) ▸ hu'
          · intro hu'
            exact Or.inr ⟨u, hu', rfl⟩
        by_cases hu' : u ∈ dTriFinset τ
        · simp [hIff.mpr hu', hu']
        · have hn : v₀ ∉ insert (emb_out x_t) ((dTriFinset τ).image vMap) :=
            fun hm => hu' (hIff.mp hm)
          simp [hn, hu']
      rw [hCongr, hFilterP]
    refine ⟨?_, ?_⟩
    · rw [hEmitV_eq, List.length_map]
    · rw [hEmitV_eq, List.map_map]
      refine List.map_congr_left (fun τ _ => ?_)
      dsimp only [Function.comp_apply]
      rw [hF_set τ]

  
  have hFlatMapLoc : ∀ {α β : Type} (L : List α) (p : α → Bool) (g : α → List β),
      (∀ a ∈ L, p a = false → g a = []) →
      L.flatMap g = (L.filter p).flatMap g := by
    intro α β L p g hZero
    induction L with
    | nil => rfl
    | cons a tl ih =>
      have ih' := ih (fun x hx => hZero x (List.mem_cons_of_mem a hx))
      cases hp : p a
      · rw [List.filter_cons_of_neg (by simp [hp]), List.flatMap_cons,
          hZero a List.mem_cons_self hp, List.nil_append, ih']
      · rw [List.filter_cons_of_pos hp, List.flatMap_cons, List.flatMap_cons, ih']

  have hFltFlat :
      (K.tets.flatMap emitTet).filter (fun t' => decide (v₀ ∈ zhTetFinset t')) =
        T_f.flatMap emit_v := by
    rw [List.filter_flatMap]
    exact hFlatMapLoc K.tets (fun t => decide (f_σ ⊆ zhTetFinset t)) emit_v (by
      intro t ht hdec
      have hnot : ¬ (f_σ ⊆ zhTetFinset t) := by
        intro hsub
        rw [decide_eq_true hsub] at hdec
        cases hdec
      exact hEmitEmpty t ht hnot)

  have hLkEq : lkTris₀ = (T_f.flatMap emit_v).map (fun t' => zhTetFinset t' \ {v₀}) := by
    dsimp only [lkTris₀]
    rw [hFltFlat]

  obtain ⟨hLen_pos, hMap_pos⟩ := hEmitSide t_pos w_pos hw_pos_not hInter_pos hOut_pos
  obtain ⟨hLen_neg, hMap_neg⟩ := hEmitSide t_neg w_neg hw_neg_not hInter_neg hOut_neg

  have hConj1 : lkTris₀.length = 2 * d₂ := by
    rw [hLkEq, List.length_map]
    rcases hTf_cases with hTf_eq | hTf_eq
    · rw [hTf_eq, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, hLen_pos, hLen_neg]
      omega
    · rw [hTf_eq, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, hLen_neg, hLen_pos]
      omega

  let x_pos : {w : Fin K.n // w ∉ C₁} := ⟨w_pos, hw_pos_not⟩
  let x_neg : {w : Fin K.n // w ∉ C₁} := ⟨w_neg, hw_neg_not⟩
  let q_pos : Fin (N_out + N₂) := emb_out x_pos
  let q_neg : Fin (N_out + N₂) := emb_out x_neg
  have hq_ne : q_pos ≠ q_neg := by
    intro hEq
    have hx_eq : x_pos = x_neg := hEmbInj hEq
    exact hw_ne (congrArg Subtype.val hx_eq)

  have hMemLk : ∀ g : Finset (Fin (N_out + N₂)),
      g ∈ lkTris₀ ↔
        (∃ τ ∈ L_u, g = insert q_pos ((dTriFinset τ).image vMap) \ {v₀}) ∨
        (∃ τ ∈ L_u, g = insert q_neg ((dTriFinset τ).image vMap) \ {v₀}) := by
    intro g
    rw [hLkEq]
    rcases hTf_cases with hTf_eq | hTf_eq
    · rw [hTf_eq, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.map_append, List.mem_append, hMap_pos, hMap_neg]
      simp only [List.mem_map]
      constructor
      · rintro (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
        · exact Or.inl ⟨τ, hτ, rfl⟩
        · exact Or.inr ⟨τ, hτ, rfl⟩
      · rintro (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
        · exact Or.inl ⟨τ, hτ, rfl⟩
        · exact Or.inr ⟨τ, hτ, rfl⟩
    · rw [hTf_eq, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.map_append, List.mem_append, hMap_neg, hMap_pos]
      simp only [List.mem_map]
      constructor
      · rintro (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
        · exact Or.inr ⟨τ, hτ, rfl⟩
        · exact Or.inl ⟨τ, hτ, rfl⟩
      · rintro (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
        · exact Or.inr ⟨τ, hτ, rfl⟩
        · exact Or.inl ⟨τ, hτ, rfl⟩

  let g_pos : Finset (Fin (N_out + N₂)) := insert q_pos ((dTriFinset τ₀).image vMap) \ {v₀}
  let g_neg : Finset (Fin (N_out + N₂)) := insert q_neg ((dTriFinset τ₀).image vMap) \ {v₀}
  let q' : Fin (N_out + N₂) := vMap z₀
  have hg_pos : g_pos ∈ lkTris₀ := (hMemLk g_pos).mpr (Or.inl ⟨τ₀, hτ₀_Lu, rfl⟩)
  have hg_neg : g_neg ∈ lkTris₀ := (hMemLk g_neg).mpr (Or.inr ⟨τ₀, hτ₀_Lu, rfl⟩)
  have hqp_gp : q_pos ∈ g_pos := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, ?_⟩
    rw [Finset.mem_singleton]
    exact hEmbNeVMap x_pos u
  have hqn_gn : q_neg ∈ g_neg := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, ?_⟩
    rw [Finset.mem_singleton]
    exact hEmbNeVMap x_neg u
  have hq'_ne_v0 : q' ≠ v₀ := fun hEq => hz₀_ne (hVMapInj hEq)
  have hq'_gp : q' ∈ g_pos := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem vMap hz₀_in), ?_⟩
    rwa [Finset.mem_singleton]
  have hq'_gn : q' ∈ g_neg := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem vMap hz₀_in), ?_⟩
    rwa [Finset.mem_singleton]
  have hq'_ring : q' ∈ V_lk₀ ∩ C'₁₀ := by
    refine Finset.mem_inter.mpr ⟨?_, hVMapInC' z₀⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ q', g_pos, hg_pos, hq'_gp⟩

  have hOutSet : V_lk₀ \ C'₁₀ = ({q_pos, q_neg} : Finset (Fin (N_out + N₂))) := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hq_V, hq_not⟩
      obtain ⟨g, hg, hq_g⟩ := (Finset.mem_filter.mp hq_V).2
      rcases (hMemLk g).mp hg with ⟨τ, _, rfl⟩ | ⟨τ, _, rfl⟩
      · have hq_ins := (Finset.mem_sdiff.mp hq_g).1
        rcases Finset.mem_insert.mp hq_ins with rfl | hq_img
        · exact Or.inl rfl
        · rcases Finset.mem_image.mp hq_img with ⟨z, _, rfl⟩
          exact False.elim (hq_not (hVMapInC' z))
      · have hq_ins := (Finset.mem_sdiff.mp hq_g).1
        rcases Finset.mem_insert.mp hq_ins with rfl | hq_img
        · exact Or.inr rfl
        · rcases Finset.mem_image.mp hq_img with ⟨z, _, rfl⟩
          exact False.elim (hq_not (hVMapInC' z))
    · rintro (rfl | rfl)
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, g_pos, hg_pos, hqp_gp⟩,
          hEmbNotInC' x_pos⟩
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, g_neg, hg_neg, hqn_gn⟩,
          hEmbNotInC' x_neg⟩

  have hConj2 : (V_lk₀ \ C'₁₀).card = 2 := by
    rw [hOutSet, Finset.card_pair hq_ne]
  have hConj3 : ∀ q ∈ V_lk₀ \ C'₁₀, ∃ q' ∈ V_lk₀ ∩ C'₁₀, ∃ g ∈ lkTris₀, q ∈ g ∧ q' ∈ g := by
    intro q hq
    rw [hOutSet] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact ⟨q', hq'_ring, g_pos, hg_pos, hqp_gp, hq'_gp⟩
    · exact ⟨q', hq'_ring, g_neg, hg_neg, hqn_gn, hq'_gn⟩

  exact ⟨hConj1, hConj2, hConj3⟩


theorem fc1tpzvt_chain_int_outside_and_facets : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (X₀ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n))
      (C₁ : Finset (Fin K.n))
      (tris_ori : List (CombTri C₁.card))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)),
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
      IsFC1TSelectedTorus W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori →
      IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf →
      IsFC1TSurfPatchSpec tris_ori N₂ tris₂ ι_surf →
      (let K' := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
       let C'₁ : Finset (Fin K'.n) := Finset.univ.image (fc1tpzVMap C₁ N₂)
       ∀ (u : Fin N₂) (a b : Fin C₁.card),
         a < b →
         (a, b) ∈ combDirEdges tris_ori →
         0 < ι_surf (Pi.single u 1) a →
         0 < ι_surf (Pi.single u 1) b →
         ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {a, b} →
         (let v := fc1tpzVMap C₁ N₂ u
          let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {v})
          let V_lk := surf2Verts K'.n lkTris
          let d₂ := (tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))).length
          ∃ m : ℕ,
            4 ≤ m ∧
            lkTris.length = 2 * d₂ + 2 * (m - 4) ∧
            (V_lk \ C'₁).card = m - 2 ∧
            (∀ q ∈ V_lk \ C'₁, ∃ q' ∈ V_lk ∩ C'₁, ∃ g ∈ lkTris, q ∈ g ∧ q' ∈ g))) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch
  dsimp only [fc1tpzMan]
  intro u a b hab hEdge hPa hPb hSimp
  let vMap : Fin N₂ → Fin (fc1tpzNOut C₁ + N₂) := fc1tpzVMap C₁ N₂
  let emb_out : {w : Fin K.n // w ∉ C₁} → Fin (fc1tpzNOut C₁ + N₂) := fc1tpzEmbOut C₁ N₂
  let C'₁ : Finset (Fin (fc1tpzNOut C₁ + N₂)) := Finset.univ.image vMap
  let v : Fin (fc1tpzNOut C₁ + N₂) := vMap u
  let tets' := K.tets.flatMap (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf)
  let lkTris := (tets'.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
    (fun t' => zhTetFinset t' \ {v})
  let V_lk := surf2Verts (fc1tpzNOut C₁ + N₂) lkTris
  let d₂ := (tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))).length
  change ∃ m : ℕ,
    4 ≤ m ∧
    lkTris.length = 2 * d₂ + 2 * (m - 4) ∧
    (V_lk \ C'₁).card = m - 2 ∧
    (∀ q ∈ V_lk \ C'₁, ∃ q' ∈ V_lk ∩ C'₁, ∃ g ∈ lkTris, q ∈ g ∧ q' ∈ g)
  have hDecIff : ∀ (P : Prop) (inst : Decidable P), @decide P inst = true ↔ P := by
    intro P inst; cases inst <;> simp [decide, *]
  obtain ⟨hCombK, _, _, _, _, _, _, _, _, _, _, hNoSubX0, _, hStarK, _, _, _,
    hSurfTwoSides, _, _, _⟩ := id hState
  obtain ⟨_, hKtets_map_nodup, hTetCard4, _, hFaceMultK, _, hVertLinkK⟩ := id hCombK
  let F₁ := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
  obtain ⟨_, hC1_sub_X0, _, _, _, hOri1, hNodup1, hF1_iff, _, _, _, _, hFullF_C1, _, _⟩ := id hSel
  obtain ⟨_, _, htris1_nodup, htris1_ne3, hDir1_nodup, hDir1_symm, _, _⟩ := id hOri1
  obtain ⟨hOri2, _, _, _, _, _, hRefChains⟩ := id hRef
  obtain ⟨_, _, htris2_nodup, _, _, _, _, _⟩ := id hOri2
  obtain ⟨hPatchUniq, _, hPatchRev⟩ := id hPatch
  
  have hvOf_inj : Function.Injective vOf :=
    Subtype.val_injective.comp C₁.equivFin.symm.injective
  have hvOf_mem : ∀ i : Fin C₁.card, vOf i ∈ C₁ :=
    fun i => (C₁.equivFin.symm i).2
  have hvOf_equiv : ∀ (w : Fin K.n) (hw : w ∈ C₁), vOf (C₁.equivFin ⟨w, hw⟩) = w := by
    intro w hw
    dsimp only [vOf]
    rw [C₁.equivFin.symm_apply_apply]
  let va : Fin K.n := vOf a
  let vb : Fin K.n := vOf b
  have hab_ne : a ≠ b := Fin.ne_of_lt hab
  have hvab_ne : va ≠ vb := fun h => hab_ne (hvOf_inj h)
  have hvMap_inj : Function.Injective vMap :=
    Fin.natAdd_injective N₂ (fc1tpzNOut C₁)
  have hemb_inj : Function.Injective emb_out := by
    intro x₁ x₂ hEq
    have h1 := Fin.castAdd_injective (fc1tpzNOut C₁) N₂ hEq
    have h2 := (fc1tpzOutFinset C₁).equivFin.injective h1
    have h3 : x₁.1 = x₂.1 :=
      congrArg (Subtype.val : {w : Fin K.n // w ∈ fc1tpzOutFinset C₁} → Fin K.n) h2
    exact Subtype.ext h3
  have hemb_ne_vMap : ∀ (x : {w : Fin K.n // w ∉ C₁}) (z : Fin N₂), emb_out x ≠ vMap z := by
    intro x z hEq
    have hlt : (emb_out x).val < fc1tpzNOut C₁ := Fin.castAdd_lt N₂ _
    have hge : fc1tpzNOut C₁ ≤ (vMap z).val := by
      change fc1tpzNOut C₁ ≤ (Fin.natAdd (fc1tpzNOut C₁) z).val
      rw [Fin.val_natAdd]
      omega
    have hval : (emb_out x).val = (vMap z).val := congrArg Fin.val hEq
    omega
  have hemb_not_C'1 : ∀ x : {w : Fin K.n // w ∉ C₁}, emb_out x ∉ C'₁ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, _, hz⟩
    exact hemb_ne_vMap x z hz.symm
  have hvMap_mem_C'1 : ∀ z : Fin N₂, vMap z ∈ C'₁ :=
    fun z => Finset.mem_image_of_mem vMap (Finset.mem_univ z)
  have hKtets_nodup : K.tets.Nodup :=
    List.Nodup.of_map zhTetFinset hKtets_map_nodup
  
  have hEdge_ba : (b, a) ∈ combDirEdges tris_ori := by
    simpa using hDir1_symm (a, b) hEdge
  let triDirList : CombTri C₁.card → List (Fin C₁.card × Fin C₁.card) :=
    fun σ => [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)]
  have hDir_uniq : ∀ {σ σ' : CombTri C₁.card} {e : Fin C₁.card × Fin C₁.card},
      σ ∈ tris_ori → σ' ∈ tris_ori → e ∈ triDirList σ → e ∈ triDirList σ' → σ = σ' := by
    intro σ σ' e hσ hσ' he he'
    have hpw := (List.nodup_flatMap.mp hDir1_nodup).2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hσ
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hσ'
    rcases lt_trichotomy i j with hij | rfl | hji
    · exfalso
      exact (List.pairwise_iff_getElem.mp hpw i j hi hj hij) he he'
    · rfl
    · exfalso
      exact (List.pairwise_iff_getElem.mp hpw j i hj hi hji) he' he
  obtain ⟨σ₁, hσ₁_mem, hσ₁_dir⟩ : ∃ σ₁ ∈ tris_ori, (a, b) ∈ triDirList σ₁ := by
    simpa only [combDirEdges, List.mem_flatMap] using hEdge
  obtain ⟨σ₂, hσ₂_mem, hσ₂_dir⟩ : ∃ σ₂ ∈ tris_ori, (b, a) ∈ triDirList σ₂ := by
    simpa only [combDirEdges, List.mem_flatMap] using hEdge_ba
  have hσ₁₂_ne : σ₁ ≠ σ₂ := by
    rintro rfl
    obtain ⟨hne12, hne23, hne31⟩ := htris1_ne3 σ₁ hσ₁_mem
    simp only [triDirList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hσ₁_dir hσ₂_dir
    rcases hσ₁_dir with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
      rcases hσ₂_dir with ⟨hb2, ha2⟩ | ⟨hb2, ha2⟩ | ⟨hb2, ha2⟩
    · exact hab_ne (ha1.trans hb2.symm)
    · exact hne31 (ha2.symm.trans ha1)
    · exact hne23 (hb1.symm.trans hb2)
    · exact hne31 (hb1.symm.trans hb2)
    · exact hab_ne (ha1.trans hb2.symm)
    · exact hne12 (ha2.symm.trans ha1)
    · exact hne23 (ha2.symm.trans ha1)
    · exact hne12 (hb1.symm.trans hb2)
    · exact hab_ne (ha1.trans hb2.symm)
  have hdTri₁₂_ne : dTriFinset σ₁ ≠ dTriFinset σ₂ := by
    intro hEq
    exact hσ₁₂_ne ((List.nodup_map_iff_inj_on htris1_nodup).mp hNodup1 σ₁ hσ₁_mem σ₂ hσ₂_mem hEq)
  have hσ_cover : ∀ σ ∈ tris_ori,
      ({a, b} : Finset (Fin C₁.card)) ⊆ dTriFinset σ → σ = σ₁ ∨ σ = σ₂ := by
    intro σ hσ hsub
    have ha_mem : a ∈ dTriFinset σ := hsub (Finset.mem_insert_self a {b})
    have hb_mem : b ∈ dTriFinset σ := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    have hdir_or : (a, b) ∈ triDirList σ ∨ (b, a) ∈ triDirList σ := by
      simp only [triDirList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rcases ha_mem with ha | ha | ha <;> rcases hb_mem with hb | hb | hb
      · exact False.elim (hab_ne (ha.trans hb.symm))
      · left; left; exact ⟨ha, hb⟩
      · right; right; right; exact ⟨hb, ha⟩
      · right; left; exact ⟨hb, ha⟩
      · exact False.elim (hab_ne (ha.trans hb.symm))
      · left; right; left; exact ⟨ha, hb⟩
      · left; right; right; exact ⟨ha, hb⟩
      · right; right; left; exact ⟨hb, ha⟩
      · exact False.elim (hab_ne (ha.trans hb.symm))
    rcases hdir_or with hdirA | hdirB
    · exact Or.inl (hDir_uniq hσ hσ₁_mem hdirA hσ₁_dir)
    · exact Or.inr (hDir_uniq hσ hσ₂_mem hdirB hσ₂_dir)
  obtain ⟨c₁, hc₁_a, hc₁_b, hdTri₁_eq⟩ :
      ∃ c₁ : Fin C₁.card, c₁ ≠ a ∧ c₁ ≠ b ∧ dTriFinset σ₁ = {a, b, c₁} := by
    obtain ⟨hne12, hne23, hne31⟩ := htris1_ne3 σ₁ hσ₁_mem
    simp only [triDirList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hσ₁_dir
    rcases hσ₁_dir with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨σ₁.2.2, ?_, ?_, ?_⟩
      · rw [ha]; exact hne31
      · rw [hb]; exact hne23.symm
      · ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, ha, hb]
    · refine ⟨σ₁.1, ?_, ?_, ?_⟩
      · rw [ha]; exact hne12
      · rw [hb]; exact hne31.symm
      · ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, ha, hb]; tauto
    · refine ⟨σ₁.2.1, ?_, ?_, ?_⟩
      · rw [ha]; exact hne23
      · rw [hb]; exact hne12.symm
      · ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, ha, hb]; tauto
  obtain ⟨c₂, hc₂_a, hc₂_b, hdTri₂_eq⟩ :
      ∃ c₂ : Fin C₁.card, c₂ ≠ a ∧ c₂ ≠ b ∧ dTriFinset σ₂ = {a, b, c₂} := by
    obtain ⟨hne12, hne23, hne31⟩ := htris1_ne3 σ₂ hσ₂_mem
    simp only [triDirList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hσ₂_dir
    rcases hσ₂_dir with ⟨hb, ha⟩ | ⟨hb, ha⟩ | ⟨hb, ha⟩
    · refine ⟨σ₂.2.2, ?_, ?_, ?_⟩
      · rw [ha]; exact hne23.symm
      · rw [hb]; exact hne31
      · ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, ha, hb]; tauto
    · refine ⟨σ₂.1, ?_, ?_, ?_⟩
      · rw [ha]; exact hne31.symm
      · rw [hb]; exact hne12
      · ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, ha, hb]; tauto
    · refine ⟨σ₂.2.1, ?_, ?_, ?_⟩
      · rw [ha]; exact hne12.symm
      · rw [hb]; exact hne23
      · ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, ha, hb]; tauto
  have hc₁₂_ne : c₁ ≠ c₂ := by
    rintro rfl
    exact hdTri₁₂_ne (hdTri₁_eq.trans hdTri₂_eq.symm)
  
  have hChCanSpec : ∀ (x y : Fin C₁.card), (x, y) ∈ combDirEdges tris_ori →
      let ch₀ := fc1tpzChCan tris₂ ι_surf x y
      2 ≤ ch₀.length ∧
      ch₀.Nodup ∧
      (∀ h0 : 0 < ch₀.length, ι_surf (Pi.single (ch₀[0]'h0) 1) = Pi.single x 1) ∧
      (∀ hL : ch₀.length - 1 < ch₀.length,
        ι_surf (Pi.single (ch₀[ch₀.length - 1]'hL) 1) = Pi.single y 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch₀.length,
        let u₀ := ch₀[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch₀[k + 1]'hk
        ι_surf (Pi.single u₀ 1) y < ι_surf (Pi.single u₁ 1) y ∧
        (u₀, u₁) ∈ combDirEdges tris₂) ∧
      (∀ u' : Fin N₂, ι_surf (Pi.single u' 1) ∈ simplexCarrier C₁.card {x, y} ↔ u' ∈ ch₀) := by
    intro x y hxy ch₀
    have hEx := hRefChains x y hxy
    have hEx' : ∃ ch : List (Fin N₂),
        letI := Classical.propDecidable
        2 ≤ ch.length ∧
        ch.Nodup ∧
        (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single x 1) ∧
        (∀ hL : ch.length - 1 < ch.length,
          ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single y 1) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
          let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
          let u₁ := ch[k + 1]'hk
          ι_surf (Pi.single u₀ 1) y < ι_surf (Pi.single u₁ 1) y ∧
          (u₀, u₁) ∈ combDirEdges tris₂) ∧
        (∀ u' : Fin N₂, ι_surf (Pi.single u' 1) ∈ simplexCarrier C₁.card {x, y} ↔ u' ∈ ch) ∧
        (∀ e ∈ surf2Edges N₂ (tris₂.map dTriFinset),
          (∀ u' ∈ e, ι_surf (Pi.single u' 1) ∈ simplexCarrier C₁.card {x, y}) →
          ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
            e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}) := by
      dsimp only at hEx ⊢
      convert hEx
    have hc_eq : ch₀ = Classical.choose hEx' := by
      dsimp only [ch₀, fc1tpzChCan]
      exact dif_pos hEx'
    have hspec' := Classical.choose_spec hEx'
    rw [← hc_eq] at hspec'
    have hspec :
        2 ≤ ch₀.length ∧
        ch₀.Nodup ∧
        (∀ h0 : 0 < ch₀.length, ι_surf (Pi.single (ch₀[0]'h0) 1) = Pi.single x 1) ∧
        (∀ hL : ch₀.length - 1 < ch₀.length,
          ι_surf (Pi.single (ch₀[ch₀.length - 1]'hL) 1) = Pi.single y 1) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ch₀.length,
          let u₀ := ch₀[k]'(Nat.lt_of_succ_lt hk)
          let u₁ := ch₀[k + 1]'hk
          ι_surf (Pi.single u₀ 1) y < ι_surf (Pi.single u₁ 1) y ∧
          (u₀, u₁) ∈ combDirEdges tris₂) ∧
        (∀ u' : Fin N₂, ι_surf (Pi.single u' 1) ∈ simplexCarrier C₁.card {x, y} ↔ u' ∈ ch₀) ∧
        (∀ e ∈ surf2Edges N₂ (tris₂.map dTriFinset),
          (∀ u' ∈ e, ι_surf (Pi.single u' 1) ∈ simplexCarrier C₁.card {x, y}) →
          ∃ k : ℕ, ∃ hk : k + 1 < ch₀.length,
            e = {ch₀[k]'(Nat.lt_of_succ_lt hk), ch₀[k + 1]'hk}) := by
      dsimp only at hspec' ⊢
      convert hspec'
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1,
      hspec.2.2.2.2.1, hspec.2.2.2.2.2.1⟩
  let ch := fc1tpzChCan tris₂ ι_surf a b
  obtain ⟨hch_len2, hch_nodup, hch_start, hch_end, hch_step, hch_mem⟩ := hChCanSpec a b hEdge
  have hu_in_ch : u ∈ ch := (hch_mem u).mp hSimp
  obtain ⟨k₀, hk₀_lt, hk₀_eq⟩ := List.mem_iff_getElem.mp hu_in_ch
  have hk₀_pos : 0 < k₀ := by
    by_contra hk0_le
    have hk0_z : k₀ = 0 := by omega
    subst hk0_z
    have hp0 := hch_start hk₀_lt
    rw [hk₀_eq] at hp0
    have hpb0 : ι_surf (Pi.single u 1) b = 0 := by
      rw [hp0, Pi.single_eq_of_ne hab_ne.symm]
    linarith
  have hk₀ : k₀ + 1 < ch.length := by
    by_contra hk0_ge
    have hk0_last : k₀ = ch.length - 1 := by omega
    have hL : ch.length - 1 < ch.length := by omega
    have hq : ch[ch.length - 1]? = ch[k₀]? := by rw [hk0_last]
    rw [List.getElem?_eq_getElem hL, List.getElem?_eq_getElem hk₀_lt, hk₀_eq] at hq
    have hu_last : ch[ch.length - 1]'hL = u := Option.some.inj hq
    have hpL := hch_end hL
    rw [hu_last] at hpL
    have hpa0 : ι_surf (Pi.single u 1) a = 0 := by
      rw [hpL, Pi.single_eq_of_ne hab_ne]
    linarith
  let u_next : Fin N₂ := ch[k₀ + 1]'hk₀
  have hu_next_ne : u_next ≠ u := by
    intro hEq
    have hk_eq : k₀ + 1 = k₀ :=
      (List.Nodup.getElem_inj_iff hch_nodup).mp (hEq.trans hk₀_eq.symm)
    omega
  obtain ⟨τ₁, ⟨hτ₁_mem, hτ₁_sub, _⟩, _⟩ :=
    ((hPatchRev a b hEdge ch hch_len2 hch_nodup hch_step hch_mem).2 σ₁ hσ₁_mem hσ₁_dir).1 k₀ hk₀
  have hτ₁_pair : ({u, u_next} : Finset (Fin N₂)) ⊆ dTriFinset τ₁ := by
    have h0 : ch[k₀]'(Nat.lt_of_succ_lt hk₀) = u := hk₀_eq
    simpa only [h0, u_next] using hτ₁_sub
  let ch_ba := fc1tpzChCan tris₂ ι_surf b a
  obtain ⟨hba_len2, hba_nodup, _, _, hba_step, hba_mem⟩ := hChCanSpec b a hEdge_ba
  have h_rev : ch_ba = ch.reverse :=
    (hPatchRev a b hEdge ch hch_len2 hch_nodup hch_step hch_mem).1
      ch_ba hba_len2 hba_nodup (fun k hk => (hba_step k hk).1) hba_mem
  let k_rev : ℕ := ch.length - 2 - k₀
  have hk_rev : k_rev + 1 < ch_ba.length := by
    rw [h_rev, List.length_reverse]
    dsimp only [k_rev]
    omega
  have hba_get :
      ch_ba[k_rev]'(Nat.lt_of_succ_lt hk_rev) = u_next ∧
      ch_ba[k_rev + 1]'hk_rev = u := by
    have h1 : ch_ba[k_rev]? = ch.reverse[k_rev]? := by rw [h_rev]
    have h2 : ch_ba[k_rev + 1]? = ch.reverse[k_rev + 1]? := by rw [h_rev]
    have hr1 : k_rev < ch.reverse.length := by rw [List.length_reverse]; dsimp only [k_rev]; omega
    have hr2 : k_rev + 1 < ch.reverse.length := by rw [List.length_reverse]; dsimp only [k_rev]; omega
    rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hk_rev), List.getElem?_eq_getElem hr1,
      List.getElem_reverse] at h1
    rw [List.getElem?_eq_getElem hk_rev, List.getElem?_eq_getElem hr2,
      List.getElem_reverse] at h2
    have idx1 : ch.length - 1 - k_rev = k₀ + 1 := by dsimp only [k_rev]; omega
    have idx2 : ch.length - 1 - (k_rev + 1) = k₀ := by dsimp only [k_rev]; omega
    constructor
    · exact (Option.some.inj h1).trans (by simp [idx1, u_next])
    · exact (Option.some.inj h2).trans (by simp [idx2, hk₀_eq])
  obtain ⟨τ₂, ⟨hτ₂_mem, hτ₂_sub, _⟩, _⟩ :=
    ((hPatchRev b a hEdge_ba ch_ba hba_len2 hba_nodup hba_step hba_mem).2
      σ₂ hσ₂_mem hσ₂_dir).1 k_rev hk_rev
  have hτ₂_pair : ({u, u_next} : Finset (Fin N₂)) ⊆ dTriFinset τ₂ := by
    rw [hba_get.1, hba_get.2, Finset.pair_comm] at hτ₂_sub
    exact hτ₂_sub
  let d_σ : CombTri C₁.card → ℕ := fun σ =>
    ((fc1tpPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length
  have hd₂_split : d₂ = d_σ σ₁ + d_σ σ₂ := by
    let L_u := tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))
    let P_u₁ := (fc1tpPatchTris σ₁ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))
    let P_u₂ := (fc1tpPatchTris σ₂ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))
    have hLu_nodup : L_u.Nodup := htris2_nodup.filter _
    have hPu₁_nodup : P_u₁.Nodup :=
      (htris2_nodup.filter _).filter _
    have hPu₂_nodup : P_u₂.Nodup :=
      (htris2_nodup.filter _).filter _
    have hDisj_Pu : Disjoint P_u₁.toFinset P_u₂.toFinset := by
      rw [Finset.disjoint_left]
      intro τ h1 h2
      have h1' : τ ∈ fc1tpPatchTris σ₁ tris₂ ι_surf :=
        (List.mem_filter.mp (List.mem_toFinset.mp h1)).1
      have h2' : τ ∈ fc1tpPatchTris σ₂ tris₂ ι_surf :=
        (List.mem_filter.mp (List.mem_toFinset.mp h2)).1
      have hτ_t2 : τ ∈ tris₂ := by
        unfold fc1tpPatchTris at h1'
        exact (List.mem_filter.mp h1').1
      obtain ⟨_, _, hUniq⟩ := hPatchUniq τ hτ_t2
      have heq1 := hUniq σ₁ ⟨hσ₁_mem, h1'⟩
      have heq2 := hUniq σ₂ ⟨hσ₂_mem, h2'⟩
      exact hσ₁₂_ne (heq1.trans heq2.symm)
    have hUnion_Pu : L_u.toFinset = P_u₁.toFinset ∪ P_u₂.toFinset := by
      ext τ
      simp only [List.mem_toFinset, Finset.mem_union]
      constructor
      · intro hτ_Lu
        obtain ⟨hτ_t2, hu_dec⟩ := List.mem_filter.mp hτ_Lu
        have hu_mem : u ∈ dTriFinset τ := of_decide_eq_true hu_dec
        obtain ⟨σ, ⟨hσ_t1, hτ_patch⟩, _⟩ := hPatchUniq τ hτ_t2
        have hτ_patch' := hτ_patch
        unfold fc1tpPatchTris at hτ_patch'
        have h_all : ∀ z ∈ dTriFinset τ,
            ι_surf (Pi.single z 1) ∈ simplexCarrier C₁.card (dTriFinset σ) := by
          have hraw := (hDecIff _ _).mp (List.mem_filter.mp hτ_patch').2
          convert hraw
        have hu_carr := (h_all u hu_mem).2.2
        have ha_in : a ∈ dTriFinset σ := by
          by_contra ha_not
          have := hu_carr a ha_not
          linarith
        have hb_in : b ∈ dTriFinset σ := by
          by_contra hb_not
          have := hu_carr b hb_not
          linarith
        have hab_sub : ({a, b} : Finset (Fin C₁.card)) ⊆ dTriFinset σ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ha_in
          · rw [Finset.mem_singleton.mp hx']; exact hb_in
        rcases hσ_cover σ hσ_t1 hab_sub with rfl | rfl
        · exact Or.inl (List.mem_filter.mpr ⟨hτ_patch, hu_dec⟩)
        · exact Or.inr (List.mem_filter.mpr ⟨hτ_patch, hu_dec⟩)
      · rintro (h1 | h2)
        · obtain ⟨hτ_p, hu_dec⟩ := List.mem_filter.mp h1
          unfold fc1tpPatchTris at hτ_p
          exact List.mem_filter.mpr ⟨(List.mem_filter.mp hτ_p).1, hu_dec⟩
        · obtain ⟨hτ_p, hu_dec⟩ := List.mem_filter.mp h2
          unfold fc1tpPatchTris at hτ_p
          exact List.mem_filter.mpr ⟨(List.mem_filter.mp hτ_p).1, hu_dec⟩
    calc d₂ = L_u.length := rfl
      _ = L_u.toFinset.card := (List.toFinset_card_of_nodup hLu_nodup).symm
      _ = (P_u₁.toFinset ∪ P_u₂.toFinset).card := by rw [hUnion_Pu]
      _ = P_u₁.toFinset.card + P_u₂.toFinset.card := Finset.card_union_of_disjoint hDisj_Pu
      _ = d_σ σ₁ + d_σ σ₂ := by
          rw [List.toFinset_card_of_nodup hPu₁_nodup, List.toFinset_card_of_nodup hPu₂_nodup]
  
  let T_ab := K.tets.filter (fun t => decide (({va, vb} : Finset (Fin K.n)) ⊆ zhTetFinset t))
  let m : ℕ := T_ab.length
  have hTab_nodup : T_ab.Nodup := hKtets_nodup.filter _
  have hTab_card : T_ab.toFinset.card = m := List.toFinset_card_of_nodup hTab_nodup
  let f_σ : CombTri C₁.card → Finset (Fin K.n) := fun σ => (dTriFinset σ).image vOf
  let T_f : CombTri C₁.card → Finset (Fin K.n × Fin K.n × Fin K.n × Fin K.n) :=
    fun σ => K.tets.toFinset.filter (fun t => f_σ σ ⊆ zhTetFinset t)
  let T_c2 : Finset (Fin K.n × Fin K.n × Fin K.n × Fin K.n) :=
    K.tets.toFinset.filter (fun t => zhTetFinset t ∩ C₁ = {va, vb})
  have hTetInterLe3 : ∀ t ∈ K.tets, (zhTetFinset t ∩ C₁).card ≤ 3 := by
    intro t ht
    have hnot_sub : ¬ (zhTetFinset t ⊆ C₁) :=
      fun hsub => hNoSubX0 t ht (hsub.trans hC1_sub_X0)
    obtain ⟨z, hz_t, hz_notC⟩ := Finset.not_subset.mp hnot_sub
    have hsub_er : zhTetFinset t ∩ C₁ ⊆ (zhTetFinset t).erase z := by
      intro x hx
      obtain ⟨hx_t, hx_C⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_erase.mpr ⟨fun hxz => hz_notC (hxz ▸ hx_C), hx_t⟩
    have hcard_er : ((zhTetFinset t).erase z).card = 3 := by
      rw [Finset.card_erase_of_mem hz_t, hTetCard4 t ht]
    exact hcard_er ▸ Finset.card_le_card hsub_er
  have hTf_spec : ∀ σ ∈ tris_ori,
      (f_σ σ).card = 3 ∧ (T_f σ).card = 2 ∧
      ∀ t ∈ T_f σ, zhTetFinset t ∩ C₁ = f_σ σ := by
    intro σ hσ
    obtain ⟨hne12, hne23, hne31⟩ := htris1_ne3 σ hσ
    have hd_card : (dTriFinset σ).card = 3 := by
      dsimp only [dTriFinset]
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne23]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne12, hne31.symm⟩
    have hf_card : (f_σ σ).card = 3 := by
      dsimp only [f_σ]
      rw [Finset.card_image_of_injective _ hvOf_inj, hd_card]
    have hf_in_F1 : f_σ σ ∈ F₁ := by
      rw [hF1_iff]
      refine ⟨σ, hσ, ?_⟩
      ext x
      simp only [f_σ, vOf, dTriFinset, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨σ.1, Or.inl rfl, rfl⟩
        · exact ⟨σ.2.1, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨σ.2.2, Or.inr (Or.inr rfl), rfl⟩
    have hf_surf : f_σ σ ∈ fc1SurfTris K X₀ := (List.mem_filter.mp hf_in_F1).1
    obtain ⟨⟨t_neg, ht_neg, hsub_neg, hsig_neg⟩, ⟨t_pos, ht_pos, hsub_pos, hsig_pos⟩⟩ :=
      hSurfTwoSides (f_σ σ) hf_surf
    have ht_ne : t_neg ≠ t_pos := by
      rintro rfl
      have hsdiff_card : (zhTetFinset t_neg \ f_σ σ).card = 1 := by
        have h := Finset.card_sdiff_add_card_eq_card hsub_neg
        rw [hf_card, hTetCard4 t_neg ht_neg] at h
        omega
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < (zhTetFinset t_neg \ f_σ σ).card)
      have h1 := hsig_neg w₀ hw₀
      have h2 := hsig_pos w₀ hw₀
      omega
    have h2_le : 2 ≤ (T_f σ).card := by
      have hpair_sub : ({t_neg, t_pos} : Finset _) ⊆ T_f σ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht_neg, hsub_neg⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht_pos, hsub_pos⟩
      have hpair_card : ({t_neg, t_pos} : Finset _).card = 2 := Finset.card_pair ht_ne
      exact hpair_card ▸ Finset.card_le_card hpair_sub
    have hTf_eq_flt : T_f σ = (K.tets.filter (fun t => decide (f_σ σ ⊆ zhTetFinset t))).toFinset := by
      ext t
      simp [T_f]
    have h_le2 : (T_f σ).card ≤ 2 := by
      rw [hTf_eq_flt, List.toFinset_card_of_nodup (hKtets_nodup.filter _)]
      rcases hFaceMultK (f_σ σ) hf_card ⟨t_pos, ht_pos, hsub_pos⟩ with h1 | h2 <;> omega
    refine ⟨hf_card, by omega, ?_⟩
    intro t ht_f
    obtain ⟨ht_mem, hsub_t⟩ := Finset.mem_filter.mp ht_f
    have ht_K : t ∈ K.tets := List.mem_toFinset.mp ht_mem
    have hf_sub_inter : f_σ σ ⊆ zhTetFinset t ∩ C₁ := by
      refine Finset.subset_inter hsub_t ?_
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hvOf_mem i
    exact (Finset.eq_of_subset_of_card_le hf_sub_inter
      (hf_card ▸ hTetInterLe3 t ht_K)).symm
  obtain ⟨hf₁_card, hTf₁_card, hTf₁_inter⟩ := hTf_spec σ₁ hσ₁_mem
  obtain ⟨hf₂_card, hTf₂_card, hTf₂_inter⟩ := hTf_spec σ₂ hσ₂_mem
  have hDisj_Tf12 : Disjoint (T_f σ₁) (T_f σ₂) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have hEq : f_σ σ₁ = f_σ σ₂ := (hTf₁_inter t ht1).symm.trans (hTf₂_inter t ht2)
    exact hdTri₁₂_ne (Finset.image_injective hvOf_inj hEq)
  have hDisj_Tf_Tc2 : Disjoint (T_f σ₁ ∪ T_f σ₂) T_c2 := by
    rw [Finset.disjoint_left]
    intro t ht_u ht_c2
    have h_c2 : (zhTetFinset t ∩ C₁).card = 2 := by
      rw [(Finset.mem_filter.mp ht_c2).2, Finset.card_pair hvab_ne]
    rcases Finset.mem_union.mp ht_u with ht1 | ht2
    · rw [hTf₁_inter t ht1, hf₁_card] at h_c2; omega
    · rw [hTf₂_inter t ht2, hf₂_card] at h_c2; omega
  have hTab_decomp : T_ab.toFinset = (T_f σ₁ ∪ T_f σ₂) ∪ T_c2 := by
    ext t
    simp only [List.mem_toFinset, Finset.mem_union, T_ab, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨ht_K, hvab_sub⟩
      have hvab_inter : ({va, vb} : Finset (Fin K.n)) ⊆ zhTetFinset t ∩ C₁ := by
        refine Finset.subset_inter hvab_sub ?_
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hvOf_mem a
        · rw [Finset.mem_singleton.mp hx']; exact hvOf_mem b
      have h2_le_c : 2 ≤ (zhTetFinset t ∩ C₁).card := by
        have hp : ({va, vb} : Finset (Fin K.n)).card = 2 := Finset.card_pair hvab_ne
        exact hp ▸ Finset.card_le_card hvab_inter
      have hc_le_3 := hTetInterLe3 t ht_K
      have h2_or_3 : (zhTetFinset t ∩ C₁).card = 2 ∨ (zhTetFinset t ∩ C₁).card = 3 := by omega
      rcases h2_or_3 with hc2 | hc3
      · right
        refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht_K, ?_⟩
        exact (Finset.eq_of_subset_of_card_le hvab_inter
          (by rw [hc2, Finset.card_pair hvab_ne])).symm
      · left
        let f := zhTetFinset t ∩ C₁
        have hf_in : f ∈ F₁ :=
          hFullF_C1 f hc3 Finset.inter_subset_right ⟨t, ht_K, Finset.inter_subset_left⟩
        obtain ⟨σ, hσ_mem, hf_eq⟩ := (hF1_iff f).mp hf_in
        have hf_eq' : f = f_σ σ := by
          rw [hf_eq]
          ext x
          simp only [f_σ, vOf, dTriFinset, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact ⟨σ.1, Or.inl rfl, rfl⟩
            · exact ⟨σ.2.1, Or.inr (Or.inl rfl), rfl⟩
            · exact ⟨σ.2.2, Or.inr (Or.inr rfl), rfl⟩
          · rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> simp
        have hab_sub_σ : ({a, b} : Finset (Fin C₁.card)) ⊆ dTriFinset σ := by
          intro i hi
          have hv_mem : vOf i ∈ f_σ σ := by
            rw [← hf_eq']
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact hvab_inter (Finset.mem_insert_self va {vb})
            · rw [Finset.mem_singleton.mp hi']
              exact hvab_inter (Finset.mem_insert_of_mem (Finset.mem_singleton_self vb))
          rcases Finset.mem_image.mp hv_mem with ⟨j, hj, hEq⟩
          exact hvOf_inj hEq ▸ hj
        have ht_Tf : t ∈ T_f σ := by
          refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht_K, ?_⟩
          rw [← hf_eq']
          exact Finset.inter_subset_left
        rcases hσ_cover σ hσ_mem hab_sub_σ with rfl | rfl
        · exact Or.inl ht_Tf
        · exact Or.inr ht_Tf
    · rintro ((ht1 | ht2) | htc2)
      · obtain ⟨ht_mem, hsub⟩ := Finset.mem_filter.mp ht1
        refine ⟨List.mem_toFinset.mp ht_mem, Finset.Subset.trans ?_ hsub⟩
        intro x hx
        simp only [f_σ, hdTri₁_eq, Finset.image_insert, Finset.image_singleton]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_insert_self va _
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self vb _)
      · obtain ⟨ht_mem, hsub⟩ := Finset.mem_filter.mp ht2
        refine ⟨List.mem_toFinset.mp ht_mem, Finset.Subset.trans ?_ hsub⟩
        intro x hx
        simp only [f_σ, hdTri₂_eq, Finset.image_insert, Finset.image_singleton]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_insert_self va _
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self vb _)
      · obtain ⟨ht_mem, hinter⟩ := Finset.mem_filter.mp htc2
        refine ⟨List.mem_toFinset.mp ht_mem, ?_⟩
        rw [← hinter]
        exact Finset.inter_subset_left
  have hm_eq : m = 4 + T_c2.card := by
    have h := hTab_card.symm
    rw [hTab_decomp, Finset.card_union_of_disjoint hDisj_Tf_Tc2,
      Finset.card_union_of_disjoint hDisj_Tf12, hTf₁_card, hTf₂_card] at h
    exact h
  have hm4 : 4 ≤ m := by omega
  have hTc2_card : T_c2.card = m - 4 := by omega
  let W_out : Finset (Fin K.n) := T_ab.toFinset.biUnion (fun t => zhTetFinset t \ C₁)
  have hWout_card : W_out.card = m - 2 := by
    obtain ⟨t₀_ab, ht₀_Tf1⟩ := Finset.card_pos.mp (by omega : 0 < (T_f σ₁).card)
    have ht₀_Tab : t₀_ab ∈ T_ab.toFinset := by
      rw [hTab_decomp]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ ht₀_Tf1)
    obtain ⟨ht₀_K, hvab_t₀⟩ := List.mem_filter.mp (List.mem_toFinset.mp ht₀_Tab)
    have hvab_t₀' : ({va, vb} : Finset (Fin K.n)) ⊆ zhTetFinset t₀_ab :=
      of_decide_eq_true hvab_t₀
    have hva_t₀ : va ∈ zhTetFinset t₀_ab := hvab_t₀' (Finset.mem_insert_self va {vb})
    have hvb_t₀ : vb ∈ zhTetFinset t₀_ab :=
      hvab_t₀' (Finset.mem_insert_of_mem (Finset.mem_singleton_self vb))
    have hva_int : ∀ f : Finset (Fin K.n), K.isBdryFace f → va ∉ f :=
      (hStarK t₀_ab ht₀_K ⟨va, Finset.mem_inter.mpr ⟨hva_t₀, hC1_sub_X0 (hvOf_mem a)⟩⟩).2 va hva_t₀
    let lkK_va := (K.tets.filter (fun t => decide (va ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {va})
    have hClosed_va : IsClosedCombSurf2 K.n lkK_va := ((hVertLinkK va).1 hva_int).1
    have hvb_in_lkva : vb ∈ surf2Verts K.n lkK_va := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ vb, zhTetFinset t₀_ab \ {va}, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨t₀_ab, List.mem_filter.mpr ⟨ht₀_K, decide_eq_true hva_t₀⟩, rfl⟩
      · exact Finset.mem_sdiff.mpr ⟨hvb_t₀, fun h => hvab_ne (Finset.mem_singleton.mp h).symm⟩
    let lkK_ab := T_ab.map (fun t => zhTetFinset t \ {va, vb})
    have hEdges_eq :
        (lkK_va.filter (fun f => decide (vb ∈ f))).map (fun f => f \ {vb}) = lkK_ab := by
      dsimp only [lkK_va, lkK_ab, T_ab]
      rw [List.filter_map, List.filter_filter, List.map_map]
      dsimp only [Function.comp_def]
      have hFltEq : K.tets.filter (fun t =>
          decide (vb ∈ zhTetFinset t \ {va}) && decide (va ∈ zhTetFinset t)) =
          K.tets.filter (fun t => decide (({va, vb} : Finset (Fin K.n)) ⊆ zhTetFinset t)) := by
        refine List.filter_congr fun t _ => ?_
        by_cases hSub : ({va, vb} : Finset (Fin K.n)) ⊆ zhTetFinset t
        · have hva_t : va ∈ zhTetFinset t := hSub (Finset.mem_insert_self va {vb})
          have hvb_t : vb ∈ zhTetFinset t \ {va} :=
            Finset.mem_sdiff.mpr ⟨hSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self vb)),
              fun h => hvab_ne (Finset.mem_singleton.mp h).symm⟩
          simp [hSub, hva_t, hvb_t]
        · by_cases hvb_t : vb ∈ zhTetFinset t \ {va}
          · have hva_nt : va ∉ zhTetFinset t := by
              intro hva_t
              apply hSub
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hva_t
              · rw [Finset.mem_singleton.mp hx']; exact (Finset.mem_sdiff.mp hvb_t).1
            simp [hSub, hvb_t, hva_nt]
          · simp [hSub, hvb_t]
      rw [hFltEq]
      refine List.map_congr_left fun t _ => ?_
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      tauto
    let lkVerts : Finset (Fin K.n) := Finset.univ.filter (fun z => ∃ s ∈ lkK_ab, z ∈ s)
    have hDeg2 : ∀ z ∈ lkVerts, (lkK_ab.filter (fun s => decide (z ∈ s))).length = 2 := by
      have h5 := (hClosed_va.2.2.2.2 vb hvb_in_lkva).2
      simpa only [hEdges_eq] using h5
    have hlkKab_nodup : lkK_ab.Nodup := by
      dsimp only [lkK_ab]
      refine hTab_nodup.map_on ?_
      intro t₁ ht₁ t₂ ht₂ hEq
      have hsub₁ : ({va, vb} : Finset (Fin K.n)) ⊆ zhTetFinset t₁ :=
        of_decide_eq_true (List.mem_filter.mp ht₁).2
      have hsub₂ : ({va, vb} : Finset (Fin K.n)) ⊆ zhTetFinset t₂ :=
        of_decide_eq_true (List.mem_filter.mp ht₂).2
      have hSetEq : zhTetFinset t₁ = zhTetFinset t₂ :=
        calc zhTetFinset t₁
            = zhTetFinset t₁ \ {va, vb} ∪ {va, vb} := (Finset.sdiff_union_of_subset hsub₁).symm
          _ = zhTetFinset t₂ \ {va, vb} ∪ {va, vb} := by rw [hEq]
          _ = zhTetFinset t₂ := Finset.sdiff_union_of_subset hsub₂
      exact (List.nodup_map_iff_inj_on hKtets_nodup).mp hKtets_map_nodup
        t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1 hSetEq
    have hlkKab_card2 : ∀ s ∈ lkK_ab, s.card = 2 := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨t, ht_ab, rfl⟩
      obtain ⟨ht_K, hsub_dec⟩ := List.mem_filter.mp ht_ab
      have hsub : ({va, vb} : Finset (Fin K.n)) ⊆ zhTetFinset t := of_decide_eq_true hsub_dec
      have h := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair hvab_ne, hTetCard4 t ht_K] at h
      omega
    have hDouble : 2 * lkVerts.card = 2 * m := by
      have hRow : ∀ s ∈ lkK_ab.toFinset,
          (∑ z ∈ lkVerts, if z ∈ s then (1 : ℕ) else 0) = 2 := by
        intro s hs
        have hs_mem : s ∈ lkK_ab := List.mem_toFinset.mp hs
        rw [Finset.sum_boole, Nat.cast_id]
        have hFlt : lkVerts.filter (fun z => z ∈ s) = s := by
          ext z
          simp only [Finset.mem_filter, lkVerts, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun hz => ⟨⟨s, hs_mem, hz⟩, hz⟩⟩
        rw [hFlt, hlkKab_card2 s hs_mem]
      have hCol : ∀ z ∈ lkVerts,
          (∑ s ∈ lkK_ab.toFinset, if z ∈ s then (1 : ℕ) else 0) = 2 := by
        intro z hz
        rw [Finset.sum_boole, Nat.cast_id]
        have hFlt : lkK_ab.toFinset.filter (fun s => z ∈ s) =
            (lkK_ab.filter (fun s => decide (z ∈ s))).toFinset := by
          ext s
          simp
        rw [hFlt, List.toFinset_card_of_nodup (hlkKab_nodup.filter _), hDeg2 z hz]
      have hSum1 : (∑ s ∈ lkK_ab.toFinset, ∑ z ∈ lkVerts,
          if z ∈ s then (1 : ℕ) else 0) = 2 * m := by
        rw [Finset.sum_congr rfl hRow, Finset.sum_const, smul_eq_mul,
          List.toFinset_card_of_nodup hlkKab_nodup]
        dsimp only [lkK_ab, m]
        rw [List.length_map]
        ring
      have hSum2 : (∑ s ∈ lkK_ab.toFinset, ∑ z ∈ lkVerts,
          if z ∈ s then (1 : ℕ) else 0) = 2 * lkVerts.card := by
        rw [Finset.sum_comm, Finset.sum_congr rfl hCol, Finset.sum_const, smul_eq_mul]
        ring
      omega
    have hlkVerts_inter : lkVerts ∩ C₁ = {vOf c₁, vOf c₂} := by
      obtain ⟨t₂_ab, ht₂_Tf2⟩ := Finset.card_pos.mp (by omega : 0 < (T_f σ₂).card)
      have ht₂_Tab : t₂_ab ∈ T_ab := by
        rw [← List.mem_toFinset, hTab_decomp]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ ht₂_Tf2)
      have ht₀_Tab_list : t₀_ab ∈ T_ab := List.mem_toFinset.mp ht₀_Tab
      ext z
      simp only [Finset.mem_inter, lkVerts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨s, hs, hz_s⟩, hz_C⟩
        rcases List.mem_map.mp hs with ⟨t, ht_ab, rfl⟩
        obtain ⟨hz_t, hz_not_ab⟩ := Finset.mem_sdiff.mp hz_s
        have hz_inter : z ∈ zhTetFinset t ∩ C₁ := Finset.mem_inter.mpr ⟨hz_t, hz_C⟩
        have ht_mem : t ∈ (T_f σ₁ ∪ T_f σ₂) ∪ T_c2 :=
          hTab_decomp ▸ List.mem_toFinset.mpr ht_ab
        rcases Finset.mem_union.mp ht_mem with ht_12 | ht_c2
        · rcases Finset.mem_union.mp ht_12 with ht1 | ht2
          · rw [hTf₁_inter t ht1] at hz_inter
            simp only [f_σ, hdTri₁_eq, Finset.image_insert, Finset.image_singleton,
              Finset.mem_insert, Finset.mem_singleton] at hz_inter
            rcases hz_inter with rfl | rfl | rfl
            · exact False.elim (hz_not_ab (Finset.mem_insert_self va {vb}))
            · exact False.elim (hz_not_ab (Finset.mem_insert_of_mem (Finset.mem_singleton_self vb)))
            · exact Or.inl rfl
          · rw [hTf₂_inter t ht2] at hz_inter
            simp only [f_σ, hdTri₂_eq, Finset.image_insert, Finset.image_singleton,
              Finset.mem_insert, Finset.mem_singleton] at hz_inter
            rcases hz_inter with rfl | rfl | rfl
            · exact False.elim (hz_not_ab (Finset.mem_insert_self va {vb}))
            · exact False.elim (hz_not_ab (Finset.mem_insert_of_mem (Finset.mem_singleton_self vb)))
            · exact Or.inr rfl
        · rw [(Finset.mem_filter.mp ht_c2).2] at hz_inter
          exact False.elim (hz_not_ab hz_inter)
      · rintro (rfl | rfl)
        · refine ⟨⟨zhTetFinset t₀_ab \ {va, vb},
            List.mem_map.mpr ⟨t₀_ab, ht₀_Tab_list, rfl⟩, ?_⟩, hvOf_mem c₁⟩
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · have hmem : vOf c₁ ∈ f_σ σ₁ := by
              simp [f_σ, hdTri₁_eq]
            rw [← hTf₁_inter t₀_ab ht₀_Tf1] at hmem
            exact (Finset.mem_inter.mp hmem).1
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hc₁_a (hvOf_inj h), fun h => hc₁_b (hvOf_inj h)⟩
        · refine ⟨⟨zhTetFinset t₂_ab \ {va, vb},
            List.mem_map.mpr ⟨t₂_ab, ht₂_Tab, rfl⟩, ?_⟩, hvOf_mem c₂⟩
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · have hmem : vOf c₂ ∈ f_σ σ₂ := by
              simp [f_σ, hdTri₂_eq]
            rw [← hTf₂_inter t₂_ab ht₂_Tf2] at hmem
            exact (Finset.mem_inter.mp hmem).1
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hc₂_a (hvOf_inj h), fun h => hc₂_b (hvOf_inj h)⟩
    have hlkVerts_sdiff : lkVerts \ C₁ = W_out := by
      ext z
      simp only [Finset.mem_sdiff, lkVerts, Finset.mem_filter, Finset.mem_univ, true_and,
        W_out, Finset.mem_biUnion, List.mem_toFinset]
      constructor
      · rintro ⟨⟨s, hs, hz_s⟩, hz_notC⟩
        rcases List.mem_map.mp hs with ⟨t, ht_ab, rfl⟩
        exact ⟨t, ht_ab, (Finset.mem_sdiff.mp hz_s).1, hz_notC⟩
      · rintro ⟨t, ht_ab, hz_t, hz_notC⟩
        refine ⟨⟨zhTetFinset t \ {va, vb}, List.mem_map.mpr ⟨t, ht_ab, rfl⟩, ?_⟩, hz_notC⟩
        refine Finset.mem_sdiff.mpr ⟨hz_t, ?_⟩
        intro hz_ab
        rcases Finset.mem_insert.mp hz_ab with rfl | hz'
        · exact hz_notC (hvOf_mem a)
        · exact hz_notC (Finset.mem_singleton.mp hz' ▸ hvOf_mem b)
    have hSplit := Finset.card_sdiff_add_card_inter lkVerts C₁
    rw [hlkVerts_sdiff, hlkVerts_inter,
      Finset.card_pair (fun h => hc₁₂_ne (hvOf_inj h))] at hSplit
    omega
  
  let inC_of : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → List (Fin C₁.card) :=
    fun t =>
      letI := Classical.propDecidable
      (List.finRange C₁.card).filter (fun i =>
        decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))
  let outC_of : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → List {w : Fin K.n // w ∉ C₁} :=
    fun t =>
      letI := Classical.propDecidable
      (List.finRange K.n).filterMap (fun w =>
        if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)
  have hinC_mem : ∀ t i, i ∈ inC_of t ↔ vOf i ∈ zhTetFinset t := by
    intro t i
    dsimp only [inC_of, vOf]
    rw [List.mem_filter]
    simp only [List.mem_finRange, true_and]
    exact hDecIff _ _
  have hinC_pw : ∀ t, List.Pairwise (· < ·) (inC_of t) :=
    fun t => List.Pairwise.filter _ (List.pairwise_lt_finRange C₁.card)
  have hinC_nodup : ∀ t, (inC_of t).Nodup :=
    fun t => (List.nodup_finRange C₁.card).filter _
  have hinC_img : ∀ t, (inC_of t).toFinset.image vOf = zhTetFinset t ∩ C₁ := by
    intro t
    ext w
    simp only [Finset.mem_image, List.mem_toFinset, hinC_mem, Finset.mem_inter]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, hvOf_mem i⟩
    · rintro ⟨hw_t, hw_C⟩
      refine ⟨C₁.equivFin ⟨w, hw_C⟩, ?_, hvOf_equiv w hw_C⟩
      rw [hvOf_equiv w hw_C]
      exact hw_t
  have hinC_len : ∀ t, (inC_of t).length = (zhTetFinset t ∩ C₁).card := by
    intro t
    rw [← List.toFinset_card_of_nodup (hinC_nodup t),
      ← Finset.card_image_of_injective _ hvOf_inj, hinC_img]
  have houtC_mem : ∀ t (x : {w : Fin K.n // w ∉ C₁}),
      x ∈ outC_of t ↔ x.1 ∈ zhTetFinset t := by
    intro t x
    dsimp only [outC_of]
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨w, _, hw_eq⟩
      split_ifs at hw_eq with hw
      injection hw_eq with hx_eq
      exact hx_eq ▸ hw.1
    · intro hx_t
      refine ⟨x.1, List.mem_finRange x.1, ?_⟩
      have hw : x.1 ∈ zhTetFinset t ∧ x.1 ∉ C₁ := ⟨hx_t, x.2⟩
      exact dif_pos hw
  have houtC_nodup : ∀ t, (outC_of t).Nodup := by
    intro t
    dsimp only [outC_of]
    refine (List.nodup_finRange K.n).filterMap ?_
    intro w₁ w₂ x hx₁ hx₂
    simp only [Option.mem_def] at hx₁ hx₂
    split_ifs at hx₁ hx₂ with h₁ h₂
    injection hx₁ with hx₁'
    injection hx₂ with hx₂'
    exact congrArg Subtype.val (hx₁'.trans hx₂'.symm)
  have houtC_img : ∀ t, (outC_of t).toFinset.image Subtype.val = zhTetFinset t \ C₁ := by
    intro t
    ext w
    simp only [Finset.mem_image, List.mem_toFinset, houtC_mem, Finset.mem_sdiff]
    constructor
    · rintro ⟨x, hx_t, rfl⟩
      exact ⟨hx_t, x.2⟩
    · rintro ⟨hw_t, hw_notC⟩
      exact ⟨⟨w, hw_notC⟩, hw_t, rfl⟩
  have houtC_len : ∀ t, (outC_of t).length = (zhTetFinset t \ C₁).card := by
    intro t
    rw [← List.toFinset_card_of_nodup (houtC_nodup t),
      ← Finset.card_image_of_injective _ Subtype.val_injective, houtC_img]
  let emit_v : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) →
      List (Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂) ×
            Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂)) :=
    fun t => (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter
      (fun t' => decide (v ∈ zhTetFinset t'))
  have hMapVOpt_not_v : ∀ w : Fin K.n, fc1tpzMapVOpt C₁ N₂ ι_surf w ≠ some v := by
    intro w hOpt
    unfold fc1tpzMapVOpt at hOpt
    split_ifs at hOpt with hw
    · obtain ⟨u', hu'_find, hu'_eq⟩ := Option.map_eq_some_iff.mp hOpt
      have hu'_u : u' = u := hvMap_inj hu'_eq
      rw [hu'_u] at hu'_find
      have h_dec := List.find?_some hu'_find
      have hp_eq : ι_surf (Pi.single u 1) = Pi.single (C₁.equivFin ⟨w, hw⟩) 1 := by
        have hraw := (hDecIff _ _).mp h_dec
        convert hraw
      by_cases ha_eq : a = C₁.equivFin ⟨w, hw⟩
      · have hb_ne : b ≠ C₁.equivFin ⟨w, hw⟩ := fun h => hab_ne (ha_eq.trans h.symm)
        have hpb0 : ι_surf (Pi.single u 1) b = 0 := by
          rw [hp_eq, Pi.single_eq_of_ne hb_ne]
        linarith
      · have hpa0 : ι_surf (Pi.single u 1) a = 0 := by
          rw [hp_eq, Pi.single_eq_of_ne ha_eq]
        linarith
    · injection hOpt with hEq
      exact hemb_ne_vMap ⟨w, hw⟩ u hEq
  
  have hRegime1 : ∀ t ∈ K.tets,
      ¬ (({va, vb} : Finset (Fin K.n)) ⊆ zhTetFinset t) → emit_v t = [] := by
    intro t _ hnot_sub
    dsimp only [emit_v]
    rw [List.filter_eq_nil_iff]
    intro t' ht' hv_dec
    have hv_in : v ∈ zhTetFinset t' := of_decide_eq_true hv_dec
    unfold fc1tpzEmitTet at ht'
    dsimp only at ht'
    split at ht'
    · split at ht'
      · rename_i hq0 hq1 hq2 hq3
        rw [List.mem_singleton] at ht'
        subst ht'
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with hv0 | hv1 | hv2 | hv3
        · exact hMapVOpt_not_v t.1 (hv0 ▸ hq0)
        · exact hMapVOpt_not_v t.2.1 (hv1 ▸ hq1)
        · exact hMapVOpt_not_v t.2.2.1 (hv2 ▸ hq2)
        · exact hMapVOpt_not_v t.2.2.2 (hv3 ▸ hq3)
      · cases ht'
    · split at ht'
      · rename_i hq0 hq1 hq2 hq3
        rw [List.mem_singleton] at ht'
        subst ht'
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with hv0 | hv1 | hv2 | hv3
        · exact hMapVOpt_not_v t.1 (hv0 ▸ hq0)
        · exact hMapVOpt_not_v t.2.1 (hv1 ▸ hq1)
        · exact hMapVOpt_not_v t.2.2.1 (hv2 ▸ hq2)
        · exact hMapVOpt_not_v t.2.2.2 (hv3 ▸ hq3)
      · cases ht'
    · rename_i a' b' x_a x_b hin_eq _
      change inC_of t = [a', b'] at hin_eq
      rcases List.mem_map.mp ht' with ⟨k, _, rfl⟩
      let ch' := fc1tpzChCan tris₂ ι_surf a' b'
      have hk_lt : k.val < ch'.length - 1 := k.isLt
      have hch'_ne : ch' ≠ [] := by
        intro hnil
        rw [hnil] at hk_lt
        exact Nat.not_lt_zero _ hk_lt
      have hu_in_ch' : u ∈ ch' := by
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with h | h | h | h
        · exact False.elim (hemb_ne_vMap _ u h.symm)
        · exact False.elim (hemb_ne_vMap _ u h.symm)
        · exact hvMap_inj h ▸ List.getElem_mem _
        · exact hvMap_inj h ▸ List.getElem_mem _
      have hu_carr' : ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {a', b'} := by
        dsimp only [ch', fc1tpzChCan] at hch'_ne hu_in_ch'
        split_ifs at hch'_ne hu_in_ch' with hex'
        · have hspec' := (Classical.choose_spec hex').2.2.2.2.2.1 u
          have hraw := hspec'.mpr hu_in_ch'
          convert hraw
        · exact False.elim (hch'_ne rfl)
      have ha_in' : a ∈ ({a', b'} : Finset (Fin C₁.card)) := by
        by_contra ha_not
        have := hu_carr'.2.2 a ha_not
        linarith
      have hb_in' : b ∈ ({a', b'} : Finset (Fin C₁.card)) := by
        by_contra hb_not
        have := hu_carr'.2.2 b hb_not
        linarith
      have ha'_t : vOf a' ∈ zhTetFinset t :=
        (hinC_mem t a').mp (hin_eq ▸ by simp)
      have hb'_t : vOf b' ∈ zhTetFinset t :=
        (hinC_mem t b').mp (hin_eq ▸ by simp)
      apply hnot_sub
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · dsimp only [va]
        rcases Finset.mem_insert.mp ha_in' with ha1 | ha''
        · rw [ha1]; exact ha'_t
        · rw [Finset.mem_singleton.mp ha'']; exact hb'_t
      · rw [Finset.mem_singleton.mp hx']
        dsimp only [vb]
        rcases Finset.mem_insert.mp hb_in' with hb1 | hb''
        · rw [hb1]; exact ha'_t
        · rw [Finset.mem_singleton.mp hb'']; exact hb'_t
    · rename_i i₀ i₁ i₂ w_sub hin_eq _
      change inC_of t = [i₀, i₁, i₂] at hin_eq
      split at ht'
      · rename_i σ' hfind
        have hdec_find := List.find?_some hfind
        have hd_eq : dTriFinset σ' = {i₀, i₁, i₂} := by
          have hraw := (hDecIff _ _).mp hdec_find
          convert hraw
        rcases List.mem_map.mp ht' with ⟨τ, hτ_patch, ht'_eq⟩
        have hu_in_τ : u ∈ dTriFinset τ := by
          split_ifs at ht'_eq <;> subst ht'_eq <;>
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in <;>
            (rcases hv_in with h | h | h | h
             · exact False.elim (hemb_ne_vMap _ u h.symm)
             · exact hvMap_inj h ▸ by simp [dTriFinset]
             · exact hvMap_inj h ▸ by simp [dTriFinset]
             · exact hvMap_inj h ▸ by simp [dTriFinset])
        unfold fc1tpPatchTris at hτ_patch
        have h_all : ∀ z ∈ dTriFinset τ,
            ι_surf (Pi.single z 1) ∈ simplexCarrier C₁.card (dTriFinset σ') := by
          have hraw := (hDecIff _ _).mp (List.mem_filter.mp hτ_patch).2
          convert hraw
        have hu_carr' := (h_all u hu_in_τ).2.2
        have ha_in' : a ∈ ({i₀, i₁, i₂} : Finset (Fin C₁.card)) := by
          rw [← hd_eq]
          by_contra ha_not
          have := hu_carr' a ha_not
          linarith
        have hb_in' : b ∈ ({i₀, i₁, i₂} : Finset (Fin C₁.card)) := by
          rw [← hd_eq]
          by_contra hb_not
          have := hu_carr' b hb_not
          linarith
        have hi0_t : vOf i₀ ∈ zhTetFinset t :=
          (hinC_mem t i₀).mp (hin_eq ▸ by simp)
        have hi1_t : vOf i₁ ∈ zhTetFinset t :=
          (hinC_mem t i₁).mp (hin_eq ▸ by simp)
        have hi2_t : vOf i₂ ∈ zhTetFinset t :=
          (hinC_mem t i₂).mp (hin_eq ▸ by simp)
        apply hnot_sub
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · dsimp only [va]
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in'
          rcases ha_in' with h | h | h <;> (rw [h]; assumption)
        · rw [Finset.mem_singleton.mp hx']
          dsimp only [vb]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in'
          rcases hb_in' with h | h | h <;> (rw [h]; assumption)
      · cases ht'
    · cases ht'
  
  have hRegime2 : ∀ t ∈ T_c2,
      (emit_v t).length = 2 ∧
      (∀ t' ∈ emit_v t, ∀ q ∈ zhTetFinset t', q ∉ C'₁ →
        ∃ w ∈ zhTetFinset t \ C₁, ∃ hw : w ∉ C₁, q = emb_out ⟨w, hw⟩) ∧
      (∀ w ∈ zhTetFinset t \ C₁, ∀ hw : w ∉ C₁,
        ∃ t' ∈ emit_v t,
          ({emb_out ⟨w, hw⟩, vMap u_next} : Finset (Fin (fc1tpzNOut C₁ + N₂))) ⊆
            zhTetFinset t' \ {v}) := by
    intro t ht_c2
    obtain ⟨ht_mem, hinter⟩ := Finset.mem_filter.mp ht_c2
    have ht_K : t ∈ K.tets := List.mem_toFinset.mp ht_mem
    have hin_len : (inC_of t).length = 2 := by
      rw [hinC_len t, hinter, Finset.card_pair hvab_ne]
    have hout_len : (outC_of t).length = 2 := by
      rw [houtC_len t]
      have h := Finset.card_sdiff_add_card_inter (zhTetFinset t) C₁
      rw [hinter, Finset.card_pair hvab_ne, hTetCard4 t ht_K] at h
      omega
    obtain ⟨x, y, hin_eq⟩ : ∃ x y, inC_of t = [x, y] := by
      rcases hl : inC_of t with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [hl] at hin_len
      exact ⟨x, y, rfl⟩
    obtain ⟨x_a, x_b, hout_eq⟩ : ∃ x_a x_b, outC_of t = [x_a, x_b] := by
      rcases hl : outC_of t with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩ <;> simp [hl] at hout_len
      exact ⟨x_a, x_b, rfl⟩
    have hxy_lt : x < y := by
      have hpw := hinC_pw t
      rw [hin_eq] at hpw
      exact (List.pairwise_cons.mp hpw).1 y (List.mem_singleton.mpr rfl)
    have hx_ab : x = a ∨ x = b := by
      have hx_in : vOf x ∈ zhTetFinset t ∩ C₁ := by
        rw [← hinC_img t]
        exact Finset.mem_image_of_mem vOf (List.mem_toFinset.mpr (hin_eq ▸ by simp))
      rw [hinter] at hx_in
      rcases Finset.mem_insert.mp hx_in with h | h
      · exact Or.inl (hvOf_inj h)
      · exact Or.inr (hvOf_inj (Finset.mem_singleton.mp h))
    have hy_ab : y = a ∨ y = b := by
      have hy_in : vOf y ∈ zhTetFinset t ∩ C₁ := by
        rw [← hinC_img t]
        exact Finset.mem_image_of_mem vOf (List.mem_toFinset.mpr (hin_eq ▸ by simp))
      rw [hinter] at hy_in
      rcases Finset.mem_insert.mp hy_in with h | h
      · exact Or.inl (hvOf_inj h)
      · exact Or.inr (hvOf_inj (Finset.mem_singleton.mp h))
    have hxy_eq : x = a ∧ y = b := by
      rcases hx_ab with hxa | hxb <;> rcases hy_ab with hya | hyb
      · rw [hxa, hya] at hxy_lt; exact False.elim (lt_irrefl a hxy_lt)
      · exact ⟨hxa, hyb⟩
      · rw [hxb, hya] at hxy_lt; exact False.elim (lt_asymm hab hxy_lt)
      · rw [hxb, hyb] at hxy_lt; exact False.elim (lt_irrefl b hxy_lt)
    rw [hxy_eq.1, hxy_eq.2] at hin_eq
    let w₀ := if zhTetHasOrientedFace t x_b.1 va vb then x_a else x_b
    let w₁ := if zhTetHasOrientedFace t x_b.1 va vb then x_b else x_a
    let f_emit : Fin (ch.length - 1) →
        Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂) ×
        Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂) :=
      fun k =>
        (emb_out w₀, emb_out w₁,
         vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
         vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))
    have hEmit_eq :
        fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
          (List.finRange (ch.length - 1)).map f_emit := by
      have hin_eq' := hin_eq
      have hout_eq' := hout_eq
      dsimp only [inC_of] at hin_eq'
      dsimp only [outC_of] at hout_eq'
      unfold fc1tpzEmitTet
      dsimp only
      rw [hin_eq', hout_eq']
      dsimp only [f_emit, w₀, w₁, emb_out, vMap, ch, va, vb, vOf]
      congr 1
      funext k
      split_ifs <;> rfl
    have hv_iff : ∀ k : Fin (ch.length - 1),
        v ∈ zhTetFinset (f_emit k) ↔ (k.val = k₀ ∨ k.val + 1 = k₀) := by
      intro k
      dsimp only [f_emit, zhTetFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h)
        · exact False.elim (hemb_ne_vMap _ u h.symm)
        · exact False.elim (hemb_ne_vMap _ u h.symm)
        · left
          exact ((List.Nodup.getElem_inj_iff hch_nodup).mp (hk₀_eq.trans (hvMap_inj h))).symm
        · right
          exact ((List.Nodup.getElem_inj_iff hch_nodup).mp (hk₀_eq.trans (hvMap_inj h))).symm
      · rintro (hk | hk)
        · right; right; left
          have hq : ch[k.val]? = ch[k₀]? := by rw [hk]
          rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
            List.getElem?_eq_getElem hk₀_lt, hk₀_eq] at hq
          rw [Option.some.inj hq]
        · right; right; right
          have hq : ch[k.val + 1]? = ch[k₀]? := by rw [hk]
          rw [List.getElem?_eq_getElem (Nat.add_lt_of_lt_sub k.isLt),
            List.getElem?_eq_getElem hk₀_lt, hk₀_eq] at hq
          rw [Option.some.inj hq]
    let k₁ : Fin (ch.length - 1) := ⟨k₀ - 1, by omega⟩
    let k₂ : Fin (ch.length - 1) := ⟨k₀, by omega⟩
    have hk₁₂_ne : k₁ ≠ k₂ := by
      intro h
      have := congrArg Fin.val h
      dsimp only [k₁, k₂] at this
      omega
    have hEmitV_len : (emit_v t).length = 2 := by
      dsimp only [emit_v]
      rw [hEmit_eq, List.filter_map, List.length_map]
      let K_flt := (List.finRange (ch.length - 1)).filter
        (fun k => decide (v ∈ zhTetFinset (f_emit k)))
      have hK_nodup : K_flt.Nodup := (List.nodup_finRange _).filter _
      have hK_set : K_flt.toFinset = {k₁, k₂} := by
        ext k
        simp only [K_flt, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, hv_iff, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_mk, k₁, k₂]
        omega
      change K_flt.length = 2
      rw [← List.toFinset_card_of_nodup hK_nodup, hK_set, Finset.card_pair hk₁₂_ne]
    refine ⟨hEmitV_len, ?_, ?_⟩
    · intro t' ht' q hq hq_notC
      dsimp only [emit_v] at ht'
      rw [hEmit_eq] at ht'
      obtain ⟨ht'_map, _⟩ := List.mem_filter.mp ht'
      rcases List.mem_map.mp ht'_map with ⟨k, _, rfl⟩
      simp only [f_emit, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · have hw₀_in : w₀ ∈ outC_of t := by
          dsimp only [w₀]; split_ifs <;> rw [hout_eq] <;> simp
        exact ⟨w₀.1, Finset.mem_sdiff.mpr ⟨(houtC_mem t w₀).mp hw₀_in, w₀.2⟩, w₀.2, rfl⟩
      · have hw₁_in : w₁ ∈ outC_of t := by
          dsimp only [w₁]; split_ifs <;> rw [hout_eq] <;> simp
        exact ⟨w₁.1, Finset.mem_sdiff.mpr ⟨(houtC_mem t w₁).mp hw₁_in, w₁.2⟩, w₁.2, rfl⟩
      · exact False.elim (hq_notC (hvMap_mem_C'1 _))
      · exact False.elim (hq_notC (hvMap_mem_C'1 _))
    · intro w hw_sdiff hw
      have hx_in : (⟨w, hw⟩ : {w : Fin K.n // w ∉ C₁}) ∈ outC_of t :=
        (houtC_mem t ⟨w, hw⟩).mpr (Finset.mem_sdiff.mp hw_sdiff).1
      rw [hout_eq] at hx_in
      have hx_w01 : (⟨w, hw⟩ : {w : Fin K.n // w ∉ C₁}) = w₀ ∨
          (⟨w, hw⟩ : {w : Fin K.n // w ∉ C₁}) = w₁ := by
        dsimp only [w₀, w₁]
        rcases List.mem_cons.mp hx_in with hxa_eq | hx_b
        · rw [hxa_eq]; split_ifs <;> simp
        · rw [List.mem_singleton.mp hx_b]; split_ifs <;> simp
      have hk₂_mem : f_emit k₂ ∈ emit_v t := by
        dsimp only [emit_v]
        rw [hEmit_eq]
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨k₂, List.mem_finRange k₂, rfl⟩, ?_⟩
        exact decide_eq_true ((hv_iff k₂).mpr (Or.inl rfl))
      refine ⟨f_emit k₂, hk₂_mem, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · simp only [f_emit, zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
          rcases hx_w01 with h | h <;> rw [h] <;> simp
        · simp only [Finset.mem_singleton]
          exact hemb_ne_vMap _ u
      · rw [Finset.mem_singleton.mp hz']
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · simp only [f_emit, zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
          right; right; right
          rfl
        · simp only [Finset.mem_singleton]
          exact fun h => hu_next_ne (hvMap_inj h)
  
  have hRegime3 : ∀ σ ∈ tris_ori,
      (∃ τ₀ ∈ fc1tpPatchTris σ tris₂ ι_surf, ({u, u_next} : Finset (Fin N₂)) ⊆ dTriFinset τ₀) →
      ∀ t ∈ T_f σ,
        (emit_v t).length = d_σ σ ∧
        (∀ t' ∈ emit_v t, ∀ q ∈ zhTetFinset t', q ∉ C'₁ →
          ∃ w ∈ zhTetFinset t \ C₁, ∃ hw : w ∉ C₁, q = emb_out ⟨w, hw⟩) ∧
        (∀ w ∈ zhTetFinset t \ C₁, ∀ hw : w ∉ C₁,
          ∃ t' ∈ emit_v t,
            ({emb_out ⟨w, hw⟩, vMap u_next} : Finset (Fin (fc1tpzNOut C₁ + N₂))) ⊆
              zhTetFinset t' \ {v}) := by
    intro σ hσ ⟨τ₀, hτ₀_mem, hτ₀_pair⟩ t ht_Tf
    obtain ⟨hf_card, _, hTf_inter⟩ := hTf_spec σ hσ
    have ht_K : t ∈ K.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht_Tf).1
    have hinter := hTf_inter t ht_Tf
    have hin_len : (inC_of t).length = 3 := by
      rw [hinC_len t, hinter, hf_card]
    have hout_len : (outC_of t).length = 1 := by
      rw [houtC_len t]
      have h := Finset.card_sdiff_add_card_inter (zhTetFinset t) C₁
      rw [hinter, hf_card, hTetCard4 t ht_K] at h
      omega
    obtain ⟨i₀, i₁, i₂, hin_eq⟩ : ∃ i₀ i₁ i₂, inC_of t = [i₀, i₁, i₂] := by
      rcases hl : inC_of t with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩⟩ <;> simp [hl] at hin_len
      exact ⟨i₀, i₁, i₂, rfl⟩
    obtain ⟨w_sub, hout_eq⟩ : ∃ w_sub, outC_of t = [w_sub] := by
      rcases hl : outC_of t with _ | ⟨w_sub, _ | _⟩ <;> simp [hl] at hout_len
      exact ⟨w_sub, rfl⟩
    have hd_eq : dTriFinset σ = {i₀, i₁, i₂} := by
      have hImg := hinC_img t
      rw [hinter, hin_eq] at hImg
      have hFinEq : ([i₀, i₁, i₂] : List (Fin C₁.card)).toFinset = {i₀, i₁, i₂} := by
        ext x; simp
      rw [hFinEq] at hImg
      exact (Finset.image_injective hvOf_inj hImg).symm
    have hFind_eq : (letI := Classical.propDecidable
        tris_ori.find? (fun σ' =>
          decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C₁.card))))) = some σ := by
      rcases hopt : (letI := Classical.propDecidable
          tris_ori.find? (fun σ' =>
            decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C₁.card))))) with _ | σ'
      · exfalso
        have hfalse := List.find?_eq_none.mp hopt σ hσ
        have hd_eq_cls : (letI := Classical.propDecidable
            dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card))) := by
          convert hd_eq
        exact hfalse ((hDecIff _ _).mpr hd_eq_cls)
      · have hσ'_mem : σ' ∈ tris_ori := List.mem_of_find?_eq_some hopt
        have hdec_find := List.find?_some hopt
        have hd'_eq : dTriFinset σ' = {i₀, i₁, i₂} := by
          have hraw := (hDecIff _ _).mp hdec_find
          convert hraw
        have hEq : σ' = σ :=
          (List.nodup_map_iff_inj_on htris1_nodup).mp hNodup1 σ' hσ'_mem σ hσ
            (hd'_eq.trans hd_eq.symm)
        rw [hEq]
    let posOri := zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2)
    let g_emit : CombTri N₂ →
        Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂) ×
        Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂) :=
      fun τ =>
        if posOri then
          (emb_out w_sub, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
        else
          (emb_out w_sub, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
    have hEmit_eq :
        fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
          (fc1tpPatchTris σ tris₂ ι_surf).map g_emit := by
      have hin_eq' := hin_eq
      have hout_eq' := hout_eq
      dsimp only [inC_of] at hin_eq'
      dsimp only [outC_of] at hout_eq'
      unfold fc1tpzEmitTet
      dsimp only
      rw [hin_eq', hout_eq']
      dsimp only
      rw [hFind_eq]
      dsimp only [g_emit, posOri, emb_out, vMap, vOf]
      congr 1
      funext τ
      split_ifs <;> rfl
    have hg_finset : ∀ τ : CombTri N₂,
        zhTetFinset (g_emit τ) = {emb_out w_sub, vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
      intro τ
      dsimp only [g_emit]
      split_ifs
      · rfl
      · ext x; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hv_iff : ∀ τ : CombTri N₂, v ∈ zhTetFinset (g_emit τ) ↔ u ∈ dTriFinset τ := by
      intro τ
      rw [hg_finset τ]
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h)
        · exact False.elim (hemb_ne_vMap _ u h.symm)
        · exact Or.inl (hvMap_inj h)
        · exact Or.inr (Or.inl (hvMap_inj h))
        · exact Or.inr (Or.inr (hvMap_inj h))
      · rintro (hu1 | hu2 | hu3)
        · right; left; exact congrArg vMap hu1
        · right; right; left; exact congrArg vMap hu2
        · right; right; right; exact congrArg vMap hu3
    have hEmitV_len : (emit_v t).length = d_σ σ := by
      dsimp only [emit_v, d_σ]
      rw [hEmit_eq, List.filter_map, List.length_map]
      refine congrArg List.length (List.filter_congr fun τ _ => ?_)
      simp [Function.comp_apply, hv_iff]
    refine ⟨hEmitV_len, ?_, ?_⟩
    · intro t' ht' q hq hq_notC
      dsimp only [emit_v] at ht'
      rw [hEmit_eq] at ht'
      obtain ⟨ht'_map, _⟩ := List.mem_filter.mp ht'
      rcases List.mem_map.mp ht'_map with ⟨τ, _, rfl⟩
      rw [hg_finset τ] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · have hw_in : w_sub ∈ outC_of t := hout_eq ▸ List.mem_singleton.mpr rfl
        exact ⟨w_sub.1, Finset.mem_sdiff.mpr ⟨(houtC_mem t w_sub).mp hw_in, w_sub.2⟩, w_sub.2, rfl⟩
      · exact False.elim (hq_notC (hvMap_mem_C'1 _))
      · exact False.elim (hq_notC (hvMap_mem_C'1 _))
      · exact False.elim (hq_notC (hvMap_mem_C'1 _))
    · intro w hw_sdiff hw
      have hx_in : (⟨w, hw⟩ : {w : Fin K.n // w ∉ C₁}) ∈ outC_of t :=
        (houtC_mem t ⟨w, hw⟩).mpr (Finset.mem_sdiff.mp hw_sdiff).1
      rw [hout_eq, List.mem_singleton] at hx_in
      have hu_in_τ₀ : u ∈ dTriFinset τ₀ := hτ₀_pair (Finset.mem_insert_self u {u_next})
      have hun_in_τ₀ : u_next ∈ dTriFinset τ₀ :=
        hτ₀_pair (Finset.mem_insert_of_mem (Finset.mem_singleton_self u_next))
      have hg_mem : g_emit τ₀ ∈ emit_v t := by
        dsimp only [emit_v]
        rw [hEmit_eq]
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨τ₀, hτ₀_mem, rfl⟩, ?_⟩
        exact decide_eq_true ((hv_iff τ₀).mpr hu_in_τ₀)
      refine ⟨g_emit τ₀, hg_mem, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · rw [hg_finset τ₀, hx_in]
          exact Finset.mem_insert_self _ _
        · simp only [Finset.mem_singleton]
          exact hemb_ne_vMap _ u
      · rw [Finset.mem_singleton.mp hz']
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · rw [hg_finset τ₀]
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hun_in_τ₀ ⊢
          rcases hun_in_τ₀ with hu1 | hu2 | hu3
          · right; left; exact congrArg vMap hu1
          · right; right; left; exact congrArg vMap hu2
          · right; right; right; exact congrArg vMap hu3
        · simp only [Finset.mem_singleton]
          exact fun h => hu_next_ne (hvMap_inj h)
  
  have hLen_lk : lkTris.length = 2 * d₂ + 2 * (m - 4) := by
    have h1 : lkTris.length = (K.tets.map (fun t => (emit_v t).length)).sum := by
      dsimp only [lkTris, tets', emit_v]
      rw [List.length_map, List.filter_flatMap, List.length_flatMap]
    have h2 : (K.tets.map (fun t => (emit_v t).length)).sum =
        ∑ t ∈ K.tets.toFinset, (emit_v t).length :=
      (List.sum_toFinset _ hKtets_nodup).symm
    have hSub_Tab : T_ab.toFinset ⊆ K.tets.toFinset := by
      intro t ht
      exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ht)).1
    have h3 : (∑ t ∈ K.tets.toFinset, (emit_v t).length) =
        ∑ t ∈ T_ab.toFinset, (emit_v t).length := by
      refine (Finset.sum_subset hSub_Tab ?_).symm
      intro t ht_K ht_not_ab
      have hnot : ¬ (({va, vb} : Finset (Fin K.n)) ⊆ zhTetFinset t) := by
        intro hsub
        apply ht_not_ab
        exact List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨List.mem_toFinset.mp ht_K, decide_eq_true hsub⟩)
      rw [hRegime1 t (List.mem_toFinset.mp ht_K) hnot]
      rfl
    have hSum_f1 : (∑ t ∈ T_f σ₁, (emit_v t).length) = 2 * d_σ σ₁ := by
      have hcongr : ∀ t ∈ T_f σ₁, (emit_v t).length = d_σ σ₁ :=
        fun t ht => (hRegime3 σ₁ hσ₁_mem ⟨τ₁, hτ₁_mem, hτ₁_pair⟩ t ht).1
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, hTf₁_card]
    have hSum_f2 : (∑ t ∈ T_f σ₂, (emit_v t).length) = 2 * d_σ σ₂ := by
      have hcongr : ∀ t ∈ T_f σ₂, (emit_v t).length = d_σ σ₂ :=
        fun t ht => (hRegime3 σ₂ hσ₂_mem ⟨τ₂, hτ₂_mem, hτ₂_pair⟩ t ht).1
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, hTf₂_card]
    have hSum_c2 : (∑ t ∈ T_c2, (emit_v t).length) = 2 * (m - 4) := by
      have hcongr : ∀ t ∈ T_c2, (emit_v t).length = 2 :=
        fun t ht => (hRegime2 t ht).1
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, hTc2_card]
      ring
    rw [h1, h2, h3, hTab_decomp, Finset.sum_union hDisj_Tf_Tc2,
      Finset.sum_union hDisj_Tf12, hSum_f1, hSum_f2, hSum_c2, hd₂_split]
    ring
  have hW_adj : ∀ w ∈ W_out, ∀ hw : w ∉ C₁,
      ∃ g ∈ lkTris, emb_out ⟨w, hw⟩ ∈ g ∧ vMap u_next ∈ g := by
    intro w hw_W hw
    obtain ⟨t, ht_ab, hw_sdiff⟩ := Finset.mem_biUnion.mp hw_W
    have ht_K : t ∈ K.tets := (List.mem_filter.mp (List.mem_toFinset.mp ht_ab)).1
    have ht_union : t ∈ (T_f σ₁ ∪ T_f σ₂) ∪ T_c2 := hTab_decomp ▸ ht_ab
    have hEx_t' : ∃ t' ∈ emit_v t,
        ({emb_out ⟨w, hw⟩, vMap u_next} : Finset (Fin (fc1tpzNOut C₁ + N₂))) ⊆
          zhTetFinset t' \ {v} := by
      rcases Finset.mem_union.mp ht_union with ht_12 | ht_c2
      · rcases Finset.mem_union.mp ht_12 with ht1 | ht2
        · exact (hRegime3 σ₁ hσ₁_mem ⟨τ₁, hτ₁_mem, hτ₁_pair⟩ t ht1).2.2 w hw_sdiff hw
        · exact (hRegime3 σ₂ hσ₂_mem ⟨τ₂, hτ₂_mem, hτ₂_pair⟩ t ht2).2.2 w hw_sdiff hw
      · exact (hRegime2 t ht_c2).2.2 w hw_sdiff hw
    obtain ⟨t', ht'_emit, hsub_g⟩ := hEx_t'
    obtain ⟨ht'_raw, hv_dec⟩ := List.mem_filter.mp ht'_emit
    have ht'_K' : t' ∈ tets' := List.mem_flatMap.mpr ⟨t, ht_K, ht'_raw⟩
    refine ⟨zhTetFinset t' \ {v},
      List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht'_K', hv_dec⟩, rfl⟩,
      hsub_g (Finset.mem_insert_self _ _),
      hsub_g (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hWout_notC : ∀ w ∈ W_out, w ∉ C₁ := by
    intro w hw_W
    obtain ⟨_, _, hw_sdiff⟩ := Finset.mem_biUnion.mp hw_W
    exact (Finset.mem_sdiff.mp hw_sdiff).2
  let φ_out : {w : Fin K.n // w ∈ W_out} → Fin (fc1tpzNOut C₁ + N₂) :=
    fun x => emb_out ⟨x.1, hWout_notC x.1 x.2⟩
  have hφ_inj : Function.Injective φ_out := by
    intro x₁ x₂ hEq
    have h1 := hemb_inj hEq
    have h2 : x₁.1 = x₂.1 :=
      congrArg (Subtype.val : {w : Fin K.n // w ∉ C₁} → Fin K.n) h1
    exact Subtype.ext h2
  have hVlk_sdiff_eq : V_lk \ C'₁ = W_out.attach.image φ_out := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨hq_Vlk, hq_notC⟩
      obtain ⟨g, hg_lk, hq_g⟩ := (Finset.mem_filter.mp hq_Vlk).2
      rcases List.mem_map.mp hg_lk with ⟨t', ht'_flt, rfl⟩
      obtain ⟨ht'_K', hv_dec⟩ := List.mem_filter.mp ht'_flt
      obtain ⟨t, ht_K, ht'_raw⟩ := List.mem_flatMap.mp ht'_K'
      have ht'_emit : t' ∈ emit_v t := List.mem_filter.mpr ⟨ht'_raw, hv_dec⟩
      have hsub_ab : ({va, vb} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
        by_contra hnot
        rw [hRegime1 t ht_K hnot] at ht'_emit
        cases ht'_emit
      have ht_ab : t ∈ T_ab.toFinset :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_K, decide_eq_true hsub_ab⟩)
      have hq_t' : q ∈ zhTetFinset t' := (Finset.mem_sdiff.mp hq_g).1
      have ht_union : t ∈ (T_f σ₁ ∪ T_f σ₂) ∪ T_c2 := hTab_decomp ▸ ht_ab
      obtain ⟨w, hw_sdiff, hw, rfl⟩ :
          ∃ w ∈ zhTetFinset t \ C₁, ∃ hw : w ∉ C₁, q = emb_out ⟨w, hw⟩ := by
        rcases Finset.mem_union.mp ht_union with ht_12 | ht_c2
        · rcases Finset.mem_union.mp ht_12 with ht1 | ht2
          · exact (hRegime3 σ₁ hσ₁_mem ⟨τ₁, hτ₁_mem, hτ₁_pair⟩ t ht1).2.1 t' ht'_emit q hq_t' hq_notC
          · exact (hRegime3 σ₂ hσ₂_mem ⟨τ₂, hτ₂_mem, hτ₂_pair⟩ t ht2).2.1 t' ht'_emit q hq_t' hq_notC
        · exact (hRegime2 t ht_c2).2.1 t' ht'_emit q hq_t' hq_notC
      have hw_W : w ∈ W_out := Finset.mem_biUnion.mpr ⟨t, ht_ab, hw_sdiff⟩
      refine ⟨⟨w, hw_W⟩, ?_⟩
      exact congrArg emb_out (Subtype.ext rfl)
    · rintro ⟨x, rfl⟩
      obtain ⟨g, hg_lk, hx_g, _⟩ := hW_adj x.1 x.2 (hWout_notC x.1 x.2)
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg_lk, hx_g⟩, hemb_not_C'1 _⟩
  have hCard_out : (V_lk \ C'₁).card = m - 2 := by
    rw [hVlk_sdiff_eq, Finset.card_image_of_injective _ hφ_inj, Finset.card_attach, hWout_card]
  refine ⟨m, hm4, hLen_lk, hCard_out, ?_⟩
  intro q hq
  rw [hVlk_sdiff_eq] at hq
  rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩
  obtain ⟨g, hg_lk, hx_g, hun_g⟩ := hW_adj x.1 x.2 (hWout_notC x.1 x.2)
  refine ⟨vMap u_next, Finset.mem_inter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg_lk, hun_g⟩, hvMap_mem_C'1 u_next⟩,
    g, hg_lk, hx_g, hun_g⟩

